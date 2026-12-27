import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2458312 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 68726792478765) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 3342661) (lf 127005338443943) (lf 127005338443943)) (lf 14161600707) (lf 9150593986187843240136)) (node (node (lf 117108257235091) (lf 17248886993) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703013) (lf 3424615) (lf 3288703013) (lf 3288703013)) (lf 1477224663142154308) (lf 139103053717709)) (node (node (lf 87421711769747) (lf 2089087) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661834789) (lf 98967321215016) (lf 33538661834789) (lf 33538661834789)) (lf 14027432133) (lf 141302345474265)) (node (node (lf 1297089471455674396) (lf 3227925) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 94905178115550791936065562) (lf 126458065109076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8043744303020015894674) (lf 128108608413863))) (node (node (node (lf 630813) (lf 15906676941) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 3440973) (lf 97318121824421) (lf 97318121824421)) (lf 11953940565910847266882) (lf 122610379350171)) (node (node (lf 1252017190694215698) (lf 1666398938913718322) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 15906349229) (lf 3309935) (lf 15906349229) (lf 15906349229)) (lf 128107668906181) (lf 69825498701855)) (node (node (lf 2214830107) (lf 140754602934462) (lf 2214830107) (lf 2214830107)) (node (lf 103915996881045) (lf 109963242962996) (lf 103915996881045) (lf 103915996881045)) (lf 7449731143) (lf 7181459523)) (node (node (lf 6644097059) (lf 3211553) (lf 6644097059) (lf 6644097059)) (node (lf 33539064504365) (lf 128657491050586) (lf 33539064504365) (lf 33539064504365)) (lf 119311307415701) (lf 15638257833))) (node (node (node (lf 1812111379) (lf 13503584176538449985582) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123428) (lf 3408215) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1026937276964864197) (lf 53332555817037)) (node (node (lf 31338296188951) (lf 140754200363192) (lf 31338296188951) (lf 31338296188951)) (node (lf 11745452199) (lf 3539321) (lf 11745452199) (lf 11745452199)) (lf 12175328513094859710530) (lf 140202833862863)) (node (node (lf 12684894365) (lf 3195139) (lf 12684894365) (lf 12684894365)) (node (lf 104465954128022) (lf 123157785346106) (lf 104465954128022) (lf 104465954128022)) (lf 1513254010252525640) (lf 55531981545509)) (node (node (lf 55528088969251) (lf 3162411) (lf 55528088969251) (lf 55528088969251)) (node (lf 851282596235411612) (lf 136354877866086) (lf 851282596235411612) (lf 851282596235411612)) (lf 119311441748167) (lf 61030211084387))) (node (node (node (lf 12013756563) (lf 140203773452463) (lf 12013756563) (lf 12013756563)) (node (lf 129204227498147) (lf 3375457) (lf 129204227498147) (lf 129204227498147)) (lf 118211393167559) (lf 105181121531399715726983196)) (node (node (lf 101715094446217) (lf 1711436586065690716) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557187619) (lf 3539327) (lf 3557187619) (lf 3557187619)) (lf 1679437) (lf 53332690051153)) (node (node (lf 6375858207) (lf 3227913) (lf 6375858207) (lf 6375858207)) (node (lf 101716973658265) (lf 2064508) (lf 101716973658265) (lf 101716973658265)) (lf 5704933395) (lf 1062977070778040484)) (node (node (lf 125906229469349) (lf 3391803) (lf 125906229469349) (lf 125906229469349)) (lf 1144019321196232862) (lf 123709622509769) (lf 130307900334251)))) (node (node (node (node (lf 1335443) (lf 13429720636300764741676) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 3342663) (lf 15503515811) (lf 15503515811)) (lf 8338874188302428700867) (lf 9150593986187843141784)) (node (node (lf 99516339658901) (lf 1153052362330144976) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234853) (lf 3391851) (lf 7315234853) (lf 7315234853)) (lf 1477224663142137864) (lf 9298167940976811344028)) (node (node (lf 120407060603027) (lf 1720444884832075870) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286613) (lf 116559507521576) (lf 33538930286613) (lf 33538930286613)) (lf 15906480325) (lf 9445746397716005191840)) (node (node (lf 123705863938201) (lf 3227927) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399648939) (lf 139652204838996) (lf 103916399648939) (lf 103916399648939)) (lf 46734814781461) (lf 131407143297191))) (node (node (node (lf 1679517) (lf 139104127590605) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 3342673) (lf 101716705222823) (lf 101716705222823)) (lf 125907571876035) (lf 122610245066955)) (node (node (lf 118207768879251) (lf 15168323762) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228259887) (lf 3391859) (lf 4228259887) (lf 4228259887)) (lf 7969930299079227113608) (lf 69825364451407)) (node (node (lf 2214830101) (lf 17249067261) (lf 2214830101) (lf 2214830101)) (node (lf 846776247694688404) (lf 123157382692916) (lf 846776247694688404) (lf 846776247694688404)) (lf 14966989007) (lf 15772459235)) (node (node (lf 11208532131) (lf 3178789) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860061) (lf 125359358771296) (lf 68723570860061) (lf 68723570860061)) (lf 990910679573217428) (lf 16712016101))) (node (node (node (lf 3422740499) (lf 16040943791) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034107016) (lf 3359067) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56629748359235) (lf 68725718605909)) (node (node (lf 10330428900450345598996) (lf 8523849851) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040452263) (lf 3391869) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 122610245099679)) (node (node (lf 14832607389) (lf 3260675) (lf 14832607389) (lf 14832607389)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (lf 14027448525) (lf 13134568224772871192612)) (node (node (lf 55528894308389) (lf 3178801) (lf 55528894308389) (lf 55528894308389)) (node (lf 1135011022027194524) (lf 138554169589866) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 122609976631447) (lf 59930565173291))) (node (node (node (lf 29138736029715) (lf 16040960209) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167055019) (lf 3514795) (lf 129205167055019) (lf 129205167055019)) (lf 127007486173379) (lf 139103322218715)) (node (node (lf 6789122479188201341064) (lf 14020088513050138345532) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11289668610479358230546) (lf 1245208) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 7315497035) (lf 1585320401457348640)) (node (node (lf 14966595743) (lf 3260685) (lf 14966595743) (lf 14966595743)) (node (lf 1116994424494424216) (lf 119860189937736) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 6107586627) (lf 1892455)) (node (node (lf 1026919682362613922) (lf 3277117) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 5570601027) (lf 119311441666201) (lf 131407411765419)))) (node (node (node (node (lf 40134926082057) (lf 15906726093) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 3457353) (lf 31338833174565) (lf 31338833174565)) (lf 46734412128323) (lf 51133398278171)) (node (node (lf 810733705035423890) (lf 1153052362061512880) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11611234469) (lf 3195245) (lf 11611234469) (lf 11611234469)) (lf 110514274869385) (lf 1826911)) (node (node (lf 120409073901723) (lf 1720444884026638398) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363446580124630417428) (lf 125355600674856) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465227) (lf 1859683)) (node (node (lf 123156108116120) (lf 3490073) (lf 123156108116120) (lf 123156108116120)) (node (lf 105015911276699) (lf 126458199326806) (lf 105015911276699) (lf 105015911276699)) (lf 1531270608053633044) (lf 1071984270166769830))) (node (node (node (lf 647199) (lf 69826438324327) (lf 647199) (lf 647199)) (node (lf 101716705222821) (lf 3277139) (lf 101716705222821) (lf 101716705222821)) (lf 117111747322053) (lf 999920078253867210)) (node (node (lf 10671546515) (lf 25233924152) (lf 10671546515) (lf 10671546515)) (node (lf 7449468971) (lf 3539315) (lf 7449468971) (lf 7449468971)) (lf 8560262142083443753096) (lf 105784551419033653416149022)) (node (node (lf 6241361941) (lf 17249067233) (lf 6241361941) (lf 6241361941)) (node (lf 12819308711) (lf 136351522422836) (lf 12819308711) (lf 12819308711)) (lf 16040714443) (lf 15504007363)) (node (node (lf 11476983971) (lf 3211559) (lf 11476983971) (lf 11476983971)) (node (lf 11658900734477227884572) (lf 138553498501216) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 1761367) (lf 136904835899561))) (node (node (node (lf 82814444134824463330082835) (lf 17114718415) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 58827831861283) (lf 3178845) (lf 58827831861283) (lf 58827831861283)) (lf 56630687883331) (lf 53332555767885)) (node (node (lf 88520954929301) (lf 8523833451) (lf 88520954929301) (lf 88520954929301)) (node (lf 167129056133164) (lf 3506557) (lf 167129056133164) (lf 167129056133164)) (lf 129207314784459) (lf 140202699579551)) (node (node (lf 2214846487) (lf 3416479) (lf 2214846487) (lf 2214846487)) (node (lf 66524279021593) (lf 1736788) (lf 66524279021593) (lf 66524279021593)) (lf 14027432137) (lf 128108474425509)) (node (node (lf 95119098552483) (lf 3375413) (lf 95119098552483) (lf 95119098552483)) (node (lf 1432179320012783646) (lf 139654889193596) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 999917878962176150) (lf 109412288176133265261609034))) (node (node (node (lf 29139004497941) (lf 16040927409) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064430763) (lf 3375461) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1035941177416278210) (lf 121510733455517)) (node (node (lf 7969822190145161576584) (lf 141304224522429) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12148170899) (lf 119856968712216) (lf 12148170899) (lf 12148170899)) (lf 6241755205) (lf 123710025212121)) (node (node (lf 12819095703) (lf 3211535) (lf 12819095703) (lf 12819095703)) (node (lf 34638710399003) (lf 128656283091016) (lf 34638710399003) (lf 34638710399003)) (lf 14698586323) (lf 1612349146651181126)) (node (node (lf 56627600613411) (lf 3309887) (lf 56627600613411) (lf 56627600613411)) (lf 6644359235) (lf 123709622493337) (lf 1071986469458493610)))) (node (node (node (node (lf 11275534473) (lf 130307900350637) (lf 11275534473) (lf 11275534473)) (node (lf 10920724719606218145828) (lf 3244363) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042054213) (lf 104576584816600607743361050)) (node (node (lf 954862087519273109) (lf 1007667) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685025453) (lf 3162479) (lf 12685025453) (lf 12685025453)) (lf 119310502125705) (lf 53332690034719)) (node (node (lf 981886983952629915) (lf 141304358756543) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 99517816152213) (lf 138549740404776) (lf 99517816152213) (lf 99517816152213)) (lf 5302214727) (lf 6778806307)) (node (node (lf 3422855203) (lf 3244315) (lf 3422855203) (lf 3422855203)) (node (lf 855787295844155546) (lf 139652339056726) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510330785989) (lf 128108608659657))) (node (node (node (lf 1695919) (lf 69826438324271) (lf 1695919) (lf 1695919)) (node (lf 128104447385737) (lf 3473749) (lf 128104447385737) (lf 128104447385737)) (lf 954875284611965122) (lf 990912328639266970)) (node (node (lf 963857191877664914) (lf 141303956185273) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11879702699) (lf 3424633) (lf 11879702699) (lf 11879702699)) (lf 50033081278531) (lf 123710025195679)) (node (node (lf 10537361557) (lf 17249018081) (lf 10537361557) (lf 10537361557)) (node (lf 12819259543) (lf 109963645616186) (lf 12819259543) (lf 12819259543)) (lf 8781650092566125297862) (lf 8634112179769926238370)) (node (node (lf 15235113123) (lf 3408169) (lf 15235113123) (lf 15235113123)) (node (lf 139100906021037) (lf 136354743648356) (lf 139100906021037) (lf 139100906021037)) (lf 1540282755446358038) (lf 15638012073))) (node (node (node (lf 14161191059) (lf 131407411994799) (lf 14161191059) (lf 14161191059)) (node (lf 96218878664867) (lf 3342685) (lf 96218878664867) (lf 96218878664867)) (lf 12027736550504854511682) (lf 68725987057693)) (node (node (lf 101715631349911) (lf 8255266875) (lf 101715631349911) (lf 101715631349911)) (node (lf 11879686313) (lf 3408255) (lf 11879686313) (lf 11879686313)) (lf 129207314768067) (lf 9371954918371161129118)) (node (node (lf 4228112411) (lf 3547567) (lf 4228112411) (lf 4228112411)) (node (lf 16711622837) (lf 1867876) (lf 16711622837) (lf 16711622837)) (lf 1728595) (lf 130307766132901)) (node (node (lf 125905692565667) (lf 3506485) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866543) (lf 123709622509781) (lf 109412288167125515646877738))) (node (node (node (lf 10182836931263069331474) (lf 15906709713) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288703019) (lf 3506533) (lf 3288703019) (lf 3288703019)) (lf 1646665) (lf 139103322218709)) (node (node (lf 50031738740763) (lf 140754468700348) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 128653061865496) (lf 12550824099) (lf 12550824099)) (lf 14027432139) (lf 141302345490649)) (node (node (lf 1318945) (lf 3326223) (lf 1318945) (lf 1318945)) (node (lf 34638576115739) (lf 117661971955796) (lf 34638576115739) (lf 34638576115739)) (lf 14430134467) (lf 13208364209366475784230)) (node (node (lf 96218610196643) (lf 3178821) (lf 96218610196643) (lf 96218610196643)) (lf 13624713411) (lf 136904298930377) (lf 68726792478821))))) (node (node (node (node (node (lf 548883) (lf 68726792429645) (lf 548883) (lf 548883)) (node (lf 15503532199) (lf 3162439) (lf 15503532199) (lf 15503532199)) (lf 15235342531) (lf 8265118743802991411352)) (node (node (lf 99516339626131) (lf 17248886961) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094042157) (lf 3457383) (lf 4094042157) (lf 4094042157)) (lf 12101424440460528091144) (lf 139103053717661)) (node (node (lf 102815008792731) (lf 69827243663455) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834773) (lf 102265856147496) (lf 33538661834773) (lf 33538661834773)) (lf 14832771277) (lf 141302345474257)) (node (node (lf 88521357631641) (lf 3277077) (lf 88521357631641) (lf 88521357631641)) (node (lf 94905178124557991190806554) (lf 128657088397396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1744981) (lf 131407143526599))) (node (node (node (lf 630829) (lf 15906676909) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 3457357) (lf 101716168335525) (lf 101716168335525)) (lf 11953940565911115702338) (lf 121510733439179)) (node (node (lf 1252047977422446610) (lf 1859795) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 8707709976289488486564) (lf 3342703) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595131529) (lf 52232909938767)) (node (node (lf 1946378261) (lf 1153061708313116862) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571364) (lf 116560312827956) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449862223) (lf 7181459491)) (node (node (lf 3422904355) (lf 3277089) (lf 3422904355) (lf 3422904355)) (node (lf 33539064504349) (lf 136354072559706) (lf 33539064504349) (lf 33539064504349)) (lf 121510330671253) (lf 136904835915977))) (node (node (node (lf 3422724115) (lf 16040943847) (lf 3422724115) (lf 3422724115)) (node (lf 8560081976655523119240) (lf 3424599) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 68725987057755)) (node (node (lf 31337759301641) (lf 140754200232120) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819226795) (lf 3187075) (lf 12819226795) (lf 12819226795)) (lf 12175328519692063703115) (lf 140202833862815)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (node (lf 101167016493206) (lf 125356808634426) (lf 101167016493206) (lf 101167016493206)) (lf 1513262256791076940) (lf 1603340847750594628)) (node (node (lf 55528894275619) (lf 3195179) (lf 55528894275619) (lf 55528894275619)) (node (lf 1135011022429913260) (lf 138553901154406) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 119311441748119) (lf 61030211084363))) (node (node (node (lf 14161240211) (lf 9372022478413690945710) (lf 14161240211) (lf 14161240211)) (node (lf 129205167038635) (lf 3408225) (lf 129205167038635) (lf 129205167038635)) (lf 127007486189767) (lf 105181121531399715726917660)) (node (node (lf 119307280490633) (lf 1711436586065690684) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187603) (lf 92369177608216) (lf 3557187603) (lf 3557187603)) (lf 5436448843) (lf 53332690051105)) (node (node (lf 10805829787) (lf 3178765) (lf 10805829787) (lf 10805829787)) (node (lf 136901614280873) (lf 2080894) (lf 136901614280873) (lf 136901614280873)) (lf 6107619411) (lf 1044961022799544484)) (node (node (lf 125906229502117) (lf 3440955) (lf 125906229502117) (lf 125906229502117)) (lf 1597507) (lf 136904298930391) (lf 130307900137643)))) (node (node (node (node (lf 1597587) (lf 13429788191944845393964) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 3375433) (lf 15503581351) (lf 15503581351)) (lf 1613893) (lf 9150593986187708924056)) (node (node (lf 117108525703317) (lf 1153052362330144944) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315365933) (lf 3441003) (lf 7315365933) (lf 7315365933)) (lf 114912455614661) (lf 9298167940976811278492)) (node (node (lf 120409073885339) (lf 1720444884832075838) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661720085) (lf 117659019165736) (lf 33538661720085) (lf 33538661720085)) (lf 15906611405) (lf 9445746397716005126304)) (node (node (lf 88521290514584) (lf 3277079) (lf 88521290514584) (lf 88521290514584)) (node (lf 103916399648923) (lf 119861129461846) (lf 103916399648923) (lf 103916399648923)) (lf 51132995510293) (lf 1071984270166999238))) (node (node (node (lf 1679533) (lf 139104127590573) (lf 1679533) (lf 1679533)) (node (lf 128104984289447) (lf 3162451) (lf 128104984289447) (lf 128104984289447)) (lf 117111747289283) (lf 122610245066907)) (node (node (lf 10671562903) (lf 2039929) (lf 10671562903) (lf 10671562903)) (node (lf 7449485359) (lf 3424627) (lf 7449485359) (lf 7449485359)) (lf 8560226109437932765320) (lf 69825364451359)) (node (node (lf 4093911069) (lf 141304359002337) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163456660) (lf 125356405981236) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040730831) (lf 15369789635)) (node (node (lf 11476967587) (lf 3227941) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810925) (lf 126458870415456) (lf 68723570810925) (lf 68723570810925)) (lf 972894631594852500) (lf 15638241481))) (node (node (node (lf 5570224147) (lf 17114718439) (lf 5570224147) (lf 5570224147)) (node (lf 1400875) (lf 3391835) (lf 1400875) (lf 1400875)) (lf 47834058006599) (lf 51133398294557)) (node (node (lf 10330428896601853558792) (lf 8389615723) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040583343) (lf 3416479) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 140202699612367)) (node (node (lf 8117414157133615939732) (lf 3293443) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339638497305) (lf 138550948364346) (lf 31339638497305) (lf 31339638497305)) (lf 14027448521) (lf 1603340847750348836)) (node (node (lf 55528894341157) (lf 3211569) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 139653681234026) (lf 1564735) (lf 1564735)) (lf 118211661586583) (lf 61030076801099))) (node (node (node (lf 46730922074131) (lf 16040960177) (lf 46730922074131) (lf 46730922074131)) (node (lf 129205167022243) (lf 3195235) (lf 129205167022243) (lf 129205167022243)) (lf 127008023044291) (lf 123709890977949)) (node (node (lf 7969714099905612644488) (lf 1711436585126035516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482931) (lf 109961363914776) (lf 1482931) (lf 1482931)) (lf 5436448837) (lf 12986944728738600452128)) (node (node (lf 10671579287) (lf 3293453) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 123158724870216) (lf 1531963) (lf 1531963)) (lf 6107586579) (lf 61029808365639)) (node (node (lf 1026919682631049378) (lf 3309885) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 6644342851) (lf 136903762043033) (lf 129207851638955)))) (node (node (node (node (lf 145138219417609) (lf 15906726061) (lf 145138219417609) (lf 145138219417609)) (node (lf 22542605918217) (lf 3490121) (lf 22542605918217) (lf 22542605918217)) (lf 55531042021443) (lf 104576584825608357357961290)) (node (node (lf 954848893111279762) (lf 1153051262549885104) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12684992683) (lf 3244397) (lf 12684992683) (lf 12684992683)) (lf 119311039013063) (lf 53332690034775)) (node (node (lf 120409073868947) (lf 14093884496544365527102) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464594523139899412) (lf 126455112319016) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436465223) (lf 6913040483)) (node (node (lf 1335331) (lf 3522841) (lf 1335331) (lf 1335331)) (node (lf 105015911211163) (lf 128657222615126) (lf 105015911211163) (lf 105015911211163)) (lf 1531274456545656852) (lf 1071983720075411622))) (node (node (node (lf 148439304618014) (lf 61030076833871) (lf 148439304618014) (lf 148439304618014)) (node (lf 97318121808009) (lf 3375445) (lf 97318121808009) (lf 97318121808009)) (lf 125907840344261) (lf 8191345281055680184474)) (node (node (lf 118208171532435) (lf 25233924152) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243495) (lf 3252619) (lf 4228243495) (lf 4228243495)) (lf 1663051) (lf 123710025195735)) (node (node (lf 6241624093) (lf 17249050873) (lf 6241624093) (lf 6241624093)) (node (lf 12819308695) (lf 138550545711156) (lf 12819308695) (lf 12819308695)) (lf 14966972615) (lf 15504007331)) (node (node (lf 12013854883) (lf 3227943) (lf 12013854883) (lf 12013854883)) (node (lf 103916399665325) (lf 139653010145376) (lf 103916399665325) (lf 103916399665325)) (lf 52232641470535) (lf 128108474212521))) (node (node (node (lf 10134659219) (lf 17114718383) (lf 10134659219) (lf 10134659219)) (node (lf 10994520702001000833058) (lf 3195229) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687948871) (lf 68725987057749)) (node (node (lf 84122774184073) (lf 8523833435) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318524526761) (lf 3539325) (lf 97318524526761) (lf 97318524526761)) (lf 120410416439491) (lf 9371954918371161194702)) (node (node (lf 4228128799) (lf 3449251) (lf 4228128799) (lf 4228128799)) (node (lf 1405189058262794264) (lf 1753174) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 15101206733) (lf 130307497681093)) (node (node (lf 99517145063587) (lf 3391797) (lf 99517145063587) (lf 99517145063587)) (lf 12819325103) (lf 972895731106496662) (lf 109412288176133265261609002))) (node (node (node (lf 46731190542357) (lf 17248936145) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944578930204834) (lf 3391845) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1035945575462789314) (lf 139103053766861)) (node (node (lf 7969822190145161560200) (lf 139104127525053) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1532083) (lf 123155503644696) (lf 1532083) (lf 1532083)) (lf 7315497029) (lf 123710025212113)) (node (node (lf 14966579351) (lf 3244303) (lf 14966579351) (lf 14966579351)) (node (lf 33539064487979) (lf 136352864600136) (lf 33539064487979) (lf 33539064487979)) (lf 14295916739) (lf 1612349146651181094)) (node (node (lf 56628003282983) (lf 3350935) (lf 56628003282983) (lf 56628003282983)) (lf 6644392003) (lf 136903762026697) (lf 1062978719843958954)))) (node (node (node (node (lf 13423018121) (lf 139104127639757) (lf 13423018121) (lf 13423018121)) (node (lf 10920724715757726105608) (lf 3260747) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55531042086981) (lf 104576584825607806998102042)) (node (node (lf 1237015) (lf 811091) (lf 1237015) (lf 1237015)) (node (lf 15906250925) (lf 3211631) (lf 15906250925) (lf 15906250925)) (lf 128106595147913) (lf 69825498701911)) (node (node (lf 981886983818403986) (lf 140203773386943) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916265447589) (lf 139649252048936) (lf 103916265447589) (lf 103916265447589)) (lf 6375989323) (lf 7181492323)) (node (node (lf 6644080675) (lf 3277083) (lf 6644080675) (lf 6644080675)) (node (lf 846779546229620890) (lf 123159932829786) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510330785941) (lf 128108608659625))) (node (node (node (lf 13825851550) (lf 69826438291535) (lf 13825851550) (lf 13825851550)) (node (lf 101716705222793) (lf 3490133) (lf 101716705222793) (lf 101716705222793)) (lf 1026932878649893058) (lf 999919527894007962)) (node (node (lf 1253401) (lf 141303956054201) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 3449251) (lf 11879702695) (lf 11879702695)) (lf 58829979639883) (lf 123710025162959)) (node (node (lf 12684861595) (lf 1157564759124410592) (lf 12684861595) (lf 12684861595)) (node (lf 12013854871) (lf 116560715481146) (lf 12013854871) (lf 12013854871)) (lf 1712209) (lf 1876069)) (node (node (lf 8338730055520019054755) (lf 3424553) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100906021021) (lf 138553766936676) (lf 139100906021021) (lf 139100906021021)) (lf 1540278906820018198) (lf 136904835670185))) (node (node (node (lf 10403111059) (lf 140203773485263) (lf 10403111059) (lf 10403111059)) (node (lf 102816082665643) (lf 3277151) (lf 102816082665643) (lf 102816082665643)) (lf 113812943986883) (lf 68725718556749)) (node (node (lf 119307817394327) (lf 8255135803) (lf 119307817394327) (lf 119307817394327)) (node (lf 97318457409704) (lf 3441023) (lf 97318457409704) (lf 97318457409704)) (lf 981897982156300482) (lf 9371954918370892693662)) (node (node (lf 6375596059) (lf 3383707) (lf 6375596059) (lf 6375596059)) (node (lf 12416524441) (lf 1884262) (lf 12416524441) (lf 12416524441)) (lf 5839167571) (lf 128108474179749)) (node (node (lf 125906229436579) (lf 3522869) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866527) (lf 119311441764553) (lf 109412288176132714901618730))) (node (node (node (lf 10182981046451145187346) (lf 17248919761) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3020251173) (lf 3539301) (lf 3020251173) (lf 3020251173)) (lf 44535120453701) (lf 123709890928797)) (node (node (lf 50031738707987) (lf 1153060608667254972) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 136349643374616) (lf 12550824083) (lf 12550824083)) (lf 13758980293) (lf 141302345490641)) (node (node (lf 53328528793625) (lf 3391763) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178124558541550665770) (lf 119860995244116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14430134419) (lf 128108608643271)) (node (node (lf 11342766243) (lf 3195205) (lf 11342766243) (lf 11342766243)) (lf 14161584323) (lf 123709622395033) (lf 59930565189709))))) (node (node (node (node (node (lf 548899) (lf 68726792429613) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 3211591) (lf 11745419427) (lf 11745419427)) (lf 14161633475) (lf 9150593986187843240088)) (node (node (lf 117108525670547) (lf 15638077617) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315267629) (lf 3539303) (lf 7315267629) (lf 7315267629)) (lf 1477220814650114056) (lf 9298167940976811344076)) (node (node (lf 120407194837147) (lf 69827243532351) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140480991253) (lf 1376296) (lf 29140480991253) (lf 29140480991253)) (lf 15906513101) (lf 9445746397716005191888)) (node (node (lf 123705863954589) (lf 3162391) (lf 123705863954589) (lf 123705863954589)) (node (lf 105016045559979) (lf 136353669906516) (lf 105016045559979) (lf 105016045559979)) (lf 51132995625029) (lf 131407143526567))) (node (node (node (lf 147339658756124) (lf 16980484301) (lf 147339658756124) (lf 147339658756124)) (node (lf 92919941079177) (lf 3178833) (lf 92919941079177) (lf 92919941079177)) (lf 112713432342723) (lf 121510733439131)) (node (node (lf 87421443301523) (lf 1859763) (lf 87421443301523) (lf 87421443301523)) (node (lf 1433647) (lf 3482023) (lf 1433647) (lf 1433647)) (lf 119311039013001) (lf 69825364451415)) (node (node (lf 4093878299) (lf 140203706269886) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163571348) (lf 117659824472116) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027448523) (lf 106993846205060452603936802)) (node (node (lf 6644129827) (lf 3326241) (lf 6644129827) (lf 6644129827)) (node (lf 68723570860085) (lf 138553095848026) (lf 68723570860085) (lf 68723570860085)) (lf 990910679573217476) (lf 136904835915945))) (node (node (node (lf 5570207763) (lf 17114718443) (lf 5570207763) (lf 5570207763)) (node (lf 8560118005452542083208) (lf 3473751) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 43435608825923) (lf 53332555816989)) (node (node (lf 18143619751945) (lf 136904768684216) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452267) (lf 3219847) (lf 16040452267) (lf 16040452267)) (lf 12175328519692063694914) (lf 122610245099727)) (node (node (lf 12684861589) (lf 3227907) (lf 12684861589) (lf 12684861589)) (node (lf 104465954029718) (lf 126456320278586) (lf 104465954029718) (lf 104465954029718)) (lf 1513262256791076936) (lf 1603340847750594596)) (node (node (lf 29140078370853) (lf 3309867) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135011022429913244) (lf 139653412798566) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 122610110881991) (lf 61030211084331))) (node (node (node (lf 7748434236364146507923) (lf 16040960233) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816082649251) (lf 3440993) (lf 102816082649251) (lf 102816082649251)) (lf 127008023060679) (lf 123709890978005)) (node (node (lf 119309428007061) (lf 1711436586065559612) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840803) (lf 98966247473176) (lf 3959840803) (lf 3959840803)) (lf 5167996997) (lf 53332555735073)) (node (node (lf 10805829783) (lf 3195149) (lf 10805829783) (lf 10805829783)) (node (lf 136901614280857) (lf 116561655005256) (lf 136901614280857) (lf 136901614280857)) (lf 5839151171) (lf 1062975421309026468)) (node (node (lf 810742502202319010) (lf 3506491) (lf 810742502202319010) (lf 810742502202319010)) (lf 4765294659) (lf 123709622509721) (lf 131407411962059)))) (node (node (node (node (lf 1597603) (lf 15906726117) (lf 1597603) (lf 1597603)) (node (lf 1035923583082487970) (lf 3408201) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 46734143692867) (lf 1794139)) (node (node (lf 117110136316053) (lf 1071986469257216176) (lf 117110136316053) (lf 117110136316053)) (node (lf 90673421238059478307651620) (lf 3457387) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119310502125765) (lf 9298154428528259072156)) (node (node (lf 102815008776339) (lf 1720444884831944766) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 119858042454056) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8707854109071898132676) (lf 9445746397715736690848)) (node (node (lf 123156108132508) (lf 3408153) (lf 123156108132508) (lf 123156108132508)) (node (lf 103916399583387) (lf 123159664394326) (lf 103916399583387) (lf 103916399583387)) (lf 1531274456545771588) (lf 1071984270166999206))) (node (node (node (lf 13691617436) (lf 9298226494919463764140) (lf 13691617436) (lf 13691617436)) (node (lf 128105521160359) (lf 3195219) (lf 128105521160359) (lf 128105521160359)) (lf 125907840311491) (lf 122610245001371)) (node (node (lf 118208171548823) (lf 3080313) (lf 118208171548823) (lf 118208171548823)) (node (lf 3154468903) (lf 3473779) (lf 3154468903) (lf 3154468903)) (lf 8560262138234951729288) (lf 69825364418639)) (node (node (lf 6241394717) (lf 17249067257) (lf 6241394717) (lf 6241394717)) (node (lf 12416606375) (lf 126455917625396) (lf 12416606375) (lf 12416606375)) (lf 13893198023) (lf 15369789603)) (node (node (lf 12013838499) (lf 3309861) (lf 12013838499) (lf 12013838499)) (node (lf 68723570810909) (lf 128657893703776) (lf 68723570810909) (lf 68723570810909)) (lf 990909030104334484) (lf 15638241449))) (node (node (node (lf 3422773267) (lf 16040911055) (lf 3422773267) (lf 3422773267)) (node (lf 58827831877675) (lf 3440987) (lf 58827831877675) (lf 58827831877675)) (lf 56630151028807) (lf 68725718605901)) (node (node (lf 10330428900450345598984) (lf 8389615707) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8781505959783715651750) (lf 3441021) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 140202699612319)) (node (node (lf 1302559) (lf 3326211) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 139650460008506) (lf 66524279119913) (lf 66524279119913)) (lf 15101206735) (lf 130307766132963)) (node (node (lf 10773132750418941878306) (lf 3309873) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 69823216705583) (lf 138555109113976) (lf 69823216705583) (lf 69823216705583)) (lf 122609976533143) (lf 61030076801067))) (node (node (node (lf 46731190509587) (lf 17248936169) (lf 46731190509587) (lf 46731190509587)) (node (lf 837765199746654370) (lf 3228003) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023109831) (lf 121510733455565)) (node (node (lf 7969822190145161576596) (lf 141304224653533) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550840499) (lf 116558433779736) (lf 12550840499) (lf 12550840499)) (lf 6241787981) (lf 1585320401457250336)) (node (node (lf 12819095707) (lf 3326221) (lf 12819095707) (lf 12819095707)) (node (lf 34638710399027) (lf 125357748158536) (lf 34638710399027) (lf 34638710399027)) (lf 102157552558725185994768402) (lf 61029808365607)) (node (node (lf 1026919682631073957) (lf 3162431) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 5033746499) (lf 123709622493385) (lf 1071986469458690250)))) (node (node (node (node (lf 145140366901257) (lf 139104127639781) (lf 145140366901257) (lf 145140366901257)) (node (lf 31338833174537) (lf 3162443) (lf 31338833174537) (lf 31338833174537)) (lf 46734412161093) (lf 104576584825608357357961242)) (node (node (lf 954862087250813074) (lf 1007715) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 15906218155) (lf 3309933) (lf 15906218155) (lf 15906218155)) (lf 114912455614601) (lf 53332690034767)) (node (node (lf 837756402579759250) (lf 141304358887647) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608667668) (lf 128654135607336) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6376005711) (lf 7181475939)) (node (node (lf 2617548835) (lf 3162395) (lf 2617548835) (lf 2617548835)) (node (lf 855787295844221098) (lf 136353804124246) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510599237843) (lf 15638257893))) (node (node (node (lf 1433759) (lf 61030076833839) (lf 1433759) (lf 1433759)) (node (lf 128104984289445) (lf 3391829) (lf 128104984289445) (lf 128104984289445)) (lf 125908377215173) (lf 999920078253867162)) (node (node (lf 14429642899) (lf 25233924152) (lf 14429642899) (lf 14429642899)) (node (lf 7449468967) (lf 3375481) (lf 7449468967) (lf 7449468967)) (lf 58829040083011) (lf 123710025195727)) (node (node (lf 85837127663781805736280084) (lf 141304224751841) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416508055) (lf 139650057355316) (lf 12416508055) (lf 12416508055)) (lf 16040714439) (lf 15772442819)) (node (node (lf 15235080355) (lf 3309863) (lf 15235080355) (lf 15235080355)) (node (lf 103916399665309) (lf 126459138850916) (lf 103916399665309) (lf 103916399665309)) (lf 47834326425623) (lf 16712016073))) (node (node (node (lf 10403094675) (lf 140203773485287) (lf 10403094675) (lf 10403094675)) (node (lf 10994736874783114616866) (lf 3277149) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12027664488512367419458) (lf 53332555767837)) (node (node (lf 101715094462613) (lf 8523833403) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879702701) (lf 3359103) (lf 11879702701) (lf 11879702701)) (lf 129206509461699) (lf 8265145767599913156766)) (node (node (lf 6375612447) (lf 3482023) (lf 6375612447) (lf 6375612447)) (node (lf 12416622761) (lf 1785946) (lf 12416622761) (lf 12416622761)) (lf 15101206729) (lf 125909316706469)) (node (node (lf 125905424130211) (lf 3424565) (lf 125905424130211) (lf 125905424130211)) (lf 12819325087) (lf 999917878962077846) (lf 109411845445267746617638954))) (node (node (node (lf 46732801155093) (lf 17248936113) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944579064422562) (lf 3424613) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1035945575865450695) (lf 139103053766813)) (node (node (lf 1269787) (lf 140754468831452) (lf 1269787) (lf 1269787)) (node (lf 1466531) (lf 125354526933016) (lf 1466531) (lf 1466531)) (lf 7315628109) (lf 141302345490653)) (node (node (lf 14966841503) (lf 3260687) (lf 14966841503) (lf 14966841503)) (node (lf 33539064487963) (lf 138551887888456) (lf 33539064487963) (lf 33539064487963)) (lf 14295916691) (lf 1612345298024710182)) (node (node (lf 1324083581899038754) (lf 3547567) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 97322144410151951708749891) (lf 119311307448473) (lf 1071985919098699946)))) (node (node (node (node (lf 13423149193) (lf 139104127639725) (lf 13423149193) (lf 13423149193)) (node (lf 10920724719606218145800) (lf 3293515) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11953868503918762827842) (lf 122610379350227)) (node (node (lf 47830433718291) (lf 811059) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992677) (lf 3244399) (lf 12684992677) (lf 12684992677)) (lf 119311039013061) (lf 53332690001951)) (node (node (lf 981886983952621714) (lf 140754603065566) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916265447573) (lf 102266661453876) (lf 103916265447573) (lf 103916265447573)) (lf 7449731147) (lf 6913024067)) (node (node (lf 2886000675) (lf 3440925) (lf 2886000675) (lf 2886000675)) (node (lf 855786745484361882) (lf 125358956118106) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510599237829) (lf 16712016103))) (node (node (node (lf 1204243) (lf 69826438291503) (lf 1204243) (lf 1204243)) (node (lf 128105521225897) (lf 3539285) (lf 128105521225897) (lf 128105521225897)) (lf 1026937276696404162) (lf 1810525)) (node (node (lf 18143619768341) (lf 136904835801273) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 3473785) (lf 12819243183) (lf 12819243183)) (lf 58829979607107) (lf 140202833862871)) (node (node (lf 14832345243) (lf 3162371) (lf 14832345243) (lf 14832345243)) (node (lf 12819161239) (lf 117660227125306) (lf 12819161239) (lf 12819161239)) (lf 53331750412361) (lf 59930162520133)) (node (node (lf 1351717) (lf 3457321) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 139653278580836) (lf 139100905971885) (lf 139100905971885)) (lf 1540282755446259734) (lf 9150634525732254580904))) (node (node (node (lf 12013723795) (lf 140203773485231) (lf 12013723795) (lf 12013723795)) (node (lf 129204361732267) (lf 3318163) (lf 129204361732267) (lf 129204361732267)) (lf 118210990497987) (lf 68725718556701)) (node (node (lf 119309428007063) (lf 2072701) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466419) (lf 3473791) (lf 1466419) (lf 1466419)) (lf 1053955576194228418) (lf 9371950412022486253726)) (node (node (lf 4228112407) (lf 3178761) (lf 4228112407) (lf 4228112407)) (node (lf 16711622825) (lf 1917034) (lf 16711622825) (lf 16711622825)) (lf 6107603027) (lf 130307497435301)) (node (node (lf 99517413531813) (lf 3227961) (lf 99517413531813) (lf 99517413531813)) (lf 17114325167) (lf 136903762043093) (lf 131407546245291))) (node (node (node (lf 86321931657363) (lf 17248919729) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009387) (lf 3359079) (lf 4094009387) (lf 4094009387)) (lf 40136939708425) (lf 139103322218701)) (node (node (lf 10404224882845128286226) (lf 139104060407996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482805) (lf 138548666662936) (lf 1482805) (lf 1482805)) (lf 14832738507) (lf 141302345490593)) (node (node (lf 53328528777241) (lf 3178773) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178124558541550665754) (lf 123159530176596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14698569923) (lf 128108608643239)) (node (node (lf 127004935774371) (lf 3227973) (lf 127004935774371) (lf 127004935774371)) (lf 15235326147) (lf 136904298930329) (lf 59930565189677))))) (node (node (node (node (node (lf 141841429446674) (lf 13429788191944845590572) (lf 141841429446674) (lf 141841429446674)) (node (lf 127005338427555) (lf 3227975) (lf 127005338427555) (lf 127005338427555)) (lf 15235375299) (lf 9150562459341049888920)) (node (node (lf 117110136283283) (lf 17248690353) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009381) (lf 3359083) (lf 4094009381) (lf 4094009381)) (lf 1477224663142154248) (lf 8265136760400524181660)) (node (node (lf 102814874558611) (lf 69826438225983) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286629) (lf 109962437656616) (lf 33538930286629) (lf 33538930286629)) (lf 14832738501) (lf 8302034753247350751392)) (node (node (lf 123705863954585) (lf 3211543) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559963) (lf 138552693194836) (lf 105016045559963) (lf 105016045559963)) (lf 51132995624981) (lf 127008828350631))) (node (node (node (lf 1417373) (lf 16980484269) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 3211601) (lf 128104447402149) (lf 128104447402149)) (lf 117111478853827) (lf 121510733373595)) (node (node (lf 10268893331) (lf 1728691) (lf 10268893331) (lf 10268893331)) (node (lf 3288719399) (lf 3359091) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769540) (lf 52232909938719)) (node (node (lf 6241361947) (lf 141304359002361) (lf 6241361947) (lf 6241361947)) (node (lf 828761849185206420) (lf 119858847760436) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027448519) (lf 15504023779)) (node (node (lf 87650737709102135901454371) (lf 3359011) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570860077) (lf 139652607492186) (lf 68723570860077) (lf 68723570860077)) (lf 8117540287063797563540) (lf 128108608430249))) (node (node (node (lf 1812127763) (lf 16040943823) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034123400) (lf 3490135) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47833655337027) (lf 51133398294605)) (node (node (lf 84626873552489231146975240) (lf 1153058409375531192) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819226791) (lf 3375485) (lf 12819226791) (lf 12819226791)) (lf 113813212455107) (lf 140202699612375)) (node (node (lf 14832345237) (lf 3252619) (lf 14832345237) (lf 14832345237)) (node (lf 104465551376534) (lf 128655343566906) (lf 104465551376534) (lf 104465551376534)) (lf 114912858317001) (lf 1603336999258325028)) (node (node (lf 55528357437477) (lf 3522861) (lf 55528357437477) (lf 55528357437477)) (node (lf 1135011022429847708) (lf 136355146301546) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 122610110881943) (lf 59930565173323))) (node (node (node (lf 1220629) (lf 17248936173) (lf 1220629) (lf 1220629)) (node (lf 129204361715875) (lf 3490145) (lf 129204361715875) (lf 129204361715875)) (lf 118211393151171) (lf 123709890977997)) (node (node (lf 101715631349897) (lf 14020088513050138345532) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959840787) (lf 102264782405656) (lf 3959840787) (lf 3959840787)) (lf 6241755211) (lf 1585320401457348688)) (node (node (lf 12819112095) (lf 3244301) (lf 12819112095) (lf 12819112095)) (node (lf 136901614182553) (lf 117661166649416) (lf 136901614182553) (lf 136901614182553)) (lf 5839151123) (lf 1062977070777794724)) (node (node (lf 1026915284316102818) (lf 3522875) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 5033730115) (lf 136903762043081) (lf 131407411962027)))) (node (node (node (node (lf 13020446866) (lf 16980484331) (lf 13020446866) (lf 13020446866)) (node (lf 1384489) (lf 3424585) (lf 1384489) (lf 1384489)) (lf 55530236715075) (lf 52233044189259)) (node (node (lf 117110136348821) (lf 1153052362329948336) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686315) (lf 3178861) (lf 11879686315) (lf 11879686315)) (lf 128106595147973) (lf 9298167940976408625308)) (node (node (lf 120407194820755) (lf 14093884496544365527102) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782356) (lf 123156577386536) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1695823) (lf 9445746396616225063072)) (node (node (lf 123156108132504) (lf 3424537) (lf 123156108132504) (lf 123156108132504)) (node (lf 105015911276715) (lf 125358687682646) (lf 105015911276715) (lf 105015911276715)) (lf 1531274456545771540) (lf 1044962122311188646))) (node (node (node (lf 385055) (lf 1957999) (lf 385055) (lf 385055)) (node (lf 128104447402121) (lf 3227987) (lf 128104447402121) (lf 128104447402121)) (lf 125908377182403) (lf 120410684874907)) (node (node (lf 14429659287) (lf 25233924152) (lf 14429659287) (lf 14429659287)) (node (lf 4228243499) (lf 3506547) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443769480) (lf 69825364418591)) (node (node (lf 4093878293) (lf 141304358969569) (lf 4093878293) (lf 4093878293)) (node (lf 12416606359) (lf 128654940913716) (lf 12416606359) (lf 12416606359)) (lf 14966972619) (lf 15772475619)) (node (node (lf 15235063971) (lf 3162407) (lf 15235063971) (lf 15235063971)) (node (lf 11658617006051033448476) (lf 136354475212896) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 990910679573102740) (lf 136904835899593))) (node (node (node (lf 5570256915) (lf 16040911023) (lf 5570256915) (lf 5570256915)) (node (lf 58827831894059) (lf 3490139) (lf 58827831894059) (lf 58827831894059)) (lf 56630687899719) (lf 68725718605853)) (node (node (lf 10330428900450345582600) (lf 8389615675) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 26941189365801) (lf 3473789) (lf 26941189365801) (lf 26941189365801)) (lf 129206375243971) (lf 140202699579599)) (node (node (lf 2214846491) (lf 3350935) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119897) (lf 1638472) (lf 66524279119897) (lf 66524279119897)) (lf 123709085556937) (lf 128108474425541)) (node (node (lf 10773348923201055662114) (lf 3277107) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 69823216705567) (lf 139654620758136) (lf 69823216705567) (lf 69823216705567)) (lf 999917878962176198) (lf 58830516477995))) (node (node (node (lf 46732801122323) (lf 16040927441) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053937981860438178) (lf 3309923) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 963883583378350274) (lf 139103053766869)) (node (node (lf 7969822186296669536392) (lf 141304224653501) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170915) (lf 117657945423896) (lf 12148170915) (lf 12148170915)) (lf 7315529805) (lf 1585320401323032608)) (node (node (lf 14966579355) (lf 3162383) (lf 14966579355) (lf 14966579355)) (node (lf 34638710399019) (lf 126457259802696) (lf 34638710399019) (lf 34638710399019)) (lf 14430150867) (lf 61029808136231)) (node (node (lf 1368103) (lf 3277119) (lf 1368103) (lf 1368103)) (lf 5570617411) (lf 136904298930389) (lf 1071986469458690218)))) (node (node (node (node (lf 110512261243017) (lf 130307900350669) (lf 110512261243017) (lf 110512261243017)) (node (lf 89462576903014139050622984) (lf 3195211) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55530505183301) (lf 104576584825608357357895706)) (node (node (lf 954862087519248530) (lf 1007699) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879686309) (lf 3342701) (lf 11879686309) (lf 11879686309)) (lf 128107668906183) (lf 69825498701915)) (node (node (lf 981871590655615122) (lf 141304358887615) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996995733) (lf 136350717116456) (lf 103915996995733) (lf 103915996995733)) (lf 7449747535) (lf 6778806339)) (node (node (lf 2885984291) (lf 3195163) (lf 2885984291) (lf 2885984291)) (node (lf 855787295844221082) (lf 138552827412566) (lf 855787295844221082) (lf 855787295844221082)) (lf 119311307530389) (lf 136904835916005))) (node (node (node (lf 1695903) (lf 69826438324303) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 3424597) (lf 128105521160357) (lf 128105521160357)) (lf 125908377247941) (lf 999920078253801626)) (node (node (lf 14429708439) (lf 141303956185305) (lf 14429708439) (lf 14429708439)) (node (lf 7449600047) (lf 3408249) (lf 7449600047) (lf 7449600047)) (lf 58829979623499) (lf 140202833862875)) (node (node (lf 10805813403) (lf 17249050849) (lf 10805813403) (lf 10805813403)) (node (lf 12819259559) (lf 1523770) (lf 12819259559) (lf 12819259559)) (lf 16040845519) (lf 15772442787)) (node (node (lf 12013887651) (lf 3326247) (lf 12013887651) (lf 12013887651)) (node (lf 139100906021045) (lf 128658162139236) (lf 139100906021045) (lf 139100906021045)) (lf 1540282755446358086) (lf 16712016041))) (node (node (node (lf 12013707411) (lf 131407411994831) (lf 12013707411) (lf 12013707411)) (node (lf 10994736881380318609451) (lf 3293533) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12027736546106405347394) (lf 68725987057741)) (node (node (lf 119307280507029) (lf 8255266907) (lf 119307280507029) (lf 119307280507029)) (node (lf 11879702697) (lf 3383707) (lf 11879702697) (lf 11879702697)) (lf 129207314800843) (lf 9371954918371161194654)) (node (node (lf 2080595991) (lf 3514795) (lf 2080595991) (lf 2080595991)) (node (lf 12416622745) (lf 1835104) (lf 12416622745) (lf 12416622745)) (lf 1008921229322191048) (lf 130307766132933)) (node (node (lf 99517413499043) (lf 3473717) (lf 99517413499043) (lf 99517413499043)) (lf 17114325179) (lf 999917328870719638) (lf 109412288176133265261412394))) (node (node (node (lf 46732801187861) (lf 17248919785) (lf 46732801187861) (lf 46732801187861)) (node (lf 1417261) (lf 3457381) (lf 1417261) (lf 1417261)) (lf 1035945575865442498) (lf 123709890928845)) (node (node (lf 50031738724379) (lf 140754468831420) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466515) (lf 126454038577176) (lf 1466515) (lf 1466515)) (lf 100344827939109294114947140) (lf 123710025179345)) (node (node (lf 8191210140627843104918) (lf 3293455) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576115755) (lf 139651399532616) (lf 34638576115755) (lf 34638576115755)) (lf 14698602707) (lf 1612349146650951718)) (node (node (lf 1324114368627269666) (lf 3490115) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 13356277955) (lf 136903762026649) (lf 1941613)))) (node (node (node (node (lf 368669) (lf 16980484325) (lf 368669) (lf 368669)) (node (lf 10920724719606218129416) (lf 3342667) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11953940561512800755778) (lf 122610379350219)) (node (node (lf 47830836387863) (lf 679987) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218149) (lf 3285391) (lf 15906218149) (lf 15906218149)) (lf 128107132035269) (lf 69825498701903)) (node (node (lf 1286173) (lf 140754603065534) (lf 1286173) (lf 1286173)) (node (lf 101716973625493) (lf 1474612) (lf 101716973625493) (lf 101716973625493)) (lf 6375989319) (lf 6913024035)) (node (node (lf 3422871587) (lf 3178785) (lf 3422871587) (lf 3422871587)) (node (lf 1548349) (lf 126458467762266) (lf 1548349) (lf 1548349)) (lf 121510599237781) (lf 15638257865))) (node (node (node (lf 1543675923) (lf 13503516619794991923246) (lf 1543675923) (lf 1543675923)) (node (lf 6789194545579406164104) (lf 3359063) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026937276964839618) (lf 53332555817045)) (node (node (lf 18143619768329) (lf 140754200363224) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040468655) (lf 3506553) (lf 16040468655) (lf 16040468655)) (lf 12175256455500821782594) (lf 123710025162911)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (node (lf 104465954128038) (lf 119859250413626) (lf 104465954128038) (lf 104465954128038)) (lf 53331750395977) (lf 59930162520101)) (node (node (lf 29139809902627) (lf 3522857) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100905971869) (lf 128658296356966) (lf 139100905971869) (lf 139100905971869)) (lf 12617996332616565440534) (lf 1925227))) (node (node (node (lf 14161207443) (lf 140203773452495) (lf 14161207443) (lf 14161207443)) (node (lf 102815948431523) (lf 3342687) (lf 102815948431523) (lf 102815948431523)) (lf 127007083520195) (lf 105180088500219139439820828)) (node (node (lf 101715631349909) (lf 68726792364093) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959857203) (lf 3506559) (lf 3959857203) (lf 3959857203)) (lf 1053962173398212802) (lf 1843297)) (node (node (lf 6375596055) (lf 3211529) (lf 6375596055) (lf 6375596055)) (node (lf 16711622809) (lf 2031736) (lf 16711622809) (lf 16711622809)) (lf 5704933443) (lf 1062977070778040516)) (node (node (lf 125905692598437) (lf 3359035) (lf 125905692598437) (lf 125905692598437)) (lf 17114325151) (lf 119311441764505) (lf 130307900334283))) (node (node (node (lf 99516071190675) (lf 15906513073) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234859) (lf 3408231) (lf 7315234859) (lf 7315234859)) (lf 44535120453641) (lf 139103322218653)) (node (node (lf 10404368998033204142098) (lf 1153060608667254972) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638579221) (lf 139648178307096) (lf 31339638579221) (lf 31339638579221)) (lf 15906480331) (lf 123709890961617)) (node (node (lf 1297054836638056472) (lf 3195157) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 94905178124558541550600218) (lf 125358553464916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 14698569875) (lf 131407277777095)) (node (node (lf 11745435815) (lf 3293509) (lf 11745435815) (lf 11745435815)) (lf 13624729795) (lf 136903761928345) (lf 68726792478797))))))
set_option maxRecDepth 524288 in
private def p2458312 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32864b98a079566281a64fc71b114132762b186a308a616da64dc4430ee132662b785db0ba5325e4aa8abd116532564ad8c93956a22ca648c8b31897312c4e94c8f85d60d641a14c8d8bc6322e3ce8c89927222fa643c2df074a0c32642cad714f9320e283802c990310643a34c7f8e261d1263ec92f0bfa230a630c4fd18c131ee2b785dd0ba131e650a8ac313f131de3b187610a12208c0164c758ec61d84284843898e714d46324c7190c214d401d4c6f84d61fd2636c8430fe931ae38a87f90fa131a65638a8795ae2a1a632c2cb00753166496891c98a71c543ed4bf589fe0a5401647dd8fba2eb446588d117622ecc6298bf518ca316462987dd175a23445d988cb1762235c5cd83bb077200b463486370992316c4924c698fba2eb44658bb118ca31644688bb3070e24a44914c6784ca0e72632c7dd175a232c5d888d11766235c5cd8c59187e0f646234c598fba2eb44688bb318b2235c5cd8c6390a630fa62ccc530fba2eb44688bb311962ec446b8b9b18b2245c62d85310c6e0e1c47c4c6189fe23d262fc8a7071618d262cc7dd175a23445d988cb18ae2ec2629c7dd175a23445d988cb1762235c5cd86730cea00b41dc8c5318b6317c62c892098bf30fc3108c5d84b60e6262dc3db07b200ea62cc7dd175a232c5d888d112522eca629cc5305f60be400788a70fba2eb446b8b9b11962ec44688bb30d96134c31d839118af24a44904c538fba2eb44658bb111ae2e6c3398675005a0ee44688bb318a60e5414a8c1a98a71f745d688d7173623445d983db07b200ec61f8c5298ab1cb44544c5391962ec44688bb318a324a4627c851123931365398c4b95962ada624caf300ea2ca261dcaa515052fb65f68006981f019c2c74c05837a1d923eec7dd18922eca3eecc3b17621f74602826904d6098c4698c0f1736136426b84d1183e003c01d802d02260bec33a8c42989330ec5d88c050fba1fa41348c4907b600ec29789291239312660287dd18762ec43f48c479252247a61dc7dd180a09a41358263119223345d98b9b09b2135c2688c1f001e00ec0168c3b02260bec1ed8c4582920e5a621c39702ea18d261dc7dd180a09a413588c9119a2ecc5cd84d9187e003c605c1130c691f76602826b0fba228c60f8b9b119a2ec46058c40986f255453b4c33912e30c620c858c985f30cc51f4c0b980a09ac3ee8c1f185d1f76602826904c61f746058bb31192234c5d88b9b0222044c085803b1802206c01687ed0ce614dc3184c0b8fba3014134826318622ec44668b9b0222044c0858c3f1816300401686310a161fb2618c7dd180a0e4c61b47dd8fba18ec5cd88cd1762203c61887dd0c762e6c4698bb3119a306c5d84c2f9736234c4228bb28fbb30c4602826904d6098c6178b9b11a623345d98bb118761f74620c80f0fd91f763ee891511ed30ee45287e111ee24641cb4c2f8c7230fc5d988c9176230bc33a802c98633014134826b071a30c45d98c3b176223345cd8c1f0c7630fe3668c3d8d9600ea61dcc31176630141c28c3698731cbc4544c379252211448f4c359282001a619c95b146530c6602838d04d6098c46488d317622e6c1dd802d185f19cc614c639183f15fc606c57d001d30166028c0d114622941cd8c1f18522ecc46488d317622e6c1dd83b90c7230ae339802c9853307c6028c0d114a0e6c1ce88a307b60f64605803b0fe230b45d888cd17361b2c31d4c1f980a3034452839b073a303c5d983db07b200ec26584d7185130366028c0d176630bc60587f518560e6c1cc82f905f6307c0074c2b981a2ecc6178c0b0fea1fbc6028c2d18562ec44668b9b09ae00ec1ec8c21073930be6068bb3180a0f6c1cc839d114e0be417d800f18561fcc6168bb1119a2e6c366863a985b0eec40d4c2b89b2133c614cb9b119a2ec4613c3bb184b0ee40164c0d980a23244698bb11736303426c8c0f0736308617c8c1385f6003a607c8c917620eec6094c0d8fe6206c1dd86750736229c31c4c05981a04ec60281110226300460e8c0b176623246098bb11036303a60ec7ef0fea0a8460bc4ff00593016606813b1736305c4668c04981b303408981071736234c4668bb31762206c60dc92911ed30366008c210222042c606800f05f20e5460d87ef0fea206c26b8bb10076232460e4c219842045c09e8b9b119a2ec4611c80f11f930865cd88cd1762234c5d98c010206206c60c4c0d8222042c60184d910361fd45d888c91819307e26c84d5173600ec4698c1d87b22eca60dc16d059600ec42d85311766303c46488d317622e6c085881a982f2e6c4668bb1181e04ec1dc802d09fa305a60cc8450fdd305e5cd88cd1762234c5d98c15925223d2609c8c911a62ec45cd83b9182313440164c0f8fe61fc439a8737001e044c0868b9b11a630365d98c0b90ba216c01d4c0992e2301e012894312c9301640d8bb0927b24f40034c038e6a13643f94c018e6a2ffe39b800e97fb01dc5fdc007004a24f4561896297f32b0c49e4bf792de2b0c5124bf5925223e240dc81d103600b25f9c4d70d9618c25f8c8a517b52fbe23285ce97db00cc4a08ac512e12fae4b8803297d323845f3c95315992f965538ad715692f8e1fe83f90fd92f861ad80f097bf07f43c74bdd815e174a5edc2030f1d2f663c3834697af021c2d54bd5811a16aa5e9c1390059) (ReplayFast.packedGroup 6 0x36c2751c7f70e85328665080329d43179c4624e9f80ea0c4274ec8a10ee625464a88aa89d372b6c74ccabb15013a5e0e4830d19a2320274ac0751d2738444594e918e5e1fb2747c0af01e13a3607280dd00c93a2e004800b0e713a265208acb155130be2ad844f083216dc617858c9d0f0bac742c7271151366e6cd8e669d07072465d4e8186a222ca73ecd991569255e4ab8a4692b7256c04d8e7c9cff03ac19980f29cfb28fc2dc4e7b8796026c4de4e79905e223273bc55b0b1939d60d788a89ce720bc3b84e71905e2422737c3cb121939b61ae83429cd737546404e6986c62302733c55b0b1d39960bd86ec9cc71c54730cdd50e89397e626874497cb22845f288b29cbb08243c94e5b84121e3a72cc66911f1395e38a87449cab137431d4e5399220c52728c7391151393e2278e4d90621dc2725c69b12112f9e5f38a749c630d647184e49889e1dd2723c8310ee5391620b87429c87103c22384849c83159449e4e3f926e23d271ec93711fd38ee17583289c73232c71bc7f911c538d62af856117f538ce0338dc09c630bac1914e2f8e2a1fec20d87429c5b1e7449988c09c570d641934c35926623d2604c82f0f15250656289409287250c2098c34936730240194947806625cc4a389b303e938a63ed87d309d212fa713c071061d347603a8d1c9c4b1dcc6a88a7c9c4707bc3b94e21837a1fdc63f4e1f8f4e1e2a4b1c96300492fa61a788b095732fa455c4e1d8ab6386e03a858e9c3310643a14e1785c624f270acce30e8524fe20584aa927b24fc49e4e13889e16da708cabf19ca163a707cacd12a7254c55c88b09c1b01d41874e0b97d229d2704c4190e8629dc2c64d198aee3462550c033107e25dc52e8aa0849b093412886150c2603dc07d8e07897a12dc5fd4a15958628521e2c3f909f610fa1e1c3c5004e0f0a702c1a9066a0c9a701c5710c69380647c88f70d0634ea6ffc7130e2a2f044218bc69bfb080c1234dfb8a0a14043af4df98aee15bc3464df7909e081c3c64df598c2136a6dec46d1b7937ce285802d0cfe20b26f8c507087137be2bc846b0f16175c427884d1bdb02dc01d4deb8a0e10fa6f4c84f1121379e39387629bcb0d2c6f1c011019d37862e884930bad30ae33a8c2a9bbf14c429288909bbb21442a588909bb717ec3864da188c61e2a4e9cda113a533fe2ef8cfe9bb31e7c3c64dd783de086a6eacc4d1159374e2aa84ae9ba30b5c4484dcf91260afc4444dcd83f60d0a6e5cab71159372646a8dc795aa24326e2cd331159370e5528a109b830bac1934dbf8d7611842ea4dbd909a1e2a6ddc7f70ebd36e60f787929b6f10d42d74ced99ae2ada51acced146936d614e802c9b670d7c4614db186ca230a6d7ccd70b2536b60f783429b57256c51f85b69b5323846d3ccc9158d36962f588c49b47211462c4da1959626e26cfc69b1aaa367665185b694872aec5214d9b985e16da6cccad7147d365e6428a709b2b00cc1e88975153e27ba6c9c1e10f5a1d826c8c8271b1f0ef447b4d8d889e1dc26c5c5711151362639488a89b0f203c33488fa9b0b07843d68d838e5220343b04d81930a2b0c4cf4d418a2a35024bcca5f129f00cc4a789789aff0e941be4d7d9ace24226bdca7d15ae282a6bcc8a50fdd35de089863a9a7b15dc69e4d75946a2b2c5314d73913e16426b8c3f708e135be41d89089adb0d644624d6b876e23f26b4c113073926fe410802c92b325644df49bb957626ea6b3ccc914e135960ba82c707c1358e21a875e9a77209469d4d6197ce27526afcbe7146d357638987709ab71c4c3ba4d5984061e326abc2f307ae0e5a6aac69b1219354e29a889095ab2b546a8c95b156a22b26a7c85f12393536232878a92af255c55f88b09a9734fc4c64d49858e00ea6a3c3591185351634f8d438dda350628b89089a7f2b2c4e94d3d8d661742539cacb14e534ee413802c9a732afc4c8ca69132134de3da88be8ef320c43bc4d3588621692699c9531571265656189949a632434291890a9a5f1af44904d2d85da0e5a695c03301fe25c44cbcac5132d34a62db85211211349e1db83969a4b0bcc1a04d2386421d92690c6c118a1347e21b802c9a3b156c2c849bd85d60d641a0495592aa26f268dc8a113a22b5c5534d198d8a135c31d4d1785e60e5a68ac42b0b49344e415802c9a23212c48f4d0f88d6175a686c8e51a172adc684cacb1591341e2ee88c49a0b17744614d0386b224e44614d018f3a22fa67fc56f0ba525464a88a7e99fb1a5c4864cfb8ade176435e85d0992f325c10d4cf58ae233d267ccc91061933de26c863a99eb199431a49db92b2276a679c5e3191133c6425891c99df214c01d4ced92a233ae55b88b099d322cc55b8acb13a60c42673c2eb06aa0d0a672c9571475338e2c88a7794ee2a9451c4ce18b22337e1888cdd9476336e53489d899b3283466bcacb146933561b188c499a70c443a38cd1986e275a667c937199b207c47b4ccb956a332656b8ad4998f1dc4662cc851569330e62688b299831b1c2eb4cbf8c86239265ec44d0ee132ee3898746997328445528abc996f242c65acc9515a932ce55989b299630dec4efc95b13bd32be3cf884b0f2132b62328c98992f325c4de4cab8f5610d42584a1392ae284a654c81511ed329e22985b70a461dc2652c5b71226328e5218abb15b5)) (q (ReplayFast.packedGroup 6 0x2b5c0d349f595ae2922146c9f50519279e4fa89e6932727d44c943f594d20fd2515ca69149d288e5348a4689ef2a9427b48a195622282510caaf114127de55588a0939f2a9c45049c7955a2282392ca6b0e49269e5368724933b29bc392456d946215b24bdca2d0ad925de515856c92eb28bc2b644f7944613da4b6ca2109ed0fd64fb83f485d3273c174428d938e0a320d3c9a7034d04d64ce813480a325ec028403392ee00ca4b4c975006500964b6802492cf259c012494d92d20092003c94d000d252e4a58006929325240034945928a001a637c73718dd093646c824c9d9b1cc47664d978e26365a3bfc7310efd404e4588bae9d5b01847564e558afe3952808c34f1d293b462bf8ed09eff1c4c7bf4ff58e523fd2702c2f51c091de638d87789f2b1e647ca4f9d85ea3e72693c2ed1a4d37de3998df698db1cbc636500f9192242a635c8cb18d53a863d78ea09f830a447e04f3589f63cd2806c1d303ba09ba805c2f31f3d40260a4868f200f00ac1e4500589ae18c264fc46d0f252aa65658aa9193d400e26b87eca00314dc29488908a57222c29588929fff005c2574ffd89ae14e2546caa515193fce7f988b09c6f383c71b4ffb999224227fcccb51e513f7e3f1863893ab2aec4ea4a898ac636724b8cacb151125964648fe3106e00cc4b88ac512ca3f7c40087ff00493fde21987669feb205c3f684fb0ebd3fce5648ab69fe305bc1cb4fef8ac62de27f6c06901913fae408881300593fa613183949fcf04c4472496f92de00ca7f2c29504dd3e9e2278fa69d6f113c75b4423890e12241f284229fc719647f0c3ad11c93f7e47188e1075a0eac32b80249fbb1a844864fdb80e20eb41874fd982620c3a4b5c02514ba25aa7ebc6a51fab158c2db4fd391361d0a7e8c8a7072d3f3e3218b7a9f9b23947e5cd0914813f2646488e29f8f1c4c5bf49419282001a4ffca5d13fd2a0e55e8aa515062adc5658aa90e261dc44508fc587de11526bccd79072927f655989fc93f72b144fd4fc3888616f27e0c1ab03d53efe00b80e8836706cc0d883949f7b233432188e095932b2c56488e29f770a441ca4fb9906224227dbc54117ef2fdc0194fb584d60e527d9c2ed07293ec63dd88c49e130bec7844faf8d8e24927d6c57711513e9e7d387709f571ec44604fa98ac62dea7d3c89b0b753e962a8888c9f4710cc3af4fa1873a0e5409d8c1c937f208c4df4ead80c63ab2501cac314053e7e101833e95032aec54087729f3b08241a34f9b8ae219bc47c8e031f3318c41508f97827631840164f958e4e118c3c74f93889e22b473e85bc9e2b2b3453286591e2a239272dc7331cb53e4644c889d1dba242a7c7c46f0a4e14d44464f8d87aa31ca7c5c2c504dd3e2644c8cf89f0f1a0c340802c9f0b19f433f802c9f0700a401583c09f0305d41f04f7f915e33143ba4f7d864e0c8c0a280929ef714142ab4e098e2638227bcc2dd115139a63db8e689eef2aa44504f7588f61b9a7b9c1d50ec13dc64298f629edf35243c84f6d90a63dae1ec891e9e731edc79c4f69925a3d9e7b08f5d12423d966288f6387be00ea7b0c8531ebf0f7448f4f5d8da21b3c01d4f5b96762ce459f8f598aba30c27abc5e71a6d3d560e484191e613d4e3d487669ea304ec0164f4b9e9621444298f409e9f15dc31a4f4d85320f027a5c92d123e247436786d11e930f7401d4f478ade17742d44f458076316c36889209e6f072479b8eaa9e8705c42eb4f4180761b441ef89209e7f18d431b840509b93cf63898715177d3cee09d863892a3113c45089510ee125be561896e9e730d744604f3799a20c3279ac3f909b9365e3b88d970e853a260a28d3a9aa3228474485b695332b0c54c4a3f9aa228fa799c2df06193cc62c68a770e8d3cbe493891c9e5b24b445f4f2b91961fe44704f299192392a793c8c911c13c960f787749e470bac1924f218c4622a26afcd5f0b1928de55d8a369e3f232477c4f1d85e622a253acabb14e93c6e5238a6915be24224c7cabb131d3b7676e8adc9e331fac31d4a0f9576283a769c5db1da53c5e70788e09e2b04ac3744e558016016c72a4f13924a0cdc3c64f1191a2242a787c7eb07393c3617b81149e1720bc3f74ef995963be2784c05b072d3c1e4948cf09e0b30ec5224c958ee229f664a8a7c9e07332c4844f019d36242277fc1fd0f193bf61cf8d0c94232af40088aa51422121277dc3cb067d3be656488e09def22b4676858c9deb0bc44544ef38f56358a778c69711a63b52777c44319b715bc2e74a3b9476336c1874eed889e35722c0c009001a1602775c3590f5223024b9c97300653ba622785ba998f331c4564ee79a1622b2772c7950ebd3b8e0198975153e262c0504ee1889e3b7e2db8a451dbb2a9454187709db7207c60d4ed9806625d454f89a302fd3b5e17588a89dab2b544844a6794d2299a769c56f17dd3b4600581131ca93b3e422892498d331a43e94ecd885e1dfe3af877f08113b2e2218ec9813616f2760cec10dd13b1e1cf88e49d8b233c1d288e49d870f5c48f4ec19b3229825fcc00717f2267a75fcda711c93af66d389089d7734245314eb986be03c275bc71b0ee13ad617983949ce7110c7394eaf80ce3aba759c08706513ac60578cfe9d5f102c2d54ead9d1622a2755c1c918fd3aa60e487469d4f1f9c1ce4ea58bd6) (ReplayFast.packedGroup 6 0x2c04854c2df145d425e5868ba320db41b44585095961e2ebc83690129eb7418c5a08b3b169a2d0c58e8b3f167a18fc832890d2166157456d8cd7145a290c7ad8e771cce18543098479082601dc03790b4a0ef2d44856906320ee2e3c5cc8b0b17162c945c6890d0392157431f909515b141de8568b550ab641dc5d48b2b177a18fc16f890d15b62b6456f8a37148627dc5168a670b1a399c2db83f10c261b9c272847b00de42a283bc55b20ee2cd45808b29121a18fc56d8ad915be28dc5218a2d14ce163473385b70b72184c37484190836104c094803f143141de83b890d1766228458d507785be156c56d8ad9146e290c4fb8a2d0b6e41dc31f86130a32425a83bcbb1161e072483b50939242424a85bc9f5150e09343e95093a0c6424c5a08b3b169a2d0c58e8b3f167a18fc832855d2166335c5168f5b0b1a399c30a861308f2104c03b806f216a288c6cc8adf14c2243448486e902a6147415b906fa0de03f285ac5b70b7242bc0ab8a2f01fa0b844a28998a1672cec5a08b3f0aba419431f8a4114c62b642db85b90dce1ba448689090a26054415b894f12d228a44cd90b30c2a293451b8f5b0b1a11e420d8540a1670544023812101f942c61af88c0a12742b48498b1e943329cc28c90af145e0b944a290991432259c26087fd149542be3898719213142b646a88db174d424e8498b50a157146484c84c1082e13a43a55093a1262d62854c519214f107c4fc8a03127a1c7c22b50a5879a41c2851c3cd1dc5424e5aa90931609428617a820ca13f28bc56c5093a0c62d4c4508b56a0ef0b7c5398cd71a7e28bc38987170e322eac83b834911821e8c5b584192125426e3fb88f4a0ef0b7c1888f3300ee01bc1cf83a1128a23e44b3863d211922862ae82df0c7e426c5208a630b6e16e437386e90a260544450834b1b0218545268a37212e27da6c0c15101ee03ec0bf8d810141228628981c90aba228438b8719212e28cc51e89f513b618543098f3301ee03ec2719076a12f1c6438b87130b1a399c20c806f212d22860e4855d05be27dc51088a1149a33944ed86150c26399c79980f709c601d41d0909d82fe25344d1509b8c7e157416f8cd7145a28bc2c68e670c2a184c38987170e321c5420c841b00ee01d403780f9213216dc6cc8a610dce1ba42888a1b82fe130450d89a2a133146484bc457000e282284ac2df19ae28bc848858d0e260d2420c8b9116ce1e8c46050938e9616343fb863d11e9424616f8cd71a7e28bc1888f330e2e1c6403b806f074224f44b1908f8ca2423620d858ca1171304844c9451431421e5949085964e1a4c592508396fa2dec3498b78a1031c4c38a907d0d2641fe5d58855175941f65c98855172141ee579907115e141e68318bcf177a2ecc58d8b4d17322e245d38b350392158c45688db0c7e0d3416f8ab71dee335c69f8a2d145e106c209858f061a185438c8041024641de1d08bfaa0eb24f407c9073933e05fa838c55d0c7e1b9c3748d4112d2268c0bf8121025218542c78a37149941be4cb8beaa0db0d345918b29164e18fc2ae88ad1de22adc55a8abf19ae28b46cc8cc914ce185448680f9079a2c8c5948b27164a18fc2ae85b70b1e1ba430a85b90a4204a402080bd17d625fc03c506b8ac616e2834c6e91a8a19444d95067960a0d3458f506591aa234c59f5063a0c641945cd86a51719419634b869b1715418e5d98b990d262e9a830c25d0fe1417e5d7864317454176368803aa0b714a429984aea0b3003c20185d2a0af09ac7d05055893a1284446505386a2004410f50519766190c5d3504f937e00b4826c4370ec9412e16282c9037541261038792a08f09ac7f587eea08b3fac3f65043807214bc820c7f514a609b281fc79f0f1540f646788cb168d40ee299852f081140e62998476a06f23344658ba09c8f1c6c7235035975a190c5d0502fa05e40ce5e587f9177940c60b78114a05f2f2c8148bbca05b3cf4815c7f90e8540a638a8742a04f00d436d50258e6e1b5e17788a88da71b5c01b86d2a04705cc2e9502190da21dc3f6501f919e23245a6501d8ae6406e39a88a8a03305cc05c5017884e12a280ac7310f153dde192832b05de079a6f7c5710e5210bc26c85ad0fda294c31c881717a52b5e565868b0b492b2e2d581470b492b16178857511512aae3368aaa958702d41a04abb919a233c59f4ab3851e1fba553c00905e22a9a558c02902292abe3b28a4f8356293a556c1c9190d2aae30f867114a600b2553c087154b0c9c192829d03cd2a7e2b884d909a2187c21d85a4952317cc537c7a3118929b617a82f7001d29ae3948571085e29a626c840894bb17cc52bc7af1189294e3f682950fe9293e14881e49497071c63f49f38e6237ba012c9f30049001e4f98006934b27cc4d249b793e626da019ca5d0065252e52e894a9493297452b4a1d94ba28724b4ca9f12d1253654f894c92932a7c4a44a1b953e286a4d3cab3134d25d65598974928b2acc4a249dd956627724d5cab313552626559898893032acc4c0496195662582392cac50e4925ee562897a948f2b145484a31958a294a50bcac5142d270e56289c292ff2b144bf4977958625da4f6cac313d9270656189c0935f2b0c4d74985958626124fbcabb13ed28be5658f7680a32b2c0284a2d9596292a4f0cacb13c1273e56b89ce834f))) (q (q (ReplayFast.packedGroup 6 0x205447a88f70ebe141c87ac1490d0d43c62b19063215a43c45ad90810bfe43d45208cd721e543d65ad85630b6e110c86f882f12122b6c51b90f395d243745a850f1917e43be46090ed86be180a86ec0750c7e163a867c47b219e2d845b18b1f21ba2d5a875c7a90ec1437683190dd16a543963d488bea1bb42b45aa90dd1609438e38d8831145e438656c8908a1bb438438890e30e3643943cb88bf0be6207c86e875f085e167447f829d03ca43a60d48e5b0f1a439e29a846ea1cb438438d8b5aa1c7158c40f87a90ebe438c680859d11e9438e3d4881f0ebe102c5ad90e3089e16dc5228a231b862b7c24089090a7620bc44450e3969e2d7421a87af102a1d7a870c56305be160c6a88a2f139e28845208a6315b2274451585b9121a242484a81bd21c2207c3d490dd1ea61d8422784350e522dc2870c83121b9437e39387970f15437640f87a90ec21c9c5ad50cf88f6433c58f50db9de220c43ca8b2ca19f433c5b150d3903e1d82867cb53160a418c86990cf15b6430e69990c2a1b315cc2178408a19f42b48678a2d1a7e1cec5af8b550b062d5c7adc34d121a0f341e78909113622c455a8abf1b32299c2db85b907e21dac290909512e606fc7ad89a6a1a70b7c85690d3162e2c3486bc56321ab28bc6e550d385be42b48678a2f21a3158c5aa50cf956e430e8638b5ea127149c2ab447b88f62d627adc9450f96424a23dc6d306d611ec7ad90c316a543163a28beb0ff6301a861cb1f20c642b45ab90c521862d52866c3cf21970f344d950c385be158c4e78ab521862f3c8638b1aa1870b7c2b189cf156a430c4568b16a19322941a050c38b06072416f8563145e2b644868a211456288c4e789d114c2430c6a850c7869a22c2862cb5720c642b45b18b55160a226c2c181c916be0d344588ab7156a2afc69f8a2d1b32332453385b70b72425448650c3a12a16e2860cbad0e2a28ba7add0631eb62d4a85fc0bd0dd13d6e7ad8b54a17b230c1af8ae89eb73d6c5ab50bb8fee1d1285ccae9216717dc6d94f5b9eb62c7a844c09b068141de07d8bfa9eb72c148568f5b20ee0b7c2b19089145e2b64855508983924224855c90d16c5422638a87190e2e1c4c2b18adb15b229d45218a2d0b6e185430980fb211242aa83bc2df0ac641dc4e78a2f14e22b6448690b2a0ef18f45b0871520ee1c6438b81c905be158c6aa8adb15b2275452189e10b7223e41cf83131e660df401f834b01f225044c380a09eb7072416f85630b0642b47ad89cf144228bc6a88a6113a2288c5158ad90b7242545b150b397a2072431e90b2a16b26044b350b3a1361d1284ac15d079a2424290896912de260c4d190b30c2a1ba407b9094a1670b7c322864112c60e841898f33007e0d2c03d4f5b9eb62d82857c79d11813d6e38c871703920b7c2b18583215a3d6c69f8a2d215e185407b80fb06e20c4c799834b00f624f44be50af8c7a072447c839f1e66425e1a4834b118617dc574509586e205fc1a58f32a127011c30d4f5b8e2a1c4c2b190ad1482298c56c85b70b7205747ad86e70a262d8c1e68aa112113d6e2b18a410b6e42b47ad50878be642063d188bea0ff0f3448485211942115a7adc63d08862b6438a8f5b20ef2f2c836c80f11e93d6e3898711121220bc5ad879d0f1511ee84983cb1eb611ec59b48a1945a185485a861288f711ec841908120ee2284843906d17362e2c2ad908aa0db15748368693172a41fc5855077a0ee236c46c8da3174142065d48b8f0d262e7283bd08705be42545cb8b8b171a3cbc2ae863f2102273c5199076a12b2d5c3498b5488f711ec450c8db16a911ee23d88a116fe2ee45888ba916562e3c5ce907d869a0b7c2ad863f11622adc55a8abf19ae28bc6cc907994ce16dc50cd0950dcd22864508b0916f62de45918b850ac60b7c1a688b1156e28bc83e891c914322845ca8b0b17162c945c6834d0392157483c48a18ab641b44508b31164e22b455b8ab5157e335c6cc8a670b6e28642dc48a18ab62284845cb0d174641fe0e4834d20f322c48488ab691430b7c2ad863f11422c5c83c89cf1442298455a8a2314561ba45f485b91b02185283cc8a120fe2472836cb0f175e2ca41a682df11622adc517906d123911ee83c8b7f17762ea45958b8f173a18fc16f855b08f6335c5168a2f0b1e163430983f300de139484b85b71b32298437385112115429e20f80071401425e31f858d09ca163c03783f30a32422a23dc55b05be18fc5208a630b6e16e437386e902a2425c4e78a330b1e163403a806f07ca11ec275841f13f2261405050978c7e1b9c28983f1212a28cc4fa86150c2603ec271908ba12e1c7c38d908aa12f3c1c5da509587e2144c2c7858d00de11ec27590a6a0f341e45a8507d8e261c545c08855170541e683c8b9717162c945c68f2f0aba0b7c31f90771466273c389871520f941de2c7858d00ea1064577907716cd41e65aa8b57163e18fc2ad82df11422c64797907f1442339483c507f8e261c545898855162941e62ad858f0b1a01d420c8ae3160e41de2ff8db2a0db1c4c38a907e9eb7418c7ad90ad20ee41e44868adb15b22b7c51b8a431a66299c84a9097215e42cc2b185b70b722864584906d17092866516863f0b1e184c2c686e9025200fc1f684e508322862859cb9520da2c2a857cbb920da2c4250cca19215e) (ReplayFast.packedGroup 6 0x334a146cb5516be42b4484882f121a0f341e782df16a2157431f828d0a2242f42f58af520f643ec5328a6315f227dc51687cb0c25144631f855d05be0d2c03a8e1b146628f44fa89db0c2a0dc4187428d83920a342f585e7059e41ec5758a65083228dc2c642cf86960932146c8c3069242f4126c07519be386a003cadf14ce2b645168adb146e0b7c1b59075170a2e8c2ae863f0d2e27dc70d86150c261c4407b80fb01f212cc0038bb9049a2f1c87d881511ee23d43f9814905260b14343826d0a0e06ac3b2424d87e62b645168ae1049a1c8c25b84bb0f8e250449e896317d60e840e282cf0519001e1f987150e32250400389a1143e05fc37584e30a22130283ad11d20ea2d52896c55f0ac224f2879c65121f141d656d8a3721e641d489d855d0c7e386c85e85eb15f244b457a513b96fe2e0c896c7a921ed41d656d8a3715b20b7c88d8adf14ce28b45a8855d0c7e27dc30a8e1b0dd21c8c07b80fb20e943ce56d8a3721e60d241a588c30bd6179c5768aeb1863157431f8c30a1e7072456d89d51e660e7c8968adb146e226c89d85eb21e544ee3898ad92276226c848513b9a022e02896cadb14ea44b43a251398aba2d42882c7270f2a4412899c07515c535d62f58db28adb2d5c2b68b1e92ef15ac4a2456d96c635d423d856d160a25dc5ac834d05be22bc55b913316c1449e2599126a26f07243898eab1ade44d63a38beb09e6301a899c1c9069a34fc186839f22632d74897c8f711f21a0c40d512d8fee23da894c80b004a2a5a4bbcb59223a42b48948b6116be1c4c0e482df0ade177489588c306923abc4dc8ad9121a35bc1e783cd0f6a42f45a78b5d0022203c4b7821f11ea27247c3827705a115b65828b631aea11ec5b082df0ade15b44bb86910d2e2e745d18715039217742e788c308860d247578a7f1c9a34045cf512b8bba22fa4bbc56d12ee2b648568909106244a65af85dd1a022d6a4bbc56d16b225dc1a48d0516bd25de0e4871505be15bc75785dd16bd15b616f85830b6242b41a6856d0d2e2e7438a81c9115e2adc5398d3f145e1d143a3830d062201143fd87fd07d20e8c4bb89628adb42b42b685db069a0b7c2b788af156e2d6438a81c91d5d15b61a682df0b0616c44578ab7156a29cc69f8cc9121a24241e783cd106e44a45ce8b690e2a07244b489cf0e8e0c44022840f0ad944a61a688af156e34fc5168a7316b20d3416f871503921d1418687f70f860e7c1b888ff224f18f430b51258f6a2dda757ca731a7e1d1c75783109aeb35d45ab51238ade177c890c0af0ba135d66ba911f96c6447634b8b54a2371c8488cc569145d445e0bf86eea22b07cc0f88bec9aeb35d45b151138a76223a888c17b12de27e283ec5df0b493c0e78188ae9aeb41f423d8b611aea2c7a887cd33221b419c45850998c8243e26bad0991aea442e56d8d33220f22b45af50f98a7e1b9a6bad0ad121220c46ba8b5ca13342648838adb1a66442439390f91da632b46a6853702e61b6287cc72716be00742b788b117d20d241a68ae30bbe02bc2e880f11b7a43e2884cbc1218e2c4a883d099215a24244178b5b0e4e44166a6878b08da43f487f51038ec61d7c880c29f03c943fe40f8888a1fb37ec2ab50f982d21b6286dc0af0681433e1d081c50619429610f821d032a07da84cc79516b541f623d85dd21c935d640a8d7520f33e1c47a50138ad615a407c8bec9aeb20ac39488f7053a0a4c3b287ef0fe610bc2988df4943328544b1447b88f6433c50c8b609813156c56d8adf146e290c83c89f694331cec83190ad213228645e78bb316362e645c48ba720fa2cd250cd09920c642b450c8b79172a2c2c5c58b25171a157431f834d11622adc55a8abf19ae28b46648a670b1e1854486807501f2429250ccb1f215a418c84c90db21ee0b7c6ba856314322c3c5d78bad069a438c8098c09175535d616f8b7b161a2e8c5d0855b069a438c4588b9f18132ad43938d99199216dc48484431811286616f873b215a158c50c890d1aea0f3c1e6876921c643e45e390fd21fd28662b18adb15be28dc5218d3313ee299c2db910311620d3450c8b08a1ff2c548638bc69aeb158c16f90ad121220bc87f872716a218fc40f88890ebe14ec20586e71aea16326d5cdab156943fe5e090f916260d3431f881f111222c429d8abf14ce1b9a86dd0ff16522cc459390db1de22cbc41790faa1ff0b7c880856321fe2ebc4568ab7156a28bc6cc8cc90b6e24243b58795175544065bd8ba30ab622b455b8ab5145e366466485b712121dac3ca8b9ea1ff0b7c39d8563220a24344849101079e0f34417876921c643ec87c90ff178d44162b18adb15be28dc5218d3313ee299c2db88ad22072e1450cc63f1431440616f890d12120f3c1e6882f21f61e542b18bc121f243fe45690fd8c7e2afc8088a6720e143ee39488150fda23d4878c8f718c243d284cd063215a43c45d98b9917122e9c59a863f0ab60b7c3d490f71796426438d8d51145e273c221844f1482298c5198b770b721b9c374858f0b1a14ec05e840b094e17fc57f509985be2e645c4855b176618fc45f88c106be2bfc301807508f2399c5198d9913ea273c2db85b90c261c84391809d213143c65a987a921e22c7a87ccb7b17022e0c2b190e2a1e32d545ab82df21ee418c856856321e2438c5ae50f78e52)) (q (ReplayFast.packedGroup 6 0x454e4ea8f3322930e7c8a45113905e0dac47b88f5073e18f433a8f330782276414c8a6722261b9a8a1c1c5037e07248a186910d36454c8a3c81f228e2e3a8a9c1c9105e0dac47b88f50cea0f0414c8b5922a31ea4445514385be2d6489f88c106be2ba440f8c0991ee23d41cf863d181144fe3d48b58981301d418789d919ca299c70d85930dd21b9c896817d09d6258a167cb0518121a44350869f0d36450c89f82cea29f1c545c9514d80ea10642c942cf92160f3416f8b5312d22fac2bb914113163e6403a863d18560c44167827713b2158467289910146164c06480cb02fa00446038b4f0836179c5ac87af117d44fe56d89d5227d452688b88f8a287302434d869f0d421a4458281c9037e07148a19148a29707bc723514992160f3416f8b5916a625cc5f5857720ea3e64615882b11ee0e7c8a08075061e27646728e1b0abe15844a2514398121a6c348914316a6451e88b91458aee3e628a1cadb13aa0b7c47b839f22860c3a604cb0512122b6c4ea82df181244fe799839f227d30260e48b59103e2b6c4ea88f711ea0e7c31e830f1812450e03a8b5322832ba42f590bca27f23e488b88f6a27b179c258513b8e6e09843f751358ab616e288bc6751a75432e16f83a300ee0c3a541c8d516c515b600390cb16c101465c38b19179a2a0c34d869f0d421a441a688b1156e34fc8388abd12aa0b7c2b6805092f70c3c091837c8adb2e5c58c8bcd069a2e1c88b8d3f062220bc5cb8b870ae218348918afd00d215b45e4872911520bd417b800f09b220343f6456d972e2e1c41c856d17d60014391897b145d445e58c8bcd069a06f40df85711632445c2b6d12315fa20c441c8bc312de00cc76989c9136a2dd416881f700220872028cb9716322f345c3834d11622adc69f9071157e299c55a8cc9157a30ec4aa897113c2183416f890b079a2fac4b78033224627244da8afd00a20c3418781bf00d201c48938941180e12d43908a2f0fa20fbc27a84ef0ee20b4437781f7018a0872028cb97170e448c57e890b079a2fac1e58b19179a34fc8388971069a15c416f860d07460dc41b78c0700a20c44034856d17921ca445482f505ee003c1f184d921b225044bd846b145e1c7c5e1456d9b721c842b640518ae20b7c0de830b00a2445e5e4872911520bd417b800f085e445a028c9711b72226c390871b0ada2f0c01e80510136175c7ce90c588d6003a6dcc7d309d21f6a541c69b172e1a7c350869116322f342b8834d11622adc69f9071157a255453982df1776072484083a3150620bc85690c517922f0c39788a91da62dd489182f505ee2bf4007801108d636e410d4a83972e2ad46648abd12aa242c1e6896f129e2724504912305a22bf48298b7515063b4c5e151018ec61d7c0d49100a24f265c4e182550702010407f50cf8e4e20348675117901a1d9287bc82f106243dc5e180850e4e1e543c68763041210bc00751058e5220643b250fb8022122287bc831178626fc872c727219f1e543b050cba0f62d42862c1c90e263aac41e9134a15b1c5441c90c4a1170d345af507b86d641ea840c1c919223cca83dc66f11f223d4150857107823e6409d81450c7216b4297880f1e693e6e0e4874a9a570ac46954f9991f223d47cc86349e77395c5c14a85903623da4c9c66f11f223d415085711f36264c40a8829005a04ec0a286390b5a28f62978f34932719bc47c88f5054215c47cd8993028a00b4630863900aa40c24c9c2a10ae219bc2d485ad0be6142421d802d07f23cea003c007163d1bae35586a9223615b639189410ada2faa07cc55d11622adc55a8cd7145a33242c686150c26243448480f909ca1474865456d879a20e4485447b90861e2a003cb5716c615b423d90ad160a001c1a686eb0d2e1a8434f8b7b174a264c5ce88b1156e2af455a8abf19ae34fc4b889551992299c5428beb12e625bc4cf89c9147a41c483a8e1b0b1a163c03b8c0709d6445a83ac6550ca2301a838c34d19bf0b7c8674a3d92c22dec1a682df1136157c2b08945037e0c44799807700ea161c1d0817f180e1bbc29d853f09c62da400a82d10f56085c87b90ff033a2e8441787da8dd72c141a68b5111622ad455f8cc914ce24243758993173a2e9441790fb174220c48828b9e93270d344588ab71a7e29cc45582df0392422c47dc3110b13226c2c487468dd724341e683cf0a2241c2146c7ed224e23ea003cb6105be42b4003828d0d2e1a8434f8b7b17461bac5ce8a8517d625cc4b789fb1312334c578834b00ea264c66f82cf1c36071451c8a3d1b86276c18783a312c643942f38b690022105429f848899bf01d41a582df0dc6195432889630742071418a89d113b2273c67289910b2237941f5841e93271a7c35086970d22156444d855f0ac2264a669c5eb21c9264e4a081bf05be16c41a580750622264c4ec85e713222da400880a301952a161e6890b105e20e487d8ba0932722fc2e885cf0f5e1e5c04d844316d22e7c00891150eea032c4c98a84931b06fc0e28e348dd71a5c16f81c90dd626341678cde931b1bac34b86e319be072416f834b00ea4244188898d13a237944e78b690e26179c8408b9e8dd71a5c16f86eb19a6337e6ba8af099a707241a5807506222764672859308323d5c5b446eb913607242c385850dd62bc42f588c30692334a375c1c90696) (ReplayFast.packedGroup 6 0x11144adc95b159946de21a8766a21320dc12a4def90620b44241c1f7043911167628fe30c7a195c6f789d5141e290c69982df19be25344c183a5061e019c6038aad079a0f3c4588b85177215c45f5869f0b5216b4205843516e614f48848069002246bc2228482a2132e1403d8afb008a00fc2ef85b9172937be30691b313b62b044eb895515b6278c1d288e31d8a195c31e8fe3079a0f3c4588b850ae246dc484882f12ca2f1c884880517721ca46f791a794da22a2884cadb121220bc4f187f7079a0f3c30682df180e2fac6b791090e5e1fbc12591a7070146de1e683cf05be0e94348869f17d646d6603827f070203d470151b395b6278c76286571fc60f341e782df074a3ccc66f91a5037e301c4b5838117d6271434f825512ca24228d5c3cd079e46aa8d8c4350b4946be7998cdf037e2fea8d6c567008e16e28d5c8b1156e34fc66f8c0717d61a7c8ce51a9885e16920d0c1a103ed469e603896b129a26c44e58beb152a266c6b780ff05a2202400081c903ee08628d2c2df19be0c3c4a680412347266c07f519d95b629944d0919d17d546866489070a33f2b6c532899b132a25a44cf869f233b35040bf86eca30f461c5b1519982a61ba28c3c00706d6407c8c3919916ad1f3616f8acd158e27544fb89df06fa0dec0d287cd04aa007c0e280ff00de0c4a8cac2df074a25a44b7899b232a3b14471865b0cba258c658ccdf04fe32c44e8519585be2b3456389d513be46541be519b8ada2d4a8ccc6531d8a2b1c664890d0d3e1a8448583a505be277c1bd82b106fa2b344ea8a370c1a46344b48beb133603fc03b83130b1e065c8b8519780ee0c4a8cac2df21960c3c03780fea3270c4c2c781bf22e146362b0806f0b1d461e1b58007203e461c8c68b56a32330ec4e34d298d5a34a28c7c5210b6d36763568d9d1add463658286531d8a2b445338ac719922b344ea83cd079e0b7c1d2918506962ba48c781c9062601bc53a9117231a2faa8c7d13f216146368bc858913ed461e8c38b0f162e194c7738ec4a30f0f341e7860d230e2ebc1a6918b916246261a682df074a2adc55a8d091a7e278476288e320e23ccc865830f09ea06fc037858712c6259c4a289cf132a270439080ff04aa0e028c3d08b230b194c7628ad114ce2b1c6648acd13aa28dc1e683cf05be0e9479990cb19be0c3c0df806f0822445e34f9116882325bc2088bea800f001c58f51838e2a2cba8c0c8f911ee20ac615406d92de2fac83a91711d26163420d841312c601b44a0517f8f3e35328bec5e9224145ee4b78beb20ea45ec8b88e92a2f701cc035841192c610444a04943a2f2273c3a382e5128545e638c8717128145de34d9134800f001c5ab51758e4e1ca45d5917390622eb2003c00716c145c62af8561128145be02380a2a2db27644c88ce513ae370c61b8075002210648ae8de50dca12228a3c7290ec1428e0d8826c95070f3c851456d8aee17ac89042cf91622adc69f8cdf21962afc5338ab5199223540df9153228e0f3c1e6890720d1001e2b6800715060b3c5b1516b8ab62e62604c7a917790b3e1678c0922d6419c58b5165815e45928b5cc09059e422a8b4c57722c6175c8b3c6c5007545962f484650ba5458e236803aa28310642c85069a28205fc834516185be22c455b8d3f062201d40378cdf21962afc5338ab519922af44aa89e112162434350869f22b642444b78beb12ba267c4e48963132e41d40bf80ff0dde0e0c29f819d002a0b4410b515f81ea18d28aec4190b1a226c640515b85560ad410c5155945e16441f5899ca12322c455b8cd72121454e4588ab51992243434f86a112162adc69f90cb13c2335c0df82df22a6278466b81c5037e072416f865120ea26344b58beb145e20e441e82b1133a0fac1bd830b0b21454e8a191530abe16341f58a2ea2a725244a2899b12e603fc1588382a28f22c455b8d3f21962ad46648cd71212242c350869f079a42464b7897317d6258c83a841122862512604c2cf0c1a2c148898c090d221a8434f869b16be2d4c2bb88b1156e45444839091228e454a848cd3f14e60b7c0e488fb2121454e4588ab71a7e432c4f082df11ee23d41cf863d06fa0dec8a18d2aa2a322c455b8d3f19be432c55f8a6719ae0b7c48583cd12de25cc5f5899f12c641d42089143128a06fc188807515d205fc05786ef0ba214fc8a4c5e9169d450e2b0806f1d2510462af84110b19302688982df121a0f3c1e68b5f11622adc55f8d3f14ce432c66f9069228205fc03a8c0922920c3a8a0c99f134225bc83a91179a821b9a604c075062206fc604511395b6256e69988b116bd0b3e58282cf06920d2c5749141217a17fc4608b53003a2d3c34d855b227e072420c91130c7a23e447a87f71a761d2c0a2814114e2256c0745113985e1e745ad42cf960a0b3c8a182df22261a4434d890722a2454c4f1911711f20e7c1be80f50c6a15dc5a9515186d620bc16f88f711ea0e7c7c186751e660f044e882990526277c1be80f522a22d64445888f0f3a1ed42ab85250c761fc42ac8f3d139d444e5829143105e444c69d80290cea23e409d915522b3207c5ac515591f20e7c79989d11b32275c61b8b0522a62b6c48683cf0fee0b7c79b8b5b22aa2d4c2ad85b7139e1c5c83f915788321d2a8aac5771f3218e4362880f0f3a340426e85c52029)))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c85c8b52a1f30d24483869f0d421a4446a915116bd42e61e6869f0d421a44839896f180e267c0bf86ef0a7e2ba42bb80af2292174285ac3a711c609fc1bd5073879e0f345f54fed9a8214842434fcf900a292a003c007163d286e042814a890724341e683cf11ca23843739117074e13bc4d940bf89f2155a003cb63160a120c05f836b000e407c1a6834b143641cc5cd8baf15e642cc7e78b7d121a19247f6507386d6407c8cf8ba315e241cc7e7897b230d3fb66d38ec494372d5c241834b017e001c50d90b91fd941ce8598af09fdb422c2414a1b86d6407c4bd8ec5159a2b1c56889f51992299c5aa869712122d4434b8a37079e0b7c2ae89f70c26185428e87cb07e603dc2c686e90dce13ac50d4fcf9aea418a4bdc6531f9d120e582848316ad254e3938d62890702fc1b58007203e120c4bd919f1fda22c45d1895313a2276c6648ad3216a24324a9d19f12f645bc2c18aad173a254c57890f919a7243456c8d09029d254e8cf8953158e33246aa8cd31715254e8cf8583029d120e24189db15a63b143218b54890745bc4a983cd079e0b7c1d28f3319be0c3c0df84830c861a5c7628ac715a227d46648a67236a3b145688a67158e33244add1170dd225bc09490728907160c8dc90b309062bc24a9c9530c86256c76251b5a21201a48ca51a58ade16aa8cac697222e1b9c5f58c071282138c2b486129923050c07949539746383c6488953236545be16f83a522de467c5bd86531d8a2b1c4ef8cc906f6242c4868d3105621a848ca519f8c861a5c8c3cec5230b369c486516fa30a2d4205fc0bf16c5449e0ab804701fd3f6e7078ec49a9706b44544cb1855208724f2cbeb038b14f42258486817f02fc5ab40cf85be0e9476288e309ea07144e9812d02623f6c6a580ce93a7197c4a68a54838b071466f828513a6087a4d7c131131f3244187421789ea197c52c91a1004902fe8c38007017e2c1416f83a506d6407c5a8898f069a0d2c10b890d15b62b644ea8a4313c20df41bd8d090c1a0b7c1d2836b203e3b147f188e30cae09fc5af90bd224e26ba10bc69b13ca085c57d498f92f6263a0a7c14f12f70b7c1d2897a931f183416f83a5131e2b3456389d513be3324187837d121a010435080ff1332260487c807a931f18340a7c2df074a3b144718657196242d44868adb15b22b7c4c789d513c2299c187837d180e253402091a5144e260c0188157029e01ec37680cd00221502893c963129a259c4ca8983235a01ec07f831302ae06fc2de85b907de25124bdcfe3159a2b1c4ea89df12f544267f18d611fb543e634f86a105be0e9485a8acd158e27544ef8cc9061e0df41bd890b00d234aa85ac69f0d420b7c1d28ec511c6195c6588c0712d62fac54a90b512162b6c56c89d513c246941be50b585be0e9441c82b106f620244f189d5155932c616f8cb0a12f42d403d4fed85be0e9455b8ab51a1234fc4f08cc91d8a3f8c1be890d0cae1a848d240bf817e2c126f7c65721f112d62ef84b495c316f42db804b014102fe8c3836b000e407c05f8ae1212e2d426a1c03f0ace16e24b0cc0712c22faa67fc83117812b86003836b203e461c84580be93cf019c2d444b5815e0d0467f82f505ee16941fb800e888b02ac01d42178d221a6c8918b94817f111430680bf042e120e1d282df13aa0c3c0348fdb1e6606fc66f89bb079a0f3c2418acf158e2b4454689df1992299c25a890913ce46944b18381138244244b749e792120f341e782df074a195c88b86e900662fac06289b5139a37bc89344b5879a0f3c16f83a50d3e241c4b98beb128a301c89384b50ffe1c843e84483874a0b7c4ea830f00d23f6c0338aad19be3ccc1e683cf1d8a238c32b91a512c625ac8d7896f152a1a7c241838113ce2b8448489651011120e4ea8fdb0cae258c4e0863d037e06844fb856516a23d1c5a9421793aa0e9416f830f0c1a085c5688a670906196409486e90d221a6c8dd89e5a17a26be2ee85f715dd120e10b8ad114ce2b1c66489df13aa337c1e683cf0906258634f91171a82195c84e86ec89070e944ea8f33037e0b7c1878cdf137625a4019897317d6260c4d189b5139a2584603912700f605fc32b80450dde27dc29f871b05a200542414217874a275479981bf05be0c3c66f83cd079e3b147f188e30cae46944b18c07129a27044d0898302fe01ec022896f13ee1a7c0d0838113ca279c5338ae11a8506863e48254817f18344f18a65159a2b6c8dc89d713a2276461b89551322467c7628657074a238c7f1860d1fda24246cc83a511c63b1432b863d1fc60f341e7860d12ca1db46a08d6f0a421bb45a88571079a0f3c1d281a1038a2014142821716a616f405f821e842f44fc89541a185be258c4b58967132a26bc4e68a9505a220240e481a116a616f42db809d017e159407f8217128a06741c041a18bba1694205821903421d1a3b6c3cd079e25a45f5899b0ed93fb61e683cf05be1a7c34d86e312d22fac4cd898b180e09fc1c080ff22de3fb28cfc60d2372275c4aa89d1159a3b1432b863d074a238c7f18adb13c60f341e7919f236a4674484876d9d8a195c1d288e31fc60f341e782df180e25940e2827f100a0a141c080ff009e000400189cf0e4a1db410c51b5879a0f3c16f83a50d221a7c34d8beb236a46ee576856d16f146e656691b2888b) (ReplayFast.packedGroup 6 0x2d6c79b88051076200c866476d8ae20e9446a82df117622e43b6830f190e2ab403381bd16b216a431e86711d8a31dc56387270e52478e66491d796b63ee45ae476d91aa27447fd882f0c1a0f341e788d513ae27444ed895513be332456989650eda2d746b791d716b547867628ebb0dcd46565668ac715a227544fa8cc914ce0c3c6438cdf00d206fc8ca51df874a3b147f188e30cae20144b151b38f2e23127f6c8d513c62b348d989d713a225546e18fed0ed9477607780f1027e06328edc55b0b6d29be2ff8a6e9d7302bc2f58eb887e30fc422b51d98696389c66f8c0699371c4464d51d78e5e22e43c6832d04124756454901d23a715d400751d1a06218e28e5c007239601428e7cf4722f6380a8e6c52d09b9472e4998b60826b04d431851c9901a1d7a028c00700a2237449d51c78ca63f6a8e2ca4f0fe5470e5278760a38315fc8dfc2f71151434e3ca872721a54676322919c80a301445af8b0515b646f669990c680a301445ab51bb85ea46d639b88a8a35700446f280cd00d2028a8d0c2f518a9467607b8614a1ef1854273861a80a32d7c0038051127541a600884849a8b05bc032499f906e41a20bfc067062206f40e490f7177501460288b04826b05bc31c4051826a01444cf8d4502fe2d541a688d5121a0f341e790c7156e2afc6998d3f14ce46848d58641212b1ba488b8ed882ff15c446a890d069a0f341e790c7156e2afc6998d3f14ce46848d5909512d2268c0bf86ed09da1ba284ad095121135161a688d5121a0f345f49149156e2af455f8d3f145a370c5338e271a8a2d548ce9073180e190437384e30c26185c1b89013037e3cca8cec6d31212143c6b786d902e642e45a78cad16b542e60088fec9a8b15c446a890d17d22afc533834d156e34fc7138abd1b8629cc8a483cf1212351484a9073180e42e45a7853f21f613c437350b98cde15c42ed91b1233942564178d6f106e2d6c5ae872f101e22a43f682f705ea3d6e26c800e9a9b082c3c94d458cde2fa455f8a67156a366455b8d3f069a2354486890905be2d4c6a68521106e35142de80bd061e0e7c47e880f16b93536337857117d20d3455b8d3f1c4e2af46e19149017641cc6038d4d169e182429f85a5081643ea6a6c66f0ae20d345f48ab71a7e389c5399149079e0b7c8ce84350b5a019c187839f217223f2695c09d1282159451783f10b6d267e1a688d500a2243409a858305be267c6a68d2b16aa22c42b18ab7156a2afc5178d3f145a36645338f5b0b6e16e40e490949a9b0d3446a890d12122fa48a48ab7157a2afc69f8dc314ce389c5aa8d4d169e00447f690992199353646a890d01760f2c2c184791a9a2d4c2b785db19b61744230845d016e02d400782f506d200ec8b7c205067d35365f48ab51b322adc5168d3f11aa24341e7890905be158c51785b71eb61c5c3b5907e933f0d3416f836b0ae219bc3188e03133e2fa455b8d3f22de235448680bb22f616b427d83f917d22afc533834d156e34fc7138ab51b322af46e18a7322920f3c48482df1a9a18245a98435233a143c2908d4509ba16f405e830f073e308a8cec34d21722d6447e839f210145ee09c80550121353646a85db169e00448bd8fed2199267e1a688d5121a0f341e7890905be0dac57488b122922adc55e8abf1a6634fc6e18a6722de17d45a791a1235646746a6853f133e1b9c4b784f10a4212028d0c8d5121a0f341e782df07463f644ad830e9a9b301c0bf853f0dd901465af8697026a160c46a8d4d00a22e926a6cb051a9a0d3c4588ab70d2e04d446a91492342242c5aa834f1a7e389c4f0869111aa0b7c3378e0301ea0df41cf88fd14e61a7c35090b8a34345241a788b1156e34fc55e8dc30d2e2d541a78e270d220b7c1b5916f0d362d4c2ed86910cde380c2b8869f169e43348bdc0bb002214fc24384890886102c2eb85ad016a04e4048516f8ae219bc2d285a91c0618c4033813900aa04541fc84fb061e00dc1cf84dd22c3206c47e4d4d9a9a04d28a9c1bf00f60c427ecc2df1fb142e640f880f16b22d74834c1c92159353634d86911a572ba44c6d12316a504d609a8b568a231e646a642cf85be0c3c1be837b00de056c6954135826a447458290b916a22354486851122f62e8c32a8651131904d609a82cf160a41a48a98b50a2ab205447e51538caa19445af898d80ea0d2c46a890d079a0f3c48482df17d2452455b8cd71a7e0c440e481bf22c225ac6b78837131a4552834d06916a13f661d18fd8a0d319545af88d5121a0f341e7914920d10b3e582915316a22d7c34f860d229241d483982ce826b04d48b78b0516a245ee46a890d079a0f3c8bd8b5ea30f06fc188517b91aa2fa48b08abf14ce445a8b7cb0522a7454c5a84e2785be0e8c71351538c1a45bc5af80750696235416f8be9156e34fc8a98310a2df0f3434f86a116be458603a834b05be2fa48a48ab719ae34fc18881bf22f504d609a8b04a1872a0c2dc4135826a42e65a88b5f11aa24341e683cf229243e4834d0c7157e299c834413596a204d43068b5f059f0d3446a82cf22c104d686190b90d3643e457d8135172943e61a688b11896432a09ac57700ee0e8c1e58691015e17442f4801d21f215dc05785d7023e0d0417a82f7012e03a40bc813501ea18ec8a8c3ff001d42e653290b916be45261a691a0a173)) (q (ReplayFast.packedGroup 6 0x6fc46a8adb121220c41e683cf12e632cc4b4898b156a366455e8955156e2b842a2907f128a159c8528a2f08fe11f43e087cb12d915160018565218510864b4898b129e2a8c55a8d99156e29cc484883f130a44dc210844f15c10a3646a8909073e0f3c41b8521051a13de4d083eb930a2d82146c3a3069a0b7c55a8d99156e34fc57085b7130e262c2b3856512fe454c4a440a3a18e235456d8909151629341b7837107420e8c1e683cf05be2adc55a8abf1a7e36644c880a307d60a3483990cd129e2a8c87b889b0ad615a44a081bf034e445441f84b70fb213d430b428d91aa2b6c484882f149a0dc41cf83cf107620dc28e861b0c2e15642b585690c7a13dc03385a9170e2e045c18937101e1cbc14644f787460d3416f86df062206fc4a089a487d723542b185b70c36185429084e72199028e46a890907420e8c1cf83cd079e1b7c4f389a107d641cc866894f12d227ec50b8a31148e28a44c589a30cc206044d388d512120e841a683cf05be1b7c05144c5926e23fc83d881f173910865d28bbb23f62dd2051cab71a7e0c440e48abf13222af46f280c90a8a028c001804b084228bc26287c10f9613da262c807098a13da1f5c9a1073e0fac4d3c0671b0d26865c38b7b16f224dc3599144933b07dc168821887d70fac5a84985926e44c21f5c51d0a2e20dc41d8abd1b862adc1a683cf11aa0b7c36f90b9130a0fac51749858dbe489c4d043eb956e34fc16f8311039206fc55e83a107460fac001899d134e27fc524896b152610844fc43eb956e34fc16f8311039206fc55f8991074626941f5898493432adc69f82df0622072455f8991157a0e841d185590b4a102c4c2804b019206044d08a31148e47644fcc66113f1261655b8d3f05be0c440e48abf13222af41d083a3130a19844d28a4723b227e640384f6934b261c4d089f8930b294452c8985134a27e605181810191279e46a83a107460e7c1a683cd079e0b7c36f89e720e625a44d1818113f2019c5a88d87a44e486c5d28d2b926e23e24fccabf13222ad46cc8ab71a7e0c4406481bf1a55279e55a8d99157a370c48488370a2e147429090b90b7a16dc04e85590aca279c5c38b7b170624dc6c349e7956e34fc55e834d0dbe279c4fc831100ce16a4913c6790cca2e924fcc1bf0392251449e8a9312ce27e4403842109ed279e55b8d3f0c7a1984528893d037e279c1884c4b80ea2fa4625830e84f7065c13d82548337066c0e7522593a61aa4866518991aa278c56d837b0f8a242a392cab71a123b1446a83a511c613d469f834d1fb20f3c1e690cd0d52462410b43eb87d61c92911c64d0c9e43328f5c563069a23544578ab7156a34246cc8cc91d8a16dc48481310c9a113c22591eaa4433394510521f8ab62c2290ec48f07ee10ea90dc5710cca16a28a0c075228125e64bc86b0a4330ffc296846ea42f3a6452191f899c31064670521599ba1642909c44f16c9484635f86bb007541fe1e7907ea41f30dc4e3520d80ce17c42d44d139052344a905c4150901482633c92078ade16a28d5c181235545163349144a40b19e447c42a7843e086c15382d0a407009451452018c36184c07d80f70c8e2fea288c7270a2147fe6a0851f090d47f60ce8254a3f719942b891b097df17845f751f9889e47de3b8889b0b6d47d63ce88c4a3e719641d488e4a2df0bd48b751f194ca3c546f789628557290c51b9135017a399a10ec2ab056a08728f7c28911c547b61688285074e238a140c21d04360a0416851eb879a0f3c46a894f219a2a8c1d3883f23d3200447151e78aee45f28cbd197163d479638f81f10ee5470e8e187eea3bf16948e7c3f9239713ec21d49538f32254a8cfc55d0b19466e07a8380a32f001c5b15195888e46e28c9c43512b715bc2ed85a48f9b177c2d441a58ae219bc2d44007800e2d5a0d0c1a5034101462ff8a56800f2c148e583a500a2235416f800712b6467c5a886531d8a2b1c4ef8cc906fa2434698890b02b60b7c56389df06f60ac41be8acd13aa00cc4b48beb138a266c3e6856122e203fc0df919692b70e9446a82df079e0f345a886531d8a2b345638ad1146e27546648a671ac22ba488b90732326256c34886970d36466c5aa4fed8f6a23126b0c34b1c19053e6b0830e800f472c0288007029e1a4434b869b1fd944262b7857120c53fb65aa8b530ae217748918cdb18f62ba48e780b5069618f43388ec501222b342d589d507ee2ab4643800f16b206f4396876d8f5231da0a7c583074a235416f876d1fda467c4868adb15b227546848ae916aa3b142fb85710c7a053c2d4834900ce0c4c0e4913f11893fb61d288d505be0f3c1e68ae90bee0d7c46287a90f3a1ed45ac8b5b169e07243898cd312de477c5668a7513aa27dc3a383130816019c2ac85aa99a720ec2268edd1add1db62c188d506961db48cf8cd28edb235416f834b22120e941e783cd0eda2d5432191951d89279621a85aa8edb0d2c1d288d505be18343b68fed12122b6c56c89d51a120c3c5568ec500ce2d6431e8a5d1e8e2d3c4f28b529fdb235416f834b22120e948f288c50bba17cc5a98b4f1fda2b3456889d51486299c1878cdf1bde01a486691af0a4246e62b285b69fdb00441a589e513a227546648fec93cb3b1432b88d500220f341e7834b2372476450789e4a3cb0e9416f879d227e) (ReplayFast.packedGroup 6 0x200c7cd84f111c14816160826e9cfb39f42dd4589861616228ffc5710b5947f607a8396a3f7106452842cf859e274a8f6c51d23870f9c25f49e98aba470a34ec69d23310ebe4a689e9075d47ae2eb85db08e1470e03a87249fbb23541e78fdc89db13ac2768e76a37b04cc0978e66a357070c8b8518b871209b28b6c6b7124145661d28ff2a2a709a43f7473d9a121cf447051498b160c428a2c84322fd1cf666b8a2f0e7a163272fc1c91cbe22ba8a1c17502de0e624d4d12d1352073289bc7170e3224f2898c1c922da0c4287cc1c908323204188889b242943de44d8590a1bb1c2c45b8706a18717e469b50b981e603bc0b2818ca14b229419688bd0f1d0cde19b8792a1371dd404f9114a10305b431d507f8836104c5fd507b939e2b1a820c52f0c713f6e0b4818c9e7717649034e578396395a79bc819102e00b26dac08d0649361e0148027105935ee2dd8f050ee9338622780110eea35ec2434cdd8f6a12c2667c4010a4e11da666c45108a62fb2655c3bd077e00b2641c8f711ea0ef41df8c8295a723dc47a8761029236d2560c3b907763e1c016850911e92a7e2ae90dc9517042c31c4a83901a470a528c55b00ea28ec2c84a4987ee11da518c5550e1d27fe09e839a93f70e5c149839c855b0ab40ce825293f334b41cd82c31fc9279e0f0876093b329d44ea89b18e8a269e44e830c934b15c490d866522f618d454f8638934705a40c549a187aa02e24cfc3d707292676272841c930f10642ae920f0e85261646787dd8fba2d0223dc72f08f525b61d5880511c5250e38c82e1145d201e1ac833e8f83301c2a24725874a19241878cdd0b1d1bae367885f12491aa639886618e66003a2a2c51f02c22faa262c20306ba091223ec06905c60c3a1d1c5a90b56052468f428d8f66005c25640f9914a4102070c43112b5034e3548d6e819f033c5af834d01f20f341e780d30c923f6a069c34d11aa462a067c0f9074a465c06980e1019e0a342f88b85069a1512146cafb15ea0d3484040cf874a0f3446a82df0dbe0d2c2a285ed0bb219845568cdf061e2ee45b68b8f218e004455b87251a1247ac06740e18dbe2d7c5a885f10bda0384574421790861e32070c34b074a0f341e788d5218e452455b8abd156a342469f8dc319923b144718e27190e1fdc27a81bd21ca03840088217121247fc1d290c7156e342476288d511c613d48a490cc842f42e44d940e191aa2dbc86692251add034e07c83a5079623548cb86df21162d7c5a8908116b20e8c57480d3169e22cc55b8ab51a1234fc6648ec511c6321c66f8fd9042e488c3fb84c5037a1c94669847c81a71eac146843501a618f433d8ec5137e2b343b389d5037a321a069c435236216bc45380e101a60d021d1c3a521022d645a888d50dbe02ec00c828d169e00444598ab7157a2ad48a483a28cc30d2c1d288d505be275c4e889db12aa277c5698ac11d8a238c27a88b316e62ee400881c91c72201410d821f23da27244e589c1180e049c8fe83808a8b2e148408b7e898b13d446a896b244a2a5448487c110110fae2e985331ae10e8e3928d091b8633244848ec5019e42e491140f9a32e028c5b088d505be0e8c1cf80f907d617f42f185f915d22d4c5a780751ac2156c4e889d9139e33943888591081610645ac881f0f521d7a07cc3a301f213141cf893905be34045ad90bd117e0d2c3d48b5921363cda1d1c2df07460fac2fe85e30bf22ba45a98b4f069601d42ad854516b207246704545927233321f5c93905be34045ad90bd117e0d2c03a87a90f6a2d645a781c908320c446688cba81f317bc5a840a3a32e028c07c8b6107d62d7a27bc4371dc90fae1cf834d21022d641a682df073e431c55b8d3f061e0fac0378075061a06f455a8d9911aa207c8728b5b15d217ec2f28b4f16a6156c2278d9d150616ea1f5c39f069a42045ac83eb098b19e45a840f996c22d7c1d188d5229243e41a682df218e2adc55a8cc9126e34ac31e86690cfe450c5aa855d01f22a1451786eb16b911fe3fb880f1e750e8e49b8e0116a1028e8cb80a316be0e8c5b0834d073e42045ac893705be0d341cf88d506d6207c1f5866902922d541e0855d05260a744578ab708fe28bc5ae8711220a1fcc3f7853107f237d21f5c81f1c7d0e8e1a683eb21020e8c5b0447f9a7e28bc186871b037a11f68728b5a87d70fac5b0442187ee10e21f5c8d5079a0e841d1834d05be07244578ab7157a2ad45398d3f12aa0c440378589128628bc4d889cb0e321c4c4ce43a3999e2d621b8c55d0c29028e0518b5e82ff014c04840a3a32e028c5a8834d02fe42041b88bbb115e1a441a683cd079e0b7c36f8ab7157e34fc4c8830f00ce486c5d286a90d4a25a45cb898b134615bc89185ab15fa10d471391ab16e905fe1cf817e8147465c0518b51069a42048cb8b6106e324dc33c915911e905fe0bf8b60851b155465540a3a37a028a0bfc9372409028e863839f01462d4446a8adb121229341b883a107460d3416f8ab71a7e05fc1469073219a25fc87b856b0ad201ec8c38940851b20dc1f5417f956e34fc539839f01462d4446a8adb12120e841d1834d079e0b7c36f828d244e41cc5188661084211f44cf8d87098a05fa23ec39f09ed10861d083cd079e00cc4e682d10746433455b8d3f11aa2b6c1cf834d05be10846c380670622))) (q (q (ReplayFast.packedGroup 6 0xea94dc05b25354f660f28764a7af0d7c02853d58012076c7be53d386b20c929e8c2f911514f3e2b788a8a79b2394374828b2797497c97253c999ae39da9e3cf350c614f1620284daa7870bcc1eb833ea78316f46518d54a77f0bac057835706854ef60048090a7770bac7be934500124c4a9dcc6531c1e3c9a8acc8cf22b1053e46783a5029d4ede1e59238a76b1a7c6b746e189021b8470953b3811a4ec61b08326a75f0d5419153ad874a238a9d5c36711894ea617d88a885070a1c1418218a74f0bcc6c453a58f5223129d1c5f70f524d72992c71326494e860d581e6a73f17d42d4539d811a16b29cdc26b0fdd33062bb8cc09fa7335c5398fd2a73307ec19f53978012025a4d8ca731a7e26c29cac8971d2537664258dd8a72727c41e85391907a403c159937ca71f0d0c0d681eaa71b15c476b4efd9dfa22b29c5c00b01213f4e7e9858ca7133afc48553878ca63c9a9c2cebb1e4d4e0e2fb91f49493337452484aea70313d427786eea6ff02d4032537d8e261dca9bdc2eb100d4de63fc87151c721d149bbc39f037a0c8a9bac33f26e706a40f3537185e63eb29b7c249048e06a40f5536d87fe11c29b5c5630d4a384a9b4c00902294d9e486936582ba16e29b1c55b1ded4d8632e88e4a6bf196c20a858ca6bb0d7c46250a1868242841a24d2587ae34929adc4191ded4d6639e841ea6af113c84d8a0aa6ab06c41ce53538afa22a29a8c09f0d5e16e28c7c523231d34a66cc8cc91a51302e2bf8c0aa69f076c194534d95b624229a5cadb15b228dc6848dbb0b194d2626c863097b71e6c5ed534799963c429a2c32700a63df26b9c34f189601d46b9534382f61ba29a0c40308e14cfe2018476a67b0d1c1168340a67722b46268746a673203c71f533782260e6a99ac7f90e893f9e07280989f1334fc68483ad062a3e247f34f1f8ca63c7c55b4e6f999239ba999c0810c1104a60949203a4061502998cc3b15ba3ca2997c55b1dc14cb62ff85f301314cae1fe843ea653044c31c53279b32384a992c6531c1710647048743112e382a991c3fd08754c865398a40a63f0ff4965518785c2461a174c94905d146a62b991a8a63b102c3af4dbb881636ec470531b85da22a2737ce6f068d4c663fb888ca62f02342d45315895e29242584fb3876e3eca8e5cbe323954c4e1a1925706814c460058092a61f09ac3f95307864e0c8c0a29306a61b0bb4191930b87660ed4016530985de1cb419383230ec21d8c0a28509260f0a8401653058d3624242db852108ad426e6428d9923ee16dc2de883b113615942b3909aa3ef32146cc91f6a6070d8c1b28018a5fb15bc97e53018e5a1d9297fc57f0d92043c31a52fd8bba169297dc50b029200b24bbc56912ed4be64698697115a2adc55a8abf1de23bdc5168cc914ce106c20c8371121a445c3738159056e3eda97bd2f10cfe3e1469d92f5877223da837c61b0c260564093906ea5e7266c07e52f191f223d41dd8d3aa5df206c1df88f8a5db29d44ea89a70e8d4bae2aa85ed0e094ba63d092e784021e32722c8031c8927b61d283ab07a227b44b152e59bde1b9c374853d025626ca85bc8d7216d4b8e3328f3aa5c31e343c5845f25bf082400752dd804a2a5c40452db8e7e269a820c5712082380a96cc05f20314b5e32a86e8a5ab229c19f834302e202e2667c4b1199e12b204ac05901294b4e0a28090a5a312846f852cf864e01647be529d83964a728dcc3e523714b360a4813d07314b2e284843aa593234c3528908a58f17d404852c589f6136a8c5c29323154b0e09d8114a5831c6c4fb52bf905e1e4a95ec6791c7d4aee148826ca57304f408b52b7864a0ca41b181e6a56b1cbc3c952b38d361b9a958c92b11e9130e653845109860fd2956c713255e4ab495892b2a55b31fc52592aca56744545f58219050a301a958c1f322b61dca957c1c7255b07045fd52ab83860b841884ced99da1642954c55b254f01d467152a5816e0d02951c72f10b2454a950c855123d4a7e00890fb248e121294ec96d07563e2294dc16b01714a66434870aa52f1e846ac4ce38832338c87c52958bf222fa949c44f2523158c34985b6a51f11c42eb528d81360d1a945c44f2513106483447018e0218d2943c6ab12194a1605b8346a50707cc6ca4071875a01c418a52818d5a35ba93fc6491ded49d62b19274a1f3072487c889d190149f64188f10881f103c38b8746a4f714ec255527990a60f4c4924dad813636b293bc66911e949d635285b8a4e72574009527192622482937c8d30d4a2432936c8fd10ee23e2935c5630d2616e2934c6531ced499e49688c0898b1e9426252658c62498e29b87eca4c3216c3658924a4bf054c0aa890ca4bb24944368920a4b702bc2f28d3ca4b3062c3865257858e083292ac1ef068d494e46788e2a4a30b8c517524f82e608341a3524d91962392925c33f068e02bc1b4524982c23652923c5130a8543de20c90f71c3149161db8328a48724b4490524191962aa291fc649247b2334472523b8aba19242c75239873e0e5a91bc6531d8946962ef91a4a46b1e843c6523384d20e72918c51f0ee148be13487f4a45b09a41ec839ca45709bc1cd522992622472913c6ad089616da912c7a51189488e33285ac947701d451d8e1ca26301d4898414f829e238a90ad17117d5483e41b896ea40f) (ReplayFast.packedGroup 6 0x54ae10583dd067d54a642f88610075549e7ae85790bad54961eb8924a8b71ae4a2d55239092548616b888caa3f0bc4177800ea41f1fc43f681b904d9482e41c920e89db13b4905551d90621c6c7704e7d8ab639f445655199eda4f9448f48f391e65462a8dc0890649546619280891a75545e1018342aa2b192430c5513805a5446441887705455436a868634aa1f15c4701950d8c62042c608550b91461fd452990a2aa1315fc007550786be0d7400c55058bba336a7f4c3b91fd1540e3dd85f306ba2312a80c35505d64c1a4d1c70f13461c12a7fc8d911ae2cfaa7ed2d503f6003aa7dce0129d653daa7cc5f30f6a3cb2a7bc8f711ea1a0465554f587060dfc17282e707520e9c5fd54f383aa1d8aa78c8311e02391aa77c1d3064553b647c88f529d7209465550e78f1a439c3c754e982e605d47ce426784ce00eaa73c8a703ae0ef419454dd90c2247a826d4dd077a0efc82654dd914e0ca4a6e859b1a2623f2a72c8810e11538e1cd816d022d53861e9803aa9bf1a4429989090f2620c45c854dd914e023c19454db8f323682a6ccc2711f9535e47c88f50776344a826c8a3005a344c82654d59252534c70083b91f0d534e49492f0a9a30f5c9e18925068e0d6c80c52f7926e4bda634c7151c721fe463454cf8ade2d4aa66c117005a05b41dc825f0729532e1c9946aa993211ca63c8490075300660087ed0fe60b14423803a997f183455d8cbea98b02049cf54c385160eba95cc39b072a05b495c54c18ab62f92a5fc1cb18fe0a2c18654bd8f3e2134a5dc4630f2152e65d2926f17a152de38987429d1f0d6c74754b5901e1fc2a59c6710cda00b2a58c8a70ae615d419394af83a6003aa56c08d0282050c6da88a70b5152461ab808d29214cd638a9334a9570a740f554a9873a04ec08b54a786b6436aa52c9311a5d528e395872d001d528665588f7293f0a7c194549d8d9a00ea705c7f91c15526e45185090a1616b2a4cc1e113ce1d8ca4bc509260d525649c8f56a92732d493754919b6a0c9ca47c29d291b05241e3548b85420a7c1955489915a2afc5338ab519922adc684869b0ab6194c79488c91fc61ba48089117121a497c15b8ed8a90f194c79554858f4612ac25385ff0031520e40d87eea9030eec1dc8387005a30ac2688636a533219c94c53e186861e3c9f0878ca8ff14c42bb863b198218c4a3ec13d27f544461ec8395058a24927f8c1751fe1108e21191110dd951ee2d485ad0bda10eaa3cc6770cf600b2a3bc66d0c7151d660f9473a8e62f444668ba6a8e723244698ba4a8e31fcc3f682c504d951b63f6946d0fe151be42290450fe2247ca36c73728d70b0c13654698ce619d4a33ccab15094bbe97788f4a8cb051c1925463886a46c43af87631596142ca30c29f00593c1678285bc9a8b229445181731a89517e29683ff09b5517600684d504dd516e268802d0cd6041431a54598f4a1e32a2bc0b5068d51560ea904aa8a711bca28c00b0171513e4308924a5f318fc2ae92f8a7f705ac9fd544d8e1221ec383544b8e263862a24c13f031551060ba9440a88f1e543c654458c923c9a52ac4190901197e38a8e390ff23cac41c87451c8a04cc143894d180e29545f586a10d56197aa21c7990f1951060b68634a87f042c1cd543d88c2173aa1dc831165d4f7e3dc93dea8730f7c7a45437810a0192a1ac6c1189d50ce12582a2a8630b54447542f83de4df2a16c71517c902ce059800ea85705c403254298fee14ec44452b38ca61a6c617855b11922b6c56c8adf146e290c6848a671cee399c2db8f2711ca4acc20d812f08a6201490153859122222c29d87f7270a1b9a524ca49047708ec00c54278a4a02fa052c0a5001d50968cb8b1ca8470a3c16d54218bce4c7aa0fc1fd048950762f185cea83710646cb541984161e32a0bca2f15b2244a75ec8cb1d7a3caaa0ac29d0729504e0d182548b7f1abc486815d0b7d504622788311b2d503e66489f5121a242430982b70a3a2a82a06c7152055502e26b84d908dd502620c9407889e365aa02c4fd09b9500e2ad907b11c150065a181c916054ffe31d8631027a04529fec0270d1d4fee02d8114a7f324849f0891c92f725ec5be864917354fde2af81c317f94fd61e2863b0c6204f4283868ea7e707fc19f53f1831a063c09f801701dd4fbe0a283c8a7db0d741ce81b104194f9e1ee93e6a7d71b3c9f4c85b12394f9e42e891ea7cb214401d53e3895a12bc280843ea7c305c463953df802e091a9eec2c900754eb605b85d0a40303d41ce513191b64802051c2fd0145033e17e80cea05b0d2c89847258aba1c92625c34f1895001e17e80069caf1efc8164ac38ffa395a344c2f715851a1634280290d1122862b188a092c323244b052018aba4802051c901014527b61d689ec819f083c0674e0b8e26382a392c2df0e4942d646790b4800f240400350e391a2438a4f4c2df13d1397e1a68e5ea3e7233c8f944f7904213da25ac56f0969467646d919ca237235c88d50438a6e410a726c71b1c99416645190589d9b15cc766536d919e4eb2974c84f25d1034e46980d2a0931ccc824530f8e6e4c3a95ac855256948262ec9208933b0f9c4ce499f85e6267a0d0c27f0341436639590d8a1470b04851531f8a5a4db23a9c753263d462e0db918aa57706ac95d53db895a149c2584da19b42)) (q (ReplayFast.packedGroup 6 0x2cbc0e48b14a6432ddc5e88b99178a113c81793210b79544e7c89041070e23f41e5840b07ae544c348852f261e5754af095d30f42371c6b355d39f2241041c395130a5e4c3c1eb86c50d6a14a429b95d2abfb22b45e38bb9281a2f32af0c8c911a22f22ae9c8fd0072003420595ef005610ec3cf95e0aa273e44820838711fa0f5c08583930ae200341e5840b0c62132426b85310a4a10ec01684a10f3e1ee4afe87052a2606f40eb95db2bd6359c833960317762f24ae98bc2ac07576c4578ab7156a29cc66487472b825802afec02d001a10ec205943d2bc323f41e5893b111e0a5caea8d672bc257c66b3910d156e2ad45398cc92be22f2493e8bc2abe35804ae08e5716b9578698683492bc222d26b3cbc717722f045e6927d1ace395aaf0cab519922d74468927d2bc62432aeacbcf17a222b4626902eaba71d1c6b3927c99ff576cb0295c1267633fc5e355c1976e20c45da55b992621c127c8c00d1f221ed43d4843c9f230be400683cb2b721cb43d5875b0f5a1e5421c802b09f6140498795f11f221a4435a85372b8235ac47e8385037607bc5b195f92be64434aee8bc6ab8300e4af755bf979e2f445c495d517653e46adc95f1001a1eac21c84fb261e00a43ca87ad0eb61cb417c800907965704ae986372b7e0e4c1c3882f037657a40f78b632bc22f345ba8b9717922e1c5e19067089e234438d8f9129815786b008adb1d3234ccaf095f3915a2f02af8c7ab0d962144ae995beab7300e4006840b087e0f1421e802b0a024c3c3cf87b92be6228caff95b90d6a14dcaf881ed1ad657baaf8c537007257c434895db05f20f2c1c281bb03de57bc6b595f52bf222b45e395dd178157e655a8cc9121a23445ae55f5abea2cd2adcc00d078a57fc205843f005200ac280843d0f3e1ee4af9857711464c3caed84a10796570431b95b907260e1c417886d0e0a580c0de95f92bfa5764b02c90b15b629d46998747115a2ee2b01d5db05f200241e595e9037607bcaf5960318761dcca44d4891785580e56e8b612c03576448555ebabd62f42affc6cb10a256e2af9c6390c620e1c35a86cb0a6e57caafecbcd2bf74cec5dd55f9979e4cec5de55f7abba2edaafacbcf16362ef40e4933aabe700e4af8c8fd2bdf0b6caf6c93b111d52265d58bc117022cb4a448b90abd72f3c58d8bbd2066397c59a55e986460ca41ab8092abcf0d8c19155e597a22e5c34d8bb0ab97572c5c755e397561a6c5c855e19c8e577e3bb8b71089e2e4aaeec8d129e1576e79e8bb70e362ed2aebd5d71731576646488cb1795575e5d99269171157563298ef6aba71cb49b855d1972a1a6c5d755cf8e6622a2ae6c1fb0375572e34d8ba8ab93194c5d455c786460ca41b08092ab8b1c5499d55c38e664f42ae0d5c109925362ae0c637070e23f2adfc75b0e5a0be4006843909f6140431b8539072611cc3c081baab7b23845a895bb8ca62d5aadcc6310ae210fc21e8501091e14e2adbc3bb005956d624e95b38a0210e2ad8c10b028a0e6aad7c02d09a24112ad6c2ed0fde20447f5943fa61650faad5c17102d60e72240c44f0ab612045098a2094fb29f49be55a985f60e729a4c57d2691569e45187270ba61744ad2c5332681568e0bd86e92b43057c066559f83e620d43b953f7990246342c993f70b1949161769244ab3b15c48208f350c71566e2d68067131d5666447888905720a3c3d682daa83f074ca0f4ddb8aaa376aacbc7ad2931565617389ceab2721544925591914a0c9aac7c7270f36075463a558da99e177c98b558b8bbe469404685a90a0e3e1c65581dd0655469604691a4a0ef1c9c3cd878c81ef03dc83b5589925253eaa6dc72729b555b60538368aad71c9c3cc9462a0bb05bc179839d1fe20a4c1374cf18d9e33c448c891520ba1b443679527041655b445282f52ad555b610583472ada1734824552785ee00ec105945699e3327c36786d110963d2448f4c9faa4e327c6785527aab6549c1ee83df22c5549eaad82f7124a1e24a2b4c9f993e2494a2795291f3a4314a93800e993f0f741ef8917193e458c00787312aea0cf43c94d2f815e17942ea8d2f123a0f7c6395587932a03f2ac2c39d05820d1a623c853188d50f62ed943cab0707fc1a355818b562b2c048557f83fe0d12abec5ad01ae1692abbc6f92aed55ee3d3845f17e155e61ad9570aaef1bd42d255758076119ca93557387be02c41a354bb90be52eaab8c3df2adf02ac1a25235909648d2392c075166e1c945b05529816e54a2ab6d28528ae54a4354956baac2003a942c3df250955a61ad801d01d5559e236956587a6558e1ea803a97b71c9c5ed4eaf9d5e2adaab0c46b0f25557e65680b50d51405e76985db0a52405aaaec2bd111d319629b817518c9556e05a857b0bad55664269557909e00eaaaac89111120a6c16d55539356259aaa8c6d1016e0f7c01a8f9d0f12549c2eb857b001d553e26c9470aa9b0bac1aa8f9e993f0824399803b10be327aaa5c2eb06aa545aaa4c20b2a8f458c2eb554590a64f92923c485248e1222aa1c39f0655550600c84aeaa7f0bac1aa93f2aa7b00b421b85a4aa772db45ba8e3916e154e67be8093004e079aa9bcd091f7934e61a88011116a34e40654c9786a2004464b55358f1a54ce1058da0aa63149c2374f8f85b63e3aa97c5f128f216a2a96c1db064d) (q (ReplayFast.packedGroup 6 0x593e60593c72c9d5a2e1788eb294232f3c5bb8b1b166a2f145cc8aff089e28445f4506996e22c545df8b9320d22be28c4d27d168a0b7c1d2918926d95a0e2ad951cace313ec1fc8438a2271744b389614a13f5a0c37e874f19fe444c1f08039183e3cd484f88fd0c7204ec8df8114acd72d2459882df06f9427e67f8c1f0dfa1d3c84f842f237e003ab22c087010a0f0c151802ca13f1bf43d496450d225a0c88983e1058e0b2c01c96430dfa1d3c1e5968b2d1a59ac3c98b631b8e427ab46d1132c8a5a0c1f082bd059600e4359962f2bd95a2e67f86fd0e9e307c76b5069889e41a2b44c2eb268a0d0ab22d68322260f8401c8f3519fe5912b43cbcf178e2dcc5ca8bc124fa113cb2ece9b1c99444e88996832cb95a163a78ed6ad0700dc79a9620ad032ad4664967ca13f2e145a48bc7172a2f0459882df0ab61c6c84f927cacff465c5a6567d96ba59ee93e8b5aa2271bf43a78cff183e22a431a863100c24f1a37ec6fd222633fcace8113072215c445483fd001d59e61e5840b2bf94f1e1fc800ea2271bf4b1b857107964f1c47e959d11ea40f409d81a5022a4fec25088b700c2473c31886911232590c1f082c706860d245b19113121959dea008b1cace71764b39543ba8762cb2b3acbb9178e2f345b99411972a2f043fc9410a0672ef45e88b9916ee40cca038bc4a42f485c56d55fdabaa243456d8a751a6657f2b39c5d119b600ecb38c0b508ce003ab35c48f2ccd5766b3485a8a78f1bf4b1b95d907c20b2c15e93c7007259acb36966fab3a40f490d566d8dee1be4447566bac5e1b6c447893b1e8e59a681e959ca78f1bf42b88039278d599e1fb846eaccb016c05c5663957a441ab30cbc910622f0ab2fd62f111e22dc49d55d98dfa56740b695d92cbb1b2c7a4565586c20c92b17c49f0a02155aaecc6fd2b3a05b481e85710c6213ec1fc95d8ac53220c3dc81e907860a8a37ec6fd078a58bc67f96550afa58a2b2dc1e9054559666648d99121a583e44b88d116e2583c5df5657977a2f2c38a95f4acab0f14b29d5090c725946089800eac972b64486562f99fe1bf4b25962f078a1ed421e857d07fa18e4b24c391115158beb2483c52c420f2c8e8840b2ca258bc01d5651878a302cb27cc0d0c61592e1e986fd99fe1bf4b255649878a5884b24564b878a5884b2583e0ac9b1ed4b17564b878a592601d96478d96591660f8630ac5f1a4435a95d5121a2b6c56c8d331a1222b45c28bb9178e2f34a438baea1574b0c47e46fd806a0f1467f8c1f0c721bf431890ab1562128415e82cb007258d4727962eac87590c46a88d1168d590e5a688d9179558be44789370db6174c9fd813b11f942ae48c88f48dfb0f1467f8c1f0c721bf4318503d80aa589a6b3d03d169623645e446fd806a2ac425184a1057a0b2cb1a840b111e1e7c3dc87b5079624646b3962f0d2258ec5b1893b21560bac48686b30dfa06f456d8d33115e0d24b2180f1154a01547be564380b602e4b1380f2ac83174c36d563f977a2e245bb8bd1178a40cc9928bb2ac7b40bc5e8563b9ace576c83395eb115e2adc55a8a731992242cae0960716c12ac621e844100162ac2b1ac49f0a0211027c8c02900560f1a727c48f07ee10f267fcf911c9e33fcb1b94e09f23393c67f963700760b0c6a496350e5a1d6c7c856398b8a11bab1bc17502da380ab1ad6350e6e58aab1ac03519fe15c400680092b3a0454b1380292bb3582c21d4cff9c9e003467f95d90e5a1d6cb1a803b022205d431b8f3509a25822b1ac2f9058e58ce13281baac5b0f6c01d55d999fe393c1e295d902ea5382b14c8fd070e18e2aecc637022253828e8d5d92c5933fe006800919fe228c3a7843f078a00a48e8863099ff393cb1487ab19fd58c680f88d5169558ae16582c30fdd3e4617a81ba99ff393cb14849f091e0034205843f078a58840148f91001200ec08a82cb0c6e1fb4b1586390aee412436d87b51c7e06f41e58cff2c5f407cb16d5e117a133feaed8d67267633fa6b3cd67179d42aeaed869119fe1d1c5388cc9215533fe67f8bbcac57002408a863700760af41658919111d58a6006843d08721cb43ad802909f63e467c8962182ea05b431b4f91801200ec6a48115058618e445381ba9c9f393c7c89621094200dc2b88009208216a4b13c139022958867c896210ae24682b12d1971695588e664927cac4300dc7278f91001a002421d8029022a4102b0fcb99178a39245bb561d97a22f24a788bc2ac1712842d44d7f85be35fa7c8c00d1f22582c264960899db33b4456561b81de03c409f8096ac331c6c3b9561797061c6c5c056158aee173ab09cb8329e22e02b08cb3d0ab62cea319c00d001215dc3198115005210e4250848f0b9d582e01b8e4f0072582c1f0560f9c262e4ab06c8ad178d582e7c88e4f006e00340049513022a00a4b04c7ab08715726ae48b7e9f23393c0068f90aa271b2c31b4f91878a00e401b95ff07c1393e17c8f910ae231547c8857105f2003420595130f6a10ec01584fb0a0257fc73a85710c621b1429b8691261e41041c388fd05f24f440da8e4ea64329d474c96072c09393e3ce95db0f6e1ed401c83cb05b6223c45c83430646026c99095e1121a2b6c53a8e992c0a581c5ba8b971792393c5e15607abb6574ab02cbb7171e2ed45b69603889e3932ae9c7471cae) (ReplayFast.packedGroup 6 0x39fc1c885072d595b8e8b39504adbf0bb4b6f56ad8f525ab2b70c2c3057a0a8a915c3d305e648aab26cb7f2c9a2e3a61ec3d918795b5613187f29cff246c73f968d87fa5a32b67c539007539fe1c885071cfe5a6e3d687b9087557c65c9869b175955760ba969aa5a33084454514fa29e2e3a8e5c74f115139fe1c896d50cde141c48d85a32aba1d6cb4f8795086a1d3c33291cb296619c4968840b127657c49b8801d07960f540c68e7f14225b3c13187f32db3135c01d56cfad0e22b455e8ab51b863324b2c906924fa578aaf8c0392d9d55761c8850708761e7c24f91cb2daa52cc33785a30cca246c205893b2aba5b64af856df85f207a2b6ec8a50e6e59e2af8c3cb07aa57c413196db8076532426b87f0abe357c4aea56d9a9660bb4985969f0522075cb6bd65107353ff6365885b1ff95a7e176969eadab0e44821d0431bd55a5e0b8803aac7730ac1dc9180a3970f5c48dc39112361d3cb1d962b23960034b4b96a2a5a3167496856d1a32e2cdab66cb491d8a2cc2b60c571234d5ac668688acad4715f4b5156a791524094178800ead47002c26c96a2ac77246c3d496d11236472c21784292d4e05d41c8875b08165b34b1d96c10cd25ac2b60d643001605d41e587ad2d8232dc35a86f50de65b2ab60c63d05d65afcb60563b92365a9c0ba83910eb61b14359803b2c5e0b0c15e963b18560a8c478955cac775a9c35996d12c755b4e335802cada35a9c0ba86b712321b2c01d96cfac5e5572b1dd6a70d8a58bc0ba963aad9b1e5448d56cbaaba00eab64cb870ab62e5ab53c3912396002c2be96a6ad872e0cb618b88ad8f2e1c5cb93631799588651b8d332c415b165c28b49178e2e545e08b310ab639dc38d82df24415b06b4396c101260d5c1918ee71d8e2e1c9b18b96ad8749f45c056c19b820ca41a488af156e2ad46848cc91d8e2f245e1927d17a15afe0a3814906515af61aa8dc0996f359c8cb8b47168a2d245818b4d163a20c41a68cb6ad7711c401b85272c75472e8e5891b2d7315c4b5bc74f234d472e48d839120871eac6f8502ba32e2cecb088ef6946b28d473b4cff86ae370248dc91b072240ac30f909f02ea33fc1f0502b92360e44815849f2396168c21390430cde19942b887b52c7646ecb5ac17102da003c17b8064ad670e9458f567980ca003a821c391123640ac24f8507243a21147fe9438a057141c81584409bff427c01d491b8722410c332891b1bfe05d4b3c96b18db65abe01c83e0acf30e44283921d208615c42ce96790ba61ed499183391b1559e66ff869112360e44821866f1ace59e2b1dd6af07c15576165955c9bff37fc3da96b09bff410cb58849f12360e44205866f0cca52cc2d1879f0f7257546b383cb127658ec1758dfead630e442839043205715c48e796b1087537fe6b38dff111e0a5c14c82d90652398a6ffc82f12162b6c53a8d33115a2ee45e38bcd1bfe40aa731d197168e2d0c5a58b492cee1fe473156b180165a8ab57c2bd059657b2b52c5d527f618ea48dc39120861994b5286cb2c5e246ab56c7b50875246e365891b123205d4aae803aad57375481456a5a08615c41c896a500165a9e1fc96a2ad4b410c2b88391296619bc283840b08760f74b5287b50c7a469c3cf88510e7224740dc81af11060a8c1cf8d672d4e2ee45e38bcd2d53598c61b8e56ad4f22b455b8d0911ca2d82b52d69b00755a8e37e863aad3700dc0b68f350c75410e1c88507078a393c6f5932b0882002c2be84a10dfa410c31d8cff02ea15f41f0866902ea00e4b4d86daad430ce4454569b9f5a0ce42e956998ab63cc2b26d363177158de53c8c3719ca2af4b10c8ad170a39dc5ca50438722141c2208deb2c6a0f141e5840b1ace410cb1081752c6e593401d56378f6a0af4165803902ea58dc36d86f5111d58de15e82cb0d6657b2b10c39123970f146f5800b0dfa15f431d504380161bf42be863b19ff1b2ca1c46fd827a05b408a439199fe1bf4821969b0e9e58ac8e5842f2c6e0e44b48800e872315c470183911b11472e37e969b0e9e58ac8218cff239605d4b4896210852003ab10d1cb20861bf4b389698a3971bf4b4d90432c42472ab4fd30b06515a6eb4d963720865a7cb5096910dfa33fcb518427001d5a8e8e79698ad430f4c821569fa0861bf467f969da692302c007569ba0861bf41e291cb2d333194b4ac7ed0fe2228c1c98638a39718c431b88a307261fca821d1cb2d2a10bc67f96370dfa1d3cb1590432c56401400756958dfa472c3a7962b19fe5a54b4bc1752087410c01d56958dfa472c3a78cff26921eacb2450058afe401401d568f82da003c2bf8634ac9359c4b248438ac431eacb3851cba39633fc37e96212c6e0f8467f86fd2c4258dc8e5857117e600eab22c5710c6218d48e7903d2c15472e67f86fd2c4258dc2b8803905960b0c15e962b213e2f8c8e588a509a2003c250848f093e53142d4903d010e014c0428e0319320f7436d968f0f7607a44d189352c895a3e2b885a91c7e014c04382bd05860b1c1a19645046e0da2b10c3c52c42427c01d8c1f0c62410c29b932b005651b2b24c02b28e1427e165906128d91bf637e909f0e9e5a3c2b896492b395a3e67f86fd2d1e427ab49cc0b278e18c2b47c7ab2d1d5a4601d852f26515a3e3a782f326a659c4b29568d85e64d4a994c57f2651)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cd26f5c293065135f67c88328834b5bc4ace85a90d9a40f206fc3911afa037cb7a848f034a5a6c3dc802909f65bf431c9727026a23f4818805b1e1a59bc7c1448f914615c483683c5204106966be97250f3e123c250839101be5bd460a906d11fa21b449b8deb0862069465597272e3a05141e084d722760a4ca4188a52cbe1b6c01a924e9bd75bd421f83c5005200ac3188639026a483c818805b0072590206fcd7d0816037c45188a70ae215fc6f5843f087a0f14015879f0f721fb43f9902128e2211442381ab04ce5c8c35c9706ae4742840148f912bd15b661d28380acbf174cb14c053001d1f9639b82670fdd037eb148d7d0816037c2838deb0b4652ccb79843b2d36127c3cf965f2db220bcb9187e52d4e4282b94c00f01620192b91d6dd001e043c31d869102e65cc41788064adbb1cdc13087f2adb3597c49d970f2276223c007828f0fde02c4b6e565f92765324447828f05aa5b643f840dfac5235f406f969b0f7200a401584fb087a5bf431c9727026a40c400494c90fe209b42d4803905ae59b4b2f5717826a134401a970f1c0605cc35c80652e2e57bab87c105021e5ca2ab6c16b021e0d1c0d8800ea98f0d1c19f956d001d037eb148d7d2e4a1e7c24784a107225c8c21885a914da2ffc06f94c7105e21b4b9586b92e1d5cc68cb8b4916962d34833901f1e055caeb83970f96be59164568ab51992392e5b18b5316ae58c472554c788165c7435c972b2143465c5a48b432cee2d1483388af189a32ea06fcd7d2e4a128424796290f3e29b45ff83912e4616a4b9384d70862127cb2286db298e5cacb9883c30e6e1facb8781e9005a5444151870f13460b5406880df21415cc63f782672e5e097401d572f805a5cb6042800eae57023c0439729ae2e00b25ffc5d3115202d45ff57278c625c6c31c5725a39e1ef44218e90ae4710fc1e28029005618c431c816f1e1a4feca6487f12e43428c1a356299afa58a4283921d0876127c7fe83911bd652ccb8fc84524ba1b3430f906100755c7631a8bd300aa5c5e89d800eae0b40f4194562994da0e446be925d0d9a211448f970509421ee45f988a90e6e5c3cb8b84310b5200b481e86392e321facb145719810e003ab8bc3c500761fc431c82c12e015c3e014843f0b52022c047808506d2584ab82c3911afa21148e7843b0fda1fc431c8029005622948519701a7f60d1aafdce13168938565cb8bc31c262dd26bec391081657ecb218d7d0ab2229c2b885770afe37ac21f843d2c6a0f1401484a10f3e1ee470a88f511fa24dc7c197050c6e2d8cb8081ef2e13229c1a3833f06ae4b62b82d3fb2c860d1c0f78b632e035c045e38baf17822e5434d94f0ae0322b455e8c3b16ba391c5ad4e15805600a4b8086912baa385435c86b52e2e584e19f800f1cc7081401d4e158d22576cb21800f1cc65c5c1a0833f03de3814b0980672e1e2ee45e38bcd0ff23852b80c637022a00dc01a816310c61c1caf74d7d9afa5bd471f8d7d2dea5c14b80879f2bf61ee4b7a97092e322d7ab8dc16f20795c66348964323c722b48f18ab4ae2b2d74b85c83116b55c265a6919711fa32ac1df84fb0c723ab481857019afa5bd4b828391239e10ec31c802911fa40c49fd8f8300aa0184b37d0330f7a0d54b5e8227068940ce454877d068d35f6afd97012e1240cc250879f0f72102c5b186912c8659bc5dc8bc7179a2f0472b88311af959beb7986b92cde102cb7986b90d6a2d8c79a843f0c7200ac0148691206240f400481e71f22442c1a4832b20cd442eb21970aa06757ecb8097092de60e4421d802900561acc35a8f350d721a44b21840b2e2a1ef431c90310076002416b81ff04e60b34417903322162422738ccc91ce15c5631c93fb1e1a00ecb89c20b068d5c26b8095fb07225c24250848f093e1e7c3dc869108165c4cb8a97172e3229b47319491262d5c5eb8b8b5eae335c645368e63154e003c80c834503520c9c2d1808f20625672b8cc6c50d921a2401d916f001d5c5eb2183492e175c2c457571588165752b89cdeb087e0f1431c802900564fec0b785d32e231b6c01c85372bdd5c2634896430816473c21d843d2baa00a4270947720624fec0b780612e221e84b8486c52b0600eab88c7bd068e1df45628e62ae1f22b46768ab70ab629cc5c78b971cae2e4ab86cb5f115a5c2e55b8ab514e633244848b5d16b220c472b8bc2ae1359d4aed88ad156e2ad46998a731992243448495c126761d0c14496611cae2d1c5c98bbf175a4a0478a90ccac7b2ef45e58bd12c7a2f9c79557078942127c3825701ae025bccb82c6312de20f12b81cb43168e59dc38a8746ae034fd45af96f12dff18f4b7d56fda39e10ec2838630adf722b4b7ccab72dd73424b72c91b16c157ee1c8840b2dca15c42bb925d1bd610f435b8c150f3e1ee461f8c1f2bb6229c8b78205068e5bac96c8bbb179a2c641ab95faadef072459956f58cde37aab79c6651bd55bc63189645006e3cd2b77ca751a66395cb0656e587225b9492e86cd0d96469cb76c739037200ec0da8853123e220c16655fb96660724afd56eb96ba5aa4b74cbb916fe2e3cae49362adcf30dcb3156e58f3e212c8e7843b087a247c4928029005651dc44186cd0d9604547868009007609cc166877d1151246e5ac8f2b16b90e4648d968d072139fe35a85388723) (ReplayFast.packedGroup 6 0x5ab48e780290056141cbd885dd0c6218e409a90310db600247568039108e5eca813c039204d5ece13687f0af6315c4b9385a8af5f082c19f57ad81be5e7c2f7921b2f225bcc2b887b52f57473cb9357a9ac524c4abd3c5712e4e567479a97a5806e40f2bd1c0df072224b492e8c6398c6247abd0c2eb06b2370445481af15495e7e06f97912f3b1ed421e57918f52037abc5d6c117015d06ba68b96ad835d045e1516d86520c8c1b280929e1b229c31c81351e1918ce497916c81bf18cc06f874f0f565b046f857739c8e2f1ab9ec4431c995c2e80f88e4ad0b1a749725669a03e471ab31cb5126c62d4a52dcb6b171a2eac5d68b0f14b62ca2b24cbc3172e2dd475b8bc8abb3471c906c8cf166d471e472910fad662cda370d10f159918ce06f879516be471cb2480df0c6623f43d595d90dc215c421b959d195604ec9fd87ad20ce59fcb219197115e2d1c59c8b45157a20c438d8c3b1e0639346c686910886175c59e46e18f561d3c205967108723e0c370920d0aee18e409a97731f5948365ae920d16a6156c5a8520d96ae2d4c5ad920d169d1b865e28b771766547c7d68b89115a2ad46cc8abd1b862e648b59363089e1b82aecce3f0c6532de88a8774942315dc35986308c67471c06f87950f5a1eacb3196490eb60e4450886332cd257648cb8cb716922d1c5818b41168a2d3458e834d10621c6c863973d157a058434f8c3b2b3e3652aecc0df142215dcb4246338aee10e431986910d661b1423895d9232e59fc5a48b4716062d1458e834d10625cf2aecc02905d635f41ab860b1f22174c05a95e89afb0bac86d93ba992b2f445c48bb30ca622b455b8cd71a12164cbc588e48c6710e401496710aee18cc31b93fb1e1a175c1a3847100720832508d1c701be1e54b3196491afa28445af8c9516c5483634d951c992b22b455a8cc916ba5c2c7254a5b8e360d342278c949423183420587ab0f2a1eb42b8979f14225e4420587ab0f2a1eb42b8860d2f3e483450849ef90621c6c7268e4712120acc28f816112d2296c4f786b107a2363458380cf1641483636f87ad0f2a1eac205860d2f3a15c42f895d881ab0cfc06a834694232d345e78bd116362cd41d282df069a263c9068a10af3f1b7c5b18b5f2f365e72662c831198a3632bcecd67115a2af455a8dc3187633248348b5b1c9a391c418927d05662d3c226890902c225a42278a5b0d615e6e2f893169afb471c06f87950f56598cb248d67081659c421c80291afa56fcbcc86912f2718dcbc98114af335e54af988ad178e5e5e5b98b852d062e52bcacab7156a335c66489092d6e20c45e18b91170249a45d556b797922e4c5d69269170535f606f87ab087259c48e387950f5a598cb24875b081635f4b5b579196922c5cb4380cf16615adebc896711ace2d7c83396b70d225c5478156b78c6e5adcbc9c57f0c615e465a68bcf17962f445e28b1b22d62cd416f834d248233aa6becd7d00ce40f431b86912f221a441758d671f222d7c19188ad06920d5c55e8f031b865c2c8345791978a2e245bb8b9922d616449938a329afb0bac6be578f8a6611c265cccb921f559a6b3492e2af1b0d24195578b873e019c1945789968e391c5a257878afe5d9abc1c05b001d598eb2491c701be1d6c3a780371e6a1eac3ca87ad2f06598ab0fcbcf17962f14456871b157a30ecb0f5663806e3cd421c85012cc55e165a58b410ca62ceaadfd16b2b7d598e5368035005609c401b88632bde1ae431b810f001e06ec5b181ef16ba2d6c7238c3b2cc55e0e2b88134aeff05ccbbf5781aba22f3abbfc16b0c6d45ae8b58b88ac93037c3a796c12c915df6acc87eeaeef1ae4701970f02c621b4437870aac93037c3d5874f072259c4b2487ed0fe606c44238267036e55b6ab69777068d5dee35c863702c61c2abbcc08b2a5d499626b9264aeef05cc31b526389ae498abbacb410d362cf29d7c2eb275d5dce09d8f0caee3135c35a8630aedf2d445b08b5724d22d4a8e3cc15238d5db631a86390d963cd2bb5c15901fd5da65d58d8d16d55d9e01d9759001d5d965be8b8d1652347457951c7aeb6471abb1c38106fa0abc12a5761a4d22cec1d291f316762e045768b091d8a4db4228835108fa13d48d756d9919e5b62bafc4f525b95d765928b2324d22ca2badc6cd07224972b5cc03b02125cac01651c781be5ae41c891c70d6e4972b5bc115005204dc21c84a1093e1c1a8e3c0df07225adc8e39261007621743f28c1ea38f15dc2bf88a70ab2471c92e5759914e08141a351c78eb6102c3d587950f5a10e401486cb0d22003c7c891c6aeaf2e045bc8e1316c9471e01d8d672bd2584c10283470692026c8e38bcd2eab2f0c5cb8f9316e9471e8e39753975e2e1432996c4a38f443455a8d990b722e3459e8b79238e2c92ba8c109001d5adeb5b80deae9f01d4676574d971a194c5bc574bae7e00eaba4d55303995d1e67681311ded5d16454933d0e6e58a2ba1c3552afd5d063298baaae7f1fb416287f2ae7b58c4781573b90ba4182b9cc1f903755cde0ff82ccae6b2e5c5c38b331a3a2bf2b99c1dd2d795cc60e881baae57217412e87eeae47043c0075665807607fc19f834706b65992b8ec925249e18c2b83c1dd06455bd63598cdaa217442c5af56f1864a08dc194566f85de573ab20d6f12b3a5c6c2d4524f8a62)) (q (ReplayFast.packedGroup 6 0x5ade06d83912e3957fe06d80df0e9e4f44a6f55f585f25ee2af9d7992b7d55b6318863509f6042c016551da0ce3c0aa6fc0db01be5a4c51e9652a6af04441ce534d8f3e1e84b9250698e5e3c7266cc0db19b2037c3cf91cf2652570c0074e4f85f21cccb198ce5840e00ea66cc0df01b61be63a78f1c81b715c406d979d0f52036a247d06919b25ada06dc57f0ae2229c06f80d10722102c06d843f087a58d41e28e4f00561be467288f511fa0e7c60a848f0f724bdc43681ed001e4d34088839d036255b29a6c57726ae576cafa8b1717722cc45e08bc72f024bb60e4908b10622344976934ca6af15dc4568ab5114e156445194df0a7218ac1ce81b1251a4d5aa6fc8a711465ee2731c227059933962b880db078a15fc06f97bd0722037c06d86f91cc615c421f802b01a210f43dc81ed0aee12840148e4f078a58d42ac840b23a25424a6f95db2dd25f147dd960714e229e44e78ce52d6e5d7418097109f775bdc58c4e638afe229c92e800f0c56319c61f46f98ae2036c3cf843c81b71e542bf800f01be03443ad8e63094215c4ada96710aee180497b84732f8210e40158029114e228c1c886f90aee15c430097c10c0e229c45183c9036658cc73f886d0e16036c1a34e638f2a1d6c2bf87ab1cc63eec00780df0ae259c421c8501005600a42bb847301a20e44a6fc3c92f82229c4518397036618acb19870510da39fa7ddc57f001e15dc2b880d11cc61eacb38855901be102c98787ad1f7656fc66291d129125e64bc088ad156e2ad466b8cc92d6e20c452d8f2916f25d0477b4fbb914e5eda731c0df25ee15fc00785770ae2037c47a80d10afe1eac21c8029012e1404b38875b114e15644518391261e30543d6886d003a398c348862b1fb60e7413281b11f7603ac04d977f00764d5c55a910d2be62dcc5ca8bcf2a3a2f1a9abc691199236642dc8b9317322344a6f4fbb86d20cfa731c57708e6229c45186370a720444bdc422b84d60e72068c0df07220bb4068822b0a0e168ca59930b1f765a7a115c0d10ae2037c176822b1cc64d5c25085a1117a10ec19388a9005606bc3db81e6a6af03442b885a9010e037c1158e6305da0e443da91cf2dfa4d5c36297bea6af08ac06f80d10ae2398c98b83910b521ed48e780872f4626f2827cb71177e2be458a935720d1398e17691ca8457037c068822b0942168473191cf2652413c007857105da573aa57c1d32761413e3de94af2d7a1ef2821cb5920671fe45ae4e638eb608f621b969e8457037c06885710b52021c11586a91e3908ae06885710b52021c00780df01a215c41c88d6b262e16a404780872066398c82184fb0c6210c400d87bd026a140417681d32f3e57fc36285372f4608ac191823d2bd908ae3de831d2bda08ac1a2504385da410a731c2ed0e9e1d6c21b904f2616398a819c0d10ae216a4043931701be0bb41c896ed2eb61e7c8e78a112f4640cabadc5710b525bb404393172eb6473c3de801b2dfa04d435a800f2f3f0bb40e9803b04ca07e416b8395063a08fabadc5710b52021c04782ed0862410ab76c087011e0bb421b9043a61600b4731c39504be003a068d04301be0bb41c880d1094210f43a78fad0eb6398c3008603117a0c9c06b89bc9cc70344250843d0eb6037c1c8979f26520bb473188bd0bfa3df2731c39101be5e7c06884a1087a1d6c7314cc5979a2f445e18b9717922dd4456871b19891be635a86f92f85398e508860705da33fc1ab80d706810346068843d0f6a398aaf7c6531705398e068843d0f3e034406f8d6b2c6a10f41c8979f26520bb42058e630f72003c98796ed2bde15dc31881350d8a00ec1328395073e2d645ae8b612e23395c5f38e38abdf4ca421f800f005600a4bdd930f1ad65d6caf788a32e2218c2af7cd6b261e5d6c49d840b2dd24ca417697c32bde57a2be1c03b2c66412cbd9c2bb111d57be1cf930f2baa00e4af7882f16c25bbcbe18adb175a3ca45c9575b806e00d443195eeaddb03441c880df2f3e4ca4007930f05da57fcbad97b32dda4c6abe2d6e90e8e4cecb1b8b85179a194c5d757c3adde2b3471c56e9add22eea731c0d1087e00ac06f843d07225e7c99482ed14225f043dc8c012f76398c45187390c6206d435a9613068e0d5cbd157bb85da079c9b981ab072a0c6c19f4e6381be0e44bcf80d1087e58d40148e4f2f824ca41768e630c621ad4bdd4e63a6520bb4af48e63001d5ed69c889b29cc7284417697b52f8218dc382838d10da06ec73f8e62af83044435c863681a31ea406857bf937a0d64bbf961281a31d6c87280d0af6b18ac1ce81b12e1158ceb19803a81a31d6c3a780df07225e7c9948d6b05da102c3d587ad087200ac28097b701a25efcbe085770c621b14bda88632096003abdac93b2b3257bc44797b5001d325664a8bceaf834744adf97992f0222b455b8cd72edd5efe99497bda61e003a068c0df05da0e44bcf93290eb61eac21c80290a021d3c06886b50d725eee00797b98076099410281ba81a3284423986310c6e1c1c3828111031621b473f8cff01a25e1abdbd75b0e9e037c1c897b311515ed615d81baaf67307c92e86cb0c56319c01d55b98d6e56e2bd6c8452b5d5e7e17684fb078a4c2c3ad83951a5a5a7c0898bd304be4f1a06fc0df0f3a5e7abd1d77f01715e7ebd680df2f3e15c4bc897a30f6a) (ReplayFast.packedGroup 6 0x20bc95495ef00765c94b109471004e0a4c3479737a04223dab10c6cd0d2218f41318c2b2b7e5b1c46489092c422b6ab92d6090096187c1fe973f24c600ec366866f180652cc1488263084e10bc2d18be3105e1a4431e97252d7a5cd65b0901f2cd22b345638d33199222b44848bceac13012c1c880df0a0e5cd4b04843eae6b1884a59833b182627ea19dc2f904be0e72025c04b0afa0fe419d8630ae2f17dc98b570d8bde539266cd5db19b157be36286c900754aa635a86b9007540c6ba086532ed13c36af78bac99b329d474c87432c0930d661a9029165d30d68148f9b16292ac65b88b1517262cbc5c192a915f10cee19d8c3500960fe41fe849f19b2359c558833b0f6a1edc3ce87a90d2215f4006800b08165c34220802900563e44786903103ce5db4b1f916d2e07475c8cb8adb14ea5c0ab86c3910096002c1fc833b07fa127c66c879d0f6e1ed43d4869108165c342fb85dd116e406463189bd26415c3619d804b0afa0fe41fe849f19b21ea4b20532196c6359c5b0932115b6475a558c04b067633641fc857d0d721ed43d4970d156218e2b86c5ef2f610cee02583f90afa0cec31856e7a5865c12a72d4e50e0d42ae1b483408677012c1fc857d0016336419d8639026a42aab6fcbc72f2e2f02b5bc40b16b22d845ae87150ff25b9c3a156a9a3ae2b6c699910d115e35f61a48d7c992b3254b3f5265891e2ad4883448f999236648eb8b7717322f148b58e128677499435b86cb009615f41fc813500761b1c00683fd093e336400586392062009c139813707ee0e44205833b091e109c3cf96e916c25a4eb548b5c891f214c247968d85ae5cda247cd4d0f790cee4298d6707fa102c214842f0f2a1eb4300801d2396247c44182cd03de0cec76b832d01e2123cb46975317995a364568ab7157a335c6848d3f18765d94b9a91c716b65d74ba0871b2ec21dd2932c04b19b215f41fc813507fa127c31c800b20625a3401383f72d261e84b5b893b24ca00e4427962f2f661e4ab5bc6b50076213c6a656939ace1a44205970d16c55a363ad800b07f215f431c813525865c9c34887950f5a2d8cb42cd6716be475c56d8d331c764432b2bcb2303922c22612c8fd08563092afed5fd16e1587615d82a2ac1f4c2c1ca55ff96e228fcafecb83177e2e4caf5c55b1c2555b646f8592a4cb00ec16d8c5e99b35a340254c5f8a5214dc4474c01aa3a24245e38b7317822e54560cadb0e3622e674c8d8c893f15f409a92652e95036e10282cc8097036c06f80d107222b040258c0b0c625a4c62f86f92dfa0f1425085a91e3a5d6c969404b9582127c02580db01be0e4451e93290c720e2c66c88f5117222a4600800ea74f24b47b64fb5a3a2587266cc49f01be034406d804b158228f431c810b200e5ab2600c1b5067d2b0624f804b01b6037c1c88ac105f20e540dc8f1c95831e743d487391e39127e02580db093e18c427d96ac893f0e4406f92ed00961ea406f87b5239e594a025c39101be012c56092ed2bd630041c880df00962b0497693a719b2036c3de849f1f694bb6987862d04553ed67da96531e1f22943168f0e9f6b4bb427d83c5184e55b4976862d05e60e7413182690fd200b40a2800f2e2e5a42600c04b01be0e447da8c00abd75a6c27d9652abab22941a34fb585f23ed2600cac10096036c06f8391180155b6825800e980330043168c13072d3006994813518014e9e02580db274e037aa6fc14500c94bb631c838d0fe508ae17c822aa0971b3417d8113245a5a42560c0db0c6213ecb4d8ac10096037c06d950d04c618d4088863109ae0e4482583951af25b7c976504b9816317c14e800f0e6e415c825803a9583037c02580db2a1a098c3a787ef0eb62b04976c87105452b0602580df01b6317c6c4443d85b6223a025ccd92d6e537caff80db01be0e44ab68691147a18e409a804b25da1ee421e88fd15820e344368883282200ec3628b6316be22b455a8cc91b325c54b078908a82307e416652ed809655b466c96b72bfe034447e869108160e7cb2b8ea916622f1c58b8bb925da2f02754d5db221a2adc539941111a22edc5978ea9162950468868ab714e6576ca8e8b5928761d1c0e48b1310622c52025c0db01be55b451e81350d223364b5b94df05f2064caff839108164744af587b92efe0e54132803b0d8a1ad4aea95fd198a50444569685009550465e38b7328222ee2b42d5db115a2adc55e8ab5157e29cc61d8cc914ce581448487431cae0adc40288df17262dc4b428bacaeff57acb4d802b01a2037c06d956d147a18e4b77c10b0791012e55b8abd156a34cc6848c3b1b32238cb0287f9100a2efc5c98b71175a3e4c8ca8e1323e2012c49e55ebad6e4744aff80d101be036cab68a3d0c72042c09a869119b2537c17c95db0722102c3de95eb2efe0e540d98a4f04be06e4b19802d0d8a1ad421897c52dd25e547dd96ef115a2b345e38baf290e2e12bbfc40b2ba70e7c5ac95d3178e5c445e6556dad6e037ca6f82f92bfe036c1c896fd0c6218d4ab684a1093e0f1492781110216097c1ca83b90532223c49d87072efe062aae9d10d156e29ccaed8b592ba63eec3a3577f915216a4badc1b501a95bde0fd833f046e06eab76c1fb2e615ade06f80db29be03441c896b7182a5db408582f9187e214c132839507920b5416681b51151))) (q (q (ReplayFast.packedGroup 6 0x5a1c4578ab7156a335c66496c31cce2e645c88b93106258029a6c2ed068d318e31e91d116a64d345668adb11ca2d741cf82f318c61d3c4fd83950c4e0a44b07872b08114d36699934d221a2f042278b72ac1f0e5412f8d7d298d4d1e3d586670cd600b42bb934726160bb40f188a906521cac39696290bae574e98f8d779aee003a9a3c7ad0f56199c335802d0c7a4d1c221931f269a2b6c5ae95d318c70f2c63155d3aba64744221934d159a23941cf8eb4aba715dc31d811304be096c007846706754d3674c8d33221a0e445e753478aee175c05a921da9464dc2815c29d0731318eb3d8b6287232f047268bc6809703443ce804a867715f401d81110c75012e068804b18c619bc283833b0721318e068833b269a5ada1c8c79f08810cee3ca80d1867603449a3804a8677318c1c8925d06750f165c0936317210cee068833b078a012c283843f0afa318cae9863b001619d4b078115006a19a490e844109425a94615932b0c7a40ac60182932e6d40ae22087b9087e003420595db04ea58dc8158c83195654440de87472c9940aeb21902b2d89574e068804b0a0e442cae9560f8096141c068833b087e15f49958f1cac13214c49155d38096141c068833b087e15f463193f50cd60f1422084a1243a18f420595d32d4a2212ae9c0d10096574c31e840b1109574e025850701a20cec9959370a68f141c8854d7d9afa083219dc04b0a0e0344885833aa6430a4c47b475b915a20c49a3433b86765e441fc857d18c6012c06883f70c7618f4205875b110b598c5af475b827a4fec2eb474f914e18944fd433b98c60e443d4925d0eb60344631804b0a0e1eacb388439001615f41fb863b027a044401688850e9e0ee48c0888110da0ceca8848858eb64c2c17695e88e9f1d3c9b880d10e9e1eacb38804b0a0e318c21c857d0c7604f401696d50f5a1d6c31e840b2d8e22144178b5326422f049b18b80a6434c8453f8c3b19ae2af48868e7717094c869908eb716e64d8c5b25321978e4d8c5c15265ac321ddc2278b70910b4744068804b0a0e318c2be863b027a1a3c016811107ee18f41c888851cfe00ec12d82cd054607bc1cf88e5159a3a64699910d17825dcc5e74e7f8a9a39fa442c88505aa5b3a068cc63072249740688c630096141c3d4921d2a0a1ed43db9323239e199433786710ae218f41c8863b26423c749fd8b63137a5c5493255bfad3e0bb4148960ea64303443d487b5239e318c0258507243a54143db93232d5a199433794b30b3a18f45f196d5204220bc6a39265ac4a407c8e38da71c95498e5cb8b751b1a2f0a90bc84517c503461c880d118c6497237cc44f01bf1c6c3ba40d180961674631850701a2037c90e96148677096cb6740df81a21d3c217937101bd0346025866f0df21994a5985a30c7a102c06884270f7a0cecb1e8cc52cea22b4bad8ab686770ff41fc8be318065b5441782912d7a5cd4b22978081a3012c33786f9296615c463185070722102c06f80d12d36485c19d8113001e0be412f95d307290cee31d833b13f60bec9e35217a966098c90b88a50e6e59444fd46f98ae210bc37c80dea42f52cc3f986272c41442e3d487b508813c1614987f2992b3adc2278f0498c73254025861f0c3a1a44283863d0722102c3d487b50f6e1e7490e93230882168c337866518c6442c36496e32e7e3c74bd091d12e0658f2631c92d18c5442e0258c950f52141c3da84410cde168c3db93230f3a1874348840b22163c74bd09320a217012c64a87a90a0e1ed422086650cde52cc2d187b72d5a1e7430e869117c6300c41782632f42465c7258b39167a485c5a250a1858a0b043c94d7d8582587264ad26322160e440258621192a30acb0490a12bde3174b2186692e960ff4348850708164994220879f0f7235f45e797031d530bac7d64d7dac861a445b195db08163aa45ac91d715b629d46998747115e06f46be526596be442c3ca8c950f5a1d6c93183910096188461590a12bde3174b21974b0d225aa48858b6298bb0ee462e50a1a216012c64a867518565d2c93196090c42141c31e83912141442e0258c950cd230ac36586cd125258bc01d885328614286005869108164284220879f2bb65884b21910b170a2e54b628bb92d3232ac0de82eb2bd1442eb2188ad156a33248eb8b9926c62e22850c69108521e54b10964324c9325602585072e965d4c3478149028e009c9319609001a1884348863d0722102cadf86c7192a1104b1e879f0f72079c68b90a12f1a442a64ad7532b7e498c36391d12c12012c283974b0d1e05240a383fd0d22102c3ad87ad0f2a4dc4b42967f05d63252b06c15325c956fe02585072e965d4c347814924c65824310861d0c7a102cadf84410f3e5b1cb4996e8ab7f1a44adf83fd08161e54b638d571ace3b5cb6295f39dce471aadfc40b23a256fcb6395f308825ba4b1b879f1cae5e54b0655f3a3a2102c21487952be55d4e02585070cd600b437986f525525d2c931863d08160b54447882f2ea61adc8e886b30d225b1cb1e890915b25d6e684891aaea75824954804b0dea1bcc283866b005a0b54447884f058a498c35b91d10d665d2c348863d08161d6c21482a32d8e123c5638ec6ae97498c025866f2c1210bcb5b57258c4252ccb10c2f313f5498eb0483fd001a012c30f850708162f8c60192632e7e) (ReplayFast.packedGroup 6 0x1cb439588a51146003c0898c0b0c7630ac98f89fb07964434aad96588c3b2d8c06c92f70f5618745e08bc716e620c446893712ba23c045ca461d8f5a012c06c87652d0a293c97b87ab0c3a0be40ec81a9185623d447e888110da220c1dd802d0a1a1324b4183cb070e5a4c0ba8fad0db55a4e31a8577221a596655a95f199925964af1927d2be15a0e17c839d059a40ee088803a8c3b1eb406c804b0eca5a1452781e5053a23f499b9683001e450c30e8621207600ec1e9902aa66f0bec99b56859ad6078c6155683809603643b292f70f561eb40f2829d11fa4604440886d001e443455a8abd1876079414e8a4f2d065a14b4986272d330bcc1cd569387a60ceab42c1e5053a293c75a568389a614e4221846705e60e541e596592bc63934af84da99b52242ab40d4b30b5948761768113243a302ab3dd25b15d159d62be964d8c6a18c408584cd0059591660f88a8ac7b18f42598630ac6f044c60589fb072e18eca5993cd0292583e27e868ea057293c81581e4ac1b5b2470a40d981b21ca43d6804b2c1a1ca465b915300761d940888a4f1806583c0f283d50455583e14e81d918260e6ab06c76503b60bb460f8d88ac03156c7745415879620bc931cab519922af461d890b201e225493151539092454a9e6c6672da54dfea0a81e4a3d34c7c2eb4cb789ae211c3f640d981b22d8a211c63d2966239437482772c19036621180d90d2247443d587ad196e2f045b98bc7172a20c4780cf011d6d32de8e88691196e2d6a6f2c6650b4932de4568abd156a30ec6648d99121224346b7883116e22e4c58a9195089e3e4c65b8e1295835b7c4568ab7156a335c6848cc91b322b04484890d2bfa2f0c5b78b81165a2e4415b88370ab644d49af815d1bca19744d983ab23d1379673388e500ee0eac4d94ac19992366448488312bf9108e06c869123a21eac3d6804b0aee1acc36286c908460bb4560960f0226021c9bf4ac180961eb43d591d101b21a4435986c50d92108c17682fd06d6296c5e08b85179a2f1c5d78653106253c448481ef15be299c373960f127614ecb65945694b722b455b8ab5157e34cc6848cc914ce242452d883117862dbc5c08bab1e2a5b049c390f30dcb530c472442388462f045e394f103de0bcc9b894a329c2515a211cac10aee108c5e18b1316de2efc5968bab00760d3415288b31e062adc55a8abf1a1233245338965121a46640ae85a50b5a177c0338d3915ed108e560873b0b0615dc4568ab7157a2ad455f8d331a12370c664899114ce24244868d6f056e50ec4188bc916e22c545d68f151bde46642d285ad0bbe019c57c8d39002237940ae842317d61b9460393cb875623928ccc90d12120adc31e94b311ca1ba413b93ca95832b045e08b85162e2dcc5e68bc716622ebc329883129e224240f88adb15b22b7c51b8e991a12299c8c68391270e3f8c879844910022fea560c8ad156e2ad455f8d091992299c484890d056e50ec52d883117862e045d589652d82466252dc90d12120adc5e48b7117062eb432993cd270d03665b1960101b215c43d587ad009658dc52d963d158258762d285ad011a1822560d4b303c6528c3b24a5b998a296c5e08b73178e2e545d7883115823ca252dccc523a22d6c4568ab51b32332455e8c3b0ae2587431884b314b62dc45c98b15175a355434d844f25023e4c7099195196f057444d8567196d296e4568ab712e21c6c41887d11002296ab0ec8ad157e299c55a8cc9156e3424699863d2966238413b8a5b16e22e4c5d68d550d36587434e928123e220f44b74a5b915a2ad46648abd18762adc68488311c9a391c93e87ff14b6587448482b3164a3f8c3e0563d85da15c400481131816021c90e866d03c65a7ab1bc7ab01b215c4ae9d3710e561cb4ae9962faab6528ab10c9fb296527264b789c905a1580606c85710096199467a8c0b0c6216942d685f122f6528c3b281e303b62f4c266800e837f20c476f41a7837e0b840f881a6a913134c00753fd89a600ea925c113294535f601593fc81b32d8c06c924b0f5635f45e08b8516e62f1c5ca97812d0535f63d687ab01b2492c600804b1afa302ca5196011dad35f63d687ab01b2492c4568ab71a1230041768cc523a2012c31e88e5073e35f4a44875103c6076cb0fced70c4a318aa44d6bf2bd135f631e82ed001215fc089863b18c613f46be4f8b9f165662600cb6301ba33148e894892c3e2f1cbc088311801587ea44910d156a33245a9961d120e20c4aff561d9e52296a925c0d90f5615dc9258631263e175c2e780af0c15492e2bb80d90f5a492c17688a90e561cb43a896bf0d1e00acb28921ca4972d8c49d924b07962d7cb40910ca4970bcc8048397072a04f4347802b0a065664162826f0366492a90ec63b09fa4c2c631cd2d07360b0c13749ef93de49f206ccc6318161eac3d6804b243a0364176960fa94622a4b00c7650afa4d360ed800e81b303741e582f301b10376b43910d156a3324b3e8b6281b3036406e8b5e81b3587c0f780d881bb443455a8cc9157a30ecb3e80d903de2d6c7238b932bfe241c93240d9867e0d1c1b480dd01b2539290ecc63181648729a3c29d0791318e5b0804b0f5a1eac333866b005a18f49a38d7d18c611cc179857d080622a26bed30b05da078c98683290eca0d24033872b0e5a58a46be934d0796)) (q (ReplayFast.packedGroup 6 0x15dc2d896310e52183460091970dbe1acc92d92e3196220bc3f684d9263e556c2eb80b72bff1f9400752e396022b8c1d282df069e263c625806725c62c22658d189115e2ad4664890b019e32c45905189869a0d445724cb1879a0f3c0678ae506a2004445a8f03157a2ad44bc8dc319924622600c7291b722c74581834d115e2ad46648abd1b86255459c96311e06242c34895ff168232c457391232f0a3002658c69f02c20d344578abd12aa00446588d94abff05842d8860d0dbe496c5738011196225e48c4cd41089a121a658c1f3196136e64178aaf0fdd05561a88011013e22cc55a8abf1b3226442de80cd82aa03324f7c485090e13ac2a143ef96c62d844f780dd07de2d7a52fc3a707520dbc6dc90cc87df22b46b387ab0f5a2af455a8c3b19920fbc5898b15160e20c472689091d6e110c3488ef916150fbe3d583ef16b51ac617585771dae1cac39687512f5256421f7cd6723122ad46648abd18762adc5ae8d090c1a20c438d8e4d1c8e49f4acf89090a3e0f3c1f7970b1f9213d440086b10b66114492082e722291ac61e7894f219a297c32c86b087df147c38d883112e20db41b792410fb636e41f784bf142e41ca8c4cab519922af461d8b39168a2d1c4188e4d1d6e24242218b3d0d223be62bb962f1dad1d5e3ab80d093df03743d687ab0c1a27bc5e28bcf169a59fc5e88bcb16362cd416f83a50dbe0d344c788af156e342469f92411d8a4db483885871a733f6427a89d293df359c3068d3917862f345e48b19166658941a686df13de22ba69ccef91ace34e45e08bc7162e2cc45a480cf232e0e94b43927d0aee1acc56c863513c203d4b354d399ace183469c8b1d165e2cb48cb86df115a27be55e8ab5187633244f74d39915a359c3068ab7157a2ad46998d091a7e278461d8cc91a72465c762936d0dbe13d4aff918913de2c528c4c3a5019e41c41a6900f059f24346988fd9059d34e655a8cc9157a30ec55b8d091a662ce45a28b03168e5e241a68831231239347818eb70886147c224869102c22cf488a857705c6175c920809b015e011469c8ae6abff2c4cb238bbe9df318f477c8bcf169a2f4458d8b351d8a0d347074ef99df22f0c5e68b4b17922c6459980a3069a32d493e4ef98c7a3be45e08bc72d9a2c5c5988b49158e033cb114ef98c7a359c30688ad156e3be455b8abd156a34cc6848c3b19925c2caff8b13177e2cb45a29647819e4622affcd672bfe2c7459791970dbe27baaffc3a516062d1c1a6883113de1c6c3ff959f24fa3c0c35089ec98031b84b3447e387361f8c9948639114e15f41cd8ac184d6003a52dd50d0c6e229c3acc7e307351d3614a839481bb03643ac87570e9a20343d687ab104620844df810b23a20dac600869101ba0bf4176930b2d3e318c6968ff10736023c13283cb00764dc435a968714b62d8a06ec69102160bcc9b88ac1072e0f2c06e55e9a9664102560d2fb028a47fc8e88ac116c5300608591d110f221dc3fb924b18020bb4985969f2d7e34b409f863507961c2c2bb9687198a22b47738ab511c23324af896c30ca62eca600cc0107964dc406e524ba966380a600c10b10f221dc1799371072e4bec0a08e030e1630027e6d25d0d6e1eac36386912c8e1d44396872b114a228cb4d961d2bd2492c1cf9651073a09bc1608347013657fc5e68bc7175e2e145ca88cb0ca63f3489a55ff915a2ad46cc95ff2e825a4cb52cf93226a2e02925c72d114a492c63155e9804e27ec1d981132bd15a6e92e86c70d2218f47c586210c3e0e7c98583b3073a51dc13782c1068e026caff8bcd178e2e145ca924d1f9644d2affd5ff115a2adc684924d2ea95a4eae88b74ac8f0f5c92e86cb0e562294a51811313f60e5c1e480290292591626e9328ac77102400755d196ca194c5b555a7ad22302a30ec04b0eca574430e54f19eda00ea30ec04b0eca18743d680d9149e53c40f295a703ca293c1eb82f9073a042c9a355a785f2012cad3839b1102042c454802d0c5e1432a44d4892c8d587e3658c4e9f170e5c310925c8c3b036402587651f161874ae8c1db2ba1574e5ba844f172d574617696448c3b24c43d68a4f0c3a0794a5982f9201257441cd461d8f5a293c30e539590a2248a7c5c04b0eca03649ca81e303b6574c98585031f160f5c176839d0c4a3b5aae9c2ed2c3d574631288a8a72b1eb406c8a4f272a53c40f294b32012569e17c839b072a042c1ec8c5b005a0b6c4288549111d53c63d68a4f0c3a03629cac7ad149e4f3430ec29d133d036602580d90c3a1ca43b296851e02481639487ad10da459e52787ee9e0358ec47a4ed591a23b5230ecb630c3a1d44396872b114a228c06c92f70f561eb478094a30226459c6b592451a4e19bcb14807f0796182cad39686a2cf2f1c4688bc1240a1a44a7881ef298e0f2c1ea83d322ce5a1a902c1131816574c6159687079627ea780c61d0ea2229406c92f70f563c046b583b7248a18f4337832300ce0d2445a8ab51992481434886211a4e0f2cb61939512194816396872b1146003c0898d270c760f2c98f955b2be13c0630e87510e5a1cac45280d925ee1eac3d6804b1e025744b4988f511fa22041dd83b9005a14343169565073a4814a635693985618841dc89fb1fe25966b70803aaba300dc01c800f0d8a5a440898c2b13f644341e596589e03) (q (ReplayFast.packedGroup 6 0x1bbe2aa85e11a7a02dca649615102621dc90240cd915a0334ad0869101461ef4b5483512e6e1bbcaf291e715f91bbe55e8c3b2dd22adc5398fcf0ddd5cde3488b7d15da1a6c8f38b788ddf2adc92888c9157e299c55a8cc91a12335c34884790c1a1bbcb6997371a625a1c5c646ef91921a7c350865312de25844728a25025615043775737a3ce2bcab9ac69116ae2ba434d91e716a55aa65b08ab714e63f3c92888c9157a30ecb748abf14ce342423c96a916fa5c0e34f86a117d625bc6038a250cb21504472812b0ddd5aa655b8a731f9e01b623c806d16ad29a639a8a68ac2b15dcb0a85d12bff118422e80b52bfd01b655e8c3b2dd21c4c55b8cd70d361a7c350806d2d5225ca066c8ad01461ef4ad08fc5019a2d82b74c1f3107a4df2b63cb8708365b1cb6fc4f50e8503365a88ab724a22ad46648abd18764e445398fcf1192342466b86df0c1a5b4c4858d31105e5a1cb6680cd06a259ec5a940cd819a2d4a85dc263005903360a68abf13222af461d8ab714e61c4c34885e124b6585469e8ae90886118422e80b50eea003c06687e5042642eab40c81109a2199c28652519a1229cc40194b709e23c9a502c713156e29ccb358fcf157a30ec68481c926c21d1c603896312ce104c5029681225a49444a256d38e262adc539966b156a332455e8c3b2722342466b890702c21dc428f96cd91925a1c4bc56cb98565432b62c66926715ade268850ca6c30eb49b056a9940e5a02b4dc025180e28a45f5854124be1bb26f2c5710bda3792751c40b1d4603424f8c29127410f4689a94c10ab6057402485b7006633344f882e507a11b969c386531e2a120c3724fc59f8a2d72b43c6af17d646f4603406d8d4201b28dec65d237a2392b40c00503e211543ba566b8836200c3a14fc59f8a2d6ab23c51b23853f1605187bd2b423f14582451991a2242456c89711a122b6c53a8ebd266a395c71c8c6b09e20a1c09985191432470ab1ed623114e3c2ab12cab7157a2ad45398d091876332499a8e571e5638e4726939124fa0a1c27881330f813f167e28ed590623b527e2cdcb2bb611e44568abd156a30ec6648fc51c8d588e5398d0926f13f16726927d106223440b0851f12e207cc019897313e2281c1e885b32c4628ba2d9c51f0b663f12b11c2e706ee44541f68c52ab43028c5ac4e17869a202c5478a9512d601dc8c38e17062154060b19393826e062a971c5550bc21c12941ce4d0a3e391c4578ab7156a29cc69f8cc9158638bc93e816105661f0401990cb2725498e15687daa44719949755205a79a1c127d3c1c926693c2e4b88d091e5658f46354ef9816a11740074ea9aa023e449d74e7d968a20c45a34db9810e47fa051c0a316c5326e64d81e31856455264dc29d102a1ca40ed8cab09a251c262ac0370d723cfa06cca8d15b9028e0518757103e03646dc8c550e521d940f181db185651c48aa84d1195531565af80a3103e0364b218db91ac21eac3d688ad156a33248eb869118aa578c5ae88311935315617585770d623aa477c8c5506ae4c7c9a08631222619bc3054c9b957a2ad461d8cc923ae2d5c348869b19362d4a6dcc0a31ac2207c06c87ab0f5a1d5c6dc9643232e2d245a28b1d16062ce45a38b4120ce4434418871b156e2af455a8f031a7e30ec348869b0d421a7c72691e52b3e2cf45f584430892556ca5189410eca0b8c0de89cf008a0c426dcc81f0e521d9490288f523020a746154d61903e19a471f4cf98bea2f5266fc0a7001d326e7548c9b2c5d301638e877097ab15c45ea4c018bae125c2e843ef827a18ea167cd3f1a124db464387f71809037655b8d091a660e949b687f7059d028e06e87570f560fbc394880d01462f145e78b7718021d940f181db28e2134426c802d2a3e003c4f7857f0212020c5c4806501363aa45cc844f1cf930065e88b4d0f5a20343948757166a0b7c1d28765179e2c6c59a834d037a33e2051c75701460fbc40687290eca078c06e81db180132c63948ed6980351c426c8c1f1dea003a4f7c571011e5a02108c1090c69028e06e963107de20343d587ad0eae028c5e68b73169208448cb49e3929e28a44f7421196622d2416f83a5162e2f0439487bf0e76033c16789d51d32278c5ca844f180236e45988b4905be0e94485877715b2084468489e106265b3485a8fc902625d7a600c9d5180a321a4f1c57724b62bec1a58d61061e2e140339222859f278c56d837b1216092c78540a381ba0fbc4068729196e1eac3d68757014503360af80cc814758c430680a31802465c36f88ad156e2ad46848d3f13c233246588bc316262cb41d28ec526da033c1a68cdf09ea0b3c9314cb1915a2ad46648ab713c23424394860d19622c645838b0116160e9476282df25023e9c41787ef049634e41c0890720e6049c7c98997224d3e9e2278abd1876498c6c68777079a0f3c38f8946996322b43948db9196134e61d282df06f532c693180cf163d30063948b4b16722d145818b1d167a36e41a688af156a33249408d99157a30ec2278fa7201e3c0c3bb815f2505028eb18860d0b6230045e18b4b16322dd4599962501460d3436f88af24b62ad455f8afd19922644008890b121a34c441e897924be5682600c60d18022c4c5968b45074a0b7c1a69197115e1b7c92d8ab715ee342469f8c4b1d8a4db466f8d389803) (ReplayFast.packedGroup 6 0x3bdc0e18ab7157a15842af8945225a335c7e98dc3152625742c9880b00ea5cdabb0c01309115d4e31e9668ad9b3b9c3068015041e1ee42c4963104ee1b7c17e975503ba0b64763975305461cd412e8cb72d995d565e18b75170e2d2c38984191cd622b49b18ef7156e2af444f89e1187626a40ca819726fa241c291883d0706056c4bc575383ba1b7c16c82772c621a443068ec70546098412e800f0afe033431d84d72d9b00ec0a68b5b115a2d4455e8c3b156a33249c88ab719ae3c9c40196cd2da634c2066c2f10199162634880a3002a1ee42c487f710263fac094810b115a2adc5398d0914b658dc5dd4a5b8fee3c9c7e4863d073e296ab1bcbc316ea512c5c3550982164f3452d941582821c2a2c4c0a30b122d62317c4d1261d162600a87b90b1218bc348812904c65d54348812905b200ac2b8975d001e044c17d96370c76135c49d8557111e0f54a644d779fc65ed2317c5710d225d743328cf52ee2302c0889753001d162600a87b90d2250544568ab714e6335c6848abd1876162455a8cc92eba35dca8685772bca18bc13595088c5f229c45187ef0fe620bc317900f287f0f2c1ce4d778d225d74a1f826b04d25424bb08d770d1d5d860a3810b0c76135c007942b85f658dca15803aa87f1a44bae9761287e1a3abb0c10b02925a62bafd42f09a21fcabaec73509b232dc8a9833a9aef13446bb57358aae57b2a1fc4d1261e1fccb2888a30c7550be176943f005916266be97032692302ca178b6f17022f0cb608b2d083230cc2c688e50b12164aa17c263001e1cdc17c913b2e6220bca17541580965a0434880150f725cd49e6802d2692302ca86810b114615dc456800f04d608aca0a87eeae6b1a4413182d918065cd4605800f2eab1cdc0e882f92b995d4e39b915300755cd61318c030c7a5cd45b0574b9146188cb6a5737802613bc244573591923bf4151933703a2003ab40c5532d015c0e1d982d904c6077415147e385da4c2c3f1439197822f1c41888c90a32242474d8390ad5300ec088969b93f6492ab13c57702260becb1b8d19073a1b24a8ec2690075415e39b82f920ad543e17d96369ccb00946038a291cc9510641d84530ee139965f585411cc93f160439025001d005600a8b5e9bcb4df40f7833e850b29cc4f08fcf12d6301c4e28beb02b60dfca09837c825352cca87401581462d6405187bd1f8a0054adb8571025219bc407906d009623f405085a512b647fc49b85f522f60da496986352082002402986db204e510410683448253028c3de8fc5002a56dc0948de5102621dc43c8feb296654745ad80a3050a1ef2b05d4b30ae227bc047960aaa3b17b4387813f243537965ad8fc5002a379409480a30f7a56dc142cb05050a11e4b13910d2a3a2adc55a8abf107620f45398d091992299c5ab8b1f16c23f8c903896d2d35589e14288ad156e2ad45398d09199235bc48683cb16c2008c9288fcf16ae1bbc59b56158c7a52cc4728263073e35e26f2c04b014637943de412982522d6aadbc81109a21544218866d0a1904a61428b05115a2af461d96e9156e29cc55f8a671a12028c3de8fc5002a1a44094847916c22d5c7e792512e054ab670193491b7247fcb87962687a34c2c17683cb003d04a62b885ed0cca33d497594e52ee24d2443b886d026e058c025818b0fca169c036c081001d00565ad801501463f143de806d02522d6218ad197168504a658296c5101e012c2c58479062a2d443ee8899112e1c4c40787bf115a2adc55e8abf14e6335c69f8c3b14ce423c1e8863d02521b9c41d85130ee10f4646e80a10e26419c58f94bf0392397c1e8933a825318f4615858f0dd21b9c13b8128862b2d442c58479115a2ad46648909107a22b455b8abf14e634fc53383148b17203c26885510ce6143218acd6f0e26203c5ab92ad0c7a194432a80a12d36292c0e3828b1976162c8338315163d4ab637486e724be25bc5128541083613bc3a1520589a2456e2a8850c9c2f007c7f495b6814332ac47e406d81462d64582806d002a028c3de847901422e1c5be88c9115a2adc55e8ab5157e34cc5399251187633245338f151f9e5ba46b7969a940b35bc866890c8ddf47cc86640a1850a0282371cb331f763aaca5f8cbb07a3104c70b40a1915a0054050834d00da2d8455a8cc9156e2afc5338d091a6649443728b56814301b400a80a30f7a11e405040cd80aa0ca2050c713115e2ad46cc8ab71e0620f441d8cc9121a0f4455f8a671a1234cc5b08b5724a22814372406d802a01b41a88713115a2adc55e8ab5187633246cc96e916c223245a88d6f121a59ec5a991350ab60574517897300922624050406d802a0334359828516a222bc55e8c3b2dd21c4c55a8d99199235bc036890c819b028c7e287bd002a2d44066828591922d82066c8af157a30ecb748713156a36646648d6f121a1bbc036c3d116a5008e98582ed003f0e5c1ca810b217500560518fc50f7a56840668b5b160a5b1400f8015115d007e1a89734802b2d4455e8c3b2dd21c4c55b8a73157e26444aa8cd72d8a11e4036801f0046292c0e382851976087c2098b570d361a7c35092ad12de25cc2b0895d140e005422a806b0ee2163c48186e3145e0124064406dad8a01b23eec8d50fb903360668b5a8553456c80782a9056608628f3c81100965a02066c0cd1609))))) (q (q (q (ReplayFast.packedGroup 6 0x2af455a8c3b1992181c6628bab175a1ab45be4607915a2ad46648abd18762adc684827723a20bf4b768f4f2eb647cc303430784ee4744aed820f0c1a1b7c8d188ad156e2af43f48a7319ae34241858dc3187628443a2936d1f920c1c5a38b3b25062d128d1c6df04ee474430688ad1e9f0bf4aed820f156e5d6c4e08c11970258945c149c1956e29cc4e08e1916de58945b849c18cba2adc539966b156a332455e8c3b13c21fe446f8bbf16e22d1c4b189672da64e4464089c1135609ec0e682e506f5162613b91d12bb61a442c486df1afa22b455b8abd156a29cc61d8cc9182233145e18bc916ea2e1c7238e4d24fa38bc64084191e3f0acc0ca87c10a8a35ce8b89746998b0c2c32c86069823302c01382ed07660774ae34589a3a218342c48bc3179222b46628abd156a16c461d8cc9144f391c726927d0566147c0b089788b1309dcaed820f0c1a16244568ab7157a29cc66b8d090616370c3f48a111f921d143a18133060213c4517858513a528463fc880311be2dc45c184190cba35cc603895f144e004c92347e9956a33245968b2f16461ab6b69927c861729cc66b8d091e5623945b88b83165e320420c830b0b2516261b580270d220bb41d981dd0b122adc108863d1816571a2c4c02b115e0d24986421185fa335c6848f2b11c223945b88b831006598a06ec691002a1ee405180dd0fee21dc43c88131fd616243f48bbb16fe08444568f1f1751162606e88111fd6204c43c88770fee1624b188691014600543dc820f0d5a1fa62b894b3249618c409c91cf23fd1ab608f8691088208444568ab714e63424356963711c24db4bc246ad915a2adc5398ab519922af461d8d090d5a5bb47e488e1074e5a4c3038bab28962df2303c69f0d42194c32b97b5170108469e687050e16062409b8f4f0c0d0376ad087e900961624b1887bf0d2200543dc820f042203745e18b75170e2d2c3898e6b115a2adc55a8a732c6e0a2435682fd05be070c54989cf225a13d4547880a8d5b2e1c5ba8bc30e2639ac4568ab714e658dc1448abd1876278466b841916961efc30686ad17621a7c35089a9211e5d1c89449a9913e15844d48195032e4df4483883d07060dec4b4812523451ab65c38b7517861c4c73582890f7e183436f96812eaa00b427a811f225108462b894b3249618c42688bd323fd037645685890fd2553cb188691002a1ee41078ab7157a2ad46848c3b1992284410886ad0c7a5e146088ab519922af461d8ab71a12003c39b9753029a037434f91f30ca6195c5c08b23272225bc6bbc96d12c5037655b8d090c1a2eac5be973705be25b4b6980dc8d5b2394793828b1aed0846aa7804b0d225a049e6802d0422047c36f8ab519922af461d8ab70d22516c0079753020a18d42ac85770d5a0b7cb78c9cf0e262d6a356cd0919ae29cc5968b2116461ab4592545b956a332455e8c3b156e34243068b3b163a2d14007896d24a24e44ba989632da60534698896e94231fa42c48691002a2844b78945b182315fc31a863102123042a2dc7b905fa2adcaa78691041e5cdca2d865316a1516e55b8d090f72553cb1888e5073e003cb7b9753020a18d42bb945aaea71cdc65b8fd2ae6f29cc5d58b6b16fa003c38992510832064c70c8c81100a07344d489ad2e6b5d1c4b556ed956e342459c8b3b16825e145a293252dda2392b78c0150b1258c43f48ab71a12553c348863d2e6a2394178839f2de213440168237828e08dcb5f56f185e215fc31d80552de108de11b8324aa9f003439a954eae6b1624b188ab71a1218f44728015073e003c0e982ef2d7e5bde17781d32b8d5bb64018ab719ae2ce459d96638832164c9d8c12f2985284602586912d024f340168a11042315fc1084a118d224f349a4804b2d0200b43dc8a11001e4ec4436886f0e0a1c2c0c48606a7631cdc65b82ef03a61ee43f2818529ca181c04493b0a8b7598c5a7841916a11ab620c871324a24e44356933b296e0a24b434a11a79a4d242bb8a112ee2516cb5dc00f1fa700ec42487e48fd3028c5ac802700961624b188691014600543dc8fd30ae25bb43f48bc32bca1c4c4568abd156a30ec6648e732dee003c05a82f70bae5aec99e56f78e6e098489d882f12160f2c53696f6ae63003c04396bc9ce71cd426c84091ce641123f4c0a30d2216247e996ed009600543dc97351c061fa4b98805523fd35de6bb88e48fd315c431882d900564ab40ee961d105e1fa48ff91a5115a0a8c18e801b157a08fc61d9736ae6b028c34885891fa65bb413b9631002a18f4b9a88ad156e2af455a8d0918763324b858d779e4e200cba9869f0d4235dc76283a92f6a2cb2ba9cb411d8a2ca26bbcb1d1aee2d12b9ac8ad156e34240ee863d1d8e4ebab76c5710056199467a93492eee40f4a3d4fd38d223f4c00a87b91afa4d2416c802b2dda5cd400756ed8e6e098453696ecae6b15fc31a8631021e135ca649734ad9b44b45474fd39fa6162400a96cd05b2009c34897530afe18d4bb893fb021e018401d825d07860a8c113823706855d4e3489731a6920b641e181d1801e074413082a2ad9b22b455e8c3b0d224d24b66800f0e6e0984177913b2e6220bcb9bc1ef26fa2d6ab66c1dd0afe18d402a96bc9fa709dc2c487bf002a1ee4107863d2d9a2a4c773975295272f0c5ba8b8716661c4c20c8e6b115a) (ReplayFast.packedGroup 6 0x2af455f8d331a1230ec5338a5b01a2197c5ad88c9121220bc48683cb1a12296c82b82b70e2635bc211896d11922d5c8f8896f02ba3e4c5a94423879615c42118b2502260bec9948f9313f6134404d94370059197e464890d0796589c484882f1a12296c82b865f0796003c179933d0b8e4d2252dd4b310265852211c5711652003c21184d9151639ca3f1c211002a0bb40e887e329662044268930f2652295680e800e940b084406e80a3002a0f443f18ad516c21ee42b8866501a2197c2ec88ad156e2af461d8b5b1a122324486871324a22c7c4b683cb119219942b8977107a21b7c2c1860d05e6007c1cf8fc911ca1fdc4e9811f005a39cc4fd97772cc9034606891cf15163faa3f1c1d12966008ca17802d072627bc3f180d0842308445af43c583fe00ea108c7bf01ba028c00a87b9041e0f1452a8a5b04222db45dd8b7f16862cac1d282df115a312c55b8ab515ea34246cc8ec52bd6572492d8b8e842358c43df8a550e2628145ba8b8704222d2c5998e6b05120b7c45681c315262adc27a8a2f2d9a202a502c7132c621efc5028cd3198a2cec59188ad1a630b7c1d28ab7156a342469f89e124a233247628589121a41cc86689c30262049c18981c32ec53316389963119a6106473588ad156e2ad45398cd71a1249446648e19121a20146988cc51639281659c8b65164222b455b8ab51a124944664858926c2281252acb6f176a2e045e18b2d119222b455b8abd156a29cc66b8d091b8633244b693611212243415b8a8f12c62a6441f85210a2e2952547ce4511364d7a52dc7b9151e2db45dd8b7f119222b455b8ab51a1233246cc8909121a20bc1e590572bd62e3cb13800f0e6a136452990450fda1fd408582692bde296a547c7bf0f72083c3898d7316ea2e1c1088b33083239ac0e581c3152613d44058a8f152a44b4b9a4d738f7222b455b8ab5169e2d4453992511a12335c4648713083239ac70c8289163e34c69b081c312c644b44e786e5860a16421e2cb6101462d645ad83c52c620bf406e87131822334c69888ad156e2ad455f8d331a1249446648a67121a1b945be8b3b0ddf162437746e5921a49446848a730e26386440286e5198a2d02698cc11078a58c406e83d11a6200b408f8ad50e26334c4868b510e2622b455b8a7324a2386440290cd166d34c656a82772c621c4c669890d166e2d444568ab71a124944662d0cd0cba0ea4b854c11802a1ee45a743d18aa6479a1e2c7bf014600543dc83c517862eec5ba8b8704221c4c20c8e6b115a0a2455b8cd707a2225c619974709ea44a21e8c0a3002a1ee41e28b75170e22b455f8a67156a33245dd821117861c4c73582890f7e0374669890907a220f45d890f310162a3c54a896f12d6497c96b43c5802a074406e80a30f7223246628c1116de2e0420c88ad156a3324484890d105e0f2c82b802300522044ad7804b0e6a5a0400796c12c4e0f12662c8c905fa2dfc4568ab7156a2afc6998d091992299c48683cb00461384408804b2d021b945d44c1181ba30445a843d1915a2adc55a8a7319923a8c486968107a13046464871305fa22b455b8ab5157e34cc5398d0924a233245338ea3121a0f2c01186e52d022d5a52fc53b2bd9284632b88031e4d037606e8b5e93834df43f4c2b312151ab620c8a7319ae4fda0e8c8132e050736131933703a1037605180150f72083c30680dd2bb647440e68bb52b822db43568bb6839b03748e880a32bb600543dc820f0c1a07345e18bc916ea5984356c8ad06172adc55e8ab512e230ec6648e471c9a49f4159851f0a8a11240b08973142e32cc714819d03e907360e680dd002a0c2c456465f8ae21692303c3b303ba0bb41914589900a0e9c7e4430b8f722adc5ae8d0914e615c42c186911e1620c441b865f16dd0c1e0ee93ae839b03748e880a32bb600543dc860d039a2ed4ae08b6d176e2eec5bf88ad156e2af455a8d0912e230ec6648e471c9a3adc93e82b30a3e11240b0854512f2270c50b8653270e239440087ff14be12fc93142119baa58da0e6c0a301ba576c00a87b90c1a0c1c0e688ad156e2af455a821114e630ec6648bc317922dd45c38b4b2c6e391c726927d1cd6106471787fd0c0d08468e895db041e2adc55e8c1114e6335c6848dc30616576c55b8a73182259ac55a8cc9157a30ec68491d105fa1624b7682110d3e1a848f99487270e2efc40297b48b130bf455b8d0914e630448e895db041e1b7c2c493351c723cac14389c08b131b7c55b8a7318224744aed8b711cd638641448f4e839b03748e880a32bb600543dc820f115a2adc55e8ab5039a29cc61d8cc917862f245ba8b872c6e391c726927d1cd6106471787fd1e3d073655b8abd14e6335c6848dc318220734185c30b0b12194c5b88b2f1c3225b450841cd956e29cc608966b1a12335c1b582fd039a0844a438653270e2dc44728419276255b2108cbab2c4a2eb20e6c2fd156e29cc1b582110cba07342c4c7f91c3258945b741cd956e29ccb358691279a302c36f8ab519922af461d8d0919ae18345df8b71272239ac70c828912ce5b4c4d58d31039a5a1c0c98b93001e15dcb264307abb609dc2c4830717862f245ba8b87169639ac20c88ad156e2af455a8a73187633247178e471c9a49f4303c2b3032a147c3e08d7320e50c1e13b91d12bb6183418388ad156e)) (q (ReplayFast.packedGroup 6 0x16ce033969e87232ad46648abd18762adc66b8a7301ba0e444688c3317050e4655b8a73157a30ec55a8cc901ba0e44244c38917050e4655e8ab71b86335c20c8e6b0b263bdc0de8067113e49140e6838990620c2a0e6ccd70832164c5d68b2f0d5a01d41c8853f12be5d8206ecb7116d62d9493e8e4d1c8e1a6c34f86a11c5e0acc4a7896f12c6282422a85b308265d1a062cb5f018a034400a80a301ba07345ac41959856187c3108194839b2d6c3dc81cd101e012c38983890ae223f447a91ff110221b40a288ad157a2ad461d8cc91ce65adc01683b905261fbc45284890a3f235459b4489921a0f2cba243898e261efc46e87b90712122444b88d516722cec45684191cd62adcba38ef714e6147c70c44898f720e240e6880f0096240c47f8b51101e02843df848892071ee40e69338871307344568ab51992203c481891107964bb41c4886d20d90e2640783891c2e3fa401484d112fe56ba481c82f120600a401584d12b5e31bc4bfd3290e6a003a481c80f0712385cb4a817509b25d4c0ba8a8b001d23fe268850d110223d21c4c8a50fde0e2447e47dd984e23fa0e6c80f0c7a30ac337861f0c4222b455b8ab519ae33240ca8a0512062d6a0cac3b904c65b54452839a81bb0314068801501462d645ad87b901ba07343df88dd0e265b144568ab7157e29cc533897f112e23543ee8a5f16722cec20c8e191cd643cc0ca4a5f901e23d447e886d2902297a4bfc8ad156a36646648ab70e2607344078909105e25fc45185590aee1fb447e9757145e13445a78cab2bd610647358b2515270c14676497f915a2ad46648909105e24341e58a5f101e1efc31884d101422d44244c8ad156a33244868d6f0e262adc46e8b3720e625fc5238a9309122d3a549cb6b165225e420c839094bf4d246058a5ba0ae003a0e6cb5b115a2ad46648ab719ae18f40e68903140b235459c8c331675240e3348c2b04ee18f43df88dd121a35bc5a78b3720e62d5c5a8802192fe291c01040c5818a2d7a1c8ca73145e46ac3a340c58146034400a8b590d22031406ec80f009615c43378e030c6223f49a488f523fe13444368bd32e1e0ee481e40c58f72203c02580dd018a5b14af140c5915a2af461d8ab719ae29cc3df88dd0f721c4cb628523018a225c48187dd1dda2de420c8e6b1c32423c0cad7470329031638996c5115a2adc40787b9018a0e44451855911ea23f4517886d20421fbc2688293014200b41dd89790d36262e59e82df164925e65a082df1651148e5b3869b16d50e464568713156a332455e8c3b0d22203c3df88dd0c62148c5a784d112161dc49be8eed01422d441598b25171a39ac2a281cb12fe291c1c840c5ad8a203c3dc8c2b018a228c311902126421fca062c63d018a2d3c34d8b7d08324d8a0e6cc2b101e5d2c0e640dd8d22203c2bb80dd0cde380c31885a523fe13442ef80a122f503765ad8691115a2adc66b8a730aee1efc46e8713039a037444b88d516722cec20c8e6b18663864ba3851f89ea0656144912881bb1a4438988ad157a30ec55b8a73156a33242d8860d01ba2d3c291890b0ee24df40b082b316a2147c4bc84191cd638640ca828917d645c483a8ef68a4722b45a78713156e29cc3df88dd0a4620f45ab86a116a239ac70c828912d2253c5f5907513062a5c0104489915a2adc53987131cd638641448391a0ea0082062c8ad169e1a4438981cd157a30ec55a8cc90c7a0314485877126fa0584159851f16a210647358ef7032a4852062cc2b05b218f4389880f0f7e18344838523107a0e443508c2b04ee18f446e8969129e2fac4c18a9716a2008638988ad157a2adc5398abf14ce370c66b84191cd6386477b8593101615848b880210a7e4e040e18489018a01e21c8c8ad156e27845a08b7d12f21064735815b1dee06f444f837d07060e7ca1941cd901e5d74b6583b905b2073206ec5770cd224dc7cc40d18146183406e80d113162ee41c88bcc9317037406891d123c51f8e7268b5c8a332dc441889090a32597232fc44f0c7a52cc13b865f15b62b6456f8a431d32342453391f90b7a5c2c374883d02a24b9232fc44f11921c4c6698909121a3f7441e821112d22904531898b1bde1ba4570817d2199108e17a9398842329cc6848e450ddd03465af80a316b22b5421180d12c6203746088211002a22b455f8a67156e3424539890d07961efc5ad8b610e263a8c3f1865f0ae20bac8ff901d2e891f8e5b0919916ad108e068963101ba084400a88ad16b62d8455b8a7307a2242441787bf0e263a8c211865f9ade2c7c6988b36884719942b885a523fe023c7f5802d255a0b64b3640d195aa28143f1821101ba00543dc80d117861c4c4568ab7157a2ad45398c3b1b323a8c211865f112e385452d9627001e415c115886502225d4a52dca0501a203744568ab51b3200543dc82110fc62f0c3898ab714e63a8c55e8c3b0846197c44b8e15157e299c1e58911105e296c52f800f18164bfc545c3d32d21297e39b826b18de0be482387ef09ae009c3fb812918fe1b240de8d492c65296e5d8863d29661b9c40982d914bd197e2b88909121a20bc1e59057001e044c17d950f2c4e27ec1cb90272966569c0b994370791108e2b884d91ce6042c338863881a328143f18c11042215c406e80a3002a1ee44648909121a20bc1e588ad156e) (ReplayFast.packedGroup 6 0x8e1eb802294130f6c7bb40cd802a033443b8a0891d723ac47188cf2f0947c6a35891e94d31b1c48e4a09908a4f9c4c2c91f2c3e3d8a21eca09005908de2be8a68819b08dc00a925b019a009caa7843d0f7222b455a8d99130a12a400482ef03a60d547be44a9801e020c2544985804e553c04484a905de52ba254d751001e307c178863500ca1a44363809b16a644d42de9213170110f600a8845130a1fbc65b925b019a009caa7804b23e210f425497530d9a4b5a254c0190f7a009ca3584a8887b03340138015108a26143f793a10879261692d80cd004e553c11b804b23e2005442288a30e6e2fcc4c287b9001e042431a86390d9a1fac01d82d7017e2464a9f4985802a1ef493180191309498e01381e7087b022467f40cda4b608dc0258015019a00b426896b7110251ba066c015019a08dc422913b24c6228c39a92ed17e610f492e86cd2a7e00ea931c8452276498a976c7bd00320054422913b23e208dc02588a30e6a2fcc4c2c4a9087b10f47a444a9802a497448f8faf20722204254443d8d9a5a3a066d25b046e005421e8985019a5eb401683c71146229426897272ca90336422913b03ba4bb465b87ef0fda5cac14980cca5db0d8439a92832b21261600a8845009608dc3de9205005a44ec4c29263996e1fbc3f6972b05260a44066c4d9001e15fc066803b0d9a18d24c2c8a50e6a003c03f83571549130e2ad95c92d82194cbc289850985496e00a925b076a042c6ab525b846e005476a82630766267a76ac04b108a00b426896b72d2a220448f4237802a08dc21ec9291da908de8f88d7d002a10f43de925b2a9e498c0a492ed05de08da976c149001e0bc411b52639afa2114bd6868f0e6e1344a3687f12a7e09b292dc2ed24b6052411b525b9afa2114bd6868f11461cdc26887f104d2496c1ed92471eef587c01d40a98152003a21ed1f11afa005442287b91eee10f493192ed196e1fb430f92d7a8724972931cd7d002a1a3c9318a0989a251ba21ec7b91afa0054504843d24c604f40a48d56a4c722043dc80191afa012c00a88452f5a1a3c45187370e6a13443f8924724ba3ebc81c84a98c0a12a27bbc7b923e200549318d7d25ae051c0a483571eed4bb6452873703ce5afa96bcd7d2a9e5eb41e388a50e6e079c194928380fe003a931c01523e21ee46be8a0924c610f617696bf1afa211434785511eda10f2931c7b923e235f450482ed002a2114b5f97ad0d1e228c39b84d10fe209a4923925ba4c2527492e52479232532c31d51f1802a479e498884523c71adc48e4fdf81163f7a8d5d72723fd468e40d8675185a23e28ccc673184e23da870c8d521c242a646a90a8a1e717d42d25075913e163a7efc571273d3ee62688c269b5f15dc6d74f4f82163f7ca174f1f8aee0bac89093bf21b61b143648d489dab51a4977412994a604a2739c0672a853756a4594b294b31a448904663804a29643314daf8afa15fca7e4d7384d606ea698c7370375331609f81410649312e74488f498670b7c1d28c87061e070c13d80452ec65dac69c4c11808a01ea05fc88f017e1fc2502c5f5262d130e3898a2f05ca0b9c539966b0cba258c50a8a05127a395c2614a95a25a565449e4a8b8886356a52fc8110c5d28260f381af03565d7a502c4130b0a28bc17382e5127926a649b8e5892ff097c0eb9510802b00545b1495f83de29f2488c3d5073924167f5975291ff18ec0a3960e91f70be41cd46ad8572223a2d9c66911ea21e4a0a8d3a89130b0c1cb439185be273a1c4ca771d550c2e3378e0120da23d469d8e8902760ab6ace91fe839b45ec8ff40dd818a2ada068cfeb10924182062ca731a7e23ec51740a39b5e2ada048ce8b275100565af80c5002a1a44010cb5b115a2ad4664890316b900560518b5916b60314010964301460054aed820f1822024430688ad10622ad4664830b120502460628b5c80432d6c06880a3002a1ee406280211816024406e81cd0ae2380c3188f99022221dc436888311fa0ee4613838d070e5934264800f282200ea0e6ced52bb623745c18e6b115a2adc55f8a7314ce38643fb82891ad62cbc97b8bad21e6202c3568a950caa25aa06eced516e1024606880a3002a1ee406280211816576c107860d01ba15c470186311f324bdc08591cf10ee16948ff8d6b012222b42ef8abd156a148caf88c3b120a241c776830b172503763dc820f0c1a037497b88ad039a23441c441cd956e29cc46e8bad170639ac70c828907221954328912881bb2dc44688831039a148c4568577156e2af455a863114e625c461d84b30fa21ff466480dc839b24dc9784021abb6083c306863d0ce630ac334866f04ee22b4156964316b22ad46648ab711ba083c3068489039a240c4868d6f16e22eb45c18b47004241ca244ccd714e62dbc5df8b811c5e106473586ad0b2606f459680672d79073655a8cc9157a30ec55b8a7301ba122455e8c3b1b862adc20c8e6b1dee0e2444f89e1175a2d1c0e6869f0d420bf44d442ad915a2ad46648abd18762adc4b895db06d616cc5da95c116da2edc5d48f112c321dc446889030d3e0acc22485451386285c1568e288b672afc5338ab519922adc66b88ff0722240c5b88bad170643cc20c8e6b0d5a164c0de85b3165d240e4688fb891ff335c5398b6f177e2e0471784191cd61ab42c981bd165a))) (q (q (ReplayFast.packedGroup 6 0x576c4568ab714e6342448d8a9d0c7a58747518b58834b005400f8e63115a2adc684891b0c7a15c452d84a10349398e2b888ad156e342448d863d0c62473c52d4dff8ae229a63638a692c3e4974429803b130b1b1c0b8816d130a18ea011c01f002a24a44988a9b002a24a44568ab71a122d842b8801500461b1c348801f1252359c43b804b1262576c48d863d153a58748ff847919f25c9c45684b3156e2afc539897114ce2d64551cb3716ba1fe472b93351c7231ac3ec84f1050e0ea45ad8b5715d2093c4198e64953b22b482186e28047007c00a89291262008c54dc8ad156e34245b089b7923657247868b51290e2d5a011ca9b0046005443b804b13de380c6dc89b702292a6e00f801512525bfa011c015125221dc0258931003e22b455b8d090046296c5b0891b2f0a572424b87f9165e2eb491b8b8294b7380c8ff903d136f05b492e4985980247a2011cd090c7a5b9200fc015003e21dc0118f6d108a26124bac3d914b5008e00f880f0fee008c4568b610dc72adc68485a7966e125eb599252887b15c431a903d0b59007e00f849706161b8c00a8023003e125c4ba8ed50d9a1adc36580bf108a012c4db87b900765d4c0f483c3093e15c40078a9b0b4e10f254dc3c3108a5b8448f49b78f7a155c44782d7007525d600a8c33092f007c0258023002a211449488810dc60f0c24b87bd12ea1b2c36689192ea63b5424f96b70076003c4db802d010a47fa4dbc8831e32097473149758dc6220400f8571009600544228975269218d4b5b8dfe92eb1b8c24b80150f7a083c4948881003e2114a59913b1e9e2a6c4568abd18762ad42c187bf1202183401d850f1ffa32dc2218403001e1c44239803d0b622d6c3b88775056a21045518a9d136e07d4002819f12ea273c9068b609e9f0054790c3dd1d9d125e00a892900461b8c1e18931003e012c3dc84970d961b34ba981e91daa127c01d95b70ae2003c78c802d0b4f042404285a7029617d40c74f1984ba544276ac6cd0d96496ca594497803e56dc3718571009600544228497269218d46ffd70f207a47fa24bc01524ba007ca5980151252008c37183c30f72211489d81e92a22097444096a3001e3d8c2b8804b1ffa135c24b863b00aa16aa3eec3d71d9d1b8e00f8571002a47c4a59950d2096127c5f986cd2d75130e61986cb0aad02fe014802b0879007e00a884509861b8c00f87b90fba30cc36586cd00760b5c44780bf0aae0974014843c9867211448e47dd802a21148f184c38dc6007c3dc8023002a18344948931115a2adc55e8ab5157e342461d8d99169e1f7492e86910d8e2d4c6ff8c332f0a5724b5988eb100a130c5a84dff978657ac5c34c3396b6471c44b8e12893f1cd426c849e8fbb00543ee83df2ea51f7600a89190dc624a449887dd07ba4012504cbbb19022e1a3eec8451afa3c84b51800f28da51ac2bf84d10c4e1fbc01688a5028e1f72371c015108a1b8c4948a091246065460a4a0992522822371c023002a2114371891f14130f6450446e3908a24c47a786e31bfe3b540858c330c5d37fe42290091af230ce1348c3f24b91b8e49883d907b62464ba9975d0dc6569c00746e3a012003c2bf82fb1152162e45181131e324cda00fc023002a37fc00f8c2b1829007e00a8845003e587c48e891f0d9a3d2200fc01500461ef400f858b1bfe012c902802d2a9e211449888830dc6003cba986cd15370f7c92e46e3823e240401e857f02122fcc31c86350d9a1b1c48c803b0dc61fac8df46e3a0ce443455b8b53054a2af461d8d3f14e61efc30687ef059a1c440f78f8b2f0a2d6c3b987750a4221042288a9b132e270c4a082e518662eec5c38b192d8e1b8a619d78513c234fc68495c92d66233c4758a2f298220146198b229f17443455b8d092bb22d822c5c023003e37fc00a88451e42162c923813d028e3e2c48f4f218e6e1fbc3f681b71e41491e00a8023003e37fcaa788450b1604f40a38f8b24c24974366861f007640843f882c1114a531a7c5d54f001e15fc422946b0fde22943eec06502e20f74b6d458b804637fc00f954f002a2114bd6802d114a1344a3687f12146531a00fc0231bfe1ef40258015003e24a42c58c2b0fb9007e0118dff002a211400f8ed502163b0c00a92130d9a1b2c42289192a3a18be3f788a50739007e00a8845279a40247618015108a007c01484d10c5e5eb43f888a3114a491c7c5401f802a484c48c861f003e22948105213802a479e1eb925c9bff005442291f123ce24a4b0f891d123e1b346ff861f1829479e00a91f1108a44ec0f483c323ce587c48e891f0d9a59628f3c01523ce35f48f883c3108a44ec0f4951104ba30fc802d34924ba003cb479004a3e300547a7c84504c61fbc3f883d7019b3c3c92e4023802a21140668571004621dc7f58813102219c44f7960b1e9e1d4c8e7843b0fea00348f84023819a012c011921313df009c4f75213809615c400a9213005613443368ed52355484e01681dd108a44ec183829318065cc2011c0cd0f7a56dc011960b0059008e00a80cd0f7a012cadb884500464ab4909891d2c3e498a956d5b70ae221142d68bf31b724ab4b9386cd09b25aea909c881002a211489d804b24264984b8f52638d9a496e30f973b0075484e3de8571002a246492b96a3001e021c2d582f12ae60f7424b8ffd0075) (ReplayFast.packedGroup 6 0x106443c8cd917262eb40d290fb8d3630ba66cc7f910623364a038acd2e823c9a43cd5d714ee40ba108d5db16fa2de459d8b6516fe2e2496b869b1e52334c56c82112671198e00a86630ae219942f787050b4a21e4025466396b600543d48a5b0f6a183469e86df2bb62d4487d8b9717a22f245ba8bbb0ab6113cb3084191b2e1dc43fd87fd14fe335c3318e76a1f72d3c5ac8b5121f62d729c0cacd1f9143ee5a984191cae29c4642844f1c9a2d8a2a1c4192c0d138e87d8a9509c628942a148eb8ae2199467a85ef2e1a23ac2d44d7b9af616ec0f78a41067e0b7451746638cc6164269ec5e30aee34f42e7931f24254d365cc883117254ce6aed8d8d14fe30ec5398add12165b0c20c902ea64350ec59a52ff96e220c45bb52edab822ef296bcb8310622e2252dc015125a296a92dc8290ce623d2331c1310cc5484e318947d0c75479e3299402a2bf20ac0ec8764a1b3078c3b2508196a22c7c74f8ae8a00714c426e4d239a4623f27e6c1e12d793dd61ee89249ea30f7c4924f01806e002c26981150c753ade14e8f509d6713c4b6f4e558a6a14c4b1d4e4990b6400a6b0c1890e0d2f5e29a947e94a7016c72a863b09fa18d24c2c7e52d72003a442c4d714a51d5e7b889208df3307414983c68c3b059c0b880f0895300a42859792819b2e1c5cb8e1d166502fe494830a803f0f7492e401596be007c00a80bf0df21b2c36680cd0952008a066c0cd007512a600a84a90eae21dc48c8fcd0c3912a640f84a88df3484c05f462987b6003c261c57f2a1d12a64948f00859f1ca465b40bf803e1eac00a82cf0d961b3435b80bf103e24a460a8c1b185619cc14c855719de223a05fc015059e1adc00f87ab0d8e1b3436586910f5a1d5c2548629115a2ad46cc960d017e22b455a8d99157e299c55e8c3b169e2d4cb52809b17ae3d2444240bf8e52211440680bf09865df2314cb610df2359c35b86c7115a2adc68486f90ae21b2c23a86292c3a27bc3e2863d0c3e26fc3b288e521b22294396839f1d66003a314d4390c511be62b886b70d8e1ca4422880d0fde2aac4c244a9802a0b3c35b801f0f561b1c36686cb0d221eb43ab887710da24642548b610df222b455e8ab5157e30ec6cc8a67169e2d4cb52809b17ae22165a98b4f05d60d1c0f7803b040a307c76b8711110a3924bc54885910a2d5c5ad8f750ee92f5e4568ab51b322adc6848b4f16a6359c8e3978b2bd62d4237cc015059e1adc00f87ab0d8e15c43ab87ad10ee21b448c84a91ace18a4b0e8ed7255a1cac396860917ae003a314c8ad157a30ec55b8d090ae2419c8e386e30c7a237c8ff85a50c1255f40728345068207bc16e959b165e2cb459086f9164912a635b86c70d9a1b2c39487ef0fda1f9426c86290c3e26144568ab50076366412e97ad09522aba4c2d61d155d0b3e00f87ab0eae0054167881f1ac224a46198c1518363144615867305320a742ab8765111e228c395885324ba00ec26e9080859f0054167925c91d7058c81e47c583c652ccb0e42cf802a0b3c8f3475182760f1a358c4fd0c750b3e5b0801507ba26141e5925b002a007c3ab87ad10ee24c443687ab24a6359c16788ad156e342455e8c3b13c21ac496b81a52f0a2d4c5a783cb0eae0bac3a8839f11d6457c38888a30c6a03d41bf87c51d6e40c45c052d79ace22b455b8d090eae23941cf875187be0bac8af88a30ea25c1431a49858796496c00a801f0eae21dc43692531ace0b3c1ee801f0f560054498925b10da220443b87ad0d621d5c1ef82eb130a457e4548765222715f42bf934c930b1cac3a8847300765afcb0785388d6300542bb898500763b5c358872d06ae182c88942cf803e005449888ad156e1eb43ab90672be618f4bc282cf1646194c59442cf93c20b3c6bf88a322bd34e64678d38a4b721b443b801f0eae494c6b3925b16c14ab61759490a4b7007c3ab9263296618f443b925b2be6078c77e96e0a4b7007c3ab926310ee21b49298ee724b5498e70191ff02da40f292dc8770c7a52cc8e388e503c60e7c3b295110e5a09d2929c7292c561fbc95d8764a48f30ac41392f4819b033443b8f6c819b09a442983d922a603343f8520d85f618b278cca731a1225c478c43ef89ae47c41f78bf28253135c094497f876625fa902c2c3296a187c8364c33925230ca8f8cfeb196d007e00f8b5ea3db214c48f51e787be0f747bb51e38c1216aa8dfc8d90721412e1e58922a00b0d345564f8b96f22e34a438b9680470f5ca8c401f802a3e2c36686cb003e53c40114f8b802a479c0114f4f956e29cc684897116ba2d845ac8f1991963cac72b8e390ff24cd4278839f02660a1c1ca8963049628543e991ed0fb137fe6ff8b6c8c5b1884b10401f802a3c6448c892910ee012c4408023003e22b455b8d0916ba2d645b082f30d9a1b2c71c8f2b073e18f41cb899f0c5a042c286802d04b600ea78cc01510da54940114ed5a3fe2a9419381d7296506967868bc8804700540d280230d961b34751c03b1cc70f746234dff976a2dfcaf58b8e804700540118a5a95472e045bc8eed16c929a62bb8a68834b005401181a50d6e296eb0f92d6834b007c54d8b61115a296c23c81a50d2215c400f8d672bb62adc55f8a731a1225c4533891b153a18f45028b590c7a15c47518aa30b5a12ccb934a5b802a008c6ff8571003e)) (q (ReplayFast.packedGroup 6 0x16cc49c81c519ba178c45f4cdd8b6646445a88939038a0d641ae835f19ba2d0cb088b1d16062b9c9459295167133765ac85b31272071445f91910b6617e41ac835f16a20d2490f8b1e81cf24e42aa8ddb0e0a039c66e84af07ee5bca524c9390aaa1c343828143279a062c01b80351492224c448881310c54a9e2ad928b86964a9a8c8c5b3038a24e44604481a322120290fc2df2d662d4c57491fb169d47a631d8d7d09fa5234a32868e8b6716cc3f1c92d1242587c7b88c588ea315dc2f3803b02da05c48f4863a8b674a2c5ab8b610ea216cc0e28b51118a194c2f385eb243d1d465ad8b610b662d443298b590e2627dc59b45b396b616cc3a887e29d6f2d3c7058b5c9af7024c19283271f223ada3a8c1c5118a17ac2bb87508fc72d842d981c5118a1f8c4e3875185d618d445480932b220c94bd081dd0ea1271e175857f0afa4b5432f8f7c8fc717fc3f18b628903156c38989c7186e106477684810e8620bca14409380aa04e404945b396b616cc5ab46ef8bd64eaa2d9c1c50dde16cc2f585e70c7a35ec90fcb5927322c7a6bdc5b30bd6179c99c88bb1afa52346bd50fb85ba227c607cc0f064935ee1758325028e024c005955b016a1a242388c8f058e00dc1f045b3a67216cc0e286efa51623122d9c1c5117616cc59b86030c7a2d443778b590e2627de5b19631163e0b7c4fb8b608ddf35f4a4682eb064a0c8c0a380930d1e002400580530a0e140c0f38c8f137a089416384ab07c200dc23b45b38bfe1bbc2ff863d16a2487c16e889f05be16cc5928b2b166a43ec59045b38bfe35f4a46863d064a0c8c03380d7028e01fc2c78c8f0d1e28cc51b81a90a0e3664566800f0b6626dc2be8d7aa7332d445b0901f238e2b3451b914d969e453457449f7a38e2b344fb93878ab62d4a90fcb51243e4e1c3f18bbaa70f2d443f18b972bca30bc5ba5339838a2304945c35906ba5b4290fcbd1177a45ac5bb901f1c071c4c20c8e7c8fc72d3c3f18b588ddf2d343778b429327142c2818892916f465c5a245b3abca38520e2c015038a16cc2b889930cde22dc2d48e030b4a04e4025881b2f4d413e756904e8b67071400a85b3124e24848eccc512871413e005857f200618ea798c13b02823cfc31b85250e1516ce00a87a90b6534f605a931293532cd45bb8b1b205a2bfa2d9c0150f6e2d6c00a85b30f6a00542b68577209e071469e89331f3218f44d483149cfb48842c649a98e26465ca128b3b16062ce4b3b8b4115ce1064816889f1e6116ce00a87b5038a00544998e7d0b6626a273ec015038a24cc82783150e2659fc8ec91970c7a2cf4b088b39168241b4227869b1cfa3b7a7aacb3516ee2c6c8b58f54a3b359fc8cb8b3d16762ce487d8b40a09f005474d81c4895324d43348e5911ea32ac27f85052ef612a274dc9331b2230aca764e45a9d623e2719d3490aee18c4454931f0e6e556c00740cd819a2bf236bc72d0dad367e0f1959129161d926bdc2371e0211d266cc5710cca17bc2d24c9585de4f5252dd6291549294620c8b7694170a5c14c832891d726f404d8d7a889b06f47194285869629420e2cb5b002a07146d18b6316c2071400a8da3050a23ac2b887b70f522cdc1089196850b00543d48b59002a1ed40e2844d1a7a368cb188a0b166e1ed45a78b5116a61c4c49c87bf0f6e113c2ad8d9d15ba296c1428b0495bb17f46d94a0b838a00543d4844d0f6a34f449c87b71173351c1ac82110bfa15fc2be88b927750a162ad84190e264a2c5068a0b14e6335c6428d991c8a1d0c73b8eed2dd2384c32e88df120e0a1252dcae515c60b7c0e489cf142729c464048b9a5aa197e0d4800e889b00543da844d0cbe2d3c3f18b5690f3113c6cf47e396a22d4c32990fa8ddf2cf459d8b3916825e1487d4663a43e2c2a32fc0150f5207146d187b72da215dc108c3590421113689f80148423409417597a111524c4c39a9628838b2d6c5b081c510ee012c00a8939116e296c3d482110ae2169431e8b63089a246c5638cc90a472d744188e4a889b5414221891b159a3a643f141c596b611343318a5b002a1ea4aed8d670f6e1ed42918b4b17a22f245ba8bbb16322ec4b30865f2bca2e5c2278d8d216647dc64a8c3b15fa2744505809b15ba00444898485038a0f2c8398417137a4764599465f8bba3362291ca5b16c600543da87a90f6e296c331844d10f215c4aed8d670c1a284c29188b9168e2e4c5d6869b19a6197c8cb971717261a6c2278b1515f2413c84d841714e22b1c7e786ef23e635544b18adb14863a642de96e9013e25ba45cc60d002a1ed46b386630f521edc52d844d10f2576c50985231062392c56d88b916a5148e2918518900f20c4175963d14fe2b64723927d03de0f2c4034a139ace1774a82844314262d1c66ccd47232d284e3fc88311c9a365c53f840b1a124bf431e88e090f32ef45db8b43232e351c2ee95cb2c0a3a6c481444d8cc600543d487b5089a2ed45d58bbf17022dbc5e187f90832138ea438be7205111363318b61042300543d48a5b0f6a58fc5a895db1ace1edc108857716b22d3c5ae84190ff220c472b941b14e229e461b8443089a11246428a8714262b3c2e78e4718d61f4c9c385eb033a2c3c5a084e315e508466b3821110f22dc45bb8b6d2ba24bfc2918ebc90f3576c43c8bbd171e4bb4ae5932e90f3) (q (ReplayFast.packedGroup 6 0xd6cabf4a318a462d7a463d205188d148ea3488c714622d6c17e87130e36373c29154cdabd62dd2291cb590f52148c5ae4dcf8d6a1ae438d8ea31b9e20345ae4dcf9b9e00ea751c71316b128c65ad8b3728d2231c35b86911d4624d433488f905fa23d415083c102820b7c407964316a228c45a9855b1442288caf58b4e946317e45184ea3a8d2231c35a86b90d222d445a9855b05be0bf45b088cf1442273c5118ac72bd6125c01d87f7169e373e49c87b50aaa373a463d4691d462d6c59b93870e260bf44638a3b12663ce418a48c785fa465c3db82fd16b2231c5b054cb91223dec44554c587ba47b2a57c6391d5a4b0aa50ce1d15fd47b649691ec9d473a8c59b4f578e522034b154ea39eae3a8c17e8b612923465ca40c9331e713a8ea348f570d9a1b2c7518b60a8ff24b479c4a3b92661ea451d88bea8fb1ed42ff8f2c9eaf3d5c59b53878d961b344968f6100753d5e5a893871eae2d5aa3bc56508a235427ffc5fb0aaa3ffaa37c0770caa163aa35c0770b1d51a60738b5ea0632374818496590722592247d643091d516e2b8945aa8870024a2149c78aee271a69ec0091a79519636f8006a0bb05d482e53f786c24fda9eac55d27a9515e17b9456a8bb24dc6c88f8529d9503e469940ea15b20dc85650318b0640c2a2dd6410b49515646794f48f8b15c43e2542b822650aa725c9011c95512e0139508a887533408d40cf9202033a6cec4531b3934f617b8d3c98c70bb463154378ade59ca82ec03520b950ce01594a093f30bb44fc43ef8d960fbaa17c02b2b7d50a62d197a6a84305d4b47541b8afa5e1aa0ac2f92c655046006958ea02f118480b54078e36567a634c8cb18d133f64698cfca80755a407653f78ade562a9eac8cd2a29053e16f814ea2d3082c8b44fdf8ce23f7a78fc3571e3d034601380d092eb21744ba41a78e3e069a9d8c2df2db14ea62ec96f4a7435a8c9a44d7f919e35fa61ec17518794e7e2ba94c49cbb1ccc72e53998ade50f29c9c72728854d762d8958c9a5f1af469753398e5a5152984c57128ed461e1a69186a5f7082c8b150478e6e411a8afc72d22bd4b662729646a58b14ccb1c527b85de54b2933c03928b9470e27291c289ef1c9c27b521f920258c28a3c5c925b141ee1fc92c49f330a8497d4f5785be194c467907b1d893cc640a91469e5f1a6c48142cf901a0b3a77cc0412ec53a5e39488150ebe487c3b04ddf8ba250842eb49a9888649ea477c8ef1fee32aa3abc5e70ba23be42e744a98cd212a46ef423b93522ef2073c75701ce24cc74d823b20da19a479c96d08477039c74d8933047619a46efce5911ea3e0c7988d3a8477039c49981c5117e28ec11d85771eae377c7cc4a3b9266460440f8a5311ea1cac615829d05323d4cada889284771d5c0738933038a23041a490b11e723a6c11d863d0ce619d46158d3b11ee0e7c14c888b0a56218c827803505960b2405c834705ba465c59d8b3d163a28ec5734ddf8ce619d46158d3b11ee357e14c843f912614ac2ab423b926623d47cc88f91a7620942be813b118222fc21f86371e7e180c6ef852d0a4a08ec255475781ce3cbc493875694a7496c40f8ad289032edc5b88e971629039e24081c519e6357c1ac8a5301ce07142919309125a499a984c1c501ce294c29184810c1a22fc3a891c596c24c245a84751923a2484b0f88530ea1294e6af84810aee039c0e285e70ba2173c230845d2426294c394832f1151294e5298f3509ba528c8e2526796c2357c306835d16c6509400393091675357e0e28481118a17ac933857705d6357a933c48101ce0714750860d16a2499c2918b6126132d6c5ab8b631ace194cb348acf158e2b445468cc914ce445c8eb8b5d0d421c6c4188b1f166e332478891bf079a157c5f59295942e45c41288e28a4cf071493351c589fe1d7a8c8d0fb073e5c2a877c1e1275d39062b38e409b3f076c9844cdd8a0e1d7a380c9391bb512062408b608a474ce44fb448189020714291835905d6376c52489c7118a35ec3804a498bfa4d724a8c70b272618da291c48101ce071449c91910a463ce44fb8b5316b6407c59b8b51169e2c7c5b18b5d0ab60b7c38d883112a127de394880d0ebe1d84b3891c48a4724e494a448196c22d6c0e280e7149212049cf90ef06b20bac462860316a22d5c5a98653203e071429188a30e561cb466e89f711ca4e6400749f78ca6407c56689f7146e43ec9348e671f2204ec20580671b3e00b2291c55b0ca6407c9a5852316c54e7e394880d0ebe1d84b3881e303b651c29ccc39f00fe0c9299cc729101a1d7c3b0967103be0754a3850ef94920714796892d21dd4b060ed8c74a43f59c48f4d73f25761fca524c1c509022924240835905d6271c6afcd7b19bb47a431a4a498bfe0d944624481966e120407381c5118d27de5668ac71992148c8b592c11795231e5a88b57203e194c52489f70e52203444d875f0816231a524c65313ee1c6c5ae48c79abe471a2d9c14b02ce063a0d6c8a9035a1d82028c36700a11206496892118b221447b840e78b66039c2f181c51911039e66e8b87169616cc0e2921f17a258c45cb8bbb178624e40738b7509020b7c6ed8b328903156c389848081cf24e42fc88c701ce292290fc5b3232324bc48e8757ac3e1d5a6edc35911812bde5c88b2d16262bdc9538b6e99bb) (ReplayFast.packedGroup 6 0x22ac4758ea303462e345c88b79115623ac02882ed1732297c5c9934d0e3623442129741172e46045c794870ff23af45678ac7264a1a445468cc916ce1f4c485824b0796130c1ce811106b226f498c80b8884b3a6c02841a3915623ac02882ed2302297c74d81a317022df45bf8b83170e3a8c5c48f2f06b2588c56c41a3915623ac75180511d36297c8e8855b084a4604aed88ab11d60bb41b5835913420d6479481a317662eb45d888072c461a4456c890283473ca48e895db05fa40cc0d1865323ce23845668a3724d2399c209806700862a940c982e8884b10945a84daf925a39a2212c55b00a20d8c74d918114be576c79c892d23a210944d0cbab178a2f0cbc58ec714822b648bb8e7b1aa91096028918114be3a6c1b18f39125a1edc79488ab11d60bb481990e317662eb4418940916d64c646d78e8b1efa074c0ee800f27ae10942018551095608949bd89a1191d438e45588eb06d601448c08a5f1d360d8c79c892d20663ca48e895db05fa068c32988e1159a29d451b8e6700ce37040de8744834747442ad8bd12bca2f24b3090e31e5e2b6c56c8a4312e245dc2db87d3009211440d182e8a0673ca48198b609e5347442ad95db17522ef45dd92ed0ca64874794520586420e6a52fc8ab11d6014490282ed0e6e09aca7e95ad108e00ec088839b14be4c2a902c051230253ac451821129d601448c08735114622ac475800f2a1e0f4c902550faa1253241b1873505da00ecad384d72a1e579cac88f992c521fc41c289bcaa1f542401d81131146135c31d852929921edc1b1873505da543c99b83250fc258a44468221191d543ea84803b0226135c31d85292b4e53243db8f992db622341c2822126f554261ea80b11379366e2ad8d9aa9fb212413495aca9d722ac475805105da47049a9800ea9bf1ea44968dda8c531b34314519190423e8a8c0c05123024642a4ec02703c631da9ebd30b005a042c631521d9d8e2b628c8c7a9115623ac17683591b3e231460688a30e56464430193d703c2078c3aa801926264a6ca518c63243a4c2c81c855109554f5e986882108663d4a8c8c7a906b2367c606872b05da46440f094fd262546463d483591b3e4a0c67f4c0d9e3a47046065181915623ac02882ed214d45d63d88363293144fe176930b261a0c940f180890059429e394835923824d4c3d48d9f001d3a3639488152d0a1a763b2804b0ec101465a98b5b0d3a22ac4758051105e28ec74690a717664e9c4968c592c3e5272853c82f0f5220c48ba8bad101a0b3c3b091530fda1fbc01d829102222b04ad7857f05f646447f8817329bd3a3645588eb0d3a014451d8b5116c22c7c751882f0ab61cec5b1869b107a2324418913f16ba1ca440682cf29e2454c3f687ef1b7600ec2058a41029a2b0493485b7007a28cc3b58ccd05c2273a028c69d115623ac0288adb16ae28ec5b08f291d462d8a711c9fb04dd0a36179833e80a32d4434e88ab11d628dc5218e9916ae2c7c2ad873b180a01445b1869b22ee384c2db8b4f08860a3458291e51c464f5c5744e239c3a347404e94ea851b2d3c5ab873b1c462ba42ff8a3b051a102cbb74e238136301470e8d1d013a194485392b30e3e388a028cb57163e46045b0976f0ca6102c70e8ae91d1a01441b38b4f089e1ddc0f793c2980b114460254fd814e528aa7ad3d716ed53c63d48a30a9d7194485354918f5224b48584e8d8f523cb4496961f1182524445188a50e561cb400781131d1952463b1875f2206293c4df8c5b05f2042c1ce525b8d9a0f6c4904daf9e3a0d746d75181924e460492d8c26a75700ec36689208cab19540bec17d0dd14ace1798e6ca45b3a2c8e05199a33223d24bac97505f6044c91647bb8bfe1eec9d5524789b20cea4bac85d04d225d439a91c989b21fd234ec8ab11d61a7487dc933248e4bc234ecb6116a647245b18b5116b222ac475836b16ae2d6c32988c929224acc6aa869d02ba43ec53254af85f63fc44fd93ef00c94fb6179834127da0d1aa48c55b119236749598d551e520adc6ca542b86820d1c1ae820ca70f243448483cb105e415a9a9c73526a54c662ff8feca39322ac4758ea3a74e24b4b0f949d1d45464601a81110c6a18ec27e90091afa1a3c1cd814728562b0426e800d04dd2b0626c8ac09d4724b49d38a13ac5a2482247cb37163e123c49c8eea891f2d6c58f848f126a19a447c8cab18c24bbc07386b906b22b744e394ae891f039c35b85191d46123a28cc8cf11aa2f42247cb5101ce1adc348860d12720d646ed8add1e721ed445c93bb037a2d8c5ac8b61091e284c28c4dbb8ca6335c6848dbb24d123ae4758b5ea03754fc175834122de296c60f901a9c8b24a46c88c2b1c8a3052518c729239123ae5ad88eb14621c4c38880e729d6409c7c08b1f16b21ea41ac82eb26f6367ca4c820c91d72d6c0738a3111d62c741ac8b3d16762d04b088e9b16965e149c39027169a407c7c089bd013645dc5208cd71a12464451748eb946223ac5a850fb948645da658ccb104213b1e66b8d09145e3b1c87d48eb81ce53ac4758e9b292123ae8138f810d222c7c4de8173007614a429b8b61137a4dec1758359119e2d4c2ad9319169e113c47553198ab6026c3da88c50bfe16e49a28a4103523424106946904424c62a75d38701cd51a646795bb11c14816a9f82109b9f))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f145cc8b771636338457f462fa01a2ac4aee8af7170111062a18627007211d402892f70a4624e443883d1006a00e497b893905e62b748cc809120320d1c16082bb072a0e74423888e87a309a41e88441221618bc089886e90e3224444482b905aa11046c3882d1d4613fc2848395266e229445382f92c7511064088feb0882042cad4886e90cb0bcc56e83470ea34a6c1ce45438c4e0f4c4328627007211d402892f70a46130c3a8963510de014497b91d10a46576c2618627006a00e47e8893905e62b7495380b928360d1c78e81ef0582081439c8407072a18c41cf863d17ea21c44728acd1d32150cb028b8125ae2a8a2a1ca751d32150cb02487196de2d9c97f8b7116da49947858a7e8ea300d449c8751279a096c16a888f1f323ad2432c62710ca0142437d057046e003a432c03525ee24e41798add07a6130c05c834705820aec1ca839d1116211e0858ea28c4f3f4429180511272189c3a7c2ed00a22b7445c8359138e4eec78e81af1d15189e02892f70a463f4495492210c4e2194438886f105e1d3c1e5893905e62b7453492a7007614c442389512bb618f4333866b279a413c0c580b90e1a22f41a19313035206c4151839f23922fd65c48f551779189e02885231fa24aa4910805125ee24e41798add14d200ec2a68bf5111e0b6c14c8027051e189a5fac54d25ee29a449c8add05e64e246c38bf51d46189e0c5839b21ba189c3128e7f1e3a100c239474f80a24bdc7e892a9244224e4261922f10de46d43a893cd0e9e0bcc56e8f1d01720d1c0da820ca45f01447e892a9245d1d463a885fd0e092fd67f28bf5001a00ec2398e7ea713512c7f5522f80a24bdc261893905e62b7453491c5007602e42a683470ea2223c1068f990365488602889391bb6014497b85231fa24884953893914d223041a4803b0a9a5554417884716b22ac43fc922ea54f2e5c5c38bbb16ea2ccc58c92a715f948be5a88b5b16a62d3ca048b58a4430144902c93915b947264649388a38b0b6c1478299072946d601b8c5510c53f460288f1f92723ce2784c29f03d530a69e6967493ef003488147518e1654040c5863502823f42291c7a900a24bdc49c8add1f56376c45f88c113ee148c35a86b90de200ec1e991991e3e1d447848c28a333451ca0d475185e63c7478f872b02261d44994452380a224e47d58add0f524bdc534852300721534aaa853112a2199c33593cd137e224c14b8f5318ee0ff421c452380a24bdc534893915ba53842618f1f0172506a247c523091d438e39482631e6e1fca853d32f20b32bdc5da4481913223445c18481165d3f9e5c394cd17851d4626e89fb0ea1305e72c8c170ebd36a64648da89f634f34a864f1f91fe3c74395800e9cb31d8c14f875e98ab2b0408884c30456003a560c035006e491a534c111006a0bcc1ea93ed073a27ec261839701564f34b3a97a3001e2b040d88c5526f61d4601483c88a0b24d43348e5923320eec613850518c21c2c38297c10bfa062a028c051078a1b1c4968a690ea222fa75ec3d712413a2e55288a91d1654e274dc72b1dad38ce03a83129c170b243fa4ddfa5ae2e02614c2fb022600ec0328489028a3f9a504c5e71f6113e616b81ff048d0f161e28e9b00a213e407386c90d8a1a441ac8c291bbe590c70595db1c664eec0de921d0b8e23143da8a0923ae58fa504cadb15b229d468489b714122d3a719c5eb1e3d382e17583590f52367c46285c72625377e02884f901ce1b143648c2905d615dc853821098531edc66a85c724410f1627c860d078a471427c94812da10f1602884f901ce5b4436486c50f6e0d741e288c491ff1cb49e8448989120e6a2c5c73509b257bc424922e89f301442c585e70f6a231487d857705e64dc41ac9507185223fc871809108c21174007956503720e5482c90090b9a18c49fa84dd09f244f247fc2f30aee1cac39688fe98530bcc028857714764d4c47fc757001e3af4af7458b91fe0144614858a9a33224c44482bf05b530a62bb82ed115234641ac8d3d277606bc007872b2f4227c404992048b17162c87d805126e22d44028857716b62d5c5b08b4f16ba194c7058b590e561cb40078e33022602d46ef863a8b1730a402882f326a615dc51d858b1c671b2436282f300763af4007458b80a20bcc9a993710aee28ec71990090b16003a614c933185123fe02888ff0bce47228a6c8e51f9206943fc95c89d6f2d74a438b5894bf45345ac4a3b85f246d247fcb5b16ae014452f88ff29022d445b08b590ca63ada47fc051147623fa9a6c9bf0ebd23fe2bb82f306ba4dc4794872b0e5a003c08980b50d1201941ea95652b4e1b1447f532586ca369290ed21d191d4886673921d9a9226f28e4c35d1f6108ee5a68b8917662cd416f823a878b171c1e28343068a229417a82f707c20b0c16591c9001d479e13783989f570d747d551a38c76501431a5059a0b246060da8346a1c712b41fe93e2a0672d6caee8b5ca01b57dc5da4f2985e60f4c9f94ec791fa14346134ebd822615dc68c80b507a601941cb814501313a8e15083c89b9b02bc6e64e7b8a12110268cc2f30ada0d7c86d86c52ac930a68d1919894bf0bcc9b8835d26a61cdc0078689022602d41ea8d191a920d0a4d0c5eb0aee15b405793710d8a4d042e94807a442386a212d00d13e1068e26b8c2880a3) (ReplayFast.packedGroup 6 0xcee36586cd200e1c9c3e2842f21b9096e99991fe825304a47b5833b0ae21b2c3669007098652cc30f825b187e304e1ec920d001d096e4258731187a30fc688825b05aa21dc166804b0f021022261c6cd0d96401c35b833b098630fca6991510ae23db4007887705f6044c994804b09121374b0e8eb48def4ccc2d244c38ae21cc478e433b8ae23d5426191cf06761b2c3668e232cce212c55190152646003c089930889871c9c21788ff182622a219dc6f72dfa473c261833a9eab3d547b544c38e62130a7b5c6f72a4a0f5c179885f2d513d568a885710d961b3435b884b1ed600ec48c8f5523fe169430482f3041603529e8c55711194f365e38bb90ff22f327aad4b30cda188412d82d50aae3d541cc47c58d6e1b3436591510e4e39643b18aa30f8a079461f8c71040241da9d5c1c91661491e22f84a6825315c461c8a3b12ea0bec094800f187e491a86ec6cb0d9a43729c4c2010f213dae7b5803aa6e30bb4b4f83b305220e6a9abc92502da468c31d83ff20294cde398846ea60724b485752ff90963162973c3dd2e254b7e1ee94dca4cb0bd4ae7427584ea596a92dd3ff27fa39fc0075151925a4542917c6cb0d9a246401d81ff068a0cfc17b9018a4430fdcb7e41298ae21b2c42d84d7025218ec39a9650a3cf063409f81430b510b4e12e82d30599375604085aa97ab17dc2b89317011a0d946ea85f706ca2f5402588c4a36b473c8da87f0a39308dc6dc800ea36b473c3a987f4a2a3587ca62910b9ec64eaa87dc7530095216642c92e6a1bb11bc551504f84060d749f08f9e895324d4254504994d20ffc5514f77aa722a926d3c8590fe9249e31d8631027a3c02319c0e705363ddc01b86cd07b6044492d95930c66249c31482f9072e0e746d38ed08c5304441ed86cd006a00dc31486fb0afa0bb431a8ed11afa479a7bbc29b125a4e9c7bb500d84161cc43c65007801a00ec237886120913f461b28a6e9f632184007845f20293d6e662818c8def0f64a2744c390be11a43c5429b81ce0a6c37b87310e661cbc261811102ea3a2a261c4c321f6039c3ce86f70e5e1ccc39888a505363d6c36286a900760f4ca934f5b8db6409c00785330a5214dc08995a70f221bec6be820305b648ac7aacf991119130e073879d0dee1cc414d86b30d6a130c954846f109e3cfe10587909e173ad480496449d7f0b0424744c381ce0a6c37b86b109861ad439787330e6222942fc88bf118a24d4007803b02264ca42448a3d09ba12c49818eb49d1700d400782fb0df5388e6fb803a981b232475f890897eb27c41cd46f78536039c3ce8d690dee37dca74803a8def039c14d879d1ad243ec60f931b181a210c69b95af02161bdc35c8bf48def31cc37b803a981b039c14d905d0f3a35a46398c0d001e00ec282848e981b1e746b4800b0076303442786f112721ac44484d698a6614dc3c54c0d8db643145514bf582ea2fd400784d9026a402468b4bf582e605d4a5746fb9c460e7237bc85904d21fd42478f5a8de30afc15d878c8d631bdc37d88be8a0b0b04162878c89871bc437a88be8537039c5fa829b12721e74460872f0e661cc445184c30d621aa2261c9390f3a141401c800f109a1534261955506620ccc959429b97ea039c606879d127221342a68a691122222414d93cd0e161c1431b85fd2a0133de20c81c9160d30a65c494a1173130365fa80e70f3a24e46148c0d001a37dc01d8111234615dc45f85f908de396a614c9390f3a210c23d8d371f6230a42bb8cf69a6f098c40987ee99ef22fc2fc846e98174cd46b44bf581ce43ec5fa88a30e661cbc354811318161ac431d8d7d0072132467b46b182261ac46054bf581ce1e747458d3717e93b468048f3f1d6b00a48034e8b81ce1e7460f8bf5109a29a43c5863b08d259425facbf501ce1e741ea8c7299ef1a3c1378149266d097e12f839a8d631ac476844998932090a639caa31a9231cc3c64c7d91a21f4406c8f1097eb43ec26180e70f3a1aa45fa884d13421e2c23492de97eb43ec073879d18fa0be46fb8bf50076210c08889fb072e0e740d88cf70052052479f4cf7a6f60f2263ed0fb0986039c3ce8c7d001e15f467b8e8b07fe0cec31d884f02161e3434782bb0a16140c4464cf78c6218d40889151154531f62618c7d1fd6003c0858c1f19ed3a2e87d8d7d01ce1e743c7878b001e213c9ee857d04de044498d9009073139fe298852d1cb9369e0d8937a9ad3455c5b84d3784122682670cb8916ee2cd458d8aff25162ef2240c895090131f662a92a300752fd63c6820703624d5c01d4ab186ba402a551c78f27ba1e2a534c5310a5a1e2a4d0c78d0a6a1e3a4a8c36518f9039e02880910d6e039c1eb8632917321bc01d4871a5fe2dba437c35d1e51219629684a68123014404886b301ce1acc2bb941d292a4c7c31d89390bc64dc44d093412a02211e2a6870c8e9f0be4b418395073a0a64b77409180a20244317c5f9127234da313cea30729150e38d87d28a471334286448f85f635a2048c05111560244247444195622eda048c0511272148c7e8874f0c4e014449c8091058a0b2c16488648123189c1e9809087a323244868da71f9102462a18627007211d402885231272110429d86f7117e0f4429195db0d22189c01a80391fa2014449c82f315ba230c8cc8349012240641a381ef0c5e)) (q (ReplayFast.packedGroup 6 0x10f638888a8859f00a421882378ae2169496391fe81031e9c120401fa2a22d7c11b8081003e2114914401f846e020400f9151108a005493c87dd087a1ca440682cf146252747fa9217130a492a3eec571006e4ab433894b30cda3fac89d8557111a0a3c14c82971806488221ed2790fba02044228237087a19c4a598feb254244ec2b8803909ae249c00787f101f2021c95d8deaa4f30204422823724f22492956d3490c6218d426881051fd65c3a93cc081108a007c8a880150fba4ab41ef9278a55b1ca440682cf21fa1d843f7888d25760b5c5275279a4f202043ee8571115a2adc68492a117e618f4aec52a18fba007c8a880150076020442282372542249221ec57126925bf421e52a18ae24e8415e96fd24c619c43368feb27a149e6040823718662d823eec081046e1f72882c1e3220907362b881cd0c6949565c68eed1751483638e9476846f454411b8b5e8dc7473c21d87f10a02483211bc6cb0d9a22b401d8b4f0d8e1a4455a8d99157a30ec371823716a6113c7c98e130136226c17583dd24aa1dd2535c1ef1ab51b8e00f8b5a846f08dc20580810d961adc422801f22a2005493c80bf0d8e11d43668691254229ac5ad8b6100762d3c4568abd156a1b8c61d8d990fee5d4c0078b53089e3e4c709809b11361dd41ee82f724a929ae24f8a6b0fee2d6c4568ab70dc629cca5b8bbaa5431b343658cf4846f020436586b7108a007c8a8801524f202fc36386cd0ae2587467a8236a4f319c4a59866d0c3e3fac2ab86f78fe20a3c4464237915a11d411b8b610dc61fdcba986f7001d483615c888c8def15c437b91fe99eb25d401d41ad86ae0d02040c571035a0204332863119ea24c4906854d1e6a498c490525b976a2db46c68b8e99eb06b40408cf5022215c43328631126248342a9854d09ba4ff41ec9608a41b24c467a86652b721c2c2f89500810345440408b5ea3c71d34a59500d90a254923a6c3d70e9902068f1801f035a40340e28081241a3b9c92d527185b20774124525b8cde359ca59863d12362394a4e81e30e5a1cac1cf9221ad16003a906c0810cde2d8273cc53b1cf1478e040866f201a18f486ecd672be62d82806c08129660f5c0d6874d85e654944fd885310a240ea040c1ad003e15c43188635263e1d3404085d700b605ac01d95452912549421e91a1239d349600e80e8810334948a88571035a18c40409429239e16a4304900d1dae1d5467f500da2a234940408571035a18c48e78f350a4a13ec1fc924f017e007c00a863501ea5c741e58a6d234222a4a4487530212223401682d920ce22c455b8b611ed72c7c712c9e11afe2cda040cd25035a498c8a885712c3a007c00a8d25010206b431a843d23fe16948bd80e52bb655c449281ef105e38945ad4f498e5a07643b04d258ae206b431a81112a8a549248acd13005a23f414e87608e9b15c40d6863100723cd401a9279087906b68a88b5f003e454400a86b70d9606b43368557296619c431e80bf187e214c16a888d137e5bea0d6d15116be007c8a880150e9a02fc36386b70ae2245404094292b3a10bc21b86cd0d9600ec35b86cb0aae06b43fb89bf0eba04240078d2502760bbc1944d2596c21b8c458834920ce07e416b8240835b214c44682d5005a0424a5181ad001d02062b891ff0b4a5c9c304808b01022a76a518c16922b1d3405f91510d8e1adc00f8571153a102ca1489150b5218245ac95db1a4931364568c4d296d349699d81bd19fd2a76b0e8915953a2d823a6c5711a4a28f4ace93290e9a10bc47f800e8e9b007c36386cd0d9615c43a682ed115230fc1fe8739036a0f64b09834706ae40623a6c10b003e454400a80bf0d6e1b3436582f3004600ec48a8f490aae1d340164f4988563ad437e800e8e9b0b54a65888d12323a8c3a64d258d6e1b1c8a8857123fe1694304957d01ca349262dc2d904920a7c44646fd85f200ec1328c5b0729007e00f884b1f5e0f7c00f86fd10963ebc2b88f491eab1b1c01c846d2ab6496a789cbbb1666397c58c4c3d821e468a3ead5290bad1bf600f86c71ed504a644a87d4803f007c39781290ae21bf4ac993a107de11bc95a886187be352237ec01f10aa1cbc36586cd187e096c80690dc84b72154397825b09b211bc95a8d4905824a8443b87ee84b71cbc6d3902105864a8200fc57104b6007c37e87271152212c78946fd84b604a42b886fd0cca18c48e7926324e11bf600f825b0ae21bf491096fd1096405237ec84b187a19bc31e9151003e096c0948571124a3d5437e910710c20f7492d803aa20f2d7c79fd6eb20ce33aa37ec57104b6007c7aa8f3f0df93d5601b93569e7f24941ee8203007614b43c846fd84b6249409491510ae2484c31d86fd02da40f4030951706b6478a61ec25b025215c431891cf24c6220e425892484eb419c4c7401f8f2a096c09491510ae2212c05f925d0f422474498888310ee012c93194b3003e0f7c01d925b10c200241e1827490c34ab404391e28677498c492425b84b61e5419d425b8d9a1b2c425825b007640342378f3e84b702fc8a8825b0f8b18f43c0d6f9220d096e61f878104b64b2c025425b8d961b348038781001e454435b812904b6516a3c0c6cb0d9a401c09492df0e62212c3668571110624646a6800b07fe1e0431c82cd022a009c13944c390c208043c693370f21) (ReplayFast.packedGroup 6 0x2d64533933b0512200c4e98b5315d216f42298e648e9b52dc5ac433b9fd600b416a9054846f15c481289750d8e007c2d68db923925c9c7d89216810b018461f808503d352cc30f80d0810b018404293e6822b21f415c87ee810b1b3400f8061010a109c19d818f017e04541e181e90ae208dc2d392c6846f454400f80610d9a0214213833b2b6e21142b88feb005a5d4c82a972b001e16a44528053046d0cee9cf8fdf120a003a0f4d5b710fa0b54ba9802d001e3f7c0c785a6810b018404294b30c3e034461f40858d9a1b2c01d808527ce0182042c6cd0d9600ec48c80bf022a0f0c366801f00c256dc422833b010a3fac016975304ba5cac15187292d1a07a22d3c1091435021603081150ae216b4b93808509b24b1a19dc57110fa0b54ba9849f005a003c04285ac822b1b343658cf500c1036e0058c3c80c3036c0309151003e081c2b8833b2966045421a84270b461d341758ed7256a282c2d3884b249e214439c9213287246022d3c01f0ae23dd4492888d2aba152c01d4115867652cc33880db22a2007c1038115137e096208ac5a7003e036c67c833b296601848a882070ae23b5c08a884b10a6214401d83df124221cc3c08dd5267d1e0625384ab0b3e5ccc00c411585d6007c7ba892507be00ec08a922d010e52ec60983311da9045633885711e02152c67c94b327fe045400790f310ca075c255859f2d7a00622d3c33b296601843a6433b81b601848a8801f040e15c43188635067610d479a80370b4e50a43c08ead278e4b0c1758ed7035e0ca23c0d4290ae218d400f8a050c623cd4a1e929b0a5a493c21a8e5d2a9652ecb8e82eb06622a922d3c57100c218c43eb833b8ae2036c00f8a0500c218d43189151040e36e44f7895b25360cec425885310a240ec9318a9d05d63b5c1a38407036a1ce219dc0610b4e0cea06dc01f01b610d48a880bf0f8a036c3c080bf003e10d4205915100c2081c2b886310c6a3cd407a971d07962d845af8e59115a2adc5398e25165e395c5954e59982644347b58ab68f03036c03085710b4e493c8f186308b4f0184a9240db8b4e01848a8801f040e15c406d867129661e044df8f491cb21d9c3958297001e30f4428854b111930f661e803a9bab176c9d6478181b618f48a880bf0f01304e10194ba924f05b446fd0f30c7521962a588648b4f018409cc8531ee9036e93c8061a2a2007c10380db0d961b3401d813910a628f403085a70862567499497b1021200b416a933320a901868a8801f040e036c36586cd007604e403085a7a9660b5400f843510a60f74916820b0f220b3424582951119081e3cf801480c31b2c36680db0076007c09c959d00b601848a8939f046d04e606d801f040e1eac09c82f11b72021ca5992b504b104e68a8801f01b6081c3d586cb0d9a00ec429800b00121a4405f81390c7a19c4a598c13137e0b546b38767111a077c29d88df221a2adc55f8d0914ce471c4934139803e1eac429800b001215c409c91ff010a5c9c4df84dd0ece00ac2a8952103c9081e36586cd01b600ec429801f0ae2081c1788db9010e52cc2d592b505aa48b43cf820b0b4e32ba46fcbaf16622d248f08bcc8933082c6ec42078d961b3406d803b040e52cc16a80090016214c00f91510ae2375491682f707ba08dc3cf952b041632bcb148369059a16ac7e08498846f0f7411b45a789262232103c0db0d961b3401d91ff00a6015c973922c8273002c05f811326520bec1ec83971d6a137206dc6cd0d9600ec00f8207084e04e4429800f01b6007c213800f0d8e15c450288de840f081c61f425983c61d9a103c13913de007c10394a3137e3bca103c139003e33e4363901922a21b2c34880bf0ae2096431e861f040e00541758ed707ba0d04910933f06920064255853b0b4e22c45d78bcd0dce3aec48d45a7956e2afc6848a671236249a12cc13923fe007c67c86c7203215c412c97271dae1d3c203800e84b30f641768341068e0c74160839482731b34365803b003e04e42138853001e169c06dd4b305aa09641ee80da8b4f04e400f8427001e1b1c2d388dfa0321d3e1ee820505ea0d1a2d3c139003e109c0078a3d0bea5ec442986cb017e0f6413282050e9d04e661f86cb003e15c409c87ab2946518c3b191911cb217d4a5991ff22f64b4c31c84dd001a079436594b30ae247fc8bd863909ba00342d3827310a60f74b4645a7a2f6355a09cc571003e04e430f820722a2005436394b3017e2d7c16a863d10a63cfc1ee82cf03fe5a3480c8fc104b20a549108243001e2234452849508110b3e1ad801709f1081e3548206846f488485542078fba3764103800e82731b2c05f801f22a215c42d28237059e47fc2fa802700ce4b4c09c863909ba00342038d5704e62d7c4298b6116ba0f7445482dd2d1a419c8868ab71a125bac2d388df0ff2263c595533385420a7cb455301802e4c52250c6cb0d9a00ec42e801f0ae21cbc61c8aab00ae16a424684a10f154b1e8dd800ea56b3e64a4f4dd58bea3752950c03709ae4ffa93cc1cd003d48a63d994f2a4430f74ac151c38f321c9c72c50f38a5a0ffc8d141cd8ae243cc0e64c7983b64c023ebd24f2a4904a609487d6933b267463c91c28dfb4c2c37e521787fe40e289dc4f109d61b9a6f5cbc9169646fc599498597921c545dd49278dce2ec23eec45f0811))) (q (q (ReplayFast.packedGroup 6 0x18ae0898085186518160898139010a18141eb926118aa00ea302c113027202141eb82f324c23fa470b803b1856134408886368943098c3f8448f81fe0e02089c11316bd11de425952482272d4c08988ac80ff01fc7e6425996ba1c6c1034113891e156c3028477010a12840e2862b156e044c36695bb003e34244db82eb19ae359c09c80851cce39dc47288e116ae2144033840b073e1fdc6dd89251f9a096419288a329460ccc6be806505b6042444685490d1d1b3600f8d09136e359c09c808516ae36ec451872b0e5a468c007810f0075096636688a3294618d43188109099226fc12c802c8d9b3b5c88987628943123c31584770c0a56ec4258d670942148c24c8209183e3a1c37091c68943007c25046c78e662a92302c62b16c111de00f862b02720214a9283d705e620bc490886d1096214401d862902221b1c006839d23460e7c76883b508ee06ac0d881b90ab206b463b93c30c0a576c5a8834906aa22c400c8ab7157a4f8c66b8d0918765924818953b0b1a106492d46cb83c21d9a363c11107b60e5a315c139010a18867b28c568b4f0a4413741ad85d606b22a0cbdb0406148cabc8c708a47080c83b41ad815606b2271c41919d9130e61d8d5a8273021409c44998e4e511a19dc80d0e524c7212dcc7703be00b20f4c8d90e2a3542042c085187d02fe3298ab7156a2afc6998cd71b32299c78a8e6723b644d437386e90a260cea042c01f0d8e02144ba82a50d22096c47581e9091e2d6c4568b3716c2233c5ab865316a62adc55a8abf1a66130c66b8d9914ce3c5422980bf1ccd123e00f8b5083d307a404242fb869255fc833425b8d8e021442e86cd0d961cbc24c820b04b61e320f4c85d1252231a05fd13506761ba2042c6cb003e214c04280e723da24b43ce82c7057a34043c894cb092637a2042c6c716a607a4363801f017e23ac3488e63010a2d444568d67156e2ad455f8d33098636645338b5b226a2d742298cd70ab60a9438d8a2f16ae0bec32986e91e2a399c19dc151017a3b6217dc04905ba026c1528b4b05ca0f746668341013e0d5c57e4085803e398c0f486c7017e23ac042801510a62d442ad8113221a22c41a482cf245e3d7a089cab7156a34245ad8113175a2d1c59792371791044e6b3871b1bd6044c17bc653238d081e59b91bf163d044e59491bf168102fe5af86c716a602fc04281e9002a18341038113115a0f6417695db1e9d044e08986cd0d96528c8c8949d0dfa4f5a103c0850d8e07a400a86cd040e4434458834900460b3c9174207803e1a445a8808508f20a9455b8ab5157e335c6cc8a6723b644d45ab82070ca649a437386e92276144c2a0815117ed081e05f8b60810b1b1c5a9801f0d221b1c0f4808511d62d442ad88ad156a36645a78e1316b502165af86c716a6021410382ed07b20dac00f8e4505fa1b1c0f480150d961a442ad82f705f622c41a48d9f0676123c1ca839d2946003c985862121fa2084216852286770b049e142fb8ab62adc55a8abf1a66335c6848d9914ce57f40308e150ca649a44658f15249a238489d94c285ef22b455b8ab51a123664afe80611c2a521c6ff408587b2021410382ed003e391436381e90d2218345c28b791706585c5c08b65170e3e4c456809b156e3c6419d8b7e840f1b1c0f4801f0d22081c4758b5105ee2d846b390dd16a65a4c0d296c10ca6156c227871b12f2354217bc1e9002a214c365892929960af4623420796be1b1c3658b5305f61b1c42982f7040e443217bc6cb05ee169c00f80bf0d221b1c0f48b51002a2adc55a8d992bfa138c03045a785f6528a271c6c70d22156c70a88cb1b750bde5af801f017e07a4aed86910d8e0f64429860d05e648b4103910d156e2ad46848d992bfa37fc78c8fe71f15081e17981ff29a102fe1ec80bf29a507a642981e90f2a169a0f4c01f0d8e1a440f482f7040e37dc7d882f116a22d7c105952b195e0d2422188b109872ad46cc91db16a5044e42983d90226123c69682b9261615444468f9909fe4ca217bc1e91c8a007c363869105ee2ee45dd84a1915a342c4db42f796a20bdc4568ab51b3212845a942f7975e2dcc5e693cd0832138c5e342cd970a2e0c5bf8b87119638da0f4c6cb0986081c6fb8fb100160bec0f4820b07ba0bdca6341e99bee214c16b8201046e0b34121849507ba5a340f4888c859b214c7e081eb059a0a7c48c888a85f7002c00f83d902260bec6238f0b0911130e00f86c70d9a1b2c8038c1f098618ac5a883dd188e2d7c883910d2e822adc55a855b1a1226dc4c28dea8c570f64179820b1e3a1cc4a6344c38f42130a2d3c7272831128689a809b05d64b9a19dc2f31152528c75f834684e71c548df42378f4e4e220f4c29504e502fe615862118b90216453862b18ce307a030cbab16fa2dacaf58b8c803f007c03086b71262488a030c061108a02147a8806122a2007c10380bf03d22114a5986711fd600ec2a584d70ded07a62b8806117e602fc0428845255a00ea05fc0851e420182042c6cd0d9600ec03081e900c24f9c3668571010a007c502818f22a21b1c0308975054a1a4410395b7108a02fc23c85830c1a24648128237081610d4213800f05e2021c56284a10b521c4419d811f0b4e04241cf80650136406c1a48b5f11622adc55a8abf14e634246cc8b3716b61d345b088cf11ca) (ReplayFast.packedGroup 6 0x15f49c18a9100361e746b685dd1c5a4c0c175863d0e0215fcaa6904f0406545c27c9271283e0f2c0b8872f0d52026c02d83e104de55648e895a707361e44831839f0886271c81a8975121a41424bacadb15b2290c6848e3912e9271e5cb94b9194616f22bec3591c5a4c0c175879d1ada18f4380857f187e271c2f58fd10afa35ec82795171baa016c354457d914615f460f820921cd35ee61f863305d60d646b697a101ae0d0c4de8d7b041605b41f04d7b987e18cc17583590c7a0d0c4de820b1f0218d24e3c70106b238b461f863326060bac3ce8d6d0c7a15fc6bd89c71baa385c6ff85c70d9245a41a14e178e0218f41ac82eb1c5a30fc3198d7b138e18d2705caa500a63dda6ffc2eb06b2409c7c0937b137a082452d800b20313756a8b86350c72171c2978a9c9b7711ec235872f2d4d2fd6176893325e20edc47b8d3b2d7e04f45fa47018f3a1c02692d16b003e27be6dd89ef16f1279e91d8591121f2dd420c8bba8aff15fc3ce83591b3d15fe393879d0afe002c48789391a4a35b41ac82eb209e279c86f849925c211ac1fb84690416180c00e875f007637ac4df49e7921e24e42bf886713cd36ee4f78fa89a4b243c2bf87270f3a527427b842f0ae600b43af8acb011e22ec2d68f991e45243e3ce8dda91cf2d843248b508aff1e742bf8dda91b31bc46f4457f9b761c9c3ce800f05e245d4a4e8933127222a4562805900be15fc4df802d0ebe10cc1788d6d06b2180c1928d252a120f1a2bfc93912661e74393800f158a0bc4454857f187e36ec496906328ea017c2ac88d90c0a20bc4de83cb16c6243c5b0934b16a1236649c89330f3a1c9c0078ac505e222a42bf8dbb00c6017c02c917511b237543c48d2511ce38aa692c3651fa23d6c69248e78d0a1c9c0c7814b063646cca99860291b3110c49c89330f3a1c9c0078ac505e222a42bf8c3f1b7624b4831947500be01642ac803708de35b41ac89bd091a0c941e588d9073e1fdc5b1890d15b62b645218d090b6e239c5cb4df780720b6a6eac78d1342555a6ddc727001e15ec77a49e790861c9c3ce875f249e213c42689e7293a10a4216803b003a00b46b6835905d633146ea8dbb13e602dc0ba89bc9bab02ac6ea4deb8156060c6eac08901d136ee76684290c0533563db8cd49b731af4382414f829e2cda6bec9fb27de0e5a6b3c14102c60632680c8c91e4e23942748125298533e631e92fc99eb23444698ba084bf0be412f4c7bae0e00b21f5c5dd0ade0fac63d4cc18ade16acac08053001631ecbc785d2995f269c6404c71815e586a633c1e3005931762d584b1114615bc2ba887325c2333a0bec64502f9315645385790cbe0c8a61fc97b174a2ec431f8b868937126c00e4c3da26e1c844044bf792860b844048723145d08e67cc94f6844f0bac1af808d0bee4ecc462822704720cfc5fb80f298671e948274bfb81ae4dec7028aa497ef18747ad444d889a16425f9c48d087211bc2d08f3a97af29a426e4b73a146382a54ec1730da907a60f48bca9537117c21484aa94a300b46898fa2935315444d4884d0a12223236dc7131cc11b5636a801f0db5286e285868693df15742ad8b8a9353118c2a384aa92eb2e745d4926b171d231e31f8693118d24660e981fb048924161a782e300d20c42475ca73266a070c5618d090e2a3cac71c8eb306020eb4517896712ee274a46cc7270f321d7a463cab7156a2afc66b8d9914ce39dc94886e7081626a2442c1bd23d21c443a34865808604bc5fd47e3811e0d942fb94ad01e51f163eb875f00720afc3e288888faf1d7c29588930f8b127487e478185da0c94986808f28c11bf6700886711f91bde3948f370eca078c0ed947109fa00b2366c93725d51ade5c48a5117791a3e4098ab3111518ae0f1876087df1e6c4f3401f87de587c1f7801f221518a6582835115d1007e00f86b707de119e1ee892087df24c400f408589261e4200fc0850fc6007a110ca6d2af6117ca4241c5ad7e45b209cc3ff08dd007e00f8b5e82275544942410f8222468a00fc1130aee021408783ef0c522f5c7d7868f003e3304b1796a08213208c446401f810a2f5c2bb862b038a00dc09c801f08c214b4233852727fe18c431d921314da35f46f88109137e22343b382db046208841a1468f8c520214089810f17ae3ebc1f785770d1e007c54d462b806e15dc7aa4629821e021480646058e4e1e543c543ef821e0214628410f8272021401d810f07be3b3a087c0850272044c2bb803b07de18147d789210c52071443380b719821744366862b08ba12348d18a6d0ece043c32f83468d9b044c0428139007602dc66084430c0a3ebc314882f2bb6331c5ad462ba68235c43af4629810a044c09c803b110618162bb817102da237c66043ef822615dc09c8085003e58b41f7803b022218a400691a287df021462b4113810a007c089860507de23ac42a891d0dee1b321f7c6050226007c09c80850c561b3442d84d724c224749d08a6d0dee1a3c451857f2a1639241f787f710fa21ec7fe84730dfa22c455b8d0916c21d365a89469166d1bf61a4906727be4b52347c4d710b6007c9508bf30c7635f40848feb28d90fbe26b885b006e1fd41f791f1257615fcb5f868e8def135c3978c6d110a4084851878c8dc303fc0cb83808d9b021409c81131ec63b3a347d6e72a25)) (q (ReplayFast.packedGroup 6 0x418c8928c2f181108be175835f21b64efc6b2822ea2174314742510782ce05941a350fd85da0e6a879c8a321c31fbc29887f289ff228c2bc85770fde1fd427f84daa1bf18cc5be8b9b21bb157494550c58af615e400750ab91464c2c18e85a90a0e16aa84bc3d32465414661389330d024bc281dc0372d5d2fc65f89516a06b18cca408684a06319c407340d785d60d64989803502e208349bd40539b3e0bac6e090272626035c0299629268a528c2178762a04f1c9c6f394970ec123ee13588faa04720f41e6890aa0371c7488c5019926250d22bac5750ae6003c45184352451129e22f8427094d4036398846b0b9e1aec2e98d0d0b9d401ea3c953c9ffb05943834fe98ec21d7c0f18d1e853f023c33d85a883cf0a7c0f34fd18f363f427f3c8a7259d3f7e2eb85d108ca182a7a1c1751e853f4639394989f6716bc2d6856f0c113ec608286389f5f080c3d082169f5317f46454fa3a422175a7c5c463207d085e397821696cf2bbc5858b6716f24a2c5c74f758e5e41127b5c35721b53d6e6dc8cfb0d7a19ec05b92589eab17b48d8492392621af44914e598bf6005c72c4f51811a17c47214f4fa4de328c93a4f3f83860004955830d025e425a791c3550c0e3e1c6b54f2191aa236c78dc07916c50f964a0917107ca1642609c3dd07be304c01d4e8f802e44840578e8f02d24fc249ac46b14d91ec67d587b10a461c9c82782f310ce24d2544c6a5151139f6a5991aa926b229c4528ed7163e29b417a8fab166e23543d882dd0ec21d7c0ef840b07ee10bc1fc947117b62d440738b5d16b62d54418871b0aba438473e869711ce24d45ab4f1992120adc4864f0b80761b049f441bf8d4a06fa542c50715a519fe47c867f15093c165a98b051a370bf45ac8b510392156c68d90809e031fc460e888f080e153426d450b9f0e166ca73411d823a063c0a541c59266071214ad2cb0b5d07161db88f9052a071400f866f05350a561db88f711f2142c63182ed00120a54542802d13f20154a194295804e051c95b41c5876e23dc47c850b18c60bb495c82951f0e00b40e2814703564ada77ac2ed076e538c7d94c6385da0edc47b88f91952344c415813d2d7e076c6314c3da1ce10043c7422fa64a17ac61e93bf015e08bc24d85d49db320041d58fc89dab196c768c7ff1e4d3b3e89d858c9d9b00444f14dd38bda374a75fc02b03c92aa646b8aa89d77186427488e09d5b0edc8774e638c7e15741264e598aaa1ee42574e578d223b7a724d2750d4a3c6a722c67920d9390e33c85a89c6f207c60a4e2d99963cba712c5650e4228ba70bc7b7118938162f084650ba937b60a4868c9baf34ec04792089b772e243298bd09b1b0baca4c4d8b921e467c5d242aba9960aacaaa4d0d8b9a05cc5514d019ad2408c5514c3d86ca0bac75c90db02ce3d6a02dc36300b52fee00c84b097ef2f6c23582030f361c9c4d0852328ae003c17a8f9d267237b25eac50706525afc2d18686954f1c14386814303152a5ea6785a8952334344574a0f9f32052439a87650a0e0fe4782802c901315cc21785ad1f321d9203cc01f16a9010e6848cd7119a157491f88e10b1a0a2c09784f312c62534012898314022a5c404804300f20c0c5078c3d145d010e001804326b1202666b855d0b1a13cc4668a2d083210344048a0f00f2010c0208a2f0f8e4f52507ccd70b1a13cc8c68bf7127927669988d8c938f15bc2fb87e317aa469498b85070d1526ee4ec93808aff17bc90d448386b2016a155c55700560b6a060c0270d15016e380930305562d5c88f8e2d16c2120c4dd805b018215fc8fa85e716a2246c5668a7516b22d3c5ae8419281926ee2bb879d1b75120e981870105562d5c5a9869b16c50aae0608b510e022d5c9818b6300b638b45b082fd11920aac5198cd7146e33245318acd05e33c543738f2711ca13bc1458483075d0aae1558b530f3a15fc02d91f51c5a03045b088c90bce271c2c989bb00ce2b6468488e5073e0c9417782f11236431423d49c796b210645a749bba64a164c033890d07960bac4de8f9f26f61a247028f76855738b45b0930316c615fc38091f505562d5c46489bb158e33246aa83cb05d626f47cf8bfa93771e742bf805b01820aac7e8891b08f6110c5a78b5916a2476c20c8425a7922902155c70116ae15fc02d93031c5a03045b082fd15d22d645b18b5111921094374865505562b3456d8f2711ca120c4bac803298515f6a5e803a884b29846648a631a120bac46488e51aaa0e7c1e583231f3e4dec4de81a91c15030606093831522006c8fa85dd0f3a230471693030e0215fc175954d209e080ca8b84f9098a0f2c451872f0e62091c04d929b02e210948e8887507c20e6c3c8839f08864b1446f9063138e15f45b193c116a515f65d98b8d17362eb44ba926e81831c045ab91f50bba2d4c17e857f0e02016c8fa93031c5a4e0c54885dd0afa0bac831947316c22ba45ac8b0516c62d3c5aa8011154e37bc2b186e902fa34044dd8a0f1486390c93a809b013a03041a192af1bad34065268acd15b6184c30a84831a012a9e5328a611486332448683cb137a026c93a8b548afb15fc2be8731271915f62b88aa72cde003a02dc57f06b20bac2be805b154e1aa46c583591c5a1c045aa8b571bff190c5b04dd5a0a22f426bdcb8d172e190c5c5405b86b2) (q (ReplayFast.packedGroup 6 0x201c95486b1057a37a2042c715131623640428b23163a2b948b6841905ca0b9c3a18a71199236644899351244e465441c8bec84e31aa449988c1069222fca4080db1a76019447c813b073e53b49788825101e08c41e58b4f16b242c41e285e3100e27bc138889291b32c0c16f8b00912721ac5718b09161647ec580486b95d22c7c9458b50900f24cc85886a901b634ec03288f902764bc4412880f09521ae407392a90d621ad48cc88d90c721cc426e43c596b22d3c4808603160a201c5aa83c50aee18e431a852f09ba1b243989048900f2ba458f90dd16a11aa649988bf11820d24a4080db00ca23e41cf94ed25e2203c118830b0bba2d645aa8b5316ba1c542b18b1f160a2cdc0e491bf13a23cca24ecb15160e580c5854389aab2374401d40d9988e1b0c62b406581b6209c499806510d6036448f82bd1e720b6a06cc9331e72036411880db101e209c6f980651a76120c16d82bd05724b34b68424da3062caa032c93311820d7403241e9923e05d448e4065893a24cc460823101b6203c4138df300ca07a47b4824d071251f435486ff80761b544298c588d53209c7c38901101e576c1a48d3b027a30ac6f98f990c7a1fdc6ab83df06c6315c48f8691105e21a45ad87890d521bfc59d4789965619f45a146ff86c61aa458e8b0316822cfc5738eab14ee2a7a354c0191a4a2d4c33e8b2f164e42dc76f8a71088624fc814467d85be3c121c4c93303d23da445f88c101b6209c7c38231101e37cc876424da00231420f4c06501b3036c40782312bb6127449988bf11820d244138f871a7604f46158df31f3218f43fb90b101b2179c0f48cf5163e07a45ac89ef16b62c148318eab14e232146cc89f5139e5ba417082e316a616dc2dc8ccd26a2055c30a8af083d32cd458d8bbd178a0e2461440d981b2156444f8b59049a0bcc1cb839b1e3a06e491540d999c207a4179839707360f2c1258b5901b22ca45878b6b21be2bca06cc67d0d2e036233ecb9f16d238245bd40d98cfa2e0406c8b828cfb2d3c7048b5a8cc32ba4582928b169d07a618a9197168a2ce47048b3a80cb127449988bf1182036c69d813d104e3e1c118880f1be63e6485886ff03d2227c03285e71ed20c545a78271960a2c7c042c2df16764a2c573406583d2227c16e80db101e209c6158f991a7604f449988c10dfe0d8c858849d046207b445f814702863e1c6f988250c06088483186d30d520214032845f092622446f495590f121e0c138866102ed021630183cb06620214417886912262b6c5218b530cfa16da354cb4d05be2cd20f4c0db101e209c7cc8d3b027a24cc46086ff216212741a488bf028e050c7c38c2b046237cc41286a90c0607a4110cf6110963c1c6ee803b02ea247a0f4c60313de0d8c0f690630da60c540f4806508be124c24688911bd255643c1878904e205dc1108661837602c6058800e80cb4294403903f0f2240544518661066a0192403c8692ab252140bb932b066a1e3a0f4c3cb06620214417886903d219f6221948526561e3a0f4c67d169a07a45cc467d8cfa505a042c08511211aa64138f87185608c4407863d0fee1aa237fc2f3072e0f541cd922b066255640dc878c8d53179c5ac824d960a0d8c12686a9163d093644d8715049a2e0a354c1c90e8a29ec4ed9080849b09345978b270d522c82126c24d162a2b8c38a8806849b07241268af115f22bac354c715130d19f644a8ca5229d12764998dda86c753fc5a388db174103664688831122603642a1432d86c60c9206dc0db126623d447b8149118222fc24e802d0532224c37f843f0be6124c87a801f078a1e3c19688a91cb6307a06dc93311ea23dc0a488a3117e12740168cab0532224c445852b0dfe10fc2f9932d092643d400f83c508f6556442786a91a8a036a24ec933029200ac33e86810a06346481a8e69078108c649987a9103e127446088f511ee052414c802d0a0e140c7a982311a312a1654288f4893b207c3d48933112622fc47a88f70dfe264c0a4843f005a127414e8f52a3470b2415d888a8f8b1f5c3e28760943b146c12989c5143a00cc35592d89cab003c01d94db085239528c8c7ab232146362178764a3033c6477151758e3e28bc0cf87749c7b19e471e4a1b91f2286c47b4f41a7d64f9c7a05085964a421434d801f166945b634886a509522c9a648c089192145ae006872d258145a6216802ca1eb23d487a88f68f8b1f148a8c29705b53b963938ee4a24b0b6c4465119a2320ef41df8d13224944664959118a23f022488f51259f0a4ac288fc35706492f565ea88fc8def318c40a92ef1952320c0a486f6a23323dc47c882b1f09020e041800ea22720ac3154dfb9bf63462875c48b2b651b0e36086c2a1cf14dc36a4f098d36026c9e04d9b8e52203487546ef8f4a1bba361c6c30075354e23795311aa5029e29981730075020610187a11f3e545c0b893e12ab21aa43998791016a029c04095310036316c0f582448103080c3d08791297a00ec16b84f901021254784888c9acb0d6cab74c09801a1ccc87349f78eaa16b23ddc9a10f1e439cb3389f6845f11745ee40919766160c0488ba70c7e0d7c5e28b9920c630245de8c2f16ee17fc3dd88c5045e59fa604c63f06be02eca7a844f2526366c52087a9118224cc0218bd0845f2ecc5c480e7174e18fc5e2822f1732) (ReplayFast.packedGroup 6 0x1db600f8b628e4b22947cf405b80b6039a358c35d24491aa610187908cfb11ac80a45eb828a0a7419083c08bcf1cac78e44c38986007c03291d089ff2d744688b6289870194185d03706162f22110d4d71f0e20ac97a41f98f523cb20c5c18b218a229c1af81f91b9a00720fcc5eb0ade15ec1af8c708317062c110856f012a43142bb88a70ab2228c5ab8b5100ca2d8c5b0911d00ca2c7c61f8b5505ee01943428c3f28e628cc66b8a3713ea298c56686130c2a1ba418a95bd11ca12cc07a81790fee0e7c987814b07363adc0d5876c8317062c35d86bf0076451c86288a7098607e473644c383161aec35f91470ade15dc2bd857908fe0194bb3956504cd062e646818a8903229c4518c32831724e40c5447f95d22c7c1a58b04831701942b785e311860d7445f857908fe175405b84810f520d242bb90c51146062c01381ed2bea099a0c5c18b29ca1c342a9868c8903178c240854d0e0912062f184810316211a240c143108d11fe2388527006e2a9a110c221125a50e4197c6cf189d0c5655d91c68617235c5d242f796a2386c574426796a22ba458f872516a908c6862826709fd08862bd857924861b4436791472ecd084ea1c846d1cb9055ea2b800e81b71a5c48140d996c2407c5a882f716ad024639782c31a9a04e46d34065812224cc06c80651a8e17745a8406581b624cc06c8d75012201943da879d04622d442ee856f11860cbc66040db812208845a840d98122036c18580650f6a1e743db82311266036497b8bf525e208845be8b2316fe2d945bd8b0917022de4349929303921c4c2278edf148220bc539847f21ea00ac6308503111e0b6c15c94c50fe24b5a06ccb3701222d441858b5500ca1e745ad823100ca1e7406d88db02ae084c5a98933062a3d8406c84810dfe31443488e1314462d643898b1f05be2882240c44f03d20f7c417884518ae576c72b40d99a423d8c06c4315846201943db879d01b6055c1098b53089e24cc5b191970cf241b4aed81bf16b9084e49994fa838b45045714091812201944998f61098602444998f61042607140ab8f690b06036c18580650f6a1e743db82310d221b0c3018d4709020212109c1c502ae02447b4858301b601943da879d0f6e08c449992f717ea179c0428ebd07ae1a4448f882f214d07160488933038a055c0488f690b06036c18580650f3a1edc1188933062a2b742f3867d101e0d8c109467d861624cc47b8f8321e9084e1098b528bcf0c2c032879d046224cc38895db20da203c42290f10fd9084e7b08b5b089e179c417891d0d2235441098b2b05be2d0a2f3d32f0d22130e7b2925c862b02442c189331b2253b41b289511ed20c2c03287b705d63d8447982db21ea140c44788510dfe3dc40d641c59d7a0d7c17983d7068205cca8c415780ca1ed45a7409180ca1ed45a7830b16aa160c18a80650f3a1edc11889330122055c1ac8d4705d64eec69e8f77035e06a464785c31151055e04883150b0601943da89330986351a048c0650f3a24cc18a8ea50176179c0e280db06162b7483180910cfa18fc0ab8b528cfb2eac5c68713089e30bc0df863d25de2eb22f3c23116b1130ea2e8602890b30ecb02431584622d6403287b7160a036c2c18933062a35d4435431581b60c2c032879d0f6e08c44998485062a2d8a242cb9d17162c345cf8b2708324a2c0e48af119762b745389063264d0c56032879d01b60c2c3da87b7046224cc18a92f725e2418c31e8b59083216345198a391b3230dc2618485185e055c05d8af6890b2e447418b2482af234c20c858d146627d41b88d991992489c93a91ad02ae460218ac0650f3a036c18587b50f6e08c44998b530d4a120456e831504262d6a240d05916b2084e7098a451876370c5208a73089e106438984811ab61214640821311b1036e032879d0616179c11887b713de15644998d750cfa036c1ac82eb277634f473a8f768cfb0c2c2f3893313de35d433e80650f6a1e2411886b10f6e1aa444f889b069607244038c8119a23a7a403c5e716a11e265b4855d16c91ac65ce855d16fd1aa6586855d161119f6576855d15e1179e2f385dd0ab224cc11880650f3a1ed48598d4719820884461832f87d60cbc70088a91f064c8a2f3c30b21a22d4a261cb071616384c58944a989862912240c713089e30bc6a8863d20da0d8a185c0650f3a24cc18580e68477380433c8c4b1c85088649990511c01036e593855d164502165b38b2480cb08c449980db101e019497894ed2902230445f83490d5202142f390c30bfe08844809643062a09c458f8b0516a62cdc16f8d1a84435204499806529da230406d88bf010a17fc86185e70d520d249788827101e08c411d801f1ec20d8c16d82212bb61e245748b57163e2c145a88b3716aa0b7c0e48e628477590c59a8bbd17962d3438a867c810b1aa449988bf1182520403294ed25e202141af8231126608ec692860319c20f1669080d91ec23d8a11dc2310bc63da411d40858d5224cc45f948100ca53b49788231010a178c5ab85eb169e2d645828ae9163e2d4459b82df2059021649988c106be0212138c24d0e2a001c5a3408584e224cc460834900ca23e41cf94ed2902036c40782310d52120445f92f10fee110430183c516b20d245a789ef010a224a1e2c6a9126622fc301806501b64bc440784a901ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1f06400890324fa1f047264e578c9e3f8272ac56317c939164988f6d0d862472721c39f23f938862ae841924fd386e72e80b5067a1cc43c946a98f421aa219bc8a5066d385e10595d51a993826aac8f6e9c0b080ca5e81170f3e3e7ca8b81710076556415e84f9046e1254446452b911614ac4314e018f3a24b496f884b25fe344444483df0a5200ea49ac35b12692f7e4518bdf218924d60578bf1126a545a6fec6af26cd37b64ec8b8e9bbb02342fb90b30fc624e485c4ddba0862d826e8c79f0a962222665cccb19f937366e6816b00113736bc1816b017136fe283843a9b7735bc41d92309b6f24dc7224db1a7c20cfa6d6c8ad1a164d826d5c5e517b9369e41d8cbc9b4b1d048a44d7582ba24326a2c3cb17ed2b8e3978ae29a7b0d64175833f191e05c4a284d2185d6346e93288a90e625c6267ac171012933862f78c8a99a317dc9c54ca5835207922fec5fd1b6132262f787a919110fae05a83ea8ef3240c56d8a431d3216f46d68778991b36347e68d9f18e71cacb8c4c2d8c8631ca497c92f298a1b0c4908c2d123931ce3498ec1252508e6897823925dd28362278563141a29042dd8c9d013e278a638c7b511812f868f4869c9257070c5e98942878b24ac1e24b4d98e22d341b1cbe106c531c65a58519003e2aea5a6cc7116122d32638cc71101e49dc8324c71926e487a630c203022e0d1a62ad51f0651313e86293bf171607fc9084c4ba09a076c0834c478d7e02b47024c378cba01cc7494c3391622adc684865b146a13cc7934c2fa4a25ed2616c3df27c930a634885cd257e24225ffc6a124be1ba25fac6a12685010e66b804324752f8600f96428bd30d6c2f48e8e97a7225c44d889f01892c26495885d961221725e5c6c312412e9639887332c512e862ed9462820302c40809678973f17c42d491a900d92e763488cda971717948904b7b820e22a257bc8dd15ed2da6af0914c84eb0bf413a46e390921b8a52dca6d17fd295e8628fa2915722ac0674861aa3e296a15fc8d52045045615f811490ab0bd46e64757821a3a2a36bd0c52cbd06ee17781ba8d9b0bac88f468990863dd232fc5792019188633c86cc8b8743143ab457b85e6425a1e1c2eb1ed5046e42a8e90822f55ec53641078ae6474a007c107001d0406080800e821b043400740b5816a003a03ec07d001d015e02b800e80c7018c007405d80ba003a02cc059001d015602a800e80bf017c007403d807a003a005c00b023502e600581168013002408b4095801202e203fc09500fe1b443678d49078501fe04a807f10c20f0e34483c2823b2c6464b8b7480ff01fc64a82eb012a00dc01c811d08c258bcaad8e551efa0784106411d812a047405a83c3a9463b5a0c5c8e716a9047603f8037192a0bac04a83410ba2175caa483d70a4e4c4c7e694491b5e0bac0f08323003e182c88c8f911bda24c4385407f85d602547b580af277e0f7c1ee95751eba552436b820d00fe003a04ac8a3114e15bc2bd90c50af2170c1a183410e9e197c1eb94391eba02547f38c55012e18846288f90812f11842f485d4812b431445385c3068606c41a09439012a04741ef857b07ae07ec104856f0ab2062c04b9019031a0f0c07480ed0bd200721e1cb5d16be11fc5ad88b10e36081c55a411d9e6e43ca04ac8a70b860d041ef857b003e0f5c1a190c50e9e3d74a1c85790cbe15bc451802907860c8c310893308c217542f48095023a3144342462198ea10e43b28877065d0f0e45385c3068643143a78f5d068250e41eb857b0af2197c0a2832718a20f0a0c5cea10315170e862857b114e007c05b85c307ae4f0c0d894a90365170e2e190c50ade02bc64a80b7015e451c3109545124918862b783dd15d22c7c1a7801f0c42099a2e1c5c3218a15bc0578c9516be295c0c54b6783aa08fc12087b300352cfe045867b1b6d2c4e00b8be0961b44e45aa4b09a7ce0f7c78541bb83b606ea42ec921123e21743614ac59576238252acac514a92bdebc2946916a12bc66dd8bb29447288c571d1c1258d29de3448423001d146628c901f169529be833910f1fe528e60ea9738944715c426c842f1cf928262ad8dab116127be6108d88930f156c69449518852491a49fc03b10ae3682499c5e11b7d021e0a38f870cde021c1488ef48b0b226c44b88e10b0a1d0a493c8a5068606d498940bf956a02fc6648f18825704ac09986e891b7113c2b181bf8e3606fa449c08d19fd21ae2fb88c4908f38840dd449b8ade02bc1af82f317ba211c24d8da4907f44bc1dc8c2d20f100c60178031107d211e1a080f101de1874045818c905705d463948078ae252cc2d285a92b3a10c45e947a5811a42e2392c5f31fd91bbe1ae8e168d632eac8b98bb28bf3177466a44c59206393434884432a090a6e14d86b10be6006c2ee87a510550d9eaac8790853717dc1b3922480b7039c02d836714de016c1b380e70f4a007c14d85f90dde13146ac83e10e491bbe3d28039040251643c887310dde11ba2fcc05b01ce007c14d884f2ab213161b387a5003e080c24080ab1aca2fc47c0892680b7039c02d85f90aee1e941ae8a0924ca006c26288071bf917e602d80e70f4a17e400d882b86ba080c2628dfd1812201e14b81ea8bf3019402d80e7003e0a6c40385f91915201e5ac8b61136e2b1c5ae871516a21e265a9855b040d) (ReplayFast.packedGroup 6 0x342446783a511ca18f406c8931003e278446e82df03162d542b1861116a60df435e85d919f60f2c6dc8709124615340b28cee90571ca460c46ff93c2446c3e486fe8ef318444bb81972761036600f8d09119e0e9446e80d917361e9447246ff81ee0e0206ccd09074a0dac65f8b56809720ac06c8d0926da410c4f0804b0fee233c1d288e50c7a1bfa0cdc2892aa6066a37fc92f125a53e46d18845123e0f2c0ba8d3904961fc48da852f25fa1bfa025c779009634241d288c1174e48fc5c448c18ef2342446e892f216d20ae0258b6281b303643bcc04b0ed911f66b4882a81b303640258d09074a237423e8ba71baa48fc2f78b8888fb24bc3d4892d28fe2304858834916ae34fc64381bd1b360b7c06c8d09119e0e9446e82fd06d62c143d28b5d04ce2ba447487ff0bba389c23e8b531c4a46ba06cc7a901b109b612581b11df60dea06cc04b1e5a2d8a025c0d9009609b46448b5884db012c06c89390bde34fc78f8b05155a0d2c85e404b96ae03644f08d09119e0e9446e82df1fc64db447287f709ea18f4025873b04da06f41448f531b3625ac4d68007041e073c3d2819723365672136c04b1a12233c1d288e50c7a0dac65f80d91a7e0b7c799831300ce09b45aa87a90692341c52e82fd0ae247fc2d4842f0bee11fc5a98b4f14da1ec434d8b5b0dc7113c3bc426d809603641d28d0906d632fc5aa8b5d29e210bc2b88e0c80972d6468483a506d632fc5aa8d0926da410c46783a511ca18f43fb80d91a7e0b7c1b58571093e3ea418980670b5a3d1c2d4804b0be610ec8e786e32dfa00a4015904d261204d429b936904da46d27d4cd0926da1fdc46783a511ca18f424f80d90ae225b43df84f51fc60dac65f89e105be070c4b5894d138a266cbb191bb007a03fc01783cf04aa34e2762c02f01fd383639491a681b33b144808d0911ba0bf41b580d916a2039c69f83a505be24e48578fa9069238345744ec59a1223740c58ec4a17f0e9416f830f190e0bf455691332cad42de61f8ec49ed71cbc7b54fab92723eaa34ec067062606f434e87670e5250a20cdc73f033542ce3278a90a14f0bac9df925721b54296213938b0b55425e80e9718814732ac19183290692019c05188b0a0f3307cb278a3d0c7141d63ca801486070c0c83a50658f42005282cc0a92cf1414666b8d0926c2225ca37504d826a1b543185049989627dc9ce5037811e344a81ac719205b0b944e74dd5a8e637544728bd09f63307c0a481451f621364b3c4445af5e11141a0502380da16aa80fc00d0e6e14c23e0c7ff0f81405614e814500593ee660f96510c723ee4621425d90921fbc12e95ae97cf200c5f3966a8a3351cc3198518a01b4aec01c907aa0031ca4798881523d21d7c83d8433085200e495d853098bb0bcc62e84b122f6152c6be857b2ac53fb622184ac9fc33d7c3f741d983b200b27d1c5730b521694045881b1849283604683a293af113c4eb8d3f18760ad45064f9f9e3a0bcc80e810704d614c48798f9e8a631fbc3f9853109b53e7e75a8bedaaca0e5204fc09f013a2fb27bbcf7727253df6609954c884b10948ed4f778be655ac21a81070352379a435c35f10d53dd6b8c83249d0715bc2ee8f471d0616aa672c8a3218a1e2c3c6846d19c93dc66cc92749edf1cc439997189bff110c7eb47e3816a174a226ca7319ae11343a347a59bfe2d521b2c3650bee1f8c3d24be797ce3c9a787c2f326a615c478e91bb2d3a59442bd8639208200eca108f0e9ed7210c3f74c439886122431a86390a5e00ea621c11118853da61d591ef134d3d9645385a4901345ec6be43a39012078c1d185ab064a10bca8f4809864e20241954f1b8d261a6c78d4ef980f6000477c4f63889e2d3a7afc50528462232715c2eb27a5348e3c9834710be3d8a68fc1491f3238ac3b28d231a3d38ae4048327069238ac5af8b610e522d74465839f0c7a2a42715c8091c55348e0a48f991fd2348c3d48b5e9a47078c404832706920ecc59b8f21073e18f45488b6090132294404951e97ab2f544fbcf87077a27da5eacc4b17aa344c04783bf0b5a1d742178c5497ab3d7c5ea8d2318e71cb46394f5f989616b45eac437014127de3418f871a26078c4fb8329114a4634a8f49f79f0e078c3418d130b463d7a110c22105da27dc7c3866f11da078c5ea83291ebf1d948af8c7293ef0bb46258d6b1a2620a4047969f13ee22a279bc693217e49aa785c64327953c16015882927b1284e3618a129deb015c4544edfaa3e22a2760c64f12cd39460318e509d6f0b2cb4b4ea5923a3d7c3614e7f8e5e0bcc78e92a3020e4c3c1358e7f2aca00ecad58f9c9d431cc405a4dedabb62ed49768b6d177a37b45d44e9f90a2284a67cca731a121d0c470840b19f1377641889d8893717dc1af90b32706231498c892d1272576c3db801d1bba2d3c74f8b5b16ba2d5c5b18831000e276459b849b16a53a7e2fb932116522cb4a128b3513b2126c5924e918ac61a9c04f85b89d1f1924021491986c21e92077c017123215542fd8fff09620fdc9418cdf01dd3a2e35f93ac9d07141c99142b58eea0ad43b84e7d86ae36d24d1c0290aa6141c4d14e758bba0d7c1ac8cc09cdb05bc9f64e6380da03ba095c6930c862adc55a8abf1a12366453388e5051628b42b185b902561ba4517861502a201244b183752b0d)) (q (ReplayFast.packedGroup 6 0x25dc32289669df302a42e84ec58ae2310a65cca6519713b06190831d04913ae67e38b8085131064640874305125d22593cb25164e4dac5904e8d96ae3c6c5a94e338f5226fc7f44af795ee2382713cbb9266a2f1a67ac34319ea0cfa4d1c9a30b4938462f18d469bd351e479d49a3934610ea6eacc8f26f62b7467a43df991e4dec1ef809493ff0edc4ff8a1a9b732d6499a8b5c9aef1cc439980b29a73546c0164abb9576239265ccf191e2a425205fc8c9017d326e8218fbc97df5564a9a4bdf88ca1e9c5ef8bee990f01d487c4c83923e2474b158f5c98eb3d847ae4c558d9e4e5242ac35b10a930f64108ff69833176c4f24c09885e29b25e7c8ff07d52e9e0f08c830ecd2e6e8db81df1f0d13a646686431f7a23943098615051613a409292dc94471cb4395902294271e7c6f482bd1a2127765bc863f1719024681d83e1059602424d6cc1f2ea259e24d5c2eb040655341aa954b27c22e941924999a10a2ca24cbc26b04c6043408184cf0059265601b8bec8ec71d8c1fb8c7493073424516861309663ef43fb811a92fb196c84649538f6e341a4a5c5db086a15d45654949914643140d487609183228c61e481593ee16b421b842f195631523e4c9311c8a3db44288a128eff15d48d8477998e616b239fc00f00591bfe0178cea8dc311849a285cf03a6431234ec3550f663232290c5870a4118ae101954d2a961e8460993bf246a30243988cde8c2323444864587a766074c0834521811a4ecc0ee952e896b29b42138f64891f15bc2fb91231d7205a48f3405386b2014c6b64455884e16921d2c8ad0c7e1574708437d8f32421c7bb886712a50dee4068f6a86a73cc41a99113102a1d7c8f4900109f659c47c380a086a73a3464d431385263e1213dc7290c55073e8f281f11ab6148422a419b8e5e45120c5c263073503fe01694791a69033e1ff886707ee1dfa03dc9bf10465de2027ccb91d01011620585ae805f1bfc5b18d09119e013c107804526c200ba027c07b1a12233c1d288e51a7e0bf4a329067000e033c0c5404580f6342446783a50096239431e936d0fee01144f08d3f05be0dac107802f0cb2049c7ec864f06fa4ec41a4834f16aa0f2c0cb8ae916a22d5c83285f1096a2d4c1a9837b16b100be684936d119e0e9447284f5008a0a244f082df129a066c4cd8a2f009e0f3c189802f00021b82027cd09119e0e94472804513c234e46bf81970c2200be0228d0926da0a2446783a511ca13d44b589c512ce26ac4a6899b13c20b7c0e78e392ec6013c07f802f02b209ea1bdc69d24350d4e14489e11a12233c71c873f2ec628bc4e285670aca252a0c5cfd9119e0b7c0228d09074a23949b684f5033628bc14486df1a7e0c3c2c3831313a5033e0228d0926da0a2446783a511ca13d44f08d3f05be4014455834d1afe0c3c7ec92dd019e161c0c54313808a34249b68289119e0e9447284f50ef23b0214ad7830bad09fe006829484db03a407685fb0039062e30889d2808b34fc16f83a506263ccc4f08d09119e4db447284f50262123c39d80450316253496e899b130601ec1a78a2f0f920dec1c08159008226b407f40cf9a124db402589e1119e0b7c51780cf0f9234e20c5cd3f05be0e941898d09119e2394098936d1e661bfc02589e104fe42d41c08159008209b43248e3301fe26644ee818b06a62f3a0c5cd3f05be0e941898d09119e239409889e126da09fc1c08041216a0564136864901fe265c7198801008a1fdc79986ff05fa419c5748583119e23744608b6303162d74b3d8faf20e62d4c6ce8b5a9183194c2c183cb0c7a233c46e8bb3187e2eb424f8faf20e629b4b6094a71b3a5d32136cd3f05be0e9418988cf13c234249b6827f070203d4022848f0fee019c799834905fa01ec1a78a2f20ce1c445a887ad04da1d843af81d5085e29b4b3c8cdf15d10d4e067835280f7012c5af4045891e34fc16f83a50626342446788e502624db4799804b13c20dac2ac8587008a230413b880104fe42d41c081590c2203fc4cc898100f60d3c5e38b8517461ca451148c1808a161c09884f5129a260c460471d816a59e2247cd3f05be0e941898d09119e23940988f330096123c2c380450e3a230603d834f16bd1c7668488cf074a23949b684f50dfe278416f897d130626544a6896d04fe42d45de8381079e184407f448f9a7e0b7c1d283131a12233c472813126da13d4799804b145e123c1a78069177244dc6bb448f919e0b7c5178d0926da410c3df8d3f074a0c4c472813109ea3ccc37f804b13c20bf44608bb9177a4b7413f90b520ce3ebc1c08bb500821c7c38e89491296266c4c189c5091e26b691f807a9183342446783a511ca04c49b684f513c20b7c4b68943129a25ac4cd8983138a3be4bb18649118109b645188a7020e075413695cc918334244679361074a23949b689e105be161c0378a2f01fe0564460448f879a0f3c0d0848e918334e46bf8ec503411de668488cf074a2394327936d09ea278416f8779118109ee13d8d389183066c517485d9262217237fc8c11a12233c1d288e526da13d43fb80d91262007c4f082df16aa28bc38889ad0dfe2d743f7824b1736412c1bd4b9b85be0e9446780d9126234249b688c111ca13d400f8b55145e1bfc5ae93e70d851bfe467872310021bfa4d6c84510962d749208b5a9183) (ReplayFast.packedGroup 6 0x4c0c02143f385ee010c1f98cf100860bdc64f83f28427084c23690c51c36175a1f9c2f700862d5c32983f3003e2d5446688e10fee38021f9cb570ca6160c7468ad114ce1b9c29d82f7008624b43ce8f2d28fe284c30142f7808624b417b83590692010c2ff8583003e2374643826685ef0bdc2ff858307e631c430145ff87e617fc3e58b4e8f6334243d847cb8f96010ca488b588f970bdc7468043003e2d54466855d16ae194c7ac8a33146e27d45668615190e2cdc3d883751c062d6a3d8c01f247a2d52174c0f705d10fce0218c87008624b46a3801f0b062374a3f8db308fe099a17bc043125a3d2c021405b85e6243448483cb105e50ec82b880d29e21ca46c487ef17c6018c134805f27d9010e5b1858300862d54073863309062cdc8cb87b100b5010e5ab8b6311ba160c28c86530c1a157434b804306d60bdc66489f5121a242478c8fdd0c26185428e80fb06f22fac4e787cb07e6503c38f894085ef2d5c46e85830a32194c5198ac711ca0c541cf82eb05ed010e5ab8b630d2e157446e85830a32194c59b91af05e628cc56388e5073e010c58f82f786b2303a021cb570ca62d8c5638f2711ba160c28c88e50516298451986970aba2a7c17b8fe306be4c645a7935f00861ba456c925f213946be66489f5121a46bc48451b18d2e33244fa890d1e324ed430a81591b2946be78c86130c2a056428e8d9497eb2fd44b751ab80ea3a3a155c79d05552c1e1d490cc827f04fc0c841c5838a2c1a8cdc06516c1350e6a191369a6307ec6985181970e30fc7ac405b81ce3ebc02d503185e63c3c087857126a640c4a5994c923763fac1319180a09f34f44304f09998240741f541eb86ba16c46678247048a07ac647937b07963c227dbd20b12c535066a08fb690b71d4c4544481801e59e2067c727209e35645ed8481019e29b2233cfcd2625008e497802308cd1be60d4820c864f228c175801f1c620c9c0a28f910df20f1c983885b05264f143f942ab925e212c97f914f055546664968d10a30700d41ed86fa8af31cac2bc931a87f31cac1fc875e85df0bbc9a74cdd904233728b9c8a522e5128e25185ae97fb04ec6e6406f80de2ff2658c0e70ae232c28c0c7f12ca2135c8bfc57b007545ce39596512d3524764b78f1a88cf248448e83db10a2119a423c8a711463bb4227882f1ab61fbc0f78846a1bb2dac92a8baa8b37437403388a30b361d9447e81bd073e394a8b6c6811f0e19bc613944304bd407e21a8ef31447228c51142618d023e1c3378261203d33a61a681c919d13abe45185a89d3f1ee42a884b099230d6c66f83429233005c1b08c91123126264c489729cc73abc457446388c6152c257416382c605ac0784547802e0d6c2a3802d27b6109c12381fb19be398a123c245052e091a2a3c4310a8e12c2736d05b153a1b540b480f081df1ee40774a138f3e212c5099554990f24b41b580231d3d0d2e1a58c8699eb0d6449c870119ea17f49dd45c38be60bcc80e856f0336296c8dd84610b8602d436c803507aa39b28afc56f0bba4bf4565868aa23b1cb4393911ca2b7293c9bf4e9f966e4e9c74f891c80470f5ca62802302e639b28a7c039006a1b528a6c06b255d4526b0c95dea28b061c05280eaa1d31c9c87487609a1b45fc7698cad0f3e21346864dd79bae38f28a1d0932aa945060128a0099eb17bc6814ccf85ea33d23a8c7511379316653680b52625035eb8c80d728a112b621a84ad0962149c99f8ccf28c50aae4968c59055614a4aaa513985da09ac5bd50c3a186130273ad139085e39d289cc56f1cea46841f5513394da0d1a6afc6811f0e23c46af4b9b8f661a0c5cd512f8f66464c4a58b9b9a262e6a892c1070b59142e28581068f9b15bc3e6511f8ade3b5a88ec72b19be249a88dc03910a24492060c02b01812f864068be0a22728b430a50f583a65af2878c2eb1cf9437eb8c85a8941b023486f8a0ca1db0234743835721bf49ec08344678daa119c01d50dd8b5e16ac7c3915f020d43660468361296228123eec7310fb9434634088250862456a2c3c8a70b0d430e50b8beaa16f041c2b788c1841223026fbcd19087e37dc2ab4ff7886e3fda19aca6d066a59e285ac02702120a5c63b43a38ade02341ab85df074542c62218604991b1eb41aa8c8c9eb717647ad45538aa6143284ac08f18e64364016508d8bd61d92843cdbd2ab24216a0c803aa0f31eac8db506594da0d0a826c5f50b5d412e39b87f2a00b594483c50018e561cb49414fd985e63f6401d4c3d83c20d5461e930c9fef20843b34ff1a6161222560c13313a504d62b895ef11be5412087cff1021e15c456084d90e6a04d4a5982632daa0a848a14ff1821e00340888fe9806a0bcc7ecc3d50df53f1e7078fb1a08623827d4c111006a27ec1cb86fb1f620f22087c111021e492c610822b87aa27ea087c10f184215c40ba81730c5a08ac09a410f8ae2308401b810f02ea18b409a84dd005204441ce875703623fc42b881112b3a16b40b981751f520c741a24fa98ae20444ace85a50b5a05cc0ba93bd01ca0d1271ccbcd1c722ee2115c111072e27ec268822b1f6200b27bbc8ff13de1d5a7b2c571085e27bcace4f478e561cb4b6b4d3184d634c2601c291180629b414e8bed2dae135cb6e4f1b90021ffc4b14ba3975e2e54bc08693003e2e8a77dc61b0c2e))) (q (q (ReplayFast.packedGroup 6 0x272440f884306fa376418589d10b5e51e47cc919717da2d245378b4a93a317d41b445978aea10d48e187991bce269465293930e4e358c2cb8435137e21a40458bfa93931e643938db1086a470c3cc8de70406082465289bb820e3a1a4dcc33d27c1269621a810703b6379a4d1c843111925660b98ffc925f041c2d285a908625cba48ec10721bd23ce55f8a67043e445c6ca48c398423ee243ccd33043e32e2423d5a3123906de9e789250fde0e3c2b787ef0fda494c0db931f085e01742eb47e38e26356c15a89468c67193431942f1919229945668adb05e11f2e1758c388eff17d480f4701886e4122377cc5f18a10f661ed83d9007621444078c510a5e1fc41c288f68d8f21448738a9d02de0bcc82e9355068d1986783884b1a221aa429994388c8f53b400f8c63076e0bb460d8a1b11e627fcb5f836113e118ce4668a4d159a3aea2fec5e10bf918be393837b10863d7a2fec4650f3e396c32f90c50fc517a639688a5149e07947a380c08bc71eac21a85ed0aaa13a425881df003113a63d584350bda1554a3c877f17f513162a382cf0075123e25b86470c250fce2f4827990aa431210fcabf14ce2ad46648bfe84371064b5540e781ce4e8c24d41bfa76a20dc5df40f9901216a407c85aa82f7077c8db40f98a0e1a2c09e8c448097195c768402396b6010c5a8806905fa23745a781bf0bee177400d8e8d16a6113c0118b63119205ec5aa821b166e465c02587b714822b642de890d1c96475c04d835d079620bc27c8423068229b426c80f88437008c0348b5702f62d545b18b4f16b6010c5a881bf0bba2d4c746821b1c26226c8188ddd16b9086e5ad8a4315b6240c8188b5c82f7008c5b188c900d2010c5a881bf0bba2d4c74685f715d22d3c5ad8b570ac64a4c61688791b3a2904521817b00962b6c78c8d948047010c5a881bf0bba2d4c0348b4f16b62d5c00f892d16aa4a4c52080d900462cda0dfcb4f16b601a45ab86ef160a06fc00f892d03f22d544618b59119a0d240e4821b1b7229c453d8d9913b64a4c5568b5307e62cda10dc92d03f22d646d186911e822d6c389801f16aa2d4c2b1844f1aa20b7c6438b36837f1bbc00e8b05169e2d6c0348b5711ba2d8c46481bf16aa1e9434b821b0f7e087c5a98563252630b443c8a41148a290c0a98d09145a30ec5328f0b11ca13a4b7492e4843f1bbc03488dd16c6001c59b8b4f003a06fc5aa8b570f4a086c0218b5105fa15bc51d82f3091e3c2210dc06916ae1a5c5ad88c9160a010c5a88b5d2066036c38d883103e62b6456f8cd313b230346848a6716a60eb47de848f1e362fd457441bf8dde01a45ad8b63000e2cdc5a78b05003a010c5a88b5705fa15c478e871120622d7441889d916a6031c2478a7319823e9c1fe8bcf16b1031e53f8ad9098901a64978b6316b6125c2f788c90dbe322449c8f390c5e2d6446190bd160a2d3c0e48349002201a406381bf16ba36e44188a71199232144898eed1c9a1a447778b52837f17bc49c88c3069207243898add0c5e32244978b6311920bf44d285e316aa2cdc02582df155a26e453f89d10436369cb7489df139e07c48098d7e818f004438985590ade15c40838b5316aa1a9422789d7037e3f5c84d8aad16ba29145388b3704d630ec423406992723ce43178b4f160a17bc85e801111860d246448b590e2624bc5b186df079601a42ac856f0ae2041c5a98b550d4a113c4eb8ee1037e2ab44178b5d20ae2cda034c5ef1272230c1a48f39160a32245ac81c90c5e24bc5b182fd018e01a441889bb16ba178c88740c792723ce43178b4f160a17bc85e801111860d246448b5903921c4c4978b6305fa410c40285e3166e012c1e683cf137229fc10f8da7139101a649c8f390c5e2d3c58285ef217a0044461834919122d640e48713125e2d8c46482fd1d5629c453c8a7b190a2a1c4c8895913b63bb46d391e50ee25ba410f8aad00e22d4c22184491b2a2cdc9d4815d02a6178c5aa80c716ba01a46358543127a12dc13c89628bc70bcc80e85e312722b742f78f1d134619dc33d947926463fac13185ab22f60e741cd83d50532532478045e38cca33642bf85711e1e5eaa28cc5ef0cca33642b88f65235223fcb28449780862d42133cb2f00ea2be209cca6902710256399873125061b1a021c267008624e4775809488ff228c2e985d10d764d02220c269287d025604a804304ce24e42fe8e690e02160c22085e319ea0bac1ac86f9191e3754705444184ce340c021409584ce010c49c8e11006a00e40218267127217f4734858305d60d6490e80951c150a163f79423111d03c60c380ab01e1099e1338b59163e0a1402189391e7211fc5aa855d0f961982142c04312723ce423f82670f96160c073863319161e748578b370bc60d2414290430882125c5668a7513aa14645958b211467106481445198b0642fc5ac447fa40a010a142c72f1086085c23d868f2146502c63642678f52010c679804314923eac142847f163e2d54324855d11ba160c021892f0a322d8c1338ae916a61a9470e91af1465099e2c188dd06d6099a142c7cb0b06010c07386330f2e1c9c59b8a61221e292460787bb2202102c5828b1f05be2ba41428b52981f010c2c180e70f2e33ca530cf1f00851f2e31780428bff27d41b843f3925a0bde7b6832f1e89010e1f9835f05ee) (ReplayFast.packedGroup 6 0x1c92196cb551d1a410c5b188d31ac62b1c66489091ae61ac2060c05b0f2e01a446e8d2705e6407419687511f3e1cdc0608eb5072610c48e7850107d61b4c23984a1072a0e5c1349783285512861ea83d309410e4e0608d27065a23743a88f9f0e6e228c179901d0f2e01a43c083932046169407c8cc10a0613f41ea83d30da611cc250439391ba01a4196878101823ad469387511f3e1cdc45182f3203a016c3cb85dd0bee1b4c239801b072616b48bd88090af60e6c1ea803b0fd61f9c2a443939a4e17dc2ee802b05e6407428184fd0b3e170cb3c839306ba22f445d8d1887270bcc98983411e721edc9b7839310ea1fc22e1d29b016215ec250d4c92d9d0306693832d11ba1d447cf873711460bcc80e806916c61e5c5aa88d30b863a34250878115ae03042fb801b117e16b4345813d029259e41cb809b07963d3c4868b27171922fe69382f3203a5cb4b14802d2626098c16c87b70b2e0922060cd2715ae0bcc80e835d117a22ec21f8df705320304131839b00aa16b23c0cd270e4a17cc3da835f2a0e317445f44a19a4e0cb446e87511f3e228c179901d00b601a421d96ad0e4a540c2f9886b2a0e03e41ea83d3299200ec2a584af111a517c25082da8b87349c179901d0f2e01a446e85c307d6457a3a8c05b1a4e0bcc80e88dd00d22d8c5aa88d30fee20447f58d63158e33243a885c32596457a3a8cd2705e640745b18e8d270e24345bd800f07961f841ce432d80b6349c1ac8725065a1d44408930b0f010cb669382f3203a1e5c03488a30e6e3f141088e83065a1b4c239930b194602c445c94c9099615262a4853899470bcc4de8a5d870e59e23a8cd2705e622a489c90f32aca29244de405b91ba349c179805b101a1ca47cf8b7b03b6366a02dc8dd00d21e5c693875100b62d5a3a8c7a9086a29742f99507095a44f42a8915e80b72d8c5aa86970f521e5c6938751191a0d74683805a8ea3349c3d487970ea217746b6893980462c7a3a8cb6316aa1a5c69387a910d61e5c46982f312720d646cf81072626026c06b929b064a0ed498589bf086e16b42818b271212243441783cb111a1d4415c86fa964f2b6c521926b16a524e63cb8b6316aa1a5c02dc02316aa234c596805b19462c9a3cbc797127135e693a8b528f2f349c17a8797216e35463938f1c92732d545b180691272120c46e8d63158e0dac6a88e8d16ae35ce469864316a6158c8d74d639f7a2d5a6a8cd270f3a21ac179856f0bba03e43ce8d271a0e0f541e9833108da00ea670ccf9018d24e669387f71cfe410a034c9391a4e17bc6a38b1f19c201a2643c3d72332321a0a9c1531b292a26544926e9a4f019468ac49716c13346006857316f60ff42d28cd10b59340e639875c99eb22c40e181c9160a33d455a96f1156a33242b4856b12822d8c67dc69719fa24245ad883b20e62cda67acab519922adc7d782030f422d8c34b8cfd1e3224241e58b5d105e1c5441b878d145e229439987310ac625dc1a38973016a3f7459e42a38772098c15144559f0e1152530ca61152d20564368ca885470b64151475d8b5a205421b875d014133ce82b82ed1f42203455687ed09ce34b2676c5db152d334e34895249973203439487ef1de61fb4a139598994b1cdc9cd4997999a0b8c4cb41f583ea06740028e28993f3fd43d68f048eab0bcc78e8c390e661cc43ab80b52a920d1a19ac0af066a43147ce95671cb90cd605782f32242175c235956721b60d1c7ce80e5066a043497d423d98e61d5411e4779914627dc21b877888cf1cb4393900119be0d5c2334097878650e405786cf012d15e62bc97828e83226c3a08cec99170bb41ab83d70d9a355c6e6834099135c6439a8ed690830ad44208d5c990b0234b2a4c71a2761072636c8fd073e566a631c72b2319311641f88ed1889314647e8c459af2098c7c343d9908a24a41ec891e928b0b8c4a240318d4200c44844c2d956e2ad46848cc912ca2422607c2b31b290a5639b87350fd614bc296829521f900fe01f89408fff195c3ff8f1697ff20041d38ff297fb18f42d28c3e88db11b41b34bfba18a09ac8794bf5933e54941348f5c979f1a0c8b64b49a4ba1d82004c13b00112b7e1a18559299e442404d8a3f0b712b760b79182957724a4688427984f22e2a553c5550bc22a9a556d30b086e1d940ed8321224928364b7927313c524be2f88357141911560838455125d05ee3d9817a950f15544988a1294f701b4b8c836894f3041c22a891c94d309a43948fa094cb0d5c6938093248929867d1806c94930bcc5f68a1997fa0e724cbc567145d14c685d85308e7f501c38d8dbb24fa492448147219bfa482c5f5890912160abc094451baf060d1a273c26904c6265c01d84cb24ce1cfa094c7d302521c84273851b143212fa522c02f2c95286e0838d15123927fe3298ee71575277e3898dbb185d24662fa891921b113162fa87b90989276ea4e8d1893b304bc1d749d797fa0e524e8c5d90d7a33ec9fc85ce9393476462b46c787ae1b1a38fc71f128926964588ab5119234a461989b286170be46b942f58e4e0bd418581171151165e8bd90150735073634890632966073217ac7990e4e10d42cb82eb05ea440a2cbc727061622a22bad55909310df6282826e8617165c2ba843523861e646f389a5194a4e4c7ca8a4f0ae2229c3938d630fee)) (q (ReplayFast.packedGroup 6 0x1942fc8d1480a7014419382110986120c034805316c6031c8eb8adb1d3233543db8603191a07ac5a940c780d23a32029cdaf00a308440328b6100a2537c8218483064e0ab400f8b550c86130c03480c7092e0d6406b833d035238c41cf88e9158e27d43d88a6300b6370404783c704ee064c7468b3716a62d64373856316ba5c4427586130c2a0f9c07b405189060844193806516c2031c5b1806906b20bac02d84c31d1a475c56c8adb1d322d741af8b5b10620c6402891492c4607bc6f68c8f26f634f41468053253640ec7158a9d291e3e4426e863686bf1ea4b119604864f0e4c69342119a4e0e4c03283df03f2120c02d835f1b5e0d64a6f821101ae0cf40d4832686bf0f7c1b28e6906bd0f7e1b285dd1a8d0d96241835906ca254c063436596a6016c59b8b61119e24b45b1848300d23a340fc835f191a0d9456d8e990f6e07ae00d82ad16b62d3c5ac844f14d607aa1b2c483121a2d6c5a98b4f16b20f2c22789bd26f6026c0f784a90b790d7e5b080691d1a120c5b182fd055a2d6c6588b550c862d4c5a7929314860bc218cc2ad16aa120c5ad8adb14862d4c9498b4e844f0c6484b41f983f201a41138d2683f301945b081f9092d0d7677d86410c2d0256452809481af0bac55280d726250cf664783df209d0ab60348b5683f321ac2fb806900b60d940468893003a38aca4784a2818f01945b08497018e1ea402d8b370bba07e4683806906b2465a063c06516c2010c5a88b5b00ca00740348023138e0bf45b082ad1a0a24b45b1833d14c62b640638b5d19622d545ac8b5716c6034c02d8b37119e190c34b8b05169e2ba44868def02fa0bc48668a751f9d0cf62b78b610422016c59b88cf2086576c67c8b58855b0d64011cb1f00ca008c5b0406980d2466a152c1ab0b4d0a360478c731c6504d65a8863f16ad043e6108ea725a1039e3f68be3099e2b2c016405b85e6349c02d857101ce4074571903081cf016c69382f300ca0a341ac835f021e202407389fb29660ab2073c05b00ca2d841798d270ae222a4152833d051a0d7c1ac810f10123a0c2bf8e8d003e039c5b1810b25360d1c0da96510e620ff4668820d0b5618f45ab82bb059222ec45e9384821f0a341ac805b00ca2d8419e82a506be039c26182f31a4e15c4454801f16c6043c1e583d3007604d4085917b0afe3a0c746849b0b5233448ff88bb117a10ec3a9802b0a02346209ac06516c2130c00f8b63026a410431e86651d1a0d7219ec2a5051a016c1798d270ae222a428c87271cea0cf4395872d2ca21bec8a79172867b016c00f806516c2349c28c82f30ae222a439380e7054a0a341ac8e750e561cb4b2884c316c6043c1e583d3066657c401d9679158e41042d1972d0c7a26fc4728f53073e17a2152c28d2a0e0d7c1ac805b00ca0bcc6938571115217cc4038027214a0a94396872713ca1ebcb288809095a0f4c09a42a5854a1ed42b642a580b601945b0801f051a349c1ac835f0be6201c013833d277a15fc26182f30ae222a4757863d1f622b3c54685ab081606e40da95c30326410c13b871116c6043c1b5839d0c5a0d1c1ca929b0b9e0e7c14c939907d6110cb41803b105e0a9460686a10d3e2fac4e182530fa62efc6cb8bb68adb016c0328b61003e0a34693835906be17cc4038027067a4ef42bf84c305e615c44548eaf0c7a3ec45638cc92a0e2d8c1e595650666416c2e88e8d12190cf6146835906be349c2f9805b0ae2201c01390a52a0e0bcc454810f0e7259443d189fb07a60ccc01d96792082168c9ed428d9a4e1c9407382f300b6349c2b888a9051a17746838d0521f64bf42d58acb29660cf4201877b268214cc62c856d12fe4ef219ecd2700b6043cb71950507a65c92146cd2700b60bcc2b888a9067a039c146872d0e4e1cac49393a52c52170c2ce90048b87016c1798d270ae222a4396872b2ca2039c03285ad0cda19c4a599371137e3d4c9a385e8867b17bc66c90fb11890a3602d806516c23a3426182f31a4e15c4454801f16c6043c14687330e62594419e83cb07a600ec820849b8c7a0d768c28fb0867b0bccbd786fa851b039c02d806516c20bcc69385711152043c493833d07960a340da87390936514219ec05b00ca2d8400f8ded1d1a410c26182f31a4e15c4454871116c657c41e88a71158e0e7c3a287431f6206f4205863d1c6216b4abe917b1d89039e02d806516c2007c5b18d27021e0bcca81835d1172039c1e587b710d62314683801b0bde3a3419e95172be22b1c2e1863d29662d4c16c8b5d04923cac0ef86e316d9170e07383cb1a4e540c1ae805b0f6e341c46285ef003e2d8c179810f117221ac00d833d2a2e57c4538857111524acc0da806516c23a3428787110c1a160c820810b2ca20e1c3958cd120864ebc0de85c30e8a2e3c371cbb50dc62eda2e1c87116da2dc463e899d0e910cf619e929b048e57a2073c86f06ba016c0328b6105e6349c2b888a9021e2ac421183410df6594420196e301ce4a6a2a4c1490791016e643805a894306c450c81b280b7016c8cd432d975a2eac5c6871b2ed10c2e39b830a818315bc179901d147602d202dc05b00d22d8c3cb8b5511a6349c1b580c1065a0fac34b8b5516c6234c821953715b224249768b5d16aa190c5b18f2b158e33244818b5a87d7576c8218ba9175a33845d5439386b2) (q (ReplayFast.packedGroup 6 0x3a3414d801f16aa22b455b8ab5145a36640b586130ac62d4a0b5c01f16aa35ec2b18e150c862eac7098b6a824b2114092892507ae211409289251eae203439487ed01f24aec3b08765219e1eac0db9670824b20344228729190624a402a87ed01f2007c5aa87bf0d221b447ae86cf04d20454118907b024a1eac51841258966509c44687ad115a2adc55f8d09145a299c09282fd155d04960928ed71665049614d873b02d65ac4562861716ae0a2c09286e7169e14fc96e416b8c8630fc88f8b28827318143ca813881f3203441540d585e60354404404da086358a004c04d07ae0bcc00f8009006a03e41a3874f0582082c1ca839d1ca204ec05c40f9801200e402683d7003e0a6c52482c1058a09949e19525069203e405a90c51e3a171c35e83fd00aa2ff47e38b6081f3002400f803907ae292416295250f92453a004c02305e60f5c0b58397073e002400f80f9064e06e445481b304961284026829b04de2f345dc93cd162e0834471882f159a549453a8f5d1c4e5c249d5426f85e6007c1eb800901f212849e1816b072e0e7c1a4804d053609ba0b5c2f3003e0f5c00480f909424f0c1a48327037222a40d5809b16aa05aca0a88512a4a1a447ae858100aa22bca678ab51b3241aa147d5db115e2adc4b887d3162a2edc72f8b2e83670a3c0d98d56851f0f5c211835b228e5494417834905e6007c193824b009a0a6c1cf820d04df2d84111d0431fe508360118bcd178e31a45dc41b387ae108c1ad91472a4a0bcc00f84a1064e06e40d5816b10a2505207cc6fb067a275a004c00905e60f5c026834106aa0d1c0fd820d04524cf43e481b320ba3d7436380f90da908366c38fe50c4d06ce3e482f307ae0d041a382030692013400f8b552a4a06cc8218d63159a06d669988b100a906ce5dd82e9178501560118b5e80130bcc1eb8347003e06cc02a81b100120e740b7952510ce3af202ac023009a06cc3e48d870fee0bcc1eb834106920d1c00f8b5512020a6c37d820d1fca03d402a884b1a220e54454952510ee21f4751839f0d2241747ae86d506ae0c749858019293626a46928c3f059a18545268a2b146e2b444718d8a83670bcc1eb8347036622a40da820d0efa1cc43c287572a4a00ec29491c5111906ce01182f307ae0d041a4834703de013400f8b5500aa0834aed81b1036600241ce839f02de1f24a92882f04462f1c5e08e3915022b32111d5db115e2adc55e8d0918761dcc5e18c9b1755015617983d7003e3e7437d8063044609bc1ca813b00a9088e1eb8f9d05e6007c013805581722b7423b404d809a0bcc1eb834700aa06cc4cf82c11fca09bc0158027051e0bcc1eb834704464cf412d88a30e563ddc01d88512a4a03e6294888c80ab0bcc1eb804d068e01540d882c1071a1bea02ac2f307ae0e7409d804d068e2d8400f89bf01f20d6402a82231eba00347ce81a9001249743b380371292175c2e8848d08e1015601182f716c2013407c813b137e1f2407a839f05e60f5c1a08347003e00e401a874f05920aec10580b9218a549402a84df0d220d941c987ab1102472c23885d307920d5c985860b1a3e14321e4c023003e2d5414d83691d6225ec47296b1158e17fc5c24393911a1d9c280835f0aae122c2e943658636456a1afc50120aa155a1acc7c905e60f5c1a3835904460b248a7952486b30bcc1eb839d068e007c39681a9001205bc5a44223841a212c30295250a66417401d40f9804604ec4df87c901ea0e7c17983d706820d1c00f829b2442080c1aa933d06b607ec11187670792102c1ac835f020e05ec30480f886bf007c5aa890112f634944728acd158e28dc4fa858d210618521accf5d218a1744a9285d7091a21446b8404d87ae0bcc00f804d14320e52026c04d07ae0bcc00f833d058a5494722914f016a17242f3433d8df609bc0138dcc809b0f5c179801f064e09940264327ab560022026c24b0f92013218ccd5701260bba026c3192a4a013405b93e4809b2d8418c952505e6007c1eb84a127860d240c9809b053601344588ab7156a34244b88d99067a35ec193433d905e026c00f8b5520d649ac5d683270c1e1f6c38d884b17550c9e472839f1aae21440b5803a809b008c00f8b55178e2e5482f8ba3175e158c8358a41148628b4a9b86150c2620043e38a2f1e2a0134703431980460bcc00f83d709424f0c1a4809b0d223d745af801f16aa22c455a8d9920d62d4a004c39500120e72174c023105e2f341a083470692257a156c7ef09ce1fb2155c07d2cf10a6e14d8b55119a2d8214dc01f16c223245b1428d84d20f4cb46422191a6186a108c84b0d5107e6a1a943883d7248c62a8cee8287005c3dc835b003e15542fd86c301e21c3438284b10286141c262868c822f212c75240d78b1a163c039907e819f013425e84b705d1031e8d28507190a4ecc9fb930b291d01a610181170e4e36c2032c5f516a1016e2b78f1d05e6014cb3c9651021a00ec1e98341068e560c10582c117da016c8f585d080b7008c36c85d921560da2029c2f3036a55941a34051876e0882021c17d2199008e6938023008624b43ce94f9225651fc155404380b62cdc0288069232e01945b0804316a2008c3ce80510536033c79c402380ca349c011805116c2540c49c402380d2008c028805b2da1008e69394f9004601460fc805300a2) (ReplayFast.packedGroup 6 0x45482a8a5a82af007c35995ef109208c4407819502ae0b043f884d1014207fc8cb4157abde2124118880f032a127c36486c50fca089cb158156848702d41a34227abde212436486c50462203c3f281950aee09bc3978015003e1accaf788490462203c0ca849f0d921b143f280d10aee02848cb82272a460b5c121838f0aad09be40788a5093e0dac424802b09a251b428d863884630dac06895ef10921b143598577003e0d7c409826f0e6a13642048b730fea1e4c15c80150462109c18094ca84630d7c3fb80550d660a6c1b58231115909be2bb91bb14da0d7c7f597510aee02d41378ef52cf10aae05482aa86bf57bc42486c90d8a1f9400f86b3070a229439a872f002a0d7a1c7c4a514b50d7e05a83012346222c15e834684bb57bc4248aab04ba009c06886c50d921acc2bb87e50fde553cb9690a1057247fc2d4801506be22321c2c0d12bde21243f790a1002a0ae4445801f0d660c0212ecfeb04b9008e0118a7a86e7008c7d9436d80463f7a1b4c02320e90056011801486cb008cb0e43598046422a19ec0230c010c9e0118368862b008c58b4301804624ea17bc02317990ba60118608859b008c5ca42c58046182a15dc02317090a9e0118b308497008c57d420d80461ef2068c0d100a90656615861f20c1037636486c52bde212440787e50b160652068c0230b8a173422195ef10921acc36286c90aee16c4068824b0336117400a80dd05ae083440787e52a4612542458a31044e07fc1214227901e3f04a5594b50c3e23f2106c02301f21accaf785b10aee1b2436284430b9a1714068824b0336117406e82d7002a2124106822704df1cdc4528feb0fbe5d444d681470c710836125845d14da3eb206ec023002a1a4407c826f232e0a9c06e87f71fd60aec968820c8577229439b87e1057656c44d640dd8046005407c82a710921a443f280dd114a0aec1349651073a0af411342bba32e0a6cb3f88b7163a2c0c5a190c7069a3dfc55a81ef1cdd0376011801501f2465c153829b04ba5cfc8a98ef50c3e22dc58e8b03168659dc4d68a97218e0d3438982dd01ba2cea153c8490e522a0a137c849101e1f94407819501f25b420cac1951185092e125846b0aee2b8a125c0230d8a06dcaf788490d6603e400a931f18825cfc3fa8f7b057224ec448420d916e2c745a194010db5034601195ef10921acc36280f901a21cd426c846b08ba31043fa8015057224eca6540d18b9a15dc0689025041908c655b8d0915ee2d82068c0232bde21243628feb04ba1cbc0db8015046203443f8802d05723e92118c0232bde3fac12e872f002a212435980f909a2187c01680a105aa089e49d888a841b547c04189ac836f1cbc9a0416baba605aa0d9d06b0ac601248d68a21145618520c7c1072e3224746df85aa81b3342400f8b55221e32fc5a080d9165105ae5d88b97147e4a4207cc023023603e45af411b901e306c494906d0236203c1ec8845003e05241e0829905261bbca4187351bea52d208dc80f12520f644228d9111ee4bbc655891f09fa51b207cc0f9003e2d5414d811b02d62d645b087a503660bf40db8b5b0e2608345a98139115a5ac4180818f0db50836422952517ea3d741cf828d20ce2a420dbc11b108a334c00f816b0f4a2d8408d829b108a2d541068563036e2d4a106c01f02d61e945b0829b16aa22b44c18ab6836705ac42e80f916b2046c422801f0f4a2d841b5829b16aa06cc0dbcefd17e9031e063935c83673a34b5888ad156e34cca9b8f1512e9063e401812a82d721745ab411b81f20a6c42e801f16ae2d645b08b370f4a22b408d8ab7156a2c345a88cd7206a3bdc4ff858f12fa1cf420983a710c9046e07c885d02d62d6c00f8b570f4a2d844568ab71a120c545b0801f10ba2d5c3d2829b16aa2adc6848a2d1f7a1fdc08d84b30e5e007c5aa82eb0f964f3c2ac8e8d0c2505ae00f8b570f4a2cdc5b08b5905362d540c785590ac615ac2b48b0d02d622bc5488f17157a0e7c88783a9074e0bac4018955187639f480e8963180e2ba47e28a03127a272c192832906aa06f458281cf00220a9a0c7c713166e2d5c00f8b5512021efc0c78b5102d622bc5488f17156e2af455a83a9074e200c5168a2f187640d44b182e706ea2a6449e861907da12e4420416b8e261da45ab801f16aa0d240b58b4f115a5ac455a839f221e0bac6cc901d064a4a4ca678fc4831f1c4c4568ef713fe435455b841b08260dcc1ba836d13c251520b5c34902d62ba41a783512d622c7c582839f05d64ebc19281d3044d05ae00f8b5502d604e4b5882dd073e36d4887416b815e3ac489183f308ba3d743a78c588273435c5a941258f724c0207cc85d02720f5c011813902d603e4422880d194a1ca43f684e7024a063c51887650f561eb400e902b1a5a0c6c98583b5064213f485c8cf30c01063e09c8845101a1ca43f6801f20f614bca92416b804621144068139194a1ca469b812502d63bcc083860901ce27ba0b5c8450e5220343f6813907b203e465284e704d2007c342816b124a0f6c1c2838f0076063c6c484d5099601640a5853082d704e41ec801f187e24040928d25053601543948845101a1fb42598b550d22184c6e28a4c82731ca4422880d0fda03e400f81390f561d848068a3082732114394880d0fda049409c942700aa12cc07c95991252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117645682f688374844a1b43efaa3e119a17cc2f91a610fae3cf846287bf1e9c7be43538e520d4a1edc7312ac10f662b78ba087930bcc5f64393909a37421c7c855189d0da62fa8b3e86bf1e644a843158e5a28e2184c84d1f150bfe3d38c12859f0d546c642cb8f322a6a161c7b9059d0a8e397885880cb0d6c032427b8ade3062123c68101c1091617c8bce844f206413d41bb8e5a06ea0d1c72707dd05e61fb90ea82db419c18a40f190aa43146d540d1802e17ec07880d082370d248338015163e0d3c574811b16c601945a98203034602ac6b2817502da545c1e588a71f5e1e845f8844302f1068e1a4906702a75564040411b80ca2d4c101801f16aa15049e1856316b22cdc16f8f21115a435455b8715005e2d745848b6081a3080c00b836880cb02bc42a90c5058500568338b1f002a2d6c101834f15d20d247d787a1010224d4425955916a63a345b184ff1aca046c1228b60802b2c7c3b4834f15d2419c4568ab7156a28b4664801502a601945a980af10aa431475882270bae22941798b3703463c842598247003e03448eb8b62848f2d5458681350c25019600a8b5700ca2d3c4568ab51b322af461d929323f2091c5aa883b0ed9089e58f834f15d22d5c83394a7044e0f2c1654247802a2c7c5ab8065169e22b455a8d9919922af461d834f089e3e4c9498e1316aa225c44d8567003e0ad45b18d751dc5054e00a8b1f00ca22b455a8cc9156e1da41a78ae920ce0d2498f81530a6611d49a081a305e63ca41af94a683472cdc790802f16c2068c5b1892918e9068e8eb8909105e31020a9c015163e2d5c0328b4f115a2ad4664834f15d2419c1a481a316c227245b1890316ba203c0a98b371e4203747ee89090796060c4178b530fda229486d415396ae22b455a8cc912062d744078abf14ce36641b5930f048e1b9c374853d02a62d54b4e8c2b18060a8a0a9cef119fa20f40a9424796ae18f4b4e8b552526263409a41a3802a2c7c5ab88ad156a332455b834f11ba00bc14d8b37031a2d8c43c89030c7a1e945ae93872d39063607c8008802b2c7c03288ad157a30ec55b8d0919ae1da41a78ae920ce0d243488e8d224602bc42a90c516a2175c221931f031a005414d8b612d62471c18482f30b1e0d0c44d8f24802b01943b48691163e3a341a78ae9015e419c42a90c50bae4c7c2218b57115a2af461d89c916c6393434b8b5d16aa203c00a863b0c6230ac33982d92126223441794c90a6a3574088934117c22d620c6c63d026a04de3188b54824b18dc5aa4065a0ce1ee48338b1f069e2ba41f98349024a07fc0328247163e419c09281fb0a960d3c57483f316a6005c1a4803723ba17d45a8855b1d1a22b455b8ab50346335c6cc8f2123b62cdc22182f30956102c73b85910c7a04d40338b5501d2307c0c681370282310a0d1c349006e47742fa8b510ab62adc55a8cd71b32476c22184ab081639dc2c8863d026a019c17f8b5501d2273c0c681370e36068c5ae4247824a419c0ff803b20ce04940fd8b1f069e2ba41f98e8d16a62d5c08d8b61115a2adc0178247070b0f5459b424796c20a6c6848a2d005e2cdc1798fa916aa1e942b188e51c861852122c3cb07aa091a092cb1f20ce0d3c57483f31d1a2d4c1a482cf024a0d141e58245287200ec5b1811b07aa0a6c5b08247948a2cda122c34920ce2c7c1a78ae9024a005c123824507e63a345a980370a9647742fa838503aa22b45a8855b156e2ad466b8d990b6e110c255840b085210cc73b859114da00b409a8067135a2d521c2cb1f069e2ba41a49067024a005c1228247271d049616783f300cb1da404d80ab0076152c51f8e8d16a644d4032812486d31e9c27c857c86bf05d4299803a8597419c0ff80af10aa43142eb8f5d2bde22b45b18ccb16a90b0e1019517068a2294536846b2ac231942eb41e98c762d5208dd06706920d3c57480ab02362d6c1018faf0f422fc4a8b9571068a110c4538b63079605b40ba81799512237c5aa411b869e2ba40558037069205e400f8b55023624a4a1c95710ac62d740f4834103de235c38d882f05ba3a720bcc769069e2ba405585b11d1a2d5c0a6803520ce0d245b18183169e058c2fa8b510ab605e45ac8713115a4be455b8ab516aa42a46648b371e5e0f545ae90c90585060e456844f156a36648fb8ae1107620f44c441798b062b543d68b570b623cbc5ae87291e6228c40ea817919ba3fd4216843309f620bc74b965325922d520bcc7ad1e6207545188729103e02ac12d818302f23a5c19e9403184e051c47e4179885201f47df41638f720b3c00b82cb16ae0fcc5a98e6d1d1a22b455a8abf1b32299c092853b0a961bb401d8179015618740b18176824b005c3dc8125095e00dc2218ec923b90b2e3dc82cf002e03c42aa8fff126e00ec29a8533111243fc62d8705101e37ca161c2f3101e32dc01d83d5068109be0578855218a2e2c6d5921103fe373c11382c30596229453683ff0fe9050e3dc82cf1262050a040c7a104061aa483b8d5908062294040425d8a6a4f7443182cb068d08c62eb85271bc211c2113c0af06b60d0a0cac8a50e66082c398824282af1cac39680b481bb235448640d181a22cdcaf780dd1fd6042c2bd40dd86be034406e8b3681a30344af788490aee0dac118880f032a127c0ab836914621ca4529825d1d2e) (ReplayFast.packedGroup 6 0x3a6c62c45c38bde170c39588a88c7716740164637a1fa12241524635806a0a944ca461b97d6285c468871518a638a41f68e4c8c030bcc97483d304160c9c19f45e3aa9a552c3d08203207602dc75b8e2307b602d22bac58b0a8e00ea1b6c731012a02d41b6453582de0462296c1372e3617e2293ca3d1e6a5e942fb44e9947a13ec8e7924f0bee028482a813b1e99130e78e84538e661cc403644518bea34d21eec73325a10c7e37d914f0bed084e78e87550e66065439885470bde3f620cfc2f3076e39f20b5c2f30ade2f740578bd91e39011682195db0fee01e4480804517262e5c5c788d70ff61ff4ac489c9183634945bc89dd0d220edc4568ef702d62cf2022cb592086576c03c819f04260c7c5e48009176201145c3863f00f2410c5d8869300122d2c5e487fd0ff60a6c2b188ad26c605ae55b841307b9011603c90f11126023414e81bd291a05acae285f500890c7e03c85630fee56244e48929182a1a44323863d06c60c7c5c18b3b16fa1ff445690d5156e0b941738a2d0c264674703431f8fee305460d89c902923f6c494863d0d223d8403c8563063e22b2212c451082610921eeca2d145e0dc417280f6863f0d5c1758ab7156a335c6cc8e670b72019c04d8cff068603a411286f8842701e42b187f717862efc5d595891252305446b87fb0ffa1a4c5c086470c7a43544569363168a0b9455b841301ee444a0cfcae916ae22b455f8a67156a366455e8c3b156e01e49359291013a2d743fd87fd16b61a4c0be89630ac64a4c22984511552399441a893d033e4df208ec06b20fd029e3fb8b1f014e0474a1c83dd02d1068ea1c885f19e2084a0b4c61b1252130c6c782da823b2aec053c0f9014e3444a1c885f1a9e14cc3028dda814f03e458f80a7122e0474a1c87f71bb6181429381a30f2a527488d40958e661cc4175835719be545c04a40a781f22c7c1758113014e04763938dda822733c43758925289e044c01d40a7963e03e43fb80790a5a07bc1058209109624c449280a721ca376a053c6912a9a0bac0de8535023a1e2c6b48443014e00ec1a0816f02d20d2418f831b1152041c200860109d211bc0a590432322319a08ec7950f3e410c08e453585d60d5c2228d690f2a376a08ec11d15f914b617588a92e12220a274cb9705ee28245c341179262045a252c8b1054d11b64948f6688b71c6c4198cbc86d3116c1b489bf0efd116e2f184e9104641e21acc8ad0c922ae2052c0a500750bee6a48574812b1c9c04a40698f3e0bac1638343067e52f419c81710e4e1cc45d2803b10c20c941e98e0500d220947c842c78e6608246d8406986aa3ebc0348e05291600b441683bf135509e6100836684b31e84101846c82c7178490886e10075046e9df82c7078503c658f80150236419c1a78b5b15d203c40b18b5304de09e4057862f16ba1a4435e857705f6235c38d8b63079620c476e891282c70054833811b16b62c7c1a78ae901e20d641a485b104b22d3c3dc80171cb217ec2aa84b1262a14d422d903902c6316c205814316c614b431a8637094a51e46b0463796a2239c21246358c6e2d4451f91da8a5b143c5748e590a5a14d42aa87b90d4a18dc5a8855b0c6918e60c485730e0d18de2fd84a50ad6358231ac6af15d217ec07888ad157a2ad461d8d991c9a16ec5ae809b00022c4c38881892089096600a906702362d6c58f834f15d203c41ac82588c6317c429e823a84b31b7c4568abd156a370c61d8cc91b3209645b18631112e226c6dd82b5141a1abc6ba8f928c63384c774922702be000444a8a0d107a1fa43bb40018eea0ad44a380011dc5096603c80f90ac61f2412c40f1888603c472c8f6316a518be908827887233c841c8462d96a62d442ad90d481cf1cd4073462785c23cfa138c73b04e113e63ca84f8817f1a6c05f4625913a3692311cd2f1eb5187e2ae89e6855b3294156449b9896126a30dc9290cc1123e46b848e86730ccc19c461986ae37aa1f7c72b07dd183e01390e28c1b183436e460b8c1a1a2a304c60d0db1180e30686868017183400540b98c1a02e2300c60d0d091606306858089b7183426d41198c1a04622ffc60d0da517e631c8b548bef18d45aa45f3ae462d522f7d65116a917a6ba88b5489a7134c5aa45e78cda2d522eec67116a9172633a8b54820b04145aa410b82162d52088c11116a9170e3128b548b7b188c5aa45a78cde2d52266c4cd16a916763398b548b171b245aa457f8d722d522bec6b516a915de3598b548ae719ac5aa45718cd22d522b6c66716a915ae3328b5489af135c5aa45478d8a2d52264c4c916a9136626c8b5489a313445aa4541983e2d5229fc57716a914f62b88b548a63237414d8fe28a5f237414d88e482572334095451b919623aa073c57301cd073e00281ce8a331c9c3dd416b82d60bda27cc80d0c5d13ae00690e889cf22547b444df91a6242a26ac8dd16d113161b191d6898724a437744b98c1a4602257c3a7160d12b646587fe8953232c5ff44a58bea151a251c5732149047608e82f6847724dc11d44a187ee2fca24fcf1305ed0aae86282aa81ff17b407f425b8f5a096a24dc9f70eb9007e00f8c8a891f15742474339867226e21a8c3511bc5125e5368c9089071eac61e410194da040223bc357214d03be1ab80ee88eb1cbc49f446791a63922231c02b26e1)) (q (ReplayFast.packedGroup 6 0xf2c1e991630bae1a4405c8cfd16c502e65d686111765010e02a800b057a19e44fb8f87116a2ad466482770a16169c31e80cf00863dbc043c08716ae1c045b140878b3e0bac28586830b4e091404397190646100c66d85d320ba0ccc05c8d2c8087002c15e867900aa3e1c45a82770a16169c31e8f1d16c62d5c1b18abf14ce2ad46648cfd0d2e445c5a78ae9166e426402140cf8016015445a8abf14ce2ad46cc8abd18762adc51682fd1a42576c40c87fb0d262d4c374856324d62d740a888d7285a06cc3098615096e033c090894d206a4bca349c6930d2e2e6240cc6b121b91fee5b68b8f25262ed23c0c0b90e711c0634b84c48937071c730419f833e2ad215ec2eb11fa0af42b7885b0e010af647e849b21e251743fd82bc89a7134c3c04225811a17c47a882250b5d126e81b849a901333f49378b8c857b0ba415e4807977a31345e24779975231345d547018ade1fec2d645eb811a20aa264c2eb0bb640747e28a5b016a118402d96790a6a1742263ccab076e312c41484370ef242342d64497943600b215ec3730b5208961fd92ca833f332426240e989a214b200dd01d1f8a0ca2005d58901d2208c0cf800b048e006c1a480550c52204c340802905d6201c4548d030bd62094a76822521ea16b421580b514ee59e4b5a8118847f5324a5a422585d60c8411f82bd2e32101c2868881110e3b020cfc05501d218a441180291a763c8a005c34900aa03a431482eb28ba208c3408813033e089401481910e020f2c24b83452e8607ecb8c90d100521334263800b0bfe05dc01d44978052026c9fd84970a5a132454e85f68e033a3459b8dc916c5125e746882d16a5089634082e91012286a0cfc81905d216a2074c8230d025174175834911260234878819f1026074c2d6842b19be59e46b380e9044a125a0cfc8230d02023402a945d112606f4380819f00560bac1a493732b12209456f85ad081613ec3f58b59156e5714539888516b920b651f906a905710c4826482380aa0bac1a48cab21e20c94191808f005a077431442359112223c11a820c90330c942d684311955204e2b781070b0e20260fd8cce8bd7169c2b782eb06924fdc00d8807076e32ac2f585ad21ea473c21580b5026e0d0c0ff85748bd70bac2f5852d047e1334b8c480785d60d2419287ff91fa1fee0478d3a847f07ec11f8422857b0bac2d0842b143629dc0fd823f868608fc0b882bd07c11fd66e48b368fd722b402a47e982c24d923f3c8d30d2e3c0a34cc69917d51f960168f870b52051447e47e18f2a2b4a3eec4270fb91f7e8e785ac854323d447c82a1026e3e5c2fb47db89ae04da3ecc00d208e31bc01484da8d971eb436547d39a02173a3e3c7d90fa620dc25f4241847e09043dc801a8f7b547ca7797188f77229439b87351ee91ede26887f28f6b33144df47b182161ebc82385ee8f5f136439a87ec8f531ccc77f41d583aa07f4185477b8bca4844862877b1df11e9eb9f930f007615042bf81368c1f135c307930f0f251e6e39788570f351e8e3d187ec8f4b1fb469b87a389a200b23cec53d0ce619d4377414b921239e4373407d821623ec0a5854100fa13642fc4105820a17da3cdc4d70fd91e663938dbc8f2f00b408585f68f271b1c2a0878589ae1e062be81368efb401c0458de88ef7179432f477389a204da3b6c10b0bf11d962b188d325923c646fe9305231e32823aec56b0a7a3d523a8c00916951d263938bdb0f36599c3af473da11249d2396cf1d07f637c421c8d6b1d7d1c960f083552d1107e649881f88daf2e2c1b485d91e763a2c8d485cf289211c42a687068d771aec1b485d91e7616948d48d7123421b5a382c7ad05ae222a377c5ef0bed07e60fc89208dd7364c2aa87ab13b509962aa888f11120a643dc82da840b1fdc95e41bb914e43141329759040a45bc05781ba8dc724c480c8f6128722f2a2e0c6bf0b821c1a0bcc1791dc91b86aac9297283200ec2a6915111191b763ca8727252e18148e28179111910863ca87272ab21814a0c8da108411b663ca87272ab24a5c30294191b42599c2348f8e8da70d5c89f46d18a7e3c72367d02d1529102630a80f51a591006006873108d6431420443158baa100423841bb83760c5419346c98e4e1e5484346c78ada15cc01646c5a07a17da35cd671182d1ad62a6857d0e151ace8b485ee8207040c1cb460b820a04921ffc3ff2399141e2b888f4883f102c772402394da008cbd441238aba235c3098371097a107c091914085574694217951f0ade177c8d293170a0e182cb5f813d03b60aaa334ceb12f1e448a089c1a3022518de17683b71ad618dc66e813d0c0513f60f485f709fa2f5a282cc210076388c28286688d1b27cc2c590868b97442c7428e5b0b963e72345c5750bed08063cd8727109e080416b8791111a05e43af46878f5a19d2292c7ad0bee07a42e4859d07f21374801802d0a4a0b6408445c38a7e0bcc78e88ff0b8612247ec85752c5e07a4230931e8d0b535c47b859d184d19d63968f728ce71cac217875e8ce315bc83e423d8f5a08f2335c2f50cd519be2a08e86847b07846c9823d0ecd18ee2e4863a8cdb17bcb3c40938bde17e2028c051076e0c9419180930c6d19ae3938795216e3c72334c5ef0739199e29f8e848ccb24a44e486c71d85198663197188c8f1a5c17846419d0e) (ReplayFast.packedGroup 6 0xeec21593bd02fe1bec01e80392cce385c40c87fb2bb60ccc0df874316ba0c3c3e1889f20dd0c1e10282651a76048461383070b5216b417491cf02a230942808137070e0e2c08885ef258a453c8738e5d068a4714106888c868b0d6c2114307840a0994090839f0016019c18380bb068a473c0a8813702221a448a7803b0a1e130c18bc01511622ad46cc8cc9156e34fc27f8f031e324c845ae830f1206227c1718b911bfa0c5a1a2c307002a22c455e8c3b156a1694abe80e5098657c41e5834503de40ccae595e3120e4df218bcee30b710c1e174917b04ff05442d24265821605442d685a501160ba211dc8d3060e2d4a102c3c5040a17642b7823a840b081413283cd04fd099631885f1126e19e431085550e1e06240c38d3b0c1a38f401c853704c909fe10280550be219e41df81071c7e0c5c13f43bf801603c410286790be20efc2d24205840a0f3640f92bc879322c455a8cc906f21312199cb2f16422c9446d8b2c840b0154199853d020e064c2ac800b299e03c45748b6311622ad46cc8cc925ee36dc1b18d29040a1a9493a91b91e32027a199c055001603c419983bf881608164588ab714e636dc5ac8b5d040a40a21decb0b11b239521bcc6a516a50cce33c85ad062f19e46958e8925790c1e07888b1156a36646648ab71a7e158c57486a524ea34a45a78b59232a3c6458f92ab013d0af60a2813b0b5a473c2fc429591fa0eec613917b0b4205fc2bd8ec7099600ec148c3d502ed09862b789d08473473c99187f2844b14f48ef81368443234c11085a9152e041c3529386844345ec110814507724ef422a4221a2c223ec013845483cf45ec0a8417d8a7a051409d808782a216b2021c53d0bee0544abb400bab12010c655868100aa021c9ae85eb0176131c1de83b700162d8c59b8f2116a62d3c45a8ab5199205f45ab8e8d1aaa3f740c183cb05d6224c1ab8b5b2a9a4dd20bec04319561a0404385eb098e089471f4087ab12010c6558681098e0edc02a800b28ba021c123817d16b22d8c5748b57166e3c845a98e8d1162524c1e783cd0ac62adc55a90351a5228b46cc8beb252249ac04e809f22f20fb44e78379044105f6a2e80431956021c12384310d020edc02a800b0a7a16b429684d1099a5c64b378b6316ba04665ab8b5316b638b445840e9aeea1312043d45d008632ac34084c709c20edc02a800b03ce021c4588ab5157e332453380e916b22d8c5ae8ae916ae2cdc38a824519fa1a5c3f383cb02fa20dcaa690cd160a1ff424d40e98ade0bac1df83b7237640747e288a9016a0464b3c408783ce15bc175804319561a0426383bf077a0edc02a800b11622af455a8c3b199208e45b18b5d010e0f2c074971516b61314b0c869103de5c042fb40878fea59f434880870fbe04da074c3b719560ef417582390ade22a407488250d02131c04381950b5a15d42748136847315bc45488250d02134439b901d026e02d42c58575047e427cb9041e7a8ba010c6558681076e015400582e91436064c07488b1156a33246cc8b4f16c62ba45ab8b371e422d4c7468809079a158c9358d29232a027a074c6810a7a02e407485a88367112c3518fd4817314f405c85a8810f0c5c68d4043a1e256240058055036619e404382eb0a163e1c4578ab519922adc516823911da098434185a70c7a010c2648b5316c6158c46986a5036e184c41784b30fe20a4400d41b39846021a0d7ccc30e95021eac490f10086021ca2e81af0b4e3e1c28581b30bb616ac213951f0652075c05a8c990ba259e4230816f0c1106ce0d78f870b4e18f4021808728ba2f5402a800b05d64ad45058b6311622ad466481b316ba09145ac879f0e2a234c55b8ab5157e28b46648a67101206dc5a989070ac6052c30a89cf06f22d020d7c087008606bc2d88cec836f4b244848697171906be021808728ba06dc5ea8055001623e447e86fd24da1fdc43d882705d60ca419281bd06aa079c9b981af052a102c3c695db115e1de44038e61156a1a4c46995c11ff50a5600c85ad0956533c884844312ae3f520dbc043010e2f5402a853d11f223f409085a90b5a1fdc43b8867084e1234a8f8329037a05442f481a90f22576c7308b5882a317e451e85f6810f002c02a81b7008605443ff8295115e2ad466482eb0b4e15bc04388a8852b3dbc68642458e022d5a0dbcdd702a3010c02a800b28ba1ffc2d38f870b46167c183801916c606dc4588ab5199236640a88b530f3e3fb47eb41b780aa51743ff863d0b4e2d8c00588b503672adc55a8a2d19922d4c2b188d310121a941e5840882a33a3426241219a7623f205cc53d0a5a149c2d24043a1e2010c15e8f87103a098428586830b4e02e409082eb0652295480e8291016a59e40a881198a6a04642eb8037036d0546175899507920a5411f41219f0e20744fb850b0d0219e417485ab2646473cb6a91e91c7502e602182bd1f0e2074130850b1911010eac490f1057a3e1c13b89f70a161a042d386790c7a015400582eb116a010c2d19323065206f478e81208087002c15e867900aa27dc7c388b5156a332417582770a161a0c2d3863d008616ac19482e9037a075c0908f1d08c618d405c878082432d5c5b180cf86c62afc5338ab519922adc5398697043e2d645ae8909215a05f457440b985d60ca40eb8f1d08c650bc31a87312f06))) (q (q (ReplayFast.packedGroup 6 0x11442d48c2701160482067c0a50b4e002c0678c27077610c422885ad22f64ef418f40cf8b4e04840858396814b169c40788fd061e309a040c5a700161a442fb810b02420ee461384310399014e005820500a62d8c02a853d11a615bc0838015299e22c455a8cc91b3206dc7eb882f169e110c2278e5d16b5014e5b18055014a234c02980810016081446e801501ca2d5c58f8b59166e2d3c3f582df28ca2adc55a8abf0fce1fd45398d3f1992299c4179099019e1efc0718cfb16b633d45238713297e202c73040e3840603f2067c3cf156a332455b8d3f14e61f9ca3282df11a613145ae8cf500ca2b0c799813f019d029602a800b040a005404080530b4e029407186910aea2cdc79087f5232e3c0c1e581ff105e0b4c40788fd057a0f0207ec72f07b6469a071c00b040a00542ba86910b4e0d8c05c85c70b8a22c455a8cc9098a243448483cb105e385a029c05316c5016e78e8733037d014e02a805b040a203c02988d3010216c4005801501c6177c07e883f115e3c0c55a882f199232944868a61079623c462240fd8bbe2962071c00b040a005402d883f101e014c469836b010222c455b8ab5157e34fc5168cc914ce05fc78c890d12124e1c1e5882f18a20e7c61388f109c20c5c610803d16ae03041a38341064e08b4114814b111a191429d85010dda16b45ac925f00ce2c7c9558e53039625344b1899b12de03f428e835c80b701540058205002a32d4040805b0bbe05fc02988d3121a0f2c78e912317ba05acad240a98b9e174423583dd0151016e0bf800b040a005402988d3010222c455a8cc9121a24241e580e31e3a016c11c917b0016081400a88b111a62ad4664890d1e320dac58f82131e3a0bcc469800b040a00544588ab5199224341e585a902de171c1a0834704060c9a11cc2f3073a06e482e86fb0072182202dc08100160814029817f11a600544588ab51992242448683cb01c63c741798f1906d61d54990805b02de084e31e88f282df234c0058205002a22c455a8cc912125704388890d07962adc5168a730b5a102c1fe933b0e861ce40e181cb16ba1f0c0dc920106b9016e179917b00b60e740dc86fa81c71ac407182f31e3a1d5439986fb0e6205bcbc1803b0682096419341bf9e3a1d5439883d307aa02d4aa3417f840a014c072c69716ad016e179917b00720f4c244819526820eec0bf85d680a72d8c10280810016169c052858b0aea016c029805480b7169c134823f101e1344a6c405389fe002c10280810b4e02942a380530f9a16a42d685c7239e1db469d8c2500b5014e04085a700a619c40458121184e10ac03683dd0cd1014e00582050b4e0294348801511622ad4664890d079615d42a3917b02a217e42d285c705e63c74109958300a6101c01140e38d62065478e40a5844a17dc09b85df22f6473c1b9408196c60154040880f01c6234c05282050016005458f88b1156e2ad455f8d3f1992366453381b710122d3c5ac82b7120e2d5c84c80e519ea0c34188839f025e23f431e8f87222e087c13b89b281cb0b7444f898b05be30e4afd408181c6234c05282050016160c02a8015163e22c455b8ab5157e29cc69f8cc91b32299c1bc81b716ba3c6441b8b4f16b21c5456180810c7a039405d8b572132087c313897312ee081a072c8d31e322ba45a98d790ac646544a1809e81030294102800b01c6015400a88b1156a33245ae88d3163e2adc5398b590e2a06dc41783c901ca020209fc133215902062d485ad05d2102c3a381c9077a0d6c04040e5814a038c102800b00aa00544588ab519920f244698b1f036e20bc033823b0116114c090929711520e7c16e827481c7038c09f8b6281c7169c0528205001641b440788fd1f060af41e08f4d05260a7411c85ad0b4a14b417484d901c603940368737183a21b412496d0827f015410280a50b4e02e4174800b002a22c455b8ab514e6332409f85ad0816473c0a8813702de1a4436a90e7098a14cc3548b59232e09c4b3b8746827f002c10280150b4e02e42d0808b1a7604fc2628b1f08a63de4636413f8b4e2664bba82df18d903d62d388d31f0e0ee4102800b002a32d40db8809105e0f2c62240a596c6015405285a71f0e0ee431e82050016005465a88090796234c0db890711622adc5168b530ac6185407a8d16814b081400581bf101e23f461383bb00aa0c3c2ff801511622ad46cc80a517662ddc5cc929320d22f12052c01511622ad4664830f11a620240db83cb105e415c18b8c21027e16a42d682e9239e14048da868904d20e3423996790a72029209fd05700da04fa18bc735099e1fb209fc2e9027e45ec9c5817f0b4a05dc8e78501236a1a2413484732d9d0c3e26885f9060f1ec408894c8837f01545b1800b040a00544588ab51b32332455e8c3b156e29cc18385ff11a606dc404882f120e0f2c18785a90b5a0ba420591cf01760d1447e839f184e10ac280838710321fecaed8333037e0c5c3a3830516ba395406d8b90870f0bcc78e87330eae337c1a3820b0f0e5b3a1a2c7531e390c3e102800b002a22c455a8cc9060e202446981b7120e2af461d8067061e02ec0458121073e130c40c81bf062d0c3e0338205001600544588ab519920c1c40483cb11a606dc48382b7105e366455e8c3b156e28b469f8a7306d60ba48bd85a508160bcc1cb839f184e) (ReplayFast.packedGroup 6 0x2d445ae855d04275174078820719250816161862e83eb2b0c4b141e78aba192ca3541cda4fa2e420dbc9370ae206dca2e81412bb6000c97b836316a22c7c59b80f116a60b7ca60414182824bdc1b1800328ba2d445ae8b59163e2cdc078855d0e2a0b7c5f24141926e15c40db92f728ba0d8c001814120ce2d445ae8b59163e2cdc5a982df0ab650b20a0c2030f4215c449b88f502821554434887f252e1e443988d5283734a5c101882f068e026c23341a391ea15c4a2e880f126e4bdc3948ca911ea06e47c181a31f0906fe40788430e5e1fbc0dcc93720da0c4c33f41b78a7e15dc15041a3853a43843f98a0f09b5067e3d082848327207c49b87950e4e2a14772419197061c545bf4141926e15c447c88f51a76050435a870b0afe0e220bfc1110afe17da0b7c7b31f9a0784877814511de344c5d3413b8a9e10cc09d416b82c2303a0a5c53f0aee173a089c81b022600ac050413f89e613d473b413b89a2143201fcd990ab6465489a84e3206a00fa09cc8d51699044e40d87a281eb150476b4053881a12f422383f480171504377400795760bfca1c854b1425000e02a800300a6001c71b8edb103e3e1c14e9078800f0814001811300a6001c07a856f125238dc76d832f1f0e1a0414e82990aae318c447847110a63d7401d8f4318ad001e00582050006001c0898b1f00f2005402989291c6e3b6c40f89c91f0e1a0c6af829d0532318c29a8c5f0daa1eb409c85950b32166a09cca6d2342008cb94411380a61c9c00180f5125213dc3f040f5903e014a052c2f32b560d1a003d4d50007002c102801500a62c7c5b180a5166e0b7c00380f5169e000c21a82f5225e2e6cacd8e8d073e22c48aa819e81eb08140058b1f16c6029459b80071e422d5c00a805311622ad46648d9901ea1a5c484882f0a462d6c1229293103e1eb4a6786731c1903d60528b37040a2d5c5b1800b163e00544588ab519923f7455e8c3b156e25c469f8007041e0b7c79080530b4e207c3d6811311fa2d6c1cf82bf276a0c344b98beb037a32cc50b8f310ec22d74388883103ea391a052c20516ae2d8c0058b1f00a6207c07a8b5b014a2d3c779877f20f222943948ae902762d745f48e2d16a50296102805301ea2d6c40f8b5716c6002c00a88ad156a332405287e719fa036c41783cb16ba415c6288729184e10dc64f40a5840a014c07a8b5b16ae22b455a8cc9157a30ec40f8b6300162c7c00a85a70a7a029447e84ff16ba59f461393b51c8e240c72682b302c210dc4b98449027104ee13d8247225e293c2cb413998da0486170894482271e5440f867321a613dc39382f50b4e14f447e8915053a05f409d87e51ed6210c2fb92c521461e4207ac66b00a7014c02a40b985ae532a029cb5901ea002c05c8053163e01e459b8b5b1e420b7c389846d027103d602980f900a603d42b780fd822633c40d18a6d124a11ac3ea40f581720d8c0058205002a014c4588ab7156a36645ac80fd001a1ccc8d38559299e03d44bc90c081eb0034536873300f24a44935844301361d3c07a40fd820e002c10280b900a62c7c03c89291392344442594390a660cdc21e8b53002a22c455b83630ac628bc16f8b3681eb082469140cfa43231ba05cd4d500a502060e1933a80a72d8c0298479001608140408055000714f44699109020e229c00a94cf000622c48cb8ab519923664486906b079607ec946408180aa0204029800b040a005406780b901ca2c7c5ac8cb5166e0b7c5ab88d30bb6242441780f516b61c4c67a8e6281eb32b4769846522ca557c05b8e5d1c3e182405a8019202d02e602980cf0bb6002c10280150102169c05c85a900ce03d444c88d5101e2c7447e839f131d03d607e8053019e002c1028015010232d42ba86910b4e256c21385db0b5202e448683cb14b612d407a91bb0b9a560c01140fd80a6033c2d385db0b52002c2fb912122f5033e0058205002a0204029847911622adc55a8cc91b32033c4698b1f101206dc5ac8b57056e2cdc5a982df079e4a442b1918f145e25cc3898a0707e1033e040851f0016081400a88b1156e34fc0408ab51992169c7468b1f00a63664067890d16b203d45ad8713101e23f41cf8d6f166e2d4c16f907307223ccc90685670386250207acc3914da038e26c87dc819f081400583631d1a243448484c5079620bc59b8b53232e1aa47658c6081032d8c005820500a611e41b5808122120154001c53d11a6041c0c98559002a533c4588ab7156a28b46648d991a523c6448689091bfa3f5c8358beb12e6000c4a08a070092115c3b58a2e81032d8c02a800b040a005465a808101fa1a5c02980cf048e309c2ed88d3001633f448483cb105e03d462280e3044103d61238c270bb6002c1798f1d072a06e422a802701ea1ce411784a281fb08145ab40f59d4232b2067c08111a6002c102801500a611e42ff88b1156a332440481b716ae033c07a80e30442203c47e8c27077610c42a88191052a16b2067c8b1156a36646648ab7145a0dac0678b53056e241c6cc8cc9145a234c2b18fd70fd234a44b98a0700064c143b4876b2b82250c4cb400380060fb483740cf856e241c5928b2f1e5e20dc46985630eca000c25e906e8103014c00585a7014a038c04085db12b6079c2d44081840a014c052800b002a020445882f3019e0f2cafc40e38bea)) (q (ReplayFast.packedGroup 6 0x2d8c46a8ab5199236ec55f8a67156e2d5c5a8880f05d600ac1a4803d0796028c484803f105e2d4c3d781a314ee18a2051c3cb120e379201ec02b06920bac0108141018a073459b81cf16b622b455a8cc9157a30ec5b188d5101e242c6e3882f0d223a340df81a30b9216744788c7b0c5100ae1758021039a2cdc5b180c516ae000c0e78b5b115a2ad46648fdd057e1c4c55e8c3b11aa36ec4b98a0717d62afc5338ab719ae2d44407803d0796028c484803f105e2d4c3d7853f0346409457480b50caa0d041a3835503de2c146ad80f5088645c42eb811d0055028e1e582eb1d1a241c0f1403d85d6000c0628021039a2cdc0e78b5b0e2622b455e8c3b16c6235455a8cc91b762d5c7ee8b51101e242c6e3882f0d223a343d781bf0a7e068c31e85c90b3a409401680b5007a175c2e8823108860b147bf8c0103de22346738297160a028c20991148057203c05084d100560734089920f058252d2089c0a109a200ac01482eb0f5e044c90787370486453a0f1ca7d0a7e07bc81288a9068e1cd405a41bf814200a40df88a30225073e40788430e5e3ebc3f6919709a21f2c2de80a0839b203c18381cd0b3a1344187930f0a8107362bd82f3184e23ec1cb839b0a820f54131803b005a135c2e4876c838f06fc2fb81c18b9200b209cc39f0911046638988b1156a332455b93b51256485486a40f5839e0704735402180420152052c6511d9d00865b180f5014a008440f80c500062d44116863f115a157455b8ab519ae33242c6841f048903d65b180a501ea08b45ae8ad501b62d6a07ac0a5023215741798021103e031400190d30f2a1c9c7728d5101ea18dc2058bad002a22c455b8ab519ae33242c685910c7a312447e83b90776294409c83cb0b962e342c081b90e5904e63088f1110121a44417833482330294062800316fa03d46ef8ef081eb029434b88d305e6008440f80c50006434c3ca87271dca18dc00a88b1156a332467e8909079620bca0c86dc814b2d74052871b045200845ad889b0e22207c06290d31dca03d40de840b002a22c455b8cd71a7e163431e88fd073e269c58f40a596c6008406280a50232071c00a88b1156a332409c84c50d225b4429f8021103e1eb40e688a514da1d7c21683f904b6172409b41cd8a7e008440f85250f5a046409c91a111521cac0ab962f046217a42f9825d111a0b647a6802d0b3a23f209cc53f23420bcc78e872b02ae17bc09c800b0aea0f4cac24139827223c42e141c78042046429f881f018a000c1758ed707de055c0e381cd0d2215d42628adb1a6622c41a4862903fe0d0a0e6c53f1dae055c1f791a1103e175c2e882c50f5605bc24686410ece0c6c0f1863b11f9071e1db85c31ad5046629f86670d9229b42c580b71a1d02961148021018a02940e380150231072e5ab8b531e5e2d6a0e3c0210452029406281c71d1a2b5426241c785d608a4010881f018a000c7568d6b0c7a17242ce86d3005a014431481e3116249145328ab7156a019c1e58cd71992399c0e640a5903e0314869872701ea00544588ab5014a1e220d5c82f2161029677287270f2a3c742a082091e9206ac72d878d0db23e3405240f583b603d208ec63d0b9216742c6858f005a09dc08e402180aa00845b1419594e607d45618cd70e2a24ac0ca41a38a7e08bc08d8574832b44b451782e320fe164418295c481cb15842af8abd18762adc5398963255e280c8968c81039d02f638a87fd038d0086456802111a603940628003156e2ad455f8cd7145a33245338f1916a22d5c5ae8b59026a123c61886e7043e3502010c0e500421fac5ac8b5d0e2a13fc0628b5700062d440728ab7156a2afc6648a670c22242478c83cb106e00fc5a98195039600540d1403f99923c646cc8cd70ab637f48bb91db145e423c5f58d9505ce0b9401f8ee307ca350405e86ec832b14fc07288d10c2224241e5882f047615d4105819507b630a489941cb8a7e0bac0e588a9032a15d20e3c1c70e89039606280e5000608b434f86a1040e576c5a884ff16ba2d645ad8831115a331c55b8abd156a25c461d8cc92c3259f415985451b2a186c1bb825122e228ba117d3bf015e07bc54585d6840f08bc29f822d0d3e1a44062800316a213fc5ae8b590e2a08e400a88b1156e2ad44b88cc9047e3c4402d823b040e41cc2af9294847f2d4400a88b1156a2adc69f8b1f16b22d7438a86a10d3e1a4441c8beb00b608ec103946505be45c403281c3210108ee02d8b3683eb38bc0fa42398a7e031400181ca845f0314746422d818a2d5a0e5d66f05d60db445441bf8b3a1dca0d1cb1f16a222b455a8cc9156e34fc46a8fdd28ca0b7c865892b00ca42440e5908082834bbc2e4859d28cd04e6a6b86850b92344a062c05516c6050411481a328ba24dc0df92f702722d645ad8b37163e03c438988b305be2adc0628a7319ae34fc49590a903960724865855d0ab644b44b18b050ae22d4c759826f0aee4b8c52f41bf837e0502114c00316a1068e40789370345088620a840d0d9e258a029c45b0e36157422780532bd6037c353911482bf057c50642139c5e2b0c8658e34836f0b8c83f86e50e8d064e0e488d70aba1c54459942d156e0b841718a7319ae2b0c3a381e720fd05060a092f7126e207c283800316a215740c98b5b16ba1c6c109414180060504aed81b725ee) (q (ReplayFast.packedGroup 6 0x2ccc59a8d0901763a3c0018b3310860344590935b0c7a02a43fb8feb1f9206241cf807d221d02a63cd87af08de29b472e80a881a3210c397879f207e085c22f820914da02a62a08c3880cb2c7c0788021017603d42f28153208601944589159156e2d0c74780a880cb008458f80f101ea054c03280d0832b3a3c55b415380062f445e4806502a5064e2bb853f0ba1054e0d180031776179458c819503262d2c054c5770a7e02a207ac1a3010a410c58f8021017603d45db8bbd171e156c61988b11fe62adc55a83ab075a34244b88e8f199236644c38c0712c61c847d840f5810a410c58f802101ea07040d1835b0406054c7f98d6507aa443a0e0d04311662adc5398c0b19ee30d207ac021018a03464588ab714e62d747d38b04818b0d6c06840a3988e1e7c8b2955919c9008608b802100a9013e26c84008043000c01086df009e028c5bf8aed170e2fa455b851b005e2e0c0df8b3a814717f40518faf018a22cc55b81bf000603d45a1802f177503d653980f5005e59dc5818ae716722f4c94541bf90861cbc7d790691a6e43140c0c1ed04120c2a07ac00315fa2dd41a58b18814717f45b18b590146410c07a8af904362baa07ac1a320860d3c5f48ff3156e0eac1d68a7319ae342407a8ed51f6206044b140a38346000c5e48afd121e0d3c03a88b3032a2adc5a58cd70b22187c2ac857700b5013e00180210bfa16c43b486df16662cac5918ae5164210644568ab7157a29cc66b8dc3151e06fc7d7872f10862c04051804f253e110c2898a251a9a39745018a5708b20f8c05a41bf80062cac5999043049a38620c0c8b1156e34fc66b8075255644b42c88625037d008636f805516a2060458f8b6301e222c455b8faf010a00bc193802110861cbc3cf903f042e506422f820908ea29b405883850681060658f8b5101e222c455b8d0916b2335c042929d15d22d4c5ae8d1d0ab61c540df408580062d82010c0030346031495388ad157e264455a8d9919922adc69f8cd71b5a02145888af5171e2db403a8d1d0ab637f48c3840d0041021600181a3254e36b406288ad156a36646648abd12aa2adc6848cd7030207144b6897d010a07244b18dfd1a520aa44b741bf83462f9461b82e105c641fa0d1c0030535065638a88b3156e29cc69f892b042642a20c0c66303922f4a0b7c69f106e3c0a000c6a7000105b634d8a091162110c55a8e710f1505a62f684b0829314fc8be414187fe1db209ac11b0df24efa07bc53f0aea03da08ec56f1a35046631e85f682273a446ca40fd89b207a207bc7db0bee044401d40f5976e2dc413390f681c72d0c59d8e191671037e29e80e28197308422f8e1e818b46240b640a585be1a9466b8d3f13c228b48548e2503ce41c424787232262301c07b84bb0f9e41cc1c140a395ca2c049448b2080a72c8c2ad8b2480a315747f7402180220d440658181013a2fe2003c4fb09b5000e02880211db638dc0a480f9000e01e400183c508da180c3328f8280a301540038051002a014c4588ab7156a36640518b590042001c58f8cd700f2079c2ae80f908da272479e86650d220d8c51782df12f20b8c4c58b450c7e30c421288a08147000c0108901014611b469240a380a6000c75c8051000e00544588ab500422c7c07c846d170619948df8b3a80a72d640518021000e014400a8b1f00f203e402988b3156e335c0f3819516b9028e0018021014a01440518b7e814b24042ac80fd1a49028e0018007002a22c455a8021163e24a407c884b1d862e0c1398b3a80ff406c38f8a2e80c301bc3a0831080a7235c5ae4051878a008201fc6950d31001e0038054807b1b0436194392a7d001e01080f9004211b4003401f86aa078403f93bf2d11001e4568abf14ce2ad46cc8ab7145a335c1148003004224046928007003e0d8c88c8079007a18fc2c78b371d1a2d4c01f9134807b08a455b8ab51b322af461d8abf000600844808d25000e007c01e911900f22eb45c68bab1682327455482e700a22c3c0298b6b12523b6c71b881f0f56364468c85031955014600f802122322d0455b80031202349403c8bad17562aa41728b8d156a366455e8c3b041e05bc1968b6b00c220d422786a7128e037a00fc2eb0042446400183b707ae007c4cf8d570632014453282a522220b048a78579068d00f6003881f0079028617583551fa1001e01080f9000d00fe37483711e6e3602003c00716b100f601089291ec22aec0b49438800f51740018021125253b431e8229120211b4692807926b62d5c5a78b53000e2d6c02288ad0db60e9455a8abf037a019c6cc8a6719fe3cdc574402b8c7e00f2010c05516c600ac01087bf018a000c5a88b57026a22b401ec6970aba234c55b8ab5157e087c66b8a2d1992503c53380a50b1a184c78c80d307ce430a015c021018a000c01581cd007a00fc8cb80a2807f00fc05081cd0e52203c3d686751d2e3cc43af8541232247a40ef842904b6135c2e485e911fa071c80a81010da9028e01081cd166d028629f8d88807f0734394880f14da1ebc26c88490fe647a48c588151e6100f6394880f0dee0d4c3d5902109a259c40509105038100ae02a8021018a000c0e68b5116c62d5c5ac8b3711aa073c5ad88ad156a33247ee82bf0056005458f82df023100ae00180c50042073459b81cf16b61c4c4568abd1876) (ReplayFast.packedGroup 6 0x1345dd80931752190c7e34093806203e4001804d177600c458f904300062eec3e49159168501060018041179101360428093009a00c2049c0150062021436f8093163d0136707807901f20132049c583115e2adc017851b01f21f245a34041956a46fc3a8403196c62d64001803100822c7c0428093060207d47d780b88197071c44440b9802a032c2c180df0f42080c0f6955904b202e401d40df8346410c0e281c31e2d032e0d1853d0b0611e40f188b1156e00bc59b81c50e5e210c06580df0fee3fac7f985dd0eda042c1cf875881bf037c421872f0a7a0e4c3d282ad194a17742fb972d153a59e20e2c1a311622adc684896d157e299c55a8d9914e6410c7d88ff316a62d740e29028812700540fa81cd0a7a15ac0bf9559012507360e6801483eb443c7d781a3044507b61798111016e162c1ea910702ed024e0fa8092839b3ebc3d085ed0aaa129c29e856b02fe55643d485ef04fd024e3d092970d521ea43989219012500c65ac8003034600540208b1f0ed2160c0e68301010a081c45781ed1e2e2adc55e8ab5157e3fcc32b865914e634fc4aa8cc914ce0eac582896303923e9c1548e5f153244dc018890512c1070e5a98b570cae070a103c7f720861cbc42187ef0fda07dc3cf94270d5a0a120fbc7ef0d1e222c15c82da83eb15dc2ec856b0449073636f8b1f002a160c04281cd03db068c4578f17156e29cc684896d11c62c149038ac083cf068c53741e38f4234347698465195a35dc13c8574839f557c68641cd802a14f43fb90430e5e210c3d791a68387068c4588ab71a12238c793813312da2ad46cc8cc91a7e29cc560896312ce1a6c8ca812103861d146a183108387068c7fc8d55056e070c7208dfd13d9071609984f11582259c34d89fd237231c2020cb5916c622c40428041163e2adc55a8d09038a3ebc02641c7a84e1fb20e2c6df002a160c0e2856f0bb2071c28d8b5c838f1e8432f884308f60a8c3d49163242202cc2e841c59a12068c4b68e571b3233240e288e116a619340d78563259249bc3f48fb6835f1da40d78b52838b3ebc82141af8346366466485630d4a4b246948dfd1e322a82020c04116b104be6cc8cc90ac607143f4926e80832d8c58f8015039a01043b48583160a068c78b864f115e2adc539864d1a1225b44b389fd12d627344da8ab519922af44aa8d3f038d010600181cd163e2c647dd849f115e06bc44d889d130a1c5438c8717156e33a451689b1039e000c4578ab519922adc4f08b19025e01020e7c1a3000613c427284170c262dd4352819b172d04be00188af157a255458c801504ee0e8414181ed169607bc185810720d101060d1812f12d6258c4e289eb127a0ec402088ab0706242c1588254839b2c7c00a8583010a1da40d18805100622bc55b8d091cae259c4fe896b139a26d455a8cc9157a255469f8a73160a071e0e482a905a208640fb80050c4e1c64829841d0e8d05a63cf855502d10716664807f24164b220e0c8430e5e06fe2aa879f1fc1060609987451d660a1c4e9407f83463664664856324de4b246fe9227056e2a82032c1a30aba01fa030d1ab156d00860d189de802b0154010801516a22d644588ab71a7e342466b8b1f010a4a740c0806103460194458418191622adc44e889f0301018644d87190e2e25f40304021804201520dbc65b17cd06560d1883d138106060d18a7319ae34244958a2f12da4d840db41198346047c72b83ad1fd615dc29f8a91060e0462009c1a3115a2af461d8ab519924e446dd8ab71a1225b46e1844f00e215942b38d5b113e04fc617896f13c6445404f895d069e004a09fc1a30d5e371c0ae8f92804300845a840d18346250c9c88d0912da49440178a2d0d4a395c9378963185e41bc49e83ed0b7d02062b285670101027e0d183ad135e2a42040c02512c6280449e841d010101c60d188ad157a30ec55a8cc9272236ec55b8d0912da366469f90d5128637f41718ccd185e16ec3f18ee303920d34038402180422d6203ec10b1fd60c1a03bc1a3115a2adc66b855b26be2ad46cc9601089e2af461d8d3f1a1236b41a7974f013a103449e809f12c6139c15a406f8a7e15dc2f085550e0e54042fb4021963e03c4010806f0109019655b892b00c901be0d188af156e24ac5ad871300cb068c4568ab71a1225b45398dad2cd6258c89690d505c641fc549933a80a70654456402180aa045c5a8805301e201940108077014601f44598ab700de00bc06881bf1685034602980f1004201dc051806500fa22cc55b806f005e34fc53980a300fa06fc59c9677221e32ba037c003034634fc66b8a7317762dd4487892b00dd01f642187a105461ea43bd406f80062c647dd90f91f3632048ae840f134e13d4145806e80ef01dc02980f100ca210c397802101763ebc4598ab7005e01f45a190691a6e3a3c0c0854080fb014c03b80f101a201944598ab7005e00840d18faf11662adc539884301763a3c05487f71fd63fcc0c48573073e01f459c967722ad034603b8065004202ec7d780d1032a443203bc00300a603c40328bd1172e5b240018bbb0f7e3ebc58c8fbb11662adc55a8a7319ae34fc6cc815316ea338c640915700ee4b6c09f828b2251054e421872f01a237fc81f405380062ccc5958065004202ec4568ab71d1e014c07ac5770a7e2e2a029c0530006))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c1458ab519922afc533823f043e335c4b8836b20a20c0c5ad80bf16a600ac5ae967d0e3620c406d804a80572afc5338ab719ae1efc01592dd00fa14fc27784f311f61b9c2c9869100ce01d40f48ae909b2308482c410f821e22c455b8d09163e05ec04286532bb105ee0fa802f1675012e920804b1b2a157c50a82af04c1043e59481ed0dfe2d02074c0e900a9012e298804b05a103a65b180e9232e004c59b810f11622ad45ab8cc902f603f610d80fd020e4424133410f96ae03a48cb8b37002622c42b7821b156a332407e821303e2088c06d810e8427043c55a8cc9156e342434b864304522d74a1d821f12c9043e179856f1e3a23fc3958157004619b207eccb9105e08a411286910d2e0f2c03e80fd021d04ae0958fbc8397177401641398c86211c7de40e98026086c09c80e9166a084c5948b251ff220bc65c943a81d32d8c042813911622ad46648ab70436004c01780e9199205ec17982de81d3091c074882f197105ee0e58b5c82732c7c0428b630026086c0bd88b1156e342437f856f166e0bcc16f8b57027210dc21782330fee26fc7de82d684670bcc2b787ad0cea10fc05a82d9005a5cb424041398f5a0b4c17982df11622ad46648ab71a121bfc09c87f7137e01c47de810b276e59f209cc8b1156a332433a86730ece06f40ef813919fa1a5c3218275054505ee3d684350bb6464c4a589bf02f646dc0168e9f0466264a170c4a9095a301a16fc7ad101a362433a810685af042c2ee8150827317bc09c85dd0bce00b209cc3730f3a019c2ba81391ca50b4e2b785df14462b2c9a642d19db2258a0b5d27d120605ac723401380260152162c8730e0d0b0e3fb83d0858314f42b582bd82fe01f43c2917e834717642b7856b0aee052c5c5813700de4c7a0cfc6ab01b9032e421872f25461fb40659427033d05be0d1816e82db068c0b640a583460292110c1a304410ae60d186ce8557068c3e3400380060aaa0a1c00302850ade0d183588563068c316418d80060632156c1a31b8d002600180088553068c616421f8346087a152c00309710a8e0d188f28253068c09442a183461cfa14dc1a320690a5e0d18f16852b068c8de42938006376a147c1a31b750a36001948e850b068cb58428380062bc213fc1a3130d09e60d1917484ef068c548427583463c62139c00311cd09c6001890e84df000c7da42698346150a066c0030199099e0d19386834b000c0d24261834638a212cc0031d51095e001845c84ab000c70a425180065d02126c1a31e0509260d19762848f000c725424580063e42121c1a3250108fe0d191168477068c517423980064022117c0031bf108b60d18d548453068c48442258346242a111c0031791086e00183008433000c17b421380062cca0fac003170d07c60018bc283db000c5d841e380062f420e6c00316e907260018b96838f068c1bf41c583460e020e1c003078d069e0018bba82b3068c470414d83461f42090c1a311c5044e0d188e881bf000c58c404180062d2a009c01316b100c60018bbb1f7a2ea200ac53d0ad604da009c003002603e458f8079008200542c188af156e2d8468490431f7a146c5d6401380622d6c020801516c62c7c0018b61034622bc55a8cc9157a30ec3898dbb157e299c55b8d0914e6160c06a92510226008492f80df00261a843768b53027e480a06fc1130b0615bc06f4113915e2adc684853116ad037e5ab81a3000622bc55b8d090e2629cc06a9251004a287c4b589c512ce260455a8cc9157a30ec0108963005e06546dd8a2d1a7e1a84781890d12062d7459b882f0796056412b938705e6044c06f814d160a01f4146839713f6152407b41138346000c0178b3705e628bc089812100fa0f8c6be871c829b068c2b486430982185a06fc89f19d2037c60841198bce204418741138346190c8d840df8392069c65d890507d224f2009c71300262e3204fc575009b135c0f44041809a03e40209043013d02e6a1c854d0c45027e00180f90012443c038cceb03462b22020c04d126200540188b1f00e2098400180f90e2601e45cb8563008222ca038cceb00062f0c017818d1689004e009809f113e01c2009c1a3115e2adc9288d0912da004a026c085009a005406f8b63034622bc55a8cc9156e1b7c2c180b90a7a15ac58f802f0a362cdc5ae817f00fa17dc2fc86910afa1364486803b1842110205cc1a3115e2ad46648abd18761c4c6dd8ab714e6342406a8d990dbe160c0688b1f166e146c05c8e5716ba2d4c617814d0d5653249c3828d0835037e0188b5a81ab068c40288e3050e1d12068c1a3115e2ad46648abd18762adc04083a9216502060d18d090b121c4c6dd9251185e4334943404d96c6021458f804d006222bc55b8ab519922af461d8955002a2d6c0408b050346000c2ec856f24a20654684896d005e29cc0e48eab19761fdc2058b3702320084603814d139653241688ca50432106c0f783d301aa16aa040c1a324a234244b686df0b062c140e48f8916a6004e3898013010201c205cc1a30e26158c51782e301a1024e089926e809b021401886df002a160c02690432bb622bc72f8ab70a362c52026c1a3208600c459a8b2d165e2c04a1d88af14fa3c0c1478ab7156a07cc0f88a731a1225c466494b714963f246358f1106de2872018c03101f2000c0d1803100f2) (ReplayFast.packedGroup 6 0x5ad404c8029004e10e40f28766815b0a9c0828b3681472d8c39388b1156a33246ac882f1a8a0892045c5550bc211945ef954080ef1afc01a87950e4e028c2f28187015a1dec2ea94110ec600740d480eb09324e5c0a382c50e11017600987950f321c9caac803b1546388c288867d25d21bc400987950e4e0174410843922050176009879502f2223202bc7950e4e15bc2ec865f00ae1afc2e881650166352c3ca872721ca0334a2640578f2a1e64711910b0f2a1e6471195590bb2197c2b7872700ae01746f48f3b0ba21bcc85a404380aa002c021807716c601865ad8b5300c22d3a03bc00b0056004c58f808506d20752021cb1f0086002c0ea80848087010c0b6802a80b71fdc14b404396c62c7c5ad808b00b6002c0158013010a010c4578ab700ee036c5a8407786d6039c5748b0500ee3a02073c5d90ade2034a6481bb194a37a480380e72e59010e05d804303e7014c5a841bb8e52532469b40438bca15bc3be807b05e63ac489180af0086362412e92110de61bd4a18408b8116002c0158085037607564588ab703aa2d420ddc0130bb2010c33b867b04b6055c23f408b963e00ac009800b011602140dd86490aba3a5457441bb86d22d42045cb5b002600ac2f0805b01160bcc057893300760f4c0dd8347224207bc164869114d209ba045c0130056002c102836900b62d44457836b156e2af455a8d0918763324a228b050fee0a845ae8729011653248b341df9d9a00440f9821d0eed0766097821283ab335c8d5923a834717640bec0370d7e3a2c05b831482db15bc2ec8e8a828326fc3d6825b0e5214aa092c6bf0bc21c32082c2bb043227a412540cd8cf631da05ac8af052e09dc55e8ab5075230ec66482bf0f81022e3d58d8280c3255c9b540438ade1aec36b402f8dfe018459d400b80aa004c02187950e4e00ac01781050116002c2bf8111016a05040bf81e90ad608fa05ac1110afe00dc00981050aaa0bd44588ab719ae342405a863d0ada15cc36380cd0a5e26fc1cf825f0a8207a4092801903820b2c26e41258f2a0b640ef89a31e6a1d9a05ac1110afe1e54393817f024a1504202919117ae20340ea81c08017022c08287952ab2002c0a080b50ad615cc36389bf043e08e401d41418f2a068a05ac00b2ab208b43ca87270a9a15f40be85f709ee042c85a802c801755643ca87270aaa02d40ec800a816b0c24119400b8aaa55643ca872700160064165919101d242d4016810b0eda05b42fb400b85ea5564005803b040208dc40689bf10420502005d4bd0afa134c0fe800a811704143ca8727011602d42bf81110456068c0bf81e9047f15cc35c422b830e04442bf85550bf60d7c3838c2104561b1a05ac08b2ab202d410f822c84730b544458703111908ce7118540845b556439387952109087e08287950e4e15342be81a302fa076685a86c6834723042a0417d8e4e17dc09b810b0d7102d62aa85fb06be02d20b6c57d09b902d63938309016905ae29e8d50820b1e5439385770a7e36f434680b5022205fc27e8573108620343d240b58f2a1c9c17d8504811713dc29e856b0be201ec2d490e5173e022c0ec404380aa2d8c58f8b5b0086016c1b588b100ef2af455a8c3b199201d603a8b5c80872d6c015801300b602d40218085101a183c03e8b51020a22c455b8abd156a30ec0878b4f16a62ba4227855b04fe09e403b4105901a183c5a8807d0f5622c4082810f8af600ec2bf818701560a42082cab719ae2d4c574833b1a3902d6406807d0e5215dc29f85f703d215cc36384d90f4a098c6108911299101d638d828f02d5016e0178054809714fc2bb8785026e4c7c26c85d7016e3f4c05a404380aa2d8c0158013005e0b041b48043034622c41b58b5b156a332455e8c3b093a0a845ae40438ad614f40bf88b1156a33241608043137e042c0be85f70afa00ec179848880871eb42b5853d02fe1e7434386730d2215f42f782290076010c4178704805f22c458f8085005e2ada015c05516ae00ac025805b010a1da403a40fd9d1e2c8a02dcb63002600ac17a84f70096086c3ca87270d2e22c455a8cc9045220bc291941922861812025cb63005603f402d80130f2a1c9c08281f5021e465c0258040820b00ac07e88b1156e004c082804b16a2057605f8b52809714fc3ca872700961b242c5816c81fb004c015805b0a7a1c9c78e96d080b72d8c01580fd010a22c455b80130e4e041402d8b1f11622adc08280131f5e22c455a8d9919922adc68487950e4e35641798bdb02ba55647c6852f022248e202dc53f25d215d402d41059a12576458f865302f503f65b18085002600ac27b872704b6177429e82f5020a22c455a8cc9043e03f4132421f91622adc58f802f805e2cda082c01309ee1c9c12d85dd0a7a1e5408242139e36258c326815880c319242ae88b100c23a4a0b6c1111fd2003427e410f82da0722082cdbd25d215d4082803a80eb22c455b810f19ae2e2403a8b3482bb3c341288ff90d3608b441789650c0a05747e1410f8c862afc5338ab5199234cc34b822904ea087c11f8aa105520bc2074c37b149e433a025c07d0a7e15ec04f804a81b719242ae90111d1d00ae015805480eb2a7c747402b96c62d5c074810f16a200ac042404b85e615ec07b803b04720f541cb402b9162004c39d93b9163e2adc68486530a5e)) (q (ReplayFast.packedGroup 6 0x25c46848cd701ce1b7c02580e916ba131412188310e36391c93e86af16a23014159894f1daa0a5450f87c1097e053201bc00b0aaa1eac394880d00f628c411386eb0ec210a401681db010615043c981010076045401b40eb81ce1b7c01485b101a203a64578abd156a30ec66484c5144e2d72073cb630436012c0148b5b01ce002c4588ab7156a3424664874d048e1fdc417883116ba1ca46c287ef0fda07dcacc87ab284d039e01480d116b6012c59b8b5716ba2d4432980b48097002c014853d00961b7c3ae856b2f3603644588abd156a25546e18c3b01ce2f145bb8aff1732113c6468b1b0022055424381df0a2e14548fb40e78016012c29e856b2f3600a43ae80d9191a2d6c06fc8b1156a332455e8dc30dbe2cdc15f8b53160a2ba45a7824300be113c766404b96c62d6c014821b009622c455a8cc9048e20bc4188cb916b9012e01480d1005222bc0258ab7157a2ad46848971187633242628b5d10621c6c7268e4724fa0a3c5ab8b4f02c20acc2568449129e00cc4b78a1f138a098425f819d029a200478d91f304a5034629f872900b50336257920b201d032600583d918e609ea059c00b0a7e0fbc02d409d814602ca02dced70015012e0058435232609ec06690950c7a016a014c02901090056005853d0ad6005426c84d11f8a51ea014cb6316b22d6c0258713115e2adc55e8ab514e6342461d8cc901aa00a459b8b5300be008406e8b508053002c4578ab519921c4c55e8c3b051e4e4455b8a731a12035455f899124a227840258b3701a200a429e80df0ff22d4c02f8beb0042270c1d482770c7a04c4093812d16ae5e6c57480c9013a039c44f85b5049207140ce8d5a81cf36644f0871304760a6ca098ccd038e1dc448385b681cb0e9c08940e1801617b453c40dd8cba0ea429740d781ae3a3a05bc0a3247e276491d404b80960212037c0f501ce01bc2b98fea80972d645b18b5b01ba1b7c05b88af156e494459b80d101be410c0688b510dbe22bc55b925101be1fdc53987131a1203542d880e101ce012c31e8277160a2d3c1d480e526b5039e29f85e11d16052c0c994c92bfd038600588af156e335c389835501c22d3c02584191cd618f42c981bd1ce609da070c00b06aa03d429f82eb0bc21ee42aa8e8b0326548c0b140d78aba192491d829b00d6035a06fc8af156e29cc3898d0901aa2ad414b8121296e0ea4560841312c6161415c40dd810a02dc4578b5b16b22d8c55b8d090e9a201455a8cc9157a30ec59b802916ad02de05b808481b7002c0ee81d328f2125a05bcb37016e2d8c5ad80d116b102de05b80d98ade17642d8856b152e15dc74586c4819b179c07040b7814a0212059c6430c8d02b60058135112502965ad8b59166e2d8c5ab88ad156e2af455a8d09187633242c4802881470bf4005409988d2337a040c56d0e52205c268860f0f4d01ee2b688170275017629f85770d8e01743cb4077879e067a036cfbd02b219245be406382fe1e1401d405f8d5e0f3c06e405d8a7e1dca005c05501e2002a02cc13f0305015e04080438752193cb85404183f62d9a01bc80d29922232014cd0923e63f74010400b80aa00a4371800a805f1554553812502ce5292015c64316f900a600580f9001222c455b80d90109009e00881388027068c0f5400b8052009c021800b002600ac179802f006e01041938b6300aa4434a498ab50796366439e404185e61e543938d5917b63e340dc8b62806f014416681c9164a2bbc5bc86491d2900be01580430052009c0098795001602ec0178b6300aa004c8868ab7156a33246cc803703924b240d58fd6806f075407e402f8e4e35645ed835b1f1a402a015c029001600ac58f8085005e00da015c02700522d8c021800b002600ac02c8b1f00261e5439380e90a320824881840b00aa014402b88b1008207240fa822301be029455b40598f2a1c9c6ac8203105e55646b283cb09be06d456d402b8016009c014802b0086031402e80130bf615541af8a6d0f2a1c9c8c888a90b02016402f8063220610840c3914501da12443c7878b066220bc0bb869104522d8a02ecadb15b234cc684805d00da443410c406d8c9259a202ec17b164500de01b8b3680af00bc5918b250c9228d201bc2a7049627a415d40298026009c02187950e4e00ac02b802905e601741ea8037064e0b1c1a09103085e02c201bc03705ea13dc3ca872704b6356410187490cf606141a381732531017600980430e4e00ac0138057005218043ca82f5216e41a417984f70016556401d878d0a4618142a6820908d242d4881837d005a1b64007972d0fee59e404d833907320e7c5b1805d04320b340908fcb24e901768868071156a3dc40e440298026010c17a802700561e5485b84f70e4e00a412d8d5917b619ec417884d2ab21d24b33818511521fdc94c85ad1bce0b743488067037a017456d8b1f0452053c0f1405d93aa34cc18884a480af1e5417a90b70e4e17c403d867321ca13ac66f86e100da061ca0140298f2a0bd439390b7234222a46049102804f004c02187950056015c02e86bf00ee009c01489f3064e3084045c3d5254900a601380130056010c02b805d07aa2fda013c0130056010c005805700ba01dc3ca86bf011602b405189f3064e00a401387f703ce0212014c0b720c9009e0518327129202dc1048a6d0682) (ReplayFast.packedGroup 6 0x342448d8b59001618f429e85830e2a40a40c0840b0dbe0d92027c0d9004a410c14b88af156e3424090813316ba2ad46648b37074e2d645b18b571422013a04bc6b7205d013e0b78fdd019a258a01fc39f007d009607c8b63004a013c4578ab50f7e06bc008404f81f22d8c012803d115e2adc684804f00fe2ad466b8b590b12035c5a8407f96722cec7108b4280f72d945c4807f16f101de5c68b6b00fe2eca015c6490055013e008800b0ade1f2a012c03d0022025c4578ab7157a29cc66b8d091b8601dc05386df009e1fdc7f5812100160e7c08f802516722cec5a180e316061b3454790f722ae1c5c8a68ae6804b002c1cf83a7169e2d645a88b0508322a3c87b9157004a019c0de8a2906564a7c1ab8ae8809f0044421804f007a02a2027c00b002200f403b88430e5e14fc03d8e7b009e3b7a03dc00b00f60042053c0790436081c3a640a180160f0c9df82091a924a0cb5a4077802214f403b40979f5e004203dc72f0f5e3b7a01cc273007101de3e5800a8093002c2a081d31fcd00f60058011007a01241ef8a8680e7002c393949c807322c455b8cd700f500d601c80350c1901ae00594790bd600b2024c00b007a1554008879f0bfa0194024806b003222c455b8cd71a1201cc39384f9293a46441658bef061200b426e807700a209cc0ac87f71dca102c03dc58d16a101de363857f0c1501ce008803d009222c455b8d090bfa01cc821891b04e62d745b18071026622c455b8ab5199225c459b83a716a62d4402f855b134a09d441c824f025101ce02480650e5e210c039827302b21fdc0df407380161e7c10b82090e5e2fbc23d845f0162019417585410afe17cc0e085f72cf2051c7f5406b80160044175803d0aaa1e7c04a85fb06ae2fbc1638035030e06b40558f8101da1c1c941863d08be0d7c23d9043052d0126005806505d615543cf85ed009200640b48dd307d601aca3c85990b46282c95a88a90f062232035c00b0bda0bac2aa879f01c21ccc1048e23220e2564383847d1f390196005820306aa01a2024c00b05ea0bac3cf80c500c900f60518011007a01e40538048807b002c10d80110f3e00f403588b1156e2ad466b8d0919921d343fb8073136e1c9c0508ee5293a102c68c95d70916091c417860480e71e7c39788431f5e50644458ab305b501ae01e821b00221e7c232819b1cb643144588ab71a1226dc3a6872717b61fdc3e287d2807b086c008879f08f20bd40e788b1156e2ad455f8d091992299c035803d00da246c821812116ba04cc59b83a716c62d5c74682470cae09d441b8e6480db002c3cf872f10863ebc10b847b2832082422f9555020e5c64249848b0b5501ae00582f505d62464032c08d06ae0b1c552403f9356002a01ec011039e22c455a8d9919922adc68482f515fe2b9c57a8af315de017c2c48a1123e6054c7fc896324162be2017c00b0be20234878979b0b5e09141fd843a802300440424027854a073200fc0970015005e00581ed0f72246400b81f5118e0fcc0e4401380160bac0f0869d059e3f348778355268a09140a290c9005a50e416c88510a960422008c01101f2004c00f803d01ca004c013801101f2007c36f807916b622cc55a8d99157a30ec6e18b5d160a2d4c5a78ae9280e113c64e8e911d99009e00880f901ca004c00f806506d200f40088079004e2d6c4598ab719ae2ad46cc8abd187634240288b510c92163c5ae8b0516a62ba49209407193a3a44039806b05ca01ea013c8b3156e2ad46cc8abd18763424008807900a22d145a38ae7167a01b45818b3b100232747489407186e039a00fc01100f22d6c4578ab71a122d745ab8b53095a1c6c095401381ca004400f802f00260044072801f005e03e403c8b3716b622cc55b8cd7156a01dc5ae8b5104e62d3c38d84a90aba30dc110858c802724c405c8012803f0394032801101f201e44578ab7157a2afc6848c3b1322299c5ad803f003e2cdc5748b5723e62d745828027169d007e0058c8d003d00fe4578abd18762adc5168d0919ae1cec07c807908f21eac064874d00ee03a459b8b510c9215742c78c37247e2d5c2c6828b16ba2c1427982e1280e00fc09140e9803e002a073c96f042503960328011001602ec03c82eb07de0d5c05a81f301bf002c1ab82eb112643c404681db051a4c4c08385ad085e337a05ad597001501ee4b784111e36039203bc05315d9009e22d9407004d00be35e8931005d01b615b8b3a80cb004407c86e300c900f6005803d03f1019600880790097410c024c2970c862d5a023cab71a1201b2014c0d5075d00460428b6316b6011c0248011166e2d7413980b48023002c0148c8d0092011c5ae88310fce00441b48b568093011c014873b0f7e012459b8b5104e6157413b8297115e0e9c1d48ab7156a34cc96e8cc90c66034c03b82bf01f60dd403289728093002c0148d85101a1ca477980118016011c4578ab51992034c55e8c3b1b8625546998029166e01845828b4f00ee0afc1d1803315d22734008809d03be0a045ab84430ede17645ce824c808f2d8c5ad800b01d6039c0258029115e2adc55e8ab519ae34244f08dc31992366403d8d85006e037c05d8b37057e2d4c5a78b510486017c227960109da0a54771803312de258c0248047138a0e9c15881c5034201c203dc8af156a332455e8c3b156e))) (q (q (ReplayFast.packedGroup 6 0x43bc0a29311048a078412c87ad0d96004c21c401f8cc2002a00ec0850016005407c904300222d645ae871505d60d240134001802a000403c8085002f2d4405d80528003002c00b800121da037a00bc00100220d2405f400180022d4400a80f90526021415b80788003002c0088001002a03e414982eb010a01e41a4808d11261b8c55281d726e6358c9df8343159a2d4c04d8a4324d62d5a000c00b002e0e3c1758521003a005403c8051041e02ec008834901f200bcaed80b1034e07d40e681c903e209c4227844d148229fc12a81b3000216ea00ec0170286005200bc017002a01e407c801f115a2adc66b8071003900be315800a803f002c00a80f9002e0bac2c3889321e2012c0de839f048a0a341b2843b07ee0844aed8045004a39840d34017802a01e400f801704ad007e0058015003e0f7c07c8045123201e402388ac804f002c01293771cc100964568d0b0241008600585030a020d9200ec027034d0056005801500220d241758033006a18a404a804300421e540398d9f004a0074017844505f60ce40c3861904da26fc0169283085a3b92017c00b0f2a367c175884d2076181404c8340804b002c3ca8d9f012a15542fd8bef06be061c055928301d900860058011069200540198035008618a40178085012a02ec5b182eb009e007401088ad156e01c44218025088a02440c380ab0c320d0c1368feb04121ebc941402580160bac81d857d09ae0cfca858024809f002c04a82eb06921e7c2aa85fb06122fbc1638445030e02ac0ba83cb01da1c1c941863d08be1e2c23d882f052636a2021c00b002a00441a48033006a18a404a8b6305d6086c021879500e6013c00e80a7137e1ed404480f321da0cf2027c00b05d60d243ca902700e602143148095232201a41848bef1a72082c22280ab02ce0e7c19082db079603b474682c30fad010e005803300220d2400a8035010a2d4c5b1862905d602e404690f111262a94122828d001a08240348adf08760d9201ac00b05d61e8403282032a9a552c81d93e102e2382404a94528067002c175801500220d24019862921b6046c9df903b1f02082486280af1a1e0282019c5e30015008600a876900fe22b455b8ab51a12010c7478b7916ca2dfc03d812f0b12084a00ac0110692013c00a862916c600845a9802f010a00445ad88ad156a33241218d99157a30ec6e18ab713c2342466b83490c5200d488e80bb0dbe2cdc5a88b05057e017c029855b052a00cc4b48beb138a266c02b8b4f089e58049af89e31dc6449c603821505ce0e9c3ba8fc90342071202bc00b0f5615542fd9191006e5274262802d0d2218e201acb5b115a2adc55a8cc90486342466b8b3716b22d442c482bf00be494414a89b2805f002c175808d21e2224c2f8892f154a091414e828d035254bc016802f0a7a06242aa833f0e0e00d47c0402180160bac09a811b078602bc2f28cff064648441f081670c3a17442ea8089048a05f424a822f0b810056042801500ae01bc5ad8b63001600441a488ad156e2af455a8c3b199200846c281e116ba452cb44402199ae342459b8b5916a62d442c4805f052a0082037c00b00ae0054107804f00220d2405d80ef00de02fe00582eb014b0fbc05a406f96b622b455a8d99157a30ec6e186df014a2e645de8b771a4a2e2422796010e26384c65382b502bd015e0058015009e0bac0088349071e015c3d680b521de07847e68c950e4a1cac0ab824504b205140ff8a7714ae00b4365903b268212449384057809e2d8c5ad801500ae2d6c10788ad157a30ec03780a5969e028c4568ab519922af461d8ab713c2342466b8a73166e2d645a8871319022a3c2c480dd1b4e008414490cd000a065c156815b28a901be03785e116ba5cf40a540158016013c5b18b5b191a005402bc8ad156e2af455a8d091876332459b805716b1005600580110692029464682eb0a4215ac0568b4f001622b455a8cc9157a370c55b86df00220d2459b8b5916a62ba415f805f2c46090c22789e316ba030c00a86911f2502b6005881305d614842f68a79053e07ec0e980ff05b20902052c00b10260bac29085d91d160a7c06d832303860b6412081fb03fe106a027c085009e2d8c05680a516a602e64568b57017e2d42052c0110c52037c05240ad8016004431482eb069202b409a847702360f0c006903b1f0202e4015c02b06460e7c14240b9815e14fc0a4928e809f0214005821b05d600441a4804f014a02d48778fcd07de1c94122814503fe070c16c8140816301c46e5404f80163234052404b818e002a01ec05317022de45b286a500b100e675c8180804b07a409b813d20890046042804f007a22c455b8d09002209cc0ac4011802200943fb8ee508160044012803d009e1c9c02d8559007100f60058025007a013c025801081531c9c02d40a7843637ec6fb404f80160094008879500e613dc016808f009e383c0058121073e0bbc4dd404f8016004401287f721ca076c4dd404b8f2a45ac33740258022013c03c8025022e012a027c025007a013c6758071a08629cc5ae8b4f16b228cc5a8404f80e2013c0129043007a00443b488af052e2adc55a864f1a1204845ae8b37074e2d3c5b181d916a501c6027800b002215bc012904300960a5c2ec863d0b520bac08e404f804a410c01e804f116201c455b8b5d14e6) (ReplayFast.packedGroup 6 0x182200bc56f0086046403e806309125a6407b8263039500260008017001203e400bc017004e00bc5a840178062024c00b802700060004024803300262d8a018c031004e00040218017115a2adc66b8d0916a248ec91f8067073e011a018c00100fa14fc0218017011615ec04f803a805f576c821800106d622b40128ab714e634244b8891b0cba196c0174011915a2adc684864900220562017c07501aa09f45da8bbd176e570413440118aba1924000836b115a0a1477b8ab7051613cc0084027804e00040188008804f00c4aed802f015a0004021801700de014405088ad004e2af42428bbc80a3576c0008043115a009c55a8bb5177a2edc66495cb120500c6055800100e202b40218017006251e4012839f008e015c04c8feb005a10ac2678552806300040218031004a06f41cf8050806322b455b8a731a123ef40188c7f175500be056802f2bb62d6400b80010086009a056d04301f202bc821802f012722b455e8ab5187633246cc8092814351e40564093800600041b58b6315d22d645a98b5b01a6023e0ca8092805f00042b78043002e00bc78e80c10e6a02841a0808f14b902be82180ab8a7a00040018043006601c408c807d00c600b41cb80570bba16ca001c001031a000a005cc790015029e11e800a814b1b2c00540a38992002a00dc01b001502863dd800a8137190400540998f7a002a04ac18f001502466c2800a811f3f14005408d9fa2002a044cf6f0015020e241800a8103020c005407f853e002a03dd16b001501e6051974880eb028c1d7407183a2002a037c607001501aeb4f800a80d3028ca614063a616002a02cd3450015015e047800a80a30c8c005404d863a002a025c3290015011e192800a80870bb4005403d8766002a015c3b5001500860ed800a803f0784005401786aa002a001c08516c6000400b8003003e002c3ca872705da0d5c36990271042011c370401f8016005c00187270f2a5274010800105da010c05388210da5000e0058003003e008400082ed002e010c05d835707de1b4c4978821007a11dc09a93bf21b6022c19195f503620f2c1cf90e100562b64684923f16a100ae02996c28007007c010801700160004176804301760fbc3698821000600f4878839f009a2ab2001c00b06ae00041768003026a00aa00fc00b0042000417680170086012c3938795293a01448728ee5014e076c00f86c70a8259c402281510eda1aca028c00b101a26fc1da810b01120bbc4fc404b802e012c00588ad156a332455e8c3b00021b4c040804f80020dac03a8b5a8097012c01080bb16a63a345a7805916b5012e05980168087002c1b080a480531b1c0224021802e000400583ef23221b4a00bc0170109007e005856b0a7a5e6a00bc0210086007c014801700160d5c00082ed011a17c444990f1154a27c414e839f261651e42d791cf0a12412c0274029803e0084021800101ea01444568ab714e6335c00a86b71712349404b858d0c7a011200ac8ad156e342453986df0002005431e80452086048409980350cb62d64051800106d6302c14383ae802b22b455b8d09002a0002010c0210086000400b800b112643c414e83b500d5008600080210086012c5b188ad156e34240008029002b0a1448d839f00fa00742bd8541002900a64568ab714e61b7c000863d008a410c0128133006a196c5ac80a320860094aed88ad156e29cc684800106d600a2025c04b0015011600e85410579010e05d804303e6007c022805680bf056448d87f70195015e005808d00020bb41ab889321e22a944f8839f03520a140128adf0c7a1fdc82185ad239e412a021c00b00ae22b455b8a731a122d8c00082ed06ae010a02bc01f00a3002c046800105da0d5c8788aa5073e0074027d043004901165b18045009e005a025c79f012a012a027c00b000243c41cf930b0bd6013631e828480972fbc023c3d50359011600583570002008417688ad156e29cc68480438082246c78693792b9101060008013003a150201cc15d16ad0086005808d0a7a17d450285ab0bba179c213802d2d3e075c2f78462803f0214005801f0176000417680210a42010401c8053171100e6005800105da148405d838f007200f2020c0410043010c10d801f017607cc005800100720bb42c3889321e2012c1cf930b004a008445682850fee2af43218235187620bc86e40438016007c48c8016803f007c042404181de002a01acb7f03220602019c00b05da074403e801d0d8e15042fc806309a23fc200fc00b00020bb400f85210dbe083c07a80ef115a2adc5398033007200d404b403980160d843d0900b2a96025419c40358146410c01288ad156e342448d8133157a30ec53995db2c0a00e40db8e6101aa38642c2974916e22dbc0cc92408067002c0e8807d005e1e4c087401d801601f400e401f80160d84000801f16c600cc005800105da22b455b8d0912365724b1181a4806700040098541005f002c0e982f88027000403e857b0026005200fc00b011a161c87890f5261604642f385ad02a210ac2f7401d84d623ec39b930b10221eda00ac00b000201f469683cb07aa0ab401d86910099004e00588ad156e3424000839f26160a1426a88110c7a0c3a008ccd71a1202da000c00b00220d2400a80010c5200740f08fcd21de09640a281c30532010400f800b1f9a)) (q (ReplayFast.packedGroup 5 0x40218063005a015c02581bd00062ba45828b4f013a325c5ab81ef28f201fc3c789a1094216b2004c007000a002400280010f2a1c9c02180a90a820084104807b1cb631dc00d878d00563e341cb400982d60002003c00d16c6002c00388af156a00140048011006e00e2003c00b000a001c2c1800500020044021853f0da223fc39581570bde59e404089bf002a026c02685c309121a2a00ac083014a37c40a84013803e1eb40538ff7137e015c035400b801600365b188af156a332455e8c3b009d002e5a8800b000a1ca440688af156a3bcc004c0050122000c0008b6316b62c145748b53169e018422780091d1a426a005c005000f2034000872901a23c748628bfb001a002c003930e802322bc55b8d0919ae00041b586490aba48fc0298297233e30dc2798068800b00140424009805200f4021807d031600a2002c00f002200244568ab71a12246c13980112086002401288ad156e342448d813314e600041b58015000a1b7c01a865b002500160089043001200944568ab71a12246c0998a7312e200041b581a52b92001438a80bd1d6601d200ac0112086002401288ad156e342448d8a7312e2083c0028017002a025a002c1332086069414195c9266a1c541438eb312c601e450a8005032e0aaa004c0112086000c000836b003218a44578297156e29cc6848121026600243268013960a2d640098b5c801300448218003003218a414b863d0012000429e805b24ca022439885ef010d006600487a10022410c01f8024802f019400440118022009c00e8009002222b455b8d0900021cbc4218d370052086c103815900820a0a008c0010012210c0018017003a006431488af156e2ad46848023005e010c008872f23aa033c72e402f8e5e210c69b94790bda03841f587d88047005c000804300221efc3b4821b00da01dc321805e803b3ebc0044017800202ac00b401b82221e7ca5e83671c9e117c2f74013817a01d2008c72f0ade49948ea40098012003e0c680008013003c00480030c522d644598ab714e63424aed904300020dac14b802501aa3acc0998074801f003c00d8013000600041b588ad00222af455a8aed17122dfc75c8b8116f230ec6648d992882023a009c00100fa004c02280230d8d004e000801d0a82004a00dc00f0036009e0088b508037000403e801b00ba008e01e82632d31006e29f801396c6004c007c001001e00240498017808614f408c807d00c65a644f8801a801f00042b78017001e176403f856f0002000c02191bb0146407404a400f8012086c00080170ade000c02191bb018240740119679001e04347f580a32992083444482310a52) (q (ReplayFast.packedGroup 2 0x402180030c52007c02c80b5012243245ae83cb0eb500260038005000600040098628800f001c004801116a1001e00488af000a001c69982f50e4e000c00080430f2a004c27b807300c600b402b804b037a002c57f8b1b16ee325c0f784990f1e55647c6810280171e5403984f705ea42dc00080130e4e) (ReplayFast.packedGroup 1 0x2a800f010a001400180010086001c1a48009011a18a2004c009000e2d8c5ad80050692))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458312 : (runProg 6 (evenMask 217) (s2458312,get4 s2458312 0) p2458312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h64 h91 h96 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2458312 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,Z3641,Z931,Z931⟩,(R u65 Z1681 65),Z2270⟩,⟨⟨Z451,(R u120 Z2902 120),Z451,Z451⟩,⟨(R u6 Z1069 6),Z3787,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1820 u44 44) u52 52),Z2372⟩,⟨⟨Z607,Z3211,Z607,Z607⟩,⟨Z1274,Z4032,Z1274,Z1274⟩,(R u70 Z1944 70),Z2473⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3415,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,⟨Z1453,Z4117,Z1453,Z1453⟩,Z2112,Z2630⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2791 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3674,Z978,Z978⟩,(R Z1717 u2 2),Z2306⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u70 Z1103 70),Z3824,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1839,Z2392⟩,⟨⟨(R u6 Z635 6),(R (R Z3260 u123 123) u125 125),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1312,Z4051,Z1312,Z1312⟩,(R u7 Z1977 7),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z808 1),Z3470,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1486,Z4135,Z1486,Z1486⟩,Z2158,(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z2830 u56 56),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z999,Z3718,Z999,Z999⟩,(R Z1745 u66 66),Z2331⟩,⟨⟨Z533,(R (R Z3100 u122 122) u123 123),Z533,Z533⟩,⟨(R u71 Z1148 71),Z3864,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1875 u5 5),Z2416⟩,⟨⟨(R u70 Z673 70),Z3319,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4082,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R (R Z2034 u8 8) u56 56),Z2551⟩,⟨⟨Z849,Z3517,Z849,Z849⟩,⟨(R Z1528 u96 96),Z4155,(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2198,Z2701⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2850,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1037,Z3758,Z1037,Z1037⟩,Z1777,Z2352⟩,⟨⟨Z567,(R (R Z3179 u58 58) u64 64),Z567,Z567⟩,⟨(R u57 Z1225 57),Z3886,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1905,Z2437⟩,⟨⟨(R u7 Z706 7),Z3353,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1415,(R (R Z4100 u32 32) u96 96),Z1415,Z1415⟩,(R u57 Z2074 57),(R Z2589 u122 122)⟩,⟨⟨Z886,Z3591,Z886,Z886⟩,(R Z1584 u96 96),Z2254,Z2733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2776 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z939 91),Z3651,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1687,Z2274⟩,⟨⟨Z459,(R u120 Z2906 120),Z459,Z459⟩,⟨(R u6 Z1076 6),Z3803,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1825 u44 44) u52 52),Z2378⟩,⟨⟨Z613,(R (R Z3232 u59 59) u64 64),Z613,Z613⟩,⟨Z1281,Z4037,Z1281,Z1281⟩,(R u70 Z1950 70),Z2484⟩,⟨⟨Z778,Z3425,Z778,Z778⟩,⟨Z1459,Z4122,Z1459,Z1459⟩,Z2126,Z2639⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2796,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z3696,Z982,Z982⟩,Z1722,Z2313⟩,⟨⟨Z504,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z504,Z504⟩,⟨(R u7 Z1118 7),Z3835,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1847,Z2396⟩,⟨⟨(R u6 Z644 6),(R u120 Z3292 120),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1320 u122 122),Z4055,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1993 71),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z821 65),Z3488,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1491,Z4140,Z1491,Z1491⟩,(R Z2166 u122 122),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u120 Z2836 120),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1003,Z3733,Z1003,Z1003⟩,Z1749,Z2335⟩,⟨⟨(R Z550 u44 44),(R u57 Z3106 57),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1155 71),Z3874,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,Z2421⟩,⟨⟨(R u70 Z679 70),Z3323,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1375,Z4087,Z1375,Z1375⟩,(R u120 Z2040 120),(R Z2566 u58 58)⟩,⟨⟨Z860,Z3545,Z860,Z860⟩,⟨(R Z1533 u96 96),Z4160,(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2209,Z2707⟩⟩,⟨⟨⟨Z424,(R u120 Z2888 120),Z424,Z424⟩,⟨Z1045,Z3763,Z1045,Z1045⟩,Z1784,Z2358⟩,⟨⟨Z574,(R Z3183 u58 58),Z574,Z574⟩,⟨(R Z1237 u27 27),(R (R Z4019 u32 32) u96 96),(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1915 6),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3376,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1427 u96 96),Z4104,(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R u57 Z2081 57),Z2594⟩,⟨⟨(R Z895 u66 66),Z3602,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u1 Z1649 1),Z2258,Z2742⟩⟩⟩,⟨⟨⟨⟨Z161,(R u120 Z2782 120),Z161,Z161⟩,⟨Z953,Z3656,Z953,Z953⟩,Z1698,Z2283⟩,⟨⟨(R Z468 u66 66),(R u120 Z2910 120),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1089 70),Z3811,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1829,Z2382⟩,⟨⟨Z622,(R (R Z3236 u59 59) u64 64),Z622,Z622⟩,⟨(R Z1293 u58 58),Z4041,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1962 7),Z2488⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3437,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,⟨Z1466,Z4126,Z1466,Z1466⟩,(R (R Z2141 u44 44) u58 58),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2817,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z988,Z3703,Z988,Z988⟩,Z1730,(R Z2323 u125 125)⟩,⟨⟨(R u91 Z512 91),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u7 Z1126 7),Z3841,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1851,Z2404⟩,⟨⟨(R u6 Z651 6),(R u120 Z3298 120),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1353 91),Z4060,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u71 Z2000 71),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z830 65),Z3500,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1505 u32 32),Z4145,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2170,Z2688⟩⟩,⟨⟨⟨Z391,(R u120 Z2840 120),Z391,Z391⟩,⟨Z1022,Z3742,Z1022,Z1022⟩,Z1760,Z2340⟩,⟨⟨Z554,(R u57 Z3116 57),Z554,Z554⟩,⟨(R (R (R Z1187 u8 8) u32 32) u56 56),Z3878,(R (R (R Z1187 u8 8) u32 32) u56 56),(R (R (R Z1187 u8 8) u32 32) u56 56)⟩,Z1886,Z2427⟩,⟨⟨(R u7 Z691 7),Z3331,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1395,(R (R Z4091 u32 32) u96 96),Z1395,Z1395⟩,(R u120 Z2049 120),Z2571⟩,⟨⟨Z872,Z3563,Z872,Z872⟩,⟨(R (R Z1555 u27 27) u32 32),Z4167,(R (R Z1555 u27 27) u32 32),(R (R Z1555 u27 27) u32 32)⟩,(R Z2219 u123 123),Z2721⟩⟩,⟨⟨⟨Z433,(R u120 Z2892 120),Z433,Z433⟩,⟨(R Z1054 u69 69),Z3775,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1795 u67 67),Z2362⟩,⟨⟨Z578,Z3200,Z578,Z578⟩,⟨(R u121 Z1252 121),Z4023,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1923 6),Z2462⟩,⟨⟨(R u71 Z729 71),Z3384,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1431,Z4108,Z1431,Z1431⟩,(R u121 Z2096 121),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z902,Z3611,Z902,Z902⟩,(R u1 Z1656 1),Z2262,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2786,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z973 u52 52),Z3665,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1707,Z2301⟩,⟨⟨(R Z473 u66 66),(R u57 Z2925 57),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1097 70),Z3818,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1834,Z2386⟩,⟨⟨(R Z630 u69 69),Z3247,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1303,Z4046,Z1303,Z1303⟩,(R u7 Z1971 7),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z800 1),Z3445,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1478 u125 125),Z4131,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2148,Z2676⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2821,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z993,Z3712,Z993,Z993⟩,(R Z1741 u66 66),(R Z2327 u125 125)⟩,⟨⟨(R Z522 u67 67),Z3096,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1139 71),Z3860,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1863,Z2412⟩,⟨⟨(R u70 Z664 70),(R u120 Z3307 120),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1360 91),Z4078,(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z2005,Z2537⟩,⟨⟨(R u65 Z837 65),Z3509,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1516,Z4150,Z1516,Z1516⟩,(R (R Z2193 u44 44) u59 59),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2845,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1031,Z3749,Z1031,Z1031⟩,(R Z1772 u3 3),Z2345⟩,⟨⟨Z559,(R u57 Z3123 57),Z559,Z559⟩,⟨(R u120 Z1202 120),Z3882,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1895,Z2432⟩,⟨⟨(R u7 Z700 7),Z3339,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u91 Z1405 91),(R (R Z4095 u32 32) u96 96),(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2064,Z2580⟩,⟨⟨Z878,Z3569,Z878,Z878⟩,Z1575,Z2250,Z2725⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u120 Z2897 120),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1060 6),Z3782,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1799,Z2367⟩,⟨⟨Z596,(R (R Z3207 u122 122) u125 125),Z596,Z596⟩,⟨(R u121 Z1260 121),Z4027,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1935 70),Z2467⟩,⟨⟨Z739,Z3390,Z739,Z739⟩,⟨Z1440,Z4113,Z1440,Z1440⟩,(R u121 Z2104 121),(R Z2620 u59 59)⟩,⟨⟨Z925,Z3632,Z925,Z925⟩,(R u65 Z1673 65),Z2266,Z2758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2770,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z933 91),Z3642,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1682 65),Z2271⟩,⟨⟨Z453,(R u120 Z2903 120),Z453,Z453⟩,⟨(R u6 Z1071 6),Z3789,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1821 u44 44),Z2374⟩,⟨⟨Z609,Z3225,Z609,Z609⟩,⟨Z1275,Z4034,Z1275,Z1275⟩,(R u70 Z1946 70),Z2475⟩,⟨⟨Z766,Z3417,Z766,Z766⟩,⟨Z1454,Z4118,Z1454,Z1454⟩,Z2117,Z2632⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2792 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z3675,Z979,Z979⟩,(R Z1718 u2 2),Z2307⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u121 Z2942 121),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1105,Z3825,Z1105,Z1105⟩,Z1841,Z2393⟩,⟨⟨(R u6 Z638 6),(R Z3261 u125 125),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1317 u122 122),Z4052,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1978 7),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z809 1),Z3472,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1487,Z4137,Z1487,Z1487⟩,Z2161,Z2681⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u120 Z2833 120),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1000,Z3719,Z1000,Z1000⟩,Z1746,Z2332⟩,⟨⟨Z535,(R (R Z3101 u122 122) u123 123),Z535,Z535⟩,⟨(R u71 Z1150 71),Z3866,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1876 u5 5),Z2418⟩,⟨⟨(R u70 Z674 70),Z3320,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4083,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R (R Z2035 u8 8) u56 56),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z854,Z3519,Z854,Z854⟩,⟨(R Z1529 u96 96),Z4156,(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2200,Z2703⟩⟩,⟨⟨⟨(R u65 Z412 65),Z2858,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1039,Z3759,Z1039,Z1039⟩,Z1778,Z2353⟩,⟨⟨Z568,(R (R Z3180 u58 58) u64 64),Z568,Z568⟩,⟨(R u57 Z1226 57),Z4015,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1909 6),Z2439⟩,⟨⟨(R u71 Z714 71),Z3372,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1416,(R (R Z4101 u32 32) u96 96),Z1416,Z1416⟩,(R u57 Z2076 57),(R Z2591 u122 122)⟩,⟨⟨Z889,Z3593,Z889,Z889⟩,Z1640,Z2255,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2777 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z942 91),Z3652,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1693,Z2275⟩,⟨⟨Z460,(R u120 Z2907 120),Z460,Z460⟩,⟨(R u6 Z1077 6),Z3805,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1826,Z2379⟩,⟨⟨Z616,(R (R Z3233 u59 59) u64 64),Z616,Z616⟩,⟨Z1286,Z4038,Z1286,Z1286⟩,(R u70 Z1951 70),Z2485⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3427,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,⟨Z1460,Z4123,Z1460,Z1460⟩,Z2135,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2797,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z984,Z3697,Z984,Z984⟩,Z1724,Z2315⟩,⟨⟨(R u91 Z506 91),Z3052,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u7 Z1120 7),Z3837,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1848,Z2398⟩,⟨⟨(R u6 Z647 6),Z3293,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1321 u122 122),Z4056,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1994 71),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z824 65),Z3491,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1499,Z4141,Z1499,Z1499⟩,(R Z2167 u122 122),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u120 Z2837 120),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1004,Z3735,Z1004,Z1004⟩,Z1751,Z2336⟩,⟨⟨(R Z551 u44 44),(R u57 Z3110 57),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1156 71),Z3875,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,Z2422⟩,⟨⟨Z682,Z3325,Z682,Z682⟩,⟨Z1389,Z4088,Z1389,Z1389⟩,(R u120 Z2043 120),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z863,Z3546,Z863,Z863⟩,⟨Z1534,Z4161,Z1534,Z1534⟩,Z2211,Z2712⟩⟩,⟨⟨⟨Z425,(R u120 Z2889 120),Z425,Z425⟩,⟨Z1048,Z3767,Z1048,Z1048⟩,Z1786,Z2359⟩,⟨⟨Z575,(R (R Z3184 u58 58) u64 64),Z575,Z575⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4020,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1918 6),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z723 71),Z3378,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1428,Z4105,Z1428,Z1428⟩,(R u57 Z2083 57),Z2606⟩,⟨⟨(R Z896 u66 66),Z3603,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1650 1),Z2259,Z2745⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u120 Z2783 120),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z954,Z3658,Z954,Z954⟩,Z1701,Z2297⟩,⟨⟨(R Z469 u66 66),(R u120 Z2911 120),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1091 70),Z3813,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1830,Z2383⟩,⟨⟨Z625,(R Z3237 u59 59),Z625,Z625⟩,⟨(R Z1294 u58 58),Z4042,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1965 7),(R u57 Z2490 57)⟩,⟨⟨Z792,Z3439,Z792,Z792⟩,⟨Z1468,Z4127,Z1468,Z1468⟩,(R (R Z2143 u44 44) u58 58),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2818,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z989,Z3707,Z989,Z989⟩,Z1731,Z2324⟩,⟨⟨Z513,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z513,Z513⟩,⟨(R u7 Z1127 7),Z3854,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1852,Z2409⟩,⟨⟨(R u6 Z653 6),(R u120 Z3301 120),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u91 Z1354 91),Z4061,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u71 Z2002 71),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z832 65),Z3501,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1512,Z4146,Z1512,Z1512⟩,Z2181,Z2689⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u120 Z2841 120),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1025 u5 5),Z3743,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1763,Z2341⟩,⟨⟨Z555,(R u57 Z3117 57),Z555,Z555⟩,⟨Z1190,Z3879,Z1190,Z1190⟩,Z1889,Z2429⟩,⟨⟨(R u7 Z694 7),Z3333,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1400 u27 27) u32 32),(R (R Z4092 u32 32) u96 96),(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,(R u120 Z2051 120),Z2573⟩,⟨⟨Z873,Z3564,Z873,Z873⟩,(R u91 Z1571 91),(R Z2220 u123 123),Z2722⟩⟩,⟨⟨⟨Z434,(R u120 Z2893 120),Z434,Z434⟩,⟨(R Z1055 u69 69),Z3776,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1796 u67 67),Z2363⟩,⟨⟨Z579,Z3204,Z579,Z579⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4024,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u6 Z1924 6),Z2463⟩,⟨⟨(R u71 Z730 71),Z3385,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1433,Z4110,Z1433,Z1433⟩,(R u121 Z2098 121),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z905,Z3613,Z905,Z905⟩,(R u1 Z1659 1),Z2263,(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2787,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z975 u52 52),Z3666,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1710,Z2302⟩,⟨⟨Z474,(R u57 Z2926 57),Z474,Z474⟩,⟨(R u70 Z1099 70),Z3820,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1835,Z2388⟩,⟨⟨(R Z631 u69 69),Z3257,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1306,Z4047,Z1306,Z1306⟩,(R u7 Z1973 7),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z802 1),Z3446,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1479 u125 125),Z4132,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2150,Z2677⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2823,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z994,Z3713,Z994,Z994⟩,(R Z1742 u66 66),(R Z2328 u125 125)⟩,⟨⟨Z527,Z3097,Z527,Z527⟩,⟨(R u71 Z1142 71),Z3861,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1866,Z2413⟩,⟨⟨(R u70 Z667 70),(R Z3313 u96 96),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1362 91),Z4079,(R u91 Z1362 91),(R u91 Z1362 91)⟩,Z2011,Z2541⟩,⟨⟨Z840,Z3510,Z840,Z840⟩,⟨Z1517,Z4151,Z1517,Z1517⟩,(R (R Z2194 u44 44) u59 59),Z2693⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2846,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1032,Z3754,Z1032,Z1032⟩,Z1773,Z2346⟩,⟨⟨Z560,(R u57 Z3124 57),Z560,Z560⟩,⟨(R (R Z1210 u72 72) u96 96),Z3883,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R Z1900 u69 69),Z2433⟩,⟨⟨(R u7 Z701 7),Z3341,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1409 91),(R (R Z4096 u32 32) u96 96),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u57 Z2067 57),Z2583⟩,⟨⟨Z880,Z3570,Z880,Z880⟩,Z1576,Z2251,Z2726⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u120 Z2899 120),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1063 6),Z3783,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1800,Z2368⟩,⟨⟨Z599,(R Z3208 u125 125),Z599,Z599⟩,⟨(R u121 Z1261 121),Z4029,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1938 70),Z2469⟩,⟨⟨Z746,Z3403,Z746,Z746⟩,⟨Z1450,Z4114,Z1450,Z1450⟩,(R u121 Z2106 121),Z2623⟩,⟨⟨(R u91 Z926 91),Z3633,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1675 65),Z2267,Z2759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2771,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z935 91),Z3644,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1684 65),Z2272⟩,⟨⟨Z454,(R u120 Z2904 120),Z454,Z454⟩,⟨(R u6 Z1073 6),Z3792,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1823 u44 44) u52 52),Z2376⟩,⟨⟨Z610,Z3227,Z610,Z610⟩,⟨Z1277,(R (R Z4035 u32 32) u96 96),Z1277,Z1277⟩,(R u70 Z1947 70),Z2482⟩,⟨⟨Z769,Z3422,Z769,Z769⟩,⟨Z1456,Z4120,Z1456,Z1456⟩,Z2122,Z2633⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u120 Z2793 120),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z980,Z3689,Z980,Z980⟩,Z1720,Z2309⟩,⟨⟨Z501,(R u121 Z2943 121),Z501,Z501⟩,⟨Z1110,Z3830,Z1110,Z1110⟩,Z1843,Z2394⟩,⟨⟨(R u6 Z641 6),(R (R Z3263 u123 123) u125 125),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1318 u122 122),Z4053,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1988 71),Z2511⟩,⟨⟨(R u1 Z811 1),Z3475,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1488,Z4138,Z1488,Z1488⟩,(R Z2164 u122 122),Z2682⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u120 Z2834 120),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1001,Z3721,Z1001,Z1001⟩,Z1747,Z2333⟩,⟨⟨Z538,(R (R Z3102 u122 122) u123 123),Z538,Z538⟩,⟨(R u71 Z1152 71),Z3868,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1878 u5 5),Z2419⟩,⟨⟨(R u70 Z676 70),Z3321,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4084,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R (R Z2036 u8 8) u56 56),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z856,Z3524,Z856,Z856⟩,⟨(R Z1530 u96 96),Z4157,(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2201,Z2704⟩⟩,⟨⟨⟨Z417,(R u120 Z2886 120),Z417,Z417⟩,⟨Z1041,Z3760,Z1041,Z1041⟩,Z1780,Z2356⟩,⟨⟨Z569,(R (R Z3181 u58 58) u64 64),Z569,Z569⟩,⟨(R u57 Z1234 57),Z4016,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1912 6),Z2450⟩,⟨⟨(R u71 Z717 71),Z3373,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1417,Z4102,Z1417,Z1417⟩,(R u57 Z2078 57),(R Z2592 u122 122)⟩,⟨⟨(R Z892 u66 66),Z3595,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u1 Z1644 1),Z2256,Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2780 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z947 u67 67),Z3653,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1695,Z2276⟩,⟨⟨Z463,(R u120 Z2908 120),Z463,Z463⟩,⟨Z1079,Z3806,Z1079,Z1079⟩,Z1827,Z2380⟩,⟨⟨Z618,(R (R Z3234 u59 59) u64 64),Z618,Z618⟩,⟨(R Z1291 u58 58),Z4039,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1952,Z2486⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3433,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,⟨Z1462,Z4124,Z1462,Z1462⟩,(R (R Z2138 u44 44) u58 58),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2804,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z986,Z3699,Z986,Z986⟩,Z1725,Z2317⟩,⟨⟨Z507,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z507,Z507⟩,⟨(R u7 Z1122 7),Z3839,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1849,Z2399⟩,⟨⟨(R u6 Z648 6),(R u120 Z3295 120),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1350 91),Z4057,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u71 Z1997 71),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z826 65),Z3495,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1500,Z4142,Z1500,Z1500⟩,(R Z2168 u122 122),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u120 Z2838 120),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1013,Z3737,Z1013,Z1013⟩,Z1752,Z2337⟩,⟨⟨(R Z552 u44 44),(R u57 Z3111 57),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1158,Z3876,Z1158,Z1158⟩,Z1883,Z2424⟩,⟨⟨Z686,Z3327,Z686,Z686⟩,⟨Z1390,Z4089,Z1390,Z1390⟩,(R u120 Z2045 120),Z2568⟩,⟨⟨(R Z866 u2 2),Z3550,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1549,Z4165,Z1549,Z1549⟩,Z2214,Z2713⟩⟩,⟨⟨⟨Z428,(R u120 Z2890 120),Z428,Z428⟩,⟨(R Z1051 u69 69),Z3769,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1789,Z2360⟩,⟨⟨Z576,Z3198,Z576,Z576⟩,⟨(R u121 Z1249 121),Z4021,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1920 6),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3380,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1429,Z4106,Z1429,Z1429⟩,Z2086,Z2607⟩,⟨⟨(R Z897 u66 66),Z3606,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u1 Z1653 1),Z2260,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2784,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z959,Z3661,Z959,Z959⟩,Z1704,Z2299⟩,⟨⟨(R Z471 u66 66),(R u57 Z2923 57),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u70 Z1093 70),Z3816,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1832,Z2384⟩,⟨⟨(R Z627 u69 69),Z3245,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1295 u58 58),Z4043,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1967 7),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z795 1),Z3441,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1476 u125 125),Z4129,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2144,(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2819,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z990,Z3708,Z990,Z990⟩,Z1733,(R Z2325 u125 125)⟩,⟨⟨(R u91 Z516 91),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u7 Z1129 7),Z3858,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1858,Z2410⟩,⟨⟨Z656,Z3302,Z656,Z656⟩,⟨(R u91 Z1356 91),Z4062,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u71 Z2003 71),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z834 65),Z3505,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1513,Z4147,Z1513,Z1513⟩,Z2185,(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2843,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1027 u5 5),Z3746,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1768 u3 3),Z2342⟩,⟨⟨Z556,(R u57 Z3118 57),Z556,Z556⟩,⟨(R u120 Z1193 120),Z3880,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1890,Z2430⟩,⟨⟨(R u7 Z695 7),Z3335,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u91 Z1403 91),(R (R Z4093 u32 32) u96 96),(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u120 Z2054 120),Z2577⟩,⟨⟨Z875,Z3566,Z875,Z875⟩,(R u91 Z1572 91),(R Z2221 u123 123),Z2723⟩⟩,⟨⟨⟨Z437,(R u120 Z2894 120),Z437,Z437⟩,⟨(R Z1056 u69 69),Z3778,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1797 u67 67),Z2365⟩,⟨⟨Z580,(R (R Z3205 u122 122) u125 125),Z580,Z580⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4025,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u6 Z1925 6),Z2464⟩,⟨⟨(R u71 Z732 71),Z3386,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1434,Z4111,Z1434,Z1434⟩,(R u121 Z2100 121),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3620,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1661,Z2264,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2788,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z976 u52 52),Z3668,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1715 u2 2),Z2303⟩,⟨⟨Z478,(R u57 Z2927 57),Z478,Z478⟩,⟨(R u70 Z1100 70),Z3821,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1836,Z2389⟩,⟨⟨(R Z632 u69 69),(R (R Z3258 u123 123) u125 125),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1307,Z4049,Z1307,Z1307⟩,(R u7 Z1974 7),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z804 1),Z3454,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1480 u125 125),Z4133,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2154,(R u120 Z2678 120)⟩⟩,⟨⟨⟨Z368,Z2824,Z368,Z368⟩,⟨Z995,Z3715,Z995,Z995⟩,(R Z1743 u66 66),Z2329⟩,⟨⟨Z528,Z3098,Z528,Z528⟩,⟨(R u71 Z1144 71),Z3862,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1869,Z2414⟩,⟨⟨(R u70 Z668 70),Z3317,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1365 91),Z4080,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2016,Z2547⟩,⟨⟨Z845,Z3512,Z845,Z845⟩,⟨Z1525,Z4152,Z1525,Z1525⟩,(R (R Z2195 u44 44) u59 59),Z2697⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2847,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1034,Z3756,Z1034,Z1034⟩,Z1774,Z2348⟩,⟨⟨Z563,Z3158,Z563,Z563⟩,⟨Z1216,Z3884,Z1216,Z1216⟩,(R Z1901 u69 69),Z2434⟩,⟨⟨(R u7 Z703 7),Z3351,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u91 Z1410 91),(R (R Z4097 u32 32) u96 96),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u57 Z2070 57),Z2586⟩,⟨⟨Z882,Z3583,Z882,Z882⟩,(R u91 Z1578 91),Z2252,Z2730⟩⟩,⟨⟨⟨Z448,(R u120 Z2900 120),Z448,Z448⟩,⟨(R u6 Z1065 6),Z3784,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1803,Z2369⟩,⟨⟨(R Z601 u5 5),(R (R Z3209 u122 122) u125 125),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1269,Z4030,Z1269,Z1269⟩,(R u70 Z1940 70),Z2471⟩,⟨⟨Z752,Z3412,Z752,Z752⟩,⟨Z1451,Z4115,Z1451,Z1451⟩,(R u121 Z2107 121),Z2624⟩,⟨⟨Z928,Z3635,Z928,Z928⟩,(R u65 Z1676 65),Z2268,Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2775 u56 56),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z937,Z3645,Z937,Z937⟩,(R u65 Z1685 65),Z2273⟩,⟨⟨Z457,(R u120 Z2905 120),Z457,Z457⟩,⟨(R u6 Z1074 6),Z3801,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1824 u44 44) u52 52),Z2377⟩,⟨⟨Z612,Z3231,Z612,Z612⟩,⟨Z1280,Z4036,Z1280,Z1280⟩,(R u70 Z1949 70),Z2483⟩,⟨⟨Z772,Z3424,Z772,Z772⟩,⟨Z1457,Z4121,Z1457,Z1457⟩,Z2124,Z2636⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2794 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z3690,Z981,Z981⟩,Z1721,Z2311⟩,⟨⟨(R u91 Z503 91),(R u121 Z2944 121),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u7 Z1116 7),Z3833,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1846,Z2395⟩,⟨⟨(R u6 Z642 6),Z3291,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1319 u122 122),Z4054,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1991 71),(R u121 Z2516 121)⟩,⟨⟨Z814,Z3477,Z814,Z814⟩,⟨Z1490,Z4139,Z1490,Z1490⟩,Z2165,Z2683⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u120 Z2835 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1002,Z3722,Z1002,Z1002⟩,Z1748,Z2334⟩,⟨⟨Z548,(R Z3104 u122 122),Z548,Z548⟩,⟨(R u71 Z1153 71),Z3873,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1879,Z2420⟩,⟨⟨(R u70 Z677 70),Z3322,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4085,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,Z2038,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z858,Z3534,Z858,Z858⟩,⟨(R Z1531 u96 96),Z4159,(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2203,Z2706⟩⟩,⟨⟨⟨Z421,(R u120 Z2887 120),Z421,Z421⟩,⟨Z1043,Z3762,Z1043,Z1043⟩,Z1783,Z2357⟩,⟨⟨Z570,(R Z3182 u64 64),Z570,Z570⟩,⟨(R u57 Z1235 57),Z4018,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1914 6),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3375,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1421,Z4103,Z1421,Z1421⟩,(R u57 Z2080 57),(R Z2593 u122 122)⟩,⟨⟨(R Z894 u66 66),Z3596,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1647 1),Z2257,Z2739⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u120 Z2781 120),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z951,Z3654,Z951,Z951⟩,Z1696,Z2278⟩,⟨⟨Z466,(R u120 Z2909 120),Z466,Z466⟩,⟨(R u70 Z1086 70),Z3810,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1828,Z2381⟩,⟨⟨Z619,(R Z3235 u64 64),Z619,Z619⟩,⟨(R Z1292 u58 58),Z4040,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1958,Z2487⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3434,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,⟨Z1465,Z4125,Z1465,Z1465⟩,(R (R Z2140 u44 44) u58 58),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2806,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z987,Z3701,Z987,Z987⟩,Z1727,Z2320⟩,⟨⟨(R u91 Z510 91),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u7 Z1124 7),Z3840,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1850,Z2401⟩,⟨⟨(R u6 Z650 6),Z3296,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1351 91),Z4058,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u71 Z1999 71),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z828 65),Z3498,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1502 u32 32),Z4144,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R Z2169 u122 122),Z2687⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u120 Z2839 120),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1019,Z3739,Z1019,Z1019⟩,Z1754,Z2339⟩,⟨⟨(R Z553 u44 44),(R u57 Z3112 57),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1164,Z3877,Z1164,Z1164⟩,Z1884,Z2425⟩,⟨⟨(R u7 Z688 7),Z3328,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1391,(R (R Z4090 u32 32) u96 96),Z1391,Z1391⟩,Z2048,Z2570⟩,⟨⟨(R Z868 u2 2),Z3559,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1550,Z4166,Z1550,Z1550⟩,(R Z2217 u123 123),Z2719⟩⟩,⟨⟨⟨Z431,(R u120 Z2891 120),Z431,Z431⟩,⟨(R Z1053 u69 69),Z3773,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1794 u67 67),Z2361⟩,⟨⟨Z577,Z3199,Z577,Z577⟩,⟨(R u121 Z1251 121),Z4022,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1921 6),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3382,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1430,Z4107,Z1430,Z1430⟩,(R u121 Z2093 121),Z2613⟩,⟨⟨Z898,Z3610,Z898,Z898⟩,(R u1 Z1655 1),Z2261,(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z187,Z2785,Z187,Z187⟩,⟨Z972,Z3663,Z972,Z972⟩,Z1705,Z2300⟩,⟨⟨(R Z472 u66 66),(R u57 Z2924 57),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1095 70),Z3817,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1833,Z2385⟩,⟨⟨(R Z628 u69 69),Z3246,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1301,Z4045,Z1301,Z1301⟩,(R u7 Z1968 7),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z798 1),Z3443,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1477 u125 125),Z4130,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2147,Z2675⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2820,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z3710,Z992,Z992⟩,Z1736,(R Z2326 u125 125)⟩,⟨⟨(R u91 Z519 91),Z3095,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u7 Z1130 7),Z3859,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1860,Z2411⟩,⟨⟨(R u70 Z661 70),(R u120 Z3304 120),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1359 91),(R (R Z4077 u32 32) u96 96),(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u71 Z2004 71),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z835 65),Z3506,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1514,Z4148,Z1514,Z1514⟩,(R (R Z2191 u44 44) u59 59),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2844,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1028 u5 5),Z3747,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1769 u3 3),Z2343⟩,⟨⟨Z557,(R u57 Z3122 57),Z557,Z557⟩,⟨(R u120 Z1196 120),Z3881,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1892,Z2431⟩,⟨⟨(R u7 Z697 7),Z3337,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u91 Z1404 91),(R (R Z4094 u32 32) u96 96),(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R Z2059 u72 72),Z2579⟩,⟨⟨Z876,Z3568,Z876,Z876⟩,(R u91 Z1573 91),(R Z2222 u123 123),Z2724⟩⟩,⟨⟨⟨Z440,(R u120 Z2896 120),Z440,Z440⟩,⟨Z1057,Z3780,Z1057,Z1057⟩,(R Z1798 u67 67),Z2366⟩,⟨⟨Z590,(R (R Z3206 u122 122) u125 125),Z590,Z590⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4026,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1926,Z2466⟩,⟨⟨Z735,Z3388,Z735,Z735⟩,⟨Z1439,Z4112,Z1439,Z1439⟩,(R u121 Z2102 121),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3629,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u65 Z1670 65),Z2265,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R u120 Z2790 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u52 52),Z3670,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1716 u2 2),Z2304⟩,⟨⟨Z481,(R u57 Z2928 57),Z481,Z481⟩,⟨(R u70 Z1102 70),Z3823,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1837,Z2390⟩,⟨⟨Z633,(R (R Z3259 u123 123) u125 125),Z633,Z633⟩,⟨Z1309,(R (R Z4050 u32 32) u96 96),Z1309,Z1309⟩,(R u7 Z1976 7),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z806 1),Z3469,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1481,Z4134,Z1481,Z1481⟩,Z2156,(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z2829 u56 56),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z998,Z3716,Z998,Z998⟩,(R Z1744 u66 66),Z2330⟩,⟨⟨Z532,(R (R Z3099 u122 122) u123 123),Z532,Z532⟩,⟨(R u71 Z1146 71),Z3863,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1874 u5 5),Z2415⟩,⟨⟨(R u70 Z670 70),Z3318,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4081,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z2022,Z2548⟩,⟨⟨Z847,Z3515,Z847,Z847⟩,⟨Z1526,Z4153,Z1526,Z1526⟩,(R Z2196 u59 59),Z2700⟩⟩,⟨⟨⟨(R u65 Z409 65),Z2849,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1035,Z3757,Z1035,Z1035⟩,Z1775,Z2351⟩,⟨⟨Z565,Z3178,Z565,Z565⟩,⟨(R u57 Z1223 57),Z3885,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1904 u69 69),Z2435⟩,⟨⟨(R u7 Z704 7),Z3352,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u91 Z1411 91),(R (R Z4099 u32 32) u96 96),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u57 Z2072 57),(R Z2588 u122 122)⟩,⟨⟨Z884,Z3589,Z884,Z884⟩,(R u91 Z1579 91),Z2253,Z2732⟩⟩,⟨⟨⟨Z450,(R u120 Z2901 120),Z450,Z450⟩,⟨(R u6 Z1067 6),Z3786,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1806,Z2371⟩,⟨⟨(R Z602 u5 5),(R Z3210 u122 122),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1272,Z4031,Z1272,Z1272⟩,(R u70 Z1941 70),Z2472⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3413,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,⟨Z1452,Z4116,Z1452,Z1452⟩,(R u121 Z2109 121),Z2626⟩,⟨⟨(R u91 Z929 91),Z3639,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1679 65),Z2269,Z2761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458312 ok2458312)
