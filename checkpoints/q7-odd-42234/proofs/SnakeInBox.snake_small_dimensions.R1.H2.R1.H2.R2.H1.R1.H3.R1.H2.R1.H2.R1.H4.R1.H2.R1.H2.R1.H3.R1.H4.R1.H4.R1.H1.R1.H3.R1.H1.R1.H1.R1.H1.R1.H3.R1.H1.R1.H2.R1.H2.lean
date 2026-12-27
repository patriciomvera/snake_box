import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131407411994831) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 17046741118) (lf 125906229436579) (lf 125906229436579)) (lf 141300197744817) (lf 16711885001)) (node (node (lf 9961593105864873607174) (lf 16980484317) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11611234469) (lf 15704662122) (lf 11611234469) (lf 11611234469)) (lf 56630687899719) (lf 53332690034775)) (node (node (lf 14429905047) (lf 3178773) (lf 14429905047) (lf 14429905047)) (node (lf 846777897163456660) (lf 136351925076026) (lf 846777897163456660) (lf 846777897163456660)) (lf 5167996997) (lf 9445746397716005126304)) (node (node (lf 8117414157133615939732) (lf 3277139) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570860077) (lf 138553766936676) (lf 68723570860077) (lf 68723570860077)) (lf 6107619411) (lf 1925227))) (node (node (node (lf 873787397950718084) (lf 141303419347177) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 13422878792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9445602263833815416992) (lf 14967070875)) (node (node (lf 1187977) (lf 17114718399) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 14630469672) (lf 4228243495) (lf 4228243495)) (lf 8486466154191170060422) (lf 105784551419033653416149022)) (node (node (lf 14563942549) (lf 3293473) (lf 14563942549) (lf 14563942549)) (node (lf 279253416822489110) (lf 117661166649416) (lf 279253416822489110) (lf 279253416822489110)) (lf 15906513101) (lf 55531981545509)) (node (node (lf 10671579287) (lf 3244399) (lf 10671579287) (lf 10671579287)) (node (lf 106115557138589) (lf 139654889193596) (lf 106115557138589) (lf 106115557138589)) (lf 121510599237829) (lf 1941613))) (node (node (node (lf 1237127) (lf 811059) (lf 1237127) (lf 1237127)) (node (lf 252227970163589128) (lf 1966215) (lf 252227970163589128) (lf 252227970163589128)) (lf 1613893) (lf 68725987057741)) (node (node (lf 10403094675) (lf 141304224555201) (lf 10403094675) (lf 10403094675)) (node (lf 1369121227842879504) (lf 123157382692916) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 128106595147913) (lf 8265145767599913156766)) (node (node (lf 87421711769747) (lf 3309873) (lf 87421711769747) (lf 87421711769747)) (node (lf 1405189058262908968) (lf 16107864148) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 14027448523) (lf 61029808365639)) (node (node (lf 123708011454621) (lf 1089576) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705583) (lf 51682885648406) (lf 130307900350637))) (node (node (node (lf 1679505) (lf 2072763) (lf 1679505) (lf 1679505)) (node (lf 129205167022243) (lf 1573009) (lf 129205167022243) (lf 129205167022243)) (lf 125907840311491) (lf 139103053766861)) (node (node (lf 12147990677) (lf 3350935) (lf 12147990677) (lf 12147990677)) (node (lf 3959840787) (lf 126456051843126) (lf 3959840787) (lf 3959840787)) (lf 12175256455500821782594) (lf 141302345490649)) (node (node (lf 2214830101) (lf 3195205) (lf 2214830101) (lf 2214830101)) (node (lf 33539064487979) (lf 128657491050586) (lf 33539064487979) (lf 33539064487979)) (lf 132505178595533) (lf 132506789404901)) (node (node (lf 93469629776035) (lf 14630821978) (lf 93469629776035) (lf 93469629776035)) (lf 140200551833775) (lf 14564384981) (lf 69826438324303)))) (node (node (node (node (lf 548883) (lf 9372026984762366017742) (lf 548883) (lf 548883)) (node (lf 1026919682161262724) (lf 1187975) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 141300197728441) (lf 52233044189211)) (node (node (lf 1302663) (lf 1153060608667254972) (lf 1302663) (lf 1302663)) (node (lf 15906250925) (lf 16644186232) (lf 15906250925) (lf 15906250925)) (lf 98531217785703672605851654) (lf 53332690001999)) (node (node (lf 118209782210711) (lf 3162391) (lf 118209782210711) (lf 118209782210711)) (node (lf 103366241058964) (lf 14228652116) (lf 103366241058964) (lf 103366241058964)) (lf 6241787981) (lf 7181475939)) (node (node (lf 4228128799) (lf 3277149) (lf 4228128799) (lf 4228128799)) (node (lf 11658617006051033448476) (lf 136354877866086) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 6107586579) (lf 59930565173323))) (node (node (node (lf 303109) (lf 141303419347121) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 14362402902) (lf 127005875364007) (lf 127005875364007)) (lf 5570601027) (lf 53332555817045)) (node (node (lf 1204243) (lf 141304359002353) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 15704342568) (lf 11879702699) (lf 11879702699)) (lf 44535120453701) (lf 123710025195679)) (node (node (lf 828750302433935496) (lf 3227941) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642742935) (lf 126457259802696) (lf 105015642742935) (lf 105015642742935)) (lf 8707854109071898132676) (lf 55531914428452)) (node (node (lf 14966579351) (lf 3252619) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 120960776315076) (lf 68726792478797))) (node (node (node (lf 9740061023700435124228) (lf 141303956185305) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32438613270563) (lf 16912539772) (lf 32438613270563) (lf 32438613270563)) (lf 55531042021443) (lf 105180088500219139439820828)) (node (node (lf 46731190509587) (lf 141303419248833) (lf 46731190509587) (lf 46731190509587)) (node (lf 864788446912544912) (lf 16107601972) (lf 864788446912544912) (lf 864788446912544912)) (lf 128106595131529) (lf 9371950412022486253726)) (node (node (lf 120407060603027) (lf 3227961) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526455) (lf 119861129461846) (lf 12953526455) (lf 12953526455)) (lf 13893198023) (lf 60480052543526)) (node (node (lf 2617548835) (lf 12214902838) (lf 2617548835) (lf 2617548835)) (lf 11732412989545260630046) (lf 122610110881991) (lf 139104396091597))) (node (node (node (lf 1417373) (lf 1925339) (lf 1417373) (lf 1417373)) (node (lf 1053944578930204834) (lf 14228267092) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377215173) (lf 123709890928797)) (node (node (lf 7822230220957683957892) (lf 3178765) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538661834789) (lf 138550679928886) (lf 33538661834789) (lf 33538661834789)) (lf 120410416455883) (lf 141302345490593)) (node (node (lf 6241624093) (lf 3227975) (lf 6241624093) (lf 6241624093)) (node (lf 34638576050203) (lf 139652607492186) (lf 34638576050203) (lf 34638576050203)) (lf 123709085556937) (lf 132506789404873)) (node (node (lf 55528088969251) (lf 15301910628) (lf 55528088969251) (lf 55528088969251)) (lf 9371810785588751548574) (lf 136903762043081) (lf 13503516619794991923246)))) (node (node (node (node (lf 1335429) (lf 141303419363565) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 12080701492) (lf 56627600613411) (lf 56627600613411)) (lf 141300197695665) (lf 423388948615282714)) (node (node (lf 1695903) (lf 8523726910) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 17046839422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486189767) (lf 69825498701855)) (node (node (lf 12416376981) (lf 3162395) (lf 12416376981) (lf 12416376981)) (node (lf 34638307680295) (lf 15302393956) (lf 34638307680295) (lf 34638307680295)) (lf 7315628109) (lf 6913024067)) (node (node (lf 6375596059) (lf 3342687) (lf 6375596059) (lf 6375596059)) (node (lf 106115557187741) (lf 136355146301546) (lf 106115557187741) (lf 106115557187741)) (lf 51132995624981) (lf 61030076801067))) (node (node (node (lf 1351813) (lf 132506789224625) (lf 1351813) (lf 1351813)) (node (lf 1035927981531652230) (lf 15033491552) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6644359235) (lf 51133398294605)) (node (node (lf 5570207763) (lf 141304358904033) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 17046683688) (lf 11745452199) (lf 11745452199)) (lf 360328107062231048) (lf 140202833862863)) (node (node (lf 972878685320429704) (lf 3227943) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 855785096552431766) (lf 138551887888456) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376005711) (lf 128108474179749)) (node (node (lf 1297054836638056464) (lf 1105925) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 9298023808194401697948) (lf 120960574849172) (lf 13429720636300764741676))) (node (node (node (lf 368657) (lf 140754200363192) (lf 368657) (lf 368657)) (node (lf 10994520702001000833058) (lf 1187880) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042086981) (lf 105181121531399715324264476)) (node (node (lf 10182981046450943836164) (lf 9482770506746634698944) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 102266795671606) (lf 3691421747) (lf 3691421747)) (lf 7969930299079227113608) (lf 53332622934048)) (node (node (lf 981871590655615122) (lf 3277117) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136902151184565) (lf 128657222615126) (lf 136902151184565) (lf 136902151184565)) (lf 16040714439) (lf 131407277777063)) (node (node (lf 2886000675) (lf 1572997) (lf 2886000675) (lf 2886000675)) (lf 140200686117051) (lf 122060287959238) (lf 9298240007368016167116))) (node (node (node (lf 253969) (lf 2072701) (lf 253969) (lf 253969)) (node (lf 4094009387) (lf 14630920282) (lf 4094009387) (lf 4094009387)) (lf 8412670170696942895236) (lf 139103053717661)) (node (node (lf 47832447049751) (lf 3293453) (lf 47832447049751) (lf 47832447049751)) (node (lf 270246767524986916) (lf 116560715481146) (lf 270246767524986916) (lf 270246767524986916)) (lf 120410416439491) (lf 141302345474257)) (node (node (lf 12684861595) (lf 3244363) (lf 12684861595) (lf 12684861595)) (node (lf 270248416591036442) (lf 16107962464) (lf 270248416591036442) (lf 270248416591036442)) (lf 8265082710607389065360) (lf 136904835899593)) (node (node (lf 55528894308389) (lf 15704563818) (lf 55528894308389) (lf 55528894308389)) (lf 106115691421881) (lf 136904298930389) (lf 132507192090831)))) (node (node (node (node (lf 1597575) (lf 132507192074449) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 12483354682) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933595545776) (lf 14967087323)) (node (node (lf 139273) (lf 17249067247) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 1572904) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 69825364451407)) (node (node (lf 14563942551) (lf 3178785) (lf 14563942551) (lf 14563942551)) (node (lf 279253966913945638) (lf 16644571256) (lf 279253966913945638) (lf 279253966913945638)) (lf 14832738507) (lf 106993846205060452603936802)) (node (node (lf 10805829787) (lf 3309933) (lf 10805829787) (lf 10805829787)) (node (lf 139100906021045) (lf 16913399932) (lf 139100906021045) (lf 139100906021045)) (lf 50583239802900) (lf 495455339819909162))) (node (node (node (lf 188423) (lf 9445818464107209818288) (lf 188423) (lf 188423)) (node (lf 2066251531580122365960) (lf 15436144742) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 13356277955) (lf 68725718605853)) (node (node (lf 3422773267) (lf 141304224751841) (lf 3422773267) (lf 3422773267)) (node (lf 16040452263) (lf 109963242962996) (lf 16040452263) (lf 16040452263)) (lf 43985364615176) (lf 122610245099679)) (node (node (lf 50031738740763) (lf 3260715) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136309) (lf 123159530176596) (lf 66524279136309) (lf 66524279136309)) (lf 7449731147) (lf 127558718357668)) (node (node (lf 15100813471) (lf 1187845) (lf 15100813471) (lf 15100813471)) (lf 1564735) (lf 52232641470487) (lf 132507057873101))) (node (node (node (lf 630829) (lf 1153058409375531192) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 12215001142) (lf 102816082665643) (lf 102816082665643)) (lf 112713432342723) (lf 123709890977949)) (node (node (lf 14295408787) (lf 3219847) (lf 14295408787) (lf 14295408787)) (node (lf 3959873587) (lf 117659958689846) (lf 3959873587) (lf 3959873587)) (lf 1663051) (lf 123710025212121)) (node (node (lf 2214830107) (lf 3277119) (lf 2214830107) (lf 2214830107)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (lf 53331750412361) (lf 130857454854310)) (node (node (lf 3615787041520735256611) (lf 14228168788) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 140200686117039) (lf 122060220711062) (lf 1957999))) (node (node (node (lf 647175) (lf 8389361724) (lf 647175) (lf 647175)) (node (lf 4094009381) (lf 15302008932) (lf 4094009381) (lf 4094009381)) (lf 47833655337027) (lf 9298167940976811278492)) (node (node (lf 12282159251) (lf 3244303) (lf 12282159251) (lf 12282159251)) (node (lf 270246767524872212) (lf 125356808634426) (lf 270246767524872212) (lf 270246767524872212)) (lf 1053962173398221003) (lf 141302345441441)) (node (node (lf 14832378013) (lf 3178833) (lf 14832378013) (lf 14832378013)) (node (lf 1548349) (lf 126459138850916) (lf 1548349) (lf 1548349)) (lf 5839167571) (lf 1080992019110461640)) (node (node (lf 88255274414894044026257412) (lf 16644087928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115691389105) (lf 16711885013) (lf 132507192058031))))) (node (node (node (node (node (lf 286727) (lf 131407411994799) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 139271) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744801) (lf 9150593986187843240136)) (node (node (lf 1302673) (lf 16980484285) (lf 1302673) (lf 1302673)) (node (lf 12684992683) (lf 1966097) (lf 12684992683) (lf 12684992683)) (lf 56630687883331) (lf 53332690034767)) (node (node (lf 100615985488019) (lf 3195157) (lf 100615985488019) (lf 100615985488019)) (node (lf 103366442524836) (lf 138550948364346) (lf 103366442524836) (lf 103366442524836)) (lf 6241755211) (lf 9445746397715736690848)) (node (node (lf 1302559) (lf 3342675) (lf 1302559) (lf 1302559)) (node (lf 68723570860061) (lf 139653278580836) (lf 68723570860061) (lf 68723570860061)) (lf 5839151171) (lf 61030211084387))) (node (node (node (lf 1089541) (lf 132507057856721) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 14227767303) (lf 100617059360931) (lf 100617059360931)) (lf 1597507) (lf 14698504347)) (node (node (lf 1319057) (lf 17114587327) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 15033172008) (lf 7449468967) (lf 7449468967)) (lf 8486466157489772093574) (lf 123710025195735)) (node (node (lf 14564139157) (lf 3326241) (lf 14564139157) (lf 14564139157)) (node (lf 105015777091751) (lf 119860189937736) (lf 105015777091751) (lf 105015777091751)) (lf 14832738501) (lf 59930162274341)) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (lf 139101174472885) (lf 121510599237781) (lf 68726792478821))) (node (node (node (lf 1368199) (lf 679987) (lf 1368199) (lf 1368199)) (node (lf 252227970163572744) (lf 16643981319) (lf 252227970163572744) (lf 252227970163572744)) (lf 46734143692867) (lf 68725987057693)) (node (node (lf 10403111059) (lf 141303956250849) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 125356405981236) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013061) (lf 9371954918371161194654)) (node (node (lf 102815008792731) (lf 3195187) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115288719541) (lf 136353669906516) (lf 106115288719541) (lf 106115288719541)) (lf 14027448519) (lf 56631493189671)) (node (node (lf 15101075617) (lf 12080021509) (lf 15101075617) (lf 15101075617)) (lf 69823216705567) (lf 47834259308566) (lf 139104396091621))) (node (node (node (lf 1286277) (lf 2089195) (lf 1286277) (lf 1286277)) (node (lf 837765199746654370) (lf 13422362641) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377182403) (lf 139103053766813)) (node (node (lf 14295474325) (lf 3178761) (lf 14295474325) (lf 14295474325)) (node (lf 92484965266054652776169490) (lf 128655075131446) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 12175328513094859710530) (lf 123710025179297)) (node (node (lf 4093911069) (lf 3227973) (lf 4093911069) (lf 4093911069)) (node (lf 33539064487963) (lf 16107913306) (lf 33539064487963) (lf 33539064487963)) (lf 123709085573321) (lf 136904835916005)) (node (node (lf 1351717) (lf 15033171973) (lf 1351717) (lf 1351717)) (lf 140200551833759) (lf 123709622509769) (lf 69826438324271)))) (node (node (node (node (lf 548899) (lf 9372026984762366017710) (lf 548899) (lf 548899)) (node (lf 1026919682631049348) (lf 327687) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115557105825) (lf 51133398278219)) (node (node (lf 1433735) (lf 2089087) (lf 1433735) (lf 1433735)) (node (lf 12684992677) (lf 16912449553) (lf 12684992677) (lf 12684992677)) (lf 118210990497987) (lf 69825498701911)) (node (node (lf 7896026205551422750854) (lf 3211543) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846777897163456660) (lf 14362869846) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315529805) (lf 6778806339)) (node (node (lf 6375612447) (lf 3342685) (lf 6375612447) (lf 6375612447)) (node (lf 11658900734477227884572) (lf 138553901154406) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 102157552558725185994768402) (lf 59930565173291))) (node (node (node (lf 565253) (lf 132507057660081) (lf 565253) (lf 565253)) (node (lf 819750800901554310) (lf 14630469639) (lf 819750800901554310) (lf 819750800901554310)) (lf 6644342851) (lf 53332555817037)) (node (node (lf 1543675923) (lf 141304358969585) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 1966120) (lf 11879702695) (lf 11879702695)) (lf 40136939708425) (lf 123710025162959)) (node (node (lf 972865490509791368) (lf 3309861) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 104465954168998) (lf 128656283091016) (lf 104465954168998) (lf 104465954168998)) (lf 1695823) (lf 59380406452260)) (node (node (lf 14966841503) (lf 3187075) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 990910679573102740) (lf 68726792478765))) (node (node (node (lf 9740205138888510980100) (lf 141303956185273) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 17046683655) (lf 58827831877675) (lf 58827831877675)) (lf 46734412161093) (lf 105181121531399715726983196)) (node (node (lf 46732801122323) (lf 9482770506747171700960) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080961229026328720) (lf 136351522422836) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 128107668971721) (lf 1843297)) (node (node (lf 102815008776339) (lf 3277113) (lf 102815008776339) (lf 102815008776339)) (node (lf 136902151184567) (lf 123159664394326) (lf 136902151184567) (lf 136902151184567)) (lf 14966972619) (lf 56631426072614)) (node (node (lf 2885984291) (lf 12482723845) (lf 2885984291) (lf 2885984291)) (lf 106115691405495) (lf 122610110881943) (lf 139104396091565))) (node (node (node (lf 1679517) (lf 1925307) (lf 1679517) (lf 1679517)) (node (lf 1053944579064422562) (lf 14362001425) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377247941) (lf 139103322218701)) (node (node (lf 1237015) (lf 3195149) (lf 1237015) (lf 1237015)) (node (lf 33538661834773) (lf 139650191573046) (lf 33538661834773) (lf 33538661834773)) (lf 120410282221763) (lf 123709890961617)) (node (node (lf 3394471143134332141588) (lf 3342663) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 279256166205636650) (lf 125359358771296) (lf 279256166205636650) (lf 279256166205636650)) (lf 132505178579145) (lf 136904835915977)) (node (node (lf 55528894275619) (lf 15435874309) (lf 55528894275619) (lf 55528894275619)) (lf 9371810785588751483038) (lf 14564384969) (lf 13503584176538449985582)))) (node (node (node (node (lf 1597573) (lf 132507192107217) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 12214255623) (lf 30239724216359) (lf 30239724216359)) (lf 141300197695649) (lf 423388948615217178)) (node (node (lf 1695919) (lf 8523595838) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 12080021544) (lf 1433647) (lf 1433647)) (lf 127008023060679) (lf 52232909938767)) (node (node (lf 14563860629) (lf 3195163) (lf 14563860629) (lf 14563860629)) (node (lf 34638307680279) (lf 15436611686) (lf 34638307680279) (lf 34638307680279)) (lf 3984911095072614334532) (lf 6913024035)) (node (node (lf 4228112407) (lf 3228003) (lf 4228112407) (lf 4228112407)) (node (lf 139101174472891) (lf 138554169589866) (lf 139101174472891) (lf 139101174472891)) (lf 46734814781461) (lf 58830516477995))) (node (node (node (lf 1613957) (lf 9445818464107210014928) (lf 1613957) (lf 1613957)) (node (lf 31338833174565) (lf 15301640199) (lf 31338833174565) (lf 31338833174565)) (lf 5570650179) (lf 68725718605909)) (node (node (lf 1812127763) (lf 141304358904001) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 100067638165556) (lf 12819226795) (lf 12819226795)) (lf 360328107062231048) (lf 140202833862815)) (node (node (lf 972878685320413320) (lf 3309863) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 104465886920854) (lf 139651399532616) (lf 104465886920854) (lf 104465886920854)) (lf 7449747535) (lf 130307497435301)) (node (node (lf 10805829789) (lf 1089543) (lf 10805829789) (lf 10805829789)) (lf 9298023808194401632412) (lf 990910679573102740) (lf 13429788191944845393964))) (node (node (node (lf 630801) (lf 140754200232120) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 12080021521) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926090784102505085681668) (lf 123709890978005)) (node (node (lf 10182981059645553156100) (lf 3162371) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3959857203) (lf 12886392886) (lf 3959857203) (lf 3959857203)) (lf 8560262138234951729288) (lf 436900847076114464)) (node (node (lf 981886983952629915) (lf 3309885) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622837) (lf 16107880534) (lf 16711622837) (lf 16711622837)) (lf 16040845519) (lf 128108608413863)) (node (node (lf 3422871587) (lf 13422362629) (lf 3422871587) (lf 3422871587)) (lf 106115691372719) (lf 122060287959190) (lf 9298240007368016167084))) (node (node (node (lf 385041) (lf 68726792364093) (lf 385041) (lf 385041)) (node (lf 7315234859) (lf 15033171985) (lf 7315234859) (lf 7315234859)) (lf 8412670172895966150788) (lf 9298167940976811344076)) (node (node (lf 10256632915856606773254) (lf 3326221) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 270246767524986900) (lf 117660227125306) (lf 270246767524986900) (lf 270246767524986900)) (lf 129206509461699) (lf 123709890896033)) (node (node (lf 14832345243) (lf 3260747) (lf 14832345243) (lf 14832345243)) (node (lf 279255615845777434) (lf 136354475212896) (lf 279255615845777434) (lf 279255615845777434)) (lf 8855378520966094717072) (lf 136905372803273)) (node (node (lf 55528894341157) (lf 1966085) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421873) (lf 15101272277) (lf 132507192090799)))) (node (node (node (node (lf 1335443) (lf 132507192074417) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 1572871) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933595545760) (lf 14832853195)) (node (node (lf 270353) (lf 17249067231) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 13422362664) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 69825364451359)) (node (node (lf 14564139159) (lf 3211553) (lf 14564139159) (lf 14564139159)) (node (lf 279253966913945622) (lf 16913006716) (lf 279253966913945622) (lf 279253966913945622)) (lf 15906480331) (lf 1876069)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (node (lf 139100906021037) (lf 17047617662) (lf 139100906021037) (lf 139100906021037)) (lf 46734747664404) (lf 486447590205374506))) (node (node (node (lf 319495) (lf 9445818464106941382832) (lf 319495) (lf 319495)) (node (lf 252227970163589156) (lf 15704342535) (lf 252227970163589156) (lf 252227970163589156)) (lf 13624713411) (lf 53332555767885)) (node (node (lf 5570256915) (lf 141304224751809) (lf 5570256915) (lf 5570256915)) (node (lf 16040583343) (lf 116560312827956) (lf 16040583343) (lf 16040583343)) (lf 114912455614661) (lf 140202699579599)) (node (node (lf 50031738707987) (lf 3309867) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136297) (lf 125358553464916) (lf 66524279136297) (lf 66524279136297)) (lf 6375989319) (lf 129757741613220)) (node (node (lf 123708011454623) (lf 1089553) (lf 123708011454623) (lf 123708011454623)) (lf 34638576148527) (lf 47834326425623) (lf 132507057873069))) (node (node (node (lf 9887797121271134814212) (lf 2089213) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102815948431523) (lf 12482723857) (lf 102815948431523) (lf 102815948431523)) (lf 117111478853827) (lf 121510733455565)) (node (node (lf 99516339626131) (lf 3227907) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405347) (lf 119858981978166) (lf 3691405347) (lf 3691405347)) (lf 58829979623499) (lf 123710025212113)) (node (node (lf 1946378261) (lf 3309887) (lf 1946378261) (lf 1946378261)) (node (lf 34638710399027) (lf 123159932829786) (lf 34638710399027) (lf 34638710399027)) (lf 53331750395977) (lf 1071984270166769830)) (node (node (lf 11208532131) (lf 14362001413) (lf 11208532131) (lf 11208532131)) (lf 140200686117023) (lf 123709622509781) (lf 69826438324327))) (node (node (node (lf 385055) (lf 68726725247036) (lf 385055) (lf 385055)) (node (lf 7315234853) (lf 15435874321) (lf 7315234853) (lf 7315234853)) (lf 56629748359235) (lf 9298154428528259072156)) (node (node (lf 14429642899) (lf 3260687) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 126456320278586) (lf 103916265447589) (lf 103916265447589)) (lf 1053962173263995074) (lf 9445746397716005191888)) (node (node (lf 12684861589) (lf 3211601) (lf 12684861589) (lf 12684861589)) (node (lf 33539064504365) (lf 128658162139236) (lf 33539064504365) (lf 33539064504365)) (lf 6107603027) (lf 1117020816129425608)) (node (node (lf 88255274414894044227608580) (lf 16912449541) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 106115691389089) (lf 136904298930377) (lf 140203907735759))))) (node (node (node (node (node (lf 548871) (lf 140203773452495) (lf 548871) (lf 548871)) (node (lf 810742502000967812) (lf 1187847) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115557171377) (lf 1794139)) (node (node (lf 1433745) (lf 16980353213) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 1966225) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 69825498701915)) (node (node (lf 118208171532435) (lf 3227925) (lf 118208171532435) (lf 118208171532435)) (node (lf 103366442524820) (lf 139650460008506) (lf 103366442524820) (lf 103366442524820)) (lf 7315497035) (lf 9445746396616225063072)) (node (node (lf 2214846491) (lf 3195229) (lf 2214846491) (lf 2214846491)) (node (lf 68723570810925) (lf 128658296356966) (lf 68723570810925) (lf 68723570810925)) (lf 5839151123) (lf 61030211084363))) (node (node (node (lf 73733) (lf 132507057856689) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 14228185172) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 999920078253801626)) (node (node (lf 1450129) (lf 140203773386943) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 15301640232) (lf 7449600047) (lf 7449600047)) (lf 8486466157489704943750) (lf 123710025195727)) (node (node (lf 12416458889) (lf 3178789) (lf 12416458889) (lf 12416458889)) (node (lf 105015777091735) (lf 123158724870216) (lf 105015777091735) (lf 105015777091735)) (lf 15906480325) (lf 59380406698052)) (node (node (lf 14966579355) (lf 3309935) (lf 14966579355) (lf 14966579355)) (lf 139101174472877) (lf 119311307415701) (lf 59930565189709))) (node (node (node (lf 1630343) (lf 6577340466) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 16644104312) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 68725718556749)) (node (node (lf 84672462880915) (lf 141303956250817) (lf 84672462880915) (lf 84672462880915)) (node (lf 132504104607919) (lf 126455917625396) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035269) (lf 9371954918371161129118)) (node (node (lf 120407194837147) (lf 3178809) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639157) (lf 138552693194836) (lf 12416639157) (lf 12416639157)) (lf 14966989007) (lf 61029808136231)) (node (node (lf 8265006124671624773776) (lf 12080685108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216672815) (lf 51682885550102) (lf 132507057823949))) (node (node (node (lf 1417349) (lf 2089179) (lf 1417349) (lf 1417349)) (node (lf 1053937981860438178) (lf 13422960712) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747322053) (lf 123709890928845)) (node (node (lf 14295670933) (lf 3211529) (lf 14295670933) (lf 14295670933)) (node (lf 1482805) (lf 16107618358) (lf 1482805) (lf 1482805)) (lf 12175328519692063703115) (lf 141302345490641)) (node (node (lf 4093878293) (lf 3342661) (lf 4093878293) (lf 4093878293)) (node (lf 34638576115755) (lf 136354072559706) (lf 34638576115755) (lf 34638576115755)) (lf 132505178595529) (lf 128108608659657)) (node (node (lf 24741763391523) (lf 15033475168) (lf 24741763391523) (lf 24741763391523)) (lf 7084410014100092207262) (lf 136904298930391) (lf 69826438291535)))) (node (node (node (node (lf 9518817198302440767492) (lf 9372026984762365821102) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 1105960) (lf 1368103) (lf 1368103)) (lf 141300197728433) (lf 51133398278171)) (node (node (lf 1695879) (lf 69826438225983) (lf 1695879) (lf 1695879)) (node (lf 15906218149) (lf 16912621692) (lf 15906218149) (lf 15906218149)) (lf 127007083520195) (lf 53332690001951)) (node (node (lf 10805764245) (lf 3227927) (lf 10805764245) (lf 10805764245)) (node (lf 1499191) (lf 14631305306) (lf 1499191) (lf 1499191)) (lf 6241755205) (lf 6778806307)) (node (node (lf 2080595991) (lf 3277151) (lf 2080595991) (lf 2080595991)) (node (lf 106115557187765) (lf 139653412798566) (lf 106115557187765) (lf 106115557187765)) (lf 1744981) (lf 59930564976683))) (node (node (node (lf 1122437) (lf 141303419314385) (lf 1122437) (lf 1122437)) (node (lf 1035923583015338118) (lf 14630838362) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5033746499) (lf 68725987057755)) (node (node (lf 1812111379) (lf 141304358969569) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 16643981352) (lf 12819243183) (lf 12819243183)) (lf 44535120453641) (lf 140202833862871)) (node (node (lf 972878685320429716) (lf 3162407) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 104465954168982) (lf 16107765832) (lf 104465954168982) (lf 104465954168982)) (lf 5436465227) (lf 130307766132933)) (node (node (lf 8191210140627843104918) (lf 3219847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 120960776315028) (lf 68726792429645))) (node (node (node (lf 900799099506311300) (lf 136904835801273) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831894059) (lf 17046757502) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 105181121531399715726917660)) (node (node (lf 46732801187861) (lf 9482770506747171700928) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564880016) (lf 138550545711156) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 128107132035209) (lf 53332690051153)) (node (node (lf 120407194820755) (lf 3178813) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622839) (lf 125358687682646) (lf 16711622839) (lf 16711622839)) (lf 16040714443) (lf 60480052314150)) (node (node (lf 3422855203) (lf 12483338298) (lf 3422855203) (lf 3422855203)) (lf 106115691405487) (lf 119311441649815) (lf 139104127590605))) (node (node (node (lf 1679533) (lf 1794235) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 14362484822) (lf 1417261) (lf 1417261)) (lf 7822338331541218279556) (lf 139103322218653)) (node (node (lf 30238650327059) (lf 3244301) (lf 30238650327059) (lf 30238650327059)) (node (lf 29140480991253) (lf 12886425658) (lf 29140480991253) (lf 29140480991253)) (lf 129206375243971) (lf 141302345474265)) (node (node (lf 10805813403) (lf 3162443) (lf 10805813403) (lf 10805813403)) (node (lf 279256166205636634) (lf 126458870415456) (lf 279256166205636634) (lf 279256166205636634)) (lf 132506252353741) (lf 136905372803301)) (node (node (lf 29140078370853) (lf 15436128358) (lf 29140078370853) (lf 29140078370853)) (lf 9371810785588483047582) (lf 16711885015) (lf 132507192090855)))) (node (node (node (node (lf 1204359) (lf 132507192107185) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 12214919222) (lf 56628003282983) (lf 56628003282983)) (lf 141300197630113) (lf 414381199000682522)) (node (node (lf 927837191354318982) (lf 69826371108926) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 12214255656) (lf 3288719399) (lf 3288719399)) (lf 118211393151171) (lf 69825364451415)) (node (node (lf 10805764233) (lf 3244315) (lf 10805764233) (lf 10805764233)) (node (lf 30239992635415) (lf 15705047146) (lf 30239992635415) (lf 30239992635415)) (lf 14027432139) (lf 7181459523)) (node (node (lf 6375596055) (lf 3309923) (lf 6375596055) (lf 6375596055)) (node (lf 103916399665325) (lf 139653681234026) (lf 103916399665325) (lf 103916399665325)) (lf 51132995510293) (lf 495455339820105802))) (node (node (node (lf 1105927) (lf 9445818464107210014896) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 15301927012) (lf 22542605918217) (lf 22542605918217)) (lf 6644392003) (lf 51133398294557)) (node (node (lf 3422740499) (lf 141304358772929) (lf 3422740499) (lf 3422740499)) (node (lf 16040452267) (lf 102266661453876) (lf 16040452267) (lf 16040452267)) (lf 40136872591368) (lf 122610245099727)) (node (node (lf 1269787) (lf 3162411) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 117661971955796) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 129757943210180)) (node (node (lf 106113677910173) (lf 1106053) (lf 106113677910173) (lf 106113677910173)) (lf 9298010295745849426076) (lf 1761367) (lf 132507057873125))) (node (node (node (lf 368645) (lf 136904768684216) (lf 368645) (lf 368645)) (node (lf 10994736881380318609451) (lf 12080783412) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 97926681079912863791333380) (lf 123709890977997)) (node (node (lf 10537312403) (lf 3187075) (lf 10537312403) (lf 10537312403)) (node (lf 3557187619) (lf 109963377180726) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769480) (lf 53332622835744)) (node (node (lf 981886983818403986) (lf 3162431) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711688377) (lf 136353804124246) (lf 16711688377) (lf 16711688377)) (lf 8781650092566125297862) (lf 131407143297191)) (node (node (lf 6644097059) (lf 13422862408) (lf 6644097059) (lf 6644097059)) (lf 106115691372703) (lf 118761685827734) (lf 9298240007368015970476))) (node (node (node (lf 647185) (lf 8389492828) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 15033573472) (lf 3288703013) (lf 3288703013)) (lf 8412670172896167501956) (lf 8265136760400524181660)) (node (node (lf 10256777031044682629126) (lf 3162383) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 252230719546621972) (lf 119859250413626) (lf 252230719546621972) (lf 252230719546621972)) (lf 981897982156300482) (lf 141302345474209)) (node (node (lf 10805813397) (lf 3293515) (lf 10805813397) (lf 10805813397)) (node (lf 12819341499) (lf 138553498501216) (lf 12819341499) (lf 12819341499)) (lf 8855446076609906966672) (lf 9150666052579048063176)) (node (node (lf 88253503491431971867082756) (lf 1966213) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691421857) (lf 136903762026697) (lf 140203907735783)))) (node (node (node (node (lf 1597587) (lf 141303419363537) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1572999) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9445602264933595480224) (lf 14832853147)) (node (node (lf 401425) (lf 17249067199) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 14227767336) (lf 4228243499) (lf 4228243499)) (lf 7896134315035445444742) (lf 69825364418639)) (node (node (lf 10805747849) (lf 3244321) (lf 10805747849) (lf 10805747849)) (node (lf 252231819058266134) (lf 17047224446) (lf 252231819058266134) (lf 252231819058266134)) (lf 14027432133) (lf 59930162520133)) (node (node (lf 12819112095) (lf 3162479) (lf 12819112095) (lf 12819112095)) (node (lf 139100906021021) (lf 138555109113976) (lf 139100906021021) (lf 139100906021021)) (lf 414377900465750036) (lf 495454789460115498))) (node (node (node (lf 581639) (lf 9445818463007429755056) (lf 581639) (lf 581639)) (node (lf 216195324652584968) (lf 15704580202) (lf 216195324652584968) (lf 216195324652584968)) (lf 13624729795) (lf 68725987057749)) (node (node (lf 3025491222364862709779) (lf 141304224686305) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 140202699579551)) (node (node (lf 10404224882845128286226) (lf 3178801) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279119913) (lf 126458065109076) (lf 66524279119913) (lf 66524279119913)) (lf 7449731143) (lf 1062977070777794724)) (node (node (lf 12953329821) (lf 1187973) (lf 12953329821) (lf 12953329821)) (lf 34638576148511) (lf 52232641372183) (lf 139104127639781))) (node (node (node (lf 1286289) (lf 2072811) (lf 1286289) (lf 1286289)) (node (lf 129204227498147) (lf 12483436602) (lf 129204227498147) (lf 129204227498147)) (lf 125907571876035) (lf 139103053766869)) (node (node (lf 117108525670547) (lf 3260675) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405331) (lf 123157516910646) (lf 3691405331) (lf 3691405331)) (lf 58829979639883) (lf 141302345490653)) (node (node (lf 4093878299) (lf 3350935) (lf 4093878299) (lf 4093878299)) (node (lf 34638710399019) (lf 125358956118106) (lf 34638710399019) (lf 34638710399019)) (lf 12396576851988690042896) (lf 127558852591782)) (node (node (lf 11476967587) (lf 14362386518) (lf 11476967587) (lf 11476967587)) (lf 105015911309471) (lf 119311441764553) (lf 61030076833871))) (node (node (node (lf 647199) (lf 68726725247036) (lf 647199) (lf 647199)) (node (lf 7315365933) (lf 15436226662) (lf 7315365933) (lf 7315365933)) (lf 47834058006599) (lf 9298167940976408625308)) (node (node (lf 12282224791) (lf 3293455) (lf 12282224791) (lf 12282224791)) (node (lf 101716973625493) (lf 128655343566906) (lf 101716973625493) (lf 101716973625493)) (lf 1679437) (lf 8302034753247350751392)) (node (node (lf 14832345237) (lf 3342673) (lf 14832345237) (lf 14832345237)) (node (lf 33539064504349) (lf 16107995236) (lf 33539064504349) (lf 33539064504349)) (lf 5704933443) (lf 1117024664621465800)) (node (node (lf 99517413499043) (lf 16912523388) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744825) (lf 15101272265) (lf 140203907735727))))) (node (node (node (node (node (lf 286739) (lf 140203773452463) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 1105937) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115557171361) (lf 52233044189259)) (node (node (lf 1695889) (lf 139104127525053) (lf 1695889) (lf 1695889)) (node (lf 12685025453) (lf 16643981329) (lf 12685025453) (lf 12685025453)) (lf 98530627489893313900199942) (lf 53332690034719)) (node (node (lf 118209782145171) (lf 3277077) (lf 118209782145171) (lf 118209782145171)) (node (lf 101167217803412) (lf 13423345736) (lf 101167217803412) (lf 101167217803412)) (lf 5436448837) (lf 6913040483)) (node (node (lf 2214846487) (lf 3244381) (lf 2214846487) (lf 2214846487)) (node (lf 68723570810909) (lf 16108011622) (lf 68723570810909) (lf 68723570810909)) (lf 6107586627) (lf 61030211084331))) (node (node (node (lf 172037) (lf 141303419347153) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 14362001415) (lf 127005875298467) (lf 127005875298467)) (lf 5033730115) (lf 1810525)) (node (node (lf 1712273) (lf 1153061708313116862) (lf 1712273) (lf 1712273)) (node (lf 4058562945784431853606) (lf 15435874344) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 1646665) (lf 140202833862875)) (node (node (lf 14564139169) (lf 3195173) (lf 14564139169) (lf 14564139169)) (node (lf 101717107859607) (lf 125357748158536) (lf 101717107859607) (lf 101717107859607)) (lf 15906611405) (lf 59380406698020)) (node (node (lf 12819095703) (lf 3342703) (lf 12819095703) (lf 12819095703)) (lf 139101174472861) (lf 121510330671253) (lf 59930565189677))) (node (node (node (lf 1122313) (lf 2039929) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 16912449543) (lf 58827026571307) (lf 58827026571307)) (lf 46734412128323) (lf 68725718556701)) (node (node (lf 1220629) (lf 141303956119745) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 128654940913716) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906181) (lf 9371954918370892693662)) (node (node (lf 102814874558611) (lf 3211577) (lf 102814874558611) (lf 102814874558611)) (node (lf 136901614297269) (lf 139652204838996) (lf 136901614297269) (lf 136901614297269)) (lf 16040730831) (lf 60480052543558)) (node (node (lf 1335331) (lf 12214255621) (lf 1335331) (lf 1335331)) (lf 69823216672799) (lf 423386199232135190) (lf 132507057823917))) (node (node (node (lf 1679493) (lf 2089147) (lf 1679493) (lf 1679493)) (node (lf 1053944579064430763) (lf 14227767313) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840344261) (lf 139103322218709)) (node (node (lf 117110136348821) (lf 3227913) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638579221) (lf 136351656640566) (lf 31339638579221) (lf 31339638579221)) (lf 113813212455107) (lf 123710025113761)) (node (node (lf 6241361941) (lf 3162439) (lf 6241361941) (lf 6241361941)) (node (lf 34638576115739) (lf 138553095848026) (lf 34638576115739) (lf 34638576115739)) (lf 132506252353743) (lf 136905372803303)) (node (node (lf 29139809902627) (lf 15301640197) (lf 29139809902627) (lf 29139809902627)) (lf 9371810785588751548590) (lf 15101272279) (lf 69826438291503)))) (node (node (node (node (lf 1204357) (lf 9372022478413690945710) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 12080021511) (lf 30239321546787) (lf 30239321546787)) (lf 141300197728417) (lf 423388948615282762)) (node (node (lf 1433759) (lf 8523726942) (lf 1433759) (lf 1433759)) (node (lf 15906349229) (lf 17046683665) (lf 15906349229) (lf 15906349229)) (lf 118211393167559) (lf 69825498701903)) (node (node (lf 10134659209) (lf 3277079) (lf 10134659209) (lf 10134659209)) (node (lf 34638441930775) (lf 15033958496) (lf 34638441930775) (lf 34638441930775)) (lf 7315497029) (lf 7181492323)) (node (node (lf 4228112411) (lf 3318163) (lf 4228112411) (lf 4228112411)) (node (lf 106115557187757) (lf 16108044394) (lf 106115557187757) (lf 106115557187757)) (lf 51132995625029) (lf 61030076801099))) (node (node (node (lf 1220741) (lf 141303419314353) (lf 1220741) (lf 1220741)) (node (lf 1035927981061849222) (lf 15033171975) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 5570617411) (lf 53332555816989)) (node (node (lf 3422724115) (lf 141304358969537) (lf 3422724115) (lf 3422724115)) (node (lf 16040468655) (lf 16912449576) (lf 16040468655) (lf 16040468655)) (lf 43985364631620) (lf 123710025162911)) (node (node (lf 972878684649324680) (lf 3211559) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 101167352037526) (lf 136352864600136) (lf 101167352037526) (lf 101167352037526)) (lf 5436465223) (lf 130307766132901)) (node (node (lf 1318945) (lf 57349) (lf 1318945) (lf 1318945)) (lf 9298023808194401697964) (lf 118761551593620) (lf 68726792429613))) (node (node (node (lf 237585) (lf 140754200363224) (lf 237585) (lf 237585)) (node (lf 58827831861283) (lf 327697) (lf 58827831861283) (lf 58827831861283)) (lf 55531042054213) (lf 105181121517887267174711324)) (node (node (lf 10182836931262867980292) (lf 9482770506747171569856) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1080969475564863632) (lf 139650057355316) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 8560262142083443769540) (lf 53332622934096)) (node (node (lf 837756402579759250) (lf 3195197) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526453) (lf 126458199326806) (lf 12953526453) (lf 12953526453)) (lf 14966972615) (lf 495452590436827174)) (node (node (lf 6644080675) (lf 1572869) (lf 6644080675) (lf 6644080675)) (lf 106115691405471) (lf 122609976533143) (lf 139104127590573))) (node (node (node (lf 918828892453732484) (lf 1144052859522465978) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3020251173) (lf 14630469649) (lf 3020251173) (lf 3020251173)) (lf 8412634141899923931268) (lf 139103053717709)) (node (node (lf 47832446984211) (lf 3260685) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538661720085) (lf 109963645616186) (lf 33538661720085) (lf 33538661720085)) (lf 129207314784459) (lf 123709890961569)) (node (node (lf 10537361557) (lf 3195211) (lf 10537361557) (lf 10537361557)) (node (lf 279256166205571098) (lf 128657893703776) (lf 279256166205571098) (lf 279256166205571098)) (lf 132506252353737) (lf 132506789388489)) (node (node (lf 55528357437477) (lf 15704342533) (lf 55528357437477) (lf 55528357437477)) (lf 9371806279240076607646) (lf 123709622493385) (lf 140203907735787)))) (node (node (node (node (lf 1335431) (lf 141303419363561) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 12482723847) (lf 56628540153895) (lf 56628540153895)) (lf 7121298999747529801888) (lf 423388398255423514)) (node (node (lf 1187857) (lf 69826371108926) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 12482723880) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 52232909938719)) (node (node (lf 12416458903) (lf 3277083) (lf 12416458903) (lf 12416458903)) (node (lf 34638307581975) (lf 1966272) (lf 34638307581975) (lf 34638307581975)) (lf 13758980293) (lf 7181459491)) (node (node (lf 6375858207) (lf 3178861) (lf 6375858207) (lf 6375858207)) (node (lf 103916399665309) (lf 16644964472) (lf 103916399665309) (lf 103916399665309)) (lf 50583239802948) (lf 495455339820105770))) (node (node (node (lf 73735) (lf 8892402629997261095088) (lf 73735) (lf 73735)) (node (lf 31338833174537) (lf 15435874311) (lf 31338833174537) (lf 31338833174537)) (lf 3615931174303144902723) (lf 68725718605901)) (node (node (lf 5570224147) (lf 141304224751857) (lf 5570224147) (lf 5570224147)) (node (lf 12819226791) (lf 12886376500) (lf 12819226791) (lf 12819226791)) (lf 43985364631560) (lf 140202699612375)) (node (node (lf 50031738724379) (lf 3195179) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813353) (lf 119860995244116) (lf 31339772813353) (lf 31339772813353)) (lf 6375989323) (lf 129757943210148)) (node (node (lf 12953329823) (lf 139269) (lf 12953329823) (lf 12953329823)) (lf 9298023808193998979228) (lf 52232641470535) (lf 139104396091627))) (node (node (node (lf 630813) (lf 1153058409375531192) (lf 630813) (lf 630813)) (node (lf 96218878664867) (lf 12214255633) (lf 96218878664867) (lf 96218878664867)) (lf 97926681115943859833552900) (lf 139103322218715)) (node (node (lf 12147925139) (lf 3195139) (lf 12147925139) (lf 12147925139)) (node (lf 3557187603) (lf 116560447045686) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443753096) (lf 53332488618016)) (node (node (lf 1286173) (lf 3244351) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780468) (lf 138552827412566) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1712209) (lf 130857454854342)) (node (node (lf 6644129827) (lf 14227767301) (lf 6644129827) (lf 6644129827)) (lf 140200686117047) (lf 999917878962077846) (lf 9298226494919463764140))) (node (node (node (lf 385031) (lf 8389492796) (lf 385031) (lf 385031)) (node (lf 4094042157) (lf 15301640209) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 9298167940976811344028)) (node (node (lf 10671546515) (lf 3211535) (lf 10671546515) (lf 10671546515)) (node (lf 270245118056103956) (lf 123157785346106) (lf 270245118056103956) (lf 270245118056103956)) (lf 1053955576194228418) (lf 123709622460577)) (node (node (lf 12684894365) (lf 3342667) (lf 12684894365) (lf 12684894365)) (node (lf 855787295844155546) (lf 139653010145376) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855446076609772716176) (lf 1117024664621465828)) (node (node (lf 88255274378863047984037892) (lf 16643981317) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197744829) (lf 14564368585) (lf 132507192058063)))) (node (node (node (node (lf 1597603) (lf 132507191877809) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 13422362631) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 9445602264933327044768) (lf 14967070923)) (node (node (lf 663569) (lf 17114718431) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 14362001448) (lf 7449468971) (lf 7449468971)) (lf 8486430125394151096454) (lf 69825364418591)) (node (node (lf 12416458901) (lf 3277089) (lf 12416458901) (lf 12416458901)) (node (lf 279253966913847318) (lf 116561655005256) (lf 279253966913847318) (lf 279253966913847318)) (lf 14832771277) (lf 59930162520101)) (node (node (lf 14966595743) (lf 3211631) (lf 14966595743) (lf 14966595743)) (node (lf 106115557138605) (lf 139654620758136) (lf 106115557138605) (lf 106115557138605)) (lf 50583239688212) (lf 1071986469458493610))) (node (node (node (lf 1122439) (lf 811091) (lf 1122439) (lf 1122439)) (node (lf 252224121671548936) (lf 1966087) (lf 252224121671548936) (lf 252224121671548936)) (lf 111063963566275) (lf 53332555767837)) (node (node (lf 10134659219) (lf 141304224686273) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 119858847760436) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 9371954918371161194702)) (node (node (lf 10404368998033204142098) (lf 3211569) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1405154423445291048) (lf 128657088397396) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 7449862223) (lf 1892455)) (node (node (lf 15100813469) (lf 327685) (lf 15100813469) (lf 15100813469)) (lf 69823216705591) (lf 51682885648454) (lf 130307900350669))) (node (node (node (lf 1417361) (lf 2072795) (lf 1417361) (lf 1417361)) (node (lf 129204361715875) (lf 1572881) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 121510733455517)) (node (node (lf 117110136283283) (lf 3326211) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840803) (lf 125356540198966) (lf 3959840803) (lf 3959840803)) (lf 58829979607107) (lf 123710025179345)) (node (node (lf 6241361947) (lf 3178821) (lf 6241361947) (lf 6241361947)) (node (lf 34638710399003) (lf 126458467762266) (lf 34638710399003) (lf 34638710399003)) (lf 12396644407632502292496) (lf 130857387475110)) (node (node (lf 11476983971) (lf 14630469637) (lf 11476983971) (lf 11476983971)) (lf 140200551866551) (lf 136903762043093) (lf 61030076833839))) (node (node (node (lf 647215) (lf 17249050861) (lf 647215) (lf 647215)) (node (lf 11879686315) (lf 15704342545) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 1826911)) (node (node (lf 14429708439) (lf 3326223) (lf 14429708439) (lf 14429708439)) (node (lf 103915996881045) (lf 16107651130) (lf 103915996881045) (lf 103915996881045)) (lf 5436448843) (lf 9445746397716005191840)) (node (node (lf 14832607389) (lf 3162451) (lf 14832607389) (lf 14832607389)) (node (lf 68723570860085) (lf 136354743648356) (lf 68723570860085) (lf 68723570860085)) (lf 5704933395) (lf 1117024664621449416)) (node (node (lf 125905692565667) (lf 17046683653) (lf 125905692565667) (lf 125905692565667)) (lf 106115691323553) (lf 16711950553) (lf 140203773485287))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x274c075802b004e009425a84771986275c2cf8c0713be17643518c7b13c512fe4df8c1b187e306c2f584bf13ae273c4df80eb199a0cec4e38c4907a633c2666c9cf069e333225fc9bf183612fc61fc9c3067a30fa25fc9cf069e12fa614c193062e30a2661c5e10ba930fe4df8cc3187e275a682c6ab0df5340e6198c6d13ce275c680c4690bee2e92666c0eb0bd633344f58cf98926175266fc7690eb133364df80eb0052009466689c7065e083411f4cd181d600a401382f5184a337a454cc1b01d626e44d8802311520cd467c89d7137e0cec19e89c71386273c624840318da276c680804d19a204c2680c9b9136222a460d89bf0676271c4e780eb067a270c62483d307aa02542f5848f0ba933fe0ed830299a3179c4f18c6319a133f6207830299f322a419a8c1b01d633e267dc6ab091e175a67cc9bf06760cf44e389c3139e312407283f7060933de3fb8756915333dc45489c319e6271c0758c25139632844e74cf79152270c67989c70692273a61fc0eb0bc2174c33f8c3e99e700a40138cbc987f03ac0148027004a0bd4612823f05a2272c10689c706660ee41ef8c3e99db1e8439a4cd5841a1d7a646c6810da131ce23485b2915332346768c7318da275c07285f313c627cc66a88a9138d33560758cd5065d334e1df8c9e91530c141bc8cf313fe22a44fd88790c5a334a67ac9ef0f46279a679cc9f139e0efc1c689ca981b00ac0128c0c98e7276c2f385e113c6275c6318c7299e326e44d88c0713be17542e986b90a9e0252646cced01d6323463689d701ca04b44e78cef881e0c12646c0eb0056009c4ed84bf13ae32342cf89e30c7a31ce4fd8c73139d12fe07589b91362008c072812f0b5e175425f804c99db0d3c4e74c43988633ae106875899d311a42d74ce786a6214a63fc35310a1306e4fb8c7f1836339c19a885299cf17e42f68ce593ae338e63689da99c30cd44284cdd8bda215263fc9f7183631fc4e18ce119ba276a66fc2d1139632844e34cdd99be33744294ce18bda214c63f89c319bf00a4013834d197a271a60dcc1b13ed330e0158029004e330a63fcc7f139e306c6478cdd8bf2328a63fc9db06a617b442a80eb18fe271c66a8bfc99b7336c4f54c7f937e27cc014802518fe08fa66dcc3313cd336604083c911f6268c4ac494f935a253a66bc4810e8d33564df820d188532462988c9099a721944ef4cd198e627ea631c02b004e318a667c38d060533364df8217188523fe4c888e18102238447f4ccb87ae27fc1dc8c9e99930dfc1b64cc78b021a043084cc5912616f425a4cc385ea210c2cd4c7b8c7a18a463d89fa998310e424f4cbf8fca223a65ec2d105e932ee1a38854997319fc4494cb78f8a01ba65ac7b5106d32ce0d582b707d532c61068332995f11a439a4cad8f921f2c0ba806e99571f1441e4c898f923222654c3d71891329e2408ca58e0e1d2a651cc6d13ad32861e5832c993f1a2c4494c9d89261d5a64dc2b7012932663b3884e992f1a643f08896992b0d1c4294c938d1e1b54648c533111d323e1a88852991b301c4ef8c8b8d46174a644c7cb00dd321e3b9884e990b10e42d44c838fb61d3a640c4650b5124464d5891098ff1d9c4f58217137d31f6449853f112131ee42f89de98f3020409f88f718ef26b44894c7588c6139c21f4c73917e27ca638c5bf0a7a223a637c3a30686106a636c02b004e31a2635c46b00dd31a62bc859a98cf0d1c1964c658f9e01ba631c63d0b3d31860ee826498bf19fc4474c5d8932176262dc5e5118e213a62cc5df10a5315e1a583d70659301e0158027180d31562ef884e98a71d8c42a4c5186a22142627c5e9109d306e60d89ce988b17946224c4d8d0a224a625c67f0ba531261a1832c988f176c622c6ad0ba5310e0148025047d310635c85d8987f224c4ff4c3d8bca2fe261dc7c3107930e61d2806e986f22ec4294c358f861cda619c707005600a43944c318c5a21e2617c47f0e8d30b6383872898570ee41994c29936e00044d78081044223e4498c9a91261309e1a58850984b0b4c611c029004e0bd2610c34b10a5307e2498c04983b11a426b4c1b918a27ca60cc4850b7e14fc3a34c1786a2305646288509827124c3ae4c1191f225a64d48968981f1c3c4224c0d890212d2605c5810d2612142df4c0986862ffa603c57b0b3530162ee85d4980722d42f186ad0e05300604088f511aa24f41604bf7805600945fb4bff874610825fec347065d2fee3b38bf99186213a5fbc4b50a5e12e249cc9a312712fd6169837f05e12fce168833705e92fc6227872897df1c1c3934bed915a17fc4294beb88d6169418483a117d30e7c0374be78af621125f2c5df0ba52f8e39c87370a4a1f1c0374be18e721cdc292846c97b715445ed4bdf900e154404a4bdd8e121e8c3ca4bdb857602525ecc7090f392f5e07880ef17ab086410d8bab975600325e9c0c70b312f460f1873a979f031c17a4bcd889e165a5e5c21706312f2646b800c978f081439d4bb9801a07cc5dc46618cc201ba5e2c5eb0ba92f0e47b8bc180b623644754bbf91aa032c5dec8d300192eee0068bb980b6234c4d588e8976f23d44d58978976b1d2c5b64bb3877e22425d8c4930ba12ebe2278b24975b13c421f4bab8102235c4d688f6975323dc0404ba7820217525d2c0e50b5d2e8e569833b1531) (ReplayFast.packedGroup 6 0x36fe3b7883c9b730c5c3a648f991f20202376ca7111a61a545488d590dda189c2f78667151a299405380a5150a244c6df4d638902170a489c7d90fea1b646b148d39ab229c42c086ed140a025c31388d31522183c308888f112616fc2e082a50a7a064c21680b3010223dc4d6891312de377453486671b722a326eecd650b2e056c280813d09c60d9c3c7884492db1d8439a48d390b629c42c085c10b7e281404b89b90c4e2a3443a88790c1e1844282815d04fa14d421680b300b623a443389ab14ba234c4b68363001a138c6edc717108937661eb88a69ab329c402e806114ea19d433c8d2d0bc229b42fb8a65150a189c2c086810b7e120453e8d59014e02946ec876114f21b3c44785bf09521f6441c87a10f6e34a43954dd9814e02946ba883a910f029c05280a3111e224c54287d90772298445f88869baf16042e04dd5810223ec4d1891f0361374e3ec8838910f221c41c4dd18f8620e26e7c4d114c937364558a849b9703ac18d46b78d6e2a126e4c0a301420d4c2fc8db09b8f03ac2e24dc58f421cda6ddc37910f121ee1bf88788d6f36ec44d86b71b76189c43d8a609b7f36a441c48a590c61f5a43dca8d014e02940518dbf069e107c21088a506f220e43d0887a9b7f2a3405380a514aa36fc45283d1107229743d08dc386fe21f26dfc0a50146017c02e8dbf0839370654087ef107136fe43383b49b7b219c52e46d98fea1fbc53e870f15011ade35b86d9010e020c32e86670d8136ee35b86d9010e020c36386530d9136e654280a7014a223c43a87d90f4220e26dbc7071a5d36d61bc84169b67028c0508335067229542f08db181ca04ca6d6c3b9112536a63d088748d6f2a1435b8da9151a2a4433f8627014e02940438083111e21d43ec87a110721b746d64daf879629726d6c6190d8936ae1a681309b531b6404380830cba199c3624da78e1e1d1a6d2c41d14c135b623b8d6c9b3b031c6ce4da381be0c2235bc05d00c21ab435b885b0cf136860808cc29b3f03941ab4d9d888216ba6bec1f117dd1b66030805d1afa1b6435686b70ce91b66030805d0db2186433a4d9b8bda339a6ccc7671075364e3d08724982330440404d918bd221526c4c2170e9136161688844987707c417846d99afa1a8c5388a690af61b7436c8d85014e02946c48a5514c2364452c82d1108a364c53e8d9915021c2453c8d9518762a126ccc85d1b09365e3db8a849b2b1d845424d938e1e21745404d91814602846c7c1011b1b0d240984d878146028419a8d869b17218452e4d898dba3614442886114c2302605280a3010a020c60483ef0839361e0808130981302940518c089b0b35f4030805d0cfa1a8c33d4d8382c21b426c0c4770b7d35fe2bc8d0c9afb021c041806100ba186433d885b0d91221e443841c9af707c46164d798eda2a126bbc7c3150935d63ec888e9ae70de41784d718c4e1c026b7c5790b2d35b63ec87469ad71c243d187269ad334245324d67950a23145304d658af216626b1ccd714f93586113875e9abf089c3ae4d5d8e121c9a6adc8bd1509356645f8a609aaf1f6c3a34d558d16223a6a9c1f114a1354642888c51509353e1a383029a9b12043a54d4b87720efc20e839314b935263ed87489a8f0d0c2104d45889a1c926a1c58311a9350626f86169a7f21945484d3d90be1b22694ca5103e229546948d3b869e298269cca751a6f18f443a4d35917a2222699c85b151934c63d188769a5f085c3a54d2d90b62a42694ca5103e229540f18a811a522a343d18d2310ed34ae2be857f177534a652881f114aa078c18183a314c1349e38487a508a21c92692c767116e2142691c3790605235e4d688d69793039430148d991b211245e44bc397860202690c2d10635347e3ce87970a0a1382685c0a501460ce46858a609a3b03ac2ec4d1b90722a1268cc8e900b5345e33f87009a2b22fc5424d13906e2a12688c3d10839343e4588a84977b29844648a8491ab23545de4d0d890216fa685ca5907ae107a684c44f0e49341e44888930a7e1a44681c0810fd223f44c789a48497092c12786110c1e04dc09d84df09b62eea5e2c101178933de4d5896c876310ec28b8472875f0ec403483ae9957076c1938306987315b465543a7874e30e2678c5210a3a1cd2668c7f9044a1d62666c1c10cda1bfa665c49b19ed3316293806f0cda1f5a63dc1450c49310e291846c9853126461487570bb21fe43fb8109012930a600f84990eae1d743fc822a98372dac2f28b4c981b148c23948a98ff220ea331c2d105a62b444338aea8cc3216c42f8b9f0d0a2d9225fc6630cc1015607589cf183626fc02a833d13860cec4e38ca913fe31241dc84bf13b600ac01288a9198a274a454c0eb139e306c4df8055067a270c19d89c7195227fc4dc89b118920f4c1ea8095077212fc4ed88a91126332c33f89e30386158c5efc5fd0e0526de1d18304925b12443ab405580aa270c4e78cf3138e0d246684055897e276c4df8bdf13a601544db8029004a00044d7823f048630345fb8295058224f446a88f5125a0204078822097bf273c25f89db18da275c2fb834f01d6039409681c313c606dc0d7812f137e340c4f58029004a08fc121820d052a2f7c4ff8c931852327a5efcbdf0ebe26e44d88807100a02525efc9b913622f7c2608c42987f1fd43ab44bf897e)) (q (ReplayFast.packedGroup 6 0x25be4d6898492ab26b44b74937935a24da493c9ad124d240e4d6890291f726ac47d49439356255249ac9ab126924264d589088e33264c38c48fd932a1c622c5c9810b1523ee4bf858a91e7260c2c542e392860b8a040c8fd010123be47d808080b723cc02d48ed91da016a46fc8ef00b5003646f800c91bb237400648db91b6003274ec70917cd2fae0198bea9d371c1c3a34c29803230a25ebc03917ad2f5601d8bd49c6f011471b4c0987463022641c70f19053a661a48e2a999b23046664d0b866a342a679c33919e503d601c80f48583027416041b1813606c2068c02701a107e601481f883eb00a40fa41fb805207ea0fbc02903ed03ce01c80f2843b00ec10e421f8076087a110c03b0441121e01e8486891300f4244445580561152229c02b08a5115e0158456809700940254049804a0122069c02701a5157e04f855e8abb027c2ae40cf804e033a6c8c7711b213a5e1a88cce91a722ec4694e23814e388a443c761110d33060228cc0988700cc6214c0d8066303224ec0450939128602284a089470114251449f808a127a238c03308e1013601f804c8aef029c2bb4571814e15c22bac0a70ae915ce053857281d300bc07442cb814a0b2a164c0a505910b3605282cc859f02941674bdb808a2f6a118c043046108ae021822a82170104085446d806611b2105c0310415071605181c4845f010c117422d808608b2239c03308e511be019846e88eb00cc23a42078062081a104c0310411081601882049c1f145c7074e279c52389a1d8c03307613a560e187009d2720d42a3883c9d230f144484e8f8d2a2cda73ec16d083523de2a1875691d73a043f0808111ee26b44758e7d0f561ea402d4e8d88ce1cf2745c58116693a262b687009d0f1ee43dd806e9d0b059c43c48f591ea0202725c4811c953a0e25685c49b4f12046d34e818c8639fe1c388789cfb21dc43a8387070a190402d4e7b854a0a8c18c4e79878e39de34888929ceb059c17948f180b6263c4784e738d2a39c62c085be9cdf20fc3924e6d8c5a2cda735c8350a4220ea734c1c10839399e3838b3a91af235c00649639352258a732c297052a0c62731c0c705e525864d689609cc3180442c4e5f8fb2397623b87569cb718b443a4e598c02215272bc2190e261d2272ac6851ca71f6c4474bb78aba2edc0404e4b9c961d1a728c37910ed393e279843e9c9b160459b4e4b907e170a724c86b167d391e464856f107532de23387348fa71f1c65b47d18fa201b43e949679356259a722c7270e561c2c2294e43918a2d02720c2d9077e0db271fcbb315a538f6113833287d3069c0d58be487cf0fa404783e69c7712042e24dfd8c8637f443c4e39878e1a7c4494e37893a150c2a888369c6b19c4337806e9c6719ac336806e9c6310241fb832a9c5f01ac03683ac9c5b06ac1f54e2b87aa03f41964e2990ca21b45824e2796d2219c57a4be197c2389601987389c4714842b84e218e0e342270fc44f1645326e0218c9a9c3b00bc01985ae9c372bc45778af51c3315ec5e64c878bd2321a70bc2870759385616982d115a1384e2ef85ac9c231c1c3848b8491eb26ac47a4e0f887613da69fc02f006616c2474c6ed1a7e29f46f98a8d14f20174376862711d229d43298a690af2165c2278a6510ea2a143b48dee91d337cc5468a7900ba025c4dc86270d1621e443a86cf0da2355464f816304fa1e8c3d68c91054a016c3f488e9133b26ac4ce4e0d8ed22a12705c08101e623ec4d1890e9c130b4c1784e0787be0cca702c8ab109d38063ed8d549bcf1e8c43a4dcf814e028423b84811b9d32d61bc887c910f029c05287ed19690176376885f1bce221c5448a6d00ba01842ef85e50cf9379e54686ed0c4e379c7008a549c0722bc4294e0190da21ec52e4dff918a32626f3c88715122a145308da5918a323a443ca6d1be6221a683c5dd1761221e54688871b4a341c423805d00c22ef433e88cf0c4e21e41bc8de714ba21ec52a83431beb03941824de790da1bb26d2c887151a2a1437680a7014a0214043862710ea1e846d9883910d2203a683c88715222a3454286271a0e029c05280a310ea21e43d0837910721f6444883b91b4936ce05380a50f4220e441e87ed0ec237fc5404d0794b22a34542805d00c236cc6fa8de7110e2a44376865314ea189c43a8df70f421cfc5428a05014e029404b83bf05b22ecc18c87d9054620dc68387611bff1e8c53c4dcb8772372a6faca59110e2a443768df5077e37da6fec1630da137ee38787db1b1136ce542805d00c236cc6f3cde70cf937e61848a549beb29f44438a911bea1bb26fbc86d14b937d644887db10d22a026f9c85f0dd9221e43286ed8d6e029c051805d00c21bb444386750cf6356c3814de99aa60bd2443cde90cce29d4538885b15221a144434df183e20bd2252c0a70142282404384d509ae116c2524d4b814a028c6a54def814e02943d087a3106e1fb45404de98d6e1bb402e80611bd1361e6d98d8714b137b61fb83029bd71f644484de9814e028c33c8bbd0e05379e4648a609bcb21ac5404de38ede2a1260ec0a7014230726e8c0a7014a37426f0c76f195d377e3e180a7014a22dc3b6883c9bbb1a144474d5988ee1742376cd590dda179c5364bff8882165a469c0a501460d445ff46ed94e2017403088d30d2a2a44376885b0cf5) (ReplayFast.packedGroup 6 0x2d345ae8f198c52160442285971aca183c21580cb0a0216fc78c853508aa257c4b388d50e26122278cc5bf09521b3a785c3c11c153c1e48688f899c30b4c783857b1e162a8c52789bf141618a442285970e0e113c3908aa715363c0c3b58ce09e1715ec7708f0b1e1e2dd478bc2d31e2b21143848f1390ba2dba788c1b111be247a787c6290af60b4c4228c070b2e359430787070e161c3422780cb1e1a16fa4b9c1b109c625cc48f4f0d807a14d4244800d12d53c2e0f8857b169618a45138a6b13b60b4c4228f030b2e1c1c19a844f169e2c84784c76b10a13c1e1698b67169215e442287091e0b21745b04f0385a6211417a8e090e161c3406680cb06f6235468c8ef18c763ba622885969dcf3b9c774885b17393ba67738ef11dd2216c5814ee99dd2216c5a24ee99dd2216c5664ee99dd23c0c782885b16e93c162bd86291e0a216c5c04f059dfe0b4c19e81f118da165c2288449108a3594178870d0b7e1b3c06680cb06f600f404f8bba9e07216c5ab4ef19dce3bdc7788af715ea1a045794ef19de22b04780cabf0d022af2778c2d31de13bfe42d8aae9def2ce459b868116693bc64538ee90af621147788b6b0d022d32778c7070e123bc43408b6d0ffe2dba778cb510ffe2d3a774c85b16cd3b9e7708f011dfe3c047708ee715ee2bc450b8a5b156a2bd457986290af637746b286110c1e170444986cf019a032c77b4ee79e023b847738ee906923bc2780cee1173e2e0c5bb89ff14962a3c5588b0516b22d1c5b48acf03e21604314833d05a6165c42284510892166417886110e1a02b40ad837b17753bc67788eff96862dcc5218a8716ca3bec5804efd923206c277dc89307860f0477cc57b0c521b3c3688c9111de247c0d881590c213bc67788af715e2285c52d8af515e618a42bd8ddd0b32184430785c111261b3c3688161015a3bde0c6813d0a5a0a94779cc7717513bc67788ef315462a9454e8a93153e2a8416985811deb282c4df8a4f11260f0c1e08629108a1664308860f0e161c3436780ad0a5a2eaa779c33d15762b0455f86290af63774308889302720f047794ef19dce224c44783c307823bcc1698c251de22a8c5528a9d149e282c54f8aa10b0216fc314860f0b82211429e85970b32109c055870d17553bce55d8ac1141e294c55f8abd0c5215ec2df85990da2184429e8161015a2ea448180ce9de3224c1e083c3111e0b4c7788b3b146629dc5b58b4d16ba16042df8629108a183c29e86cf086a1e3c27f8ba912aa138a778cc2505a6224c1e083c303e20bc41bc837d06f6106c20c81af057e08ec121820d0076026419880eb1de22cdc6eb8b349de33bbc5ad8b4b0af61702777c6d1192618ec5e14ee79dce3bb654c833d156d3b9e4498b0915322adc5878b1116162c342bc8ee69dd73bac19d833d15653bae549833915293ba6754889315ae2b6456e8a9515662b7c56d8579067a3b9e16981f10c520bc4772c35f0c213b867708ee316b61a545a54ee38d0a1a2c5a44ee196ee2d643408b688cc319845b94edf85b20c6276ecb730c5a2d9276dc6bb0d7a006276cc5450a9e135276bc0e707420c1276acae30f462b7a769cb770c5a2da2768c7d300de11ac39d4ecf856a0ae40f04ecd844a1d7a765cae716023aa45cf4ec98ed21d5a763c54f0a9610fa762c06700c619e469f4ec3808a01042ea4d498e1e3522760cb6f0c5a2d8275fcebb15d93af61df8ad29d773aa45694eb59d6a3ae65ca87a317053ade7548ae49d6b2e547568b829d673844758c7a30e493abe4d589931d5b1c243924eab971e1e8c5be4e2580623892754c3bf11253a9e5c18ab1171a36dc57546c3806200bc18346bf8d86024435f4ea58142013274fcb6b0c5a2d7250cca191d3e21d2751c5af02fa16a2750c10706593a7e43b837f158218b455f4a4d930618b44da4a35803628d2524c06b029d291602280430ebd2906422874b147b16ec18e4a1d83ba287251cc1f117e928d606f8a31860e0c1414582069433286443a4a2d8bea28a63b58854944b17d4510c77110a92876140820494332bdc3168af4942b07bc5f7402193ea0082508c9dd143128364ec8a14941327445084a07939228324dec9fd141126d64f28a06936327e44d849ad940226b24d5c9f1135526a64ea89a8934727144d1499593da26524c9c9e91325263e4e0898e930b27344c2498393c2260a04ac9bd012926064de898092ff26ec4bf403f805a00fa01ac9b300692576011895c809b00b4026404b8132012a024c0990091012e01b804a809300dc0244095936a025200cc0190129005e00b8094802b005404a40219482008250cca29004128565128020942328740104a0d942a0082504ca490041281e51880209363291401049ad949a00824d5ca3d004126a65108020934728440104995947200824c9ca350041263e5068020930b28640104983945a00824c0ca09004125fe50380208117022c010408981120082022c0450041010e0218020807f00fc0104035806a00824aec9b100410236046802080830104010405b92ba016a006c95d0019248e4ae89228103263c0404975931e25d2490c98f124123be4d188ee91bf268c46f48dd934623724b9c9a312e51c664d4871891b726a446d494993522522494c9a9125124364d4890c920b26a448248e79352239a171c9ad05c5))) (q (q (ReplayFast.packedGroup 6 0x3e341e183c10e7e303c7c94f8d8b020b4c44787d91f1a3e7e44787d91f293e7656b8b0916823e6e3e188350eb21cdc163822704093e367c68b870c521f0c4198f998aae1b3a7cacd810ead3e467c88ac1157e3da47a24f9185a63e542c08f91108a16fc447874116da3e5e3b08b709f2b2cdc2bc88450b7e223c3a08b5f0ec22d8a7c8c2d30b02224c7c883c307821cfc607885d1f273e3451d8a7f1df13e46169889307860f0442e8f910ec22d045418a3f1df13e467c68a7b146e3be27c7c35516393e3659b8f8b967a3e2659f8f878b02303a7c2c35516193e0e3008f2a9f0308ac00f81db17c13dfe31485989eaf12045964ddf8eda2e1a38cc9710e32377c7ab4f7b9d522ba27abcf7b1eab1db45cc4ddf9ea23b847ab8ddf1ea93df609f80d1120a24527bbc3bf0635377e6ef8f770ec63dee2fc884e9ef3154424e4f779ebe1c3c4f68a7d16262e1c3e1876d0e6a11ac42783a70b4222226efc5811ee21f0c6ef876d0e6a38942358f7719321684444885d074e2c527bbcf6f1a1a3ddc5838b1508d21dc43de87349eef3dcc2fa87711eeb0d5442c4f7390ba2caa7b8c85d171d3dbe42e8b849ed71d8c3ab47198b1a25c438d8ee10e322d9c5ba8acd173a2d5c5578ba10b020b4c21888448e331c645678ac1157e2adc56489c514aa21745638f690f861cdc39a846b074e22246ee8e350fb20a1441a4f699bba1f6c564876115891c66770871916b22da42c082d3108a16fc23b8b1d1e2e1c3c5c68f6917361f0c39b87570eba076c7b54f698e1e2e34773c76117351c667708719111e1f6442e8b510fb62d4c7738b4e8e333b847b48719111e1f6442e8aa90e1e2a9c7738aaa8e333b8438c8f689edb118c21f4f6b8f861fdc39b8735040a11a423582c70ae220f238cc83f0e36223c3ec8f2f0e3221745b0870f16be2d8c2df8f158ec2397238cc33d184a224c1e083c3111e20fc2c68431145e29cc42e8b6f0e2a1c5c3c787e10c2e23e409d88da88630cf4612889307820f0c447883f0b7e1704794803d08621d0429e8f3911f2079c78a87189ed30b4c7b48f5915413da616988450b02160c2c289df145629bc449888f07860f043ec885d16c21f6c3f08b6316be23e43b088db0eb2079c1278f67841a0762797c88f0fb23d6c3ed8b9717123b9e3e187610e6a20cc3ab846908d6150c2b849719dc21afc1ac89711dce2e045618b831e5e2d727aecea9111e2b7c588834b10ba21445bd87db16fa1d9c5bc4f2f969a16041698b6b14ee28cc55289e70b1a21142df85c11126223c29e843103260f0447c8f3910ba079c5bd8f1591b61e3c7974ee78d7e0d644b8858d1dc23b9c78a8b6716ea2b344fd8b57155e2e842c081f11eb93c567708f1516aa2d6454f89db14d6289c55e833d03e20b4c42e82f11126223c5a8837d06f60f0c1e087090fc23d1e3938ba90f4a2f0278acee11e2a2b3c56089c3141e294c55f85811e8e377442282df05c216fc2e088930a7a064c1e0836711f2185c21688da9e2b3b841698f151ebe2da44ef8a2b14de2a845b281f1067a21745b0872705e23d96449888f0fc21e943d3837d1ec70f0c7b0c3c117853d7e1698f598b02211278acf151dc21c2478b8f050e123d6479e4f5d8b7e170479c88929eb721745c84f5983e21c2441f858d10ba224c4f785bf1e72170278ac2d316b6160478a4ee79dc23b9c7abcf3b16153b9e7738f559e762c327a9c76710a13cce3b98b9a9dcf16047998ee69ea33cec55b4f4f9e762c727a6c5f91e930d344294f339e662b3c5668c9f077e2acc55b834b10ba21447a48ac69e9703ac1964f49911e1f6c564876715893d1e3848f4590ba2b1a7a1c13b17753cf642e8aa89e673ccc79e8f41993e2e8279ec2d30b023cf44224f3f9e762c6a79ec7091e6a3cee2fc8f0c9e670b4c2c08f3310893ce60c98f29007a0f04447853d11de23d4483891f1e721844368813703613ce6169862f0c5634641bd82f701560342799c7071e662e845c583bf16362ba41a588511e6f1d9c5cc4f338e123c5c38487071e663cd642e8b149e673ccc1a5885110ba2e143b38b8e9e670efc42e8ae29e6314f46814f2f8166185a796c9a50fd13cae3b5884e982300f41e0888f0a7a30442444f29813e026c36a4f1790ba2e52773cb751e2e2b0270dc709108925c64b883b91c363b9a670c61119c2183a793c34d0c02214a792cb6b169a1a045ae4f2394e2006400a801713053c661698f189e07277c5158a6f15422d940f8833d1e053c7e22a800d12c93b9e7738f1e9e430b4c4224f1f9dc23c3e4498b049dcf3b847738893168d3b9e7708ee711262d62786c35510a53b9e773889316d13b9e773889317053b9e7738893159d3b9e4498f0f16ed25c677389711c37216c5a28b0316ce2dd45668b5717021a04787424b84961e5a4b8cee112e22bdc57889cb142e2be455a8af515e618a42bd8e1b0b2e3594308860f094e112406680cb19c13bce779813c99c316fc2e08f1d031a211409e82d511b624520acc1870166056409e49719dc2338455d8a9315822b0c4e18a0f14a62afc55e86290af6165c308860f089e11442248137027616fc29a8f1d108a0b7c46d8f0d12e223b427187a714293c76383870d1e1933861698ce116762cd45a28b370b0221143848f1b90ba2cfa670c2d31dc233844f38a3316d6) (ReplayFast.packedGroup 6 0x3f243428f8516c93f3e1e088910fc63c127e6c1e703da34aa7c2c6850bda3e144294fc991260ee41ac8fc91d963e9c58c4fc986b217b44298f4906aa3afa7e2c57d0afe23527d7c76d16c53dee2f68f0c9eb715ec7a2c629179935061698aaf153a2a842bd8685111e1f646a08aa510ba2aa46078aa715563bd63b08c9d19963ec47d94d418d0a15ec77a4971820204b210fc71912e2087c5ba8aa316d62b040f882d31a822dcc19e885d16de1c247e14d418bbe214c78983350bbe0b4c7e48aa2843f25c47d7821f15862b3455f8f450d0a2a4c55b870914a6283c4e188931d52223c1dc83c307822acc3f088f91a820b7c0f4824f03b208341a4832a9a833cf442182e106ce350446d4f3d9f36211447dc58911b5087e7d789710e32087c47d8f3d1ef63d6c0f8833d05a60bc4449835f1f8a2d9c2f08d9c9f9707c43838d7d197e1ca45d4850f1781367617a80c70b5a3674313883f0c213f160f8833d0bc20bd406385ad1b3a189c41f86111e091ece3d9805b13353cf679e8f7b97023dbe42e8b7a9e7b3cf47adc6851e0a2d9a79ecf3d1eb62e745c585df19322e627adcf5b1ede177c64c8f709e7b3aa479e8b9d16362ba42ef8c209e7b3d6c38381f105a63f1247dc21f1e7a2aba10fcfaf12e223ec5528aa10d0a282c4df8a4f1caa3f2c1868ddd1ef61f8c498821f0e120b4c4228f9b0b12236c0f5824f03b13f2e7548a949ef71a146ee87e30fc223e47b2c3c3112523ee7d789710e3223ec5b38b810d0a2c6c4fd8a8b148e3d745ce85df10a60d2c7bd4f5d83e21c2419e87271eca382247dc2d311f63d743428b5d16ca1c240f88fc58bbe214c19a8d9c9f6b29ec51b8bc29ebb23ec7ae8fb5066a0cdc62c8b1915ce17840808fbd0baa153c74c86c49f6b07c438482d31f853d767ae8b7e91f70b4c2c685b5067a3ed43428b5d13be29bc38481f1108a1c9c39482f105ea02c43d287a708520df447d8d189f6b3f142ee833d05a6223c3ed8fb51f931c247e3c1f11b393ed65be8b790ed23ed27e2c33d05a616342da88931d52223c1e183c10fc23f145ae8a2b14de2c8c38481f111de211439482f5016211142c54fc587723f1419e82d30e1207c439382f10f421e141bc835f1112189c3094fc595be3e9c5884faf92e23ebc5b44fc38bc236727d7cacf17423ebc7a78b9e9f833ccc5994d9d8e52367417a4fbf818e16ba7d7c2d317062ac40f88a8f13fe163419e82f505e23c5c1be837b0e121c9c42287a50b1229c6476890501a125c638c89710cfe29c45bb8a2f16ea278c5398aa316b62b0442e86990d362dbc7d78d071e322db27d7ca7514e6278c5178f1916da2dc43b08faf161d3ef62f08f2f8202174a538c9710cfe1c64797868516ce21745b08a711a0e17745af8d598fb61c3c6ac874694e329c442e8b611f7a2d7c5b187611f5e2c327dec7db0e1e1d1c7d5c4771f5317842e84f2f92e219fc38c89ff14962a3c5588ba116d22b3c42e86830d0e2e547978d071e322e32797cab1151e292c4ff8f191e5e2e327cdc7151f2f161c4224f9183621b5a78cc2d30e1e21142c485871dce1d243ef88f911b6093c0f381d89dcf08541088baa92e33e4438c8971173e2ddc5588ba1159e21745ca8ee71e322b3c19e8b9b05a62a4450087c30e6e078c1788b1d06f222243138e350d9e0b1c2ab883c9e332e7c558833d05a62a445008f9708d217742d78f19018e38d417a87cf17a13e5e5cf8ab1171a1df458e870f05a63e5c3a3874908ee085c6d08aea9f2f1f0c19e8a9114021f642f08f190c4e38d436782c70aae20e2773cee71f6a3cbe7738f2f17353da62f085a89e5f2a447d78b1c92e31c644b88b7510ba2dbc7978e5316d93cbe7cb8a75111e1f645b88b0f193a3eba4b8cf910e3225c47548ae911260ee47d38b1a92e325c455f885d158e3da47cd49719f523cbc4b84f358c563eea4b8c73f111e25c43ec87db0f86374441988351e6a0b1c7128faa9e5f3cbc7d44fbb8ab61b3a797c73f1126223c4b883b90fb21f6c7978f351e7a0cf46e882d30bc2387478c86271c6a221436882c7035e10727dacd07183e32742a981a90d893ebe71287c319961cd47d8846b107a0e9c1638e3511113ea67d4888f0fb23ebc64e87571c4a1d6424d84991f623ecc7da4fb98e721cd47dbc28d04093ed644787d911260ee475b8b17044e29141a48ea09f671f0c4194fb199e215c27d7c88f0fb227b453e8b1312e21f0c4198835058e3eae71a8cf1074e222278ccf190b593ea62f08fa90ec23eaa7d6c5a9111211ac1d34fab91263adc1dc8b1702020d242ea875306613ea658988931d520ee45708fa786923e96080832c9f470dec0f682f09f43090c12081c904413e7e4b3895e9f231c642ef884f0eda2e642ef884f0eda3e445cd8b630d0a2dc27c8c5df109e1db45cd85df109e1d8c3b689709f1b138c67b8d189e3316a4063872d05e63bee1bc888892e3223c7b887db170d1c6677089710e323c645a28b6716ea291c5458efb17413c6638d8ee11f1a2ddc4ff8a4b16b22d1c5b48f19159d3e367708f8d166a29ac5138b491df62d2a7c6cee11f2221747c68ac71f373aa44478ab30fb21f6c5648ab71f362b127c6cee11f2221741698fa10b023e345b78c0f1f3e2db27d0c2d3166e2d842bc8c0f1f3e2d7a7c9ce5f111d3e3616985811126)) (q (ReplayFast.packedGroup 6 0x2b1a064c8f517523c6c80a85990b2e11442248d190192235a80fc769193940763838bf0a037346422388d6a03325545d448d9a02e211439482df11b1405e386870b11ad404e3458fd88da70014369885f16e931e63ed8b6e8da70014369901318f22e8280ac57d0afe235a800c77317313d9e0ef826298f32abc7b38337067a2e7458d8ae905a63dec6138b570af23d5463c8b809e170f0c7854c7998f221127ffc44f0b353d9e3028f67155d312e0758c4a9ecf2c6c4fd8a8b148e23f470489fb15163bd452388fd127a0f041e18fd71dde1a3c5d48f1b11ea34644718fff077e2ba41a483b905a60de47b388450832075415f82390b2e112c02548fd9dea3f5c0f388fd20020f0c1e0888d1ddd3d9e2bc8b57107e3bd47eb89fb1516291c169893d07720f0c1df83c106ba3bbc574868f069204047ff8f670661404e42f8004a02311b439d500f8af22d62806cff5044e176435a8fd099f317ac67c4ff5844e126c7e84eef9fea06c4777493d85a60bd40658ef51fae308c44888930d221a3c8038fff11ea2ea44718919127a346463b8f1b036204fc36b83730ab6074402582c10471402e04c809d048540262278597107e2fc2803c299054608ea801c29f178523f6449868f0d2222447eb81e700520b4c80181ed03ce07c401482d30c763c6c7e688f1175221143f187e7053e23f4215836b05de166a801cffb200615f42cb900588562112801c8dd11b6245c47c813f053e0dca800cfd7111e2244348868f07823ffe47a88f91752346478d84471ff6236a7fecef51fae273c50d8a5f112238fc1e088f51752246468c8f1b0362040436b85d30ab617ac5834ffb8afe032c2cc44478afa111c2cb4ff9863639ec783cf0701e93fde220873a9feb246448d88f51e363fce64886ce895312a436a4f2793923c9c4ea4ff19ef62d427f7c44f0e553fb63b68b169fd71db44fa4fe98ece27d27f3c70916a13f96227859e9fc73dec4ee4fe18f8628fa7efc5ed1e913f763b688509fb315e42e04fd785a60df479bc0cd05e51b4e0028f3710be1b4c5d04fd5833e10727e8c019002a010a369c6d3046b2abc5ce868b0d1e1a4433f833d1e060b4c7e8888d046a0df4179815b06d908d65ab8aaf173a0cf45458a47168a08d417a8fd515d20c6c73d80ab1752240c0684fd596ae3ef45a242358fb22abc5ce833d13f62a2c5238fbd15d20c6473d820d042e08d45d48b8b1782341c3af8b3108ee156c25b4fd196ae2d145d98fbd15d13d763cb85050f391b4e5578b9d1eba1b4c5c04fb78e721cd40ed8fb68da72abc19e889307820f0c4478f030c0a2a2c52382d31fa23f6417882f303ce1b4c7ea8b931fae2ea465f8b8b1fb62e627ebcc77126e094c1b880ad027d3f565458a470c0a1f8447a89191fad1b4e44983c10786223c5458a4702ae059c0ad81611faa0dc43698253192224dc5d44fd991260f041e1837d1fb13f4655781e31fa21f645458a470fb61f845cc8b8b11ea1d8449e87590582083411d4fd9911e3f6465f87e117162e645c98fdb8f6a3f4a7ecca8b148e23d448c8fd893fb1f644fe87db1faa2e645c580dd0ec21d6439c822708c6010a7ecc6051faf06c43274fd5951a27f43ed8b9917161f4c7e9c7610e6d3d765ce89fb1516291c7ae8fd190d22e4a7e7c7090f4a1e5a7a3c7090fc63d1a7cec1f11c113cfe0f8872a9e6f001442f8f3698f31c1c63c4f379e7e2d12327c9fb15161b4436a850900b6262c3274c799e6e2e2a10fc29f18f1001610f8005159e3e745664fa389262f127cecabb15822afc314857b0d0a18443078893111e0d9c422885d0f1e2b1a77cc3670c2114b64bc855c800b087c0028b750a5a2dcc59c8b5b0af62ddc77c8f9d0b322d6c34d8699167215ec0658fa29f931a6c34c8f9b1f1d3e8e53989e3145e0b4c422859708563c4c7c7c71711ae3e3c5d44f9d96722d6c5518ef91e060cf453989e3145e2ddc1698f9d05e60df47b04f9d96722d6c5518ef91e0629cc4f18a2f16ee03347b0c57b0b2e18443078893111e04e428085391ec13be65518f0314e6278c5178b770c6218d45e08ef90d321a6c42e8ba916de3e3e1e08f858fc6224277cca73145e2ddc449888f10ba0f0c1e08b6f0fc22ea26a0c6311dd11c663f687568a5b001438c8f7b161d13fe3b68b70800b0b4c10f8719000a27fc5258a8f15622e845a38b690af618a427f8b9f108a16642cb8f03019a032c215852d0d0e21745ca871711ba235448f8f9d1a3114b6215860f0d9e14042968d1919ee235438b84e289ff17b47c78852800b087c38c8d411f0a001434286910d1e2cdc4ef8a2b14de2d9c77c8b5d1f9e2ea447c88f5123224f427f8f031e36165c2cc80cd17823e762838f909e3718fc31d8bc09e070cf477ac2d31f4513fe4738b3714de28ac4ef833d05a620fc2be857f11b6079c17a8e09019a16441bd81b117821b5c2ab855b09fe2c8c0258b6305821dbc11c885d1f6607445b087d90f3900166a08f1b111e001477c8b5d16ce1f6442e8b610fb62d8c77a8b5e9df30cf442382d303e23c0c4b9c2f50b2720fc2c98728800b224c1e083c31e52223c169857b0c523be4422860f0b2e1664368800500f21e3c28080cd12e53c6e6a08b451d52223c7ce8f1b16753e763ec885d167e2d043ed8b3d0ec23e7278dca2314ce275c7ae8f1a9f0b) (q (ReplayFast.packedGroup 6 0x1a2c55e85e11f7a2acc77590b185b20efc18d80eb0ba5427e5658ee51576294c50789c3158221e443a83810706427c44983c307823e4284fca53141e270c33f86910d162af47de8ab31dd60b645d98e7b1f213b9684f8abf0af62b04342863d11263b9443c50af8a2a15c2856c87910ea0e041c18f90a153295400a8019002e268a84fcac10c7a21d47f9887907020e0c84f88930d2222445298a0f13863e443f190989f233fcc47a90631232142c7c8509f94a6283c4e183c307822ea45e087a9213321a456344ff800a13fc84c8ed310f5426627f80052152427419e833709fe001484c8b5b15ba2dcc7a690a11671426684e833709fe001484c90ad18b2427a856d09d067a001427f90aa9cdb18f473650ab9dba21ea84ec4ff000a4274854caa3214f3164550509d89fe001484e908ba1162d6c852c37f05a621ec851c36d0c12224a850c63310f5422e1bf8e0903ce0b4c1798ef51f3a2d6c53989e3145e0d6450c887b0a2218e4478893b1332422c8268f9b0f61427627f8005213a316483dc9df14de41ea77ecf291fe61b4447a81611df9427e7a68adaa13b3164821ca6f1456277c8214a0389c625dc02d8a030019426680d8b3718b318b443d44ff89fe31645588b4721320cdc19e8aeb1e9a2e7a84cc4ff18b22ac45bb80052132426a0c6c18d016604fa84dc87b06fe0b4c1798ef51d022a3c4ff864111da24141b680ad01a1426627f8c5915622ddc8488004a12f21a45ca5095852e0902344c1970d122ea2849c18f207d42461bf887b1d0221dc320837f05a62a3c4ff8e091dea0bcc0f388ed11e2241449d80d1211702b40588371108a0a748304c5989fe18140028c5921162a8a847c2d306fe423643d88770a223bd4840815f06d9422e59c8b0f211a0cf4845508d961e2ce483f908b9e762dca840c64911be262283fc37f14e6278c169887b10ee39d482ec5110c92262c781805a98b313fc002905d20fe2a748408c591125421e00b898e98b30cd43458a9f20e631645565073a0e63baa840c8930d1e1a447408a0b137e293c801c37f10f621dc32082d31c120dac448827b200541fe83f9081066a0cdc19e90871125422600b89b0a10f4164841c5f910a5416682c8ae6a10341fc82b8e63912621ec31382d306fe1a2c8408c23206629ac7318e12a0673a04169903300720c6c50950818d1619fc84090831f7a29aa841c68b0cfe3a048198fbd144d415e841860510f6189c82b907b13ee421667989c6a107181443d862720ae224c33f868b20f642067de89daa0ff41fc83e50338d1e1a4443d86411dea2f048198ba8a0ff327c59a8f7b161141f653389d70c0a2d0c19e907b85a60dfc43d8e8106da224c3208691207d417627f800520ba41ea7ddc6411f7541ee1df83c107862a7483cca9520e6223c50589bf149e23ac4348aa8a0ef14f483ac5c50b7e02dc07950738cfe1a2c7de8a9ea0bf0f041e18a0b137e293c1bf887b1d0221dc704864104f6418a82ec4ff000a417482f8f4d1e763af282fcb091ef6417c59a5071815616142e050639782418c5d4505f8d162c241df8ad714ce275c82f83c107860dfc43d8e8110ee19048388bc1206d41c63d78b3b168241be3b68c26a0db0b1c41e506b8fb62e2282ec00509fe417419e9053168541a606385aca0cf246c5d481b10ab21b52832c1b70251414e1df8ae720b22a1c52189f707820f0c829505da076417452f8f3b14cd418e3478ff31922190478886d4a0c31e2c129505f94363cec511505d8c0a21ec320862706fe21dc74083c107860b4c6118e091dea0bcc821903f03ce34640638a2306e224d47098253144e1e1c6aa505b820204ba82cc67f0d163ef45aa503b90f6189c81d905785a60dfc5338f9d14ee026404f82f3018e16c4220846920ab12e45315053911e23ac820504390f6190474083c107860b4c1bf8e091dea40fc0f38bc111e20dc45d4893b0d1e094c475888ea077410c81d504787820f0c823504385a61a2c8288c232085414601e80390b89410e43d86411d02410a827c4690b5141367048ef52097079c5dd50438d160f041e19042a093161405985c0a07721ec3208e8107820f0c81d89db144e411e77a8bc117521a3c81b503b877e0ee4823903b14363e9c5095047939e3e9c4e3504588c616a281fc2d31dea0bcc46f80ad122e04fa81dc87b0c4e0efc169837f207e0f0c1e08e8110f6190481d9043a06e3bd45e0504190d22e4281fcad70bc240f673185ac8b17001c005858aa06f246c81b8ba8a0770f041e1867f0d1e3ef45d48b431e062f0281cc68f206f32440d886d489ff001427f901b16ed40d60c486d089ff001427f901b206140ce44882d306fe0a7c1b5503185a60dfc43b836b11221e1c4348b6ea05f1e44129502d819a0bda812c5ed1e5d13fe00283c3077e0f04812901b161e3dec5878add06fe13fc5b5887b0c8a191c5a58a7313c628bc43b87af1a322dc447a8b0f184e1d9c8148b6c90af1dcc42b4c718d3a31c2815c53d0b7d13fe27f8c26a0531a7465f50278f5e1eb45dd5025a04a406c551502587820f0c302901b145e278c5398b7320470cf4169837f10f621dc7818e091fae0bcc28881e70196164468c88ed11b6211448889350e2a04fc1298370a03718f443d4ff38d1e3fca369c8f520362ea2002c0050da6217c56650218e12) (ReplayFast.packedGroup 6 0x18b455f909920c5436655c83c10786294c50789c3158237f484f86270c8218f48318abb070217dc43b904f0f5e2b0a867c241047e09d416050cd87820f0c4708f63134e0e043f487ab10ed23f616c831b1ff215fc05580b311fa1662859c1012166126c2ec50b386923e941ea90b2a1930ee41df8fa7156543162f58f2ea13741dc0028ab721362b32860c71304221d22855c5a9214f10ec28b846ea13722fc56450918eca32ba83bc005046a41dc5588b1d21222e7c849c8c5173542465bb833d2036424484d508b90be2da283fc57b0b2d41f638a88daa0ef08d45d0800520ee22fc58e507b88f2411a83cc90911aa11e483a5077846a2e6a839c0c70b6141862ee85a8979f078c5e750578bc216b278dc65d0b5908d6002823514323c6c4628b0e9e3728645b841d783ae4182304c2d30c120db2510c6011441398e478893b06fe0b4c78d4d818af2360250cc2351432001454c88c51555286650c8235000a398c82b505f8e6e1cec3b8846ca0af415c80d8b08a0af231443d903b8c7a2d0278dcbf52126415a731ca1910e208d40028f1b11a240ec33f868b20be398c19b90cea0bf433475e503b91260f0c1e08ebd139e297c50d85f9069a21543b68767162240ec58950478b0616fa819c86916293c6e11a8a19000a411c462905f0d1619fc4f98a8316a63c6c7de83372065417e345867f077e3c6a82cc02700520bda823c005046a286482388c518b22d8a823c235000a28644628a3f118a411a82bc37103ce094a823c89307820f0c823888ea0a720fc3945047950627cc475904390d22e3a81dccbf11ea0dfc43d8e8110ee19043d78d18a06315e42df4a298c0228a26d5c1010bda36aa801c5e917613d464628b1a9433001450c8234986b23145cc4a1994322c6c45b8b169433231445d8b98846b08d450c8c351686406c5b94c35943208d461a90aa9e8f1ed439a4c35943208d45568c35066e2dcc82c9053112530d65b98c3520362d0a61acb73155a30d462c8b649dfb235c85b4a19846a286451789e314e62a8c19e908b0c0a3bf459c903107860f048114efd8b1a0cf4302907e943308d450c833d1dfa406c54e4efd94320cf411a90a7067a41cc19c889307820f0c83c4a19846a286450589bf149e417c4498c7d0d223a048014a19846a406c50c8efd18b241f459b4efda03640ea50cc23514321a1461a904320f530d62c6903b20ad28662c6903b11251afe3b08c3489ff18bc27f464f97221c245bf4235846a43145ba44ff826e1842218c6110a06185a11ac0051ea208d475484ff0b1a00142188a47151627ec55788cf15d20d2435f8fbd16ae411c32746bf9d522ba4557889307721afc7548ae911260ee42c686050c9e3e945ab464f867a2a2c523889307820f0c4478ea91e063bf432781b11232242483b88f493fb1f847a3493d818e0bd40f181f113fa2e02218c0050862430235fcfa50d7d10c600282350862224c1dc8ea92192286442f86bf127a3e941a48a5f139e411e19e889307820f0c77e90470c561b447f98dd4a1971b5428486d09e7308a43af4431867a08d444984ff0b1a0b4c002885f219624f42c08845086230942df85c103e23ce286ac22306553bf644983c107860b4c1be8ee51dfa0bca11ac4ff0b1a435411a50c9a1922b4a86bc2171dbd4356342800510be24f2869c1e721a3034417a4ee585a63b927a3c1f11e8d432e1df90cb219f2b4c866cfbd1615432e45f8f1b95ca3ef45a944ff800a13fc78d8b74a18b3c6c00250bf8eca327281bc70d0e1614445dd421f85a60bcc1b6836b0196064410f4f1b961e22fc5b844ff800a13fc78d90bf21893c6e3428b67127b2c34366c8bf16c513fe00284ff0d9a431449e90369dcb0df473a493d8c7e3d4444983c107860cf47818c251e523b92366c6cd10be2aba47ec37306da09c414f8f1b17511b3681b86050d9a23f45458a5f117e2a0a47ecf510d1e0b4c19e8f03184a3c6c47e83bf142642da366c6cd0d1619fc85d893d013229ac08085d30bb217ac777c477096e298a49ec68f0c0a0cf47818c251e3624f485b885f148d13fe002835909fe432c7548ecb152a2b5c52b8eeea1970b4c348868f0d16432c5278a0b155a2a7454a8eeb077e2ecc7fd8ff8a19740dc85e86051ea20b4c86588fd91fa00e401d8321142523f619e8c2511f9432e1df8ebd15d2432645f8ae4a18f079c17a44ff800a13fc862d0c1155d430e78585c0a1832aac45f8a9889ff001427f90bfa06e3ca47a88eef91260f041e1833d1e063ff46128ee59dca3bba27fc00509fe40de5a28b09117e2d0227fc00509fe40dc85ec09f01361b5a85dc85f173940de3028f51127b0cf46128ee511fb0cf447e893c9ffb0cf47eb4f51973a2e5c45f8b1889ff1a2c27f8b57161622fc5a944ff89fe0cd41a4888d0d1e1a4433f8ffc9dcb291c50cca1b117e28fa27fc3b91f49001600284ff159e3b945608abf0d0a224c1e083c30c5a0d6450c887904fa0e0c5298a0f13863e445604ee589fe00145678ee515763d4481b50b9870221dc139836aa16f0f0c1e08ba8a16b1ebc50a4f7785b23dda859c3d3215140de27f8005206e2b3a84fc89307820f0c43c88750d9e3fcc1c0850b178540de5658ee51576294c50789c31582427c32086432166224c1e183c1206e2f0484cc38110ee1eac84c50b38cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5c5848b3b117a1f0c42e90e1074a0e9c719856d0e0a1bec203840b065630e441c87510572154c40750e1917a222471982c7083a1bcc869cd7510713f2e19e83bf077244e4169800506b23f2c8348ae9163623240e18349083e0a1c1da866901c61c1437f8fa5223204b42b380fd0d9141a6333903c9f970efc1dc89fd0cce3f2a4fecae9163623248824971858e20e2289c3b905a60de44b889fd0a253f2e45e8f8f0d6e222464480e30b593dce26d8f6293fb0cf46114971936628145238a23143622f43338889191216b4325c175083a20ac382451387720efc1bc90c3111e0d7c1bd837d067a0b4c289864b216e3d8c48184310b12161c06890c711ad192e19e87e10a72185c30985810c4e192c49ec1f120d1192e7b984a71d4a452445e88890f863dba289c3b9077e0de4861888f06f60df419e83c305a61b2c4b8913b216e25bc32585131f9627f489e9147127a2ba27e5c3c1078623844d3888f06f60df41bc87e91f9644fa861cb4515ae2c24608c8bd2209144e1bd83c1078602044a082c106fa3d8c19e83bf05a6434c89e80c705ea079c44787db07820f0c47c893111de243c1df90752186304446d85851f42211425684ab0f061e3c28950c3877e00242c190c2a1a723bc48788e1134e223c3f490fd1f964384240907492e3223c1bc833d077e0f0c16987e10a7a434c89f81f105ea031c87e8ae9163625c45ab513f877e44fc25390fd1d4a45265748b1b228343d45ab50d386fa0cf416990750b7e242c48785850b06240c86988dc9ee745047b9904f1edd44fe89f913b21c2451e45e888910be1f0c5ae50e196ce2e048708b30a28b08848a1c2c1047545065c0904f166144fe5a2885f166d44f62d6913b8cce194c5b35069a0d20bd289cc0bd155509be0e5826f04a544a624485c28c13073c0fb40bd817a001430491289b8b078c6e25137918e1bea89acb0d225e2b6a899c8c71e7544c6584912f15ad182689a91330bfe2a0c4f9860922620dfc43d88770c8a191c77a88f1133244dc51c87b0a26f0b4c89646099682182419b8b1715ca423e4638f4c8c131b2c54189f306fe21ec304908ea26717fc89951358bfe44cc4495131866e44c2899c3bf22632b9458b912f918e3082894c0bd000a44a41bf82d30d962e5c51f89f315060cf47ce8f0310f621dc772851111e226643d8912b225b0dac3c38890a25721ec1bf88770a220cf477283c307823d8c34c902320b944a605e837f172e28fc4f98a83067a3e74781887b10ee224c4478ee50a223d8c47887e113321ec24b8c1c312e1449e313887aa24b18dc31c8f6292e30d244b850cd8b0221ec2df888f02ce18dc240847d2199448e0e186fea24315e454e511f8a8215ca88ec4bd087211ba88dd0f31751446632985ac91ff23fc350511786f23822879d017108902f658b80bd000a231c5cc90f31ef62d4a879c85d171e0b4c87991171c362df288bc8c721e621745c78c0f170e44563b1911386aa214205ec0bd1555444635786ab1fa143262209061818e166a608c3c3182102f658b9061219202f4002510f806e00ec519910d83e208fa885c0c7221317cc2d650ef8146029c02e87009f5b19fc7d682d318461b2c42e90fd165628ec53f8b3f0d321a6c7eb90ee9f5b199c7d680a3014e1c027d6c85d16a227c42ed8fad199a31963e68c64a20f402c0f88a76a20b070c881c349083543f642e885f16c13eb63338faca1ef112c25746b78d6e440a7c7c02f0066276433385b28d6f028c05386b70e0902f65cb8b99165a3e3c87e8b53017a2df42f3833d05a607c417a80c7150627cc51f885f16c644045a0900917e218c4385870d21ed02f687e8b53150627cc51f885d10be2e3c5b186990d363c645c385e710be2d8c42e8b8f0cfe2a0c4f98a3f05a6174c2e880eb093644145a0857b017a3f2442251058cce16a437d846b0ae53e3e75282d31d522b947c78b5321eb070c2f38d8e9f1f223c44983c3165a2a0c4f98a3f21e617042df884508f214f442e8b8f0f1e3e3c059885f0c2e2d8a830cb17000a418487a40bd8af60b4c065813b0179440e05180a70e05440633385aca1ff00f401c85c2a1cf238c02550618cfe2e6487e8b5305a641848738b40852b090c11f82950581439e2f1885d171e217c2e88b63092615ec6078b86a0c3199c87390611a0e2df42208d7b170d43f634a90f0a1eb432487a8004a1f7016c4be50f98c2e183c09d81370c622eea816c2d306fa40b287bc2d31dea3f5c17a8bbf1a3143d65cc889313ea2a141dc83bf15ca070c2fe834908360e941d38e330ad21c12879c58121e3217c5b150ef91de2ea44c686a10af62f04876c44b0c62165a864d0c9000943ae19e8b18a1d32c4c6838b0aa1cf178c872c667209d438e2f790e18ca6413a5d8c5e31761432658b88c1173100160029077213243244628ab6a1bf1d1c41f85bea1bb1d9c42a50c9a0ee2b22859c643215b0e0c43c509b9bfa3eec68c5099a13621c483b8acf14a6283c4e18ac1000a2b2c4679099219219fc348868f0d162af444890ad15663bac16c831b01d6174c47e85e1157542b63458abd0d2219fc5298a0f138642cc3f38fbd215942ce8598ac4a15b2aec31e90aca193224c84ccac121321a2c8648abca1b709ec43b50d9870221da84cc3c10786294c50789c3158243646fe909f1f76) (ReplayFast.packedGroup 6 0x38947529023209941a60e18132a09b0ebc56b83490386107c099828702f60ed2811c87b06fe189c19e90689c4b0d644388e25075d3ff634c8cbe9cbf1d8472f4d9d8a2644e40028d9d1ffa0efc1dc9023207f17f47314ffd9b3a0efc1dc9139000a3ff4811cb19119241e27fec5132046398e19e837f07820f0c1698f031ffa21ec43b905905e618cc32285910b2a21147b9903f1cc61e2c1b850238a260f041e1904d2142273c50d8a5f204541362898e25800a44e4464856f10f6189c656473d88da1cf26ced139000a36747124f8b867a3e726cecd9d077e0ee446485f31f153bd63f687589c4b144c1bf9139000a1b2c82690eb14be286c58c89cf1f3a2c4443d887717ea3bd4772905d224a1e840f1912b197e3892834c2d32079413689c80051192144c1df83b91f1641a443d8627209941e68828ae6a0d30cd40e1841aa09b0b4c1bf903c9f9300bc01985b29f17441456b4d058ace34124fec8691c1e189246cc5d50a9e3302289c3bf2272001428988d915d22c6c2ff88c3184123667c588d911860efc16989fd1822230c7c7904d1f91415622085a8a09b230c35b83a70ada1c14203885291b30efc16988d91f1717fc4618f8b1f933d2475e4f8b918632641df82d318422b8442f885d226a2b8c7b0c57b181d236646188d913fb17c42f28ad716122cd442f8c2710ba2cdc3b38f8a91b3230c35b8f8f2262440433388891912213c0ba88230e09144e1df913905a6001428988d906f227f45238a8b13f62ba458d8b9d067a0bc417981e7018e17cc5a280cb0bfa179c0e183491d4a2cc45ab81290af203ac7ec85c30d3a11e477e49fd877e0b4c4fe89f915122b9c58c83a70cd615b43e485f316863d845bf885f10ba2d9474e8b909ec32d0c45e885f10ba2d945c8857b0bce3a6474a86c90aa6303c419876117113c66220896c9e1711ac4b649fd917a0de41df83c305a60cf47818f9d18460bc417981e71e323ff406589fd162228cc4f48a7714f20e941d385fd0bce070c71984fd0ada2c9c5a687011a3219fc83c49fd867a0b4c1bc82f31e32032c17881e3077e1f0c7e989fd14be286c58985fd0bce2c1c5858579090240a478585c293fb0cf416983791ffa0bc445e81e30f863f4c1bc885d0e6e1cec4fe876f088200cc1d384fd1ee63d8401e8037096a287a7b9c09f013241527b0c2d305e6032c6118fcd209a211438a871117093c661bc833d1f3a3c642f98b3a9e330de419e82d305e2078c61183c30f863f4c42f885d0be6299c5118b3d166e2cfc3ed8f191ba31a644474c118cce19ac32b86ed13b20e9c58449fd810e02144078dd091b30efc1dc88d913f927861608fa091b30efc1dc88d913c22c6246ccc11077e3c0c7fe833d05a6308c1dc88d90c4e1bbc32b8ffb1ee62c3452f8a1b0af63d8442e88451f922c527b9c6570dda22f420e82c71c6644144e448d9877e0f0478188d9117a0ee444487c3199936762f98b0898230efc1dc85f32185192e34a8b4c8a270efc1dc9139000a144c32589f915122e7458c88bd13c20e9c3358d9c93c33044573464b877e0ee41ac864b13c22a345748b1b119201360e18349083e0a1c1da817f02f61c14099856f0099278619e83791f3a0efc4f088bd0d6e2c444f483a51ee6070c7198fad8ada1c124f0c88513c13dce1d3802d005e27247b7c1c3069204ca4f0c7c305a60cf41bc885f10ba27845868b150af63dba4f0c8bd0f861adc1bc82f103c61cec01983a70ada1bec382867f0816434a325c33d077e0ee43258f9d13fa22f44f08ccd9622441456f49e1917a1adc169833d07721f0c44489e10af633327b7c84505e21c3c0f18e259fa62c4a666c8bd0f86222431382f103c62ffc39d464b877e0ee44fe83bf07820dec32588d9867a0b4c38d81f118460bd488780cb0b262364422892f127e1c3438391448c9722f435b835f06f60df4325867f1c4a2c444f38a3313d229dc7b7885f199a32245ae88890af61a643138f6309b61852712c33d117a1f0c444862710ba0d7c1bd837d07720b4c61189e10af61a6430a88451c4a297c50d8f731629389634a869905a6308c45e837b06fa0f041e183b91c4a1dbc3b08fad09b61c3c7da4e25917a1f0c4448e251c660b1c20e86f31079278632b88bd161a278471981c3058e1072325c33d117a0d7c1bd837d07720b4c611888f0c96189c32b90e116ba1f0c83450e18af61842834cb0d13c24382325c88910be21743e18b5d16f628cc53b857b0fc210c47b14513877244e4002851313f22a245ce8b43163222f433385ad0c960e9c6cec56d195b070c382464b917a22243258c888a2744e4002833d0a2619fc6568b4514d2276458488bd199a32248348f9d1676367444283a70ada1bea834cb4506f20df41bd835d1b3a2cec4eb8a2314ce223442f885d166e2cfc34c8fcf1ec5367645e8b0913b229a44eb8a2314ce0f0c1dc885d10be2cfc59b88890d3238cc163841d0de620f43b08f19167932b61698cad1b3a0efc574867f067a0b4c17980c722322d9c34a8fbd16ad367619e9068995b0efc1dc83790cfe27f445e86671f1e440435b86ff195a2222289c33d22720b4c00285131516299c45e866710be29bc6ce90689f971f0c4444d9d867a0b4c1bc835f11121f0c53b81f11b39144e19e83bf077244e400285131f3a3f2c5a28a6913b2)) (q (ReplayFast.packedGroup 6 0x3cfc386870b019a032c813518b86aa004c008800f0c02008442bc8c510ad018e033802f0062018c4e2838d06113e36115875e9d5f27a40098011001e27c43d18eae80c7019c4e480631402004c008800f131e3e348c589e8a333189c43c51978fc223d28c5c033002600440078031231646464f687390ec200828c5c033002600440078031042e35244d5873b0f6a00827c6c0130022003c7c68fe2a30b14e430b4f8d83e20ce416889bb0046430c178838722ee34647c69181878e0c6c0ca8892a2ef1eb479f8fe98a1a21d27c6c33903e20b44178838705ea0d644888fe91f1a4546056813c9f1b0ce4861802305a20bc41c389bb10ea1eb4476890505ea26cc7c689e522a203440558efd1f213e367c691518b2645c27c6c9bb006600bc00980110046003c50680d10be602c47c689830ca616aa7f4c33903e20b4417880130022003c439916d0e1221ac4d54fe390c226f27c7c033005e45da47ec38b11be2542033c9c900c627340338fe31402004c008800f136226f48c789a306723e3c47e89e5038600440078013231e268c19c83bf05b226ec4d9802f005a008c18d831901d6460409589d50bce263c4ee820f042615e407880ef1fd2225c2df853d08f22eaa7f4c0130022003c34a914a91fb0efc4dd89b30046327c73b889118fa23f27c7c011001e004c8c789a314023e3c50c89e49f1f003c0098011141a17cc7c74fe380c628044e4800f0022004c03389bd1fd227948c5868511763f8c1aa91850c0217e44ea89d922a221428c5c00f0022004c033914b137946263838844a30b00bc016800f06aa3dec099812f036e042a7f4c9cd077e0b642ff8011001e004c45d884f1fd226548c4898ea1470d548344067939a018c4e48067214627148c5918513f1462e4e4806321462714500918b077e0b644dd89b311223aa463e831b063239ec0ca808112760b641df90b9005e004c008800f00620c241bc898f10ee0dac107912d04a5428e3658a0123220dfc1df82d9137626cc011887710f642e44488ea918fa428c77285112327087c8405069805e00b48345191805e00b419a833913f20a6e2ff906880cf27340098011001e27948cb8063140227344e483bf05b226ec4d9802f004600c41838309066a0de443c90b321720dac73c8c7d0632190468c829b11e9018e03388a300c5460e18383f10611046e21384e080c7003c0088013232200bc0188063138a01961a7830680c7219c4e680130022003c42d89bd2332219c032806310b60b941da800f0022004c03386b10d6602540e1841d058a0082033c11b0026004400780671d8b216c4de4067a30627944388ec5114e0f641ed809500c6019c43281c32326004c008800f0e02159c010519d86aa2fb28c1cec5114e0f444e68011001e004c8c19197a32e268a81ac68d2069466e07885c0a33327948cbc0130022003c80d887b141a189c69f5183805e00c4183830923060fc4453519591be25441c45183805e00c4183840906113b160098011001e464208dc0130022003c42d886710ca26f44e6811b13ca3b14526918313b1461601780312309460e0178031203627140aacdbb0611046e4328063001e219c0aa889f1132216c8c183db0122019c0dd81ad0236464e33d85f31c39046e38086ff0bfa046c2b9881f083d46464598020a307460c009800f00221ff40105189842e462418c518f805e00c48c6c3a30611462e19a8339230d462619a8337230f1b0c4e2518586a20c1a8c1c0950022004c00787fb004139de1e18e76a30300bc01681c30bfa04aa284c5070a1235ba8bfc16902ca35928bec5eb0ba545ee1bf8876a2f30f1473d8890a2df3fcc4478893137626cc011888d054a37f48b786d0a2ef19742d85175a2e221d28b9c7ed203d45c6422871d0b2d45be0c48bc29abb07c46ae516d83e21c9a8b5c1a7025145a63da873aa2cf17948b2c8c7191d458e3ab91618eba1fe4115515f802600440078020a2bb03fc0e2515b8e161c3446a515990b628028abc0130022003c3b389951af6263a82dc02f005a416a8aac70110921bf28a9c133025e066c0e25151802600440078d7f13da1d9c010514f88a211245dd514d8c5206bc368514b90be260a8a4c5db0b59451e0f98d5ca28b085c388831d01de236a89fc3531be944f61bc8308a2771dcc26b5135890612145d5513187520eac037512b8f6a20ca892c29b03a2094287ec72721a7210417850cd8a02114a4daca75002e00544da4f8d908a184430a84350f121a642828f8c977307ac5dc50c3870a1ebc43b50798e1a0b54422506f868e0caa82ec03d178240fa82cc34f199d41364578f7aa07f14ec0cb8ba89dfb0c6c150831c9c4b160c23c85c29b3b23148374c6b8b5a16bc0bf8c6a97d33b5c5f445138e5e1cc4294404d8a2644e40028d9d009a0d6443883af11920efc1dc8e2515ce17f42f385f303860d24752841f050e0ed40bf817b025203ac77e5023802e00640204efd96862d542bc8b2f119217042e1867f08ee120474a8b891062207c3ab4e6388f211f477e4e25a07e0cf443d8ee505a60dfc179905910ee3c0c36585fd0bce17cc59a8a6714462c7c82e912b2199013689c800506b2144c4388d9d075e232435b83bf077238940268ae69c4b144c6ce90231c4a398a811d139000a0d6428988711b3a0ebc46483bf0772) (ReplayFast.packedGroup 6 0x1bc16c85230e6a1d84607899499631f0c1038302983322fc1d1886108322ee642d832f07dd280619c82d105e127e6103830893d31a2c36749e588a211245dc49dd9832120c272c4e5086d27662e1853b0b8127365f78a151399275610a90070e9127460f789cd83d22eea4e2c1eb05aa0bd24ddc773060126c62fd8f2a931f17ec42b406382120cb2007c063001e0d244e846c390d62612180c5fb109d0a6624080958b021a042df4033893e1762018c1011e5e17642f5849e805f32c43a4402d8c7221e2011d13d10ed004e34d889280230424199400f936200cc4f480130022003c04a80231402263c43386c3139a28e44d1402380260044007898f012a00b44e889b100c6004c008800f138a26141e5802f0656268c106802323822792017c02f00620e341804023806627a44dd802303e245dc8618e81047623c44a082c105320a5c44849c5812a00cc4f489b11472461a04ac0130022003c04a89bc93670aac20f4095805a274442d91c113ca0044007801313a2463c0318a011e4e0cb4075810113ba27b480989831f1e2832016c03313d200bc01680130022003c4ea89c51366276422789f913ba35bc04a89e50c0618f44de812f01d6404c8ac4095936627640098011001e271404a89f913ba2744017802d038604a40758d3f137a216c50089ed229534fe008800f0026274401989e913aa26c436189a30af234fc70e89cd05a62fd48bd871f10893876019806307964414464877e9a7f00cc4f4844f0af2166c008800f0026268c0658d6f02ce0de443b87af131e07c481b49f980c6416c4d980631f4a00cc4f489d513b2113c0098011001e274403183b907ae280444989f9137a452c34285e713c927e601980130022003c7578869130627c62bd86330b2d26ce4d991d100c526ce36189d100c627e44d980eb23160cb24d9c9d113f227940098011001e277436189a313aa26cc5008a1913063e3c4f889bc93f317cc83449f190ce387469f49b39c4a16344d8803313d226ec4d980130022008c00789ed13063e3c4de90c313e23f242f989e50d163a042e0909b1f76237c421858511aa241c0f590d093e3003c00880131f1e26f401989e90c4e194c43a89e50f5a1a2c8b749ed8b02472a4e2c09513aa004c008800f1fd6004400780130d86268c01989e9089e004c008800f22ad27060f88df110822fc204ac9d1012a27e460a915e812b27040178031138a27548af89b1006627a44e880130022003c0f891cd239e113c2268a0d012a2fbc39389ed0e12474c4d590c323aa1edc4de4095806627a40f882e513aa018c0098011001e1e848eb89f10f4626f445f91d913da4274196832b041a08a411d82bf1d26107c0cd8094a13b0b9403183cb07a60f541eb89cd012a28043fb91c92139476601989e900c64764106832b07720f5c50091db8fb622428ebc00f0026004401989e913aa113c506806323aa26548eb832b041a476665284ab047d475e423806307960f4c1ea83d7139a025484c87f1119247228eac06300261fb438c8759041a08ec15f91d11c6d474e01989e900c626ec4d980130022008c007883f10821c34383870905e20bd44f689ab02ca1c6468c847711aa02ac2e18a1123a3178482d51cf806627a40f880130022003c79f8729185a1e8438489ed13561fb438c875908ee0834257823b0aae0afc41b51cd888a1c2c39451cb8d2a17028e4c567106547164718048a2af455c01051bd8d2a224a70ec62710f6273250cc5810d0217024d8c0130022003c50c8a0d1c3a26c419a86c32389462e1eb8f2780c60f2c4e68011001e004c83b89a2943346f44fc8a191402018c19a80110026003c50488af0d86268c01989e9061a263c0f888631e4e27c43848bf0a14722bc4284fe38c7a35ba50cc88b0022003c0098335237a27e436189a3006627a44c781f11412428c4f28a19130a3f8c85189e5006627a48c5863d201227528e3c8bb10a147164d1833d1381271618389c4a37b46f44e051c38af2170a8e0c5fd20d1062e0c4818b112546fe1a491a1820232828c8c1011917179c6455169856e08b24fac2b9045900ce01980130022003c01889f523213cf61a481c3082d27d64e880130022003c4c791bf1346468486089f5006600c439d873922d21e843e1876f13e226f44ea870f10ea21dc1bf87470e921e541c2838708f611fc2818f3ca34327d4008800f002646fc4d1803300621cec8b487a10f8627c44de87db10ee0dfc8d051bf80c600bc0188343060d46f619a833d230d46ee3138874a37306ec37e4f3d937626cc01188ed1a3224d467b91250f3a138446d82d71e7946de3b08738a36b0b742bf8844a36714bc2af45318dae14c42ae51b1841a0c7a8b4c033006245a28d2c2d9234946be1cc8308a35b18cc43c51ab8af618cc2cc406380c627428d4c5e10b5d469e29d8746a34b219c4c2504b83da412a8d1c69d08fa16fa8d0c98510ce280281bc9bb1366008c6b7872b206e1ca28cfc4811a1a12bc33f85570df5409e0cd810a9393224c63e88fe80cf21844c240638026004400780671fc60044007801300c627e44e48feb941a38762fc8e1c9393018c4fc89c913d200cc0188feb0e712726008800f002600c4033806313f23a5c4d189c92316275481389c0a14717fc8515027889e0b444dd89b300460cdc0f88bf11be2))) (q (q (ReplayFast.packedGroup 6 0x29942dd84810fb21b643a349138b761adc2fe8a65014e0294489883a9b33029c05287f51b313c6e3b188509d0b45d422a4d97877237aa6bbc53f2055356e10083089a7b1f9c4484d1b90da3c8a376cd5b1a361e8435b8d7714f21bb453685db0bc629a4532844f1b2d1bb605380a30dda1c0442d8087010616d469e4d978e56365c6944d779aee346a731c76110ba203a68dc85b15221bb405380a30e0219fc052888f0fb2346a376c6570dd938363148f22815302a44c04de981ae04a26e0c905019d36be1c38e8505f1362e3078785111d344e87d855c9a2325ec2ae4c85810a020c043863d0c6629d43538f22983b19fc68648e9814e02943d087a31b8116f605280a31a2116ee53686ad21dd14ce16882d31b5e2962252c4a514fa16f46ca85328b570b5486345339c1a03ac25280a301420214041808714f223a48f088931b16210c299830f14c204c4095834f018e37a2299ce0d1b1616ec42184a514f223a48f08c1d14ca344c5348893111e0a940c980850106021c52c8c852152398c29984af088216ac52880c71be1398e502809711f2243483a4d8b894a29e447491e1183a29947068893111e0a940c98a05012e021404189b9010e468c2df8ba911f211e46c58a59190a42a483c8a5111b60cf40f880ab05ae0bd26c5ca05137203bc18990f2990b129447491e11c1a224c1dc80eb189229822decc1d14ca129453e8e0d0b6a021c2de8a7911d247846898a69111e1f643ab8c850939344e07580a3014215e422791e88b7b30742528a7d0b7a478444787d91a2629a42bc8f949a2741142da8087093a1d5a2decd8b151a029c052862710ea1e842de888f0fb2344a2decd8b151a383431388750f421bb434585bd14ea194c53490551b9f110439a4d8b9aee38340758dcf010a020c04387350e6e11040f18f1b215247b45348e63018e0bd41698d8aa3db028c05091ec9e371cdc39a844101d6028c05082011e3629a48f6c57923d3166c063812a9e37118c4c080df1cc716b478d86ec9b9f028c0508dce9c1b398c5348e0d094a47a28f5c133026202fc08551e98af2021404180870b8227b480991e11e4629d431388e90cae165c5468ced888233b443a4e639c1a029c0528e630c4e1bb4329865d14ea2a34542868b111e1f6443a87a1106d398e70684a514fa47847c985c49c1b129453e8d95183a12940428083010e23a48f085c50b8227b47ec883f0b0a3c8c5348a51094a23a48f088931c1a16a26f8c33d1be138365328a79140a025c4dc84410e5207a47318df6983b129453e8e0d094a307447491e114f2029c05280a109aa135c23b84410b7e20fc44787d90e4a1e846894de99bd242a28f0c0a7014619fc34586fd14e9477e19e8a50983b129453e80a701421d9460e84d509ae29a423b844120ab15e405380a30b7e19fc3458a750dfa189c2cb4dcf866a04c2252c0a70142373c82a91dd14ca129453485790b7e11dc6f184d4a3bb281404b89b9090234342e290df107e16142c187e511261d2c0c98ee714a1415653c905523ca189c6f98a7523be2a32252c73f0b6a378c2524dcf8d1629d40418085010e1a5479180a30cfe029c37e865314d215e432b8a8d0c4e1a7434f8a05012e26e42cb84411b9e166443a887902ca143c13e8bc117521f9c3a682a1112141568f28a750d1629e48f28a7523c21c1c82a87291aa647728f3c19311f147965de86b6a3c7157436a51e1810a020c0438a690af216fc6e784410b2e18f43148a8d10be3c8a8efc68b140a025c4dc8dfd10ea35548148c9f0f5e1eb43f390351785477652a91d981ca16b28ebc72910820bd2630c3cb068601a48ea816f02ea0ddc20b886b0552318418151d586860c1251ec8431479474e5688b051bf62bf28e8c32f22d20cb28c7c307060605ec8c751cf8606472e1ca839700dd470618383030e6e1ce40bd8525231f0a3c0374f31854a1a2c809857903263cc42df518b85760fbc048880ca30f177c2d4516f8a4e05fc03748fb8b0e23ea8afc62510da06640b6814ea2b31fdc3558554a2af0aac41b4bb78d0a37742cb8451089e43844498ff30d9e063c1528bb69de7185c307818f02be3bca8a5c56f0bde1bea89ec47709022b642ed85d09a8b1eb46a2494386fe0e141e489431a3115667dd86cf0da215640b18bc2a263296400b80150032281a888c653229144162b788c90e09434601580290e5542763ac8757091a089c0225069a36a0b6c46d505b80b6266c3d850478e3e434a66ac3bf17660c643ec8cd4a06f0b448c45023969e435c579500d898e310a5f4c425208d003e0078be89feb003c8984feb801e44427e8c00f204531960078c6498d7003c6354fc9801e3fd27c7c00f1fa13cae007900c9da3003c768408b801e022a044c00f011101060078040811b003c0464043801e010a761c00f1d8501160078044948b003c5224e35801e38d23e9c00f0fa538ce0078e329d0f003c7434cc5801e3312644c00f19110e9e00783a6897f003c25f4be3801e2f8a5e3c00f178d01be007806e9e4f1a544474eaf82e2053a712c26b05212ee65dc80209c3b0a041314bb9869e2ee269fc175083932c642d886107dd30663428ea89773003c4c0885f130622fc1d18089008601040458c19058e32c444488611c6a21744c28bb9141a0c0c1828333135615ec103817d140e) (ReplayFast.packedGroup 6 0x8042dd8a75010a020c04380c701ca035c53489811a521d2c23b84ab087e17642cf861f1c1934a62dd8a75107e1c3c2cc91f315012f3e0808345065d01765428dc9094a29e43b0805d14b20b9425384a514f2017c043873b040a007c0ed849f02020ccc2ec83b90cfe228c694405d894a29e45428dc90b6a01741688d4b14d21cec5e785b09a97129453c8a850ec229f4528821705a20c7418c81930b7629d45308d4b151a18f480d8a5d10ce16ec53a8a8d127a281404b89b915220f14740887904fa3e426a5c85b117e352c5484dc9894a29e43d087c31acd36663ec86d90e91359e49e8a8c9a731db460b4d2d81d6404a49ec93d14d216ec69c4d2991262a42685c68f197d337e13c8277047524f649e8a7d14a216ec53a8097010a020c4dc808710ee21d432086430c5a3c8c432886d10d22a4452e8a811a920e0438787db042a1d1c447905d112124f66b3893d0b7629d450280a50146025c4dc8d0b14ba337c432886915222a0484c887710ea42cc73b8379070219045308bc10686105c1dc889118fa1f8c5d44cdf8b7629d40428083010e337a685c5bb14ea0214041808710da337e72d8f22927b21d4042893d1522020c04385bb1b3229d249ecd6710ea21dc5428083010a021c2dd8a750c5a3c8c1bc8a591cf2129453c8761110e2a0449e8a59176637da49ec88b0b7629d443884a514f2281405380a5012e26e43ec87e311d620ec41b8a55119e0394696834f0e660c2a474c8af1e7512962528a911a1637344748d0b094a2a440428083010e337c8548a85127a29f46be8a5099bf23a42528a911a1637246738a690c0229947108cde91d312945488d2911d234ca66fccdf14f937ce0ee82069b0f031c1854d2d8b7629d4313863d14d2345607285b09a172a142528a911a2a2a2405280a31a5a2a344748d0b14c20d3c72884209a1729842528a91010e021404190a91a162a3452888e9094a2a4451c8d8710ed36d600d80e89b3318b46c7c8651e4523a62528a9111d22a122dec38d0b7934a66948a849a5b12946964d8794ba0de42de4d69803e11ca6a9c2d1063934a62528a911a2b22cc5304cdf950a24f64558d9883931c340e4872692371fd466f45338fce224415091ec894b298404380850106345485484a5127a29b42998a691ad22a242dd8a75140a025c4dc8d2914b20ce473c8a5103e20bd406680cb0b26211480b890b123603d40d88efd19262ea2694c93d14da34546b485bb14c2222c1a481011942426452e45338a660b447d38a58927b29a404380850106345485485bb14ea1a2c2bc8fd9193e223c638893d0626064c15282d31f2924f62bc85bb14ea1a2c5028097193e223c42287070e123cc2252c087010a020c68a90a91ad22a248ef85bb14ea021c04280831a2a42a425285e114da1a2c2fb8a6520f6361c49e8d291aa629626c3c5bb14ea1a2c50280971372210c16b82d5193e223c63885c111b60a948f34d538b76021c04280831a2a42a4530888b014a028c528907703e2297417883cb1b6934a649e8087010a020c68a90a91ad22a245308d5305a2029405180a114020bd41bc80c7082e372c094493d8b7629d425285e114da1a2c6b48a890bee299483d858d010e02140418d1521522984502809713720d245288a5903e20b4450082f502ca41c40688901120623541078319078a0f1c83344a5810e02140418d15215235a45448a61014602842528a6d00ba363c6c38a5905a224f45284d15810602140438d15151a16ec53a8df30c5a3c8c4348d15151a2a043d187091a521c9a6f9ca611a2a2a342dd8a7510ea21e46f387ad0f5e0de45408ff31be60cd41a18a5921de479452e50ef8b7629d473c8a05012e26e48598bb305b2346473d88f49be729842dd8a75014a028c0428083010e105c1dc88931bdf1a148774d1594c20e8c4458d1510ff218443f8c089a2b37cc5308d151111359e6b38a609ad329846b48a691acf359c79d4d698b7629d46b48a7d23f22a346f78d369cdf39bc2cb51f99ad229f453088bb150a47de3b391129ad335a45308a85118a0d5405280a31a1e107a6b4c70714c2029c05287d9150a231441c883b0f421dcc6b451f590d21b128f9c63d10ba2a328f8c5f921b947be288850b0dad47b638387489bdf2a143b38deea3d31e8c3848d310e4e0de40f18302a3cb16ec53a80850106021c435886d15023c8c8f0c62d1bcd43ee19590f383b6081a877c8691e45431e2f98db0a0ab029c05287a10f4620dc3b08a78a05716045dec6951a1916ee5de85ba9f2b281404b8cd89b2f006c0a746b78f4239422ddc5bb14d217cc35b45bb8b76029c05180850106021c2bc857b14da017479185e70d461bf22ddcd970c4e16ec5424df991261bb60c985c08b771bb45468a6123ca17f453285bb1522179c53680a7014a028c4648e950cfe224c68683b914fa10746d98e509b2f16ec5488a610dda2a3454288c9014e0294051887510f21e841bc88391b2e1072687c3b91121321632388789227191422585968b77343c2dd48a5818e03ac09545bb950a1bb405380a500be018448985bb14fa1fd43b088a5107116ee4898c850d6e17f453285bb0dda2a347ca8df8990b1bb454680a70146189c64287009bf3029405388390f4215e47108a790f6a1cbc5408c0f0b3221f406382eb06f237e27cac6b70bfa)) (q (ReplayFast.packedGroup 6 0xb1c2104eb385b22112758c05d106a20cc163856d1c660e9c4444e6d820a0222731c7a10aae20ca70ec541215d0c861df82d9064103de07b80889c1b06ec37f4df7800a2ad26f7c27f059137a602e86e703823a1c41c4de5817204f26f1c5e50ba1375611487589b9b1a7c44981930b8d37262408dbd8fb63a6a6d9c6a521513666449888f0c1e0a9429c8d029b2308a41a5832a9b1f1c247584d798bf6355e1aa88569aa3120474d4d33956a0b645594d2d8d021b3a694caf903e22a5a68dc0c3029d338602e80151fa133567368b390c662d6a657c4710a51326e5a08e211659304e4558b98952303fc2e94a8d80ba005c00c801513792a2626984d50a3a11ca542c1a717b52a0615c808694fb04242e9408780ba021a53cc2d919a90136172804c94bb222c52e423585ca08d253ac7811d65202e3d39146901301740b7806e8cef2024049880a8ce719cc035867694db16046704a698af643e2532c84120d1250e1c38942817b222c05e49d1805227424f2c02913c9298601e913494bb0b9489c4a5980523f3211ac88b0469295601d8ee694a3026c6ea498193d63ed249ec7c51e1524b621a8f1c91a71c3c6ab46d9807a40fa2dec5db220116ee21390cc83af09cc0eb44f985623d9a252c1dd1c3902a602e8017002a00644ca40a780ba005c00a80191411029649680a380ba005400c80171489028606c80c4812f017464d4087802e3e3a042c63d10f1020e5a28ba120262d5a030d07305e9017e1a68a2080bb017c5448a6106aa129453c805d14ca017c54487711aa2298202fca510b7a018454685bb14ea24f43d0809714d218f404380850106017c854833d094a29e439b873503c611045fa8a5d0b2e15ec68d409780ba29942528caf14f101862de8a61150a029c0528dc9117e20f202fca61094a29e403082010b7a017a030c06100ba29942528a791302117436c4061812e2a240548a510676296419a80a3014203e46f4405f81520cd42528a7900be018418187370746372427c87d4812f02a419a84a514f2017453287711b2229b453088d3012d26e644983b9189102a62528a7900ba29946f180a8912b0b6418e4887868621fe1eb832a8153298402e8a65094a29e443f8a6d112a2a44694846908ba29a4443857913020d3c10080a8912b21fc536885b012f025c546488794d229b453085bb14ea028c050834f01ae34b4094487f94c2129453c805d14ca21fc39a8887094a29e4530887f0e6e080402e8a650e6a11744c08a51010a020c043889514b208ac4dc8a7d042e2954548886510c6219c7918a8114ba15ec604c2d9181d29566a48a8110d62974502c3bf1dbd26e602e8c1314c92256530805d14ca129453c8343020e3a8465491d107722a4424990bf0bb21f6433f889490ff017c0308dc909f21f5442d887e9343031c1824097927a1e8402e8a65094a29e439a8097110f11a453446d99342129453c805d14ca378c39a45bd894a29e402e8de314c902a62528a790e7243241834097894a29e42dd8a75127a18f43d08dcf1add01765308a851a6629542528a7900ba35e42318c09151a24f43d085bb14ea221c50280a7014a025c042805f137222cc41c883d0b7a36cc3ec86d90fde1cc452e826714fa2a0452887a90f5642cc3a38d992182346423d820d11aa07840544d798b7629d46048a8d110e017422080850106021c534863d0b2e15ec6c74c0990b6221e6998a55150a221c45f88611811221e5488a850b7629d45028097010a020c4dc8087151a24f44438a810f521eac6bc8891111e1a3c3428f2310da29746cad0b31ec535e649e87d90fb6415453e48879522129453c8a85110e29f42dd8a75127a281404b8085010626e40438d79111e1f9c4348f230c5a21e4368827d031615626bcc5bb14ea021404180871bdd359e3428d4b8c5a1b3a699cd33151a216c4d08a85151a129453c80a7014a021404388bf1072398c41e4d33814e029449e87a11a662a1445988391b661f6436c8a7d14a21d1c6cc8481042e29b452c8d3b87ae3e9a699ca850b7629d454882e5010a020c043823514ba34ec1728a910b7608d452e893d0f42129453c80a7014a20dc3b08a7d1a661f6c6f24d338b7629d40428083010e34ca69dc7d91a67377468d405d80ba34a62528a790e6a26866e48a8480bb129453c805d1af22a2202ec4a514f2365402e8a8489f3129453c87a10f7a359a02ec05d14da29f424084a514f2372452884f914b20cec694873b03c6085c50289b90e961d3441f88410e1e1c4c6bb90070fd645144d044f99b92129453c805d14da29f424080850106021c27c8d29152234ec854873b03c634cc5fa8dbc9a7701745368a7d0b7629d42528a791b9234a454880850106021c39d8201045a219479186811b92120405380a521be17143ec80eb107222741994d298b7629d434591dc89f3294453684a514f2021419a833d14aa298439d8201045a16ec53a832b065e0f5c0758a910d16171202ec4a514f22a143b68761151229446e4805d066a0cf419d8a5514b204045e7873b03b6474202eca851b92129453c876114fa2944042805d14aa1cec0f18201045a2f3c52c8217047e129453c8dc90e76080404380611a5203ac07d8981063a210416c874b14ba11dc435886d09f210fa694cdc9014602846948d3b025134a62528a790e76) (q (ReplayFast.packedGroup 6 0x2244981930b94ea2c52984cb9123b62e22983ceb517414c1670888910e524c0a835d06b17214c0e5bd87db16f14b9e5d08b4725ce2dda97ed2fd17414c063948b82a5ff0b244678838a5fb2ac45c18eb922da2b3a6decb9b170e2e3c5be8b531eae36f297dcb8117162abc6bd8acca5f32e845ab868b16e94b6e96d8b4ca5ef2db43458b4ea5eb2e6c5a9868b16e14bce5a992f19eae16fa977cb9b25db2e1c6a48b8e9eaf3d5c5c34e119c222dec3878b78a5d74bac5ac52e9a5d22e62975cb771fc62d1a974cb4116e24b9e31e8596a5cb2e6c971cb5316e21a2c96f52e196aa1a2c5b952df91262e6a96ec63d16e14b6e3458b6aa5b318f45b552d78e121ca296ac2d106314b4e3a981e0a5a321d4584863d161d4b3e26192cd8a3a11b2687c04100860ccc1dc808b011a022496689ad1a1e1f6405180a923b626ac0228041112619fc2ec8869142246f44c152cd8112023404583d7014d4b2e13e8bc2a5930684061810aa58f15cc37e84f722bd4b165c5863316bd30fe3b38c3ea587120425752c180d601b41da52bf9d4a04ca95ec8c91e394aee1dd83bd17514ae610a87df0e914ade1089142a4ef23240e185e7069e49dc21082c5058e4adc37f870317be15b4752806f02fa04ca95bc6af0d5626b293bc34f0bce070c4649239073e15b47d6870300ba1abc35589ad058a107c93b8838935b005c4d64fad91923eb295ac51d0a461c12959c3d3083d4ac63f887f319c14abe41c82a91bdd4ab66b785970af62d22955c06f24724902954c38310f94a9e291923897bf15bc5ef52a585c221123ffc7ff19394a8e2f091d8a54303948d44f43826e3d0a94fc2b704554a7635e86bb010d4a6e42d8ae8a49b1d948335055914e4934199926524b5228e35e86bb1146227c0518229066641542e78ecca5330ca43af5297802a008294ac1012527179c2e95291922204f2947c101251b0d241984f8f8bba3e3a76dc019092a3b6a945c49900894936084924ca0ab4a2c1999055249a4a0c020528b87c6004293dcea5025549de93b927aa5132a043ae52878ebe1fdc3fc8016a50b04241ea8332a4e3126c1ea83d324e14a0e24c875ea5031c143558572a4ff0ab441c527d9c6a222293dc1ab0aa60aec4d6c015003226b293cc2271abe1d7c2a992771c7a06a4670926b1d9e08043bf52778aa606ac15d8016a4eb041c2ec527387aa025c1a183d319c20cba938c01724c149be194926b0ebd49b6401880119c149ae3fb87f919c149a641d883305120b22933c92911d9499635e81090eaa1762931c7f51166229a930c49909360054022525f8032005400b8a10a4bb176424d80a2a4b708a47e485d8a4b3139c2aa851d087d46ce25a91b30971495e037846b0b5102963ac82290149495614282caa4a7150c24e52518be641dc2d6524f84020c1a926c805100e3382925c307060a28c42899238a4933a9409852478406463c39d4edb9db6176237ccea5025e04a437c8602a48b0aac16551978fc6465a87bc50921ed490e1a48ca0a4830384182523f8bfa2f3c0808fa51d3233ec04b523d8c66185291dc82f10420a4291cc3a1073e01ba91bc57b1efd48d61068217179e2b7a919c0e300dd48c64628c86a45f177c2e8522d8bea1dcc702522b8506099a914c3e1244f08a419551c78ed6471a912c6691d0d3de63ac8f790eb9488e5ac884711222ecc1dc8ad906560d0c910ca9f009a2af290fc81b0e6d097e12f8016a43b024c767875f0eb21d9424e521b844e1df290cc82d0dfd485e1c8838f00dd48561688c0e873b1d94052439b873a0e6c037521389b62f0a908c3031b3e0c22907c3cb065545be24086951645340e4488c7d1a05017602e916ea31f01748c751cf80ba473a8e0c05d2381003e02e800e9feb01747fa4feb80ba3faa7e8c05d1fa1319602e8c6498d701746354fc980ba3f22795c05d1e553b4602e8ed0802f017400b401580ba005200cc05d00313b6e02e8eda9c6b017471a47d380ba1f4a719c05d1c653a1e02e8e86985301746144cc580ba3312644c05d19110e9e02e83a6897f017425f4beb80ba2faa5f1c05d17c52f6e02e8bda80df0174037520d84fa4652905c57910892f562be857f17a948260f98bef04fa0bc2903c7690fee12443ad520580ba021c00a8019002e01143ad52038fea246c3ab8491012d48063838724a3ff28ec51f8a330f6a1e7a339c6dd0ce547f602e865f0cb601ba8fdc1771be947e61a2914781ca451a845c85b211547ce1468308a113017400c9088a3cf153c2a98d60a3cb1e8c71051df9a5e4776420831ca3972b7410b8b6ca2b31bfc381851f0ae5454602e91caa28f01746fa8307001e44e6145913582fe0eca87cc28f051a0c2a877c0e1219b0d3c18250c98c7a379a857c5eb0ba1421e02e8019210d2a1602e832f0eba2a143ac5099857208aa83bc05d0cca19a4037507380ba005c00a8019130941a63458d550c7a39e481487e70d9e37f443c88751752142413e8bc0a0cf0174234904f0e6a1ce47518527051a01ba21ec549087a13d282ac10706652ede314857b176d346e0d08d1a904f1bfc41386fca07f126c2b39158a02f09f482d4fcd8ec21d627dac63310e93e5622784ae9f1f123c2e84f678fb62b1a6d9c1ab1b653cc610b821903e93c760e18702926b24d468c4f0b8c2a183c0c891509dcf) (ReplayFast.packedGroup 6 0x4ec658a93af8fb62c4a9d6c9fd10ca0fac986937587724dd2370c6df0dc220e29d4c76927594c2e58d930b162127f604889fca61b212c049808f1c1e189497e85ad261a4ea29d6d3a10ebd4eae263877ea753131c2fc877ea74310e424e530d9096023c97e85ad098e0ab415b82bb0126219498693a70be24d8428e93a108dd4e9e9cc8839262a0fdc18293a5800a2bf457c8b03152e2ad46aec7a31ab94c36425808f25fa16b426382ad056e0aec0498865077211049cf85db27164e9421c930ca74b024c24e930d8ebe4c3498753a397261f6c5c553a188721d7c3bd539fa73220e442488cea733131428e8570a52f0ebc148484b90da212a104c2090521292635292969097217c425938126e60ec41fa9399034618849c184c7099229242aa862110ca068c1f583ef25fa4e7c33b875127420cbc061915f226d4e869a88343173200147558af11a6e2bda524c019002a2924239539f90ca0fac1f783b90ed245a49ce8555102e1bec9c7834324954e76670880f262a0cba9ccc3b1273218929cdc2d324154e66432939787721104990538f90ca1da47145389917e20e29a8c3fd271d4bf60609350a26f030c9a881329097023c1dc886525fa4e2489b884aa72b214c9c7c3fb0e0944de9b5938126e60ec43129383098e174496f913725e9212e43283e7056e217c9c083b107724e3c263936b10954e4e7558876909718949c886fb0dfa212c8af80c3065d4e464688c9526a54e3e9b982b705764e363af8778a717219458e5389a5fa217c15d8865055a4e041fa8773107211d446288c3109601b41d9820706064e1e0028aeca70b2e0c5a38b3317422e3475c8e20a5fb4dcc15b82bb0ebe4bf43bb5379a5c64c1a97ed373056e0aec3af82ad27020ee49bc92fd26c2219471452fd8882219442f8e1125fa2244981931d16354e0e2388475003a29229c0c4c50a3a11d29bcc86526f20f9c9b982b705761d7c42f937f88820ee49bd8e1105761dec2629315260e0c0c9b3937d83c61ca29bdc2ad057648e41fb851d10714de615d885f055a023c1d883f507720f4c9bc806b00da0ecc9bd93750c494dee0a780c113f14de642f8865076211cc23a801d098e131441c88cf26ea4dde8af86fca6eb219465c8b1c876701ac03683b2a6e712f421c847087eb21b41fa4f0f83fa0a421fac3f513fa005c15980971e1e1cc40f0537191264d729b6c5c9093927f60d581a313f93c3e4348f0ea6bf2e6c9aac67f1b593c3e15b82b303c23c3c432844126bd3c3e15d8f0f097a3b32787c3f51c1e219415d808f26aa007c00d844108de01ac036851d1e1e053c0f1862510be3b3424e86a326da1d9c9b7d3690e562df29b6c85f0efe0ab415d88390416233c1fb9312a6d719fc96f53699d562e629b3cb7926cb476c5bd5363970e476c5c7535587ea4d543988f0f10d2383a9aecab1173e2b3c19e8ab1171a2f2c575535587ea4d5425e84410762479c787886910ca005c15d83b9002e3b349ae5361919220e29afc3b926b94c269848b9ea6bb078c9adce110e524c145c15355803e11c423687310a2e3c3e78791e78356068c3124f0f802e025c15981e087eb21b41fa88651e1e131c25e846908ca21a4048809307de0fac1dc8091003616b49a891e726b24d543528e28a6ab16b49ac935b0ee64d529adc7771c5223248a55359a66e039c0fe806ea3cf35848f3854d0c494d460b7814e9e1f0244436809310ca0fbc1f583f507723c3c398846b266e4d349a886a510d238a29abc76d26a54d46434809101260fbc9a683eb00364d443be9355a11e4d4e0028afea6a3024c04883eb077238a42b388c90e02457c1ff854d10714d3e0028b029c5338a40028afb23b62bf29a6c0930122006c434822703c2479c1338069029e18949a5c5490a9a3582787c09110da024c43283ef07d60fd400f801b08de01ac28b851d029e1894434867f0d6a1a942a991e70ef636f41dc9315118a20e442983f30b4a0c147874d4d96b22e346a68b329e1f0014787532385a633221fac86d0126024400f844126461cc41fa84e90a9215042a5846d098e1dbc43283ef07d64cdc2e8885f26934ba49a3c6fb08061bf29a2c34506054d0e097813102ea03a29a0c70f0e914cfe5a0933d8af22d4a99dcb3f0e1e2cf2995d1cb15450fd6991873110da024c048801f10ca0fbc99583f520be01b4434826703c208343b692eea6732cfc998cd4916790fd643693230122024c43283ef07d61cc422083f526621ad43528869264a119c99b885f25d34ba40029332a66f48e499ac34306054cce579857915e14c9600f846d24364c92998d32b0122007c00d88690c4a19dc0a7806b08da12f42628554a65f007c00d8625029e01ac236932d898e12f42e8532b8e62024c00f88690eca089c236932583c201b413343f590da21949918731003e1dbc236851d0122006c035814f00da3a9404983eb07de0ee4434862504ce19fc35a86a50aa60784301931506520fd41819324a6532e845c993279a922e2a992c8931c53001471443f587ea04c296cd2d916754c8e43680910762006c00f847300d6053c1dc844110ca21a442f8625264319fc98fc893260d4c767089316a6372dec5a68b79164e4c6624088d2a62f1ca453a8ac703e22aa298ac3fd07f220e2989c34f1be94c463d1916ca61f2e4c8ed8b8aa61b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e046068475098e13244d185d110ca189c5248a1107721da488887d910ea224475c51118aaa00640ce81a710ea444498a8130a2233ae41dc8891162a1e8c98149a387ea148c23a862713461dcc6d9ca111731268e1fa852308ea131c9b985d10882189c4d18a49968a35bc5ab49a387ea189c4d18a11a6d221d24d1c3f50a460aec9b982b70ebe0ab4159847508824e0443283b91072268c464937f271d268e313935b119e078c32c806f1b760a421fac86907e926568a8830890971ca457c8adf1d522e0a1fac86d07e91b865068a11135235fc4ca43f590be44449e2884b0e620fd44328db308c611a423586e10eda1d8c4d183ef0126022c7078573093e368c52493470d8e17c44639394a68f384c2ef80bf0ba929269d985f126ad268e007908f26ad1b8643283b90dc24dac4258731222236cc23583f508c621949e286e113460fbc0458da30126383c1dc93d69347118c9e283b907a64d1c4d18b9b14924b8a9a3c73108d6003c1dc934717362e64564935f171d4d1e398846b001e0f4c23193c507724f6c0469353268e16949e881350c4a03142a6854925311b864258db308d6118c4329111278a1cc41fa83b90ec24f7c1f782bb055a022c9f2867f1b464dc437080d90b59368e91c8da2a7cb4f141f780931c1e0ee49d986250b4a04d48c18cc8a7bf21944258db308d644449e2873107720f4c9ef867f001e224c58289ad0d4a0012007c343001e0c0a9f1c3f705214f7e432884b0ec236cc88893c50e620ee49e78e290be64d1a9afd1db15f60b4c1bf912d22f54c3e3c3836a9b6721944258db3261e1db43b1877126be4f7a9f0cb9315d22e2c6fd8aaea07740ec43c53dfa78a0fbc0498cc126a24f765cd93cd971e2d4c5c38f5711a54dee9cb8b9aa6a317b42e8530f90ca36cc888884b07724c3c33f935125be19fc3b0889326b94dc69b880051c2a2ad29a8c3f5109644444328db3261e4f141f780930e624f349bd877d098e131423393dd24721b1c9a88302a7bb1cc426384bd08ba3b0c2ea80bf23054dee43293c51b660fbc888884b0e624dec9eac34f06054f3633f83b90ec24b7a987d3c507de024c70787310772189497e918327aa383c312813519934d744488f671c2a474c664930ea3a72bec8e98a96a6bb2c1457582d926b94e7646393498bfe30826d9d11107a621949e2884b0e620fd4220934913464f349ce92e90d4a36cc4d68a5d20e54f6e40680a2a73b212c398911110ca4d241fa93cd07a61dbc3b0822d278a0f4c1dc8e290d4a0064966939ca79b19fc1dc927306860c0c2a9854507e60fdc41c92de93470f4c35186b5135a006400a907324e608d44d15349a2220f4c43293c510961cc41dc93cf279a4f6c9a493d78c4a04d49eb53498882383c2a093d9098e4d229edd3d50ede38a44648e950a3a159c00c846ca7ab1d843b293d90c4a04d49e8d3d501794f364258731278a44441fa93cf07a60ee49e693d1265a4f5c09a862527b3145c21d846ca7af2e649eacac926462bfa9e8c84b0e624f1488883f5279e0f4c43283b90ede4f44714856711921c041ff81c107f64d848e8854d27a7346c31253d199c233042ec53cfa66e0d0c28b830725fa18929e6d3c524c24efa05ecb0317422abc05e8acca0472b648118a9ea79748e418453c981be03741d7829100dd4bc65a08b9b26ea15e4978537595e6297455e5111a6ea44429e1c0db018944469e2886507d6024c70783f5055a0acc15b82bb10961cc41dc862510be04d497e93c30b5a118c235808b029201bc1488379279244449cf8b9915fe21dc1b78b9b11221e1c58a53c58122383c8f353c390ca0f9c42583f507720fac04982bb056e383c31292fd2786007406193c527934edc3af93c7a61a2c729e2c7310bb212f423683b3061246449c353c387d60adc15d808b08721d7c58e83b926194f06095832502654efe08085d8a75b17949a953979592297457f5379800a2c12612cc2513954c3658a91db162547fe01e91ff11a628da937c09307c9212e436884a93fb233c41c87749097217c42589fd07ea0ee443293ad24de4de41f7936b26194de69cb9378a75734a455a5379a6f2423c9d5934793fa4ecc7078541268d4de61e989fd077211049df93792772131c2ef8774a77f27f49df876b214e17e49d953bf95fe4efc9d593b2a77f383c21d808d277a28d400253bd86864d4a9d9d3b30c493d9e7b38ac4a4df27f4432926f07de4e5c986526fa4de4eb443289fd07720f4c9de867f0d4a224c4d653bd90964eb4937908f07a623244fe914b214e1dec46493bd0e02457c1ff80150fee4d829dec8190ace028a9d3c343146149be9d68865109627f41fa926f07de024c15d82ad261a4e6441c88c5277a16949d353bd93fa0fbc04986c7056e0aec9de85ad0ef612f422d8c05017e022a9dec5ad0ebe10e402280df274949be9d6886510960fd41dc8441264249ba9ddc8c5184149be93788c50bf23082937c9fd07721104937930727764ef42d684c7260a429c1a481e30c4a04d44488893060e4bdc3ed8afd17264c8c56353bda5fa1894707843b214e023406f938ea77727f42208769214e189497e83491462001457e8af9156a34a496b526f87a649bc9dc84c70ef54ee62e985d119c2041c24a8044a4df498493785d8a76f12f49d053b58e122bf29d9d2fd0b59) (ReplayFast.packedGroup 6 0x16949d2834f146a457c09453f1a7e22be2985d30b15bd4fce8ec93a4a7e3363c57e530b95c63b547565069888211cc23883b100d61da499686251a364c1c9d28c4927c241a401489e725ae27ba834d30b14ea29dc5198adf16f22cec5a6906916d54c2e53f8a3b15c62d4459f8b8520d22dba6cfc3231b3e4f8c220930b27e2131c25e84c50ed21bf437d8b1b102e20bc13491d9263a2c42134c473076201b4312915f0aaa066400d8015045e09a415e53f1a7c64fbe853846f08e214742f993df8c4a1bf40cc93b2a61711049ef876926154fae5538afb009a2b129efd0a708de1894035851d1a360ccc3bd8e3d0ea61d4411480430aaa053400a4d9f90ca4fac6cf84c70ed22c6c9d293df27db189c9e853dfa3b211049ef4d9fa7da4fac432846f08e201ac036851d0a460ecc853862508824e2c9d2877b1b3e169418481e3040e076c00d814f01224ea49f78dea9b3f4e949d985ad011e367c97f83031bd6078c9f7cebd162a4b5c57c53ed90ca4fac9c5832327da131c3b493a527de189c9e88b1aa7df47642208473076201ac3128d1b066608349ef8b8117162e4c3ed91eca7db0c8c853846f0ef601ac036851d0a46189468d83330ea208a497f53eba65a429c237847100d6148c3128d1b0bc2174a9f4cb0115ce0efc98453e783e22b329f2c2c510714f8e3298c0ca7bf2c5453a93d796762d3496c8d6ea7a32c446f38b14864721b419153c5965a2d4c6d38b8ea7832e1c3ed8b8ea75b1a942aa53958eda1dcc23742b385660ab41484a11a6d22d4c3928a10a6fb2d443458b6e9fcf3f9c5a65375834e33829b8d33f26e10c8e4348322a5cb4dd45ac500d8b4240328c5cb0110f62b2a1fac33b17950c8e1fa86190645460e32c806e9b1b2d142bc8b5694931a8c264ce290cf90c8e191873107ea148c3138441099210e422e846310ca217c5248d8d230629749d685d0a307189c71283e7268a0de443c8b989b1b217c43287310a4611048c1877d0c4e110452e85d9034e36348c59347012e1d7a6c6c4410c4e29748c8935294bb2e6c6c6937514ba35bc55d51838c4e38a433e937d1c4a0f9a524c4c907ea217c432832308c610e439885230c4e0ee422087610eda460c52483e71c4a4b949aec5e70ba14b96984935d1dd63634972887b27232acc7b38bb29c4b48e49ea4a498772460c32c806f003e189c9be91911b1a292443c8379260a0b1c1e98e24a6fb46441a2830326d736ec52451838cfa4e3c714c17d26f9132619183f5099221947149182a68f02449b551838ca6169c398934707ce460c9a953478ca6169c398852326a6003c9a34e2990ca0fd426485a70646194c39883b90ec24e3c714918307cd38a61dc8653271e148c0078e28a71f001457e8afb23b62c12714c6530b4e0ee471493478cba186e313830906f24d1a264c3230e620fd42918c43201a417c26484bd098a1d943b7886510be186a9bfc0051b1b2bc499985968c37148c1dc861b07ce4dfc0be867d07f636341fed23906050fee1fd83fd0e054dfe1f383b9230636369cb935c8c37148c30d817d0cfa01bc9bf933701d202fc0e18d8ca6ff2334381819d07d60adc15982ad05220ebc06b929783c2022a30dc5d10cee148c220937f0cb201bc94b83d307aa186a9c6caf1168e297455d5389959221ec57f461b8c36460c2aa9073215229744d65297919a1c0c0ce83eb26b60acc1569296a6ff19f4974937d82fe0c229b8c59716813c7645a8f1ca6b70d14183432390d20c8a0d1c1a703460314044530586fe2ada972cb0315d22e2c86b8aaea4ff1744263852308ea16842e8432387ea186419149a3a4720c123bad23906150fc615d927e864721941fa89a323fa19742d085a70ca6148c31387750646116c3b992e507e20d4491c8a3513fb0c2c0fe802087e30f9c4688c9486471dd44fe83f50a4644744d185a110ca174432e91fd0b4e194c313846f003e0fc41918dbd04d64c148c58f8ca60b30849d3840107ee0822191c3eb07ce23440488853101a0c8c9c643f184d61d9c8b49305058e23144298c8f07e20822982c3eb07ce069c5fe92e5800a2bf457c8de716051dd61fa89a30cba189c6d989a30eea131443283f50a46110432e865313fa47f42d3876925ca4e9491c930507de0244407931506094c1629183b9271e48e48ea52e5a60e0ee446792e48eeb21941fa8523223a268c2d085d10882197432989fd23fa169c853846f003e1dd49cc809107d60fbc9d393a48eeb09ac1dc931f260e4c1497a930707720b1c6f587750aaa028c3af83d504554c161dc88cf0efe4b966f58839050a0a1c18493a493fb0fd4291911d1346197c2d088650cba47f42d386530c4e1104049808f05760adc15982ad27324b9422d875f0eea27f46d988c512e127f61f381c51d4a4f023bac3b9260e1dd44fe930512e2078c9f152e587ea268c32980932732148c88e85a110ca17448fe865d0c4e110423792e50ee64d6c1f39371191e4d4a9b8c3e7055a0acc1fb83fd05224d4c0fe8a3501154d6e1e99390a5cb0acc15d83b926b60f9c9b88e110ed24b929b8d307077236cc3b4897126ce0fdc9be923aa6b70ab415d83d3119e4d6a9b5c09307dd4d6e41c8db2a68f21e458d49a390be268a990c8bb1ef544461639388942335bc59d49a387721104432932108820fd429183b126e6)) (q (ReplayFast.packedGroup 6 0x4b4e0488e0f0df2127c620808f088211b4036851d04ce4b4c11881e101120534312867f0d524b9c8e98ea9111e50bc3ed8ae2a5a73a64969547596062bdc31e8af0a5cf403c973547391925172969c08f00da099c048880f25fe1aa4312814d0112078458e820d18f72c546a48b128df306a4969440990d20c8c1d888650df21024235873118f651b657f945b800a507e91c9312a64b1a2c56c4c7b812211a4235857328b62fac9bd440987620c8c43288690df211a43be80911c1e11ac2b9808f101a1cc446682cd28ba1024a2f86b90c4a31ec0a681a100de02242ec85d30ea61694a149386a5c34b845cf44098122102424e8753002110260478d61081209ac0a6810327920312969c1a10c491be699280911c1e023c3988441283e1df4236806d0a3a099c16592d30df2232ca39819f28d951ce31288cb011e01b4165819928db107420f834f25811be63be86a928ba189409a814d034202240f087530bb24cfc37c500fa01e2d1a37ccb9b272e0d3c37c8303018e0de42cd8af11c822b5a969c08f00da099c466945d28be1ae4312814d0342022496985d8a8bf4bd4a2f545d8d5251b4312541fa64a0244707808f0e62110426384c50eca119c1188b99283e516c465945d28e619fc35c942325d551ce3128c7b029a06640378089083a09fc0f053259d320244707808f0e621104a0f93250112053431286a90d725162a0fc8cd0882131c25e941f28b251c635c85d0a8df1b9c20e546d83321c02a35c0e324a1505616c833b282951a657b868b15e5519e2d68705023e036408683312436010aa32c2870769518e4478b8d16b22ccc24090dea8c33b94840545f9d7e2e6aa2ec37908d2119c91c938d000a02f40428af6a8b71aa48dc545996122c6c5878fe31615515e1b8836d053a094aa2ac7ef114d514e61189c29cfb05c473e5451890234baa27cad51a1a2b82a26c14f00d605b4236944b898e131437e544997322d4ca23cb711fc62d02a22cb3d166a343458f4d3f82f634faa21cf2914e551065a5863d16690ec642f83b083eb499c0fa543f8b36059c2cb543d85b22b9a522c0a31d9a2912a1dc0ef14c102fe05f8040a8732b941df8afe876321a41d854378c7a2db2a1acaf917662b7aa19cea915fd50be57d8ea915c150b65728ac928570ce41795427829a0222425d36910954ffe35185d0a7bf45ec5604cfd8cfe4ffa425cdb31732187639292d88763212c191886507621dfc26284bd098e1ddc220861d27c6446467e875f28424f7c33f942528030ccc088832a99fb1ddc3bf8441280219fc35486a5285a4f6a30ed3530efe0ec423284c5098e1ddc30e93e32232039c06f806f19fa1d44a1093df0d4a203415a808b03fa0782a10c54d1c1d33f626284bd098e2914a1081fd0c3e429c37e88cd082633f230ec3b10efe131c30e861923b118761d8877f097a131c3bb8441265a4c1c8ec85a70c3a509c3ec92f5111d50a60fe81e105060c22a13d3070ebe50a451a80c5064e509aa14d307284e10266b08a448763303420487d907624d4ca19942a876310243ec83b1181a1dfca14942f286719fca18c88f173550be26284c7214e189437e9377119a104c00d80c1249550a63bb84090ea21f642398c0d2852110433f888f260d50a603583b10efe189468d833328511026606877f097a1ddc220875f08124d4ca15867f0d521a94051942d973608a49f9542b8efe500626284c7214e1bf40e188cc881311cc03687770efe12f43af90f30762303426284c72802102406b9421948a3b349bb86a90d4a005a204c30706120ecc20484070e0950063bf87772842035c25e875f088229141139401285311049969307284f4bd49f95425a60e508e75b8afea8431ddc3bf84bd08e6508c00d9420a84701b41038a3106120d3c1d954218ebe4da452281db061239445cc484b90d2212aa0fc6a9214d50761a78418a837001457c93ab185a2beaa0cc37f06e1505e2ea80bf1d8550561df8bcaa8270ccca08c0f90081503e58e940d96163554587540ba5fa0c2270acb57171634345984d339c2a34caa04c21715cd409e196832b0082088c670484b90be212a7e8c3bf15ad212e432884b204e3f44263876908824f8c983867f27f2501e0e19104a80b33841964fd190ca212c813832308823f44a00540396622e2c66b8b56a80319fc9f99306a7f71fe416293609fa31a8c35286a91fa21dea9d4c22906653f469d480151fa2021c19953a98ff208a49d4502790ca212c33f83230882409c26384bd0ed24fec9ffd069260d4ff619d8aa8a7f718642208bc5260e4e948ec8345065a0cac07c820d00864ce465580c70b3615e45a68b5714ea2d429fcc88f162a2c443ed8a75171541a69fc906911254fd67088f731126223c98187290e4a00a413d93a314ea28ec57e8b51170a2dbc8148dfd1ec5409e22093070cfe409c9f9d31f27e341a49f7cb03077e2ba2834d30b077e4fc2813c471204e16949d2834526b60cac0ed8a30a04f18649f94d9f826628d4813812e9097367c432844120d2148c8068c0d0b4e4f8c88e846f0ba21da49838e11274a48e49e5830503c60d0c39492db109541a66cf8865064641a446493ef214f131c26286faa0d341a485384c727e5429e83490a708de18940358d1b27e94fe65818b8b17262ba49fbc7db17654fd68538ea527e6) (ReplayFast.packedGroup 6 0x2aa4a0a8ae28dc311049ec846d00d60ebc311c62326f10ebe35186251a36322a111c3b1001e1dbc01788650ec221a42208d4d04ce088c1d793a925ee4ba48e98d49041a488a111c8690762003c3b08865005e1dbc236851d0142088c9c68d4d23a63af49e3426797222ab45c48dfb15cd088e43288690762003c3b78761005e3534236851d0142088c4648e950cfe1a94370422388da4f6439883b31b4500be43283b1001e1d843b780a110d20c8c186802f044647fc1338005271e285c52d8afd152e2bdc57d8b050fb61c3c44781970d1e4ae466c426790ca21a41d8800f0ede1d8401783230e62028411191ff08d64cdc58e846b0e624cdc3b08b15162611ac39893370fb6234c6a4888f08ee083433f85d10bb249d42d280412852078413382b501260aa49cf4223844619fc3518d0f000a4de4973cafd1ca62bea687c3451f49188e5d08b4716ee18f42cf862310f1088e236806b27b24cbc3128d1b0bb20ccc24f8093045900be43283b1001e1d843b780a110d21cc4191802f08d6088c1d79337000a2bf45778af715f62c1457984810d161f6c86f43af963a2c549d7940e84471d8409392e726ee11043b787610c0a049c973830d04462324365858d1ee60ebc4c688930be6070c33f86fe931b4fac4acc7db0e1e234c6a4888f007a0a8429d819711de26344ac86a10792335c54d804d15710ebe7b989ef15fa2e4c5a88b8515522cac5638f03067a12048bd887b095e142ca304223875e1cc42f985ad01c603647688d0f2802088c0ef80872476159c35286faa5cf2c145cf8ba115622b3c1bf82d3067a442e88582f2824f17cc8ec402f90ca0ec400787610ede21a4191844127b211b4035812725ce4ea433f92f70c4a346c01792e8a753223c97487db17162d3c59e8fe316d94ba65c98b5116de3f8c59f41278762003c3b7846d0a3a4f644328761014221a43988323024e4ba49c6c8c91d2a19fc35286e10c414dde5809309955a4c240268aca8dc31b841628d7526c11b8600b80150dc14ba6310846d00d64f64974867f269b4ec444752e98c4a346c58a8b13005f1f6c387802e8c432c145ca8b8d201e2b3c2e6c2d3181d049e9ad92fd0c4a1a940938343280a0b149b08a811d9e02fc198412787664d12007c0a110d221941d8800f024e18842e652c78a9e127a93cd3c1243b50e444851ff8d46176c9d98e0f0a921742310cb9b25464e5a2e6c1270b9a1cc4236862117364e5c88490a6a23f0cec57250a7a7b2447a310c51d0e620ecc31093d917364e1c6d1cebf0cfe502c3124621919a1a8c209c5e70df5049e8538127082611aca3644138b9a049c3988b9b272e44242358da317d648e49d98621258e150437e84130605429e2e693d9024e1cc42208b9b214e4ba4a11867f223f189497e8064a14f2e6c85391098cfe508a853c5cd173611b428e93d9024e189497e944d00364e5c1a7924a8c470de40638308824f173439881268c431bec88f93b2824f049c235945f1736188431185730a8217cc9d94623919a17cc37d412788da1474a2f8b9b119a188409393968c4319fc75f41278df61c040908127060d17363b282cd973605b69e091d317662b92007c0a110d221941d8800f02da1df43988323059a041c020934d1c1e4f6c7678a450b9e17349d9932e859b4ea4795833282db1d948ff932c817b2bf46a48afa801f02f443280a110d20ec4398832302da11ac166800f26f50c9e33f8624859b0ec4191873110ca21a405080bd02da11ac3be83270aee0b34310934d01f20232310ce0f0d8e4f6c3128229243a030e0618040859b38f49d482cd27b609ac046833327921d4c3a880c50c4618842aa432790ca0ec4191873110d2028405e816d08d61df485391090d4a4d3404680bf01861894a1085490ebe0c9c183937aa21323340b685730be6519a853c3b106461cc44328869014202f40b6846b0efa38f49d482cd27b609ac04693c9221105b63be844102da429c974834318924f3c18386c70a9e49e405f50a788da01ac9ec877d214e346c312867f0d4a4edc9ed92d384521d7c3ec9430a14f01b49d48c4905964b0479e416d88822334a24846d0a3a01ac9ec877d02da346c31286a5276e4f6c114875f056a0784a09416da7524f6c35286fb0e02049c19640bd90ca028443483b10e62110426384c508d21d94233867725a64cdc9c680bd25ca35bc31e8b9b2782223c33f816d082b001457b416d898a12f4263832326ee429c31286fd0aaa51340b68413081e105400a80c300de0cc41588290a6ef13142638e0f0a96070c37e52d3919a516437d91ff8cfe20b65cd8409a782223a050c86910ca0ec439880911c1e1be4204876f0ec2127c62092d308d620b405091ff28b6474a911d223255f4bdca1752239a921f6c995888f0d16488a6a6cb8d15622bac10b8d4ca3ff1aa446481bb28ed028604783b108121d8443288690122383c37c876f093e310439892d3105a08c440791ff0c4a1aa49cc88cf255e07840508088a3ff023c1188135029a02240f0922b2422332458e8ebd23a520b674c808f0ec2024470786f906460ccc116801b03be0834407876f03061c6c220882d27324bfc1368d4d1ee647fc58a940f1a92465c4f58b8b16522db497b909a905b1aa48af9377105a51de2f986fea6ef1aa42f993769a9b2e545c6870f1a99))) (q (q (ReplayFast.packedGroup 6 0x219442f8625026a457c3028da3011e051437c826b045a01bc1998d4d27c2188c4c6837910ee474c75e836f1c7e39043c38ae2931b0a4491d8cfc8c4735343658623247233244468f7323a62ecc4c68ae29b473abc97e94310c460c249e38b07162a4ec45898da724422bca310c86522be4d743104cfd90621c02310c605289a1b2c3108623a71e2324418841c859f217c4369377064611044328869059e188c67e877f08b64f5c42586b900321ddc33f9439284a4ef49134cfd8c4621a4432867f08821a94354801917361ddc9cb8bc52849188e432873108c2188c58b4bc584520d141954623973638949cb42cf90d22194436867f26ee11043118da3059e1da4973844110ca21a431187692836116c22c867f087241a45e28cfca0d3384498390690c3a078c99b42cf9b464ddc436886510d2188c19182cf0882117e5888b1b1b1e2c52167c44110d22194983867f0872117c3bd82cf0d6a1ae400c87f90ebe08a498f53f186762b5a98fd3f111250b3e98393a5263e4fc41678343189203ac97491e901062dd222fc86910ca117c9f9d41f2749368e9bb886d10ca21a4311867f0882368c2638769280e4b9e9fc938a9b474ddc432886d10d2188c354886910ca10e4220877b27e64c1a311c67f06461104398845d08c611843b094370c464d346d18b0117222e2455680051a924cdca044da39b464cdc00292e6a86f19fc3519437289b4d345998b59171a403c686543783861aa435186cb0cfe1814a1b8621a47218844478f731126504c4c687db077e2beaa1cd369162a3ab458853f38cfe1a9400c87f91e724fcaa1bc8c90d4a10741628018a8630c243105429957607c454e5413a8262caaa10c7e9133a426a6e4cb35163e372459e5413967e2e146bf8b50a7d715142a98838a7d30b2441c53e7954e1f6c55453e58af2303a9ebc6b50d4a212a9e9c7fd11664f929e7c88d0e994f2696b8ead0f464e7a9dbcb9116f62b1c5548ae303e228029d7c54f0aa61d7a9d4c25b03c14e7e9f38aae9097212c167538f91923a529c6d44f15b14dde4368268a6e70e34989536f96221e8c58a41238612048c181536797422e2c5ab8b9326322cc251ac63d167d212e425870925d1187639482cfa7ae2e02134c85f0eea21940078269059e18743b38a3526a547fe9cb938a946b1dac23785230ece11048ec85a5109a0c1c0f1886926dd1876167800f04d2219430e8a3523fd4cbe4348b1d13fa00141958afb15fa08346a451ffa70e44664628f3a946b4e5451a9109918a0d448414a35876644fa4fed40f162a3afc3ed92f68c3b1dd43bc82cf10ca4d4c30e826908ca003c3ba8351247228d488485a713fa47f2884c269098e476230ec865059e4d4c43282cf001e131c4688c95173621a49e0940f1d7e19fc99642cf801e09a42f891190eea4f8c1679395118614743828471823e214a167c86526f6003c13485f10eea4f8c8ec426984d2003c3ba84710ee64a5a134c00f0eea11c43b5877310ca0c8c134844117360b3c43493691c224f8430e8874a0bf2b7c606c3bf26cd0b3e837820d10d24bba134c00f0eea11c43b58773098e4dcc9c08865064609a4263916484d311cc82f8b9b00da0b3c43486772212303413486fca0bf01b41a3906f22ca43cc1d983028eeb217c007876d0e62219482f846b23fe169c3ba865326ad1dd658b83510ee94bfe5cd8aed278238fa978cf7715c94b7e5498d89156547fe8ff800f0eda4a5e432937a87fb0d441fe51ff801e1cc482f91d90b4a2134183505f801e1dc439888650646417c62193d900d621a494b87710ec61db48ff92dd26a61794351933ca3ff1db43b8876323fe21341968d1b0c4a19fc2e592f0a3ff1db496f91ff26794b7e3b687630ee20d341968d1b0c4a19fc978529780da01ac3b893d918861d8c3b6873126ee0d44181830725fe4b7c42480d70242107c16582a905564a5a96fcb9b265e4b7c99ed3d30ba54cbe752932ea5bf19fca1c92dea6730efc57252ff86a23e9483792ff041a403c99e9338a6ef0ecc0aa532f86a2339c20791eb0df204c2992c5ff22c94bfe74c93cf0cfe4bca96ed3971a994abea208b5694932d0430dd2dd17310ec6a1b8b8a82ab0d4c181400f90be21941d881550ec2003c3b28c430ca6169c29187310c364f2c9a9461b8ec22c5a0aac865001e403429183b10e621104524876f1886169c31391fd0ca6055430d93cb000a4de457d88690c32356457e527588ee234a30dc6270c3640d60028223160505561368f7302aa4f2c00293791396285c5778b0315ee2bec57988791aaa327c34587e7206a15620aacb1b02aa088a524c865001e0ec43be900d0a46189c3988441097a11a452e8a490ba247fe3519352949329249964a5d94ba0ebc9e580c70b3e2d021d7cb091ade2c2a111c87901434c14576402f81fa3382007c85f10ca0ec443480a1001e1dbc3b0802f04460ebc8ff92a3244700148e9513da54600121d7cd4d075e429e9f486e1a3a64abc64587db1a922ecc447932526550ebe6a693e91a9a049c8e993e1075e2e145708ac5077e4d7a1d7cc8b11a6476c3ed83bf28c62b5433f913c844700bc1d8800f0ec21dbc050886910ca1cc411186e104ce1b849ec846d00d60ebc28e806d1b4619fc3128d1b0bb2127c2a8809325fe474c85380049b4750bc7298c8b95fa) (ReplayFast.packedGroup 6 0x358a52ec655230528462f392bc806700646708032932b0f2c946498d879a23324acc6530b511dd61c288788c3b080c4ca44c783ce11c616a845f842207621fec95923b50fee2f381c313190ebe4b8806e864731c44c042698ace0fea0a7c3511461048e432885f001e053c09185230c4e1104434886d04d210e41d7927f0646194c9f9845e875f148c31384410e621d842318a5d087217443b084630e62148c5cd93971c52179c33e4323888211d43b49370801f217c00783230246148c23a814f0c4e1104434932d1c22284400781230a460c8c23a88691c2221940a7932d10da11041d7867d274a18740f18e28875f1104191800f0246189c291814f08ea4cb41d784c727024af2191c85f10ca0c8c0918523001e11c4436877508ba00743988c690cfa2c5c1fe80e90bfe070c1aa92be98d3196471493528647217c19144c99d7a2c72191c86d0eea1174191877c86df3a64a02432390ca21a4007886d0eea1cc40a781230646110431384c9075e007c291836f0cb201bc9b582c71192107414886f304d60ad44b844c9887217442f3836f8a4613241b749fd953e2d3c5a88ad9109b085c9a0484b8de61072416ca9d042e2b5a37ccd6f167d19de9a0874d09022caa30cc5672759003e432800f0246053c29186770c324474917886910da09a422d8dbc8cef003c09186530cba169c0a785230c4e1db49ca911d003e48bc434886d22324e2c81a8a31068e27f2007c865001d1886387874a801f048c2d0814f0a46003c30c911d0ba1003e09186530cba189c220861910d221b4983800f08b64d9c43a931b0f5a1e8c9be93f48c33118c9bb44718eda1dcc23a443b95562e1c572821725dd05566f38ac6829f1864091c32326ee007400f843b0872048c434885f08e21894436886502aa20b442586210df21dac996867726a64bd40a7808f18d11be643293830122023c37c880d0ef24d4c6338f8c8c4310e421d801d0e621d8c9a986770c42023c37c8c4125ea31a2425c86510da18948af91551bc6131428e85732702024404987310ec6188411692dd069a0caa416c1550876219400f886d003a10e4231845b1059053e0a792fd1d5e01a44fc482d8ef220b4048808f0df220347c6832d18ce0d2c8ff482d8c4a4bf475793b3109a38920aac43b10ca007c4368625003a457c21c84410eda1dcc3b3882d270611d49c0808f0df201b41168c41040e0ccc6c8884b076605549c3484b8eda1dcc3b38d4d118a33241a88307018e212c9f04cc9a582106c4268cc89b23230ca2e482d8ece10ec432801f10da00748af8439245e20b488c938b1b22023c37c822d066627f26c8c7670eda2194312814f25fa3abc9d9806913f22134997482d8be22632238c86510da11c433f937710d2048c00f83231b92429c83491e51b221dac4164d9188ea2e6c0368779040e36441d98155272d4796398846126a60ff458b50698cfe2c5c463934920d136466c89068a14f372433f843908c6116c3bc92d320d3508c5cd4dc98cfe372483490a718d3479400f8c6924321dac116906f26a548665cc936908ea4d4c03682071ca24d128f2c01f0ec608b4634906f26ad429e6e48439003e118c22d90690ef23e347a6884923b24d4a834c553101938965cd8305272d372635286a90031368e3b58ea499fb2b7431e8ad6946b28d45b74c698872007c7c6882c97932f247568ac697933ab479f8aa888e3217c23848cd858a1072238c12306464ddc00f843b10d211c443688cd0ece19fc432934d163923363b387730eda11044628bc927022194664884d119a0cb419586f90b9608b404986c6919b21349c293e1119a492c06385ed109733f482f884b14ea31a45a84cfd95fa29d457c48cd8cfe2332664d3851842323c9f0800515fa2bbc57d8af923ca2bc25e4cbc90bf22194429835126f12f262fc888b10a630841a88869000a2bf457d8a971bf62b42466ce11111e4c5c981447190d2048c43287670d46230c3b9867f119a1b8c23881c3289911c623885ac919b230c3b6867f119a4e042ff8704919b230c79d938b0ece4d32425cdc9167d1b8654f8b4f1bf62b62167cb3b24162d32091d37708820b3c434885f02461b84466845d08b64cb442548cd8efe1b8421d886510be21b4312801d0872110439884632892176437c862126a51b8600e843b22be512c3bf843b10be219400f886910da189400e915f087211843be86e10122023c2b9880d0e023e3474c88cc8dc31cc4432862126f5048e9bb82cf10be2194434886d064611040918bc90ede116422d932d0ed24c1c708941b0c3a117c83481e325c24cdc3704bc98876217c432801f10d221b4312801d22be10e42208cc91d4a33f404886f9273231049d2845f069e492c5e4813099fb053c03482070c424e92664c43b10be219400f886910da189421c801d0e62118c3b0836f0c42023c37c822d18820ccc8538d4c8c433abca05436f88721104002947524464efc9bf4123a6ee007421d82cf22be263426382cf26ee007421d915f131a217c1b7801f10d221b42208621199233f423a806d0766081c0918b1127922c5267ec5f3131933264c694730be64e024c6d2190df9188e3d18afc8c43189443692fd029e4e0c034925086df4ddc167843926ba11041919377003a007c21d8439059e21a4436873108ba118c23087610c42)) (q (ReplayFast.packedGroup 6 0xec36c88f9126e25a4976884524ee0b8c02c82511f9d4bb629d85b7085e121a973ca5715164b4e1a191e8a51b0b841b28a55085a2f6293bc35b1a622c6a171c955126e0b8a91ac0bd154a02fc91a877aa48f17bc32991d8a46b1f6c5888d49246a223c33f92db23c7232460ec1c317bd11c61c9888886c315bc2f186fa817f217c05f42e385c6002427087950f3a1e9c89240bf817a02fc5238a8b17162e045c98aaf27462b3444791ed042a085c23888d2817f307405e877b017e0d845bd8ac715520cf451c886d15f9464e4b28452a2bf19fc3458b6f11924556329914a9e0f25f48f145bb911e457c3a343619c220d84783830d0b1a384425386050fb6455498b8d6b1866379c6988bdd0a1a09e40b485bb12be259467b805b00ea046a8afc4770cfe322a8aac7db14ee28cc5528ac3111e234c95c8471a3b614ec0cb804d19b102fe70880bf14fe28ec4f78b7b170a2b1c5548b3f067a45b40f887a10f5e1eb498b8a3913aa11242388b6f224e2d4490582d505ae36bc5dd51278c0a16d489387d91f2111c631e8e811ff623c4476893b11b609542385127919215bc2f186a312e2297437d4f91911e1d1c86088910a76065c06488fe817f384405f8361954e2b149888b78817f3c1c1868e110fb621b405f83611f2102fe3ed8e11017e0d863d193171ad6379c698879728524eac1b0858f181d02fe56180bf15f223242b785e30d46449c37d4f918fb6279c53b8aa515862cec5a6920b0af2223c16b8c710d3e3524469848314a902fe3ed89e7154a2dac96c888f0d224ae405f91da9e0f21b48af4c1d983a2c6a645c5dd0ba1307605e8c1d260a2c4454c8f8b156d307605e8b1510da2c449d58d6a817f21d443c8de70f5229dc4a18ac2817b02f405f8b9a864f03ac62440bf817a1dbc558886910be2e845cf86051c4e47fc78380bf159e2c741a1867722aa02f48ff86051c4e2e7c42f8ba1156202fc56788690ede3c1c58e8343168e0c9c5bb863d10ea21e43d083790e760c1410080c723a235940808b58864f02f45cf876f166647fc3028e2710be2e8455880bf159e21a47838b1d068619dc5c6919114ba49dc5ac900f04cf30749c740bf867a2f4205ec0bd172e21a405e886d16021dbc133930916320d0c5c48b910fb622441dc8326817b02fc43680bd10d24e5c93c82fd86864d8c1dc832b041a4bb205ec76f017e217c436886923fe0bf464583430cee02f49d18f9122ab47f468a4f9190d221b48ff80bf0ede0bf442f8c8b068619dc05e92dd22aa29ec51b89eb16522e1459e87e30fc23e445b688c914ba46449238893232621e443b86470c8a1eac7b1524796da472e33f8e94a32323241a1856d1062159c91c927308314556434886d10be322c1a18677017a4b743ed87e714fe28ec4f78b3f1f222dbc8aa919128253e4631e8d37216639dc43c83811f21455633f8869167e2cac1a188c914ba46445a88e9518d2159c0758dbda4e60cb233bc06d248d0ff62b6806e817b21a4436885f19160d0c44883b9064e2e2c448886910da0ee4195820d017a0c9c5c28fa523950c9e195820d10d2352433b8fa516a10bf642f886d10d218148aa8a8b17162e4c5818aaf269e50541fe40bf962e4a3442f886d10d247fc3b78c8b017e1cec3e387d31b7a4b4a05fc203040221b443492d323fa36f42d8806f05fa474468d80bf09d60c9c9a652d390d24ec496952dd95f61f6c57e52d390d24b4c54c8b131436297c4e78b1516122c1c38792b92182234c448934d08f61b6480a92a511ad4b4e4368aec9917322c9f0528d90be21b443493970ede455458d527f8e221d1a725cae506762aaa5e8d17b17ea1e845e84db9890236e4725524b811228240458343280936f60738dbca43323844be9218a4470dfc169836aa44323e48a2c7132289425610a9094a43312d425b85070abd3c1e5c68b9515622e7c5258a8f1a9a2bac2da82d90676085c5e583bd0776303c9a0831d0fba02dc78351e58ca6049a7aec38107060d747ae8f62a3272c4c1c1838113d628dc53d83b9078622347b18fbb16da23248c951cb969e22444478b1307720f041e192f70d3a23248c9887910ee189c28887ab1302191c0938b3ca3270de41c083830606106c4c08203038213f403750a7952e0cec5684c8ba3a647946458b8515c20b6419d83bf0632429c8968876a14f2e145708bb3146e29ec16c91e5067646048cb83bf217227ac1c191931a32429c32286270c822cf409391ca9917322c6fd87db11a635248ed89c714ae2b546d3847f08f60f0c56c8a5505c2303c2bf92a1105947fe396800ea3cb2a9c55493f71529464e53d8a3713d62e1457087a905b246045d991971a314556302915f061a45545298ab5158e2b1400283fd8d960ff28aad15f061a18148f2800510f645ec365851122aa464c52783fd1551464e1bf82d3009a3c0c19e91db1122224c63e8c231dca29fc51d9192a3cb2bbc57d8afd0fb6234c4478da708ee19fc9df8af2a2bf474c8af9183958e2b145598dfb1525457e8af9155954e45545c2515f99161f6c9af8bb3009a2a528aac04d26bd429e43a93e0a1132c7c31e8b24a0d31ff416282bca06b2cc42408b569f1b1fec41c4eaf8ff6229a712c5611071372644992f723b64df26ded1fd0b61132e38084cb0dfd36461a792aa999300548444c698af2) (q (ReplayFast.packedGroup 6 0x5096a0487db09022aa46978ae2a8372d643ed8b50a8173d9c567540996561f6c5995407a6062e0a9fccb3f0fb62d1a9f9ce11170a4fcc5c553f5850a0a2c20e53f396f22cf459493d78f4634229e4c56d24714f1e19b8acaa12f033484b53bf87b20f6c66453bd84061cea937c09124dd364e2868d92a7672b0c3838ac48d131c4438988d714c21a242df53b1833a069c09853a581e2132a9ccc70716f94e561ec83db15194e2e432800ea7071ff41ec88a6a4772bc44168edf15ad41ce854837f20e50e561ca923aa7031ff46704a418676085c16c8a40a5cf0cf451c4a7b94f64b9c531537f802e00644c95367a6ce2c9a9bec5b114620c1c0fe91fca6ef1d2c18a8844a6e328d45c9536796f22cec6bf8b4ca6bf2bec5798aef266634321f2c09101261fec1f288a6a54f4f4496c8a3516124324587515583821c02834c3d920d143e607d8040a12f032c4f250438e0e2fbc4f287249fd3210c2cc400f90be003a05ecf2f179e3e9435a86b9012d003e00780bd1735348687c91fc85c74a8498092a7262502f600780bd16fa003c5c3800f05c62e624eec05b13161932171c00f05c62566434840885c7003c4f98a8305c6410a265c3391a41098613081e082ef05d40bb8304801f217c007405981620342007c0591742132c05e877b156221b4582935f001e001484b8b77160a3fa45a3400f97062e3438386a30d4a1aa42b789ad22aa2774007895893bb2d645c68a4b13fe2a3c3028b47201e1c1c42290b508a2480417089dd089221f41c189cca2ab0b143d08eb90fe64d82265c85f00b24554265886d160a02f43bd8005212f425c980c5f723b1425e05e805917422e0c3138de7212d4556265935f017a23248aa877a899701644368b05174202f45a384cb16ee3fa631e8fe889974c049af80bd11921dec0e184ca93bb1c1c42282df05c211443238d1919ee4d9c46a8a7513b94c0602c886d160a2e84313930110f62b3a980c62700b221b45828ba1017a4dc47f4c87916ee2d1c8598b83171a1c1c22889ff151e0e0468c896710ea292c3bd8ab1094e3fa49808449254a084416f90c1194a45d429e8579090d4a967e292a511a94dc69af8a5d058e195491c88c900b221b458280bd17062e34383877b0ade070c3818d470bc62bac8078eb2a6d711dc65253678892163c42282e105be235291dc25b03fa48ea9afc05916393f560d58fd4a6af048c2944de9858a1fcc6f4532f818e3592996c57915ad0e963e583a5111126d600c89b4a63f485c1e6841c92e725cc4225125926e25548928d1ea62f2bdc1698ac0a6232c843458b24a613394c5a853079ca62caa982c707197e224c6a28d94a5cf027c04c8a6b090212da969cd45107e244a946c2ed0b35365693b8d94a15b191c8564c858ada3212695c59f0b2e033469552778f5e4362472c8e512f646ce02491b29b0f078c6c3524782fa01ba02cc85f00b221a405e8b7f173a2e443d18aad17122c649238d7d1595491e5c48b911bf64b4c57352358fca12143a3515f845a0cc28a1c34306553c3e2ae86ce84bb09747875087802a421a893c52d0da90a5e8038891052e0a8411d4fe983d21c8c2cf859702ca34aa642c7b9024632127c8c55d0dad37ce10a87e723d9364e2888724990b1ee4277895b8caa14a218fc7ad1fd24802064c03d00761d2a02cc86900b102fe1c38c8480b302f43bd8e11017e01645bd8aa901920c7c42f8b93170a223c3f38cbf13de28ec53f84a7216a003c4ac8b6f1bfa256c645c6410f5a21d24adc05b178225f45d4855d03161b524acc5ef12b1003e2208d93001d0c7e5548b8516f6384442f831e8b770a046f9431f967e2e4c4f78a3b14fe0b9422885bb16de29fc51d89ef197e224c44787e7162a0c7c5a88fd9241615e40c980b50b7e0c4c0408a6112b60b7c1e445bb9a6e18f46fe909f241a21e218fc6a31f21032602c8b85017a2dec05f8e110ef6217c5c9867f155203249238b6f0d162d4418f833b1f7a2b8a18fc67f248e2dbc3458b510b762aa42ee831f15c6322c99685d3091616a42d781070082196c9ac8b14863f085c3a5831f0df311dc07585d68b7722342dd8b5122be2c52064c533216a19fc4f78a3b14fe2cfc22880c9066a0cec57186f918fa449c8628b508df327bc51d8a7f077222347d2874716a214ec89340c9967e114429990b50cfe27bc51d8a7f0c0a2c5437c8c7d224e2d447c88b6f0d22032404081e9042225048a151278d3e2ea47e78bc09f2323242b790b5224e178c3d091bb0df5032634880c88df32cfc85a89ef147629fc44686f91f223f3e3238951a2fe21e2228c4510f5a1c9237ccb3f13de28ec53f888d0e8e3e4482e84510c8a1be202cc0bf017a1dec02c8aa716f23f3c91a89eb146e29ec1728d6b14ea379c69881ef0a1a05a446f8951111e224c3f08f6307113f3e5bc86051f9e48d642f8b8a9f9f19fc4f58a3714f635ac53a8de71a6209e4313850d02d2016c68c897702362f748cb869f0d222d3c5b68b130bc615bc46486fa823714dc08d4059817e02f43bd87db246a0164447885f149e26fc55782e39ad629d46f38d3111a614cc8ed82790a1a05a482e40599c22129c42f91db11a630cc3ed91ed0422085c10a888f05ca016497381970a76085c10a803b010223e44ad896907924bb4946884480b3181452f81970a76) (ReplayFast.packedGroup 6 0x43ba630c57b24790e5e1cb8c60a13f3ca484f421f8a7e087a2accf290ab1273686889cc9c8b4344722404d91160132424c3431091300604e8c00a3bf12649ae5137834244da6f4c21723bd1ba63748de8a497023492552b98e1e4ae291fc345247d34b63148d2c9d63232475852038ed2480a795c2291e5502f61a280bc898f1c4c26351118f964442a0cc2d328314e0e35692948b570cf42d54fc984523f221d2c8bf07494db645993828237140408d52ff868626da94bc54f26d90176147805c8f7b1ef439b47df8fbe086c9a0505f815a515a62dc11323a1208e41e8e930ae1049642f8823024a417c2f2886518b6213c42a88c3252e0d1c43492fea52f0494411905f0bca213c4619296a0bf417c1aa945920be0d1c4348865289f2bb4589944f163951664328b1b163a37dc11a8c5115e1513e58a8ebd23b5417e092882319b93146587863d04450496411905f024a513c4638c50a89f51645a99459289e516aa2fcdbb2861350e2c28d42a8bb08048e0545b9046417c092835121462e6ca2cc82320be305c092544d8a461cd2092d05f024a51346ce8b5320be208c092944d184e22bc4638d9d1736513e43493c11aaa2dc2a26d05f10463dd44328869289a2bec5b68b4f171a334c570544d9a664f8c9998c0f15f94f8e4328004a0bf417c9f18b171046512e46194498bfe50de1a98858a7c74a5c82f882310ca4f8c4348b0b16262c1c58e931916294f8e4618300a78b0a1441e52c383c60c2a82fd05f1625435e1008be0a0bf2194434905f1639398e1a98a20824b435c96181250bca208c5fc8b98824b4b0c5a290d710462e645ab8b811716230c0928e631661049646185fb024a21627bac8c71ee94b0e86b92c3118e208c7bac5ff1ee94b0e58b92c306aa435c4618823278a179442753c5a5860d345898b1125862c2c38393c50af20d4c89dcd3310890496461856f17be1bec092913b09aa10e49f153c5967a2c241a8886927ad4b0e86b88231186214286bc86525864f14a1b8b13286e2bfc9bd8335068e435a9e2d2c3278a2dc2a1bc35126a54f169618b87286e4b0c41188550bd24f12a1bd2c317362d4c3458958a1af2c7475e8ad321ae2a62961d2c3286e2c3aa1cc28b00dd50de9618b1b258650dc31e8b08a86f4b0c43493d0a5870d54a1b4e638e0e113c6a892c30e4a1f64731543790463052a1ac83d055e203aa18c84317a60c126a6caeb15aa353456c54258a4e147c41e541b800a2bea890cb6b164a1c1c890482390be208aa01c10723a14096599900f1799208e4119025170d4fce09188690fa140964329024a78b21a464d5025904640949bd4c9ba6d2326c5be5311a86a2e0a812c86510d2208c166938b204a21a49c593110ee2208c9e245418a8214542b953c597364f049e2531190462e64432882326222df29f6c44f16654c46411886926222e3c5cd8aab1bf62b92988c82310d24c449c553858bf645929bfc86517354d4600a937ea6930b645695311868e47a45c7482390d2208a6cfc0e506a617e46cf53078bfe3d22982c30303c62fc293ac1db008544ce5798af115de353457b512195462d2ca288adca04f448454f4e9b99a62a7a424d273204d208e9c58823118a2c4c9c58823118a2c6c411882102464e2c46188c510921db474d93ed0b51417e58a87db281d208e432938b0eda208c899905f15f62de45c68b8517161e8c93a92f71e9a50ba93ac5df10a649d48bd8ac4a4eb0d44589505fa26621949c5876d1c221dcc82f8ba117264e8ca018ba124ea48ba82fd133104621949c5876d0ee6417c982930716b22ccc7a684811d4d4c1e2ef93071d722ac46be8acea60f369458e5305a7161dcc3b68865104644cc82f9349260e4c4457e89ef147629fc5a88b6f0d164c12988d38b0ee6208c432913326924c1c3ed9351281d4c1e9889306a6a31f6c9c587730eda2194411913320be38449a49351000a0d448f4535199ae2bca9a4c5df245e11dc4698afd000a369458a505f97062be482f8005192a177c98d513390464e2c3b6913316f22db45c28b3d21922e2a899c82322662c6c74dd38b0eda21943b9938518362c4474d8b14a267208c432938b0ee644cc5a28b311ef64be498ecd7f16ad44ce9c5876d10ca208c3b98f7b18353a6e3ed8e9b08ee4d4260dc9fd18362cac59390891bcd306e60d8b83169a4b6c6bf4c1b889e4bac60d8b5116de35363458d7e98371e8c3ed8d51255e21d24fecb39166a2d1c9fc8d5490474e2c4fe86530be21bec2d48823024527f64fe938b0eda1dcc5848b1b160e2c44a128b1493fb4e2c3b68773226635344fe8aa716f22e1459e8b4f16522e2c3d19167089e3cfc56249fd9a9a4e2c36588650eda4d244fe834b18420cac2f28c1b041a506c8f649fd9a9a4e2c3b6913310ca1dcc4fe91671bc611dc98e8ba117262abc6fd8ae8a63b4fcc9eb931d15362caca188b32a7e73844a038746a63b113c98e53d7967e2cec54e8abb0f4635f24fed41b13f94d269c59349271644cc432876d0ee64d1c7bd93d69a9b4e2c3b691330ee635349f95425889e29d26a6c86527161db43b993491a993f467e88af0a7af3844a128b2116ae2d4459a93d71699509670894251a9a4fcaa12c3d307aa2a3400b8015003228344d4899327ae26aa6a6c5b51c223534a128cd715362caca18cdfb15a9))))) (q (q (q (ReplayFast.packedGroup 6 0x2eb65d6801888af115c25754a597222dfc3d18b9ca9471234267426b91563d4a104c26b041152860e2817502f216b2a4fc0d90b5d34862fc91d901ca0d4c69085f906a62e940918854a40b1d9c902549d893a3212a4dcbe11f720814036846ca9332bfc76f8ae4a40b1fd4902549786a628a2a4ac1770389524e40284970ead309e4628c26a923334400b548f968e35945ac548d8a9e154c3ab548b855e0aac3ac548985620ad43ac4de38936378aa43c44f03e22a6aa01cd6b280551b61aa8a28a8cf125c21f4bdb990a025c5ed87588087010c022875c975b125c5d654098032005ca2754039fde2caa958cac305a22b7a944d289148934fe59d8b4d17064b6c8184c858eba2a043ab454d8a9a15243ab4bed8eb215443ae495986a62fb2371d21708351a9ea048b28824b003c07486a310da04921d8d2b11d0e1e7a074c00f108e1b8c4368d3f076203a4463835112b23214353532d850e20f264dc01f1f711b8e007884710da34fc09283b10d4a1aa407486e319351a9e3538afe9937003c1d881250d52326a918c2c3263d326e1aa81c30bfe3a948f54c1b86aa070c60d451b82ea108205ec0bd0e6a146c03745cba65a2b6205ec739051a1cd2007c865001e02f443485cb246251b421d45cb801e02f42e5861f918a3dea2e5c8690b96217c64d45cb90d210ec05e800f10da049435c86b50696500c9a9884928ce172c2e788550c3e47fc21f548595fe0dfc56453f9a7f22cf2416cb3d105a2cfaa41c9ef147629fc5e1548193ce28cc53b8bc2a89f011402085d8a86f04041a694371f4902f643680bd10d2513a80ecb8b203a2e0205ed481001e17b405e548190da4e1aa3fc83d10660abc164547d8f462b1aa3dc87910ee4dc43d192d889a71354269851d0ae951e61a98cdca8db17a4080834d19ba51b426085d4a8cf519c5fe546d817a04041a694032685519e04b8c669937326c5c3543b96262a646fd8b14a86f025c19754058082010c19753e38e0e4c129ccc8c528f54c764d387e8905b20b46a44a2186aa288293fc2dd11b50f761ee810318cd32de3e28cb68fab01ac03487d4a39f01a41018be2a26745448e78305040603840374e618ee23982007c84710da003a703c08719c2381c8985121890649fa84bc8e31a32012c0f68242a0831db47a3503388ee133a6efd09705e132162fd877110b11a9e09286a90d4a1b8c3538c85170d33b621082ad083532165a98ae505b22d049cc920a936703c4a1d46a7824a1aa435286e30d4e19fc4d98a75a85e2e324d9c1250d521a9437186a7190a29d2371c351118e44bc939832b0dc626cca024c85824a1a943538351118e1aa433f8ced16b2497c98482c50fe61ba42109239190a39aa676c12512b21a9c33f857919da3aa46bf8ad499db2e0c57587071d6529d61a888c728f20b1453a912f24e61b8c20f4a75968e19fc53a4c1b8bfe47aa53acea915ad03a609283b10d4a1aa40748ac887630ec457649598ee6230c2fd943687632c5c09286a70cfe230c9838ebb1639003e1d88b4316aa2e245b98865001e25643838b7f10be27f45ce4959876221945cf8b55160240cc565895925c22dcc42f8b430af22e74754863d15ce0d0c97249fd8c7a33b47f1495996320ec6819904113fa20fc420885f12b22db459e8b4f07622e2c8ba8fe31a6e2de422087a11bbe1cd24acc86512b240cc82089fd27c61c1c60d8a751b3a21a47084c1b9a722be253ad033208227f49f188650e0e34e45a68adf1706334c5b549fd824a19fc4fe8865171a50bc5c3885f17162cf44628d9d184e2de43b98b29089e29d44348b8493fb4f8c43289fd12b3049433f8959173527f643289fd18353536261873498372c1442b913293fb2314432885f024a19fc4fe8d4d1b3a309c3b9886918364c745984d4d824a219433f8d4d16b23aa456c4d4d9a7227f42bc8865182e1dcc8908eb31a9927f6432886913f94f8e9f18ab4a0832c4c8198b0920822c5a972d45f108941060929041156d42ee0ed822ca08319fc82083531cb31dcc72c5041a5ca2c2a819d0411a7e2d0c5c48b0120661aa435286a71992003c85d94670e0e1c3c5bf8b91172e4f5e46482c50f6a1fcc41a50bb9a7e2c62819d0bb1a7f4104a368d3f0d4a1aa481993d70e0e51fc4638ea503860d54a3e547f85ca03a45be87711ee951f62ff8f4923d540ce589870f206534fe820946d0d4a1aa469f8b1327af0b940748b869a7f4104a3686a50d5234fc57682e501d22bfa69fc85f1a7d4b966bf8b069a7f4104a3682e50d521a94353947d27ae34fc9cd92e49a7f0b94a3e80e9918e070c1aa85ff10ae3a948f58133026203e467080e9058a0f4c69f53d7a8f22d145a093d716761db47ba53d7858a231c38d93d703860d542ff841f1d4a0f4c8f553d7858a1dcc72387f327ad51f6584939b161551ce41d8e239c4620d2a36d04128e651f4a368afea8fb19fca36935f10af0d543008856a8f71dcc6135479802a0064a3c49a9802a006400b89a8a8f3005c50654778ee6180470250439ff6410aa39caed28db0b949f15041824a2e24820812516862c04a33c2d324162d52a31c5fd03721bfa820c70f208142ee5a190bb16015186066863f0b31516e0668598a1772dcc80d90ba8d1320fc34448eb8fc623aaa2cc88b25c5500e00d9402a47b1b2c11a50ef8742) (ReplayFast.packedGroup 6 0x262bd91ad10ea165c13e81650a1e346446f805b120e25944cd95590012033c1759557227e2112004c009015e3a12aacc57b0b2e143c22784430f62555c06780af015a21143c48c60aaaf165c2878ffb1ee22352aaac68b0d022bac4328adaaaa7384c2d7846b0cf155462fc84c31a424a848ec85230cf1553e2b8806d0591552e4358b14a1bb0d4c692d44b0ece305c13590dd161e349458e8685161934963b38c171a4a552c58d554d849a0daaaa5c8690ece305c633804327a155265d0868516cd55064358af0aa73550458250dd8ece305c86e95391615551e7a08206aa8b2c0c4368b66a1bb34943b38c1716361d9c60b804318ce47c49e8871908ee40c45844f41844e3b4e542832a98cf43741a391f118cd32ee7698ba098cf43741a38d2504d61d9ca258043182e32ec7a0811318cd3d06a4b8cbb0bda0d1c18395231461319e65d85ed255e547463383b910d24a9c7a08b7499fb33f45745533aa662c6aaa0c86d16d1437686e85f92a81550e00f843922c527e645b88890f9632243e480e70b6227e400f846eaa83512ca77886510b65472a77c76728f253baa9fc86928f554f64358b6ea9df512c3b38c17161e53bc02188610ece305c58d8b1116122c2ca4b8b072a77113c7f1550b969615e459c54efa8961d9c60b94ed963a2c2c58784c9193d512e3b3944aa95f1a54818500fa01e2194726540fa9de2c520a6c49d24a6024c0a64e4d9c9a542c59a44c989922bb29e1ced515d13ae675c8ba0a52f2d745b387a316c1479e8d5859b213b2cc42278b809cc72d7459b8b61164605c63848d08829b1fdc934404380861d9c1a9945c80871d9c021801d029a0d1c0b88f6b1f9a427424c8439092e08a4752873529da06cc3e941719cc6010c40891e6829b010c0b88499008605c421c814ca1bb0d4c86e41718ece05c20a6ce6311861d9c021801d182e1cd43e9881101c23f34115808f02160532726d50b1c9945862d8805d0609398e3b38c7e9c6f2c6c3198b089153132476f40438ece010c63f43dda91622a20b8d16129d105361a99497292a52ba021c8c3115654e43b38043182e05c4047814d2786040c11587590fb2503a0a6c171011e024445588b72a721d9c02191cf0fa601bc39a84670a2e127438c875d04560f740a6886e82e354e43b391cf182e398c0b887d300de1cd423393a11c6e454604982c89cc753a43fb94d882e31d9c021953906a6036c03588ab116e1d9c8e78c1718a60c148a88171226a398c24e92970126153431282c910de1ed471b53c382824f0aa9cc76728f1479e3b387350ff21fdc8e7843908ba118400c875d1d4a01bc1158347036703f40d980e102510536081814d18ce03148f380db0a4601baa9bc6ad0df554d643a88790a0a057490655338c5a21b458655319c7e2bb28c3c627230d23662ef88d917c954be04881a92a5b3304917549f8bf2527aa95d0d317e154a66d584031f49549e5758b8d042e354aa92c20300dd548e00f952183b63de2a8fc7c31bc12eae23d847f1755547666a8b6716ea18a45a2551989823a92a8bc2d117cd44fe8ad87150f613dc683c82d51bb61ec2718cf712a2e2e3c1a686cb2a32006c00f951d227e3d34072830724ea38c443188d0aa3b2e64316834d1682359406383052a370de48d655198e363dc45cc862d069a28c406380e51aca2d027b8cf712a2f16d4a888ce7069a47a45cc951591762c5aa89c86115fd544630286010bf22cb45a0844f0c524ab2a87c54d09ed54360d486c0991b2d145ab8b670c523232363caff19a62e6a360c6c110ca1b1aa83d50b2a0e1662a85c57b0af22d22a84cb6316e228645a9550799aa18a45b355059ad607ac40587091bce34c46c982e9070e211447688fb2101540e3b28734aa03151c2a98702977702bc0b28bbaa3f7522c41b44c381ce0d4c2fc91fb02650abea7f873501260abc2618832a9ff1cd4749883d0987130c7d854fd8af62da2a7dc5d301fe5022a7cc8c3173553de45e914a8e9f11dc106874ea9eb403c3468b58831306240c3831aa74b0f1c9d253ed968e4fb45c154dda9ba2d0aa79c2030e6d53c63d487ab11d926ae00c8015002e26aa675cceb063153be3848b10a9db0064a4e54eb8f8e20daa74c7610ead539e3bf8756a2fb03fc8be5409802a50226efcddf0b2d51564599454a9cb085c12054e3868626824ecc8ed1a32236c4ec80ef1df953861408264a9bf0b4490554b981fa52e24ecc8f511aa03bc4ec51c3807a00e48e18a26a9bb2cbc2278b7e975f2ce45d78b6aa9b7122c857519b962a3024569468d8d1a466aa6cc7631909535e01c8e0aa9ab18f42bc8dfd20623f6487f86cf0da214bca6a49b38af22114389903113663f62a6ac18714a1534e9d08fb8a9a32db459c8b251afe2d2aa67c2c71069047e20e811f083153361428836a997159441b54c98ed24e2aa63ca53220e293aa62cc2d170147ce02e91f2a987080439d5485a90a2e62283c50d0a0e1b3aa60cb930e122e02a5fc48d087d52f65988b57194e2e02a5dcb4b1aa22daaa5cc3450659448e2f99122a96f2de4a5acb272967335c5a654b1934e1faaa57cea5025152b60ff8736a95703941855451970a2d4459594511551519620d9465083d1f565c08acd22da2aba05ec54d1c1e1cd43ea80bca9533bb417954a78e5a048a9efd3df15ed)) (q (ReplayFast.packedGroup 6 0x4d4410f80a9002e006400a804525121d849ed48fd8f560e1443b480d8c8a1b0e3d488748d43087c0548019002e005435080a2807f23f40338a8d0d86005400b8019077200fc445821f01521a8400a90a9002e00649258359043e02a4843804512fe25744d5880d22c61d843b48993135234c46f38d6b0e1235140b481ef232900fe01f90870032005c00a898511fa0ee402683bf2152492c50348fd8032005400b821f015201144c88890814f0bd4178816504fa23f2033c983210e00fc00a8019002e029c5dc90a91122013403349918fb229124c1c7d90d87005400c8017043e02a40228a448d431fb401045b78a0e165a10fc033014d00d610b92d48067005c00c8015006626f4033803f1992421c00a8019002e00cc4de8bb9215226d44d68ce1010e5054503885d13561c3c4698f21185626d44d687db112e16dcab84033936a26b4843803f1992006400b80150066283401a8985043e5054ab54035936a26b436189b5135a00d47299576806b293400b8019002a00cc506803f1992421c4da89ad12fe257401a888d032e43045328c050676085c4c18d891b7214ec420871111c20c7446d8991015646ac2cc863d0d41301600c8017002a33840438c0494cb26d44d680170032005467080871d89293600b8019002a00cc5069087136a26b44bf803519c2021c532821f06b22934703888f032e3b0c762c3c518093b0e4ab88f90792085c29d4e07936a26b400b8019002a00cc5068a65043e29344bf803519c2021c3f287e711f20f1c602c995140d087e01f8cc9215202fc843833d0032005c00a897f006a2614839804d214a224410f889294cb26d44d68017003200544bf803514ca22444498c7d0fce19fc47c869f281129964da89ad210e006400b801512fe00d41dc924b2262085c1e283c70a7623e2526c9b5135a1b0e8ed95768067006400b801500661b0c16882d921524dcc4c246c38d8600ca29dccbf0fca14ec3a646c3a10e00fc66489b5135a37ec4d58019002a005c1fa83bf0d85212642082d505ae236c52a88f90fce1d22019c019002a005c50380330b1a00fc6649087136a26b44bf895d19c2021c42490a9067a29344208995130a41cc91e804d214a4232526cf21132a26124c1c843107e362444683f48067005400b8019149a497c2c08983006621a44d54a4d936a00cc4d5801700320054761944f0bb647d2019c9b5135a1cfc00b8019002a01146708e5311a619fc2db925f180a00ca4dacce10032005c00a88651e4629944c98a4d0b0215ec92f8a0d188e26d442d8a8d23c248125ddd087007e33246708019002e021c00a957b014d293600c8017002a29944c9885b151a29346b59204949b006400b801514ca264c38388651e46216c5468845210e42d44bf895d006a07a45dd8a0d234a381c5264bbb8c6646ac228859708921c8c5dd887c94cb005c00c80151d8a00fc6649087002e006400a9221141a2194791857b12fe257401a8ce1010e18cc8d591ad10ea165c0b2827d0a1e2f0453289851412439cabd9131042e3b7c1af92bb18c214dc3084a65802e006400a9221141a219479191ad23560594319887504fa25744bf857b0b2e143c47889991a322444476871b006a0d647038f0b084e299460787b0a443216c5468867149b006400b8015149a281c0538ce1010e0d24a0250e78032005400b898519c221ec5048ca92151293600c8015002e261401f8cc910ca3c8c39f9087008a25fc4ae803519c20cec10b8edf077a0eec84a925f188e301401989b5149a26a433f8c310702156284ac33b042e3b7c1dd83bd05b2302c9108a409b73085c19d874910820c7418c81930e221d348608db901de298446a90e7212955ee19a833b280a281aabcc6150a0a21d2abbc86b135555c633f9409a812497aab7cff314a21b4201fc017002a006401f8020a80b0f5c198520590c626aa01fc03f014d373e6e78596807f00fc653c8c5222500fe00c8017002a421ca029131007e481405482170ee61db44d489932ade329c92f556f807e006400b80150eda264c3b989a910ca3c8c42d9571151a2834a4dc57b183718cc5e6403f8032005c00a9087118a5014898803f21520d446928c1b0ee61db44d489932936366c92f549b81524d0e10b8ca6983700fc60b90a8807f0b9400b80192ade44644368f2310ae4d0ca4d89a9002e006400a8a0d0af6501401f844f183626d4abac6290b2d4d0e00b8019002a4464172803f19c20d542f69342aae717d46ab556f802e006400a89852ade501489889ad077e421c19b82d1179602a2a02c019002e0054053834b280955c62ef8ec2a9374d443b6949aaadf005c00c8015008a021c3b3875caadb038c0df812aaad7212450350e58bde43922c1c5830e2a2112ab4cfbb1bfa418aab3c86b172555964338b02aac7178c24985d6aac305fc33d555f8a3a148c380555d8be64112aa7cb470c7a2e82a39d4732a9e49a2aa8c4990ba603ee07f80fb29220102711c3dd29161fe471154ef8b9e06a464243479a4a0d1ca775495a4aa105a8aec5df06a6130c0729551025e04cc45d915c833b0d4c6d58fa5033a5252aadcf6b213342643ae4d59911e19fc6ac555999f2407c07f926aaaaf031c0728599168d44fe46285f906aa3dec42b91f110b22d645998b8d0eda2ac42408db717053a165378865151d) (ReplayFast.packedGroup 6 0x2d726e5d0d113cd02361e78014811748745cd40898112023404580149b1f4fb49754d5990d62c12675c7b90ada20ca670d217079e1072625c3550bda21625dcc5ff17f528265a3863316d126d65a1863316c926b63fc87f7002926a67f585d8930b23041d3841a91331244764469384fe0b2a2e3c83f007a00e42e3468395e60b6456c44578b5216b423280e700dd041658b8ba315a6041422b8b0d10ca21a44368b1d162a2bb426482d923b62c4c454820d2a621f647e68e1b1621115e569845716362184576885b163a13243498b0b17463afc6268f770cfe2c3c075929288af2e8c5698a5f1436115c58a886310d62c7457684c905b21a0c58389a90e7e22a454c82132302340a341c457162a1a4c585868322e62c4a341cad308ae2c544358aed05b2218c26489ac88af115c3c088710c0a1a4c58586271c6e18b458785db0b5211043418b07209e119422d8b1109f61e8c44c92011625226660f8d070ed240fca7746838f0221c430286931616189c71b862d161e4524341886f0bb616a42208ba3135222646c78b1091331a4c5859149018e176c569876119962264a7786af0baa00545ed949129124a2c06f80c1156e0ddc1688379295122663b086931616176c2ac46838bb622c462386ad021a1bfa22bc10515a6297c50d89cf1bce21e443a8b110f561ea422b8b1d10ce2bb416c88451f361c5c3c48f430c29115e3d487a10f0221c430281050d262c2c5698a5f139e222c437835908ae2c1c6f0876f16121cd42208d8b0cfe1a142ce8b0f02ca2ec490692151625156666595510ba1115e3d08ba3111626a43b0873508821ea43d581050d262c2c5698a5f1436273c2cb8b09127a115c58785db1b1619fc34c869b0ba603ac2ac8891078a2ea45e08157070e01bc8e78ab68ab31f6444691b10eb1115e3428e7912ba1562082c69316162b4c50d89cf0d062bb4433886b10c221b458e8b1516362c342bd8b0911322c1c08285db161e1a143168e5b10f2257473c87ab0ab104163498b0b174620fc3418aed10ce2c744358b1510c22c6c4368b0d0b0e162444c8b071352261408285d30cfe175423b857b10862b4c52f8a1b139e223c3ec87e10fc61d648c0820d232e23e44a6895f12f223ec4da8b1108ae21d43d087871fa6078c0ec44578c5a18dc2af8456936b35ac6988de703d609e40b48388930b297c50d876115322c443d188750e4e351431c89d0820b2e8c3418aed10da2c344338693163a21ac58a8899160e26a45858ad314be286c4e78ccb29de1744075884323023bf418e820d0eb21f64935888f020a1a6494588f9038e23ea44cc57b16122c2c4c28899162643a460f8769291a53ba44cc7db1ab11a0e421869316162e8c5698c4b163a219442d8863161a2c6c2bd8b090d062c1c44c89b5161e311c6e58e06936b18b472d93d10f42378244cc6931616312c58e8683160e33245898865161a26144318b1510b62c6c52f8a1b139e227c3fd87fd113217442e989b51772122c0828b0f1412071c6704cc98fea407a341cc4b163a218c58a885b16362194586869316162b4c52f8a1b139e33241dc83bd077633ac58987f51c0e2c3c3168e5b216630c43d587a90ab22f0434192ba9c0f22c435688a699d733241dc8c4b163a2194586857b161220fc3498b0b19d635b645885db0d5a17446b688a699d72b4c66483bb077a312c58e8863162a216c58d8865161a20fc52f8a1b139e2c3c3168e5b216630c43d587a90ab241746978a989993312c58e885b16362194586857b1612218c58a88430d262c2c5d18ad314be286c4e78edf063633240758b13188e08645878ce191f618b443c838329e2396a664cc4b163a1fd44328b0d0af62c244318b1510b62c6c421869316162e8c5698edf063608340758fcd188e2c448f08b0e9897210c3498ba315a6297c50d8ebd1c7e31f47bb9181016e3fe2349cba315a61a4c586886510da2c745768c4b0b733aa42dc8f7698972b4c3498b0d10da2bb416c8865099221a458a8b1d1746476c4228b130e122c443b08e3f0fb233aa349cba315a6297c50d89cf0b02312c58e886710c62bb458a82d9108a3e6c60787090e2e2c4c58887f50ec253a423b85c301de235c67585bf0d264aea625c58115a6297c50d89cf0d2a312c1ac886b162a46f471c8f27269a25743ec87e111f233244228f9b281e1c5ca7488db08ee03bc2e14cc985b60b7446d84df1de5312e34a8ebe980b312c7bb4bb98ade219c2f186ad07ca174c381819b002929960ed822a949b1da43fa83dd24d129160728a0d8be64402503d1fd260127168ec92a10a46451a4d4cb1d15a626a49868c4d112646f44358b0f0cfe2c2c57685e7216126a65898b1d15a613244358b15269a3524342831113522c3a4dec2d9135b0fd454c49a98fb61c3c66b8b0b181e35642bd85db1611264e0f58007138a0bc40b28a7093232c744328b0c884b235c80a84250b3526162c0857b1616177458449838f12183a4bfc0390076354c509495d911e0a9444946a1869e0e8c20d44d38af62ef21f6c6950b7d087e5758f2715b102a64638858814722b4427406787c60052022c5250b5100fe04983ec80433b6426940198b760c0a00bd4790bda067408095190bad005600b80150032008401f89ad043e02a43fa80a2807f019c546888b210e00fc35089ab1aba))) (q (q (ReplayFast.packedGroup 6 0x56243b990030b450b3e5e68ab8802f5624167886110ba1d9c8018e112b2e44ecac480172b2e22dc1a883a30a362224182862717a50b3e00b88b718420b3c441812125fd220e45c885d10c21634acb95890ee61d9c80195a3204a56b416788b92b12400c00b88b718420d2c42d858d10be1dcc770902502323d1419642cf917256243b3900310ba38444308017116e30841a5885b0b1a565c42f87732566220c93483a707464c847158ee1204a1584ac5820d2b5a56bcad895a915862be416982ceab631d2459455a99eb656a2ad7cb2516da335c5a555ad9c223d9c79092dcab170cac19783f31ba6562a934c017069622dc20d83b92b12220c44486271172217442d858d2b2e217c3b9876720064c847709025112e1a9c5e694069107220c93446ef8dde3b9aad3c66b074d562e08c841f1e8b0ee444b4e2b9c56005200bc85b2b121dcc583885f161a562cad388612b121d9c45b8d9b002e3d12ad5c5ff19cd3d165698b1316162bb416c87072415005eac48767116e562c6cd95a710c2565c98380171e8a2db45de8b4aab4f400c588558b916e562c7ef885f2b121d9c80195a92b4e2c72ad4cb5d15422d7c55f844f1af5569eac487672b2e2c2c34a8d0d1625569634a8b0aab2f217cacb8e4d2b4a15ec9908b0cab4b565c584959710be393445b8f7aab4722dc7ef55a196be15ec59e559f96ba15ec59d559d954215ec54e559b80da01a433a83a4ab2f22dc7a69596ab332d3c6a48b50ab2f56243b98ea5200627e4acacc8f2b27367cac54c8f916e366cac549f9916e3cea2d1c351191e0e8c18285a313f1564656c858115b53f467e88b46ab1f216c5c1558d90c22be2ac5d5890ece2c4c42d8ab715322b4c10b8337115221845765589916e213c428886110b617fc1a98355270d409642d908b16ee18a4812558591f623b2a7fc091011e203aa7eca9705a62a4a54dcaa915364c6454f40c5818a0222810d0211585503e1ed841c82072c141698ace8083040c0205025970640945a35405a9fa2d1a967d40f16bd192e3258b5ca0071db445b884f20061db43e188b710a20d541575003a0061db43e18737050a1cd445b85f11c662224a028851080a0814a3f801f259d400e3e1876d116e213c2ff94fe92eb0ae41558834855f53fc157873684a317a43b584932006154c843411b8a6e094449d897501021a6c08d5249838623242104f2b979e040474c8f2a996f1dbc65b5243858a0f6420f4effa4922a4cac28aa124862a5c0028aa318b23bfa09ac8790c220de409a8376a48749245518eeb1dda0f2c19a8fa5153e561455092432b0f03ac50c5585a4922194002886d152d560e41b840d1065560655487a3154955fe231873aa4932a4c19c8eed1dd60cd492488c9155555f620b957b00d209fc1bb886d1d32490c07c8150aaf7491419552499556070c95992492af617cc83b82c70842107c02e83d5002a159c9f58702aaf7070c9248ee725662a7474c80150ace55ec0808a9f2afa01b403482c70cf6108420f886500ba0ee45588deb12e155f67738aaf14ba2a84abe951b083555f61dc83d7237a2ac2abdc1c32492189c5498aaf2af6106c1e5887b152d55ee0e192b31d3200542b3924900ba55ec1dc83d707e62ac46f59360aaf705fc0e1841f050e55fa924c1c325662a4cabd957d002a0f5407e841b083e0a1c92485fd1d4a04a40bd957fa4860ed2924c1c3220a4922abecaaf038626fc52785670e0a1c042f385f30cfe1a943588a9f204e2a745508ab10c661844307887910ea46f44ae8505031e250aabdc1c325663a6400a85670e0a1c042f385f30d62154c8138ab126aa106c4c283930f922a5c758885d05a62aa46078845154e1c243b08aa4aaef22241f993eaa5670b149594ee7910a3b9c719557190b62ac2ab5c1c3117e0d3c1d1842121de0b1c6448e3329e555460e185fd0e09074e389884503a61d2a69ac6671a69426684c8756a9e70e8ca54c8c11111513e09b836c9e032af4780868b10ca2b3aa07cbcb1541435e00f90d68a370e8c64488250a360c12157c2af28130a1416454058f8634e445b876d109e473c9a894ff055e0b229edc2c9106d4b5607092d4a6a322f4719947f111215b47fa52d5868a0c1206dc0db01114b363e794f2a51333c4a3f527589764b32935ca6517d948be358922ea4d32094210525faa4a0c0a92bc68b1b8d492e20d8421055a0b2a917c6b300293f062a781a90029326e2fa906697db2fb43ae8f792742326a659c01f003649d43a887368fe71fc43f98014802f1634092834d171a2d647708d7f1666180442a9379168e04945c6801716b23b846bf8fc0802f0d347d28bcf1966005a45cc8b9260d00fe048803ea443038c0bf85aca43b17e41a980e5025d485624d948d245d48160b18a50a3fb0d5461b43eb8122024c1f551f58c522da28dcc69516c546c64318b8ea34b38645be51638d7a00528aacab91afe2af28a3c17300dd037606e8088a26321ac20450e98fce0f0444850e795ba3aa457b50b1919245527cbc869087a1e7a388c7111f2d00ce1ed83d90065200e00a822504be200c15e50a98d5e46e2767c2251d9e1d62852c499211b174435590878baa53bc2e85073a0ee495a827c7370e6a080c235806e9fd7039c33485ac9d8b0a341034ec3a91a321275ec875174138fe5c18b6b0d0a) (ReplayFast.packedGroup 6 0x1b2c2da888f0b8a54243ec84770eae3ce44498d61294e0ee407c8ca118924e5a07cc0fd01f22eb2490d3a500be2e5c5648a83147e257448e942d05ea09e46c1838b129a254c47a89212071360e0b181690da124764ae9071123a059c6c1491d81a2240448288f5123a40e25ebc62d0d0216046fe88790d1a3cd436883811e210eae14c8b6310ca2e6c97a86cb0b6a343483d85c5107e161465f874b28b225745eb81931c15017e6cf94851172017c5968e0316a60eac5c3812516c60a645b84e039b3e413458b4d9f875622e40928b631682017c5968b87162e0d546cf8e0316a63dec75295289e133a9414d4d9f95ca2c5c5cd83ab117204945b18b4100be2cb45c38e0316a6367c57f83bf26f6459c730cc4d16e1380e2698b9a9b3f0eac7014ba58d5a174245ccba5075622e46cf8b9b272e380e435843a9b3f23a458b4cff85322d4a66ec86516c52e9602f88b9021703941a98ea50986042c5d28d9f08d637d4a1c8306974b45746cd410ba43a0d4c2fc8db10336527c950810a917317e466e88b9174a2b2245cc2e5069a0eac67f8b9b162e22e49cb4cff869a17e467f4cdd8bf20d3466e8cff9c062c5a66ec5f9069a215467f83ab00be33745a991ff16c616045cd869525e538c6072935a99ff017c1d585f9069a1de442a4cdd8202236261bc355144b17e442a405f87562c5c02f8b6310ca04946908a2515ca423c4369352944b2c5c02f8b63075604941aa8a2516fa34845648b870c0222ec5554a2d8c8221d245dc2d10e0e0cdc7e3405f962e0d541d58b8700be2b9451682d1117639847bd8b7d16a628863838f5891772c5c45d8a2116f922ee58b88bb173228b41d58b8700be2b941688a83147e27cc3838aab066e07c41788385070e21144b9917713265612516cb1706aa18047018b9b1592017c57283ab22ca2dc4342843b1d521bd64358afe80bf2c5c1aa86010756017c5be88d10dea2b247a4912f16e238c45a98101179e3e948e883f719fd23461aa8e028deb0eac1728b1706aa1bd49a988b987960cac106886b25dd1bd61d58601162e017c17286f516a60d545be8b87118e070c45c8aff079655f4195841f071e491245cc5810e0e3c8237ac35502023284897935286eb0dd418141c582020d345d381c52a3233721d5c8b9145a2b24a4b8353075617fc7528f091b621bd48ec43ab945a22e49458b7127e60eac5be9153186e23428a9d5151171186e07589ec87570eac30d8a2d16e24fcc5a08ac9292e2cb45a9844f2a2235bc5b1885f14910eae30d8a2d16e24fcc99f8b411592525c596835311722d4c6298b7d1d4a113c6b7859b1492031c45d915307560c129f9cac906a6525c30d8b530bf234846298ea516c62df47188d9e945b22e458b83551176231c78485f918a628b4752928b17360b949cb885527e6186c94592f516e21b440d7946ca7e72dc45cc86270c5a2d8c9f985a8a8db186c09880eb10da54229d8c07b00fa1fa2784c8b9162e22ec5cc861b118e2dc45a98b411fc630dc5be844f28da2cb261bc8b91176231c5a0861b16e22e645a9876313f907161968131025e4ec407181c49173186c5a98c37069a3d3478d8f0916822df4596844f11722e647f1930716e122e661b834d1e123c6c30d830d11722df45968f4d1682113c99f9554986f2b9461b8b16a88f2e3c2c091c78e12361261bc61b16a60d5479d8f1b16822df461b8f09165a113c8e385ff22ca2b245558ea5066e0a6c06389c0a38f511c5cc4c3786aa3c6c5be861b1e764cfc5a091c7186e2cb42ff844f16e2555642f957516c54a2e945885b17314a2e9459485a33a2c5a945d28b10ca2d8c5b8862d162e0d5478d8b7d10c6379c5c7547987a2106aa1bcb4116c62e645b8862d150628fc4f980092a0d186e750861aa51722bc58b4ea18ed6094230dc5ed1d42339c752915d2a2a186a8aec3530bda47648ae86f51b61186e30d8b1699df21b457f461b965a2d0475091670c3617b4a3c876316fa113c7528ce706a6167c0638cef02653a867508ae515922aac19b928aa68736ec20d528b8bda2c5c1aa8c5316fa30dc5cc8ea115ca2b24168928b290a2aac6ae932190d62e3a945d0c3150628fc4f982f110ee21e417981eb0a22411c3138167018e34644228e131f8a2d02909c861272d3a861a685ed1e5e2e9c9458ea124254a2e2f68ba709363cbc0d59436a50349c41ea875d1d860ca492d52698742105a909d28b0b9e38f28fac1ab17b54566072915298f32db463c8b76a27726b43ad502595ba555456c425184a232722fdc5fb17f52eb65d68088a00712643ab4e2b82f60a2c17f83ac84630adc1184c8f918a2dc2628c76d1c0922e600b8b7111722b9208bc11722b12ff68fa8b4697a74a0437f49f9802e2c5a45bcb1b18a22c222d1c4dd2425005e45b89f91e7621842d180172b2e56243b3900316762cf455d87071e422bc2441c85b168d168e44189f9069622dc610885f2b12400c97f85a30746146c4448d4f0dde566c879811317f927e645b88831fbe217c58695890ece2c4c42d959713f22c2c24083ed163927e6ac48773160d220e44189f92b12400c3b98ea52b2927e644180171611220e44180172b121dcc801932113f22cec58f8a9d15ae4d0c59a4883802e56243b388b7167a3cec64780172b121d9c59e87731d4a400cac945a3916e)) (q (ReplayFast.packedGroup 6 0x5407582272822125c30c8b4501ca28c230cc61920262dd230cd5b5066a4da4ad884e70c3255264f69296a9672cc45ab8e99135a0cd45c083b924e652cc2b3936107e637d49828b44a97b43cc18554b3993e2dd280ecb931a1e43d49388f2b07ae2dd46d092972a3a552475c8b450af6362a43fd5b517262e2c43f8d0f07720f5c8ed8eb890ff2e2c19a95b517022cc45578b57090208cc5a28e311bea03940f1839f21e630b4220937d252e16041f6887f174108ce5c58b31297a08cc80e40e990ae23146928b311b363d345c580e9296556d69b78b1aa9672d146cd95ab16ae4a2c6bf419d96f238449b488ab1186501c0ce94b2aa2b366cad58b512a2a2dbaad9c5810b8551f6a3e8ac2ab63232491c841b08320704ad7c2c700dd561e91788a6a4bb4da492e926317022e4c4338b0310ca4a5c35886bb16ea2d5c2c095a9278656b41698acd2b0e32a2ad6c5811c3556a616c8e1aa4bb4da44338b0317022e4c3fa8865252e1e841dc83d707b60f649ca93c305b2497447bc8b30fea23dc419525d8ece2abca52833b1c3616045ab86bb063603ac92e55a38ed2159441955978fea1d847e988b32b2b3f344ba8a64ab270efc5094397871a0e5c1a183cb19420cac0d083770562077ca708cce8343564c0d0801aab27030c0d0801cab171b6c2d484bb274156262ed849b0ba1503e0dd940eab0b4af49e9922eaaeb148c23751a7997e1f948d34049889e20fc3948d0903e207cc0f58fc511c634642858049097150ae55a951916022b44699942aaac7179c5d3555586720b448c0554d8fca30baa9dc2d1067239d61c38e7510f102a61a580a8aa332bfca53caed2a3237fca5355198c02529c57785ff0bda2bcca8c8af915da231488a551995ee005c58195192a762bc2a94c5f117f554662fc8aff294e1d9ca8c884eaa23076c10253ff89264ffa4ddc8c31375529e5769511294d2fe63b68bf8aa332314576551391b216baa53caff294e446457654a7824a529c5788afb2a262bb2a53d519294e2bb28fec60123f9546657f8af915e2005c5818aef15f638843d1886315f954563408d7eaa272bd41aa8b05294e2bbc2698af30bda2bfc4628852aa230d5457f8c158eda30520c2c185160554260f5949720f1541e0e18349083d53de6c98ee8830b272c2bd86290b3221e40b2859710ea143c52d827d1a32244430880ad027a061436854e78d5e03fcab154d58c8a35bc2878874a97f0c7c2998bc2a94f215c57f41b1831606c2a51c69103161b42737c44f1cdd002600491aaa93f0b5c06582f4a92f20fc4218972a90b1774833546d88ba52faa2cc8b52aa150e616c88db11ae23e495d954ca7e7124c2f1908ca74b080c2338d90a203440433380e3208a319483994ad01b14dfe02093538282031294ec5f30b5a411406c45738ae6150c35585d0a28b1634a83501190824512454c8470099054618688a881bf199ca7b408981be02220a3c147011105060a080888297052c0444107820e022206ac0d50111036606c808881af035c04440c18182022200ec01d02a1006e00d81509db738dc58643df9a1e04045e783d707c60f841ef8edb012e4a742e992f524b617b41168201249e517490d885b060603843e983b320214bd624785eb0bad4bce6078b8ea1db15ec8764bd38cd245240ba8bd298e7038c3348c72a5df1a5c962c0f11fb14a2e5b38b750d022d5a90ec0c723551f0643187c10f6a21ac9bd51ff961a15ec584515d907e36228a9c8af1841326e3b88c9aa25f08040f050f18c662d023e0c7c10f7e1ed46c88b16a0734b1459e491d923a10827e3d54f16ed05260a480889c17517406d83049c0715e46384d2d88ba528a4dcc1c30bfa1bf24c2c8411c062b241d1830303c634b470588c129e626e43d08ae5130a1c9c5be4e0b9c062b244db80c716e23f1c5a08e0b1fd13f1e7018ac91eaf0e8c9894d2d9c062b241d193131682380c56489b70c4e031c7f44cdd8c2e10c4271498587461f3463281c1130a10841e9925493730b64a894923907e21d42c787249243149c20d841902f20a24037452f8b6a1b2c3408cdd25e90eae2da83ab0bee4cfc5a084a713722b94346892110ca2d8c34086291a5a02546b286d10a1214bc2ae81610362248c4be492193722b942da89210d962e6c97a8ea92a253d2e17a859b17d2412a48cd0311ade1b443678be9036214bc48c8967091126e61a483ab0bee2d047a580eb13713d2e36585b520264dfca8449b98d9616d419683d717364bd44dc4e0b8c5243c2701c2d32a2524861d585f70d9616d44908de990ca50da490c6cb075617dc5cc85b516822e6c97a86c6923b106c15692548d8f2574a6a43ab80be2e5c36585b5150628fc4f98b2d0c06163455583ab06761b1c5cc892110ca2e6c97a8ea91c72257457f9569123a4dcc56482d103da0bd2490c6cb0b6a2a0c4f98b632a121a0479a862d1cb603c46fe88790da209f478846c792424dcc42d86c6924321c4555805f172e0cec186858d0d9616d456482d110b62e6c97a800512412eb619d8db91bd234bc078883f108245146bb8e7b11f10eae59686cb0b6a2a0c51f89f3175a2e1c7ab83aa975b2b941a486cb0b6a2eb45cd886507ae3d2ca844d9f81ca4bfa5d6c68b0692017c4dc80eb111e17145d687d908ee539a4dccca113724e5a5d6c68b0692) (q (ReplayFast.packedGroup 6 0x2243fc5ff0bda17e4300812510fd4ca68418125265217fc2f6860110fd4ca64688b109e4b21c4a529083024a567c5bc8eab26523ae445588530bfe17b43008f25029e3434546532996f221c49e18e112b024c0c6c450839d56420c4628b10a64f21946a3c125068e33364368909800a54620accb7b0f5629dc4f3862d143216043688187213618444888909209205645eb80f2977f0b1c83b49999a8e1e8475591c90ade15b446488351d4a0b1c037899924ba19a42f9956d0352448a4cccb7b0f561ea453b89e702ae23c44cc814f1d5615bc546887101063464752856d0376060c4648a330af245aca3e8f71177e2be443383cf242e3ae466691a305a245e44ad4bbf86fe0b4c2c18bbf05e545ae1a7923901c245ac20d51c9919226b48e48c929a8f3aac3d088c91a8e126c6498cf924e703fc9494f5d8296509c4374e2587b6498a6a3c7a11d564d7467cc8c90d561abc649c9ad002a0b1441a4bbb85b6376a5d7c5d50ba203fc76140fb8932126c07d49e190e2020c0d8c233123e510c6fe8fbb03623fcc4f0491fa6b62daa0d8c2330a22510c447864313c21f8464989ef16f61ebc46f891f03612786447895d1126256c0c583c703261b542e28e3b095a2ebc5bd89e70f5653c45e08931127e2784ac04baf8f461ebc4f7942092b715845bd87af290515863d587a3290103e64648567275a1a944b884e901f108ce2da868b1c49044e464895b12e203e60378a5d2161020e9b487a1066a56d404195810466044ca52833b27862eec74c89ad175e343c62492270656053c0758015044e504424b87570ac222cc75c89ed252e048c07c45618106560408994a506764f0c1198baf1a1e053c9b495b517763a6419a9227002a26b4624832b044e504424b875701d64c9c1bc839f247243cc2b084e719f23ae44329587252e38c4a8e858124ba2ffc21f4cf98f4221e44f6862726ae4a5a5d7d3691776020cac08113294a0cec9e195b504663a644d683350f420ee41eb92731d7233e4ad18ea51bda37d492e8d471e5643d494b8cd50af6165c6268bae9a8f1e849b495b504662eec04195810226529419d93c31d3226b49398cf91bda568c1eb8eb907720cd40a791bd1126327c94b867f1a8e070c712d35b25b537b691c83f31c49351e6fa8d471bda0b1c2b38a5d1d2933e6ada80832b02044ca52833b27860f5c75c8233177649cc1dc93691d3226b419a87a111920fdc20184011bea33e46f68769299537b692e814f0af23a943018133018e327c5d7859a99f3020c11983352b02044ca52833b278656d41fb8df524ba100c5dd92731d322f3c0808f2b044e4a5c2bd8cf924b63a9409480c701ae166c2208ec6977708cc04195810226529419d93c32b6a0cd49b487a11776343c5e7916903b637b45e78d0f22d2076c30c81011eba0fcc1814f5d9d264fac97a877a9777020cac08113294a0cec9e195b504660cd474c8e1126d2053c7ae886511660f5c654929706561604993839f21e64ca49598bbb0ff6561c7188cd525ca49729adc7a316dd4ca6654810d26b54c9e20d8419021a0b1ca5e4f5d8106053c708823305ca56d475c932924ba328c8e185791c060fb4993887322fe35bc62d850f16f629dc5bc9407241a3d748ed5327a4ba470c0a78ca326d221e4a3d86270c8e070c99353298106044ca528eb9066a08ccac0833b278638c46fa81e306f2039470888790c4e4c042d8931b08821ca2993cc5b263637e62fe910498b71e8c3d78a7f297e2e121f6c69f1bf1053e5a887a31699044e11980832b6a0cd49b48857118a34947bd8a8d0226042c92e8125252e18ccad58d25024a39342cb844f10fd044e4628d2527764c1c7a6800f072e053c1f68113195621bc1eb906e87db0e5c654886e829f316c0a7423381065604ada833526d251f419e94a5118a3d4c04195b526d25604a3e833d294a231419a908324ba215c5468f7b024a4a5c7268633179a2d345bc848104660fb42ff88d11d71497659f87a316752a3659587a3164d21fe79293668467165c2278b4d1e4a34345bc40e9918a3d4a041d5b5066a4da4a608b81155e020c566939f067a529442b88c51662420c5f88b4481072abcada833526d2020c9e1833b294a215c08588c51a4a2d146cd823281072e4cada833526d21e8407488b311923ae45ba80830772327c626889116ae2d9c79593a281072dd46878b5725f238044478b8b0fb20cb407589ed010617145b380e508ee1d5c091937c81d34da419a95b510fe3ae40748619203a36f407e8a8d244e4acc9d181c324b940761e983d5002918669398d0e81d321fc30c93692b6a1e8480e80e9179e4bd410685532b464ca2074ceb926d22e4c99380e8a03b186443f95b502024072993cb57012226b42a98b8b183a38045ba40e996ae4da42b28eb9066a03a45c987a12b4620cc5c593a327164a5c34a8d49041a3d14198501d96ae4da42b28eb9066a03a43d093272b4620cc80e93a32716083494b832b0d2a3d12993c7d90aa6307492ed2f9111d40769b48b930f42568c993487fa6d20cd4ada87a110ca0f5c65492971d320cac68780eb16ae21fc04987fb2b0e28645ba487f95022a34453924327a61b9ca864619ab6a0cd443f8e990c322e84914925d00291866ada9369066a3a9443f901d16ae3a644d694c10f4252cc9138c490656) (ReplayFast.packedGroup 6 0x1aec4a8814f02b305645eb87a313dd104e9e88e791881074675587f70a5621c494b8113036201549e193d11192561c75c81d112ba224c1e3895b0c7221e40ae86130c2213642c0903f029d0746755856710e24a5c33f8695029e477c81f84fb0a32104a089ceab10e206c43d083b903a2219c1e78eb9135a0054449867f08fa1e8c0898e3f0c9623242b391df207e20e427d83ff0a321c02089ceab10e2020c0d881d110ce01549e18eb9079e0054295847d135a0ee444983ef27a222443f185612a7651f43d1867f0f42048c07c891f25b6190c24d88790bb20594075831b1fd24dcc92e40f98ace03e42a4811288fb3aacac08871010606c40e888671d720f3c4d680150772224c1f7805527861cfc53f83c90c450fbe438805527863aac3d08e390d3639e40a79297123e126c07c43c996f645e414b884305a2078c391947d071a0d3c9b9830b20c249720e8c3b92b0221c404181b100aa4f0c39f895105b20f2451d8a7f03a23b7c10983ef1a063ae21f7cb7b0f5e0ee49e8887110ca0f6c94b80150a56520c1c1944e83a32dec3d789ef12a20ee443893c327a2060c1f78865252e04e403e82d906da0dcc76f831b10e60e0c0e880ed032a184c308843314050f2643893c312a20b641dc93d107923ae443283db252e0054295847d02720c6c1b68373032a21cc3c6861288fb1e8c53b89e714661eac16c8f9b1dbe084c10785611e860e0c1b643c985b20ee444583ef030644b463e9179070615820d8c871010601549e1873f27a20a4c0d883b9079a0f6475c8c7d12a20b648c0895b009e0e0c8968622864f31f444993d10d22256c02790b310fe188a0d8c871064e06c475c43279d560b143fc8769151a21c4041805527861e8443288b324c6219c9e992970cfe155c1938e070dce15b40a7841d0b020de491c947d1a6621142e3904721a6073ca2982f3298e41ec2df85c116f62be4055847d01e250e2193cd4b123d06c675582c5012621c402a93c30f4206c40a783271cf20f1caaa891f112651f446493fb0cfe1a6c2b691df252e48e427b841d10da1bdc37981c126790c9e4388eab05261da454693d1064e247c1e4895b1bfa42cc342929712af21b44a8cafd10ff1e8c57c46239476340a1e4c07500f21a3c5fb888f2ad21f843d78b7a864f21c4755829300aa4f0c9e887a127f615b41e4832712b50f2675587a127f615b4438888b00aa4f0c63e887f077e223434c929710da188c98841b190e23aac04182930ed22a3402a93c327a21e840d88e3927f615b41e4895b0d3a21fe75588c9058a3aa444787e115fa070c98f43c99d5606c4193d53b28fa0d3cad840559d561e8443893ad10fe30ac0a780551d724dbc0419421294a06c419381830d3e224c1f681930b02171494b847701f23ce400a4327a99621c49d68c2b26de020cac0814f00aa3ae418693d103620c9ca3e94c7221e0f244ad8387297a21e433f8ee519b2224a1e4c84708fa1a7463e9075009a0f244868956864f4eb4615887100aa3ae4041814f0362532c9e891e512b64dbc1a187a11d564eb4615887100aa3ae4041814f0362232474c81c323924acc8c8801512a219fc3528893252e0ee419389ec92a3070c75588c9257a1c042f9862712a24972a65c8710f423aac9d6887f18564dbc041814f00aa3ae414981b112ba19fc34a92971d3200548e480f90ace15240918112a97b3aac4648387017e21e492e8627224550869b78eab0ece309a8f2c87108fa4794a1053d18f5a1ea45bd51e59c06479492e405580aa0f5c9b74055a75a30ac0a78871297a19fc43292970b0221fcac0808320f616fc87f85c108ee03ac02a875f1e720834917891f288618b46fe8fbb27a218443678c49209212b4a3e904b047d52f64388865252e21fc75588a724c622c448f862d27a130aea5e8c2b29963f240808332a9973a649b754bd985649c49b754b38d561abc00a4c2ba6de04046154c4192ba256a615ceab0f4221c42ec85d51856247c62083b9203a0f5c35a8eb9189a4a5a9bece99002931061a4832c98571abc35586df27f6005243fceab135a21fc0a781091882247c35785d910e23aac3fa8eb9135a21fc0a781090fb230aa620c8711d561fd475c89ad10fe053c08487d91bba4a5c6208c2b8eaa30ac448487f90fe3aac43887f51d721f646aa891e90ff4df49b7887f1d554df64388eab0fea3ae44d687d926fa1e8c4488f27252e21b457e83b92b020134a5c947ca84339cc94b53ad9d562a349d688998fee22629d6d3ad15194d6e9ad891ea75b4eb4a599421065952ce80e936ea8430d249b753ada6de4eb4248847701d63e8c0a788711d561da43d0901d284247242b788c9037606a4380883d24c60b1c75c8a5d2a915086075814f1d5621c4a8692631d7208cc2e253ad81fa3aac4d68ec8a6fb3a645884d958f461eb451d8a7f13de365457e4f8d91663e329aec8351d26203a9adceab26b61d9c43880832b020dfc1698c3b02e94d6e9b782e50d960014851c35521454ca65bc87a31709420e46291f69e4b3aac0ba887f8ece3dd20ceceab21ba05d6423819d162221fc4388eb9069a420c092929724ba2de47558857151a05d4269814e90ff0d34994419d90e252949ad8f2482eb420c546887f1d5621c40808ea523a236ac09781751b6a36940ce8d9aa6b70d5458853578c66))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x155c31145c787920c4443881d1123e2a344498e790772064c9e18e3b06923e940a744fba7a233d402a8e1103a2247c438886506224a5c05a814f1d823aac45988470f421b3c2ab84fb0b8e1fec311c77b106515265bd87ab14ee0f2402a8e1119ea4f44aa693031a92234c72991db1bba0a8423d905d0db242cc89243118a9221c475c84a703a2247c1e480551c2233d49e880c91a16188c5bd8a770f56394c6a491db11a61a44150905d11c242cc4b58cd925da0c44422462383a2247c43885491d720f2468584a719ea4f443d187af14fe15940c594bf0c86058c43c45658a66342c2b28691297e23d432189791f2115966fe8d130da915260e8891f00aa384467a93d110e2219494b8549029e02d6340862d016915263d08eab00aa22cc2b2854910ce25440e8891f10e2219494b862d1c2221eca3e85c70ff63e347c788a724ba0fe42bd92e48b8f3aac9b688b30792015470888710066005445387d90e92083494293c31b1256022b2ceab0a924db42b28561a2fa00522a4c1d1123e21c443292970c5a13ec2ab867f0d9d13ee33f81d1123e21c443292970c5a3aac02a8e1119ea4f443d093d3030e053c05ac87904fa02d20c3c6bb22c502d62c085c11b061b4485e88450c22061c05a8d1906c64a4227bc7ab1ca6476c82e88d288670d0cad843ef8c7239fa1e4c0552651074675588c903860f2492e81d1183a099489182c70c4e0fbc02a88471d561e843bd8879106a4d741bc82bb08390fbe1e4925d1d5623240e891230be64af42b3862704ca0b1c9b680151b76503a0e8ceab1192211c02a87a107de48bc16281d087df1e8475580551192070c33f83c924ba17cc42388711d72223c3ec83ef0e0a104e4b8907687df17cc464856d0ade159c3bd8ea5106a0b1c162806f002a06a4ab643c9879219fc75587a110e20fbc94b83270ade17f4ac28eb90af618cc9e8888f11262574870860f031e14e4219895a87df19fc75588c9108e01543d0887110ca4e2c35486a51d7200541628d7510690f260e18eab1192211c02a87a110e2307419388651d724e2c1e4806d058e4d7441a931f0fb20aec4a8950717664f0a1e4c32710ca21c475c805519ea3aac52e87010dfe15b42f3806f029e470c98d81570af2380c1f68c5a864f2a3443880551c2233d494b91ad0c6615ec8d588450b2e059405782eb089e033c5bd8a77120a53c2132d077224507469e987fd0ade1dec41a41238ace3e32089c44f10ae0d542bd8ea50536031c2ce40f990ce546202ac87100aa529475580f9118a4dba07cceab10e20154a528f5306aa4dba03cc5f9193101569b78079123e21c475581130fea3ae43ec8055278621c409192971766255a03cc87100aa4f0c03c80f902263aac3fa8eb903763aac46487d903064f443d088711766223c44889510cfe0f140d88701107a189c163887920ee297492e929723561a640b2895a836306ec464881f0ada3382089c0f90306023c03c887100aa4f0c39f8eab0f42044c48f88c9106620d4ac08083133215b416387a300de28ec53f81591d720f2468183b9077e254490b814306ee09940ef875882b31acc712411381f201e475587a110e2044c75c88651166389494b88330cfe18b47cc411390e206c494b86cb02b221b408941b190e201549e181238d0a18b46fe8ff3082503e603c80551d561e8443889ad2392074475c81b112a2048c00a8327029e03e44f0947d151a1594ad19207106e10445328cce864f048c00a8eab00f2332a091ceab135a1e8403c91c9123e21c40e88eb902464a5c16288370467155c6b341d1916623dc64941b190e201549e187a11d5601e48e4891f0246306494b415990e2020a091c7a11d5601e48e4886d10e221940918eb8822721c402a93c312a20b641df891f0e7e044a091c87100aa4f0c4a882d9077e247c39f8083022745e419340f990e24f0c19c8eb9123e4f441198d5519e639e46fe895d12fe3ca44758b7b0f5e418a03cc87100aa4f0c39f8eab0f42560404181b100f221940918eb90792044c33f815914fe2dec0e889ad002a14ac1f780f90c46247c4368d9483a3056453f887100aa4f0cac0808300f2219475c83c90e7e060c31183bf12ad0566438805527865604041807910ca3ae41e493d10f4605640c181d112b61f84436931083a321c44328eb910da25441df82d9070644b20acc1130cfe21c402a93c31d56560404181b100f2219475c83c90f42048c9e889ad002a14ac1f780f912b6247c8598956822721c402a93c300f2219475c8ea912ad01e60898eab10e21da454681b100aa4f0c94b81d1002a13dc03c8eb90fea22cc93188672b0e1af44a8891f029e3ca40ac407989ee06c40e88015030621c494b8eab01061da4546884700aa4f0c39f93d112ba223c75489510866256c03a8079192214f43f089ef16f61ebc7ca88ed24ba4dcca3e93b705a2264c43988fb1b3110ce027863910f205743098611086614e43c284e31476406227bc1b103a200540c18871252e044c7559581010601549e193d10cfe498c75c86850d32247c46481bb0792256ca9d863928fa21e41bc847d869e106a1e4d179078a0b6444889510fc60f220e8c871252e044c75581d1123e11f433f868524c63ae223ec1d1123e21c47558769151a4a5c31690bd0a56044c02a93c31bfa104c75c926310ce) (ReplayFast.packedGroup 6 0x1eb43d780a906fe0b4c79090790e161c7c7a19457205a24d2007c88b06fe0b4c383884523fe003c59b959d03e2164c17b400f8af62d0443d88c51c9a0dfc43882d305ca0d64a8e860d001e0db41dc84cc8153297c0548a6705362a1c88c8a828537014c027807300ea0144038829b29024b9c527462390d2044a14dc29b0152299c5e8844108d23dca14dc33d149d02a643d858d0c7a18cc5398a6f12722a1c0928c53018e17fc054862314ed02a62ff8a4f14720cd419b8a5f14ae0a6c6d180a898a71634092807500e601c4029804f00a20dfc16982f305ee0cd42ff8c53290207c452749399272293a304c71f0c1124e63198e8522f6211c0398071009e0dfc169833d009a0bcc91193230196164409f8845122e24e40eb4ec188d217bc2d74eab90ca28aa214c42920093a3e12784c69cff0b1446481c32492107c02e83f09c7f2d1c5d0892d8c662a3c4ff8a4b001114d603680690cf51226215860f20621404496853508aa3e7c2444def978214142878f0b0b39378e5d086271b7641dca0283050c4e555a6cecbcf22d23e926cac8650389360e0e28ab1067a2e7a6bdcaeb06762ac26bcc7612715352e1758fe898cf0cf47fd81f1218621d4a4b8c6722e1344e107831c99eb17ac26884d709264e2a65dd24f21f1324e3868c6b85be2112633c84305aa453c2cb4c5b91be23b448b88db084e3c2a627ccbb10f22e82017d227005e0cb2622d01d1e7913de3d484f698830a2c0bd806e985721aca114c219d1e2cd23b8c771189d071658e81c510ae2e6a5fbc7d3209d2f5e4348ee086030b240368f96838b07145758bf7163a2f5c599830116ee2e6c46291f7184107165eb8301038a2c745cd80171b3a363c5d04c2196b22e34092829916d107167528301144a30842618b9b0eda071443593789843424c7a64bfb81ca247a5fbcb1d227e2e6a5ebcb1d21263dea155c2ab082d0c061808b9b11863d3a180cb9b118617fc64c8bd7159e2e6c5c685ff06022ac45fc8b8327da35ea5ebcbd722ce2c725ebcb9b118617fc64a830116662e345ac848128921db47534bc783763382180d4f91e660c02266cf7506aa070c20f841b25820a1c037817f02f61c1414d84cd1d492a36036852728fd29f6049808f0d9129762fa924c944b0d345124a0395fe21b45b149e188ee39ca4d8c0d9025526662f8916489870d4c2fc84c322b126463b18734801f21c42ef85e51492177c2f28cd5001e319c666495b88921ca24acc38521b6434a4abc3d70692070ca83841b050e55ea4a8c3a3123a0c0a48fc307040631ac18248f78d021a2c4c848ad81a2001c82f487fa91237bc41b46719c6a0ea471a8203061238d4101867118ca169c39d47758c5a1dd23a4c06d0f9a2f1a37bce2328e51af600b805e8147028c325c5ff0c472fe402f45c78c7223b208bc06f20ee1bec28e85a882230aec9ba40a392b2045c051919d1625028e8ce85c70d7a17fc05186230c96045c3bc918910ca22b44338b0d0bfe214c2bd858116161ab462285d107ca044466085af16111af642d88630bfe028c3b981170b8e38449b48aab22da2b22325c8671a66188e4569306822f22b42ff811718422fec58b41178bfe045c5fd8ae4822f188c2ff8bfb16a622b44d885ff17f6214c62286ad1bc6045a311c5ff0c462fec564462390c6171c2ff886517f6511c5b145c7a33a2c422b0d3a10e7115265f685490126023c112949d29b210e47dc45499f022fb227dcdd52b0d0f267088b79280e52d2193c72510ea11048c34311838a446456941c58bf20d347a693bb23e2396445588c31c222c1c5898b15163a1f6c66b81c516150a8e0c38f8f0ac104be06b9411025d08ce3558f8e83a31abc53e419d8e960a8c3a34175868a37d2089d36f10e2053ca52811322323aaa089c871029e529408981d1151a05d40ce41d190e2053ca5288571d5505d63d18871029e529492e81d11d5623141e48d7f1fe1044e92e8871029e529402a8125252e18cc755947d02263ae4433887b294d044e92e8871029e529402a8125252e15ec3198eab0226247c1198773151a2f340ba423390e2053ca528055024a4a5c0e88eab118a1e8444787d9046620ca089c871029e5294792925d00aa049494b863302263aaa0e8ceab10e2053ca52805503a23ae4188925d024a4a5c3428633123e3c94089cd7902262a32188c8711d56053c88c94a483a33aac438814f294a219ca53887110ca4a5c0a794a51d5623141e4805511d2215c0ba925d151a1e8c319951502264d6ca3e414f9d5621c40e8891f062213ec33f814f0fb2152443288b3252e0c9c453862d24ba0f4443c895106f20dfc989947c8a9313ec0a7853f07920c4443881d1123e2a3402a93d11d72501c299869112b6190c74090b310f251f44a8816526e63f9492e414f89f619fc02a8e1107920c4443881d1123e2a3406493d119ae1d243a3814f08ee11fc2e38eb90a9214cc34888910f461ebc4ad8d9514fe3a0485986d919b251f44938f3126e62fc492e45c790ca0c9c7d4925c89f70f2418880551c223aac2e3886509f6188c19387a30fb21ff492e94b70e8e061c7d545c787920c444388a8d00aa384475c954d07920c4443881d1123e2a346fe8eb90a92015470880c919ea171c62d4623862221c40e8891f108e015475587a110ca22cc94b862d0d9e)) (q (ReplayFast.packedGroup 6 0x66c0688b9f000a1b2c1bf82d31b060bcc0588ab103ce3c0c9738a4b005202a48bd88790a22237c82d89890aaa1924065860c84df066c0688b1c83ef19a45f141cba4c21752068c0d1001e013458c413f8ca6448a05dc5672579013600780d1148602c401480a906fe45ec43c827b0a2204fc0269223039602ec0f8905b0f1602c4014917b06fe21e4288827b015234640cd82d305ca155442280051f8a308a05dd17b06fe21e428880b104f600a405488ed001e290c1698609136a02ec422404d816200a48bd837f10f2144413d80a901a204fc46f894b120e003c16983bf009a18241a082f3108a164402c413f801e2e5c1bf887105a60b941ac81570c86057c7728b7306da0cd446481c307725192068c37f05ca21e409f86431dca034477f413f8b8e08d205dc0b122f609ec1bf88790a2202a401488f1127623b449488df122e0b4c0fb8d3128ae02ec09f807b031e09ba2e3c2e50d96034477f82d3015202c4014837f10f245ec2888609108a09ec36582f30b2242042e38c4f14450346058917b04f60dfc43c8511005202a416992e711520cf499182f31dca416c4a3859101a1171e058917b04f60dfc43c8511005202a44da85c68c1b009c32285911dba23b214dc129025a17f475240d18c1a4202058c2d306fe0bdc01380a922f621e4288816705361c6c05880d111be416c48b8907108a1e2c1b58371031e02b4456813e928f45ec00782d3108a01343c5922281a30b4c1bf82f710f2059c8bd8e090336003c13990b906e2063c05680d10c6604fc48a8949128e2e7c1df8a70928f0dfc6e28e0881a30dfc70482e51b460342481c8c92a0d0346169837f05ee45ec1398371015a42e443c81671c12066c0078b9f077e0344481894714e301341a040b185a60dfc17b887902ce45ec0548591016229c413990b906e2063c3068f7c94e302c42c881670a22009c538429b85a60dfc17b887902ce009c14d8591016203441bf887922f614440cd80a905a62404483891111be430c13990b917060dc41e1860d027d0a6e169917b02261e041bf82f71c12003c172829b1b462dfa456d1ad01a10a6e1bf887902ce45ec288802701520b4c861907911be23c448b8907127622b4a2b86330535308e3659080853702fc1bf887922f60b4c2c880cb108a04fc0c7922326460a6c0eb49b586fe21e431c917b0a2202a41698c53136909be137922297a32d8c8d68b40936b1824422419b8336003c5cb819b2362066c4da833d155526d65fa819b10ca2d8c4f98a3f0aab02a41bf917b10f218e45e894f083372194054837f05a645ec43c87a10a22066c2aa87ab136a37146118bf505e63b94a78805b13363a7c76d8f25145646b45114f2585a62f4459b859101963b7683e88449db71eac28880031ee22f442c88b369d3f24d44da8dc5189f0dfc43c862705a6442a5e8c51101520dfc1698c4f18a621124dad17b0f42066c2aa878102260dfc43c8627126a219400782d3136a2f4445883350386448c742d243245d2f465fa82f303c6031c7e9914917a1066e0cd837f10f245ec288886501520b4c4e78a1b161a211462788631629313e38b87ab189d066e1bf88790c4e24d4458886510e20b4c76d8b0d0b021834585836d0d5a176c62383b92a6e1bfc703856703364e02721c70716991b7e36f958a9b2b1ff491787fb1c8600525e8cbd116c91556007855510c62e445bd92e7155126ae0ac91c88aab003c1bf855503c6382443182e51b462e422aac935116226ac1ed83d9002a48bc09185670ff60b1c1ff88330e021c0c83b876f0e7640349ec84390aa926ae49a88b110e236549b69455114e1fec4d58e438e761cdc45881bb2abe219440d8819281e1c0438185a12ac136567e9893511621ab491793d30ade1b6c36f873b126a2194220886316c22d445c28b2b0b02467a5e8cb551f0e2e221b7c34907ae4db445387fb06dd24d65e88865001e02a41bf887105a645ec43c87a12a3a3a7c76e8d9513be2d6c740893529e22d8c4828dc517ea0bcc0f18fd316be303c2c680589b8b0b946d1493590ca24d46cac865001e0dfc43c8edd10e254741728d951b470cf477f4d9586fe30c44f18a2f10f218e42c6917b0a2202a41698bf505e609ec47888ed127624146298845039e22b4627cf9b0f16313a629c60d11f6072ca0c4c4f9e860dc25e8c71b17a122de1bf8a38801f003c45b8bd1927245ea304c27b24ce182251cc87d1273218c089400f801e071245bc00f1b2a22da49ac86316c12346a4691f4916f0dfc00788b711a2028c438887b0bf25472468c8710bfe313a45bc8b710aa0cd48bd8dc517e922de7f6800f11a20712007c05f001e08d445b8935099a2c4249ac235001e22dc46185f1153228e419b8f4915a522de11a800f11863cea266c5f117f10a6e03d813e801f003c09284cd053622dc49a901b16e2231488a8b6a926b003c38d829b06fe21c4a9f48b785361334007837f10e222dc38d953e916f0dfc8bd87a1024a2cec3b1873703c6382419a8e431e350a6e266800f05360492266c00f10e20b941ac88b7024a2ee458b400f90e2003c76d887a801f1334007829b9eea1d9c02f400f801e0a6c5ae8b0d099a3ebc7ba44cd90e2547443d429b801e42845848b3b16821db462c8f751671003e1bf8871001e27ac59e8a3716be40e4ad0887d0f46) (ReplayFast.packedGroup 6 0x2bc458191ad15e908f67808ac084732d8c00b8b6481772ecc812888e81531ce421c8be0813f2d5c9459031168902763228ee88137010c01280371785010e0218a4e81331f0c1d38d3480eb19947d640738be64402038c6331add014e2938dd3112101463e694f280870274535823d0136027c0218a730d161b52027cee72209010e038807300a201d402780530086260411e809d14d60264a41931914c6297c11e807100e6014403a804f00a6010c4c08e53150619fc8f140998132010c04e8a5f10ba2a2c53d85fd03862a0c882862711920cd405483b9268502a6541809d14be08f402188c914f6224c33f8c1c813b08e4543809914be0cec52b833d14a60cd411e807100e6014403a804f00a6010c4c08bcf1a1e18646ce820d0772076c4a58a8b1a92224c53f867f0f162a0c2f380ba813301c4039805100ea013c02980431302027404c8a8301522a2c120821714ae083452f8349066229ac5e791a114a6003c52d4331847a2a0c0218331112619fc52f85b50d1613cc539433180e201cc0288075009e014c0218981013a026411e824109721d1410b8a57041a0ee4446843314be29ac1a48dc7066112e6021823d1506223c33f84b90b6a35545398a5f09e7232460e8a7a897308f4038807300a201d402780530086260444883b9013a0264120821714ae08345358433a51e297a054c0a914a6251c038807300a201d402780530086260404e80990482085c52b900b03c64d1218bc3a3266902a611e809d01320b94120900b298e02a40f18a57062e22f411a886114b50c5e11e831714e6217c537868528850c5e11e807100e6014403a804f00a6010c4c0885f10c229bc52d843314d61f0c11e888b0086179c08083171fee3dca219c5811ce61d0c79043178f8615bc3b78cfb1f661ef4a1a423d951e08f442d8a8a84a30d0c1b7922f03864aca11eca83151e08e4543809d0132094452983170676295c52f8ca91166221c080836f01d60834535867f047a3f640f18e3114cd0c5e1288a53151e01c4039805100ea013c02980431302027404c8241041a085c52b888714bd0946547800f10ce296a0cfc5f91f7a36ac0cf94a084732a0c52f88c50086215c7bd8a7a815301c4039805100ea013c02980431302027404c833729c9019622d85a880872a0c02180a9150e0194529833d220d019611c8a8b01522a1c03281e320160cec52b8a5f25fe217cab580c701ca29bc539923714cd08e6028805300e201cc03a804f0086520403281e309e635aca4140a980ca078c80588ad00ca078c04e8099047a083419a8099013e1d7423b84b71452298a021ca8304a22a1c11c806503c602a40214239866a3c6c4628a5e8087010c3b1809d013208e41068bed0bda37fc52f42519506094403281e3201509463b08065066a0cf419d8a5314ae297c10182011d3236444d68cf10f8a1d5cac18735060a10e406b40a98152019454182510eca1d7476487d90ff21fd45478a651f4629ac5438cb7062d0cce9fa8204862f0c5c447869514de21b452d8891077222a452f843314a50c5e539868b288509463b285fb1ed629cc18b825114d502a6541849314d612343b2806501522a1c2fd804314e6297418b87591f6e076c3999275299a081218bc7d90fea355454740a98152036e2fb924c8153299c2498a6b0af2019465b848d08ee078c04e80990152294c101820100de036c19982390b860834075831686670cd418283a114bd0c5e2468fcd26a626b2054c49314d615e423b806503c6027404c833d0472170c10680eb1f9a246c3ec8a8f11220ee418b833314ad0196028807500a601cc027807109e6520c0328a530c122a2c6ae8a7715061d847e9873908821e840328a530c122a2c25c8a6308d2299c0548a5b10ea18cc4da44b98132027c25c460980ca294c3048a8715060cf4028807500a601cc02780710d7e52040f8900a8c1329c43048a8a98971d9c4628c4a94e322b452f8c4f14e629c461b8a66989f297c4568f7494e318f485e49b590da29ba304c01715050196028805300e201cc03a804f00ca52042798a711516520c69883791369019603286091506308e0708be294e3251c4dac303069e297a4a5c335128e0c0a032c06514bd251e1d18a5e89e713cc04c809f10c62a3c4a58477096e298c2498a6b1ce6251a4a5c7191505252643584f8887b1ed47a387ed10d21e7c28b843d0e3113ce42e84f315161e2e53990bd0c5a251a279ca8b0f160cd4028805300e201cc03a804f0c12520404c809f115a2a1c19d833d14be295c52984f30bfa17cc5318a67089e12e2279ce99038625243d08a830ed223248c892b31d4a4af400a8f6f09e64eba4a4c87710ea0de40ba8a670c66251e4348a6e915b1d9c541478b813a0264120820d1506026404f87ed0ed23bbc3af460d8ebe49b419744f38ea2089c11480d7002a13cc3cf886b09f2129403693368c131d8454145c79122223c0cb85c70c122ea45378f2714d518265158f27144d171e34e8699169116468608211194a14f424345318a621b422aac1bb0de61fcc9b04341869e4922137c06f20ee3202068c70f172902c63e987c728d5003e1bf82d305ca003c0cd80b103c603445cf8b9b1562360c00292e705e62e0c063826f0682055c7eb87d3168e070c2f98ec11d4a3f4c0958f6f01d6549a1a0c00f05ca))) (q (q (ReplayFast.packedGroup 6 0x28ea001c043143e04fc0da8a0b0f4225845238077007600dc0018039135e08fc12081e304ea0b0449f892703f21044509831d108235145e0887502d221da208c309036a38c450741b594160324521833d147e04fc4b08a4714360c240268a37007600dc0078a170482443c4bf82bf127a1f4c1e58349242e06f420b413f947e286c50f81b5082228bc4648309007200f42598a270b8617142c0867f027e28aa259ca1f036a104451783090bb612cc3578a908967287c0da8411145e168425980148b430c240268a37096b1aacac444b3809a28dc50f81b5082228bc50d91c914160c242ed8037007a4fec2ab856d096a1b6c2d48441096512d618485db0192290c5198961148e00ec01b803d0ba222b488e85a90c4e21d411f8723096512c69b68014882328cc1848961148e12dc5138037007a12d42208a0b0822189c43a872313524a8450744119ed20c220daca1f009a28dc01b803d0ec23f4c39a8441128e06d44d68a630822155c25844118612013451b87610e6a118c7e9893d1436299c419883714ae10440378e0b040906d64a385a10612013451b87610e6a118c7e98a1b01223ec45338a6314d6283c0da904e94d7078c4d48a0a836b06d452f4a67809a28dc3b08309127a286c91c92172b06285c3fa8004928f013451b87610b420c2439a84631fa624f450d91c9128e01bc53180dd24a1298e0f18201141626a45074a5f81ba05040c049a9819226a452149479436232418482c705163f5489145a18612013451b87610e6a169c2d08a5f1fa6078c4a34a5f861203245218335123e26d64da8a0e928f251c5054a578192290c0f1804d146e1d848e78a0f141626a619e894692c3286c184804d146e25844d48a57212228fc45f893d0ec20e9c52ec82311120b1c71a4a579fc22582511c309144e013451b8765290926a64b08a1b0612230433389a91fc222224d4c9610612013451b8a1b074e24f451f496194360c240648a4312c2282c19e833b141e367c509496194662584507803b006e4434505496194360e8c9898308928f00ec01b823e86130c24505491b858e38ca3ffce99014b26b405247c1996e1ef68e78d908613288c8e1830914960324521804d146e1ef419d833d1426283c50d81011e5618645e78d0f1456024c24d8227077226a46268a2e8f7b00ec01b823f03c61ef450987c1141e443c50d804d146e46fc50b800f148e1afc51f47c18f7a284c01b803b047e078c0268a3714360d0c18b8a470f823cac51547c19446348c8d647bd806e00ec11f8309149600e41908d53141e078c50b905914350c2651180c9148600ec01b803910ca28ac2bd8a0b14ae283c3e087ff14260cec3de8a1f047e078c2cb8599063a110422780c705b228cc50b873b235e0c243d08cb5148d1ef63de8a27009a246c51b47ff8076282c01b87bd144e295c50789471446013451b8a5d143e08fc0f187c110ca28ac2bd8599018e1ffc3b48a3e8fff013451b8a5f14662584517886514561ffc51d91e1148e463450d4a5f892642fc3b288050eba49946424a5d8f7a289c5058a57141e251c51187c110ca28ac2bd804d146e00ec01b823f03c628fc2cb8e19088246dc51949478192290c4a383d71435295e42d8867148e066c50b49618d5a2ec248dccc9147d1f064328a2b0c66246a3dec5b512c11d3645a825112ad12de01c803d0b8a286434584b68193013451b8a1b06aa032225bceab149503260748a3e809b1ef451384b7009a00ec01e80c90e1e1c1c51d8a330f821d343ec8a3f0eda30f442782af1a721dc462a87350e6e4f6450e879e896f290c25b8a4b10c628ec38780c894a71aec75744b7896e284c5298a4f8676282a25bc7bd144e293c52d8a2f14ae0ee47d28a0b066a12da52dc6ab2529295e01e88d3147631344348a2a94a712dc5054a4f94161ef451384b7066a3e9480e8a1a945315bc3b7912a92971abca3144b7809a00ec01b803d0482320c652874d057e28fc51d8a330fb21ed441a88390ede287c2ab84b6928f0cec4a548ad86764a54509404d807600f44568a3f009a283c01d80371416251c5298a1f1452078c1018a4f14ae1174233806f1c160cd411f4a57943622cc525803d1e8e234c51d4a4f809a283c5298a1f143632dc91c4a2994a6287c50d804d141e293c514494780861c6c4a38a1b147e22fc52388b314962324517803b135e1dbc6bc8a1f14561a143168d491bfa21d443c8f35202d28a60268a0f1436294c50f873908ce4cdc1818a13066a28a2529ca1b1166292c01d8037007a12d464184411e8e28ea527d2390f8a3a32514c03b0072477406445dd8bba33a2026c04d149628fc4598a1a936b0cf4505404d943600ec01e8a3f117e291c0268a17190621ac51d494b9a1e284a4a3ca1b118a28fa48dc85b148d1ef63de891b0b6a252c50f894712c3470c511494b807600e401e874b107e358a4a3c03b007a438c456491b90ca292c517868b20a122b66528a328f7b28ac2c090fe8a8f1d942498c9d099e151c843478b85b649fa3a2c42712c2255422a87a309c51d0e02186990d363ed48d6827d0c662ea43a280bf0e851d160218c770af637ba3a1c04304fa15ec2cb85990a1e05945e091950e861a6c34c8ba88e871844304c35f112513ce3b483dc8973010c7ec80ef1c06224c4ae8313223510ce2df8b488663) (ReplayFast.packedGroup 6 0x2d9c5ab8b4516ea43846389237191a056c52843098086000c0ea8b3916b6278c9ab41d5800625746fe956e830b2bd4578818515ed00de0da8275094e00dc1cf9313069e0c240ea8285199d00de0da8275094e00dc1848861286d0756770834f03aa2184184c04300063934770943313fe2ac45bb8b6917fa2d1c5ac8b05059713fc34690951231075642388cb17363aa444983b908320de41c68330806f17dc07280371b2106d613a803d038617f40ea804d0b9601b427e8569036a232418489b90cfe29f416584b3069e0b942b28359071a2e6420b86090772224c5044309836a232402685cb09fa07542fe81c304ea00f41a782e50c4e199418485648c1321e443a8b53168212de0218c6d0c110c261ac84b71732010c726887910ea0c244eb8c21166e48340ae8610861321e41848b52896f010c4ff8ba1168e2d6475e860910f106d602685cb0ad201b40ea85fd038609d401e834f2aa219940da924b071a15920dac04d0b9615a4aa885190a4e199431385fd03861c0c03681d5069e12dc0da837910de32dc49386230f3e16ec18380c710f222b2493c34f0cfe0134ac187d9111e378a456cb571aca2d12311c7f3103606ac20f44b7869e12dc02685cb0ad2070c2fe87030cfe554429386650c4e0e3420d83cf002a154cad18305018e21ac3118d65168e2cf47298b3e8c472d649848b4e8b9717f491c931303aa070c13a803d0b96441429a8d908b970d3c2b2913317362d4c7268b4116c6000c6368e390d2a27b425c80eb17024874096456596a62e6c22c80eb025a031c2b28fd1237a2cda2b2c56515ea46ac5814565a3723aa222ccf7713da2bd20eac5fd0386159422c91e30d9609d401e886d03aa2e6c71c86832301075657f8043000618141a782d917363ddc8bc83bf140a2ecc0758c7d139204b447780810b72038448b893b108a01bc0ea826d205e16861b5837302ba06322b2c34f0d4a1aa400a84b70cfe09d42b28ea919dd15961a786a50d5200545cd84b78bfa070c2b78e7f22090c260218ca329aa182213ac043000600f41a78a9506122ba425b85a110f20de4989827510ca2bac311867f0d46223c449895d15b2172c2b28d7707da3362311c4b723c62b92304d17f24191596021800310f20e0c56b887504fa0de44e38ad90b96359470194d507da031c7b18bc1061622445d481e3200d09d656d8565008612dc1848ae90b4221e41bc931315ae15ec4e382e50cfe09d4307861115d61824a9a4565896e17f41848ae9069e168443c83792626070c2b285350c464af457246238ade1bc492545658aca12da2d0c4b70c4e15962fe81c3220a2b9225bc309096e189c9808cfc896f0c24574887906f20d3c1848ae9152a4c4c67e8ae515ba000c0218ad7138e4d5c56d886515d63fcc43c8d370f42211ca64856486130e8c1a7885f15b626dc98980c715ae48dc56e804d8bfa013201ec03d06760c241a784b72626168456d8ae510be211c19d8add10ca2baca648ad715d233f469b88791fe61e842b2c305018e16642cf85cb0882143c39a8043000609f44e384a715be3b548b98ae11be615940c592048b434c4c0218003007a0cec56b857b06122b7431489c7069e4d5c2cc8ae9018e26da25bc03d06760c2456e837907460e7c57484b7140e30c456d44b7807a0cec1d18ae906120de467e887888b315a432a86fc882317f40e1834f06060c14101820101ae364422c848b0ad210fc28c86fc861300f419d830911922b92184c03d067617f40268ae906122bac1a781c3082219fc5729105096e14866d6841a896f189c6dd44b381ca4c4c1cf9250882300f419d8c1d15c90c2601e833b069e09045724275916a0d3c0e1922f07b2106c1bc92390ad24664a2c4241916a070c7428c1c847f1084144924a836b17f40e188c9220a4af473f841b009e48bc9a381ab0d91053e29a924a827f070c1a786ff129655443558569002a48e4676404f8ade4af473f94b2809b070c1a788c1009e254201ec039069e013411f803d155e26dc18190ef018e07f4037885f036a053c290852715462304aa8403d827e00e454e8241155600f431188748483010c0018a9d137e4d5c550423f809a0d3c18280c7027e013401c8a9d069e0c0c1038ec5050a06d44348aab0682217c5518aaf010634da0dad59d15422a740a791ab0b322a8c557862729e5053e54e8aa12b3a3dfa09fc04d069e0c0c1018d91196e2aaa026c039009903263ec8bb2809b0e8c5578379153a21e4555803d8c4e18f4551803b838637e201cc5f701ca4c4c91c803788ca16ba001c0c9148600dc0018a4f1425000e01d83090006286c01c803d05c638c40ba8a270516281cad98a2a807700dc06489b5148500de0da80370006288c5138961148e286c0648a43009a28dc0a79173147d00de0218309009a28dc00181b5144e341c33f8a2312c2291c09f8a2f143600ec01b89af1cb628ac4328a4b10ea21dc4498dfd0c820de4505910f047e337c50781e3232a4cd4ac941b5827e12dc517413f80060c240268a370bde4934505803b006e090415f813f000625845238a1b0192290c0268a37029e28fc3b487ed1c8d04fe505910f141e000c4b08a47061246ec98040779faa1c0a001c0c9148604fc50d8309036a283c5058a3f12c2291c00183350676284c7188ed703c61f4c7438a331ad6)) (q (ReplayFast.packedGroup 6 0x174c24790f9002a51749b684730aea135c0878304845f00242f5834f108e0acc0de81b700de08bc14085d1047e123c2584281837a01bc1a7818705860f64120c89b083108be0db80c9006e00242f5834f108e08bc5cd88cb047e19fc3628893091e0ee41208285083108fe11f8493097a19dc3bb422f836e032400485b504ea00f41a787690ede0b1c117841905021b1400a823f079a11dc0b642818bd6123c11f8241051a4faa117c2c70ede1da401e800905c603240db81bd0bd609d41a788210806205c117823f0cfe1b142a5824105021e7c70883950596474a1cac2d91d525014422424184820c2a165c37703421752117c8170ede1da42da8477091e05b400a839504b208bc15e42b3806e00242f5834f108e0b2c245848f09820b34098813301fe038400a806f058607f420b842105660f6441088ca8597032401b800905c617ac2e8834f0cfe06140c383d91136106a0c2c18505960ee44498e3f16d10b2e20d882f082d06164238b9b11961482064c0090bd6211c0648309059653240c285d085970d3c06482cb247200242f5803710ca0c24a388425002a21b417185b504ea00f42e881852ab20b1420b83b9085621a48e785d5081e03ac16d831a8857490403744258bd61ad42e8440fa3a6047475c8fc71d790c2643280090bd616d413a803d069e211c23b849309164e2c166945d10da05b2165c0c9006e211c43280090bd616d413a803d069e01b416588cb030a492c1c685d108ee124c245816d059a4e2ca2e42cd81ae43e409642cb90da0024aac856b108e532443280090bd616d413a803d069e0b2c09682cd099e11dc2458cbb02d90b362b58847299221941a784410a4a119c4348e11060a0c1cac181e30fb21ca498842cb8ad6211ca6488650bd616d465b816d08ee1354138c10f0ba905b602180031d4e05b416c8bb31d520efc08e91810a7e001c7fc416d95f62be46db8a96823b010c00182d917663aa41df8f7722f2460429f8ff9010202dc059893b108a39041b98271205d032601b884710ca002413a834f037a06dc0b694c910da0b2c23b84930916123c00a82c5059a047406b945d1d4e0c242b58cf50a4a21a441b80c923a50c2691c806f03fa0c0a166c34f134606dc004848f002a0b1442394c910da06f42f5834f0ad60b3433f85d3022a33d428b852326790b36182886506f2103c41e8e6b0f421f64447887717410b2ea6485eb059615ac26a81150ba90b2e1a79239060a17ac120c10d0ba908fe2f585d7021a0c120b6c00910ca2e6c0c285eb10ca21b443485d1092605b20c2c865173619fc4369422806f217c1d180090bd60b8c1a7885b006e22fcacd83051b221f242b588890a46061435083f1196206ac54841858bd606dc08e810d09a2174c24786c4806f06141d180090bd60d3c42389b706060474086823f0126123c97a8a651db215142a984d10e6200da11fc185069e26dc08681b70012216c2f586c50ba50616004885b074617ac1a7886110ba0c0c0c2823f011e2a4492a81ab082d08fe2f586c50ba2124c166418581264d1ca4a40378ebe1dda004c03710b600f413a8037007221941a782e5094e08fca8e8de910ce0b2c00483b907b20f6c00a824115ea2bdc57986810309090600180430a56393425382d91dbe0c6c10692072656408c34680ef048223d44bc830900ae058c29843098086000c47a890114a2033c368859906110906109821b154d0026021800310ca0b2c1bc88b32a3a106c20c81af036e0b1400a87fb114e19fc0c282410da22ce45ad89e300110f1e06b830485530aa43494309966e1a0459c42cbaa3a0cc443c928b0483010c001951d1c9a2d9c5578b5713f62d141658b74847f010c0018865007239341a784a7038617f445a8241061208fc1bc92390ad20cc478e945905b219fc313884510f22d9c5578b5713f62d1484a86111ade04ec244423f90ca492c48e823f083614d4159922f0dfd0c261c69478836b211443c94c0806f00dc0da8a07073e4c4a0dac043000600dc0da8275007a0d3c2538309078e21a421592af26e238e421291790b06115459c8b450d16355432186410fc2465c2e544558086000c8bc8e392416380c2bc8c6d0e2e1c3c47088f912d6142446d4425a6e24abc4218c7106262ce42128b748627210c3458c9f06261702212c04300060b7416d88431c720b94636864708aa0f1418988f51752170c48080cf08491156021800305ba210c42382e511224b8c3f19197299224043e080cf0aca166a215c4b308560b6422a8379071a21e458145cb94a2449a2b2c04300060b7416d88f917521e2c21284491a7d1426077912888ab50c4215c003008646048bc842b16962dd44f18e0329aa21e443a8fcf259510ae021800322f246047f988f511f22ea44af890d0856276c54f8b571a6e11542bf901501ea344a22ac59722ea10a428784548857010c001917923023fcc47a895f241627a42bc8c6d1ade1a2c215850909721152259cb3516722d1473c868b03a90f1e42f80368613129c42f804316b22d1c5bb89ff1f8e2e846b788791d7a3f3ca7a827d0a1e2f04788897b0a6100de0da8275006e00e4726830916d238fcacd886110ba36445828b95196e56a45c143099dc20c2445f8ea911260ee443086a115ea2bc48a68af68613000c7268ee12a3a224c4ae83c70612) (q (ReplayFast.packedGroup 6 0x27765b98b5525c21a044328b6493b3185c30986090c5e0aca4e8ceeb155a4f1c57349cda1f2174a4e4c20120b1151e420833b11ee151c73d830a8b874ddc2e149b7872a0c2a4dacb5f1a1a2c8a4d9c40f122d26be55e8581157d26a67338b3c9347390c5a748f18c22183c75488f093270d7c154497f965a005c59841f5889e2fc4392827b03e912e618482a88007000c25c40438086416a4bdc0030086319a4b5c0431e212586001804318b5012600180430091257e001804326ad13de02184f692a3000c02189c89297000c02194388b47010c00185a2928f000c0218cd89287010c00194be924f000c0218bac9233000c0218f4a8237000c021811a9203000c021904291ff010c4c948fb8086000c82548f98006010c5d548f78006010c6dc48498086000c42448f58006010c8a748f1808654d2477c04300065412053c043014d23b602189b283eb010c0fa48eb8006010c4ec48e18086000c6ef48df808653c246ec04329ad236e0018d4291af000c78f47b380861eca46ac043212d22b600192a4913f010c4ee489b80864652344c04300061a22417c0031801205e021800311fd1e2e021800324311dde02180031a551d0e02180031a051be6021800325751b6600180431e851b4e001915a8d77000c02191968d43010c906469380862f5233bc00300863662339c04300062eda311c00300863bca125c0030086092a304c00311f5173e02189428b97000c02189d08aeb000c02189e48acb010c00189cc8a8f000c808452180861b6228bc04321351456001804314d114260218a6089ab010c82e44d180064052260c0031f8912ce0018043216d12c6001804314b111ce02180031ec51176021908088af000c021906288ab000c52844258006010c36944178006427a208c00300863fe2006c0030019103e00188dc8807000c46b43958006236a1afc00311a90cc6001804317510c2e001804311f10c26021800311e90b8e001804311c10b2e001804311dd0206001804301010b0e02188de857f010c478405b8086016a159c04311d90aae0218bc08553010c68c4281800629b213ac04314a909c6021800311d5090658788f7161508fea058890845f06d402ac05510e906d65c08b452982427439441858f3e14647cb416d81261fec2b393e8829f1da49f9413fa0ee17bc22b41358086000c2408bac822b41dc8a440c995ca005c574404d95be342456a4037a87a2c02010cb111ad62c52004c0090bd6008401b8493174a00f600480210bd600dc1a7804f009a0b8c13a803d01920de41c693ff09262e6c53c833081930024010803729ce0d3c02780c90cfe1aac00a8b9b006e0024249834f0042070c44787d90ebe3b3494f82aa8193124c8574037801200840e185eb006e1a8c18485d0806f0d3c0048021009e013401b838d027e032431386dd082221ac6d940c980420134004834f009e00dc1c6813f116a070c17185eb022a15a485486fd0cfe1aac00a83cd0192105c5b48ba1280a28241548134822b00840268009069e013c01b838d027e22d41ac82e322662e6c5a091311732000c4f98aab16c62e1c5be8df30e85032633f9130809f070c2f5804f220900de00480210bd616d413a803d006e48e40648115082204fc45a8b9b15fe05b437c8f76827f01340e185eb05c60d3c0a7813e822b17ac36d86e5027d032613a800905c6008402681c318062e6401b9239069e0454064867f137214d4215411597a22e6201bc021009a00240e182e30bd609d42b48c03173200dc37e867f019221e4a118a088193508c5588b69160a2e34a028a090c220b641af83f4806f00f413a800905c6008402681c30ad2300c5cc806d108e17ac2da834f0c4e148c43c8379249619cc2088777206605b2010c0090bd60b8c13a803d094e00dc064802106f248e41c684fd030a1c6c23385470006547443c8b6713f62d145ba8b03171648dc2bd82d90e2221142cb81150e2602ac78f418586f216d419882d906f2547443c8b67168a2e042bd81b5192645c408e88631d79045643c831d155e085c5c5410f9166490a010c34f060608bc03680090bd60d3c010820708ce0f1c245843f0a2a134413883048043078c00482e3006e0324a8e85b504ea00f41a7801f040207740ed823f219a04540108477091e043c0c3906910c636ca087c16d0d8a0f3c0d28376804319fc2f580210baa04340878185151100860c383d920d2008208ac5eb092617549d7875f01fe227c3624021908e17ac3bb81150042105c02382bf04862aaa11fc1dd040200241718037019254742f5823f0ba245f42478863002a4db46d9423f845e01ac06480090bd616d413a803d0ba62a442e881a108ee124c247816d002a0f341bb422f848200242f585d505020024064822f047e17ac07f86c51db2043c8664281848242bc004424180120324117823f006e17ac13a803d069e211c23b84930916123c1208281037a01bc2e9810d21f207f41854281908e16d41a782cd28ba05b42e980ff002a0f3420d8417058a232a120c34f0d8a173c0db81ab025a106c20b80e12b5e232a11fc34f047e061c1ec8281037a01bc1618240822b17ac2ea811500410a060c383d90d7617ac171834f0836105c45982c30aea01bc070812d0616173c267828128ba117416642819ad2081a11fc5eb05c60d3c2e8917d29b6) (ReplayFast.packedGroup 6 0x18f436881af256614e485d8dad20dd14e62c6805f03be309c3b381250472546c6a7443580be2fd42c684351a8e2ea221ac9cf17ea071431e857b0d0a3084449888f12ba39dc30786110a7204ec1b38331108a1e3c21a86770e26100a610cbf5038a1a142bd81df061a18f4428c89310a2223a5ffc685112625746858611031e251a428c95d0c1e18440c78539128d077e2c68bf503be30845d441df97ea0714342857b03be18f4428859708822ffc820934d06aa30525ffc1c5185610224bac8c5165921465fa81df0af618f472d87a117fe26420adc0ad02b604f23b8ca1d06ed077e3b88bf50c7a30d411c81df12ea07145fa86851d525464447863d10d61a9c70c930283bf2fd442887710c7a077c02f497595aa386456f41df918a1d9c43a8a0b0f421fb477a883312ea387411581df0f3d30d62c68c21824a33341a3805e982731dc198485197ea16343b88851175221b4a8c8125162e0d1c00248518c7a2c4470c8b068ee32fd40e2858d0ee2049411c868518263aeca8c885117ea18f44084c1390ae017a428cbf50ee2017c3b981c50b1a049411c8c1310a22314342888f0fb230843d08e5a984335344194c1397ea1dc40e2858d024a08e43428ebf10d64d324fec7071b0a2b4a408c86b14151dc602f88570ed62fd4609805f0ee227f458547718ed61dc424990bf2ab61d744088cb298273a843b58bf510f62c5c0e2863d16163afc4368239295e11dc600c71914152fd65b88bf510ae2c3a5facc01164a2fd46098b7097eb2fd45b64c13a1062c3a600cb0f0c3e2dc25facb4b10f635fa42cc38308e5213e430809e8d7b1af404fcbf5013d1de683886d2836b2d14a8e8e18813f304c427809f024a308404f886d2a321de42ff884f0009027e3bc85ff109e17b497c8c1316ae30045c08b31168a027c6bf847717162e641a38767273e1c640da477996361de41aa8b99118a1d9c42c48559186017a3bccc13168a300484e92fb18020d4c67388551ea21de2610c347173114b6648852c983f1b4c3944c1d8a9e0cbc0d5809698272c6c61a8f3a980721ac5814c0196363d546538b9897fb1a6c44b4bf580be215c58d4bd18fa63782428cd5700bd213e6098bd110a218044274bd1a0022146051886504722e645e8928b16ae160442887671c292f5e24b814c90a32e64455885106aa2c6a5e8cbd116352f5645587f51932229c2e48c3e97a32e644558f7a978f1f14a264bc380de48e40be830490f729cc5e3887b11164c9c770487b84822f1c0e2886510ce3354a8c8bc31a7221ec11e4bc3978e07144328bc319aa282a5e3c241223229ca5e1c863038a222c5eb4bad819603344c94bab86122792544c7df0a112a1e1a794aa93332c94a5d8b6c892b1254727498f90820b5416b8729001a464a486c90d0615116608084588b832d9c42d8b6888b339345a480eb0b8219fc8f18b0c85ef2c340e1834f16ce2a8411c8b65166e2da417b8adb00122c8c752844f25a60cdc2f38133018e167c2cd8647107e15f42bf85cb17e10cde59b823916ca2c8c2278aa10676070c1a789df169239349568e390b36189c00180c70cfe0a6c74a80eb0ace15b422c92392b62263404642f7961a070c59b830d25660bdc5918ea5089e43d49568b491c9a189c2cd80c7053603ac07e85c1002a19fc2b38e9485ef2c340e18b37009e2f7c2fe91051692393433f86271c060fb48ba889312ba21e41ad894684732c345b182f7175a2d6c5438b5d17562cdc11c8abf06a2512c9c28b5f27c62c8a11cc9992a32211c11c8b6706fe2a845438b5d175a2d6c19b939d15b50bde5d68b5b161a4c9455f8a8916ce2d8c4cc951905a62a845438b5d03e22c341bc8bad16b62fd417b8335018e263c7844bc1918656aa19bc1f105a20cdc1784bb7a6c2159c2b68bc7002926664358a89175a2d6c5439297176e2afc5868999270a398a5dbcb61150e2d745448b671aba2a825d6cb0d17522cdc5d5d11916c52ea6423823916c62ea45a48b67150e2d7458688571c3e3f8a5d4cb0d0c3e2d8a5d2c86b02252a1e5438b0d118a2d8a548c20d0fb23f32547c86b16c12a1e5438b0c9517222c7134a89908e08e2543cb630eda444a541c2e329610666049808f0d81054e0cc815294ff210c2e14a7d837203dc0954a5daa3e29724fad5210e6d10f63b0843c8ea313e43cf875113e929ee1d394a894f3407c6838c1f0ed21fdca774a5d8f8622fc49e8761074e026452e4a778ede5212539c52f16e129c633f86251dc1259602d896494df17c44618c9494db041c8e848d9aa5e2362535c76d00bd29a62fc835317f5130e75284c294a329442714a6799ee0aa2362c6c52a59298e04987fb27b514b6184852c94c302242d64a598126023ca4e452f8a5e2d4a52bc2ff0b6129562d8846b247129464aa8330904712647b64571a8fe208c8a88570949f01a4a75828517c5292e48282b2923f03941a285e1123d291e5ba860516ae4a2c70a80950fea3c52521d525266d28fe3fa94e880cf0f840334a3b81ce4f2a51bc0e7277a01ba519c0eb1eed28be715873a9457332c4d68dd50029289e07181809447218457a4a1f96ae176c5ba41ed83da0e145004a1b93fe27ac3ed89ee942f09e4509c16908b9283e3d280a69417044c43a4a09970647b45c64a07916637624f4c037108927963d587a90551))))) (q (q (q (ReplayFast.packedGroup 6 0x9565af89df04722d945b48aa105a245e4aaa80bf001e16340f682171bf614ec1988937147209547fd84c7084931465ae88651705313e2cd943f019d30fe63894d509712a164d68fcc86530ca45424739a1321d5c3ae820119664f2c292873897a701ac2ed8bd2987b1fb441b40dd8b5216b423280dd00dd30d6a518ff3128d30aea5181d4984f17dc2f98a3f90c62b8c2f0902510ca564456c8add271a219456d8a3f15be478494d4a3f90ca2b6c04a8477147e2b924c1c62d1cb6260c05a4c218c6e55e2064c0c915a6231457240c981923cec56940c995ae013406444179bfa1b3c43a8879082e142c3504bf58fa625c25eac7c30d7e1d84101935097833d845a14bb98ec23f4c3fa9594947328e431b863313ae0aaa51cc9df166e191415549a18f421edc3e18b6102e22d7242ac8550c66191c4ef89e490ab275c42a8b368e5f178c39742439576343c59a4025804a00a412147d783860d141c683cb08362324abe472f89261da46af90a5020e175229ac8b1058a2054ac343db83860f641ed80150ace48bc45887010e061cbc2f985348e5f0f641ed801507e601747c6453590ca0f641ed80150ace22c491787010ff6231c29a8b8b07a22bec4d0800f0a4e2b1433d8e2902fa218c18287d707f21cbc41d49a1967a0f641ed80150ace22c491787030e021fec1e88afb10ca2d7c41c931507e61bbc5c5800f158a26848d549fd858e338245dc2d11df922067518c648dd7136c318860e897f0d0c2b68567203a56c201ad3c10fb2222c00b88bf13fa189c44084bf14722ee40e188af0dd638cc77393f913464f9c13682c7066a0d3c1a486a7083a00d47b38ae107720b4445d4bb9a782005c4fe8a390fb2220425f8bc117720d3c5e193132b352f069e08017111627f451c87d9110212fc313866f27f22ee41a78305018e1664ad0857b0fb62d825dcc88b000a218496e4a3991160e8c1d383931ece19ac96e923d18f127f651c87db2782005c835888b13fa22bcab593f927ce3d9c19e803494734f041d288bf11164f9c51c83a700de22243d087c3280e38448b690ef158928e69e088bf11161f2444483a307263d9c96e923d18f2070c3758fac93fb4f9c9e0888b117e27f43e4888907460e4c7b3823525b927f61d288bf074e01bc44487a10f86501c708916d21de2b1a01ad3c10fb2222c0e186eb13461a9c01a8fad14f61e843e194071c22342201ac1c3278222fc3ed866b1c663b9c1d382c7069e0d2420e8f6715c60ee401a49a38ade4414463d1111c6522ee4458a1b11762cf45af88b717cd22ee3ed8bcb15c522de41f933b0b2e1664214844b175a1c5c3898b848dd74f043ec88b71c661bac88848b78bce17f49e088af0386005c835888b117e286c3ec88b709fa1f242b688891d6253cc380837907264e2c7b3867f25ba39349f382d3067a3c8470482f31e06073c99d94130e2a2eb245bc88b278229ec3d087c3280e3844ab58f6722da4f9a457c1c30cce17cc03a83a5246616b2361ca05041e047225fc8bf2716533c25f45f980422c5c266804d161248b44388b0f05ca0014a8c886b2a66326c505419f8c821b0a010c04d161217e458b8a99033e314458881f110c600820cfc4cd038a08d4a8c8b071d4a21ac2668b13009a2c2458a943b0e1e1f6c5698cd7033e2c2a266cb17099a1dac2f888c31e911336589876b0be22b4c54c8b17099a22ec58848558c7227923b5c04d161117fe5fc8b40886b1674175887c809b10d402693250bfd1bde38493048bff17fc58b464ba37a2d4a2ffc435178201322f6c1b901fa04c22a4c0150ace1aac508453983e2402221ac435009a21549834435809a10d4167c8c7059d10d60268b17156e10d42c68bb9024a2c4c58882390af627f221ac64b00990b3e2ff8f0c84d71d8c2a4404d809a017a08cc137019e103c48340f98056009c2ce404d886a51dc21a88ab059e01343b68c7e809b0464135843510ca08e429c8e110226013407c857b1d650b3e21a82cf209a1bda167c2cf0dee10d458b85ed18a10b3e167843517ea18f443388b72a310b3e37b843510ca08e42bd8bf50c7a2b0c56488ab190e0b3a37bc6f7023209ac21a8865047215ec3b58ad9157a268c6c2476b80be1bdc08c826b10f610d4432823917ea1dac45782990af618f45e68b78915f22bc5948857162522be43282390af622bc42b89fd162122be43282390af62c9c81b8ad48ed72b14a3b8d7f15711bde21a86f700be1db48518b0a8def1bdc135843500be1db48518b128def2fd421a886504720a6421a805f28ee1db48518b068c03437458b453990c610d2135c4350a7209ac21a805f11561fd43b38bd52146229ca46819928e514e63b5834d8c02381402f426b886a14e408c84351f06017c43387f50ece420c93786f682330d3408c843504d6017a428c49b2532176208ccc21086a0d34300885114720de458383d7115e106c08c8c56947310d45fa863d184e28e2428cc210c02214443d84350b1a30ac6139366985710d4432823917ea18f470c4c27869a017c4558fdc9843309c6108434984f10d44558f489843454c58b4ba98bb2007c24f4851886a3f7c29cc8ab00bd10d602f81df061a2fd40e2858d0c7a10d46138767024a08e42bd86850a720014428453997ea07142c6805f03be10d46138767024a08e434288c50696) (ReplayFast.packedGroup 6 0x107429a8b69104a20ac16287a1066e21d431387010cfe52cc7298b5f2aa21f1c5f68757291a54442b043ff87fe2d72263ca1716c11006007892a87ff0f445b38337157e2a840078d5d151e2bd21fcc3d116ce2d8c19b8abf07f215b490b885487f30de41fc87a107a221dc5b343f986f22d8c1e88b6705ee23240cd8337157e1b2c4ef88331072102c1628aa12b0e2da443c800f0c4e2bd4380921710ee19fca5984fd16920fe45ae81f12186411c17c8daf0e52165422e43f99126277c3b7876116462d7c4da8e3b20f632fc240883f0b0a064c13a874a87a32d8c464819b055a0ffc5ae87c31d621dbc3b08b2307a20e9c442856d1072102c162870529662d245af867f0be6393468643d18f8623241e883f887ff066c5b182ad11920ffc20083d10dce20ac20e440187fe2d8c4648337157e231c44487a10f6e2d84384916d15410ffe11c8b65066e2afc1bc839315ea3e2c55042ad91920ab41d3866b0ada1f24380840b10710ab646482ad07a232244158e6887a315b44648eb114f620c442542ad9192231c44490b1191109563cb87990e2a140c29b8a6709c1066e11c8b65066e2afc51c8337157e0ab45b3819b16c6159c04688548337131c5b1819b16d20ab45b3825507724d843d088750c4e472c44942ad83362da412a83b9055a2d8c9b088c7191232e485842ad87720ab480e8adb07a20e9c2b68b6287a32d8c4578b37066e2afc16888c10ade2c8c4d08eb11112189c967876116ba14e4550408d879a02320cdc3d115ea216c19b8abf03362d9a156c56716c5095612a8b63055a0cdc55f8567106220ac00a8eb1079e21545b3425584aa2d8a1fcc8c71f95095612a82ad245e4d545b4425595420b1c1ff83f9080208e45b28337157e277c38187010dde189c83b8b67166e249c0078875017e2bd43d0897b079620cc5ae8adb0ec20952493c3d110ab003c57a433796c6232442a82f7066e2da41288adb154232045af82171906321c91787fd058a249a643c8a728aa1f649a08b6099070ee41e88edf15e932065b188c9066e2da4128885510c61fd40ac83d919020b14917958707f20fcc1ff83030e0229943138fcd00a932065b1833716d205641ec886316c21fd446488550d9620ec3b4876116462d7450bc709142d0f6646485670ada005491c936d07b20b14a374a1796ba35144ef8b610226282c6988a171ad50cde42a833718ff021456d447d9f9e30fa19bc3370fb22ecc57a838d16c622441dc88c9154231fc0dd847c98ff1fcc4d68c7e866f2d8c42a8337124f249c1a04c7f96be37ec5b0492786f248e443b856d0f424d8219bc23916ca0c345b188c913be0b145508c5b190231fc5a48459066e39345ae8c8316be26d48b7892699071d8486b822b1f9932065b18c5b1d4a0b1416388c90ace15b400a806f037645aa63fcb63058a31b6a598a1098b708e45b2830d0011285e6848a1690ab2d9cab58b6280a301bc7198050815f21c44ef8b5b2a3a105a042c593010a20fc7268bcf0202343c1068e9919520ee45b488930cfe176492d84770e962d7a042c593166e021462d80850b260d0c43886272a3a070c3a68b6916c6232425f938f26aa106a042c2f70b262cdc42a8b2312262a8475282e513be0de4042887710f22d6c31386470e9a43d45b48b491c060fb45b180af097e4e3c14b867f187e0b8c4478d7f0f564c7242ac59318fe21546dd8c6c98ff393430c85eb091e2e9a636c593166e215462dd4e30b3121562c988710c4e547401d8b628b270d0c76b859318fe1fa69898a4306f2316a2c9c3431bea0d0c1cf90772472070c07285f31b6216cc2328ea485ef2d8c629859305ee2cdc5868459838617cc03a941e85ef08e45b282f715b60cec55042f7961a164c22c82f70e3b3a9487a42f78b1a39345a4845916462c342c981c318a60bdc5ae871d15ea277c3a68b691c06244c7e783ed16c6232425f8c6d06120b8c15489a7070221e443b862710aa1c0433f8d7f0fd2223a636d0e912ba2d7c33f8761271e2f1c3de445998a6164c5868335247e2d245b181c30b1a00ec22c8627265e0a6a17bcb0d10e216342c98c530e9a2d8c46482f68e3b164c38e8c5291cb0aac472471d84722d94550833b161a1f5c56d459398a60cd411c8b6516b62a8419d8b0d15b631b463f8b370b26219c8d08b691dc21b1c5a4459398da2d74629823916ca2a8419d8adb18fe2cdc19a88712a3a2d6c0428593089e2c8c43a871d08921eb408987af16c6277c57a90b3055222b40e38c931c9a45cc6ce408586f2021263fcb5d161a2d6c4ef937301ca4c4c71893a715ea48e40ed84fd110e2f3c5b48ee11bfa49dc73b895d08ad31b65868b5b18a631b41bc9239010a2cdc62dc0e508d6316a636cc5304722d94550833b15b62c345ad833510e20c1418192d502ea031c1008a43166e0f1c230914518cf367408086191a1e49c476385d88b27165c2cf80c72586164a62dd1990b61315e38391a71285314e11c8b65157e28e619e8aa0926f52cc94a492b90d62bd238fd1cf28fd1c4e1ac8e268a7721845b341c983920b6c18c427ba47e00220e6c165113502be43b827b13be0b0c4838579039a14ec38f859b108a02bc62741cd84f60afc495804303f2073438b920a8a77277c43b827b0e460afc021892b03f207346ed44c791922d8a212c7130729)) (q (ReplayFast.packedGroup 6 0x327c36883b9035e31ba0dbcadb0336021c5a48b5b10c207e2057c0af0b8206dc63f40af836e2b6c0cd808705ca2d6c77181cf16ce164c05741cf810e066c5ad8ee3169238044478b6316be1f643b08a5d0eae393423b8432836f066c0438b4916b606dc5b381cf03f32bd4669908a839f14ec0dbcaa10336021c5a48b5b036e073c0fc822906260b6471342298336021c5ad8b4905ee067c4ef858304522bd41c6887103360d3c9b98305166e547499742298d1a42cc0a988ea83f3066c5ad819f010e2d244ef8e4d11b64dcc57a90b302a60aa20e7c08705b6083c38b81d9108a093c11441b7810e2d2417281e3049207e40e78845036e08a6726937315e907e6158871b13be08a40fc88db12490ac63d5827910ed092616c905915e908a60f1819b16b60bdc0cf89df0b06303c5af81e50f423f4c5b141e58d1a21d443b864304f223aa0dbc2390336021c5a48b5b19a62da45b282d915420c34520884516be39340db8379150d06de43b87a12b2e2d8a0a9c7ab21b1021e0cd8b5b13be08a40438b6302a62c8c0db8b6705ee0ac45b48e2711660b641cb8b5f0e1e1f7c6078aa11b1234bc10b8bcb0fba320c643831d077a19fc05b830911f2145c12481e503b10e5e0cd8b5b21660b6417b8b230f021fd4a74875f16ba1614550820d0e1235ac6a284452b520c7405b85ca856306dc5b38229061a2d8c04382e505620e5ca7487610ff21d7439c8a6518450e5e1148b5f1bf62a82158c19b16b639e40cf878113be2d745058d311ad6190c13c82a91136089635d8bb2836f08e45b2822910c22bd40438aa1067606dc8458d1d1eed06de33f8ea92115054e62d8228810f2d8c1128b67036e2da40cd81530f02021c23b88d316be1fe47e68b5d252e282ca8e85c7154108960a98225079a2bd40db8b69045216d411c8b6515420cec361422582a60ac4366822485630b145b14225874650720dbc88b211608942e48153010e11dc114878116c606dc5b3819b100e3f342c28a0b0882189c2d4951c844b054c9b68b6282a708a4186823916ca0024114847702a606de5af870f1a5e2a820a9cb2309363c8c0db8087069e1e041128b5d02a61c241d1830303c607f45f88b630e4e2cdc45f87a124f90896100912f0606333c91541b7893239b4752834f01ae41920a9cb6723d22d72043c47704520e5c24d84990eaa124c3a98153010e2c8c114830d04563a940cd8b5b069e06dc07f945d02622d742f08b37219205c47ca8b6316ce1e842ab88bf1065054e11c8b65041a0ac411282b715423a9419d856115ea0b6418e80eb069e035c09480c5037a054a2b0c38d06ee03048664397841a11dc2b0422995b619b4106839708ee08a42b0c62116bd08a61a1849b0932089c1149261008236f21cbc78115b60e5c37285610dde2d8a2b0c56110dd1bbe0cd8adb0cda089c18b86191b421fdcacd94e9040d1b965af8adb0202343c65483b923b62da2336cbcf15b5171e3848ead22da11049508abe8b2b24ac16c83bf05ee066c5ad8ea90d22163e8bc87428b0b2d745b081131d591586545819b10b62d9c49a8abf161a216c5b3856111462d2433f83d7189203ac2c98fd9166d15865b187f5140e2c32281c193032e3f621ffc4a51fa50e4e2408309238a1e2a06ec5f3068a2fea032c06501b90cde2b788b11499066e0cd8b0c857720d437288368337066c5b141b1869200ba0cdc19b066e2afc36589df119206c43d0881303562d9c1c9862705761c0485881bb1d0e1f4c4d68b6116ba384443b872716be0c7c405920114260ba42c788448577066c33f82bb16d21ff491742bb9aea066a0d5c813102a23243e48c89074e19b40e0841d0e020aec0d5855300290e4e6d481b183622c8c2b7819b0fb2478c2fe95850cfe223c5b441b1866e2afc0d88b5d07fe2d9c2818b5f0e0e2a840f883930cce2fc459b4393866e2afc0d88b5d154207c41ff8b670ac2232444483790726382457a4561866e314a281c337157e08e45b28a3903361fb45b081b107fe2d9c5ae88c9066e2afc281888906f20e4c57a8f9d1541140e4ef86270cce38cc59b826d089e54246938776898f23247448a7a87ff2d740cd87d90d960ffc5b4888f0a062d7c3f684c68a0722440cb87071aa214cc8d3881687ff066c3fa87ef16be140c5b041b187fe2d840d88b6710b621845b48af50ac22d7c0cd87d9066e2afc11c8b651b4e234c5a484770b0a0ce4ab18ada8b0b179cab185d514662b6a2b0c337157e218457a84a71192066c11c8b650ec21afc52e89ad0e6a2a840f1833d1c120de44448e992a86310a0d8c3ff16c223240cd87d9066e2afc4ef82f70a062d7c3fa876123922da40dd888f0cfe003c47e8af5079e06c438087030c4e21d443c87a906f20e1c155841b0692179c56d85c70a730b448bc45038e1e066c3ec8337157e1b2c0078af51b4e4d043a3847f0e26223c4488401832e0a8440b43ff866e2afc42e83d188022d9a0cdc337157e0f445b3819b08022d821fcc56f0ede20ca0cdc50307fe2d7c0cd8b6307f22a841e88b6711920cdc55f800f15ea14dc5b488a72b0e4f4c373898c8a6f4ae438791a71bf6476c7298197128d0ffe0cd8b6307f20ffc1e88b6711920cdc55f8761239220cc41a856d058e01bc0078af502861dc47e9450387a22d9c0cd8b6311920fe41ff87d30382) (ReplayFast.packedGroup 6 0x2ce40108c8f1e750b3e16780208623013435e40c9864e032458f804d12fd032619380c9069a1dcc18840c9819200849cc805e81930c9c1a380c906960d4c04f804d06aa17ec5a04355864e013459a81c5007e54646698b3886a747f4010434b819200841a591fd0a610d2e1a38125038a00fca8c89bb1dc23aa21a3c021007e54642f4805f1b4a26ec002432780420c9cab9805e864f00844ba8f3a81d30efc085402180422c5a03cc6d903bd008600b809f009a2c2401080e9115601e2074c03f2a320c9c0748004804303a40108327018300fc4844021818248b4010832786a6017c00b8e59013e1dac07484c28623216c298426b90ca01f212dc86900f908c612d8b0a8183005c06041df93b218ac30941a190be01f2010cab7004208c2074c6bd009a2c242f88b171186214c1a98b170d7a54a40d040a3838a4e5c01fc8470622032443580e9007e028c5a78a9f042e566426d40a384d6077c4628861013e013407480a31e762cf2051c0a306220324430809f009a0b44435832710da3e2403e432784d644640ef426b814603a42fc823193f2027a051c26b046203a458980a3038a0c4443580c91532085c63d426b859e08c60ef8017013e013411888c504d63cec55d426b802e027c01f80e910d6219c74b8d39182e078c70881130ee61c9c1e4423183be005c04f804d156e2c246908b0f01d22c4c01f8b0b03be01f4118825b85322c1a118c017013e01345848b0f10d61dcc2fa8e5b20ce044a0efc31101d221ac433843a82df0774a70410b90b610ca01fc03f02de2c44085886b007e017c00b809f022603a4708832682df187c02f410b90d600fc02f8017013e0134074831110ce384406493f9167a362454e403f807e03a4435831102de077c00b88670215077e1a3803f168105be01f86bd0bca01342ff410b813e07140ef882c81831dac04f403f807e007c2318a6914d63ee201fc3111936042c0b7803f03fe4ea412d80c101d20c441188377051e0d2a01fc03f0bbe01bc235804514d61cd201fc16f10da01f4430809f01d20c444338c9b0182177c0348ea311b248840718ea50b5a04540bc86c502660d5401f837703ba09ac3d0834b94d61cda135c0e90bf2396c560416fa1f205ba0d0c4cd156d05be2ef80e917ca17542a78c9b093d03062ef80e902de030406185dd2a2505be0b7886d0342006c0d28be481d30c4413580e90aba1e841a5839b01b61d8c4c8873708d6118c50e85610bbe0fa41bb8585295a20248a385ac8b0b0d2c074855d0f420e6c13587630e6e287418880db1322118c2b083e906ee218462a886d028e16121f4d21507d22f6a2c2c5df034203045f295530dba16b22b0c9f517da2964115439b8aba21ac1cd434b8aba21ac1a5839b8226213a1a5c55d0f4203a413580db0ec6264439b846b08c631041458205242e0e6c4fa834b1c25157629d805f002e027c43a805f002e027c3b3855d04d618b461b8b0e8abb157413540e98c020d44074453b90da01f2135c26b068f0134427426b961209ac6258b4084d709ac42b8b4084d709ac4338347168109ae18880c910da39344358b3f157609ac8e38b3a8a4f2c243148b0e808b149c02243b78a4e14643cf431190da219c188434b82fe0eda188c84f0ac20d2c1888c150a7505be0b781731c2514ee45c853a862314ec186805f10d60c422b0c5850ac221ac03e85958226164a2c2c86b0ac216142ca81c500fa2dc434284088b2b14ec3b68a2481d303a402f45858b0a017a2c9ce5b161d16163b38a250a7515862c285610a75161629d908f0be213342c28bf9159229a429d45858a76423c2668585158629bc5be45858e3621ac29d807d0ac2384484784cd0226071402f8a6f13762b1455c8327157a26bc5de4561a11e54a458b455daa52017a29dc86b10ce218404f81c5009a2cfc584834b241e08345a080e9266114c604f804d1681136e433843288a754645804433838a2e7a1e8c4df09b6264a1e6c2ab1a210e5e6e082b2862747bc51642f7868a3fd496a925e823b089c5188c5d01ad001e63e82d9023a001c2084239907e1c842cd41cf856623d44828c4e801b0034479419b8a0e114a042c2d7072901f65868085157e08e45b3800f1c4e08e45b38085157e066c17b800f15ea222c03e895d0a723b848df8ada80fb066c5ad823916ce0bdc0e78b5f010a2afc1898e8113be2d840cf88fd00b625f415f8941056624c45b182ab05820e5c0c1807d0d2239e40c5889315b61b540c9855d154235747d08b5d095a1d842e28a2b16910e5e124868f06610c4e0428abf04720f4216dc6912762223a158c1f1052d0926138888e847302140cd885b000a288a0e7c1cf16ce218457a81cf16ce021442d819b0009073e0428abf039e2152114c2a1128d07e622a86d6839f219c5b4835910d62d8429b8aa0836f257461a40658bee01920b1c3c51a79021e13e894d12f2265c1c4805702ca058c0e787b0810b021c5b0886310d62da457a81b716be08e45b2808515b6505455041cf8b3e113c29841b7810e2d84431808716c21cfc0db8b67010a2b6c2ca8b68810b06dc0428b66836f021c78240af8156100a043c19b0f0202bc5ae808716ce282c6988d6b2a3a0de40f18a86810f02bc5ae819b010e1c245a48b5b074606dc18b81e316c61c9c45f87a110b622245b48ee10c4e))) (q (q (ReplayFast.packedGroup 6 0xf041e181df026e0da42d1879c83bf0dc43c6824f03bd1dc643084528e9f136c2fcc5f90bd1155e3f087e30f0a184c09c81370971151638d885b0c3d13fe0b684df0c1d0f86241903082db211487082df0db101e618d80790aae343a03cc86710b6218c3d0831b02da0f8403c839d17322d4c13589f3068a257c1968b4101d6037450c8b70873b20141ce94e880f32014049826b26d2044c5c094c111320f8c5c989fb16062d5c3d387a516622dd42c08f590d0201e21f0c31b02da52e41f043e39162561a1f0cbc500290e762a7854324c615120b6c06707c6228444e83e107ae219c42d8863063605b41ce8b1729d21d845eb416d8f4209ac9b4811317021ddc5c989fb16062d5c3d387a5166213fc5ba816d0ace20e41438285268913fe34087090b02211403ccc9305c213fc83d83d100f1155e0338805114621422a2c761239e298a0e2c1af0d96216c566886703890c6e0d78ab685bb1c3c3ee8c2e83f71dc45e841919776303c16e83d10321076638b87151aca35bc37590e1015a1dfa0d7c1af15660c6c56084db138609ac564886310ce2b1c42d8ab51a662b341a58e5b23c230c450590b30f421ea413e88df055624a4acb8ac50e1e303c304824f1cae08640ec87dd03f61be41fa41af84d60c6c5648863158e1fec45983d71582216c566834b1cb630c450587a106f215144168ac50e1e155c33f81ae8aaf0f5c9b68a07002a1f6408480110e9e17620d7c8b307ae1b3c3688557035e4f4c20e8187002a0b1c50380112a22487a2a2cac113862af411e88aa86372b2418d8e99116a0c6c1eb87fb002a0b14a83431b8d7a2b24559831b10ce34ca18dc26b10c62b1c54988b506360ee44268abd0b0221146079021158a1d843fa815924c63b0cac38cd107ba3ee42a28720909b218c56386ad1c0e498c3ec884d15890c6e135886306320c6c5e5820d01d62b143b19021108a15ec2c08abb188e2af23fdc3d71166218c56389c304d6024c3fd888514a6561c33f8abd10b62b0456688ab8b02260c3d48e5a910b1fec503487b8a6215742f286291add21be04b8a8490db04045d38c1d1e5d21a63b48ed2856f2f3c15b8d0e90cb06fc32c86fc90bf15e448c4591803e1642000c2d50001064642181908f83210453f46c78d161b1a250c3cb09411b262bd91e686531d943e04325864a0ca20d9c3450365181630286c88cf3181433c48598c0a21ba33dc6050cf519d630286748037181400d401d8c0a007227ac60509e901f6a13807c8293052403e44f189e201f232dc65b00f9197e32f807c828b051403e465d8cba01f2275c4eb00f91ae635c807c8d531aa403e46a58d4a01f2351c6a300f9196632c807c8caf195c03e46558caa01f2329c65300f91ad635a807c89d313a403e44ef89de01f2410c01f0932426228fc02712c1014e28f8052804b009446a4591868a319a005c00b0b21000600088fe8a37208428d485791c20bca29cc3390a71215600f89f490a7216c6ca44a1869255f20a6c14d0941213e0498e22909721c4a3d47ffa85a027a0dac60503691b7e1c0885882db22c40b645778ed21ffa2a2c5450dbd0fde1fb8dec8ae715cc2bb4847917e55da418c5e1138915662f08558905b228c82a426f8bde09ba375c57b0dd520960138bac8e8b143c3a24815868a3672409c5fd099d202628f8a8c900f22d44ab47ef805223ea3f2c8c11dcd1e6601588f48eff00ac46b41b1a03a06c21b7c8b306dd094645882508efb22d4a07477b868636f23bbc7f72b451dce02e89208ee317dc639476d8eca34b23b5c5f32ad91d9e03692308ec71fd47e6475fa10a177a3aec6af24e51d5685384528e7333cc2ef4721887249d2082c1050bb91c4e77f85e88c4b189403e46ef8902437c83a87e50fce2432372c86b15691b766f084690bee3a8c3e946d7906e20cc16285c280bf43e402f46cd86560d0c0024017802e41aa362c01717811af600b89d08d1b005c4ee466d802e27a201bc017006d198600b8eca8c9f005c327462b802e537230fc0172949180e00b93be8c03005c8c545ff802e48422fdc017243517e600b90ea8beb005c33045f1802e180a2f4c0171559179600b8b728bbf005c4fb45dd802e2c622eac01717210d5e00b83568b93005c57345c7802e232a2e1c017119d170600b8b9c8b0b005c597455d802e2d52298c0171685136e00b8aca899b005c3be44c3802e2e2221dc01716fd103e00b877e87d3005c3bd43c987ea2b421cdc3d3189200121aac68504b50d4e4ae88dc86a321ac229434d8056275c6b789da8323183c30a81911bc90d2e566862d158102d605a8e5a868f160482486108623022418843278b624c04237431194c255d42d742cf8432395c652853d0fd50716432807d014230c457b893515810496207890e819312042e140c190ca01f433f81871bae2d5a051ce110f2e2aa45bd916d158d027e00b8b9680bf0354062404d96ae4be42df403f9c0e294c3fe8014804342ac3cf401780be008401f9109004200fc1a880c9094e0b3c02f8017118a349404f8d9b024a013443d8e4d288900fe02f803f2106008201fc03f024a008488c803f10ca028a01fc311064e1b2c060834715760084826803f2a321b2c11a81c4868f2cf40648e4d166a3bdc68640c18042211c06088e90865030644583270d960302193c311059e) (ReplayFast.packedGroup 6 0x170430f809f0bba00dc22985c902de17543d081450ec247240c185df0b4e0efc1b9836b02ba08944f2414588a6172421983bf0baa476c261410b828a1892074c03708a617242ea86030876068407487a70f4a177c085837306d6057409c82a910b60894219410b8b4e042a301c5dd02de027c22985c90f42216c2198bb310b610cc3ec80170ec23ac22d3c7871765117e38b882485ef1a8c2e940998bba027c17b87a108be02640b785c908b21cec26d85e903c63efc5f942f78be605ba04cc16f0be6117c235816f11920bdc3d080990b4e10cc37381230efa180c00a87310ffa20d2373c8c9058e0b1483b806f245e070437f46039192048c3be8603002a214c20e88a70dce4f4a2d3c5a7098617242ea8dfb0bd1169e23187611fa647243ad90770b4e52b47528a7c8eb747240dd808f11921bfc3828fd519f2207c9298a650eb502660b7809908bd22867c3855c8c031d844d5409988d602642e0923909b6485c232c00f08a5117e0b7861f013e22bc2ee42f782de1e842f782f70c3e199c2d4846514f6177217bc16f03f6027a0eeccb7239e4aaa0e3c57b1b9d05be2ea816f086609ac0e385310af60772127c24f08bd071e0b7843304d6071c17b85810aba10ec433826b0bca216c2e0862d00be180217bc5d503bb0774261870f05ee211202fd2a108c6178495091d90a4619e471481730402017a44ecda1258e3ef22a1c34528ba20520eec1c7087605bc21987a1113a027c3b08fd30ec61fd439a94e91142150c0ee48a1949e544244ec1c7087605bc21987a105ca01e404f839d8ec23f4c3b187f50e6a080494f822b29d20e74a45883703bb12ec7d8416f838e10ec3d081dd113a136c0b782011141228e3b095430e6905be0e381dd113a136c3d0843b02de080c450cfd3013d05be04f81c702de14c40ee889d09b6228445187a10876222c3b087350882230c45c87610e6a332c707885903be231446584930e42310c36b86b900fa1892465d099190a04243bd48c58ec2332c39a85c328fe0abc3909086918710ec3d087610e6a1104451907f034122e66b7855c9147179431e862903421702450c16f0a62179433888a10c7a1dfa450c1c7087607743d0809f0ec21cd4220816f0b2e14c244ec5d505ee05bc11a84530a6219c444e41df9042077c614489d8bca1fec4228783111d1d26230874890a3086419041dd83ba214422946718af614ea0eec5d505ee05bc29884c31ec206840b785310bca17542e087a90986177c685863d10f21b7c8ed416f9116071c21d85e50baa177404f816f08a6077426180171aaa17a4002855d1bf6247c2e441dd8ec224f4229888b0f7a00120b7c671013e17740e3843b11161e8442880db127a1d847e99217105a051c665808d1f62050c0a5c16f029628aa0a1cfd30ec252b40ee949100de050c1bb416fa1321b5c0a5c08f029605bc1bb46d7935a1b5c930414781b624f43b0882d028e1d8439a8fd301b622749d095232131227604987f714ca1d620a3d2171fa61d841e58a5910aa05bc1bb814b028e26b4a4e806f29d2150c52748518baa14ec2618e550bc921368df85c8905b118c39a467190c217740e3843b105a0684338845305ee17544458c0f0b0244f42ae467188a6071c21d867111160012416c4c314ba027a402c53b08a51fee342853a8eff21842e0465d90ce00da17bc2f70bb91646169886708a50bde0e3843b0cba1dfc229803705ee170429885e50c7a0b4c26d834928bd0bde01b845305a6136c1a485310bca0e8c97f831705ee031c10083c708c216442ae81a10ff318a46b2477f8a76218432e85310bbe257c2e0465d9086071c21d85e50baa177c32e87fb0ff24dcc26d82d105aa0b5c2e491bf0d1a21842e087ab0c5a1dfa3fdc65d038e10ec29d87f988a600dc169834909b637d40728a548cbb1fe432e865b0a76114c01b91f905a6136a3fcc843038e10ec3d087f908a600dc169834909b63b5c5fd891f0bee413c2ae868d0b0a027c3b08d0d09851fe631388430baa177c9b984db05a20b5416b85c9237e1a3443085c10f561dfe3bf83d10c1d19d63b086748f3b1a1420b478d88d6295c768477f87de17020e3c71b0c3e071c3b846759bf6130a2facdfb0b9111c635d889086d322fc23841df8b461fe46ea41c78f4217543d287a70e36187c04f81c703be0da22d1c6b90d6a005208ec3451a1e0adc5e781011c5a04722abc8bf07460c5c97f81a1111205f433a806d21e62f3a2a2cbcd1f4616121b4c70906d113fe2bd81a086d32f9c0d041df8baa1c242ee82d309b6210c2ef88bf074622242fa81a10c4e13fa0e3c5450e36187c2ea85310bba218422981df038e0b4c1b441c78e361774298861f0baa15140ef81c706d34c4c26d41c78e36027c30f85dd117e1e842ea854503be2224313853110c2114c0d085f508661e9c3d285df06d2155c2ef886108a60df415982e5117e222471a82c7034217542198709038e068412782098c1221120e3c5d5038e13745ec41c78bbe0aa422985d50e3611cc1b9813b02720c241498209038e0f445ec4369917e1e844448e35058e189c4308453034217d421987a70f4a177c2ab85e903e20bc419a8f450831077e4308453034217d421987a70f4a17942ef83790746136c16981df0fc21e1c1b8836b026e11ca0efc2d308661e9c38485df112e)) (q (ReplayFast.packedGroup 6 0x25b40ff83330e42426232bc861006e195c33385310af61e0432788448cd71cfc2ee83a789861c3c1d38585121e00ea1d3c8bd0e1e19ac1d385e9115e14c40e1890f11121f244158567188a17d2487c8af0a62070c32b87e50af60d241a785c91b0a136a3e4c701121e1c12335c8af0a62070c3e4866b1f5a53cc1b485e709b6114c9cd855c921f19fc2f38d7f0ab9243644987e1054a24261f6894691ff0b0c4c448fb82de23d62ea8585087605c429848f38eca124c84c48e9822634dc2f248e1a46e2dd246cc655055a48e416387bb0aaa108246bc1770fa5235612d85d491a354045db48cf9cb614ea2fbc5f70b51231e2f38884918b179ca59877f1399230e3be853a914f0b8c4cd83090c7a34dc13e80870f6242cc22a91ee910b52cca7d481f8cce17cc2d4846b14f51ff67018e3906611e36449868503411e263198144872341cc0718114871f0e3c1c89072881b0de42068d7110f11dfe2f390a48efb1a143168c2a8eb717dc5fd440994e610220b7c16f013d1d2631a85968e7b007ca79874914f5018e91380628e3f07ec2ed904511391bce2b7876f0e3d12f645e88890bb616f42d4817b2ac63304137856f097a4cb2378c72112d915464d68dd5002a159ca04883689a71d840fd893d105a3f4c1458c4100de0454a918a5926fe0b2400a89ad0ace20da22fc015135a3ce2203c5db0b52074400a89ad013228ac79c911d056e38ba1dac34522650cce3b093c51fa50cae63588ac856b01b4034867a84cb1bc441a416f8022177204cc761145500fe45888a6802302640b780110a6200fc83b82c712060044298816f007e199c30f80990cd2199452184db0b820f2c232403f802214c422f816f1192448a008c45f02de232404c8011007e09943808567203a440a132c1c302dd00fe0b781c302de00fc71982c7013200444648349084105fe464883d1d261bcc3be403f802205bc46480990f42187c01f82b50ec2472480e81bb220500fe008845f02de02643d0803f0b0a1c742ea84c30e1e1574132817f1192281c4b8843320560ab632a865900dd0996464856d0ace1bcc80e841d058e207c0378a070cb240ac219417f8fb2335a01fc45f23c605ba008c45f02de232404c87a102fe0044ad3861f0e3a15bc3b785e3107a102c3814011813205fc2c6845f02de23243d08265055a00443978a2b07aa06ec0848701189238f4614856d06661cf2008c2ad04ca05fc22f816f119202643d08011007e0f4c1f9935c80c7018c00a403f82fe3e9c04c401191920f5c453803f26da214c85d8010855b09940bf816f01321dbc38e426588be05bc3d0861f0386131a0bfc45f02de09942b3938f0f4205bc22f826501220ab404c8885086615740bf82b50986005c1da832b2b4e187a1dac56711923a4c41982c70aa201bc32a85230d2a204c6bf858486571dbc66b8584856b05bc2b388c90f421fdc46388330ec2187a156c5d50c9e1c3c11284c284cb15741328579056909960b7853104ca0e8c91c83a1073e187c332878c84cb14c4132845302de136c156866707690ab626d853104ca114c3d0816f0132117c1b782ad14f60ed2156d01d119215b49608701055a0cac0dd89ac84cb117c0b788c9071e0992195d01d11920ab41d38c11101e15b426382b9080e0caa1dac00f0b810ad604c816f056a219c12883b508a50ad62ae845f013205bc3d084d309b60e8c25f92390c3e4e3c21988c90caa148c34a896d056a30e441982c5101d134e219855d08be02640b7875b08a6485c2b688c90362070c5ef84c30e02161426986548eb70b941dac099203a117c0b788c906b21d6c0e183492a0e4acc1638015076a03f473e81ac8eb723241d3856d0cd63a5222fc16f01321e8422f875b0c3d1df680e841c8eb7068433f88c903860d2474c87e5256652cc00a855d108e0cb4359c0eb1bad19d6464856f0ede32dc41e891b14f5117e0b7809908be1d843b784c30cea0f4c35946758b0a05bc91794b30866157433a801520561a9233ad02b0d51117e04c87a102de23242a9901d08be19d400a86b3858a240a2a9c5670aa620ca33ac4c311921acc35486af29fe10cc2ae83f90c0740ac2c2445f9192472446881bb0352312471e83330e6d0ad63b082b485730b1415c8838856b130c3b780e8844b1d848e44191858a0ad441c40e99a1a161204cc0e9013214ea0a2c5670d4a1c0209ec71508bd0266074877f0baa172404c80e906b214c42bd8113013e1eac3198145086617a411285df13ca244433a85dd02de1e840c891c90306180c2ae86950c22183c09e87892369180e3ae91c886d70f1418441918baa17241ac857b0c66177c0c884c2844b051421985dd013e05bc46480990a62175408988710af603a42e487a102ae0894261870f06d601bc2b681c30c061dbc422858505a2134c26d855d071a263463646038ada130c4648433107a20cc16294ff002a154c2a8955f102616142698a110ab90dae0ab806d058e19ec0e1836a8b4f15bc6df436b91924c7c670935d176e005440c93eb0e0108960ab809f02de1774464811301d21e843b091c9037608944fe806e844b17740b7809f02261e843b091c90376023c4648fd312da32dc53284612abe33e47bc414590ce03a604c816f0baa1e8401b85dd013e03a430f81450c02130c387853117ce09aa0a2c43301d2) (q (ReplayFast.packedGroup 6 0x2e6c5a98b2d20562e1a262c0df06860c5c207954683c3199c06f88c103c2176c2d484c521ca11ac5e98c6514f513160f0891501be230433388611a66176c2d484410b7a031c5be84c5170e48043ff87a11df5131633385db0b52037c46081c30e0a4ad42b984bb098a2eba48ac6672546078240fcb7d1d5a2e3a0f0c91500e7037c40f85f303c201ca48ac1a110c2217428f890b96fa2e3c57f8b5315921c247af451f9eae037a223c57b0b32165c7fd890b088e147a485c57b1ff616641ca83d1122a3c2a45dc15b1ff626ca343d2f3170d062634381890da103d6485833101ea22ea212c711084a211211cc82504720bd2488cb6f15ba2db46048af68a5b1c3c29640df90b6037a213c62905db1a142bd94a30cee0bb42cb860f12ba3ff42138a50824b1fb47e640f3824a03ca31dc53f150516de3838d0b2a12211426883308a4f46044a840df90ba037a176c63b0b6d047659c93f91bb9037e58e81a1162e0bb43e1811d01be2c244aa86290af6165c78c891082b715ec0ad42ed8a4e2c72014c02910161c24a8482ec8f8300ac15b85a285db130442282d70f32166c17692d6801715fc2be82a90b96259c2608bf1001514b642287c1236a2eec54441ef8e121e9c0f7415b8b32056c87045278342260c08e80df12ba2c245878b151622149c3758f5b0d9e528c29649938c523d6c787499192ba15e41f69013108a251c4c4c2e111b907be0f78726930706843428955823a2c3a015cbcf020208349b585d88053349c4aa40278056009c01491d7138525fe3af89c281db03b4184411d823a17724adc95b1091047642e811c84eb0b74387857b090210dc6bf86210d2e09d24bdcd2710163f5c26082a892eb0b5c3cc928d0e51047608e8b1c92c31e84644872502ae1e624a6c1f10af61c2470d82d505ae202c394880f0f31047658b811d10c2068406f8b090af604144b08b13162a253457685cd156d25360d0894d0ede2c1c8158b0b12af179c4ab494d8f8625324b0c8610f86037c35f876117aa15440d08eed16122c5457689610eba2c2a4b0cab712da11040f186950af63c842cd8e090dd60dec09e43659ade189c88b8888823b041408e81a110c22bb45898b1501be2c242bd8b11139e38441e08b0b0fb615ec4e783650cfe4a521e0c7db0d2a0d964228c93112e0f041e1836492af343c1a2886c92ab202c154480f8af618d4a2d45bf96a21a54a0945758f423224393872502ae15d2218c6a5101d047606f8861034216fc082843110c204722dfcb09162a2c4455b8aed0af60b4c70d44318342218406f89cf16122c545888aed16162a6434a85bf06cf0f0c1e087090af6386c16f82e106ce185c870843106ca1e1426f86350b961c9a2dfcb11162e2a6406f8b0915da1a54384857b1c360b8469388970b7e1f6423b8ec9160e113c21b8bf10e92172a353c7d907f21a9a4a6d2cd26a10c66a988a91063118c63188824926b2cfc3848b3a92571a5475449298af656a245ec6a3252913be2f187651179119e2b4846709dd08a60cb8228921f1a8c2e848bd89264232349caff13e62b94a4c82d923021a4c42240b98a120cc405c895519b9220628785111add13be27785288f9311244db472d8e162092337c67f1b011936422928d17e1134e04282f0815f15e483d8fd91ffe324c05740038af2000a25ec6a90029127e2bd8d4088f31a7c962445ba87e193221bc44309be11e421b416185a60df40b082f288730a645ac408585aa02121ccd02b1695037e42d88610732037c9c3440781023cb2141c00508a5037e42d80df162e0a0c20385bd0cce1cbc11984bd01c63222203c5db0cce16a42de8861174e296c0718439093e32242038d3485072c5c430885d01be0e640d082830f8634d41bc84d3141a17740638eed08b62b3c08182f28507068433385f30b52110414145f7959e2d645828b95171a16042e6445bab4a4d321d6cab9157a40ac56242838732218442e8ab716222c5438492d703e208fe54f94fd1eb10786396888081bf216c33383990be608fc58b88bd10c2037c2b78705037e06e46448d350bee0eb470b82830516116c50693eb1072036454081e0847f0e6458b88611a661af4333866f20ae031c0718c891a6a0de411f82f3159d08fe58b86670cde415c0718c891a6a21841cc8e2b06f2031c264885d1a661af43e486bf05e608fa3e4c39910c2199c82b80e3191234d47178f690d7a11bc3e4843915662ad45198cc28cdf2c5c43084c9163a0e640d085f30cce19bc2d687c990c20e6469986bd018e038c6448d3506f20bca337d1bd15790e6642d839887530b842014399921e3fd433792a30f920ea41cc8b1d161629145878241193e3afc1dc8e31068a43ea1b2c2e106ca2f6426f84dd136d192e3258b9a924f3c9c4478685169524464888b0e924309049a6491b8d021a145ac4919964e2d3414c8b788393072430449118d0a4d32487c1750209147628e85728f9731348de8b4a8f933fd41cc87cd08d628bc2d846ed838617cc03a466b80762efca834657832e1bb2199c85b172907fe4218ef882ff1e040b786670a6219ac261817f087607fc3b481710b0907fe3c0817f03fe38cc3e588bd107a0b1c2ee41ff8cce15bc47d417f83fe19ac2618e330f961afc3b08285051605fc2ee41ff8cd6130c71987cb0cce22f432b86bf0ec2) (ReplayFast.packedGroup 6 0x3c0c318415b8466218469981a110ba216c20a815b0ffa37dc1e08b592b5a3c5a0adc23302b6216c0d08861082a0cf46fb44158f9a2e0a19ec6bd10c234cc19e81a110ba216c1e08ab112163c5a1e0cd330d7a21c4342923d10da25fc9d5870925ae1054393433d90ba2dac5518ac112162dba0adc15b034100a6a308028862f409c0f8949685031a3c3f0888e82b7216c18b833d098a037c02888bf04661af448d850717062d644ff8aeb159e2d1c1e082d10c521edc6b788571aca056c5f4844f22fe41c41ac82808a0f141c18b433d867a0c5c028885b0a362d1c1e086290af645cc9f685968a370c5c42d85078466001442e8507084e2cfa283c6bd12fe21c426f8abb16762a7456b893505a250a4507916c89bf1a1444787e112ba3134314857b246e30d4870860f29462eec05684df136d0cf611986bd10b60c5c19e878110e2336c2838b8315d62b3c5588b47171a0b44407849f1afa48243d9450784661af466d885b062e0cf43c088710d0a109c0028abb16762b5c4d494290e4e1ca416884158a0e029a19ec33d07832e0c5ca8acf156225345a3433d81be00d46ee431796d62a8c5608b39129a3c4a119c793067a037c1a1885b0a3e4bfc063831710ba0e8c45f81a104660f043e182031112189c5e18cb70a4625b428d8415291d146e5a58b6d16ee40ac59243c18f26037c19e81a10686147c119886110b64bfc063885d07460f0428d85450aae0ee46268b83172a2d1c37b8b328aaf037c1a18317074622fc8a18419058e43ca2a2cb6b16de2ce437b8b248a3715dc06f43c1898a0f0420a8b590ff22d1a20acddd246e4fe21e0ce1116d6278c5a58af716de2db41e08b7684671e4c19e80df0a3e0c5c11984890db108ce06f8793067a0c5c36c80df06860c5c2ab851b04650cf63c980df082a068419e85450aba228442d8a5d0866130ca8f860291431e4c20a81a1067a15143e188a112da110443d48a1867a06842a284db10c2114c169885d0baa228426146178d8a130a19ec861067a17de18d8df6867b1e4c20a8545067a217406f88610342185c42d8a5d11f217da30bcdc50f2610542a2833d01be22fc3e188610c2e1afc3b0896d03c6216c220891516b22c141b28b46922b48f457987ff15e1185e19e885d10c2068442d8102867b217406f88bf0f8621840d08aa316962bdc560931716de0cf42c08c0f16da297435f896d1672078c22083648a8b218442d8df70c2e1e4c06f84150a8a24362f081388a8b216c42e886103421514081c8f9172a040c5a38f61171923e691e92dd1bb9185e42e80df0f261054430931715ee216c5bb8aa313c606845b7861714ba31e45b6951f164a1c3c60785890b0e43043a392b905ba100c47c84b317f9185e430931703422ce42bd8545181e2db22a2c0df09133a6404c441590c2216c6fb81a110ba122442d85451b8a10545c18b951562040c384894d03e23f0c5a344158a8a068442e885b061a185c20a490b8e1207c47e146179b8a21c491e868515f2272c54b8afd27561c24447916d0fc61f843c287a5189a029c4a38843031e185a244c86103422174186885b0ffa12245c18b59172a040cad647fd96d62dbc5a593172b59122648d800515fa2bcc2c0890d124d056e262815b17062d644ff8b77159e360c5a38ab1160a040c34081f10c520d946b2844f019a032c4b99171120212220adc415000a2bcc0ad8af08a8b217426d843b0c9e1e4c2f281a10ffa037c42e80110bd2242c48a85310c5215ec2a2491581be04047d392711985242e6be84c28ffb1dc40d08f5f0ab9056e34a8629237a528c4ae815b186a31dc3fe486d95c63aa457e47ff8d163e4c81847cf887618ac39243a781be0e9c2ea47cd96d62b7c60c8af88f27014404f478f92322daa3c6cae3181e2b82028c85b00a1135e2f784d680a301445cd4723869e06f4070813289ff118c0a4405180a2037c909851f09fe4bfc06381a1168248dc5b843ab8bc20eaa057ce03015e12ca36cc2b721762f3a28ad01d005d13fe028886115ca2dc457f83bf0f190eae1d58b5289df16d4208cbb303c30efc0034139869221b47d34051973613fc42e8411034221840f0813900a22d045c78b8715fe2b242bd85cc88232e6c06f84ff0a2a04e4277871c827314540f081a110c221745a08ae5171e2bfc2bd82d915560cec42283bf192e3ddc07582d90b6a1b6444b878f0c2e04e409d84108db319fc949451589fe0684430885d03c213145a0872300a22b244f98b53171e2bfc55584dd85a61a547908583101e3c0c37587170a2a0aac36c84dd0f2612cc1b9405181be23041d183170686080c48e81c100a11c8e0f084ff10ba06845a084c510c227cc5728b53171e2bfc391833986721a541df82d11776160c40786eb112e4bbc14688eb0fc20dec4a5472381be2b241d1872329e638cc10193d48e47037c3e787cd1b2113fe42e8b7d0ffe07845a084ff0e451ffe5be8ae5171e07845a081a10af62184ad48afe8e47037c5c78e1b06922612333cdc51591116e4b7884105c253dc201844908b635ba2decabb0af22af228ec7a10e4635cc44444c58af63a2a146c0ef13d908ce7a08ec483c301cc0f080df1182199c14684c5046640747d344c58bb616a428e8cac851b0a340d0885d10c2242a146c1e10342037c33394f3062e0a3409f84c50ae7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37141d395590206127c00783c12ab23a9443590f515de4eac050952a893f00d45c08b31213a542401a8aaf273e270479f8bf120124734869851104fa2092211c3ed187d0ac629c82b115290e9e1d3810319c606821e0c3a304b50e9e01a8b57006a040c1998dc5174200d45c089fb0f022abc9cf8365166227045f88fef019a411c440827d0f650d963f6825b13c23b22199c035159a270c0d0810382063714199811306ca279c8bd83a595f2257c29d4365820637141b28332874725fc4af436586ca0d9a199c035172600d45c089fb155e0ccc4a6954486cf044ca01948717910d96505862700762c546ae8a98820700d4566810314162ae4313803b156d08fe01a8b4502262cec49a916d153908164358af88343257c12d417f8d462ec20adc8ef001e550459f4103806a2b0c566811320423422076c0351635037e01a8ba117062ac46ae8b9480a314ec57c40358f26037c01a83a3020601443e194f31c6601ce1638340806b040c02880730f26040c06f805110ba216c3e18675006a175421983a702fe1afc3b083a5047e548c102403580a2040c06f87c30cea0684430885d01da34cc01a8af10af60f044518365081608fa01ac0df0206014443080ed1a661f0c33a81a110ba216c1b3840b02b600d45548a9d1ec22a9a01ac05101be040c3e1867508162304430885b0386569c71982c7083a4d1c1dc81a110ba00d42f388c707e21b6c2e980eb09962b5c2bd878c8817228c621896c86cf040c06f81c300a221840768d330f8619d40d0885d10b61cf453d8fad0bce13141b2815b0f1a00d419ccaa918122a9a01ac0df0342131442e878d10b60ce44f78b9516a22e1401a88f686731314607833d169e2e344f5833886cb1d842b0423f8206037c02887c314f615b446088890ec24fec41e94b30816131a076c0510206037c3e186751d4a0684460886110ba070c1a490f51d324acc3f284c5002a131c42385530cfe0cb43b080eb01da504c9af8dd705a6303c5a740ed83420eb411f405180a2027c08180ed2ad6037a028c10301da037cab58050867b2d1c56b8dfb167903b6076833d013e037c4578102867b037c08180ed115e0142076c79310ba03b432781a10a62136c2bd8f210ee103b607681a086671c24a84897b1e4103b6076833d066655c219ec0ed2b1d0cce07688830666253411fc31b159d03b611f80ed154a2aa45498a9d0e12545a076c23f061a1af41b28ac316f64ac459d80ed2b1906ae04680150376106a076c9e7020637ec5bc81ab164e2f9c38b8715077e0cf44078f030896325c5028f7705660aa410980ed072906ae2fe81aa86cb218411f830d0d7a34cc1b28b3f158e2bf40f8857b2a123c8424f8f030e5a0bd21b2c30d1a66040c06f81c30d7a0d944a68af11bf60d9c59e436983e21c240f787291c120bd4226837d149601620d5c0df0386230401d856f0ed2268c71981ab20d90d9e0f88e1b098a179caac82f51eee3a944524365957624a455a423f8206037c0e18365154a2aa454a8a93153a1c241a487e500763a9487a8be7047e0b5c2ba836886cb040c06f81c306ca279c5618b7b15be2cec1a4857b0fca00ec75290f5169a1374ac6436590c2040c06f81c311820d9c59f8ac715c62bf46e281f106920b4c3f2803b1d4a2cac87a844f17ce3f9c1b287a117910d9e08180df038623041b383350d7a371495987e515762ad401d857b1572113c3a48e9d089e037c081803b0386230416f82e11d3200542b387010a961c2406f81ef1a4e1ca44b085cb14f6108c657436786ce040a21bc349009d0d9e38480df038623041b381f1129a1ca43938ad715e20d2416987e50a390d9e38480df03862acc55d8ab5069215ec69387e51c3600ec1708ea5157243d42278bf1157a165c21b86350b9508ce34a83672379040e119851f0205141e0f4823a846721740d08507013e141c1198861006e17dc30b80df02060e8c45f87c30d7e22244b688a30402110462188f310f5185e42e85070c9e141c2988233034221842bd866c8a0f216c06f8051117e040c1d186170f862224119886110ba06842838b7715d62d1c5ca8b050af60b646078b8d0d7e1d84451896d0402310c84c88f308ee246c8188b588a0f185c119810310c221740d086310dee1a14754886d1396141a37bc0df00a222fc1d187c31112217428d86bf0ec2080c5e38d908c63037c02888bf07461f0c444862710ba068456e8ae315ae15ec6ee85970fb611044b68ae08c2f08cc430885d0342185c5c18aeb168e2e544948b048c2f185c20a86310d0a3134754886d1fa2272c26f463196722dbc4948af68c2f2b745718adf15ae1a14314857b1bba3bc4a5187e10d7625e44c9410390b6040c43082828bef185c2ea45579ff61e620add183159d040e119805102b6217406f88610206216c52e851b2a3e34cc0d086bd1bee23e44ff8aeb15623c5c5828b8d1666151660785890b0e3a3c20182dd0df22f2a28dcaa315ba2dbc5bb8dfb16d9040e43085f710b6040a1e0cafd181e2bea081c51b078201440ad885d0f8621841198d330342040c4b6844115d62ac45a38b95067a2c1228dc3c110c2068442e82330d0a48f4436897f0a0f137c57843c180a2056c42e87c310c208cc69981a115462b745608b3916de2bdc2bd8c0f16da25b4220833d8af62eec7cd859b0b2e) (ReplayFast.packedGroup 6 0x170416885850c5610ec2f484f30a3a056a175c0350bca170426d8fe30aba0b9e13b8432819b00942988049019909de8df823508a5033601a80cd098617042f284db087617a4383863d216a07c44b9884305aa0b5c05f87990b2d033601a85c10bca18f426d80cd047f218c43384ca82b700d447485c0819b00d421985c10097179431e8a0b22e60d942ae4025806a08fc066815b009203340128dc5009508e68df8af6819b00d4024823917024b645b580cd158508e60248025009602740248025093e012a001c03516ea2e8473c89fb25f2000c5ab404b806a2b345608ab90c7a34dc2278bcd0f5a21e441f857f0afa2fc42cf81650b962a4a012c0250096371455d415b9b8a2b0a025c049004a37141734025804a012459c8b3b094e00d45a28abb1d02322c4eb90c3055624fc15988e7153a50a40258294804b00d402482e7004a2e0496c8b6b019b406c4088af8804b012401282e7013a03b2012c04905ce0094066826b10c6056c0898fb482b700d42bd8b75172618a483c880b101e155c2cb40cd819a0276861815b28a602742a9415b9082210c0ad40cd806a27ec5d08b8b16ea1c1ca848533019a16dc42292090d22062ca5184c1219618fc15440cd806a0b4c168848b160600a68df8ae8804b0124173802504d6218c433857b00520f0401a8e1b172500a601a82d3262e2c0c91b811305d500960148024813b20fc386809c804b0124a2982e7094e0094066917302260ccc24740cda18654241b38317013b1c2c04e8238804b00d4a298b75155e4e7ca848df105e225cca4b949f019a1c2c77886d3004a09dc412402980920b9c24591730051123e69b8aa2805300d44218841004e056c5ba80291725122e01a82d1108621040ad8ba125f22dd45ab84379126380c4c842e7806a2b345608d37006a2b3431e831b159e3fcc43c8ac30f5e1e8c08994a313861b1c55e9173158a14cc4a183092166021a0f9c8c909b9040e16982d1109a114a024c0490876040c26187070a62136c17385850c5610dc0f986bd108a15e42bd88bd0ab907ce01a84c30e0e17042ef848b0afe15f42478bf103d60e5428f81f30aea1914159451f8c8e167a247c0350b82122c2be8e210f5e1eb4a84882489171c1c32644378e0e14c4421864c85cf040c02484c30a62136c21d8437066a1af417391890af215ec2ae85e303a2243c17b848b091e041c00a90d507a61772173c0350a62170416982e72356201221bc049020614c426184db0876147c21b85608aeb15fc3cc859e8ac317748c4857b0d46478a21bc43b09b6147c2ee82d1086e17221c3c3871e6d147e01a855d0af2130c383815b0b8110b64698d4923b60a84284415baa12211486180bf12e901260248b3b006a1b2c4eb8abb02b62d121d2c69f1126064c71d41a1a0f214cc861831f001e1a541f791bd0552250c311835f085a3732024c035009209ac18d886303422e04319811310fa0dfc4338af88343012443181a10226040c18d826b0c660e944078900874b218c18d826b170a2534553434d8c660d344af41a1806a012443181031c2209ac2bd831b01eb3c84ab24049806a06840248b8113ce003c1d240498d96040c0d080f50a3e01243838cdb06ce3714a84404993d62ca42278049107e1c343858fff25a6430c412451f806a1b2c4fd8b31213a2e2c383804889bb070c959893680932fc40f881eb0c9a0124260805711c625e48d940f58206068426e80f51b8a15846e281032a12336c86180bf06662a9c383831f234e0aa44a184c12aaa2114a7e8a99237e2a5207ac03517422e2c01a870713f616d46e29509234e147c422857b0afe134435190c515d2555407a451f806a0b4c1688b0315d246fc58d44dd83423714081851f09b915864ff8b8d0e0e154ea8483668a3f542466d8333154e1c1c1b344dd806a040c5c5870716ae36345d081a1108a48d41f680350e0e27ec557939f12b513562f1856f06c21c1437494b286cf430c05f8451055213044ba8844834300d40818acd13862b3c0d0803515862b145668533063e4ecc4e181131ece282c5f788771122223c3a3864704f21352081c0350206170426d853106ce09ac43188670c66132e0b78dc308a50d9e081853109b60d9caac862b09961af42e482d10bd200d4aac858509b610ec2e084dd09e614762bd825a89e713cc4e088450e1a1c2c28e44dd8876136c0f8864f12e5132e75290f50bb90d9e08185310aba136c1b3862b09961af42e482d10bd200d431585850a6215e421d85c113821374386870b09e6147604e882489e71ebc79f44dd806a161421d85310af217045e68c3b10e61f3a265c0350aba15e42e085dd20c23a942bc88c903860d24959812901fa00542cb86270f110d9e1b381030aba0d9421943678206193c29884db06ce23ea175c2eb10ed0d9e2ae857906ce36142e443678aba15e479084530bba232401d834903620f2c3b98776820700d4081831b10ce0d9c5a284c7801e2bc21b3c1030636219c431826b0af60d9c01a94c11e422c0a1b3c31b10ce0d9c1d3c00f15f10d9e18d83a710c60d9a1e0c00f276a21121d3c8b10fea218c3b485fd0ade13cc41d8833245e0a2466286fa820700d4081823f968a2aec11f800f2a810cce0f89509218602fc8bb949f05521e6460f41038666371408183a72ab2127c00782050666)) (q (ReplayFast.packedGroup 6 0x79601a8061008e0794002954483cb1b2c06980250b1a03b40f7819b90ea43448618877153245dc5094061808e034c0308051806a2e040078050810b096c5c740618582001402380d3010a066c01281ef10ea189c0f2872b0e4e1104420806083cb14ec694419b806a001402380d3273e066c3ea825b2981066e01a8b0313f6096c5c987a5014e00a601a82d100510216160804701a61cfc012858d0696430c0f7887510ee05a40cd802703ca284c1548085133a2a7c0f88d5d052e0a9616d845683cb322c8bb8aa2810b21dc43a81692186284c15482b30d1641ec04281e50e4e1de417a41e59aaa327c15281eb11b607941f685ce833721dc43a81692186009c0cd8a9f03e245dc4b28e44833721dc43a81692186066c3958f3f0e4a07ac1748aa3107e1c2c6458c9f1aaa0fb447582a50b9d066e0b4850d14260acc345896317d2066a1a5c0350582001402380d30e7e4e7c5ab92f9111e2574449834b0faa20fc38483ed18e2101a1a5c03513f6096c5c987a50fc2029c42182d112110b0602380d30582011c17cc53b26f50b0601286530b1a00ec16081ef10ea430c01386cb05f221dc509844d04b62f2217cc8ef04b62caa160c0350ca600ec752939f006a232432981c306ca448c0a28ae90cfe1aa45008ea9002a0de44c68b028563194c1b2429f84a62d4a130c86b15e5094e2c086951e4e31c41f6895d080d08162c086951b1619da023c0d3004a011c5c18205162200d45be8b8113ce1cfc007887515f2189c31686370c722dac43b803b06f20e1459382a904162d3425a88c903862634463420b8b020d9c32b91bc840b00d45c0811302cf003c102404781a6011c01a8ba1156235745ca800f1ab1011e0698025008e059c39f858d10ea18b400790d111de02b454b886b155102b643a863921a218dc86182bf128224cc15482ab03e245b40008297107e1b4caaa8cbd066202b434c9185111d059e01a804701a62e64557939f0faa1cac41f884129821c24386870b1be243f41298035155e082c0b34253806a1434280844d0c1e2cc434a917316ad082e01a837b1805059e01a816513f60afc154893b12a60d7c1c580ad11520dcc448829f04a5011e06980250b1a011c0b3873f004e1ebc3d683ef057e25044998a99000214e41104167806a2c6c023c0d30e7e00942c68167004e011c089800f0562082c110c7af07de1eb415f894105820acc49982ab0f4607c4000823b1402555410788730662182434c8676808f00d4013873f273e2ba41689555008e00145ba80a70d0a1e94287851120a619da023c03515d232f4500816504fa555429c8aaf0e7e011c3d28b930e8621ac9f74167861a034c39f80250b1a009c0b383ef02261ebc3d6800f057e24cc4a0820b000307c414b82c104760004110420b90d62a5a0b3c035004e0c349cf8167041600145ba8685036f06dc626420b806a2abc5cc87a10e7e098418b8b311d4a082c02387a7019a4502105c03506960be417a815d1086082c308434b818e17cc7b7431791921da401d856f20da41da130c03511921e843d2850f0a0a2e4c39487ed107e01243078ea504171a548a04047806a2e642c687b3057e0acc38489410e520a54220804704162cc48e68085014e0da4422420b8ed215bc26b4167806a4e7c5cc80270a22059c0028b751606029c3428ddd189a210c16b895d2ace1a1414087850c45059e01a81670a22189c2c686cb00762cc48e686510416261c13e84d282cf059c0b482f8841723fc32840d381a6082c13080050781098601a8acd158621dc43a89c3004a1634365833304b64082105c035159a07be12d811282b70efc8c0858e81a72adc01a8ac915862a4c0ad8ab3159e270c566873f004a034c43a88770c4e0d2c31b863900762ae418b8abd0bb61094136827924ee07bc66f820b0e562ad4563820d04c211043f6928301b216ca212c6c31135034e01a8ac31526056c5598acf13862b3401281130f461ebc3d680d310f210940028ac10d42122e3428dfc884b00d456487ed0f42270c566873f1192012455c80cd084a0e0c37244258d861a82069c03515922a4c55989c3159a1cfc2c6862710e60d2c31c803b05662ae448280cd01a61b0c435942a878314ec55a415b82b62ada1b3c0cd0d763c9a13bc56f0ed221fa0adc035159e2b340ad8ac11bee233c01a8ba51599056e01a8a9315922b0c566873f004a09dc43a88770c4e00ec752815b06cb23241a481c30be64acc0a285ed00290cce0b487271b2609e422e415b806a2ae40b489c3159a18dc0ad8317819a46f479381ef0fc211cc44d42eb858a005213bc035159223245618acd0e7e1e8408987a30fda012455c8ea502b6033412d423f80fa06b20add0f5157903362c091bd1e4e0fb48d182a5080d01262b78769106500960128049013d012e2bd8424809300945a08049004a37145be804b0091027601a8b988097027401a8025173101265648025804a177401a80250b8214c402485e50c7a136c11f804b004a130c0248433019a1af4186853109b609dc01a85c10bca1a342ae85792052406c449895d1211012e06686bd004a14c4024804b0c560baa025c0350092009421985c1009614c2066c0250bba00d401285c10a6201242f2863d087603342c2815b1c3209aa0adc049004a14c4066862b09b60bac2e480350a62) (ReplayFast.packedGroup 6 0x134e01a88e080bf00d402f44cb806a2162255c0350cf5030601a80c0836b00d40da44a9806a287a24fc035148d123e01a9034845f00d41174083806a020a243c0352271117601a8fc6889b00d44184425806a38da209c0350d910fa601a909c879b00d46c643c1806a553a1d9c03519f90e9e01a94c0817b00d405e438b806a187a1bec03522690dee01a939486e700d49b84369806a4be21afc03514910d2e01a934e864700d49d14317806a385217ac03527c10ba601a947485b700d49f742d5806a4ba2160c03507650a9601a89fa851f00d45c94261806a171a11ec0350b8508ee01a8ae8843b00d42e0421b806a2b3210ac0351689079601a8b8a834300d45ba416b806a2e820b3c0351661058601a8b5682af00d433e4137806a2e0206fc0350fa1034e01a8aae80a300d45814001806a01440008ac31702219c1d34051806a01440008b811706009c06994071c222dec089888f10ea181c3ca40d3806a00045c08167158501460008051158501de11d888e8053194c46480a2800300d40138077000209ac0148b8b16da026e31682f4805300d4012858d00ee0004135831b10c6009c66d80290e0e03d42c08b5716ea219c581809b02ae18bc1be8161026e05ac06391a920ae148c33c409b804a163403b800104d60c6c431802719b60794014c1131cb623bc5b74001804e0004589800100ee009c66d8b1d156e00d458d80291d022c3a014cb0f0e0e07ac62b800f0d22394c0d08b14800300a4000809b01a6003c06f8b04831f39ec10d8a0881bf21ac06f40d3801e1c1c0f5802719b601dc012858d063e469c29982151d02315c159805b05861a440c58e79120a24c44b489771126394c0c9818f047a16d413080d3152e0a3c2c5886b043a044c6529201085e12a4243428f8b0e18b4271861281a7210c0694261804a01dc0138cdb0e0e07ac007831f234e14cc10a8e8118ae1a440c58e791126064c11e8845051e224c1dc853b04c10a3e3168bfe84c33e9c699423d9ca6224c61a86d50c5a0f3471d825b16a10856007858d11de54f457b42098e0e469c18f8ac103d608f455e8dfd18ae07c602d818b074a3c1a04dc077158200040138cdb0052026c859864310222ad204dcac1159e1c1c0f58c570d2239dc4478ab510d6502a000c029004e2e34012858d004e01dc5628b6d041227ac64590c31d020aac4cf893f125e2a9c41f81f11aba000414a916d14020a5c16d809b10e63fca104c02700ee2b145b689eb001e322c74090c315f60aac4cf853b0d0a478431682db0ced029e1f68322809b28f46524029806a2e840138b8b00ee14cc3838acd13f64e7c3ea8005269e531428780a710860b5416b8029006a2e844fd8b57009a0fb4284407780ee009c18d821510c6044c130820884f3189c01d4261801e35f44338a96842b00d41608076841300d44318b851716357455341eb8f5e21dc13c8726832f02b4016c383005902b693b8707234e0c7c4a184730025028e351912280ef08540518077004e00940568b1d171a2ac40f88b9b1afa1e846169177001e2c148618cdb0f021634464853b07de065c1558b59127e176c147829507d22ccc11084ab03a23a9a0cbc1f10e0e27548bb90c30b020fbc42282a9032e267460587ea815b01dc0518215015a003c37a40ad804e0094056800f034321ac57640ada186336c365858d119202b40d08707234e0c7c13087f3054a0fa411087a11d0e21d45f7887702ae11740f582e904120aca130c5db2186060c0dd86af12861bfc1f78652844323243f98833106a159c17541a1801e21ac57d40ad99b602b438391a7001e098466d825b0e0e160442282d7034102b62c68aa703e20a5c12d82210159085605186e5159e009c5628a931592028ca0a8ab3042a2adc01285db03a21fcc152871c8563533c03742a591920a9210ac027158a2b3c5648025157a2adc5499415156608547528ab920560ac210aca93282a0854559423b8cfe452a10ac8c923c64d54335411b90860b841f6850905c60cc4739897709ca100a051c077004e1b2c012858d0236028a108cb8d13aa2baca9382d1042e2f2c6c4819305e208ec66f87dd105d046e0898e1122da26fc4778aa88147044c0138acf158a2b1c5498f6723da223c05182150422480450a887717ba22441ae811a851f135483b86650f760b1c147855519c21fca152c4d5244a0a3e2b7841309a90a268f1803b0cd641dc80e87bb058e4faa0cbc70719ae44844c74077806a009c5c58707155e2b343ea8077006a1e045c58aaf273e30b42878acd180600d44fd82a51e061eca03bc03517161c1c5d091a70a664e8c44788911b12065c4548946808f17bc3b4856f00760c5c83b828f051220ec4d681bb00ed009e0238863006a009c5c080470636044c01a8b8110ce45ec57c40f5806a03d217ac8631415009e17a8047004e09ac43181131cb6219c9ef40278d960bd4023831b004a1634007802711de218c4338afc85eb00d402382c186362abc0f29565054b0df47c541e590ce00d44fd8863172653043ea87a50f4e0b0c483831b155e00942c68b0305a63c84069c0591be101861df8c051125011e01a80611742011c069800f2a71066e0078aec80c301845888061004a011c069873f0b1a07940f7819b10ea21dc3208643070a434454c82a903e2357414b899d0549))) (q (q (ReplayFast.packedGroup 6 0x2ad455e85bd1f9e0fb48748c3f04da054c1568ac700fa06ec354870086c3003c9998afb13962bcc578847b15a20a74464876f0ade1ed403e873703761aa41ea93f505df0ab4380422985de2adc11482ef8b6a0034365800104b609241778ac5156a2ae47b38ac706971c3c3a3847f06950bbe000800d0492096c1778ea521ea0bd21a5c88f112243a41e1881685df096c14ec00f15f62a5c29b8afc849323243518361049219643e9424991921a8c1b085a7058e0ab2014c53b005108e60f2816702c20c8c6d3828e805300a411acab70453066c07640298a7600a4110c45303cf087400784da80530004006802903f6079c0b581e5091e234c2824211801e2c120f3c00d0052194c00081fb1d4a14ec0f389c3158a2af455c8a93026a0d9455941e783f6003c582814384b6003c57d8aef15e64b746d38afc80fb1ed4110400d80fa050c000800d0bba179410e81f90022396a0a1c07d000a201203ec07d161e01f458e807d01da1df4002807d0a762bb203ec07d0342278c0a181e712be2ce20f3c07d000200345bb8143000a07e45b789e303422b0439f80db164a0fbc47e819f037a082c56e8239169506f629c95550d763744184419f93ca0aa431b8874828701f40d08ac1001e14ec57b407d80fa0a940b5821b0286067c10a862905da08d426f419f80fa05ac0a18685000200343b0888f0fb2062c0b08e5d0129062e06d8ea5127a1d8466594e91f62293c03785e1037a038c07d812a828701f4002853b00a101f603e81430efa052e4968b46828714ec0a14147967e1b1c5a8414380fa0014000800d26f237dc4e581f9052e12240f3407d800200343b0893d01b607e403e92170a76396c3d08147105a3f4c665808d1f62050c0a5407d800200340fc800501b61d849bc8a971bee272c5778e8103ce2bf4186819f11fa06dc155893f00fa51a45798bed0492224c4ae820d0316064c8678e830da901f63b080992502077c08486b91c7a174c7dc807d0b4a03120fcc43d143a3f6a0f3c00f15a2079c57e400d83f22c740fc8b0f001a07e4584800501da084457641f9801a000438d81f9171a2d1c0b58b7713fe0f045678ab126f202fc43a887904fa352c2638b95033e303c95c89e505561304258893f256d07e600281f915ee21ac28f41f9800a07e4114834a83f3003400284e500021c6c31e8d3718c60bbc0fc87fb082d07e631e887904fa1b1c631871b1d02131c0fc8b4f237e0daa0fcc63d10f2352c740827d1fe6528c38d81f9053a3d8423442ef8c7a21e469b827d1fe6528c6318005152e506c55a85371d02010c28791ef0b2e167c41f82ef13aa1152272cb3d15e22a7429b8e48898f1e04021850f0ce2165a108cab70c7a21e47f994a318c60d646a58b1310d62c54986870f0fb6395410844ad898e085223dc3ed017e058ca6f8959187d0a7669b863d10f209f47f994a318c602fc6a5836b08d21c3c3ed91db0423303c0f38211128e15f467b829d1a3d11a6631804315c647bc0b18454852f2bc402886c715e50a5623991da801b00342ee800d04e3001422985e5043a21ac00888ce84233a040cf84e483cf3a0414b400d801a2c740068b0f000a0034576886b03ce07941478e550a75079e29d86850c5a223c58a8f671436528c13840a784b62bf2006c001001a029c5c6816b16ee27fc5ac937903ce2e54387819f016a14ea0f3c7b51bc22ccc14c853a814f0034002800103da029c435850c814f0004002800d03da08440538b6d164a0e6429d40a7800207b44358dc9014e2af47b38d54814f029c685846908f614dc39c8e7928a2151c5a840a79d0227ac97b8b29169e2e14553895d1f7623f412482a90556029c0c5819311b624fc36a85c503ce12b414a447b88d214dc5958b51074a1a2c37744699552380454f421180020014234876f1e8e147c0008005001a230c0f6d46913962bec5798a97111e224c4ae8cbf25ba1ed46f08aef074a04d44a3400d800a0034567821b15822b1455a886b158e3d9c0fc870f25bd00362da858d000207b45c6816b16ee27fc558937914ee2ccc740886b172a1c3c16e92b9237e549c575821105a234bc0f38501181e11ec05b800c83db00140f6834b034208a60f280d31a1621ac1478dfb045107b600081ed10d6147428fcb6d16de14dc551451d800207b40fc886b0e361d7c1b58d0b0a2239e40b18309132e14ec72d87751ace395428587b08a232b8c29b8a9486d73a045c28ae1052f23f40cf836b055107e6186853b036f1a1431681b683db272c57d8af7152e3a0429b8d0b15fa1ed46f08aef052e2b4473c816303da0cc4155855b0c8207e214bcafb0a6e2bf43da8de1052e55fc44e4297861a078c14b825b0c5a30d4626450d83ca0da4729828e8a13054c0cf82aa8a0b096c14745019cb618b40c48baa89e7197c32d806e89cb23f41544229a3b6394c1148d4889c7207437e4351a0ee070c376921700de1dac9648a2685070f2c0e186ed06921b8a000c351004a000414184e30875028e32980a289c7163426d85df0d96087447785d486a3000426d821d001e0d42141c0010bca0874141809b04d5137643585d489af1aec748830886d739e4138888f11221a3c1b542838002179426b816f05060004467821c89af21ac141c001050500d601a86d6856b00d415a44d5806a3d720a5c0350295) (ReplayFast.packedGroup 6 0x50c0d680fb0132003411f80a110d60d8211fc143035a02640068001045323242f9828303861bb4752921706a226343e382c711a200520d6c099005200341148173879e01d435781bb1192179c07f8a110dfe06b42b68173095501d635781bb1192176c03a86ff177e3382114c099045246fc43582f484530264110c00d1192179c0e18549058a263498f837923323eb20c1c5db023f0e3c08f9077058e23240e19249131a107400a94b304d1047e2ed838f119234142d68015011a0b1408f4143801a232404c8359005200043b781fb02860a940f28215009e058434a82210f6a01f41fc818301a61f64860912104f222ea110c001009e058434a81fb042a15ec0f282a506460a3c0698c0f1ce6121424188490a06225a0a1c00d000207ec04c8029028602840efc00d03ce0004464835903be3ed43d083f910d653fa0efc1fb11922cd411486950f6a35d41fc414383f601ec050c9eb12be2cf203dc04f0ede01f40fd84a711920d640508fb50f421a9c7938b510a6e2a7a027c76f119201ec0278143242e1014a1241439192478c0e1898d296502861ac82288133088404c80ed01322adc0078aed0133050c04c8029001a000438d80a11386086c5628ab503be2aec3198211157a079c55c90ed10ea028c43c823587020e0c02141e7837623242b781e6842318cca6a91bd20521b7c43c41df958a00040fd8ab920562af42ed81d11566505454940a18132003401480010142003c0f281df02ce40ac3ae816083bf077c007821503ca0a940dd88c90ade079c0b0803b0c4e08443da83f901a61f6447b8d650476031c07e83490535077e0fd800f03ca059c81581df02c1028602880a101e1079e35785e30e0502860288afb0376232400081fb017e1abc2ed86ff0c4e08d204cc22100520034050809903ce05aa111d4150475079e07681e502ce40ac0f381608133028404c862700520034000871b0446270c5678ac5156a2ae443a887901461e8455b838107062b1c02188c90fe643b48158abb157a2a4c83b941512e22acc36d8fbc844702643138029001a088c007862715f603c411ad07710f20b1c1bc88c90386492420e8a9706920ee469983c8842301441698161042a07949f2828e8143003400081fb005202840b58acf160a42845a340a1801a000401480a10436014407681fb042a15ec16981e50ede01f4065cc0f051d028600680990c4e0284562822300022ad44e1876f0c4e01f456380a390ea21e41c190e909ed0286007800115da1dbc03e829c813300a404c80a101460eb456740a38146032c07dc1e502c240ac0b340cb801e02fe57d8af320562bba050c0bf156e02fc07680bf005203ec050800d00024524063871f1a660bca05fc09900520034000871b119202fc4e18acf04362b1455a8ab921d2032c55d90ed1f6a46b41c0838309ee010a065c5db229216a48228d05198211ac27a80cb0e3e4e4205fc0a30132003405f81e783ca01440efcea501a6505487a823a817f003401480bf01f7003c078c9cb12be2bc205fc8c90002176c2d490451a0a11ac00a84f5017d032e3da87f30f3e097ca0b40bf8bb6232405881c307224a7438294ad04ae20643cf829c8133026411a40a3842205aa04cc03b001901ee2f1856f1192441437d81c129661f4c16285a6805314ec014845303ce00a629d81430052003403d8099156e2ad4000836b158e2af410d89c30002028c55d85bd02a653547018fcf07da30fc2398f84813300043b0807e80f70034014807b01da0034014807b033501fe2f380fa80f701ec000809902c20dac028807f042a02fc0b383cd05a60a3c15286cb01a6160c7908fd71e061c5c8d181df0c4e227c22581090b3608ec0658f77140a100c07882130661077e6b28d6f089604f2084c349038623240a28514817f15bc46491e300761aa432c82ad135a2fd203fc0010ca6036c46487610386448c058955d253a05143548fd3093a076c89d407b82120264000836b001e12b467180bf15fa4ccc579880d11fa0aa4211807b00fe1f8c26b8891111e2b441dc867f11921d848f181c30692541c5f6841b058e5444206882b1fa5042600080a38ca623243b0912301621aa48e4409981460144000809904763ddc07585e705ed02663b08ccb0d46026480e81df0376042471e823e81f7423407d82f681470004365817f0d461d8446480a3095a0ea466585b5001e203447e80bf184a2bbc15482ab252a2b44aaa84d70a721aec4a88c91111e14842578441118e33447dc43cb8ca6448a1d4c00106d60a3c0078afc86d71d8421e87b527ae0ffa014c53b00510d8675283590452338c54d853716562d4409a8c690a2203ac0bdc3cb1192070c1a48995256604a420d822d02f636d2139c8c923c6070c01d86a50d520ab43b3801484532a7429b8b3e805300a40a1c16b04222b3a014c2210052003411483610286086c0f2821502ce05841e68051091e43dc7eb8d7f23461a7c02882a521d20cc40698f030555050e365814313862aec5628ab5157a16f455c8fcf21d25354240902907da358c165833105c6108c0e9891712fa0e040c6855f10ee12bc139844307520dc21b0c2290052003411a800106c2086c0f283cd00a20bbc1b2c5cd051d0bbe464876f0ade1ed403e85a703761aa416382ee86c32324000876f0ade0d844e18abb158a)) (q (ReplayFast.packedGroup 6 0xc6a014c62d16710006006831b000200a403a855d013202c42c880a98986218c2ea8f8704d502662ae826b0d1a02643fa94e908ee39c204cc26b10c6035203ac0290132003418d800100ea040c0b080cb03ca1d8c05495968197032c135410380ea0034000810301631d8c30080a98f8e54443fa94e902b21d8405880a9240606b2081c07500520264006831b020609ac2628863024627ac1ed8b85167a2b8431982d1070e06b45948be7001e22dc3d581da835b070c459856f0bfa00ecac2805d0a6a1072091c26b098a048c0198c0f05ae0b444e38ad902fb2b5c56a8275152900ce0e188b30ade17f401d91e32b0a0174358922f00662332091c863167e27bc5a88ae301ea0b448f1867f245e0a4c476410380ea00040148099001a0c6c0818d330246003c57d41238be602c4ac286ed0dce048c0e188b3006610741bc922100de4fd4429803f0db640f207acb8513de2d445718b2b026a2aa203ac0290132003418d886304d6000407a84c500ea058410a823b051e06841688681181e07943fa8d8129d103d6014800d04d6000403a81610b0203d40f280db093d03d6006831b04d600a40b080cb8b02218c065828e80eb00341358863063600a403a88670019032e38780f48053003402c802901320034445831b0cc6218c135800102fa032c10a828f1ec207920bec8b30ec21d8c6648821109e05f2065c00d10c60c6c433802901960264445866304d606b40ec8c591ec22ce20eccb3d20362db20d6c3a315e1032e5b78afd20362cfa014c00d0636219c431826b019600a40c5c5e5043a04ae0b784530c5a0dfc0954187830e498a095c87d043900a606580290002003453b816710c60a3c04c823b10ce0144152888b0636198c13580d30a8a07943fa818a8197003402cc6ad26da1d742a440298002003453b88b300521d84665884f030e389400a4029801a0264445831b0cc6219c431826b001e163457d89cb15fa00a43878e75108a237c4828609152e01642d54099825600341eb88b3000202643fa876124c613eca468e990d810266006826b019604ac262886310ce0c6c04c81e506ca014204cc099027b0dbc1a481c3021e48ba095cd3b00190356261855d0b223e1c2ea40cb801a0c6c69d812b10ce035402882d304d605842c081e510c6032a095c001001a0f5c3fa87610ec6498c06d94e9291a089ca6940d5801a03541eb88b30be61bb4373950681ab003418d8d3b0133218c433826b00eb003c6128af715fa2bcc027c681115500a68bd8e5b15ed0036095800d02d62b3c01480750132131406a8aeb05a22d1c1c3863313fe06b41ac8001009e07e45ca8be70e2e076c3d58446801b035401480750132013c006800103f204f4298801103b1076e3198bbb088e0e1443e41d99f6a087209ec4c500021c6c0ed82a50436058410a823b01a60a3c168869503b2059c5f387150e2e203c37592ef051a468c42f813d08060cc473d8213078a399412382a683b31a5416884a70076189c0ec920a83b725fc1d18abb167e2b5c0dec8fd07de06f40cf40d581aa04ae027809900ea00a458e8001028605847938e5f1ce503668de816081ab0004006804f012323240e183492566035404881b081ab1d844d680150eb253a42b38227092e20cca0887d301aa0a6a04cc0750002013c006812b01b20d5c06d8ea503b606e404c41db927a1d844d685f323d606fc3e98be300de52b41428a4f04ca4a7206cc12b000201d402780d9001906b6000804f005207e426540d98ec2036c2f980b1105a3f4c42a94110aa203640dc927a8257013c0008075005204ac00641a58fa60ac20c1c21f1e4e2ecc579412b82060dac2654099811e036c3b08ea524d617cc3b08be3013206a43b5411f80fa132a03ac001001a013c03a812b023d05f65328be082571abc04787612ab2179c0dc80ff118a175c0548ea503b604ac7e68db502fa138c37f411f80021d8466589ad002a3214a4890bf2006522c0008761023e1f142368fb8823f00043b086f1106d01d63b08ccb00ea023c46340998ec23f4c0fb882680eb1d846658015291626b405882bb0ab1013e02785dd009e130c21980990052003400080750aba047c301817b8ede15bc46484c30866136c01d91e302f60f3c0d2886b0baa05bc00b94ff0e1e20cc02e818282f7478c2fe876f0ade15742c084c300fa18142ea816f0a9e133c220817a83070ddc122879682f708742988633086a1b1208fc029009e01d4006800103f6161421984c320561572081c1fb04d208a203ac04f0986136c04c802900ea040c36284dc80eb000400680990bb601d408f417396262c2c8158b068287273c03dc95f1611013e0278b1d009e2c4c027809906b22a6429b954a809f0264014800d0002232403d8b8d13fe013c5ac85811562050c5998ea5026a2bac6b180eb050605ea0a1c16b0ade1dbc0fd8b470c6635bc22088130cde478a027c099005200340b9807b000200340148099009e2ccc567816b1192060c5a386330af646fc0e18549101e244c7fd859715d62ac44c6844305a20de43f782f080f70264014800d0002050c10d8ac5035a2af48158ab903be01ea0d6c00d02e6088410d4143813200a40068143035a03ec11f8269053b028414e902b13a6257c58f429d93b6257c59a42699d4a06ec46482830dda27f41a8423f8052) (q (ReplayFast.packedGroup 6 0x1c1c22888750c6602da0d6c7a102261fcc41c411799b6002c365831f019e00041a181f315fd033e0cb81ef016f1c1c0f5887510ee48041c18a1308920aa4491832a8017009c005805101da07940b581370342085433981ad04b60c8a005c02719b6002c5898b11163a4b443d78aed00ea2c3a005c00519b6009c0058b8316d64b6420b83551415002e0028cdb004e16d405b8b8d168e2ddc5828ab108ba42d4383845121660b0c0058907108a166417080ce816f336c0138087016e2db459e8d372192109c0f740b7a4ee06b403a819704b631e2043c00515f62bc457b82e915f214cc69b8d0b10f2379c04394a30611009e01380b703ca01440b580d3044602740768045919200042ed8feb03a2011480e83d30d5634149dc81170cca07f499b4045800212fc1a185db1fd6450cad8806d008a045c15c94b2816f336c0aa81c5171a2bac5828b8315623a9c16c8707042e42d45e5818f063a362442283bd0a7a10bc05b882f0616141c1ca41c582aa009c0fc81e10bb6194c2d48441038a2bb20fcc15519b6009c2da81f90426076c55386c315c1084e000820988b22bfa0fcc5db0ca616a422081c504b6474a0f0caed139e2c4c0cb8b1083b7004c0cb8adf03c24c420e2c25b0226384498587251819009e2da8155000e336c0e2802715f62b445828a9715ee2be47fe90b51cf2122c4a141c599b607140ed8b8d15d62ddc6288ab11d4e1c1c16c8c8b216642d46c48bcb055607de29e86f883b7336c0ed8b7903bf2a94a0a8ade83b749dc0ec8b6d15c229d464590b31cee0b648bc868f0971076693b80751546505456e41c58002336c57d8ad1160a2a5c57b8af9216a39e468589430c8621e41bc931315d9001e028816b034208ec16d88911cee001a013c02717062dac60c8ade804f336c0138381070606f45c68aeb16ee1c1c16c8c8b23c2063c42282b3057e18244d282ce837b065c5b6868514e906c68bc898082bf057c72041af95f6272c5688b0515ee2be438381eb234e39e44a186431416122c12d41ada3da22440cdc20d03170ee436640c38c5a1e72046c08d0185055600086d91c6102360008cdb0686096c0898e111416023443b8b7917062dac5bd83830702469c320829481872bec58280a7952e026629b80a6811b00048f48b85172a2dbc0f58074804f21e4316863916da278c5bb80ad16d5001617280018002001458b4025892e5042007c6550f7e119a002c001013e000404e800510ce000457f800f035d0016000809d00020014564401b8d4a158c4dc40059b8a0012009c3c3002500160008ac900022e6c012809903860014013801b00021cfc4f98b5326f61a54061808d15c9030e1a48ca10362128490780eb242e089c7ec94111682125c63a408d837a094a00ecfcf0845006e0008667000205540c58005004e02649bd819b0bce070c06d84b507220e3c752808d110a01a412c808f06ee006c00e80c31361066e1d18b4083170004564800f140505ee7d1871c82ab00048df937a8133000404c809c8257396c43a86331671026604c81af04d60004433800f271218b457b40e398c6275a058cad90d8e2b5a04cc00117362dc43be8024800b0004002809c8123218c343400580022e1c5648aab000a0d644338b9b0a6e4c8202ec69f1ec9011e3ef82dd0a01009600082f8800b003c57f4001800200143a780011dda001600086bd0132001446483350122070c01292b3008e17cc3768ea5026617b407189ad002a01bc2b382c712e21c1402e9248800b00040588005043a136c2f2815504d6218c433812a82ab09c4002c0011b8a2b040e280011b8a2b0410d8005156a230c567409980020264058ceed0bb902660588099000204f435e40b1800202644318867063609ac6e2818a8133026426d80010bf2026400083350d7a066c0aa80b11d4a05ec29884db0bbe0874007895f100905ee46481c3256617cc37685ed0266005407185672a021f4c1d740b180021af419a819b02aa02c404c855d0986136c0fd85310af205ec22981ad0b9a17520d6c76f0bfa00ec0fd81c300fa0bbc07e82b5025a32dc923417b833605540fd8099016205ec13941558336232404c84db043a000435e80250506119204cc0011dda0264567821b01622af456289c303361b2c00086bd061a1c4c0aa81ad0b7a2aec4af90291f9e14ec1f68ab521d20cc463b81d90cfe478c55c8481122631a43c582ab11ba063411b838105c24f3c1b641d981322b3c562819b0162223c8aa82ef1ecd06b600088c90d7a0c340fd8ab9035a032a0aac19b119202c404c8abd159e00940aa81ad8cfe1a541e5415581322b0c0128ac50002066c567821b01622af435e830d01962ae401d81ad0c4e05520d6c8c90511066e058819b0d1a10cc002845310d6005c447419b816202645628abd15823c0456780010d7a0c340cd80cb1571066e567819b15862b0436e8abd04361b1c55d419b8436270c104415996962db45928b6f18f2369a091c36902c20794065816682070e6459240d595e651a457780cb874a1bba058c0010162032c26d85f900021af419a81f2819702c400086bd066a07cc77640b18162136c00086bd05ce1772058c0011dda1af48df8df7013337140004075a16639dc62b4067829a524c033400d96262c2c5698b07026a2a62000c00101da003443380010336) (ReplayFast.packedGroup 6 0x48fc38e411d9cc20ee47d383bf28461a1456e40878186021c005811d03c206c20efcb3d1fa248ea03ec76f03ce01f20d8c0130b6a10444e3895f15ad04762da811d00261df42088adc823b00040d8811d039f46b41bc80b8836304ac3d080010686343c30c86d90fe20fdc18140c38b6a002c06186cb022e06c445e8ae48363002c2da80c30d96045c0038249117a06c456a81cf04b62b8a0e7c7db0695030e06181cf04b649e20edc35f10e9073e000825b05f905de000834300d20e840bb924a8187021c00580070186073c4f58b6d167a29d457090b31cee34dc34782d9176645e418489e5080d073e04380070016030c2da825b21d2146c8598e771a160cc420889c70a122b8a0dec3030001030e061811b032f1f14000806b056e186436c88151d32168c274873b003e365c62186248237000491c92d51485030e000876f0a8502fe00280c2814f00041a18ed714861f4c036846b298629b441684cb09da12543a8901d2285002e0028007014e2bcc0058af129aa02fc7da84b7235902fe579800b15e2535457f805b80022bc45798fcf052e2bdc4e58afb00b62a5c1368537055a2bf41778aef26be04d433f8ad1097e4e3a005c11b02be002c05f415f839a000208dc1ed15fd029e4e5808715e2029c31991ad1f6a15ec13e81bd0a1e165a067c001017348748ea40a7814e2bea043c075000d01de04493ca80eb00041a785e117f5016e00289cb113621dc57d871b008614dc54b400b83f62bfa003c00b01da001c0058b1c800f002c588800b1626002c003870719b607ac02d8aed1616017462b90ad1611016e000800b0e0e07ac66d800700b601d4585805d18ae0e0c43c8627024e2c3a02dc00b15d9007616c85b91089002e005813703ca1c1c003816102d60144152801d042a0f34026c84519261c1c91a82e107da53dc874842d0f92046a00ec00b026e0794383800702c205ac02891a7003a013407d85810d2a46f4422809d04f207fa026c007001604dc0f2816b0e0e469c00e809d0ca6232412d832300ee08e200ec16100a205ac02e81e521d204dc38382a503420da42868e0104b6160473988451926120c05c400b801600745bc8b8303be2be200ec0050016001c00e8b8d13fe2d645828aeb0e0e0b6442281eb0b02013410c88db124a3cc40f78bee803b002c003801d039e007402d800b000e1c1c66d81eb0a66065c043401d80b6002c003801d15f62b845a78b3d08f20b641df920b0e12163a00ec05b0016001c3838cdb03d614cc8d3801d0d96021c0d7805d12860e0c856887902be2b5a043caf315a24ccc578847908f90076299870703d6336c003808700ea007202dc00b000e016c06781cf95f62b844958b4e819f0004003800b00b6033c66d81970411033e00289270f962234a1790e71866033a02dc00100b607363298126835f045c56c405b8016001c0d7805b038b4bdc53a405b800e02ec93b8c330fb6096c03a8b6e8017001c0058b7917062be45a689e700b62cec1088579215a43a4211815304b62dea02dc0070016016c0008b8316f22d348158b27038a1a541a18ed7111e1f649818b7d1d0e232425f897120ee00ea0e2c005169a1a544f38b6b019f18b420b405b800e002c5a68af917062de402d90e920520174171898b038a033c5be41c5877207e2067c0010d9616341a181ef2b6221d443b84fd0706192202dc007169a2e0c5b58d5504b64c0a005c00700162e3402d8001169e0d0c8f4825280b700041a191e904b62e12005c0050016001c3838cdb03d6016c067900f168e324c4228451215a0b840e740cf800e016c5ac8cdb0e0e02dc0138b9a816f00041a191e9172a2ddc64580b504b5016e66d800b0e0e07ac03a831f019d00765a58b392a160072005c30d000e2bfc57d89cb15e62c14383831f03d614cc91a800b004e4ccc00e8af0804f1164000400b95e6272c57b9469193e37f40f88946800f001c02d8b11000e016c58e800700b62c4c005800700b62bb42da8cdb24ee076c03a811715a5001e00580270b6a0794028816b026e001c10a823b0e0e1b2c16c88450af6045a02dc00b0b6a016c36580b716f22e0c57c89e715be076c08bc3bf05b2045c75440b780b61b2c0058027016e2e345a389ff160a2bac38381c505b2044c5cd88450af6063a05bc05b0d96002c01385b5016e27ac59e895f03632bec57083bf05b229d408bd17918fa045a05bc05b0d96002c01385b50e0e0c7c66d8533234e07340cb8213016e4ce434940b78d96336c18f8197036202da109cad71fa20b6429341cd800a1c1c0f58cdb00b6009c57f8af1037a06c443a88770c8e226a0dec005235a07348d541b18226063e00086a31192070c1a785e711b21bfa02dc0050016009c02d8b7917062dac57c8adf26222cec96c90e91cf2342c3ed88a710f1016e005802703622e345a38b7713fe2c145758707219242cc64582d903d6016c154818f108a269c16784c08363002c01381bd15f62db45708b3d24ee18f48598e7919163fcc16c81b0837b002c01385b50e0e30cc29981eb234e021c0de807515ba439c16c8117a302205a005c117001603b40f0809c822f045c5888117163a045c589800b0d960c7c66d80cf15da045e005811703c22df20fcc25b26c9045e0058117170e0786000834303e5045e00083430016045c0f98b9a838b))))) (q (q (q (ReplayFast.packedGroup 6 0x44c135800b10ea18b431b863919b621dc02183810566021c22c804a810f0d6c1ae88450e221624305879b16f61594554404b99b62dac48881c915b9010e0028af9001f07ac44d400b8002218c089826b0686094443a862d16d647a45b74007800e002c0764007810e002c58e800b1626002c00384c915da26f4569400780162c4c007800b0086001c57689cf162a10940514007800e010c007800b162a1f6c6ee80ab03f62c3a021c00f0016001c38d878101762bb44e78b09084a15ec43c887507020e0c0218c211ffa004c874813b06c6012c18540bb800e1ed46f080ab8002003c0058007123e05ca043c00b162d003e0058b1d00162c4c05d800f19ca096c04386cb001e002c0558b15269a40a43ed870f1a92476c34f8b0922420a84171880d1f9e25dc27b84e10f2902ee04386cb0b6a096c055c00b269a2c543878d4923b6469c200408780162c740058b130156021c000825b00164d3433f8d0f179e431408083eb175245a2007c001039a002c58e800b1626003c043c4c923b6021a007c00b001e02aea0687db010f096c58a400f8002247c003400b80160274005816b00a207940698223001607940078007010e02ac0b581e103ba03ea055c21502d6068472a8426810f000422c800b01a605ac02881e50446002c0b5800f03421a1400380a702c2051c2c08316801f002c04e800b02d601440f280d304460004003800b00a2003c04381e5097e07740f888bd02ce290c0b083cd00d1021e0f280d302d6505411d816b03ca096c191828f1122066c6a4400f83ca034c0b581ef047637ec282400b80162e6c043800b160a27fc5c680070e362ac405d8b470af6003c57582d901de23240558b5911ee303c09a87d9172a28a459940ab95622bac10b818315d60b645a3857b00fa303c5ca400f810e002c05d8b470af618cc5c6800715622c144ff871b061a003c0f081dd16b22ccc6b78d650902110c0e98e7118d21a5c05580f28177000400580071562021c5828b8d01762bac16c807508b22d642c089ff16ee23dc4228741012902ee0058b8d000e021c0c880a716ee2d640a3891b0b023434599408780162e6c0058b0513fe2e34003871b1562021c57582d9017603bc0d28b59201e04d46078b3305de2e520d2cab1042e09240c1cea5112a03ac08fc00103860d3c2f3813081df2d1c10b82d913fe2ddc22e83f510f221d41dd83bd07060e0407780430a16143c36785970c764572077c5090c4207dc9a040bb84262e345588aeb042e0b644ff8b7707ea0eec1de889500ea2d6407786891481021e000800b000e2ac45828b8d0e3607bc00788bd03ba12fc0f88b59201e2ccc52180698caa099a007c001168e0d0c4ff845d10f221d41bc8383070247541819431018e078c2cf85990a1e10a441f82a90086093c456400b8016021c05d800f00d22b941df864a80d3003c08f80bb010e002c003806919ca2e1c5a98211168101a600083431dae290c036826f0ae5003e05d800b001e2e1c57294151555003e08f80bb001e070412d800100d20d0c9b183b924d249148a1400f8002001c04380bb023e290c007825b2799003e32a800f0ad2054e9e08c5f1371047e05d811f0efa2dc208fc0870176096c20440bb810e002c003871b0176054c08f84c5034a3394009818303be18cc8568fb5235a165c1c0850f00861f8408e41a5834a06be8778000834b0004002815303ba12fc1a1830d11921f4c52181a50a464e3c33f888f11261f641dc88330e620c1c06391ab04862cf40658b1e834b000452187d319ca004c0a981dd097e1c6ca6181a50b7e06bc3138875014608145a741af898a4e3c294867f09b2223c307863327f1069627e8781034a189c43c823510e9069600084bf06864e3c29484ed0a964074302808f0082457a08fc001000e06440c187d9034a07041d080e70cd2356c2d884630436297c08f41a5800223243e981af08d648e40d2806f04360b1c12e84ca835f00043e994c30e76080c83b806f0b6215b4044852909da132a0c8c00111920d0c25f8ed70fa6290c2358665298616c4294808909ce1cec80e82ff083610640dd82ea82a71f2c49383bf111a06440a981dd098a5344a228c63017d064656e89c7017d054e00083431dae1fa20a3c00106863b5c5e840bb800e021c005814701761b2c0d781910426077c65190ad1c06096c2bc94d500ba03d40fc81530fc630fa109c0011192194c12d82130fa60864a61820108d63b445f59239058e0a4412b821f0ace00543548e0c843f23244b884310df5086610982090fa6086410dc00108d6118c398807684330004329873b0b6228dc044856d09d6144a109c0010ca607041d080e7030216c46ad84fe84132fdc00041f991222ecc239815315c502ee0438147001602ec0e287db0322096c07a4191800200f40a3c001000e051c46484bf03e21f4c5218655271e19fc35286a9111e407400a87d9058a0ae40c882bc83e30004464834300d6070432c95b1028a40720a3c007010e002c0f781dd04b607c467181590d8e18f40a380a3169d04be000834328ba1c8c3e98a430e6a118409741f1966a2ce49fc8d5483bb00041a1876f03b907be00083431dae290c23581ed8cb6345208ec3810552010c061c6df08e1021e2da800b0186004c043811d08222b9208ec00b0186021c08e81e78002) (ReplayFast.packedGroup 6 0x43c2b7800d02fa04fc00380f72ab217f401187a103221f4c3b681bf01c2196443b83790302356c0a440238f4202ac0008e8701c206fc3da87a107ce001c43286590d521a94382882910063b1401140f7800e043c006819d027e1da4aac80f7034a05068e7800081ef000408785fd000e5564006819d027e15bc3b481a5196e25b47e9876d00de110410081c1098a03dc313819a81ef00040df80d70dfa07241648837135a03dc0a0812d05f606020e4c093011e18120e0c8650d521a944d691fb0029069608980ab0323044c58a819110e906762b787690fda30f438c827729160c020afc253161504fe003810f001a05f409f84cb02bd04fe000856f0ed2067461e813f050e0a142ff419d800217bc7f58e868337165c584410b855a1aa40854191963a21dc0b48ce515da0e045858b0900ba15e461f895d0fc6093412a417d8002001c006810f0ade1da42fe8345014a3d0404781b9297203f4716812d0dfa035c313848d0eda3002087c001000e043c135886302fa064409587a1073a044a0c8c191021e218c135800701b616520c8c001001205f60028007021e09ac3b480790b2605e600087f5068632a4503922903523f04761410f801a043ca768179001a043ca768a79000d043e000800d047a001c3b4810f02fa4b443d08191254e25b48e7844128fe4bac25d940d0fb253a20c8c7690fda1c646ea883510660b242b5827f1f2d05f60878179801a08f40038769092645cc95392d10f420abc5d7410f800e1da400080db01ca0d147a08a3081632bac0588adc808300043b483431e821c6444c80a5091a01043bd409180021da41a18f410926000466588ca801b000400385770011002e6728046800f002c58b800700160034403810f04d62bfc5a08ae50af60b6404841738c4e282a09dc0010e9a0022087c00b162e003409a80b9000e00340058807021d04d600085f301ca0d3c0e192be821f09ac5be8b8715fe2b9416c8a2100962d4a006c00b013a002c0068b1681733404000400d8016001c135800d006727cc023400d8002002c01984cd069e0034003826b16e20004a2e8e5b18621e841bc882d078d0286000834f01ca0c1c1018ed71b22413c2359160806700041a7800d0016001c135800919520194075803316e200046188a1906f202e459a40338eb60002006c0a10002001c005826b162e0034025803301e3221c0648ca8801b00041358009110e32a400680c98002039465593a68143336c005800704d6011e4af8b4080671e3c5968b870e0e33fc5a5813515b9003649c812a8017002c0768001001607940038051001a094411d82d90002218c147826b08b200ca006c00b03ca001c02881a1001a059c023816710c60a3c13580a104760b64019807505320582050c00104d632a469d80eb02c2123cad94047834209ac09b81b50532012c0b040339ec20852006c001001232a469d836f01d60664060400b801a001c4318047001600cc07a8b13000e09ac387813b16162c1c2c08481181634347ac80c91ac6067434b89888067002c0198047001a001c431826b02fa03c4050800704d62c54584870f0af64d24422400b8002001c019800d001609ac06e938301dd00ce0008047001a002c003886304d62c4c087817300be08c4019410f84d6019405d80ef99ca01ea05dc001068a38c40ba80e50402121c8e885b108c65042032c001068a09ac02f83de808f0034005800710c61dbc03288b103f602ec0778b13000e09ac262919b008d03be2fe856f116209ac356953717be20240bc84aa817700042fe856f0ede0d143798cb7239e235c8c7842b090e1c12032c00b001a001c431826b162602ec0328b0f161618b472d85810d0228645698b15181e183c18a878526810196000876f068a32dc8e7945d08560de41be91ad1862019459c40bb8002001c135805f0285013e00081dd001100360058007001a0004459834f009e070c1ed810f083e56c491783e30a6a557c40d8734809f218c5c289eb04d62db40278b4f12be01d459e404799ca13140778af280672d2c2c08910801b00040038863001a094422c803300b203d43878ce501750036000834f0016001c431826b001a00240b98bfb00ea309c07a870f02760b64422858113b62d2c0238b2082e7001c431826b01e205cc0c1cc0712bd05ce4eb8b3f15ae2ce458f82d9008f42cc023400d80020d3c13588871a760dbc0ee867f033208b485d924f1c62031c26291ab2889002e0058b13000e218c0058113001a001c13580ab884a21d2006c00710c6002c055814719b605cc006817d8002051c2f988b10d5a4a842e883e5198105ce0038863001602ac0a38e1104d605cc5858581108a4d24000811315f22bf45f78d3103c60de42ff4173800215bc07288b125460a8c08a8d6d23e60fc20a3c00101ca38c40ba828b24a104ee5688af315de04d62c080c881e7000457c91e915f902ae003859504d5021e3168b0e80170004005800710c63844089826b01562bec59e80870af609447598ae08157001c431800b0156384466d80ba81df2b4457e8af125de14b205dc001000e0944431826b0066016426280f5108a1a0c05d82d905c205f205dcad101922bba055c00b000e218c08980a3825609aa005c00710c6002c089826b004e021e72d8b6c809700041a7844c8017000400388631c22)) (q (ReplayFast.packedGroup 6 0x17cc5fd4089800216c42d6873117d501de000800d01121e8403b408980020224082800d16e230c41bc817d020a00345b8813b043605141d585ae82e31ea45c7414581ca000200dcb9b00361df44f1413b800204ec006408980020514082800d000e022403bc87510ee0de4313817d000205c429284630e6601da0b8cd15000105160008105001a001c044887510ee0de4313814502e205f61008a8682e3000410d8d14811300041358b9b0f4205140448201298611ac9e58beb26b22dc4a118ae50d162d4c0308afe811300043d0826b1736086c39d820302be2dc4a11868b16a6022427985b0811300040448a3709d6208a0afc00104d609840bb81ed14850516000813b8e6e1cd4101812b88d63642082c001000e002c006876102e2435c04780130256132c00081050fa60e843b08141055a3a9400a412b8002001c005800d0ec205c486b808f028a00a4095813b0f42071a0a2c001001605c4003800d0ec2435c047814502be21d20a2c001001605c4003800d0ec2435c04780130f421cd4097803508820b5405892eb19ca1eac3d4814510f205f41df8f7717663aa41c18c7d0fc6065425c417d800a2bc425b8af2828b00043b090d7011e004c0a282e882e3001c02c800c820b1d8439a93d90209023e000876111661d8c0bc808e82bf0034005800708ba0ba409783b3140a2a445d94035800204bc3b0873527b2435c66588cb1042102c7d8803509aa1ae431241458f421d8439a93d9020a117451a8873025e0ecc1df8bb305b24c3a09fc1a90ef5018e000834319964a04031412f80020d0c7528761025e145466585f0820b1d8439a81411192089435481bb0216557c037408f8456023c42783d907b9030e00984ca80b3000449e92390ec2050403780e72199004e3b08141087a13e4092400d80160164009826b001a044c43a86390c6e372c43b8b1501860e045838b1115320acc6b58ead03d21114304817d0729030e5768059801a044c005810500b22cb45be8b41089e207a02cc001020a004c135800d0226002c0618251027e016426281450c66104c43e80c706f243320a2cb3f167656a456b413f802609ac006811300162bbc5788af90c6639ba061c1130255008631c92a88027004c58b800d0226004c43a810521e2004c0068105021e4e4c0108381022621d40b480c3027d041e00083430a2a3a642a686a50c4a4bf418240c38d962e6c2da811703ce2b9202ac00106860cbc62485d907aa3f22009c00d0016004c02a807f82262c545838b1102e22c2202ac013001a044c58a8a0b162200043138ead08823452009c105001a044c00580070e7e01546e5802110ee0e0c1c0810700fe030c319863700262c7c59a83670551030e082800b001a0084089887706f2001c02a86271d4a030c00ac00111920d3c1a081c3058a0b1c0a2841b002a069c3548129271e03841fe407f801a002c0108007020a01fa083d3ed1d6901fe02a8ea5022601fc095863321ea06c45a3407f8c4e030c03f86a307f5030e089887707020e0c6e5845d25b242241b987091a120ccc6c982811cee030c1544105801a044c06fc87706f24c4c000404382ea0002010c1131b96282c43b816915fa2be43848d93008500360068b17001a218c58e800d04b600843c080070e7e057a010c25b001a00840a140b395de2bc4a4d8af880430034082800d10c6002c003802101662c72010c0010fda176c25a8feb03a23a1c22f84990622097c0c280208167003412d877d161d003643180b301be001c12d87810019037e43180070166002c20780cd00020d0c7a092811892018c0838801200503363c080070e7e2e6c06f8afe81670644003886304b61e04005873f016613140388253016e2c8460d8b4c80e32d1c9f6807116b102de58f8b47019a2cd2059c0b300020644431845904b61e0400580070e7e066c20a877d1cb618b448d8dfd191627fc5828aeb0f5e1b4416c818912d502ce01381910016001c431825b0f021cfc0cd877d1cb618b448d89ff17062ccc5ac87af1bae145c05b8cc701661b4a0cdcb4b164a03345bb419184b6001c431804b001606443c0819b0af618cc0ce81a317062f3459941a38c6615ec39f80bd15aa2f3456f419d95de2f3457c419b800e1cfc5a38af1017a2b5a0c8c0010096218c12d834303e60606014813b02b715ec07c895e82772d1c3be8b38805318cc01440df817a2b9206dc001069e179c0e19137023d025e0008d0f179e089c04b80d7034502f616c815a80474bc45cd400d8e7e0a7c5cd400b801a2c5c0008023000e003400580db0eca0024002800100f20d0c1eb922923824954135887702560de445a841880470004003800b0012001403c80011952221c135813b019204aa005c0010012001c006800b017a1e8443a863300462d0205ec00100160034003825b0012000406f87650f420d0c7a080bd28da21dc1bc83c682fb0b8470d413f96fa2d0499f8b8f103e386c64982e10f31043e1af8a0a80372e6c05f8b70801700040068007007a008c005810f0226006c8788874821f00043b29503274a1cda00dc001007a001c1a78515001a008c08988750c4e006c1af40f78d6a4312005c007001a3e8c005825a804700041a7851509223a6406d93131c620de41cf90f30c1a4e4a006c007021e003419b80f70f4204fc00680ab0002) (ReplayFast.packedGroup 6 0x16e000803d00b62db45b58add21ce2d2c59289990a6638e429f839280b7000400281c51a16000c01e8cdb00b642cc8748e77061211544a28313067e115c16c83bf2171016e001946915e603545778893061e38ea022c00b00b601140ee809516662e3421c8b76812b1df40818b6c808b336c022891b0c5a396c05f86cf171a2d645c1850b0e0e02d2022cb6b15ee00b4022405b8002002c001833500b62e3404681ef201e11745a3825b01a24b9202dc001001602340f781dd0be23a9438d872304b6290c27e805b02b2023e67290b31cee0254345868f2882023a04acc2b111e18f49fc4091a4ee315a01fc001203a4df43bd90d52821002e001803f1af6022c3be800a81172a8c19d8adc801700fc001804b01c6002c859808b0e3639dc02a868f04b6024443a808f0f524ff45714091946a18f419e8a9c811f21d408e8878811700fc0058cdb01162db45b581d916ed022e000803f007a012c00590b30116015400ec68f0039022e0028cdb171a2e0c22e8aeb27da2d1c38381eb236a167c228839680ab30ac75483b2807f00fc02a80a70052000400183350db2019e6dd830280ab000466d81551a1e257c1dc8b47189a2ce200ec25b003900fe000800b02aa0adc5e781010c321b6407b85a3041a14ac2ec847704b600fc0cb9336808b2db40568b76807f38445da801d822642cc5058877078218f451a8641070239dc4eb80228017000c582875515ee2bec1868a97036e0262003c00108b2070c10a8129018e104a001c00b013a002c00e803f0006001c022805501da018e0008761011e565c86b82010fa61f1451d40558fea53a43b0816104d616040bc8dd5093e22c403383e2807f000c005801d02c2001c04e826b0fea226476484771ce2025433f81a1066e0dec01f401d80160274003800b0006011400e8761199603b4047837b19a2061a00ec0070006002c00e4045801601440038003008a08ec16c826b10c60e9c7ac8161108a03b4135857b00960852022c09d01da00041a183d71952498c91480eb01810076664809c8007002c04e80070006004c265800b000e000c009828f02d6014400e823b05b60b6418c82d9054a0164069821518fa2ecc8bc9181140a3ddc1658331041e245c26885a10f22211200ec0070006002c0b580ed0ec2050402c821500c605843ff81a1055a0422001c00b01da002c09b816b00a2001c39f8045042a000c0b3801d036a15ec02a823b05b2386c05e4055826e0a9439f81e702c2034c1198252803b04dc10a83e902d61cfc02a86cb011608ec08b80bd0e120072045c00111920d0c08488d90c4e1954117859f2472361a02ac21502ce05ac0d08e7700c20154277823a80c3068409b816b054a05841b480af193d0156080800c8007002c0228215026e05ac02880070006015403082db029e0362030c215054a0104397828f02c208cc06940558af604dc0d086850c520bb4626870903fe2112001c215026e05ac15280030d96096c0bf828f074e05841e6920b05be380c02e845b09663e141984003842a04dc0b581a11cee015411d84ef000501560d0816b061a01041d3809102c20da421b40458002002c0b5805100ee011402a8459000205ac09b889306d2096c1478ead08824a82022cc4d237a06840b084a9008a018411d407780020ee403b82da80ab000422c800b02d60144003873f034239dc02a823b05b60b645d980bd1eee31f48bc87871826168202ac001001605ac0d0805502c2327c1dc8077a2860324624405580020d0c2264023855211cc238400d8736168c02a400b8116001c03b826b0046003406280ab0002001c0068077018a1fd4a7487610282008c005893d00de039c06688b120ee04542d884630299033603b826b0046164a062c00500021e8403c839d11622ee203bc08b000e003400984cb001a002c03b80070026008c06680db10ee0de40628ad3163a54c43ec8fcd041a054457640c58002031496a87d2818b00043b090d712da4f6406240db80464b42066c001001a002c03b80070ec2435c009814100461e844b693d9018603142648b1d12da1d8444887d921323f343909157045503163b08141055a3f4c4b685510d52042c312806f08c21352061c23d251215c203bc08b00ee0034061800680ef01dc045c023162d01de0008007001a002c3b08141002624f403780e70cbe16c423180770402356c35b8fd280ef0524062950f0c4a5234a7781a92939008e03b8105021a008a036c1c30d46179c06d86fd0a821892011c077020a00cc083810500ee01b443b887502d2033457f8381173627cc5c78b410116008c57294230c8a1f840ca84d7055101b60838105000e01b4365873f17362bfc572942317660b6408b8e39003a1a7473d8783080d033608381050199041e082800d000e01b403b812104b605c443b887506f2189c0008343060608041018515020e36441e3873109d2519a0b8c10500ee01b40038b9b02e22bfc4f98b8f16821eac85682a9055600041a1817b0a2a2d4c295805d096611c2090c001039e2d02036c077020a01b4086c03304d501b6036810517362dc457f8ae519a639dc208406d820a0034003807703b600041a1851501263a641308177148601b45cd8b7115fe40ec73b837910e607548ea830324961a2c100810d0242072c5a94077801a01dc09dc001069e))) (q (q (ReplayFast.packedGroup 6 0x336c02e8b8701222df2009c6332349002e12d810e800f000c0038ba30002002c0018335003a070c00987610282517401287f7135a00b42b687c5178e25b49c784610352035c14d402d8002070cad8806f0222038414d40258ec22324012856d0f8a20ca012c0010ec21ef2009c0010026001c001803d003a11640e188c91d4a35ec0228335005a014a00ec007000635ec022800b0eaa004c045801d011635ec02280b106763a6a00ec05900061df412d808301bd004e000800700060cd46bd803d1d4a004c46481c30bce023a009c001000e00f4005801d0ec2050403a80131b221f142658034803b000c003808b008a35ec3aa800d00aa1df400e400d8002000c19a844c800f00040058003066a001c028800d0ec20504a2e80611d4a0094017886f064a06e40d9829b0fa601bc06b846112d90096000876128ba1fdc1f594e9004a0cb2030c0010ec251742b785fd014a1db40dc80fd01ae04b2006c003000e002c0068051028e03b458e8061005a096c03f406180020cd43b485fd113202947a0802f037203f41dc812d01ae12346f5875680a300040058003000e0cd40068b1d00a21d840a091c100c23a9406187d311ae1ccc070813322c217c2030c335113200bc1dc824111250146000800d0006001c19a800b01da2c2c58e805101ca05d47188a310582121c00f822710d211bc68a4051961e1b1c584400d8002001c0058003066a3e9415b83eb1c5a040462e8096800f0004005800d119212fc0038761028206bc03787d3178e20cc9c787f7027e26b2003c0510016000c19a800d03e6001c0b5857700e201ca003c0510016000c19a800d03e615dc039802d000208542bb83e900060cd40f9816100e6131428a87f701263a9425f80070b3635bc0638627271e3f046b093a680b7186c003402d80161cfc0598ce5005a257c59a8b1f167602dc1059277033d01460008459001b002c001800d00a205ac5bb857700b604bc6c7405b800205d41bc923910ee30c449e825b01050146005805b00a20774097405180b6002c006807700a208542bb806102cd01de02d800b001a000c19a857719ca01ec03b8893000215dc75285f10e4614543fb8e9901024d2c6cb8a710133096c0b9408180021c8c74c8515274e000433f80d725fa125c278925902ae29c203bc00100060cd428a83b9228631241138077282101ee4af80bf167101de24b852b00060cd4278843f08ea096c27e80f30dbe212a02dc0010016000c19a8ed700b624f4521405b80160034001805b06d201dc449405b80020cd476b85151d3203940ba8e31274e0de42dd822726960cbc1d8808310ed0036005890d00b605ac4ff8b05168e04044af800c80b7002c0018335006300047d28e99179e04041dc88930cfe496a005c00300162e8c0058031163a016c585814701da000c5899029194601ec365830d15da2c2454c90e900ba257c2bc8fcf01020b2c198893b122e0264583848118d2244c3c588dd031a0aac11b82e107021d2c43b81d706e10266000876f0ade17f465b825b239e4d34037867f10c901ee5898ca320522bb45888b0924ee43a402e831f1f9e12e202dc957000100c600580ed00162c74018805b1616328c589940d0fb62c5403d825a80b702ec000800302ea38c424382c101ca0cd4518801f064d00c60008815056e343c00f83eb1c5a00c200cc7f31d0e20e2005c00b00060064022c23b0676034a00cc00b03ca000c19a80510032059c0b5804503ce01cc8158160808b0004186800b03ca000c19a8051003205ac0d08123179e343c10683b91a923134282401980020794152803d03ba04dc383801908b209ec8f1803b00e608540b083cd0cfe189c1f08005108a359487082e105be046200cc00103ca04dc383803d061a05ac0d08019042a19cc3e08d0b02c20da44c88c9e8033000401e816b02aa4c4c7188369073e43cc0c5889280170004001800b00b6026400c8d7b007a116414e40198002002c25f830d0132016c4648003066a11640e18019008a06bc3e98a43053a2e345ac8b33168e029c291873b019e0bfc14d80eb18d1029e380867f1afd0116038834d167a2cd458f869501950066000809900b6002c22c84c503862324001833517be013c01d867f0c4e00645c689ff160a2d645c18b470e0e0f8402280a709fa21f41c0816c814f00040e184ab01c21acc14d40458076189c0e188c917be19fc3d787ad02d9006600084590076013c0e188c917be19fc00180a7008a000422c82b511920cd40e187a1010602ac28c80ad08360f543f980190f3d02b600083f3111e1f643cf84f9228502ae0008459056a2f0a053cdad12050266000800b1192000c19a80991af600f40e18ea500a70054924841f24720ee4029856d1a2e224a00ac001058a0b1c04a82ad002a4f249c740998016000c19a8073800212fc46481c3256602543808655055a48e403940958d4a12f202dc00100162324001833500b635ec01e85e703863a94047c13101fe15241628421083e48e41dc80531f59016e0f3800a808b336c43a8fb50c722bc459d80ad1679002e0008003001601146bd803d012a002c022805b0e36000c0458d7b0eaa39dc85981c521d2342c22a8313066a026412d808e813300040728307040613cc0008089060a0e84104405b800635ec0e2875500b6336c19d81d915bd) (ReplayFast.packedGroup 6 0x2421d802904b600e42ea402b8006177a004c0030439001e02380530056089c10340038006002458b40038006219c0034001897e000202dc7d70001001600288f080af2f0c000405594860002029c91f000101461a08000809f0ca4000404d87ee0002023ce310001011606b8000807b435c0004039a3d2000201ad373000100ce9d38000806348e4000402f9b220002015cbcf000100a61a1800080470e840004021860e000200ec38d0001003e1cf8000801b0d3c0004007800e00240764007800e002458e4007801e0024003800d003a050c0008761239e0394928401d8002003c0068761239e001c010800901861e8400e8874801b001c0108003001e00240068023005600a443580f5269a1a54370402b8012050a014c0010bce0394950839108d61872011c001001a001c0108003001e0d1406e829d0db20dd47d2400d8002001c001800f0012003402f886b1241008600780b9000e052c003800f001202e40778009001e000c01080070172129caac8b09001200147da91ad04fa15ec31980f900060d645698b13004623c40b18ffd00ae1a6c198894f071100860008cb70769003e00480ed001e000c003881100121092007c0010042000c00781268047001413e800306b22c245898ad3113615ec0b18ffd11e205940ae869b0b3a18543a283308043001c0018811003b0024043400f8c4e2042006c0290012056c58440098006219c006809d000200340b5800326e60854004834f22660e3418289c901ae118406387c5009e25b400384d30386232420d898d079e152407d400d80020d3c001838d060a031c9b9800d000e46ac5a0400d800200241a7800322660e3418289c901ae118406393730f8a013c4b68007001a070c464856d131a106c0d583cf09ce1524294829d0c4e523a006c00d2356275a004c009013a0004004800326e600cc00340098002000c9b9834f071a219c004816b026e003c752801d038623241a0898d08360f3c2a4816100b6005200ec167036a001a007c00100064dcc10a886702d60d6401e830d237e15dc3eb816106d207948148fd9111e224c0c987e7128d0026000800310ce4dcc1a7838d00123a9400781c311920d044c6841b07720f3c2a48ce5002a01c44af91bd1669003e0c08006801b257c03d8b4680130004001886726e600f42bb87d710d6001466d800306b2044c5058e1110ee4b646c98169001d001e29d8003800e000c004801d066a00345d18021161609ac0768b091946257a010c3df000100760028001000600240768ba3001a001c05d817500f2394200dc6330af6008443e884507020b8416f836307a23182006c00300120034584800710c6020c0768fb504d50036001800710c6020c0048ba301da09ac0a3859280130004003826b00060024006804519521d3403280eb00350036001801d00460034003818304d5008e003802304d6007401940238002001c3a6800900ca09ac00e8029110e000c19a81dd025e0dbc0cc90bb00cd00760008009000e09ac001833501ca02e45fd813b00ea493c00e8755147e0cec54f85811556218c0318338803b000403a80b901ca32a4443811b0142504423580890a3210fc3a9822d0126128a004c001000e09ac0018009008a32a43a680eb0202006e0d08a1902c1002600080030012001c00d874d001a09ac43180831f69006e00380090006218c04180a3000d002600080070026002409a80070026000c135809b0115004e0788000801711340004007800e2c5c00380030016392a006d3f11539002e003809d0016046c035800d000e000c19a80130a2a3a6400d81c3003a048432a86a509d2189200ed2fd1a360a6a00dc003066a004c0068007173600c400d4013800e2e6c005811b002600340f380350ad2001c4f98b4112be096c32a81528027002c006800700060cd45cd801300372d045b886c716a5004e0008fa5179e040430c88150a860ee400d85fa8017000400586cb000e0034001801d0eaa011401e8013223e0132009c001000e007401e840f1d4a000c02283350026002c0e1800d0bce1dfc16680330002179c036890f055a126c0fe8ecf118d00760038b9b000e027400581e7000e00346728047001a002c0f380070026000c19a85150a5600745a0800d000e339457f8b2d16fa4cfc5a990ad25a649dc1f680230109007604981c30bfa158c04a80990df9004e000800b0d960034003800315fe2d0400e8b5303ce09ec0228ae5165a0cec009401d9682328c5cd8579003a04dc01781e4803b42b400e400b801600340038b9b16e22d4c5a086c70139002e00680071736000c015804501161df4005402b800e00e42078b9b00060cd47d283b91126224433f87d9005649c43ab402b8002001c5c3802b16f900e600080071736000c19a803d1f4a040430c83b9003732e497a400d800e02740008003066a001c01c8ea500a200340728307040601d45cd801b00aa0004095815e80a300040e190c6801b001c04e8001000e000c19a8039001a2e6c20780e500a2014c02ac755011614bc75b405380023d049d34051801a001c00d8b9b16e22bfc5a9808d19a62b9201cc039000101366728b2d16fa2d0422792d324ee42b4472401399b62e1c5cd800500263aa41df90ad21d22df44a88707063e065442881f4806b001c090825b27b900be383804c803b)) (q (ReplayFast.packedGroup 5 0x340a280010086011c0198e99001e43cc0098007250e0cbc219855d08ee495a000c0030bba000c000801b027a19740018001002e02a42ae401b8006000443185d504d6005c00d8867000615742c084c30e1e19b200dc003002e0004135855d0b021a3400d84c303ba03a200dc0030986000443185d50e1e007c298886700060024015816f0baa09ac00d8452803f000c00080170986218c2ea870f003e219c010c00304d615742c0866c803f004c00040178012000c000886302de09ac00b8fb50a61005e00088670095000600185dd000600242198001003e05bc72d85e5098617542f48021002d007e43580178006177400180290002007c21984c3007e157400b85f7006e077430140178006000401f801f0052130c00184330072005a01fc0030012000401485310af6130c01f85d502de1c3c72d85e503c219b201fc003003e17a42298433098600fc0f0807d0b923a9410b811f01d60c8201fc02b0012000c2198001017e179201cc003001214c4319876f1e8e110483f40298006177400480030002007c21984c3005200e42ae816f1cb617940fd86028073000c00f87b51bc2000421984c30052005e00186030ab9000629d80030bba000c00b84c304b61754219816f08a600e42f2800127ee1722000c003007e15742988579003e130c0f881dd000201540348584802f000c219825b002e007c22981ef1766172201fc0030bba000c01485e90866130c12d85d502de00e42f288bd0be900e600180091a6e14c2014c075003f000c2ee80030866130c029801f10d6175400185e90043016c2fa401f8006014c01c84c308761c1c219845300ba14c42bd805f0aba1a546bf8585004219b42b788c92aa20ad400f4021800600ac00484c3087614c42bd86330e0e10cc2ea816f002e092a00fc01f1d321fca00fc029003e1ee402b401f919200a40e192b301560edc13184a509f2007c01f8021037a0134a00405f800600e402e85310af6014c261843b0e0e079c336405d804e014e0048003007210ec2f2862d00a621ac00180090072179431684330d0a130c229805d0a621984754805f0b0a01842ae902920260d1c73b835280c317ac09c405f80063d6c21d405d800610cc01c85e50d0a198400180090bca010c1bc8c3080a7000c0048de70ba900e629d800300a614c401c84c308761c1c219805d0b9200dc2f4805f2416157202fc0030986063c6fd85d480bb00e4014807280a7009c01cc53b00061794261843308a600e42e480530a620024001843b0e0e11440b18e771a160c240018009005610ec85692770551014e00180390b92114c2f284330096334c2ae40398006) (q (ReplayFast.packedGroup 4 0x1c0423081a9008a0a6a005c005009e0002004c0030012001c29885e500163ed40018001000a1d840a08011087a2524092400b80060024003853104b605bc69b4005800617740048003000e14c40058633002a000c00b864f000a15bc000800b00261574464800f000e14c4006803b056a39fc9058cc5006e1ddc00e81aa802f001446480010fda01243dd876919d600ba002c003001217940028e5b0015004e0048003000e14c400586330002004c0a780158c5641fa009c003001610ec00385310bca004c7ad85848027002400185e5000e14c421d800122e643242ea400580060024003800107161fb43d0800511920124315853113e2002a002c003001200ac007838b10c610cc2e480070a62002c319857b0bca1a14002400f800617740048003001e001c2988fb50015003e0048003000e00041c580410c5614c400586331172000c0038001071601042c2843b0a62002c0f08f5b0bc9002e00185dd0012000c00588c9000e003c752801500a2008c018856d0caa4e3c35481ad003223d2007c00d0ade478c01d8e7f0129002e0048003000e179421d853121922352003c0030bba000402c80030bba000c01a800d000e003c431800b0c9e0082007c003000e172401a845308660efc013800f0d1a224a007c0350095001e00180270bca) (ReplayFast.packedGroup 1 0x4001809e8003000c2ee8007000200143b0800b007a00244648001000a1d840a0800d038600943fb89ad005a1f145e3856d12da))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h64 h76 h84 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2844,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z880,Z3938,Z880,Z880⟩,Z1622,(R u76 Z2269 76)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 Z3192 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1089 70),Z4006,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1754,Z2383⟩,⟨⟨(R u76 Z510 76),Z3412,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R Z1316 u89 89),Z4087,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1912 6),Z2485⟩,⟨⟨Z682,Z3703,Z682,Z682⟩,⟨Z1490,Z4151,Z1490,Z1490⟩,(R u57 Z2076 57),Z2700⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z3956,Z924,Z924⟩,Z1639,(R u125 Z2318 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u125 Z3252 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),(R Z4039 u84 84),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1796,Z2404⟩,⟨⟨(R u76 Z566 76),Z3473,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4103,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R u70 Z1947 70),Z2551⟩,⟨⟨(R u71 Z723 71),Z3821,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1519,Z4167,Z1519,Z1519⟩,Z2154,Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z976 u52 52) u148 148),(R Z3972 u56 56),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1693,Z2343⟩,⟨⟨(R u65 Z399 65),Z3306,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4055,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1835,Z2430⟩,⟨⟨Z607,Z3550,Z607,Z607⟩,⟨(R (R Z1400 u12 12) u32 32),(R Z4119 u56 56),(R (R Z1400 u12 12) u32 32),(R (R Z1400 u12 12) u32 32)⟩,(R u71 Z1988 71),Z2606⟩,⟨⟨Z781,(R Z3906 u84 84),Z781,Z781⟩,Z1549,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2786⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u125 (R u121 Z3138 121) 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1048,(R Z3990 u32 32),Z1048,Z1048⟩,Z1725,Z2363⟩,⟨⟨(R u76 Z459 76),Z3328,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1235 57),Z4071,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1874 u5 5),Z2467⟩,⟨⟨(R u6 Z644 6),Z3633,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1433,Z4135,Z1433,Z1433⟩,Z2040,Z2674⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3922,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1578,(R u76 Z2253 76),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2853,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z895 u84 84),Z3942,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1626,Z2280⟩,⟨⟨(R u71 Z308 71),(R Z3210 u122 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1099 70),Z4010,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1769,Z2387⟩,⟨⟨Z519,Z3422,Z519,Z519⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4091 u32 32),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1920 6),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z694 7),Z3746,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1502 u32 32),Z4155,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R u57 Z2083 57),Z2706⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2900,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z3960,Z942,Z942⟩,(R u1 Z1649 1),Z2330⟩,⟨⟨Z368,Z3292,Z368,Z368⟩,⟨(R u71 Z1139 71),(R Z4043 u84 84),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1800,Z2412⟩,⟨⟨(R u76 Z574 76),Z3491,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1365,Z4107,Z1365,Z1365⟩,Z1952,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z730 71),Z3854,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,(R (R Z2164 u105 105) u122 122),Z2761⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3095,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1009,Z3976,Z1009,Z1009⟩,Z1701,Z2351⟩,⟨⟨Z428,Z3310,Z428,Z428⟩,⟨(R Z1210 u84 84),(R Z4059 u56 56),(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1841,Z2434⟩,⟨⟨Z613,Z3583,Z613,Z613⟩,⟨(R u76 Z1407 76),Z4123,(R u76 Z1407 76),(R u76 Z1407 76)⟩,(R u71 Z1997 71),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z795 1),Z3910,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1555 u32 32),Z2201,Z2793⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u125 (R u121 Z3148 121) 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1055 u69 69),Z3994,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1733,Z2368⟩,⟨⟨Z472,Z3372,Z472,Z472⟩,⟨Z1274,Z4075,Z1274,Z1274⟩,Z1880,Z2471⟩,⟨⟨(R u6 Z653 6),Z3645,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1442,Z4139,Z1442,Z1442⟩,Z2048,Z2679⟩,⟨⟨Z849,Z3926,Z849,Z849⟩,Z1583,Z2257,(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2887,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3948,Z902,Z902⟩,Z1631,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 Z312 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1105,Z4014,Z1105,Z1105⟩,Z1778,Z2392⟩,⟨⟨(R u76 Z556 76),Z3441,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1333,(R Z4095 u32 32),Z1333,Z1333⟩,(R u6 Z1925 6),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z701 7),Z3757,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1510,Z4159,Z1510,Z1510⟩,Z2124,Z2713⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2904,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z949 u84 84),Z3964,(R Z949 u84 84),(R Z949 u84 84)⟩,(R u1 Z1656 1),Z2334⟩,⟨⟨(R u1 Z377 1),Z3298,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1148 71),(R Z4047 u84 84),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1821 u44 44) u164 164),Z2416⟩,⟨⟨(R u76 Z578 76),Z3501,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1373 u123 123),Z4111,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1967 7),Z2583⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3896,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,Z1530,(R (R Z2168 u105 105) u122 122),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3100 u122 122) u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1025 u5 5),(R Z3982 u84 84),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1710,Z2355⟩,⟨⟨(R Z443 u12 12),Z3314,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u57 Z1220 57),Z4063,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1847,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z628 u69 69),Z3602,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1414,Z4127,Z1414,Z1414⟩,(R u71 Z2003 71),Z2627⟩,⟨⟨(R u1 Z804 1),(R Z3914 u32 32),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1564,(R (R Z2217 u105 105) u123 123),Z2800⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3158,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1065 6),Z3998,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1743,Z2374⟩,⟨⟨Z493,Z3378,Z493,Z493⟩,⟨(R (R Z1291 u58 58) u154 154),Z4079,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1889,Z2475⟩,⟨⟨(R u70 Z667 70),Z3665,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1453 u61 61) u157 157),(R Z4143 u56 56),(R (R Z1453 u61 61) u157 157),(R (R Z1453 u61 61) u157 157)⟩,Z2059,Z2687⟩,⟨⟨Z860,Z3930,Z860,Z860⟩,Z1614,Z2261,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2891,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3952,Z913,Z913⟩,Z1635,(R u125 Z2305 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u125 Z3239 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),(R (R Z4035 u32 32) u84 84),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,Z2396⟩,⟨⟨(R u76 Z560 76),Z3469,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R (R Z1344 u59 59) u155 155),(R Z4099 u32 32),(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u70 Z1940 70),Z2511⟩,⟨⟨(R u71 Z714 71),Z3816,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1514,(R Z4163 u56 56),Z1514,Z1514⟩,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2909,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z972 u148 148),Z3968,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u65 Z1670 65),Z2339⟩,⟨⟨(R u1 Z385 1),Z3302,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1155 71),Z4051,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2421⟩,⟨⟨Z596,Z3522,Z596,Z596⟩,⟨Z1379,Z4115,Z1379,Z1379⟩,(R u7 Z1974 7),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u76 Z772 76),Z3900,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1534,Z2183,Z2782⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3104 u122 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,Z3986,Z1032,Z1032⟩,Z1720,Z2359⟩,⟨⟨(R u76 Z451 76),Z3320,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1229 57),Z4067,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1852,Z2462⟩,⟨⟨(R u6 Z635 6),Z3610,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1428,Z4131,Z1428,Z1428⟩,Z2016,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z814 u145 145),Z3918,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1569,(R (R Z2222 u105 105) u123 123),Z2806⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1074 6),Z4002,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1748,Z2379⟩,⟨⟨(R u76 Z503 76),Z3385,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4083,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R Z1902 u69 69),Z2480⟩,⟨⟨(R u70 Z674 70),Z3689,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1481,Z4147,Z1481,Z1481⟩,(R u57 Z2067 57),(R Z2696 u84 84)⟩,⟨⟨Z870,Z3934,Z870,Z870⟩,Z1618,(R u76 Z2265 76),Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2845,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z889,Z3939,Z889,Z889⟩,Z1623,Z2270⟩,⟨⟨(R u71 Z301 71),(R u125 Z3193 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1091 70),(R Z4007 u56 56),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1760,Z2384⟩,⟨⟨Z512,Z3413,Z512,Z512⟩,⟨(R (R Z1317 u89 89) u122 122),Z4088,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1914 6),Z2486⟩,⟨⟨Z686,Z3706,Z686,Z686⟩,⟨Z1491,Z4152,Z1491,Z1491⟩,(R u57 Z2078 57),Z2701⟩⟩,⟨⟨⟨Z35,Z2897,Z35,Z35⟩,⟨Z935,Z3957,Z935,Z935⟩,Z1640,(R u125 Z2322 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u125 Z3253 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),(R Z4040 u84 84),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1797,Z2409⟩,⟨⟨(R u76 Z569 76),Z3475,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨Z1353,Z4104,Z1353,Z1353⟩,(R u70 Z1949 70),Z2560⟩,⟨⟨(R u71 Z726 71),Z3823,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1520,Z2156,Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z977 u52 52) u148 148),Z3973,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1695,Z2345⟩,⟨⟨(R u65 Z405 65),Z3307,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1191,Z4056,Z1191,Z1191⟩,Z1836,Z2431⟩,⟨⟨Z609,Z3555,Z609,Z609⟩,⟨Z1402,Z4120,Z1402,Z1402⟩,(R u71 Z1991 71),Z2610⟩,⟨⟨(R u76 Z784 76),Z3907,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1550,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2790⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u125 (R u121 Z3142 121) 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1051 u69 69),Z3991,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1727,Z2365⟩,⟨⟨(R u76 Z460 76),Z3351,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1237,Z4072,Z1237,Z1237⟩,(R Z1875 u5 5),Z2468⟩,⟨⟨(R u6 Z647 6),Z3635,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1434,(R Z4136 u56 56),Z1434,Z1434⟩,Z2042,Z2675⟩,⟨⟨Z845,Z3923,Z845,Z845⟩,Z1579,Z2254,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z897 u84 84),(R Z3945 u84 84),(R Z897 u84 84),(R Z897 u84 84)⟩,Z1627,Z2281⟩,⟨⟨(R u71 Z309 71),Z3211,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1100 70),Z4011,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1774,Z2388⟩,⟨⟨Z526,Z3424,Z526,Z526⟩,⟨(R Z1321 u122 122),(R Z4092 u32 32),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1921 6),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z695 7),Z3749,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1505 u32 32),Z4156,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2086,Z2707⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2901,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z945 u84 84),Z3961,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u1 Z1650 1),Z2331⟩,⟨⟨(R u1 Z370 1),Z3295,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1142 71),(R (R Z4044 u56 56) u84 84),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1803,Z2413⟩,⟨⟨(R u76 Z575 76),Z3495,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4108,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1958,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z732 71),Z3866,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,(R Z2165 u105 105),Z2762⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3096,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1013,Z3977,Z1013,Z1013⟩,Z1704,Z2352⟩,⟨⟨Z431,Z3311,Z431,Z431⟩,⟨(R Z1212 u84 84),Z4060,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1842,Z2435⟩,⟨⟨Z618,Z3585,Z618,Z618⟩,⟨Z1408,Z4124,Z1408,Z1408⟩,(R u71 Z1999 71),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z798 1),Z3911,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1561,Z2203,Z2794⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 (R u121 Z3149 121) 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1056 u69 69),Z3995,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1736,Z2369⟩,⟨⟨Z474,Z3373,Z474,Z474⟩,⟨Z1275,Z4076,Z1275,Z1275⟩,Z1883,Z2472⟩,⟨⟨(R Z656 u142 142),Z3651,(R Z656 u142 142),(R Z656 u142 142)⟩,⟨(R (R Z1450 u61 61) u157 157),Z4140,(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩,Z2049,Z2681⟩,⟨⟨Z854,Z3927,Z854,Z854⟩,Z1584,(R u76 Z2258 76),(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2888,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z3949,Z903,Z903⟩,Z1632,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 Z313 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1110,(R Z4032 u84 84),Z1110,Z1110⟩,Z1780,Z2393⟩,⟨⟨(R u76 Z557 76),Z3443,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨Z1334,(R Z4096 u32 32),Z1334,Z1334⟩,(R Z1926 u166 166),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z703 7),Z3769,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1511,Z4160,Z1511,Z1511⟩,Z2126,Z2719⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2906,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z953,Z3965,Z953,Z953⟩,(R u1 Z1658 1),Z2335⟩,⟨⟨(R u1 Z379 1),Z3299,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1150 71),Z4048,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1822 u52 52) u164 164),Z2418⟩,⟨⟨(R u76 Z579 76),Z3505,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4112,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2586⟩,⟨⟨(R u76 Z766 76),Z3897,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1531,(R Z2169 u122 122),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3101 u122 122) u123 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),Z3983,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1715,Z2356⟩,⟨⟨(R Z447 u12 12),Z3317,(R Z447 u12 12),(R Z447 u12 12)⟩,⟨(R u57 Z1223 57),(R Z4064 u32 32),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1849,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z630 u69 69),Z3603,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u76 Z1417 76),(R Z4128 u56 56),(R u76 Z1417 76),(R u76 Z1417 76)⟩,(R u71 Z2004 71),Z2630⟩,⟨⟨(R u1 Z806 1),Z3915,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1565,(R (R Z2219 u105 105) u123 123),Z2801⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3178,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1067 6),Z3999,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1744,Z2376⟩,⟨⟨(R Z495 u12 12),Z3380,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R (R Z1292 u58 58) u154 154),Z4080,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1890,Z2476⟩,⟨⟨(R u70 Z668 70),Z3666,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1454 u61 61) u157 157),Z4144,(R (R Z1454 u61 61) u157 157),(R (R Z1454 u61 61) u157 157)⟩,Z2060,Z2690⟩,⟨⟨Z863,(R Z3931 u56 56),Z863,Z863⟩,Z1615,(R u76 Z2262 76),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2892,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,(R Z3953 u32 32),Z916,Z916⟩,Z1636,(R u125 Z2310 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u125 Z3240 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),(R Z4036 u84 84),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,Z2398⟩,⟨⟨(R u76 Z563 76),Z3470,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨(R (R Z1345 u59 59) u155 155),(R Z4100 u32 32),(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u70 Z1941 70),Z2541⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1516,(R Z4164 u56 56),Z1516,Z1516⟩,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2910,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z973 u52 52) u148 148),Z3969,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u65 Z1673 65),Z2340⟩,⟨⟨(R u1 Z386 1),Z3303,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1156 71),Z4052,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1826,Z2425⟩,⟨⟨Z599,Z3524,Z599,Z599⟩,⟨Z1384,Z4116,Z1384,Z1384⟩,(R u7 Z1976 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z775,Z3901,Z775,Z775⟩,Z1545,Z2185,Z2783⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u125 (R u121 Z3132 121) 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1035,Z3987,Z1035,Z1035⟩,Z1721,Z2360⟩,⟨⟨Z453,Z3321,Z453,Z453⟩,⟨(R u57 Z1231 57),Z4068,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1860,Z2463⟩,⟨⟨(R u6 Z638 6),Z3611,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1429,Z4132,Z1429,Z1429⟩,Z2022,(R Z2643 u113 113)⟩,⟨⟨(R u65 Z821 65),Z3919,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1570,Z2250,Z2817⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1076 6),Z4003,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1749,Z2380⟩,⟨⟨(R u76 Z504 76),Z3386,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1306,Z4084,Z1306,Z1306⟩,(R Z1903 u69 69),Z2482⟩,⟨⟨(R u70 Z676 70),Z3690,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1486,Z4148,Z1486,Z1486⟩,(R u57 Z2070 57),(R Z2697 u84 84)⟩,⟨⟨Z871,Z3935,Z871,Z871⟩,Z1619,Z2266,Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2849,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z892 u84 84),Z3940,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1624,Z2276⟩,⟨⟨(R u71 Z302 71),(R u125 Z3194 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1095 70),(R Z4008 u56 56),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,Z2385⟩,⟨⟨Z513,Z3415,Z513,Z513⟩,⟨(R (R Z1318 u89 89) u122 122),Z4089,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1915 6),Z2487⟩,⟨⟨(R u7 Z688 7),Z3743,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1499,Z4153,Z1499,Z1499⟩,(R u57 Z2080 57),Z2703⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2898,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z3958,Z937,Z937⟩,(R u1 Z1644 1),(R Z2324 u105 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3257,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),(R Z4041 u84 84),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1798,Z2410⟩,⟨⟨(R u76 Z570 76),Z3488,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨Z1354,Z4105,Z1354,Z1354⟩,(R u70 Z1950 70),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z727 71),Z3824,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1522,Z2158,Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1004,Z3974,Z1004,Z1004⟩,Z1696,Z2346⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3308,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1198,Z4057,Z1198,Z1198⟩,Z1837,Z2432⟩,⟨⟨Z610,Z3581,Z610,Z610⟩,⟨(R u76 Z1404 76),Z4121,(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u71 Z1993 71),Z2613⟩,⟨⟨Z789,Z3908,Z789,Z789⟩,Z1552,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2791⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u125 (R u121 Z3143 121) 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1053 u69 69),Z3992,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1730,Z2366⟩,⟨⟨(R u76 Z463 76),Z3352,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1269,(R Z4073 u56 56),Z1269,Z1269⟩,(R Z1876 u5 5),Z2469⟩,⟨⟨(R u6 Z650 6),Z3641,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1439,Z4137,Z1439,Z1439⟩,Z2043,Z2676⟩,⟨⟨Z846,Z3924,Z846,Z846⟩,Z1581,Z2255,Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2856,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,(R Z3946 u84 84),Z898,Z898⟩,Z1628,Z2283⟩,⟨⟨(R u71 Z310 71),Z3231,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1102 70),Z4012,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1775,Z2389⟩,⟨⟨(R u76 Z554 76),Z3425,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1322,(R Z4093 u32 32),Z1322,Z1322⟩,(R u6 Z1923 6),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z697 7),Z3754,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1508,Z4157,Z1508,Z1508⟩,Z2117,Z2710⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2902,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z947 u84 84),Z3962,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u1 Z1653 1),Z2332⟩,⟨⟨(R u1 Z373 1),Z3296,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1144 71),(R Z4045 u84 84),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1806,Z2414⟩,⟨⟨(R u76 Z576 76),Z3498,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4109 u56 56),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1962 7),Z2579⟩,⟨⟨Z735,Z3868,Z735,Z735⟩,Z1528,(R (R Z2166 u105 105) u122 122),Z2770⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3098,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1019,Z3978,Z1019,Z1019⟩,Z1705,Z2353⟩,⟨⟨Z440,Z3312,Z440,Z440⟩,⟨(R Z1214 u84 84),Z4061,(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1844,Z2437⟩,⟨⟨Z619,Z3598,Z619,Z619⟩,⟨(R u76 Z1411 76),Z4125,(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u71 Z2000 71),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z800 1),Z3912,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1562,Z2205,Z2796⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u125 (R u121 Z3150 121) 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,Z3996,Z1057,Z1057⟩,Z1741,Z2371⟩,⟨⟨Z486,Z3375,Z486,Z486⟩,⟨Z1277,(R Z4077 u32 32),Z1277,Z1277⟩,Z1884,Z2473⟩,⟨⟨(R u70 Z661 70),Z3661,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1451 u61 61) u157 157),Z4141,(R (R Z1451 u61 61) u157 157),(R (R Z1451 u61 61) u157 157)⟩,Z2051,Z2684⟩,⟨⟨Z856,Z3928,Z856,Z856⟩,Z1585,(R u76 Z2259 76),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2889,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z3950,Z905,Z905⟩,Z1633,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),(R Z4033 u84 84),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1783,Z2394⟩,⟨⟨(R u76 Z558 76),Z3445,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨Z1336,(R Z4097 u32 32),Z1336,Z1336⟩,(R u70 Z1935 70),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z704 7),Z3773,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1512,Z4161,Z1512,Z1512⟩,Z2135,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z88,Z2907,Z88,Z88⟩,⟨Z954,Z3966,Z954,Z954⟩,(R u1 Z1659 1),Z2336⟩,⟨⟨(R u1 Z382 1),Z3300,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1152 71),Z4049,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2419⟩,⟨⟨Z580,Z3517,Z580,Z580⟩,⟨Z1375,Z4113,Z1375,Z1375⟩,(R u7 Z1971 7),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z768,Z3898,Z768,Z768⟩,Z1532,Z2170,Z2780⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3102 u122 122) u123 123),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1028 u5 5),Z3984,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1716,Z2357⟩,⟨⟨(R u76 Z448 76),Z3318,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u57 Z1225 57),Z4065,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1850,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z631 u69 69),Z3606,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u76 Z1420 76),Z4129,(R u76 Z1420 76),(R u76 Z1420 76)⟩,Z2005,Z2639⟩,⟨⟨(R u1 Z808 1),Z3916,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1566,(R (R Z2220 u105 105) u123 123),Z2803⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1069 6),Z4000,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1745,Z2377⟩,⟨⟨(R Z496 u12 12),Z3382,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R (R Z1293 u58 58) u154 154),Z4081,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R Z1900 u69 69),Z2477⟩,⟨⟨(R u70 Z670 70),Z3668,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u125 Z1458 125),Z4145,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2061,Z2694⟩,⟨⟨Z866,(R Z3932 u56 56),Z866,Z866⟩,Z1616,Z2263,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2893,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,(R Z3954 u32 32),Z919,Z919⟩,Z1637,(R u125 Z2312 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u125 Z3241 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1124 7),(R Z4037 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1794,Z2399⟩,⟨⟨(R u76 Z564 76),Z3471,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R (R Z1346 u59 59) u155 155),(R Z4101 u32 32),(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u70 Z1944 70),Z2547⟩,⟨⟨(R u71 Z720 71),Z3818,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1517,Z4165,Z1517,Z1517⟩,(R (R Z2142 u58 58) u170 170),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2911,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z974 u52 52) u148 148),Z3970,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,(R u65 Z1679 65),Z2341⟩,⟨⟨(R Z391 u137 137),Z3304,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1158,Z4053,Z1158,Z1158⟩,Z1828,Z2427⟩,⟨⟨(R Z601 u5 5),Z3545,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1390,Z4117,Z1390,Z1390⟩,(R u7 Z1977 7),(R Z2593 u122 122)⟩,⟨⟨(R u76 Z777 76),Z3902,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1546,Z2188,Z2784⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u125 (R u121 Z3136 121) 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1037,Z3988,Z1037,Z1037⟩,Z1722,Z2361⟩,⟨⟨Z454,Z3323,Z454,Z454⟩,⟨(R u57 Z1232 57),Z4069,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1866,Z2464⟩,⟨⟨(R u6 Z641 6),Z3613,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1430,Z4133,Z1430,Z1430⟩,(R Z2034 u56 56),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z824 65),Z3920,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1572,Z2251,Z2818⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1077 6),Z4004,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1751,Z2381⟩,⟨⟨(R u76 Z506 76),Z3388,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1309,Z4085,Z1309,Z1309⟩,Z1905,Z2483⟩,⟨⟨(R u70 Z677 70),Z3696,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1487,(R Z4149 u56 56),Z1487,Z1487⟩,(R u57 Z2072 57),(R Z2698 u84 84)⟩,⟨⟨Z876,Z3936,Z876,Z876⟩,Z1620,(R u76 Z2267 76),Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2850,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z894 u84 84),Z3941,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1625,Z2278⟩,⟨⟨(R u71 Z303 71),Z3204,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1097 70),Z4009,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1768,Z2386⟩,⟨⟨Z516,Z3417,Z516,Z516⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4090 u32 32),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1918 6),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z691 7),Z3745,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1500,(R Z4154 u56 56),Z1500,Z1500⟩,(R u57 Z2081 57),Z2704⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2899,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,Z3959,Z939,Z939⟩,(R u1 Z1647 1),Z2329⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3262 u123 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1132 u151 151),(R Z4042 u84 84),(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1799,Z2411⟩,⟨⟨(R u76 Z572 76),Z3489,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨Z1356,Z4106,Z1356,Z1356⟩,(R u70 Z1951 70),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z729 71),Z3825,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1523,Z2161,Z2760⟩⟩,⟨⟨⟨Z141,Z3052,Z141,Z141⟩,⟨Z1008,Z3975,Z1008,Z1008⟩,Z1698,Z2348⟩,⟨⟨Z421,Z3309,Z421,Z421⟩,⟨Z1204,Z4058,Z1204,Z1204⟩,Z1839,Z2433⟩,⟨⟨Z612,Z3582,Z612,Z612⟩,⟨Z1405,Z4122,Z1405,Z1405⟩,(R u71 Z1994 71),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z792,Z3909,Z792,Z792⟩,Z1553,(R (R Z2196 u59 59) u171 171),Z2792⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u125 (R u121 Z3144 121) 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1054 u69 69),Z3993,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1731,Z2367⟩,⟨⟨Z466,Z3353,Z466,Z466⟩,⟨Z1272,Z4074,Z1272,Z1272⟩,Z1879,Z2470⟩,⟨⟨(R u6 Z651 6),Z3642,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1440,Z4138,Z1440,Z1440⟩,Z2045,Z2678⟩,⟨⟨Z847,Z3925,Z847,Z847⟩,Z1582,(R u76 Z2256 76),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z3947,Z900,Z900⟩,Z1629,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 Z311 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1103 70),Z4013,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1777,Z2390⟩,⟨⟨(R u76 Z555 76),Z3427,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1328,(R Z4094 u32 32),Z1328,Z1328⟩,(R u6 Z1924 6),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z700 7),Z3756,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1509,(R Z4158 u56 56),Z1509,Z1509⟩,Z2122,Z2712⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2903,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z948 u84 84),Z3963,(R Z948 u84 84),(R Z948 u84 84)⟩,(R u1 Z1655 1),Z2333⟩,⟨⟨(R u1 Z376 1),Z3297,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1146 71),(R Z4046 u84 84),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2415⟩,⟨⟨(R u76 Z577 76),Z3500,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4110,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2580⟩,⟨⟨Z739,Z3895,Z739,Z739⟩,Z1529,(R (R Z2167 u105 105) u122 122),Z2771⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3099 u122 122) u123 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1022,(R Z3981 u84 84),Z1022,Z1022⟩,Z1707,Z2354⟩,⟨⟨(R Z442 u12 12),Z3313,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R Z1215 u84 84),Z4062,(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z1846,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3599,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u76 Z1413 76),Z4126,(R u76 Z1413 76),(R u76 Z1413 76)⟩,(R u71 Z2002 71),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z802 1),(R Z3913 u32 32),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1563,Z2214,Z2797⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u125 Z3155 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1063 6),Z3997,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1742,Z2372⟩,⟨⟨Z490,Z3376,Z490,Z490⟩,⟨Z1286,Z4078,Z1286,Z1286⟩,Z1886,Z2474⟩,⟨⟨(R u70 Z664 70),Z3663,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1452 u61 61) u157 157),Z4142,(R (R Z1452 u61 61) u157 157),(R (R Z1452 u61 61) u157 157)⟩,Z2054,Z2685⟩,⟨⟨Z858,Z3929,Z858,Z858⟩,Z1586,Z2260,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2890,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z3951,Z907,Z907⟩,Z1634,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z315,(R (R (R Z3237 u59 59) u61 61) u191 191),Z315,Z315⟩,⟨(R u7 Z1118 7),(R Z4034 u84 84),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,Z2395⟩,⟨⟨(R u76 Z559 76),Z3446,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨Z1339,(R (R Z4098 u32 32) u56 56),Z1339,Z1339⟩,(R u70 Z1938 70),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z706 7),Z3810,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1513,(R Z4162 u56 56),Z1513,Z1513⟩,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2908,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z959,Z3967,Z959,Z959⟩,(R Z1661 u161 161),Z2337⟩,⟨⟨(R u1 Z383 1),Z3301,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1153 71),(R Z4050 u32 32),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2420⟩,⟨⟨Z590,Z3519,Z590,Z590⟩,⟨Z1377,Z4114,Z1377,Z1377⟩,(R u7 Z1973 7),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u76 Z771 76),Z3899,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1533,Z2181,Z2781⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3103 u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1031,Z3985,Z1031,Z1031⟩,Z1718,Z2358⟩,⟨⟨(R u76 Z450 76),Z3319,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1226 57),Z4066,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1851,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z633,Z3609,Z633,Z633⟩,⟨(R Z1423 u84 84),Z4130,(R Z1423 u84 84),(R Z1423 u84 84)⟩,Z2011,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z811 1),Z3917,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1567,(R Z2221 u123 123),Z2804⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1071 6),Z4001,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,Z2378⟩,⟨⟨(R u76 Z501 76),Z3384,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4082,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R Z1901 u69 69),Z2479⟩,⟨⟨(R u70 Z673 70),Z3670,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1475 u89 89),Z4146,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2063,(R Z2695 u84 84)⟩,⟨⟨Z868,Z3933,Z868,Z868⟩,Z1617,(R u76 Z2264 76),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2895,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z923,Z3955,Z923,Z923⟩,Z1638,(R u125 Z2316 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u125 Z3251 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),(R Z4038 u84 84),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1795,Z2401⟩,⟨⟨(R u76 Z565 76),Z3472,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4102,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u70 Z1946 70),Z2548⟩,⟨⟨(R u71 Z721 71),Z3820,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1518,Z4166,Z1518,Z1518⟩,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z975 u52 52) u148 148),(R Z3971 u56 56),(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R (R Z1687 u105 105) u113 113),Z2342⟩,⟨⟨(R u65 Z396 65),Z3305,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1163,Z4054,Z1163,Z1163⟩,Z1829,Z2429⟩,⟨⟨(R Z602 u5 5),Z3546,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1396 u12 12) u32 32),Z4118,(R (R Z1396 u12 12) u32 32),(R (R Z1396 u12 12) u32 32)⟩,(R u7 Z1978 7),Z2594⟩,⟨⟨(R u76 Z778 76),(R Z3905 u84 84),(R u76 Z778 76),(R u76 Z778 76)⟩,Z1547,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2785⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u125 (R u121 Z3137 121) 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1043,(R Z3989 u32 32),Z1043,Z1043⟩,Z1724,Z2362⟩,⟨⟨Z457,Z3327,Z457,Z457⟩,⟨(R u57 Z1234 57),Z4070,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1869,Z2466⟩,⟨⟨(R u6 Z642 6),Z3632,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1431,Z4134,Z1431,Z1431⟩,(R Z2035 u56 56),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z830 65),Z3921,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1573,Z2252,Z2819⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u125 Z3186 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1086 70),Z4005,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,Z2382⟩,⟨⟨(R u76 Z507 76),Z3390,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1312,(R Z4086 u56 56),Z1312,Z1312⟩,(R u6 Z1909 6),Z2484⟩,⟨⟨(R u70 Z679 70),Z3697,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1488,Z4150,Z1488,Z1488⟩,(R u57 Z2074 57),(R Z2699 u84 84)⟩,⟨⟨Z878,Z3937,Z878,Z878⟩,Z1621,(R u76 Z2268 76),Z2843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
