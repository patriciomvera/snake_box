import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2453679 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1711438235534458940) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 10201653272) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810925) (lf 68725987057693)) (node (node (lf 1433745) (lf 3227913) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 10201251864) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 13134568226422340206660)) (node (node (lf 711652314142883974) (lf 3309887) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1466419) (lf 14630469718) (lf 1466419) (lf 1466419)) (lf 1053962173398212802) (lf 1925227)) (node (node (lf 4228128799) (lf 3539315) (lf 4228128799) (lf 4228128799)) (lf 66524279136297) (lf 51132995624981) (lf 17114718439))) (node (node (node (lf 873787397950718084) (lf 1720445434923434046) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707747) (lf 1106016) (lf 100616656707747) (lf 100616656707747)) (lf 4228341815) (lf 1135028616360984732)) (node (node (lf 1712273) (lf 3277077) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 125355600674856) (lf 3288703013) (lf 3288703013)) (lf 125907840311491) (lf 61029942616135)) (node (node (lf 828746454143238280) (lf 3342667) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12282388643) (lf 15435874400) (lf 12282388643) (lf 12282388643)) (lf 15906480325) (lf 131407411962027)) (node (node (lf 14966841503) (lf 3506557) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 6376054855) (lf 16040960177))) (node (node (node (lf 1237127) (lf 1148553160883421374) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 11275477032) (lf 31338833174565) (lf 31338833174565)) (lf 105015911309471) (lf 122610177917086)) (node (node (lf 14161240211) (lf 3309863) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 138550545711156) (lf 15906349229) (lf 15906349229)) (lf 14027382981) (lf 9076870068535266394278)) (node (node (lf 120409073885339) (lf 3318163) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973625493) (lf 139653681234026) (lf 101716973625493) (lf 101716973625493)) (lf 13893198023) (lf 13429720636300764741676)) (node (node (lf 6644129827) (lf 11274616837) (lf 6644129827) (lf 6644129827)) (lf 11584834534455804051482) (lf 8120967193) (lf 1153051262549885104))) (node (node (node (lf 1679505) (lf 141304291885304) (lf 1679505) (lf 1679505)) (node (lf 97318121808009) (lf 15302008932) (lf 97318121808009) (lf 97318121808009)) (lf 11806492702015303909424) (lf 7181459523)) (node (node (lf 117110136316053) (lf 3309873) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 12483035194) (lf 16040468655) (lf 16040468655)) (lf 58829979607107) (lf 16712016103)) (node (node (lf 6241361941) (lf 3211625) (lf 6241361941) (lf 6241361941)) (lf 105015642742935) (lf 5704933395) (lf 139104127590605)) (node (node (lf 55528894275619) (lf 15301640197) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844155546) (lf 120410684874907) (lf 17114783927)))) (node (node (node (node (lf 286739) (lf 14020102025498287898684) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 12080701492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665309) (lf 121510733455565)) (node (node (lf 1695879) (lf 3260685) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 126454038577176) (lf 129205167038635) (lf 129205167038635)) (lf 15235375299) (lf 13134568226422339960868)) (node (node (lf 1253401) (lf 3440961) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 15704342614) (lf 3557187603) (lf 3557187603)) (lf 7315497035) (lf 59930565173291)) (node (node (lf 6375596059) (lf 3424633) (lf 6375596059) (lf 6375596059)) (lf 8120639541) (lf 51132995510293) (lf 17114718383))) (node (node (node (lf 303109) (lf 141304358953183) (lf 303109) (lf 303109)) (node (lf 127005875314855) (lf 15436144742) (lf 127005875314855) (lf 127005875314855)) (lf 4228309039) (lf 69825498701911)) (node (node (lf 1812127763) (lf 3162395) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 138549740404776) (lf 7315234853) (lf 7315234853)) (lf 15369674949) (lf 13208364209916567371846)) (node (node (lf 50029859676187) (lf 3227987) (lf 50029859676187) (lf 50029859676187)) (node (lf 6863008549520194945170) (lf 17046683744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5436465227) (lf 1071986469458690218)) (node (node (lf 6509830173) (lf 3408255) (lf 6509830173) (lf 6509830173)) (lf 136901614280857) (lf 52232641470487) (lf 17248936113))) (node (node (node (lf 9739988966106397196292) (lf 8658083965) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 89462576903014139050622984) (lf 12215001142) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551833775) (lf 53332690051105)) (node (node (lf 46732801122323) (lf 3522857) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 12214517814) (lf 3288719399) (lf 3288719399)) (lf 15638077637) (lf 9076870067985174806694)) (node (node (lf 120409073868947) (lf 3490145) (lf 120409073868947) (lf 120409073868947)) (lf 828761849185206420) (lf 16040714439) (lf 15906726093)) (node (node (lf 12013838499) (lf 12214255621) (lf 12013838499) (lf 12013838499)) (lf 105016045559987) (lf 51133398278171) (lf 203416228479026))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 15704662122) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806492700915523780640) (lf 15369789603)) (node (node (lf 7822230220957683957892) (lf 3424565) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 136351925076026) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 136904835915945)) (node (node (lf 12684861595) (lf 3178861) (lf 12684861595) (lf 12684861595)) (lf 9076653869361651925142) (lf 6107586627) (lf 69826438324327)) (node (node (lf 55528894341157) (lf 15704342533) (lf 55528894341157) (lf 55528894341157)) (lf 4094124085) (lf 990912328639266970) (lf 1693423836756508728)))) (node (node (node (node (lf 1335429) (lf 140754468831452) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 12483354682) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971885) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 3211535) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 139648178307096) (lf 129205167022243) (lf 129205167022243)) (lf 55531042021443) (lf 128108474179749)) (node (node (lf 3825410069) (lf 3424579) (lf 3825410069) (lf 3825410069)) (node (lf 3959840803) (lf 14630518874) (lf 3959840803) (lf 3959840803)) (lf 14027432139) (lf 13355938164705535475754)) (node (node (lf 10805829783) (lf 3539321) (lf 10805829783) (lf 10805829783)) (lf 3825541145) (lf 121510330671253) (lf 140203773485263))) (node (node (node (lf 1351813) (lf 140204310388959) (lf 1351813) (lf 1351813)) (node (lf 127005875364007) (lf 16644104312) (lf 127005875364007) (lf 127005875364007)) (lf 8523341855) (lf 69825364451407)) (node (node (lf 10134659219) (lf 3178785) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 116560312827956) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 13208364209366475784230)) (node (node (lf 50031738707987) (lf 3424599) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 138553766936676) (lf 33538661720085) (lf 33538661720085)) (lf 7449731147) (lf 1941613)) (node (node (lf 88521156264080) (lf 3539327) (lf 88521156264080) (lf 88521156264080)) (lf 1116994424628740248) (lf 8120885333) (lf 17248886993))) (node (node (node (lf 368657) (lf 70926889590881) (lf 368657) (lf 368657)) (node (lf 89464347826477860678565896) (lf 14228267092) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1144019321196298398) (lf 1859683)) (node (node (lf 83417800140907063963435012) (lf 3260715) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 126456051843126) (lf 4228243499) (lf 4228243499)) (lf 114362498449544) (lf 66527500754985)) (node (node (lf 1286173) (lf 3424613) (lf 1286173) (lf 1286173)) (lf 11437260579666835947558) (lf 1513254010252525584) (lf 130307900350637)) (node (node (lf 15235080355) (lf 14227767301) (lf 15235080355) (lf 15235080355)) (lf 103916399648923) (lf 12765570287955625000986) (lf 1859795))) (node (node (node (lf 253969) (lf 3326211) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 16912621692) (lf 58827831877675) (lf 58827831877675)) (lf 5570601027) (lf 15772442819)) (node (node (lf 47832446984211) (lf 3408183) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (lf 129207314784459) (lf 15638241449)) (node (node (lf 14832378013) (lf 3285391) (lf 14832378013) (lf 14832378013)) (lf 1515577) (lf 14295916739) (lf 69826438324271)) (node (node (lf 99517145063587) (lf 16912449541) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 53332555817037) (lf 140754200477928)))) (node (node (node (node (lf 1597575) (lf 1153060608667254972) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 1106006) (lf 56628540203047) (lf 56628540203047)) (lf 1135011022429913244) (lf 995415378645057692)) (node (node (lf 663569) (lf 3326223) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (lf 13758931139) (lf 1044961022799544484)) (node (node (lf 101715094462601) (lf 3342661) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550840499) (lf 136354072559706) (lf 12550840499) (lf 12550840499)) (lf 14027432133) (lf 131407546245291)) (node (node (lf 12819095707) (lf 3391869) (lf 12819095707) (lf 12819095707)) (lf 101717107974313) (lf 117112082825364) (lf 9372022478413690945710))) (node (node (node (lf 188423) (lf 1153061708850118878) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 17046757502) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216672815) (lf 105784551419033653416149022)) (node (node (lf 10403111059) (lf 3227941) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 125356405981236) (lf 12685025453) (lf 12685025453)) (lf 15503777987) (lf 127008828350631)) (node (node (lf 102815008792731) (lf 3440987) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 138553901154406) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448523) (lf 68726792478797)) (node (node (lf 6644080675) (lf 1089553) (lf 6644080675) (lf 6644080675)) (lf 34638710399027) (lf 8120885273) (lf 1153052362330144944))) (node (node (node (lf 630829) (lf 141304359002361) (lf 630829) (lf 630829)) (node (lf 97318121824393) (lf 14630920282) (lf 97318121824393) (lf 97318121824393)) (lf 4228358193) (lf 6778806307)) (node (node (lf 117108525670547) (lf 3178801) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 139650191573046) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 15638257893)) (node (node (lf 6241361947) (lf 3408231) (lf 6241361947) (lf 6241361947)) (lf 11437260579116744491030) (lf 1728595) (lf 15906676941)) (node (node (lf 1351717) (lf 14630469637) (lf 1351717) (lf 1351717)) (lf 105015911211163) (lf 122610379350219) (lf 17114800375))) (node (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 98966247473176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13356277955) (lf 57731139264549)) (node (node (lf 87421443301523) (lf 3391803) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702701) (lf 128657088397396) (lf 11879702701) (lf 11879702701)) (lf 129207314768067) (lf 2040041)) (node (node (lf 8117414157133615939732) (lf 3391859) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136309) (lf 981901281160872082) (lf 16040943847)) (node (node (lf 125906229436579) (lf 139271) (lf 125906229436579) (lf 125906229436579)) (lf 4094074909) (lf 68725718605901) (lf 140754200363192))))) (node (node (node (node (node (lf 155655) (lf 1711438235534327868) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 11274616839) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570810909) (lf 68725718556749)) (node (node (lf 1695889) (lf 3178765) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 119856968712216) (lf 129204361732267) (lf 129204361732267)) (lf 14161600707) (lf 13134568226422340206628)) (node (node (lf 819738705199775878) (lf 3350935) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3691421747) (lf 786518) (lf 3691421747) (lf 3691421747)) (lf 1679437) (lf 61030211084363)) (node (node (lf 6375612447) (lf 3252619) (lf 6375612447) (lf 6375612447)) (lf 66524279136281) (lf 46734814781461) (lf 16040911055))) (node (node (node (lf 1089541) (lf 1720445434923302974) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 15301640199) (lf 127004935774371) (lf 127004935774371)) (lf 4228341807) (lf 1826911)) (node (node (lf 1543675923) (lf 3293461) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 126455112319016) (lf 4094042157) (lf 4094042157)) (lf 125908377182403) (lf 61029808365639)) (node (node (lf 828750302635278472) (lf 3178833) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12282388627) (lf 15704342624) (lf 12282388627) (lf 12282388627)) (lf 15906611405) (lf 131407411765419)) (node (node (lf 8191210140627843104918) (lf 3539325) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 6376054807) (lf 17248936169))) (node (node (node (lf 1368199) (lf 2105473) (lf 1368199) (lf 1368199)) (node (lf 57727112241189) (lf 12080021521) (lf 57727112241189) (lf 57727112241189)) (lf 140200551866551) (lf 139652943790238)) (node (node (lf 7748434236364146507923) (lf 3408169) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15637995717) (lf 8781695141208057757862)) (node (node (lf 102815008776339) (lf 3342687) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 138555109113976) (lf 103915996881045) (lf 103915996881045)) (lf 14966972619) (lf 13429788191944845393964)) (node (node (lf 87650737709102135901454371) (lf 11275378728) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11584834534455803985946) (lf 1794139) (lf 811091))) (node (node (node (lf 1286277) (lf 3162371) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 15435874321) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806492702015303909408) (lf 15504023779)) (node (node (lf 117110136348821) (lf 3195187) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 125356808634426) (lf 11745452199) (lf 11745452199)) (lf 12175256455500821782594) (lf 1908967)) (node (node (lf 6241624093) (lf 3359083) (lf 6241624093) (lf 6241624093)) (lf 135802505322663) (lf 6107619411) (lf 139104127590573)) (node (node (lf 29140078370853) (lf 15301910628) (lf 29140078370853) (lf 29140078370853)) (lf 846779546229620890) (lf 999920078253867210) (lf 16577781943)))) (node (node (node (node (lf 548883) (lf 141304224653533) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 12214255623) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021045) (lf 139103053766869)) (node (node (lf 1433759) (lf 3293453) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 128653061865496) (lf 102816082649251) (lf 102816082649251)) (lf 8338874188302428700867) (lf 128108474425541)) (node (node (lf 18143619768341) (lf 3473729) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959873587) (lf 16643981398) (lf 3959873587) (lf 3959873587)) (lf 6241755205) (lf 59930564976683)) (node (node (lf 4228112407) (lf 3449251) (lf 4228112407) (lf 4228112407)) (lf 31339638497305) (lf 12544200348022960848916) (lf 140203773485287))) (node (node (node (lf 565253) (lf 141304358953151) (lf 565253) (lf 565253)) (node (lf 100617059360931) (lf 15704342535) (lf 100617059360931) (lf 100617059360931)) (lf 4228309023) (lf 69825498701903)) (node (node (lf 5570224147) (lf 3195163) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 139649252048936) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 13208364209916567371814)) (node (node (lf 50029725442067) (lf 3424597) (lf 50029725442067) (lf 50029725442067)) (node (lf 1482805) (lf 126459138850916) (lf 1482805) (lf 1482805)) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 6509830169) (lf 3441023) (lf 6509830169) (lf 6509830169)) (lf 136901614182553) (lf 47834326425623) (lf 17248919785))) (node (node (node (lf 11342651529) (lf 70927023808609) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826477860678582308) (lf 12482723857) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551833759) (lf 6510338081)) (node (node (lf 29139004497941) (lf 3162411) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 119858981978166) (lf 4228259887) (lf 4228259887)) (lf 14027366537) (lf 1908841)) (node (node (lf 837756402579759250) (lf 3514795) (lf 837756402579759250) (lf 837756402579759250)) (lf 846776247694688404) (lf 16040845519) (lf 15906726061)) (node (node (lf 15235063971) (lf 12214902838) (lf 15235063971) (lf 15235063971)) (lf 105016045559979) (lf 51133398212635) (lf 2023651))) (node (node (node (lf 1679517) (lf 3227907) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 16643981329) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1597507) (lf 15772475619)) (node (node (lf 7822230220957885309060) (lf 3473717) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 138550948364346) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 15638257833)) (node (node (lf 14832345243) (lf 3195245) (lf 14832345243) (lf 14832345243)) (lf 9076626847213796245654) (lf 6107586579) (lf 61030076833871)) (node (node (lf 88253503491431971867082756) (lf 15704563818) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8389107771) (lf 999919527894007962) (lf 141303956299961)))) (node (node (node (node (lf 1597573) (lf 140754468831420) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 14227767303) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 139103053717709)) (node (node (lf 139273) (lf 3244303) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 98967321215016) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 84122774184073) (lf 3178821) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959840787) (lf 125358956118106) (lf 3959840787) (lf 3959840787)) (lf 13758980293) (lf 13355929156955920744490)) (node (node (lf 12819112095) (lf 3187075) (lf 12819112095) (lf 12819112095)) (lf 8120639529) (lf 120960574963908) (lf 140203773485231))) (node (node (node (lf 1613957) (lf 140204310388927) (lf 1613957) (lf 1613957)) (node (lf 6715398561535624495238) (lf 16912449543) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705591) (lf 69825364451359)) (node (node (lf 10403094675) (lf 3277089) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 12080300084) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 128108608643239)) (node (node (lf 10404224882845128286226) (lf 3473751) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782372) (lf 139653278580836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989319) (lf 68726792478821)) (node (node (lf 1335331) (lf 57349) (lf 1335331) (lf 1335331)) (lf 1116994424628641944) (lf 5839167513) (lf 17248886961))) (node (node (node (lf 630801) (lf 8658067577) (lf 630801) (lf 630801)) (node (lf 97318121824421) (lf 704529) (lf 97318121824421) (lf 97318121824421)) (lf 1144019321196232862) (lf 6913040483)) (node (node (lf 83418980732527781374738436) (lf 3309867) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 128655075131446) (lf 7449468971) (lf 7449468971)) (lf 127556637982856) (lf 66527500738601)) (node (node (lf 2214830107) (lf 3457381) (lf 2214830107) (lf 2214830107)) (lf 11437260579666835947542) (lf 14027448525) (lf 139104127639757)) (node (node (lf 12013887651) (lf 14228168788) (lf 12013887651) (lf 12013887651)) (lf 103916399583387) (lf 12765570287955624935450) (lf 1859763))) (node (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 58827026554915) (lf 17046683665) (lf 58827026554915) (lf 58827026554915)) (lf 5570617411) (lf 15772442787)) (node (node (lf 47832447049751) (lf 3424567) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719401) (lf 14227865684) (lf 3288719401) (lf 3288719401)) (lf 120410416439491) (lf 16712016101)) (node (node (lf 12684861589) (lf 3309935) (lf 12684861589) (lf 12684861589)) (lf 3825655861) (lf 14295916691) (lf 69826438291535)) (node (node (lf 125905424130211) (lf 16912523388) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860077) (lf 68725987057755) (lf 1153058410315186360)))) (node (node (node (node (lf 1335443) (lf 2089087) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 14630469639) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1135011022429847708) (lf 1135028616763703452)) (node (node (lf 1187977) (lf 3178773) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 11274993704) (lf 3288703019) (lf 3288703019)) (lf 14295802051) (lf 1062975421309026468)) (node (node (lf 101715094446217) (lf 3227975) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170915) (lf 138553095848026) (lf 12148170915) (lf 12148170915)) (lf 14832771277) (lf 130307900334251)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (lf 101717107974297) (lf 990909030104334484) (lf 16040960233))) (node (node (node (lf 319495) (lf 1153061708850118846) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 10200743953) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216672799) (lf 140202699612367)) (node (node (lf 12013723795) (lf 3309861) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 126455917625396) (lf 15906250925) (lf 15906250925)) (lf 15503843527) (lf 135805726941383)) (node (node (lf 120407194837147) (lf 3490139) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 139653412798566) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448519) (lf 68726792478765)) (node (node (lf 2886000675) (lf 1187973) (lf 2886000675) (lf 2886000675)) (lf 33539064422427) (lf 8120967253) (lf 1071986469257216176))) (node (node (node (lf 9887797121271134814212) (lf 17249067261) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 786449) (lf 101716168335497) (lf 101716168335497)) (lf 4228325409) (lf 7181492323)) (node (node (lf 117110136283283) (lf 3211569) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (lf 50032947060803) (lf 136904835916005)) (node (node (lf 4093911069) (lf 3424615) (lf 4093911069) (lf 4093911069)) (lf 101717107957927) (lf 5839167571) (lf 15906676909)) (node (node (lf 29139809902627) (lf 14630821978) (lf 29139809902627) (lf 29139809902627)) (lf 102816351084699) (lf 122610379350171) (lf 16712130791))) (node (node (node (lf 647215) (lf 3547567) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 100065759117336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624713411) (lf 59930162520101)) (node (node (lf 100615582834835) (lf 3440955) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702697) (lf 136353669906516) (lf 11879702697) (lf 11879702697)) (lf 981897982156300482) (lf 16712016041)) (node (node (lf 1302559) (lf 3424627) (lf 1302559) (lf 1302559)) (lf 3825655849) (lf 1744981) (lf 17114718443)) (node (node (lf 99517413531813) (lf 1105937) (lf 99517413531813) (lf 99517413531813)) (lf 8389107765) (lf 68725718605853) (lf 2072701))))) (node (node (node (node (node (lf 286727) (lf 14020102025498287898684) (lf 286727) (lf 286727)) (node (lf 8412490009117514285188) (lf 11275395112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 95509714816837451367415836) (lf 68725718556701)) (node (node (lf 1302663) (lf 3195149) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 10201333784) (lf 102815948431523) (lf 102815948431523)) (lf 15235342531) (lf 13134550210374361710628)) (node (node (lf 819742003801809030) (lf 3375425) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3959857203) (lf 15301640278) (lf 3959857203) (lf 3959857203)) (lf 5436448843) (lf 61030211084331)) (node (node (lf 2080595991) (lf 3375481) (lf 2080595991) (lf 2080595991)) (lf 3825639465) (lf 6241820741) (lf 16040911023))) (node (node (node (lf 73733) (lf 14093889002892771967038) (lf 73733) (lf 73733)) (node (lf 100617059377319) (lf 15301927012) (lf 100617059377319) (lf 100617059377319)) (lf 4228341791) (lf 53332690034775)) (node (node (lf 1812111379) (lf 3227927) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 128654135607336) (lf 7315267629) (lf 7315267629)) (lf 14295867589) (lf 61029808365607)) (node (node (lf 828750302635262088) (lf 3211601) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550824099) (lf 16643981408) (lf 12550824099) (lf 12550824099)) (lf 8707854109071898132676) (lf 129207851638955)) (node (node (lf 1318945) (lf 3359103) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 5839052823) (lf 16040927409))) (node (node (node (lf 1630343) (lf 70927023841401) (lf 1630343) (lf 1630343)) (node (lf 31339370061861) (lf 12080783412) (lf 31339370061861) (lf 31339370061861)) (lf 140200551866543) (lf 139652943691934)) (node (node (lf 1220629) (lf 3424553) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 102266795671606) (lf 1433647) (lf 1433647)) (lf 13356277897) (lf 9076843046387410583718)) (node (node (lf 120407194820755) (lf 3375457) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571364) (lf 139654620758136) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040714443) (lf 15906726117)) (node (node (lf 11208532131) (lf 12080021509) (lf 11208532131) (lf 11208532131)) (lf 11584825526706189451290) (lf 52233044189211) (lf 811059))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123428) (lf 15436226662) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806492702015303843872) (lf 15772459235)) (node (node (lf 6641530511650192507012) (lf 3375413) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 126456320278586) (lf 12819226795) (lf 12819226795)) (lf 12175328513094859710530) (lf 15638257833)) (node (node (lf 10805813403) (lf 3391851) (lf 10805813403) (lf 10805813403)) (lf 7010591510958326464662) (lf 5839151171) (lf 9298226494919463764140)) (node (node (lf 55528357437477) (lf 15435874309) (lf 55528357437477) (lf 55528357437477)) (lf 855786745484361882) (lf 999920078253867162) (lf 1144050661371723958)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224653501) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 12214919222) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 121510733455517)) (node (node (lf 1695903) (lf 3326221) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 136349643374616) (lf 129204361715875) (lf 129204361715875)) (lf 1613893) (lf 130307497681093)) (node (node (lf 1677910037) (lf 3522881) (lf 1677910037) (lf 1677910037)) (node (lf 3691405347) (lf 16912449622) (lf 3691405347) (lf 3691405347)) (lf 7315497029) (lf 61030076801067)) (node (node (lf 6375858207) (lf 3473785) (lf 6375858207) (lf 6375858207)) (lf 66524279119913) (lf 121510330785989) (lf 131407411994831))) (node (node (node (lf 1122437) (lf 141304358887615) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 15704580202) (lf 127005338427555) (lf 127005338427555)) (lf 8523341879) (lf 69825498701855)) (node (node (lf 3422773267) (lf 3244315) (lf 3422773267) (lf 3422773267)) (node (lf 90673421238059478307651620) (lf 100067638165556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8412670172895966150788) (lf 13208337187768711561254)) (node (node (lf 50031738724379) (lf 3359063) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638579237) (lf 128658162139236) (lf 31339638579237) (lf 31339638579237)) (lf 7449747535) (lf 1062978719843958954)) (node (node (lf 87046200935750735069642768) (lf 3473791) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 833265998702641304) (lf 12617996332616565440534) (lf 17248919761))) (node (node (node (lf 6198790635083801870468) (lf 8658083961) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826474012186542088) (lf 12483436602) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 860289795624386718) (lf 8657838173)) (node (node (lf 46732801155093) (lf 3195179) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 12214599734) (lf 7449485359) (lf 7449485359)) (lf 15637979273) (lf 66527500755045)) (node (node (lf 981871590655615122) (lf 3375461) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 139104127639781)) (node (node (lf 11476983971) (lf 12482723845) (lf 11476983971) (lf 11476983971)) (lf 105016045559963) (lf 50033349713947) (lf 2023635))) (node (node (node (lf 1679533) (lf 3260675) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 16644186232) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4765294659) (lf 15504007363)) (node (node (lf 1237015) (lf 3522869) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 139650460008506) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 16712016101)) (node (node (lf 10805813397) (lf 3309933) (lf 10805813397) (lf 10805813397)) (lf 9076653869361651826838) (lf 102157552558725185994768402) (lf 61030076833839)) (node (node (lf 88255274378863047984037892) (lf 16643981317) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 33539064504365) (lf 1810525) (lf 136905775456441)))) (node (node (node (node (lf 1204359) (lf 140754468700348) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 14228185172) (lf 56628540153895) (lf 56628540153895)) (lf 851282596235411612) (lf 139103053717661)) (node (node (lf 270353) (lf 3260687) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 100066832859176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11953868503918561476612) (lf 1062977070778040516)) (node (node (lf 101715094462613) (lf 3195205) (lf 101715094462613) (lf 101715094462613)) (node (lf 92484965266054652776169490) (lf 126458467762266) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14832738507) (lf 13355938164155175485482)) (node (node (lf 14966595743) (lf 3219847) (lf 14966595743) (lf 14966595743)) (lf 8120639513) (lf 990909030104334484) (lf 140203773452495))) (node (node (node (lf 1105927) (lf 140204310257855) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 16912539772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705583) (lf 69825364418639)) (node (node (lf 12013707411) (lf 3424547) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 119858847760436) (lf 15906218155) (lf 15906218155)) (lf 12027664488512300269574) (lf 131407143526599)) (node (node (lf 10404368998033204142098) (lf 3359067) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782356) (lf 128658296356966) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731143) (lf 59930565189709)) (node (node (lf 2617548835) (lf 1089543) (lf 2617548835) (lf 2617548835)) (lf 1116994424494424216) (lf 8120967255) (lf 17248690353))) (node (node (node (lf 368669) (lf 8658067553) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 1187926) (lf 101716168335525) (lf 101716168335525)) (lf 1144019320927797406) (lf 7181475939)) (node (node (lf 99516071190675) (lf 3326251) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (lf 127557309087880) (lf 1621361843598311464)) (node (node (lf 1946378261) (lf 3539301) (lf 1946378261) (lf 1946378261)) (lf 11437233557518980268054) (lf 1712335) (lf 139104127639725)) (node (node (lf 15235113123) (lf 704517) (lf 15235113123) (lf 15235113123)) (lf 105015911276715) (lf 12765570287405265141786) (lf 1728691))) (node (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 17046839422) (lf 58827831894059) (lf 58827831894059)) (lf 6644392003) (lf 8634112179769926238370)) (node (node (lf 84022336846697872777953286) (lf 3522871) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288703017) (lf 125358553464916) (lf 3288703017) (lf 3288703017)) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 14832345237) (lf 3482023) (lf 14832345237) (lf 14832345237)) (lf 31339772813353) (lf 14698569923) (lf 69826438291503)) (node (node (lf 99517413499043) (lf 17046683653) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860061) (lf 53332555816989) (lf 140754200477880)))) (node (node (node (node (lf 1597587) (lf 69826438225983) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 14630838362) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1135011022027194524) (lf 1135028616763637916)) (node (node (lf 1319057) (lf 3195157) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 119858042454056) (lf 3020251173) (lf 3020251173)) (lf 15369543875) (lf 1062977070777794724)) (node (node (lf 720660063086346376) (lf 3162443) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148170899) (lf 139652607492186) (lf 12148170899) (lf 12148170899)) (lf 15906513101) (lf 130307900137643)) (node (node (lf 12819095703) (lf 3441021) (lf 12819095703) (lf 12819095703)) (lf 136901614297269) (lf 120960574849172) (lf 17248936173))) (node (node (node (lf 581639) (lf 1153061708849987774) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 10201735192) (lf 1384489) (lf 1384489)) (lf 96114251522628260181950494) (lf 140202699612319)) (node (node (lf 14161207443) (lf 3162407) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 128654940913716) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 131407143297191)) (node (node (lf 102814874558611) (lf 3539291) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995749) (lf 136355146301546) (lf 103915996995749) (lf 103915996995749)) (lf 14966989007) (lf 68726792429645)) (node (node (lf 3422871587) (lf 10200743941) (lf 3422871587) (lf 3422871587)) (lf 34638576115739) (lf 6510256153) (lf 1153052362329948336))) (node (node (node (lf 1286289) (lf 17249067257) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 1187936) (lf 128105521160359) (lf 128105521160359)) (lf 8657559601) (lf 6913024067)) (node (node (lf 99516339658901) (lf 3244337) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 12482953274) (lf 11879702695) (lf 11879702695)) (lf 58829979623499) (lf 15638257893)) (node (node (lf 6241394717) (lf 3457383) (lf 6241394717) (lf 6241394717)) (lf 105015777091735) (lf 6107603027) (lf 16980484301)) (node (node (lf 55528088969251) (lf 786437) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844221098) (lf 121510733373595) (lf 16712130743))) (node (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736881380318609451) (lf 102264782405656) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14161584323) (lf 59930430971941)) (node (node (lf 100615985504407) (lf 3522875) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879686313) (lf 138552693194836) (lf 11879686313) (lf 11879686313)) (lf 1053955576194228418) (lf 1908905)) (node (node (lf 2214846491) (lf 3473779) (lf 2214846491) (lf 2214846491)) (lf 3825655833) (lf 5704933397) (lf 16040943823)) (node (node (lf 125905692598437) (lf 1187975) (lf 125905692598437) (lf 125905692598437)) (lf 8389107757) (lf 68725987057749) (lf 68726792364093))))) (node (node (node (node (node (lf 548871) (lf 1711436585126035516) (lf 548871) (lf 548871)) (node (lf 8412526037914533249156) (lf 12080021511) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 103916399665325) (lf 105180088500219139439820828)) (node (node (lf 1433735) (lf 3244301) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 125354526933016) (lf 129204227498147) (lf 129204227498147)) (lf 14161633475) (lf 13134568224772871192612)) (node (node (lf 819742003734659206) (lf 3408193) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557187619) (lf 15435874390) (lf 3557187619) (lf 3557187619)) (lf 5167996997) (lf 59930565173323)) (node (node (lf 4228112411) (lf 3408249) (lf 4228112411) (lf 4228112411)) (lf 3825639449) (lf 6241820693) (lf 17114718415))) (node (node (node (lf 172037) (lf 1720444884026638398) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 15435874311) (lf 127005338443943) (lf 127005338443943)) (lf 8523341883) (lf 69825498701915)) (node (node (lf 5570207763) (lf 3277079) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 136350717116456) (lf 4094009381) (lf 4094009381)) (lf 15369609413) (lf 56631493189671)) (node (node (lf 1269787) (lf 3342673) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 16912449632) (lf 12550824083) (lf 12550824083)) (lf 1695823) (lf 1071986469458690250)) (node (node (lf 6509830175) (lf 3383707) (lf 6509830175) (lf 6509830175)) (lf 136901614280873) (lf 52232641470535) (lf 17248936145))) (node (node (node (lf 1122313) (lf 70927023841377) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 12214255633) (lf 57727649128485) (lf 57727649128485)) (lf 140200551866527) (lf 6510338141)) (node (node (lf 29138736029715) (lf 3457321) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 116560447045686) (lf 3288719403) (lf 3288719403)) (lf 14027382921) (lf 9076870068535266164902)) (node (node (lf 120409073901723) (lf 3408225) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571348) (lf 139654889193596) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966972615) (lf 16980484331)) (node (node (lf 11476967587) (lf 12080685108) (lf 11476967587) (lf 11476967587)) (lf 11584834533905444192282) (lf 51133398278219) (lf 679987))) (node (node (node (lf 1679493) (lf 3195139) (lf 1679493) (lf 1679493)) (node (lf 8560081976655523119240) (lf 15704342545) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806492702015035408416) (lf 15369789635)) (node (node (lf 7822122132367603810436) (lf 3391797) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 128655343566906) (lf 16040452267) (lf 16040452267)) (lf 12175328519692063703115) (lf 16712016103)) (node (node (lf 10537361557) (lf 3457387) (lf 10537361557) (lf 10537361557)) (lf 9076653869361651925158) (lf 5839151123) (lf 1957999)) (node (node (lf 55528894308389) (lf 15436128358) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 999920078253801626) (lf 2039929)))) (node (node (node (node (lf 1204357) (lf 141304224522429) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 12482723847) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 139103053766861)) (node (node (lf 1695919) (lf 3162383) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 138548666662936) (lf 129205167055019) (lf 129205167055019)) (lf 55530505150531) (lf 130307766132933)) (node (node (lf 2214797335) (lf 3547567) (lf 2214797335) (lf 2214797335)) (node (lf 3691405331) (lf 17046683734) (lf 3691405331) (lf 3691405331)) (lf 7315628109) (lf 13355938164705535475786)) (node (node (lf 10805829787) (lf 3506553) (lf 10805829787) (lf 10805829787)) (lf 66524279119897) (lf 121510330785941) (lf 131407411994799))) (node (node (node (lf 1220741) (lf 141304358756543) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 16643981319) (lf 127005875298467) (lf 127005875298467)) (lf 8523341871) (lf 69825364451415)) (node (node (lf 5570256915) (lf 3277083) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 102266661453876) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 13208364209916567142438)) (node (node (lf 50031738740763) (lf 3408215) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 136354743648356) (lf 33538661834789) (lf 33538661834789)) (lf 5302214727) (lf 1071985919098699946)) (node (node (lf 88521290514576) (lf 3506559) (lf 88521290514576) (lf 88521290514576)) (lf 1116994424628740264) (lf 6510272597) (lf 17248919729))) (node (node (node (lf 237585) (lf 8658083937) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582280) (lf 14227767313) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1144019321196298414) (lf 106390194929471084095471648)) (node (node (lf 46732801187861) (lf 3244331) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 125356540198966) (lf 3154468903) (lf 3154468903)) (lf 127557309087940) (lf 57731273498665)) (node (node (lf 981886983818403986) (lf 3391845) (lf 981886983818403986) (lf 981886983818403986)) (lf 1499191) (lf 1712209) (lf 130307900350669)) (node (node (lf 12013854883) (lf 12483338298) (lf 12013854883) (lf 12013854883)) (lf 103916399648939) (lf 12765570287955625001034) (lf 2023603))) (node (node (node (lf 918828892453732484) (lf 3293443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 16912449553) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 15504007331)) (node (node (lf 47832447000599) (lf 3359031) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 14227783764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206375243971) (lf 1908965)) (node (node (lf 12684894365) (lf 3342701) (lf 12684894365) (lf 12684894365)) (lf 9076653868811560468630) (lf 14698586323) (lf 69826438324303)) (node (node (lf 95119098552483) (lf 16644087928) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 53332555817045) (lf 141303956185273)))) (node (node (node (node (lf 1335431) (lf 139104060407996) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 704519) (lf 56628540137507) (lf 56628540137507)) (lf 1135011022429913260) (lf 1135028616763703500)) (node (node (lf 401425) (lf 3293455) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 102265856147496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11953940561512599404548) (lf 1062977070778040484)) (node (node (lf 101715631349911) (lf 3227973) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282405043) (lf 128657491050586) (lf 12282405043) (lf 12282405043)) (lf 15906480331) (lf 131407546245323)) (node (node (lf 10671579287) (lf 3375485) (lf 10671579287) (lf 10671579287)) (lf 66524279021593) (lf 120960574963860) (lf 140203773452463))) (node (node (node (lf 73735) (lf 140203773386943) (lf 73735) (lf 73735)) (node (lf 8486322021408760414342) (lf 17046683655) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216705567) (lf 69825364418591)) (node (node (lf 14161191059) (lf 3178789) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 12080382004) (lf 11879686309) (lf 11879686309)) (lf 13893165251) (lf 131407143526567)) (node (node (lf 87421711769747) (lf 3391835) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363446580124630417428) (lf 136354877866086) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449862223) (lf 59930565189677)) (node (node (lf 2885984291) (lf 1187845) (lf 2885984291) (lf 2885984291)) (lf 1531963) (lf 6510272537) (lf 1153052362330144976))) (node (node (node (lf 630813) (lf 8658034785) (lf 630813) (lf 630813)) (node (lf 101716705222823) (lf 14630469649) (lf 101716705222823) (lf 101716705222823)) (lf 9371806279240076607646) (lf 6778806339)) (node (node (lf 117108257235091) (lf 3522861) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 138550679928886) (lf 7449468967) (lf 7449468967)) (lf 127557309071496) (lf 1621361843598295080)) (node (node (lf 4093878299) (lf 3359079) (lf 4093878299) (lf 4093878299)) (lf 11437260579666835849238) (lf 1712333) (lf 16980484325)) (node (node (lf 8338730055520019054755) (lf 1089622) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276699) (lf 122610379350227) (lf 135255098540210))) (node (node (node (lf 647175) (lf 3449251) (lf 647175) (lf 647175)) (node (lf 58827831861283) (lf 92369177608216) (lf 58827831861283) (lf 58827831861283)) (lf 97322144410151951708749891) (lf 1876069)) (node (node (lf 84023517438318590189256710) (lf 3359035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 126458065109076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314800843) (lf 15638241449)) (node (node (lf 14832607389) (lf 3359091) (lf 14832607389) (lf 14832607389)) (lf 31339772813337) (lf 14698569875) (lf 13503516619794991923246)) (node (node (lf 125905692565667) (lf 17046741118) (lf 125905692565667) (lf 125905692565667)) (lf 4094074925) (lf 68725718605909) (lf 136905708339384)))) (node (node (node (node (lf 1597603) (lf 1720445434923434078) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 786439) (lf 96218610196643) (lf 96218610196643)) (lf 1564735) (lf 9298154428528259072156)) (node (node (lf 1450129) (lf 3227925) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 11275075624) (lf 7315234859) (lf 7315234859)) (lf 117111747289283) (lf 1892455)) (node (node (lf 828750302635278484) (lf 3195211) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550856883) (lf 15301640288) (lf 12550856883) (lf 12550856883)) (lf 14832738501) (lf 131407411962059)) (node (node (lf 14966579351) (lf 3473789) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 5839151127) (lf 16040960209))) (node (node (node (lf 1122439) (lf 1153061708313116862) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 11274616849) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309487) (lf 139652943790286)) (node (node (lf 12013756563) (lf 3227943) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 136351522422836) (lf 15906218149) (lf 15906218149)) (lf 1035941177349128326) (lf 9076870068535266394310)) (node (node (lf 120407060603027) (lf 3277149) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447573) (lf 138554169589866) (lf 103916265447573) (lf 103916265447573)) (lf 16040730831) (lf 68726792429613)) (node (node (lf 3422904355) (lf 10201636888) (lf 3422904355) (lf 3422904355)) (lf 11584834534455804051498) (lf 8120868889) (lf 1153052362061512880))) (node (node (node (lf 1417361) (lf 17249050873) (lf 1417361) (lf 1417361)) (node (lf 101716705222821) (lf 15301640209) (lf 101716705222821) (lf 101716705222821)) (lf 11806195463340117327904) (lf 6913024035)) (node (node (lf 117108525703317) (lf 3260721) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 119859250413626) (lf 12819243183) (lf 12819243183)) (lf 58829979639883) (lf 128108608659625)) (node (node (lf 4093878293) (lf 3178857) (lf 4093878293) (lf 4093878293)) (lf 135802102669479) (lf 5704933443) (lf 16980484269)) (node (node (lf 29140078338083) (lf 1089632) (lf 29140078338083) (lf 29140078338083)) (lf 855787295844221082) (lf 122610245001371) (lf 17114783975))) (node (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (node (lf 96218878664867) (lf 116558433779736) (lf 96218878664867) (lf 96218878664867)) (lf 15235326147) (lf 59930162274341)) (node (node (lf 100615985488019) (lf 3309885) (lf 100615985488019) (lf 100615985488019)) (node (lf 797232803100295312) (lf 139652204838996) (lf 797232803100295312) (lf 797232803100295312)) (lf 1053962173263995074) (lf 16712016041)) (node (node (lf 2214846487) (lf 3506547) (lf 2214846487) (lf 2214846487)) (lf 8120639543) (lf 51132995625029) (lf 16040943791)) (node (node (lf 125906229469349) (lf 10200743943) (lf 125906229469349) (lf 125906229469349)) (lf 8389107741) (lf 68725987057741) (lf 1711438235534458972))))))
set_option maxRecDepth 524288 in
private def p2453679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d943e04ca38cc61a625c5c6111715328625d86be993f1f442cc4c9d8dc61b02646c0e1023d23b64768c8d0fd1325e15f806e98bb1e043604c3193d21ccc4f04c2f857a01ba606c42d10412f6e328820d0d81254e1d487f48b530ea43f940238b5227b401189530fba0dcc4e4495392a60e1461749b791ce1ffa4a9c3710fed239e5fd8996804716a41b88c5d137a2714473802313a226dc4ea48e793da16a41b888798df21fda2d4c9ed0b522f6c4e28c5d137a00a401388e7181a1f743ed89c913ca0c0c19b88eb10f2254c3fc86cb17ea1bcc4f04c0d98ba26f45ed89c50fea239e014802707460eac4e489c106060cdc4738875118630c43f887db0fb227944fa8215085a3032638c77b177d30c601480250d9630c22d4c9ed13aa277463889c90fba16a45ed89c50fee217c64b4c9b90fa269462f4c7190862f6c4e28029004e0c0c19b88e510fa269464c8c708b53210c5ed89c518ba26f4014802707460eac3f587ef13922704181833711ca21f44bb89a510ba27d4613842d0b52303441087c9041a08543b386510d82279264cc629184d325e014802713e20fec64b8bff067530de4d3894c984f10b44114931931624c2496c9a712592f6e62e89bd075203b461b8bdb13ea1f643fb8c350dce309c4e089e5041a08545f289c8986f0ea43fa87f90fba1f6c4e489e50dfe30dc6134bdb98ba26f41d480ed17b627243ee8be50fee08346134bdb908627542d1842d1046269443e894d192e2f6a618cc3104992f6e62e89bd07521fdc01189d1136f16bc4ee40238f9e26dc01180e117b60d1c63dc2bd0691309e36586f30dce31ec6134c978d961b843768c9713c931ee4f28c7b13c1325e5fa89e0992b1f2c0ff86f10d2d324e3af84111025324633287d6991f182c40b452d87d60f02295c52b0a59323643d89909917250c44cc07d10e62262644c7dd0fe9321e1f883c0990b158c31285d099071f4c3944c818ee6207a63fc39d0fed317662e89d498fb102c40b4c7b98ae2fd263cc14907c931de3ac806e919321ec46448c59316231263acbfb129931ce634880298e321744fa4c6f929a1a125fac02b00522fd2636c75718d712a434a4c458eba3112634cb6311d1319e32986a898cb194c3564c6384521b02630c31f08860f7a62fc629104531762db89dc98b7241c2344c598fba310262bc94f118531563ca8838928b207c5fd894498a70ba40484c518dda1fc2627c6e10fe131361ce87f49897311c4834c498b162742296c52d103d309e01480250d961bfc6134c479336239a4a7c99b129d31163af806e988730e43f44c418df21fc261fc4a90d3130f63b486b0987712942c9498991de269c482487790ee2622454c993115130e64c4898b121130de10a89c0986b1bfc6004c33904614dc410489180fa04d444888ab932a22aa618c2150dc22792617c6fb138130b65fe8822985721f44d288229853102c1ef4c27849a2702612c4ab00dd308e3ee8317073a0da2610c3eb1005231e43c88c6983f1f2447289a712ed30763c087b898371d8c0374c198f0220ea60bc803182b261c609c99b133130465fd88e4981f21743f84c0d8052009c181833706a2302e5b888e49097212c313882297e72fcc4634c098ece1b02603c4f90bd5301643d88ec9807261c4cd88e7066d30061d387f697ff2e744754bfd930a2fee4d389a497f32f744c24bf78be6200a5fac6530d092fce4ba898c97e30c8c1908020917f260c45f4bef877e23de43e88f697db00a4013833697d712a426b4be98e9a204a48dc98312352f9e32d87c8975b2eb44734be5862e1f741ce836a91a325c44684be3860a0fc41994be1908a1fa25efc30306ea085419b86ad11ca2f764d3895697b71f3c3e685970b320d1c0bb8bd98a3e01ba5ebc6530d052f560bb861d0a2a148c3964bb78a2a2eda085c303134a26ac43e887711ca2414479833508c6042c1a94bd3858e09e25e8c6990d2e14843ad806e978315245e04bcf85221cba5e6c7790e5d2f2e3ed87d6979321144104bc78caa1ccc3874bc58caa1ccc5dd870f1787265c4b1c9a712c52f061768090977f1f6442e8838977b19bc0104bbb87f621244004bb98caa1c525dbc51710210f463ea83d10bc92ed642d883c9767216c5d8c78710712ebe4a78bad9336261a5d5c0f301e22ea24aec97512b92ea610b821916cf2d9c0064ba790b620e25d2c85b10752e8e0bb83de97430f7c0d085e4973f05242f24b9d90f2254a5cdc0ef06a52e6610a8350972f0f7c3e7883a972b21d4473833497271f7c5c8c66b0fad2e3e3e58726971b1a6c34a86f504052e2e307806e9713103c3a94b87864a0c9c0104b858e521cbc160851700dd2e0e42d881297031d1c40b4b7f841a07640eb4b7d90b62042442c89110d3016c434888490c7218c0064b7b8ce213e43964b79819e2dde006805b10c6264c4414b7586a22dce4c28b71934e23ba3a9c7550ea601ba5b7c4f70c76178a5aec7d30f9e2d725b6c43310412dae1fd880096d313cc2454b6780fa219c4ca889096cb224403e4b6390ee26725b0c47f08f61c9a5afc39f02452d7611486c496b703842cc4b5987262a525abcb4f16ab12a42c94b5386fe0e245564b51960a16d458f4b4f96962d3457785b515e52d362dd85b116052d2e57d8b0b0b5e2c925a4c02f0166059c0a5807f00dd) (ReplayFast.packedGroup 6 0xbc019859a9a6b05cc2cb48a780fa03d444a8971114d33261828332934b110c1b7461f8c3e33244d24c0f8fb2303a4d2c9a51af2313637c8c4c99f71ccc3ff49a58c3e2694664c60b19f5326652a8bf18b5e29425c3c9bb13fa33224d2ca5d0dc23264335861f0fb6295443a805d137627f403085ed14e218842b787d71aa62e1c5f88d430fe2210c69a8a750c5226926a9c66b09f217ac6a183db179934d664c87db10ea1e2c6a988389257262c4954cf98f1620e264cc6e10fb6295430f805d00c217b46bf8a710fe2210c52e86210ade32644d4899b1332359c5228d350b6e28f264cca5d10ba29d431488430fb6317c64c8cf9084e29243318a4d1b030c7c3eb4d7f90be1fc24a8c98b12a135f62168d729af71c942f54d7980ba01843104d738606359c1b98d729aef1bb43fb4d1b8ca61b3c68d4d758cb61da46874d73933a23cc1a948f5921e23d26b7c01d0172339a6b2c72507c9350e03f805d1a0b02fc0a54bf1937627f45f84cff862e1f5a679c7670e51316642d87810fbe20e230fc61f1aa13136050809b13fa020c26a84d7093612fa5fecbfd103d23be6b288229017028404f87670ed21ef43a38a688c3f35bc30f8a6110ea017c02e8d73101629d43ec883d0fea1fc441c83710d961e046a186fb0f362994520881307ce313420a8a450886079c5248303042a0ccc67988ee901735bc52e8a590c4e206c6b9861f14c235d46278a650ca6213c40f89ab1316256c4058cff18b22922405c0a1013e0204041880b1a0a1f0267fc6cb0df633fa627c7db189d35d6050809f0ece1ef468a874714ca1da45344d7390be35ba6b8cd09103d35be02e80610c3935b6050809f0e621ccc3dd877914d135ae60a87e89ad30c646484d5b8db61b0230fcd5b00c201746b4861e97d71bcc5f54d698dde2faa6b3c3fb1005345e20f842d084e345a6adcd5b0dde202a6b2cbfd0fd133fe67f86aa9ac713ec3964d5b80ba01843ab8d5b0cca18646b0c6ef18d5356e3ab805d00c2356c33186d90d2a12a430c4d5b8eae028404f808101061e6442d8d5a9abf198c0ff86df0d31357621388208af3006c00f85789ab71bbc3e04d598caa1a0a5d5c35317560d42449c89300f9355e36c86949293252c4a44d55803a05246734d5390ba35465368d419a8229725e1cbc30e21352e3ea84f916f60f6c2f54d4594da35062da8a549a6b027404d83a91a6934fe398869692af0f9c401487d87e2200a418c8310e4d21d669e8a5510ea217452e85b514d921d669f8d411a7a33ec2f6887d149221d453686f90fc21fc243aca71013e21d43bd8a6912ae32945f5c0a101362faa4abcd4512ad21d63f080a1013e1efc4ab898710ea266440183eb149a3526221883a92af1b2c3f483931a9121f62f68cfb1a7a350469f8a710142027c43e8a6d12ae1efc3de8d4b0e62261c43a89990ffd255e538877b14d2255c6a58d45930e21d44cc8d450ffd255e050809f01362fac652487d94e21f646a787670f021dec6a18a6514d221f452086fb0fe121f610a87f10d961bb43558a6112ae1ccc43e89970ffd353e050809f1a9b1be43df4d4b8d961fa41c08d498dfa29026a3ca690ef61ef269fcd4114e234fc4298a6c9a8b1ccc3778a609a871e043bd8a650cb629a269fcd3d0fb234fa6a0ccfb010601fc30586409a7f210c6204d3d810601fc3224ccb8ca6332a69dc80303ce34e64d18c05066526965248a75010201fc22a8c27134a21f44cb880307ce0fec1f58a45149a34de18c83de9a6b03840924d3391ce200a698c7ff1a5f239c40f4d2d8d96135a695cc13128d34a618183329a4f049c2e84cf7895e33da690c0c51a4123be477895706a21aac20f87671075349606d834a9a470ebc07083b29a4312342cc4d1f9a021f5a68ec1e717ad30de61b88ee9a37079c3424d198e420f9268bca4d14920c7c1ef480b8142027c3df880b0f753456050809f10be344e37087be9a231cc43404d0f842a1aaa686c3511a1726ac479c98b11e534264d58d079316256a682c7470f31340e33587269a03006c00e867499ff08545204bbd93fa26ec3368bbc99fb079c19d4cfb94aa29442d78a5c816f01744dd80b701d13136040807f081631342264cf98142027c030805f1086217c40f87650ece1eea67bc7670d5133d64278c9899e7269c4724cf187ce205a677c3a70fe533b65d7868299d708bc3644ce9845e1b12673c4fd0bd5339633a87d699c726c4486c46310f721ec4864ce18ed21aa266fc629103d2d8e5b1895099bb0e7418b834499b71da43554cd98bda166a66bc351047e118266ac56510c5334e0778cd188420d4a667c853199b1ccc4004ccb842a1ab2664c31b063a0082663c6550e6a124c3404867932a219a46ac1ab08d12216442807c90e72354271887312413316181835299871c54388850909c530363b48c0c9983032c19a4cbf87d2118a65ec38919770c141f4833291071bac35f48659106016a431c86510c532e61fd8853100525ce06683348eef01f43bb8897128225ca138c27104ee17442e7812d0262138426e8b76996f2ffc341491d9326247220cc47b0a2612b220bc41900d2105a65ac56f0bc932ce40a88130c2a3112658c6530caa2cdc3bc8b3c995f147428c8694995b1e1411686c099572edc27d4ca98a3e12b2653c7850f7d329602f80610142)) (q (ReplayFast.packedGroup 6 0x1c9a70bc5710ce21f5a70ac19f0201134625284d09463337c5184e13833e041a708c66d0d7d383e7078a9506fa29da707c39106f629ea706cb1f0b822a1a705cb1f0be62c4a703cacf14222ab26c1c5f31605337e66f8b030b722a124dac9b51b061ffa6e9cd991b6b18742c94d998b3205d42c94a09863a15cc3eb487590ea18245044d8390020fc455b85f31569347e157872899bf16d42e08a80947326042da8020946b24dc2f98980940b006c18e8a0494632c9458585b7151928b655b8ab30b6a2afa514c06b0295289602280430d9128863298a1d842a24443568a198b560d524ddc1c71375285653c83a3155928460f38be2941b2b3c1d18a869413176430689eb00dd281606d8a0186920d1c15e8204936b26d43ff49fd8dce1fda4fdc305070a27ce0f3833293d71c9c15a872e939f06ac1c8846893770ac410149b9931211824dacae10be62b7a4d3c1e517ad266e3678d82932b211c66f402193ae00824c9c9d31325262e4e5898a930727cc4c1498193be26024bfc9ef12fd25f64fb897c92f727ac4bd4977938e25da4b8c9bf12e125ae4f3896a9297278c4a549419386250249dc9cf127524de4ed8936926b1f8c6da4903937624d2048c9b9120500fe016803e806b26d401a404d8062374a01bc02d0099009604980370049006600c8090802f005c0484015802a0242010ca190041264e50a8020931728340104983946a00824c0ca21004125fe518802092fb28e4010497b945a00824bbca09004125c6500802092d728a4010494b944a00824a0ca05004124ee5088020926f2874010493593fa0082481c9fb0041021e0438020810b02140104045808a0082021c043004100fe01f8020806b00d4010408981120082020c0410041016e481805a801b240c006407d928201f2437c94110dd228e4a088a2911325c4444487192e221c2436c97110d9237e4b888de8adb260c2b6486b930621aa45cc983117122964c188a4913f260c44f48819306220218ac995062924a64ca896a923f265448f48cd932a233244ec9951139232e4c988ca917b264c45e48979316225a23bc98b08ed070e4c581c29223266c6cc490f933624da47cc99b11f122564d3889491fb269c49a42ad921e0ab2471c90f11f9235e4a5893a8f9326043e448b592fe1f2244bc97b0f9122564bb87c8911b25f43e4456d925215b223bc91108ed0c564718314855b235c15641c3916a070a03ec89700f9222644a807c80b7223402d4887910e016a438c88900b50036438800c90df21bc006486d90da0032435c86b00192f3e3398bce82170ddc0854ba980762ea205fc0bf1a3d35be2bb8d6e9aab15dc6aa4b578fce2d5a6d1c6531b45329604f8ca4987b196c61e4dcf8756375260cc7df183136ae0228daa88a31b742284db5864236d26dcc3ab1b9d34763f18e06995b1f8c6dc4c29863230a25e6c6cf1a3915463378cac81ef00e407b44b58cd62f3217bc09705ed06b604a81ac81a7009c06941eb805207aa0f6c02903d903d601c80f4843b00ec10e421b8076086a24bc03d096912560158496809300ac24a4025804a012204cc0990aa1034601380d09ba70ac46e94ca9806632a225fc045097d039601780e481cf00bc07340e9805e03a217fc09f05fd013601f804c836302740d84bd385362f4a5e0c045178104060208100820b010408241038082040a11cc043047108ce0218232820f010408340eb805e03aa105c031041506be04e81ae846f010c11b423b808608ea11ac043046912b601984ac841300c4104420580620812103c031040d080e01882029af3144c6bc441980661062704c6f50fed381e18f8db89c0b06ac1c384629c0705dc3108e0180da10726ffc4f70bc52f9e27b872c92f3266c4bc8be68a7f1ee429f87c09bfb13dc2a6497586ee2e6a4b3c97512cd37ee02581249bf30ccc474c98b11d125964cd89649bef1f7c41d4df58fb220ea6f9c19b07bd37c63a4874b00dd37be14483dc911f223c03e4ded856a0a526f5c6010806200a6f4c2d905ae0d4221dc43b1bcf18b44114de582c20cd2445c05b1282222a6f1c5f315e1378653f85b915dd219e433800c9907320c1ee4ddf80b6125444389179306245a6eec2cb05920d426edc28f07b937661f383dc9baf031419a4915932a24526eac6ff0ff1374e0e382089ba3073c0e683dc9b9f012c0914dcd8be61ffa4ccc99b133220026e5c2b107b937263b388409b8f085c32f86aa9b8b1da440f4dc385220f726e0c31907b936fe2b18af09b7b129c34a4dbb87ca0f740b48b8498ef1d6c63b4d1f8182347a6dcc22906cd256e4c5895b0d5536de1858433078136d6117836e9b6715bc3058815196a36c62f182c102d22edc03744518cc6113e25d86c486db1144045844e86cb0db43e7836498c71f8c6314daf887636b631b882299d319bc3f18ce89b5711045e04da9975a0cca6d3c6150c2601ba6d2c1a108a5368e36687e917f21ab26d0c3eb15cd367e42a8d669b3b0dec6cdc30b08420d42677c6fb19dd36664bc87c89b2f21746274c538086314a6cac789088a20ea6c9c02f006616626c8c6ed0d39363e1828303158936363cd87f09b07079c6c18d1c9b1728c40484d898fb22c2a6c3c5e50bce121c27e4d858ca6195459a488f9326223a6c1cbff066535e623d84fc9aa700bc0b98c449a87) (q (ReplayFast.packedGroup 6 0x20544088db10bc93b1618285c3084e0fa41c28ec510453b060528ec09e071d4c4094eff876e3bfc6d94f018a8635e277fc60b102a204416083b700ba105277acef5078136ce305881510220b042b78d431b663bf40b9806f176e17a40598e309dfb15bc30585969df7248c04c4ef98ef21afa77bc7570d2d3bd647189b09daf16ec5a247c3860a3b5a2c1c3370f86160c3424ef386461f5a605cc0b13f53bc636988ee9ddf15ac43548ef884e0e4c4774eed8e86016c4b74eeb84f623444504ee994c6289c4424ee783ce3b8a772c7e9130e3b8e4a78c470d0a348419b4edd9dba1a5a770c6610ad2244276fc21304222d9a76ec1d919792ff65fe87e89db732f412384609db31a6434a82bf04053b5e1f68e7f83c60cca636c91d10c90a6e73f829b1d2e2d3c6368ed596523b4e5878ed18b5e2bfa66bc8fb127209c41df4c6d9cd2335c5778b011566157418286ed18da2c2475589db160d335e3798cd715623b3e2d78ab699af31b47348305189e335c2ad85af16463aac5904cd795e22bdc57c85631d55325e1b88305076e0e8c5658e25084e0fa44d589b111d223cc43d8cd7199131b6332874d1022204c34a851f02ee186214dce7f1cd231b414d8ac115522d1c3798c4f1d8e2ce464b8ad69d9b317c7028ecb90f626c264bce2108660dd410a8eca85370a6c4fb8a75192d0a6e73483b705362a4c55b8ab30b6e29e43798c4f0ff22aec1b883a3142a085471284271d97342c733429b9cd20c1414d8a9f16222c0c2b1842707d20e1441189ab11d2225c664865103b23b263ab8a598dda1a5a4edc7db0fe10a6e1828e6905362a6c71a89ab136223a4479887b084e0fa41c28461199208fc764429b8b6e0a6c4ed8a59192f12a437987f10f961f3434c86951b321d8464b429b860a15ec2b1842707d2317c4d589a9136223a4479889711f221ec1df83c1038204b40988ecb0dda1fe41b88461066a0b1c14d80d31142234432d827a9d970fa418286f30ff21fc41b887db0fba11846648aa315a208fc1a84ec986a21bb45648ec78fba1fc2762c9ab135226c447488f910f63b0e19a83c11c0a118c0a980a502fa3b0609a80d3113e22b275fc43306a53aae32d8769122226a440f4c6d9cfe3aac5168c6d1d7b2d145948eb78b6a2c3a636ce6918da2c2c54d838d1c6a26ac43b87e90d961b442548ebd160d31b675b8e691d82194471a89ab10ee31b47618ebe98db2c941c687e90d9631b2761c5b5136221ec75988f9188e0c142bd89ed145e109c1c283e91c0a0cd41e083bf199211840968131036e078c17980d31136232c431866104f53ade75b8a9e9d830c1475989110ac62c4475fc5b516313af63ab8ea38cc61a5274ec6d90cc631aa73fce691cfe2a8458f8ab916660c145a88b2f1c6a26ac4d888e911e621ec213838507d238146648461047e0d445678a0d191139fe1db8e7f1d463a72755cb27168616d45864e9d9cd23aac74e4ebb8d062d9439a88689d573aac5164eb9886e10d44424eb78b6a2a9a72ec38d1cb93aae7558e691d6e16d45a24eb79ce22a9c7368e5d084e326c4c24eab9cd23aaa751ce691d3a3a8c58e8a9d1ce22ad275ac0d310da2282758c6e10fe53a8e2b18ea3156e16dc53c8c4f1576194c7548ac3155a3ab41858e7a9d47158c1828eab1d622aac75189111d6726a471a4eb1860a39c44fd88e5112a194c6278b3a9d5f1be43fc4ead876e3892755cb291ce22a7a754c7dd07461fd2753c13116ed3a963a388109d47280c4e083050af6194c32b865915461f6c21383e918be26ac4d489b111d223e443d83c11c0a04b4098886311361fd4069837106693a8644f88869cff3a8473f4e799cf22bc249bca590032005400b89369d432d3c3ec8c409d3f0c144884e9d961e2a6c7388ab29d3716bc58f4e998fb220f274bcafd1d2b2c9c749c5af1619258e47e896304e21c4273fce7f1d232b84747cadb1d1b16bc56e4e8b9cde04ca744c3a30fe539fe73f8e8795623a1655b85af156539fe7348e7f15fe2bd47388a989cff39fc741cb1f0b5e2c12740c8a5112539fe73f8a9f0b5e2a6a73fce691cfe39c45874e7f8b5e39c45944e7d9c4239ee48889a89cf32c442d78b009cef194c4884e759222194c5834e73956a18945594e71884e27ec60888229cdf22ac5b24e6d87260e245494e6b9cd60e041c68aac9cd72a4c1bc8a9493f70fa44fd4e699cd239ac588862f160539ae3138629160139a65948b0f0c4a2c72733c30b06a13996141872a9cc72c942f98b189cc314f42a384d49cbf10841f584609b770a446dd4e5d8fd22d443698e5b953e39662da8a9a87070e0c54a839714f50e0e1c1838114ed395e3e6859108f617a272acad30e662b3a729c19b0299394659485f31639393e59986d31555393663b806f1c9712ac34d4e4985ce0bac0eb4e47845a1b22722c2911be21ca2721cdf10e4d390604785431c7f1cbc4f582929c7b1b8c35f4e3b833e041271cc1ab0c9d38de2a384be99b7196c66d4e259c4a38d621388229c5f38bc719cb410e662cca718c19b029538be5a08e23166538b66c28e2b8e661a02714cb411666389e1f58ccc9c4b309c5624e238caa1a02710c4331045332e5998aab1676332c56c4e1f8116191270ec031005e0d22321c67306361f5a31fc643011a18fa70dc089010a191270cc7a30f56) (ReplayFast.packedGroup 6 0x234453b83771e3523462b787f50b2e164c3e587cf0fb61f7472b80c501ae32d42f4894111a20ce27aac01712813c1e4e08a3f060a0fc478a8f07104626ac4d488e9182623e4664833510fa0f041df829d036e02942ff8887111621c445c88d3115e07b409a8ccd00f209ea783cf15140628fc18283f10c5a18ac7ae899d132e23a447b8bfb066a0f041df8821014a3c1a2b6c3850ad923462a181d90c8a075c04582388e1b005c4bf456d9eaa15bc2e1830507e23c54784899d132e23a447b8bfb17da33243e1833507820efc62f88211046076c05282d30c5a04d445688af113e2344069827b0e1a225c2b6800714a63d62784c30507e221f42f68f5d1e12208a78ac30507e23c527aec64710f93d565a78f5d06e20dd47aa4f159bd626744cb88e911ee3c527aec5c31eb73b0c62f8aee9eb318ac316830507e23d5c4ce899711d223dc5fd833507820efc41080c71e0d3d5e315862d060a0fc443e88010bfe2fbc434888b16ca25b47ab8821135626a447488f90afa0f027abc30507e21dc416983bf0e8223ec4748a1097df0c145f74ea19d42034a7aacc89158d3d4e5b188009ea31da459b4f4f8c522c2a7a6c7dd1aed3d2e384827a9e9316d45294f4789521a727a2c4a90b313d0e57d8f418ade165a79ec5b5145d3ca625185928afb0c143e1833510e20294457813485370a6c1f6cf2916510a6e182806507e2109c2be89dd14b60a6c03c8b030ab618dc7a0882285370fb454f85c31e7a0e1452d89dd060a0fc469f829b104134fe18283f10ee21dd41698b2316420efc33586e111f6238c47489a31992284440081d91a7e2c7a79eca9f0b863cf27a0c9ab1352225c60988f910fa20041df86030c0a1c240e0829f1116234c13d4f3d943e277452d83851e793cfe182899d132e23a444b88f707820efc0e0870d04f601540f1813501920ce279ec30507e23cec619829b935626a44748c1311f23c643e1887d0782180c14d88a910c93cee18283f11112223c4578f3b10fa2004301860510ca2fbe3e1829f17de239279dc305133a265c47488f705360f022bec30507e217f443e899711ee2fec1e083bf1042208c62f862d153626742e183f1070a0b4c474830519921f0c19a829b03b615f4457889711a21c3413d4e85819e0ce214dc3051e320cd4064813480cb0edc14d8065148a2b047428db315613ce632a8abc9e6f16f453c4ec98cb2195c433406585360edc0328b2714ba3b246d98af29d932ca454f8a5b143e0c142e1842707d20e141f688b113f6332458f81d91606156c79b88211356225c3288ec89e6f1bb477b8ec58cc619945908e898ed22c8a4a1c7dd1d1122c61c283e9084e0c144728c4711ee2fec48383c1077e2084411846303120b4c29b8153111e22644588943035a16cc31c40659d8a01947494f358abe15844334f338cca1a5a798c1cd05253cbe461824a80cb3b1414d80651e513c761f48f1c9e5b156c5874f298b5e2c3a793c42115b13c96190832312f90946049809704a13a061e08e6f824e179265dc2cd05ae092a032c06507d919861a98de91d0203da1f6c57b169d01961f6838507da39bc03283b71e521984314881d1e5a32ec4848f25102a0f9c325c64b08c53c967938731060a18441f4899b1e4a3112796c3b70ece204c4088611082a0ae437c87b88cc30fb40328cbb135638d2032c06503ce38d43148f270cc13ca602e805f0c3e105440a4f278eae2c12330c3b71026204430884150c52204c15c81e70ece2c1437687b880cb019421b8f2880cb170c330862b00c939be7378f271ab93cae32a8b089e4f26ac65dc8e9197539be6ae83ed1e4e18ac3168065884e26ac4748f1903ce170c03289b110f60fa423180951cde1d5c5114065935623a478c89a911f2078c0ed81e7060a170c1db881310220f9c30f8611066a0f041df8415019204d403288af115623444d8887b1356341c0ec846308c20254179823f048e2d9413d8cdb1446289c33186db17a13c9e40f89b110f63c9c21b8f209e5326c443d8f209e4f170c1f6881f0cc326ac4d488f9136221ec3304f25989e279a330c8e91e320c145f688f3084e0fa47388e0508c2332419a83c1077e0bcc17a823f03b6032409a8e67115a22bc468827b0cc221ac50589ff14461f741d186ed0fe519862af8661112d0fb61f68f238c522a6a78ec0cd1c0a312c19a48df8ce60a1c39443ed884e208c78e89b110f626a447c89ab11d20fa42138a03147e170c6648f2107da237a790c3e9034e118a1f6c3ed060a0a7421383be9e3f03bc53b48df935623a478c89b110f626a447c8305084e0fa4737846107820cd403d80a5026a22bc46f82f69e3b0dc41b98f1b99122a5278cc30507de033c19a4e6f936221ec4d488f9135623a4182842707d20f041df833508c2029409a82c71cdd3c5e00c801500853c5619a815507813c3e33187451e1d3c4e33287510d353c463318f0f8db21a5a786cc5f16193c2e32a87350e213aee32a87711d753c16182842707d23c12476c1e70da623b46644f09935623a477fc335018a165a762c29b0b863b145a38eff0c522c3277fcaa9070a38d4761c9b110f626a447c89ab11d20c1421383e91d853b161db8ec514ea36cc57f4ec59dfe2a64762862915dd3c1e16988909e0b0cd41e084611c0a118c052815305e6034c44f88929b63)))) (q (q (ReplayFast.packedGroup 6 0x27c4032824710be2aa24f8c24700ca27c442f8edb9d262bf24f8c3050af63b7476d8a3313e22c6c313842707d20e1441189ab135226c447488f910f6332419a87c3077e0f04451846103b604b409882f31dc13bae3ed89fc9dc3034c44d88cb10c63b8413d435b8cd61f743f786c106b608bc3eb8e170ae6010a76ec57b0b86109c76d8e591e193b6e123885f00c939767b185e296af1d1434a4247848e01943fd88609693317c54d4247969226ac4748877048e2c9c54f8b25071a1fa436586d30da22c7c59086630eae3b72123c247169d0b1e2bb8ef2848f2d242bd82470c4e0b1c72e424796922d5c1638aa716862c6476d8f6f166e0e145358a2f0af626c443d89a911f226ac68388e9060a1f0c21383e91e423c141e083bf08c2332419a807b025a04c40ed8247047e034c66d8eea9edf2a9c4d588e907d20e147388cc9165e076477bc6d90cc63bda7b4c5f51ed13d7659e8655165d3b6e4d8887b1147109c1f48e04858f2d245ab85c10af63b6c54e89b110f626a447c89ab11d20c14736842707d232f41e083bf08c20cd4150812d02620b1c17b80d31146238276dcb49135621dc4d8887b11d20e343f4838d084e0fa476d4b578b8615ec5a48b571cbb2a9c72cc3851d852d5e72c85c30af60e347614b49969e2d245928e351cd22c9c54f860b0ade0e345ab8f5d1cb93db61908f6b8ce61f5a7b4c12d0ba12d265a48e3481eb03d42d64f67921e17527b2c19b01853d8e0cd85e8916722244594f6184621b227afc167016603925a4cb491e9d3d660b3859a969318a45a78b4916192dce36882150fd22dcc7334b498c522a6c311838d084e39a418283b70ade182c7ac8d43196a178c2c9859711ca049c289816711ee0f045a483e700be311440b4f5d8c460c141db8987188e39a47acc56f0c16350c2c98597196a178c06281670166052c23d8513066a023403f83e709fa1d4c40b43ef860a0fba6f2c74d102d0fbe1f78de49e3b143c4344cc1860a0fbc660452d860a3c72086c26f0e510196032810d15862adc2968ab50be63d647ae89a89eb32adc55a8de38c4e38d2296c10d00ca2b0c55b8a930b86378c7ac89ab135226c44798d07182623e47ae8f5f155a0c2c2198dc70a5a2aca6e3c3f310020a7c1df452d88660c2c30085ff1486281c4e2886910ca22a4465852d0fea1fe43ed86cb157608541ac8cdb01e602a41e385a51b8e1dd4357452d86160dc41a980a90a59371e5b2827b0ee6371a7afc87b0fba3aa453c87f506e23ada7aecc1318413d660868ac3156e0a6c71a4f578e7e269a75fc30b1d7d3ade2138c889bc704345164c8987d617160d5846287db291400a8019002e25da14dc629156506167338aac821b019414d85c51556061455583f11ca221f44cb88f7060a322458e83c1025a04c41f68aff11fa267443b88f311d233243e18335142207640ed8b331cb62d147348eb71bc62b6408683529d6f29cc51b89f501a6226c4508b0f10c621c42b184db0b9d396e3f486cb0da23c6c59d4c8996523adc5a28c89152216dc5874de38fba3142644cea91e4d171614d80650b8a0dc46f18a9f153a3bfc2198a951cb632245534de3870a171264bc5fd1bc5171614d80650b8a2a7c54e84271dfd171614d830500ca0fc464b8b11084e3d5c4728c0511ee2fec4d183c11046171443e4f57884e3d5c1f88cc90f8628440ec81db163e3d744dacb1114b6277450f830507e20edc4da887d0e62143c2fd88871cd22c0c4118563135626a444b88f90ca20f0434b81310db621ac32e8b209eaf2c4418283f1164a23b458f8b4f1eba21f47ac88e511ee3d5a7aec99717f639a44114f5987e20c1419a80c5199207641db89b510fa1cc42f68f5917c21b2c2cb87d10d2d3d664c3898511f23d5e5fd83c10b8a208a78dc4a919453c1e7628696992f0a6c03284271e2a3bfc4ec8a1b14ae3c6c58c8c9711ca30145fd89a31eae208a64bceff14ae286c4ec8f151e0e0c141f883b719921f0c0ed8c9715063d6441189ab1352304c47c89b510fa3c241e083bf0a1e1564445857d112e234c03c8f4a992f3bfc64b899717f6317c5804c979dfe295c50d89d91e2a3c247ab87cd192e1fd2791c17102493c6e2da8b009e0f0c141f884271dfe276450d8a5715e217f443e899711ee2fec1df8821104630cc169862d1e753bfe2f9862710fa27e647388228adb1394490805b13f2003214dc56d15560a6c0c2c375071a0e2c56c8b451d522a42054c185015204d25f7c5ed0b2d0a6e14d856d15fe15bc555830500ca0fc45f7899d11d20cd45088b33018a3d1457f4bef95fe2aac2b788d1168a0fc443e8bef11d62e742f68aff0b2612345aa8c4f1666346c59d4e578ca61b3c3424bef8bda2fba468caff060a0fc44768b331e0e0fc44768b3311a22bfa5f7c3051dfd15b614d85c300ca15b454f8af30ade109c1c2889194b6277450f830507e2395c592893f133a265c47488f717f60cd41e08821104630cc0aa80a51a7e0624448493f860a0fc443e88010a1e2fbc303815902c20f0419a88e911f5181e3038871127d395e579830507e223b458f8e571e0f26744748335018a3d1272bcaf307e223b458f88d190fa17b45aa456d8536170c182806507e2109c2b68a991e0e0dc47918823135626a44748c1311f221f41e083bf0bda049c1378e59154e) (q (ReplayFast.packedGroup 6 0x2f745b888c919961aac1aa824d096637a407980ef04891fb63ee8ad906060cac3ed8b3b0fda1fac3e787cb06e23b445a38f8107562aac10a8f7f07f60ccc47588e5118e25745b88351083e10845768f7b1666194c4cd86cf0e62092c35582f10ece1ee27bdc6991db207dc4dd83dd07ca05a420e4ed18fba2b6418187db16761fb43f587cb06e23dec5558ed115da3e0c398875716660fa44cd4f8395563dfc59d8ad9042a0c0c409869507ce2ccc19986cf11d6231c4ae8f84808f011c6654ed1961e1fac53a89f71f06204c408840d1b4e3b445944f839ef62aac3ee8ad906061f6c59d837114ea27dc3988f8307ce103c4cd835b16653e0e7bd87cb0fda1f6c3f587dd0f9e0dc47c188149ef71f7456c8b0f0fd61f3c3e6837107563dea7c1c73115b20cac59d8a7513ee2aac10a8f7f1f062ccc3678bcd129a25545ee88c91f0b332c023824c9f071a641ad89bb02d60f8a7bfc1d903ce3e0a7bdc303065629d44fb8a9101de3dec7c28aed1f0e23c41a9841f1efe3e227c3ca911ef60cac53a89f7188e0cd41f38813102a3e1c7c4c5b315fd3e1e2cc8da71ebe0ad41f14f85860610841f48353172b2e544784f838d322cca7c0c7cd15223dec58787dd15b203bc181832b06e22d1c7c088e50b662dc457f83530b32366420f8f5f1f0610845764f838f9e0f7c1f282b308393e063ee8ad906060dc41fd8334808f12bc02384d29eff16642c98f5f1b4e3df61ef82b307c93dee06280cd0b322bfa167c2cf037609e27bccd3707c60b946f64f7783fe1a5a7bac3fb070a079c7b9c95111d21a0c7b8c7c506653dbe1ce839b14613d6e22183dc9e97141c024487f90fe1a0279fca5d002e00544c04f3b8cb20c1c44b4ef98cd63be2200c4010e7e2002792c659060e2442790c39d06cd25ee336866f12f53c66299818d16c93c1e0638309066930962cb859902ee309277fc04b09a538fe3e98e3e9de71b4c3f44ec3802e006402048ed871a23b2742c7790d81396e01780330b3938a63f187d69a7f12ac6ab4d2b8d0614343424bad975a0cd214ec1b7053a09ea678c1b903d9322e47d89ab077e1c144104c1b932e23f42e74b9191c6268a31ccc8b0c7121fe5ce888c8f87079c126435b8ec2306a169c25103ce297a14dc65511290916447887f004906162858b7680cb01941698ac3156e2e443e1829b084e2adc5498185104509061c88eb6830b26a46098c210be62ad42fe8ab10ade17fc2f683eb10020fd44d8887b1356341c4798951084e290c4e286f916aa2ae42c98ccd0e7e123455e8869048a061455d86cf0ca6395c355823f048211820c2c6f90ef20612122c4271486281c3b3818515761dcc3ba8e5716ca069c231824508c906164e387db1dd619ac360837106b608340c243f58c020fd44014b9185a60194560885f0f852d262f68cf0936b0854733493f8cbe084435547c385a628b22e2c4270b890b4e0be8aab05a60e143e148b19a56193a3e1caab0f862d141f88b29127e2ccc0f38a1111d630146238b9d1346241c43e88011c5217b472885fd0e622bfc2b788b1152232242108ad90b261f74246849b1cae3c945c88b3a9163394459485fd15fe15bc2f689f71162164c06b848d1cae2cec3ed87790cd61f5c5b0872903a6289249fcb29127e30144d1887d0bda39442fe8aff12e715bc5aa493f96523b4c55587c3168a2f8c0ec83f1060a234619a80c5112122ce43481a705e62d92458c5ed1e823942448c6f30952327c34c47c387e22ca41c688ed0b762ccc57f87c310fa2674474887717c6076472d47c396520e342dd8aff1ca215bc46842d382fa01945a3885f05a515f60d580d2871716ec57f42d382fa3af2123c0c50b3506b605180f682fb0c14032824705a6287c4ee8a5b153e217c59383f1084e0e143e18af302fa208c61988211a7e0e2c2be899d132e268c47488f710f63c641e08463031222cc0d6457d884e277452d817d10420e141f88a1f10fa20042fb8731116227ec5f18b1f03b21bb4783417d870a0fc418289ab135226c44748c1311f221ec78c887d0782118c2fb860302fa15f23e1c385084e15ec3e18f631122170c73447c38af60e142138a5b13ba208c73889ab13522c7c4748c1317c61f0c49f81d903b6170c4da438b87e20c141c5897311ca301447b89a3078221f40c485f71e7507060e08f4a93e323a419a42d393e20b4c7428a990bfa21f44cb8bfb084e2d22742c2d313e21fec1238065076e109c77f841716922a742b7857b138629041f88305135626a476188e9182623e41b8838706e621f440083c1077e29dc54a85ed0e62049c13787dd0b2e164c3fb80c501be1ecc19c81d9058601bc72cc5130bd1222660988f085a727c41f883051cb2109c77f88890bfa21f44cb88f717f60f044118c5f186620840c482d291133bfc1c28f5a85a7285c5298305132e23dc1df82d3078226744748ef300fa22245b288d3115e3cfc2b08f35026a076c7424f1598d221f2784c7dd10f125ce1c589729d8331a419a4e5993e20fc4182857b1cb2189c31684271ec63c841c28f151e1226744cb88e911ee0cd476083c09e430e2c7908f089ec715bc7344f218716268c43d8c889e1b1f74782c3a310f139662bd84271dfe39644114ef3804e00a419c4ee18be621f276ec7db0fba2b425f7c0c517dd14b61c3852c93e3) (ReplayFast.packedGroup 6 0x1d4600787509e07003c7814c2f801e30ba612c00f184936c60078db09e2f003c78b4e4d801e3932722c00f1c8936ee0078dba810f003c0434e1b801e386a721c00f1c8521d60078874810b003c0424041801e0102044c00f0111010e0078042808b003c0224a25801e28926d3c00f1b4d31de0078c769be3003c6f84cb3801e32ca622c00f18892e2e0078b8a97a3003c5e84b8d801e2e32037c00f00dd2e160078b848ea7003c3a94b89801e2e226efc17702d60f82238cc1312221ffc6f584710bfe17f46ef4ff98a2613ea7dec2b31f793c5632d88969bab0ac41494da982d6053265dc379060636a43f449ef868e0d2c1d3820493cf18dc218882493af0fec40441dd8ca6275c0ee89df13cd07765eb89a703b9279e76f8b6504960a9443449df842632ec35549d783ca07760ee8b76937f003c021804106020c0c182898b12761f844d2402d83c20c1c19b401387423752008c9e712fd003e0098011001e28e44eb802d13dd00c678a8be2805b00c44ef85b7137e0e8c0164ff78cd61e3c7dd4fd58f1620ea7dfc62f11dd3ede0cb81009f6b065c0a64fb38dca318a1fbc3f703d20cea72dc3e9060a266a065c40301960cea70ec6351901364e3b48820946b12bc6d1406388622212017c62f104500b6031802f005a3e8a0c1c5e30a961c9a0c0c1810306208a4fbc8410f4620f24f1c2e90469274e40089cb9826241a4e3c30912210b2616a82c8837b06f40da833285930b2423049c3861e1584488410f81462dda019c20d06ad00c64fb89c71396004c008800f021e0c2c49d8031130638740078011002627dc4e389cb021e0c2c49d8031130628d401940319b2600bc018840b069500ce0098011001e1fec4e180331325270e4ef800f002600444f189f7138e364c017803113a6267443b89c313de396c1a449d393ee271c6c9802f00623efa087c9f7138e272c6c9802f002600440078031021e108449d89df06960f9c205898310aa28d440189f7138e003c00980111396043c210893b1b2600bc018834b081600cc4e9898313be21541a489e3133a21dc4e189ef1cb70ea42de89709c3b21544ef410f8026003c0088d93005e00c44fb89c70692043c4f783a91cb625c2087c9e31f6e043a4f1c9f7138e364c1b88e1c821f27dc4e38d93005e004c008800f0062043c47988f5121226444e189ef06920d2c1d483e712e2118c0d589de9387364c017803113ee271c1a480130022003c3f489e313860e944f3cfd512e1043e4e580130022003c1a9810f121221dc7da897f13ee271c6c9802f00260044007803106923ecc4df83a512821fa44f1c6d313ce278a7d9c9cb002600440078fb29f6b272c1a989f7138e364c01780130022003c018834907523ed27edc5f710053e6e42f8c4e821f272c1a989f7138e364c017803106960f9c08749f79396277c7cd89f7109e10b47fb8ff9136221ec7ed4ff99396275c7cd89f719ea277a7fbc9d713be3e6c4fb89cb1fc723cc4d58cf49fb7272c72d89bf06060dcc031802f005a0d4c0768fdb023939fe1fb8e7e85430fdc19982a108c13f6e0d281af0326063c7ed4f9b801e004c0088ff71326275c4ef8f9b0b6a25fa7cdce5b137e018c017802d001e1f6401988591f363f8a7fbc9d70b5e277a7fac8550bfa21f27edc9cb06e6364c0098011001e118c65f83e71fb53fce37286c09fe30a3c1f2410f821e118a7f7c2ed08a93fb6147844507c93fae1fd842d06060dcc4d589b11fd323a4479887b06660d4411f8fe49fcf21242fb862f13f2359a7f2c3fb109211827f1c11d020e384c0ce883c9fc30a541f14fdf86060dcc21580f306a532fe1b98421197d3f7644788d905ed3f6e1ef893a9fb319e43f44fd78dd21fda7eac5b9004128d64ef80130022003c51a4e5b801e004c00880210b6e277a033c7f50fe21bec1d6403380c600cc01780670b32396c2b7861c9fa71f2c3f84fd19d8220027e7c76f111d279e01980310d961b444f34d438a161ffa51acd4314693f362b7859a9f97189c41185d1083e049c1ef4d438026004400785fd1a8615bc4c94fc98b8225c27e3c5311f8b11bc271495792ae0f7a7e1c7cd1071279e65189e69f8318f42f14fbf92ae0d2a0adc46702b611827dec3cf052510e621c8de910413eee14787289a87004c008800f0bda17f46a189929f7328e44bf4fb790ae277a7dac9711f6703bc010410f834a03b4017802d021e04744df4fb1885a0d42676c6d303ce33b43f44faf8342066c1f04f9b9f323e6c0d74fad8b6200827d5c6bf1f531b143c282329f4f195c32c88629f4b0eac3fa4fa3824a04840c881ae9b27275c3ea8d9313be16bc4e94fa1819e124c2488b769f3f22544cb4f9d8a8617a27cdc19310793e660ca81ae9ab307a46ac47518ea21d3c0374f9787523e5607083469f2701ac03487649f231be426b4f8f890614ec25f4f8d896212cc5b34f8b8822104c0374bd990262044208841317b130be40988110d2e05dc6174f87881a103c7c34f898842332c1a94f879b4e01bc29088109f0b12a457f4f83828217a23f6c5b3152109163f68245166612a476a4f8190aa2ca2122c7ed091a1f743ed8b0f06e209141d58f7b15213dfe23c84be9ef716dc5944ed1963a158c44b4ccb922223c2122cb3b0ca619dc56c830314e628dc555821503ce1b3c72b894d12aa))) (q (ReplayFast.packedGroup 6 0x2924180867700be01741b9809f0829098e6a8806114ea21745388d470106020403f83ed213629241808d5100c229d433b805f06e60fec1318a4d013f0c94104809f1482266c6898a64813f354452a8a3d013e026c04083ab20f609b2131c3fb14ba215484d8a4906e60c046a88a55147a027c04d808120ca267447489fb066629040ec83ab04da098c37481cf0475426e6a88a55147a3aa46a8806110ba29d284cc1c70409425e1488728a12b03841a5509387f63dd4848c99d1001423e1108366a11b0e940708dfa9a8f01846a38a74a1171f64518508983560fec652c46308d20b2c17b4a5594ba16dc52a40a180c229d433b80a1013e1efc3bd8ca4a10f126c2c9508586060d52840c99d11e60d5283fc6411f85344e42e8d12a0fb03147e64e3f8fbe1e0464e4d4d911e34f63ba8bc905aa29a24bac30312e9345600e80e4989b34cc4104a518df61fda4fec5fd0ffd01860308d510fba297452a85b70b5e28f452883a313fa31325f8c2a5055611a25c3c7dd18fd29a632986aa948b0c5c7904937873a3baa481c7330caa333434183e703b20d123f5c3931de5018652e884f14922fc4520837b0fd6202c532806114da3bcc4c28bfb20fd202e21686530d9e085482286aa80c33e6c03047eb80c229245f88a4106f6297442787670fd626ac43b8ef314da202c68a8a649017217c40547eb949234f452e406194922fc4520842d14ba213c40d80a1013e29c403089030e661fac534490380c229c45f88a41149210b4040881b00fe115452e884f126e29144818a690caa2e1c41089a918262594400871107ce0fac1378dc114992e1e40d80a1013e1d9c3b487bb0f7a29943708860920729745248bf114820184216884f1036028404f87eb92061eec3de86f910c10186538867700be01843b28d5114922fc45208731126e291452e884f085a240c03f80811036115433b80a1013e1fac6a6493786f6079c18183fb1a722eea3f5c07f0102020c52e8731210624dc427881b0fd60c6c5c38801132e2fec69eccf514a92e1e1f383eb1b862932481c7670ef2208453289ab0ca61b3c10a895a8fd742143468d3d170e240c3f587d69a7b187c27c8d3d0bc5240e52e8903140a32625f8ca490cee297434680a1013e026c040807f00be020c0308bf10ece350453686fb0f7e1eec42f87310eca29c483e8a45074e09ac840823b1c7e420c49b8bcb210b15dc2ba8902a107213c2f989b71a8941f6216907d133a2eea840c09f013609b40e2826a9a8b213c3138c2697e329745f88d44a0ff29242168a5d109e20943148a5497e329242168a5d109e208437d8a49085a26ac5f8907d1802291283ec8f314aa027c04d837306063ffc5cd820d147a0eac1354bf194ba1f6c52a8c4d17e141ee374823b04c541e61fd907786060cd283ac149196941ce1ff90718c0a200a837c3a30fed344e050809f0f02344a836c1cd07c941ae2ba87d6973f15dc5cf506983f20d2a833c9ab103d41961f58800a0c70ff42305061885a2e6a82fc4f90bc5417623e87d6a0b7121425f5059854a118282bc36f04ba0da2828cbaf0d09412e0a483e29b1b1ccc3414d6d8b9e1c0c40f4d4f924a0262346c68d1aa1345e68386a8977b0f9c19d468d8fa2187c8288a510b263634050809f0102020c42e8bbd14c2198c332868b0d1a353a5decd8d14ba217453a885f14e21f4430f905114a2165c3e586f90fee0dc48258bbd1ada345a825d0512095353e3cc87ba9a2f29c46a7808100fe017c02e80830166035c06d8a3d07da10740d583fb16d6345c82ac9cb08c54146050809b00c215ec8288f9120a711fc25650518cca29a43318a651b1a353c050809f0102020c42f885d0dda29c453a87990f7629743b487310bfa1ffc4cb8bfb132a2952826c1490bd1411668488209b1b1f2c6204d478142027c39887331a8d353e421904d14e24114536861f10221f2c6c6904514da210c6a7504f922223c45cd504d90aa2972825cc4d14a141262b18e7b005d02f605e8106a08f15bc3eb504590ae2972821c229073e09aa820c3fb1fa13ca62b88f28a07f049409180b1020d1b1e3e586c6a07b03842cb503b87120fb27bfc4d51efe135a81cc3eb158940de2058dc09fab1f7c7ea4a198f8e286281acac515da35d457349e386d6278c1b4503385221cb2815c349068a05cc815503186320d14817c407081201ba816c31b0cd20d241a286970d3205cc290902b858201ba814c325064e262a813c8410f961ca2812c7cf07be0f940bb82b300dd408e1d383a9006d408646b89aea03f148c0bb806e9ddf15a4777501d881a204a80dc5d50b9e061c0ac8e8aa0332054408840f1889405e3a98413102940564a888e91ee21a12809c6e52023089c360500f9492005c00a80191315191e80786471005403e4d1887b0c950b364108c3303020b345b2500d90a621345a34e3f863a19ac3e7831b144a0c5c18c8e3f09021afc36486e50465402e4de8a3b111540263f186c10d7e12e41178044a00f270c186886a92df016c4b78740a00b19ec7b84f9d8ade3e7465a5003817a3852800ca3d002e006400a89709fff0c0c1b983509ffb1f543e6836706d606740804f8f89ae3e3c2694ffb97b20d441a9821501de2a225eccb07136a2b72007c00f17b13e1e0078f869f17003c7c54ec3801e3b0a1adc00f06b5) (q (ReplayFast.packedGroup 6 0x45563ea87d11c92427c07e8a30a2a71b2c2b9857100421f4436886cd15362c140f98c3ea2a345343f4514f8f9a1f443ca88410a8e1b228a6d14d06fe2b228a6d14d07122aca8a6c3710ae615c401087d50f9a453c1b58ffd01c244ac8a6514f844245361c98a9a8eef20846198776a0b30aac82c420f86f60c341078fb0a29705340378199081a0a141ee514986e20d2473551478efa1dfc00a5145a28a19c43398940a28b1c9c39682e70efa3d528a1c0d70b2d407e80f8aa10da22caa80fc6cd0da62a8a02ec05d203d408e02e9022a04b0174812502b80ba40aa818c05d2061406602e9018a05b0174816400f80ba003a7c3c05d1f0d3e2e02e8f8a9d870174761435b80ba0d6a3a8c05d0ea13c0e02e8f02985f01746174c2580ba30926d8c05d1b6136ce02e8db29c9b01747264e4580ba39126ddc05d1b75390e02e8e42802f017400b401580ba005200cc05d0031369e02e8da698ef017463b4dab80ba36aa6f8c05d1be1354e02e8d52996701746594c4580ba31125c5c05d17152f4602e8bd0806f017401b4bc180ba2f02037c05d00dd2e1602e8b848ea701743a94b8980ba2e226d4c3e31b520f728a0c01b038e0f8c6d4c1991b5144fe2af856117512dd6368821516ea1fa289ec6cd03d22f5c1558332a2771b8c3c191398976186a89bcb1b005e2d1a89ac05d14aa005400c8017008a186a899c7810fbe38fc35f84bb14b944c632986cd0d0144be3a3872aa25b0174306860900dd44ae3ea85710ae60d240f88040a25303840b781711f2a1f542cb512787364496070910c9b1b19546c65123857a0822890c3871e0d447e02e8f8b1026447615f834a8e1b017400c870c9b17017431d863d1b15446e31186251b1220f288cc86710d20c1c73f511790763edc1b751158fa21484291859aa22701740ff8f770d3214848155111959a0854590510f8f961f34875502f80ba40ba886cf950692442e15e910982ee106a883c2c1057e0d32882c9cb20c9440e2fe8cfaa20301743a98728a1ff211c4fe4f5580ba00647aa4fbf80ba1f8c1b586c51f7e1b026f9c1ff069123260b590a488b306846f9424b86ea0854367865303ce1a144a6895516e2232460283510496116419950fd8f9e1f4c3628e1105d608ca87dc8251a1229a287cc72d0e4e0b9c14950f780ba005c00a8019127543c639390f10e5520ce3e588330e4d43d63e5883aa1e701743bd8e430e5620ec878c67305ca0a4a80bc05d202e2042877c175068d40368068b42a1db213457450eb80ba12a45aa86950d32366429182bf00dd3f5e3ed8fd69ecb1f4c3e8819f1ec943a62a0848109f5439e00f84f5052943963ed86e90d81438e3cb8840a14b065c85250e183b20b0a86fc6dd0d8143760a083e29f7b1da455e48bd8dfa3ef245bc8bd116d436e0ce80c2a1b310cc1858358a1af03e404250d58ffe434e4738c26a1a30abc17f50cf84de1c42866cd5d2197239c83250c984621b02863c9111352209a697cd2f19f5431615e83dca18721944658278a183419485fc8e71c6942f63b4880aa1772fec47e8823103e173c16c85310eed38ae32a8e2aa1731be426750b7955e0c2c55650b58a2a13f2859c55b21633e7c3ff50af95c6079c54b4e079c0e2a52856c373070a2a52855c19d089942a62f585e302d6052a853c0690c41429605c814aa1472ab453c8aaf21430df42108c88a13f017400a8ec2992f325c57985f71621427626284c70a49426e20c85eb0bc605ac28f86209a37123468d507f844a0d9a83dc173083941861d083e5039a08d2819c4490f2620ea5cacb951735404e02e8017003200544c1500789a6135428c84ac9f7f06745e04fbd809609aa7dbc2eb14a93e362de8a8094ab017452a4f5b8e661dec5844a218d9e28820bec32b02f938b61be90609ab31c0471646c78e6e3562361c05d02ce01ba30dc6c70d85185e30b806b0c353d5e3e290069e9721347df4f31807a3e320bec81b02f93b7e01d8ede99db0e346764241909e09022e2c84f0b893ade42a8eb6991321546444ee993ca3ba272dc3851cb539fe1c28e7e9a7f1d6469f48a3909e228a4d3c6cf134d39062a58e4099c3196c6704f198d9e3d5a78bc7852025391e01e8f189bab21246b34d518cde391a6a3c673206535062378f4a9a530c7c7ad42458fb209120e0c29f0381344e1718f309943074c7de4c99838e37524bdc66b12f5314e269853b09ad2fae02e8017002a00644b54a75994229b2538c0b91f6d29b602e80150032005c5124a65954e08a459b4a6181ae030a52ec05d18a5295600b8f16949b1f741d18d7680bb01745308a5d1a8229b45f58c9894930fec520c3731a5128f621682151ffd1a8e19287d68d1b0c24069461f8fc20c7c221836684c7006c07240bd8dda303a05bc8470ffd02863518994813f10b40858c26813b18ac640409b816a1f5a041c5ed0b2502061f8880080ff1f7c3eb4061885a3ffa02fc1cf046501760308a751aa221746a8805d0df2028202ec06114ea35443ec8a55147a254c6a8806114ea01743ec868d0fae295451e809d013601fc02f8ea9017a047202fcd5100c229d430f881100ba1f6434687d700fe020c05b87f10ade1e6c83f405d80ba018453a8d510fb2295451e885d12a501761318d510c3e018453a8859102a0f9c40887310106020403f83ed2136) (ReplayFast.packedGroup 6 0x18c456e857300423a7425487310d3202040fc8ab2974b45342c68b0d10a618c456e83eb0ade2c045818bf71ad61f343e886cb22a630fc62e8b06851b0a3400b458d8b1a2dfe42b8b02909709bc0eb458d8b1a2c142b7863115ba15cc2b8802110961d74622861516fe2acc7c58fb5102a07c442d8e6915363bc45874b7f8b1a2c144258747161219543af87310c622b742b98571004215641828c9d187e1b4c5d28a9b183e2dfa64ecadd07d20e2458486550ab235345d281d9196e32f25d2cadd07d20c143ea85590fa2075c13782971c920b945d28b0f084e327447d83be974b1f345d2484b8b1a2c142b78b010c622b742b9857100421f542ac87d119d2369c2c78b031a7e2acc1c483e910962c3c5c182b3057a075c61f8d4d860a23b43f48a9b130e088c73a484b884e212c64e89aa9a7f1f540fa8411069533a62c68b050ade2c043188add0ae615c401087d50ab22df440b8b0f07ce109c581884b135626c4474887710f61fac54d8b7f193a2acc6748371072a0d240708a8099d32c0c21385c508c62a040d2908c993b21dc4748305071232f47ec889696ff07640f88cbd156516363188add0ae615c4010858d03e607dc0fc8da70eae2dfa2c6cc9d0eae1f4440b858d0d3532763188add08262acc3e88c9d02ee1d5c5be8697161e1bc40be4c9d882618c456e87d106b61a6c34b858d0de22dfe5be806488272dfc208841319392dfe3ea834b1f6a163c1ad88168c6318c44268b0f1086214c8aa8b0c8c6315bc5808a53142e27543e88ce9130e2614609890f17f618c45828b7f161e34fc1f38d4d083e0f2c4108c33104645643b38633161a200440187310a1e17ec3948b090e761dc44424d4d99d2261c487898517f618c45828b7f161e34fc1f3898d12ba304c2b985710042294c4ea87d50fa235340a8840f02d22c341f2880110060a440e387310a1e2c2434b8f110e761b2c3788b0710d22a6c3b48cdb19c2364c40f82131c8d35366748987121e26145fd8631160a2dfc69f83e70ade2c0460985730ae200846a691591ca535363e881c7050a393269fcb0f1a9a15bc58085730ae200843ea83dd038e360c5868d3f1605360e3ab915c9a7f1f542ac85f31f952dfe3188b0519d2261c48785730ae200842b78b010faa1f342ac8d3f16fe458c0378dc907ba0f7c145812702d604e48a88017161a1e1c42086231b0617426e4c631160a34fc3ea856f0ae615c40108b7f22c601bc6748987188e261420f8443088e111456480170f0e37240ec81f922822acc8a88a4107f62c326e4cb710ae615c401087d50f9a15643e88dc9052207345848fb515660c0c44a865b21be2c1a7dac7d501c60d2a6e4c3e303ae059c106916496ff18c45828d3f19d226145b88987188e15cc2b880210faa1f441f3902f1566372420f844307962b245208b7f1ffd37261f38631160a34fc674898d12ba261c60985730ae215bc58087d50f9a1f446e4840f1ca72c346c188029b93008463b806f22be07dc1598b090d2e3c440eb83e50d962c1c1068e530cb637243554d3f8ae615c4010856f0faa1f343e8806b00da34fc7268b0703b207140e381f922a6458455983e719762b24221836f1f6a0f928b2c34b1ffe2aca8b1c069050a45861ee83e3088e05328afc2910e52351c3c884faa2bb1f4434d84ab0b1a205c8adc40f1c9710340374dd989ba221264ec7d100de0d6c72546319bb22c3c2b78b01193a33a44c28bfb131a25744c38c130faa1f448ac8b0d0c620f9c1ee8d4d883e3d8c411463194a6285c4ea8ccd1002200c58487310e7e1cf42fd872910ca1d9c3bc8821103e2c1c0c686310d9a35328accb0f0ade2c042b9857100421f543e88b031cd2309c425881f1592107c3b383dd07ca36ec2078b09029a1da40cb8935160d37666ec8b0d22af216c8aad15119663d6e2068da69bb332746748987182615cc2b880210ade1f548aa87870f123d6c00b8801088e37628aacb010fa2455c58487290e62455264ecce9130e304c2b98571004215bc58082911612327458691578e6645566e68b02993b327458785730ae200841428da722a3216c80c4dab868a348c1a54c9d99d226145fd8dab0fa21d9c2b98571004207343e6829116121da464e8b069b57206c7b1881e99d345343f385730ae200842b787d50f9a15643e891510d96454c5838ce9159230fc36086c51b5615248aa8b051de62a6c78b8779002e2c24280865522ae075c137828522b20f7c09c806f094a155c26b804b146145663b383e717862c342078c451b4e2044037909d0f4e129426b4bc38caa33343998bc2a2af07640e381f107ba2acc1f38303112a23941995155a2a21b2c8a98b070fa230fc2b88dab0ae600843ea84a91d3a1a640e383dd07ca05a463b4c3fa2a62c1c36585730ae200843e881c504462a6c3698c3e9b57107c6748ac922a2454c58386cb0ae615c401087d50f9a1f4436086c50ece2f042238199161e20844d589a911d225946d581d704de0a441428b0922aa30fe61f8b04a2ab156432a88970e220c0c398873315662c346d38c7c9b5707640e383e307ce290455981f103f22a6c3698b0499d345448a98b070d9615cc2b880210f9a1f441178ce90d8236ac8a886cb0ae615c40109153160e33a43e8822f0f9a1b042a487e70ade1f5449a9155038e0f741f281691f69))))) (q (q (q (ReplayFast.packedGroup 6 0x6840cc8cb4a3ef2ca42e08a90a3eb3b2c12051dda3ba478e33991eca3bb022c28c856f003647748c345198dde14628e5c32505d2466614581d6a2b3111422380168a33478c1b1801f091a12b420c806d0a32130c8cc86e30df2068400b843f05be11141458a5d064a456463e91cb03ae1bf410551eb961616cc54651e79cea1fa28e5c7d1102e0f342f451598dfa1b2c20f8d47201a31d48ac8623064a47ac0ec81d70fa217a41e691cb104626ac43b91d30fd20dc41a251cb968e2ccc8e591f0a333351c192841f2332179c2f1814707b21f443e6801714ba0bb422281d71aa2076437c91e6a3d32a845958b2d159e364c6848d74a3cf1b2c37e900d18ea469c8f48685129a2e745fd8bdd131a47c441191f323ce168457c8ce115ed47ce3f58a9aa3e31fac55551e38dde478a8f7c06523a62ba28f6c2ed05ca1ca28f1c3630992007c256841923c201ac00d814b0bce478c3224c7598ea2d128f5d1a70c461b2c3de884323d21a144a68b9d17f626344118aab0fd62d128f4caf5160a2ccc8f3c5b118e947964a68b9d17f6263441187e91689478e00d814b0bce005c16f82ed105e1ef28f0c1a10332179a8efc44b0892005a8eed1db0b2d473e0be8aeb152e2b8c8e78ae6a3b7059c0a551d980ca2baa1b1d1c506c6023400d8f9d0296059c7a04c87860a321a8ebc7d703ae1f8411c40e98242048c0b680e8a3ab2be432d8af6a223444454f519f95ba156c56d4b51a33e2bd21b1c08f064a47147ce856f07b22d4433486910de21b640eb87d706c608e25a8c6f916a147268d391938d0a356455e81e715492d4637e91c51f3a0f348e485431a8e464c2b78b50a3a739ac3f451cd967a2cbc7158b4296a3123436586e316a147268e28f9d079a464c2b786cb0bc613dc37186fd239946f68d391d118ea39b48de8b31167e472459c51bda34e2f844c38985129e2fec34291c7237947465a28aab16822d1c5998ac3239f1ccc67651cd891a2d4640b841f0b2e2d44806d18120192d4675e91a718ea47347368a2d16a21fa44c38877129e1a1401481e7140628fc0ae8aa8a39b03845184c75967a2cbc59b8b431b2631d46ac51cb975e38ba8e4c68518ea364a7a8cf511679471e59687691655464e7ce81410ade023400f919309d2133437e844300de06bc2cb8d23207e3d7c0fa9030a38b1be45a751c3968a47068c58afea37f2c342da8b26a37b460441051b5a36a2d1a8c9c63b0f0e464a8ddc2ff237321843de51b78fae075c1b187e4a36b2ca45a28aab166638cc561885119d931761d38c5ca3670e9c1a251b196622ce45548ad71582092e181824aa35f2d1c5868629164d46868d08b04a35b2c843148b06a35719bc5e551a98472075a8d3cd85165a196c59551a5961618a459251a396a22cba8d0c629163d467e2fe8b1e9f1b3e348ce8a7f0b6e2bca8cec5af233716cc5424f8d96063e3457751998bce0f3440b5197871246561818b7498ab1f7c62a51938bc615bc2568519098615328c8c06f09e2390a86ec3190e521d246f8902f21b9463e0ce819707c946360cb80b9020d2fe63668a6917f21fa28c5c5b1161d417e2ba905ea313084c3b686aaa2bb005c8ae51878ade3e746bc85e8a30b1df43bf909ea3071ef43db82db055e1bc417f518190a621245a2517f8f1621028bec7d3069124060fd834c887b240421e517b8cc61b7c3604ea7825a3a9a8bcc66f0cda262a8bbc85b183d45d607d83b4a2e7198c36e90eaa2e3066c18f83e508b20acc14a516f80860dba8b6cb91078145ae43288a9026545a6112836ea27316646cc80e496bb1bac25c8b5c9097212c1df47958f2a44e28b3c0fd06c93fce3c08ff2a2cb13e439351639f6e1b128b0c2df0f79457e26c85cea2bb005400c897ca2b3152c0d082ed002d45563c18785213d0aee3df87b705760bfa8a9c8b9110d453627c90f8a19f433c1ee51418032005400b80209cdf30841e085ed1cdd32de1f58c89196e241a83fc317073241fa7fec6c1046229d27f2c1f9069125162218840839f251432741c9839e07241334fd98e561c9c0ea82929f9f1dc47e74f1d9b2a20ec3c3909e916f03741a346a584521f8c1b542cd8b622c12152c7b30f560b0a11fc23f0bc90a862b78cb5047f178c0a084f100dd08761fd82c908c20ccc150823f043a22dc0f6410f909210b4352865d021d05761fd8849121226744d58fe508c62eec6b382a5059a057478e4fb587460e8401b4def881a37ba778c6ff1dc30e843fb4e75872a0dfc53d4e539ffa08840214c1f9966307c6b84dc98df2303a6c1c8551dc135c640988110c263e2a087c3fb06e60c0c41089ab135226c447488f3182621ec1a883531ace2dac1508335037a0584287810e852f0acc14b4d4d83e61a62674c7691ae2336a65bcc1317ed31760f88344987f20544088c1f8eba3e2a5d2c9fb0ca6307a318c1f90d3516368a68c3f132221ec4c28bfb130e304c5d28b0f109a1634586863115ba15bc5808a53142e27541f584271842419423184610bf217ec82c8869059930fe5d28b0f109a1634586863115ba1f343e8914d17c21b2c8a98c3f160e1b043b38c5d193b265c5fd8d5c98bb2e94587858d161a45345f087cd0d96454c58387d1187e1b043bc8b09109a18c456e8c5d1c4e2c1262ed153160e1f443658571174a2c3c426858d161a) (q (ReplayFast.packedGroup 6 0x38a28dbc2890e5946562228447003218ec3c3854c843b1bf410e4f2b834248e222bcf2b16090f2659a8aa5232a2b4a10ed24d0952087428f86e3099213348db924d225a182c2c8860d0ade115c43082ed24a248cc3f28455033a051c0d092390f4a1f5c1e49247864a081a3d2c7d30ce6491a1e4c2890fae1ca43d283c8a46711049195185a13e461427b872aa4a71cb439484f70ece2f248ae5251a25a0c64817834706c60ac41f181471ede1152927d24f164e215c5a151b7843a493422b860d088e06bc221912d0b22147c2669251057a0ac437e91b706320d1c1f183b3231a0472928c36324a137f631d87911bf9494622191b78dfa0ebc8db524f90a62154592436386320d8a926c21d0dde32a2925c3d90bd50f261ea83c9058549264ca8adca45f1f9490548378bb220dc3934e598aea3962905c7d70c860c7404251eb8fc233fa72cc01d09f239628b0c3a91f19422e1a583450736039a829c17502ee0d2a7e4cadd01de29f222bc6ef08ad16fe2df85b115012f9e8f58afa936b0e6c90a4457843a422c4da81a10bb248bc22b8b610baf152c00c4457a11608744da85d9245e0684829912d0b2218342ed85d7099a06845f386f91f92191422b8e1b2476030c07d8a309f93068431d8fc90899414e28f8ca920a6007c7208018936b422c10e84cd0992482c2c8849b136a45825f3c287002e19cc5f35161a25a182c2b786f90dc61bf48b0836ca36f04945185161a01a45840c99249243a0a1c1908673236e07d40328ae114fa17045745249833a066404283230185491e0618084936b087484584c9099a147c26185ed091a1dec5b084ad0c1a1644305912d1bfa1dec5df8fc9136a11348559246936b1bf4371877b083e1b2c17282df23da1ef432887d30ce6210c0439207140a0dc44da899d24922dce5758ad716722d0c5b98aa8a493200c1f3834b03b248fc3428b9d131a1fa46108ae8a47f308457149b591e621dc3f48ae9154e2cdc4da8ad49f93112c22491df035e005479f870d243a3f228b0d23f08a50bb61769160a1171be484552439092213c593508ba38a1334845821d24861644229819d248f064c922c11d1461490e10e91c50992422c30586f9247d490681f8a30a47f0b7c17691b8a117422c26486f90c7620dc41781a122c248f66c59235803248c600b9230a11747142b79239043a164430684cd21161be491a40bf817e052a91dc3210646022291ad2350899396672c85eaa47302340cc8d790bd548d62259233835e4874518508b843a471426685910c1a15bc047808b1af206bc2f5814b0172047484586e3017d482e20c8ca9003a39642ba85eaa3ff2be42d88b08a0772bf458685b1168539660b58199029525c63d282c2843b1bbc10e4363a05e0d2a10ed1ff043a15bc1b18817081a103c1e68e5900dd0d8e905821d23f247fc9199239209a0d8c20f86cb0936008437c897d13060224311856f0e1a403441189ab10ee2f842dc8971207a40ea905c21d23f247fc9199239209a482c1b188370c762d8491a5239a46608748fc91ff011e11143225233843a47e48ff920b06c6417c5cf808701121be4919870ca46f0dfc3f4421da3fe482c1b1841923c23eb491b92392476152c00c86f9043948ee393872b0fa20f642f4523985da2d8404352378bc6179c3e883d90e5947fe37791fea44b066404285770bc947fe9128363241647fc8fc845306c6482c8ff91f9244a15bc5b78019002a48d691986f912fd48ce00c9231802a28e2907c56f241e1792912c363241647fc8fc856f011e0bb49178b6109e2021c2cb91fb196a191406d856f22860b7c172882f1022489410386ff146147fe20c91e1245e28a48ff85e31c82152c829806d21e128a620c8a29003217a425687d100da43e2917c2ed1cca43c2916cb9f242e178a826c0150a863eb62bb904c843b25fc7d68992837b06f410e4d25863a3492915cb3f15ae2ce46ba8aa8a06b2b9481a8a96a4171bbc9054bd995922f6454d52299cda1fa2913cae9157e0c141e0522581b6036420b82c300dd488e2968a8ea4430c141f483c0a43f2c3c2d88b44a43b04741ae8124a43701945765219811e1132905d1c50ade482c1b191870292485c2f183d723f2486490d84550936021a90dc56f0bc61114900883500321f5c33a8a390dc2362a90cc4430936386a90bcd7908f6022290ac317069142be8578aae9f7b3ef455d52138b2e47ec8c351f5a3ea38d2908cb3f0ed22ce2907d1fb0b2d48361d28346a41747148c38199241347ec7a052078f661bf41038417058548164d488229b031f746c052038082278a8f2c38906e62b528e6d1e51c5e208c4d588770fd24732900c63b0bc647fe2ba8577011128a600c8015145212b28fec08f0c8947ee05991daa3c7474c59751dd91c61f228dec5750aee021a870cadb15c216f453e4e7595fa16c45864e2f9c5e2d1a615caeb158227ec55442cd859a2bd228cc06b00da106a1b1c3630a3247e400b91dd1cea478c6154e758cd21a448e54c2b8df230aa616c3fb157130ae8ee8519230e0f3440b856f06c635e42f18623028247e400b843f088a0b7c172841f091a1b2c80686e318ea30ac81e86cb091a403425286fd00de43848de4c2ba01a30ac6168b46985739d48f391e5130a30ac7174c2d985a479a8eec3630a3247e48ee8016a3f3) (ReplayFast.packedGroup 6 0x26048e683eb0726109c3234d2391be1ef415782b705f20ae4394872b0fa613dc1a591b481cb1bf407245198986165a1dace5d09e2022c1c18cb5033e030c1da91ba870704ec0a283b500dd08de1b7836722ea0102072c0b5017e1b8c26686cb070608dc28c87671cba106438f85971a460394311922f247d03962f28167016642940c781230fca482c0724519846e02fc37184c9016a146425291ef0b2d146604584ad00da46ea11bc383017e1b8c05a900d046e1d9c3bf91470efa005c7aa8beb0e1a403c4a58393042a2fe211bc0bf0dc602d4806838316e6133410e86cb0a3212942cb920f0986188c27b8dfd1c6219cc392916f1c0e08dc03782f905dd14668068b73095a106403585e30bd2130c3938623024e341485286510ce614648e183af216e389409089ab1352383c44b9259233d0e0e05a80bf0dc608741c184a50b2e47bc3b391f6a47f40340328ae915da481e7368bfca3ef4034365925d00ca2ba456e8ae115da39b43148bfca3df403424686cb206a188c6fe806515d22b8c54b90af15ca39b43f491d3975e395a8e6d00d0efe451c8ae8f5521ee23bc3864e31a01a1ca46fe828d1c620a0c8dace07202538c6037829301b2021a6fed00d01c6036c03788df12fa250449d88ef12fd130e2f18c750bd10e0e256841900d601b42f185e9033638c468290a50036451c87c872b0f96344c1b740b5817e02d426184c91bfa0874371877b195244b446f86fd0b22493c1c18b73236a18f443a85d90fa61cac73282b105660d2c70351b5817e130c2648dfd043a1dec654912d11be1bf42c889f7107e1f2c3e78e190e52177414182b105660d2c7038085018603e45184e07802a3d5487b870d07da28a64a583eb11d90e0e3bd87e1145227dc31e85d91cca0e0a668d0b71cd6474c4c38985129e311c5b88cd115c62a5c8578e5715c933466688e06816b1bf426480bf0ef602d43e587270e5213c420c8597206a20a43de82db21a140d62f2920f0d8602cc1dac8df010902d692783b50dfa087405f86e30ef620ec8da87d306023864394841903a6165c05a896b128224ec4bf898b06fe40d28dac21d017e27dc31e86fd0dc60ed492784cd0fae19cc8b78f99236a0ebc92051b5a4ba1466256841900da14642f4820523f60d2a8b7c06b095a165c06f80e301b2383c85b896b128224ec4bf898b206b10845ba43b58dfa493c51483b49d870054761836e94530c5c190832312ee260c4a0894b12760fac476897e876b087405f87e113ee18f43bd883b0dfa2dbc3eb8673076a28a4252859700de47ec2f490350e4a481a81ad03d01b638548b74a29883228a439585e905c642941b743b580d612b42cb80df01c603641da9034a16f363c85b40bfa4aa02fa893c7d50f9a0dbc1b3839b200544365848b2324b6317a81ac36906ce0104115909e817f02fc909925124262d3c8c38efd18eb066c8fd4bdd97ba2dc450cca190d59281658685b9151d0e0e00a8ec314aa0dba05fd0350c4602fc10e848d0d96403426684c90dc61bf48d38c750706449c8da925724c247bc3f4903d01c20dc48868a0502420c6c02051b5a01a38bc2f691b4a24f12343118383234e403465484ad083246d403585e924ae498471890a50fd202cc1b8812098eb469c311848d23ee3af463a9263247e473c893903c98eb31d480691cca4c73af491f91cf140a386c70a8365038a0d242c880e31c62461a8e6c371239a1fa44c38985129e2fec40f91c724c6496a8fbcca9095a10642f4806d03361914047854b237546d65a291b5207a47021c1d00d070647dc5a24383a4ae49841c187e8a4c71da46ac8b38a4c3261c4c2894f17f6499441192610866498a933c367038a2802717cb3316822d1c7178b6319f5473e80691cea4cb2bac59c8b3f15ae1da45b65263a4c62b8a930d261159d498e7158ae6a4c32b4c72a8e22a39f28b403291cf15d149462f192510831496647c8c471c0e0fac6db5149884e2b8a81ac0bf201a1234365909b0dc61bf48d3926116e63af43f28c75239e40d4516903d01c217b48a487d324b1498637191a721361bf405f900d091a1b2c75e923f18ea473c516926124a140d61c191e7131a26144ae8bfb16e240d47128427235a2f6462f8d93164549868938a30a4bf109c575525da07a28c263ad00d15d2109c63a525b884e2b9a92bcae915aa10cc63a40bf817e49562b78b4ea49b079c56040bf817e2df4909c60b195102fe92686fd043a02fa8f1c63b0c7a48f23d9c015029502fe37186cb24ae18f431d91e30f6602fa8f1d24f16e612343e78b4f24aa484a05fd24f16e6123405f92130bda36843eb899d12a221dc92c91c923c54966504831b1f71495e9278b73091a1b2c84d89f70f9e494492ac5ed0b2245225b9caeb16862aa456b838108422dca8a4d24f234e36844ce895110ee468c6ac8685167a2a940ec91491de549462f1920f011a35e2926c21d0dc61f844fb863d0c761ecc9265231a462362a3d9c67503aa005c0e8878910761ecc177524d8fc21f5c91fd23b06420c8c4bf8087010a48d205fcca9095a10647e085e900d602fa6d0d23f100633ec6d050a3a1462ada10ec6f90439491e18c92469fc30b9416f82c28baf10fc18f8fe088ff11fc23d85750e5a47b45b083d90bd606842eb5239959e0de455c421d969e126c10e5233863e))) (q (ReplayFast.packedGroup 6 0xed442188110d1640321dac8431b8620641da8b9f047e25fc4c18289108a02444be43b59b860ed47d6897f130621444c043b59086177c1f08723172e403201ac6fd1c32087405a8be7006a359437786e324aa004436584c9076935966a385df0de10ed61f383b50f961f4c4b88fad12fe25dc02180411282252c1b781e71976262a4b8c7d30bbe35921dac48d12e2144c20c915b1cd625c42ef8623079e0f94144828f0e4601bc0b98691076a413270ccbe7016a08746e186fd1c31370e1928dc29c332f9c05a821d1c921f4c1ee83df0512050470c4e498dc61bbc01a8be724aa02d4008821d0d9612347248e6b87a21a42724c623091a39242ef83df064e1a42724cfad1cba1c9c8a2897f12ee25f43b392a29b9705cc06143cf864e0c7c1e7897f12fa39ac94d8728994334d403749718bd20f4c396468ba4aa1a2c0c180b50ef618f41e8872901ca13240438ca1192220a48c146f1864a372a1e8c63d064e05247f6904c806b1bf401a801117ce02d492a823f051217940a385e309ee1b8c10e848d0d960f441ee8c83248e25c21e8cb9f07a20af434886731b76392400b469192fe25dc4a5896b128248a40f391d281231dec81340358de202d45f39255047e0a2434587290d2225c45f380b524aa178c27b85e5028e08fc144868b0e523edc3488011254a0a645cf86e30d960f4494f897f130648a44c3898518262fec4b58087012200d4008897712fe1a2c39487670cee1c043bd897d24a610bc6ea8bbb103e0634287874112d2223c70e802097cf3ee442188111f722f9c8064fb98dfa3ee405a925523723c042f481410dc62f9c37780110d96205c311848d07ce103403784a52386474455f8b3d154e2cbc8338b36a3a348a44c3894f234e481c94a8fbd0d0a079c551876915493ee637e8be70dde004405a925523723c042f481410dc63ee4192821d0d9647441ee82851c33386403751d1a34e4744311848d07ce4a549488b3d252e2d0a8dccbe7016a3ee41929255043a178c95584c9017e0a141ee840d057246e2948d229130e253c8d3929523263f0692686849c3312945a74be78dfa02d492a8fb90dc6004410e84c91c322df45f38141064a478c3c4828b07ba107417c82ef0f7a07449484e19816a0c9492a821d1c324aac3e58285218a3f02949cb3d16864a5c5974fc1816a495419287d71f824ab431d882909924a4a956c3250bc64aac6bc8285011e475a955c5e30bca144c0a0806ea55310b45694fb9a4aa02d49168f011f5a3ee2953c14707c94a9692a80b5047e103440b52a3871a2ff2950cb3d165a2af45528ad303ce32ea364c5470a961b2294fc28503ad495637c9254a0cf079c1c28769202a419a926d24d15514a762168ad0a38b25943884dcb85220f92008c0b5043a0c648e280110a3e1644896902f1b960d8a8f4cacf085a47a2008c6f900214a6e3b38bfc802302d48e2856f043a40f42cb80e301b6129418c902f00de0f741428010a53317f457c52979ab22d8c666528796862aa459c8769250d4a565978aa1238e4a1a949c0172332392416e87bca52320a43eb528f967a1fac552528d960e2a6c58490bd15914a2e57b8a9915f242f45635289885a2b528ccd199002d4a1e1c98bfca50b1dec8c84e1f811e387a05ac6f901694a0e6858358898715bc26191871af24a0604691fa8a3315bc28c527f96562a8c4fd8abaa4fb367493dc8891841485618b839d242a1f5c0e58a00a3df47bc57b5241a4822c328f7d1ef167149e61d18368a4ef0d2c1a283a901cd49d654c8d9d158d42fe85f8c20993b3274610527390060fac5768dd5155d367610a8d9ca4e3200c1f58ae11b3e2aba937c3eb07f62aba936c7e907262a6c2d88a98822b0d9c08a836ea4d70e6c2df526981720102793cf2715d949965758ae10bfa2b6a931c42715c949868d28b449e5b3cb457f5183a3061ca2924cd5d15d64924570418389ee060a6f0c38915852f9e2f285e90c7635e22dfcbe70b7e378213dc3c507820b4413d4fc18c7a023410e89f70f9a3f042f285131af21dec1c1525b9fb201ba92ccbed1389495e88c8b64a4a32b74564842117b102d637780b4a4832c0c2fe8aee906320c42f1523f91e623ea917d15303d5482e2108ac6a3fb0c2c56a4d5194da35445124bad975a1fa28fbc0b1008147be2fe8b20a39b1c9c173872ca33f005c51c517f8f2639928bacacf15720de419a516f83de075a81ac1af02393f663c982830e5138c63ef917e9c33210405f85e29bfb07ec1a2464781022ada05fc5451af102d605f80b52426191c3e8856f1d4a106470c4647817e02d49098b7d1d4a205c3d18647094a3bf47c5903502e6105446f8e1b01ae28c2668c42d1589191e90984ad083201b42f18e5d23fa3f6205ad25501690a36806806481cb19cc1468728816b02d405f848d0d96039428f8ca90b2244b437e84c90dc6191c0458cd10ece37f42ee871f0e4638c4905835f0f9e02140618a0101fe03e41d9435f86360d7a718d00d00ca2ba45718a97215e2bac5728aed1cda474c5f0435f83ea075c1a4835f047137f66918085028a17ac311819f247e0c740614d238ce60a1c3964cd18c8e2184806838311be1ef404282af056e0ae439487d30f4a0d2c07680ff00ca2dcc6688ae88c8f21848068d230efe451c3be801712fa260c4a0893b12fe) (q (ReplayFast.packedGroup 6 0x1fa47178987188e0c5457c81e7071a1fa44c3894f0d0a1244676850d131a257446389df132221ec4c28bfb188e0b543b981dd0862138a0eec38d111e25a43a18055227a0c240ee44e3a0b21d0c4b4896d111e222c0c083f908c50b560f3838d0fd2261c4a78685092226344ae88c713be0e343f4898d12ba24fc35486ab130a2fec4c38bfd104214cc0c68e471dbe3cd44e342478dde06d48d386cb048e2a8c55d8b2b19da079c1c687310e6e1fa47178987188e0c5457b8abb15460e3459581e705a90c563058fcd102e03145de42d58fd226145fd8987188e253c4f28a2714c60c543b782d5104610c475d80cf07f20cea16ac76f0ee2170c27185b105a9138e3168b20862b46b45fe42d5944e298c5dc42478ed206d437786cb240e188c123856f0c1636c43d582cd9c5e164a123d229131a257466d898517f6364c16a8769240e3384299803b118e261c4b28c47129e39b48d385c3059a2fd41238a4315262ac47238d75127e109c66388cd123e3cd4488800b862a002c271870f0e2a1cdc167424785aa0634299803b0d8e091c51f8a99111e01f42168cc710ca2304067802d0435091e36382d50a660b4c2138ced03ce091a5e4c919009124565f0898517f626344ae8bfd0d522f24723846d122a0122238c733129e304c36391931b1a33ec666850b02c60cbc2388606977316ec31c487383ce36322c4caa11a1e2b3a0dac6ef234e1b2c2e191d12452261c4c6894f12ca25740da8a6f16722cc459f925f15524a1c9088ac119b6338492683b7085e1b1c6768533048f391c3428735119a247c23682cf09c62ee20dac6cb0dde48a44c38c471826253c73691a7036a15bc2c48b2d157a2a9401a919307f6079c2f6848d048e0cea2c4c1b50d961bbc914898718260f243b492070c4615bc8d0857f92ca304c67d92a3178d06d636586ef245226145fd8987188e304c4a78e6d0b120f243b48d5d0dde1b2c9148987182639b44a78c470b120f242e181b523a221cc609894f06020c7c4bc8da11c5615fc56d48738d961bbc7369229130e253c6098c470b120f243b4920712ca474420f91a7239e46846668733253116268d38b2d157a2a9457c803523260fec0f3858906750f2655d8b2b07f6333a0dad229130a2fec4c6895d130e2594609894f23a2469c8f483c9084e4aa494e922b232634f46c6881d0e66336c6708cfb199a11b428582a7036a2f1c388853310e609e287cc0db1f99379687c82011716379287cc2bd0e9a19940fc8f8b09e243e24d6c96713594af62f5816b0ea14aee07d8040a5732d3c95bca3116b715bc5ad52ab82d617aa679c56f01c64aaa47dc8fb13560efc410826f19e54ad61f88305077d4a269448b44a56744b465a52018c1a2d3a386c4470886111400a870ca09b050420e4b75a09a2e7a386c41f088a111c38644f389e64802386d00f17d61c347aa83ed20260e041818b74976318ec5d84b7590a62dd25cbc441087e005a1e4ce6d172e4aa41e452b1864a0f941778147002d412e193904aa55f31f41008b8a87930f2455e52ad936e2082955d12d0b35474e18c814923a62e7a952c5750bca178c0a084ed00dd4a8e2f684d90bc54a6e0a48b9f1efa0f7c2f5912d02ee1454310529987ce433a8dcc9bb2372080a94ac0150e1940a618f90289f771dfc7dd4ddba3da376a948c4f70efa1c9a92ac56f0b25494e7be912ca48f0af489644f389e6022290bc4f30031429e03690a6a3c718a44c0508ba0a6422a8e8ce6d2452261443b8bfb23a1474e2f58515205e34de69b83e305ca0a528e8c8211f7a47446c98a63144e27940ae8b38a3a3299c51589e902ba2cfa345cdd10d15465e59c8aa916862b5c8cb8ac093170af420e496b92ee262c4b5897f232e25028dcc2bd07c1460e3338669008140ee59b8ce11679409e2ba8019028e17aa7e0cfeb19e938be37180118df200445a7469187f62afa345c68b04690f3e2138f26843b200c81d40b59532085456340359682375455e40118df2126c008821d204e27dc3f080350a3e164430680b5204a13340a3918d035e4912008c49b006a182c254900d225a15bc81385ed043a123436580b500221bf41e791a71c5e460c0a48691064a0a141ee83e725264a4491491a1130e253c8e48fc0a30717ac8338f7d064e485a1e7c60b201a44b414483cf0fa619cc7be81490d210f3e305900d225a1cb42ee90671efa0f8419383cf00422604314897ca04f1be48135149964e42fc570468b85c61a2a8a2cb631b19409e5a7849b006a087405a851f204e1bbc25650278bb644b48338f7d064e409a833c325050a0f92813c08723c6386a522c7dd14893ee618c87d69f0f2b342fe8ac69f034a645914f61a4863e045a340358df200d2735c81f0ed20ed2715d1491c56497a725c42115c539263f18f609c3321345a2884f1649213642688571651359655881e715312f9e40b849f1c952e5e3f4898517f62ff4411876925391a2e16e82c2806b1a2c01a4b59984e2b3a40cc22505dd1a2e24d8b4e89930dfc5ac44198a7a152c3de43b5984e2b4a0c1c5751cba060c8e6801881231f6442e8d94806b1be401a8be724aa02d410e83b50832179495283d30122403220cc21d016a49545f38035076a210c26484190bd20f4c39588110ef6403220cc84308323e1c92744c9843a02d492a8be7006a) (ReplayFast.packedGroup 6 0x1dd45b286371615063678c8b6313bd015657483eb0e02194c5358a2f13da1b2c2e18803193a26744cb85370eea25440ee8b0b0c6e156c5b28895123e0c4c18884e710ce3cc4248847680171bbc365800b169e0154550818d0e621d1c3a58df1166211cc55c838d0fd2261c6098b6a831b0154377800b169e091c0c6860b17c22e046d8418d8dde01545508b2b1446297c5a7857b00161c043658b31163e063455c838d0fd2261c4c289911826311c5fd887b1bd607945fe8c8110461dd42188b6516d60fec6ea889d125217fc3a081e305ea39fc19d89cf0d190a8689682a083cb1bbc36580551542063455c838d0fd2264443d898517f6261c609887700162d3c0328ae3163e2cc45118a5f13c2091c4818b6b1baa10bc32485ff17e2269a0c6c0550dde2d3c7178b5b1c1901560058b4f0ade01543058747059901560058b4f048e1b2c0c681e50e621d2c6f8847300aa2a8c59c90931575015637784730d96194c02a9229175e125a249caaf19da2a5a239d12d0ade0fde071859683cb06340058b4f0d9638bc0f28aa316720fdc0328abb15ca079c1c687e917fa261c4c287671826311c5fd8823083e11cc1fd907d06750fde5908e2f16b6170454441e580162d3c717818d0dde091c365805580aa27045018a3f15522a7c2e08a7716b648a473692071526261c43b87730eea057460988ff0862277c6f5888480ab194c2bd81e500ca48a47369207130e26344c2898f13221dcc3ba894f118e25745fd894910f62fd42d388c11046107c623894f0ca61c04613843116ca223c44e89291246124c5938aeb1582493456b8ced1cae34f418f850d061224fc3a183e700aa0bd41fb89cf01a5124e6238c13129e23fc78c886909260ffc55b880303ce058419d41e596b61fac4c28bfb1046107c53488ef03ca2b82239c5ed225a200c14483e7190506360058b4f048e06348d642478e9213c42ab84a50c1214920c6c00b169e188c2b7818d0e9644b495986c30b2d06361238e2f0d9606344d588770fd20e3495c8a2c831b06343f541e58b8229f20c6ce2f00162d3c365818d03ca207492441e58726194c4c6895d1182261c4a78bf5132221ec43b882103ca1d9c48a847300ca47640ae8aae88e7188c5ad85330bda11ca48ac095012e119a299ccb520be43e47e6838323b511ce4c6895d0426194c4608987129e2fd45028c1311fe30844d38ae0831b0e4c4c8887b131a231c00586ef0d96063404a80970b4e119c8178319083e24fa0c6c3930d9626344ae82130ca623044c3894f17ea304c43b898500162d3c2bd8903083e20740c686a90a66224c48d8473112a0c0449f902f235e3c6447f8915134e395c0f38ab69207002c5a7862310421d9c4818d1120be41d415088df12ee05744c14d118bda44b414487290fa634441f38803235d240e311902f0632344482f90750542237c8f189029a2344b41448d110e552e068ad8b809b6301945714d43802a3d5269ec65319da0e4c3f58987129e311c1998e7f1cae0fe42868eec9a2317741f14cc780ca2b82636c5570a492f867c58816977b0fd475c4bb9a3761ef416d872a94d340bc18c893f87be0f740a0893e93bf1cfc1fe8800938f293c2dd8a5a934f18ac3168b6510d218041ff88028427084c3ba8a6883cb264443d8987129e07924b4c50f0d0124fe144806e92070a2446f8b7b004123fe609894f0e7a350c89848c1807a00ec35645a794860e34169458589e21492271c2f520c506d6201907080171bbc8d381b500162cb48ff928f130e253c24b8b5b1516170459144978d9612346888010892721a404c86010352193a16ac2b12131018e839806283cb41644d341dd89261cf4340400b836a1bbc365800b15462cac8d682d503ca2ce40ee8823135621dc3f542d5930e1faa0f2c9e5144e298c4a78c131b1a356467d8ccd03ca1234285816305aa26ac43b87e90b0a0e5c57b8b5b15110b56432881f104610c47e741dd883e4a749318317081640dc61481490282311463e8b8b0c160ac4845400b836a1bbc36585c30ed2077400589c1147e091c40f8bfd1356341c43b8ce1080a2aa41ca82d514ed101640f89a912ca304c4d589511a5e36346ac8ccd178e142c15381630a5e31b47e242d5a4da15bc305903c848f2a6c3148a9e842301643ea857e8017469c1c9800a80b3253c609890280171da419585c30fd22fe45fe8987131a26144c88215118e25745fd887b19c201643fd800b00a2013c04a8053012e291c1288469062e35740ec83e7080a0d1447f839b14b61704805400b9b260634299896504220854109803b0ed2391c44988cd12363574239800b122101663f4898517f6364c4c6895d19c2261c4c8887b0ed22fe4108821504262ff419584e3048e15bc31185c300b215fc5374059831a14cc4b28c130076391c44988cd123611cc48882d50017002c02c82791e1511ce29985a708e6125a271cd93031a14cc4a78bf5042208541098769198e107c4b2803b0656170c2718b65012a025c5238a6f08d20c5c6ae873307ce433c52544e392ca304c01d8f351222002c16ac3b70772333492f400b923e233400542478fd2261c609894f0ed22bf45278d5919f6142c48a41dd8dde2a843b486cb072646845fe41b58dde469c36581b50ff6091c5338a2b13d22cb459a8abd154a33b40f3838d0e62)))) (q (q (ReplayFast.packedGroup 6 0x91c2b780871fb201bc2cac0d90b293f6614182a49f9b18f431d912d0bb221d48bf867123691d0e5a7824712ee15bc717800b0ef61d0c82f85e512770e0c8fd8fcc8e871b2c1fb86fd245226145b88987182639b44bb800b10b617b449d89f70fc22dcc92885b50e8524ee5a7912d0016216c1fb8977082e1bf43bd88df040e0a9414185ed0d9648a44c28b71130e304c736841f1cb224ec4df801508962dcc3a18bd98b6a2f624dfc56f1c5e13dc2f580b30b3125de005885b12831bf45a7856f07ee002c36592291cda430c4c3912d047e311c1e881830c7a03944bb894b1282260c1fd89be9c0f01ac036903a830719c427c81829af71f440a48d7b209526fe4df89f290631dec46f806d0f961f343f0883125221ca47ec8b7309f23f148458e06a187002c3bd88df05122dec394872b09ee426420f84450886111c00a896aa1331f2c4b889f687ef2d3c2b790991be218341fb4cf380d233ca239c47300dd42665a78e2f16b6337a49dc93b1305423e3e78346a0774a1481d806ea11718f441f507596a22cc2838cb0d2482418e6108adc9277308449d4fc58f9a20d43f08fc50bc941662239159003200544c9503b8f9613c4879500b98422b827e2c38307b2113279fc0df1e813cd60a480889e1713c48ad4eed8ea6205a75dc42707d20c1447d4eb993d60a82729d1072259391e59085b5160d35d62ba85771ca533661c48a7880171bf400586ef168a33645558b331676194c3658e1907261fa44c3894f092e18dc7234cd98dfa1bbc0058aab168e2ccc59d8653168a40346ba91f1072626744c3894f188e125c59491c10ade17045488b5b15860fec0f3833b018a336465c41e58e92079273fc28503ea0a92738c20d17f13996192929e9c8f002c8e14e2b878a109409a4dbb836e430a6d8cdf101c935d680686ef00162ccc5a288770dfa47c269ec32507c5344637e8aa697ff1a145ff8a408017386400545838606194c0f383751aea160c4ac4cf785ca0f7a5fec28107b92fc63058cb31d4a20446228d5302d2461c7e64bbd8ebe20425dcc0191e7d2e066f8877f1cc9160e4a78c470b0624425bcc40d051246dc3e983e2940b2b841828ab694070c8484749fd830215bc302897f0e9637c427c912d1f05270671a8aae931f0e9454643f387e62ef2005c6fd001524a63638b630801246e2ff873d0ffd01563a580548b4f169c2f54903880e07ec18c834487e71cfc1f9880091ff022427e48ef88022192072c6732522039400b48c1803e19c48a640e58efe039240ec67109f2122c67b8e428e872b8443e8ab68c9307bc14382c2880b19c427c89ea8627308457241e589e2351a0f1c9930bfa26020eec3272536436c00a40cf8ce213e49488fbb204d018e877806e80ab101c17e828903f60b0a005c6ef00162cdc5978aa700c61cc43d580550e8e1d7c3ae8b3d17161da4067881f135625445e68abf1f162052067c00b24c1015600586ef165e1b2c2e18b4300aa498418940558016033c5748b430dde018c3988b2f166e1d2c6f890c102a22ba4553805508e60a3202acb4315f62ba453589ed031a419402a89970c062fec43481e2819f002c5a186ef165e10140058b4300c61cc455386ef165e2cdc3a58df1019e11cc0ee8abe819f1bbc59b8b2f154e2d0c32481510e62194c5358a2f13da1b2c57d8b2513fa17f429981e5133a265c4d088691a0e2fec4a4892504263204067464982820544398865314d628bc4f686cb0c464acc57d8b250c5618b44fe853303ca26744348d0704262d92031ce2f00c62d3c31bc56f0c16164a31ac3910b89139e492864880c7002c3778b2f1686018c202c5c30d964694189cb37167a1da453589ed080a207c684903a83bb2f345b18bba80c71bbc0058313154e2cbc55f81e700c649845a18e2f0d220e1473884e715d20c7c0ee8e1f0c6a19140d0814708b23df4896841d02e63f3231ac86109ee1df42aa84190e560abc8dd41dd863e15bc0ee821d0c0a1df43bf9295028e3df49594605830225fc338916483bb110421f929509ee1df4925872a830319cc1928dba819f2d9404c81810c9d018e18986ef00162cdc06786ef00162a9c5978abf03ce2d0c59b86cb0d220e140c68afb1686194c5358a2f13da2c2c2ad81dd0ca618144d58c8100c5181647490151e76225c19d849106122de210ec3272535033e5538b2f15f62afc5a1865314d628bc4f686cb0d220e1458586350c6e156c06781dd8c0607745b1821c819f06340f3865300c623a46839015112e0cec10984910612033c92b4063933a0574217806289cf29ac51789ed15aa4a2452088e902b90c4e71792b7062511de3b984b30d510c4e00586ef165e0c4c59b41e59e321cfc0f2431395f61c045a18653154e29ac51789ed0d96170c0c692610e862ba48608e35217e1cf44d589a90c0a341c02d888712422c2c18984e70a5e1dcc35443138ca6156c4888313062221ac24884b108ed1d0e5538b43031a194c3658319164a17f4299874314d201b42788557103a1d9c3be877f103e4a544d481471826255a40ec86117711d0e2fe8a6b145e27b420f8823135626a44d78d0718262524109907300b621a449386490a4e1dcc4058ad50d1b110421f92948c932d9404c81a70c9d169e6a3814912fd14ce39e81dd03cb2d8c4fe41e3884e29ac5178c331042) (q (ReplayFast.packedGroup 6 0x123483e417f89ee3ae2067cb4f0f5638bc005882b0f620b340418445088e4a541fb8ad516862cbc59b856f019e2c2c0bf830106062afc67987d7054a19d42d3912d00de13a42f145a7880e39fa152c489090a46520bfc445088e4a543d5856f019e2cf43998527083e0fdc36580a3173e32d42f184f302820f341ec84e900de0a9473f81ef157e1a4455391e51335028e3998ad50ca629ac51789ed0bda182467d90b1133a268c2b2895111d223cc43d8bab014636341b881d92061028e56a8a6b13da2afc34891e51ae63ffc2318335014605fc5d440cf89ee033c2d3408381062076005885b211516164fb87cd0ca620fc2c2877b103a2562419cdf1252120764198b3c8107020c5a745959b3a2b522c2c6cb107e27dc3b387e10d562b5410a8d108107020c36582cd16862cbc57483eb199a26744749297091a1bf455389fb08e74ae455f4083859a2d0c5748b3700162cf43bd84730b0a020c41d87cb0fc22b54210830b0b2a04361f58c1311f241941df87310219020e166800b1b162cdc2248ad501061656478893a81070b342b78b43166e2cbc329894f1826125c0418c208b0b1dec5748b4307d620fc41c8595083e1f2c3f08df10e521c9c8f68ad51c0e09bc27c8fc506160efc2f688e31346200a239c00b059a2cf42b78b37165e194c36587ab1c5e28744ac85850c7a362c07286fd048e25fc6798473103a45fc04385d921f125fe3d5863d01ca38bc3bd8417040e3f340c18fd88b0b002c1668a1d11e22ba459b858513ee1f8456a893b9b3a34422c2c2cd167a1eac0058a1d11e238bc3d8877b15d22cdc2c2912d1cb2237c4bf86fd154e26fc6ce8ad50896112494a45858306161449d4a1d95d22d0c6098c210bda28a249dc93b1969250618f8524906715fc3b3883e8cff0e3450842cd859a2d3a292c4430fc23c7488b42cd8cfe1494166458981e63cc2292c56f19be4ae481e80e1002214848968471857e0d8a1fbc4431fc10b361668b4e879345445c5875f081a2e0a166c00b0b1218f431d86cb0dfa48a44c28b71131a25744c3852517e215ec33f83f70b860b34598901308e21f846ca42cd8d960fdc37e857b2452261c4a08c130ade170c16692290792261a2c4c6cb0dfa48a44c6895d001614945f8856f0cfe0edc1fb91a721861d9c3c3870d13ee1f848798dbb0b122caa166cab91ace2dac2f687310599149633f88330a4a1a2c5a742a799f6356466687331b1a00ac28583e702c60a9c1ee886504de24743888fc70e251a2e18c800b105e1eac717856f0b26177e2ed92528a4b2d3c0058833105220bc42d87ab1c5e1ec433f83f7234e1b2c2e1857b1eaa261c4c68985129e304c4ae8b710dfa39b44a08525143a11c64a08e6d14420f26609894f234e0f246c68bf5145a11c40f38a3e8a4b468c8df831f0c7a18ec6668d8d19f60f9c0ec85ed07be34a42ef81410a4a01bc34582811d85250659185b5161120ce4a086fd001619fc3d1894510b60fdc36590f3218620cc83a800b07ee19fc42d87a30dfa1b2c861894521e648a44c38c13129e0edc6dd87cd13ee107c8cb87331b1a2dac6b29103156d430e4a290f3245226145b8898d12ba261c73683b7234e15bc6dd8a1d96562a845828ab9159e0c0c50e4dbb906648a44c28b71131a25744c38e6d144217b42f184d92452261c4b28c13129e469c8c983c9199a1ccc6c6857f218600ac28581630e260a9c3b68a431b7520ce914898516e226344ae8987182639b44198c1319f6288659c8ac1161a2b5c5548303144143ce59f8abd21b70fec95050cf9f022cfa861c3fb199925163f0894490672cc46b38ab88cff20cc33f908b97e22d3a226cbb30fc202340478787089a20fa673c7b30032339a33fc67f169d40ee224883a8cff19fc8df50338f12112c809467f87ee1b2c37e867f0fd23d5481992288cff15bc2bd83f70b86261c6098da10cfe17b481e8cdea067337c1b880110a42038488387649fc31f844fb4f558d96337c37e8b5b245119fe8d386cb0dfa48a473689872346311c4a791931eaa41941f587330cfe332455e4f55929e464c0158aaf149611c45734e279b4249945a88e271f0128a63d58e2f24a925de5508d9d159d20ce4a08832816302c408049418f5638bc95c48338016216c3d58e2f07ee20cc4c38c131282495473a8da124ca2d448328733157a2c8c7fa8af89283311c60985ed1b422cc45758ac113f61bf455448338d961bf491445958c1a20ca1fbc3f7169d124e7f687cf1b290fde2ca8df109260504005877b0e961d1c39883f70d9615bc30682a116de17a431e83d109f220c480983ed002e252c37e90931ea920c62228181010d124e5a788310b2a37c400587ab0e8e1cc41fb86cb0ade2dbc419863d0dfa48a44c38c13092641945b990130fc240ca249cae315ca194c24948338ade179409d920e906316549008df08e87005487b83ed14523d522cacb4f0e862fc44a0800b07ee2d3c3a1883312ee060c31e80e50c7638bc37e91b501ca081c0c1856f010e20c42ca903a9063105c3bd88311fc220ea4bbc63d01ca1dec30586fd1f9920ce00587431c0e1dec5a7856f107220fc3e587cf0fc247b44198729089a42ac27c8fc5070644b446f808514c2337a3a1c00b10b60fdc4bb8417169e38bc3bd86fd0e8618ec31e80e5040e3f340c191b51fb3) (ReplayFast.packedGroup 6 0x3bd61d58d769db7482c5638a7f06fa2bcc5778ac714fe32244c48cd29d031f743fb421991e60c2c6db8897077e02a40e0821921b133ce3ee839d0fe5334e185837d19a52f1e2f590a70a2a442487786208313062429bcd59181d0c4e57a8bc715f100461b8839d074e0ea400885fd06262b6493e8aaa862717f4610899d134623cc43d8eb714f6367453b418986260dc40c48cf30a6e2c9c4ee8a1f14b62c7c5798ae116522c0c32984270ab63a0455b8a051d3f225c0ae4e81873a0ea45668edb150914de7b0853715d62bf45988b47161a46bc329855b1c6a26ac4d488971d3e0c2c560839d15ad14de7b091610a6e17f47e280651f9927c64f8815c862706241898ae116522c9c5908b1f0ca60fac5798b030ab63a043e687dd0bca2b34093830b23ba36da76dc30b122223c47164e819ab21fda679d1ef19e52e462ad8e351d3e26a229bc53715b62bd45778ab1060a0fac213865318be26ac4d4889711f21564740453795da2bfc5998f2d15860c142fe8d9f0ca63e7a189cf610a6e2ce459d91ef24c60c4c4cb8bfb18be2c1a510c2bd00dd14de76d81891ab214dc93292410fee1f343ee88898bca049c130407b80f60bda29bc1891ab214dc3fb46399ec2288229bcf611f861f343ee85e5024e14dc7908aec8a6f3a347de83eb18422e446db42618bfa3e1c57f920b061633d41f58ef481cf02cc0b380e68313222442185ed1ab2170c80e8261164e287c52d8b1f15e62b8459491492016194c1f58427193a14dc4ce89970eea23dc0c48a0506162e1c56641898782225c0c4855b0c7140762f68cf29fc30eac3fb4fd98d9e36327e6ce8d1f8509867c688890bda210c7e182611d193f1e3ee906e84c32224421826107520eac03242619112210c8538d590fee1f3484d826100ca012c7c884d30aaa1ed425f826d003e0822130c7cf0f9a1f2c85391091ab2423c1a281750c42148c28a851b119217ac8fd808d0116063c64c81230e5a1e643dd826105fd3d565598f5515813f0e7ba8ada99bf2d1c92f9222911317b46ac88890ff1004657e8aff24162a6453f801113120902444cfc31d2233cc7b08fc519be2c9c54f8acd201622246ce4fc587563e3266fcf6100ca0ea466f4fc39ec20e741d080651d213c867908b469f7b16bc5644f7595fa2bfc5778f558c5242fa749cb1f16522a7c59190bd159933ce7b08ae516722cec8d690be99bf3d8466f8e9319e63c865998ad91e5a3084329830b1f3d33ce2d78cf299bf2bf457f8a9915de337c53f4583963e2bcc5948ab7153e2c8c56686cf0b053c768cd8b02907f00742bb883f0bd514b65718ab916662bd458f8a87084e14b2789cae315722ccc58f8ec3909e05f275ccaff109e2bca73fcaf9161216bc5914e5990be324c5c58c3e937326e47ff4e0783ce0e140184dbb95d62bf45a38b27151e2b0492f852c8fdb2bfc3f68b0e9b130214044808719cd35be0208be49acb0adc15c834a9ab31be440e4d17908e0192688cc69067533ce5818a9b15922a0412089891b39337e31491f497eb342c1ab4bab8fba28a25d4c1c5008528a61ce8643062e48543eb89e30ce247da510d10d0ed24922108c7dd0ed20c5c10889591352336c6c9820d083e3c8250ec849219928662a088c893fb2c3c3b48b08937f3ef45614969a38e2cca3b0caf90ed22bfa307c7610c1e204240ec81d12d125fe5868851160525a6927800a9193178c46485ea927717f485948e386160fac832842122d923063b181f70d3520fe2a284fc9057023490c47b38fc2112442047b1959a2b1c3a8c5bd14f51a2e28589688c0b2ae43298aba817302e46b785eb0a2a17922d3d05f214e13e482f92bd11811656306912d0ea23c4c15887288b0b13dc4f545258fc240cc41e441b970a0acc20d449383260674091400b8dde002a239c595166d0fde42d8bf087a3366463b43c9888e021410ec57704390b363ad8c7702824aca067c665252102d60c781650f65020e28a85ea80232b6c05a8e67158d002e005808307920042051cb8b0ebe4072008c2cd0016020c0678d8b07a21114585863d0c760fdc18c8b4f0ade1a2c29280a3002214843b2902f17f90fde5a18b2f167a1ccc3658abf16d626747ba8d1087a30f443d58df10282124a1e8c28f0f1211147dd90990e550a9e6c58789088a27f41e882a5864e177a067c2cd0016020c1fb8b43166e2cbc06789f70f9a362410e85850f561e8c7178605169e028e1668ad501460c0c239425d929e304c4b282a681470b3459e8b4301062cbc2c98b370ca61b2c2f680a319f612cc3b58d171339028e3998ad5166e194c53589ed0d9617b405185a719f642c42158abf133a15942b38ba923ca23cc6838a18819f0b34005808307ee2d0c597841f088a111c94a8787019e2ec47e18b0b0f961f3c12e8afb054a2cf43d88ad5166e194c3658cfb133a23cc68386fd154e0dec10a86ad0b4a0d5a3d8c5fd16490a9627b883325562dba12ecb0b00161114223929515aa2d0c597817f167a0a941818abf0b4e2e7c65a85e309e605041e684e900de07d41a28dab04ba4a7a2d3cb370ca617b467d899d12a2125c95c42a5967a002c2228447252a149c20f8b43165e2cdc36580a3173e32d42f184f302820f341ec84e900de0a940fa91d7253e09741a242a596862cbc59e8733157e1a448f292931fa2))) (q (ReplayFast.packedGroup 6 0x3a4407583f5015133fe67f8baa9383428454043f58312188c6e483f51cb2217c5618ab31f8627042ad80651356004c85b889687eb09841fa8edb8fba3ae61ce887887eb3d843118f8d1f8a0fd45a38ad715523ab431ccd0b1b390fd61e78f6107ea43e42ad88971356208c76a43f586162b647c390be84c33d845618ab7158217f47aa42198376427c52a8be483771f64224902c815303ac5588dc91cb200460c4801115ea1bb45c386ed15fa2bfc3118eb91c6a26ac4798e1f1db62b1c1d48d9d1d1a2a6411d81ff04ca382431c87f880232bf41f58aff0312188c5778eb91c6a26a447c8c13135627445798a4f0b86277c00888011eea0fd4287888b10ca234c78488a907d623cc57f8427142627445798ac704c20c2c10c80a9077e33540dd90d89d0741fc5d540eb81d62d3a087c10f1f61160e3f882450ff103ae87085830b4e3a4474186530656441c819885f234e3c4c00986fb01d5441e1958f6100ca43f67e28f8c9d0743f442e87d90ca63144741483790ba1f643289033234e1dec7528747106e20ea87ec63d0c76194c32891d515ea337c3d8c7d90f6240b287bcbb90b5e450266fc0150032337a816c85d0f1220ea7e2c04b0dfe3984322819f032a36e27cfc3731d6b0e1c53d4cdf802e264a2e2c37314820cd40f08eb48b073a4419585c5108637247b08f8d20661be475480eb0b052e468168b0e8f631d148f645c5a1c243dc7cf86230656372403285c50f62217c6e747b1961a2e445a345c5860a0cac66f903300ca217c00983cf0df603ac7e287b1102a38941f389ab1362225c43d855b0b89337e66f8b26a1ef43dc6e48eb8a1ef3e7c57e8dc921ee3e32819c85f0dda40ca87bc85f0656373c0324f9f9d221fec31183051b923d8487b90f90ab6225c7cf89ab1c6a2ca287cc7fb248242fc58750f78ff63d8418286230b862bfc5278aef15e6274485f8e352182109c2f6850f0c0226ac4d48897182623e42ac8567190e371c09388650bd222a42a1813502f61912879c85515e543860c48b4e843310cc10c508990aa422281ac04b2069053e00d814e972b0c0c5ca4b79834243823aac75516f1277e42489de8f4b19c43d24ceb8fc633aa1f9c84707e5269e42789a6a1130e1c84441dd829207721afc7cb06bd043e01d810e996f215465b50ef8da6424a4dcc373137114ce4238532a1cf211c8fa414fa296053a871c67723910636424818c9a6f0c6469b4c9d9092327285fc849217d43860459170a183212486050df80da447a86ac84921a93de618c8f788b2b19942ca444d90b61132109c6cf0425130e2c884c2a19b068491247a58fa21e92861c325233142f632d9188a167007c87e509b8dc644ca79fc60d1e7d2e060348b8090631e4c4184c5d863631727f9c7df1fe542662b9914299d719bc675508b8cc6437a530c57314c141f63ef90e29c8b19cc72243cf876e0f3a460c66911813f9618d8fe4a0eb1f747785071811e439a7fcc47b1ff10176160805c9f3f0c142fe8f9f10f93cce04a809708d13c763a68f329d8f10bc3ba88249d6f18a46e24e8f85ee1192067c745019d250e052827a91f73e7c93845c596062b24540837d0b891ec65878aed15223cb456c830b1996334a307c54109a9062675b81891ab2217c72c8e8f0c1e03ac009894311f64382307c6650c1d03ae3a3885f10263a945c582b316f60ae429f84bf0f721dfc15e921301d6373c11c87f10ff2134c3e587cd0f9e046408d872d03ae1774061803e81d7217c752874710262e2c1598b7b2426396485b82b90a7e12fc15e83e70c2203ac87083cf0fe21f2c39685dd0f6223ee78e80648f631f3c3e687cb16f61fe41b884d304b6075c01f80c31e3a03b43f688fb11e60d4c3d84e8f8312217c6ac8ec71d1d3c7675c87ed109e3c72747c1891cb2217c75b8d591f1a1fc43e5860f0b07373c2c18e8f1b9e01943f887f91f86091442785838b062c82819cfd30c1d40b64278b029f8b3b2c8d386111716311417e88130f7214fc1f382bd0ece1e64175826506e23f1480ecab3156e3f362db8a789f8b1fb441089ab11d2225c19a855b019a2a027e1cab7109e2b0a75bc1891ab21f6442c87f08c1f183c3ab8c2e939730844e58eb69f7b2b5c6ce8aa89f032b346ce8a9e9e2b145c34a4cd58ace335267fc66519fd3a360fc902c8d4f1a9c1ac4b95819a0ddc5ca4db78ed225e44d48820992b2bf42d78b26991716bc5904bc783fe0e9c81688f784da09a417d823a91131d6c34a47af86e60df453c418983123a5a31cc7af192906260c485a795ee2c842d78b068a6f473464c872c831306246ac85370b4e222431c8d59031214dc2d388891f1a0ea43fb87cb0f9a1f3c3ee9113178e049c47b8b29159a2a7c1f58db7247e367247bc5fd1ec20fac610899711ee16bc76a8db715912f1e5e385e491133d8456d8af315de2bfc2138c5f135623cc7c683a90fee1f2c3e787dd222649d22d3c5a71d2118e67468ae08b4f14dc7b081891ab201947c683ab0096373c3fb87cb0f9a1f7444486390e8a169c0678697097e07f426a87a70f6a1ca468988bc8c7342dc1f58f610c72200493890710bfa3e1c7c0855b1652108432d8897191518e64ce899717f618e47968f15168122267b08af315de3dd42f688889d972bcc5778aff156229fc21388a31d96317a790c3a91aed) (q (ReplayFast.packedGroup 6 0x18a0eec1490aee030c71d81dc9eef035407c80c29eab00440558f75063235bc7aa8ec49eeb1dfc14790dc9eab13e405580111e26023487e90269e27006422a883300d629a2762c08701123b12782c9f90c7318e40438ec5810a09821e4c661002e45641e44dcb85aa081415e904a847f13c48174063829215dc18c823f043a17ac1e584f100c535be3ee82c713f2010c6b74dbd8eb236f24d2c9a51f19337e18c91d3029238ec69b833f0185330e034820117a1269600880ab134a1d6437683a91b7a1f2c3fb49a5875226924f3c6f5074e444a4d2c319205e40c41a3820101ba01ba36bc665073a1f7416389f90dda1d147468f7724051786332874d255e062634d8e2f0d2d02ae00881890156078e3ec809110ba2ec44909140815706245778ab316062c1c0558f05161e078c9208b0d1baa0fec4ce88e90b7a2a042f089fd0cca1bb43a2869703b229345208ac88bc32c349208dd5132e2fec410842d0dae2b220f1d033015506260f18c8b015600442f087672066330c0c48b290fb2024442e8bbf176218f45dc41898ece1bb43b48ec516461d1406786971f761c9c3948bb90562051c0c491910aee0c9c10c8459033e372a4b0ca550032427c8079029134917864b089ab133a078c055801119862adc2f088431e0a1f6404889e68bc300442f08b290fb2337a4f3cbb11e262ee22f0ca5b143e277400889e7103e208470e8623083e10b42178acd16ca1f7418f9033164e08746ea8bbb20e617b4287873110d20a6439d92a5164626046488d470bc21bc2796cf7d05293c4e31e84471d313c168198f609d9f293456c4d758fba0e847044ce18fb216bc66fc09110ba2ec44908bb892c3078c7678dc912c1330e2d781e296af1bb40544961815623cc0f1855b1f1a16bc4ee8a1f14b62ca48198b27021e2934566410f86060dcc0878b56924318f4223883c83e70c0c44b41e38156004457b8ab115e640cc57e90f301d62bfc31481f3133a26ac6ea8bbb19ea26542f68731158e1d840c187dd0cca369416381e283e703ac8198afd07f61bb447481f30ece1d843328745019e3eec34b87270e52337c0ec8189148215dc6c08ac683e72bcc0758aff20662bf44ca81f315323fac56386d7949a3e320f9d03315fa03ac57f89951352304c6ea85ff0bda37ac5dd88e90dda293c4e886770fce08f449081f310d2258436b41f38e620fec154873b14822be4563866503061f74163869703e6264a490d03315fa03ac57f89951352304c6ea85ff1bd62eec4b28d0711d218a41fd8a4f13a219dc1db85c312420aa439d8a4115f22b1c33283a1149a35d46c049219116016c469896d12421d0432d8ce919c211dc16784b1198503ae3ec809110ba2ec40758cdf0c7a3a62743cd01058d39f622383c88cc3198419381491fd90f260a386f1011618f441883c899371bfc7f0483189f2409a330c793051e20c433885b389f21cba075c44520b102ae00880ab0147217c051901881573a1c74b8dc91ec23b5407589d514a6285c92080ab15dd03ae6e48ed50b6603aa31cc4f70efa27e45e7808881d737247b08ed501d6004457b8af315ea194c31c8e7d09ee1df43ee831f179e27e40448fad029217b47018d9f07be265c20f8c9a81d73a1c0088dc90cc2387c322819b033e068431180eb1d2d3a7e19384591efa41ec06147b18fba0c7c1b4906106dd03ae7b08ed501d649045778b031b3e265c5fd85bd184e2a0456487dd063e49e2075c0eb1d363d84645855b0ca61ec437885af13ba287c52d8b571d3e2b32075cf6115ee2bd432980eb0de239f474fc7dd063e0da41b783a1046939f61fd8af31426293c4e88f61158e04341818cf5085a2d5c0858601135615942b3883791d21712330ce871d2e37247b08ed5106e39f44ea8a53142e4904055cb0716062c146cf8653133a265c4798bfb0b7a2a040558f0d159102ae181842d06e62d5c21d8353104230cc05586609cfb20dc6e48ed50b673a6c645855b0ca616bc4ee8a1f14b62d5c2d98acc9b4b208c40f841f0ece06022d9c7dd0b663c145424b57860610b41b98e9e906f37247b08ed500222bbc57b8af315ea194c31c88370fba0c7c4fc8b571352304c5b58d9f0e6217b45cf81e301ca0a4422092a696af317c4ca841f0ece08740c0899293f319c4835483795de2bcc3148f61158e04341818cf5085a17b44d58837173e417c44b873103c615640728325043120de4fc8b6a81d703ac31c87b187f616bc59186051b8918e6579876115f20fec4ca860591ce33322d3caff16523cb45a38ad91c6617f41fac303216103ae8d08b51165a03ac6e24261a1ee337a10cc08b028e17942f585151c06429c31083e302ea07740c484fd003e0a520c4c4f905220212086caef15e62bf45638aff19ea03ae4738dd4802300445a740bd861639f2054c66516ad00462d38e91015203ac32986510312188c05e8e1f1b4a043472c801104321bb41fa8261073a0c5c5228e8d222608d21fad0f91619098632982190dda3d8432d865104c23ddc2d78b29159a2a7c31c8e3484c31cc43a28b3f21822d0210ccb3116662c7c2fe90be821b2ac413090330c0902f632d81890c7618f441b83f5043221743ec8cef017a194c5988b1f10aa194c3e28651234e2cc45678aa11c961dec6ce810d11e10fd63288605157a1ec41f640a98b4e) (ReplayFast.packedGroup 6 0x18a430d88470ece34ba081c0a3043a004437087db14da0c942a88e6b002e1de40a38f7d07be0f940e6810300d605dc6c34103883a291443c83a9020606c40d14a6d8146087400886e10fb629b478985751aa23c1424090270bd61e140a086c10c420b74291851b0f753c4e02180450d8935462f185e5028e3964603c481008929b610e89c31aa21de46f88a6d144a05048de8c069e0b028c85380110dc21f6c36286bf00861e147db8575052a051c7628e0307c12da625e8b689d8b0c645e54eb5864a46aa74dcdb91f193a3e55c8303159d354610e89c31fee006400b80451aa104360868ab09aa3458c6a84e7b897242ca735c6c1045a073495391349cb31b147db86be9c7715142a086be8bcf179c6c385131e2935f63d78eb49adf150426740e980960eac0744d0d864a4ac41ee83e50572413267bc0cf07b933862b0904b064a021a662c3031cf5322e3338669010d31e61938c78879b40bc1e6805d0a2e179a619c82311ce2002538c36f14e20f925e3c42d1ca92eae17f82af05720f72104c2bf04112e461d387f896c70ad406783e2848b09145614a99909235f2534c8890d2a145c0374a3d86060dcc02a49c39062051c10e86f1010920c6045808d10612696100834a8ec31d8457b490d93d228ac533888491ef27845118a5f11091dce17d822504d518b65a3862d0daf342c71246a39f022b82316cfbd15d518ae4278064806b17f401a46038cd21a8a2b0ccf707c5157e59c8ac1155228f456b453395323fac55842e18f821edc17082fe89431ccc55e449190062004867873316a111fe1928f6a88772d8c34340358ffe375401a873315710d06735929d10450ba61fd810a84fb0b8c17483dc84a72b5c11fcd9f1559085e216835284231bd45e341e38bd642d42f241dd83a20dba0e1c37306f62a4a07bc373198903ae3088b8b06b607f434b40cf85821072055c04100860daa031cd0d1041015676088028023004407581e301d62c0c5838aef01562e445878055161227f40318b0d134a2c14881899717f620842168edb1591018e72c80aa80ab03ac5878b9116062c1c5778a1714a6275405580111cb249045868063160a194c0f280cf1592015454d86cf031a202c1bd85330ee61dd407b89a9135e304c4a49073134e21a427340f7885a10ec6138b65134e21a44d181a907fe243202acac9085a2c1c582865315de1c045818a1714a6275418c83b7047a0e9c02a86fb038643fc86a899d132e18b4315895111e62fec41087751126229407b8897061e0c347c6886b0096124447b81d90d0d03de21687c70ac244fc1ac8fb106fa03da0e1c6530e7a1cfc0ee89ab135224ac60989c3100641cc1f3888710ca27bc1a288cb018a07640e1858b112e12447ab41c3914a23cc21687c70abe21ac10b83591f62070c1be827d00f203da0eec42d104230cc21d8c270eea269c5b2807d134621a4470887b03520ffc74740cf8022079418c8d6f0fa2094c5d5406381d600440558e590632199436b86ed019e2d5c3a281e51eea330c34b9141028e0844010857700c63ddc1a081dc8423128423f8a6881d700440558319134a08fc72c860304222bdc5798af515f22bf454c80eb21e61b3c57f928b1d6e0e7448bc059135108460088ce10c0626940558e59047e3d84108891719162cac59d8b351c762b42645cf610b5e3a4a48bcb4724223f12108c0ab1cb208fc30189a500220c646458f61073a3a6c2d78b2916462c9c54f86cf0422016431189a91b89180e4d280ab1cb208fc8d380110632308c7b0860315ee27445278af315ea2bfc3b08af915fa18a44ca87331a5e26ac4d485ff0c02254460989651002277c18983e7110e46cc48b81d91d0735043434c238fb221746774603984626940558e59047e180c5958b3b166a2b4459c8e3ba3de46b46bdc73321a9180e0558e59047e3d84611855b134a469c00885af13ba287c52d8b1f16522c8c5668b27085a1da439988211b6e26a4187830d182625943ff880120e6277c38785ed0c060f9c44384d91f5a3174435846b1d89308e37d80ab0fba30025f2c443140528a6187886a847f004405581e5047e1f6433080eb10ba31c45d8863d0b5e2ee20f2c3190ce60a447ba90dd0efa005c0a383e303ca40ba11fc0ab00220c6471d87cb1e0a08fc70f801101560c644d28e3b0f961f445f28a291e0a308c8a3823f0292115400a8b751efa0f7c29e805d05fe1be43dd4c2382921f4418c8fc2847f05243e88d7b047e17aa5f2c0ab1c761f2c61a46399ec2207a129c6710fa21f2c00883190c72094c21f8e8284a73c4c8a383a70ce20c6400a8b7509ee094c8d9917d00ba47dc39583cb1845094e789801502921f4427b85eb0a7a451c37d83a70ce20c647aa904b068e1c6c8fb87bb04a62f927aacf13002a052427b85eb0a7a2dd48a386fb06320d0c02e80c3230a1eec1e5825314893c4e22080ff184538ee0558011063235bc78983191eea38ea789cf55002202ac7ba83191ade39647b089a51e0a3b143e684f91e263974853820520a646443b38fed15ee2bd457f8ac710162a627f6c5af1daa2c8458f8acd10162a7a7e2cb3916622d1c554880b15ad3d5600880ab1eea0c646b78f551c7715dc0a48e3b1f873ddc7c64e3b8292115400a8b7507be01749484063829215dc18c808d1eee07741a1904b08b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238c51850cf82fe39f400a50b587620992859c4bf099d429e8f28b53157d353637b8d4ca14b11248b450a18dba198c444507f8a8212040f14bfd888a2ff283ec447028e3df2839cdc91461409e2ee8147204e467a835cac119762b5a63cc44318f141868178f2ca0b30c642ef504d8bb644b483382a4a067372495c50318b6a2a7a816d0111c952cfe59f86551661392e25c848a821b2b3c725810c9d83304c76050299b9215bc92e50118cda19bc0434fed8dd609927e2c9fb154d3f0e07482a09f7b417c2f185e509e204ec6f883829f6f1994444417f8f2213dc5e7817e9f0333544884f778f8e0f027bac72b055e1eea7b5c39b06d1263e56a847319a6263c55349618886258279ac609225a18342f6856f1b42200c66182010cd2199c1f38d251b1120fe0a48083107e17ac29c87bb055e0ae48254961869e1f8418f89451efa1e243c3814712c11ff66238c13216e2dcc6158ec10ffa3cd27aac66903ee1a5a79acb531d2a0cd42504f2d864a005c145915907b93c565988ac119da2aa2782c14503c535463ef808d1aa13b86336866f01091a3e3478e2e9857311c6098da118562cc2760d06515c62a5c8778aae9d63366c56646478c8e2b8274fce9f19f62af25b4c66d16d20062152c445054a021a71dc6630946180c71d87d69d3f33ec86d44f38fbe13ca71dc3271e2513ce71d866f09e53a6e59e8b2f0e662d0a74acb31185a45d2735c3fb1759396656a8b43157e070c3488fd09ca7079c55f4e03a30e164a700c8c909fa078c03590a49b0f089c30d4d7b8352118a6aac31906c6101c15883e29aa321040cc81e30bd612047084d338fb221747584c958f022efa536c30307f629b2644c9db207d23fe8549217178223fa538c1d503a229c263cc31f0bbd2ec61c28a7696eb18ec31e8018947b0fec51e49d787f6275c18183731d8129b676089d682ff15bc31d879109ee05fc2f586711e69297600a8019007d276e0d7816d02e2165a4ccc66521d5238e06b8598906f0dcc1f580811fa2238c4ce8155106d264e2b7903d01c20ea472983a916b638bc3fb492196062b345708a8519a60fac4cc88f092070e9c481478f97362624644478da4fe2b92310c31d1795179e3c790108baf08a41d08fbf1959169e71d84811cb115463ed86e91dc114ce00887db006a14cc42e89208a6700d400887db0dc221740488bb10f0244d2051c3a91dd5010e222907c806b004402180350cda19bc33580a3028e068418940a38a66028c00886e1006a19ac337866d0fa6010c3228e1f1c36151c29e854b02922dd430d84e9214e08a417f85d700ba1eea299c0a3002200d4335866f0fa6010c3118551029214ca2a8c6630cde19b44bd9179130225f44c9894b130617f46bd45339c3e0f32248c8f301ed0f3622a84e88627022c042832709d1094e699881e806b010c31180110fb61b8405185e7006a0c942a88017028e068422c83e50de239ac1f381c70ece3b547b086391352304c74b849110021cc4788403580221f6c02186e10bce028c52e8ec5006a1de477c80e923220504129853309723c4a12ac42d15ad094e4d683cd226900d600887db0dc2297476280a30086188404581470a663c4c01a84811cba429c70182951f5d00d600880430c42022c0a381a116f2028c3ed86e114ba3b142998f610bce188c35f86c51e0a1d9c10682330bd2136478082550b4e18e44d589a911e6304c4b282530c960c4c2488035185a2adc5e28b228c97018456046218fb61b8432285e78a8e152c35f4533833e068474f44e99e5a0f921e6c78f051e1cbc63c84f90089086617182e70d8104365828acf12ea2a1a081cb0f15862b644ba8a9081d30a243a587288087004437080a301d21f44337866b008605245cf80830bd6429c04784e91aa1020e0a48083173d03a600886e10fb603a42a88103011a29b2081c10d00221f6c37080e90aa2028c081841f135a051c10c864b186a179c310902f080e0f342ab82ff0a661af43dd453387ce1f6c36087670a651886192801b07c6071c93b806b20a6361a2f3cdbd0bce07e4310817506c5192e19286e10fb61afc3628767038a07341f183e708122f44299ced51ec220844d48c1309223a5a10cc0e902062e5c051832500221f6c37089ad1ec2064c0ce8147021a107c32583e3038e073436087671d361e342d38219104226a460982531d2e00d4299478d8dc229643ce89da8c97380c6c384bd80d63802086c0e9064a028c00886e10206107c3ed81e50ef20a44722878d0d821ca40a08b97041a1cc41f183e71daa3d8464a810d1dd60dc474a87ff186626744d188f310f6192c25e8acc992b3d849208c95100230cc7c3899d11e618a425ecfff156d08665668a9f164e2adc7f5882081d3004437087db14ba03a43c18e3b0d7e17ac25e8f3481d3028c08180110fb61b844d6819d0882051c76282190bd60c9c0428481216603a47c645a795862d0459986550b4d095637087db19461a5412a879d0fe53546310829502ee412a3c6c4f70f1a2f3a5e0c5450a8233aa53ac28507c5020e0418d5484a72b3456b8f8704a508660088ec5043129762ba85771e2526b672c8a5d17821b0210ec70f135a2082081c0a3043a004437087db0086040c046808f14db1e0c53a40438cda19bc331897b12fa26044c98043004201144c1894b0bfa) (q (ReplayFast.packedGroup 6 0x15bc3ef87e1043e012c115808d0aaa097450c84d4845715bc0f18e0104ba063c08e41f78172052c2618f40829702e408f8dc90ade052c05f87890f0e178c2f58083028e0a920a5c0b9094a372408f800b128a052c306912d0b220a0413f894507ee15bc8c68107064e2d8c41f414b823e251405c84a9091a37241fb800b0ade178c2f28b9f1af215042798147028215548c68a3104ba1354062804b2362052c55f8e9b15aa0c0c72c414b96a6407c3f48987129e311c8718e94817341cc92a8609225a18340fb811f1b92002c2b780b918ee3d5444488e30cce362205cd2550c1218342f681f70172047c6e4800b07ee15bc0a587e10456339c2258841107a1e043d390f9043d08ae2aa84d7099e012c25d821e829749542f681f71b92002c1fb814b0f021e1c115414ba4aa182430685ed03ee02e408f8dc900160fdc2b7814b011a3544115c21f1dfe012c115422da0fe17aa115d255225a37241fb85ed03ee087c17e90b70172002c2b784bf003e166411d80c504d6099c116837103b246fc6d0899d11d20cdc516414b8ade339c0a588e3215107de08f822b1b92002c2b782cd24aa3a7434e8c6b225a182415881fd057a07dc3e9866712c220fc1ee841f12d508ae6e48a310172047c6e4800b0ade08ac304851909a2051c22382810bd6409441e907f0f4e133a28cc0830292052c2f544d1823e372400580b9045644b44b0860d0bda0fdc2b782a50aaa135c2678107145a468c02584bb04ba4794062822d237e407c3f48c151d3d0a9600c9295204e078a140c147088e4094420422b8ade178c2f28b9f028e485c0a5801709fa011452e855709a1052e2aa8d6e8173372408f856f011e022c3c492550c1a08ac3d9814b003a02e40f191fb04ff28c412ec1af0ff9052e11592550c121834045808f023e3724005856f215213f42448a691b92002c3c4808f24aa1824045811f0ade08ac85484fd0c1a052c83f825d0bda0fdc10f8eff1461087e808821e84bb1f7c708422ba4aa44b417c85ed023e1e246e4800b07ee15bc2e18043088a2514140884105de1f2c3e7820d11122ff41f38a310b3203141168b5304ba012c8d1822b09a508b655f8b431d362b548f28a6c845712bc6d1421f9d36146208fcdc91462087c08f80db063a37241fb827f095218ec31e80150f12002c2b7903d13b617b489685db045a08ac84682f921ba030c89287bb0f7203b41b884c1105228246808c8b041a468c1528b3d15d22d0c56a8cfb06164202152d1bf1b42267443b8e14823f372408f8a30845744b417c84a90f121f842248e870462186c17784c1056a1eea08fc22b0c1a3e641fb821f003618ec31e8015003a0a9489682f904fe16442f684a9091a1e246e4800b0ade30ac8d3867521b6047c07680bb0fae20a441a87bf0f72132c39882b5207e0bbc1b8820d1c8e2afc5748b4315aa10846b94e47a16e43dc709d1a31c0f1b347234c2b9c2630ac5538abf15d22cbc7038b42985739b461591a29c270be41138e130c360afc26087ba985730ac4c38e159de640c48f94e13844e3436025826680171b8c005411f894a01bc17c84a9023a047c81a84cd098a132c1b883af1c921eec8d387310a32407c78a8d0d0fd1146655f8ae9165e2cdc72d8aa6845718ec31e821f002a09fc11585189a1b3b044c3427f843e37242b790d8845700741fb81491f5a0c9c22283df097a13f210fc63d0c76372491e8d0d094a126c10f863d0c7637243c48087063641842618e150c1a44b417c827f21ba08ac71787bb1f32384c26592449c2b18ec31e84a50936021c83085199e021462686d033043d322e3c086e30c3520de63b8d60845b111482c421f8c7a18ec6e4923d045a126c6e48789010e087c306912d0b220be413f822b1f3220dc518422b889208ac177421f9b92087c5184c798fc21124115832106dd087e11691870936021c780821f0a3120de7098329823e047402583ae843f1e2431e863b07ee37242228f2d02820a2c067841d1f32343471782f90456087c3dd83af099640fa116c63d0c7637241168d8b16ea467a116c56f045a1bbc64590ea845b15bc92a85d9045a469c6e4800b225a18342f683f70c7615ec7cc8c79065227b45178b3d157e2ba45978b4316163a6c59b8cfb060a23ec2b285671cb6267455388f3106e2b5471b8a30906f0c146698836865308b417c85ed0f12404419487e1089238dc11288191c2a013413f82b5214a099c04387bb0fa6131c2454329865228c2808d01f245230ac4c34e37873e012c3b943298bda0ca23fed035075e047a194cb53216e166406290110ffa012c26984af1c6e416c6d1801f041a0ca413387d7009a20d41775011966230b4835422da02208b263cd255225a0be42ec85db0bda1e241fb8dc90ade111463c82810bbe413470983e105de1f4c180902d09160f9c02e820d001612bc3dd84c72272166409180c506e241ac6d18abf16863a6c7e8506b957201545984da39b46391a3fec7fd203e261c914425da03e48a44c688c7130e311c8d38b5325423a54169825d249a41aa74ace8f1d290b4e52182d3147d08b67258e3f045a021a40cc2fb103125de4bb8ae2a1f3012c7bf50f78fd2261c4c2894f16e21a041aa8ace91ab2b8446a8a7c821b043455c50e18c7a18ec33980170f2621d286ec05d2239436e3f082c6a1b3) (ReplayFast.packedGroup 6 0x26a4399865511e6304c956821d041e2e6c4ef8ccd02c6142c237830f16ed052e3ed87f11f361fdc6008c7f181e408c1d4837110863e345a987d10cde260406d859904fa2b3454f8b27165210b45428b0301de2c7c2468243098212945a9866b0cde2bf402287310eca036c238814a96a72b345428b0301de2ca421687db0d8208341ab88f31356309c7b1862117960c6c4c042438ece1de44108b2313561ccc32a895111e6388c343824306ad2bf658f8b270fa619ac33786b5164601143dd873301b635940a5820506c509f658f8b2710863be480384d509a62c8c25287a70e661afc30d814b0fa619bc119902f04f929d67be907b07bd29b610c83528923309c2168491135529a65668627159529865618ad920f22d1a451c8a3159929762b0845494733574668882091472ab453d88a31589286655b8acd085a03da4f8c32514e9238e2b988e2935b0804037498f8b32135c3e885730f4e40247c7497d89522d542ce87d1018a1a640ec833a8fdb04243f6496b92a244c424685b50b1a164a4b0cc9716362c9c2f78afc929b0fec4f8492180ba35c247fc4a50b39175e33586e90bad1b1e0cf86408c8b1f4c3ea848a8c83190400586448c0f15742ad8b008807253c6c681e10d8e304c32a8cfb199a1a2c19784031222221c777860691db198c6ab48c981c612a44488d9903f215c42b9897c914f1bcc887412581c60ea48948124907f20a441acfd7002120a61d587ec8ffb2b645768ac315220fa42108b950f2e2bfc4218db28f6732cc3ce88168f2f2b0c0818a9111e6242470247959c4a239c939474387f610b46ea815d1fd2268a386c85507f60cac5fb927300162b7a351c387085a38b4330c8f302b918f613c87128c771d2c68f87b88bb71f7c67c45958f261eca2a0c1fd17a1146639c873b110d13ce3f08443107913464888bdb06a10fde3ef8797107107de3c481f68793414c93b43b3828e078a1c1c6630db21afa1b0c2231fe50d7e3518b2086a70734119432985121caa17cc1c504750b3609a83c4858719bc50042a785620a52152c6b106a212c47ab427f862e09fa14bc22922f509fe07e8f6a84bb2b9c2108ad2843f0fac737420795c2108456640b58072229a005c00b016a365c00841f78fc240ea0bfc3e911d9052e4908b26823f3ac457040f98dd6361a05acb4f0017002c1fb8dc9249d002e0fb912d016a1dec3068df111be10140a5811f048e0fdc2b780f9001609740428383063a036c061819d10821f2c20d872919323492005c0f9016a1dec6e4800b03ee44b43068df1040e237c202814b023e091c1fb8e7d219e087c52e80450b22134a07cc1f7225a02d43bd860d1be2237c202814b023e3724005824702fe0974042838301f221040c9844b215628c406b832881f31f3c51880f914c1097605a8dc90016052c0fb877b225a18346f881dd040f155427b8f7482ff44b43bd860d1be2237c1fb8dc902fe3f0c73e8289226a1f2c3e98a5514ba1cac42085dd0e1a0f8c17e898b04cd07de2b780b516de37240a5811f0ef63ef40eed2352529052e08f8dc9001602d4123877b07ee15bc04586610f66052c0fb85ed0c1a44b46f881af03ba10145c0828305f203943e587d30cca17740438841083e081c06d80c3020a42348928b7306e209745748b0b24f6263a12ec27f130e26146098b7117b2402a103c417058607641038a3101ae29846fd80ed06e2097413f8abf15d200c45a1427f9c261fa212ed0b7130e26146098b7106a62b5c556887d158907de2b7811f0bca02d4330808b2411052e045808f0fbe38c433589ac823f18f431d8dc9247a02d40fb9029016a047c0a581f7a25a17645c0411f823e126c6e4863d0c7648c20eecdf124b5052e08f849b0c7a02d46e48a3121323cfc6d88086823f18f431d8dc9001602d43bd83f7023e4954306912d21c216542ec8df1080a2e043958d8b14aa404c52e8c99055e099c3a1411f8c76372405a83f7054e19841e490cf16ea28e205ac3f71b92493c05a40bf90fe2f744a640b9866a2a4a05ac0b9023e3724005856f02961834896860903ee12a424d8591043e02d43f0831723d643746b2825d0f0202fc3c386751192477c0ee425d8fc215bc3d988410f763cac2aa8ce6816b3724518811f0172052c306912d0c1207dc24d8591043e37241fb84a9001615bc12e8781017e1e243c385eb119202d4646908d06e22dcc79a899d11e621dc928827f0503407c3f4427f931e2ba212ec11f0172052c306912d0c1207dc24d8591043e3724005825d0aaa20ac42087cf21ba35943dd425d823e02e40a5860d225a18240fb849b0b22087c6e4800b0ade078c12e808b1e5635440a2818f010a2104846831b03ea0d7c14b834a84bb15bc24d8e0103c61644304912d0c1a06bc6828ce7023a437417c84cb0f75087e6e48319205e25841b18d5520fa0d1c0fd81f5029206bc1d9803f008204720fbd0330171052e6e4856f24ba02e605c84a9023e0fdc6e4856f0296130c0fb8781017e1e243c385e30bd6232405a85ed043e41cc115c04b023907de83980b903ee18342f6814b0986129424d84a9023e372400583f70ade08ac4208f2b035e0974224921d19ce1314265804b2476153410f85dd0f2a23fc1b08a6084bb15bc4158e0104b908ae05c860d0bda052c261849b0952047c6e4800b07ee))) (q (ReplayFast.packedGroup 6 0x1444393413b827617a2026c04d04cd35763f182290dca34fa6abc7850f0600526a8c4bb1c79350e57187eb152d34fe3358e84991325841298e749823343485a4beb930a2fec4c3890f1ad92fa637790ea977344b481e415fa07a166428f81770c3900b60f08009005a0ccc0af8ea0974b23f44cb4a55807200ec8428a0a85b3207c16c88229443363c51c8c110665260e40886950a3e30ba4bbcb4515aa1f8441d444b889600524a5ca9d13f62c4a476c8f3112e194c4bb4763905620ec2a5883c8d47369c2c78d3e88a7023c22a408790be021a1f6c39d068d0f262db8a90855f038c3a942618b26165c29086c28497417434a40878816205412580870016182c01a424b8816204c40a852304960c6400d80891e0601bc7bc80b321bd0226034817513dd021e2058813102a148c12583191b520ad46d3806f079205d40e389ee810b022404380850029092e18c840b102620545f4835b0ec605ac82981f91a6d0776369887282db1f14183830910d63b7c44987750d5502ae0f08eef122101161578266807f0c145d240198df2326c3ed82f8802f0c0c3514015a13e006400b8a55002a07744769001007e1f7475483a301560d9442e831f08a500fe0ee803f1b92457201fc015002e00640ee82612282403c4769001008a00fc0b683a907560fb46a18bb90df2134c24684a912963f040ee8019002e00544c1824b1f362faa0b6c8ed2002006400b8015007e427c091812102da06ba476d1410b6e2ee2471c42d06e60c0c4a647b5914e35da325c75716f918b6034828922010646593834f0321157e1d38eea89a32a3c59342f980960be464d4191951e2c345a38629109e2b5c74b91bf168618b40c880df09a2157c0258c9b0dfe0be66e783ab0f9a3224046808b1efe1ed445e82f904d9157e56b8b471fc6157a268cb470dce1f6c26884a918ee23b2268c4d11581167e5fd8cf483232b5c5868b47109e18a45478e97237e2d0c3168ac1085a06441d5859f0b321f443e6856f226e26ac479864b0abe08343738c4f0d821e7474e84d08b3f2b5c5a3884f0c5218b4560848d095246c437387db09a30c0c1b98629109e10b467a8491135626a42cf88f3112e13443bc8b3e83232b5c5608303085a2c347758b3911c612342548b310ca6412458d856f2362012c6fd812103223222316c0e1075218b4471c5990f9a21e2316c8e301462ce41d480e1093612944c1831b1f2e0d2481781f10c59238e1d480e1063a42644718f970692147c0bb8a209a4b441472f4d1f806e135a682cbfd15b934062c6859699f3137c3b5870e982f305c3f44cdf8ae2128c2cd8cd180ba1a6a52bca57001629ca603c6290c4a2b640058aca97bb01bc28a859292f7147c30e414b9ee64242010c6e10042052c6078b288f1f2b64576830b0f1d052e010814b1b2e2c3a0a5c0211dd60ea437085b7181e2a42010ceeb075218841218471029600844bd8bdc8043206c1d483a7073a0dc47b186270c522c0454089cb15ba0c6476291ab0cd619b40108cd1080e337a4bdc14b1dd60e741d4897b17b729ec512c5b7159125ee40d8eeb073a052c3fd847107520dc431086e10fb6434c4018cfb07ce28944d588f319ce19ac3bc86c1041a25ec5ba8b5292f7313c775902307520e9c12186e10fb625ec18c801b01b615cc66885990b2e27bc28f8ba980d218724bdc31912f61b045ed84b917520d2c0718c0719cd2896411881f1c4a0ed420f8767063219ac0c08e1714122892673cb0919a716dc5454cd19b963492646c627217d322e5a386271635301e77c87791c8a301c7214c7f959a2a146698ae08f1f2dd45948ad9168e2c3c5488aed1c1e1e3a310c6e10fb631fc3104c2b9ca22d1a600cb03161a17cc58046218dc21f6c6008620982b3e1c56b46218dc2303c7cd8eeb0752052c3108a8f951e16dc58646218bda11c40a585f30c412ff62db8a7c97bb2a1c2db8b0497b71afc3d384d48c43052c77583a90dc21f6c5ec856f0b2e164c5ed80db172a188470d922d09852e563368b9497b715bc18d91aa97b32c042db8a8282971b84121814a979717cc58e850b18652e6e7b08acd16522c9c2168c32972b11e47d546218dc21f6c77c866b0c8618840224b81a0722b5a57ec3e307ba06647f7460795fa181c5774b759e4e0f3c6684b7395c62bb45758ae7199a2dbe4248aea96c7395456b4b539cce3f241ab47599c662d1a31acb1316361ccc58b450b885a2b2a121cc4f048607e478887590eae1cc43708e8d07520e741b8866317a20c6c3ed884310ba1e74845820d20a6198c4f38f8d01c623242cb834b06c63d8c1f38e25135626a44d888f3182621ec08f88010a15090e37087db18fe090c3ed86e10c692bf63038dbe8c6b127425c8d5f0c6926066cc806e8c6b198c7d483828a172a3c554863515d511c60518f8c84871b8433187db1e2628240c2cf211f19052e0c287db029612e470841858fb61fc47cd8b2718fe2b343fb83a9150a2c0c0778c0f165210b46008a9f14b6287c4ee837110861d9c3ce877910422c8c4d589a9136223cc609887b041e2e6c271830f08e22c7c0a5824319f633342358163030911c6331869504fb12a47c6414b8fb61fc47cd8b2718fe2b343fb83a9150a2c0c0778c0f165210b46008a9f14b6287c4ee837110862c7c0a587670ef2090c4108b231356) (q (ReplayFast.packedGroup 6 0x3c62281750ebe369c12f805d0eba1f3c05c823b011222dc10b801f006e12b47c8423b801e1d7c6d38b8b04be1d1c622816b00ba1cc4708823a8173003c3af8da71716097c3a38c450eba217c05c800f0ebe369c5c5825f0e8e1f6c3e78c4502d60174398885f0aaa373c11d8089116e007c01b84bf09a508ee30387d91cd21f743ed87cf04760f7c1f1841f04de0b741d88ac285bb1f6c8d387dd0fb209144d589a912a2225c4b28e8f05ba0b841818bcd15290b8655e89bf0e210b763ed8abb06063b72122c7d91cd21f743ed8827048a1da476e8b211a8a2c52122cad31646351458b423ba34e42dc44b87c9135623d45ba8db106be213c4114217874e0d1a05cc6070fb239a43ed87dd0f9e05d40b8816b00ba32a4265801d003e1fe404482451b9e469c1d6811d020e067481290b716ea0b7444a89ab11ca209c73f87690f19003e12f885f1022204c1f38177195e35fc3ec87db0fba02e4007851f00de456c15982bd057242dc5ba87c10f7214fc3b382e117e216447348ff904761fe43968371048a132c3cc882704ce022c4d583ad035e23a4479811d13e603b410b42e18a3e004430c40b990be204440980b900da184c28d88ed17220b82476c85f02ee0b847098414817335fc42f8811102605dc1f3806f1f16456c15c80b885bb42dc47488ed0f1908ee16e823b0f32007c6b140b990be1ee43b387dd216e1f645ba87db0f9a097c4c186191cd21fe42cc8371048a031441389ab136223a4479887b01720064451833514f238b455940b9a16e1e344f98b99017127ce5568acf13e62a524c1c7db10be2fc400847f396a6228a12fc85f0dda1d5c61789830f961fcc408881302ee0ae4037851f0a36364412f82e093071d5c376885f130532be42f8fd2985f217c3768fd30eae217c37687c1195e30ba16ec2eb05ba1ee2670c6ef1b792a9655287331541332e251869a991319ac7144c37a36e18b42a28ff884972acc739862900162b0a06ec0dd1e4503ee07d91830496021260dc1a10c812e6e17f87ba863b0c6c18e808494b3152c32049e78f961f3c4f348b7875222da3fec6650e8a29620e9cce10ac2074c193c32701090f3e2b18b1d076e0f3c2af8ac307d2385459487970ffa3d82104c2290dca32b4352819d1f7e455433782290dca186c89d801505f61dcc7f684c704121eea4cdc39f22cd25ae332847f19223b6419384a30109202671d8ed88f431df43bf80148f37306c3ff4453811a114a1d8cb3316762b6455583750761123e433848f10d11c5e37e8c1084cb1d146f887470e62107c3b3877f0e321df43bc879b0f3a1e8438b877b002a0664404896b04ca2cc459c836d07c61f3c3f88b9a87630c0c5e68c3717310ebe18c83e284cb1dec3bc87471be21d1438b877f0efa0054404896b075e0db43a387450efe1c643bc879b0f3a1e843bd877d002a06646f88717101225ac132837116762ccc3988d3d07c608ec180831904122b0c1fd899b1556160c608426596762ccc329873106da34f41f1823b0f9e0c643f98209158640345a2826519da2aaa1d7c77b0ef21d1c6f887450e2e1dfc3be8015101225ac0c981a103321e843ce879b0e321d9c398841f19120db469e83e304761f543e783190bd608241d787f3201a208495689ab135217b443b8c1302f220044b08e63185a037c36691e6875f1f3c3f8900d075e0ec495682670bda046c0bc4c8b8616332c7334c8983321d9c398841f06da0f8c4248319104233cc55d496b883e1cc43b3879b0f3a1e842208c891916362459d896b1665322e22087670e62107c5768849191620845578cf39352304c5dd496b8ca6110420f87310ece1e6c3ce87a11912362472f8cf3201a2d1483286cd133a2544683887717ae1aac3f491f103b208344b54e5f9586396c5558013201a2d1483286cd1bc235aa6c4c7670e62107c7b090cb1041322e0c981990f3a1e6c3b38731083e33cc80692ad0bda05e48f080e3192d32265988b3915d62e6c6798ac11cb6004c5544b9b8ca62d1c8068b4310421b344d589511a0e21dc5eb86ab0fd61fa40ec820d155225ae1b8826490131e743cd87670e62107c1f3805d23c220242208f61082e33cc5cd8801168e2d0c5938b311672208464589ab12d632225cdc99717f6208475e480987ce2e6c4044bcb933a265c4798bfb104e040a5cdc40906d920267b0841f1cd22e6c0c88bcb189a20246c48b3315862cec56c899d0ca60c0c768419183222b5a72cc7d11cab1ca42a2872c9ca31ca4397851709f533166628c269b2b20e441d8d9503420052724c7d1205e0cfc2cb8e478a3e1662719c43f1fe138c606f81770b2d17be2f78b1c9c47388c56186ff10be160a711c6ff074e217c3fc4e1b87c60f740cc84549c2b0eac7eb4e138a66185c708c85f1b9f373c7c64e01888e111400a4dcb908e189c6984dbf8c1a004206cc0d901092e7e82f8b9f010936ce4218eae9b632cec56c8aab1b3a2bb2290c66319461a5c290902a9a7b0a4469e4d4d8ae615c404287d109523532022c1ef008a45ba6d4c4b90936133a2dfc6dd0b7e36848b94da38d2e1a5410084ab00dd36862b98571010a07e478d4d8f857e08126b6c66b0a2e43a46b64d8b8c4e2bca6c4cb0f04a62c326c3c7cf068935c62bb8575010935be3ea85929adb1c5c35f4d658ef219ac3a487bb1abf) (ReplayFast.packedGroup 6 0x1cf444288e9202a348419d48858c5226744d58deb1c3a2f2c16c888499233bc454b47a9847a2bac57085f315c6292c5078aaf215e49bc9389093070a1b0c4ce89970e7a1f1c184830711d2405447e87a906752fd65728ac5042a2bb45ba8e2506f62fd2639cf0d158931560078aea985f08a43f1832106dd301e18e834a8827104c0fc814c97e303140614bcb886236b2341c683181e2bb2341cb6f001e43b2247cec90d061a040f0848e826f01bc7aa80d68083010409b80c2977308bc5d8c14d0fad1ea601387a88cc30dcc33048b5865622d231cc81b0c7108de06d82369397211c4e54b95803e2e525c8c8531cd52dde6d9900c96d3196c67c4b5f909e378a189c14306252d766b8922c96a715bc5dc45758aea2da23c5cd4b064d15ce18f8e3286471e2c681432196ba036a0a6c5710645036e190814c810b036c042413d827a021209bc1370109050e0a1808481af035c04240d581aa02120a4c149010903060608084817702ec04243238ae60212059c0b3010905361918084803b00740a6401b80360532080c01b0201041e00d8106962f35345aa4595811e022c3208594957b012c5af4a61864e32424cccd4d133105960b781651a79095612a8b4684b7096c5564a0982721bc2210c421196d27f65048e1701092696317842d1591260e1d38e08858f1f8c1638f6d010924ee0328ac4827f04fc04248fb8e6213e438e832707ca0f8c20f83e7186523b62c889a522590c9e192832686d71f2c3e9836b03a2278a07dc0fb13c5237607089b4916717cc6e5485f8606194c1ba86cf1dcd1f0e10a83750d9e1f0a41ac5a518c9209e46e8ca48d8b0dec36247f38ca608541bd8803133a268c4a88d0710f63c646878c6508c6118429a81a9116519863308ffe8b13194c017904913560c3418788f31a0e0d5c2c48c648ed70dec181876a8f5f3e8419d47a98ba2173c0aa846f16ed10363cb840d1712369c4084797902a185478145a38b46208a3c2c02d19a91dae0f386be8d8b0fec1818d3a8d8731cc19946bf82ba0fec6fc46478ade44b42c98597230e1294361419181c23e8a04dc00f00161a7c7b0823d12d2170c04d837107560e9c1d084d1137e064452b8b41146e1d6411d8a9115b21db43b589a303560c0c1fd887b116a381423481e908563f720c8c76919cd026e005869f00221bec3fb89fd01360f3c0c8876919a5064634f8011079e002c1e489fc81371a7c00887dd0032002c4fe8cd30fba1a7c177800b137e25a400781911ec208f42e1855b0eda1dac3998a57146e026c11d8a9115b210ac4d181ab06060fec03e887b116a238423481e905ed183e59085779d122ca22adc04d0ed22c840268769160e01343b480350df641d417c84c58b6e2a221e7c3a70ade264c070903d0f9e4834923834886db35e429c804b0c1d0bee7a9868885df1ebc53d83871559096e2168ac281373d845618b4716520fec3cb4083959a301c564404d806a013404d87850f06020a11dcac30eb22daa0a2ca911ef62c3a04dc04d0dd21f6c3f88fd70f4e026c12d86bd09a9026e3748035009a1f6c3f887a71b521ea46ab8e150abe1b1404d856f0fae15dc0429139098a072204dc6e9006a01343ed87f1001e002c7eb87a71b52355c1d08e1509a21d9c421855f0ade188c0d0819b013617b40a28eb5062505165ba8bcb24e5026e2b78e02809b00d47eb83a106e2157c37487db1c2a01340a280830d821afc106822304ae12e4042800b0fe2210c00784d1013613043dd87311f26033c6f6904b0476191c8328d0484772dd44ce89a311e621ec3f98102813702142b7809b0b31068e1b681a2828b12ec30d825b021b155426a4083828a0052026c0350dd21f6c3f888431fae0e841b8855f1c2a15bc007800b011e089c07c90e50fa6209c2688e1f05f6020c1b6810d05de1314026410d8b2616642f680c51ebe29d493990b7133a265c4d188e911e62fec43d8a61021a4434851873320810516413866f0fa61944007800b0dd21f6c3f88fd70742385426888430abe15bc0a285770c46068411d84e9216e130c2c985ed0f2a23ec57683cf161d00d601a83ab106900d600880350a5b210c6274035801e217c41f800b006a14b46dd8e27133a265c5fd910d0caa1ccc476855b1d962b6a2adc55b0b7a2c0a2adc55b112e16f450248ed94fe29f45428a7915020c1449d483f801620fa2bbc577003a023478248b596d60fec6be8d3890bf157c00848278cda19bc04243f79d3231541fb844700291f061818743870a1d0a3ccc799176229e23ccc38707222a4a3c9c7910f260052315c13907c917be2f78afe8c33137c6ec45db8cd63f543c585db034219043b18e410a8e33aa29fca97155618ac54f44ad860a22d21d8c42119150b862bd8f8c84bf362c578400f8df2003a122cac90ac62b2a10bcb0f0ac62c72007c85f001e1fc2044c2170caa2b9c7618b2280272a7c54d884f18bd003e009800f10be022440a8d53187e40643a3825f0f9a165c3ee90b70fb6469c3ec8b750022181c44b87c9135623d41228db08027003c42f8089102a354c61f90190e8e097c00990b71afe1f643ed8b75234e0b740088607112e26ac1228e2285bb1f342cb40c38186021211dcf651dc1085e79c8ab88113217c04487f081ff20ec0d08838817300543208789177d010607f80408113)))) (q (q (ReplayFast.packedGroup 6 0xd3c2b28e9b0f6e21240ad810b04ba2354079873314ce28ac37c8c310a3203841d487f700321f348478aa5207a0f9c54b86cf0bda1fca3dbca0f14fa16bc54b47738df23f1c5b142a58ff61594152470788d20bc43de46a9874a064231ac4311bcd0b5e35682d70d5116a61cd8f948843415440142a59b923a6a107c0d70241056e107810b8ff6056c3c087590216211c54b410b8ff60a945b1815b0f021d643b385651d3610b4410842109420fec7f5810b154a385446a44218ff615940108e9a82b71fec2b28e9b054a2d8c0ad87590b52210c54b87070c6a17cc6a289a91826367c21047078ff6159474d86e10fb616a415287070fee210c026802107591ce60a480c28e0f1fec2b28e9b152e056c3ac82a516c61b843ed8e150fee2a941d484a11fd633d453e45a98ff615946278e9a88430084250415b8ff6159474d86e10fb61cc4005885d0c6a1edc54b83f70112056c2508d330b52108446a43f790ba1f6c1fb853d1b2910861b887fb054a10845b14565952e16d453e45198e7a1ce459644c78dca08a430d42a5854a29f45738a970ff616d474d42f38a6615bc0f142a591aa097653e85b7152d03e6114913b06421b8c65686a5033a00546ab82df0ee603e426387ba82b71be4607815a841f2cac3998b3482b71fec107832b02b5083e3fd825d0eb2083c53e425d90aa217437d83f1060a0edc53e87fb001618d45fb899711fa26742f987310ac6189444b85cf0ca2469c38387811fe61ee47d9820d05e22d8c12e89b8841f0fc418287fb108e2b6c85f85f30bfa180431a804d234e41d45b18433017a38842b38565135623a44798975141a1ccc51589e90b89056e54b8d170eb103ce3f38f0d02b60eac54b80f3141e16bc53e415b954a1fec74d8b2b16c6056c10a83a90942083c6e48758841f1fec5b18a5f13c2288c5e3866082b71fec74d815b0eb221743ec87f482b7471c5958aa50ff62d8c10a8e9b01e6283c00886350bee469c4e68a5f13c2288c5968bc71092364c62689ab13520ffc4798d070a320a9453e40f390f229f477587d912d21fec3ac87dd152e211c4ca89ab136223cc683887b003229f43fd8b631656297c4f08a23165a27345528215187a2f1c25984b11f62083c1ab830f10ce03cc4358b650a320bcc0ad4ae380ca0222506c7fb00161d6452f89e11446235439885ed16a215bc2c98597207a38bc06284a111c62d8c5068e80952f2a5c58f4adf8e761ccc47b4adb8c52468454bc733164529f658487331609283e57c873315e927361b88a0f139a2aa2507caa506e227361c9837b1d363c245b144a189422ae246aca8b0e662a1a3d4c6e30aaa1eda3adc75b032e006a3add269032e007236fca9715c602245748aeb1a8643bc4c38aaf182603843ff88010bda0f9c2cb87d5029a07d41a546838eb63582319cfbf06cd1696375881c8aa31b7c40e452d8c6610c4411443b83b21b0a044c43b0b4a1f6c4e68a4b141e1b840078aeb0a5a090c5578c0f01122bb453e8c731dea1f0454b452d801e2bac2d286e10d0614b40108aae8a5b1694370808914fa31cc3418ae3001e2bac21d86c51c2a2a5a044cae1011216f456d40898aa214b42d2803701121c3662784a91d3a1eb47c84551801e169404486db0a5a29f45728aaf08762bac9378ae10f521c344d1887b1c0a15446078b7485eb3534875408995ca003c575926f01122abc2968a7d08762b843d4870d134621ec70290751b922dd2044c52d15ca169404483ad1dd502265fe82f515be15bc0058ae5215e14b401b8a7d155e0e1c2d28c05001e2bac937833b0dc20314627898f091a126c04482c78cd60b1a17acae5215e14b454b8aaf14fa0e1c2d28bfd180a21ec0078aeb16e649bc065899706661f1c62788fd0a5a29f45728aaf070e10ec2d2869f139a292c507884310ba23545708aed05e60bd470286270862173c30c90ba97fb268c0078b7395ca2abc21d85a515d637546cb8aec8a5b16942968ae787463baa562c0c50d8622460ec88908a5b169429685a51c2a2a5c5728aaf158a10ec4e68a4b141e003c57586c50f822b8c57686db181d2b962d28ae10f52003c0108aea8c43190c042443b88762b14570800f15d617cc56f800b15da2b9456d856f0b4a188455785ed139a292c5078597018a238a21dc5a50dc22b7457087db0fee0e8c5fe408995ce2bac9378aed15c602245b990af0e6610ea5fac47b0b25080e0e2820295cb15ec00792648baf0c842eb45a58b4a3a42490c6f318d5169657289210b4a29345b7cbcb09521bcc01b84d709a614ec3d6905b18d52b962d286ed181e2b945578ae10b4a1ed41d48d0495cb003c5758ae512422a5c562821516dd2f2e4538c5096df2bb456289cd1496283c5ba866092432b744908b6f074e2abc1d58ac514fa27345258a0f001e2bac00b8dc915d92dbe3da85a4924335d42d248858cce02123cbc7971242405a3d4c85518a916966e48aed001e2dbc57087a9158a2b745718ae515da3a443148885152e1b3c10a8bcb1a0e31942d28bf497972bb43d48add0c5226ac71248858df22b7417c8bfc8f531f746488add15da2b945708629001e2dbc3ee8aeb15c61b3c0c6888515be3ae43d4488595ca3a445768add15c2003c5b78aeb0ade22146ac8b86910b2b8c0c686cf047a27345258a0f155e42bc9379093070a) (q (ReplayFast.packedGroup 6 0x5d60058175168a011c3d6c9e7130505d60ba800b0fce26b40fc820103fe01bc55585230a3e0e5c4908a910f5a1a524d6c17506e226b41a287d318ee06224d6c00b00ba0624333866901aa0e5454849a586e2002c4c7902f00ba442c8be8188931f0dc41a3834d062e07fc56c8381155526260058f850016462a4b9c00b0c162ca457f89730cc6004476b49738d1e03ae005860b15fe2ca407580471dad25c66b88b5d1e0217a2490c6d91039232672e86410bc51fb62f6859c8f870fec60b47ad8cce03523c7c659062222523bfcc2b10062d1a09dcd7102ee05cc09d84f901851d6606b85988e1b007c33985448bdf35c40a485e91e162212141c77f0e520a0c8c84537903e14dc410421384261dd421790448a6f269428544a79312366a24ecac500c908ee3328f1d0e9a14dc34a8ff9094e12740478c990a89011e02386f304762b0c76a84a90f6a23248118c7709ae36442ab89ac8477003c5a3804704761fb45488ecf060625ca11dc00f168e2ca442a823b15b20c0c4b8423b8f6a12a45e586f31f6a1c3426984d70aaa1eb482d8920808f2aac599878f158608ec59d86cf0bde2b1400786f9168e011c3ee906f006e1d643e1921a8eb32d1c599875921251f0e37c87dd20de2b0c0078b4707f6160c1c28ac50d9e079c3d7848d202a267440185ed125230aa3d7c31f131e135c7af855514ea15cc2208014808f0fec5998b3b0ca62aac36781e715b229245ff88eb091a231c4ae80470f8517be562823b16662aac3c78ac3139a2ca400885ef15fe2cec3678a7313ea28dc0f3838507f6359c84986c3133a1cfc184830711d21ebc80a423b9daa1e3c561800f168e0fec7b08aab070a1b9c59981e71dd6313c5a98b410eb208ec32a899d12a223a43438a490676123456c80c51f6a263a5a9c00f1ec22d1c37387db0f1e2b0c5998aab1a7e2d4c2b7814d185608bc3628ad896a71b9c3ed8ef9097219ac0078f610f1e486c5a8c3270fad1e3e3c780a302892b9618b8e7b06391e3e57287cf062e0c6457a800f0f1d2bd61d4887895cb2aac76d8ad91676051456d821707520dec599865310f21f3412e80891daa03847ca8599094a40ba56dc3a900222d4c0708c7b1f292b462b885970b26037c3a98be6958b003c7b0451981c21462552c21506ea079c42f8f2e94fb035c2cb49b98fba360418f8e17029a0a442a28e591371299e159872a94c7066400d4a0f863219cc72480850695283618c89fd05222e1469e49cd801e2d1a2a2c7290e5a151427d49b9897a25d61ee8441087e00524b9c6f3181e003c7b08b2912e62b0c79088a71da525ce3798c0f001e3b544b8c9710bda25cc615497187f60dcc5628a3c86ef1f6c1bb908a92d312bc2d64043811e022c320804286ef45cc254814d038a328a0c8cb03159a2c4455b8a850ac60ddc181904e824b0ea4092819092531f7418f89f91251250e5138a6313ca2b4494e876a925315bc3ee8d811eda2e7c0a485730bd23e7400a90cd12e1245e36d8ea291ab1de439448cb91f2304c42983eb184217241e24885910a15842f285e90a860052442c14717411fce7af8a748a3314641008c250b320d1c251831c8a330d2428c834c8f6f034c00489428ee71e9c30d463d8a661f6c8234219843243443dd45899db21a6434a81c50f3a356a1f6c31707d914663e98cdf0639123e6d38411091d12863348884891f18546d3835b0402123c1a587d319960c72247cda7040218541ad85910d36230444243ad8d9e08541098588859707241118044856b0ad41f042a581823392066ca83019a2bc212ec2150761056e335831f1b023fdc0a68d4705222f045cb8015231e24d202ccacf15a6195408580f302b6016412e8037075a2b3442a802115a21be46e48ad9054a253c60986810ffe12342f68f8f0b250a964d482a484bb01641b8815b021629ec50589c9148e2b4c56780f3047a0e9c5568acd07f6195442a81ab12522dac4ce899f134625444748f7312ce21ec340912103c23814652846911b2236c16588cb10c6123c2378cc10c7901660ad8acf15a603cc250825d0df63bac5688acd0fee303c3e78ad915923adc4d48c1300b22dac556425d84ba2a52250c8551599097656987fb0df237247758b7715b21fdc56890930f9e1da45568ac9159a245c4ca415b959e056c12e8a950d9e3bac568425d82b62b3c56980f30ff637247758b7715b22b445648769159a020c50e89951a5e02244d485f318262b2c5b5864712062ab20adc10b159e056c6e48ad901e60e9c5568bbb134621ec4cb8bfb10920fec53d8ad3159a381412e82a59d6e2b2212ec42f086208f45058a4715a62b3c3f38ad10daa01344af8acb1f9e223c26f8bc482b71b2c1d68a950d9e3b7456887f110860082085c57b01e604247868acf15a6291c50586551b922b644248acd0216056c1b883ab07522a5450a83fb1776079c4ce899712a223a45fd868706660cec31a848d0f8e03142cc859d1592020c2b785ed132a2b2c3cd8fcf122635020adceeb15a200643678a948217372456c8849159a042c43c87cf00322b2454a9093155a016476e89a91d6d042e08483ab07522a548498a1481e71fec2b28e9b04ba23543b987fb0aca3a6c3db82a50eb2042c12e88d501e61ccc5338a2b18620d3c216815b09421dac00c8aa482b71fec1528759085a) (ReplayFast.packedGroup 6 0x1c0462383f10672200c0b0850f004e332405580bb087623e419580c9165e288c599896f24720a7c6e38e6d1aba0f1459580a50cbe1974436886f115e228446981c1036b3f6c06940c998260fc440181610102143c013843b11f20c142008f2510e2222c45788a111a61edc13d85f7182606d41f88803010223e418285810192244409a81870715070621a843703820b321c5d2b5190e0e2c0e0429d853a4ad2308c14d0b25179e58c85c18ac62c2a24bc65316090f2651789ed16cd02ae05d87fb249e02aa1a6c0c5069902ae00580bb18260fc44018e630156382c040850f0e6210ec623830507922fdc2fd8a1f13ba125c5f181d90552221c4b78f11164225e446582771ddd125e1f88c131006002c05d83891cc50f260058c1307e2200c05d8e630712002c0558c13162237ac4ec83f110060204287843b188e2f8c1548305066a03140ec87fb12c2382c2f687311e2225bc58a8979069b15642cb40ab801602ec21d88f9188e304c1f8830501562c644ec8b110cfe21446f5808110061004666850f0bfa21a4445888711b6234c44f8389197a0cd433e87b70fd230e484440ab81761fec927800b017610ec60983f10102200c2008bf70a1e398c2fd8a1f13ba221c62383f1060a0e2465e9005015502ee6e480ba817302ec1e488f91826020439880b901e505d6154915302e902e63ec885d18e21dec41d841f03424ad4137872b0a8602e205dc0bb07920d3460983f10ff60c143bf80471666210c2c186e91676085c73b41ff81760d3460983f103fe011c58e8aff1fb6210c37d88290ff107fe05d83c911f2304c1f887fb0fb22584403887d0e6203cc4218c710ef620ec20f81a1256a09bc394872b0ce2150c00a84fb0a220bb205dc34d0016011c41f834d0016011c0ff86e90fb602ec62383f1060a15bc30841ff87920d340058b330176311c4a783f1060a2cec00886530ade165c2c980c5092e0cd430887dd03fd0f2637683c9069a35d4607804687930d346238c1307e21fec18283c90dda160c3fb884306e202044018be3066a1cc42f681d9018a1a5c3e886630b2e14fe008896087930d346238c130f961f640238ad90dea160c42180810e621a5c0ec8a48871701e409a434d91f2304c18288491776109c6ea8731256a321c137834d0cee03cc2e085bb07922bdc008865307162bc21e4c34d188e27ec40d832b076e14fc21388f918262eec1a6867701e60f24182856f1baa17b439892b504de16ec62383f10df6179c308c7f70b2e0dc46eb45e78df615bc1f883050fba165c06282f90c210f266098dd517761cc447c8427256a09bc1a6867701e616ec2f68c870792179c3e587cd0e521cb43be8ff90b2518467cf8334879319dc623830506560edc4a583c90f19179e37d8c131baa206c3fd8e6918023bc44248e35135623cc1a68c131baa23e42138c8702b22eec28792b5060a371c21d8c4707e21fdc1b88bed17c6401452a8865036e3e022e0cc1307e215ec7fa8fdb162200442ddc66b11a90d366098bbb060a23e421388491b8e3754287843b190e0564623834d17da222c5f192b5117606dc0f68541847a21240be434d86e20e141a690ad1e9a2a821a6cc131baa2eec398854106e60dc42f68305188e0fc41db86fb1d022b1c5678acd0fee360c3e6834d159515061c3837318261fec2bd8ff5150a2c7c5268c148877304c21d8a571b06296a21dc097012a0fc4424842708ca24145fd8a5318be296a1e4c65307171724488434d8b2e031419c81d903121a7433284c2836321445fb41a390aa296a0bac67b19e103ee3f68cb881d735ac3ff40bb8016011c41f800b008e1bec07d80eb0ade44b43068175009a1de470a87db0e96237c33589eb0b0a21d420281b10bce1f5c07485dd002a02ec0d1417581f605d219ec49b1a2a16620bac00b008e2ca437d8b0f05f20f2207dc00b20ea011a075c00b02ea03ac6ba804681d703ac0058b45067a2ca42a080fb225a07f47a340fb80160e2a075c00b2386002c0758b47201a17b407d8b4515562ca42a085bb130e304c40183e7067a05d489685c1069a486c18b843a869b0cf42a0912d001603ac5a3817501f617b418f843b069a2b0a2e0c6d10b8116ee3f485bb0da22bfc2e0ce9d167515060058b29168a31dc306838a872f0fac60b434d968a46043e140eb81d60cf636c834c81d725cc5c588c10c220d6c005833d01d608040fe82b1057a1f4c33388131086486c0a483e2869b002c40e834d008d05d60ba800b072e011c6df801118ee44b40fe84a91b210e5e00583970cd2199c3e88b45165216ec2e08aff152212a43ac443b840223b434e4397801605d41cb8aff0022487a1cbc683225905d60058ad901f617b43318175168a2ca442686d901d62d1c1cb8ac30b760c0c1fd8aff0c1a10ec5e841758016011c33186f502ea20fa1cbc00b168a2ca433186d9198644b41c54175a25a18342a040fb801603ec561817503ff0dcc56c417581f6002c561817503fe37841c38b451dea2a420ffc00b0f961f740ff8b44869b1bd440e433d92e60d6c34e41ff801607fc89691c083ff002c07d8ac302ea1f9c2a88989111105d60238aab071a2d1207dc371001605d47f2834d040207fc5c5804715562d141c083971242263c4d28ad91522017419e851f0d2a1f2c33180fa869b45f41a6805d0311))) (q (ReplayFast.packedGroup 6 0xfec054809506e610b40a281a397de10820a2c09714de0fec05483731e66312c83c40a982c2082c535409782c209ea049c4a91a9a366203ac66f0eb101ce247859b0956128c7c58c0680e30f7c029c13d00dd014606d849b1add013e027816114d5013e16d804f06e20dec7848a46809f051452181a3015208f40278f33122a0f9c1f5841f14960c640288a47085a29cc3ec885d107a20ec22c8a5880a30c6466e8a45038a08d404782e312e9013e0a28a43034601c4039805100ea013c02980a91dd2025c0498909120a23145fd81b50d961b3c52f8c0f14e607045c381d9148e085412441c180e201cc0288075009e014c0548ee90ffa24345c38c0d148d06d64628a4300e201cc0288075009e014c0548ee9012e024c12782151db6291a0a2c1a300e201cc0288075009e014c0548ee9047a0cac1c283fb1e662424462814511ee1b3c169414587f60e140d18f33120e304c48488e90ff602a46b385ed0dda25f429f40a980ea01cc0388053009e0144054890d028a0c040e082a914860584535800f14de0a7c1fd829d1e6606d448481d91bf10aa60a2823d04771b8c57241c1828a07041548a6a83830e341c08a43062e291a0a2c377071e29ac0a281d904760144029807100e601d402788f70da60e4c0e0438f81520144029807100e601d40278377121a003c5378adf189e003c537884300420a74521438b8be637521bbca5302c229ac52d8251059b16bc52742518dba313c1bb879d1d390516028807500a601cc0278071015224340a28a43059a29ac1c58a6f04a20e3c52f4251871a079c36981dd18ae09421c7c2cd14d61b6465184a9138d0e2e0a28a43059a29ac1c6805100ea014c039804f00e23bdc47b81e70da608ec0e042cd859a0b6e0078a6e859b05140548a4300a201d40298073009e01c448681b505390aa61b88eea853f1b844218a5b108e160a14ec3fb070a068c4e98f32836b01d4039807100a6013c3988adf0cc61b6c34b4145828a29ac10581b484f7003c535420b801e082a0dac14514d6003c0108a6e828b06d41b88145069106d60a281b50477215c52d41b58fce025c0da86cb0da6297c33185bf0a421a5c670839b0e621d5c1b18a4714de349452541b586960f9c6218f32815319ac0548a6b036a297c3a28d61138d070611d87e8836b025c0548a6b0726024c36986e30382082c3f5898d118e093c1068d3f036a1f7c53940a9838229bc05480210417068c53740a98152082c7878a5e8417290c0e08a6f047a19dc10587db0fbe29ac53986d3071a09ec5f982d284171de40e08a6f0dc634fc106820b07f6231c4858097012a0e14799845f1086212420f8df714e509ee1c688451de5082e0f3809701260e1412440a98cd608f44dd80a904160afc46a40a9847a26ec37180a90d2616ea11dcbf304a107060e08a5f0dc61d340078a6b04f608ec63e848f138d08ee78e823b0bc2379213dc23d0dc6070452f866b0e9a3c744dd88d483db145439641c18dc608f40078a6b0da606c4421885b14e606d61c986e3012e024c04a87e9131a2644463887b049e119c106842d1a7e1f8c52341b18cd61de43a381758e521ee431d82db05fd05867a48a5a82b3126c2cc414594a616e42d88a4f01c228ea09ac0850b2d04460238ebc81f303e42fd85f9111503e640187ff07fe1cf44454047808e3b52063c3ab01c23e5481e83cf0b3238c44bd4047828a011c37d8e15075629443ee82f8815f13e419340ab8fb6198c71d89170d321cc40ec88b4814f14e47fc408181760cac3fd80ab051a044411e80ab0176031c5a280a7005210ec47c8c1307e21fec1828b29201a06c404088030552143c4388175115e244407c80af001206dc7154111815602ec8c080ab018e02ec5a28c4718260fc419588031bc20fba07ccc1307e2200c05388f9256a321c0db85c9015d031e60980bb0156460404083f11006143c05382a9005210ec47c8305084e4ad464381b702b2222c4b680c7122217242a080ae818f0aa433d87090e8102be0538c1301020aa41f888030a1e10ec014888b11a6221c45c8871115e23e418281ed199a09ec057813500f2061c14e40a7815602ec8c08c47060a0fc419c8027199210ec47c8c130102200c2878161018e19dc053811110e225bc45788a101f20e3c4888709077e0f140c380a5036a04d207cc43b18260fc440180810a1e311c1828339004e031c33b8161022225bc05380ab017623e45a280f915aa244421981c081f302ac05d8b450876304c1f888030102143c62383050672009c063867702c204444b780a70e6233241b88427070a36dc55380f9166d070638492b48223311c18283f10672304c4018587188e32f405d8afb1826020439880c701761cec59e80c98cca3582053cc47060a0fc419c8c13100605842f68081018a332405d843b11f2160405380c9053e371c1e281870b9204d4456889f01a60e3c7a18b188193029c2c0855902c217b428780c5004e21c445080d3071e165c57d40c7988e0c141f883391826200c0b080271992031c2c080a70192044406940c998260fc440180810a1e02ac21d88f9060a226c45088a910e2100414f8dc716660f1421b85c90269031e623830507e20ce4609880302c202042878027199202ec21d891101920e3c0638a2f165e3e9c47740c9860a2444609808101e6) (q (ReplayFast.packedGroup 6 0x26c2bb42938c8e01a43e6833d1ebe32d42f581e3045a164429c84ce80e31f3c3e687ff100217b41f3926f00e2165a122c6f9001e1f6c00888a700b21f6402387dd0f9e1f3459c91af1662484440f89a9048a2b0442f8aa905f21342122cadb09a104fe6bc88c880ef1f6c00887cf0f9a1f2c7e180e910ea46440a0888502e60b72038cf5f110901663ee82cd0fba2b2476e87d9008e1f343e58393159a020c42383ef159e0164329807100ee2b2c12285f3027e13647fc85cf1272243c46b88971352268462f899510060ee43b3808901d236645ee413f809e1f745668077159617cc12280711dba0fbc5678653072601643ec8047108e020c56489c90f9604fc04481c105120a3c00a817b0526390c03787670a06265412989ab1352225c609890f1b9a174439f80ad02ae45aa149c7dd07260fbc02c813f011207041488289159a01dc56585f30fb2011c42387cf0526200c1f383fb155a038c4f742938fba2b3403b8acb0be609143ec8047108e0e4c3e787cd132e2fec47e8fcb02ee34d20e0c7cf0f961cb43978df104ca18ac3d0413f8fba2b3403b8acb0be61f640238083217d01de03887dd07de0e4c02c87d9008e2b3442387fb15921f343e583bd00ee1d9c4ca89a9182604fc464872d0bda44b44018289170104fe1c987dd07de01dc02c87a10f9e1c8c09f91f903824a9c04441c18fba01dc5648767159a1f64023899513521f6c3e78081155a2b6c2db8a7a827f1f741c983ef00b201dc3918ac90ece2b343ec8047132a26a460988470ff61f3c2f685dd10060f9c1f18b8080ef0ef43ee83ef072601643ec8047159a211c04187cf0f961ca439384f109f201dc03788df05620acc144813f05ba0d2c2f68794827f0224023808501ae2ab405d8907114501de02780030fba0e4c1f780590f960ef439384f90e5201c476e8acf0ca61f640238acd108e2b244e481510c1a070404480770e7a1cfc432813f0366335416e80e3155a42dc44b8eba827f18340348293027e387c65a41c18f9e1f2c7e182910d8e03640e043bd80e21f741f7839300b21f640238acd108e020c3e687311be2183446480770112050447d40778fba1f640238083218101c63ee839307de01643e687cb0efa01c494888330b0a13dc30682610bd101c602780030fba0e4c1f780590efa149c76e8acf0ca61f640238acd108e020c56487cb159609142f980711c861c9c0a88731016e42c44cb8bfb11fa317c16c85d1077a02b40c38e8a80e3000c02787dd159a2b2c2f9824507260fbc02c877d0a4e2b3c3ec8047108e020c56489c90f9e1f2c26c84f509d6173c3cd890f11ae1cf44d489a118be200c20f83f307ce0224074807700e10fbe4538392879f1bb463b8da2878b1f643ee87cf0f96386c8e58dc087271f741c7cac9158e16bc5664381809e000c4ea8ab315362c343e08ac886ef013c0018ab9159e3a3c4f08aa10e862cc21b3cabb1546250c59c41f18bda07c426482a903f2072c0e281c706ce03ac398837686cf007c80f8e3f06ce393c2b287ff133a265c43b8bfb099239a40ac8823085a2a521bbc0f303db072c0e381ed0e190d9e89d87791ca10bb65538b2f166e3f6459e42df9a8e145438642db8f7a0bb417f42a985520b4e6e48ac4859b003c56b42a99086493c60f8b4e853f47f4574429da3be0d9a13dc72f0a8639420acc7e71de6468a01ec31d0faa03840ac403b8aca3732001ca1f142e000c79e40399aae3ff2001c27b125a285c01c803d000628dc0058a1b0ac60b4c2d640038006289c7758371143e09ec4968b710dce285c01d8039007a18a42d685b70f8e27fc1aa8fc7141509ee4cb8a170006289c01d803904f6282c50f85b713fe028c503830306e60d5447989ab189e0a7467a8a36853b002c42c8a1b146617cc6cf427b8006289c3738a170fb641bc4ff85b7143d000e0018a1680ef1df40c04007970a0a4420d4003800628dc166885d059a000c51b87d9053a1fc2002cf4703fa369a001c27b053e286c2b1803b007200f431785ad1266257461e8a2b000628bc3668a230cca1d146b082a8800700f401d829f1436158c01c862f0b5a24cc4ae8c3d125e243c6098077000e001400189b3143e003c51988470be6173c2e882db1b9a200c39f873d02ae15b216dc29f1436158c01c803d0c5e16b4499895d143e003c519803b187a24bc4878c1313660b7a13dc29f1436158c01d8039007a09ec51982d30b5a24bc499890f12ba319435686af1446194432d876714561d1416d42df809e211c2f98dcd1006173c2e882ab0a12055c4b742db943e1c9c2f9915e85a7189450f427b84f6003c517429f853e0b3613d8a2e855316c4509429f801628dc14e8a1f053e24c44d582a90b6e27fa154cfc719ea282a14fc00b146e287c314829d007200f42d687c70b6e27fc7e38a0b146e00ec01c8ac5184e10b4941429d84f61be4517427b8b6a287a127c6690cce1d62124c30d1451082e3718ca705be30620e0cd71027e030a0dac24b156d04e61488289028604e4277806e82c3022c04689751c35051644a8c6e818f003c58c40a996da020c40f4097962216dc5804095944a2b32027c04f14a616dc52d404f94b6294c51d82cd02c229ac0278a3f012a29cc3ec8c9a812b0584535804f147e0eac04b86fb0fee1f343e787dd018e291c521809714de) (ReplayFast.packedGroup 6 0x224303890f135624ac00b81091cd21f743e785d10b9e049c28483df0ac211540bd8033026622b4457889f034603440158c488067018c00789610c0e26a403d87d91ec201643ed830f01e224442d780a115ed005e7c687d9001e134403d8059008e021401985b713ba005c55b40858fb2003c268807b1ec2018c7348059008e1f6c3e58a8315122a144de8563085a33d42f989a91826243c45385d10b9e2a1c26c865313be33ec8419049217e200c66987310e7a0c3c1ff872700ee1e84454817b026500ce03d87d900b2018c151856301de003c7b08e69008e1f6c3e687cb114e119c05b85ed0be6165c2c98b2101c6126c2528653085a309c1be808500de02f44d581f5011223cc0198e6488cf16dc58f42a38b6e2c4205bc0ef0ac616dc4ee8b21163e10b461390d50ca61ccc39e873f135626a482489311826243c186830f0b5a200c2e784b309620ffc2b6407b8fb2003c7b080631cd2016402387db13aa2c0c5808b0718022c342168c27135226bc4d88c13129221ec23a8a8106fa06ac71c8f8d08ce118c2a782f105460ffc45386f9160a02dc027873d0e62238404d87bb124a1d9c04c880b00f511d60078b0d0fb2018c6008b031cd23d840238059184e26a46098d9f15661f3c3e6847502bf3e5c070815e88eb003c58687d900c630045818e691ec2011c02c8c271352304c6cf8ab30752243c4d5892b16021f743e7860715de308440185d101120f9c09383df0ac20f8c847834508aa031415881c7033a064c2c58d371b7212345ab82d48143158c3ec80631cd2011c23a892f135202842d644758ac61f640318e6900b2011c3e78c13121e200c2e883e7024e3f2c1ef89ab083e23cc49884748a43217c478450f8b5e2bc223ac6a70b590b3623a82cd115d139e1fc8d7a892f125c583415d86e60574479810e899f09c403b436783f601da124c367165507ce4ea8b0d086e2aca07ccb3916622c6c56086530ac607ca001c0030491013e02780f88793013c1e443ad809e0eb2261c04f0006186225bc04f00061daa22fc003009e198222cc04f00061afa21dc003009e1f02016c04f005905b6027800302d910de001804f11c510d6001804f1299100e02780030805005e0278003002d10ce027922e816b013c05a441b800633521f9c0030b89043e001804f021d0fbe001804f09cd0f160278003134d0f0602780030eed0ef6001804f1d4d0576027800302b90ee6001804f1f9d0e4e001804f21750d66027800322310d5e001804f20350d26001804f12c50be60018eee85bb013c798400d80060032166c00310d90abe00188668527013c0018cd68507000c43542718006218a122c003009e2d9211cc003009e224a0fdc04f0006223a0e0c003009e226203ec003009e01f20d1c04f10e104fe027888a80b7013c02d40a9809e221a04dc04f10d101de027886480e3000c027827080c7018c3ec8ac480c71f6c00887dd0f9e1f343e58071013604fc03180770bda164c2cb849b01c602140378df1050e07d414191a880ef1f6c09f87d9008e016400888a70f9e2b6c038809b03461f740318e0f09a202a45818b07160a2a0454d89cb00ee202a054c7db027e1f6402380590022229c3e78adb00e2026c0d1806309a202a45428a87151229dc314880b217e01de3b38077011102a602c80ef0fb61f640238011114e1f3c09f8adb00e2026c0d187dd00c6383c268842d0b6e2c8458f8a9f2222202c1ab876711e201dc609900a80c71f6c0088071013604fc0d187cf0f961bfc1d387f900c636fc89688331be2240c6fe81fb08360acc1a487a716f6164485940638fb6004409f87d900e2026c02387dd0f9e2b6c45380590f9a1f2c2c985970936038c042806f1be20a1c0f28c5d11be45bc0448b7507ce1d9c106830b0152018c4d589a911e6341c47c83590782049c65a862306fa2a045438a890ca61ac42d580bc8347182c5f082af1df904fe00787db0fba004409f81c10dfe0be426882ef0006013c02c87d9008e068c4ee8b03002e2a120d1c04f00060fec02c87d9008e10b4453857b0fb61f3411c89d51502238c0d581a28473013c00183fb085a0c0c67a86290b6e26ac4d48c33137a2a1c54488e911e6304c39e873f021e37ac3c2886483831bfc5598ab705f23f3209fc7db002204fc89680710fb2182c0328089051236fc2f680470fba1f3c3e687cb1be203a40e08fbb16f61d9c3d08afd0bb2177411c918f07ce262c4e18e65083e030c06b8c4d09a104fe3e687db0022165c03887d90f9e003c032808900ee1e840a391f914e9026e3e68609187501c63e787db00e20044453824501e6191c02c87d9008e1f7409f85ed05260e9c4818dfd07ce20144cb8bfb068228e404d91ac852703cc4db8341235a46847498cf5251904fe3ed80110c8e01b43e685930b2e461c24d84c3016640bc14281f5078901c63ed8011114e091407986f90c8e003c3ec80470fba1f3403882f9093a1b7c14982cd0bda04fc2c942cd81e61ffc1c0899717f60d048d686291d250a4e37c87db00221f643ee87cf0f96023c2aa845304722eac7be8293099e126c0a48285218a3992149c555096e15240a487bb057e3992038c7db0022229c12280f30df2469c02c87d9008e1f743e68071133a265c4a88bfb0682188c8d691a10526166424686810d9e10b441080130137))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6c29c8ab50a7e03345898097153a2764565850b096d14fe00b887907462f6229cc01710f20ea45ec4097812e2a0c294c6fb0a2d146644082388a2f005c7f040cd8a32033442e804684873ed426140cd8a32210c00b89d90a2e2c6c0668a9d0a721bb429f852904862ad42a08fc7159515067f5845f104208343b3908a8a532c5473c86ed0a72033454e85171636005c211906f0a522ad229fcfc70a1514ee37984c28a73025c541452993b22b2c285821508bd033628b8b1b002e276464d8a830f5a2ad41c38d751596142c181843708b2031444880cc8a33005c62841bb888637d42a581bb1282067c0cd87b08a2f1f9c063450f8c8a0c9a282c08f01161902276c5790c85086e11c88bf0435130e25484d309ae14ec82d8f8f21d5072e0e582d50e5d12ce0f2882d105e1532211c3a908690d6e53390f0854712a43da8b550de63e3c2ce8d4d0545024e21184c2800b1bdc049835b000911260708da7101e1122251c6a30299126610a82968917023c3c38b9a88eb07ec77d444f80da2ea2225c3170b5111261d28900886b038428c8fe50299017e04787d700be113a203cfcd156503be5428b03159a03bc50c43b581c20e94025903d225604821d9c66d1c950df6309875d094a31b2068c76701a10ad671c85050a52026c1f742a3823600da14bcd451a163ec2116c663002e16220f2c449089506263e88631029905ce3778f4682bf05244b840d18fc60a5a050c31f02e60052031c9f513ca1da44f440138ade002c0458147014202f400f818900c60c64274841f034211047958cb5256617ac11685ed0c16182420384891ec235541d787d701c20ac400b8d8706e213440798013168a2b5402c90d480c7062405e801f028e15bc031860b1cba32d44b884ed01a204ee8ad875f102d018e0c480bd003e02840a3808b0ade002c0af806303ca188c0d08b7909d21f4c18082a31352304c09d8f610bda03e424d81c28547002c02380631ec20ed41a086390ab608cc3708c0883cb051c0c4815f0016018c05080bd003e02342b78cb50bd608b42f68d79091236045d883010386002c7b080f9132e2fec07980470ade166406281e5010607cc67a89d7156d0796005804700c60d0402686e11f55070e0238f61235e2b04268825515ae2cc441183731356166447480c5066e326c926415f82be062605e856f106213e43388e5d225a0a248db82c11f5d057e05e801f028e022c0af831f02e71104274415f80163d8405080bd003e051c045856f214e057c0c484e9083e06847958cb5045a17b48df801381e605cc07c80eb133a1b2c43b81591d7a28c477f80128313002c05090a71ec202f40a3808d0ade0c040c48623235e020c65a85eb0bda35e407c899d11d2496475e8a2d0b3210b406284348313057c8df8f6102e63af47b0863906821d9c3e787d3097238f20b9c9a9182603e42f6908682bf3d845a2805916863a6c9448691186504ee4b8859281f303cc3ff40bd817a051c07c92b3051232d400583271efa058402e815f088204ec00585bb0fc9057e0a380f9196a182c19392b3001604ec43080bd0512058415c805d0ade17ac3eb866b0e3e20743dc413b828e03e465a860b2566002c1938f7d017a0a240b0840707ce3d84220819d083e17b42b78063008e11fc06180c501ae1344401899717f6208c04181f3147a33d455b40f9817a0c9c2b781a1033e177c09d8e5c817b15bc193808d076606842ef81471c0502de5a18ccd165d02860a3808d0ade028405b80bd064e03e47be83e50f9644b49598e5d033e04ec27e83130a2e071c0c4413b828e0f7c7be84f10de204ec03740bd817a1d145bd8183051244b205ec4a30cce007c05080b7028e022c2748319017a034495940bd9112154405e40d1803e022c2b7912d052a39742cd8faf09da456c83d40a1828e022c2b780630c06028489692b31cba0684068859b01f213b427c806f052a05cc7d740f98c06298418940d18ade128c53091868143018c0a3856f0142128c1938a611e563df2050c56f00c6180c0a380a11efa1f4c18c88890dea02f68dc869b05820ad2050c56f03421bb405040b78ade02dc2cc814703424acc0ce856f0d1e3cac2518745064e3d5406140b7828e068465a92b30ade164449080a1811a22247db8667076502166b881490bd101ee0f2902f051205241d74059964a2c2c930862500162c62019c5d50ba60be42fa80a880572d0c7318055157d00662b78884802f003c00b8e97001e005c3ed8b2700f6018c3ec804700b233d44d58033114e03e200bc07b00c601643ec80470fb600644ee8b111642158c21680170066057455b40178fb2018c734800f1ec2011c02c8019184e26a44878c13135623cc03d8b110ac61f6c59089dd002e1f743e787cd0f96258430b90d5021e402c40185d10b9e1cc455b83e7024e13641d488b707be15841f1908f068a115415881c701aa124c0378499213a122a00cc01700f61f640078f6100b2011c3ee87db085a33d44d589a91a0e304c0158033010a17cc6cf89c51576229c00c8ab91526070c1d6408580661f640078f6100c6016402387cd13b22ad46b38bef086d00ce00b800f00c61f3c3e6815e805701643ec804700f633d44d48c13001e3d840318e6912c242fc86a88031b3e0ff41ff850f0fb2003c7b080631352304c4b0880307ce) (q (ReplayFast.packedGroup 6 0x3e8c2c8811f018a17b40c5818f8dfa0bf4136418b81da1f9c0228a2d071200942da8a31169e076415882bf057a05c48df8c8f0eb6062c19b830107c628120c5cc8f1622158c472892d0dfa2e0c77f8e6912d105c61c483fb1a2232e208fc7e7008a28b41c485ed169e369c03791bf249e146c1fd8d2d182d037606f81711bf5011601285b50fce28c45a78045153e018602583a501ba0ed2022c7e7169e28c4070803d004a16d411e80451ede16a44da826b086a28041f381d90ade2c7c36980610b3a17b402e84a303da46fc54b8b23228a201a030c0250b6a1f9c5a78a31047a0114135856f1ede10d458f86d30ae21f4407089b505aa076401e85a907ce12342528f8b055246fc08f82fa808b08f43f38b4f1462038401e80250b6a1324022903d1e8216743e8814d0ae2123425484a5163e1b4c03091bf1f16205c40a834b0e62210c0ec8159175e1a22030cb1f0da608f4264885302b2261c4a7806103b20b54344811f8e62151454b4061930a2dc44c388f9159a0d2c1b183e7023e081c570820d0616212a022c7e714622d3c070803d004a16d40228b5b0b321f44251814d237e018458f81f919a20d2a030c7e7249e17b411e84c90da6305c1f381f1069501162f680250b6a1f9c518823d09922d3c070803d091a12a4252849b163e1b4c02291bf1f163bf46d3834b21ba0ac40ec80610d0a2e744c687e90227210c60f40618ca219542a28b22808b2c7c369823d10a6056460b80eb130e0f9c3988a97129e0d2c0ec82d50d0a395c32888d5164100963f38a31169e16340898b7f004a28b481e803d01c216642f6848d0952129424d8b05008a2c340c58a9b23e601844c381d918260d8c831418b80960e9406ec0dd0d5101865828ac906fe08f43698159130e253c60986850d123084328849708ae1cc456e8b93205e376c1b182d51c350116582858d01c21664246903d1f163bf46d3834b241a43740ec82b1153647cc3698987129e1a14328854508ad00965bf8ac90b1a0c0c1bc8225160a011454d824d0da6079c0628cbb00c22c3477e80251a023b946d386150ca2115c3a98c3707d22b72030cac916fe08940228a9b160a1b4c0f383fb197501160128061018a0112030c6fd091a2b241bc8225160a2dfc0848061160e125c36687e9130e253c34281d9008a340419885ed0316083468682fd1b4e305c586418b86f21b343f4898516e226344ae83030d5a2fe41a890851bd214d40c581ad114a08e2030cb7f0b1a165c37585ed00961294564806100de369c0b88b0d045603b454c8d73161e043420f87df0f021b1c42040618dd6012c24d8ac9044a0cac03082fd04ce076415f82b103de448c0e487670f02355c58790d7085a04744108193031e26ac1f088e9197a2b720e4c7bb0982186a030c49b06f216341138223041a1bac025810d002a435c08e81a5031e030c1938add094e32fa022cac900c22c1c18183790dfa012c24d84a50b1a2dfc165806f05fa0c542cb80d70392088c3378044862b1294564830306f22dfc165806f05fa01845838b03044a1bf4025849b0b1a0c543af9213160212142608493066a23945fd8d45161e134e42d8c1c89270c0c1f38b83161e0a5c409820d0ee51216564837906561f9c3dd84d50ece1aec3c086b50d7a1f5c5878c11064e076456e83e91441043625d810c862b0cac227800b03e62c3a165c0df1a0217b430a8b0d07f60152030c30306f2089437e84a5160a1b345bf806100de037c680861517222c32012cac906060de41128b050b1a1664062824d004a1bf40258eff18a6121403a905a804b2b241818379044a2c142c68599018a093402585931b32009477f84d70a3601bc17e8b7f00c21b3458384b905961d62030c2fd00960de418187e9175a261c4c283e7188e2dc419b81d904ce08341fd8061161a2c3c3af8b82849b2a6c36981e7066e311c4c38b7f0fd100962c68599018a2b241818379044a2c1408486cb0dfa1b8c54d8b07092e08540f3885f154a2f7c46188f112b237741268b99210a343c012818b0a6a146215bc18f032e048a112c58d023712a41278be882271f9c5a7858d146208941358a2d056e12a48b986ef0b32443c87584c30fa619a408d811313c50ade54d8b05056e2dfc8f98987188e27ec56e9157063e26145fd8987121e311c4a78b0503ce1b4c1c6858d16062c3c2498747081a322458384971cae3b8c24687c70b260c542f6880f1f962c02249cb0f130e311c4a78b0503ce1b4c1c6858d1612115c67686851dc61cc424687c70b260c542f68b011cd22faa15bcb0503ce1b4c1c68b0d12fe1fa407dc987129e304c62383fb06763dc40628685091a03ea135d03d1ede10d401e80e11f2a26d4500859902ee07d4252806e844b1bf413587e7169e163451882b7044909ae3f38a31169e037c10581711a010896025839f041e0054112826b00de129426b851b0b250ade3f38a3100960e7c5a7849301fa30bc4cd8121160e130c106822101c22c1406b8b7f145a126c1c48a3509a5083e025839f0a7201bc629849b04d6088495d820e84d709a415b826a8a7312942a984d68a1739843638641032a048a105c39f1bf5039e371878104160aea003c673000d025e37c8c0f012e2c42066c319068e0d1416a83af02c2039c0b3801b003a0352063c8471235025e02387e7018e) (ReplayFast.packedGroup 6 0x19a40bc418b8f9a2d540bcc5931a362c7a08ac7e7008a28b4002838d004a16d4518823d169e01440b88b210da21fa44c380df018a05e40058b110ac604545028ae112f22eb41f88b2307ce3bb48df4115804a16d43f38b4f00a205e40058045145a00141c68a31047a05c459086d10fd2261c6238c13018a110c8a88115237e37441f3833b1002200c0f387311ac2382a0bcc7e7008a28b4002838d004a16d4518823d02e22c8436887e9130a2fec4c6895d169e037c75e806515c205e420f8115041a336c5918df11c8a36946b087670b42319c58f41799b26208459187671c8905c633787e3045e045489d8e3f172e331a090c7e7008a28b4002838d047a00942da8b4f0b3a04ec24684a9094a2c7c36981e702421f14329865516422c8c3bc86e302ca05644c38985129e311c5fd8b710d123dc439883e70b7605c43f18ef9098208620b8c7e7000a08f401285b516422c8c0b286e30ef20114516838d159a05c475e80651b5e10e457083c1064e3fdc148841f04661c9c49f90e90c3505c637187df14da38fa0b2c6e3108606c49274121800a1f9c0228a2d004a16d45a7859d09522c7c0f386d3094a12341c68685173a26347798121140a493c8ad80a6824300143f38045145a0e3401285b5169e16742548b1f091a079c3698685173a26347798955180a0ccc08bc3e7014d02f644a85631621029e4218cb3249d00160b287e7169e00942da8a9f000a28c40538117094a01bc06f813b017a2c5c58f8b23091a011451683891e7e2c442b1849b0caa165c0a6836116421b340908acd060621fc3988a9716fa46fa090c14d0faa1f3437e804b0fce0e7c09082210a162f9414e844d249d059601285b50fce2d3c5188a9f000a02f408b84a5014e01bc58b8b1f1646123406f8045145a0e2479f8b110ac6126c32a8e190242063c566413b8fa2165a090c6fd162e2c7c025839f00a2048410492bb1642088436682690fd207648284117804a16d43f38b4f153e00140538a310096167406f806f020f1bf408b40bd804a16d43f38b4f153e0014518804b020e02f42c986fd1f1d02f601285b50fce28c405e91bf169e029c252806f1e7e2c4454f8005162e2c7c0838b210ca601143a38ea5102e2df4421915b1d7a28140918ae0820f1f9c5a780bd237e029c01285b5153e00140228a310dd6041c252806f01be165c3e6814d023f088c69f41078dd6012c2ce859309ae037c0a6806f1dda1d4c2888d47082902f605380250b6a1f9c5a78a9f000a28c402580bd0b3a037c0378611020e2c8437581178aae135a083c04b020e1bf462941078d3e007c25f86fd1dfd02f605380250b6a1f9c5a78a9f000a01145168a31094a01bc06f80bd023e1fec02587e7020e048408e839f034a05949278acd15c202044838cbe820f1fec3f38107034a045c0b2924f24de0e2457088bd01020bc462d4107841646340838179033a282420b411f81be02fa05ec7e714622d3c05384a500de037c0a8848d004a16d454f8005162e2c7c0228a2d017a02fe0a68596817b08342da89dd0366088c1108b21159a1b34329830306f202f439f873d00ee106c3e4888d11ea257441a8354817b0834111822116422b34366913106060de405f40a7804a16d454f811f237e1f9c5a78005162e2c7c5188045145a2d3405e8b110ac6029c591813b02e2195402582fd07f6333c4ce88970606410c566417190a62c5c58f8b210d9a2c8c4ee8403130e0e243f4413b8dfa2a7a053c6fd017a01b43f38a31009604ec8748eff014e135209dc7e7169e05c409d814c82e31f9c5a78005210e1f9c5188b4f0276035c3f38b4f000a165a09dc0691be2348a05ec06d000a1f9c518804b169e15bc2d2813b017a39846ff40bd8fce2d3c518800500da169409d811f0ade011446484f905fa1d2c7a080d70c92039405e8416827715bc09d88c909fa35e42408efe8277012c6298e6106da178a08fc7e7169e0014518804b023e15bc2d286371dfa126c06b813b06da232473085e2827701a43a98673050e237c408883311aa1e9c7bf4123884e412208fc7e7004a16d45a78005162e2c7c5188123023e2c8a091c06900da3bb43a982b30e1a05342c985970936035a08fc045004a16d458885630caa048c4d587e7023e01b401285b50ebe2df440b8ebd1cd2456c71a8ae0824701b444b813b1409047e4218bbc800b1f9c02280250b6a28c45a7811f06e20e7c566812300da05c4002860b163e2c442b1818b1086386465986fd05fa1d7c15e915b0f721c5c57082070f021dec1068d851915062e01285b50fce2d3c518811f073e2b3409181710c162c442b18005163e01145168303031622544c292370d961b3459082fd0ebe134c0c7cebd1cd233120c5c06900da1944329865516422c8c375804b021a1de47218ff921d23bfa0b8c0250bda1f9c0228a2d237e113c927800b19723af44cb842d15322fec2d141238fce011451680250b6a28c408f839f159a0c0c1b885ed169e44b46d38b11237e493c2b183fb1972305c361899d0d96225c328867905ea2c7a08fc7e7169e28c406e85ed0096011451680250b6a0e247d180c50b1e164408f818b024606bc0c982b70dfa063c77f81d903fa0ac40f782bf057a05c458f83e10eb246fc5028ae109722e0c1f48b211c321b345d6418b8fce28c40258b4f01ba))) (q (ReplayFast.packedGroup 6 0x3dc58d856f235e3ad40e18491172a03b419380d70e7103de24c9049052e2ce459f820d1a7d03ae74b825101d6293426840eb967237245a3801715ae134464d8f211aee2aa45608371042a0c0c59382971636004479f8c77022d02f672882e306a502e6045844709d102ae18d906881073ad400b86630db6202203dc4cd0b3901160b4875a804b00946e48e68804b002c05586fb00f6020c0228089008e009428b80eb036a02e4478890701de02f44e040eb815602c600b8c3481570114044807b01060c2c0058047004a03ec0558021002246b46ce88f1182623e42b78427004a188c10f40ab804a019203dc00b008e0114044802520ea02ac075807b0016009403280110ade005c67f40ab8016011c0228089084e0fac00b8025015646b46c989a91826020466681b523420e746bb40aba0ea002c02380450112009403dc93702fa06d2022c5330ade02ac6c08045002641d403d87ef0f5638bc370859906d63c34058407b8016005c023853300f602ac83a80fb0ade188c837803701ee0e740da864700d20cf40908eb5021a05240f14121804a46b426191a101e61b3c84940f7802e1fda055c0170016011c299807b0ade009404180f7235a1b8401081b50606048428b80ab009904860da80450dc2011c00b80fb024238ec116412186e60c0c1fd842d004a468407984b7004e3f4207bc00b008e020c21680170a6601ec075856f0026009431187691b2626a42bf91a10dda180c07b842306323ee4082866709421ce207bc083002e06d40908feb0fee0eac07d407b8ade004c012862305421e8423f806d0e960a242028b9f0f161cac03d81490bda13dc0da8f7d1ace005420f899d0ae623cc04180f7147a03b45f84121810610b401289ab11e603bc05e824b05d22a0208acb21017a2c1a07dca9f017a2a6a075cb23161202f63148625008e002c04b4025804a1fec6e48f60815f0d7c1d58c7e808b005c6204025800a016200cc56f0c163bb40a08f83015e0062006c2b11b4d00163f38045145a00141c680250b6a27745188b4d169e02f4235849b0ae2045408b8b1f03ce03ac2cc80c501f6210c0068955180a0cec1f38cb2801b00143f38045145a00942da8b4f1462045408b8b1f03ce1b4c05e846b13ba2d3409087c51a560032090cb4d004a16d44ee87e7008a28b400280bd08d62d3c5188115022e2c7c2b8849b01d6166406280fb108618dc58885630b26079c1c6823d066e239444a81210ca62c8c59086e3036100363e2830706121a140068bc881f7079c369838d02b205c44c387c5060e0c244a78ced0d0a09c42868913009103ae0a780050fce011451680250b6a2d3c5188115022e2c7c0f386d3017a0e348df80eb02f203ec0ac41798ce215c424d900d00161dec39384ef1b6903ae58f87e716461594075414f8fce2d3c05e8571028b126c6cc41158fce2d3c05e85710936366439880050fce011451680250b6a31dc6f88c45163e2c8c075c655249e33b205ec0050fce011451680250b6a28c45a78051022a05948df80eb017a31dc6f88b1f028a2c8a05ec1650a46017439885ed071a01a406f860d02d62c442b180bd15c20fc4403899d11d2225c1998a110ca2076458f84a90dde1a6205ec23d064e053c58f80bd0ec9053e25486ef0b321f4434c89bb07c503ae3f38b4f00a204540b291bf00ba1cc42f68045145a00141c680250b6a0c041818a05159a493c0a780eb09521bbc63b86d1221e05ac6cc8b21029a08bc2288b9707bd059630a8c44822b01442f687e7008a28b4002838d004a16d45188b4f022a0c043e28a05022e2c7c36981e7029e184c30a915b02360534053875902b21234828414f800a1f9c0228a2d004a16d458f86d3071a46fc92787c28237184c6d3860b22b6053c4f84117895235843e8824e822b014400287e7008a28b401285b5169e045408d8b23022e46fc0a28b1f0952327c6b0414583ba2554602818a822f0e343f3860b1622158c0a285990fa2358458f81e70caa225447289850666045c7794145891a12a458f86d303ce19540a2411b80a200143f38045145a00942da8a31169e046c3098da70c1605e4588814d0ac61d6424684a9163e1b4c0f381650ca205120b2cb11186e151457082b31e962e0c594411b80a200143f38045145a00942da8a31169e46fc0b2814d017a046c58f40bd871a02f40c5c1e7071a0fec1994165871a19cc6b08b1f03ce02f41998a1107ce2b8469e8dc31a8e05ac2ee8a62817b08f43f388e5188e261c7798165201a2c8400586530179045602887e7008a28b4002838d004a16d45188b4f018a037c06b8115163e079c0b8833711d623945ce81211646493c0bcc6131b4e182c143870c8243001436987e7008a28b401285b5169e21cc32a91bf0c1602f2028c7e7008a28b4002838d004a16d45188b4f0242031406f80d700a2045458f81e703160cdc4758b9d02f200143f38045145a00942da8df1188a2c8c0ee91be8317210c5029019249d05e63f38b4f1462048406b80511086204492741158cd220da028c7e714622d3c06f80c5000a011451680250b6a01445668303022a05c441b8b1e82e30e340f38c031de504561c6823d0ca21f44334866f163e407c0f38ee480a31f9c0228a2d000a0e3411e80250b6a28c45a7805102e22c8436887e9130e253c0c581150fa2) (q (ReplayFast.packedGroup 6 0x2240c98083017b00941a040638ade3cfc2cb8593001e2b5c0318f2918ee12ac09b406380160eac1d4810b00c624ea018cd6718d200c202ac00f15ae14a454a8acb002e27243fb87f1181e0dc41d4884315b22ab45668a690be608fc4ce899711d22fec47e803100aa079c567405583b607640078ad713921ff456983410cc63c445e8873102a20fec86082530ede0152018c3fb0d8600c419d87c7060e17442e7825302aa14c402a40a79b921fec01a8ac7002e326c54a8109159e2b3456c887906e20ea450a823f07f605f40f3899d132e0224361895111d224c46838bfb06021be4085833b018a385c05382490ef219ac69f863d1aa202f2053cad9159a18d418487c703ce04244e482130d9e395c04e80b5091a05b42cc846d1ec616b4564409390862c949278e1900162c645a58c1f014e0f9c0da8ae901ee20443258ea50e623d7459e8059157e0c144f68b0b0ac6225c3268293084a2cbc55f84ad11ae0c1444b87c913da0a4c038809308ba07a415640f7983e06d4574800b16320f9c59285ed0c2a05946d3829905720acc15e80f71832446c59b81a1167a196c0e4817303ee00540bd8b0b0ac6024e55f830513da12b444b88d705263da404985ce839310642264173983e30640b990a715aa002c58c8abf165e070c5538717041a17041d841c3981611ca0d0c77b21ea440207bcda705660ae40b28615183e06d41f3800b034220ac07b877b06b644042448caa83431f840f28419176503de59e841f02ca17b457490a7105603dc00a81a118b206ec59b865b157e2ba4182800b163227b444b8059052506ee00585e681ef2b5420f8abf0f121ee437e86ef0dc62a9c5978f5d166e03dc2ac825c836b3d6c8a841b1888e111400a87870e8e06d45d9854303621caa0dac7470f961ca40d8c3cb102506b65bc906d06dd039662c87811832131c2a381e4813f2cac01a8af7002e1fd47d2810b07522a8c3628aba80c7004c06f8df1048e03943d0806f080a035a02bc20f1c6e0052008c0471baa267447487fb1ec2207c613832b00220194044809f0f320fec04b806300ae183a031c823083e1e640d28301063e064c4f94057808e37544d08949103e208c21882d9006a018c0d681af00ae06a406641af824222744558dd5134225244cb88fd133a23a4411843105b20fec02a8009060e04cc19a83330ba6034c0ef82b4835b02743b78b3480ab37544cb88fd104610c416c83fb024208e445582f90ba2054c02a41a58fe6165c0d28598813f0cac3cc80470ff63d841fd85590faa15bc0a6809700ca022404f8823103e14b46d2841f0c1e17cc6ea899711fa173c7e585d10a62049c0909067115610740a9815100ab0154077c3090265027e19587fb1ec20194044856f012e1f4402389ab135223cc6098dd5177617b42f9873101de26e415180f28023011c3fd8f6107f60cac01a80171de2027c3e887d500222ec42b78f63012e02ec04481ad135626a44798c13071603ba0d6cda50681027e02387fb1ec20fec01a80171de206b4008c01114fe2b1c12f809e835b1fec00b8ef114a20dc40238f610656009405d8089035a17b46ea899d132e23cc5fd80ef184e2f6a0d6c3fb06561fec2cb8593018a126c19387f3083e208c4d588e911e641e40778a7b1d9a2b220d2c51f0c3a05ac5d140bb808e1fec7b0832b002e0edc03280bb1de226a4712410d863e004c2b7801708fe1e844948e171b7e04348964193802e1bb44b5418f8522370c25e870c82bb10b421b834d02b9062e337866d01aa0b0a0bcc4d91a8d00de01b90231be500d66e4803481a3217460c40b190ba06ec27940358162005c75c8179016200d42de8f0d14f100d605881790bfa011c01a80970c4e42fc044831f031500d60588179008e211c2fe857b002214cc238808900ca327406880348317189c2ae88470bfa1fec6ea83fb133a265c129892b17f623f441182d90a5a173c2e88fcb083e14c409384bd03f609147be89131156247c037815302a2162c099846f0a0e0c2424a829b09c9054e0528155026502c60bc80470bfa15ec0c78011012e189c85f818b02f2063c023857b0022025c313855d108e17f404480b1133a265c4d08bfb11fa252440f882305b22d642e785d1253a14c40c38653048a225c45580ad0266015c0a980cd81f6193a058c18b02f202c40c780470af6004404b88470ff617f47ed83e705c216bc1c083a90199062e0bc80b10af63e3402387fb0bfa005c790818a831f02c40bc80470ff615ec2fe8471031716bc1c040b18162005c64d818a8163005c64d817901623cda0c5c04702f217f46cf85bd0ea2265c2cf8a8082f305e46e48b2882f315ec0bc8011192e1be44ee801705c23f1c43c8c9b159a0ea454f843b156d05e658186f902f2025c8ce80a3156e303c0238fe7085a2b9c56641798af600943fd800b0a66011c2388089156e07fc4d481719ec238d20acc00f01d703ac74b414f82860f7a090c52d05b2091201ac0110bae00d2075cb2701d62a3a086cdf105120524395857309ee005207dc52b08e903ae2948f0d0df203ac58640f786060432075cad7002e1fdc1d48ac1060603ac3f8884306e2372412a8aa916622d1c59380f7163615bc07d8b39021b14845cc40fb802e1fdc1d48dc9168e2b5c07587f106e212745758aa904aa210c5608303164e) (ReplayFast.packedGroup 6 0x2cc0378e47002e00640c08bb11c2e02cc09d4085851e0a2400982a1225a00542a18f9d010a0f6c4fc40278032060400b8027017e1f4c2d98326817f385c0a483e4804f00640c08017004e02fc70b80b307c902fe05f8019030205343e9832717ea1cba05fc0270032377c0658df10302320c394902f22b61f4c33880b314e9009e05f80270197148c28a872a804f006405f8ddf004d02fe00c8181017d009e03780e9003201bc3e98def0c3a04ea00cc01100320f6400b83d71c2e009c0a68149016604f40cc80f91be21cac06584fb1ff214542cd40cb88a6150c5df402780320f6400b847f0ade0f5c70b86730332004407c8e5104f631c422940198032032c01382911a7a0414386800f097904160138d3d17121cc41f382910ce6007c00c841f020a45643c8827b18e104160758025008e3d8461940678522017416f4027801e005c0138e1707aa19c4033872f04ca1cb2033c027029a0064277847b1ba5009e0a680cb0032005c1938b51004e1c941f1800f021a12f427d854318e1009e095885d0256111c22280150216005c0a68b51064e032c00888390a7a009c1f182890e36019c06181051f4a0b6a033c01701ae019a013c12b02b6111c0858327029a032c00883cb0e56033c02e80d9004e0414061415b90b21032095c10b002e05345a883270022114c08687551b4e04ac00a819d0f4a03643a98eed07961caa095c2e50ac22e24395410d8022005c0a68b510ca2032c00c841f01d63d840868097004a064408185f31b3e101a086c327029a004406b80270186113c0ce80b114b9042e00b814d16a2194419380cb0032107c00887670e4203e41f18447033a1e941f3804701ae003c07580971ec206442f98c4c8197021c07580170632385c00880cb0fa2053469e902f0812283407c808d088e37c46a385130a223d8401084bf2171032e00b83191c2e004423f8fb91ad21884061819d019603e40858289079627ba085c3af0e56445481740f98f263fba065c725075e40bc28a85130b350066009800b083e004422984551fde006465a80130c8100660058047002e15bc23f801901d617b48968f61080a074c1f38803132e2fec0854011802e0c7c0d780110ade032c70b82c70219032e0688fb500220c7c0d780170ade1f5c06586630a75032e07c801101a206bc1d180cb063e005c2b78a710fad03e6008800f01d6002c06881af073a0e8c32380690196098c7b0831f002e15bc3eb813b0bda03e44cb8bfb008e107c085c0251045032e068839d074606bc008856f0c8e01a419e8fb5063e005c3eb80130cea05243738f7d087e0d7400a80c31f3a164462940b182ee1072018c0cf031d00be0e680451ba100460588010804f053453e401182b200bc01381af069e00c408580f30ff6011c9218097002e00444d48c131d72081a008c0250ff6011c9218017103e183c75c80970be6011c40f8011137d00c60d78031094a3b6c3fd80ca8243153400a40cb835e005c43c86f907463ed43d787f0806306bc76d87fb006226e43e88017063e1be443c907520de3ed40d28441087e1e8400a855509aa1eec874832905fd00c676d87fb008e490c04b87311be2081c4cb8bfb035e005c18f8e170ff6011c92180251b4a208c5d8813d083e1c6c1f2402f804e06bc37682430f69009e0ed81af063e005c37080271a7e19ac5dc4027812e011c0ad89370ff6490c103899711fa2fec4ce88e912a206bc00b86e120de41d43cc857b076e00941058027156e277458f8a9f150a2c0c59183fb03ce3c1c2b1802f0ede19543b880310d0e032c09083570bf211bc1ac402791fa2fec3cc84070be60fec0138031041e2a845828b2d0ac604aa107c1e714ee16dc54d420b8ff618e2103cdcd10020fec55b41db814e06ba0adc1af0e62056c07941af9e1a3e32068c01710f102c622180d1016104ae6ea83fb070a265c1298bfb11fa1dbc0d785d10b9e00c4090812b09c2076c15742038ce21c6c09e83e283ff005c52841fd806a05620fcc1a70862118a013c02700520cea0fbc08915d107c6250807283df011c5a241ed89c2137426741e39b4e0252039c59b00e612ac3498be083bf026c6a741dd8cd635747fb80e905fe1b8c3dc40c98e8a03220dec673212d06d6070920c836320ec5db8b8e835b1dec42d8747170606c441d915b081e1f2c5db8e4283430c24141411b8c2a046a0c9cdc30de2066c0c1c169003502e60cd80b8812b0534843809482fb0c7c4ba8045808a0f9209cc3fb08be0c0c0de4053851e0a2409c801509d641c402941738a3a357a02bc6fd00ad05b6215824482cb1bdc4cc4151808a0f7204bc097000a2c6209bc7e1176a11340f2413588861f8418f878714b21b1c0cd81ac820726744cb88f317f6208c08140a78dba198c87580a70f9a353425490a10dba328c6d0820321161d9c4dd866318d61d5c63b82511c7e16743ea87310bda01740b58f63051a40341f18aed1a622baa053c7cd1a9a12a485086dd19463684101908b0cc631ac2548c770f3e037c68f4095829a164c2cb84a501b201ba041c14d02690066206860b00320c9c2f7407d80fa10f2031c65318ca0b5c10d405580aa025453d40198c160064406818280ab1be41c780170fee005c3f88843001e2b5c02a80630bda029c1d48aad07f6200c4cb8bfb00162b642b783ab00ca)))) (q (q (ReplayFast.packedGroup 6 0xa4018c7e7004e14a400780eb004a0064001867701e6004402a8017085a30cc61a83fb203900a600780eb004a0064001867701e600c40098d85002201546e480471d2610b467a90d5210630cc4d585ed0bfe180404b83fb07fa25442b78593091a126c0af86870d0206cc01486cf086500c600c8013166a000c00780eb0e662c1c0088055002e04545908031008e10b48418c330b6e025c1fd8a8913262aea018c00f01d6004c58380030cee0064005809710ba13142f9809e80071f9c00180279b9207ba001c159002201542168027135626a44d888e911e6304c43d8003006e00c402683031ace0dcc5f681390bda0572026c01901e61cc455b8117080d00c601389ab11e6000c01b8019006203ca01bc01901e600d40088055002614cc4e88af70c0e043c55880170309000e00180268063004c00883190846013401b821116dd009e0098011003202f2001c9a9182600d40088055085a206c00980190ffe20040b183fd004e14cc3b08af113a22be457791d5043a17e42709049000602a2013c9a9182620043ff83e70bda2dac0138030809b038c25083ce806317b400982a31571009e18c8f97004e3ca404186690156038c1e74027960a119c543401380ce004c00c80f302b1004e01380a700622b1404280970022009c02680130ade1b8400b805f0cda2e542d38e4a80bf004402680270026005c00c86e1006215bc75a805f002a052470f82f280bf023c02f87d30cda05241e64085810a003c07580910ffe265c5fd86e1009a004402a8c0f008e0ddc2168d4513ba2adc25b8a9e8123170c00780eb0dc20214026801100aa382c2f989dd156e2a7c18181e706ea303c023842d08b1021e18183f2810b021c07580311ec20082026c55f0dd2005c3f886e9004e006400b80850ade004c0268e3b0cc63c5c31e8575064d021670a884300ce407400880551c2a003c0758019012e03cc1038085041a265c5fd899d004a1ba400b87e7060602442b188970ca21b043b38639006207ba048c0190022015400780eb012e03cc18186e91606300422b90b12106303c10b4085803203ac04b80f3040e0094018899d11e600441778055008e040c7d8830304b5019e053802783fa05640138031802e1b843c08c9510ba02446ca83f7057634cc3df854704ae186a013c7fb0a66025c0088055008e2bcc4b08d451352304c2388d9f1561008e39884d90f35006600780eb006a006487989d10a66025c4b0801100aa0edc303802515de008c55883031ace0fec1b98a3d133a265c36188f3112e23f47ef81b90ba2173c05282cd02a5008e00c800f01d600d42998af315de16dc53f8017063213b41d4802301aa009c64d8a00804f005c6bb4023803214cc3038097001e25840758025006a43cc01183e71006265c47e85cf09b2102401386711be200c2011c019001e03ac01a85330c0e2bcc4b0802515de16dc53f83a9002e13b418c8027012e22dc1a3834501aa19c47dc8483090e019c4cb88fd0ba2049c1f183df05123804011806f02e61c9c3a7854d1b1e20bc6774067804e003c0758035003243cc5798533012e373439880318ef61c9a013c00f01d600d400c90f315e62744299809712c21c040088055076e005c023825f2106309c4d589a91262304c48788031ace0f9c1fe83ff15620c6430384ed15de17442e785b7024e142453f83df0ac201dc1d48455115224741a3817b01aa04cc23580f109ca14bc2d640238f22380200dc7d3040500660088019004e1d9c01185590ade025c0a68dc30de205a4093801b081a056c3a98843008e3d8c6a3853709b23d9c4d4401b8032008c0a6856f006203ac01280230ade025c00c814d0de2370c0b48127032615640138767002e006c41e80470c7226a44878df102f2175200dc019004605346e186f102d237c400c8023029a1bc42b78d471b8605a400d808d1ff2019c01380170b3a0cfc07c40318de2370c0b480308047009c00b847f004602140a187a0810b008c00c80171c2e19c41ed80b30e5a11ec0428ddf1eb1021601180171c2e0f6c33880b30e5a11ec27784d908fe02140938593012e009c3b385ed0c3a10340ad8843008e39a42e99021103d02ce00b8e171be2008c1ed80190165008e00b80270032032c011871907c20b0402e8593093e3282011c0170032009c0658e17020a008c2cc849f017e01ba011c01708fe006401380cb010a025c0828e1706320c04338846b0022031468a810d01d60094085812b05121c8c0378503093e143c2c98b8d0bda1dec2578767008e01542b180eb0fce18e456289ab135234c41298931112e243c1558c2d0b5a174432c802301e2055c267412b8ce20f843968bd517e902160428b7a8217006408680270ef6042a086c40d15a2203c6d3828907c1042e0238011002e385c18c81f300a9041600b8019004e051406540f98f461fda065c3271a322d4205fc7d3064e11ec8db40b380d2377c1304027804e02cc19387d300320604144814d017e1c9c5b084ef130102fe00780b3064e032c23c80270fa6005c00c8181010a053405f40cb804e1c7405983270936191205fc5931ba6148c28a8726816700640c080270512025400c80b307be06040a68027051205dc037851f0b32009c00b801903020a246d380b3029a385c3108a748167009c00b80190302053470b8289027a) (q (ReplayFast.packedGroup 6 0x2d0c73185ce8057000c084800b012e1dec59280930fc20d3c5858059169e158c01d8b2f00562e9c42088391686079473183eb17ee149c2aa899d132e24c468388fd0b9e174426c812f026212cc25784bb166e194c2d68897016a0c1416b8abf0d9e0184553402b8006002c049803f018a037c0708df1157e0fa418280350056216c75280f7170500fe001802f154e00ec597800b012e2c2c2b183b70ef62c9404987e1069e206c02385db12ee2cdc0f2803f0a862afc01e839b11ba072c500404780062a9c59787e10016025c42d882f16860fac5fb899d11d227ec55f803d0736499c46e403b8e8a045a017c39f005d00d60018371070a2a9c017c6fd0096142a00ec0f3040d00460088443063e1f84005802f011600d41b78c7905c608c41ee83e5054a05a400e4035805e002c0478443010a05f2017c03b005e00d4279819f14b100be001831f088601ec1ef83e70076002c02387e100ce07543eb805504de00bc008884300a22d0c5978e9b154e017c4008767133a25144a886c70d920bb48938e5280a30c7c00584430076011c017861f00f60f7c42183e70fc2019c0ea87d704de0044028839b200625143b380690af1014618f800b088600ec023807b07be019c142801f0162014203dc31f0016110c01d8047005e1f8403381d50fae01540e382850022065c3ad816b218601ac7c98167229e0d8c3c38945006a14f442185790b3a122c24686cb000a000c5a18b3d165e1a4494b405580f60154630407b88861f84501839f200613cc42189450ece0c7c005806704de00441f3857900be01a62c684d11c1a16e45e18a8a80bf000c5a18b3d17862cba02ac4430fc2280c1cf9003128a0c7c005802f00ce07540e381970f0e430a023c4e900f6054201dc03b063e110c00887e106d20e641b7822100aa095c82b804716f204d4041864080ab3e4c6f68cf6808f000c3f0924f063e110c1b4839f07320dbc114837100220edc1a7800b012e25143b38787002a05ec02380f3040e267443b805f0d22015202fc7e91c0e3832023cb31008e2ce202ac003249e002c04b881b16862cf45978e9b166e2c947318a8d10022f0c0d5899f0842259c1688b6900f900ee18f84430fc20dbc005803b00be073402a83e5033625143ce84f280bf1f84008803b1f260c7c22183691bda0f747b780ce80771f8418f844306de00ec3eb81d1046a1acc33686b70626251489a853d008b2eac3dd403b80061f8418f844306d20dc41b7820d0022002c04b8045046a469c0e68dd100aa0f941f3819b128a13cc3b3884300762cf45978b37154e02dc367895b133900ee8d38281203e261c4c68c1312ba1aac59c803b1641011600187e1063e110c1b4893509d205340608045052a0f740b4926b083901162218935063e002c034801d01721e044a2401188860c7c3f0804506de017c6e88d2918c20b8c6f68011011208d4331807f0d3611f40604089808a0c7c22187e106de017c6e88d2905c637b4008836920ae0e7c13e869c810714f43dd405f863e110c3f0804506de017c0e682e307a613a202fc31f08860f940b4804518ee017c3f0831f08860dbc048808905d6020a048c7e1063e110c1f2836f001619a40e28055033627dc34b40898fc208d43c083830db225142a38b792269017e00187e1063e110c1b4839f14610116221831f0016017c02283dc80bf017c221831f001601ec042c2e7010714144a2407b89d20a54034875a80bf110c18f800b00ce0a2c02f4067a31e015202fc31f0886002c017861f00be2514279800314622d3c08c80a70f46130a02fc31f0016110c017861f033e005408081190dde398202ac3dd03060f92029c30903d90136193814e808f000c3b38b430fc214941b4836f10860dc473840378e52014c39340358fc23522014c28f087e2062012c00313da2ba459e8131025a07b200cc003002f06d46d5401386163e22007c3bd0061000e00780eb1b92011c56280190a5241d400b801300060224012840700523ab2019c0811d6500666e48ac5002e000c5714017802e2bd400c40278016025a00cc019002e003c61a8879073a03ac6e48025158a011c0018b751c1e1b5c0134031806617c42e940218fa6062a00cc013001e006442a80ea8033003c01080ea8027003c0758025002626ac6e4800300620222009c00f01d600d4579801900262a7c1c888e9000602240688109160623cc63f839d156e2f8c0ec89fb163e28141f588d0806305c40234013802607fa014c0811351004e00780eb00522c0c001808907420e9c00980ae805300a43748c0e80532c0c00c810900060224023800f01d600940b889ab135223cc0408c7f126e2ada00cc00f150a00a400c8b210146000c04486e1181e1272014c5291509006654280eb006a2bcc34f80030112006401488f106be00c455b802510ba02ea018c01720de000c09280e111ba0fb4885807a80532a140018089002e020457a8ab68033000c04480171d52254c00c40278006022402a830b1ff63afc78f925080330d7c009cab7010223c2008c1c7054d000e16981fd001e0064001867701d603cc013801315f200a42998d850022011c3b0825f12c234ba008c0eb0a66181c0088055184625841fa8ab08053372401380190026000c008804703fa4a2a013c0030026006400887e7005200c494680268053) (ReplayFast.packedGroup 6 0x1dc2fa81a907f2055405185cf127224f4474887b19fa3292012c07d03de189c0498731104626ac4d489af136223a4487894910f6009463e85ed01e3173c051c56300990096313807b008a01c42738025013638141f388170bda0fba038c04506e2028c1c280f100fd0096313800109ce026c054824505f2036c5a485ce801f01f40ab81ef02b2055c0f78427076e01f43138677017201a439b87350caa01ec39888f9121e04b4007870b02be00942f685cb102e0f9c1e1400f82ae07bc213807d0c4e01ec03487350e6e04b44b2890f076e19dc05c86550e621c540ae827504ee17b42fa800f0062205c04d846b025e0eec12280710a4e3e2c0a4837c825b243c47c86270ede1dc43828703025a17d404d8245025e17543e383c6804b174401290c682bf1f1c2e683c682bb1c542e782770ad2003a096c76f0ee21c0c2e9812f025a0d9a0adc90f11f23da40968f7680e307bc0fb84270e6e1cd432a807d00f60114182807102b623e41df92210e0a1724863415b83de07dc0ac807c80e3109c038815993522d7a038c30511f2243c1df922100e209dc2b483bc82af19dc05c873110b6055c0258cb301962df20abc57b003100960fb831100490086337866d062e0e6c95d86a50041054e264806706f601fa010c663004105463f1866f045e18ca000c307000100de0de803680e7104c03940e590b6039203ac66d00e9053e2e184fe8293170c28041478b8618fa04bc5e9012d05162f180968287179404b41418292025a09ec609012d04ee30680968273050404b4135828e025a099c60b012d04ae27b8096824b13e404b411b89e2025a016c56f012d0006000802c8233213c76641158be6323206dc84f03f101ce24780728083036c02040758fa201d2087c84f0c6904360368d5482171e0c3d441078fc64322082c7831aa1040e37e8e3680bf017c00c4101864a046a07cd1bf00a103de6ab80f18dca08a43f1917b18c61f4c10440eb822e12a46a683d081ab2b041c480508007000c7a840d180062d2a049c0030125033e00181c28197000c07b40c18006429a02cc00300b102de00180b6817f000c14f40bd80060f2205dc0031eb902e60018e9a8167000c34640b1800611ca057c0032511029600186908147000c8f2409f8006489a048c0031b55023e0018a648117000c7a74089800628b2042c0031461020e0018cb080ff000c553407d80062c9203dc00313d901a60018b3c80cf000c56a405580062182028c003168501360018b0a8097000c57d404580062afa01fc003151900ee0018b368047000c597401980062d3a00bc63505b207ea005c003169e008c00b805100761dec00c8005000619c439384f509b2007c927800b012e2d0c5978b37161600d40268e630ca6158c49c88d7006e380444b89a10602255a00cc0030046005c028924f00761dec0058019008a00145a18b2f154e2afc73186c5007e2b540de87e10b2a110c11a8236808b000c5188003047a00640058097007601440118055249e1dec0028b2516862cbc5858691157e398c3298563100626744d1889710f60c1402281f7073e1bf4025850b1289006601d8051002e1dec00c805f80060184518401980060c74005924f000a2d0c7318a3101c200641f38803132e23f401a84d90e4e1cac339813b05aa0acc5008a0f2211006618e85a900320b5439487d10ce60814227903c80ab000c0028b36808b000c3488803133a23a455f8b370ca627b456a90a70606290444b81e103d2015417c81a9104d00fe0018045157e2b04557901f1cda00fa022c003249e0114938899d11d221dc02f8b2f1f8a2ba202fd01f245101160018b4315d62cc40bf8aa88047005c0118ff70ef60c8c33587df0016354471f86e31c7a12e47008ff921d20c9c6b28511008a09640834023802e0c8c3bd866b0e521f7c00580231a2601b48748e3c809b000c927800b16862ba47318035174a3082011c66b1c7d005e005874b002e008c3ef804d0f5635b469f8d130969008e0018a310006002c04b803b00a21cc400b805f000a008a02fc003249e00140018b43165e2cdc7318b0b053e194c015c5632161008e0158ae8803741946e68ae0802f0014001874b00762cbc02f80170ca2194c59b80030016025c3bd80511686493c731805900461f7c00d831913fa2d3a02fc003037501560018ad50ad215ac2ae87c713da1a4455f90a70d8a29241f981e103d206ac17c8826802f000c0288b4300761cc4927800b1cc642c41808097164a37344cb88fd133a2544597874b0e921dec02c80230ba2049c00b8945088631841f2902f0e362afc00d8b37179a2a9c021c003005e28c200dc00300862d3a00bc00300a22d0c01d8731249e002c73190b1012e2c946e6899711fa01642e881270ef6008c180899d12a22cbc6f8874915aa0c0c55f902f07be006c223801721362cda00bc00316162c942db8a8d002e1b3c55381b5169d005e0018bd703b2005c5a740518e8e2e0c42d8ea500a21d1c0d6877b001605dc20a82b9056607248808671195644ba028c74710b606b43bd8c931026405c7c581b10a2a43c2026c7df0bb5011e26c85d2808705343ef8d510dc638f40218e01226a12e44208143033e0134193907b0185008e5e78023037900fe42983968077000c518800300762d3a01ac0030016025c585856300b2))) (q (ReplayFast.packedGroup 6 0x4ac32086c7018a065455e8008801f0494066400d822200347b1814d005a15643e88025000a0114011800f1b4a0a444d48747007a243c6a38e5500ce13645cb85d5024e1bc2007c025001a3d8c0028023008a01ec016814d03661f542ac87d10af6000403480bb198a019c007803b0006371475589ab13520c244a88965179a1c44387807f04de138411081d704e207644898e82801f00940068f63000a1564022802d01763314033814d0202007c3e687d1045e041437181490d820df48ad87b2801b04440028023004a01140268059001a02542b1800f1352243c01e8067063e01b420685ed1b4e203c2e8828900f100f63a38cc50ca2020c31681bd03c5003e4118da5083e02bc18f8def03c500360028059009a008c0128045076e000403480bb001e26ac4d4890f12ca01d42b18f3b112e0c24006842f086200f427084df017900f61ab876f0e1d00360128045001e26ac034804d00ea158c44b83090602016466280671e7626c443d89a912ca2544000807b076e15ec00680030e221c3c270828304e2233c4898bd31a821a1c197832d08c10036007804d00ea158c4d4890f00b248cc336866f010a00f400692bb0bda349c0614075826601b601e8084801f0164411881f083e02bc3b38003063e48cc336866f001e0c4c0a3808513b600f400692bb00ea02cc08e84cb00d900f661d859722b6037c01e400f8266003c099803d02720f7a04ac1330e8e205c8ad80918236025c039c0a1026a1e82036c31f24661f8c337831325760dbc11886b9024101ae0f78045009a07dc05d83050245011e1ca8cd8801b0034919402582260092018c02d006100960028024807b311440b4025807a00946d384110896021201ec025010a038422588ff1f15009601e879700ce45dc3a3807d03de0094070806d0bda04cc6d38615101e11246a2862700fe26ac4d488f3121e011c0fb80b10cd61de488082b104760242023c3190512043457e8127008e44ba012c07d004a00fa01ec03d22ee07ba01ec067085a01ac05d807d007a17b40998da71a8a189c4d4890f009a16dc2b19049007e174405f80e1024e043201ec06700fa013467a89ab12a216dc01f80e1000201ac0118c3f00e61d7c3d5880d0f3a00f481e83b5012a42543e887cd0b3a01fc0ec81c5091a1a2436086cf007501ce03e804d0b6e00fc036c0e111fe2f82035c757091e104c5f0807303e2205c035806d06863932068c42902d9033624d83b2817304ac0a240b38a2a053a050c139014239140a040a981d60062050c1250ce21c9a04ccdeb0c0222c2046c72701d2046c037402b8056013201cc7e3007101e609383e280af18bc424825280a7045c042404b860607dc008806680030064042800100461cc408b40258b6e0132000c0010af60342000c6770172012c3988001005a04cc01280318b2e00b402980310b25014e0a28c75012d00c67808d792502050a012c133102e00b4007cc3b22b50036337866d01ad00260228067018241da000c0930cee02e4025806902ae1cdc39a807d0e62003c0128009001a0264162801503de189c21788251352243c0258079136221ec4b289ab11d207dc0348655007e00040668c7d08160c6484a8da705620582000c03f058a00540fb804b00d201ec05980d301fa01140008371070a0d9403f804d0442158c69380a0801b01f40f78627012610bc41289a9121e26c443d8965135623a40fb804b0caa01ec0468099007e0034069804500020dc41c2807f00ae103c06e8816800323a432a800109ce068c05488af05f2014c01840d3863e102c2d4400d807e012c0f78453019a31f42058319212a003481b40cd80ce189c03d80450182331400084e705f202a204cc109010901e60f78627085e20944d48965121e26ac0fb806900f617b42fa8c7d034602a402288af0bea195401885c71e76014e0298896806301e438a827305f200c407788968013009433b80b90096003c0fb807d02ae07bc313809300d21cdc39a865500f61cc404c84df103e26ac4d488e912ca1c5406685ed0bea205c63e81a3027e0f9c02288a111a609e40048307036e0ccc19c838701a5033603484df0c4e207c4d4890f01e10266012804b001e07dc03e815703de189c0498677017201a439b87350e62033401d8dc5136221ec09686271b8a26a4487807b02aa073c0ef8099124604a40fd41558352069c1b3412d80f617b42fa881718fa04fc04d83e7008a23841228431034e036c232838505ed033633b80b9001e07dc03e815703de189c04980690e6e1cd439880cd025a06a40aa84310382249c03e81ef0132073a0aac07d035207bc3138093104a26a44d7890f1292193c23a807d03de189c094c12901461742096c731019a189c03d809b048a10c441289af12920fba066c62700f617b42fa881718fa026c1f3824502f610c40d38d57104a01c467140258cee02e4025800f03ee01f40ab81ef0c4e024c03487370e6a01ec39887670ede000c3b88703004a033409685d30bda17d4411881718fa026c4d883e700e2091443d80da825b01f43138093121e4812066c70303de1dc403e8627012601ec21883b900ee17d40d485d3121e251c4d480cc804b01a4381815703de1dc4001876f0ece19dc05c804b001e07dc03e862701261cdc39a807b024e009420f843118520ee4022807111b2) (q (ReplayFast.packedGroup 6 0xf402681ef008218bc2b1802d076e01ac01d80230ca615ec00380690002000c0218dc51d5617ec2fc89ab13522544609896513be013c388870f00b622ec46981bf09c2246403280490d9e0034343400780120014029802303de01fc026802900fa17cc042805f000e00e43b383e700ad001e002807f0052008c018805f007200dc012800680bf001401e806b03de0dc400f8067015e33d468483ac80830064016801b010900b6002803d00a607dc0f7842707d601ac01d80230ca601f400c800900fe1b3c0c68213005a00fc12090e703560e44484890708422544609868b078900b6029800503ee07bc03e8115005a016485f85ed00810146002805303de00040018a1c8087001402981ef00d2000c697403d800a01ea010c02d004100ce019805118ee010a010c59b027a04ec01e802100dd002602f800880bb0184004405189420022022c8dd0011010e6d18008808340f4004403d86c6002201ccf95001100de50080088067038c004403181c20022017c3170011003600681ea80530c64004402588120022010c2010011007e1cd8008803b002437187e3004200e4220827e80370024070802d207a166409d813d093601bc1b181f50282043200bc0090f02009200ac0130035003e00484a901c23d142ce814d03120174055400d8656002600780c1001a1a7c0048015008a01c41c283870ece1de43c08d5700fe023c01f800103de266c2208a1d03ed005600780c1001a007c1908e6c801b003c044800d000a0e1403f8387015200fa006c00d0112002c013800f234e00140048013003a010c014899c801b0214002804d00fa00ec0f7804500a201ac007800d070a01fc01b8018801b001401d802300320164026807d03de011403d805100d6003c0608385014a01fc081802f006607dc00680690c0a3ada006c00d1352304c6b385ed0be600b400a400d8ca6003c060810f1d8e208c6408da5048a08e420f845b006201e42f98563133a265c4d0889711fa252400685cf0c9e136c07d400f801e00f40028051014a005c005800100d2022402180270076196c0268563112a265c0098800807b029c00c40178032003c053801900d6003c0028051008a07bc03e803b009a032400b403782ca005e0348001002e3ada014c0a3112d005e4738b6a801f0014049800500fa014400780270be6011400580010176010c015400f802e01540028051014a01ac0f7807d008a008c00c8029001e0064002802303de01ac02a801700521b2c02880a500fa011403d857b021e01640268c271c6a0b6440f806703ee1d9c0318b6b133a267c4cb89a312a223a4498896710f600dc03480bb0ede0ee412282391226257c46688a5007a01fc0f38687066635043e38307061200343898bd308da273c07a403d8d3e08f436a4037903e1d9c411841f0d3e1c043358da5020e01d4018402980a2029403e804500f615ec01d86cf005226ac4d489b111d2304c43d8401018e37ac4008079034619f446d88a106660cec65283090af900a601d86cf00fe194c02880a500fa011403d809d021e01640268c271c6a208c16c881f00ee019c0fb841f0ece000c3508b6b030200a44ce8997126223f401885f30ac6321444b85ad015a16dc05a4031829a0c7c01b804100da3df41ef806f02ee005404b8125025600c200bc055000a0144052806b03de01f4022802300f6006402c804d002e00ec041800f9352304c04080731002359c0fb80690e6217cc3358779009600f400740838076013402c805500d607bc03e8051132a317c71a8767083e02bc0fb8063212601fc68e839f0109018e39881dd0001005e3298017135626a44d88d07182621ec23b807901b609142178775059243ea00bc653013a043c61382d900ee005c11c909316d6052c46c899d134607a40f082f71a0e21ec031846909620b740aa800d0ace17fc85840778e7a1cfc398810f013a3b1c40f801702aa09143b3807700f202644d1854f10f61c1a03cc401018e37ac04d40758be6158c47e8393030e1742004c00901a900d600480348023002400840078012001a039c009016d01b60048a7480d700247b0405580120152028c00900a101966e28ce913520b3c8e24037827a1d24048400f801e1de4335802d0216023401b81bd0276050c06c86c70185014e00480f880971cc407980478cd61de4371817480870024182804a808304e46f88072802b02e40a181350029003e016800e807b1f3c19384b9110500c602086408013002400c402580423eca00fc371008e39b435280fd01ed00260048013800a024a004c0090eae014a006c30703410026012800901120034002802303ee007c01d8013001604dc0008e5b008601fa009c005003e00ec0128009011200340fb8023019e01fc03380250182008c32981f7004e216c65980cb16fa31146a9816f009a02142b1822b01da004a00fc0090fbe003442d8c590f0203fc00f864101ca14f4073401f8fbe216c60c8c590ec6306a006d15700130444006802500121f34016814d000a011401181f700d60134213830500ca4124329803b0dd6047a004c025000a011400681f707d2109c182807d004601ec2bd8059009a019471a8119135626a401f88e911f2027c093800900d641240ad81310ca6195c01d808700ce0c846444009804a01140fb83e9026600c404b81430b2e) (ReplayFast.packedGroup 4 0x6400180a7010a001401e8053000e009c0058069000202ec006801100fa004c03385f31b9a265c4d188fd10f6002403f8153005600d4187830d09be138415780d109c607b41ff81a9084100360298005000e002c05d800100d2009c001807d002600542f9899d12a2003c006800500a600c4011802f008a007c01b81d902a21b2c6c6400f800a014c003802700fa17cc009800b017600040018017001b02fc015400780a6001402e81ef000601f402a800d0be6189c003806721aa1cc40238000800f001c00e8002801b006c003c00500a607dc02a807d00ba07bc001808b00964302001c003010a003c00c40038032014c01e80050006002c0008027007601a403e85f300261ffc4cf896716d226844a4899711fa267468380230cb6001c033804d00b200d401585b709ba1384186830f007e0abc02e83ef00fe1b3c85e400780a600f4002800300160004013803b00d201f42f980130ffe267c4b38b69132e23f4011865b002207dc0268059006a158c642834909c21e3c09781310eda02f2001c01900a60014001800703de009400088b300f9001e00c800d000e1bbc2548033004100960648006801b006400281f7000e03240284003800a07bc00380c90005001e00c800500a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453679 : (runProg 6 (evenMask 217) (s2453679,get4 s2453679 0) p2453679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h96 h100 h107 h112 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2453679 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3180 u58 58) u61 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z889,Z3944,Z889,Z889⟩,Z1499,Z2345⟩,⟨⟨(R u71 Z302 71),Z3353,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,(R Z4022 u107 107),Z1032,Z1032⟩,(R u65 Z1679 65),(R Z2562 u58 58)⟩,⟨⟨(R Z522 u107 107),Z3611,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1216,(R Z4123 u107 107),Z1216,Z1216⟩,(R Z1904 u69 69),Z2700⟩,⟨⟨(R u7 Z694 7),Z3841,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1384,Z2124,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3233 u59 59) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,(R Z3964 u112 112),Z926,Z926⟩,(R u32 Z1535 32),(R Z2381 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3417,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4041,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1725,Z2600⟩,⟨⟨(R Z577 u108 108),Z3670,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1257 121),(R Z4141 u112 112),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1950 70),Z2739⟩,⟨⟨(R u71 Z732 71),Z3878,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,(R u44 Z2175 44),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3263 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z953,Z3982,Z953,Z953⟩,Z1572,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R u65 Z412 65),Z3505,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1103 70),Z4061,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1826 100),Z2642⟩,⟨⟨Z616,Z3756,Z616,Z616⟩,⟨Z1309,Z4161,Z1309,Z1309⟩,(R u71 Z1997 71),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z811 1),Z3905,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1451 u61 61),(R u44 Z2242 44),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3313 u96 96) u112 112),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z989,Z4002,Z989,Z989⟩,(R u32 Z1609 32),(R u57 Z2505 57)⟩,⟨⟨Z463,Z3550,Z463,Z463⟩,⟨(R u71 Z1146 71),(R Z4082 u112 112),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1869,(R u120 Z2678 120)⟩,⟨⟨(R u6 Z651 6),Z3794,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1365,(R u57 Z2074 57),Z2796⟩,⟨⟨Z854,Z3925,Z854,Z854⟩,(R Z1478 u125 125),Z2320,(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3184 u58 58),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z3948,Z896,Z896⟩,Z1513,Z2360⟩,⟨⟨(R u71 Z310 71),Z3376,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z4026,Z1039,Z1039⟩,(R u65 Z1685 65),(R Z2567 u58 58)⟩,⟨⟨Z527,Z3616,Z527,Z527⟩,⟨(R u57 Z1226 57),(R Z4127 u107 107),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1915 6),Z2707⟩,⟨⟨(R u7 Z701 7),Z3860,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1388 32),Z2135,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3243,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z933,Z3968,Z933,Z933⟩,(R u32 Z1539 32),Z2388⟩,⟨⟨(R u1 Z379 1),Z3441,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4046,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1733 100),(R Z2615 u59 59)⟩,⟨⟨Z584,Z3701,Z584,Z584⟩,⟨Z1263,(R Z4146 u112 112),Z1263,Z1263⟩,(R u7 Z1962 7),(R Z2748 u125 125)⟩,⟨⟨(R u32 Z755 32),Z3882,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1417,Z2183,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u32 Z3268 32),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z972,Z3986,Z972,Z972⟩,Z1578,Z2439⟩,⟨⟨Z431,Z3515,Z431,Z431⟩,⟨(R u7 Z1116 7),(R Z4067 u107 107),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1837 100),Z2646⟩,⟨⟨Z625,Z3762,Z625,Z625⟩,(R Z1319 u122 122),(R u71 Z2003 71),(R u120 Z2782 120)⟩,⟨⟨(R u65 Z826 65),Z3909,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1455,Z2283,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3320,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z4006,Z1001,Z1001⟩,(R u32 Z1613 32),(R u121 Z2523 121)⟩,⟨⟨Z472,Z3566,Z472,Z472⟩,⟨(R u71 Z1153 71),Z4087,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,Z2682⟩,⟨⟨(R u70 Z667 70),Z3810,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1371,(R u57 Z2081 57),Z2817⟩,⟨⟨Z863,Z3929,Z863,Z863⟩,(R u32 Z1482 32),(R Z2327 u125 125),(R (R Z3074 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3205 u122 122) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3952,Z902,Z902⟩,Z1525,Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3384,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z4031,Z1048,Z1048⟩,Z1701,Z2583⟩,⟨⟨(R u44 Z543 44),Z3625,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1234 57),(R Z4132 u112 112),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1935 70),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3864,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1392 32),Z2161,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3254,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z942,Z3974,Z942,Z942⟩,(R u32 Z1544 32),Z2396⟩,⟨⟨(R u65 Z396 65),Z3469,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4052,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,(R Z2620 u59 59)⟩,⟨⟨Z599,Z3719,Z599,Z599⟩,⟨Z1286,Z4151,Z1286,Z1286⟩,(R u7 Z1974 7),Z2753⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3886,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1424 u96 96),(R u44 Z2226 44),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3276,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z977,Z3994,Z977,Z977⟩,(R Z1583 u96 96),Z2488⟩,⟨⟨Z442,Z3522,Z442,Z442⟩,⟨(R u7 Z1124 7),Z4071,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R u100 Z1847 100) u108 108),Z2656⟩,⟨⟨Z633,Z3778,Z633,Z633⟩,(R Z1344 u59 59),(R (R Z2034 u36 36) u56 56),Z2786⟩,⟨⟨(R u65 Z834 65),Z3917,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1460,(R Z2299 u61 61),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3327,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z4012,Z1013,Z1013⟩,(R u1 Z1649 1),(R u121 Z2531 121)⟩,⟨⟨Z490,Z3574,Z490,Z490⟩,⟨Z1163,Z4114,Z1163,Z1163⟩,Z1886,(R u120 Z2686 120)⟩,⟨⟨(R u70 Z674 70),Z3823,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1375,(R u121 Z2098 121),Z2821⟩,⟨⟨Z873,Z3935,Z873,Z873⟩,Z1488,Z2331,(R (R Z3099 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3210 u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,(R Z3960 u107 107),Z916,Z916⟩,(R Z1530 u96 96),(R Z2377 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3390,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z4037,Z1057,Z1057⟩,(R u100 Z1720 100),(R Z2591 u122 122)⟩,⟨⟨Z561,Z3641,Z561,Z561⟩,⟨(R u121 Z1249 121),Z4137,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1944 70),Z2730⟩,⟨⟨(R u71 Z726 71),Z3874,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1403,(R (R Z2167 u108 108) u122 122),Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3258 u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z949,Z3978,Z949,Z949⟩,Z1552,Z2404⟩,⟨⟨(R u65 Z405 65),Z3491,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4056,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1775 100),Z2636⟩,⟨⟨Z609,Z3737,Z609,Z609⟩,⟨(R Z1294 u58 58),Z4156,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1988 71),Z2761⟩,⟨⟨(R u1 Z802 1),Z3901,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1429,(R u44 Z2233 44),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3291,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z983,Z3998,Z983,Z983⟩,(R u32 Z1589 32),(R u57 Z2497 57)⟩,⟨⟨Z454,Z3545,Z454,Z454⟩,⟨(R u7 Z1130 7),Z4076,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,(R u120 Z2674 120)⟩,⟨⟨(R u6 Z642 6),Z3786,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1348 u59 59),Z2064,(R u120 Z2791 120)⟩,⟨⟨Z845,Z3921,Z845,Z845⟩,Z1468,Z2304,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3335,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z4016,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1670 65),Z2545⟩,⟨⟨Z501,Z3591,Z501,Z501⟩,⟨(R u120 Z1193 120),Z4118,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1895,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z682,Z3835,Z682,Z682⟩,Z1379,(R Z2112 u107 107),(R u120 Z2833 120)⟩,⟨⟨Z880,Z3939,Z880,Z880⟩,(R u32 Z1493 32),Z2337,(R (R Z3104 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3181 u58 58) u61 61),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z892,Z3945,Z892,Z892⟩,Z1500,Z2346⟩,⟨⟨(R u71 Z303 71),Z3372,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z4023,Z1034,Z1034⟩,(R u65 Z1681 65),(R Z2563 u58 58)⟩,⟨⟨(R Z524 u107 107),Z3613,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u57 Z1220 57),(R (R Z4124 u107 107) u112 112),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1905,Z2703⟩,⟨⟨(R u7 Z695 7),Z3854,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1385,Z2126,(R u120 Z2838 120)⟩⟩,⟨⟨⟨Z35,(R (R Z3234 u59 59) u61 61),Z35,Z35⟩,⟨Z928,Z3965,Z928,Z928⟩,(R u32 Z1536 32),Z2382⟩,⟨⟨(R u1 Z370 1),Z3418,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4042,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1727,Z2606⟩,⟨⟨(R Z578 u108 108),Z3689,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1258 121),(R Z4142 u112 112),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1951 70),Z2742⟩,⟨⟨Z735,Z3879,Z735,Z735⟩,Z1411,(R u44 Z2177 44),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3264,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z955,Z3983,Z955,Z955⟩,Z1573,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z417,Z3509,Z417,Z417⟩,⟨Z1105,Z4062,Z1105,Z1105⟩,(R u100 Z1828 100),Z2643⟩,⟨⟨Z618,Z3757,Z618,Z618⟩,⟨Z1312,Z4165,Z1312,Z1312⟩,(R u71 Z1999 71),(R Z2777 u56 56)⟩,⟨⟨Z814,Z3906,Z814,Z814⟩,(R Z1452 u61 61),Z2276,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3317,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z4003,Z998,Z998⟩,(R u32 Z1610 32),(R u121 Z2516 121)⟩,⟨⟨Z466,Z3555,Z466,Z466⟩,⟨(R u71 Z1148 71),Z4083,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1874 u5 5),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u6 Z653 6),Z3801,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1366,(R u57 Z2076 57),Z2797⟩,⟨⟨Z856,Z3926,Z856,Z856⟩,(R Z1479 u125 125),(R Z2323 u125 125),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3198,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z3949,Z897,Z897⟩,Z1514,Z2361⟩,⟨⟨(R u71 Z311 71),Z3378,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4027,Z1041,Z1041⟩,Z1687,Z2570⟩,⟨⟨Z528,Z3617,Z528,Z528⟩,⟨(R u57 Z1229 57),(R Z4129 u107 107),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1923 6),Z2710⟩,⟨⟨(R u7 Z703 7),Z3861,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1389,(R Z2142 u58 58),Z2843⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3244,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z935,Z3969,Z935,Z935⟩,(R u32 Z1540 32),Z2390⟩,⟨⟨(R u1 Z383 1),Z3443,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z4047,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,(R Z2616 u59 59)⟩,⟨⟨Z587,Z3710,Z587,Z587⟩,⟨Z1269,Z4147,Z1269,Z1269⟩,(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨⟨(R u32 Z758 32),Z3883,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1421,Z2185,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3270,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z973,Z3987,Z973,Z973⟩,Z1579,(R u44 Z2442 44)⟩,⟨⟨Z433,Z3517,Z433,Z433⟩,⟨(R u7 Z1118 7),Z4068,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1838 100),Z2647⟩,⟨⟨(R Z627 u69 69),Z3763,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1320 u122 122),(R u71 Z2004 71),(R u120 Z2783 120)⟩,⟨⟨(R u65 Z828 65),Z3910,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1456,Z2285,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3321,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z4009,Z1002,Z1002⟩,Z1640,(R u121 Z2525 121)⟩,⟨⟨Z473,Z3568,Z473,Z473⟩,⟨(R u71 Z1155 71),Z4088,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,(R u100 Z2683 100)⟩,⟨⟨(R u70 Z668 70),Z3811,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1372,(R u57 Z2083 57),Z2818⟩,⟨⟨Z866,Z3930,Z866,Z866⟩,(R u32 Z1485 32),(R Z2328 u125 125),Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3206 u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z3957,Z905,Z905⟩,Z1526,Z2372⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3385,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4032,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,Z2586⟩,⟨⟨Z555,Z3632,Z555,Z555⟩,⟨(R u57 Z1235 57),Z4133,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1938 70),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3866,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1393 32),(R (R Z2164 u108 108) u122 122),Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3255,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z945,Z3975,Z945,Z945⟩,Z1547,Z2398⟩,⟨⟨(R u65 Z399 65),Z3472,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),(R Z4053 u107 107),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2624⟩,⟨⟨(R Z601 u5 5),Z3721,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1291 u58 58),Z4152,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1976 7),Z2758⟩,⟨⟨Z792,Z3895,Z792,Z792⟩,(R Z1426 u96 96),(R u44 Z2227 44),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u32 Z3277 32),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z978,(R Z3995 u107 107),Z978,Z978⟩,(R Z1584 u96 96),(R u57 Z2490 57)⟩,⟨⟨Z443,Z3524,Z443,Z443⟩,⟨(R u7 Z1126 7),Z4072,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R u100 Z1849 100) u108 108),Z2662⟩,⟨⟨(R u6 Z635 6),Z3780,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1345 u59 59),(R u100 Z2038 100),Z2787⟩,⟨⟨(R u65 Z835 65),Z3918,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1462,(R Z2300 u61 61),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3328,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1017,Z4013,Z1017,Z1017⟩,(R u1 Z1655 1),(R u121 Z2532 121)⟩,⟨⟨Z493,Z3575,Z493,Z493⟩,⟨(R u32 Z1168 32),(R Z4115 u112 112),(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1889,(R u100 Z2687 100)⟩,⟨⟨(R u70 Z676 70),Z3824,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1376 32),(R u121 Z2100 121),Z2823⟩,⟨⟨Z875,Z3936,Z875,Z875⟩,Z1490,Z2332,(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,Z3961,Z919,Z919⟩,(R Z1531 u96 96),(R Z2378 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3412,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),(R Z4038 u107 107),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1721 100),(R Z2592 u122 122)⟩,⟨⟨Z567,Z3645,Z567,Z567⟩,⟨(R u121 Z1251 121),Z4138,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1946 70),Z2733⟩,⟨⟨(R u71 Z727 71),Z3875,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1404,(R Z2168 u122 122),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3259 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z3979,Z950,Z950⟩,Z1553,Z2422⟩,⟨⟨(R u65 Z408 65),Z3495,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z4057,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1778 100),Z2637⟩,⟨⟨Z610,Z3739,Z610,Z610⟩,⟨(R Z1295 u58 58),Z4157,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1991 71),Z2762⟩,⟨⟨(R u1 Z804 1),Z3902,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1436,(R u44 Z2235 44),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z3292 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,(R Z3999 u112 112),Z985,Z985⟩,(R u32 Z1593 32),(R u57 Z2499 57)⟩,⟨⟨Z457,Z3546,Z457,Z457⟩,⟨(R u71 Z1139 71),Z4079,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1857,Z2675⟩,⟨⟨(R u6 Z647 6),Z3787,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1350,(R u57 Z2067 57),(R u120 Z2792 120)⟩,⟨⟨Z847,Z3922,Z847,Z847⟩,Z1471,Z2306,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3339,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z4017,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1673 65),Z2548⟩,⟨⟨Z503,Z3593,Z503,Z503⟩,⟨(R u120 Z1196 120),Z4120,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1900 u69 69),(R u120 Z2691 120)⟩,⟨⟨Z686,Z3837,Z686,Z686⟩,(R u32 Z1380 32),Z2117,(R u120 Z2834 120)⟩,⟨⟨Z882,Z3941,Z882,Z882⟩,(R u32 Z1494 32),Z2339,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3182 u61 61),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z894,Z3946,Z894,Z894⟩,Z1506,Z2348⟩,⟨⟨(R u71 Z308 71),Z3373,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,(R Z4024 u112 112),Z1035,Z1035⟩,(R u65 Z1682 65),(R Z2565 u58 58)⟩,⟨⟨(R Z525 u107 107),Z3614,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u57 Z1223 57),(R Z4125 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1909 6),Z2704⟩,⟨⟨(R u7 Z697 7),Z3858,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1386 32),(R u44 Z2128 44),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3236 u59 59),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z929,Z3966,Z929,Z929⟩,(R u32 Z1537 32),Z2383⟩,⟨⟨(R u1 Z373 1),Z3425,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4043,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1730 100),Z2607⟩,⟨⟨(R Z579 u108 108),Z3690,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1260 121),(R Z4144 u112 112),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1952,Z2745⟩,⟨⟨Z739,Z3880,Z739,Z739⟩,Z1415,(R u44 Z2179 44),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3265,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z962,Z3984,Z962,Z962⟩,Z1575,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z421,Z3510,Z421,Z421⟩,⟨Z1110,Z4063,Z1110,Z1110⟩,(R u100 Z1829 100),Z2644⟩,⟨⟨Z619,Z3758,Z619,Z619⟩,⟨(R Z1317 u122 122),Z4166,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2000 71),(R u120 Z2780 120)⟩,⟨⟨(R u65 Z821 65),Z3907,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1453 u61 61),Z2280,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3318,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z999,Z4004,Z999,Z999⟩,(R u32 Z1611 32),(R u121 Z2519 121)⟩,⟨⟨Z468,Z3563,Z468,Z468⟩,⟨(R u71 Z1150 71),Z4084,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1875 u5 5),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z661 70),Z3803,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1369,(R u57 Z2078 57),Z2804⟩,⟨⟨Z858,Z3927,Z858,Z858⟩,(R Z1480 u125 125),(R Z2325 u125 125),(R Z3050 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3199,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3950,Z898,Z898⟩,Z1516,Z2362⟩,⟨⟨(R u71 Z312 71),Z3380,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4029,Z1043,Z1043⟩,Z1693,Z2573⟩,⟨⟨(R u44 Z531 44),Z3619,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1231 57),(R Z4130 u107 107),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1924 6),Z2713⟩,⟨⟨(R u7 Z706 7),Z3862,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1390,Z2148,Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3246,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,Z3970,Z937,Z937⟩,(R u32 Z1541 32),Z2392⟩,⟨⟨(R u1 Z385 1),Z3445,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1079,Z4048,Z1079,Z1079⟩,Z1744,(R Z2618 u59 59)⟩,⟨⟨Z590,Z3716,Z590,Z590⟩,⟨Z1271,Z4148,Z1271,Z1271⟩,(R u7 Z1968 7),(R Z2751 u125 125)⟩,⟨⟨Z761,Z3884,Z761,Z761⟩,(R Z1422 u96 96),(R Z2196 u59 59),(R u120 Z2899 120)⟩⟩,⟨⟨⟨Z188,(R u32 Z3271 32),Z188,Z188⟩,⟨Z975,Z3988,Z975,Z975⟩,(R Z1581 u96 96),(R u44 Z2447 44)⟩,⟨⟨Z437,Z3519,Z437,Z437⟩,⟨(R u7 Z1120 7),(R Z4069 u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1841 100),Z2649⟩,⟨⟨(R Z628 u69 69),Z3775,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1321 u122 122),Z2005,Z2784⟩,⟨⟨(R u65 Z830 65),Z3911,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1457,Z2294,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3323,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z4010,Z1003,Z1003⟩,(R u1 Z1644 1),(R u121 Z2528 121)⟩,⟨⟨Z474,Z3570,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4089,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,(R u120 Z2684 120)⟩,⟨⟨(R u70 Z670 70),Z3816,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1373,Z2086,Z2819⟩,⟨⟨Z868,Z3933,Z868,Z868⟩,Z1486,Z2329,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3207 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3958,Z907,Z907⟩,(R Z1528 u96 96),Z2374⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3386,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4033,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1715 u36 36),(R Z2588 u122 122)⟩,⟨⟨Z556,Z3633,Z556,Z556⟩,⟨Z1237,Z4134,Z1237,Z1237⟩,(R u70 Z1940 70),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3868,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1394 32),(R Z2165 u108 108),Z2849⟩⟩,⟨⟨⟨Z88,Z3256,Z88,Z88⟩,⟨Z947,Z3976,Z947,Z947⟩,Z1549,Z2399⟩,⟨⟨(R u65 Z402 65),Z3481,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4054,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1768 u36 36),Z2632⟩,⟨⟨(R Z602 u5 5),Z3733,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1292 u58 58),Z4153,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1977 7),Z2759⟩,⟨⟨(R u1 Z795 1),Z3897,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1427 u96 96),(R u44 Z2229 44),(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u32 Z3280 32),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,(R Z3996 u107 107),Z979,Z979⟩,(R Z1585 u96 96),(R u57 Z2493 57)⟩,⟨⟨Z450,Z3525,Z450,Z450⟩,⟨(R u7 Z1127 7),Z4074,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R u100 Z1850 100) u108 108),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R u6 Z638 6),Z3783,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1346 u59 59),(R u120 (R u100 Z2043 100) 120),Z2788⟩,⟨⟨(R u65 Z837 65),(R Z3919 u107 107),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1465,(R Z2302 u61 61),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3331,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z4014,Z1019,Z1019⟩,(R u1 Z1659 1),Z2537⟩,⟨⟨Z495,Z3579,Z495,Z495⟩,⟨(R u32 Z1174 32),Z4116,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1890,Z2688⟩,⟨⟨(R u70 Z677 70),Z3830,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1377,(R u121 Z2107 121),Z2824⟩,⟨⟨Z876,Z3937,Z876,Z876⟩,Z1491,Z2333,(R (R Z3101 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3231,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z3962,Z921,Z921⟩,(R Z1533 u96 96),(R Z2379 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3413,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z4039,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1722 100),(R Z2593 u122 122)⟩,⟨⟨(R Z575 u108 108),Z3661,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1252 121),Z4139,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1947 70),Z2736⟩,⟨⟨(R u71 Z729 71),Z3876,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1405,(R (R Z2169 u108 108) u122 122),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3260 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3980,Z951,Z951⟩,Z1560,Z2424⟩,⟨⟨(R u65 Z409 65),Z3498,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1100 70),Z4058,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,Z2639⟩,⟨⟨Z612,Z3741,Z612,Z612⟩,⟨Z1300,Z4159,Z1300,Z1300⟩,(R u71 Z1993 71),Z2770⟩,⟨⟨(R u1 Z806 1),Z3903,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1440,(R u44 Z2236 44),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z3295 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,(R Z4000 u112 112),Z986,Z986⟩,(R u32 Z1596 32),(R u57 Z2502 57)⟩,⟨⟨Z459,Z3547,Z459,Z459⟩,⟨(R u71 Z1142 71),(R Z4080 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1860,(R u100 Z2676 100)⟩,⟨⟨(R u6 Z648 6),Z3789,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1354,(R u57 Z2070 57),(R u120 Z2793 120)⟩,⟨⟨Z849,(R Z3923 u112 112),Z849,Z849⟩,(R Z1476 u125 125),Z2311,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3341,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1028 u5 5),Z4018,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1675 65),Z2554⟩,⟨⟨Z506,Z3596,Z506,Z506⟩,⟨(R u120 Z1202 120),Z4121,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1901 u69 69),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u7 Z688 7),Z3839,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1381 32),(R u44 Z2121 44),(R u120 Z2835 120)⟩,⟨⟨Z884,Z3942,Z884,Z884⟩,(R u32 Z1496 32),Z2341,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3183 u58 58) u61 61),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z895,Z3947,Z895,Z895⟩,Z1512,Z2351⟩,⟨⟨(R u71 Z309 71),Z3375,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4025,Z1037,Z1037⟩,(R u65 Z1684 65),(R Z2566 u58 58)⟩,⟨⟨(R Z526 u107 107),Z3615,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u57 Z1225 57),(R Z4126 u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1912 6),Z2706⟩,⟨⟨(R u7 Z700 7),Z3859,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1387 32),(R u44 Z2130 44),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z931,Z3967,Z931,Z931⟩,(R u32 Z1538 32),Z2385⟩,⟨⟨(R u1 Z377 1),Z3427,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4045,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1731 100),Z2610⟩,⟨⟨Z580,Z3696,Z580,Z580⟩,⟨(R u121 Z1261 121),(R Z4145 u112 112),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1958,(R Z2747 u125 125)⟩,⟨⟨(R u32 Z749 32),Z3881,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1416,Z2181,(R u120 Z2893 120)⟩⟩,⟨⟨⟨Z141,Z3267,Z141,Z141⟩,⟨Z964,Z3985,Z964,Z964⟩,Z1576,(R u44 Z2436 44)⟩,⟨⟨Z424,Z3512,Z424,Z424⟩,⟨(R u7 Z1113 7),Z4066,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1832 100),Z2645⟩,⟨⟨Z622,Z3759,Z622,Z622⟩,⟨(R Z1318 u122 122),Z4167,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2002 71),(R u120 Z2781 120)⟩,⟨⟨(R u65 Z824 65),Z3908,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1454 u61 61),Z2281,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3319,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1000,Z4005,Z1000,Z1000⟩,(R u32 Z1612 32),(R u121 Z2522 121)⟩,⟨⟨Z469,Z3564,Z469,Z469⟩,⟨(R u71 Z1152 71),Z4085,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1876 u5 5),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z664 70),Z3806,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1370,(R u57 Z2080 57),Z2806⟩,⟨⟨Z860,Z3928,Z860,Z860⟩,Z1481,(R Z2326 u125 125),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3200,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z3951,Z900,Z900⟩,Z1517,Z2363⟩,⟨⟨(R u71 Z313 71),Z3382,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z4030,Z1045,Z1045⟩,Z1699,Z2579⟩,⟨⟨(R u44 Z534 44),Z3620,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1232 57),(R Z4131 u107 107),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1925 6),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3863,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1391,Z2150,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3247,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z939,Z3973,Z939,Z939⟩,(R u32 Z1543 32),Z2394⟩,⟨⟨(R u1 Z386 1),Z3446,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),Z4049,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,(R Z2619 u59 59)⟩,⟨⟨Z596,Z3718,Z596,Z596⟩,⟨Z1274,Z4150,Z1274,Z1274⟩,(R u7 Z1971 7),(R Z2752 u125 125)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3885,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1423 u96 96),(R u44 Z2224 44),(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u32 Z3274 32),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z976,Z3993,Z976,Z976⟩,(R Z1582 u96 96),Z2459⟩,⟨⟨Z440,Z3521,Z440,Z440⟩,⟨(R u7 Z1122 7),Z4070,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R u100 Z1846 100) u108 108),Z2651⟩,⟨⟨(R Z631 u69 69),Z3776,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1322,Z2011,Z2785⟩,⟨⟨(R u65 Z832 65),Z3912,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1459,(R Z2297 u61 61),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3325,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z4011,Z1004,Z1004⟩,(R u1 Z1647 1),(R u121 Z2529 121)⟩,⟨⟨Z484,Z3572,Z484,Z484⟩,⟨Z1158,(R Z4113 u107 107),Z1158,Z1158⟩,Z1884,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u70 Z673 70),Z3817,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1374,(R u121 Z2096 121),Z2820⟩,⟨⟨Z872,Z3934,Z872,Z872⟩,Z1487,Z2330,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3209 u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,(R Z3959 u107 107),Z913,Z913⟩,(R Z1529 u96 96),(R Z2376 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3388,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z4034,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1716 u36 36),(R Z2589 u122 122)⟩,⟨⟨Z559,Z3635,Z559,Z559⟩,⟨(R u121 Z1246 121),Z4135,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1941 70),Z2729⟩,⟨⟨(R u71 Z723 71),Z3873,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1395,(R (R Z2166 u108 108) u122 122),Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3257,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z948,Z3977,Z948,Z948⟩,Z1550,Z2401⟩,⟨⟨(R u65 Z403 65),Z3488,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),(R Z4055 u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1773 100),Z2633⟩,⟨⟨Z607,Z3735,Z607,Z607⟩,⟨(R Z1293 u58 58),Z4155,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1978 7),Z2760⟩,⟨⟨(R u1 Z798 1),Z3900,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1428,(R u44 Z2230 44),(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u32 Z3283 32),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z982,Z3997,Z982,Z982⟩,Z1586,(R u57 Z2496 57)⟩,⟨⟨Z451,Z3534,Z451,Z451⟩,⟨(R u7 Z1129 7),Z4075,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R u100 Z1851 100) u108 108),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R u6 Z641 6),Z3784,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1347 u59 59),(R u120 (R u100 Z2049 100) 120),(R u120 Z2790 120)⟩,⟨⟨Z840,(R Z3920 u107 107),Z840,Z840⟩,Z1466,Z2303,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3333,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1022,Z4015,Z1022,Z1022⟩,Z1661,Z2541⟩,⟨⟨Z496,Z3589,Z496,Z496⟩,⟨(R Z1186 u56 56),Z4117,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1892,(R u100 Z2689 100)⟩,⟨⟨(R u70 Z679 70),Z3833,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1378,(R u121 Z2109 121),(R Z2829 u56 56)⟩,⟨⟨Z878,Z3938,Z878,Z878⟩,(R u32 Z1492 32),Z2335,(R (R Z3102 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3232 u59 59) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,(R Z3963 u112 112),Z925,Z925⟩,Z1534,Z2380⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3415,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),(R Z4040 u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1724,Z2594⟩,⟨⟨(R Z576 u108 108),Z3663,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1255 121),(R Z4140 u112 112),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1949 70),Z2738⟩,⟨⟨(R u71 Z730 71),Z3877,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R u44 Z2174 44),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3261 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3981,Z952,Z952⟩,Z1571,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R u65 Z411 65),Z3501,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z4060,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1798 u107 107),Z2641⟩,⟨⟨Z613,Z3746,Z613,Z613⟩,⟨Z1307,Z4160,Z1307,Z1307⟩,(R u71 Z1994 71),Z2771⟩,⟨⟨(R u1 Z809 1),Z3904,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1450 u61 61),(R u44 Z2239 44),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z3301 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z988,Z4001,Z988,Z988⟩,(R u32 Z1608 32),(R u57 Z2503 57)⟩,⟨⟨Z460,Z3548,Z460,Z460⟩,⟨(R u71 Z1144 71),Z4081,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1866,Z2677⟩,⟨⟨(R u6 Z650 6),Z3793,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1357,(R u57 Z2072 57),(R u120 Z2794 120)⟩,⟨⟨Z850,(R Z3924 u112 112),Z850,Z850⟩,(R Z1477 u125 125),Z2317,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3351,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1031,Z4021,Z1031,Z1031⟩,(R u65 Z1676 65),Z2560⟩,⟨⟨Z512,Z3603,Z512,Z512⟩,⟨(R Z1210 u96 96),Z4122,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z1903 u69 69),(R u100 Z2693 100)⟩,⟨⟨(R u7 Z691 7),Z3840,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1382 32),Z2122,(R u120 Z2836 120)⟩,⟨⟨Z886,Z3943,Z886,Z886⟩,(R u32 Z1497 32),Z2343,(R (R Z3179 u58 58) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453679 ok2453679)
