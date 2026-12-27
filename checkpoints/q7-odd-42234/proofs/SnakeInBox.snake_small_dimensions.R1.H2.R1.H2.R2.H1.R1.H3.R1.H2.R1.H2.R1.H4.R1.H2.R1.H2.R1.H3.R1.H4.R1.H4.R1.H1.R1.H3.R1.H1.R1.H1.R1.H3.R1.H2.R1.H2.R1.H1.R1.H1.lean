import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2436754 : Store4 := (node (node (node (node (node (lf 286739) (lf 1351829) (lf 14765744330) (lf 123158724870216)) (node (lf 819742003801809042) (lf 69823350956091) (lf 1892455) (lf 819742003801809042)) (node (lf 53328528777241) (lf 47833655337027) (lf 1144045712428351662) (lf 53328528777241)) (node (lf 10994520702001000833058) (lf 15906513101) (lf 3178813) (lf 10994520702001000833058))) (node (node (lf 147339658756124) (lf 1515577) (lf 761885) (lf 139653010145376)) (node (lf 7969822190145161576584) (lf 106115691372703) (lf 57731273269289) (lf 7969822190145161576584)) (node (lf 6644097059) (lf 127008023109831) (lf 140754603065534) (lf 6644097059)) (node (lf 7315234859) (lf 13893198023) (lf 3309935) (lf 7315234859))) (node (node (lf 3422740499) (lf 12953526425) (lf 69825364451359) (lf 3422740499)) (node (lf 4093911069) (lf 35738221944865) (lf 130307900137643) (lf 4093911069)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 3227913) (lf 56628003282983)) (node (lf 3288719403) (lf 6107619411) (lf 105564391079976) (lf 3288719403))) (node (node (lf 30238650343447) (lf 1548349) (lf 843875) (lf 30238650343447)) (node (lf 6375612447) (lf 6644342851) (lf 1957999) (lf 6375612447)) (node (lf 819750800968704162) (lf 1053955576194228418) (lf 3277077) (lf 819750800968704162)) (node (lf 16040583343) (lf 51682885550102) (lf 105565599039546) (lf 16040583343)))) (node (node (node (lf 1335443) (lf 34638307680279) (lf 14698496154) (lf 119861129461846)) (node (lf 18143619768341) (lf 69823350956063) (lf 495452590436827174) (lf 18143619768341)) (node (lf 10625756950164884652056) (lf 56630687948871) (lf 6577340466) (lf 10625756950164884652056)) (node (lf 102815948431523) (lf 8707854109071898132676) (lf 3162439) (lf 102815948431523))) (node (node (lf 13691617436) (lf 3825655833) (lf 123160135155868) (lf 1917034)) (node (lf 10404368998033204142098) (lf 105015911309487) (lf 128108608430249) (lf 10404368998033204142098)) (node (lf 93469629776035) (lf 1646665) (lf 141304358772929) (lf 93469629776035)) (node (lf 7315234853) (lf 1513254010252525640) (lf 3219847) (lf 7315234853))) (node (node (lf 10403111059) (lf 1531963) (lf 105785658228184424664121374) (lf 10403111059)) (node (lf 6241624093) (lf 292766964886405152) (lf 129758144315562) (lf 6241624093)) (node (lf 56628540203047) (lf 12175256455500821782594) (lf 3244301) (lf 56628540203047)) (node (lf 4228243495) (lf 6241689621) (lf 126455112319016) (lf 4228243495))) (node (node (lf 10256632915856673923090) (lf 4362575917) (lf 7181492323) (lf 10256632915856673923090)) (node (lf 6375596055) (lf 13624729795) (lf 69826438324271) (lf 6375596055)) (node (lf 97318121824421) (lf 5436448837) (lf 3277083) (lf 97318121824421)) (node (lf 106114751783085) (lf 118761685827734) (lf 126456320278586) (lf 106114751783085)))) (node (node (node (lf 40134926082057) (lf 252231819058266134) (lf 761947) (lf 1753174)) (node (lf 84122774184073) (lf 69823216672815) (lf 130857454854310) (lf 84122774184073)) (node (lf 123708011454617) (lf 118210990497987) (lf 7248511036) (lf 123708011454617)) (node (lf 129204361715875) (lf 7449747535) (lf 3195211) (lf 129204361715875))) (node (node (lf 1695903) (lf 11511056563710617518104) (lf 69825498701915) (lf 1695903)) (node (lf 102815008776339) (lf 140200551866527) (lf 1925227) (lf 102815008776339)) (node (lf 1315075283132653602) (lf 128107132035271) (lf 3162371) (lf 1315075283132653602)) (node (lf 12684992683) (lf 123709085556937) (lf 105563317338136) (lf 12684992683))) (node (node (lf 1946361877) (lf 279256166205636634) (lf 53332622835744) (lf 1946361877)) (node (lf 14832345243) (lf 7121298999747529801888) (lf 7315742765) (lf 14832345243)) (node (lf 127004935774371) (lf 129206509478091) (lf 3162383) (lf 127004935774371)) (node (lf 11879702695) (lf 50583038361620) (lf 105565330604086) (lf 11879702695))) (node (node (lf 118207768879251) (lf 106115557187757) (lf 7181459491) (lf 118207768879251)) (node (lf 12819112095) (lf 5167980613) (lf 13503584176538449985582) (lf 12819112095)) (node (lf 97318121808009) (lf 7315497029) (lf 3227941) (lf 97318121808009)) (node (lf 105564995961004) (lf 119311441666201) (lf 109964048269376) (lf 105564995961004)))) (node (node (node (lf 11275534473) (lf 104465954168998) (lf 6510321693) (lf 139652607492186)) (node (lf 119307280490633) (lf 106115691405487) (lf 1908841) (lf 119307280490633)) (node (lf 2617548835) (lf 127008023060679) (lf 8523726910) (lf 2617548835)) (node (lf 1053937981860438178) (lf 7449731143) (lf 3342673) (lf 1053937981860438178))) (node (node (lf 1543675923) (lf 106115288719529) (lf 69825498701903) (lf 1543675923)) (node (lf 837756402579759250) (lf 9371810785588483047582) (lf 495455339820105770) (lf 837756402579759250)) (node (lf 94569275629730) (lf 128107668971721) (lf 3227907) (lf 94569275629730)) (node (lf 15906218149) (lf 712787) (lf 1245208) (lf 15906218149))) (node (node (lf 10537312403) (lf 104466222637226) (lf 1013430876934635680) (lf 10537312403)) (node (lf 1302559) (lf 9445602263833815416992) (lf 892973) (lf 1302559)) (node (lf 100617059360931) (lf 120410416439491) (lf 3293455) (lf 100617059360931)) (node (lf 12819226795) (lf 47834326425623) (lf 126456051843126) (lf 12819226795))) (node (node (lf 100615985488019) (lf 12953559213) (lf 59380608024644) (lf 100615985488019)) (node (lf 1318945) (lf 112713432342723) (lf 140203773485263) (lf 1318945)) (node (lf 8560118005452542083208) (lf 14832738507) (lf 3309873) (lf 8560118005452542083208)) (node (lf 3959840803) (lf 423388948615282762) (lf 128655746220096) (lf 3959840803))))) (node (node (node (node (lf 548883) (lf 103366442385556) (lf 120960977551514) (lf 128656283091016)) (node (lf 963857191877664914) (lf 35738356211743) (lf 495453140528414790) (lf 963857191877664914)) (node (lf 53330676293661) (lf 56629748359235) (lf 811091) (lf 53330676293661)) (node (lf 10994736874783114616866) (lf 14832738501) (lf 3277117) (lf 10994736874783114616866))) (node (node (lf 1417373) (lf 35737953558569) (lf 123709890977997) (lf 128658296356966)) (node (lf 7969822190145161560200) (lf 140200686117047) (lf 860233) (lf 7969822190145161560200)) (node (lf 11208532131) (lf 963883583378350274) (lf 17181958334) (lf 11208532131)) (node (lf 4094042157) (lf 16040714443) (lf 3342703) (lf 4094042157))) (node (node (lf 5570224147) (lf 12416524441) (lf 69825364418639) (lf 5570224147)) (node (lf 6241394717) (lf 292768064666533936) (lf 130857723322570) (lf 6241394717)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 3293449) (lf 56628540153895)) (node (lf 3288719399) (lf 5839151171) (lf 117659019165736) (lf 3288719399))) (node (node (lf 47832447000599) (lf 4362575931) (lf 876643) (lf 47832447000599)) (node (lf 2080595991) (lf 3615931174303144902723) (lf 69826438324327) (lf 2080595991)) (node (lf 1035923583082487970) (lf 1053962173398221003) (lf 3162391) (lf 1035923583082487970)) (node (lf 35737416622121) (lf 119311441649815) (lf 109963645616186) (lf 35737416622121)))) (node (node (node (lf 1597587) (lf 30239992635415) (lf 1810525) (lf 123159664394326)) (node (lf 252219172996694036) (lf 69823216705591) (lf 131407277777095) (lf 252219172996694036)) (node (lf 106113677910169) (lf 12027664488512367419458) (lf 884828) (lf 106113677910169)) (node (lf 129204227498147) (lf 1695823) (lf 3227975) (lf 129204227498147))) (node (node (lf 647199) (lf 4362543145) (lf 121510666272924) (lf 139653681234026)) (node (lf 120407194837147) (lf 105015911309471) (lf 15638249672) (lf 120407194837147)) (node (lf 1351717) (lf 468414498119122952) (lf 17249059040) (lf 1351717)) (node (lf 7315365933) (lf 1513262256791076940) (lf 92369177608216) (lf 7315365933))) (node (node (lf 84672462880915) (lf 34638710399003) (lf 1843297) (lf 84672462880915)) (node (lf 10805813403) (lf 106115691323553) (lf 130857655943338) (lf 10805813403)) (node (lf 10847144907794660253730) (lf 12175328513094859710530) (lf 3260685) (lf 10847144907794660253730)) (node (lf 7449468967) (lf 6174687300) (lf 1376296) (lf 7449468967))) (node (node (lf 10256777031044749778962) (lf 4362575901) (lf 6913024067) (lf 10256777031044749778962)) (node (lf 6375858207) (lf 111063963566275) (lf 69826438291535) (lf 6375858207)) (node (lf 128104447402149) (lf 6241787981) (lf 3211553) (lf 128104447402149)) (node (lf 106114751783081) (lf 14430027926) (lf 128655343566906) (lf 106114751783081)))) (node (node (node (lf 145138219417609) (lf 279253966913847318) (lf 6241869853) (lf 139652339056726)) (node (lf 119307280507029) (lf 69823216672799) (lf 1071984270166769830) (lf 119307280507029)) (node (lf 864779649745649816) (lf 127007083520195) (lf 2089087) (lf 864779649745649816)) (node (lf 129205167055019) (lf 6375989323) (lf 3342667) (lf 129205167055019))) (node (node (lf 1695919) (lf 12953526455) (lf 53332690001999) (lf 1695919)) (node (lf 120407194820755) (lf 140200551833775) (lf 59930565173291) (lf 120407194820755)) (node (lf 11342749859) (lf 128107668906183) (lf 3187075) (lf 11342749859)) (node (lf 15906218155) (lf 114912791199944) (lf 117657945423896) (lf 15906218155))) (node (node (lf 1243008891927830546) (lf 279256166205571098) (lf 53332488618016) (lf 1243008891927830546)) (node (lf 14832345237) (lf 9445602264933595545776) (lf 7315742797) (lf 14832345237)) (node (lf 100617059377319) (lf 120410282221763) (lf 3211535) (lf 100617059377319)) (node (lf 12819243183) (lf 6174572564) (lf 109963377180726) (lf 12819243183))) (node (node (lf 100615985504407) (lf 106115557187741) (lf 7315677253) (lf 100615985504407)) (node (lf 10671579287) (lf 5167980613) (lf 140203773485287) (lf 10671579287)) (node (lf 128104984289445) (lf 7315628109) (lf 3227943) (lf 128104984289445)) (node (lf 3959873587) (lf 123709622395033) (lf 117660629778496) (lf 3959873587)))) (node (node (node (lf 13423018121) (lf 104465954168982) (lf 6510321741) (lf 126458870415456)) (node (lf 6789122479188201341064) (lf 106115691405471) (lf 860263) (lf 6789122479188201341064)) (node (lf 2885984291) (lf 118211393151171) (lf 8523595838) (lf 2885984291)) (node (lf 1417261) (lf 7449862223) (lf 3318163) (lf 1417261))) (node (node (lf 1812111379) (lf 106115288719513) (lf 69825498701855) (lf 1812111379)) (node (lf 981871590655615122) (lf 9371806279240076607646) (lf 486447590205374506) (lf 981871590655615122)) (node (lf 1368103) (lf 8560262142083443769540) (lf 3350935) (lf 1368103)) (node (lf 15906349229) (lf 745555) (lf 139648178307096) (lf 15906349229))) (node (node (lf 10537345173) (lf 104466222637210) (lf 1153045214430691488) (lf 10537345173)) (node (lf 2214846491) (lf 4765294659) (lf 15906717900) (lf 2214846491)) (node (lf 127005338427555) (lf 129206509461699) (lf 3326223) (lf 127005338427555)) (node (lf 16040452267) (lf 51682885648454) (lf 128655075131446) (lf 16040452267))) (node (node (lf 118208171532435) (lf 12953559197) (lf 59380608024612) (lf 118208171532435)) (node (lf 35736342749209) (lf 13691822274) (lf 140203773485231) (lf 35736342749209)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 3309875) (lf 8560118009301034123400)) (node (lf 3959840787) (lf 423388948615282714) (lf 1572928) (lf 3959840787))))) (node (node (node (node (lf 548899) (lf 1499191) (lf 14765744282) (lf 1638472)) (node (lf 963870386419851410) (lf 69823350956087) (lf 495453140528414758) (lf 963870386419851410)) (node (lf 53330676293657) (lf 56630687899719) (lf 811059) (lf 53330676293657)) (node (lf 102816082665643) (lf 15906480325) (lf 3309887) (lf 102816082665643))) (node (node (lf 1679517) (lf 4362543159) (lf 123709890977949) (lf 1884262)) (node (lf 1269787) (lf 140200686117039) (lf 860201) (lf 1269787)) (node (lf 11476967587) (lf 1035941177416278210) (lf 140754603065534) (lf 11476967587)) (node (lf 7315267629) (lf 16040714439) (lf 3252619) (lf 7315267629))) (node (node (lf 10134659219) (lf 106115288604825) (lf 69825364418591) (lf 10134659219)) (node (lf 4093878293) (lf 292768064666533920) (lf 130857723322538) (lf 4093878293)) (node (lf 56628003266595) (lf 8560262142083443753096) (lf 3178765) (lf 56628003266595)) (node (lf 4228259887) (lf 6107586627) (lf 119858042454056) (lf 4228259887))) (node (node (lf 47832446984211) (lf 4094124077) (lf 811075) (lf 47832446984211)) (node (lf 6375596059) (lf 13356277955) (lf 61030076833839) (lf 6375596059)) (node (lf 1035927981531652258) (lf 5167996997) (lf 3227927) (lf 1035927981531652258)) (node (lf 1369121227842879528) (lf 14497276102) (lf 117660227125306) (lf 1369121227842879528)))) (node (node (node (lf 1597603) (lf 279253966913945638) (lf 6510321755) (lf 126458199326806)) (node (lf 252219172996694024) (lf 69823216705583) (lf 131407143297191) (lf 252219172996694024)) (node (lf 106113677893785) (lf 12027736546106405347394) (lf 884796) (lf 106113677893785)) (node (lf 129205167038635) (lf 5436465223) (lf 3342663) (lf 129205167038635))) (node (node (lf 148439304618014) (lf 4362543129) (lf 123160135041180) (lf 2080894)) (node (lf 120407060603027) (lf 140200551866551) (lf 15638249640) (lf 120407060603027)) (node (lf 2751766563) (lf 468418346611163144) (lf 17249059008) (lf 2751766563)) (node (lf 11879686315) (lf 114912858317001) (lf 100065759117336) (lf 11879686315))) (node (node (lf 1220629) (lf 33539064487963) (lf 53332622934096) (lf 1220629)) (node (lf 10537361557) (lf 141300197744817) (lf 1941613) (lf 10537361557)) (node (lf 96218610196643) (lf 12175328519692063703115) (lf 3293453) (lf 96218610196643)) (node (lf 7449600047) (lf 6174687252) (lf 139649252048936) (lf 7449600047))) (node (node (lf 87421443301523) (lf 11658630518499585654812) (lf 6913024035) (lf 87421443301523)) (node (lf 10805829787) (lf 1613893) (lf 69826438291503) (lf 10805829787)) (node (lf 128104984289447) (lf 7315529805) (lf 3277089) (lf 128104984289447)) (node (lf 106114751766697) (lf 123709622509769) (lf 1523770) (lf 106114751766697)))) (node (node (node (lf 145140367032329) (lf 279253416822489110) (lf 6510321741) (lf 123159932829786)) (node (lf 88520954929289) (lf 96111964126363120197550110) (lf 127558852591782) (lf 88520954929289)) (node (lf 1008894837821505688) (lf 118211393167559) (lf 69826438225983) (lf 1008894837821505688)) (node (lf 129205167022243) (lf 7449731147) (lf 3178833) (lf 129205167022243))) (node (node (lf 13825851550) (lf 12416639145) (lf 69825498701911) (lf 13825851550)) (node (lf 120409073901723) (lf 140200551833759) (lf 61030076801067) (lf 120409073901723)) (node (lf 11611185315) (lf 128107132035269) (lf 3195139) (lf 11611185315)) (node (lf 11879686309) (lf 123159329751244) (lf 123155503644696) (lf 11879686309))) (node (node (lf 86321931657363) (lf 279255615845777434) (lf 141302345474265) (lf 86321931657363)) (node (lf 14832607389) (lf 9445602264933595545760) (lf 7315742765) (lf 14832607389)) (node (lf 127005338443943) (lf 129206375243971) (lf 3244303) (lf 127005338443943)) (node (lf 16040468655) (lf 1761367) (lf 117659958689846) (lf 16040468655))) (node (node (lf 118208171548823) (lf 12685107373) (lf 6644342821) (lf 118208171548823)) (node (lf 12819095707) (lf 598085) (lf 131407411994831) (lf 12819095707)) (node (lf 6789194545579406164104) (lf 14027432139) (lf 3260715) (lf 6789194545579406164104)) (node (lf 3691405347) (lf 123159866572952) (lf 123158187999296) (lf 3691405347)))) (node (node (node (lf 13423149193) (lf 101167352037526) (lf 6510321693) (lf 128657893703776)) (node (lf 7969822190145161576596) (lf 140200686117051) (lf 7047274537) (lf 7969822190145161576596)) (node (lf 3422855203) (lf 127007486173379) (lf 141304358887615) (lf 3422855203)) (node (lf 3288703019) (lf 14027448523) (lf 3342687) (lf 3288703019))) (node (node (lf 3422724115) (lf 101717107875993) (lf 69825364451415) (lf 3422724115)) (node (lf 1286173) (lf 1581121) (lf 131407546245323) (lf 1286173)) (node (lf 30239321546787) (lf 7969930299079227113608) (lf 3178761) (lf 30239321546787)) (node (lf 8707709976289488486564) (lf 680003) (lf 100066832859176) (lf 8707709976289488486564))) (node (node (lf 85772108734610) (lf 103366643761306) (lf 1153045214430625952) (lf 85772108734610)) (node (lf 2214846487) (lf 5033730115) (lf 15906717868) (lf 2214846487)) (node (lf 127005875298467) (lf 129207314800843) (lf 3178773) (lf 127005875298467)) (node (lf 12819226791) (lf 51682885648406) (lf 1490998) (lf 12819226791))) (node (node (lf 118209782145171) (lf 1564735) (lf 57181181870116) (lf 118209782145171)) (node (lf 53328528793625) (lf 13691846853) (lf 140203773452495) (lf 53328528793625)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 3211577) (lf 8560118009301034107016)) (node (lf 11289668611578869858322) (lf 414381199000682522) (lf 139650862661696) (lf 11289668611578869858322))))) (node (node (node (node (lf 141841429446674) (lf 34638441930775) (lf 120960977551514) (lf 139651399532616)) (node (lf 1253401) (lf 69823350956079) (lf 468430992672604198) (lf 1253401)) (node (lf 10625612834976808796184) (lf 56630687883331) (lf 679987) (lf 10625612834976808796184)) (node (lf 129204361732267) (lf 15906611405) (lf 3350935) (lf 129204361732267))) (node (node (lf 1679533) (lf 3825655849) (lf 123160135155916) (lf 139653412798566)) (node (lf 10404224882845128286226) (lf 140200686117023) (lf 7047028777) (lf 10404224882845128286226)) (node (lf 11476983971) (lf 1035945575865442498) (lf 17114710206) (lf 11476983971)) (node (lf 4094009381) (lf 1071971074416656582) (lf 3187075) (lf 4094009381))) (node (node (lf 10403094675) (lf 864792845495894168) (lf 105784551419033653416149022) (lf 10403094675)) (node (lf 6241361941) (lf 292768064398032928) (lf 1071986469458493610) (lf 6241361941)) (node (lf 56628540137507) (lf 1663051) (lf 3195149) (lf 56628540137507)) (node (lf 7449485359) (lf 6241804357) (lf 123156577386536) (lf 7449485359))) (node (node (lf 47832447049751) (lf 4094124061) (lf 811043) (lf 47832447049751)) (node (lf 4228112407) (lf 13624713411) (lf 69826438324303) (lf 4228112407)) (node (lf 1384489) (lf 7315497035) (lf 3195163) (lf 1384489)) (node (lf 97318524526761) (lf 14497276054) (lf 123157785346106) (lf 97318524526761)))) (node (node (node (lf 13020446866) (lf 279253966913945622) (lf 6510321755) (lf 128657222615126)) (node (lf 88520954929301) (lf 69823216705567) (lf 130857454854342) (lf 88520954929301)) (node (lf 123705863938201) (lf 113812943986883) (lf 753724) (lf 123705863938201)) (node (lf 102816082649251) (lf 6376005711) (lf 3162443) (lf 102816082649251))) (node (node (lf 1433759) (lf 3825541145) (lf 53332690034775) (lf 1433759)) (node (lf 120409073885339) (lf 140200551866543) (lf 15638003880) (lf 120409073885339)) (node (lf 3020234789) (lf 468418346611146760) (lf 17248813248) (lf 3020234789)) (node (lf 11611234469) (lf 123709085573321) (lf 102264782405656) (lf 11611234469))) (node (node (lf 1677893651) (lf 279256166205636650) (lf 53332622934048) (lf 1677893651)) (node (lf 12684861595) (lf 141300197630113) (lf 893035) (lf 12684861595)) (node (lf 100616656707747) (lf 120410416455883) (lf 3326221) (lf 100616656707747)) (node (lf 11879702699) (lf 5503483924) (lf 102266795671606) (lf 11879702699))) (node (node (lf 100615582834835) (lf 12953559227) (lf 7181459523) (lf 100615582834835)) (node (lf 10805829783) (lf 565315) (lf 13503516619794991923246) (lf 10805829783)) (node (lf 128104447402121) (lf 6241755205) (lf 3293473) (lf 128104447402121)) (node (lf 97318457409704) (lf 123709622509721) (lf 139650460008506) (lf 97318457409704)))) (node (node (node (lf 110512261243017) (lf 105015642742935) (lf 794717) (lf 1785946)) (node (lf 119307817394327) (lf 106115691405495) (lf 130857387475110) (lf 119307817394327)) (node (lf 1335331) (lf 127007486189767) (lf 8523726942) (lf 1335331)) (node (lf 837765199746654370) (lf 6375989319) (lf 3211601) (lf 837765199746654370))) (node (node (lf 1204243) (lf 12416639129) (lf 53332690001951) (lf 1204243)) (node (lf 120409073868947) (lf 9371810785588751483038) (lf 495455339820105802) (lf 120409073868947)) (node (lf 11611218085) (lf 128107668906181) (lf 3219847) (lf 11611218085)) (node (lf 15906250925) (lf 123159329751240) (lf 128653061865496) (lf 15906250925))) (node (node (lf 10268876947) (lf 105015911211163) (lf 1153045214430691536) (lf 10268876947)) (node (lf 8117414157133615939732) (lf 9445602264933595480224) (lf 893005) (lf 8117414157133615939732)) (node (lf 127005875314855) (lf 129207314784459) (lf 3260687) (lf 127005875314855)) (node (lf 11745452199) (lf 52232641470487) (lf 123157516910646) (lf 11745452199))) (node (node (lf 118209782161559) (lf 12685107357) (lf 7315726405) (lf 118209782161559)) (node (lf 12819095703) (lf 630853) (lf 131407411994799) (lf 12819095703)) (node (lf 8560118009301034123428) (lf 13758980293) (lf 3309867) (lf 8560118009301034123428)) (node (lf 3691405331) (lf 1794139) (lf 126456722931776) (lf 3691405331)))) (node (node (node (lf 630813) (lf 104465886920854) (lf 761933) (lf 1835104)) (node (lf 7969822186296669536392) (lf 106115691372719) (lf 7047274569) (lf 7969822186296669536392)) (node (lf 2886000675) (lf 127008023044291) (lf 17181958382) (lf 2886000675)) (node (lf 4094009387) (lf 16040730831) (lf 3285391) (lf 4094009387))) (node (node (lf 1812127763) (lf 12953526441) (lf 69825364451407) (lf 1812127763)) (node (lf 4093878299) (lf 35738356260897) (lf 131407546245291) (lf 4093878299)) (node (lf 56627600613411) (lf 8560226109437932765320) (lf 3211529) (lf 56627600613411)) (node (lf 1433647) (lf 679955) (lf 102265856147496) (lf 1433647))) (node (node (lf 1237015) (lf 104466155389082) (lf 1153045214162190496) (lf 1237015)) (node (lf 4228128799) (lf 5570601027) (lf 15906472108) (lf 4228128799)) (node (lf 127005875364007) (lf 129207314768067) (lf 3227925) (lf 127005875364007)) (node (lf 16040452263) (lf 47834259308566) (lf 139650191573046) (lf 16040452263))) (node (node (lf 118209782210711) (lf 35738356244535) (lf 59380607778852) (lf 118209782210711)) (node (lf 53330676293663) (lf 1630279) (lf 140203773452463) (lf 53330676293663)) (node (lf 1400875) (lf 14832771277) (lf 3309881) (lf 1400875)) (node (lf 1548453) (lf 121510733373595) (lf 119860189937736) (lf 1548453))))))
set_option maxRecDepth 524288 in
private def p2436754 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe543cfc2dd06911e7603383dc8b0714e42c1826c8f3709bc12c41d583aa07ba384c28f0e111e6606480c50d851e5e1f883e68f2b0a4438685188f27064c2624791850a0832239c4730a1511d623a83ce88e7142423983ca82030404229478f85ee0bbc320451189b209a42884635860e0c2431a478d85ca0c9a0d8c25b0362097a3c5c20f0f020a0c2a84789880a1e1e20480d506f200a23c1c5370f051e1607980808f070e5c07586328f03083c0e4821086030f0c18083de8eff10fc348477d887e145a3bdc3bb07f51de618683de8ab71de431944478ab6111a3bcc7590a111dde17483a106451dd639f85fa8ee70fb431b47718906140c1ed476f883a1db6133850e8ed70994286476988da04fc24245418a8215223b3c3bb07951d9601c806a8ec70ee41ed469d82761a723b0c01106551146083854b0ad90dae228836b089d1d7e0af84968ebb05fc26241a184ca14340d0824e8e7713642b744b583e61cea129c51b051a0a3c287850b089a1d1c132836d0a8d02a6127825303f602a223ec263020a0b12071c0e3007e02a21f0c461093a11f2034c3e107b6010c03443918a6e18cc21c87470722106c3998450830712d40c14675888619d23a3c4390e8d1d6e17a832a8eb3119c23285348eaf0ef41df85348eab049c0cb47538772184a3a8c5fd04fe177a3a7c74d07d519e61f886788e9b0c8401a474b814a1012170c2e10a111d26107870d0e6a01aa3a3c39108991d1617a847e8aeb02a42ba81828e8713a428c4741877a0efc29844a7894e197239fc2810a350f161e285088e7b01dc10d473b8516083a364c6c90bb91ce6147828d0a8d1cde23185088e6b157c2aa4733820e14e42b6473185ee0f2a397c72f0e62185421e860a8e6310c421a86088e5f1884309842f0c311cb60f9820c8e570654067472983b6077c094472782b6125a366c281051617422d4c5a9099e18aa2d4c5a50c55169e37184cf08f1169623184788b3f133c314459b8516146a2c8c5cd0c4e1b342ef448780fa086a1ecc4610286142424383d90421161e261857109bd15ee1af82ea8ae3130c0d984ca8adf04bc32d40218b0e0082016c59b005915962cd856e8a87166c2a1454b8b3e152a29cc59f0a71001e2d280068ac716942b8455f8b4a15922acc5a50abd15062d285408aaf16a42c8454f8b4e158a0fec57b03f900b62ac802c8a97155c01640218a9e00822a4c549004114e62a58020800f14e400346ed88c21bb2375c23b0dd50666099813703311c9628281f5026211ea391c01701411c861ae84c88e3f0eb419e471d8642125a38dc35d09851c6608682d88e2f0c641f5471587da0f92389c01701451c4605a825a8e1f063412c45518aa200b2386c1cd03960832385c2930e1310ec28d454d8042166c2a647078a0611e229ac535000d1c1602f82ff07d11c0e0c982588e03005c04d46ff828e11b424246fd832a096237dc0ed01960452321c2610a190d6e1ad82ea819f097c12c80cf0c85137626684c489b7136c01384dc8b13169c2c446f982ae086237bc1570d5d1bd60f9828b04a11bce18283e08dbb107436e850e8de30a4c377c4450a351bb624d84868dd70a84374c07304351b9e2f582630bf117fe17a85fe8dcb0ad429146e388c2118c31145518b4e1542370c5270a3e0a7429746df89e6147a36ec0c1089d1a7e270869e8d83002c02486c08db7091416846d98092096a36bc4e10a311b5614085188ca3083c328820c8aab155401646d3860a0f7a368c4710a111b3e1e086c88d9b118435d42bf857e113a365c3b907b91b2603183dc8d8f017c1ee46c587720f2a361c3b907991b061b084088d7f138c24142f385e611e235ec4cf0a191aee0a184868d730ef41df86408d6f07cc28445358b5214d235ac1030a8f151c01645458a8a00822c7c4170a1514ce251858e8a6314cc29846b3899e142a2d0c4cd0a15163e17a847889df00b427785590b3616821bbc5a70b1d0b9e173837705f51ac60ab817a8d5f08e410c46ad87060bea355c2a30a451aa6122811101411a9e18b848e8d4b05340bc46a3829e0872350c31507d11a7e09d84968d3b0bfc24b469b85161a1234cc1c7058d1a5e02f83e68d2b0a1428c4693850a146a1c8c38f0721156e2ce853b805a14ec2ad469189d6145a347c2a30cd11a3623084828d1711842434689852e086a343c15709211a1621a851a8d0713f428f46818632123a33fc4ed0a3119f60ee80348cf710e422883918722145a33cc31907d119de28d839b0a31159e2d485668ceb0f6c1cc85168ce710f428d467184c6143a337c35d081119b60ab821c8cd70a7431d46698466086a333c40f0a1d15ce2d285728ccb0c241ed839b0905198e18c84948b1716942c5466188d2142232fc52907da117a2bac5690b3e15d232ec2f508f9196e230847a8cb30eec2844655874a195232bc195099512de23184cf096d19560f080348ca70e8c200465180ce0194327c147029218d631a80068c9b02dc202464b80c6083a324c2f50795191e0a1820c8c8b0abc12f4643898a132c0dd837b0051154e0ee81288a8f154c29bc0210a6e151a298c531000d190600380210a62169c2a2463f890e186a31ec35d080118ee137825a8c730a2c28c463786320f9231ac02d0a6a16a42a946338aa600b2318c5d1045616f2317c49b0c49) (q (ReplayFast.packedGroup 6 0x222409848ff8bf609fc2ee4045808a003a47ec4170c35076e26181db099123ee2fd873f0bd923e62ee859b0bd923de2f4859b0bb123d628b862c830f061c00788f3829a04a2478c02f0a0123be0c384c4816702cc00748ed89c6145a475c52d08ba03b408948e98bc20a142e746478516191a473c191098923860a188ac91ab0b9c26141598432003c0ac8034916b0e0c20044e38c4a138c314433783b2074c0de42e5916a0e0c17e833711c20b9420582ed07ca2352472c18d0991238e1f286550a3d238635688b491bf230c0c684c509920d7428048dd831a06f205cc00b06be02e246dc4250051235e01888d691b3078428f445f8a52117a390c18b0e4200d246bc033057523563628610817302e420448d38b3e142a05cc0d101ea02e212bc257080d234631e8034919f098c2fd48cd80921e1446080a29197167c2864335866a0df417e48c9826a06f2463c18f0251231631287dd0c51230e0f081d90989230606680b8917f0ee430847ad85461eb2306c61b086a183245ec62d0c2210d430f48b98c22187c21a88b89177105c30f48b98a3618b245bc50b082e17d245ac2e7080122ce0d5854690c3154c43048b183ba0ae2457c0f300920212456c49b102d22ae17c833f11530dd417548578266215a453c1fb0a112296279852680f701ec1f548a389e61a02450c1370405227e15a8526913b085c24b489b856a00d244cc1eb02e9124e27e8492912f0414310489585420a7c3a64893863e125a448c2390cd9223e14b825a911b0a8414f8034911713dc27a80349113158c2a4419786be065a443c2350df1221611a866c8e9f057c3a747bf8a5e148a3a5c67104a2102c3a5432f86561efc19747ad8a5e147a375c1d103dd1a1627487ac857f10d420b850f057e1a121fec3f3104a01dc39e86eb0d4219f213dc41107f909e613d82790051220e2028401015e0d5c0144881910216c411285ac910308b411485d0903f055c40f4191832200d2139c27304e200a2400c5190cee13ba3c8c1ab1001088e11181f5027a1e4243fc25710d1172624d84a50b9121f60d5858290f70ef41df864e90f3096412d818d015e00a2249c317092521de230849b08f11ffe23187fe90eb18b414285fa837706ec0dc820290e70f941f583f1010120b610e8495105a1242438c3a310df10241f5840110db0344425486b855e09640ed8526832f132426181db032d21a60ec81968cc712a433148678016020a432c4ff0a4d212e079884a90c713344294861815e097242fc0770d411e8e00b817488bf044422f40e587fa0fe407287a28cb307cc32c46c78d8e087a42ec4630a65216e03d800e851b0a3433f4215851607cc10a46af82a61aba42cc4cf0b1d215e0a8817890ab01ec059804a90a7104428543958a36145c1fc81cd072a13ba428c37906c1213e204840101a202e2426c0230859212e02480b89093148c416851e908f105c2088614908b2104204840101a2210e1bf842c90830e741ba83b4907f0b9c204840101a20e0c216483d82a6086241dc4610f9d20e61598520906f13e428f452189f6148241ac31507c920ce193883186820d0c1be82fa905f1334261859e905b03dc32a482b802e05f234fc1df00690f6624e83d88b4f07cc34f44298962169a213c427004a10a23f6c5050fd91afe23486be8e77127439d482989e6125a3aac1d70ea920561d088148f0b01243c246a78d4e00d23f1c0490fc5209e145872c8d6b03fc35a482580ee08dc10e482388721a42410c12502710b260ca84c483cb053c10c41c5858a0b240e281e48e0f1c1c1e5411988ce046423d481f85461aba0e4c4ed0a32072440b481d86e60db422941a38346079240dc43b10330a2428d481788c2121240ac2e90649204e06182c49023146c07383dc901f09ac210850e834b09a428681a505910bc620f82f1079520361128212901714ec2ce844890130a1c33f480784c61432402c35f08010d1e1a384009007128c32e40fd81fa113a400c1a505851ffe267847a8ffb028c050804501091e361a1878d068918ee14b87fd019a18ea3fec023052e08cc101821904b2096c09380cb027205a41684163843a058c10d47fb801601722a9c27504ee00a2067c4bd0372154c06747f983f214223fbc15509210bce26b82f28feb0c4c24a47f3854e148a3f8c4ff054a14823f7c5190cee037c0e386328fdb1f040fa80068d3f0a2c31c869f04190d3621e851685c70c1c1a682e28fd30f7c1cb83dc8adf196c2b787e88fd704bc3f4c12d0c811f9e03f821a8f2713dc3c947e589b209a428647e381e6020a3f0c2f50ec11f6600887d88fbf09ac209c4130a1d1f6e220851a87830f043ed47dd89c614623edc43d07b914f629e80128fb30c0c19547d7855a148a3eac2890a8d1f4e1e0842f07b91b4e1dc86d28fa3105c36247cf877214223e6c3b907bd1f2e27c852681bf037c070851a83e3074c0f847c9847601dc34447c780ee0fbc1f347c5855a149a0b1c1dd02c51f0e205850a838707240e182c28f8307dc1df85088f7f0e341d5438f88a60e3c1d447bd85ea14cc28183ce8f77104428747b9877610441e647b782060b123dac19304bd1ece1cb84828f63078415c4645832619123d7c51b0cee111a3d6c4e70aa11eae1d084968f530a4c10787a781d2146a3d2c36f0a151e8e01d80a68f43) (ReplayFast.packedGroup 6 0x18ee28988b884f70eec13d427784ee18ea410c5131239204e14c89268fb303cc46640cf832a033a3a6c49b0391128625087d8828312740a043fd846e0ff2141c4fb0505121e0f68486817302e440246cd87e2217a0afc15f0e991afe12486cc86cb0d9435f46c9848a20aa23ec6e30a11033645f86110b7222f4364405d83e6174423e85ac808f011c066805c8fe700c447847d5870e137a3d6c39d06ea0eca3d0c2f50c0d183e1f383e5102a183a325c5ed0c4a11a41ff460f880221b420445b78c1e192c2db45758bda1b8c1ff41c18566149a06dc2c3058a070406d85748f330dbc4094775846e020a355c5290d5502061f780808ebb14a43f9471b89f21c6a360c3a510e11ade02486c108120de4202457186ba15c2359c7ad0a4d19be2cf87c30801194607880f70141150620589148a2b08fc0998202883b189423085ed07ff22fc35b85dc875307b416843978b3e0d4e2f688070bf50236158808c866323f44a742e584c6201c12784cd0eb9044e1b781a70192160c1e3811282ff1acc21486bd099e1ffc1b782610192069c12c854502fe0ddc25c87a109750a0e157872b001d0716227892e830f01c4007414d844a0a0c3284131816e003a08ec5070799005600a862c82271434407850904d204062a4811d0ac604c200ac015030e12ac080861f057a1f5431241018652126408986250c3e16e42308439087616144a481c90aa216542a283a9083a0402089c2bd06521264312861f039218942308087093216144a48944802b00543124041829a226200ac187095612b400a82bd09320b940e4851711da146c34884e104fa01040e2894d0472044c47c404188c2010430841c589c2253408981c511f1044e395808d8f0e003a00ac44b030e12ac256849907ee044c2c2862905ca072400a84610a3225241cb401588c213842758515002a18444a48798802b112c1fb83d507da253422380d901d2037c00a808d0b7208a44a985dc811b0fb411f8111002e0ff435480a30bba01c40228133011a17b446082150cde04ec483408d8cae0d74463401581d20ca40b383310b7202340458949002a01442a0433187da08fc088801707fa1aa405185dd008a12d410981330bda04ec0f3c1950251061e0c38625093217ec30f894b0d22118428b851b0bf613b44a48946830f18940c3852d095612642c281c90bda17ec3ba81bd0daa19c4275840b0f3218441f6845706620f920c4c5af0ce216c20c3c52d095612b41a988df0c220ffc3268401080a02bc05a88eb07620ebc014818709b606241b081e71271061e402818700690ffe205842311b61b0c2a9804d040608d446985531042063412e80b507fe1ec42c348df88c212641f6895707ca0bfc198848308ae138c20588db1042142c26688de86a704dc09988db06a624824abc4230762115a453c741114e14c2487c2ff0d1503fe2a285370aa2165c07f890e92ab076412d495382b20f92363c3b90d8d121e11f813702e9079611c81c583ca121c00740c3818607124a4c4d908f6069c28642f185e6140c1784935837a25223b5c41b126906f626c876a8313193413a8137037a06240c289528a7f14fc2cb8013065d254e2028401016a24e40074197801a065a4a8c35f0ae1253e2f486710bed218643083570991218643080288f3f0a1c3cf48c9831623224a6c35f1279252e2c287e5039221e24a4c76f0e711db6210876c8fab16143ea49478b0a1e7a229c105103a114c1b48876928b10e421d84170aa20e4428785950182243e1d4845282b308cc18a8311111a121c0ac4879887210ec3198537083a09ac2874141828213b440b48218aa621e2409c37308f11f7613c82970c7609643d2c18d005118d613588130a1d161626b87a510ed0e5e23082f7039214540758483072e1e642234295883e1b141b8850a835f06bc41040418d961f3c1dc80e700820f6c104802d0c6a16140fc82948fab163c20b86dd04a621f4287479f901e1f523ccc4450c6614dc3c1c4210f32143a17bc2f709ae11e235fc3930f3d044e3ff84290d661af435f81c90fba069c1b780c90f0503b61198218819703b406581128b570a5c12c43478d660d1c25b4599911a086a1d5c22b045a16aa196c90f0bd90cae235848281c314ec2cc832a811b03a4070808c86570cac19683690755250e2df82270b9d250629582d891d714b422b83f311d5180620b8600927724ec200493f85560aa401a493d86220baa1a9c405080202bc1a98028868f102c1a34787816e19340d8878704b51e2605a81b10f12096a461c8db11051c0e461870291b7108c46d493b86b2003a49cc35900692136013884c926f00d405a8408926b135c28546cd8d9a1d42499c523126311541f2492f8bce19c42fa492d882e175a30ec4170c3924ae45d88d292531694314492784b2073c169491d923a146a318c631044a089c2e04925835a0962491c8bb0a152486326800e8a030984465415b8a02056c01a491f8bee0a142ec425f832a097a48ec8750bb9231e280814d00691406463803483b7130c0ed85009237057c10c49198516177248bc073006924562f686710bf5244e03184b49223089c2ee490f8c7217723a8c7510bdd243620b85e6921717a414085f6921303cc201464783e6089c3234907832204a2482c5e7086a1792481c2810bd9240620b860a9113))) (q (q (ReplayFast.packedGroup 6 0xacc37040bd8506097a05cc0190a5201ec44c80b8811b18d433881a1083e0232040c01907ce0fac1f68455100a0c9203dc081017a01ec07f86c10a3d03fe314801901fe1aac05e808100f61a0c32540ff817a020403d851f0a82194a03dc08100f603fc2918309006903fe05e808100f6006407f80350bd61b943ae85db03e6044c2fc40ff81fe006403d85fb029b1d7401a41178dca00d2089c27f0e9503fe03d8081017a148c13e889b0bba17b41ff826303e6045c40340bd810201ec00c86450fae02f4291851f006a195447183a307d60fbc45c40bd8c5202f404088f10bf502f603d8081017a00643eb86450896144c1fb80350716184445f86250bba1984234822502261fb4183814d07be167403382090a76139407f4113901e044c286850b04d2107c2a4411389a613542a440ff87721fb4219830704160f7a05ec645016f1a0c01a4081803214a41cb811300f602f405a8035016e03fc04083a10cdd03fe07f80188227006429481130bf505fe2e0822f0b61044e08985ed04c6232a08bc4b3049d044e31480190a5217ec08b862508d20fdc08985dd055a05fa0a6c3db07be03a422441138c4a11a43e0880f0492234c20f86250b3e18bc46588770cb60bbc2b78112822f184408b840b11a505162fd82250bb9045e00c814509fa1f1429481170c6201ec018864d127613f4293887302a204cc254812909fe095a08bc1450c9a24ec08b83b909fa0064293827d0f8a14a42ee85fb029a18d403180650b3e232c2858269083e065e2a48559000e014c17783ce83130424163414d87be1a74109414580f61c9c01a40ff855a1f141d183a51266100203dc07b01ab236429140bd80321014428893080f701ec1a381c080f70064294807b017317b447f85ed0bf61eac2ee407b8c522194017807b055e1e1c04082ff0a4e138431284690c5e120a040c01907d602041f2407b80f6087c05c81c103be0acc0178787071902e603d85750a0221aa046c3b90f9e11ac23684890056053203dc0190a5221941cb405d85d20c8a00cc145003214c4360892b06ba18f442687d5098500660a28775006a006415a807f0d1e1efa00cc145125620fc3ba8035011a1e0402e82a7017202f44a6852709c218bc422895705fe01ec43783eb0032003c1ab80f3080a10b406a80d30a2902f61fa860e8173023403a841d07d6254c192884d0faa065a02ec78112561dd40a28035011a1efc07b83eb05fe0cc402e84e10c5e1a3202ec1450eea00d449587bf01ea10142048357085a02f404680b90f0203dc1f58325083a0cc4194840b05fe017407f849b065501760a28775006a24ac3df80f7011a02e43c083eb064a107444080f5080a10241ab842d01a602f413e833105ca062408b882b00ba118428484d909ae1ae20c4c0b910aa003a07fc1890bce17840e284530dda14441cd81cb01fd0b9617285f4883b01d43cb432b8d1a17a2184c0f701ea21441f54145925614c40a284f90f960d742b884cb10d20024427423b84761ba20a2c53112561dd420e86e112b20a8c29384e10c2218bc312832b0bda187c18484170fa21dbc287850b04ca00d41b885370a8a03643198461102e051445349598eea107444d87be883b1e04298841c92ab11841ff478192561dd445284f312aa00d2172c5d703e60b920b0c12702c11b8644d88a484bf0ab43e5825f006914c6495853109f21b82298c53105621dd401a45319256097c3ba87cb006912262a48545000e14c403287808867122410683070fd90c261848432929f01cc4a745318aa214c403287e8886710cc3b1487382a22472251c4a30c091b0e00586c28f5707cc3a547758eea13ec3d5474b84c61d2a3cec41711a51dd63d5834789c20d1c31446c3862221ca10fc21f0bd91ade0f98472886f10dc3ce421f8c521894234802f00660ffc0e082b30d3e0e3435b821e871b08643ba821e8113105c36e86c30ec61b2c226844f071a022206ec27905a5022606e808908a105fe24d817e9297252c312485190a21022252c4a50b95255e3468624909f00c41ae884e8f571eac293485187420ba44284723848a1c8a1b7c1ad05a10da61b78369089900662568019067d255628f82a70a5d254e4028405064a03cc1f5494f846e086a4a5c49f0c0924e611685b88f57147c152852e89ff24e400784ff02a213f43d546db82161b6a3fbc4f70fed251e49082e9124d251627b84ca8f1317b439685dc8e4f0ac43c444ff801a00d419184ff0e4d21961578864926f0e0c17e43db8c2222fc1ed46038ffe180a497c9270cfa195424846038e8a180a493c4950d3e123a490c3a30742123a48ec491074a1252483c5190c5923f606f82c490e317ec271869484bf21c405a878704be003a438c02f006221c2478c29d0a4523ae012802309bd237e0a9817a838b105c0c48105038923364aa825c918f01fc01a44cf8a1e1434267861c91830d0c1a0837d076921462048851080920f6154883c91731e1420446a380ee1a8a1c2c38505f906660cc81ae916f015c036804a91330a0c046803486570c1c19546458562148a046c2b101190a0e14180b70c89023605a825f005e0234438c35f126d0a0e27d819305060d7c265486d909a1f5242fc2ff06751cae28d851704fa138439541d182fa05e40e881649057201c45b4521854a14822b7c49d0add) (ReplayFast.packedGroup 6 0x146a091c41f09a6142a08bc369079503ce3a38451089d03561dd84110c91027e1e1846f0a11024e02883cc80e7006430b406f87761eec28583cb035603141b885390ac2014c01e84728077000c01d827b0ef601b61c9834a80931d4c00c8096805f097412c80f50f6100563a886bf11d10036122802f009a00541f9800d0e0203e41f880490032187c20b88bd089d0126122802f009a00541f9800d07e21c0407c861f108e113c30b842f0c210106308861f0bba17b434d862c805f00541f883f30c220ee445d83cc802b00341228017013e1aa4391804d00ae042c020802f009201b403780ff002a2302037c041001a1c8c0858017048a12a4116803480db003400b8245013e015c391810b008200bc024804d02a61aa4007831305d203fc00a840110861e32024c09307d1010600686a10092005c0a98041002a01b40f68029075a0d3c45a834480db01240068017048a027c00a805702a605ec3648123001e04dc18788ab005101260a9801709520c5c1a183ad005204dc0f686c88083003400b8245013e013435480fe805f04cc0208034801b0124006807300ea01c4036806f002a00bc0a980bb00ee091400b80d501e607ac0ee8175090e04cc014800f05f20d5449e40f3806a0aec18a826f04ba06340ca8029001e0be438f40d5854a03ca006c049005e01cc03a8071048a005c26d8117005e054c039807700da01bc00a8017001a0c4406a833d05f209e40148137090e0cdc0b24153848a016c086871281ab0cd41758375073a0d8a024c07300ea01c40178245002e035408b8311067a22a4017824500921c4c086814c8093091402d808f0091045e0078133008203ce41a803481ab01cc03a8071005e091400b80d5011e043441a8035029a0be400781330081035603782ed00da005401782450e2601341e780858776185a039c06d00de0054122808500e6045c026805b011e054c0c080f305da03520c0c3af076200d414f804881e7005c017805f01e60cf20a9c117009a01b4037801501fd045e036806f002a00bc02f8245022e1c4a042c06d00de0054017805f048a005c04287fd022f044410f401580320052042c02f00be091400b810b0e26016c04280f385fe044a042c0f700920134042804505f20cf41d88116810b03dc024800d010a03cc19e811790820dfc48480ff812e211c1e640f3801a0bb417386ad121203561e7809787760ee4304408587620cf4356845880df01b4017801700de00c403a8085001a20ca042c02f048a01bc085871300da01cc00b820103a101be036802f00be091400b80850e2606040888097006a0c5418783a5022e0024037816502f60b3c16585250385025e017818100da091400b81eb0d9205ec099815301fe01c4049c311001d0216036802f048a005c02b805b011e025c022809306820c3c1888035010a07ac46f4097801a04cc3528035022e0c544184093808a0be413c802903da0702036c02f048a005c254822d00da00d418b81810686015c1cf86870d020212036c4a9048a005c42b802f00da03dc085800f0e260c4c02d834306820df4024c279075200a2017c245002e03cc2548857009200c4017821704f1012600b824501e612a411681c50126025c1f98035062e012413c80d503be080a06ac2791281012607984a9002e012406a422d82aa07ac0bd421780da003c18988aa805f024c07984a9048a005c42b8097040600bc01a806d01ee003c168831303bf05a424a40d5862e0eb419f4049812603cc0e284a9048a005c42b809707e60be41c1800f01aa01240ef8203005e00d448e81691281077e1738261080e077a0e2c09307e6091400c81c50416080a0e2c3f3038a098410b421f8c2e187c3e98610842f00640ef41c581e612a4122801710ae025c01781c502d20b64168851d054e1a9a0e2c493006a01b43fa800e81e7025c1f88093048a071410b8203043e0a7412d82d10db222bc07981690719087e0e2824507e6024c1f88097002e085c00c821f05a207ac42385ed045a00d411d89550c4908b63e588d2843f006410f8427040604dc28a851d054a0a9c15182cd006a22bc0e080d706720ccc01483a706a208b210fc203026e006416c82d503d60a9c1518035115e109c06b8029075a087c116c84711a5087e27c835110920e9a10bc1c500320fcc105c26103bf211c28741c580be0fcc1f881c38c220ee445e83dc838300bc0bd82d1042e0592017c033005e07ac0bd867d05a1060612280170e260d0c1a0810d06fa053613c88a1005103fe0b28033005e03fa08bc00f010a04cc0a7817882271f3430840ff864e002c04240d580da042c38040bd8df2055c41640b9807a0314320408d87ce01d401a40818ea610dc309407b830212ea00cc07b010220dc03d8081011a0064290814c811b01ec040808d1072045a046c6df113202e42fd86110c4a17b42ee88ff03e6089404640b98032148c06a803501ee03d41f383eb08120fb440a408180f600642948081017217b42fd8807099a1c6a05cc35d09f2006432b88c3081225440984081803214a403d80b9017a03fc08980810c2217b431285fb1136098c29384e1006a071441d85050c5e12140e181c0838b08b44a785b88103044c07f88c70101070600c889f09c20ad406c83b90896144c1fb8665090a202c09d86c6822713ec0e040ff914a)) (q (ReplayFast.packedGroup 6 0x11c4234853b0aaa16340328006814b187448085070cea07dc0fa85070de2021c21080a5052208242a8863307be15740298164814b07dc28380870a3213a4342855d00a604f41e740038006098413c826f06ae143c205890d03e60a2c12880a50805000e19480f301c6240412f86f10772000c1e780c703e6243418b813d037e234209ec55502430bbc3f640c784be1bc41dc87950f9e0b7c29d86330b1a1d64230806580ca1de2001c90104be1bc41dc804d018e080c0d781210f2a1f3c2a8853b0aaa15742c6857300a6000c03283df0422052c1ec830c824307cc48683170241038e071850703e60f342f6804d062e080c0d7812184b209f414c8519006a13842b8888281e7102c42680e30a0e07cc1e685ed009a080c0d7886d10c1038e3d4879501c6182c12f82950a1e142c3c188b281c71e543d487470aaa18cc2af80e30b8611cc1df875700d604f2071c7a9077210d40bb4081810e0ca43098621057a09fc362850f0a161e0c04081ab06e214dc3998597069d02fe04b85dd010e02fc0378618817f021c15e872f108e146c149809d00de185204ec1530dba03ca04bc09d0bba18b430880970c2e1bc421e8176813b0fcc0888369089617741a380bf013a18b437881c30f5102fe08883f3017e0d1c2ee844b06d2038c01a83af08b2236c20580350a1613342cf835d0e420d34098840881c709e406c8317013b17b41fb824103e618b425a87950516209c04e8638817f17741a3811107e60da4225862d048209e41bf81bf07ee17b40f984b5104e0a2c31c87a9013b017c33b87af013a152c016818100b615a42bb8509005204840cd8183049e095405f80e286ff0a6412c81cf05a10df6043806e86d30ec42118458868f24441a342d985b206dc0b74363804605ba1aac11108b50d1e00685ca856f0c64192424b847a1a8a0f0c43f0882214c3dd81ab082218cc125826b03c1092e2b383bb068d07860d583bb07960f341b880c50a6e160c0f08441087e18ca0f0c3fb0496146a0bbc6cb00ca097c28d81530412156a019c033056e07840bb4351883e1cc2185c88b092d04fe3b4813f0d160e64185434f871e113a1a6c35f100a239446d42e18a521b7a16fc2df05c1008e013802308550d1e29b836706e20d0e07283d0868304e4101433f8f2600d209ec13d04210cf623387f8867714e42a48569000e0b7407243359236245c10d41dd869a1842017c259005e03d40ee8490866724fc12c405980b2012a195c4a90d610c9e16585510d0a1df2192c3f107c901be208806e8647111c18ec28911f90c5e14d8710861f22741f5430983ea1b42183c23d00ee19b217cc4451021070644681c085db07cc39b42e786420f92172c44d089e0db435a42db8d2213ac3d942cf905a0862166c0c50f710b2e220881882b30fb438a83e700fe056215dc0e70a3508e60ab86f7047220b215cc4111229020e07b8082814f0e6c0e3855080570eec1fd83f90076029c015834a856b10840494123901e048c2a2879f05671a1428c42af8b0a1d342a342ad85121bba153c2870a3103f621d80df089d02ee21d80fc80df01bc3dc40b18d321462007c0b1001d01f603e800e80ab0154007405780ae003a01bc037001d002e00580ba8013002405d40838012020a151c3af062a0cea141c82b121909fe20b862084031fdc10040ad815a003a12fc3b90ce908ee08883f308b1080601a84f50d4d0766281850b078e11e20dcc3d5089610bc03988bc81ff006407f408982a602220d9c41b0a1503fe30b861f081e01bc07f419582a2198a0bbc1d90ebe01744a2417387761712025c04b001d01e603c800e82e30b4449286eb0431016602c800e82df0b5416c81d303dd052e2308467029505b6208861682d713141d184c882d313d438e412984721a22089c2a90f6900ce0188033056d03d612e825901ea0ae2051c19504b9026e2eb859b0bcd026623583c4810b06e409c4071801a01c402680570132003c0a88133025206cc26087d508020214051409980e2080404d831d05d20c7c038823f0226138427984f70916123401a817902ee042c04c81ed09be1f541c0840111ea1164397411381360ba418f8071009a00342c383870802025c051c3cf0f7217fa04dc07100ae00341c2809b09ea125c0a8835b001d026e0388057009a00341c2823f099a026c247849702aa05440b6816f001e08ec01a86510af6042c15382d90a560fbc04b83cf0a1610442ff409b80e200341c284bd097e015c10082eb001e0544094407180e2042c088823f11d605341bd81bb0faa133404d803311a2211c285409b8a2a08fc01a825f03d60b4c452852a80e308fc475814d06f6080c0dd87d5001a0e14266807102e605a40b884950136028c17f805f07c6044a038c23f04061454168827f0506097c27a84cb10d221fc326804b00be01c40b582ff054505ae247816b092d0a8e3e6850b0822182212fc25f128a00d2141c0f5116d09fe11f82d104fa145400782eb063a097c26584e109e6241a12fc86903b2095e14d8034847705540b686db006903c607888d7125d08b62ee82290b71087e1f583e706320fd210bc32d0c59077e0a186ec83a314a43f841ad835a07ba0e2c6250bba23842e541c38bca07cc2ea41c1846e1cf20c0c59b07ae12d20bac6970969059629a875705b60f3a0a9c517039a) (ReplayFast.packedGroup 6 0xb1401f88970b7500fe28d85190cee037c0e38447020a040c01f85ae8547240c3164201840207420a7c9390bf5010e0a78042853f0574021427380c60f0210ac4bb0972139c1a4400f84de003a035c64f0aaa08542af806a842307bc261400f801e1e4c27a819b042102361f7808c801f1e4c16484c303e207bc0f4819b006a09cc007429189ea0a4214dc1e900510a4e23c847f08ce069c444429183e2130a141c1f103a106ce22c83b3073a06cc263426d8862103c04e425d83d2074211cc91b0471095e098820884ab1fe44534253863e0baa122c1f503ee00a211cc7e70069086605a82088423084401a4147828e08520b8c43102e10026005800900ad066612e88cd0331084e33b8632842302d412d40938832024a107c04f0f1d02de2cf80b709e61aca05bc4f300e602dc3e282b8841b057416741d583aa00d2105c44505761bca0b6c50302d904fe24e813e817f0c7c05f4089886a0222004c3f70011002e1fb800a8413101430b40b38166185a098c1310c2d02b6056861684030d6430b40ab8156185a057c0af0c2d02d605a861683ef109430b41f58846185a0f8c35d0c2d07be1af861683d30d5c30b416d8a0a05b2015c411005504fe002813e8077104401d41e18ed624d209cc2650271077e14f86ae83b712a411c41d7846616620a6c23f029907561f68834818f005c06341d18802185a0e7c4030c2d031e25480c68397102430b4069893e0c143b8806909d613b439a41c58556086a08fc8c30c2d031e0ab832b018e07c437c40db823e036a02ac18700a9070609988f2837f051c37f86ed073213c202ec05d091d06e6166858282db11942338488803300642cf816d0a15015602a804a80a30f2c1e680510f1d06d63f6854883670e7c22c4115870e0de426340ef81de04520d6c7030992131407a83a3066506762a8819d0dba0dac2a2419d90f2047640e81b2807304742ae803900a603143db4039807a00e208ec54f0aa21d940e5821281530f3408e83bf0e9100fe14087ef0582159c29b819d0151000633b81f3000200fa0d4c50308e906860ab8169111a1bda060c2910cfd007e0d585810b2a09b400f80c501820f4c17a834e833f1e5440040e18aa214f4070419b8532095a0c8c4d70a6d02de29481d10eba02da0c1c6cd0381060629b853e82ff118416d82ae823304640fa820c82f70ff400140eb818a160a003c46d000d019e033820f01d61b2a0bbc675052a151a0b9c4c9098a1fcc1d1869e813b03f404e41718dba1134285850f04a60db443e416f875605fa0b2c5c5003217320b1c14310190586088823704de0a5c0b8414b848a1c620a0c2cb0efe154202ec92100b900e601c820e827b0d2c072413984ce1ce2007c00f04b504960a781e681ff075c0b040f386360d6a071c54d0af1031e0bc81b502f502fe174831b03b5029e0538544812f025c30f40a580fa058a04ac0950695027e12188a0812f06e430840958aae18ca047c8ad0c4d020e17a865d08f206a444440658506142a021c21d01060862012c8f70c4d008e25482008007000c15b8003004a04441f8802306d209e404b871480470904001802502220fc4006804304de023c29480650816008c256862d0faa234c38181ef05a209f414d8519006a138446a82a280cb0094001811107e201941d8845880cb0094001804304de023c29482490222003431680650b96185c312814103c10196137824111da146c395827d013e0dbc12c4043800600941f883d50bba0d1c006808700ca09e404785290c5a17b402187050969023e08883f1001a09041b1835480cb0094001811107e20ec422c83470bba000c01281110762197c1f883d5001a021c1c184ad10be010a012c02500ca082a012c06500060fc42ee800d0482023c04a8203014a0c64188831500ae0094048c09107cd00962e482ff004a042c03a80a0804b00940048035119a1ca42f6862503e602fc23e819109960dec4734095811e009c0068095027102fe28186bb02e50256092808f004a019400183f107aa17741a3800d010e0f9420e88350c6e0bfc004803504ba010c152852709c20712047c0a5000602fc04a83f10bba0d1c006824105fe0c641888315018e043401483e7011e061c09a8202818f0f54120808700860f9c03a8035053214ac16a409587e2003412083e5083a1b0c1f38315006a0a9417d83b5068a025416881e903aa149a05fc003001a0c9418c84ac814b0c94001406580ca09e400183f1012e0f9204fc02900b60d0204bc01900060f542ee8347001a021c17f831900860c5c04b406580ca006400183f107aa17741a3800d0482021c013852b02de09bc1f282ff0632010e2e48591008607cc31c859b051600fc3d4839b000300043a440438bd2077c2df403f83e618e42cd828b096a1e543d4839b0e9200b4021803f0aee142437a8255033e060a04bc26f06220c5401a8299119a09640c7813080cb042c0018019048214ac1928315012e019401a40978006042c00c85dd01f2021c15e8315006a06fc31688f90c3e17b421d81f30516163c40e876f03420e42032c26f1025000e001808700ca03fa040c1cf03590196006824102220fcc294806504f20ec422f4065803205bc011845a800702fc04b85dd068e003412080870652020400188d312021874052809f0f2a1bc43e7825f0772)))) (q (q (ReplayFast.packedGroup 6 0x232c06481db0bda099404cc8bf0c52026439b833d03f61e3a073c773125501060088481096203b402080e701f7004418c862d002203ec2f6406d80da18b2093c1750bb90106061801101da01042258773020717b4316801b803616e448985dc8083004431685ed00820c6407dc5a70bb901262708216807717b4024803a81db004406182bd00f212c4008848101b61dcc073c0e70c59036e06d862c80f308cc148888d03ae03b448d82390fc6057401a821f00f1036e0b8861e818700440018241054a030c001801104820a942cf850b081608ec45d40c38022021c0378290817304bc2c140a78b3e214a052c0a70bbd012605280b90c42177c20b80490d6d02e648980a785f6175a030c01111a6167c13f890d125a12d405380610399029e2c785b4814b184c30585d5038606f4384876b0ede0a2c3ca8537042500ee2dd85b50b5a1a6c2d94011802201cc01d82b881430354302403b80760044355801100e618942f685dd08c2196204dc2350085025604b86110bba1b3c2dc403b802201cc003c5ed0c4a214c2cf84b10c3e103c3b7866703560eec3dc83cb06e215142a483770076001c0fc80b9049a0b7413d40939292160a045c0cb08b90196088824107de0282028c1710bad009620585a0803700f42ea40158c1a0092008c6250bda0044230849b129200543098049067a142417b876d03f615143c78665032e0ddc12a842900360b8a00ac49b08c225242f680110e9a184445f876d05bd00460088051002a019431385ef0bfa177c230849b04c607cc3dd86350f82252435e824f04a2036c39640658022014400a808b00ca00fc2fb408b802a17a42f085cf093609cc39d81630c6a1e9c0bf403d851607cc01e859a80a318b4028844b00220f5403285e90116023e0de801b00dd022e2f485d9051607cc012803d8f2a19dc01e40658022118424d82db0bda2464162405383721eea028c2bd0022014431386210bde177c230849b10b21dbc3b581f3129200842a2808f0a12168c0df874080a3004402885e90c3617640de84170ede1c2c3b5874703e60c32028c01107aa118424d874d12920b6c18b831105ae175c04d81f3007b1ea422340118c5a004401e85e90bee242c01fc2630ce218d420f81bd0e7e1b5418e80a7058500f6008803f08960f54230849b0e9a0b6c01e82b10bf623ec4678322807b0044230849b05b61d344a48585007e112c10283d50bc209cc0a0879f101e1f1c28d87af0a92153416a85af01f603a42c58509011604fc01e81fc80230044312401b877610443dc833d009e0142008c49b08c200fc2258585003617b43e385cb0b720564302801105ea129c19784a1025a229c2ca401b8b0a1184119803f0f8e17b4147801b00a613342cf84ab0c0a200c095817d02f207b43aa817280a7126c23089490a1a21dc13382ef0a8a076412a403f818617240298331064e118403284d709b20f543a682db01260b5c15885f502060b34131803e812701942f3890d0bc221e41724053818617241ea80950c4e18842f785cd04fe1cec23082f70ede14e416a8561067a14241e683cb03f6024c0294095857a030c2e48317037a049c30d858f082e1dbc3a3876b10b20254266859f0e721b5c0524127837a0b5c30f40a58466084405284c3098a07c4093888d01d9030e0b383250662126c032833101860c9e2f7827f0ce217f2061c4d90186178416b85f4864b18b415e83170c3e18942c7876f0e12208c14680e30c650c5e2f485e7121a1d342c788230a1e007c07e8550862b06f416b85c70c8e175a188c2b10c3610c4012430d8f2a151a0b8c40f02e109ce2f480c30bdd09c6138870e84770ebc11d406d8c2216e413985dc805701b401542fb81121752147c3ed05f60f92105c445051e146a034c5e5120a178c105806885f70c4418a888d03c90b5e3b7870902fd071603f81c485130504319837106ce159c1a141c9811217ca0d1c0890bc9064614b87c9111e096437d808105ad052609481df118d038e26c8190811f1c340a4808e81bf07c40e540c3893607242c284611292030c06f82890c6a038c0d140c38936118416d81c902fe00b413585790186143a158c2b104ce104a158c1bd0936118416d8585055e1ce43ed414182821f7c2a2402380460ac445242ed84320bae148833e85d30a1c3a142a785961a141538326833f0a2c3d4819e800f0eec00342df85f205da12bc1d103de095a129c1ef04a506c60d882448003177438585ed065a0a2c34d8000854b223419a406b83e6118414685090f820ef40354195832a1c5c011878510b6087e0f781ca841f0a0c15241dd8a66178a05fc1ef017e0baa0e6c3d50c720a2c10f40e78c2210f40ee86730ec61b2c0e6839901ce13ba0a9c6f7022f0a0c4464099894a24a2003c099000e1422049c093041d02562068431077603f41ca811707960fe40a9877f05ba025209fc13f025a200a08bc415022d0b561df83bd0a8a1fac2c487410cba04fa167c46309a204bc23d42cd904a01dc09d890f07d5087e25a800100be021c10f42c98092177c31582ed0bdd0b162f685dd0f1207cc3d482c883470b1c0d182c4859321ec28440bd895202f2160c37106e61b1215dc1e907110a9610c80348067221c44280f70065019e033870d09dd040e08185f4847b08f406341038c420a042f3403f8586) (q (ReplayFast.packedGroup 6 0x5620b874700020924312801f01821542009c26f00e2003a008c50f0a1606ac000824909ae0bd4008400791a6133c30080c90c3a118c4a482f30b0500060008013057201ca000c007000200540438030800f000400e8007045900c6009802d80de01ca00ec00d0026028403940078026207c03986ab000d004e0008013003a009e2fd822b0b9500760008013029e004c000814500260074183823d002600cc047401d8bda00743e3806a803b18bc2f680130c5a17ec14080370c75004e0098001002a00b422580130002021c00e894300062444013401d8c5a021c037802d0f8e00c40008221054a0e2c0208013094a17b430288bf0c221db417882f5037a0be400e803f0c51010608883f3075e116420588d30a1613340204031805a112c00085ed009a18443e3817b0bba18141138030805b004c0008015005a0af4021c62d00d2187a016c0870bda14ac3168013057a0004110802d095e010c03e80491256015c02584e100f2189424880ff00ba131413c84df036e0b6407880dc80f318b42528314808700b400984af0c5a129400082210e7a09f428c84e1006e22542474037859a1892016c183000500562dc822f0b95004e0008013045a00542258167010e00342f680278946181417a82f1037a1db40c0401380260004110802d03b6128c0138043110e0a844488867006e17b402f84a30c0a22fc30881bd05e20cf43b683010c81009e443827d1122068401386d700c9004e016888704fa055c1028167057a0004043800d046215fc2a180130c5a1464270849705fe128c3ad8604805b00b400a844b02ce00042f685dd045a0034302804d006318bc312862d01aa166c145876d051a1ebc230858501d2051c041402d802a00042f6802d006201ae308804d8f0618b4317820b012a1892018c1df009a00c40ea862d0716181406a805111a62314465841f0271014614181f103ee07d403c81ca805b08140b382bd010e1f1c11886110afe18b412f820b005a0a343124015857a01ac00a862d0bda029404b859a802b01ac000801504590126136822900a1005603f801500d60af406d892b01120124266864300e101260f480490985022613c82fd00e2094c04680b701a6034428a805480ff01ac00a82bd01b60184495406b802a18b4443889104fa146c28c84e1012e009e44a889c802b000400a822d0c5a0af430f802700d3022430840278c5a187c2f6870903be01341c58625051a18cc3b780e30b1d005631682bd010e0034013806b014a18ec00a828b00d101ae1ea8027010e18b42f6861f0bba0a2c28d8439087601ac3124027804e18b403f861e804f00344a582bd01b6009a034c001120a179403485e30a36081c3794095837a05fa03fc167040a0af40008087046215f42bf856503461c243b78107023a06f429b407d8b8e089c2eb404b8096146202bc09d0b3624b2025c43903c1009e0ef804d104a01dc125813b07d60bfc18d83a500ae012c056814d004e1d5402e86e30f3a18fa02ec11504b9013646381d6807f08cc02084cd11d61d143de870702560134205820304f207a408b81cf109619a200ec5450e720aca00dc3b905bd004628780eb07a50006000801d00e50006000859f06a600042cf850b0822000400d84a31256232c15e803f04ca167c285840b0192004404c8167007b128c2cf860505e20212008c44b0c5a00441ea803d0bba08cc02e84af041a025403f807d128e074204ac233043a19a41f582a102bd0176443827d0dae0172047c59f0a1a1b9c047826310ba17c2047c46303b901963d085a880bb2254187403f8b3e234c28680c90bd6118c3cc8092803b006c04780d50bc5000600d80a100e6000401f85ec8003006c008800100ca1334285840b003a12bc0e884bd00b900760398065099a142c20584b1002212040a9801c810b0bd4149406580e612c40088481008200762f6862d010a1772000c01b0946004403284cd11d6142c20585ed012a00041418209003a212c0eb4001803600440398065099a142c205838504a617b404a84af000208cc08b821b041a01f204ac4cd0a16102c286826111d601c4104825d00f3011c0a6406580220f5403980410bda000422585dd007a18b200ec44b003a0f5403980650f0a0fac17f8079007a0252032c24107de04443ec80648003006c31680ab0c3e021c00040ab8c5a0fd4093408d852202ac04683ef0222082412e84f7016606ca055c0730a560edc15d8279016e052c086805b03d6035c0558034816f09e4014814d03da232402b40b3842202dc01488ef031602cc01a40b7842202ac47380ac812b181c2e687a10ec216ea042c1f3033d01e62e985bd0fc216b2020c23300f20a44152401b8082006c0394061856e065200dc01b057101062f6801b007f18b42fd82a3007d00ee11a80bc8037004400d803b000601cc020809505c2029a020c07306320104053807309e620a442980ff09b9010603984a91146029a01dc073016e214a00dc03b10c6006a01dc01b09b60af4020800301f600ec22581028083006c4758011099a08cc0ed850b08161434130804100c20a7c04282030ff6074402281f103ad01860ed82330ee614ac08b82d901de19a2020c23305060a9200dc041014e010406182bd01ce018401d844b0bda006c164406180221dcc03040e780220104073859f11a6) (ReplayFast.packedGroup 6 0x1c942db40058192167c30e827f0ffe118c0d387990a8a22241bb800502360852003c0210032001a010c00b000f000412480070b3e1b8c465850b0192252423c87990b0615141bb862d09c623b40108365096e18a2010c021054e188a003c4b10012001c30880270bf618b4312878310121f9400d4027800e18440008015004e0076205820e800f000c0008007003a05bc015811f006e09d40c6850b081606b410781d1019e095a00ec00700020054107840b0a1e142c266801d0052047a00ec0030a1618b4000826f057a16e4295861f032202ec00e402b8bf6000c2dc861f0c5a041440d81a50cf606744048624805309c40c6816b03350086165817e800f001c00c8007001701cc25880098776104400082490022143c1e5826b04d21ee42858371004214e42c9856901ca0b740154007800e1b8c2cf81670a16143406481d906a2252423d81010a11001e00581670006001c2dc8611029e0ee43c180270822107c00485dd00c61fa42fd80290a1a09a42a485450ac61c943c54029807218b2013c78307720004124850b0a1e18b4160887d055a19d401840098002002400bc40b04ad001e258800b0006000412485b9000e005c20883bb0f7200443dd850b0ece0ad402782690c5a0dc4010853900660cec2c985690cee001409e4017800e002c00080170a16102c10781930382095a00bc0010c5a00dc2fd88210c3e203c21d84390061001e00580030b72000411a81c5107a00d41c5800708220eec008850b056a18b41658030800f08d441e81c5006a0024003820f015e04c420580f30a160e0c01b842c800f08d40e28113000d002e15e801700020054001800b057a0044021820f048a01440cd827080231044008850a80170af400580178dc6167c00082490a16108420f80930a19002e0058853000200543e1820e802b0a640c9879a80170af400580118776104400082490a1e0f2c0d5837100a5002e00084cd002a002c15e80030c5a16e42ee811f00210056137813703da2372008c61f117602ec00a850e801708fc13781c50fba052414b827703ca223c41e80f300160e0c107400386fa00a40018017004e18c403980870c5a17ec2e585dd10ea184445f8011052a0be43c8880f044605b43e08196804f000401f80490096004600b801100e600a42258003010e18b42fd85cb004e184428582950a1a1084134825f003614e43cf82ad03c600ba00bc03f0002090c02684a3002e000c039852d002200a401e83f3028a0154285840b08b603e4210850d0bba18b42fd88750c2209a41638519038e006a02ac4cd0b3e012c17680b50ca206c2026c04d007a00fc0b38073090200a4001862d0bf6177443a81450c221bc428d8635052a143422182690a920a4c09185190242019a026c001007e012c06c80730c5a004401e80290896000c04385fb0bba21d40a28611117e18d426c80e302ee15ac08480b0807b00fc000824302ce000c063888705520aac025850d0a16102c064820f007901060648605083e021201fc041007e214a020c0730c5e00fc01480030c5a17ec31286110a1a09a413582ad02fd00fe1be8029000601cc308862d0bf6097c4078039855a00c631284d9055d00be2b6818880530df400883ef0006000403987c700521dcc1f283e705ce0c7c03a8035030e056c0c781ff026612bc01740298002000c00880370a1600443e380730bba18bc001852d00020fbc205842103a2086422d8457021e1eb41ba839d0aa600a401a818504b222c40e98039007e21c40188164807f095c09a81e68073090c09b87a2806f01cc266859f023e063413a81ac80230df449180730c5a000401b84cd0b3e187c025879301b202d445d8011041e01d433c8937039602fc0f48553085a028c02a4011807e000c00882bf0e8e00e42ea403f806e000c297800100821f5c01f862c80971334175859e80930aac4a74041846e00044128077038a1d3a01bc37d00e6000c3168037007f187c30882bf0bf500de1be83d5000601cc316861f0bf6105c07e8747007200dc2ee4039810e08941428519007202a201bc62f006d00ce40782cb10a61eec0d583bb082200041248287123e1dfc14440318b3e18ac2d481d908c60b3c18487c10f1d00b62ed85d504be0ab4091401f8ba217e4009c4630a16032400082490b4a1e644a480210a9a160c2c98577050a1a4c34a8365023213a403d4011839217d2006c41f0a1a032414981d90c060bd417783c90352069c2e981b50a1100260998124800f037c01a40038002001c001824104de01cc335829d0f3606bc040820305a2016c08580088007021c0378007000200340b080030c0a129417882f5057a000412480110842004c2cf88cb0c0602e4149401385e20af400082490b9617740098625001e133428680b90e89004e17a814308c20f8437687c106061faa006c007000214ac00680030c0a0af430f841700210036120826f052e0b4c04085aa800f021c016808700de00342518001057a0924003859f11a6232c210841f0b06069c3014007801a0004003844b0946059c04380130956181400f8611077218b433a82f90c4a0c14369805f0252177406080e0803f090413783ef023e04dc0f6809f012205f2003c00d0946000415e8249000e007c06d8012803f000415e862d0c3e010c20b858f01fa1f24287801d8bba))) (q (q (ReplayFast.packedGroup 4 0x1400880030026091c0038001099a012c3c980b5003a143c13080f50146063412b83410396034c14d40138002004c286850b04c2102c12b8283127e1bf2009c001000e13340258793016a0aac12d8261003a143a008c00d000d001600b80a7000e005c00780050022059c316859f1196000c4408013003d005e0018007000a00440368001000e005400c80170a1500660008007002a003c0028011099a012c3c980b5003a143c13080f504b6063412b81cb01ee09140f481ef00b210b200ac13302a2079a008c003000208d4442888701361f8c1558867008a004446582610332080a008c1570002000c442888705561f8c01d830b11161ddc41788530395003e003800104920af4008800d1196234c064841f0b06069c3ff8628801b003c000400582ce006400a88d30822001c46988cb0b3e00143b9800c802b006400a84b10012001c0008003032a0084286850b04c2102c10784f702aa064c0e088cd112604c2010c0070006000401b804b11760fd405a850f07ce098407b825a802b059c00382bd002200542cf88cb11a600143b98040802b000400382bd0022003e00a800f004a083a00cc007000208d40ab8885110e20f40e2827d006a0c840b4889d09c2146401d80648027167c28688d30192107c13485490ac600b414280030026) (ReplayFast.packedGroup 3 0x128c24c800104de234c205841104320824023851502620c4c1008926800f001425180070012214c20884770ecd0026007803b00020054030800b04ae102c0fa82450a16154c004818d026e133419b80f4800f000412482bd001a1ee420887bb0a161d9c0628006801b0034007c62f0009002e00180cc8013154c12d8259015e1e92003c37110f900160028073014e002c002c00511a610440018007000a234c2058001001e22ec10c8209019614b40e8800908b61eb41ba839d0672251c1b040098a5a022a002c4b10012001400180070022004c12380170a16102c00080030412083c0e880470f2607a40dd84de802f)) (q (ReplayFast.packedGroup 1 0x14251841111a6003c01180008007003c00284a3000e167c001850d11a6032420b862d0c5217ec30f826905d21dcc00d861080070014001800f000e) (ReplayFast.packedGroup 0 0x1094a0012000c00300e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2436754 : (runProg 6 (evenMask 217) (s2436754,get4 s2436754 0) p2436754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h42 h44 h56 h58 h59 h61 h64 h106 h111 h120 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u90 := (R (R (R Z4059 u26 26) u56 56) u120 120)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u50 := (R (R (R Z4149 u56 56) u114 114) u120 120)
  have u60 := (R (R (R Z4162 u56 56) u120 120) u124 124)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have good : Claims4 f s2436754 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u90 Z1315 90) 122),(R (R (R Z2323 u105 105) u111 111) u125 125),Z4105⟩,⟨(R Z521 u67 67),Z1538,Z2594,(R Z521 u67 67)⟩,⟨Z752,Z1748,(R Z2857 u120 120),Z752⟩,⟨(R Z1025 u5 5),(R u70 Z1947 70),Z3598,(R Z1025 u5 5)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1375,(R u62 (R u42 Z2348 42) 62),Z4146⟩,⟨Z578,Z1566,Z2657,Z578⟩,⟨(R u1 Z808 1),Z1789,(R (R Z3259 u123 123) u125 125),(R u1 Z808 1)⟩,⟨(R u6 Z1067 6),(R u71 Z1997 71),Z3824,(R u6 Z1067 6)⟩⟩,⟨⟨(R u1 Z382 1),(R u90 Z1413 90),Z2398,(R u1 Z382 1)⟩,⟨(R u6 Z647 6),Z1601,Z2736,(R u6 Z647 6)⟩,⟨Z905,Z1849,Z3353,Z905⟩,⟨(R u7 Z1113 7),(R u57 Z2076 57),Z4035,(R u7 Z1113 7)⟩⟩,⟨⟨Z480,Z1481,(R u57 (R u50 Z2490 50) 57),Z480⟩,⟨(R u7 Z695 7),(R u1 Z1650 1),Z2806,(R u7 Z695 7)⟩,⟨(R Z945 u67 67),(R Z1901 u69 69),Z3417,(R Z945 u67 67)⟩,⟨(R u71 Z1156 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4077,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1334,(R (R (R Z2328 u105 105) u111 111) u125 125),Z4123⟩,⟨Z528,Z1544,(R (R Z2620 u59 59) u179 179),Z528⟩,⟨(R Z761 u8 8),Z1763,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z761 u8 8)⟩,⟨Z1035,Z1952,Z3642,Z1035⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u60 Z1385 60),(R (R Z2378 u106 106) u126 126),(R (R Z4158 u56 56) u120 120)⟩,⟨(R Z602 u5 5),Z1571,Z2683,(R Z602 u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z1799,Z3300,(R (R Z840 u89 89) u113 113)⟩,⟨(R u6 Z1076 6),(R (R Z2034 u8 8) u56 56),Z3868,(R u6 Z1076 6)⟩⟩,⟨⟨(R u65 Z405 65),Z1428,Z2406,(R u65 Z405 65)⟩,⟨(R u6 Z653 6),(R (R Z1613 u64 64) u160 160),(R (R Z2751 u113 113) u125 125),(R u6 Z653 6)⟩,⟨Z916,(R Z1874 u5 5),Z3375,Z916⟩,⟨(R u7 Z1127 7),(R u42 Z2135 42),Z4042,(R u7 Z1127 7)⟩⟩,⟨⟨(R Z495 u3 3),(R u62 Z1496 62),(R u57 Z2499 57),(R Z495 u3 3)⟩,⟨(R u7 Z704 7),(R u65 Z1679 65),Z2821,(R u7 Z704 7)⟩,⟨Z978,(R u6 Z1918 6),Z3446,Z978⟩,⟨Z1191,(R (R Z2221 u111 111) u123 123),Z4084,Z1191⟩⟩⟩,⟨⟨⟨Z161,(R (R Z1346 u59 59) u155 155),(R u62 (R u42 Z2335 42) 62),(R (R Z4128 u56 56) u120 120)⟩,⟨Z555,Z1552,(R (R Z2642 u113 113) u123 123),Z555⟩,⟨Z784,Z1774,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z784⟩,⟨Z1043,(R u7 Z1968 7),Z3663,Z1043⟩⟩,⟨⟨(R u71 Z312 71),(R Z1396 u26 26),Z2385,(R u71 Z312 71)⟩,⟨Z618,Z1576,Z2700,Z618⟩,⟨(R (R Z866 u2 2) u26 26),Z1831,Z3317,(R (R Z866 u2 2) u26 26)⟩,⟨(R u70 Z1091 70),Z2048,Z4019,(R u70 Z1091 70)⟩⟩,⟨⟨(R u42 Z434 42),(R (R Z1451 u61 61) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u42 Z434 42)⟩,⟨(R u70 Z668 70),Z1634,(R u50 Z2760 50),(R u70 Z668 70)⟩,⟨Z928,Z1881,Z3382,Z928⟩,⟨(R u71 Z1142 71),(R (R (R u42 Z2142 42) u58 58) u170 170),Z4064,(R u71 Z1142 71)⟩⟩,⟨⟨Z504,Z1509,(R u57 Z2506 57),Z504⟩,⟨(R u71 Z720 71),(R u42 Z1704 42),(R Z2830 u56 56),(R u71 Z720 71)⟩,⟨Z989,(R u6 Z1924 6),Z3491,Z989⟩,⟨(R (R Z1213 u72 72) u120 120),Z2258,Z4090,(R (R Z1213 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1370 u89 89) u123 123),(R u42 Z2342 42),Z4139⟩,⟨Z568,Z1562,Z2647,Z568⟩,⟨(R u1 Z795 1),Z1780,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z795 1)⟩,⟨(R Z1053 u69 69),(R u7 Z1977 7),Z3696,(R Z1053 u69 69)⟩⟩,⟨⟨(R u1 Z370 1),Z1406,Z2390,(R u1 Z370 1)⟩,⟨(R Z627 u69 69),Z1585,(R (R Z2722 u61 61) u181 181),(R Z627 u69 69)⟩,⟨(R (R Z894 u66 66) u114 114),Z1842,Z3321,(R (R Z894 u66 66) u114 114)⟩,⟨(R u70 Z1102 70),(R u57 (R u42 Z2067 42) 57),(R (R Z4028 u56 56) u120 120),(R u70 Z1102 70)⟩⟩,⟨⟨(R u90 Z453 90),(R (R Z1476 u89 89) u125 125),(R Z2483 u111 111),(R u90 Z453 90)⟩,⟨Z686,Z1639,(R u62 (R u50 Z2771 50) 62),Z686⟩,⟨Z935,Z1889,Z3388,Z935⟩,⟨(R u71 Z1150 71),Z2185,Z4071,(R u71 Z1150 71)⟩⟩,⟨⟨Z512,(R u90 Z1518 90),(R (R (R u50 Z2562 50) u58 58) u178 178),Z512⟩,⟨Z739,Z1720,Z2846,Z739⟩,⟨Z1001,(R u70 Z1940 70),Z3550,Z1001⟩,⟨(R u57 Z1234 57),(R (R Z2297 u61 61) u173 173),Z4097,(R u57 Z1234 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u90 (R Z1316 u89 89) 90),(R (R Z2324 u105 105) u111 111),Z4108⟩,⟨(R Z522 u67 67),Z1540,(R (R Z2615 u59 59) u179 179),(R Z522 u67 67)⟩,⟨Z755,Z1749,(R u57 Z2926 57),Z755⟩,⟨(R Z1027 u5 5),(R u70 Z1949 70),Z3602,(R Z1027 u5 5)⟩⟩,⟨⟨(R u70 Z277 70),Z1380,Z2357,Z4153⟩,⟨Z579,Z1567,(R u60 (R u50 Z2661 50) 60),Z579⟩,⟨(R u65 Z821 65),(R Z1794 u67 67),(R (R (R Z3260 u111 111) u123 123) u125 125),(R u65 Z821 65)⟩,⟨(R u6 Z1071 6),(R u71 Z2000 71),Z3825,(R u6 Z1071 6)⟩⟩,⟨⟨(R u1 Z383 1),(R u90 Z1415 90),Z2399,(R u1 Z383 1)⟩,⟨(R u6 Z648 6),(R (R Z1609 u64 64) u160 160),(R (R Z2747 u113 113) u125 125),(R u6 Z648 6)⟩,⟨Z907,Z1850,Z3357,Z907⟩,⟨(R u7 Z1116 7),(R u57 Z2078 57),Z4038,(R u7 Z1116 7)⟩⟩,⟨⟨Z484,(R u62 Z1485 62),(R u57 (R u50 Z2493 50) 57),Z484⟩,⟨(R u7 Z697 7),(R Z1661 u161 161),Z2817,(R u7 Z697 7)⟩,⟨(R Z947 u67 67),(R Z1902 u69 69),Z3422,(R Z947 u67 67)⟩,⟨Z1168,Z2205,Z4078,Z1168⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1336,Z2329,Z4124⟩,⟨(R (R Z550 u44 44) u140 140),Z1547,Z2626,(R (R Z550 u44 44) u140 140)⟩,⟨Z771,(R Z1768 u3 3),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),Z771⟩,⟨Z1037,Z1958,Z3645,Z1037⟩⟩,⟨⟨(R u7 Z296 7),(R u60 Z1393 60),(R (R Z2380 u106 106) u126 126),Z4161⟩,⟨Z610,Z1572,(R (R (R Z2694 u114 114) u120 120) u124 124),Z610⟩,⟨Z845,(R (R Z1823 u44 44) u164 164),(R (R (R Z3311 u120 120) u124 124) u126 126),Z845⟩,⟨(R u6 Z1077 6),(R (R Z2035 u8 8) u56 56),Z4015,(R u6 Z1077 6)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1431,Z2435,(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z661 70),Z1621,(R (R Z2752 u113 113) u125 125),(R u70 Z661 70)⟩,⟨(R Z921 u3 3),(R Z1875 u5 5),Z3376,(R Z921 u3 3)⟩,⟨(R u7 Z1129 7),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R Z4044 u56 56) u120 120),(R u7 Z1129 7)⟩⟩,⟨⟨(R Z496 u3 3),(R u62 Z1497 62),(R u57 Z2502 57),(R Z496 u3 3)⟩,⟨(R u7 Z706 7),(R (R Z1687 u105 105) u113 113),Z2823,(R u7 Z706 7)⟩,⟨Z981,(R u6 Z1920 6),Z3470,Z981⟩,⟨Z1194,(R (R (R Z2222 u105 105) u111 111) u123 123),Z4085,Z1194⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z1347 u59 59) u155 155),(R u62 Z2339 62),Z4131⟩,⟨Z557,Z1553,(R Z2643 u113 113),Z557⟩,⟨(R Z786 u72 72),Z1775,Z3211,(R Z786 u72 72)⟩,⟨Z1045,(R u7 Z1973 7),Z3670,Z1045⟩⟩,⟨⟨(R u71 Z313 71),(R u90 Z1402 90),Z2387,(R u71 Z313 71)⟩,⟨Z619,Z1578,Z2707,Z619⟩,⟨(R u90 Z873 90),Z1833,Z3318,(R u90 Z873 90)⟩,⟨(R u70 Z1093 70),(R (R Z2060 u72 72) u120 120),Z4022,(R u70 Z1093 70)⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R (R Z1452 u61 61) u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z442 u2 2) u26 26)⟩,⟨(R u70 Z677 70),Z1635,(R u62 Z2761 62),(R u70 Z677 70)⟩,⟨Z929,Z1883,Z3384,Z929⟩,⟨(R u71 Z1144 71),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z4065,(R u71 Z1144 71)⟩⟩,⟨⟨Z506,Z1510,(R u50 Z2547 50),Z506⟩,⟨(R u71 Z723 71),(R u50 Z1705 50),Z2843,(R u71 Z723 71)⟩,⟨Z990,(R u6 Z1925 6),Z3501,Z990⟩,⟨(R u57 Z1229 57),Z2267,Z4092,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1371 u89 89) u123 123),(R u62 Z2343 62),Z4141⟩,⟨Z574,Z1563,(R u60 (R u50 Z2649 50) 60),Z574⟩,⟨(R u1 Z798 1),Z1783,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z798 1)⟩,⟨Z1057,(R u7 Z1978 7),Z3756,Z1057⟩⟩,⟨⟨(R u1 Z373 1),Z1407,Z2392,(R u1 Z373 1)⟩,⟨(R Z628 u69 69),Z1586,(R (R Z2725 u61 61) u181 181),(R Z628 u69 69)⟩,⟨Z898,Z1846,Z3328,Z898⟩,⟨(R u70 Z1103 70),(R u57 (R u42 Z2070 42) 57),Z4031,(R u70 Z1103 70)⟩⟩,⟨⟨(R u90 Z459 90),(R (R Z1477 u89 89) u125 125),(R Z2484 u111 111),(R u90 Z459 90)⟩,⟨(R u7 Z688 7),(R u1 Z1644 1),(R (R (R Z2800 u114 114) u120 120) u126 126),(R u7 Z688 7)⟩,⟨Z937,Z1890,Z3390,Z937⟩,⟨(R u71 Z1152 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4072,(R u71 Z1152 71)⟩⟩,⟨⟨Z513,(R u90 Z1519 90),(R (R (R u50 Z2563 50) u58 58) u178 178),Z513⟩,⟨Z745,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2847,Z745⟩,⟨Z1002,(R u70 Z1941 70),Z3560,Z1002⟩,⟨(R u57 Z1235 57),(R (R Z2299 u61 61) u173 173),(R (R Z4098 u56 56) u120 120),(R u57 Z1235 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1322,(R (R (R Z2325 u105 105) u111 111) u125 125),(R (R Z4109 u56 56) u120 120)⟩,⟨(R Z526 u67 67),Z1541,(R (R Z2616 u59 59) u179 179),(R Z526 u67 67)⟩,⟨Z758,Z1754,(R u57 Z2927 57),Z758⟩,⟨Z1032,(R u70 Z1950 70),Z3611,Z1032⟩⟩,⟨⟨(R u70 Z278 70),(R u60 Z1382 60),Z2359,(R (R Z4154 u56 56) u120 120)⟩,⟨Z580,Z1569,(R u60 (R u50 Z2662 50) 60),Z580⟩,⟨(R u65 Z824 65),(R Z1795 u67 67),(R (R Z3261 u111 111) u125 125),(R u65 Z824 65)⟩,⟨(R u6 Z1073 6),(R u71 Z2003 71),Z3854,(R u6 Z1073 6)⟩⟩,⟨⟨(R u65 Z396 65),Z1418,Z2401,(R u65 Z396 65)⟩,⟨(R u6 Z650 6),(R (R Z1610 u64 64) u160 160),(R (R Z2748 u113 113) u125 125),(R u6 Z650 6)⟩,⟨Z911,Z1851,Z3372,Z911⟩,⟨(R u7 Z1118 7),(R u57 Z2081 57),Z4039,(R u7 Z1118 7)⟩⟩,⟨⟨Z490,(R u62 Z1490 62),(R u57 (R u50 Z2496 50) 57),Z490⟩,⟨(R u7 Z701 7),(R u65 Z1670 65),Z2819,(R u7 Z701 7)⟩,⟨(R Z950 u67 67),(R u6 Z1912 6),Z3425,(R Z950 u67 67)⟩,⟨(R (R Z1186 u8 8) u56 56),(R (R (R Z2217 u105 105) u111 111) u123 123),Z4080,(R (R Z1186 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1344 u59 59) u155 155),(R u42 Z2330 42),Z4126⟩,⟨(R (R Z552 u44 44) u140 140),Z1549,Z2639,(R (R Z552 u44 44) u140 140)⟩,⟨Z777,(R Z1769 u3 3),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),Z777⟩,⟨Z1039,(R u7 Z1965 7),Z3651,Z1039⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u60 Z1394 60),(R (R Z2381 u106 106) u126 126),(R (R Z4164 u56 56) u120 120)⟩,⟨Z613,Z1573,(R (R (R Z2695 u114 114) u120 120) u124 124),Z613⟩,⟨(R u50 Z849 50),(R (R Z1824 u44 44) u164 164),(R (R (R Z3312 u120 120) u124 124) u126 126),(R u50 Z849 50)⟩,⟨(R u70 Z1086 70),Z2038,Z4017,(R u70 Z1086 70)⟩⟩,⟨⟨Z421,Z1434,(R (R (R Z2456 u44 44) u64 64) u176 176),Z421⟩,⟨(R u70 Z664 70),Z1622,Z2753,(R u70 Z664 70)⟩,⟨Z925,(R Z1876 u5 5),Z3378,Z925⟩,⟨(R u7 Z1130 7),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z4047,(R u7 Z1130 7)⟩⟩,⟨⟨Z501,(R Z1502 u26 26),(R u57 Z2503 57),Z501⟩,⟨(R u71 Z714 71),Z1693,Z2824,(R u71 Z714 71)⟩,⟨Z984,(R u6 Z1921 6),Z3472,Z984⟩,⟨Z1200,Z2254,(R (R Z4086 u56 56) u120 120),Z1200⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z1348 u59 59) u155 155),(R u42 Z2340 42),Z4132⟩,⟨Z558,Z1555,(R (R Z2644 u113 113) u123 123),Z558⟩,⟨(R Z787 u72 72),Z1777,Z3231,(R Z787 u72 72)⟩,⟨Z1048,(R u7 Z1974 7),Z3689,Z1048⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u90 Z1403 90),Z2388,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z622,Z1579,Z2713,Z622⟩,⟨(R u90 Z876 90),Z1837,Z3319,(R u90 Z876 90)⟩,⟨(R u70 Z1095 70),(R (R Z2061 u72 72) u120 120),Z4024,(R u70 Z1095 70)⟩⟩,⟨⟨Z448,(R (R Z1454 u61 61) u157 157),Z2473,Z448⟩,⟨(R u70 Z679 70),Z1636,(R u62 Z2762 62),(R u70 Z679 70)⟩,⟨Z931,Z1884,Z3385,Z931⟩,⟨(R u71 Z1146 71),Z2170,Z4067,(R u71 Z1146 71)⟩⟩,⟨⟨Z507,(R u90 Z1512 90),(R u50 Z2551 50),Z507⟩,⟨(R u71 Z726 71),(R u50 (R u42 Z1707 42) 50),Z2844,(R u71 Z726 71)⟩,⟨Z998,(R u70 Z1935 70),Z3522,Z998⟩,⟨(R u57 Z1231 57),(R (R Z2275 u106 106) u124 124),Z4094,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1372 u89 89) u123 123),(R u62 Z2345 62),Z4142⟩,⟨Z576,Z1564,(R u50 Z2651 50),Z576⟩,⟨(R u1 Z800 1),Z1784,Z3246,(R u1 Z800 1)⟩,⟨(R u6 Z1060 6),(R u71 Z1988 71),Z3757,(R u6 Z1060 6)⟩⟩,⟨⟨(R u1 Z376 1),Z1409,Z2394,(R u1 Z376 1)⟩,⟨Z633,Z1587,Z2729,Z633⟩,⟨Z900,Z1847,Z3351,Z900⟩,⟨Z1105,(R u57 (R u42 Z2072 42) 57),Z4033,Z1105⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R (R Z1479 u89 89) u125 125),(R Z2485 u111 111),(R (R Z469 u66 66) u106 106)⟩,⟨(R u7 Z691 7),(R u1 Z1647 1),(R (R (R Z2801 u114 114) u120 120) u126 126),(R u7 Z691 7)⟩,⟨Z939,Z1892,Z3412,Z939⟩,⟨(R u71 Z1153 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z4073 u56 56) u120 120),(R u71 Z1153 71)⟩⟩,⟨⟨Z516,Z1534,(R (R (R u50 Z2565 50) u58 58) u178 178),Z516⟩,⟨Z746,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2849,Z746⟩,⟨Z1003,(R u70 Z1944 70),Z3582,Z1003⟩,⟨(R Z1237 u26 26),(R (R Z2301 u61 61) u173 173),Z4101,(R Z1237 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1328,(R (R Z2327 u105 105) u125 125),Z4112⟩,⟨Z527,Z1543,(R (R Z2618 u59 59) u179 179),Z527⟩,⟨(R Z760 u8 8),Z1760,(R u57 Z2928 57),(R Z760 u8 8)⟩,⟨Z1034,(R u70 Z1951 70),Z3613,Z1034⟩⟩,⟨⟨(R u70 Z279 70),(R u60 Z1384 60),(R (R Z2376 u106 106) u126 126),Z4157⟩,⟨(R Z601 u5 5),Z1570,(R u50 Z2663 50),(R Z601 u5 5)⟩,⟨(R u65 Z830 65),(R Z1798 u67 67),(R (R (R Z3263 u111 111) u123 123) u125 125),(R u65 Z830 65)⟩,⟨(R u6 Z1074 6),(R Z2005 u111 111),Z3866,(R u6 Z1074 6)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1426 u124 124),Z2404,(R u65 Z399 65)⟩,⟨(R u6 Z651 6),(R (R Z1612 u64 64) u160 160),(R Z2750 u125 125),(R u6 Z651 6)⟩,⟨Z913,Z1852,Z3373,Z913⟩,⟨(R u7 Z1120 7),(R u42 Z2122 42),Z4040,(R u7 Z1120 7)⟩⟩,⟨⟨Z493,(R u62 Z1491 62),(R u57 (R u50 Z2497 50) 57),Z493⟩,⟨(R u7 Z703 7),(R u65 Z1673 65),Z2820,(R u7 Z703 7)⟩,⟨Z951,(R u6 Z1915 6),Z3443,Z951⟩,⟨Z1190,(R (R (R Z2219 u105 105) u111 111) u123 123),Z4082,Z1190⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1345 u59 59) u155 155),(R u62 Z2332 62),Z4127⟩,⟨Z554,Z1550,(R (R Z2641 u113 113) u123 123),Z554⟩,⟨Z778,Z1773,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),Z778⟩,⟨Z1041,(R u7 Z1967 7),Z3661,Z1041⟩⟩,⟨⟨(R u71 Z311 71),(R u60 Z1395 60),Z2383,(R u71 Z311 71)⟩,⟨Z616,Z1575,(R (R (R Z2699 u114 114) u120 120) u124 124),Z616⟩,⟨(R u50 Z858 50),(R (R Z1825 u44 44) u164 164),(R (R (R Z3316 u120 120) u124 124) u126 126),(R u50 Z858 50)⟩,⟨(R u70 Z1089 70),Z2042,Z4018,(R u70 Z1089 70)⟩⟩,⟨⟨(R u42 Z425 42),(R (R Z1450 u61 61) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u42 Z425 42)⟩,⟨(R u70 Z667 70),Z1633,(R u62 (R u50 Z2758 50) 62),(R u70 Z667 70)⟩,⟨Z926,Z1880,Z3380,Z926⟩,⟨(R u71 Z1139 71),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z4063,(R u71 Z1139 71)⟩⟩,⟨⟨Z503,(R u90 Z1508 90),(R u57 Z2505 57),Z503⟩,⟨(R u71 Z717 71),(R u50 (R u42 Z1701 42) 50),(R Z2829 u56 56),(R u71 Z717 71)⟩,⟨Z987,(R u6 Z1923 6),Z3473,Z987⟩,⟨(R (R Z1212 u72 72) u120 120),Z2256,Z4089,(R (R Z1212 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨Z187,Z1365,(R u62 (R u42 Z2341 42) 62),(R (R Z4136 u56 56) u120 120)⟩,⟨Z560,Z1561,(R (R Z2646 u113 113) u123 123),Z560⟩,⟨Z792,Z1778,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z792⟩,⟨(R Z1051 u69 69),(R u7 Z1976 7),Z3690,(R Z1051 u69 69)⟩⟩,⟨⟨Z368,(R u90 Z1404 90),Z2389,Z368⟩,⟨Z625,Z1584,(R (R Z2721 u61 61) u181 181),Z625⟩,⟨(R u90 Z882 90),Z1839,Z3320,(R u90 Z882 90)⟩,⟨(R u70 Z1099 70),(R (R Z2062 u72 72) u120 120),Z4027,(R u70 Z1099 70)⟩⟩,⟨⟨(R u90 Z450 90),Z1468,(R Z2482 u111 111),(R u90 Z450 90)⟩,⟨Z682,Z1637,(R u62 (R u50 Z2770 50) 62),Z682⟩,⟨Z933,Z1886,Z3386,Z933⟩,⟨(R u71 Z1148 71),Z2183,Z4069,(R u71 Z1148 71)⟩⟩,⟨⟨Z510,(R u90 Z1513 90),(R u50 Z2553 50),Z510⟩,⟨(R u71 Z729 71),(R u50 (R u42 Z1710 42) 50),Z2845,(R u71 Z729 71)⟩,⟨Z999,(R u70 Z1938 70),Z3524,Z999⟩,⟨(R u57 Z1232 57),Z2276,Z4096,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z1374 u89 89) u123 123),(R u62 (R u42 Z2346 42) 62),(R (R Z4143 u56 56) u120 120)⟩,⟨Z577,Z1565,(R u60 Z2655 60),Z577⟩,⟨(R u1 Z804 1),Z1786,(R (R (R Z3258 u111 111) u123 123) u125 125),(R u1 Z804 1)⟩,⟨(R u6 Z1065 6),(R u71 Z1994 71),Z3823,(R u6 Z1065 6)⟩⟩,⟨⟨(R u1 Z379 1),(R u90 Z1412 90),Z2396,(R u1 Z379 1)⟩,⟨(R u6 Z641 6),Z1590,Z2730,(R u6 Z641 6)⟩,⟨Z902,Z1848,Z3352,Z902⟩,⟨Z1110,(R u57 (R u42 Z2074 42) 57),Z4034,Z1110⟩⟩,⟨⟨Z474,(R (R Z1480 u89 89) u125 125),(R Z2486 u111 111),Z474⟩,⟨(R u7 Z694 7),(R u1 Z1649 1),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u7 Z694 7)⟩,⟨Z942,Z1895,Z3415,Z942⟩,⟨(R u71 Z1155 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4076,(R u71 Z1155 71)⟩⟩,⟨⟨Z519,Z1535,(R (R (R u50 Z2567 50) u58 58) u178 178),Z519⟩,⟨Z749,Z1746,Z2850,Z749⟩,⟨Z1004,(R u70 Z1946 70),Z3586,Z1004⟩,⟨(R u122 (R u90 Z1313 90) 122),Z2311,Z4104,(R u122 (R u90 Z1313 90) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2436754 ok2436754)
