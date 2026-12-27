import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17181909224) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 11275378728) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 69825498701855)) (node (node (lf 1433735) (lf 3227907) (lf 1433735) (lf 1433735)) (node (lf 15906218155) (lf 1187864) (lf 15906218155) (lf 15906218155)) (lf 43435608825923) (lf 128108474425541)) (node (node (lf 10404368998033204142098) (lf 3244337) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (lf 6375989319) (lf 9150666052579048063144)) (node (node (lf 1335331) (lf 3490145) (lf 1335331) (lf 1335331)) (node (lf 94905178115550791936065562) (lf 138553498501216) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8120770585) (lf 140203907735787))) (node (node (node (lf 873787397950718084) (lf 14020088513050138345532) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 15301910628) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12685090977) (lf 140202699612367)) (node (node (lf 5570207763) (lf 3293453) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 15033573472) (lf 7449468967) (lf 7449468967)) (lf 44535120437257) (lf 56631493189671)) (node (node (lf 4093878299) (lf 3522875) (lf 4093878299) (lf 4093878299)) (node (lf 1499191) (lf 15704965174) (lf 1499191) (lf 1499191)) (lf 62127843434569) (lf 8781713157805590528170)) (node (node (lf 12013887651) (lf 3342701) (lf 12013887651) (lf 12013887651)) (node (lf 1548349) (lf 17047568510) (lf 1548349) (lf 1548349)) (lf 121510733373595) (lf 9372026984762366017710))) (node (node (node (lf 1237127) (lf 141304358887615) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034107016) (lf 196615) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 123709890896033)) (node (node (lf 46732801122323) (lf 3195163) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215841098488869093392) (lf 12080021528) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314768067) (lf 1908841)) (node (node (lf 14832345237) (lf 3227975) (lf 14832345237) (lf 14832345237)) (node (lf 855785096552431766) (lf 14227767368) (lf 855785096552431766) (lf 855785096552431766)) (lf 6107586627) (lf 132507057873101)) (node (node (lf 125905424130211) (lf 3375481) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021045) (lf 68725987057749) (lf 13577312605488242360368))) (node (node (node (lf 1417373) (lf 17249067233) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 15033491552) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505183301) (lf 15772459235)) (node (node (lf 10671546515) (lf 3162407) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 102265856147496) (lf 3959857203) (lf 3959857203)) (lf 13758980293) (lf 57731139051561)) (node (node (lf 10671579287) (lf 3277139) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974313) (lf 136353669906516) (lf 101717107974313) (lf 101717107974313)) (lf 120960574849172) (lf 8855504637150434525356)) (node (node (lf 30239724216359) (lf 3359103) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 123709890928845) (lf 9445818464107210014896)))) (node (node (node (node (lf 548883) (lf 140754200363192) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 12214902838) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371806279240076607646) (lf 15101321435)) (node (node (lf 1695919) (lf 3326211) (lf 1695919) (lf 1695919)) (node (lf 15906218149) (lf 12080783412) (lf 15906218149) (lf 15906218149)) (lf 12027628456416746422278) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 3424565) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782356) (lf 15704948788) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448523) (lf 1117024664621449384)) (node (node (lf 2886000675) (lf 3260771) (lf 2886000675) (lf 2886000675)) (node (lf 103916399648939) (lf 131956697071716) (lf 103916399648939) (lf 103916399648939)) (lf 1794139) (lf 132507192058063))) (node (node (node (lf 303109) (lf 140754468831420) (lf 303109) (lf 303109)) (node (lf 89464347826477860678565896) (lf 1917061) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 17248526497) (lf 9371954918371161129118)) (node (node (lf 5570256915) (lf 3244303) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 15436226662) (lf 12819243183) (lf 12819243183)) (lf 50032947060803) (lf 13208364209916567142438)) (node (node (lf 4093878293) (lf 3162431) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947542) (lf 139650191573046) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 62128917192777) (lf 1941613)) (node (node (lf 29139809902627) (lf 3342703) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570860077) (lf 138555109113976) (lf 68723570860077) (lf 68723570860077)) (lf 999920078253801626) (lf 9372022478413690945710))) (node (node (node (lf 79791760533807327459983364) (lf 140754603065534) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1342104577880981547) (lf 12080021511) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 97322144410151951708749891) (lf 1153045214564941984)) (node (node (lf 83418980732527781374738436) (lf 3178785) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 14227767320) (lf 11879702701) (lf 11879702701)) (lf 1679437) (lf 57731273498665)) (node (node (lf 4228128799) (lf 3457353) (lf 4228128799) (lf 4228128799)) (node (lf 31339772813337) (lf 15435874376) (lf 31339772813337) (lf 31339772813337)) (lf 5704933397) (lf 130307900350637)) (node (node (lf 99517413531813) (lf 3473785) (lf 99517413531813) (lf 99517413531813)) (lf 12685058205) (lf 68725718556749) (lf 132507192074449))) (node (node (node (lf 253969) (lf 141304224686305) (lf 253969) (lf 253969)) (node (lf 3020251173) (lf 15436144742) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 15504007363)) (node (node (lf 13745439023113) (lf 3375401) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691405347) (lf 123156577386536) (lf 3691405347) (lf 3691405347)) (lf 14832771277) (lf 66527500509225)) (node (node (lf 14966579351) (lf 3277145) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297257) (lf 125358956118106) (lf 136901614297257) (lf 136901614297257)) (lf 1622166) (lf 1957999)) (node (node (lf 56628540137507) (lf 3473791) (lf 56628540137507) (lf 56628540137507)) (lf 12819325111) (lf 139103322218653) (lf 9445818463007429755056)))) (node (node (node (node (lf 1335429) (lf 8523833435) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1089608) (lf 1384489) (lf 1384489)) (lf 17248542909) (lf 15101321423)) (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (node (lf 3288719403) (lf 12483436602) (lf 3288719403) (lf 3288719403)) (lf 15503843527) (lf 1062977070778040516)) (node (node (lf 120409073901723) (lf 3408183) (lf 120409073901723) (lf 120409073901723)) (node (lf 99517816152213) (lf 139650057355316) (lf 99517816152213) (lf 99517816152213)) (lf 13893198023) (lf 130307900334251)) (node (node (lf 87650737709102135901454371) (lf 3457381) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911276699) (lf 15705358438) (lf 105015911276699) (lf 105015911276699)) (lf 52232909905947) (lf 140203773485287))) (node (node (node (lf 1351813) (lf 1153060608667254972) (lf 1351813) (lf 1351813)) (node (lf 128104984289445) (lf 16644087928) (lf 128104984289445) (lf 128104984289445)) (lf 1153025970829394080) (lf 6510338129)) (node (node (lf 12013707411) (lf 3391763) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 16107315312) (lf 16040452267) (lf 16040452267)) (lf 120410416455883) (lf 128108608413863)) (node (node (lf 10805813403) (lf 3350935) (lf 10805813403) (lf 10805813403)) (node (lf 101717107957911) (lf 123157785346106) (lf 101717107957911) (lf 101717107957911)) (lf 132506252353743) (lf 68727060930637)) (node (node (lf 55528357437477) (lf 3457393) (lf 55528357437477) (lf 55528357437477)) (lf 11658617006051033448476) (lf 53332555817045) (lf 62129856946225))) (node (node (node (lf 630801) (lf 141304359002361) (lf 630801) (lf 630801)) (node (lf 102815948431523) (lf 12482723847) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 1859683)) (node (node (lf 117110136348821) (lf 3359011) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686383) (lf 15435874328) (lf 16174686383) (lf 16174686383)) (lf 5436448837) (lf 66527500755017)) (node (node (lf 6375596059) (lf 3342667) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136281) (lf 16912449608) (lf 66524279136281) (lf 66524279136281)) (lf 6241820693) (lf 132507057823949)) (node (node (lf 6641602578041397330052) (lf 3219847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971885) (lf 123709890977997) (lf 141303419347177))) (node (node (node (lf 385055) (lf 17249018097) (lf 385055) (lf 385055)) (node (lf 4094042157) (lf 16107233392) (lf 4094042157) (lf 4094042157)) (lf 125908377182403) (lf 8634112179769926238370)) (node (node (lf 1677893641) (lf 3522857) (lf 1677893641) (lf 1677893641)) (node (lf 12148170915) (lf 131952670539816) (lf 12148170915) (lf 12148170915)) (lf 15906611405) (lf 136905372803303)) (node (node (lf 53328528793625) (lf 3440987) (lf 53328528793625) (lf 53328528793625)) (node (lf 16711622825) (lf 136354072559706) (lf 16711622825) (lf 16711622825)) (lf 8120967253) (lf 69826572574799)) (node (node (lf 88859811120685952352403462) (lf 1105925) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819292335) (lf 9298167940976811278492) (lf 811059)))) (node (node (node (node (lf 1597575) (lf 68726792364093) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 14630821978) (lf 31339370061861) (lf 31339370061861)) (lf 12819243169) (lf 140202833862815)) (node (node (lf 1712273) (lf 3178765) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 14228267092) (lf 3154468903) (lf 3154468903)) (lf 40136939708425) (lf 1062977070777794724)) (node (node (lf 981886983952629915) (lf 3211577) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163571348) (lf 119858981978166) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714439) (lf 131407411765419)) (node (node (lf 15235063971) (lf 3424615) (lf 15235063971) (lf 15235063971)) (node (lf 855787295844221082) (lf 139653412798566) (lf 855787295844221082) (lf 855787295844221082)) (lf 104576584816600607743361050) (lf 140203773485231))) (node (node (node (lf 188423) (lf 1720444884832075838) (lf 188423) (lf 188423)) (node (lf 8560118009301034123428) (lf 17046741118) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 141302345490653)) (node (node (lf 801725406134829203) (lf 3277077) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 8781505959783715651750) (lf 16912621692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314784459) (lf 1071984270166999206)) (node (node (lf 10805813397) (lf 3227973) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 131953878499386) (lf 105015642742935) (lf 105015642742935)) (lf 1080987069898653840) (lf 13429734148748914294828)) (node (node (lf 88255274378863047984037892) (lf 3424627) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12685107357) (lf 68725718605909) (lf 13577312605488510992464))) (node (node (node (lf 9887797121271134814212) (lf 141304358969569) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 14227767303) (lf 129204361715875) (lf 129204361715875)) (lf 42336097181763) (lf 6913024067)) (node (node (lf 30238247673875) (lf 3178789) (lf 30238247673875) (lf 30238247673875)) (node (lf 16174686377) (lf 16912449560) (lf 16174686377) (lf 16174686377)) (lf 7315497029) (lf 62129454227529)) (node (node (lf 10805829787) (lf 3457359) (lf 10805829787) (lf 10805829787)) (node (lf 66524279021593) (lf 125358553464916) (lf 66524279021593) (lf 66524279021593)) (lf 14765695172) (lf 139104127590605)) (node (node (lf 8412526040113757855876) (lf 3441021) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 34638576148511) (lf 139103053766869) (lf 141303419314385))) (node (node (node (lf 1302673) (lf 3162371) (lf 1302673) (lf 1302673)) (node (lf 7315365933) (lf 16912539772) (lf 7315365933) (lf 7315365933)) (lf 1026937276495052932) (lf 13134568226422340206628)) (node (node (lf 50031738724379) (lf 3260715) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388627) (lf 100067638165556) (lf 12282388627) (lf 12282388627)) (lf 6376005711) (lf 132506789388457)) (node (node (lf 123705863954589) (lf 3211615) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064487963) (lf 126458870415456) (lf 33539064487963) (lf 33539064487963)) (lf 8120868889) (lf 13503521126143398363182)) (node (node (lf 100617059377319) (lf 1187973) (lf 100617059377319) (lf 100617059377319)) (lf 17114325151) (lf 53332690034767) (lf 1851570))))) (node (node (node (node (node (lf 286727) (lf 140754200363192) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 12080021509) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866527) (lf 69825364451407)) (node (node (lf 1695879) (lf 3260675) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 11274616849) (lf 11879686309) (lf 11879686309)) (lf 56629748359235) (lf 128108474425509)) (node (node (lf 102815008792731) (lf 3309873) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834789) (lf 123157382692916) (lf 33538661834789) (lf 33538661834789)) (lf 7449731143) (lf 1080992019110461608)) (node (node (lf 2617548835) (lf 3514795) (lf 2617548835) (lf 2617548835)) (node (lf 94905178124557991190806554) (lf 139653010145376) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1549304248956256328) (lf 132507192090831))) (node (node (node (lf 1089541) (lf 141304224653533) (lf 1089541) (lf 1089541)) (node (lf 89464347790445215167578120) (lf 15435874309) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 17248526521) (lf 140202699612319)) (node (node (lf 1812127763) (lf 3326221) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 15301640209) (lf 7449600047) (lf 7449600047)) (lf 4899512329) (lf 13208364209916567371846)) (node (node (lf 6241361947) (lf 3178813) (lf 6241361947) (lf 6241361947)) (node (lf 34638441930791) (lf 131953610063926) (lf 34638441930791) (lf 34638441930791)) (lf 62128917192783) (lf 1071986469458493610)) (node (node (lf 15235113123) (lf 3162479) (lf 15235113123) (lf 15235113123)) (node (lf 33539064504365) (lf 136355548954736) (lf 33539064504365) (lf 33539064504365)) (lf 122610245001371) (lf 8855513644349823500462))) (node (node (node (lf 1368199) (lf 141304358756543) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 1105944) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 141302345474209)) (node (node (lf 29139004497941) (lf 3244315) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 12214255640) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 981897982156300482) (lf 62129454243941)) (node (node (lf 14832607389) (lf 3342663) (lf 14832607389) (lf 14832607389)) (node (lf 855784546461073558) (lf 14630469704) (lf 855784546461073558) (lf 855784546461073558)) (lf 6107586579) (lf 132507057873069)) (node (node (lf 99517413499043) (lf 3408249) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021037) (lf 53332555767837) (lf 13577312604388730732592))) (node (node (node (lf 1679517) (lf 141304224751857) (lf 1679517) (lf 1679517)) (node (lf 1053944578930204834) (lf 15301640199) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042054213) (lf 15369789635)) (node (node (lf 12282159251) (lf 3211559) (lf 12282159251) (lf 12282159251)) (node (lf 3557187619) (lf 11274879016) (lf 3557187619) (lf 3557187619)) (lf 14832738507) (lf 66528037642313)) (node (node (lf 12819095707) (lf 3391829) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297269) (lf 138552693194836) (lf 136901614297269) (lf 136901614297269)) (lf 14966907031) (lf 9298240007368015970476)) (node (node (lf 56628003282983) (lf 3383707) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 139103322218709) (lf 8892402629997261095088)))) (node (node (node (node (lf 548899) (lf 8523849851) (lf 548899) (lf 548899)) (node (lf 8486322021408760414342) (lf 12482723845) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12819341497) (lf 123710025195727)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906349229) (lf 12214255633) (lf 15906349229) (lf 15906349229)) (lf 13893165251) (lf 130307766132901)) (node (node (lf 120409073885339) (lf 3473717) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363446580124630417428) (lf 131953475846196) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448519) (lf 131407546245347)) (node (node (lf 3422871587) (lf 3375461) (lf 3422871587) (lf 3422871587)) (node (lf 103916399648923) (lf 136354743648356) (lf 103916399648923) (lf 103916399648923)) (lf 52233044189267) (lf 132507192058031))) (node (node (node (lf 565253) (lf 140754468700348) (lf 565253) (lf 565253)) (node (lf 97318121824421) (lf 16107044869) (lf 97318121824421) (lf 97318121824421)) (lf 855787295642878112) (lf 1843297)) (node (node (lf 82814444134824463330082835) (lf 3260687) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040468655) (lf 1916945) (lf 16040468655) (lf 16040468655)) (lf 50033081278531) (lf 128108608643271)) (node (node (lf 6241361941) (lf 3211583) (lf 6241361941) (lf 6241361941)) (node (lf 11437233557518980268054) (lf 12482838586) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 101553310987325458780586000) (lf 68727060930661)) (node (node (lf 55528088969251) (lf 3375473) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570860061) (lf 139654620758136) (lf 68723570860061) (lf 68723570860061)) (lf 120960977551514) (lf 1974385))) (node (node (node (lf 79174032212100) (lf 140754602934462) (lf 79174032212100) (lf 79174032212100)) (node (lf 96218878664867) (lf 12080701492) (lf 96218878664867) (lf 96218878664867)) (lf 13356277955) (lf 9445746397716005126304)) (node (node (lf 99516339626131) (lf 3211553) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 14630469656) (lf 132503030849709) (lf 132503030849709)) (lf 5436448843) (lf 66528037642343)) (node (node (lf 6375612447) (lf 3162443) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136309) (lf 1917000) (lf 66524279136309) (lf 66524279136309)) (lf 51132995624981) (lf 139104127639757)) (node (node (lf 125905692598437) (lf 3506553) (lf 125905692598437) (lf 125905692598437)) (lf 16980091061) (lf 68725718556701) (lf 132507192074417))) (node (node (node (lf 385041) (lf 17249050865) (lf 385041) (lf 385041)) (node (lf 4094009387) (lf 1916935) (lf 4094009387) (lf 4094009387)) (lf 97926681115943859833552900) (lf 15504007331)) (node (node (lf 1677910025) (lf 3408169) (lf 1677910025) (lf 1677910025)) (node (lf 3959840803) (lf 125355600674856) (lf 3959840803) (lf 3959840803)) (lf 15906513101) (lf 132506789404901)) (node (node (lf 14966841503) (lf 3342681) (lf 14966841503) (lf 14966841503)) (node (lf 12416622761) (lf 126458467762266) (lf 12416622761) (lf 12416622761)) (lf 14899789974) (lf 69826572574823)) (node (node (lf 56628540203047) (lf 3506559) (lf 56628540203047) (lf 56628540203047)) (lf 12819325103) (lf 139103053717709) (lf 1007715)))) (node (node (node (node (lf 1597573) (lf 8523833403) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 14227767301) (lf 26940786663461) (lf 26940786663461)) (lf 12819308721) (lf 17114603743)) (node (node (lf 663569) (lf 3547567) (lf 663569) (lf 663569)) (node (lf 3288719399) (lf 589841) (lf 3288719399) (lf 3288719399)) (lf 1035941177349128326) (lf 1062977070778040484)) (node (node (lf 120409073868947) (lf 3424567) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447573) (lf 102266795671606) (lf 103916265447573) (lf 103916265447573)) (lf 14966972619) (lf 130307900137643)) (node (node (lf 11208532131) (lf 3539301) (lf 11208532131) (lf 11208532131)) (node (lf 105015911211163) (lf 131956831289446) (lf 105015911211163) (lf 105015911211163)) (lf 104576584825608357357961290) (lf 131407411994831))) (node (node (node (lf 1613957) (lf 2089087) (lf 1613957) (lf 1613957)) (node (lf 128105521160357) (lf 16912449541) (lf 128105521160357) (lf 128105521160357)) (lf 1153025970560958624) (lf 6510321745)) (node (node (lf 10403111059) (lf 3178773) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 16643981329) (lf 12819226791) (lf 12819226791)) (lf 129206509478091) (lf 131407143526567)) (node (node (lf 10537361557) (lf 3547567) (lf 10537361557) (lf 10537361557)) (node (lf 101717107859607) (lf 125356808634426) (lf 101717107859607) (lf 101717107859607)) (lf 132506252353741) (lf 68727060930605)) (node (node (lf 55528894308389) (lf 3482023) (lf 55528894308389) (lf 55528894308389)) (lf 11658900734477227884572) (lf 53332555817037) (lf 62129856913489))) (node (node (node (lf 368669) (lf 141304359002353) (lf 368669) (lf 368669)) (node (lf 129204227498147) (lf 12483354682) (lf 129204227498147) (lf 129204227498147)) (lf 15235342531) (lf 6913040483)) (node (node (lf 810733704834072708) (lf 3391779) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879686313) (lf 1916952) (lf 11879686313) (lf 11879686313)) (lf 6241787981) (lf 66527500754985)) (node (node (lf 4228112407) (lf 3457357) (lf 4228112407) (lf 4228112407)) (node (lf 31339638497305) (lf 17046683720) (lf 31339638497305) (lf 31339638497305)) (lf 5704818709) (lf 132507057823917)) (node (node (lf 8412490009117514285188) (lf 3375485) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971869) (lf 139103322218715) (lf 132507057856689))) (node (node (node (lf 647199) (lf 17249018081) (lf 647199) (lf 647199)) (node (lf 7315267629) (lf 16643981319) (lf 7315267629) (lf 7315267629)) (lf 125908377247941) (lf 1876069)) (node (node (lf 3825410069) (lf 3162411) (lf 3825410069) (lf 3825410069)) (node (lf 12148170899) (lf 136350717116456) (lf 12148170899) (lf 12148170899)) (lf 1695823) (lf 132506789404841)) (node (node (lf 53328528777241) (lf 3178845) (lf 53328528777241) (lf 53328528777241)) (node (lf 1116994424628740264) (lf 138553095848026) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 6510256153) (lf 69826572574767)) (node (node (lf 96218610196643) (lf 1089543) (lf 96218610196643) (lf 96218610196643)) (lf 12819292319) (lf 9298154428528259072156) (lf 679987)))) (node (node (node (node (lf 1335443) (lf 1711436586065690716) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 15033171973) (lf 26940786647049) (lf 26940786647049)) (lf 17248542897) (lf 14967070927)) (node (node (lf 1204243) (lf 3195149) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 14630469649) (lf 4228243499) (lf 4228243499)) (lf 5436416071) (lf 1892455)) (node (node (lf 1286173) (lf 3359035) (lf 1286173) (lf 1286173)) (node (lf 828761849185206420) (lf 123157516910646) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040845519) (lf 129207851638955)) (node (node (lf 11476983971) (lf 3457383) (lf 11476983971) (lf 11476983971)) (node (lf 855787295844155546) (lf 16108044400) (lf 855787295844155546) (lf 855787295844155546)) (lf 104576584825607806998102042) (lf 140203773452495))) (node (node (node (lf 319495) (lf 1720444884831944766) (lf 319495) (lf 319495)) (node (lf 8560081976655523119240) (lf 139271) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 123710025212065)) (node (node (lf 1220629) (lf 3227927) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 17046683665) (lf 1450033) (lf 1450033)) (lf 120410416439491) (lf 1044962122311188646)) (node (node (lf 12684894365) (lf 3293509) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552530086) (lf 136351925076026) (lf 855785096552530086) (lf 855785096552530086)) (lf 6107603027) (lf 13429788193594314162220)) (node (node (lf 88255274414894044026257412) (lf 3473779) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 16980091067) (lf 68725718605901) (lf 13577312605488510992432))) (node (node (node (lf 1286289) (lf 17249067257) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 14228185172) (lf 129205167055019) (lf 129205167055019)) (lf 55530236715075) (lf 6913024035)) (node (node (lf 30238650343447) (lf 3195173) (lf 30238650343447) (lf 30238650343447)) (node (lf 8855234388183685070992) (lf 17046683672) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315628109) (lf 62129454227497)) (node (node (lf 10805829783) (lf 3178833) (lf 10805829783) (lf 10805829783)) (node (lf 11511308765289750265880) (lf 126458065109076) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 14765695124) (lf 139104127590573)) (node (node (lf 1368103) (lf 3473789) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 121510733455517) (lf 141303419314353))) (node (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (node (lf 11879686315) (lf 17046683655) (lf 11879686315) (lf 11879686315)) (lf 8412670172895966150788) (lf 13134550210374361710628)) (node (node (lf 50031738740763) (lf 3309867) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 102266661453876) (lf 12550824099) (lf 12550824099)) (lf 7449747535) (lf 136904835899561)) (node (node (lf 15100813471) (lf 3318163) (lf 15100813471) (lf 15100813471)) (node (lf 34638576115739) (lf 15705309280) (lf 34638576115739) (lf 34638576115739)) (lf 8120967241) (lf 13503584177088541343790)) (node (node (lf 127005338443943) (lf 196613) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309487) (lf 69825498701915) (lf 2039929))))) (node (node (node (node (node (lf 548871) (lf 17181909176) (lf 548871) (lf 548871)) (node (lf 127005875364007) (lf 12080685108) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833775) (lf 69825364451359)) (node (node (lf 1433759) (lf 3285391) (lf 1433759) (lf 1433759)) (node (lf 15906250925) (lf 11275477032) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 130307497681093)) (node (node (lf 120407194837147) (lf 3375413) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834773) (lf 125356405981236) (lf 33538661834773) (lf 33538661834773)) (lf 7449862223) (lf 1117020816129425576)) (node (node (lf 2885984291) (lf 3195235) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559987) (lf 126459138850916) (lf 105016045559987) (lf 105016045559987)) (lf 1549304248150851608) (lf 132507192090799))) (node (node (node (lf 73733) (lf 139104127525053) (lf 73733) (lf 73733)) (node (lf 89464347826474012186542088) (lf 15436128358) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12685025441) (lf 17114587343)) (node (node (lf 5570224147) (lf 3162383) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 15302008932) (lf 11879702699) (lf 11879702699)) (lf 99135754491495030974873608) (lf 13208364209916567371814)) (node (node (lf 2214830101) (lf 3277117) (lf 2214830101) (lf 2214830101)) (node (lf 34638307581975) (lf 136351656640566) (lf 34638307581975) (lf 34638307581975)) (lf 62127843418185) (lf 1062978719843958954)) (node (node (lf 8338730055520019054755) (lf 3285391) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 33539064504349) (lf 138554572243056) (lf 33539064504349) (lf 33539064504349)) (lf 122060556427466) (lf 9372026984762365821102))) (node (node (node (lf 1630343) (lf 140203773386943) (lf 1630343) (lf 1630343)) (node (lf 32438613270563) (lf 11274616839) (lf 32438613270563) (lf 32438613270563)) (lf 6644359235) (lf 1153045214564942032)) (node (node (lf 46732801155093) (lf 3277083) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914660876304) (lf 12482723864) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1053955576194228418) (lf 66527500755045)) (node (node (lf 8117414157133615939732) (lf 3375433) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515577) (lf 15033172040) (lf 1515577) (lf 1515577)) (lf 12470404363979179180050) (lf 139104127639781)) (node (node (lf 125905692565667) (lf 3424633) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021021) (lf 68725987057741) (lf 132507192107241))) (node (node (node (lf 1679533) (lf 141304224751841) (lf 1679533) (lf 1679533)) (node (lf 1053944579064422562) (lf 15301927012) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042086981) (lf 15369789603)) (node (node (lf 12282224791) (lf 3227943) (lf 12282224791) (lf 12282224791)) (node (lf 3557187603) (lf 116559507521576) (lf 3557187603) (lf 3557187603)) (lf 15906480331) (lf 66528037642281)) (node (node (lf 14966579355) (lf 3424597) (lf 14966579355) (lf 14966579355)) (node (lf 12416639145) (lf 139652204838996) (lf 12416639145) (lf 12416639145)) (lf 1818822) (lf 9298226494919463764140)) (node (node (lf 56628540153895) (lf 3408255) (lf 56628540153895) (lf 56628540153895)) (lf 11732412989545260630046) (lf 123709890928797) (lf 9445818464107209818288)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389615707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707362447494) (lf 12483338298) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12819341489) (lf 140202833862875)) (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (node (lf 8707709976289488486564) (lf 12215001142) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486173379) (lf 128108474179749)) (node (node (lf 102815008776339) (lf 3522869) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 136351522422836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966989007) (lf 131407546245323)) (node (node (lf 6644097059) (lf 3391845) (lf 6644097059) (lf 6644097059)) (node (lf 103916399583387) (lf 138553766936676) (lf 103916399583387) (lf 103916399583387)) (lf 52233044189211) (lf 140203907735759))) (node (node (node (lf 1122437) (lf 1153060608667254972) (lf 1122437) (lf 1122437)) (node (lf 128104447402149) (lf 16107217008) (lf 128104447402149) (lf 128104447402149)) (lf 1153025970829459632) (lf 6510338141)) (node (node (lf 10134659219) (lf 3293455) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 1917073) (lf 11745452199) (lf 11745452199)) (lf 1486230763086635074) (lf 131407277777095)) (node (node (lf 6241624093) (lf 3277119) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579116744491030) (lf 116560715481146) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 101553901283135817486237712) (lf 62129722662989)) (node (node (lf 55528894275619) (lf 3408241) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570810925) (lf 139654889193596) (lf 68723570810925) (lf 68723570810925)) (lf 122060489179290) (lf 62129856946281))) (node (node (node (lf 237585) (lf 1153061708313116862) (lf 237585) (lf 237585)) (node (lf 102816082665643) (lf 12214255623) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 1153045214564843680)) (node (node (lf 117108525670547) (lf 3277089) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702697) (lf 15033171992) (lf 11879702697) (lf 11879702697)) (lf 5167996997) (lf 62129454243913)) (node (node (lf 2080595991) (lf 3195211) (lf 2080595991) (lf 2080595991)) (node (lf 31339772715033) (lf 16107044936) (lf 31339772715033) (lf 31339772715033)) (lf 46734814781461) (lf 139104127639725)) (node (node (lf 125906229469349) (lf 3539321) (lf 125906229469349) (lf 125906229469349)) (lf 16980091053) (lf 105180088500219139439820828) (lf 141303419363505))) (node (node (node (lf 647185) (lf 17249050849) (lf 647185) (lf 647185)) (node (lf 7315234859) (lf 1917063) (lf 7315234859) (lf 7315234859)) (lf 117111747289283) (lf 15772442819)) (node (node (lf 3825410071) (lf 3424553) (lf 3825410071) (lf 3825410071)) (node (lf 12282405043) (lf 126455112319016) (lf 12282405043) (lf 12282405043)) (lf 14832738501) (lf 136904835916005)) (node (node (lf 8191210140627843104918) (lf 3359067) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622837) (lf 15705260122) (lf 16711622837) (lf 16711622837)) (lf 14899789974) (lf 62129856897103)) (node (node (lf 88858040197222780681601030) (lf 3539327) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819325087) (lf 139103053717661) (lf 1007667)))) (node (node (node (node (lf 1204359) (lf 8255135803) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 14228168788) (lf 57727112241189) (lf 57727112241189)) (lf 12819308705) (lf 15101321375)) (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 1187912) (lf 4228259887) (lf 4228259887)) (lf 44535120453701) (lf 1044961022799544484)) (node (node (lf 837756402579759250) (lf 3473719) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 12214403126) (lf 103915996881045) (lf 103915996881045)) (lf 16040714443) (lf 131407411962059)) (node (node (lf 11476967587) (lf 3359079) (lf 11476967587) (lf 11476967587)) (node (lf 102816351084699) (lf 136354877866086) (lf 102816351084699) (lf 102816351084699)) (lf 104576584825608357357961242) (lf 131407411994799))) (node (node (node (lf 1105927) (lf 69826438225983) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 16912523388) (lf 128105521225897) (lf 128105521225897)) (lf 1153024871049330848) (lf 12986944728738600452128)) (node (node (lf 12013723795) (lf 3195157) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 16644186232) (lf 16040452263) (lf 16040452263)) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 12684861595) (lf 3424579) (lf 12684861595) (lf 12684861595)) (node (lf 105015642841239) (lf 126456320278586) (lf 105015642841239) (lf 105015642841239)) (lf 1008921229322190992) (lf 68726792429645)) (node (node (lf 55528894341157) (lf 3359091) (lf 55528894341157) (lf 55528894341157)) (lf 12685107381) (lf 68725987057755) (lf 62129722695761))) (node (node (node (lf 630813) (lf 17249067261) (lf 630813) (lf 630813)) (node (lf 129205167038635) (lf 589831) (lf 129205167038635) (lf 129205167038635)) (lf 1017924579749298371) (lf 6778806339)) (node (node (lf 954848892909928580) (lf 3424547) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 132503030833321) (lf 16107044888) (lf 132503030833321) (lf 132503030833321)) (lf 7315529805) (lf 57731273269289)) (node (node (lf 6375596055) (lf 3490125) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119913) (lf 119860995244116) (lf 66524279119913) (lf 66524279119913)) (lf 12544200348022960848916) (lf 139104396091597)) (node (node (lf 8412526037914533249156) (lf 3391869) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298010295745849426076) (lf 123709890977949) (lf 141303419347153))) (node (node (node (lf 647215) (lf 17248952545) (lf 647215) (lf 647215)) (node (lf 4094009381) (lf 16644104312) (lf 4094009381) (lf 4094009381)) (lf 954875284410613892) (lf 59930162520101)) (node (node (lf 1269787) (lf 3195179) (lf 1269787) (lf 1269787)) (node (lf 12550856883) (lf 138549740404776) (lf 12550856883) (lf 12550856883)) (lf 5436465227) (lf 136904835915945)) (node (node (lf 10625473221738958618640) (lf 3277149) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1531963) (lf 139652607492186) (lf 1531963) (lf 1531963)) (lf 8120868937) (lf 69826438291535)) (node (node (lf 100616656707747) (lf 1106053) (lf 100616656707747) (lf 100616656707747)) (lf 17114325175) (lf 9298167940976408625308) (lf 1666398938913718322)))) (node (node (node (node (lf 1597587) (lf 1711436586065690684) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 15033475168) (lf 57727649128485) (lf 57727649128485)) (lf 17248542881) (lf 17114587355)) (node (node (lf 1543675923) (lf 3244301) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 14630920282) (lf 7449468971) (lf 7449468971)) (lf 44535120453641) (lf 61029942616163)) (node (node (lf 2214830107) (lf 3391803) (lf 2214830107) (lf 2214830107)) (node (lf 846776247694688404) (lf 125356540198966) (lf 846776247694688404) (lf 846776247694688404)) (lf 8781650092566125297862) (lf 1071986469458690250)) (node (node (lf 12013854883) (lf 3539303) (lf 12013854883) (lf 12013854883)) (node (lf 846779546229620890) (lf 16644915320) (lf 846779546229620890) (lf 846779546229620890)) (lf 122610379350219) (lf 140203773452463))) (node (node (node (lf 581639) (lf 14093884496544365527102) (lf 581639) (lf 581639)) (node (lf 8560118005452542083208) (lf 1105937) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570601027) (lf 123710025113761)) (node (node (lf 29138736029715) (lf 3277079) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688745) (lf 17046839422) (lf 62125695688745) (lf 62125695688745)) (lf 129206509461699) (lf 1071984270166769830)) (node (node (lf 14832378013) (lf 3342661) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552530070) (lf 138550948364346) (lf 855785096552530070) (lf 855785096552530070)) (lf 5704933443) (lf 132507057873125)) (node (node (lf 95119098552483) (lf 3539315) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665325) (lf 68725718605853) (lf 111225344864161882050265136))) (node (node (node (lf 1417361) (lf 141304358904033) (lf 1417361) (lf 1417361)) (node (lf 129205167022243) (lf 14630469639) (lf 129205167022243) (lf 129205167022243)) (lf 55530505150531) (lf 13060754226330580041762)) (node (node (lf 10256524826167014998022) (lf 3227941) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466419) (lf 98967321215016) (lf 1466419) (lf 1466419)) (lf 100344827939109294114947140) (lf 66527500738633)) (node (node (lf 12819112095) (lf 3211601) (lf 12819112095) (lf 12819112095)) (node (lf 11511308765289616048152) (lf 15705210964) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 14295793812) (lf 9298240007368016167116)) (node (node (lf 30239321546787) (lf 3506557) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705583) (lf 139103053766861) (lf 132506789224625))) (node (node (node (lf 1695889) (lf 3195139) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 17046757502) (lf 11611234469) (lf 11611234469)) (lf 1026937276964839556) (lf 13134568226422339960868)) (node (node (lf 50031738707987) (lf 3178801) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 12080185396) (lf 12550824083) (lf 12550824083)) (lf 5302214727) (lf 136905372803241)) (node (node (lf 15100813469) (lf 3342687) (lf 15100813469) (lf 15100813469)) (node (lf 94905178124558541550665770) (lf 131956428636256) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6510157849) (lf 13503584176538181550126)) (node (node (lf 127005875314855) (lf 1089560) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309471) (lf 53332690034719) (lf 206716307046456))))) (node (node (node (node (node (lf 286739) (lf 16712007864) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 12214255621) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833759) (lf 12913153249393756454942)) (node (node (lf 1695903) (lf 3293443) (lf 1695903) (lf 1695903)) (node (lf 12684992677) (lf 12080021521) (lf 12684992677) (lf 12684992677)) (lf 56630151012419) (lf 125909316706469)) (node (node (lf 102814874558611) (lf 3391797) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782372) (lf 126455917625396) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 100949364644900102929465414) (lf 1117024664621465768)) (node (node (lf 6644080675) (lf 3228003) (lf 6644080675) (lf 6644080675)) (node (lf 105016045559963) (lf 15705342052) (lf 105016045559963) (lf 105016045559963)) (lf 1549304248956157976) (lf 140203907735783))) (node (node (node (lf 172037) (lf 140754468831452) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582280) (lf 1916933) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 17248526513) (lf 17114587295)) (node (node (lf 3422773267) (lf 3211535) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 15435874321) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 13208337187768711561254)) (node (node (lf 4093911069) (lf 3309885) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835947558) (lf 138550679928886) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 62128917192781) (lf 1071985919098699946)) (node (node (lf 1351717) (lf 3309935) (lf 1351717) (lf 1351717)) (node (lf 68723570860085) (lf 139654083887216) (lf 68723570860085) (lf 68723570860085)) (lf 122060556427418) (lf 9372026984762097385646))) (node (node (node (lf 40134926082057) (lf 140754603065566) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342097980676988962) (lf 11275395112) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6644392003) (lf 1013431976714698912)) (node (node (lf 46732801187861) (lf 3522845) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 589848) (lf 97318524526761) (lf 97318524526761)) (lf 1053962173398221003) (lf 57731273498697)) (node (node (lf 1302559) (lf 3424585) (lf 1302559) (lf 1302559)) (node (lf 31339772813353) (lf 15301640264) (lf 31339772813353) (lf 31339772813353)) (lf 1744981) (lf 130307900350669)) (node (node (lf 125906229436579) (lf 3449251) (lf 125906229436579) (lf 125906229436579)) (lf 12685058221) (lf 68725987057693) (lf 141303419363561))) (node (node (node (lf 918828892453732484) (lf 17249050873) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 15435874311) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 15772475619)) (node (node (lf 819742003734659206) (lf 3309863) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959873587) (lf 119858042454056) (lf 3959873587) (lf 3959873587)) (lf 14027432133) (lf 62129453998121)) (node (node (lf 12819095703) (lf 3178841) (lf 12819095703) (lf 12819095703)) (node (lf 16711622839) (lf 123159932829786) (lf 16711622839) (lf 16711622839)) (lf 1818774) (lf 9298240007367613317292)) (node (node (lf 56628003266595) (lf 3441023) (lf 56628003266595) (lf 56628003266595)) (lf 11732696719070832476190) (lf 139103322218701) (lf 9445818464106941382832)))) (node (node (node (node (lf 1204357) (lf 8389615675) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 589829) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819341473) (lf 123710025195679)) (node (node (lf 270353) (lf 3449251) (lf 270353) (lf 270353)) (node (lf 1433647) (lf 12482723857) (lf 1433647) (lf 1433647)) (lf 15503777987) (lf 130307497435301)) (node (node (lf 120407194820755) (lf 3359031) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608667668) (lf 138550545711156) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040730831) (lf 131407546245291)) (node (node (lf 6644129827) (lf 3424613) (lf 6644129827) (lf 6644129827)) (node (lf 105015911276715) (lf 139653278580836) (lf 105015911276715) (lf 105015911276715)) (lf 51133398278171) (lf 140203907735727))) (node (node (node (lf 1220741) (lf 139104060407996) (lf 1220741) (lf 1220741)) (node (lf 128105521160359) (lf 16643981317) (lf 128105521160359) (lf 128105521160359)) (lf 1153025970829459616) (lf 53332690051153)) (node (node (lf 10403094675) (lf 3326223) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 16107044881) (lf 12819226795) (lf 12819226795)) (lf 113813212455107) (lf 131407277777063)) (node (node (lf 85837127663781805736280084) (lf 3309887) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107957927) (lf 119859250413626) (lf 101717107957927) (lf 101717107957927)) (lf 123709085573325) (lf 62129722662957)) (node (node (lf 29140078370853) (lf 3441009) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 1810525) (lf 62129856946257))) (node (node (node (lf 368657) (lf 140203706269886) (lf 368657) (lf 368657)) (node (lf 129204361732267) (lf 12214919222) (lf 129204361732267) (lf 129204361732267)) (lf 15235326147) (lf 1153045214430625952)) (node (node (lf 117110136283283) (lf 3293473) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849705) (lf 15301640216) (lf 132503030849705) (lf 132503030849705)) (lf 7315497035) (lf 62129454243881)) (node (node (lf 4228112411) (lf 3244363) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136297) (lf 16643981384) (lf 66524279136297) (lf 66524279136297)) (lf 6241820741) (lf 139104396091621)) (node (node (lf 125906229502117) (lf 3187075) (lf 125906229502117) (lf 125906229502117)) (lf 16980091037) (lf 123709890978005) (lf 132507191877809))) (node (node (node (lf 647175) (lf 141303956250849) (lf 647175) (lf 647175)) (node (lf 3288703013) (lf 16107044871) (lf 3288703013) (lf 3288703013)) (lf 125907840311491) (lf 15772442787)) (node (node (lf 2214797333) (lf 3457321) (lf 2214797333) (lf 2214797333)) (node (lf 12550840499) (lf 15704850472) (lf 12550840499) (lf 12550840499)) (lf 15906480325) (lf 128108608659625)) (node (node (lf 53328528793629) (lf 3391835) (lf 53328528793629) (lf 53328528793629)) (node (lf 136901614280873) (lf 131956025983066) (lf 136901614280873) (lf 136901614280873)) (lf 6510256201) (lf 62129856897071)) (node (node (lf 88859811084653856798556166) (lf 57349) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17114325179) (lf 8265136760400524181660) (lf 811091)))) (node (node (node (node (lf 1335431) (lf 2072701) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 14630469637) (lf 31339370061863) (lf 31339370061863)) (lf 17248542905) (lf 140202833862863)) (node (node (lf 1450129) (lf 3227913) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 14227767313) (lf 7449485359) (lf 7449485359)) (lf 4899528773) (lf 1062975421309026468)) (node (node (lf 981871590655615122) (lf 3522871) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163571364) (lf 116560447045686) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972615) (lf 131407411962027)) (node (node (lf 12013838499) (lf 3408231) (lf 12013838499) (lf 12013838499)) (node (lf 855787295844221098) (lf 138553901154406) (lf 855787295844221098) (lf 855787295844221098)) (lf 104576584825608357357895706) (lf 140203773485263))) (node (node (node (lf 73735) (lf 1720444884832075870) (lf 73735) (lf 73735)) (node (lf 6789194545579406164104) (lf 17046683653) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 123710025212113)) (node (node (lf 12013756563) (lf 3227925) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 16912449553) (lf 16040583343) (lf 16040583343)) (lf 129206375243971) (lf 1071984270166999238)) (node (node (lf 14832345243) (lf 3195205) (lf 14832345243) (lf 14832345243)) (node (lf 100617327796375) (lf 15704997946) (lf 100617327796375) (lf 100617327796375)) (lf 1080978823360118928) (lf 68726792429613)) (node (node (lf 88253503491431971867082756) (lf 3391859) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12685107373) (lf 53332555816989) (lf 62129722499121))) (node (node (node (lf 630829) (lf 141304358969585) (lf 630829) (lf 630829)) (node (lf 102816082649251) (lf 1105992) (lf 102816082649251) (lf 102816082649251)) (lf 1613893) (lf 6778806307)) (node (node (lf 1237015) (lf 3522851) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 16643981336) (lf 16174686381) (lf 16174686381)) (lf 6241755205) (lf 66528037642341)) (node (node (lf 6375858207) (lf 3359055) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119897) (lf 123159530176596) (lf 66524279119897) (lf 66524279119897)) (lf 121510330671253) (lf 139104396091565)) (node (node (lf 8412526040113556504708) (lf 3416479) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564735) (lf 121510733455565) (lf 132507057660081))) (node (node (node (lf 9961593105864873607174) (lf 9482770506747171700960) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234853) (lf 16912449543) (lf 7315234853) (lf 7315234853)) (lf 1026932878448541828) (lf 13134568226422340206660)) (node (node (lf 50029859676187) (lf 3244331) (lf 50029859676187) (lf 50029859676187)) (node (lf 12282388643) (lf 139649252048936) (lf 12282388643) (lf 12282388643)) (lf 5436465223) (lf 136905372803301)) (node (node (lf 10805829789) (lf 3342685) (lf 10805829789) (lf 10805829789)) (node (lf 34638710399003) (lf 125359358771296) (lf 34638710399003) (lf 34638710399003)) (lf 5704851481) (lf 69826438291503)) (node (node (lf 127004935774371) (lf 1089553) (lf 127004935774371) (lf 127004935774371)) (lf 17114325167) (lf 1826911) (lf 1859763)))) (node (node (node (node (lf 1597603) (lf 1711436586065559612) (lf 1597603) (lf 1597603)) (node (lf 57728185999397) (lf 15301640197) (lf 57728185999397) (lf 57728185999397)) (lf 12685090993) (lf 14967070879)) (node (node (lf 1812111379) (lf 3260685) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 15033171985) (lf 4228243495) (lf 4228243495)) (lf 5436416069) (lf 61029808365607)) (node (node (lf 1946378261) (lf 3440955) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163456660) (lf 126456051843126) (lf 846777897163456660) (lf 846777897163456660)) (lf 1712209) (lf 1071986469458690218)) (node (node (lf 15235080355) (lf 3309933) (lf 15235080355) (lf 15235080355)) (node (lf 855786745484361882) (lf 16913350780) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610379350171) (lf 9372026984762366017742))) (node (node (node (lf 1122439) (lf 141304358887647) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123400) (lf 1187975) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644342851) (lf 141302345490593)) (node (node (lf 29139004465171) (lf 3162395) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695672361) (lf 11274616856) (lf 62125695672361) (lf 62125695672361)) (lf 129207314800843) (lf 1071983720075411622)) (node (node (lf 12684861589) (lf 3211591) (lf 12684861589) (lf 12684861589)) (node (lf 828762948696850582) (lf 139650460008506) (lf 828762948696850582) (lf 828762948696850582)) (lf 5704933395) (lf 139104396091627)) (node (node (lf 99517145063587) (lf 3252619) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 53332555767885) (lf 13577312605488510795824))) (node (node (node (lf 1679505) (lf 17249067249) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 15033171975) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042021443) (lf 15504023779)) (node (node (lf 100615985488019) (lf 3309861) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 100066832859176) (lf 3691421747) (lf 3691421747)) (lf 14027432139) (lf 66527500738601)) (node (node (lf 14966595743) (lf 3342673) (lf 14966595743) (lf 14966595743)) (node (lf 12416639157) (lf 131955623329876) (lf 12416639157) (lf 12416639157)) (lf 120960574849172) (lf 9298240007368016167084)) (node (node (lf 56627600613411) (lf 3539325) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 139103053766813) (lf 9445818464107210014928))) (node (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (node (lf 12684992683) (lf 196625) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 130307766132963)) (node (node (lf 10404224882845128286226) (lf 3211569) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 6863008549520194945170) (lf 116560312827956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7449731147) (lf 1117024664621465828)) (node (node (lf 1008894837821505680) (lf 3408225) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 94905178124558541550665754) (lf 136354475212896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8120967193) (lf 132507192090855)) (node (node (lf 100617059360931) (lf 11274616837) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866551) (lf 69825498701903) (lf 141303956185273))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb41858a0298931bb44004c478e8a20a2622c36d10e2200a4a0c9bf1281310e03b88a710fe23d41234bf597ea241a47cc53b14252216462888511f2091a620c6f1187f21bc4004c3d934a23e261dc2e1074e0c1a61cc9e3132930de2768066986b118c33d4c338ca619e2618c3c700cd30662718c18985f1a5434984ef0ea6019a616c6950d2613bc23a4c238a32308a615c79d0a32022a614c25d0e4d309e3c4808a984b1dfc3934c23856e022a610c857108d307e3358020979f2f3c5bd4c1d89ca16aa60dc9e311d130662728826982f0e2c2d34c158cca1fe2609c98d17eb275c4e1499b9366266a5f2c1a70d2d2f3e5fa8b83179e2f9438c871b04b609745508a61143a2ff40458511097a144c2b68021016a1fe25fec4030c4e213a5facbfd17022f945e7825b04ba09545508a61143a20445fa8b67098212fc25c80210116019c08982fd0bbe303a5fecbe5179e096c12e82551542298450e880b101a2e0c5b384c1097e12e4010808b00ce2ff408982fd0806050c1cc4c0f873205ac2d34bfd97ca2f3c12d825d1542298450e880b101a2e0c5b384c1181e00845fbc1130b4d2646448899097df07941934be5979e096c12a8aa114c228745fb8bef1706202c4088b8116ce0444089810b01162f945ec80670e3a177428d85a497df2fdc5e7825b04aa2a845308a1d17fa2e044068b670222044c0858c0f17de2f9403385a5180f13c438e4bfd979e2fdc1ca8bfd18262f3c5fb8395180e1c5c3fc4c07979e2a8450e813707262f6412d8a610e3a2f94427810d180d2fde60c8bcf17fa2fdc2d68b6710222e0c4068b81182a305c4118846982f2ff45fb85ad16ce20445c1880d182e2e0260ccbcf17fa2fdc2d68b6710222e0c4068b810e1e305e42a8828982b3054417870f109d30561c78c13905e1c443fc4bf797fa2f3c12d825517ee2d9c408880d17062e0460a8c1718263064421882a98332f3c12a825b17ee2d9c4068b8117fa20445c18c1710aa212260bc70f107e20a260ac7f70e2220a4421839898271c74411884918230e3c3fc4bf79542298450e85ab181e2e0c4058b8117ee177c0334bfd979e096c5508a61071a2ff45c183bb170220345b385ad181f188c310808a981b199c3fc4c0b8f022122604c87d0019301e312808a980b1a5c34886fb03a12ffe360880097fb2f3c1c6825515422874405881117022d9c1e28c0497ef17742d54bcf954228745e78bf70fee0e745fe8bff1706202c4088b8116ce0f141e18c058b5630062ee806697ff2ff45e78bf70fee0e741cf8aa114c22874201840117de022c3918c03170220345b386210b592ff65e78bf70fee0e741cf8aa114c228745fa8b830806100404584b3097e2ff25fbcbcf1542298450e8bf7170630145f7872718020e741cd82fb05fa2ffc0104c0194c22a845fb8b83180a2fbc393871f179e28746018c01170220345b384bf011610045fd839e980b2fdc5c18bcf1542298450e840307360e7c17d82fd004230043928c03170220345b386230b59300e1e28bd898032a8450e84c1096e2ff65b3880d17020f141e1806697ef2f3c5508a61143a202c4088b8116ce2fdc2608bf5073a2fee17d82fd00412fd64058b81078a2fd25fbc72517b22fce2ef85aa979f2a845308a1d179e04d45fb811102262f945fc8bef1706202c5fa8b8117b22fca5fcc71f0e4e0a2c272806697ef2fe45e7caa114c228745e7811301660bf4083810d16ce0e5c408880d17062e042008bd901162fcc28885130ad92fc622b855c979f2a845308a1d17ca2f3c088810b17e2008417d839717f61c7c3938bd9097e2e04045880b17f92f3e50e8a6116ce20445c18bcf00420bec1f78396979f300408b813702662d9c4068b8117ee2dfc50e8a6117ca2f3c1cb8bfb17fe1c9a5e7c7eb05ea0bbc4178b1b16061ca439f874506962df45bb86d7176e270c446898d0cee115c2af8bcf16ad30065b3880d170220445c18a1d14c22a84081840302ca05845ec839717e60bec01084510ad92fde50e8a6117ca300c17d839100422fc45b38c01102220340b28b8317ee2e025f8caa114c22874088810b17ce13045ec87271702202c5f84c03943a29845f28aa1072e058c5fd871f0e4e13945ff80211802042c25f806701160a2415981a498032d9c08b8811101a04dc5c18b8110a220aa5ffcaa114c2130425e8b67011620445fec40117052fee0b18aa114c2287415b808b0f2e14545c18bf3101620445c08b6702162f625fccb67101a0eec5c04bf790a2212a5facaa1143a202c4088b8116ce0f0c25c806697e72a845308a1d0e4a1c8c336866f0042044c0868b6710222fc65c18bef8f321e5c0454bed914e2fae02c889b90fe226a5f4c87b018221e643c800c97cf19b4260872497cb19b4337802097c7003402c8879139e22625f0c32717bf27045eec9e3121d2f6e4a589cf12b52f663a6874b00cd2f5e25f8bd58c4216925e9c2ef076a0e625e8c3db10712f3e2318b44979b12ec22a4bcb83d207ac5e4c00d00ee21f44e888a6978f229c03b4bc590362f0e44789d897832dfc5ab8bbf8aea2d125dec44f089a1c725ddc6cb0ff92ee60fe86ba976f1b5c3fe4bb5960e1b2c5854bb396b61b2c5af4bb197622e2c5ca86c317452ec65d88b850d962e225d8c6c50dae2e4a5d7c02f015e04cc08a807900cd) (q (ReplayFast.packedGroup 6 0x2ae46d38ab5157a202c2fb85af147e27e46df86391b820d146e182ed05ea0bdc17c833115122a440108569074e123c40f8aa9197e27626e1c34510160d9454286e50ffa270444a89e11b7620da6e0c80b012e02546e089d3112a278441d83d70865370604b8095103e0e8421a4dbf9b4e2ad46dbcdb71541369e5408367100a18e46d38aa09b7b2ae44058097012a017402d883710761da43b583d7155a2aa421586670e4e0f541c487f89b771dac5568c0d155136e66c2807d00f217642f18628983f008460f82f70ff136de2bf8a809b6b19bc6144db380f228fc02f89f901ce007405684770ab9313606b8c4c9b630bd41cb4d7188fe35c26d7c6131b5b2a846d28a949b5702ec5f84da990521ca433e4da78afa2a526d2c57d1501368e067831c9b4306cc6194d019a02243a6cacd951541367e38b839e9b3b0bd41cc4d9b84261eea6ccc6ed0f4d365e39486769b2b15bc54a4d93818a0c2a6c8c1e50d4936166c28a989b1f0c9c6c6c9e71b17271c4894d8993ce361e4e389989b0b2a542bb8a809b07199c38e4d7f9afe2a626c0c73f155935fe2ba8a949afb01744fc819703a135ee00d801d0ce135ce6b98aac983f28fc4fc8669183d35e61768d778cbe1fe26bac1a30ff135ce04c80970f021cfc3f24d718ed21a8a645cc8b065135be1b38a8c9adb0dbc4014d6b982619e26b4c5d31055359e26285ac90a7214c4144d658ce21fe26b1c2e706512f0e5e1898e9ac30d8c17683169abf14a43dc4d5d8a521f0a6adc3d707b610c41dd8a909ab316bc2af4d5788c219da604c1e50d4d21fe17882f3004121f64e8887c88bf21fc22f8c0897db2fb403b4d5585be0ca26a9c0c3061135462fb85a69133226402c4bc5978a271243dc4630ced21e643d88789a9f03141844d4d80ee1de4456897b134d252e4e7894a9a971134270847a992b21ac6a48c790eaa32526a4c82b105217b46634d479016207c4e9889513c22f426a2c0b501cd350e1b28d4183fa08fa63cc3cf18f134fe3c582010d7134f61b2833a9a7334e42f38759104d34e664d8d389a7705f42f486489a73209c41485e918f134de60c84c29a6b211c42583f9184534ce3738b4e9a2712446894d3189da11d2697c4ed08f5347e68f8d2d9a5a2b8c36d8b469a5b1b9c36c8aea9a3f347c5c44d259a421d643ad8d249a571b04018803314221b543708a25144234a632f86949a4f34843ab87551a4b30040338d23879e20aa690c82710520f346004d1f969a1b845784d1d9a3a2d243708aec9a3b1b1c3648ae29a37056c0b384309803177c6004d1987ea212a681c3cb0631241e68189069a2f18443224c278f16309a486c9c90ff9224e48688930ff934561698240929326cc4a44d138f121ada688c1db0d7d343e1438066864b0c944fd4d0d905620a418c814117b1342e33386b69a130d144024d079036341663489d29a07275c4754d0193c6262a67fcc39131533f65118c5d143d33ee03b83e5125b22ac4d2892c99f3073437c869299ef19843fc4cf5839a1be4330873d0d25333e27c8cce99630dac6584c8186d63202449c893139933ce166842a99e30bbc1da8316915f0dac16c842a911701dc44588ae99df0e9c1bf4cc98fee1c7a660c44b092532ae16f830a98df0f04417432581ae31bc1928cc899071d440334c4b879620aa478c89311e10c960768cc1199a280c6278a0705be320c1928cab11d622344838c4a9907035c0768cc1199a280c16f8c82998333045074ced8eea20da476c9c711d933ae674881e98df283c2be8c6f14353176015802918b9331e3aa8cc699d32f0c4844ce78ed6339632986a299c7194c3534ce18ca61dac36186a4995b0fa46564cdf83fa1ae266ec98d11d5336e3cd884699b313d42564cd78566022a66ac6f71001334e378880099a30d8c4024ccf89f620da491c923076532ae0148025141e15f450d8c8d100a1b041b88caa999b0db44024ccb93ae241a65bc6090acd312e014802718962012641ccb7190628da65bccb7199328bc2c08a0e996f00a401385670bee20141b68cb7140526364eb898c998f1d5c0334cc597ba23a2661c371100d31b65dd876b18d933062be8581143621cc5174c83941e15f46414cbf977632f644789c4917f273c45f4c839906286a65dc83b0a0a20e2453c0770202229c460c9d1118132e639586c3186532de1858cb39966241265ac83705460f92659c89513c220ea658c2d9086532be1e08398995b0bd419e4cab844a27fa654c9c913361a92653c47300cd32961768363067923be4858225112322444774ca38c36328625f85ac993f18242d34c9d88da156264dc75b00cd326637a8c9786e2200a64ac5eb104d324e40f8c919386323e4eb89d4991b21cc4004c8b97ba2412644c3ef17a5321e2fd883a990b0bb41af833c9907184c2b34c5b98b623ba640c2d9086931fe3b486b898fb13042d64c7b9126243263cc3cd00cd31de4e189d7120e0c2a63ac8671009258e4eb896298e70dbc4034c719322242a637c5670c26182451b8811142d31b641c8c6b938231a64f189e098cf30e44e04c65938a271c4d74c638c3a15b2630c8850201317e2da881e98bb194c33d4c5b93662722472c9bf11c931661b3880298af0df448dc8951235315642a882698a70b84628c029004e0c2a627c3671009313623f85689897) (ReplayFast.packedGroup 6 0x38163138e039096059c2b34e0194da022a6ffc6f70d3137f637e880093eb215c6b98849108e189431389f49bc70b8416f8b1293eb0fdc1e683cf081a022c4fa8cc700ce209c27487e49ae7215c6b94d85836636146d04d958ca62e4266eccdd044922964e788a49b0b31c41834d7f889a131267fc6a319fe19da6b7c02f027e331a60fc02f0066157a55cc3ef109d268e4e789a295230b841834a3f90a2211a4fcc80b1035259636186769227271c4b2487f872a1fe203ec791108d01e64e3898e80bb37fc4f4405b9ade016c2ec8a990ba6365202dcc1f151a2ae46bf8ab5111a017402d85af0ace035c6c2887f151201f44fc8a9107aa22544ec89c7122601e455e8a3f07ae373e42d884a947f0b7c194834500f7216c4024079952222544ec89c712262a3416f8097012a01ec03c883307b610241948345085527e644685670aca27e451f8bfb0896373c2ae407d9ade307c446807d1b09370e4388cd280fb159c03c89f9147e01f402f80e7015a15742b3801d0ff237f4330847690ff35bc6c28d7f156a22342b38c1f00f228fc03e805f0b5e370c0738d450aba02cc43f8abd0ff237f42d687151b6f216c423487f8ace02cc546807d00be21fc1eb83db1b6e2a4243fc565151a21fc6e8c871199936de6d9839f0ff21c6c2d6487f9572202c23f887f10720db44058807063637443468aa49b0b22346bf8ab50132025402d805f1bc617d243fcab10ed62ab4554848f10fd307e6b78c1f0b9e361260fc88d00b6017c2fa85670aca038c02d89f9147e01f460f8db69ba7202c3958ce71ba6206a6dbc4931982114c2ae8df301a5251e4e389469aff35fc6b785cf1b6d245e49989169bff266c3514dfd803a02cc6b34dfb8e360e7a556c76b1552199c5564df9839a08da6fbc07900b637d605b81149be70bb43fc487b8ca61cac43d4df185ea1fe26f2c7690e3d307e4fc8a3f091e307a43fc9f9147e21fc3fc4d6f911a026404a805b00be35bc2f785f310da19326d6cc6b106d35be6f285e31b59356e04b809507ae356c6b784329b03026404b8d809bdf0ca46f6c0d70acd356e04b80951ab537ae0fb86b89bd332443fe4de580b6017c2f8888d1bca2a546f3cab50b022a026f2c099012a378e439864c9bc31bb435c4dd998d61ff2602cdd9180a2ab26efc9e90f82376e4d989b0980b01ec02e89f900fa017c3a286610e3e1c74261801f089a097c6dc8c049bb3223403d805d00b627e451f807d00be37646f08ddf156a378c6f28de70f4e1bb434886931002376c43285ef08e2130c3fc872517f6097a6f3c85110522014205884a9bcb01ec03e87a50f4621446244de380f601f4411874518921e8a6f0c07b00fa198432f87a29bbf35fc2f18db69bbb0bcc3fc4ddb80fa017c00f819509861c926ecc88d013202546ec8ab51b6e21a43264dd98e9e026404b88630dee1fa26ebc65f039a1bbc34a4dcb8e8a2ab2454c8a900ed36063b48d810fc926064c189809b8701e451f80cf01cd36ee3308db985de1fe26d9c01d0226359a6d7c9c31775369e2608be7072a16b265fc1a70cf130a6394869298370d9c2194895901e0e9c40f488f8fea089460d89b4911b30a4447888d100a2ad2446cc29197e2a346d78db915722af46c285f70b5e369c446488f985232fc5468daf1b722ae455e8d850bee16bc1a28db3156a2236405888d15622f144478aa4911b202c04c80971b761b043fe89c11386225444689e113aa20dc40d87690e521f926ddc80b0132025c6e54bc5976e1cac5e2488f9016026404b8095147e27e46e1889513c220dc41d876907ae0f6c548843107420ed440f8a8913aa276416f888d111e270c48487fd06121b0405d87e70aba2ac42388bfb1b75370e4058099012e27044e987fd10361b0439487e915621b8c54a4db3951a202c40086c11b6615a423f8dc3154a1bdc37686fb15622aa4542876b03ca375641b8d890d51370e4058dd11b860db45444dd18d8227844f38895111e274c4cc881b0e562ac437e86f1150a2aa4604c653181136ce4008345151a202c06b8dd11b65374e61c89d29ba31b0437b86ed0df62ac45548a850ed6079441b89e7111e244c4cc832b0fe21a926e7c079147e02b40734dc385be0d144058097012a20ec1eb843106e20e84542881f0366277c63d8306985332fc6d78db90bee16bc03e80790c7218a42ce859f1b8630a455a4dcd8f7236f64f08d7d93c626aa614ca8d157a2ae44058871156236f43ff837106da105c2118a891852278444a89d3103e206c1d387290e562a445528aad073219846be869298532a3403d8a3f106e20ec3b4876b07b62ab45548a910cce1ae461482069b7b2ac455e8ab91016201c6e6881b13a622544f0883b1b7a0f5c1ed8bd315213736558807d00f61ca43958aa5155a1bb43308dc58f4e1c726e0c2ef0731369e1a88a80997f36bc55e8db9157217dc2d78cbf068a37146e04d9d9a0a207a65fcd9d197e2ac46d78db91572369c55a8abd101617dc2d78099012e1ff43608dc51b971fa43f387290ed2372640d8dc79a0a20da6e2cda7156a370e31c8db69b3b32fc5588daf1b722ae455e880b0bee16bc04c8097012a01f403c89c11386225444689e113aa20dc41d881f10361da41eb83a10e521f9431c86290856167c1af8a89074e36745484dbf978a1ff265fcdaf1b72))) (q (ReplayFast.packedGroup 6 0x2d643958e79138627144eb89c713aa279c40d883b0b5e39ce2fb8e3b0a161912735c9e7138e395e4e28e4b8ffa1b8c5a04bf387ae2a6450a883910222d745aa86670f262fca686c3bb1c7e3434414882b19e2386c27881c900cd34361778d0c97e712fc38e872717b20e4c5f94e279b7a20e25d9c73f16b9263e4c78b5b06462fec52d8a9907d60fb40458bb316ae14c46fe8b611c4e1054308864c9c4f395c52d8a9917f60fac1f6808b0a620b641f78b6507ae389c7258e6b0ffa27144e389e71072202c5b183bb1cd139ae54c8a150d821b144d8875f16b1395e5fd83e91cee2c5a725ca99142a1da474c87e49c4f0ee40be843497672ecc1b88e8a997f1cfc4144bb39d16263c1918e3493631f8428787e8931f2d6c5fd83ef16ca2d7c3b5832307ae26645b08e2316ae263c1a2840b177627144e389e71072202c7348b62931f2ecc5ad8bfb07de2d945af876b07ae392c5b183bb13622d643298e6913ce271c4c789c51776389c57f8e57197e33c2734c839102235a45aa4e4b97f60fbc5b2876b07d22c5c1eb880b1072279c4e389c51cee2eea711c9991d1526c65fd83ef16ca296c54c83eb07da022c1f48b1707ae39b44d84999864638f224ac4950f710c8e5fd899906461bcc54c8a5b07da0fac0458e4b1a2526665fd832314b62a641f583ed01162664377865f1c4539262488e489c471244711499996be39a45ab8bfb07d22c5c4cc8b6116b239e44e289c706462fec1f78b6510da2d8c4058a5b15320fac1f6808b07ae279c41d84911c7539a64cc8e8a9c8b12fc33387930e39388e75386b693332fec20b832309a31bd4403432397f610441f48b1707de2d9452d8a9907d60fb404583d709a22d841918b591cda26644d8cb5b153228545af8bb30ed61ff44e289c713ce20e4405881116ba2d8c5aa86610e8a12fc392882f04aa3002191c4d116c20c8c4ccc8751ce90c8e5ad865309a22d843628bfb082e0fa458b83ef16ca0f5c5af876b168215ec5ab886d16c6202c39588390646279c73587b889a32d6c5fd841707d22c5c1f78b6507ae084454b8a1310e2219c4398b5f16c62d5c3b5880b1072279c4f289e9138e275c4d9898f133227544d88e6910161dac3618e230ca61cac6198ce703d61ee433b881d04ea14a42684bfb96823aac5ad8e7317f63a745b086e31c893aae5fd86cd0da21b1c5af8b6116b20dc44388e329d53202c5b14ea78f262d72722ce4516bd3a9638786929ce72fec3608a99142a39cc5a08ea516b632645b086e30dba2d7c5ac82d90fc2197c3f3875f077210c40be8d131ae53a965fd86c11532285436686d10d8e2d7c5b08b5905b21f841b8875f077210b2739cbfb1d3a2d845a086e31ce539b61a2834b1cd924264e389089d4704c42174ea18e8e1c7427086909d3f1b044034e9d97f61b046614e9b82ca0e6274ccb5d1d2f1d043a180669d2b2f644144e9384aa0e5a452c8a500ed3a46259871c9d1f0a041304e8d8c26212a745cb610af62d02739cb5f10ea39ca744c5c71d0f0ebc40f4e8585460a841934e8387c63a06300883a97f72fec5b08e7f968216045644e7d81860ebc18449e182560c22191c9af1356271c4f18999138a27843fe883906960c8c57f8e231c7e2d62450c05912f6228273dccbd0ff939e65db8e7786a22b2273acb411ce715ec5ab4e718b6a2d52737c7e109d61f9a736ce3f15fd2fee5fd8e3c9cd7271c4c789990cee12546734e3d86e220125fdcbfb06e22d0442d887110ce21cc5b28b5f16c62d5c2948e3d100e1bd45ad4e3d9c7a39a65ac8e678df6201a71ec80b0e561ee44d789ab138e278c4cc89e119ce11fc71e4bfb86e22a6450a876917f6399c5af86fd05b21f8421687e707720edc27580669ccf1da44248b650ed632645ad4bfb8ed2296c50a885b10e22d945af876b16b62d7437a86670d6e123c5fd87f89ccb110c3514e6390162072730c65316b124ee304856489a310e4268487d90fa0032268c7bb0f720b04268890308ce25ec49d4e5f88fe15aa44dc2c100b2226c47f4cc999920e5a49cc9bf1271397614a8293064d396e12d83969cb302ec184493793a224da72bc7290e562d8c72ac3bb1051394e0ca81d689f713ec3e14e51833a066c1cb4e4f901a16d440d4e4d84fa0e5a725c66716b939263b48d0b9a162d72723c63f085539163bf8b5c9c8707a432d86a4925b1db43b78077125a0f9a720c25d072d38fe0e68cf09c7b20dc71dc5f70ac938e630e884e9c6f0564098817e9c6b1bf44014e338df6200a6bec3a1103926566be89949c6315f45a04e2f89161592716c4bd08a938ae3dd881d1c53323c4d64c83873e0e5c09a8bf88ebf1d4c641475d8eba01943af4e2786960fa458b4e258cf219f432a84669c47194c3b586a49c4307f419d4e1f85ce0f6c1bf4e1d84060d0a70dc06300c21d8270cc5d91056385e2d385a5051604d460c80669c2b059c0b585669b9b37345e84e1397ea0c1a708c5ed0bd6019a707c5e70bd2019a706c42308220cea705c6c50ffa319c3534e0186360c5c09f80d4985b30b401986949ae713ac29a49b7936e1fd266bc04319ad27d63c784011091214e2318b4a8f8b215c4fa88530e7e35cc40087c5108e2124312862707ee38026a4cd491c1300bc019855c9c0f2cac2b78b3093eb215c6b989f50f1a1e3c3c08a6d0116) (q (ReplayFast.packedGroup 6 0x1152758c045008215a2757cac51d322b0a756c80d16d93aae74c8b209d53059408a4e379c6e2e6a753c9d318d239dc73c8e991d432c6c74ecac30afa2c5274cc3db107539e65988b2b0afa2b1273bcadb170615f45a94c09971e2bdc5cc8c09165139ce28d8629010a05a43d386ad0ad139b63378e6b85e21fe2734c7c70fa21c7272bc80f10162cfa72ac66d0ff1392e7258e539ca615ec2c08acc9ca72d142bf8ac69c972dfc56b857d169d392633486b69c7f0c6418f82f103a538de3958b869c6b2bcc59d8b0d14e22e2a711cb770afe2b3a69ccb1d148e2be24e3cce7138e34e440d4e1d9b0a17c42ac4d858aba05042ac4d4b81c60cf269cc81d074e2c0c2da8b0099cf20344078b2e94fb09ec38f4a79889a11b45304a3580360bcc51a4a75901e225440d872b160929c61d3880f0e56291c674881c94db0bfc0208043068129a6031811494cb011402186be94c31c744e8876694b72c944c4819b0675295e38f8a538d2e273e0ca89ce949f1b943fe4a4b8cc21c7c34981a1139d291e0d98c3a94871d9c51ec4ef09e2158251ac0cf141b0c6c18c828703a527c626084b90b3a11dc2ac49c7938e2cbc406881a93c72c5417b82f91305275e260845493a31c741408726939f09f40e849c7966216d459749bf836230ca4dec6c91b0926ee4368d3893731b0c6734021945a00824dbca15137126d650489b6936728d44da49a5943a26ca4c4ca311349261e51c8988930b28a44c34983942226124bdca05130525be4fe897a92db28944b74961944225b24acca0112c1255e5068958926327dc4ab403593e600d2045c023126100fe0188d4a805b00b401f4025811a00dc01240198032022a00bc0170115005600a808a804329c401049b994b600824dbca4f004126d653c80209367298401049a594ea00824c4ca7d0041261e5368020930b295c0104983949600824bdca43004125be534802092db29940104961948e00824acca530041255e51e802081030204010407f80fe0082022c0450041010e0218020806b00d4010493193e20082041c08300410106020802080b324c402c400d9262003203bc97b00ed221e4bd8886919f25ec46748d3934a234a44fc9a5113d22264d288889107269444148d1937e2342440c9bf110123764df88dc917726fc45d48b7937e22da44bc9bf112d19764e8865c929b27444a648f593a223d246dc9d111b522d64e888b49253273c49448f3939e23ca470c9cf11c124d64e389348893271c22448ad938e22b24aac9d7136d06464eb81908157275c055495393ae25ba48ec9d71239235e4f188d6918f278c46348a393c6228a499c9e312d922ae49988aa825f24cc097492192662482458c9831161141e4d9850689bb26cc26e47f5937a1fd249ac9b90fe9235e4da87f491ab26ec3fa465d930a1972469c9890cb923464c3865c8a8b25842a2450792b2141a463c9570a0d13764a984dc9163255426e4449926a11220c8c8d3032122b646a81909157235c0c848a391a20642097c8c7025d02ae45880aa80ef22b403b489f915601da02cc8a300b1227644e80589113227c02c400d91120032443c8870019220e441800c910322040064dd38d86374a496c76b125933fe3298cfe979700ec5e5487b8d9a21ea69ac0451a69349e4358d269c17194c7054da18cc23a8264bc6fb192d35fe17b8e1c995f0bbc6574d3f8d92368269dc66b1a7d34ce3728d32985721b469d4c25808a30aa06ec03901b90b0e04882c297a3199c61242c581220b120bac08f02e9032601380c88a57204c5e842c181220b020ddc029037506de01481b6837300a40dc41ef807607ba0f6c03b03d907c601d81f0891300f42444469805611a2233c02b08cd11ae015846a8093024c2954025804a0122296c0930a5935ce40588389a9709f47294d4590ce3952698c36d19e134be1b58e3e9a1b02646b94cc1808a3302685c0331a6114e60198d2e8a6f01046a24493808a124a23cc03308f114d604c853885b7026429a40d5813214da069c02f01a5025e01780d48097025c16d403f807e012a0bfc09502fd308e0228c2281cf0104073420d80860832103c043040d11d6019847483b300c40ec420b8086082a107c043041d0826021820888f700cc23d4477806611da23ec03308f9075e01881d683a700c40e941d5806207520e8c03103a1309e04a8e3697f713846bf4bf38066352a4e2c2f51c41266625f8724931f186c2d2490f90e238d2191cbfb14b62a641f583ed01160c8c4c7890f05b2309c37987e70a16342a487cb5f131e0c8c5fd83ef16ca296c54c83eb07da022c1eb890f068a0dc420a8b61159215fc5ab89991cae271c4f3883917e63aa24ccc76916ba199c724822f0d7e142c28b864c921f2d7c4c7832317f60fa458b83ef16ca296c54c83eb07da022c1eb8a1513322d847118b57138a0eec6868aff05be0d2c4878e6b1cd1243e1eb876916ba199c72486c10ffa27044f1890f064e076c4eac4910d7d27165b08bfb07d22c5c1f78b6507ae2d8c40589d51072279c4e389c51cf22d647368e4a93ab2fec1f78b6516c6202c5b0898f06460fa458b8a5b15320fac1f6808b07ae275457f834b1c921b0437787fd16b227145e289c70b5e279c739883a93ab2fec1f78b6516c6202c5b0832307d22c5c52d8a9907d60fb404583d71c7e) (ReplayFast.packedGroup 6 0x3db67b589e69e0b176460f8a851e093dae4848f6986123d9e05d855a80bf003402f8e729ecb2e943b58b969ec715f45a8405f86ea017c55e8f619c322d9202fc05f175d3d7614e88a69df30d9c2164e179056385c4134baf942a2a645ae83339de617742ef8ef880bf0b841ba85d91056209c1458e1900be156c1998baf1aa13d6e2898bfa9c33176441588270516307c70c8cb3027e019c60c85ab015e3aa2659c5d90ab50cce14583a1183e156c2ac8805017604fc277834500ce0c246ad8cb2801b0ccc0068b0315fe3d662b78afc9e9f31ec4e68f438ffa1ba45a24f318efe1ada006c333001a3bd65ab8ef515993cbe0628acc9deb15dc5a245c38dda1bdc5bc876b16f90036199800d06ef2d942b98ada801b0ccc77a8c05001a0ddc2fd857116a916fe2e185bf17d53c261aa8e3185c23d0a1bbc57106ed37b6185854d8fde153433d4377980a0d545aa8b631bda270c4e0898d1996254c634883b106e38c41bb8b589c631da47978b5c86ef285454c835503661b7c54883a106ee2d7477988290b5e1ca42ca87ef0cf137b63fe86e91681132e17c87f8801b3bd42658b6316e62ea42fd800d1d323d7a006c5fb0b6214ec5198a7705c2279c4f289eb126a254c4c085730b26165407c80fd01f6003477e44cb9dea132c7188dec9e031dac2954469887e11a26f6cded1dff2d84757c57315ad37b677a83751bda15cc6278eae9bdb3a64465cc4f162d132e4f5898113ca254c4f382e106ea37b45b08a2f14e62dc429d85b10bf624d42b985950b26194407c80fd01f6129c0068b8b173a3cbc3a28829104e1c940a1827f056217bc12f84ed032a1a5a006c4470cae21f400688cb12a205d431a84cb19b137b66f68e318bf62d542b98aca9bdb37b471885731dfb20046278acf15861bb47968ad09c632d645ae8f31100a2d64376836716b63cb458b4ded9a1206cc4f3890905c20c2c6f680c50ade2b1a6f6ce31159130166028ae49b53031455f4c058ade2b8a199c33317022a8450e8efc940b17dc6f64333866628145448f09161d2a762a1888086673c046028ef51eb60ccc77f8a9d03660d5417086df0ffa270c6658307138231a441d83771b523d3c5b94f578cf62f1c26c8bea9e9f332c18580bb12a6156c7a785af0fde16526d4c1b306aa332c18383a10dbe332c18580bb131a157422b8da89e1b1cec02c89a086670ccc77fcf1517190cce54e83330d821b6c7ac88011ead2a762fd8a19153a3c345b943339dea3d741998e7396a22aa62be8ad886673c3c77a8aa903660b844008cd3100a0ccc4f2883b189e3bfa199c34519963d3c18586510176156c2ae85eb08ee007c2258edd0aca05a473986290d7e022419982069ebb3cb47ae8ba91ebf313c5934f5d9e1e194c0d982e1100a0d147a789e510760d9c77f4f5b95ea2a145008f049eb320045d44f579c122ad464a8ba29eab2a9c5338bec9ea706cc7a74f518dd22d1a780cf0117593d3e4c68ccb0cf636ac1854f3b8a82255278fc1e303be2f22602cc051702287479d4dad9b5a1ff2602cc051e3e3d365d48f4b8af62d427a4c6950d223d1e14481d09e3f3c7c2bd8f0e9e8b1564418847318f13d0e1d181af060d3cd61148227030607c2602cef5100220143768c0516e62e045878af5175a2e5c2fd8f2d06ce2c9a602ce09180a3cd455e8d3717413cd679a85fb1e772a8469b8b7a9e6b2a745b68d378e8a34dc7088826980b38246028a891e11301640086ed100a3bd46028f3b170530166028b531e3b15f456d4c0585c2200437686f71c123bd478e89e712123cd46028e111a6e3cfa7a0c5430a8203ec5e44f3f969615f45694f3d8dda2e4279dcae916f23cb41b38b1a9e730d9c58a4f37973614a45a54d378eb61984414828704fe1a5c38f872508e2145469b4f35900a0d14400855b0ab202ec3448309074220c278ecf1d106d3cbe33087450e3a209c4148c191e5d3cce74c8c5915f13cc63308745104e20a434884ed1e5f050c2f74f2d9d320f6c1a381e51b1b36347704f2b8dee1a4a794c3db17dd3c9e3768b489e4b0d1c5f74f2387b60ca2790c9e5106d3c7e5a58a11152a3bea78ecaa90ed62e6c5588a2d1df52aa65128aa91df62e4278dc65f0dda1ada78cc65f0d213c5e28582da9e2b2884789caa51df62e1a788c3df07ba2fb2787ca31156a3bec5ce4f0d9df62db2785c6f110053c2677d8b089e0f03f45f14f059df62bba781c8b711393c0651c8abd1df62e8277fc3db164228245468efa9dfb2dec77dcef30bda17ac77ccbd918f220a277bc2e112a93bae77580fe9deb204c40a8b749de7209c41583cf17b122ee45d88a89de33a644aa89e49ddf05d444488cc9ddb194c4aa4ee98caa3ba2775c8c1178d3ba632b8bc89dcf25342564ee59dca0d3c1aa8af89dcb2b741a58ade9dc7204c4088b2e9dc30b9c1934edf849e1c8a76ec55d089615a276dcb7f0b6a2dc276cc6250c4e006276bceb108a615a276ac25d19053b4e293852317d93b4606883c906313abe7578ada9d9f3b3c56f835915853b3e1a8834f157d3b36574857b15c53b2e1ac804704513b265c185b516e93b1e5c786df15ed057e0af817e9d8b1d7c0338ec388e61a5a760c2b1056a069275fc2010d7d3af612e8e970e3d3aee74b871c9d7302242898eb78e4e274412f4eb5901e2cda759c5170a26)))) (q (q (ReplayFast.packedGroup 6 0x247c797c9091e5e0c226ffcdff15d216247ce8f9b153e286c17083a718523d8441c4c2985c20e9c3b98777053a2df45bd8b7906fa199c378891f124224244ef8a91148e20740d38c2916ed3e765748a9f1436297c2c48f8f1f370d4c5664f9791f6091a7cac2e113b2274c484893512360dfc1be818f048e014c0d781011f2703041864f8f85c20e9c7c68cbb1ec3279c4f28909191e24745d78e31112a0dfc2e48f61117e22627c6c2e1074e227c45288c51f1a225440e85c90b96226462bce3104da315c4824f8d85c227644e9890912363d841bf4dff95d20b841d38b7f06aa224c5bb8f8d13862704647891d18d220741be88390e52090c3b48dff0e3e2dea7c6cb7f1e862ba2442c2e1074e170444a89d3123631a41bf837d107220ec3008aa50ade15cc57189d90b120e9c44283471eb1221614e890911093e2e063830c910b2a447188f61035222127b0c2e1175e0c240608100943b00341ed8a1d1ec2313c58d4f6187b63d846278ade9ec33d841a98f8787b63d627b0c5c1112a276448483db05c20e9c18480c51eb3313c5614a1d954a287202fc247070100361ba800d00be2a245878f591c322bfa7accf5916053be6585876b160d3abe41588290eb6300222fc26d07010bae10a88d70cf60bac22f42158cae195443e405f801a017c10a8b809bff19845bd497d911625f43034a1d977e2dfa10acaa1143a0ccc5bd405f80be08542b98ad88a7b14f429f887c9bef19843494dcb90261bdc3768ba5172e36363b581e51b1a20e2691c19b04bd28e648889e50652281441d421580be003410a88131471085610a8a38957b235c4c5867894732af451c8d231a422f645d04d8185ee0be44c34aad840612447bf4215842a2a962b88eae917b0234048822885430a5c150822091773e2c41640dd86523a1445d80dc90a7115c34b4553874220aa10ac2151ec20d1c2a98c4f1519154e7b08353068e3e5469189fd117908567b08375042a372c2a985f70c0217fc41a8853154a016c6c08ab1155a169c6fb87f8954b3e1c6918573117b2f64569485385c220a44138f8f07420f3402d890518022f7448d89f313ee0dfc1be829d113e22f47ca8329014615cc06e45539f1a2a942a9805b1ab620ac41d83a113ce242454845539ec23e3439482e10aa63a6477c882b07422a444de890b1f2626444298ef3145a1b6c6ff8a1090a73aac62c86c110a619f277ccf611f1a154c74c8f91104a20ec1eb8d2318022f641428ef91d553e4e6938a2514121bc462c45538e520b844f380791212154a7c6c829104e0e841e6805b152230044828c691d323e427c5c3a106fe03d42d34f858cce1c7a6ffc4630cf9372e0d381b3154a20a441383cd00b630040198a210d3237fc3768a2d0ed62892552cf971f0a372c5524f859a4634947c642159ec208542fb86011f363e1441c852b07ae356c7c58f950e523e4c48589911bb634fc7ce800f0022004c5048a2518b21bc43608a2d1abe260a7cecf951c2e20946008285085a15cc7cc4f9385c22a4418583a1018a20ac7cc842d050a3e4a7ccc36715853e1617089e713d224246ed8c51175e38c454883a1105620a402d85df1f3a3e647c24f9d93ce242454883a110521ca4415805b00f20b842a9c55306153e6e7b081b31f3620e42958d5b1f17313c7c54f9b9ec206bc0d98029042a18042fb82e113ce27944f48909123a376c5d78f8f1f32348c7c2805b10560e842d380f51ab60dfa691c5df1a453e6639489f313ee28843a78a2d17fe3e0a7c2cbff1f093e3e414882707420f3402d830918023e2606289fc842b3d84170883713ce01e44848e31042a3e24548830b07420314415882900b61ca477e85539f1e154a7c4c3df106e279c17089e5123a362c0d98f891f3220ac1d0837f029a0ca46278a8d1f153e660d9805b0bbe3e647c38d249f3328847c6cbd9170d3e261ef89e5123a279c6c582e11052209c1d0805b06fe3e540a68328842b3d8441b89e712122ebc1708c51042a0f6c6ad8f8915220c2c1d0882b1052177c7c686c11f1e31647c54f89906e279c4848c5113d2376c0d98f951f1631643608f8910560f3c7c28f9794421d145144f898bbe3e227cac829104e0f347c9cc011f23313c504421d8f7208743df42159ec220dc4f3890905c208541d08a91061206cc0628efc842b3d8441b89e712122ebc1708c51105620a402d85df042a0c2c0628f8d0d8231647c78f91006200cc5108a091a523cb45124f919a4a2b3a7c7c6730d92347c6938cd314493e3639489e700f23e242a9c5530cf908564f38909175e0b846288d8b03663e24360821518b23b847c5cb1d141234927c4c9e91bb63e147c3c56f14213e163948cc71a4a298c5518b891f071eec3dc82bd1da53e0633782530e3d3d865008a8506662bba5d7c2e1074a031c184405f801a0dd402f8813157a3d845d6405f801a017c5d78f4c9eff006400a80429efb0c2408f837e9ef7011c1134f478d2a1a440c98f469ef3230447a82470702027c0804f7783b6088260fc65f0e7a307a7bac6610e921a5a7b9c75f1eaf197c60fc6eb0d252ebe60f8bae9e2706cc3298d3f0eee3d5a782c1750c69307e7828c1f06aa3c3a60fcf050bb220ac1d08827183e3c3c4498f131b963492789c5d9183e3c4a449c1b30dbe224c5484f71827e156a7b7c1b30cf9) (q (ReplayFast.packedGroup 6 0x2c2c5e386f119da2c1a34ec69d0a563f566278af89f7f03bc7d7cb0d160615ec57e4fa58da607945f0cbe10ff93ba64ec89d3126616542c980fd06f613fc77489348d3b207c40d83a907561a727bec4df05b5316662c86f70dda3be2544ca89002a006400b897a8d3b2c0c2ff86010e522a1c5248a030ed21a745e38beb0e6a1cc45828b0b16121bdc3308f4f94961fe234ec7690eee1dcc5838b091616199c378869c9e5f1cd43988b051f562c2a34ec71d0fbe344c34e40ef81de39da738c4a90b2503be07783451f7e03bc1a288051f4e03ba5e0c35315ad234e2e08e7081df03bc00683751cae234c5748ae71fa20f6c7d748d381de0b8400683a706ea395c7be8b671e9e234c4828c7b123631a44ef837f1076163444a48d39e9e234c5e08b5705c20e9c1ba8e570612291c05d8b771f8e274c63488390b8620025e0cb6705c20e9c2dc88951e5e2762469cb6705c20e9c1ba8e5716fe2f0446988951f96241448d8fa49f63270c4e0891d1f4b31a41bf858d10753d3e1ba8e5707b62c6c6278b7f1e9e2dfc46983a71c622dfc4498b6707ba0f7c54f8a1b14be0dd44e3889509b616f45f588a1178e267c30187390dca1dc46d648cb923a232a7bec0ef06ea003472b8fa51efa3f4450b8a5d15363f544828c7b18d2277c7d8883a9fab3f4454d8a5d142e3df417083a706ea2a4471881a915963ecc41d89e5191e24744e3889506fe0df426d8c8a9f4b0f6c7258fa518f6277c44a85b51fa93e9672583db1fae17ec7ec857d1f493f665238efc9faf0f6c7eacc4f16313f4e36086929fa316d42fd88951f9f341441d4fcd96b61dac5af414d829a028c0804fcb874e0b847e4c30901763f1e44a8fc58b5e156a077c0ef1ced3f0632986c90cf530a60a78dfe92ef15ec5a948cb813e0e04442c29b048d03be442858906ea003472b80ef15d225dc7cd88a7953e286c52f82e1074e232c5bf8f4313b2274c484891b18d20c241bf8839107632ec08f809f185205444534f4385c20e9c44a881d09b6315c4b9812302560dfc630c3091212247a465cb57153e286c17083a7119631844e9891b18d20dfc0a8883a98c30b841d38895103a16bc26d8c571ed625cc48f812306fd25de7cd83db16360f7c4658c4f16fd25ce2e6888912e9241e0d78e3104e6241c11448cb9196234e4ec8cbd1e85232e5ab83a711262a7c50d82e1112a20742d78f6b123e232c0958f4f0611232e26d82e1074e17344b9897712ea22fc02c8e3104da241463d8381139a04043fe8007001202a436988d311ad03be4428589001a0dd472b80ef11963f046304fc3802e25627e0c3451f7f3ee44028af29f730d5c55f4c6193fe2a0c17083a71efa318441d89e713ca2424647891d15220c2444a837f06fa09a40c2809f0b8a228444488fb118a3ee40804c619efa291454182e1074e18042ff8e8b13b2274c484891b18d20c241bf837d1072027c7ae48cb86ea395c465834506aa0d4c6304fbd861a027c0644fbb802e2622630c80515ad232e465858905c20e9c7be8c611edb0b841d388950b5e3a2c7b6883a991722847dd4325864a31446458a069efb0b841d38f7c9f7737fc47d8fb898c327644e98909123631a45488e3106120dfc1be8839107606a404f829d0c0231827dcc071048d3a2e316889491973a2c7dc834711953ee617083a7189e2c5c7dc8f7d9d1227644e9890912363df27dcca971426162417083a71f7220ec4f389e51212362c647891d065222541bf814d0b8a37fa7dcca59152e284c2c482e11f623ede6478a389f6b3a246748e7c9f6717fc30082e1074e3ec44ec89d31212246c634830906fe0df441c80bd1eb93ec62ff860105c20e9c44a881d0b8a315c5f588a1178e267c7d8883913ce2794484891d1bfe0dfa7d8c2e1074e0a743b9837d0e72247c4848a4698af0b8462b4f039e060322077c3db01de3ebe56f8ecd189e2bca7d4c18504d2091a077c88506ea003472b80ef068a20147d44fad8e6e1ccc5ac8b5f1f571bdc62c4fa9801a0dd472b888501de3e9e1a98fa186aa2b5a7cbc6610d2d3e1e44f8fa11172001c0644f679ece0c3232ec1af061903be1ed8e4b01de313c54540ef9c960f741ef858905c20e9c32e8909152238c418481a901763e1c73e857d01de2d042ad85af112a274c4ee891b18d2260452a8fa30c6a333c7d048d1874e242454881a9148e0b841848e3118a20f741ef88951d1217146ff8889113a226445c88f3114a032400480a1126a091c1c0892113da33b4468465d8b12247c4ec89e71f2e225448589050c5a224432e857d07b63e9679c88048cbb27ec1ed8a41106e162432e8ced0ee2313c5918cd3163d1a7e0d482468d3b12e416d465d87ba0f7c44f8bc7118a22542e283a7103a3a241ef82e117d606bc136873704e60e0408080a9000e002446b865d0d3a1a7c1104f9793b20b846288f969f470f741ef82e1074e17fc7d0cf79178d3e7e2ad8b609f2f247c44a85c51d120f741ef82e1074e2a447188dff035222847cb83809f3b06a45f14f6188e215626ffc2e11c620c24444809f118a040250ec00700161512442c00d110a2e0c57b8a1d06a62b6a50ec5c1112a276448482e1074e0c240628ada910b00341ba8e57143a22145748dff1f360b841d38f611076279c4f28909191e0c242a888949ec30b841d3815106fe) (ReplayFast.packedGroup 6 0xafc3d9824503e2088a489c5c1159111a646889dd130227bc40989d318d220dc17083a713b2242461e896b1592292c02a80c7061a06a40d9856f08d2285c7994469922624dc29e893508d21552525c813106e0b841d38909187a0f741ef856f0b7f285c2df8b4c92d7171c4b54a3b94b215bc52a49ef952e17044f74a178ee22d324b5c5c50b823c443b88b5e91a30f741ef83a710262254744881d0b8a17042da8a13152e29645af87330e563b4c7888b590ee220dc4f389e91b0e23446ed8e9f100e1f043768b41042e2d6c24286a88d3f0f6c1d3881305c20d4c34f89d913a624246348a47061220dc0628b1716be2d641b3876b20062d6a34fc81305c20d4c7da83dd074e225440e85c50b8216d45098a9714b22d7c3998f1111421dc447d883713ce2794484891d0c6730ec614869e8c5b36ac186405d8eea121402e8cec800b392c7fe800d10e200142fd862d16de2b2c2fd8a9b14ba285c2ff860110260b841a98fb51f660f6c41a86331e662c644ec89db06ce24246ed8e9f1ffe38c43988f828c5b21c451d896b15aa17fc30085fb074e204c1708a7f148218b444a89d913a6242448d8c6906fe0df441c877300ee227c47d88c514960404029811f048e06a41864a4b800e027c32e824692d717fc30085f70a8e0e9c3fd82e106ea0f6c41a8f9915aa29fc5208a4b112a27644ed89091bb63a7c61e8e8b12d6046c7b6872b1586201c2b3856501ca038c5698acf022a034c3768ca31f8b33042ae4f6d9d3e1ee42948ac69d170afc39987ba987b009c014830c92d70f74445896b1da63c4439885850dce1ee2525c9fb0c5e171c2e28a7f106a17fc7998f1114963f1251dc6010bf621c41d3881305c20d4c7da900114763a2c4ec89d31212246c1848c3b1c620dfc1be80bd035204044628c3d18d220e43b9824694770d4c40982e11f6a0e9c51d862d112a27644ed89d31212376c48d8c51061230ec71881a91eda3f262be8a549edb20d41ee86010bf6204c7698fa301223a7c3e04f279e663c447ff8a4b857e1ccc4858ddb0f7d28ee1ed881305c20d4c7da85fb0bee0e9c1b38e09149a2a2c5468fe90b5e175c2ed889500ce27644e982671212246c1848c3b12d306a47d1411d913e3ccc4b488f51f9204747ed49ef8126023c31a463390260dd444a8e89138e17142da8733142e2a6c788446b8b6a2252002ce4b001a21c42a38ffd074e204c525900513ce27944f48909128e323c48e8ddb112a3a2440e85af0b8a4024399872b201618cc01e89ef1476001401b889d1272295423585290dce1292319c813074e20743998729112a17142d78e8905c23c9c7b6837d0ab602ec186821f043240343b58632a01b16bc2ad80bb061a06a40148f850c6718cc3e04f8584861da43b9824711f622845558f85154d3c9e40983a7103a1ccc44a85af1d120b841ef83dd13f6156c76980bb06120c3410f82190f821dc43b58f269da7024c769500b90260d147cc83db1ed940261708a2b155e156c05d865d061a22840d99007933e1ce2802ca4110263a647cc883b07ba0f7c41b88710ff62b543b8876b1e4e27644e989dd1212246c4c08a7f07ba0f7c2a383a710263ccc45288f512ce40142e38fc9023b014c1708125023a1a7c1865005914a259c2a38fdb1f8a3f2631a85290b093f162d785c50ab627ec05d865d17d53c9e40383a7112a3a2440e85c50e661cac4fd8f550dda2b3a525cffd074e0b841a98a4b13ce27944848c8f1f913a9e05d8fc49497392c7fe800d10e2204c41b87691d320d4c1d38375200229c43b58f271d562c7458f86610dda1fe452587291d4e2072793c813106e40043b5835314e20d9c79350038dda201a793c57d100e3c9c5a350018afa2d32782c5290ed61ee2466c93f091116fe5e3889f0b7e23347824fff86a6354c7188bea8cbb0b841d1865c9ffb00347258ffd10ce2b627fec8671ec53f767ee85a4954b2d845528b7e9ff71cf43484ff986ae0d5455f4ff799222252291c52309593fd634b8ff3939e1c927f1c5b71fc53fc65f58899178e21e43b884ab0a0d3fbe3718ae29fdb0bdc7f5c66f0ff13fa62d38fe79fae156a7f2c2f718293f8e07c85949fc30b846658953061a032400480fd1fbf12b42cd4fdd82ca16aa782ced31e093f6e0ba889f11993f660ff833a9faf04cc05780d29f7f332c51c445f85c20e8c15f8e31121624146ed891b08be1eea5efc3db0da607943fe8bdf1dc13cbe1708f2e8d3f1a7c1c04f5d85c20c241bf837d018205447ae4faf8e8a20ba797c3a513c1354e17083a51aa53c8e4e4899b0d511a761c082430e3d03be0018246801b0dd40068e5701de2c4456e8b030d3a2c042da8faf1e5e279c4f28d8b1e453cbe5818b010bf63cba34ec0ef001a0dd472b8b11150e280c5818add0b123efc34e89e713ca362c647891d1e4617142e38c4f15f20b9c1ed8fd5113222fc4798ac1069a0ca4770814d03ba078412383829fab0ea440e826d06f93cce1ef83dd178d3c8e6478801100a0d141b38af907b63b840f28b0719a61bb453a8b0a8d3b03bc00683751cae2c447df8b030d3a18b4797469d8d3a27646c58f231e5f3a647ea49bf8e6e26fa791c5f70ace201406b834506ce2be462cc2e71e451a765438a491406207c40d83a907561a7474c883b106e3ccc57c83df07ba31647978a7517d6))) (q (ReplayFast.packedGroup 6 0x2d527ecc2e1199631444c68a55168e2d040d98465061615345f489548aa70d542f18552812b17dc7c980949453024c04887c0812b17dc04a803101332d2c2ba8b5c812b178c51480950132192a514c03114523d127dec81307ba3ed63b988389e8b3d146158c9b8eb2326a787c8bd03662a8a416c7291059353e32e8d4f1e1e3ece5b08b4f0aee2b5a7a2c5e31e89353e4098355149e270c4e489c1131a332c4488c69107620dc3b88fa3111a00c46a785471f363bea6a7cf0906aa0b8462886e51da62ebc7d981b31a9e119445e8a411e213ece2ba8b469da72d646a78ac880633b4c3308745006200cc34b4fa396961604569488d911a3e4a7cdc02f006628542f18560911b025404c888d0c9d3c9e5d18ba5169a0d5437487fd1386332c7938b8906aa0b840d9830b01763e642ba8b5e97d3195432b8be89f33178c2ad4f95935a1ee270bc5d31c2d3c7655a8a311e390f367798e95079a383a7c9c095013219327c5c5e310553db6114822505260b0a793ca2d15623b4c5cd4f1d9da62e7278ac2e1074a3e2a5f4c2e11c622ebc1858be911311196232872d1edd3b4e62383cf1375353e1a98d5305c2314471881b3117a0c2c0628a591e66353c78845539e2a154c4494e9f82f610c26efc65d10da36ae5a88ba90b022b6208ec37f023a0df26cdc189048d353e0d9872d061619e405e821499d31bc440349138ee60af44894c8b9496318444c85c50e62206a630c5c70756207a614c2f71fb1197632e8bf196062bf42be8ac094970ea451dc733103927be670872b1b3630ca4d4c277103925de1618273075220724b5c227044a09bc161496987ba0f7c6a6494793521de2489cddf107123460f28ee0914f196c0ef86a4912f1564429c44d0f67138423b469f9fae157a32ec0051ced18ce78e8b828c63260431a462d8bb215622dfc1a710a5148605d855e848b0a54113400d92ee2e0a002c00d1c9621c4002800d1c96219c5c08ae9153e286c52f881316fa09142908b570b7e20ec65d88390ee62b341d382e106a6031c4828c7b1236277c1bf889502a216e47c645bf96ae0e9c54f8a1b05c2279c4f28909191e247444a881d06fe0df47ea85b90b92172c394872b04862d9c44488a116f62ddc2a4c8c511f619845f38725097208640d3830d0182152c080893500e214fe0c782468a433e6c2908547074e204c1708a71114e2ddc29e889513a6323c6348a3910722c6c2e18367100d14f617085af0b1a156c1bf80bb18c114862a383a7153e286c52f881305c220ec4f389e51212323c48e8895103a3f541bf837d0e521cc4395812312e62274450805916f62ddc44c80fd0b1e22dc47d89510cc224d40c7824710f201d432c8b790dda1a4c0d38c3b06a63f82122c005048a3bd2234c1b31f26085222fc8a111f60e9c1708632848b0034725800510ce2df45c08ae9048a117c44a89d913b624244a38ddb159a20d41d38a9f1436297c17083531cfa0c2471880bb168a1b9c02384691e221494240c7310f7111a628084f917e2129222fcacd106a2a7c50d8a5f10260d4c5a286e708d2180c2c685bd0b763ccc22f8bea88d316bc2fb8fe916cd09167258547001a001443383db16360d9c5be8b81074e2ba454f8a1b14be204c12289e713ca27a44848c8f112a20743988733168a2b341ee83df074e0b841a98fff1cfa30ec1848f3312e622740d480bd0a4222042408ff0848b0e9c574881305c220dc5a286e7100e170c5bb81b30e5620744ec8079121218b47b7411d997620e40d48151053a310a012cc8f122100160028abf000a15f457140059ffa392c0068005004a21c44098fd1074e047412286010bfe11a42e0889513a631a441c8a4114fe0b844e9891b06fa0a741bf89d9121230f403b889f178e23ec4628f950a7e14f408081a91f1511a608e8ac8848b0e9c40982e11076279c4f289eb1212323c48e8981187a2254744881d06fe0df47ea89ef0b8a17044698729048622745af88b70e562d745ac866117ce1c9425c8219034e3ef210cc4750d2d04764098fd1074e0b8408e883b04321704063821f99d2225210cc353048a204c1708fb51fa2284c52c8fb2823b0d4c12282e11f6a0e9c4f389e51212323c48e8c3d187638c444a837f06fa06a42e28c8a818f0d4c6a7402590e2009408e8913159229fc5208ad505c20e9c44a89d91212274c48d89db1bb620d42348219018e1ccc15f86310f7d031e170889513a6246c40983a707be031c2ff8f33118217ec0608101070227647d1818f0a9224d210cc30d043e0864318856f0f822d32234c2e1074e17ec4098c3b061238c45d78968823b0e9c1708353048a047452c85c1018a2254223cce9061109162b98a96823b204c17083531f6a17ec1d3811d112a27644e98909123630ec1848e3112d1047640982e106a63ed441a85ff0b8a17043178a131e4e2d7a012c3db074e1a7c7cc88d113ba26044f780250b6a28ec40989d318d220dc17089d9121230f44ee89811266246c1ee83df0ff6047429d856f1fc624d42c985bf142e111c02b8ee71e650476409883712120f741ef8b5f0ee20472012ca3b11a227744c089ef1026274c63488371236276448488ed07ba0f6c1ef83a705c211a40298057035e19744898ac9018215bc50b8f33111622a47ed88c112be225c47286350202009429683810ed6) (q (ReplayFast.packedGroup 6 0x31a461d8e3106fa3ef40d48c428b1b181430183a710260b8444a8a4b0b1a16ec2de837f17d624845e389ed1f792a1650b805f156629cc51783a705c22dc454289d913a624244ba830916c202ec4f94a85942e017c5598a73145e0e9c40982e10c563d0c4ba8905150925d61d3881305c2246c634837f1f7a32ec0a88f8c8303285c02f8bc10301173639587b88303285c02f8ab314e628bc1d3881305c217344828c7b1236277c44a881d14961cc40c08b710c0628820c0c5af07b62c941ee8ab3146228bc2fb881312ea172c44c88f3196e15942d285a701c6114407a80410702060412349759f3e3f5c2d345cd80be20d45598a73074e18ac2e689db1bb625d43018f33156628bc6998ad71ffe1cc45a785250f7125d6170830901762dc44f98a8516c117367188ab314e628bc1d3881305c2225440e8f2f0e62222478889750c061734542c0c715ad017e1d3881305c20d543728a4f138627244e08c8f199624746ed8c69112a20745258c3d060e3ef479787290e6206a402f837d10721dac7c2405f9e5e0b841d38c3d102620d4514889908be23cc2c6805e942f22c45d1496985c20e9c489c551061122c656a858116991a7626d84599142401a04ac023074e204c170865d0c56025422c883b13ce27944768909197a323c48e8895103a292c1be837f0e521cc47d3812305c20e9c61e881306ea30ec1848a4f034e06a45598e35173a2fac44c88890cc2257447988b90d26091c360807100ea0af448982991bfe012411385b9008e03f222ccfa707ba0e9c40982e10d3a31441848e31017611644f389e5197a323c48e8a4f112a207455985af1e5e1cc422f85b91f3d116617083a70d3a0c2405d83dd07b60f7c40988370ed611645598969149e285c4e18c8f1f8d11663b882e1074e0c2405d8c3b035231444098a8514e63ccc5a78ad7018a02f47ff8b6110fa1cc4292845913e620742ad8b7113ba16bc25488b0950b1dc43b58e3105c231441ee83db074e204c3728a4f138627246478891112a207479787310f6222747888a2591ca00dc79a4a218b7616f47884a1795662a5c52785b91fed28064e989330b2525a661d81a91c622acc4b48a4f03e2270c47182e1074e0c24647891d112a3cbc7bc469d874e204c1708375120a31ec48d8c6913be273441d8837112a20745258a4f0ed21dc45ce87290e6228bc5398ab31c6a198478881230d3925a60468091156622ee3728a4f18b6089a07ec0fd01f2032204ac813174629bc5578355012a2d7c45d890518f631a44e6883b106e1ff437486d3142e25a245dc3a705c2031c56a409586aa0e9c1708095061202ec2ad85af112a2d344ec86e91cf502561aa8c7b139a1ff402dc6e91699008e32e809500462bd44328a01150a0f345774023812a1974011887300b62e9445d8b8d036621cc2fb881305c2313c4028b2715b20d141ed8a211f7e0c2a510c0bb018a2d8c2b28a198ab615742f08a09889611da4f9c5cf0ab522ee4098c4f18922c9c5cb83db068e363202dc8bb10e6313c504834705c221cc627805b14120f6c2fb89f3120a2f746f749f390e622344dd81b313e60c2c1e68f891f35282644689f794120f3459049bb94420f345c3405b90e634244398c490bee30ac44689f713ce362c02d83db1dc2079451289ba80b7016c4398c4f164127de02d8873189e2c842958c8d0ed63cf245dc87311751196324864f0a1a0352011c0950cba28640118465171a06cc439881305c2313c59383db068e3a644f389091b160c2c19480bb01ae2b640628b630ab6157476e85e108ed11964398c4f164e0f6c1a38dcb1001008e5588d1f004611944f3890900460b844f9c873189e2e1c5908ad303660d1c18580bb018a3e645ae446590e6204c6278eaa804721cc6ad89e7004622341e64023942228840d989f713e6008c484807910e6313c7cd8a0908ca30d41a38be89ab721cc409883b1d32356c7c883cc9563353c02d8873189e204c5584d4f90e6312202dc873006300c43a2805b104d2ac65c88f2d164128b641b876b172128664398ba511772ac451683cd1735025604a8af50cba2bbc4368a01150a0f3677985e9079920b630a86111efd02566ef865d1e4e36ac32e8d4f0bee02545188ab5178220b45b08f1d17161c245ce8b4f08c60b8440986e7156629cc55a8a31145e22ec5b886050a7628643018e17121624144c8891b18d2235c2328f6f1f7a20e432b872f178e3c4447a83a501f2017a70bc1b305c20c2c0628ad6943306cc5598a73145e204c3b485050ed61dcc5ca86670d72076c5e38a19121626444488f6f0f62088250cc1b305c238c45d7830b17d6030423282151322235245dc5d31de520b62f18f45185619147cc855901a6139c00e84768aa7376c3dc409586aa1b9452789c91122025478789c118d2270c665898d1026154c7ec88bb107215d4769860306aa293c4e08c69102620e44e18ccb0aa627244488ddb131a1b945ac8ed316aa224c66785d3074220b43dc48bb86aa293c4e185530dca27046348fbd123a263440988350a0a22ec30285751f2522ee2a985f705c2385c5108a151432118c2e988bb0e523dba7f1c0370076298c7f0c1b304493e4e1aa86e5149e27244488f0f1386332c78482e118a226345ac8a5911262f1c1d28beb0e5a11847b74e178aa617dc2ba8f931c2e) (ReplayFast.packedGroup 6 0xdfc2dc85c90b961ca4395824315ce22244508aeb0a922bba078c0ef148a2a0c1d3881305c203c419289d913a6242465e891b18d20df41bf8fbd19760872192ca4513fe2a0c1d3881305c2225452585c90b962fac19289091f72244a192c813123e279c1bf8fbd197605445e3411d97ea0c22078c0ef13fe2a0c1d3881305c220ec4f389e5121232f4647891d112a292c1be85c90b96228446f811c81df29144ff8a83074e204c170862b01de2bcc078832513ca3ef441c8cbb0ed21dac5778aed01fa27644e9890912360df41bf815100ee23ec7d48c3b031f0d14439880481fb199c1d38813103a1ca43958aeb0dda3d3a078c9ff15060e9c40982e11076279c4f28909191e247444a881d14960df41bf81230e621cac4b988891142163c45c88df126a063c0dc8c3b061a03cc07e40ef948a27fc54183a710260b8431580ef10763ef441c8cbb064a270c07889d913a6242448d837d06fe08760a888a911ba04767dc8bb7060e061413481b881e30e9c409881d0f5a3ee43fe40ef874e0b844f389e51212323c48e8895103a292c1be837f0e621cac0918889114225cc45c88df0b1e24d40c781b9060e0c341ab80fc80bf0f6c56f809515e6017c5788fb901de15e455f40ef81e229144ff8a83074e204c3158895103a292c398811d1e5e31ec4e680ee830f061c0dc405f95e62bc47dc805f01e3276465e80ef9fde1ff202fca4513fe2a0c1d3881305c2225440e8a4b0e521cac5758aef0cc2017c41b89e7121232f418387fd034e3f4a02fc7310ee21eb478887fd17ea3cba02bc0230cba017c02b80f1043a03bc1a38444864b0e9c40982e1191e247444a881d149616341bf8731024625ca077c45f087e0c941d3881305c212ac234843f064a03bc48284dc81df22542e588131496172445088fb074e16e4170891b18d225d41be8fbd01dd137621f8969112912ae409807300de01d43018f8e887f0c9422f843e864b0b841928321142d117e53888131546117c6a78aa688bf1b3c3b58e27145110fe1d3881305c218ac21f845f08d327644e989091b16246c6348c3b1c620df41bf8fbd0352054412388fb00ee00e419487b088bf0e9c40988951e86163429e8a58887f204c3018cbb1a0a3d0a10ec05701e210fc234883507ba0f6c3fd83a710260b843158a71142e1ec40c484ab13b2276c4e989091bb6246c63480c7175e30ec71884dd043a1cc4788860308bd13761ee83df1026333c4528f1112ce14942c344ab87b617dc44a85af0b7221cc324817b10e6141c6278b1d164232dc33084a18a6e1fe221fc43f08d30f6c222c353094110fe02b83dd07b60f7c07887fb074e204c170862b142e1ec40c48469088a27644ed89091bb630ec18481a9017627cc25585070c063ccc452896709423ffc39880bd10fa12a42a089350b0610fc29284dc8a0f025458c44ab9c6230ec41a8f2f023a1cc4269821c888b0f6c23481890f62285c2fb83a7102618ac44a881d149616bc398811d02361112250c8731eb111a604a8b16888b156c2b38181815a034a08ec9730c063c42078c05712422abc5158a6f01e206041d3881305c204741d3881305c2225440e85c90b96315c4508beb133e1ce45238905123631a41be837f107232ec0a8829d178d03c60c08aaf14de0e9c40982e10c5603c408ec9d913a6242448d8c69187638c408e40f196be2abc51583a71026225429e8f4280af0e9c40982e113da015c41d89e713ca27a44848c8f123a376c61e8895103a292c1be837f0e621cac0918469088a03c2234c81300d201ac0368189154621cc7968c491ea903c648482e1074e0c2461d81a9024630f4476862b111222845f588b911f62574123807100ea1dcc15e82991bfe16e407e8c8d0d821f0411380470091015e1ed818900ad02fe39587c280af27b41ed87b10a0e015c40989d318d220dc3b882e1074e27644848c3d00f20f741ef8bc7095606cc36d872b08d219e202bc81313a631a441b87710ed6276c6ed80f106a60f741ed83df074e111436d872b1482015c04980910f85015e4ec80790db606cc33c86550fde3dbc48482e1061a30f44e989331236276c6ed8bc700ae22d44a68ee901fa135c7ef405780f21b6c0d986790caa195c7b7890905c20c3461e88ed178e22a449b821511ca02fc0f88f8700ae0afc23387c30942088a283c813074e207439584ab81e211161a9881310e63bf2078c3dd07b60f7c1d3881305c21ec450b818901e227644e98909123624cc6348c3b061238c441b81a90ee22f1c47a82470702047c04f8beb1ef221f42dd8f411ce1062604a8a8a81e3204c1d3881d0e62225452583db142e1ec41ee82e103123c44444889d11421dc445c88e511f620dc4f389e513d223b4484891d18760c2422f81a9119616e444080c90a8212ac49a84450cb2141c0f887b50f6e03c41134a17812a281a3d8c095149906261ee83db07be204c1708f2f0246242c4828891123631a41c088370ed61dc43d887ad0312091c47d88f7144a01da0c4c1a9031208824f6c3a710260b845158aaf124220ec4f389e5191e247444a881d1faa0dfc4f68181868e06024f6c12309b622844cf8909148e1ce2490c3db03032c8c04ac873189d017e011865d012a285c02f8bc10302285c02f8ab314e628bc1d3881305c22a1430186050b1a27644e989091236))))) (q (q (q (ReplayFast.packedGroup 6 0x27be1e183c513dd27c648b87f493df384403384ef104d27b670c85d91056209c1e183c509de019a4f1c10b0b5527361cc827f073d26ee16f86c30ca634fc0f2898b18722f74352832b13570c9c0a9892c933f1ee463287fc932b37041ce82af1d1d25de0e6869292eb26344d6496980f22424490c67912271fc4183490793e6173c7eb85a713e216aa471c3ff072d23362668466919707343a48747062e0c6c09f806691272f3c59847b59542005c00a89a48f5b199c798454f875a1cdc40e44958cae0b8c4aa443990161cac32986c30ed61ed441b84390d4633fc6e989971b0e00ac26b898d191e26bc619881d14521ee4096827500b2333c317895f093e012221cc76b10161ed441b86c30ca61cac24a85010f5a26bc4d68079191e19dc40d8439119a135c49b854f08cd21ee1b1833a8f5b202c3b587b5106e140424a803d10721eb40ab86c30ca61cac51487b9114a222c4ad894310f619dc4c889db1036134c317804890f714043dbc43909111ed63b586c30ca6202c39589e713ca27a403c8d87191e376c619867718ba33844f7881b103a28a43dd827509ae0a4c096889a893723fc16044958ed61b0c329880b0e56126c41b89e713d201e46ed84950ced126e3b5880b0f6a1dac361872b0f6e126c3dc47b7807a1dac361865310161cac4d789ad135601e46478c69186619dc62e881b103a20e413a8461025a1eb45f5858c8f6b1b0c329872b145226bc4d68079191e19dc43d881b08ae2a5c3d8c5af0ab11eb63b586c30e560a7c14a8ce1132a1eea39ccd350ac91c864308e8c8d3b058407345e78cd219ac4c2458d8a02161e0ab8bc689bb07f41b4823c895702f41728308895321c47d544498ab615740a18ca6887f3b44618421d8fee3ada077c6df0ff9017e00b8019008100be017805f074e0872017c02f15ae00bc29e8355005e017c56480ef13b232f421f40ef86aa03bc63d89cd087f00cc56340ef912a0e9c2d7835501dd00be25580230cba017c0178875111a0d4c1d3881305c210fc5178a3114e62acc5b08b4f09ba27644e9890918d2354c61d8e310612069c0d480bb017a27cc5b8855b0aba179422b875f1eae2e542c18f331e2221f42a084a90906196422445838c0633b226ecb611026137221fc3530046197402f802f10ea22341d3881305c216045088b4109ba27644848cbd1ed630ec21f85e5034e3dca26ec3a7102e0dd444a881d0b5e1ca42ad8559027e034c1ea80ad050e159c2b48f570c223302017c02f09ba2b5c29ec575158d137601784ab8af215dc5a7446986aa224a114c77f0d7100be02f83a7005e087610e8acf1f42224c56b421d8046017c1ee87ab043a0d4c1d3881305c2242c4828c7b1122246c4ef89cd112a207426d8469145e2acc5a78b8b008e06cc3708737044a08a44bb88fd11fe23cc5f581231b360e02234c3a7112600cc5a3421d86a6291c5c58581168d03be1708f68805f017c0178ac9158e3e8456b80331386323c6658fca80671ba43fe402f80be0d4c077802f006628c450a85610b5e34ac6f4889481df087432e802310ea017c0778c7b13be22542d78813074e207439489cd120a0d4c33983db0f560b8423488d70ca21374023855b0ab23f5c2388473193e12ac36087fd120e28bc5598b710b7a1a72255c0470ca2204c1d38c7b13be2074394889506a619cc3d58693139e16045178ab316e216f434e8907173a12ac36a8b948957344c26184aa89bb10fc375869108e21372234c05f18f6277c44a85af10260e9c40e89cd120a31a41a980230cba156c2ac8fd708e211cc23486c10dd61ff421f8b95145e29cc5598047120e327c5b8858b19da2882234cfd700be204c1d38c7b13be207439488950b5e241463483db0046197423489cf0d0e13742c0853d0a9314c468b453d8e5216bc4098c9f09862dc42c588370ed21c845ce44dd93c61fe2255c77f0e4111a67ab86930cca3ac4056845f8ace15a428b8cc0887f2d3c5a486d30ff903be32e802310ea22341a9805f074e0f5c1708c3b0612069c05d821d01de3d5c2ad855d0bca178403382d7086218ec32087e50aca146466040ef90ea22343af85e501dd08765b085811681017e011865d00be087443783db1ebd0876437888d07b6313c4fb405f8046197410e805f175221a455a8a31079a2e7202fc05f0af22b641aa83a10af2224c21f8ace888b14cc327443f90d222342bc843f0bce27f463c443f8e9e0bae434882680bf0d5402f88930af22b6421f8ace80bf017c2bc8ad881df21d4077875e80bf204c3d583db07ba0e8c02f844481df05f4077405f86aa0b8433981b30dbe1ff44e189c913822634665889118a20c2c7f180c10a9a0bac4aa88e311fe195c329805e888b21a444689bb087f21a43a78828843b008c10e8a31156a2ea464a8b60843b008c32e821d16c621a450a8a99079a2d72192c9c30ff9087610e80fd81fa2b6210ec8691f36223464a40fd8b022d42078c2d70fc903be21887d70c9d017e0f882c30441008e32e802300ae2bc402f8a4513fe2a0c1d3881305c203bc0788af3043a20ec7de883919761da43b58aef15da03f44ec89d31212246c1be837f02a2227c03b8bc7118a23ec7d48c3b061a3c541a280c1020214ec49a821520062baa10ec54713fe2a0c1d382e113ce27944848c8f123a225440e8a4b06fa) (q (ReplayFast.packedGroup 6 0x238a29fc26d0a7d348e1568d22a057144482d46858d0a40aa615c1a118553e660ca8f988d3b02cc34e45e78cce179a84dc88d002e005400c896ca133223400a8019002e299266bc88d19ad3dfe00b8f7ea12f0eec415509587b63b82849c2fb0ff1424642d8ccca11f02f41855057a01a415a846c2f507fe0cea845c01b01a523be02388ef1b2542261768e01207e006c7405087803a0452622c6f71889366e40783a71b35421606283490611420e2ff8ceca1030e9c40e507f85ea33da83ec19d040d31fe0ed8c7ea0f70d1c0d98f6f18e22a4283cc19503a541de12e871e921b2644486507583ea0cea839c0b30b4d24864c68ccb124126ee39589baa0e31e0442f906f87de2122836c36f100941ae16f832aa0d3195c0c18678a0cf0fd469e4da58eee35cc14f905c9543263433b4a9581a6156a446ca95111a36945504cc5865633141125065803a034a831cc4f01cd41866ce8838a0bf17044fc505d8ca61a9282dc4510925416639f8826a0af1dcc3e05055841e08da446c88d1529379e3948be4911b22344398de6a0a716f42dd8bea94f311c453c50518f4e1c7a827c5cb103d41363768802a0971dcc1f08d72a0930d9471050478eee35ca822c1a70449410e405883689f313e428287b8a08313042d24bb98dde2ee281fc31b015a380281ec453092540ee089839ca0731fdc1b2833ca06f2574296502f8e5640bc33b5035889e11ea819c6cd1abd40c608985aa92eb14a423187b912ea19da817c99113b6206a816c44f08ed40ae2278fa0a053394410350278cf61fc418550258e8e11bc38e851908a9408e1f4902102662f4a810c35f0631407e16c87e09a231bbc688501d879e2f623d9cbbd0f653a0619f8e810679406e0a08d0b003a025a80cc25d0e49404618d8317027e404280bc2ef062e40561de83bf00cd404e178866506360c5c3498695027e13bc808c28b00cd403e12d8397056e1c7a806c2951f6931ce37a8c72a017206c40f873107562262804c6650d2d401e278814300cd2a762a08a9ca00b3ffc2f48e0f198e40061e188289dd7166c2c9814f02463baa7ffc82b104e0f1466343d397b20f4c4154ffd80f22424489867a9fef1bcc7f8c1fb0d713fbe39a8d569fd321547efc79d1fb30fdc4244fd390b63262546ca8d002e005400c89b49f970bc47dfc2f31d613eae179866705e2299417682ef043a139422684510d6e1afc1038dd71a231bcc3b34a81805600a433e4a3187b614ac19387691a2127fe51885a692df2a0400b8019002a25ba007c00f13fd27b600789ec93df003c4f7443f801e10fa508c00f142120b6007882c80bf003c02f4c9b801e326a512c00f14493a560078e949df7003c77d48cb801e232a4fbc00f13ed112600784489d5f003c7574333801e0cca690c00f1a412ab60078aac9eff003c7bf4ec5801e3b1269bc00f1a6d3af60078ebc9dab003c76a4081801e020275dc00f1d7501fe007807e8083003c0204a6d801e29b2041c00f0105010e0078042808b003c0224a65801e299276bc00f1dad38460078e108ebf003c3af4e0f801e383a641c00f19053a5e0078e969c03003c7004cc7801e331a64ac00f192934960078d2498f3003c63c4d27801e349a600c00f180130be0078c2e80cf003c0334bf9801e2fe25ecc00f17b1300e0078c029f4f050c09b839a93770d1c4dd4fa189de11da7cec4e1098530ae13f8c2a9f3704d408a4f9984fa097a7c3c00f1f0d3e4e1e5813d10553e4609c84309f1f04f40bf4f8d826e045a7c4c34b05be384e70987fc9bf30dac6fc458789f2161a7c3c7690ed629944b64f8586320c741b781d29d63003c7584f798cce1afa1e6c00f07992f8e0f182a10d490f3643683cc836306c40d58be2938b0d941f489c49ee706b4171830a9ebf0d941a04f5d87ea1c827acc6fd187d087e10f8c3a9e9f199c3ca8a149e8b1e444244f4390ca200279ec4930ad93cd6302883a9e6303941a14f2d875e030c1874f278872008278ec42f08561f6c43b4efd88b6195433d4ef38a621f7a26ec6f509b93ba632c865b11013b4e2d28eb78a361c720a5c149029620ea740c2b3041139ee0ed83429ce305ec3234e3591ca2402718c57312dd38ae2dc880d103d389e29487c09c2f170444a4e0984b60e7a6ffc8dd037137be28086a29bd323940f74ddf84b61c9a6e9c25b08020e7a6e7c1af1f39372e41d8cbb12f9366e223881c9b1b081c35f4d6b8b5e207a6adc4ff0b3505561f1832902aa20ea69ac7351ede135c40d4d33813e03fa695c5cf0abd28ee1d68a3a9a2f0f8c06d83289a1f17ec408883b0b2a0f5c07a8398924b0ecc44489249953172440d4ca790260f6c1738c6917ba3a64502832899173d744b9440b8636102c18e43b1911224941d84c65901e322a62bc1e5069e32a45274c43876a0e5a61ec2ab009530de40983df1d0130c63b885ff106d30ae1c4825e97eb0b3415c4be98c1a212a5e0c1f907e20d025d7c3e11d0a20e250ac25b0e3d27f636f81b31ad61ff2009c16b02ca0e6a008c6550cae21e2007c0130022003c4c18e09142a15dc4fe47398c261ce255ac80b0ed638aa558c87319992a9e1f78dce95331cac0104a8591ae274a518c5130b5528963a4874700cd285e03180610ec928461e883d300cd27fe414882707a20f4c61b49f79052209c34981431a1d) (ReplayFast.packedGroup 6 0x453a8bad09d209145ce00a8019130d45c628d816b056e005a8b7c0e30ad945b61f98cd705da0d7c1f890af067d45ae00b915ca2d31e543c990aea2cf1e243c590ae91bb237444e51659122089a8b1c4c121e5458617683611c41457e3c88984a2bb123c24880150089456e101866b002e1e6c4ea5159a22e4264355856ca2af0814556856ca2ab0bb41b090aaa2a7019c2398558a2a3018c09c80d50c8d453e335866900813806700809700c2074a8a6cc8f1c9d452e87f855aa2931e6c3ce90aea28f3b642b6514587fe213a872c60f21c9450e17982f1130d4506153804aa27f13c4433913f086204f4033828107360e5c613815905fa174c08b513f89e20a1403381371f4e0e6415282fb00961cfc130513d86e210b421782d3027a019a89dc7230e3a068c12f513983fa0cfa89bc5b90b3144d63ed87d1051944ce1e483c700cd44c62ad8559027e13bc033512f8b4e169408584b900cd44b61b488068eab35243aa8829104e17ac508512b90ce3bea829c1bf062d1d563aa8a10944320544e189c1191e31a47de905314421dc4301883694430f7c5258815144222948055053938231a47de89c3191e292c40a883b197618144528bc720a6402a12cc259002d1f6632387d90c9144a61dc83b700cd449e1e290058786019a434c869200944961f4833a9a9b20e465d8d4ca24709441cb51218f061e1400a511fa23e19b43378958a23f1c7439282b10f063f0a62fc58919ce317a88ed11d15d61b4c5c2511d8d8a1b7c576501d971a1b7c57a488d911a4072803c88d200d40464469010a02f223480b5005911a40127ffc88d1ffd404e4469012879b22341e6400f911a003a4f6c88d13d927be44689ee887f223421f4a11911a2842416c88d1059017e446805e9937223464d4a25911a289274ac88d1d293bee4468efa8e73223439c48cb911a232a4fbc88d13ed112644684489d5f22347574e19911a3862690c88d1a412ab64468aac9d8b22347624d37911a34da75ec88d1d793b564468ed49d77223475d4017911a005a00ac88d0029006644680189db3223476c4e11911a38423afc88d0ebd383e4468e0e990722346414e97911a3a5a6b7c88d1add35264468d48998f22346634c95911a3252692c88d1a4931e64468c789a4f22346934c01911a3002612c88d184930be4468c2e805b22340164c23911a308a033c88d00cd2fe64468bf897b322345ec4c03911a300a88dc27907613e361ce839702c63e3288cc6c5036a30cc13c8306a22f22347bf80150032005c02286bca22b194c3628676a22722342ed85d700cd444614381d6a1df2234877510f911a2844414828906393eee44680191f75443642490810685442e4468e110ec525de44681cd12ee1a542779010a1d730e45ee90eb0fe20caa884c6490c9a13a406a5015911a4052883c28b05120c7a7e1c88d00323f0a84ec88d067e1aec84e86b89c5338a43dc5105826e42d2881c0ad01cd3a6e0b58e9a99bb33747e04923868e07943648653036619ec4c5899318722f744788c7b20ba1a9c193832b17c60884183830b0a06054c1388129114a248a880c2b5040d43fe44685e10bca019a87ecd8920b943ee2eb85aaa1f343e45d6880d16e943e6405881116e543de5d2880b174d43d6446801500323ac2879c7250e3a0ac412f50f1911a005c00a801912ad43b638e90ed0e4543be0168236a1db19bc157825e87a722341e98826866722344338332a1d7079436a86a6921f0dc448750e98a22114426150e7803e12f413050e5911a12e403385d5020a169a871c0e3068543860e08ec0a1bf0bf417d897aa1bb1e7442750b582c242d23eac6490faa191a86dc5b913f143662c08afca1af0d4457c50d590ea407a869c8f3113134ce2cc859302a234ca868c78d108d0386070807e9efb059c05c45098a123df2867c9e50a5543361ed82e70659432e06a86449b93202c6e450c98cba2bea863c439161534f6446863d02fa3a5c3f240ff83f234f2053c0a701fd33fe2318cfea18b081435c50c398d224cc41d88370b260a8c27f8d4ca18308141b3833a99ff1b1c67f50bf95f60b9c57c50bd89c61312542ca85103542ee59981b315c134e669c8adea17316b42d28137022942de03085f4a16b02cc08a50b3911a212c84e8846a1632cb40628ac4a15f223400a805e92cb194c4b248d391a62d5c2dc8b66a15b2fcc2d685a5026e13b42fa50ab83f20cea854c1692101429e20290a0a14b1894851c797108d42863cc8848a13f223400b8019002a26ca84ec1671845420615a8f7ea04b03942b34f7f911a3dfa7edc88d0c4e3b6400b8015151a010c020834294630b9c518402f860200ba02bc21100ad008e4198022800b0c0400244af8cda12ba6a5c2f91a951e86446813300cd1e7e3cf80890f4100be108802e92eb1b644ba40579066015a7d8c8131f6106c601481b098af1b4c62b40238602008a7eac80f1fa93f464078fd0800b20cc0024f1f80763c7a755c8131d5512be257902493fb0d544fe408f811e3f6a53cc44f14f13d565118f5498c3203c6304a4b901e292a75cc51b1d713b2e3748ecaa0b7203c84049bf8d9226fa7fbc78b1fed161e04985868b0720442c1458d807a163275fc66b1d7d3a664098e989c3f204c70f50198cde40627bcc7911ef12f061b28bc0919b10ec46648e385ea))) (q (ReplayFast.packedGroup 6 0x48728ebd20d0b4d1ece4c782b70f6637e28eacb8b17562ea48fa8b94a06b47544f3903523c620ea81acb3f175a203c81a51d580f232f433d87fd21db2c741a88acea06b2e3c91191d70cf529a65f991d51bf229a42d28eb90a3640d403290ec94d32fcc53485aa9dbf01948794df9856e3b7c876498fa362263c6fc923308e249368c681131309491e04189890af618243da5233a362263c3468df9248e48cc9229031130a006430d922797ee489c2d2524781120abc1548bfb206216ac0408387021611bc91d523f802a144c81851bfa06226126fcd1bf246648546fc522d9756488c3fe51ef97221dac5cd4da3a2660bcc6d1443f85da0d7c21f83169bf348fc4c7868d245a37e437b86fb23de48cc204808917f60db49258411199948ae40f921f8b822d728f7d231174147668de92429bf348fc916898f23620f5c91585f71bf23ad43608b09174220ec4f38cbd173a487c3fe4df9a362263c91f922d245648cc20482b3056e491c8ec82a905661c1c0168df8a3b348fc919922d081202245fd898f0d1a0f5c36091ef24960d1475a91d8a4970c7c8e885aaa48f1a0435f8563196e392a915c681245548b691991b1248e48b2924c7a52131491e1f8921ca46f48dc59e524589c2113423a524396762eac0118b0ca47f263c8d883f70d0248fa920d133063948fe919922b0c42480291ecb3b161a0b841bf523b851a019a91ccb3d175a48de0118b0ea3b317dc5ce87fd23b2270291acbfb0b4948ce0438bfb23a948c65848023166d48be32e8b3e98a7314c505522d931e1a048d8922b8ff2169c2d280b7244d48a630d9182931f263c8d8918d02260e443fc844f1d61489e5fd844d01054896176831aa17742ec57d522396520d2c588522186be283290fc34b1641480e1f89202a43b186c87a521b90e2313a90cc5670aca42bc071848b0089485e59c8d9b161548562ad91d12319484e8e889f2a42348342d4520f89ce0b6a4c7c98f231a058c906d1d10ab5482e0ea828ca4131bd46c6498fa362263c5f991d5240616924c7c98f17e646c42d581130722020422787f8a3e31ff45ce498fa3e2263a903c2ed1a05263e5f991d5240e263c534520797e616aa902c571166129a600c801514d211ea901c61b240300648ffc015130947f67cd882ea3f704d485a51f99742204c59b51f1810a2fcc8f885aaa3a302bc8e84eb59d6a2e7a8d4cd95174220ec4f389e500f2323c5cf8e37235147de71b881ca3eb10e45d151f396c615c45c051f188f211f400e8a68a3df0aa415b91330822472e27387e4a363472c8d891d323db0fac00b51eb8fca139c23b51e585f646ba8e5d1b123a6472c00b51d382d6058c2d351cba39619bc8f051cb810a474c00d91cb2319474e8d8801f23a64794332868d23d6005c088816b0b522fec25c8474a3d70bec15991e984ae06928f3c4010806005a8f2c01f08f1477671b8b9ea36746cc8ee51e39cae204c59e51e1856e0abc38f51df95ee2eac588835515ee2e645d58fa5165147768dd8bac945b31a45168ba0a3b721d43f251d998d220ec8cad19516c9475e4c5899118d2272441d87fd1755474e00f847500c613848e991d582d6058c2d451d3803604542d551d1826604528e7c6fb2391473632e8b3ca3970454099855a99df0b84677507b874e41ea8e4c65d166d471e63c882ea38b44cc8e1c35f062d47067a58b80a35319dc40d91a916b146fe4178411104d46f677287fca377202c5cf51b9882e104c3f251b786de414a8dacb9b174246d45164923971a29dc55b8b9715ea2c9c58782df1245083610681a49b2b36545c351b593ce469603c91a4a367202c5d051b193fe263c28885a30ac946be33587f8a35b19f45c351ab877620ba8d4c5c116ed469e3329092a34b19dc5c34f879f0e1dac2f3896ca3470bbc7eb51a189a625ca8cfc10b027e0e72793cf2712c1467603384b91d75466e0b38161073d46662ed855aa32f018c03283d498cf1b1482e8c670ff946562b886091705464e0e6836b063d40f632f85690ace145c81e5173802e45ca222c8750889464627384ed0c9d463e16683f1086546364ff8bfb0b55462e2ec8eaf104e1d1464d8135027e456e4ff85ab17f6157a8a4c791109d451e3fc82f105e60112886c7f706353f6e17982f123093c1e0e4831e8d7b1afc35e865f0e113b6632f86ef0d713b5e07c8f0690830acc103483f85f20bdc758405f9082189c312805f108620fc76b8fdb0fee426276bc6270c4a3b5c1028ed90fee0bdc8c286be9db308141a1914f0ac63afa76bc2f9002a0814871405f90821894313805f01c60be400a84052219017e42086250c4e3b64424840522b6017c76b90989db32104313879d0f223b648ad89849083451c420918aa28f006c8b79147080a101c8ae5147a2de0be442786b521c52106420884f229235fc8c2856c90831014203884122b645748c680830cd2451c19c86bea31b017c8ac518b9096211c2039149184615aa62ac2f700fd0f3e62a882b079e326a8c4c55d1b0a034a31cc6390ab1461e1668236a28f00642459146a30b123c022514981ca45228c1c0191309453e798834321c645248a7917d008114f62bc853c9e63101c7985181a1021aea5dcc65f177145fe07283f3068545ae24883f307e245aa8bec48f0d7d45ee1f48398a2f30354327517781c6) (q (ReplayFast.packedGroup 6 0x378e6f190bea4c70cf419d804103fe42ba92dc3db162d484e0b291d0870f3f3c914838708f2182c5fd860f242616aa928c61b0c3e15a46a590af18523ac2914ce531739480e595857b1661475e59e83db164d459e59083db166d3f3e429847709da16926ccc1b3161d10fe00a8114870f173c29c42658b4a475c0438bfa84a71b041eb843f09da094c8b39263089a112c227920324b6099434684710dee1bb4914879f1b3201841c380191a8a0edc2fa91b30c1616b428e83930a3e0a3415d8ba123de20e44f48ddb0f822e6a1c3c5af07ae4a741d08387078616b48d985f7173e3f3c40f4d9980ce042c2d683eb2361099612992632406496c227844b089a007c8b3843f0b5e115c36092510bb209948ee922923664a9c00c8d991be248243fc851b25414a9e8d991dd0d820adc15986bf1b314a3e1b6831884cb10fc928911304a6459c931844f2406496c22592950dfa0aa43fc928b04c948a6914928ea54b005c4c252a385f6261294ac565252a15a2950c3910b594a2e177928aa53f1bdc23b5167a4c6459c2388253240649d294ec2af05520a3293dc57915a5459e931844f0896459c93d86fea407113c226872523c22ef41c985ad02d6480a93dd27b0ac948a620086210031459e931844f089a094c21f925122264a649319251087e444c2ab844b089a007c00e825309da115c360925b22ce1c1416a9228a51f16b41c887f8a453444c1db83e907d6173c5ce8d95251e48a42d68393051a069c5c38b090cf626444e487fd06962c542bd8b1aa5372c741a58b04a2cf10fc129926324b6113c00f84ed0de637c41f5820722cd4a6612a8724a52f1be423b52958c3642ba931c25324c61a04949525b82d6496a949c7f925230bf417d8eb0a3bf2ca458882df23bd4a3e88983b705de496413e839d0b3e4a3634e856aa5170bec0ea525f8c3a159292cc2ef24b1488612889849d73478412a871f0e4a12fc3d34df982ce42ba4cccb9d0f672dec2b88b5c870b30041e18eae84cb0e3c1c2828c84a710fc2768df90d021a3413291e10f663ae491082190aae444c1298e150811094e37d86f723c226646f987f904a6360492f82f912ae008c5444eb9803e0cd475c816b003121162ce871d0a361e9a3d9c2651bf21a0421f87b30b3a211438e5289967622545865287862e0c7c1798096a50b0d3c7d252538ff239b4179807e8f6709946fc868123c210fc3fc83351a16444c2b38167016a094c0204335803a13043d942659bf21a0413283350896494a941c8671a49494e0b59252a50315f45644e078cba381a1bbc377170549fe1b6831ea4fb1754033527b82d6186c66b8019056e1afa19ac2651bf21a0491086ed02d6186c3fc8493066a15a2910c43f08364882932c61b002d099621f926504c949e63b486bea4ef2254584527581322e72205c14102860c72132cdf90d1a10fc91085cf0aae099420d840b239d49c62498564a4d3021c934525d86c2489220dc5cf1c95099621f92210bb637e4340925b04ca49c42b24411a266464a132c43f222637e434686810ff20fdc92e8cdb0836104414681a104c949ce15b8846a4e340ac3fc8df50b594886685843e8817102c91082f11309471617691c4a4df0694040526d965a2d940118afea4430bcc20552038a3600624cccfed2069094e12980170cde26628d2c2ed244140d60b3816300fe0be405c48d19b1632f43fe8b3b15e62e544688b249bf340d421f84ed141249b40b5859d0c3637e48578568a06b40d4936816b087e4944889855709da282430d8cd70ad242bc15b91a507e2480a933d1330631480e504902d08ee1afc3fc801d003e1c0c17f8371039244cc18f51a5a4da186c0b5843f09da282492890350ad242bc15b85cf241e49bc8895035a4da17dc933843f24a2176475a85af07ae40d48ee91a5173d40d6360845707ae499c21f92510bb249b42fb85cf09da05ac30d8cd722ce2e746ca920f222611dc382801f0032480c15b82af01e2104489a81a7039240d28b3ca090ad2459c81686be9b3336645cf526f90e203c2936c43f09da49ae5048564a4d3022420452678c3a499a8ffc019002e47fa933c43f24c6499600e844d0f65498e21f926189da11da92fc2f705f2020a4c7d1dd131d497692d8bfb002a1eca92dc08702c62fec2d6525590ce313a929c5690ff20cd619a8536a4a310fc276847ca363186c00c51a590363f3e7e78ba08f671ecc2d644158c9a10544024d999b2a206c8d289d89823270c4c7cc8f10362e7a3d9c13702c6045221fd1b1131e10fc929868123c21ecc23891d31822366491f8083130648cc37b86ed0f4e1c7c1c78cf6982336644228c110e3d36662d3839119ed1ece928816b087e263c929868123c248fc92a91b1248a1ecc28d8019130636649195259a02a0c72929c43f24a2494c4c791b123a648fc42987b30a36495e00c8eb0a4ab18749285253887e263c15b88530f65494621f898f2362493e82091f597ee3b7e02080450ad51ece39183930b5510fe3d98edf08e246c48e9898f0d024784346847323ae3ae400a898321e247d42048987087e2a2491986fb012a0012919c015248d47d676f91d30c3a475a6ccc6f71b313b7e4c787b30d0247848d88edf02d6487276fc98f0f661a048d8904114d3491476f84748f6746c44c78a6923a6475c3d991b123a6) (ReplayFast.packedGroup 6 0x28b60878478870f2e7c5cd91f7145a274a087c10f0df61bb437b8681070e483c6ec85cf228e3604954922ea577378c59e8b97174a2bd45878b2723ae07943b5852b068e363a954cde31cf24a9e0118b0b160e2b745608af903ca1dac1a683db1b1e14aa929c76b0d51360637b86fb1b0137669078473021e1bec37686f70d020e1c6ec82651b02156c769849325ea440c2b45235a17e46345fd808723a137669078473021e1a341b691331bb1489624985689b8b4b4c7698dc4870f043c1c386ed10a611dc9128478a0f71cac83d523390a611dc912c4ed1b0548560cb87f883330bb41b192250ff20664506520f8d02342c922868d0432018c8fd87f8a40b48145ad520d974a17045be5205a5aa2e5a901c097063947ee2d58fdd1be92fa642c8be8a3b349b432e9204a28f3f2c3fc5121a05615926eccfcb062d043e087841b1a150e1e129925f1c721464249410f870e043c4178dd90d0249142d58fdd25c943c641f87f89bb311cc63c411597222cdc57792a91641043e08a810f1bb1426e2b38fc38a2e124a7b5d1ef1d6a270463492ba9d8b00345d54dd9a42a49d26d1c52b16412f7e1ab8ad2951b2ce40118b0a816702cc0204a698cba2cc208ac10f0229093e0b4824e8c7b05842b6424f82c216a211ad2cb106d04560438bfb1fb9043e91a83870d1a1a04129810f0dd61be408a84731da608d45348a8d0e3e3e0412785a70c7a483c7698a8d17be1c7a31ec8750c792a363c29121151a005c84d90f122e63f0c954898894d30e1c340810f0dd63b4c24992f302c215a211ac3870d0204547698473246a043c37c868d04a608d46d191c50cba29a48788f81099602026d1ced310ea4714534871f1f02093c2d3863da5a203c413f82d70c7a10c2534c7690f0a448400b90f122e6427c7e18a891312203c1708355074e00bc7b589e7107128c600a8957a466260a127d2e11d8a093c21f4235870e1a0462a87f8822b0e1c0878681248a29a438e87250f063f7412c410fa46a0e1c3468681021e045472292c708e608d43fc86c10dde39144ab91d9248627047728c6917ba28c4953909894631e543568a8d21e228c48b949579b4639b48a191471d7e255c4c48959136a1da41a78dd90a5508d61c38681246a04543778e45258e11cc11a9253240508d672280d525d1045691a91fb070e1a041298707022a11cc97a92ef10ee483411a52f1826237d2906d20d0b4e156c09c815e846b3c7411a8430a5df4bd49068c9e9da712fc76952df85920a32954c2e7069e4aa275bc25924dd043e75b810ea4a301040218f5e9d6f48d41c386810dde35e46c0410fa46a0e1c3408253022a11cc0874331897e3ada087c55b217e12fc815810f0b4e15a492883312541043e08791d0a57b0bb41b08316a3f748d41c386810d824bc48fd86ef1c8a4af496384732266480e32e920324854b1e9228fdd25bd4af672292c708e644cc06a91d92486270463492ef0b4e17dc95e855aa5df391409a83d504fe1c7c3ca92e9087d4b1e23a92df09ce4ba28fdd1fb1c954af66f183a1017604fc1ea827f0e3e1da495e92c724454af695e811d162147ee977849323f50456922847514d21c7439292d300c6006c08a80870f4d47ee30485a723f615aa97ac087021e4bce30f85a6a5e348d41c3868104a64bc43778d8122660bb41af84e106761abc38e4d819b021fe2978c3870d02094c38387f925d70bdc9754d819b020bdc17c8957004625ea977c4bf0c161692937c71f210249bc3d352e98c1e39c2972c1351bea1fe2971c5a70b5618845fd52db86fa053c08042738f8209cc3dc4885870222141bf52af901e4aba91ad2db0c46169c129923502c245240438c638926318a91ac623010e48d2953d2a70ab54b6e97292db25c60e1c239868104a61fe430e92e8a5db314450152eb9be60be41b28a6ca5d32f5c2d3884f2292474405b90810f321c1c00b90af08223d7c17f52e78c3a212a972d2e30f02094c71c52e3a42a4b6a751c1351d453e4609f8f90a5c30184084808104bd4b7e9228a6925a6005a96ecc2708614b6e30e92450b494b661738b249d7f426475f8a64823b04743fe52d78c121692755ceab166d4b562e08b78822b045412c851b0b514a9e96984b91f021c7c12792a6a5a71c741588724a5a34a9c2ad52cf86960d5c56152cd966614ac58e52cba5921dac5918e9916714b2659a8e99163d4b1e8f188369e4f005479352bda3c636b2793d09f2136005c793917288f7005484f909b002e2584010872b22290e1e1c392bd08f61bfa962c1bd0349043e04287a7021d4b0e04287a6a5832ce444a8b0aa57f093c38f4c5585f231525f9c72b20b511ee722866708f6214c23b8fcf0e3a43ec031879502ca10fa23dc6671c8a14e423d8bf300ca1c947ee825921e54af6930826508f14aee8b38838a573072418b52b7963a10e459152b5a0b62c0a959c2f1235d0996132918d2426156a958c51517f54abe1d38380a55b15a4955c0ad1d612f7e2ad90bf097e3e04953824f04f609f400a9173213643c48ed8959131219748e289b51d9e2f7a954c3db1f493e0633782590e3d0e1e9308387252e138423c8d83a17e156a087c105021e3e0403343879b060e1a953c06704be033404052a18ad21fe4071866f008142fe2d292130b55360e42987050efe360a7c0cf8100fd)))) (q (q (ReplayFast.packedGroup 6 0xd47ad85ab021640c437b8a9508f108366f8820c83e7068c087825303e6489c98c82fb224507ce7ad8fdd237e0bec99041a3806a043c12981f303462fdc2d285a7225e4c3c60b8111071a0a1c605884f0e2a1fe2605c4e1253e12fc0878c0b0cde4bf475b4c0b89c24a7c25f808118161c7c3409042834707cc08782531262068c1e283c300ce1384615d0311d61068e129810f1262068c0f9861d04a6043c4988dfb1c9a40c461590438cce4b1a726c8531bf7094c0878931006a1a043768ed31f0e33da0d1c1f3006a043c37b885308f216ac1c687230f021f1c4f681a283e7043c1298e41105e07cc8fa4c0b8f4e1bb442941f38c3a07ca4dac3950e4907ce0f98253021e39044da8853206216ac963866710ff21fc39249b583e6094c0878e41006a1a043768dc50b460e6423dc2fd1d6107ce129810f1c8200d441781a310ae302a0d1c0350dee043c429903112c21bf44ac86f112da115c652897b03663f044c988f1131631a44d98083010201040218fcf0bee3f7494f806500c6094c36089871016410c41b87f70ed20d0c4da81e5068e21c411082bb23d500d6980847b0dfe094c08781a303e624c42fb8ca50d8200d4726929709c240c42d5898912f60e3498887230ed21e043e38987104e36b440589b2926340642d189ee8e2f3e244da408b8fee168c6fd403588f607cc2fb81a32602043c652825308ae1b047208e4d252e018c03284c909c2139c8188fdd105e26244bd8043008202044b689831366258404193110ca61ff44e189c913822634647899b18d22f7433b873720861fdc1a18397136a1c5c01a861d130d00d616f86531262022c01a880b00ba36940aa88a511320b6474491db1349410e972919d22e61da48214e4185f63902726d3010e0a11ee0f981a32602329408782530d821a043468ed308f61be47268c2b09c2449c30e87019856168c4f78ed30bee3e1c1cf825504b6019c09f90510e0248fa828c98912f625b4010898713664c443b592e89f0f0bf41c4808120a139367d78f870c3a304e2fb92210b460e6417e90df131200844c389b326224c1223dc68d0d0207cc0d1810f194a094c360847b1f5e304c7268f8785f6097472881a49c9b18742fb8e4d0b460e641cd82fd04b601fc92389829c9b40c47ee871d223e26244bd898713661da49844c13834611ec7d786811da607cc2fb9301021e329412986c10c3a48842d189ef1f0d11ee34081f30346043c65282530d82304c23d8c2b09c2168c92289ef224e17dc7268f7185fa0bd41c48989130e26cc772871f10164bca726cc2b0b460e7c12a8f7100cd30ae2d5838d0e4911ee3408ed3021e1e04311847b0e3e3e040408c2b19ed304e980870693df0bec726470182d202e223dc62305fa044c6e9923e83e7068c980810f194a094c22b8bf70b4a169c897930f09c212fc088825503e62824380929713de0e5c17d90df131202044b68021262211ea4f7c25502222fdc60b828724be49bc33792c688f711ec6098bba8e0307cc0d1810f225e095498082530e020edc1cb8cc925161f2c14641f3821e068c897825517ee094c0f9839705f63b7a0f9c1a3021e305c67b41a3a6364c5c97c810f04a64c947ad85ab1fba068c98e8479105e27bc1c687c70fb649940f982b88347043c9928f5b1fba4c5c17d825326424c6c0d192e32366043c9928f5b0b56042c7ee85f7262e094c360838d05b22e845ce92d70c36005c0f982b90ed21f1c6d6834502fe10ca0d1d2e3194a043c9928f5b1fba4c6c98b82fb04a61b0499383971ca2273c0d191e8a64f3d6c2d5838d174246cc7ee82fb0bee006c3fc819f0c36005c16882b90ed22e7441b89e7197a46f46d6834524c54c9697c8fcea64707d419d823303494c861cb825724c94c7e8f78836a5c74c5c97c810f04a64b8c088931b263a214c5ea80170f1e095c0f982cf05714c7697c93010e094c6e97c93010dfd1ece5ce92d70f6547a630d91e8a63316942d384e10216019a98bd24d021d4c567ad91bea6230104021834506960d044da5301821e094c9808e451e9e4c4417d825d002e4c4e088839ea6234c04333810f26163ac2987c10f225e4c361e1882e9f0f3e1c985c2fd0ff13e1e4c4897b0042261c4ac89b31f0e4c26405930786aa36b2982cf8725d14c0e5ce8b8716122bbc59081b31f114c06087918d022647944c252ff8a2e146c35f52fd8cd647a41008016a5f3043c34092f923194bee12881a4a5f3044c95187f8a5ab0bec8d652d1a3de371a906c22d057136666cc8af4a35b0204041807f249143ee9068b5e9c9b09741cf4ca5821e094c17792d5194a13b42ab9113202a393492c4ca5821e4b54177855b019e32943fc91af0cce2612652d2d50ab6033c08791ad25a20bbc129885308ee3f3c87d861b0926329434e8568a5ef1a043fc52f38ed236b2977c47324b146b67258253021e4b542ad91ad10a64b5a8d6c0cf01a20bbc239901500ce46b41cb52d5a5aa11e2652cca506c6093c93151e9a3d2005a974c80b1b594b963c0919ca5ab043c968c6811b7148ce80c808324431c7496987a6a35b09549104d7d93ce279403c8c8f235a069c6be8316945b214c6c1410f945a043c91952c78102020c03f8f26a55310e45994dd9a4623762907c205067537665c78b3f175a2e9c57b8b1120f62ca26c0d2ab1d01) (q (ReplayFast.packedGroup 6 0x4c4f78f71073d25662fb8017213e0054544880b260e2562831cf870df200d48318dbb223d43060b390c0a23f19848218a151f761a5c0888661139e2f9c392911f097244bc4e7911f03a2019c17d81430739447e14381c5073a0bf44c44fbb802a3eea831cf870cc200d48318697039e44bc86fd11320a208ba860c1410171418e8318f86a16f414489750638cc21be401a8a5320862f9c9384a158f0a2852828c5d124f93cf600c90af1e79410e25f87830e39302e1f58c0aa00b0eb440f4f87973a3e1c1324ffd939a444a7cdc8a511fa0b0a7c3d2751d5300d4723c5cf0ab1381e0d482e303be228a6ecc4bb010535f603290b69a43198c3328984952b37041ce82af04c123be1a382df03ca23ba23ac2870735057e33186650081043e00c81110b5900d601a84ed021e28240af8564821f1a0423a84712526043a23ac15f006a13b454a847484a7094c01a84ed08fa1a34340825302be00d42768219152b112c2b24999a3de2e82417cae503ca2c5a20dc37308590b2694c82550b4212fc16389cd1f0e0e6a129c03502be13b4129926a84cb2d2c2bd8b7a84a700d4889815f0d0211c408791212532099417e92f683e709fc392415f82be187c30d861d0c1207cc20d80350b3a13b4129847d08ea1a0434686ed003248844c785f50282050c164927f239d0b260a1813d1f4e0a94491415f806a176488985db03e6187c30e86090836167c2ce84ed0b5e094c4cc8a0908ee40b47548569003a4b4c41786f50416418c3ff838b05922e840af91332461057e0af842a905f2e848d985f7105d266601a91130c3607cc2cf82530dda4bdc2388cc1021e3aa416382fd0101263e4338d209263381c936492388621ffc215482fa63e263c4f2441b83e600d42cf859d09da16bc12984570d821bdc37e86f1253e2824816847d222617642e7841b0c3e4a543fc92d3105e37448e4482fa3660dd46f8824d05de248c1cd83a1170e207c58489d915de2c841a381b31ff9106e42b8a9484170ac415686be83e7106c10581f28a732d242ba8b5a8837106c01a438ba2520e6a105c20b089e00d42ce92d31d6d082e01a8253021e082c27684750b3e444c16389cd05fa2612163c2fb04a20e7a132d2a325ed082e01a8253021e24c423d859f073e4bdc12a91130a7100d601a801d089a113c132820b0b49099641785ab1fba1fe41c58f9a8417187416389990bee00d4226844f0346082c1298eb7010a0994304900508ae1b0423e806323f635f437a8e471d6a2e848b391a89afb1b043818eb517422e7c8ee90c11bb20db46be8eaaa00b1134346846f239e0db4899924a9d6f186c30f80189d53187c94a4e4786d242aa165c439170d0b1e30e8609006a11342d5810b1fba26642fb844f0346082c22b86c123660b1c8d882cb23ba3aa437a8e469d530b2c8ee844f08ae1b043fc82ef17422e7c5c383871322276c4fc8e75a43e2dea163c035089a16ac0858fdd133217dc22781a30416094c16391b09c8f36548da4ca5970e0e1e7238b08858f113c225847108da019c73a86f5058e1e7c65283a1070d39d612687030ff20e2c945828d1c9b0aac75b4e479ede2bba61ec397054a10b2165c68d08de44a4165806698170b442184a958c42188c424878f003126661058035089a3f74225801d10e2418c2b4432f968e2d64131c577159d082e01a844d04161692106c2d906ca10aa105c035089a0074106820b0b563f748fe422f9c9a39d2105c61d04a600d4106844d089e068c2d5801d1d52082c031826508f9082e00f801d089a16ac754806104c604c47ee8f9b089e112c105822f0dde16ac098806125ae21dc2188c3d22821afa117c79f0e0e186c00c82cd085608bc15c420b803e007422685ab1d52018413181311fba3e6c30d80190df21bac168843108561f1c15c820b065e4bda3d9caff03662b92106c035089a113c0d18a95006a11342d5810b041a4014417420d8c3a00d4226844f034616ac7ee820d0f6611b4894810b08da019c4cc870904a60b4c605860b00320b2c1198e470859302e43b92dc93331a34237806723621f6e1db82cb849a4b7a106c035089a113c0d18fdd0b560834165838b0ff10b2e16586f30dd61f6c085844f1b722a5400f81d500ce266414642cb8216302c1654f5b83f20ae2726c571177d0b2e3ed87c704a60b2c30d8019194a2a540334ca5849a483414642cb85961c124ccc24d236111e60d98af285971a34237861b00ce00641269134841b00d4226844f034616ac0858fdd04a62664379820d05de0ed4227839705960a9423c42cb803e3294130420d933200d42268fdd0d8216ac085844f03460834379825305960e842278df126050b2e00f81d5089e112c165806709ce37c4726878b0fca3ade15386be9c9b007c00c8dfb840e4bfa165c44f194a0b2c23c828c994b006438a827b072e0bd483e92fe952b2a545ce49998c1200d422685ab1fba113c0d1899918172e748948a9588da02624ccc20d0e0a094c30d8019059e4b7238ac50d0a361f9223cc24d0562472c033420d88e207ce304899883473f7476992d3003100d601a810f034607cc23c85a50b4e489c98c8c1717f60e348d7828701123f3c34086fb041911e601a810f1a8a187408781f303463d6c2d5838b07424c548d785f708f24bdc1c3d1b3070d11e60d1810f194a) (ReplayFast.packedGroup 6 0x162448f872909f2417c4be491f8d820d2c3fe89c31996198420d89590d2e069c6c98ac491a3106c04e91e324621b044ac88d1166e247c4c38b0f06ae2b624c3c41b013a478c4ac8b3712ae17dc304931f045e27942ac8c8f0b5e49da4abc5650ace40ac72585a50b5a175485a491fa3de1b043fe89c118d220e41eb89c31996323c6d685f712b22c245cf889520b630ec2d78729034e1a5c690907320711a7e3e391130d3d234659b80cb23de27046348da281971ff4468857b0aea032c2ac85cf16060d2c58d48d195fa0d2c58a40cb95fe0d2c58b409d8836256436086f912ae198439e809d167e2bdc5a988d10d2e069c0e781c721e612e426080672286261c08480cb017237cc06b8bab17322ca417381e5069e33140238ada91a32eb459f86f90e7a19844ac8b1105c20e9c34b8bab15ee2c441aa86c1034e384a04ec9570e7a198437c841b12b21b0404e8697034e073c0e390f30972130403388d115e62d3c59d898905e6042406580b91be6035c5ca8b2505ce079456b8047069a3312468c959013a255c39e86610d2e073c20d81c70df237cc3608ecf034e247c60988d09513034454448d1a1e612e403384c123c623444f3883910761da42fb871f25c2437c2d34c1387b6304658a85811585247e5958b3515c22c4c60881e50ffa27244488225008e2b1204ec41b23c6255c39e86f912b202745d48b3b0cba2c3459d82e1074e2bcc330802f06fa242456b8353018e0c245b080bb1a550df648f89e706fa20e41218de4813b106c4ab873d0cc2410c37c89590d82027252bc3a705c20df204ec0fd013a478c33089850cba18246098a570ed21c74260902b22de15b40728f810081304e56e8abf074e0b841ab811d0af202ec4f98ae494af2f943fe89c118d220e40178a5715f92f961aa83591581295e0178581158126165958581158909160f18244813b478c8de89c118d2261404e8b34930b19844c288390a562b7c0178af8813b378c77291bd1386332c97689c117ba27244cd866114a22a3c5708afb162607947d2832b07c202744c2c76914ad02766d686a5114e1aa42c6865910fa02745f2830a92af2e844ab841b0df226146094c6f8f42169a4c2cdf30cc619944c280e32079304e08a8b9c98232b841a78b1292b31a2412949578d82106c37c8ba1173e2e7458489571ff21ff24abceb50b12270c4e08c8f199624746348b370cba225482d862b09b62bbc1d382e1005e3c241aa8d73107632ec6288f2f155629ac6454553a25226ca20dc2c912b228943a487470836042c39486c112ae2e545d18bab17522d3c3b58553225244bc2d58713097e0e2c00983eb1f75154e2d7905113f22dfc4ed85290aa5255e085912921be44bc2d58713097e13041c5839d12da004c1f582fb12ad2f56587834b164d28c61db8281072d25665ce82c90d1202642ac85cf04c9106e16487290d821cf437c87530ea21d7c3e887d3021644a44ac89b308360bbc5e98a951d360fac93249b385ea45ea20dd1290216106c0b583eb24ea444c2d589ff003213124acd1290216169c8d985af027a10d41a28c1123e11f1e88985a68c7337645ea43858c424342198c391097616b2164c035066218e4330869712b20e143808f87059230047d783c500ce12e48189232859319841438eb905923eba380c6610df21f1c4e7871e870b0e144134639973a0cc431c8701235518e64d98331006a174c4138d2117ee18e493a49b3866200d434b89b3039630048d549b38e0e349c198496d85fa40ea4accc6f039e3002380c5d9045d0cc601a86c112b228c43308c13136625b47c3898705fa044c78e8331244212e438091e102d645ca4d9c9b30662488425c85a30982262417e8f710e031c0480a83989ee347840b58fba9827198417d901904ba3dc425c84bf0e3e071403387a7021647844f749b39f0e3c744c4496d946236ec518866112b21b044b6833124421674260870123c205ac91f801712ad1c0619892210982168c2ce84b913de1c04609496d9462256401a86c11f2e27244b6899b0fd643dc4058b970ed61a940ed86611f0e3c7491989b3097212fc17d825d20c606927cbc9590d8228c433080351f0e3c747cb8edf038237c48de496d806a25645188f97138231a43308f871e3a48cc4b684b9097e0974831c1c50e3e44bc03387a723c23e9a78ec2fd0226294c5fb85ad1d72478425c84bf00ce430400a496d806a3e1c0418081246625b401087a709721dac38f883904aa273c1eb912f00ce41441198143027a3c727c3c4c108aa1c7428c92209ee3406412e81a5097e1c7c15a87a69a0f341c41c4a89a226157a518c0351462198c3328a89173a3dc481e92ab0ab92a266908113224216b2518ca31006a3e1c5ce8a890d2e070486f8bf70b4e16940858067096a3b7a7c3cb9d1ee2156434b81cb22253dc6304822e92f7169c2d2810b096a019a38bc97b24a21c5a544c1cb0d2d294e0898bf7139a0e642d6911320a2050c27185f49463256438344298c8a10a43234959806a1be47c389591b7619848218a1522e6044452989ef1461294e1eb83fd23bd25667c38661142a410c83189590c3e3eea518c69708eb273c23a81d092b3418c7c386610df200d436089590d2e071c30f8661142a410c00c8a3092b3198450a904314a617dc5f3871f0e4a1da42d1895902d6))) (q (ReplayFast.packedGroup 6 0x3bde4098ef6a0f30dac1e585d91802177c0e4928684a7094c5af507593a23482839cb7d0afe2b52831c43916f935561a58d5484a715e456a409d84a6027437f5059827204ec18c505596be10e45b1504f8142032281ecbab20772d4c81cc58115b5094612881c3226940c617d92faa0332d942ba8b52a02315d45b24fb385f60e727d2c2af073134f616887851a7935be2ec8d4920b2209c6638d6f026a456a3dac0190f6937b64c68ccb1bda25527cbc36b039208da6bdcd7b26153e061b289e391a2352c928426596620b84581425384a62e741298099013a278c13248d185ee41d2129ce4b04a623424f1c5cf25ae214c72342539c96045404e85cf0ab2094c42989e31d2d3df617a83e922521d6208ac1151f653dc60d68884989b0ea46264f6b85b20dac43a913308593d962e2873513f13cde82e829f107137363a18dcc9e3b0ef40e482ef062d0ea639b83a91cc53c4e2a788989dab007c33691629d7321d46404eb595fa3abe2ba8afe9cff19b426089d09c2712e480c4de7897205040334de5969215ec5bc4a5385fa294c7be80149bb319b42609043142a043a6e6c3bd05aa09540e4828c8293052431a4da382260bf45298ca3073e187c12d80149b2f19bc17d8ed49aa3052c31a4d2b85fa294a692c2ed06be0cea690d113225d32be068855a993f15fc56244f789ee1a8a626cc611e2129b64ad852c94b71e1416883eb1a7a10c2508d01505de1d661cc839702161d62449c81311250a561508d73052a0a7c11049d78cda275a4c3c1e30eee417248fc4db0ced1d6612a80668e9f323c4c68735222a135c4fc46a7807a00ec3534717875e413a380c6c108ae365c12945cb84fa41e229ec5010886122220dd0510c890b263ba8f12822b14f473f40cba2da0cf204ec0cb013a2564692886d083619843a282c90d2e0454380922e822b172c38b40cb813a2564065841b0cc21d1434b81150e022cec1e6874f0cb904564ac809d08361d14330869701960454380c1c1039643cc60084b9238d04564ac809d08361d143308697022a032c380874f87961c5e0e78c011f5d1c061e687450cc2273c39284b9238e17648ec45cb850e1d1433081c7142212e4879441b973a02744ac8d2510da18b411743c59bb60df65cd8b7b1e6e1ee2175cb390a562c8a065c09d0592326c3ac868b02160f1475780cb202e105c65740cb813a0b2464d85df021604543a2867f0e5225643608df1173a47bc0658b9b16962c24590834b133e14a464f8bce81970bac4f38cbd01950bae6a8931e822b02744ac874f05920bac08a86610d2e073c0e38c0121e63ebc25c8a10822b2e7404e874f05920bac37c8d2102290bae04e82eb0e9e0b2437c895923921d3c33086970e02209c757828718010bae3a785d305d5027620d809d06fa2eac5d0891f06fa2eb420d8b3f12b21b042e58ba10cc21c5c0e6836b0d2e232c3a38a25228610442608141217d1c5e5d58b11244648b438b89c28b97027438345c98b96172444c437d92b2261c6268d2b06fa0bb41b088ca86fb34ac4c38365130e0df45868c4d0cc2106c59d8ba9013a256452d89e5191e416c94487290b5e3e1c6e28ed309724bd47dd91e11852352c536926294b7261c6958c4d0cc20c841be8b95013a2e8c3b5841b23c6256441c883707ae17dc6a58da325d6296c99192509b4719842608f87208236062d68137144934ae4c38c4d0cc20df404e841b1676008c6f98b0c989b0df45ce498786fa2e5404e8ba30ed6106c59d8ba9156628bc8f189590d822c941ed852b13ce27944f48d87191e24746ed8e43130e08445a78c4d039a2e7433086970e5228946e687bb0236149415d8a4b1142240c1b582c111960a3c178802d20a9313659d8ba917462acc5178b9d161a4a24525866120b633bc52b84db0e52048c121871f0e4a228425f88fb0f4e0a3c123498786fa2c945ca809d17461dac360841b167614ac4f38d871b162bcc0f290cd189a1aa21bec37d130e34866f9903d1917198c3328c6f81c63ac2465c1cd0cc2232c34b4a8985da1a5c18d86630cca36024c4c68b0e8e40424c3c37d0836478c04e89590d821c1c0e689870cc23dd434b8a25151226245a8857516c526260e68f750cc21a5c5128a8913121ff4609cc1106a214f456449898e8e1ca44e189c1191e31a44fc85af182626249654c13906e26262fb8c6f0821261e59b89870e521a5c332866323de2c8429589e7197a1ff41a2910d255640f24c3cb9f166e47bc7b587fd068a304429589e5191e398c4fc83a10b5e0c7c2ac90bf045e255e815893a91a318244ab437d86fa234404e841b123f256433089570ff2182417b82f91d6208bc7c38d8514491c5e6658c8f20b6379c61d437d813a1c1c468841b12b21b0448f8de30cc2478c06589c31382323c634837d07ae475c1ed8b23163e2be43b583a720b6225441b87290b5e17dc7c386970b4a169c0d381c1039612e438b810900cd0df64e08c6910723be47b289c3191e32f41d3905b0e520df248fc41b1bc62c4c04e86c108362bec1a587fd1386332c8f18b3516721dac6d685f70e0e23443308959123e2cb44c386971eea1d1c88987c70f42157a4c3c1a703960c2c8898520923f106c59a809d16721dac8f186c115f60d2c3fe89c118d22f740aa8b3d209627246ed89c3191e36b45478a5111a2) (q (ReplayFast.packedGroup 6 0x219c4c783bb212e300441182d3260d057e1f4851d0f3e0bd41b392fd1a9632b46f8815f033e48cc1048e55054e0ab41cf8c27086621c4916479f90ce209484b451d86ce32b407283e91a964bf494090ab11a23dfc92884bb091616b42d2810b22b217d427484ed09e214744eb879f10e20b6437e87e8a63b0b3c0fc823ea50f1bdc9434a69a48a29a27d2cfa50739377e33684c11d6e1e146ef531b88a6159298cd319248a15dc5665319a48a2d12988c0e5215d359e6b3881ea5f30b3c11f4feb85f63faa951c1d725454a061b490ab226149169228b410ae62b1a922c56f2501342e2b2856720564c4243fc66125f21cf49228a1510fe16b42d58eb71a154aa69548b9315da1b9c5a44e3386d238ca85ec5ad217a169a916d22d172144c630d861f002e44c2855c2f507f642aa98bc3c513d14c5628885aca6231a742d6530f850e076260ec28b18394c26277847ca01f0a1c80752338082010c19f4dc58cc2371491985aa9c4f389c94c5307886a0fb47c74d8f9b1e20e2223c447103d44f689e8824a60b12fc2d552338216289282ad05516b530763b3924718391d8e03180610ec52116330874709724b4c9108dc5108a12bc2d6811324654c0e34b80350d25389e2d0839a8d9b1b347135301939a098297ec2f506754bee1b48e66a5f31bdc7fd52f58806212a88fd11f104d46f620191bca33b467417e81131ba546f608889ef010a188c8de92f38982043a8cec79904b6467433692f189821c9a976cd7d248d400643190011ffd4bae41d883707ae1da46cb52b7a56e2c9a82ad05516c94ba674b91daa5cb203c4098bac9de3204c1738ef09ff719847fd52e386de399a686c7e71a1a1f82850c3f721414b566828e98a4eb0fdc93a521d802a006490e527590ae1e3c4244983802a006400b8982a43b005c4db518b90c63352397c72f036a30ca164c6c90591402e525900aa2b3174c93a40e38036038a33fc6810cfd44de17e9158a263187c90e4825904a3512871c53b226d26663d589989f27401c89842f985f2438a1dfc3bf1f2534de8c58d36a55f1e4442c88470c1a199c30b884902d6335c35f9099055e1c9c8f084e521d1430e40890c29f0728a47c1500b901e402a529c11314a538965408e24884f0d7c213527590ce49d266ec6c919b900be419802e81c70be4071467f8cbe19fa8b7c6c322dd208e80388229f3702447cd51598fee4b5261ec3eb18792a561778a949e4f00647935151a15e456289fc14122a12096412913ea21f019488750eb83ca43aa6d2c6c51b492656177899480af0c0402b41e78cb6079a4b0c01912c134f631f8d3c930f1b244c352358aae48d2643c811190d44de40691369b370b846cd519d8f32467276ac6191da93e5e1698f9693331a6c4cc4e078cb6381a8dbc2e1255d0cd619a904099df203c677518f85e246da898c28b2261442e1b2918ea1c313c488550238cca43827c9c2ed2045107620e8f928e73218439c4aad840a2ab275ec66f1d794b8630490b2a37f217c8df41c58cca0712903c35f240d439e04490e6a037155c80d403190da00c296fc15925e13e762268f9ca00f0a2c80352dd8e8a37da0f3c76f03ce1a92965c76d178d4b0e04f8884a57b1fa44d882da884f073495e842704814aa695486d50d9a2bc2954cb4d0d9e2b8a809d013039a4a8e120823d059a083a94bc87310114a2e0e692bca027071c8094ff38cc21cf43488693248a3fca943c6610e7a1a443499245039e071c879527fa48a38c69698f990e49269671889a4a167159c2b288592165418e5c08b7716f2418c5c15055a0aa2d6204bc0af0266025a93ed27d24fe17d293ec4f124f949fe0a1813d086949f627487e8a4ef1b5457540e381c63a0293acc010bbe17741b4898f18f20b4c411843507e605fa937c65d166949ae5a98b6512ea2e0a933c34706a62b0a546ca8d174d49960118b04a45b2e7c9168b86a4c70acc107525f974a1dac5d6525b97121dac5c7524b810e4b0a923c4f10ecd39ae3328e6a95134b345c7467f8d0619fc544487b85da02141f9820910f546a633086971f0e073c0e390f3097e46a46ee8080a3531e9c8d4523fa5562832916cba1087241545a6856f16f938a6714881aa44f2cfc9548b38a3e347c42b3521f96ba2d2c2b78b7aa41b276473151fd803a039a8fad25b165947c62b2902b220b169488285aca3d7072c1464c07980e29827ddc3f707f23eea0e2c75b038a1a5a8f4c1cf0d2d478e28a84c4a3bf073492e491f89ae247a3d1c087010a1e8a76ac8611c05360626090411b023b528ecc7f70d060c5a8d4c6612351232e1b588ca953312fc4e84961802a005c54c8960a39f0dac0df831ea3970dac9334c078972301a8e3c2d30855191e0988646a37f1e3c1fb884ca37b100c695807ea36b138c2d651b1802e460a52bc80f14ad46ae2d3855f02c647428d4c71f1f321a5a800cc010eae400283ac4bf20e909461de8250a0873a5c821512186aa291a7fec59f1ff939d689085a49acf39d45cf443f887e00646b3519d8802365c040517b8b4e47442af41a38cda13040d1516f9336376c3b7905d05261eea8b3d0bf0abd458e601882aa2b73f5c8c651438af22d6a89acafb06ae2b12891c25512d9447e2ee91271051208e600882305a610b2886c2ad0336083a86fc8131dee3c82860c1130105) (ReplayFast.packedGroup 6 0x4a4a2d1cf4f0f2a096c39385a309823074040441ba6020e7a1c9c60900fd0cc615682b10d7101fe534807f0cce0cc46008a68866317742f3407f866229a403f83930de221bc3c485310fce1f7c142841a872736cc1c944eb95aa15dc5a6439394d201fc198839309d6177c376875d006a2f3489b45f583662b8a2efca6900fe49442d6811324d50e4e25f8793153241442d2407f94d201fc3788c3f0661093612a87430e3d01fe6d9833109d629a403f85dd235a17d437a86ed1b7207543ae91dd0d8246cc2ef87f905ea2e7c1268111072a49243d285af0726206a3d2c97b0b4a0a342288e4c849b17748d686f50dda36e40ea84eb0eba16b42d3845120a2389c126929d0735177e19884eb14d236e403f86ed23ba1bd436091b307421fe460b85af0bbd17d603f8a690f4a17748c245df973e207c1c9c9d900f22e1c411838680ff36cc53483930dda0cc4275912f216e01fc2fa85df0f2a25ba2facbf7224600548038f4e8bbf29942608a6087270cc42758a69225e42dc03f8da71a5646049898749098200643ca8a6080ff33fc985807e866329a41989001072619ac33385e702262fdc2ee85ad1afa022425885f48bbb044c2ef8bf6872729a419886f11a260cc42ee8a690de20fb46d3433194d20e4c04483310cd219ac333808302262fdc2d684e31d1e25b66be85f58bea09840a1896c9d1f0e4c1988a690cd619a404181130b5a2fdc27186670112449c4b68e8f1a89294e25f8a529b670bec8d78a6894a71e4c6da4331a12617741c9930b0ff20cc4041439394d20e4c33392a5222e044c2efd1b51b650e4e2ee839307da47b21c9c5dd14d20fb41f58da7249229a437685df0bba294c08983931dbe41049768be694a729a437685df0bba16b42d384e309824bb42fa91e10282294c76f4da7a4fa335c61186b89a1b3e9452945df94d24a0c2ee8a6921264c2c2ef87f91be20e442d68333235a114471382b705661afa2efd3130ff24c1c1c885df0b5a369c22887a48bbb29a42ee86f1200234ac9638d1323ca21c48008d2b14d21bc49689313260e35f479e801905a21e2c68653138086011435d53078b4a169c088927d08a20112968cd2b23021dfc74b8a65021631f25e6c48d17994a962f38a68a4ef219c64c4d2790ce425a2eeca6924ee4b442ee8d2b25da42b49638d271c8a4a92693ca690bba34ac9639277215a4b449768d27254b424c6be91ad230a115427185f51f4e082c1304d279a56349c7a792818032005c76f45dd94d24b442ee8c01892215922eec5dd1802199c9404c018bba30046d992a4a5a32fdc95292c78cd219ac76f52a58ff20bec93552a3960a0b7c58e528796ca2d4c2bb8adaa30334ac6938f4f0032005c0228ebe8f4b1aec35b82b50f493afe8c08ebea507199c88b85dd250336cc2f3511794d22fdc2f34e278f4a4822100c6b90402066c9899116980317748938c010bbe2f6412a8e269b4f2f646d3527d8d76420435b527794d2197c8d387f905fa49ae8c28564a4a3145428886b6a4671ae428c86baa26f44dc3fc5201a3ce4802897c0650ba244ba534ca69245b182404a8d0aa40b35ec56c40819f4a25b417d8080a35307943b58d8e9a3b34745a392771709463e5b18b510aee2b624b7c96f130615dc90e50619016418288fc28903ad431e5998b35167e2ce421c8b3ca10b04e421a4ff38cc2095451287249e4f1c0c4004ddf805a09026eccd690d2213940334dc59016341a6d1c2df210935ee5688ad508722b3a6b4c69505121a426a5cb29256e2c7a693ccff022234ac4f7807e99ff021404392f289d721942e98d69223e449c275864494d3057c30e89b7954e47c24c7c3ef1095057e90f815f131e243c6e88a68931f0ccc4c7924520c526965838b11161e431c582498f82be263c48792870dee3fca4c7c6610ff2057c8f8861f0c363e1c498836d1cda0bcc4c789592352289434583c9063e050485f84c10102495a4c7c15f1f0e24c44bac36d100d21fe03180610ecd211615a8726904b4b444fc48239696118c5ae451d944e29ac5558bec854f287c5318aa317d9057e90f815f0a3a0a9c6ef88251fd6208a412c61f0c36368c1f58014904726944db42a79a963fac15387410aca3764022451d82be147482a88230bee186c30f8feb12e9208e28e815f1fd6209228ec15f19ee469c43f884505fa0a9c30d861f0a3a0fac92b451d82be469c43f884519ee0bf4153861f0c3644a492b825b01020e6c260859f1b890a9e28e8e7482bf057c153879f07da4a0c1998d7b01ce0fac411847f0ada186c75b92a490470ccc5ae8d27131e1ca49418333174247bc5c38b9119fe2d2a153c2a710460ed4697918f121e48b4793882490470a9c1b88823121e3c9c733922ca2b30d246c94f27921e187c30d85f7054e0c8c7f58f8712eb418c79383eb04b6368c963866d09822f9c39387290ed225d45cc8b97240a37224bac9750b8237245d38b8f0ca649aa4bacb8d174a2d44329897490470dc41538e7510463e1c916887105b21bf493e4f8786e2399a79ec087010a044403f810f04c2138c1c54823854e057c1b88e751afa3fac411802d104a1bf49514825a15a39d49768825258e352e6d1811307da0fac6518f3c904b4c6c7c348239fd60a9c64b8cf710e20bf473a88450a3b17d408585ad0ace130402042a786e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aa63988ca88c3b49cc74642b3808a18746958a6905661e446db42b39a562aa41594db38816480a159cd2b10b634ac0228a690566187466d91fe9b4f044485e47538ea61f8a6cec5190ac9017e190805e802b005494045c9949617248054bfb8ede2fea6b4c19b040d32ce0f28226984304041c04bfb83d641725fbc1fd1db11e7637186e515c5177621f8ba317121b745a6443f97ee10fc5a742b38c3a01146958a69096243743ce82af184228fc159866717f6478439386ed25da13943b385670b4e018485a42b39a5618740228a69010a1e7425890dd056632cc04485dc909b21342d64d2b9a562dfc0228efe9a5701141174bf78dae2fda0e5cc2f0396019a659c01d0cd21afc22890b887ab10b4219912922660a2c09d83d498ef08045a48c638dba2e12612c47516921b8c5c94bfb810a02248a486671b4d1e8e88e87fc880b1e8c2d641ff880a07fc17b834297af2a1c7878a82979b0b3c7ad497b971a33945cb4957a59e435c56040b181623ac2426c7a30ac91ed691a8cb28f47144422890bc8f0f1e8c0b1884e8ec7071c80446d998ee1ff2356cb9b0dae2e1a34fcba516160e9c59c463d854a3e6231cc3f70f32213205bc1cf1ee9011630e80b723e2011430e8d210c7a18e405b8e010f2e46f4857801918c518f62ec874d261918e605b861d008a46748f8462190aa3bea2f3c7290e45011630e80b7008a173c4ab85a488eb1b2c3688b4c808b011491443f591b62f1a19ac2d503920902100c6c50da22d1a087c6cb0dc62d2205bc0b70bce18740878bfb2292199c5eb85a72356058c6c68da6821f02dc30e91490bce0cd47e78db2816f1874100865f016e1e1c3758e391a261b646d340b7840218741fa879b0f3a043c05b85d908ea1d8c25ad1050acd11d61fa861d0d5902de32f87f90b4a169c9588d9d016e45ec8c2863c821f197c3fc861d234e0bf41778edf08e2043c25a897b0d3e1bbc23a43f58402197c3fc861d1c72380431085db0bae0fd469586ef1db207dc1fc915d0d6d188671c865f0ff218742d285a71ad246ac0b180b722a2363431c42c7971a2c3c4fe8af484030804163861d0f36159424785dd8c42159a163cdd90c3a300430e86d91a564542100cdd90c3a10043da8e010f361774963820122262f342018111058e49aa5e6c79b179a309475f42018b4e4c1c08882009c03187455c4dd98c3a1ab430e8d2b1c720fe460091508d5b1ab42b24db3a29246ac5fdc7912292199c8898a991a560fe484c47638cbe49445fd86910ec637625fbc6e3168d1b660438bf6887f1b645c54407974a1b5c5c643f5808a34ac42783f5080e41f421f8df5262a1af26cec01f032e478c27286969b1b1a2401a4d698b4a02240428bfb22f5101e0438163080e42f42d6801f0cd211446c64d2b87ee4372650d2b516612f363348bcd003111d63fc82ef234e11c400c8403022211d41c582810d2d307632f8471234e30743fc47b588023f3c429810f0cd21ed24bdc65f234e1a446b487f921c225ec60ec2fd262518e6928866b0c71305e36e86df15c52996894839693db46342ac4621a20a131485e80632169179e60687910cce3fac8ce82fd13da299431092f2877b033c2f3427d85de49641de827d07392fde4278163217a16b42288e48878b0f144ed4a35946a179a5f4c2f7235d188e17a8ffc8c4318843118018954f01e465c49ed8c421e5c25f90750b5a19b486049b78e921a4a342c8530e460e1642986850e4d0aae3428034810727b4316404590b62aa40418fdf070a006400a8f7f002e0aac0228f78870b188466d42ab90b6020c7ef8aa923fd034e4c685291f29020e0418621136d020e0418aa910b62fdc00a40839552216c0418621154e0aaa041c0831552216c5fb91b08107020c554885b0cde19b48508be881072aa442d87f90106006c17d80d3002e1884155c8470a2a42e2069c85b1552020c60b87f905f63864178801b070a0fdc42482ab183a3e440694c17a142005c31090a28107216c55480830ff202dc60b82fd1c3202c41c28c1d900215744ac875d0069305e85080150c423282041caa9182e188404184bb154e42e260bcaa910b6305c8509256982f2aa442d918317ef0fdc97343859552216c1c29275002e006400a8be9808a4a52554c85b0c46380a4c1c7951fe125be0fe836922e925b637a912c92c3380450648598f2a1c9a258c0210962188c55344b18042187425845df96a22aa45c042018cd60bec00b91e70f3a0802258c5df004229a420084b110b2479453486ed0bbe12c42f385df096229a4010840112c200648af909892c30084534879b01062f3451f90ac896329a401084010036044c5fb80150b5a1e6c25f84b1147e25b2200c40121b9216642c801714d219ac010879b09221ada42cc02114d2179c98987b51b4e437400c47b58f36123435b45df804229a495788590c1a2fa466d840124010e4e4388800804329a40108667072500865348dc3004101fe69d8016804301fc30f80208b47202c6ce883680430e4c199807f14d2177c37685a30042294c00b402194d201fc1c983330c12177c37685a30d8225bc3da9099243a45cc84f8019002a260c3b485c112c2202c01085291c5125be19986ed0b461bd497f8df1040d177e3d285df24f9208e3ca8d9687270e4c90f47a58a2e146c35b45df891e) (q (ReplayFast.packedGroup 6 0x8c2021c2ed0dde010c2778a091f861bbc27784770de61d746888a790d5e00b47cb4043808604c6278855880871bbc37982f305da0bbc178836b2266010c3ae8e1b0ec23ac4169802d1f2e1ac43578eff026208ac26390790ab108ae0439269085610b4436817e82631fdc00a8855098e3acc4234043a2660bcc178836b026203445ec8067005a0b4c7cb81fb0d62010c4eb8eff097a005c2ac85f102f610ac0b58564828b04c418882f101a22f64067866706d64c4c1188145045508f638686b6846313bc115c06702ef00b468a41458cce260c03284e51f56115435a802d047904c633381311306051451e836b220e10448e587670efe3eaa0a2c13106d6441c333874517b222343a58e111a060c7c8e7829305e63ac47cc855f08960e1435d8793045642040bb814502c610aa098c36b220e10740988e6f0c422f64446874b1c22481c18f8145052608c421581630811107637786f306d6441c3ca81fb1486441c333874b1c221afc504855e82631bcc377882d06d6005c3c98e6f17b2223420e8d030262473c6e082f31d6212f410e4e6f8dde1bcc1b59107148520b61b5910702ee2f6476c924709de15823ebc1791d890b3e3bf86670e821f8c26f871c82f321d40bc4105820a16aa0bcc6f30cce39bc16781791a26005a0bcc77f0de6199c0bc86b885ab1d0429987de82f339bc16782d50de607dc3bf866702f21c743ef84df21c905e674b87d702f220b43264e6f8de61dfc3f08e6f0fce14c47fb801723461d0c3bf86670e4e439687287aca3471bcc3bf87e70a621f8474b8ff7002e1d0c73786670d7205e40fb91a2a35f123c22a4ff78cce3fda8d1c08504be459e89483ed0861439687290e8a17f07f437982288f172d842dc8b708f131e2c3c480169dcb2be456e8ee503ca382a821cca3097e186c2d281370f26199c72289d120862f6492342298cce08a27efc6671d753dce5d485a317553c0e5b486db15cd31564308fde84f709ec0254c23a17e468c2d54a059d32281462c4bf7835a001c7b9830702523c0a5dccd230e4d0be65fb82f903fa2ee46118167067e123c62a46278c4e189400b510fa226459a7c6c039007641ac5264f85906e0a8c41d4e958de21bd40114db38a5216d471449f78cc21d14413869109da27da2f4c82b0bd23a52687c57716551e861b68c74832b219c0ca43c189de1562140c5590ab613bc3d04195878220ac1408195002a26562ec802085030f04414882b09e2102c177801b05023a540338995015e443a140c06102823e120cac3c1105220ac278840b05de3e341408e1100ce36cc0a081951f092a5663489331a1d102e17783c1105220ac6238c9b0eb604dc20581c7152946b642d8e05a14242947028016a3571cac727492586160c1c0948279124946761a781e52129140667687750a021aa27fac7f30fde1b4c6c8883525091d363a286611fe90f0e3a683c2a32b1664267881aa30709ec11d51818ed21c8a135c3831c3e09ac123474d98061d3287ac7292229005e00b90f4997f21ac65f517b88be15728bac5171a1545ce2ae84ed0ab5457e56c8f63987e3d8c5c05151828617ca880c2ed12ed42662b1816924f9408e17682f10a6e461484c4f1b8cbe3c6c6bfd1010d750be65dc848f03fa1bbc32f923317ee0be498982f71afe408c988513786b22b6a649cc930ff907ce80381430cda1a5c276844d03e6019a897c4710abe401c34b4f1d86d63c72896c55b0aba11cc2f851239bba39ac6dc8eb108e236dc7b051178ab2156c22f90ad2206441630f8564a1c3363472350dd93f22f0c7b750d792d24832860c0610be142f61d085a29d93199c6dc4a0d975a17ec5b949619d922eb2056ca0d015a258285cc9e71b16316285bc5b91a0d42ce2dc8b5ca15f361403350ad88be33040439102a1470794242876d0d51419e0fc9066a13f2c6c2fd8b189dbb156c2ae84ed08ee00742258edd01ce42660b48564a013219c80450938afa2c6a7e1c5690aca05a47e1508f819a3ac283ec169220541d64088b6ca0832dac2fd8b78a0174ae403350099002201437d86f506de0da4800cf7f08be3f0c7f8c08702d23f3e66085649f87440c073855b003a17ac23b4f9590c620027bfc55d231202b400e8f758ace3f0c2b44d7193ae35c473f474d90561d3470749ab97321b3c59481e5068e0b7c55d8a7b103638a44ec8d8b13563d6e5948b9903ca41aa79ec1cf00cd31ee0d986db0e5625a2469c483090a2f22074c2df1316264c5ee88f118f641ac11280e9061516c64698b73170216c45b143c39052209c1e18e0e9e0f1bd440148459a46211277fc7f708a917be27885ee9dbf3e5c033409d802a027276cd1331e0e019a75fc1bf03ea08f2747c35705ca423a726c1a71c62194433d4e398796219c4144e3586e21344534429385de0c6480b80d10512019a0c1c183052609bc0f78e350581389e30990b2945b28b42ac4e199626416c57c4e01833a1fdc91986b90f2a1c347ee80169bb32cec6cd8b0c9b6f19845128697039e071c87984e300cd34ae59785fb1661183600a809d1b1a156453442b3802a2e82022d195002b005497082b2802b0114159860d1a56428c00a4a7d8e8629f43f040159a56005230ec1cf0d250056159860d1d1a187400a8167196d34ae43082b2808b01145ce4ca987fe212a022c0450131) (ReplayFast.packedGroup 6 0x20ae21a842d02ba3e3a010c62d14d200540108867193220ac6258c7918324b5c8e4499590ce20023dac48f1c9118b631687b50bb2349a373c6e7002a46cc8fc89951a4d020e04184b08dcf1b9c43d44038806005a43dcead173d1b9e3738db710a2425c6a283ef09e221ea7cac39d1f4a0982373d0751741118e37384631f293f0e30988469f2b1cac86e44d186e2134278dcb2d1a1f343c5624ef587b63f42738cb4b16ba38e62bb8ad29b67378c864865d2162111a6c9c08702f618548844d6fa32e10848a891789a93481456d49f18aee2bf2477c0231589223e5678b470afa2dda434c62521a1218e4068db28f8b1e5c3cc80168eab2b2c5b58b5516862c0458c88ef15cd18a642d8c4e87a7491477a42f38c5215920cac2ed05e646143ab40dfa0de037c7ca86f110c621a41e9875516b5037e43488630eaa21a40ca83d301be35bc7ca86fd23162d645aa8ae5162e2b24596882f0ca60d3440a89f10f8a3c6a434c3d301be35bc7ca86f10dfa1b04434888f1a922d045aa8ae516b62c5c5648aff0f6620bc3298353008e0b7c11288eb12aa1f144089286911f0f4c7ca86f12316223c8008b5a911f378c43483d301be35bc7ca86fd0d82194c6c98b4116aa2b945648aff165a1ecc4178353008e20544474d939f2a1bc48c5900090d30f4c7ca86f1231640045ac43d381be35bc7ca86f10dfa462c2a387c520de0f4c64a8869079a378c7388911166e4a1c6388c75068a151c71f83db17de30d661a8ae287a73e5437e918b10c60f4a638cc71169132562a3931898e315dc5684c358aee2afa5d9c56f1599037e06f853b1ade32546de40df9f2a35bc64a918b202a1bf443180df0f660f4e1b683cb07a620a206fcc951f2a1bf43788d6f208630d44178b171426408c80586c11f860d34023822511d641645d98e3901bd30d66b78c9510c630d466880de986b35bc64a8fc31f2a408c8c590150dfa402c3f987ef0d820d4c0d99079186a31c46c95079992a49145ab83cd16b941be4318c4ea0b335bc64a8a971f2a1bf4805918b202a06cc1a986f12086408c3f987ef0d821eac40b898d199634fc33d83070616118413c80c31e1918863108b54a0872dac29d8b5aa0472d0c29d8b40a02b2da429d8b58a0172b9c29d8ae49f872b2429d8aca9f7315942b48fc302d2440c2ae4f1ba3ea2d92738cd951b6e25526b7cf950de2218c6b78a689c7f2c5c5618577162935264318e711a9136f65a18acb0aee2d5206fcb010a762bfa05cc0b91d61010606f80409b6f2cdc40a8b6c9aff216c837484ba212018c09e90ca87f3212c1fc80168ecb13c41448e970ebe1d922e1c4f1200e170a6b6cfb915b9311e0d08d188eaf35fc35b474d869a18660f28d8e8bdf20ac2f7882883e718640f946179b123642237c46f00cd102e37d8d6c87a70f2c66387570fa6421471f400f88161d141e98c47001e050c6db41a18c2e06823a5c867192d0aa62258f1a850f198439e8f2a843310bc21a82a9009507ce3308745188e209c0a18067050e07cc10c46198e96209c60c84ed0e9911ee6de88368343186400b408181023e940d0847a9fff07f43798e21227245dc84e4ff790e619724d5c52913550bf63308feb19ee3d2417e84711d61307660e8f488c7b1f7c3f085311f3a18f43914fb38f061e1400b4fab90ca209a27bc6c30eda13dc3dc4d01868e34027bcc87d08ba2faa680c2df1a7e34045f74f3b85de0e724f8c2e713e23b824eac79313a904ce1778d31076a0db42e58319072e10741ce83e907d6005c05781330d3a045c2b4904322e93b167eb83989d870d946564313a02a0c4c8b94eb389da1572704c3fb1c1139c689388630bd63ffa737cb4d16a22d1c21c8b489c1b4c64191487ba252219c89e468d8bf6372233fc5db14d1170e1cc8a31026e019a1fad12907310cfe16f9158857b395475841bba0b205fa071c6ed04221b9c6c390911706170c1b68ccd03762c6c176867f01c6076c19f833b1c1a45b418b8319038e1a34955848b1d661592071c6ed06da038c33f82ed16f22e0c2e18b7b0d52262423f82bd038e1a3443d8eb108aa275c2b284bd0c510af68448ec3238906ee5bc8b830dce361c45383010ce6362c4768a9f14be07948518d910fe239bc15e82bf159a011c1a682251a2e0fd40dd4e6f96f239bc1a68acc9cdf07944768227008e2b326fdc25d1f65375e3bb83dd107128062da8a011c9d345632c8f3a837b06f48c192c49a0718547384bb98cd2123c2b28611148715a484c8564947b43fc8a9488d8d261a440e7847300cd20b606885e50ab50a4e32f8d771bba0a4a3d2cdfb002d1d863d2927c8527408c14946b58cce1e445dc8f7885d70bac5d3423d8cce1394874823c8d6317ec96a46218bf62d5a2f8cb450bf62d4a277cb8f16ee17ec5b444c79502287a20ec3ed072d10463c984098f2a005a1c2c3ed002d0a4e17891850ad108c677188368087010c0a2813189de04c2115c6f305b208e20bbd16d22c105161b58ed12266402a021c36b0fee0bc41798043262605140bb822b08e213bc50b8ed9062208c2115c177008605141b58dd70eba0b6411584f10abe0c446ef422b82ee010c0a28dd70eba285c1b58067005a0cd20bbc043028a0bcc17887f726260dac64a822b1bae04c43b0828902ee1d82115c36b08e213bc70d87610512))) (q (ReplayFast.packedGroup 6 0x311a17ed29119ed0bae37d8c8c804b3e1c01242bf968615f4565422f8afa2b0a10ccb0100462cba012ca25004a057c1b38d850d12201a0afc025012a0f4a09dcbb3158d04e657391a916d5009609d91ad0e8a033409c8a250e8e1cf4394815f08f643e410c822f17322c445ba8af716522d942dc82df068e206c0128bee845f43e410c847b057e08bc6388b5a857f2c0477c90b715fd08be87c821908f608bc3b58af116462d7c5b7926705be3edc86d422f90e643e468385af08c9057e09d91ad0e8a033487c81390e7a057c10ccbad161e2e5c5938af524be18620afd1ad0e8a1cf4954813b019a43e409c87290cba057c10c822f1076279c4f289e91b16323c6ed82bf16062de458d8ae905be3c9215fce4f16de2dac7828b42845f03345128d850d120bf469542198b62191c683881b1df227644e98d8b18d220ec84f82df068e2fbc820413b845e04ec1e9415f8cfe2eb209dcc8d045e0f5c8d68139019a1d2451287470e8a1cf4394813b22520f4c0be892300960a944398fa708c904ee1eb82bf027624c40be89230096022406a884b0c9e17dc2d790f902be3f4411a8d05043104ee15f90f90742454409d82eb08660d1428685b11b66057a286cd6f0c9e143432442eba55243e415d804b01120354327922f24de2a3455a815e857f21cc498422fa35a1d1406690f90272289408d87470e7a1ca4954847b057e48bc95d89c713b6274c6ed8c69046a427c0ab8835045e0f6c1758e8b141629447c18b30857f1cf43a38a2508f60f5c8d68139019a046c3a287290cc244a472082be88f721cc2f2846582fa119215fd2a921f20afc5d28bad172e2dcc92f8b5108f62e0215fc375255243e433f82bf16162c0477c8afd160611ee2fd847b1abd0afe95482bf15d22bc43458ae2857f4aa415f8b9316462dbc5be81e524ce393c98589d91ac2462215fc71316ce297c50d8a9f16f22c6c5a2876b07c20f8c3a685bb057e2fac5e385831b12428a15fc2bf075a2ad23a6c3e1103638a46e489db0a4a161c6ed8e8b17d51c4e3458b4916861dac346468b8d1616bc9858f611d611a2e294881b1c52274c4ee876b0ee61dc441a8c691302299c58f86351d0615f4047467fa1f22e9c5888af716a625844d58b828c330b7c1a3861885ff4bd400b42bd9602366c5974139a35a04e20d2c1c703490866673881a8417377415e41398cc236e45128747027203441b69133063e1a3c6c2413984160bb41b68139100e1d1406690f90e7a1bec0af41398e8e44cc1b6820b05da1d140668749144a1cf439489750df61a2c18f8139043221cc17f83768c8f301457442ffa1f216c440d89d318d208d498c8620845f2ba42fd8ae684170db44c4880682bf2eb459e8b9715ea2b648eb8b2705ce497c3a640cd944a005432380cd045e082c0af867f195d08be06686611be6033439e86471a1a1d24394820b0e260bfc1174713802a2e545d18bab16762dfc592876b0a5627a46ed9033169d0bfe3308e4705fd082e0668d0d0e92198438984c11b02123c75b820b10b11c4e33082ff8ff239ac7df40cd8e2619846a38aa50e92343472384cb2226289437687f91c02033417f47139a1a005432388ef16621c4c32e48ef802a343439e86470e2648bc477857f24851c4e3a48aa52226351c68687470e8a19846888e531c0207040fb81a50e26360a729c7491a1a2a947239113144a3ac4066c0cd0ab5132e2658fed1d612a963238e53154a1ca439e8745002a34343238d471d5a3d4c7c74fe1a0b6417c57f4f8fa4723e3c7e8cb3f16ca2b6c57b8b1106a603146cd4f8fa4da15cc4774f5389a2351a756cb3116062e045668b57018a366c1a290029ca7191c1174d478c8e394c00a873d0c8e34346a38ba717462ce45858eab9f0e00126a3cd0d0e9228946a391131c8e360c8158eaa9a8f00543a2873d0c8e34343a4872914d22d845d48bab16762e545bf9243161a2b5c3b585c1018a0e9c2d190611a8e37642fb83d7164a0d146c089e29d57466488b8fed255904260848eb09caf4b9472b8b3c8c8f1cf43a49051144a1d1c75584bf0c12169c06a864691df23bc5604eab8e92414496b4e47898211c48874d0d9a1a391c2584d0d9a1a18247238aa5045e391e512810b0e92444c2d584c10e264a441ce919f08913436512810b1a1a37ec0a185a69a1b28940858c7d25221d243a2924f1c8e3ac480381411a19328e65180169c8f493c25f85ad026e044c03384af1d611ad633389d10d6935866c5906b01ae117a6a0c0d720d5349e5d2880d21ee00545b74c4b90a6312a675c03514f23e82346c5b50d19312e53c8fa10e39306616f8653068e1b247a94abd8d9207944758911132e27941108155130e14047cd477983ca0d1c3648fe08ec301c403987788c5b0b7c0d98abc89bb33ac1834339a2d60fcc35d87610672455a159c807056629a46c68f7e856729a44038d8d0ab2444c40284dd0dee1b0415983c7039e47bc8ec8d6119e21a5c8f887290bee4c5c75545d386fa1c0a26eca6921c20dbc437870286df0df437e886f101238d41b784dc86fb134471a80210eba330c3608035002a008472391dd0dce174c2ac85af1036276c6ed8ba123ba47bc1be45d380422e7a0ebc6f506d2075a26ec9f31c8e173c8ad41d789ba350414181d6832b1fdc1788194804318b401085d3243d) (q (ReplayFast.packedGroup 6 0xf440e784490aba0c642388fca87a30c6c1e8831e9e4b1ee43e1826f052e226a782c0c9000e4b0a204c9ef1b2e294c08884089a5720443b886031b59326e736820a87a31fdc8978fca838b38441e881c48bdb199469541c58bda384464d81cf038a0c7477dc7f71f96397e2388696838b38440e785ed1936155c34b81c51a5536de2da90049583397c35442ff83420bfa4f8d0d9158120c64f88ac0815721cc05585650ad2185404a8efb220636da210d06521164ab2055ca19012a201440086c11562389c78284570896406c50490ad1f42464437a86ab084220c49498393247202ac57b8bad171e2ca4588907b174d3c164008ab11efe3614355848f211602c43fc4eb78d563ada77dc5650ad21854779d10323fa11dc2ae4eb7891e451a758d0b316d93866713922d21f102ae01180aa9bf32ee4683c667252529d66838564927716f444e45258ede4b2a15ec06721fe19142738558849f0adc6fc41f382f6005a007c00f03e5086e9338ac1069a2be20d8cacb018a2d52055c833160a2c2c56e86db0e562a1c5248a0310160dd475b83a9103a29d41d5821b1d62378c70c83db0cba21cc4028ac115fa0d1451c80ab0aee2bfa055c98d0b5e0dd42ac855b0f62115c42980bb0fde195c32a867d049e0af42dd8ed703620364055421b96163adc4058b050e5620741d58a75075220cc586865d1df62b7436d8afd1de6151c31586db0e562a1c5248a0313862724510898d1bb6252458089731276135c292847f0cfa1f0c10d84a49df73ad45864eb793b232f45828b0b15ba1b6c75b8b0d1de72f943fe4eb7991e0dd4419880b1d6e378c57c83db0cba21cc402834514713ade04a88330cb93ac6582872b072629d42d78095160616d47f08a2d16013ab63338df09c8f486c59047b1931a323c33b881b08ae1ec271dcfd70ab938de30a90249bdf13b48164d818ab61564856845f20fa15921b1c3631efd289e5a58ead1612205c7d18b9d1ce238dc43886e71c8e38ec6ca8a271bde1ca44878c4f15de360468e8b2103ca0b7c4008ad31efe011c01a845f16da035c8358cc5122206cc66589551a2a298c5518e7d0a86373a756ce371f4637445ce4e399c722d2a745cdd11efd3a1e2bb8b4a9cd70d948554e538b7a3a1a723cb911c773e8c5ce8dc31c6d382642e89f50342211a700c17b10ea1f3c29991669bdf1cd45c34ddd8a2e14442d24dd78c22185400b4dc99e7e2dea631c20118c51ea63f089b10f5136de2f0855a9b670b5c87f4d8990ea1e247798d889b5721d430886151b131e2400b82d10fc108ae0df822a9b070fc41f9801681970bb40654d819b022c845698aef06b22e7490d91dc9b032bbc1a68ad29adf21d4899842f085a05f416b806682c335bc0b0801a9adf02cc0b0801c9ac333b43ba8dee988f427419d4c198dde02725fdc1ad0cf529f61a582df02a9278616f834b075e27846494a0b845229f4691496f8de60b6480f87e310ea1422485c653131a323c4aa8cb90606207217bc5f70c99075e37a896f05ee0bb401681d687272cac1c98c188997199c2654393988e0e4c48586ed191a39e2485c3931216370c59c490b872613445998d6115c242ec5fd8de30db62b146b08afb06a62cf43958caf1216282c5478a51103613744ec83ad075e01e4484867d0cf20c2c05e8011113211845954d67a1fe15826b0cab11cf12fa61768be90ff219a40674d4785da3032485ce79012a39e4439890a9a1f39b4067490b9cf22ac41c98d0f165a39e440086f515c220141a28c4916661b046208b390b5e2bec6f190bb0ab6156405d84570616242c4c88f6f166e1cac1e68b3c9a2305f485a4d0788fe1aa21c9cb2b072630666838b2c87270e4c5fdc0951cf12cbe37b8c3e8b1b31bc22f43939cf20e4c60c882d166e198489143939cf22cd46a38ae116260e4c59c8afb1a222cfc562876b068e378c36781e51832282c5478a5117f621cc595804710023dfc6c990e108e2117c0738b2f01ae026c8358cc5122224546c581a91a2a22444cd89e710fa363c11386a9046a40342c6439398321bdc1c94d4786e2399c60c4d2b8cc6033a60ccc191a2346b459b4c199a22486c5998d11166a243c57086c9166a2c4c0f28f1b1a222ccc69580d70ad211fc67189971832374457d4d2b9a222cd458981e5165608444388ccd100a2b146f190bb068a011c6624d11966a489c59e8f1b188f219c6234d078aee2b12682ce3126051a863f886a1065532de0d1883f19ed2fee65783cd17f636da657cb3d1cae00546734c479df62cda5f6c74f1b4a2fb22b1c5f70ac649e441b4c05849206425fdc01523f12ece10a86790cee06b47bc4ab5944a2232127ccb70c12173c1279210954b05440ab923c938f43fc2ac49ab82f6192a4c4c16922d1142e06a850b0c221592498c47f1c7523be428884881d30d340744787a376359a27bc65309ed1d3641f92a08e8f1fec017472f82ca1e1a389cfcb247d1ad63c886b48ba7174c04e468b9026375a178c6c30e5d069617881a48d131dfc7ef467f8d862fea199c2f51c11045e1998020819f033c7584107820e3ac2086c10d1d61044e0898eb0816b02d475840af815e3ac204dc09b1d61007600e81168037006c08b40e78036039a323cac9159638ac56c461995ce16e4572450d838243ba23dc745004a36aa232c861214e) (ReplayFast.packedGroup 6 0x2f468a8a5704d2061476b88790b762364410873503711536180821b15be0d2455f408ba02a022a154c34921723a62045c1b103ae24746658c8f101e0e9c1ba905b103e136c154867317e6153c8fb8b7d15aa28ac62f85c716de2284444808b11f623145918e1f07b60d2452b8c3b09563ea4038c07102010aa6647880f074e207c2d7905b0e5206c466582e105522ddc0028b7b0df6198434981a71ecd0aa61548eab191e203c1d38833103e171c1ba8c5f0b5e416c39481b103ae24745b48b85143e2e248fb925b147631940d188bf11e63edc1d38375163a4b3470f83db13ce053452b8d8b219a07a40f5824685533a5466180048363323c1ba81b114d20aa430c854d1c2e2ddc32f905b16f61ca478c927f260515361548c8f17e619d44388c8f05522fcc33a81b114d20e9c40b854d0cce1e1a33ac81721f622522a6c2e1074e332c0d88a690c32323c5f9854d05520e9c40b837520b61e1c394877f0ce9186615481b114d2323c1d3881706ea2d5c82d87290c322fcc3c38b5f0cce1dfc43886f10ceb282c38f4619991e203c1d3905b0e5229a41ba8b591e321bb432f869324fe48aa154c1b114d20aa430c8d4f16b118661548ccb191e2fcc5af890f09532b2433a835315c90aa60d88a69191e12a45f98ccb055221cc17083a71006153637886f515aa031c57844a990e606c45348ccb0552413418092970de21bd493242a9874e0b841a2837106ce30ec1848675034e03141548ace8363323c78a84a919960e9c0d88619068a0dc41b38c3b034e19d42a682a98dda197c6948c2d003e0aa233ac3a705c20c2461d8301148e36a43d94619991e12a40d88873074e41342a68bf31e16323c40783a716be18645158a6f0b7219d4410454d991e38ac5ac41b190e6332c5aa83a705c22b2c0d880c706122b9c1a28f068953332c64783a705c215342548b5516d23c544398acb1b46031c58c8e3315cd3c5640b8e598b622252254c54d1996323c40783a706020dd472c8b591e2a12a458b8ac9069230ec5ae81a7050d3c564198817103e49b417585b09cb3323c1d38e2a8a9b323c1d3854d16b638ac5b546758e6a1cdc0eb891d1996203c1d382e11dee125432a86751dae221478a90d28a9b203c1d382e10872194c4aa861916aa2dbc2a6890f20151536665898d03661b242a6830c8c33323c29d8b5f112a14ec66583a70602243c3d9861915220d4c5644cb7900e156c1a28e589557199c60741d783ae2acc6658aab10e2400461d890f150606cc66a8aa29557075c5598c8f155e32dc5458aaf03ae2acc6658c8f074e0dd482d87290e562aac5518661200a30ec0d3869326061bec54d802318be2aec7138a9e9ccf10e47338aa2996f203c1d38375012a2a7c62f905b103e2a6c394872b0b5e2aac65b8aa2a02b243c0025005869229fa800c90f14fe0d4c54141d799960e9c17081d701760c241ab8a7e9f8f23dc44241d7991e075c7e38a969fc31bcc80f4fdf81760c340d393030d32198491a436f8e52416a0ebcc8f112a332c2e085b9153e2a6c7ef8ab303ae031453f41d7874e0b841848a7f0a8e29a41a98da315062a2c175836f0cce075a7efc57914fd061e33a81869fa3136426b88209f7f16f46494f8f80ca01842f94ef3802a3bcc2e78e769efb444c7fe89cd0d3a159a79fc90f001d3bce00a8e35001d3aa67a780169d17003c57b835517553866375809c9bdf1bcc04e4ddd874a22126e4c2ed238534de46f81b89783458c413413fa1f2258440f8bac820b050c09f8105098202e228ac01f0cde1452506c36517820cf48988d831bba15b2277d06309de34dc2fd8a0d08722daa6b5d0f90962395a69bcb6f0bf62df2553cde3254d18ce8d58aa713b1003e5a9800f0c6533766e18e8a987f15942b481691de5003e0078ba71ba22bdc588800f174e4a1c61f86f7171e06cc6208b9910de2d4c402834515b63dfc023845719ba079404a8b28801f21cc6e48b8f250e31245cc87ab1742003c5d68af71c3220141a28d37165207945588d9316223dfc16f847108be0bf406b910307260cac2ad83a71ad6244269bc80518920d8c2388f8e801f219469b800e9b934a1c3d586730155308e0bd892297d305ec8b3431385de19bc18980cf0639145638f87250a2a130a1fec39707fa0fec00b4a3f819e0c624ccc55b1bde1572477c57d15d10fde79f8b7b07ee32322ecc65f1be10fde23183f71ce247bc37686f524aa1e847dc9231091e1aac94943f788c61da45d088ef147e0fdc31344cb9fd2189a231c4cb0dda118c3ae8f3f16f63aa4738446389961bb437a8b9f15de2b4c5cd8b8716da2d2c3b485d916120d4c53883931afe2e842be8b7b17d2118c4cc4be98b7226660558b5c8bb32d2c2be8ab116f5132e5cd8b911332389c6e444b58bda1a042ae419997d20662045c4b50116175c7be44b5984616bc2ec9113096a132c7f6869f98de426c3a644b5974a00545d38e55098239fc17687690d3e168c2fb84b498473edc72a84c123f6308c8cc4fb78ab2132c7c7cfed0b19022e17a8e5501153e0e92f8b96811737c47f6924f02260ccc2d589ff002e474c04543c390ca0f0a7bcc5650ad218548fe4da3874e368a78cc6ed1e31303e3bf871e935326a47d285a70b56144c00b49a98222303a489c3ad1352244a6b5cc8f1ad53d4e3768f7e8893)))) (q (q (ReplayFast.packedGroup 6 0x289a079c53110ea323c40783a720b6207c39485af0fbe146c32240c9816615b2050c2d91b0610cc0bd801700e300b498e404199960b841d3830d004e03040eb8c8f101e416c40f84db025601c4339845919960b841d3830d191e203c40f855119960b841d3830d101e2474647905b04da0e0404f80f51faa053c0508071103e04ac394812301762a44180837501e60d541ab89551ada032432888b3117e04042c48c5f259e2b2437c83750d261a440e08471107e02e40208acd15a63ecc43a863c81e7332c17083a7061a203c48e8c8f20b609b41c0809f1faa207c0958a91027e022c5d58b6107b603cc06488b5123200bc1ad40f38246323c82d872900e2022c5ce866105c224747ea813f17560f6c59283dd19960e9c186880f04da0e0404f80f5029e028405d8a91068a075c1a9802d15e60a6437c90bf03821a4498e8b9508e2255432d8659107e164405c84f30082005a050c07119960b841d3830d191e203c40f812b0b5e416c05d8a910182022c0eb891d0a960284079826d1faa0e040a7858f0202230c45b80c906ae3e7a079c6730256136c013845880e3332c17083a7061a323c407881f0256009c54880710a96028414d80f301910a6e647880f074e207c82d84db027e075c48e82e1116622e445f88890a9e09b47ea8b8f07020f7c2c7810080e3332c17083a7061a323c407881f0256416c26d80271522022c0eb895500e20d5c05e8a73171600447894071901e0b844aa8c8f20b6289c66583a7061a207c09584db0246009c54880c1027e022c0eb891d060201c45c58a63171e11641aa929b04da3f546b690bf07022e1404f865b0cb2220c44388c5117223ec29f8e2b019101c6647880f074e207c095905b09b6009c0eb891d05c2153c24a88891142231445c88fb1e0a22142dc8070824703041d38ccb1522022c5d1835715a903060eb891d1996323c40783a705c2416c40f8a3b09b603042a381230b7a0a6c548830d004e222445088b911f603cc782429b8246247464783a7027e1eac4078a3b103e416c26d81d70b7a00a445088fb0536163c46f80c10b5e332c1708955030e084402b8e8b1ed1048e0608547191e203c1d3813f103e416c26d8a3b03ae332c180837f0f0200a4091821106aa1974797862b12e5048e1bf8781191e416c395880f074e207c51d891d02451726330930286ff0dd41808c8f011604fc3d5905b0e521cac40783a7103e16bc060854719960b845b88b8b248630647ef8f9e8183323c0eb808b0f1628bc09f87ab16c2172447988bf101e1c5c5d58639074e207c82d891d19960b8402b8787061a152c060807112aa14fc1bf478b8c72323c09f87ab20b61cac4078a3b074e207c48e87810f162d9402b81238f0e048c8db829b030a37fc47b47878052323c82d872b101e0e9c40f84db1476075c48e82e11112228434288c511be23ec4aa81b9053602a43c3478b8f0200a4647905b0e56203c1d3881f09b628ec0eb891d19960b8438b85c9114222fc47988df053601c418483550372001c3c3c18525b501c6647880f0e2e0e9c40f905b123a0b842a580c112aa04040a780708f03323c40783a7027e207c2d7905b09b61ca451d81d7123a332c170830115220c341a2835506ae009c0958d6d1112228444e88c5117223ec782854b0182255403883d70a7e29ec5d08b752446068c41f8e211dd22e6229fc3dd07be14fc610407194ae33bc038853e8c73323c40783a7011604fc3d5881f20b6136c51d81d7123a332c17085891c5616f43c58b651426296444488a1113a22e447d805703622a4418683571e0906c6647880f074e207c2de905b09b6075c48e82e1036218e214dc80f074e0b841bf91b705363ea231cc68512a9068630988610c7104fe04581a1027e21843098b9d0c7318e43c0467590c21e447e141a1827e19d40d0878190c2429476a8016834304fc66583a705c2203c64781a1061202ec00a87808ceb332c1d382e1101e323c09f81a1061202ec00a86750f03207c2d7855b1d6119d609f88612141068643083570cea068456990a7259d19d64308d19259d16465398a2f179111ae37c82d90b221a6214cc6f905b20d9412041b18b1e2a740c291b6827f392c045c08b0362323c82d8a270c32389c48e8675101e0e9c40f85af027e0a643958b7708d62da2342c27711ba061a09fc8570f0221241eb8a5704861a142ac408b8c3206c40458c8f074e205c5c7800f20b604fc3958f59174d19d630c808b191e0e9c33a8b751c562d9233ac619191e205c7138e588c33022c00a800f1c6a022c00a800f0c321bd47798ccb074e0b8465b46198362022c00a8b8f1de6332c4c683a705c22e6453486530ab21c0465b459188e64af214ccb7d08d62dba0d8cccb074e0b840458f87001e01ec1a283090176389c00a8c8f101e205c40f85af0ab616c2045c08b10e606c44028371004506c604581b11882075c48e8ccb101e0e9c1708301012a243c2a68c3b0612069c05d89f30c32291c5978b690b22298c69c8e1f07b60a6452b45919a2a2e141438b908533332c04a890f0a9a0c2404f811f035202ec0d38c51191e373c44084c90b7623dc41087291f520a6414e83271b16279c41e859112aa19447958095143230fa30ccccb074e0b842a68309187631440eb891d191e203c56f8abf148a2bb45738e1f07b6) (q (ReplayFast.packedGroup 6 0x2fe019886b017d06160ed8228817f199c3bf873f0e3a1f7c26f8c79197d00ce01980bf152500ce019818f030a2aca0c7c18f006706bc5598a93006606c655880bf953e15f453f4033842206bc5598a930de22abc027805100d201ac036804d00660a9c360866717ae23b44d780bf156e090c0d88091012628a43e187690e521c7c7d5827f1c1d090e54f856f22562a5a0e0c769145106c643285e8817f024404980be835f06c44e48891035d06c6027805100d201ac036804d006603bc15341af80661b041088091011a2f5c11381db181a3f2c0d4c667091e1afc2b289890ad1068e53f8581152500ce01986eb0dda2acc3608293150e0d545498ab304220244046857b153e15942b4861522d21ff435e89c903b64592019c47f15261bac37686c10cce2acc019818586b229fa019caaf156602440468093006627246ed889112921f0c45e84a50e5216fa0a6d00d058104fe2af84571c99048e330861c8213000c1aa83248203033c2ad40fb85da4082079cfcb0289034e45381df19c6140c24440c782f619047d991da818b444c02240a986d633c2050cb53001e40e45d5400fa50e028443980a11e7e003c40086fb0155028600784d117320ddc79f8ba1174e2e0c0078cc320121b0437d8bad171e2d4c395865301423bcc2ac8ceb0e021da406940a19e7e2e9c5c1800f06ee330c5a985290df62e3c3299009175a1cac3608211146e29ec55d8b7512c243e48d5863310c640bc3d889d30ede1db4230845b135a24cc6ae806f84de3c9416088fd1296229425680f70bfa165a001c13f0006022c81e4041955a1ae2001c0c10116000c5d18a6f15aa015c09185790141000e64783a706ea000c0378005042201040548c5f14be048a054cc8f101e0e9c40b881f0b62151c0508aca8083000c045806f000a0b64647880f074e207c2d7905b0e5201040d385891bde02a434c80c7018a03ec235847108e61a4c7ab802d0cca08ec1208299231a108c1078109055a48ea054c58900de323c40783a70006207c05480c5018f17045df40c581422b22054cc8f20b61624037880f074e207c26d804104ee00a40eb891d19960b842a380a9259e0c247978889114222e447d80a11e0902a6647808b0006416c394880f074e207c2d78a27034600146f782d90082069c1b2883f047207d46378a0c8143323c82d880f074e207c26d804104ee00a40eb8ccb05c20d5c73e857f12e501be647808b0006416c40783a7103e136c0208029034e04fc0eb82e115ae3b6c5bf858903823a240378af30d0a0b644aa80a1164a0d946ef40a1808200a4647905b101e0e9c40f84db04ee075c44488c50116247418083751c3e02a4080814d154a0aa2037c30104221972001c0410182022c0eb880f074e0b84037800301422b5c64781a703662e2c66580c706a612ac73e80c501e620842dd8b71173a03ee39e85c881e71ca40d440c583662e2c0d78a730c5600a40d38c8f1b9e03144b984591041031668a8b95183e2e72050c08b00062b5c03780f315e6028459283490189028643a83650141031664783a7101e0b840eb808b008203cc037800319962b5c73e84ab061203145b0891d164a387c1ed8a57030a09a407d8ea7104103ee57982d914e621d40d38729203e00b411d9081028e03ec39a8b8b035337dc5ce40fb8052222444e8685118a22044aa85410201000e03780f31996323c40783a7103e03ec0d48f2f000506a643a8301068a4b3c0508d6c8007203c17081d7008200a464783a7103e416c26d868512aa09dc45088fb0c56247466583090a9625cc091858f0006221207dc041191e416c13b880f074e207c26d80290182075c66581a880df18ac02080290182075c6658c8f101e0e9c07d905b103e136c13b806f035344841aa8f2f08b101be045806f14822afc0918def1595048e0208c8f20b609dc40783a7103e136c01481d7036224ea037c041191e416c13b880f074e207c26d802903ae332c17083570af239f41368973113a01bc0d840fb8d8203cc02080290116075c48e898d101e0e9c1708a7315ae07045b880fb15e61be43798b8b169e2e540da81ad1a2a194c4aa8fef153a3b5c7e340fb811601040e08b710d82075c6658c8f101e0e9c17081b306a62e2c73e84ab0dd6048c5a78b951fa216ec023882109aa133c07d84850c061dd44638945094903ee04580410382332c17083a703662e2c647880f16e2075c1a98e7d0956048c2dd88210e52069c5ce86610d2e3e740d7802914e606a43758b951a2a220447b891d110a03ec43e8b4f008e1b0443a8f331e3e164452b828f05221ddc1218017044e1c8c0bd88e90f9231a417b883c838338646f784791715048e53980290366373c5c586eb1a2a2e52079c8750a6203cc31581c10116021c02080290182075c647880f074e416c40f872909b609dc0918b710b7a2e7422c8fb303661f9416c8af283831b0427980410052030404581d7191e203c1d3905b103e136c13b81230382151c1368a41159616f422c889d036606c2136c041191e416c13b880f074e207c26d86c10052022c0eb8ccb05c20d5c73e87fd12e627247d8899b07be00bc78883dd0d0a1a9c52286f31ea907060208c8f20b609dc40783a7103e136c01481d71996205c170864706ae15e473e87fd14b22d547888fb082471ca470c809d1c8a) (ReplayFast.packedGroup 6 0xdc53386ed100200e64398192806f068c05b8bff034602dc34d803b007a00dc328865314d6298c01281af0d521da401c8a7b0ed6335453740399092211c8f08626806f1a9c4ce88f1035e00dc08180370d4e267448b81a300720d141b48f8c8073068c05b8804806f068c05b8a4920da068c52486a7133a02dc522803719a2293201bc1a31482245c478803b006e00e41a6832b044a0b9c0d381c0835f267448b88f1034602dc01d8037007206bc524840b148a06c411281a719a2293419582e7038334c41c941b1816e34240d141af933a245c0d180b7100a0d141b38f8c834707645394197876a0bbc4c78c3d0c4d02de01d8039016e29cc0e08a490362068c53181af10da218453b8a7b10161dac0e28197133a266c1a2891713d220e441b83d70bee090c5228d2f14a243345268c8522aa2344072921884870d6452041a3816e29cc0d181b110da218453b843914f508f61b586f9039a0b646ef42238cc637ca0ecca5503af160452041c1838229ec43081ae838302dc53981c106ae29020e2c03b007a07120d1c1a314bd071636592528383065c0d8ca6f10ea06be52f80b714e6068e2bd8a54832f02dc539803b007a1b2c3b58f23177502de05b887114dd02de0d18a7b016e298c21c8196834702dc531803b007a00544288e2710ae297453b8a5f14de1b0c8d589d91b0e338a05bc0b710b629ea05bc0b71f0e291434d803b007a20cc4338a77101621c44398ff714de297c1c9876b0d9e1aa44cd89e9106e17dc2fd8a5d14d2159473a902b0bb6444c7f98a6a816f02dc0cbc86714ed02de05b8a7b1c4e064e52f8fc9148102de05b887314bd02de34d819314ba29a44ba860d0ffe363488980b70565064e40585fb12ea00ec01e86c10dee29bc3b58dd4820729147f18353148101b621d8ee680d7339c40a8b7280d3097412a810d020612dc033405196de037c5b8404fa1d22982026c951095900c60d18ab300622a0c1b8804d00f62aea026c197156e00c454181a315660dc4026890f155d01360d18ab300d201ac027806d009a01440c98f550062399c541419780622a0c0d18ab306e231d20c9c1a3156600c42688a82831f21d421887e702f606262988016817f000c51c40938bc21112048c85d1c1227d43c682fe811b041c033408b85ea4492018c08b006202fc5434031831e2abc034806b009e01b4026805100623d543678091012602344d787c107ee1dac8d68aba811b01a4035804f00da013402880311eaa063c55786cf11da02345498a7f0afa062454f418f817e063a046c06900d6013c036804d00a200c47aa8091011a0d1c659418f80d201ac027806d009a01440188f5524362a2c0f28a8705be0d1c4388091011a2a4c36a822711d230e45ee832b01ae15a4400847f0dee338c15340bf83622a4a018c06d00d601a4028804d009e00c428e4033891e3de2018c033006225d4045c1a3156500c60188ab7012201b4035806900a20134049804f017e2abc04582a70e561b6c3e18031156e2a1c05f8aaf009e0144034806b00da013404582a703661b6c0198667012202344d789ad11da075c7878223151e0d141a381db151648cc6c192fc8117022c0198667031e06bc55981970d26064c13f8a250d720ee469141af817e2abc54380330cce06ba0c7c0bf155e2a1c0198667031e065c55981af86aa1b9452781af1392076c6ed81c10d71065e05f8aaf011600c455b80330cce024404981970d261da439480cd15361efc4d68c8f1c9e323454f41af812202341aa88ba832f022c01986670d26033411e8726831f00cc3338193031e1ae20c9c08b0066199c752418f8cce00cc198808b0422066c103818f04aa26cc0c987930e1e420434c810d020611ba0c9c6670d6e064c51281070206123400b41938d321c7422584e1022643a20c7c19b136e097a05fc08b017e307c55140bf817e2a1c0198667042208a4198819b040e00c455b80330452076c0c788eb03ae3ab454741859d46058205fc77f150e00c455b80330cce01b4035806900a2013402781af054e064c05f8197030a063a0cbc8eb03ae2a3c1dc8bf88327013c028806900d601b40268033035e0a9c0188ab70f5a08a45e8845103b64a440c78a8f000623aa05fc04f00a201a4035806d009a00cc0d782a70efe2a1c0188ab70cce02fc0ed818f11d6075c547839d17a21c7c74b810b0479063e0d98091011a088c3708a92817f00cc114408b950e199c108806d00d601a4028804d009e069c4e7818f054e07540ec930f032e064c144808b181e2aba045c031156e00cc333809101261cac36d80bf15661ae491987690f2a1ef400b89ad0116107454741af8e7a2aaa0c7c211139e2a1c019818f035e3fec55741af950e08444e7818f034e00c455b80330cce024404980bf15663d2478c8f47032e1ca435c92330ed21e443ca800f002e1efc4d68c8f0116398c54783a10839063e3478aab0cce08440d7801501422f9c949818e835f199c38f87250f263e720c7c023151d02fe1aa86e5031e293a018c033017e2a8c96e89f7034e219c4358ab3155e1b940188a8706aa1ff40c7cc5b117900c60188a9f07963ebc0e28571152d02fe05f8ab322560f3454b8a9f0ae629fa05fc667017e0d3c1aa8a8b1be62a1a05fc0bf155e1b6c0198667012202343fe89c91bb622445148c7f044d))) (q (ReplayFast.packedGroup 6 0x330c7f686df0b1a00d43c3846d14123e4c43f817f0c8e4a5236fc5591efe175c17681448d03438464644a195b2128437b8f628943463c2ef8ab1191a02544398f530dda364c34084a108bd1b661568d688d07039c8fe87128bdf201440083710e05145637691f11a621a0c6dc4507a3ca197c3768c1c89d304d40b0440d891638b210cc35504310afe107910d0f0a1c7a10cc6df03661b620cbc4e90ab104e64148e1b0bdd04ce1b6885b032d01463df82bf16ce01445588b0080a308645b782bf16ce213409983930ff608640288b73074e1f1c573813916d20afc5b38847001e202428342198f560afc5b38ab10266003c3e38218826714541d087c715ce04e45b48133160206cc4248b73001e10345b78f030e56435c1a98aca881b14541dc9129057e2d9c43983a102662c045b6884916e6211c00787c715ce04e45b487ab081a1d5420f87cb05aa3af43788b6b10120b44104808b163120260d982df068e0c1c4de8ccb0e6e14123e5c8730f9620223aac7410a66215c43987c715ce04e45b48b010366476c4328fb302f6306c0498754881b44a43a083ed07d610347d9886a8a2b04cc58082bf16ce1f1c573813916d221744348b190a2a1ca443c83d71a02213243cc86910ba0afc5b3886f16da145474b817d18161d0c3e3902908620aec3e9887904522daa28ac13310ba2db43e381390a2a220443e83eb04b63322440c2bf16ce21744378b6d1f661dfc1f6817b16d610c415d887890fb04e43e38b6d0266217428a82bf16ce21bc43582bb109a21e60998b010f8e2b9c4348b19068e0b7c15f8b6710ba215c09c8b690366211c32981e5044223ac4c68ded1f822d5422b89c690d7476c298853317d2005a28ac06505ae095428a920a90d30afc5b3885d10de0612432c6f10efe1f820c2c367195a0fa40c289b290bb04e415f8b67015636f2099cb6d02721f1c09948578f8e2b9c09c8b690d9221366208b6a90930afc5b383c316d9211e00786e721f20f0c771403786a61fc432b803690431dc415247c782721f1c5aa8821057e02ac5b348219bfa21c43e38b55104240245b9482190422dac37a82bf191a2d9a410cb6f02722da421c885b001d1f1e3e38aca901f43f441c480387c23ed23ffce5d09291f2622887c8884f0db437d802d084e31cc8094139827221cc3ff47c78aee2d0a09cc1390f7f46b45b64139827233545b74139999a1ffc5808c970f8e003c573809516320d1c09c87c71b7a3dfc23887be8fff0afc5b347c78ff61f1a09cc3931dc60b9c1ed81388f93122c91047c798922dc23dfc2fd16d91ad61778c4280fb01f47a283ef1f76144c28b86b48f7b0a6c47281ec8f63232c23981448f330d345f7479786da400a3c6c39f055a106a1b1c36325f61e2c33184711be63dfa3c5c83f18de3a023c3cff108bd1e062768a09187d0d8e3c0847106c51e061b18fe50b191dbe03290c08edb19840668d048eb7198455a4753837e49723a8c7930e4d18f6239863c8e7f159c89f8180850701843a98283185d1c0679e91c48dcb31ac29546cf81a217b48f480668d87344c3c490c5002d1af60b485368d4f19bc392468f95fa416c595468587ee2e72323c08906ca360c679463d8ea21a6231cc1bf015118ce0968308880b44c44264105820a04440429131080a4412082c10519fe13043368fdd2226095494c828b0025187688e8dbe8bd7289c40d45e997562e3c6338b98820b044408287c7252238544e641058bd24a440b581691ffa04147ee45e9a522021c6d3816b1ffa04444f6410582220e644e684b913de041403344038f321e5c20145c98b36165c1ad85b704d901364a98c8f0b62206c40f85950b261ccc3988121088213f402c804c8b8339845ad45bf8bd6384463c875b1051164655383928b1f1bec737406f853209a201bc1b3131a323c6658d35061609b405e82f6806300dc018806e8b0f00c42c84459806211622b6c0311ddd154601891a08a9700dc0188dca8a4b00dc01885248a7f00c401b8bb28a0b00dc55e44e1806e00c467d44df806200dc5f644db80622fda255c0370062234a252c03112491256018889a890b00c47864479806200dc62643b180620ec2237c0371f3511ae018803712f910ee01880371a99102e01b80311dad004601b8010879700c401b8a20870300c488d437f806e00c48614377806e00c4775435b806e2a721a7c0370b0d0cc601b80311375085601b8214859300c401b82c8861b00c401b8f10861300c44b9408f806e023a06ec0370062037217fc03710f90be601b80311e810bde01b8880855300dc43c42a5806e00c45e3429b806e00c44544299806200dc4524291806e00c4445427f806e00c444f4077806e00c403b427b80622222137c03111410166018805884db00c444e426b80622faa134c0311131097e01b80311259090e0188bca83b32bb4575843915e1075e1da841c838b305c7a88aea83834b6459d41b1a5922e620d7cbab16762e545c58b250ca63bc2035c06b195d00ee42f88690075068e0b08568832700c401b891d05ce14ac74c83db18b22ebc0aa850501ba01dc05188fb04d5040e152827a807b1844600403ba37e005a01bca55006e075c539403986ca0be201bca551482040c520803714ce00e452a803b19a602ac01e41038aee296205bcc4b0ab100f62be8a5e8077) (q (ReplayFast.packedGroup 6 0xaac1458bd91d2e28941cb839b0fee05840278568855744a4664417f8ab605fc128c4f109c61c8a0bfc0250ab63e9c8959129072e33249488e9714f2157209dc4c31f3a138c2af4025804a0e447f587f91caa33dc0578998804b3fac01240838d1a418a012c13b07de003c89584a1070a020c0288e550cda12f41c787270e4a1d443b488310f06143c39480250d1a418c439841482770e1417e929313324aac2b385172559020e1c29305097e175c88985ad22520954418839d0fee2a6200dc2f50276006c08280831caa3fb40bf408386ce020c17a801b02761fe44038805055615642ae8d8522260d8c1b484530d561e2c2e9825121150da609d801b020a4a542b283fb0c450d8e332865f06c5020e00d8369100e1bec37e86f50ba5006e341801b010612820c2d2eb263d006e0c2907f06ce32b404583e905ea006c3fc866301661e3200dc19b1ca20e7c8cd83b9003506162ec82f5064213bc4878e4710e20612277c367195a176404a881700a2003c40884ef20c616d444d8a271049226e17a8e551fd631ba34fcc8f1c9e2dea2ecc5d9012a014434f89c506ce33a475683f7078b2dec68f83c51c9d226662080aa8d3f3ab4513413b913204ec17a83671be2303434f4899810612840198b5c912b3a4403347118cda1c44083839c8d3f3fac336878a827722544b6813b1be23fac336869e912b128401983229117189c8a2413b902e0f345bd8b5d102e0f3409d408390ce020a444c57d16f9221e1c98b3a9107003c5d5488184d640da06ec66f20ed001e65d82e70326001c06e46878bda1a1c977487d8cc6397a427c627109d0b9617282f68ec318043b0883690f306cc14a485f87de452242ac66704b63d3c949885910fe0074272838a87f321547f48cdb07f11e3e33381fd13aa360c8248f5f107e03948b4917c8923199c1eb83850f2612444ea86b703b61b045f045bf8d4a1aa432c848884e709cc16043cf90aa16fc42a83ce8903149c240471b87c2411a288c3b505de0c7418c836b03a50326337866d0e36144c28880c91e7500ee42f803b0c4e1e3c7ec403b90be380c01d442b8b5e15642d841bb85da0d7c642842b01ca06ea434c8e3228a219612d8626818303046d7485d826a006a42bcfdb0ac921360ed8f3090970a444a344e985ea0ff4274839e90931cc427c4831856e05ac28d80169053316468b80d90485023616f8bae80d3096c12a8069002e12cc873808c870b0fac1c247c985b20dac216479b8e6a09aa207c3e9081d1c5604b89b2888b21847e18c551daa1e6c00b440f990a0efc0b08bd287830bb40a285e104f221d422286450782103c46886bb993a040218ac3150ab50f06176814505b210b46c183c10e291a563298d6109bd15ce6f4829a85d341a4174832683df41a40f74051959601445b88581168515362748396865f0dac197451f8efe1f8a105cfcb041513ae2dd84ea845f147c1178b288a3f1aec2a68b1f0ae6205c95b87c70a3d15ce34a87c90dee153428f8573045e2ca47bf859108e20bf459047c9962a2b0c6469092845f2c54713822e8d770f3475046959d3a2ac458d454d958615346e186951d3a02ac58d4695962a2b0c6a79092845f08bc58d464f877a1fe22b9c5731d4117ce22d86768ae715cc37a8c8c8ae73a7458d83cd1c4e3d6440b8f871a95153658b8033079a15cc58d451f962e00cc5938b15102e0f342b78b1a89d720344b889d92329118e47c835a82bb14c429988751ed644cc640815d02fa335c76f433b86b23dea197c1cd220225dc34a8fcb08e200b48098c7302290bae03b890284f30d7c29985311b0635ba131cf590155086e83f8b90842b41fc3e44033806605065588c9481cf05043274033867632544398e3d0436325443982eb102e151c7138d6b001e18ac68f883100460e4c25880510a7616e46468d9309d61c0c0198d07144e2c842f586bb08c638a416f89d90bee18143018dc50a3e2a1403c8c010ace212c1f08645098e039c1a782990be6026c4ad84c9042a098c024421b921e09e410d854d15b909e6414805105d6151c64a8e27102e35ac13c89d9109214ec2a389351c7e0b7c418427985d63254487882900a214ec40b85471c4e35ac00790db1c5609e44268c411062151c38b832f1c7e0b7c49a88d711aa1fd44f3898b1336245c0aa8c351a3a31c462e82c91b210cbe2a3832e909b32542a382eb109331046388653065d20a62a38c95188229a2175cc9505d632546a78c951c4e003c19d8b2f0b2238e43e4cb2f1c4e198401292930f923de219dc095192906161b383e9030a0cf419d83b902c227bc199820889ff00ac013855489eb13d427f8e288447088c3c547cb8bf631a4499883b1f0a420c2ca814f09c11efe7c3865c827715cc09d46bb87ee371c2f5441d8cce1d5c35b86bb05f6066c3b48793210242f420e46839afe216c1b38ca9011632b428d90a88107020c1dd8184879b128406f8683079a02ac19743cd812a3d0c1e686ed1ce2178c6c046838ce6037c05583cd16ba0f3456983cd1d0d16360868398894312848c741e18ee607846c744a189421efc2c686830f8f36043c08cdc8f7f39cc04a8b808eab333c14c8a6c8d071634378915e82d315942b481690d051c4e233867a8dbf012402c895e8b1b128456c8b51015615f45c0417f82260ccc651403586fa) (ReplayFast.packedGroup 6 0x2b4c0f2801b07260d348488b091efe000c22f89111a810086023896a8037013401280370042006c3e34025806e008401288670bdd009604180370042006c1178375094200cc0128b5f20aa2d6c5728b5902660cc457f4025806e009425080210166389c00780d505962e4206ac025173502ce01b80d50166014408280e90042006c6c08d0b1efa186c1c240e98042006c17792910a6e15a42258f7e81ab00dc010885b0bdd02ce01283f70942289c01086e7001e013c8314083921e013480484a1004200dc1318025144e0fdc1be805106e201ec041800e806f00dc026c0251ce100de01b84710aba36143318db920c900de8d380372522009402692ab0ab602cc03081431f2902ce02692ab0166157494892f7132a323489640b3809a4aac2ad855d25220084012801b12b20acc7be8417100101360108f74806f00848d380af016645ea010c0210e52013432f80371e3211c4949404d804a008451384a10e523512010c021006e013426885068043370c06a8051009a134401b91e503aa0094010875d020a006c76e8fd7220610142b487db091e444c926855881ab00941fb80d509a203a41e284a081d300dc8f284d100361e7c70a83eb22ba3ee206acd4f113200da027c5fb229a3c82026c01b006e0bbc14987f9077a3b7201bc0370066128406f83cd0962009443383bb189204e2025c9011ed900de5ae8025809a009401b86ed1bf100de0268215004b01341e68033004a0c8c0268873009a0f34019802516b2041c5ad80370f261e540278ab1002e01341e68033004a2b9400d84b1027a2d7c36d872b1c4e003c1e1822f15fe1ecc1a390d707420e140bd80130862012c0328f8f01aa192a027c025009a0f34019810716b600dc3ca8793002e2d64572801b096204f45af86db0e56389c0078667045e040c6dc8aff0f660d1c86b83a1070a3a7a01bc01b004a01341e68033020e2d6c3338b59006e097412d86d9009e1ae400d80250962013409e810304b60f340198ae516be1b6c3958e27001e199c1178db915fe1ecc1a390d707424a4c3fc848d071e308c00b4037809a0f34019802516b22b9400d84b1020e2d6c09e8b5f0db61cac713800f0cce284c117884707861c7c39384e521d21d9c35f82671682076c0af83470366435c1d78ac9008e03a41128efd0cf200dc475415f809a0f3401980251d922bfa09ec6670efe21bc37882d50d6e0bcc35c4107809a0f340198e27001e00945ac843915ca1b2400d882f142608bc258884715622bfc3d98b4105be0d1c4048ac9075e0eb402380e90ef2331447480db18720b2482e404d804a12c4028801b045e0dd408384a1006620345098b5706462b940d1804d16b204f43298aff0f660b7c1a3833116be41c40078809075e0eb4282898d191e332c68a89551f823d942a1826900b20aa449e84db0afa119a026c1a30d36041c2508033004a0c8c330815f235a003c02687690ed61c7c06e8b5f04aa31140e88286809b041c2508033004a0c8c00d81a3105e08bc5728a13096201444068621106e279c4f28d8704a21b0437b86a91b222d7c3f7804c84a3469c08384a10066009419181a30d36057c33086910d2636ec67b825103a1068e08384a1006600941918b57096216c4028801b16b60da4007862103461bb420e83910ed21a343948f1908960bf21c8c6ed0cce37846d082f38db243a439341a3804a12c408384a100662d6c1b4800f0c422d5c028880d16b20bcc0d180dd25d61ca48a689e486d31e446bf41a3804a041c250803316b62d6400d8323034602141038667004a041c250803316ae12c402891ad001e4a4c8be82f38ed21dfc346872b16bd068e3338107094200cc01283230962006c8d69293091e0bcc2b280890f4904f608384a10066009419182ef076a34c494785cb012e3cea083cd451fd6300c5ec81070ff22f644338bc1026e1d1460180df06d21c3c1cd82b7080604f43869291004a068c3d34369a522006c7f58c03004a219c5e08e0d17b204dc1c4810722fa0da21c4c6d910820e6a1b4c02510ce38343a280df1e4d068e24793091dfd04f628d8d9c820f1fdc388404fa4121ada012c04f004a006c7f5813d0346041c1c841a39b0a018c238844b187d04f609e8feb009e00940d1806722e60da41c48391a522367c94943898346019c8b98e5505de41921b4c0af1caa19b425b89b484a31fdc948844d2531068e012813d076e05fe12a839707361fdc948929917ce11440d1413d809e009438581310e1e3e4c6dc9293073604f40338bd91d2e28947f38e3b089602ac2b2859f0edd04f60308fa70501013e0128d97009e095412d817f04a21fdc948838906c604c40338d85089615946eb813c86c71c745de84b7215d04f6895836908da29e45de836300ce21c42ad813d10021f4c49143698ab2387427884e30e390d8e895846d14f22ef403388711f221f4c400425180361fe43338d81004a09441cc804f04aa050c03384ed0aba013c012825504a20e640a1806709da1fe43338e551a1e3dfa128c04f004a365c72a8255020e02bc0338eb3004a365c72a80af0ab505fe12d8255020a348488980170a2627fc61583951ca9013e0128d97009e05fc3fb92f1252105fe72a8113073d013e0128d9702fe013c72a80af073d013e02787f725221c9c2268558809f00947d3825100ce))))) (q (q (q (ReplayFast.packedGroup 6 0x19c00b900f1d8100ce40580a0804b0054050880b002600d400f80328033001400a91d5008a415440580248027005472b8019098231f402585ab1016220c0628c7d0982004a00cc0151cae4a4400c808107320e746fd82551352328c0b581670b5a379c05c40198032202c00a80a08033013400a8e57076e44a425c8db5003230aa026c0151cae4a4402684bf0e320e7c12788310acd01362d680151cae4a44418839f04b644c2025c0151cae130463e85ab0032004e0098e7e803300145d49051222647ca009c51b0cda095494c828b0736004c15b8018806b005472b810b0b42012c089866d006a013475d8c06809b001400a8e570096044c01a8b8d0cda16840888ba91f66101c02680190f2a0adc9698b970e5213c43b3804f200e1d6450887fd05ea2f52027c7eb138627244c6899b0cee115c6b8404d800a005472b804b022600d45d481111f66101c5d28769171a19b42d0810b0fd61e4c28c8b97013a275c22b84ed00ce4a6414282890e5219dc4c58991131a30e44e489ad0d4a1ff43dd81db068a085c11c8af4809700142d080151cae04440858bad0fd62ea417d825d0cde36d435387691f661ca42789007019a2e940338759171a101c144903103b6335c5298b9719c2265c6c3898d135e19dc3dc849f16a100d6088810b098219b46868ff325a6019c25780168067005472b8113000a13045d492d7238100960028015175a2ea42b892d71125006e12d83fb1799003e5ce8005804a2ac4007801b16f20134002401b804a0174019400f812a00940198ab1000a006c1c9869b017e084401a87030096003c0a18b7d01c612d44f38f011be608ba007c00f012a009455880051112025400280bf04221a6c01a8703004a2ac4025800f02661dac41b89e70afa038a025c02506da1fec03d8882806b25d4012400f804a0db401a8807012a001405f82110d361c0c055800f15aa00945588acd13f61dac36a81330036128406f814300a208c4025804e817f1a6c01280bf01561e8404a8025157e4b8c6a440df812a00cc012815f1a9102fe012836d00f60094558800511de00941b6869b006a201404a8ab1000a109c2be90628157424401240959ba20092025c9e713ca1cc46c388a702d100d63d0802480670f4c5588025803602541e680350066389c0258873004a32649364095806a0f4a041c2130305012e6e18024806b00d4012801b0726370c055804b0942402432e84cb07f1012e01a80251b8602ac00d804b002a01448d68fd30c5201ec76e8a2707ee347c6f183450176001400d83931b36485c4318b02809700d40128dc30156006c1c984d10cb900d6012801b07261bb46a7803510b6330c32e40359892009600d8393004a005401a890f00962cbc32e404b804a005401a8a69121e006c1c9804b0b9e1972025c025010629a201ac025003602fc02591f1006a1db42ce860c806b02fc06f8025003600540078a69012a045c2508133072626942f7813d0c32279401a823481bf00945348681120d02fe012811709420054007813300360e4c04a931f161218644f2404b804a0054007801b00950256012801b0bee47c2025c80719860d9c2c8402580964914025809524aa486c315802500360e4c3df804b000a15f46a440958036012c3158025001e08bc02885fb07263dfc6c0845f0f0e13b406b91fd08ee3e1c04a84a11dea432204ac01b07260f6c09980df225631d41fb8345217220f2012d1ad0c5208bc0128b90809702fc3fd804b16ae2de404a8883004a18a4117409580360e4c419809524aa313c90d90631f0e3fda04ac01b072608bc1ed826516062b347bf834908be035c1948911000604e4250404b817e012c04a8b5a809702fc04a80e916be2cbc4878d1d009503a61e688171c4e21cc00d87ab0332325c936404b817e2b2400d8393079a2bfc00188eb074e0b84713800f10e60144002813316be2cbc48785c116b22b9425487b3008e0d4c4048905044a26f411788d703be3eb4231804a812b389c007887300360e4c4028801012a36041b88f7f1bc617843c08471253e4a9a05fc033079a3252002c01b072600145a0803309420f3406f8117169a014481180bf001e17c40a08afd03462d243b5865d21be1d2c07441a380360e4c0a08005168200cc1e684a1017e49dc32e4141800a05045a04199894200cc82a413d80363fdc1c94005800a02fe8d68b4a800b283c099800f017e2d140028dd106da1e845a6880709421b0409e8b491cde1dac7c38ae3028620dc4f389e513d2361c6ed88a70902057c02881698b6a254c647813300360e4c5258c6104da317c1ad859506f23454205415f86da11240688807096a448c15941438bee17ec28a8050827b003c002805d86da201c3cb86f503320172002c0bf15fa04f443388710286201c00d8393000a3a542c7414380360e4c57e813d10ce128400189e512220d145028f38827b006c1c98afd017e20141b88004817f04cc00d8393079a0254558822f1bc62bf456383db069202fa09cd12b16f504ce00d83930ff620544098051002a220a083c667181a43c424781a9066e15a2082c01500a103a63298b4681ab17242d985968167159435e85688107006c516405d9d6e05a2026c57d15a100de2ff805c804b46b4012807b06e22bba012d1ad004a128406f821110a220041e78702804b) (q (ReplayFast.packedGroup 6 0x96620b832921e601441c8816504b1123619d838488f7390c23d865905ed11ee72186a50d4607ac2554479900620dc1a7883888c70b4c1db825523d5117e03a860688ab3d3c33380dd0e3a0cec1988329070a005c229d1290065114694883f4889f1dcc410443f90063a0c4108836882f199c3c9843e84e714a413986cc8693105c4ab83490189096600b8259044911363b982c0889704c463c44499f42156221fc33b0e3910ae32f8d12884f019c085838e883b0cec1b6c36d0721106e1db83b91479105e4ab811682970ca41c8408f8296023a125c10b00a103065cd80c1166d0696067882d034a092c51e433da41e4c4419e441582260e3a207c669235d103632f86eb0d8510262498cc110fa15740e79064880b17942f087010ace159471b8181080a3f12203c34b06ce019a15ac2d1056a1f92202c6eb1b11100e023834d044d10060888371071d0ffe2bb80be86930d2405f43fb8df20fea035c2d900d50ff633184710d210fee0e68cf90d0e1a62111cd7904450fe61b98337002d0fde1a980be879f0e449098050879b0d6c136405b8f3a016c57843c58c2600f45fe8401002d0f0e2bd846687832ef413143bd8cda11521ddcbf103422c221cfc30106ae08540018ad8840719ac1018c4687371eec26a87c0858b0d1c1c8403180621f0a0a6c14d05890d8e336836281a71b24069400185c60002034c7f300d10c4e3368312806b037401a439580c23fca00ec58900390e4e2c484c28233162408c40518b5601421c8c5a500a10e3e2d380508227044c028438d897601421bec5d700a10de62ed80508217042c0284111822201421b9c61f00a10dc6307805086db182c02843698c1201421b3c5d500a10d2e2e88050868f173c028433b897e014219bc61b00a10cc62608050865312e402842fd902e004c74442fb902e004c40f42f3902e004c5e242d58cd2007c2478756806300a401840d38016034a000c00109b501a63f68068811b0d2c04641e187c20782165c7eb12250b26540853e858f203450042b99eca11e2159c36b07810ac64068db6855b142c29a428b81fa038a144cee501890a1e16380e2850b07fc60441cb8df2072a140c6e9067501b626c806c84fb019413e42659bae486207fc3f101fd098e336840c84c319a48be41d785de075a12bc2f507f9032e1af80ca84a3197c51a424f86c23afa11cc66713a908c61b58ed8845f199c4c142258cce21620c3c277030d048e3a48122834b19940d24217998e1d920b4c03b02d1085689a88868427407407141ff9d8e220a0efcecd027507465da80c4838335b409d41a38f12068a0d7c5a900a106a62d6805083471bcc66f87f71ffd067e36586a48337204c41d4005800a17a203ec00500f9066600281c0830700142c3416b800a06ba0b4c0050fad059e0028f7282c300142ee4115800a04520afc0051bb10546002843e828700148ea4141800a4a2209ec005248500be002802e827700145794139800a2dfa09ac005145d04ce0028372822f00145924101800a2e8a074c00510ed038e0028ba881bf00145a740cd800a2d82062c005161902fe0028ad6815f001438340ab800a2e52053c0050dfd02860028b8a813b00143844095800a1c12048c005176102064c6807b8ab2115c88a406b805a08ea034c5930b320544053405d961e16d4581404f819e0404930855c809b189c4218e5a80330014725401580960ffc17a801500320214026834303fe0ab41028397073e359409a801c809b0064044804b07fe0bd400a801309d20ab41588257211a45141a28c6f229e37c4309844f001e10ac8e085eb13b232f402e401985ea00541ff804f009a35d400c404d883601342a6404f9d86013a02ec7fd1c461b146f2404f85ea0ffc1a187f9033e0824359888a80970ffc17a804b0686013c72888e3055a01746bb820880bb012c761404f85ea0ffc0258343009e066c156838d0835013e17a83ff073e012c02786270acd013e025813505ea0ffc1a1801501120214102801d2449012e0258c6f0cc637c2026c41b04c201840b04019a3360062025c2f5182900661cb885d073d004e009887b002a46ca009c00500260144406806b003243e43e28ba916a23b542bd8bce808b115c5504033a5221632012d19b04ba038200cc01321f201ac0198025003219b4432871e80330064019801300d643e49488dd30c4d0066002803300260144406802500322ea403590f9006a19b405786250c4e184c12d8723027647ca01ac71f00d21c72019c01321f22ae40354025800a004c87c8051101a009423d806b088a3d345e740258e52004c03590f9004a4514002801321f201ac17a8051101a2ea43f5840f058e419c31340258026014440680250e522c9c01a80050066349c0098051101a2e345d4881500d643e43f687eb17fa005c12d86b510aa2c3c1638b9706960b345dd82b91382076c5ee8c6706560c9c0a9825e806b004c01990f90112213a019c01300d60fbc87c4025800a004c028880d175201ac87c80911e962f3a00cc01300d643e41f78d968027005472b8013004a4a44089825d0cde00643938c83097e0e1200cc0150066004c00a8e57004a044c9488111021600d400c8d0d008900660098035002a395c0888fb3004a044c948810b008a1c342d29171081239041458281003101163378e131da6) (ReplayFast.packedGroup 6 0x159c301848f25d603820c7c01318d20b6443a829d103620742dd83a104d600f40c785f70c0618142b382a51a360a3c00b418f80260b643798dad10761da41eb90d50942063c88f81fb00d50a763798729144e1dfc86a424788962e940848589164e045412391c084cf00cc00b424788962e940ff824721fe1d0c5cf424788962e943798bb9089107fe22582d90de621d486a87e916a21da43c486dd1c021ff43728b3c821304240b6c4ed168d0426225801313e204540b68bad15ee07fc0d9810913fa36fc1c687f10b5e07c622b852104310426009844b175a2bdc07789c3131a2e843338ba70efe1ca438e84a7191e34d42a78a371ca609bc48189c9112206cc2a38f6d16a6004c07789c3131a323c69a854f1ca609ec462826d12a6332c08481b31dfa011c171800104320c1c1ad88191a6505b64f8811502da07c40e280130d36151c3fe8dbf138616bc2da8c8f000620741d0800b15d22b845788aef0efe21d401e8319040e15942b38645091e4aac29984770ac1081e43a8a5b1bad002e0098dbf0b7a1ff44e1898d150216ec647854f04da24e4137890311ce09a413589c117ba31a44e4889112a6332c0d989fd00160a543f7801114fa32ac152809f0c06356c6d641f1889605b44f8821315ea366414387fd071a1fbc3f88b9f0cae19544e1845704322484123844b0176084c3fe89c118d2270c48e8af5040e07c2123c44b08c22d42103c44b0026084c3fe89c117ba31a434d811504ce0e8c59e8d67170217ec7568b2714fa35641bf41f18896004c0948a3304de09a447d892705520ecc04f8747070620e414e824682db004c39489f10d3604542a381c50ffa07c44e189c91382272c4c68c8f199622446348bdd130200ac07e8a270e6e1cd40018e530b4a199c135822115e22b7c570877f14fa3d3c06e803508760a9410383d709e6333c301801702da2ba42da86350afe15b20b6c2611bae05ec070816c8443004c39b87fd1386323c729873504de240c161826d1272239c13589c117ba31a44e48891199626340d9800b04423e2453e81dd10320a941ad860306fd07c600983210e5227c434d81150a8e1ff44e189c9138226346478ccb112231a401580fd1ca6289c39b8735000609bc13688e7120624bc4d38939001607c457485fb190e1d8465a41f1861e2bc2005c1b3052a0b0c11081f10016000432b8ecb0e250c3e43a877f0cce2b8417a83e9006a3d3c38e89b30aa621ac259841f067903f622580fc825704ac096830e8bbb14c42c8c17d0b21176e0968679123e09d418445d985a2005a2ebc0c507ee04ea2eac2df02aa200c2e845d3875a06d44b445d180260a942278ccf0b99173e2e7851b001d173e756800e8b931b342df45c1843212b42cdc09f0c0a166a2d9c1a10b3d0e6e0098075201a0e6a2d8c0130d2916b60d681828b1300b42c445ab8efe11522d4c3ad036a435a257c0130eee3cda0fcc013075e324c095811c8217042c74b84ae831321d416c836507e643bc7d981f90312476a2d3c003166d1696009808d10f22b7a2d0c3690acd103e198840e8b230ee42c8459f88962e7a0d1c87505b20d941f981a28b130b643798d428027112c009442f870a005c0bd842e8a9b15342c4459d8dc2037a219c1ab04410fce0bd83f3086516461c284308897112c00c458f9b2a16364fe8aee8b13199c64d4587943a1ef22bbcd83067915c614d835b08d515a65ef8b088a9b02740ca453f87f2044229bc6670ff202cc7e5411189820e3c08880168a6b0e441c7902b251914b681583908a37199c68385198ff202ce24780b28897112c08a451797ca0702225c5e310da3e2c22588268a2b2c8c5858b9305be3bb2289c03d0e7d143e0f48c04899717e4265450b97b614b2015c02b004e00a48138a028a0f0da4262cdf11916159a0d7c4c5035d13f6408860309fa164a278c3690ac90e6e1cd84f08317062c0f6450583663dda278c6df0f810b9612e803285c70b8c172440b85c20d6c20588f71bba09b2277c57b091113b62c08ace88831cb46ab4377801211041bb44e996ee1b745a244e798c617ca272c32900a212be25781111f65138e2af885300a1136e429902d0e490e36486867c855b139c156436d871a0db218ec0bf0afa04e208cc6bb00cd02e672a8d0f0639018e03182ed0ea6157c2368c6f13c602e481a811889a320442fd8dac899717f4152437b8fe60dec2ca44c3912e0e42260c33b07210c6600f8ebd1b6a018c1c940e780ce039c18c44bf82fa106497444bd9f96414c06744bb8fee19bc3368a3e863f38c41e7831e8973073477d87b082cb01441c881651be912d601a8bd2832f11b416c86f3032e1f8a258c3b5082e3d3c1c2801702223702257c10b077a3af408944ab92de1c721dec3310cda1c720b3cce51c8611fc24182a901360cc45de83bc80a70f843bb81eb101d00de0098653006e038c16f81350b6a17ec77a84ab00a60ebc729816713b2274c3bb893518d2150c2a08e8303060a9412181ad114623d412444ab8bf6194c2578037095627644f382b11d063e1403744ab8ca612bc03c84ab0e6e06d433c44ab85be194c49a8ef504de09b425588fb06b61ddc12481ad03d222b2257cf6517863fba255c5fb0d1a20dc4f38d870ca61b1c39a89351c860f32254c7ad059e3c5c28f44a18cd637aa24fc003219d))) (q (ReplayFast.packedGroup 6 0xebc1238f650af609bc1358b2b120627140a68b150f8618bc21f4247802628ec39586d7042232842a889c50b9a1f0c58d87730ee2053453e82ea816f151c5c3844b00261eac8ee82110dae0bcc5db80b70b8a270c4e489c10b8e263464780031bb631a42638a3b04de09ac481814d0f8618bc21f82e8816f112c00987ab23ba084436b82f3176e270c4e489c1131a323c0018ddb18d22f742638a3b23ee176c31987f109a617343e182e90ee61dc40a6815505d5008e01180b71c4507fe3948731054e051c0ff40b78026008c4f8800d074634b43fe89c3191e28ec4c68041022a151c39582f3048e2a0440e8633075e09b449c857b061d008e22583a3022a010400687ab13e2151c31583470766199c011833106da0e4402883710822005c38e872710fe096c84340238026112c333862b1a5a1ff44e18c8f14761eac01180b7143e2ccc2009291082207fc3948dbf103a18cc2648414816f004c22586670c5634b43fe89c3191e28ec4c687ab00461cac1798a81103a18cc26484d31a6a267c5708769016e4a4420aca610ece0cec1c28a308767112c0098d2d0ffa270c6478a3b131a1eac08a854723ba47dc2f584c70c66135c65243a3889607c48e0428b88960a2a0f8c04103e10e362258b50808300344f881150a8e01041c683a31c46004c36b872b05e62edc1c385b50b7a270c4e489c11436323c6ed8c6917ba28ec650826b138a175458d43a3802634b43fe8d2b070e270c4c68c8f1ca628ec1d9872b150246ac1d1826907062ba21d9c0130ffa272c4c089c118d2270c1c38a1f16ee09ac2da85fb09a2453422787af1aa10e8e8d5808c871b0104086c44b2381010600687ab13e205843fe89c3021a000c020838d1666084c5c3438d80260104108800d0f560584086838713e21ff44e18c8f1476394c00189c117ba31a44e48ddb131a1cac540826b11fe05343dd844f14fa0ba43c7821316250ba659b89c516410106086800d0f5605844f88115013a0ba4009800d0f5602740b0810d070e27c43fe89c3191e28ec72989c117ba31a46958a1f15d62e1c3338269007a290c0208b1d254607840aa8298870f004c39885bb1b7d0ba600987fd1386323c51d8e5313822f7463489c91bb62634695862b0a8e1cac179808d150216ec135826911fe0ba43338383029a1eec01e8a43089e010453e8ade8707004c4a587fd1386263454089c118d227244488953036627f414a8efd0fde1fc400885c105310ba600987fd1386323c729898d150209a44a589c118d22724448895315de0e1c0d989fd08b60a543f787f1002212b428e859b04310436225800d0f5605843fe859f021a27043c78b27194e084c59e42679bae1592109c78f0a3500965dc822f2522375c00b80250acd04362258b8d001a1eac0b089f1013a366491b8b9f0896199c01e8bb914860e149488041164e3e241d08399072e3904086825b22b901063338e3708220102046c6d7011904261ad8954811b004c3fe89c3191e28ec72989c91bb62634695872b05e62a042dd826f04d609b4481895d1272012471285cd0f8606cc226400d8212023400641ff882e3aa2046c08d03e304540b6c369068e130a0b4c7f103e10426046810902d22e240b68e2282d3042404689f102d200620efc01307b6425465d82e90ae505a608a834702d205b41b4803d09e2058424787fd1386000c59c8b9b070a1054411853e835f0cc4393416d822a0d1c379858910ea0da401e817917721684322869d0a6606ba0b4c44b022a0d1c5d286f30b122c9c0ff836902f22ee42b38a171f4205a2084c16d0896004c04689f10d3604542a3810903be347c5d28a2b151a2bc45be87fd0366270c4e489c1131a323c4488c690a9e091c17e8295173609a4137826d1346240c49c87611eda0a642ff88370ed211543948f6f094638920efc1090cba045404689f10426099c0e280130a8e1ff46df89c3131a323c540854f103a091c1d781df061209b40d9857b12723892187c5f51c49099e3948a270b5639e2109c44b0cba045404689f104262bd459e87fd1386263413382871ede1fc45cf8457043216ac05d8e9706f2157a133c44b167a1ca42d58b9e848f004c7b28d3515d1042608a808d068e042443a83690aca159c3228649091e14cc0be847702d306042b041098896004c08a808d068e18ac4f885471a3e2e945158a8d15e21ff40d989c3131a323c665854f1a6a2e6c05b872913f204ac18440b788aa3d3c208837102210236084808d1712388c0bc8b86811b04240468ba702d22e82046c08d021200643fe86dd02c205e45a5408d848e27c408480b720e602dc4e18c8f0de60b6404684e9053a393a046c01305b2162437980b71386323c2a78e5313822f746348ccb131a00ac14e881b103a393c65085bb07422c6c13582df011a29f45bd82a509221dfc1178d9709e61ed4133429d8e5212a4513418f944e1a7a05bc0131386323c2a789c117ba31a405b86c10dba05840098e530b120b6443a829d103620742dd83a1141e1a3c58a826b011a29f415284f30c060e1441b84310ed205f486a8e97169502de009844b1386323c2a78e5313822f7463480031996263408a802b031e2ce45cd89c50cce2c8c0468a7d007a0c3c40d85af0b7609ac15286031b5a1da405b430f80261ca439a8f4f04d6005c6eb82a50aca) (q (ReplayFast.packedGroup 6 0x2c0c36285b107623a0c6498af90b5e017429f810b0665091e006800b1bc908ce0098dad25d61da404d83310e4e06a412d83f88117002c04541858afe413a045c44b0bbd0206009844b172e1b143fe89c3131a194c77b8955167a0b7c593836507d2278c855808b195a076c0728c67002e1da45cf802384c6115c87a8bbc8017020408a800d00160eec01186c50c56151c43081850c26263c19286c5131a000c67e8b390d8a08b20c4c0130a2a1cac48541858b66002a040c03b0015008e0d08b908017112c315800d022a151c0058023010202444d287fd1386263467e8189045a06145d3422d8026194c3fe89c3191e153c4c6872b05e6242c65c881d123e06b409683cd0c650616225818901221ff44e18003218e27045ee8c691392266c21c8b9b030a0d1c1b4853f0722096c1f58331065208869488a64830b004c22580910006431c647854f131a33f472981850b610626009844b0a8e18ac04887fd1386263467e8003218e323c2a789c118d227246ed821117262e645c8872b05e6207409681890612176c2a884c90ca217343e18769029a298447e8331067600441c28d9701350626009844b17260bcc04887fd1386323c395881d025a2e6400190c70a9e263467e89c117ba31a44e48ddb04220e1c137826b120605343dd844f030b051c3028a7d030a352c7358264810340ec0c486c50102002c011800d022a1ff44e1898d19fa042400986c50ca61ff44e1898d191e07c44e08c691392266c6b082d910ea07544f88e5309be051c3028fb310760f5c4c2815103ff476c435853304b60aaa0f8c0130e6e207413a867883ab004c36287fd138231a44e4899b138607541d58fbe83ab004c64783a90d8a194c6b0874f09be0c3479a4189801a05a656885811691054674b85e502fa0ee410387d482570bd407f82668103004c0118a27022a04ac3628dbf0ffa16bc04089c2825700345c84109868e0da429684f0816f0b641b2805721de40ac0d3803f0bce30ca02bc5651bae34f4885402388960034587800b022a112c0098b970d8a1ff45d689c91336167c0118ba51f0626e44988dac8047112c5a8816d0026112c3d58b970ca61b143fe89c118d227244cd8d61095e2f744e18ccb131a015c619867b1dfa1ca426c8023028e29f430280b701062c9c41d8233045a0f7c0458b3c8047112c519829105362684171802280af112c00987ab12a626345cb86530d8a28cc0d381ad016e09fc14d8057118a0d6c02a8461123e255477b8069099e19da05bc01308960b6443a8a7d0c0a2c9c41d836503120f5c3a083d480af112c00981b5035a26345cb865314660a4414d89a106b61cec4aa84e705c5008e88c873a801727c402b8023001a045400580130f46270c4c68b9915ee06cc65c8ba71a7e1ca47e0911d191e34d40018b3f0a9e33f44e4899b112202dc729826b11fe3db404a8b530106126471b8284816f0d1c200808d812a020a005c1150a8e0034315911d0046015c4f887a3138626346478ccb19fa002c046843915e206cc7e0845713822f7463489c9133602dc1a38558816f004c225811508722bc44c681b31f82115c32989fd0e52000c8638c8f0a9e447467e8e530b62051c53e86051a9606140ea82650fb6271a046c0130a9e2e4c576872b05e606cc69a812b061209a469583830119002e006811500261e8c4e18c8f0a9e44744c68cfd138231a44e4899b0c56151c43a800b0ca635843a780b7012a020c3948e971b7e30cc731811b061206b4181810904d902de0098c8f0a9e051c0bd861509be19247298346810721d47d987df0fc214c42ec400b8f5644743d189c3131a33f44e08c69139222442a38aed03660a540b682210015015e011800d1612289c2c740238896004c0068b970ca62eb457a8b0f223a04543d18287138627244e0898d1996266c63484af1ac2167c0118ba500ae3e0c6368c571b5a055c270402388962c3c57a8b971b323f0426c87ab00462cf422b87291466129416f8b271c6e3ecc06e82651c760cca011c44b1466008c78484848083076c035402b85be32ac0948306801b00ac711802b001a010401d8b89010605443fe408388962e343c883bb1386000c1e28b3280832e1c015c013001a0eec08288330d3601043d586d7176e270c4e489c1131a323c6658ddb17ba00ac041872b070e28ec8d58e53103a09a41d0844519422dec1f787911c8205a410889c5016e2c6a0b4cae913fa004404d809d0f69020e22591c1001a19d42cf40418032003401d86751735008e1d28468801b112c009869b022a27c40068023175a2e3c36b872b05e62edc4e189c91382263464780031bb62f7451d881d167e0ebc02084d309ae34d448f85cd0f8619f457b87f1052e020c4e282c1165223f4193906b1252054c1f340418026112c5d68bb71386000c59f8c8f147627045ee89c91bb6263451b86d705e616bc395869b00822bdc4e28b29016f0b7c05b87ff0f7502de13789a71d0a125427d877c80833dbc0b489fc804700344f8811500820e8c011821103e202dc123815100262ddc50f87fd138627244e08c8f0006376c6348a3b05fa2ccc6188b470a520ba40ff8dbf1aba171424a42e98026415a123c013022a27c400680410746008c0f882110a8e1b5c39582f3176e270c4e489c1131a323c0018ddb18d22f742638a3b103a) (ReplayFast.packedGroup 6 0x4c0058b8f171a00345c287fd138231a48418b051386000c5998bdd022a1eac50f8b870586042c01591291bf62c7495180230e36055432886590cb60a9417f809b055608ca015c2c30216154a011c44b00162e343fe89c3191e00345c28b05022a151c58e92a300460eb473182771f11008e009844b171a1ff44e18955138231a4841871b17ba055413f8a1d0532232415288db116a323c17e89cb130227244cd889119960a9c23785c513f2135401181b9030a32aa011cff503ca089c31a832b01d605d2005c44b001a002c011810500562e5c5bc85b505e600ec5c9402b88960174045800b1702003401183bb022a112c0098547020a167c36287fd138626345d282f119fa2474665865302ce01540158b3d05c2354c4aa8d150002102a015c44b002604142db80550d8a1ff44e1898d05e2272c4c089c91336254c665865301022c9c16f867f0056255468a81ad0a860d6c17f894f0996049408e8121024e035466c8634824b004c2db8055024a047c31a852301a9059e22580130d8a1ff44e1898d174a0bc467e89c91336376c32981050a8e167c0c482e112aa150c0c585270e5a45bc0b3418b80261b143fe89c305c234543298955131a0bc448e826d081624e40d683c30cf506262258013167a263417886530d8a04140408b2705be19fc4aa854301ca149c396816793fa0b2424d87c281cb0b7c329826d04de0d6c47d81ad0a1d020670286c50102108c44d8cac81171b14006800b00ba1ff44e1898d19fa008c1dd8105022a151c0c7808b045a2df2045c0130776041436287fd1386323c7298653131a07c400189c117ba27244cd85b503da46ac960881f04da09bc1d088fb0102062459187f306b606b40f48e43064e0644151824881030bd443487690f8a213482e405d8076008e2258013001600340118e770122418c4d287fd138627046478c6917ba01745cb8b9303da000c2a782fd0e560bcc8d58c31218e20742d783a1172214fc0098089051e096c7aa825714fa2c7a02ec44b0026002c0118e77001a02443fe89c118d227244cd84af0ca635846ed89c3134a418c02e925f174a36b441c897b0c020a6414888fd128602041ba84e105be315c4aa82730a790206009844b0016003401180910ffa27244cd89c118d239dc3298d61095e418c08a8547134a017492f8dad0c0209fc2688ba5033e20e48e690c7042202041ed858680bb39dc21c90728047002c00681150116091c02e818b17061b140f687fd1386323c17e8003167e194c4c681f119fa27045ee89c9133622440db80e502ce2bdc0028b2900462e82002ce8503d600120b3c65303662f8a072c6530d8a1ff44e1898d191e07c417e81ed04de269c49788fb04da09a40018ba10026194c36287fd1386255445b8b3f13822f744e4899b199626343d585470492086457b8023165203941eb8385064e355427981e9014a1dec73282f681cb1b1407283e7064e35540f480a506b60bdc08582c3086e1142072c9410ca61eac0a380731f661dec6cb86a31c86110c244835b0552059c04d8e9706620de4125402387d23b0c0728fb3004507b600987350b8a36fa0dbc2df16520fa416e86c50ffa270c4c68cfd1392266c448865304da09bc13582e3134e10dc7c08af7174206cc5f184370d8a1ff44e4899b036e0a942438e0b19ca076c3b483431b2e31ba0dbc7ab028e01cc7d9877b1b2e00146378e7a8317004c36287fd1386000c329898d191e07c40068cfd138231a44e4899b12a6332c00581150a8e1d3c6b08da5036e0bf42d8826d04de016413d82690c023a0c45b88e5128223ec4a8883b0492053c0c58219050e28740f68e0b088613ba143c0130a8216d4256859684331fcc10c8287209d062e009811500161b143fe800d1386263467e8653191e07c4001874f138231a44e4899b1ac236940db82fd0b621804741883b07ae09b44a088e512aa0b74171843705120a54108818b1c1611fc24187b7222a289c183874d1bc50a5600982dd022a20ec1eb8c9f052a0c1e08583f505870df43a084e4852b289c2c64289802616d43e541b780261b143fe89c9133627046348da513861d3c0018653131a323c0f88bdd19962cc45bd81b703f225542d8826f04d2051c53e88fb1f662c6c1248acd07d20a1c574802386ca006c4f18023002d0a1e0d98e071f823a3c21e82a8836f004c36287fd1386000c5988653131a323c0f889c118d227244cd889105be2c6c0db83af1ca6324c08585af066614fa0dbc2df1636000c59883e905ba36943a786c50f5616c4136826f028e0b8c4818fb3086e0b0c6cb8c6f1d860d0c2828ae880bb004c04582470d8a194c00587fd1386263464781f1001a33f44e5898113822f7463489c91336254c3d581150a8e2c44581874f1ac2369414387f300ba31842e38afb0bd6207c1d08121024e0a5408589b315f20554152827f0512236c49b8a1d042206dc33d843d07850aae19885f703510a2657c87f315ba0a240f2832b088602942a242958026171c2fd85410b2e18d4256857b0a150a1e009800b16062c4412386c5001a1ff44e1898d19fa270464786530116255416e805d18c2171c57d85eb103e0e8454a827582160e647d2838507f2099e19d81a880bb2c0c58886c50ca61ff44e1898d191e07c44e08c691392266c2d88c3715f62c24009844b0e9e)))) (q (q (ReplayFast.packedGroup 6 0x16bc29f414f83f61e541f5825b17e9010607181010e562fcc0018a7113b224444d689e5027601e4020878f0d0a357c06f40419106038c21c872b022e30dc7de81de8047002c08a80a10046049405588830d82053c0208887001e1b04333877f0f5a00ac689859d0f6a0e1418c813b05b208bc167845322b9010600580c50142038c001891120b627644848c3b148e069c09d8589022e010484a414f8142038c2ce829d0275049636380de823f0bd476180ff2621046e0398171110218d2011c00b001e002c08a80a1004602ac4418139018a038c114802b0b6a17ec08f8e4f229a27644e989e50ba601e406f80ab0efe1eac0718135021604943f78679047206cc08d813b0d123a5c4b7412592660dfc0a78124847301e47f786790cee09b40d6845b06b60b8c0c4411f8272038c2da877f0cce0284394829d01ba3d3c01a871d0276129c0d9803307420a3c17d87f313a624cc08f40338cce26cc1c486bf047209848ae8385006508a600581150142008c0558883018a038c44380031222197437985890452045c0ed9094853b0b64379829c8027004c23c40538026014a184c01310050c1e009837a860b004c1bb43038026102a17fc0131ca50bf6225839e85e3112c863401588960052003c013000d0b7600987548597004c27a41e180260782164c0130c390b1e00985ea858b004c6df414d80260532161c01318d900c600980308327004c0c942b180262eba155c01314f90a9e009854a8547004c6b0429588963e0a148c01313c10a3e00984dc8513004c316428788963522140c0130ac509fe0098d1484f7112c737427780261402139c0131925099e22583d484af004c554424b8026111a11ac0130469091e0098d8e8487112c6a5423388964152116c01325d5089e00987168443004c98f4219889635f20a1c44b028508360098dac8413004c4424201802647da0ffc0131a6507b60098a8482ab004c0aa41eb802628ea0dbc44b142d06460098cba831f004c51c418b802623520c4c0131269061e00987f4830b004c46b416f802625520b3c0131d05057e0098cec8293112c519412f802620da093c013107104960098594823f004c2c9411180261662085c013107503a622580e881ef112c59340e38896038a075c44b161d03562258ad88187112c5b140bd88962e92051c44b172d027e2258b808123112c5d6408f8026165a045c44b17190206009881a80d3004c40e405988962bd201bc44b1679008e00780130896220c32987ab02720314071854700460dd401585fb00b24534727868d12fe27944ec89d313be1dd43bb883b00f2174c33c8677035a020401b80688103112c00980e31c9e274c4998135099a117416380d50a86053c0c140698896004c071813504da09ac1ad82a51d060a2202cc013089604e444185fb06ea194c3d580e3026a1cd403489d913a627744ef8d8718d226046b084af1076016401bc081053213844b380370896004c2fd80e30b6a1d5431a81730b09020622580e3075e16d40b780f7025e030c05f4059802617ec634883b12661cd439b85b500b201544a882a51d06053c14387ca80d3004c22580e30e6a1cdc39481390b6a0dd4441869b0f5604d417e881f00aa0e840348037022e0fa417a89b31c820e5c613825b041a08241a1917f18de3ecc1e0801680d3004c13d88c504da17ec329806912fe265c4f28d61095e20ec4408149054901a600989390ca626340348d1512aa119c5fd835a80d3254c665898d00d20c1418188cd204d00ae015810b070a0cdc13340238896004c32980c501c604d444382e100060e9c4cb89e51ac212bc61b829b00ee0a9445b88fb0046020440e815f21ae27644e98fa9126a246c8db811f209d020600983a705c21cdc02a82fd0b8e274c22384dd1236047c7b840238896004c07180c5110e0e9c09a802300aa20740af90d713b202f40da80790591015639b879a8047004c1d382e10b8e030c223400b889601540058b8d160a00345c2802317122eec4e1800316660fbc390800b1c4501560058b05001a008c08a801308962e145c48091171e496c02a8b7718da2e345dd89c118d220dc0ab85f7170e0f5c4e180031666323c51d89c9133601741c38e531a560a9c14f8a7480bb0d1c162811106620ca412d822080ab112c0098c6d171a2eec4e08c69106e055c4e18c8f147627244cd8ddb143e420c17e8481054e09b4806829f12821722011c03b00162e1c006800b170a0804225801300aa008c0058b8d171e00345c28b05143e04543fe89c31392270465e8c8f1996000c4cd8c6917ba394c5998583168e0174302801b163a4a8c38d8d15054a0a6c46d80810a86255416582a70b7613ac4fc809f01460c2c35090eb030d0206121847b106a0c9a00dc1511c6e3ecc06e801a80bb004c5a381510ffa270463489c911222e146d692eb10761da41eb801b163a017415d82d915d607941408ace80bb21d40ff401b82a238dc13280830036025202ac023001600345c28b05022a08042258347171a1ff44e1800316662e1c085802b091a0142015c2c3021644a41c5839904aa4a44033833106f20142011c00b16ee00345c282010896004c0058b8d171e1eac0068b85160a287c3fe89c31382272c6478c6913020bf4841802309a217ec2da8e4f05621ddc22c84d50c6a15fc04740238896) (q (ReplayFast.packedGroup 6 0x4a4476240238046221c062806b0032006c071800312220b8408a861502f621d40558883010a38dc0498649022e179487f8f2905ae026409d4023a07601ac00c802315f63ad4583817b10ea006c57e86d10ffa270430a8e3717ba024c3248b0915f21794330919d03962b72011c06b0032006c0118115010e03f204cc75f0df2072c33087a8810f000c4e187fd0d820e9c170817b10ea185432485af049602ec0a040239e3600dc0bd8875010e006c01187fd0c2a270c3248c8f0b5e179487f82fb0ebe0b5c1d08d1b081215aa035c06b022a006443a801b01f2026400780eb8bca1d7c87f88750cc23ecc0788531257e005a04cc5591ec2152423983930212003a035c01900360264095809100d603aa08ed0ff05ae17943af83fd0fd226c431b927080d7028c1c686d10ffa270c08e857500d5047643a80a3071a1b443fe89c118d200dc2f290ff0ebe047437c80590e8e049c0cd87690bee03c42b28531081104ae4f88099025600620a7c5e5185d04ae2d7801b02560b841d3824b04e602ec3608115028321d42f290ff0aba1d7c16b87e9136218dc7e7412b90ea16bc00d8b3516563c6c36885e10bca43fc3fe82730ebe0b5c1d080350cc23ecc06381cb23b610d421885311b0604ca08ec0730b3d026607c8019003621d404c8afd1d5e15647b0854908e60e4c0848b08813340ec07c8019003602641c6811d024b15d4061411d90ea15647b0854908e60e4c084859e8133006407c801b023a3c6c00189c30ffa1b040398098823b21d400d855b0ab23d842a480bb198211cc00b839305a2042459b82e100060e9c6cd89e5023a1ca436087e10ed20adc0978f910bee06042b54109802e198439e92d2820707ec97c40f98032023c00d836901f204542d083470d3a0e3a07cce370819023e047811481cb21d437c82d907e601ca04dc00313ca244417083db093e055474282a6811f042400c40838da61b44571407d86d214d2039c73d010501ae0618003165901061bc837d00cd00d62d389c280472cd43688b2a803700ec02080010016220c011800b014201ac01a801a80d7167409d40418016000402080a080bf093444a401b910e006c00740358016038c06280031222008c3798589022e316484a80d703b6159c0358dd71b5634ec88f403382560fa408f848b1f0100c6044878310d500be1f48db080371dfc43a82d90de63f843f385dd1d2d0006005800f022a008c0058883018a02840718135000216a400d8101028600f40b6802f06ea0e14109813b0366435c1d08e411d5a045c16f81e100620ebc04089d913b6274c03c89091b16376c63489330cf23dbc18581550fde1744460826b099a07fa018c37502da16ec2de826f04d209b447d82490062004404d809d177100c616f81b30cf20a244c9835b03ba22aa017c101110603140718887027a2fcc3c789d3194e045a00dc001022a008c00580c5014221d4018802f110e054400d803d02f2199c3bf803280370284017888701c616a4055801b0ca6045c16f8053006a02040f689d913a6150c2a080791b16361c634867902aa0a8c2d6403581c604d42dd85bd00e500be0718135074e00bc86b80ab036605e409d402f8ca60b8400183a720b6265c4f290d713b2274c15184af036a06b403c81891236049448f808e80030454011800b018a028407181350e521cac08088750062000401e81790cce1dfc09d802f110e00ce7a78319006a09346eb886b006643fc2128648805f06cc001821f005e23ac4f285bd0336049c0c880550c0a0a841524001822a008c00580e301421cac08080310e6a1cdc06281350a8e02ac329805f01f2006c08b82df00a601f44ec89d31212362c6c3818918d20a8c2a1854102aa0a640c18269035a3cb4000407d8036045c1ba80ab0142038c09a82ff00e702fc134805305be194c03e80e51222265c03940f9818a038c09a888702820b8410f89d913a606b40c4891b011f1504181405f814202ac32980e30e56040439a8737026a16f402a826900be221c00d811705be014c05f807d01ca162c48889e502be345c152407d830e062c0b78917133601ce4f28d1705460a6202fc6530006265c4f282a3095e0c34152804d8c0a066a018c875068e0da40158649071e34442b3402382060584005800f001602840628023020604040188139015601f407180a102021cac08291ab13b2174c419805f022e0b7c06f8073042229c463d809d05aa221c1d0885f25220132039d1ab13b6376c3958d5d1abe0a5c29489dd1302274c49989d91b1601e42da82c111fa240c47089291346233c0f7877d064e01cc27c82cb07ce15f4047863501f205d2018c139020a038c2da872b2356276403c89db1bb6274c499865322de32e44b28d3f1b0e13dc06f85290882116c018412585c207b41ad82f911ee0822081c03b0045010609280aa8047008c0b0800b0142008c0a180c5029e003c071888302021cac09d81b321ae0ebc1d683a10272010444380e9026a05c44ec89db13a601e46ed8c691ede040c08b830902ce1744135846101bd040e1f482f513660e5c6138103086105c63338e4f02e2096c11283312525053e0508139028601044438101001e271408b82df0422038c39588830272037c0a7817113b2276c4e98d8b0ba6376c63481551abe3574184877105d605320b8c9f91c9e) (ReplayFast.packedGroup 6 0x32ac503403f8032021c03e803f00962c7c011807f1732043c16f87fd070e34ac0fc89c31382323c6348bdd03d6412c1558f54807f0064011807f00fa012c1ba80870c561b2c5dd8387138627244e08c8f1bb622444cd8bdd03d60bfc035807115ee3d6c51b8b2903ca09ac16f8327125624fc0a983e704be01d472e82450d5200fc2df40719776270c64782ff03d627046348ccb0d960e1c3b58d2b025e181403882df0e36314403740719776270463489c9133622446ed8a0715be09ac49580b480d72eec4e18c8f05fe07ac4e08bdd1392266c66586cb070e01fc00586730422026c51b8b2905be09fc56d82df04d61b2c0358070813708445dd89c3191e0bfc0f589c118d227244cd8ccb0d960e1c1ba86730ed60b0c695812f0c0a026c5dd89c3191e07ac4e08c691392376c66580ba81371b2c5038ac309c2079c14f80710cb2067a03ec07d0046002c05b801880fb00641b48023020a012c1ba800b010e1b2c5dd89c91382266c5ee80b100fa2bdc5948f5b03ca0b7c94280d702a6097c560407d9776270463489c913361b2c1ba862b0ed60b0c106809b00fa030204dc2c30d961dac10681571776270c64781eb138231a44e4899b1bb6332c12b822701360b7c1f08c5108d6004c0f282768183055c4178b1704ee0f8423540b1810e2eec4e18c8f03d627045ee89c91336332c365801900460414025800b0ce608440608a3716520b7c148807d15b62d9419f8257016209bc0358d36818308445dd89c3191e07ac4e08c691392376c66586cb06ea18ac3b582c3041a01f41918257044e026c05dc2df18a2004a04dca070162026a025c0230016012c10d40b795a201f48a1404b80460064005804b06420dd433980870c561b2c5dd89c3191e07ac01980b705fe0e1c05d907f174102ee5dd89c118d227244cd88911bb6270c66586cb0ed60b0c2c1820d0c0a13840f3829f033e1fc432c8c5104d224a405a8071157d02de00c80230a0e002a058c1eb04ae089c135409b82ae24ac4bc845f07c900d617a8f8101fe047c6eb8e2e8047002c01a8087160e00641dd8b111612198400d81d11df208343fe89c91bb6280c57d83cb05860f741ef80230c5611ac27984f90e52488419890f0806b021c00c809b0162270c4e489c1191e332c0018ddb1122266c6348bdd03d6314c59a8ae10d9600d417f838704d602dc6f18b13166e079494281a120d62cfc0a9858303c20a9205bc6cb070e09ac495862b00360c8405b80b58d961dac161820d0c0a0f9417481e30736091424e86a8806b02c44e18003166a1b2c57089c118d227244cd800b0c56006c0828b3f0ed60b0c1068157006a378c58981e503c209dc235403586d200d2058ca4f17762bb201ac105006a19843fc80b1107d026e04380190422026c05a80bb1bc6006c3658bbb070e07e44e189c91382323c66580031bb631a40f58c531626004c59f81a10181004e365876b2096004a05ac09b010e006405a80bb966a000c4e1810f0ff902d600d86cb17760e1c4e18c8f00060bfc05a80b7967e119406040b59776270c6658c53191e07ac13588ff138231a44e4899b1bb6000c3658211001619cc3b582c3029a08341eb87c1158a3e041a7843703ce01c204dc211010e00643158105016a02dc5cc8b1f01362cd205bcde3020a006c3658bbb03f2270c4e489c1191e332c0018ddb18d22f740f58c5316262cfc825823505561dac2358849002502d60b4801906d20414005808700362eec4e18003167e0b0c06083d70cc23e04058c331072206a42038367210e492c4e840998802107400b407d8a0e01f2030c0610e9205fa025c465009501f61a3807c810f006c458407f90c20fbc746407184de09b446f81b91d1e0bda035c1e91c860cac06d8524807f12743e0401384d6125400987c080470d2400d8b0715f22c2c57d83db0585006e011803f00360d240d181c100af2f9402b40238046006c01f83490b12175a02bc3f7018900fe00c8057018a006c1a48345017e0d4c09d803f01ca003a01fc0ab0142006c06280bf06a604ec06f86c701c6003c00d8345069200cc10a8003132e00b401f405793e2006c1a2801910ea0d2428b82d907e6015c03586f900e2099202bc01b003215a400d8345069200b428b803305fa265c10a835715a22b3c36280d5007f21d416c83f31f66015c23f902b19c6076c05b8237132200fc4ed836f0e45008e0118bf080d707d4286402380360d5c566857b158d006e01d801b0046006408a86eb0cbe2ee403586150ace056c07092150dd6197c7ab814f0fa901ae6bb86eb085601fc3c48bb90cbe02c405a914b0ab6159c31b82828047045400d8019004601ac0398087001d02162bc8084810f1cf47d9808701ba452c51e8363211d021e3308fb3049902163698abe80d701ac0118019010a01cc80c408580d6006c00c802316a6404404280eb174101ae011801900d60454039c61502f621d404986491b66459a035c0230032006c035838d024a106c039859e80d7008c08a801910ea006c20d806b010a179487f811d0ebe0b5c36087fd138231a4043863b0c82476c3b48d7307ae10b40998d9d0809021e21a843107d204ca042c8750a923d842ad801709260b442c8842080e721d4330873d040e01cc0758fb3142a19143ee886a80d7106c43a86f9023a15247b0855b070a))) (q (q (ReplayFast.packedGroup 6 0x21f425e406180021cf433083bd228d0016002828a8047198401c4005800a008c0309019174239dc0258063800220b4057875a80c3008c002901900bb016c00c404980020cc418f40358002223434b81cd015d008e0118c250002008c002823d01062d243748aec8047045400087fd130a001401a8019105a28f4032870100b6008c5c98a230795008e3fe89c118d22f744e1802300ba1604024405d8096329c590405b800220b451e80650e020f1c0e788750ebe0b5c43e828d1f96443492081a50bda1b3c6eb8c2f0aae15240f987d880af000411e82ed06be3b44380875f08e61d8c111403580320da401a83470a69012e000836b039a0f440688a2509710126571919d162900e66f98000806f00041be8329079e04fc18d4005800a0452011cac3032607a484a4005800a03f2003c875000220b471b80071b060fc4308854924320af42f081c32389001e000827906be20b46928d6f00ca04c415e82b51bad001601b911d0ffa270c4e489c1131a22444cd8bdd19fa00e40038b9916522cfc5c78af7050a0124173865303ca26fc5f78005065636440b783d90a06110c052846f053610cc17b4007807200dc88e87fd1386263467e89c117ba31a400c816d00960f2c0118007163e06c4173852b0c060ac4425404b82da270463489c9133622444e1898d223a0bc459a8ae11666012c58987ab1b4a160c0f289bf028e2b142378403165500e681d8001003200d471b8037223a1ff44e1898d19fa20b402583cb00ae2e4c01c8b9080af000488e87fd138231a401189c3131a33f41e589c911220754345858315d62e24567829910ea09e447e805707ae360c6b986110ed22e1c25f864c80af000469281db12d6011c5a3404b800220b41788b3700733a5c0464035868e00d42ad4037803200e405180910116194c3628037029218ac3fe89c3139227044cd8c6917ba1a2c151804b01ee0b9c74c909502aa05bc0f4857080970004176882d009a03fc02591c5001a167a026c001039206fc87f8118807f000416c836b1ed61f2465885330bc204c418a817b0a92476c84090ee807331dc02680190ffa270c4c6803917322e3c024803f174d0126179872b0b5e01ea01fc0010ffa270c64782d9007d00e63fe89c3131a33f44e08bdd18d2013400c80490072015c003c02303aa160c58e8a8905ce0f6c84a800704fe20a202bcca7163d013600c8039009700041b08e3705da03fc0a28dd7002e178403185650a5e122c21484bc809300041788b3516661b143fe82d90566270c647803f807e15642d790ff058a0b1c1e38729018e3ae201fc0010d8a1ff44e1898d05b20dac3298457222a19ec3948a27034e43bc42981db221a4604633403982da006201ac3691c6e47441c7402780020dac25d82d90ff239b47e582bf066238c4877400d86fa0fe40a5400980020bb47f68e55019e4692001c3010003006400684450012220c0008349001a00641a280c501c600f471b8d83067a005c3fb82f5107e0814443848f0682000c2b289e50501003600c80010692002401380090002015c09d8019069200cc00c800d0229009e232800e80370edc74940018002006400481a1001d0006004801b0002009c007907f0a35006e00080270036002444180c5027a221c071800312221bbc32f8039022e127c63f90948003006c0b08000805300a401a848d072900d601483b700c1009e013811480530da4203814b084d009e004801b028602ac00c8883001a106c014813b001e006c080876b018a41fc013811721fe0b7c0f2806107ae091a014c019001a002400d8143001e106c01390ff0e92118a013c55b1ec23f5c9488dfb073a423c12a8a3c801b002400d814311060404055876b018a038c09e88870006127c4f28117025e049c1b285f707ae15944f1848b08e21cfc2ae4009801200342228018804b146c2cf400d801a03f2011c3df0099003600683450692145c0048019007207f401e8e371b06005c4f188d1059a123c87785652222191c31f842c801b27c401a8049007e40ec00d800d1822016c011400d8012003400c86ef1822008c371803d00522cac0128b4a80470b7c3fe81f9138627046478ccb18d22f740f58027004500d600480350031008e18482ab0045012601f800900362c2c5918ba700522ce428d8b9a807f27c4004800d0072006c02d87fd1386000c01f8581165641fc5a5403f958a41fc5694035822a0da400d83470a26156a014c2df00060f6c0c740239a560e1c0374009801203f2005c579018500260058009160e0d5c568400b93e200240058ff900120d24009c3e9006a0062005c0090692006400583571eba2b6a005c08f00120d5c1aa808706921dac3658321158a000c4cb89e5025e1a2c2c185f70c0a159423f86a90d4606343de4009810e0064315801b004600fc50183bb03a22c1c58887fd1df20b0c4e189c91382083464789531bb6266c634815700520e1c695800b15f21c6c72182a505360d6c4a6804b001209ac6c885bd0cb209cc2568121022100263fe89c118d21c6c14c895b11fa0a944a6829b1392266c721835b070e376c4e18953002605342de87c104e60124090847b02220024256404b8e661eec138806880172c2483f800a805300fc583808700320eec588801b03a23be401182c307ae2c2410685f700ba3ad2013c0270052) (ReplayFast.packedGroup 6 0x270c4e489c100a6254c448899b18d2382c13b817705360a644a088fd00e625ac04f80470bf6321c069848906b60c12015c02b00090106126801302e2034474b403381c2059c0a085e102f1006e00280e1003200b43798bb9028a013c02681f70cd6128469d81bd0476375c87f87cd0f9e191200ac1690009000e0018fa2800303840a7800102ca19a40898040800700140b48002802709340c380dd070a05c4068805e8007004c00d8005000600540828a271d9e0b242da807f16f5006e0018033000a0384067814d07de025c00d8e4102e100ce0098003000a038406783ef1c82006c0e980b88007004c002837500d2289c6ca8033170e011403582c90f4604b44e1898d191e33f40f8891f0005011604d8092806704540348d95144e004c02280071d9e00ca022c0691b2a289c009804501762b4a022c045111d01a604082870b0201a2047c05505490206040811480e70544039408d819e055c1f682e481030014009802f1d9e02042d782c90e520064039c073011900be067802f0b96056a040c0050ab2156c0688e9701023af412e81571f6502060bc806704aa136a018c10705b210bc0be8e97006100761f5825b02bd004e08a8005002603843fc8105019e01c40b3803b023205340c186710e5e0072019c045170d004e019813f000a03840b381410026023c0b64045858a1ff42d789c3008a1562019c13f000a038416c8167028202a40d381311b2a00cc0b690ed0cf226440bc89db0b5e02020b6c2c50b5e05e2019c0cf07d200cc0b64131800a03840a08741026104fe513800501c21fe4336866f02ea04fc0b84181984e04220bbc60507c6042a098c00502620384067807105b2059c0a08171030606046f88a1508da12dc1078263070a00b40bb8e69047d04f600280e11aed010609e804109c50006327800081cf039c000418d87f600020c5c4b10001062642b8000817302e40004187896a00020c1c4bb0001060625e8000809f013c000417f99ea0002064c0c9000105e635d800082ef1f2400041759a1e00020b8c511000105be692800082db06ec00041699d9200020b3c63900010596959800082c31c04000415f8d6a000207dc0fb0001057611e800081e703cc00040a9815200020adcdc90001055e0eb80008247048c000415586260002065c0cb0001054e1288000829f36e4000414d991200020a5c1950001051e7e58000828b20b40004043808600020a0c145000104fe78e8000815b02b4000413d84fa000209bc3350001000e00183b082673e5c00041319b9a0002095d2590001049e8998000824b000c1c0411f877e000208ed017000104667688000822339b4000410f9a5e0002084c8af0001041e640800082070d7c00040d181a2000207ecbd3000103e6188800081e30bb400040eb862e0002072c00306b903861778000819f0ed400040b5839e0002058c1c70001029e0e6800080e30dac000406d95ca1b4c5ad403f80da0a9201ec001076a0bbc13a400580e2001408a40358f260cec4e84005800200d400283451d9e0bb4768803d0e02019451e8018807b00d40028ecf012600fc1a2809b003200f4070409b81b635ec1ac81d8806b00d408a408786d2021c1a5814a806b029c01a8019007e00141a280838002026c87f85e1078e020c95c40a7800200d40bb803d003100d601a811480d309ec5a94035806a006401f8005068a023c0168001039a0f440688a3d00ca0b4c1e38f97028a03cc034819d1ec2498c1338643238d00d60008035014e07341768019000a0d1407f903f1bae159a01ac001014e4a2c89983c9007e00d2053c03f050e029c2bc8232814f000401f801905da05142f080a7005a093c35d40498002010c3338075028a08c41bc8048810f11f42078086811f090c1a88286806b00048ef85ed08e604c401a407d800202d403e804f144e033c3b4868d011e00040a28067062202c2067c0010de6010c16c87e3032e3c5c724403f819e00147678001007e00141a286f3016a0b6400c8875005a057408182410fce1fa46eb877f0f1206dc10b89aa81c700040fb822a81c30004176857681b701641ac80d4807f001401f80cf1d9d024e89b8af6807f00640028345019e304c00fc00105b221d4416804d007e43bc934926319ae007c0bd809301e5035e43a834709e215246608558819f0064063c0070229031669190ee8113022419b833b0352130410c81371d2e44ea061c0011f960cc43fb82d9043a06bc38e89d1108a0abc3a082670fa208fa060c0012622032a05dc3590afe2ba2052c00105da02943c7809c816f000432f86ef065d023e1be86ba800b0014059808e816b0004375865f065d02ce149800081630de42ad408f811e3e8a052c0010cce0d7c1018339190a0cf40588c6e811f000400280a5011e1532058c7930f69029600080050f1e14da04dc001105a013401e836b0ab200b41568d03002e07ec8c3408f822a00040478e970e8603448a58018811f0014047877f0002199c9598d470e3e082c36c8260811f199c37982d902f2344c28f82cf05b501260008fcb066201241e48164810f00043339146810702cc079407d80021dfc3338043095501ee000877f0cce041c736820b04c21ed419886f30db22f4203ac66700ca0df412c4005800a01c639c801880d71ff4648820080d300048c981cd06d6)) (q (ReplayFast.packedGroup 6 0x37c0058001019a15bc012813880030024000800b8016002400180df019a15bc0438138801700240388043009200b403a80d1028203cc03380f9077a0b4c09986af04810026001800f0012068400c40098006003c00280030286037c00480af02460454001805906390026001804b07fe0332003c00500060402002c115000e02cc01d8003001200140038165009e19a428c4005818e000c005813b0272221c44180bf0142004c08b8199001a0a2c002834d07b617ec74c89e713ca362c64783271ac63d941d48c6103ba0364134826d06b60044778400d8006003400340138016001c08181530071003603d800e8017000c14580070de604e4441807105b2038c016813700fa0902004c5cf000f00ec001800f0016033c00480e1000e0f4c43a800d1f6605ec7008e9b0c99003643a801d0e7a198406780e10e3a09340c3886b070a106420985310966039a004c003001e000c0058007006a04ec05f86610e7a037c02380ab0daa0024441805b20fe04e408b85fb03ca0d3400687691f6604bc04689e710fa23b4822400d81c21c740c38509070a46e408c805e8017000c00580cd01be000c1ff400b8006221c003805700b6045c0cc8139001602fa004c0030012000c0078003110e001c0ae813b110602ac0118117033207941ed8013001a091a009c0070ed20182005c003000e057409d834d0156079444187ab07b63b8412389151b161dd43bb889113ce30dc03b80df12061b540104009807a003a003c1150012001c005800300e6003a005c0030016003a006c34d017d001e08a8003001202fc4438875015602843298883000e045c0cc814507b6003409d86c903ca1e6448a88911336364400787691d2e037c04a840305761f82006c00700e2007a004c0030012220c055801b002a0f4c00181390bf60284329800d022e009c09d86c900521da400b80128053185c0974017851617ec3948e970e86453406889e5045a05c2009c027019e0074009866d0306055404685cb002e03243914027819e01c40b3818300823ecc1f680fd02b2042200ac3d30006221c4418009027202ac3d58027027600a408b8199002900a6001813b110604e405580bf00060a2c00280a10d92221c2fd85b50ca600ac346812f0b461cdc39a89e713ca0e841d580791b0e254c0ad826d130e229c35181a706b613f47e08497005100ae001828b110e17ec2da87750eee00ac2be80288057000c14580050eee1dd405086c90bf616d43298e4f229a27644e989e500f224cc61b810b18660c1c026829a8053000c145800501421cdc39a802913ca27ac647898118c2046c04740298516001439a8737186e042c16e82b9061a27740b98630804f0a2c0028003110e02840048139110617ec00d80ab0422009c08b819902d60f6c74c85430a82279c4f28d8b191e45347b28c61075201541348919055207a4770832d01da0392013c0f102821d04032807105b203fc060878309661c8c7cc80c48013045406b8009007a006e001800e801b033c1f489b3030200ba004c0030272491400180090332045c4438139110602ac006813b002b02fc001828b000a0284364805303ca0f6c1a68799048e24446c58775131a323c4f389bf1eca318461b806e801b00240018883001e000c05580a101be1b1c0168071002a051c088833101863ecc3c28373001a06a409392df02c6042200ac00300e2045c44380a102820df4194874100a2009c01b80f50742262c48d8e1e8013000c00d8009001e040c07880150182360c0658c290159006e0018009001e03c407f80c1002b1e0c0444009802a000c004800e802b000c078814101fe00340074005826a000e00280b3002a07140014015800a02cc00d8003002a1ab200dc01b027a001200dc1150036001200ac015000b00a4002800308ea14e2002c029000a000c03680850a710016002817f24f600140bf8b5d0053000c612805d000b31dc001c005000601fc00c4003851600ac0148003000a043c0188ece805700a40158547000600140878ecf07d20112015c0290006001401a80571d9d00a600180b31f4600ac0148005000639dc0878063203100a6014803300561ff44e08c691386254c6478963000600141ba810f00d601a42dc853b1c56436c27f825304ae34ac09281290af2048429c85551586438c161830907c600fa034c7fd138231a45af8b5b14262c5c7e68d2b05860c241f18069053501ae0018005021e00ac0318018805300140018029003101a65728b1715921ff44e08bdd1392266c4178c571c861aa432c82f701b21a82019c00300662e843fe802b000600cc4e08c69044217dc00184c500090116019800501c2033c0878103023e05bc0758b5d008a058451e9141016205e4074882a80b3051451e404580ca02d408e4035814e1be40c6863d0ebe03440954033a0fe0012018c005019e1c5407d402b8006017408a40258cce0074070818b0132170c20380350709002e43a801d019e01c4018400380060354005802b00060014022803300d20092019c033000900ae002802b00fe0112015c0030116028c329802b017a001414a8045006601640178c5701ed00ae001802b0b3d01a60178004809b06ac1ad8184808b000c086402b800a03846068003026201640518005005e03dc0f280db005600ec04887ab011603540a4837501de) (ReplayFast.packedGroup 2 0x360024059800500020274004800102963032000c0090002199c00c861303121fe2000c009016e00240b4811500120014001888700020284441800b022e01c400380830271001e003828b0d6246aa005c009000a0292000c0090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h76 h96 h100 h105 h107 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z937,Z3906,Z937,Z937⟩,Z1575,Z2392⟩,⟨⟨(R u71 Z309 71),Z3321,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1093 70),(R Z3980 u76 76),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1747,Z2570⟩,⟨⟨(R Z602 u5 5),Z3547,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z4054,Z1269,Z1269⟩,(R u7 Z1976 7),Z2695⟩,⟨⟨Z792,Z3762,Z792,Z792⟩,⟨Z1453,Z4145,Z1453,Z1453⟩,(R u44 Z2243 44),Z2834⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3183 u58 58),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,Z3926,Z973,Z973⟩,(R u96 Z1625 96),Z2422⟩,⟨⟨(R u1 Z377 1),Z3378,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1129 7),Z4000,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1812,Z2610⟩,⟨⟨(R u6 Z641 6),Z3596,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1322,(R Z4072 u53 53),Z1322,Z1322⟩,Z2017,Z2749⟩,⟨⟨(R u65 Z835 65),Z3817,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1481,(R Z4161 u53 53),Z1481,Z1481⟩,Z2311,Z2854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3246,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1003,(R Z3943 u76 76),Z1003,Z1003⟩,(R u1 Z1653 1),Z2476⟩,⟨⟨Z431,Z3443,Z431,Z431⟩,⟨(R Z1184 u32 32),(R Z4016 u76 76),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1895,Z2647⟩,⟨⟨(R u70 Z677 70),Z3645,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1373 u123 123),(R Z4102 u100 100),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u57 Z2081 57),Z2782⟩,⟨⟨Z875,Z3858,Z875,Z875⟩,Z1514,Z2341,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z3300 96),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z3964,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1705,(R u121 Z2519 121)⟩,⟨⟨(R u107 Z513 107),Z3498,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u57 Z1223 57),Z4034,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1938 70),Z2663⟩,⟨⟨(R u71 Z723 71),Z3703,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1403,Z4120,Z1403,Z1403⟩,(R (R Z2169 u108 108) u122 122),Z2802⟩,⟨⟨Z903,Z3880,Z903,Z903⟩,Z1552,Z2366,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3104 u108 108) u122 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z947,Z3910,Z947,Z947⟩,Z1586,(R u107 Z2409 107)⟩,⟨⟨(R u71 Z313 71),Z3327,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1102 70),Z3984,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1768 u43 43),Z2579⟩,⟨⟨Z613,Z3566,Z613,Z613⟩,⟨(R Z1292 u58 58),(R Z4058 u53 53),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1988 71),(R Z2699 u100 100)⟩,⟨⟨(R u1 Z804 1),Z3771,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1459,Z4149,Z1459,Z1459⟩,Z2276,Z2838⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z977,(R Z3930 u53 53),Z977,Z977⟩,(R u96 Z1629 96),Z2432⟩,⟨⟨(R u1 Z386 1),Z3385,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1144 71),Z4004,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1857,(R Z2619 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3606,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1345 u59 59),Z4076,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2028,Z2753⟩,⟨⟨Z847,Z3825,Z847,Z847⟩,⟨Z1490,Z4165,Z1490,Z1490⟩,(R Z2326 u125 125),Z2858⟩⟩,⟨⟨⟨Z163,(R (R Z3259 u123 123) u125 125),Z163,Z163⟩,⟨(R (R Z1028 u5 5) u53 53),Z3947,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1661,(R Z2484 u108 108)⟩,⟨⟨Z443,Z3469,Z443,Z443⟩,⟨(R u96 Z1191 96),(R Z4021 u76 76),(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1905,Z2651⟩,⟨⟨(R u7 Z694 7),Z3656,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1378,(R Z4107 u100 100),Z1378,Z1378⟩,(R u44 Z2121 44),Z2786⟩,⟨⟨Z882,Z3862,Z882,Z882⟩,(R u96 Z1519 96),Z2346,Z2891⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3304,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1063 6),Z3968,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,(R u121 Z2528 121)⟩,⟨⟨Z529,Z3508,Z529,Z529⟩,⟨(R u57 Z1231 57),Z4040,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1946 70),Z2667⟩,⟨⟨(R u71 Z730 71),Z3729,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1410,Z4133,Z1410,Z1410⟩,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2806⟩,⟨⟨Z913,Z3884,Z913,Z913⟩,(R u96 Z1561 96),Z2371,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3117 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,(R Z3916 u100 100),Z951,Z951⟩,(R u96 Z1617 96),(R u107 Z2413 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3335,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1113 7),Z3988,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u107 Z1789 107),(R Z2588 u122 122)⟩,⟨⟨Z622,Z3574,Z622,Z622⟩,⟨Z1303,Z4062,Z1303,Z1303⟩,(R u71 Z1997 71),Z2733⟩,⟨⟨Z814,Z3780,Z814,Z814⟩,⟨Z1466,(R Z4153 u53 53),Z1466,Z1466⟩,Z2289,Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3210 u122 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z990,Z3934,Z990,Z990⟩,(R u96 Z1637 96),(R u44 Z2440 44)⟩,⟨⟨(R u65 Z402 65),Z3403,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1152 71),Z4008,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1880,Z2630⟩,⟨⟨(R u70 Z661 70),Z3613,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1351,Z4082,Z1351,Z1351⟩,Z2045,Z2767⟩,⟨⟨Z858,Z3829,Z858,Z858⟩,(R Z1502 u32 32),Z2330,Z2863⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3291,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1035,Z3951,Z1035,Z1035⟩,(R u65 Z1679 65),Z2488⟩,⟨⟨Z466,Z3477,Z466,Z466⟩,⟨(R u96 Z1198 96),(R Z4026 u76 76),(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1918 6),Z2655⟩,⟨⟨(R u7 Z701 7),Z3670,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1385,(R Z4111 u100 100),Z1385,Z1385⟩,(R u44 Z2130 44),Z2791⟩,⟨⟨Z892,Z3868,Z892,Z892⟩,Z1525,Z2357,Z2896⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u96 Z3308 96),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1071 6),Z3972,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1727,Z2537⟩,⟨⟨(R u44 Z542 44),Z3515,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u121 Z1251 121),Z4044,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1951 70),Z2678⟩,⟨⟨Z746,Z3737,Z746,Z746⟩,⟨(R u96 Z1419 96),Z4137,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u44 Z2235 44),Z2814⟩,⟨⟨Z924,Z3896,Z924,Z924⟩,(R u96 Z1565 96),Z2379,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3178,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z3922,Z962,Z962⟩,(R u96 Z1621 96),Z2418⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3372,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z3994,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1803,(R Z2593 u122 122)⟩,⟨⟨(R Z630 u69 69),Z3582,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1318 u122 122),Z4068,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2003 71),Z2742⟩,⟨⟨(R u65 Z828 65),Z3787,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1477 u125 125),Z4157,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2301,Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3233 u59 59) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z999,Z3938,Z999,Z999⟩,(R u1 Z1644 1),Z2464⟩,⟨⟨(R Z417 u105 105),Z3417,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1158,Z4012,Z1158,Z1158⟩,Z1886,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3635,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,Z4086,Z1365,Z1365⟩,(R Z2063 u100 100),(R Z2776 u53 53)⟩,⟨⟨Z868,Z3837,Z868,Z868⟩,(R u96 Z1510 96),Z2335,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3296,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z3957,Z1043,Z1043⟩,Z1694,(R u57 Z2502 57)⟩,⟨⟨Z477,Z3488,Z477,Z477⟩,⟨(R u96 Z1207 96),(R Z4030 u76 76),(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1924 6),Z2659⟩,⟨⟨(R u71 Z714 71),Z3684,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1395,Z4116,Z1395,Z1395⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2796⟩,⟨⟨Z897,Z3876,Z897,Z897⟩,Z1546,Z2361,Z2902⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3317,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1077 6),Z3976,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1743 u100 100),(R Z2563 u58 58)⟩,⟨⟨Z590,Z3522,Z590,Z590⟩,⟨(R u121 Z1258 121),Z4048,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1967 7),Z2686⟩,⟨⟨Z769,Z3752,Z769,Z769⟩,⟨Z1434,Z4141,Z1434,Z1434⟩,(R u44 Z2239 44),(R Z2829 u53 53)⟩,⟨⟨Z929,Z3902,Z929,Z929⟩,(R u96 Z1570 96),Z2384,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3100 u122 122) u123 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z939,Z3907,Z939,Z939⟩,Z1576,Z2396⟩,⟨⟨(R u71 Z310 71),Z3323,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1095 70),Z3981,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1749,Z2571⟩,⟨⟨Z609,Z3550,Z609,Z609⟩,⟨Z1274,Z4055,Z1274,Z1274⟩,(R u7 Z1977 7),(R Z2696 u100 100)⟩,⟨⟨(R u1 Z795 1),Z3763,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1454,Z4146,Z1454,Z1454⟩,(R u44 (R Z2244 u43 43) 44),Z2835⟩⟩,⟨⟨⟨Z35,Z3198,Z35,Z35⟩,⟨Z974,Z3927,Z974,Z974⟩,(R u96 Z1626 96),Z2424⟩,⟨⟨(R u1 Z379 1),Z3380,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1130 7),Z4001,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u44 Z1814 44),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3598,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1327,Z4073,Z1327,Z1327⟩,Z2019,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z837 65),Z3818,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1486,Z4162,Z1486,Z1486⟩,Z2317,Z2855⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3247,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,(R Z3944 u76 76),Z1004,Z1004⟩,(R u1 Z1655 1),Z2477⟩,⟨⟨Z433,Z3445,Z433,Z433⟩,⟨(R Z1187 u32 32),(R Z4017 u76 76),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R Z1900 u69 69),Z2648⟩,⟨⟨(R u70 Z679 70),Z3651,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1374 u123 123),(R Z4104 u100 100),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u57 Z2083 57),Z2783⟩,⟨⟨Z876,Z3859,Z876,Z876⟩,Z1516,Z2342,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3301,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1055 u69 69),Z3965,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1707,(R u121 Z2522 121)⟩,⟨⟨(R u107 Z516 107),Z3500,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u57 Z1225 57),(R Z4036 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1940 70),Z2664⟩,⟨⟨(R u71 Z726 71),Z3708,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1405,Z4121,Z1405,Z1405⟩,(R u107 Z2214 107),Z2803⟩,⟨⟨Z905,Z3881,Z905,Z905⟩,Z1553,Z2367,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3106 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z948,Z3911,Z948,Z948⟩,(R u96 Z1614 96),Z2410⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3328,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1103 70),Z3985,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u107 Z1783 107),Z2580⟩,⟨⟨Z616,Z3568,Z616,Z616⟩,⟨(R Z1293 u58 58),Z4059,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1991 71),Z2727⟩,⟨⟨(R u1 Z806 1),Z3775,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1460,Z4150,Z1460,Z1460⟩,Z2277,Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3207 u122 122) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z978,Z3931,Z978,Z978⟩,(R u96 Z1634 96),Z2435⟩,⟨⟨Z391,Z3386,Z391,Z391⟩,⟨(R u71 Z1146 71),(R Z4005 u53 53),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1863,Z2623⟩,⟨⟨(R u6 Z651 6),Z3608,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1346 u59 59),(R Z4078 u100 100),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2033,Z2764⟩,⟨⟨Z849,Z3826,Z849,Z849⟩,⟨Z1491,Z4166,Z1491,Z1491⟩,(R (R Z2327 u105 105) u125 125),Z2859⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z3260 u123 123) u125 125),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1031,Z3948,Z1031,Z1031⟩,(R u65 Z1670 65),Z2485⟩,⟨⟨Z453,Z3470,Z453,Z453⟩,⟨Z1193,(R Z4023 u76 76),Z1193,Z1193⟩,(R u6 Z1909 6),Z2652⟩,⟨⟨(R u7 Z695 7),Z3661,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1379,(R (R Z4108 u53 53) u100 100),Z1379,Z1379⟩,Z2124,Z2787⟩,⟨⟨Z884,Z3863,Z884,Z884⟩,(R u96 Z1520 96),Z2348,Z2892⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u96 Z3305 96),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1065 6),(R Z3969 u53 53),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1718,(R u121 Z2529 121)⟩,⟨⟨(R u44 Z536 44),Z3509,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R u57 Z1234 57),Z4041,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1947 70),Z2674⟩,⟨⟨(R u71 Z732 71),Z3732,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u96 Z1412 96),Z4134,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2811⟩,⟨⟨Z916,Z3885,Z916,Z916⟩,(R u96 Z1562 96),Z2372,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3118 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,Z3917,Z952,Z952⟩,(R u96 Z1618 96),(R u107 Z2414 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3339,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1116 7),(R Z3991 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1795 u100 100),(R Z2589 u122 122)⟩,⟨⟨Z625,Z3575,Z625,Z625⟩,⟨Z1307,Z4063,Z1307,Z1307⟩,(R u71 Z1999 71),Z2736⟩,⟨⟨(R u65 Z821 65),Z3783,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1468,Z4154,Z1468,Z1468⟩,Z2297,Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3211,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z992,Z3935,Z992,Z992⟩,(R u96 Z1638 96),(R u44 Z2446 44)⟩,⟨⟨(R u65 Z405 65),Z3412,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z4009,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1881,Z2633⟩,⟨⟨(R u70 Z664 70),Z3620,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1356,Z4083,Z1356,Z1356⟩,Z2051,Z2768⟩,⟨⟨Z860,Z3830,Z860,Z860⟩,(R Z1505 u32 32),Z2331,Z2865⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3292,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1037,Z3952,Z1037,Z1037⟩,(R u65 Z1682 65),(R u57 Z2490 57)⟩,⟨⟨(R Z468 u76 76),Z3479,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u96 Z1200 96),(R (R Z4027 u53 53) u76 76),(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1920 6),Z2656⟩,⟨⟨(R u7 Z703 7),Z3675,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1389,(R Z4112 u100 100),Z1389,Z1389⟩,(R u44 Z2132 44),Z2792⟩,⟨⟨Z894,Z3873,Z894,Z894⟩,Z1526,Z2358,Z2898⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u96 Z3309 96),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1073 6),Z3973,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1736,Z2541⟩,⟨⟨(R u44 Z543 44),Z3517,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u121 Z1252 121),Z4045,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1958,Z2680⟩,⟨⟨Z752,Z3742,Z752,Z752⟩,⟨(R Z1425 u76 76),Z4138,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R u44 Z2236 44),Z2815⟩,⟨⟨Z925,Z3897,Z925,Z925⟩,(R u96 Z1566 96),Z2380,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3179 u58 58) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z963,Z3923,Z963,Z963⟩,(R u96 Z1622 96),(R u107 Z2419 107)⟩,⟨⟨Z368,Z3373,Z368,Z368⟩,⟨(R u7 Z1124 7),Z3997,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u44 Z1804 44),Z2594⟩,⟨⟨Z633,Z3589,Z633,Z633⟩,⟨(R Z1319 u122 122),Z4069,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2004 71),Z2745⟩,⟨⟨(R u65 Z830 65),Z3789,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1478 u125 125),(R Z4158 u53 53),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2302,Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3234 u59 59) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1000,Z3939,Z1000,Z1000⟩,(R u1 Z1647 1),Z2465⟩,⟨⟨Z421,Z3425,Z421,Z421⟩,⟨Z1163,Z4013,Z1163,Z1163⟩,Z1889,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3639,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1370 u123 123),Z4087,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u57 Z2070 57),(R Z2777 u53 53)⟩,⟨⟨Z870,Z3839,Z870,Z870⟩,(R u96 Z1511 96),Z2337,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u96 Z3297 96),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,Z3958,Z1045,Z1045⟩,Z1696,(R u57 Z2503 57)⟩,⟨⟨Z480,Z3489,Z480,Z480⟩,⟨Z1212,(R Z4031 u76 76),Z1212,Z1212⟩,(R u6 Z1925 6),Z2660⟩,⟨⟨(R u71 Z717 71),Z3689,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1400 u32 32),Z4117,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2797⟩,⟨⟨Z898,Z3877,Z898,Z898⟩,Z1547,Z2362,Z2903⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3318,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1086 70),Z3977,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1744,(R Z2565 u58 58)⟩,⟨⟨Z596,Z3524,Z596,Z596⟩,⟨(R u121 Z1260 121),Z4049,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1968 7),Z2688⟩,⟨⟨(R u96 Z775 96),Z3756,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1440,(R Z4142 u53 53),Z1440,Z1440⟩,(R u44 Z2240 44),(R Z2830 u53 53)⟩,⟨⟨Z931,(R Z3903 u76 76),Z931,Z931⟩,Z1571,Z2385,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z942,Z3908,Z942,Z942⟩,Z1578,Z2398⟩,⟨⟨(R u71 Z311 71),Z3324,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1099 70),Z3982,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,Z2573⟩,⟨⟨Z610,Z3563,Z610,Z610⟩,⟨Z1275,Z4056,Z1275,Z1275⟩,(R u7 Z1978 7),(R Z2697 u100 100)⟩,⟨⟨(R u1 Z798 1),Z3767,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1455,Z4147,Z1455,Z1455⟩,(R u44 (R Z2247 u43 43) 44),Z2836⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3204,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z975,Z3928,Z975,Z975⟩,(R u96 Z1627 96),(R u107 Z2425 107)⟩,⟨⟨(R u1 Z383 1),Z3382,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1139 71),Z4002,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1822,(R Z2616 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3602,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1339,Z4074,Z1339,Z1339⟩,Z2023,(R Z2751 u125 125)⟩,⟨⟨Z840,Z3823,Z840,Z840⟩,⟨Z1487,Z4163,Z1487,Z1487⟩,(R (R Z2323 u105 105) u125 125),Z2856⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3257,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1009,Z3945,Z1009,Z1009⟩,(R u1 Z1656 1),(R Z2482 u108 108)⟩,⟨⟨Z437,Z3446,Z437,Z437⟩,⟨(R Z1189 u32 32),(R Z4018 u76 76),(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R Z1901 u69 69),Z2649⟩,⟨⟨Z682,Z3652,Z682,Z682⟩,⟨Z1375,(R Z4105 u100 100),Z1375,Z1375⟩,(R Z2086 u43 43),Z2784⟩,⟨⟨Z878,Z3860,Z878,Z878⟩,Z1517,Z2343,Z2886⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3302,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1056 u69 69),Z3966,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1710,(R u121 Z2523 121)⟩,⟨⟨(R u107 Z519 107),Z3501,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u57 Z1226 57),Z4037,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1941 70),Z2665⟩,⟨⟨(R u71 Z727 71),Z3710,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u96 Z1406 96),Z4122,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2804⟩,⟨⟨Z907,Z3882,Z907,Z907⟩,(R Z1555 u32 32),Z2368,Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3111 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z949,Z3912,Z949,Z949⟩,(R u96 Z1615 96),Z2411⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3331,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1105,Z3986,Z1105,Z1105⟩,Z1784,Z2583⟩,⟨⟨Z618,Z3570,Z618,Z618⟩,⟨(R Z1294 u58 58),Z4060,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1993 71),Z2729⟩,⟨⟨(R u1 Z808 1),Z3776,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1462,Z4151,Z1462,Z1462⟩,Z2280,Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3208 u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z981,Z3932,Z981,Z981⟩,(R u96 Z1635 96),(R u44 Z2436 44)⟩,⟨⟨(R u65 Z396 65),Z3388,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1148 71),(R Z4006 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1875 u5 5) u53 53),Z2626⟩,⟨⟨(R u6 Z653 6),Z3610,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1348 u59 59),Z4079,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2034,Z2765⟩,⟨⟨Z854,Z3827,Z854,Z854⟩,⟨Z1499,Z4167,Z1499,Z1499⟩,(R (R Z2328 u105 105) u125 125),Z2860⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3261 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1032,Z3949,Z1032,Z1032⟩,(R u65 Z1673 65),(R Z2486 u108 108)⟩,⟨⟨Z454,Z3472,Z454,Z454⟩,⟨(R u96 Z1194 96),(R Z4024 u76 76),(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1912 6),Z2653⟩,⟨⟨(R u7 Z697 7),Z3663,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1383,(R Z4109 u100 100),Z1383,Z1383⟩,Z2126,Z2788⟩,⟨⟨Z886,Z3864,Z886,Z886⟩,(R u96 Z1522 96),Z2351,Z2894⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u96 Z3306 96),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1067 6),(R Z3970 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1724,(R u121 Z2531 121)⟩,⟨⟨(R u44 Z537 44),Z3510,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u121 Z1246 121),Z4042,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1949 70),Z2675⟩,⟨⟨Z735,Z3733,Z735,Z735⟩,⟨(R u96 Z1414 96),(R Z4135 u53 53),(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2812⟩,⟨⟨Z919,Z3886,Z919,Z919⟩,(R u96 Z1563 96),Z2374,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3124 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z955,Z3918,Z955,Z955⟩,(R u96 Z1619 96),(R u107 Z2415 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3341,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),(R Z3992 u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1800,(R Z2591 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3577,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,(R Z4065 u100 100),Z1312,Z1312⟩,(R u71 Z2000 71),Z2738⟩,⟨⟨(R u65 Z824 65),Z3784,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1471,Z4155,Z1471,Z1471⟩,Z2299,Z2845⟩⟩,⟨⟨⟨Z88,Z3231,Z88,Z88⟩,⟨Z995,Z3936,Z995,Z995⟩,(R u96 Z1639 96),(R Z2459 u64 64)⟩,⟨⟨(R u65 Z408 65),Z3413,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1155 71),Z4010,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1883,Z2639⟩,⟨⟨(R u70 Z667 70),Z3625,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1360,Z4084,Z1360,Z1360⟩,(R Z2059 u100 100),Z2770⟩,⟨⟨Z863,Z3833,Z863,Z863⟩,(R u96 Z1508 96),Z2332,Z2871⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u96 Z3294 96),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1039,(R Z3955 u100 100),Z1039,Z1039⟩,(R Z1687 u105 105),(R u57 Z2496 57)⟩,⟨⟨(R Z469 u76 76),Z3481,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1202,(R Z4028 u76 76),Z1202,Z1202⟩,(R u6 Z1921 6),Z2657⟩,⟨⟨(R u7 Z704 7),Z3677,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1390,Z4114,Z1390,Z1390⟩,(R Z2142 u58 58),Z2793⟩,⟨⟨Z895,Z3874,Z895,Z895⟩,Z1532,Z2359,Z2899⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u96 Z3310 96),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1074 6),Z3974,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1741 u100 100),Z2548⟩,⟨⟨Z580,Z3519,Z580,Z580⟩,⟨(R u121 Z1255 121),Z4046,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1962 7),Z2682⟩,⟨⟨(R Z760 u32 32),Z3746,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1428,Z4139,Z1428,Z1428⟩,(R u44 Z2237 44),Z2823⟩,⟨⟨Z926,Z3898,Z926,Z926⟩,(R u96 Z1567 96),Z2381,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3180 u58 58) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z964,Z3924,Z964,Z964⟩,(R u96 Z1623 96),(R u107 Z2420 107)⟩,⟨⟨(R u1 Z370 1),Z3375,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z3998,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1806,Z2595⟩,⟨⟨(R u6 Z635 6),Z3591,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1320 u122 122),Z4070,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2005,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3792,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1479 u125 125),(R Z4159 u53 53),(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2304,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3237 u59 59),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1001,Z3941,Z1001,Z1001⟩,(R u1 Z1649 1),Z2470⟩,⟨⟨Z424,Z3427,Z424,Z424⟩,⟨Z1170,Z4014,Z1170,Z1170⟩,Z1890,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3641,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1371 u123 123),Z4088,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u57 Z2072 57),Z2780⟩,⟨⟨Z872,Z3841,Z872,Z872⟩,Z1512,Z2339,Z2882⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3298,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1048,Z3961,Z1048,Z1048⟩,Z1699,(R Z2511 u53 53)⟩,⟨⟨(R Z496 u43 43),Z3491,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1216,Z4032,Z1216,Z1216⟩,Z1926,Z2661⟩,⟨⟨(R u71 Z720 71),Z3690,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1401 u32 32),(R Z4118 u53 53),(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2800⟩,⟨⟨Z900,Z3878,Z900,Z900⟩,Z1549,Z2363,Z2904⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3319,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1089 70),Z3978,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1745 u100 100),(R Z2567 u58 58)⟩,⟨⟨Z599,Z3545,Z599,Z599⟩,⟨(R u121 Z1261 121),(R Z4051 u100 100),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1971 7),Z2691⟩,⟨⟨(R u96 Z781 96),Z3757,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1450,Z4143,Z1450,Z1450⟩,(R u44 Z2241 44),(R Z2832 u53 53)⟩,⟨⟨Z933,(R Z3904 u76 76),Z933,Z933⟩,Z1572,Z2386,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z945,Z3909,Z945,Z945⟩,Z1579,(R Z2404 u43 43)⟩,⟨⟨(R u71 Z312 71),Z3325,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1100 70),Z3983,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1758,Z2577⟩,⟨⟨Z612,Z3564,Z612,Z612⟩,⟨(R Z1291 u58 58),Z4057,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1979,(R Z2698 u100 100)⟩,⟨⟨(R u1 Z802 1),Z3769,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1457,(R Z4148 u53 53),Z1457,Z1457⟩,(R u44 (R Z2248 u43 43) 44),Z2837⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3205 u122 122) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z976,(R Z3929 u53 53),Z976,Z976⟩,(R u96 Z1628 96),(R u107 Z2427 107)⟩,⟨⟨(R u1 Z385 1),Z3384,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1142 71),Z4003,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3603,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1344 u59 59),Z4075,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2025,(R Z2752 u125 125)⟩,⟨⟨Z845,Z3824,Z845,Z845⟩,⟨Z1488,Z4164,Z1488,Z1488⟩,(R (R Z2325 u105 105) u125 125),Z2857⟩⟩,⟨⟨⟨Z161,(R (R Z3258 u123 123) u125 125),Z161,Z161⟩,⟨(R (R Z1027 u5 5) u53 53),Z3946,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1659 1),(R Z2483 u108 108)⟩,⟨⟨Z440,Z3458,Z440,Z440⟩,⟨Z1190,(R (R Z4020 u76 76) u100 100),Z1190,Z1190⟩,(R Z1902 u69 69),Z2650⟩,⟨⟨Z686,Z3654,Z686,Z686⟩,⟨Z1377,(R Z4106 u100 100),Z1377,Z1377⟩,Z2117,Z2785⟩,⟨⟨Z880,Z3861,Z880,Z880⟩,(R u96 Z1518 96),Z2345,Z2890⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z3303 96),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z3967,Z1057,Z1057⟩,Z1715,(R u121 Z2525 121)⟩,⟨⟨(R Z521 u76 76),Z3505,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u57 Z1229 57),Z4039,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1944 70),Z2666⟩,⟨⟨(R u71 Z729 71),Z3725,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u96 Z1408 96),Z4132,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2805⟩,⟨⟨Z911,Z3883,Z911,Z911⟩,(R Z1558 u32 32),Z2369,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3112 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,(R Z3915 u100 100),Z950,Z950⟩,(R u96 Z1616 96),Z2412⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3333,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1110,Z3987,Z1110,Z1110⟩,(R u107 Z1786 107),Z2586⟩,⟨⟨Z619,Z3572,Z619,Z619⟩,⟨(R Z1295 u58 58),Z4061,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1994 71),Z2730⟩,⟨⟨(R u1 Z811 1),Z3778,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1465,Z4152,Z1465,Z1465⟩,Z2283,Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,Z3933,Z986,Z986⟩,(R u96 Z1636 96),Z2437⟩,⟨⟨(R u65 Z399 65),Z3390,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1150 71),Z4007,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1879,Z2627⟩,⟨⟨Z656,Z3611,Z656,Z656⟩,⟨Z1350,Z4081,Z1350,Z1350⟩,Z2039,Z2766⟩,⟨⟨Z856,Z3828,Z856,Z856⟩,Z1500,Z2329,Z2862⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3263 u123 123) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1034,Z3950,Z1034,Z1034⟩,(R u65 Z1676 65),(R Z2487 u108 108)⟩,⟨⟨Z457,Z3473,Z457,Z457⟩,⟨Z1196,(R Z4025 u76 76),Z1196,Z1196⟩,(R u6 Z1915 6),Z2654⟩,⟨⟨(R u7 Z700 7),Z3665,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1384,(R Z4110 u100 100),Z1384,Z1384⟩,(R u44 Z2128 44),Z2790⟩,⟨⟨Z889,Z3866,Z889,Z889⟩,(R u96 Z1523 96),Z2356,Z2895⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3307,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1069 6),Z3971,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1725,(R u121 Z2532 121)⟩,⟨⟨(R u44 Z540 44),Z3512,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u121 Z1249 121),(R Z4043 u53 53),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1950 70),Z2677⟩,⟨⟨Z743,Z3735,Z743,Z743⟩,⟨Z1416,Z4136,Z1416,Z1416⟩,(R u44 Z2234 44),Z2813⟩,⟨⟨Z921,Z3895,Z921,Z921⟩,(R u96 Z1564 96),Z2377,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,Z3921,Z956,Z956⟩,(R u96 Z1620 96),Z2416⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3353,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z3993,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u44 Z1801 44),(R Z2592 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3579,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1317 u122 122),Z4066,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2002 71),Z2739⟩,⟨⟨(R u65 Z826 65),Z3786,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1476 u125 125),Z4156,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2300,Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3232 u59 59) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z998,Z3937,Z998,Z998⟩,Z1640,Z2463⟩,⟨⟨(R u65 Z411 65),Z3415,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1156 71),Z4011,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1884,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z668 70),Z3633,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1362,(R Z4085 u53 53),Z1362,Z1362⟩,(R Z2060 u100 100),Z2771⟩,⟨⟨Z866,Z3835,Z866,Z866⟩,(R u96 Z1509 96),Z2333,Z2875⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3295,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1041,(R Z3956 u100 100),Z1041,Z1041⟩,Z1693,(R u57 Z2497 57)⟩,⟨⟨Z474,Z3486,Z474,Z474⟩,⟨(R u96 Z1204 96),(R Z4029 u76 76),(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u6 Z1923 6),Z2658⟩,⟨⟨(R u7 Z706 7),Z3680,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1391,Z4115,Z1391,Z1391⟩,Z2161,Z2794⟩,⟨⟨Z896,Z3875,Z896,Z896⟩,Z1534,Z2360,Z2901⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3311,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1076 6),Z3975,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1742 u100 100),(R Z2562 u58 58)⟩,⟨⟨Z584,Z3521,Z584,Z584⟩,⟨(R u121 Z1257 121),Z4047,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1965 7),Z2684⟩,⟨⟨(R u96 Z768 96),Z3749,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1431,Z4140,Z1431,Z1431⟩,(R u44 Z2238 44),Z2824⟩,⟨⟨Z928,Z3901,Z928,Z928⟩,(R u96 Z1569 96),Z2382,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3181 u58 58) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,Z3925,Z966,Z966⟩,(R u96 Z1624 96),(R u107 Z2421 107)⟩,⟨⟨(R u1 Z373 1),Z3376,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z3999,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u44 Z1810 44),Z2607⟩,⟨⟨(R u6 Z638 6),Z3593,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1321 u122 122),Z4071,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2011,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3816,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1480 u125 125),(R Z4160 u53 53),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2306,Z2853⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3245,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,Z3942,Z1002,Z1002⟩,(R u1 Z1650 1),Z2471⟩,⟨⟨Z427,Z3441,Z427,Z427⟩,⟨Z1176,(R Z4015 u76 76),Z1176,Z1176⟩,Z1892,(R Z2646 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3644,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1372 u123 123),Z4089,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u57 Z2074 57),Z2781⟩,⟨⟨Z873,Z3854,Z873,Z873⟩,Z1513,Z2340,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u96 Z3299 96),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z3963,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1701,(R u121 Z2516 121)⟩,⟨⟨Z512,Z3495,Z512,Z512⟩,⟨(R u57 Z1220 57),Z4033,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1935 70),Z2662⟩,⟨⟨(R u71 Z721 71),Z3696,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u96 Z1402 96),Z4119,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R (R Z2168 u105 105) u122 122),Z2801⟩,⟨⟨Z902,Z3879,Z902,Z902⟩,Z1550,Z2365,Z2906⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3320,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1091 70),(R Z3979 u76 76),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2568⟩,⟨⟨(R Z601 u5 5),Z3546,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1263,Z4052,Z1263,Z1263⟩,(R u7 Z1974 7),(R Z2694 u100 100)⟩,⟨⟨(R Z787 u76 76),Z3759,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1451,Z4144,Z1451,Z1451⟩,(R u44 Z2242 44),Z2833⟩,⟨⟨Z935,Z3905,Z935,Z935⟩,Z1573,Z2390,Z3096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
