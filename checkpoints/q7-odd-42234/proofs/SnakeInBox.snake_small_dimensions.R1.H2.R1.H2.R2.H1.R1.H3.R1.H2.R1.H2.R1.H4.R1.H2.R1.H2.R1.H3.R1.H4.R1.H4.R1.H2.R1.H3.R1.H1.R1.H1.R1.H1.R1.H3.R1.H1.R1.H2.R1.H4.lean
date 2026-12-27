import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277089) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 100066832859176) (lf 26940786663461) (lf 26940786663461)) (lf 125908377247941) (lf 53332690051161)) (node (node (lf 1302673) (lf 3424597) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 128657088397396) (lf 12819226795) (lf 12819226795)) (lf 15906480331) (lf 827433)) (node (node (lf 963857191810515078) (lf 3408255) (lf 963857191810515078) (lf 963857191810515078)) (lf 3825639449) (lf 120960574849172) (lf 140203773485263)) (node (node (lf 1318945) (lf 1785863) (lf 1318945) (lf 1318945)) (lf 4228341807) (lf 122060489179290) (lf 140754603065534))) (node (node (node (lf 1597603) (lf 3195179) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 116560312827956) (lf 58827831894059) (lf 58827831894059)) (lf 118211393167559) (lf 141302345474257)) (node (node (lf 1319057) (lf 3375457) (lf 1319057) (lf 1319057)) (node (lf 97318323159184) (lf 16644784248) (lf 97318323159184) (lf 97318323159184)) (lf 7449862223) (lf 15906726091)) (node (node (lf 120407194837147) (lf 11275378728) (lf 120407194837147) (lf 120407194837147)) (lf 136351858458792) (lf 122060287959190) (lf 1657385143260282928)) (node (node (lf 10699336765825203077155) (lf 196625) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 140200551866527) (lf 121510733455565) (lf 3252619))) (node (node (node (lf 1122439) (lf 3522871) (lf 1122439) (lf 1122439)) (node (lf 4094009387) (lf 125356540198966) (lf 4094009387) (lf 4094009387)) (lf 110514274869385) (lf 1925283)) (node (node (lf 46730922074131) (lf 3506539) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363446580124630417428) (lf 138553901154406) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6510223437) (lf 8389501029)) (node (node (lf 4093878293) (lf 15033475168) (lf 4093878293) (lf 4093878293)) (lf 104466155389082) (lf 66526963769429) (lf 8523833451)) (node (node (lf 99517413499043) (lf 1785873) (lf 99517413499043) (lf 99517413499043)) (lf 1441184869865881632) (lf 9298154428528259072156) (lf 3178765))) (node (node (node (lf 1417361) (lf 3342661) (lf 1417361) (lf 1417361)) (node (lf 15906349229) (lf 139650460008506) (lf 15906349229) (lf 15906349229)) (lf 129207314800843) (lf 16040911015)) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 48933972369429) (lf 7449960551)) (node (node (lf 6375612447) (lf 196615) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 136904298930389) (lf 140754468700348)) (node (node (lf 56628540203047) (lf 11274616856) (lf 56628540203047) (lf 56628540203047)) (lf 46734412128323) (lf 140202833862871) (lf 3293461)))) (node (node (node (node (lf 548871) (lf 3178789) (lf 548871) (lf 548871)) (node (lf 101716168319113) (lf 117659019165736) (lf 101716168319113) (lf 101716168319113)) (lf 8412670172895966150788) (lf 53332555735073)) (node (node (lf 1433735) (lf 3359063) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 14631485526) (lf 16040583343) (lf 16040583343)) (lf 14832738501) (lf 991305)) (node (node (lf 48929945346069) (lf 3539327) (lf 48929945346069) (lf 48929945346069)) (lf 66524279119897) (lf 52232641470487) (lf 1144045712696983758)) (node (node (lf 2214830105) (lf 15301640199) (lf 2214830105) (lf 2214830105)) (lf 4228309023) (lf 53332555767837) (lf 141304359002337))) (node (node (node (lf 172037) (lf 3195187) (lf 172037) (lf 172037)) (node (lf 102816082665643) (lf 125356405981236) (lf 102816082665643) (lf 102816082665643)) (lf 127008023044291) (lf 9445746397716005191840)) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 126458870415456) (lf 3557187603) (lf 3557187603)) (lf 16040730831) (lf 16040943787)) (node (node (lf 102815008776339) (lf 12214902838) (lf 102815008776339) (lf 102815008776339)) (lf 94905178124558541550665770) (lf 1777753) (lf 203417839091762)) (node (node (lf 1400995) (lf 12080021521) (lf 1400995) (lf 1400995)) (lf 1144019321196298414) (lf 139103053766813) (lf 3326211))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (node (lf 7315267629) (lf 138550679928886) (lf 7315267629) (lf 7315267629)) (lf 7969930299079227113608) (lf 7315693605)) (node (node (lf 46732801155093) (lf 3441009) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 139653681234026) (lf 103915996881045) (lf 103915996881045)) (lf 123709085556937) (lf 68726792429613)) (node (node (lf 10537361557) (lf 15436128358) (lf 10537361557) (lf 10537361557)) (lf 4094124061) (lf 66526426865689) (lf 68726792364093)) (node (node (lf 125906229469349) (lf 15301640209) (lf 125906229469349) (lf 125906229469349)) (lf 5570601027) (lf 69825498701911) (lf 3293453))) (node (node (node (lf 1679493) (lf 3424585) (lf 1679493) (lf 1679493)) (node (lf 3288719399) (lf 123158724870216) (lf 3288719399) (lf 3288719399)) (lf 1679437) (lf 843877)) (node (node (lf 47830836387863) (lf 3539321) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552431766) (lf 12544200349672429731908) (lf 8523735143)) (node (node (lf 4228112407) (lf 12080021511) (lf 4228112407) (lf 4228112407)) (lf 139100906021045) (lf 1008925627905638600) (lf 69826438225983)) (node (node (lf 100616656707747) (lf 13422362648) (lf 100616656707747) (lf 100616656707747)) (lf 55531042054213) (lf 122610245099727) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (node (lf 792726454291169416) (lf 126455112319016) (lf 792726454291169416) (lf 792726454291169416)) (lf 56630687899719) (lf 12986944728738332016672)) (node (node (lf 1695919) (lf 3490135) (lf 1695919) (lf 1695919)) (node (lf 401455) (lf 128657222615126) (lf 401455) (lf 401455)) (lf 1695823) (lf 1925227)) (node (node (lf 48930482233365) (lf 1106053) (lf 48930482233365) (lf 48930482233365)) (lf 66524279021593) (lf 103366625961301253300994070) (lf 909421)) (node (node (lf 87046200935750735069642768) (lf 15704342535) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216705591) (lf 68725718556701) (lf 141304291885280))) (node (node (node (lf 1220741) (lf 3473717) (lf 1220741) (lf 1220741)) (node (lf 102816082649251) (lf 138550545711156) (lf 102816082649251) (lf 102816082649251)) (lf 8486466154191170060422) (lf 1892581)) (node (node (lf 3422740499) (lf 3424613) (lf 3422740499) (lf 3422740499)) (node (lf 3959840803) (lf 139653010145376) (lf 3959840803) (lf 3959840803)) (lf 14966972615) (lf 1941613)) (node (node (lf 837756402579759250) (lf 13422862408) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124557991190806554) (lf 48934106603545) (lf 17181909208)) (node (node (lf 55528894275619) (lf 12482723857) (lf 55528894275619) (lf 55528894275619)) (lf 4228358193) (lf 139103322218701) (lf 3482023))) (node (node (node (lf 900799099506311300) (lf 3440961) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234469) (lf 117660227125306) (lf 11611234469) (lf 11611234469)) (lf 972891882211803272) (lf 15906676901)) (node (node (lf 83418980840616371454885892) (lf 3359091) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103366241058964) (lf 1008921229187940496) (lf 139104127590605)) (node (node (lf 12684894365) (lf 16644087928) (lf 12684894365) (lf 12684894365)) (lf 68723570860085) (lf 66526426767385) (lf 14020088513050138345532)) (node (node (lf 8412526037914533249156) (lf 15704342545) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11880072519325024026691) (lf 69825364418639) (lf 3244303))) (node (node (node (lf 918828892453732484) (lf 3195211) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7449468971) (lf 136352864600136) (lf 7449468971) (lf 7449468971)) (lf 6241787981) (lf 991335)) (node (node (lf 84022336846697872777953286) (lf 3391869) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339772813337) (lf 12544200349672429617172) (lf 8523735087)) (node (node (lf 14966595743) (lf 12482723847) (lf 14966595743) (lf 14966595743)) (lf 139100905971869) (lf 122610379350219) (lf 14093884496544365527102)) (node (node (lf 127005875314855) (lf 15033171992) (lf 127005875314855) (lf 127005875314855)) (lf 97926681115943859833552900) (lf 140202699612319) (lf 3473689)))) (node (node (node (node (lf 1335431) (lf 3375401) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (lf 98531217785703672605851654) (lf 123710025179345)) (node (node (lf 270353) (lf 3342685) (lf 270353) (lf 270353)) (node (lf 401449) (lf 15034171488) (lf 401449) (lf 401449)) (lf 5302214727) (lf 13355938164705535279146)) (node (node (lf 84628054252200188107194376) (lf 1187973) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614280873) (lf 122610110881991) (lf 893009)) (node (node (lf 2885984291) (lf 16912449543) (lf 2885984291) (lf 2885984291)) (lf 105015911309487) (lf 123709890978005) (lf 3187075))) (node (node (node (lf 73735) (lf 3408183) (lf 73735) (lf 73735)) (node (lf 1053944579064422562) (lf 116560447045686) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4899528713) (lf 1925351)) (node (node (lf 10403111059) (lf 3359083) (lf 10403111059) (lf 10403111059)) (node (lf 31339638579221) (lf 138553766936676) (lf 31339638579221) (lf 31339638579221)) (lf 1712209) (lf 7315742765)) (node (node (lf 6241361947) (lf 14362386518) (lf 6241361947) (lf 6241361947)) (lf 104466222637226) (lf 66526426882121) (lf 140754200232120)) (node (node (lf 88253503491431971867082756) (lf 14227767313) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441185969646010416) (lf 9298167940976811344076) (lf 3178761))) (node (node (node (lf 368669) (lf 3547567) (lf 368669) (lf 368669)) (node (lf 12685025453) (lf 126456320278586) (lf 12685025453) (lf 12685025453)) (lf 120410416455883) (lf 1892455)) (node (node (lf 117110136348821) (lf 3539315) (lf 117110136348821) (lf 117110136348821)) (lf 11437233557518980268054) (lf 5839151171) (lf 1067481769849749676)) (node (node (lf 14832607389) (lf 17046741118) (lf 14832607389) (lf 14832607389)) (lf 4094074909) (lf 123709622509769) (lf 141304224653501)) (node (node (lf 30239724216359) (lf 16912449553) (lf 30239724216359) (lf 30239724216359)) (lf 13624729795) (lf 123710025195727) (lf 3178773))) (node (node (node (lf 385031) (lf 3178833) (lf 385031) (lf 385031)) (node (lf 11879702695) (lf 14631469140) (lf 11879702695) (lf 11879702695)) (lf 100344827939109294114947140) (lf 8121016361)) (node (node (lf 118208171532435) (lf 3506557) (lf 118208171532435) (lf 118208171532435)) (lf 8120639543) (lf 121510330671253) (lf 69826438324271)) (node (node (lf 12819095703) (lf 14227767303) (lf 12819095703) (lf 12819095703)) (lf 1135011022429847708) (lf 122060556427466) (lf 141304358887615)) (node (node (lf 6715398561535624495238) (lf 16643981336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 125908377182403) (lf 9371954918371161129118) (lf 3195163))))) (node (node (node (node (node (lf 286725) (lf 3293473) (lf 286725) (lf 286725)) (node (lf 89462576903014139050622984) (lf 102265856147496) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7822338331541218279556) (lf 53332690051153)) (node (node (lf 1433745) (lf 3473749) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 136353669906516) (lf 16040452267) (lf 16040452267)) (lf 14027432133) (lf 8121000009)) (node (node (lf 963870385950048390) (lf 3441023) (lf 963870385950048390) (lf 963870385950048390)) (lf 8120639541) (lf 990910679573102740) (lf 140203773485231)) (node (node (lf 2214846489) (lf 1785991) (lf 2214846489) (lf 2214846489)) (lf 4228341791) (lf 1810525) (lf 140754602934462))) (node (node (node (lf 873787397950718084) (lf 3244331) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831861283) (lf 117659824472116) (lf 58827831861283) (lf 58827831861283)) (lf 127007486189767) (lf 141302345474209)) (node (node (lf 1450129) (lf 3408225) (lf 1450129) (lf 1450129)) (node (lf 3691421747) (lf 16913219708) (lf 3691421747) (lf 3691421747)) (lf 14027448523) (lf 15906726059)) (node (node (lf 102814874558611) (lf 12080021509) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 118761685827734) (lf 1007699)) (node (node (lf 11476967587) (lf 1187864) (lf 11476967587) (lf 11476967587)) (lf 140200551833775) (lf 139103053766869) (lf 3260675))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 7315234859) (lf 126456051843126) (lf 7315234859) (lf 7315234859)) (lf 119310502125705) (lf 1053968771944300706)) (node (node (lf 46732801122323) (lf 3539307) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363464594523139899412) (lf 139653412798566) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6510223433) (lf 7315693645)) (node (node (lf 6241361941) (lf 15301640197) (lf 6241361941) (lf 6241361941)) (lf 1548349) (lf 53332287332377) (lf 8523833403)) (node (node (lf 125906229436579) (lf 1786001) (lf 125906229436579) (lf 125906229436579)) (lf 1597507) (lf 9298167940976408625308) (lf 3195149))) (node (node (node (lf 1679505) (lf 3211591) (lf 1679505) (lf 1679505)) (node (lf 8707709976289488486564) (lf 116561655005256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314768067) (lf 15503777959)) (node (node (lf 30238247673875) (lf 3449251) (lf 30238247673875) (lf 30238247673875)) (lf 104465954168998) (lf 51132995625029) (lf 8523735147)) (node (node (lf 2080595991) (lf 1105944) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 136903762026697) (lf 139104060407996)) (node (node (lf 88858040197222780681601030) (lf 12080021528) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55531042021443) (lf 123710025162911) (lf 3326229)))) (node (node (node (node (lf 286739) (lf 3195173) (lf 286739) (lf 286739)) (node (lf 101716705222793) (lf 14631108648) (lf 101716705222793) (lf 101716705222793)) (lf 1630279) (lf 12986944728738600517712)) (node (node (lf 1695879) (lf 3408215) (lf 1695879) (lf 1695879)) (node (lf 8781505959783715651750) (lf 123159664394326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906480325) (lf 991273)) (node (node (lf 31338296188951) (lf 57349) (lf 31338296188951) (lf 31338296188951)) (lf 3825541145) (lf 47834326425623) (lf 1144045712696983726)) (node (node (lf 53328528777241) (lf 15301927012) (lf 53328528777241) (lf 53328528777241)) (lf 8523341879) (lf 68725987057741) (lf 141304358969569))) (node (node (node (lf 303109) (lf 3375413) (lf 303109) (lf 303109)) (node (lf 129204361732267) (lf 126455917625396) (lf 129204361732267) (lf 129204361732267)) (lf 127008023109831) (lf 9445746397716005126304)) (node (node (lf 1812111379) (lf 3539297) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 128657893703776) (lf 3959873587) (lf 3959873587)) (lf 13893198023) (lf 131407411765419)) (node (node (lf 120407194820755) (lf 12482723845) (lf 120407194820755) (lf 120407194820755)) (lf 94905178124558541550665754) (lf 53332287348821) (lf 2039929)) (node (node (lf 1351717) (lf 12080783412) (lf 1351717) (lf 1351717)) (lf 1144019321196298398) (lf 123709890928845) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234853) (lf 139650191573046) (lf 7315234853) (lf 7315234853)) (lf 936859236700815496) (lf 6778560549)) (node (node (lf 46732801187861) (lf 3457393) (lf 46732801187861) (lf 46732801187861)) (node (lf 103366442524836) (lf 138555109113976) (lf 103366442524836) (lf 103366442524836)) (lf 941365585509941392) (lf 139104127639781)) (node (node (lf 12684861595) (lf 15704342533) (lf 12684861595) (lf 12684861595)) (lf 8389107771) (lf 66526963769417) (lf 1711436586065690716)) (node (node (lf 125906229502117) (lf 15302008932) (lf 125906229502117) (lf 125906229502117)) (lf 5033746499) (lf 53332690001951) (lf 3326221))) (node (node (node (lf 1417373) (lf 3457353) (lf 1417373) (lf 1417373)) (node (lf 7449485359) (lf 125357748158536) (lf 7449485359) (lf 7449485359)) (lf 5167996997) (lf 8121016421)) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (lf 104465886920854) (lf 12544200349672429731860) (lf 7449927759)) (node (node (lf 6375596055) (lf 12080701492) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 1117015867454570708) (lf 1720444884832075870)) (node (node (lf 127004935774371) (lf 14227767320) (lf 127004935774371) (lf 127004935774371)) (lf 55531042086981) (lf 140202699612375) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 128654135607336) (lf 828755251310133384) (lf 828755251310133384)) (lf 47834057990211) (lf 12986944727638820388896)) (node (node (lf 927837191354318982) (lf 3539287) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703017) (lf 136353804124246) (lf 3288703017) (lf 3288703017)) (lf 5436465223) (lf 59930564976683)) (node (node (lf 84628054252200188107210772) (lf 139269) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107974313) (lf 12617996333166656897046) (lf 7449976881)) (node (node (lf 88521290514576) (lf 15704580202) (lf 88521290514576) (lf 88521290514576)) (lf 69823216705583) (lf 12839366271999003951132) (lf 141304291852512))) (node (node (node (lf 1351813) (lf 3506485) (lf 1351813) (lf 1351813)) (node (lf 129205167055019) (lf 139650057355316) (lf 129205167055019) (lf 129205167055019)) (lf 8486466157489704943750) (lf 1925349)) (node (node (lf 5570256915) (lf 3457381) (lf 5570256915) (lf 5570256915)) (node (lf 3959840787) (lf 126459138850916) (lf 3959840787) (lf 3959840787)) (lf 16040714439) (lf 7315742821)) (node (node (lf 981871590655615122) (lf 14227767301) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559963) (lf 53332287348809) (lf 17181909176)) (node (node (lf 29140078370853) (lf 12483436602) (lf 29140078370853) (lf 29140078370853)) (lf 4228358177) (lf 139103322218653) (lf 3514795))) (node (node (node (lf 237585) (lf 3473729) (lf 237585) (lf 237585)) (node (lf 12684992683) (lf 14631256122) (lf 12684992683) (lf 12684992683)) (lf 1663051) (lf 15369543845)) (node (node (lf 99516339626131) (lf 3391859) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 5839167571) (lf 139104127590573)) (node (node (lf 14832378013) (lf 16912449541) (lf 14832378013) (lf 14832378013)) (lf 68723570860077) (lf 123709622509781) (lf 14020088513050138345532)) (node (node (lf 8412526040113556504708) (lf 15704662122) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13356277955) (lf 69825364418591) (lf 3260687))) (node (node (node (lf 253969) (lf 3244363) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 138551887888456) (lf 4228243495) (lf 4228243495)) (lf 6241755205) (lf 843849)) (node (node (lf 84023517438318590189256710) (lf 3416479) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524279136309) (lf 121510599237829) (lf 69826438324327)) (node (node (lf 10671579287) (lf 12483354682) (lf 10671579287) (lf 10671579287)) (lf 851282596235411612) (lf 122610379350171) (lf 1720444884026638398)) (node (node (lf 100617059360931) (lf 15301640216) (lf 100617059360931) (lf 100617059360931)) (lf 117111478853827) (lf 140202699579599) (lf 3490073)))) (node (node (node (node (lf 1597575) (lf 3408169) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 100067638165556) (lf 32438747504683) (lf 32438747504683)) (lf 113812943986883) (lf 141302345490649)) (node (node (lf 401425) (lf 3277151) (lf 401425) (lf 401425)) (node (lf 97318524526761) (lf 15302606948) (lf 97318524526761) (lf 97318524526761)) (lf 6375989323) (lf 13355992207901063725098)) (node (node (lf 1269787) (lf 196613) (lf 1269787) (lf 1269787)) (lf 101717040857256) (lf 122610110881943) (lf 892977)) (node (node (lf 2886000675) (lf 16912539772) (lf 2886000675) (lf 2886000675)) (lf 105015911309471) (lf 123709890977997) (lf 3195139))) (node (node (node (lf 188423) (lf 3424567) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 117659958689846) (lf 1417261) (lf 1417261)) (lf 5436416069) (lf 1892547)) (node (node (lf 84672462880915) (lf 3391851) (lf 84672462880915) (lf 84672462880915)) (node (lf 29140480991253) (lf 139653278580836) (lf 29140480991253) (lf 29140480991253)) (lf 53331750412361) (lf 68726792478821)) (node (node (lf 2214830101) (lf 1785861) (lf 2214830101) (lf 2214830101)) (lf 104466222637210) (lf 48934106505241) (lf 8523849851)) (node (node (lf 88255274378863047984037892) (lf 14228267092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969646010400) (lf 8265136760400524181660) (lf 3211529))) (node (node (node (lf 630829) (lf 3490115) (lf 630829) (lf 630829)) (node (lf 15906250925) (lf 128655343566906) (lf 15906250925) (lf 15906250925)) (lf 120410282221763) (lf 6912794663)) (node (node (lf 810733704834072708) (lf 3252619) (lf 810733704834072708) (lf 810733704834072708)) (lf 11437260579666835849238) (lf 5839151123) (lf 1135037413930401964)) (node (node (lf 1302559) (lf 1187847) (lf 1302559) (lf 1302559)) (lf 8389107765) (lf 136904298930391) (lf 141304224522429)) (node (node (lf 56628540153895) (lf 16912621692) (lf 56628540153895) (lf 56628540153895)) (lf 1630403) (lf 140202833862875) (lf 3195157))) (node (node (node (lf 385055) (lf 3227987) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (lf 14027432139) (lf 6912811049)) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (lf 31339772715033) (lf 120960776315076) (lf 69826438291535)) (node (node (lf 14966579351) (lf 14228185172) (lf 14966579351) (lf 14966579351)) (lf 1135011022027194524) (lf 122060556427418) (lf 141304358756543)) (node (node (lf 8486285992611741450374) (lf 16912449560) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111747322053) (lf 9371954918370892693662) (lf 3244315))))) (node (node (node (node (node (lf 155655) (lf 3424547) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 109962437656616) (lf 92919941079177) (lf 92919941079177)) (lf 8412634141899923931268) (lf 53332690051105)) (node (node (lf 1695889) (lf 3490133) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 138552693194836) (lf 12819226791) (lf 12819226791)) (lf 14832771277) (lf 8120999977)) (node (node (lf 963870386419851398) (lf 3473791) (lf 963870386419851398) (lf 963870386419851398)) (lf 31339638497305) (lf 1761367) (lf 140203773452495)) (node (node (lf 53328528793625) (lf 15033171975) (lf 53328528793625) (lf 53328528793625)) (lf 8523341883) (lf 53332555767885) (lf 140203706269886))) (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 10994520702001000833058) (lf 14631206964) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023060679) (lf 9445746397716005191888)) (node (node (lf 1712273) (lf 3440993) (lf 1712273) (lf 1712273)) (node (lf 3959857203) (lf 17047437438) (lf 3959857203) (lf 3959857203)) (lf 14027448519) (lf 130307900137643)) (node (node (lf 120407060603027) (lf 12080685108) (lf 120407060603027) (lf 120407060603027)) (lf 33539064487979) (lf 999917878962077846) (lf 1007667)) (node (node (lf 1351843) (lf 11274616849) (lf 1351843) (lf 1351843)) (lf 140200551833759) (lf 121510733455517) (lf 3285391))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 128655075131446) (lf 3288703013) (lf 3288703013)) (lf 119310502109321) (lf 1876069)) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363464596172608667668) (lf 136355146301546) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 101553310987325458780586000) (lf 8389501005)) (node (node (lf 6241624093) (lf 15301910628) (lf 6241624093) (lf 6241624093)) (lf 4094124085) (lf 66526426865737) (lf 8255266875)) (node (node (lf 99517413531813) (lf 15033171985) (lf 99517413531813) (lf 99517413531813)) (lf 4765294659) (lf 1826911) (lf 3244301))) (node (node (node (lf 1286277) (lf 3227975) (lf 1286277) (lf 1286277)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (lf 981897982156300482) (lf 131407143297191)) (node (node (lf 47830433718291) (lf 3473785) (lf 47830433718291) (lf 47830433718291)) (lf 104465954168982) (lf 51132995624981) (lf 7449960527)) (node (node (lf 4228112411) (lf 11274616839) (lf 4228112411) (lf 4228112411)) (lf 103916399665325) (lf 136904298930377) (lf 2089087)) (node (node (lf 88859811084653856798556166) (lf 12214255640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734412161093) (lf 140202833862863) (lf 3211543)))) (node (node (node (node (lf 548899) (lf 3227941) (lf 548899) (lf 548899)) (node (lf 6789194545579406164104) (lf 123156577386536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47833655337027) (lf 12986944728738600517664)) (node (node (lf 1433759) (lf 3424599) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 125358687682646) (lf 1450033) (lf 1450033)) (lf 15906611405) (lf 598057)) (node (node (lf 48930482233367) (lf 1105925) (lf 48930482233367) (lf 48930482233367)) (lf 8120639529) (lf 52232641372183) (lf 1076488969238724782)) (node (node (lf 6509830173) (lf 15435874311) (lf 6509830173) (lf 6509830173)) (lf 8523341871) (lf 68725987057693) (lf 141304224751841))) (node (node (node (lf 565253) (lf 3391797) (lf 565253) (lf 565253)) (node (lf 102815948431523) (lf 128654940913716) (lf 102815948431523) (lf 102815948431523)) (lf 7896134315035445444742) (lf 9445746397715736690848)) (node (node (lf 3422724115) (lf 3375461) (lf 3422724115) (lf 3422724115)) (node (lf 3691405347) (lf 136354475212896) (lf 3691405347) (lf 3691405347)) (lf 14966972619) (lf 15772246187)) (node (node (lf 120409073901723) (lf 12483338298) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550600218) (lf 48934106603593) (lf 206716306915384)) (node (node (lf 29139809902627) (lf 12214255633) (lf 29139809902627) (lf 29139809902627)) (lf 1144019321196232862) (lf 139103322218709) (lf 3416479))) (node (node (node (lf 79791760605864921497911300) (lf 3375425) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315365933) (lf 109963645616186) (lf 7315365933) (lf 7315365933)) (lf 972888033719779464) (lf 1603340847750348836)) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103366442524820) (lf 139654620758136) (lf 103366442524820) (lf 103366442524820)) (lf 1008921229322190992) (lf 139104127639757)) (node (node (lf 14832345243) (lf 15704563818) (lf 14832345243) (lf 14832345243)) (lf 33539064504365) (lf 53332287234073) (lf 1711436586065690684)) (node (node (lf 6641602578041397330052) (lf 15435874321) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5570617411) (lf 69825498701903) (lf 3162383))) (node (node (node (lf 1679517) (lf 3539273) (lf 1679517) (lf 1679517)) (node (lf 3154468903) (lf 126457259802696) (lf 3154468903) (lf 3154468903)) (lf 6241755211) (lf 6913040457)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (lf 1515577) (lf 12544182333624451366932) (lf 7449927727)) (node (node (lf 6375858207) (lf 12214255623) (lf 6375858207) (lf 6375858207)) (lf 139100906021021) (lf 1117015867454570696) (lf 1720444884832075838)) (node (node (lf 100617059377319) (lf 14362001432) (lf 100617059377319) (lf 100617059377319)) (lf 97926090784102505085681668) (lf 122610245099679) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1597573) (lf 1597573)) (node (lf 828759099802173576) (lf 136350717116456) (lf 828759099802173576) (lf 828759099802173576)) (lf 56630687883331) (lf 123710025212121)) (node (node (lf 1187857) (lf 3178845) (lf 1187857) (lf 1187857)) (node (lf 3288703017) (lf 138552827412566) (lf 3288703017) (lf 3288703017)) (lf 6376005711) (lf 13355992209000642732106)) (node (node (lf 84628054252196339615170568) (lf 1187845) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614297269) (lf 12617969311018801217558) (lf 909361)) (node (node (lf 1335331) (lf 16643981319) (lf 1335331) (lf 1335331)) (lf 69823216705567) (lf 12839492374438441746460) (lf 141304157634784))) (node (node (node (lf 1613957) (lf 3522869) (lf 1613957) (lf 1613957)) (node (lf 129205167022243) (lf 102266795671606) (lf 129205167022243) (lf 129205167022243)) (lf 1646665) (lf 1876163)) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (node (lf 92484965266054652776169490) (lf 128658162139236) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 16040845519) (lf 8389501035)) (node (node (lf 2214830107) (lf 14228168788) (lf 2214830107) (lf 2214830107)) (lf 103916399583387) (lf 66526963769431) (lf 140754200232120)) (node (node (lf 55528894308389) (lf 13422362641) (lf 55528894308389) (lf 55528894308389)) (lf 4228259873) (lf 139103053717709) (lf 3547567))) (node (node (node (lf 368657) (lf 3506497) (lf 368657) (lf 368657)) (node (lf 15906218155) (lf 123157785346106) (lf 15906218155) (lf 15906218155)) (lf 43435877294147) (lf 130307497435301)) (node (node (lf 117108525670547) (lf 3424627) (lf 117108525670547) (lf 117108525670547)) (lf 11437260579666835947558) (lf 5704933443) (lf 1135037413930598604)) (node (node (lf 12684861589) (lf 16912523388) (lf 12684861589) (lf 12684861589)) (lf 68723570860061) (lf 119311441764553) (lf 1711436585126035516)) (node (node (lf 1368103) (lf 16643981329) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 12913153249393488019486) (lf 3293455))) (node (node (node (lf 385041) (lf 3342667) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 139651399532616) (lf 7449600047) (lf 7449600047)) (lf 7315497029) (lf 843817)) (node (node (lf 84023517546408279781031942) (lf 3441021) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3825655849) (lf 121510599237781) (lf 61030076833839)) (node (node (lf 12819095707) (lf 13422362631) (lf 12819095707) (lf 12819095707)) (lf 1135011022429913260) (lf 121510733373595) (lf 14093884496544365527102)) (node (node (lf 127005875298467) (lf 15435874328) (lf 127005875298467) (lf 127005875298467)) (lf 125907571876035) (lf 140202699579551) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3457321) (lf 1335443) (lf 1335443)) (node (lf 32438613270563) (lf 102266661453876) (lf 32438613270563) (lf 32438613270563)) (lf 118210990497987) (lf 141302345490641)) (node (node (lf 663569) (lf 3318163) (lf 663569) (lf 663569)) (node (lf 97318457409680) (lf 15436824678) (lf 97318457409680) (lf 97318457409680)) (lf 6375989319) (lf 13355992209000575352874)) (node (node (lf 32437673631771) (lf 1089560) (lf 32437673631771) (lf 32437673631771)) (lf 136351858475188) (lf 122609976533143) (lf 7315529777)) (node (node (lf 3422871587) (lf 17046683655) (lf 3422871587) (lf 3422871587)) (lf 140200551866551) (lf 139103322218715) (lf 3219847))) (node (node (node (lf 319495) (lf 3473719) (lf 319495) (lf 319495)) (node (lf 3288703019) (lf 14631223350) (lf 3288703019) (lf 3288703019)) (lf 99135164195684672269221896) (lf 1892515)) (node (node (lf 1220629) (lf 3441003) (lf 1220629) (lf 1220629)) (node (lf 11363464596172608782372) (lf 128658296356966) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6510223439) (lf 68726792478797)) (node (node (lf 4093911069) (lf 1785989) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 66526426882073) (lf 8389615723)) (node (node (lf 99517145063587) (lf 14362001425) (lf 99517145063587) (lf 99517145063587)) (lf 1441185969645944864) (lf 9298167940976811344028) (lf 3227913))) (node (node (node (lf 9887797121271134814212) (lf 3178821) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992677) (lf 136351925076026) (lf 12684992677) (lf 12684992677)) (lf 129207314784459) (lf 1612349146650951718)) (node (node (lf 954848892909928580) (lf 3375481) (lf 954848892909928580) (lf 954848892909928580)) (lf 105015777091751) (lf 12470386349580669698066) (lf 1135037413527748780)) (node (node (lf 2214846491) (lf 1105937) (lf 2214846491) (lf 2214846491)) (lf 8389107757) (lf 136903762043081) (lf 140754468831452)) (node (node (lf 30239724199971) (lf 17046683665) (lf 30239724199971) (lf 30239724199971)) (lf 1663171) (lf 123710025195679) (lf 3227925))) (node (node (node (lf 647215) (lf 3375445) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (lf 13758980293) (lf 991333)) (node (node (lf 118209782210711) (lf 3359103) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136281) (lf 120960776315028) (lf 69826438291503)) (node (node (lf 14966841503) (lf 14362001415) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 999920078253801626) (lf 140203773386943)) (node (node (lf 8486322024707295297670) (lf 17046683672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907840344261) (lf 9371950412022486253726) (lf 3277083))))) (node (node (node (node (node (lf 286727) (lf 3457315) (lf 286727) (lf 286727)) (node (lf 101716168335497) (lf 116559507521576) (lf 101716168335497) (lf 101716168335497)) (lf 8412670170696942895236) (lf 53332690018337)) (node (node (lf 1302663) (lf 3539285) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 139652204838996) (lf 16040452263) (lf 16040452263)) (lf 15906513101) (lf 6778593321)) (node (node (lf 18143619768341) (lf 3506559) (lf 18143619768341) (lf 18143619768341)) (lf 66524279119913) (lf 52232775720983) (lf 140203773452463)) (node (node (lf 6509830175) (lf 15033491552) (lf 6509830175) (lf 6509830175)) (lf 4228309039) (lf 68725987057749) (lf 141304359002361))) (node (node (node (lf 73733) (lf 3309867) (lf 73733) (lf 73733)) (node (lf 10994736874783114616866) (lf 123157382692916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393151171) (lf 8302034753247350751392)) (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 125359358771296) (lf 3557187619) (lf 3557187619)) (lf 14966989007) (lf 16040943819)) (node (node (lf 120409073885339) (lf 12214255621) (lf 120409073885339) (lf 120409073885339)) (lf 94902964506261946789871642) (lf 122060220711062) (lf 679987)) (node (node (lf 1368227) (lf 11275477032) (lf 1368227) (lf 1368227)) (lf 860289795624386718) (lf 139103053766861) (lf 3293443))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (node (lf 4094042157) (lf 136351656640566) (lf 4094042157) (lf 4094042157)) (lf 972891882211819716) (lf 7315693637)) (node (node (lf 46731190542357) (lf 3408241) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 138554169589866) (lf 103916265447573) (lf 103916265447573)) (lf 123709085573321) (lf 8389500973)) (node (node (lf 10805813403) (lf 15435874309) (lf 10805813403) (lf 10805813403)) (lf 4094124077) (lf 48933972287513) (lf 2072701)) (node (node (lf 125905692598437) (lf 15033573472) (lf 125905692598437) (lf 125905692598437)) (lf 5033730115) (lf 53332690001999) (lf 3260685))) (node (node (node (lf 1417349) (lf 3342663) (lf 1417349) (lf 1417349)) (node (lf 3288719403) (lf 14631370824) (lf 3288719403) (lf 3288719403)) (lf 1053955576194228418) (lf 130857387475110)) (node (node (lf 30238650343447) (lf 3506553) (lf 30238650343447) (lf 30238650343447)) (lf 101167352037526) (lf 51133264076821) (lf 7449960495)) (node (node (lf 6375596059) (lf 11275395112) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 9150593986187843240136) (lf 69827243532351)) (node (node (lf 88859811120685952352403462) (lf 12482723864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55530505183301) (lf 140202833862815) (lf 3227927)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828759099802173604) (lf 125355600674856) (lf 828759099802173604) (lf 828759099802173604)) (lf 47834058006599) (lf 12986944728738600452128)) (node (node (lf 1695903) (lf 3473751) (lf 1695903) (lf 1695903)) (node (lf 3288719401) (lf 126458199326806) (lf 3288719401) (lf 3288719401)) (lf 8707854109071898132676) (lf 8120770601)) (node (node (lf 48932092846103) (lf 1089543) (lf 48932092846103) (lf 48932092846103)) (lf 8120639513) (lf 12617996333166656897094) (lf 1144045712696787118)) (node (node (lf 6509830169) (lf 15436144742) (lf 6509830169) (lf 6509830169)) (lf 8523341855) (lf 68725718556749) (lf 141304291885304))) (node (node (node (lf 1122437) (lf 3424565) (lf 1122437) (lf 1122437)) (node (lf 129205167038635) (lf 136351522422836) (lf 129205167038635) (lf 129205167038635)) (lf 8486430125394151096454) (lf 9445746396616225063072)) (node (node (lf 1812127763) (lf 3391845) (lf 1812127763) (lf 1812127763)) (node (lf 3691405331) (lf 138553498501216) (lf 3691405331) (lf 3691405331)) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 120409073868947) (lf 13422362629) (lf 120409073868947) (lf 120409073868947)) (lf 94905178115550791936065562) (lf 66526426882133) (lf 141303956054201)) (node (node (lf 55528088969251) (lf 12215001142) (lf 55528088969251) (lf 55528088969251)) (lf 1144019320927797406) (lf 123709890928797) (lf 3449251))) (node (node (node (lf 756683911430455428) (lf 3408193) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879686315) (lf 116560715481146) (lf 11879686315) (lf 11879686315)) (lf 972891882211819656) (lf 15906676933)) (node (node (lf 83418980732527781374738436) (lf 3539313) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101167217803412) (lf 139654889193596) (lf 101167217803412) (lf 101167217803412)) (lf 1008921229322158224) (lf 139104127639725)) (node (node (lf 10805813397) (lf 16643981317) (lf 10805813397) (lf 10805813397)) (lf 33539064504349) (lf 66526963769369) (lf 1711436586065559612)) (node (node (lf 8412490009117514285188) (lf 15436226662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5570650179) (lf 69825498701855) (lf 3211535))) (node (node (node (lf 1679533) (lf 3162443) (lf 1679533) (lf 1679533)) (node (lf 4228243499) (lf 128656283091016) (lf 4228243499) (lf 4228243499)) (lf 7315497035) (lf 6913040425)) (node (node (lf 47832447049751) (lf 3375485) (lf 47832447049751) (lf 47832447049751)) (lf 3825655861) (lf 12544200348022960848916) (lf 8523735119)) (node (node (lf 10805829787) (lf 12214919222) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 1117015867454554312) (lf 1720444884831944766)) (node (node (lf 127005338443943) (lf 1785880) (lf 127005338443943) (lf 127005338443943)) (lf 97926681079912863791333380) (lf 140202699612367) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 828759099802157192) (lf 138549740404776) (lf 828759099802157192) (lf 828759099802157192)) (lf 56630687948871) (lf 141302345490653)) (node (node (lf 139273) (lf 3277149) (lf 139273) (lf 139273)) (node (lf 401453) (lf 139652339056726) (lf 401453) (lf 401453)) (lf 7449747535) (lf 13355992209000642732074)) (node (node (lf 84628054252200188107210760) (lf 1089553) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297257) (lf 12617996333166656798742) (lf 7449747505)) (node (node (lf 2617548835) (lf 16644104312) (lf 2617548835) (lf 2617548835)) (lf 69823216672799) (lf 12839492372788570325020) (lf 3162371))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 1053937981860438178) (lf 109963377180726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 40136939708425) (lf 1876131)) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 136354743648356) (lf 1482805) (lf 1482805)) (lf 8781650092566125297862) (lf 7315742797)) (node (node (lf 1946378261) (lf 14362001413) (lf 1946378261) (lf 1946378261)) (lf 105015911211163) (lf 53332287348761) (lf 16711876792)) (node (node (lf 55528894341157) (lf 13422960712) (lf 55528894341157) (lf 55528894341157)) (lf 4094042145) (lf 139103053717661) (lf 3383707))) (node (node (node (lf 630801) (lf 3522881) (lf 630801) (lf 630801)) (node (lf 11879686309) (lf 125356808634426) (lf 11879686309) (lf 11879686309)) (lf 1486230763086635074) (lf 129757741613220)) (node (node (lf 117110136283283) (lf 3506547) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579666835947542) (lf 5704933395) (lf 1135037413930598572)) (node (node (lf 14832345237) (lf 17046683653) (lf 14832345237) (lf 14832345237)) (lf 4094074925) (lf 136903762043093) (lf 141304224653533)) (node (node (lf 30239321546787) (lf 16644186232) (lf 30239321546787) (lf 30239321546787)) (lf 1614019) (lf 123710025195735) (lf 3326223))) (node (node (node (lf 647185) (lf 3391821) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 117661971955796) (lf 11879702699) (lf 11879702699)) (lf 7315628109) (lf 8121016393)) (node (node (lf 100615985488019) (lf 3473789) (lf 100615985488019) (lf 100615985488019)) (lf 3825655833) (lf 119311307415701) (lf 69826438324303)) (node (node (lf 14966579355) (lf 13422878792) (lf 14966579355) (lf 14966579355)) (lf 1135011022429913244) (lf 122610245001371) (lf 141304358887647)) (node (node (lf 127005875364007) (lf 15704342552) (lf 127005875364007) (lf 127005875364007)) (lf 125907840311491) (lf 8265145767599913156766) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 109963242962996) (lf 58827831877675) (lf 58827831877675)) (lf 127007083520195) (lf 141302345474265)) (node (node (lf 1187977) (lf 3342687) (lf 1187977) (lf 1187977)) (node (lf 97318457376912) (lf 15705260138) (lf 97318457376912) (lf 97318457376912)) (lf 7449731143) (lf 131407546245323)) (node (node (lf 1270031589472165906) (lf 11274616837) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 136351858475176) (lf 122060287959238) (lf 663601)) (node (node (lf 3422904355) (lf 17046757502) (lf 3422904355) (lf 3422904355)) (lf 140200551866543) (lf 123709890977949) (lf 3227907))) (node (node (node (lf 581639) (lf 3506487) (lf 581639) (lf 581639)) (node (lf 3020251173) (lf 123157516910646) (lf 3020251173) (lf 3020251173)) (lf 119310502125765) (lf 1925315)) (node (node (lf 29138736029715) (lf 3457387) (lf 29138736029715) (lf 29138736029715)) (node (lf 11363464596172608782356) (lf 136354877866086) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 53331750395977) (lf 68726792478765)) (node (node (lf 6241394717) (lf 15033171973) (lf 6241394717) (lf 6241394717)) (lf 103366643761306) (lf 53332287332425) (lf 8389615675)) (node (node (lf 125905424130211) (lf 14362484822) (lf 125905424130211) (lf 125905424130211)) (lf 1441185969377509408) (lf 9298167940976811278492) (lf 3326217))) (node (node (node (lf 1286289) (lf 3227973) (lf 1286289) (lf 1286289)) (node (lf 15906218149) (lf 138550948364346) (lf 15906218149) (lf 15906218149)) (lf 120410416439491) (lf 16040911047)) (node (node (lf 954862087519248516) (lf 3408249) (lf 954862087519248516) (lf 954862087519248516)) (lf 105015777091735) (lf 1744981) (lf 1957999)) (node (node (lf 4228128799) (lf 1187975) (lf 4228128799) (lf 4228128799)) (lf 8389107741) (lf 123709622493385) (lf 140754468831420)) (node (node (lf 56628540137507) (lf 17046839422) (lf 56628540137507) (lf 56628540137507)) (lf 1613893) (lf 123710025162959) (lf 3277077))) (node (node (node (lf 9961593105864873607174) (lf 3391829) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11745452199) (lf 126458065109076) (lf 11745452199) (lf 11745452199)) (lf 14832738507) (lf 827465)) (node (node (lf 819742003734659206) (lf 3383707) (lf 819742003734659206) (lf 819742003734659206)) (lf 3825639465) (lf 118761551593620) (lf 140203773485287)) (node (node (lf 8191210140627843104918) (lf 14362402902) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341815) (lf 120960977551514) (lf 140754603065566)) (node (node (lf 1384489) (lf 98967321215016) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 1843297) (lf 3178785))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ea60cc5630e6d305e0f881c9128e19a44a14c158582304e609882a893f143c24f876a98271edc47e876e98231cfc39d892b073a255a5e6c2e506262f32607c317181b080c48f4c0b86d20cea604c31705c93006015802906b60b14415882d180220ba601c78b12ae300c6028933180f158439b4c05805a00a45fd4c0390fa21fc4408c018f6e1eb43d788fd109e23d43b683b90e261d32586c915004a2c325ffc78d17fb0c543994bfb89a613b25fcc31505c92fde1a5874e97eb1ca441588ff11a12fce338894697e317a4230858097df1cec4a9893b0b3a175c2bd4bed8da601c25f5c58709e12fa6377876a97cf237c5f2c8f311e12f8e5cf882a97c3155c39b4bdf862e2f760f882e697b71ba43b64bd98aba1cc25ebcb1910552f562ad8bd38f161cc25e8c5c50a412f3e2a985e10a412f36345891e978b244c485872d11ba1edc47e876f0eda12845e24bcb805a00a446e88df0f6e1eb447e887f09da24cc2a985210b8a17843b7895697930c5c1734bc78b3215ea5e2c6fd00fd20d63da8834978719cc4974bc18f6e23f43b64bbf8d1224ba5dec92317770b045dcc82d0f5a2ede46f872c976b0c4c1734bb38f6622125d8c4ed175f22cc4668882975b0b045d5c885175322a44194ba791e621fa5d2c3190e6d2e8e2a98ba18a42175c49d4b9f91fe23f25cec1c905952e6e2f5852697331cc45cbc78b0f1a255c39d8952961b1d8419f875f0b6612345864b958ac21cc25c9c8fd0f6e237439641e79226000c485807f03ce1f4440ac8db10292e4619488438f6e210a5c7c2eb171b2454486839b0732024a5c5c2a5171300ac01482c0970f24cc4978b85884a2dba5c1c3ff08a12de603f8b790f9d2e06160892296ff1e643fb811e96fb1b2c3af4b7b8ac61cc25bcc79d0ff2047a5bbc18f127d2dd64468b7391c6240a5b8c68d125d219646d886496df15542914b4f969e20b25b6c31505cd2dae212855d0a4520963fe88c510492da6152835105792d9e244807096cb2c7c06b84fc96b311fc5ac4b638aae1482437c2a311fa240c3db87af1056213441d82bf0776041c16b485d878e11ac22b83ef10de23ac42e4b5389662d4a5b0c7070966024a5afc6b30d2d2d7635d8694917323bc47f88b896a70a240494b4d87ba2c9e31e802296271204586c25500e12c165938aab0e7a2a645578b4d160a2c4c5868b4d0af62a62582cb0d160a2d345938aab0e822ac439e8aaf1532271c4c3894106da0dac0388b5d0afa11645a9878496bb2c9c5558b0d160a1d0455883330f092ce631a8b5696272c4c3b14b0d964e2aac39e8aaf0e822ac44e38a99160a261c59c839f161a1e025adc6e115512d46240857e960b2c9c55587411562261c4e38a99160a2ce43838aa90e7a2abc5a687770ec20db44a0836b00e21d743688b4a960b2d345938aab0e822ac439e8aaf1532271c4c38b050ef22d4c257857d06661d82582cb2715561d04558873d155e2d443828aa90f061e1c5824b5989021d725a8cb2715561d04558873d155e1e0c3c38aad169a2a642bd8b2715561d045588b5115312d5e31b802296ab08a419e4b5387420e7c0494b51930e271c09680930e0e2bc25a6cb2715561cf45578a990b4e271c4a085a900e20dac3a08ab1169a0ce412a8b0d0ebd2d365938aab0e7a2abc54c85a7138e25042d4807106d61d04558898707420e7c0498b390e7a2abc54c85a7138e25042d480710e822ac4586877f0e0a2d345544b4f91e6237a5a6c75f0da62d2e3348aa6969303bc0768b46916f233445b4b4783be078457dcafb001d2d1605e84ea96530e842fa8784964f2ca43568b2696870cec5a0c17d0af52cfe097857a967b03ac16b4b3b83b60b52596cb3311112c9e5938b2d0b022a62596cb29046608bc54c89c7130e25042bf8b3915621cec5578b2d0b5201c259cc5f10bde024a59bc7ad105a0afa59ac6a90f012cce3db887c9637003c0db8b1a965b169c2bf4b29938e2504593833f16522cb4558873b155e2a641b6836b166315fc597c5a700e12cb65948b270682271c4c383a1073e024c54c85ef0b012ca6593833f0682271c4c38b2915620e841cf809308c22a62595c36d16152ca639d8aaf06da2ca2593cb271282261c58f4b29938e250439d8aaf15320dac22e8070964f04bc54c4b258f9e2c8e02e879d0f852c863cb800e963f18fc3208022963b003c58dc05d0f2e23ac3e04b1991fe20da589c7411562049c09689c7130e250458980930bde15e4257845900e21b4c553867d155a2c5e3c3877e962b1c1c56c4b138e822ac41cf812706720e7c4e3894104520a0c03886d1154e19f45568b118f0e1e02587c67d154d2c363c38aed15592c2e36786cd00e12c262308b078bde15e2582c67115592c0e1c8876c96031b0457fc35b0e992bf6212851e95f701fc3cd88ed0f9d2be63e7807e95ef02f405d4af58e962bce3d788f495e319c45544aef87fe29a2576c6710cfa2aa4575c631154d2ba617c872c95cf19c45214ae58ce228aa56ecadb15ba0be40e4830d14012b8e3388a7e95c314a456984fb07fe2b7e56f8a8b0a96299256fc5350a7229a256ec2ed05962b6e17c830314352b6656a8ad7956e19a455f4ad58cfa19c45594ad395a62b5453b853514f52b562a0852f15152b4e5418a930a562ab2568c031016e0524098808100e1) (q (ReplayFast.packedGroup 6 0x248c5fc8b6d062a141c1be81d50ac224cc6018c0506860edc43f82cb0f5a206c1018c17123d0ed60158029004e0d6c1628c01105a0df41da87ad10360b94175831703aa30323f8c78d12a600a401381190fda1eb443f83b1124631cc28343b186b6317a087c927021e1cbc0c78027005204643f787af10a21fac3db88fd05ca0df41dd8c6d12ae1e1c1ce8953069624aa087c18f021d079e1be82e4821f009c01481190fe21ec440e87ef0f5e22943f587b711fa249c01585071246317c1ad89530f0e255c2e4876f0c221dac1be838d076212f437482e503ce303a085c10d01c224dc0878ba1021631d45d082f7124e243401289130ab6155c2ae8301127e24cc497892318362fe44ab87430e8224ac49d894b171a2c7c2f48461183b04bc2c04ba1983a24fc2ad8ba0983b1c8c0168029004e30742ab893309da21fc3d687ed184f063c08c4c1d8e621c943918c1d172f2e5c49f4c1d921a00b40158029004e00940c781190fda1fbc3d687af105a21fc45282c109da248c499855716c6148c2e2860d0b0613ec27e83d301ae008c31e8637128e250c5d2866f123d043e49b80e1021e244c2ae892f05ee0c2c493891f17be19cc4a34c1b805a00a43c389530b0e130c60acc5909e12fbe43f88f31145244e1768736821f24dc08680e1021e2fbc2ad8557127e24cc489837d182a30744ab4c1586fa00b40158029004e063c1c58119124e1fb45fc87ad124620b443f82c10e4e13b2489c55b127e155c489893297e720bc19587af108d2fbe0878730922700b40148027031e04643f687ef0f5a1ebc43f885109e20eec2c1858706861d844a947a187a610ba087c937021a038408787a10ab6155c397893f12660df40168029004e063c08c87ed0f5a21fc278858712a61e1c4ab838b05ca249a40cc63912951e8649b810d01c200b401480270f42255c3c58787127e254c0c781190fda1eb443f8c1b16c62fac49947a1821e05a41be893701c2244c000890b07160e3449380f517f20b943f382eb12460c5c3d081d5123e1f4440c807f0f6e2f4447e86fb128e198c291410f926e0434070802d0052009c087855b0aba24fc497818f02321fbc3f887af0f62229443584c30c2210f42e2840b0a4d043e0868029004e043c4ab878b0f0e24fc4a9818f02321fbc3d788511855043e49b810d01c2043a5ccc5c50c21043e0878525974224fa283c3150e6d043e0148027031e046461687ea821b14a4086810f1732141a087c52901c2245401289370a4a043c4a785490a9e30a4499893f12ae2fbc3a1873b0e8224ac4a9893b1296168c097812709fa036c5858b6586d21d8a087c0e1126e149408785290e6214a448a890d004a310c4ab87430e822d94495893b12960df41c589270a46148425885ed05d6024c58f8b8f84fe2e06097834096cb2fcc4a387250a5224340158029004a1cec3a089531276252c3c6893f0a421ba42a185c50ee624cc47e85a30f6e2d944158b808a4b14944a7893701c230da5c3c63312952dc633c891e8a4b149461746fb8df61daa292c525124e24dc087810d01c200044858b8702d203d43f387a10fa22dc41be8bf9124614a4489890b071a0e1403f892b09222e3c17281d5062e247c40c87b711fa2f445f44819805600a401388191056080c1d882c4970f00ac0148b8712ae30cc6138bf9182a254a5c3cc7f1246320c48f8675128e2e1c63e4c85850a0eb2641c52919030c5c39b4c7f862a14a439b4525985e24dc087810d01c214941c58b719886255a292c529005600a45b889570a4a309c4a389530cea247c5d28c1592460d6c1dd8c5105892dc65b889230546305463ec93f0f1a30044a94c15805600a42a1893316c6171460a4c478b4624ea5b8c52918f6247c14c83bf109a1edc47e8c4716e131ee2948ba4973314f429b894f173224fa63cc5cd0ee52fce5f9892f0a5210942914bf38a9a151c49f8ba312652ed61888309123e248c5da81f117e52bce579882e98ab161c62a8c0498ef2bcc4404c7585da1cca639c56118e330144994c6f873a0cea636c5c90edd141e075892701c200ac01485290a7a14dc283810f129e24fc398878d18da254c1be8bf912460d6c17282c5062e20b448f87ad0532213c1e04c6d8f1a1e2c4a989570ede23f43db884d185531ae2f98c698e0a1dfa633c68b123e31960f88bb498c71dac630cb9f1141317e0158029004e04641628c5d98761fb262dc28501253166440861318af1ebc4524c55910a1d3c3d988f896672ccc47e4c53862a1cd2628cc3b109d125e24b876a987723cc4164bcf8bae1482292c5290a4a14a45e78523127e109461d4c4f91ce313645487f29897155c5d24b7396e61db2624c2830681149649985430a8e24fc49785e10a492e1e2a68543170d311e5ed876f128e1714292c4250a493116379865c98871e2c49f85431266306c5b14c4187f613ea61fc837187b23fc4264c3b8a9a24ba61bc5490aa224cc61b892e98731ebc4704c3796de10945f94c2b87760efc1ad8923053230aa61ac3af05020cfa3fbc8eb0fed30ce294877b0a4130c647088e310a130be2948730985b1edc47e8bd10edd30ae5d2891e985315242a78933179e24fa613c7890f0e24fc2a7894e984b05f41d74c238ede12843b64c218b060d0c3b04c1f8b0615ea3fcc8ed0ff130763c18c1b8bd6) (ReplayFast.packedGroup 6 0x273c33e89d70422085c0ea81f105da1cbc18c89af1356268c0d881b705461b6464a83df192e26fc07587b305b20f2426984db106e26ec00787b70ac61e5c3f589b70f3232441f387c0992f15742ab89b707d226ea3d9c9a30a52029404f850501d60b64394883f0e7a1ecc4ed89c311221d7428a859d0b46102c2258568992b21fc294867f136e158c2ae89bb17f626fa649c38b16e70b545b9883a886f145421b81149923062406281128f3723b43cd4c8f831e0f025cccb990f092c96592807e991b102c28a4c8b81d61452644c2a305ad31ce43f8c72990f1a7434b846f08ad320e0c38389077d31fe18c821698fb031415f4c73835614a4051809f0cd619b4325821713ae26dc18c85630aba26ac4dd89bf13462fee0648bfa98e30d141dd4c67860631661528345057931562f589c28f831f0402e4c478b8a18aa621c35b0606303c3a74af58d6a2bd44704c3789a630ce06484ea985b0c243964c2b8a1e13b4614c40b07be112a590c7991641306e2eb89c2982f10442874c1191ce2ecc2754c0f91ea1ebc470872c981b0d6c3a74c0381920afa3b8c3850ee10dde1ea847d08110dd61bb806b06e9300639d874f11de1edc47e8b0297ff07c410a4beb8d1a19d45388425157d2f6e2448402979b2f34534855b14c92f362ae856515152f2e2448408978b2f0c502868114d52f0e346867f141d2efe05080a5137e271c2ad862c977b2a345ddc669151d2ed65da8967140a024c339870514212ed63468977012619d43828a6c974724c433d8687174325245cbc63112892e36182804b02312e1e54b8557150d2dde5bb8a6d0d0e28425bbc66d16e319bc5024b4d8b0215e429380b90b5204c2597c5a9165d2cc6181872c961b14bc602486b919a21aa457c1d505a920b61c88c6c90530e2c3b6481d974e13c240cc2ed0e691fce0ea82e68faf1edc444850e8f571d2c3cecb9f11dd142635887208763172415ac38b0edd080e5ba850e821f238c446410d8002246a085cb2d0a1d000e47f888880030384085894f021e03ac4938bb5021e03ac493810b129e0434070802b005200043928bbd0e5a000c4ab8915121a00a401388e70f661fcc08c818f127e2f3460883a5073a0e8c4a9809312561e242f287450efe1c044a540038e4a00ac01487430e761d0449589531276252c5de802d00560da439688df0f5a21fc4578c051266168c3b186b10d9619344a14001821e03ac493810b129e0434070800112ae00ac01480270e5a237c47387ad0f6620b443f88af11e21fcc6028119126606040c7893f00062f3449182c517160d0c1ad892b12a61e241d84003922a24341d2839d074624ac04985e500061dfc254862b0b0616b45fb895280071e244a9834b0e9a1b0435a82028003042c4a7810d005600a4013872d11ba237c47387b70f5a1ecc47e882d0fe6046400082c507661eac3b64001804e00a4086810b129e043c39688e70f661fcc08c818f127e237c3d6887f180a24cc46e87b711fa03ac49380e1121a00944918001128e2f341be876f0b8a24ec2cc85790c622d344a180d70d0613f42af892e80030434087810b129e1cb449180eb124e23743db88fd11a203a407088190f9e1e7441480010fae0df43b785090e5100060018001056a19ac1c289430eda1bcc5c3410f8216253c187810f01c20434085894f103a24da44dc0d7025e02ea40ec72d0e4600b4014802711be239c3d687b310fe1fcc27681191266063c5d1893e821f0384086810b129e24dc0878309005600a4013872d11be239c3d687b3105a1fcc16282c102320ecc393818f179624fa24bc02b00520a8c5dd410f8216253c0878927124603843388c67128d125624a849690332f141be87d785ca0c4c5b847ab8dd21b8c40c89468f4b00b40148bea821f042c08680e1129e0bf449b8029004e1cb447387b30fe604640c7893f021e15645df452580fe1eac3eb410f804e00a44a782fd0e5a239c3d987f30232043c49b43b58fa61e9444d85d4821f063c292410b821a038408580eb124e043c1da8c75124e207449183b50e4a00ac014802705821cc441688330f5a1ecc3f6888502323014499856116ed20765fe83b58e4a00ac0148027076a248c18082c1105a1eb43f68119031e2e5a1dac915121a00945fc83151822254c3c389570e861d04495893b12960da45c68461059a0b2c1da830b163e247c09780d3038a2cc21dacbf906fa00a40138bff127e063c2e481190fd61fbc3db87af11fa21444528773077e1c5c308410f81c2042c0758927021e04341da8c7490370d4419543b5876a0c0449147f1898618421dac91317f22db40ea837d0616247c0f88947076a24fc3c5856112ae24cc5ed8b3318090ed61be83b512a61e1c4ab8c6d0ce623f449787b70ac621f463843b5876a24ac1a58c551266158c5e143b586fa0e744ab8c6d11fa240c3db87af10fa22d460289330ac624bc208866d188a080e5c38942821f042c075892701c20434074810f0e6200ac0148203031e24fc2b0893317fa248c6028883110a1ec43d988b310660b141a1835b068a254c49583b1922a00b40158025161a1d7c3b0814d0d621234038864d0da6250a101c02d0052009c08c87ed0f5a21fc5fe892318be0ec41a189530ec2160c2788c471265043e493802b004e043c49f878d0f16254c4ab87f1076a))) (q (q (ReplayFast.packedGroup 6 0x32dc4e78cdf136e335445087b711fa0ad266fc0a5013e3376212855d089d336e2ae8736996f1ba43b588fd0f6e228465b4cd98ce2275a65bc9a30a8632da66bc0c90581335629f8cd38986182a60dcc1b087533461c582b505aa333e481883b91c620ea45ac8e31169331605e84ee916715244594cbd80be246407d80dc887726ec2e28583010a02044df843b13be17ec2fe86150b3a15cc65e89db13ae1cec2978cc50e5a237446f87b70f5a23f4478876f0e9e0df41c28ccd8686332e19d89b28877018c02f843b0b86176c2e04c57912222a441f443b8102021466585f70ae6315c2e28583087530a600e801f0c85159e44588f311a510ee4df89bb0102257c2b389d70f0e30a431c8631164e272c21d809501761ccc4d1810501920c544d54c29937626fc4e3852b09a602144af8c290c6a10cc2b480a5013e268c225818f07be13a4661c87f0f5a228c3064c29939e26ec4df852b1396330c61489b69987134c20883e90a1e2cb42744c29814a027c61483db07ae112a614c0a5013e02144af8063123210cc204844a8acf26ec4df89c70a56028c04f872b0ace30a4598872d13560bb418682f9134e26bc10b8215039207c46614c298a56134c052809f11ba237c3db87ad111221fc2878c2909d12c9e4af89190c762c9a665c9bb137e134c2e28583014a027c30a8cbd13ae14bc662872d11ba237c3db87ad111221fc28784e908160f7c22489b708220fa4664c9cf198f18c44e54cc5861e268a661c9cf0cd6272a62bc9bb137e32f44eb85c50b06271c29789a311c30c3c0c7872d0c1a315c4704cc186861d3a65eccbd197f185c398410b8216325a65ec0850102018c02f85fb0b8632ee3c38730997303ac0c7851311121edc450860c996f063c3064cb5935603244d14baf88162eba659c0a5013e1142658c451136d32b600188dc995302f406482cd1355329e0758512975f113c4db4bab97560afa456c4d309d1025665388ad0b8a268c04a86810cd2269c4e78c2b135e03ac5d787330f060bb418c837d13560a8c1608bd705ad2ebe4e986b30f0e2ebc4ed4c2b8146027c18b8bfe9757000c41548ad8a5232742b189bb1856329c4d18565138e02544e9864500c6018434086690db2269c4e788ad0e4a1cf43a289db13661e1c3af875d06d20d0c2c189ab192e2eac16148ad89a622b43db887d192e160c2c389db19521d72653cc9d0aca271c2b189bb0a52274c4ef87410b9230ac651c6e30ed530ae26980a5013e23f448187b70f5e21f44468c2a915b222428980e101d62f7c4d7443b934602f4456843b13b619f45d789d697630c643994baf93a602545d889c70e7a2ebc2c38ca2975f2ebc4df85290e9623d43d788811946325e26984ea975f2ec44e385290aae325c4dd864d0b0e2eba21dc43b0c8a329c6568caf8cfa275a656c06300c21e1c36c875e975f2ebc2784cab8b3a1d825d8c55b176226fa3f8c18f0fe1329e4e1843b0c8a018c0308ca70b3a1b643b14ca793a6277c3a0843b0c8a14a4042808300c6018402f8919138e1b643718763031e160c27a80dd003a007c05b823708ce0cfc2c089b30b8a1834630877091670c3c39647b188ce160221dc43b13ae0d0c05e80950a521ec44d5830911072ee416247b185920b1c051809f0d0a085c4d3443b817a0254294808500c6017c48c843b137e155c64b89bb01ba007c05b8467115a193445987b1110613c42c1857f138522b635989d28877274c35980bd012a10ec5d889c688770d0c65388ad0875215e48483bb0f6b1ed442b48ad93a60214031805f12321d144d989c306d2037c06d84f5003e02dc233857e88770d0c653809513a614a4051809f00be2464655872f0f0e32a44ef88fd031e17243db88a1115a1844326843b0d0226dc4d38563042e0b2406f4cab80be246433f89b70ac6037c163873299531e1c4ef86e31931329e05e809513a614a44ed873d0d762ec44e38753194726ec650c563193b19fc4db4c998b921daa3a9c4d30b0e1d4c2754bb18a5215942b089b71376134c1f48bb10c9902564e981ab012a1eb43f689011932275c6508c9d134e06d44d58ca7059e0b2c05e83691952276c4df873d13460c2c65180e101d626bc172837d073a277c371876c8ea731dc3a94ca7835632744d381b51356268c4d38ca7017a32a44df81ab01060204030805f0616328c07080eb059626bc1bc82e5075a1e1c3994ca98a52156c2ae89c7136e268c0c7804b06160462653c1ab059d328664c89d7012a1eb441c8ca11356329618c8c9e994714a408a81130096063c4db8565138d328639782ed0356028c04f81b5134e0c5c10889af1346075415182d905aa03ac1be838b137e277c62a8782993f1a044d34c9d8146027c10b4c9b862a0b2a64cc529012a1eb446f81ab0146027c34289a7042e0bb43964c9589b22c82639c0eb0f2f0dfc16b4095812a269c3cb868513ad256e35887628f67135426b8b1c8f2f02544d381b5135623c4469887f0356192c3cb87b3137e15744ad47b38a521ecc4dd856312b71a1c4db4915906e23fc3f547b389a613b405e82ce8f2f0c544d78687136e158c2ae89bb137e134c4e9852909da02f416883430f2e26cc1b489db0f331cf435d874c8f2f1d14155872887cf1e1c3ae409591a606ac4e986450a52256c48a80a3013e0254031806118e6) (ReplayFast.packedGroup 6 0x32a44d583011a22044c48187ef91c61fba67bc08100be24644af808500c6341468e8339026121064ef82fd138626fc59a89d7170614840418081135e0ebc1c58d090eb61cdc4ef89af01c20bb467b82d7108221644848d0a99ef33dc4d74d09966a1cc44eb4b8397062cd44eb89bf00be018c2ab855b0b8532c61c58bbe9707270c59a89d717060bf44df8cb10a42028c04f80830102018448c895f010a018c07f8521003a344c319863903a607f41088cef86361cda658c9c3196216644e38b3513ae0bf44df85211706020c040895f010a018c4d180ff017233bc4ef8d130b021a9c3c2877f0b820e9a677c521017226bc042806319de0df41c889b31a1220da67ec6ad0b0133be4ed873b19de1db447e88ff109a1cdc1768319134e063c14c83be99630bf459a89d7170626bc4ed80a50142017c03185830b8618b43c589df0e760e2c677876d120223cc4788af519fa1d2a5dfc2a3181a0bbc68c4b83937e2cd44eb89c305fa160c5c185ff0b32156c5df89bb0f16268c4ef89db1962141c4d54cb18e76029404f835b01920c0460688f511c6220441782bf0e4e13ac277854707be32c25c1c9bf166a275c17e805f00c6170c2ab8b630a3e03ec5c14d1d963e0f6c3d84b838aae2c9c39b89cf00be24644af8085062a0c5c06d89a709fe1e845c1866f139521a647188689a37155457e4d058106018448c895f1a09346647a883b05ad345e06b82cc99ef0aac67b89b29a2b21644204b579232257c5ab4d13803e02e43d84d1199de343e3a0876c9a1b18cc56c4d0b9232257c677876d0e861d044d989d3163e04bc684c5811a0f1ab41a04cef8dd21b8c6774d0583522c7c11b4d038e2e0efa680c01f085203fc2934cff87d213c267bc08112be03fc67ac0b90675339e45b888e99a7029404f895f010a113c22883f308651eb617687ac975314cc6694b83814a027c5c148cb919a232a442c88517520afa670c3850ed9333637484111997080c3b54cc981d60bdc653838b18ae0b5a62acb1910f930be1a282a5057d2d2616b8b4905a91f463e8807e9673318430648a79152229a2e0c9c30b821e2c4eb8b358ce219f46644af58e7a1ad43a547b78e5a1cf457a47ad985e0eea2e0c5c1073a26bc1be89c713b60bf42c1895f12321edc58f8633025e272c2c086c10d5a0cfc1a1875511e2268c3d682f7031e213c1dd47b785fa021403187b7106f007c09787b08f6f257c48c8b27139e19a459c89ca8f5f1ebc05e882f057d1aae45c86968bfb0b3416881c9063d17062e082fd01060204030805f0f0a0ce419d85fd0266007459a45fd825e17f22e0c75b0f6e0bf4042806300be1e1467386ab0b811ede3ad82fd010a018c02f85bf0f0a1aae2fe801f025e16041a086ab08cd17f6042808312be24645938b1f0e190bf62c1808112be171417e8c55137e17f467089d70f6e26bc41b83151346332c30b877b138e2fe429b8ccd0202228c06b87ad059a23c467f4ccb8f6e26bc41b8ce113ae0c542fe82fd19ea315404280830102018402f8c530ac213d42fb82cd059e15cc1bc839d0f0206941a08b358d5208da41bc7b7135e17f467a808100c6018402f837b106e26cc637839d0ae604cc2df801d0c2e020c0308339166a08da41bccf513b60bf462a89bf0b8a160c5fb88f10f5a228c67b8ccb19991ede67a85fd18aa26fc2e28583010a020441b86170ef6271c2fb85730f6e332e29b89a28f6f276c66688a111461edc3d6888911e2268c6538723199533363068c2f831e268a41bcc55137e33844eb82fd19ea276c2e28583010a020461787310e66158468082ed1346271c2fb87230e4e03ac0c785730c1a228445187b70f5a20dc47882d717ee1d3c1be8ccc985f338461789d69a0315844d18cb9138d33fe1a18cf513b6160c3a787550e7a33f636089cb0c66274a67dc73f06a21d3a670c5fd0b0617144e185db19c12fde39f8bf699f3000c4504cf799ce271a67acc5505fa021404085a30b5a17da673c599138517f662a82fd010a02042fd85990bf9338667089c698ab315417e8ce913ae33d42aa8ce699eb19f44e580a5013e1a245c189b699d3155c3984cb791f620d415e4c55996e315467485c50b06021404086170bf215cc4ed89af13be1cec0418081075e0ad447e87b711de332e3a783430696332a679c79d0e9d33c63ce876a99cf1a244db4cb799e2275c17e8689136e339c65b4cf185fa155c39b8c5513be33a44ed873b0b8a160c18a89ab06b61d3c47787b711fa1dac65186e919df274c31c89ce99db18343a78ceb97ca228a674c2fd010a02042d185ad0bf1339e5c280fb164d338621d89a298370a8c15e48e181ae0b4221dc54f11c10bf6031805f08760bf42f085eb0b750bf660d843b138e277c4dd85c50b060bf44d78ce1136e339c4eb8ce90ce218c44e74ce993be10ec60d89c70b060bf44d785c5137633844db8ce713ae19f44e54ce78aba337c4e78737062e19d44d34ce199aa22843db88fd19c2274c651c74119453386319887f8cfe272a17ec9df1376171417e87230e82274c67089d719ce26dc29f8cd511461eb443f84e907d218cc4e54ce793be1d044e98cdf139e33963198ce38cd2272a670c2fd0e82274c31c8cb78ce2273a17eccb7139e33844eb854105fa23743db88fd0ed61b8c31c89d285fb1cb417e89a299c3)) (q (ReplayFast.packedGroup 6 0x23340d0472991b21ca2402c8d70e511f5646a87288fa7234439444dd90f6137223cc87708f10f4642d83d08343201c0d047cb900a068203fc7d500fd1f1e3e9807e80bb1f2c02e47c58f8a01723d4c7c700b9003e3d4800e8f4f1e9c00747a38f46003a3cfc79f001d21be178886e968f00f45a34d0180363402570c72b15c132461808c908ee31d0c3b8482d8e8620b25f5c68b17d5125e17984969b2b14d45984b61808e2d82079c03b01e5064604c8190819f00a406740d180520342581c743160506e601581b8837700ac0dd40f5807603d2078c03b01e1079601e81e483c700f40f14419807e10621f7c02d07dd2176016885c87db00b41f643f1805a0fc2262c09d09890136013804c819b00a40664d4f8e762bfa5aec73d16b92f6e1288d4e849f028c12747a1808e1e825e5c03517b5134601a8bca899f02942674433808e10ca216c047085910c60238430885f011c2174407806a101a266c0a509a1132e05284cc8543029426540db8062036a06ec03101b90a7e051829e8327028c15040a18142064a027c041009d0146020805096a7011c5a940ff808603fa080c0430201041602181048207010c08141f9808a07e2201c0350805037e01880de853b028c14e41fd808a07f20fdc04503f5102601a8408880b00d420241d38066074a0e7c033039d074601981d0839b00cc0e64ca988fa32a21bbc03506ed323616d82d703aa1c9c64686669b2706f40e28236849f093c14e4d91831e0c041dd4d8f82b2170c6c6c06f06f5362e3348a7c9b1319fc5314d878e5a153c4f54d8588c212da6c1c2f1167936066308610917f233445f4d7f8cfa29f26bacd750e5935f65c98c2a9af735cc54146a58d4a15fa417c8e3105d35e65718a82917723cc45d4d658d6a1f3e3198a808f871cec6b386f700fe1f3c47687c31aca1afc35e805c9aef0ff432b4d7591e2237a6b9c67d0c6229f26b8c177067535be05f81129adb2c2c3af4d6b845e0ce23e6c7cd00fd35a612a82368bc317843c14d678b1a0d8c3a74d658e9a1d2c1b183610b1601726b1c5cf0edd35860628363057d357e0a182be876b0ed403f47c980ba22743e44d5d8e7a356e35a874c9ab30a8c07582f105b2315c28b4d5799461e7457a4d558e761d323cdc79b001d217e46d885e9aa702f415f4d518e4e329a6a7c1a303a535363198637046e0ce26a5c0eb13d535265ba8ca691e323cc478874c9a8f1bcc3b54d45883a148a6a1c54f022d35062f587849a7f1b043a64d3d8ce6298a36bca770a7a27aa36ac6d500de1b5a69dc73d16bd34e60f882e29a6f0aac1c8832a9a6b07d41754d3380da01ac36c4d318b461d8461ec57b0af209840a58b5900e10eae0bc817d16c50ea61d5808d0751222661e8888827b23d4452858d0e9e04f43064d2f8ba61dba696c0eb0a761452695ca0d1562295414c8385077134a62db85b500e1349e2d885b300e1082610484508927171c30884930a1d3496036806f06e5348e0be83ac9a4314ac4564d1f859e0b2c0aa80dc9a3b0d2c52d4d1185ea342e155837f05a9234e469872896ef2ddc5598a6b0cf6283a62dc04518b534261cf87809a0b00c401a84fe99ef260c0494ce5874a1e0a671cc5d057d334e15282a31469331e2ab84fc997b265c0494cb5829615fa3e6c8eb0f9932a61ea8466994b2a842b18a668acf1ca42b3850e963f00c401a850091fb1e543bf488d80fe03c43e988c50fd1220615282bc9083038428a45c1873a0baa17ec2fd108217044e78b1f138616744e385a31376160c67284d30a56273c041808513a61c343708b1713be1d042e4876b120623f447188ff1102223445085130c1a268c650c107192d326639e86bb0e9530ae39d8c98975f1cec3a54b1f975e21042e08505163e273c3398cd3136d2c7e5d785c1139e158c58f4baf8b82273c17e80a50142017c03185c3175e18b42b28b1e975f21042e089cf0a0a029404f895f010a187c5d789b719c6114422783f508652ebe2e08b838ce6273a2e0c6390b812d5e36083e9166b1d2c63b84e890ff238c44047ad8dfe1dfa2e0c87f0e62274c43f8b3513b61ad439e88411386160c5ab89bb0b32271c39b82ed170617044d9834b0ea223c4479884f0f5a0dfc4d78c2b134e268c14c8c8e9707271c4ed86b50e7a277c2e487ab19452d5e4e9887f166a276c35a80630e7a017c2c184df0b861d2c3c588ef13be23fc37188fd0eda0e2c4d78c2b134e1a046634b359082270c052809f0b0616742d189c713761cc4269852b0f0e277c37187410b921dac48188fd11c623fc44688a10a1e2ea45d7487f9082270c31889cb166a168c4dd809510fe270c2d189bb0eb61cbc65489a2966b018c31889cb00be2d5c59a85c296af18c465089ca966b159464e48b191c622c243fc733012a329465a4841937e0bf459a89d7138621fc29388410aba26dc5c189cf19ee2d5c31a8cbc99ef0bf44e189bf166a275c43f85271706273c420855d136e18cc65e4b578a4e2e0c4e7855d136e02140318d1316ae32f633689ca970702140318b270c72344a43fc9bf166a275c420855d136e257c04283db085e18c443f4b1f8ce626da420cb83166a275c65d8b3513ae1cc448c895f137e0bf44e18521108203ec5c1851f163e274c2ce89c70b4626ec4d18543197a277c070875b031e33dc1be82df059a) (ReplayFast.packedGroup 6 0x2e3402583e503160454591811f01ea0d3469b4e3b87261db437c8e349c7327044c0893b0c02181427285890b0a1ecc71d89ee8f6706b40d987b29c670a940da8e331c722eb44f74e399c66180430289ef0192377c3f68e389c670a9471e89ef036a150c18280c9058220cc5d984f107d238ca71ec6010c0a13944f781b51c770c141608833189a38e65c68e3397b2299a5d6c30501922eb46194e139542240c7098a791382260449d882f0fde21fc15287310e6614a42ae82ed13de299c06482c1057e2e340d681b3069e181461984f11c6e0f943e04e1394f238cc54d8e131c6b18cc54f4e139382260449d8907114e240c41782a50e6214a42ae89ef14ce0c1406482c1057e06b40d9834f1c6a1f047098e3789aa135c5904e358b0a38a2719c7310aba1a1c5334e31898615343054c338a8630ca70cc5c501c22d8a6ecca0b1c32304c6ec8ce9154138be4e6898d1649389648889fc9c3338942e28e191826282c5508e2f1a3619e454e4e2f8d1e299a712ce25154938b61a282be9c5712e43054e259c3238946fccdf91419389670c8aa3144a38943388aa09c5312fc3054e1f868a387a712cde51c4a18c42948d05054a2afc50889cf1b56152c183890314da20bc1ff84fb09fe34a405e86d3058206ac32b4e259c42240c61c86311c49389e3468a709c4b2afc5088e23860e1cb2710cde51b55387e7048a149c3b0a641dc4e1b869a06cc15e4e1999d2304a70ac2991221381e2618a6e9827304c7038e149c2f134c6f047d78fae237270acaa5151228943198dd11bca0a9453c8a9f09a6384e6ff8df69c2305642dd4e0f9c1e29ec2968a689c1f14ac2998a629c1b31b46c88e0b8f6a2422703caa5144a381c54c4e0985320bfc1dc4e0795120a9426f8de514160e1417f834518da38164818901121220bc42287b51c070afc1958d91077604d4055815d023e033c3ee87fa9c030e4416b4dff8de621646fec9010ed537ee1ff8a749bf31a2c5564df78c622a726fac39507262c926f9c0cf1be31e8c3ef4def81c20b926f6c09d0132184267bc9c319ed37ae42c88de921b0a644864de987de003c4304de78f3e1fea609cde5182628926f2c7431549304e6098a9a9bc736746f0c8591201126601f84990832003c4334c139ba22a946098a0a9bbf0a9442c4ddd8b0a0fac2744c13870a304c4aa4ddb8ff22be26ecc6851535375e186830313fd25561a289549bab1d0c5294dd38e86367a6e8caa51532373e2e48a889b9b0aac16a422b84561aba6e5c4a70962113a6e4cdb907b6148a6e3c94f155a26544ea89f90c1a182c0c581851b8b130425e8b249b8703ac28b4dc1948a1aec5204dbf941a152c5024dbd82ee04ca6ddc73f0e7a296a6dcc0470086148a6dbc9f51b6b19cc4f44db382f604126d8c18f0c1d36be25884329b5b1cf454f4d9f9b3e36ae1c2876e9b532b2435d8aba9b4f36746518a449b4b1b8434a4da382ee04c26d0c085010217ea6cfc2b5146936761c8876e9b37296452182ab07220ca26ccc08d0bf5365e0198031059d2f6e39f873b14c12d6e0bd8100933f1c8c392851318ae0b624cdc99b133e152c2a889f0933f29a42a789e893372ab44fc854d14e1265e1f9844892df25cc4b7483d96b62aaa0ebc6810d162ada0d7c1a50595068615581d7035e088c16c81a11079264e4c98a0105ee27824c9c30b05ea27924c7c6b50d822ad24c5ca1514ba28bc4b38ab6930f1b0454d498393de03ac51e497392e62a2c29e89f092ff13fc0ab84fa92f703ec17249778e7e294a4b9c5350a9e27b24b1c01d12c525be5568a930a6e27e24b5ca27144614d4517496786a21cfc360896715e61d32285c50b05b1259e0da8b6892c7035c4afc2cf059a09740e7495d88c611742b8840509f5255615282ff036a0af2496c37f05ea0ee2488c18f06160f02486c2ab06fe0bd40ed82d511ff30fc1dc47538a561d4a011c939004523b649a88ec91d724a447548e392aa238a46dc94111b523664a888d891af256446b48d5929a2352469c93111a5234649288d0919b247446648c592922312454c94511512276490889c912324b4448487b927a21ea049c919012521de48c887690e3245c4384041805e010201bc90f006d212e012884a91e700cc5ed424f84ee093a027c02f009d01460178050809b025c01c804c81272444049401b8036024a00cc0190125005e00b8092804725fc01148ed92f6008a475c96f0045238e4cd802291b7261c01148d9932e008a46bc99f004523564c9802291a725dc01148d192d6008a466c963004523164c780229153262c011489d92ce008a448c973004521ee4c1802290ef257c011487192ba008a044c0890045021e0438022808f011c0114045808a008a020c041004500de01b802290972434011408b8116008a021c04300450176425805c801f212c00747bf90961efa3f1c84b0fc501fe44e807e8f4f22743d34803913a200a3f0c89d0fc11f1e46287c68f5323143d447a3918a1e8a26ec8db09b91e7e46d879e901b236c40647e791b61f9a3eec8db0fb91ef646d87bc90b723b4438482191da2082405c8ed10151f6e47687da903f23ac40f481191d620423eac8e30fa91f2e47187ca90b323cc469447991e611e2422c8f310891f4e47f87d29093216442447f590b21fd21e8c8a907a1201e45488908343)))) (q (q (ReplayFast.packedGroup 6 0x27ec18283851d013a2e71c8c331d13135426b879a9d0f15742904e85815e03d2741c83912020b5c3b780e117a139de3d98c6680bf0a3c1528bf500be1c8c3a1874514322b244fe8305019239dc4198c3b1766213c61985830ec20d0c70a4e77857e0b041a181b516fa2aea02fc05f14320bfc1528e7713fa3a061a28e4e9cff134c54b4e779cee150c4fe4e7b86fe292a73bca191cee2b344ee899d12ae0a9473d8a9709a627f4064834507020e0c0c782bf105620cc61d80031766229c4278c97092624442c485850f9a0a4c3e04e7d910a325a73dc2a5068a27f4064818f057e20cc6268b8d17b229d273cc681157539de18385410e5a237c61d82a5068a39c615f80c913f911563478a7480bf017c22a8e711bae285273ac30913c139ce33e8a0e9ce3115402f8e6f860e39b618289f89cd739a40fa85270bd23902734c1f508563902733c54313f139961388b249cc3150439688df174e39823d9c5410e5a23745cf876f0b9a173c3b688df187634c442281ad00560a94732802b054a16143d988589ccb396c73284d510b139963d1879f0ffa1f4408f82710661398e1a1811b065539863e687d115f21f0471c83e10f3e396e26b80c318210f8626a83e109d1395e61c884688ab017c22a8c590b9e17341c28e570eda0a941c283451c9e396c72fc54113f1396e1528385068a393c72d883511d21cb44fc4e5b854a0e141a28e4f1a620afc0618e4593f226844b0872d11be21141958e430651316672b8daa892b125430546c38a821cb222ac2a5134a259450a8541070a0d14361872d0eda1dbc46f85cf0b9a30ec4228d31057e0cac19480c31c85017e63a84551cb6017c722876918b2214472a4e51823615ea722c45500be31644818daa80bf39140da83231b56171402f85cf129a394202fc05f00c20bf41b98760929b253472f86d3165e30f272fc94d187a16a472f4e518ebe0d0c3b48e511876213c70e4e518ebe0d0c0d981ad054a34c415f80c305321b8c37883b9109e21141958329104b047c41282269c8b39441ca8e44929b251436586e31299397e5858e5d8dc62ad262cc82f18b1396e6708e5708a939665ec8bc49caf0e1448487b51cab0d1470e4e519206240442289090f6a3942729c55d08a139464178d31054a2e241c283451b22220415f832b035a030c08f87fb1c9625843cf4e4b89aa1f5222acc751c960a9422a8769068a2784727c0c91b22393662882be88ab269c4908e4b0b8a30f4597823b0b9e259448f89a5070a11543b64e4b870a39261a2876f12121ed46c889e08d8724243da8901108a240c4178345070a259448f89a51102275c36184549c8f134c2894e4592121ed44ebc345030e0eea361c34d054a08fc1c2832888f303ac4f04455920620bc6988901108a0a941c2834513ae0cac1948881057e02ac0cc811f0ff61ff4406879f0f5206ec1f1858508aa1b0c26084789bb7134c3ea4d31854a0d3c4efc0cb057d275e48487b512022114481882f054a0e141a2832b06520afc1dc80ab023e099c6ed428f97ea0c8c14787430e8a277c50c8acf150e2b242d18cb50eba2b34365868515750a3e5fa828f13ae34c2720c01b002e0112568cad1152938fe15f8137065511be34b846f0d3934c650b8acb1a622ae433c8631158138ee3fc8821044e0cbc709c0ab023d34c63428aca95a319e43478ac11a3629ca4ebc32313ae25644ef8a19150e2b342d187610eba30f4130868515761b2c71d837293af275c541868b140d275e70982ff1c26168c3b0875d04c22c7c1918e031b561714698857b0af2018c04289d715a21a1428089cb0d9632a2709c5a30ec20d0c1528a151c26240c6eb8e049c27168c58f89a7187a17146d54e05905e30e415f872d017a14a427e428f97ea0a3c5428acf1c0a17246748a949c0b285c7028dab1c0724243da8901108a240c41782a5070a0d147014e05860a27ea147c323051e277c65a8a86851f0a9470989bb126a281c4dc89791c0a17142e785cd187a2cbc720868114fa1b4c1c28345051e38fc3b68851109e20bc42282bf06560ca405581371c8709c45bc428f868a0a944818901121220bc42287b5057e0cac1dc8d91077602ac09a828f019e1f743e84e41860a27aa71fc75f06860e146c889ea987b1d8461e875c9c0b0a941c2834505fe38143b74e138646384c65ac5a30ec21d741308b1f1a6232d436586d100e238ee0a581550afe1404710c4ad1951384e2d187610eba0984191805f06e537966ec832a996b168c3b0875d04c22c7c6988cb502aa01c45ac857f016e368a65ac2610b462c7c27e85010ac6122c202807107aa32d25faca2517ea2a62608cc110e593766424890898271ba45544bf5954a0a946ec8c131bca282c5fa83071c26173c2e68a7913022704342854115361cb446f88dd18762e7c71d87d11c42216271cc5890b0a2c8a719c3071c370a9470d4e2194f2260449d84d509ae1e7c0d68c669c27282c1838a790a821cb446e8b9f0d0a2a6c3198ca3153d2fd61528de51c2638842e785cd14f224ec4c089c1154238cc54d8e3b15f21f443e687e713de38e45fa8e3d98661f4c43e4bf581920c1415285890b0a1f041a681b317ea0b1271cc5cf054a135426b8e39130224ec3cd81ad0ff2270415285050a860c1406482c10e6220ac419855d10862ecc6268a6709e2) (q (ReplayFast.packedGroup 6 0x1ff41e644dd80322362004c5c913f23a1439a40059c060a941a88e3f1a86001447a88ef105e210c5cf8b89057e0cac636876f0156173c08f87fb0fba033c3ea84dd00123b3c67489bc800b38fc152835119f61d342c1858b172200143b789031202241c4178845114e2e2444082bf06560ca40d680bd09fa14a46f687c91d95001667d86050c0217242e28583054a0d4462f8005012e26f46638b63134202f40708ce3022d001667d86050c02173c1a8874d1722162c71f82a51d9a1ea4002803b00721ff408f89610656045c3f788469c7f0a941a88e3e9a870a941a88d431d5623d4477882f1872210c5cf8b89057e0cac636876f0156173c08f87fb0fba033c3ea84dd00123b3c4ea8eb58a9e30b2755c2a506a233ec3a685830b162e4475a8eab1da93b2e73388271da53aae67d8eab0c02253c24bc497124d350e152835105a63b2c47a88ef0fde20bc4218b9f17120afc1958c6d0ede02ac2e7811f0ff61f743f380cf01ea1f5426e80091d9e026404b8d4313a93b2e152835119f61d342c1858b17223ad47658ed58ede240c480882f108a2e24440832b06521f040d68e67103e3b4e03d86b5044d3b2e67d83510c0218147558c5f98be246a755ccfb0c023b2c766872d1329380e17f8e02879b3aac067811f0586058c0d685170a260f343cf4e3f9ace23d4477882f108638fa701c979137224cc15289eb1da23b3c701876e9da3359c5798d609d9f17342e782a506a23b3447a88ef105e210c5cf82bf06560ca43b680bf1c853b362e685cf054a0d4467d874d0b162e445918af90de21db44818901105e2114733832a97230a945c84d87937224cc54183071b0e3b2e152835111be23745f28c3b108a2e7c67d8d6706561dbc2c585cf1ccd3b2647c8ec7914e1832714c58b1c513a9e4b2891f134a0e4c1ca835113c2153c39688df11ba239c5f28c3b108a2e7c6268cfb1ace1d34440858b049635bc5918ea70ed53b1605484db0a253b0e3798abe9d8302f427e4ebf8976184275ec0bd198d3a162ab89ec800300a40138001022935be1c98391072a0a942e685c90c0a1f1c57c8c5f0ffa1fa45918243065e047c7428d6e9d770cbc08f80b30fa53ae61ff86569d6f13f45414eb5854a0d444ea89b90d0a272475a85290a963abc4da4eb58e5a237c61d82bf017a14041ff868f13693ace4198c4d02293ac63198ab69d5f0ffc27d4ead9102386c0d68b1c9d57136c05785129d530fe427d4ea78dde2be2733c2a51c360afc3d480ab0ffa047a719cbb91c651e9602f87a5156228647338e8f860a27f2738c15f0c19399e2c38cfb11ea20bc15283511ce11e9602f832317b60e143d28a0d1cce3a3c74fc30513e13a3e15283511d3e1dbc74789029d3f0a941a881670656211c747c82f1d1d399e5068e9f05fe271449f82a506a23a94733876c9d4b1be437e8ea395563a8631c8aa89d3f28344c2893f138a0bfc74b4e9d854a3a6e3ea88f49d2f0a941a88bf51846399e4818901105e2f944228d311c3633ec195858f1d361fdc3e04bf5854a0d443e387cd0ffa2fd467d874d0b1e16443e08b919c36090c5c8882a97eb0a9447a88ef105e210c74d832a90332fd455647a5854a0d442c38cfb11ea23bc4178843173e0cac194876d0ede09c42e785cd0baa1e942948e67134a25943e387fd10323a6a733c8f506a20bfc41782a5057e13843ea47a58b0e33ec4778b9f0ede17342e7876d06a20a94421832904e20cac47c88a711ea20bc43f87a50df6399c4d289650f8e2be43fe811f01960b0c27581991d11399e43f86fb0ede17342e7876d04e220bc1528e67060a26844b08e969d33032c1614e978f8e2be43fe8e989ccf21fc37d876f0b9e1db4138882f054a22046988e1b057e06b40648e968bab17342e7858719f623d461c85d5142a39d436145d58baa15047334e9b854a34c415f80c3023d17562c38cfb11ea20bc43f82a506a21e942ea8307132a275457c87f90df63a6608f80cb058613ac0d68e888df7135c06184ea8bab161c67d88f510fe1e9447c88a711de2e7c61c882f054a0d4436188811a62386c15f899513aa06b406185d4893f174424f42038ba2080c37d4e97934225842ea4bf58e5a15244f8494d860e0a941a888df11ba2f9461d8cfb057e13943e945d587c212562e6849487c31f341f08af880bf0c8c5fa805f146627fc4d58a310baa288465a868b145d175651889ff0baa28bc1c2894d0d0228a274acdc50c153a4e3748a2a98eb1b8c516494d944e24944d58e9106861d0c4a6876f12121ed463a87ff07753a463b0875f0da62cba4a6c5c914461cc42ae8a1f0cf6227e3188a2a8bab1d0c5188a2713fe15041c286850ba91ffe0c789e28bab26ac4ff8dd70e5a23744748b9f0f6a1db43b785c5129a1d7c1a18e1c818315043e68af91c7203047448c108183031c06083e18f820f843cd42938b92391a02fcbf506460a9402f8ab1155e25044e38a0d0e860a4c53d85a3196a1d8461e8aad068617141838dab1c0a240a149cab1141a271449f8985054a0d1417f8e8f05fe0d141c28743054a20ac4198c3b10862e7c5d9884f06560ca43b6876f07760ee40b38271094204d414987cd15f214943ff87c10ff2227c0c8811f0baa032429884db192e11cc2764e8f857e3a3606489f0851f1b8c555405f854a0a3c02f8a17159e) (ReplayFast.packedGroup 6 0x32403c809713aa04646278e2280f30c142e685cf0b8a160c3a182a500f2253c4ca857b023608743b686f115f238e41a68bf31c35087603c8995129e16142c483050c02180c2e687430ed2381471c834d1c3620c44158833052a232c4218c4d1ade1c8202fc05f13d50306410822680bf27e44d086010b9a0c1c02f8e2311be30ec5c58e39018225840d940c192c2381203cc5cd0b9e03041c9807883670c1c2a08e2311be30ec3a18e7680b31d0c15284bb1c061dbc1ca839300b2269448f8965142a281c1848541185a032446f88e71876229c69882bf0c160d346e240598e861dbc1c98395060a016449989b912f22a0c2a78c2d00be237c4738c3b114e31f474a4059860a1d0c3b78393072a1dac1528543019238cc24a894f132a1bbc70287f91b8e0d340d98e1b175a20ac26b8e89108608741978059023d371e4ca894f060a150c0648e331b8e229443f882f1d1606b41604495860a150c0648e330e8630b406088e7114e1252701c2a51c06285450383090a8230b406488df187638b272dca110c72284a701ce031b5531f6152834f18f9380e18287430a8603247198e031cb61db272fc2a51d01396e1828543019238cc03c86e90dc6391655f87b38c722b1203cc0c90a860c142e685cf0e860a9461680c111be01e461d87b3058138ce04e8099012e184c08c87ef1149380e2e785cd072603040eb86750c622afa060c0c90a860c141528c2d00be237c4738ba7187631345c582c1035a030401d8039022912ee4f084bb113d36ae3458a82913f1d0c6d544bb93d61d0c72f83850eda12ec2e685cf0e860a944fc83071cb60d1472244bb93f20c1c3968b4f1a61017e1838e32800b001402f8a33144e227c25d8e031211390e1a9874d04860ca2701c7b513c6380c3994e05872a0e4c57c4e0385da2e42700cbe517ed12ee002805f06462f6c51984bb1442227c5138dab0b9233a45114dfb855638025c8c38510d12de62a7872c913f001451789ff0d0a19e4435c89f145112ee4ff84bb0616278a188c31113c512ee5138385097623ec3da89e310d30d2c3d2c18f0775191e4d580170036006446844bf8c6628b225dca2707e3161c5fb43d18cf228aa1e4c1070c19058e2c38a7880971e743b74005800a286474787a5000a2a1c50c89dd12ae2ac4152805f06a20c8c5ed83c91c7e0f4456683f1105620cc41a8843189a23ec195832919f61d34121858b0f521ff405789fd0e6214a42b18a750096045c08a81851c2502be0b180af023d0fc654383d1159a0d441f888fb0f6a36444fe43f186a20a9415f80bd06462f6c71f89dd133a255c67d85830b16331c27e8501152e14a42b183df13fa29d405f804b1d5a13642068869054a0cac73381670acd0f46543868515760f4441a88fb11d233ec396858316f10f4654383510d0a2aec15282bf017a0f4467d88f518722e4439643d186a20a9415f80bd1c362a1c3428abb06462f6c71f89dd12ae160c2c58e0509fa14043e288470a520ffc3ee832b0e5a29d473380ab11ce058c0ae80cf189a012c08b43c98f4a00145438a1915620a9402f835106462f6c22a8acd079223d447c88a713fa0f4476883f087a3162c1e843f1854a20bc15f89fd017e28644ee899d12ae3ab43ea84d919d22a5a1e8ca870e6214a42b18a75097e063c30943c9950e286422a8acd06a20c8c5ed8cfb1ace1d342c583d1106220ac419886b000631343638a8713ba26744ab8b230f8a217c4fe87310a522e1c2b18a75009637ec1c0869315f2103c25d850f0c8e0f241f84dfb82d2057c08b44bb8976103c21e469382da171c57c43d18b0627744ce8957054a220470d82bf035a1f2405e8827198e13f42808a970a52158c1ef89fd14ea02fc0258ead09b210341e88693065e21a64238869021e10f4301850e8d27059473343d184de089c34983d11009115654382a506a21a1455d845511ea20bc61c82bf0e5a02f45c8c5290a9637ec27f44558d0a2aec5438cfb0b06115441a88e90e5a2de6294854b1d5e29d222ac351150e1a1455d82a5057e02f428083ff08a900163d2832300be2f6c0028a0d070a3a7c577c9c5127e26141528351112a23d4477882f10862e7c15f832b0eda1dbc611813701563a940b38b78912b0a941a88cfb0e9a11dc5c885930272050c19582bf105e211a2c9c5930f52225a1e6ca7b054a0d443428aa7079a23d44178c39057e1cb405e85290d1e2bbc27f43cd94f60d443428aa7138a24fc1528cfb0e9a160c7028847079a050c15f883511d21cb4294868f1d5e29a21e6c477054a0d442c9889511321fdc02e8e1b04863aec41540058f4a017c1918bdb070a001450383cd0602278262fc01911390f3648f89a5054a0d4471f83cd0ede240c480882f17ca211444082bf19f60cac194823f033202ac2c587c50f921ea440688270ffa06ec08f879900f6089a1e6ce3f12ca269415283510b9e17341e688f511de20bc4218b9f057e0cac194876d0156390a1e6c5c9141217342e78e3f12ca247c4d2835119f61d342c5860100121cb46748a1480130a9446f88dd187621145cf888106521db41258e64800b0a941a8832317b6380c00282ed060e0c14004876f12062404483882f021e2114453832b06522f94152835106462f6c67d8d670e9a162c12189f912c21cd42948e851bda246c3e287a90fba))) (q (q (ReplayFast.packedGroup 6 0x1e341918ee91415300e3a182a5070a0d143b78903105e38fc2b089e1140e06b61808c02818304443a182a5000a31640d6899913b20e141a282ff018106b62e282a506461e3471f85610ab6159471d81ad14ee27b41a282ff1c3631445794e3b8b3a1d743b08d2504c20dcc0a581510afa18ac25182a09c370e1472a41ad8e860a942e985d1130227041c2834505fe3954428884f109a20bc4228b9f11020afc70d832b1dbe1db40d6813715f21b8c71d4ee98b3a18a43ae876102a23b9e13083729dcb0f4c2024ee38b3213f2770c59d1279316617f8c589c7f1e343984e1f8d1a28da401c76b19461ba455e41918aca1cc2088c743000a17fc70f8a151bae0e1471f8345054a240c4808909105e30e442287b518ce0afc33e872d06520cac1dd8199047e04dc0ae811103760644401880e8183030472a4edf8e860e4c378876c97db1b445f64edd806200d449a85ad0a053b6e2d684fc9c8b00fc01d851498b31d0c62c4e1f870a1d0c722876d12121ed470f4e458dc61ba43458e4481832144427884d105e21145cf8e1b11020cac06083289db303242764ed78abe16647574afd8ab22bf270fc68b1c3d21ae1a9886b0f82162c362874a90d716341aa874e800b001443589fe86a70d4c76ac6c70e993286087887f1942391a435c6750d0221aa1e4c87f021e229c64b83c91c8d3b4e3468a1e9da319d45154ecf81e2144a75dc30b1d5b063c1df4eab83b63732747c3d508fa1012712c689143d1e96198850088ab0e143d24005800a389450c8e8f143211544b38aba88ab286422a8acd1d5620d447d8cfb14322ac42c38a870b063aec2b18eac9d773abc7564eab94320d441528eab1d762862766cec919f53aee22a8acd06a20a9415f80bd1d5a350e2b18e2288ab2ac41838d4308a938960028acf1c4a2ac2755ceab150d389650c8e251cf13a863de87c49c4b286414c83451c4a3a845438a19068a0a947554ea194320a641a28ea11c4b30ec4278e249d43286417f8345054a0afc05e8ea11d753b2e3da88aa9d7714041ff8ead8d1a29d2755caf313f93a9e08d85809d4b10347044ea3831a050c3064ea18b462a9274fc3ff1d3b155427d4e998b4613f225dc4bb03213a560b38df89cef1ba47504bf582ce2fd273ac6b50d822aac3198aa69ccb20bc15f4d2b8272164a002c0051a55397e3468a689a5728344e289850e860a941918385068a0bfc6958851109e21344178845173e386c440832b06521dbc060cc230eda06b40b3827115f21b8c0604e49870a1d0c7248e3f8eda1b8c71f4e5b97ca20e2724c35112022f943a686b50d82284c3198a0e9c7f1ba472d4df9854a23bc421832904e20cac47a882f1bf21f1c57c87fd1d3a135c744811f035a3a62719c63314f92bce1828c0280132bcc15f400580121d1c3c880049c470ffc27f4e0989b2143a702cbe51d05380e5488633151937e6014802b0585371e67d8ceb0c1536fe2c184fc989f02746e24009989e0e140048a0713c236ae1808e5e9b0f28443348a0e801300246278a171b0e17142e48a0b1412168c1e64d87989e0e143a18e489adf134c2874d5f81ee0b92627cc4f12121ed45774c4f8e860a9444f85cf070a0d1417f82990eda0ee437886e310a2213c41788451c360afc440832b065202ac09b81ad10492fce2ae8afc95df0e144a6c3451c11206648487b50481200625284ca8c930cc427e45d58ac63aba1e6ccc7072b0cc42bd4059900215e2004c009142a01647368aad06a21d0c1528395070a2a0c2c38cfb11de210c5cf832b06521db42ea876e872b2ab45f98a14801301643a18009141a0c1c1ca8a7b129a20621cac4df060e1d0c57783950799002600483071ce9175613885d4801301641a887431a8600244818901105e30e45f28b690e5a1d340d586490d62313c5038dbf1d72283a004c059189e259448f89a50e863a9c3b78c230b9e002475a89e080131d0c71f835111be2f9467d874d0b160022627c0591a861d0c62783851b0d350e2c386c317ce33ea627c05917e71d0c1c28e3f09be1d0c1c28d4280b301646fc4beb885223625d6c4c10c15256e3188ab68d1f207c1134241870a01e61a28d9080b3016403c8a150cea2afc0d9ca150c62075a03cc90318723ad403c405980b206cc5578a0d0482171454c8aad0b4615ec19885010d0a2a9c1ff868f14d11da61a1895a84831d0c3b58ca30dd23a8a0d9c1b30ed21d0c120876a95a30cc42bf476983661a2c3b4480182ee15fa3b4c7431946284c3b586e90c72284225dc7c7100111c630884710c1912560708114869f07cc1714331829202dc06d41b380b206cc1988a14869b211442743318b8a1724549868d17d629c42aa851e836717242e2805903662b4450b41b380f20c242a7872d11be30ec2e485c500b20a94191868b141628240d985550d1228120d9c5a3163e13ec27e857b0af202f40a480b702620f5423e82bf011e02041a1846716161d8a03cc68b13c1017e152807880b337e402c89811382282c53c8aa1070a06ca02cc05900be227a14ac6cb0ec5090665186e91c8901e61a78d5e80bf160c3a182a50b8a173c2e6860100be269448f8965142a281c2bd811b13c20c2461680c911be30ec42282bf069a38e4702876d06620cac12082711c722be202fc05f00f236aa10ec477164501e618286010c0a) (ReplayFast.packedGroup 6 0x30dc15f82d71cda391c28a85850b120d5c0b6403592520a8c1778015002600447b3893901d600d43c68edd019214c47708bab110a0afc21b85c50b0620cc4698c4d0aca044c0c086289dc300d47708f68886f134c29880c9086d00d64948f67127203ac15182ef002a004c00888e306b600d429485610aca24d449880c909a610de78582bf105620cc0018c4d086d00d60088013002a238c1ad89291ece24e415182ef006200d42c188851ec223b2442c0c90a62221461b403586b624a47b3893901d60a8c17780350062140c49a80c90a622eac15f85c5105620cc58c8c4d05ae044c1c5818112b21e2c3144f678ab6341449a8f670b06032449482a305de005400980111ed20afc61d87310f1a1e2c471895907161cec7414f69802a004c008834306b6238c3c687609ecf004400980151ec6238c1ad855b12520a8c17780c9057e20bc47a87310f163cdc4ac4f658d821d5267fc54719fd3d8e2ad8e3e9ec33b8c43d4f5f822a245416c4d59882235627aecb1911413d6e004874c9a771b8c69d4f598dee1f321cbc39705ae05ac3b74ed584fe08da1b0c3611da93d5e1cb80e705ad2c7e58f89409eab168c2804f538a5e1cb2795c8ed006a00c400a801300223caa76ec0150026004447685611db9115e2c7874a878f0f1c22b4f5197ce1b0a738c5cb1ce13d3e07785129e9b23645d0c67d0ce22e82435c73f10d5330666082d09e9719d444e4f498b8a1e124ebc38313ad2d3e1848b4e98f31bbc63c4f478dde17443b94f458a5e325a0a0c7890efd04ee0a083bb027e04ec64b4141828a050464b4f438dde17343b543958ba20e527a0c5db0f053cfe26186129e7b06dc1ab82bc963f005400980110b06161c58f88ec9e77308c1da4f3987160b52670c74319c13cde39d8c0c9e573cac2804ba396d62e8a79ac55d1745019e033802f0066084c10b827905393cce3408944925b0a644964bab89a614c40648bab194d3cc62988cc89e5f134c60b8cf919a92006226880108a13cb6295818f198630da795c5a310f53ca61ad861319d61d52793c3eb07c62c72792c52b09a6329c5968c329e4712b42bf4f2182ea0e9a78fc55309f93c7620a841715f53c6e1b7837100e12d9e3af875d06de0dc45b34f1786d60db478b4f199a2a1ca278bcd2900e23c56245875c9e2732d42d187610eba0dac1b6848b00e13c4633a8a189db3134c2988ed89e1f049c2bf4f0d8faa23d43a64f0b89a614c4064888509d93c261e984329e0f14dc2e38dc29e0b19bc50c4f0381d627f2780c531186d2cde59b883884a70cec12983409dff19a45614efd8696243277dc26d0336089277cc33b067e0a046b44ef787160a8c68c8d4e9deb0d7c0c483c09de70b5c73683890f9905c60b880a09de30c545b682e3016a0e6c0804eef873a0ce2776c73f1dd72c1452a4ee9938e006400b88da963706c458d4eb7874a0402759c31505c505b601f8b2302d93a5e2f987050f093a560b980fe9cdf18ec31e88d482db12740b68af89cdb0b5c13982d8881b136420685149c9307c418b82129c4f02fc15482be9c370fec74e4d278032006c0214ccb87be195a62cc031006a140a5fac52309621e824e1c5510a762a4a49ec59d138624f469340c18182001c7244b4f8a9203246168b4f057d2f062978e46912b066411f8226872b1bbc2078cca860b14bc2698513195a1cb2088c631141d001e06082a5000a17fc0888c59070a0e5429485610ab61594003891b060a009a003c2a506a214a47138743000e0c144b089eb13da39b42e98bc0800f0a941a885291c4e1d0c6fa8e6d000e23d4477882f10862e7c579832b0eda258474a400786a20a9467d80070b1e16444158af312c227b42e98bf4872b244c74b8e6f112a3acc003884d1c35001e67d85910e860d4c2c787c9104e0d443a686b5054a210c5cf839506523b7c0038226912b3acc74b88949d670a945c48c3b109e386a74bc967139219d431889cc912b17fc44a8e6f91f61ed470d4e6d8ba21a345e64e67816a036a44ac7431129389e04c89a11372399c4da40278052009c0868b891d66246a6fcc7f5112537d63468a62872717fc2c9411181820014088868b072639b46fa4bc19c4e23bc6fc8bc09c4f134c3a182a519f60d4c2c8858f16462be46f08ede9beb1a2c1c289d5132a253c6fa88ef072a389a6fac68b070a37d2733c0c915e631745c64e279c4e2a0a1c9ce6f07261a2c4ea8995129e0d441528aa11cce23d4477882f072a0afc54180bd1dc5399e3458df593aa26544a783510e860a942ff8895072a20ac7764bf586a21d0c1528e971cce379476f439586a21d0c1528843173e0cac76f8c2317e90e4e3458e6d0d160d443a182a51dd220ac41a884311f633ec3a683530d8a1ad455085830722291c1c989d5132a25444a785c50e860e542c88df50f82174440f8a93179e147c2bc857b01f60f6408d8043065e06541134395872a3ada088c0c1000a3bac3458e6d0d1604447138351054a2a0c776caf313f1389e2af8e269dd703040028e6f02223ba61528351057e02f434589f901922a0c7718aa09d9f134c06184e71d9d38ee74d8cfa9beb16442c78df498071fdc05747d789a61f5a4c5c84911f50446191882b173e328c3458ac50c66262a060c005064604440608a170f1a300c2e28ee90aca38ec5054ee98b8a)) (q (ReplayFast.packedGroup 6 0x1cca4a8c58712a125661ab8291189d25460b68727186525262b0878b0e6925161c78b249283134c28a49358e0217bc3c2415f82be05843b7492984f60a72492c10105d5247600a8011002618c4462891d00ce3d2a48ec0150022004c5d089510c62231401283171e9523fe3da88868e3b0a140fd431f87721d34139cbe5109d09a639e874e806709cc019419d833a065c15e403384d20ee2018c2af09ae2162012c015002600440128f4c805f1c741e04025805e14a418f8025124a24a401880150026004401982cf05a20c643978343113a233414c88ff06fa0dfc1c58c37112225644a08f69031e238c3c183c1163e1714763885491ff00540098011004a24940188033059e0c6444e802f11fe3cd401148ff802a004c0088025124a00c401982cf0632227414c88cd05a20d0c18f892901d6247447f82d6923b00540098011004a24940188033059e0c6444e829905a20d0c18f89290e4a0aac4488f6911c60ee44278be5123a1d344a486c1172d247600a801100260094492803100660b3c18c889d05a20d0c01789290e4a0aac33d889111a63da42b288e3163e1d3a314c181188d019641d810f191900be0088013002a00944928929005e0aac4488f6911c61c940188033059e0b441a180651ece1d32032c92900ca25641c5831f004a249447a88fb18721ed448e83b912a20a6418c892080d3240c075883b05b50196017801100260054012892512520aac4488f6911c633042c18c59126a161c4a08f6110f63dac1a180650bb618a446c891d11d21ed46cb80688c531e2c3c1862907420282034c0150bb60c7c0348d3f077625140c086270c6615e425184669ed70094492803100660b4269fc01100260054012892512520aac4488f6911c61c9469f4f69806200cc79fc36905a133060178725004a249401880331e7e33047b0c941063e23d447d8c390f6a24744a88c371ec13cfe008801500260094492803100663cfc47a88fb18721ed448e8951059e0b4418c83431ed93cfe0178725004a24940188033198100be0128925125200c400a8013002200cc017837f11223da4168834306d2238c58f8f6f0e9e3dac39e8f3e9edf3da4012892500220054009803100660b444a08343059e23d447d8c390f6a24744a883191edb227470a88cc9ed70d0c7b24f699b2e00ba7b3c6b50d823cfe46a86331289365e00a8013002230dc7a64c718e7a216261bc929071625643c58c36805f0c7c0174ba38a62329a18fc025124a0bb46cb402f804a2494018801500260044019802f1076345442888e9123a3cfc4a8402f802a004c008802f10a230e418f88d9123b247400a8013002222cc638431f92520b5416b80e1004a249401880150026004401982cf0632227446681db01d625245d18022805f00bc7b08950805f1cac49482d503aa00944928031005e00cc16782d106860ee41468211063d3d86012892500620054009801100663cfe16782d106320d0c70e889c9e770e7c19c424586ae0af412283b89e5707bc3334ee18a6a0d640c689309dbb161c67d4dc586ae0afa682c233068131e640681ba98e334144764c4985120eba012c025123930de4948065002a004c008837d06fe1e0c3c088910bca179c2ed8c48986308cc1cf834097cf160c3144bd186b60e2c15182ef12062424417883b0f6a0af416a820117670d6c1dc4b8d846e0cfa4efc2a305de0e2407782d692730d644ef49318e5a30c41dd491985de0dfc638491785061e02487c28d042116563718d0e881f1ea444b8594881b0f8c3cf40258022005400980251e99024e79d876e806b2f9c574402592520a8c17780150026004401a89410126238c0b6802511d905b61ad80c90b0e150c15f8833105e2ecc47a84eb0e463032012c92902da0e241c380110026005404988e306b600d44a0818f05de341461b85290ac624e44988025114a2c7c79f402581d60a8c48b890f004a20bc41d810f1c4e0af416c840d032e1e6c3498af9081e370a0b6c0110026005404988e306b600d44a0818f12520a8c1778e4f077623b44288c3710762cf449c4093806a250449482a305de24640328015002601a4008816d004630dc49a8ee1012625643c38e4f1b560d0c44887610b7617ac3bf878307422d4c071c0ff0a4d024e0088015002605b401180930aba24c47708035128230dc49a85430192063c49482a305de3b7472780e701c60d0c1ab8359171a1d842c184c318f2184a5c6c015002600443978067113a0a645c683bf189a2152049c92905de00d44a08011002a004c0b68023186e24d477082a30e62393c1ac83570f0e25642a180c9031e3b7407080e701c6024c63c8bd10c1931e649482a305de245c4878025114a2284455887f105e20ec5cf87b505820b5463c83bf032e0a441f04093922e243c00a8013004a004471c887b0a46148425885c50bda024c1328dc515f218446308c789dc324a40328015002600441be837f071622444ac87870f021e0c2f585f30bea31266de8c4901253b7601a894100220054009816d004630dc49a85430192063c49482a305de019403481130fda1fac61d8b19057e0b5c1a1834506fa0e2c448895906761e1c3b087830ae616ea61bc5571a0905b601a8941002a004c0088f2b125203ac29b818f05460bbc48b80250192134c08987ed0fd62e9c61d8b190006) (ReplayFast.packedGroup 6 0x134c07580c90a620bc459e8839107e2e9c626880709d6160c3144b37966e2cf2804c0610032006c00b88e2a00f113422784830811401633f8a6ca00709ec10a500182f22d4a7ffca8d0cde28227fec2871c813fee07e85209ff305b44f24f1d82da27b2720c0611c812eae3408a10800f07fc00340c18eca03024d5c2f713551c2e1518baa8e1301840a480708b7b1c24048870a8b7316e403685bc9d9f032476740078eca001a4d3c73d134d0fae01583ea9def00fc78e4ca18a623282060c2b70181390e39f8e429bff1d046ff4da78e86369a717c2ef1ded2eae1788baa9ba7251c71744998646374a0b6c30102d90d4e39f835287970f2c24c4fcb8e7e3f2a6cec7431b3934de3a18d369fef154c76d4ff58956337a7b8c64f1ee13a5605c8e949cdf18e47374ff3889a12942284ff180c2006400b801b1189005605c80149fdf28540f88abe98b7018462d4e41803239027f6ca85159e0a4c54a4feb8fea221a7f4c5c70a1d3f9e1ff85009fcb02f41664fe38b0e34827f0c01d0386347a7efc35b18370bbc60d44f1817a13c27eec5c919453f6e1ce82e29fb3007406d4fd79a3e0f9c00e8f9e9ea3161c7a88bae879323d41e488f89fab1cec1d84fd38e7e0d447ad4fd181920bc415f4fcf869624b27e6c56d09f531fe0e48c7e9f970d443a64fc9998e02d45b14fc787163e12285c50b194d3f160d181ce9f8707a41714fc1817215ea7a4c37d1e9218327dfc2a305b13ef615188f510760b627dac3430599360e1518d829f67007c06d4faf99e61db275fc587175d382639782e49b43173475f495186022542149c52b0525337e1ec842e99b3184438f83be995f043c48183b0993f04fc1dd4c9d86b60a8c15f4b8386be2cd62c8874e93b70a4470449d3855a21624e7cb6d075d272e17b80c906b60a8c59b89aa938f0d743638d74937f032416245d381d2174c289449f80062e7c24f49bb8e7e0d2c3a649b781ba0b424d9c6e319c126ae1c58b3c9347118c2bc487785320f02017c02f0c210f9e16780b51a3d0bf60c2860c814b0f6c217409f8e260ef204ac3db0865021612483b881071e243b04081825e0cfa031c35b057d018603189cb00c232ba031c631139e3364030c0a5013e0204042806305fa01842948095139618c431986350c6e274c2338877134626dc2ea855d0aca26ec4df8433138e134c22583df0c9e020c6d085f70afe04bc4d9874507ce276c2c389a6810702544e586330c6a021417e806308ce020c0408fb2934f1ad459a49a3812a272c3188b8281471cbc10a40958c8a018405280a3013e018c334867f0d02273c4db89a70c72337c2b189bf134626ec7db844b012a198c0648215063226aa593c3430589018617e80a50146027c0308063193a26ec27d84fd07ae3ebc4e584051f6a18f459380d7089e074c3318211193d3ed67d78fb513953eee13983ba996717e42904b39831e2ce264ecfaf139632cc64e4fb98b0e2bd2659c06309be3ebc6598fb787ae10227dac669139d3ece2bc8cf69f6304bc2bf4faf8e6e18c44e78637014a028c04f80830ce626dc22886530cea269c18b81fd04213eb61eb84049ee30f5c7b84fab90b220e459e4fa9889e3c242284fa7869628d27d2c3170e653e8e1b483389f431acc34a450b8e4e142a7cfc2e70e3a0b927cdc2cf059605547cd4f9d85960d9e1b2836700e13e6e130807086ab1d2c3a786c506aa1f027ccc319009d3e5e2b48f95809e112a7c9ca410cd2290a7c8c5ed025615ea7c7c55709f53e36246815900e126be1b5875e92632c2c1b887608c0f26bc00c8017003623aa300cd1b170a05ec07f426b84d61d3c3028601126109ae47a88fb18721ed439686070775057e3b68c2302be09ac57c4f8b80620ab43cf4f8981ae03640994f239e4615ea5f7c52b01963e045f78c969f0f268c00c801b002e23327c2c2a305de0b527c1c4c10b0a3cd27c0c18d0b1218327bfc15501b53df63398a1e9ef71b845164f798f062d6c1754f779d560b5416b81db01d627d2755ca8f1d562942704c29716492d9e1e28e08802300445b34f1380223c4a78bc0111e2d3c6e0088f1a9a4f00446934bed80222fb26b6c0111ad930f60088c3c9d2300447484e69802239a2720c0111c8139ae0088e6a8113004404440878022021a021c0110085022e008808a808b00440224db9802236e2023c011008d37260088dc89a5300446944d1f8022347a597c011165d2c4e0088b1280e300440384b0b80222c2a595c01116553a2e064818f00ce3ccc08c8e8b0f7601327bac0db0a013dce454866d11a53dc624584049edf12042334f6d84b20a727b5c14b02613d367a688d89ed305340994f67859a0b4418c81ce9ec3055c1664f4d8cfa22a27a5c5d3071e1dca79ac5c90c152c6e3c4875c92430d6c3aa43eb87d60f8c58d449d8a2a1274289416181d2144c0b081128c53144c3148112923b0044022804305460a9447585c11121019e0d882a7058100960758112802b05cc0804011923a0042009c78d032100460338025002a004c0088921062e3d32799c357036e0b12763c42f0a4d365e28a81d51a7f03841754ba188162e82660c5831819323630f857a98b30df43c14c4781fa0baa033c067002a004c008889d123b24747994c378de6343a5d0c4b908951fce07087f2972f063c0894b1f8f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x19f45465159a2b2456c4f5853714f5456e295853113e145665458a770a8627b28abc587134d455651b8673148538967128a2ea2a7453c51751518cfa2ae28a7c67d145145361b680709cdf1ba43718e6f1189452e0938155067d45265a382d4a28f19a4454506f86ce41ba8a2c17902e60d028a1c285075d442e00c910a8a17222c41c850aa2833c8c654857e9773140427d80bd0a522ee415f513f8b463a443ae86cb17da052c0aa913d9e4615fc6548500a2771bfc3c2513981f2149a70ec30d1c3944de2128666a26b0ddc22550eda1da2e6a899c0c913c944c61d285e70f09445e0fb9116a25f0114175512d86a23f2c4c5c98b065544ae05e82bf18ba044a836c55520d944a60f682eaa24f0e8c1d2801aa24b13fc4bf80daa247186c30b84fa828317940a05121835235a288cd1090bea446288fc3a501ee0baa863c705218d44760648f5aa23710a40235119a21217cc00b511785d641e487651158a9215144f44c47874a311a889c35b07754446360874aa21f2e14886c0fb21d9442e00b801b11ad442607d8526a20f408c1735105901a1f12332c5f501fa19942935103818e313a880c3131a7143fe214842b002e011a87ec151014143ee00d80170032008a734c1f71cd2149a87cc68b142143de38f83c0a1eb1ee402650f383922842728cbf70656160c72850f1842a084c12b829ca1df0c4c80b50ed8c7a18ec0214d1f9a3e037403581ce98c707dc1d182e2847f0e743c2421d832e09b411f821c8c1f318c30750eb81d62e5a833c4d30acd3d6637c8f5897cf152461642498af615e4093845d00e108061ad803307720af41228201043b079483381ba82bf0d6c39d885111ea240c5d983bb1a9e3034124815f027e08720c0c35b10a223d41dd8c0d03022f9a874c317009d439e2ab851e9ad70dac6b540838b5a020a872c7890bc1438e2b18c80a1c30c4c7cd50df861e0be44f2462f861e27da0b8c62f02e2189286ec74514a5436e3af875d0b6a3c6a86cc3a320ed3aee14c8ebaa1af06f416550d58b5a2c6a869ca091c2a27b2868c7070f01433e19f8175026543363b190cb86da0dac038424d8ec21d741b68bec810b09340424f8d8f021e0c14184b5002d01860308f8c9f3301847cc4f9b80c23e6a7cec0611f393e5e0308f96802301840084f1380c23c4a78bc0611e2d3c6e0308f1a9a4f01846934bed80c22fb26b6c0611ad930f60308c3c9d2301847484cb580c232d2734c0611cd139ae0308e6a8033018400c401780c2005a00dc061003534a60308d28976b01845da4b2f80c22cba5b0c06116c12c4e0308b12809f0184027405180c201425a9c06116a501c60308070961701845854b2b80c22caa7b4c33f067205d47b44deb89a637ac7a950c989aa135c5a350c78846199a862c0611c82005c00d8019008e199a861c0610b4a1684038411d8f8a04743e850c184ba074a713c3011c4d42fe31e863b11b142f631a863711b142ee0308f1b0ebe42e612f82d089bb018400d84dc997b01842f785f1197942de3c08ffd05d542d6245848d0a0142ce28e8db2a16328fc0ed8aa8a15f0e2c16b436780c20d9a856c25d215705641bc50a9972209cc4dd50a78b0e32627cac0611f2942961be8784a1472ba40cdc37f0335317e030801b18bd428629486710e5a427e18789f4a13b12bc84dc581173615e484cc14d2055425e5218671148d425605a80fea1270e7c19c82830f0935c60be8d70a12313f4280855f0809423e03085ab0b5e01c27c5c7251f15423600e8b6d062a02d44af508b8a66305a844c5a10afd421e1c5877299931c9439185c919914216552873b1545420e54d867d154142063348a568fcb018400c8017003622423edc7db0fc941fe3408a0aa0fb01842d385a91e3635b2498c06112621d7283dc4ab07b2119283cc0fb05d541de3838784a05705cc81550758356098a0a7c14f014141ce35a8a2ca0e305f40ba857aa0df049c19f506d8842147a835c6f3145941a63348a289be337c4066506790222022832c3a50746191a347c35d052e0ee20cdc8e90f6a237458c88df108a2f9439f834b05562fdc4dd83531b9a0cac194847702721ad43e0803303361a3a601cc030f81418e2e280e10a36391c511506190fe22b282fc1790175082e030820b009d4176269852d16ad416e34089fea0b31cec5d7879d05693286650860ca0af19fc50f50558aba3fd2829ca1d20a33384827c79d137541362ad851ea0970e4442c89010ee941260cf8226a08f26ec822c79d113d410e155903aa08328741558a1aa07f11fc233479785de1e5a81ec4d320773a6c3a5503994ae19a452c41b594ae06d4501503782f20e9a81ac5810af20534098503380d6170a818c6c114ad40be3a5873f12422872816c0c91fa540ae05c8130a00301843c190010efd40a650d89e3143a409e17b837f10d140967be8a2aa047018400b8d26a04329fc80fca2b155225444fa4f7b9ef628aa80ec1631531406e23d85810af2053424285c288f7128c23d84caa0330ddc2c08579029a12242e14cc38a86063c6618c32a02f07b41714b9781920c045cb501582aa0dea5a4c4d30a56159c3948417082a34545a44e5592aa314472a500f8746403a809c5f320231c043bf500f8e061e02806c2890e19402e177852b054603ac064818f167a245408946298546) (q (ReplayFast.packedGroup 6 0x2446cc52f38112022c0439146a5cf4b9c56752f1818228a2977c1f705c54bb69438f9ea5d7496c8a08ca925d3023c8c551d18542023c25391d0a5cf29845618a191dfa292a972cab31422255451552e3941e3bf452052e1862a0b3c0d2895ea5bf19cc53451bd86fe290a707ce0f14ca46f453b52dda50629fa949d29315294a0e9418ac09e831e2c7a05045a08a2fda96dcbf70f3a338296cc6e919c14b5e5ed874f0696298479b8a1c9a23076c68852d58e9e0d2c6068a1ca5a748b46a084b3085d4b461a5835b14394b3e3a7874b0d6a3472966ce0b19c14b2e2eb8578938703ac6fd45398a72270c29e8a64a5930e1452652c79c82408c17452c5896210ba961cda71946296a960c0b900854afe0028a549cf739ec53052bd94be29542c38a4ea5770e1452c52b782f64ada8b2d16515994ae65308acf23c226ea95bc1730af939fe73f8a86a453338452f922914a94ad652a85c914a14ace1818a32a5630c4c16552afa4b217b42bd52ad88c217642bc529b8e464a6a955c57b0afe17bc65441658652059408f52a9951e329c4fa52a78cea2782952c9eb1c2a281a951ca7b1516289c5fd89f0a4231b5c5498a830a6227e236bd2110dad089e197832b04de089a950c8771411498639f9260a53f29449498cfaa53b28dc33b8a42a5370dfc1954eab94a228ec1bf8eaaa53328dc60b8a42a52f0aac2b35291a522293a656ccad1c8d4a566f689c4a5272a2c2c38a76a5230d4451041b9a20a06e2947c37f14714a3614c8a0ea5170aac523528983c203b477b5287816a010a942c18f005d4a0e2c38aa8a50349a453e527f85e60c244f2527d94ae2c0c520527b8dd249e652c8d9d1485451e00b8ff10032451a93bca95150a28c45fd89faa4eb1d543a7873f206149ce3608fca9a4f349c8e2c1ed238a0baa938c78524ce15e2937c1c5059549b62eb851ea4d719a452052698cd229fa933c4af195149960758a48a4c70e2c51a526186a20cba92fc523016a36e292cc12b24b1497629180fb0c82010a92dc57924a215fa92cc641010d41066699040a4af2a44555924118d949561c88a38a4a7450474c925182ee462a29cc9ed0a7227a2927c1f705d5349e00b8d271c820baa926caad13f2150c541524b8afa189c0b791d0a493154c5e75247870a295a922ce8f080a12242bc5243870a297a920c38514b548fe2d184d0a47b005c098523ba41a1d3c64c8d1ca47340a451352378dd21b8c55e52358bb212da60ecc1d011548ce140827b04c52e361cc8b8ca4632a442e48aaaa45f0ebc904c17d2411483e320920e9b0b17bc3808d84a45b17ac28f522b8d6a29126acca55146a280c5308a1d149a296452889e703b617242998d58a45330ac528520b803e118c9054cd598c23352913c59f00e148965328673151d488e90f91e30e95488654284d31529487e67d921d95ea28b290dc15702b20b4290cc313059d485e57a8a5aa42b294407589e6a4270a243bf52118a9214bc4f6520f8176021a906cbf714ad482e9038580a413023c0ba8ca90b01481e0a68175026148161b382d0a3a72cfc8e98578a407005c2568fb08403067410051a394ba2b1456591a3145d479626991e4a4031d3c2c38d5b150147fe50c91fd8cea2b0a8fdca5923f319d45014ed19da227fa896c2a5225947de74a8526a3eb479c5434c7598ea28ca1eac47d07aa100a8f9cac10ce22b2a8f8ca5d158a28bc15286b5225947be3748a58a3db297456680c1145d3aae51d8eab141147ae52e8a2f054a0caa8f4c0d701aa0dd41318070a3cf29d42968a96a3cb1ad4548491b94e219cc55f40018002246a8f1c6b514b5478635a8ac8a3bf298c3398a7ea3bb0a941a2832aa3b7475c81280c123b329343398a58a3af00145304b8b971624aa8eac091074d474e65483d5011506d60da8a1ca3a347242be506ba0d628aa8e7c6bb1ae947362f4801b002e36e28e5c6e31a3947268c584fca38f0f4c21651c5817204028e1ca570cfa29728e0c1d104c546fe5cf80030ede1c8c582874114de2af48458a90a37b14fc54551bb957619fc53a51b9a3721d0c3a08a5aa37329843a28ac8a36f19f4566518b816e462a8dacdbb14be1d14563515795a62a0c5658a9309a6455a8d9c98f0e9946c655d8a750cda2b0a8d7ca6f0a8a2a028d6c06d00de0de28d5c35b145146a61ad8d74a34f146421651a594e619dc56051a38d6a3f2a8cfc98f233e2ae28d0c39f074200628cfc6b3158d467633e8abaa33729f453f91958cde281a8b3d167232946665ed874314bd465e3b7876d0dd245d28cad185159d464e3da8ebaa323280475d89e4a31f05f40ba857ca31b0e941d180188d0b280c3428a56a31705240984adf95be29c454985331559206e152881aa3132aa452c8a2b00f227d2858d0b11419461e52884d3149d45768ae8a7ca30b1cec3a08ac69d873b0c562518391ba23a45cf87b50ede1d045828a2d1b2227da86bc31921ad46068b68a72a2ff2acc8bec67314d545ee18c82caa2f32ae4560866f142d45de5678a950b922aba8afd15f151945d655485c9151d45ce77f8abaa2e32b0c5548a8f14222af44fa8fdd22df382c75d516d8ce62b028b5ca7522d319cc56151678e761cf45645157958a2a0c8ab8aaca2cb2a4c2e48aaca2c71e4c3ae5161a2a22b2a8afc5c9154d45762c38aa6a2b7) (ReplayFast.packedGroup 6 0x487c90b5379a6f21d2aa25c7830512512aa3dc01700321b0445454799566296496e86c10e7e1d2aa3bc70d0f0951d65f288bb0e9a369468e512d8e7e44b2a39c48d0af151c617682e6a8df2a1454a8f01146151b61d09371010d51ae53f92832799513652c8a4306965132a34c45900e1519e23f8580a8cb293c9a08dcd14714e7e39f939ea8c715ec2808175231551861d184dca7df1d149f7545f85562162a2eca771516429c54a545b8032006c45453658ae64d92a2cc01f08cd515e819935ea8ab30a407152ffa5fe2b1aa29caa7151a2904a2089f2a8a32abc5248a95288227eaa21d44315211ec691e801b0f61513e98f8466a89b0aac195544b874a4022a24c9bb14ad511e8da923b257a457497f86bb137551165078d111481510e55589f7148a51060c78024a87f297c518943d868a0c0c1528bb8a877190404454398af6462c280542f802e006ca174cfd825e33f4040537b80d64deaa17d42f11c550de58c82daa86b17ac3bf5433952a4a4c5fb8a50a863238c9e4942f97ee2242a16c3a12342006c00b88eca8572a2c54a886914a150a65fb8a54a84f168c3b0875d06d23c6c245848124b61402a12c903107626aa42bc857186d508e58585a928432cac3b0541f89fa507427d47bf8f7e2182a0ec3312281506e2a7854914f5506650e830913cd505e11780809bfb1d0c6ef8dfca82b04bc0454ddf8e86377aa09c38d189d50462d3875ca81f097412c820ca81b1724843540b88ba432aa04cb0b0ec5501e1818a2a8d4b049c352906ea80b116422d8432a80702f485d54018996112283ed07d12614ffe9e990c285e70bcc64453fd8d8a162c5d753fb8606278a96cd2d914bd4fe64f38bf713f5452e4db914b05a14fde8a093aea7eb2d3c4fe53f380160ac40cc832f86520cbc1c1811ea7e30a0419d53ef854a1f4a9f6c22906714fae00d8ee8a7d3007406e481d903a237a9f3c81f1df5351e3a08d46a7cb0dac117833ea7c7046c8ee53e1868a0c0c1dc53df94a20a9451153dd94aa0a9451353db94ca172453453d9813a026430953d7913e28729eac1ed1c814f4e1b2926ea7a328b41a88a5aa79f022c23343b582ce0ed29e6cbf714b14f2e5fb8a4ca79323b42c388daa0bf4dc482f8016a0df41bc03853c7825a4f161299390a78704bc9b88bf106824f062f68233002d25161c68944a77f0e6c1cc84dca0930cb4824832a8493430c12453bd85663bda9ddc09901360efa62fc01718bd45369db8d6b22994ee678d8762a76f0cec19c8127276d3bae3a18eea8d931b241ae8d54a76f08bc0384c9f91d21ed446f8be506be327c3a753b5965e092259ac45d091d0d8e1b18b34a6d7157c9b54fc584a23f124a2cb8312894ece24d83c6964f168c2808763017a2c9a0b7c16f028f051c050537391762f9464c937316b9445607d841d008d154688a89eb0aa2298a870d0e1235a4ac29d8c30d061e27829d7c0d70a014eb66708a4ea757338450e53a98bba15ea9d3c4530d294e9645f8904a74716442c787c0a7434e4486187a4a6f703649bd539f86a20a941944311860e0c429cec21f0f814e6e9cc873b158229243749086a7331dbc3b586e926114e5e91b876ca72b2404229939391761a5298ad31515994e46861857aa71f01ac1298365025e26da9c6d38514e54e2e39e8bbea713119c7d85387824e0dea9c2ca630b0e29a29b1d363160d4e0e1b58b2ea4630e6c1cc8018a37f2e7c8df9175186e48c29c0c34105164dfe0968018a6fb2d940e58b2e8f571eac3b6537ba18614029afc12f26be2cfa9bcd3730d294dde0e390c2a6eb15ec2bc812708b601c29b9c58308a615e29b8c12f167e094c19d85812186489c0ac847f0b854dbe8618f7489bb005c26e52278b36489a9b6cff50a4d3b1e00d90231d8d4dae2cc84fa963b1afc58e5369803a04bc59f80d726be16840e59204a6cf44249b0536584a6430a9b1c45f01154c7e22f801aa06701bc8194545a63e15042a24d4d8c6a18dc0448d4ca6c34d54293535f8b0211fc1b3935d86760cfc9adc281046d4d664e889911296057c563535784ba0dea9aac6350c6e010a9a9c01b025a16029a8c35b145d4c6698c81faa69f0e1473d534d959a4b6c52e534b94f6130c53153498bc2187c91653478cea28329a2c367136d4d0e3a586b5267d4d0650381db14714cfe5648f3714594cf64178fdea67707141675317a40a094498b5339898629ca99bca070d0229f299aca4d140a29b46888a36a63309fc98c4b5586d62d52999c13123163dac0358f66a6631a0450b532fa36a480455591b51ab54cb625a870ea65717642ee801aa65329cc50b868715714c9e51f858714714c96539867f15714bfe97f8aaaa64729bc3438a12a4832b1c55589f7145a34749208d90a6430c84172531f94c6152c53d531d86fe295a8d7d1af14dd4c6e5168a8115562e5c4fb531984f2098a98bc36706714c466519310a62b0e2c52345458a8a29a28d7ca81157a2a448d7931389a6305a988c2b51489341e5228a910e1627da2bbc5771a0d4c3e1c58a44a61b0a8c985c681140145c6561930922e11aae39e86b50d56356a984c38b14854c1e39e835b1ab54c160c789f4a60708d41a053018802481297fc58715014bf609685dd0af94bee53f8abd2506269a94ed29d148d4be600292f794ae4bd63408a029b33))) (q (q (ReplayFast.packedGroup 6 0x27cc5148a0f1e820a94579837d105e0602971c2ed14ae1cfc52092e305564c7418c89f314522cf441d8180aac340e4ab095658cd24012ab0c66d0aca1cfc9408669128e26344e68a8f13ea1b041a5874d11ea23bc417883b173e31cc52195610f162b0c95d8ce1246e558c5158ba5296d558e1a582a52a8d558639c8c53062e4b92639c2ab05ee31caaafc7371e0b0c5c18a8f04aabb159439b55438ab61cc2aa0ca030d0e2932a99c3852a8d34ae7218d2b065552f653e8a2112ce281aa3cd4bd1d7521de5578a5f13f60d1415282ed031e36ac064837f057e292461d8317109e21dc50b466d8cda4652750c04d068e3a828cacab90cd22b02336c66d232a0c5418c94792a2b19a4971547994b22aa4a3c89f514864f2e47d87b5204d465633693cb22ba483447c88a711ea21fc5538a7d0e6e14a44f9818f0c26130c53591ad19b62a348ca8c96a797554c33687370a5249a42c3866914b251e44fa873f0d820d2c0c788f9114e184c2618a6d19b646b45478753232b15ec05e903321560b327b0c581206611fc8558f610b85447633f89e88cdb19b46da911d232a27cc52b8aa72a6628a28cac6691b6944765278a7d14f628848ca873f16020c5c47d928f2a2a27aa336c66d1b6b296453f9541155119b6aa18cdb1b1619b45538a551dda4f7451389f106961b04180911c8cdb19b452b8a292a6627ca336c5871b6a23d433693ca9b6b21fc81289511b69550eaa18aa714f63bb49ee8a8b144e134c74d8b00aa875574aa18a58aabb5574392873f149e28740b689e6aabb362caae9081054a41a2aaec58725aa23d43ea84d32a4e288aaadc2ab10d227929b6c55d1d8e05d40bc936d0b01556633494fcaaaf1e443995555954e554e3348aa8aaa319a455c552585da4b74a92554f92a227f2aa6c55d1d2a1482aa5c7d502bd552641d8796aa8f0c040648e659cca057aaa2c2ab10b220e44d5554394fe550651582a502da27d2a98c2a52a6154fe269953d913e54de6ef8900a91f54dc55c51adaa760b3416791ad291d37962bd811b17b6161c9938a87251e0aac7ea834b1bc954ee05b814901b954d618a87370aba54d2a9cca191bf62802a9bc66d14e52d163938b45059954d6166815701ba007c88480fb12f610bc5b68285011e0eb2a94d529159e27f45199533854a05b2a94d1992a660a94a939528aa67288ca8d8a30aa6305b44fe552f92a2279aa96cc7712a154ae0648cfeaa532a548bb8f2d13f5549e96a88f50faa134c78e552594b22b045618aa9257627d49e6827310d1548e52b866f140554865288a4f14aa547e4f385c91e5954765428a8714ee546e2e49044aa331e1c61e551794a229dc5458dab13d954563da8078aa2728ac514866d143d1a7e3c38b170eba1a7c2be5511951a52fe3408a08a31b28a43598a2ca0cb416c5144ee98f060e94144837d297e1c048329127231a3ba400b8f871b5623b29f0d3e109a1543e00f94a30b0154362d38b2f1e36097c3af550b829615eaa84c7b52549541e07d8f9eaa0b3a44a088f1aaa07293c510928f13d63384a80c34510dd53fe53a8687143153f652b8a29157629f455389f3070a36aaa7dca7f14562aa44fa92bb1b5553e65198a75150e2ac44fe83e929ef130c064818f182920665278a2114f627ac40c8ce0a9eb001452c54f38d022862a78c681141951ce3c6859d19561d7478d848128e553be553866f1419492e55d915f14821d0c15581db19a30bd466851d1a3a2492aa5fc7830efe403c1d294bea9db005c45454eb8af615e47fa91f6a9cf268c2bc8ff50c82149c88480429e0b4204a738f05157553a6210841d08ce4262a73c66925e15396334917ca9c70a140fe54e18dd22b3aa6fc6e9157551bea3789faa9bb123436e54db83960b3aa6cc087011602243d8540f835e069ca07533ba75e035c99d90c2a9af1e0c3bf91d520195356a418784a5c74b8c52b5401808e022ca0054d3a46e1b8456454d1a7c20f74893909917f1533e2cc856109f553365068efd147d532e08280baa9934a1c4af54c787d229d2a62c67314e9530e2cd8578a8b7005ca2d54c18cd22aeaa5fc7010fc952f661f8d10a977155ca5954b9900e2012a59d4b30a4152de18a864125c23e7c31f9286a453495c3799228a96b007c07f5255a4aa293aa59c51f1fea4262835d06b146552c654086f3150d3dce7f88019002e006c7b954af8b4630f2a56c77f295a1e0aa08c6d1282152b684e900ca13315e484c8580a957071c131494d854a25343da8728a77b0ac49de5461a8c24a2c3ea503d8b0e40f24c5c2ab0e7e0d2c4dd837f1315518647e913128c21e12a54cddb1525529e8c58580a94b319c51647ff85321ffaa51c4af08cd528655e8a451a22284aa4fc06d08cd5276555818f13ed526e0e49218a933168ca1c54978b3a1e2461e54958cfa295aa49cd330ec5475604791d4a9230e8c3c253e1811e007c22f81310b011ffe9f083bf0ffe289aa47c25d104b052c038426787720eec133815d1049523651f8a39143630cc4f2548b86fe181aa44cb2f0eb6071495854878d16284aa42ca5914b61ad46d25483811e0234386548184c20b4270ec37d1c39496692c8580a44722ec5f291b528fe488a84ec4b3213951fe2c192dd25fe15e435a947c9a2702e4689858108fe15eaa3ec4531b49487e210922ca42f) (ReplayFast.packedGroup 6 0x2812062d44d01891bce6da86f314aa54cc4f846f3aa62161c96b88f511de23ec43f8b9f0f6a490437993ab25b654baabac223190d54c65198acf14c254c455840c5818e336c8c080c7018a336c6da9577291640941a5932f054a23d4aba882f2ae555de3198180aaeb4094152816d1b6d55ce0d689f0818b2a1452781810e6e27ac53f8529018955c63198a90aadf07249584c9589b63252650c5c9194155b633a8a06aad733ec63b8f008e7327c439c89f6a4ef24045f286332401103e93b8473081d2cde06482f1166d55a63798c712ac7240468755298cea285a824cf0113f93bee5818a3e9ab72a3c5dac67514111ce62e48dfe818f0604063873914be2b0454a8d5b20922b3ca708ce1120620ec77d8a49062a2ed439b4efb98e627ea6adc73915822a1452f80c714620a941a289fb035a20ac5cf8d5b25b22b3a6adc78b0e622ed62b291808e73031c5da8739062a2ff439b8c8da35a323239cc181018e2ed48248bdb0e7229645278a51230e298451a863307161ba43b6890117ca2e0c45d8903116a25c44d8892b259e296c2c786b51ab631c434b835d055e0ab43e487c1104e2c8477d841518891ce60c080c7176a41243198738aa3719d450051e58aca2e9239cd5292ace1ce473f91e50dd2414239ccbdb290a48dc670905112061ce4915548594964ae41558e9aa0931e2c5fe9048976b06043228bb517b6546cab189e7149e461c5308a1d06b618cc2988a5914b6356c47a88f711de21fc45f849f17f619cc42e9484aac72ed40c08633069654a4ab3951f2ac639fc8f294d320a1558e1529563246e33844818901105e31c40d689f6aa970e2c177954aaa3f28cc7bd951f1459559e5618abd246e547aab1d2b915924fbc477552994fe2a1c54094b12a3f1ad48284bb5818e06047a0878b0efe1ccc39882890aca41241d283171769547631581470af941263c59048aa3729dc5288937137a25f45118a9713da4f361c29562a66b0bbc17b89e2a45328d44e589e6818f06040639229155e2a1454a852b14be559c52489fb18ff0dfc0c780eb05ee31cc41f883b189a214408b8ebb077e012450b828d18fd48a60638a5f14622a1482cca95155e27644cc895313f637961a282a509a614ac0c780c9060236ac0d68e7d07060e0441588331876000c453884f09260f0457c82971c71031e06392dd279a23d441d8a8f14b236d4ab38849948631cc4fa40c7a0b2383c42480c7149e295495e8a5114c229342e48f2e818f031c424879117fa37945d894cc9bcb060442480c70f222ff46f286332451212682c8849018e0c542b48736818f4164063948aa2fb19cc53740c7818e0602424d059291641648be88490ad22e94aa18bf711ea20ec339933490934164424948b8ce629328f1c673146d21268be8849030145f669e9059830245f4a45951b14aa4af4530956714a2172451a90590c66478aa8dd48b2ace06048be948b2a362f6c3c8873306324b9caa18385232e24045f28633259d48a62c38bdb17ee23bca8e8b9f055648a4525551b950e29dc5ed8a7b149e0e146368907114e17248ac866d13d60c540c791ad183e1832a45d17d17b6547c002879128fe3e94a4590412a36161ca94551f949e295495e8a5114c2547c50e55619e5a279aa8ec8f511de2e7c9148e7f0fa9379653d8a772a3a160c6f25533a7ba546e1a5893f130a271451395331561522e4f889ed13fa161ca8d547f94f629dc5438a2113d60e14911c2411c1631b28bed17d030218ccab3901b29ae51343978f99291545f68be8a4f257a295450e89e712a205b443f872511ea4b528bec18122fa559c063d5610c6645641a5873f24464cbc45188f511ee21fc41788bf28fe55a4513892312d2278c5118a2d1ef6063c64b86ab0442087c309860d018e172c627556986961cfc15281ad2a4e27c2ab3c315289955860c09159018a27aa774cee90efd03163198a21060229ec0c782a5069625e4499873f1502488c99786b50dc21aac110821f109e228c47b8fd313ae22fc062947f2abf313c309517d830219b48be87372036522c7cc8848aa87161ca66548b889e114478484b328f747543c2517d830219b48be872f109251368d68f619ec215ea971c08f29061e14957c17508fd21261a5884906fa1e146ed929f255e24d4381948aa55f4104997922311ea213c41781ad24714a7e1bf89e49bb718cca414849909241041a5873f0656046c6ed48498e7e211c42288491076213c47d923925aa4a7c2c39327255b31cc4f84ddba0821cfc2bd858325aa23d447d87b52472376ca8b466da51e28e44f582f70cd945f60c090498c66535a23fc57b0b0211fc782c63508cd19b653d8a77147227ac43483b5987e31ca0c0d1950cda060457990390e7e0ed44a18ab3139229f41a58abb29be491c96d905119c2160c2c8858f131e1ad4363890113464ab43e48845255e51ec2bd882704ca046c8244af38ab61484826878b20010ed6ab281810cda156c290904d0a0a17fc20e86690d8226ec4778b9f1086550c3c58ac3076a03ec46290510c8248da1dacac3257627344c6873f2736513476f8c230769060633692812ac22acc54681810aca45f20c0c4d31566295c39f866d03021e2c55d94df248e1db448187392abe290239cc2ab0fa9060652b834b0e7e2acc336873905da4b8c5fe83171e0a)) (q (ReplayFast.packedGroup 6 0x3a0434f91b928fe45642019237248646e41c29197120224243da89032312134c08785d31176043c43f84d323721f546ef8c0527ba0ac415989a9145a15e42e484530a1e403434e524389a627c44f185c91bf93a0639c869f19be100c0628d5b0f1a3a0418a86370af618d4a9d88d7059e02e40e48f9e8e7303146ad878d0d3e1ce4a748a608e731a7c66f80c51ab61e348dc934f2486465c48487b50e722a2c4f691fb27563aec1a18a091b6b07248bd47398d3e03146ad878d23724d3c92191971206043c41d936d12121ed48ac8cdf09a636d4a0182ab18e61ce44fa54038f1a28fc4f28ebb0b92280494c81c906320b2c6bbc7591aee3c6a6dad1b9248648dc6da524b944e278c50d80eb0525490e9218a9699bf100c66f924b0af615e4a9d9403062a4b8416781bd29eb0f743215403aa9a53aa925ccdf0806492c18a857b0af254ec1ee8643034a0b3a925c0c51ab61e348ac869f2372492c91b94e919c2240c41d936d280629044f98c731519500e67089031776043c2699402a9d3456452a8a51230e279c51a8a5b0b9235247ee54038cd245d49f0d2a914854eae5458a3b13da0bdc22a536d94ee27ac6398a38a4972a5c530924393fa39fc52582ab23b73c646394cdf88060314921857b0af230a48ed806b205604c42908527011e157466f52438d3e03146ad878d080646e497c8e81246e36d418b857b0af230a48ed806b205604c40ba82e4a3b725343b1814b06e536d6740904110ee51fc9a791da929b120436c4403929a356c06287570eb62cbc2d3878d1b6a072c32b863522f60b2c1688403009e1cbca9d858108f632a4255844e9b6b25346ad80c50eb6160c3c6869f1b6a54d49218a5914ae19bc501867f174a15745265243a2e648dc9a78ce112121ed4940924b16964db42a19242a4972acc55489f50cfe3aec536924b14214db65a592ad99c224243da8907114e490c0c78ebb0c26130c3348a0f14d6492e2ae8ba49b6b1d6c2d485830f1a45cc7539039246e45646da4ea7862a0b3461480dc9b6b2ef46708907114e240c41d8db5255a28fa6dac5c90c1a063c96c494d929a356c0628757165e160c3c6869f1d4e492c0e38db4a22b157429091150a3d3a9e8dc91591d0248dc9b6952122b23a049b692e728fd3a065438ee914c125360628d5b0f1a1a7c97c869f018a356c3c694fd1d02160c18b87370a5225342ae94f91e6248dc1c28ea6929b25348dc947f1dd248dc973936d9446289c4f193ab0b922ce2973c2a5070a476e6708e1723f53ba654b8957133a27744fe8a331bca2ac2740c69f1ab603143ab8b2f0b061e348dc8ee91d02492c0e3831b19b6476a925c6570c6a2f2c2ae85210a3e1084a974ee9818a169c2c18d5b0f1a1a7c8dc8e811dd2148428f94e929653ba634f91b9018a356c3c68e811dd253f26adc69f018a492c6ad8bfd0e660c5c6da5259870a215a925c59d28e632ac3ae82612a160dca6adc0c51ab630f2806c2211ded39664fe8dab1465356e34f91b9018a160c2d48b2f1ab63a44a828bed04ba195c31a8731179615747404d5b818a2cbc2d385830d3e40345d88e5922b245c46ad9080a337492c5074d5ba336534c6ad84d329823384481887f280613aa806c58320194186a7f8abaa01b1a7c8dc94fd1d021cc4774c5290aba53e47748f318cfe2932774d2370d3e4d3c753cce112121ed433491889d0341048ac887728fe4d3c8fd84d310b21f4c480887d232e13ac4fe80c9146525365278a5514a2461c5308a1d13ce172466148ffa9de2aa243bca4f14aa29448c38a6113ce28d42e48f308d3f03143c387330d3e41f418a94d68d3f031458b87870f060a2474083a510ee3ba4380859d1956005c7b5869e90ef03143c38783162e3a041d28b530e6643a418b873110ee0df4a4b900d0ad212a422583df24b23a44a8c83430b0647ec4a68a4f14aa461c50e89e7186623fc6c8494d8f0e1cc4294873305da1e0c1be8ea7129a289c4f189ff1d764184428494d89a60a9478589f713c21d144a65259962e12bc2bc85a927c13a9e58b87870f064034257837d14f628844f58a8100f21d1442788451d4e4772740c0c50f0e2c5c3c182891d020e9c0ba869f24161a9c92c52d993ea490e33489f2a3c3478451c51fbaa2e288a8f0ca7b14ee28844f5901380f230fc6c14e81818a1e1ca6b4d4b948228043438a36830328e450d8a3f1d022792063cd4b14ed03160c080c7018a156c57987370a420bb40709013062a0c6431992e7246e47ec6708903107637eca9c86751485404e0638181018a156c2909013205b03ec9aa5013818e03142ad852101c2060439b8af30c660bb48098a5f158228c4567924313f62924a8092d8a0274104809902d143a28d452d86b51c5d40b691b8ce12a3e414448195492455404e5438a3314c227f48f0902c9b6b53d4379c00523f1031606280c703021bcc7cc8db50e5e148428f901b2966426472984210c6632a25c8cbf704e62e426dac6f3018e1cc42ae8877018a0c64920952490ef1dfca56878320261c0c9b646f3818a031ca9888770de61cbca594877950a21dc51846f39b6a060406282ed0c661bca6dac0c7030218cca5646f3a89a36d43798a4f14f627ac540834b070a54ce0c78856aa63031c0c0855d0a42147c21086332a5f344c9aa544daa622a1a920c6730cea) (ReplayFast.packedGroup 6 0x4a7e52d8a55236a297c95e86b51d921d2a82cc66915193ba62bf8c291ed5366e7c38c210c0d275e4fe8ca71495221600b801b2a0d21de921888514aa293c2e289d714be461c4f38cc30b06366c43b91f91b320c5c77487e5075a12b42bf8f25802a0b92774c17d02f60b9243bccd310ed366e52a8a4f0b8a279c5288787184228d47d291f8910b490ca7f8885056e3ba43748d9a9693005c00d801911a5221692189d729fe0a942e282b720b21e1c7928e910686221454591fb13da063c1bf8301035a28ec61d8fa5109e4a82442c4d31e4a1e1c8ac82a516923e949538301035a2214013882b1066160c00193ef114e1d7472292950d9637945554b49a2b20a9439982ed004e542c4f889a112c24a7c4f28b490e8a18cc6834f258f0e0adca8c91fb06fe28ec7d2951098431c2c6108f24aa3319a44c48aa7128627246f289f2aa2f0c044f2550b868a1c2c4d68a3f12da3792a7fc2b729fe2a1c3a1947ea9ff275ca7f8a84aa0f00644764df385de306c15f81b11be553fe3c382b718fa3e94ab652a58ad21cd2628c345140e4a946288954a3c32a54a9f8ace9c7720ac001931298fb4a3c8f049d793ae2944527874729fd275e71d85c518fa275a719c487099531f63348e3293af0d2c3a3932f150223d447c88fb0dc220bc45387b50d56088410f8979126629ec8ac89eb0602063c63e89d7189e1842a7fd2bd14aa1714ab04e3b8e7e0a943a382b71c764a4ca938a8a9c770d2c39f82a509a61f4c71d882b2ae553e63398a70a487490ca7c859d018a29741528a931506134c55f94ff156e541c56286cb16362b346ef86e912023382a83ca5d157e1d1437094970faa2b344818ce0a9ff03143228ad8a9f71f043e28b21101a030c15f82c305fe06eaa7cc0c51596031452e8a8315260d1439f84d3054a1f4c41581ad13f153be065858909d537f63748dfca487031452e82b7248543ae29590eaa9d30d6caa347c38df21f0aa73c76525f10d561a98354a9a71d0caa24b3785462cda94dc01d2a0d494e2d19252a39b17b48e651178746445a907c63f241d452616b80ef01da4522745c3011d15251639d89448fff1c9c94d431186221ffa1aac73f06a91a963528070a0bf04bc82f51f19b7647c2727c3011c9d50060209400a547456495152cf9b764b3a91dcdbb2475428e17c90a2a8e7158471f4f2f8a7e3cba101c41704053f962958fe48e731d0c39c54058b461e928e2c08d2389494e92993aaa28f006c8a350638a52418a85dc06f21752fbe2c48bee9f0714ac7c14007856e001a98bc06f262d4bae27c92ea972f150c5cb509b8bd6426a7e9c2a51fa5332629b8cc88f2f0a8c3cb4ee186063b82735c1f71cd54c4e2969312a8071964a695261854a49829d9c55324d9480e9018b3ea417482c4d1481b8e7e206a9a7c323269d2bce2eb8af2a757168c27d446b88d64eca29cc72b0a71469e25891a6878f11ac1e351998eca4662030c26100c138ee15285870e7e38ea973c0cb0b123d12956c09901360f02921c0c5129e26544ea8a83155a2a4c51790559bca27e27f2c0cb0b1239f26adcfc303d20e8c8784d498b96061c30648198cea285237ec67115811a7e1c686fd0ee5100e2e48d4685430e943d8420b8156089a0a8ce9b25a90316062840302a23524105907d0c660a84a5985290e5e3f94a758583165e1d6c956869f149e279c526881914ad1a7e062869f0806054410586331a9241f415094b30e5e3f94a758b2f0eb64ab42c18d5b0a524d3c9219054a55b2aa493794eea48753ac2c194b30e5e14a49218a6d156627d440cc3e90986063c40c52438dd24ab282aca7f14f627ac9a586e9031e184c6308ce09fcb41f4a5b948929cd20667f28c1485431574290873721323e6423d837708a1082e062840302a2352434f820b0c6653f479882a1018a100c0a894fb018a100c0a8869f1a92082c150863329fa1ba440c867f200b4b245348a1f1b5627a2750ca69143e09044f442a18d3e031420181511a92082c31994b329fa14a45438a61156253e472c858329ce39ea105c1510aba148439b8731213211ec31983771ca643a418d8e95041608242bd8b2f0eb61d5c356826282a31e342ce947319561d746928b0b02960544398857d0c56159423082a09a93100c75086331ab61a7c8ac9005201a296452a8a51230e279c51a86e90b923524843500da2b21d0c9a78f9b232e29fc54791751486240c269810f2551401606284030c6641f418a94b7291215ec2bc953b08ba3c6c1664f9b977a1ba4670890310764b64639926a9d43100c319869f2ab229644a3898d139a29fc5548a8f1d0328ac6eccde513e9366e3a192e69ab71a7c2018ac30c66530266fc18f13ba255c5308e7b149631cc17b80eb107220fc41d8ba7189a21446ee811702760eec75d8ea0999b40145594bfb951a19fc5324739870a33846ec91dc87ab15e41ea86570da23e6a10ec21d1b35100e2018cdf0e7215ec2bc8ba101724d525d0c52120aa149a39cccdf080603146ad878d0d3e46e48ac87391d02490c8068a59149e2954528918713ce296c50e85c91fba063c0648301199a240c4838a4d10fe1fbc08788a717f60464287861107be01245d05243862a1cdc2bd85792a7611ec16782cd0392194c78d94051f2d403674080c51ab61e34806838523f540366ad80c50f1a)))) (q (q (q (ReplayFast.packedGroup 6 0x4346fe8a5d07aa28bc5498acd22ca2afc54184d30e862b4c1c2889f1202240c087850f155a0a4c48388a71f0224243da887f0fb22b2c10d87932a09086e20a88451506134c4ca89d5129e2adc6ee885905660ac4590879f0f821fec1a380af065a08f410d83bd030e3bda5a2c1c90c6e34421eac10d1bfa28bc5418b4515962afc66f8f9b103254140e4831329124ac478d875907aa32f43bd90ee87ab195c1fe83d49f37297452382ab1526134c3198f61958a38ee3a291db13f1344610b821304f207f266fc10d15b133460c782f718e624540124c87a1de0b941a7863f29912d166fe810d150629745698a93155a28bc55f87470e7e1f642c38bf70b8a23d447c887f2952229c7f18c97055602f45238669156e2d141ef8313190e285433d8a70990f2b4c556831313f215ac027818f08a212e43094b45968a536c1bc814b1ec1054630383f11f0d043606285c51bfa04345548a7f151e296451584d302a236645618d230e86227c4818901021e0a4c0708bf928be290a0a8ca7f155228ac52c80c50b8a17bc2f88ff102a20e8c8778eb314220a1c14c87810f0e2b041a5932f11f61ed448889f482a32a3c269852b14860fc44fa410d818a17146fe810d14a228748c38a4f14aa05446438d9914c2348c3748bf901c20a4c08789030cd21dac52b86332371321e52a8a4f0a5603142e285ef0be21f941d190ef1d662fe414380e10f02144c3c3888b14be4af45f294cd259d05465288a4f14aa14ac8c380c50b8a28d40a88a610dd20e2c3b98903021e329c4f34151946a461c52880c50b8a321c501868114ae054495e87872a09054652a8a4f0a560542643ca5514a2293c295918706321ccc3c392bd02a332e44f3410d818a37f471d81511b32348c0868c8714462fe433a8bfd141233443c84c87818a05446cc8d23190e00147598bf903f600745ad4c8782a203146cc8d230b8a0c5c6438bf901c2337c558889f1206043c39b85291c8d337e07084d30b8a14ac289810f1206227c3ec8acf19a305ec6cc9023095a2ec4a4480150afd321e6cc8d23062e17145198a2727ae240c0878def0525315e481810f052504366fe8e3b02a203142e2810d14462a5c51d87432732240c41d8d1114123e6c5de410d9bfa38ec0a880c50b8a315c0868ab1147e2834858874305563342086cc571bfa031471d815109a64d3c2e2852b19be18cc8dc91ff28064e6410189031202241c484883b021e22ec45387b529420a4c722850f252a3e0c0868415190e264c8a49190990f0acc158879f164221cc7c0939d190d337e62b8dfd1c760544334919a98af37f40628e3b02a2315c7cd8cdf201a2ac27cdc319018a36640e4863703fa083c7b682ca99bf37f471d815129ca14ac26984351f3627f466f8aba98af134c2e28a3320821d0c6f093d682a3031462b8150aa3f0e8c8774c578b8a1e1c62b95212a3d5496534867f154d54863c38bfcaa3f17142f785f10f0e315ca5c95098cea27fa62bcc571446541482c4c5798ae289c5d8934698af315ca828bb12a1154664f983f11481542629584d324d60fc49534c578a56134c50d89e307e3329c62b8c7282a303142f885ef0b8a0fc40a88a3120120e8c877952882a303142e285ef0be20fc40a88a2321f60e8c8778bb482a303142f885ef0b8a05443ec93eb074643bc9a354cd8c6652da997c34b13762fdc99786c10c6645723ecc52b0b0e134c39f8bf711ea23e443f810f0faa229c6028fe3192e39145b382b305623e043068b21031e1f64066415189a61cfc49189a9144e191c1a585870a5609943a7815111ea23e415982b1021e229c2878d491ded52e67d2831723eb1dec80b92c687e30fc45188a49155e2a5429589fb18fe46521f8d1f52a860fc451d8efd14110fc6a66852b07e252e28fad1f5151628eca1988fb0f6a409c4f651f58e7e134c8fa8ba50a520fc451f9327297327945fb9243831e3b221f8c4d30e7e0aac82a87d313e223bc1f851f5944e41042c38150a0ab0aaca5c8ca69c7703142e28dfd144238ec6cc8a87113e240c691866914fa415418a8eb317f218dc8f0c1fb03920f9a82ac83b26d938ee71d8a850f0e54146c55045850e1e0271dc0c50be217bc442866914fa18cc1a5873f14f6480433688fb074643bca844dfda48613545418a5d1c762a4c55f85db159a134c2e28dfc9c7713545418a9314ba34ae55689d5129e265482a48778b3a1e34365875c89ab490c43b85db0b8a135453f8a8f14b254fc56144d5a48621dc2ed85c509aa29846958013291534ae52f919921021ba43b5890117ca4c1c3bac63314b5135692188770bb6171426a878d0b3a1d841a182a50eea004c8228d2b0e8629d471d950aa08b0a9454b89ed0dd206b45f187708eeb2a1c3a183850dd21dd4481890910761ed45778a071f4a4db226ad24310ee176c2e284d49a57134c6958dfd23e934ae15284d30ace10446fe8a7489ab0a942ff8d2b23c226f454b893712fa2a543a19045070a0d142c78591113e240c480882f0faa2f9442284d709aa1394721832905861f140cc879ea3c3134c15291e106a21cfc3e9882b2a7a542e0d689fcaa0f06b44f94d2b854a26e44998a87150a0d143a19045070a411c44f847712022f944228d2aa9ff28443468a6c90ef21dc5478a5914fe27344a38aa9131a3762950d00b13e9) (ReplayFast.packedGroup 6 0x27da239c10f0f9e01f4395810d123a11cc5138a330526038433a89ff24960c5c7d28bc905ca1e440f681e90c6a0e6c83188d088e722d408787cf09a601f4395810d0cea19cc49f8b05141a11cc20a865d0faa07541518a3f17924564420493f8ce619d43e7891d021e1fbc43f84d300fa1914295893f143217242878415254e0324180818f1e023b6408c85850f7d24fe3e7852b0ce619d448e88b5021e1fbc43f807d0c8a1cac08690f71fda24fc93280c90602063c7808b971db204642c280e10f7e10545b3865d0b924532932c9fd13ca0a4c18b80e105ca18d431b839907362334831d203025e16a406f80ba927f134c087852b1c8a0a8c177893f13ba4d044fe493f821e20ec2e48f390cb6143a239c72b021a261449f8b0510fe134c32289f125463c043ea8473054e0aa46f447bf809a1efc1f74fed8f2227ec7f68fa524c9247608787cf00fa1cac0868e91123a26a44b48a270cea19cc4ff89e32682286c1ce831705ca1cdc9aa906326e14d060c7852b021e20ec3f784d3266a03ac5d18515093a045c2e5865b009a0b6c3dc83870f992476395810d00fa3a443f787cf123a2abc2958675142e391e55789fb01920c045cb945101c20e74604491d8e56043403e882f10fe1f3c1ad8e47160a4adc57f88f7117e27c478081ad0b0618d431b8633123a3ec49d38aaaa56f1ad43198aaa9c8f1cac086887f0a5625442c3867513c23a44087887f09a64adca46839d062e0b9407093551c8e17149b852b7854618cc3ea873d13ed453652581d5179143de2c38951265e27f26b2c5f107421e0a3e7c07d14fe359437087ce9acb1cac086807d1aca43dc8ac872b021a29ec53f8a870cea281c8a689090f6a241c45385c9144225e449989eb24ef0c040c786110e3e0f041df835706b20e3ca09514d8b923f74a168a80a293281c17f8a3926820a8c79c50f7950e29ec5108a8506b630ac39d92769acb29ec5108979137224cc7488a851aca43dc2e385cb22b227ac180818f10a61c7c794858d0b16276a429c35b0782213c4298be5119624843018720a1ef3a44542835b14f645644f58301031e452447c88fb114e1ed487b8610a2934c1c3e744c18982162c3058ceb124135966b28a849d231e1c62cce9117775044865407da77a316403e872b021a4a045dd8abb15662a9c8af94df28762a348a489031fba421c3b98ab514820df418b8d6b229a3f0c31f82e505c62cbc22e88a9256e52128a4ca8d17de14ac26989c91312250c559883b021e0a4c28780e1082e10548a48a41062e0b941be89f30ee60c040c78f2d0ba624242c294c593b61ed41df54c18b12062c3064bbb97764a0462c8669175619fc5548ac30b921cac08694c512063f7455e89f51e5a37e4075858301c2530452154c583fe14ac4e6898d128e49a44fa54c1862e2f2431f82e5050a07a4022839b240537e62958b971bf2391aa42c1ed24054526151838b05de4522a16d0870ee628e41be83171ad6453431f82e51f862cbc22e8fb10085316603e8c59156629f45468aa7145250b4a1dc675141d50b63c38fa5148230844f94c59a01a01f4aa98c59177549a643f87ef105e3a2a62cd2690cd22eac3c38fa5148627d4610d00b1842171462c53838eba4e0c3af407d80fa4ef6514900d8cd228aa03ec07d201a4652997cf370f3a30aa03ec07d232945761d0935280fb1cac0869281265e2a34553915d09a614ac1ad939d131e2ad4490873d134e23d403e8752a73b46648cd407d956a1cf498388f711f222fc4538d4900f9466e823935328b630c68cd812f18614d4e09693032625411e1cf91a10742006ca76407d821e2acc4e489431f361f5403e85c7054e411a997d2810cd24b741ad86c10eaa407e47a887f203d4c4e04685f128da4a262319352a33718fca1d51998bde24d42308701160e160481994dd066e1aba8c8c39f2859411e2878ec51ded4036aaa91730e764a042c3900d1566457ca6f8cf11e6d40362c38669151e45d479689f49f372ad44c786731e1b21746d24ee985de20ec08789df1f0a0b5c944850e9bc723d443f895113d9377639d82a32a95362e43f954e990f0a8c81d47fba6e6240210dc4d304350cb606285db0b8a0cb45288a59143a461c5278a612072321c8cc86e90ed6240c0879313149a1fec69ec3152ab91fee2e28a510dd21dac481810f07ab28d45d189e6865b03142ed832d07aa321c3fd8ac119bf18ccab34c878f1a54123fdc7fb018a171444f89031202043c5f28c87062a557469e8d8b2626337a6c5ca73069635743198a6e990f03142e287fb113e24045f2890310764db46438cdf952a0d2c6ae9570990f18cc269889f12022f9410d8a49245626ea3fdc0c50bb639fc3fd83152aba53123fdc7d90c6652121eac32d07aa321c3fd8ac0990f2acc06285db15861714360904687ab0cb41ea87fb8f1a16743b08f1b16b224c406285dd1dd10f5682c80c50bb60f543ecc73f0e862b3a1eacd8b09a603142ed85d90bba17141ea87d92aa2227c4808be51206043c18a9147069646cc643863f050a2db432080e1299231ec72347d9818a176ca6043d587aa086c93543d5959e2aec525834b0d820aac786432d818a176c51985dd0bb2191c1328a231456171451084d31352248c9eb890313c614c43a1810f0faa143c2e993bc84371d0c1558de2821b)) (q (ReplayFast.packedGroup 6 0x1cac086802700d218cc18a839d1fb62fe431a863726aa4a1c09793171daa0d02237c73d0ea511ae269858719710ae69af812f1b664d7416380ba84d30d9c7ce82cd03960786a9d935c80d318cc395810d004e01f43c88bfd176245c4788956d0f222ec40f08a3f0716264c03441e189a645643c891670b924c444818901021e2f94399831922e2078465392a683c329249158ebe80d32c1455890b113e201a48cb409f987e0b6a03ed50506d23a44319807d013e1d5c2d48b2f26fa26dc0978081181608a407ad22f0cad027e1b48b6517da1b44369812720de302c77c823116820eba03ec63306d20c5431b82cb26fa2fb40938ef8804f1cac086807d004e29dc5458a23013e3a4454a80f514760a8c78e40f59d222a541ce80f515222a2c6f1930681eb30c449a935321f5027e0138a7714462a2c54b809f25262a546f18f36813f009c54b807d14ee288c547897d137a24dc395810d064611cc04f838b05460bbc3198a910e8230dc4818901121220bc41d8e4b117600c43da89391f0a09140f081df0f3e208c3e2822508dd027e013807d0e5604345478473152e288c5459159013e18cc54880f505220e3461b89090f6a27b41808eac81eb29dc51d82690b9a173c4be89bd0fa21f9c15c887f0fde1bec07a8b9713d90ae64818c3706fa1c645da42699a8e241c453860d031e27b204fd159152e2a2c5478a7712fa26f449b872b021a160c2c285890c662a443a0809f04d2173c2e686030c0a276c15c8af9071a30dc482890911961ed4390876907790ae62c185c5167e1814301887f12fa26f449b885b1c7208ec1ab86b926ea1c8401188c7119e065445d87b51d1236941e087d508d60ae427642699516456413444758ce62992134cd4712121ed448388a712fa24dc93b89ec813f16242c288c91206351c61b85cf0b9a180c1c68af913b638e435c8720804f01f4395810d0f9e009c515809f1d222b0496e835b0c662af480f8268878b30c449a93531fe1027e395810d1586027c0eec633246d027e5618aa9013e2b0496e932e813f2b0c04f85c917de14ac4e6898d128e134ca06838b05460bbc4818905120e242443f882f1076043c46588a70f6a277c7c282d70a1e3e0c12280ed0f8a11d40ee82910f3e14241e28d2088eb27344a387c50a1e26346e98c4f0826124c305879f0a120edc0ce409f8b922fbc29589cd131a251c2698645148618cc55e87411fba240c4828907121221fc08788cb114e1ed41498f8301c212fc23a89db013e09941c684c11a421bec5d48e1716ce0a9c6f444c18b06142417684c105ce0b941cd863524060112284c58307720efc1a186090a121d8a260c2ed05fe0b9c0f48a1088eb03a44fa409f8a56134c28789cd131a1f4423a88651a422ea404f44bfa60a124a23ac52b09a6143c5f789cd131a251c6e989db0fa21ae43f388650e423b3c26184ed013f2d9c20c402780fa009c04f86331079027e395810d00fa009c23987cf123e027c49f40c39c82408c2e08606813f1914370809f097e1bac37685870a561b7c1ad82ef181221fc41d810f0186027404c92ad07df3b2c30940c389a614ac72289df1fc60a8c1ad858705de39f406180291fca1f4442f83ef0b8a1e141be8f8503be0f84363868f04e624821f7c5870a563cbc5b383ef08ea130204fc6e10e56043425f85870a56134c604887f12a21bec04f809d01321c44794409f9812043c722887f0dd61bb436f809f0a26171411f948c813f0d6c44681871a9205a445188ab17ca1ed404f8920981323d43888920927f1b843198ac6923f1f3c395810d00fa009c23986e929c228cc6c588f5123d11ce74886332805009e239890311ea01f40138a270e560434582893f15623a4455792b715fd24fe395810d160a1db41c58a3f06fa4d1c38cc31705c607b41728fc3002a18cc0b0c34104a608da013c0272a121cac086807d02c23a44013847311ea1f3ca94835b0b0e1d3c392816d254d0586239890300fa1c640b0491f959e0d6c2c382690c662b2248ec35b1c291c6601384730e321f3a408c359189d1c6629588a510a219d450c891f12ca27842e49276804f009c3e7847311ea01f4395810d0e323a4451885870c6648723ddc38705220efa38cc02708e6240c03e81619466100c25f40278ce61f3c23988f5114a214403e872b021a0584748852b0f760a8c177850d004e25844d089fb06b6161c4908fe51a921c6438d86c70d8a182c1dc8b230b8e0e1c57c47bb9d2214ac40887bb110e1fd4723858702da1c9460647bb90223a440ff86450f7617144a88f011492160c1ce83171fb62cfc7e186350089204674889fb260e24723ddc52b0f7627ec2c389210e32182a0b0c4731206229442887cf00fa1cac086893f0a1a063c18080c903fe14ac269881110fa221c00187f51c8a124c5cb81610232038404b804d0f721f3414883bf06fa0e346048a4a8a1b063c18080c90a56134c07580251bf21fac58c80030a1a1452408cf010b0607fc32287bb0b8a172459f86370c6a235a3ddcf010b0a3b64269852b29de30140c78301019237e46f6803b01ca204408c87bf0f76339c5b348118fda1fac61d800316ce0fbc6f48861054e371402e47bb809a1efc3dc87bb001a10544088b230cba0d5c01981e28a1b196c2868fbe9fdb2b3c8bb9086927f27f4201891d8c66) (ReplayFast.packedGroup 6 0x364c8a44cef825e30242f485ed110a28844f58cef0e6228e46b5838b1f62364423383430da21d8a70bc6370c6a01f420380230a52157446d8ded0b4e16a45978bcb21962fb404082510cad37b60978b3f1f6217a428d8467017601b406f4de98b522cbc5e58bed1bc7071c32b4cef825e0c5c07d897b01760e641cd80df0b52480a46dc8d511b6235c462808b0112021c46688d31d8e063c26185c518c318446308d4697c718dc31a807d080e008c6dc812f181217a42f6801717c6364c6774dc581923d7a6c9c12f01f60e6405d833b1b17055406f4be38046101c31a86371b7204bc60485e90bda005c2e2807d0e6e1cc417683171ad63ec47b78be29ad72cbc3ad822901012f8e0978fb10ec632a41a1836d0cae037c0d580bb01c22f8c5198ab1149627f460d8d2198ba2e5a5f1c71112061fbc5f18ce7054628ac5138a2d13c60e2ca994ce7943628fc5cb89e497c734845f147118e22339c9844d21907642ba673c7111a8e4c3a5f1ca1b148a290c4f28d4717c6335a604c51f0a42344c255858097df147c29083d90b133a542c044078046101c32086330c7e181497993c3025e1bac5f885ed176a005c624823301020d9c1b2845d0b121aba203c633250218cc01184070e8e55542c3863f0c824bcc9e1812f17e22ed48b98bef19fa363c59f4bef825e2fc42e285ed16a2005c1a1823301012ed61cc839b228d2ea628f8ff50af12d463a3873b19e64e6a5a0c27d04292cd6130837a899f2e7c9cd44078c66008c203917913ae2cd409784cf17e20cfc9e08cfc966b190431f889d118a19bc45444078c66465420389d7a8464e0a203c02313ae18fc32084070aba36e409784cf010233f419d82330bda0eba267c75b219611747d84407804618cc320863f00a2101c5a0872f1b7204bc5f884cf014a2cd4291851f010205ec11990229683190431f89d7168204bc5f884cf166a020467e833b11e6093c2f6914304192cd63ad90cb0eb22cd25a0c045011243c24ebc3170c7e19044e7897b025e03ec1cd8bf118b60b9a4e7c043008a0b9a49fc31b0e65247e004874e919f364c7e244e989a62e8c44987f521d501a6a948ac0804f1ba4615402380d22ef4034872b021a009c03e863315222a5439e8a8b25262a3c35a8af511ee23e44f69159117e229c0c78da50c1a114c2e286370b0218d40978022881b2a3c319905883c321fc3ea84e9055e0ab4206406983c201a43aac46f0c132eac559446f8cd250ea219caa7157211bc55a41e18866009c395810d063218240f090d70eaa23261ce8fc28c1301a494041e1804e0c64304872b021a10cc46481e10eab1824034872b021a009c219876906861d54aa9872b021a009c304806908661da48cf83430eaa233c29584d30cd2251c4c689cd157a290c56092fb19321cf41f188f511f223ec81e810f114e1ed415782ad255235243cf89f50b8e1f4417b818f0f75233e33492828eab134c8cf8ab3154e290455c8ab50a56161c3aa873d134e23dc45f89f31b4a3e6c24d8cb891931cac086839d21de232411b8251271d2326395810d073a2fe400a8340918f55948bf476986d21e1c3af87611a662cbca868255010226da219c60900d2009c21995552502459c41e876910bf53cc55d4769a33e48dc2e4876b12022f9475f86fba6622ae2219c6fb0e5604340138369086600742d48b2f038226da219c0690df6009c395810d06d2435c3b486090e32008400e8b651a6626dc0e081a320de25347d1848b090e463c1d78091086655947cb84468ed31bec013872b021a0da418a81ae8df7182403480270e56043437d919f2aaa4a048b3883d10be45e42c3874b11de2e7c3b491fe90bf0c547cf895f07ce00547e2885b85920cfa41ec79117611da62e4939a8df71824034872b021a009c1b48c290c860f6c3b486fb025a049c4db8fc5039e3e8c037825f06fa2d943af8583266e1f9c41e83af11fe0244265885b12be02f464b887d173e47fc2e4871090b73e643979171089e490241ec0690c121da4395810d004e30a41b486fb024e3a9a3f3c52b0f9f53c455347698c121cac086802706d20c640f0d17b059a07140f04719a8762aca388d2370ee51bee9ae833f00de01ac7e293448ddb000c9f046eb825e33f430185808d4b1dac39d86a48217134c08546a59fda2922304c0690e560434013860918621a949ce91990dd64c4c3348ff08dd730c400c91a126a51a963c3907c8c1301a4395810d004e18fc32086052aaa1e449799281025e14ac5d894b722f218242c386a50dd633f419d8d991ae20eba375c12f06ce0b1c22e80bb1b661602352c4d3059e3e7405e845d192e160443e85c5173e000c9cd89d68c133f140e7825d010118161b48605282e35ac0228089010e010c4e74605965e2d9436686a48c0711741b345898dba53745a844738be251b2034c0690c6611cc2c486370c6a1cac086802700fa180c3028609057201bc8198fb1167e12b423346098c6e18d4395810d05963e7439b83650ad24d7c1fe8daf0cae121c7cb4605825e45ec18c873306ca4d7c2f785f10ef6005c1a0827704fe083a301c6370c6a010402285c10632084a2c4c63708e6009c0348633039216242e0c6370c6a227433a88c48b13072c395810d025e4d7c9ae85f10592532a249c06d09251306524846f1489124e03586da88e7))) (q (q (ReplayFast.packedGroup 6 0x1d3c39d8f651575407e800812d26e24c0c0435001811a023c9444f05804618cc096808f1d8e166c78285809d8f04b42bd4e53825a0e6c1299227275118ae036837a81471e342ce8cab27060db4865848716b218ac97e80a08047008c03e85eb018a028c2ae922d0a42108420e90010f0e406c0df9023073e4dc40218637203203fc2ae8c81009e394a748ca81150a4e2c51041bf811e2ca41d093532905028e463802300fa17ac0628637203e028c319802300fa17ac0628e9129d640cc76382370b8206fc6c780809d8f3a442f5839f1bff4dc42e040a3804601f42f580c5203e18dc74880af00a240fc051809103fa43c43979435095e12cc6ff40a38bd63b1c1cf8d410f063ff413e80a2a07f18dc047931325c5407e31b8e910bd60e749b893670c6a011a80bce41220d401ea478ac0a00b2d2462f868728b53fb605d8d8b1d4d2c964a5899113a22c927f2c943131227245924fe3891a1b6a021c0470086149a7ebc8c50ce6234a66bc2f119ad3e6e31f92f29f2f2d247b7c6731fe13d7e6678d9e9dab51ac5604ea7a7e20cfa72cc3dd07b637fa0dfc6370c6a008c0df804726c1180e30186ae90b70c5494d8fd7034a273c31a92e11f8a54ec42d4ded8b0e37b26a2cdb901fe35126ffd1f70b0137b6a968f369bcf27ec5cb8a309b4f032408c4bef86b621ba379c51f0a422fbc2108ed483030604531854313d1060629f854d13d502be28f85211fea162203ec07d0de602bc0c088ff1b4e298473d8ac314962864a3c89fc9b4f02bc379818100fa03142e284991206242441d87b51b4e548c3349444830302bc8ff80af009e1bcc011807d018a17a42e284991206241c484883b116a229c3da8da70302157466d82ed0c6647e41c294a128ca120c2058c450cea27848588cd98a86063c66c4483889e113424184ca9b4f2aa495d8a111d7627d20c0c407015f1bcc03e80c50b8a008c6d3855d174a410446d84991206242441787b509c202bc0c094fc815f01f437980231b4e15745d288db018a171466d82ed015d0606753818091b7298473d8a871cb22ac2057d0410932240c41780af09c3295453d89f1144e0d140d640af893224243da8907114e240442289030c6646e40c080af11b5060692a89eb144201e452740af905e4104057854313ce278c4fb83451bfe138415f40af815e530494a87ef000220ec820818f08e2184425e8de7070a09040c083bf12d23d5c4ed4de78fde00044b89277143902be3f78001107641044f389e312c227944fb8385068a34dc6e687971f02392c6ff80af0166077c6f34499a4f6126493187729b4f1bcc03e80c50b8a369ca92807d018a17143798ded0a52369c8d88f6f1f2e19a493c8f5f14d93e5e33489f49edf2acca6f8f6f13e5369e0288633168a369a78ec8a71d152d1618c8b449bdb1bcc03e80c50b8a37b439b83191b4f3c7452a8ab1147e27c45138da7070a540278ecf1d258624243da8f9713d628e45108a4f031e24627cbc8db0ce63e0e8028a4c9bdb18cca92807d0c661bcc5d28dec9edf29ac93e8f5f831e130c6c04ded9bda3c765308e7b1cb22a1a6f6cf1d14fe28e4374950298a3302451046f380fa008c6288ded1ebe157428391d7257e244c3798a7f150227ac5108a4f031e0d1492c46f38de6236a7afcded080d3cbe72090f09cfb0f742bf4c51804601f473e855d190218cca5b91d7004639f42ae8c8100fa18cca5b92bf00fa008c73e855d190218cca5b94fd1e5e28846288a4e9e5f008c73e855d00fa320431994b71e3b53f4753c66911b539f603e86331bda52dca7e80052a8137b6011807d018a17b42f483171902146c9ea82e691b74aec4fa8a2b1b56296203ec0231cfa157403e8407a48253fa0dfc02328ae53aa03ec40700fa008c73e855d118e37b48b5852922ce1e443998319037e17149cd890117ca2e8446d8ea715092e865578aab260e289a46dcf1d250619cc9c641bf80fa1e4401184071cfa15744638733063237b429494eb2066363c0df801d26e24d6c04041bfa9d64d545d08581024e01c424684890cae06fc31a88da9e3b45ac8b3939b1202241c5f288a71d4e4ce43054ded804639f42ae852900fa1e4420386350c6e236c09780fb01763e947cf83151bda3c460ab80de9dab3a54767c581207e15ea756c54324d13a9e812835b240139f603e81938f221cc203ec40700fa30a473e819298c319a46304e8b95565274703861098c32a9c55a89f314d6063c2618c609cfb008c2ae88c69b932aaca4e8e070c25064e203807d0046064c6e485c50eaa45cc0ff87111206241c484887f0fde20bc45387b5174a4a0473e9565086a19a44a3898d139a2aa44fa8a2b0a863a2a73ec94313122a9c51489f30a8649da6e4c52117de3a5407f85810af6023c81f419380fa101c2de80231902064c73e83991b9214740278e89178937266e481a705d53a2622683d7200d064e28f83db1b72069c0d48e89084248c49c0833904b2064a744c52117521cc439b875b05be0ce273ec5e90bda00648e64e478732405a70bc669175519be55e866f1425364e17782f513fd35ae3b1848f219533be5208c898cfe28da604c2ef19112f8e52086b3148901f6203802300fa18d431b8e171b722f8c0978a7f14f628845438a81296230243a085c50bd217b43b588851206242441d87b519de) (ReplayFast.packedGroup 6 0x4bcc09786eb0bb217748a38c490502180c753417182de040c034802302e23c941a1836906ce3e4c8bc87ab22ce46cc4778b9f105247fa3d5c59b08ba3ec46ff417182de040c03480df0c66008caae85c1003a04bc12982b882df01a40118d3d01bd040e034802323ca037a034cb5100d2040c1be80df004617fc0b8816f12a61eac8d5835b20192d460118fd100d2040c1be85ff02de18cc8b3895302fe160c81f83af020a0a04843812f0102362c05d4953950e2a5c5258a3313fa103e1ad8b3682ff4e5c4808be5267e1ad45d7416f952a2a144a98acf13b2292451889fb16a2360c298835906ae20e45d3840f28dd01a6081837d0046037c2b2839b073232040b88069228e17647eb817f22e501a601180df02e21594640810307320e6c1be863322ce01a48ff804f272e24045f28fed175e160c3a485d9098e113c31384ab02de15f27f6c90117ca240c43f9073190e131c22883df0d6a2a045488ed913ed321e00d8019002e4c1c46a47499fe219d462f417fa33e48dc8bc873b0eda24045f28d5506b64192081c74902fe008c06f81711f264a04081826522e62ef42698c87230a3fb496c838b01d614c49cb8903120221fc41d810f0faa2f940188c051b06174c24e85151c8a0ab483e89a915f210543cd4feda30a28c44148e5385463782643c17f22e6040c119874902fe1eac1a1833898ab31544d547ab977a3e4c94092d907162cdc9de441b8dbe1eaa081c02301be05c43a4817f0aca394c2de8103228e1764263937108364bcc643833b067205bc11692270c4d321e8b3919f1f260d0c87e86270b063fb473f8acf190e28ca7f6cf93246e2d441c58d0696a30e2c5a8441b898e106c98f9234820705c40814e538046037c0b8817f203e451c2ec93711bff18fc32092f28e9305fc01180df0aca32043a4804f0122008c2b280951d1105c62b2878d0b3a1d841b690cb099205c23a4c56519021d2472991470bb24dc408082eb034e07ea3a4c78d0146275c2ec85dd26560064321417f8046037c2b28fed009e1cc40bf80911f52188430e8b3f0b8105fe7f680231fa2037c831817f0e9217646ff50639fa2394c76393710bb2005a7f6c02301be15946409063011a0414843812f1fd9421e31a8637011141f65159307157941be5c08088a0c7037c011856519023f440bf87490bb24dc459ac6350c6e022a311c493166905fe7e881038aca17740969371020605fc39886232751407e2ee901e9fa316747e84faf9eda085a792c33b0672049c0978fc5136d3c1639d876f0f3a3552693c25f2689341e39d8fae98a7489c9ba4bb5811a02441418ffd06820ce4108812726ad2d4654a8a8514622cdc4fd49cb967e08c4114937501111d2680490fb110a442c3038f871396191a315cec70c6a04bc3158fb089ab2d247f8867b18bd037e011872b01be0cb626a832c84d3014483e40df804609a42ee85d90b8a341c2c185730b3a489c06f9147200e45ac3a48b5106863a9a3a4cbb504a5037e0118d070b3a489c13486170b3e166c2b986150bba17642e2864501be18cc8b587491e4a0d9c753801681bf314c39a825301be0b7c05d8f049a0f09a42e28d071a4e41bc8b592811f262ef438884d320c541be13485c51a0e349c0118c1f250245ac5de84d31f264e6c831c903021e2e8c96c4d279a0e008c13485dd0bb21714831916b1a4e451c5da9167233e401c83790ef080d349e13480230f1a1d843ae90cb0902008c2ee85d90afe0ccc6938406a0c7341c01182690bb218fc5da85770c823ec49794c1f8f1a275a3a4d18122ce4e6c60f906f12062424915847720e61d24417883b0f6a0a8c1c58bd11f0a0bbc60d819707764eec5c48085037604fc8824d0780463f4413485c500a2418c3198d0720fb2d142034d07a2ce45ac401890117ca46048ef8c1f20de41cc3a48d5d1a0d41be401890117ca41ba831c02304d2418c203462b88ce094c3155063862e3e9430d87369fa31e345ddcbbb0ec13e6e39d87aa9ecb0a8c7e84f258046160c2cd859f244e33f460f916a99fb072c9a24c1fa302459c87b939726124c3c8438af484d3008c0518269200e307c7c98cfd22ce467c8d8906323661d2c1a18583071641f459f857b0af2049c4db81a529e933f67c990070c823e6c0979371167e0df42c18cfd0dd60d0c7b280bd017603848d8873b0e9e23d441d8c092049307e8758023014609a48d89237233e459c8038c1f1e4a0df41cc907d0eda0c544808be523661d2c1a18583035e15e498f86429e4b43ac1348c291e4a4bcc897c1a9034e0d04883c01505d53c961ee8581080e0c5c79250eb8046028c1348fd78c7e1904979812f26e216042308bb484d3008c7eb859b0c66307c8758269075e024441b8f0484d343ac1be80231fae166c2c180a30c66459c31b826921ee4e5c8b550f792022f948c08c0d204909a618a8268a1d7008c05193711e0b18dc7825087a0c6478a83ed2370eda24045f2918120df353c8124fd78c6e2cfc782c6351fad3b1e31b863526aa44ba60fc0230146394c0968f051f26401c763898f22ce46c48318c1f175d418e4778b9f105348dc414503f825a4ea2763cf05011e023401180a320023b1c2cd859f244e190411792f30102417c1b380de9ecb4a047b288f510fe409481f905985460bbc48f503f8e461cec8f384ea9ecb)) (q (ReplayFast.packedGroup 6 0x461c1ea4433808e011404486670c721c3a15cc069058e0ae42f883a1227618f409683a11fd90ae61638069057210cc169839d0c7a11ac00f812f0ff62e0419d85ef1f1a030c3c38c6318620c546c7446b88660b4c163806909aa17bc82380c288670b1c80685ef0bd6171415c80690c7a11ac00f812f002e3a9c383839f186243441a18b810f0e086413b827f1b1e199c318840b085a1b6c99b919f025e456408280bb017a10cc0859049152a285c5578a4913f60a6448888891b85042e54892ff0215412639e879911ea23dc47d887f117e1ed434d84531f62160c64b90d315151b6e18c86da88d701a4318846a9b370e7c8684769a8b619fc5a4446b858e40342f785eb0b8a0ae4034904721f6006c9f58885218a1bfc3bb846b0ed2366c46850478c760222235d0fb01864fac44290090a5611ac7c3500d857240343fdc069058e407c00e812f167e005c2c0870508c2116458b87faa03f0e7c83b500d80d218f426a5007a51a0ee2579c73d0e962d5c47d8a69140a464c4f444d5857201a431d86390c62011c02080890116516c33f88d30dba1344225848509950ae61638f4100d2176c3c58c69073e028c57986310e66411c15c83190d02317a163c06909aa18f431c82c7025a05f47f64d8f9b1a363c9c44ff58c6210942ae804f1d113a4641d8c089b172cbc6c74615875e0582227cb591f610b1e034863d0c76135422786150cbe12c402390c50bf604bc28e85191d4e02ec39b82c71b152e3e98682be8c2b01a431886390c7a18ec26a86150122129c25a808b025e480c0b084d11d21113e03486390c7a18ec26a85d70bb2113c21686158c2a316c72c86668c2b18548628667171e022230ad32d050641ba227c06909aa186430a85d90c6218e431e863b0aca1cc439b878d089e197c02390c5025e3ec47538e2108ce11447cc8d8c889f113c223804106ee3ec27f6c08d02c133ce39d8cf30ed532fe1c58a488c33186430e87308c2b185465f44d580d218e431e863b09aa20dc04480870e1e431226ac4d5014601a431e863b011e0244045812f26e22cfc2c083af095e12ac33382dd0e66187c39b4fd7951a29046c189f29fa32a5c5198a4b1b0627f27e1c42b20990aee458864d05761f527b9ca8720922a5a792c6e314dd3b4e72e8aba906f04bc41b8b3e9b1b01b46c647fba066170c11b81590101135626a80690c7a18ec045812f0b0212ac257847b0c622cfc2688091011e1fec748c3af0cce07c47ca8bc48dd71b8c69e45bd845a0cfa26ac0690b7a18e437584d5025e20dea3388369cb30a243874d3d8e8234f26ffc6e30e821acc69ec695274a343a219c4331519103e2078ab49a4f108c7ca46eb80d218ec31e86310dd5135659f80690c7618f431c86310dba135267ec01b0032010a5d4c63b0c7a010a3fdc0690ff618ec31e808b025e4dc459f8253165d2d4699a8c9292a70244047931f0af1216e51482a3148120a676989fe8ff7031403485bd26e218ec31e86eb89aa406480d86ea8f571b8c540428f851e2ac22dec0c500d216f431d863d0c721b742d3923f099620dc375c0470082112a36ecb3f0af2474c023804108f6112a36dc73708860852301c3171a7116f606280690c72135441b85a7167d135631e863b115219fc469440f8cfe29ba062c63100d301a4011878b03220312196c3a1073e451a062c02300d2176c06280a3065a1e2c3bf8f4107422bcc20784d50e0212bc254951d0b36167c9138c29268a07145bb44d587420e7c7b9440f873a176c3bf83a106fa0ae438084af0952467c36a951d200e160c913951306b6248447a88fb105e1ed424984d50b020df419b8333081d135651c80c71d21124e99a9516881f0ee414682630356306c89982c4865b0cb403480230bb603147a083a1073a0e7c3c5877f00a22d140e084d4865b008c03485db018a028c7a0878b0efe2bcc0e082b987420e7c1be86472322030c80490fb081e3e1a0e0c4af02ff16040978b3482e30c5c723416f8956111a034c02300d2175c062855b0a424134051816f07b605c42108ba510b605fc7c991790382459c8ff8719246e20a43fd866e8383190437592f282ff18cc68985c082e3008c2eb80c5209a156c5d48ff50b36167c913858106ce04bc4db81c1008d05be01180690bae0314051855b0a4241340b79281277a05c4210841d02fe16f461480470352069c8a2902305720e6407f42b9a7020ce41a08259270d05fe07086411fae4bcc9438f93278604bc82f82ef05460df475382d7068620e461d8f6525b105c601180690bae0314051816f0ab62ea42c1817122ce0ae41be900702fe46c215cc0690046175c06280a3209a05bc2ad8ba90b0605c41968ff50b0204bc15c8406865b459c7c9900723620e2c0bf42b9862e3f0c1ed89ce82e3008c03485d7018a41347fa8581025e028c0b786411fae3964979416f8bae156c31b816f222a18cc379416f8bae41342ad85211fea1604097935480d3008c39580690659040ea9d833e81eb19d47f84069820601a43aa40df86d21d82034c06902de05c4301810301be008c7e880f509260ae41b386db19fa095404042b98046037c034810302de05c430180f50b3612047d885c081eb18dc2e0955d025e0ae41b281cb1d4e03d2301c023183e18cc30187ab06ce1b7403594171a4d180e31986410c7e) (ReplayFast.packedGroup 6 0x4e448618648841b027c3c3820c851b027c3c5895d00a21f8c04f8fa9080e400c3c28ddb0fc6027c0288fa9080e400c3c282690f0e18cc02891b5204a0d6c249847f012212bc2bc90350b06430c00e8c0d038e07f447d82110f6a0a346478db688ff2d047fe870d08fe1cbc13e918b04224ddc27e5003a3aa400c31992aea00747541d38c5b11a609ec3978211038e4e4486191c89f53027c3c580510fc61d242038fa90f0a40dc801808d290618fc92291d920821cfc1a589bb11ea23ec41787b52472124c7ad8b69017a06ac27f872f21e2069c6885003813e1f8c02890370f0a404c176872f20061e143c59063137640bc3f285830e0649c4a1c50639ffa014403183c5017a06ac27f8211248a09f400d50378f0a0c64809808d290643c432081fca0271e145a09003926a12bc614903496833cbc7fe8b409f531d241be89d71f5205d42bd8583205e23d447d883b0f6a48e48c486691fad3ea682091d506fa0e9c62d88d304f60bb410881ab078a26ec7cbca51146a279c50e80eb031e434a4ebc31911a602340ba90f12722503c0fe48d3a3aa0e9c62d90029133496c27e47e3813e17ac2e287870f16234c31984df13ae297c5578a4913f62a541bf818f0a6e31cc19b83f119a220fc15b84db114e18342388ea30b2e03443f1889893af1d240ed90388a1723d45f2810f0a16370a0edc8f103b6265c4fa41db83b63e4a3a4d0310d822a9c4f98a8d0e922902478ca8b147e295477689f118e60d2c478883891a717bc2f5809f0f0e1e2c4eb8f1d11a6460278ec5630baa0ffc2d080951b1f132c22348d3813e1e2c2f587870bde234c82091d9204a124c78e922b0d6a0dfc4fb8a91293a03ac86949d7813e1e2c3c385eb0bde234c8cf8f1d0ac61cdc176919f1b1e275c77eca5f14920dfc19b49d7a082275c4fa8a8f14b2290c51580eb031e0dfc8694d8f951628fc52a89f11742396c63949d7a102265e4dd88fb0f6a19a44f990271481234e4698997127e01445a24997809e101c2b185d51f52168426548d3a33e083449f918111a6257696f8aa8927f158c5d248d3a3b226ec47d87b522aa409c6db4749876a409a106d1952a2a27d45088a8f14b2290c1da8fce83b74f2c4dd409f813e08347d281da841b08346188d6516f61d243bf87011f2d1d262e285eb0bde176c0618ff11f0e43ec5a493eb0a6e063c20884c31b861cd667c861083b708340ed87830efe1c0c1d381750d4e16022b8d20d0d8240ba1e2d04111ea23ec41787b51b1e48e20edcb7b041a17bc2f881db0f021c0c7cb41db841a18cc5bd81da866f297c5578a4913f628c48098a9483b708343be85f1074e33a46d991d518b60a0413d864103b6176c19b83c50a5201440ed8ce9013e083410881d300de18fc2028501017a418c3349064878b15cc27a863f0176022219bccb50e6a257417686af0d623dc427d84ff0b0602f41968a5f14e62abc52489fb152a14cc668432da05e018e82088f511f620bc3da80632471076e5d8809f841a027c169900f03b635941ce89350185076e106809f201e32d40ed8783126a17c43a441dba99a403c1d281db0efe1c0400b86a72069076e1d285ef0fca402462f86471f0e0c2c4b3863328b5027e106833713ae18cc04f8935078a19a48cd409f986235940ed877f0bb6027a0edc7010659027e1be85eb0bde030c7c390fb1fe24fac62f8993031e03ac14c81db013e0efa19bc93f196a083419b87830f0224d42f8870320123fc462f87e51dfa181a19bcb7b041a18cc1068731066e1dfc9058703248a0e9c81b946302ea13d490743378c8217c43be83a705020cdc2b88e8f1ee21aba2b8c63f275e022219bd0c30ae213d4357825f29010836106808f012217bc3c1877f295e0df45a984a9095e15e42c085832186234c1ce817f06660cdc8cf86d5132e43ac3988563230240941ad8493124223d447d882f0f6a45541dc8c1b051a41d2875c31927a5265ea5786d5053e098c0d28643009e101c2b1899691a708342f794d70e621ccc2b18e7c841b0834386877f0be23fc400d8017003219cc5bd88d2a1a70b5c61f9112a0df2cf461f8868976b0e9c3be81750b020f74767420d976a0832832caa713e6290452b8cd11519418e4fa8aa9151e29646688a42a0b3140492d80db07ba527a7bcd2e514b12ed62cc94cf0bb632a42bc420d811a2ed43c08c5b06fa0e7c1d1827b1ef232d45bd820d080d3de665a8c2916f646048ec840700a21ccc5a2821105da40941a581ab16d230ec417884f11ea2e846c88db69e273c4c9d54e7d862e101a6c7c35b0579347e7bf833c976b2dec04682891ffa09f41418d1f20be1e0c2f58f791b1e01441068bb104fa0a245da420da10e01448cf808d1e3a0c6410681a5038a022499990c31cf93c768ec9181204a41642c1915505de262c7e9811b017a3c726c7c095009e363a82fc5a3284e1d847898f7f0a01347e5c08d1ea0b346d48ec91810696409496a88fb0f6a455448c905906fe2efc0838db69e3b4aac2804d1f996a1e0c2e28c2916f6014468f8fa50e6608445a291d923021cc417681ab0ca6071c29490c30a0202f48128b691fa620cc35a8f1ca09317bc634500d8d02516a6c7c4070ac6120a68fc7310ac6101a444ca4d0cfe295a3fdca1d2452293a387ca4d09ab1a34501446b9a3e257a1eaca51149e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c133904927421e0c037806b05410746031863d03a24eac27d84ff224a168419880b5047217bc2f8801705770e8c9274239803e3b3c0488239053e1b548f44263862a0b4c031839d04c61cbc8248d6504ce030a131d3ab09f644949b29370817f018c31880bf1d1e1cdc27991410af20054399877b05c902fe03180bf00a2098c2f785f10e661dec97792c684cf0e8c868426380c618f486c87330f0e1b540df829f04c64dec4b194d1139d098e1ba93a1041b08e48e0409f813e40d20dfc1f121e102fe1ce863d05ca318c00a8160813f4c7c31e93ce80c7018c04f85eb017e445487186370ea902fe04f85eb21ce155c03194bb073a0f6c969409f80c6027c3c3878b037e158c87182bb017e0834a5b826705da43a413182bd161224d4230858306fa11fc2f78581023611d223fca171572297c72a8a3088eb4ef41ad927511de23ec42187b510360eec52a8431831e279a15ecf090905098e031826721d2027c3c581bf0576438c05f94b70c8207442b1912504c6113400f8dae8577158c39b83ff21d23fcc78e40bf80c606fc8718563013e1e1c1338315017e0fcc15d92eb09fa160c8bc8719242e23d4334882f1ef10aee1ce912f0c85099e60c81be817f30a40df8563017e44920dfc09f0f0e46040df863304cd06fe0318e7d037d098e23f809f0f0e018c106837509fe0cc42c086a70d421ab43c2826307460a7a0dfc26700c6190404f8787041a1e2c39b8529057617143bd81bf296e0af474784f30afe00547cf42bd86ea074431f84751f3e0b8c07080b50a02160c86193190d6240bc47a88f9114e0af452a8a4d1c62279a15ec10f105e4b947ff851708222dc453542bb813e018c3c38267041a1cdc320878b057a0aeca5b93a100de133431f84311b0a11d47cf909901ee1a9ca48902288eb227445488cd11a2224418589668577018c39b82bd0c820aec99d863f139d0af692284f313450aee031809f0f0e08340288d5b0f164e8403784cd0c7e10c46c282bb2026357c04342bb874a0e8c797420d85a60e746188641126a0832133c063013e1e1c13382bb0c6e0af418a8635139e035c16782cd0396194c9bd8378857b027c0318475057a1cbc0df840688eb027c3c5902500c6099c31b8787057646d402882bd0a521cbc31585c11f3e005484c857b08a6160c90b88f9114e372435a84748c57027c3c5806304ce0aec3c391b5057a13cc2bc8453204a11d435a85708b834e840e3821704b6195a23acaff11ee23ec45f87b508ea15c68be8abc88eb1a546d286df214a462215ece7d0e6d0aee031809f0f0e0e7415d812f26e231bc2f7936527ee18aa15dc39d1d8d099e04f8063080e0c5c0df8267047e0e74614948302020b92133c09f00c61e1c05f9025080e0c5c0df919f236a099c2298ccd15fe23dc45f8da522f9099e2bc85810b4a30a490394d5026106fe2f785f123e902fe0318315185202fc0d3804507ba06fc0f683d726f6076ca6893ff0af1076e2f785f1003506fe0fd82870e3a3e7c5ad8784817f0c545b68eb705c5018e04f878700c602fc13381bf0bd6155c3799180837f027c3c38063017e1e2c0df856303b64652133cc310c82099c2b89008837f027c3c39181017f018c04f8787017e17ac2ab8b63037e0aec37980bf0bd6155c05742bb986219042b89022817f018c04f878b057602fc2b181db87fe3c742f7816f966a04bc2c0847b02dd02fe15d8633057618dc04f878b0b8240941ad80bf15522af45478a6d148641f435a873d098614cc17782a311ea3d6c41780bd057a06ac203805113ea34440c7872f1b7e3ca205fc09f0f160aec2e0902523c60bbc15180bf256e1ad436386c5152229bc4fb949d082214cc07581db21a6171c2e58387164a324462e8d60817f11d496f917d05460bbc1ad873d0dc24c1c3398f5b0d5623d449789b513d202fc417883b021e1f5407582bd13be39b426c81991dee03ac7838b471f7d17060318637013e1e1c0288635168a11cc2e0810511350aee463856300c6027c3c3878b057630c432082670ae2005c00d828d0c13011c24142bb9852467c2b184350c1244941ef83f30e6e0bb418d81ff0c92251c4c689f515522af45478a43156628ac83e88c5031e14dc075873d06b60a8c47a81951eb61fbc15d8117192a43d2324d19f24d619a4553894313922ad44f98a8d235628a442d88a90e7a1b840c780eb1aba3d6c0ca86ab21a623d405f826f071220ec08787d51dee0b6426c8f07168d182649f87548ae317bc23085810c7e5052146c01700360102133c08f262500260048920841b4c4c06141db9d1633e46e140638fc6027c3c3878b03b6155c5b194bb1d2a1bcc2bd93910b0608ec31991950aae1cdc1768b6301c2018c51f8a551dda2a9c155837f1a324442031c6910aae1cdc176820d127e15c447788fb00c60f1442187b5207248e4133864906fe1b04520426786b6444c9cf881b031a06640558266841b545430441db8fc6027c3c3878b03b6297c5578a4913f62a541bf818f05ee14dc63980eb066e20fc63f8c4d1572045c3408049142e275c81b41db851a083404f878b0e92076c478420d8ac61f8c04f878b0baa0ffc78e85a109fe023c8ea8633166a462ca87878483b7027c3c5828d0ac61cdc1768749041a24fc0ed90390c930dfc4cb8a4283b7076c8208f9688ff) (q (ReplayFast.packedGroup 6 0x2a543538e571b2919de33586769627018c4ef4335866a2c4c3b14b71873e1e125a3c39f0f0519de33b8a6a961317bc09381550afe3a9c0ed846695bf006411891a1067129be4a389cd21462b0250bc6711579277e338868914d9275e0228ad8918b34cc773462b98523daca498da2865b3c5c3b040638c7218c4031409f8bd6024421584cd2212027a031c0630bd6231419687050e0e18ac2d285a10f6218ec5d4812b1d9d18ae46280630bd615e474794391f222ea2196c8c500c60cb42f5862b0c764914a4c88cc918b018c19685eb118a1c144cbc837175123162f5901f008a2ca447e90c50b4602fa196c5eb24922f1c9d980b902e610ac2148b61008e07ac8d08d4080c718e4318832d00c623142cc8bc70af23a3c4ae9438926b437c39648c5918a018c2d085a5065a24d438287070f62258c31d94a292c716044aec12b113925263448a6a926b23142d1832d119924be31d8785074e1334142842d0ccd18ae047862a91a31e1446883a303e24314255866691a30e9c26687e2919b1dfc0228794918b0cb402285791d1e3f32454c7a50af5227631d863d010d226e38388fc90b7467c8da8be51176216c8d98d1d16ba512242dcac71f422ae2342c9bb0d090cb62f78631178a0cb43f1c70703de11fe23f8666865b17c42f7804506591d266858a3e8e3b1a2453946ada3e22b2a353d1dd14bd018e31c8062883f035c1504263873e4d920e8c5a30f29018e031863104c6018c0228e210c7a18ec31886a71f623d3205fcb3f0d41018e03180c30c62074405f40c3a03e0b4c11f839d0e0a4f1c06141d1a03e01142cc8bc7167e04b435081d0817f011405f841e8d4318f49b1441f808a2b7c031841e83a32d240e884dc8adb29c433f8ab6883f011447e8705106e1b7c80f87951aca18f4303801b09ba516c8048ae911aa4dcc46f43c5958a2adc35d8aca865b32f45a481d18d06516a031c5db008a018c05fc56d2755018e02285db0be217bc3ca86a11f9a1df49b2404580c6011405f85eb1a3502fe0318639017e018c0228c19065a074438284cd218e0b743c241d1865a011403185630c621cc43c3919f017e1e2c60c82ed03a20fcc9758ecf09fa046c2c190c3083e04ac00b90d920ee0df41e2893f236a1ab41dacaaf14922a5450b8a5f076a27ea356d23b11e223bc47d88430f6a4bdc1a5955b06550f161be86d506ea0cdc919921703560f1220fc5630c7a107a196c04500c6158c31887310f0e467c05f878b183217bc2f88777218a07441f9832d0c9318f4044432d8ac63064318919f03a24bac27e85730b060f7c2e282ed0c12438c283919f0df6485c47a88fb11621ed4196834b0c920a641e0868113e6063c5534649941a28244f089ff031e14dc766432d865a295a304cdb301750cb60da864c83a30bb42b184fb09fe160c2d080bd099611447cc90e9065a3bf205fc0450ac6018c398878b183218f405f81d1203e11d404787050846431c11f863b03f21b740458207025e041422684f9017511d641b841f883e0fcc0208608883f13ec2d094010996107c22341d1817e018c31e80450ac61cc42f785f10ef61ddc8629047025e4d948a084fa808b018c02285eb16c6439c215842903a218e40f5d09908ce3b3c036902a83a3018c2f590e7085210ac2ab863d017e20dc6dc404580c618e402240bf8c72018a022c0630c6211d4031826303a211d40228e8f017e018c2f785f10d4e3eb48a0889900da1cbc91e870703d5011623a806304c611d432480630c7a3a3c2f791c70d4e3ec439887770c76011433346a78b423eb2324c06303a21cbc8248d650d421c1c3b444758c9213ec2d084ff12fe11d405f80630d4e133435691250662007c76746ad81ae18f431d94d88d4f19240e880630bde17c45e283190e6244943bb801f002e10b4795464988ea533c0e880bf00c614a43979049196a467c0f587070c92160c28080bd0d4e17c4a3187828d4f181c87d93eb1f0e33443f241eb8efe1e042f883a7050a07aa324c649264911d6a6784750d4e13ec27f80bd0b064eac8cf81d105da02fc5e28319224a4dc41be86ad155e292454a8a7313f628c42998d83122a5142356c6ad0cfe29040048a288de706341dd46ad946e002450f46a780c6407c0e8872f209235943b4447583a211d427d87310ef64d9223ac5f10bde018c31e872f0d421c1c3be847526ca058418c87a48d43342486242a1a40a0d94128833e83a3018c31881d100c63a3c39b84f300b215e42f7805105410746031863103a2252405f87370e6614a43c3919f264a19242c18501017a23c4832867f146e29944f48cd11499192691d88f911f6229c3da88f10c92130c309867f031e27ca324ca3713d2409c526462b8f0a05d42e0c63b1d9d0ed61da8eba899b1c14a3d447f8c7610b20e8c0630c62074403180510bde17c4150c2a1178911d62f885ef20090a8639b87330eee3cbc0f781eb8cce18ec8d341d1817e014439b8bc500c6407c399878721e207ac0e88239803e04bca368105167e13d405d41d18c760112004c2a306b6002205fc0630c72018c31880bf00c60744747823904c617bc2f88fad00da16848448899247a1cbc13342638c76491211cce8f00c618f4169863b1f5a49142d085ef0be23ec404480c283a30c5418b806304c60744397904904ce08e42f890048473) (ReplayFast.packedGroup 6 0x2ab4562806303160ffc7578501034214a405e8331043209fc4fc857f08a608a405a86311d4e2afc1a186e1008a17ac54985c50602063c1758a47004a1fb43f788bb10a2229401786988453018c1ff85011eea368c58441d180c6062c1ff85f10bde0744861822903960bec47080610cad0bee31882fa883f15cc2d090c300c60a8420f83651d4e13d43564229845201140e885a30ae6160c0c585f10bde17ac2e2896f0f32421c21d8adb126a182446f88e7017a2f94626921728a110ee3cc879507461e047fe82e305da1cb446f8be5174210ec9fc4799a7d6402432387e51f0e063c76646ad8be217bc0ed8019280108a60e886ad008a168c861818b0be217bc2f5896f126a237c5f28441073e08a43bdcb81210d1ab61ce936488834024643864683a3062c0e8863100c60ffc9d785f10bde0bee84382778ce23fc20e8c18b00c60ffc2808eaf066215fc22981d10c620bec8da943f1a1609dc35a90a128ea237a17dc18b00c60ffc28083310afe11040e880450f2a0bea220c5f10bde018c0ed80171b46119a17dc06307fe0e7c48b81a083a3062c03183ff03a218c43388d0a84ef28b4a1e8a5a84631b446ed41d1831644fc3bd806307fe1404198863702c2018c0c5913f0ef60ffc0d08501017a17ac570827f03a22aac5488a2d0c5e27dc6ca949d11ce31340898d3f28850746031818b227e1dec1ff81a104ee09fc10c85eb0a020cc42bf86311b5e11ec2298ae1008a08c405a80d505d62fb418e89351f2a083c0d58adb07fe140405e8ae111be074461d88bb0e4a2c9c131cf7b0d3908c60c5806307fe1404198913f0ef62d547bf8d4c83a3239c62688df18762b6c10782150356012461382c11446278c075811483432e04131418b80c601141188cbd156e07440c581a121861a0456c8a150e0e07bc0e2829b0882199a0d0c18b1c42018c1fd83f303a201141188ac5197a17ac2e2896f13f21e6452e92eb113210fc3058ad915961d1455b8a93155a27544ca894f0e0e199c5c781d503de291c50a80eb05f641540d0850b192a21aa305d3b91b6e1b620c5c045046232f41328ab7155a2b144ca894f0bd617144b789f90d5a160c86185a304762b2c64c88f9114e182c30681858316061462746ad83a208c402293af217e2b620e8c04504622b1455b86b3197a018c0e883df0d5a160c86185a315961cf43a5868115b223d450a870711620a6c0f7864d0cce06ac220c44104211ab60228ad9008a08c40e8806307e638848a0879902362ab465e88310d5a0df472a4831808a32f43838ac514ba1d148a0811b145e018c929843f13f2199c1a2834d03ee0dfc52347999f62372446c41d1808a08c455b8a2f158a32f43cc85832186168c56586d5193223d441781d114ba0d4456c8e5507460dd45238c1b035648ca0e8c045197a2c540e84799808a08c455b8a2f158a1acc5568cbd0f3220c48d188f5021e1a0450a8ad90e0e01142f58a93197a171432481ef0cce25bc4fc840b1b86140452380b507460baa418c045158a29743a282a50b8a494c7aa8529017a496c4fc8453068a0c040c782bf106220cc61d88bf114e213c34a86110e2e0f023ccc04504622b145568ce3008a2adc3598cbd073e2b2c3cc8ad9008a42fa3ccc73d17023ec4097821908a60cec34d8343117e23dc3cc4ce3808a32f41cf8a2f0bd62a4c9d58f55280a14a405e857f16aa27e44a68301031e1d8c1a18f7f170202d413f82eb148e0a8c6718024846317c42f78d85008a2c5411842638a020cc468f42318be217bc6c28263008a08c42d185730bd6357c06b80bb1b662e3e1d18b8e84c708c42d185ef0b0617c42f580451cae005c131896f15b239b43ca82669cdb46d48cf9151229e1d2c47a8c3924fe1cb272bc5f10bde357c6c241d1808a0e7c0e88780846317c42f78d850be217bc03180450462357c9d780d707f6450427e8125087e01c46db8ad90cce316c72ac79521a136de9dc8f1b2171357e0228d5e9b5f0f646d74685958e297c9f78a30846308c42f580451b6e25bc34291410bd600540228e5507460b948e283209cab24d48a988dd163219f4520931d1fad1a1602285eb12de007c00e85f10bde140492d846700de12040e98ddb0c86467c3424bb7a36a45448a7927f176e2f948d9835123851a163ca943f04ce434449a831d18b609ec46f820f17ca1a126edcd250ec536de03180451b6e0fcc0448dc98c7a2b626dbc5ef046241626d1c06d07f63dd2118c5f10bde08c46c2c67d28b5357e56c86498c761922118c231073e01145c7c7950f0108c6118839f0bd6018c0228b650ec60d0c865836b06da0fec9b78d5f09f63d5400e8b810a5202f494381d3049e09fc17590df063a24d446f88e718763134a29820f171e289c51189e32882286a118c39f008a1b546998d851f46302c118812f011218ec56c4c27947e309c4f24d85873e17c42f780631abe361423390cb1f622b7c0444d8587f61204a02857e9abf007c1f9936f280a2d526add15d09b929be52c8a6f148534665608a591316290a685ca2b287a2962589c83b162534264fa834b0d6a0c3c6ba434d945e47ac1a68d90999b409c4fc4c91948e2c4e63989f880c72c4c03180451235323e2d185790af6049c19a823f073a3e8c933940498ff2384a6c4c6f957a32645594c5d9456477452c46a7955e))) (q (q (ReplayFast.packedGroup 6 0x192400f8b81085a09fc333438196460e0434943cf83e2431a1a6c1d10b010c461d08784808b0e8c02241f3874607cc1754045808a4c82145c20f11e60a2a0f1caa713e6283c94689108317018485c41478c722b62061cd8509b901161d19128805f00bc02280638c723432017c063005e16642ed855f178e15e40618ca9011e131c0a38626818700bc9b58062805f018c022802f0186062c0f183ff0621078e02280c3031600bc0f1834d15b1078e0c5937b03c6030c0178045079e42fc21d85a3275d0f3e0c5804500c600bc68d896f03c62a4c4fc80c314ba2b143a28aad148e13cc56583cf233e226c304858315ea233447b86df0e0a22fc26e869508a6258a304c045275e42fa279cf55017a33420f1c04500c6078c1ff802f0186062c188cad900c60ffc1fd8311008a13cc47e92670af2169421d44f3808a018c1ff83fb0622226c27985a50c12133465446098b0225742c084cd247913ce9389209074d0c4697585a30c15078e0c580c3005e4dec0f183cf0622275c21dc04511fa226c382863b0cc23b3c0f582eb02ea48f21e7c631069b4dec31b834d218616840e586570c6a018463f434d8af605bca1c4311808a2b6402281e3005e226c061818b26f60c442d088cd0e0a1ec436f80631a3625bc3ca89350f06237c0ba885b08a61602188c0c3031600bc9d7889d2871078e0c580c3005e168c2bd949902de168c9d7889d2931062e061802f00c601140c583ff07e6078c55b83110cd21a0456c889b069a23f47f7870509ba07ac90482ea869b01140f18063005e062c1ff8ab7158a1acc061831115b22b2c1f98a470876046c2668ece8623011406181e314ba2b143a28a2f155a062c01785a30af615e408d926713f20d14852834c83c7018c0c583ff008a2b641e785a503c6018c0c583fb07e6030c017804511360c4447e87050f623b3c0f59209025634d4a6c4311808a018c0c583ff03c6030c0178d1b06210f3e0178579031601140f1926711f90c464b78bb683c7018c0c583ff008a2b640c5802f0b4615e4654926700c6030c9758e99087e14a42bd811b07fe01143339271099a0df40f88dd70e5a470c46f88e9108a1ed40f187450622284a0f1d1dd062227fa0c5c0c3005e018c022818b1152160c2d285a10b4646d431886370c6a536405384f3157e253c4ca89d5158a2ab45178acb14ba468c37086b5054a0d4447a88f711f21aac45a88bf114e0884111869508a6160408d80b723e213fc2948555152639c481d8ef7079e19743d38675102e10ec0f144f3805e018c0c588a90b42030c31886370b4a18d4a6c80450b46160c47e94832a1e462c08d84ff0aaa11cc8da837d09e6485c47a8c39214113ce3538a3088eb071c10744738f2a1e0a21dc98b14b9062e022818b15b1074625583d91d9d062e01781d1008a062c2d185a10c7a10eca8788fc887700bc0e885810316168431d93ce83a301140c585a3005e226c0e8812b002e0bee38288fc83a3062c2ba802f0186227481a418b805e22a20b7d48302ea1e12098c06d08b6021c09840c3805e030c0b793690316018c1ff90c30b42072c1b281d105f62cd49028adf003613d4a00418b805e05bc061806326d215e42bd812d031601bc1b282fb166a513a0c5c63726ea1b720c2c5a317da2d920b7c02f008a05bc5628ab70316061421d418b808a05bc5628ab7018600bc21d804500c627e45628ab70d662ab42d1857b06d22d9474e8f55191e15e49d78239025a253412a8a9312de02f45238453263e0bdc0d0833911b21fb43f5837d0c7a22ec58c8b3d157e1c946d2416f805e01140b784730316018c1fd83f3008a15e423384af11f911ce0b7802f030b01142d1818485f70e7c9f6423993963cea0b7c045005e030c56c8045203e18f431d816f11fa11cc3828d8482df168c5b28579275e12049e740c3805e018c02280c307fe11d42c185a30c6208e40b78ac515962afc39e86b515ea1b8447b88bf0d2a114c2c0812f217908e6318804511fa0e740e0870d04634dc4843416f805e030c03183ff046205bc01788370462030c03183ff08ea168431b8635280108c601780c300c60ffc23a85a304722cd4118423980c6155400e82388463018c01780c307fe11d402285a30c6220dc47e948305f5030e017804501862b1455b8231087710ec56c44758af62cfc0938f7488770114565901f11fa1b7c38284dd025a15ec2c0858308a62bd445c8b5c846301142d1857b030a50120e8c3a1025a094a0c5c4f315b2018c022901f11fa499c382858126fe11d2061c04515b2062c2d1919f0b0600bc03180450186346c4b781d1229e49fc39688df17ca1d2c39e82298cfa2ad20e8c18b0b4645420c5c02f0af6049c59f80451eea06166e491d2805f01142e285eb031607445628aad005e29743a2818512de27e411485832186168c0e58acb0d6a42f44708343031e3b243a8422980c60ffc02293af2179061602281d1005e297465e8265155a26544a7818b0bd6171451782290b06430c2d1823b159625bc4fc8dc7030a3b32114c045158a29743a2806307fe17bc280925b08a608a400f8467046218c456591a3157e107e35a88f7117e3692114c06307fe17bc82c402f808a074465e806303160ffc017841f275e421a0d0c18f05ee0092017c04503a232f41cf9365008a07445178cbd073e) (ReplayFast.packedGroup 6 0xa2e5b882830ef5076e02d8ad8827700bc02d8d78819b11ec89a405b805e14140229077203e13cc26983a315a6076c145805b14ba291c15586391ec1016e31883a306fa099432480a70bd6171c2e584d305f21b0c46f88dd11d22e9c4228b1900061ed46028e4502764eec3e387cd0ffa047ca4a82ab1b9a0334639805b0f8103361a383b9047a0c9a02dc7c70fbe1b0c46f8c3b174e016c2c28c1107c203340cb8c668acf0d1c591428b83b613cc282804520ee0e8c1428707005e2b4c318828b0ae641dc1d18a47203e297415584d30f661d142b3428b8a0a2b4c14585eb8cfa2902145c70705f21b0c46e80030ae635ba0edc4f309a61414022907707460df480f802f15a62ab451f8a5505560be439688df11ba2c6416b80e1051618e4555415187b240d2022c02f0b8a17ac2f785f1008a22140ed90fb002e4fac00c804109a6011c295871700d20ae431c87e511aa1d14318945b02a240249e48af520ba269c47c8b4907be229c39441518e2e1e1c2f785f1008a00bc03486311c8218e415c90230bd643ec0a88b6d0c12408c7208b6d0c8e4fac44285c50b063cb47c341518e2e01142f885ef005e0ae43f288850bd643ec9f5852b09a617140a847299c56112a38bc0450bde17c438b8ff10ce232f238bc045197a17bc2f886858cfa18c4a2d4045805e0114342863900d11bb601d888c8d4f19c452c4693806a290a342c0451a1a18e4022466d958a2b2c39e8a8315262ab456991570d6a3ee433988f511ee043c45f8d6f1b4a19a420b885c8a2300bc57144f3805e35ea274c8b313e9136e52a8aaf285226ec1588b830b1e2c72197c72d04cf0c3c4f5413d8696237c46e8c3917ca2114001813d13761afc35e87c1065e216428782b30562099a197c7f70e4e136c64a8223065d130646f88dd17ca13045558a5b145a3b7456344c1a36a1a14260858725a9130651393ef14a909ce9418c6e84cf1054590416995062a0453e8a850e7a473a085ca83150229f45108a8506061cf435d91a8808b17ac2f78045005e01a439482b90be217140b484bf22b213a4133810b2a22134c13986812a3109ce4f083f11401042e01785c5008a0ae439485eb0bde17c4034816922b212fc27482671b661c1c18c8bb10c923cac3c3840b233e46b405d80bd22b2419408591b509e6130451d89ed28ba0dfc17b827328551306269929714920d2c26044f391e22aba133ca5514ae279c340818f1406099c94f44e9949e29f43368681150a281c133c787176105a60b4871702d213a42e2874509e61bb4383869303ee0e8c13386670f0e102c8cf8c6305d60bb407086ad0d4e1442279d15909e513a652a8a1d14ae13a497a416982d2293a394c02f01891c5e5558a9114b627444c8894b145a37944fb46ed8fce544236eca550a562942356ca23151a28244b38a948a23134c28846a79116224c5f287f50f9e26ec6f34693a0821a9ca88874509a61a4a353d30b14811a4e1bf8d930ace1ca42058d15115e199a279c5c529721c1c8208f2b081613cc1bf906723f513ce51f8a1b09e63fe43c38a4889e743444f2837d1b5513a652885c5297228d427489e6897f0c5463141698c6231f41338787150a52e463182ed297901162f885eb005e01140b484f3021a0e7c56c84bf217913ce2f58169087617ac0b48045005e2b4c2e28ae309a619c43458a112a3e290c17c872d0dda237225fc12f1702302c3ca8f8c82d3011401785eb15a617143838169097e29745628a9315061d142698631156e1a0450a8f2b081613cc5499297148d12fe0228169005e17ac56984bf0cc319f4305c631151912fe25f84d30b8a1a2c33e86310e0e2ad45078a571e561d14205856705562904279c3a3220112fe0178d7285771d2452a428b94aa1d1442c82ab057628fa0b4c707073e1e043ca8c0b025e1922022c28b02d22afc2f5802f15062a4c5178aad0b8a27e42868df9148e038402241698bd60a2c0b4843b8ce22a3a0b4c02f051605a457184d315e22b943388abd14b213cc6ca4169805e17142f5843b086a0a2c56c8ad3073e2b8c5728671139a2a3c55494071b2a134c46f88dd11ce23a45d38c3b0006229c3da8bc10c1612fc0b4460b84fe1dea0b4c0e11ade134c7228c0504ca18dc305816908320f0c5b3808909da04bc57b416990c6219c2928d4902d2091471c460b85460bac521428b805e17ac56985c50516182c5628a2f14ba2a0c3a282a512b62a4c26987070d02159c50a840b1e55182e145802f0bd618c48a7867d14fa2ad45538a8d14ae365426984f3a7de2372145c707087600bc2f58ad30b8a0e7c3c0879509e618c43058ac5155a075c55b86b3005e2a0c51789d5132a253c1cf8707086a285432481ef025e2e047d88ea70432093c229834305160bb44fc9269031e214445288bd0c220f0438b86988c170e7c383802f0bd62b4c2e2914f0c7a411c5c0827f0cce102c33e8aed14fa2a343eb8d948ae7102c333443b805e17ac21d857313be0432304c761118a1d722b9c6310bd617bc3f18bc4887717c42f785eb0b8a00bc1cf843b0eee1c1c7fe857309e618222b9cad31c4a477c48d857306060bac912872d01c232b2304cbbb15b115ce5698e2523be246c94e82a3234a2ba491288df11ba134c0018c71235d10ee21d89df123513ce597857316a910ee1cf85ef0bd6)) (q (ReplayFast.packedGroup 6 0x196e1d288848ad70ed421d83b50ad609b43388aa914b21a243458ad914da284432d8a2b2a0a07246bb92b08cb726340178a7f139a251c6ec456b84da0ed402d8045047e1c34284c39d0a11144612882368a131f5c56c426d84da291c284850d85ee27e2284c3b504da291c017810d157e2a4c5568ad30a1228bc28688930fea19d450a8ad903923cfc05e81a113f11436517802f1506134c55f8aad0cea2b6450a81c91e7e02f44fc953b01d6068460585150fd60df432d94368a1300bc55f8a9315062ab428689f888471c3418884dc84db0ed41368a16876f105c211426d876a00bc136843b15c619c452c8a430e8a0c9e15582f91bd509b61da843b076a00bc569826d06d22b64338868b15c62bc456e8a4314223d4c0e488e71e7e313405e81a113e909b61da8adb008a00bc569872d11ca237458c856b0a2219b400186dd11be2e9c60284d30c8a23a43da88cb117630ec02d86710d121a2c5728a4314224b9c19382a30e2e12443a487d706fa3e1412283b7052200cc1368509068622b41ef885d0d321ac43b18657038e2cba1dbc9cd0e5a239c45388e51196237c61d8af91cc2374c6278e39033a1adc39083b70c251f5e0e087848e93011436f878506fa4a8238bc70d06223fc2336cb05147e289c1518dea8ad72b641dac3b5018615ac5498631008a016c38b8a2f066e44041d2866c8e2f29740178d2b150513ce0e484f28ad718c41da805b008a15ac1878303061a1c0c1d2914f066e19b6632866d20451c0e4f1910113c115ae01783b501862b4c02d856b1b0a52546bf867d074a1cb446f8c3b0e2e1c0c5144717854a0d14a834703a2020cda36ec03f007625044be456b8ad60ed2336d049005e3194a4484f312a606f47e0808a8ad70a141e7833689e7319418983e6887f1a2c50143b58c6200bc06183b515062a4c5628a4714ba134c1558e3a8847171c6b743b5805e030c6bf8229076a0be42f543b5805e2b4c396867d151a295c52084d309e5030e31880c283a31a243458a04818707441d0805b018607441d0828500b6011401790c50c76108c31e856b18390cde0eb8e73142907463188337008a1e14017805b018604b42c081d10ad5030e38280c2866f18c4142c7490ad9016e017805b00d218e402d8045050a00bc0348bf3011a1c1c15c90770c761dfc58b83a306fa02440f58ecf0a42046c8c5872f00a218c431e88d312be4ca4336944711de23ec42187b51112206c8144285805e016c0348639012200bc02d80690e0e011483b8285011a0ae431d8631162e467c13d83a306fa3b3c08d918b087e199c31e840b0dba19b419b9447225a262c47d89e514361ed443486db05da257a19bc3370db60ed236eca4f230e294452f8a350dba511c47a810f1916279a336c66d14a910fe046870720ee0e8c49743d9811a04ec0488837051702240edc63715b1016e02d804508e60e8c145802f00b62a0c5568acb0b0e0114239839f14ba2fdc47d87b5199a291a02dc28b03b62974022805b152600bc5418aad011a024421f949107461c0c7fe9079206a07cc23d8ca907b22e6c28f80e113f215bc225804f21de28bc15283451a4206b221fc43f0c66051c21fc28b03b62974523837f008a016c549802f15062ab404680910e2e18c455f891b027607ac7678b9b0a4210fc4fc8dab145e42f40928bed0f8f195c0e488188e2f2adc38b8ad88277007c09d47178e2e1ece33f8a708e2f02442128b9b0c7607aa0edc045203e0a2c1cf878504fa0a0c55f8c31012220dc38b8675142a18dc46c81db06d61b4ca5547b197ca21141a58e508f4f297c51a8035288d1e668da893313722a145278a8114720d2c57482ab05f2237c46e8c9f1aea211458c86bd0d7e0cac60182d68eef07ac5cd87518a4210942b7466d955e28fc5558aa70d76262a0f9c09103d607cc044428b851619b46864729805e15bca59456b86ee11ec2b584468cdb18e4145c091011a0114394828b074652447fe90790ea219b2145c751142e0114048828b0e521ddc3a8879915d2425a3ccc28b0e5201143a88ad90ce229643a291bd11ba2c6446f8845011a024452182ab05f20b5c0708b9b0f323b3c08d918b18ba0cac1a1868b21e60b423ccc01f02a11dee52a837f147d1dde01785290a8a48b4290841d03d51d46394828b0122011431d81eb1736109431887498cfa2522394c05b0cc210ea38bc045203e2b62145c045203e0a2a336d08715b1076e597937482771074071405b84ca00bc282813b00b6076c55f810d186219b2349cacb158a1cf4269858713aa26544a78ab7078a429c81e88f5055e0ab408781e1064e1f4477b8fe88cdb2b2c562873d15062ab44ea89950a0a19b48ab8fb90d6a171c2e588f70a4a22fc43a83c71b49076e01780450276016c0ed8ae30ce21414349870311f91a4e569808d01220f8447a8c390e5a1a2c1768a1111fa3ff413e820f039228ac2f7cbe713e915ce8c5857a84e71a4c13943e195522b047dc8abc84e709cc56043278b963d3a0b4ca85149e28e41a582f90c7205a209dc1db0c6600bc282805b02760c9c08681db07c219c42698abd14b21a243458a6d142215cca8281c91aee4ac452182f909e63d4a2b9c98d139a251c74044f391be1d14a2f43e195521414017867102190d1e4928d1305d50a2e1cf828b15b10c9e1cf804503b6) (ReplayFast.packedGroup 6 0x3c02d804501c60e743c18795047e04f40e087050a11070611f84dd0cda051e3328c4681c702bc02d80450382038c0a38d5a81c70704007804511fa0d4c04784af0966038a0e0c0af148e00bc5418aad001e016c022813d038218dc139856f17360384199845908be12bc86593cf250e3504040812f06fa08dc4fc82a1145e302448a8b96866715bc04780e38b0204bc0714273808a016c057813d0c62108a0e0c13d158a2adc35981c1173609cca2a84dd01c2291c0178a831d2e0df44fc8e95212a0bdc2c0857b08b22cbc1508a2f05462e5c3f58b1905ad09ce070802f15060e84594812d1aca1b7c2c0857b181627e4229875b145e0cf45cb82190fda22ec34c41c1827a0704211867f084229c20e0c42b08521374078c12d1d9d02be0078045076e02bc078909d11f905fe047842b013e116484d410b884210ac39440f1876e003c02280f1073a3a5c28440f1815e0edc0228147021602bc1db804502fe18dc22f80f0821702bc1db802f2332003c0858b9b076e023c0e08c2901fd042e0e0802f015e0edc0078045084212cc25584271a821604093812f066603c42a281a5136e042c33b8272838302bc1db863b0c7a03c602d8045005e022c59f9033046e4d7c6c58080815f03c43198045001e0edc07880af038218dc047805b0cf22d3488c845908be4f3a33cc045001e0edc07880af0382098c01784210956109c2bc8de9080d196ea528a5a84c7023c215809f08b22d320e0c1c1047d02be07883b7001e011409d8633015d04ee84e91d51a8102be07883b7001e0114047805b005e316431b86310ade2e6c28f80e10a5202bc09d80e3250e437c74a8b3f0b02058459785a70eb6114c1be82a1010224d410c88df11ba239c45d8b19189a15cc98d8ce705ae0bcc3928262815f003c02280f10c6202ba2b7c4ab02fd03c61db800f008a15bc23080f1213610ac56c456f8cb62b62057c02f0ade02ba32dc3b7001e016c215865b223243b232dc00f008a0edc215851f0a522e6c07090491d2e0df4017808f099a03fc86f8e95212a24d459f858111be23744738b2f0b4e1d6c22988bb16323134150833f263608642b98ce705ae0bcc392918d0d3515ce6288a388983506c4f5854113e10ede0218633076e2b62239d28f041d0f1e8de91888087011402d800f05f60d5402143b78c620eda1e2c68914990ede022800f00b60bec142842522722ea21aac17902ea0d345cd40439a8201143868043005e1ddc02d800f1a8218ec38642fb802e33f2021c00f00b6011441b804305f50d4e007804500b620dc23980438742468400d804285f7011402d800f1a82265c386426b86a64e8c1aa420f94f6288403c89ea827b03c426e9001074204f418841478e0223f2078c70101e21dfa09ec12d2606021c3548b80801f003c3198147001d03c62308b07276a1d5c11786ae818718c48a8400f841e0114017800f018604340788717148d03c60178ad30186003c5418045041e2ab454980f111162afc1db8ac51596161c09e86451f7223d447b887f117e22b439e86730d6a3c3209ecac515961cf42698587132a253c55b8693214e1bd447a88f710fe078445f88ad10e60f1c5ae40c3808a016c0178ad3041e003c5568a9301e220e45658ac50e7a2a0c2c3847306fa04f415b80c314ba0d2c5fb88f511de21fc4218c9704d60e9417d84dc84d72a4c4ca894f148e31cc155832b0652392c09b80ab044637c209ec20f005e003c5498aad15062b2c2c38ac50e7a134c5178c0d11de030c9f78a5c81e32b2c562873d005e2a0c2c38ba717ca325c606874f0e962fdc05e8a2f06860f1452e82d10386072c9af90bc801f00bc1078749027a003ca1988f5187200d645989ec801f196c3a4826b027a00d4017820f15a6016c26087a70fae003c33588b30cf2023c02289f313c200bc2b981c9206642ac958400f8fae124439684d3236a0b4c0178947131a2aa496e8ed514b21e64459830d11ea23bc44588a3142221fc6a48f45115a02f4a4d8ab30fa61a0c1f182b30562003c3d188670fd2106407885148f4f2b4c39682ed0f4e1f5c31b87e305c6478417247e3874a449c00b89ce8faf1cb445993fa8f4f13a433584db916627ca260c13d09a6196c3a4804504d6083c01a802f15a6237c47288dd09822f9445b80031daa511c36e84db011e1e642c185870ae619e4506479997ca4b3a26dcba7180a2f9426991b500b60114017879925fe161c95e8c71138a4fac15983a509b61e1420a86df1b2e19723ccc02f17ca511c02d80450c6a18dc7679431025650ba32dc20f04d61bf22b9c573293509ae107803500b6011413543818c7a257a197c785074a0f3c5ee88d1213109ae3ca8c690f060e9434242678f0a0e941e788d1160d04f61078749236a00d40178ad3126626e44bc8a7b14ee2a145408a4f0cb629fc197858b0b1a099c1a5872d1aea04f435f838104d50cbe5fb88f518720cba32dc02f00b601143ca8c690cb61e0a3a4c035041e011438bc39d08e515ae0e48656876b38041da43e1949e4a3c3cc43b591be24d2136c12728d100d6017820f15a609b43388ae3148600d41f0426d841e00bc56980c30c621e9c8a8867d1482250c4e490a2841f0ed402d8045005e09b42b5810d047e108c257817f15b107a6189948926c606f40f492b11eda083a336c70d047d)))) (q (q (q (ReplayFast.packedGroup 6 0xbc36b86b50e8e46d46ba834306960d6c106868b0cfa280c52b81c90c624ac40b4410183e6040450b410b8d8a115a080c1f3020210ec017852f15c5040600780c3021607cc04787470bb608e417682f915ce0e741729371020108e6057810b011e030c39688df17ca2bd42c1920303e62cd456c41f383e608c6330802f0a5e35ca0f9c1f30c6208a20f9c0c30216003c2ed8705047e07cc2c190df0f6d07ce08580af011e480c350410b801e02bc2ed810b0e1a0c4413b410b815e030c3428747001e176c1d093711139030e057800f0bb6030c08585e10efe0d5417d8b53095e42745cd8581073a3a52085c0af0186049408541eba44e15e4136857a82171bf40178a95150a003c2ed90490efe1e0c804944b0742042a0f4c00f0bb61e0c2ce81752751030e007878901861bf20edc39d047e12bc25993492595030e00787890185042e52f91b5064e2922057c00f0bb602bc0f981eb005e076c0858dbb03d22a0c5628a93148e297426982ab0fa623bc35a89ba83e70e8c3c141eba42617820f4c0af001e176c0a881db0e8e00bc085816883b7003c2ed80af02a204948f941518e0e1dfa092c00f0bb6525a085c0af001e176c5a340af811a003c2ed8789015e042c5628acb0e7a1ad40cd811b024a29744dd898b11ee291c45f83a3292241dc1438abf20f236942299034824b02bc0cd800f0f12042c5658ac50d6a1cf40178a830bb60e7c80f812502a2049c6a08abf11ea23dc36f887f105e22fc4fc90930cea1a541a18a1508a643bc965862326ae28bc2c181ad01921c9c2778ccb15b1066e00785db0af60d3430f851e82a3042c00780af0bb6407c55f867307b229c2085c0af001e1e2404685db03360e8ca4890770dbe0a1c83c810b03e640d40a88453001e176c28f90a111be4d9c42d410b801e1e24057819b0bb60e8c83b9491050e3f6c17686fd20f2042c50b41c1854e06ec162410b805e1cf435a810b0a521544916841d03b6011a0cdc0af001e1e240e081e90336285c35a8671001e176c5378d190a52046c1a6922c833707a40468091001e176c57e8d0103d62f3c29490df126a237c4738c4d000208c44e88a5b03362912118cbe51aba18c41a58888841b0d2c50e41e98dfa003c2ed8afd0e390706338800f0f1200bc2ed901f073e4dc437e8a7f14860704849836518a60a2a0e0ca2b06b60a8c098cb4f13e903f607f8b9a815f02bc00785db29220a1c1d1808d01220d1a057c02f001e1e240988a83158a2a4c5238acb09a61cf435a80af01fa2972057c0af02622afc562800f0dc21e2456586b50e7a291c0178a830bb6049484988f511ee52a445f82a30d2a28bc22994c306cd04c6057802f001e1e24098816988762b8c297867114dd04c60078789015e176c56c839f0461042e39688df17ca003c2ed8d7502161d2a092c00f0bb62bd46ae810b8b060d0c11c40af805e003c3c485db203e1c1c8da94910c62467c0578a831526291c52e8acb09a603f61558e9b137502be0578d7f0a5e456a057c169015e24dc4de8a51152a428c51d40af89a617ac8da9151015e0aaca4a40af815e3a6c8d940af86965252022c5f119c9003e017800f00d218e4007802f00d218c4022409fa67a23d202dd21b136d01160178045001e016c047806912ba170202dc02f001e0ae4034805b015e03f43bc809f02fe431207ec00f005e0ae4034805b008a31a4071c01b0032042a04fc0af013e003c01782b900d2016c0228779074e038c86283cf2032406c69340e3805e003c15c805b015e0e9c3bc809f00d2011431d80e30b0618f409240e3805e038c017800f00d2016c04f80450c76406c15c80af074e1de407e863d024a042c25b808b08b215d42e1815701760b84333410b802e3b3c0859034824b1b5401782b90af615e48c5810b01161164092807103824b841ba8130838300bc15c826700d104c614f820c8217005c098846681fb00bc00782b9013e46d470780fd00d2016c022863b015e0e9c1be842d069a12ac8c590350af2426400e903321563d9c0e08317021627cc9948a8d2ad628a20e0c00f005e01a433182e68217383c8cf82ed062e4c8c9948af309a61ab207ed18714ae297c5ab8a4c815f003c01782b900d2016c02287850e0a2d843b4801700320a34057409f808a003c3c38783013e0e940178069162e1bfc63482b900b62ed2071cd8914f9027e04f802f001e01a4022878718d20ae402d801700320a343188769015f033481a409f805e003c03480450cbe2c5a031ca8b147e2aac4f882ab0e8a476a021c8070a29003e007804315b1003e319800e808718e4007c0af155a00bc54180631596038c52e873f001e2b1407e909b08a6010c55f841f1f71010e007804301c603f484d8459011e027a07ec00f008a038c085804280c7018c05780e314ba00bc5418aad001e016c02280fd011e42746a0877f06fa04ec13181c1169a446422f88d913f21ca431b8dab019a28bc0f4804e8383098c09ecabf084253e207ec0af001e016c02284dd06aa3504386813d01fa19945cd8d35223e2faa09ec0af008a003c02d84dd06aa350438686df158a038c556895b148e056c52e8745005e2a0c4ca894f0cfe29c421289f91736426c2a182f7031e038474a84530af63e842c18b2f117a2304461823b0fde229c3da81130c261eec88140e3815e) (ReplayFast.packedGroup 6 0x5bc8b5417f86fa39ec7d18c0b06d20b1c093812f0b46061482f83350ec615e458582551b321b64467848b05961cbc27d417385722a920b7caa5058e035c31e863b11ad05760f28813102e1e6c03f84d90b8e104c287415b94663f444fe883b10a2364209ecd9f0f3a4b5a09dc06914a504ae15b92d7024b003c52940fd86020e2c4d580e39076057a061c5a314a502fe34486710c6229b2057c6711585011661c86d70e5900d64818c391ea500be54394c71575003e01a800f0bb61e2c01780692092054415c8639015e011407140af801e00bc01a82b90bb601a431c8f410f16054479090490b8100d601a86391a1a00d2040c6390d4d00d606180af2092003c2ed80350efe52b425784b3044e099a01ac035158a030c057812515961ad439e802f20922afc2488a83001e176c54984d30102089c3bf8a5d1bfa26ec1368a2f11ea23dc2c1922710fe22fc33986751b4a28543348313038a217466282ce810300d4523802f006a2a0c54984d3018602bc562812515961ad439e800f0bb6020452e82ab2076160c11f4081806a030c0579049157e206401a802f15062b1406180af024a2b2c8248a93157e04ac1518a2f0d6a1cf4370808f001e176c05f88f7117e2b643398da50d2e072453884530432131c04083670b36547205fc0c3015e049401a8ac5159641240ae40af818600d4562800f0f122b2c35a873d015e02fc0ed8a5d02fe26ec55f823111ee187c45f947d259502fe057819b006a003c061808f0bb604ec09780fd02b604f2057c035017e2afc40c803502de291c0178ac50186003c3c48acb017e2afc39e86b5011e176c05788f7117e369422981731bfa28bc3348ab7294e526a0b9c035001e1e2405f8abf02de291c2ed839d26e219a485e8ab6815f00d4007878915962b1435a80c3011e02bc9838af5137628bc2c18a5d0626480c464936282df00d405f8abf103200d40178a83158a030c007878915962a4c05f8abf02560a8c51782ab14ba1b8439e86b502de23dc45f8697043219a455b81c901020d940f54081805e02048a5416f806a00bc5418ac50186003c3c48acb152602fc55f812b055629740aec08f015e2bd42c19203217a2b62095c6e109a61cf435a87d5117a23d411c40bf806a030c05f81b3079e18c42b6410182ba04d425d40bf8c7a030c31d800f0bb61c143c291d5006a00bc46c81eb017e04bc037861f0c420d343188fb7156e111c3d940c3806a02bc00785db09ba030c08083550bc1040601a8a93015e137406180451aca297452381e9236a2b2c562834b0d6a1d3458988f4818702bc01a84dd158a003c2ed878915961ad4061819b06aa046c0b78173025604b45cd8a5d2236262c69a8a46818700d4562800f0f122b2c39e86b5005e2a0c05785db1526134c0618a5d137623d4080870d28c1040601a800f0f122b2c56286b5005e030c52e89bb11ea20bc1a58a83015e13740808263142a1a0401a895a84c70e9488089f9145e044615281ac820300d4007878915962b1435a89bb11ea20ec6488a928187030c057803509ba0e8400785db28ed030e01a800f0f1202bc26e85db07424dc485f4035801e176c0888101006a030c84e877e8187030c08882630069030e08880352092030c21d423f84da1dfa061c101022200d482480c30e8e46d40178671047d09b6257800f0bb615e211fca7f14b214bc6844035822202bc00785db006a17841aa82fa806b030c0808111015e00d454881f314b60114522802f150214bc4e8894b2145038e00785db01c500d60618101022202bc00785db006a01140714035805e1d1c8da823f14ee294451d82ab06fe09b446f803484db003c2ed87b0847f003c2ed8783005e1d1c136837d1e4208fc51a852f001e176c2bd8583076908fe29784d305f22ba446f88dd11d22e9c5f280030f6a2c3472293bb047e003c2ed8ecf07863e2c638426d8dae0f82080c111015e003c2ed8d65044e04042f0877f05f62d4c25782678b122e6a131d049142d07ae00785db03d508fe39e8b83047e35d43a5835d0b1e1f1211fc6bd0d7e1f1211cc73d001e176c9bc4227873a1e0a106cf530875044608880c3015e08340cd800f0bb6089c0b782fb213a04ec6a082310ab2187c02892cb09562e6c16f82e121e2101a118c00f0bb6487ca5942278336003c3a385db02fe0bec1aa8173025635045e78b9b0dbe14a430f911b259634d4229893511be18dc42d420d8222003c2ed80af033604b417d812f03b6056c10641db801e176c0ed420d81fa10844ef415b88563a5c1ce80fc8223030c057810102222a440ad8a1683e7006c00b801911a9056e3178a5b1296003c4e8802f150214bc8518d1d0e8e46d42ed8f531aea271c46f88e9233e1b043628be5187621143da8b8304d61f143fb881f101a07cc32d815b27e61c140dd8e1d0f0907ce522802f09e6521a0adcd1d14b61d1c8da84410cb641cc0ad93f3054a0afc709822682230404061811114a20d2c6ae88f5187200bc01a8a768223040406180af03e60bb4187830d022205a633889f4822305a400785db0e0a133433e832f022107ce06181010d6a1d1c8da81f30a5e35d41a5867d14ae18c435341f38d6a00bc527834b1aea19c41188a7e82d3003c01781f305da08343a3870d02d244c480b420d861a0c3c18190df0e061de41d290c483e7)) (q (ReplayFast.packedGroup 6 0xb4490d84f90b7507665258a97150e27f4530853107e1054e312862d02a602820dcc7c11de60e1c15182ad05b607640dc462f9382003c4ee46238b92187e5258615801e28f2300c5611dc517de15c8a3c8bc3292c53082ab0bc117c600789ee8b6314dc2d8456780d616fa1a4c3490acd16262c489fa8bd728fc4f88c7314a916262c48a488bc312cc5588a4b159e2a5c4fe8a61132641ba2edc63b0b8718f444e864901164312235c95f016a11aa2e0c3151b32348c7598bf903ea532400f8b5a8b7b2f742bd857f0a3612b414345b18ade3f522c4cacf22ee33242b782b48aeb0ec46678c728adf240c41d810f0adb35444d54545801e2a6225cc4b919b9145654584d314f514262e48c6d16ea35ba279ce7f001e099a277cfa71491133619f833902ea312225dc37d067212ca25bc1f90ccd12ce73d934f24c512be6e08a48892336a4567445793062a22220d54114ad099e1338a788877178c2ad8520884f287c7e98a4c81ff0a8c07f43ef86b63d6a1f0c253202a0cea1e6c2b507160e9e748890286eb28f415190ae86ab030c07cc79119d1030e2ab8ce90f0e1e3439b8ba505da0c5c061835501f20dd42c185b50b461d6c31c863b0c7a3eb427f80bd250e497c5b1842b0b8a17e46b89041074e46e41e693111206241c41788a707c2278c71689e687c30f847508e310826289a1e6cdd5147a0f1e4268b9f10a220ec6cf8e19215d0e9e5588a7513fa28cc5258a61031e153426183ef12310dd607c8ce90f0e155c39b83170f1a030c1aa8051174a3e3c6638e8f07860e9c1ba83d308561014036806f01b63f242fc808d053a198c10843b5a0824c44481890910761ed479c83cc86eb148c28f817b06e90e9e7d6810980da01bc06d801d03a503e631880c38aae1cdc18b82ed174a33a43c68787018604241ff83f9076e03e46638333874e425207cce9501c21d6c31b86331b7203e41158ea70c2908ae8dc842902ef48dc1d48903121220ec3da822a821333a47c78d290eae378a061c5570e6e0c5c1768ba519d21e343c380c31f1e13fc8928d29017a0cc400e801f016a2d8c2e2864327ca10ea07fc3451c9a2462061c557174a1cdc18b83b519d21e1c176878d07f6030c5b78b630842171407f85f9075605dc1998447088246e48b98d9f25b2109c4838909017a041c08488a70f6a13f481c8583078e18345a54333876a2dbc210878716c61e3407f85f902ee0eac1fd920f017a0ccc223d0cb06750cce5b185c5084e41045b18177156228cc5308e7b068a0ccc90787af10a103fe2e283b507f61e343c385571d320f0c2f680bd0662388407f843ba082109c5588a3314c239ec1a28e4d0665109e24c89090f6a40e41e3906925b21264481882f2082104a1e6c43b147d08ae820842681ff432c61a93b68187155c39b8317174a030c74c85a3079a05ec84a40c38aae2e9439b8317076a0fcc1768ce901fe030c2db8cc71f923dfc1159286888341042148dd5246e11041d4cce124c61db2115c5b70ec6190469940c3876a0fec07f90e720f641b474a83f30f0e01c40618fc901f2005c115875b1d4e0ea2061ce9501c21e1c3c685571b72036c27e875b0c8216f42149237018508ae83680e10f0e1e3400e8fc901f2005c3ab82530852190c11586df0187111c41d890319c2030a223d041215e3e4a07fc0e10f0e1e342ab85c502f6425407f85f909fa02443ad83af19ea410421484990883240c484883b0f6a109e21390af0877286c4f28241146910a65588a331496298473d8797187e0cca1dac55706ca0ed41db4427944e28fc1c58c0888471d0454f441f871628f2209c3011c590f8652a8e3114990f66705807887873a642d18ad0876f155c5fa8b62876b155c1ba83a7811e05ec3d090e686eb425407f84fd003e16d4202436589fe449405a801f16c64b1429143558c022e1468d80b501f23a642fc8dcb096a081c89b43538ec21b3c49e434780d22a9219ac3f114950cce03c89fc865f06ac1624327905e2a1c0d682a5062305cc530430d89be3c0c5c342fb830229a42a389f085d31e3414fc75f0eba0dac49e428d86b639920d0cd830a6e24540d0428b80c2436a143c17b04e509de3348a9a84e717dc00785fa84db12342dd426789a62a22131d01d154508fe25484b50c5908e653a82318d1a28620f5c78d0ebe1d742d88f1a83d31cdc0d9c317154a0b1c73d83191466292c54389fd14c20d1459b8a971466292c15189fd150e0b1c5308345035a20ac58c879701c22f3c46d419b833603845198a61068a0a944fe85ff00d22a1ca858c3b109e236c180818f1c9e0f041be829905d207c450c419b946629841a282a503362a1c2d181b30baa076e53a863122d106ce5198a61054a0d140cd81b3170e1cda0d9ca3314c20d144fe8301031e0a9429b912b14662984152834503362a1c0d98e991eaa34942b18fac836728cc53082a5068a066c54385a31d323d543b185631ee1066e4fe8d212a1505fe5258a61146614141a2837f02b505be52589fd05ee063c07585ff0a0a27744ce817f02de298463983f1107e20ec2e385cb189a201c42881170a2a1eec75d87d10f7a10e4026416f93fa063c1b482c70b46509c3b1816f030a0c643978a191d323aec05e88510fde044a0c2c2cd1f3a036412f807082df0b1c1b485a30ec6122c27d85010ac6) (ReplayFast.packedGroup 6 0x2a6a241c73721d2372a07bc1f70c76170c3188305003644c488f83a501ee07c4331878105ca2f1439790e909050c16142833703e20f3c88f801a83ef024404690d9222e0e8c0fb82730b8a1924318878118c60bac30d86170f160bb407080b509fa191c6bf830522b5191e0078aa08c0f17cc2fa84250c0b3cac00d45bb972636722d9c55f1d5d140e1d183a5079e006a266c5f50be6006a232c03b007a3efc4b642758ed609d43b7443380361794808429f853e2fb42d9836d0ec10fc60348a3c87b730641ff8b7b1f32114431085d48757284c18b8a44870f1c4c1e0401980261e3411683430032334c0d6882b163217fc33f8a4d146e31cc5e68e3e85c319a454e4251874a006a116c7610b6635b20d2ca8d2a32295a091d1d50f0212d43c14103891613ea069c091075d016e0d780d300b609da06ec6431535016e0d7805b003a1a0c3c6822d020618cc06e4103835e08b4341878d01a619641b48db5009e016c09180b717da0b345b2872f0b7612142448451080d03761b4833f26ba01ac12840d3835e37dc06e805b035e0074341878d06d2040c0d2953b01a60cfc128935d0c722a72128c06f04aa16ec5b241a5835e016c00e86830f1a0da47b3806f00d616ec6db41038206016c0d786830f0e1e341b480d711c2155c06183ab25c23f141d7833f012202e465940dd835e2a2406e81a5045b016c341836901ae238416681cb0e5e34a427e41a586d2016c06e801d034a0b2c16681cb2a7618cc9ae41a58d061e343c381af154a0c540d240dd8d061e343c381af00b60da4081837d01ba2a920d7c05b003e00743418787058e1aa459f8fb1275e1814710410380b600741b48c0b016e4c5c7b340dd8206069418a82cd01ba3bc20d2c22d1531040e00f801d01ae23841668f6706320c54037825f04a20a842668129075e024423286af0f9e040c54f41858a6e32e2081cfdd12121ed450586811d7627ca06eca9913de29e454e86a1147a0c541708c6505960b347e2810280b70da402d8b65030a06bc0d282cd01ba54ec69986a3067d08b653c8a3d0d4227ba0d2c1af030a016c5b28369063206944db806d00d60fc20e7c6e90ee5069612f81a5039d06be0d7805b16ca1b4c3658369030a54ec31b935c835f016c5b286511e7d061602d8b650d060da40d78bed0da203640c28f3f0e5e195428141af845a016c5b28369035e0f6c303838700e21b6406c82351ecd0e1e2458487275610cc1c3460796ca181c36c848b275610cc5e246079616036427e43db8d06093c1b4872f0ac60b2c0c2805103463f14366823704fe08520d7c683045a016c5b287870f1a0da47d1833f06fa05d41ed82cd030a3e243668481091615e47c793ab0b8a36642948563075e06bc4e7863b22d646fc45084dd98c211264fa8aa90fe229b21edc33f0e5e0b6e27d84fd09161c22116c05b16ca1a0c3c3836900de01ac12a86d321d606147d1833f09ba0c5409683af0c921d5202dc6830f0e1e341b487570d523da402d8d290b6e43ac2da8251045a013c16582db0c0e0c5439786470cae023c1ed863b099611245bb405b80b6068c12886070d3218d434246998c0e037431a8f668d070da43b086990d06003c354c5a3058d1a661b4875f0ec212340a6801d0d0a35b40388ef9016e42ea342c06b02ae3d9a341c3690ebe1d84246814d1ed20954694807100b6055c0d18f668c8f04cc75383af0675181e0458089010e005a26ec369219e3e8a219c3690632435c93782cd030a035c06c86cd1df204cc0468175046e3e8a1a9c557084a346c0e1cdcb090505361b4875f0ec22df45f686d3029a486c0e1935c83e72b0c07ec00f153903d60c7854d0c25028e0858b22808f096c14e401980320a7a020c30302bd00de1b4956e8037005c26e867d0ce2516c3188ff080332cac1a94017802e317c00c863101e9006600b900d18bd005e01b86470036006400b804106323cba01bc69921f61a14885804727d6006c00c801710e2212c01b80a30f1a40240f984330c0e0a8c07e8f8683e71a14885804727d6028c3c690090e76006400b801b2046390462f829905fe07cc1c58bd11cde1db20f9c73b11d60bac737837d0eda382c5d940a38d3243ec342910b008e4fac00c80170036408c720868318be07cc4758e6f1f0e1aa4670889105d60df43b6877310f61cec2e280a311c51aa647582ff0532240c484887f0f6a0bac1be8bb30772238c1a1876128e6160c78088ec8d0710cc30381f38d0a442c00c8017003639bc7c382a30d0a442c1c5869921f6011c9f5801b0032005c438884b006e360c07e883b11c6240c6878b0310f607cc60f889088670c5c80b40478d0a005c00c801b0d522d2421985ff0032006c00b80470082120c2b186828d533dbc00c801700361a1421946998032005c00d86990d061aa42ae86310ed11aa600d8017003236e2350c0eb199232bc149469b854603f22d8c5c90b611a662ab8db88d270e2c17782a305191a160078cf68d0701a467b4679810616b41308b1a8cef157c2d68eae8cdb13fc2448cc68b1317fc54a89fb0a6e162217cc2f90d8519965438587159d198632d865f94ea137c2ff8f83058e299a32dc00f14cd09b6699826c83eb07d423546438cfe299a316d10d18c918961be8d0687e30d9c9028709067e3a9c3519120870f013c22842db8912))) (q (q (ReplayFast.packedGroup 6 0xd0435687e4845718c43f383e501fe030c0348f6305da18dc0fe94e30122023413f842f0bf2149c8fb80e1068208aa3f4c6310fce03fc0618069154a1e1c31b81fd29c641123f3c0c30c6201a454e831719b6030c318806906eb19cc53342bb947e289c151933509c22f5c15d40ff818618c40348f63069e03fc54c434f862e336c028821521e209ec1a79079010d03fe061863100d228f431883e5266a0dd43f280c300d228944f7818f019203fc52946ad80d21e8c91b83a9120620bc35641778c620f943f28f630c66030c5ec878709661f5c0348dd519b60bb42ae8177272e038448389090a42229c3da85c519b227ba1f2cb4506320f923f2c0c30c621f8e0348a7886eb030c31880691ec6079c31b8633049a19841ba8a788cc3030c7b1863100d22a621bac0c300d2016c3c38a2513de2a7455287e306ea19cc33043758b8a0c04743911501c22e5c48a83748fc72a9421189ef0a86260449d8803120e242445387b524ed1f5e5ec878700f905ae3c3816a8d5b27bc51286ad14791f4e4f3854d14a91d5e3af8d250ead0f662598a51151627b45118a3b07b20ad219aca61066a27f23dbc4b3144a29e454c8dab14a51ece1c28a528f6302ec04347af8f0205f43bf47a794c20a9451947a3a1ba2a7a3d0c31905991e660078a0a8f2b280c4d98a128ef3195c31a8bcb0ec507ae0f5806112611dde4f98aa714821a84546855d084a2e9402781c28ee7288c51285c9001e28ca3b4cc571fb9070e0e1851e8eb701a455147578eba38443af47518c6e07322f3c5e706de0dc45f687508bcf1e242f34751927a2c6a2f3c75f0ec21b4c49e45e58bca179a3a4c7870f061e04a4184b504e51d16a12876c8e532a1c527838513d63aec50383190db6336c9b645e78bce006a38ecab10a0a056a021c04310091a3e329850085833ccc1608067058a0aa41ac8f268ba70c5c3998737093b15943c840a390a223d43478b83014506e617b86c10a62240c48088b11076043c5f28b3d093a174c5c1810b0d920ab41578b231e4e2be40dc864c81a7023c0694717930638bc51e4701a09e1db2302c35b137d111e1cc8d04885317a42f68519168218120cdca3300b627f42a184df0bfe10a40cd8315154a18c431e92e10c7618e42e0846b2a763b3c5fc83ad811e02441d6419b89e62a5c02d85ff033510a626f8347868e29d403e8ff4868f10d40d0c6312375066e0ec816f1ba101f603e8a3303362a1c8718a4b0ac6030c54b8013156227f40758429154a4eac74c83fb017a0cc40d0837d088d066e03e8a3300262ac426f819b062e06cc52589fd0aba032454b81a101d612cc6fc82b91ba1066e26f807d00262ac455282c7033501f618c873300fa24fc543407d8f1a2ac418c8cdb152e016c26f84d30a560d1c6e8807d0db605ba1a3c31919b62a5c26984df068e336c02d81d90db7319488081f107ce05e40e283ad12520a2436d86668b731cbc0d944b986fa180a0f3c2b90b72016c51282b903ce2a621f2ccdb00a1079e12386ff057216e4089878700b6160c55284b913de0f942a1818f0e46183445288a10fde2e7c5cb87010ede038418b81e68e072e3419d4701856a28f225cc5c513de150c18080c90e022a7425c8bf30cc233fc3188a9a8973063c4438ba70fea228c08c86d50c26012425c8a668e030324180818f0a8626044e0893b0b9e1734374867314ce15746408a3d083e0a8c727835906ae1c042758887174e1ed445187bb2abd1c0639190c916e51bfe15c85b902261e1c02d858304ce29e417dcdd107c905d619f833902ea0eba089c2b902261ccc18b8a3c82270bec15c811317b21bd6533853f8ce62a72089c24702260ae42dc805b0b06099c8ac86f513de32e46618a2285f7091c08982b90b72016c2c182fb0a7d1bd65138a8b13e23c045968ba28a7f0ae413383e485f70ae42dc82470226016c2c18bd902d60b4c552841f05f60f965128a99198627ba17dc7230ede2a6466a8a6682d731ac0b583a1073e006a0b5cc6b02d5091e15c8a7882d71e0c86885f50035044e15c8a790b8a0ae42dc805b0b060f943bf82270f060df41d08b53048e2a641338a2513de150c39982ed019230cc43e8887174e063c58c87f50f6a228c0898465000205ac6c88613077e0d644ac42478b8a2f6417d82470e4e149c5128a9914ce28f44f780e109261b547ae82d6848f14fc4438ba70fea1ed445186f513de2a642498b97031e1b54000803b02d628dc1df8d910c261eec12388108deb278c51386d5143d14fe512853f186627ba1f2c2b907ca2a9236bcab10dab130c07a43e5857216e402d858307c914fe74684ea85f72f6417d43e59ba228947d28a990b9e173451e82ef0546107c5ec8a670a7e26044e0893b098627bc064818f1c9e03d460a835911560f94a6246cf8cfe2a6a357c0d5010d1ab61518cd68d47268c59f80868d33459c4014235846a0cfa342d34d159514e629c8a9313f214ec538468393fa1b8c4fb4551898248442a885290a3e175c34144c189824932341c6312105154690884250aa227e4541854714e119463a885268b8719f454d4443a75e0f3e31e80888117110c33340898c76021e043808b0112006a090c1210afd0c1654b800f151107de4248a5881ef07dc31d85c30c620c1407b8651079e0c5c02881be8ca318c40078649a0fe) (ReplayFast.packedGroup 6 0x15ec05d84530b8a02f41ea906501b6145403141d982de24044228903107607640f18d3706562f8c4938a4505620f2c37541e3949e279c52a8a350d4229420ecc1d9149e29542848a5083b334dc9b68a3f0a1228ea06dc4b30e520ed435980da82df165492b401f811201a40bf801d174a0c6400782c7044e08dc3c68335034a01442b484290af6046c05b87a1068612cc1a3801f0b2a103a00fc901108a222469b8cee803b02240348227046e1e3419a817f001e007c0d2801d058e02840b785290e5e257c92d953b0af61714256846709021d8c1a181d920c21104988890913261ed4a9281e308aa44720ecc04f09663fd406681d9081602e499b416f809e003c04482c7096601a45e28ff51d124564205933701722ac454b84f302dd02e605087cf0eee1424a5f40b5811201a411382370f1a0cd40bf800f034a0b1c05080e1017202d42bf857b06ee11ec2e28db32166146c5d28f9508820e0417690612622240c41d8dfb19dd069600e800f058e0c540d2846b017216f45d241a5801e2fe45b69071190905fe19a82370f1a089c0448069001e0b1c0bf857f00b215e405c82bb034a0dcc7358bc925f10dce2b48c8125f106960078b6b034a09cc6918e0909050aee2e2808900d2003c16380a105762daca7e8177aa4a19fc0bb42bb896641040ec91fb2622240c484810f0faa1ed41ea84d308e505fe11b878d001e02241638335044e007c034845306e6528c23384ad095615ec05c852725f2199c0ea81f109660e848fd82bb06861d8c358817f076b1bac06d8a8087430224034800f058e028425991fb0e3a199c0ea82bb0b9209b41da43738902376a19ac089018908de04480690c621d743b08261187a0224034800f058e18244a686d9176201642458487066a2f6411b43358112003c163860904b72ec45e241d989e6076211bcd27032217ea113c089035f0f3c03441a5801e36642bc40db952227dc3508a4481ab022400782c725f1022600780a10b46022465a878d01b64eac7c78f550a52158c92d8453034a1d8c35881af17da1b4c06c80d5274217146cc932d0bb645ac91b88031202241c45d88a70d2a3a2a0d7c0db2756158c0288089196a168c0d287631eaa496c24086d904be1cbc12d82171789069606d93ab0ac601442d180891eaa496c65a872f0eb2069432b81af275e4ee422d8087034e084c5e241af8b46496c19884dd1a4a3c8ca2c41a582aa0974164837281b7022465a878d0b46003c97591411d32331c08d872f0ac6005402880db080218c40d78f1b029640941b9825d04b218dc10b8f9f034906be2d18f710ec506968ff8d59246e1ce206dc08925d63a642b185a322823a3c02c85790c56168c04492eb1d32158c7478579196a1e34663805904e612d400783ad0b8a450400a872f02360f7c26f80a11ee23eb417287630686349416781ab01b62b245558a5b152227dc2ba8a4481b7003c25985290142036c5308b87066a27f452587ff05ee03ac032884681b74c44480884501b6069452b87ff1481036e48188b10d661932044c2270f1a06bc2d1800f0846155c0448f5511520cc46cc8f230bf641c41d080db1efe1374035833d0c6e08da1d0c5a3003a0e8226ec0db1efe524a044c2270846158c29480890f1a168c0509141024e04bc3148e8f0af217141e78803120e229c26e44238b4606bc37f4089835e168c37f800f044e1e342d185570ac629d43398ac30c7a0222050c0a1001e46e415c86a90ac6108c2b8874122d51aa6050800f22ce46e4354805b05721bfe27d941d1d3118a62008bed2199113e51687411465108e050800f23720ae48b386a900b6507c050800f23720ae48b3863d044e1e343548557011302241d0c00f025e2cfc7918d990bf641c40b04227801e1aa415c87612196113c82f40a18e461cac3d184230282016c3c380a102d605442e283a121a217945828a251512089c3018731147a27bc294823f031e29e417484c319490e863d1842302821e1c0508151073e0e8400d84b10efa0e742e2816b00b628945448a3d05de1cc433384570a5207544cf41518f0631a40a883a100350ba63088cf9194d08fe3c38c20844f282c31886811535079e3468a66828336b455140a18142108c54e87870ead02863d184230f0e04cc51e805b144a2a7437f8a790dea089c54d80a103ce1d8433f834314ce2f64544874913de0df459b40a18f0e04cc51e805b144a0ba469989ef01421e0c3c090e50b8a17946de8a8905061c2c1a1833c814327bc02d8a250f0e0df41d0839f0142006c0a084a9047e18a42ad8a888fcb093469486d3135d1bfe54e86f5153a108c3c386ff14f21d5e5bd83748dff1e8c211878709be30a4113c0ff053e1bfc1264133873a089c3c084b529061c3485b82831dde0d041b680b902651bd633a8a0a8847108c55246ad94ce19863468a0a8cbf1ba4649427f909e2bba136d3350926286a115c60904da1d5a0bbc65f14c503fe07f817703fb008400f8cdb0aba107418b851f0a4605ec6a24177818618c403486f481ff18cc3f380ff0c621fa43b2822b02ee18dca7141778c6e03fc66d82071ec61f9c2ae81c308421984061863100d207f40bb808d04fe0d042fc954c84571f9c07f86310c6e538c3b2822b00a218c43f383e501fe030c0348f6303fa3444048808d04fe06ac21785f923ee)) (q (ReplayFast.packedGroup 6 0x11ce1db84fe8517074c145893088d7279c21fca51076333241d885370b9215ba216c42d0827104c3d1443394be09f40078976885b18e452c8633210102063a18765010246e2214c1f105d5109e2ae8ba5009e2f6466e8425038618748264423871e34ba20dc6f1071a1db217ec5cf05f9104e00791b8858f1e24163900f081f17943c143ef824a29821ecc63b0c7a4a1a1e3c2d3078d04f65ed813c81c70bbc07140a7856e029a1eac76507b104ce007813287a3438c36d43cf854a104a1dac2a321a50c36282830c85d314dc17443a18eca1a621c0c6710f8d0dde9ee84e086e70c04302412982523fb206bc8770039021e06b8086825304a404340fb81f6021a097c12f010d02de05b8086811318b4318808883f707ec2fa85f318b60dda0fdc1fb06e60dde172897b26a90dce1d28c5a83f707ec210936683f702447f0837301f60f9c04381c90c7607ea1b9c0510122023c7f08e691f3e07247d782ca869f19c487c400985ee0324004434791ea21fc4a889ee866b1dac44f91ee865f32fc567409f944a2a8c51e809f12410c369f092990a26305c07589e8858f403c1d2843285771bd454e429d8cca2ac214dc67115523ad44fa42878fa6293213ec7d917b6297a11ec43f01820f444ff423789a614bc24f42278ec6195c1a1832e83fb171440141e98c660282071c0e31f0907660e9836b165634a43ae41d38ec216dc6b641af8c6600720cdcc0d0d2605fe2c18ebc82b706ac72440bba18613ec27e914107f61c2205cc01f02b60c6405c801d016a003c0ad83171f260c649de92d9003e467c07c81a5177a03ac05d415b803e02d439b8563118d02ee717800f22e502d600f801d001e02ec2b0883d0169035668b83ce819b19fc76940b5803e02ec2b180510ac2155c00e80a1019a18f4017800f034a18f4028919f01aa08440d588f32182074c037815b02ea410405380b482ef19fc8af415b801e366404881a50c763eb425d842d1152056c33385830835035606a829d012209f423f40d5849e467c00781a504da01bc14d82591f5a05d425d9041016a056c0b783ef120202f45f285010b064b3a017c317005d033605d801f03aa07c42b085630aae14a400e800f014209b4066817f034a03540bb8a3281ab003c00e85570ac2069405085290ac609b4066817f0ac2155c00e800f0142066c41c883b17ca03520d2c589155d0356481835b01aa1d3415a838b26b21aec8af419b85463efc79c830c82ff09b45248a4b095e249c4b689ad148a279451f8a1b148228dc51d80db0df21bdc0c78aff06b623d447c88fb1e0a20bc08788a70f6a0e3c7138ea51c5218341e08f590fa216343e0879f036e08f415387ca819b007400785610aae02840bf8a49095e286c06d80cd15fd05fe2ab800f003a1584050817f0336069456780d5061a3ef20d2c2a316a1066e1c58a3282ff056c5b982a3146205de4f18a230b62289a0adca33159e2ac41ad815a81b728fc3118a3a81ab28cc2488afe819b23bc5cf86a513fa2a5c5258ab10a6e142a05dc01f003a2e94007819301731804a6785992839022618b8cdb0c7a0144017ce4917fe095c0e9401f8112003c163801d014200bc05c85d30176007c2b281e88177467c05d80db019a035206dca5f24422a54a698a48819b410405a80c906020fba05dc0bb13f502e600e919f0112003c16380a1264a02d406680d5017202ea06aca87149e1eac1c28700819b2aec769905114ad02ee4fe868320a2279a05cc0c90cfe0c0421340b598ea414c519402f835e0224034802f0ab6175c5e78fc31a2500be00e800f058e1e44a7e8bd902ed007e8ac801f14be27ec0178a48814f2bfc1ad8493196d007e8ac9041003e467c94880a706a2289c81e8a22814f279c52a8a1d257a461c71e408986322e945d8800f058e0074044861b191900be8bb802e81130074007883c803f467c00f8ab114c213cc5258acf0cca410a00fd19f003e4b0c4818901021e2f941ea91b313f62924017d22120aa2a5200fd1770e9a23bc5cf801f0b920a3c77d8a54803f28ec5488a5125261b8c600401d803a2cbc19a802f06de007c0e2917a803f013c044801d066a00bc2ce8069001e0b1c00f83cf014e4b8428385c1211a54ec2b48663019a1602053c335003a169c0448069005e003c163859d003e3edc31e9159056e12cc99b8bc5014e02e42058f95099612a404884b6814f066c558401f803e0cd45e2402f803a16742c1808900d2003c16380a7005e02d4820831703e218ec1e78d3917ba0d3c1d682871a2500be00781e9150e2ac44fe807d14ea28cc017852929ed02d605381ff003a16740078089058e53f42d380b514b626c452789e714aa24ac4b88a1d01b6150c33f92690176240c7ee8a50816b029c00e859d001e022416394fd0b4e160c03480a1016a035405d80db14c64d2c4f58a7b041e3b2c07a40db8cfe3e0a06ad47f23f6134c6f0816e817701a40fe8bf3084a157426885e91b1d02d61be86030965029e00e859d01a9018e3468a4c803f02247fa8068803b02240348659001e0b1c0508227014e08dc3c6833502fe0694259801d06322e94294801f086a01f466d8063023602dc0ec83430f41018e050800f01120b1c11b878d00d2089c19a817f034a12cc00e801f00fa0c6466d816f12121ed4481810f10762e9429480b50afe) (ReplayFast.packedGroup 6 0x7be70f8a0082130ae4004406d8ab60e94674806d0c2e16ac2d78b6321ce399c77284fe80db0e94674878d00a2156c07e8f8f1e3e02f4198844107a61014036806f021236347ec9287179e2d8c1db843b210a171487f8bc5190218e40f7826d233e0844494824f067a0024820846b2622240c480882f17ca26ec7168a3088d72b3c7e98a3288830e9478f8f8f0ab611040368fac88833ecc7ec925e881f4254a5a840509fd0e962ad8ba517890e7e151873b0716381457f425b8d8226ea0a8c7810efe0e7c2f240fd97a6110407e85650f16096a07ec40f01fa1e2c0a883a3074a1794634801a82a311040a89041081e18e400480fd06fa1d942ad856109e6159400785f108d628ec51c8a37143629041f4826d068a3c2a235d04101424cd47d58a88888318c4207415182a2103e007853f088103f620780fc8883159432d440f8aca003c1ba40fd81fa1e2c207443393de032453c440fa1a2103a0a8c78b02a2366c2f243ef80124bc4060905a872b19bc55a4365871e358a12ec5e31ff508b62448fac83d73eec3a741e38aae141c1b241b9801e2a7a0dac12f0f6104f631d80fa8277177c2f1801a825714d46be412598b6199a06bc5ed0bd2006a031cccf10590106002800880330e2c020400994a6018c2208a5f01ae10cc00c90310e9623d409d8009146a0e544f38a4f001e04942b28c810a0e06d2092ca6100c6110452f80d708660064818874b11f2229c47a839513ce293c52a81930a8615746508a50803318c409d40098276006452f81250c62279c0318a4f01ae04ec52b9031001228742138f30824b04940318a4f13ce2944298921505a6461c00c843314be0bdc09d892b136225c453084b3037100664f382d300c6293c0958a5107de29543c684b70c6608b452b801903d62872095c12b13ce0b4c031813b1ec604f42ae8bd9084a1e1c0e18f99009e18c431c801f0f6d04f67b18a55025604944f380d7149a1b5445587b511422e7c452887f05a6018c5278a610966165475d8a5b140618cc18c8a572a562872095c9e705a6018c06b813b0e6e1ccc3c6878714aa298425981e30aba293436a88a1173e165426e4063827618c44f38063143a035c49589b112e24bdc12e8a5f086604ac2b08bd31902298451a869b027a32c470c8a508257018c12e8a5f25a24bdc50e89e701ae295409588fb0f6a364444490e308f5097697b89e701862944a398a5507de28d4871831700a24bdc0618a510276018c39987370f1a1e1c12e8a5514c211ac45085c9146a2e7c651802f0c82296a12ec9e701ae15842b1847f14a9018e12e856100c60c6497b83db0e1d11ee09284b288870e240c183be84bb018c18c8f9904ba28d44f38a5502760fbc52883530e1d018e09d8c19149a110c52a84c3050e097406b806314062e942ab8a51024a298479a85c911422e7c31c92c280c7306403144439832124a12ec44304ba13dc283425d82760c5460c8051059a0b3c12e870f220224a45ff44438276141c221831509ea0b34167825d2186294a21fc63d0c76021a06bc0d7149e10fc2b0847b1902280c06b8a4f087e07fc3408a5714a63b5c387447b887e035c527892b136225c451a84d50f1a1e2c52f8a6108f6287434980bd0c02294a23dc0d7149e10fc2b08ba5140613841ed847a89db190404344e1887e035c52784938ac2124a26ac0d7149e2e5421fc125087e2982235ca6114aa0d54235447b8d02295a21fc76514aa035c52784d5149a279c23d8a0321c60d5421f8a3488f729544f387650ac604ec3988791183207fc027835314a20ec451a831509c211ec1e18a5289c3306418a856308a20ffca7344d581ae293c52a84c3086a1d9409d89e7050e063c26a835514a2172430888a1173e3f7426ec63914b5124e5d2870e81af137c06b85ff257a1106529813b086f18e400e40d789be04ec49589b112e2295421680d7072a159471f850717a6279c5d28a5f146a264c2598a6114a6132c5289187242a14c40dcc4370372137221bca35027624ac4d889710846106c1d48f4715f21b7c03280a2872b04ec387863114a6056e31c80b8822b13b47f5811481af287452a813b125626c44b880d714a2156c5ea8f630c76298452f8a53179e03840ad8a3509660bbc748815e82b704ec31e80fa81af279c2498a4d143a10b4180815b14be1e3439980d7062e28d482080eb086e0d0c6558a5281af110406b8a5282b7279c50e830100a2293429684d309be04ec49589b112e2163c529800f14c21fec0ad88f502be13841ca894489c3003c53086c909bb18c452b415b943a04ec41781b502b60dca249c13b0aca38fc52f8a53001e29842658a510b1e2874216892b136225c424989e7060232040da88f51206057c1b0894509a317445f441b5943a20bc1b986310369132e212926c8927294c0078a61143a24ac4d8897109664104a7489e68277124c09d44bb98ee303225bc01d14a512ae07d83b68953114422684a507fe38cc265865700de1d42249ca5923f212a418c8a1d095629440618a5f25a210cc24989e714b2049451a8a61096612be374886f0ed912ae24984a9063241044f38a59146a0fbc52a842d0ac22f4c53084b30dd21d121f7c3b107dd12a660c91d889272964871948a8923351c481810f116a145c3f98c44890f526c241c6370c6a021a23fc6d51499))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc3ea40d180ca03d403e80d109b903de0b992b881a303f4525874701a2174c318885e81bb0c9c4fe40d181fa068203ec0f500ca03f4089406580da03d4182807d01ea1374115806480fb01940dc84dd001e028c51e84dd037201f403280dd06320bb40b5800f0dbe02844f780d10b06058c54f85630d6a28941ad82a31d823d6a06ec4dd03720194051800f02d601f403686df183240748ac81f913de034617b82ae8147140c301406581ea06cc06e80f7001e01f43a381b900da137407a80a11326028c26f8c1906360adc318919f01a20b5436f8a9f0dce1b9403240d181ba151407b4065853216342c5862f1276260451e89ef08ae14dc068874d06ba1f043e683891906019442840d18a6e23d447d87ef10761ed4068835d1c290b5603e806d09ba151416a89e50a6e07e216ac00f0dbe27bc157c00f0a6e03ac0c78a9f15ea23d447c8065114e3d22051c0dd132603dc007807d00da137407a80a11532003c80e915909e61b7c0fc82af0b8a12843c2862f1276260454f89ef08ae29e41be86e700ca028a157c18513dd07e652280db13ca490c57a40f780fa1d1c0dc806d01ea1e445bd81730bc1037603e8747037203d406e800f0f222dec5fe82b92899037607a8aa509ba1b7c07b407d89ba03d436f80dd00fa07e416e8aa2845b140c88041f981ea044e55280dd801e0074567407d8dbe137403681b91546037403e8b1719762c443c3856302fa1ccc13980910962431c31d84a70c7a07e410381230896044c78a840880fb03740dc80f500fa53cc76941b980da08b40078a89070e08b400781b900da1b7c26e82d51546299c15784390ad2098c2848737243a0c6435642af870e1374036822d0372003c5338439153e1a341718a0a81a303ac17b87c50f821f743e68ef303060abc06880248873003c47a810f0fde2a6451e89ef08ae14cc69682f7031e10e408b43878dbe1374036822d03720b5400780f509e628f45448a9914ce2a8c54f8533098627bc22b82f70d1a063c50582e311ea23e403288a706fa2e62171d3071aba28941a1831901a90b5600780a10e562c5c65d8b110f0e17141be817d0e6609cc17684b10246199c318805b03aa15a454c82e30e4e28f416a883f114e0ba62948ca50fe227ba171ca990ad22fec1718ca5147a130c0c782e885c727944f182a31e323e120dcc22d001e299c0dc822c85bb2c5c5888787074605f4399801b05ba12c433341b989ba014414781b8845b03d453a822d04610a3e72481f1062e2ffc1718257125108e605c8aa4845b03d426e822b89122a920dcc00f0cc106ce3cc8a1882d7151414740dd8c621372036c4dd0c6201b439b855d01ba01b439b855d01ea46ea06ec00f01b901b626e863100da003c26e86df02d603743038bf282d701b40b584dd0dbe03dc18d416b89ba18c418c838709b904962ab8cc7045a13fa036c1250372137407a89fd02d606cc674822b0c6201b2115cb851a360f6430b8f1e836703d426e81b9024a27f40b5855b03663fd407a81b9024a27f40b5855b036608e20b5cacf0f222f64674829d15ea33ac23f412589ba03d436f844302d60c640928a750c622f0a092ccbb0f0e2c5c58887af18d61464092416b89ba138465d816b0aae18c411544e181ea13da221cf630fae110c7fa41b981ea06e226ec0f509c2003c54e80f509c2003c26e4509a60e2a7a221c04f06a50e1e2138bc481eb1b8c91b80f5142618c405c850881eb1b8c07a8aab070e110c28385650a35110e37187650d060c2c28a87ab0a162b1c4e8894b13221bbc37880a1148a4c3c051883b0886213c5f28b83021614b42b78b248a5b039c54f8dfb0211110e3718a450a162b1c28a8fcf00120ae428440a386160a6442880a308862be21c3c5150f561b8c3b286830a162b1c37786f118ea2a7c15c800927a20a940648301035a3f4c61d884f070d145637180f515561d94341850b158e27444a589910142158439b82ed0a5a145463a933f11f61ed429a83ab07161a4c5df8571820e444a29ad2370d0218c472e45158dc603d455585610e6e0c6450987650a2a1b8c07a8aab0ac21cdc18c8a1307b6146a296d2370dc603d455585350a5915be1ae86c71aa914d654f843f0c0114b62c186e301ea2aac2968508871f0e3c0c191128a5b533ca0e8600870f1c4c36286c7070e3bd40c18b2481eb1d9407a86828a2b1a0476940f58bfe1b8c2858ac70eca1e4428a8a130a5a31d43988bfd148a4c3c1d88ebb152221545ec846b114e3c9470380f48a5b1b8c28a8a130eca142c2ff8791158e37b43d58b7b0a371a3479245158eca142c2ff87910dc62b1c0ff8bb118ea37b43d58ce90e662a441d883aa8a170074284c6e3153d08ae3c380fd003a08aa27bc01d15491386a018ac289bb1b8454f41b983722b2225bc63f096d1356a708ac0896f1904351812f088e15fc791801b20e215da254c1db237511fe36b8a7488d7155c2ae855b08fe4e14235858709271a34506447f88fe407401184898c6202d223fd01d0c72008a23dc639003d11ae9c2868d140d11062208ea70af615fc256801a888304b45a143e186620f82105c0cf0016082a21dc3ff0ac612a219ecd2906de0cf21d2c3a517da03641b885010caa0b421d2c4830a0210049dc424f849e0cf669481cb09060b42127cb6517da1b4406c868f2409) (q (ReplayFast.packedGroup 6 0x11042b28051051d110616189d502ca26941cf89ad190214a40f589bd0c5e026c4ec873b138a12e4221439f8c5e07ac4de809b13b202641c583b501d626820f5c62f013627640b289a5058627540f589c50ab632045d289ad135209b41cf86b5087318e44e843b585de0ed20f5c62f0136276439d8165134a0b0c4ea8099087232045d289ad13520a8c1c582ef04de0d6c42881eb105e160c2c382ff137110e62ff89d90c5e1d9416189d502ca26942ab89a1137220f46f689a8813718bc0b289a50586275403b807500e6015c029805501362c7c39b89c50a5211044d4805b13620e143a18443087226f2221c099013a0d446c08c6c88830b0c4ea809b163e112c4dc84410885112e4e2862f0eca05944d282c313aa0d5460c89a1137a01441d8828f1359110e0b289a50586275404d87370a522c7c4e2862f0132027422189bd06a2184445288ab021e1ed414993bb01c20e2c5ee89ac888705944d282c313aa01dc03a807300ae014c02a843981fe336c1b1cfe50cfe26d204dc62f02ca269416189d50136025c04c82ed06320c5c4d489a1135a0e2c15183bf10a21fbc41d89ab05ae26f40708f6301862dac4e289b90302369a161c05500ae01cc03a807700a60d8c03b807500e6015c02980550c620b0a1c9c55507fe25fa1c1c33d0a02100478d82d086c719f47f243518b9218ba183c7410edd0b0e3388dd282cb01cc03a805500ee014c02b81650cea374a137c35b255909ae03489c084970fcc27d416580aa015c039807500ee014c3188164841714a44e289dd252a4f642e4846b137905963408fe482872aec03691b6827301c48478c4080db01b403dc63300f62aea059c1d9196901ee31c8efe80bf1564265400b8016137c5f2873f06a201ec3a78fcb08ee0d8421c8c3b056e02cc0a1802b027207fc183800500be0e4a09cc0b302862f947e586c10e7e0d443a783611aba211409c40b386460adc3a38be508963f2c3608eb12345002e5f2844b001601ec541873f06c62b341a8874f18760a9400380b308860b0a005cbe500f63f2c360873f06c20d446ae874f108a050c0058a87000e04e6059813924c209bc0cc8c79104502ce0158be51f961b0439f83510e9e11dc1b08d5d0872211415287a90f921ff4407882710b206ec13780b302c9002e0a1802b17ca3f2c360873f06a21d3c23b83611aba10e44228c3b054a0d8c13587c90fee207c407826f04160afc18381bb001605960cc816484172f9439f83510e9e0a94221414397ca1cfc1a8874f1f9611dc1b08d5d0872211461d82a511020b0c184802902861ea43e487df104e110c105407b8872211461d8be50e7e0d441528fcb0e9e11dc244830317122da415f805f04961ea43e487fd104e357413780ab023e01ec1c18895273d09be39f8351054a0cac930826f11291226225864688c726544a78afa889703dc5f28fcb08c6261a157c463055e2a942318be50e8e03f42254463801e03dc1578463157503de157874709121244007863100d2158431980f689232f941a88d5d1c69122661d8be50e7e0d44152873705da3f2c3a782bf0b0602f4318863309fa01a435a8a9e88ff1044248446397ca49ca225c26319f50bfe39b84fd05da354a157cbe51e6e21141c2881b0272353c23b939f054a390c21c8c3b0e7e0d44157802901561f243e287c1104e1f743fb82ff11020c04067844389ca216217fcf3702724c1c44a807b023d0abe15f82c305fe00ac0cc87c916020aba220c301134110e65f283511f96357436089d10c662722207c63325d510260078980870f430c9b282531d2a2d8a197c3f31f6613fa193c63f010d0c462a789fc860b474c710857e85c7120c28042dd959a467431880ae85ab03645f642af901e06ea13ed4210eb904860ac81550242118c3d842398b3240fa0edc12f0afe502c22041b3aaaa2ef47c983b125b1037606e81b303b608c631c80f483b703740fc842703b619240d98109132608ac15c800909660ea4480890917ca1ed412d834b200d042611589fb065e292454a876d120620ec5518c73021108ae84282b904f907e631880dc83b72ff424e8506837318c415d41b390be18cc03640e981d22f6a0d0c18f0616045a0b9c55721ce148c0bd840e82d73c4c034411386720e6c1cc801a81d30ae484240dd80d20aea066c38b260e1e74687406d89ee03a40668a33159e01b447a835b01b903a607b80cd14662b3c56486b5014215841ad80e91902292c15182ef1eb602f40b940e9943203a442f40f78952039407b8a19019a28cc03688f510fe0a747b98cdb0b722f6207bc68101d22aea066c0cd143239e40668a1901d318c48fe40cd863208e455280cd18320312066c1db047101b6066806d0471033642f806d80da2a1c066947315922b3c0749307146503a60368a87019a15841ed8a75174a08c2066c06d150e13dc06681db01cb1e445bd40d1809e10ea066cabb154a02e4a79407d81d2039457d406d82261d1c26f80f680cb03d403280fd00fa1d1c0d080f700ca03f407a80a109ba01b4564807d01a205ac51981b314322e942b28a750c6203320d9c8fb0f6a019407e80f5034201f40688fcf0621068607a806501fa028426e806d159201f4068816b146603f431e863b010e05ca0b5c0fd0d6a4c1c1ad82a305de23d47ad80bd02d605ce3008aa482d7) (ReplayFast.packedGroup 6 0xaea226c4c30e6a422a1dbcaa1014218cc54d863905c10236048808d04e50cce41d89c281a30ccc1db409587fe113422884a50129004e061801301a1078e25083f903c512860f186370955025e2db809687273a7c1c9809797da025a24ec06f0acd124e1ec84fc8923021c27e444b889627ca242c9ed0fe22992017c02f21c6014201fca1b007e288a1a4c349034111de532867b151d0f762498a6887473b5c551420987fe123424282091d7109461d18250869b072475c414fa7ae28ca047c599069a119c251808f029e189a1a6c59923a10c160978304836718e40bec06509210486090801a82f327d429e8a8e825b27cc29e8a8c80b305e402c8021025a02340d9817d02c106ce09681b300b108e606b834d21cd06ce1ee858082f318fc02c412187360582078c98f0e95016609680590af608e49c88253001e0484078839b02f211dc32087b10c7213d429081b305b9048609680590af6168c9c8800f04a603c411c81790c821ec427a819280b303c40be817b26ca048402c40f1811e03c40be812d068206a409444918dc62b1223bc4770c6a1242090c12d0676094c22e9303024201c2248c6370c6604a2244c633228111de0be808f0c6618d40784465825e15fa231c64722c906360c6818716fe01ca225c3b1154d110e07281f883ef07dc547403d807a29921e6c3590de5009e1e68a248033009c23140038006009c00c407d8006009c03e40938006009c04940e38006009c071419b8006009c0cd4349804e0d22160c02700060b020aec003004e0572220c003004e1a4a146c003004e0a3221ec02700061a6a080c003004e040221cc0270dd910260018c9487d7009c77443e58006009ca7d439f800637ca1b1c003004e3ab20f0c00303c10d4600180271bb90bfe001802713b50b0e00180272799057e013800302bd0476013800302390a3e001802707d509be0018e3684d7000c627420b80061e6a0d6c0030f3d0686001802715f105ae00180270fa1059601380030f9904fe00180270a4901fe001802700fd02ce01387a88137009c3e4405d804e017204cc0270f8902160138b2280e7009c3e04057804e000c3e1403f8762278a01ec3b113d100ee9458a5c80731cec30f40038166000c33e8994800700f44c28039000605ac4be8057007500f6105897501fa159471f899d133200f40b28988807b082c4ba803d1dae260201ec16b12fa00e400189790dba14c44b040398fd605ac4be807312da00f44c2803912c100ee01d803f0a2e172404c4039807200ec0c782f70a6e045a01ec07312da082c4ba816b0bfe03f42b28e3f133a266401e8969174a259406e83db035900f6013838b10562134477803d0076242c7e38f371a9e0a8c177835b076a20fc09f808508ee0afc403859309ce1b72039c8ef041625d4135807301fa159471f899d0a0e32044cc896903f2353c360898880e709ac4bc87eb00e62634105897502d625f401c803b130a14ac04d8969062a25840d08965014620f402d83d0813709ac4bc87eb0076026a135c7eb041625d40b5897d007200ec871856312ca141c4b0896904d6261429b81a084d7082c4ba896511de03f4009899d13321a0479b89890b061752059c0b31311082e039898d0cfe18c44c4416b816626240b58bd912ea082c4b08073131a05ac5ec8975007a00e401d8bb1011225a4674896d04da25e415185471b89082e343896482d701cc4c6816b086e26020b5c16b130207ae0078790835b1a044c4416b8166262407e878d0ab626744cc81658d820594340896482cb00ec6408ba512da38bc4b440b380e618c44c6409d8aaa388a03ac3ff090613fa039c07300e9026e5cb896080e701cc3348988813310244ce407380e619d44b2407380e625f432c809912d20f94243809a813301cc4be8409133a196404c809b80d2260204cc0ff13321cec01d855717c23204176896d08ca0a8c658883906b6160c61d82fe80e701cc4c040118392004432b40979d72071c694407380e601d6338899480e7196403480730ac2166403a407780d215843c6816a80eb19a433989891d5e25d2039c00f133a01cc44788b7007a00fc374865c80e7003c4ce89850b9200ec01f851700af14dc4b04055862631941ec82cc80a71dcc513402780aa014c02b807300ea01dc16189d50136374c4e08069004e025c4da8ed7051d025e4e082c313aa026c0348027299e0f7c30080bd0ac226840d689bd00e601d402a807700a6015c6e9809701320274208853b087a21b43fa89130231009e04d80b313b218bc4d081ad137a01cc03a805500ee014c02b8dd3138a0d4429b929511422e7c01340b3934206b44de82c313aa27041b1801d01661e344e2862f00e601d402a807700a6015c04d8dd302ca26941d889ad21c607aa0d6c09b058627540b289a5035a2764061826a835b05944d282c313aa082c18c89a9062e26b415189a105da0d6c1378851109e20bc5f282bf035a02f44dc8cc70b063cdc317436381360b0c13589d4851f19a47f2420b85862754039807500aa01dc02980570136374c66d81eb8ce626d204dc62f0eca05944d282c313aa026c4ec81eb137a0a3c4d48ba506c62714105835111422e7c651843886c70b0c4ea8165134a0a3c4d48ba500ee01d4039805700a601542b2863106c50a3e0b289a5058627541cf89ad1902))) (q (q (ReplayFast.packedGroup 6 0x17e425a9136804b00940b88a6713de039c54c819b013e29e43b2878701461f5c5d880a681cf009404f8a79022e2a6c07e878d163e38fc0c8855b00da2ec418b89ef14ce2a245128a3d07d23b641518c54814f2a24512823f1479009608b8a9b013e009413180a7144a2e942b28642814f045c54d8aa3013e009413180fd01d22c0447d87b511de2e7c47a882f10fe0d6c0bf8a9d00da29e42c8816313de0c0471383731eca0e3c1478a3d0c063b6420d837d0125027e4f780a7013d03467c780d1198d029e0538a25063205c40dc40a7822e0adc0bf8a9d005e039c544807f147a0a8c08b8a9b004a24ec1d8806d0f0e18e455180a1131e14242c5858d014e23d40db81b10faa1024039402f8c7a00ba073c0250b06030c2ab8cc7154602f40cd8c810e6e28f41768c9d105e18e447a850880ff045c54d8a9901fa15840368b950f1a2a8c84286c1174a32045128a3d083e0d6c38b8e2f10de039c20d8092804b009453c807f013f2dec0b88a6680ff009453c807f15461e34061878715322a240368dd113de045c54d8537031e18344508b9f0cd23f7454e8639153d01fe08b8185144a009453c8a9b12761b044f7812311f61ed403f8a9901fa15840368c81060228f420f84410ae238ba03fc02514f20614512811702fe2a7409188fb0f6a23e445388f7117e23d441789ef15361b043a3893b06b60c040c786d51b220f04533863905220a5c8718a9f00ca28f404f86ab16ba0a8c8138389036208946b0826b104e36c424d807e83731cac6528736830b045c54d802514f224fc321402593de00945128319030a2a8c0dc8b1f153106e60128a25030a2a8c02d8319022e2a6c0cd8bb10e6e1e1c036867f14ce15741e88a89076228f20cdc17f1539061608b8a9b05c20094512817114ce2e942b28a990336063c26f855d04ce2a2463d8117153624ec31c822d014203c451e88f511f60bdc0c281e10f6a172c2e387bb02d5066e0128a2502e2299c5d2855d1512159454c8c7b022e2a6c0368dd10d820f245d7417f822e09da0b8c1170d9d009649d80c9004a14a4298854315122a6407e8f6300da2a8c2208c811479009608b8a9b0c8605c455180c9056e137c08b8a9b060205fc43e8887174e2c643fa88350f6a228c799819b1512099c0128a3d1f4a1e1c3c682fa804b0c0406480251b060ecc7b2419b860224ec7b187d719b62a6417e8317031e28f420f87bb0c260f34135417f860205c455184350192045c54d81ff12763c042758a890e463d8c3eb8cdb15320c5c1b1818f083e214445289030c26340c3b64171819205c478084eb15121c8c3938cdb05da0d6c48f417190fe23d4091c11715361b0449041178372045c51282bb14ce046403680fd1532048c3c38aa3174a0c640e4893f0aba3f845ce8a79151205c41a184450cae18cc16786b1014202f43a9416d8c6e066a08bc1e913de079c51e8123023201b43c38aa301fa2a640b68a8908ae14dc13c811900da03f454c818f05460bbc091878715460d6c47a88fb0fde20bc41d87b5022e306c16c891d078201240d581d5121e282a0b6c11900da03f454c81230f0e2a8c0f38a3d054605b453c82ef0aae05fc453827911ea20bc64e80bd09fa350c2c186d514cd09e6319850882ff0bbc1ad88f910661d3c0bf8c9c83cf046403680fd1532048c3c38aa304f22a244f781e714f2098c25d895083cf046403680fd056e155c6408a0b009e10ec0f342798c6209e453c85050e562a743398a67194a3064874809484f3048c08c806d0f0e2a8c07e8a990b0e0d1c6064119823206e20dfc1f90ac60ffc04a84510c423e3a08cc2890c6e0464512819b80a205c60e483190426085c13c86311eda326c6884119833629e41448a6702322a8c49d89ef00a210cc2208a3d062e0b0c0048171037e14fa0cdc28914ce04645518765210a27bc0cd83171902121c5f085290ac228945448a991ba20d6c706837d0c662a7c69c847f1539066e144805102322a8c3b29085033628943188b44833727bc51e82f7083e24ec151843d1512155c702819a85130464551893b051228941698a3d088202f46a1843285a70a2451289ef02322a8c18b90e32aba29e46f68a98851327bc08c8aa30eca421418c8ba5127e557466d8b9d0a522a641318dd10686063c676411982460464144831903920b4c6bb8b9c85a7299c15dc6731bed0a26091811900b61ecc3c68a991baa0a245448c6d12121ed45058ebb13dd0a2608c80ff1416079c07f81f9039f0cf42ea4119823203fc50581e701fe004c0fc41199bee289437a872b15121d94091878d1ba22a6432281ff051228f418b8c8113de0464452890305d2073c53c837d1bde37e208cc9ef0602063c294887f0fde043c3398ca514f210cc7968ed9023216145b387be8513048c3c68a8915320ec44f741238e56048c036828905a60e2c3188a9d05760edc37a86e901fe2ec43b68457074e289215dc12300da2a8c8428631153a0a244f7838b0dd21db433a8a0b17622fbc5124289857628f2091c631153a0dd407e8a990c6227bc0c784a10efe1e0c14486330e1a2a741be8a89057628f409184570cea282c5d88a25076a402c55187e514f10aee31882ba894318c42e282bb153a1bd41ba8a8901fa2a643958bb10e6227bc22b8a251bf219cc6528a7886eb2f641ba42bb9f4a) (ReplayFast.packedGroup 6 0x20bc42282bf065247741388167015604dc08f4025804a2a843388df70b85036e2e293a11ba1034627d84fd07f61abc038407d8b4618fc0ed407589060e0a033cc190ac601d418d40498e8e01dc0e7843a8073012452180392a35012601c8a011c3e00e40248cdb084e0c6a024c0490c2a01f4318806680fb036c51f85f7149600e450080d113c9019e0338a491496036c51f80391402279403e805b01a328d43a184b322de367a03ec0391a960c6c60c4067807228043a3801f1472039470f4049809201dc00f8a390ac200e45008c1906360f6c3408a40809307bc01cc0490072292421b8a3c8073019c5208c89003e28e43a3803903c22dea01cc04900ee007c51c85610e62019c67780391a362e1430b8492807301dc00f8a390ac22e9450d80fd1496279439b82ed0072019c5208b0111f61ed41c788ef173e28ec20d84d1034201dc00f8a390ac22e9450d803900ce290458088f519de22c4360807d0c9a0f7c9b58a3c80fb01dc024801f147215845d28a1b06b6279401c806714822c0447a882f1c4e249c41080fd149623bc5cf841b147623dc45f81b70362082c26c87d5054a089469d86391489019e318804987e2012451f80770ac22e9402f8a1a8093019c1f8807d22aa30645bd893f0ac60bb450d804901ea2922024c58313ca28ec29b85ff0f0e292c51e856301b600741e18e992756118405e8331057a15ec0248273184e01643f58b9f093101f6033858307e2030c06883f10aae084c524406780ce29241f885ff00fa03a42ab8207146e312c0338a49007227940dc88f9114e1b52103c21307e101f60338a4907e2279403e8a3b0aae081c2a68a37042724fc50d80f58c2a03d2103c3f10aae27940c78067149200e4676835b174a286a03ec9e5031e019c29b8a3d0c1a003c45084cf1495019e2ff83f113ca030c06d8a3b0a6e019c3918a3d001e292c59c939880cf27941f880c3147614dc2ff80db1486019c0c7893f089a28da033ca1b13ca0fc40618a3b0a6e17fc06d8a43124e09b40c7860d114a2284417810f173e0c34289850f16f6158c20b84150f0e292c388869f004a18cc03e8e99148202f403341e18c2a1e420e6c099032e31e20d2c05f00ed066e0e68eb8822f140405e822681eb1d1c02f819280ff071c75c405f80be158407e806d01ea251c03f8a43088202f47718a9c80ff01fc07a8ab300be15846408baa81eb03d407e806d00fe0d6c02f85610e7632047c992d9071612ba07ac07f08dd033605c802480ff18cc07e806d0e760d6c02f811703fe15846408737033603d42ff86b5019a41444f2800902f601fa0cdc3ab261e27dc437939681ef03dc13f411780be03f403680c10012045c0bdc5610b32533c2448ea90c6e04ba080cec10881039e1c580e280bf1f8c00fc19b0c72069402f84df003e2f12062ca8d147628241a582f5013d02a605482d680bf137c06280e709be017c3a384df01ce03f42b2817b03c200240368101277a28a4360823120a104063a384df01ce03f42b2817b03c24b4400481fb09be0abc480884f01ce03f40368747045617fc10389f319021b041c2826d13ca3b7c4c58c230202444a103c0e701fa01b415282c3060200b4785893683f70024060806c82f72e9406e40e781ce05ea0fad1170999051e3828707028e006a0f4c4bf099a079c18a808917f23acc0fd81f483cf0944215910d0a4d007e00f802483c3137c0c2417b89be046426f8025057218e4004806502f601b42c392da83870f7c27841bf80ca33c4078411f823e1fe40d041b9981a286a0bdc1a5004a1d1c007806d09be05ec0d29524818b0314012409385e2270c1c88f571dbe024a0d2c6310337137c08c4191803a009203bc109004a10dc03b4185857200920bfc79117b1017e02f802482f70ae40bd80dd07dd05ee23d806882ef0d4c68d861919b9042608486fb02ee04240ad8aa280c7018c6fd41778212465208cc069004904260848a730c6245b2084c0e702122f642ae879102320ffc27f91230c6a18dc9438b628233039c0848bd90f222b3c08c805f80be01a2084c631021205dcaae8565062e43a40df873082ef05ec0739177155e04244fd8a950e6e141c8748a31012a01a454281771e5905ee2b1875a8213039c56781a509aa0e8c08441778b06175413140e9804a03a43a381ea82e318d409793c481d3039c0744163941a048c50440e980da03a4348806502ee00240b1905081d317140b8817b01d21eb46e840e982e203a409181770012058c007806d0e660bb485489ec82f705c40748123081903a6074817702c6002473b905082ef058c012800f057201b4398856327b605ec0b8863302ed05ee012800f00da0ae4398856327b61ccc17686e302f6048c742818f02fe036c5fe83171446282414c885282ff048c37180cd0ee62ec43468a0882f70094007806d0dc60ae4398856327b61ccc39d85c502f605fc06d838b0eda24049b98aea82ff0c5c1ee417b80da19cc8ba41719556048c54841639cea1ad43608e0302471724074c06d01cf003c01240a78cfa04b2051c21304ae085204fc6c105320c7a012c1170c92027c53c819b01ce2a640b88a67004a01b405183170c72336c5ee8a9f151203843b440a3804a01b40b88a6713de039c54c819b013e29e451e86a11512157466d84250a46070c28f817b040e)) (q (ReplayFast.packedGroup 6 0x4c0048077069603f403683850072264c155892d10a220ec3188f7680fb019c02d8561016a009403e8507013e282205ac067016a27fc31881a4816b004c004807701fa01b4033805b01ee20a204fc013001203f403680390556019c4c9807706961cfc496890d078e023e3188a8e80fb1584a6784010b323aa477180130bae18cc0474067978a016e02d82ed1831016e2b087370026002403b834b01fa004c0338315096600e402d800900ee1cfc036809f00fa031204fc0130012019c18a803905563e6402d80770e7e03f40368177078e3f3c6c3407d80fa278450789c31cb6096a03ec73f013e3f3c4f9833310a1019e02d807701fa01b4009800925a2306417681fb0e7e27fc5148385013d017e092807680b7158403b83db0c62017c76840598ac607e2025c1a30a21004e00986450096033402c8e1700271cac009801782e6081a009c04b00b6005c01c838b0096028405a890312022424417883b17ca1ed4009807d00ce02ec1518c0d05de0d6c5e88f8517123f7c12280e30b0621bc0ef8351037604040b38e848177012c8394067802e004c03e804b131e02ec49f80668177005c009804b131e01641344013802e00e41c58013016b016402580a1272d004e00f824712022f946aa835d175e05142c1804b01422bfc45d8903116a1d1c00b803907161d9400980bb016a14a42b0856301d20394aab410388962a32072c01300b2005c01c82ed0632039423b8a0881cb043c41d838b061a15b439389e1167627d205ac0b50e6d02ee2c1876500b2004c02580a1064641ac5158a2d1452288c49186970baa34f450f846d082201cc9f38c44816b016418c80b50baa101a05ac0590e31004e00980b500b21d5205ac01300960332009c013030901f600f8246802718d431b855700264a1c27e807d010f1694012407d80264a1c03e8071004a004c943809d00a2155c27e84ff00fa02d402c804b002e1cdc1c382390542538c13d865304220c6a009c0b50aae01645b185230f6212c404386af085e2dec60c83ff0026448c05d800f01c902ee757849d0b7e0824081819a816b155c02c8637016e4b0404e847280b7064408440598c62012c0c8810500b6016405a81850096028408480e9032a158c012800f017601b431e806f00d606fc0278801065e160c1824195816a2f12082c04b00b602d4012800f003a05fc5e2405b804a06140258599299e18f431d830480b3061402c8561004a10fc771405980b6005c0c281730f22009402c863d19d210fc31d8105036904be2ab807d09fe04bc20240b5809618c405a80248097012c0c240f394420bbc2b983cd0152364406787db01e505ee3c88173801e00920b8cf0f004904be1e9817280971904025812f0049040e2468102825f08cc11780590492430c00d84ad0c7e1192025c04b0c82009431f812f0681012e02586410c7e03e609780248097012c012407d8aae19b2025c017001e01641d7804b05020cfc1b3845d2111012e320807d02120164007837d002e034c1d7804b0af618cc31c80f9024b017c9de40f98c8201f402c800f01f209ca025c00f00da190403e81090e76160c2cc8ea706861d3c4778b9f0ede03e40744017830a0094007805900da005c31f84b70c72190431985a30b321684861812f021208bcaaa8253088e1cec19f837d00360d0c1b392d917e24ef47068bbc802f00940c2801d03d60c5402583e1002e094c861913c802f009400e8185002e05c40f5831500960f840928215002a0bac0d3812f0c762dda025c1eb062a009400e810902e2005c10a80a1030a003c036805906fa0e6400d804b024e0cc4300812501d2089c109812f0c7a2dda025c01d02120284007806d04723c8c2c1859901d2012a0b8c01703d60c54012801d021202840c2800f00da01640bd86370c6218d40f1812f02e20df41cc91bf003640944778cc11e4505c631a8637025e05840468170802f07ac8748315004a00740c28563017601ac19780170c6e18c4711812f07c202541cc8238802f08b4012801d0212003c0f58185062a158c05d806b04563f6430080a109fa160c07888f7117e06a40d3863d032a263c11d821500da0164191834126ca0bac19c80150686096483688ff2702005c36f826519e6173c2e681a11042089434b8394845b009400e8109001e07ac0c283150ac602ec035822b1fb2180405084fd0b0603c44778b9f21d201b41be923105be372c29080e90edd08ae0f58315030a158c01280bb00d60cbc8748059025e094c1cc82df002e1ec479184f91fe507ae0c28c070e66009400e81ea844f160c025c04b01e10856012801d001e061418b87370e6615843c8415982b20dea015c0891fe900a6014802b0589084e1eb8fb30a01082e0048a5c840f01b4566420186221cb2068cd2901a107be1818f3c83c31c941ac83cd057e1d9c75141db86d23c6c3668412825314041c184010caa4ee202bc35b0606310c3968d750b1a162c46e8c390d7e2e7c0af808506ca0e3402b40ad8c7218f431d812901f639a417540a9815a02a20e7c4830ca64c020dcc33d08020b8a0dbc2a90359015e02b85cd0341015e46f88dd17ca2e7c02b876a82cf102440440d1849603420a8c087064104de125849081c70d6c07182a3040104ce16484fc823f1e24163815102661e0c38385e481eb0d141528851109e) (ReplayFast.packedGroup 6 0x3a46e881af021100be0158023002600bc00e803380b600fc1ea402f805600e402c8027002600244168901001600ba00fc82d12121ed417783450066240c087806301da03bc1bf806522b2134c00f403f802600243958743002d009e39580170056008c00e803f00b1007e1f5815c803b00f4009805b004600740138173003e042407f94fd20ae004c004805b00b2008c015803920820074013817300da12cc00f810904da012407f94fd1b564472024c1810e8628844998a63041e27ac1a28855031e019c43788a71b42010607a8ce0803f00ac01c806d002600243a184b3004e1414011904100b2007c9688a2112660bbc005828d1072213c480839701e5009e02d817306aa00f200ec1730046016c0098009000a007402d8354803b0464015802300b6004c004803900da1d0c2ae84250c72148c28f80e10b8a009c00e817e805700ac26f81190056007c03e8108805f027c084402b808201240178a7f011200ac6fa8a06805f05cc0248041002601b401792bb004628ac02d801300124624428884f105e002c08480c3009e101c21d8f78805f016c020855703260104017804f02ee155c0128023003a0f0c9d586331d1d012601e8317008219645f081188083010408c8049008201640098009004a003c0368065003e10dc084406594ee27ac1a2805e809305cc02d802300a6288c0208a2100b2004c004806d113e0014481810f052603845ef81188083008c01e90e3008201247be405f8e860e14706404982e6010401e90e300da19cc00980090e8601644f48a652592488a020c03d005e008c515803d005e01040f9402f804618c40174041802600243a18059151e27d495d9222807b016c0b98041004700f402480cd0092008c0b640498046019420340238092008c0328319127e2ec45ce81c900d235dc02f4049809e008c03b804903f101de0b9805b0885008e012803d0142019402d80130012003c011801d00da24fc2b181091832263c1768315007212cc04982ab1d062f944dd403d80ca00f408c405f80b604241318cdb00b6007c009800917ee23e4453805913d6063c8ac80e90c1900f601e85630a0e019401e893f00ee024c01e893f132601dc032805b00260024145878700da12cc3a1805f232d024e084817300b603a400980090e7e024a03bc63300ee00f418a8c1880ef00f42b18641026e24fc4c9805b0c7e13b405a80b9093a003c03b40b9802642ac7b340b58b46009201ec065016a00f406186330c8252dc193812e807b004c00480b505161e1c036874300ca016402d80b9007a121c31f80bb066a241c45380c114da2a3c2998448818302d405c828b0f0e00f424394e4817717146e7924509da3d5201ec013001201b43a1806500b2016c01c84b3007a465c481883b0ce607da05cc013001202d4145878700da1d0c032805900b6533401c8093007a1a340b140b582e602ec05c8bb1016902ee67480b980b605ea05ac10900b603a4032801300121cfca66809380da004c25989930125017e667805e81273d7c02f406580fa0192033c2f7031e0ad44818907121220ec45387b51eae184423887bb08aa12f41a4406580ca016402d801300120424033809314ca03a44f6854d090a228c5f2825b0c15024e02d80b5012605ec5d840b580b60c545fe8be103d21e42049c99302e601de084801f00b2016c009800900da1e443988ce908d62e444f54067884e042400f806500b629dc0bd8b7a80cb0094007843700ca019c282805b107a03743c892a480cf01b402c81230a0a004c00482ed062a00e4031821b018d019631880250c72016c00780b9003a1e445bd8bc480b305cc02c8067062a016c009800900ca2a2c2f5883b12061dec036874302de18e48cb406780b6024c009800902e60012032c05b0126283400980090e56019451380770126019402d8a27141a004c004806700da2bbc428884f105e002c4aa8109154e027e0d7802480cf01640498065063607d40a381e70f09019639580170026002402c831500720aac02d877b01262834033830b0e86027c0328ce1120620ec16b80e116d6397a032c63900c9027e55490b10cbd016602d805901261f3a02cc73700b6024c50680591cbd024e02d809f01262f8453d801f021201f408c409382e6019c18c801300b6027c05a810901860ddc4158b19173e002451393dd062e00e40368743012502d602d801300120c64513800b109e20e418b803905da02ec55380670d82246405a8fd28177027c033805b0026002439580ff02121cfc00f834b14f6155c5f08c81174a0bb401c877b27ba289c0058839109e3a0c48c8207001e09e447a882f057e02d60838796813f05cc05a831700b6555c04f801300b602d43958025021a007431990e32a4902d604f805b1516004c004877b0bd620ec481817300da1d0c8cb409f82e6016c009800900da01f408480e9113e2404005883d144d01f631c81908083004c02040779552005c57786e92599019e4f8805b80ee007c07e806d00260024395805b023218c453e86c10366414202fc013001200e41558f771bf611e4755405b80b615845d2805b00ce017c0ad802480cf00942b080131dc6103ca67405b81fa01b4009800900b60304414807d00ce027c07e806d002600242b089e10e6e141c1768039138620ec48186330f29027e2b085070a0a)))) (q (q (q (ReplayFast.packedGroup 6 0x5f42ca86b90d6e2dcc481882f1c9624e408e419d80820a8c3a080690d7e1af4062815f01ce11044178e4b033a032c1f2418d903e099411241018d6201d40808211029b068c5b241358b8a077a080c03b0416104c060804900be0194034837f02020104136834503d2191435c86b702e6081c0be859516e6240c4178e4b1a6204760ce83e4820307a402f820b06fe00ec20980c1009201d403286b102c6016c2f382070b2a240c4808845019a068c0d387631cc6077a060c1e900be01d403286b102c6016c86a85ad040e031c2ca89031076040427d8401277207a4358816300b601d42d6806521aa081c0638595120620bc02f883b020213ec20089090f6a240442287410d6e1ae4322804104da3f1c76d80bd0ec60104034834321960eec1dc80c1058a0a6409a81cc820316b42a9804f007e31cc6c1820b16ca0102077c10125d902861a2820a80eb005c0fd80390c6207ec01c86b100ea08443b28067038d01d603a814d0012012403282010416017c3a0876500da01a435880ef19c2240c4808e4b108a00c4050811d0686019c3af411d87221d0469b83290442090c11186b7035a063408e85cd097a183a100c20b03f600e403a814d020e019400480490e8201b40348ce1070a240c48089090faa21143da84d7027e0ca419582430d6e063438d83bc827f0d0c1a2956f008103be02d858701dd006609f801910ea55d20e3c2130499053601f816300b61d94358814d0082019c86d414d80ca07ec01c816300b60c04036818f0eca019c3f2820b070a0d1442b817881431ac42c180a080eb00fc03a807702e6081c0fd803900da01940a6820b070a3aec4268b9f186e05e6318803c829b07ec01c81c7029a05e410841f986860d6c3b1805a838f01940b9814d00ea001410581fb00721ad40fa805a829b00fc0b98049029a0104103806d1bda08520a6c17303f600e4358816300ce053402d407582c605cc0fd803900b6071c0fa820b054a01040e4807483eb019c3f241c783f6016c0b9872700721ac40fa8041054a0a8c105805f0402071c05081bf03f108060208049007e01b410090cb0ec6160c7888cc301fa1de432b83f50c6e40b410dc0f90f610806036821b198617140d886370402077a10dc5830cae0fdc23e863701f200920fac029009207ec02d81730e4e00e403286b10c62072401e821b0416019c0fa421b840e2d941b48f3f0b064ac405e80c709d62ccc61b414d829a07d4105421580b61ac4152820b00ce0284109c75f0362432a108c16300b501f629480291d5e01f2107c63701f1082622981e2840318d407c41fb8c8a07a20fcc1b100e1012e19f8ea7009507de2e280fd0c7a18ec07d80f483eb0a94020875f1e3606c43ae41f383c6494401241eb9c4232a497481de82c318f431d80f9011b058404681de83d30194359803882c71ad40324089808217fc39686890d161b0c0448163143e27fc1c98a2082a30adc1848151001627ea0f3c41324ad047e1ce811e804b15fc01241e38af200920efc57b0049076e22f802483af168401241bf8b520092093c127004906d622d80248363169c01241af8bba00920d4c5d90049069e2eb8024834b167c01241a38b3a00920cdc59b004906562cc80248327118401241918bd200920c3c4590049061622e802483031d1c0078b0082ff1d1c0078d6682f71d1c007874e80af1cf402b402d805a0b0209cc55f027104a619e8128812b18c404a417986d2093a0bbc06f054104b6096803882df125c034416d82f200f20b3cd7f0091058e8a7804082bb2bc4036415ba80e00f20a8d4190415051e9598206828b2b8c024414195ca0102097c1db001d04661818118824b15f401240d781ae0092091c5810049028e0f88bff014624a469c4119861e278a086c03d021319cc02c4107807a041633a807682071bf402d400980123b0a080c00902a103fe00485fc81fb002423140f780120b7201dc009007503d600486508033002400c40f380120e02077c0090d0903b6004853881d300242a840e580120a12071c009066d037600493be819b0024a5440c780124c52062c00926a1030e0048ad6818300248f540bb8012470a05cc009242102a600491ec814300248b1409f80123fba049c00903ad0226004896a80fb00244cd407b80121e3a03bc009142901b60048aac80d300244a7406780121e4a032c0091589018e004831c80bf0024523405b80122b2a02cc00914e1013e0048a92809300245414041801228ba01fc00913f100f60048abe8073002455b403380122b62017c4d30b0e1d3c67688f511de063c0c3887f021e2e7c24f84eb0a263b1415a8275087100ae004896e805300242604027861e2de2011c00921be1434523400f8046050400791668047009400780230e7601ea011c0091596007e31c863315a90076004916080272ac4100820680131cac00b802b0072009c009800906fe007402c803f003e2144481824118da27b200fc027005600e402c82ef002600241a2837f003a00fc00f80230b9a27b46c8886f0081008e00e801f0056008c0098032803f009c017802b00720bbc0098009068a20bc44081b106fe20ec0119041057e02a479c802900b200f40ff801d00b6048c02f882d120224243da83cd003e137c1cf84d91bbd00be017802b0072007402d8102805f00bc00e876500b6) (ReplayFast.packedGroup 6 0x962808e8f004902462d681d301a23a3c0a4809081a307cc0f1861b09f902860ec85ad03b603aca04406f81b205c403785ad01b2182430d816d03d501be06c85ad00de076c3b1406f9a66011c2d680d903b601ae035806f091614041988fd90e0501ae0388255067e044c19881352121011e0b9804701b209b4068805f018e081c03581b9009d01ae02082a3007e157c2d689ab107220ec61d89030b2a019476d80bd00d6028415f40d181b206e40d58633014e04e446e406b866201ac0aa836b1fb20342035d409046a01ac068413996322e7c0d580470abe16b406c8edb066200940ef81930b8a06bc00d81d1027202046cf41d183b63a9a0d5c0470abe03640b840a7814e24d20b8c5ad09f63b6c08dc331041d011e06c8047018e081c0dc80d90082017c01f804f1b0620ec481859500ca18cc0724047808e18cc06c826d037203b439688dd16322e7c2d6811b03b604e40408d9f0b8a077c0b6c1e3066205b208dc04701b209b40dc80ed0e5a237458c8b9f0b5a1d84a0480eb027202046cf85c503be05240f140eb82e2049c7478091a246077a023c0d904da06e4076872d11be211446e85ad01ca011c1a181db082612cc0318bed0eba07ac08d81ab09662e7c58c81390b2a03aa031c155029601461078500808f039406c805100c616b43b0876303d21b4c0f5833105b6140430d83f90caa078c2338091008e085c0e841eb83be083c89141db8b5a432c0f48b591e2e1e9401241b98b5a3fdc0d381298662077a075ca2d13ee291456480eb261e0bca06cc1730252036478d80670b6a07ec85a90da831345ac1c291d88307060c0c4413993fa06e45254137826e13f2094c0d9027204a20dcca6118e62a5a094c1b901b302d40b981292812036414581db03d6019a094c173016a076c09481eb012d083e0128e2103bd07ae2d6855f09f904a605a8129012d04be09780f68253076c2d6855f025204de0f981eb09f504a62d68b650252076c2af81370c7a00ca0edc0b5041d04d60ed8134841f1d8c09480e4840b0e2c2ca412985aa04a20dcc0e503723c6a0e6c20b068605f422a884d173e07343b8413986de0dc409c4201861e27cc33589f483fb0c3c08641fb8ec22d641b481f281bf019c06f41f980ee0c2c01f418983120bfa0f4c1e9066200940ef847d224507a627e85010c3611f40f141d580be082c01d904a839b02d42ff87650b8a019c0a841aba7be0cac5284149816a502414a814902db3a3c28040b38b2e02cc44b412f816a1d9403387610eba0d0c0a885c50ede1c94097808102320cb413e8bb9089d05463ae876104c2078c0ef8b59104904fe3198060826b06a40f141178b06078a086c67d13e5030633a867100ed02960ca85b2812f019c3b0406180c2025c1d280a5023203ca052c061012e18dc7f386350d5e2fb43b1834307fe195c0d583a5017a18c405286770056030444181408183018404b86371fce18d43578bed074a18c4052867707fe019402080fd022e20ac5cf8ca3002d018631880a50c6e003c060817300c216cc7f3807d01ee0cc491b8635250e043409a806500ea00f4027806d08064e54012413581ee003c39688dd173e04d4401410d801e0bb407981d515b623741728b9f06fa4e5a079c041012b0c0401f407f89020092030c631014a05cc04a8061032a18c405280c102e602541ff897301e61cb403f81cc812b160c10381950219018617686370c6a04fc7119287016e18c405280950b06030456d82e703da081475c86b100c235a419f815111be0754338816c82a3003c5f281510e9628c20eac141185a05a209fc583018205cc31880a507fe14a42af80f7021a03cc03f813f039b03dc46e8b9f01b60e8209fc29b028103ce2c180f7021a1ac407981190e590436032805b01fa355a079c0f711be23745f28b9f175e45dc1d040c187fe0d34241850103163f8a052c5550c6e027431a92870a4217141c9848307fe3a742c1800f014a1d9491b876b12022f949a18102814b05cc07b407580ea07a40b1805b014a0124318803d0cee0422052c6b100ea03040f4816300b60194052810d027e05cc10381cd01ba082c0d180f30ec50736358807503d2058c02d8065014a04fc0b98207007a1b840d1876301e6082c86581090e820ff4264848f08a606d40e682190d3a18dc45f81ad120a07f20e6c20f068103ce01e86e1009e134c67089011bbe19cc02080591e360ff4079413f8c6207a208ec1a30ec5043609f81e902c6016c03a810d098e068c10586b10ec6432c1fe81871ad504360b9820702fa029403a813f098e013c269816300b607a4358810d19c224046ef804127720ff40c3848e821b058c08e805a820f068c0f140a583d2030403a80a50bbe4d9c2158421021902960f480c100ea07340ea81070c620292083c4250ab240b412e82eb003607b408341d5818207a40ea813f82f207a2088c13f0221073603a80c102c6016c03281e9039a05e40f480c103ab01d42ac902d0a4507360e680dd04160df4103840b02f2109420e803d186e19d438d8903121201dc45a87b50c6e04fc62280fb07720754a38417980b219cc0bc41cd84a243920d6c0f903bd0676780803e823b068c03a4101835e06a400d40c183d2017c0808041054609b40b980c700ca081c3a080c1009201d403486b10c8a067402d81a303f2)) (q (ReplayFast.packedGroup 6 0x240448488bb0f6a18c401e86970cea377c066807700820c94ab783b9077602e401f8f1b040611a40c14053841601040548111007d00de0218633008a081c01a8043008e01940008631007a1d0403a804f009219140298903120221fc45d8da50cea01dc01b80410172134c21a820310ba3b6401f4045812e010c3198043008a19c40474045808601840418001008a3d4c46e8b9f0c624e5c33892ba808b1eac02293ac80c3011c021806b0c62083446e8b9f00a61d0450b40538c62068c14f8803272e17141be8053023a432c26483fd00c2123a035c0010c62051201ac023006a081c02780c700be02ac10580b500ca010c36580010092011c0d1811d068601ac78d8041166e00fa035c4c907fa01aa05ac595120620ec639803e8157010c319805f018e00040248207008601940558021008102ae2ca84d30e82394a01ac0430c6600d2022c045120500d601a8097812202ba01ac001012248dc0a28671157a2a3c98480351a1d00860d183690056053419d8ea700423be2048c631008500863688c2501a6008423381248113069c28f406b830a123a021c06f0002010c044804d00ca081c01c820b070a01ac6ff404d809a4672044c043000202240a18091009205f402780410416338426995368123059c08c867d1da6295c546803519c102260a180330086104c023843500021964044806900ca01240be8039009e082c269838519c237fc340890300ee043c3ea803b05620acc63283cb01722102044c043000201360b3867d1da6295c67089031872136a021c04700860134019408181022402026c0e3084a156457e863d0bc604ec31d85231e564b0407d828318920d02021c0890002004e023803301220194103804902fa00e402780410d0200b448180b9002500b643f882f007e03241808ed90c9600b2009c07709a6081c3a08069086a165420d84d11e960df406381651a7210a400987b905da038401f83e3009a032408a40138e82196421a8595083613441be816b0852219400980e10832010a048d19d22b619f455a8a7d1da628a43a0852f02321cb446e88e7173e08dc6268f4b000e165420d816b06fa1ef4071843503fe27cc214804d01921252046c369004e3cfa044c033029a038c69983690002009c79f804b037a18ec07c40838e8610b2040c8bb1b4a01ae22981a7020d01860da86370359014e5f68759024e0cea023c0e502f202fc072402b81220532013d3e92a763be2003cab515760814520400182e600043198027000e081c023806d01b2010405a8067007e1d8418081cc800f05cc0034027808e07d40004013854e06da003c01301b2011c00080f700ce001c31987e500c208f2009c6310001001e06c80470232000432284df01ee019c31987e508260f141c28013054a0d14003802b025e240c4808909105e30e442287b518ce0afc122802723ba0ca41e68199037602ac40787e1019d00ae3448a68802703640238119143e289c2a58b93025d00060b980f701ca00ac2aa80d900260104000820b070a1d0c05a84fd017a014c2e2876f120620bc1e7803e80a702d474e83f30aaa13f409b81df0c8202da015c0d900260104000820b068a0e143a1804700da013c706803e80270004040802b01ca004c2aa80b509fa00040298903105e30e406c8047023202f40008b0f004e022461789e680a7035c2e280b51d3a0fcc2aa84fd026e1dbc6cf837d24ba18e4320851d225203ba015c0e5002602d42aa84fd01b204a2009c0d9008e04644b9872d11d21ed447388a711ba2e7c46f88451876000426f8747016a004c0a78b8b00561c94775874314ae07840f7843100d500ae06c8047023225cc39688df000223745cf8845016a004c015876f248e18e433592ba80274ad43a18012805702d402380d90826079c65180138b8a014c95a81df070a4f8a000c0e5008e0004041802a800303640238001028e004c47487b511ce229c0728a97040e011c4b98ab112ae036451984df0e8e036c4fe818f011a0df477080971b210006023808301ca0004015c55501b202d40754001808e020c00080e501da24243da8907114e011c07e806d01b2010403484df0e8e00fc0158301031e02341be8d91079a025a076c0650e82011c07e876f06fa0232000c0e5008e036405a808300021554075ce9d023613f2000c04701ca020c06c811909be1d1c4b980db0e5a237c46e88e711d230ec5cf8c4d114e1ed407580ed000202341be876f060e460c0f0949d012f0d5c035408d810602d406c809721960db41fd850106623f640464097816a025a075c04701b603b404180d9089e288c05a8c6d0ed60df40758e9281db02d40238eeb0ede1dac1be8c1301d718e40b040db816a036404b836b21960fec06d40d190de00fa059c63d015a18ec1cc839b01f643fc293408380ce0762035c60d08e202ca023c0d90b5a011c0358083023e19e458d82c71a4a01c436c81550c9e1402035c06b01b206e2050c67d025a1cb2035c06b0abe19dc06c817100df18e4019406b81b203ac023806b02f201ba035c0d10b5a076c05087631a6601aa075c0e50c6603b407580e501b218c48b58113120630e459890248227104c0c4939681d7039406c80d18fca16b40ed82950ec607ac048c12717d901be03785ad01b202440688d2516161d747d68501224604a2068c1550296) (ReplayFast.packedGroup 6 0x11c07d800181ee000402d8041018a00f43748003000b017c06380d1011d000e07b800100da030c02d80410006010c024400380820254036803d0082002c1058003006e03d2001c6e900da016c0628041009e03f46158cf31202241c484858317ca229c3da807d007e4a1404b400181ee04640008ae5011a001401080290e5a004461c8002800b02ec1a7400181ee00144b9800102321cb446e8b9f01b202b4023815d03ba30aa002c00500020464014872d11be2e9c3389020800b023408c804701ee02ec002809d10520464023809d01ea015a04ece9f013a055c7d98fd901dd02ee08c80bb008d03665138e931856288a056c11912e61cb446f8be5015223745cf8a8b126e05fc06780d9015903fe0cb81e4807718c401d40ad815a06849fe808481f706542d989de817704fc4ef408d8ce20232010d327004202ea037cc0f02f5019e5f288bb00de019c2c18208805f00bc02440f58c6e18d481680ef0435015e4958a55050e015c3ba40f3810e075c038407982e6011c01c804100b606044778b9f0186081c01680e500f203f40d9809080f3346c31c85c5221e02d2005c05b00160e144278079007d0006000810281e300040ac400f801e274a076c00f09a103ae00083e081bf003c07840db800242b206cc00f06c9035e000829c81a7003c21140cf801e106a066c00109dd032600783a8817f003c08540bb801e310a05cc00f019902de00090e0816b003c98840b380024af2058c001257102be00791b2815b003c7a140ab801e2e0a054c00f06c102860078d74812f003c57f4091801e1daa047c00f0ed901ee000807a80b7000402d408d80022b02044c00f16bd020e00083788103000455c406f801e1d2a035c00f0d2d019e00786948097003c3a64047806600ee0b9919d005a007402386390cfa2a9c55a8ed30d1204ac5358a8d00762e142aa8d5707b236fa023c06f01ca014c023890318720282023c001001e00b433e8ed301ca014c55a919f032a328c2e281e308a602849c988de8077171468d915e805b00ec0618173000200ec024805b005a01b40208207008737b401f402fa2b200ba016c03b01ca01240208039008623d4029802d009d010e000818100b500ee0b3867d1452010c46f8be500de00ea00ec0010039010e5f389f2805f0004007820700da016c07e802f009d00ee000800f1572263c57f400f8002003a01bc13f021100d631c80318c6600ca00cc5bb0b8a0062000c173000100ae74a928702ee4d72010ca390a8228fa00cc8dd163237ec07080f48003000431980330c720002008c16f12450006010806701ee0004008804902fa00ac01e80470096240c417867500ee00643398059006e010401f8111006900660088075004203dc0be806700ca011c0258741120222ec34b8907114e240c000804900da01a402f80310032010c10581d50446087c13780291f0201cc2c28bac80331d042e685cf0086082c01d82211c960062025cce10069011e019802b8c6200aa01ac043041500ae32c802101ee0044032874102fa01d4000804900da01a401c867f0056240c48089071212043c45d88a70f6a1a5434b868108a601dc01a863d007e00a41b18041008e04f46324047807e063c01180c7077e336438f85c5022e184a01ac741009201b40349159009e03f426987690a1e2164058819f079500ae008800100ca008407b817d002600ac10581f70ee100ae008802100da03dc0328fdd009e05f400980390cfe016407184250c7a07c431d8667016603ec99683990851004e0638d0e802300040108013006a057401589df028a19c434582f90d86290c5088011023100d646e8b9f0056008407b8013246e019c67080430d4d00ae01980138c6200040b3802b002603dc11486e319c202ea015c903187222cc08640138042019c00981c70042019c00980350499004e009802100ce00040158047009500ae0098021000234cc02583690056123403880270315012e014811901ee1cb446e8b9f0cfa2ad40038ca30b2a17141be80ac808f0da43af40138042019c0098043849a071c01ac1bf17d9004e0108067006a06fc0d890cb0ebe0004009807104be000404640358002004c015c0df0043011c021802b0042156401a403780220302010c0430c660084048803d018e081c015807500ca1d040408594804300840218631069d008601b80210086011c00080110c6618c40258a8714c21e9c519834527e9012e33884132576056c0254037808618cc01b406194fe04c451540538ab210940444037804212cc02186450c620d3c0ff8037015e09b48208413246e1db44818901105e21140a08671148629645b98c67068a087201bc047008600dc015404ba46e1db44818c390e5a01160a2854902d100de0e480010346069c0ef81512a7635dc07f4021808618cc021802b008e15640108035834e40b42904021812202bc0489237004200040a28671157a28ac98487410eda240c61c85ee80430084021402b8086011c01a8037005618cc0008045040e01240be820b19c2240c4178053002207e2022c11927620046a4d81c92ade05546bb8bed002100ae0218633006e0bb40218045005603ca022c03700860464176802b86d20b2c015804a806f00d40218045040e00dc0418633040e082c1c280010092013c269806900ea01940be85951206))) (q (q (ReplayFast.packedGroup 5 0x600b80250c7a443c5c280030c76011c00040378c7a01e431d80f900a1009603c863d0c7603e4012402b83ae021c029803700e1009602a80f300490006015800080fb55bc000407b839e000203cc43f0001018e241800080c3121c000405981aa000202bd49b000101560bb800080a74814000404f98ca0002026d1010001011e1b3800080870f9c00040419f3a000201fc2d1000100de0e58000805b072400040238626000200dc1a703c5005e0b980172762000400b8023005a55bca4d81550106096400d953b05da07241f380b7002218cc1728475075a07b46548d23024500b60fe80168037000400b8023090e005c0118201006e039200cc19b0352061c0924017802e18c400c867d0101006600d801901c9006e31880168033005c3188173005a006c00c80a711be23745f28b9f016202bc8e580c88033006c01680f70032006c4c7802d0966005c68d8b850b8a038405a8f051206033441d8dfb292900ee000831318ca03a41ec8fb5014100b600d802d009900de0008313087e34e490c81f10c7201541d68e590146036c0458132805b005c0718001062610fc90c8639059a071406d80630105006600b80e900a6006200dc639002d006639688df17ca005c06f80d701660064993401782e60234019867119be2962008c56b0001000e0eb8e1a8003000c02080950006000400b40058c72058a000c0050006006c027804100d2016c000865900f200e40728093030223d4477882f173e034c07680cf02d62054008820b005a017c07380ff1fbd00b6001802d0abe1d9403d80010cb2027c01b80dd073606a42638152806f00b407591070676094c07884fc8023000c020805b0072060447d87b50d820e14008905080371d94001804100d2016c000801b00be031c0af883b181203843188001005a2e14072401b800218c4000802d221e0392008c7151765001631880008007000408c803a800305cc001805b0082031401e82070dd200140018041012a000c103803d0dd2016c33480c3018a010403480010bfe01ec00880490036013c3398675006e23d447b88ef10fe20bc4658b9f019e3d2c076803f02ca21e4021858f0339010e26280430d8e0a5c39040439016021449c80cb038100de001805b018a00dc061403f819e3d2c07681a080371ba401f88ef173e024404785c506fa19cc06080590ab209740a984c7003640b4894403f80b6031401bc04b004318cc0b140118006002e01e80c30ce6030409f8058800702340a0834f0006002c33884e90289002e0ff8003005a191446f8be5187602a4338894714fe0d6c05f80ab00c202644fa82a7101a06ec1b940038232) (ReplayFast.packedGroup 4 0x1c9c05c400b8002002a00cc001007a04240b98003000200cc01e82070dd2007c012802120a2082c0828023005a015c31b80412a7618cc7238019024100860008003004200ca012c01f014a00ca00fc001000600f410386e9006601b400f80490b0e0304011807d004a0d0c31282e4804b00b40308042803f0004061803d00c2030200ec6390c7a00dc03c863b03ae021c07c805500e1005e0008003000e0124191820700be031c0098f9b2ad224042c78591055a2f9445d804b00d60d0c1ae821900e606340ba40118002081c036802f0686000400180490b0e3afc7cd88f706fa22fc19c821900d500260008003040e01d40049050800f0004034400380b6000600880010c620072000c0010c620042000c0e302e600443188011003e263c00080e903fa00ec003872c8003007c00880170002000c053800791ba2e7c33e8006802305cc046802b008a00cc1a7802d028a277c00b8029006200942c1819b034a011c029802700fa02f4008893507be2072012c017005a00fc02380532a76009201fc01707fa18dc008863501f201fa014c033069e00b4015814502ba03dc014858700a21cb40378f5111be0d0c3588ba7007e070c008402b806600ac00b40518ce2427a015c07b00c600ac28040259d4e04040ef4003804600dc02c81d7008d)) (q (ReplayFast.packedGroup 3 0x240c480846d11622f9445d86c9015e02241a1835f0432026c02e8175104e21841328225001a003c0cc864d0cfe138c1f64011806a000c00280010031002e004863101c600d40028003002e0024000801b003e081c0be801d002200e4027804d00160df40d48f9b1bfe160c22980150249007e01a80050012005c00080030036081c0be809300ee0134005837d0322019cab1401b800a000c000803504160066103817d20a1005e01a800100c9002e004800101ba0132002c003001200040024009806205cc0018001007a019437081630016012400c8207018e00240098f9b1a7a082c48185830b0e114c036801b002e) (ReplayFast.packedGroup 1 0x5cc0048631000200d40018007002e0014005805f040e05f401c80110416031c0098f9b1bfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h45 h52 h56 h58 h59 h64 h76 h113 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z952,Z4033,Z952,Z952⟩,Z1736,Z2436⟩,⟨⟨(R u71 Z301 71),Z3710,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1150 71),Z4118,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1941 70),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨(R Z522 u76 76),Z3882,(R Z522 u76 76),(R Z522 u76 76)⟩,(R u32 Z1387 32),(R (R Z2168 u105 105) u122 122),Z2846⟩,⟨⟨Z739,(R Z3961 u45 45),Z739,Z739⟩,(R u32 Z1536 32),(R (R Z2328 u105 105) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1019,Z4052,Z1019,Z1019⟩,Z1777,Z2475⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3758,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1215 u96 96) u120 120),(R Z4137 u45 45),(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,(R u7 Z1978 7),(R u113 Z2732 113)⟩,⟨⟨Z610,Z3906,Z610,Z610⟩,(R (R Z1427 u76 76) u96 96),(R (R Z2219 u105 105) u123 123),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z814 u49 49),(R Z3979 u76 76),(R Z814 u49 49),(R Z814 u49 49)⟩,Z1576,Z2360,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3579,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1065 6),Z4070,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1829,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨Z425,Z3808,Z425,Z425⟩,⟨(R Z1293 u58 58),Z4156,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u56 Z2025 56),(R u56 Z2764 56)⟩,⟨⟨(R u6 Z650 6),Z3924,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1480 u89 89) u125 125),Z2235,(R u57 Z3116 57)⟩,⟨⟨Z876,(R Z3997 u45 45),Z876,Z876⟩,(R (R u32 Z1613 32) u64 64),Z2380,Z3372⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3641,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1103 70),Z4089,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1892,(R u113 Z2633 113)⟩,⟨⟨Z474,Z3860,Z474,Z474⟩,Z1365,Z2121,(R u56 Z2807 56)⟩,⟨⟨(R u7 Z695 7),(R Z3943 u76 76),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,Z2261,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z916,(R Z4015 u76 76),Z916,Z916⟩,Z1698,Z2414,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z991,Z4038,Z991,Z991⟩,Z1744,Z2450⟩,⟨⟨(R u71 Z309 71),Z3716,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1156 71),(R Z4123 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1949 70),(R u56 (R u52 Z2664 52) 56)⟩,⟨⟨Z531,Z3886,Z531,Z531⟩,Z1391,Z2183,(R Z2853 u120 120)⟩,⟨⟨(R u32 Z751 32),Z3965,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1540 32),Z2342,Z3293⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3555,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1032,Z4056,Z1032,Z1032⟩,Z1786,Z2484⟩,⟨⟨(R u1 Z370 1),Z3763,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u57 Z1226 57),Z4141,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1994 71),(R u113 Z2739 113)⟩,⟨⟨Z618,Z3910,Z618,Z618⟩,Z1450,Z2223,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3983,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R Z1582 u96 96),Z2365,Z3327⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,⟨(R u6 Z1073 6),Z4075,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1847,(R u52 Z2554 52)⟩,⟨⟨Z437,Z3828,Z437,Z437⟩,⟨Z1312,Z4161,Z1312,Z1312⟩,Z2048,Z2771⟩,⟨⟨(R u70 Z664 70),Z3928,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1484 32),Z2239,Z3178⟩,⟨⟨Z886,Z4001,Z886,Z886⟩,(R u1 Z1649 1),Z2388,Z3378⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3654,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1116 7),Z4105,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1905,(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨Z481,Z3864,Z481,Z481⟩,(R Z1373 u123 123),(R Z2138 u58 58),(R u56 Z2811 56)⟩,⟨⟨(R u7 Z703 7),Z3947,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1514,(R Z2271 u76 76),Z3231⟩,⟨⟨Z926,(R Z4020 u76 76),Z926,Z926⟩,Z1707,Z2419,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1000 u116 116),Z4042,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1754,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z313 71),Z3722,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4127,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,Z1958,Z2700⟩,⟨⟨Z540,Z3898,Z540,Z540⟩,Z1395,Z2192,(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z761,Z3969,Z761,Z761⟩,Z1547,Z2348,(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3568,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1041,Z4061,Z1041,Z1041⟩,Z1796,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨(R u1 Z382 1),Z3778,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u57 Z1234 57),Z4146,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2002 71),Z2753⟩,⟨⟨(R Z627 u69 69),Z3916,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1454,Z2227,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z854,Z3987,Z854,Z854⟩,(R u32 Z1589 32),Z2369,Z3335⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3616,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u70 Z1089 70),Z4080,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1851 u116 116),(R u113 Z2574 113)⟩,⟨⟨Z446,Z3833,Z446,Z446⟩,(R (R Z1320 u89 89) u122 122),(R Z2063 u120 120),Z2796⟩,⟨⟨(R u70 Z673 70),Z3934,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1488,Z2243,(R Z3182 u64 64)⟩,⟨⟨Z895,Z4005,Z895,Z895⟩,(R Z1661 u49 49),Z2399,Z3385⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3663,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1126 7),Z4110,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1920 6),(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨Z495,Z3874,Z495,Z495⟩,Z1378,(R Z2143 u58 58),(R u56 Z2815 56)⟩,⟨⟨(R u71 Z721 71),Z3951,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1526,Z2304,(R Z3235 u64 64)⟩,⟨⟨Z933,(R Z4024 u76 76),Z933,Z933⟩,Z1718,Z2424,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3508,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z4047,Z1004,Z1004⟩,Z1769,Z2466⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3749,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u56 (R u32 Z1181 32) 56),(R Z4132 u45 45),(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,(R u7 Z1971 7),(R Z2723 u49 49)⟩,⟨⟨Z553,Z3902,Z553,Z553⟩,Z1416,Z2201,(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R u1 Z798 1),Z3975,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1571,Z2356,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3574,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1056 u69 69),Z4066,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u52 Z1809 52),(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨(R u65 Z405 65),Z3801,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1272,Z4151,Z1272,Z1272⟩,Z2011,(R u56 Z2757 56)⟩,⟨⟨(R u6 Z642 6),Z3920,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1476 u89 89) u125 125),Z2231,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z866,Z3993,Z866,Z866⟩,(R (R u32 Z1609 32) u64 64),Z2376,Z3351⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3620,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1097 70),Z4084,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1880,Z2594⟩,⟨⟨Z466,Z3841,Z466,Z466⟩,(R Z1346 u59 59),(R u57 Z2078 57),(R Z2802 u120 120)⟩,⟨⟨(R u70 Z679 70),Z3938,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1493 32),Z2254,Z3199⟩,⟨⟨Z903,Z4011,Z903,Z903⟩,(R u65 Z1679 65),Z2410,Z3412⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3689,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u71 Z1142 71),(R Z4114 u45 45),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1926,(R u52 Z2656 52)⟩,⟨⟨Z513,Z3878,Z513,Z513⟩,(R u32 Z1382 32),Z2161,Z2821⟩,⟨⟨(R u71 Z729 71),Z3957,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1531 u96 96),(R (R Z2323 u105 105) u125 125),Z3246⟩,⟨⟨Z945,(R Z4029 u76 76),Z945,Z945⟩,Z1727,Z2432,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3473,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z972,Z4034,Z972,Z972⟩,Z1741,Z2437⟩,⟨⟨(R u71 Z302 71),Z3712,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1152 71),Z4120,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1944 70),(R u52 Z2661 52)⟩,⟨⟨(R Z524 u76 76),Z3883,(R Z524 u76 76),(R Z524 u76 76)⟩,(R u32 Z1388 32),(R Z2169 u122 122),Z2847⟩,⟨⟨(R u32 Z745 32),(R Z3962 u45 45),(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1537 32),Z2329,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3521,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1022,Z4053,Z1022,Z1022⟩,Z1778,Z2477⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3759,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u57 Z1220 57),(R Z4138 u45 45),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z1988 71),(R u113 Z2733 113)⟩,⟨⟨Z612,Z3907,Z612,Z612⟩,Z1428,(R (R Z2220 u105 105) u123 123),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z824 65),(R Z3980 u76 76),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1578,Z2361,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1067 6),Z4071,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1834,(R u113 Z2537 113)⟩,⟨⟨Z431,Z3809,Z431,Z431⟩,⟨(R Z1294 u58 58),Z4157,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u56 Z2028 56),(R u56 Z2765 56)⟩,⟨⟨(R u6 Z651 6),Z3925,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1481,Z2236,(R u57 Z3118 57)⟩,⟨⟨Z880,(R Z3998 u45 45),Z880,Z880⟩,Z1640,Z2381,Z3373⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3644,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1105,Z4102,Z1105,Z1105⟩,Z1895,(R u113 Z2636 113)⟩,⟨⟨Z477,Z3861,Z477,Z477⟩,(R (R Z1370 u89 89) u123 123),Z2122,(R u56 Z2808 56)⟩,⟨⟨(R u7 Z697 7),(R Z3944 u76 76),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,Z2263,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z919,(R Z4016 u76 76),Z919,Z919⟩,Z1701,Z2415,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z994,(R Z4039 u45 45),Z994,Z994⟩,Z1746,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z310 71),Z3718,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1158,Z4124,Z1158,Z1158⟩,(R u70 Z1950 70),(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨Z533,Z3895,Z533,Z533⟩,(R u32 Z1392 32),Z2185,(R Z2854 u120 120)⟩,⟨⟨Z752,Z3966,Z752,Z752⟩,(R u32 Z1541 32),Z2343,Z3296⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3563,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1034,Z4057,Z1034,Z1034⟩,Z1789,Z2485⟩,⟨⟨(R u1 Z373 1),Z3764,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u57 Z1229 57),Z4142,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1997 71),Z2742⟩,⟨⟨Z619,Z3911,Z619,Z619⟩,Z1451,Z2224,Z3052⟩,⟨⟨Z845,Z3984,Z845,Z845⟩,(R Z1583 u96 96),Z2366,Z3328⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,⟨(R u6 Z1076 6),Z4076,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1848 u116 116),(R u52 Z2557 52)⟩,⟨⟨Z440,Z3829,Z440,Z440⟩,⟨(R (R Z1317 u89 89) u122 122),Z4165,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z2060 u120 120),Z2784⟩,⟨⟨(R u70 Z667 70),Z3929,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1485 32),Z2240,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z889,Z4002,Z889,Z889⟩,(R u1 Z1653 1),Z2389,Z3380⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3656,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1120 7),Z4106,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1912 6),(R u52 Z2649 52)⟩,⟨⟨Z484,Z3866,Z484,Z484⟩,(R (R Z1374 u89 89) u123 123),(R Z2140 u58 58),(R u56 Z2812 56)⟩,⟨⟨(R u7 Z704 7),Z3948,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1516,(R Z2272 u76 76),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z928,(R Z4021 u76 76),Z928,Z928⟩,Z1710,Z2420,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1001 u116 116),Z4043,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1757,(R Z2461 u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3724,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u32 Z1174 32),Z4129,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1965 7),Z2710⟩,⟨⟨Z550,Z3899,Z550,Z550⟩,Z1403,(R Z2193 u59 59),(R u56 Z2863 56)⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z3970,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,Z1549,(R Z2351 u45 45),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3569,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1045,Z4062,Z1045,Z1045⟩,Z1798,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨(R u1 Z386 1),Z3780,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u57 Z1235 57),Z4147,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z2003 71),(R u56 Z2754 56)⟩,⟨⟨(R Z628 u69 69),Z3917,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1457,Z2228,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z856,Z3988,Z856,Z856⟩,(R u32 Z1590 32),Z2371,Z3337⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3617,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1091 70),(R Z4081 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1852,(R u113 Z2577 113)⟩,⟨⟨Z453,Z3835,Z453,Z453⟩,Z1322,(R u57 Z2067 57),Z2797⟩,⟨⟨(R u70 Z674 70),Z3935,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1490,Z2250,(R Z3183 u58 58)⟩,⟨⟨Z896,Z4006,Z896,Z896⟩,(R u65 Z1670 65),Z2401,Z3386⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3665,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1127 7),Z4111,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1923 6),(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨Z496,Z3875,Z496,Z496⟩,Z1379,Z2154,Z2817⟩,⟨⟨(R u71 Z723 71),Z3952,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1528 u96 96),Z2306,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z935,(R Z4025 u76 76),Z935,Z935⟩,Z1721,Z2425,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3509,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,Z4048,Z1006,Z1006⟩,Z1773,Z2467⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3754,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1190,(R Z4133 u45 45),Z1190,Z1190⟩,(R u7 Z1973 7),(R Z2725 u49 49)⟩,⟨⟨Z580,(R Z3903 u76 76),Z580,Z580⟩,(R (R Z1422 u76 76) u96 96),Z2203,(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨(R u1 Z804 1),Z3976,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1572,Z2357,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3575,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1057,Z4067,Z1057,Z1057⟩,(R u52 Z1811 52),(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3803,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1277,Z4152,Z1277,Z1277⟩,Z2016,Z2758⟩,⟨⟨(R u6 Z644 6),(R Z3921 u45 45),(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1477 u89 89) u125 125),Z2232,(R u57 Z3106 57)⟩,⟨⟨Z868,Z3994,Z868,Z868⟩,(R (R u32 Z1610 32) u64 64),Z2377,Z3352⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3629,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1099 70),Z4085,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1883,(R u52 Z2604 52)⟩,⟨⟨(R Z468 u76 76),Z3854,(R Z468 u76 76),(R Z468 u76 76)⟩,(R Z1347 u59 59),(R u57 Z2080 57),(R Z2803 u120 120)⟩,⟨⟨Z686,Z3940,Z686,Z686⟩,(R u32 Z1494 32),Z2255,Z3200⟩,⟨⟨Z907,Z4012,Z907,Z907⟩,(R u113 (R u65 Z1682 65) 113),Z2411,Z3413⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3701,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1144 71),Z4115,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1935 70),(R u52 Z2657 52)⟩,⟨⟨Z516,Z3879,Z516,Z516⟩,Z1383,(R (R Z2164 u105 105) u122 122),Z2823⟩,⟨⟨(R u71 Z730 71),Z3958,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1533 u96 96),(R (R Z2325 u105 105) u125 125),Z3247⟩,⟨⟨Z947,(R Z4030 u76 76),Z947,Z947⟩,Z1730,Z2433,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3481,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,Z4036,Z980,Z980⟩,Z1742,Z2439⟩,⟨⟨(R u71 Z303 71),Z3713,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1153 71),Z4121,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1946 70),(R u52 Z2662 52)⟩,⟨⟨(R Z525 u76 76),Z3884,(R Z525 u76 76),(R Z525 u76 76)⟩,Z1389,Z2170,Z2849⟩,⟨⟨Z746,Z3963,Z746,Z746⟩,(R u32 Z1538 32),Z2340,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨(R Z1025 u5 5),(R Z4054 u45 45),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1780,Z2482⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3760,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1223 57),(R Z4139 u45 45),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1991 71),Z2736⟩,⟨⟨Z613,Z3908,Z613,Z613⟩,Z1433,(R Z2221 u123 123),(R u57 Z2925 57)⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3981,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1579,Z2362,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1069 6),Z4072,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1840,Z2541⟩,⟨⟨Z433,Z3823,Z433,Z433⟩,⟨(R Z1295 u58 58),Z4159,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2033,(R u56 Z2767 56)⟩,⟨⟨(R u6 Z653 6),Z3926,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1482 32),Z2237,(R u57 Z3123 57)⟩,⟨⟨Z882,Z3999,Z882,Z882⟩,(R u1 Z1644 1),Z2382,Z3375⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3645,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1110,Z4103,Z1110,Z1110⟩,(R Z1900 u69 69),Z2639⟩,⟨⟨Z478,Z3862,Z478,Z478⟩,(R (R Z1371 u89 89) u123 123),Z2124,(R u56 Z2809 56)⟩,⟨⟨(R u7 Z700 7),Z3945,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1512,Z2266,Z3211⟩,⟨⟨Z921,(R Z4017 u76 76),Z921,Z921⟩,Z1704,Z2416,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z998,Z4040,Z998,Z998⟩,Z1748,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z311 71),Z3719,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1163,Z4125,Z1163,Z1163⟩,(R u70 Z1951 70),(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨Z534,Z3896,Z534,Z534⟩,(R u32 Z1393 32),Z2188,(R Z2855 u120 120)⟩,⟨⟨(R u32 Z755 32),Z3967,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1543 32),Z2345,Z3302⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3564,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1035,Z4058,Z1035,Z1035⟩,Z1794,Z2486⟩,⟨⟨(R u1 Z376 1),Z3775,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u57 Z1231 57),Z4144,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z1999 71),(R u113 Z2745 113)⟩,⟨⟨Z622,Z3912,Z622,Z622⟩,Z1452,Z2225,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z847,Z3985,Z847,Z847⟩,(R Z1584 u96 96),Z2367,Z3331⟩⟩,⟨⟨⟨Z164,Z3614,Z164,Z164⟩,⟨(R u6 Z1077 6),Z4078,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1849 u116 116),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z442,Z3830,Z442,Z442⟩,⟨(R (R Z1318 u89 89) u122 122),Z4166,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z2061 u120 120),Z2787⟩,⟨⟨(R u70 Z668 70),Z3930,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1486,Z2241,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z892,Z4003,Z892,Z892⟩,(R u1 Z1655 1),Z2390,Z3382⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3660,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1122 7),Z4107,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1914 6),(R u52 Z2650 52)⟩,⟨⟨Z490,Z3868,Z490,Z490⟩,Z1375,(R Z2141 u58 58),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z706 7),Z3949,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1517,(R Z2274 u76 76),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z929,(R Z4022 u76 76),Z929,Z929⟩,Z1715,Z2421,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1002 u116 116),Z4045,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1760,Z2462⟩,⟨⟨Z315,Z3742,Z315,Z315⟩,⟨(R u56 Z1176 56),Z4130,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u7 Z1967 7),(R Z2721 u49 49)⟩,⟨⟨Z551,Z3900,Z551,Z551⟩,Z1405,(R Z2194 u59 59),(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z792,Z3973,Z792,Z792⟩,Z1550,(R Z2353 u45 45),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3570,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1048,Z4063,Z1048,Z1048⟩,Z1799,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨(R u65 Z396 65),Z3787,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1237,Z4148,Z1237,Z1237⟩,(R u71 Z2004 71),(R u56 Z2755 56)⟩,⟨⟨(R u6 Z635 6),Z3918,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1462,Z2229,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z860,Z3991,Z860,Z860⟩,(R u32 Z1595 32),Z2372,Z3339⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3618,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1093 70),Z4082,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1853,Z2586⟩,⟨⟨Z454,Z3837,Z454,Z454⟩,(R Z1344 u59 59),(R u57 Z2072 57),(R Z2800 u120 120)⟩,⟨⟨(R u70 Z676 70),Z3936,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1491,Z2251,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z898,Z4009,Z898,Z898⟩,(R u65 Z1673 65),(R Z2404 u45 45),Z3388⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3670,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1130 7),Z4112,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1924 6),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨Z500,Z3876,Z500,Z500⟩,(R u32 Z1380 32),Z2156,Z2819⟩,⟨⟨(R u71 Z726 71),Z3955,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1529 u96 96),Z2311,(R Z3237 u59 59)⟩,⟨⟨Z939,(R Z4026 u76 76),Z939,Z939⟩,Z1722,Z2427,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3512,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,Z4049,Z1009,Z1009⟩,Z1774,Z2469⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3756,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1213 u96 96) u120 120),(R Z4134 u45 45),(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,(R u7 Z1976 7),(R Z2726 u49 49)⟩,⟨⟨Z583,(R Z3904 u76 76),Z583,Z583⟩,(R (R Z1424 u76 76) u96 96),Z2214,(R u56 Z2875 56)⟩,⟨⟨(R u1 Z806 1),Z3977,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1573,Z2358,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3577,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1060 6),(R Z4068 u45 45),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1821,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨Z421,Z3805,Z421,Z421⟩,⟨(R Z1291 u58 58),Z4153,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u56 Z2019 56),Z2761⟩,⟨⟨(R u6 Z647 6),(R Z3922 u45 45),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1478 u125 125),Z2233,(R u57 Z3110 57)⟩,⟨⟨Z873,Z3995,Z873,Z873⟩,(R (R u32 Z1611 32) u64 64),Z2378,Z3353⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3632,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1100 70),Z4087,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1886,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z469 u76 76),Z3858,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1353,(R Z2086 u45 45),(R Z2805 u120 120)⟩,⟨⟨(R u7 Z688 7),Z3941,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1496 32),Z2257,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z909,Z4013,Z909,Z909⟩,(R u113 (R u65 Z1685 65) 113),Z2412,Z3415⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3707,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1146 71),Z4116,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1938 70),(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨Z519,Z3880,Z519,Z519⟩,Z1385,(R (R Z2166 u105 105) u122 122),Z2824⟩,⟨⟨(R u71 Z732 71),Z3959,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,(R Z2326 u125 125),Z3257⟩,⟨⟨Z950,(R Z4031 u76 76),Z950,Z950⟩,Z1731,Z2434,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3483,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z985,Z4037,Z985,Z985⟩,Z1743,Z2442⟩,⟨⟨(R u71 Z308 71),Z3715,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1155 71),Z4122,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1947 70),(R u52 Z2663 52)⟩,⟨⟨Z528,Z3885,Z528,Z528⟩,Z1390,Z2177,Z2850⟩,⟨⟨(R u32 Z749 32),Z3964,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1539 32),Z2341,Z3291⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3524,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1027 u5 5),Z4055,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1783,Z2483⟩,⟨⟨Z368,Z3762,Z368,Z368⟩,⟨(R u57 Z1225 57),Z4140,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1993 71),(R u113 Z2738 113)⟩,⟨⟨Z616,Z3909,Z616,Z616⟩,Z1449,(R (R Z2222 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3982,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R Z1581 u96 96),Z2363,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1071 6),Z4074,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1846 u116 116),(R u52 Z2553 52)⟩,⟨⟨Z434,Z3827,Z434,Z434⟩,⟨Z1307,Z4160,Z1307,Z1307⟩,Z2042,(R u56 Z2768 56)⟩,⟨⟨(R u70 Z661 70),Z3927,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1483 32),Z2238,Z3158⟩,⟨⟨Z884,Z4000,Z884,Z884⟩,(R u1 Z1647 1),Z2387,Z3376⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3651,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1113 7),(R Z4104 u45 45),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1901 u69 69),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z480,Z3863,Z480,Z480⟩,(R (R Z1372 u89 89) u123 123),Z2130,(R u56 Z2810 56)⟩,⟨⟨(R u7 Z701 7),Z3946,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1513,Z2270,Z3227⟩,⟨⟨Z924,(R Z4018 u76 76),Z924,Z924⟩,Z1705,Z2418,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3495,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z999 u116 116),Z4041,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1751,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z312 71),Z3721,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u32 Z1168 32),Z4126,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1952,(R u52 Z2667 52)⟩,⟨⟨Z537,Z3897,Z537,Z537⟩,(R u32 Z1394 32),(R Z2191 u59 59),(R Z2856 u120 120)⟩,⟨⟨(R u32 Z758 32),Z3968,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1544 32),Z2346,(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3566,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1039,Z4060,Z1039,Z1039⟩,Z1795,Z2487⟩,⟨⟨(R u1 Z379 1),Z3776,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1232 57),Z4145,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z2000 71),(R Z2750 u125 125)⟩,⟨⟨Z625,Z3915,Z625,Z625⟩,Z1453,Z2226,Z3097⟩,⟨⟨Z849,Z3986,Z849,Z849⟩,(R Z1585 u96 96),Z2368,Z3333⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3615,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u70 Z1086 70),Z4079,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1850 u116 116),(R u113 Z2573 113)⟩,⟨⟨Z443,Z3832,Z443,Z443⟩,⟨(R (R Z1319 u89 89) u122 122),Z4167,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z2062 u120 120),Z2788⟩,⟨⟨(R u70 Z670 70),Z3933,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1487,Z2242,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z894,Z4004,Z894,Z894⟩,(R u1 Z1658 1),Z2392,Z3384⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3661,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1124 7),Z4108,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1915 6),(R u52 Z2651 52)⟩,⟨⟨Z493,Z3873,Z493,Z493⟩,(R u32 Z1376 32),(R Z2142 u58 58),(R u56 Z2814 56)⟩,⟨⟨(R u71 Z714 71),Z3950,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,(R Z2275 u76 76),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z931,(R (R Z4023 u45 45) u76 76),Z931,Z931⟩,Z1716,Z2422,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1003 u116 116),Z4046,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1763,Z2464⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3746,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u56 (R u32 Z1178 32) 56),Z4131,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,(R u7 Z1968 7),(R Z2722 u49 49)⟩,⟨⟨Z552,Z3901,Z552,Z552⟩,Z1410,(R Z2195 u59 59),(R u56 Z2869 56)⟩,⟨⟨(R u1 Z795 1),Z3974,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1553,(R Z2354 u45 45),Z3317⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨(R Z1053 u69 69),Z4065,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1803,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨(R u65 Z399 65),Z3789,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1269,Z4150,Z1269,Z1269⟩,Z2005,(R u56 Z2756 56)⟩,⟨⟨(R u6 Z638 6),Z3919,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1468,Z2230,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z863,Z3992,Z863,Z863⟩,(R u32 Z1601 32),Z2374,Z3341⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3619,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1095 70),Z4083,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1874 u5 5) u45 45),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z457,Z3840,Z457,Z457⟩,(R Z1345 u59 59),(R u57 Z2074 57),(R Z2801 u120 120)⟩,⟨⟨(R u70 Z677 70),Z3937,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1492 32),Z2252,Z3198⟩,⟨⟨Z900,Z4010,Z900,Z900⟩,(R u113 (R u65 Z1676 65) 113),Z2409,Z3390⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3672,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1139 71),Z4113,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1925 6),(R u52 Z2655 52)⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,(R u32 Z1381 32),Z2158,Z2820⟩,⟨⟨(R u71 Z727 71),Z3956,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1530 u96 96),Z2317,Z3245⟩,⟨⟨Z942,(R Z4027 u76 76),Z942,Z942⟩,Z1725,Z2430,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1013,Z4051,Z1013,Z1013⟩,Z1775,Z2473⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3757,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1214 u96 96) u120 120),(R Z4135 u45 45),(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,(R u7 Z1977 7),Z2729⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3905,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1426 u76 76) u96 96),(R (R Z2217 u105 105) u123 123),(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨(R u1 Z809 1),Z3978,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1575,Z2359,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3578,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1063 6),Z4069,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1827,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨Z424,Z3806,Z424,Z424⟩,⟨(R Z1292 u58 58),Z4155,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2022,Z2762⟩,⟨⟨(R u6 Z648 6),Z3923,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1479 u89 89) u125 125),Z2234,(R u57 Z3112 57)⟩,⟨⟨Z875,Z3996,Z875,Z875⟩,(R (R u32 Z1612 32) u64 64),Z2379,Z3359⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3635,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1102 70),Z4088,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1889,(R u113 Z2632 113)⟩,⟨⟨(R Z473 u76 76),Z3859,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1354,Z2117,Z2806⟩,⟨⟨(R u7 Z694 7),Z3942,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1497 32),Z2260,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z913,Z4014,Z913,Z913⟩,Z1693,Z2413,Z3417⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3708,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1148 71),Z4117,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1940 70),(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨(R Z521 u76 76),Z3881,(R Z521 u76 76),(R Z521 u76 76)⟩,(R u32 Z1386 32),(R (R Z2167 u105 105) u122 122),Z2843⟩,⟨⟨Z735,Z3960,Z735,Z735⟩,(R u32 Z1535 32),(R (R Z2327 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z951,Z4032,Z951,Z951⟩,Z1733,Z2435,Z3469⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
