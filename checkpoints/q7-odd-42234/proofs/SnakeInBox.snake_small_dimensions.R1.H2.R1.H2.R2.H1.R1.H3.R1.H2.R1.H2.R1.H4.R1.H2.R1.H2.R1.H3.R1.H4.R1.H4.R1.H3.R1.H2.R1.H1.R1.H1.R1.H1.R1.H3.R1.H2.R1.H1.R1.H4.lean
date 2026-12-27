import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2462287 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 208915598770268) (lf 286725) (lf 286725)) (node (lf 93469629776035) (lf 3408255) (lf 93469629776035) (lf 93469629776035)) (lf 4228309023) (lf 12765570287955624935450)) (node (node (lf 647175) (lf 3424531) (lf 647175) (lf 647175)) (node (lf 129205167055019) (lf 14362402902) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 1144036915530088606)) (node (node (lf 47830836387863) (lf 3522871) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959873587) (lf 12080021544) (lf 3959873587) (lf 3959873587)) (lf 1053962173398212802) (lf 8121098313)) (node (node (lf 6241394717) (lf 3408225) (lf 6241394717) (lf 6241394717)) (node (lf 136901614280857) (lf 128657088397396) (lf 136901614280857) (lf 136901614280857)) (lf 1745043) (lf 9298226494919463764140))) (node (node (node (lf 1597603) (lf 1720444884026638398) (lf 1597603) (lf 1597603)) (node (lf 810742502000967812) (lf 1089576) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200551833775) (lf 51133398294605)) (node (node (lf 270353) (lf 3490073) (lf 270353) (lf 270353)) (node (lf 90673421238059478307651620) (lf 17046757502) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 98531217785703672605851654) (lf 6778806307)) (node (node (lf 7895918115861830975622) (lf 3506497) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363464596172608667668) (lf 109963242962996) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480331) (lf 13355938164705535475786)) (node (node (lf 1302559) (lf 3342697) (lf 1302559) (lf 1302559)) (node (lf 11584825526706189451290) (lf 131956025983066) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14564368533) (lf 69826438324271))) (node (node (node (lf 1122439) (lf 16913465584) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 15301910628) (lf 127005875298467) (lf 127005875298467)) (lf 1441185969646010400) (lf 139103053717709)) (node (node (lf 10403094675) (lf 3211559) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 14362484822) (lf 3154468903) (lf 3154468903)) (lf 5436416071) (lf 129757741613220)) (node (node (lf 7969822190145161576596) (lf 3162443) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11437260579666835849238) (lf 125356540198966) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6375989319) (lf 62129722712141)) (node (node (lf 10671579287) (lf 3375473) (lf 10671579287) (lf 10671579287)) (node (lf 8389107771) (lf 136355146301546) (lf 8389107771) (lf 8389107771)) (lf 1540282755446259734) (lf 131407411994831))) (node (node (node (lf 630829) (lf 3178761) (lf 630829) (lf 630829)) (node (lf 58827026571307) (lf 1187975) (lf 58827026571307) (lf 58827026571307)) (lf 1630403) (lf 8523603999)) (node (node (lf 83418980840616371454885892) (lf 3440943) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8781505959783715651750) (lf 17046839422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829174300739) (lf 7584145509)) (node (node (lf 120409073885339) (lf 3539285) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279136297) (lf 138550948364346) (lf 66524279136297) (lf 66524279136297)) (lf 7583965263) (lf 132507057873101)) (node (node (lf 88521290514576) (lf 3424633) (lf 88521290514576) (lf 88521290514576)) (lf 139100906021045) (lf 136903762043033) (lf 62129722499121)))) (node (node (node (node (lf 286739) (lf 1711436585126035516) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 3539327) (lf 29140078338083) (lf 29140078338083)) (lf 34638576148527) (lf 14832853195)) (node (node (lf 1302673) (lf 3227925) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 15301927012) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7822338331541218279556) (lf 6376103969)) (node (node (lf 84022336846697872777953286) (lf 3391803) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840787) (lf 14227767336) (lf 3959840787) (lf 3959840787)) (lf 6241755211) (lf 13282196221107966115880)) (node (node (lf 85837127663781805736280084) (lf 3514795) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136351858458776) (lf 139652204838996) (lf 136351858458776) (lf 136351858458776)) (lf 1794243) (lf 69826572574827))) (node (node (node (lf 172037) (lf 17114718399) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 12214902838) (lf 30239321546787) (lf 30239321546787)) (lf 1144019321196298398) (lf 68725718605853)) (node (node (lf 1319057) (lf 3244315) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 1187880) (lf 15906218155) (lf 15906218155)) (lf 127007486189767) (lf 7181459523)) (node (node (lf 18143619768341) (lf 3178821) (lf 18143619768341) (lf 18143619768341)) (node (lf 103915996881045) (lf 125356405981236) (lf 103915996881045) (lf 103915996881045)) (lf 14832738501) (lf 13355938164155175485482)) (node (node (lf 6375612447) (lf 3457387) (lf 6375612447) (lf 6375612447)) (node (lf 103916399583387) (lf 126459138850916) (lf 103916399583387) (lf 103916399583387)) (lf 121510599237829) (lf 110621361578709332567638062))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 15704563818) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1597507) (lf 1135028616763703452)) (node (node (lf 1269907) (lf 3408169) (lf 1269907) (lf 1269907)) (node (lf 7449468967) (lf 15302008932) (lf 7449468967) (lf 7449468967)) (lf 119310502125765) (lf 6913024071)) (node (node (lf 1269787) (lf 3342667) (lf 1269787) (lf 1269787)) (node (lf 104465954168998) (lf 136351656640566) (lf 104465954168998) (lf 104465954168998)) (lf 14027448519) (lf 59930565189677)) (node (node (lf 14966579351) (lf 3482023) (lf 14966579351) (lf 14966579351)) (node (lf 68723570860077) (lf 138554572243056) (lf 68723570860077) (lf 68723570860077)) (lf 122610110881991) (lf 140203773452495))) (node (node (node (lf 1679505) (lf 3178765) (lf 1679505) (lf 1679505)) (node (lf 58827026554915) (lf 1105960) (lf 58827026554915) (lf 58827026554915)) (lf 55530236715075) (lf 69825364451359)) (node (node (lf 117110136283283) (lf 3227955) (lf 117110136283283) (lf 117110136283283)) (node (lf 7583703087) (lf 102264782405656) (lf 7583703087) (lf 7583703087)) (lf 12175328513094859710530) (lf 8121098343)) (node (node (lf 120409073868947) (lf 3473751) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639541) (lf 119860189937736) (lf 8120639541) (lf 8120639541)) (lf 7583965257) (lf 130307900350637)) (node (node (lf 2617548835) (lf 3539321) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 136903761928345) (lf 132507192107217)))) (node (node (node (node (lf 1204357) (lf 16980353213) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 1106053) (lf 55528894308389) (lf 55528894308389)) (lf 69823216672815) (lf 14967070875)) (node (node (lf 1433735) (lf 3211543) (lf 1433735) (lf 1433735)) (node (lf 4094009387) (lf 15704580202) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 1585318752055590944)) (node (node (lf 100615582834835) (lf 3277117) (lf 100615582834835) (lf 100615582834835)) (node (lf 33538661834789) (lf 15435874344) (lf 33538661834789) (lf 33538661834789)) (lf 7315529805) (lf 61030211084387)) (node (node (lf 14832345243) (lf 3424613) (lf 14832345243) (lf 14832345243)) (node (lf 33539064422427) (lf 128657222615126) (lf 33539064422427) (lf 33539064422427)) (lf 51132995510293) (lf 62129856897103))) (node (node (node (lf 1220741) (lf 17114833137) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 13422862408) (lf 56628540153895) (lf 56628540153895)) (lf 4228358193) (lf 8389369933)) (node (node (lf 1543675923) (lf 3522845) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 12215001142) (lf 15906218149) (lf 15906218149)) (lf 127008023109831) (lf 7315693667)) (node (node (lf 10330428900450345582600) (lf 3293509) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103366241058964) (lf 136351522422836) (lf 103366241058964) (lf 103366241058964)) (lf 1695823) (lf 130857723322570)) (node (node (lf 4228112407) (lf 3195245) (lf 4228112407) (lf 4228112407)) (node (lf 104466222637210) (lf 138553766936676) (lf 104466222637210) (lf 104466222637210)) (lf 990910679573102740) (lf 132507192090831))) (node (node (node (lf 684626317392527492) (lf 3326211) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288670247) (lf 16644087928) (lf 3288670247) (lf 3288670247)) (lf 5033746499) (lf 6376087639)) (node (node (lf 46730922074131) (lf 3195179) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702695) (lf 15704662122) (lf 11879702695) (lf 11879702695)) (lf 972891882211819716) (lf 61029808365607)) (node (node (lf 50031738707987) (lf 3211601) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (lf 14966972619) (lf 68727060930637)) (node (node (lf 2214846489) (lf 3391859) (lf 2214846489) (lf 2214846489)) (node (lf 8389107765) (lf 139654889193596) (lf 8389107765) (lf 8389107765)) (lf 14430036119) (lf 8855513644349823500462))) (node (node (node (lf 1417373) (lf 3293453) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 12214919222) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 140202699612375)) (node (node (lf 117110136348821) (lf 3424565) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494582086001678942224) (lf 119856968712216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129206375243971) (lf 8121016361)) (node (node (lf 981886983952621714) (lf 3391835) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825541145) (lf 131954818023496) (lf 3825541145) (lf 3825541145)) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 3422871587) (lf 3391869) (lf 3422871587) (lf 3422871587)) (lf 1135011022429847708) (lf 1117012018962432152) (lf 811059)))) (node (node (node (node (lf 1335431) (lf 69826438225983) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 1187973) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309471) (lf 6241869909)) (node (node (lf 1695919) (lf 3375385) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 16644104312) (lf 7315267629) (lf 7315267629)) (lf 56630687899719) (lf 193520221159456)) (node (node (lf 100615985488019) (lf 3375425) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608782372) (lf 16912449576) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 100344827939109294114947140) (lf 59930564976683)) (node (node (lf 12684861589) (lf 3506535) (lf 12684861589) (lf 12684861589)) (node (lf 94902964506261946789871642) (lf 139652339056726) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1531274456545656852) (lf 69826438324327))) (node (node (node (lf 73735) (lf 139654890193136) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 14362386518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4094107681) (lf 105181121517887267174711324)) (node (node (lf 3422740499) (lf 3178789) (lf 3422740499) (lf 3422740499)) (node (lf 3288719403) (lf 13422960712) (lf 3288719403) (lf 3288719403)) (lf 8486466157489704943750) (lf 130307497435301)) (node (node (lf 101715094446217) (lf 3227975) (lf 101715094446217) (lf 101715094446217)) (node (lf 93694038668630720082395158) (lf 109963377180726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7449747535) (lf 130857655943338)) (node (node (lf 10805829787) (lf 3211631) (lf 10805829787) (lf 10805829787)) (node (lf 1548349) (lf 136354877866086) (lf 1548349) (lf 1548349)) (lf 1540282755446259734) (lf 132507192058031))) (node (node (node (lf 368657) (lf 3482023) (lf 368657) (lf 368657)) (node (lf 2751766537) (lf 17046741118) (lf 2751766537) (lf 2751766537)) (lf 13356277955) (lf 6376054863)) (node (node (lf 46732801155093) (lf 3391789) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 16644186232) (lf 16040452267) (lf 16040452267)) (lf 972891882211803272) (lf 15973802150)) (node (node (lf 10404369013426501148690) (lf 3375445) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3825655849) (lf 126456320278586) (lf 3825655849) (lf 3825655849)) (lf 16040845519) (lf 110016382146554406048989228)) (node (node (lf 2214830105) (lf 3539315) (lf 2214830105) (lf 2214830105)) (lf 68723570810909) (lf 136903762043093) (lf 7584211053))) (node (node (node (lf 253969) (lf 3244303) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 13422878792) (lf 129204227498147) (lf 129204227498147)) (lf 117111478853827) (lf 140202699579599)) (node (node (lf 1237015) (lf 3408183) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 131951596797976) (lf 3691421747) (lf 3691421747)) (lf 129207314768067) (lf 7584129065)) (node (node (lf 4093878299) (lf 3178845) (lf 4093878299) (lf 4093878299)) (node (lf 94300641405253634983526424) (lf 117661971955796) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1080978823225868432) (lf 139104127590605)) (node (node (lf 87650737709102135901454371) (lf 3506557) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341807) (lf 52232909840411) (lf 16711884985))))) (node (node (node (node (node (lf 155655) (lf 208915598770236) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 3441023) (lf 1351717) (lf 1351717)) (lf 8523341879) (lf 1558296054712582170)) (node (node (lf 385055) (lf 3522835) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 14630469639) (lf 129205167022243) (lf 129205167022243)) (lf 125907840344261) (lf 1144036915530023070)) (node (node (lf 47832447000599) (lf 3211577) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405347) (lf 12214255656) (lf 3691405347) (lf 3691405347)) (lf 1679437) (lf 8121098281)) (node (node (lf 4093878293) (lf 3440993) (lf 4093878293) (lf 4093878293)) (node (lf 101717040857240) (lf 131955623329876) (lf 101717040857240) (lf 101717040857240)) (lf 1794263) (lf 9298240007367613317292))) (node (node (node (lf 873787397950718084) (lf 1720444884026638398) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026915284114751620) (lf 12080021509) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200551833759) (lf 68725718605909)) (node (node (lf 401425) (lf 3522841) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 10200743953) (lf 11879686315) (lf 11879686315)) (lf 118210990497987) (lf 7181492323)) (node (node (lf 7896026202252887867526) (lf 3522881) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 116560312827956) (lf 103916265447589) (lf 103916265447589)) (lf 14027432133) (lf 13355938164705535475754)) (node (node (lf 2214846491) (lf 3359083) (lf 2214846491) (lf 2214846491)) (node (lf 11584834533905444192282) (lf 136354072559706) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14832804037) (lf 69826438291535))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 15435874309) (lf 127005875364007) (lf 127005875364007)) (lf 1441185969645944864) (lf 139103053717661)) (node (node (lf 1220755) (lf 3227943) (lf 1220755) (lf 1220755)) (node (lf 4228243499) (lf 14630469649) (lf 4228243499) (lf 4228243499)) (lf 5436416069) (lf 129757741613220)) (node (node (lf 7969822186296669536392) (lf 3195211) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091751) (lf 126456051843126) (lf 105015777091751) (lf 105015777091751)) (lf 7449731143) (lf 62129722712109)) (node (node (lf 12819095707) (lf 3408241) (lf 12819095707) (lf 12819095707)) (node (lf 33539064504365) (lf 138554169589866) (lf 33539064504365) (lf 33539064504365)) (lf 14967054551) (lf 131407411994799))) (node (node (node (lf 9887797121271134814212) (lf 3211529) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58826892337187) (lf 10200743943) (lf 58826892337187) (lf 58826892337187)) (lf 1663171) (lf 69825364451415)) (node (node (lf 83418980840616371656237060) (lf 3457327) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1450033) (lf 10200875032) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 8121016421)) (node (node (lf 102815008776339) (lf 3359063) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136281) (lf 139650460008506) (lf 66524279136281) (lf 66524279136281)) (lf 5436448841) (lf 132507057873069)) (node (node (lf 88521290481808) (lf 3449251) (lf 88521290481808) (lf 88521290481808)) (lf 139100906021037) (lf 136903762026697) (lf 7583965233)))) (node (node (node (node (lf 548883) (lf 1711436585126035516) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 57349) (lf 55528894275619) (lf 55528894275619)) (lf 34638576148511) (lf 14832853147)) (node (node (lf 1433745) (lf 3277077) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 15435874311) (lf 1417261) (lf 1417261)) (lf 8412634141899923931268) (lf 6376005665)) (node (node (lf 84023517438318590189256710) (lf 3440955) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 92484965266054652776169490) (lf 14362001448) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7315497035) (lf 13282196226605658472488)) (node (node (lf 10805813403) (lf 3539297) (lf 10805813403) (lf 10805813403)) (node (lf 1531963) (lf 119861129461846) (lf 1531963) (lf 1531963)) (lf 1794195) (lf 62129856929871))) (node (node (node (lf 303109) (lf 17114587327) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 12482723845) (lf 56627600613411) (lf 56627600613411)) (lf 1144019321196232862) (lf 6241820749)) (node (node (lf 1450129) (lf 3277083) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 12080021521) (lf 11879686309) (lf 11879686309)) (lf 127008023060679) (lf 7181459491)) (node (node (lf 10330428900450345598996) (lf 3195205) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103366442524836) (lf 126455917625396) (lf 103366442524836) (lf 103366442524836)) (lf 15906480325) (lf 131407546245323)) (node (node (lf 2080595991) (lf 3506539) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 128658162139236) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237781) (lf 110621361578709332299202606))) (node (node (node (lf 40134926082057) (lf 3227907) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 16107044869) (lf 26940786663461) (lf 26940786663461)) (lf 4765294659) (lf 1135028616763637916)) (node (node (lf 1220629) (lf 3424553) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 15435874321) (lf 7449600047) (lf 7449600047)) (lf 110514274869385) (lf 6913024039)) (node (node (lf 50029725442067) (lf 3375437) (lf 50029725442067) (lf 50029725442067)) (node (lf 104465954168982) (lf 138550679928886) (lf 104465954168982) (lf 104465954168982)) (lf 14966989007) (lf 68726792478797)) (node (node (lf 14966841503) (lf 3506545) (lf 14966841503) (lf 14966841503)) (node (lf 68723570860061) (lf 139654083887216) (lf 68723570860061) (lf 68723570860061)) (lf 122610110881943) (lf 140203773452463))) (node (node (node (lf 1286277) (lf 3195149) (lf 1286277) (lf 1286277)) (node (lf 58827831894059) (lf 12080021511) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 69825364418639)) (node (node (lf 99516339658901) (lf 3277107) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288703017) (lf 109961363914776) (lf 3288703017) (lf 3288703017)) (lf 120410416455883) (lf 7584145481)) (node (node (lf 837756402579759250) (lf 3490135) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339638497305) (lf 125357748158536) (lf 31339638497305) (lf 31339638497305)) (lf 101553901283135817486237712) (lf 139104127639757)) (node (node (lf 2885984291) (lf 3187075) (lf 2885984291) (lf 2885984291)) (lf 851282596235411612) (lf 1117012018962530504) (lf 16175194321)))) (node (node (node (node (lf 1335429) (lf 139104127525053) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 139269) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672799) (lf 14698504347)) (node (node (lf 1695879) (lf 3227927) (lf 1695879) (lf 1695879)) (node (lf 7315234859) (lf 16107044871) (lf 7315234859) (lf 7315234859)) (lf 43435608825923) (lf 193520355475488)) (node (node (lf 100615985504407) (lf 3277119) (lf 100615985504407) (lf 100615985504407)) (node (lf 33538661834773) (lf 15704342568) (lf 33538661834773) (lf 33538661834773)) (lf 6241755205) (lf 61030211084363)) (node (node (lf 10805813397) (lf 3408231) (lf 10805813397) (lf 10805813397)) (node (lf 34638576115739) (lf 131955757547606) (lf 34638576115739) (lf 34638576115739)) (lf 186923151433796) (lf 62129856897071))) (node (node (node (lf 1351813) (lf 17114800369) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 14227767301) (lf 30239724199971) (lf 30239724199971)) (lf 4228358177) (lf 8389369885)) (node (node (lf 1812111379) (lf 3408159) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 12482723857) (lf 15906349229) (lf 15906349229)) (lf 7896134315035445444742) (lf 59930162520133)) (node (node (lf 101715094462613) (lf 3342661) (lf 101715094462613) (lf 101715094462613)) (node (lf 846777897163456660) (lf 138550545711156) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436465227) (lf 130857723322538)) (node (node (lf 6375596055) (lf 3244397) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844155546) (lf 139653278580836) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367) (lf 132507192090799))) (node (node (node (lf 7379382255801213173892) (lf 3350935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825541159) (lf 16912449541) (lf 3825541159) (lf 3825541159)) (lf 6644359235) (lf 6376087631)) (node (node (lf 46732801122323) (lf 3244331) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 16107044881) (lf 16040468655) (lf 16040468655)) (lf 936859236700815496) (lf 13208364209366475784230)) (node (node (lf 10404224882845128286226) (lf 3260753) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825655861) (lf 117660227125306) (lf 3825655861) (lf 3825655861)) (lf 16040714443) (lf 68727060930605)) (node (node (lf 2214846489) (lf 3424627) (lf 2214846489) (lf 2214846489)) (lf 8389107757) (lf 122609976533143) (lf 9372026984762365821102))) (node (node (node (lf 1679517) (lf 3326221) (lf 1679517) (lf 1679517)) (node (lf 10994736881380318609451) (lf 12482723847) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042086981) (lf 122610245099679)) (node (node (lf 7822122132367603810436) (lf 3506485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318457409680) (lf 125354526933016) (lf 97318457409680) (lf 97318457409680)) (lf 129207314784459) (lf 6912811049)) (node (node (lf 1286173) (lf 3440987) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 136352864600136) (lf 8120639529) (lf 8120639529)) (lf 941365585509941392) (lf 132507057823917)) (node (node (lf 6644097059) (lf 3416479) (lf 6644097059) (lf 6644097059)) (lf 1135011022027194524) (lf 1794139) (lf 24831082546)))) (node (node (node (node (lf 1597575) (lf 210015244632158) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 10200743941) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866551) (lf 6241869901)) (node (node (lf 927837191354318982) (lf 3408153) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 16912449543) (lf 4094009381) (lf 4094009381)) (lf 47834057990211) (lf 6913040483)) (node (node (lf 118209782145171) (lf 3408193) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464596172608782356) (lf 17046683688) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027432139) (lf 61030076801099)) (node (node (lf 14832345237) (lf 3539303) (lf 14832345237) (lf 14832345237)) (node (lf 11584834534455804051498) (lf 125358956118106) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1531274456545656852) (lf 61030076833871))) (node (node (node (lf 188423) (lf 17047716088) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 14630469637) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4094042145) (lf 139103053766869)) (node (node (lf 3422773267) (lf 3227941) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 14227767313) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 15839568068)) (node (node (lf 119307280490633) (lf 3342663) (lf 119307280490633) (lf 119307280490633)) (node (lf 11437260579666835947558) (lf 116560447045686) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5302214727) (lf 1941613)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (node (lf 4094124085) (lf 138553901154406) (lf 4094124085) (lf 4094124085)) (lf 188022797295638) (lf 140203907735759))) (node (node (node (lf 630801) (lf 3514795) (lf 630801) (lf 630801)) (node (lf 89462576903014139050622984) (lf 139271) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13624713411) (lf 8523604055)) (node (node (lf 46732801187861) (lf 3440941) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 16912449553) (lf 12819226791) (lf 12819226791)) (lf 1663051) (lf 15503769766)) (node (node (lf 102815008792731) (lf 3391829) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825655833) (lf 128655343566906) (lf 3825655833) (lf 3825655833)) (lf 8781650092566125297862) (lf 110016824881924623227781164)) (node (node (lf 270365) (lf 3252619) (lf 270365) (lf 270365)) (lf 95509714816837451367415836) (lf 119311441764505) (lf 62129856946225))) (node (node (node (lf 385041) (lf 3260687) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 14227767303) (lf 129205167038635) (lf 129205167038635)) (lf 125907571876035) (lf 140202699579551)) (node (node (lf 30238247673875) (lf 3424567) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959857203) (lf 136349643374616) (lf 3959857203) (lf 3959857203)) (lf 981897982156300482) (lf 8121000009)) (node (node (lf 6241361947) (lf 3318163) (lf 6241361947) (lf 6241361947)) (node (lf 101717107974297) (lf 119860995244116) (lf 101717107974297) (lf 101717107974297)) (lf 1761493) (lf 139104127590573)) (node (node (lf 11208532131) (lf 3539325) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 1558297154291458122) (lf 16711876792))))) (node (node (node (node (node (lf 286727) (lf 208915598639164) (lf 286727) (lf 286727)) (node (lf 24741763391523) (lf 3473791) (lf 24741763391523) (lf 24741763391523)) (lf 8523341871) (lf 1558297154224209946)) (node (node (lf 647199) (lf 3178773) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 14630838362) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 1144036915261587614)) (node (node (lf 47832446984211) (lf 3326265) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405331) (lf 12482723880) (lf 3691405331) (lf 3691405331)) (lf 5436448843) (lf 7583899689)) (node (node (lf 6241361941) (lf 3473761) (lf 6241361941) (lf 6241361941)) (node (lf 136351858475188) (lf 136353669906516) (lf 136351858475188) (lf 136351858475188)) (lf 1761475) (lf 1957999))) (node (node (node (lf 1089541) (lf 1720444884026638398) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049348) (lf 12080685108) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 860289795624386718) (lf 51133398294557)) (node (node (lf 663569) (lf 3162395) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 10201735192) (lf 11611234469) (lf 11611234469)) (lf 127007083520195) (lf 6913024067)) (node (node (lf 7896026205551422750854) (lf 3547567) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916265447573) (lf 117659824472116) (lf 103916265447573) (lf 103916265447573)) (lf 14832771277) (lf 13355938164705535279146)) (node (node (lf 2214846487) (lf 3391851) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559979) (lf 138553095848026) (lf 105016045559979) (lf 105016045559979)) (lf 14832803989) (lf 69826438291503))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 15436128358) (lf 819750800901554310) (lf 819750800901554310)) (lf 1441185969377509408) (lf 1135028616763703500)) (node (node (lf 10403111059) (lf 3309863) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 14630920282) (lf 7449468971) (lf 7449468971)) (lf 12101424440460528091144) (lf 1892455)) (node (node (lf 7969822190145161576584) (lf 3244363) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107859607) (lf 128655075131446) (lf 101717107859607) (lf 101717107859607)) (lf 7449862223) (lf 68726792478821)) (node (node (lf 14966579355) (lf 3441009) (lf 14966579355) (lf 14966579355)) (node (lf 33539064504349) (lf 139653681234026) (lf 33539064504349) (lf 33539064504349)) (lf 14564384967) (lf 140203773485263))) (node (node (node (lf 1286289) (lf 3227913) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 10201653272) (lf 58827831877675) (lf 58827831877675)) (lf 1613893) (lf 52232909938719)) (node (node (lf 99516071190675) (lf 3178801) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719405) (lf 98966247473176) (lf 3288719405) (lf 3288719405)) (lf 58829979607107) (lf 6913040457)) (node (node (lf 120407194820755) (lf 3408215) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825639465) (lf 116561655005256) (lf 3825639465) (lf 3825639465)) (lf 62127843418185) (lf 139104127639781)) (node (node (lf 88521156264080) (lf 3473785) (lf 88521156264080) (lf 88521156264080)) (lf 139100906021021) (lf 119311307448473) (lf 13577312605488510795824)))) (node (node (node (node (lf 548899) (lf 16980484317) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 1105925) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 121510733373595)) (node (node (lf 1695889) (lf 3326229) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 15436144742) (lf 3288703019) (lf 3288703019)) (lf 8412670170696942895236) (lf 6241787937)) (node (node (lf 84023517546408279781031942) (lf 3522875) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 14630469672) (lf 1482805) (lf 1482805)) (lf 5436448837) (lf 13282196226605524254760)) (node (node (lf 10537361557) (lf 3309923) (lf 10537361557) (lf 10537361557)) (node (lf 34638710399003) (lf 125358687682646) (lf 34638710399003) (lf 34638710399003)) (lf 981902380739608722) (lf 62129856929839))) (node (node (node (lf 565253) (lf 140203706269886) (lf 565253) (lf 565253)) (node (lf 30239724216359) (lf 12483338298) (lf 30239724216359) (lf 30239724216359)) (lf 1144019320927797406) (lf 8389369941)) (node (node (lf 1712273) (lf 3391773) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 12080783412) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 106993846205060452603936802)) (node (node (lf 10330428896601853558792) (lf 3227973) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103366442524820) (lf 128654940913716) (lf 103366442524820) (lf 103366442524820)) (lf 15906611405) (lf 131407546245291)) (node (node (lf 4228112411) (lf 3539307) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844155546) (lf 131956697071716) (lf 855787295844155546) (lf 855787295844155546)) (lf 119311307415701) (lf 132507192090855))) (node (node (node (lf 79791760533807327459983364) (lf 3260675) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751782949) (lf 16107217008) (lf 2751782949) (lf 2751782949)) (lf 5033730115) (lf 1135028616360984732)) (node (node (lf 15944596496403) (lf 3457321) (lf 15944596496403) (lf 15944596496403)) (node (lf 91277957943850287122169894) (lf 15436226662) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 119311039013063) (lf 7449927751)) (node (node (lf 50031738724379) (lf 3440973) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167352037526) (lf 139650191573046) (lf 101167352037526) (lf 101167352037526)) (lf 16040730831) (lf 68726792478765)) (node (node (lf 8191210140627843104918) (lf 3539313) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4094074925) (lf 138555109113976) (lf 4094074925) (lf 4094074925)) (lf 14967038151) (lf 9372026984762366017742))) (node (node (node (lf 1417349) (lf 3244301) (lf 1417349) (lf 1417349)) (node (lf 58827831861283) (lf 12080701492) (lf 58827831861283) (lf 58827831861283)) (lf 55531042021443) (lf 69825364418591)) (node (node (lf 117108525703317) (lf 3375413) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703085) (lf 116558433779736) (lf 7583703085) (lf 7583703085)) (lf 129206509478091) (lf 7584145449)) (node (node (lf 981871590655615122) (lf 3539287) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279119913) (lf 126457259802696) (lf 66524279119913) (lf 66524279119913)) (lf 114912858317001) (lf 139104127639725)) (node (node (lf 6644080675) (lf 3219847) (lf 6644080675) (lf 6644080675)) (lf 1135011022429913260) (lf 977398781112287384) (lf 16175177937)))) (node (node (node (node (lf 1597573) (lf 139104060407996) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1187845) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96114251522628260181950494) (lf 999920078253801626)) (node (node (lf 1433759) (lf 3277079) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 16107233392) (lf 3288703013) (lf 3288703013)) (lf 47833655337027) (lf 1585318752055590944)) (node (node (lf 118208171548823) (lf 3309887) (lf 118208171548823) (lf 118208171548823)) (node (lf 29140480991253) (lf 16107044904) (lf 29140480991253) (lf 29140480991253)) (lf 7315497029) (lf 61030211084331)) (node (node (lf 12684894365) (lf 3424615) (lf 12684894365) (lf 12684894365)) (node (lf 34638576050203) (lf 136353804124246) (lf 34638576050203) (lf 34638576050203)) (lf 186923151433748) (lf 69826572574799))) (node (node (node (lf 1613957) (lf 16980582641) (lf 1613957) (lf 1613957)) (node (lf 56628540137507) (lf 14228168788) (lf 56628540137507) (lf 56628540137507)) (lf 4228325409) (lf 68725718556749)) (node (node (lf 3422724115) (lf 3359011) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 12483436602) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486430125394151096454) (lf 7315693605)) (node (node (lf 119307280507029) (lf 3162439) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499191) (lf 139650057355316) (lf 1499191) (lf 1499191)) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 6375858207) (lf 3309933) (lf 6375858207) (lf 6375858207)) (node (lf 103366643761306) (lf 128658296356966) (lf 103366643761306) (lf 103366643761306)) (lf 52232641372183) (lf 140203907735783))) (node (node (node (lf 900799099506311300) (lf 3416479) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786647049) (lf 16912523388) (lf 26940786647049) (lf 26940786647049)) (lf 6644392003) (lf 8523604059)) (node (node (lf 29139004497941) (lf 3260715) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 16107315312) (lf 11745452199) (lf 11745452199)) (lf 972888033719779464) (lf 131407143297191)) (node (node (lf 10404368998033204142098) (lf 3293521) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772813353) (lf 119859250413626) (lf 31339772813353) (lf 31339772813353)) (lf 14966972615) (lf 68726792429645)) (node (node (lf 270367) (lf 3473779) (lf 270367) (lf 270367)) (lf 8389107741) (lf 999917878962077846) (lf 9372026984762097385646))) (node (node (node (lf 1679533) (lf 3162383) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 12483354682) (lf 129204361732267) (lf 129204361732267)) (lf 97926090784102505085681668) (lf 140202699612367)) (node (node (lf 7822230218758660702340) (lf 3522869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131953275027600) (lf 126454038577176) (lf 131953275027600) (lf 131953275027600)) (lf 129206509461699) (lf 8121098341)) (node (node (lf 2214830107) (lf 3490139) (lf 2214830107) (lf 2214830107)) (node (lf 8120639513) (lf 138551887888456) (lf 8120639513) (lf 8120639513)) (lf 1080978823360118928) (lf 139104396091597)) (node (node (lf 3422904355) (lf 3441021) (lf 3422904355) (lf 3422904355)) (lf 1564735) (lf 52233044189211) (lf 2039929)))) (node (node (node (node (lf 1335443) (lf 210015244632126) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 10201636888) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866543) (lf 8389369947)) (node (node (lf 1187857) (lf 3424537) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 16912539772) (lf 7315234853) (lf 7315234853)) (lf 56630687883331) (lf 7181475939)) (node (node (lf 118209782210711) (lf 3440961) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363446580124630417428) (lf 100067638165556) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13758980293) (lf 61030076801067)) (node (node (lf 14832607389) (lf 3211625) (lf 14832607389) (lf 14832607389)) (node (lf 11584834534455804051482) (lf 126458467762266) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14832836821) (lf 61030076833839))) (node (node (node (lf 319495) (lf 17047716080) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 14630821978) (lf 100617059360931) (lf 100617059360931)) (lf 3825606689) (lf 139103053766861)) (node (node (lf 10109040946669330530323) (lf 3309861) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 4228259887) (lf 14228267092) (lf 4228259887) (lf 4228259887)) (lf 44535120453701) (lf 15839568036)) (node (node (lf 6789122479188201341064) (lf 3408201) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835947542) (lf 117659958689846) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6375989323) (lf 62129722712165)) (node (node (lf 12819112095) (lf 3309935) (lf 12819112095) (lf 12819112095)) (node (lf 4094124077) (lf 139653412798566) (lf 4094124077) (lf 4094124077)) (lf 188022327394326) (lf 140203907735727))) (node (node (node (lf 368669) (lf 3547567) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 1187847) (lf 1400875) (lf 1400875)) (lf 1614019) (lf 6376054815)) (node (node (lf 83417800140907063963435012) (lf 3457325) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 16912621692) (lf 16040452263) (lf 16040452263)) (lf 50033081294923) (lf 130857387475110)) (node (node (lf 120407194837147) (lf 3424597) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639543) (lf 131953878499386) (lf 8120639543) (lf 8120639543)) (lf 1712209) (lf 132507057873125)) (node (node (lf 270361) (lf 3375481) (lf 270361) (lf 270361)) (lf 103916399665325) (lf 136903762043081) (lf 7584211025))) (node (node (node (lf 647185) (lf 3293455) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 14228185172) (lf 102816082649251) (lf 102816082649251)) (lf 125907840311491) (lf 1144036915530088654)) (node (node (lf 47830433718291) (lf 3473719) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187619) (lf 138548666662936) (lf 3557187619) (lf 3557187619)) (lf 1053955576194228418) (lf 8120999977)) (node (node (lf 2214830101) (lf 3342687) (lf 2214830101) (lf 2214830101)) (node (lf 136901614297269) (lf 125358553464916) (lf 136901614297269) (lf 136901614297269)) (lf 1794261) (lf 8855504637150434525356)) (node (node (lf 11476967587) (lf 3359103) (lf 11476967587) (lf 11476967587)) (lf 8523341883) (lf 12765570287955624935450) (lf 2072701))))) (node (node (node (node (node (lf 548871) (lf 1711436585126035516) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 3506559) (lf 29139809902627) (lf 29139809902627)) (lf 8523341855) (lf 122610379350219)) (node (node (lf 9961593105864873607174) (lf 3195157) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 15301640199) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 6376104017)) (node (node (lf 47832447049751) (lf 3359035) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840803) (lf 13422362664) (lf 3959840803) (lf 3959840803)) (lf 5167996997) (lf 8120770601)) (node (node (lf 6241624093) (lf 3490145) (lf 6241624093) (lf 6241624093)) (node (lf 136351858475160) (lf 138552693194836) (lf 136351858475160) (lf 136351858475160)) (lf 1761427) (lf 62129856929895))) (node (node (node (lf 73733) (lf 17114718431) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 12214255621) (lf 1368103) (lf 1368103)) (lf 1144019321196298414) (lf 68725718605901)) (node (node (lf 1187977) (lf 3195163) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 327697) (lf 12684992683) (lf 12684992683)) (lf 118211393167559) (lf 6913024035)) (node (node (lf 1253401) (lf 3424579) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 119858847760436) (lf 101716973625493) (lf 101716973625493)) (lf 15906513101) (lf 13355929156955920744490)) (node (node (lf 4228128799) (lf 3441003) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559963) (lf 139652607492186) (lf 105016045559963) (lf 105016045559963)) (lf 14295802005) (lf 110620845065368920025317422))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 15704342533) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1441184869865881632) (lf 995415378645057692)) (node (node (lf 1237139) (lf 3375401) (lf 1237139) (lf 1237139)) (node (lf 4228243495) (lf 15301640209) (lf 4228243495) (lf 4228243495)) (lf 114912455614661) (lf 7449927779)) (node (node (lf 7969822190145161560200) (lf 3260747) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015642742935) (lf 131953610063926) (lf 105015642742935) (lf 105015642742935)) (lf 14027448523) (lf 59930565189709)) (node (node (lf 12819095703) (lf 3457393) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860085) (lf 136355548954736) (lf 68723570860085) (lf 68723570860085)) (lf 14564384919) (lf 140203773485231))) (node (node (node (lf 1417361) (lf 3326217) (lf 1417361) (lf 1417361)) (node (lf 32438747488291) (lf 327687) (lf 32438747488291) (lf 32438747488291)) (lf 46734143692867) (lf 69825364451407)) (node (node (lf 99516339626131) (lf 3309873) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719401) (lf 100065759117336) (lf 3288719401) (lf 3288719401)) (lf 12175256455500821782594) (lf 6913040425)) (node (node (lf 120409073901723) (lf 3424599) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639449) (lf 117661166649416) (lf 3825639449) (lf 3825639449)) (lf 7583965261) (lf 130307900350669)) (node (node (lf 1335331) (lf 3506553) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 136903762026649) (lf 16175194349)))) (node (node (node (node (lf 9518817198302440767492) (lf 16980484285) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 1089543) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 14967070923)) (node (node (lf 1302663) (lf 3162391) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 15704342535) (lf 3020251173) (lf 3020251173)) (lf 8412670172895966150788) (lf 193520355475536)) (node (node (lf 87421443301523) (lf 3178813) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638579221) (lf 15301640232) (lf 31339638579221) (lf 31339638579221)) (lf 6241787981) (lf 1925227)) (node (node (lf 12684861595) (lf 3391845) (lf 12684861595) (lf 12684861595)) (node (lf 33539064487963) (lf 126458199326806) (lf 33539064487963) (lf 33539064487963)) (lf 1744981) (lf 69826572574823))) (node (node (node (lf 1122437) (lf 17114833145) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 13422362629) (lf 56628003282983) (lf 56628003282983)) (lf 4228358201) (lf 6241820701)) (node (node (lf 1204243) (lf 3440925) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 12214255633) (lf 12684992677) (lf 12684992677)) (lf 127008023044291) (lf 1876069)) (node (node (lf 10330428900450345598984) (lf 3260741) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101167217803412) (lf 131953475846196) (lf 101167217803412) (lf 101167217803412)) (lf 8707854109071898132676) (lf 130307900137643)) (node (node (lf 6375596059) (lf 3178861) (lf 6375596059) (lf 6375596059)) (node (lf 104466222637226) (lf 136354743648356) (lf 104466222637226) (lf 104466222637226)) (lf 121510330671253) (lf 140203907735787))) (node (node (node (lf 79791760605864921497911300) (lf 3293443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 16643981317) (lf 26940786663433) (lf 26940786663433)) (lf 6644342851) (lf 1826911)) (node (node (lf 29138736029715) (lf 3162411) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 15704342545) (lf 11879702699) (lf 11879702699)) (lf 119311039013061) (lf 61029808365639)) (node (node (lf 50031738740763) (lf 3178833) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465886920854) (lf 109963645616186) (lf 104465886920854) (lf 104465886920854)) (lf 13893198023) (lf 68727060930661)) (node (node (lf 1318945) (lf 3359091) (lf 1318945) (lf 1318945)) (node (lf 4094074909) (lf 139654620758136) (lf 4094074909) (lf 4094074909)) (lf 14967038103) (lf 9372026984762366017710))) (node (node (node (lf 1679493) (lf 3260685) (lf 1679493) (lf 1679493)) (node (lf 10994520702001000833058) (lf 12214255623) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412161093) (lf 105785658223678075989245982)) (node (node (lf 117110136316053) (lf 3391797) (lf 117110136316053) (lf 117110136316053)) (node (lf 7583703081) (lf 117657945423896) (lf 7583703081) (lf 7583703081)) (lf 120410282221763) (lf 8121016393)) (node (node (lf 981886983818403986) (lf 3359067) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279119897) (lf 128656283091016) (lf 66524279119897) (lf 66524279119897)) (lf 132505178595529) (lf 139104396091621)) (node (node (lf 2886000675) (lf 3375485) (lf 2886000675) (lf 2886000675)) (lf 1135011022429913244) (lf 1117012018962530456) (lf 1085498367919390896)))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 1089553) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105015911309487) (lf 1810525)) (node (node (lf 1695903) (lf 3326231) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 16643981319) (lf 4094042157) (lf 4094042157)) (lf 47834058006599) (lf 193520355377184)) (node (node (lf 118209782161559) (lf 3350935) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538661720085) (lf 16643981352) (lf 33538661720085) (lf 33538661720085)) (lf 7315628109) (lf 59930565173323)) (node (node (lf 14832378013) (lf 3457383) (lf 14832378013) (lf 14832378013)) (node (lf 32439015923739) (lf 138552827412566) (lf 32439015923739) (lf 32439015923739)) (lf 186922681532436) (lf 69826572574767))) (node (node (node (lf 1105927) (lf 139654890193136) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 14362001413) (lf 56628540203047) (lf 56628540203047)) (lf 4228259873) (lf 68725718556701)) (node (node (lf 1812127763) (lf 3522851) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 13422362641) (lf 1433647) (lf 1433647)) (lf 8486466154191170060422) (lf 13134568224772871192612)) (node (node (lf 101715094462601) (lf 3211591) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638307581975) (lf 102266795671606) (lf 34638307581975) (lf 34638307581975)) (lf 6376005711) (lf 129758144315562)) (node (node (lf 86441664369572614550798358) (lf 3342701) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 104466155389082) (lf 131956831289446) (lf 104466155389082) (lf 104466155389082)) (lf 188022797295686) (lf 132507192058063))) (node (node (node (lf 237585) (lf 3449251) (lf 237585) (lf 237585)) (node (lf 3288670245) (lf 17046683653) (lf 3288670245) (lf 3288670245)) (lf 11880144576919061954627) (lf 6376087583)) (node (node (lf 46731190542357) (lf 3309867) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 16643981329) (lf 12819226795) (lf 12819226795)) (lf 972891882211819656) (lf 15973802182)) (node (node (lf 10404369013426501156891) (lf 3342673) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 31339772813337) (lf 125356808634426) (lf 31339772813337) (lf 31339772813337)) (lf 16040714439) (lf 68726792429613)) (node (node (lf 2214830105) (lf 3506547) (lf 2214830105) (lf 2214830105)) (lf 68723570810925) (lf 119311441764553) (lf 1974385))) (node (node (node (lf 918828892453732484) (lf 3211535) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 13422362631) (lf 102815948431523) (lf 102815948431523)) (lf 97926681079912863791333380) (lf 140202699612319)) (node (node (lf 7822230220957683957892) (lf 3359031) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131953275011216) (lf 128653061865496) (lf 131953275011216) (lf 131953275011216)) (lf 129207314800843) (lf 7584129097)) (node (node (lf 1946378261) (lf 3539291) (lf 1946378261) (lf 1946378261)) (node (lf 66524279021593) (lf 139651399532616) (lf 66524279021593) (lf 66524279021593)) (lf 1080978823360086160) (lf 139104396091565)) (node (node (lf 6644129827) (lf 3473789) (lf 6644129827) (lf 6644129827)) (lf 4228341815) (lf 51133398212635) (lf 25233924152)))) (node (node (node (node (lf 1597587) (lf 210015244501054) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 327685) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 6241869853)) (node (node (lf 139273) (lf 3473689) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 17046683655) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 6778806339)) (node (node (lf 6715326495144419672198) (lf 3473729) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464594523139899412) (lf 102266661453876) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738507) (lf 58830516477995)) (node (node (lf 8117414157133615939732) (lf 3309929) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11584834534455803985946) (lf 128657491050586) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14564368581) (lf 69826438324303))) (node (node (node (lf 581639) (lf 17047683312) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 15301640197) (lf 127005338427555) (lf 127005338427555)) (lf 1441185969646010416) (lf 139103053766813)) (node (node (lf 10134659219) (lf 3162407) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 14362001425) (lf 7449485359) (lf 7449485359)) (lf 4899528773) (lf 15369535652)) (node (node (lf 7969714099905612644488) (lf 3424585) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437233557518980268054) (lf 119858981978166) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449731147) (lf 68727060930667)) (node (node (lf 14966595743) (lf 3342703) (lf 14966595743) (lf 14966595743)) (node (lf 4094124061) (lf 131957099724906) (lf 4094124061) (lf 4094124061)) (lf 1540282755446259734) (lf 140203773485287))) (node (node (node (lf 630813) (lf 3383707) (lf 630813) (lf 630813)) (node (lf 32438747504683) (lf 1105937) (lf 32438747504683) (lf 32438747504683)) (lf 13624729795) (lf 8523604047)) (node (node (lf 83418980732527781374738436) (lf 3522861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 17046683665) (lf 16040583343) (lf 16040583343)) (lf 58829979623499) (lf 130857387475110)) (node (node (lf 102814874558611) (lf 3490133) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772715033) (lf 136351925076026) (lf 31339772715033) (lf 31339772715033)) (lf 5436465225) (lf 139104396091627)) (node (node (lf 88521357631641) (lf 3408249) (lf 88521357631641) (lf 88521357631641)) (lf 103916399665309) (lf 119311441666201) (lf 62129856716849))) (node (node (node (lf 385031) (lf 3326223) (lf 385031) (lf 385031)) (node (lf 129204361715875) (lf 14362001415) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 1004422578034032798)) (node (node (lf 30238650343447) (lf 3506487) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187603) (lf 139648178307096) (lf 3557187603) (lf 3557187603)) (lf 1053962173263995074) (lf 6778593321)) (node (node (lf 4093911069) (lf 3375457) (lf 4093911069) (lf 4093911069)) (node (lf 136901614297241) (lf 126458065109076) (lf 136901614297241) (lf 136901614297241)) (lf 1745091) (lf 9298240007368015970476)) (node (node (lf 11476983971) (lf 3383707) (lf 11476983971) (lf 11476983971)) (lf 4228309039) (lf 1558297154291458074) (lf 68726792364093))))))
set_option maxRecDepth 524288 in
private def p2462287 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x278442a885712b6247463c8a3301de050419681cf194534365198c6b18f133ce687885b113e286c07c8a15141a00943fb89df10aa256c63c8a3301de050c02a885b0fee277c42a895b13ba217c4fe8c791466287c3788a4319e61c0c6868a4a9a23193c3494d0f90b6227c50d8a1f06f6289c3818a4b0de21fdc52189dd13be217c42a89fd12b631e45198d0d19e61c1c5174d0d8f0a1ed452b8d0988062072679ccf30dfa28fa67bc2270db133ce5068025090a1b5c35f84a5043a16040114cdf844e0d3249ec85f12c616da42dc85b127a0d9450f4cd7900232de62b89ee927b293c42d83511446227c50d87fb0bc224f451b4c778e761f9242dca4f19ae33cc511889f143600ac0148c770bce17a45198a2f18f2342466f895f10aa294c42d8981106a20bc4798a4b14ae0c842b48cf70cb610cc34b4c778ff633cc511889f143600ac014837f144e287c17c831d11da23bc42f885513fa232448d8cb714ae100c63b881d044e08c43c286d9148532de01580271066292c177825b066e20bc65b843e9a17196c6814cd7949e227c50d8a370bc2335c3fd4d09805a00a4683c95b0b2d337e1e8862d005600a466f4cd7913e286c6798a23005600a41bf8a2705f20c74479885b12be00b4014857b19ae28ca682c3d11425340e201881e9a03126467fc65b199a33f662685b699f7278c4b34cf9982616da67ac9ff12c533ce679893d913e286c1c0802d004e33d452b882f1066294c52587fb0bce17a45198a2f18f218b42b4895b10aa24f44c084c50b6a1a3a67ac89f14360e0407c8cf50ff633de2f38a3318f2303c6664cf587ea100c6498a2699e728dc44f8a1b19e30e04677c5e10ff533b60e78144922721ec4dd89129187230c12d4cb787a2294a637c02b00520be46374cb18eba1af244fc89f1962293a644c537196d21fe01680291911214e043885310fd32f641184450fbe1a5a44fccbd113d33961e3839c998b15a434b489f99ca040c08080f9113d325e32885fe913f289c44f87f903ba009c0148131113a215c48e889910be27f41a583f50882333452b882f0836294c1e08a2a913f077401380290262227c42c88cd113a215c4c1889910be27f4513802b19d2288c66283d114a620d44178a4b14ae196c40f86971036101421885610f1e230c64b4ce5997a3392660ccc10b3533ae4ad89f31301339e3d1881a99cb28dc6728ce7146533a61be87fa99cf00b4014802703ba04c444d885512b6335e2cd861919ad33962bd8a3699c71dc403b4ce18eba1fba465c9e31195337e1908cdd97ca201266dccbb0641336632f882299af160c51d4cd58e76200a669c4850d7532ce3ba8cb297cb2f944784cd197ca2572667c41b0761333632d881e996307746584ccb89561b5a658c3750052009c6584cc99036331e62b897e998b00ac014802702620c8465a889a99870b6c04d4cc192ba1a6465fc857130532f61b88a1e981f303c4fe4cbb996a246a65cc65f0d2e32de29c881a996b27cc477498f93e6263a659c77700ed32c63fb813113ce22864c488a0995f121435f4cad89561752655c7990da532a647b89ff1231329e42b89e0994b2394452c9eb1149328e1dc8440994327844f1891c993f207c2a2881c90ef021c0aa8877114f27b44534c9d8fee316440f4c9b8b6e150c40d4c9990be27f440f4c9784b6287a64ac3e10761324e1be834a99230f044024c8f90b22332646c7f311da27fc4e74c8b8ef601da644c62d0b35321e4028c8593be320e4f989f09903277c63fc61d10aa27c44024c7d98ae23b263dc5d90ff531e601680290b2d31de015802905f20c7419d8c7597f223b2639c655103d31c64ee87f691eb217447a4c6b98d6256a637c31d18db23bc635c85518d3277c3fb4c6798b21fda632c9df13e623bc18e4c6390b6257a630c31d18bf257c62ec98911e5316e4f9895a98b3277462bc9ff13f9284e30e88049187284c0008a0b010e08ec43c89db1185241e42f890698ab1ed436e4c5385f6314601580290639313e24284d8989b259c4f18a029273276c49c4c4b893e16da612cc2511dd31261be834c988f12ac36d4c45915623564dd88d498870bec1e3831898830ae41374c3f889a141c2738477128227ac4944c3d8d7e1af4295877300ed30ee35f86bd0a561222616c557185930e63e58557013530de1418738986b1a7439e872298671eb439c4c318d3a1d143904c2f93de268e4ff89a2985b0b7c04d4c2b8d3a1ca2614c27d076d309e1a7834906fe0482612c9f313bd308e083810517d9265e4e489969843032c2ca4c1f84061b0260ec41f0cf620b260dc4910ab53066081833c982f11c42c94c1584620cea609cc0f12c53046423800e981f217c4ac4c0d84421b025fdc00f04262fea605c58b0b12008a604c63d00ed301e1f28bf2980b1ccc39c82b30a4201da601c2030401300643b886b80c621244354bff9086003a5fec00f17f7018c42189eb10d12fe64ff88f697ef25044f5894e97eb12442db4bf38eda1dac03b4bf1881a20725f7c3d110052fb611a823717d7003c043884713da21da5f4c877010d2f9e4008be590ae27d25f1c45b0e612f861ae87f697bf2cac3748b2e97bb0d745edc37316052f665bf8bd78dd22e0a5eac35d06d22c725e9cbd3175e2ee43708bc697a72f4c5d486e917592f4e37186f5176d) (ReplayFast.packedGroup 6 0x2b843e9865b0f1239dc36b4e959a923a4e2c18ac0913b278c44e4e9187061fea744c2f91a860d4c7444e8f81b2351c6a14e8d93c625742ca493f93c624fa745c17f0d253a264fa88fb0679240649289009cdb100c5704e5f8e9e200271bc4710b35382e2b48e0983ba1a626a4c06500d2191c7368ac91c162b646a48e831c162b6471b8ac50ca239b45648e5f015a029c70488310f0a2b8440d8a0313c6259c2db84910df6372a743c0ad014e298404684d709b211e425c4c5998b2206a742c9c7123d382e7058e838af62b02705ce37158a20bc5708655106a2b544088e5f0c2e3a0c7058a0313c6259c6fb8ab917ea02b405384d69c1733346e88e0a9d0719544c0898713e626244b88a070bfe33340a48e0a9d03200473ace7513e939fe09f8aa49cfb02b4055873b0e8a1fbc3d68ad09cdb01940348e6d0c95321e1dc8c869cf71e1440e4e7987ea0d2273bc81b092233f273ac9e312ce16da705c3f507fa382a739c7d7107d313e05680a7189d271e4e489c69ce31bac55c4e6d901a39b2737c147154939b603280690c8e168c35d4e6b893237dc62ece330b6d257e4af8c5d063539a61fe881c9ccf1e3c24c8cfd10353996081835b1b9a100c6f5833c9cc70074010858c9cc30cf4611833a90f321e40434e5f80ca01a42ce86469cbb16dc260868e9cb719446fd4dbb9b7616da72cc6551bf5395e66386929cab26244c34e538ca2376a728c73f1001393e18c8e4d84061afa725c57d0c9930be61787229c9311fc35d4e4780d201943268e458afa192a721c0a9014e0e042f38e2a9c83337418c4e3f93ea201271ec1dd1b9a38ee71986929c730f1c4024e3780d201943254e3587722012719ccf512fd38c640282111c5f27ec47a83189c5b02b405386fd09b212145644e2b81de051a714ccb71009389e3fb8ad89c4b32dc40d4e2383ba38861e88e1f8d2638764028e1b9906260270cc0a9014e045c70bc37f0289385617c83189c27232c4c14e1188661a4a707c38501de0e1a706ce090f5a2b3441a8ad90de22aa2705c3b11569382605680ab101a1fba703cd85159138163c7881a9c071b84564485f90be27f46814e01815a029c6ffc4ab0bba135a6fec5dd0ff537ee0ee86929bf3036418e4df78ad21a3a6fac4031a060cec6f9ca0311f7278c47d499593c626526f8ca0718c6164a6f7c06900ca19326f6c3bb073937ae4b5898911fd37a64b289f313a1379e4c086929bcb12646f1c4711bc316dc60985929bbf02b4053808d14c201a450c84b9091e134a6eec373155135166a287f69bb70dd40ee87f70d2632fe65f89e099f333e42ca4dd984220c826ebcab91bab1c1c5544dd399ea27726e8c08900ca373e064816c9b9b040c2dd4dcb89ae2ae26e4c9590206217c4b185ba9b87370c18d4dc787ea324c5584dc58f0a1fba6e1ccf511d937064178adc9b7f1e2440d4dbd8b1605aa6ddc49109a536e655c86ff155136de1dc88149b6b074c34b4db384821b7a6d8c2410db533160ee8cc49b5f0dd43fb4dad87fa31ca6d5c3fd1b5307742204da79b0a2b626d2cc6d0641368e50489238882217642e89229b4320d46cfcad50df22aa26cec7891b31366e5708d998cb6206a6cbc62d0b2a365666888089b270dc40984d9183ba2a926c7c301067936361be832a9b1707740954d898206361e1fb833c9b0b1bf45544d838e8a360631688009aff1d144014d7d91ee27fc44c4d7b906a2b526bcc3010fe535de1fa834e908f27b44234c1183ba111a424c84908da30426bac1db18033004043429b85360a5614a843e9ae712442de4d71820616f26b7c29b052a111a6b6c2f9067935ae39487230a16139a6b4c7991a11359e0ea84010889359606a831a9ac703642cb4d61877611026afc36905f60eec18c4d5d8c32164a434c86900c535661e883691ab1356e4b285bc9ab320146abcc850fed35565f389e09aa7277c42ac85513e2350a6a8c0d90b29353e1bb8aa89a9b0dbc3fb4bff90aa27c45f74845908a2ffa6a5c4990b6d35166a289e69a931bd456a4d4793f2351663185949a870f444024d4181b20c6a69fc4d3157134f604387a710fa25ec4de4d3b84ca09b42ff85fb029a054427284df17f925064f5894087df116c28e848e87db0fbc03883ec9a7307ec1a2832e9a6f1a6c34e8bb90f5a2f0269ac5270a461aea699c7b9047e1b6242bc4b110ad34c629484889a5f14a42474d2d98de34ae6958b070df22daa695c7050dee2c3a694cb8d0dc22e3a693cb771a4b1bfc5d94c6f98de2eb2691c033006a28c437f8d218d7e290268fc36b1a3b012c0984d0d973217645c44c6f96e21bfc58a4c0998122db437f8b1098131b943738b0691df19545d148cd8c7e3022461c4a90dad21661b487f68863216c2188373143d10c642d84311a19215e3db86d68863216c42b8a2318de00ac0148027143e15ec51b87f70e0627744ef89e51496217c42a885912c627f447788cd06420f44529883114ae196c666881b0b6e06c420284310de2150c4614d1b8e761aea68cc24106993456328869292b7124436f485790ae216c44f8a1b0fee277c42a895b18f228cc2f28d15145d345e3da86d89a2b216c3838a1e9a270fdc113833a9a1f10346664d07948e1d1451f4cf3857e1112651c8551a0d215e687885b113e286c07c8cf3144e0d2c1fa87f713be)) (q (ReplayFast.packedGroup 6 0x22c40c4487b915e062205ec881017921ce44180bc810f21f4043486f90f6021a031c87300c521b6436806290a321bc031400f90a2003a427c84f001d2136426800e9097212c00748f786c623da611c03b18452fb601e8bec9d5f011c75748438056210a743c5e31d0d32ae3518caa9d5b011c7564c39808e30e2085c03b02150bc605182f081bf00a406f40e18052038210bc02b042d08560158214821b00ec08641098076042211cc03d047108ee01e823a894300fc2504477805a11da61fc02d187d11d60168474809b009c02640e38052038a2b5c0a50ad5013e013804e81bb00a406e4e198bc23862698c0351a6134be01a8d2e8aef02b42bb44b9808e12e2259c047096512de02384b6896b011c25a448d806a123202ac04100a915e605685788ae702b42b94575815a15d207ac03101e903ce01880f281ef00c407b42f381560bca17ac0ab05e90bde05582f683c702a40f14051808201420f2c0a903c9014e020805298830a346204c2d808e30b208fc043023d048602181208247010c0914249808a0922122c045048904960218124891300d42444225806608920f0c0a903c1091e0228246891f00d4247448b806a122a111c0330445088601982209a7f00c476d49638a3a34fa1f7c03507dd23de08187f713ba27fc47b89631e530d04793c2271ae735cc36e48438d361a94353800f042a210c4f588b89e4b07741b384409e4706743268f2180ea0fca78fca0319993c7625886de9e3713dc3984f198db6089c78bc33b1be6207278ac4f70f821cc2789c4590db53c466638696935327244d44f0f9aae35fa786c72d0d793c2e6338d989e130c64478c9e311e13c1e3318b7a934b27cc4d249e193c627843fb4f058ece1cc428e86ba93e31fdc4f889de9e0707141d84f018ec21d8c03b4eff84f60eba43ac875010d3bf615482869df718cc1ec88049df30b2c164833a9def104c77ac661103d3bce06a83d9063521c6031897b10e13bc633185b69ddf1cfc4014eed8c3a2dea775cc8312c93ba66df8cb71ca13b9e31888009227244c0434847908e003a498c97b12613b9630e8e50925b276c4964ee3857a0aec19d4ee185020eba76fc3b9075d3b764a8892b93da24aa76dc0c1031a03da76cc49109ad3b5e0ff83ae9dab0a1c1d74ed38f0a3b4624886d69d9f18744004ecd8e7627c2765c10315d93b266268dcc9d8f32dc40149f193e627c44014ec58f0a20b2761c6551d831e6440d4ebf85060eba75ec899025d3aee24186ba9d730edc1d7818f18093ade3b2873299c71dcc671493593d624d275ac301081a0e72759c241069d3ac603980710ef910a625486da884f10a404a84269d1727d44c186331d1620126e7c3af076a10646e74eaf896615242ab87ee9d5b10646164eab85b20a1a754c6430c8201da753c6190caa376a752c6590d2e14d42db4e9580e601d41f54e7f839610aa73bc32f065606640794e7187822d6a61dcc3b006a1afa725c3591c8f0c04701c3f7067527464e887f2998701146614def85f60be459b4de99532026a6e5c61508c613f26e3c69b0d3a2ed26bccd791bd2373243ac9eb10e934fe22d84fc98bb2e8c2f18b68984f1fcc6f485b69817205c41d49fd810e042443d89bb1129261e1fa882c92cf0bec18c481388360d3a2cecc0b15aa167456688131c0525764178ae0902725746058e950b3a2b342d980ad014e2984046861710262ae424c896715c2372c32d8c5c92cf20bc4c3495d930e20bc30b8e950b3a261c6a4863b157a302c6138ad501162864046806915c21f5432d880d1b8e280c4fe8d3f13c627fc2328be3091225744b3897f0b3617a42dd869302522a926e3c59d159a302c56a878f1b323a526c8c0f9027a2a92613cad5159a2b443c3882f15c2196c40d89fd13fe25fc6e58693157217a46c84c0b906a261e6058ad51bde3a542ce8acd0c2e309c2f385e3154a2ae424c8add10662b8432d81dd0d26260c4c0898713c627cc4c4896713e2281c2df8d43199a340c07c8dc71559383617c8c18984f302c56a8e0d18162b5430b8e950b3a37bc6138acd0b663a1c55c849915ba02b405580a9014e196c72387ef0f0a366450189fd0d76278c4ff85af12ce25fc2df869301f2077473f4e478e761d74568879919ae3662613c5b3184e2b22706c83315c1366e3a28800984f2b343728c26981737bc74a859d0b66302c56686eb184f3a1c55c4c0b9bde167456685e31ce1204e26c84d708f612e22cece47105e16746a48e471432298460586090c16204c55a8d9b0c7601a42c4848f0b163a542d980890c2e2b8432d8e0d15aa34fc687881f15620fd41208c269a7f02b40538a0313fa278c4ff896712fe16dc6fb84911a7d204e141873710260ed26cdc59d1a923a5450c8a610c2e392c56e863b0eca2af435d86bd08ca164c4ac89ff13fa39dc3c287bf1b3539de73b86d89c97352403280690ffa392a670c0ad01561eb46704ea38bc6313a750c9e312ba164a74dc74f1d353a7e66885929d3b278c4ae4e9b88e23a662c98be797ce257274bc9f51001372e56a8ae10cb637da2cecad10b3a372c7234e7783f6302a6e5ce95015a029c30b882f106a2b8456a87890cb6206c50189fd13c627fc4b3897f0b6e37dc2488dca8b3b39dc03280690b3a19324c8c9e3132139de41a8e9515a2022c0468ad5105e) (ReplayFast.packedGroup 6 0x3dfa803c7ad0dad401674e84650b2d400e317862b10d540061b683c385f60f0a7ffc095048d3a862388ea098c303646308d509ffb119435f4ffb8c563fa27fccdf715f13fde5658a8b18013fd63838b6a9fe727ac4ff8aff06fe2d327f8c4bd0d1d3fbe354890c9fdb0eec18d4feb8c363fa62b1868e9fcf0db43fb4fe58d7e1aec7f1c2b104413f8669a85729fbf0bbc21f4fdd822e0d2a1e1c3c31fb7083418c4935926a24a27ecc2ef13d53f5e5df856916dd3e765018a071d3a33ec7ce88da9fab33ac2c9493d927a27727e9ce550d1d3f463c78cc91bed3f3e42688949f9b091401081fb18753f2e626881a9f9318642ca4fc7999a3c947e2c85d14113f0e180835906753f061778365087d3efe18d839d1e4a11040ba80b30346055406f8fbd911222a27ddc40d06793ee63518799121a3ede500881a9f6b221406f4fb38aae12ca7d8cdcd168d3ebe46788450d5209c27d6c0ed0b613eae2a485729f53213444548af86023e1a107c20f077a0bac13288ae9f4f05445fe4fa5911221b27d1c0a501421a5a7d0c9090bfe3e542fd4f9f971a19445cd4ac5958a006c00b801912a93e7672a85b71f1a1a3a4edc2ef13b53e6e23b800f12653e3622985350b2a164c06984bd0a1a3e327ccc2fb12193e5e7ba81529f2b16dc2dd8f8f035624340a982fd1f27212c4544f91834a02dc0ba8152915f1d244574f8f8d361a847c24f8d88ee24a449a88450d4e12827c5c89310f13e267978f87921a28027c1c6a10d3e1a6c01f85930b2a11c40698f829f0b00fc29d8f838942003c49d4f818c563dfe23985929efb13a442589449ef72c9c3288b249ef32dec3288b789eef3a744b94c7d87fa284463e881e9eeb229c5f44f7397d2221c06e4f7197d224942744f6f86e60da45804a11877628427b5cf6b1edb195432d8b8a9ed72e643288ba69ed30c0419d4f678c3a2e8a7b2c6790cf6006a7b1c54b0aaa135a7b0c3f7078210fa7afc2831d713d762b3856118013d6e26787ee9eb3040c2df436386c62c0c1bb8ae686c70d8c1b08ae29eaf2d143a28b409eab18745d34f5397661bf458d4f5199c601dc7a7c4870d813d3616c82dd04013d2e11f86de9e930a0c78087329e8f3c043984f458132154439c89ed05093d0e3758aea9e83077434a4f3f8aaa12e279ec61d173d3cc67988f3b87fa207a79ccbc50e8a2eca79bcf2f168e36fc5a24f358f0e1c82799c3c11afd3cc66818b36951b2a345df874517593cbe206881e9e5b02543424681806600c4197467d8d02025c33e4f2b8126023c3424edb83920482550cdeb067d2a760e4812495331be43818bae952b029c02a4a9195222c0c1ad8ae295230dc41ac8ae6951b1cfc3a78baa951318745cd4a859682295458e4a8195e2040c59f49d793ae200440183c70c3a2c9a53ec61d12a9292600e8a4894f338e4400874f165129d61e3874f14aa29c65f2880294db011c02286de94d31cc44f6878294cb2d244e481ff0691298636089e383fa278a52fcae506fe2c7252ac211188529260748a3d865e0cb450cc2af0445275e4eb880094230bec1b28211063128362f287fa93ff0fdc1ac843e93e7178c3fd49ed8e620aa439c49eb83ba0dc422349e3854a08824edc30107ee0d64118833b13b332a421f49d78c3a2d52011ca4d0045275651c89d493a728d44e949d1945227424e7ca55139d272652889c8937729644dd49b1949226c24c6ca3113192626512898892f728744bd4975948a25d24b8ca4112e125be510896e92d728b44b54955947a255204dca190135254e50c8952929b285c4a64041805e010201bca0f006d245e012891680ab00bc02a4051805e0142029c02f00a5013604f804c809f027c027404d80720132027c039009d026e508809a8037006c04d40198032026a00bc0170135008e54a802293ab2a0401149d394fa008a4e8ca710045273e54e802293932a6401149bb9542008a4d8ca910045263653c8022931329b4011497b94ca008a4baca8d004525c6544802292df29a4011496b94ea008a4aaca850045254e5308022929b297c01140918122008a047c08f0045011e0238022808b011401140418082008a01bc0370045245e50680228127024c01140438086008a031c91700c5003e48b800e920b245c4824897922e225a433c91710cd223648b888c810f25ec043484f92f6213a4a5c97b12a921be4dd886e90a326ec428484d937621324a3c9bb12a5250e4dd8946925f26ec49748b393b622ca425c9db109522ee4ed88ba9127276c449488993b62222432c9db10c9249e4f689b0924b27b44a148d193da2342443c9ed110d233e4f588ce917f27ac45f488f93d6223a46dc9e311b5115e4f18456817b278c05e490d93e62742456c9f3115906264f98188921327cc4b848eb93e6242246cc9ff11b122064ff888091d327fc4b742a1924a0a820fcc92503f121f6492887c90e7249443948e3924a2432451c925114523864c4897491bf26244b542cd93920b32457c9c9115d1fce4ec87f291bb275c3f948db93a61fca46cc9cf0fe522de4ea87f28d5b263435645199296146245ac94d0a31115e4938456861723ac18548b391d20c2a166c8e3059922c647082cc8543237c15048af91ba0a82456c8d90541220e46d82a083f322dc0fc4881916a07e20dbc8b3036d0626456818890fb))) (q (q (ReplayFast.packedGroup 6 0xeec5008c7d11d624245d6839b1a7617ec12e8bbf09b61d9439b48d58be643bc5018a01141223ac42e90ed11a943c62f487fa9c2f045c2f08e1691ab23c417d8b831526292c1fe83bb06ca407421f831b12ce0e741cd83c305ce02cc10388d520cd43be2f982fb21de3cec33083fd07760d94177881d087e1e5c3c4891d123623c447583c30636259c1ce839b016605dc1038c44a1df0ff466685831725438617d858f0afa438454d8a53174a19541fe83bb06ca207c5018a01141223c4475885d12ce0c6c1e1839b073a432c21f8207029a054417390e8a1d716ec34b80f919d9439e474897e878b0dac1e283c310d543862c7890b106a43848738a0314022824478885d21d643b61fe8fc187763f02875c8eb05f62a4c52583fd07760d94220843f0636259c1ce839b0786076c17380b3040e43a606f8885119e21147f78270a1cf0ff440f857b1ed543966d68ba0a1c3242c86690e0a1c715242ba50e186d620d41fe82fb103e207464f86550cc22a0c5618ba10776432c85d8797123a21bc47888ab078a0c6c0678154a1bf2a540a350dd8ffa20ea869c75d0d7540ae31690949217242c8698b1706ca40aa86dc6c121b3278c39b50d793c61af2815c90b21a640ac58b50d58ace1a3a869d0b1140543463b786bca18b187c86250cf97821a745d750cd94122174865c3fd21930eec79250c786ca3efa862c14d0bfd242e4858f3aa1872424302495b844e256a860c6970a1e1a4a85fc2430dbd42f626d8730a16f08f41a4500b8dae2e3a485c90b0caa402c85b50bb85f60eec792839d217323ac48d50b78afa2e8a805c90b0cbe198432a858f0afa2a0c561900b161921de17d831b073a0e6c06981af10ed314e23784a09217242c6298f3aa07b03646a24c538caa2a0c5618b0d16f62e8c1fe903c9217242c6298f3aa16b1d9440a4c538cb6314c859c583161542c665390af9ede1fda856c3a3073a0a44162900317d140a628b886a98a7197c33090290cb640c462990ab8b062afa636c707156d314e315862f0cc217cc17d836d18da3f9c4ef8cb511d6314c43488a507fa40f400181551bd940f61b68fe713be32d481e4fed86de353406c89df196a3fb26b2c7650d810f1617d83c51ac942a617d90469217242c58b8b091e76299c50f8aa705f6198432f83fd103a3dbc1dd90370fee277c62d8cb511d6357c80b839b03d60a3c16290569217242c79d503384ba1cca485c6610cbe242c814cabb14f62e14805c36d20161fda485c3fd121602940508ad70d3232fc7f3490b9216196c1b290329217196c48590a92061242e48e890b0cbe19842f982fb07760d9421f839d05ce40a454b8be9114e05548338c5f20c940a67f389df196a40a2854c36d0fee309480b4c6d86da31b2149c3c910060a4c1cd4fbb86023eea853c3fd213d42961cd839f06120552851c6fd0e0e2ca4850ccd31641427e1e08da8a13b2ab400b801b0032262284dc1290d253bb63168eeca133187432a8e39196e207a52dc4e91292018c52d800ea12f06ac05b8154a12b355c71c5093836a19645f45091803225ba847c0b301bd423600c89c8a1173e9406f508993f239543494fe98c623fa2843c65b210b15ec5855083816216ea840c799177141fe2af8696a0fb196c2bd8b94a0f700a4013889f025941e62c18b78a0ef12143615075822e050a839c967078641c61038bfca0df02dc2dd500185f60f0c18d8851016622ac0aa4c6d98da4002836c1a70d25017617d89f513de23c446d8907073a0e6c0fb871d04e20174106815501a60c7a835c8a510d141a638e8270a0cf0bec80b831b01a60552832c0d30b29326e3358c9aa0c7150c2db50618cd633f4673502d8cbe40b282bc87520ae2fa282fc69d16594176597878f1655416e5968789165d41660ee8ae4a0af21a481a8846a0ab1a8434f8846a0a7196c2dd50518dae12bc61d504f90ea2fa443c884b10d2400c81a504d83fe0a12825c84b035622a40aa50498b062e5a81ed03d1abd411e1dd901ea08b0fdc5a6504392be1652820c2410962404a81cc7f713be316c81c503d8fee277462b881f0cbe198440e89df196a405c4758c5b040e00ac17d903d11d6316c1068207042200ac17d862b200621c45f4890d0f421e9416286ad089e0e6c18b8596a07b40dc81e8593207f113c486503d909a212c455887902aa0b141d1503b90ea2fa4434900308e6166a81cc87510f22fa44349003206a212c81bc0d31a8940d623585929f170cf477c8f8b021540ce65387f72063160c5ca502f88ca1b02816cc890d1d40ae50188f1141221741fe83bb087e40a612b896691ab22a4455884b11aa40841384e1995622a9470c8ac0988b05546228270a04f2eb43c48baaa04b1a745c84faf8c5621a47d788daa047177426c50218d52236a80fc0d91e4a32ec18d501d8776406e0ea8440a033040c571501785f60f1480ac0db0635404e00d801700894046391850b0e513f8e35f86bb03f63f8a807c8a711a209c41d080b302a940362bd8b96a017277c4f48cb511d6217417d83fd0776402a7dfca0910ba28044758a0311e20bec1fe83bb1f7d21de1628876a0170c6c1ce843f1e4a1104059817505ce037c4448878a01308c46fa4f7d8c32280c5008a071d3a236c4848e550b261a7c350869d0bfe17ec347847302a214cc7be4f7f8c42) (ReplayFast.packedGroup 6 0x43ca88bc9ef11d217ea88ac8e313f5444e63188dca2230ba421f4d4186ce3502887c45f0a9e12ca886c4650196165a645c7791915442e3708b7ea20f00fc01d85bc9fe71a8c4864ef380c6255a02ac055166a3fcc7799106a21315ec591510787fa207c5008c83192218b430e8b230afa2c9a882c371214d440e3fe883ca2030f241e588690c621d4440043cb8c660f2c40250ff93063a2c7f4886887930f2487ec753100543ee67d8e9d0b7604a42ca50bb9d3a33ec72a8595213616ea7f9c055166a2ccc7f98835165e42ec779c6550cb63bca87ac705164143863768b2aa1772c0485d870521c143ce08485baa1df185c6db50e186a20ff4177881f1412217484a8ae521e22c8285dcb010e0a0ff440f8a0910ba2c041779095140633ec5908ae50dda2cac8788a5f060237d411386db188e12442db8b24a15b1be4594509586e20774222500186020cf47c580b1016e42b46a24ff380aa2cc47b7805516622cd43fb89dd18ae0ff440f8ccd0caa3bce5928583164d3a161188f6894ab435c399455f8e0e2c8202ac05d16363a141b28b1b00aa2ecc2af8a5480ab01542afc8f513f638e431690e0878b086c35e405580aa2e243168e3913ea310c10190fa80ab157c58d9095179e310c10183c705f632bc5bb858f15be2a7c52b80550bce343457f86510cba196477981dd078a18c42b18e391c361a621e2c3c520022fa41fc90ba80ab310c1e382fb0636032c58d8ff31c7227ec42e825700a9157e3fe883d0fae2c6c84a8bcf1886080c1e382fb063632bc5bb858f07861abc56f8a9f14ae157c2f38d0d15fe3bcc06781dd211218c44389073136a12542db8c2712ca1aa46418759100542268448e388abf032c1e38b1b15be2a7c52b8ff31c723d744fc89fb0ac6157c72a885d210a1a4c02a886b03aa0b9c5f4509586da42541b6902b21c32e247f9c57d1ea93a1602e8b1b17a243cc41a8bcb20ce2c6c41a8bcb05de0eec7f98b1b06ca0eec4b3820305f60c6c0658e85106a2f2c56f8a9f14ae42cc5c490e115fe43d448e891921fa3a7417d831b01a6405c4b38203078643bc87c50f596360bbc02a85e921e93a1658d883517963a14833c6f917653a1658d883517960bbc1dd8e851fe732d448d89eb1fe62bfc87890f49d0b2c6c1b283bb12ce080c7428b89106a2f2c83390fd978a43ae3b286bca0cf2c6c1b2901707760bec18d896721c22bfc103820301a6032c1e182ef20ce43ac4bf89191bee01542f48b76a1d72b7c54f8a5721d6260c87dce9d21f33ff42c9506796360d941dd8967040e0bec18d80d30196438457f901707862b7c54f8a570c5643bc434907312321aa402a890d0bd217844b28b7720ce2e6202acb1b15c227ac2238ff315fe073c0a390f100a93a1658d883517960bbc1dd8e85196a246c4f58ff321562bfa742cb1b06ca0eec4b382031d0a1af287bc85d1315437e10186bc9d0b0eec17d8b1b06ca0c6c065858f106a2f2c1778ae114b21cec3bc87650ef615ec5e28077173205cc742891913d6111c7f98aff039e43c42f390dea1eb1c145bb4e8587760bec1b2831b19ea420c4b3820705de2b7c54f8a5711b216dc35486a3092241cc4268bbd0ace222c36b80df0f0a27ac74287e4a1e7017458d8bcf21e61bf45d950f380ba43cc5e850efa1de1aac46c50f380ba2c6c5e78fe713be32d441f8d5f04064342875d0ef0d1e159c87550ef8c5643ae43688d921331aa4425508583b606143495067908a3efe24a85b69217095c4f548d58162042a02ec8d500ba242c584862d1c7227bc62b83fd21323334833490b80ba235448583fd21323efc66690849f7f163c7df835106ce2b8c855c5e70ff542a664188f880bb23541e382fb21520ff484c90ef0c5a38e44f7890718ae0e7440f8ccd193e20740d790eb21560172877d09906ca3efc6669078a1d72a0c2c18a7e80bb0bec4f7890707360b14043886f11ae22ac02e50e997ca38e2870c36b1a8142ae8558ac2a0f341e45bd50c797ca0c6a854c8d5215242ce2bd857d1ed542a62c783fd2132431c40f50878c3a3d7671c8e1b0d1d31f630e8e38941b02947ae48d591aa2c645068b0918fa195432d9067a1662c327bec367215131f61dd83fd14ce287c55382fb103e280447589090736097463e8b0d0c3217ec69d84db16261cdc3b28f7d161d31f61fe881f1412217486582fb07762804475839b073a280c5338a1f0be631f485950498bd23ebe1bf87fa98fb33ec47883bb05f616dc83785bb11b6114c0d581f7108e212c44888a902120d4c8334a0d91aa421c2c788d512162c641fe8835162a299c50f881f140628045038a0911e233ec72a885d21962b8c2f3857d161a31f4581837f141a2a54583856921d6421263ec2fb07760ff4475839d02a205341cd83531bea259c18d82c103de0a3c8744a0d86fe283246ac90b21c223545c38c7d0caa196c8248ba498fb0d941fe90a915fa0eec5298adb15360bec63e881f1406280450488f111f623ac42e83c3202e259c18d839d073610fc10380b305ce092c7d78f691f3a2d2c5cb90e586fe33ba807c0f90b75235617d883511aa43941fe83bb06ca0bbc21f891d1236246447888eb18ae0c6c4b383c3073a207c40e8c9f02ee081c0d786550f2e1e245418ac3201e2fa2872c2fb17062e845498a4b15a6439432a861907fa)) (q (ReplayFast.packedGroup 6 0x1ac0f08015002600448c2918f139220c46908022a30b28a417c8353230a487c19e5185802a004c00888fb120224744f4843f237200540098011106646140115221905e294290fd1ef143a0c34018802f01f204fc09e85e10709176e03581e123de2874514830d00da00540098011139e0fcc04d921f0bc2176c4e48a3517c2354e3168d52a43f47bc50e8a2905f20d4c018802f002a004c008813f01f2487c4e4833d120227a45f0521f87a228a417c8353002a004c008896f067a23ec419891d1fbe008a8e2c7c92389026e514806d002a004c00883f507ee25ac1d7809b1059487642a891aa4370b54399521985be10b290bc281083a0eda90ac3d10066247448d88f119060c645f782110e761af4520521387a2100c17c83531406282447888fb10ba0c6419d92118496483e1e8843ea41b0be41a98401020e0cf2838c20d20e140561e79014a263283c012833703d244c2905c251144132863fb8ca10881482633584970b6d481e0e7813e9ac30d4c1fb8d6081370b6404d87c5050d48163c4881ca40728a42d982f906a60054009801101f204940e0833d038e0fdc8fbc3b112d544c68988846a3e311b44254c85990a2f828f7c011002600548f889c923de376c8fb89d30afa2554328857b13a947de00a8013002247c44e491ef1a9a277c62d8d50a3df00440098015145247c44e48d4d13ba33d48fb8a3523de18648fa89d4a3ef005400980110afa25542bd8a3923e719446e651f194520be41a98015002600448f889cf23e6480420189d323ee2962900c3d101b218b48f651f7945247cc20083ff0022004c00a91f1139e0f440ee83531c8a15ec2f18a39146247dc4c191d723ff1a642b491fd906629328ebc015002600448eb8a7ca3f3196483f51f782060be450b8a0f004a23c447d8cfb225e0c6419f913103d2211c8498be9092e3d628f9c011002600548f889cf07a2077451482f906a6407c22089d3123a15ec47d8c19147147c651483530022005400991f113aa15ec51a918f05f2407c1e783cd105e296441a802301b207748f980ff01f647dc8fc869323f719548fa51f994520be41a98a17141e00944c1897f13163a7447888fb18ae217418e833b19b211140f482e920ad47de00a8013002218648fac58312a9463e8c78a28a3e7004400a801323e227542bd8a3501b2077451482f906a604ac44c8bf9067a463e201918ea3e328a417c8015002600448f789d30afa25543288e65231d47be514810303ba0be41a98a17004a0364095889b1132316c65a8bf919ea354418d833d226616ec2de862b0c5e44d61e6913492bf03644af8d50a3db0c6c47891eb93ea350a8f4c74f10153916035806f1c8a44a28f3c2450dbd47963cf887490c300d401986be88eb24a4430804d01b211d2209c413067a06cc40f51e38166054a1ebc3d721f9478620980ff0679477e3fb8dd30b79477632a881f23b717fc1fa900182920ec2488c8511221103e2068a17141e00943fb89df13ba23ac62b8bf9199a103c40e8c9f2001476631a880098eb31d418d51d7802a004c008862d0afa274a8eac44d09cd41b632e906ca3a7041c2dd4d21806a00cc37a8d20a277036489d51d191b227728dec035005e005400980110dd646f280ec64f10593bd61fd901c881f103c77a4cd98f2a33628e7c44502fe10fa287c50d0a1e164a8e6d1cd088206040be8594a39b061c0c18594a3971e1441151c98782200a8e3c6511bed47163e5809a9aab35543fb5183806a00cc8c151c3879a0c62208c4111df220728e0c2810e6546fe201833aa37b134c4c646b399061acc40051bb8f5a332a359cc5b121a1acc2c951b98fee27228dbc0f9039e04f28dac1dd088224746538daea367311c69151b18dae1b6c3dc8244a35f1be401151ad8d3e1a844225075806200bc83a51ab8dce25ba8d4c62d1c71469e1e8831a94e329c418d51a593ea200a8d1c2ef13fd370e06c8dc31b9946861c08a1ca33f051c0a181bb03c146763af8730a337331c6fb519989aa438c26c519783ba35448cacceb0d25464e3708022a32320bc4e7518f905e29628c6c9f91caa38228c5c3d10d32386c405518993f239546fd518788e611b45fe518585de25ba8c1c73b0e9e1b045205181900a45fe46c89ee982737346098d50a2fb04f43fc813ea2f7073c3495179838610928bbc1bf03c145d632d8f30a2e70ddc3fb51718eae0f4c405516f8ed21d9c03b516d870245ae077832ca2d301cc0388780a2cf0ee4198516588c2152425c5163893a127c5f5516187ce0fa403b515f87ee0cf48aec9010fe5455e1579156a2b7116425c51598cb23d628abc18f07e545560818afea2a70ec415383b6a2a30f044ed514f858207bc1374efd87620ed416b8efc83af0f540eb8446a29b0cf4899840110e9452e3f88318a293106c1d751478a0e11d28a2c6a122870bf446d4bfb84162fea8a0c3d70eae200a89fc6a105fa243289ec37d069144d601f886b226944ee1e38623208544e633c87c9105944de0e0811ea26b15040dac1b517d144ce19e82c7067d44c624a85bca25f033c17f831aa25b006400d80428ccf199c673512b8f5a1b62894c031006a16c2893c4870d754496333881a984b03646a68c250635448e1b380dea2431bd4587511f8b76374c3fb511d99f616f288dc12f2233228c4b650f381a6) (ReplayFast.packedGroup 6 0x480c40883f282af004400a801301362724514806f14720d4c3fb89dd17f227a442e84b507d63b8c67a89df196a316c17c8a17141e009480a8873067e16ec2de8157212645dc8de80d30b2644c42379135063121ce0378a3900220054009809b12d6272451483530fee27745fc89e910ba12d41f583f51dc648344f38e5519ea277c65a91ef143a0be450b8a0f00d600c4017802501f2041419b813f10e6073c0f081b91d4a1a4c1d88be90772461480143eb945247bc50e82f906a601ac018802f067a03e41f5813e9dc728a48f78a1d05f20d4c018802f07fe3b8c899844501f2481a25aca2900de28e400a8013002227241a987f713ce39544ee8cf517f247bc50e82f9061a12d451a8a21070a3f6c8e283ff045a0cea8e2ca2906a60be40378a390fee277c65a8ec5202a27745fc920d13ce395462d8011002a004c04d896b142e283c0128be92072400c43580090452143c19d833f10e61a3a7edc031005e196475291b70b753b161e68fda852b0f3414a831890e70fd43fb89e910ba27944cb89df196a316c50b8a0f00da005400980110c9e19442da909312aa46f42c98873148a20b48e287cb0f7e059c14383b690e7283c01288730d4e113c42348739d8a1b4a0abca2906a60be40378a390fee277c65a901513ba2fe490689e910ba33d462d8a17141e009419f85bb0b7a19448498659114e21e40ab893910e646f42c9844b17da12828deca17004a1a2480183cd230b35bc18c5177942e009418d92290b2921ce0698872896b47bc50e85e5146228a400880150026103c1ff806f147227241a987f713ba2fe490689e71caa33d48f78a1d061a285c5078031005e0e1425a909317d2125c8fc91b70b7d12d6186838500220054009840f07ea163c514806f147227241a987f713ce39544ef8cb505f2221c8bb84b5079e0c6c7449084a2ef004400a8013145201bc51c89c906a61fdc4ee8cf50b763a2632885c38afa255225aca2900de28e41a987f713be32d400880150026026c4b591ef143a0be40358031005e03e4082813d01be07840dc831b07720ec2207ca29002a004c00889c906a61fdc4f4885d13ba2fe48f78a1d05f20c340358031005e0cf407c8385027a0fae0e781e1037a06e48fb409b945247bc50e8353002a004c00883f70776026c4e983eb0bce27243fb89dd13d22fe442e8f69241610fa1f5c011002a004c04d89d3081e0fac4e4440f905e391204dca2907ee47bc50e82f906a600c401780150026004404d896f081e273c3168e89242a03e49038d60881f026c91083eb861a01b4035838b07d60eec51483f700de28e48f78a1d06a600c401787f7194227740e78bf9240604fa04dc0150026004404d885914a212d447c8c83081d12d68f78a1d00de28e404d885914a217a45188a2907ee0be41a98015002600447b4833d020a46441dd8a17141e00943168e3913ea27bc4fd8e9d11e2236c483885d239a164c4b381f3073611bc233828f17f9103e41791a9139d026e51483530776277c65a896707ee27745fc8f6913d2217421f824b144101be8f78a1d14520d4c00a8013002215ec51a91770bc227243fb89e910ba01bc51683f70776103c6b08a59039e4612037c09b00de06e425a45738f5e210225ad1ef143a45dc2f0809b022a0c34018802f244501be514835323de287404d857b146a0054009801122ee17844e487f700de107c2e18a5880df026c04a830d145201b40358013076e0ec414383f3096a100c0378a58896b47bc50e8a2906a60be400a8013002245dc2f089c90fee27a442e89dd17f247dc19e81cf243d01be8f78a1d01360054009801122ee025c03785df0ae619ec41688310f7e008c4ba84b5237945de8f78a1d0136045404a8a29061a01ac018802f002a004c008813f039e45dc0de81b923f62964416922d1ac2176c4b5522d813647bc50e8115005e00c409f81bd00d645dc8fd8a59105a15ec51a8011002a004c2c189550c3206e404a8a2906a60c3448e891b194e320c2ed8a2d1c72273c41791b88bb701b40358015002600441db83b1050e0fcc3d787bf105e008c2ed8974a3ef28a41a98015002600442208d61077247da8fdd1ef143a026c08a857b146a004400a8013005e00c409f858312aa18640e781a114520be41a98a0f004a100c32a8d031406280450488f111f6236c484885d202a0cf419d81f30bf617fc6b08455016e3e4c0a9409b802a004c008809b0af6274a2e1c9dd18ae28a420185b323de0d4c77b881d193e47ec2e1522b8c5a350a8fdca2906a627745fc82f91df2277c65a840323de285c50780251f162fa40699003079a0c6a04dca290136296420191ef143a0be41a98a17141e00540098025002247ec2f085c313921fdc4ee89e918ae2fe442e8ef7103e207464f86891df211045f49229879a400a8fdc01100260054514809b14b2100c03581e123de287417c8353006200bc09f80f9067a23ec50191fb103d489e41a8a4c8b8716cc50e82f9142e283c00a8013002217844e487f7206e277462b8bf91dee207464f8f8a813747bc50e806b03c2170c04d5225876220bc1f94d2185020eda2edc6e91391170e018802f0b86173c09f409b8bb601ac0f08d210772026c91087f523de287451482f906a60c34018802f0fee27745fc833d01f2488e1c2813ca31f22ec10a4d218bb6)))) (q (q (q (ReplayFast.packedGroup 6 0x4451082110712475c4b088f506420f444e7886114821be491351d794420094186812707120054008801323ae293401891b6a3af218437c8a40a36f20d44e751b3879a084c19051ab8932464632885b6a2531a4c30b87f9225141d624884d4a07712440374913922610527e4c1010cca16ea66fc011002a004c43091ab148129664ee8c5718e528d606c8fc8946304741a743d987b203541904a2d99f6414a50bc24705ba486a507c79910391a062ae82e30fdd01be2ae84d2804b00540098011004a46ca035c0f919bd00d633185ba805f320c71a40258026004400a868113122184520806f146a009452c802f143a01ac2f48a3108e220bc4e783d10c5a164c74e89f523d247f2017c02514b2004c00880150d022624019806f146a46f406c81dd005e0d2c07c812b1136316c8c880318c5a3542017c03307ea106c7be8a2c804b004400980150062273c4308a41106a008c0128a1d00d617a483a4025a36e28e432d806f146a005400980110062273c41a80230d0226248de80d903ba465c3178a170d2e0094095911920a5009600a8011002615a44c6855d0cb61a044c48033237a00d401780f902020d2c1fa8025123a33ec6dd402583ba283c0128f25088a0f341748a0c942f01bc51a91b71472196c0098011002a1a044c488611482465c31781dd01b200c44e78835004600cc8de8a17141e00944c1897f13163a7444e8c5710ba04ac07c810106960fd4792844519b20f34174903aa36f004400980150062273c41a80150022004c011886114821fec2ee90758dee28c2018c01300220054340898900de28d43168d4313ea27e474e8cfb1caa00c44ea90751aa225ea018c031005e196c6a890530d2646dc50e406f802a004c0088681131247ec2bd91ef147225ec0378a5903ba196c9058835139e475c71052159c36350a905c0150026004401191fb00de29648f7897b0af628e40ee865b0afa255490586930d2e185c2b491290bc62632905c033130625fc67d8c570b76480c8ffc0f907ea0d2a037c0150022004c8fd91ef12f61a044c491910ffa0f448eb8e450bc628c48ff806f23f947fe0ee89f91caa47fa903c4071801480e331881ea3f700540088013236746cc4e451f78ca216ea035c06b006200bc8cf51ef80d600c401785e7233d41d601985e120e947163168592a37b004c008801506a21a044c4836512dd46ce51088610dfa29028d0c7c50cea20b20d4c1a70352207a8c2c1130711460e6ab8beea2fb1bb44b7517785b6091a89ac2ef087e44c64018ffb9906246a7edc7891cd13ca617f890c858f091c1a742bb858e0aea771c1f103d20c6215dc2bb087d00ce019886114813a266f585bc80670054009801100662ff64e486fd12dd2946182890c94531a6429b856a8bb702c45fe415788ce2ff2037d183101500ce0ab806f144a00c401987f9065d0fae47d8cfb1e51055e0088013002a01bc5128a2902ae0c044b58e89139e0fac01880330bb62964201832f0662475c1dc880513ea27ec653885d0fee110452881dd2341176e0088013002a01bc5128a2902ae0c044b58e89139e176c30b91290c5a28d2744c031006633ce1f083308bb7004400a801307d601bc5128031006633cc4fa89fb194e21743fb8a51065e0cc41c083b90bb533ce0378a25006200cc8b3880482af01bc5128a290062005400980110066055c1fb896b06620ee41f089cf23ae20140378a25002200540098a2902ae00c4019833107720cbc2018a5907d627d44fd8ca710ba1fdc52883810bb725bc4bd89eb05de47f20abc15707d701bc51283510d01055e0378a250062005400980110066055c47d8901123a27a43fb83ea82af0054009801102ae247465391b914520cec113833d00de2894018801500260044019832f070225bc4bd8231020629148d989d4881f188c40243eb94a20cbc1988381077236a44bd415794520cf407c806f144a00c40178015002600440198331077211040e7813f03ba25ea04dc6230b2901be514809b14b2100c0ab806f1d12282442e83ea80df01bc51c809b14b22a74514415780de28e404d8a590cb628a420191ef143a0be41a98a17141e00c4017802502ae176c42c8a510bce17a451a8a31081e23e447f88fb18b632d446f8e55123a280c8e685bb24123fec14a882301f2041c435813d17d2073c679440f94520be48f78a1d02ae026c52c840f08060d4c0358031005e0cf407c813d039e07840dc8e89141221748fb4e89945201bc51c809b1a1629622edca290136296403785db14712a7647d88739406342a2edc9dd096b315c685440f896a06f48f78a1d005e00c40e3840e896b01bc8f78a1d00d600c4017801103c20494207c13f027a055e3fc8a2901362964201840e813701bc8f78a1d061a00c401780150026004404d896b02ae12d42ed841f10e5176e1868011002a004c04d896b02ae12d48f78a1d006200bc8be8e89012a004400a8013013625ac037830d153a07042ed882c9d130c3400880150026026c4b58157096a01bc8f78a1d006200bc439c12522f912d6036806b03c206f40dc922482af004400a8013145201bc51c91ef143a0d4c018802f13921fdc4f38e55096a055c4e991290c2e21cc09f81cf1d121a4a439c4b500220054009815713a644a44e48a2900de28e41a987f713ba2fe4186806d00d6) (ReplayFast.packedGroup 6 0x390c7438147028a427455c80cb01f20f4424c8aa90b7e0d941088965196a0c82973c40719994b9614c829f088d4b8e28b85110d314b8614b82f0a5bf0dec195507f8cbe41fa96ec66125b7101c40f4e7d9b4e1e046c28ac10cb6022c044808d25b62aa437f86f915722b5496e909d103620d45008add190639f45f752dd8cb60df487889f3106a2a9455e8add03ba18b472b8d989b0b361496dcacd0dce2aa26c2cd8515b238046dc52d981620c6a96bc22504014b5632a881a9ba302242be85810afe37444a983b703fe0d241a7837f02414b4e2be8ac4a59b18643494e7d8e9e39f456a4e938c3a366a6d0c1fb044535ee3c78d7a8f03369c6d08aa9015a02ac56e8781259a1d3c3a28ad51d262b42966c78115ba2aa455884030116205c044842d259a2b4434e86f915aa4b4c40e8a0119062694401872307720f0412e83af15694b4e05680ab1b894b3655492cd0df22b52966caa90f0202b40558e93a59a1fba3c0cadd0d5e019c0348e930f014b4617388749d272ac4044808b102e10b474952cf87a238bc5f74e938112022c046873b258e2b1496492cf100627bc62b8d0b1d254b3e1dc83c11d7e2ad2966c7ad0dce2b32965cac52593162c2c48952a58f187466b92c58caa340a961c62d192132f6201896d19f621744c18a03197921ce67d8872a583060422052bf87a20be418d4d1d9a3a0bc295ec6631a954aee40f92b9836216ea31bc3d50c6e201295bc63508de164a95ac4650b314ace05480a700ca051c0a280bf01ed4ac61ae8340a55f297404e8a15235f0ba48d752ad81f2324a955c42d255307fc1db52a78f0a1e2452a8ad0a54b040433685baa0c715148314c9b99ea315c64d52a394ba0274202840717d14a8610e8330a53f280c5008e9d253b320c68dcd1b0b254a6e311929981b24a5e6a1929599a2026a949c6230b254a462c380f306614a3e1e9843ea51b100c60c528b85de111a944c3230d7e117461d528781b22a92942c32f017e39da3edc7db08854a0e14c843ea503193c6fb527f93be320c648527d815a029c24284d2a4f71d544004ef39de615aa93cc9510ad549de31692758e7e3a62939c623100149c667a9190a4df0ee4190526d9ff61102935c1dd1cad49a63168e50a4cf39546fb52659f0e480a931ced7048949864ef8be0a3071cec8c1525f8b02254a92ec303045246fa185c84d0615496e5f483d310d5496625986d69cdf3b442db4e0788ca1aea6ebc147028a02fc0924d1b88ca346c4004d4f9bae381c05680a9014e313c26b84d9157a1244232925712ca237c62d89e70b2e1fdc06583511a9e39ba92bc65b0b6d495626b915b09b1494e1f083aea4a31cf4390524f869a45dc1a5524d803e03ca4ffc3f7060227fc85cd0b90735492e1418736a4870cbc195819924854926195924787ba0f7c03b5245865e0cac35e86bf033214ac921c2b300ed49061c08050a47f17fc4708a06a47b162c2c489d0a47714b40ce80769f2f24242fd85ff103e14fc0d680b302ee0b2c437887917d222ac425905502a60c1c486417b8c0a17ec0d6817b1f2d48e65588019002e006c4e852378e062c0a91acd57100a48ce3448ca0a463207464f81a9057e2fa2917cb611c062d2a914c6d924521b5a916c7ad200e1b64914c4a50482011a913ca510606212a912c063136e1d62911c0e901e205b2910c0db23f6487e6758594928713a44a188aaa437031c76d497b954a006400d801712f5482e17c8353067547f62b3862b10c147ee0ed862f0d2547be1a4834d038e04828b2c4d922ca13528f4c0c301e9475e3c38b2ca37b3a1419d833d0462040c57a51b996022cac58e8b2f13b62c7a742cb8f1d0a2d4a8dac32f018639da8d7c2ed180145be22585b6a2c3022c044808d0afa16dc3288ac4802300448b0512d802244b2645c011191544a6008916ea083004482050138022404a7a8c0111ea13d260088f489ebf00447af409180220242795c0111e553d1e0088f46811f004404740438022010a049c011012501160088044808f00440234a6d802229b2754c0111d51338e0088ce29d73004475c4f0180223c0273bc0111ced32ce0088cb2919b00444664c3d802230f2606c011181901de0088076980b00446024bf380222fca603c011180d43a60ce81910765122e295848a9c8b198c40d4d238a3a13ea66fc37523692ff60c7816a93c3280c1ae89e097f70a941424a45832205b20dac537036929063df86de944b088c1984a1d8ebe008c3b289710df225ba430c65b0d1d15061e8880a80db11cc2368bfa806716f42a085ba804b082c17e831c802b040c0954013a1d2310a008c861148200cc00a8013002200940368a1d06fe2ff2510c7c3238101b64308a41002a004c0088025006601b4512837d17f925563ab83d3100501b60088015002628844e991bd00da273c4aa8ca72372004400a801310c229044b78835235d28e60e0812092ab260c0088015002628844e9857d12aa0094522857b147219440ee9128949b198c6df4a45824e0c341c4802480db337c522806d149a27d45f74a4da37a00540098011194e46e43fe8015002600444b78d230bc63912036c7fd10c2290400a801300221cec3a78745149a26c43d6803300da00542bd90070db2090c17987ef1d5e13347224a2181b22184520830d024e00948de80150026)) (q (ReplayFast.packedGroup 6 0x1d2c6ea8ad91c9e20cc5708c831a8602ac05687ef0f0a027450a880507720f544358aad154a07747898899113a315c4c1881d20fe4a8a556cdd515b24c7456e8c831a862ab440283b918b64c542328e4307022af419680cb0b353c4e04e8a15263a2b74129878115924c4c6708ad10e9a1d2c428888b1baa2b645568aa91c9e1af410e93150976022c034804b026204bc06580b1065a03841be858f048a3c4c24453218c3a324298fc45d0af612226dbcdb706314c7698988351baa2b626bac1d51ae94c6e6638860a633195430e868ea62f1d2c60053158f022b2435d8e4f26272b543828aa8a61f07ec36d52cb81160224046865125954c2e23184fa9c4f1e04564873b0eca389a8b9c41b069142ee6268ccc9d2f045c1bd834c90ab18b442a4e4f8f022b2439d876f1c4f094c56e4d8584a62b746c28d9195aa1c0c5544d8593be316c2c984650f022b243b786ba97cf4a7c6cc480993ea42ec4fc425397ce36144fa8ca71c4e36144fd885d13f239544f788e913ea3a745f38809061a094c55e862d0ffa1e04564808b0112019c032808d1c9e08746c88ab106fa369c560859501960cb41f8838b25922b1432891fb0d2617fc0ee81d5016603747de81529b231e04564880904a62af43168be71b0a27d474e89f91caa27ec42e8e4f043a36446d38ac09b231e04564880904a62af43168be71b0a27d474e8cfb13f239544fd885d1c9e08740458089011a16540658d91065a0e04552810323ee4b2a6c8c7811592087405480a701160224046832325922b1432891f71b9a3642727caa9157a297404e8a151c9e0ee474b832f07022a940ee89eb0b2a164c34c869308820b9c17580d70a1a21ac0da4e9798422af2727c06506560cc41c08e19818603ca6c2c2531b092f9e4048253157a18b44008be71bbb377456c4be793f239544fa8cfb1d3a0d443c08ac90152029c0458089011a2aa41b88359154a38642ca80cb21e204f41978ab901f208748298ae125922b1441986511bee2b52404c08b0112023484e880906ca2aa2404c80904a62af43168be69013094c55e862d1d2e202455a930b15b202340458089213a094c55e862d11e233ec9878d510b2a164c55280cb08ca4c4c560808d0116022484e87fd0152029c03380652592162c7279173027a03e48298ae108360fcc76b83489c9f1e04564837f15620f4417c8e4ea6271e0456493119cc63f92987c08d0116022484e8253157a18b46a885b311f623c49858ad9011a022c044909d0152029c5528e190bc20be455483d106320c6c065813f01f2093419f4809811a022c044909d04a62af431683c7101227d474e88f11886080c316878121f22b22985c253157a4c163168d54a59f0f1c538525f8782468a8b9c06501ee02a4053808925664c1409e516190aa2592741c65f19cd39f617c8353259d38be1e88e2e9c5b217c4f74dd1878e200a129c78115922aa49858acd04a62b643838ab91c5a49f425585e509222b04552917313ba33d48b0425395524c2c566878115923a8c55c870515aa094c5588e7d0ff60dfc6e84e7d9cfa09042bf925e9cfb17642f3878115923a8c044808d0db612cc00f802108fe04846248fe484a72aa49858acd0f022b247518ab90e0a2b544198ae11d064c3c11386d90db61e14248881b140633ec12985e70bb239f4552425395524c2c566878115923a8c55c870515aa20cc5708e83261e089c36c87851036282442e825104a6022c044808d0ff637441c0909d0806483a987caa926162b343c08ac91d462ae43828ad510662b8419a8e830116023498887850dae1b6412280210966340c2ec8a0311f64c3a741c65b1d054c46554878115923a8c55c870515aa20cc570881b140623ec67d930f0bce17645528dcd15814c3e554878115923a8c55c870515aa20cc570808b011202343fd8dd107024274986c40324154c2e3c08ac90de21bcc56c8ea31571437640b90dc9ba320cc570835115521e045648ea315722a9402581dd1ba22ab41be8ab12616226462b90b31a054c2e09781031d05374655281dd06a20c345f783d1070627ec42e8dab08822ad41fa857b1ba12ffe5ff89c2a6130e043fd53079ff6468a982c5e102494c0e07c91f6a60307f411152ff87c22052488c91107b54bf63eb8840a5f70a0c39952f981de0cc26c7c3f71b1d4b4e0458089011a18b430e92d31579407680e8692a5ef110422382bd05e14bc600e92f0a5eb0234979c46109714bc60fd8e769b4f161c2c289528f031e046d352ef85f20cfa6cfc3b9199d1e063c08ae11066367a974c57b22c22b02743c021096539f67ac8ac09bbf23b418c4db99c5220726c2cd8115791e063c08d8515811e066dc85b31b4e39f43c287811bbe3a1c2c092289bbf4ba4552865b0f0239f46d38785011602240468abd1bbe0df484e91970c5a186456e8ac51af62b342c592289bbf2af49748aa503ba16cc3c08e7d0f0a1abc97780891bbe007c0108121249d4bbe32d808b0112023436b86d9092209042db8cfb13064bb6349861925954ba63c08e7d0f0a369c9748acd06fe367c05680ab106a1fbc36b8add0e76124474090ab15793a0632d862d1d014bae7758800a5d31e046d3837f0cb616cc73e80ad014e02343628d7b15ba4ba455e862d1bca2ae42f49254a5d31b142d980a9014e022c044808d0bce) (ReplayFast.packedGroup 6 0x1fbc418878515c2206c32d86551582160c562406581520234045808900d242741dd8ab504a62b741dc87811592019c03292c91a92373c85a82868623197495c409d81520234045808900d242745568ab90f022b2410186bd0d7e393c232848515aa2af450a8317062a0c4452e8ad9013a18bc6a24a5d9b4e2a9455482ef1946246c4f54a15811a022c0448069213a1e045648aad15721afc2428abd015211944798cb518c6277c3fb8ad91b4e358c552431781521e045648aad1572080c35f8485157a1194046808b011201a484e9015062e027456c4317811a022c0448069213a369c5528aa903ba0364651889b04b204c204ec78115922ab455c82030d7e121455e84650fee277c62d8593011a022c0448069213a1e045648aad1572080c35f8485157a1fdc4ef8c5b08ca186456285831582165c18b87811592080c35f8465011a022c0448069213a2ab455c8485157a1af47278ad50fee277c62d8d630c322b1431589dd13d2217467a80a9013a285496481e714ba35bc223886d05de463a52ec1e7011a022c0448069213a034c19a8a5d142a075434485b721e612444488db1108e127456640a984a62b74046808b011201a484e878115922ac41a982f901522b643fb89df18b632d46a78abd189e11942c9861719ba443435e4cdd811a022c0448069213a1e0456482030d7236da627c08d01160224034909d15620d4c0548ad9189e1fdc4ee8bf9155a2ae46a78abd19ba177c560920d05f2277c65a901513d2217467a87811592297405680a7013a285435f86bb09a6080c39d8e4f09220c646c28ad50b6e0f3431590030cb21a249578be907fe11126a7c08d01160224034909d15620d4c0548ad90fee277467a8aad15721e04564927d09224ba266ec06901522a94046808b01124274558835315b21fdc4ef8cb505f21e0456480d91bf2080c35f84651945313e054878115922ab455c8c4f015a029c26c8465011a022c0448069213a2ac41a98ad9157a1fdc4ef838519464acc94340a984a62b7441a8ad5155202a43768acc815301a43c08ac9156202a410186bd1c4e094c56e8835011a022c044882f101e10b402a87d3156a498c36c4cbd91462582054c25315ba02a45018781159220d456a8aad157201a45548cbd159a3804560882f15c2100c32d8d9d10462b4471392a681530234045808900d242743c08ac9155a2ae47518abd05f20d4c05480a711e223ec18e8df901962a942f4813f01f220bc736833c997b20d43768ad484a70234045808900d242743c08ac904a60f4439d8cbd0d7a2af4101862d1a9e2ac466e8ce09a9f094c39d8cbd157a1e0456486bd0406353c552862d011a022c0448069213a369c6ac8ad89b4f2ab48248ab89a9f0234045808900d242741e8836701b20c8462f8030997b2ab455c878119a62b224b3ccb512cd31ae32c85b680d301a46ee8aa900d247fc1ac8ab092bb31ac2c9495381960cb2034c78115922ab455c806700ca01a46a78ad91d46254c6fe83811b4e087435e92a32521254e6a78ad9197a47fc5568ab912a6280c74e80ad014e2b0497a8e1509ae2b742f4895c997b47fc4a98a031d3a2ab455c8e01158232f470a90f115ba25764ae8aa49a9f319c4a9c95315822ab455c80ad014e353c26c85c509a5353e6e48ad912a62b045568ab90f022b242328485157a1fdc4ef8c5b0116022404685831aba2b124a9cd4f12a62af26a7cdc915b21e045648aad157202b405387f713ba33d46a786bf09a6087424892cb0b6d353e6e48ad91a9e2ac43fb89dd17f2277c62d92d315ba1e04564808b0112019c04684650b26165c30c80cb158a4b2410e86bd0662389c1f08ab505120fdc10082271ed14b4e6e48ad90fee277c62d8e1584a61cec5568ab90f022b2435d9315090a2af26e4cd4f15621e045648aad15723a8c55e9323158232f48788aa525a6257410e8add2596372498a4cbd95820e0455281dd0f022b245568ab91d462af44ae8add04a64c5439d8c5b0d7a260410e8e1492bb2ac441a8ad512ba040c0ee865b197a414a991cd4f1562022c044808d2646160c4178ac5258a2b82991c78115922b74129873b2645353e6a789538f022b245568ab9090a16042bf8953263b087435f4d4f9a9e4c7456e53238d7a08746d3531d957a47fc56c87f713be316c98a4d4fa3fe2b6455e87811592022c044808d1a9e2b042c18ac50c321fdc4ef8c5b0b26119435d910d9c9e36426a7d1ff15b216cc886837b0bde2aa46a78ae110621c0c56a510d957a2b643fb89df18b6277467a8aad15721e0456480ad0152029c98e9323043a4b2c2db85bb092203e4269910d02794c8e3c08ac90d7e4434197531d95b22af43fb89e71caa1e045648aa51e26077470a51ff8f022b245568ab91d460df455e8aa91bfa43c45608aa503ba3c4c70a898313163a7467d885d262a2b7441a882f15aa2b84177905323fe425298ac7811592094c31693138e764bb67038592a5a71e04564806700d21af419592a39c9e389c407877e9e27007410e8e769c2b022c044808d25964bb26eac3d119c30d4c70a4aada63a2b749698dd5140233845548371155a2a926eacdd515b24c4c727883315c202ac05687ef0f0a4c5425d80691b324c7c5604ce195521bcc6708acc9c87091436d4ce1a63a2b74129878115924c4c6708ad10e9a))) (q (q (ReplayFast.packedGroup 6 0x3b7e37a8b92984b4dd49b689df190615ec2c0857f13aa15f45c58c2517263a4e3a78ece984b3a4c3dd87bd184a0064401841f1dbd3a4e5c58e9317221ccc39d8ecea6eb4db44ef8c830af616042bf89d50afa2e2c1418b9126ea3a4c5cb53758af64dd45cc8b0b0af64de2707c32b1c1e0cc29bcc8310df22e4a9bac57b0b0215fc4ea8283172207fc9b689dd18ae4dd43c2879926ef1b645c75375902e42cc40d53738d3a35fc3a28c2ea6e315ec2c0857f13aa07ec58586fd0e0e2e349b7ccaf16cd4db69b287f6a6d715ec9b4c6f116154d9e3e4882d0aaa1b7a9b2c57b26c70dcc5854d3d903a327c69e5283853e4a0a92ec35924b94d860b6807703860f8c13b83aea6bf4d7c58786f117514d7e37186fd162148ee5d886fd16310196032923aa4830194920524380ca490a924c06524914916032924480230194008512d80ca44b2645c065191544a60329128a08301948204f5180ca3d427a4c0651e913d7e0328f5e9e8f01947a3401980ca006200bc065002d006e032801a9d5301947544ce380ca338a756c0651d593ae60328eb89e0301947804cb380ca32ca466c065119930e60328c38987b019461e405180ca0142029c06500a530b60328c2c80ef019403b4c0580ca30125f9c06517e5301e0328c06948b0ed41d781c314894d768e887f6a6b71edc25486dca6b31ed468b86d7095202229abc75f0e694d5617482c50fc94d4e0ca916aa6a30edc9a7c18f02d94d361b3912ea6970ac4198508d80ca006c8464de980ca19d433b8de8a693211c43582fd14b94d1e0328ea90efd4d162018bca823f161c08f534398ce480a923c065248d4d060ce83f086670acc1588332a67f429c99ecffb23914cee34790851de54ce603284d309a217a4028533780ca2fcc399533580ca0f941f183a700ee23342798614a123019400d9090a6670194008876f1d75330e032834d0db6330c36c5331883a0ebc16c882c9e07072c781532f85ba0912996cad110d94cae2018822a6531cdc39882d9050925ae0328019002e006c4b5532787ee0d747304887821203744438890a64b0b5c14253238a9e117c27d5315804213d414352f582360d3a974c01f02414b4e3e5882ca5971cfc59652c982c20ed295cc79916594ace598835d16394abe1e0840e9f533ea406e52a790622cba45fc8bf11714a8e211842121394a462338ad0a51b0f4c943c2ed087d49f630185fb035e478a931c62d0cb637945018a01140e3a7467d8c831caa164c2ca85b71002201443084730306127c3ab8ef2821f043c0474e259c4a2002928ce2d1001489e3708b2ea40319dc84e51ff85460bca8ebc0bb02a5463e12e8722a2c7090c36c5147921a2804412513b9c4a366a89bc46524e9449e15783aea21b4724879ccb71e75414662b88e9103e206c2fd82cb0a7e34f2826cf3b163d404e58f830116393fde4198b2e9f6f19443474d8786a6361a7cac69b1f1f18b43a78f85a2fe20027b2cb57160a1b9c5ac4f4596ae08445824a85950a2c0a76cc35306ca2c0a762cb1f078246e2751c0710c9939b65ae874f16ad393e0ee835b025d389e58e8ae5163e38561ad83f7213d3836706874f1a862ca2706cd43165d380637286e116e137765978b2b0dd62c826e7c065002e44b26e4cb7f1b872cac0188af49b832cbc8eb8b2a9b6f1b9c3708b149b4f151c28d85749b2303641b38d8a9b0b0edc0ff82469af7309c3f9849f093a24047304d6f883e0eec5b04d4f86a60be408180d903ba30646be812a98eb31d460c4c8d991a28426a4c0650032006c00b89ce99bb135426b8523091d330e0e38c2c99470b740344c4f954a2bba034c06500d130963a2874f17221ebc5c94bfb80ca19ec7b28019002e48e40228043069d2b86776880095ab441c56a4add86de309202ec30d00b92b661ad928c956b0be455a47cf86ae38323e6c065031a01da324c7cd01321f3a322c64500e6192256ad06f1f292b463f89226959b03648794ac9902e0152036c02b00d92b0601f9162957b0c3402a405d902e017255cc2fb22752ad61ab8dc29563332c8284aad94863fda554c69d24a12a961b3920094bb0d947624a398ee2449a50ac4511f091e0622a8f8e8b3b15647a241b5814a06d218bc44d228d094e16a904c815b07f45fd40a9818a44da053c0650032005c00d8974813b230c045408d818a28e2045c065002e006c00c8a6c8113019466140698032404a033cbd120a62e5a032c08d01160224034909d015201941b4836715b2369c55240658152094c56e808d01160224034909d155a2ae43c08ac9015a029c0338ad91d46369c55e8aa501b20274570806515821774700858309b22b3456284651af61954055cca31f6d019604e8ae1155a2ae405680a700ca33d432d80ab1db216da04ec06715b2094c6e040658f022b245568ab900ce2b647518abd0b660234045808900d242740548da7154a03641298add106a167404e80ad014e256447685971bf20c8423282fb0772019435f84d3156a42d400e802103fa12e48a487d3245102ae3c08ac904a62b740338ad9106a2b54046808b011201a484e8aad15723a8c55e80a91b4e2a9462b8cf5105e1fe4570865b1b3a414c8cb8ad101f218647138ac50d7a02ac1a640678fee277462b80671b2102ae0fd92c880cf094c56e80ad0156022c044808d1c9e) (ReplayFast.packedGroup 6 0x4d92a26cb0326ca2b9aa25c1cb03861852a24c42308420062a23c097013210aaa22c05516ae2d64a21c6e116b905ae0c6816a99cb0bec672544196222d647e08b2aa87f050c0a2819301ed50f65ae8b2f1efa2be2a1dcb810d462dfaa1ccb83165e358c57c54378c5a2df2a1ac6750c2942068408bc0a8672eac3cc8ba8a8632ec4a17cbbb285b1b9c58c542b97a2196c5cb54298cb62e32a13c65b171d50965e5865b1725508e7e29364a8432edc24c8b70a83f2ddc5e586eb1779371e6e38bab0d462ea293bd277178d50768e28b88a4ef2f0493b8b84a837196c5ca5419962a2eb437e8bc6a82f2de45c992771721505659786f51651504e1f28076a823148c244540f97da0ceaa06d19312e1502e39987611e024b2692392c8a813071c0e083b6a80f0b6c216540583820314092440b9776188c5ce44098812102c5f453d780324f5aa01c3e116c5500618488d8a7ff1efc41649158f7e332a20ac91508293e9e0a68fa6a7fb0b6c12243ef87de134a9fcc67b27f14fee4188b4aa7f319e403453f788e23a7a9fac2411d6646141a452f5838a0edc78182a7050d2fee9f986791056209c5fd85d384860d3c97a85d31e954fce2c393f3105a4f647598585008a0d3a9f9c421084620a49e5808b0b0a024a9f8d11507394fbe43493ed914a054a9f5c8f111054fa64188bb6a7cf1084211801aa7cb3df457a53e38c32465a9f0c55510594f6608e93aca5eb28c41a792f5275a4f640214a31884628c29efc3d108814f762588ead082e106404553db99461b6a9ecc4af0dbd4f5e00b801b13754f562ac81cb05be0062601c25d18054f4e2c3858513754f4608e84231d6616142c3808ea79f13e4994518fa31e0eba9e6c4af0962005c02353cb848200649e4c7c91e394f1e00d8017003227529e2c0b102194f0e30e8e1ea7831c0c5884c7f8782427c63f891aa25b1ef43dd912ca77f1f1441653bd96d62dd46bf8b6ea77739dc07993b980e2088a9dbcc831d9d4ed636c824301394ece1798eaea763087419753af848610841a453ad8f921f2c6e753ab952a17ac0a153a9883620b2368c1e905820a3c36853a799921a528f2c7a123c93846075832c885f196c31693a7100a10bc3fb89dd13ce315c72a84399c223332217c65b085e10e472b8ccca74f18b432d89f513de27e46538c571caa1fdc66684350d2540a63118602917f18646a2424b87a20aec21f8319052a092c368c239117e08520c2c4030da21a940c2418187a224744fa8a03241e11045f78d43053248c40c09028a74b23ec46d86a51cc14e8e39c89ed04a54e862c4858b12e94e7e21f8cbb06314e761bf80509dff0f8c77f539b87720eec6678b588bb718642388fd51f6d06161e8835305f220745018a01141223c447d8c8310ba0cec19e8d4317de0a5418d8ee3030a145c2ed5371854e0a229b7c42125a54db63b386d70db24c8c0ff8738a6d7395c40f536585de42527d9c6d91f661b6a612c21d0d8118a69b2936d13d221744ee8c5713be320c2bd936b17324dbc5cb8c2516a615f45c58abf14fe28dc1e083fd19224724220843f0c4e18a4941886b2461169e2d38330a6d74dbc3fa88410af64dac9b88d17171d09fe13f8018a72f08641f38330a6df15ec9b78b8d27271bf4585536f8af630945a985810afe27549b7821d27264ddc5c953938af64e2a9c7c9df196a357a9bfc6e9171d4de67a686d8a6df15ec6128b531e9e2c949bc936f17254de6418805d17314dde41880549e9f4ddc1f383e91e9d4dde19893990b4a322c40a4c258af615f45c58abf14fe28dc9b689df13ba320c4848c57184a2e349c7937717324dfc1dc939307ea0e9440e8c9f103e4de43c28669172e200c402873b0a2e18a43998b910e9a1e846005393a6da277c48489dd18ae15ec6128b8d271e4ddc9bf83b9190616042bf89d527260f940c78b97076e200c0fe93958e761af29c9d36d13be24244ee8c570af630945c6938f26ee4dfc1dc857d1716320c2c0857f13aa4e4c9bc9396a72707f413b8f50a7230ed40e1816ca6ff15ec5cc937f0af615f45c585810afe27541d781fd27264e445cb53938ede4e229c8c61d23b94dde9c7857b184a2e349b689df121216042bf89d50afa2e2c51c9395272201dc9bb83af076209f40a4815b106200645cb87bb105a193c30e85fea6ef15ec6128b8d271e28e42be85810afe27549ca939100ee4db44ef8cb513ba0fd420d841f083a2cf400c87bb26ee080c10e8b25106233841e88b96a6ef2fe42bd85810afe27549c9828303fe2e449cc8b2505f223643519376a73303c41985393876a08040c6822727254e561dc857b184a2e349c78a3926da277c64185810afe15f45c5939507ca4e5e5098b96a72b275467183c500ed4e4e198920b16494e460388277075e0ed420f816ca71f15ec9c6cb9327171c0c58553898d82121c2d19387902a4e161f283e300ed4e0e1f28c8aa6df15ec380936ea703137c6004f4f80ee322c7a74c258af6309476f537b88062cf29bac5210f0530962bd8c2517324dd49b689dd18ae277c6419379172e4dec1dc83af26ff0fd49bed0b3103d4dee6bf880317221cec39987ad0dc62e3a9bcc57b173215f45c585810afe27547b58d0318e6206c59e83f50f0a0ebc1db8f5f07ca2e440b6879903823acc5c74c258af630945cb88310af6)) (q (ReplayFast.packedGroup 6 0x3f456054d38222010a11eca172bf608f4a694c1f996a320c6e88c430e76307aafdc1ff142d57e61e382fb073557de02a8b5886ef0db41bb8ae4abeb099443455f3903e206cacc878f2b2d5626ac48bceabe32dd4af7c62d16c957b617c8b210de62c02ae6c2af29aa573485a55eb93c61ccaaf4c419082e0062af3d2ff043e233266bccd71039455e8ab83b6a11b005c84651c18f664702893d1270441220627b87b10e6108ae10382fd04562202751c0751d4557961d883b505ae0a1aaf1cc9b155957861e88b22abbf2ee458b86e7175d57761e88b30abb70ff482255d98c16454aaebc56916c95756923955caba72c241188b3aaba3350c59655cf91e23752adbd4a5054a56daae6d4dd0c1a454aae5c04700861752ae4cb1517922eb45ae8b2f15f208441b58012ab8f2d3c7358b58ab8b560ca4555c3969e2c1c5b68e4b167157061bf957eab7f15643e94bfd8c5a2cea55acb8317262d1c55a8af882d72ff40b555bd87ee2d5aaddc62d21e554fea9f881aab732c8c1088b08ab6f491c1d755b5903e56c46df9598ab67340c5a055b19a062d12609cb2f17262e0caca8b4718262be2ad7c3a90e6d56b62018b44ab57059c1db55a98aaa156436f55a7a8c208fc00c55a5968e568e37c8b02ab431b9c58d559f977a567658d86f316ed566e5e58eef8dda2c6a617c73f185e3bba7a6cf4d0fa152660488093011e526284cd09910f156669a28b46ab2f100c5a15417a82e2e5aacad5631705564e1e88eeea5172efc9458b12ab230a0c1db558f8c5a2e02ac6cbc12b171bf4589558988062d2293acbb716fe2ed4ab09274a8c3518400c5587a496024c39895090fa956168298b8eab070154aa3958196ae1be4582557faa820482796c0991e5950360488093011e5032a16d42d176155f63708b56aaf7090c1a455799be6482aabbcb471f822c0aabaca012ae7320c738557197522c445088b2aa2a32c3c8a88b40aadf2d3c5ac956d8dd62d72a20d4412ad70fdc5a1556587825592ab4d56116fd559ea8f8b96aacb276c59d55638c5a2f22ab0c62d1775557e1bf834aaabb0cc4195838101e552ee1f394baaab72c247258b3aaab32dcc5e78b9528363334aabcc4d1a9543ce8798c90aaab277c64195529c9708c47255553900a0f046a18b1eaaa30f041e88b1eaa9f044c6e74e71900a2004738873f19222d72a5dc58b297555367e28e68aa972d6c5e18b13220a2bda099c34902660d3aaa4c3fd169d54fe40f94e50f3253a279bcf372a7e2d6aaa3cb5d00ba2cbaaa2cb5b00ba2cb2062c0c500854b2e9658b2ea08b41145b1554396c218b45a8554183925502a0dd41b179d55060e08614aa7f36fc5ae54cd9cd25332a9ec3fd2a77196c5a9553986d22cd2a9bc3a1073606b40aa5535971e373457a55338dda2b8aa98caed1fb22c22161d28b162109c61d0839d058609c2a97d1c5164554b66288a22aa57209ca894e8596a62cf41fb8e84aa532ce46a58b42aa4f08f41a755258602309aa91cb7f16f2352c5b255219e9a51daa8fc62d16f154761fb8b46aa370fdc59d551985de2c3aa8bc30116915456180890caa27022c7a58a6caa2308dca87c105158154361808e64a91f523c59b550b817e010aa84c73105b21cdaa06c017014e0064a065507970e2ccc6b18afcaa0b02543ea550396ba38e459755018f8e09d4399416582ca023aa7fc403166d53f613f8732a9f709e439b54f98f5a1cc20b5c16b066153de5cb8bbb1a962dd2809cdef202553d61a7834906f6486aa79cb9129ca3332a78c34b0692010c11e8dcea9df3f146d554ed86ba51f458e54eb87fa2d5aa74c3fd16b1539e1fe8b60a9cb0ff45ad54e3803a088aa70d4ad100a366c73854dfa9be1e3c3c48bb4a9bf2edc3cc8bbea9bb09ec39b5025a04a2e32a6dca0f284d53665cb8b3316961f3c57e54d78f5e1ccaa6ad45104f6534e399873709ee1f52a68c1c71b9d533e5a2873f168d52f66a194bca99b36645a954cb99524d92762cec5166553267fd8804a98f2d946fb8b82a98b2e2459a919715fd530e8cd881ea9832d9c5c794bf8dd62e4aa5ecb2f1ca22cb2a5dc33106560dec07954b985f62b72a5bc19b033a0cc2a5acb5302062ba2a59c37b065d52c61dd94aaa22b0f1c71c9115073552be3788b18a95b32445ab54ab96c22d2c5dd8bc913b62c62a54cb1128b62ea2a53c30126b952969238330a947162c04754a180ea4ca2a4fcee30495527638a839aa93720143168b811dde2e0aa4cc7d30115416e82d8b34a92f147422d8488a92b2d643c78b5c9d0b2cf47428b0aa9272d7c59882fb073941ee83d8a1aa9230da4815548f96a637345744ded85f637b2a46c6a326b9522e02a8b629fdb0bec7f65489813210927a2cf45163d4ae695c8b2aa8cb519479d548788b212caa42cbc30f322eeaa41c01700455206500881ea8ff010c927547d86d20d4c5a4547b8b12162c049547980aa2d420b5c0c102d549de93b8bcca8ef16242c58090a8eb2a34401547396c22ccc5088b18a8e301cc03a83f0a8df0f44594546d976651ae58d94698dce2ef2a33cb7517761bac5e454659f8a4412a2eca8d28ba2ec2a31c2db28c309f4100545f883a107c00c545d97861cf45e4545b8df22edaa2ccb7d28af2dfca2ac6e71611514e40f881d284a1e3ca13545185be0b5c399544f90ba) (q (ReplayFast.packedGroup 6 0x2d32b70d6e116962e5ca15950daa1a2bf2b70d6e107fa5d2c8798c910cb627ec577885d06b6427aba5ca27155e2cf49319174ae931a6c2389722ac7f58fc37296e0ae8f2e1c5c48b792e8b196c879574394562accba18b52add72d645dd96eb17795d0e5b18b6116ae2cdcba0d2631a155cfe648869b060245fab72cb8717122c245bc96e515d95b7eb6f8b56ae7b1bcc587573ba85653dab9ccb5316f23df4577573796123df45715735997655c2b82cb1516ba2cbcb56836505f65c12b99cb8d0df22c2ab98cb290e7a2cb2b97cb292e5b1be4580543da87a2e0ab95c85d2a615ca608d924eae4f2ddc37f8b1aae4b2d5c5948bb316fa2bcc1fe8f7cae47444c2c94c8d8d363232457cb1b161e2c0c3c78e690d3622ba50ecbb328522d04180823106b237d211ec8350b16162411e8a1d0ed62fcc4079243065a07ec07591eeae432dfc5dd95691d354ab61fa92acae3f0d541b58ae693b32764905571d952a2c7c5978b0116462c8459283c10c5a15a424c82ef192227d44fc89fb1d3a33ec72a885d0b2a16f434c89eb019603e40e78ae514be04f2a58d4b116c15c6e8a88bacae331a6c5ae8b15165e323617d8c8cae2f005c4b857159f823bd41fc96a2ae2727d42a0571196ba2c54aca8b2f04220d94009570faa8e2f2ab86cbc90f1e2f42a82c0972a095c2e5b08b8717a22bf45999709a9ce3df2b47d68f15f95c1e2968782ae0b2e0c4af8af88667087c19986c0ae075aa44165151a2a22d5ab80d4df0f0e2f12b7fc6eb16c95bf610e947eadf7010c62456f988e22ddab7bcdcf189108f611e8c49227a071cb7ad45108555a0600b9680ade71b945b34e9f96e256542388e9f2d315bc658a8b472d2e23e4725556597065594584557daafa2d72b77c81710795bb62c98cd12c6d5baea1390f2add327d464856e79952392ab72c65b28c959366b8810306be59344b656e383f60112b70d42921e558feaf7963f21e55b7e5a98b51169e550cb6f54cda9e61e64a6656df8cb63792b6ecb990f322e42b6dd2b916695b665b7879916ed5b5ea198bb2adab2e043cc8b88ada7044c1a756d181620f0440289f51d3a27bc17d8d5101b62364353884b108e22a4436889102aa1d4c9f88108ad9f2334304876d29f5599e06d9666ad9b18b47c253f186020f048e483f727e1086e3bd821b0d815a9e5db8bbf2d4e2cba82cc2ef20b15b2e2a984fcad932edcb63cb471c962c52b62cbb5168a392c58956c383ba2bdab60cb83165e364457c56bf99be2be2a44c09729115af6210882ca0b3590482c8444a3730c648dc56bb855e063c03b56b981663112b5bd06b212d311621f84410572068c62256b596762c746a88ae6ad67586c2798730ad632ca434d8b2aad5f233430489ecad5b0eec59756ab977e1c0c58956a9812e02543e84f1b8f8a3c6ab53c6a32c9d5a96807834cad471a9435388471582424c2db56a19ca22ed279ac6a31e695a7e27b89ec94d313dc534532786024c9ab4ecc05054e0fc2b4dc1bd038e0512b4cc801100a0f047364e5f976e2ea4ab48e5ead2f54545a356958fa220b2b49cb6116960c0446c569180e614b46de568f970e35445995685ad0a2ee2b46cb7f2ac258dab45cb512ba63da459d5689a8a21ccc05686c0ad0f3c0444056859c962d22819c3c1190623ac8e4839b0e7640cab41cb791b062e5ab40c019003625c2b3fc785275159f6b3e8b6aab1f563c5e15675acea2e42b3ecba91a962e32b3dd64f164159e65ac8b531a962d3a799d4e12a8650dc799958eacef2c3c7258b40aceb2bdc5a281dd002951cea709473176159ce20e8f5f012159c64ef8c832392277c6418bef163d32960aa8ca505e159be6a58bbaacdb324459b563596ea57c4b1a566b972e559c6488b52a6773e8c99d5669883e517c00d801713a5599e069806caccb368c507486790ce24cab31cda70aea1534398436f963e0dbc5745661880a2832b2fc65b265534267348d09166d59761b48b2aacb703ac5f9565985060802b2bc193032a0cb2b2acae919222bf2b29c6e117055006a008844aca31d84b19562f844607f4b17561590d221ac43a895103aa5852a9bc009060e07aca9b42d785ae0ec2b27c2fb11b136f66de8614ac9b24041a0564b921a592647c833aac8f0074079514f919e453ab22c58b13a5590e1dd8ded0886076c0aa564187760da421f563f8cb62d9ab1ec0a501421a62b1dc3150b2d58e6440963900314f3e01093ceac731ecca7e563799222d62b1acc91169d58ce279924aac6318b44e9562fa59213cc39b52c9a59201dab16c3711b5558ae8fd868f10d614d4b10c9512c4158a66fd8afaac4f09ec4665207880a481a6dac06310d6255c5f4856b1b6958962b5868eac47106420b908cac432fa42b581d50d29585e9239616ac3f02840518444ac3b005c84854138ae214ba77fd6171dfe504ab0dc011102958664a7856aac2f0ec41d781612c2158562b58698ac27197c3308be910d618cc1ea8804ac2309ec03b52c193d221744ef8c8307aa4b04402560f880a2072947c2eb251d49ee318927aa03721ac488901b17d14c061529300a40f18dc903560d8a7a4752b05c3cf088158261b9837515c5581eb03821f119a42d2b03c2af0eca087400884f32651581610f9603919a2052b00cb5d17e22d1aaffc9a9140957f607c834cabf7) (ReplayFast.packedGroup 6 0x3f3e88391c510fe18b45978b7128420bec8328d4b08ce16f4b66865d02121a9c7e756a78c5a554c4fa89ef1bba0bec46d96a70d461bac5b7571d92be3b34bbf8833066a5dbc2f687fb06a25c94b8e577f9d9a5dfc5a788332ad95dfebb78ecd10665dfabc0cb3d13b70f044ed8b0aaeff18b464889f511f6570c37596c6aefb1afc23291c4aef71a8c8bf577991f6236c35196c4aeef087461d5771a92e5426a8480ad0e6d5dbe7668b6510661bac5c1576990662e0a766c95f1d9a5da4bb797712a862d8c880977596a6196cbb9d29f1e615dc6bb497192ed25db44af8ecd2ed25dbc41e97710eba1aec35e847b043a18b42c5929f137645d44ea57718c5a3244bb3c9ef2ece315c18094cd16995dbeb8c8b5128865db61be975eaed33b34bb4976b96a2550c5a98b63163e554c32d89ef232e315c57490491e615da67668054aecf27d44f78c57299a2f1435188daaecb2bbc57f97458c5a5d12bb1cb7917122c8cbb0caed07fa5c6e8658fc519995c661c090f09d9b3b34419970396ba42463768b049d9b20cc4af909122020f0476690490b161624b8197192dc647bc9ce87f922ca120c35c96631e3612e426b5719aec21afab81d49b13ea3a748e284650d7e1aec158877f0a4214b4b48944b2e0544061be90f12ebd3b361e08833170629ec55d8a3321222c8c17d8ecd0ff60dfc5769531123a246c47888db19064d3435286a7108a4402766c3c110662e0c848895f0bd2162c2c487f913a647bca9881fb12363b3435e50919066257cab290910ff60d44b8d971924823b14316972580265d5c7fec2031ff95c6e69a85750a9a5bc2b8cc4d709b2456c2ab96f1a91220b2848c95f106655942f487f92de2162c2c48f1301260244011808f247a0f044ed9090ade35bc4b8c9013154a3b12b78c3c12e3647a42c596f120260fb41cd839d04ba0524b92882d23421f1cbb1897b1efa4272bb1d0132de20f041ce8149024607340f281970c2a1cac35d976188ca18b4babd1c519a2554ab92c8290e721ccc30491292e43067c0de81e2ae37404ca4d89f513f623c446d885d0d46389c6a08af6ae330fdc57356f191c627ecabec62d2aa5510ea8d8b3b15da0d6ca2154559a9e2c7aa21cb7916762bb484f8f9999523626180835b1b113a7e248855d09a1397e5e48b61077629d457e837f295529d61dd82fb06a2077406c8a7492bf3e644af8bb117761b845e44a75863632d448d844705de2c624afcf9912be29d41be83811cbe3a7cb8d4e5f96b2397c57a8b4313f6217470a4e9f9f32257c53a837d28861a6c37096f094eb257c7cc87fb14ea2ea45d68e9f0bd25d0a74fd437295a27ec42e89f91caa2d5c5d68af303ba385434c8b410ad251545b54a758ff63e6453a85e92afa18b474f8bb71d362db274fc6e11d3d55f63fd85e91f323e3e5bf96ff170529d64af8f9914ea18b47c78b59176e397c57a81dd13f227ec72a885d0d3238542b48b4316da51566fe975e9f1f3e64a218f991f1e37f470051518dee2baa7c7cf9912be3e3c18086e12ebe2d1a7c7cf9914ea18b4b92969894eb3e645a88b8307821d3c401972b13f5257e7cc957d12be0d445ac8bb717522cac53a8b1092bf51541a8862d1f1e2eb45ab8b2907820bec4af8af306fe45427c7d4550d365c841bf971920263e3ab90c69b244e18b41e8880513ea3a740188ae905f65d32b8acb5916fe2cacbac8af4aafb160cabe4f439e862be2abecf992afa2d645db8b7f17522cac17d8aa52e422bd48788b6caafb3e64a2a862d2aa627d44fd8e9d19f62174abe869b2d6228fc5438bad158e2d5c5c69065161e0d94b8a57438dd62daaabecf9928aa5d0cbab957caeb70c542ca575785f62cbcba5c6e116515156a2a8b7cae8718b4ba64f9990663e62b6fc30122ba392a7ccc83d0b065b7c3eb8f992dd55b8646d81809f335b845b08bb117a250ac34d8f3b1406280446d8f9906022ccc1be8b4aadc35b84bab862d00aa5d0ab70c35106fa0e04b7095430c5a5d2ab6fc5832dbd5d4eba98b34adbf5b7cb75d5692dd55b7ebad96df16c22ec45e8942b16661a6cba3cf3b1f322802b6fd75b0fae5d1cb6f87faaeaf5d1c5a88b7d16f22c8c17d83fd0d363e1c666574796c62e245d98b3505f618b46a197258d3645fab6fd7470c5a5b7c2f497250d365d5cba1d743163d5d1e5a897612e8d5d6ebad8bbb177a55a4a74963713de315c6668583171d5d6e2c1975aad775d74196832f28e25aeabadc5f32eb62d845298a9b15b62e1c5d88bd1172e50aca73869b1e76280c5008a071d3a33ec46d88eb1caa3e0403385b706020c1c18491fb01f2127424f8b4b19263124426884b05b622ac436842b212e0ef40d0839f04be21e2badd75b2a8618b43fd97619712559c32d8f3b140633eca9185e92dc95d6e3eb87fb2eb65b84bafc58b0b1247bcb718e76aeb717a4bad96dfac7e5b7abaec0c1031a03cabadcbb30dca2dda610cc2106595d0eba38a2b15662d4c5b18b6116ae196c9319553103633344fa87a5080e3a7467d914520ca5cfe56085b6adc35d1cba197472dc25cfababd75717a22bfc59a975985f62a92babd75505f65d34ba75755964a5d145995753954a2bfaba3d74716a15d46aa98cd100615d3ea15919715f95d368bf9552ae972e1c5c4951b16122bb4b458ca922095cfe5e88bb32e7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f6aa48b211efa2baa024c43d00925e5c471823d212249bc7008b6d0dee2ea2700d797087a0124471823d212249bc3758e0116d549beafb8bb6a1231d9435d97710d7908f68489719087a01248488ecd0976238cbca979724de08f49f28b5916a62ba459b878f0cb63b2499553e5abb64f94a2994271686280c67d9534847b10f4024979504794f96694878f1cd2280c47d979f1b121b845a0526f96ba292c5498bb717062e4c57c9425175a1a6c0ee8f3b1406281c74e8cfb11b639547c085b7060e0c2434b8ea5093a211c93c51ef8eca1aec24196630d7a080c232941f24de47bcbb1905d0f1e0ff49f2526f96a22d4c5748b1f0cb603641b38d63232e258430b88f524de42d28f7c7650d761af4101847b08ca5db42c596e323de4e743fc89e309ae3adc2ab915aaedb5d8c73495db14065ce474e88f119f65ebc6b18ae72e870eec670541faf3a2d72471d79500925e5c21e8bbd1796238cbcc8ecd8eca581c35e423d86fa08f2471d795291501262c180492f2e5e54471837f0ff617a4a0f8ecd2eda5d0c5d48bb70dee2db2bb6d6ed249e04442c48042ae875d0cafbcb5d17265dbc5b84ecdaf2a57dc02488e306fe1fec2f497972f2a3774a0f8ecd00aa5e0a766cb5d05f63b32471d79500925e5c47183812076537cbb68b59168639a41808a012f365bb49d0579b9b8e2432bb6c04911c60e0487897972f195a5e2c48c3aa2030e0437590f116c9412eb4b8a00a0772f2c564ceef1779238ebcb97950be6404c47191012f2e17ccbca8ac911c53b365df94251f71238e8098b9917122ef45b18a57153e2b7c5e28bcb208a2d3459a86a306a60eec6bd964f0fe6196432e89591232238c8e68d61073a1a2476640498b065e5c825979b2eda5e9c5ac8b5116a62d745748b5b163e196c6ce81dd01b20d9c7338a03140e2d3c74e889d19f639546b181310b6e1a5c232804920755e9ebca8054af37412cbca97972eda5e6a825d7972f2a412cbd68b62a0975e54bcb95db2f4e514c5018a0919f621747d8904b15de4d94585504baf2a5e5caed97a728a6280c67d8fb111f6282442e944d060236248258af4af5f2b9458e810320a53ec65c98af9284a3ec2bd3cb99177a2bfc5e28b4d0d465e9abd6cb5316ba2ba459b8b5b0cb63b246ce57abaa6a2d0abd4cb7915da362459d57a7860245746c4510196b244045a957438dc25d0abd2ca032f473a7461057a1843e1af2bcfcaf50dc22bcabcdcb892f362d8abcec3fd28795e6e5cc8a57153e2b7c57f8b3526aa2f2a848d7972f2a5c3c02a90912bed287650e8b0eaf331b845d95727ae4e2ecabcbc83508795e56417843cae735ce4592504796762c748238ae6af2722940aa4ecb9d962de2853cc911ff6429abc8cb752f1f1bcc58c56e795fe41145a68b1b2dce427a72fcb871cbe2ccabacd75917115e36bc686f30dd62c52bc6cb710dda2c1abc5cb4b2f13392c58c5787969e2d643798b04af0b0dc45845759966a2f445b1975915fd5e0e3758b4eae4b2a9457c443d8b0610f2b8ac5210d755bb610e9244add714a435d56d19c72590e6688d50a097412c57b4c7581b20d5c63a559d971e53365c994678dda2c2a880cb5b2097196c7dc4843852a210a7e7c0d91d3a23c46b18ffd064139963ae86bb0d7a3986a4b90d892bf0d4c1ad8ae4887b10f45b08bbb172e3f3c5e8942b29ce3cec6808a0316ea23ec67d85b7093a127c4af8e611695257e21e8fcf17762e5c5e894e71a022dd4880895e9cc32b6c54d8a53060239947308afd06a243c27e7c43d12be20cca338bc9172e2d848808b4b1f9e0fdc6c488fb123a4d9458c4fcfae322bf24afc43d170e2e5c5dd8a9b14a62d844af86af0be62ccc17d8fcf17a250aca738f3b140628047ce8cfb11b623ac31780670d4a1a9c6f680b720953f3e21e8b6116662e1c5cb8bbb15b62a6c52988331792397c3fd93551f9d3b36821843f01a63b329aac3bb05f6077406c83671efa350482183fb07f223b44798cb519ea395448d8ea5088e2fa417690029f9f2bf42f48f758dd62dd2766c15505d23dd221ec95f0be63b345ac8b7f2ad22e3cb1b89f913f6395442e8fcf16da53345db8df70ad2196432e869903ba2bd421e83812ada2d0c92f8b10887b58dc4fc8e550d3227d474e89fb10ba27bc48389f7138e5bb42328b5915962a2c59582fb20ca1aecb92873b086a10f488a964326aa3dd2a66cecd288320ccb754fcf9d9a55a4b1b89fb10ba27d447d96eb171e2d644198bb71f9e44045a18d892e322bd27e7cb592e2a4124a204ecd9f9e20f4b688fcf1d9a257cbb3959d16a62d8c32d94cd189a59e2acec95f1d9a5b44bb38fcf2efe18b494f94cd2b395dfe5bc8b8916ca5dbe1fe8d00aecf1d7435d86bd292e087c10e9328ae3b23ec7258b0aadfb18b464889f52ece3a743ae8e0723895b467668fcf00aa5a9eaa18b5316c6554c32d89f519f659e2b3dc4031a013f3e766895f2efe3f3c1be956d8b161624b7e8c3a9f9f3b344198fcf2ada2d3a0d9cd4b0b7a06ccb684fcf92be3b34bbf88332ede18b4b8e81270c5a554c4fa8cfb1d3a27bc1e083350be65a9c7e78b252e4a0d945854fcf8e1e1abc8e2910708ca1aec39d912902e63f3c375887f120e18b4590967b05f6419435286a7109a003c42788ab1266235c23b80610a1a09c47ae81af02a9) (ReplayFast.packedGroup 6 0x594c5be90b123df0df489e9101adda091a858c8fb22025ea27c9c0491f260df4bbf90f12dc93e4e5c4864f1e76280c47d955a9eeb5e6c419965316fa313eab2837d2ada238e878962a836706cc5dc8f750d462f0434d8baf16be2e145ca88e30c9e0c342f990b10cea19dc6f487c7189e1d94a7e9501279e162c4e44c4f96be313c5e64f7583662e145af8e390be60c348588f5d979a20c47004e6590622f4a72fcbb30eca2f120c2c185237d07de46e890d11be28046a58f3b16ed06ce471864f0be63dd43f881b315162dfc5218b8f16b2397c1dd882f177a53a479d92211406280467d88eb20a616dc1ce839b08a641bc84b81f71f25397e0d98b8f16fe193c5dd956116b2290c6a189f51eba313c74e8cfb0b6e14d47c14def9bd61f3a0d9c1b30d461a6c3f8864f061a51e472f8a7316a628ac5b18b5716b639945ae878f1bde399c40d8b4f1f3a41248f795429ccb20d4732976b16c14cae3b290eb235302b43994e5f83662af26b0d1a9178509c65d88bb3286e58fa0d9c82f10665bfc33b86750c9e5c0c35386a50d461a6c3f885f30366397c51b8a7f2cd60eec4fa89ef13f64cac47888fb120e217459e8ce11b0e35841fb83530536076cb9482709cbf17cc0d98e5f0d36313e186862d2aa65d5c7ae89f5005a3a7467d8f8d0b6d06ce3f897472f4e0adc62786a70d4a1a6c3f897250c5a5b448448f5d1546298c50d81d503b606cc506574792f62a946a456ff96a25d1cbcd88332dfe2e0aba3c82f2f2a2e1a7bac8e31eea2d6432797992e8e2ef2bcccb5916fe38e4bb7c82f1775543e00b801b2f314cae1bf8b932ace59ac4fc8e551bee43c45b34f75aede3dd4b814def8f1e2acc5158def166e100c1a9932b140623ec67d920d06760cf42db8237046a543ab53c82f16c13dd6186805511c65dbcb538f752f395ec64178b969eeb20bc72fc30d1792397c8788f74af5f005c00d801913195e7647196a72ede5e7441797a6af5b0d9c57357a794a62b6c5cb8bc915364d5457e579d8c9e2e0cbce8b8907fa3cec504885d1f822c22bced6a72f3720bc5c357998032274abb7c8e32d4e5dbc41a8b60aedf238cb53864f106620d4ba38bd0ad4f5a9cb8196a70ffa20f471c96a717065e54b7fd76f2dfd5e5e2938574af2b19dc33a94430b163b6cbca858913a55e5600c94492a4d5dee23d8fe4aedf4124ab256a78ffa0c34bb788332ed65a9abb7c8331c725dbabb8c7fd2ace43cc5cc576f85f6193c5c4976d9f0e3ceabb1c49d184d5d7e4d488b6ae5322ecb94884a84e322a4469909704e15d662a285370fc906ce1e489f519f63a74030859520ca164c422892908ee12640d9573f90d221b442288bb2e53034c18d831f06ca0852b80c3fb1bd959ce06d862f0b29598e06d859491c70c34471548d807e523299dc0292675560e40b9582a8a7205ca29416f803a05ba63ac2f918e958ae2c1975eac1b0074b9445d38842174a97ac1cb25e9576e3eb95daa81f0cf40838105281d406eb0f901aa91b3e8cb154f9780523e5a43bc54510ed36d67d18db4a0b30284a46437786ee4162a5dc071297556d640b95b4830b00f40c25231814648c280fc367203d3e3601f8f8ca6c31b146ee49d986a6276288ac2fb222905be9b0816ea0c3127c83045d38f96174a97ac09525e948863179220ab6f01d4adb4fb78c323eda967c2fb259d361e17c8d86a2eb0e2c8ba55f78f8e59caaedc6c52e0108ae353822aa68f14b49a3504184864102aaac38b2bb554de283960ca62b026498a51d58a0e475290dc5cf2435348e22d8d2280cb0acc0324e3985f618b48bf8e38aa6b0fec0ea8ca0a9db158434754938142028c22348e391c60124700549181b618bc821548d83aa1a2cb9f53e58cba4dde0ea86929c032f1c4c3cbb90dda2c5a471c04911c63804418875f130e28ac5598b5916be2d445a98b1f16c6216432d836913be277462d8cb518ae33d42db91d126ee0bf417f8ccd080e2b029bbc6e316ae1af435d820308ca0c64937d0ef0b25474620287a5104542c65278a9717722e145ca8b31179e506c17d83bb07fa3cec5018a01140e33ec46d88eb1caa414c35286a7292647ec84b906f1f2538064718049130e2d645af8b5316b62c7c42c89dd18ae302c4188b629817196c7604987a6ee238e0248e01130e302c47149878092261c70048e38e1e238c09380490be6474485848818eba22028e8d1d116562cc45998b350c5a1ebcaa989f5194e1b8c3fb8b2929da1d7444092a3105947468e883690fee40ac4ef8bbb196a357c10186e319622ec28e8c2fb17722f3431691a92eae27d423288db0d36434c5d750b1970a2e1c5198abb16460da41e0885905f627c44ef8c83196a23ac6a183cb06320c6c318829d10a221a4455888b119e54dc06f80b304e138065af8b612a86356458f49878092261c7008b31166618b4aa990b113e940f6416834b0f7a1eecaa74e0185f638041b4902b177652345e14e0185f62ee45e68bc12ef646a24c3cb8516fe2c8c5c0885905f63fcc4ef48e380925d6481e8e010f5e238c5c28b8715da0f044c38cdea07b2d7c5a8836f2a862ba481e8b1e9c034744471ce0111c62cc45998daf0c5a55528e8cb8516462bb4a1d8d4d05f64742471c2fb11c5380657d8afd29222b92471caa507762b745e640498b06012221ec6f7169d)) (q (ReplayFast.packedGroup 6 0x100c1a996e0a097196c3168d4313ea27bc4fc8e9d19f6451462b8e5510fe41948e8868f20b21a4a7c9c8331eea1fd40248b7916fe2df434d8edb1f2616248258a0119062fbc6a1873b0b1658c4b1c8283083256aa825cccd1b320fd43c2858b1ebe274a7c9cb7916760be47c38d0a9eeb2ef45d9869b1ee93e265c4862d20862b7c54f8e9d11e25074b3383189eeb2e243168d4313ea3a7446d941d00620be42388aff1ee72d348248b769ebb16dc24e884b128a21b427387490e413b6eb6a8b8107a2366465b8d7e9cff2e245e88b4d1e7218b417c8f849093196c3168d4313ea27e474e8cfb1caa3e048e28c79220e3e8c42496209af72e5c5dd8b4b14a62a6c56d942b08060d4c17c8d7a92e3352400b80a72a1e006c00c93c7247225c448b894d2e8135f627c8283011d313e5bc8b8716762e246858ac9996e350a550c359237d28768bf880286670c047c4425f8c5a316c94e41b391f20cfa024c04903662cc45af8bb9172a2e14199941b04be1a6c35193a5175e2f047668bcc84bf2cc45ca8bcf28362ee45c283fd2ab23cec5008a0319f616dc8298a071caa47ec504885d1d3a17cc9e78bcd04be20fc3b786bd2666581212fc49d11d62e1454b8ad7149e2ebc7c0890d06120c1c422884b10d222a41de9097073e0a3412f844303aa2b02199c04903662cc45af8bb9170a0ccc34d86a3175e2f047668bcd0c5a162c648858913ea272474e821d2ef90cce02483331eb9238e0ee835b1b1235f400a4333836601245c28b5f172a2cc45dc8a97149e1ff49e7862d1922193c32c89f513f23a7446d8e55238a16541848307060211940658b4911c62ebc50e833321a6210250ec465143a2c5c3798b72943b0dec57d85ef00a2077426c855d0d310cce61096ed066651c41f89341031e51ec6e548e38c5a32444fc8e5513ea3a744f78f8108e211b4a008885129e1b842b5869903ba076c06e41f784620d7c0818aa08093012432781b303ee238c5458b7f14862b2c5c78b5916563b6c5db8a1d1e5a2ef473f8f3b1406281c50488fb19f6395442e90530b6e47f48fd80f908a6324c5a18105162249748d1884b077a21b2516c6a1235a212c43488a9077a425c75a4a1d8c9e19d433b80a7056e20bc5658a8b2ac22eecb1b89f513f23a7467d8e550b2a16ec8fd93e50d1e1a4c058856103ba3dca471c1f70092193c0d9869b0d4628745a98b1f16a22d5c5ad88e316ba28b45b1878f10363b345b09543253d28b65ae80490c9e412c5648b3691c728b41be88e32ecd28760fb86a30d361fc4024864f03663dd46278f2d1cfe015441e8a1d1d9a2e445e2953f140633ec82980f919265de250ecf2d1cfe193c5c68bb31e76280c67d905301f2324c50e4c4f9eea012432786750cee47bc41780490cee19d43278c4f17262e5ca269780989f3e4c6279441289b0df42c5858929e2022421096f6a8834e945a5955b15fa5c64a7b896d12025e229d2c6a70d4a1a6c1e0862d100a27d44fc8e9d19f639548e28c790b2a352c88385bb0d1e02c42878f9a989f313c5c34f938d362df45d88ac7147e3e4c15b9680a3df288c5558b251646427415b8f93216320bc5994f938d4e0f04316880513ea27e474e8cfb1caa16542dd85b727ca02c45604f758d36012432788331e5a39fc7ba88351f2642c4a2091ef27495106bb88b96a74b1a6c85887f12aaa5bf45298adb15362f445a58b191e7641841ac93a5140542c65d895bb17653dd65918835216107de024864f036607dc5c78b5916563dd47968bbd1cfe3cec5018a0119f6414c07c8c932a2a2d0a7bacb7f16b201243278b8f279e5dba76dc835288107de024864f036607dc5a98b1f1db63dd45ae904b1e5a2d8c73f878f192603e485bcfcb20a5412e1be80490cea19dc4b58421216e51da7bac37d16a62d4441a8b612a8620cc7968b631cfe324c07c950120a53b6e5169702959320bcaa195c71c7a5c645744a2d96a62d445598a2b0092193c3eb883516c2550c4198b631e62498cbba8b5683ef06cc7ba81f7009255b47968e7f00aa0df489e8c93048e007469c8edb026a1fea457ca2d140507de0d98f7503ee55b4024864f115e2e6459e95f32e3a280a457c1b300923dd40fb956d2c7e5434aaa864f0be622bc766904b1592576caf98d0120c2280c5008a07141223ec67d89a51caa2174ae196c520a6441c2db8fa323fa216c24e95f52e322a44a07944cabeb0c24183884b108a25148fd95f51ad5412e5e596c71be657ca457c1b300923dd40fb956d0c9e287482586e7115d412e5e5904b2be558fe3278b3520263e1c826556d905e5432ab2caf31682556e6e68deb1b1154360fb910103ee5334024864f279d54064b28e3598b6320c71a8c20a79f18b464889f513f23a7467d88db1caa31e48e28595220e45bc184830723f61a4c42281dd250b221406e5101979242ee3768b1884e3386c6fb41f7809220cc41a8f2d1cfe193c85881f7192603e41388b9717a2539c85d806684e3324c07c913d06fa5dc494285bb12ca320cb1a86e5220209c2942c7fb0bd24a146bcc1fb048d07de3278d792e3255540fb8b9717a234045ba41f7aee207dc18093ce9af335e45cb8bd12a1a2d2a6bcd7652ee235e49e7cb4d17fa43ca858cb35166618b4baa4f758092193c0d98b231eea3cb45c48f3b14063e4c41a8b831cfe) (ReplayFast.packedGroup 6 0x1e4c0d885bb0b7a197456081e71fc906c61e889fd03aa4f940d889811316320c42e87db0a81295612887f5009221240278c0d2c7e29546be8b3517960f44ae6922b13ea3a7447891c51ffa3382ae6cadf153e18b477789f513f23a7467d8e55238a00c4832906327ca119457f90d31ee62f1424c879d13fa16f26bec7850f461e94ab692b920ba1d7444091c10e621ccc6be909caadb196c3168d43232e27d44f789f91d3a33ec62b8e5520ca441c8298d0327ca3e8c4fe4a558fea0124424804f181a1e14b868bd1290a1d7452a4c0d8f0a20d4417956d1796537c3b28c0caadb20bc41a87850d5e1e1c3c795db1cbe3036ab687310e66525c13d82831819513627b944caadb1d9441790eb0d76120cae69507a70a580a433d153050d013e433804f16021bb47fb404f90ce20bc02789f504a248ac825d0bb2dc9219e0278a03209609440278a0313ea219ca8384bb106a5e32433c251009e219c50189f52a0f3664777d22b17a124c61e88fd890cf013c50187f50092219c498965f1ddd24c64c1891d0dda2c6c4988a1f14ce2b8c32d9668a81f0ffc1748444a097366459a499f87a21af435d84650406471462f8ce090cf20d45e594251816208cab68bbe84b3412c5a5404f84b250e412c86eb0dda09444cf8cfb11f6227474e88490d5e31e458d8aa70cb616dc24f849d281e24c4a9980d906ce07746a88d63026218ac027886708ed267e12c899f28731bb4580499f905e096485d8259109209441e887d711e23a7401891c508ca1bb4bc68ae3209239345814931960e4124581425984a22124b7e8259165e2cd441a8b330c5a2f9a12cd6fd04a221243fa8049133e212412889310de633ec47d8e9d18f25bdc67d91071d3a31e41b288f1113a1abca83883515f250e4b60942501b207746a880fd22de0962a83ccfb220e3a7463c836511e22274033942b15fa5a3ca8380fd22de03640ee82598c5611dc098892904b2211417e8df8933f0f4474e862d238a5bcc232899f21a63f945e59425253e4a724cfc80513de315c6cc8b1b178a1bcc3518b7711b6412417c8b4c926333ec47d8e9d18f25bdc67d8e9d0d5e1fd44cf883515f250e4a1289311aa1267e67d8e9d28565a3ca8389319a9645bc315870d08ee24c44cf56fd84a2212441796e51d3a3fdc47883d10062471423296e110665e348248b471c9b393467056f7adfa33ec47d96f6a3df37ec572418585f20d4c0c291eeadfb20d45698bcb284a352c2db8b71093e1274824940f168d5bde56d8bd128565cec2db9049093e1274a078b4aade718b4018955915fd5b964198bc8adc320cc57c56d185f2236a128c7f5009221245bf82512d4756ec5bf566986ce077434b87e3088e11141e683cf2ca7101cb30563f8fae20f2343c3d1088e246c48f8c83138e150434387e4ab771bb45844db58ace18c43478e1b0a8109465918b83106a2e1c4198b890cb609444fa8a031a863664b6a8589253a162cb184251970620cc12887852daa1d7444091c10e621ccca878d7d8b1635f2128c99519f623c45c188331712196c41a8b8707a229ec55d8a331b3228045038a091906395442e8d4317de3bec3188b0906ca484c59d86f316ca412457681dd225e27ac792869725ca0b9c12884071b6a5a8c29a86d290932124add9639975258ce5d695c78dda2c3a0ecc1d90d2556eeadd95c72c0b1be458855f583aa1a5aae3c6e12b772124a20d441176d55b61fa8eff0b121dacb19858b0045503e17c840306a6503a913d227165555666a18cb71b31545620f9500aa233e4c9a0d5112a025a0490bd34102d2485aa80c1672b225402a88c41d28be107c00d9716aa031624a5154418dce2c529a0c7c7050257dc27c87389f2713dc3e2944c9eeb1074b344f5d987e3cd276dd66719c135ee7519706909320d43eb87f5009220cc7c988491556288c5958b2516462ca45998b3524c63664a8092b890933e4c419884917622e1c5cb942b24422eec34d8adb1536294c5e885310fea01242f98d7b288218ac2c5950d290a2f0c40d8fb91406280417e82ff19f626947ae484990663dd44248a37157e29fcab3934116f121264198f751f263b6c4249429286e350c8cb89f515e63a7467d91c52cfa16dc232856f0bd2124426848498a621f5c424550d89ee1ec42c48c37012521263168d4313ea27bc74e914518ae212276dc8331eea3e4c3fa804916fe2df476d950189ee1ec4a26cc3728f536166c2834e9f2720cc3eb87f500923e4c5558a2316562c945918b2916662cd49318ccd1b320fd43c292b91313162c7af858913113e4e4198f93289a2ec2a78c35311f633ec906920b067a54442db544d970e2e5ca15922117761a6c5e887f5009235eca20858b289a280c6058bc3253a16244e7544d8b162e1c315869b172e2b6c54d8a531d3a23c467d914511b6019c2db82ff01f2127442288690b12273caf4834b06a20dfc8d985912a0d5106a158b972e9e3794825c37f21e22dd27c9c8331eea3e4c8258a37157e29fcab39341971e2e346a1869b13ea3a740188aef23de2cf41bf90f12de5412e7c988331eea412ca149437232e350c57989f513f23a7467d8e55238a59f42db868f08ca17a474f504b8fae412cab48d4313ea27bc74e914518ae326c424d1c520ca3334238840510914a7640f881b07ea1e147af51ef85f2))) (q (q (ReplayFast.packedGroup 6 0x280c5008e9d19f626947c085b70e4212742738ad112894cb69d088b3265a3ce43a2862d0cb6370cad8532d94a62f44a158adb15362f0c6858fb90e921d1c5018a01140e33ec72a85b723f612749964de5977a2eecab48e3512ca280482992ad19991b3674086cd1b3135ae5298bd128562a6c5e194851f72302c5018a0119f6269482985b70e4602e424e81f5061522ce9d08dc7061a22cc79c87450eaa1d5c316865b148e2b3c71a8de524c625944c091d1291a16da459ca5317a250ac56d8bc3290a418440d8fb90e921d1c5018a01140e33ec4d28e5520a616dc8fd80b9093a21b443488b3128207d46b553a197662ec4b6b862d1b8636629c3c23325934a2c940d2812c0a2ea2940d281251751045d652818dc2571a93ad6c325154806ae38ba8a3830c14425519396fa2e0c37c8b08a303537c41149718fea01240279181231620cc4b8518b8506462ca0587b10032059c1da9651248d273e17987ee8233106408c8c9292e3162c3fa8049009e46044e78835046625c28c5c7b30502502a4b8c7d70b1254344dd8091011e25c28c0c7f5009246047c9918b242e0064a2f9500a31746043fa80490b1608cca88858923264e828c0c2330fea01240279181107a0a0c00e83e124a60ed40b08bf32aba5354b1751818b12162ca0649cf8b16162402296fa8467273c4198232a2fb1dc475d504b96fe3036add8b8284671fd4024804f139e08cc3ed858b181a08748254ffd80e63ff2825c6bd0d7e14acaea8ffd80e21dfa606c58b0b12008c4b786ed274108ce90b8233109209246068d7d843a5962606c58b0b1245f401149cf8fea012402787db1afa303442489ce9dfb18b471e49cf9cea273c010821d187a01cca5b83df02c24b241d8827d085a025c27e944a939f39d44e78e4c9ceb01c410f8c3c9c9b491c03b81612bc9273e3b886bb1c9a39d43b889ce9ceb11f4b224e4d88fa162c4dd4dc39c6a28026dacb4316061bcc59c49cf8d7611f42c589d1139e58c494f8d0a9afb1fd4024804f10923034869875d23821af410e8d7d2c2e1624a51842c9afb120c23e858b13a226ec4c6967b12e9303602787f500921f6c41e4acd870229569239249065a087c075807690930df42c585892dda51fa3edc3e1105e06c43ed8849101a18fcaf3858b2ab921261f092ff19161de43bd81612592325477e827d085a072c04b8dca8fb706c41f0837d2dda0cacaf38c8b02c23bf20d8c7652bce1af2027c04f036220ccace47d9a42e1e463c8841f1f264f1a3c8d217234254049e341b1809e2de45928b8f10922e640d89567172e350c1e889f51d3a23c40188aef0f221e14b6e878f1726434c3ae8f050d7a2f8c24482032092338459e4791972e2de4ab38d4313ea3a740188aef13de315c53f8abf146e206c40e86610cbe100c202858b17d22cf4824906516ce16242c989d508ce079c42342518c1a0eca0d8c04f171e20d4a66404f90921fd40248251009e290c5458acb165606c44178bbb2ad20f441198bb5100a27d44fc8e9d11e239546e1906527ca20cc5db87910f0a1e343c58be90fb22d0c17c8ce111b640840f688468fb341249d4928116d91e4602787f5009221241288b2b036220bc5dd956907a220144fa8e9d238a119447887911c9a2d0a119d2170466107c05387c509ee30dc9d047918fae2cac4178bbb07a255a45658a8b1486106c1198bb524ea564c39f89f513ee27e46cb8e9d138e395406d8dc320922db49f28df70ad211bc32c91af0fc908ce90b91a12a02029a0d8c7f500922ef40d88233177655a46a189ef18ae326c66682cb2ad908ce3c2883529be1d94398873309e609eca8341b1977a06c45dd95692ab106c65de8835176e08cc0d886490eca16242c595870c1213cc9c342338cb648845658a8b1486597c20182f906a6280c5028a0714123a7447888fb19f6271c72a885d241a482c19e85b723fa0a54082886d0f2208cc174884b10261ea622585928f232b2c521886d0b6e2a2c5568a0d09363a94347884b102610ec77141b18cb648845658a8b14861abc5a181b1176a36745018a05140e282474e8cfb138e395442e90530b6e47f43d487d9235e1e4420287db0b2641946fb8f9d22de262617e8f9a8fb71f6c409c617087e11141dc868d18ee20523edc36516211f660ea81010d2e2bd42b4904916d91ea624b8ea516da07748248af48f2316dc9108acb1516290c55691af10f21d0c44989390fca2b342b4859722de12820d8c7650e660a0c9d0404f8fea0124424804f181a1e141288a55102e412c31681b11fee0f443c882f90fb61f6432c865d10662b4c5498853137e1ea435191808fb70afc16582c913b11f6617c83d10c5a38fc67d85b70d9e236a3c8c3d10c5a1e44327919710665b845a39049100a508473a479380d2373c40992388f2320cc9d48b4683631fd402487850d5e1e1c0d88791165a485c3c9867524011e4e90b882d083e513484e47918f221e4c316878507a20d4c8f58e9d11f633ec3ec80a50142524c87b86988fb3441c90691c505f20f4431683532086034c014949110f224b43ec864f105a0fd4905823520ae1d4c9468ffb0a811f663168e6b22de11dc28a8db483631e1c3fa80490f0a06c45968b1d083626220d8c62d23d63a7463c91c50062419423281b1014a02843ec918a836347ac67d91070f22) (ReplayFast.packedGroup 6 0x5841dc84912dc23abc39d8ce32e4e0fcca9b89f513de3a7467d8c572e7a21cc3168e810b2611c45b3487396f2342c59d43f3a8562e5c5a588730b6d067641a858b009e5d3c0108d332b5600643d6816722a60ec41db81fd03fe1b6c25983f300e606746e543f387e644f4bb283812ecf048c0f281ccaecb43c473b574f8b16013cb96c5892933011402386daa743117c0234d2fa7422ec2247cb6716e236745b742518b06526404c809704a2013cba784a9013a1534247947b004234bc99c55c197022e44ad68b45165a353c57b448fa932013c04c80972e9e02742a687c12706089c25482510b16162404995c11dae0ee499c848f0a565cb497f883c916722cc5be572dae5a419e8338bcaae5b5d4cad297570d3a5d9417c972d165d5d9648688f9265a46fababd75716595d4e5a096d52ea5597e8f8918105f25d4cbab869d0e7a24345c98a012cbd5d5e5df95ad16265d5617789d8aea750a49968df4ae9f094469656d596520be45a04d259a4a2c6aae0c2411b663acc1a485532b81419e8338b1aabb3006c9edc019008e4f6a627cc4f16455266a4c883caa271b6c36b82dd0fa54f6e9ed9512a9335764a4c55218f122e02a4cc251009e162c3b58589293256ac3e996d52a420ebc1f19253044956ae36c823f03fe56ac04547db8c7a4e14466863f17e609ec3ed5741971a2ecc77f8b40ab5f2de45c48eff16752ad6a128ab5165d3bfe32d97408ed73bfc3b584f3102a56bc30a57478eda2052ba0ccfd2cbd5cf65c68bb3285216dab9dc6db19461b5a128c58304a220f2b7bc4b32e5230ea128c04f04a2025c04c93832dee12a404e854d2672120ca3d93851dad5cc62a9854f0dad5bde2c585892dc65a5a9c1c6d90aae1b6a6b5d6f727061aea128cd6b1cc206c41284e61abb25c540b08c8b0d76398440a42518eca43acb98881113c6094439b57318eca42d435d8e6189064e126b5c04f2bb235ac0d88e60abb357644664d6b8b165c540b08c8b0d7a1aec6b594872e535b8c36d57158c2a372c28e97149cc31d948758e610d755c964af97ac98eb107c20e83f5213a3dd43c98d49278e31d44bd56d9adb22db2b8ec08d06955c5e5db9707177d5c363768b12ae0f1a8c3915101a2022eeab7fc2311e2d31d61e88c74adfb0be47c356fb9ffa2122b7bc6bf13c60ebab79c40305f25b9e118878f1e2d302660496e716d50e9e92383a700ca148430a56e7ae7a2ea2763cec7103d5b962018f56adc30bcc15182ad075d5b760108fe4adab162c13e858901215b26b4786bb0a4201dab47c6bf05621aeab46c2f906a647b2027c583009d59ee53c9502acd301cc0388782931b0b7439c4975adaa2dfa4b7c98d12de1bcc4ba5655948e2a3c5678c00aca328fc5438ac718015916296877eac5f008c375898c9bf30d5c6fc56179be63cc2b01d68d1775579eb738b62abab18b46fd9654ab9b5e2c5b042d785ae0ed2ae3cb090de62d92ad0c6f316e9564e3168e8eab0f1bfc5ba556d8e8a2cb2ab4c62d163a3a3c573555998ae5352a9bc8051006563c3a29436aa23255c2b5550d8c5a20046a195d10e8a2ca2a05d40b16695356a6a9507ab2e207aa6acec12b6153366a18b1ca983135c26a85230ae952360ee8ae2a8ff5b245ae544d8dc22df2a20caed06b62cea11ec23d169d50c6bc69417976e5036588870516d9502e17c9752a7432f2437c8b18a31f1cec407918e9b6f36dc9c3d605176d4cb61a983591601498e37c8b1aa3e35cc45974d6d86a635b28c0cb41168a1cf45a351078d2e331c7604de5a302565c8c08ec12b5935ae35d881508fa4e12625c2af0449275620b841900d20d32424c2b307e5010e021804506991f6e12894dc8fb311f435d47a9a2263542185d301075d08ce316865b103e303c2ca404f84660c2c4198b931a5208cc3fa80490616013c3ed87d917222e5cab386af171e17cc5c994c10e7e1bac728971913ee27e457789a91caa077479a86930a7a30fca0b430b84662e3c5bc87f50092013c5cc830b17225b7435189d5172e1ea45c68d830e8a27dc4f786e51352315c5b38723103a09741fa84030b160edc59e816706fa324c87881208f5308cc5bc89d5172e559c5cc830b17222e3c3518a7f157e28dc0278849167a100c5078a0314023a7447d8995190629446c086370e961d344368b0b0462497465587a91095275611987f50092013c41a87db12e334a45c9492388063bdc6818be92c2621ac4fd81db07aa248a366ce9d11b6164c182830323e10c2e11987f50092013c585830b231616242c589d486172e3c3768b92846708cca2c9387106608cc0279387106a1f5c4b887f500920e2c2f9830b28621b345d48bbd176a312c5a146cda8621b341c088b30c5a35ac40089ef18ae568432d8c0b2b6135ae3a28f39148e2b3c32d92632b6122ce5d98b41176250a477e8af28617013c9c3883512e208cc3eb87f500920e2c1be8de506fa0cd42f993a11b8e0c344598d6b0c5a5b344008e3513ea259474e910718f247142ca846d019602d451e81e70615312eab494270e8a4942366cdc727424cb4a05862d2d9a38d44008965130228044fa89f7220e3a744d48c791f0247142ca846d016a1b3456f8bc5169a4f94181884b128a312c618879b0f3a21e2625c4e72a6e312aa05ca5317a250ac54d8bc31696342ca4290611f72)) (q (ReplayFast.packedGroup 6 0x14426957f394222c5aa8ad515211946a63ae91a90d795fc60e1882caec71a94bb157ef8e761cd2bf6c6ef0de22c1abf5cb6d0e0e2c42b38cb2b177659c442c43c987923fec94657e986f60d2abf3d7e72fd21ba45b857e98dde5f9e5b68701176d5f965f08b429b8b15746e257e3976a366c5d457d9afb22eeabf0ca9502795f6637197d8afbf322c03b8815055e1af2beed671215d5f6e5d497d98dde2daabebd6810dc6029abeac01904fa517c1d757d397765f463718bb0af9f2d848648b3292c75cc44b186bb1ffa5b22be6c3630fed5f2e3da8840af9320c469657c79afe2d6a1b0c7f7161e0d845a05473996a320ca3957c58dfa2c12be1cb3923462c1abb2cbc1175e1d145e651a78df61bf45834a79a34e29e44f789fb2eca241c42e8e2707a23c946728ae89f332d2c5cb8b1916c23e6457e57c18df22ec2bdfd3a904895eb65a5932d2f595ef60ed8440af7752941ee82a507695ee60ee8af2af6f117c36b57b596962e5c58c8b6115fa0fdc7cccf9926c95bc63e496f0aefb5df45e457b3906634b2a81c2f907a2540abd6cb1917622d8459982ef04220eec17d939eae975d2c595515ba2b65302bd3d51915e627ac587579d811a0d3abcdc36515c55e662f38faeaf2b19d433b801aaf1b2cbcb5cc3d12d19431e1e8854105f20d4c86355a5ab4a2d02a81d0c70a8133961e893df2bf233940ed81eb2d7129e6a81977114f239b2bc5cb4316825e263738b02af03179c984577f8dd62ce2bbecaf9168e2e4c5ae97799f323852bb2d01313ea27ec478885d2eca389a8d3d771202627d44fd88f110ba469c71357758de62d3abb8d1c90a822c7a654c33d19524f7abb5cc191952427aab8d57116b15d961e8831894d31f04534575789665ceabaacc3b1fca088403a8488aea72d3c5ae974f8e0a2c12b9ed73108be5cea9ddd3bb14795cce39d86bb28b91f0e3e18738ae5b2d747b48b46a317013c0e5918b012e19dc20f816727fe20bc2c5971300420ec41db85831db607fc1ef913d2ece5c6425986daae27059cb4bc41f1c51462e0e5883323153d2e010801909661f2c7a555ab96122d9437f8b7ca317072c8c58675009e5d3c00c945f0f9656aab2fd6812f5e1bdc01155af8f96024425286d6a317072c02795210b16462aa9bd65703c1548620e92d2a317013c8c581cb00321f249c1809d03f65a5c8c58019009e072c3e4809d1a594aaea988b82a317072c0279027a9323e2461692d300353e263e484ad0dad0c9619287fa9cff23ec6b64e29812a0b4a433cd33003119ce714881a8397019c327804f10ce20d455a974f004234cc00c867302ce072c0e48f03076e5644ad58eb3077209740fe81ff0f0a1b6c24884b31cfe491c8be8f892e822f149b98bd09cff3e245c48b9917a239fc80dc25f12ca16da7c4c81b1402320c1f99537272a200a795c40316953c8e2db8b3c956b15542ac86d690cf019c0278ab51e4618444338095039656443e995aa9e47162c03385890b063caa6adc5b71725219e00c827d185a0eda169c867076d0b4616982d10db1313e16a82d90db12ad6033804f2b52026404b947b0c22090495547cf97322cd45a687cf15fd234eb998b928c9b54845c143a784f61d8c39943a596e21e245b7419da04e2eca033c04f156a0674ba78d332cbe313c0278ab52e9e34cc0108835033a0fd41c58c2d2bd2059c2c18f2311a61244259864d1f120e9492383dd074e140c2b882f300ce1b543f7406787720c340f386d90f0a0804191806721e22e245cc8b4d17a22bfc31681031c6a356a7c4c01d076a07f4aae8073296e372a326d17d2e2a0874326819b2949234e18681e707161b5c36d878503f607fc1da83b9248e0f7c2818c3d00ce2e2452b8a9f169a2f1458d8bd117663ce4316835910061a749b989f513f61b3442e88d3188210fa033c81d140628045038a0919f6320c72a885d2a6e50ac5cb8a5315b62a6c5c38b4b1632019c8fd85b706b210fc08282e705d6406c434849b10893c8eba7819d2bd22ad441a804f185a160c0b38c4f07ea3b6c1da81fd03fe1b6c36c84910f0a3c8473f881d1402320c73f83f32a1a56ba790c7e70d793b6e7918dcb1bd701cc7904c4fae9e2ad441a804f033a0fd48c587ad200e0a0c7a491530db2124439981612bd2089c39d875d076a0ee42c18c4f17122cd45a68bd117664cb417c862d1f125c4a627d72d189e37ac4008ec713ea50a474e88f10b2a164c32d8abf14fe2cf476d8b249bd737ac5cb572daace37ac32d8ec69bd750ac5a58b330b6e37ac9054e7f966a2f145d9869d1cfd454e27b87c1186d2ad60ce9153009e2ad404c965f812e10b41209382ac97154c2a78db2ab8309dc1da5153a8f62ad655a883c9fbf3f7c58d4c2dae76022461686d8956b0674027825122a6460436c808902ce2ad28c0c2df0fa52ad6027819d04a2160c01091532a2612cc24895e907ea089c0ff83b507720f849c2863d2e2a185426d8ab517962cd45a6975516352ad6ba98ab521e20d448c095c10d3a5694aff905b0f120be45c99425184d5706bab8b44a30346048f8965f2eae0be4388964a956b2ad4ae087890e7a1a74affc7212bfe20728a9d3352d9e0a0c40a83b502c22fca128c58b2e5906762c18251106a162c027819d012e02643db9383013a1b5c25680931ebe09040ff8ed7076e) (q (ReplayFast.packedGroup 6 0x1bcb9d804e80df19dc33a861100325e5400b894d122e00dc33893c70afa543c3278de91f86029c5ed8d492c6201bc3c9896b21fb4e949ed93ce80df15f4a8780a70032005c023804117c2277c4ee89e718b633d472a91c51a961a3c232806f2f5d2f6e30886750cee0064bca801721fa2f6a9edc2fb244221641b483bb13be27744f389e92a6a2b7462d8cb519ea395442e831b0b7616dc069849f13fa04241fc8891052a60aa87ec6111bd23f0c33a867721f94b0e10190eaa1fb1ba40534fc38c2219d433b9795002e4f6a7d2c35d1bb635645f08d4513be27744f38ca718b6320c67a8e551d16471440290830d1e037428683d31f492f6e41880228c2318445ed8fc30afa013c3e391629f873f0c3088bdb0afa013c4178833242e0adc33b86750ce2193c96190fd308e59ac59e8b9316164c1e1e09306b08f4b0c2be864f0ce219d433b82b70c22485c5ed804f106620bc7e190fd0afa013c3e398472ac62d1c58a951d19220c041ac895b13e9611e1e0862d192227d44fc89fb1d3a33ec72a885d238a37dc34784652f8615745fa9338a9db00ec4fe50fd94e62acc5ae8b532a865cec24885b712ca33ec62d8c83130653b487e52c38c222f6c2be804f105e1f1c90b86710c9e2e5c5b08b4b16320c041fb8359258612442db896d120233dc19d52c38afa013c33b86752e753f0e3088bdb0afa013c3e391630afa2f6c308883317062c2490b8b51105e2e1c1e087c71676546c18091a32066246a5edc57d0ce22f6c308921700923f0c9b48b8e9f8715f43388bdb1f86193c308921700926124c28985525861fdc378836916324e94c2352c38afa19c4308921717b601247e1984930a261544ef8c830de24b0c58c58558de22c12c28d60313ea329cc2c87f6b09315f43388611242e0124993cb7f0de22c22364c70f05261b24642d66b190a2cf2364c7d7056e53f4b96925b007e127c24e93270fee1bc43648369308d4c9e4ef89dd13ce316c6418bf91caa31e47d19326a4b761242db87f712ca1bc41ae8c8324b62c62b96d6032a2332145a154fd94e62acc5ac8b612a862cdc5f089df13ce612462d8e55093e12648e293e50d1e214c289951085272de45c38b5116760f04a8d835d17c20c0496089df13ba27a464188eb17f233d442e829307360e747b481ef20de3112993d32728ef2d2c92dcbfd192143f663c8b5d16c2550c8fd91c527ca1a3c2898a0d24b643f27e1c8310c222f6c3e386770cea2f4c3b294fd28ed2f6e2be86710c221f1c90b864f2e5a20c45ed8b8516be2f343168c9113de458c7e14bdb8c22401c24888310f8e485c338864f0afa61243fb835d0db2090c5ed572dae5a2102c25d1c916a15cb630887c72e5a2f1c6278b170e661d9454c4fc399ea2fe45ca8b490b6e0fdc2488a41044e3f0c58b572d8c221f1cb9687f70db20d74121823f24795cb630886710f8e485c32789dd17f233d4c258b5d1ab6124452090bf044e54745a3835d2e59612e4ee8cf50ce219dc33a864f0e065cec24885b7161560de3818b089e970d747b44d6197822f345c28b95178e49dc39f92690dd627d44fb8cfb135216dc79a86e1093e30fa308d8370ce215f47a5861100923584418966b13ea329c9b187f69ac33d2c338857d0c220124327984b1ac20c34c2898550fee6164378984716321a8c9d28b5ab08f611c58c585986e62c42c2ac30d13be27744f39849190633d472a96030b763e8cc2a8b5b1786615e9d293ceb0ab127c62d8c79007e320c15b86a3121a615431691c5100a144c92dc62d23f64f9492d5855817203e415b8b612d260c1c2108ac1069604041bd8afcb0a328cc55d8a7b170250ec5bf8b51170e55f4c27c7f72ff30dcc584557d93be27746538c8319ea3a2c8e4874d0e9621a448685b706120c1cc274d618afa612c7a586710c2201243279851215e277c4ee8c832c0655f45ad8d61165955f6351957d2ff15f8eab097e2b0a72dfc3718b7cb0a328cc55d8a7b170250ec5bf8b23170e0f441b4885913e22774653874d0e9633d4745886911b216dc17f82fd309f1274422584d8d464f3ac25c831306d510e5a89443170d61264ef89dd190633d42db966ab08f4f3c58258458fee0d745a54f0f970a2e045be8f0f170d3fd67fa8b0eab5f3fc42db4f4bb06e3d2c699858b2b5d610e34e935c9e9719c433b86751e9561065be983f8dfa2c22c1ecae32ab62c0a4adc8fb19f60cec4ad85b6ab47568c5a0583b905e2d2a9d7c37d275d60e637f8b08b06f19c42be9825306a18440245835b04a60cec149831976e60be3788b149e973d2ca3b582d96e21c1c58a582ba00621ac287c50f0d1d60a637493c0b04f0be41a78b42b04b1f2c36c823f28ed608e34e964eb0432dc47f88d5a9853575c5c14611883a18446149476b03f1fdc1b9961cb03b21ac1fc9092b037025404c8c2d27fd606615587eeb02f014426c58138fee5974c0998158dc62ca2c09c6e31a9a2bcac08c2872291603e9af95de98ab3154053580d99c6334ac05c4212a4d60263738b16b00f59dc5ab58058dfa2c52c01cb190e9e2c52bd3d7a7175930466088ae8a56751f495948e391c62beabf8d6a92fe1600639f89f713523cd2bffc1dd06b60052bfec1d314195fee4d29706a697586c008934a8a27144c286868eaff32d84b278b32afef2f0c34e8bb0afeb) (ReplayFast.packedGroup 6 0x19c6369833b093a2b42144c49f18d50936c148217906215f43388217049a2e0c5c98bc716ba2efc4328289206123f6211944927ce520a432ca4b15262b4c19a86c52d5a2cbc1b4885905f65244a9a89df13ba4d7456e8c5b196a33d435486ab0636034c58a884720e6224449b862b0212164c0198c530b79093610b81e9049a2a641448b1710ca42343e4809d0e0a2dca432cb170b16108c9fa870510ca2dca45dc3bb05f60fe413590b91f812196bbd89c8849b2a641448f6f04990a2610b858b0ce201bc0f48589051251ec0479026851315f4120821d040252ec144424d90625aac2be8217066a19c403781e910ca06842119837049a22ec38187f713be23ac58283bb1bda5cdc65081490226073c0e6424d849a22ee3818b00849b1fdc4ee89df196a1c0c67a82b5160a2c2c50f8aa705f60eec9aa83f90499219681387c907330274a0c42f582265fa215ac03f007616f453f424dac9e0c6c35486ab01a6212c42388791122042401942178ce220c42be85f3042e2e0c5698a9314962e4c5e38b5d177e54745a3830106ba1fdc9ae89df13ba27a435486ab18b623ac5fc885d1b120cf48e68105109621144548885212e37b41cc80dd10da18ac6a242179cc22d249d28e61178219c45af8b4907ee0c042be8b8515ae2a5c03781e910625bc46eb9027049a0c3417a8b1705de085c43289c51386273447d88eb10ba380c19e843f088a089c07c83b9039e1b6441481cd029205741d18c8b04ba2054466821f056921965af886504a2087410086bd0ef60a22432cb1705de2d241fb8227048a07ec7b488f911f6316c48e843f26ca204c1dc8afb0662032c075902f0b35085e17783f700de07a481381a10d5e1e143c6878b0db221e4113824510ca22ec7b481e711fa23ec647891d087e4d941de821704b61c14026424d96be0fdc1808b3107762c5c17789d9049a4e7a730cbdd1cc1485e43a8845020a00ca730d2171cc20c0491b4e61a46e19c403781e910625bc4813921727561fdc4ee8bf90d8a380c19e822708621b64414938b0fee27745fc833d01f2380c01e89e910ba277c47596ab305e09ac730940ea7570fdc91b5027802e0064813502f991640ba90bc671230b1c0c5824e618746073c0a481cc9baf19c44188a99178e2d745df8b47175a0c041ae98429a9f56f45a049b1802e006c00c896b2d024274c1189b08ce301bc0f48671066a4ea420d87c90f26059c64a83b705a607fc759918522e519c641881e90afa19c41fa841f242e20a4045809d29fa0e146eb8e6128322e0c5c98b47165e353c57c4e619cc22e126ebca950bd6375c0f081930b1604949d554fd8afa1624bbb947aa8331c043818b06a52315a40ee8aeaa4ef032c67946118c222e0a92dd7ff15d939865ca8b491662353c57d467180de20b43e486711cc2485e418912195325062818d80517592a6654c9121162d19c62c5858900de20b43e4857d2dee01bc41687c90b1212cc2c5883103d219c40b38e29076e07fc36d47bd8e06587233acb7308e22eba338c01b0032597a0f4c06f0afa07a402792d305b615f4338804e83d319d40f490308d9328cc55d8b8716a22e0459d83c117c20c041ae89df13ba4b044f888eb17f21d2c3a6839d2d6e0cf233ac57d00de07a436486750b061ef2726c6fb17611ef642087bd2d7a321233ac8310ce910f621e8b568ceb160c33a4e01976a1bc4589467583d201bc5c9867526fd1b26037841d30a221040379521106260ca0f4c2b700de15f42f985b3306a60940f48bb90092485c20e98510d91358610e8e4c95832f345e086a30c5a2b5c54b8a4f175e5d946c196cd13ea0c141818cfb0d9a474c43c8ac118d51b265e68bc1170a2b5c54b85b3178e358493b92690e7e196432e89f710a626a44a491d51e6907a6c12857d306a01bc2f997e30d92616c70087bd2d7a5cb40f4862d24b649fe93f9848a4b71ef4b5e972d0fae16cc15b8a2b14e62acc59b94fd17c2196432e89df10f2316c8e2846524b6434c5ad525b97c2277c62d91c50c5a1a8cb0a92911fe507a62d982b715b6294c54d8b6116960c041ae83f70fee277c4ee89e918b623ac5fc8cf510ba3624701833d23a6473411a81051582496c32c887510de07a4455886930bb425c1cc585b8b6628cc55d8a7b16fe2e1c5a88bd90f7a5af4a8d8b3b17c20f041ae923505261a8cabe46c9b04a01bcbf185b30afa60d42f9985b30ba1ef4b5e985f0d925cb4be886e316ae2d041e0835d07ee48d2c2fd6932a220d863718360b0bb60945e9585bb04a15f4c29585586ba48d2bf1c06f083a6144700561597c2279c72a89df1906316c1ae8fa526ba196432e830506062fa442388050c6e40d41e99614aa235444bf18bbab0a31ef441651d38cba474ac24cbdd0fed5a4e4ef89dd19063cccbfb9692b08f2e1c5a88b3b07820d745f083011e1e40cc4ef583590623802c17c9dd17f2277c1ae83f70602380c19e890d020a1aa43558847118260ae38182389c036094c1a8e00af2b1ba4c1753db80de20b21f7cda707dd4e961ac8b1687330ef421f828d073107a6437888b0fee277c65a8c5b00c218ac6a2905701ba07a46af4fc3ac3e46bc43583bd087d37a61de886a97b70b6c36c4677968e1bd45a04675a5a60b6c338c7cb0db1184637a8b7c80df15f433a86770c225e5400b8019008e))))) (q (q (q (ReplayFast.packedGroup 6 0x196603782170cb220a43ed876a8cb301bc10b8659105a1d9499a87332c4e42d232cc06f042e20c40f48bd327fe1efc20f808b22a651ea2dacadd0d7d0bd63748bc8857721b4434884b242e04148994217842e07a4037857d05ea0aec5dc80490b6a2d249d488410f76423433781671db6375a2dac57d05760bd45c281e9042e2e5432e896517720a245e086a30092264c4c088f9179a18b456b8a97149e17cc32c8b3110ca1abc2da89f513ee3a744d4859308ca1c345e38e750d761afc3b88d608e1b1bac39f8f5c8b6b1a8c3168805100218dc9348d1307a61d2c1ff82370f3a21ac3698951133a12642b5870d0d1e0d642da834090cb2f043518bcd0c5a2a5c5278baf1582360c3ce89f513ee3a7436689a90b2625148ea8c308cdf2f345e0857d170a18b40f4806f211a5c4c0b3841f1bae0edc1dc83df04ba07f440289f7105a26a442087852e0e30f4bb246599a860be48bf42bb80de07a42be821705ea197447c8bcd17822e14316866f07ea0aec186865916be0f0464889f513de3a7448385950b2611944328423211a2104650842326b219d2432cb95152e293c5a48d8906020e741cd902102ee02cc1368fa88cb30aec03782170cde0fd42be82f5172a2e145e6862d03d219744c093e5123617cc4c3841b083e2d24846853110ca4e9432c48658f6a31aa32ccbcd178218b456b8a97149e2ebcbb28d830d3a27d44fb86cd1d3a26a44a288790b2647347c091d510da098439342bb80de085c33783f50d8a15f417a8b95170a2f3431681e90cba26049f2891b11f22f0456b8a97149e2cc46a189f513de3a7447889072ce6419415d8b5f0cb2108cafc908d04d609b41328531209d19bebe5882c8cb30bec5a4947d2c9e380c1fb869d0d56092a15dc57d05ea2e1410b8bcd0c5a2cc46a189f51d3a41945ca967311e2577403781e90cba26049f2891b11f22b5c54b8a4f130e1ed49d4882d169251f41fa82f92416256c14a8ee305761964827465d979a15f45c2862d18b6320c2ca8d43100a200464880cb16620ee4bb28b5f0662375c10e947b21190bd6629866f00de272432e857d042e07a443287f706a20bd4857935f2dda51ea17ac7f706a20bd447e96ed19ba091c1a44cdd88464f9c4d8c017008523f63fb965d0dd223f41b492a306a236bc1b4903d15c90bd63fb835117a63ccc4f782f51362604c211903c85eb33743718daf2d022bcc21182f499bb029c6d7842305ea2bd2432c86518a619bc10b89df0afa320c12f8f3299431afc10e947a98a7085c81389c9842e197442081e90f6a01bc416842312fb25f40454865842e19bc32e857d14662aec53d8b79170e2e045a889c916fe50ec43286310c665fe41e087f713e255f43a6981d246927262be81e900de21043da882d0846543c4bec6d9048251ea432cc9113ea1b26653984e8cdf197419a857d042e07a403793a9083621043da87bb0f265c4c0b38dd700420edc1dc8edb07be12e40fe81ff05ea30f48b985ef30a60d443fb805113be337462d8c832fb218b49de859308e25f6a32ec57d042e17cc629865d0d92617cb96866f20622ff493f8b368d932d44a8d86c88cdf2d845e1886516951976629857d042e272432e81e9102e17cc6508a37157e29fc5bc9567172e2cf45c88b8f17c20d7435189df13ba279c4f48c8314a22fe472a885d100a18dc40083b907a61cec3a5886d00c621a4449897d1bae4f1c29887bb20e621d433783ff046e376c0858340a0e707546b386810d31375e0b3841f0761328662982171392375c65090731696097c84bc9df309141ce10b89c918a6375c650902720630d74817c7f704be277a813d4af17753286a888ca11cc31b8c5a04ca1aa22371c2be835d0fee277c4f289dd18b6320c4cb8bf919ea31e415a8e610dde1b8c5d58ac7286e2014b0a863710020f4c6504fa5a39a2b42730d7d12a21375e2be93269a27201440093e507a64c5a32ecb8315a62a4c5258b93177e2d1c5db8bc92ac61a8c5f0835d1f4a4d744ef89e513ba196432e83050606316c641899717f2526c31b880107a6413c650c74b10da08dc1ff879d0ce1314e4e4857d042e01bc2f98c53190a32843da882d07ea1b24689984913be097cb494d1396c22d2c1ae83010fee27745fc8d130db132865c18ad314962d1c5e4956316ba0fdc1ae83c1246a3e92629c57d042e07a403789870f6a20b420f8c5316f2559c5cb8b3d17224f1c5f089df1ab2320c5928d83171a31ae04e8dd698a701bc4c387b5105a107c1fa857d042e07a4635808b1f12398404e86d918a62f543fb89df13ba2fe46504e61a4763984ac58baa9cc31ed47308b410dfa2c0a730c1e900de20b420f808b0a620fd41ae8be111ee4b044ef89dd13d2316c6418bf919ea217463c961f0c5a360c8e988050b2a356440083d30e962144b28888b01ba041418291329baf3e246294ad19906316c7c0917108da2144436888b15a20cf460c810501b9328612f8ca098a715f46294ca1844e2d2c9058b332eee0912635c06f0f6a20b420f83f50afa07a459d8f7517c227745fc98410f6a15f404e86d91f12089c9058b2318a730ec56ec21d04a1272610b92fc930f085c42048fd91fa5a5249bc373162509361528286842f093410b8831178d085e10b824d130d2196351830106ba4d72126c217049a4fa437888311629) (ReplayFast.packedGroup 6 0x563cb8a81492b2a550c4b58bfd0e7e4fc21e1c57d006e013c36f8833032e1dcc128918b07861cec35e8203043a25aca6795532596573c4fa45b591e233821e1c57d006e013c36f806f1066065c3b981e90e1a23f4128894d0f0a079c0d086af23161b144ad896b100227d44fb89fb1d3a23c447d89c710ba25f41e083c32e3216d4bbe8a91226e49d21e1d01307862d1ca8e8b2f265a092a1e1c3c1130e29bc5138b4516062c741b282ef078622eca488a0d0fc9261e1fb932d24be2c04125c24b241525f659b91c508ca1afc2da82031baa2c7a4b5cb6117922d2cbda8b1906020fdcb8c835905de2ccc1dd89d9273e27fc1138c0292b72e1c5a88b3b17062c244a8c3c124be3fec403494d80de00dc2be804f106607a40cb877311fa162c2c486df12c620b436c944b2dc63a8cb2286bc91fb027461c973a8ee7065c01b877310cb15f40278f89270630ec2c596e28ee715f401b804f032e16242c596f68e1b15f48c596f1009d0f2600d9756832f160c01b86df0afa462c027883311fa20a412881971b623acc24880f911a634bc799911d13e9065e36f8037106615f44a8857d006e462c36f870d106651742c588fd10521e143b9806f10ca0f24b8c977d032e5aec3fc92412f6a39c44fa89f713f23a744e38e550b26119426c855d0fca1a64177948c879315f401b918b0dbe20cca2e88650e1a162c47e88290ee601bc2f99013129a05240cb90f106a2245ca398d2f2b02246c73883c12e5e27d44f78a71002623c44838a8507ee5b3492f83c919ca1a745874197812e048cbb381cd00e6065c6e54951a32618b4697494da8ba245c697958127e2568a47ec0370afa013c3b988330e1a025c36f918b00de20b41fa8423038616242c586d9044e5b8c48b88fd0c2e550c6e5807328e2557469795a31e6642a447148fd91fa245e5e4977d175a5c64b8848fda8ba219447e971900a239dc7cc87f91ce227d474e85930b2a119406584d9066251c42ba48fda8e623e448d888111c655dc58e48e3a65a3da2440cb3724162c7a432cb8717022d4459d8b7d06021a747c24855a65a23e47b44793a96e55723b9d7b3006d117e22f84b286730fdc1a983388e1b15f401b918b03d21c34212882912fa013a386c0370afa013c0f4806f105a1f2400b95d88dbf20bc01b466f96f22d4459d8ecb1d125ea232ecfbd01b91966c009268852723ac6f640378b0600da10bc7730fdd05ae3dd884080930cd45fd403783d215f410b8659006e01243df816b09ee5a7c1498739178e094c36f84a916e6210437b870c82d7085c32c806f0afa00dc02493ff07ea1efc5af81e90cee2d24180816b179a40cc47c86d9044e4e94701416b8cee2d249ff908d038606f41fa87bf16be2e54418865d178e13cc386866f02d62cc2337c0112d5e5acc5f9819f019603ac471416b8cde05aa386d32b175d19be65a97f282d7246c7e08b16806f196410b81e90cde00dc3e2884111020a4c78d816b0e7659c47b787f713be320cbe991c90fb505ae27b87c5012e1ce4b4380ad0b1652dc0b5429389ee30ccb4f870c806f01bc0f48217052619dc19a857d0cde19642b983f50b12512421193c71a9225aca878017014e253448b8037078243f491a835100850a4e10b87930afa19bc32c870f0be6321414988652e5a254447e857d0be621541a88bd506ba5bb491e495196c22d2c1ae885491fb5cb459b8be113be316c8e2846521a623de3748b5c90cb085c32c866f0f2607a43df91a910811e4e03781e9042e1e4c33b866f0ae6108cbeb47938be615f410b870f0cb219bc3c98c852e5a0a4c3ed885506ba398242ac7f713be27744f48c5b190623ac5fc8cf510ba31e4a3b82b50512474c18083f71c06587c8e6833d046e08d45f48105114e617482747db8dc62d5a149cb8705262d4459d951b078261523c9c57d0cde196410b806f27fe1efc1fa9847190a1b641138793061a1f6cc2489df13ba320c5fc8f4b28ed1f6e5158a7315662d84aa18b3716ae2f841ae89df13ba27a46a28c5b17f221747d291c48f27404c5ea87f713be27746418bf9245e0cec316966c8f2307fc122466f842e19bc3c887651e351e46418879117a505ae0b594348f23085c33787c50cb213dcb4f87390e1b094c36c466f8cde085c0378831172607a4386867726fd1c36337865916a6085c59e870d06ba1fdc4ef8cb51d9a43ac59282032e851c363378b8d10623b7a337c21700de20c432c81e90cde19dc3868ecd21d6080cbca8b592cba2cac3b5d38f0fed1c3610b806f106207a43378bd30cef4ffc3df8423011519be10b88310cb215f433787bf0cee1d9476690eb0d76404c5ea820308ca1fdc4ef8c5b196a2f642c98617216a0ee48dc4677842e20c433787bf17a519be32c821703d219bc9958e648cdf196410b81e92656085c9ed81e90cb2109432e84f30b120fd4418867706ba1fdc4ee8bf90db223dc113920b1ed22c7c57480110b165abcb7188152cb60cc232ed6af2895196610b81e90cb23e4ca8a4659842e07a432e86590f21197619a841b234254043c94659842e3e4c32e841f0afa19640f482171a9248e400b801b003258c4420841f1a9215f47ba8be113be316c8e2846506ba0fd44f4885d239a27745fc8d45002e006400d894d006e245c42a8ad121a64d0232ec65900de085c2b9c5731059)) (q (ReplayFast.packedGroup 6 0x2d8a85cc4a52361427e2bf8118a0e737ec5774fa99f522cfc5868af1080659327d4c6630b6e259467d8909140617fc6818b3b0c462d2a6b8cbd1174e2d345c48b9915fe188c9758d709f132c6c5a68b9915fe4114b264e4395fa2c64a73964c8a4723ec67d83f315d235c45a943f3aaaa3da208ccfa9293239d441a85810186031c1f98ce300ee1aec241852302323e243db87b90966390a08ccce906fa17b419690fd02320fc21f9c835293216042c58d971f5220cc7b580c7018601cc1f986d70db63ef43c287b90fce091435d837d0232324c244832d07ea5c641dc90731042281c5048e5510ba1a4c818929f207b0774576503195fa2c64b168b6087e720d4a4c85810b16365c3228fa910663dac06480c70186124481e90310daa43f40f1819f07be42e4197835106fa3e4ca2183f3213e2f4287ec3812e3254dcbf050b99b2e19147b581e3033e0c8c3fd85ed013a090ca2183f321532f445a6909f9732276457f43f3aee60fca81ec491106a52642c0858b1b2e3ea44198f6b0192031c0618097012a12ccb8c903d048a33a41be81191926132419683f50d760ee439d9073103e280c5008cfb190616dc4038b96a0e72f445d38b1b15fe2d8c1b88c7ea07b5c6441a8d970c8a20cc7b58e750db231243d687e70d7a1aec23284c90ff60c8c0cf95e5039e510c819cfd50d2540c636c93830f72005a7dec6d70f6e5cea7d4c58729313e661e088069f272d345a58ae7214e2cda1d6c3df075932f665e81309cb320745018a071d3a39542cd8b7b1cb22bb223ec6bb0f721edc73a845908f611f400d86db152a01dc1228ce906fa595c7cc85851f253e660898f9883bf044c0ef8f9981d604f27c9ce4908f617b27c4c6d90fde0b441224f5d8372078273fcd03080639fc5014f4b8caa2cfa78dcd0316393c5632a8b9c9dc7045ca1f4edf843e01da76dd55b16993a8e0fd8fb29d131dbc6694e7789b215ec2c087eb24524592732c4850bc616c406586bf04060c82701c8f11d3a2e246a082fb16c6072c51a8ba69a3f347c17580d510d5375e2c785e722aa34320ecc61f03b1372e5be86191735365e7768ba50c322e1a6c1cb2927c62e6a6bdc845079e21a26b7d1ad0d521d626b0d13f05fa1d6469cc6ab1219344e2ca80cb147933968b680ef1022004466ec4810b6104d609a913d1a7228f265bd301065532862f485e716e22e0c642c4711ab931ae69685e919d113f6b9884fc931b094c4c64c53839219fa618c853127616ec2db89fd00161282601c4a508f6134a5fec07719163aea342cb87172e2e9430c8d148cff19fc01b868497ab2f542ca456d895215b42694bfb974247dc5c94bd59dda18645d24ad985ce0fe484a4ad1907e2c6cb8c8ac196ee2a163828bca8beb17d45428cae8beb03c42fa8331150b08744ddc57f158117d65428aff15a233a45a6835b00e60ee4008924717a22d8c822857b0afe16042be8301173226ec5d38c19043a23e4aad86bd190623ac39d839d0bea201a568ca8515fe2ddc07880730bb207745688b4d06fa2c6c196857d06e2012c0089247174e3dac5e88b630c3a1a4c4c1898b113a217409792ad213d2b462be858f1a1a2a1457f80f100e627645e880110ff20cb2560c58113752a1654a8a7981e20e042f39353028d29d65bb8a718e0a2c6a4ffcb4d15fe20d45e589ff12fa2d8c6c488fb123a4d9458d4a69865a492407882b100ed27fe4be904493b316cc5d38f6b0c3a38f24e4c5b323162e245d38f6b0c3238f24c3c0cb130e04ac88c91f6930f2e9c4bec57d039525ae3f38814929b3cc465b9552922f0f44177921d087d23f61e884031a8606044fd88f111f6217418c9211237d238e01b8b5491770d9c2018ad9110323ec0c0486596be4b3c5984855904e20a40e64773834e069419e470d8606285236fcb892df22eca33ac675170919de3e396bc87874ffc210867685673fccb2441e98e961d3443641978ea24762037d45d100100de2be806f03d200dc02781970f7e0acc36b86df0cee160c1e146df8afa013c2548864878700dc159857d009e065c3df86d7231601bc2c4870d09661b640f4824503f61afc23281ff0e661cec41986df07865c64bbe94432f6a10963168e9928850f0e01b82b30afa013c0cb87bf0dae462c03793ff0b121c3425986d903d209140fd86bf09921fec1a8846503fe1ccc894873b2746182421281bd22f2089c1fa88330dbe0fb40cf80cb0ee60f0c42a954307824b3c6cb8b2290ab16644ad477387ea2f245a58b1916660bbc6b789d88787256474e8bf913ea472444042b38b0615f401b918b03d201bc027819727fe1efc36f8833117610942c483f50ee61b6411388fd2896528c279858b03fe07ec399873b0f060a2c03882b32aba462c809870f0be6245cbd683c32a862ff4819885487875eb41e190f106a2238c4fa977091c723c447d888111c62a1247ecea31af6094c39948bba7fe19dc21184f71e2a5a4453447738afa00dc037804f032e1efc2c4870d24b10f0e5488a78832f160c2be8037009e1b7c0cb883312c6462c0f48773078641242c592290f9223f421182511d660904aa0913d0692185c75196452e0a1aec23288bb2aa627d44fd8e9d10ba164ca9783d12a6122ee5c38b6115fa29d459943c38ee615f401b804f032e462c36f806f10661c3412883c30c2e) (ReplayFast.packedGroup 6 0x207a491c98312fe227467d8c57103e0fd489e8c93048203e451e80350196455205ed0a91ed6163c49180bd167a41cc87fccc7258902f67b58a91065243fc67d85b7092245e45008a07121239542fd85ff0d261a3c282817503ba02f4573517990361e1436b50ff9306280c3498d0b03ba2b9a6c5cec91695292679c8b4d17a22e6457f8b6315225daa127d7b72e624962022d0ff0afa093c1be806721fe292467485d9215620d44198f6b22a63d546c58cc3048215fc0224d8b86fa44f4649824101f228f40658d8b1132315c67a881b1da616fa6c5d1550c3a2bf46c58b18a2ab2bc45868d8b86e2362a7aacf5517a1454e5cb861d171543fe127883519d2365c87f85e12e3244de2c4825104823eca87fc24f06fa20d4b158d96817f28f405f93ba9d932f44a1585da930f196c2edcec91a15093e419824e86532bf458c8b4b174a2dd45cb81dd23e6012c081911a849f176c41a83290ff60d441c0898715fa2c645a5857b049d3af644c8dd798ae4b12127cbd103ba100ca158b971932040c66689191132280c222812f11f6093c1a0498786521fec1c0861d130e375c7b58ba7167e2e2c57881191d92207a6ebc57d0bb51fae36b87eb09ad261e2bd85da8653176c41a80670bce17642f1832921fe3af42f185e70b1e44dc5a68b1b1a1a2bfc5bb8dd715220774025812f11322fe46c48b63130e0cc289bc61d0bce2a4489b857d167d44de31886330bc617642f3858f061a02f4071cb8d16161bfc5b340bd8806342c32d8a03140e282444e88fb19f6395442e907b1f4637345718a6315d649749478fbf10da222442580e3060a041483780bc9d7b2bf458c8b4b17a250ac5cb8b75080607741ad804b0206326475e50ff8bb617642f180670afe3ecc6d081fb05560ac475791b08653176c2f185d900ce1fe487f8329055e28f46d0911980423eca87fc5db0ff216841974923974e2cfc578811906b6248a750c4592361248e62e8ba717162bc45868a81009632640ee8ebc8bb720cc212c835075b0eb4678805100ce176c6cb8fa5084a2bfc0ee8539192220045b1873b13921eb4399828327a514e65c489f513f23a7472a85930d321b7c2ae8dfe884b365c0338cf1084a2b9c5798af10caa4b149638a010e761d14484853915ed10966788a911b2e019c0ee89231e962cfc34989811906242440085fb0e7610946c0492383ba01444918ea116f5248e20181dd21724b1464f881d150628ec5cd8ac3161a43fc34c89811316320c42e880122e211143aa82bf124543fe2ae8dff03bd42e65018a01140e282474e8c831caa217443f863710021a4c34c963d088a144497286550cbe19844348a8325a22c327d2cafd16962f445d281dd1d43195472b92c48bb7160c1d645398bf610963d690bc875b446485c918b00ce20d46cb8f6b075a2e345bc8aef17322cf4b8c8d0316ce3a8450143ad80ce42e48c58f6b106a44647d2842514de289c5578b3b16822d2c5738b3f2e320eb459c8ccd1b3211c42ed82cb080e14e48e288751d3a43fc4fa89549f4b019c58d8aff2e32349a212cd9700ce0c346858403140628045048e9d11f621741d68a631546286c5768af315fa2a442c98fa50b290eb65038e551402320c5018cfb1d3a365c03383812e322a542dd85b70d2603e424881cf200e04f406583ad084a2e1c88ecb7d1b362e0288cd0b92316019c41a8d971ed622ce0ee869312fe315c4598b9921fb340c59e48b383ba049c349897f18ae260464189831d3a22cc71e8a6f144e2abc59d8b4d1696326c7c09171240e333285cc83500ce42e4b8c944321fa2bfc5748aef2e8a2bf287ed4431e7243f4459911917a22d345b1862d1c2a0c04359891aa233196c6668a03140233ec641948f1b9a51da87ecb972a3e2e645a98a91214d42e6033883521722f445c4862d208942e684f8f390cb633345018a0119f6320c2db8491200e3d5c79997f706662d8284fcb97171a547c5bc8b6727ee59aa822c6df16c650746688c90a0630ed41d781c324313ea61fa83af1e713e2659d8b7917123b2c5bd8035189a20727abcb4116061bfc59c4f39a08a5554a7f4e4396ae5f1c5b04d819eae2d2a6b8cf69296a0d024e4cf3917a1148e5cd8ba50e8a2e7a23eca811715109604d859707932dd42388bb0875b2e6c58681df8dfe2da208cc403167d019e033821d0d7a04643f386d682331244033821d0d7a1dc43b7873b2dda0e041be8351187a34cc01088330fce1b6411381ff023215ec5584119823203c42fa8331294a42cc1dc8f3114022824641885d100640c208cc6bf08ca30ec04e81190a46072ca52815b1b2e3dac06583ad07ea207c5018a071d3a227467d8e550b363c8c92d9072823311945e88b4d17122e6457f89c90849019e08c801f213e019c674837d08fa1b5c36c9229095e116425682430bda2a5435d83c903be338a23ec1190fce11f2033c119236212bc08c91b108b21aec3f386d9048a02541138ce30e761afc41a88330922427c85c87fb06a20e0419183271e5a078c6b880671f12148e2918b4b1c862e5a291d4430c5a36047c9852313e935c63228d71033e05247d48b97167a4b1c5c550b9823242e484f85ed0ff220cc41a801f0d762a5439d8ce30ee21f9c0758acd0db2091404a8125027a073c2c48d971ed61a4c4c0897f1906315c7988bd12392))) (q (q (ReplayFast.packedGroup 6 0x429e5c4862d17a1427e9178b6106022d2a822cb210b1e2bac11e8037105e2da45ba95f1253140ce6688d42847b2ddc590858f15d608f40e58b69205318647e9c655232d3e5e06b85949ec3090405f4f599f2e206a78fc3b9081d3b26017837d0849385e1c08e171fba06f4a9b4e5d895637fc665854d2a2538de85c8a0e9c5b4cf47b04e1d8dae4cbc36d4de98d72605a6f1c529066252dc2d786469ae32d4c6b888fb1e3d362e5a68b9915fe556c5b14d6f9bfa49048114d6189c61e6c3904759958600dc56f46b39906316c20788010b260a7c0c1851510d22144031888b126626dc3ac86b301ba0c4c6b08d6f12191ace00580b50d6611da3accc5b0b261454484847108ce1d646b080dd016a02cc48687172051358662d85930a2a41946b088448a7b002c05990290bfe14f42744d338cb619445a68037167d20865a688210caa29267e98a0690432d0c5a6878f25a91fae36b84af19962ac40fd975480a71ff4017837d00a620cc85983ac8bb72d345b183011491014e02987fd005e0df42ed8833075a15ec5cc45db80a600bc1c085db10662bfa2edc053005e0df4022806703ba1a4c2ed88331699176e4c08c83130633ec3fe8f5923e6124440090070a73272401b852280a71ff4017838106fa019c40b83ad0fd614e40298b8d15e6176c5a047eb902e42ca029c02f06fa1ff440b83ad070201140298ae703ba1a4c4c0897f1906315c6cd882080a7205c017837d0a721ff41d6805307020d440228e2d100a366c1dc88211406281c44e88fb1caa1b7c3d686d9044e1fac79c8d708fd7178c017924107020df41a885810fd5248e038864a8fd71b643f584a52dc60cc406580f1124659d2410c81f10363cc4ad883f50f0a3d7c2bf858114d914e6017837d0ffa205c2bd83ac80a70114017837d0ffa205c1d680530afa160429c8d330042205c2bd90b31f6607fc410809709661b5c3c29031077219ca410c1ff085a3b5c1db83df02d91b7eb6186928a7300bc1be87fd102e0eb42bf9498826b47cc5794053805e0df43fe8817075a15f4017837d07020d44022805315e22ba405ec65521e5014e0298655214e2d52029d26b1e6100be02280670ff620cc41a80bd005e04d436f8f6b079233c42ee80530a721954578882116a914e657f8b6303ba14e464846df8b061b7a686c26b073522ce1df8de89043019c41a80bd008a32444fd885d13de315c4fa8e9d106604d43fd8cf10bba20848828425160e2c3c71b8e6901961e1451e82410db120865c48b8716a22bb4bc290a68dbf20cc09a8835005e50ac0338045017a1b7cb8c90450cb6427a36fc835106600bca158045026a208432d8b631922320c47c86de904320d4419802f2856011409a8b9916a62bbc853837116151b7e41980bd005e04d432d8aff16c63624b158b4c826b00bc05e883510661fec022806723163dac2d985dd1b1604d41e4880113ea264474e88210caa343436f859290432dec5b48b9b173e38dc238869d01961adc101832e87932f4432a8ba4826b272432a8522805f019c41a80bd0ff6011409a802f170e2de46788aed03ba1a4c4c08c831b164472017c067008a1fec41980bd026a00bc5cc8cf10bba2bfc36f8232805f019c02287fb106a02f409a83c9005e316c74e898113ea1a4c34788010a222084b358cf12ba9208603380450ff620d405e813507923a744fa8805053e0ee462d89811f4625644748c5723160cb44598cf11b16148cb6185fb09c6366c3898a87147e481c4104d8b8b8a401a459ce9d13ea316c4c08b8d20e65a0c07580e512462e42017c067008a1fec41a80bd026a0f240178b8d1166462c2c98bd508e2032c5b3832d2e320ee470e9072916743cc5a9402f80ce01143fd8835017a04d41e48cf10bba164c459918b1b1611c4579802f1735362e5758b69005f077404d869301962604017832c916721cc2388aeb231258d2439caf3231252b21e4cb9719e2177457e83c904670774819413580ce20d405e804504665c6409a8b8716ea0f242c9895918b633d44c08e5c826b08ccb8c8067106a02f44198045026a2e2436f90450b26462c4ac8e9d174e23a44fa85fb1002136c39d94f9139104d603380450ff602f411981270b661b1445989f513de27e474e8cfb18ae39548168d99199a3e8c16583f5143221cc09a8c92943341b42d985b7238a0ad47f88403186122ce0338045017a08ccb8c88b329c2401c24890f316ae2d3c6f18b509167011403380bd100a0ee4119832d019603ac072892311664472491d0070f5a3d249d08f469167165467c89590922315c8bc423380ce01144198835017a248c2d9823311662b9a119c067008a20cc41a80bd124628646c5869303ba2bfc57682331b870904661ccc3069108ce05f8a3d1926032c1fa82329b1716cc3fd80bd0bda019c41980451306260474e8c831922362c5d98b8916c6366c2ca8bc501961eb491683a729c60cba6c5c97f18ae26046418805199a0ee41fa832b227a324c0fd80be94332bf45a58b8703ba1a4c4c18e9d19f616542db80cb09220cbc1968db11431248e2d989231d922bf2491c92315fe3bf45c449238bb6342c6e18aec81c7362c57e40bd80ce1fec4f985d901c61fd41868067008a1fec4198835215627cc2ec857d017a3dacb9389230d2607745798aeb0dfe2b8a854c8050866) (ReplayFast.packedGroup 6 0x1d49914e59806e1d9c3b49323264a1ce264cc03b007a4bbc5374ac590360b2c40f4a458846005a4bec8fb11b61a6cc03477d971a55945ab45a59d5216949cb458d82e2078e0f1819e818316342c080c08a4b026421640c1818216340618ac4855311c457540c18efa1b144be858d003a20d4417804307c229140288c9901820b5c1d882a9216a1d9400e8247003e030c063832d18921fe421686bb012e456c69840c192fa2914021877d0d8a0f84028858d106a057c0608c8b065a4bfc3fc86470a4a14a426c94309933161c2c642a987c20ed4af2807105511df62c685870ef90aa603a82a90c8e4bfa562c97d0b1a00741f08a2500ea01c4323934a8efb1df45624c6b993225fa62ac37d06592b160218aef12fa2e2c41a8b93105e3dac2c683e1148a2c2c5bc8619019241cc1d8898b07ea513a3bec77d148b16042c6477d87c216343be80c306591df61f08043105e16344be8f6b148a02bc41a838b06fa1df41fa80c9192929165d38aff03ba16045c486191c7a1a4c5a6898306fa5e8a4bec82f12f91df63be8af1130e2cfa3eccaf71c7a2d123bed203140628045038a0919f6242472a885d0b6e1df45768b8326ca2c223bed1fb0c323edc9f285ff0bf61a4c29a815308a207744548af91272471c250458d80860f843be858d0fb20cac196975d158927463c780a68fb316343be918b0fb24bfc41a882f00860f841be92410ff22744198955d2eba3ac41da82d70e5a0a0c12286d918d6161422e91651a5927461f082b12602088c92983b52062274401081c300e63ac42168739013213ea2c6c3e10b1a0cb43fc8a448b1b1f6497f877b0eca0f843be918b0e7620d4417804301965d741da83b12bca09741fa8021043a07fc35f8c3b08ca16346238ad12b36537c40e8a01134a5c1cb86971695a32ef45ce8b7f29be186472c4a4580860f8402887d925fe20d41968cf306fa087435c8c6b08c2387426a94308efb1f6497f83e10efa322c3bc80f114d233cc3fc86b90b611df652287d925fe20d41f08ad118aa39ec76a80770efa03c41418a249dab010c2958527302d39ee41a8d2c98ab0f843fc8cb695a31f6497f8835105e0f8492983b503862b44196857d24452b461da81c306fa49043fc9031085a501c04c97970afe15ec2be86d924aa488c24585b0948b1f6497f8071055215f44e847d9905e010c1f0880d15a229143ec8ea9054a169419847d98f2607f41528c6b18aa1f646bbc45d0d75315607980772dd62892568c63b03951f66038819b1449010e1f08381065a0394195916b231603ac4e881fd18d60a9403b882f00861f645688f6b1aee02541438bf309e21cc43c2881b14063a741f08381065a03ac8b5918b01ca274419581fd054a20bc0218d77012a0a1c5f9807725fe14a435d861715a23dac0658c549aef05b416b842d076131ae0498091011e0102568c381065a03948b5918b0bc21614049808f0d06572a4e8c3e113a11f66417883515a1010e1c083e106560cb407280eb18d6295410e8c8b0fb2010a62acc550b2a2dea6a4c6f9161931ae41a8c6a98ab280448483e107020cac2ff8149158b4c041da49d1a722494a2e1cf6329810fee62b88e923b901a630c80479bee33ac60b40239f66006e23086da80332d3c5b38aeb2ab62ce200bc0190036005c02383fb0045011e03485c327ae006400d8017008e274462a4a7d8c6a1d2c40049d3832e21aa4e8c041211a1bc4b0e49b18eca436a4bdcc8b0ef61d941f28ed492df198c0bd85b708a213a23dec3690301199673d86dc8b870104846981f13ba315c2e1801b0032005c6e780691a06207c6bb89d08b87006c00c80170cb619547d243fb80821ef48464293903a3f1490741b7829e07441fd866502020a4c0db40a7806a198c7e54041814e26c4bd78019002e006c2e18047008220bc6a494c1014e00dc00d8019002e29f44b793c7158a19444d897af1b9e01a42f485e312f6274c77e91972341029e00c80170036170c01193d72932029c3c7896f27ae005c00c801b0b8626c4bd79499278e196c02380411036280ca608e9d19f617a484e897b1b9a48e284ecdcf00d2312484e85c30032006c00b804700824124a60897b0bc6274c0278a35158946864e88c49213926c600c80170036170c4d8802292df25bc00c801b002e170c01185dd2f5e26c6382961c92df006400d8017008e170c020806929821b6cb1780a68b87170c2bd91a08b87006400d80172372170c00d8019002e46e44b797af0082011c2f1883327ae135c2ae89b124724b145038e55263246da8dcc9b124724f1c00c801b002e25bcbd789d3237217a44bd898727ae00dc5628619236146e600c801b002e274c023804112de5ebc4d8923909ae3ef42ae804f10662b149eb861926364b128d0c96f2f5e006400d8017008e373c0348c470bba013c8d085d491770be445d51b18ca238f28d4cdf1258925be00c801b002e12ec0238fbd0036006400b896e936320cc9eb89b112f607748d48dcf00d2312484e8367106a35242bd93c7069e0fd46668fc527bd46a64d8897b1b9e01a4624909d0036006400b89d3106a564c6a449b186fe006c00c89b0a34320cc341517980e209ec99b4fa5a3ea4f1a1d6d1791f4a072cb85804f075a20f27d2cd971f4945e62bd80e381c62e5a8aacca72f994476a60854d09ad)) (q (ReplayFast.packedGroup 6 0xedc9a783aea15b42b459750c9a1925e6c57250c986ce0dc45804d41a1923f045714c5f946a317c6a0495f92be5c9458e4e919c36103a17bcafd1666465c5c342e185c2080415582f684ff4e8c13f93aa94631f143e380168b9b20cca1893a31d2244e42e692d3002e54ac1208a30aa5720cc2bd85870b0a0e0c69687fb18761714b9445cd8b0e16142e6867b2a553a469d188291d22572ea2484b11b653a464148e910b8a1b5a8a8d15115e5563eac78b80a7174e2c5c45533aa662bd211ec23d16c952ee30c94baab7b15ec86cc7650d7643ac848949701824362ad1caf5173a2edc5bf8b6d2b161864acd52cd8caa0774966559b99d6382aac7caf7173e28d4596558b95ea2e7451a8b2aaafb194c2fd557796aa2d445748a35163d4e062719380aae30bec46e533d87ee3da2550cb3b267a2a82ab3c75f0e65559632a8b7aaabb2c1c5858d4b16213b6e5b18edb15fd556e68f8be8a35318648d455558dfe2c3265dca111976432aaa0cb0505f62c02a9bc3fd16a954be59392031649411e8099047166d417e82f8b28a45b465c57a4d83a45a360c5be551f96c60bec59a5515968a4b145cf497da02623c44be9570a7b31774255883d104e1fec2ea93d9275a04541c151b39906242440285ff077205241d94d7b96261d145874025804a46cc6bd832085530aa45764fc38cc63cea431c3fd1b5a3f1484a404d86b20fdc177897f118e24647db93e50ac2159c7e1886317d20134116825aaa2319dc9d194f4aa1f1a4cbfe868e935723844d5550195e62d044c38b8d29ff17742558051023d29265248f3a9ef72c947bd865b006e2cd2457c8af1b3953f63288e6a8b873d7c9d1411f8b8653042ea8097023d15362ee8dff0956332c2a694c0a9f35dfc5a154e380425ddaa5dc6551fa135de0888d77011d52d672a9072a95f5424b988d22a95b0fa46455421a4d63cea215c49119e22e4c1c096ed105e0304a1086d70db60b748489513012e10ac6498e1ca67b23ec99e54a381d6526e1bd832c9bc7378c40a5499806e191a073c0e706615246073808ea91f1decbd05411898e5042a46d3a30b0a5ddc2ee8ccb09561f24a605483905e365aa3ec70516c951ee07c80a695432c2459d95d3154151de57681dd255620f449080371caa2dec6cb8d14a8e73b7c1954c03980612942ba854d0dad513ea2580e702be5c841d8544b87023842a1ac6512ab54fd686c918b09f6154caf553298042118c99453e98aaa072400b4ffb9ff6111a9f3ce1b238d4f6e3ae883c9fbf1aec35e950913c6397e69185530e6526ee3878bb30afa26ec9eb8fdf1cbe2f427efc57d13764f5c1a88fdea7af0a0c35d93bb1a46492a7efc3d10e761d748948bcb17de27ec42e8fdf07ea4f4e75f818f2b214f1e9c186db1f66521cb6e53bd80420074b7186bc8f671ec43d98016a45300746d892290aae1f4a4e9c91d13ea4a3431b89d2a4a32be45a38b930206422a292c0970a4945765938b35163a2c9459186630c4649427b4c30122ba3da29ddc7330aa61cda78ec7c11e3902a6054809905020ebc16f93ab8b0a160c2a7c7330e72148427d40a981520cac196930127560ed2054c37d01520a0c9d140a9875e0ed49a981c30152005c33c87c50ff217542a78738a75715ecbae53a5adfa340a9d1c5870b0a023a540c5b70b7a19445404d21882e34829d0c5e7070203bc0a1511da23a4e461be962a94e32c6c59a80c116c62bfc2c78a71223a0df4b15938f85de07745d38f6b0d2626044c5890910ba17fc4f5838d26c944765cc80c1271d29c659a87d714e22ddcb8c85dd0956014488e86d6a71f362c4ff8f6aa71718645d3536b87ea4daa9bfcbb716da011c5d4537996e2305c5d65355a32e2bba7d0ca4b15262e847d08bcaa6a70ed41d781c308594d2e2ff85fb23fa4d069f2868f02a6250e29989429f430be496291a9244239fc5018a011f3a11b40828cfb08e23e827c8d06b1f214cf650192c480d3360c034823c9b07360c5794069a67a2cbc0348b26a67b11c48ca804715f1465606c81dd232a166a99acb27232e2bc2997c41f083a005a995c67b002d4c6e5b28b7b16f24c5e8e38e331a954bf632a8e249bf30be46fc52d199f63a745ea9522a52b0df4b7692cf249e33a42e38120a4e74a5493952cf86fa493c04a81c7048e44f20abc09b0b264adc06b80d102ad4ab614183b4a547187488bd1171d9d4a66352890c88f3129423c84d0a4ff08fc9bc525b8d7a1aec10f848700ed496657f878915ed492657f8af1014e2bba91ed60117951cae29093230e551e0e1588782a47320045e8522f8caa2dda916cbb30caa2e6a6cac09b0c463652911c6d927061f4a90ec58b0127162404740918c322cfa047c08f0126024400b472b8e561b5a2f8c5b10af617c290bc51b0e613d1e3d680730ec21fbc28d8f468f731ee43db8016a4232d645a18d8915e9483e5cb915315de2c9458591f59a863fec49851dd95e6476637c8ae29a9335245cd4e2197422e4c5978af9179219440ee861d1c4147563fd939d1ec546e66338f2ea36f2d4c1808b3ca3430dec7ee4f198f0a3c6286dc7b5199542766338f30a11b07ec12241b381f206ca845d203189a00d267ec66319fa480a105c20b0012009418c818321153f2e423844b0b2d3e9647489ee9dab1c5c2fd4e59806e39643998731264a) (q (ReplayFast.packedGroup 6 0x256474e88e913ea17fc2078dcf82a60f4c8354dbd97062e845e4861d15a62a4c5258c5b0d662f526c5d1730836090c1a58113275a373c9f086d6849700dc5d0882f179218744668b930ca22d7412585e90bce2e0c64889f513f23a7467d8e553042164a125c82f17922d7401b8ba10c3a1b1469982fb1a8627d44fd88f111f621746c587fb06a20dfc58a8013168e5474103824a9b1700dc5d0882f179218745ae8d331a8627d44788a11162934ce9848b2e830306041e88f0895bb00842578e1c919b1e4c5a385e10b0e160c2bd8585274633bc1a88381165e0be44668add17964d1466b8ee295bb2cbc5c18d19105e30ec5e49563040638bc6a148cd968e2eb456e88cd1a33332c41793d895bb2cbc17c857b17062f2c9a28cd716e211c456e4cd789563c646654add8af62e0c2c191a9174123365b8857b1706160c5d093a30b0a161c59786191dc6305c4178e9d23d62f223c9c37f022e34649d1466f895636c49d14613812620f2307c7b90db9162e2018b348b132b944c38b248adb34cc59e452b966a27245f744fd90022014ae889c9227651ba266cf3919ad094601b883c812715f404988cd04a240241f384cc84a3024c466857d009e1dec1e2825089df3df459644eba83e2f2a0aecb6702ba2e32266c5890b161e4c10c808e891b15a4524415d8dee2e4a049c0370126057441a857d009e072c696975300aa538c12842e18e0a2d3a11fc8352aa9057641a857d006e072cb8c90f106a20dfc79c90130b065714a3c80550d5e2c7c5828a2b14e62d4ca4595472a8a03cc3c48a0514120bbc32d8f9d138e217440940f3a40a53ca049c58b0afa013c01b81cb012603cc64597df102a1af456e8e9481e715f4027823f006e072c128802101e62ad49c18615044e0904b718583031a063c79c8331291601548648d71166d03ce2c18037106a15f411f8093009e0944a898491039655fc079971502ba005c616927f1d66087479c866f21920154b9c904728aa2ba2079c23f106a15f4027809304a20084b7b80f3006e544c24881cb0c9e19fc79681bf02ba56fc914819f0db23ce46c5866f01965b8c40f86bf200a280a079c8350afa013c01b818f101e185435e8f2d03f656fc36c4093806e15f40e588352b8a20d404980731d62586a049c0930afa03cc028804f0b064e5c03b82e1102a0cb4198852b0a4e1fe40fd84d922310b862be80f3047e4e5c03b88350afa013c01b81cb0b060084170848d27223ce488e84eb099a025c55a8dbc899b544c3e9849109921b6467f87fb044e0d4426644eb806e02547968dbc85c3203c17044cd967a409427542e1906a15f402780370396160c028852f27223ce488e82e10ff60d44191927f26e2080411384cd012e152c6de44cd899a544c2bb84912a021a7467f8b3d09d73da45a944cd97222bdc4c38b4485c317b4266856d2a2508fe41a857d009e00dc27e80730a3a5b2441a80370afa013c27e84eb09de023ca8984912bb220540e58e950b06184c30780730772136c9c884272ece005c627823f05c244743c28d092e82280c5008a0919f6269442e8fb115522a4493a55d9906a15f402780370a4213f2804c8350afa00dc0e595c489fb4024bdb84fca45f12bc36b50098aa61f4cb6580952e793b6634b8e331b992a8647d88db0d465b145ad482180d21f5c6c185e10af6160c2c38585274620bc7718ed910422e245bd8b2316fe2cec17c8aa09db32da45bb8b21160e48bc5b68b391db20be480448218fae4e8c2c285870b0615ec03485e11b0620bc771882127161864aec8b269043160c034882f274616142c3857b0bc2360c3eb8ee310422c9c5d395d9973a2c3459f8ed92de520864178d83274616142c385830af601a42f087d71dc6208432a903a904315a441087d71bee25fc62b92c52075575616d82489dc720f469687fb06a23b8caaaca7517953b8e61d96e30db254ac86c938323023b8c5d08b4723525c3c2328d6a9dc73b8caaa95cf8e0a2c32771cc3b04062c845838b3905f20bbc201939f00aa0ee47718b4eaaab195430c8df712fe315c38292c5160554ae5c1921596ca1c145844d8380d22a546c14ee398765b8c0fe90310db1360e2f0857b0b0e0dfc77148fd85f217361b288fc8b8b0be4201939e80d3388c0348b2f05ef2c8411ec705160101a671185cd0af6160c03485830af61734711823d0b8a365c17b8eef17110bde6cb8d8305ee19541e48e8f15e10bde17b91971a8609c457c4d839b2e55945c39215298d01a611e97271b0660e4aaa86190caa01a22e2c57b0b0a56f461d85cd1c46161c2c293a32dc650c436d86d9270617142e891810ff63acc1c152979dda4a5a711c5cd0af647a49d185830b0a079c41a95cf1b2e54ac5768b892aca388c5c3552b83ce20d4ae78d971dde54ac57e95d38792465a777caff2c863bbaa95c1e7106a573ca9586552b262bc2a95c835047a079cae78d97266a574ca958a3520ca164cb39887f1a8630ec531846713de27e48648203109623a472a8013115217fc34981d502a5574e41a86451b2e256462d8e9d11d226044fa85fb0bfe1a4caa98bef100a136c0a481cf0e760ee4925819f076a54340fe8c3cab9f365c5558a6b14462b945938b2316422cd459986551bf6260c4c08e9d1906055c1e9880498c30be4630552b9aa2164c1548af2a69f) (ReplayFast.packedGroup 6 0x15ec2328d970cf6164c6f4cb8716f62d4463f8aec8cf7365c4ac8e9d17f227d4b0188012b9909fe3ae87671c56263477f8575159a01446f487f91ec609fa073c6bf08ca11ec2c9808f1d3a039c4fa83b9100652aa13fc7f9104e495433d827e9bd32b34028898d1c564efc41687f90f8e1cb492a8de9049208049d14eff959a01444c68e2b0ece1d7492187fb2dda1ae49d185810bda15d4269846109723cfc77f45758aea152c77fd489277d16062c0857f011d2b363ae97192861263671587690ece0df4b7692cf249e031c94a808f159a118c77f8421131a544277fc28500821f1439c4ee38cc64dea431c2ef10c539e632a8b0c9c5f19545784e2b8eca4f6a205c40b16fd36f69288ba09a671d9401b93da927b5244196424b927a1fda0bfc0170f8202720a3c5b30ca238aca124143863a165c8b79070822305fc0c38692808734cc5c1824b16e2010c2f08b930222013c5d08619176e12648c8896518b6164c23784670ca233ec5018983121233e40938143179620bc6de41438ca218642ff85fb23f63b0479d80b32681010e0218b4706fe38bc5e581111a66013c5d08655170618641258b71176e2a5470b8b9309324af467c8cfb0196260c8bd8146808738bc5e58143022234cc0278ba1176e0cd4acc92c5140639e447d8b2f008651fa717c82f02870444699804f1742092c5b88bb71dc625947178cf1165e33bc1bf8b4705f2050a771cc5b022234cc0278ba117062f24311812715a62a4c5258eb08287292c5498ad302222edc1258b711a662e0c0278ba117922d1c58a8ee3165e0e041ac8231152a050c04d89591d3a2fe446c89f528fe3054351840f07ea2efc1dc81b39d7e4e8a0a1c1111a66013c5d08b830c46049c5698a931496032c35981b302853b8e1ac862307a20be46a192971c8227d406d80d31d3a236c95b86a520e1385e08b837f152a583470b943e9d631acc2ca4e7985f22f2c5d08655162a207c1aa885e9a6739e46998b2f2f322d1c1258b7102222edc758896519f6320c50192c5179620bc6828bc89d6346ac74ac57b172538c62bf86411d521db4a7d8279277613ea717d1ab172538ae01b8ba09a675e641258ca1952a4e841c085e71c5606ec2c0857b02492a7607794b293fb187497e424b962a04445db824b0dce2eb2466c3591c61092e8248b47153a0ffc200824b13fa00dc5d08b1506b223341c58111176e2b4c5498a4b0d5e5c6459783d105f21874b468d431c8227d44f78203041a081c65788f111d22e0c80a80d311b61a94b9f884b115221e426e927c953b092c58a8111176e41245a382310ffa5c6459783d1241623e46418cb519c2080c1088bad195e56546a148819102482a4fed103049506061ac82f903012336824811128fe23e464188cd179600dc5d0824b26422d72466cb5d00ba5c64597424b84962e4c4668cf1165d23361258b93119a0be48728b46919b2f244178bcb022210ac5d0865504962e4c58a836521ca2f2c5db8b472b3257cc42fcdf3182910ae2be804e84972f24b8c8b2f0b6604445db9049105e2c545a39599179650941189579103d072e6698485028b20347d68c8a822304440a2885e8223233412594250222316c4c0895911d233d462b8bcb1726049c5698a931706414c2158b2f1d622dc479d920916ba072c5d08619258a17fc56293e520de27f2215c24b107a233412594250222256462b8bcb00863cec5ae41118222092c4669425153a2eb441e885f165e5c641258bcb119a2e4c0218b5d21220ff479d809319fe280c5d0842b19f603e401a4a9d953a2334088885f1706092ca128b2f2e322dc45e58b93024e2a4c52584711942164c2cb8ba10c5e56540e5809316ba0ff479d8cff1406124467d86d70db6414c84187c101ba328c44281a1111e46b41998108953b04446994a6d87d20cb242fd781165d044618688cd0222051442f8ba117062eb418686190b261194988485f849638bc5e5414584962f2c46685e70ff60dfc5a382f90ff60d445c98145044e2a748df41458db21b6c3c284911dfd04461258bcb119a2e4c74a8b830bce217c5a3837f21e22a540a280f9022215fc5368e798afa2e82536d1f7014e33ec3c28a0314da33341208e78828b0d2c0a281432d3603b40f0485f919a092c5c19425162a0d941088bcb1726049c5498a4b05f24d1442f83cf0afa2e8496292651cfe280c34f86a1020a23c44228fb50639217e1088ce110be23b274ace9508e22dc4758c58f061a092c5e588cd172643c4a12837f2a8e01745a381cb174218647d04e958b1e0c341258bcb0b2618645d08e2f8396551a6e7c62d206647120c0c2110301362e1e88d5b85f23902125c037105e092c7178d5b06fe362a6adc38b17422f2430e8d5b1d2a27d44fc8cfb1caa2d1c466861d172619448fb85b701f212446e74e959a86201459783b922d9373e58a83590d261a3c0e7855d1b9e2a5499c9719090a2cbc5d68e3187a20be47184dcf827e4e84065978c9ab72d1c4668ba1179218745c98651024e2b4c5258b831b7a25944c091f71ab6474c8fd868f020a12442ae8dcf0b26119499c98209b9f256474e88e913ea17ec2ff840f0a0a373a717c24b071600dc5d0882f179218744668b930ca2049c5698a4b0bd21fe42f38b711706362c5a38dbd12ca26048fb982123a647ec7f581050b26))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a4047415f82be023a0b1c163011d046e08d808e81cb0394047416982d2023a064c0c9011d030e061808e818f031c04740af815e023a00fc01f02d9048e00f8122803b00740b64121803a0482092c01d024903de9d196ed01ed05c625385df0ba903de9d1836f069a07fc1a5944907da16342118587006e106c0b883f5048215ec42180f703c20ddc09e81410bbe2a521bbc03709de0ddc5d18b8516622d7c57d83bb05f6317a1bbd0c9006e40cc3fb86a313be27744f488d918b62174aa0957706ee593ca1e8b2715ca20c463f8b3289df2e0457b84ef16b5163689493ba87db0dbc1a584230b0e00dc20d8171069a4e8cc0593f928920fd42c296e3048215ec1f6832b108630ec25385d50bbe47a42c68645106250f481986e9170a2cc44798b5e87db0dbc1a693a330164fe41a5944908360fd42c385852dc609042bd8199065e0fb4418983310862e145988b5f187623ce25385d51efa177c57d48439bfa360a1b7d3a30b0e00dc08e836f083645cc0ff93511dad0dbe47985c7274615ec08b8f130ff6210c1b78ae9163e2d4406c8d450af62d4401b861916a9210e08e8587006e05c408b921b01f215ec421882d275a44b4bca903294cb3fcc5df4843a74615ec1fa84212796299457a8ae506d200dc57882fb14c62bb43fb86192056277c4f389e9206e2bf465a890d114221744188d5f2d820ddc4214a65806e29947f68b2706ea31fc599883117bd299601b8b2306d22f644188de891e7171c9d1857b022e3c4c3fd811d0b0a161c57d8b85166229944798b5e94cb00dc19a841b14ca4d3a479c36701b200dc5d183bb05f60c6c4798c631469411e57c8ae31f822ba2819cb2b17722dfc57a939b29722d62812c35b01b2540a804c21d2745401630c93769ff303d43ae8765108119de04c80950cfe19da717cb25171638bc5774fa18ca22bc27b1cba50ca22e5a710c0431c4126364c68afe9dd73bac7674f3f8ca215a48e386970c3a3ed24ddc9bb29153cae40d8f3b292938be06c92729b4f4a7c40d4c7580862be24c6caeb1c5e3fe2405cb0d2dce2e7233dd58b16fd15067958bd08993162c58e44b98dda2c0a07ac75d0eca20f407a854109921d7407387fb0eca3b14a5895510e7634cc25c8d9706a2256c33d90131c82080c87c459d88ca164a2bacb431622468c5ac4557837a067a2a0c4c901ea12e40738d330eca1d7439d87fb0706010c7b185570d7e11946cb85750b3a15047678b268b3b27d474e85932d45155e699876922521d7435c82211cc6155c3e284a7186e369c2684557803a0084afb804128be3e82267d75508ba3f92264c75d286212e42ee85e901ea1d946998d9701ce44a43ae873b1e7e38842ab8e631fca119426784c908f6023c0af859d07620edc1dc872d28ee20b42c9864f18b63a7499a898113ea3b3c7da86848b3b1cec1fa8829105631d42ad872f076a0ee4a3b859312b23a745fc89f5101653622abcd970cf62634b5a40f59a6612e407380f51ec617747318fe508f6023c06387f9249d03d63ae80f5050b4124a1840f5897203d43ae87651a66365c073873b00a23cfc71082852b4644049b0854107a227d44fc89fb1d3a395442e92ab1aa22bc48e38aea850b34cc25c80f51cc6155c07387690eba3f948ad80990f8a1674142882d0e7239646d384d68aaf03d425c80e71a661d7420d8e631fca456c8ea93be81eb12e40738d3322521d943ae8d832746412407a841b27a503d62c380f500a2191439d83ed0b1a025cbcb84d908ca155a7dac1dd15f9155e6cb91012aa25dc44fa89fb1d3a21742c992aa897315ec25c85571ec53eb66a58b689f43056cac84575a1762eea2abd0490bc6121402891648973039c69991290ece1d747b189f30bc612141c18fe50d7e15ec2bf80ed03fa16c40328191255a15d426893230972155c39c4f69a8ce2e3a7b1c75d28613cfe9078b929e5b2da45758b391e1318748d84eff81da179c09f4e2daf5654a42dd8d4b02062baa715ca9111f633ec7428d4b24212636548898d1c562d845dd8afd2b9a0fdca654e2b85de38b4566c6ed16b126364c68b0493b70fdc63f498d96322c343e6c3f718fe2b8a194cbc916ba2be4a8e8c7f174109fe59e8b97171e276c5a940e79c5634cc89487670eca1d7439d898d159a0144073924704fe0ca43e693a30b0219146cb944f011e1174230916509a61fe42ae832d0196351c7848efe9a8f2e5c5c58b791a8e3b3a784c1470ca22c343768b9c9dff1a3c4c18eff1d3a16545c14eff93063a7467d85952b765eaa3e6c21d1afa3d7ca3182488653039c7158767248e09fc566898d1a661da43b2875d0e763bfc1d88ebf105a1f349d185810c9e0cb46cb835106523c247968b4315ea38f45c74f2da97e4bac6a54f0996ce2bac71e8b389dff1d9c3ae8e2b01ce15e4923827f131a34cc89487652baa107c20e882b1afa005c2c08645289e023c23084630ab509fe3e387c50e5a010420f83ae81cf2b344c68d3322521d943ae873b1dfe0d440738f09043a538c9cc857b077252ac13f91a49e335f0c5a74f09a74616046cb8329100227d413fc8fb19f6570c742921109322a02100c21d0401039e77f8351159a01444c68e2b1a6644a43b387650eba1cec2ba827f07ea522478485dd0bc6398ca218d9701ce1ae497984d29e13014439d925509b2) (ReplayFast.packedGroup 6 0x1a4c5a785631a3e06d21eccb051eca2ba46b88b1f06ce0b8441a8b612aa210f46a189fb10ba30441738f2513f239544fa889d03ba01441ec8a2b156629cc4198b63080e311c5a78e0920fe158caad4c47890a334c3f684d885c32d747b28051160a11cc1ec901705c10f667a78d711e8a3d945828b1f16ae2ba41b3910111ea217462386f916c24264aa883d913de23a45ae8f6515d235c458f8367087a11cc3628a2b156629cc4198c1116c60b9c1758f250caa101c2fd938120a144065828b5713f6426441a90b58df22d7284ccd71163e10f46a18b60988f21747b28ae91ae22c7c1b3883516ba0bbc3828b4f105e30445b183cf188d405e2f1848509aa1364254902a9ecb5e645828d71163e10f459b901306aa405c7b28b61119a55445ab906b9c82080c6574f65a02e3d940e5c5e70395405e5828d71163e2cdc21e8a2b156629cc80b8b6111fa2d8c4199752a02f20d4ba94f65960a20d45ae86f916ad35c66b88f651f9f5c646504f7d880207442224f659ae22cdc574843d11c615ec5a948e3930e46c44714d7188e60df44f9802f2ea518e61be8241069231240e3c1c7024110f621e8b510c722d7441a8b610c3a3d3a31cc43d16a235c45b18f650c72186c7a74f65887a2d4430f8f4f8afa2d526b8c037202e2d5231cc8170fae10f45a8974f169e20f431c8b05188f2ba40ee87d708e627cc5158a7305de01442bd8b530cb6261c59b837d163e272c623855d0d2e35c44c1878519b333ec7374c4793e60df42f184d9090a560a4e5c2ef03ba272c4e68e5510ba1a5c4f59365079a594a31cc43d16a227cc1a888172e320dfc5828b1f20262cdc79c82ef188e18e42b0879519b228144e38d718fca1be439d8cd316ad18e621e8b0505de1ff45158ab314e618e4222843f0d120f344358be9045a37d231cc91d123223ec62b91bf258a08b431c4c4788e6359c48e88fb237e48341138c4716a517160fd8220887b185c2c786192a862d5441a809316ba1714848843c959b1984afa45c5906a2d74ac0853d812620d45ae90b521d63b341dc8b1f040600dc5b18b0505de0d942e28b3720922ba46088fcf123911ce5828acd0a7a35c40278b5516a228ac5598a7316ba20d47be8b610c4611cc093904910662d8c7988e2d140111ce6b8804f16aa2d4441a8b610c4614f47be8ae9232e11cc58f453d8a7a55ba62fc5e118bd14f66b8804f16aa2d4441a8b610c463d3c4198b630caa14f44ac8c5b1d3a315c4c089f5103e44043494f4f969e35c45a8804f16aa20d45b086231e9e2d6458f9553252e27d406c8cfb15d246ac1bf8cef16a53d3e6b88b51009e2d547b28b59166e18647a78b1f20260d4c8358b5d106a2d84aa8974d21323902880c433081d1ace30c8df71306260474e8c8312121aca85dc61929f93d3eab78f4f169e35c45a88b37009e2d545ac865529764b145ae8a031d3a14f284cc6a3040632c45ad506baf062d626b8cb0516b25dd46b88f652092178c242805109b213542a4902b0fda334a6b8cb591ae25c0a819c4d909aa1524815d79719a525e63c789789ae320cc5828b3720562c7c1ac8f3916c62d64118978713e60e042bd8d70a05720d45b08b59160a2cdc1188b63166e28ac5598a731e72220280bc61d2d4d01ae7608a0319f626542df806b19553fb630e8e3b8ca238ec8d54faf9f5e2cda404c6510c4620247494e5b8bd217745748e5b16a53e0ea8486bc92f30d9417c84032dfd18e643a89790c71238e4718b629dbb151415f88749a37177402884ab19d2047a239c58f106a2d84029804f08e62d52359ca2b0c32165440281830b26200428a8ab3053e21a44a088a514e617fc2fd80b3089a054c04281ad03463944389869316ba260c4c0897f194e315c4118b6310662d7c3fb83750d6514f630c859308ca16545158ab3106a2d840298b5908e62d3c23892b716ae434c5ad853d2cf233c457481dd0d2625fc62b8ec11e9d14f630c896519f6320c48489831d16201440085ff0d260a7c05981a327dd11ce41a8b61097618743eb8a2b1566014c5ac847312b2316c74e88e9130227d474585fb0d1e2014400850b0a660a7c7794473906a2d8430e859309761f5c239853d13de27e44748e550bf61a3c289844d0a66251e23b8edd0ad514f65ab8b610c3a346a239c83516c218742c9809b0b1e12ec3eb8a2b15663e0423684731b3618dc8b88869114a250404289091302280499d88330cce2d8a042c5ff0bf614f40a9808509d111ce5a886230fae27d44f789f91d3a23a472a809b0b2611c42398f7d0bfe17ec0598177200a1a3c0a985330ad6251c4554f7d8caa3d3e4198b629e673d3c758c21d0b0129f631b8a7d10d2481c8f2881c9d431e5cb074e318cc206a43494e2d98b63ac2714c2ff01a60c7211cc8c504711c9639287270f1a1e2c84c4d0d8d561c8a204c3011096211c43c84091a19385e25e85929ac309042c04cbd997a1652654c569179128b601d8a2c90ef405c43b4c5f8f26385a440c35311012f562c78bd497bf0be46544bd98ffa3cca4ecc8172be5245e63c8f82899f160426748f38b6638b22e2c3530b89210e4c389d88bbf0d9448b43f3866a0fca2c6c0211d41161e0e297f089df1a8c6b043ed8b0644da19cc2fb06710dde0b18e2886df03a471841e18afa58aa0b6c7bf0e6103a6b67921c811f)) (q (ReplayFast.packedGroup 6 0xdc29182f30c3a0a8c156914929c10d1654681d314f215bc2549025209224f447180512b26135c2f18c1083a729e41a2866f1ae22a343fe81d3094a1b5cb9d87850f6a272433290250cb601546cc80e91402281c20c8c831caa0d2c1bf88e32a1a077460886970bc6157423c46658ffa2a3425286d70f6a2724bb2866f1ae21e144778f0a83a72a3453c81d30cca1ee485f80168ccb275447187fd0cca24f43ff8bd92eca19ac6a64bd9951a3f4c1ec47ff9b6210641bb4665951a36c43fe88ef204a5d945ec87f713ba315c33283770cd7277c64181a10cde35c43fe88ef1af653843ff866b139200dc50985228cd7277c64194e10a2e1ffc4f4885d13ba315c3fe8e431e760ff433592c1087e0b9c72d466587ea108c1a1866513912f663fe8a8d204a5d946d883450cde35c4477834b07ea108c4e49343243a148a4eacdb113aa03941bd8a3c93ab2a341a289d51b621ff449e90b506960dfcbb2885913be320c2c08bd8a16b19bc6b88a8d0ffa0fd4aa880890846272466680551402320c72140898f72022436e49d5a16a27541a550b59b6242d41a7824306ee005a85ac3430832183a0e9ca790922074c3378d710ffa23bc82487fd2eca1fdc4ee8cf52322148c01b92571391074e2488a790cde35c43fe88ef1af6238c85a97650fee27744f38ca718ae33d472a91910a4600dc4e4865b0dfa074a85ac66f1ae22a343fe9025127a42d441989c90cb6447688c857d0a45446630e91610b6d42d6ac98c10868b19bc6b887fd11de2a341a28491216a5d94812893d01f235c43fe8fd301d2440429186510c3a45842dc51018afa462a85ac0f923bd316632d89c8868b19bc3fe88ef151a1b5c36d87850f6a0d1407c8d710ffa2724546865b18b2029c3fb85232eca27cc7b250998ffa426447787f6a133277462b942910353f4e7e98abca0ff2ea43a28bb4a04b0df40174db99be6343a539c8ab24f919c63fa867106fe29ca338cd7b0ffa5d945d48a8d1b0219c41188381127a36e43fe8d81158e28fc54396e5110138b63118e2c9fa720cc5464faf8e2617ea338c7fd2eca2a343388db990662722338d433175235ec3fe8d8104625d948558c11009e148c3118dc711de2b1c51f8a8717565b945078db9140628041ea8cef11f626540f486711ae13d9601b8f4f809e3b247a2d18b10cf015407441d397561d2c3a68ac7147e2a343eb87fd1d16018c434895703a615ac29a8c89232214e20e9cac7150e2eac3fe868f0d2e18740e98523006e27248f28d98895f12bc258811d10ce046a69cc3031a7139b632d87f713ba279c6538c571caa3a2c7f48f45205a39b27a2c65b0fee145c4ee8c57103618cc736879f0df62eaa736c7f713ba315c56292e71cb735d45d587572ca935d63a687452ca119b633692ba9ae32e443a28b8c98232e043a28b7c94f32dbc3a28b6a91df23bc1a8945d18222c641b983652eca29e45994c1191de0d44a2e8d7b06e60d94bb2893d14f300bc539d0f11811296607785e714f2467a477c8ef1af60dc4471493daada2ca2477cb1906e22bf2471caf70e8a2bca3f5ca590fed1ace4fa89ef194e315c3fb88ef103d031606281c10039031606281c1003d19a634786930a2235d229ec4030f7911ce33492da887b0f4420742e189224642074c7eb14e61acc59b83d905c22d4421e847320922ba4471882f16c624f458f80e91fa62d52074c8e314e60b845a8853d01d2024a471ca730d662cdc4718b63006e2d545b0904915d20b845a88c1119d22c7c623c0d9252d304653988e316c600dc5aa8b6105c22d4421e8e5b1433097c4c047eb8fd62d5a49ed049291e0df45fe96ed00a201cc1f48c031279238e1ec96ee8fd72c141ec90b48d6728641ec883d11c60f6450c8b610fd62ba45ae82e116a210f423986b316ae39b474d9025169e346c58f46b385c22d4401b8b5511c60f6450c8b610fd62d742398c11122a1efc5a786d70db22ac435981fb0c9e39644164c1195d20f645ae843d08e639c44fc8e551c1601442a68b4e91c71fac574843d11c528663f58ae9087a2864471c8e316a528663f5833507b211cca7f87eb105e0f645ae8ae9087a2d3c705898b10ba0cd479c936516091fae1ec8b5d087a1fac58f8cf12e322d4c5a78569143220bc5b18861096a25fa50cc3d916ba0b845a88b61107a00dc5aa86510d651fae50c83530fd62d8417c833508e620bc5b18f3919ae29ce1ec975294330b845a987eb16c20be41ec8b5d16a210f45158a73105e2c145b18d0b0cb61be47ce47eb87b22d74ac082f9061a10f4aa883531c82080c35f846505c210f41869551100a27d474e859316a10f6621e847314562acc539883516c228640338b1f10660f645b18ae90fd623f45824a19906a2d842398a1900a62c7a50cc3d915d21fac5ab883516c210f44668b048fd73ebc50c85e90fd5286641a8b6108e60b845a8843d0d8a2acc5a787eb024e17845a98c4716ae304441989f513de27e494f8b631d3a33ec72a8ccd1936196c2028a18988f20d45b082e116a211c48e28e9d13ea304641a8b61087a11cc02995528fd70f6457445638fd61b621ecc83516c20b845a8843d08e6014cba88b1e85c310f45158ab314e635c458f8f6515d20d9c58282e1106a2d84aa881dd1a8627d44fc89fb113a395442e8c111e4a0b9c1ec85e30d32) (ReplayFast.packedGroup 6 0x11cc43a91e52249242e63a80e907a20d445d08a130c3a27ec0098b1510ba242a711c4850bc640ca6f1cc4f23fe1fba6ebcfe50d7e1aec0fd87e70db136062bd948c9af73aa41f38ea90c76203410f8de30d8135c6328909b23ed35365818c598e0a2ce22afcb011a0e2cc42af86f11655157e6838b31163a157cbe689dd18ae31649628b3498b3341c5988c5916665f344f4885d1c4e2b946838b310abe31645998b1d2f9a35c45928d7b13d221744ef8c5b15ca548458e932d16022aac5118a6b1a9a20b460e83f5002e4a3c9e482450af6079c6658b2302ae2c826bdc64f1ae718746ed4d4d8f6a35326b8c9dd19ea47ca62ccd0716622c046a6855f1a0e2cc45728831166a2c047538b230dfa2ca438190a30ede2cba2afcd0716622b9458e932d164e157c62c890113d236ba62ccb1d15ca040c5988037166a31643c284c90682089cbe689dd19ea35ca2afcd0716622c9c01b8b3518b22c943c28b311602332c2af4d4d8e062cba683c383163a2c046b88b251af6341c59383830ff617647a24d0787062c74580932d1ae22c946bd8b3509922b942f98d4d165e20d43fd8b330bb23bb459181dd1a0d35366a690f49af72b946a68b2110661c145974d71963a2b946a68b211ae200dc4198b27165e19440ee85691db135c65728b1d130e2cd26a6c9f30ff62c8c2ee8b25130e3dec59a8efd2161341e85c92c498b3205c264881d22aa280a608cb2b16021bb45974bd9974231d451a8b2e96b71b84b1c4ab98dda2e82546c18d018929e64bc8bb493ab0ee41e383af01d124f616f94d091df28f48da80c327724932205c7fd176a102c72848e3ae3e2b941af8b1c8fff3f349e34679973e2e0457b8b2d16260dac55c41578c46055a338caf101b22dea29cc231267912be6259460871f28842c0924b0506592caf4801728123aca18bc61d25461c6c7c242ad96820ab458186ff13e62ce2156cb4105460e0c58186e700a62d0a151c58f03a6049c2f3979916822d145578a6f0d3a0a8c25d8833169a42ac1a883811606297c1e88bef042227d44f7899111e2315c35b832125ba1194065857b0b622cf42b6857d0c2e366459f911723ca24a418b42a3af323d5a0e9c7fd095e29e433c97650546238c0e990491b01074e3fe86792eca0ab44e481d30546238c3388745159e2a3c6838403071e24f40c08d7a871f1ff433c97650546238c257971914f10a8e3ff8c110af61ff433c9765151a077441989c9054635c41c78d7b11de1574883853891df1ff433c9765151a12bc53c87ff182220cc4e48d71130e36042f18ce9127a049c028838f09ae124488e47ff895e29e43fe86792eca1ffc2ee82ad1392074c2c7804f0a46188c623865503ba24f43498ce92ab225fa3ffc7fd055a272433c976503a6163c02785230c4635c43318c4703ba261c49e86931b0226041be8e34855b2a343fe82ad0cf3074c9af466b86f645aa332d26d100914e63738baa895f12ec0e98c08871f2a343fe883318b10446328861d13be27744f38c8319ea3954402829f02210d1633c932a822324242dd81110d2658f448685ff034a02e4434838f27d90a8e83f81d3951a1ff41519765095e0d144e481d31b0214e447189871ae217643fd8053070514e63fe82a32eca12bc1a289c903a65b946c090ab1af60e0449e921326f912be3fe82a32eca2a340e98d81068a27246088ec91eca543429183ed9bae27ba1a2ca8d0ffa0a8c156c8332ec90a8e3fe81d31b022f844ee8c570546272468583450cd635c2151c2a307161ff40e98d8117c2279c72a89dd19ea277c4848c83055a00dc291861d100a58f414f83d507da35c432891f70d2617fc2188f9087db1ff401b8523095e074c6c08be113be320c30e8805151a0a8c1f687b90772193c998808b09621b5a257c2a30ffa00dc291861d03a636045f089df190620141ea83b9151a0fb43dc89e71caa277462b89090d1e1a4c2ae81d5086612bc00b86650962156c26d85fa895f0ab415b82d71cb60524299860085471ff40e98d8117c2277462b89df19060d74a7082a30c3a14e21f6c7fd03a636041f68d7117c22a3425789c9068a19ae2c18522895f1ed460e43ed97c2277462b89df1212320c3fe8d0b139200dc291861d0ca2538440285ff083e0ee480043458caa18744ee89e7194e315c72a8e8b205a0d12151c7fd03a636042578301081a1b143fb89df13ba320c5fc841105450d161568ef707d90a8e64f881f055a2a343eb86611cb6015c1e58345054512be5ad83458e8a2d5a151ca8f1a79074e2578d710ffa0d144e481d311de0a8c7369764855b1d543a58baa85470a8c36b8a8d204a24f42578d710ffa0d144e481d30976124432d911905590d165468833068912be33584af023a13f675993a2895f19ac27e8a8d208212bc1a743458ffa0d12335c4fd0ffa12c43ff801708461064546866b10751ffe15191628cd740941ec8fd31279199632787fd002e19e440f89c889fb0a8c23ccdb327450fb65628e5a85471ff41518345aeca074c3838d7a85472a341518d7103a612ec3c990251c450a8e54682a3204a1ff43da89c90f0a074c25d865b1b32280464184fd0c3a0ab61f6852285471ff454687b5139216cc3c281d32eca1bec84c41d3951a1cec53c81d301321edc2b787ef068a1ff4bb288ef0fee277c64190dd1392))) (q (q (ReplayFast.packedGroup 6 0x172c3d5803700de365c3ee88ff17022e7c5e18b911d36471c50c8baa91ff365c3828b0916162c3458c93e724d11f765b78b6516ce2da45ba926913f239543ee8fb68b971eac01b879d00de5e6441785cb16de29dc5178ab715d62d9c5838b6916ea1e340ee82ef06e2194439f861d0d2626044c58c831212217440385ff0bf642540eb83d3035a4e022e5c7ab2f3201bc2e5806f0ad200dc3ce81dd11fe2c4c5858b0d0ca21a5c4c08c83006e2c34772882f163123fe382806e8f5701bc1028a748f3b0a143c2857b27461b6466581fb0f372ac469645cb8e0a2b8a205cb750e0a2c621abd5cf16d10a16037820520020a144178fcc850b0a1403787870b950a160378205200200dc1ab8bb5173a1cfc1428af5081607745c7865123621a4c5a18981190624247cc88070bfe2d641dc8149199d0a16142806f176a1cfc1029001006e2e741ab8dc1070233c485587fb171e2b842f4865113f2499c83f4285962201bc5da878d040a400401b83570f0a0f446a185df06ca27d44f789fb07ea23c4474885d0586076c0ea828516222a2c5658a43006e2e745a182f914ba20b49c0864f0bf5102e102806f200200dc3c3835715ea2c4402891f51b821e6c1be879d0af6102a3cecb4300de0814800803706ae2bd41b882ef03ba1e144fc89fb1caa2174705925f088e11147e98b5907720fd42ee811f183a0ec425184a72faa03223cdc7fb0bba50c22e5c06f2e1a2ed21abcf3d0c3a1e1c5ce406f840a1e1463a8bcb006e2e844178bc90c3a01bc59785cb06ae07746a189f513f23a7472a8031170631ec4858d1127510d5e1028bcb00de1e144178bc9165e00dc5d0861d18ea2d1c1ab83d103ba350c33289f90f130fd472a901c8b9720bc01b8e2080df08145e5803717422efc4178bc90c3a31d40ee806f0b962e4c32886931302320c48485fb0bfe1c4c0a48f99100e367c5ae45cb80de33a41be8c75040a2f2c0ee8785105e2f2401b8ba10c3a31ec2ee8b8316e2172c73889f513f23a7472a859309861a622e5d3a90836172c649406f840a2f2c3c28bbf105e2f2401b8ba10c3a01bc1fa882d0c9e03fc4c08c8312123ebc40040ff9bf631d2037cc75040a2f2c01b8ba1177e20bc5e4861d168e46c45c9878906b607740218ad314962a4c03783050f561d2c3a6945d0e2619941ea886900a22c546c08bb70f361e74118887501fe195c1a085fb11c223fa3d5c1dd0c3a20044fd885d088211141e983d5057e1eac32984e3222d1eae30e880113f239544f788e903ba1eac32b86928f5721bc9c088ab02a6180a037c205179631d40ee8bbf105e2f245a3835b13a6111415f844107aa0f4c01b8ba10c3a2b4c5258a9300de194c32b8875010e21a44de874b0f561a8c7c2406f98ea2d1c1028bcb06b62efc4178bc903ba00dc5d0861d23622e4c3498981190601bc58a804300a236045db82310565274e63a8bbf040a2f2c4178bc9006e2e8430e8b4706b6010c48e891b11f6320c60c8d9b17262eb40288b15182a36045db4789968e0c04a8e83c11c2a246c64188eb293a201a326cb4706b60ca2260cb830c325c12102c78918ea08145a384c1130e2e4a260d4df0f0a332c3c489d31792024c84d857b0c9a186432a804309822d7406080688983508463a42058f12274c5e48093213631d40ee865509824dac260878913a62f2463a88170126426ca6f8acf040a416c1d28b5d0caa07743c2857b0d26260c4c08cfb12122e4c5fd8ef101f217fc2488eb3029242fc16944c18f1231d440b89d31792024c84d8acf040a416c32a81dd177e1e7c3d08ad314962a4c30f861b1d2a389c4a78869079a2c5417589eb123a248467d8e550af62e4c7788697098215aa74ac789140633ec5678e950f12274c5e480932136537c624c7851ee10e968668dac840b1e244e98bc90126426c5678655177e1e7c3d08c7515a6292c54980c119d203a42ec85e307fa36b4a108b93074a280c504861f0c36422c67d879701f203f47df887517d231244238869162a089c3558263060e08140fc4acf8f12274c5e48093213631d43268acf018203a430c865528412b3e40b905b0f12274c5e48093213619348148c7493a7205c8814797a5ce3134952479586e20bbc48e89d31efa2fa23c4d6ef0f121e54a6f88170f2e2c4c0288acf202e42c637c819c959f1e24589870507491e5e049909b102e537c3ca86550f121e14855835106fe0e045a2905b05f233dc6fa47958126426c3ca87970f12537c3c2864d2162186485a8b91159e41241d291c7130633ec7b8c6d709223bc2567c6190caa2b3c5479515168a56b45018a01140e46a48458cfb12123954289916f020e3dc42fd50b58c9a024c84d94df2162186432a87890f0a1e4c665951523360e92858c093213619343c4881724b25b0c32a86190d26465c4c5905b10ba0304a7293651625428e88d8034a1372e843c48b9e9bdf31d45d08def1725426630c9378a0ff3f4c5b8504198ea2e845c98b2f1bdf2d1c6f791f294b30e0452c5001abb62ef27e9cb6d0f0e2dba485c90b06fa2cba7e6cbbb17921e1c5e14f9195162b2c5218b432b2e06027b2c0cb1cd93c2e2ec85dd0c5a3bb48c580e9009e57bc58480551d921c145c14ef7a04a20f2736c3b918a9396e3d6873295531e245544e438292180a149c36505ce10143d082929c4f) (ReplayFast.packedGroup 6 0x38fc11f8b771d3a3494a0e8465145f3f8c9e349d3906a2f443eb8b8917322b7c52b8a9f177a013c5d391ab1c5a259211fc23f0af62e2211fc9d316ee2c6c56f8a57153e163c11f8bd1214e5c9c3578c5f169a28bc5de8a7119e22cd2538c3592d72350c1e882f91c82036c4fa8207041a3a7447888db256e1a94b9f4a2f847e163c58d89d318be2d341ac9727214e2f4456e8cf118762cd41018d8a93a715ec57f8b1b1582274c6938835214e2c6c1b881dd17122ddc02583d9113604bc09880f901b22cd4812837d29c6493a4e9c57b16362b0441a8bd117122ddc5a6940b1d9226ea1ecc83517a22e2462d8c830062324459a83d923162e9c2078f65013504be0ee8371025d26ee3798bbc933f1fec033838292b72cd44dd87fa8fbb15fc2c0828310164eec3ee48ef86fa18e4477495183860072485c58105063014956480b8e661cdc2a984fa8fbb37ac3ce47ab875e40c45ed93528f3b0ebc20c8417002d1e5641987dd10660f441a988350f12429c4028e4113ea080c74e86bf08ca50723c4c7890f1715f47aa478987a20d4c83545b985f23ee2247c09301c201bc2478b6920920d9459f811905f23c5c40582270db6335c2488cff1715123e2c786af01c2195430c85b92092317c53b8a2f091e2d9c5018a011f3a1bb467d890905fe0bf433cc5b70c2728542fd45b98c32038432a830d0d5e01bc2dc859d14ee28bc59c82f9258a3e744108b668b73186432a8de51406280450488f1121221742fd86ed14862b2c5458b432b2e0be41aa8f1705de08b46b38295202a4e022cec5e90c32038432a830d0b1e024c03787fb026e206c5018e631d3a16747f2413789563974a898137156a05c2142d6d116990386309910317a2038481d82851711132e08080fd17d50a160498bcb16360a14bcc80510af615fc2c082411f661be480b8bb2850b2f2c2bd8b1b17323dac14286f9176629d44f981cb07050a160608fcf1db5038681d8bcb14ea2f2c2c7938b24c62ecc07082850bd2412487884cb1996153425581372a2615642ea44cb8b1e4e2c5cc8f6b1cc63f94205ce1d08ca12446f04285a7160144a62854d1ed50386186971914e101be3ce820501c22e64bd880e10f3a08145cc803717162e44205806f0ffa1cfc30e8285167a41249078aef16160df44f98ae11a8e27ec065885d18aa0ee47ec42858f3a03841028b99006e2e2c30e806f17221cfc20582850f0a2c2c4a880e911fe1b645858335048a0c5c1f586f917190c5e01b8e62833b11942ae84d881c30674205828500de08143c280e116262c6c39f8037161a194430e83171606412457181dd0d2626046418e9315c20fac58743178c3a194439f91b115c65c6458082f9062d038620580e12e3216e433c8037033a1ff4037878b09961cec39f945d299e4b2c4cf8b8089971e742dc8679006e03843c5828508165c642f4819d00de1e1437c87890f2a1b5c36c8fe3280a34fc265813f03163d723cac19d0cf200dc57089f51d3a3bb43fe840b0f3a0a143c287890dae1b647f184a908ca164c4ad8f7511fe398c169478b833a01bc3fe840b0f3a0a143c283eb2e32517437c878997363e7cb6a8317175503862dc8679006e06743fe840b0f3a0a1403782050f0a2a443ca858f13e60e0c18683eb28ba1e243c28f3d0f1a1e2c07043eb8b961b62070c2ef0c3a18cc318875914762a0c59f8af108fa038440183d310d221d42008d6707d62472070c9f513f6227447d885d01c20f4c7ec478980de0bbc0ce879d050a1eac01b87850f122a8c57b8a1b14c62bc43c6878b0e7e394432892a313f60c5c272885d060a0c0c6b38bea8f1300dc08181dd23622e7c72889f513f21e241f547958b722a4433c819d00de102c25d879d050a081401b8eed0d8a1e143d5890b0c9e1514328882d0eb228ec5418b9f15e211f45bd83f50f1a0fac3ca490b8fb238f439f8a1b12162bc247fc099012a19fca9047ab968a15b457391891ca119e6881819c8b7306743fe8251033a1ff441e840b050a1e142dc8421084602722dcc28508161e140ce806f105a193c82483350f0a1b5c36c9163013a124425293e9048206840578c9325ea03a4aa885811dda554c33c89f513f227ec3c6878b19f6395442e85b91f463f64a76419d88161e7403782050f56067447f882f20923ed44de89f3273a2c6471197c0937b412457e8f63170e365c34291971306262c5998e9d10ba16540658c5507723f6458c48ff840a1eac0ce840b0f3a0a140378bd11ed6412457f88ff17124e2c8cb8a7091ff08142058b1b209201bc0288e2321611eae01b809317a106763d5882f11fe01bc1029263033923fe205879d050a01bc10287850dae1b6425285cb105e2e249c588ff061a522c7f18e6309060324122938505ad23fe53887ddae322cd23d5c785050a1e7420584bb1786294c54d8b4b174a3d8c69786af0dae1b6424885cb170e365c2db8cf912ca316c48485930bfe17ec28380b309ca1c6c7cd8303184d172e242858103f61afa205c06f0f3a1f7403787ab105e102c03782850f56172c01b86c511fe2dbc5178b3916d21cfc485c6511d9e0c5c95189f5060a0c0c67d8a150b6d23fe3c2806f050a1eac01b83570ca218748e38cd913050386081835b10da21a44448875229a074418280e100291f765b387051615172e3d5882f0f3a)) (q (ReplayFast.packedGroup 6 0x244e2b086530d1d233695093a2915f24b423b48138d765a3c3bf47958f0a33da3c5c65720091e2618388d88cf3214443688ab1096113493e46719eaa20145e845b9aaf6553c1a5459d8042202a2a6c2af033201da26ec69f02a23e9c82a84dd17d10af640d82bd1039128e5c18ee91701123e32a8ba0826f1af409b86ba87d32be45a38d8917250af67718118840b3c1c5bc4143809a20f209bc9e3090611ec405404d81c2013415e85db02860814824813718220fa45888e79160616e458943e9826e010c82484bb07d2123c53c8b44826f04dc6fe43e99bfa0d445918b3b08060be44bc8cd716fd0816028854d2096081473c8b01161a4f8c57142058bb60814028854d07d23a745ec86ed2b150fa64c18a0307d2206c32a8ab887d32bd49668b9c8287038402682bd07d2176c1028f6b0b3a128c86486790c5618bc30c8ac315062c345c58a3b17422e7c5938af10ce20bbc4e58d9d115e280c5008a0901fa3a744788cfb134a21740a18d6310261fc423286bb07ea463a33cd0c917062e045198a7b16122c8c5bc8aed16f636fc17781dd0f2e187c5038a091396395442e86971fb2204c1e696608b3b0af47b580e1009a176c10284bb2092010cada8a051412271c42e859d0cf22cec5848b2308060d5417788128cf3010c30c8b0d173e123c593459d809a0af42ce85dba1d61d944f186bb1cbe1cda2ced049008617a415e8f6b009a0384ada8a031402281c5048e9d11e223ec67d89091caa21742ed85f5164a2e2c2ce8f688beb164c232868f1d3e16da2edcb3b15762e045198a7b16122c8c5bc8b7b08060d5417c920b241a0bbc2fd8a5d045a473c9c04571940e39545018cfb1d3a164c63c91fd22de41944c48f9c89473dac028881b181e128a295d3551649128e40d8a03140e33ec72a90730d261a3c2db855d0922134c232859320790fa60268866857b3d14026c0c1009a3b3404940f39fb22c2a026d48f17fa0fa40268d8d01821afc23d8f3906625244065846501c20a1410280e92e320144731854d15a2342450188fb15425b1c18084b8809b523c5fe817300e65c640288203043a03cc601804d19d20df4967924f0bba4ba2026c0c1050a5c6402884bb057a038410280e91522013215ec5dd0946047a079c0c1291e0a1410e8bfd07d205ccb8c84bb29220cb462a8351043a080c0708205018203a49d1804d9e7236f40798a03140a281c5048c57113a23ec67d89c71caa217483d97a9056a013430c881305de2c32026cf6b1f461a4c83981dd307a2b9c0268af0850b43ac3b28101aa121aec691848308f60264056880a81c32c6c08082bd050a2f2c07083d90a561aec35e848308f615c42ed97190182087c10e96070022014457f80e92a122ff4a48938b271e4c8c62a85dd023d176e58d82851796040415e80e105de14ac35e82030d7611ec24183d9166a4fd41b280e92a3e3f7c1dd939f1e7241242c185da8ae30a1441e452b857a0a14070876510790f6641e876519a50a1608082bd0a562cd414285e3090a27cc2fa924119c6136436185711dbd0a1608082bd0a562cd40338835214e013c142904906fa2bfc6fe81dd1ed60f646f342858a562cd4080971902020af42958b3516362d341ac8067009e2e9c41a8bd1214e2e245de87d70976014457f82852bce177433c85950b26032c23290d31ade13542b884a3248e529410f821d00ee057caf24679971207745e88adf14ae316c74e898113ea1a4c34c8637100a48e432983d325c63bca295c83517a20af408084bb07a214ac8538d4313ea380c57f8f7305f21e52295c83517a214ac5a682f90f1114ae4f984850bc6244a15ecb1b176651a458d8bb3057a2cd410881010976295c362836520ce20d45e883d10a562e2485388cd1c82350ca458b4d05fe0bf44fa89ef23163bbc67d88e9174e1e4c5cc8f6b0cf114ae15e8b3520ce20d45e88b1b02022ecc10885e313e61e2c5e289c90a561a744fa899111e21adc6ea8465169a244e9ce8e768f17419c41a8bd1057a2cd45d98b1b225615f42c08f55048223345a645db97962cd457f85db231603a41dd8e03123a3f622edcf6b2716531215ec10128da0af4b8c8d1b106a014c5e842bd820251b4b8c82bd06fa27cc47742bd82025c641428b99220227fc2ed428595fe2e645a68f6b10863b6c0608bd0847f260c4c58cfb10ba46447e491f715b257ea080c101166a2ddc58d97271376019c5424101850a2bfc5bb823f17321e2c070883517a20af40e98100857b1e2c0708835050a2bfc5bb823f1732244c39d810197a22c6c1b5830d00962b7c54f81dd07a22fbc4fa89f913f6227472a885d23f24f7c4f582bd00aa0402489c30d047e567c9e386bd03f6133a3c5cb7716362a14b938b1b061a2ddc3ae8cb113c61ccc3d689ba82030f440978f250202040c4894285963629d45a689d319422cd4aaa883517a20a143c588cc850b29d45a689d319422cd458d8355047e555441a8bd105f22ddc5d983d112b62f145388b4d05f20d545cc8adf14ae2a7c39d8ce317de05cc2be89f513f22e9c7b588f111f633ec1428e551f7e297490686ab1fd60aea538cbd10d7a080c3c58e4092b7274c53a8ca10bce256a4e9c12716ee2c6c542823f16ee20d44e98ec917a2429c5384a75824e5e64aaa823f16ee20d45e890a713a64094538cb3507a2) (q (ReplayFast.packedGroup 6 0x2b1c050883315be02946748203155e08c412d40a580f201ec02c807d00ae016c19b8aad196259543488d69155d02863fe80a1014a28642f18699006e365a348c37d2489172e03c807b00b201f402b805b066e2ab42e586e72ca1172e1e883652926246c641891d11e21ff403c807b00b201f402b805b066e2ab46a183eb098b1bcc55b43eb8c2e39944ff4337866e0fac56b805900b601e403d807d00ae2b2a1f5c9d300b2016c03c807b00fa015c19b96512caa1be4569883515b635d441a8adb00a629c45554337866e2adc56783eb15ae1a4448f82031066019c55583370b961312348c06714e9131655b80a3013e096c11386d90db612440338aab106a2b6c04f80a50fce1aec1e884652926247449f84c48b972b7c41a8adb1192320c02e8ab32202341456143eb98da0cde19b891f07d6172c36d86d70f0a07ec3da8adf27462afc1138ad704061a443318ac08d23028c04f881b1406232c1b9825a8b9720d44e68fbd0dae1b6c56d8abb012a2a24846866f157d0fae10180a3013e029435c8ad70dae1b6c16e82270b96423455d81430cde412440b8abf15461d641b88fb71c26096a19bc9d309560cdc56983eb0d221c0c56b469195762b4c55f80a3014202940a1806f102e1d6430c86510d22260c4c28e9d138e164c2328c770d750fae19b8ad309562afc48f89d3014602942428cd32d1e1cec9a38ad115ae01bc4f983eb0bc60d442d8857d0b021f941938ac303fa27144e08aab11e2315c7328e4515be20bc41489d515b52b4619b86b98e062b4a19bc4ab157e129448f833715ae20d40338adb139a2aec54486d91fc607ec35c941130320882544c62d0f0a1ed45f38ade939b0fac3f38cd286db32fc3fb4337923e080c051809f066e2aac10e83730fee27944ee8c8f18ae096c11384ab157e1b6468b878515be3914560433789562afc248891f0406028c04f836d1fce27944ee8c8f18ae33d412d85bd044e03e436c8d170f0a2b7c40e83f5066e0d3c557491f939a2b5c37e8ac7139a2b5c48f8aab06da2a2456d91830d792a264e68ad70e062b4c02c807d00b601ec02b807921a22b2a4e6c9cd15b620d456989d301262b0c02c807d00b601ec02b80792caa2b844e08c570df22b1c35f86bd15122afc526882f15bd2a263bc8835263e1214542c82f028527364e9891f1556016403e805b00f6015c03c9655139a29c61e883652262524a4e6c07d00f601e402d80570e761af46ba491f93a62a1456b8ad1065e0cc41a8838107722a8ca4989cd123e2b6c4e3805315c22b4a4e6ca8515ae274c41a80c115a62acc5708371139a2174b0f8a8914e12b465428ad713a62b445708ad3106a014c56d4ae180b201f402d807b00ae01e4b2a87d700de2b82568cad11546032c04f80a1138a22746c94ae1814602943f2873b0e7a1af45634ad1950a2b5c1c090f1005e2adc567c70515a52a1602c805b00f201ec03e805715962a14065809f014249141a887f70e06279c56988a1187a04c40758aa295971bf4b284a898772524a542c3730fee27a442e91672925286656f8fa32c7a196c7858abe93a72a244e98adb14322b5c1b98a85158e1c0c569875d21a61af4232821d0e0e2adc6698abb12ba188c560d21d15852a165428a1995122b6c4e9805315a61be43828ac7156e0f6455d862d143258f21ecc3eb0f7e0f624e9c07d00f601e402d805700b22b2c56989d30df259424e9cac115122b6c55580a30142274c1dc86bd0e76200c1b28ffa93a7274c5658ad315822a2456d8aab0146029456786bd0f0a1cec5ff87e4959f2b0435e8d330e561ce24e9cacb15a62b045558a8915b6028c0508c4f15a21b640ff824507a20d94223891b13a61c0c3828ab315ae2adc56783eb199e050a568cac11e192b3e36b8acf2252057c0ad84ad002d2b3e361873108b214740b4932295972b045658cb1158d2b2e5558a8915b644ac1138acb07a2323c48f836529252b2e10880a3013e0d9412d4ac180fa01ec03c805b00ae01644f18ac12ca2089415886f91cb62b4a560c9e304062a2456d8aab0146027c05083d106ca2af45698703088e2b5c48e891b119623c42cf825b1baa2acc1138aaf0db24e0c36d879d1d5a455a55ec75d1cb52a265448ac70eca1aec2328aa115ae0dcc55e81b125fe185c6bd895d157506c687581b1291e1d9435d9509050a1474a4b8ea92c3506c60d89606957b2a245638ab995421d9487585db13c600dc39987ad107d2a8641a882f1542176c2be814321b12a863b286bb21d6030476694ae94e30fdc5384a8995121be45694a89906a2a1637e8ad694f3089c8954a7586ca2aaa538cd8d155d28a65148692878f0f1c55e49cb96fa188c5cd49898d362e3235aca97149e2faa338ce8704890f1e01b8c83078e20142cf8f6706d200dc3388c83078e20146e88cb51886080c9ca8a888ce300dc2cf8cb51906272c5d18dd10d6a357a2cfc6711312167c6418dd1106629d43a78c7d173519c64c4805d19060f1c338459f8b3e262602e89888ce31ff4338459f94e2320c1e387fd061a20146cb85e70b3e432460f4a7598fa2e82538ccb519061fec1a88dd118861cec86f49ff809e365a4e9c9cb00ba1d624e5cc8318f9272622785fb0b6e141c3c0853b126b11dc49a84a093773a5c8bb8fdc931300dc070495b8de22c6a496c3130b29) (ReplayFast.packedGroup 6 0x15c82741e980ae07a2538c05729d929be02b94f0945b015c5164a6b80063e6a366c0030d99061600180570309299e0018057235d298e001940094b7015c001966694b3000c02b96209433015c0019612941b015c0018d3c9417000c02b8fa693ff000c02b91e493ab000c02b90509223015c48849c580ae000c9a4417b8006015c0bd49c1800648c2036c00300ae01b20dac003036926e602b80032299266e02b900290ef015c0018876932f000c02b903892d3000c02b90569133000c50648798006015c7c548758006015c849484f8006213a007c003001d2136001884c908f000c423484b8006212a422c003108921c6001805717d121be001805710f121b602b800310e9214e001805710a521ae001805710dd021e0018057010d214602b885090d3015c438406380ae018a3d8c05710d91d5e02b886a8def015c43445bf80063e722cfc00300ae34ea2a2c0571845134e02b8bec89a3261c575443d99c6496a209c49919f11036ad08bba87d7015c0018a37164a2c2c5cb88fd16790dae02b800316522d04b6a8a3f161e17345d8434996562c447c88bba867f469c7fa42b5a496147c2ce41c7869a071c1a4429198ea50d45c9413baa2e2d7a096c7390aa2153a040cb5f04962d4a03fce1100ed00fe02b800311d60c045f88f2f081a3eec20884130a8a3e2c04380b711ae243475a83a3052241a201dcb090e062e0a01cc61725fd001e23d84a51a6a134409d84d28007299c0038a97007631c40038a9700722a7c3838a7700062a2c62b8cf5056a12ac66593a30f0a36c440e840314dd00e60038a9714ce00e43838a76807300e453f80031516299c0038a9721b61c0c549403d8956332c3e493d12e7500ee0038373152d00e62d98007152e0ad446f89e70fee0fac003c03919ea001c15a4039913227bc01f8a77000e29fc01e803b00fe29bc01c8a632e3229ac17c8353067e23ec50180811a162a7a040c037105e2a0c6828a9a807300e401d8e4e80ff226401f8a77007200ec0408a6b2e3201fa040c08114f6226401f8a77007636448248a628103226401c803b2f3201fe533812f14c500fe3ab8a93007e20cc54f403f80ae001c53f800315162a4c41a8a9b010201fc01d8a0b007e196c2df896519f6320c4c18a031fd236640968a8700a63a2c535914110d60f444dc8d7f0f4d04b664188351536000c545806714d6167c07483d1100a44044cb4007800e0dac4178a9f106a000c545803b0caa04b453b843d1a3629ac73f866f14dd10f60968a7706d620bc54f865500062a2c01d87932e321ec4537412d86d620d4549812d0dee2a1a1b5ca9b06d62a4c4198a9f00062a2c0298a6b000e04b45438003151600ec30e86551a8639fc4fc8a6f1caa1e4c531805114ce3d042ae86ff1bfe29da1b5ca67025a1be4543412d825a0dac1be8003151619bc6c1436b887a2a6c2c18a8314de00ec4178a9f06d619543d8ce7f14d510f62c18a8314de04b41a887b114d6326447c8c83087a15ec53d47b1825a000c545806724820dac6c08a9e86d704b453380031516019c54982ef0702298c1a8803d0076100c1a088fb123a4252096c00719de298c63d8a7b1bfa29dc01c803b12d2258445187b114d60364096836b14cd1ec600187b1151525a60018a8b146a29ac3d8c06715261d5e3828a668007000c4e243eb952e0dcc53340058c3a3562001c003150e1b9c533400394ce25a4002875714ce000c53f86c5007a00fc3768a9307d632ac54780f521a632c44f187330e6e1ec42c18d2287d7000c53f8a6714d60d9454d83d10d8a264c4cd8c83196a24046a18c9907d6360a3abca67106a1d5a4cbc61d15050016533800512d32a7c41987578dda2a4a002c00314fe0014003c58315050016533800314fe00e401d8cf114c600141be8a6f1d7a04ba002c00314fe299c6fe86f314ed000e0018a9f138a20cc54986ed14cd000e4e2803f007a2704541803b0cc617044b48997195633ec50189651212320c0408007000a000c5058e05152620d454d861d0bf617fc4ea8ecf100a1d5c3aa817914b527564e08a83007600fc33185c119f6280c4b489971c0a2a4c41a8a9b007a32ac4b289091906282c4e9c0570c3a3b3c40285fb0bfe0a7c2858179244927064e089c5952e1bc453349c18d8a10aa4c2c4ab0db61afc0fd93a291df0c0c8e040bf86fa23bc05f924e927f16dc5c5491f8c322de2465d33516f5232620f83b1075e13c40ad8bf30e623c0c41787af04f64ffc40a8bf300ee14a435c4759921217fa35cc6bb17a513c6141827b02c6056c27880768b97025404b879d26a513165d0883517450cde4a484e8814b15b4791409f8d7e116461d407d974a2d2c57e91b1172d01ee03a8252804f015c0138039180101e61a98bde80b74ef49d1405982be01da02bcaa700f201ec02c807d00ae016c19b8aad013e1bc456b40a3952a296204fc07900f6016403e805700b60cdc556809f15b620d4051409f80f201ec02c807d00ae016c19b8aad013e028e3768ad2813f01e403d805900fa015c02d8337155a027c1a88371154643c4262409f8b962aac19b809f2926587c1dc83c107ea2acc0508aaf080620cc56f40a19b1a44f40fd824701320b543ce409f8b962aac03c807b00b201f402b805b066e2ab4051809f123a246449088cb18ae395437986e7156e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a744e38e5512d2226434793952eb101e603c81cb01c220bc5d283d10d222cfc23e89f511e233841018e9d06ae43e45bd4357839603844178ba507a21a4459f847d13ea23c4670820310662e84657835680f311f44fa88f100f21a4459f82f9039603844178ba5147618c43168633161a29741eb447d839603844178ba507a220cc5d0880517de365c39d8cd306ad0f5e428888b05f20d4c1e888f111f633ec95f8ce1241a037c103800b057501e63488b3f05f2072c070882f174a0f444198ba11476049c0ee8aa516f628bc5c5847d00f20ffc2008931100a0f5c5f78efb0c62226439d875719a621d44388b690d2e125c4c18cfb22b124c60e580e1105e2e944198931174128be0e580e1105e2e943488b3f05f22a9445dc57b16f51a460e580e1105e2e943488b8b21ca2bc445d8b7b1b2e3a3a45dc1cb01c243944198ba1161a01447118dc08d231a445bd8a2f090a303c45d4a2f8d222dec0e580e110662e844178ba50d765e6439d8af117de24c64fd885d12622c3245dc69116f616cc3fa8b9d11762da462e89f3273a34f245dc1cb01c220cc3758ba08d2316cc0e580e1105e2e941868833174218b46a189f51d3a00c42c98af108ca41245b486910dd62e72348d049145d072e51d81cb174a2c3434888bb1742379c5608067164e375c2328dff167e5e646e78b7a9bff484c440879510392b063488b0d03962e945ce8e11158233c46778b2706fe37fa708c691161a072c5d28d1f2f3237fc5934ac1902e072c5d286911bce2e2c6668a011906280c67d8f6b1b2e350c5609719164d379e1fa811906fe5e646778b7b06962e2c07c905304be259245dc1cb102e58fa348c1cb174a205c41e86911bce019c4e68b27181e22ea702c9cd181d379e3488de715e137be4f191269bcf072c6f38817173a01540748ba5161a2c9c6ff8e05173e37bc39d8bef13de315c8598ec09bdf2e745868cd31bdd381607a87dc9bff28ec59f8119046222026f3c1cb102e2e946f38b3f108615ec5c54de7973a2c343fa8ce90de63172348c1cb102e20f457881dd161a0dc45d28b7b1b2e564c5938ec9173a1a446ff821d1bce0df49678dfd249e380e97480c69bff2c3457881cb102e20f45bd8ba52b262c9c7648b9d1bdf1bcc5b44de7967e261c9d18b8a8d23072c5d286911962046471b8b9e91772bc459f8a3b061a22ec0348b8a9bcb077470f4dd1906a15ec0a14dc18e0a2da20e5c817106a1fd42628b0d0e0a2da40a18e23039601424e2c3d103ba387c319863113ea27bc4fc88f119f6315c72a912f1f7e2b1496e91f9138a21c233fc099012a19fa166c78d152507c60f881f5059936fe75186bc9b7b24244b24d9fa18a439c0ec412f83ba0dc409793c50261364e13582651525362e59c8aeb2ef22d9a6c4cbbb15ea51945884d75927221ba6b7cae715ea34145784d6980c624ca6a3c08f259e4ba269ec48522c934ee14185809a4f29144148d259056156a68fc3811989307e60f84e899cb028c2f18ce497d712144f9916517d616c2688cd4d168d16962d285809a0b08c45f449cf81321eec4e7492380ea248a67bc41b2f3a333a662c0ef19893366077837b198b4ec42c04cbf8c72160264cc7c10e71323e04c80952ead31f64c38af2828f051c5c94c6d95de33145b34135973604d45a04c43870631ea2c4c589163930ee597951d1bdd30c607483fd2196411a10dc5b11d52086c2c04c238c821dd42409412983f24944384c0f8b0215ec1208022980b2d9c3828b92980730043828f2d16cd300657c8b9317423c245a34bff95ea2e747848b4297db2d9c3798b8e97d704e40284be9a58a37cc8df43ad90660eb25f3c7e72779085e0388217055630f21ecccd307b24d1a5efc7b50dad29162108a4497b730942c04bd3963636b45824911888a0a5c4884bcb8bca16c2570cb2724a62d5256fcd5715b7074c4004ad78b7e207a569c13b11b12b4640083cb159f1d343a586f695972e54a0d8651006e2e8a563c1db03aa5e4c37b4ac39caa17d23a8d0d3178504de07a8136866f24246418d971ca2200440285ff0bf61d4c3a8817908a214ec031833693971fd40708f6b13b2280c67d89790b76216c46d8a071caa010c4e595230b6e2b0430c91c712262c8448bca031d3a245c2df4ac19f5a2e724e5c04301c2050c4e5869b2c0925e60708b8f17262c944bc8b0a957f48445c744d189a22d9a55dc455156f21344554ab3879e5ef2557c8350ffa2edc34d8aa6931326245c74aab908a1bda553cbad106a2ec2551c86d0ded272e5d48b0f12f22ca2477c9cb06d50d261a48ba88d6b2c9459392bd1641000e00188ee80af015c35a4a9f80ae489233cc00300ae19e226ec00300ae137229ec00300ae14f22b8c0030ae12a6e00180571c5908fe02b823e8997000c02b84ca8cd3000c02b8668952f000c02b8e268813000c02b84088e4b015c00187249527015c0019380951f015c0018edc8303015c00181809103000c02b888091fb000c02b88fc94fb000c02b8a7c9517000c7e548b380ae22ca105c05704152a26001950e804b015c0018024950f015c001907082af000c02b81569507000c02b8f588f7b015c00187bc92df015c001896e94ff015c68f4a7b8006015c6184a778006015c8c345cd8006015c2e648bb80ae000c45d42bb8006015c15d4a758006) (ReplayFast.packedGroup 6 0x2e1c5e88b9714a6342c02a87830b7d228e00a81430f230d5400a87908ea30d5400a87510f23273441e47518ea20df4599801520922bf45c3942b232e01543c1cd9723162d823a8c01506aa412457e8bd113e62e1c41e942b00ce2ccc8cb8d970d0b462cb8480e886ab1e0c8248bbb172e00545e88fb50f22178c0278b870d0a0d544c1897f1d3a315c41e8593181611943a84791802a50ac3c1904915fa1fec674939d166634f40278b8706aa465a3c1cbbb002a2f445a587832e3243c458c8b3306a208c417c8be908562e923c1c01501c50d5e01b825906ae248c9a38cd286ab185c6cb82598bc62faa00ac83317922c6400a86ed177501f610e945f17aa3d34416401586aa0054b8c8833209214845e18d2f00fa0962290c0370f7e1b6436b84a9094a153c185c2d50f2101f61aa8833195e34ba00ac83317920d5401b807915fa3ed42908d1b1ec62e5c03e85e313e62c640288ce906a22d2cbda91f31db225b42ae88a310ba136400a93651fb2120424280cb07ea0ee418594a480fb0d5441985211a363ed45e480371b2e26f403e452190660d5468c8355006e14846cb89f307060d544f98833273a405c6974521806e3ed44198bc906aa01f44de80511c4634ba0ccc0370a4236341978d7f0332106c8b98c93048e0314ac84521a60235e489e88290e721ccc29087829aff00dc6c6832f033251c4b4e83f124861f14153930b0e6d352620d8f5e86ab20cc58c8b750e0a2f2212cc03700f22e1c6cb8b1909762ccc529825905f20d5468c8f63172e48846a484650b265c8c6f0895912c2114c3558bf919ea23a447a920d0bf6137c52e82ba9a9300dc9884caf99a612144f98e230bc65a3c02881392c8a16c251bc021095a479a3c3cbcd17822f1c5dc86a30f0e30ba4f6c67f1059116e22d86ba93231dc4b7548fd9a663e0a0ebc1d713ea26447b58833028e01e4327856f1d263e7c77288fd0d0e3da20ebc99100f219440eb46878f7e4ffcc0d86d70db23c14991873113da1ce49b697bf2649075e0eb89911ed620cc0a386870f7e3da2343c7fd1322454c0eb8f6b1066051c498864f105a0fd42ef8f7b0d0e0ee41e08ac301d24cc420f86ed002e254c36c9731186e4ff2343c9911ed620cc0a389310ffa454c0eb864f105a0fd42ef8f7b0d0e3a7417794c926ca10fc57783591a3e15b45bc8e632752164c72c84650dae039cb44468793223dac49888330d0e051a0ebc9911ed620cc0eb81468d0f1be47cf41d7932201e430e88fd0e7e24c417789911ed620cc03780791ca227dc4fd89c710ba1f942b786570d1628dc60286871ef65c6457783711fb2075c1e98ac31132503c2b6468785de0d943434c99890a178c23e4c5d831e03125eac0f50d792a365468c5495870ee41e08c5501d22a3620d8ccf151a324a560ca67088d28be06980db1555264688080e9006e1ff441e805500a610aa4b4d2e92a15254e2b78b8e926315bc5854239909e08e247ecb910adf196c32880e1006e01e2097c04b15b215bc097448f891e1e3c78a48cb854a3aa20b7c6411d5218ec9c2816f2b8115be449886e89af12a42b784d690eb195445d8f6c8ecf0f4c97289f08e9f185c4ae452384f6289203cc0791a922e844198180898b063c69044258e9e44d20efc32d06564c041da85cb2eba063400e801f01c906060c080e9084a01520c0c0e10fea21d42628ba500f22e6c5d0802f16f62c342128b2704220f440c081df173e148cbcc869d1afe01444fa86ff13222da462e86b708ca39da0c0c07917362c3451d8b3f023206020efc7f510ea13145d28425164e0f44070807917362e840178b7b161a077c4f9837f15e215ec5c58fc707ea1b9c5ce87ad0d233d7c2c041df961a01e40ef8b9a884b1fd443a84c5174a2e84029893087af03041c785810eda090414192d6805f01e43fa869101c22e942c78d97005e2cfc03c8b9b161a28ec47e8b27107a10943b3402f8b1e0f5c4658ba521ca2bc46cb8e8f164e0df4498802f107924c658680790ece2e6a465c7f5098a21d603c8d4887af01e45cd8b0d07ae077a3bfce9d19f62b0a1ebcb0d00f22e6c1eb87678dce2e72348cd4909890f5e824858f161a01e45cd87f507ae1be42624631a8463cea1ebcf6b1b2e20f476488ca814320bc7b540798fea072c070883300f22c9c1eb8b692e3201440508c5d090a40ca050c1cb01c220cc03c8b2707ae2da4b8c8051105e02843fc863108ca11f2318ca3b039603844178ba510662e8403c8b2707ae2da4b8c8af1161a365c5bd80a106fa2cfc2c9837105de07744b08c5b10ba26047ec81d71efa503c34c83d3113111f6b4786bb09b211f469a877e88fb1aec26c84d50ece438a050c1cb01c22dec4178ba504be11f41eb8b691bfa2e2c0e580e100f22c9cb8c8af1105e365c586837110662e8417781dd174a28ec48d89811fb2075c9b286991bf64f941dc83c107a60fd444c864f01d2503c9ff80a1167d11f61eb8b690396038403c8b272e322bc45bd882f1b2e2c344198ba1174a2e7c12f8e51123627d47ec8e9d0772254c5ea43d78396038441995cf17410d5e2c0857f27ae0a0c07a872b19321efc2a7407980f22e2c2bd81cb01c220cc5d08b0d05de1a4459f82f906a620bc5d283d114762dec6cb8d431c825ae42ef89f513ee27e41018207041a036c06983ff0802)) (q (ReplayFast.packedGroup 6 0x52d21f6cf31103e535494e83f521a632c423d832301920ec209bc0e10b1e013c03c86550ffa18b42f4971907d61dfc09b434984be440c3eb80e10b1e013c03c865506921abc6fe835107da33c43d28137826e53523d2c6550c5a280c50088fb19062424400840f0bf617fc14f850b02f2533432a83d10806288c5808b2b182a274c3d287b087db37f41a887fd01c2163c12f804f00f21954316887315ce3e4c6fd897f18ae0fb2439c3491bfa097c88187d706a203842c7804f00f21954316887321e603a2439c6af0caa18b41f68a0119062424400840f0bf617fc935829f0a1605e450d8ae3153e1ec46b787a589ca000a1f6d4d5253a4e8a1a4c25f0b1e013c03c80e10ffa0d241f68b4111de1954316894d10e50fb612f834901c2163c02780790caa18b43fe83ed16222d0c57a835f16563624541435f86be084463043ed84be0d24070858f009e01e432a869b07da1e941998a8381d2253696292c71402074c6418f1f01511e9612f8349152203842c7804f00f219543fe862d15ce3e4c0ee8dfb1c3e26041dc8c8301522b6a1f6c25f01c2163c02780790c5a0fb4541434981c2163c02780790caa1ff43168cf1069223bc4a68be70f4a1e8c6248029144e5ae45114c498d3618b432a894d1892207c26483d1081e27d446d82f92f11312632a862d1402320c4848801081e49ec2ff829f077205240bc83b105ae1d5c21681a110e12f9e32a881b1402320c484880115b617ec39d84db24964e8a1b5ce811c5d097e07087fd0b1e18b41b581431d922f9c0eb83eb129a097c8c5929f12ca01e45f5cc4910352f9e2558ccb1c3a2f9c36d436b81c21ff41b584ab107a160c665900700f21e140e989fc86d712ec3fe81d7107a1b1407087fd0b1e18b43fa8ec907d60dac4a6918b00f2294c77891f70922216c80381d315b64a8c8ae927313ea034c8a28a14950719545728b1d21fe37ea53cc583009e019c2c448fd81c21a142c1807907db0c343168d4307da55a2342c30d01c218b46a195932ad227bc25a8aee8acb00dc09b45199a6623f4a4b86ba89af195472b8f2e80330304074829101d20fdc30c801915de2d9c5858e0b21ee4d9200cc0e90ade60f43828018810b035c0688619236207741ad8ecf19224b9428a86790dee079c00688a512824e8c0eb8b931ca202121e4d5651e224b121d6cb2f15ca2c845918b290c32566c60b435595d62bb457986192e91064e0c981e480971884237856509be1462022c4e509be09945554015808a00541e485832855011626b868515fa17a400a8bd106aa012c1d68ec916661b145c3804517622a0c5cb805d16c2462c0c08d9714f12a0e3428afd002a2f441aa804b075a3b2459984d7008a46ec3c997f7274a2d2a53cc4bb14a61dfc7228ac50cda340c8318a7a8d0b00541aa804b075a3b245998b870d0a365cae94a5392ca33ec62d8a030b2616542368a828eff280c3bf8a06937b28044848a031d3a18942ca81770bfd228e2398ac510e11e462c9895918ae33d44748473158a00d42ff80b714e1135e58c80452b0e2ec21d6cbbb008a50b2025c045176250bc1aa804b15fa01145d8801517a22c6402886ff16ea178c26b89f3075a0df42bd8b33172e32ec5b0857d0b02060412095e90db23acc3c2947a8f0727fc37b458d9912104e4369618881b36e47dd43a580c6255a025d7990095072e292854e81c702cc2ff404ba01a42ac1c0801517a22d2c022835100962f2458c854116660be4071857d1749038e682926517d22eec53c97f680970054b1f404583962dd4022978f1775011602584131f6a00542068afd03962dd4a158bd1220203a4a738f3b140e282472a885d0d261a5cbe780451951012e2098fb5081a2e5c0e58b75002a50ac5e88181009638ec34987511775012e00a818108263ed420680e315fa2e5c0e58b7517a20e9441e837d2dda011458c924f06e2012c07c90a2874b00540c0858d082610340718b9703962dd45e883a50ea23cfc7028bc8874b00540c08bd1081a2e5c2098afd16660e945b0858d01c6072ca158bbb29ee33ec5018c0b17863fe43ee458d802a103420980e315fa50ac0e58b870bda33a459991970d0a365a209c40d172e072c00a8bd10b1a2d2cbcc883d170e104c7648dd700aa4f1c2328b610482462cbaa81811b2e11642c986d712b21e1462b8e44882700542068b87172e072c5ba942b17a22eec027966f1a0241840c08d9712ca33ec1fe8407080a104c484898310e217fc453908523c5163600a8bd108061e0c2c68b188f0700542068b9703962dd45e8883d00ce34045dd458d86b20cd420681cb002a2f4459982f90f062eec9e3883d1bae089c2c68be9191e2e942be87fe8f07072cbc84751930625fc67d8c571de23b4c722440d83960d5420680670ea201a2342c01517a21a145c3475186aa1034033801517a21e4c5a58dd708ca160c0c091a90af62e1a206cb19039610321aac0151079072e00a883d002a0d546fe81cb20920df457e8b330ea22e1c3c184650b06365c1e491948f0700543a88355039641247da8dfd273a2f444c290d32046013ca42855d1b2e0f249d347518af60d520e5c355002a2d2c2a083ad0af65c6459982f9163200545e883551bfa0d4402a8b612316072c6828cd717750d561aa88a300ce1e443a886af002a50ac5a58b3305f2) (ReplayFast.packedGroup 6 0x256447485ff0292333c1e080e887970ee401b8079121217fc0a48ccf19d255420bac3b903ae18b407f8df707a237ec2ca80cb18aa12c2018c165005e0d240eb803700f218b420789f513de27e474e8cfb11d239542ff80ff1bee00c41e588d9017613346748174899b1abc0eb802f006e01e451a82fd03e231e48e2916f0a2629aa1e5c0310d5e05940178349006e01e420789f91caa075c31680ff1bee27d467d8e9d19d205d451a817903e32bbc0ccd04916cd05e62db8c791f1a3eda0bacb250bea2c82018c62d0692075c0b2802f0ffa00dc03c840f13f2395407f803102ea5ac46e3837d0cee06620bac02f006e01e41a481d7081e27bc46c80310c5a103c4f788e90bfe02ec2fd89f91caa27d474e89f71c3e21fc2ca85931226144c0ba81a3089a05e45338885114a250443688450e3613a43c683f903e100c6017803700f20d240eb862d02ca1ff420789ef11d217fc2fd89f91caa27d467d8e9d061a38846fb84cd1c7203a420d8031079513364c485b718f23edc83787811f190f2e1a580f9081e27d467d91f71a5100c61bf8030869300bc41983cb21ca0d246748031805e00dc03c862d08f627d44fd8e9d10ba2f64ac5943907a200c48ec97a688f7383476743cb869200bc2ee97b2869343941a4436b8b2603d47034349869200bc1be80f686930594017862d0ffa01441a485dd0aca11f423285931d3a27d4a5e434982ca00bc01b80790b1e568c6ee8c471e850596419802fa2061f5c01780e1069201e40b2837d061a195431687a5103e2b14239836b13021a4c816843310de103c444817886d718b471a417993ea27bc4fc8e9d11d239542ca85ff1bf647ec05980dc82cb18b4070834900f219548799103005e163c1b5817902ca18b432a90f301d21f5c511825f1402281c72a847a84bf207c40d83f50f0a4ae47af875d21a61ccc5f180c90502031c6c2417986d603841a480790caa00bc316817914462ca459584cd0c6e49ec4aa875701c219541e5825f0f46228a266c9f513f23a7472a8c171bf612c6590904915c905e631680e1069201e432a90f302f10dae017862d01c20d2403c865521e60dac12f881f08e60fd40bc836b0d8a00bc31680e1069201e432a91030fae2ca42588dfb130225fc6418d9b13a912c632a833515ca297c7ee834b164a03e4529905284bf038432a862d1402281c12f8c831caa41246a191ee8797038432a862d103619cc503825f07a2395482491ee86d718b4070834900f219541b587851b4d0dae881802f01c2163c36b86d9092209047f1845928225d5410b8ccb2092088435e873b06d50d26881858f1e9d05e632a862d0b1e05966a183d113de19cc62b88e9158a11cc2fd85ff0a7e21c4453871b252d04de5038e551bee2d9c2b88b20805f163c0bc802f231603a402781371d92015209bc58f026e0d240bc802f07d6462c070862d0ffa01bc0b29733099905962c78179005e462c074805501c214640eb864f0b1e04dc1a48179005e0fac037804f0ffa258c8c580e929c62b7470e84891a6212c4281861502ca005c15b83cb247a2fc46a643cb8cc2197c436862d1406280474e8c8310fe200440283cb15a20a7cb2a45198b1e04dc1a48179005e0fac8c580e10c5a55d479b43eba31614620bcc62d01c20fac5008c831002195448485fb0a16201414f85ff02f2281c72a83490d5e1a14016844d00c624cc23b84c326311a161f58a031d3a4a4a1f5c0e10caa0d2431683eb0d0a164c232887321a65352439d5f301c11a1609b834907d6038432a858f0c5a206c3c286d70db2124404f81fb2626038432a8ac51036207c3168ecf25463a044fa89ef13f214fc4748e550bfe06b443888a70d0a3cbc2ca871b816605dc0a946858f0a1b1407086550b1e289c59c8b3d1bee48bc2c98b4713aa02bc2338ec90e36211c8a18b1c87d7038432a862d12b23a7447489f51002201414f85ff02f21cec2fd850b09b6207c40d8ac5035a1e14389853f0e6259521a4c13701c2163c1f58685005e462c79c8ccd10e60d242c18b8c90e7160c5b343498c5a04dc342802f27ee0d220aac1550eff229c438468587d6038431686552b660fb460b8c5b1d3a26044fa90a90d250fb69628b3887d718b45008c830692097c03c43498b1e2014027918b2aa23b24b4c425f8c5a03845008c8315b61c3c4028801053e281c72a89090caa17ec2ff850b02f20d24879825f01d10d265b58a3f1bee2a7a12fc58f0c5a03845008c830caa17cc40283b9140e39545018e9d182e0f446fd8b2103be2baa09bc0e10c5a163c12f804f00f21954879813704be440c3eb80e10b1e013c03c8655097618b4074834913ea27bc4fc8c5711d2395440d881f158a56cc2fd85ff2b2e14fc0d6869b10e2236c45380bb02a6017c0ba858d0d290d2609b834904be03842c7804f00f219543fe862d081e0ee41f685e90d0a1dfc1f581df8702077a342c0e1103e0f44b8c84c887db163c12f804f00f2038420783b9026e18b456d834922061f5c32a86850f4a162440f929d07ea3ea41d8827b2eba289209bc34904be440c3eb80e10b1e013c03c86550c5a04dc47e858907da1e94798881b103e53543c283f521a603d4bd08eb91eb60a0417947a58c5a280c5008a071d3a395463c847b8d26077454d43ed8b1e038402780790caa1fec1f68a070efe))) (q (q (ReplayFast.packedGroup 6 0x10049ef41bb8216361c38d41a59122194c32b8871021644ca0bac0310c5a1b845a38043162a0d7c57c413f815a00bc5958b290dc23fda087c0ad005e00dc03c81d7027e043c3eb89712e9618b491589f513de27e474e8cfb11d2395443f8595238a41948fb85fb0bfe37dc349916f02ea069446d8e390e360bf455b41758b6e41943c08178821f12c4087413f821e00bc1e5813f164a00c459e82f9015a2e3c0eb802f006e01e43168d4307a227d426688db16ce1a8c2b28b90827f04fc08781d7005e0f2c357802f006e05d403c41b9832e17ec2268d6908ed05d6316858f0ffa4a5c88c8d4307a200a419b89f504ce25944c08e9d02f104fe08780ad005e20cc0219439165504f68d590bb15362592087c03103ae043c09e8b1d1dfa2c9209ec10f005e00dc94d8078822b04d45c6410f95de02b457a80310b1e075c017862d0ffa2b8c3738af3021e1a8c57b856515d620cc7358c12821f00dc03c8ae715ea286c5728ae30dce2bcc11882f92ec624343f988db11b2309cb91896512e6256424c88f323a617ec83296730aca141c5358a8715ee07e41348263152502b60178833022a02b42c7810f03ae00c401780370c5a04f456d89f513f233ec72a90731bf603fc8ec8134827b00dc3df813d027d04560878031005e00dc2c781150f7e1a1c415813e822b045403380ad021e075c018862d02ea11942c98c5b1d3a26044fa907301fe49a43ec41758ffa18b435f9733043a200470e89f90922395480d9072822b1abc056858f021e075c018802f006e01e431687fd1a0e350c1e8883313ea27e4609920f1d3a33ec72a817904cd043e0178031015a014408788331a5a04540178037037205d43df86870b921b5a0dcc02f006202b402888330b1e00dc03c8af9188e36046834175805e00c40568051021e20cc0ba8d81208905d6316856902ea49a44fc8e550e0a382457141758e0a2c4a08ac02f006202b4028810f10661fec1c18d811a59043e2ee84ab1066047a056c02f022a5c644198d19022a075c01780310a425c64056803700f218b42c7813f0f921f2c00b81b91c3a12941bb810f2aa2554c4f788e91c3e17fc0e78174837300bc2c7831682eb052442a413f806e27b436c8e630489045601783cb005e02b40188037022a1efc9ff86d70db22ad409f922f068a313c096413f93da19c208ac7d7015a163c08a813f19e2158c696413f806200bc2c789ed1a561b5c36c908d013d045601787d7015a18b43e487cb104e005c08a81cf037606e409f81d71c3e1a4c1dc8981076255ca09fc7d7015a18b42c785e119e233bc2ea8351027e027c696413f8406278c1db80e900260bda08ac02f0f961f2400b8a950b1e05d42f08cf1022a04fc69f885482eb00bc3e580310b1e34ac3ff83812dda091401140ad806200bc01b858f105202b4665813d8db2398c9fe40ad805e20a436c802f1066163c0188829006e4ff416d908d0f36398a018c02f027a20ac01880ad005e04f4413837f0b72155436b413d806202b41bf802f027a1f2452285b8827b00bc28c93a9006202b49b7879303ae00dc03c862d106605d44fa89ef13f23a744748e550bf6136c056802f00621e4c0eb862d084629141bf80370b1e027454a85950d261a3c06581cf0aba04f46938e63095a031a28cc82d005d02b6018802f015a14642e9c5d306891466017803127e602b21b5c36b148a1f24138436b86fa324c89e80f71ec10d263df93ff04e3572c9d14175806e39c43439698815b00c4017803700f218b40ba840f10020ee439d883304e24ebc6c68a8d015a39c43df873284e318b40178175106600dc03c88010e76103c1dc87fd1c42554c749914921ae51ba0bac62d03ae27e472a802f02ea20cc07f41758c5a27e472a81d720e61a3c2ae869313ea15a474e859308ca33ec87d85b715d6124499c4031805e18b41a481d704e220cc0ba803113ea27e472a869320e603fc87d979e806305d401887f9005e20cc1a48271006e01e43169699081e17d41dc8a8c82eb00c43fc8271069200bc01b80790b1e0dac7898175081e0ee4196924f259e25a20bac6af006200bc419834904e2163c2f684bb03ae00dc03c862d13ea27bc4fc8e9d11d2395443f85950b2617ec2ff869320e603fc0ba80b30a0e113487d826714d61a9c57a436b8d5e00c43fc802f069209c42c785ed0976075c01b80790c5a17d44fa85191d3a0daa2fac40f2aa60ee420d971d199d1466316858f13ea27bc74e8cfb11d221fc2ca85931b92563c2fd85ff0166141c22684770d4605dc535892911b6229417e830715ca2c947e4815284e300c401785e904e2146401b8ac307a22c8228cc349006217a41388b6716da049c0eb8335005e00dc03c862d0b1e1ff4258840f1c3e27d44f78e9d19f64b4447485930b76420c2fd8507089a0694084889112561b8423b44b1879600ba138c34903ae00bc01b8079096209c2266c62d1d2237da138c62d1066103c1388042896300c42f4834903ae00bc01b80790c5a163c3fe83b91066010c6fb898313024b4448480cb0bfe31540a48ccf2aa10f2e419804284cf18b42078e1f13ea27bc4fc8e9d11d2395443f85950b2617ec2ff89130a2637dc059844d034611dc5358929114a2504436871b09d21e341338c2e806300c41a48165077200bc0eb803700f218b41e5898102ea) (ReplayFast.packedGroup 6 0x53a41fa91a104c62eec5c7837b085e33145bf426386f6295406083e10ef22ee4335832d25fe2dfc06586171a8909261318b7f0492099c1588b9d07ea565c21a82c30c3219548d08149171e17fc8738d148493098c5bf8bbb001a0922161c3f5192a53a2158c26316fe099c5ce86190caa61645dc88352e322edca618b6c84cf098c027824884c7347c124cb1106e62ee20fbc35d0806319c9198d0283c74d7c5dc94a9106a2eecab0861d16fe07462be8078837306e40ddcb7f001a5dba0dcc1bb15ea20bc01b8b9d177618740dc41bb905e50c401b8b9d1776187468f8b2b1a8627ec42e83d1176e15ec82483570ae906e65dd81dd001a2dfc0dc86930af6075a0dccbb7001a2dfc4c08c832d4203d4669940c83670be4899419d81d630f20cbc4df0c4217ea0c0c9e71caa277462b8e308247048c30e842b0301048e79d8197024601e20cbd4d5032e5e64027419790360f440cb87991bca2bd20cbc3d12d86387a091c0e110360f44091811f02cb076c70f41239d061e7c5da411f9a8627bc474881f080e0f4445188a70bfe1c6c8f6810f85fe054a080c2831d7e37ac2ce40d183a2101cb3240adae62117a018c0b1067900be8ee8c74801b1ff4316802f006e00c4056810f02ca0404006804315f20344326928b00862be42ee81dd168e2edc58a823100a2021408f806f177e124435186d31326266462d8e550b26067434c40d182ca06ea042c0f527460a0c6be873305ba092203ec21d27621b0406592b4801b05940dd810f005e04042ee8085006e01e432b865302ca02b4018862d001a20144fa89fb1d3a265442e807d01a25c640288a91023e1244091806f24ea065c57a81dd0585065e39f862d0cb2139435186ed16063e14369830509a5048e8048bd481a30594056928080fb00b40148598801b05940568db7005e00c4056810f02ca0404042864f078203a403e8a3f001901f62ee971900a2047c253807d27450036006810f015a5c64a99400d878203a41e983d5077200bc0808085006e01e432b8165006218b409381dd152200344b08c5b1d3a21744c089f50d32200444c87e1281e1114a6783f503650036080802f024e01440ee83d307aa0f0425d803700f2021432b86530c5a16542c980d108ca003448489810d321574811400d8c5a00344fb89f91352395434c856710a2048c539400d8c5a065c93488510dee19e44558941001a13a493e4085805e00dc03c862d03c6021425d8dfb03ba260c4c08e1f1d3a320c48483d507a621fc2c98e93037102160f1802f02ca02b4018803700f218b46fd89831302262c74e8c831212217443f85950b260214a7c41e383c602b4a9941e3821e33c408041a592a20ed2091c44d08ee29ac4948933128221b403184e90f1a09843a98d0c820300bc01b807903ae048c074862d04ce04048398e1b255d040613382630ffa00bc01b8079006202b4087816503ae048c0f180e9061a07dc0d280f502022f52133c2632e32043a131c7fd005e00dc03c8031015a043c0b281d70246078c074830d04fe615c5b683c1099907de13181f715ea20245d442639682202457341f786023e545798b0f03ee04d20f1c0432ef9048e0b28123037702b4a18412382ca043c01781d7015a00c401b80790c5a048cb8c81bb10fe164c232805103c6259467d8c831306200407f90730e7e1f620f1c58f0c5a1ff460081f913020cdc8c88f688247048c0b2810f005e075c01b80790c5a163c3878e6303c6099c16d82630b2a032c1968a250662490403a827b05621cd499183ee84c705940eb8031005e00dc03c862d12b2316c74e8cf5130227d408a8e9301fd078e2c7802f006e043c731870f02461ff405681d70c8a01e4b8c80f51e0a0b6cbd0873100ee116c98580c302be025c0f14123821e00bc05681d7006e01e42c782630e1e398c3e387c5002e107c091971901ea0b6c35d83b108ba058a091c02f04c61f1c3e28017083e163c01b810f1cc61c3c01881d700f2099c16d8f03075e048c29142db871618b41dc9247100a140c4fa89ef13f23a7467d88e91caa16542c985fb0bfe41cc8429083089a4d02091c1932eba0734091950a84cf163c0178037021e398c387816500860e0451e80cb01ca11240b2802f071602b40eb803700f218b42ca895918b63a7467a88e9130227d474585fb0bfe25c40cb906f2681098e0879719005e00dc03c858f0c5a043c0dd85950196164c23281d700a220a4adb8e631d5646cc4b2898103f31a3c839855d1b7506ee0b281d70c5a316c74e898113ea03fc34992692d85069631696e9152223ecb628abf309a3a1209fc07107ba2544ae0410f805e20cc0568c11005e20cc0569431027e043c0568031005e18b42c78175034a47ac17c80ad005e00dc03c8e9d11e2236c51a8dd50d46080c5ea8af6834b533466896b482eb010c2b284b905f2350c4fa88db0d465c3209fc10f015a00c4017862d1686290c17c8d4307a20d4cb5c8aa513ee27ec72080db15ea271c42e82031066010c58882c30bbe0bbc10681d507fe2264a1885650d7a01bc63b410f805e00dc03c8031015a043c2d9813f02ca06949c3802f006e01e401880ad021e16cc09f816502ea06963168ba9147e2d04b6a847b06a65ae455289f513de27ec06988fb11b623a442e86a50d4e211c4258891115206942ff81bb0ee6)) (q (ReplayFast.packedGroup 6 0x2da45ce80ed17350b1603c831d17450ae6200887083530b6416e8d21075e31741a7417d98ba0eba0aac15500f22e8c3818b0c82ab0eec17d838b00f22e8c1b48429174e54dc0be8e691e76327c0aa8441087e06a454788850346277c65a88eb063621dc6f681db03ba423a0d1c07910b22e8a0aac3bb05f6247448d88f111d60c6c1cd8ded058a06bc059817702a905f61dd82fb06d2280c5008a0911e223ac42e8d5f06360e6c6f68441052a10fc12b817d0572068c0598ca488532e8403c8ba306d21fdc4ef83c710622e92204c0790fee2e8a0dec079174606f44fa8ca70fee0c761b98b0c837b01e45d18635037a01e45d1863519222d54281831d06a20dd45788a5507970b7c5cd431d80f22e8c31a87f713be316c40085150b250b7e03c8ba304371bf458641bd9ab22c9a0a2cbbd006e2e7209ccb871ab22e12099c9f513de23ec62b881f0f9d03b6242968f0d7e334c246857d0b8a278c36c878501da2734099821b0b624d1c296864b0f7e04e2099c9cd02661214b4786bf091a171436d84910af6080c2f185e5256605140de831d169106f62f184850d7e1234b4785c50db604cc95985e5092215f431482df037a0f2a18ecb9515962cc457d85b705f2040c4b6890118320fd46b58d8f16bd05162f192b30bca124441b8409028a0b7caee8bcc85bf15f431487f713ba33d42db85bd02063e820a2c57d028a18a43fb89dd037b33d45404145979a3d9c6ad8b3082731cec30b8065032242cc02a83b516c638945b04133890a5a3c35f848d0b8a1b6466987e7096203b4246813300a204e42f183888273121410d847c826703b4242968f0d7e12342e286d919a65e642f2821b0b624d1c3df883681db1214b4786bf091a171436c842919a616840a28139037a03b40999129148a46020deccd3090a5a3c35f848d0b8a1b642d081450852014481584d8828b121467187e901da605a09cc5a1090a334c09c81450ef201448cc41398b42032c24286bf091a278c2be820319a61cec23e8051027243c407681bd22524acc16f84b916922f1c5d18bc116623b9417c8be5063912e63fb89f113be0ee464183af13ad0b7e9598b4b179a2ccc58c82f918ca3f9a0dec5a101961214b4786bf091a171436c84292566080c669873b185a0b7c0de84d900a20514076980d22521f4c20f84b9179a2ccc5b083bb1b4912e6bee8864837b06f40e1893d13c634d42a683b510aa109a258cd6119851236242931d0b0111ee39b87332a0a154c651445fabba1e1a1e5c0671692117c1e58b3888bf27740338b490bca5f32204c3d90bca175c2048b4700ce48dc5a44415810e1052204d3fb00ce2d2401b8b3f0ada35cc57343ef93be2424641861d1d9e3b5408843d99672019c5a483cb8e0e2c0a1c6d3b713bd019e1c680672f15074630e81d0871b0f2c03383d91b6a0cde02885e3055b15ec69e4091906a388a033c067168e2c0c0488c5880cf019c1e58835169600340298c431675024603383cb1bfa0e0c048883500a62d2a048c3cb29fe019e03387d701220cdcc1d40ada6ca0e347ec409180ce1f5c0568b4b01220fbc15640918ada2cec1e58ae7081203048c58b1d0122465a204cb4d16060f2c5738b371e7218c2156c0ad16962d34033856d16060f2c57382ad01823ce4a118f30855b0f2c7ab838313e502b603387d7066d019e1e58b3d0ada02b404a8b47106a2d2c029800d167620cc5a6805501d215f459f861d055a267c4e680670ea24f1c3c286931fc609140fd8673039e16a42d68c3d0772056c0cf42ad968e20d45a5861d00a620cc5a6800d167602b40d086c5055a1c3c4ea89ef299902b620480ad2b491026056833716962d1c58183ef0e0a2a1459c43ef968e0f2c02890171a990cde1e58b4700a22c0c3fe800d16760cdc64c8c58866f1ff41e58336815b0f2c41a87b91696003459d8067055a44ac803830b00a60e0c63d89f30ada2cf459c80ad2fde0fba033c8351696003459d8067139a28e436b86d91f56085c2e286bd0e7620d45a5800d16760f2c4cf85d9167a15b44e68b3900ce0fbe41a8b030796238c58e8b4b15ce289c5f78833138a2d3219bc33710790f2e1ec85e707961fea1eccb3b001a2d2c4178b3b001a2d2c41a8b471606102459c804d0df22d021e5c57d16060e0458e83ef16960f2c5a386f916822cfc1e883510c3a20144fa88f11a22399449183d90dda2d0a1f7c57d07de20d4ad243ef8bce0f2c5a38b0307de05142428c5887df20bc1e583ef07963442204c4bb106a34421f7ccd30285004e6a18be500250f2e41a8b4b001a2cec5818b3f215620cc1a88381169a2c747a5861d299a27d44f788f118ae23a400983cb04222d021e5c203106a2d2c6588b450d7a30f439d817306bf0f4488686730f3e047a009c3d100260c842ff85fb0ce605dc29f811e866f2b9c0ee8037167e18740068b3b168220cc5a38e9313f239542bd856d0d250c5e4fa89ef120e23a42ff85fb029e054427284e311b61aac20442db914e1c6a161cc1716e508de11b83ff0675069e21f81a7088d099e55e87ad1bc5098e59191a116f109261338bb904c609243fb89dd18ae31cc158cb9d1e76160ca134267ae32347c0278b6d16fe2e7400686190caa2eec060883516b212345db42638492565ca7482631776099c5dc8d1f001a2dfa133c2492b2e) (q (ReplayFast.packedGroup 6 0xb7e0068015106a52a2164c1d5080e1102015c02900560c820d2c1a5075d0b165338353088e503c1e68aa2843703a45af41f781c22f3a0dec4e509be2aaa0d1c7f713ba315c1088bd28233080c6b2410d879e0c6a03cc3b9270a111c28181db0ded017e1a692f1249d00fe3ab92788067158c02f8b270346277467a8c570066205c01f8f6b10361e14768893e807f00cc01f811907ea01e4578811709f901e62d98033007e100c20280791746017c59381a313ba315c96e89e71caa22844ef8cb506d228ec0ee8cb910e221bc44981bd1b22023481b810c837b15645bd408d9b22266c08683cd269900fe019805f164e068c4ee8c5725ba27a442e803f16aa333440e8c9f17161e140468b3f03ee2bc42ac8079174628ec0de8b7a83ef045c9d18eb327ba36ca0dec369156607747928445079a0afc4cb81e72745023603c8ba30066017c59381a313ba315c64f89e910ba0da496e8bf913be32d462d8a3b05f2123414a8871011a2bc42ac8b7b13363542046c03300f22e8c02f8b27034627745fc89e910ba0da44ef8cb505f20a5462b848d199a2e2c40e8c9f15664b7451d812710f200244cb88ba80bf01e45d181bd15e20dd463881bd15e2077403c8ba306ea00cc51d8c5725ba017c202808d174a1fdc4ef89e713d2329c6418e5510ba32e43b3886d03ee3a2c86086f6811b00cc62b805f07ea06f401f8b55192a0b1440d8785059202341fa803f16aa32541868ae107c200cc08c81bd102e01e41a78ed705aa086c64a95b7050e01648ce883e8593017c1fa803f16aa32541868ae1037a086c14b8cf2858b315c02f83f5007e2d5464a830d15c200cc0de8817058a086c67942c59ed60a5e0fe93a284371564bae405f80664b740de8af1007e207c40e8c9f0436017c5d2421b83ba01e45d18375006628ec3fb92350d66279c4f483d31caa217422282bf03ef28649718ee680bf077403c8ba306ea0c343fe87f713ce27a44508e5510ba111422082bf151e0a5c472890f129e0f6c02f8183030e1a643ef8d1d0ad506f6186803300f22e8c09382c5167e04640de87fd03ee3ccc10d8b9a83ef01e45d1835d007e00cc51d8b7b17c227744f48c5717f2217496e8d031a16207464f82c91a8a18bc344862b122207da164c2c9110a00c406e81832f7900c605a80308593223c43688d505920d020dec07917460b1459f835d0066046451d8ba50ab22dec6cb8be1260a1acc0de818113ba4b0416f880518ae0f4c6818c9f05e10b16586842900f22e8c1628ba506f600fc5aa83cb14aa140c3578b0d06e600cc51d8b7b1b2e10bc98287f703022e2c4ef89dd13ce27a48d08c8318ae395442e83f50c6e40b4947881f05e329f450c8ea1153d0b161bd803f16aa0f2c52a80790066205c3bc883f02ab264497f403f80f22e8c18e840900f22e8c0aa8b27058a2e9401983fd0716205c51d851916f61fdc4ef89dd13ce27a40c08c5b11d6315c5fc8e5510ba39a479d8ccd0f0a3dac178848f15e200fc59f837b1d2e148c0ed857300e601d42818253087610fc1de86f713fe4cdc5cf443b87fa270421d88a70eae0a34852457386f60044a5194728a471104222869907720ef41df8a8f065a1bdc065850d0b35123e3c283fd147607746d584450d320ef41df82e3057e157444c8ba10ede1fba178c079174600cc3fb89dd18ae3cec73489e910ba279c72a840903020ff451d8b9b091e07746d584450d320ef41df82bf151e226447286fd05e1123e019881700f22e8c3fb89dd18ae3cec7b583fd199a39a45fc84090302277c0aa8b27058a2e94578803f167e3a5c2478b9d04824e8a247c37b102e3dac74b87850d8a283c24789bb173e07fcab3403f993e0c0401f800910f1146603c8ba30066163c3fb89dd18ae21d479d440980f22e8c01983fd193a01e45d18409077a0ff440b8a3b1ed6198432f86890fee27744f48c5710ba39a422282bf10e2266c45d440987fa319c9198f3a858b00cc1fe807917460b141e09235193900ce28c8ba50812277c64180330bea3242019c523164e0b7c5cd8519174a2e9c019840913be320c03c8ba316aa106c30a8af10ab2365c4028ddb0772193c8a48ccf275215ccbae95b725423aaa30ac033174e148c5938519174a10244ef8c830b920ee440285f58ab2365a019c559167e14645d282c500f22e8c2918b2705be2e6c51d8b7b1b2e1fdc4ef89dd18b6320c5fc8cf50c6e201440083b907a617d406592a1065a0e1c09385930a2a1bdc3d8888901ba02d405780b10b0a26e40198b8a8beb01e45d182c51a89158e5ce80790ac62e8a2ebc30107ee277c4ee89e911d62fe442e8d8f07360e74220843f051a02dc56345198a322e9a2e4c37b0836528c66780c506950c460ea83110881148e5d385230a322e922dec815075e09ec75445238ab2148a2d6c2ff1095148e3fe80790a4516666ba84a08aeb4e8c14193ba8acb45249d48281068905be321816e8ac71bc4586455988522c322a9c18f003915362ac95050d05149e0e296968a472e8c16287f713be320c6cb8d428a332c3403c8ba310621c0c5d04507a74609041418f1d0f3913c6923848717b5136634f8a2c899b1e7425ccc5d076d12c61e8888105f2527a246c2f908210166140827b09e2005c276931500b111f6293921688130b14204442980f22e8c38386f10dfa) (ReplayFast.packedGroup 6 0x44f49b38e2106a20dfc2668cf704ba07f41dc96fb0d7a074ca3a93b713ee246c4d49275186a5e9a009c04d0b02004c00a804d02de047c2bd802b04b200540b1c8352861047e0268163181e0134009801502c60f5c08f883524524e0c20b8c4f099a549a0ecd65918965d1c11241638026052a08fc0130482047c0a5c015106a36dc9008aa6823f004c02680150af619f40ff81fb048205bc0108835023e09649c48649096e203c3bc879d0af213fc2ad411f809a03d42c0828308f5004e3fe883d023e03840098033009a0cd40a582a30caa00cc07081d3276e28044c0861d10365b5c36f80330c3a03846cd89ef13f2315c72a8ec11bf62bd20a5c7fd009a052c3ee804d00661cec76789ef18ae15ec02680e103ae057694e8580829701341be814b0ec2491c534414b809a160469d93bb2bd21334649411f80261ff4026811f01ea1f742c0815d043a32c208fc7fd107a004c026811f13e6178c9ce82ac823f01342bd804d023e0df4b7685808247280c5038cfb1caa47dc839411f8026038401986550c3a0134bcc90c9023e2b24091411f9656097c62686b48027004c026802b81da303a009c04d2206004c6b0912a802700cc070814b02c63b3c4fc8e5513de27d4478804d2f320e2c0f281d711d2315c864861d23de18741e8802b00260764587811f1755076630e821116262b8c0ec835e83cb15ec02641638ffa3bda0aec04d01ea34ec2c0847b0401052e026873b071e074a09bc83303ed01368c5838b009a0054006814b01c2057409b816303ca2c8a0b1c13702c6462c0ae8e6306fa4b3c701805e83cb00540068b7f040a00cc6cb831c826f052c070804d002a462c09b815d001a081438780330d8a20f43eb80530f5a0e9c59191630dae0f441798f4726461cc439d8bef1d8e27bc2038d9713a9058e0a580e1009a00548c5813702ba00345bc82050066058c41e800d00a62c8c80381a9892244620b1c37f0296013400a918b026e0574731800d16f200cc92780f929a611740b190f121a630220b1c015001a2dfc07089d11705057602680150296038409b800d1612462c0198d972aca057459183651a8627bc4fd8c5711d221740098163040656e45c18cb116f90576026801502960df441e805319d217842e3805e8297013400a800d2316106c6cb8833170605744fd885d029616cc0b18b2304c62b0c9554163801a0f4487295308297462c02680151b2e052c0aec00d1a8620145618b228297013400a81d7001a2de48c588331706365c01989ef13f227ec4748e5510ba17fc8e3814916ca333c82483b9255504de0268015001a2c248c581370836365c0a5976903ae462c0068b8100663b944f788e90dda17fc5bf814911fe07e4169414b801a2c244198b830e0a1bb45b2866f16fd04de026918b026e038400a800d0066365cab280e1001a2e047748b83029619bc2ee897519d25784339414b801a317c57681dd1c3e1a4c1e8897f1646315c0298ec316fd04de1c5918b009a005400680e1040a2e045848a330066365c251811f16460df40298b7f12ea3b0c89d867314062df41dc8cfb2dda3154a9192cf249e542c87892e8823f350c1e8836513de19cc62b88e90f3e047c2ff85fb0026228c0a584e5040e211a026c835026e464c417918b009904de0d4816303ca20d403780c1231600cc30c815d105e03847b5881b05be3f4418d812703e21b842b8813702862ca218dca071caa18640708fd1068e41cc0a186e10ae22ca20aec163231620bc0ae80e083f3462c73141e5a316030441a8033170631d4597814727c5058e8c581a9018220d401983cb02c639ec824882f01c23dac0f28b8318ea4f8c59741e580a2516430c81e520ba1e3c91641e59036331c0bfc1f90c3241ca0b1c3cb231606a406080331cc605fc41780e11ed619f420c904902c61e140f280f9014e492418d8b7883cb462c0d48e6302fe20bc33e83cb01c2106482481630f82014441a834b069e1b543fc94c082c7458c36b809d094a058c06383b1039a0f940f24419a316030441a8033102e3dac02384090832372c30c8b090dfe2d9220cd4c7102e00cc34780ff0ad22dac5908a53232e00d44c680f92abd10264c1897f19f6315c5f5404797262e345bc891f008e2d9a0bfc3cb106a106420b817f1a590f6e5ec8b82879703048c585da835320bc0d480c11ba2360a1a3c6551fa22c848cb8aea8353030441a918b00660f2c33781a900de20bc070865523260b7c40d8a031d3a2d6c5ec41a98796177433780c1106a462c1a388350aea4e8c97d95e9035220bc3ea43478eda301c11293a30b0a0a0cb2c8ebf2bd245241a384a70baa153409643cb8182360a1d6c6191fa21e3c0538b668683199c451431d87a2350c3398e1f13de1e8c0ed8c57023e10d440f42f1893a29aa0aec00d002a00cc2c7804d02ba41243378f6b05e10c6e592891f232d0bc60068015106a01bc02888d303f318647228a03140e3a7467d8e550b2611940fc415d8b1e003400a804d106a0304019815d0f260eb463791510caa4f8c019415d801a005441a806f01820e2c3fa80331ed605740538e4510b6280c50089bd1d3a33ec48490990c3204dc2c98c170bfe17ec2368ad5164101360608835009a360c73184ce85bf003400a883500de2edc59586550c32465c57a82df0d5e412487281371035)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c5c1870516ca5c645768d1b1b2e46c45bc40a980822e040098067061a02a43a295b91cf902a61e8801300ce0be41ac87fd008228cc8c587f516fa02a40fb8d971a8639044fb89fb0406083412b89c710ba1af46b38447087e1cec0ed83ff106601bc5c188990fc902a62018dfe810b20d400a404d8e76136c88b40478502288439587c28083010400a800d01ea462c0268047106602a40428b7f0f7e332c2e193a3152a4bec61b813f1b024dd2042c0a901ea010400a800d009a011c4198b8300261b14042944c815303d40208015001a01340238833170628cc8c580331b2e004c033838b16460be46a183d106a65ae44fa89ef13f227ec72088fb11d2395442e80a916fe08dc0ad80df0ca621bc43888a70e3602c446d860303da115442540b191f60d4c17c80b111b61b2c97740df81c60d4c0e880df1e8207742b385610589037e0e580de83a3076c34a87e3088d072e442891310d9056e3b984010cc902a610187bf2b722ac45be40a182ee02cc0f684551096211445488850e36037c2008f24808f010400a800d01ea28cc8c580331b2e004c033838b03ae2de40238b2305f2350c1e883532d7227d44f78e4111f6236c474920d03da17fc2fd80b315761c6a023c0f500820054006918b1b2e075c009806716f238f4576804d0066398c1c0804707720f7c40289f513de33ec47485fb09b602840728a3d225243c40b69522814303d48c580330082365c00a81d7001a011c1dc880513de23a42fd84db13f239541ef8013009a11740508b7d22521aea050c00d03ae019c5bc8e3d15da02840b687310f5e36da050cf011706471cb8c8b64808f03d40208015001a462c6cb81d70026019c5bc8e3d15da0e04731804d0066512c19680e508c2117423180a113de23a42ff8149076a0ec413d81f9008e01dc23e8d2481430134020801501ea462c32280331d9e1ceca6e873100ee1f143d7852f21e215da026c041002a003407a8a33231600cc6cb870f0026019c1c580e12aca4b1c6818a03140233ec6418909100a350c1dc83d307aa2c8c0268e6316f217fc2fd88430292142c57683b105ae1bdc1c0842d114a250419681a101ca054c224810509d214ec2e0404d8082005400680f52316365c009806701c255946818a011906350c5918805077220f4029804d01ea462c0ef80a8809b004c0424041809a4e8c02080c1106a03d48c580330026019c050815b0c2e20541dc882f01c2100c681904114122174996843f05de1864584415b905e056c05080f5231600cc009806707161fd4070810d85f20d4c6818e7f274a37d45018a0110b607cc47889090bfe17ec05b81ab08aa212c454871b021a054a0adc0a101ea462c060883500661c3c009806707162c8c5928b2f105e03842c5952f19fa422c8d48a01140e26f4082844b121239549a54101905e07da050c0f523160282034c6c501c2040494c8a0113b1011e3e281f8808320bc603801300821cb48184041809a301c5f993a3105e1d94060883501ea462c009804101321494023815f076101064068bf30eca301c02680f500d20a04020815b03960ec40618556839720bc06088352316004c9d180468387442c5be40478892038401980671ed6011c08082f9244e5b52023c06723ce12442528047080633f2080cf6b01c2019c4e589d912be280c74e889d11f633ec33d907b12f246fc2dd90610a8901a607a918b0a9e118c39c404d81ea462c0098021050601a46038bf31d7e4ab40ad882f009a072a034c0f5231600cc41780e10caa03d48c58033050620bc070924b09b64eec97d8e63018220d494e8a0314023a7448483db0c0a0524ac8945127aa24f43ea810100d2177465641018bc21754255882081eb004c07a81c30f0a15ec2be85590b023afcac8818f029204044178bf301c242cc92582bd09b6430c500410181ea16042be810101ea160475f857b002a075c2be85592b2205241dc81d90e76200c4f788e903a217fa0ecc0f50b023afc1ee857b002a075c2be85592b22063c00e8097029215fc009924b09e2136c3028973121233ec4c081d90bc6179c2d087f909660cbc6d086db11e6454c83941d981ea1604ac8857d24963afc0c7801d012e348c10383250b610406ac88ebf031e04020e1c0f50d2104b6296851f0e6903d62c081d9075615f42bf895100e6202c0e18013009a153c0968525106620bc07a41d987ea004c033857d03e2160414192ad0af6081c108859d24964beca2893bb0a3a146c3c2945f1bd6038441a8f6b20821f5441286bb140623ec0ec82270daa4ce498682f6842316049568c070e760ee42bd8283004207c42be83f510920844a2f87c5025a20cc07ad6690d0e03d2108c01503ae3b1c07042078506019415a41f9883e107402041f18afa00cc060801507ea004c2c0857b255a0ee41ef890b0f0a013420f80e1103a2804641890903e2492c26d81d70c3a17ea0f8ccd5002901365189218802701342be8012823f0b4c0628071031e6042009c013083620bc08f81f11a923afcac882831462063ca048c930203212408041f18b02013208fc04d0b02004c41788330836047c0f8834f30163b5c6c2818f0b0e00720f8c0131066106c02681e522e60dfc0f8857b024107c6b5481c9275107960ff84b91dad047e009883300de00cc00a841b009a3acc120857b22e6) (ReplayFast.packedGroup 6 0x187484441958fae1bfc0dc8ba8830f00dc0c38833172620bc9074187806e00cc3288187032a12640d28c7515ca20d488c8014834b00dc01981dd1fda02c20cac651002603a45b88b2115d620d41dd81dd278600520c3c0370066194400980e9105e00541e0861d262e37945754185878e02c20adc137282d050ea188137906a005400681370af62dfa09bc835002a15ec086c00d2b8d028600980e900ce0c048de8fbb20323a12042c78f2a9901a62f18142804707f412640138026008c03486af28ae0106006814a8027021441a8015008201a435781d30026019c41980e1258e04fa042c0231b6e01a601187f500d207dc0428ba9106606e2042c7f500d207dc41980a1004656743fa806903ee00dc0198085105e0054b1980a103ae004c033861d236231d498b86ed021904562f18d3c821b02840118357160d02163fa806903ee0214060c00d0161021606080230fea01a40fb8c0d010903063fa8069026d02165bf8ba9001a02140dc40698046004c050804100ce205c2018115002a20d404980c128a63dac5018e9d19f604344bc85bb02b6272c034958b1d95056e08a8015018220d4011801300ce0be4608410d8142008c02081150026019c2018015106a030404990411ed2004c0338115002a06140508041106a024c40b8f6b00660e2c3fa810d0c2e056c050802317520964a18415b822a056c00a4185818220d40118c1082b7030441a80231822010404980a10046004c0338403106a514c50188fb102e3dac3fa82f9241635b411a885b14dd045600980670806056c5018a0911e223ec67d885d022a061c0ca81a505f20d4c62881850961069602081d30e76004c033840300462cac6698b01265a57b460a419582b6280c47d8cfb022a061c02081d30046347c19b8013008204540e9806702b6280c47d8cfb030e347c05084d10afa004c0ad8a03004623ec67d8115030e01040e98d1f014200cc0ca8bff171d06560098d1f0142019c67d86f30265061e006801300ce100c40b80a10046462c5198b7f040a061459195230082008c4ba918b0142004cb8c8f88822b04540adc0230026028402081d729a904565008c83001a004c0338403102e008c05080411002200c0c383d3022a462c4ba8b7b14662e045bc943b2bfe189c272926500061ec208aca011906200c1e98801030e0ee430b8bef134a280c4ca801300ce100c08a815a83172fb4585415b8c2e205c01180a100820e2cb6d8b2b165a2ca45928a230d465c1c12c95ff1642142424c86f7229e32aa08ac0a1004645b408a82592862160495080f108790456050801300ce31f45c640a18af6028408a8835002a00340119458822b028401192c8814304540504125802a00347c741159bfa0d4408a857b231600cc01180410026019c1c180c1002a365c0068a3317022dfc58486ed170620cc070897513fa55947618d050e9a19cc5008303060a0f5448481bd0bf5045609280a18142045400a41258af6462c011801300ce1fd4b8c80a9002a365c0068a3316fe2c2459182f90b9a1bb4bb481f6822b15ec054802302c502a641a8a84814300342bd8b0916ca008c00686f316fd008e08a80230e760284054801301da1aec23f857b01c736fc9e38c8f0489028605080230e760454020801300ce0e2c3fa81d3002a20d4049881523e200cc30b882f01c2195408640df952a467a050c041004602840e980150152004c033882f01c220d403780930066045432a881b141221741dc857b01be010c8558351080610fca8c82ef0e7a2c4a050c0230e76045405480ed0d761af423f82af044215ec6df4023814202a408a80ed0af6008c7f1848700260c2c2bf85811b7e0494071804102b620bc7fe96fb0349056e3d59385107904962be80a881c702a42bd80a9014204540098dd708fe00cc41a8015106603b454a93c7191e089c1858245211a36fc61e87e70dae12cc04b8525024a038c77f818b032a0eca071c1d701c63b3a050c0a9014204fe2be80328143028441a8015027e20044f78c570026019c41992c501c104fe05088350c3a0052050c0a1105e04fc00980a101c2045403380df00865cbc17c84031a5a0384020806f022a02a4009806713e60d4478b82272706488c04a8c4f0b0212bc3d540a184a200cc0548d2d13e60d4409f801503ae04542c7801300ce0e2c7108ecf0c3a4edc4fa89ef12364a8c47888e92e5e17fc17c8c5111b60f4486380a11ba904fe2bd80a8822b030400a811500a620f208ac01301523f3c0608015006e00cc41981150af61874020801300ce075c600813f0e7e1f645c8413fa76e25946018132822b03044198041006e00cc00a801301523f3c03380ed1a36074c9db8965022a04cc37c8c0082672b8c8f98b0a81eb1a3c948869281c727d447d801312be019c0708133237e0be426440df8026019c4af882f01c2010441a806f01260af450188fb0b120be48df8a0910ba28044d28cfb11e200cc08a80df23e6236c34e8af681bf0be46288b9117262bbc61a8aa908060a5455991e105822a4a054c0a9001a005441780a9001a005441a801300ce0384020806f0182462c019838b0fea100c40e8a031d3a0f6c30c8655021a2c0417b8143215902a60548015106a037c5c18b092326050ca3e40df815202c6417801481532c243fe918b0066004c03380a91646)) (q (ReplayFast.packedGroup 6 0x13c019801301d203840bf80f480bf02fc1be805300fa01a4789805f259e0494ade8e0282ff195430c8aed17060ff40ee8c6b03d903d6027803301c2195400980e902fe3cac5018a071d3a395407a909882ff2e0caeb8a48817f0df4029807d009e01a4099817f034a013c73180be834b004c142417f86fa37f2099c0151b2e37f4050c00d002603a464889f91caa2bb40ee81d70d2501f603e85e319d2014c03e806900a215ec08a813300d22a442bd8053002620d441780e11e720284a294133802600540a08037006620cc30e813313ea5a62099c067002603a447d8cfb157e392c099414183ae023a09ac0131e72038400a80e900ce0c0454880330caa3624798885f0f9901f62bd807d105e038441a806900a604d4033808f09a224c43828146826b3ccc1be81a50ff616840e381fb065d01f6029807d107a04dc03e805301c2004c0748069085600cc6d680150066014c070801301d2075c6c48a0910ba281c72a8a0319f6187483991ab2aba4414575408f81c2004c79c8a91011d02866f980a0821b0384009805306a20df409b8f3903ae023eb0b80a080fb00540348053002603a401b8033106601f41be857b1b165df413f81d71e7e38ac4c1407d80fa1fec2ec8833006e00cc0348eb1002a075c30e801301d25a641e089f91c3e39540ee80f518e901f6197832b01e200dc009947107e215fc92182a70b3a023a034d781070243c4034882f00f9039e5bf8f79263501f60298015001a04345bf4069802603a407080692e32347c1f580330caa04d40348d1f2e3220d4a95801300a6038403497191a3e039c1f58835008600cc32a8f2b140e39545008909140623ec74e83810c3237dc03e85fb2b86136ca50857281ff03fc0194135826a005207fc0e10caa004c0218f2b140633eca91967d0c321b849bf406981c20e04029801319e203fc2158f6b028233940348e6317e6285c96796f52279050600980e9002a5e6409acd9721e503fe678801301d203841c0805301fe00540eb8f311402320c8788ca1009e365c64840ff80263ce4033805319e203a40708381106a33940219453009e280c50380331ed63a7447d8e550666070c4c486191bee422c2ca86932b8603e406581cf0bd20502034c0eb14d9014e0298069106a03fc6788d1b1e66538c9d140ff80a633c40298069106a346c73d405380d21fd4029810081e71c8c6c9872080a7014c5858069106a2e4c00980e9102e0ff4079837d01fe2bbc31c81e126ca00cc7b589211caa160448f8dfa81ff014c034883501fe2c2a079c05300d220d458580f315de03feb8c8c0481e720d45c9801301d2019c1ac83fd102e4d9448e891911f6315c1f9879517e101a6029801301d20054006806901fe2de40eb978103a20f045778b9318da262c42e80f281ff03fc67881cb06fa31ec1b5883c81ff33c40e580ad907a00dc01980a7802a18745488067002603a419487cd260e3242049c015001a004c074951b1bd101a6b8c806903a2346a034d719002a0034029801301d22de457789f303a20d441be883d00ce00dc4ed803280a7004c07481d9012600cc03480151b2e00340298b83078232444fc89fb1caa21748e38b652e324aaa034c5b303b2029c41a80ad026a17b44178068815b16cc0ec80a7106a024c019856f002603a40568b830522186403380ff06fa18e44c18e9d1a2502b60ec80a7012600cc00980e9015a2bb441780e110c62c22056c0ad014e077c028817e83bf024c0198619014e15bc3fa8af31bf61024080417f812600cc05387f5020218642b785b314a610240bf8ed30b6d04d641a87fb105e077a056c1d9014e20d400980e9012600cc2b795ab0c3203d44c1898113163a7467d890910ba16542c985ff019604d41548471015a2c1a09ac1351cda5e9a053c093006620bc07081d90b66004c0538f3919fa12447318e1c83db1a5c34986192bad029e41780e103b216cc41a8013012600cc73181ed00de39140538a0301f233ec6498ef1288e1244a8941edae320e0400990d9147a03ac0728bf308c64ca4a8483e71b19024e0ec80371d9220f401b801303b207b4b8c8ec90126424469641ed83b200dc76481df01c215bc2d9801301d2078479d81ed140633ec7d841ed940e395450088eb140633ec47d8e9d0b66076401b80e10be615bc00980e900ce5ea40068c790b7637348fe91fb002a0ccc08284d9012606c457941df81c215bc2d9801301d21fd41a8838106fa019c79c8f3b060210345018a071412216c7658103020e3a7447d8cfb1caa21742db8c7515c6473419991fd24ba468c22983bd057507662be80132f0216cc074803303b2077c03381d103da03b455080152efa362c79f8983131633ec42e925f026507b60ef806700265e042d980e903da20bc0708d0f140623ec1f4803303be019c00980e91a1e280c67d91f32f0247720f6c1df00ce004c07480332f0216cc00a977d0c3a2a44b4c93070f99077ebc085b3197d0766bc085b3197e1fd40ec885b006615bc2d9801301d2019c0818af703a20a440ef80151e6647643be41df86020f0439f861d062e201a0ecc5b3197e00cc8fb896d1202004c07480671522363a0e8c8350397014c00a41a5947a351c92741958026219a042c08521d9061e01b8033002603a40c3895316222db45958af503ba06545db8835002a) (ReplayFast.packedGroup 6 0x2c9202ec0530032010c00980e9005e00dc61d8067265a01f45948b0100ba02c203ec0530032010c00980e9005e00dc61d8067265a0fdc0199013077601f477a91a3087e24c45878a1f05da0ba4417801530061874ba693f1222e1a8426e407d802603a40c2891a80d7013c02980190086004c074802f006e30ec595956b16223f040dc9734809f014c00c8043002603a40178037187600cc362882f002a3b1413f955103ae18741e393171236029c02781752f8501a600980e9005e019c1a983bb07ee00648098053078e18744ed866511f2246cb5c8e41222a31d40ea91a3251a07ac3688215067222e444788d480bb00bc033801301d20fdc00c95510849013e017801900265544509897d13e9010e2bd800d808200dc01980b1005e019c00980e907ee014c00c800d0c3a2e0c59185df161100be00c801301d20154060802f008601740278b7f0cde485202ec0531706013e2bd802e8087010c00c80690d8a013c00980152aa2014ca2280370066187450989fb10ba5e64bd386e12b91013e029802f21ca014471181428087014c606402f80a600bc02e804f00d6010c03e8b791ef202148248b64810b2dfc02780330fea4c5c6cb8e67020101f6017805d0032004c074807d0376015203ec00d002a00bc02e804f00661864029806b008601f4042882f01c23dac7e84085833201aa03ec00d002a00bc02e804f0066014c0358043002603a404887f50ade040485d86191e761b842b8406b805e004c074805d009e00cc04882fb0fea01ac0708f6b01263cec04286191406281c09188db1caa216c34d85bf20e501ae017805d0182006402780330026014cb5184c080bb00bc0358b790ade023c0298c29012201f4048801301d20174070408f811e00cc01b804081275d845bc408f8be6004c0748091005e1fd482480930c32365c48f8aed0776023c0804093805e41242f9809100a6004c074809317063de457683bb03ba1a4cb95898a8127412401780a1002a17cc00980e901220bec0298019105e03847b584eb0a56465c1fe84091436207c67e92651226245a048c02f00322c8c035c00d00d5023e1fe8fc6810b004c0748b8f15ea53a4b8d407d802603a401b8033105e421c00a402faf3200ba037ca0b0c0901ae00a8069905e0102017c01900d2014c5978b01005e4382034c0690ade00648648051005e014c00980e905f60eec03780370066061c0358115143e2c445718b15161e07740db869b2ae2236c6138d9f1caa247424f90c1158101be029801301d2038479d8fc5186101ae00c8051005e014c00980e9030e0454037806b176e32345d6406f95ea3234579406b802603a41dd8fd912360f1c0a5406980a200bc0298019002603a43fa8b8f164a2bbc5858b93010a0eec0fb8fd9030e247408a88f114222e32017c04100a6006400980e9006e00cc607904901da20bc00a8e2103ae1874b3d89ef11d2431400980e900a60064b3d89fb10ba55440178b011fb22b92017c0190026554402980e92cf627ec42e97a713f239544fa88f121920bec720802f18a2350410983f91511014e4198041832a006600980e900a601041c08019106a43c400a8069001a013c6cb8b7f16ca324401989f519f646ac09b8b78803301041c090f10082010c0298069009e00cc00c8619242900660298069009e00cc00c806f0082010c00980e90fea33c4073800d002a20bc07080ff1ed6206c12483fd14920eb43578fd1140628047eb856710b62d9c74e8ff319fe164c183830905e101a6051804080bf00dc019404180d220cc02f801500a60104034813703ae006400980e901c20504a9f810d1b12282442e954b031601ac24c8aeb220a2c1a034c053008250c202fc04100a6058a020c0530082017c1be89f3009e02a4099405f8082014c186805f106a20cc070833714f2024a02fc051008202b40488a8480830064029801301d201045d48af500be019c1ad8b1128b620d400a81d3267e276c0a2405f80820df40298ba900be005400689f316fd017e0298835270d0106034803300be014c020406980a610aa02fc5f300be01a42f18ce880d30df45be8b09026620d437c8b8280bf17cc029805f161e36dc41a88330269017e033801301d20fdc548801301d2019c1808053182a23e4641805f2642005202fc7fd02950066029801301d201a403e804f00be024c41a808f00322dfc5768b832a362c24a65968a8033014c03e804f0066023c00c806900be024c0d28619002603a40338301105e038479c86550666135c40f8aaf1406281c74e88fb1caa165463c859307e63eec3b98913006204a422784d315e9023e034805f1521006600980e900be019c180805300fa013c034808f024a0d6c00c408f80d201f4029804f00be024cade882f1ed6023a00cc05300d201f4027801301d200cc02f80670602049405f8093106a03d400c412580660d5457a40f580ce004c07483f70c3220d4180815b01ea24744c18125155e14e458a4125a6ca382c58340f591f6236c34d9676817f01f40348053009e017c049883500ce00cc3fa8aed1706575c0ee83c90201024e00a8093001a510202fc01301d2014c03e804f006601a402f8835002a365c0068aed078207744198e1f0caa038202fc0bf0026014c03e804f00d2017c07a9483105e0054006969915da2e0caeb918c81eb))) (q (q (ReplayFast.packedGroup 6 0x29c2062c5fb0c0606bc8eb40858c3a2cca023c085008e0306006980e817f0f540b240b18b7602e483788dd11c217fa056c04d18d102a65dd861d2c6d024637197e48117003458b8afb06e2022a023c0470f5e02a497d8a21012230741a293cd2752091452040918f5e011c0b6824f008e02a451087af02da00dc46186d7265e4c8c28d80908153011c0b687af0e6600dc895825300ea4c8c803404d990600dc0268032814f003401b8bcd16be3d9c0478fa519210136aa88a12808f00dc3b18047009a1cac8958253186502860069628811700345e68b5f18fe2bea026c00d010a603a023cf010e7602143d78037006601340458c1d0142029c02380a8814f013441880852475022e026873b1062021401b80330116029cbe980a9871a2f845a086e31685029e045804d0e7602143d7803700664ea420d8d490cee193c05380ad1d9e27d467d8ca70fee0d441a580f90b7602a2056c831010a0172054cb8d0dc6402a053c41b27d20b1a045c04d0e7620c404287af006e00cc47f86d70e56124461b80a7265e022c41681c50392193c0548ccf06960ee41a889f1247502a605480ad0b6e2e5c59e93b724c102b64b288df1906279c4009844815316046cb40a78f5e00dc36b804d0e7620c404280330aaa230c9d480a90c3a029a054ce4d16e9029e40089f5194e2f841ec404d801a1cec4188085006e00cc5e68baf1d9e27d467d804d0d362ee4053800d0f5e2b2c7378b94814f00340428baf0f5e00dc026869b17723074023c0470147215c00b404d801a20c45e680370066021439d8ecf13de23a44fa8e9d1ece2ebc3b08f010f5e3e1402687ed01422d2417c8b31248e028c416932f014e0a0c39785810ab62e1425382c2814f0ed40a4860309b61ce2051c34510563b82050d3a90aca13141a2404d801a20c45e6873b006e3d9c7c280331d9e27e472a89ef11d227d467d838b1e0205cc3b087af0e1e2e54565808f0bfe052405d804d199e491c0508bb90d1e16dc282849d268102860068b3115962e545e68037006606a436b404d801a20c45e680850e7600dc7b38f8500663b3c4f788e9159617fc0a487af009a27d474e8baf0ec22d2417c8b31248e0ec420f809717724d642c08b73182e2e1204bc00d3011024e26d8600809b30dc02692fa810b1ebc3ae8731010a00dc049851b0a8e116c27d40938fde0b3c8ff408f801a00dc0198acb179a3d9c2fd40858eba535a035c1d31d9d007e20d803700d60254042834f30160b541d783b70192063c00f408580d6026420d8037099a09f49d1806b006e026420d84cd05b2024a035c00d0836028c1d883b9011e00dc042806b04ba079402d80a1012e1e149d4834518a656a4aef40a1806e106c047808503ca45cc05183b107720d4402d80a12475028e00680370836023c04281e500d609740fe827700b60704062946100e645a40c69367294a028c9d4854b139e2102051c00d00b61eec9af845f179902860e989f0812f00345e68bc126e62eba042c2d3010a05f2048d6e10fdd023e006805b301e003420d80371d660b4c064808f050e0ebc0c7801f0a4e5f2c9d4408f88363acc02d803700e2007c29393a90f6a01a6006912080b701a420d834f00b63b5c8a482d500ce106c047834e80b7106c034834f00b607fc16a83a905a5016e033841b076e063c034834f19c6016c20d834f0122023c16e80938cfe4ea2048c41b277a0d3a047c2470f6a1b5c9d4855525ea022a034c41b006e01a425c83ae80d301a420d8037010a0b649d485cf0cfd0216169828700e20312034c41b006e01ac13e806880d750240484069801a01a403593a9011e0474042408f80d201ac9d48037083607948b9835103ce03e404787f713be27746418cf5012e2e448a98092812f03e401b91f70065024e07c8037100a39441dc8bfb199e1eec0e08016811f003401b8033149e2f045ca8f67159616ec4b28cfb12124edc2ff85fb0e9a1c5c4868e8b017606f2035c00d006e106c0f2917306a203e432781c9068a04841bd806b172a3d9c5988d4313ea33ec2dd406b806e1fdc4ee8cf50b762c948a98d5880d3003420d803700662f34034808f275201ac048827d03fe0d141a79173172e048407c837b23ee374c857406b8126025c0068bcd1632106c1a7824300d5025e20d8093011e4ea403480170aaa1b5c1634093883600dc08f800d011e00dc20d8099099a0b548b9835101f24ea43278bcd012e045c0494097801a193c5e6803715fa19fc6ed811b0afe365a049d11f172d023e034841b011e024c04b82d305b20eda04bc037018a01c40c78eab2291024e0068bcd08360d3c65187bb0f920bd45dd408f80d2106c01b808f01230ebc2a983b6811f003403482d9010b05ac00b407d85fe06f2034c00d083600dc04b809500d2072426693a900463c84420406988360d3c03493a925ea07149544069801a106c5e6806906ee3acc813406b8de22eea034c00d2f96008420d8fff069d016639980590e61019e006884080bb003491d8bcc80a7214c4df404f801a293c5af8bc102a205340de4043801a383a020cf5303ed00be006883e803300347394015801a20e2009c30122bd0036020800d008600bc0298019002603a401b80331876013c035805d0d5e03b49e3882f1fc6005423f95510c3a038c39d93b71236260478c91c700d2) (ReplayFast.packedGroup 6 0x29143e48423084202740a181ff8e0a047a0dfc135024a1cf407f4085803602140cfc83100d1021602680ad00361cec02f8f33054e02141bd8d770695031e092811d0236047c90f91c6810b006c026873b015a3ccc02f82a7010a1aec241846508ba586c00880c30c2e0cb41a880c7021a046c0db8232818f1fdc4ef8c5b0b262bb47298b78810b006c026873b015a3ccc02f82a71e661aec22e8d31018e2054944834a80370214026801b105209c42118421148a007c39d819f013a1b5c2308549037e071e73a89ce837f06fc7d941c5838e031c1a641bf88c20d0c120858101865ccc24494710659006e00d80ad8ba644e496993d1002d006e02680850e76017c00d82430482019c3da882d015a1af40cfc1d300b902b632786d7156a12449f48017069607140df8351064e0c8c2c08461055202b4259819f03a645f476f401b803e1cec00d94f50b0220b496987b528ba080410e86c326e2169a00dc05f054e0d3c00d80c682db04d439f8124810b021402640ad972e092c09040858e761efc023807b0836016464a806680f71efc399816d008e017c033821108c6021452283c3052201eca7a40858f7e1ccc0b68551277e13b4b2593252c361604038949880b7074c8e4404d822a3dbc6348085015a013482f890c809b016c0268b21022a3dbc02f87bf122a0b3c36b8b2513ba124493840a38a6a128449d8897021241bc2ff408580b6013459081151ede1b1402f80ed164622fc30c87f713be27744f38c5b19ea39542c980850d1e028c01e8b252322420c8b7853503fd028e02f805b022a013459080ed16463dbc3fb861913ce395404289df18b6164c2898909117e1abc0568b1d0a422cb47f78d3905a5021602f804d1642016c0768b230c3204547b787f713be316c2c98465130a3dea026c1151ede016c11e8b2f0f6a02143278f7b10622ccc3fb89df009a3074a9080a2810b04547b7836d047a2cbc042805f052e2cb408a8f6f14461a4c0ee82df16661fdc16389df1536442216fc23d254d0216042805e852f04540238701165d02b616f80ad00cd07fe30c8115117e2c947bd824b1ae247ec0e8c4a101ba223449d40ad85be074402d81151ede0b7c16789df015a1efc4f38e5518b62cbc02f87651d6e1cc41788b210ad20a5c591857b0b02443c0ff86dc852f163c7db9497164a0a5c36040ad965a0b7c597805b00be316c48489a503a202b439d823d16420bc607686bb16460b762328d5c815b0b7c59787f1022a3dbc02d805f05ba02b459188bf0b260bc40cb84df08de3dec3908b210f0a332a178c4650d5e04543808b212d1e2ff435f82f302e63dec17842f389564c3c9d142f1816a376c2fd80dd09ca222c4978476815b016c16f8b2f015a045216ec05b05be0b7459742ef934a24243f88727072e180a16fc83100be0bbc5918619022a3dbc16789df1906011c59687f116663b3c648804d0e961d3400f82df16390bbe08a8f6f059e011c596805f10622ccc2bd82c6810b20c404242dd822a017c30c8b23015b03b43808b2080b7045459598151822016c41881151ede02b4599405b965630440238b2d022a288c02f838b10622ccc02d82dd163a1d340428be113be320c40283d5159e22944848d391fe60c140de80c485bf188c08a88bf0fee277c62d8c831212294469c85930c6e082a16ec05f022a2ccc7b780851aa90b669d18575265e3afa16ac6ab0d52316c48485950b26065c169c5ff016607b2163ca23164a3dec16342cf8fee0452163c9df07de1d2c9db42c3a2fe103a160cbdd02520d640a141798ca205e215ec66314a50ad6328911880030bf400040bf8c6602fa02cd2fb00b102663e48098855b17cc323401d8be60072154c5f30c890a9e2f98e62854717cc27f42918be613ea143c5f30a0105a62f9867c806705a401942858c0e00ca13fc63f006509f6306803282c30584019416782ce00ca13bc60b0065099e304803284bf18ec01942598c7a00ca12bc4f70065094627c8032849f13cc019424da43a00ca124c5830065005602f8014848f198c3c841798c3205e2105c0290cf10006000820a846b1d741334225804236fa05ec61d017900de01b85c8842714344a3404b8e82012a108c5d30691026604c8a36840f00a4517420586f626ea0fcc89f099500b60168a7683e301d4bdd41ed805a29aa0f2d393023907863db88c283bf4e3408e41d98ed25e820ebc36f0b010746a0a8114839f54e40fb41cb88b250420e4cf6f0285070e09281c182021bb40a141bb83ba0dd434b8681088d003600690808273003409c41b9801a4aca0dbc00d159506be0068ad2835300342f8413b801a04ea02bc00d00ad02060068080834b003435c4199801a433a0cac00d0ce9063e0068f0e831b003454c418b801a5d920c3c00d2c450616006968482ff0034ac4417d801a57720bac00d2b1905ae006907c82c7003469b415b801a17aa0a5c00d070d051600683888287003458b4141801a293a09bc00d0bdd04d60068bc0826700341c24129801a2d22092c00d178d048e006883a824300345e6411f801a2dca08ec00d1729046e0068b84822b0034598410d801a2bea080c00d177103fe0068bae81eb0d748dc40e9801a011c41d40e7a5ba2b1443640e38c5a201470f89f513de07740ea8e9d19f6315c64d85950b76420c68180e1958a)) (q (ReplayFast.packedGroup 6 0x18b43fe8135003e0dec0fb81891b321e7c073418b8fe20bec9e740e1823a06dc07085ba8313280c5008e9d190638d42ca880506260452055cdbd1f7d025613f824d2c8e4a8203ec655247e206a000c1ad00fa000409a827103ee1abc0c587490e8e1a740a080ab012a0be417e82ff02b2280c5008a091d3a33ec4d2885d03120c4c18780db01b2081c164843f10a221a437b89ff112a235c0848c4120a61ca408e84e5049106262ca862f005a165a0acc30d0282207496e8c9f103e0bd410c87a1059e195437b88a713360aa406d83cf02b2062448d40958e7604d43a387490d5e062c138800100fa06b4055858f043607dc08a92ff0636025467994b71c3233cc065873b25fe185c1bd81291d1a280c66692c504ef092408e4219903a1e841914095843604541f0858f0d5e025419281910432088c03a82ad04ed08660c8801d0432096403b431b80fa086c357818b0e764bfc09a87470e9209c400081ad01560c6c0fb4325876a0b5c0114323a5ba327c438431b87c2185c18d8c2112b2315c087881e8637185c32a97a5103d025604a80230b9502ae10d81f70d5e04d41fa817f01560c6c08a83e106f60c7e65b92528637050417e82ff080e101418d82cf10da21ac43886f71156266cb3980db079e316c74e887b1302056432a91fa86371e7c32f881b1406280474e89a52ce621a437b88d7108a09bc2708c2a8157101c20283f50b1e086c3578141021a0c5c08a80d905fa0bfc013899b0c5e21c4016879f0cbe02aa013c407080a465c01386550cbe1dfc0ac402781b20d9c0ee8407080a465c6a88cbd0cbe258401383cf10f90c5e1f09253192a5d749808330835b01f4000813504e20c5c34e91130c3207dc32a87490e8e1a740a0859511b625cc2ff817710a222ac46d8973140617ec2ff87130166054c0d68824862f000409a827103ee1d243a3869d0282092408e81b711b6260c50192e723f61e0c40d42a9822a050440e8c9f05ea1e8416786f70552582a17ad2dd13fe207203ec27103ee0bd403e42f784da015a17ac1b705bf1954124407d8e7604d43a387490d5e062c138800100fa1a7416f42f38c32487c6fd42dfaeda07da169c1430dfe19bc08f42c78b6a280a03ec13500fa020a0dfc62f1f2d020e04b810080fb0bec08a838b027607dc34e8141010606fc5018a07141233ec72a885d021e01f41bd8249049a047412096a480fb07dc0868dfb0c2e20541dc807c837f3cec087c249036d020e32a8f3b0c3208f450040018236000409f407d9b5601be1b8814280031abc0c5811b026a09c40fb87490e8e1cec32a806f037e0b1c2028823140e3954087807d1bf60adc00b81f70caa10144118a011212046c504885d1406086c09a869d021a000416992ff07c24be475482a50b950006086821b023604d40a0800080fb07dc32a8405104628044848a0910ba281c72a8a030436046c34e81411bf6043416f800185e2045414b88f10d3a00045598851115601f404142f187c219aa16fc10d023607dc29282d325fe0f8497c88cb24a50b4e0948655274a0452087c1f70caa10144118a011212280c10d81350282185c30f92ff10a20454455861f0d3a020c8a2807d80fa236a041c0830c0a043c46d42c7837e1abc0c5811b00de086c13881f70caa04d43a487470d3a050439d82c709c6206c5018a0111e2269439482d30c2e187c40a92ff10a221a41dc81151116235c137800905fa07ac18c9123063d0b4e09a86551036280448484e30bf50b1e0df82c702350b3e0ed81d515450b1e357818b00de086c13881f70caa04d43a4874702821cec1638cc90cd10b1e32a81410c2e187c40a92ff0eae0ee4438840703aa208c1548da2837f1abc0c5811b00de086c13881f70caa04d43a4874702821cec3cf87a10e2606fc16382cf0c02185c30f881f102a4bfc3ab8a0907720aa4438885d05910b3e32a890929010b1e38981f70f421e7c32a8141080e27fc37b861f0c0224244c08668837f04d4389827103ee1e843cf86af0316046c037821b0caa1d243a3873d028205240df83f5080e32544ff81150552239437b861f03b60f3c0bb85fb12e625dc478885d1bb24bda0dfc1f70caa050439d881f1402281c50489091caa21740df92ff0c2e19a20dfc141022a06fc154c115052f0d940a141bf8caa2acc3ab8871059243bc2fd406f84e207dc14b827103ee0ff41c586550d5e062c09a87490e8e1a740a0873b11d62424167806f0e320b4c30b85f7102a0ee41cf406f84e207dc1fe8655028204d43a38749059e208c50189a5121223ac1c586af031606fc34e873b0e5217ec135826d0c2e187c0378605102a1d5c224814f072e0e4443882a9058e14c4008811f050e308a167c9090caa1e7c3d08713059e187c3ab8871029e1812169c5ff0486451a167c79f0f421c4c300814f029a2a8a163c7470e921d5c34e839b073a1c64135826d029e282c43884690926115a154c1f704360ff434e811505f60aa4475839b0e2a451a154c1f704360a5e5008dac84e31abc0df88310315090e10d8307009d08f6484823d09ca17ea11ec909121a17fc1838a0a8423035c01f42018c2e204461040858f92021436b41c7a83260b2042c549038d006e00d8085148a108421187c910620804108809d3059084600d8085040229143e4842108460e62100c831024a) (q (ReplayFast.packedGroup 6 0x22c08a82f90252050c00080ff0282031406b802b005e04043eb8157079a0f3c031415786e20774b3280d1080a055c4bf89190d264b940da89270eb5055e62b86f30b19035e08a837103ba050439f817d0526350c33289f513de27ec203889d18ae2174644858d088e29fc43840c5821a07740fb802b001a42cc9d3408b8e76140c28885170a161d2c0909385102a097c32a869521ce17ea013c003021a050c1b8803703ba000409a811b0116045402a80d9018a009c28885170a2a3302062c29d053e336c9724027805e1f5c0fb959305fe0504031862f004e0562045c00101fe000c08d810d0e76022c10e86bb08ca026c11986190499026e9d181b6811700049ca80fe806f0004045812905f2045409d830506060c04001803700be03fc09a814b022604842bd861d0e961d3439f810d03ba050408d80c51c6a026c0ab898101ae0e9451441139e660f84053c32d06565d74192408b806e15ec02f80a70ca6195c01b8003000204d408d8619022605ac3fe801f0116086c184830719220fe41c9805713de1394474860282d7006c0908831038505960a186ed0249044e07f830d028a03da053c0370af6029a056c1450695029e02f8003021a077408d82f30c3237ec06c898113160454484885d0bfe17ec0a1814906e24b94121801f0836325201bc05f0006043400080ff0e7604740db8037023604dc17986191bf603648d8898302523a7467d801b0b2616dc028810108ca124424c84d5023d00de086811d036e00740568f33022a0be40948581271200840fd81450389007602f81dd024218748d88e1f02520f0400f821a8007000407f813502821cec001811b006e05ac02f857b036e0074090801f0e9a187410d80a706120c1c1e0816503790076056805f083616049c4816f03f607f440a834f076e0f94089801c82d7000c08d82070af605aa103c0030236000407f873b19a505ae08e80370006046c0fb816b026a047c0558183981e0402056c21b05f63ccc08a40abaaae302a01bc0030236000407f81350e7604a417c8303060a045479981210e9a1d2c6698123023e04840a0805f0af604740db80bf0f6206f442580ab011d000e01b80030c320922001c001040e048405681f7006e03fc09a818300060a2c3a1812504324c4c4ac8c5705be207a10cc3f502fe045c8d0834f0b8a43420c1c5110a2a164c62d898105be1a3a00cc25d270a0eba001c1f7024e08640ac801902821d6c03189af136a26dc4d9892703b60bd44a589051406281c5048e9d1caa21742ca859323f628a40c186610cbe119c220844310e2000c173837882b307dc0a082fb05fe00bc3eb815900c6280c74e9672843307dc0a083f507fa05fc20284072342045400c82ff05fa1fc43ad8063135e59cc467884513fe21b44ac826f09c2268c3944207815a06263fe8122815b00dc00080ff015a081c08a8189000202b4103811500be050409a87fd0c3200dc07f873b0716007c0948303060a03142c98465184a4e8a062c74d12b23a7447489f50c6e2b3c0de88a50189081e3fe87f11c72055617c821b003e04a2056c0370b1e000407f873b0242055408a82fb05f2086c094841b106202b40e1418b8dda04020aac155031304ec0adc37b01ed055602f92ff0b0a055407580e5055a14a4612415587c2233201bc1270fe2000407f873b023a06dc0c48121031604540aa81f700be186401b8e9d19f6164c2db85bb0162119428a916f01f230940ad8129060612fc0f6415b86f6006c927403780be186408a8127026a050448e8973130617fc2fd91fb0f1602ec389871909ca138c01b821b0276090c18083070726006c14c928300ae211c08088b1120608bc1bc4037817605041c583e102a600dc4548003025105560938189031604540008121036e047407f81350e76056c5018d0b1e763674094821b024a05542b9415b902e04840db811d024e1cec67d85bb0172056c97f82070c2e21844bf84b501c1056e05c80f9023a075440b8121036e163c09380ff043604ec18083fd1e760dec2b980e1141247ec42e801901fe0504092806322fa0a6414f815b152a33b4221420799f616dc29a8e9d25fe185c01785931c2e1f5c8b782128317000409081b7023a03fc09a81410e760c3417d92210436062c4a789af035a049441881f703aa1d6c10382191406282474e8cfb10ba16dc29a856b097a385c2cb868d061e4b9210cc11d25ba333440d8ac507ea00342c686bd097608946f7420785f20bfc17d821b106207dc07081b7023a3edc3478acd0c2e20549c2820719f6280c40d800d049a45f4112420785fe0bf417c81410b76042444888471f7e3aec08f40e1823a260c4bf8cfb18ae326c33680e083ab144428b85151faa21820d6c7430e821bda0c5c2f9036e047491082ff05fa04840008135028221140c583cd05321d0c09281ad106207da0d6c1ad1232081c20381d50885081e447810913fe42da0d6cc571936039a0c5c2ff05fa06dc08e81410316017c0fb801900c6144428b903519d62182031c063136e1d6a0c5c619037a17ec4b98e9d19f645bc2c94189836e047409a81410ffa1cfc3a6874b017e2b3c03188510f62255c445818b0436062417c83d10252038c00f81f6831318b405f8127028204540c48129060a000c06e859519f2316c24a849b130258920c4c18b0436) (ReplayFast.packedGroup 6 0x494c0b083f5054605a460d8cfc808720c40fb810d00de010c049c3b907c2086c6d5891918ae36b409f40439e66205465980f1035211742454037847a035c387812900de20c43af81f702fe09c407780370c2e097c754864310224b1432a81431406280447d89090126086c0c287ad266e0a94021409384f607c4818814901264d5a01bc0ef02524bfcb0d88150af604ec10d8251077204740db9175081a280c5008a071412041447d8cfb11d6395442e833b1d6a0e6c220843f03de076c1468037188909c641881f7021a04a44c3802a81af035c0fb826f906208f6799806881af035c09484031e66066411e861704be3aa49628655140224242bd811d130e499408685ff027603bc0a481f0847b04a42bd811d130e043479980ff047a203c3f3858125f2050c0fd86d90dce040211ec135025215ec08e8d0b140223ac5018cfb11f6261c08680ef036e100c0a0806f25fe586c40a813b0436140c12883b9237e047c75a839b1f7e07bc1328a0b027d01be037823d2c11095e1fe908a847b08f432080ef04a201bc799833e84ab0dcc58d425189022f2a11ec06f05820044335960880df0b047998351047a03e40378a9d0cd60abc122cda1069908f6160823d02860dc40868a9d01de19ac2f282af00223aa466e423daf9208f40154243902a03c4659802e847b07dc1a8813f21160fd41fe821b07c20c7a037c06f021908be32b8870844b0ffc15c4221824a03fc10cc6f902850116387800102821c84022872282db0ff4412816d14020994bfd4107845a041a10bc7270e461e7c27342118c463e12103c161040a3d24019420584a21cc20f4c2810f8e1cca0c4c7c1031107160e2873083ab1cc41d381c5849e01da0dac81b1b8a1a3a083c107020a015a0c4c2570e6105de9c283b082e31b5cb7081cb0fdd02763dc86d722c60274a4384ad276505b61fe8825140224240cb823c82cb0dec52a413d8f12298a097c6a32dbd02fe47488ec80c71c140a14027822e4e8c0b8980b0fa22914416400180c604040008164800717ec2ff84e508ee05dc6b44001826a018c08086a3004e07dc02f8003000203fc39d801d1062048430e80bf023a06dc46c88dd13de237c4708c91100a46ac2ff821b0772047c0a4832520ed02fe2bd801c813717ec873869280e3052c196401d804e07dc00e88310241007601381f700be046c30c813500c604043518003000205043fe874b00e204740db97232ec6007405f813d115e07a2038c003004e07dc03180710fae045409a874b0e9a1ff401381f700be046c30c80630006000407f81410e7604bc00f821b192227d44fc8e9d1caa026c0b6810d03ba37ec2ca86990ca608420b6c37b2dda0812097c74d02360404351814111ba243416188e111f20f545678129023618640a08143058208c41598237080221b4549957c8137046c0a185b30ffa017c30c8335003e086c64889f513f227ec74e889d1caa21742c9878b08ca3094102810d025e382429b8dfa80e3017c08d813502021a8c1e882c280c7000407f802703ee1cec03180710d7a345c3da86bb0dae03142a4809a818b085c2e2407180c6000407f802703ee1cec0b68121018a1af402f807103f636c46e186d91872051441496d280e308842c0807500e20ab4bef40c58252009c0fb816d0242018c08a800101fe017c39d815901da1aec08d86bd08ca1864101859312c223d467083b907762054062821a82b3047c0a187050249018e00080ff004e07dc39d830d0036018c042c6bd1a2e1ed435d821d048a1b5c04282d10fde026e2638fe080c7009c0fb830d0036000407f805f02da0484799811b0c321cec031809b2746047420586ba80c71cec0ac4027800203fc39d8063022a009c0acc21d0d79009e0008003026a009c08d8063022a03fc39d86bb08ca056407f873b0c321af40b5c21d049905662c98959274606dc0ac415787c24bfc192899103220ab206bc817005d018e40b8063005d031635e86bb13c614a440882ad03220ed2031c0c5000204d400180270286035c16f814301ae046c0ac88ed02ae280c50088db12121c5c0b585170c5e018a0b5c5fb0491055e0ac88ed12fe25640a1811b10361e143888ccb245e047c0ab967300c65c8c261868e81af1f5c08d8141023a06dc0ea815912b225fc476967300c6164c06b85bf0d1e41b440d8ac50b1a12f43888c2680c71f5c0a0862d14ba018a0accc5711b21c4440d415781fe1cec28184890d7504c69d18db10ba23aca06bc141023a06dc56b40d1836e3ee2062c1350006040435188db14063b0c0878ec0804f0004013810101fe1cec669811f01171bcc0a14027804e048400080ff102e1cec045802f14724e1435d85a31029022e10d8f33022a0eec1fe80ed102e00bc86882030af604746078ccd058e04a201bc11f028204747df8feb141500662818019202100ae2bd811c804f205c0c44003800203fc0018027006e3ccc0914003804e050c01b81f7000604340ee87f1026a050439d811500aa0bf417f821b0116031430b802b0202035485980d081ab0ee41e88815024100ae08a82f90252000407f802b004d03461b887991d8259940688a0314022824202889d11e2269442e92e5088e035c06a87b10dee212c467886d04de138439440d78262095419040c5826a000c08681dd006e07dc01380550436))))) (q (q (q (ReplayFast.packedGroup 6 0x36b45ac8b4f235618a203dc00b005e1dbc669807a819f033c07d812a80f704fc01b800b1ede0314017807b0af61dbc0b487f713ba315c67a816f02ba083c3b7881f02f64a741fa83e307ca37bc7a8415d82de1fdc4ee8c5702d205745de416f8fee277467a8c5702d205bc1038ec3041f2ddc8d58b98840f2e446a58b6e82df1fdc4f38e5513ba33d462b89df196a05a45de8a43176a2db45c792dd25aa1e7c7f580211f7e2b14556886f079a04cc18c8203271104ce17e85ac81bf541c5de407b801600bc01b876f018a01ec85040c5806e3dbc00580ed005e28e4868820301be022409f876b1ede2d8c32a87f713ba315c40d87850db21b5c7d580c48113002c3b78e4921a228e40768037181e4e1440a8ea902de0aac15293a31bde172c75785250111037e005802f0ede1aec51c80371ede2cd406f8b1f07fa1fac09f40df801603b401b8c0f270a205432185a90b5e157c09980de83cf053cb8041e387f244420dac84f0d5906a616786990d2e187c3ab822e83471a4c34789130ace0b3a005c19f0015035e14b804c8043076c30f8d148017008400580372915002e01080d7097600dc0dd90b300aa002a0c1c6e316b105168dd8b2a804301048598581027e0e2c06b84bb006e002c08a80ff00424a74141802f14021d7c0a2890924964eec09484db2bd218140a49590804300dc06b84bb071642cc00580ff010600dc06b84bb071642cc0058115027e06649d281290b0205bc01082410442078414386d918464e144b5400b827e16040f38f6f0c521fdc4ef89dd1212315c67a8c9b158a207c40d866d1de216ec438886f001610c4423893901721284367890c82f7207c1fa85bc828b1d7c9d2816325f6160207ec4e509c6015a01ac03501f204241a581270289002e005845102f5035e01b813f01ae068c0dd813f0b023dbc31487f70352277462b8cf525aa31cc77887852a92124424c8db329d1035eb93803701ae045414b80d70af6047401b8115023e16040f390b3027e03f40da8a0319f6352c0c141b5827e160496a929d181e003207ec14102fe04a4666908b19fa0be40828a03140e282424a88f11caa217442582951fd62acc3d840d78af61604859813f006e3dbc3fb89dd18ae4a7463983f50c5233d401a80f91de2124496a878513ce395407e8d2d2a4e0d3c6d98ed701ae5b6440796e10dca078c0da41cf98ae36b20ddc055043506a67b78655213903f67b787f713ba315c07e41a3966a07dc0e78b63176621641dd89df0346259a0b0c20702ce1eca07ed5b30df60fb2049c6fb164101ee3778b2a80870864092403780f600443208f33006e0584021403784de00da037d16f014500de09f807b002206a42bd84bb1e66140c1f083b9006e01bc3fb89df13ba279c4f482231212315c67a8e5510ba083c049870f01fa00bc5b18b990fae0fe4a9a816903ba3a9420986968127315c2bd809317662d8c5e2802f0d3a308c0b488d909b60e4c3024093a5aa024c3c288190eea06ea11ec3fd2a7654fa0fdd4db2a7d06a62bd81fb00f6004428183e1077200dc037858103ce04fc3fb81a90e1e277467a8c5713be2424111820f047a03f696a83fd01fa150c7788b528353277467a8c5703ce088c10781a9047b2d8c5bb8b9907f219448c891f71f7e125c0fc41a987ea4b540d483fd10323acc8078b52844727744f48c5710ba36a4107caef15d23f0c57f40fd880e10141fe887116a6249401a80fd12dd07ee03d8f3307c20ee401b806f03f620c4111820f2d7d088e6a786f50445083ebe689e910ba083a111d51d16b9083e22086f52f7107ee03d83e11e720ee401b806f0af61fdc4ee89e918ae21740fd8cdf15fd07ee6668da915dd07c64648a3122f1075e148873880f709bc01b806f00f619ac97c8f332602075c12f81f10fd601020f8c3f524a63ce20ebc07b25f23ccc01b802f0b0207ec4b581d680f7169403d802f1e6600dc40a896b0eee0cc46d081d78db24d7a03dc57b00f600dc0378f330486185c12f85af0b5601447a987f713ba279c67a8e5503ae41d477841ef98e6198c8ed41d782d241ca0d4d53f2a7a31ca0b4c6510caa2e6206bcb6b171a46ac5d4409381262e445c98fdb16a5024e33192031e7653945268b5c80f73ccc021c33f006f01bc01b804301260ee41f0801110223ccc407821b01ae15ec240811d02c205a402f8831036e01ec2c081e7020204340ee81250282050c7ec823f123a1a5c67d855d0b6e1244bfa4169802220440b0810d0af604741f0821b077207dc1fe94ef19990586077825081af5f2410d81f707fa15ec08e81b7199a280c5048cfb10ba36ac0868a9d06f616042dd81fb2bf9024e1378043005e1d7c0eb88148087010c6bd8069008600dc75483e70cd604340ee81431af603fc09a825f0c2e20c40fb8655012612ec2bd811d0f2e1a4c04d898312fe13942718cfb18ae3bc47618ac50b31024e37f811e808700dc0218a9d01de0bc41bd866b1e6615ec1578011023a094408f8093024a1bac0c14093843600dc41881f7027e095c07c8244808708f4086806f106207dc04980431e6603fc25d883103ee1f5c08681dd026a00dc0a088150eee32cc3ba817301e20cc40a18223260200842bd811d036e058410d896b0fda035a0b0cf3b140628145038cfb041e395486086971d4a00fa06bc79d076a) (ReplayFast.packedGroup 6 0x3c01780090ede4bfc30b827f04b2059403b9609043e1fdc67989df0196316c2ca406d805e1dbc868816b04063dbc3fb89df13ba32d462b803500da206c79d8ed3010101b67bd8d5f2a7500d635d824d04820f140fe8db10db2027475680fa805b003c01680348073256c5de4035969a2f844ef8cb518b60d7401780090ede434435d820308ca00d459a926f19c100d62c98039044500b6007802f00121dbc86886bb040611940168f6f0fee277c4ee8c5717f233d41248cb518b63dbc96e80351a06206c56290fd163a1e7c8298d631c5229c201ad2dd196a196c32f856d1ef6100c52882f91bf221e440e402d805e1dbc35d846504920b043fb89dd18ae277c0168f310e9e4bfa016cc5b0cb6164c486861725fe46da007c00f00160024993800b171200bc868816b1ede1fdc4ee8cf5049209345bc8db10cb62fd2007c00b17122cec1ae87f713ba315c685907880130024005811b001e07dc09a80ff033200bc00e87d7005a186432a8135028204040068ec31f721b9403e8a031402281c4de80bb1d3a269472a8f810b2613bcb83878b0d1e11b401f81f504c2015a016c00b023603fc01283350c3207dc32a81410d8a00b408a82d3023a0af42db80b1006a280c5008e9d228a24246428612806b195496e881b158a1e7c138402d8016046c30c81f70caa03fc01787d7061a00d45018a01140e26f474e88db121239547c08c850b2a17ec6fd80b4804b18640fb8655028205fc094881f0666280c5008a071d3a1b344848e550b2a22a42ff878b0e35003e004800f0202025c07f400f82ea00240cc8135005e002c00e82490d8a07dc07f800b023600bc3eb811d03ca04540b793a5001e2594500866d1036207c562879f07ea02b40a181270dfe29ea007c11d24424e940a08c5b196a2694486913f04a23e0417f846d08e201b40168133001e213c4228847128a2684462870b042e0d941758261004a08ec2c880d908ea038412d8a591936231a0f2c11d03ee03fc00580351406280467d88db134a16dc24881e51b6209320f2c49103ee414c05c86c5028204a409d830307c2050c37f8a150e4e1c8412e878524a6172ca0386dc82eb0024087416f822a07dc0bf812903720be448688d9123628044ac88ed052a3e0415440359a0604a479d881f04360fd40b74009808200d400481e5005e1f5c005817516fa2eac30c87f704af0424106ca031402281c74e89091caa164c2fd868f089a138c261821282eb05d401a800b005e0794004983f1b5e1f5c34e86190fee1bec1b481091406280450389bd1d3a236c4848e550b2a3dfc2fd80b58d1e02d4271856b01ba22344ab41098c32206c40f84731e761e7c21a88a30d26229c4c189811d3a03e648485950e3617fa01ac00903ca277462b881b13be242462d800b08e63cec01a8b7d175618643cf82570b2900d64ee8c57001211cc0f2802f0fae002c01a8b810c321b8c4ea403593ba315c562881b13be242401787d7152e1e7c4a78035032e279c72a89df18b618646429624806b277462b8473158a206c3cf886b112a3b0434e8d031e76207c1fa878519ea277c0058b7f16a22cec0b7803504de0cfa01acb2316762de47948034811b2114942859680134d7c0f280f9050604240f2828101f22eac141800b13ba315c79d881f10362b1496e8b5707ea1e7c0b7824916523dbc435889510e227744f38e5523f633d44ef8cb5066a28fc5c6808d20a6049c53880091c522c3c1068996850756cc4f08b4081f30a040f2828301f204263fb83511b86093207cc1e505020a0c12481e513ba1b1401787d701f22e4462b881b158a4b7464d805281f3277462b8f3b19ea002c40f881b158a4b741fa879f10d621c444a82871ede023434e8335024e4e4c829935d01720422046c9df18b631e44ee8cf5066a02b4592808d15dd02b682980f901590a1e0b797c485070924141408d93ce395445089df196a02346fd4283805e1f5c14186fd17c22c0a141c9dd18ae56c44f38e5513be316c4ee8cf518ae1a7440d8ac51a064b7487e879f20a624347c080b914e21bec0ee858d0d2d0a06005984082df0f840b741e58caa079213dc4031cc2565a0f2c2490cb60792138c11b0c3204748cb82bd14f611c4123426f895611e212fc7650e661cc44f194971ac9095e2ff82db114505b68fd86f70c564352022c1350d460ff4000814102da451c4128625060e0c2450089a5008909464c78c5b121a58ec35b42458dc62dfa121c6252cc508fe2088a0c8447529c5b141e583ca2e32110c4e500ad08667b79609291e15cc0398bfc841f332c9644207888a4b8422041c58a6a14dc125407597e6056403a961a834b21dc734416fa4a60c5c98092de82bb0f840b7815d27460a0c818417b911e21b41ff810882df0f84283415d8b864e8c2928283275505665f981c4818b4bec9d1405380a61e9a044c0b703561c9203dd3a325420874075814b065500de10f9276801700dc03d800b1062022407681c2811300dc03d883102b100de00580371d1200ba01bc03700f602240dd408b87fa0eec17d8319273e23b41718c5723961fba044c07b023e00bc044808b020101ee005807b018a20c40ae80ed30510576076983082571d940d240fba8120d3a062c07b1062071a03dc00b005e1dbc669807b018a00dc09f948b006e3dbc6388c5719ea)) (q (ReplayFast.packedGroup 6 0x27a442e802c801b0024017800d01fe007408a80870072086c17d81f707fa0114080881f0d363e1a022c039008a086a00ec00d01fe00bc00480750105004601780090ebe0074004802f0ebe05840084087821e0036020802f0012003401c808707fa53ac0458f6f011a060a045c3fd007201d40c14087810e1b149af4087810e00bc004800d0072022c7b787f713be277465a88eb18ae02345958b590776069479d408d80721eb40228249049a54ec04084911b65022e0178009007201d45ac98590fee277462b82b080eb1d7c3d6873104ce586c0398074810f00bc004803900162df45a88245008b1d7c3d6873100aa093c133961a80731d7c0b08011003b093c925824c80234e14956824c801b0034020400f83b60efc220400d80121c3c01787d7001a00740078f391ede404c3fb89dd18ae277c68480110d8e2432016c65f0cc221ac043889511ce081c0ee868911aa3512007c009005e00740068f6f0fee277462b827b0ebe20743c2800e803b00347b787f713d221744ee8bf918ae00bc004870f0fae1b1400e8f3920263dbc68492dd141a3be415f8b372c822c7200ec009005e1d7c3d6800fa5f60932006c00d005e002400787d71e721c3c008836113be277462b802f0fae0034004800f1e721c3c00887db1a121b1c48683011cc100465d48b4316b202441ae8301237227743308c5717f208fa007c75f02c20f8497f83b504fe0964b08400d805e00243af87ad031246741028733049e0044b0d827f050a09f40ac81d504f20a9413a84270662005c072950b03260732004c00f026a00bc005811b03ee0504004801d0caa186401c8115005a04040068ec3008a3ee45008a07016a01b672a878a805b003c005811b003a18640fb8655005e00243b7802d007204548cb8335026a434435d820308ca164c4ac8c5b11d226042fd868f09c61574123811d10ae050c1b2808b0436061c098403983ee046c30c876f21a21aec0ab84650436164c0e78958805b07dc0948e0723510076007802f0012007410d802d00a900d6315850e805b05ac868401d805a003c09a81f7005e002c00e811b028200243578039022a00d4080800d04921a8c08e81b701a2302c5018a010156418474e8cfb134a16dc390849d187e04cc2c989450c56139a01ac249006900e6016802f001600243b783e125fe09640b28094805b003c016821b00aa003c09a81f70016046c01c8a03005a04ec810821b001200bc0948a0910ba33ec47d8e9d02fe05043b7830d02860b0492e8d8f0d760924232811d036e47346e68105011900b6004802f001e04a401c8a0311e23a74500800b023600b408a81b905f201b4486402d801200bc016814b022500e6007812903ee342c13b400f801e00bc004876f001600e45c480b90c3202b201cc039001e00bc004876f0fae002c07a8619015a1fdc35783731626186432a825681eb2d446d686c9140502e612a87f6816b24242fd80bb09ca04cc4544039801e002c01c8b890c3200bc004876f21a21aec0ab84651ede257201cc38b001e00bc00486af0fae02d401c80b91c01038630c865518e60d0423988a7017626044ef8693086a1fda05dcc5b01f102e630c8655041a186432a881b158a1e7c239810910e21fdc45f88a713be1c6c3ac40b580164c9c01cc00f0caa00e401780090ede002c86886bb02ae3dbc3fb89dd18ae31cc40d83f50f0a458c0b840ad93be316c976409798e618646f8407d96762d4432a80f4807361244ef8c5b001e002c03e8039171101f6007984913ba315c4ef8c5b001600dc01cc02f00121dbc16e86ba806f4b1459d402d8ede4bfc13f825900ee087c0ce8cf2801f003c5e2802d006e0924a7940379406329c49b87f6805b09241c5802d001e002c5c08bc5148e00bc004876f172200d432d8bb5006e3dbc59687f7049648844ef89dd13ce27a424f849d196a315c67a8e5510ba474404e887110de2c4c468813314ba09cc1158996806f4bfc30b82591bb6059457b402d801e2f14ad68b4517c2277462b8ccd04922e42007c249006e00b40078009005e1dbc86886bb02d6080c2328f6f0fee277c4ee8c5b196a315c2c98617102a0ee48a58b351ef6413201bc249006e00b43518009005e00d45de802d0d4600bc0048037006a290c5c783350d521aac3f8800f284e01f47b78b2b0fee447c91089df13ba32d462b8c9b25ce2b140fc899714e20f3496c40358ede00d48684037849200b4007802f00121dbc01b8a57169a0d745f090d10d76277c1018465196a257430b862b102a0ee48a585d728062cd201bc02d001e00bc004876f0d76119401b98491e721fc4017876f13be277462d88eb18ae164c6848f310c2e1c74a9d881507720e6a01bc02f0ede00dc7b787f713be277462d8cb518ae00e4036c76f21a21aec101846524de452a01ccf7b1e3500de97f8bdd0c2e09fc12c80371a8900b6124806d005a025c01c409da7ca43bc1884037806e01da04bc02f00121dbc868803502d6547c7b7935c80db09240168335001e002403680971ede1fdc4ef8c5b18f2277467a8c57013a2b14760881b25ba2e3cac28b2b0f3e4d7412580b914e221c417e80d915150276a13865b26d1025e0168009001e01b403e802f012e280c65387f706e602741a88cfb1d3a1dbc10088152666557204ec65b26c5025e11e81fa80fb) (ReplayFast.packedGroup 6 0x244c8e3916f00710046004805f00462f74008402387c223fc67992a1064a008c064805324a501d60208009005e017c0058b8116760d743fb89df13ba27a45fc885d00b201d40058b7f005a303203ac00900162cec519805f0d8a01145a8951b1c8e003c1138d17170600361808fef134a24244758d39121a00341de806d02a2053c5058391037a1d04392406d8c061c7c1d140458012002c1f0804527462334406819b184a14a4a4c405986ba1fdc4f4885d13ce39544ee8cf513be24246538a3316f234e432891d3232247dc0108c970d1e17ec082853509ca06f4423884d10e20894941829b04c222ac1728883077a054a020c00900be186402040558012017c00583e125fe23fc3bd8c8b054e57944bd815f00a702649974041805e0024418800b17022e0c59d835d0fee277c4ee89e917f2217402096a30016002402f8b3b06ba186c30b8831170628cc362804516a2546c723800900be0c047f788eb06ba34e400683bd1166282c46083a304d660aa022c3e125fe01ec645404180160024418805f16760d743fb89dd19ea2e0c5bc919109222c243768b7f054e387201cd1f3232247dc010810503a100de5ae814717260c0484189c926b900be0cf8008803b186418482ef060e137c272801c805b20c4004401d8e0207b2008c0cb117d003618081e323460e740a882388013002c0178009001a004400e811b0c3207dc32a802d01fe00e432a8dad006e086a01cca0314023a7448485930bf6119426d89b0806f1d7c40d881f0f0a0fd401c8040805b07dc08a81410e1e1f5c01681bb0c3219541c580451402281c0368036808b0e2c30c865508e62b1440f80371236260481686930d1e039c21b858d00c23dfc4ac83fb086a01e201bcc5b20ca00da016c6190caa32144ac8c5708e61b944ea401d80223dbc006802f00121d7c00587f713be316c0168b890c32164c23286bb1ede1fdc4ef8c5b17122cd430c8593117e034c4f38e550f16295c65a8bb314b6357c5b1801d006f316c2c9846d227e2adc05d401d82d20074a35402d801600447b787f713ba315c006802f00121d7c38787d7005a1954639881b07ea1e1401c804101ea186401b404180b205da01cd17d04bd00b67b787f713ba315c6d687d70e1e00b4c20401d8f5a0312008c009003a00440d8401d803a03fc006800b003a046c0fb86190caa0c34004870f0022086c6d68a491406280450389bd1d3a242472a85950b263e042ff85fb1bf611b4059853309d20374446894880230034005801d023618640fb865500220f841fd895912fe16546fd80cb2936043200ec01d04aa0034005801d1712186401780090ebe1fdc4ef8c5b0b26119435d801d1ea500de32a89df13ba279c0c08c5b1212315c4ea8e55006a164c2fd8ac50cce113460f401d803a0dcc00680090e1e00bc3eb800b1612195430c803707fa36b452480971402143426189090bf6113429984e917ee15aa01bc6190caa00dc5018a01140e3a744848e55006a16542c985fb0bfe1e2c347844d12861c6a01bc6190caa11cc6398ac51036038421a80530a7e026a016c6190caa27740c08c5700590076008800d005e00243af870f0fae002c3fb89dd18ae11cc01c89dd18ae277c484830d0caa31cc6d683f516a24bfc64a86170292376c64b826315d90046006800b00221abc00e81b9006e05040fb811b0252045432a8619258a0be48cb8e7f274a28042df8be903e624242fd85ff08aa02dc0d5884d112a042a01bc01d03720024008800d005e002c020801d00120034017870f0fae002c0dc87f713ba315c01b84730073195430c89d51b5a038200ec009001a00bc005830d058200e40fb811b02fe04a40a186550c324b145018a01140e23ec4848e550bf637ec26d919d0f5a1ecc0c281a1003900e6017800900220b04006800b007201065c487f70c32277c62d859308ca434a01cc039001200441c581b0807300bc00482c1001a1c3c3eb800b0fee277462b803708e6195430c802d81c22752008c00d005e00243af800b0072004401681f7023603fc09486550c3236b41998055140100b6020802d071601f41ae8b410dc6195430c8dad168628043d68909008900e601c81f7023603fc0948115258a195430c8a01274a01564848163008b42f42fd4039808206e4016c70f0fae19543fb89dd18ae00dcad986e30c3206044ea4011801a002c186801103ee046c0bf81290436195430c92c507c2280c5008a071d3a242472a85ff1bf6052464a82d7085a06842ca801d01960d44196401d940623ec74e8a01137a165405d80310cb9004600680111e722d8c59b89e118e50046006802f00121d7c00583e125fe185c0088b89169a0d746a280cb19e64c041da9031032204b415640118582004401780090ebe4bfc30b83e1001a00740ae8c672b661b8c06f401d8fee319c4ef90fd121207ba008c0410caa0036004802f001a00e40d880550436002c0178009001a004401c81b11ede09243fb89e910ba279c72a89dd19ea315c4ef8cb518b61d7c5b18b1f2a762d4c046809d16b247445a8967316b228ac5a98081006a0a2424e887110de04cc87587570406470a008c009001a00440d881bb0012003400881b100aa3dbc8098f39001200bc3eb800b16c62cdc5a88be113ba315c5fc91bf067a3334113912b16b21bc411b8d0317c2))) (q (q (ReplayFast.packedGroup 6 0x419455b403585f21864007814111b623743f997230f5225cc4c18c6312021e2c48990650b2a00d42d98045114e1d5c26f927c806b18642ca8141023a06dc8e38035000500c65c08059167500660048831003100b642380448033001c004804d06d21fdc4ef8c5b006e00bc02f802d0c32164c232812b0012001c02683690fee277c00c8037009e1ba40038009009a0da43fb89e71caa017c0168619006e277c00c804f122600c419a88bf01a61e2c62d8a35196a54b45da8af500723fbc48686ab109621bc15b83450081013e5328bb68063001c004804d06d21fdc4ef8c5b00be00b430c859308ca00dc01786af02561fdc4ef88bf01a6279c72a89dd19ea2fe401886e9176a008c5a14031968e008c5df4019800e002402683690fee27a442e89e71caa277c62d8037005e017c40b82f905f60bf40379673117e28d430c8c790f160c4c2c98465003200c40298913009e0adc174843f07ea1ba45da8af50072359408b8d79304d014e004802f000e017c0058b5d177e2be420d87651aca07a46bc8def069e045c15340198012001c026805f06d200dc3fb89df13ce3954037878b18b631e430c8a3505f61c3c05a864f0ca2006402986e915ea01045c740538c9e1c3c57c81470083009cbf34019806e001c004804d00de0be400c8b46806f002441880370012012419a805f000e01341b487f713be316c01689e71caa277467a89090d8a0102028c02f000e2ae2022c89110e2042c0d940378012017c003804d06d21fdc4ef8c5b005a31e412189e71caa27944e3802f0d5e22fc30c878b01a6164c2328037008a2d1c5a2891300323fbc48686ab108e211443881ad05d21e3438087e50ace07b200cc00900be001c02683690fee279c72a86191226277c62d8593117e034c3c58c79048627a442e89e5138e269448488170fe2404c17d82fd125a02d402782e90f1a111c21f868b07ea1f9400c87430415013e4cb8415250d011645f80d30fee277c4f38e5513ba33d45fc86af00465aaa01bc02f000e00243b287bf2bd63592011c2f90f16186462d8a3518f23fbc69c890d108e212c0bc88911152042c6c39133004602ea016c00b0075008601780070012002c3df8ccb04bd00760ee80cf281e212c423886f0046158434b401386ca0722007c0db079e410a006c6191226164c3289191238e45bc01a8934800f00340048007001e050c02480130201003e017802d0362003a008c4650231003e006800f020200b410d8129004204d2007c02f0012003c3b28036801f0034004802f003a0494016813b0252017c005811b0c32001c008895912c2316c4d18bf9120e23a442e89810582050c3c5821b07ee003c09a80010282468c1de80450d5601b46c78391009e0222022c14101e61e1466581fe805b00bc02280068047194c11740178296029a009c6ed002d001e0168009000e0034005811b00be18640178143024a07fc08d81b7291e2ff40398573021a04dc028823308ca4662003c02f000e06c40094021825e050a009c00d026a002402f811d005e001c10d813b0d5e002c08d8619025206dc41881250582050c00986a90d561c1416a88f91302391c6c78913020d004ea92801311ba5c8c99e844b020a39547f88513045207b2003c00d001200b409280070eca00dc0e04007801a050c016812503160034004805f0016046c30c8129023a06dc71e810d005a015401182a7019603ac06180c7000e0ab200bc8310249003600b800d001200bc010805f13be316c0298619002101be005904a8043005c010800d801a00bc3fb83512dda582492785730ef235da010c00900be003419a801700a600e44ef8c5b0c3216544f38e55061a1e2c9b489e71caa277467a865123ee00846b89083110d00e64f38e5513ba33d44ef890918b62e3c3c5803880a7002c9938017801a0cd4004802f00be1b140248017005a014c3fb8219038d014e4ef89dd13ce33d472a8c5b121201063c581df007318642c985950ca246448fb8fb71ae245bc70b80a2802f002c004800d00922de4c27800900be002c4ee8cf523221244584870317be2e0a006c02f001a06c4004805f007200bc0068765061a0e2c1f092ff03d207c44648bdd21d6185c51880170fee08746a2873109ea13b44ef80af0196136c03b890900e205cc09380dd110a229493e403980160024017800d0eca00dc5bf804717ad00de3df873306161b62018cb470dd22d0a006c00d00ea0104017801118b6425a00ec76f010900462c9859508ca032c9d192a1295a3092006c0310022002402f8075008200bc357830d3092277c4ee89e718b62fe467a8e550b2600343eb82c11d0a19448c88fb71fe245bc0e28212801b277c62d859318f2279c72a89dd19ea00345a28b47166e15b459e8b430d463fcc00e91fb22de04f40d6400d93ce39544ef89e910ba277467a8bf906ba003401b89df1fe60c0447b4031802201d4020800900be0f844188bdd117e1fdc06589df19e624241928149006100de3748bbe8063325cace4011801200bc03a80111062010402f90970d8a1abc1868c5b1212164cc2482c113ba279c4f48bf919ea395442e878b001a2d1c2b680a5167a376c6fb868f00de16ea006cc5b0b2a164c63c890900720fdc1808e47001e00c44868037207e07cc00681b4806f051c5c995af006d00e65a98b5d0ca2) (ReplayFast.packedGroup 6 0xc0078019976250dc6ac8b28801f002404987f713be320c91580030df62dd2004cf6f000600645c38b7d164628cc3fb800913be277465380471906315c5c4914124f63bec3ab81390c3a14f496e87bd167610140078a1910e2339c5bf4019803200746a987f6803b000c02e4019800601345998b29166a4c140e9842f0dc60514592401180060bec0aa400fa2560904126400980060022005d46f13e100265c383d1031d001e0018bb103a62fba001c0091062006400180510385000e004805f0016006408d8619024a0504003804d000204d4001821b05f60eec008800f05da099400e891b130200e4489904303c621c40698021108e08249f583188043017c09a80010d521394baf8726803b099417683bb05f6050462d88eb134a22b4832839b04120fe407e872480231e2c0f3890712fd003e0048007009a0064001821b07760bec09a800100be002c08d800f0c3204940a080111236260448980370072410c0f1801d01b222640d186ab04da04340d4864f036e008402489a3004e012c08f401d8c32244c1dd82fb0282410c0f180d31526226453a8057003a06a2008c2fb00be18640a08c5b12122694121906500a60fe45498f350bf6040402481b68007002402f8019026a0004005811b001e186419a8125005e1abc003804d102e0e2c0088003123626043c58913006e00e401682ed087e105416582610082410c06980450d560e2c02f81350002050402286a30d52040442680491156054c01a4045aebe1c8a020c7f10e46269c4d68e9d2eb60a8201cc013009900b6016800b0012017c003804d0032046c092800f071600bc00189c313021e2c30c89130d5e004401b8041026a00040a086ab008a23640f58dde805b002c004805f000e013400c811b024a003c1c5802f0006270c4c0878b0c32244c3578011006e010401680d301ae410a016c13500721aa401640418fe20bfc17e802c806f017c09a80010c32076c12180db23f625644b081b7134621f402485f91e6a0402016c135000218640a08040803b11ac02740038d5e046c008805f0c32316c2ca800305da00b4187801d034e43dc3c5401d85fa0e2c09a805f0c32050405a8653003900b665a8036803b017c62d859520ca26941c58135000205043f88315016a22b432782612752015c3c284e50e41000e02f861918b616542c98243134a242420d838b026a00040a0802d003a195c0cb806300050076355805f0042097413483b71526390a008c05f026a000430c814107720f3c1e68ccf2292052412e801113021e2c00e838b00be04d40008141008a1a8c35486ab0202012401a4045916e26a4010c723059a1c9a00ec2ff05fa0c4c0de85951eee180a008c38b00be24244d2802d0bfe1aac327967f0e45003e00c81250012017c005811b0282001c026812903720be430c801d001e086c1dd83f72086004480f88f9123626046c78ef503c610fc489886f10da0bb4449816d0ca22352007c01d0012001c026805f0016006408d812905f206e430c800f024a05041c5805520860364069801111f2246c4b289810f16244c022806105da0b1421f83ff044a21bc45389251126054c02c85b30042042c08092ef0462050a02cc06100be1864489870f0252050408e81b7238e3edc2db811f0a42040482c849d041213a467080bf0bf9011600c800900be002c08d861912261e2c003804d05f2003c0a0802f0d5e01642d980450eae140c9c2806c802300240058019023600bc003804d18b632d42c9801119c1015600e800703720064094812500aa23e44b289810032002402f800b023618640178007009a0f341dc806d20ca258447a92c31c5101b600c800900be002c08d8619005e1d94003804d05f2003c35782d900b31864489878b028204740db8e3d23ee471c7db816d034605ec2b3823706761d5c116899d0e1101560178009000e013400c801d0eca035402f800b0236186462d859308ca00bc3b280070012017c0058a6113624eec28f932f21d20ab200ec009000e013402f800b0032046c09482f9037218640078125028204d400e821b07760fdc821901f01a6014c47c891b13023bd40f1843f122621bc43682ed112605b4328810b1b0d014e1dd861918b623ac48481e707360994136826b0b3e194c53a401d80320024003804d00be002c08d812903720494017838b003901060de80390082159c2359035009f3a7445a40418eae214443888ab0f1a054c39089ab0c0500e609a80010282212c02b87b105d21e342b387e4805b316c2ca859320ca242402090350415007609a82f90c32003c0a086af003a410c06c80d3005a1aa4355884b108e22a401c88f913021e2c489871b008a16cc01a403985f2050465a8041006f29740a140358c32050408e81b7192e00dc4b9896513023a740bc402d85f2186409a801d2086034c0008141116e236c3f98035135224744c188f50f16244c6708295051e08241ff82210e49007617c8619001e05041e680350d521aac01c85b30082226c47c891b13021e2c489801d005a41944ac896111d223d4714804f0ace137c34c8603086602dc19e404f8eae21a41128871117a0cec11682148083316c48490650b2a212c0de88a924f900e617c8619001e050408e81b700721e2c71991d28073186417c803711f225944c082bb0ace3eda01bcc5b0176)) (q (ReplayFast.packedGroup 6 0x15c2728602801b001c00481010c3a20044f786a3035d002e00381408013010c003c017000e00dc381800a800f002400b8041006a001c1ba800d00be011c00f801b002a01dc01c8ce3002222fa006c009002e0104017801b001a00547538038802b005c01a80ed0059003600480350036005c017804106ea092400a800d008a0144081801d0fed003601a8007027e003200ec9dd18ae2fe467a881d00624ac200dc01d002f002401380172c1240ba00bc017006600ea00bc027006a002400d83630042005c02f401b804e00d401980070036007c0104033800e00d401380ed038e28e4029803300d61602013c00900d2008402f80472c12009a01ac063000e008402f80093066011c00f8035264e00143118c872f9900d60048007004260cc023801f06c6017c9af803300e21fdc1dc8c808067012c6718066802300f400840318f0a3c9a006c24d005209040328db1187a003436c803d1d5a0ec200dc7ad046a434c0e586d68023032c038400d82ce4d6c30795a7094a00ca004c0250012001c00d8021008e007c0068011006a345c47f8077211a1dc400cc07300b900460048060801b0024003801b0042011c00f8bdd00be15ec01c86190fee277c62d859308ca01d49d14009800e0084023801f17ba017c3eb8127001a1fdc4ef8c5b001218740088a9b00610026006800700360084023801f0092002468b88ff1472423402e400980360134004400d800e0084023801f00362f7402f800d002f01bc00c400d800e00842bd8047003e2f7402f87d7024e4c9c3fb800d117d001600b800480e301c40024077810a001203ad31d000901ce0ce800480d74a840024067a4b60012032d4e300090176a52800480a7491c002404f947a0012025c0f1000901260778004807b0f7c0024029843a0012011c37b0009006e00e8021008e074c003801f00be2f7400c400d93be00a454d4007801a582400380050042017c006835100ba2f7401e80232ff2188c039804b00ce012400d8065078227d46ca8e9d01960cb402781c700d6164c232805280e7001c006802306a2008402e8bdd01ee4d8c01e805f00e6002400d87b500ca1b5c4fa849119f64642039c005001a008cbfc805d17ba00f4010805f06a245f4b768e7500fe0ee420789f519f601640068351004201745ee80f726c6017c981924e804700345ee802300bb01a419f800d00422f741a8935f00b301740f084230b71012e1b98b1480935e549e0403d86e6002a006c059005a008402f8059007a005403986af00921b1407680390fee277c4ee89e718b633d472a804b001a00da025c05f0f6a0b8436b403d80b200f4016c02d0e0e002a01ec04900420164255803d0db61fdc11389dd17f2012a039c059003901be00380050e76006c042406580ca2002036c05f004101ae002805f0f7e076478286d90dae094c25484a503ad016602c802480cf46145ae40658c46612a02cc0050092008402f804700b2006439d808503a5016600380490042017c00d8018809b001424280ef0bca16c42c08bdb00ca4a82024c0630042017c02487f70de2277c5828c8326410126010805f1aae0162011ccd90009004e0ad8004802331e45194009afda5faa003c30d000b0094010804d00260084026805f000a00243da86d70922001c08e82b50085001e00380090042436c3da86d7000a010c0be8047009a004402f861d1c82080c2bd809e80130014021817d0042011c0008135009a004408086a314390016010804d00be01ac3da86d7092200243fb89dd19ea00148c880148013001c035802121b61ed436b804d008e017c357806700921fdc4ef89dd13ce32d45fc8cf51caa0024022857b007222fc06980228013007c004857b1abe080c04f406b80c6019e010804d000b001402f4063806a0186378800a80bb1ee49da400f801e046a003c025000e010c010805f0c3a04540238001033200447c24003800603a202cc00301510156001808e803f000c00f40538006204a028c0030a81013e00194708097000c84f404980062f0a022c0031695010e00181208083000c57e403980062e1a01bc003179100d60018bba805f000c5e8402d80062dd200ac003172d002e0018b188013000c5b04007800e4b2400180151762002402381d300150026001801517622ecc0038ba91652002432a861d017a0c72004c13f001100560018007002a017c3718bbb0c3a1bd45db804715bd005600180070dc62eec5958bbd002a31a40018bbb1906350c30e8248802b509c5c787f713be27746538c8318ae3a2c93d9141158a33d462b866d2bc5001e00a8021000e011c0c68bac804f187456f4007802a00840268c691906001a00ac003002a1f5c03340258006019a00ac02100be007401280191a5a292c02f81d30eaa1ac43df820f002a2e4a012c0211aae017c023806a8043000c09140199aae3b3a00ac1110fed002600a80ff0012010a00ac0090c22000c00c8f6f000600940048021002a1bd452587f7117e277c06c8a9a804b000c0048d2e80431bd45974009800600240908115023603a400081990042017c00882108043002407f8083000600240908115023618b46a189f51d3a05f407f8021023e3214124800e8043000c08d80e9033203fc007866f004a0922007c00303ee04840db80e3023900260078b7d00121bec5b2400f9ede) (q (ReplayFast.packedGroup 4 0x1c08d862d03ee04740db8439001d004600280110042017c3da806f0dae12442bd8007001204740db8eeb0b6d0046004800700260044094802100be043430e91b10055004e00380090042017c2bd8011008e007c10d805b13f23954004861d00190046003800b0012008402f8047026a00040cc8011003e04a430e8ecf13de27ec474885d02860b042bd8f8500aa0c1418184e309ca211c112928f037a0f540ed8664802300240038021008e0664000805f000a1874008813b1f09004602480231b86013a002c007001200840238001026a017c08087d70c3a03043578005023a06dc9db8965130246ac08f800d009a046c76792a31f6e0a244fa84e51d3a084c2c9400d800e06dc05040058012001c005802100be18740808047026a00043eb857b02363b3c4fa89f713f227ec74e89a91caa21742778011001a050c16086f30026043400281dd037e0ee40298699088e140c175803e8027001c010805f008e04d40008011001a030408f93a3005245f400c4011800e002401080470002017c08081350af63b3c4fb89a909de27ec42e89f91caa27bc47489070236030430e86a3003e004c10d8143021a0f041b88ad913d607743c5866505d6002c0038011002a1394549814d10fa0e8406682f6802b180c1ca87268023001c18483070726) (ReplayFast.packedGroup 3 0x128009000e004408d8005000618b4000880113ea33ec01087b50dae1244005811d036e16da005c0050042002c00890db00ca4e8a005c009000e002c00681290022046c036862301fe0014362800300020664400800f258e27d44f781f719f623a4009811d036e3e1402a80b10e1a16da009c009000e01b40088003000203fc0068129258e07dc007811f21b60012006c009000e00440368013001a065408d86231d31003e003800902363b3c6688c84801b004c03680150012001c008811b0c4620044f789f918ae39540088005001a003c0118058802b19bc0024013800e000c000400f8012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462287 : (runProg 6 (evenMask 217) (s2462287,get4 s2462287 0) p2462287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h84 h105 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462287 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3882,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1540 32),(R Z2300 u61 61)⟩,⟨⟨(R u7 Z294 7),Z3405,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1045,Z3960,Z1045,Z1045⟩,Z1730,(R Z2431 u112 112)⟩,⟨⟨Z481,Z3579,Z481,Z481⟩,⟨(R u57 Z1229 57),(R Z4032 u84 84),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1904 u69 69),(R u52 Z2664 52)⟩,⟨⟨(R u6 Z648 6),Z3759,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1417,Z4118,Z1417,Z1417⟩,(R u121 (R u105 Z2100 105) 121),Z2804⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3235 u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z892 u84 84),(R Z3906 u84 84),(R Z892 u84 84),(R Z892 u84 84)⟩,Z1578,Z2334⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3437,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1079,Z3978,Z1079,Z1079⟩,Z1769,(R u57 Z2497 57)⟩,⟨⟨Z522,Z3618,Z522,Z522⟩,⟨(R Z1295 u58 58),Z4051,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1941 70),(R Z2721 u61 61)⟩,⟨⟨Z686,Z3800,Z686,Z686⟩,⟨(R Z1453 u61 61),Z4136,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u105 Z2147 105),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 (R (R Z3316 u96 96) u112 112) 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z939,Z3926,Z939,Z939⟩,(R (R u32 Z1610 32) u64 64),Z2372⟩,⟨⟨(R u65 Z399 65),Z3500,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),Z3996,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u52 Z1805 52),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z576,Z3661,Z576,Z576⟩,⟨(R Z1347 u59 59),Z4070,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1976 7),Z2756⟩,⟨⟨(R u71 Z723 71),Z3826,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u32 Z1485 32),Z4159,(R u32 Z1485 32),(R u32 Z1485 32)⟩,(R (R Z2196 u41 41) u59 59),Z2844⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3351,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1008,Z3942,Z1008,Z1008⟩,(R u105 (R u65 Z1681 65) 105),(R u48 Z2392 48)⟩,⟨⟨Z446,Z3539,Z446,Z446⟩,⟨Z1158,Z4014,Z1158,Z1158⟩,Z1864,(R u52 Z2648 52)⟩,⟨⟨Z616,Z3715,Z616,Z616⟩,⟨Z1384,Z4088,Z1384,Z1384⟩,(R u48 Z2019 48),Z2782⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3860,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1514,Z2259,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3183 u58 58) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z850,Z3886,Z850,Z850⟩,Z1545,(R u105 Z2307 105)⟩,⟨⟨(R u71 Z301 71),Z3415,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),Z3966,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1741,(R u48 Z2439 48)⟩,⟨⟨Z495,Z3591,Z495,Z495⟩,⟨(R u57 Z1235 57),(R Z4037 u84 84),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1914 6),(R u52 Z2671 52)⟩,⟨⟨Z656,Z3763,Z656,Z656⟩,⟨(R (R Z1427 u84 84) u96 96),Z4122,(R (R Z1427 u84 84) u96 96),(R (R Z1427 u84 84) u96 96)⟩,(R u121 (R u105 Z2107 105) 121),Z2808⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 Z3246 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z900,Z3910,Z900,Z900⟩,(R Z1583 u96 96),Z2339⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3445,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),(R Z3982 u84 84),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1778,(R u57 Z2505 57)⟩,⟨⟨Z528,Z3632,Z528,Z528⟩,⟨Z1312,Z4056,Z1312,Z1312⟩,(R u70 Z1949 70),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z695 7),Z3806,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1462,Z4147,Z1462,Z1462⟩,Z2154,Z2830⟩⟩,⟨⟨⟨Z141,Z3320,Z141,Z141⟩,⟨(R Z949 u84 84),Z3930,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1640,(R Z2378 u112 112)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3509,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u7 Z1129 7),Z4002,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1827,(R u52 Z2597 52)⟩,⟨⟨Z580,Z3670,Z580,Z580⟩,⟨(R (R Z1370 u89 89) u123 123),Z4074,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2760⟩,⟨⟨(R u71 Z730 71),Z3830,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1490,Z4163,Z1490,Z1490⟩,Z2201,Z2849⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3372,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1017,(R Z3946 u84 84),Z1017,Z1017⟩,Z1696,Z2398⟩,⟨⟨Z457,Z3557,Z457,Z457⟩,⟨(R u32 Z1172 32),Z4018,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R Z1875 u5 5),(R u52 Z2652 52)⟩,⟨⟨Z625,Z3721,Z625,Z625⟩,⟨(R u32 Z1388 32),Z4104,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u48 Z2028 48),Z2786⟩,⟨⟨(R u1 Z795 1),Z3864,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,Z2269,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3200 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3898,Z860,Z860⟩,Z1552,(R u105 Z2315 105)⟩,⟨⟨(R u71 Z309 71),Z3424,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1065 6),Z3970,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,(R u48 (R Z2457 u44 44) 48)⟩,⟨⟨Z503,Z3602,Z503,Z503⟩,⟨Z1274,(R Z4042 u84 84),Z1274,Z1274⟩,(R u6 Z1921 6),Z2701⟩,⟨⟨(R u70 Z668 70),Z3778,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1436,Z4127,Z1436,Z1436⟩,Z2135,Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 Z3292 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z3916,Z907,Z907⟩,(R u32 Z1589 32),(R u48 Z2343 48)⟩,⟨⟨(R u1 Z370 1),Z3458,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z3986,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1789,(R u52 Z2542 52)⟩,⟨⟨(R Z553 u44 44),Z3639,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4060,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1958,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3811,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4151,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2169 u122 122),Z2835⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3327,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u52 Z958 52),Z3934,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u1 Z1653 1),(R u48 Z2383 48)⟩,⟨⟨Z425,Z3519,Z425,Z425⟩,⟨(R u71 Z1142 71),Z4006,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1846 u116 116),Z2607⟩,⟨⟨Z599,Z3690,Z599,Z599⟩,⟨Z1375,Z4079,Z1375,Z1375⟩,(R u71 Z1999 71),Z2767⟩,⟨⟨(R u32 Z745 32),Z3835,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R u32 Z1494 32),Z4167,(R u32 Z1494 32),(R u32 Z1494 32)⟩,(R u105 Z2211 105),Z2855⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3378,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z3950,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,Z2420⟩,⟨⟨Z466,Z3566,Z466,Z466⟩,⟨Z1186,Z4023,Z1186,Z1186⟩,Z1884,(R u52 Z2656 52)⟩,⟨⟨(R Z632 u69 69),Z3735,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u32 Z1392 32),Z4109,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2049,Z2791⟩,⟨⟨(R u1 Z806 1),Z3874,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1531 u96 96),(R Z2274 u112 112),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3231,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3902,Z876,Z876⟩,Z1572,(R u48 Z2330 48)⟩,⟨⟨(R u71 Z313 71),Z3432,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z3974,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1754,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z512,Z3614,Z512,Z512⟩,⟨(R Z1291 u58 58),(R Z4046 u84 84),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1926,Z2710⟩,⟨⟨(R u70 Z676 70),Z3791,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1449,Z4131,Z1449,Z1449⟩,(R (R Z2142 u41 41) u58 58),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 (R Z3312 u96 96) 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z3920,Z921,Z921⟩,(R u32 Z1599 32),Z2354⟩,⟨⟨(R u1 Z382 1),Z3488,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1113 7),Z3992,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1798,Z2586⟩,⟨⟨Z567,Z3645,Z567,Z567⟩,⟨Z1343,Z4065,Z1343,Z1343⟩,(R u7 Z1968 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3820,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1481,Z4155,Z1481,Z1481⟩,(R (R Z2192 u41 41) u44 44),Z2839⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3335,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u52 Z967 52),Z3938,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u65 Z1670 65),(R u48 Z2387 48)⟩,⟨⟨Z437,Z3528,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4010,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1851 u116 116),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z606 u5 5),Z3707,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u32 Z1380 32),Z4084,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u71 Z2004 71),Z2776⟩,⟨⟨(R u48 Z752 48),Z3841,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1500,Z2252,(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3385,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z3956,Z1037,Z1037⟩,Z1721,Z2425⟩,⟨⟨Z474,Z3574,Z474,Z474⟩,⟨(R u57 Z1220 57),Z4028,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1895,(R u52 Z2660 52)⟩,⟨⟨(R u6 Z641 6),Z3742,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1399,Z4113,Z1399,Z1399⟩,(R Z2063 u112 112),Z2796⟩,⟨⟨Z814,Z3878,Z814,Z814⟩,(R u32 Z1536 32),Z2291,(R u128 Z3097 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z3883,Z845,Z845⟩,(R u32 Z1541 32),(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u7 Z295 7),Z3410,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z3961,Z1048,Z1048⟩,Z1731,(R Z2432 u112 112)⟩,⟨⟨Z484,Z3582,Z484,Z484⟩,⟨(R u57 Z1231 57),(R Z4033 u84 84),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1905,(R u52 Z2665 52)⟩,⟨⟨(R u6 Z650 6),Z3760,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1422 u84 84) u96 96),Z4119,(R (R Z1422 u84 84) u96 96),(R (R Z1422 u84 84) u96 96)⟩,(R u121 (R u105 Z2102 105) 121),Z2805⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3236 u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z894 u84 84),Z3907,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1579,Z2335⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3439,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z3979,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1774,(R u57 Z2499 57)⟩,⟨⟨Z524,Z3619,Z524,Z524⟩,⟨Z1306,Z4052,Z1306,Z1306⟩,(R u70 Z1944 70),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3801,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1454 u61 61),Z4137,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u105 Z2148 105),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z3927,Z942,Z942⟩,(R (R u32 Z1611 32) u64 64),Z2374⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3501,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u7 Z1124 7),Z3997,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u52 Z1811 52),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z577,Z3663,Z577,Z577⟩,⟨Z1353,Z4071,Z1353,Z1353⟩,(R u7 Z1977 7),Z2757⟩,⟨⟨(R u71 Z726 71),Z3827,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1486,Z4160,Z1486,Z1486⟩,(R u105 Z2197 105),Z2845⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3352,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1011,Z3943,Z1011,Z1011⟩,(R u105 (R u65 Z1684 65) 105),Z2394⟩,⟨⟨Z447,Z3540,Z447,Z447⟩,⟨Z1163,(R Z4015 u84 84),Z1163,Z1163⟩,Z1866,(R u52 Z2649 52)⟩,⟨⟨Z618,Z3716,Z618,Z618⟩,⟨Z1385,Z4089,Z1385,Z1385⟩,(R u48 Z2022 48),Z2783⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3861,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1516,Z2263,(R u52 Z2878 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3184 u58 58) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3895,Z854,Z854⟩,Z1546,(R u105 Z2309 105)⟩,⟨⟨(R u71 Z302 71),Z3417,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z3967,Z1057,Z1057⟩,Z1742,(R u48 Z2444 48)⟩,⟨⟨Z496,Z3593,Z496,Z496⟩,⟨Z1237,(R Z4038 u84 84),Z1237,Z1237⟩,(R u6 Z1915 6),(R u52 Z2672 52)⟩,⟨⟨(R u70 Z661 70),Z3764,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1428,Z4123,Z1428,Z1428⟩,(R u121 (R u105 Z2109 105) 121),Z2809⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3247 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3911,Z902,Z902⟩,(R Z1584 u96 96),(R u48 Z2340 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3446,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z3983,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1780,(R u57 Z2506 57)⟩,⟨⟨(R Z550 u44 44),Z3633,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4057,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1950 70),Z2729⟩,⟨⟨(R u7 Z697 7),Z3808,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1468,Z4148,Z1468,Z1468⟩,Z2156,Z2831⟩⟩,⟨⟨⟨Z161,Z3321,Z161,Z161⟩,⟨Z952,Z3931,Z952,Z952⟩,(R u1 Z1644 1),(R Z2379 u112 112)⟩,⟨⟨Z421,Z3510,Z421,Z421⟩,⟨(R u7 Z1130 7),Z4003,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1829,(R u52 Z2598 52)⟩,⟨⟨Z587,Z3671,Z587,Z587⟩,⟨(R (R Z1371 u89 89) u123 123),Z4075,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2761⟩,⟨⟨(R u71 Z732 71),Z3831,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1491,Z4164,Z1491,Z1491⟩,Z2203,Z2850⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3373,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1019,Z3947,Z1019,Z1019⟩,Z1698,Z2399⟩,⟨⟨Z459,Z3559,Z459,Z459⟩,⟨(R u32 Z1174 32),Z4020,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1880,(R u52 Z2653 52)⟩,⟨⟨(R Z627 u69 69),Z3722,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1389,Z4106,Z1389,Z1389⟩,Z2034,Z2787⟩,⟨⟨(R u1 Z798 1),Z3866,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1528 u96 96),(R Z2270 u112 112),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3204,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3899,Z863,Z863⟩,Z1553,(R u105 Z2320 105)⟩,⟨⟨(R u71 Z310 71),Z3425,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1067 6),Z3971,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1747,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z506,Z3610,Z506,Z506⟩,⟨Z1275,(R Z4043 u84 84),Z1275,Z1275⟩,(R u6 Z1923 6),Z2703⟩,⟨⟨(R u70 Z670 70),Z3786,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1440,Z4128,Z1440,Z1440⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3295 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z3917,Z909,Z909⟩,(R u32 Z1590 32),(R u48 Z2345 48)⟩,⟨⟨(R u1 Z373 1),Z3462,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),Z3987,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1794,Z2547⟩,⟨⟨Z556,Z3641,Z556,Z556⟩,⟨(R Z1321 u122 122),Z4061,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1962 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z704 7),Z3813,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1478 u125 125),Z4152,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2170,Z2836⟩⟩,⟨⟨⟨Z189,Z3328,Z189,Z189⟩,⟨(R u52 Z960 52),Z3935,(R u52 Z960 52),(R u52 Z960 52)⟩,(R u1 Z1656 1),(R u48 Z2384 48)⟩,⟨⟨Z431,Z3521,Z431,Z431⟩,⟨(R u71 Z1146 71),Z4007,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1848 u116 116),(R Z2620 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3692,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u32 Z1376 32),Z4080,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u71 Z2000 71),Z2768⟩,⟨⟨(R u48 Z746 48),Z3837,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1496 32),Z2214,Z2856⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3380,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1028 u5 5),Z3951,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1710,Z2421⟩,⟨⟨Z469,Z3569,Z469,Z469⟩,⟨(R (R Z1210 u84 84) u96 96),Z4025,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,Z1886,(R u52 Z2657 52)⟩,⟨⟨Z633,Z3737,Z633,Z633⟩,⟨(R u32 Z1393 32),Z4110,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R Z2059 u112 112),Z2792⟩,⟨⟨(R u1 Z808 1),Z3875,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1533 u96 96),Z2276,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z3903,Z878,Z878⟩,Z1573,(R u48 Z2331 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3433,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z3975,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1757,(R u57 Z2490 57)⟩,⟨⟨Z516,Z3615,Z516,Z516⟩,⟨(R Z1292 u58 58),(R Z4047 u84 84),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1935 70),Z2712⟩,⟨⟨(R u70 Z677 70),Z3792,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1450 u61 61),Z4133,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2143 u44 44) u58 58),Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,Z3921,Z924,Z924⟩,(R u32 Z1601 32),Z2361⟩,⟨⟨(R u1 Z385 1),Z3491,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1116 7),Z3993,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z568,Z3651,Z568,Z568⟩,⟨(R Z1344 u59 59),Z4066,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1971 7),Z2753⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1482 32),Z4156,(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2840⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3337,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z972,Z3939,Z972,Z972⟩,(R u65 Z1673 65),(R u48 Z2388 48)⟩,⟨⟨Z440,Z3530,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4011,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1852,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z609,Z3708,Z609,Z609⟩,⟨(R u32 Z1381 32),Z4085,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2005,Z2779⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3854,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1506,Z2253,Z2863⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3386,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z3957,Z1039,Z1039⟩,Z1722,Z2427⟩,⟨⟨Z477,Z3575,Z477,Z477⟩,⟨(R u57 Z1223 57),Z4029,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1900 u69 69),(R u52 Z2661 52)⟩,⟨⟨(R u6 Z642 6),Z3756,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1404,Z4114,Z1404,Z1404⟩,(R u121 (R u105 Z2093 105) 121),Z2797⟩,⟨⟨(R u65 Z821 65),Z3879,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1537 32),(R (R Z2297 u41 41) u61 61),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z846,Z3884,Z846,Z846⟩,(R u32 Z1543 32),(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u7 Z296 7),Z3412,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z3962,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,(R Z2433 u112 112)⟩,⟨⟨Z490,Z3587,Z490,Z490⟩,⟨(R u57 Z1232 57),(R Z4034 u84 84),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1909 6),(R u52 Z2666 52)⟩,⟨⟨(R u6 Z651 6),Z3761,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1423 u84 84) u96 96),Z4120,(R (R Z1423 u84 84) u96 96),(R (R Z1423 u84 84) u96 96)⟩,(R u121 (R u105 Z2104 105) 121),Z2806⟩⟩,⟨⟨⟨Z35,(R (R Z3237 u59 59) u61 61),Z35,Z35⟩,⟨(R Z897 u84 84),Z3908,(R Z897 u84 84),(R Z897 u84 84)⟩,(R Z1581 u96 96),Z2336⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3441,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z3980,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1775,(R u57 Z2502 57)⟩,⟨⟨Z526,Z3620,Z526,Z526⟩,⟨Z1307,Z4053,Z1307,Z1307⟩,(R u70 Z1946 70),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z691 7),Z3803,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1456,Z4138,Z1456,Z1456⟩,(R u105 Z2150 105),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u84 84),Z3928,(R Z945 u84 84),(R Z945 u84 84)⟩,(R (R u32 Z1612 32) u64 64),(R Z2376 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3505,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1126 7),Z3998,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1821 u44 44),Z2594⟩,⟨⟨Z578,Z3665,Z578,Z578⟩,⟨Z1356,Z4072,Z1356,Z1356⟩,(R u7 Z1978 7),Z2758⟩,⟨⟨(R u71 Z727 71),Z3828,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1487,Z4161,Z1487,Z1487⟩,(R u105 Z2198 105),Z2846⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3353,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,Z3944,Z1013,Z1013⟩,Z1693,Z2395⟩,⟨⟨Z450,Z3545,Z450,Z450⟩,⟨(R u32 Z1165 32),Z4016,(R u32 Z1165 32),(R u32 Z1165 32)⟩,Z1869,(R u52 Z2650 52)⟩,⟨⟨Z619,Z3718,Z619,Z619⟩,⟨(R u32 Z1386 32),Z4102,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2023,Z2784⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3862,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1517,Z2264,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3198 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3896,Z856,Z856⟩,Z1547,Z2311⟩,⟨⟨(R u71 Z303 71),Z3420,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1060 6),Z3968,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1743,(R u48 Z2450 48)⟩,⟨⟨Z500,Z3596,Z500,Z500⟩,⟨Z1269,(R Z4039 u84 84),Z1269,Z1269⟩,(R u6 Z1918 6),(R u52 Z2673 52)⟩,⟨⟨(R u70 Z664 70),Z3773,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1431,Z4125,Z1431,Z1431⟩,(R u105 Z2112 105),Z2810⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z903,Z3912,Z903,Z903⟩,(R Z1585 u96 96),(R u48 Z2341 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3452,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z3984,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2511⟩,⟨⟨(R Z551 u44 44),Z3635,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4058,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1951 70),Z2730⟩,⟨⟨(R u7 Z700 7),Z3809,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1475 u89 89),Z4149,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2158,Z2833⟩⟩,⟨⟨⟨Z163,Z3323,Z163,Z163⟩,⟨(R u52 Z955 52),Z3932,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u1 Z1647 1),(R Z2381 u112 112)⟩,⟨⟨Z422,Z3512,Z422,Z422⟩,⟨Z1132,Z4004,Z1132,Z1132⟩,Z1830,(R u52 Z2600 52)⟩,⟨⟨Z590,Z3674,Z590,Z590⟩,⟨(R (R Z1372 u89 89) u123 123),Z4076,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1994 71),Z2762⟩,⟨⟨Z735,Z3832,Z735,Z735⟩,⟨(R u32 Z1492 32),Z4165,(R u32 Z1492 32),(R u32 Z1492 32)⟩,(R u105 Z2207 105),Z2853⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3375,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1022,Z3948,Z1022,Z1022⟩,Z1701,Z2401⟩,⟨⟨Z460,Z3563,Z460,Z460⟩,⟨(R u32 Z1178 32),Z4021,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1881,(R u52 Z2654 52)⟩,⟨⟨(R Z628 u69 69),Z3724,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1390,Z4107,Z1390,Z1390⟩,Z2038,Z2788⟩,⟨⟨(R u1 Z802 1),Z3868,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1529 u96 96),(R Z2271 u112 112),(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3209 u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z3900,Z868,Z868⟩,Z1560,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3427,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z3972,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1748,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z507,Z3611,Z507,Z507⟩,⟨Z1277,(R Z4044 u84 84),Z1277,Z1277⟩,(R u6 Z1924 6),Z2704⟩,⟨⟨(R u70 Z673 70),Z3787,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1442,Z4129,Z1442,Z1442⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2814⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3301 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z913,Z3918,Z913,Z913⟩,(R u32 Z1593 32),Z2346⟩,⟨⟨(R u1 Z376 1),Z3477,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1105,Z3988,Z1105,Z1105⟩,Z1795,(R u52 Z2554 52)⟩,⟨⟨Z557,Z3642,Z557,Z557⟩,⟨Z1322,Z4062,Z1322,Z1322⟩,(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3816,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4153,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2188,Z2837⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3331,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z963,Z3936,Z963,Z963⟩,(R u1 Z1659 1),(R u48 Z2385 48)⟩,⟨⟨Z433,Z3522,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4008,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1849 u116 116),Z2639⟩,⟨⟨(R Z602 u5 5),Z3694,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1377,Z4081,Z1377,Z1377⟩,(R u71 Z2002 71),Z2770⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3839,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1497 32),(R Z2221 u123 123),Z2857⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3382,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z3952,Z1034,Z1034⟩,Z1715,Z2422⟩,⟨⟨Z471,Z3570,Z471,Z471⟩,⟨(R (R Z1214 u84 84) u96 96),Z4026,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,Z1890,(R u52 Z2658 52)⟩,⟨⟨(R u6 Z635 6),Z3739,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u32 Z1394 32),Z4111,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R Z2061 u112 112),Z2793⟩,⟨⟨(R u1 Z809 1),Z3876,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1534,Z2280,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z3904,Z880,Z880⟩,Z1575,(R u48 Z2332 48)⟩,⟨⟨Z315,Z3434,Z315,Z315⟩,⟨(R u6 Z1076 6),Z3976,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1760,(R u57 Z2493 57)⟩,⟨⟨Z519,Z3616,Z519,Z519⟩,⟨(R Z1293 u58 58),Z4048,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1938 70),Z2713⟩,⟨⟨(R u70 Z679 70),Z3794,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1451 u61 61),Z4134,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u105 Z2144 105),Z2819⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z3922,Z935,Z935⟩,(R u32 Z1604 32),Z2363⟩,⟨⟨(R Z391 u41 41),Z3495,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1118 7),Z3994,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1800,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z574,Z3653,Z574,Z574⟩,⟨(R Z1345 u59 59),Z4067,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1973 7),Z2754⟩,⟨⟨(R u71 Z720 71),Z3824,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1483 32),Z4157,(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2841⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3339,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z3940,Z1004,Z1004⟩,(R u105 (R u65 Z1675 65) 105),(R u48 Z2389 48)⟩,⟨⟨Z442,Z3531,Z442,Z442⟩,⟨(R u71 Z1155 71),Z4012,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1854,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z610,Z3710,Z610,Z610⟩,⟨(R u32 Z1382 32),Z4086,(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2011,Z2780⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3858,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1512,Z2257,(R u52 Z2865 52)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3388,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z3958,Z1041,Z1041⟩,Z1725,(R Z2429 u112 112)⟩,⟨⟨Z478,Z3577,Z478,Z478⟩,⟨(R u57 Z1225 57),Z4030,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1901 u69 69),(R u52 Z2662 52)⟩,⟨⟨(R u6 Z644 6),Z3757,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1405,Z4116,Z1405,Z1405⟩,(R u121 (R u105 Z2096 105) 121),Z2802⟩,⟨⟨(R u65 Z824 65),Z3880,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1538 32),(R Z2298 u41 41),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3182 u61 61) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z847,Z3885,Z847,Z847⟩,(R u32 Z1544 32),Z2304⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3413,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),Z3965,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,(R u48 Z2437 48)⟩,⟨⟨Z493,Z3589,Z493,Z493⟩,⟨(R u57 Z1234 57),(R Z4036 u84 84),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1912 6),(R u52 Z2667 52)⟩,⟨⟨(R u6 Z653 6),Z3762,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1426 u84 84) u96 96),Z4121,(R (R Z1426 u84 84) u96 96),(R (R Z1426 u84 84) u96 96)⟩,(R u121 (R u105 Z2106 105) 121),Z2807⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z3245 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3909,Z898,Z898⟩,(R Z1582 u96 96),Z2337⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3443,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),(R Z3981 u84 84),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1777,(R u57 Z2503 57)⟩,⟨⟨Z527,Z3625,Z527,Z527⟩,⟨Z1309,Z4054,Z1309,Z1309⟩,(R u70 Z1947 70),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z694 7),Z3805,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1457,Z4139,Z1457,Z1457⟩,(R u105 Z2152 105),Z2829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z947 u84 84),Z3929,(R Z947 u84 84),(R Z947 u84 84)⟩,(R (R u32 Z1613 32) u64 64),(R Z2377 u112 112)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3508,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u7 Z1127 7),Z4001,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1826,(R u52 Z2595 52)⟩,⟨⟨Z579,Z3666,Z579,Z579⟩,⟨Z1365,Z4073,Z1365,Z1365⟩,(R u71 Z1988 71),Z2759⟩,⟨⟨(R u71 Z729 71),Z3829,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1488,Z4162,Z1488,Z1488⟩,(R u105 Z2200 105),Z2847⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3359,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1015,(R Z3945 u84 84),Z1015,Z1015⟩,Z1695,Z2396⟩,⟨⟨Z453,Z3550,Z453,Z453⟩,⟨(R u32 Z1168 32),Z4017,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1874 u5 5),(R u52 Z2651 52)⟩,⟨⟨Z622,Z3719,Z622,Z622⟩,⟨(R u32 Z1387 32),Z4103,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u48 Z2025 48),Z2785⟩,⟨⟨Z792,Z3863,Z792,Z792⟩,Z1525,Z2265,(R u128 Z2887 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3199 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3897,Z858,Z858⟩,Z1550,(R u105 Z2313 105)⟩,⟨⟨(R u71 Z308 71),Z3422,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),Z3969,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1744,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z501,Z3598,Z501,Z501⟩,⟨Z1272,(R Z4041 u84 84),Z1272,Z1272⟩,(R u6 Z1920 6),Z2700⟩,⟨⟨(R u70 Z667 70),Z3776,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1434,Z4126,Z1434,Z1434⟩,Z2117,Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 Z3291 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3915,Z905,Z905⟩,(R u32 Z1588 32),(R u48 Z2342 48)⟩,⟨⟨Z368,Z3454,Z368,Z368⟩,⟨(R u70 Z1100 70),Z3985,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1786,Z2541⟩,⟨⟨(R Z552 u44 44),Z3637,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4059,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1952,Z2736⟩,⟨⟨(R u7 Z701 7),Z3810,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4150,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2161,Z2834⟩⟩,⟨⟨⟨Z164,Z3325,Z164,Z164⟩,⟨Z957,Z3933,Z957,Z957⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨Z424,Z3517,Z424,Z424⟩,⟨(R u71 Z1139 71),Z4005,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1836,Z2606⟩,⟨⟨Z596,Z3689,Z596,Z596⟩,⟨(R (R Z1374 u89 89) u123 123),Z4078,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1997 71),Z2764⟩,⟨⟨Z739,Z3833,Z739,Z739⟩,⟨(R u32 Z1493 32),Z4166,(R u32 Z1493 32),(R u32 Z1493 32)⟩,(R u105 Z2209 105),Z2854⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3376,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1025 u5 5),Z3949,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1704,Z2408⟩,⟨⟨Z463,Z3564,Z463,Z463⟩,⟨(R u32 Z1181 32),Z4022,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1883,(R u52 Z2655 52)⟩,⟨⟨(R Z631 u69 69),Z3733,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1391,Z4108,Z1391,Z1391⟩,Z2043,Z2790⟩,⟨⟨(R u1 Z804 1),Z3873,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1530 u96 96),(R Z2272 u112 112),(R Z2908 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z870,Z3901,Z870,Z870⟩,Z1571,Z2329⟩,⟨⟨(R u71 Z312 71),Z3430,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z3973,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1751,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z510,Z3613,Z510,Z510⟩,⟨Z1286,(R Z4045 u84 84),Z1286,Z1286⟩,(R u6 Z1925 6),Z2706⟩,⟨⟨(R u70 Z674 70),Z3789,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1445,Z4130,Z1445,Z1445⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2815⟩⟩,⟨⟨⟨Z88,(R u128 (R Z3311 u112 112) 128),Z88,Z88⟩,⟨Z916,Z3919,Z916,Z916⟩,(R u32 Z1595 32),Z2348⟩,⟨⟨(R u1 Z379 1),Z3486,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z3991,Z1110,Z1110⟩,Z1796,(R Z2566 u58 58)⟩,⟨⟨Z561,Z3644,Z561,Z561⟩,⟨Z1339,Z4063,Z1339,Z1339⟩,(R u7 Z1967 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z709,Z3817,Z709,Z709⟩,⟨(R (R Z1480 u89 89) u125 125),Z4154,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2838⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3333,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u52 Z964 52),Z3937,(R u52 Z964 52),(R u52 Z964 52)⟩,(R Z1661 u41 41),(R u48 Z2386 48)⟩,⟨⟨Z434,Z3524,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4009,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1850 u116 116),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z604 u5 5),Z3696,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1378,Z4083,Z1378,Z1378⟩,(R u71 Z2003 71),Z2771⟩,⟨⟨(R u32 Z751 32),Z3840,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1499,Z2251,Z2859⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3384,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z3955,Z1035,Z1035⟩,Z1716,Z2424⟩,⟨⟨Z472,Z3572,Z472,Z472⟩,⟨(R (R Z1215 u84 84) u96 96),Z4027,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,Z1892,(R u52 Z2659 52)⟩,⟨⟨(R u6 Z638 6),Z3741,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1395,Z4112,Z1395,Z1395⟩,(R Z2062 u112 112),Z2794⟩,⟨⟨(R u1 Z811 1),Z3877,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1535 32),Z2285,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,(R Z3905 u84 84),Z889,Z889⟩,Z1576,(R u48 Z2333 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3436,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z3977,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1763,(R u57 Z2496 57)⟩,⟨⟨Z521,Z3617,Z521,Z521⟩,⟨(R Z1294 u58 58),Z4049,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1940 70),Z2719⟩,⟨⟨Z682,Z3799,Z682,Z682⟩,⟨(R Z1452 u61 61),Z4135,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u105 Z2145 105),Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z3925,Z937,Z937⟩,(R (R u32 Z1609 32) u64 64),Z2365⟩,⟨⟨(R u65 Z396 65),Z3498,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z3995,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u52 Z1802 52),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z575,Z3654,Z575,Z575⟩,⟨(R Z1346 u59 59),Z4068,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1974 7),Z2755⟩,⟨⟨(R u71 Z721 71),Z3825,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u32 Z1484 32),Z4158,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R (R Z2195 u44 44) u59 59),Z2843⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3341,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1006,Z3941,Z1006,Z1006⟩,(R u65 Z1679 65),(R u48 Z2390 48)⟩,⟨⟨Z443,Z3534,Z443,Z443⟩,⟨(R u71 Z1156 71),Z4013,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1860,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z612,Z3713,Z612,Z612⟩,⟨Z1383,Z4087,Z1383,Z1383⟩,(R u48 Z2016 48),Z2781⟩,⟨⟨Z766,Z3859,Z766,Z766⟩,Z1513,Z2258,Z2869⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3390,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1043,Z3959,Z1043,Z1043⟩,Z1727,(R Z2430 u112 112)⟩,⟨⟨Z480,Z3578,Z480,Z480⟩,⟨(R u57 Z1226 57),Z4031,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1903 u69 69),(R u52 Z2663 52)⟩,⟨⟨(R u6 Z647 6),Z3758,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1411,Z4117,Z1411,Z1411⟩,(R u121 (R u105 Z2098 105) 121),Z2803⟩,⟨⟨(R u65 Z830 65),Z3881,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1539 32),(R (R Z2299 u41 41) u61 61),Z3178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462287 ok2462287)
