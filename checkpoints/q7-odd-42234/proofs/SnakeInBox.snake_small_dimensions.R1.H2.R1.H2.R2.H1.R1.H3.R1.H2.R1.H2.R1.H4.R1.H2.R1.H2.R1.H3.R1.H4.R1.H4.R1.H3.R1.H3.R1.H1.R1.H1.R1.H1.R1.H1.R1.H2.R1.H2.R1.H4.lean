import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2462139 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 14227767368) (lf 548869) (lf 548869)) (lf 1433647) (lf 15906480331) (lf 140754200363224)) (node (lf 1543675923) (lf 31339772813353) (lf 48934106603593) (lf 3195149)) (node (lf 119307280507029) (lf 68723570860061) (lf 8523604055) (lf 10200743943)) (node (lf 864779649745649808) (lf 292768064398032928) (lf 8389500973) (lf 10201137176))) (node (node (node (lf 188423) (lf 14362132566) (lf 188423) (lf 188423)) (lf 35737416622121) (lf 16040714439) (lf 563017031416119356)) (node (lf 46731190542357) (lf 66524816023593) (lf 8120901657) (lf 3178785)) (node (lf 120407060603027) (lf 106115557138605) (lf 6376104025) (lf 14362001415)) (node (lf 56628540203047) (lf 9445602264933595480224) (lf 69826438291535) (lf 119858042454056))) (node (node (node (lf 1286289) (lf 17046683754) (lf 1286289) (lf 1286289)) (lf 3691405347) (lf 5839151123) (lf 572024230805094494)) (node (lf 7822122132367603810436) (lf 101716973658265) (lf 1810525) (lf 1089553)) (node (lf 10805813397) (lf 69823350956091) (lf 15906709669) (lf 11274616849)) (node (lf 128105521160359) (lf 47834058006599) (lf 974899) (lf 138550545711156))) (node (node (lf 1695889) (lf 103366241058964) (lf 1761367) (lf 141304224751809)) (node (lf 118209782161559) (lf 105016045559963) (lf 121510733455517) (lf 14228168788)) (node (lf 12819095707) (lf 106115691372703) (lf 8121032745) (lf 14630920282)) (node (lf 11678351531) (lf 3837319128084159954952) (lf 8523800663) (lf 117660227125306)))) (node (node (node (node (lf 1204359) (lf 868424) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 15906611405) (lf 8523849851)) (node (lf 5570224147) (lf 35737953558553) (lf 8120901719) (lf 3162383)) (node (lf 119307817394325) (lf 68723839311917) (lf 69825364451415) (lf 12080021511)) (node (lf 29140078370853) (lf 106115691421857) (lf 1957999) (lf 10201382936))) (node (node (node (lf 1237127) (lf 139652339056726) (lf 1237127) (lf 1237127)) (lf 4362477609) (lf 663631) (lf 563013732344234044)) (node (lf 83418980732527781374738436) (lf 101717107974313) (lf 136903762043033) (lf 3350935)) (node (lf 120409073868947) (lf 139101174472861) (lf 423388948413939744) (lf 835591)) (node (lf 1384489) (lf 1613893) (lf 7449944145) (lf 138549740404776))) (node (node (lf 1417349) (lf 4279914871868140961828) (lf 3394597273064513765396) (lf 572022031244836926)) (node (lf 47830433718291) (lf 136902151184553) (lf 6241869853) (lf 11274616837)) (node (lf 14832345237) (lf 69823350956079) (lf 531485236149411878) (lf 12214255633)) (node (lf 6789194545579406164104) (lf 56630687883331) (lf 549504033510539314) (lf 12214403126))) (node (node (lf 1433759) (lf 30239992635415) (lf 4353827965996922093590) (lf 141304157634752)) (node (lf 6715326495144419672198) (lf 855787295844155546) (lf 139103053717661) (lf 14630821978)) (node (lf 14966841503) (lf 105015911309487) (lf 16644907176) (lf 1187946)) (node (lf 3288703013) (lf 58829979607107) (lf 7986667575) (lf 136351925076026)))) (node (node (node (node (lf 172037) (lf 117661971955796) (lf 172037) (lf 172037)) (lf 16040468655) (lf 7449747535) (lf 8523833451)) (node (lf 10403111059) (lf 66524279136281) (lf 5973385289) (lf 3326223)) (node (lf 7969822186296669536392) (lf 106115557187757) (lf 122610245099679) (lf 12482723847)) (node (lf 12148121765) (lf 141300197744817) (lf 7449927759) (lf 139648178307096))) (node (node (node (lf 79791760533807327459983364) (lf 138553095848026) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 797232803100295312) (lf 663625) (lf 139104127525053)) (node (lf 99516339626131) (lf 106115288719513) (lf 136354006204568) (lf 3195211)) (node (lf 1286173) (lf 9298023808194401697964) (lf 50583441113120) (lf 16643981319)) (node (lf 57728185999397) (lf 11953832472922519257092) (lf 60480119504944) (lf 105565196386356))) (node (node (lf 1679533) (lf 4279914871868140847124) (lf 121510599237829) (lf 140754603065566)) (node (lf 47832447049751) (lf 9150449853405433594008) (lf 8389369941) (lf 12214255621)) (node (lf 4228112407) (lf 69823216705567) (lf 1908841) (lf 12886089792)) (node (lf 8560118009301034123400) (lf 14362927238) (lf 8389566549) (lf 12214648886))) (node (node (lf 139273) (lf 4353710855362368028694) (lf 119311441649815) (lf 3219847)) (node (lf 1253401) (lf 35738222026805) (lf 1135028616763637916) (lf 1089642)) (node (lf 35736342732825) (lf 140200551833775) (lf 549499634859982890) (lf 16912621692)) (node (lf 15906218155) (lf 14631420107) (lf 545000433883217976) (lf 116561118134336)))) (node (node (node (node (lf 1220741) (lf 136353669906516) (lf 1220741) (lf 1220741)) (lf 12819226791) (lf 13893198023) (lf 8255266875)) (node (lf 46730922074131) (lf 31339638497305) (lf 48933972287513) (lf 3211543)) (node (lf 50031738724379) (lf 103916399665309) (lf 140202699579551) (lf 589831)) (node (lf 56628003282983) (lf 141300197695665) (lf 69826438324327) (lf 105564391079976))) (node (node (node (lf 237585) (lf 16912449638) (lf 237585) (lf 237585)) (lf 3959857203) (lf 5704933443) (lf 139104060407996)) (node (lf 117108525703317) (lf 136901614297241) (lf 122060556427466) (lf 3187075)) (node (lf 10805813403) (lf 1564735) (lf 1941701) (lf 17046683655)) (node (lf 3837174995301750308872) (lf 1630279) (lf 958547) (lf 119858847760436))) (node (node (lf 647185) (lf 103915996881045) (lf 120960776315076) (lf 140203706269886)) (node (lf 100615582834835) (lf 4501284810151336230954) (lf 68725718556749) (lf 12885991488)) (node (lf 10805829783) (lf 106115691405487) (lf 66527500755017) (lf 14228267092)) (node (lf 58827831894059) (lf 3837319128084159971396) (lf 8121147495) (lf 139650191573046))) (node (node (lf 1187977) (lf 855785096552431766) (lf 999917878962077846) (lf 3178761)) (node (lf 3246879172297385738248) (lf 33539064504365) (lf 6376087631) (lf 16912523388)) (node (lf 87045020344130017658339344) (lf 9371810785588483047582) (lf 7315742765) (lf 98966247473176)) (node (lf 12684992677) (lf 7315529805) (lf 141303956185305) (lf 12885770304))))) (node (node (node (node (node (lf 155655) (lf 14362001480) (lf 155655) (lf 155655)) (lf 3288719399) (lf 14832771277) (lf 140754200363192)) (node (lf 1812111379) (lf 31339772813337) (lf 66526426882133) (lf 3244301)) (node (lf 119307817394327) (lf 35738221977645) (lf 6376054815) (lf 10201653272)) (node (lf 2617548835) (lf 292766964886405152) (lf 16980484301) (lf 116558433779736))) (node (node (node (lf 319495) (lf 14362165334) (lf 319495) (lf 319495)) (lf 3288719401) (lf 16040845519) (lf 563017031415988284)) (node (lf 46732801155093) (lf 66524816023577) (lf 66526426767385) (lf 3211553)) (node (lf 120409073885339) (lf 106115557138589) (lf 6376104017) (lf 14362402902)) (node (lf 100617059377319) (lf 9445602264933327044768) (lf 16040706222) (lf 11275124776))) (node (node (node (lf 1417361) (lf 138555109113976) (lf 1417361) (lf 1417361)) (lf 3691405331) (lf 1744981) (lf 572024230805094462)) (node (lf 7822230220957683957892) (lf 136901614280873) (lf 6241869909) (lf 1187973)) (node (lf 12684894365) (lf 35738356211759) (lf 15906414757) (lf 11275477032)) (node (lf 128104447402121) (lf 56630151028807) (lf 1007699) (lf 139650057355316))) (node (node (lf 1302663) (lf 846777897163456660) (lf 48934106488855) (lf 1157564759124410560)) (node (lf 118208171532435) (lf 103916399583387) (lf 139103053766861) (lf 14362001413)) (node (lf 14966579355) (lf 140200686117047) (lf 7047028777) (lf 835601)) (node (lf 12483674283) (lf 1663051) (lf 8523800631) (lf 119859250413626)))) (node (node (node (node (lf 9798992004) (lf 16643981384) (lf 9798992004) (lf 9798992004)) (lf 11879702699) (lf 8707854109071898132676) (lf 8389615723)) (node (lf 3025491222364862709779) (lf 66524816023607) (lf 5973401625) (lf 3211535)) (node (lf 119307280490633) (lf 68723570810925) (lf 69825364418591) (lf 12080701492)) (node (lf 99517413531813) (lf 141300197744829) (lf 7449960551) (lf 10201415704))) (node (node (node (lf 1368199) (lf 14630568026) (lf 1368199) (lf 1368199)) (lf 106114751783085) (lf 5436448841) (lf 141304224653533)) (node (lf 86321931657363) (lf 101717107974297) (lf 136903762026649) (lf 3227973)) (node (lf 837756402579759250) (lf 139100905971885) (lf 51683221241888) (lf 1106022)) (node (lf 22542605918217) (lf 46734143692867) (lf 60480388137040) (lf 139649252048936))) (node (node (lf 1679493) (lf 4279914871868140961812) (lf 4280059004650550607892) (lf 4686022498755334094910)) (node (lf 30238650343447) (lf 136902151184537) (lf 68725718605909) (lf 11275378728)) (node (lf 14832607389) (lf 69823350956063) (lf 531481937547149350) (lf 12215001142)) (node (lf 8560118009301034123428) (lf 56630687948871) (lf 8389599349) (lf 116560447045686))) (node (node (lf 1695903) (lf 4353710855362368127014) (lf 4353854988144777674774) (lf 3162371)) (node (lf 7895918115861830975622) (lf 103366643761306) (lf 1135028616763703500) (lf 835589)) (node (lf 1318945) (lf 140200551866551) (lf 61030076604459) (lf 16643981329)) (node (lf 11879686315) (lf 12175256455500821782594) (lf 2039929) (lf 138550948364346)))) (node (node (node (node (lf 303109) (lf 119860995244116) (lf 303109) (lf 303109)) (lf 11745452199) (lf 7449731143) (lf 8523833435)) (node (lf 84672462880915) (lf 35737953542185) (lf 8120901717) (lf 3195157)) (node (lf 7969822190145161576584) (lf 106115557187741) (lf 140202699612367) (lf 12483354682)) (node (lf 810742502202318980) (lf 141300197744801) (lf 7449927727) (lf 98967321215016))) (node (node (node (lf 79791760605864921497911300) (lf 139652607492186) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 864788446912544912) (lf 14027440272) (lf 140754468831452)) (node (lf 117108525670547) (lf 136902151184567) (lf 1794139) (lf 3342667)) (node (lf 2214830101) (lf 9298023808194401697948) (lf 1941737) (lf 16644104312)) (node (lf 57727112224777) (lf 11953868503918561476612) (lf 59380607877168) (lf 12080185396))) (node (node (lf 918828892453732484) (lf 103916265447589) (lf 121510599237781) (lf 140754603065534)) (node (lf 84022336846697872777953286) (lf 9150449853405433495704) (lf 6241820701) (lf 12214902838)) (node (lf 6375596055) (lf 69823216672815) (lf 8121032807) (lf 589841)) (node (lf 8560118009301034107016) (lf 57729259987013) (lf 8389566517) (lf 12214681654))) (node (node (lf 270353) (lf 104465954168998) (lf 122060287959238) (lf 3227907)) (node (lf 18143619768329) (lf 35738222026797) (lf 1135028616360984732) (lf 16643981317)) (node (lf 2214830105) (lf 140200551833759) (lf 1941613) (lf 17046683665)) (node (lf 11879686309) (lf 1679437) (lf 4464643554372395663416) (lf 117660629778496)))) (node (node (node (node (lf 1351813) (lf 138552693194836) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 14966972619) (lf 8255135803)) (node (lf 29139004465171) (lf 66524279119913) (lf 66526426865689) (lf 3227927)) (node (lf 50031738740763) (lf 139100906021045) (lf 1004422578034032798) (lf 1105992)) (node (lf 56628540153895) (lf 7121298999747529801888) (lf 61030076833839) (lf 11274879016))) (node (node (node (lf 368657) (lf 17046683750) (lf 368657) (lf 368657)) (lf 3557187619) (lf 5704933395) (lf 1153060608667254972)) (node (lf 117110136316053) (lf 106115288703145) (lf 122060556427418) (lf 3219847)) (node (lf 10537361557) (lf 35738356244535) (lf 1941669) (lf 17046757502)) (node (lf 101716168335525) (lf 43435608825923) (lf 958515) (lf 12080431156))) (node (node (lf 9961593105864873607174) (lf 103366442524836) (lf 120960776315028) (lf 141304359002361)) (node (lf 118207768879251) (lf 4501284810151336230938) (lf 68725718556701) (lf 589829)) (node (lf 12819112095) (lf 106115691405471) (lf 66527500754985) (lf 14362001425)) (node (lf 58827831861283) (lf 3246987285079943315464) (lf 8121147479) (lf 105565599039546))) (node (node (lf 1319057) (lf 104465886920854) (lf 122060220711062) (lf 3227913)) (node (lf 3246879176145877778440) (lf 33539064504349) (lf 8523604059) (lf 17046683653)) (node (lf 106113677910169) (lf 1581121) (lf 68726792478797) (lf 100065759117336)) (node (lf 15906218149) (lf 7315497029) (lf 141303956185273) (lf 136352327729216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14630469704) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468971) (lf 14832738501) (lf 140754200232120)) (node (lf 5570207763) (lf 66524279136309) (lf 48934106603545) (lf 3260685)) (node (lf 119307280507017) (lf 35738221977629) (lf 8523604047) (lf 11274616839)) (node (lf 1351717) (lf 106115691421881) (lf 16980484269) (lf 117657945423896))) (node (node (node (lf 581639) (lf 136353804124246) (lf 581639) (lf 581639)) (lf 4362477615) (lf 8781650092566125297862) (lf 563017030879117372)) (node (lf 46732801187861) (lf 66524279021593) (lf 136903762043093) (lf 3277089)) (node (lf 102815008776339) (lf 139101174472885) (lf 6376103969) (lf 14630469639)) (node (lf 95668787273862) (lf 9445602263833815416992) (lf 139654017433774) (lf 11275157544))) (node (node (node (lf 1679505) (lf 139654620758136) (lf 1679505) (lf 1679505)) (lf 1482805) (lf 46734814781461) (lf 572024230804963390)) (node (lf 7822230220957885309060) (lf 136901614280857) (lf 6241869901) (lf 10200743941)) (node (lf 14832378013) (lf 35738356211743) (lf 129757942939812) (lf 12080021521)) (node (lf 128104984289445) (lf 56630687899719) (lf 1007667) (lf 102266795671606))) (node (node (lf 1433735) (lf 1499191) (lf 4353854988144777773126) (lf 141304291885248)) (node (lf 118209782145171) (lf 104466222637226) (lf 139103053766813) (lf 14362386518)) (node (lf 12819095703) (lf 140200686117039) (lf 66527500509225) (lf 1187942)) (node (lf 1417261) (lf 58829979623499) (lf 7986798679) (lf 12483084346)))) (node (node (node (node (lf 1089541) (lf 16912449608) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 1695823) (lf 8389615707)) (node (lf 10134659219) (lf 31339772715033) (lf 66526426882121) (lf 3244303)) (node (lf 6789122479188201341064) (lf 68723570810909) (lf 122610245099727) (lf 12214255623)) (node (lf 11611218085) (lf 141300197744825) (lf 8523735147) (lf 136349643374616))) (node (node (node (lf 1630343) (lf 14630600794) (lf 1630343) (lf 1630343)) (lf 106114751783081) (lf 5436448841) (lf 141304224653501)) (node (lf 99516071190675) (lf 136901614297269) (lf 119311374647448) (lf 3342661)) (node (lf 981871590655615122) (lf 139100905971869) (lf 51683221176352) (lf 868359)) (node (lf 57727649128487) (lf 46734412128323) (lf 60480388137008) (lf 100067638165556))) (node (node (lf 1417373) (lf 4279896855820162596884) (lf 4280040988602572242964) (lf 141304358887615)) (node (lf 47832447000599) (lf 136901614182553) (lf 68725718605853) (lf 12080021509)) (node (lf 2214846487) (lf 69823216705591) (lf 4353927054535982366758) (lf 12483436602)) (node (lf 8560081976655523119240) (lf 98531217821735768159698950) (lf 8121131093) (lf 117659958689846))) (node (node (lf 1695919) (lf 4353710855362368126998) (lf 4353854987594686316566) (lf 3187075)) (node (lf 7896026205551489900678) (lf 104466155389082) (lf 995415378645057692) (lf 1089638)) (node (lf 2214846489) (lf 140200551866543) (lf 549499634927362122) (lf 16644186232)) (node (lf 11611234469) (lf 120410416455883) (lf 545000433883349080) (lf 139650460008506)))) (node (node (node (node (lf 565253) (lf 14227914836) (lf 565253) (lf 565253)) (lf 12819226795) (lf 7449862223) (lf 8523833403)) (node (lf 1220629) (lf 35737953542169) (lf 5973385241) (lf 3277077)) (node (lf 7969822190145161560200) (lf 139101174472891) (lf 140202699612319) (lf 12885426183)) (node (lf 1368103) (lf 141300197728441) (lf 8523735119) (lf 100066832859176))) (node (node (node (lf 684626317392527492) (lf 868454) (lf 684626317392527492) (lf 684626317392527492)) (lf 864788446912512144) (lf 5839167571) (lf 140754468831420)) (node (lf 117110136283283) (lf 101717107875993) (lf 52233044189259) (lf 3285391)) (node (lf 6241394717) (lf 9298023808194401632412) (lf 1908933) (lf 16912449543)) (node (lf 3837174991453258285064) (lf 14295867589) (lf 974965) (lf 116560312827956))) (node (node (lf 253969) (lf 103916265447573) (lf 119311307415701) (lf 140754602934462)) (node (lf 84023517438318590189256710) (lf 9150449853405299277976) (lf 8389369933) (lf 12483338298)) (node (lf 6375858207) (lf 69823216672799) (lf 7047274569) (lf 1187912)) (node (lf 1400875) (lf 40136939708425) (lf 7852433461) (lf 136351656640566))) (node (node (lf 401425) (lf 104465954168982) (lf 122060287959190) (lf 3326211)) (node (lf 48930482233367) (lf 35738222026781) (lf 1826911) (lf 16644087928)) (node (lf 4362346525) (lf 7084410014100092207262) (lf 8389501035) (lf 17046839422)) (node (lf 12685025453) (lf 6241755211) (lf 545000433077911608) (lf 119859653066816)))) (node (node (node (node (lf 1613957) (lf 139652204838996) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 16040714443) (lf 2072701)) (node (lf 46732801122323) (lf 66524279119897) (lf 8120901705) (lf 3277079)) (node (lf 50031738707987) (lf 139100906021037) (lf 1144036915530023070) (lf 14227767303)) (node (lf 56628003266595) (lf 9445602264933595545776) (lf 69826438324303) (lf 116559507521576))) (node (node (node (lf 630801) (lf 16643981418) (lf 630801) (lf 630801)) (lf 3557187603) (lf 6107619411) (lf 2089087)) (node (lf 117110136348821) (lf 106115288703129) (lf 120960977551514) (lf 1089543)) (node (lf 12684861595) (lf 35738356244527) (lf 1613989) (lf 10200743953)) (node (lf 92919941079177) (lf 47833655337027) (lf 1007735) (lf 12080463924))) (node (node (lf 1302673) (lf 103366442524820) (lf 118761551593620) (lf 141304359002305)) (node (lf 100615985504407) (lf 4501275802401721630746) (lf 121510733455565) (lf 1089608)) (node (lf 14966595743) (lf 140200686117051) (lf 57731273269289) (lf 14362484822)) (node (lf 10994736874783114616866) (lf 3837319124235667931144) (lf 8121147447) (lf 12482838586))) (node (node (lf 1450129) (lf 1515577) (lf 1777753) (lf 3326217)) (node (lf 3246879176145877762056) (lf 68723570860085) (lf 6376087583) (lf 17046741118)) (node (lf 106113677893785) (lf 292768064666533936) (lf 68726792478765) (lf 102264782405656)) (node (lf 15906349229) (lf 13758980293) (lf 141303956054201) (lf 138551351017536))))) (node (node (node (node (node (lf 1204357) (lf 835656) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 15906480325) (lf 136904768684216)) (node (lf 3422740499) (lf 35737953558569) (lf 5973401673) (lf 3326221)) (node (lf 119309428007063) (lf 68723839311925) (lf 8523603999) (lf 11275395112)) (node (lf 29139809902627) (lf 106115691421873) (lf 138554371571884) (lf 119856968712216))) (node (node (node (lf 1122439) (lf 138552827412566) (lf 1122439) (lf 1122439)) (lf 4362477613) (lf 5436465225) (lf 4612235521360850026556)) (node (lf 83417800140907063963435012) (lf 106115288719541) (lf 119311441764505) (lf 3162411)) (node (lf 120409073901723) (lf 139101174472877) (lf 51683221241936) (lf 14630838362)) (node (lf 100067236438150) (lf 4765294659) (lf 7449976937) (lf 136350717116456))) (node (node (node (lf 1286277) (lf 139654889193596) (lf 1286277) (lf 1286277)) (lf 2213861519564692815892) (lf 4280059004650550607940) (lf 572024230268092478)) (node (lf 1237015) (lf 106115288604825) (lf 8389369947) (lf 10201636888)) (node (lf 12684861589) (lf 69823350956087) (lf 531485236149411910) (lf 12080783412)) (node (lf 128105521225897) (lf 56630151012419) (lf 679987) (lf 105565330604086))) (node (node (lf 1695879) (lf 31339772796951) (lf 4353854988144777773078) (lf 141304291852480)) (node (lf 118209782210711) (lf 104466222637210) (lf 139103053717709) (lf 14630469637)) (node (lf 14966579351) (lf 140200686117023) (lf 16712016041) (lf 868369)) (node (lf 4094009387) (lf 58829979639883) (lf 7986798647) (lf 12483117114)))) (node (node (node (node (lf 73733) (lf 17046683720) (lf 73733) (lf 73733)) (lf 12819243183) (lf 6376005711) (lf 8389615675)) (node (lf 10403094675) (lf 66524279136297) (lf 48934106505241) (lf 3260687)) (node (lf 7969714099905612644488) (lf 106115557187765) (lf 140202699612375) (lf 12214919222)) (node (lf 12148088997) (lf 106115691323553) (lf 8523735143) (lf 138548666662936))) (node (node (node (lf 40134926082057) (lf 136354072559706) (lf 40134926082057) (lf 40134926082057)) (lf 106114751766697) (lf 663629) (lf 141304224522429)) (node (lf 117108257235091) (lf 106115288719529) (lf 136354006220952) (lf 3342663)) (node (lf 981886983952629915) (lf 7084401006900703232156) (lf 51682952740896) (lf 1106026)) (node (lf 31338833158153) (lf 46734412161093) (lf 60480387940400) (lf 102266661453876))) (node (node (lf 1679517) (lf 4279914870218672078868) (lf 4280059004650550493204) (lf 141304358756543)) (node (lf 47832446984211) (lf 7084382990303170461848) (lf 6241820749) (lf 12080685108)) (node (lf 6375612447) (lf 69823216705583) (lf 531485236082032678) (lf 12885426193)) (node (lf 8560118005452542083208) (lf 13826056326) (lf 8121131061) (lf 119858981978166))) (node (node (lf 927837191354318982) (lf 4353683833214512447510) (lf 122610110881943) (lf 3195139)) (node (lf 7896026205551422750854) (lf 1548349) (lf 1135028616763703452) (lf 868357)) (node (lf 4362346527) (lf 140200551866527) (lf 549499634927362090) (lf 16912449553)) (node (lf 12684992683) (lf 13826097355) (lf 545000433883349048) (lf 12885491776)))) (node (node (node (node (lf 1122437) (lf 14227947604) (lf 1122437) (lf 1122437)) (lf 16040452267) (lf 14966989007) (lf 8255266907)) (node (lf 29138736029715) (lf 66524816023605) (lf 66526426865737) (lf 3162391)) (node (lf 1269787) (lf 103916399665325) (lf 140202699579599) (lf 12886007872)) (node (lf 56627600613411) (lf 141300197728433) (lf 8523735087) (lf 102265856147496))) (node (node (node (lf 756683911430455428) (lf 16643981414) (lf 756683911430455428) (lf 756683911430455428)) (lf 3691421747) (lf 6107603027) (lf 140754468700348)) (node (lf 99516339658901) (lf 136901614297257) (lf 122610379350171) (lf 3252619)) (node (lf 6241624093) (lf 9298023808193998979228) (lf 1908901) (lf 16912539772)) (node (lf 3837174995301750325256) (lf 116561924366468) (lf 1007733) (lf 117659824472116))) (node (node (lf 385041) (lf 101716973625493) (lf 121510330671253) (lf 1153061708313116862)) (node (lf 84023517546408279781031942) (lf 1531963) (lf 8389369885) (lf 12885426181)) (node (lf 10805829787) (lf 106115691405495) (lf 7047274537) (lf 14227767313)) (node (lf 58827831877675) (lf 48933703852103) (lf 8523817079) (lf 138550679928886))) (node (node (lf 663569) (lf 101167352037526) (lf 118761685827734) (lf 3350935)) (node (lf 3246879176145877778452) (lf 68723839311931) (lf 6376087639) (lf 16912449541)) (node (lf 4362346521) (lf 9371810785588751483038) (lf 7315742797) (lf 92369177608216)) (node (lf 15906250925) (lf 7315497035) (lf 544999333566283832) (lf 12885737536)))) (node (node (node (node (lf 73735) (lf 119861129461846) (lf 73735) (lf 73735)) (lf 1450033) (lf 14966972615) (lf 563017031416119388)) (node (lf 29139004497941) (lf 35737953443865) (lf 5973286937) (lf 3277083)) (node (lf 10404368998033204142098) (lf 139100906021021) (lf 1144036915261587614) (lf 14228185172)) (node (lf 56628540137507) (lf 9445602264933595545760) (lf 69826438324271) (lf 117659019165736))) (node (node (node (lf 9887797121271134814212) (lf 16912449642) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959873587) (lf 5839151171) (lf 69826438225983)) (node (lf 6641530511650192507012) (lf 136902151184565) (lf 122060489179290) (lf 1106053)) (node (lf 14832345243) (lf 35738356244511) (lf 15906709701) (lf 10201735192)) (node (lf 128104984289447) (lf 56629748359235) (lf 974931) (lf 136351522422836))) (node (node (lf 1433745) (lf 101167217803412) (lf 120960574849172) (lf 141304358969537)) (node (lf 118208171548823) (lf 4501284809600976371738) (lf 139103053766869) (lf 14227767301)) (node (lf 10671579287) (lf 106115691372719) (lf 8121032777) (lf 14630469649)) (node (lf 102816082665643) (lf 3837319128084159971336) (lf 8523800679) (lf 116560715481146))) (node (node (lf 1712273) (lf 35737953558581) (lf 5973401685) (lf 3178765)) (node (lf 101715094462613) (lf 68723570860077) (lf 6376054863) (lf 1187975)) (node (lf 725166411895472272) (lf 292768064666533920) (lf 8389501005) (lf 105563317338136)) (node (lf 8707709976289488486564) (lf 14832738507) (lf 136904835801273) (lf 139650862661696))))))
set_option maxRecDepth 524288 in
private def p2462139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c39f84a7017604524fbc5730c3d27864fb877513c213d44f34a118a6e096a507c307141b174c31149e193ee1dd44f084f50982175c2f1876d0e9612943aa8a090e7e282e24f89d8941301ec03c80e1140f0ae408949f78082011428784f113c213d426089f7140b1db4501c9f90ea927f62c5854693f310c424e852693ef196c252860113ee159c3a149f78cb6129430085510c0a13d402086c30eca27dc3aa843113f21d44165873f093e00bc4fe49f98eaa10c42a889f8940308e4178824893ff08dc12449fd87c20f7c1d483b908ba11dc04680be93f7127c29849f9845216c42c5876893ef1d5449888ff0e7e1d440bb849f0a5527d605a826093e701ec03c827d05160a8c3a5873f01c2129c08949f181c225624f7c49d0ea927b624e85f093d712a449849e98926227a4f0c75909ea13044f049e78ed2279630889c293c7163c2ef86110c8127864ed87548bef173424985f693bf12544e949dd814609324edc49113b310c429349d784520df24eac045008213ca4bcc5e512f1274e0bb852a93a3179421a8978939f01ec03c827d0546044c39f48838bd2220a4e6c229036d272e03d807900ba1bfc07580ef055604524c1c4850baa260a4e4c2290b59271e21a8446938b13044dd49c38b1a19024e0c2b30e9526fe15b8276937b134430f49bb886a112a4dcc4350b9126ce0228041136526de0bb891a936b0fbc25f49b388a613b24d8c5990a8d26be2808640935b10d4268844a935705dc07b48c3805e230a4d4c4310ea9269e11f826c934b0ab412d49a38b1615c24d0c4310b65267e19c834d07420c543a6499d8b3215224cdc2a50be9266627a84b8932f0cec1364995887210ec43c49938c3221a20b8c171013e03da337c6bb0cdd21fe43f805a932313d42954571886216aa1fbc5710ade0fdc1f5498f8c2216641a3889c931b027c125498b85e20dfa4c4c5d90be519fe33f803e92fb13d427d897c930f0bbc311498585fa188a4c1c4351303028c225497f854a1d0a4bec4b90ec125ee19c82e48cdb0a742f8466b8cda19aa4bcc3c508c925de051824a866715d430f43318666013419849758c12188a464c329119125ce328865506ce226a4b8c405076d25be4b7879b0aaa1e8a4b7c5630aae201a4b5c9670b0616144b5496d8dba1574376496b9102014c4b4c3290c6d259e3198635064e22024b2c299005e03f24b1c829094a20724b0c4bf097211ec04884e502552206272888092bf0d8c32a495d864a09724adc2a10be92566253847692af184c32249558b9e0a5c47049538bb215642f649518c2a19124a7c5cf0d2125362e785ee929715642f7494988fa17d24a3c5dd0bdd251627b852a928715942fa4941869a23aa49fc47d0be124f61a38642927715842f74939858a180a49bc4a90c0d24be2f1892e926b0d1c475493388fa1812498c2c50c0924be1a38644925b0d04322492b8bb6154c494c3c50a8d249e05a81290125249614e88ee8823103c20849238aa617d247dc015002223ea490c30f04b5247e2af85f48d2317742f8467780b619dc348491d85fa0b6a48dc4310a5d229e2e988a68b43177c2d04919855a181a48bc31b0c71245609482ec92270c9431b45a18b421902488c5df121f163c320490d864a096a465c3631195242e1ab827492130dac1734907845206e2482c21900dd240e1dc854692030ab430244118822190247fc2bf0c0923f627a864091f7134422448f98b1e190a47bc5990a9d23d611f826a91e7004400780fc91e31774474444f8c8a10543214449889216e422748ef8b9e17c2476c31505cd23ae28085e10c8923a62e585f091cf165432048e5864a0a9c1cf48e386360b9a470c5db0be1237600a801111b9237e1da805291bb10d422648db855a09d246cc2f70c45235e2c2805291ab139c31948d3894a181a468c4a50c0922b600a80111159233e15f860290eb0d7443a48cd89ea11d2465c2a704e923261938052918f0aa413b48c58cc21812461c43107c123060098011049922fe1618606917b0aec0c781ca9177143c23d48b9898e188a45bc66104a30acc3014247848e16ec12848b58cba18ca459c66111630acc30248af8796119420a8546915b10dc22648ab855a09da454c65d064a18d2453c23905fa0922452c32100a5228e21b85c8912b0ffc44a48a1894a11d244dc4211135227e2e685ec913b175c321489b843a01ba438c5d310e1226620081f100a5225e0cd8548912b1004319489383be0ba2448c19f034221b64368004911f0254225488d86de146432c488b82960b9a444c1290975221e066826c910b066c1354883819a119a440c4e300a521fe3458671807e19c4340487d8b16152243dc66d013a19ae335800490f3001401f866b0d7219fa43bc65b0ca121d618782e690e7178c1a6864290e30c1c310486f8bca151a436c05b0cde1aec345486b8d16016a434c23f0b9117de2a985ec8beb17dc2da85f490cf038423b48658aa617642f7486381761172430c55310bf157c403485d8aa61eea428c851109d215e14b87c690a3214442b818f10b71f1c150879490b3154c40a485790a20a3c145818f0f312156244849d1005214e3e4848d0f99214613e825b109f21343e382970f592136142828b0f61212e425849309122042425c81908fe2092424c019011e04ec095805d00a5) (ReplayFast.packedGroup 6 0x226e016889a81d300a407440eb805203aa076c02901d903be01480ee876f00741db40c580320312119c07d0465060603d8180834f00ac0d341a5805606920c9c01b03252aae03d8aaa95eb0ff41f74af382ee0a541bf4af1829613cc0288336954f0ce43214a9f8b9e21924a5c94b1032216454f827d058e1e0c552c4a10be92a7e4a58819154e2a7c1ae881d06ae1f2c5528af09297252c5674aed91d620424a5ca9f071a0d5c3e5835d103a178c40a8aed10322a9c552894b10012bc62f188590bdd2bbe23d881095db205454f83570f960d7440e85e30672198440d858f0c12190a575c5090c812a9613e828515492b8e2508924953f2a7c400855510291a2e56a88168d031824573859d00b61a2c35d868115c615f42bd803e95bb12842f84ad98ae616b2344c68900b52ad60f881e0953f2a7c3e58ab5103217744008add156a20645538ad895d305ac29843b387be0f841d383b295cf135c572c30d0c452b8e310861f061a0c2c26a803e840f0824103826a95c30d5456fc5070c892b7616382bb0f061ed42518924813f027c186824a95b710f42324ad9953e1f2c2ee8a4510012b5e3058ad58aea1882569c4c710252b461d483d8958708dc2f480cd15852ad655a8acf85922ae255ac66110362ad440a4acd89f6279255acab510012b2e30486208cdf19bc0024ac9898e2882355c6b70d552b1e04a824a958b0c5431a4ac3850609ba560c60d157f131c30f4abd93ca205a55dc5e7033e1522559c50f0cb12abe14285ee9557055c09c817e953f2acc40882af12162aac40c87590e3e09cc0d18aaf103a205454f8ab98ace180a54fc5df153d2ace3ac82af12160384139881515562064073880115622acc3018ab78cc2206c55aca81102d2ace2fc81bf07460e740a1817e9563159c3034aaf8cbe2aba555c2af121617ac555884b01c212843c14aaf8ca61954211816700dd2ab621e881295570abc5538aa9902a292e2a98a4a954f173c552c7b51547063c4904aa1818e09e254fc6610cbe206c40e874d0b1e205254ec8730c862a6e1a087c695332a642f185e910512a663e685e10fb12a5e2ed85dd0f992a5641d85e110412a4e26f8637152312ec25c81fd027a22540294a8f8b7216d4546c0cd091e11a2545c22906820df2544c21703c12a1e27484e700a52a161ca838b04e52a0e0278051065d0dde0b48376950310c42c5855514ff15d42d54a7d84be096c0a380c094f70d8406e827494f3179c2e44a778fce0bdc3fc4a75847e29ce2f3888487bb00bc1ee490580562412538c019003a1172537c239046e1f12536c4a508b529ae399806e94d310f42e449938bd2264a344c6b90d11299e1e284f70dfd299600c801d08bd298e241889e944f1964328835d0cd1272e2ed89e88d3b016c069868f0d6a1a724d4c23904911bfe2f2846480bb017437f89a9139528662db864093971d942f2805f00c21da42d1858b10ee1dd430889ae8e9b18244d745b38c12187a079c2290b6501763b889a90eca2864531858f0eea289c3a6860f00be197c02e85890cb20dd43a8804100860cd407984c1141e272c3a34a198eca1bfc3aa83c510de27563b285550ea903ce3b884c101e616e450c40f38eca27543aa85550dfe0f1421884ab0e7e11f42f284c107be11a4079853094c716242c786510ee9298617b862494bf174430f4a5b8a02163430885e10c8126ce2c5856c8dff1d744d489b30dfe296a52ec17706fd296e23d8061008a294c5124a598c2a21ca52bc65f0c0929563048a0e8dff1bfc03083ce94a702444da4a518c22190a527c58f0ec929360c781c88bef17642fb4a4b8bb217b2524c09105cd291e24e85f4948b12742f649c18bbe19024cfc07d00f60ce44cf89c10745267e03e807b133d290e114838293b3121c4ec495789f6255a4d9c041008a26cc2784a1994421da24f9c4a30be9272e1568a110c0d26ce3aa8a430eda157c50c89b300820114522865d09da1d4424e89cb13e617d2522ca430ec213043ba8a450ed92866521876d14321d844d484c10eaa19443ba8a4589f627e2521ca190ec226a43b486170eca162c52286511485291632d8a438eea177c51d4a13890e284a520c3c508620f6251fc55f092e227a4e5c55f0eba17d44aa89cb0e8d28f62eb8a3b89f6190251cc3410c851a36346805a946f0f142344a058abe17b2501c3390c9526ce23e876100f601e4020804509da13c44d98a0514060434255827d146b1d5448f876c940711f42608a030eda12943aa8a130eb928ce2ff83a2942713dc4ec4a0394061dd44d485eb08fa1d5450984ae9407130427d8a02945f10f42334a05945e1dd427d80c708fa28143ae843d0bc2119a502c4c1094a2812518c34d0c8928be23e89a9145e12943aa876d1427247c50989f30e9628b43a84a2f8eba10f427b8a2f0bca1d92517c75d018e11f42334a2d8cba257a515c5e9145310f427b8466944f011402084f1135201840228a1b144b1bfc361800a8c530c1c2e986289447172c510c60b0665287e0f082e4943b124c2f84a1b825226d250cc06100be168a4f0c60b0c4526a64f084f5098226a429349e193c21d742438754942f183431149cf8c1a187a4c2c60f1309272e14582a3139e1d2c39f80d90176272a478c28b11e1236630788d8942b00bc0da4a1380f601e413e82850522)) (q (ReplayFast.packedGroup 6 0x2cae27d843908762caa5bdc4a90c0a0ae4165882b0b1e2a72595c7250dce19bc0c38b2a8b3f0d3c321859f105926560c3818913292d5606380f6965708e414c89dc957b2dec5b2864506820ce416b8abd10322ccc3fd8bc50f1a03841588274957b2d943228341069e0d4455e8bc5165611f42548b54978b130c21b8980978710e421d866a96bf12a45af4b2b8c0a2de45e182cb16552f0e58d87c697831e8427d8b80930312544c04bbf89ea031c4504bbd925a1ec25ddc49d0f652ee65a685ee976f10c42c685aa976b12943004bb38ec61ca443f4bad8e5e1cdc3c882b90fb127b625389c381c211d229fc9c30a7e2eb427d87a10f7220bc14d89ed10092eb629f8bac976305e42984baf8332065c43649c38a7e270c5d6c8450f861eac5d5c29b101e15942f74ba9894e11624e1c53f13852e9e262842b0a4d270e5d38b7f1386281440449c396ca270a5d3c9e51012127441e4ba581c209d229fcb8b16ca14fc418884710722e8e27d890e974308a4397453f894a18042a8853f09ea11cc1dc8ba1107627f44204ba189f620ac2c785468a7f2d9429f8b850f852e260cd899c8a7f14fc252860517121eac41d880f093e1e4415c82cb173f1f6439987fe8a7f08e45c4880f086214fc2608526973b10c45cdc7ef05661f2231dc431101114fe252860504fa18045368459012a14fc12582ef0c752e664ed8802972f052c2764b9588fe121c4004b93900e2e4626189da971f243c41c4b8b96ca2e2c41488330f8608e45344b8d84520a4c1be4b8b963a2e265b28b84970f0d341364b8593ca19042c7883497072d3c2f84b8193ca1e925bfc9e510792df61a8834f10fd2dee4f2882c96f3181415982b90efd2dde2558b75857218125b9c9e50f79047608e887896e312ac5af4b6f88620f7a5b6c07700e614ba5b5c76100121a6a5b4cb4b1031001601880050d592d9e15c860296cb185430d883296c71a5c3464b61895a18125afc2cb0c092d760bc8b5b8cea1a925acc7b909ee1eda5abc81309ee20425aac7010e7a2d443c34b538d4205e25a8c4370986149c295841100b61a940bc813308952d3e5a782a1052e1e4a5a7c79905361ec25a6cb4d051e0a6c3d64b4d8f260a143ca4b4b853617c25a4c6150c261f8a54dc61515352c7658e8b4789f6140440f4b1d905213dc4194a9b95362c725a2c4c7105d05ce37987310ed61e34295852702e605b45a1c42f085221fa5a0c0bd0646097259fc0cd08d52cf659e8795054a1dea59ec291051e1dda59dc49d0f352ce60b1812c966f131c4194b3582ba05fa599c7d50fd22c6c4224b318c1e182c3f34a97952e17b2597c02d005211da596c16701d92cae58d877a9653105c03f4b278c1a182c416499d8bbe2672592c4c710592c8e1a0834d0f8d2a6e3228b1b15352c8658d89e50fa52c7e0b1812a963b1f6c49787c49637178c5184b19893e2c5e218802f07bd2c56034851e9627006c00c825e9623019c031851e961f183c30487ec961b059c0754afb95f62c2e24e84a10f012bee3c6849f101523b657d88ec9613059c077403780f200da583c45d08b610142788145160b00dc08a4aff95fe1e54144877695ff0a7c143877a8e4f2bf43938aff0c3d2c0e22e814908b12c06072827495ff188417e84c70f712bf6306860f0fc52bee24484a10f09273e244800a91ef131c34d48ed904a122c3c6473b8f6e12243df47278e4e273c3f1473786760a1c1be47338bce1caa397c177053e0e0a395c23f06760a1c4424727898e1f8a391c287033606dc007871f8916220a38dc47f1359120624089d08e2f177c47b47138b962be2005c6e500151c3e37087168e171b6438947078da61c3a37cc6f90e151c0e37a87068dd31bf438146bb8de21aea35cc6dd0d711ade36786b68d6b1b1c35a46b18dda1ac2354c6cb0d511a9e36a86a68d371ba434d46bf86ae23b2037c6c300dd009e00b8026806f005c01b4035802e00d2007c071001d00ce0388032801f007c0074033803e00ca037c6bf00dd0026004806e80171c8c00547178e3e002a389c71700151c3e387800a8e171cdc00547078e66002a381c73b00151aee397800a8d731c6c00546b78e16002a35ac70300151ac6395800a8d531c1c00546a78e26002a34dc72700150196032800a80c7018c005402d805a002a015c02b0015009e013800a80cf019c00540298052002a01fc6a9007d001635480048cfb1aa433e405b8d6a016a33ac6b50ce919ce35b86728d2f1adc34d467b8d6e19ea349c6bb0d611a3e35d86928d0f1ae435346858d721a5a02dc68f00b500fe343803e8d071a0c01f46758d0a00fa002c675000919ce3398004935b17444d648af8bca22ba448c023112125ce0168972813f174c04f4ae18bc62b82573c5d315cd2a362f48a8c8e9b17843a64171852a05c24a0c615128124ae2c5892a95f3175c2f74a7b856229ea4c2c5d313092556142894e879b12244aa40d5804203520bcc07302f102a600880a881af008406b40d38042034a1d8c025079900c600a83b0801f003c0184033801e00ca053c011014d2bde3308ac495470afc4904a0985762a8a4b8c4a9141110ce00e897080ff01fc21943d1805a0f421e7c02d079d00de0138036817f006405f40c180320302061c019018508c603e8230846b01f411a4035804e00d20bfc07b02fd) (ReplayFast.packedGroup 6 0x2142e44bfd88b620621edc6810c810eee5fc823911822f8c33a869505fa092c04a8671069e0d4447488190e6221ac282845b08be0ea4405842717f6025c0178bf507760f6a5fdc81901521e340428081094e119c4124bf98ed623a45fbc49d0ea52fd64d48be3030e21e2041c23917c6092c33a80830d3e047a5f9c64304720bf410282d897cf12a44e14bdf830e2f7a5eec43b013a112a5dec84900252e0e2808ba50f3d2c7e19c8501174a2092424c4d113090c9e282832680871a24021886a848f124c474401385ae091c00987c30d9e1d1c3e0861510921ed426f8a9109ea2ef44b3c4df0c6618dc58f8a9090931f0442487bf12ce18545c14bcf8b1a1ef25c1c7bd0b1a190a545c63717ba18d24b3c61506720d341a087ad0f620acc30287bd0b1a1904367874712ce13d42808be7152121263e084930e8e1b3c4b58b82808719fc021866e8027212400987a9108e2a2c3c78bcf0ffa2fae1a08994979f2d8c42180a3053208e45e7824a97bf10e421d866e979f028c24a82ef179e2f7a224c3af08912f7e30a88f910712f3e19c834d0fae0acc1cf816b12ca20325b1c49512492a2e3d48b630536210c1498a8b0ff92d8e30a87a9143a210c5b187fd06822f3c4758826979f06cc3eb873310712d8e50e8843151718545af88270a022e3a527c7d7140309b432280c7119906ae30a88ea8083031c23340139092091c54580130f5606ac14980410ffd275e3ff899585e22bca0d5c1ab0f5601043ff82f113ad25c621a882883571eac5958845035611fc24a88290f2201040d984458ffe0cec3ec41ab847206ac3c880a300821ffc178824a83571eac5958845088a20a402087ff06761f6415c86030aa2203c500883b08620f141ef81ab0a95111611c80410ffe0bc419d87d9036625dc3c841b389522dd2020c7750dfa25aa009c041002606cc3d38445169d1d762808bd8888b1d0c365896a8367004c020829b052606cc3fd42078b1a20f2009c041040e004a215c07100ea06e21d6c4911015081e50e81b38dea1db44b540138082004c3ae404388720eb4223401385e226a4020804312e2141c28285010682190c0d984f5002506ce1788af3143a035611c824b013a1cc43b5826d040e2d8c06a401386820bc45798443002611f442584930f1a270c3ea401386820bc457981b3002617c43ea41b38be21e32009c2f104722f5412585f10e621dac41280e108f60ee440585c900262654222842b07b606cc1ec49718c8a0d043aeca1d0ff50c9e2088526808728743d34041979e010414082930532010c5e78a4f05320a4c14086410a020c9c3a5873f12e21d72193cbdf17d62de2021c7c717c22de43f9847d0fde140421a8465078a1fda020c327179e293c16b8bf109ea01045fa8bf280830104021805d065e18da5facbed0b0a22045484bf397d218fc31a82ef13ad2fc6322834117df27943fc4a4f97da293c4b54bed8b1a1bc25f4c58d0ff1267e16582b30ef50c9e320850109ea08e43218a5906722fa44cf8bdf056618141938be70c6e0bbc4bb8beb92d61b9425486c697cf2f9c318839f073a07dc118888100d21b94254817e97d3190c1a08239153a1b643a887f3152222042c2863505de25dc5f04be789ca25a2193c6350c660bbc193805d049622040518be58dca2d7c3634be385f206244d44be18efe12a45bc4bdf8da625aa111c5ad0b56088c5a14bdd8b0a22025e7cbdb0e861b2c5ee84f5152222042718a390f32232431a81f70c86296419c8bcf0f292f763208bdb8b1a1e925ecc43508cd2f5e066877697ab08e417d80a5049521264248a8b8c2a279e30c88409093091c545884913cd2f4e004802a97a300bc0db49e78f52210c14d89e6979700bc1f049e78bde1594406484985ae212437e8775103a137c31b8633152207f44b58bcb065d212642489e710312a4e21785aa93cf167c3ce484989be29945e8884905360a4c3b6896b0ff5212626f86370c6607f453282d713ce13d454984bb09720114030884915ea117a4f3c4df14ca0b5c322834117a6279c4b54bd389be18dc31981fd0ff60cbc0a3893f08b52c7e19488c9112a101c25e8b1f08bd2f4626f8a650e862a4427a8b809783092c2f8809508fa116a545c2471516206c4238b8f0a02209c25286051072163c3218a5906821f5c15987fc96f7163c41c4a8b95161dd45e6881c95172dec3ac86e10f3a2f0427a850110222a44271888117a216145454bd184fa0a6430284a90f052f3e159839c95171b843ac863505de232454587f0952318dc548863297831b843ac896b125a1fc25bdc23909be18dc5e68b7b17812f3626f86370c6607f45328a930b06014c5e5c13d028e12f422f8bc988362bd25e0c4df0c6e18cc0fe82d700821d74197899f11d52c7e0478b1e96f70bbc2528a6d0c0a025413e824a848f091c5bd87c2971727a42b287b296f71ee455ec4fb16e514fe2c68a58848f14fc5c582470f5620744198abd1656211255ec81d098610dc3d58abd13021e4255ec4a90c0a0ae41658b9f1075091e29f8b8b17822af41234b6589a6133c3384abd97820a6c50e8abc96570a6c50e4abd9782167e14d85ef0aca2002123cb65157a13ec283850510261b9c392875f105e167c435868916f61e1c595824713012f1e2c78a58848f028c14c84d3099e19fc17c8189048d))) (q (q (ReplayFast.packedGroup 6 0x1e6a208c33906821e641588b82810b021407fc0ff0363206414d856115f103fe07f86150c822d2c1034085882613d430a8013036210443218085084f01dc0398530836311f4249884b13861e32042c50109ea08e45a5878d104a038423d83b91016021417d80a517aa093c0d881af16dd0216042837b0ccd0216282850716961cc4405859708621a240424411868203fc5a587fb163e1e3207fc493075902163508bb081070d441a7886a8027020c00982d7161e1f0c20887b5010a109c59b84c109ea140429285210f6e12944508a6d0c0a031c04a827d01fe03dc3bc473b847e2e1a213c4110f6a2cdc46c87b10a022ef43db8a59094a22c43d6408581061efc00982d7161e1f0c3c98085054a109a069cbbb0f7d02163bc87bf08221ed43a287090d9a021426a84d717162c6c32286410f5a0ce41a8834f06821ec41588ba50e761edc069867105ff0bfc2c08620971713d428085210f6e27b41fccb4d0be102163bc87bf08221ed43a287090d9a188c30f88d905de0bfc18087b117162c6c32287ad06720d441a783f9010a1cea5c5c77909ea14043db89ed169a2eec2f84b37979e1902208cb8b0f7e104459b8644977b188c30f82ff06022ef25c5cb8b0f25300e17b8a5c97f71d1c00486b6977b141428387450e121b342cb886b0afe19c259bc5050a0e134430f862306020bfc3a287090d9a15fc338886b0d33165c321441186821ec41a687ad05660d3c1a8833909a21d1438486cd0c46187c17782ff06020e7c0b58411092a15fc338886b0a0a14aa208c3410f6213443bc8b5f0f6e140423f852a87f30c9c34484110d420fe45d8408581c20ac41ce8279041a0692041c013010a020c59b898481070214009869901060a64140808500262ef45fd869f0f9e2ddc3c34bfb81060a6c009808517812b4e2688ad297832d144c24083810a004c04186998d3e1e82041c08505ae004c58780830d3e1d7c39286e70d312d4e24e880481072ef45e0869f010504ce5b683270a561a240998b5281070d34392875f0f9e2ddc041878697832ef434f882f130a130411c82fd17812ef642488130d3f131c4c24085977a02143d5881d0d3e0a0414d82990fb221145bb87908d3f2ef40428013103a1eac08f884505fa0b5c587898515ce135434f4bf982aa13fc435469f89821dcc39c86fb0472092c04a8a6d08b620a42558791012e2fd421f85c8823f261426082fd103a08e45e04085977a004c16b8b0f010a047c3ce869f0c8a09f4280879f15da23443d34aed969a0a7422087768d3f1914280879f04720bf44c284c10a4217c43d38ac714d9047e16b8b0f15da047c13e828105360a6434f864497e71db44f68ba50a2214341af8a6a8d3f14040ee8b5d0c0907763ea81dd0f19047e57684b315ce2cec32280038472140400188c1023e1d243ad84a51401047e57382390b3e0084136870c8007261429285210a0213d45f9800300e21d6c4f688a10e7a031c07d4003930a141c17e8be309aa2b9c11c859f0cea000c34f811f05b52cee5fd8bf90c8a261459d85210de625543684bfb97f219144c284f50a0214842928b3b17e723cc37189ed0d892cee4c285210b3e17c43984aed882624cc14982990fe21e0c5af8aec92671c743ab86df0d332b9c322859f8a0a141c4c284d517c619c45f9886a8827167c40c4085977a0b5c0098b0f06a20d341a78341010a1e743ca87990d321e9c1598605094a1e7c57387050e8224cc43586c90e820bf44c2862109aa104a499c50111cd1a66054829d069a0d3c1a8879d0d031e543bb84410c821c1436487410d021e92209c5810ce1034e34c886b0826022623584650112034a220c4f50a0227b43cf4427894223a2054cb3b11d102165de82d700262c3c042827d17f61104499834d053202a45918b710ef502a61a08c0316f212ac5ae84270f01020612780810151109e28086c50e7a0d041a7835105fa2614573862109aa160433884268883021414c83410fe21e0c5af8c0910210206040844108cd1046338841110d5302628083410eae1b7c601834f06a20bf44c28ae70c4213542c0867111ce21aa5fdc01305ae2c3c5de808505320a6c13e8bfb069a1f543c68339174a301e4128bfd890e202a5fdc01305ae2c3c5de808507c30b5c587829b053220641a687d50f1a07741a0834f06a208e417e898515ce130426a829905361dac39886f307c2202c213868f0ce22fec351c189049d109e351886b02f2109c29743e1853620643b587310de62ff404a84591016093c1d481b1031206bc33883e1084e21aa0eec4f50a0227b4412408586820d341dd81dd08fa02143a788b10e9102161dd81dd08fa08e417e824b012a021424f8801180b116c343c4c1130907761a0834d03ba1d3c3ab874905661814252875b07b714045b641dd86820d3419c84b3010a020c010801f00461c5438680fb056605ac1d18603043e15440db408385fa08e404f8be3135223041a78351130a135404182dd1182027c26a867f0d121414343818707b607725aec4a509561e12208c505064e104426a8b5d0a5d021617e823904962f8c460898515ce135433a86950109300e38a871d16e21c02600c7cb0f062f9c4084bff81c2044258fc2b1163d0eee11c82fd130a2b9c26084d517f223045f1824b0cea025434a83bb08fa2ff425080858152) (ReplayFast.packedGroup 6 0x267c351813513091abe2a886068d471c0438689ed0e4104d61a683390a02135c27a85210a0a04d404145218e7a1d244f6875a87c313ec30a82990006261414c80f10a02141427a84c109aa148429288f30d461a3c1f087208d1f1a3c04146a387c21d6a343c68707c116a630a82d7130a2b9c39384d5098e1604373875f16f91656165869f0f0d104603b8b42826b130426a845b026a025406a8670826b1b443718ba50d8902a630a8b8480b7020430a82390026016c3d486610f320d0405484f50a021e7c4ca877709522f9c3ca827f140102a633083b10f31016e04086150472004c02d80a9103604d43fe8341052626543c783b10a02209c2d484a9149d0ec61a08950826b0dec37b876f0e6a16542838505026a1e3c2d487d7050229642cb8be317aa21ac5a18b65082214c4248880c826b140428285070ede1cd430a8495026a190c2cb858f0cee1abc40684310ac600bc1d84135892a141437b876f0e6a020c40684310ac604d22cac615171d02a633080a90b291a0607084a9022518fe07084a9140d165622784f50a0219b430a82390efe1fcc5f384a916461f1c1408a00889f18545f840a98532185411c85950c8a190c22785070b2e2f8c4c688c1132a1fc43a787150fde1254344867f1686158c05443b197960f7c1d583b08b2b0d043f886d70e9e1c543f784950862158c2ca85050c7d16562b18431092a185432085950c7f020c09ac68f01530ebc5e5405b8c2a02a431f883109f6016c49687fc80b70204054863f10621a043c782cb09f61bdc3b787350886185458d86450fae0ce45d28827101a121c09a805a8d0313ec37b876f0e6a185432286410b2a020c40686810d1f0a644c68be30ce11a0624f8ba68c7f18fc336c3410cc70bc45c6463f8026020433087f509f62fba054c081015218fc30a82390c8a23ac27a88271142031c331878f13da1f5c140826c8cc718544758827094a191427a84730772203424f802f0862158c1ef463f8152020430a82d70c7e137c532864511d613d45ae84bb08b603fc05c80af00c604aa31fc4df00260204330861501e2265432288eb09ea0f843f940a9810202a400945a989ea14042d443bb806e045206ac23905f21a8a054c341069a02a41dd84f50a0218fc06a86610fae1e3c2d4cbe7104d035630a877f01aa2a72054c341069a03c41dd84f50a0202a43fe87f309be0f82054c6610152209c25284730c0e0ee42a88b1910190f8653680ff09750eee5f7866113ca20fa1a8c5a9097102a615986610fad020604080a9077602a40408bc101521e9c04080130c3a198c1a8828105321f543c6827d17e620945fe80a901021e9c1a88281053218540ee864508860f821a8c3510777212440c435187761e9a054c08101520a6c1a8841390921e721a8c0a901020a6c576829d050a1854322834f06a21a02054c081082602a2216c5211309104e0408247082602041ddc61515ce110c30a83bb16750b7e26980a5137505362958527029a05e42178b5a826b10c44ec81350a5d088e063826c810b10b42bb85aa810302141118b7e80b7185432286410b2a020c347823900b60be40c4808080b70d441a7805b0d4a0d0416f4223810a088c5c045a982c612f2208c17900b61a92111c29b127503fe09d808f017d0216042861501fe1e9c4218223040e190a111c4fb105e1dac39885050a0e0d341a0863f010607743fd829917c60a6426f876b0e621db437a86f3131a19c41f9880b1192158c31c857304450eb6012801f16de1c6207fc08501fe1274406849d08fa13ec27a880505ae137c22c845b097612e40d8c13b011e04ac1fe806b07dd03fe0428b4b15da17c206ac9ed0fe5021630a808501aa19141a8834f068203fc3a087050f421e9c3ce84930cda2d4207fc0ff17062f145b1882e81ff06c430a864506820d3c1a88b2b105e1cc43b583ad16a1035627d87a110262cac4174085810a035407f87a70f3a124c26989250c2a19043a08645069e0d44382859500b61a94249834102f2227c2d4852e85bf05e4102cb430a5d0356260823909ea148406a87a70f3a12ec08b8205124a1dda102c7050d921d0428285070c2a104432182df05b6079c1028b6510d510461a684110f29035629080d516d20a64290852501462c7c03880fc963f0a6428285070c2a2d8c37987311666190c2cb8b1f10d52cce5b187310de60a642828083163f2f8c5b240d58a422da42908b1f01aa2d2c3b540d58a0214142838b330de61cc43ea834d0502296406a82f916ca165c4354b338a422d2a58fc5210a0213d42608b4b0f1a209407086a189720fe623d82fb88320f3a0b9c2f105b5021630a82d7010a05cc58d8b330f2a2cac3e5417382e61e9c3ce849307f105ce0b98b83053214142838239092a028c2138b630de61cc43ea8a590b2e2c7c4354173882605cc03b80730ed6124c29841738a0214142838b2b0de61cc43ea834d0502296406a82f105f60be42cb868916861a840bc83ad0a6102160428b37170e2e0c14c86150c8a0d3c5b18be3092a03c40b94b37966e2e1e3d38b630f392cde59b8b8395c620624c6c23905f6263259bc2990a0a141c30a8239092a028c2138b370c862d8c37987310b2e2f745f18bd5049a061c0214b3781460a64282823916c61bcc3988083163f26045ef824c810b02143d3879d147e)) (q (ReplayFast.packedGroup 6 0x173c2e44b6f800e182c30c86f917621a9a24dc49b0d6911e60038437086a2dba231c5e7051e24ea1c3c6d3009201bc2118421083a069c0f08597000e1ac423c86f10b12012402588f717060e1c2c38bad08c61ada23cc0070aaa1ae2231c0070d6219542f38589000e0ce45de86cb159e1c0c5d585cf04da151c2f980c708c611f423c800a977b179c0cd8ba704d52ec61ae831505c92eb600c801b064a09825d5c27d050a2e3a5d3c27d05022e3e58986ce870f179c00e8017000e006c2a2855117161be431a8655070e0e140e488970d512e2e2f380190036182c5c586f50b92174c3678b8d857e097a5c5c5e70b9617225c1c007047e2e0c1ae86a691ef179c37880070cba197c32686f90e062e0c2e5860b0b91165e37880070b72165c32e86f911ee28822cbc047000e165a5c3c35d0ca9165e32a859706ba04aa5c1c007047e08dc35386cf061e0b9247bc007098212e447b45978d86001c25f869b087a10dc005870f0b2e11ec25380e8931311f44c44b81842208c25bec33909ea19625b7c00b0a1e1a6a5b4c1a306be09e25b1c00709821344532870e81eb05ac0638019002e11f407a810f0d8d28e630a8a3891872294461818096b70a2c3484b51879e11ea500c5e314012d2e114811e9687012400b801b1677073c0e9820d04652cde3198b338ae616aa595c2ef04952c7e0cd85e70a912c662548b07859a1812582c6530a32145c1b2806e95db006400b8bfe8e6f08a439b4727878a1c9a242c48511052b9e08a811102b20602547c4c113b21b72527c43d12f1281e0bb853093530d7432f865490df0f14437499f878a2c5a4c6c4d10c4525ce2e8895189a22362499c47f086a220a496c007124b25e435848f3883612f2473c4a514e1237e14488d78bd2221a461c15b0ca91d8632d86050032005c003876109522c2408688a582ba06023b0c8770caa08741ba816502b60432393c58b10dd1bde05d825c8daf179423446998bca1a62368c3c515190f2e1e483cb10d91a8e195832d00a51a661e2855d0a951a3e1e28a8e8d0f0c7418f8a8700a6101c3194089886a121404441ef85ce07bc176468585ce0bac10a8ab48d0308a42b085b08b530dac172459f855a09ca2cbc97308e514962ea82fd0495148632f8b5e887f057c07443bd887e0ef4234442d812e08f4125441388b611740a588de87772d0445243b388ee0e0620f83ce8603031c5ec42ff811a02fa127c0a301f1091e14a8976835f01dc03a85b0832f160c46b40d3804a0084234408981461132009c01301121f0c30a87450e121b3406985070a0a06bc34c8196835f141428386150e8a1c24366834f032f1a2417f81970cfe13542bf861e832f135c180862281a702243e186150c8202240c3401381121f0c30a80130f82034c33087b10682190c0c3cbcf0f85053e1d887b0823f0a7c0bb838081ab065c2a440d381121efc06980890f2615842f6409f81fe117a044c013000602243d5811f108a027c01b8849103a0a4c3ff82990f220a043ec827d101e035424388290d020e4c5d240d585321e44255880f130a110c2b1843105fa1dcc37d823909aa135c0a7809501aa093c34181af0d560eca04fc09f1092207204fc09f085a1eac08f884505fa08e41258095180a12ac3c8898504720bf41258095101e158c260841308bd027e17e8239049602540c387ab023e211417e82390496203c22187730e721bec12384ab12c61e4404f8097130a13542208bf4848f0254602418788fa30120a7c4c108b5047e14d8247023d02260018013108e14843d586610ffe08a414982f10472092c04a83bb0f5619843ff829305e226a40c38239049602545f180890b2e20745ea83e1013a1e443d582290ee61ce437d838306fa167c0a78525067a12a441484ff0085165e3d582290b2e137c58e84a50b3d02263d586610ffe08a414982f10472092c04a8089077711f42cf40898cc21ffc1dd881d0f5608a404489db101d02263d5829305e226a40c382390496027404a83e10f222f545f187730e721bec267867f0e6e0e0c2cf816f0952203c04488288b3f1eac3ba872f07062eb43c8816b16090eee33087ff05e208e43d5829304960254114872f07062eb43c8816b09560eea2cbc22908b612ac39787908b2b10bc1fd85aa8a43000c3d58bab108911061de80a881131a1433583bd0111104e1d488c3101d0206253845a80b7137c22d400380b6000c2098003010218545ed86428103000c1a6879501021ddc2208b808103000c040805b01e22e0427a84fb0a021e84343879e826b10c43cd400380b602040018135109214844a8850109ea185460082811265148630a82fd047219141f082990a42185457386df0e3a167a1f0c29912ed04d61a6813509ea14041f0898509a230021f0c52107c2212438e45218eae134424a842687c3261428284d509a21b7c34741358c2a2b9c17e89850c42135426886df0eae1c742c088e716f9000e02d861d0026000c33240a9887e1192001c08100b60bf430e8239015213d427d8003163a1d8425281350b2a1e1c4f68b070f9e0254140824a826b13ec3af87250dce141430a829915ce16a42cf400389f618541f081350a420a040014521930a140427a86a30a421414283861509aa135c32182fd0c2a165c2c7886b0c4216043758670826b14045ae84f5069a) (q (ReplayFast.packedGroup 6 0x6422e83bd0dc11b0617384798cb60cda1dec3bd08f2175436046cb84fe265a360c007077a143c34d86d3046e001c35886f10bce1af630b85c88783129c53843bd8da60ef41e08133008e060436c827f000e1af449f87030b9e219435846bd801a1b1c369823702661b6413f8019002e001c13680c7021e11f4254842d91de1c0a1e0c5e70dd90ef609980470302003436386d30db2091402480070df20cdc1de83c108fa12a44788702878304cc36c800d0d8e1b4c11b827f0032005c003810f018e0f0438185dd04d90f0609986d90da608dc13f88e70dc2134450785bd04d90ef609986d90da60124003833906761a9c1728a890cb10e160f082ea868b17a411b827f068a034413641ad843e065400b801b0aa206b40e686ca860b09fc19d898a849b163452842058da617a4230823702661b6413f8007018e03bc0af826d02ca0cec0c1c2e70d4d01be3068a0e801b001c00687030da61774571400d8da608dc09986d904fe001c03786f90196003438740cb860e174c4bb400d8da604cc36c80cb068a0d0c003806f0df20c1c2e9827f14e2239c23e86e50dba03342f482370d821af4006842d049209bc1de81830cde2fe443583c1167d032e09986d9000e01bc37c830702ee1b4c13f837e80df001c126800b00de1b7449f88e70dc2125405181330db205dc57982ef019618dc26088688197001c2fc85fd16862594354406f82661b643698007049a002c47386e1127e2bcc1828303092a05dc1c280c7019601bc466852a80df1b0435e800d000e130c34d847708ea107c27a851100de0804102493f82661b643698047000e0ce419d83470d4e1bf432d86530caa143c28b8519167201bc1c3c21705d90e16003824d0016239c3708495014604cc36c81770da609fc07b424d8da6001c2f4848b019a0934387838714521a6a126c6d3019a122c09986d902ee09fc05180f6849718143008567059d04ce125800702661be412686f5070a1bf4369866115ee001c2f185330c060b24354896d17da225c3584133800e093437a83850dfa04cc3878a6514e212943728501151d04ce099800709221ae247bc19b158504ce00381330d6a1b4c221861d070a1bf4023804b09e623dc005893f125a1ae249fc3850dfa012c00384f509f61a6c25c84bb07de10fc20c847a925b13444ed48f78a0224ca099c0070036092c12686f515461adc2e983850dfa182436985e306f61af407884d111ee12a437284350a022b8447583530266112a47bc24d0dea0b2c00c8017022a05ac36e8869886214c2361c5d30c410936125801900360934367830f04c1126e2ad86ec8893084c0f04387803a006417cc4df08bd093636982850b9e0e1437e8b6f15f1092e36983850daa0e1c125824d0d8e001c38186f9000e2eb435b82850b9e1bf41a6823f0bc6006400b8003058e09b4063893f0221093600387030df21bf42f18007175a2b8c35b424b800e0e1c37c83850dfa1b4c5d686b70496093414182f900160e3c473870e871f17545e2424d870a1bf400383870df219843638be5049a11f425586dd071e1b82125c6d3000e0e1c37c8bad0d6e198412582811761092e00383870df2198436983850dfa1b0c34d8bcd0dc22eb435b86d50c2a0d3412580a311d62f921c7c4350a0224b217cc6d5069a08fc46b424d8032005c00382cb16be0454088817b01dd092e33086fd04962f940038bad0d6e175411f8b2b0cc22e340038bad0d6e17544e28636849719845c68007175a1adc2ea834d047e178c12582ef0c6e13044c0823f0baa092c17c824d17aa1b7411f86c10d7a003413581831786112433f438989361b821c3c6d5000e0e1c35b8b6313090e1e1c286fd0da6178c00c8007003623dc12f870304fa0af42e58add0d690e163698019000e006c5c583890df20e1c1ae836506ce01bc1c786cf04be0e14130438f800e144c34d85170dca10f42f486d50c1e174c4344387800e0e2437c83870da60e3c38185dd1756172c5c1438f8cbe194a1c4c3870cba194c5c58007070e2c1458486d307122eac37a8bad0d6e0a0c3638989174e1b2c13e801700360d940d3838f03910e26369838717162c140038b0907122ef43814389800e2eb435b8237160a1b9432e80470096194c19c836506ce01bc28988d70d8e2dc44c484ed071218da582c65d16092ef63698b8b070e001c5d686b70b9e177411b865d0ca60d741b283670daa01bc28b85130dca1a6c30d8a6897170e1c5c586d297632b3c3654b8b971619425c6c47f092a2f925c5c00717161adc32e865f0df21c0c2e985dd17562e0a5c5c0190036097c1308b8b070a195a5c5c0190036097c1ca8260970717bc5b7c5530dd9262600c801705960432292c0a30a4923de00c801b17190e1e1c3859780d201ac2d143878b121b4c1c3806d042e0d9447b80070d621b4c5b787030aa6179c02583ef1312240c2cb49899756154c2dc800708f21c3c4c48a7096df001c32f8acf0caa1aa423c819b0e1e29c425286dd0d321b9247bc6f116de2e0c00386b10bce1b0c024804b11ee19545c585870a662eb435b85c90b9e175437a870f176a2f3428d4b8b96de2e0c00386b10bce1b0c00e801b0a8a2ec437a85c917161be45d686b70baa1c3c5388bcd094a146a5d8c5510bce001c5d58bbd0df22eb45d886b6977b172c2f74bb18bce) (ReplayFast.packedGroup 6 0x1bb413b86e50cba1ba4383869b0d4e14fc35d469b8dda1b9432e86e90cc21c0c19289210bae1b4c31c86bb000e28942c689e514a213ec19c869b05ca07b444046d38da6163435d46ed8dca1984381827d05760af435486b50ac22a92372c007064a019437286ed057608c40fb86348ddb001c372832500ca2894489863503ee102411880530292063c13146e5800e0c9451286e5032e18d2372c007064a289402686e1074a0afc15d82a70e061aa438385dd0ac2244c54389e90e1d1b8619281450c6d1b760a083a08db305140bf46d78576293236ac27d0be91b4e00380650d762ad44bd8a508d9f0abc13c40eb82be03aa363c50913c91b062608a0e8d23086c3294587887a1424233449b89a2032c2e3898083070dac32941338cbe180a024c6610c05011e2f0875c803b134452a401b85fa188200cc2b101c2242a006c48311c1001e00381830dea1ac402486f1003a006c2c580190a8a15cc00686030cc21b645a18132801b006c00e80190a8a15cc378800703061bd4358858b001a0adc15986a902061b6200cc1830dea1bc400386b10b1600342a885670d521b7400c82b302ae1b6200cc1830dea011c2b380e70dba001c354855100921bc4358858b001a09dc21880190cc21b64216c2290b61006600c860508fa126c254842c8937059406380070d521adc35a80eb053200bc473824f0dc111e62ef801281cf08640d24047808e1b6437881830dea003400e801b01ce15142b98479056e2d0a23cc0070d62162c099c6a9020708a42ab85ac81cf012437880070d62011c36c81830dea006435b800d0aa2159c35486dd0526040c0d2827304f60ae435a802f0266039c216c7270dc904ce00386b5018e04cc07541038db2001c00c86b705261b742a8800d00d2040c139827b0572031c35a80eb005e04ce47386e10932093a081c069000e006435b8293045200340ca842d02660ae40814133801a04cc13a442d8cb6267437e4133818e0034003860508fa04cc37280eb078a2ddc36b84350dc104ce00380190d6e0a4c00681b302072f4435a4047809200340c186f5008e0acc330827304ea2ae430281a500d208341d1804b820605fa024c00703061bd400c86b7001a1be42e9804b0dfa012409985510ace1aa435885df0b1e004c4e486a70e160acc1ab8273060706542a4404b8606001c0c186f500921ac42a8842d0d521be4099800d0de2162c4e4870b0566197c13986530436069200cc00d0032006c156825e8093012400e804b0036161c2a2442d801a0adc55c85670cbe2d0a181c0070df204cc0068049008e006400d836306d61b6419a86d504c2183c43886b683071b7400381830d52126c1818a468783183c31043bd834a09ea1c4c94d0d6d0c0e13e829b171d060e00386b10306176435b85cf06061c2c1c48b6f0bd90e2600682af000e11f41de8aed14e20e221dec007139d0c0e00381830d6e173c3588205852e21920c1c00d0032006c07ac2a904bd037e1d58878801b001c006870301be11f407a8b6f0be904ce003818281bf037c36985dd0dea0036003800d0d9e006400d825f05861aa416286b504c20bbc0998ba10db1037e003800d0d9e1b4c06f823f0d4e081437c85bb0b8a006400d826116c6261a102c019003606b618d826081bf003436781330db21b4c00c80070036037c19d86a704c20bbc18d86f914e22d8c37085d10c46182c35d41838aea1aea06fc0df01eb0034367827d162503be2e884cb142d037e00686cf02661b6400c80070036037c37a825f04c20b141778a5d0d69037e369826d04d6003436781330db2006400d826105de0dfc1be80f5035a17d200bc4370996112a006c00d0da604cc36c80ef0dfa0d1c181400d8266011c1028019001a1b1c00b86d3046e037c37285e90db209fc07786fd068e09b406381830219081623e80df0dca04cc36c86d30bd209fc003842d01be1b9407786fd02661b6436983470bd20034363823704fe001c16683bd0d51055e114810f886216c2077c133048a001c1e086a70d22055c00c800d0d8e005c077810d021e0b3435486dd095617f423e86d30db2037c37285e9046e09fc1028339077b0ef413542058dc210d4003865509ea2492077c691000e037c37282450266012402380ef1612059410284790ca9055e02480470302056c0ab86c111850c0e36980df0dca17a400686c7046e04cc36c827f008e006400b826d018e060c08742498606062412446918da6037c37285e9000e1c0c24481330db2173c348418382d606040ad815703050f0636980df0dca17a400686c702661b6413f800707821c3c376847d095610b2376c007078229c4387469184fe17c21e0c00d0d8e037c37281330db20f3437a86d306760b5c2f4827f008e001c47a88490df21d8416686a9077b066c37640df801a1b1c09986d90da609fc00383c10dc2175406f847d09521a44381418382661b64369827f000e0dfc18282ef0305037e099800d0d8e0ef406f8047002e006408788a508e9233630984fb125d21a6253845c877b00343638007077a0f0438743bd82661b6436983bd0dfa003413f886902661b6436983bd0dfa0d1c2f1804703020034363823704fe006400b8223021d21a62ea85e30d8e001c23e84a90be21c0a1dec00d0d8e04cc00386d30db209fc1de847d0952253c38143bd803a))))) (q (q (q (ReplayFast.packedGroup 6 0xaac06c80ad119609dc13a837314ea024c09c81bd04bd04e608681390301316628b847a98af17642eb883a95570dac32c4761881219843b083a1073a0514165805303e22aac1744761881207dc0298761041608c262ac2c9073a0e7c117814500a5314e05b825c86470c8c190805298a329b45268147080e014a627c4a508e517762ec85dd0fa131361548a64989731243bf828b0ef5312615182910f8d311e3c582a30ff11c7e27b871e988b186430b87e2988718d431984e70d452f462618bd098830cac130431386260c440294c3f8c7230f618f831d00a530ee31b8633063e065a61cc3e510fd30de1838ad4986b0d5c1394c338f3e0a843f94c318bc228e2617c6530caa085c2118008985b09f412f8b4c985712cc57e88b8942f130c4174045808a285a532c04514c9299e0228a66800f011400346a3808a1a8a0cbc045032d104e0228412927f011449f4925808a24925e6c045179923c602288f08013011400448c9808a2322452c045114922660228898910301144404879808a21e201ac0450069226e022889a80a701140294ac58cba2b12270c04509c213740294c298176309e0a2845a840b173c10243bb855602ec1dd4c25856a2e92611c1fb04c129ae02285130a2a29aa610c0450e06146428b80088cdf19bc338823b0491307e3298b6f04f5281624b8a04983b16d42db88f89837174c00149478516172c4a34c198bce27f218cc04506310eee02286f704be0eec60bc1f9182b052c19a4c13854617d2608c41d181f12fc45d84b9181b04fc5de4c0b8fa217dc3ea4c0988ea03a604680e8980b0db417282170cb13006243897897ff177c3244bfd8b8614044414bf988fe27444024bf5829209725f9c2c915612fc6280890e97df039413d4bbd82be2ef25f6c5750f792f960b4816109750c261b9837117f5089e184822706f92f8e159827297bf18243204bdd94f21eea5edca210f792f563d7823f0f592f4e1ff83ee97a311fc27b8526978712fc25c813f02552f0602684f2977b02440954bb385120cec6014bb1808a0024014496b92d61eea5d7c9fd107d2eb60d182729357028c14a89aa9757051c19b4ba782ce2dba5c7c21d0b452e3602280090df12e2e10781d09707130c4c04b6f843623d602288f496d32b4c30f49b183522da2001c2450005126e2ea849a89df177c4d844eb89d6013c277414d96da05325b4c63d00252d8e305805c879700941e540038c7a000a5a1c4a113a52cfe0118bae96431854590452584721492044c5d501111bae3758bb295370b5c54d4a9d8c2a2a7259cc5d70c81032e14a80ca84930a4c12449818baa26021f0c5d507c129c62cc8a70802f174400b45878bc2161a006c5cd00192cde2ea8bdc9637185458d4b2f855e2da221fc091087d2cae02280090d612c4e02280090e1503ae04880ea920b01144824b11862a18da4ffc27f13fd2c2627d84c70a4d01f624e807c960b162c2d54af9805e0a7c0dc4af38176117a576c36b04e5297e07082ab04ed27762ea89dc946b158c5db4a258c1224d200dc60f00351cde17b873693df159c4be45a18a0a16824eac2c104bd271e05d84ae8037174c00d49a7831e25fe15d825a92fb12ac16686069227163c3a649078cbe2dc23bac48914511dc619d89a68edb0d7432947698cba244a3b2c23704dd1d6615189f28eab0ea45e547518c2a190a3a5c30102191d1e04a80fc89370a5424d4743898614aa023c47f008d1cfe27a84ba89b7172c2f644d98aea27220a8c64502a2119a1d7c4db0c450e9e2e884d9075e111a112c225074d1b5e2e889c6882b00bc14f8906881f103c20a85aa80fb175c502407b84be0234461405f812212ea022c07b00be011451a407b808a27bc3b6405f808a1db403d85cd0eb228942e78747016a09f402f825f0e7e063c4bf407b808a1db43b285d913aa27bc2f6407982520baa02fc07d00f601e402f827d021a03643a581a7051e0a2c14287430ea21b5c3a34061855e09d2022c0450ea901762ba8a5e808b01143ba84310eca1da42c5855500ba2a043b8865b166d01163b287690b16011403083ef00ba177c308897c95d717444de497d92fa190256ec5fd03a12b0e1a38648956b04a425e4a9189a22882547c5590be52a2e05d845a950f0c6c1724a7d8f8a1fb45c487e694eb09dc073827494e3177c5284a6584be096c0a38a6494cf096c18cc3170632014a532c1fd00a529762478978949b129422c4a178812052c02949cf863a18d24e2c74b00121c1a479c8f30975265e23f898693171cfc00486b4931308dc13f826a930f05d4269852a92f7051c05f496d8f6625e43db496b8b161ef24b3c6870bd209ac136819b019a1e224a7c7930f761eb43d887330f5d1a1e4108a750fc10e9e113887e81530e9c0544007800e1a1a1ddc00707751a8e00386a2832f001c0cb4413800e104a49fc007152124960038a8a91eb001c5e948f1800e259a032c00700c9239e0038b1080c7001c0314029800e00a2033c00700cd00ae003802a91c3001c597402d800e00b2464c007150d230e0038a7c914b001c4b54899800e2322440c007110121e6003889880a7001c0294761829604fc174475d887a299a37ec6b10deb155439346f18c262baa200c40107dd1b9600386e48ddb07d411946e5894a2cba369c13d02551a6e003802b0052) (ReplayFast.packedGroup 6 0xf2a6e2c08d0051370e19d87f09b83163c6dfc7e516361f426dec7eb104e20e44238dbb8c2a2fc26dcc22d073936de20e8af49b6b1f6c1a387c4991b09ec1398c8d005136ce3ff87f319fa26ba6d8c4b91b5212f26d7c82710722f564bc880c94df29bc5ea4dad805209d26d5cc9d00b636a60b18cf69b4f0f242324da5977a12f26d1c78d092a20626d0c84d10ae1eb26cfc7eb069a1f5a6cec7eb107220fc3eb859914b1366e3f583410ff9334e3f487fb0682334a6ccc7e706821fe2095c0090255365e3218d938b1e163441a4477989e364c23b4d95842a083c0ff438586d20e126c9c50d176136461bc8d5d82d235726c7c50f1b16226c3284d8d8c16283a6c5c50f08e536262ba87d29b0f0e343334d858b16272247bc7c50f2e1ebc3f287e111ee1df26c1c74d0fc1360632f88fe9aff19844524d7d94161e0a697c7ed103a34bc3e14d7b93021e426bcc80310462a044104d3997b634e430f4d778fbe207400187b497b726145ed4d7584c2096c15580c09ae705240a582609ae328843f34d6f878a30626b6c21d0ca135ae2e785cd0f6935a632e88a49acf08fc53c4d658556097a6b1c16502c2024c0314d6185fa0bdc3d84d5f8fd61f5c3fe88390e661ea26aec06b02c22bd425f4d5b8cc22d7a6acc31904c1355e2f38d129aab0c8c4fa4d53907e1f5c41c8b890f51354631184d10d15353e4208847101e2a0441d4d4d9a9a206c2ea87c09a9b174c2e887b49a9711ec23984a9087d35263f688470f8634dc00d4d41907a35044214a7d8fca29f43cb4d478fd221144d887a69a8b0ff41db46878f9a1a1c3cf4d438646098236bc47f09a21b5a6a0c80b150220da69fc1390bdd34f62e685cb103534ee03d82769a7315d43f34d378aea210269ac8171022200437a88149a671fbc3fc8a810fed34c63f987ef0dea1fda0b9c23902e534ae69587eb10361f04697c5d5002534ae6958d2d18361f9c3ee8a810fc934b63dd87b315021ef2695c81d0fda17440094d29908e177c41c4d2780da0dd2692c7d7101a20e43d4869983361a62691c06715e9348667f80129a3f1f6414287c29a3b235c41348e9827223a268dc50d1a3300244704d1788ea11cc072802c9a2b33dc22d48e791c2239a689c19b10f9215e42b87d504fe1fea42bc84d10ad34463f8828b0f95279e4f38d0f8c2a18443f349e793ce1fb2686c139106e177c4224cf7811e33da685cb310fd6186441f4cbb9976210a684c81d101e20ec24088289a0f04e44f4881a9a0b013c02883349a0733e43ec85e7107534063ed89c90f2d33fe67f85cb0ba61efa67fc8430b9e1f0266bc6650c0932f665e8cd699fb2c3c30a87ea99f7172c2e8881899af335c4234cf98bbe178c3e84cd399a6211267bc13b0255336665c85510ace331467785d300261f743f687e10fca33643f34c0790aa301a67ac1390bd933ce11c891c99e320dc405883d0dea2092677c7bb19db1edc3de86f50f6533ae40b88150f3a206c3f882290b1604462ba85ac818704440898141018533a63f287f718fe1eea673c8210fe608143db4cdb8272336c4124ce58b962a5a671c3630379338644c863899bf0c8c66ec2a704b5336e09c85e5106d33661e284ee997332e4661882899af1824308883e99ab0af437b4cd3907a29c441b4cd18272136a667ccc317093336161825a9997211c2808826999320ec4108cc794b620d2662c80d104e20fc37a88389987177c54a4cc1903a11fc4144cbf908e20fc4ce8838997b18243058840997720f465888189973179454a4cb78a02209265ac6390c660c543334cb3996611fc24587829967204424a8784996313445b14caf995e17a42f38820995f1f342f287d0995b209c4068839125620fa655c825078a27f2654c7c90fa62a043e8426b912209aa653c839099620aa652c115156200da50ec1391439328e2c585530a8d2a3e09c829d151d328623b838108e9327e116835f074532764798af509792b1e2e78ac708bd314e029832318a5326e5a685f49933312c2fa45dd894e2a2a09cc1390bb9047608c811c992f1f2c64ac0bb10d1324628c8c909927036c0494c918a2e23d2647c4c7141d323606c82d4962f2c5c3c74c8b805609ea642ca0f0fed31ee2ec82ec98eb22d431b8c578652065a2edc0e1056209e22ecc21304f504e62ec81390f76176c3d1829b18ea201a2edcc570bb2176c4108c7b0a32145c5958c7d0d6131ee2ec88070bb204e43dd85db104231ec40a89ed190932260d1827a99031e246408806990f117458180be990b32043c44c83834609e2640c55f053a27ca63dc13918f617643dd4c7b98f60a7414b8c570bb2176c41087f70f120d8c6124c7998de146463c4c7b8bb231ec4034c7f932a1e2263ec37103462fba63dc497123d037606e827898f331bc28b800898ef125c3c04c758aca291a4a4c94908ed319e14d8c668baf0d5c17341398bb2175c09c883a98e315946384c7380121ba2638c4a3133531be072847a98db0d8448282a706be2ec413b4c6b8aca27ca62dc3730cb104e662d81390bb2232c3fb87890546128448f880698d300240054c678ac217d262dcc5b18cb039401440f7812a03da631cad5106907ce0e881cf03e608ca630c2a91759317e46c87e098bb07cc1184c5b8bb6176441041bd8cd2194209cc5d90bb6208452f802b18ae)) (q (ReplayFast.packedGroup 6 0x211c6d9860f11ce15a4481818f1bc20bbc56a884092073ad44298d4891cf214c6d98eb5108a239c2a88947108e1fb4307883b108234dc2c58d49031e0aec2b683e315aa288417784c11b62098a473c8531b6637aa429c8e710a620dc2c78d0d0aa220f44058b7f0dea240c41248e790a620dc2c78eb51bc5214e67e885311ce34f42e58569031e03d405a86f891cf214c68685510bda215423e8ec5194203944734e2b81b200a260ece2b04bd240e4818c6e90a73ad460e8852940b02dc131485399fa3ad429a85511a1a28146c985ed14b21f2442984a30ef528163ee87e50fce24ac3f085ed140a128c3ef8c950ef933f6686855119fe3ae46868eb519fa154467f8ec10bda3a9c762c47d13862bea761cea309c2027a760c5ed0bde3afe24e8ebd8f660a143e44ebb8f6a0a143e54ea9817a3aa204bc097167d3ae642a85ec992f0a6c152877890a71f244298497192d3ade494882492eb0bf44ba4eb58a660f5a2ebc3130bad3ace729860910721f5c3fe858f15853ac66c9889c9d5f391c3ea4b7f89ea34345bf88449cab39544224ea389c212ea74ac80d1c9b13444004a51901a0f1441343d787ae294465a880f108a343426f8bb9947e2072528c3d71a1a364c5dc883d0e0604a465a888103de0ce45284bb987ae34342a88bb9196a220426f831d1cb62494333889f12950e2635b8e4d07112ee629b83d71a1a154465a888109be0c74492866717721a6c4908129071a07ba5dccd6b1d2a0d5c5dc4e959d2a3a8a553c917032222021ebcaa7108e36cc6868845108220ec2c58d370aa2151c2d585ed07ae203a754c4e108bd3a460948e9111112a9e65e8d0d1d4e364c65e8d0d1d522a9c3814ea99b2632f47548aa7954e3a92754c02900ce1ac435d802d00c6019435c847b1d513ab60c684e09d570ee44fe4ea9925631a2753c4f517093a8e75187029d4b04a444481ef05ce12fc270814b07fe13ca751c0290d6200ac354827b08c61c1a750c19510f9314e15e8c529d3f00243814b5197622d4274ec5ed0bea172c3d482a50f1d271e22c89c708bd3a6e0948889016a3a4426e8e9983223562637cc6f1d253a5e67d8e6a9d2b04a41734bc180a22f02749c02908f53a4625f83ff06323a3e17382eb1d1b08540f04e8b805e093a744c7fb060e1efa743c81112522002742cb230889263e3f387ed0fca1f6c4c787c49d071e7c41088970f993a0609c88370bce1f5273fc4311001392e4b88e4a9cfb1e740cd87ca9caf35640f68e569cf712744044d139a06344a6becd7d1001344e41d87ab1082344c3ec4e7992da1eea73bc809106a274440b4e758fba1f7c4e887e49ce717446fc4e718ffa1e3c737c487136d1cae3ee879b100e1f2439587ee9cdb35ac735c5ed1cb7124c72d4893863a224a734c4b703de1382733c65f07422e065c086529ccb342c6a84e5f9a56353472f85df1c6111de25284768b4b108c2d24e639a621fe2730c4d10f95082e172820b0739397e3f58d290025397614787ca9cb712744004e5999f617b26cccd990c81395e18c82e49ca727947294e558faa0d1c3fd485b90b60a2c14787989ca71fe449787d29ca31f4c1a387f89c9f20f456b88429c9b00a4015827d050a09e43834e4b9076203c41487d90da21e42724c7d91c8f08dc53c4e458b1a211a721c7f7068e1f42720c60b186e1fda71fc30f19a938f61da8d5894ff10c42c58a7e9c771ae4358800b1c7324ac35d4e3789a2205a4f4c13913d138d66628d4f1c67364c3a64e31902a20d47038b62946f20e44138a37101938be3e585d10fad38b642385d1103937466e887d4962b01b458a4e2b9b8a29d2365c19b0d961e6253ecb9f1c4629f2714c49f1795389e60d87bb178e1eb2712c5d31a5924f62c7893c9c47364c54e4e218f26225c3d64e1f9aa6211a0d8cdb10362327270ec06b19ed386e3fc87d3106a1ccc3d24d839a06360c5cfc7ed10762e7c3d54e1985fa0f8270bcb851a9d385639587d69c2726143dd4e119012344c3cd4e0f8fba1f943f086f50fcd38363fb833b0fa12e565ca880309222042705ce071029372e6e588269c131e743f887330f95381e26888389c0b098412d82c50181298e4ad8a629c072c3c3118d610fda1ebc52a87da9c03188c6b087af141e1f6a6ffcd8b156637f621083ce948320e44138a41101937ee6b08dd30f5d37e6311861f0aea29da531c79f14c61e726fbca390ff537d668885f49be728e43d84def97121f526ccc6451bde36626f8c8f5176209e26f7c5991bc925fe191897e9bdb13d4590cb2113ca1f9a60ec5cb1072367c60e4947928e211a6f5c84510761eac23187d89bd302440144445888a1fb26f3c7eb09a21f7a6f2c7e506821fda6c1cd931b0532de65b884492e325c440e4db3908a172c4234d839b6628e46c187ea9bc71fa452c87d48d9f00a401586ce9bc30aa412d49478ffe251c3ec4ddf96de09e26eec4bb097a144c57a4da19b4217d26edc03505a207226ecc82111061e226ebc7830f3a2e843f84a438fee290c3d14dd58fc2372c4c24dd3860e1f6a6e8c7c90fa21f4c49587cc8cdf19bc43548ef827223ba343c7e10f9a1fcc19d86869b9f1f244bc87d09b9b20544088c0110011b760a386dc99f733ec69e88429b9713444084dc995ea36dc28986569b87370c3e54dc7847e1f521e5c1a1019e) (ReplayFast.packedGroup 6 0xa043df406180c204146a0423587162e3a0dfc4b9181a12fa082c061107a14d402f85510ad2202c0df85971d2e07241c585a3171e2dbc10b82110caa0414440862f0c5606340ff41c9839220da0dfc061101620dc41e858b0aa206fc66d8eb68393336c65541c799b6041e4dc882480c315a402f80610a6a071c2cb8e971ad2154472d8235127e12ec25c864d19ee10742d181071b42063c72d8a10820f04e46308e6c820b017c25c82fb09760fe46c58bbd0962041c082813d0392150431c423580c214d40e385971d2e154444084e3031a08d425f8cf71882078a11ac41d07dd071e030805f037e071c11a86d30976215432c8be519ee154429b8c2d0be91b4e11a8061038e12ec02f81bf10aa154462d85330c721b4c04886d514e908d602f81c700c212ec0df85350aa208d432c855100be35a442a8da1031e2f9467b8a1091af208c46b878a9423275464c49f782ee1e2a11acc5b1d2e33dc0f180f5831e03d20f1c1391cd9071e030805f1ad222042c281c703c608d419581911422196413082d313ee02b4031423580be01840df81c703c6137c42585511935078e44085851ad2396432882350c5e14dc0f141c79102161426f81390aa2063432886590c5e36540f181c7142239b20dfc1bf1a0f12ec25c8de907f106fe02f85690ca218bc3158881156635a40c68d071b2a31bc0f18d17038e06fc23882769d2f137c7584e958b162082683c8810ca22acc683862b13ed349e0358d269cb30dc432c4d079d6a2aca608c1f9166704f40294a538f961eb44c0877a93ef36541ba418b910218bc0c58de08bdb162c2ba89c90fb5136e3f287dd0fc224ac3f3438b884230420dec09114a612fc1ff84ba80c315a409c85511d2e06f403085a300d20e2c42a84db19890e2e02f85351d6213741e783ef181d01860de813900be1544210841d181e215472c81bd0842017c20e8c0f00d614d409c85511d6212fc2708cf7031a117425789d519fe01820dec1bd0aa2341c0de880d086215a441f8839198a162c29a805f0aa21944559866907220e2c763836509c2063459981e2837b06f42e581390bd926d674a8dcb1c161bd44da41bd80be06f402f89f71d722acc75a836516a127de02f865113ee3ae26b8cbdb1ae1338e67186589d73172c75c49f78cd2017c29a806b1d621384260806d0b962acc2b483910716063468589f703c7078c0ff4ecf86ca0d9c5c64ecd86de3a940314ecb90aa334275cc1390aa23ae2764c3ff097d136e09c855109b53b1e25d845f02c233da762c6190b911d8e3b18ad50ea538de5e08e90936b38dc41f412b825626d2760c3710ca53ad6287816502c20fe425f42c7858e0e8a1e0cd6107813ac625d8cf708bd3aa60268ea8928f203474a89469d4f143c328465786ce145432b4c5f904e372c62f87f29cd7036c014414d829a2f6233ec67d0d5937ce25087789bd7084c0d34de38c2a19026c3c4e30c6535263fb82970f7533f63fb8a390fc9334e4e18a5f174a14342888904955f04a45574c9389421e3a5efc141028609725dccc9d0d41085610a82e696ff077c17246cf855e2c04367414f829e1eba56ac07700e21d6c1e283de955f02bc6494a978fde125c3f845ef80ce0fba2f6c5511cd501862f685ef00c23afa522c0ad13a9263e3f288d90fed251e3ee88d90fdd24363518636920716645ef489780121aa2429c6a30c710f5e01280230a950ebe18683ae87330a84151877680bf214c1cc83d7064a269c02f885307320f5c48187d9107621042c58d0d0aa2225c3d543d780be211468685510f86173c522880e8733017c42288530a6a3434407839907ae065c2c28ea917711a8605a845e8733017c1c2c7ff108a20ec10287c280bf0e141cc805f0d4215a41578d9313ce34345c28643196e0ce458087028d43017c1c28cd280bf0e64429805f0d42240e153832504b615040c888810c711a86299805f10a60f5e35086a309c6199c31943898fbe28e43f8405f87320e144f388531a1a15a448188a50a6a15447588b85067213d402f81970c5601841eb85ec80c33b14603405f8aa20e24367805f00c10e2645284e3110218bc0c6822f03fe01841c481e300da294a481c8530aa2343448185ed1ad6199c5e649038cce2f3472d473f9be61eba1ebcd6b08be04ec25d43999b260e146f1838510a60f5c1cc818f0e7e0aec486473f9b26240a350c66712490e661eb838510a614d468685510732065c2a08585065a3aa439f85ef0b9a1a843ef473f84fa281459e46a19b26296460587ca8733364c68683990c720c9439f43999a1a138c44086a3032224943338d4304b61a6c1cc808f03fe078c03683ef1bda12fa1ebcd93070a279c42985350aa20f5c0cb858509ca1a842e787af10e61eb2350cd0d164213d4735845f02763a8a1ebc853070a364c29a8d0d0aa20f5c31c890306521a846b585cf08b21eec3d68cef08fa129c49182910ef11a866f684bb0a6a15445de86a108b2117c23e80ff094e2a5a350c5511cb61a8454b49039a1a1cfe54e898e87af137c736438590a60f5c0cb85830a82048c18f8925070a299c6c388e2870b214c1eb8197063e139409185850ae6154439f838505cd1cfe6c98d0d0e7e15c4405473f920616dc39f49038e7e18443de8aaf0fa51cfe39f8b8491cf366451c85010fe5214e75a88530fda))) (q (q (ReplayFast.packedGroup 6 0x74a771c607095200d46b08b6396c63b562aa85570f3535860c781d3039e08b40d3426384c613ce69c812b00c2181c25486030cbe13ca69cc12b00c235840998d4f1a7220e44068d29107e15546ce89fd1c070ee46374d3980c235840998e0309a22c3c6a68d389c0701846b08133161e35343ef87b505fa35426bccd4d1c05032e3ff87c3108e1fb406587909ac335e46a6812b00c2181c2548d610fd61ff43e08e090f1d358609580610c0e12a47438d611da939961e788ba9b7b0d0453888169af3206c60887de825701840958e65057e04cc65c8dbd1dc635e2772ca2110453b8e71980611cca04ac15f81331a9d37060c78de082573994030812b04a2197c65c8dbd1b8237543db4dc19cca018409582510cbe38cc77187ec92eb0e440e8412b94de353409588391036209c3eb84351a1629e2095c12b12ea1f846e087ec92eb04ac6a6897502563b8c6e0c5011b821d32771c81d10921f0a69bcedd0fcd26f669b89bc82573994030865f02553b8616584ac9b5b20843cf85571b593b7e53c87889dbb14044f149759b961edc4ba88289ce7347414487789c130bc47044e65998a399440a898f9c1617444c74e659daa362c268860f1ce5380e2688e029ac335846a68e6498231fc46a682f71cc913ce60884f309753b6e03585970cb23b660b08bd29daf1dfc19d877a97a712ec5e984be9da71fc460187829d730ab43014e098472091a46fc33b11bd347613f82830efd237e11f88de92ef1ff43f589770f1e0b3415c8d5e92ef0bc411c827d12ed3056144833b047e34725face09102913ce25f8bc107fe30545fa84f29d0f1f9440a87f70f76032c3c442638cca098a608c0c104ba097c6828c108183023c09d80c09a03171c68040cb8472032a680c88f04b92ebe4a087f2925323643f8426380c2180a095c603059612b4300406180c2098c0958bcd09be17e429a84588257098c030812b1252196c49f492980c204ac65582630cb62fa42b38d690caa0ce443b85890aa213045c78eb7083a06fc53a82b91a0224a45d787e492533a0c2f289289d073a0c3f049299d0e36ec4948e838fe626543c24929930624a43c04dbb8fc224a43ee4d018f761edc53ec86f0f6504ae13180611afe159c2a88bff181a17fc2fc8657127e13940958c7f1a0629f263fc0e514e92ffe6bf85670aa232e45ff8c63102a1eec2ea8b1698c734bc2c78c310f2e1f740ab87da9863004c6dd87b70baa204260cc8010baa1eca5ffccb91afe159c2a88e6d13ce344c5ff8e431b2d2ffe6c98cb90da92fa649286570d452ebe63f87f696471eec3c487f71bca265258bc0130fc92a5630a890e936b364c51c48738b1e30c22f6c7ff0fe62fa4591850117fd098e2f687e51072183c13187bb0ba60bf4631426380c217b44da85351072159c3d188730fca39b43e882630e6e1fda131c65f057e195476384dd09c20644131487380c226d42f688390fca20ec29a856710e61eec2e98003152a340c5f384a511420394643487380c217b42b3883910761f943078d9310e61f4453bc2ad1c2926d62f68e31107117b603085510ace3b4c6558a770bda26d440687a9104e0f142438d5f120e2c5a4dac9b50bda29bc030853514ee3b4c65585670aa2342c6778c191b0e2ebc2ba858b1a0130660308cab0aa2197c32a865106722e3c20e84bf022e24743f087c50fba0f1460c45ed9da632ac66280610a6a29dc7698c9b0ace26d42a88d0b175e1e5c2f687e6975f15446558baf1d0638663cd8e190f3d3a0e2e9806119563ae419c8e830ca93ae63318e629d0717e475c4baf92d62eba6d6ccaf1d052ebe3c987bd09b21ec253bced3195615446d68caf14ee203441383c5175d29de7698cab14ee36b67698cab0aa236b44068827078a17945d74ed58fba2a043f34dad80c2159c6d68ed292a325443d84ed380c23b4c62d89b500c2159c6a785df1a553b4e03089b519b1306660c87e69d7311642608e009d4312ec25c82fb1a95086610c81a69b07163c42349b580c226d429a8d831d72360c75080611da617ec15f8eb68dab1b547414d8380c226d42b38ea118b63b5415f8d829dab26d429a8ed30d42018c7584ed3936a14d475484dd09c23b4405a812a9da3064412f4eb988b23b1c2fc86548257018c03380650255098e52b832308a6098a75bc6550ca2349c5c74eb59b26162c4204ea180c239b61568e4d8ace385629b8c1c936b26d470a8cab198938564da8e15195629de03085670aa2393432f8a769c9b01842a88567195e19442c48d790a9232a40cd8e111c331bd43d24d8b902e362c4004e099c121f7a70ac9b500c2159c6d6c551193629de53b858b0aea2a043cd8da193921fba6c5c6f5102129de685881714ee17446a849b580c2159c2a88d8b108e26d46a94d8b80c2159c2a889b516c72d8c6894d879c361f9a5b1cb631b262a043f38a590fa52d8e40088091c9a2d8a4dac0610ace0ab44da8bf198ca29d24daccc51a16353c5f88d93136a17443a688109a833a8445549b5936a28825f8ccb917e2208a655c061181a17e411a4c9b8cbe257a64cc185012a097a636c6150b91316e2528c0c988308e470c4c2d98da36b2606c47508e60bec0df4a11902e166440e472b8fd61ea470a87fc8dab24a439546d389be24fa11ac651046a195232bc5831b0d0fe62cb8656820b) (ReplayFast.packedGroup 6 0x17547624201820e13d41008627197221243f08a95105121263138849076f0edc3f649938fda163c3a687ea9093212421a85d50c4e32e411c8df89093189c65c84f50fbe2a5440e46278a26145432f8627195e0acc1b1865316de09ca313c4f51586189c6ec87e086671f9c68587eb1bce0cca313c5130a2a2b0c32f84f510920b2c4c98c6906ca194c108839d05de35fc41186190baa209c6e585750c4d264e6bf843508fe35e45ea48498a2a144c27a8d7f196621244138dcb130921262ea865f086a2124767865316de20fc4c987d717b20acc5504ac38fbe35fc40b82451a9a206c17e8ad6849700243874201820e08042da85c1197232bc2f285130a2a1f843f98c6905e20dc41258c5f0cb6194c5b38e230b12200c2a881570f3d092e3f9824b1021080608382011ba9251e2c78ac30f8908060838dd709ea08044a38d45889e20a24a3c44f0902203a100c1071bae251c27a85130a2a08046a288270fe631a432d8e2310061e7c76a843104521ccc3e683710ca616242d84d459a8a12043f74d45886a38c415c8b951c82196c24086c506e2194c5b78d449c832e546d74e31886a382432d8e23172a25e43e487330f35382621a847f1b5d351618082788d8b002435c43e189021f22100c107128e14542898dd7047213d46a2865b124a0bbc10087f30497091c3c242018cb608e4100877f12661f1c70483e10f31080632d82390496382412385d504721c04362898b0eee1e2c4cb82010aae08a42c58663067e16c4124841084970914256824a9c4f0a543bd4d458ffa35143c74dd789ea375c227881c9baf251c40d87f10cb6375c73f88010aaa388c3ce82291c3e16c2711c2cd1571375e32d87f105e209144bb8e091bad387e2c588169c130adc5b04df993ce17224bbcdc312ed251e4a38dd58fc230463ef847f09ea39d24a3c4f5182237542e9861d0902251a608c2450c3a30426ecc4810fb936f630e8dcb11b21fca6d5c3b1103935e630782390ba626e26b0c5d5014a134c225410781961fa412281069a8b175470446cb84721b2a67ec49f136d314626f8cfc8c6318c457b49578aae355a251c5cf094509ae09c895681a3011462840cf8bca09b406880cf04d5053623f814c8e4730043914d4197ce365a69cccf91c4d1cae2f2872a8d97179c3654d378bc2243a1cbc2a7072d34062dd8d009a5f17544dd4ccf8c7a333a695c5d31c81298e09c8a6296632cc46fc42df88fe0b7a616c2a7185934a62f285489a0f04e474e4c378c1630da105c359041533f66d58bf4929b04e44a647618abe2682318c6310ec126c612289b0947f04e451f42478baa091a1d7c5d3075d2a3e0288e568363115c0d844a389462a3a4d5c4951355303e2878c0e9587178c5614bfd89162ff249dc1391275334e1558cd299e7183c6794c5183fa3142661c5cd1439327e1578c9e8ebb121c3ae473b8bc61cea370c3930dc12b8e09c8ae28be704e42f945f1827217c244fc139113d318e16b8e8498630dec7394bf589be116242bc24510ad2576153895c97cf18f4661404583fa01125c4c07300ea0e0a16fc5d505bd24fe281816f0a5506760ce8548820f032c40c87bf0baa20f430c8cdb0472041a1e6c8110fe20f343da47518fe21e0c73f8a068dd3163c2ef875087131404561426385e227fa065c389019612a460640cb84c624fc06586610dd2364c65c8cfd019624fc13186610dd2364c65c8e6314721f843f386f50fb92be625c8d450a8a160c53246e9905220ec374884091cf20ec68985570f551ba637a880e87130e2468386e9076e24fc06586610dd2098c65c8d9313ce239a374caf904c60e24065893f0cc234ac15684bb01821ba412f8091031e29d257cc0cb127e098c65c866115f2364c54e83b6964737643e84af990521fb43c887ff11be1f621dbc7e51a6e1f82080c10114e90e261c4893f019618ac44084e300c206441db473f94b6205a1c4c93f019618ac44084e30cc2098c0308b8907122f9c6948cb919de34bc39f87e51daa318a39fccb9002630c42ea8814871324fc065862b11021304330826300c22fd40c2818d1a72364c1c487e50fb61df43cb82290aae2be43ee438996460e2400985d50e7d34e640e87910f8634bc2df89809a5720743f687c30baa34aa591c5df164534ae3c887c31c121ffa694c18d076f0edc2a24b8984c6340c49f80cb0c562204330806117ea06346978d290fca1f143cb87e71daa2e22694cd031c4634ba49fc0cb1a5224fa4ebc79113ae1f0a694c0cb00c213944408925032e07e45fac4330a89098e065865b04c601845b38601046a12b25b1c6630eed263e74187b692ef1fc43da89950f05098e06580610cb6180411a86031dc23ada095c5570a99032e13180cb056604ac2798d0305920afc69544f38cbe08d2065c263025625dc13180cb05860ab4095823509e6032c095823504c60b0c1568bf516c6263a279c839101a387c2ae87a88197098c09584f3019625de2fe8c0c89e7353440d89770f81032e279812b00c2180425480ca89e708d409540cb81963a1c6bc87df1b7a1fc2065c0cb1039098e09580610c0e180c25480351a7213cc1318e3110722034694883f0aaa35841cb8ee71a8135866b08e1e9c6338c4279812b00c2180c1318d390c0e12a401a8ee3072e2fc2773cc7f00510e5e0c78de1072e)) (q (ReplayFast.packedGroup 6 0x17ec47181df1b221512021c31b0086245a044c31b055a096c5538043832e048c342400f8bd6010400788110fe61edc2ea80430cae372c413830713c2208a021c00f0f6e1fcc41480431b9617b2021c00f10521fcc4108043068e29c44114043801e17ac0208821011220a43db87f3172a010c41180c901a5035e2aa810e81a720443f987cd13c6141428387210eb61a3434b8b3701ae26ac3c282b9100615544ce81951c5609da021c82910422044390875b0dc6133c269882313c6141c2828225008621ac064c34914e1010e291875b0dc62d942bc85ae801f17ac0208d35001e1fdc3dd85d50062195c41c8e0b060e278441a4031998e20ea007c00f0062162c3fc40318bd6010400780891a6a032406a85eb008202246a6858b02a61ef42c885930b120c1c13f8b89086a179423f80d3068a1b5c268827f1a5e027400882df0d1a1aac01884f50cb20ce44c4819f044e010a018c47f0bca1204054842f0061054e2c585eb00821ef4268847f086a126c59b81530c52169c3b141538bca034c2c885930b12054c233846909ea0f1455587c882a724fc34e40d58b1620fa064cd350bd6010400780891a9a164c2c8858f0cca360c3e1849b0f2211fc2688b370dae10d46b087730e721bec4078481074e0eac71185030cde1eaa044c6571d69011e0f781e0807f10c411285b0801f003c01f85550fdd00fe43787ee801f34d421a8153001e1f0c280803398021eca007c00f0aaa054c407850113c62022007cd3502a6011c4378033086a179423f80d30baa23746b083c90f3602243b1829304520354267803f001e21ec226400f8cf219fc0078189037100fe2f283c900622544356823d049200fa044c4350bca11fc06985d511ba111c59b83c90b2a2542019c4350bca11fc06985d511ba028c14a8177130626ac04480fd099e03241e480330902259428087aa806700cc06a8004808f21bc69a81530796203c0238d29018e153a1e5cd3502a61f2421a85e508fe175446e823715761d8c4078501068e0f2a019c0330cfa00c20a9c15314fa15543d941538bd6010432b815306070c0c2a6c55510190c0e437880c82a734d42f580410bca11fc24d84d102a6155476a86571a9a10d418182cd0a9a22bc3e4454d846e172430588088607195c6a684350606294c1b582b704ea031c0148bd909ea3a92181c2370b92182c3c5415388fe134459b84350bca034c36b849b11f617ac02086571a9a0c0c30c83c910e625441e28ad502a61534448819505722bb24a8c00501aa1e6a439c3c90bca1ddc06a886f00090f262f283c90a8d0c0e23f8b370bd6010421a8303059a1d8c4398891115f0dac7158274912321bc3e443038bca1cf44398a53056e0c0c57648738bca0d142a38549115e0f24448454f832a26fa0a9c5e5086a119427f846902a62cdc46e88910a9d135670f8814885f10bc26a852689af05d426b852a8caf196c313c9250cae30f230cc57f152503ce07985ab0b161e921e5c27f068a262413683cb08c917b652a8826885b2dec665864087c3183c30a88468667210c2688cfb144220f2123c18f009501060208cf08357193c630405d9016072441e404b83a6073c10681a68083012c020805d102a1f946bf88390c1e2bac2ba883480bb06ac6bf805d048e264c3f042479afe017465c80cb09ea091c0658cb909ea183c199890f10510cce06584f51c663422123c8471b06378a02ecd7f019613d428985151b1601743f585d1066501761238d811b160f8441188271b96186402e43e188fa10d46d785d1086a183c2408d670f91091e32f82bf06c6167c3488df08357032c3db89510f69010606584f5009601043f287f7085a20543fb87e50f7625cc3138838808301043f08c110195010606584f50096091c0208cb90356351402080cb162a0ddc65c83e111b6031c21a8cb909ea11fc23341ab8096091c0208cb9019613d40d58a9b1051072e3cc89570f8d06ae0d5804b048e01042f68873173d06ae02580cb048e010455081ab0586032c58a8bff031e069c0e586ed04b52a8665c83e189ea21220d5c041197206aa020c0cb09ea0f840204a9586e231821f0c65b07c1254621a84f508fe25b21f0c3e117d21eda1f0cbe909021eca020c0cb0a2a144c27a83e112a2209c3e08b8d0bca10d423f804092a3032c27a83e10ba2317c06585150a2613d42f28951086a11fc4b98b1300830dc402088da92a317444a843e187c2382441349b9982a1e3a1f0ccaf0ba2317c2e8860f086a172411f83e09093053c3e141ab98c6212441381ab108d212630785d11b7a26e411f87c71cc22362395c72b104d091e06584f500961fc440887b50bca091c6d5468b831e01ea123c2471036189e32d8be8848f032c27a82470b723732123c7f105ee183c3454107856a320a025c04b10322094083883709ea120440542018aaa21ba025c1070402205441087e50baa10d411c804b107632e4636404b848e144c28a865f16560d943298b6f0422189c65782b3116209e41ce83a30286012a313c247104220543f28d791afe20e2123c7e509ea1fdc123842d907632e41d842478fee1f9441088150a2614545958627195e0dc412388490cb62d9c32985510b12201c2188e23085a1e8a424c5d51c0e236441c42478fca1fdc1788239102a091c3c446278fca205441a8239086a) (q (ReplayFast.packedGroup 6 0x23ee5ef818091bb2204578437986f2011a457c069008f011c17648918b1a2022446c12911123b2450d487f9006296c404487b8cc22c42439ccb1108d0e261c4881c8ec730c4713471b897e04a40334287856e0a1a37dc7bb1a5620d2374c6ed03a51b5e44480648087032c094804315691ac61648db88d5b31a43628b2b0dea1aea021c3ef03de010a32bce490f850ffe37a87d2819700a46454043809e0cda007c00f0086143c06589a907fd18ae6c688348bdb165c44643ff801e010c28780cb07fe18ac00780430a1e032c32b8ea117821ab40f081b90bda2bc403c46ad8cae143c1b68ea5037118ae00780430a1e032c1ff85670d1a031401a8edb0d5a01b40d381f30bfa3a9c20e84210c551ab62878b5106da2acc32a8b6f04222b721ffc6570a1e0dac752802d18dd010e1ff80cb09ea010c6bf86d7008635fc00783ff0196144428682b30d5a31fc6168e5f1a9d1ab61598ab1159e159c254846f006a2cbc6f888f512e90ffe35686b107fe13d436bccbd1a06385a35ac6ef0e5a1d9c43f43ff8d62003c3568ea11782010c35581291d4a12fc1ac83ff03c20c4c03c46b19afe010a356c04306ae0acc0078b010052242a318c6610c622c4210ac21505d517b600785ed0d5700b4749462b9a9612fa0dec1bd100212543c041bd8922127c3c140c588e611d417d8448808718ac0628043037a2e7a354c2c5126d06f60628d030086032c27a81bc8d2f1fb422289d68d1b0b3449b46858fe21e0c14487ca8cfb159c16182468cf316443fc462b808618ac06580c51a0613d40de881d0ffe1e444078177092a246a337c3410dd118ae0078619895211e61668ab0837b06f454d87da837b36fc54d8946818b11e400780430196144428684f5037a12a423780c50c3222aa0dec479006e010c06584f5001e18ac06282ad1cda181a062c96f018a20ec3ff87ab101e3ad40ab40c5818a1fc43d885d5037903164f38911018918ae66980e1057231fc0614479856e003c02180cb0a22143412484a908de00d42b384788c33241446d447988d2068c5c5827888d323d40f94249856e2ac20dec7db08f21fda0a4c615122103166f287890f7626543f24043801e010c3328cbd037a12a46a780c51a06052423481b9049217b60078e371d4111a616786030aa211a43fb87fd0a471fbc54087f888d318646a94149808603146818d4f0492010c332800f037a2ae416180c5095211f47508bc115e211a47528e8d00f1031600781bd095211f4021866508d204a407280930b4e29d41568523029203122d3c2b7157106f62d38d030086353c0de85ec8c33353469683071aa117b6007847308ea0bec25f81290051169e0078595994203944704593867229c22c8c9f70c7614ba2a7c5111a350a1e1b48bac83bf09fc1438792837b13d40c44043801e010c47081df0252205440e8817142206f42ef861111f9010e021800f08fa12a4234852309c613944408433187a065c49280790bf207b42a245238252222455a850d08de0fbc049804f0189126e27288810866065c0c6854488d31c2c033806500c61ad435c8b5102ee10c41d5c4f50a5d077e021800f11c204a40de84f50a1a144400481df0756340c2008ca1018e06243e187ff0fb21eac407879104fe1244745440191c2036c65043ab82520eac072836901260b9c0a380c483bf003c4708129037a1434288800909ea010c2b38ab10c020adc0ef8ab5080211a20efc8810c5e077c03c44699a062ad431c8af505de15140c281890f861ffc3ec85d513fd06260c48e430312278c72841bd88e611d40de8419097d11364ed8e11100d112621f84be885f11cc17d84b8885b08440e843ab81c20ae453a402b805200ac13b424989ea3aca018c14302fd003e018800f1afe20446e58d7f0755067e1ae865f062a2c44271810998aa18c2018c00f00620afc2f58041061e097455181911412067c32f8d8106ba399c0848b60833f34d40078d7f0bd6010401882bf061e09741a280950e3500c600785eb008200c432f835d07f22b3c32a86530a262dbc216819f04910f2e40a8227102d067e0078d7f033e20d46588838833f003c6bf80310cbe17ac020835d0caa13d423f819f19620f2a216c2b315d90f2e23f8e76833f27444064031801e17ac0208031033e252c40b879d103a155c4ce81951cfa0d5c5f1419f801e35fc65c8cbd1a9a067c4de8846804f276c403400f804e20440078dcb07550f260c78ccc8757209c2e88ee4801f17ac0208043001d0d2627a89e2868b32f465c842d108d0b7e41a88391c16288212ac5571b09067e6c989ae8313364c32441538a2a3b32013c5eb0082003c0218153033e009c2b38b951a6a06e40c4825f012a26b4662419f82a6003c0c7819f0493205440b87cb044f255c3ce40278bd601040078043004e089c0c4c2c5031201445e08ab51112106c1f7422784be181c05684ac804f009c01581b90586073a0cfc153001e063c0cf81b98e0e1aec35489570d61067e23f8191195e17ac02081291d223a3c27a82590602024a0a9c5eb0082003c0a982ad06d62bb446d80291b8a04a4547844905d906267488129165a3a3c12a809282a717ac020800f008638d2069cb4b0f55032616280898632299c12e8191016e014a021cbe90636195c04480430c56138c2728881154e3814533812900f2) (ReplayFast.packedGroup 6 0xcc42a98a4105fa33ba198c7bb05fa20e2108c50f07820f6401483a3193a002c0d8845b095e0ed46788c070a2a144c334812101220024029853d0a7208446ca8371066108460048653185e307c10881ff06630cc412f89d504fa23a433c43ef86e2041a1ecc0290a1e33c4014850f078235a462884af07b232741da83ef10a638ec090819687df00a42878d69180e13d41f785b90b9e39e21f7cc0719de398c14b85f087b3271c22f8db1017202bc0cb8639150617ba1e0c50f07462f2455a800b8d76002c37e86b88747117c287802908b212bc05783c1074629aa1e0c45f0a1e00a422c891d095d0e8e28a85130a1e09fe595827f18d10df611c82f1052e2b1a1a1c0070c6d09fe71c86c484db3b1c32c41b993f220320cfc36d1cd105c642785f0809f06fc1f78bd3009e2ef2021cd59062e07b417540298086143c252802918b60dac6ff40ed85e20df2021c4770cb6331401484770cb6067c02180ed055a00ac05a825f04ba064429e8ea9066903b623b8029037209fc021826d0bfa03b428985150c9e37c467785d300ca29d4075808d02e21b5213fc47719de174c0148043037200d4030826d0bfa0d0c13f8a7501d605c425d4343833e11dc021865b1a1609b423e83a919de398c4388575106a208c404863b078a15541ec427f9d8606340e981f70a8909b667785d304da06c40b8845a84db174c22c8171898235c2021c02908ee196c0cf836b02e204a475289090a2639a45dc8042837300a423b84ab0572181c29a845d015e05c403085130a2a193c0328df082e30dac06540ed8a2614543278bad1be100a623b865b005203b42878c4f077220e441f87d70bce20340a9c55513f903b623b865b198a00a61d180ed0a1e228425280c5155e00a2076c19f01da1bec0768cef033e398c65783c104fe08dc0a989ef037215d42c0857f104620243c58487019a164413684ff0a060d0c0b886b4837309fc1ff41538782067c731896f02a615d441185ff1011054e70c82291b0a268440440ed874611dc32d83f9006a19f40a981b901da249a0c0c339131105060c08141184d0ffe18383ff1012182c36143ff8aaa10c4582878b1046127c2aa82370dea15c406685910b122df413643c18f920ffc3e643a38782316c0cf8e6307460f0403084ab0c0e0b3423b819f0cb60fe44a78d5f0ba61d8a1d1c3c118b611dc32d819f0e560f040308477033e00d41d187f70fde155421886b109e619642c485ab0aea1fe21d1c0350782018423b819f074613cc32c85970782067c23b8061006a0e8c279865908d2196c01a8d0b19de10b420e86c1097110b6030842d16de168c5e985fd042233dc0e68ead08b513ce6938ed91a4e0dd44828863041e17f40e6818d1d46138468a43a3833e0e8a234c035033e19f41d1c8f11b0e162c1d184f2885b11a45b7842c90c7349c1ba890517150f0623b865b033e143c1e084ab07f2221c43187b10fb6261426084590362116a443c4ab08f2357a431c3f9095633bc2e984790ec730dc6c343f989560b1443185350c0d0f0628784770cb6067c6628e6308ee143c0cf865b07f229bc6578e0f19de174c3b183c11b1215d419d878b110e208a1fcc3f912a300d433e43f99c1e33141fc8e1b0b1623c43fb493183961fe2478c7a30fca1cdc3e8472b8fd61ff44dc87d68d5b0b0c55c44f38fc21cac3e2447789e6144c328841d0e3611da26cc4ab160d11de27985130da6067c328841d097e045c035806d0caa226c23b858906723adc0308eb90c060adc4b784d9198a33cc67744f389e6168c3288ea70a2a0024356472b8f2e1a643ee46b18fee1fcc3f787990d321f1a33cc72b107113ce034819f09e6194c753836d06e224145e68d0b0d6212ac58389310cf2253c0d88d5f08b2130447846b186720db41b8820f0d61251e3c48cfd100d1ac65e6819f198a383c35883f91c36162c698878915fe300a358c0350ace2ae433e86b1039913ce27984ab0cf22476057806489e701a42c4821d16de084410b84f300c90f062878e0f198a067c1e044f3922a13ca478c5d31c011b566ee845e89e72f3432a850f006a13cc2d385671572073433e8e0f198a1ac613e8185114e33ba279c19f179a195428784f512de0fe41328c1f04e6023433c847d09e620e4406886f104d19e630086218a6a1172279c96f0cf215d42d58571173a27243cd43f99c1e33141d1c96f1c3615d41d187a313921fda1d1ccaf12de1b520cfc19f0cbe0e8c28989a912be195432884f300c20ce42c4841d119e04cc68584bf0592045c6d6896f1a4a29bc1fc87e5123a1eea1fcca6f19da32bc48e8dba874723c40cf83f9120e197c00483650d6219543298c2f0a1e16245b78211122a2f8c685896f198a383c1d188cf0c4224fe41a8807123715d42b8462192de32bc67685d305fa188436ece110f91188631085751b12208c2ffc6990f490e8e7078cc51a1614d449f86dd016a05fc1d183a10bfe0bbc22c84c11c26283467648f187f2197c47885131352251a478c3f9120e246c03288fc833f197c0cf88f091fb197c56788fc928f194420e8bc2927f14d422f845d0db228ca492c48b0aae267a48dc3f90cbe326c1b182b30a1e194c5868dde8d630b2432f83650d6208b432a83a302862cd247ec897165627144ab86ba87f3197c1fc44d98fb61e5c3f384d90fd5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58422488bb018a036c03344778fee201c0ab87a28893106438d40c5801612c406243fd9c2620e21e6c4a118ee1e0a11ac00b096230320b2ce5b19e905860d5804f001a2d440b085a3156505860b2816104da22ea006c235001a002c65d4235801a002c67d884b04690cc609c85530a91092e2f88cf50496302a042c0ad01e900366b4800c808319745c3400d801a002c0278085008206ac55583310783107438d418b8b462aaa006c00b10960f042fb800b1096021400683c1035601843f883cd17d2248c13e82a10f3a062c0c78af88783217c005889f10290036042804f00160dac1e08ce70016013c042836b078235ac4258a4b0016003440a43c186362a1c4718123025235d40f6c1ed03c102160428cf086fb063c160825a8663168c1be8e9e810b002c425844907fa227c2a980850fed0b7e0918196840b157c2b0879a80bb05dc3c0404f8016003c10282df03560174412806d009e399216fc1ab040a01b44468702840b002c1028cfb066208d65548a4b085d0816036806903560b7c10283711cb22dbc5f78064840b06ac10282df066208d432e83c10b9a302c52585f105161fda1e0c00b07f90cc60058e5a85bf01740058448840b0b7c102836d00d201b40d5800b07822acc32a8b6f042e19a4198820503560db400582df0caa19a467d85f70f96252c231c4630f390f0667d847685bf08140058cfb05bd092e142885c840b06ac034806d0016092c6b5820507822aac5b78aed04fa28721e0c205001606ac1258d6b0782213c50e4205801606ac12583c1102a1ed410287f088ef212c525442f90722a4441a43c186da197432a408588ee1f42006cd4900190176042883700ba1554405405d88c20172125c31b085d0216430824b08c2002c1e0403f810a00fa217c6d704222202125c00b10321184425824b085e1fc2125c00b10321184425837b10b20ff41b883cd18c2298a0d5c00b001e06ac289851514d62cac005824a89b72fec4638896849717dc125447785160032234c0210d390ff642c8df48783212c44f41ab8016003c0d5850f00160f0402083fd19750f06005850f078211221fec65d06ca0c541fe8636885f002c40a8d6919f6292a1e0c00b0a1e212c27a83c1085b17345258a3f100d0f0640a8801078a10b20d5c1ab0016003a0d5c5150a1e002c1e081ab00820db421787028357143c00581ab089320842fb88108357143c1e0800b109606ac42c85cd0aa615843fb87a3152a2d6c3e841ab939606aa217c129122a238c3348c2e8357143c1e0800b10961fc440a8a63149617d467d828b17d206ac3e5442d8dfe16e452543ff8f960a2c2fa43c18016143c4258cf110c20f021fec881096e224a1ecc81110021c9c40a43c19ad633d2136c26d097d0df61b786588623011461142fd90ae213c3df42e586e23222136c41917a5057e2cb815e8457137c0cb891684230db45bf41d585de18920cfc6690ca5057e0b08658813f027c25d412794962caa08bc5b912f1036606c81168243172c5254117855609d2014c5590be9002e014800b101620f441b81171502210a08bc00b022e00a426f84bb09720bec678842f08f6129c21f815f012204846918e968243137c25c84bb02460df4555836b150e36dc07f82f88017045c00584e109ba04840cf81270322355435541278242045c093800b09be00a43348234824f067c090800b09c2045c093835d1c7e2a3c2f684531a2e30220cfc1210016137c2608117005233fc0ea8c0d094e35c40cf41d583aa002c26f8121022e0d7475286aa83ab00a400584df19fe04842608117024e303468584a71c02067e41c880d0f82128c3c741278016137c0908117005219a451385ed0caa0dac5c7889b1b1e107423d84a708910486093800b09ba048417e84e08243048400584df0982084465641278052002c26f8cff0242130426d8bdb195904860148c070016137c26e84e1024e0d7418881211c7e0b940f6897f12de341a090c029022e002c270812709be0d7475283110242338c60280670b45049e014800b09be045c334819f06d6049c74d8a2700ce2e3a0cfc1170ca905c601b810c824f33fc0b8400b8456045c25c82fb0976002c23d809102be019c5d8400b822e12e4014812703aa002c0cf81b11b6e0ff4671845b095e04841918cd48243301c090419f822e002c758859704d9049e1158117097200a409386690782067c6db8dc91aba338c1ba419f878200a40cf43c1822e002e444800a824f00a460381170972049c0cf83fd0a72214c13fc27f0747218467a427f8b9e1ecc3db87bd12561eea093c117045612ec25c88890246049c1be827f05c2065c31c427f85ca30f41f6827e86fb0b8c43c863886632a142d4422b822e12e40368af500d23ac408b806d111a01920eac65d0da5067e4e3845f08b212bc05786a70e160df435b4171980e05c208bc0290a1e13d408b84c109c2137426f8cf1033e06e4678822b03aa0bf6191819113ea002a115ccf10423172c59841d58b9635c20cfc50f0a26045c28a800b033e0022090ccff05f9045e287802907820e8c0d88c9d022e0ed41d483d919e2301c28a851300160484048800900a614f429c821106ca350c1158cff03aa07fc1988c1f05f90cc667f836519e2301c1ca827505fb374452589550f75075626d8d0b03aa084c13d8a6f05ba) (ReplayFast.packedGroup 6 0x23062ea82371a3a26046b088c10efe1e1c3c087890f161cf438084fd0aaa00fa45ec00f09d6062458e88bd10661f0c58c88cd871e1e42463c6c10ffd22f600788ab098213ec45e48bf88fa2c1c0de48bd900a1fd42188ab9059a05843c348ab801e13ac24cc661159d04261898661021102ce0598062874f023464340df903a22ac40940a197be05fa04cc5d1086e126400b8447074e028404c80de879b0f346d148bb8f221e1c2c38784915739fc584489b89f6203a1adc35b0011225e40e8a3f101d224e26187ce911b2d2432040658cc2233a031c06300ce019400442518cbe0942037c4c700dd221e1558ba490f3172c69f48718ffe002c3fa47658042008c3b2870c84131904104864490c7159c099485f86ba18c2425c231119d1b961b980088c93349c32984230ca90626350884b10ae1a84425885f0d361b9432d8cb9163a0c6c3248661011e097415681891c95217e18d884b0d42192434d88570122023c12e85fd1941215e18d82eb1d1e013402881f109da245a427c2ad04b9212e324869b063602d44fa825d032217f4464845a8d43192400786f911122ad45e486a0880f101c22c47278f1226dc40346f989be003a372c31b058a0974056864980ce0194031802a8c8f19242de86468d8b130c505469b863618d431b81970b0a04fc74742318cb60afc11583250ed208c4192822b057e0d9e0cb8541140908c6118839f0caa051459a423186ce0d9436c83a503ee08c20b0c17713f5049e27d83b0801300ac74f87270dca049c44b802b1d3e1c9c004816116261a6c6338bfa82c3049c44b802b1d3e0a84093889700563a7c39389430d89049e595812700563a7c39380290d89049e0938b13035200ac74f800905160582093c02b1d3e1be439381268e0f10dc4c046f980563a7c00485cb0b9e1be434d8bfa8dcb1c1c5c645098c261422015c6c5005631a459585550dca31cc3b1c58f10dd1b96595802b18d2002c3ae8b6a8057346400486c5086212a44c586e50e1e1c9c0158b1302ee003c5b5802d898614c2015c02b00121b94016800f1d2623f428e40a385660d8c13c402b801200ac68c84a913160024372870f176223d44558bfb01461b1439382b3056e2c4c44b817712c91cae27b84808e4f1b1423e800911c2121c63447078b96049a0b0c29702c21c1a38dc49d19e91c2e22e840514d91bfe2e688588dfb1ecc2218781001e0e3c40246fb93021e0236bc0a108951b5627d89da8da70b1431f8ba502b623ea361c40504c235cc22b84ec890b1f64414881d090a1e42360c49f0d391aee3af800b0ee51ade30686b68d73140427b86b78fb2002c3e746ab94da11741da84f08d4f1f242aa877b093e10c43ca869d1796130426183a9149a1f2a34ec431140d14262848d368d2f10f452e46799b12187a305c04d09e117fe42384fb106117de4fb87f881fb326407e45ef904e131c40f45ed8f96207446688128b2325c4005838b8b220e2c4084445888a318c6da459187162ab20b8c2c511f605c2138c34704e115862f1864288ab11546b1401b8036374c361451b83de2eac173451589f61f3a289c0e30a07129430382c90cca2ed2071c4a50ace181c15b88bf0d1a136c330865b0766038c536837982ce03a2071c43f0c5e23840718503042a0de2281cd0313ce140c34b450f9692140e6c984ff953a36d432144f38c22184c41643b3894a0eca26dc5671769059e0358167079e313a24dc45d190e02341d9c3b3114111c606685e9091628a2224c5d30c3d10d60c88052883b0efc1e1886c8833285c40c43ed95a620c4261881a87830bbc07743938a36002c28f4391906e21f441e405f8016017a1c5c437086a207a110c221067a047a199c80f0dea20ea08ac9ef006e02f416284ab18520452163c829163a1202125c437106508ae19286610c6903de41987c30f220e3c40e40d38fb21ffc3c88289019a08ac06988df0fd9034e3c881770636003c26f863901ee07ec16180d283f7097453380bd03f6014a07bc00f0636137c31c8791080e03dc22f422b86721114471800f024608aa11ac00b00be14d4526800e83c7078c40a87a30ac227a20f1c5f7044d06ae14889f283171fcc24187f082f70a243c64161976223d426d40db86d61952062c799054a1dfa03ccd670fd1013e56b883c808305ec163400d93021dfa005c00b001e01e40058819066601e4020800d035605841c586510cba112411a883d0716194432e88370b1601843fd800b0832202c25c85550936055c3d34041801601e440c800d009e06ac062833306d62aac005881900821fec0c5841d084212e425f88bb1102031c070878d01822a3c4d587be80f300340d5816103c601e41c58ce301b508d645d80e10469036e0d5800d02c201e41258c0f07da22ec11a80db0bdd092e03c81e3035600340b0838b0ca21124559839107260e340058cfb00d6013c20c8e5b195608d425c84bf037e130467b81a70782043401b88bd049501e60f18161035601e41ae8ea500cd0f0640d8a23102d01e60f18161009e06ac005806711122f040f08e9111ba01e20f1c1ab001a058427983c100d6013c0f1896118f20fb42f741e3835600340b084f30782018468b800b083211c411a84b9093629d44b782ab03c50f061e08aaa89e735a40b0800d03560314224c38b1a4e2aca062c00d0356)) (q (ReplayFast.packedGroup 6 0x1e8c7068b4a83971fe40e587f682e3034c2b38551031214cc29b8e1504be37141158ca10bf218cc260810111ce19241e7847b09ea01242da844d0312361c2c581708dbb1f6c3be869d0fb9113622687d082e311dc2da86dd13b60122080c63d088a16d42db8d9680bb01743f740d381a60ab472680d3020212b448c410181a604040b883ff815a018a0b8c2ad01ea00dc71588db021a056c0b84101855a19844ae88b1159e04042564367864a198403283670c69034e069863d031216dc1ff86df088a23aa36fc0d3031235fc31e8b1d0b6a2c821ffc7cd03121f84069834d0b6e3502069c0d310520ffc32d86ad07b3208c74a8dac81a7062402483ff07b2034c49586ad1096192430ccb8f10ee05a41c940d3998218644738e2301a50f6600783d887ff003c1ff85a70cb608721ffc00f00920f1c1ecc65b10760b1c40743c7855a0dd670a8eb8843b2c7468441e38cb627aa0eac655043a075415686490b45075610e86030b2e38541ba40d98c662e5c31a40498092078c40e85eb01b2017c0ea43c38b6a16dc48742db8b6e15e40eb856e83c7078c02480d90aa234f46b582db0786063c6f0885102d90f0e02485eb0ad2036218bc6350c6e065c2a08d7285b7197431a85830a820f0a0f1c0491cb634f46b583250fe217ac06c85510ad20ffc0248d6b100234f419287f101b215440f187590f05078e07a80ad0e1d02de05b83c681b3078c3f880d9102e15cc40a82db04aa1e7216dc1e3009217ac69e80d91ad6160c35186ff031e3134532885105820c5a0ecc33904d503660248859009235ac69e81e307b2076419c88151c3e03646e182db0fbd03660f1870f01b20ce40ec46c389ea2d0a06cc0491ad603643f885eb0f060f3460942db8e1e0c6c54382e71492287c0478213035a09ec0c787cb05b32c7c3ce41d983c60f6443e881d0016204c02488171a7a35ac36182ef0d460fcc0ec831b0fbd07662dd85b705b60b640eb81d88d87012440a8e1f10b2078c1ec887d103a002c38787f11a7a35ac31c86df0d86151236fc815009235ac0c7879d16962c7c3c187cb015a0f1e155825c83b307640ed804910b2205436f87570e3a16d408d8119023a19fc34483c713f921f640a8049102e16643f88d3d1ad616d443e891711790f66024870f03c61fc469e8d6b00a201340c8832b10a60984056808f011a1e0c49b83d9103924de00584ec87b313045a184ed09ea14041368aee83c7012469e8d6b064a0f6431a86390cba207440b887d00a206440f1487d902a163c0248d3d0b6e220451e881287b301246b58d3d0bd616142c18c530f061bfc1e683c3031e266c3ce43c3902e0c940f1ccdf04b61f2c15d81e2862f0f342fa416d9cb617d2058c0b104c1055e1f68a1281f70ab469d40f98ac6055a04bc4fb1025012640c89371002012455b88148093206440a8049126e2554400879d0aae205c36f87570b6a180c302847d13fa21f41ec83c3077e065473e8b5f1cda1e0c3da802f012e031c0518316812f0a6407d80f902da025a4aac79d102e0acc4ab87ca926f20643f8881500921e7411485571c3e39fc2d8492b8cb6249e32a86530b2e13262118392862f0c5c40e44c58d8205dc25a852e862f003c0eac813102e16d456640498092169c0078813102e16d40ea865b062e279440e41d58092003c40b85b71a9a206c1f6818f0aea07546f0438989f6278a024c9271a9a20540248e1f037a12643f88801102a15543c1800f102639fc0bb8389103a196c3c187f102ee1b7c3ab871d0d8214bc26084c9098a13f427c8633044a2b621c4c4fb0a5d01264938d4d0f9620542b382cd126e20442da8ab90092196c3f88e1f0711249e2b382c3048e159c01a86a912472044400891d801e204c3ae8814922b0b0c55848c3886a096a45eca390fbd22ae27d888c81bb0ad406e464b8a7a117a30ccd7f1066203c3ae883a8b2313ec3254485855e242a069c591105212140698b1c8793130c41943178cb613ec40e42338c3213ac11981890f86196c61d42338ace1a3411982c905862372119c5670d1a186455c80351156199446e83c9031e0c5c46181d30cfa31f411948ab9412218c3e14619801e186450489150f71186631e800f115613ec30c87b8915718f4455861983120b0c3328ab889d7003c26084eb031222f432d86190f6a1ee43e1891589f622ae4ed87b28c33245400784eb117a196c45584c10c32233448e89230fea277c3c34923801e130427588ab117a245430c865b119a247421b898111c523364668832923b13ec3c388f189f623c230cc61911f5245600784eb117a196c409881d0c2613ec488881491f7003c27588bd0cb6130447d88c091fb1fcc3f784810fed23ee58e8cb911f62e645fc8481101e163c37848fb9056208450988068bdb17b43f848bf8f621fd41c7877e917b388c45f88bd1156003c27581890982238c46e8981086e23c63fa86c11009238e4ed878091c312043c040cf9b4e033a46fc519001122fe00784c1117e230640088131426204245fc8bd09822c646be48bd9156003c26088bd0fe2204c27b8811163220043608782917b13d4455800f09d6062426088bd0ca2036c32a8589043a0dbc004840d117e0e2c5ac89811c461e1c27b8784917f22fc58c88c1086e1fd440286c10f0d230652988c111bb1de43d886c10f65) (ReplayFast.packedGroup 6 0x130c46e402d81ee00b407682190c7a126401680ed01c6003c0d3806d00d2084c1e7851d1a960bb426940f7805a133c07680e3001e159c34680f70cb6069c10c8690805b038c00784990ace1a3423085a70492196c23e81d1005a177c0f9402d8fee201c3c4882b102a10c40bb802c83a3169c32d824901c6003c24c85670d1a11840f984f303a107ce4b188330f22203c26188c683a30adc0318b010672365a076c4990ace03b434682b7006a07440f9820f17de018a076c23301c6003c2b3868d099e106407687cf0ef60e3c3d640ed8ace1a3424c84cf086608cc20c80e3001e00d41318185039a087c45f80ed0f7625ac06b87b281db143c3be8ed701d9143e0bb838f060a1f8a219cc311a3a1ec2131c8bf037a29bc024826313ba10cc3d944d399f2003c28744cf8ace1a344a844198ace1a340718499083108ce071800f0932159c34684eb00c630ec32d84cf046617b2267c0e5137d08ce071800f0312169432d82330b9a1b9c392875f0fea1e1c41588330b161754283850511e2133c269822501ae1bf22eac83309e6244441545cd81c6003c261838f0b9a13ec47142338f72130c11945cd8cb623322d2c78b105a0e3c3de444d8f1220ac5c187ba84c71dec3bc82630ef910ce2188a6f02ee277401687b8883325dc3ef424b84961f8a208cc910b490f361f38c3887071de452e87b686ff127c3be4317963a297217ac1a504e5036631a8a8301b10bce402843710010a263f987cd0f3e208439987e084af1f3421e87ce84a720a421e883284971ebc3ef838f0ef9024e04980628443194c0b48650839331143f3861b10590566125881c81a7197c3b640b184ea23940ac80a0800709f45a68b4f0f260a743bb81390b9e000c5d2879f0912292c3d140ad8cba28b453d807b8992194a001c36306ae1eac0018796809302b40698cfb009217342ea87bf00f60c94129883d0e060c5c130883700be023c32e858b105e215c2ec8844815b034c67d80490b9a17543df807b04a60c94056819701621c0a056c545086618e203dc25301a601242e685d50f7e33ec3fd828904420bbc19580ad0f1a2e843d382a900f600d4226407b81a601242e685d50f7e0a241298221015a1fec177878d17421e9c154883d00f615441bf880b096213d423a81c8815b35940568702844301242e685d501a61efc1448cfb04ae10643fd82530e621bcc6f0826104b61e9c13e82ab04521e341e680c102ee17fc3f48b4b0706088419f82f305ea104429845ff8d362424333437f81a601242e687fb0f1a05dc1e68cfb0baa1efc12b84190a550a2606980490b9a17543df82530512098438180ad0bfd0a2602485cd01a61f5406980490b9a1fec2ea87bf19f60c6c3f4833b05de094c38188370e661e9c522878d02ee0a241bf45ff8f1a034c02485cd101601242e680d319f617543df8257083209e636087fa84af002c3338be884a701242e680d30bfe002c4178253104a1064509880a84a7034c67d85ff001609e402485cd0baa1efc0c786ff0e0614ec63f80e504a6095c31c8093027e04bc28c815e8dff01242e680d30baa1efc0c787a7106e155c37f8b1f0fa91bfe06980490b9a20f42c588368bff034c02485cd108a081c06980490b9a211413c87e90bfe01242e680d3108a16d46fb45ff81a601242e682790baa1efc0c88cfb064a176441788810a7618e22ecc5b5096622aa13cc53b04f114ce2ab8b1e84f3034c67d80490b9a17543df869b03220c6c0c787a70e0614f441b883d1d1e03ec048808f04f219744ae8def108909e641e858b0cce2c7c3ea85a906d617640f040fb8aa2155c2a2818f0f4d034e02485d501a6353407d85330cb617fc56787930dfe1eb44af88b105660d8c28c851708de09e45b786528dff01242ea87bd12ae1eea2ffc0d3009217543d8853300161ee426185ff0ef21bfc34e8c188bff034c6a685330cb603ec02485d51ab6388c3d88c190f2625ac07c45338092175406987c30a6613ec2ff46ff892a01222ffc00f0f7114ce02485d501a61f0c2da8b7283ab08a41a0811e82e31edc5ac850100161f0a07dc0490baa034c3db85b701f61f0c2808d370f7503ee02485d501a62e542dc800b16b239e2069c0d30092174407d882702e2002c7168a5b107d05c602480d30ba2203407d882702ae20c207dc1d501a601242e8880d0d5200d40b887fd01f61ea4161818f048e074c22681f51bc103ee02485d11072155435480fa82e3034c02485d1101a075415f813302e1075606980490ba2159c41c87a91cda38bc4ab883e81f701242e8878f053e00bc20a89cd030a06540cd80fb1c5d05c600780490ba204061f685ff13b5034e0c480d303aa159c0b8803713d6198432d86d30201075606986a9006a01940ea82ad0a66063c6f0832b089914ce0ea82ad17e2034a226c18f1675075606986a900ca0754301865b006a062433e810083ab06240ea865b058604020eac2c301a605c40c48be90202075427a81890586180423e827d089a14cc353c7270fed14ce02485330d4d113602487990eee1e840bb8742820325bc0808d1283ab06240ea887682e3034c0c4817104fa0afc1568049037a003c2b3844d0a661a9c3cc87770f421b7e3cd84c30d8114ce498853306761f8c26186dc8d4f072c2dd85b5110a14ce35387ce889b159c3f287890fee))) (q (q (ReplayFast.packedGroup 6 0x1294377876c90a321443ee48858efa0dfc34e43778fb613fc45f837689df05ac31f43778fba1f943f083770fda13bc44287ea917f31941d94851924a1f823b6c7ed118a02343f58b090fc514262528755093513fe3e283b707c31f943cb85571aae1f9a1dbc76d05861ebc28487e101c61fac2e982c91bf60f841db87e509fe002c61587e289ff1f142f384fe8edb159c46985090fc113fe27f87ec8a131f741db87c508c2121c284800b0fc627bc428450988c21f943f685090fb62224455877c876f09244f784a50fba1f843b684a5076d22f603180f48edb169c124847d056e002c431865b0eda1f8a1bbc00b0eba1f8a17acb1506ee0bd2457c2b719ad22ae5fe8934911b1f9445587df001e1f8c44687ed0a421f8439587dc911b1f8c2ef888c91570b2c3f2890709561fb428485df0b1e356c1f0808d14761f8a284c7ed0fc213bc3f585091afe1f8a446c4fb0b1e2232444c8890fc61f942b3868d0fba1d743f0488993de003a442c05b0fc61f941bd8b490de313ec2ef8d9883931bc40e443e18fd60f840058afc91070d8c157839c8de3002c4f346dd8aea2eda363c65b0ca5033e2f380ce87070e0c3dd46b986fe1b72048c00b012103964b780e48c1f118435c4519891614ba07dc55301f5057e0b1815e896301245b444158bc21b1a1b9c60f14c1049609288ae8213042443d40b58bc21bc2031c0b500c504960928062815702ac03140af815e018a094c12900c5023e047806281cb1e8c3c48807082a1fda033c0670a32145c48284f280cf019c27983731209019e25880e500cd1ba63c785f98f5231c440644b1810a00d403688cb08ea29d40c7825b09622ae42fc86e8810b221c52f8371034a02140314881809217c243ecc130f1d216641884f7104d215e40185e5100d214621e84f70d711db627b8431142614bc26386f88e8720cc4158913103d1c9e2638a128e3f23e441541e183c21eb2387c7f5086e1fc2314c7bb0c521fda37cc7fd02ee1e3a377c65f11611b9e2b88da08db320143c0871f0f911ae66578b231b9e119c4bc80cd0f011a9657f877f0f320a343e346a190061e0444187c88b7b206c76987de8b672bf430f457f8fca20ac09387f68a9f13ec3d0451f89f61e1a1cfcca710290d561d28355073d13fe2c784fe86ff0dfc3ee44f39602018a181cd830606209a277c7ed12261f821f0c3e1161e1faa224c409073e0e740a281f700a510ce3b484090c690d561078c5c8667160c1da84e70815030e07082b9006e31fc36980c2864302ec6b2430d81c20eca174c4ab0c0d05e60c08b848197196c300408d801e181c02d800b030214d41748459098202344208847065e1f0a046c00f0c0e14d422c84c108ba016c00586050cca2ac4174855102f202340308cd90a9e126c1af85db032a32fc7128d70811b0d5c485808d019505e60058d031b26003c29a845909c20794260837b00b6060419087670dde20fc41a863b0fa61ef448985d310462834321861f09360c341aa83530afe03c435a86750a0a1a940bc852c864313042a8805b03020c8441c87bb065f15d422443218016340c6c9805b1aa638842e985750b650ba600786070a6a1164270805b0016181433282e9064206444d289211a0637b403042e980b6002c6a7429581762b9a12cc9e309de13d41dc8c4e83eb10cc3bd87ad052a1f1a0f0c7b1068e1f0a0d8c6b90f9902fe3c589950f79027e1d2839d02b61b6202dc00f0016060422184df00b62fd452682f90956027c31c81970b0a02f476184f5199e0ccc420409f80b62fd404f82f9179a17e4330862d0a8a051c0fc8259065d016e05f809f179a198426f800b0362327402d8a6d095617e42fe80eb006a0ed465c82e90d4604f419781f903ea074c53a81e085d3137c29c863883c3239c4da88f6817f027c5e6866109be002c3fc87ff03c206c453680be83c32f34330800b0ffe1fe426f8a4d017f296c3f9409f8d42137c00586e7094a12ac2de82f9013e03fc58a88f30a3e2f9427980bf12f601340f082e889e7137c27945bd89be16f2373c4df0dcd06060c0800b001e110c37c84a50e1e1844199c33312c51c3e4208823106a20246c982008df306040058cbd13ce1be400786e788b216f664e8123076a065c61f450f8f7a18443e144f3801604a444488f3162a147c5f280468303060410bcb270a1e20fa0c0c4f3039216f40c4865b0dfe024410b88350fa61fe4373812d03011c0e39588228dcf072427985d58cb61bf210bc6e70392185c279865b01221bfc3fa882b0baa1f3c415865b042d1b9e0e484f30c2e196c04887cf105604b437346ff8cb62c4457b835d0812042237ecc3b119216144e7421789b6207c40285551add04b601688fb187502461b580db0ca6108c2cb85a3183e085c2d482ed063e024409646e78c2e255c3d044f389e6210430b8832830325bc00784f30dce1e943de88410336196c0c08b1e8dcf003c2ea41818b12060432946c59c8e1ec22eac6170b16175440246918a2a276a2ffca81105917b62f3893c8bb313ec36245d581f21e822e6cad3141d04d6024881d102a177c6bb4103820604d407945a5932a2d8a287c6171061134e2ba8abe88332a043c543c98ffa1e3c360880c84c7179c58f8e210eee0e3c3d04233879220720f9c44d102907463c187870f2203de26186d481db) (ReplayFast.packedGroup 6 0x23c06a865b06aa02440f087d108e220821aacd9307be162408a808f01aa196c30181f10d8e0ce467441f184fa1b1c19c887700ca034c45b836505921f44537850b12ce1e8a047cd9307be002c08a85890c3a0d840f8808f01a604cc1fe824a83e3364c1ef800b06c204542c581f106aa18ac0248625026635c2312c1f10b1618a408a8d9307be0d54315800b0efa25ac35486248c570ba448382cd0572361a0f8cd9307be002c1b085890302034c31486631b260f7c2c5800b022a07c43c582c50d520ba4312c4ff101107c62c48d9307be034c314800b0b160d840f843558b161e2c6c983df00160d841aa81f10c510d566c983df00160d8408a858901a604cc315824a811f18a46c983df00160d8441a882b06aa1e2404781771042122c4a243558c52364c1ef800b06c2060450788350aea364c1ef800b022a06044b582c505d212c2047c5750b16364c1ef800b022a06041aa808f0586234c258408f8c52364c1ef800b06c2023a1aac58b0f4618a46c983df00160d840c086250cc618a42c582ad06aa1cdc3e846258b16364c1ef800b10560454469839f80922b221aac5750b16364c1ef800b06c206041cf83550c49198e507896a86c32c94263858b10550d562c481e101a618a432d80d505de0c1c4b584a500c6117429e826082670afc09941159b2604542c483df0cb621dc363822106aa198c1c986a71a4e1bf41b046a78cc61a9c410811506aa1f441ef865b195e1bfc1188a6f00b620ac21e818108e21e245b880490b9108c632d86ad04611a9e08a858b0cc6208c02d882d0eba147a331c355022a16241ef86c710ee196c0f0850b04960d94314802d0502045401683df0b121b1c43b850b06ca18a432d81e104960ce43d1866312d627ac5a587888c531fe42c587f68503162c3d287330fa507de5a587a2813f1ef43d287d3050208dc46b4045919201140fb809e86ab16241ef81150cb621dc760850b06aa2ddc1b0c11500b6147c218836109ff162c70f870310590d86415882117a220521aac589022a196c76086c710ee142c1b184f500b60d5415b860508fa147c353858b105a293c4114355822a1624363836b049621dc32d8ec10a160d8c19c8a7712d6147c14a858b0f4a208c492878a852b16943fb40b181620d54050c361014104560c08d9301aa147c2b3803707be002c3588295106a20ac3fb8575098e1b0431487e7022a1e2214ac431006e06042c5882d0ff22c94360878b141e1ef408a8049102e10dc248872b09fe208a08ac4ab058a045414a46b18a3e03546c9858903021ac441d88351056034c12584c70fce0ff46c084a514263a523f3c57509611ac62b3851f0b1206042c58eb5105a034c592824b0d62012440b84370e56208c29086b91cda359c3e946b19d6a1624069824b0b161e9428f89070f16249441184a51b0218ae4c2896a8a3f201c2c588088a37018c31040d581aa20e21efceb510750f066c18838802f005c25284a300922884416401789461294254847d002e0f043c8851f13b61e0a1e0c47d094a12a425180170782282c27a87ab0ac600bc218847d1c060f7a1e0c4311611005e4008781071e005c3d980950782213a251c4a5001e2b4a1aac32506aa096a1f0c0ff0a3507d6252849a83e31b04404408f8c561eea00dc7b107c21fec0c0845908ba2c0c6e2808f03ea006c2a2856719421ac200dc573008a10240cb80530ffa07c4175801a83eb0f843fd845d015e07d4047845916061ec40c285370c0e0b3c0c688c90ffa0cdc4538e8f04950f863fb83e10ab21fba1f0c5eb0fce0f842f587e70f621fdc3f78ca11cd6128c3bf47e78a86018c209827d0fcd0f863f987ed0f8e21341f087ee8827097c0c8841304b91fb62e585cf0ffa150c3d847eb89ee140443847e78ff61ff43fb87ef0ab221e23cbc4450ac1150e2a1832b91920cac3cb45438fce0cb60cb80bd817a0cb422f854304c11f9e031845f0fc30ed4429464b8c961e5e464819100c60982325c917032e160c05e864b1ab10db63ca87c901f21f1a0f0c6510ca60db428540ed81da1ec43bc87bf0f5a077c3c98c6b0f6503b616787970f6e03b40f087c28fb7178c00940ed8ef21ec43d9800b0f721f6c25280ed0f691f6e00587b90c0a196c3e087c5898e1b023cbc7b10ef21ecc3cb800b0f7213dc73747978ef21eb43d888ab0f8507863bc87b10c7a07845a587928efb0c1c0248ad7060e205c077882c8e6f1cdc125476d8aea09521cfc61d009220d41cf8a208a4b1ecc40085250f011ae640b878b0f7a31043d24099899602621a5c34b15bd17ce15586f68a2f129415c82ad0935142e28b88de899b133457243e1891a17ca1dbc48715b50dfe288850d00110546285815086bf0d7c1b0800886ef0a7c4e6424b86ee003c3f187df0986092c1bf87db0fba0ddc00787e30fbe1f9439587e1110a2224061c4a90185092e3e283b706ee003c125888907c10ede3ee83770fbe124400787e309861f9421b804908620edc39587e109ff12a42258095058a2ba465243b786fe0ddc3ef800f0fc6130c35c437f8fba1f942aa83770fbe003c3f1888d01ee1fb432f87e71502162c3f5837f159e212c15982630f890dfe3f283770fbe2a043f5800f0fc603dc3f6865f111a218c425824a86ef1f941db879709fe0ddc159888d0fba1df41bf843110a2)) (q (ReplayFast.packedGroup 6 0x1d42fd808c80eb015c39084a500460084469891904fa0afc38682710e2901ce3048ba280ab015c390802d0e6a01cc39c85df00aa1c2426788bd001e1cb439284fb1205015602b8721005a1cd403987390bbe015438e800f0e4a132c27d89db0e3101562b384a511a6092402a407380ae1c8401687350016197c39287150c1a131c0388a0f0e1101c62b3868d099e0b0c0c788bd00b3019c69d405780ae1c9421e85e50042009427b846c80af002c39c85010bca0084012846b090e1c6202ac27d0ec901060e48079106d00f636088028077127c401403980e61d6c02a80570076016401c803d0dd601043ae875280831aec020876f00e61d6c02a80570076016401c803d12261baa020c0410ed601c402d875e80e301cc3ad80710e7a122c06a407180e201043b580750e820b3425580a10ee61abc03e40a180821dac03884ab00ea1d0432d8b0680e701043b580750e82028416182cd0e8a1cf4039876f01c6003c314875e80e701d43a080410ed60284161874504fa01cc31240a180821dac03a874100e201de2b388d280e301043b58757001e1d7c26180710ea501ce020876b00ea1d04164807310c61dca039c0730ede01d43a080410ed60b2431e80410ed601d43a084a3156101ce03a874100821dac0718d7f1ab61d5c3af873d0bb21d4a038c07300ee1244298404180ea1d0403980770082057405080490b96173c28c876f0e8a1cf40c780bb035d01063a9849d008201d43a0807100e61d6c0d480490b96173c3b78745031e0cac2ee873d0e8e06be195845f076a1a8c13040a1891202820aec4f70a021aea020cbf700810356039807701a9010602c805700aa00f401c803b00821bac2a9807c808301cc03b87730d76010406a875a808301043a782970e8a0a2c3a482a30e7a016402b8055007a00e401d888714be0dc464886eb13da01245254041835e1dbc020865d0ee6057403e41d9831e16c20d7c5cb03532fdc050404180820c943a2828507b61d22020c0750e8201041178637119201243ab84930143057467a404184fa01043a482850e8a0c9412d8075031e1d02020c27d00821cf414e8745064a0e7405083a4808301cc03b842700821d6c244852e80fb06a40d7404180ea1d04020877303b227b4024807d0ea5076603a874100821dcc13e8ba500ea1d040708b2f06fe07643af404186c628b43298041084613245b785da87b70f6c213c4f5145a1dcc27d88a50ebd0f6e5fb8b6c835316343b3415d8abe1d4a03ac15d0ed601d43ad848900ea1d6c1ed842680eb05743b58075054a1cf4147874905361d1413e81a901cd01d6213805500ae00ec02c8039007a1bac0ae876b0ab601d4389876e80eb15843a285f700aa015c01d8059007200f4375807500e205743b5855b036e066c3a4842b030a096c1558aa50e7916c61928cdc8ac305742b0876a884f05743b585b10ede1aec2638bf7084d16c63b9805500ae00ec02c8039007a1bac0ae876b0b621d3c315874505362a7a315c15d0ed61da45fb84c1084d16c60ae876b00aa015c01d8059007200f437580770d6a162c340415d80aa015c01d8059007200f4375855700ea01dc04785b0828312ac4f6863f02ba0502314c049178a1d5a312c74f060e2e222b0c5cf0ac117de177832517121d3a251c47d0ee62db4213850109461d6a2b0cd3f0aca1d4a28fc5730b5d13fe39886f310d902ce059845e89ab17943fb40e794be039c5d2443f89c239a40f7843f114111c6005815900bd10a668f83fd82b221121efc45708a2104a1c2c42909f2149a1b2c361101d0b1e40782c71b6621141b0c55f0e350b1e3338845070a203c1638a3f103a0d56195831780c6117a186c32b15e50b1e51f881d06560ed448642818f421ee44d887e284a702bc22e423389be18e210eccef0ba633120fbcd391b3907c605d841283a32364125417f868e15820acc1591a9e207402d883b02fe07443d580e303e1074641d805b011e07440f8c82904a62c74600880e83a320ec2ab8b1f061a1f620bfc8411076016c40e808f0f2207c43d581d1101e05fc10e41d180b61e440f881d10f5507c6071880f1052094c18b41d1924a203a0bfc83b12c622cc4ab87d882b7198415f8325073a0e940ad86e102fd056642081f703e221cc41d844302b20124047880f058e155401687ab0466074458f87d88467060433088cf116e195a10ec0f90ffd07c64208cb103e107de22180490302159c41d8d4f001e0564119821d03ee1f0c32b81d10cc22d7c6bd41d18466203c3ff80c303a107de00781591a9e20ec02481810312092c6b38e6d0fb1074636081d083e3002c02d884683c3203442c8e70822b1f1c4db87c881ab13dc29740bf8d821e2a04fc57506e5023e6c981150b120f7c04780d50cb621dc3638603067207c42c581f7013e0784285824b06ca3b043148281058602fa04fc1f703e2162c6c983df0b12023c06a86c70672045432d860310460d5403288b70592027a1aacd9307be07c42c581f70bee1e2c2c4808f01aa21dc27a863b0a3107de0f88d9307be023c08a80d50cb6180400584a9095613fc28f41f19b260f7c2c4808f01aa21dc27a81150cb61804005882b03e212ac26a8b910a3d07c66c983df011e045406a865b0b121b1c19c86030f1207c43148355058607da1aac7891b260f7c005882b0b12) (q (ReplayFast.packedGroup 6 0x6460038837009216d41d483b508a2115c1ef880b04fa14f46ac8d430fd21fec0c887d5026e209465080c70ee10646003880b055603d43c687a7032216544124191800e20dc09583c5091e0f7209bc0490d1e1ccc3c681b90f4d017e003883707c6012402f82f919fe0b042708309040612fc09b81910256001c0248545101611446f4886f19422092184c00b0b1e2112101c4f5000e002c101884485f3012426f82c187c6001c25c84f5001621141e1883682ab012431a81550c6508ce3d485d30f2508865da80e311a6198416741ff8c7207fc464403d807a1e120d5c45f076a0c8a059c0490a7202ca095c12b000e06aa095c049025625bc110815901c616d42db805b163a08960478640844304ac4b784990092038c32d85a70dfa192411280690b460882112c393001235b432a41b981760b040c7825e8257001c09581ab9016155441b412b809225bc4f7812b117a2542095c96f025606ac2e980490aa206e43e189ef0f66174c00587b9098e1de436087b083731ec431e85030cca1edc2d38a250f5906ae02485d30aa204c43d985550f7504c64f78035159e0e5c33e412b8a9a20e2003c5cb000e20342af80070b9604c43c7812b0fae06ac40641318b96001c09587d70bd633fc02480bb037209f4147813104bd06e600385cb148e2032095c0070b96203424e85eb19fe04ac02481b90ffa08cc05d80f5044908ce3fe849d10f908964ad87a8841702ec15584a7082506e62f58cff0b9601241538b41044a082c1da845f098203d425985f90f1e325442c81b8844b10d466f420b809217ac0318cfe83670dc437241478ad21512098c18f0f5100ce3d48b1f0fad001e2e785eb0092001c24e8c0716161ecc19585dc800f173c019812b017a1edc02487b3000e051c27d81310f85051e2e780bd0b6a06cc2e78033017a1ecc00387b7009204c60f3891f0f6217ac15182fd0ef227c41c089ec800f001c2e78033025602f43db85eb009216d42b9819702621ef41f383e50abe051c0d9865d0f6217d413e82a305fa1de44f88ba50612107c4f641478d9a13ec27e87c30cba1ec41128760800f173c01980bd000e065c3d985cf0abe012427487b70c6e051c194845b0f62129c609877883671ef44f287c2800f18d42e78033017a1edc0d986330b9e012400383b5113217ac464845103f214d46508e6b18ca00d44a782d1009506ce2e78049036622643d88633119207e42a28551041621a43bc87590f65082e26084531b8a02bc23a86c30ef106ce46a8048817b02f40244033809200cc05ec32b0366012419580bc806704ac27b8032840716d450c41e7809206fe32e88b50c6a055627388988067173c2dc80330f7502f60cb80bd009104ee1da8583081504ae2e783e3025604ec0aa804909be12f425c84f506a206cc0df83b508160be45fa841701fe129c1c941bf80161f0c02484df046616d46708c3d029d06ce0248853076a06ca0aac12b0b9e1ee40aa81b386aa01220aac12b0b9e1ee409d804906561f8209dc12b0b9e012409d87b906560cb209dc3e30092137c25e8197027614e422f412b8b9620c41f1812b0b9620fc0058e450bd6002c6d985b7113904de0248063062104ae2f5800b1b66172c67f8049067204ac1bf8d9b1b3e0a9c5a0813709ba13840c88cde826f369413a412b8672012409584b909c2018c547412b8672366c6cf82a7037e09d2000c553000218442c785df081e1902000c5df13ca154c1018a7102aa06cc359820b0b9618442c789b30ade2b2c30f813703ce0fd425a812b00020faa101c58f0b5a080c4ce4207811e081a1bfc3cd06fe04a464e43cd862e0dfe27084dd096e0f32136c37f04da313a1ebc83d0f7a0a143e943cd80c6010a1d6c0e107de308216bc2d70fd2189c316862f001632d21d2c57d0af603521cec825196e13dc005882e820b2d343d381050fa907a63db843d0f7106de27388c91132161431a4099833600bc14681b5036e2aec0f4809886ef08bc06a4039807213fa00fc039003e0f32067c039019d09c600f80390839026600f8039013100fe00f8039007d093e01c8468800b007c0024225803e00e4112411d803e00e408e4083803e00e40414235803e19ca117c01f0cd5082e00f803910d507de01c801f0d1106ce00f80390ced06a601c867482bb00e4341412b807219c206ac0390cfd028601c8b3e812f07dc125407d8fd61fca03ccb1b049501d64f1815880e7058c264406f9b8e1fa202bc7cb0fbe025c58d405587fe0972011c6090d6d00862c288c90c6d007e39480570e42008c02a801f0bce1c340d987010b4e1c64382849f0aba0eb200fc0570e42015401183d70aa22ed438e801f0042180c300871904fa11f4254855d0e021c14356824f0e11015639881390e3215641eb4025861e2e1c105850a8047009401187310e3212741d6402580461cc42ac8718804701cc38480230e72002c32d865f0e4a1cd403787148047177c02a87050046009403c407380e61cd432d866103121ce438a866f0e2101ce039807d0e72177c26080570e42131c26887250e3a08d403a407d8016131c392407380e6177c39c865f00fa1c5438086c10e3101ce02a87050046007c03987390cbe1c542ab807d06ee1c0203ec0550e0a155c38c83f90e3a12441d640798b1e04aa039c0570e4201cc392800f094a) (ReplayFast.packedGroup 6 0x1bfc57b887b02b21024084833906ae1f3c2f1824d1059022e03680690725010632e86350c6e05141ae83630faa002c417865d0116065c2748819086e01020a2c65d089220f441b858b028a1efc15382bb0faa14cc3d341458cba1124005882f107a185c04581970b0a13a40a28819074210dc0b382af1701059e7578836816b1ee405a87b682b716dc2f641478592218a09ec91b106904ee3e4878117661fba09bc44f049502c615685b10cc2056c0e280b08137026c307812b890e1e0208ec7d70ba61eb2088c379076503a658d8bbf0e75017e40685d30f65001e074800700be32a43eb40eb80161f3c49284c70f9a1b042528d810f8d001e088805f000e04ac02488bf01d60ab415982b7046604740058137027616e43c78839101a209c42c8a5c823b16e408e85d30f1e20e440688271996297208ec5b9023903ae0248007117e017c07588bd043904763d981710705046e41c880d104e21644bc40eb800e0124088811b117e29d40638dc501d614f412f813c81d701240038111117e046c53a80c71b8a117c260813d1da2138470a8eb907c6017c1e880eb183a213c0a58053080604740ac814708fa200c2c38804828f29d40638146823b197c08e8c1704e60bb41098046828f11f458e8a0b117504f623e85b9027a174c3dd817112d904f602f85b90b6a28da08dc0490c0e14d453a851b074e1882074c13d01d2174c3d980070256023c5f6857081d30124003814704ca04f408884a50766059c0748a6d0982017c08d823317e60f220b3c1670765051e02f880d107204443c785b9104e2944546413d823609940038111006a19f43cd81470f321ddc1f1843102ee127c360813d0a5e13044cc87a082df29b404a8b550765051e00382bf0092046c1328111006a19f40a384a502ab146c46941478f361e8c3bb85b90da21e7a08dc007011e04ac58f8007011e017c095893f1071044602f800702560124255847907f208cc08d82cb028e174c3d882290f7a25ac0884147800e0124255812b00be0fe423c811b057208cc41c87d7011e2c7a09dc5d317d9046e08d8006826f023c373411d83661934327842482370124057804905d212ac310409b8916183a02fc0070b6e016c02f815901362c7466740bd8cc2315c0aa409b800e012405e809b023239ac1d94119894a126c29a8220813722fc024405f800e196c01080490dfa092c01f80bd00be15cc068892b067202cc32485a716ee001c047811901361fbc40482550f35026e04d82011045026e04d87f304aa1e7a08cc2950f7502ce30c892a80bf001c32d808f007e016c31984c100be20ac40380b3017f284c41040b3800e04ac02480e308ed017e003865b007e012437e8633011e02f402f80e3094a3284024800711a209f412580c7117e253c1b685bb0b6a1b2c137405f817e001c02d865b007e012437e824b0982017c46481e5017a1edc3f9892b0dc6207c19c85b7016502fe003805b0cb600fc02486fd0496130402f88c903ca023c05e85b708c224ac19c809b100a1ecc36d87ef016704640b9409b825621ba02fc82d101220d402f882309ee0206243811680bf1fe402480e3094a386c5ba80be807f1974045401f82ea05bc01f4007800e02043f4805f105e007c41b86f3107a04642c582da8103026c1f18049000e020441b8cff025616d441e89fd077202cc31c8c3d076a04ec22f8dc510161bd44128b2908f502ce0598196813701240038081106e04dc67f86fd025616d441e89fd07720e440ca858b0cba232431782110136063440586f5104a308423d811b1bd207ac175409b8f4e2c7c3ea836b1919007e0038137010233fc04d865d0ff61fa43df805f105e20dc00f883c82370124239847b094e31946ed409b800e1fa409b80810f7e33fc02f882f106e20f4045801f0ff5008602480210c69022e02481e7032e13a44b4401f87ce0fa400386f3025616ec2dc85b50b6e0bc40b982dd06720cfc19d833d03b6075c2b587d5003e00e42a4809b01160654063827a82330f941f4812b0b6a046c08e8119003e166c0ce413d8862131209bc007106e21142c7805f105e16d42db8a3a8103001c4058007027a1f54040818f0f4e20dc0a3819b026e1e3414681850256285209bc007009216e4545880b08fa129c412839d12f10206003813d0faa051c41b804903220ed440582030176350c6ac87fb0fd204dc04088248407001c3c680490322001c40583b500be02f44218b4500c6350c13c413d800e017c0a38203027a0c5c024413d809220bc41b83b510161d74412806318ca22f422d82611ab2024c09e812f00d211541de42038a7a064602481470406117a0a3c0bd000e017c0c8814705820124190878d1ae6130427884090a8a018c12f851b01ea098415387fb1a0a05dc23e84af18ca024c170827b034a01b41e7899118dd0b060a38191000e017c41788370092202c101845d0582129c3ae882485f338ac53a42c188fa202c0c784c10f1a12bc6328a75054e1a743fd420380c601220a3c0071016001c3ea8837009216e40a383c50d321e9c0dc8a8d0f1906d6028860a828f001c3ea882504060b040c88007009232543c687a7017a017c41b81b5030a35cc2788409028d06d6017819b051a04ac0da42c18092063c15d806304bd080e00388250322001c0248c9515f61e343fd84c10d39))))) (q (q (q (ReplayFast.packedGroup 6 0x81c1b641e1815e116a0b7c4ab0c020b2c005805b0cc9059e22189db001e224a087c7d90f8e1e542c782290aae043c3e4414d876a0c3203dc07b12bd03161cc80c4827b0ffc12f410b86f60fe4085800f102a20ac01284fb107206241d887e482172f9c0b98cf881a31fdc0688815004a20e432d808f02161e2471187a301f2201a085c00b1056130c08540d18fee04f43c4814d100e1b0432d8807093e10c40bb84c10c6618dc06881d70a5d0536005882b1072131c085413d93de25bc047847682171b0440340ef87c2116c22e840509e204fc44540a58fe61fbc3ae87f6813300943f884a50fe61d743f7401b80361ffc2e9800b04a2008200dc61d004a1fc43fb82450c7a19943f78431122615543f984a5176a159c3cc80990a6a006a04cc8d1094a2de40b38516804b009405281e5011e32c44048835099e1e9404c80f90a45026601280a503ca133c0b785210131009607781e5014a0674012824b02160a2409e892d100d04f624089730fdd03be07780a502de04cc2a885d10016008430681e5004a092c21b808f01921cac09e40c98f92359c4034025814a05bc012819d11fa067426880c91042276440340c9833a24b40a6896f08862e54052816f03ca067400580210c1a10dc40187c90db61e6c350822901920fcc0f085810961078621b8723130e19ec0ae414d814a05bc012810a814b34b4052816f001600840a681e10a420e3c10e41e1829a05bc00580210c1a13445078522829b05bc00580210c1a134464280a502de002c01084370a421132052c0a501df06742688b98814b0674268802704c2080c0f28caf033a05bc00580210eba03c40b7800b0042078436d847f086e13442e8844b09a202940a6830b01dd078630681e084c305bc00580210f7609563ae87b2840707940ce8255040609540b7800b071e008212ac7850f120674470425195921fe20f2c1e5196220220f2c1e5033a24b2123c4d50fe507960b781e50a4205ca0f2c1e502de091c0a38d32848f05bc00580210ba2091c5648834848f110c0f2816f043a148c12880d31cda092c35c8a811a5a1e6c14c852483cb091c0b7800b03ca0082123c16f0016008430684430b9a34b210ec4190f01005e00782ad002e385448c416f8886003c010816f02b108363d68a0f0f8d080e3db89330f5907960f280ee81a7034c32f82b301b630d44858423174d078622185cc8133110c0058ad30cbe360404c84ac82df132c27d802702af13ec306891081332d7c15f860311fe39b4221800f0042012423e8025115a023c221800f0042154430e8443009216cc510842f1b121e2c40480990f4904063bd87c914ba1f42019c10100660d12080c80d02ae00cc40d800f0201055e019880d094a055c5f987a90ac6211c0b788d30566354a0b7c4a5194237143104157894a203401987fd0cca18042b383c102ad03d607a8a7482370d8c32f8926806705bc005802100661ff4483881b086e2034248865f16be046a0abc0f90f5100ce4068839001600840f08839011e20342aa837b02ae05cc01941e190b2209c21e8c0082df055c3d4878f03c21ff437c829f101a127c00588390d3a249426083ed02de209a0f0c78f02ae1ea4406800b0042197c0f087c10266009415f81811072092c492882711a239b4024881b0fae10dc6b341e1901a1e3c24f81570f52158c21882451072249441385090405055e0a3815702161f020abc56702ae1a343c7800b004207841c7881a82af209c005802103c2055c40641e1841a159c4be81e0841b159c4be814711a60adc1e484c1022107860058827028e0782101c00b00420fb4383881a83eb022c32c406980d20dbc02341eb80c214dc55141e781f2200a0f2c2ef05ee092c1b589091bd2236a04ec09d014a0dda0ebc0731041073e039879e800f001c2b6419d833a01cc41081c59502200a0cec82300e7140427b815900160082012c2bf0cbe21d45c3802500e6034a088c11114d906462f083b0830b20c4084c1851009008601081090fea20143308831030b17fc4154175857e159c3468035072e091a085c18f122a012c01a810b13a905ce2548249006e050406141099056023c4028555004204240ac84310cb620c42d5857510590426084863d06f61994010404b831e159c16181cf03a6083437689a5009504260b9802d02121e820b9c82b0b1e207c1008804828b163c07c40bd87da188a010c02110561f3c05e881f105a1bd440240bd811e20b44028555163e1e8401680bc8043169c3d080210fea0426114882b0aae023c0878804817b2a044184021905a0084415883115022012010c021159e17ac0a2402190562b3c3d085eb100a04245b8878700420afc4688925103d00862f5810916e217ac5678159017a008441887a10f0e20ac2ab8743100a04240fa843102cf127c3aa4109905620144178159017a05cc0b388cf1cda1f3c084824b169205d2084c1090bfe20c20bac34d0e3d05ce56787a10aba05645af8763103d059e402882f159e1e840b3881f0d321f3c25688b082cf20bc567804902b202f40b380130495059e4178acf021220c40b380171161059e40288130f4215743e78159105a166413140bd8bbe20aa010c82f02120a0405e8020828b20ac3d0882f105a0514051c363145a22c436389270a1611bc10d80a2828b255c3e74109905e) (ReplayFast.packedGroup 6 0xff40058021016617540198043033a00ac06789ef087a32bc10186d8819f17ac0bf83fd001600843ae879b0bd605fc1fe80b30baa00cc3b68808816717ac0bf83fd06f603440768025006606240158043001624ac19c80b3081a196c047838b00420dec0c08023025a077c07780250066062401580430046073c3cf87930d9211fc11b80ce81db0dec2f5817f07fa03440158023102e03b432d812d044d03b60058817009200840c084d3006501361c481588087010c02680ed129600b408e40ed809a010c0078021030200ac04780ed004a00cc42f863102b2340c19c859081db010c01580bd8796008a026c0bd009a010c0078021030200ac011808f039a0624076823712de0124048843717063b7a0e6c1bd00660fb40128750817b010c0078049030200ac01684cf006600943da87f1060e02f2077c55701de10dc04840ef8092391c077414b8ae6040a048c2d9102901362548400808707bc25283b31b8a116c021804d02963a3a021c3b31b8a02440298e990766371404880530086129422e8e6b005614d425282210d55010e1d98e6b1b8a00d4252845b08ba02440f7802b0a6a023421f826d00862ed410c838d041e14f40e682ce83df37a41d941b5819a28ba0d8c18100660674112405d8a4e14ac218805c82ff0604047802b02fe008a092c00b0249059e2048406824b2b0401040ef8f621ecc07c879281a709543db4091894a1c2a015c263117e00ac005805b006606740b3402b83620dac01582b7050e09d4034cde9008d00ae0d8836b04c6024406986c704e623242118069063a084401540d3812206c41b580d3036a07bc077859f11b637a409282ec83df0dac2d489091bd209ec092c213034903be0a58336812306c41b5809101b731946f482ed03de011c54481f4812306c4131809106d6034c46d827505720f840778a6d0bfa036c3298125099106c613188bf0361079e0f3879e84f3333c0ac41fb863207ea0abc15902ae0082131c2630066003c0128817073e0082139c65b01b509be21b84fb13b61bec3d942638122003c010815909f6072440b89e3102907260ac802109f6023c30989c109f62e4a0d8cb1d02cf32e40c085eb170a0ff2048c65b0121058e61d816307fa13ec010805b09ea0b5c31c82df0975058e0c2865b0ff504f612587e8803f007c298410986360722010c021105e058c3fa81670f72042413e82a105461e843c3813d02c61fd40b3818f0f710426010882f16a6042205bc2ab0d4602dc4614109804220bc2f881091062058c3fa8021105e059c3dc85f5009206c43d0810f831e043a130c0630a7a38f212fce6b12b109661ff8e2b01eb0aac07a421d85560dac4848de904e908360458e5882c7008441781630f72173c10641b790aa292a0d7c65d036e061632e8c7482c7058c416416f809233d20b1c16f030a06bc10e87cf103e0c94010882f1396058c4098cd50f0d08760d7881f021220c410e87e3128200844178855106600fc67a421d821220c40d7881f0d36197452d8832835f05bc10e8185035e0084417889f0bea204c148832b0bba1e1a10ec21d077200844178139194620aa10ec7cf02de0964010882f13e2087212cc78702c7008441784a1021217d45718831054a1ee412c85b080d3058c0344259831e1e8212bc55f129909461ac835a836300840d8882e843b27a4409420d86c220120f2c49d12a506c62b28804835f00845a9882e82df0084417855f1009059e010882f052e173c5a985f0823b0094019411990aa17c208accff1d12393a087c063035d032e3e480230faa043c3bd855f0196008c3ea811506c1043e23e84a7021d045601187d50b960452087c7c900461f5408787950aca250c6728cf510b6045601f87d6821f008c3ea87c9037204063d685cf06c103ae26389f8819731244f940778c9202ca011c10f004601dc3e687d90fae244c3e84077820201dc01187950fa21f242ae87d904b21f4a011c7c9021e01dc3ca87d10fae002c3e784c700460404065877b01d6047433c410f82021f4406580770f2a1dec3e489250f9a044419581188203059c03b87cb004a1f5c08087c70cc2032c00788930f9e10dc4258a5282031f2c065877b092a003c449869d0f9101de3e8816f021e01dc0d887cd022a1f5c6bf825702010456263891303ca0082087c0cb0ef6043c3e6848b03620452087c16f0982043c065811082df032c3bd816f0f9201dc0d88a0a83cb002c3ec4077859201dc087416f83ca1f5c0b7819d099e07943eb8023041905be065877b02de127c3e4416f819605bc3bd41e5821e038c0d88caf03ca170c12b800b1afe394c3ec41e5821e038c0d88101821e038c3e680cb020105be4e987c6821f1f243e5800f1126043c3e380cb0d821dea087c7cb004a12643eb40cb82de032c2fd81e5043a1eb408787c7120e12ac46287c90fb21f5c2a886dd0fa508761fc81e4821f032c2b3837b02de1f4410e865b021d08761bd87d70cca008c0058c8f0f9d032e0f284ab0196181a0b7c1e516e213640b74203878a0eda0f2c7cb004a1f5c3e481e50cb61f643e5800f11261a420f2c1e50f921f2c30284a90fa206c424087cc83cb0b2c166816f811e0db20b3c7cb001e1f6428a81670f91032e0b782c50f5a0b2c3e380cb0fae008c3e78307023a22e2065c4ab01961f6416582cd0bd6)) (q (ReplayFast.packedGroup 6 0x1e7c32d8229013e023c28f404d8076003c010802b04960e2c026823900921cac35e8808801b00ec015824b001e00340ac8cb9163a113a006c03b001e013400685a70cb6052a006c05d004a00cc015824b001e0e2c01084c312560ce42d2800c80bb1fc43c180b30f39013601d803d0f6a1edc026800b0042130c50987b2809b00f40b887b70f6200ac125819102b100ee01e807700761edc3d9804b02b22f3c100404b807a1edc0b8800b03d2300201dc02b0496017401d84d90096056465c866500b62d1c227404b80ba00ec05284d880770174025803b0b4d012e02e804b026e016c010403b8076002c010865b009901de01e87bb00ba01dc015824b09b2075c07280a58056092c00580210cb603ba02ec05d16ee0294076800b0042196c0688033098e00ac12588d9006600f42e980d281db01745bb80a50056047412540a5807a00ac12587f70f621fcc123807d003600cc32d813a80bb017407680a5048e1fdc039803d0056092c09dc01301021fba076c05d00e600f4076802b049603960ac8cb9089d02ce01580e50495017601e802b04961edc3c287f301ca1e7a01dc12b00761e12026c05d0065012e0258159007a00ac01988af094a0674424802b04960ec400d404b82b2340c5f382b7023d00f601e804b001e008405984c307da205440b813b13d6196c026413b9002042e5ca838b10222d5c4bc40b38096003c01e80b30d5224e446080250066196c0d840b3809615442b380b30066009467540b38ace012c0078049007a0b140c0802b049602cc40082f30192030c42b8803172a01cc1808a748167159c2a8804b001e0084047803d0166042c09d89eb0186196c01181590daa0242085c03d01a2042c0ac413b8096003c46080b30ace0084047872b03cd02ce0078021007a17ac3fb87f101661cac1fe81e30fe5012e1fc803d807a00d402540cf833a2d1c02d8032808b002c010403d839600cc01281810056023c4b78ceb007a05643328045094a24043cb8022808b033c0e5803d0cca00ac0198045055a055c75c82f500c1033e01e802f199100f601e802f00ef075c0da403d839600cc0058021004a25bc675813b039600cc26381cf00ee00f406741cf839600cc230805d0eba122c3c0413b8066002c010802b0276092a0e5c1810056092c02d81cb00461a9411f81cf00ea11840178043009207443878a7883a300ac125823f067629cc02d80210f3a1b7c3bb41cf8056072c011808f03021e5c0ac41cb80b600ac1e3865b02b2072c0178cb90afd072e02d8021078e196c0e541cd8986277a0e5c18100561bc40ac417f806605fc0128684838b13ec0ac414b809200ac0a5824a8277008c09d875d008506d64a387f680bb131c0ce805c808b056401584450d4a01120d8c021026f32e40ac84fb005604da0c4c033098e00ac0e8417f80660094015824b1b8616f20a5c03307da0094494414587620562095c48b025504b65148020823f038c2528cd6823b056430a83411a8103f6336815881ef1f6c0ac40ed81da075c4a340ef8d3e00ca076c02b049603b43cf87b701ca1e12076c00b004200ac125875d0f361e043d980e585e22e82052c00b014a008206cc461005e010c011809908c200bc0218023016b22fc005802f12de030c0e6865b011e052c04fc02b01b1026600580210f62006c019865b117e2f841c787f080ef0ab401b86d3005e01dc05a800b0042027c01981cd0132055205ac7ef02b202cc46885430cc902ce3f8800f01ee008203bc02f0056092c03b80b30cde0562059c0370da61ddc3cd800b0042027c3e2803280ef0ab401b86d3005e17ac03b8781028a0ff4005809f039a3854469409f855a196c1ba4077845200ac12585eb16961cbc19c834105ee167c1fe8033034a086c363402f806e01dc04f802f0f75027e3d187f70056092c17882931742290c2778788805f01dc40387a30fee00dc36982ad0f12039414f8177093e00bc07e40778bd601dc06883fc80ef1e8c3fb802b04963834114866d023e1eec085878880e30094015824b00921fc40078ad311b10116015824b004608fc4b3873b17ae1a1a021c043008a1294005802100e2360452b82c9035e1e940198233159101c62f3802b049608fc038865b01c623443cc827d0676088c1d94071801600840198071006600ac125861b098e01da038c01b0f3201c43d84077806600ac125807706e600cc13284cf141e2fb203bc09f0f490116021882300160994015824b008a1fcc03a80330bde027a03ac02b0cb601da022c1470f3d010e04785328057010c0158033033a01d40c080ee805701d4022802b008632bc0c0805b0dfe18c40478159163a280a03ac045005602cc0e540458166010c731804509d6252c43d811c808b02d4059802b008632bc0228033003603b40d88158808b01d425580b30086016c01080cf0592198443d804515ed033e3f9807d0fee1dfc34b87ee80eb00ac01180b3008632bc096803300b600840bf87f300fa01d416680cf0efd01d6059804302fe1fdc3fc807d0c0a196c03a417f85922312096c0b501662fcc00d40b58166010c731808f008603b40ac812d00b6062405a412d80660604021819d01df09e4076c0430cbe0d7449340cf891606d2059c37b0bd605fc1fe80d1016617ac0bf83fd0086175401980cf038a208a067c5eb02fe) (ReplayFast.packedGroup 6 0x3502016c00d004e003c15f802d1afe19844688b1c805b13d40ac800d004e003c15f802b0066067425288d300c224542a74025801a009c0588064802f006c0398c00801f00b4013800d005600f401980250086197c0ac804b02ea003c00b805680970034016803d00660094021865f02b21cfc4084043806600940168027003627ac48e8810807b003401382bf06cd00b60068027057e00b4012803300ca0c9412d8541045500b60248027001a17ac01683fd001600840998817159208c4019402d804e0034015802d006635fc03280b100ad00b631e81bd001e037a013c027001605640c0803d199e009c007800d094a00b404685350596126a016c027001605640068d7f001e00ac016403d804e002c0ac800d1afe00cc007802b09ea0674030802d91a6144c1598096804f010c013802d007a003423e81bd17e614840254043804e00b401e8815001a010c01986610932012c05180bc8097009c016802b0269010e00d800d0056092c06f8521028e2a0435c403d902a042c00d402d801a17ac02583fd035e008401984c7005a006c015824b007a1d74021404b805a2f9c01084fb02f1010e4c287b6807b008426380bf003500b6010801b001a1294016815909f600f415988b311a600cc26380430862282c296878902d603844f889ed0226107c01b81c306be037428e4043805a05642ef802103022e8a01ec02b00460084016815909f601e2016c4a508c200340c089070dde008c0888043098206bc3dd8835065e00ca013c01b0862009401981c9001a19842218049004210dc01581470146008c537802d007a009c025800d0596110c0248437003600dc24884c307b2112c04a852902d61d2a025c023088601240c08edf12660f6201ec0250066110c00681c90cc2012401084370056028c537818100462f74261852113023b7a016c0250066110c00681c90cc2008421b80a3004632bc2f3852103e5006e006802b0496006c4008025006635fc010802d02b2226c0a48806805b006c4008025006600346bf802b049600b413282f300920604064402d801a006c40080250066008c33080a2804f00ac125823f030229e40eb401b801a006c40184a5004e20246c0800b004206bc0c0803300be134a013c01b100600340c08159004e0afc469802d100e163c01786408077129400682bf02a900be00684f509f607ac010402d80760562013c01b100600343d980270cc200b4469802f0077177c403402f806600ac1258567183500b6015824b001a006c401837b04fa03a45cd40278036200c252800d1162234401182c90f3620244ab88068037003400d8461004e1984051887f02b1009e230800d0036046c01988071226056200dc073001a0604015824b004617a401389070035009e01185e90056092c039818102561e040668a2b0042002c00dca3102b1003601680270fe6006c3bf848b001a008c06685e900fa00ac12585eb16360ff4005812c8037009c016801b0fe500b6013800d004617ac01783fd005a00f4078803b006600944088043104100f6016803d004e00ac125800d00460cec4c7402d801a17ac01783fd00160084039843d0136006e015800d004600b42f485eb005e0ff40058021087a00f400d8a6f0302172402485d309b2196c019403b804e1e1400d865b1c4500be00680230056092c58d8027019d00b601e80270bd600b41fe87b300961eea016c00d004600f401387b70bd205c4015814e803700ac125801b02b200340138023175e00ac125801b02b21854013803d001a008c0168171125d00b600d803b0ba600cc02d80210056092c006801b02b2009c54c8126803700f4015800d001600840168033129e174c0c4801a805b009c0068074804f0034011803d0056092c0178049004e179c016804d002500b6017800d0ace00b4346817e809b00bc013800f004200f4015800d0046092c4b780710066196c04f808f0ae6186c0248091086e040c3624027805e003c40a8021098603440e2802680770034011803d005603dc125402f805e1fdc230800d004600ac1258043178e0562017c461001a008c01780430076038c33284da807700ac125800d004600bc230804302b2185419d84a5007a29bc0ef8a00805f0034011802b04960cec252802f08f20132006c03b0886003c01084c3001a00f42f58099018609bc02e83fc813300ec0128033005a003203bc6511d82142a01dc0770076034203bc03b001a00ac0ac8de502e6013601e802b19d100ee03b804d00761fc2026c04d001900ee01d8431001a0264052800b0f0602cc32d83ed02c102ce2d38076814b12a443383811385026603b82b7001a00ac1258159023e177c3f8800f024e008203bc00d007a00ec015824b12de00dc03b81590bbe04d4252814109360ea42c7843114721dfc714879880ef003401e805d816a026201dc03b0bd6177c1fe805d001a00f405a87ee80bb0034400804d894a092201dc80100760034252803d0056092c12480d900be004a01dc00d007a00ac12580e301b21ecc3f780fd0f35003601d8923001a0ae401d800f007a0094019804d1972091c068865b0bca180c04f8551100615cc21885a701e50136015824b009a1fdc0eb80d10289013601280330076003c01084c3009a200c218805d0b4e196c58e89da80bb00ac12587f3004a00cc024803d0026))) (q (q (ReplayFast.packedGroup 6 0x2a4223409d817e27941fe403b817e013c02a80710b76171403280730afa15ec26b83a503521a5401d8307131900ee26885bb09ae03c401d805f0486029c4dd403b92e604f430e85c10b8a019401183fd0e9a167401d40558296015404e40f7826a013204ec06f027a08e412c804a80ab052c04e805f046e012c18782bd00a902760a58065003202fc04e804507fa17044f2409d8296006407b809d07fa081c07e40f782160134261814b00322e5405f804f04ca03c42e085c70b76171401183fd00662f64104832701ee093a085c14b0b8201940398573021604dc0ac8e3f009608dc11d823d00be006402780bf02be18e402e814f02a1057e0a5810b02b20c540ab41378216052c09b8159827a01bc11c82b100961bdc05d81aa826f01141fe814b1c7e012c11b805f003204da0a8c3a500b600bc0b2410b82960564082810b02be38fc0258151046e017a0afc13d00de0eec11c804a82b3057c09e823902b2012a0b2c441045d057e0a58e3f009608dc02f8019009e01940ab81af082a0ff20acc32b02ad052e0a5805f00de08dc0258a0900ea01944ab80428297052c0abc12b00b9055605f89e282a3042c08885d6829f01742dd85c50999052e2b9814b027a08e402582a7064a18e4260832b009a06f4680414b862a18d432e83fd040e03f40a4c1110d7d03f62e085c51475014e081805281f70bac10a81ec801303f407d8008828f0e3c02341458c22228a093c0710472012c2e086350d4618cc0938102828304546d4802082772f2457a8e1d022504de032804f1dba010a09ac49100b504ce4c0804682630814668412f840a33d2096c02f040a05ba095c57500c9048e09c877480531eec094804b01a2048c01487b28253012c01f83610f65048e5dd804a807f00fc04b40f3813e03ca000c575000103be32e80ee823f12cc278411d896613b208dc4b307e1045e259812e804312f4010411589720082089c4bb00410446094802082171374010410989ca0082083c1230041041626f80208207138c01040fd8a22008207dc50d004100ae30e802b141d03de2f0815081e7025c58b407b86c601ea056c6e900b902761b180ac8023004404e40e78556039a00acc810085001600a800481df0c9421940ed84361042074cc9300b903960c5807081c737cc02540df9d7a016a06ecebb0099036e73d806481b3311c03240d7821200aa001c00300e9034606882970b9e0d843f740d18f6603443db817110aa0d8408b8d4881a32d3c06480d10f661ec41518779184a2d3c06481a30f620a8c3bc8d4901ae03640b4841f11e9035e06480d71a9103460648b4f0f620a8c068877881af27c406b40d993da035e02481e481a712fc01040d181c20ad413b40cf8086035c02d40b1808601d42ab80b0819b038408340259cd60092006c00d07ad032600682fc8187003408240bf801a0e72020c00d008102f600683ac816b0034163406f801a01ba01cc00d007102ce00680fa816300341c840ab801a071a052c00d1d01028e0068e54813f0034686409b801a348204cc00d1bb5025e0068cfe812300346a3408f801a336a046c00d1969022e00681dc810f003457d407d801a0b4a03cc00d05a901d600687a680e700343794071801a1fea034c00d0ccd0196006883c80c30034168405f801a1f5202ec00d1085016e006880a80af0034257404f801a2092026c00d1031012e00687be808f00343c64043801a20da01dc34b041207da019ca2f087a021c2e4400b801a002c42187e9168a2362016c00d18961f540bd87fa804f01240b2402386d600cc13d802d0b52084c0d2800d00660dac13d802d0b52084c484827504fa009c15482b5090a057c01181150012108c210847b11da23a2016c36b006609ec016821305c6011a016c00d06d60bb4177803304ea09f4013802d05ca0aa415a848502be33fc01180090846108423d88ed001a23a4027402d80660dac176827b02be00b403681a4805b00341b58275005a307a019c36b01b500be0068c06804f00cc0178aab004e003442182e50f520dac13d88390ab6065409c808b00760ee42a5403b801a0dac13a827d1292210a013c02f06d600cc013818280670dac034802f15563194045402f86d600bc6f48387008d00be006858910860dac13d8195066220e2016c3950cd100ae10b800b1979009e006827b034a121433440258156024a011c00d033d006e18d864a802f1f0c2e78364801f018c130845e801b00340078020801b003401688210036010c3938032801f003401688210016331c0ac400d804e00ec006802f001a177c012400d8046006c00b8043006615740068027001e0afc2f583fd0cbe234453f88228047006c01d80430066008c230848f033a00ac2388a4f004100ae0158043801e009c0068661007b0c94195863680770034013800f00ca00cc15f88d3033a04cc65c8159004b06044874023807a00940ac803b004500f60128159007600cc489802d0f0900ee00783f9004d00b6007803b004d009600d800d004e003c00580211b021d745ae4017801e003401382bf002e0094016800b0042197c21e88d10f3d00b600b85bf03020564016890e804b00340138025001d00ae4898032802f005c013800f0076003c013800d0f3e00962b3813080470034013800f057e0604015824b0cc200944688023069a) (ReplayFast.packedGroup 6 0xa005c0bf13c9001602d812b00ba003c1fe8011000a15cc0d7807100ca010c2c580450c2e03e40678075005600e4028800b003a129c129401d8086155403289fd043e06bc0878071008e05dc025805f008a0ee4182813d006a0634464863908be30f418f82ff18b2007201ac0991bd6069c0ff806d003a30f2005c1af00e2162c07c807502a60ee412f800b006a087c0d7824500c214d429e81d280a301140328617008600ac0288039809e02fc040803880a300ac0d7807100ca010c2c580f900ea15547558050805706bc03880650086162c07c8075011e029401583b900a33194172850b08f500ae0d7807100ca010c2c580f900ea023c052802b010e10c42aa805115a2023c052802b008e06bc038804518ca31bc04a83cf027a01ac21086590672016422f809309d2045a02cc063132a012a028c1af00e200ac0238177075500ae05e89ec80230194021858b0aee15e4095805d001e0ff40228617000a01cc2b9804d098600ac02d8555092201440088071003f10c41c2801e8023010c2aa8045009a10dc02480650b1622a4025805500be02944fe83bf08962aec00840558cba28b41b1807701da176a028c045009a011c02880470862011402684c302c201c2028c8a9071e012a01cca69009d00962538c951516101408f813f004900ae02680490155007603f811b0665003e00780050ae60144015801d02ae18f4034802e803b0014007805100560194021801d062a164c08882e6803b003c00e8065009a010c0aa802b1412012c02e803900be0d5c36740398c2201cc53885a115c20d4c0fb83af074900ae09e8005001e01440328207009a010c31e809f005610ec21c89e314e214142838611069e020c01c869303b60fda015c04900550146032863d013e013402481448077044410a800918de0bec069402f987618d40818c3c803b01d403280430c7a027c0078049000a007401589e3009a10ec03985050872141c05081550e2e13d4701402b8c22172200ec07500ca010c02f819b133a010c03a855d00b5003e00781568037296402f400f8086006c00780650ae600ac31c832511320ed422f801d008e2ea402d86f5009d007603280f1003900ae1c48064803b03fc1a4811280370194021801387120412007c06500e2003c095805d0c7a15cc009804b00d2310a009c12b00ba01c431e80690dfa2fac09e400f808629c44f1834701150016002804700aa01c40178075001e0ff400981d50279004e009801d0036055a009c02f001e0ff42e085bb00ca004c09e802b0982010c4f184f509f600ce088811280570154007801d0b8200bc2dd8013027a012c03880330056017200ec005008e0154017800f0b8216ec02680510096004c1fe8071003a017409e85c70ae600ea028c00f07fa01542b9812b00d2027402e402f8256003c02a805d005e00cc09e8239021e012a017c05d001e00142e38573005e012c11c80510279014e084805280a3012c026804700772604260808c805f00140de804d00ba003c1fe805500e217042e385bb0ae6063c103802f147204f2017c917035a1304447400f800a15cc007805f00de08dc025802f031e04ac02e801b122e0c6c0d68d73126e03040288e8e805f003c02f8237009601bc02a800500fa055c00d80238636097412d80c101f5003e01d800500aa01c402c800f00460174017801b00f22fc2011c0450b7618742638022801f0164022800f09f213f40028047009a06f405140238046236409e40a38086011426180750b8e16ec0328073014606640fb86d7014d028e2e080b080b3003c27a803b008a001402380a3009a0e3c025818f05520162051c095005e055a04acaab1bfa31ba007c03b000a01542b98095001e012c11c813d00460dac632827504f601e40dd81c10a8a32841da8451187d003e04a800500aa01c40438045008e274c26084c7001e00bc02e4095808a01540388005012a011a01dc005007502560e6804c8077011c02780bf0b8e010c52e805a805f04f411c800b8a86012a002c05500e216ec002804d005e0254051803b0046002a01dc03b06d638ac13a827b056a069410d820c8147129c4f8820b13da038420f804b0a1606cc11c827b027a084c01185a9187a0ed41294095805e0014026805502ae00cc01dc13d0472012c0a680b6806701a437e402f800a013402a80710b82019402f806f046e0904121804b003601742be857b00b601740398033009e02fc01784d702ba110411a4033817609844344005826a04ac019800500aa019401d8094813b1a6c093813c812b170412683fc807701741fe80710ae60ce41a080a3184a04f4070888704f60654034808d0c6a0c7461e8193080a15142a8899d008500ce09580050b8201942b9805d0066012c11c8237027a017c1b580e1184a09ec0ca80b0806700cc042806e80670c6c10e837d00be01d41ff81ad0a7a010c0598d56800b015403885c10b8e16ec2e2804f017e00ec02e809d009603541fe80450986112c223846508ce00cc04a83fb0152031c07a805f00de09041338269063600141be83d307aa273403a40d58076027402580550c7a017406a80bf00e217041d8813c81ab01a434d409d817e013c02a807100ca01cc4cb809d014f15e42bb80d4813b08f411d806500e608bc05f804f0b82029c022809c814f17042e385bb0986)) (q (ReplayFast.packedGroup 6 0xae12c8000803f000415582f8803302140004015917a0002007c001057a129c0f8400180d600040688034801b2a0402d400180d600ac000800d0026012c525400d800200ac00687bb01c6292a006c001001a0a743c48087024100360008019002900060158001001a007c009800f10c90036000800d018600ac03680c3003300ac432400d80020034094800f000500360008139005600c4006800f0f761ebc00c81b6801b0034015804c801b0004015886500750006000800d0069000e43088788003000401f83630d9d00060008003001500fe42a802b0745000601f8861005633d424e80db0002201a026c019023100d601580628007000c01a402580060092025c00301d101060018302807f000c6a7403d800602b201dc00301e500e60018d068063000c04d402b8006025a014c0030fad008e001805c8043000c3fe401f80061f0200dc0030f1d005e001881a8027000c41c40118006211a005c003101900260018826800f000c19a40058f52000e00b8003027201d4003801b0009001e0018139002e01d400f8007035e0012003c0030272012c00f804d013e0294047804500aa051a002c3fd000a002403240038016150c001800b00360ff4003805f00ca004400180650016004c1fe8acd007a008a005c01f001606bc01083fd0016001c015805e801700840328021009a002c02284370092012c003805f046e185c53c80428027007c18a8040801700840094009946a016a003c00300ca001c00d83fd003e0a9c00b8bf10015001e001801f0096001c02281af030a0134260843700520154099400780060ff40328031009e2b3400183fd00ca18440028207002e002400380908063000c1fe8a5b00c9006e001801f064a010200bc01b013e005c052401b803e000c018832500820ff40ec8a09027a010c2c7801a8063000c025801f0062011401f801700be019411b8617035e228c02640318006004e1fe804300b6000c009402b840e019400f837b0056041401c402b80062b3403240038042007c001876901de0114015811d115214ec6b9402b803e000c010865d005500a600f865d06c601ec2cb86528043000c014801f007e00840078119003e000c0148021001e06bc01f803100aa019a018c01f000600a4010800f035e330c01d40218006008400f81af1cb5008600f8003002e003401f85f0802f007c516865d06c6194c21185970b461324066822d193e00c444140038006225c2a18017000700842a18003004f0814013403d803e0af4044858302060232001c003004200760dc801c8043007401e810500060084028847d094e09fa010c105011a07840cb84a70041007672d801c807b04e401e85cf157900f627d861300b22ce2001c003005f06f400ec86102dd000e2a18003005e00f400e8149003d007601e801f003a00bc157810500a213cc02b40038006018201ec4fb0c2604e45c2402f805e2cf4034803c8047007c192869b00460e3417380c1020e2a3c0cb8053011900ee01d87ca80d3150c0178b3d00c100be017800d00c3021c0304067837a17c2023c08719e900f60de88808007325c001402f803e0c944d3402b807a007e0338047005e0194015804d008a130c03880730086162c02d8555003d019e015806f01ed00ee0248463102900ce154818f00ce297c69d402f885a00ac024881503ca2002004cc65022200bc019800906d231ea017c02f0c5e00ea023c069016a01bc0388065040e027c0218047147200bc09e406f90c200ac013402f987600bc084819680db24ec3d1402b805601ae02d800500ca010c2aa89a28057150c01580290b9e0344031c8611a7d00ae01587ef0056150c3d880d104ad00ae2a180d1016a01a437e8063068200aa031c7af04ae1f72010c1070042117c22c80b900ad0186477885d0be90146028845a804300845e48112805700ac05a4051828204ec22c404787120ff2015c13904d6011c02883150055014602881390c8a16dc323805986c22242028c26b020a18e409c84f50226065c083802a808f041431e813900d218dc177804709ea19142e280d71a1e03441a18ac70a1d011e319863703fa045408988951665007619c863d02720074015cd0f1b2d0076082808d04a20d64588838d003a015c22d816703f603fc089841b0041007608280090226041c0cb40118a7e04f2006c0591a0610a4028802b00b60074064804300c204f418a800d01ba0234015804b00e6004426080468027163c2aa80050ae100360158043003a18e4009800c808f12442c78555166e276c283804680c300ac0218bc700210166028802b003a03240218ac5008a00ac09e861b00a2007406481bf01ba10dc01f80111c8e012a028c02b00ba016c0218a810019011e55d85490a8e0684138402b80a200ac02380971d7e33d2023c011050a007400680290f861eec00987c3011a011a015c02b01b901462af80de808f14fc3d740398c2214fc3208163027900762b9801101920074014828500720044014828500ba032401f81248073065c1948040803b00e402d80390022012c1418429019209f40068207003a01745408042803b184421880471a06065c0be86430b0615cc00e821f0b5d00e62b98011050a037c2af8431030e16aa01ac09706c100ae51f80de803b0ce41a6839b062604f2008c0df0202017a007c2450536) (q (ReplayFast.packedGroup 4 0x1f2414587ee801f003c0028003092e2a5c14587c8800f00040dc8007006600664308eca802b2184668400f800a34440014005802a000c002804f0b96021c09740058002005400380450006003c00288cb0032031c00e400f8006005400780590b960d82007c00f002a001c00c812c801f000400a8007008a000c13e81f1001e00ac02c80cb051e1e7c27b80ea803b048c0044015800600540178049003a00d40de8a4a805f000400a80030372014200ac001000e000c13e88cb005e0054345402f8002001c46580e110c22154020816e800f000c01c802f000e081401b804b02dd00de0018039005e00ec42d40078002000c01c802f10b6031413e80bb064217cc0fc8007028600dc01f402f803a00bc00080030072007445e802c808306e4000403980a6015402081bd040a00e202ac04100a6000c02a8057147e01663cd828f0f91015e72e879c80ab0104029812d01ce0002020c0530082081404380388083003c02a804100250156029800f10aa04c2029c003003a014c028c0510b9621840234053803a2184043801502dd007600e8000800b0014147802880a300a4148801a809f0014152801a809b00841458028809730cc24180e505421e7201fce2b021900ee000800301ce031201ac78905221f42001c0030026154c018ca470015) (ReplayFast.packedGroup 3 0x30002019400680428007008c000c8610002001400d800300420a8c0028030800700140018007000200f2002c5cb008e00064308001001e0024002802b009a17d4246800a8003003c008800500560134000816c8023003c01580450026003c002801100520134010815b10c9003e00c800f1cb60052007c003015e003c4344001804a0002007c2610001001e5048000800b0004001830f06fa38fc01340038002000c0028007018a00b400785cb1b820bbc56b80d8801f001c002800300420a8c00d400780060014003801f10b5001e00081b9000e005c51f800a800f000400281b90006001c007816f0abe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462139 : (runProg 6 (evenMask 217) (s2462139,get4 s2462139 0) p2462139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h48 h56 h64 h100 h105 h112 h113 h114 h120 h122 h123 h125 h173
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2462139 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4102 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1110,(R u70 Z1941 70),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u1 Z370 1),Z1377,Z2225,Z3373⟩,⟨Z557,Z1491,(R u48 Z2388 48),Z3943⟩,⟨(R Z789 u112 112),(R (R Z1612 u64 64) u160 160),(R u56 Z2768 56),(R Z4020 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4126 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1168,(R u71 Z2003 71),(R (R Z3180 u64 64) u190 190)⟩,⟨Z434,Z1393,(R u48 Z2242 48),Z3469⟩,⟨Z613,Z1518,(R u48 Z2436 48),Z3959⟩,⟨Z916,Z1637,Z2823,Z4039⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4161 u117 117),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1231 57),(R u57 Z2080 57),(R (R Z3232 u64 64) u191 191)⟩,⟨Z469,Z1415,Z2329,Z3901⟩,⟨(R u70 Z670 70),Z1538,(R u114 Z2580 114),Z3981⟩,⟨Z986,Z1751,(R u57 Z2922 57),Z4061⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1320 u89 89) u122 122),Z2170,Z3303⟩,⟨Z510,Z1457,Z2362,Z3918⟩,⟨(R u71 Z726 71),Z1566,(R u56 Z2665 56),Z3998⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),(R Z1825 u164 164),(R u57 Z3011 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4108 u100 100) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1130 7),(R u70 Z1951 70),(R u57 Z3106 57)⟩,⟨(R u1 Z383 1),Z1381,(R u48 Z2229 48),Z3382⟩,⟨Z566,Z1496,Z2394,Z3947⟩,⟨Z856,Z1616,Z2806,(R Z4026 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4131,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u56 Z1181 56),(R u56 (R u48 Z2019 48) 56),(R (R Z3184 u64 64) u190 190)⟩,⟨Z443,Z1403,Z2259,Z3613⟩,⟨Z625,Z1523,(R (R u48 Z2457 48) u176 176),(R Z3967 u115 115)⟩,⟨Z951,Z1693,(R u56 Z2865 56),Z4046⟩⟩,⟨⟨(R u70 Z275 70),(R Z1291 u154 154),(R Z2139 u170 170),(R (R Z3236 u64 64) u191 191)⟩,⟨Z478,Z1419,(R u48 Z2333 48),Z3905⟩,⟨(R u70 Z677 70),Z1543,(R (R Z2616 u49 49) u179 179),Z3985⟩,⟨Z998,Z1760,(R (R u57 (R Z2929 u49 49) 57) u185 185),(R Z4065 u100 100)⟩⟩,⟨⟨(R u71 Z311 71),Z1336,(R Z2194 u171 171),(R (R Z3316 u112 112) u120 120)⟩,⟨Z521,(R Z1478 u125 125),Z2374,Z3922⟩,⟨(R u71 Z732 71),Z1571,(R (R (R Z2698 u100 100) u115 115) u120 120),(R Z4006 u117 117)⟩,⟨(R u6 Z1069 6),Z1869,(R u57 Z3015 57),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4113,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1146 71),(R u7 Z1968 7),(R u57 Z3116 57)⟩,⟨(R u65 Z405 65),Z1385,(R u48 Z2234 48),Z3390⟩,⟨Z577,Z1509,Z2421,Z3951⟩,⟨(R u114 Z889 114),Z1622,(R u56 Z2812 56),Z4031⟩⟩,⟨⟨⟨Z163,Z4138,Z163,Z163⟩,(R Z1212 u120 120),(R u56 (R u48 Z2028 48) 56),Z3204⟩,⟨Z453,Z1407,(R (R Z2275 u100 100) u112 112),Z3663⟩,⟨Z633,Z1529,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3973⟩,⟨Z966,(R Z1716 u50 50),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4050⟩⟩,⟨⟨(R u70 Z279 70),(R Z1295 u154 154),Z2154,(R (R Z3258 u123 123) u125 125)⟩,⟨Z493,Z1424,(R u48 Z2341 48),Z3909⟩,⟨(R u7 Z703 7),Z1550,Z2647,Z3990⟩,⟨Z1002,(R (R (R Z1796 u97 97) u100 100) u115 115),(R u57 Z2952 57),(R Z4071 u115 115)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1347 u155 155),Z2205,Z3320⟩,⟨Z527,Z1482,(R Z2379 u112 112),(R Z3930 u117 117)⟩,⟨Z751,Z1578,(R (R Z2726 u49 49) u181 181),Z4012⟩,⟨(R u70 Z1093 70),(R (R (R Z1904 u69 69) u97 97) u117 117),(R (R Z3075 u64 64) u188 188),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4120,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1153 71),(R u71 Z1997 71),(R u57 Z3123 57)⟩,⟨Z425,Z1389,Z2238,Z3424⟩,⟨Z590,Z1513,Z2427,(R Z3955 u100 100)⟩,⟨Z905,Z1631,Z2817,Z4035⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4156 u115 115),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1223 57),(R u57 Z2072 57),(R (R Z3209 u122 122) u125 125)⟩,⟨Z460,Z1411,(R (R Z2323 u105 105) u125 125),Z3866⟩,⟨(R u70 Z661 70),Z1534,(R u114 (R u113 Z2573 113) 114),Z3977⟩,⟨(R Z977 u148 148),Z1746,(R u57 Z2917 57),Z4054⟩⟩,⟨⟨(R u7 Z287 7),Z1312,(R (R Z2164 u105 105) u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨Z503,(R Z1450 u157 157),Z2346,Z3914⟩,⟨(R u71 Z717 71),Z1562,Z2655,Z3994⟩,⟨Z1019,(R Z1820 u164 164),(R u57 Z3001 57),Z4076⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1373 u123 123),(R Z2221 u123 123),Z3351⟩,⟨(R Z551 u140 140),Z1486,(R u48 Z2384 48),Z3936⟩,⟨Z760,Z1585,(R u56 Z2757 56),Z4016⟩,⟨(R u70 Z1100 70),(R u6 Z1921 6),Z3095,(R Z4097 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4103 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u7 Z1116 7),(R u70 Z1946 70),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u1 Z373 1),Z1378,Z2226,Z3375⟩,⟨Z560,Z1492,(R u48 Z2389 48),Z3944⟩,⟨(R u1 Z795 1),(R (R Z1613 u64 64) u160 160),(R u114 Z2796 114),Z4021⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4127 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u56 Z1170 56),(R u71 Z2004 71),(R (R Z3181 u64 64) u190 190)⟩,⟨Z437,Z1394,Z2243,Z3470⟩,⟨Z616,Z1519,(R u48 Z2437 48),Z3960⟩,⟨Z929,Z1638,(R (R (R Z2855 u115 115) u117 117) u120 120),(R Z4042 u115 115)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4165,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1232 57),Z2117,(R (R Z3233 u64 64) u191 191)⟩,⟨Z472,Z1416,(R u48 Z2330 48),Z3902⟩,⟨(R u70 Z673 70),Z1539,(R u114 Z2586 114),Z3982⟩,⟨Z987,Z1752,(R u57 Z2924 57),Z4062⟩⟩,⟨⟨(R u71 Z308 71),(R Z1321 u122 122),Z2179,(R Z3313 u112 112)⟩,⟨Z513,Z1462,Z2363,Z3919⟩,⟨(R u71 Z727 71),Z1567,(R u56 Z2666 56),(R Z4003 u115 115)⟩,⟨(R (R (R Z1056 u69 69) u81 81) u117 117),Z1852,(R u57 Z3012 57),Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z4110 u100 100),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u71 Z1139 71),Z1952,(R u57 Z3110 57)⟩,⟨(R Z391 u137 137),Z1382,(R u48 Z2230 48),Z3384⟩,⟨Z568,Z1499,Z2401,Z3948⟩,⟨Z882,Z1617,(R u56 Z2807 56),(R Z4027 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4134 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1191,(R u48 Z2022 48),Z3198⟩,⟨Z448,Z1404,Z2265,Z3635⟩,⟨(R Z627 u69 69),Z1525,(R (R (R u48 Z2458 48) u64 64) u176 176),(R Z3968 u115 115)⟩,⟨Z954,Z1695,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4047⟩⟩,⟨⟨(R u70 Z276 70),(R Z1292 u154 154),(R Z2140 u170 170),(R Z3237 u191 191)⟩,⟨Z480,Z1420,Z2335,Z3906⟩,⟨(R u70 Z679 70),Z1544,(R (R Z2618 u49 49) u179 179),Z3986⟩,⟨Z999,Z1763,(R u57 Z2947 57),Z4066⟩⟩,⟨⟨(R u71 Z312 71),(R Z1344 u155 155),(R Z2195 u171 171),Z3317⟩,⟨Z522,(R (R Z1479 u89 89) u125 125),(R Z2376 u112 112),(R Z3927 u115 115)⟩,⟨Z739,Z1573,Z2716,Z4009⟩,⟨(R u70 Z1086 70),(R Z1874 u5 5),Z3052,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4114,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1148 71),(R u7 Z1977 7),(R u57 Z3117 57)⟩,⟨(R (R Z417 u89 89) u105 105),Z1386,(R u48 Z2235 48),Z3413⟩,⟨Z578,Z1510,Z2422,Z3952⟩,⟨(R Z892 u81 81),Z1623,(R u56 Z2813 56),Z4032⟩⟩,⟨⟨⟨Z164,Z4139,Z164,Z164⟩,(R Z1213 u120 120),(R (R (R Z2062 u100 100) u112 112) u120 120),(R (R Z3205 u122 122) u125 125)⟩,⟨Z454,Z1408,Z2276,Z3670⟩,⟨(R u6 Z644 6),Z1530,(R u114 (R u113 Z2568 113) 114),Z3974⟩,⟨Z967,(R Z1718 u50 50),(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z4051 u100 100)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1306,Z2156,(R (R Z3259 u123 123) u125 125)⟩,⟨Z495,Z1426,(R u48 Z2342 48),Z3910⟩,⟨(R u7 Z704 7),Z1552,(R u56 Z2652 56),(R Z3991 u100 100)⟩,⟨Z1003,Z1802,(R u57 Z2953 57),(R Z4072 u117 117)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1370 u89 89) u123 123),(R (R Z2217 u105 105) u123 123),Z3321⟩,⟨Z532,Z1483,(R Z2381 u112 112),Z3933⟩,⟨(R u48 Z752 48),Z1579,Z2753,Z4013⟩,⟨(R u70 Z1095 70),Z1905,(R Z3076 u188 188),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4121,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1155 71),(R u71 Z1999 71),(R u57 Z3124 57)⟩,⟨Z427,Z1390,Z2239,Z3425⟩,⟨Z596,Z1514,(R Z2430 u112 112),(R Z3956 u100 100)⟩,⟨Z907,Z1634,Z2819,(R Z4036 u100 100)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4157 u115 115),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1225 57),(R u57 Z2074 57),(R Z3210 u122 122)⟩,⟨Z463,Z1412,(R (R Z2325 u105 105) u125 125),Z3868⟩,⟨(R u70 Z664 70),Z1535,(R u114 (R u113 Z2574 113) 114),Z3978⟩,⟨Z979,Z1747,(R u57 Z2918 57),(R Z4057 u115 115)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1317 u89 89) u122 122),(R (R Z2166 u105 105) u122 122),Z3291⟩,⟨Z504,(R Z1451 u157 157),Z2348,(R Z3915 u100 100)⟩,⟨(R u71 Z720 71),Z1563,Z2656,Z3995⟩,⟨Z1022,(R Z1821 u164 164),(R u57 Z3002 57),Z4077⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z1374 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),Z3353⟩,⟨(R Z552 u140 140),Z1487,(R u48 Z2385 48),Z3937⟩,⟨Z771,Z1587,Z2761,Z4017⟩,⟨(R u70 Z1102 70),(R u6 Z1924 6),Z3096,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4104 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1126 7),(R u70 Z1949 70),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u1 Z377 1),Z1379,Z2227,Z3376⟩,⟨Z562,Z1493,(R u48 Z2390 48),Z3945⟩,⟨Z845,Z1614,(R u114 Z2797 114),Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4129,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u56 Z1172 56),Z2005,(R (R Z3182 u64 64) u190 190)⟩,⟨Z440,Z1395,Z2252,Z3472⟩,⟨Z618,Z1520,(R u48 Z2439 48),Z3961⟩,⟨(R (R Z947 u81 81) u115 115),Z1639,(R (R Z2856 u117 117) u120 120),(R Z4043 u117 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4166,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1269,Z2126,(R (R Z3234 u64 64) u191 191)⟩,⟨Z473,Z1417,(R u48 Z2331 48),Z3903⟩,⟨(R u70 Z674 70),Z1540,(R (R u114 Z2593 114) u122 122),Z3983⟩,⟨Z990,Z1754,(R u57 Z2925 57),Z4063⟩⟩,⟨⟨(R u71 Z309 71),Z1322,(R Z2191 u171 171),(R (R Z3314 u112 112) u120 120)⟩,⟨Z516,(R (R Z1476 u89 89) u125 125),Z2365,Z3920⟩,⟨(R u71 Z729 71),Z1569,Z2667,(R Z4004 u115 115)⟩,⟨Z1057,Z1860,(R u57 Z3013 57),(R Z4084 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4111 u100 100),Z35,Z35⟩,(R u71 Z1142 71),Z1958,(R u57 Z3111 57)⟩,⟨(R u65 Z396 65),Z1383,Z2231,Z3385⟩,⟨Z574,Z1500,Z2419,Z3949⟩,⟨(R u114 Z884 114),Z1620,(R u56 Z2808 56),Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4135 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1194,(R u56 Z2023 56),Z3199⟩,⟨Z450,Z1405,(R (R Z2271 u100 100) u112 112),Z3641⟩,⟨(R Z628 u69 69),Z1526,(R (R (R u48 Z2459 48) u64 64) u176 176),(R Z3969 u117 117)⟩,⟨Z958,Z1698,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4048⟩⟩,⟨⟨(R u70 Z277 70),(R Z1293 u154 154),(R Z2141 u170 170),Z3246⟩,⟨Z484,Z1421,Z2339,Z3907⟩,⟨(R u7 Z691 7),Z1547,(R Z2619 u179 179),Z3988⟩,⟨Z1000,Z1772,(R u57 Z2949 57),Z4067⟩⟩,⟨⟨(R u71 Z313 71),(R Z1345 u155 155),(R Z2196 u171 171),Z3318⟩,⟨Z525,(R (R Z1480 u89 89) u125 125),(R Z2377 u112 112),(R Z3928 u115 115)⟩,⟨(R u48 Z746 48),Z1575,(R (R Z2721 u49 49) u181 181),Z4010⟩,⟨(R u70 Z1089 70),Z1880,(R (R Z3073 u64 64) u188 188),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4117 u115 115),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1150 71),(R u7 Z1978 7),(R u57 Z3118 57)⟩,⟨Z421,Z1387,(R u48 Z2236 48),Z3417⟩,⟨Z579,Z1511,Z2424,Z3953⟩,⟨Z898,Z1626,(R u56 Z2814 56),Z4033⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4153 u115 115) u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1214 u120 120),(R u57 Z2067 57),(R (R Z3206 u122 122) u125 125)⟩,⟨Z457,Z1409,Z2278,Z3823⟩,⟨(R u6 Z648 6),Z1531,(R u114 (R u113 Z2570 113) 114),Z3975⟩,⟨(R Z975 u148 148),(R u114 Z1736 114),(R u57 Z2914 57),Z4052⟩⟩,⟨⟨(R u7 Z285 7),Z1307,Z2158,(R (R Z3260 u123 123) u125 125)⟩,⟨Z496,Z1427,(R u48 Z2343 48),Z3912⟩,⟨(R u7 Z706 7),Z1553,(R u56 Z2653 56),(R Z3992 u100 100)⟩,⟨Z1004,Z1803,(R u57 Z2956 57),Z4074⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1371 u89 89) u123 123),(R (R Z2219 u105 105) u123 123),Z3327⟩,⟨Z534,Z1484,Z2382,Z3934⟩,⟨(R u48 Z755 48),Z1581,(R u56 Z2755 56),Z4014⟩,⟨(R u70 Z1097 70),(R u6 Z1914 6),(R (R Z3077 u64 64) u188 188),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4122,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1156 71),(R u71 Z2000 71),Z3158⟩,⟨Z431,Z1391,(R u48 Z2240 48),Z3427⟩,⟨Z599,Z1516,(R Z2432 u112 112),Z3957⟩,⟨Z911,Z1635,Z2820,Z4037⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4159 u117 117),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1226 57),(R u57 Z2076 57),Z3211⟩,⟨Z466,Z1413,(R (R Z2327 u105 105) u125 125),Z3897⟩,⟨(R u70 Z667 70),Z1536,(R u114 (R u113 Z2577 113) 114),Z3979⟩,⟨Z980,Z1748,(R u57 Z2919 57),(R Z4058 u117 117)⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1318 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),Z3294⟩,⟨Z506,(R Z1453 u157 157),Z2360,(R Z3916 u100 100)⟩,⟨(R u71 Z721 71),Z1564,Z2657,Z3996⟩,⟨(R Z1027 u5 5),(R Z1823 u164 164),(R u57 Z3003 57),(R Z4078 u100 100)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1375,Z2223,Z3359⟩,⟨(R Z553 u140 140),Z1488,(R u48 Z2386 48),Z3938⟩,⟨Z777,(R (R Z1609 u64 64) u160 160),Z2762,Z4018⟩,⟨(R u70 Z1103 70),(R u70 Z1938 70),Z3097,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4107 u100 100) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1129 7),(R u70 Z1950 70),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u1 Z382 1),Z1380,(R u48 Z2228 48),Z3380⟩,⟨Z563,Z1494,(R u48 Z2392 48),Z3946⟩,⟨Z847,Z1615,(R (R Z2803 u117 117) u120 120),Z4023⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4130,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u56 Z1178 56),(R u48 Z2016 48),(R Z3183 u190 190)⟩,⟨Z442,Z1402,Z2253,Z3517⟩,⟨Z622,Z1522,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3962⟩,⟨(R (R Z950 u81 81) u115 115),(R u1 Z1644 1),(R u56 Z2860 56),Z4045⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4167,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1290 u154 154),(R Z2138 u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨Z474,Z1418,(R u48 Z2332 48),Z3904⟩,⟨(R u70 Z676 70),Z1541,(R (R Z2615 u49 49) u179 179),Z3984⟩,⟨Z995,Z1758,(R u57 Z2928 57),Z4064⟩⟩,⟨⟨(R u71 Z310 71),Z1325,(R Z2193 u171 171),(R (R Z3315 u112 112) u120 120)⟩,⟨Z519,(R (R Z1477 u89 89) u125 125),Z2372,Z3921⟩,⟨(R u71 Z730 71),Z1570,(R u114 Z2688 114),(R Z4005 u117 117)⟩,⟨(R u6 Z1065 6),Z1866,(R u57 Z3014 57),(R Z4085 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4112 u100 100),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1144 71),(R u7 Z1967 7),(R u57 Z3112 57)⟩,⟨(R u65 Z399 65),Z1384,Z2232,Z3386⟩,⟨Z575,Z1508,Z2420,Z3950⟩,⟨(R u114 Z886 114),Z1621,(R u56 Z2811 56),Z4030⟩⟩,⟨⟨⟨Z161,Z4137,Z161,Z161⟩,Z1200,(R u56 (R u48 Z2025 48) 56),Z3200⟩,⟨Z451,Z1406,(R (R Z2274 u100 100) u112 112),Z3651⟩,⟨(R Z630 u69 69),Z1528,(R (R (R u48 Z2460 48) u64 64) u176 176),(R Z3970 u117 117)⟩,⟨Z965,Z1704,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4049⟩⟩,⟨⟨(R u70 Z278 70),(R Z1294 u154 154),(R Z2143 u170 170),Z3247⟩,⟨Z490,Z1422,(R u48 Z2340 48),Z3908⟩,⟨(R u7 Z695 7),Z1549,(R (R Z2620 u49 49) u179 179),Z3989⟩,⟨Z1001,(R (R (R Z1795 u97 97) u100 100) u115 115),(R u57 Z2950 57),Z4068⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1346 u155 155),Z2203,Z3319⟩,⟨Z526,Z1481,(R Z2378 u112 112),(R Z3929 u117 117)⟩,⟨(R u48 Z749 48),Z1576,(R (R Z2722 u49 49) u181 181),Z4011⟩,⟨(R u70 Z1091 70),(R (R (R Z1901 u69 69) u97 97) u117 117),(R (R Z3074 u64 64) u188 188),(R Z4090 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4118 u117 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1152 71),(R u71 Z1993 71),(R u57 Z3122 57)⟩,⟨Z424,Z1388,Z2237,Z3422⟩,⟨Z580,Z1512,Z2425,Z3954⟩,⟨Z902,Z1628,(R u56 Z2815 56),Z4034⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4155 u115 115),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u57 Z1220 57),(R u57 Z2070 57),(R (R Z3207 u122 122) u125 125)⟩,⟨Z459,Z1410,Z2306,Z3854⟩,⟨(R u6 Z653 6),Z1533,(R u114 (R u113 Z2571 113) 114),Z3976⟩,⟨(R Z976 u148 148),(R (R Z1741 u97 97) u100 100),(R u57 Z2915 57),Z4053⟩⟩,⟨⟨(R u7 Z286 7),Z1309,Z2161,(R Z3262 u123 123)⟩,⟨Z500,Z1428,(R u48 Z2345 48),Z3913⟩,⟨(R u71 Z714 71),Z1561,(R u56 Z2654 56),Z3993⟩,⟨Z1013,Z1804,(R u57 Z3000 57),Z4075⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1372 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),Z3328⟩,⟨(R Z550 u140 140),Z1485,(R u48 Z2383 48),Z3935⟩,⟨(R u48 Z758 48),Z1584,(R u56 Z2756 56),Z4015⟩,⟨(R u70 Z1099 70),(R u6 Z1915 6),(R (R Z3078 u64 64) u188 188),(R Z4096 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4123,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1163,(R u71 Z2002 71),(R (R Z3179 u64 64) u190 190)⟩,⟨Z433,Z1392,(R u48 Z2241 48),Z3446⟩,⟨(R Z602 u5 5),Z1517,(R Z2433 u112 112),Z3958⟩,⟨Z913,Z1636,Z2821,Z4038⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4160 u117 117),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1229 57),(R u57 Z2078 57),Z3231⟩,⟨Z468,Z1414,(R (R Z2328 u105 105) u125 125),Z3898⟩,⟨(R u70 Z668 70),Z1537,(R u114 Z2579 114),Z3980⟩,⟨Z984,Z1749,(R u57 Z2921 57),Z4060⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1319 u89 89) u122 122),(R (R Z2168 u105 105) u122 122),Z3297⟩,⟨Z507,(R Z1454 u157 157),Z2361,Z3917⟩,⟨(R u71 Z723 71),Z1565,(R u56 Z2664 56),Z3997⟩,⟨Z1032,(R Z1824 u164 164),(R u57 Z3010 57),Z4079⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1376,(R u48 Z2224 48),Z3372⟩,⟨Z556,Z1490,(R u48 Z2387 48),Z3942⟩,⟨(R Z787 u112 112),(R (R Z1610 u64 64) u160 160),(R u56 Z2767 56),Z4019⟩,⟨Z1105,(R u70 Z1940 70),Z3098,Z4101⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462139 ok2462139)
