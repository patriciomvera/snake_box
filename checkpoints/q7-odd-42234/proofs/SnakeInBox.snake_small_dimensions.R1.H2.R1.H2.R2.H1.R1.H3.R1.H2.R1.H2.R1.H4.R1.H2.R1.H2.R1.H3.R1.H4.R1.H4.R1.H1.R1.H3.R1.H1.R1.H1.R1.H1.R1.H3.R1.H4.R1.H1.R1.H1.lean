import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2458733 : Store4 := (node (node (node (node (node (lf 286739) (lf 11363446580124630417428) (lf 136903761928345) (lf 3162383)) (node (lf 118208171548823) (lf 139100906021045) (lf 1585320401457348640) (lf 3318163)) (node (lf 14966579351) (lf 1035941177416278210) (lf 15638257865) (lf 128654940913716)) (node (lf 15637815461) (lf 14027448521) (lf 15906513073) (lf 138554169589866))) (node (node (lf 13691617436) (lf 11437260579666835947542) (lf 68725718605909) (lf 3227941)) (node (lf 7969822190145161576584) (lf 105015844126878) (lf 6913024035) (lf 3342701)) (node (lf 2617548835) (lf 58829979639883) (lf 61030076801099) (lf 123157785346106)) (node (lf 129204361715875) (lf 51132995625029) (lf 140754200363224) (lf 129204361715875))) (node (node (lf 1220629) (lf 1405189058262908952) (lf 123709890928845) (lf 3359035)) (node (lf 4093878299) (lf 11953940561512800755778) (lf 129757943210148) (lf 3506553)) (node (lf 12148056227) (lf 7315497029) (lf 16980484331) (lf 125357748158536)) (node (lf 15906349229) (lf 52232641470487) (lf 16980484285) (lf 15906349229))) (node (node (lf 117110136316053) (lf 11584834534455804051482) (lf 6376087639) (lf 3342673)) (node (lf 2214846491) (lf 56630151028807) (lf 127558852591782) (lf 119856968712216)) (node (lf 12282355879) (lf 7449862223) (lf 7449927727) (lf 136353804124246)) (node (lf 3691421747) (lf 119311441764505) (lf 3227907) (lf 3691421747)))) (node (node (node (lf 1335443) (lf 103366442524836) (lf 51133398278171) (lf 3293455)) (node (lf 118209782210711) (lf 1135011022429847708) (lf 9445746397716005191888) (lf 3440993)) (node (lf 53328528793625) (lf 12101532530700077023300) (lf 136904835899593) (lf 1490998)) (node (lf 1044936280432230564) (lf 15101206729) (lf 1153052362329948336) (lf 1044936280432230564))) (node (node (lf 1695903) (lf 105015777091735) (lf 68725987057749) (lf 3309867)) (node (lf 50031738707987) (lf 13356277955) (lf 57731139264549) (lf 3359091)) (node (lf 2886000675) (lf 113813212455107) (lf 13355938164155175485482) (lf 1638472)) (node (lf 4094009387) (lf 1531274456545771588) (lf 2072811) (lf 4094009387))) (node (node (lf 46731190542357) (lf 12416639129) (lf 139103322218653) (lf 3277119)) (node (lf 6241394717) (lf 125908377182403) (lf 1892455) (lf 3391869)) (node (lf 12148121765) (lf 15906513101) (lf 15906676941) (lf 117661971955796)) (node (lf 4228243495) (lf 1540278906820018198) (lf 901214) (lf 4228243495))) (node (node (lf 47830433718291) (lf 855787295844155546) (lf 6376054815) (lf 3473749)) (node (lf 4228112411) (lf 12027736546106405347394) (lf 57731273498697) (lf 136349643374616)) (node (lf 127005338427555) (lf 13893198023) (lf 16040943791) (lf 125359358771296)) (node (lf 3959873587) (lf 136903762043081) (lf 3449251) (lf 3959873587)))) (node (node (node (lf 17716936713) (lf 846777897163456660) (lf 12765570287405265141786) (lf 3277077)) (node (lf 1253401) (lf 4228341791) (lf 9445746397715736690848) (lf 3424613)) (node (lf 123705863954589) (lf 128106595147973) (lf 2040041) (lf 125356540198966)) (node (lf 1044936280432214152) (lf 5704933443) (lf 811059) (lf 1044936280432214152))) (node (node (lf 1812111379) (lf 101167352037526) (lf 68725718556701) (lf 3506485)) (node (lf 120407194837147) (lf 1613893) (lf 59930430971973) (lf 3506547)) (node (lf 11476983971) (lf 1053962173398221003) (lf 59930565189709) (lf 1835104)) (node (lf 7315365933) (lf 1531274456545656852) (lf 1925307) (lf 7315365933))) (node (node (lf 10182981046451145187346) (lf 16711622837) (lf 1826911) (lf 3342661)) (node (lf 10537361557) (lf 125908377247941) (lf 13208364209916567371814) (lf 3506557)) (node (lf 1026919682631049378) (lf 8707854109071898132676) (lf 139104127590605) (lf 128657088397396)) (node (lf 12819243183) (lf 122609976533143) (lf 17249050873) (lf 12819243183))) (node (node (lf 47832446984211) (lf 68723570860085) (lf 123710025162959) (lf 3424599)) (node (lf 6375858207) (lf 118211393167559) (lf 136904835916005) (lf 1474612)) (node (lf 11879637157) (lf 16040845519) (lf 1076488969238724782) (lf 126459138850916)) (node (lf 3959840787) (lf 136904298930389) (lf 3383707) (lf 3959840787)))) (node (node (node (lf 147339658756124) (lf 34638441930775) (lf 53332555817045) (lf 3195163)) (node (lf 119307817394327) (lf 105015911309487) (lf 6778806339) (lf 3457383)) (node (lf 123156108132508) (lf 8560262138234951729288) (lf 61030211084387) (lf 1523770)) (node (lf 10994520702001000833058) (lf 5839151123) (lf 206716307046456) (lf 10994520702001000833058))) (node (node (lf 5570256915) (lf 31339772813337) (lf 123709890977997) (lf 3424567)) (node (lf 837756402579759250) (lf 55530505183301) (lf 13134550210374361710628) (lf 3408249)) (node (lf 55528894341157) (lf 7315497035) (lf 68726792429645) (lf 2031736)) (node (lf 11879686309) (lf 118761551593620) (lf 208915598770268) (lf 11879686309))) (node (node (lf 117108525670547) (lf 1531963) (lf 6510338135) (lf 3162443)) (node (lf 12684861589) (lf 1630279) (lf 131407277777095) (lf 1245208)) (node (lf 1324087980348203042) (lf 6375989323) (lf 7449960551) (lf 123159664394326)) (node (lf 16040452263) (lf 122060220711062) (lf 3162371) (lf 16040452263))) (node (node (lf 87421443301523) (lf 68723570810909) (lf 1008928926440472734) (lf 3391835)) (node (lf 14966595743) (lf 127007486173379) (lf 15638257865) (lf 119858847760436)) (node (lf 12416589991) (lf 53331750395977) (lf 17248936113) (lf 128658296356966)) (node (lf 29140480991253) (lf 136903762026649) (lf 3244301) (lf 29140480991253))))) (node (node (node (node (lf 548883) (lf 11363464594523139899412) (lf 9150593986187843141784) (lf 3211535)) (node (lf 118209782161559) (lf 139100905971885) (lf 1585320401457250336) (lf 3342687)) (node (lf 14966841503) (lf 1035945575865442498) (lf 16712016101) (lf 136351522422836)) (node (lf 15637717129) (lf 15101206735) (lf 1153052362330144976) (lf 138555109113976))) (node (node (lf 385055) (lf 11437233557518980268054) (lf 51133398294557) (lf 3227943)) (node (lf 7969822190145161560200) (lf 5033746499) (lf 7181459523) (lf 3285391)) (node (lf 2885984291) (lf 58829979607107) (lf 13355938164705535475786) (lf 125356808634426)) (node (lf 837765199746654370) (lf 51132995624981) (lf 140754200363192) (lf 837765199746654370))) (node (node (lf 29138736029715) (lf 12416639157) (lf 139103322218709) (lf 3391803)) (node (lf 6241361947) (lf 117111478853827) (lf 127558718357668) (lf 3187075)) (node (lf 15369281699) (lf 7315628109) (lf 15906726093) (lf 126457259802696)) (node (lf 3154468903) (lf 47834326425623) (lf 16980353213) (lf 3154468903))) (node (node (lf 117110136348821) (lf 11584834534455803985946) (lf 6376087631) (lf 3375445)) (node (lf 2214846487) (lf 56630687899719) (lf 130857387475110) (lf 123155503644696)) (node (lf 15503581351) (lf 14027448519) (lf 13503516619794991923246) (lf 138552827412566)) (node (lf 3959857203) (lf 123709622509769) (lf 3260675) (lf 3959857203)))) (node (node (node (lf 1597587) (lf 103366442524820) (lf 12765570287955625001034) (lf 3326223)) (node (lf 819742003801809042) (lf 1564735) (lf 8302034753247350751392) (lf 3490145)) (node (lf 53328528777241) (lf 12101532526851584983048) (lf 16712016101) (lf 109963377180726)) (node (lf 1044931881714614408) (lf 1008921229322191048) (lf 1153052362061512880) (lf 1044931881714614408))) (node (node (lf 1695919) (lf 105015642742935) (lf 68725987057741) (lf 3375413)) (node (lf 10404224882845128286226) (lf 13624713411) (lf 59930162520133) (lf 3391859)) (node (lf 3422904355) (lf 120410416455883) (lf 1071986469458493610) (lf 1736788)) (node (lf 7315234859) (lf 1531274456545771540) (lf 2072795) (lf 7315234859))) (node (node (lf 46732801155093) (lf 16711622839) (lf 139103053717709) (lf 3350935)) (node (lf 4093878293) (lf 117111747322053) (lf 61029808365607) (lf 3416479)) (node (lf 15369347237) (lf 14832738501) (lf 15906676909) (lf 119860995244116)) (node (lf 7449468967) (lf 1540282755446259734) (lf 901182) (lf 7449468967))) (node (node (lf 30238650343447) (lf 1548349) (lf 105784551419033653416149022) (lf 3490133)) (node (lf 6375596059) (lf 113812943986883) (lf 66527500755017) (lf 138548666662936)) (node (lf 127005875298467) (lf 16040714443) (lf 16040911055) (lf 126458870415456)) (node (lf 3691405347) (lf 119311441666201) (lf 3482023) (lf 3691405347)))) (node (node (node (lf 13490135177) (lf 1499191) (lf 14967087323) (lf 3227927)) (node (lf 18143619768341) (lf 4228309039) (lf 9445746396616225063072) (lf 3457381)) (node (lf 123705863954585) (lf 119311039013061) (lf 1908937) (lf 128655075131446)) (node (lf 58827831877675) (lf 5704933395) (lf 679987) (lf 58827831877675))) (node (node (lf 3422724115) (lf 855785096552431766) (lf 105180088500219139439820828) (lf 3522869)) (node (lf 102814874558611) (lf 46734143692867) (lf 57731139018789) (lf 3539315)) (node (lf 93469629776035) (lf 1053962173263995074) (lf 59930565189677) (lf 1867876)) (node (lf 11879686315) (lf 119311307415701) (lf 1794235) (lf 11879686315))) (node (node (lf 99516071190675) (lf 136901614280857) (lf 53332690034775) (lf 3227975)) (node (lf 10805813397) (lf 954875284611965122) (lf 13208337187768711561254) (lf 3383707)) (node (lf 1368103) (lf 5436465223) (lf 139104127590573) (lf 136353669906516)) (node (lf 11745452199) (lf 122060287959238) (lf 17249050849) (lf 11745452199))) (node (node (lf 47832447049751) (lf 68723570860077) (lf 123710025162911) (lf 3473751)) (node (lf 10805829787) (lf 127007486189767) (lf 128108608659657) (lf 109963242962996)) (node (lf 12416508069) (lf 8781650092566125297862) (lf 17248936173) (lf 128658162139236)) (node (lf 1482805) (lf 123709622493337) (lf 3178761) (lf 1482805)))) (node (node (node (lf 1417373) (lf 34638307680295) (lf 68725987057755) (lf 3244315)) (node (lf 6789122479188201341064) (lf 105015911309471) (lf 6778806307) (lf 3391851)) (node (lf 123156108132504) (lf 8560262142083443769480) (lf 61030211084363) (lf 109963645616186)) (node (lf 10994736874783114616866) (lf 6107586627) (lf 25233924152) (lf 10994736874783114616866))) (node (node (lf 10134659219) (lf 66524279136309) (lf 123709890977949) (lf 3506487)) (node (lf 981886983952629915) (lf 55531042054213) (lf 13134568224772871192612) (lf 3424633)) (node (lf 1315079681447600162) (lf 5436448837) (lf 68726792429613) (lf 2064508)) (node (lf 12685025453) (lf 120960574849172) (lf 208915598770236) (lf 12685025453))) (node (node (lf 117110136283283) (lf 34638576115755) (lf 53332690001951) (lf 3195211)) (node (lf 14832345237) (lf 47833655337027) (lf 130857454854342) (lf 109961363914776)) (node (lf 11745419427) (lf 7449731147) (lf 7449960527) (lf 125358687682646)) (node (lf 16040583343) (lf 123709622509781) (lf 3187075) (lf 16040583343))) (node (node (lf 100615582834835) (lf 11658617006051033448476) (lf 1004422578034032798) (lf 3440987)) (node (lf 10671579287) (lf 127008023044291) (lf 1908967) (lf 123157382692916)) (node (lf 15637815463) (lf 1513254010252525640) (lf 16040730801) (lf 136354877866086)) (node (lf 33538930286613) (lf 136904298930377) (lf 3260685) (lf 33538930286613))))) (node (node (node (node (lf 548899) (lf 103916265447589) (lf 1794139) (lf 3244303)) (node (lf 118208171532435) (lf 139100905971869) (lf 1585320401323032608) (lf 3375457)) (node (lf 8191210140627843104918) (lf 1646665) (lf 15638241481) (lf 138550545711156)) (node (lf 12416589961) (lf 14027432137) (lf 1153052362330144944) (lf 12416589961))) (node (node (lf 148439304618014) (lf 11437260579666835849238) (lf 68725718605901) (lf 3195179)) (node (lf 1269787) (lf 6644359235) (lf 7181459491) (lf 3309935)) (node (lf 3422855203) (lf 12175256455500821782594) (lf 13355938164705535475754) (lf 126456320278586)) (node (lf 1053937981860438178) (lf 46734814781461) (lf 136904768684216) (lf 1053937981860438178))) (node (node (lf 46732801122323) (lf 101717107974297) (lf 123709890928797) (lf 3178813)) (node (lf 2214830101) (lf 125907571876035) (lf 129757741613220) (lf 3219847)) (node (lf 125905692565667) (lf 13758980293) (lf 15906726061) (lf 128656283091016)) (node (lf 4228243499) (lf 1540282755446358086) (lf 1153060608667254972) (lf 4228243499))) (node (node (lf 810733705035423890) (lf 11584825526706189451290) (lf 6376087583) (lf 3391829)) (node (lf 4228128799) (lf 56630687883331) (lf 1908841) (lf 125354526933016)) (node (lf 15503646887) (lf 14966989007) (lf 16040943847) (lf 123159932829786)) (node (lf 3557187619) (lf 136904298930391) (lf 3293443) (lf 3557187619)))) (node (node (node (lf 1597603) (lf 101167217803412) (lf 12765570287955625000986) (lf 3178773)) (node (lf 963857191877664914) (lf 4228341815) (lf 9445746397716005191840) (lf 3514795)) (node (lf 1297054836638056472) (lf 12101532530700077023240) (lf 15638241481) (lf 116560447045686)) (node (lf 1044936279761125512) (lf 5839167571) (lf 1153051262549885104) (lf 1044936279761125512))) (node (node (lf 13825851550) (lf 104465954168998) (lf 68725987057693) (lf 3391797)) (node (lf 10404368998033204142098) (lf 13624729795) (lf 59930162520101) (lf 3424627)) (node (lf 6644129827) (lf 981897982156300482) (lf 1941613) (lf 1753174)) (node (lf 4094009381) (lf 1531270608053633044) (lf 2072763) (lf 4094009381))) (node (node (lf 46732801187861) (lf 136901614297241) (lf 139103053717661) (lf 3547567)) (node (lf 6241361941) (lf 125907840344261) (lf 61029808136231) (lf 3441021)) (node (lf 15369412773) (lf 15906480325) (lf 16980484301) (lf 125358553464916)) (node (lf 7449600047) (lf 122610110881943) (lf 770110) (lf 7449600047))) (node (node (lf 47830836387863) (lf 33539064504365) (lf 123710025195735) (lf 3359063)) (node (lf 4228112407) (lf 118210990497987) (lf 66527500738633) (lf 100067638165556)) (node (lf 127005875364007) (lf 14966972615) (lf 16040911023) (lf 128657893703776)) (node (lf 3691405331) (lf 136903762043033) (lf 3514795) (lf 3691405331)))) (node (node (node (lf 13423018121) (lf 34638441930803) (lf 999920078253801626) (lf 3490073)) (node (lf 10330428900450345598996) (lf 4228309023) (lf 6913040483) (lf 3359079)) (node (lf 123705863938201) (lf 8560262142083443769540) (lf 16712016073) (lf 136351656640566)) (node (lf 58827831894059) (lf 6107619411) (lf 203416228479026) (lf 58827831894059))) (node (node (lf 5570207763) (lf 104465886920854) (lf 105181121531399715726917660) (lf 3359031)) (node (lf 120407060603027) (lf 55531042021443) (lf 13134568226422340206660) (lf 3252619)) (node (lf 1351717) (lf 1053962173398212802) (lf 68726792478797) (lf 1884262)) (node (lf 12684992683) (lf 120960776315076) (lf 138554170359994) (lf 12684992683))) (node (node (lf 117108257235091) (lf 16711622809) (lf 6510338139) (lf 3457353)) (node (lf 12684894365) (lf 1026932878649893058) (lf 13208364209916567142438) (lf 100065759117336)) (node (lf 56628540137507) (lf 6376005711) (lf 9298226494919463764140) (lf 138552693194836)) (node (lf 16040452267) (lf 122060287959190) (lf 17249018081) (lf 16040452267))) (node (node (lf 10256632915856673923090) (lf 68723570860061) (lf 122610245099727) (lf 3490135)) (node (lf 10805829783) (lf 127008023060679) (lf 15638257893) (lf 116560312827956)) (node (lf 11208532105) (lf 1712209) (lf 16040960209) (lf 136354743648356)) (node (lf 33538661834789) (lf 136903762026697) (lf 3178765) (lf 33538661834789)))) (node (node (node (lf 1679517) (lf 34638307680279) (lf 53332555816989) (lf 3277083)) (node (lf 7969714099905612644488) (lf 105015844192430) (lf 7181492323) (lf 3457387)) (node (lf 123156108116120) (lf 8560262142083443753096) (lf 59930565173323) (lf 116560715481146)) (node (lf 102815948431523) (lf 6107586579) (lf 206716307046456) (lf 102815948431523))) (node (node (lf 10403094675) (lf 66524279136281) (lf 121510733455565) (lf 3522871)) (node (lf 1286173) (lf 55531042086981) (lf 13134568226422339960868) (lf 3449251)) (node (lf 1315106069726666786) (lf 7315529805) (lf 13429720636300764741676) (lf 116561655005256)) (node (lf 12684992677) (lf 990910679573102740) (lf 208915598639164) (lf 12684992677))) (node (node (lf 99516339658901) (lf 34638576115739) (lf 6510338127) (lf 3244363)) (node (lf 14832607389) (lf 56629748359235) (lf 130857454854310) (lf 116558433779736)) (node (lf 12282290339) (lf 6375989319) (lf 7449960495) (lf 126458199326806)) (node (lf 1450159) (lf 119311441764553) (lf 3195139) (lf 1450159))) (node (node (lf 118207768879251) (lf 103916399665325) (lf 1843297) (lf 3277149)) (node (lf 12819095707) (lf 127008023109831) (lf 136904835915977) (lf 125356405981236)) (node (lf 12416508041) (lf 1513262256791076940) (lf 15906709713) (lf 138553901154406)) (node (lf 11363464596172608782372) (lf 123709622395033) (lf 3293453) (lf 11363464596172608782372))))) (node (node (node (node (lf 141841429446674) (lf 103915996881045) (lf 52233044189211) (lf 3260687)) (node (lf 118209782145171) (lf 851282596235411612) (lf 123709890961617) (lf 3408225)) (node (lf 1318945) (lf 40136939708425) (lf 1908965) (lf 102266795671606)) (node (lf 828759099600830600) (lf 15101206733) (lf 1071986469257216176) (lf 828759099600830600))) (node (node (lf 1433759) (lf 11437260579116744491030) (lf 68725718605853) (lf 3260715)) (node (lf 50031738724379) (lf 6644392003) (lf 1876069) (lf 3482023)) (node (lf 6644080675) (lf 12175328513094859710530) (lf 13355938164705535279146) (lf 138550948364346)) (node (lf 3020251173) (lf 51132995510293) (lf 1153058409375531192) (lf 3020251173))) (node (node (lf 29139004497941) (lf 136901614297269) (lf 139103322218701) (lf 3277117)) (node (lf 4093911069) (lf 117111747289283) (lf 1062977070777794724) (lf 3375485)) (node (lf 125906229436579) (lf 14027432133) (lf 16980484325) (lf 138551887888456)) (node (lf 7449468971) (lf 1540282755446358038) (lf 7449862207) (lf 7449468971))) (node (node (lf 1237015) (lf 11584834533905444192282) (lf 6376054863) (lf 3424597)) (node (lf 6375612447) (lf 56630687948871) (lf 66527500755045) (lf 128653061865496)) (node (lf 100617059360931) (lf 16040730831) (lf 16040943823) (lf 136354072559706)) (node (lf 3557187603) (lf 123709622509721) (lf 3350935) (lf 3557187603)))) (node (node (node (lf 13020446866) (lf 103366241058964) (lf 12765561280206010400794) (lf 3227925)) (node (lf 963870386419851410) (lf 4228341807) (lf 9445746397716005126304) (lf 3391845)) (node (lf 88521357631641) (lf 114912455614661) (lf 16712016073) (lf 117659958689846)) (node (lf 1044936280432230536) (lf 6107603027) (lf 811091) (lf 1044936280432230536))) (node (node (lf 1204243) (lf 104465954168982) (lf 68725718556749) (lf 3424565)) (node (lf 87421711769747) (lf 111063963566275) (lf 55531981545509) (lf 3473779)) (node (lf 11208532131) (lf 1053955576194228418) (lf 68726792478821) (lf 1785946)) (node (lf 7315234853) (lf 12544200348022960848916) (lf 1925339) (lf 7315234853))) (node (node (lf 10182836931263069331474) (lf 12416622745) (lf 9298167940976811278492) (lf 3227973)) (node (lf 6241624093) (lf 125908377215173) (lf 13208364209916567371846) (lf 3473789)) (node (lf 125906229502117) (lf 15906611405) (lf 16980484269) (lf 126458065109076)) (node (lf 11879702695) (lf 119311441649815) (lf 7382745150) (lf 11879702695))) (node (node (lf 47832447000599) (lf 33539064504349) (lf 123710025195679) (lf 3408215)) (node (lf 6375596055) (lf 127007083520195) (lf 15638257893) (lf 102266661453876)) (node (lf 1035927981531652258) (lf 16040714439) (lf 131407411994799) (lf 136354475212896)) (node (lf 3959840803) (lf 123709622493385) (lf 3547567) (lf 3959840803)))) (node (node (node (lf 630813) (lf 34638441930791) (lf 1810525) (lf 3162395)) (node (lf 10330428896601853558792) (lf 11732412989545260630046) (lf 7181475939) (lf 3408231)) (node (lf 88521290514584) (lf 8560226109437932765320) (lf 1925227) (lf 138550679928886)) (node (lf 58827831861283) (lf 5839151171) (lf 25233924200) (lf 58827831861283))) (node (node (lf 5570224147) (lf 1515577) (lf 123709890978005) (lf 3408183)) (node (lf 120407194820755) (lf 46734412161093) (lf 13134568226422340206628) (lf 3375481)) (node (lf 55528894275619) (lf 6241755211) (lf 68726792478765) (lf 1917034)) (node (lf 15906218155) (lf 120960776315028) (lf 2072701) (lf 15906218155))) (node (node (lf 99516339626131) (lf 1116994424628740248) (lf 53332690001999) (lf 3490121)) (node (lf 14832378013) (lf 1026937276964839618) (lf 13208364209366475784230) (lf 102264782405656)) (node (lf 56628540203047) (lf 7449747535) (lf 1957999) (lf 119861129461846)) (node (lf 12819226791) (lf 118761685827734) (lf 141304157634784) (lf 12819226791))) (node (node (lf 10256777031044749778962) (lf 68723570810925) (lf 122610245099679) (lf 3359067)) (node (lf 12819112095) (lf 118211393151171) (lf 16712016103) (lf 117659824472116)) (node (lf 15637733541) (lf 53331750412361) (lf 16040960177) (lf 138553766936676)) (node (lf 33538661834773) (lf 119311307448473) (lf 3195149) (lf 33538661834773)))) (node (node (node (lf 1679533) (lf 11437260579666835947558) (lf 51133398294605) (lf 3277089)) (node (lf 7969822186296669536392) (lf 105015844192414) (lf 6913024067) (lf 3178861)) (node (lf 1335331) (lf 58829979623499) (lf 59930565173291) (lf 117660227125306)) (node (lf 102816082649251) (lf 1744981) (lf 206716307046456) (lf 102816082649251))) (node (node (lf 84672462880915) (lf 66524279119897) (lf 121510733455517) (lf 3227961)) (node (lf 1946378261) (lf 11953868503918762827842) (lf 129757943210180) (lf 3473785)) (node (lf 11611185315) (lf 6241755205) (lf 15906726117) (lf 123158724870216)) (node (lf 15906218149) (lf 1761367) (lf 16980484317) (lf 15906218149))) (node (node (lf 117108525703317) (lf 11584834534455804051498) (lf 6510338079) (lf 3178833)) (node (lf 1302559) (lf 47834058006599) (lf 1071984270166769830) (lf 117657945423896)) (node (lf 15503515811) (lf 7449731143) (lf 7449927759) (lf 128657222615126)) (node (lf 1450157) (lf 136903762043093) (lf 3219847) (lf 1450157))) (node (node (lf 100615985504407) (lf 103916399665309) (lf 1585320401457348688) (lf 3342685)) (node (lf 12819095703) (lf 963883583378350274) (lf 16712016103) (lf 126455917625396)) (node (lf 12416589989) (lf 114912858317001) (lf 17248919761) (lf 136355146301546)) (node (lf 11363464596172608782356) (lf 136904298930329) (lf 3326221) (lf 11363464596172608782356))))))
set_option maxRecDepth 524288 in
private def p2458733 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x662ff80188bf317e400c45e58bf60062003c5e5000d178e2f180068bc3178400344d7893a135a45ec34511791f2e28585a48d571b2c35587ca86cf16141b3858c8d4f004c18d469d8d4e1a72480c6c90b3523fe0ba831691eb004c051469b88c21722317c6bd0c5d180e365869a8bef23e42ad80250c061b142fb88f50a6e14d400c48fd859a131a364c6c90d7123ee1ca87488a87150c2a280208c03180401248f9885a23de13c85bc91eb16ec2dc827904ee10ac00c48f3839a072c10f48f1852a23be22f85cc808f011c13c81fe91db03340ff45fd80321a042fe48eb88c20e541e248e983c201bc11c82230c760f2a473c2f510ad17762ee80068c9f1ad432748e5808207fa471c41b0b711b2636586c90b75238620085a491bf115446ec5590b911e6e1bd879b0049236e28a85a491b3142c2d148d784d616ea3a5c3950e95235617582c5063120962a5882491a70594116429f8f321c220b5c16b04690a7614f80270539234627582e30b2e21f41e5464d8d9a1a24216864d0b79233e14a84690b99233617f836306de161a226c29b0f6d1126226844b0041111e22384490041232e00e801f050d0d261a4838a9193144443c48c78d561652462c1430981230e1c787a6918306ec14348bf83c60784383477987be0eda361c495092e1de2300c6c30c0122f6155832e90ff165443f83c49177078c0fe48b98ab221ba45bc52f0b7122d60a984d28ccf1af433346918d7a1a42459c3df1163092c28885a4915f0f743cb464d818e120231ec64d0c7922b61e284cf0d3219ca338c5b90d9a1af433883c49157057c26e48a98fee1662453c597114b20e41d448a38a0a208a450c4550b911f7e0a684f5098519ae33587df03fd227e15883a8913b125c25b46058c0a009244dc2e30791226627784be912f0e54229866c8d171a3434544d9859212fc26c82ae912b019c1e5488b91161202449c2710b79224612585a2911f13ac2cb488d8bd216e2445c6490d09221e02088869113020c423488785620ee2442c04b040118e635e863891070a2c2e748818106028231dc6750d1a18ea43fc66f0d961aaa43ec6490d6d19b603783c68bdb17b433a45f18cc601bc2f8866d078d21ee1c683a890f309442d14877871a0eaa43ac1090905210e42184b690e7139c3c7c5950f1e1672438c16b09c121be22c85c890db04d4106486b89ce165a434c4e50b2d0ae615c84b490cf174c2e248658a5e16ea431c39107261e82430c4970a620af425a485f89ee17442d143078082083204bc3c9060e025a2eec6c50bb91e8e3d1802490bb01bc1e445298a52149419c83249003012c400485b8d6e165a42cc55909a1215e28084da8beb17d400c4855847e166a429c38d10a3012c1d545db89da0aec25a45d98bb6176235dc2e307891a963608693075517a636685e90d76166a304c04b03fd158e01285630c121a0435246598d861962427c165031d21361a48347097d05a62b6816909b920f617e883c90970d3c01084490aa9212617984da908f0f841eb484585ea0f5a421c7b30b2d210635c8596907f056c0c646558d4e195241ec56b09b520ee14688069073199435c45ed8b3217b436048378026027a41ac15309b920ce0a9823090631af433846498da619b214bc025052e181c3518648905f053428384c0905b0b8c2674683829a141c29f84c086af0d541ab460b8d06179e01285e70c1520ae138826090530aa418048278abe1722412c549004119a633487be90470b3c25f454f8a9a153a3c8c7910c5d20863c88666903f1254269481d82ca137240dc237045d206617a84da902f075c016435786ae1722316c6cb0c59205623683d48d1f1b2c347454f8a9e008230ac68d0c29135e2ac84d690270b2c1da48118bd21aea30bc6c30c2d203e28a87dc901b17341b085ca9017009405686030c331b1430c48098516201e22c85cc86530ca4157480585161732401c3c506be1722400c38d07591ffe123822e8ffb092c11747fb858e0ed22a9c55300411fe62de87f78d721fd636586c88fe70f7c2d247f182ca08c23f7c3df0b411fb63ce862a8fd711542e647d188a20f5231ac7d10c6918ce2ab84dc8bdf17bc31947e987ca1f0a3f3c5570b951f9635c859a8fc7090c11846938bda19aa334c3ad0d261a9c33447e18cd61f7e34686308ccb1b2c33247dd84a216923edc54709811f6624e8559099d1f5e3d9859c8fab106c2de47d385c2133a3e8c5f10f9f1adc2cd46238d6a188a320c5f10c811f2617a87c88caf17b432b47cd85ea1382329c6b50ca51f2e24e85948f930f741eb47c78d6e16723d8c7b10c591f1627b87c38baa1682313c61d0d46189a3e0c1e304e207f234ac6d30d291efe15d84b88f7b0f7c1ea47bb898613041a6854b00411ee626184c1069a0b4a3dbc36f03b600b23dac4970a511ece34787b18d961ae234cc6a70d311ebe0aa81570f2b1e5400347ad80820eaa3d5c6bf096a17ae2f586928f5301bc11047a785760ea23d2c66d0be2198a3d1c6030bbf00642ef85f68bb3176400347a1800e00642ec86c30be91e7e35b879d8da618d23cdc6010d86197a3ccc28d0b951e5e17a83d28f2b00942ee86c50c051e4e30180248f2317a4366478f8d521b4c35b478d81060f5a3c5c16509c11e2603083b88f0f1e140a6823704121e16384823b0de1) (ReplayFast.packedGroup 6 0x19244c34a2b87be0ed24d0c34f01ba008249ac39b12690dce2b5847106e5243622a85970d721b0445088a70cf21a2c15e82bb134217344a2847f01d207343cd44118822102c07480c3121928a61c7878e944f0e241f78488944b13ec1bcc16309b90ae629c82b886ef0de423f848106ee031c3d14a2380321a8429e4a21869a0b5250fc4550d5d0f261e4835d078d287609b81e50401286e2878a10907320e41d64a198a221f0a50bc575091d28562b28a1389f62072508c3fb0b41283e1718a0d872a114c1e24a0b88ee0f52504c39508c21aea503c4270b79281623285cc9407108445345f3872a17ca500c5590b9517ce23083c6802317cc00849ff851608ba4fec39508a60f1a4d8c42910f5039e27f89b081cb039407385cc902b020c1f3881493f7090c106448583da0e4c3464355890a0d541bd49d9857627642ed49f982a608924fbc2b5075127d621085bc93e70e3c21083aa93e310a444949ef87c20ee24f6c4fb09b927ae310813c90a70d74267446788c2173216fc46705be0f12235c5cd101a11aa335c38f0d49025e025838d0cd607fc31586310c92185404b45f1871e214c23085f08f231e442dd49e98ab618024f3c295044203bc2e645ef867e16e2035c29500d608822cac59b10fa0f22259c6a90b2a1a3434985ef0d720eb410084b30b391f861c787e092b3116c4ac46478bca191c13d47e180961f824f2c5ff0d6d23be14888ee93c709c448049e1852623cc2e549dd8fea27742dc43a7874e08024efc56511cd2776332868d09560ea24edc499093617624ecc58f0759275e051809f01ea04624eac2bd056a1e824e9c5ff0d8d1e961c6866d0f4a21424e8c4590d8922761ed83b6827304e444e49cf80c2082a4e6c50f0639272e17282e70f2927261418285004118f631e859492470e3c491466b871a012c33583ac86070aa4181445788ae240a0e1c1c3025206624e3c14d098127162c881fc938703e408b49c183ca181a4dfc2770a7616ea4dec49b03ca1a324ddc247045926e62ef89b68fc309c421081ff0fc20eaa4dbc35d01e21e4a4dac2210392088a4d9c39705b60f224d8c165049606324d7c463104d26b62d787669357159426e49a9917a10524d3c3d706da20a24d2c2b11131268e168889893430e3c206499f807601924cec04b10aa1ec63d881fe9337048c0d3819a9333049c09e4997871a0f1c43e859a932b1b1c33b840a93271a4c354499186220aa416a494d929a1e4a305c437076d11ae305846a929b25342ff498f8fc20eb24c6c47308e200b22a9c5510aa5262e22183b693131cd4457872c8f2f0f8c3cb4987899e163c1e2498589ee16924c1c42d130309d42de497f835e16ea4bec2730b7525ee1c783a892c30f841db412d825a2582325c4010c951e463c881fe92f316bc39b49718f7a1de401d897092ef027c05080d3023125d61c683c48d03100434042a5854a0ba24b9c3e90f2d25c61ef8779076a25b403282a9082a00742d787db86d20cba33ec53f097d187e214867c821b13bc3ed4025821a009430f496f82da138a4b6c0d1007a0192137c1e304dd23b62798818838f078c0ff826104be011407581c684df09bc476496b84e616ec0d5825e92d30a441478792924307a449049678b9a0a3c14885bd0b7211fc4a28273067a1e8a4b2c06707a9101e35c864304c2101c2e6496381ae028a33ec5e9112510ce21985e50cf90de6215837880eb0f2c1e2803700e9258628f819a92bf0b3c263495d859e0ed24adc2c907692566072848092af0e4c02283aa92ab1a642fd480388ce200a4a9c35f078925462338826928b11744a2494f892e1c024a6c49b093217724a5c5590ed9068e1c883930bb904c609881a28fa318dc11085cd00ce1f42422c3eb1089252617e802c928f0884479891300ed25161ab847e9287012c4a0c2bb076124fe1c683c6927b078c137804d03fd202e27784c08a63125c2ae8530838f071c40546a58d4a166a49dc41f121d24e62b284da874b08042c783a5097124de1c883930bb11e9e1c784190f4d24d61ce85e092670a442e648878d1e18b425c8887040124c61f0892f81060f52496c4a307361a32495c3e107690de61bc847e925304d426049278a8e160a426c84d07152496041822e9247012c20c83aa92430a34110491f86de0bfa48ec4f109b514c625b87930a62177a48dc291051e1e8a48cc4f70b45245e2d48736922b078c346490d921a02aa489c6130c09244608685e50c3d243e15e83a8921b18643c9490b872a0f1a3b2c90b0eca11843ac490b88aa11643ab490983d2087a483c3b905520f5a3b7c76f08361d9a482c36506da0c6a481c06f0795231e389852f0e2121660ea81d902651b4e1b683028d97127442c46c58d6a1c6235ec28d0e111ad635787088d671b0c29784b48d63125c25a46af851a1732227c0db089e0ed206dc3b901b60ed2356c087045d1a8e1e182228d0313f42d2464b8a12169200cc64b0031001e3408006804b1a8c01245e58d4617922f1c6a30bc5178635a85e08c7f1ad431f46218d6a1882309c6b50c25183e35a860e8cb71b1432d46258d8a1892303c6bd0c0d1a3636588c68cf31b2c33c46438d96190a2ffc6d30bfd19de36986768ceb1a3433a45958d661652354c6b10b29181e35685948bff1aa42ca45fb8d5e1652012c6070049)) (q (ReplayFast.packedGroup 6 0x26c635c87f50d1e139439b8a3710ca04d44d8497d8a7625f24d8c26b13622cd61be8af490eb26fc2fa466181aa123a1bdc0190bbe19843c9837b10e92cce1a184b4902b205438445ef8fea1a3c29c85ef1545277613c89dc948f10ac29c85b8857b0af429c84b48d671ae435f868f0fea1a6451b86b3116e21943ec8a49140206b419f80cf1371210642085e78d1e1fd4523437d8d7a1c6203dc07b001d0cee02e82108617179c330830a861b09c40f1825e86170c2c186833b06f91cfe39e84290e7d205640a86d885c30b843d74aff88722bfa598c3b50776018420148ad8ab222b2597c49510592c9e593876c95df14445774b2d8486082a577c5ab0b5e141c27282b10e661cec39b84970a5e2bbc25a4b2b963a17221b2c36506e216220cec19d02652ca6399852f0e6d2c9e214875095d72bac0164b1396261df2592c3d305b21f62591c5bd16432be438c4b1f87e628ca58ec7370ab21cd258dc36d06012c663928a590dfd2c5e02f8aba9363090c10441c58e561cec39889b10e59066e1328261038a066a58ac75908521d2209dcac3027527964f285968f631ec42cc4b1388521daa588c7230f321c42587c13f02652c360a482089617296437d4b0984e20992583c3d7160b00ec0074a758e5a21bc39848bf917e29d2463c7110e26231c3584aef8bd62bba581c733116e1cda580c71104761bf23fcc7f90b2d2bfe21d802095fb1c7c03786d695f7091410640fd81fe03f401fc03f001d2be613886f083a3076c0e84af7945a083a155c34505560b4a57ac73714021cd217bc3db05ed2bce579841495072a0c37f42f787aa0f4c016808705ee003a579c03d076d2bc615482fe95df1afc2cb873895db1e042ac877c8513093c10540b98f0a1ce201ec03d0171007e00e801f05112bae0cf813281a32abc2cc40b981a202e2150c02900560a824b8c971156520ae0f1882a907320e42cb44d1893a1342574c751093a1d3a573c71f071a1c7256fcadf0e992b963b9875b0ee21d0417187d895c71dcc2ac877095c32b843ad46c38d861dcc24e877095c311643b44adf88521da256ec49714712b6e2dc86578e5610a4398434786260d1c169430985c60e3418486570d511a8e33786370d452b660a08a7a95af141c54e4ad583e217fa569c4f502861ee21f0c3e1146511261f089ef00c20edc1a584491392052410849ef80c227ba55ec2f515792b4604183e707a92b3e2b984c0950b0f745424acd8772036c0324acb80fe08ca564c2fb001d2b1e27a84e0910f221c35c44e385f6138a0e8c1d10b112b162b5856d00592b0e31085f89583090c469431984860c6255fc7f511c52af628084de95770fcc54a83b6957315a455bc1dd0b0d27a62ae89e8956b10842074ab387be0f4a558c51507ea092c2d24aaf8db208f611e87089387124c4e1848884cf099c13181ef03e209d413987a0955b050c261491f89ba247c27044078d721fd413881e3080e224a0d0c1a100592aae0f086aa909313cc4244aa98b9620342b14aa78362191a552c38d13ca166a551c49509ce12d2440c249110110f621f843d004128de24b8a36954309244924a9f837e083a51ac52f14692a760a6835e953706f406ec0dd05112a6621488b6942f15cc50b47b7846213843db84dc952f00ec0454a9588821114010434f859e257425f84c301b60d3c0df802095270da4156832c952313fc26e47cd8a021f32547c087046921660a18858921b139c20c838f121915fe246857f09150dce17e838306e52a360698116951713bc26e4a89884216e2543c4e70dfd2a1617883d2950715643804a818a2616323c7c4970f1d29fe042800e860714b41ba8582830b06141814227851a07a4113407980f2003a53ec1db0459040e0808103045d29ee0af818c94f305b426e412b8256066a53bc6770b9a172420581cd06b6158a53ac6ef03d21bb24e9c38d13a616e241bc08107a90c660b0822c8237046408d80d3106d0b5e18c831b068e0b5a3dbc0ff0f6d29ce0ec802c94e302241ea4a3589d228d24cec23f13391ace28b86b2827314cc09c4a35892a28d23f0c1e30fc1268e2a489a2944b15b45124a6f87b6262a096c1ab025904c60e9813086c70c641b1831c90932124016459f8ff2167a536c28d121129ae02083b094d3115420d847e94cf199443d4a65810609141184a6380120192530c6670d9a16e2446c42911191e46138879094bf012c11c81fe94bb11744134a5b80c2093c1064a5984e216ea52bc3f914ab09542d246a38d4619b2364c6c90b2d294e0ae822c88af0b9c22b4a5183c2088a524c5610b9607245244a4f8d1e12d2526c00b00c927361fc89848ce311641c684290ce10c0e4e683030635292e124822e949312542684a478a5e125c43284b7148b09ac09a82088c7711643d4863b1205235e29688d694871734520c0ed078d277621885bc856f10bc15b83a885832774160495386c2254a401c649100528fe0a3820e947b20844f94a3b829a083a3c5c4f50f1528e62cb87b3097128de29784b68a37102c28d85c8915322a42dc4a35857612d42f586cf0b7113562b084d50392172a519c061076d28c618d83030639224628888908d47164c3514a2f841228b613e827f00410d7e10682090982130c06c834d03820082174c4590b920f141af82e8930f13fc3ee46958d2a) (ReplayFast.packedGroup 6 0x234c0b287b683eb1a3c51b813702721fd424b88b710ca0cfc0fa82790d1a17e449a8432909b12fc1b3858d062621325acc3d5010200b25abc5d3144d2d5627a8aee8c7b1c2439986d903d218f25a9c5fb043d2d4627a89c6906b20d410f49d3892e1cca3d4c72b0e621cdc38c8733092e274a31ec72d0e6e1ea424b863c969f13bc26d4b4d815a048c1324b4b892e2d1e11d8b46879317e42fa85e1079201c44da4b49815a09925a3c1e115492d160b28a8a879318042ec80710791274e39d870903d2274c396487f8d32207a0b7c01302dd0d4e3dd814b0041038e24b887e812710a435c86b70d82204433286490d16193443b8975127e11fc240835301c6024c012474388522c8a359c7190d661bc23a0c7410e8613b43b847898a021e225a1c86b10aa1b920c2c249002606125a0c01314612a7e0e08a9e955b1434556488589e62212585c781092e1dda157c2ef055d06460ef8149032105160a284c08e83139c2758740837f077c0c881bf0b0d2bbe1278a9c901f2abc2cd472196161c823c4c16309bd094e1fc82530f122bbc2d246a38d9a1fd441886a3120515be1fa880e86f315bc1bc4b3985fe0daa599c16504962cbe3db88d28d03094c3404b0990d2046257cc16900591f2e1b6837109b507561ff87ca83a7074c0ea84dc8aef15dc0c544e18dfa0784388436b89c229cc26d436986d60da426d4ae789ba0dbc2704ad38baa1c1e2888706837706ec2c64ab580de1b620e7c0970b66073a311c6230e1d297e0f08a5e910b130c0df84be8f9709543e547e38096080a23acb330e9d0f3611c888486130fa446d418583ba05840c74097830a16cc04b84510d8906160c283090b66025c23b84750a221f741e687e2953314443e041858b6610142d785ab03092956044802c946716f42dd8a330a5e2b7a51ac73715321cca508c9210e31205e285825102dd1f8e3f188170ffd236612588d89343264c428495583da17820a7c01b029e1eea325c50b0c95250e2628aef09812386281867c8217042c24046b58802145452a41cf8e32025c22885d511221ad20b7c14d06be06440c681cf02dd143e28788e08693162c1a485848bd7174428885ea8d4f0ff41c486a68bef15742fb4449849e11221b0c38f1569071e1b081c68a63156c298479189ce2922392c00d15a51b3e0f187908d3b078c584465b89ce1672294c16d12910e4e0f980b8838307044d041a38062066a0acc04b0d49025e2d58097072605641288528830b1cec0d1872a82b305640c28a9d0a53101439585af0e76068e39a873108522c8c36786c70da21a74345894516561cdc22f849d0ab21bc438c85cb0d660a3c1c887930cb6068c0cb852886bf051c1af40978e76061404b81590c970534128835e812f0c242ea889102b2192c04b872c8e0f0ffc12a85a6812f22fc2ea85a30b4208dc1ff87190e561b6439487090de22be404b464b8baa2842184c3090e6917ae12a85a28a8b0954325439387ca2552181c2d906ea0c520c2c3930baa05640c283e50b4106162f5824b072617ac39583030e462b9c38382550e3e1c940ac86d70a8a1c6c1fd81848a8b0aec171885d0cde094433288010ddd0c0e39a8733072617ac51a872d0e56095411b85d502b206141818942830b17541c484910912035c57f81170052009c0c2858d0b1615142b84a35872617ac39581590e5a17541fd83ff128608dc181c6bd0606094445f4303871a125434686370d2e1ea4181870a92ab17540ac85a092871b540f484950db61b7c1c68955060517ae1c981590bd517ee11c86d88bd717542d143938e6a1cc439d85eb04a21cac21483928bd71cc439a8159061216941f485af0e761ccc39584290e5228d439b43098b5e2ce2181c38d092a17ec2f582bb09d22cbc18484b50aae0c0a3e0c3ed14a91eb63d6820a8727101438c872b046e092c39984950725189e39489430db10e4e39d86bd117e2c8c57c86cd0d8e18bc30386410726280447785cb04be098437887c10ac2266c49e862693a31c6439889d110761cb24e8c9d10e1d2cfe4c983a8905b2554416409780de025a59ec1b90376083a183c135060d2cee33a86a88cd30aec1058209008204d433441598a22056259cc737166f156453a4b338ab21d424e9c42913a52c6639586f1110a1b62313c62701592c3638686ed10a21b5219fc33f16652bb608a848a95ab03dc07f80a088b70e6422d87ae94672c9c3c049b796062b7c593872b15321cc24c0caf90b751f063e086f091eb01f4007467f87fa093c02e811511e910d600c867f086921a606980d504151f461fb8a328efb24dc56a85d88d67078c2ff4623871a1c321d2c68f0c5a0e9434641598b5605621aec1f9107105660ac85af16550b761718902842f0ae42c782b6839307e41d641c3886226020acc1590e7106a62ab8798834f07843e841598a0e144c27284050b5e1b0c0d3877115c61d043b987770b2e1ae435f86030d321b2c3ec8a0103920d744db82dd01e21814312865b0c4614a40948159051a085c0e18537035224020d3c5af0a0e1b0c28984e5080a1acc3be87810e8e2bb42cb86b90d7e1a3c30186990d961f6450081c906ba26dc16e80f10c0a189432d86230a5204a40ac828d038614cc0d384b68d6716bc3598868936309f458646b38d721fd427285b313621cdc29786b31631))) (q (q (ReplayFast.packedGroup 6 0x165c27d84ed15de1cca3d4c0610d530fcc4c5421b8e5e1c2410d873b0b5a0df42d687190b52119c39686af08a2115457a87970e61086e3c28709155e1434399872f02de1ea439b85b106fa119c354821a8f5308dc42046a982d61cb20b7c7090f0a2abc11b84e502de2bbc39984ed0e5205ac39687a90d5207a410a87190b66119c39747a9892e1cdc2d785b10e5e1e1e1be84668d5305ac39682370026064438487870b661cbc1ca84670d52086433a85f28f0f05ac3968a2515de1ccc2db87090e320df4233872f0b5e1cdc297843d0f520ff4353838915fe1abc1798451005a044c245443d887a1f42265c49d092e1cd45aa873285db141c57742e193ea1ccc135878684371c6439a89af0b961fac2e684670ac21cc422884650e5a18141f383d500ce086c42d407d85da01f210dc1e90f3a089c2658155126a17fa053c06b0e6a13ac38485990d6e1e740538af50fd6173423385b10e621144396871907ce259449040a78e6a13ac2cc86bf0d321c241be85b10e6e2cac365845504360b84398406b8e761cd427587090db22abc068886d0d721afc35b872f0fea190c34c879d105a1ccc2f78791014e0df42d8873700d6086c36540a78e6a26bc3848af5140217342d884650e3218043c981e90d9e25f42fa862502aa09d4053819a90db16bc2d98b34905b13ac41687370b6216a438c837d0e761664203853f105e1bc2416c4eb0e1215642cc88a10d7e1cc434c86cb0b96086c170c4eb0b321ae42ac849d105a1cb435581f7071e0f6c395406b89d6127432d86b90d7e1adc346892d0d321e741ce86cb0fb201ac170485f872a0e3c39683dd0e55046e009892f0106220407c811a8a3b106c2c787f50cf216e428e840a90b3092c2858a36908b17240e685cc905b0e5441646d188c222b2350c2bb0db51a4629b82770b75194621785350b71192e24a8872836706cc0c54025928a009424045d98712144c18d408f8baa224203ec3eb0026093c040807d011e003a0b7c4e50e6a139c275873302de1ca225dc2fb07aa1246040807d15f2003a1e8c3d102020daa1b0c04907550b0613589f483ef16642e486bf08a21a64592416b908a239c0408ac481af1e2c17d816509ea2b9c5a28a8f001e05ac42c8a54809f201c38f40338912124406b811680331fd4332838f13ea16e41d481b101960d042fa85e50032184432886a106c200cc02781f709762d743464033800600cc16043618cca0e3c1d483410cf20aec159853d0976013c01980310d1a14741b044bb8cca0ea41a0895716b61762045c25110f2022c39884bb08aa1cba25dc85f0e761b442d78a11139a192c4c283e90e562c0c36686910cce1ccc39487370576250424b852f09751b4643c808b0d032da439844bb808221b425d408b939a022c395433d8b621c72045c8790e62284442f873b03e6022c33286670d0e0316366864d08fe16e42de833d0362259c323408b81161cb43258a11130a0fa4062873305761ca2062c3a9071e17341458b6f11a61b12045c85f0e7621e450889cd01161cc404886810d9a1b44333868b128a21bc40381cd0e5625642408877018a0092340c4f70c9628444e6808b0d022c0c49c82d90e521ccc39589750576299e533866e811721e4398887910be022c38488070516234a045c21303e6022c39849cd90f21cc44c283df139a2da622c872c939b217c4c289cd07be2ccc39681f301171b140458b6e95fb1ccc45b8b6c81170e5439d86d90e12022c3364a119422091c0c14a1190f213dc3ee8a1107be195c128885f0e752846384887904a2217c3988a1115672dc439d4a1190f21cc4396883b0e31274e006891e811720c4045487989ee175443c4993892e264a484c9d30e6d1d2e396838d0c790b5e3a582d70e91241e2ab8b66844b242457e82248fdb27cc1d6874705761dda3a5c2d70e951ef639d84210e551b3e35e890881fb0ecc07e41a78a221f7208cc6cf0e31035606a80f30231022e366867b0d5e106c1ca840d081601962dc85bd0672030455340478d8a11443de8067008e2c8c20b8779008228443f68b6a808f2da4366403b87be00ec1db83b906960b5400582a9120e022c08083d280770f7c023845115661ef401d8acd00ca0aa400e82d4808f2d8439d80470c5e1b34318868b0c561e7431686c507be169411b86f10e12069c38482930e6626fc38487290e6207844f38b7106ee16f2023cb6107be169411b80410d8a1bc439d86d90e121ccc39881e1143a08040ff8047035a2dc45b986890d0e1fd42dc8539095a17e430385b3126a1cba5b9c72916c21cec24081090b9a0a4c1bb4b7188362dbe2d9872e96db16c439b4b6b917e1bc40ff82710e312d8e1eb83d302022d8a02cc059001d2d965b28a9696d318e45084b67853e1c62508ca110e11269e1ef89a70f792d96014810110522aca5b1ca9701160edc005844b05a92d8628885d10fdd1076276859682ff05fc2d1410b883a042a5afc23b03c228a62768a2896bb276c251853c96b726f40f2853d16131294346418389fe28da051c24d00c20fe452d85a502ee060c1168b0901452cce27f8b3296132b545844307860e0eb2197c369065d20fe08084788eaf0b1418b450d8a1a2bba1afc50d15390b5e1c7838d0ead023e006814106be20fc016808f05e20b5a047c00f011e05040ae818c946f) (ReplayFast.packedGroup 6 0x22c0e745a38e961c622c6c2fb09b5081e06c81bd040e0a1a2b6c5110b41142e39588510db1121e2fd86f08613142c3e0881704a20c221a3c15f0f990c4e39d872b0e861cc2005c51100150b4e34c8ae483fb0f4c1eb8b6302022a5c1dc411f90fe19ca005c5d10b5616b42d0800b07be0fc408f400b8bd6174446485d10b4207f41f282d30b5216b42d5800b112222fc39983130dba1b8437386e30d420e3c24b8419167d0c4e38483130e560e3c39743138e660c4c37c86fb143e1bba189c8bf0e621cdc395872f1326248a0fec5ab05ae17442d182370b5216b4005889106fa07f2169c5d10b5a16ac50d85a107d2047e448811e83fb18f438c41db929e1bf20bfc2250e11002e00585030a8e13042e8817e8017151c28185d10b5216342c282d3004e15b40ed81d90b5612fc26082b1026a16b410d85a30b4208dc42687e907e20ffc24382d7068e1714005826b011a08d445f86f103fa18ac31885ff0d262ba41d6804b0db10b4e2a385d10a060d9c2c2858d0b5212fc10d85a10ae20c4c42683f1090e0b4a203c3e909fa0bd44b98371080d1a8635086dc8f1f110c433433b849e0cea3c3c05d12c50b4e2e885030b46151c25f84c10b5a171446582d3055205cc563405780ae003a3c2c9a907691d9e0b284fb165d1d9627d86cf848628da35ec249159515a61f887c2869f0fd41a745678ace15a4016430986120052325c5cd00ce092c4ff46358e5a1bc438487a50db117860f089a0879b07841e64577947a2a2228dc561051e172a25dc41b132a238a0d9c2cf155904fe09f81b3161d0c5617782c30629118e17d83d308e2101e1eb83d107a50f0623983d501ea122a1b9c063088a0eda1b5c7cb06d50cce27a8a9c83ef057c09941ed8ec21a6c3b341a987fe1f120b7c6ed0dde22fc1e085fe823f1d9436240a78e3e07a4387406b848a249201bc16f0e1200dc053872f0b5e16cc39b871906fa07a4500873500d61b3c0a98b670aae137454584e50f1e1cca053c0a70e7616b41be85a915ea1c24053873b0b5a1c640d4816f0b361c24053873b0b5a1c640b786b70f3a07da053c16f0e1216dc08f87370b621c640f68729014e01ac2b281f78d9e054c4f641ed823e1cdc0f6872d03ee277c39a41f78e12047c39b85b10e3207a401b816f03ee192c39941f7823e1cdc2d8837d0e3214fc2f0882f080e1bc208fc16f03ee17a408f41f78a2e16dc20281ed0e5a05bc20b87bd08361cc41ed83b5056207dc394895d05960b0c39983330a5e0dcc39a86350fae2a8a1b9c7c9115e13e41b983d083ef16dc0f6872d082e1ef420d873107b60ed4158816f014e07dc399849709da14bc3d5859883ef07b439684ef107a07dc23983af944a00b20fbc4ef03da1cb41ed895b113a0f541498b05152e03d42bf81431015047e45b85bd0b721ccc29a852d0a2e16dc202803703da1cb438485b504b2047c39488a30a0a1cac25f82b10bc21ae40fb866508a211541d7873101961e5c5538aab0e690a4e41e84bb07a5047e296816f0b6e029c27784bf056214d429b803703da1cb4384859b0d721adc36086650f3a1a2c1d4872b1346047c39883db03ee1144231846507aa019c28d85cb05261e4c2ef80bd04f200840a786f08a37155c2e389f909b907de35c86790a35047e22a88f1010b21141bb403783da1cb40b78709006e1c642d885ad0b661cdc39d872f071e1cac0fb8729010a0f6c2cd87310d721b0422a841b0fea1a2c47185bd108a23c408f408582de00dc38c85ad0b661cbc0f685b10e6e1cec0fb8729014e1cb427d883d010a0f542288a25005a037c23987310836166c35c86c10fea1a2c47185bd108a047e29b8376810b05bc01b87190b5a16cc39781ed0b621cdc0fb8729014e1cb4384883d07a20f4c08f84ed0e6628940168081010a0054564815f028613742bb880a823f019c2c985990d6e1e744f389b50446054c26e8557158a172404284631592181408f893483ef0e3c395872d10be07dc39a89890f9213e43e583d083ef15640fb863589ca139c1a7873280d705bc31a40378b2607b4396816f0e121af42f086b70f3a0a7c357880d0d9e24844f3855708a2054c0338037128e0f5404887850e5227b403585a915e91e1642f88e70e5e16bc57a45e182de166a0f6c16f0e1207b439785b30e3217843e783c18f3a1abc1e089208bc31c240f6872f0b661c640f4837d0b5e1cdc3c2816f14021a3439a84970e6613bc2cd86b70f3a0a7c2ab883483db0e543c2867902de1c24230878704b216c439b8467119e1a6c59588450aae156c30281ed0d1a24b448484a5169e178416c80710b2907b60f581ed0bc20c8c208478582de1f922ecc3fd00261762265c301105210f60058acc85c321a408b421b8a8e20ba0b7c7090f0a2abc170806114b6052455d816f0e7616b42d584490e321d94357416f8f0a2abc170806114b6052455d8731029a1ccc11b89cf04d605bc397821b08361ca42de87f7083905be0b78785155e0b8452d8149029a1ccc11b85af0b6610f41be8729105a1072170c785155e08dc39584cb0e7605bc17085af0b660df42cb882d8e6e1ae42f3873316aa2bd2170c72b09961cec0b7872f04360e3c3de87290b2e229c35c82bb0fea0b82265c7090f0a2abc2d485ad0b561cdc38c837d0e5e086c26581e9071e1ca42ff86b715ea)) (q (ReplayFast.packedGroup 6 0x1024056861b0c1e014411f89ad0efd04b601a83a3019a0d0c2f2861100a208fc39c40438c5a078c13882030fea16f4066841714b20d0c02088bb0352190c5948043074600d40968051047e08e43ba87530e2a26fc50a877b0346098448d855f093e10143b7889d03d9127e52e8432834710244d6412d8fea09c42de8a590686190c0f1860d0c22185c2f281ab12d6099414884090159010e31681e304e2080c3fa85bd019a29641a188bb03521a34096823f00861dd44ed8874825b078c34687f514b22ca428b862d04e2080c2de80cd068622ec0d4864303e6068c3ba8a23160206ac4b58a1504ca1dc401884a1093e178c003861d0c2218a4096831393ea01420d1c7f504e216f40668a590686190c0f189bf137a17942fe861d0c2218a40d1819b08421fd44ee82710b7a296432181e30746011434680ad01d20c4a096c28f052204b45a44313861a20ac189812c8c131fd413885bd084e29641a1864303c6182241bc99b061920861f388368fab0b3c1dd46098c1215a43464609881224d4091869c8ad306bc56188208a0714442b441a98352140c3ea86090e651f5628181a90c4e1cd4316827103c6125434685d507e207cc2888ad311221fbc08c872d03fe0e54020860b0e5d18261f885d08a071cc43fa8a590a5a182428189290c121fd413885bd082e06a431681e31176080c02087d50a0608dc3f981f3076e0fe408c872d10b2116446e87348fab09c43fa87d5106b25e439746098fea09c43ea872f0fea29642d78b288627008c05641a9906a1fd42db81f304b20c4c39581cf0c5a09c40f185d5123206a411b86090db120d63fa85b707f6224a2d2c5a5076e08dc472482d8082080c09a8942904312b44cc4819884e167a3fbc2b114d51fa624d87d783de17fa200c1bd01b20082181c40110f60ac423f830312e9023653f808c8fa70e1c22089c280db01b403487948f9b299c4ba47c585b223aa183c68f0cca0c1c25c47c389e212fa0adc02b02b62baa3d9c27712fe27120d1c0510002068a3d5c2e30e511e965268a63160d1e1636688f10bed169e2ea83f10b4d058e12781628e9711c454244d388e629c20e5c4d30396133a122c245139d1d0e12789ce816f00741c3834b138500ee28880b7153200ea04fc055013d1c861c48a808df3109c47b43af958a136c17e83ae8dc30e3c15d8a0286cf16141b385708033108400c449183d62c221b5c2490dc102061eb83d301020daa17dc2fb05fa1242370c0830fe11b462348a428d5b0d2c16a46a3904e157c42946a18b2e1fdc4ee469387ce1e32339c23b03c2279a31ec55f0fa50e9e25783a681db03b42e646318516035a313c3f10f89002607f80088a5314a411a45eb8baa286a2e8c5030f85114e20d84531116283a023c3df1532069c08c80468b471154362425384a6073a1d2c137074a26f22a9ca6515a205844c644fd89da10743d986b089bf10c4243c0490d490be62cd86b90fea10bc17c83410b7110f62f787910f45104e22f80e509010066332801913e5046e12483eb02350e962c785930749051602f8553097e0b441648021028a0152046c08d007d071e1f983b712b60152059c93d038d016e2218b56801f016c00740af8166003a046c0af001d021e043800e80ab0154007405380a6003a017c02f001d0026004808c87ff1b7437089f50dd50fee3de872e87db10842f843a19042142a1a7c509069d0c3e3568a53001d02d605a800e85ff0e3440142f9871a22942cd429d8b1e16e41d084b481272114049424b872a1274368417f80c22bea0bec4fd080d058e03089d681cf0fd446d40db92961daa05bc3df034d013e045818304aa013c1fa801507be13fc06d89d301ce02da08ecac509bd02de26e8557016d039e27f824b01cd036e027818304aa054c0b286f10b560f7c1f8873b0232036c38487370db21cc439684590d46233c2fb4119890e1c2206dc3df07e229d2027c04f0aae261412580b78b662d9a027c183130a092c11b898709fe095408c816302fa00b420384dd09b6054c0af817905de003c05b804f086e11bc3c2404f8b561cec06d830f0b0e14b42d9837d023a1c844c0804e823b0df4366863902fd036e00780b7076a0ee406d8b05023a16cc209829d020905f617984df02fa05be1c0831a8233060c0b78163023105be4c2824b130e095427f803b08da10dc4b84119830613fc4c2824b0b56261c12a873b046e137426d8179023200a417f8af10879046601687cb06d20be446685b30a5a288457983b9082e010459181190d8e076c0b786f684ab0fe412a89848307073c27f818302c620741f6416382c62a421f6c1cf09fe0fec2d983ed005a06a441e89d087db0fec12a81cf07fe0fec1f685b313a111de39888070e59060e1fd81cf0b66155c0c18b6687db0fb40408a0a87ff0ffc4c24407880e20620c1c25503050fee0e783fb0b4617444b98abd08ee2b122e8c1cf0ba20fec27f85ab0fd21ccc39d89b70d9a199c39886f10e5610a431345a38b66073c2e883fb16660df445f84ff0b56054c3f4873b136e1b3431c870916a61bc2073c0e70bd6213a1fdc5d1039e13fc2d983fb002a168c125816501ce213c4e985eb837205422d1c6f106fa1cac38485fb0b450fee2d585d1039e16cc2f583fb0f8917ae399873b136e1b1c39b84970e561cb41c686b28ba3) (ReplayFast.packedGroup 6 0xbca026c73108520e3c22a804d04b2021433b85cd0b922114477840b081a0d6c054825d0f2617fc29082a714ee12842ee4085805e1cc421486630d8e16f4591826b015501363988455071e00bc1098429009a198c36385bd04d6021437880ab848e1eb2042c73108521b1c2dc839f0b7a06c4342866308aa0e3c01789230a1623e4126850f0e520adc24080e51221013633b85cd0b922114205840d01d20d6c14b402f873e1cc4059873108aa0e3c0428429018200bc1d482b111c22caa017c731009a02140608455071e0e7c21484f10b92155c48e84dd05b2068c097802f0a5a227c3e1402f88aa21142e485cd071e10a447184bb0ce21b34363835b0cee103407487930c3200bc35783ab006300c405f80aa805f155c2648455071e1c2c387858d075229dc01782b3011614842ee89c10dd9030622a838f0852198c33386770d9a16e42de81b1081a030420583390b9a172442280e906b61e8a042c731073e013404280b38e5e16cc1be85cd0d022d9c21482ff0d8e1904366862f0e32073c38484f701162c8437880b30f8217ea042c429071e115439987291186198c33286670cee1a1c366840d090216e42de80e10362021217fc39f0b7a073c2d9808b16410b5e025801883db16c459540658fea2bf2026c065009a1ad4203404d85ae1cc40f685b30e5e019402687330e6a125454c838f08521b642f0870885af0e7c0f685b30e5e0e3c032804d0e6210a40b589df074228d20f6c731073e1c640f686c508aa0dfc39741ed8e6201944f886cd0cce0e7c0d486870cde07cc28a84290d021abc3118b0d06061c3a032c39f00ca073c04586f080cb1bc4398872f08aa1ad428a84290fba0fa436c870905fe1cb2026c545009a1cc41cf84290db21c24378808b039e0c2416b868100ca1cb2026c4a70e620e7c2148407009a1cbc1c784550db2142c384804b0cc6199c0f085770cee1b344d085c90a3207b2203c1f30e6210a4340863486ff05f40e743618b5a1cea0cbc00b0e75064e291852506420c8c18f8195032e064c20385ff0cc60dfc2ef842306c10dfe4b4837e880f07c412d85dd06ff173c232879286af17744b485ce85e716bc0c141b993d217d204bc3570f3501362848407012d0116022804d0f41063e124807b0461058e009824f0f0e058a0b7c8870b3103ee179816e81e703cc07d80a0813f004c124837f00420d8c161818f02ba01ec04f418f831a06e40c7437f85960dfc18e40f9920a20fc23c80f90141027651584570ef101e608980790139010e277804281ef239c45787c909f215ac1e840f5951a03dc07a822e88af2d944d342998ca618120cfc02d053225b422b805901b2067c13444578f4a267c2948300884f19642fa4409828227ea1ffc00f076d0d56168835487f7205c1dec5070747090c54e4399840e13121cbc83d158a29e401643938a0a257a1afc3f70779080e0a68243040628ba1aac549098d0d460678432868b17a45814343910608ba189c5370a6a17d216ec8f507a90196397866d10621cd439882dd00c90c3620d873505ba1bc217fc39500de27f4418806485bb07841ca88dd112e09bc33784950fea19e40f640258d120092137c39508ce1a3430382950cde1a1c44b802480cb19ec366840d08161abc03241af85761efc25a81af0275098628882510b4d097e54185ca84830b2c1a840098462002411640b7876a02dc16a4025908a19340124239846e2a7210ec47115a1080e2a488fc83db106c47185bd081610340d883390182288a0f5c1eb12a906ae324893f00e20bfc2e68845043a25320d1c4c305521ee209ec42f121d04b6121835e815b13b42ce40a580c2296c0a48aba80a30b0c1da40438a7e19f42b285af0a560d14549893880730d54240403580422a54409402385c601bc11c879d0c92294442e89b305ba115c22d4007904a152c58b40018fea001c4ee8000800f01443fa8271035216f452c852d006a190c31681e3000210b4061826f084e098434e8237047e0e4c397828b02461b64395873107e624943968007014a1cca000c7f514b209c42de8343006a06bc32181e30bca15a430e868d00720a44021802300022d3201cc7f504e216f401a8643061a20ac0918409004700d43fa8a59035e09c42de83430bfa18a42fc86210bca187432181e3027a21940cd8039015a008c0748836814b20b43054007835e190c3fa8865095a066c346862907320e5c0034043806a1fd452c81af04e216f41a184270c1217e201ac62d03c609c410188bb0c861fd452c85bd0686033402184a7006a02942f28a230c3a1844028823f0d1a147c12f826501d200c418980ac814b18b40f1827104061fd42de80cd14b222ec32181ab12d609940748031014a10843f180ad0c3618fc096828d048104b631681e304e2080c3fa85bd019a190c52c81ab04ca00c44b580e9014a108405686190fc60e7c29b88bb0b6e08ec09681a30dce16bc1ff41a3873e16dc0d183fb0e6e205450a89690e5a254439a41a388520e7c14585b70eda28544b48b131542254458a412d84761c22052c62d03c609c410186430fea29640d58265014a010c29680411176014411d823f0e121cac28384c1097e050c164803f00f61b62028c1a90e7100d631681e304e2080c3fa85bd019a296445d81a90c860e8c01a812d0a6e06ac4b5826501d2)))) (q (q (q (ReplayFast.packedGroup 6 0x144c0c28013011e0e2435385d3005a0dbc1b68583124e06fc2448541109502e6568898d02c2020c12482308017002c05c425180162cc2126c00b0e71091e00582568467002c38a422b8016175a110c00b0f0507b60058402834f002c3b041a580161d4a0cbc00b0e0505f600586e8823f0c9c2074119801e0ffc35683b8821f13b415d88a6809f013c1f040b38932126c1e440a98a262d02051c00b155e1ce2050cb2904b902761588a4e80b321f4435404987520eac02489d4809f27bc1a5874314b611245168a9a808f0a2c1fe83eb08ed00be1f5872d07fa1cc44048a4a8047004c51b811b030a008c023815d005e25dc0508029021e28c41c28352805f01fc01740478026063411986bd028600be01688d500f5008e0c2801315aa00b44bb838106c608ac18d82a9031a050c03d400b80161cec017872b00b22ccc011800b0e76011c027405980161cec02c809d0de1013e027802313a1022e2d5873a80b301642b782510166022c0278681014600541fd808b00461b142e687350e5a1ca4399828b05c613a43ff89bb00ce054c08f83ca8147008c04580a904a61cbc22a86c5009e028c02c40db8b561cba059c5110fe502a6398804f8166065a011c04f004616b404e873a809f013c0cb802f0e560984378404f809e1a0401181ec809f091c0548b610e760f7c0d3804f16dd02a61ef8a1880b3002c054404f804616c404e8a8311421bea01dc72d112e1b62011c08b0b5a013c0be82470c4e091c27f87ef07be008c01d89a3107a16cc512844f005a0b241a9805902be050c5678a8a80b30164046404f8b62036c027824709fe06942d083f10441036e1238255004616b439d84ff034a16841f881190e5a1bc40118681048e09542d8870903c2036c39b85c90f0a1cc206dc6391062036c0a98ac705b223ac5b741a5848e189c2d981a50443091c12a85ad049a054c34084ff044109362d8873b0e5e2ca412e86cd0c72008c08c870901b6078437841a58e5e091c12a80230e1216b439d868109fe16c44d181a5049a054c39881190de2078439b872d0836036c31b851d04dd09360578a8b123e15cc26c42238e56106439840db84462ad4396404d872a2cec1e340238b660d84011824d1666091c2d888b30d022ca439785c90b9a036c145841b0b721ff4366806704d1008e2d8824d1666091c1a780230eda1dac45883df166d008e397845516660ef4011804c84d320c42f9872c84bb238c398424d8a06091e2d680a981521cea09bc59b026e093412385a2849b1adc12685ff092a1cd2126c39b073a177422a87eb0b921cd42af89690e31091e0b284fb08aa088631985c8818f163c257883880731ae43fa85f70b91005e0d886450cbe1a7c13d80170196031c29e83b1057600e2109c28b158107fe29b82731201075632d84e7046e20cc26841d393c22aa2008c60100220c2a028c05107fd073e0f089e083830e2428285828367149429384a3066e0d64213832483531fec1ff4199892a1a8c21e416387ee058c3e84183931a2b420b9c123033104262cd86b710060be43d140ff83c2166c35b879d13c21ae431687f50d1a1ecc4ee822101fe1b7c17c85951372265a07fc59b0d72078402581090d4902be27988230a7e13cc411882503060b3c2a389a3036622140b98a25035202bc07f82ef00b21f5421f85b481ff13cc16784c310462d3c563857511fd02be2d981a5055e0164057803f01fe09a20d4cac5109106961b48330830703640e087d482e7074c0d2415784561eda0a5c14309ea29ea0a2c4670ded04be2b28586804b20440608024824f05141db40c58d120312084c431085e18b433283ad040207fc1d3812704ee27ac2fc40e987c60bd427c887108c6021c1eb40e7829603961f78a9512b9017602e87ba81c30c7c20f840a81831b043458412817f0aec27e409d81661cd4011809d0e5a00bc39580c10e62011c2d880bf0e6d03060178ab10e5502fe46f8b6e813b00bc395802307ea22c4059802f0e56008c39a873101ce08dc017872b0d6a1b643848459104e21142e488f10c020d3c399809d0fea23e45238874813b01bc31b866f14a2133448140238e6a00bc39580b30e52008c1ef86810e5a0b8c04e8719035219bc1e5864b0d8902765b780b3005e1cac01183df0e5a1a041fc86d90e521cd439881f3141e114c186880712a219bc08481a9108a0a5a011c729005e1cac39a80b30e6207cc2888a5711621b6408c870903c202fc20b842b085a0274340872d05c6008c474863b0c56055c14a85a504ee209c3d140bf817e1cbc458802f0e561c240f080b30e621ca42888a570db21cd40f9811901821a0439686c505c6008c47485b10c761b1c34281570e6e0a542de869106ed03062d98046817f02cc458873108aa07b436240b38a0602a6017872a810b1c0402586e6805f021401785d5119100ce01684710065023e089807f01410216017808f005e1754383802f0baa02142b683e5015202ae2d7872e810b00bc5698085073e02ac05481830e5d02ae01783e514310216017808507ca1742042c0ab010a1cbc01781d5015102ae01785d511b10216017839f0b661c640e780850baa224448c80ab0aae0a7a055c4f1151624740b981a281531bc436c84210e5a17c438440858bd600ba026c5c90b622a0a017c02f073e013439781cf10b2) (ReplayFast.packedGroup 6 0x1faa004c01d050a0a0c01a801d1392112c03d8281049a00242e980db02860f6c2cd86b70c92040c39987290db21c64396828f072a200c036410b83e2096c3da832306421e52036c5f311d61fa416d806c8207119c396403b8e121cc42cd887d007503f62d1873081ab1a6c2e484550eb102260448730817713e4367409b8d821a2c35c868f08aa030439987370b9214c408586d8803b16a400e408988aa2caa00ec0db006e007439888a10aae284c58e401d803a00da043c7eb08ce1d62030c061020501ee4e482810aa20b441cc83ba80b306a4010401d8f1e153c0318b2c801303f422580bb054208dc2d6800901b6007403d828b00b101ee1178319011200b452981a9001e0ecc1e7832880b31fac398401d803a021a004c2370542093403d80bb01fa002404d812d08ee0a2c117806700b2036a04dc8d30fe214040ab40598d021ccc396873500b2242a004c44b03da00240d4407b81fa112c05d82a1046e05fc030824502820eec163807b007e035404d8175031d040e165835e81fb08dc4e4820b0412018c0a480208177110c11b85d30176272410585c500c6153a05dc443163e16a406d85d3054208dc1c3854d02860f6c05d8103055a00aa05dc5d30b8a05b401580bb0ae2076453e40bb8b0606042c4400982ba0022043c3b707760b1c204830f010e03f405d803e8543028c22487a9046e274414089ce844f0934399841d0e5103c60788a40831310845308228830f061c0c48513002901de3d78605044e184c03b429985fa136a14ac3f7076908b61f3822c82f70f9c4c6817b05b908b64c68b58833f12d425e849b035a04ea0bdc3e708c505de1ca869b108a1b4417489530531059e3c584f515e212fa07acad100e20f6c44e84d312b60f4c54683010706122a072c23108e22634239807107b622741da895b10520394583816704c22bac0a3819e813311c40dd402b8ba616b415083830056090c116822f01ea0d9c1b28177013103d6121838302f605c414a809993f6123c244809901e908160b085d31392090c1c381d1045906ee2e985c507b629bc1da80d901ce20a401a8389062206ea073ca6f01b20f6c2e983d70d26039c4cf4103841a03d4247810304d105b61028766805f0f6c07b83b509a600b45628203072e05b44b784e3016e264401788ca855b0e0c2b584fb0b050a7e3eb877c840713bc1cb41fb83f6080c010429587060dc42c141cb8946072a058c0b1008d075e15687da8397129402241bf84620f52077c4450235039e0a189c881cb222458d8930817314b45a8409f8a0e2312047c45516dd01fe406879280e3039c072854b072501ae03885dc805f29940eb806a80231bc4011800b047e1b6400880b90e590046011800b00fe1cd4378823f0db20a5411b83bf00221ca428980130bb20ff41c4831d14620dbc17586d3011e06fc158873b01de00bc0e5809f152a2bb20e5c72b0f7a1f32017c3fd00260c740e5829f0e5600844ba82cd005d03be36c838907fa004c289831d08c20a7c01080ef059a0a9e2738732853f0454101848a83970ff404f81cf15d903be23085970d7203b60008b6f0e310046011800b00fe1cd4378823f0db20a54275847d0b2e1afc35b86550d321924077858f0d46072c008846901da2342077c4eb0d76226c16f80ef09aa004214ac2d90d2617643d5872c84f71cb4395838d13c902ce2c780b281271164049426f8b220e9a114c38f0fd9055e114815684d3101423d4261880a16d212bc4050659095620283348177101405d40b5816a1cba129c43f0e5d02c6058872e847711bc397423188da1cba101c43b0e5d07ee21c872e839f10dc397418d86561cba059c5910165061611d81ce82b716dc519409f87ee027a0a1c01d0fa500d61f780348237141c1a940e1871e0382083c505040504164c682f681f713e407d40f3804e056a054c5130309022e2398820806f00dc126407f846e002c378823f0db2022c03f87f08117002c041cac51425008e00586f100461cd40b2823f0db2284c1b58ac50d02201435e40258b522caa011c08300461cec46e89168047020c378873100461ca427585970d7208fc2db80010e322acc01240838de2008c39484eb0b2e1afc34c86b90cca08fc36c800b046e1144340893101061cac1ec82d9011602a439d87f903f60eac118858f116902a601184510de21a04005823f0db2020c1ec82d90e5213ac2cb86bf0d321f6448b408b8e561cc4111842901161cba023c4150e5d008e289800b0de208fc36c811b046e04140b0815d0046019c03f802d00f60bac00984c907020c5c05482c5005f19d439986c110d5008e01186f1001608fc36c82370052004c4bb8047045d008e082800b02c200b400586f1047e1b6408d872d046e03cc39d80230d720004083829b0e31008e4358733005e008a083c81b00150416378823f0db208dc0058231030a004c0c6811b0992019c03f802d070202a433a86c1020a21ac39941058026050c03d82eb0ead02a6340872d127e02a41fb872a81f32b145a240f3801608dc07987670e6901d6275888f05c61adc324869500ea157c2b0891281e71cc445c8916811f144c0c28013011e1cc408d80230e5a03e4340873310d61adc36086490d1602a41ba8381090600b4083807f15aa03cc08240a98026144c054831b00520b6444a8976811f)) (q (ReplayFast.packedGroup 6 0x2b402486b90e4e19941148b6e80df006c07486fd0dea1bcc27685970d721a3c50a806d80121bf43828b2903b6176a00dc24d018e002c02a801b0dba1d24386806f0b361adc32485f30155006e004806d018e002c00d80d50eed006e03680c700aa002c05b859b0d721adc3fa879d0c9227744df801b00f7012c03d401b8dbe1b5417c801b01662d1a03dc00b0b361ae433289f3015501b6063805500161bf437a86f700f61bb42cd801b0d6e01b405540d58dca1d6c388838d00de03fa04dc59b0d7218b4332804b143a24dc1d6826f0135031e1268a150de21cac008859b0d721fd43998665016e26fc36c872d0e6e20041c68497013502de004873a81532dbc391409b812e137c0f281e713a9026603785f28093125c2ce86b90d1e18b41d280491229025e02584b2811711742ad85c881132b8c3cc407783d2125428d89e5090a0e4403b40858ee61d1404289d8810f033c21a407b8dea0e3437b4075871e23ea036c6f50dee11840d5404589d61cf2018c045040212a4063402b84860cca00ec38f0cca0ea415a83ab003a19e434681e90056186c32e8031023d019e2738734809b1594545402b8b2627dc0f540098b52093403680db009a151c01580090e56019c20c8075071e1ae433283a9134a022203ac5970b3613941d1802280db036c01585ad01f90136026824c80bf1a3c02f81390cca125c1d289370d1a079c4ea83ad03f22b72026c02b001201b406d80750e561cc439b8733044e243424b87350b36008c3f5859b05162b04384880f043208540b5804d0e5901d606d806d0056002435c86c10cca19e434588450e561cc439b8733044603843d3847f0182025a036c0db08aa019e015873080bf2184036402b849a16a4015404990c204e449e88628067079c4ea81c9097100ae01585ad0ba6151c06d80090e560e3c01b80330e6a1cdc24e821b0d661adc008859d09d61ca439081df03ba0e240e084470ae217141b88661118100ce2d685470012043444c821b026a020c15880db00221cac39b87190de20e3c0f180330e5a022c36c8b190096263a019c6f111320ac409a8461006619bc47582d90f1500ce1c786650c5a19e448a83ad1176038413681ca805700dc004805f0d86036c2d6872b0e661cd438c838f09ce00ac00886b30f8d00ae0f987350e6e1564004872b071e1ccc36185d300ce1cb4024865b046e00cc39a87330cb608dc273873700121cac3618729057619a418385c10b861a5c01581d5040a2952024c4e70ab20e3c35c86bf0d6e01d434786650c061a3434c87e908a221840f887d915a20b6436c83d303260f8c299872900921efc211813a80cf139c2ac846104960b9c17280750cb608dc1a18067009a07bc0f8835680eb1ae435b86030d1a1fa42e7828f0522042a039c0a9030500ce2a9838907c6134c170803309260c642df81d080db04e42fa405f806e00242d680db00be03a4036872b0e6e1ccc378871900221ca424b81e31451017e06d85ad001201b439587370e661bc438c80110e5a0e3c24b86b303c6118435b84b301c602b402582d900be1ca2036c765006d018650985570d35017e2ec86d880b72a1c37e40558e561cdc399872d0e122d2c378402f84620f4a012c2f50f1226343cb401d871e24ea00dc46900e6265a006c423090d002600685ad0e62002406d84550d8a17242ab8b450b520222004c24d0b5a006c004800d0046007406d80250de21ccc38c81e30e620f742e4855711ce1cd42738495026e05ba00ec009001a008c2d6801b060a166c35c86b70c92036c378808701aa1ccc39881cd0e321cb40f18291141a0e544a9868d0c0a125432982a48007000c15184108037093406d85ad003a00240068023004a1cc407e86f10e661c64394822709da17342d482910d7218b434788a103c62cac39b813706d604e445d801b0135009622a8730803b16a42d6800d01b603542ab80550d8a284c030401b819e14c2006c01d0886174c0128a6f07b6134c017801b001a2a342a3820301321232017ca6f088603a402d874b0376017c2a7400d804a0074006801b87b6110c1da8a6f0b5a174c3c6821d00be0aa4180854f005e1e3a006c009088600941ed83b5003a134c53785d3016e2a3400a800d05522934249810501ce006c3c781510afa16040b0818a80c30154595405b8ba6110c1f78060804b036c00e80550b92155c509802480ab1184396401d8886002400e83f300da174c2d6805b0712124c08a81130a9e1e3c14a8287118206d40de82c30d520d942c4805514e604ca036c24d003a110c03a896100be153c3c785ad0012081c135804107e60df42d488bf001601b4093810d09ca1ec412f406d801216b4221896100be153c3c788cb1256002c16a806d05521bf437686f30dde211c27680670b321e7c49040758b5a0df400e800901b60fcc2218145076e01b62d68009117e174c005804100be153c3c7826b11821ec427289070b090076221801d07de174c030c3891386124c06983b6803b16b400e85d30886002453783db028601842a385c501b210044e187a5021a0e0c265406187b6110c1da85d3016e0aa40fe401d86fa040c06d4009803a2724225824d00120f84030809105021c64396872900da1cc4340880711de20ec362807505162b0439a406d8f520026004803701b616a439880890426) (ReplayFast.packedGroup 6 0x91c0a58a7e80e71c940bd407189de0eba004c24d010a002403887350e5a031c3944071810a00e400086f1016e01c404740098de20024042808f016d002601c800907b6134c01b40098de201cc0428039016e0024047c59b0d7203543954009800200dc065800880bf017c39540738de200e4000808500e602dc0478421071e056436c408f80e21caa039c039000201c4282838900e61764178802d01b21cd405b859b011e1caa06cc53f1571035633282d713e5034e0d280870fc205f2065c44101dd031e27585ed141100261ed83b505a2256c44e80f508e2002441482570a7e159c29581a1160d023e35b8b2b0d721fd44ee879d0d7e1a64384873715ea07840c286510d221aac4dc808f0be901ee03d824c818b1e644f388f308d50216042824c813f1d74365875e80f7166c378807b016d001e003809f038d020e41280d30afd00e61268731016e020c04284c9007102fe18985f5084a16e2035c49100d500e62cd841b0d821a2c40884550b92211406089450ac600e4062408f926e055426b4083849a1bc405b80830e6216c40478b2a80030004126400980120392059c00904c102b600487bc8153002406e401f8012007a050c0090455021e0048220804b00243b1400b80121552000c733004a1cd400586f100121cec00084e70b321ae43fa88f90e61000639884e70b321ae43fa84950d1e026c35f86990332000422f88dd010e1cda005c0b70016028427385990d7202a407686f08153139c2cc86b908fa0e7c04b86f10e3207d45b640a1804a1cd204dc53b0b7606b425b409789ce166435f86990d72024c13a881881271fd44be84e7092a1a8c2f7843d12362812043c5b10e3100960128085816e2dbc37880838b3601ee35c80010e31016e1ed807a804b1ccc2cd8009016e1bc435c86b70d821fd434584fb004a08ac12e80a10a5a15942c1837514d21cc2012c47d00160e7c02d802507b601ec394873709da07d203dc4fb08c6159449c8379115625244c68a7f07a9016e3fa89bf0df2192403d85b90e5a109402d83950d36119c07881b880f714bc02d40658e52005c396405b89920156396804b8c920e54230869b10061b444228562804b13ec1f78389062a0d1c0258024806319241ca803101e2119a025c7c914fe2b12024c0ab165100ce14689e703a500c600b89e90d35008e06784b7067e06b421940178c920e54233869b0da20b7c0e6856280170934395800b0046002400580170eee2b7c3b4804b0df9005e0058017006602dc01884ed0e5100c62cd86b90cca18b43fa89bf00921644018403380121c1437d86f30852166c44684ed0576043c35c86bf0d6e1b040608b290a7614e42cf85930cca1a643ce868b07622514065843d0bbe1bfc3c989e1142a1bb200bc00b00461cac004800b002e00cc3bb8adf0ed2012e30f859b0e46019435c40338016166c35c862d0fea199400b804b016e26fc019803100ce0122025c00b0b361ae431687f50cca005c05b8adb137e2ca44ef804b00622a94396404b8012166c35c866513be1fd44ee89bf03ca079c4ea81c4809301542cd40338012166c35c87f513ba26fc33285910b2607940f3803313aa139c58983a88063163c24d8499027a00c200bc0090e0a1bec446859b00121c1421486c10d16251435c87f50b7a1afc34c86650dfa14ec2978b290182024c37b89df00b61bfc524843d0c02260c00b400b80160932019c68f0cca1fd41d2868d137e2774019400b801601243a6800908fa1bd43aa874f09ce02a42cb40498012002c378807b0eee1dc402580910022166c35c80010091012e00487770dca012c5a1408188422dba025c6b900021c8c332804b13e62dba03dc6f10022002c05b806700f5015635c83a500a901ee2cc86b9074a1cd424a80558b2e1ae43fa89bf0d1e1a8415e85f5126e27940f389d506ba28e200dc0550b2d002e126872b016e004400d800b0122017c055406d8aca02ac3e2885680931c8c00c8b6e8037002c3788011003601241f3809109f6020417d81bf00bf166c02ac0190d71012600483e70eee2c2c27d836b02d6020438b874705f62d7c0df401b816e2ca4005805502ca020c48086bd05362c82005c24d0e560024036804900be002c3bb86e509c2267413885b10e45002e00d805f13be01b4024800b010a01ec36d80ad0d72006405540858012277c3758747009602b435c8665045202aa02fc00900da0124005805f0eee1dcc37287111652012c2cd89e3120215dc35c86b704ee09e43fa862d0c061e745818651079a19cc0c285fd0bea27a431485c902e606ca02fc06d0092006c00580871652166c48086b904ee09e434786650fea2c0c544842f046217d43cb809b010a1b6c276805e810f002423e87170f022c2c37581e10096025c1c782310f2e1d1c27680ad0d721a3c332862d10c204e44a0808714bd01b6024800b00361bd4376859b0d721adc34787f50f3a01b427d89ab02a616c453686ee80db00243828b2900da2a24379806f84621e5a024c009003611f4074806f00921d3436e87550e7a215427680a98d7207d4000833d0ea1012650a800901d201243bb86e5165208fc02589e3031202a2024c049165202cc37380bf0db502ce594823f10aa240435c827704f21a3c33287f5010a1944581809b0be9012600487810dd61d1c11f804b09da))) (q (q (ReplayFast.packedGroup 6 0x41de80010b2e1ae400382370e66179c41a402b800202941f7805106e605740a0803503be061a014c2a70e69004600080070a0e08e2007c04f0001001e05b8007001e00a4059800f002200e40038043007e166c48086b70f3a000413584ef00ca00ac5a887df029a0df441282ab0f72068c0388ac5023a1c242c681530676089201fc5e915b500e601f800f0072001a021c001001e02e4003403f8002001c007801109de019401489a30042018c12983bb0592166c35c87f5007e051c51f88d7101500fe05a803f065e011c3e583d102022ce201cc0b3005313bc032804302620132007c00f002200a43f2803396521a3c39b87290e661cac24b85da8053003c059800f16520044014859b12021ae439b868f0fea2c0c01687330002105c1cf84970d62008c158847d04a100a60088029005b1ca427687328053000400384fb077e0e7c3678719001e2ca42cc86b90fea16ec4548273001e2ca42cc86b70f3a033c00384c9005a00a43888b11007223c42ad855d08561e8a014c2730b321ae434780cf092e008c19f88ef011617d44f48028805b00cc389400f801e02ac28b8007142a0df43e7800709921e7423380850e3d007638d871d0dc21c8a007c00f000e02ac28b8a1509f628941be883d005a037c2cd86b90d6e1fd43ce8073101a0e3c2108a8900aa1ccc38484ab0039003e00380110002159427d805b107a26ac455858d01420d24007817902e2083200bc73d002e1d22042c0330e1d01ee00085430aca13ec512883d115616340168057011901ce00384c90e3a00cc386406f88a215fa019c1e9006501960a7800080ab166c35c866507521caa008c07300ca14b402a859b0d721cdc3fa80110b71004e000838907fa1434127801303220c741a6800a80cb0004039800716a20154594859b0d721cdc3fa8b03002302b4003807300ca01bc008407980020e2427c83fd049e004c2ec8ad901f60bbc03d805300f1015600384c90a2e277c2cd86b700aa02aa039c001000e01941c484f907de0c540398b670aae01fc54a814903be161c0db8a9f03ee003a03fc4f9115600f203dcac5156e00b203ac001071213e41f783150aca22ac01e800f152a2cf454f812e80e701a4003407183f608ec05840119202033c2cd86b90c061c64139872d0e5600441c68109108a15740ca81b280d70fbc1c48a271386124c088826880cb01944e8806b00ca001c4ef8071120e23b2038c5e9136d01ae03280710e32001c057837d0e62201c035407181ee001a032c001000e01942cd86b90fea285401589b680cb001c18280af01ee166c35c86c10fea1a2c0388065142a2c0c59485bb0e6e033c38c82730e621a0453a842b108a156c1bd407182c60002036c6cf000101ae2cd86b70f3a1ae43fa87590eb61c3c053897d11de291c4c1828d13c2177c03f406981760002032c00701ee166c35b86490d721fd405786d70dca1b8c36f801112fa291c4c1806d10de17d44f486e680c30bb4000405f95ae000202cc0a5000100de3418000800f000401b837d000e1a0c57a404b87460002024c82f000100de00083bd000d00a62e58799123607fc3894007816e1ccc39a8029092a139c2cc86b90d7e1a3c3fa86990136001c38c872d002206640e1872a800f000427385990d6e125435f86990d461e4435c868f0fea026c36086150bde190c0148719012e001c01b852f0e5a00443c981990c4a09d42cf8417019a030c0648731163e1b6404a80690092164c1e1819b04ca04a440f40498c92190c24a868d0fd204ac4e58263099e171c1e2403d80020fbc0284039851a07a43ce80c4805302dc3998735005211f427385990d7217bc38c8097009200de27385990d721a3c24a87f501361adc45485bb154609d41a882b50bea0a7414f4029816e00a42cd86b90d7e1a6439a873309ce1fd456d87330e6a14ec38c80070e6100a601480b6805f00040a48141152a0162014c71900521cd404b87328053000401483db06e6073c1188b1f076e0ed438c802f006e1d041c4848b0782045a01bc5990d721a3c1ed81cf076a0ac40558b290d86231c25a8088805f08c4269802f007a011c05588bd031a075a014c0b70e6a1ccc38c873109ce21ac35c86bf0fea1a644be8006804f07cc000401188d224ca000c24d00220002012c093001309d450340078fea260c47781988007209447e80208003093403d82590002001c01380090992021405b80030122017a001c003010e065c0be81a5034e0fb4119400380ea00942cd84610d721adc33c86491006012c3688467108a17cc4758003052e01ac3c94001800e009c004808500020184012c075034e009437b86df0e9210840ac4001806e002400084ef103a1e2c124844d11a5001e0148001001202bc4d180270992021401c811b017a1114003824d101e1ae435b87f50de202dc39480650d2202fc018872c805300040138009007200dc038829b005202bc4d184ef023620740b28167088a044411a8101142d01c600080f9001100de0048085142a02ca013c001001201c401380370536035a013c00100720024042808f00e2009c2778073032e034c38c40738b361adc3ce80730aae2d9c31885ca80e7137440e815306fa22fc10f8708804f009c277816b00e501c60388000811f13bc41e80af07b6118c038802708e6134c11683d5002a) (ReplayFast.packedGroup 5 0x14004c0070b2e1ae43fa8b0301021caa002c05d00b2004400486c3073e003c05180d111521ae435f86b70d1e1fd434c85bb019e1ccc19f809b096e013409081250bfe001423e8023072a027a002c00f01a21ae434787f5014622a4361873108561ccc45485bb019e0e7c007809b004e12dc02d85f9009a07b43278005060a0afa004c0110d86017402c80070026011c02f802b0b2e002416986be80bf1b0c00487710ee62b8446e405d80b2003c00886c300161ccc02e80a31152016c20d83db0e610176009800880b722a42cc84170d7202741da402b952a00aa02cc0111651009e013819e800328ec00040578232000202ac1070001014e02b800080a30dcc000404f96a20002026c0270275011e4d88000807f2bdc0004039804e2a9a019c063000100c61078000804b09f4000401f84fe000200ec14d0001005e0a080008027090c000400f80c202dc005800f002600b400b4013801e002c00b80130051005e00080a501220072007c017005a005c005801f000e16c4007401f8002093c4e7826b005a1fe420d8730803b006c395401780160c1400e8017071e1ccc273806702d61cc422a801116522afc25d87370cde0c8c0bb872c803b024400d8016801f001c12c85970d721a3c3fa800e802f00040b1872a802316c4003400f804e2c0c0ad8adf0e7e033c593849701360ae4323400b96de001a004c0010d92291442140078002001c11b800f0666001c008800f0016005c05180b700b2004c11e802d0011005e00380a309f60f9c36284510525004e00084fb0cfe01e42a18012801700441be800f014227440008017000e028c11b83330fce000427d858d1156014c005801f0511002e27d801d0b16160c0ef807b0015007614c838a802f001c051816b13a100460078007046e1d9a004c0090b2e1ae405580328013003c264801d0b2e1ae435b87f5001200643a4873d0e9a005c018897d017d003e0038237004a0df400789d10022017c38c87350e661c24273849503d209ea008c001014a028a007c001000e028c11b800f07ce0044283814d138e053c02e82110f7602a408a806f0b9900460008007001e028c05b805907ce08f439a87330e56139c00d80390bb2144c03e81be801f0efc05b800f002200fa021c23700bd00fe3958007047a1c6439a87330e621c24273886b0852173435c86b7018211743ce8076801f001c00780a2804b009405b40398e52009c2cb86bf0d321ae432187f50cca1a3c38c87330e5612543df821712fa070c31e8199035e246c00281230b9a03ac133402580020ef439a82a700021cd41de80390b2e1ae435f87f50d321c6401287328073)) (q (ReplayFast.packedGroup 4 0x15cc12080130041003600780a30075000e007800100d2028c03a803a800302dc00c800d001e002c001801b071e108400f80a3101e1a9435c80410fea0b04000401f800a1394025800c80370014022874e8007002c006801d001e001c02a8003014600c4020801b0cd60064395401b801a001c00e80030062015400d800b006e006400284e5082e108423a869b0e920f8c00f88c501e62634041401f801a007400284e50006130c16282cd0062014c08d4003800a13940038025003e000a00dc00f0032003400e800509ca203c35c86650fea1cac00d85bd04d600c43fb84c28037195c00cc01b001900262cd86b90fea199400280070a2e2dbc210801912f627d45448009068212c40d88a22801b00a4002c0b7001a010c002400d8046002c006872a8047001400dc007002b0074283804906aa2094009c033007d00362cc86b90fea1994003825908420e3c4fa801b115225ec26f8341007100261c7800c800b02dc008800900222ca4002800f09f6002c0098023002a009c2cb86b70c9201b400786d90e120264396402789f60f6c231805100ae00bc0af88ab02d204fc0c5898d152a15e42bd84888047003c00380690146034445486b9082e1fd401e85bb002e057c1358031033a00cc01a40138016004459485970d721fd412e40058022) (q (ReplayFast.packedGroup 2 0x152401f8041002a1cac2bb800a8007000400280030016002400680690059003600780a3015a0d12004c0010006285400780a300121caa001c005005a000c000800f00d2028c00883448007002c002802d082e000400284e5001e001c07b8069000600341f78389007a01fc18a801702be15ac12a819d00d6) (ReplayFast.packedGroup 0 0x93405b800700060004027852d003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458733 : (runProg 6 (evenMask 217) (s2458733,get4 s2458733 0) p2458733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h63 h64 h84 h96 h122 h125 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u120 := (R (R (R Z4098 u32 32) u56 56) u96 96)
  have good : Claims4 f s2458733 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1293 u58 58),Z2269,Z3382⟩,⟨Z507,Z1514,(R (R Z2458 u44 44) u64 64),Z3756⟩,⟨(R u71 Z730 71),(R Z1795 u67 67),(R u84 Z2683 84),Z4058⟩,⟨(R u84 Z990 84),(R u120 Z2043 120),(R u120 Z2901 120),Z4160⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1345 u59 59),Z2335,Z3491⟩,⟨Z578,(R (R Z1584 u96 96) u127 127),(R u57 Z2503 57),Z3817⟩,⟨(R u1 Z795 1),Z1866,Z2712,Z4082⟩,⟨Z1043,Z2122,(R (R Z3099 u122 122) u123 123),Z1043⟩⟩,⟨⟨Z421,(R (R Z1400 u20 20) u32 32),Z2366,Z3589⟩,⟨(R u6 Z641 6),(R Z1716 u2 2),(R (R Z2589 u113 113) u122 122),Z3863⟩,⟨(R u84 Z873 84),(R u6 Z1924 6),(R u120 Z2781 120),Z4106⟩,⟨(R u70 Z1103 70),Z2183,(R u125 Z3193 125),(R u70 Z1103 70)⟩⟩,⟨⟨Z463,(R Z1451 u61 61),(R u63 Z2394 63),Z3696⟩,⟨(R u7 Z688 7),Z1752,(R (R Z2644 u113 113) u123 123),Z4023⟩,⟨(R u84 Z929 84),(R u7 Z1978 7),(R u63 Z2824 63),Z4129⟩,⟨(R u57 Z1220 57),Z2253,Z3321,(R u57 Z1220 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1317 u89 89) u122 122),Z2283,Z3388⟩,⟨Z519,(R Z1531 u96 96),Z2482,Z3760⟩,⟨Z746,(R Z1820 u44 44),Z2687,(R (R Z4064 u32 32) u96 96)⟩,⟨(R u84 Z999 84),(R u120 Z2054 120),(R u120 Z2909 120),(R u84 Z999 84)⟩⟩,⟨⟨(R u71 Z312 71),Z1354,Z2341,Z3524⟩,⟨Z599,(R u65 Z1670 65),Z2545,Z3833⟩,⟨(R u1 Z804 1),Z1879,(R Z2726 u61 61),(R (R Z4090 u32 32) u96 96)⟩,⟨(R u6 Z1065 6),(R (R Z2138 u44 44) u58 58),(R u125 (R u121 Z3136 121) 125),(R u6 Z1065 6)⟩⟩,⟨⟨Z434,(R u84 Z1409 84),Z2371,Z3610⟩,⟨(R u6 Z648 6),Z1727,Z2594,Z3874⟩,⟨(R u84 Z882 84),(R u70 Z1947 70),(R u120 Z2791 120),Z4113⟩,⟨(R u7 Z1127 7),(R (R Z2194 u44 44) u59 59),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z1127 7)⟩⟩,⟨⟨Z478,(R Z1475 u89 89),(R u63 Z2401 63),Z3712⟩,⟨(R u7 Z700 7),(R Z1769 u3 3),Z2650,Z4029⟩,⟨Z937,(R u71 Z1997 71),(R u120 Z2836 120),Z4140⟩,⟨(R u57 Z1229 57),Z2257,Z3333,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R Z1321 u122 122),(R Z2302 u61 61),Z3417⟩,⟨Z527,(R u63 Z1550 63),Z2486,Z3778⟩,⟨Z769,Z1828,(R u120 (R u84 Z2691 84) 120),Z4070⟩,⟨(R u84 Z1003 84),(R u57 Z2072 57),(R u57 Z2927 57),(R u84 Z1003 84)⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1372 u89 89) u123 123),Z2348,Z3569⟩,⟨Z610,Z1693,Z2553,Z3840⟩,⟨(R u65 Z830 65),(R Z1902 u69 69),Z2759,(R (R Z4094 u32 32) u96 96)⟩,⟨(R u6 Z1077 6),(R (R Z2143 u44 44) u58 58),(R u125 (R u121 Z3149 121) 125),(R u6 Z1077 6)⟩⟩,⟨⟨(R Z443 u2 2),(R u84 Z1416 84),Z2382,Z3641⟩,⟨(R u70 Z664 70),Z1736,(R Z2616 u59 59),Z3878⟩,⟨(R Z896 u66 66),Z1952,Z2796,Z4118⟩,⟨(R u71 Z1144 71),Z2214,(R u120 Z3301 120),(R u71 Z1144 71)⟩⟩,⟨⟨Z490,Z1488,Z2413,Z3719⟩,⟨(R u7 Z706 7),Z1777,Z2675,(R (R Z4050 u32 32) u96 96)⟩,⟨(R u84 Z978 84),(R u71 Z2004 71),(R Z2858 u127 127),Z4147⟩,⟨(R u57 Z1235 57),Z2261,Z3341,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1328,Z2330,Z3443⟩,⟨Z560,Z1571,(R u57 Z2496 57),Z3789⟩,⟨(R (R Z789 u72 72) u96 96),Z1849,Z2701,(R (R Z4077 u32 32) u96 96)⟩,⟨(R Z1025 u5 5),(R u57 Z2080 57),(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z1025 u5 5)⟩⟩,⟨⟨(R u1 Z386 1),Z1378,Z2357,Z3575⟩,⟨(R Z627 u69 69),Z1705,(R Z2565 u58 58),Z3859⟩,⟨Z863,(R u6 Z1915 6),Z2770,(R (R Z4099 u32 32) u96 96)⟩,⟨(R u70 Z1095 70),(R (R Z2167 u105 105) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z1095 70)⟩⟩,⟨⟨Z454,Z1428,(R u63 Z2388 63),Z3661⟩,⟨(R u70 Z676 70),Z1746,Z2626,(R (R Z4019 u32 32) u96 96)⟩,⟨(R (R Z919 u3 3) u20 20),(R u7 Z1973 7),(R u63 Z2817 63),Z4124⟩,⟨(R u71 Z1155 71),(R (R Z2222 u105 105) u123 123),Z3317,(R u71 Z1155 71)⟩⟩,⟨⟨Z501,Z1500,(R Z2433 u127 127),Z3735⟩,⟨(R u71 Z721 71),Z1784,(R u120 Z2679 120),Z4054⟩,⟨(R u84 Z982 84),Z2022,(R u120 Z2894 120),Z4153⟩,⟨Z1277,Z2265,Z3375,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1294 u58 58),Z2274,Z3384⟩,⟨Z510,Z1525,(R (R Z2460 u44 44) u64 64),Z3757⟩,⟨(R u71 Z732 71),(R Z1798 u67 67),(R u120 Z2684 120),Z4060⟩,⟨(R u84 Z993 84),(R u120 Z2045 120),(R u120 Z2906 120),Z4165⟩⟩,⟨⟨(R u7 Z295 7),(R Z1346 u59 59),Z2336,Z3501⟩,⟨Z579,(R u1 Z1653 1),(R u57 Z2505 57),Z3823⟩,⟨(R u1 Z798 1),Z1869,(R Z2721 u61 61),Z4083⟩,⟨(R Z1051 u69 69),Z2124,(R (R Z3100 u122 122) u123 123),(R Z1051 u69 69)⟩⟩,⟨⟨Z424,(R u84 Z1403 84),Z2367,Z3591⟩,⟨(R u6 Z642 6),Z1721,(R (R Z2591 u113 113) u122 122),Z3866⟩,⟨(R u84 Z875 84),(R u6 Z1925 6),(R u120 Z2782 120),Z4107⟩,⟨(R u7 Z1122 7),Z2185,(R u125 Z3194 125),(R u7 Z1122 7)⟩⟩,⟨⟨Z466,(R Z1452 u61 61),(R u63 Z2396 63),Z3707⟩,⟨(R u7 Z691 7),Z1754,(R (R Z2646 u113 113) u123 123),Z4024⟩,⟨(R u84 Z931 84),(R u71 Z1991 71),(R Z2829 u56 56),Z4130⟩,⟨(R u57 Z1223 57),Z2254,Z3323,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1318 u89 89) u122 122),(R Z2297 u61 61),Z3390⟩,⟨(R Z521 u67 67),Z1534,Z2483,Z3762⟩,⟨Z752,(R Z1823 u44 44),(R u84 Z2688 84),Z4065⟩,⟨(R u84 Z1000 84),(R Z2059 u72 72),(R u120 Z2910 120),(R u84 Z1000 84)⟩⟩,⟨⟨(R u71 Z313 71),Z1365,Z2343,Z3563⟩,⟨(R Z601 u5 5),(R u65 Z1673 65),Z2547,Z3835⟩,⟨(R u1 Z809 1),Z1880,(R Z2749 u113 113),(R (R Z4091 u32 32) u96 96)⟩,⟨(R u6 Z1067 6),(R (R Z2140 u44 44) u58 58),(R u125 (R u121 Z3137 121) 125),(R u6 Z1067 6)⟩⟩,⟨⟨Z437,(R u84 Z1410 84),Z2372,Z3613⟩,⟨(R u6 Z650 6),Z1730,Z2607,Z3875⟩,⟨(R u84 Z884 84),(R u70 Z1949 70),(R u120 Z2792 120),Z4114⟩,⟨(R u7 Z1129 7),(R (R Z2195 u44 44) u59 59),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z1129 7)⟩⟩,⟨⟨Z480,Z1481,Z2404,Z3713⟩,⟨(R u7 Z701 7),Z1773,Z2655,Z4030⟩,⟨Z939,(R u71 Z2000 71),(R u120 Z2838 120),Z4141⟩,⟨(R u57 Z1231 57),Z2258,Z3335,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z1322,(R u125 Z2305 125),Z3425⟩,⟨Z528,(R u63 Z1552 63),Z2487,Z3780⟩,⟨Z772,Z1836,(R u120 (R u84 Z2692 84) 120),Z4072⟩,⟨Z1013,(R u57 Z2074 57),(R u57 Z2928 57),Z1013⟩⟩,⟨⟨(R u1 Z376 1),(R Z1373 u123 123),Z2351,Z3570⟩,⟨Z612,Z1695,Z2557,Z3841⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1903 u69 69),Z2760,(R (R Z4095 u32 32) u96 96)⟩,⟨(R u70 Z1086 70),Z2158,(R u125 (R u121 Z3150 121) 125),(R u70 Z1086 70)⟩⟩,⟨⟨Z450,Z1417,Z2383,Z3645⟩,⟨(R u70 Z670 70),(R Z1741 u66 66),(R Z2618 u59 59),Z3881⟩,⟨Z898,(R u7 Z1965 7),Z2797,Z4120⟩,⟨(R u71 Z1148 71),(R (R Z2217 u105 105) u123 123),(R u120 Z3304 120),(R u71 Z1148 71)⟩⟩,⟨⟨Z493,Z1490,Z2415,Z3721⟩,⟨(R u71 Z714 71),Z1778,Z2676,Z4051⟩,⟨(R u84 Z979 84),Z2005,(R u120 Z2887 120),Z4148⟩,⟨Z1269,Z2262,Z3351,Z1269⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1333,Z2332,Z3445⟩,⟨Z574,Z1572,(R u57 Z2497 57),Z3803⟩,⟨(R (R Z790 u72 72) u96 96),Z1850,Z2703,Z4078⟩,⟨(R Z1027 u5 5),(R u57 Z2081 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z1027 u5 5)⟩⟩,⟨⟨(R u65 Z396 65),Z1379,Z2359,Z3578⟩,⟨(R Z630 u69 69),Z1707,(R Z2566 u58 58),Z3860⟩,⟨(R (R Z866 u2 2) u20 20),(R u6 Z1918 6),Z2771,(R (R Z4100 u32 32) u96 96)⟩,⟨(R u70 Z1097 70),(R (R Z2168 u105 105) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z1097 70)⟩⟩,⟨⟨Z457,Z1439,Z2389,Z3663⟩,⟨(R u70 Z677 70),Z1748,(R (R Z2641 u113 113) u123 123),Z4020⟩,⟨(R u84 Z925 84),(R u7 Z1974 7),(R u63 Z2820 63),Z4125⟩,⟨(R u71 Z1156 71),Z2250,Z3318,(R u71 Z1156 71)⟩⟩,⟨⟨Z503,(R Z1502 u32 32),(R Z2434 u127 127),Z3737⟩,⟨(R u71 Z723 71),Z1786,(R u120 (R u84 Z2680 84) 120),Z4055⟩,⟨(R u84 Z984 84),(R (R Z2034 u8 8) u56 56),(R u120 Z2895 120),Z4155⟩,⟨Z1281,Z2266,Z3376,Z1281⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1306,Z2276,Z3385⟩,⟨Z513,Z1526,(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨Z735,Z1799,(R u120 Z2685 120),Z4061⟩,⟨(R u84 Z994 84),(R u120 Z2049 120),(R u120 Z2907 120),(R u84 Z994 84)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1347 u59 59),Z2337,Z3519⟩,⟨Z580,(R u1 Z1656 1),(R u57 Z2506 57),Z3824⟩,⟨(R u1 Z800 1),(R Z1874 u5 5),(R Z2722 u61 61),Z4084⟩,⟨(R Z1053 u69 69),Z2126,(R (R Z3102 u122 122) u123 123),(R Z1053 u69 69)⟩⟩,⟨⟨Z431,Z1404,Z2368,Z3598⟩,⟨(R u6 Z644 6),Z1722,(R (R Z2592 u113 113) u122 122),Z3868⟩,⟨Z878,(R u70 Z1938 70),(R u120 Z2783 120),Z4108⟩,⟨(R u7 Z1124 7),(R (R Z2191 u44 44) u59 59),(R Z3210 u122 122),(R u7 Z1124 7)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1453 u61 61),(R u63 Z2398 63),Z3708⟩,⟨(R u7 Z694 7),Z1760,Z2647,Z4025⟩,⟨(R u84 Z933 84),(R u71 Z1993 71),(R u120 Z2833 120),Z4132⟩,⟨(R u57 Z1225 57),Z2255,Z3325,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1319 u89 89) u122 122),(R Z2299 u61 61),Z3412⟩,⟨(R Z522 u67 67),(R u63 Z1547 63),Z2484,Z3763⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1824 u44 44),(R u84 Z2689 84),Z4066⟩,⟨(R u84 Z1001 84),(R u57 Z2067 57),(R u120 Z2911 120),(R u84 Z1001 84)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1370 u89 89) u123 123),Z2345,Z3564⟩,⟨(R Z602 u5 5),(R u65 Z1679 65),Z2548,Z3837⟩,⟨(R u1 Z811 1),(R Z1900 u69 69),Z2753,(R (R Z4092 u32 32) u96 96)⟩,⟨(R u6 Z1074 6),(R (R Z2141 u44 44) u58 58),(R u125 (R u121 Z3138 121) 125),(R u6 Z1074 6)⟩⟩,⟨⟨Z440,Z1411,Z2374,Z3620⟩,⟨(R u6 Z651 6),Z1731,Z2613,Z3876⟩,⟨(R u84 Z886 84),(R u70 Z1950 70),(R u120 Z2793 120),Z4116⟩,⟨(R u7 Z1130 7),Z2203,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z1130 7)⟩⟩,⟨⟨Z481,Z1486,Z2409,Z3716⟩,⟨(R u7 Z703 7),Z1774,Z2661,Z4048⟩,⟨Z942,(R u71 Z2002 71),(R u120 Z2839 120),Z4142⟩,⟨(R u57 Z1232 57),Z2259,Z3337,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1323,(R Z2324 u105 105),Z3437⟩,⟨(R Z550 u44 44),(R u63 Z1553 63),(R u57 Z2490 57),Z3784⟩,⟨Z778,Z1846,(R u84 Z2693 84),Z4074⟩,⟨Z1019,(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z1019⟩⟩,⟨⟨(R u1 Z377 1),(R (R Z1374 u89 89) u123 123),Z2353,Z3572⟩,⟨Z613,Z1701,(R Z2562 u58 58),Z3854⟩,⟨Z845,(R Z1904 u69 69),Z2761,(R (R Z4096 u32 32) u96 96)⟩,⟨(R u70 Z1091 70),(R (R Z2164 u105 105) u122 122),(R (R u125 Z3155 125) u127 127),(R u70 Z1091 70)⟩⟩,⟨⟨Z451,(R u84 Z1421 84),(R u63 Z2385 63),Z3656⟩,⟨(R u70 Z673 70),(R Z1742 u66 66),(R Z2619 u59 59),Z4017⟩,⟨Z913,(R u7 Z1967 7),Z2804,Z4121⟩,⟨(R u71 Z1152 71),(R (R Z2219 u105 105) u123 123),(R u120 Z3307 120),(R u71 Z1152 71)⟩⟩,⟨⟨(R Z495 u3 3),Z1491,Z2419,Z3722⟩,⟨(R u71 Z717 71),Z1780,(R u84 Z2677 84),Z4052⟩,⟨(R u84 Z980 84),Z2011,(R u120 Z2888 120),Z4150⟩,⟨Z1274,Z2263,Z3372,Z1274⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1334,Z2333,Z3446⟩,⟨Z575,(R (R Z1582 u96 96) u127 127),(R u57 Z2499 57),Z3806⟩,⟨(R (R Z791 u72 72) u96 96),Z1851,Z2706,Z4079⟩,⟨Z1035,(R u57 Z2083 57),(R (R (R Z3076 u44 44) u58 58) u59 59),Z1035⟩⟩,⟨⟨(R u65 Z399 65),Z1385,Z2360,Z3579⟩,⟨Z633,Z1710,(R Z2567 u58 58),Z3861⟩,⟨(R (R Z868 u2 2) u20 20),(R u6 Z1921 6),(R Z2776 u56 56),Z4102⟩,⟨(R u70 Z1100 70),(R Z2169 u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z1100 70)⟩⟩,⟨⟨Z459,Z1440,(R u63 Z2390 63),Z3665⟩,⟨(R u70 Z679 70),Z1749,(R (R Z2642 u113 113) u123 123),Z4021⟩,⟨(R u84 Z926 84),(R u7 Z1976 7),(R u63 Z2821 63),Z4126⟩,⟨(R u120 (R u84 Z1196 84) 120),Z2251,Z3319,(R u120 (R u84 Z1196 84) 120)⟩⟩,⟨⟨Z504,Z1512,Z2435,Z3746⟩,⟨(R u71 Z726 71),Z1789,Z2681,Z4056⟩,⟨(R u84 Z985 84),(R (R Z2035 u8 8) u56 56),(R u120 Z2897 120),Z4156⟩,⟨(R Z1291 u58 58),Z2267,Z3378,(R Z1291 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1312,Z2280,Z3386⟩,⟨Z516,(R Z1528 u96 96),Z2472,Z3759⟩,⟨Z739,Z1803,(R u120 (R u84 Z2686 84) 120),Z4063⟩,⟨(R u84 Z998 84),(R u120 Z2051 120),(R u120 Z2908 120),(R u84 Z998 84)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1348 u59 59),Z2339,Z3522⟩,⟨Z590,(R u1 Z1659 1),Z2541,Z3830⟩,⟨(R u1 Z802 1),(R Z1875 u5 5),(R Z2724 u61 61),Z4088⟩,⟨(R u6 Z1063 6),Z2135,(R Z3104 u122 122),(R u6 Z1063 6)⟩⟩,⟨⟨Z433,Z1405,Z2369,Z3602⟩,⟨(R u6 Z647 6),Z1724,(R Z2593 u122 122),Z3873⟩,⟨Z880,(R u70 Z1944 70),(R u120 Z2790 120),Z4111⟩,⟨(R u7 Z1126 7),(R (R Z2193 u44 44) u59 59),(R u63 Z3231 63),(R u7 Z1126 7)⟩⟩,⟨⟨Z474,(R Z1454 u61 61),(R u63 Z2399 63),Z3710⟩,⟨(R u7 Z695 7),Z1763,Z2649,Z4027⟩,⟨Z935,(R u71 Z1994 71),(R u120 Z2835 120),Z4137⟩,⟨(R u57 Z1226 57),Z2256,Z3328,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1320 u89 89) u122 122),(R Z2301 u61 61),Z3415⟩,⟨(R Z526 u67 67),(R u63 Z1549 63),Z2485,Z3776⟩,⟨Z766,Z1826,(R u120 Z2690 120),Z4067⟩,⟨(R u84 Z1002 84),(R u57 Z2070 57),(R u57 Z2926 57),(R u84 Z1002 84)⟩⟩,⟨⟨Z368,(R (R Z1371 u89 89) u123 123),Z2346,Z3566⟩,⟨Z607,(R (R Z1687 u105 105) u113 113),Z2551,Z3839⟩,⟨(R u65 Z821 65),(R Z1901 u69 69),Z2758,(R (R Z4093 u32 32) u96 96)⟩,⟨(R u6 Z1076 6),(R Z2142 u58 58),(R u125 (R u121 Z3148 121) 125),(R u6 Z1076 6)⟩⟩,⟨⟨(R Z442 u2 2),(R u84 Z1415 84),Z2379,Z3635⟩,⟨(R u6 Z653 6),Z1733,(R Z2615 u59 59),Z3877⟩,⟨Z889,(R u70 Z1951 70),(R u120 Z2794 120),Z4117⟩,⟨(R u71 Z1142 71),Z2205,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u71 Z1142 71)⟩⟩,⟨⟨Z484,Z1487,Z2412,Z3718⟩,⟨(R u7 Z704 7),Z1775,(R u120 Z2674 120),Z4049⟩,⟨(R Z950 u67 67),(R u71 Z2003 71),Z2845,Z4144⟩,⟨(R u57 Z1234 57),Z2260,Z3339,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1327,Z2329,Z3441⟩,⟨(R Z551 u44 44),(R Z1555 u32 32),(R u57 Z2493 57),Z3786⟩,⟨(R (R Z786 u72 72) u96 96),Z1848,Z2700,Z4075⟩,⟨Z1022,(R u57 Z2078 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z1022⟩⟩,⟨⟨(R u1 Z383 1),Z1375,Z2356,Z3574⟩,⟨Z619,Z1704,(R Z2563 u58 58),Z3858⟩,⟨Z854,(R u6 Z1914 6),Z2762,(R (R Z4097 u32 32) u96 96)⟩,⟨(R u70 Z1093 70),(R (R Z2166 u105 105) u122 122),Z3158,(R u70 Z1093 70)⟩⟩,⟨⟨Z453,(R Z1424 u96 96),Z2387,Z3658⟩,⟨(R u70 Z674 70),(R Z1744 u66 66),(R Z2620 u59 59),Z4018⟩,⟨Z916,(R u7 Z1968 7),Z2806,Z4123⟩,⟨(R u71 Z1153 71),(R (R Z2220 u105 105) u123 123),(R (R Z3313 u96 96) u127 127),(R u71 Z1153 71)⟩⟩,⟨⟨(R Z496 u3 3),Z1499,Z2421,Z3733⟩,⟨(R u71 Z720 71),Z1783,(R u120 Z2678 120),Z4053⟩,⟨(R u84 Z981 84),Z2016,(R u120 Z2889 120),Z4151⟩,⟨Z1275,Z2264,Z3373,Z1275⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1344 u59 59),Z2334,Z3472⟩,⟨Z577,(R (R Z1583 u96 96) u127 127),(R u57 Z2502 57),Z3810⟩,⟨Z792,Z1860,Z2707,Z4080⟩,⟨Z1041,Z2117,(R (R (R Z3078 u44 44) u58 58) u64 64),Z1041⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1391,Z2362,Z3583⟩,⟨(R u6 Z638 6),(R Z1715 u2 2),(R (R Z2588 u113 113) u122 122),Z3862⟩,⟨(R u84 Z872 84),(R u6 Z1923 6),(R u120 Z2780 120),Z4105⟩,⟨(R u70 Z1102 70),Z2170,(R u125 Z3192 125),(R u70 Z1102 70)⟩⟩,⟨⟨Z460,(R Z1450 u61 61),(R u63 Z2392 63),Z3689⟩,⟨Z686,Z1751,(R Z2643 u113 113),Z4022⟩,⟨(R u84 Z928 84),(R u7 Z1977 7),(R u63 Z2823 63),Z4127⟩,⟨(R u120 (R u84 Z1202 84) 120),Z2252,Z3320,(R u120 (R u84 Z1202 84) 120)⟩⟩,⟨⟨Z506,Z1513,(R (R Z2456 u44 44) u64 64),Z3749⟩,⟨(R u71 Z729 71),(R Z1794 u67 67),(R u84 Z2682 84),Z4057⟩,⟨(R u84 Z988 84),Z2038,(R u120 Z2899 120),Z4159⟩,⟨(R Z1292 u58 58),Z2268,Z3380,(R Z1292 u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458733 ok2458733)
