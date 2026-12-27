import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391811) (lf 286739) (lf 286739)) (node (lf 97318121808009) (lf 125357748158536) (lf 97318121808009) (lf 97318121808009)) (lf 47833655337027) (lf 129757741859012)) (node (node (lf 1450129) (lf 1089543) (lf 1450129) (lf 1450129)) (lf 12282405043) (lf 6375989319) (lf 68726792429613)) (node (node (lf 10330428896601853558792) (lf 15704342535) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115288719513) (lf 135804653084887) (lf 16712130791)) (node (node (lf 14966841503) (lf 126455112319016) (lf 14966841503) (lf 14966841503)) (lf 35738356211759) (lf 123709890928845) (lf 3383707))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 3288703019) (lf 119861129461846) (lf 3288703019) (lf 3288703019)) (lf 1646665) (lf 1108016365720846502)) (node (node (lf 1220629) (lf 12885991488) (lf 1220629) (lf 1220629)) (lf 103916265447573) (lf 53331750412361) (lf 69826572574823)) (node (node (lf 7969822190145161560200) (lf 12483436602) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9150449853405433594024) (lf 123709622509721) (lf 1040509)) (node (node (lf 123708011454617) (lf 128654940913716) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309471) (lf 69825498701855) (lf 3293455))) (node (node (node (lf 7379454313395251101828) (lf 3514795) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288719399) (lf 139652607492186) (lf 3288719399) (lf 3288719399)) (lf 936859236700815496) (lf 7584129097)) (node (node (lf 117108525703317) (lf 15704563818) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 8855378520966094717072) (lf 140203907735727)) (node (node (lf 6241394717) (lf 16107315312) (lf 6241394717) (lf 6241394717)) (lf 855787295844155546) (lf 9150593986187843240088) (lf 17114783935)) (node (node (lf 125905692598437) (lf 136351656640566) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779502624) (lf 140202699612367) (lf 3195163))) (node (node (node (lf 1433745) (lf 3473785) (lf 1433745) (lf 1433745)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497029) (lf 131407411962027)) (node (node (lf 100615985504407) (lf 12080701492) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136281) (lf 121510599237829) (lf 7583965233)) (node (node (lf 2214846487) (lf 125354526933016) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 1810525) (lf 16175079617)) (node (node (lf 127005338443943) (lf 109964048269376) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 15101321437) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 792726454291169416) (lf 13422788680) (lf 792726454291169416) (lf 792726454291169416)) (lf 56630687883331) (lf 129757741613220)) (node (node (lf 1812127763) (lf 1187973) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 14027448523) (lf 132507057873069)) (node (node (lf 119307280507029) (lf 16644104312) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297241) (lf 9076798002144061571270) (lf 17114783959)) (node (node (lf 53328528793625) (lf 11275305000) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705591) (lf 1008927827197264028) (lf 3293449))) (node (node (node (lf 581639) (lf 3408215) (lf 581639) (lf 581639)) (node (lf 11879686315) (lf 128657222615126) (lf 11879686315) (lf 11879686315)) (lf 12101424440460528091144) (lf 9076870067985174806694)) (node (node (lf 46731190542357) (lf 14228168788) (lf 46731190542357) (lf 46731190542357)) (lf 828761849185206420) (lf 62128917192777) (lf 69826438291535)) (node (node (lf 120407194837147) (lf 14228267092) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 123709622493385) (lf 1040491)) (node (node (lf 8265006124671490523280) (lf 139650057355316) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551833775) (lf 123710025195735) (lf 3195157))) (node (node (node (lf 1286289) (lf 3309929) (lf 1286289) (lf 1286289)) (node (lf 7449468967) (lf 131956428636256) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 6778593321)) (node (node (lf 7822122132367603810436) (lf 16644087928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9076653869361651925142) (lf 14698586323) (lf 140203773485263)) (node (node (lf 10805813403) (lf 17046683665) (lf 10805813403) (lf 10805813403)) (lf 35738222026805) (lf 122610379350227) (lf 140204310388959)) (node (node (lf 1026915284316102788) (lf 109963645616186) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12953575613) (lf 9371954918371161194702) (lf 3277089))) (node (node (node (lf 1695879) (lf 3195259) (lf 1695879) (lf 1695879)) (node (lf 62126769446953) (lf 136355146301546) (lf 62126769446953) (lf 62126769446953)) (lf 15906480331) (lf 1071986469458690218)) (node (node (lf 118208171532435) (lf 12886007872) (lf 118208171532435) (lf 118208171532435)) (lf 31339638497305) (lf 8117540287063797563540) (lf 16175177937)) (node (node (lf 4228112407) (lf 136349643374616) (lf 4228112407) (lf 4228112407)) (lf 106115557138605) (lf 53332555767885) (lf 1144050660901912768)) (node (node (lf 1035923583082487942) (lf 123158187999296) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 46734412161093) (lf 15101305041) (lf 3424567)))) (node (node (node (node (lf 73733) (lf 3408201) (lf 73733) (lf 73733)) (node (lf 1400875) (lf 123159530176596) (lf 1400875) (lf 1400875)) (lf 118211393167559) (lf 1612349146650951718)) (node (node (lf 12013707411) (lf 11275378728) (lf 12013707411) (lf 12013707411)) (lf 33538661720085) (lf 13893198023) (lf 132507057823917)) (node (node (lf 119307280507017) (lf 17046757502) (lf 119307280507017) (lf 119307280507017)) (lf 101716973658265) (lf 9076798002144061472918) (lf 16577650871)) (node (node (lf 53330676293657) (lf 105565196386356) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 53332690034775) (lf 3244301))) (node (node (node (lf 1630343) (lf 3539287) (lf 1630343) (lf 1630343)) (node (lf 11879686309) (lf 139652339056726) (lf 11879686309) (lf 11879686309)) (lf 119311039013063) (lf 6913040425)) (node (node (lf 83418980732527781374738436) (lf 14630821978) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 34638307581975) (lf 123709085573321) (lf 132507192090855)) (node (node (lf 102815008776339) (lf 15033171985) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648923) (lf 119311307448473) (lf 876603)) (node (node (lf 29139809902627) (lf 116560447045686) (lf 29139809902627) (lf 29139809902627)) (lf 9371810785588751548574) (lf 123710025162959) (lf 3211543))) (node (node (node (lf 1417349) (lf 3342703) (lf 1417349) (lf 1417349)) (node (lf 12819243183) (lf 126459138850916) (lf 12819243183) (lf 12819243183)) (lf 129207314800843) (lf 8120770601)) (node (node (lf 47832447000599) (lf 17046741118) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 14698569875) (lf 8855513644349823500462)) (node (node (lf 10805813397) (lf 100065759117336) (lf 10805813397) (lf 10805813397)) (lf 35738221977645) (lf 121510733373595) (lf 17114800353)) (node (node (lf 30239321546787) (lf 123157785346106) (lf 30239321546787) (lf 30239321546787)) (lf 12953559225) (lf 1843297) (lf 3211559))) (node (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030849705) (lf 16107143280) (lf 132503030849705) (lf 132503030849705)) (lf 14832738501) (lf 1941613)) (node (node (lf 7895918115861830975622) (lf 14362001415) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023593) (lf 990910679573102740) (lf 2023651)) (node (node (lf 10805829783) (lf 100066832859176) (lf 10805829783) (lf 10805829783)) (lf 864795044787617948) (lf 68725987057693) (lf 3219847)) (node (node (lf 3288670247) (lf 131954281152576) (lf 3288670247) (lf 3288670247)) (lf 117111747322053) (lf 8302034753247350751392) (lf 3350935)))) (node (node (node (node (lf 1122437) (lf 3211601) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 131955623329876) (lf 129205167055019) (lf 129205167055019)) (lf 963883583378350214) (lf 135805726941351)) (node (node (lf 14161207443) (lf 12214902838) (lf 14161207443) (lf 14161207443)) (lf 11363464596172608667668) (lf 16040714439) (lf 1067481769849749676)) (node (node (lf 7969714099905612644488) (lf 12080021521) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184553) (lf 136903762043093) (lf 16712130745)) (node (node (lf 106113677910169) (lf 119858847760436) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117047) (lf 53332690001999) (lf 3162383))) (node (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906218149) (lf 128657491050586) (lf 15906218149) (lf 15906218149)) (lf 119310502109321) (lf 8121016393)) (node (node (lf 99516339626131) (lf 15301910628) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579666835849238) (lf 132505178579145) (lf 140203907735783)) (node (node (lf 837756402579759250) (lf 15436226662) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911211163) (lf 136904298930329) (lf 2089087)) (node (node (lf 55528894308389) (lf 125356540198966) (lf 55528894308389) (lf 55528894308389)) (lf 35738356260897) (lf 140202833862815) (lf 3408153))) (node (node (node (lf 1679533) (lf 3375481) (lf 1679533) (lf 1679533)) (node (lf 16040452267) (lf 15301836900) (lf 16040452267) (lf 16040452267)) (lf 5436448837) (lf 130307900334283)) (node (node (lf 84023517438318590189256710) (lf 10200743943) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953558569) (lf 186923151433748) (lf 62129856946225)) (node (node (lf 14832345237) (lf 116558433779736) (lf 14832345237) (lf 14832345237)) (lf 68723839311901) (lf 999920078253867162) (lf 17114603713)) (node (node (lf 56628540203047) (lf 131953878499386) (lf 56628540203047) (lf 56628540203047)) (lf 12953460897) (lf 1585320401457348640) (lf 3309873))) (node (node (node (lf 401425) (lf 3359103) (lf 401425) (lf 401425)) (node (lf 7084346957107568115856) (lf 17046683772) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1695823) (lf 68727060930661)) (node (node (lf 1253401) (lf 15033491552) (lf 1253401) (lf 1253401)) (lf 101717107974313) (lf 188022797295638) (lf 1859763)) (node (node (lf 12819095707) (lf 116559507521576) (lf 12819095707) (lf 12819095707)) (lf 35738356244535) (lf 123709890977997) (lf 3416479)) (node (node (lf 101716168335525) (lf 116561655005256) (lf 101716168335525) (lf 101716168335525)) (lf 954875284611965060) (lf 128658297356515) (lf 3473729))))) (node (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (node (lf 101716168319113) (lf 126457259802696) (lf 101716168319113) (lf 101716168319113)) (lf 47834058006599) (lf 129757741858980)) (node (node (lf 1712273) (lf 1106053) (lf 1712273) (lf 1712273)) (lf 12550840499) (lf 7449731143) (lf 110016382146554406048989228)) (node (node (lf 10330428900450345598984) (lf 15704580202) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136902151184567) (lf 122610110881943) (lf 16712130775)) (node (node (lf 8191210140627843104918) (lf 128654135607336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356211743) (lf 123709890928797) (lf 3178761))) (node (node (node (lf 73735) (lf 3490133) (lf 73735) (lf 73735)) (node (lf 3288703013) (lf 123159664394326) (lf 3288703013) (lf 3288703013)) (lf 44535120453701) (lf 1071983720075411622)) (node (node (lf 29138736029715) (lf 13422362629) (lf 29138736029715) (lf 29138736029715)) (lf 103915996881045) (lf 62128917192783) (lf 62129856897103)) (node (node (lf 10404368998033204142098) (lf 12886089792) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9150449853405433594008) (lf 136903762043081) (lf 1024107)) (node (node (lf 7084274890716363292816) (lf 131953475846196) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866551) (lf 69825364451415) (lf 3326223))) (node (node (node (lf 368669) (lf 3539297) (lf 368669) (lf 368669)) (node (lf 4228259887) (lf 125359358771296) (lf 4228259887) (lf 4228259887)) (lf 972888033719779464) (lf 7584129065)) (node (node (lf 117110136316053) (lf 16107044869) (lf 117110136316053) (lf 117110136316053)) (lf 135801968320663) (lf 8855446076609906966672) (lf 140203773485287)) (node (node (lf 4093878293) (lf 16644186232) (lf 4093878293) (lf 4093878293)) (lf 846779546229620890) (lf 9150593986187843141784) (lf 17114718431)) (node (node (lf 125906229469349) (lf 12214829110) (lf 125906229469349) (lf 125906229469349)) (lf 11806208975238511067168) (lf 140202699612319) (lf 3277083))) (node (node (node (lf 1695889) (lf 3506553) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 15436054630) (lf 1450033) (lf 1450033)) (lf 14027432139) (lf 131407411765419)) (node (node (lf 118208171548823) (lf 12214919222) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542185) (lf 121510599237781) (lf 13577312605488510795824)) (node (node (lf 4228128799) (lf 126454038577176) (lf 4228128799) (lf 4228128799)) (lf 106115557187741) (lf 53332555817045) (lf 139654621692128)) (node (node (lf 127005875314855) (lf 116561118134336) (lf 127005875314855) (lf 127005875314855)) (lf 46734143692867) (lf 15101321425) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 139651399532616) (lf 828755251310133384) (lf 828755251310133384)) (lf 56630687948871) (lf 1892455)) (node (node (lf 1234000593027235859) (lf 10200743941) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12550824083) (lf 14027448519) (lf 130307900350669)) (node (node (lf 101715631349911) (lf 1015815) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703145) (lf 8191327264458147414166) (lf 17114783927)) (node (node (lf 53330676293663) (lf 139649252048936) (lf 53330676293663) (lf 53330676293663)) (lf 69823216672815) (lf 995415378645057692) (lf 3326217))) (node (node (node (lf 1122439) (lf 3424599) (lf 1122439) (lf 1122439)) (node (lf 11611234469) (lf 131955757547606) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 7584145509)) (node (node (lf 46732801155093) (lf 14362001413) (lf 46732801155093) (lf 46732801155093)) (lf 846776247694688404) (lf 101553901283135817486237712) (lf 69826438291503)) (node (node (lf 102814874558611) (lf 14362484822) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455803985946) (lf 136904298930389) (lf 1040475)) (node (node (lf 2617548835) (lf 102266795671606) (lf 2617548835) (lf 2617548835)) (lf 140200551833759) (lf 123710025195727) (lf 3227925))) (node (node (node (lf 1417361) (lf 3342701) (lf 1417361) (lf 1417361)) (node (lf 7449600047) (lf 136354475212896) (lf 7449600047) (lf 7449600047)) (lf 120410416455883) (lf 8121098313)) (node (node (lf 7822230220957683957892) (lf 1015813) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9076626847213796245654) (lf 14295916691) (lf 140203773485231)) (node (node (lf 10537361557) (lf 17046839422) (lf 10537361557) (lf 10537361557)) (lf 35738222026797) (lf 122610379350219) (lf 140203773386943)) (node (node (lf 1026919682362613892) (lf 116560715481146) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 12953575609) (lf 8265145767599913156766) (lf 3457315))) (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 15704490090) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 118209782145171) (lf 13422878792) (lf 118209782145171) (lf 118209782145171)) (lf 66524279119913) (lf 990910679573217428) (lf 16175177905)) (node (node (lf 6375596055) (lf 10201563160) (lf 6375596055) (lf 6375596055)) (lf 106115557138589) (lf 68725987057749) (lf 136355549806784)) (node (node (lf 1035927981531652230) (lf 125357211287616) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 55531042054213) (lf 15101304993) (lf 3506487)))) (node (node (node (node (lf 172037) (lf 3457353) (lf 172037) (lf 172037)) (node (lf 102816082665643) (lf 125358553464916) (lf 102816082665643) (lf 102816082665643)) (lf 127007486189767) (lf 131407143526599)) (node (node (lf 14161191059) (lf 12080021509) (lf 14161191059) (lf 14161191059)) (lf 1387141674337476644) (lf 14966972619) (lf 1080994218402152652)) (node (node (lf 88520954912905) (lf 10200743953) (lf 88520954912905) (lf 88520954912905)) (lf 136901614280873) (lf 9076798001593970114710) (lf 9372063017957162926262)) (node (node (lf 87045020344130017658339344) (lf 109963242962996) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200686117051) (lf 53332690034767) (lf 3260685))) (node (node (node (lf 1122313) (lf 3342685) (lf 1122313) (lf 1122313)) (node (lf 12685025453) (lf 123159932829786) (lf 12685025453) (lf 12685025453)) (lf 114912455614601) (lf 8121098343)) (node (node (lf 86321931657363) (lf 15033171973) (lf 86321931657363) (lf 86321931657363)) (lf 1396149973103861798) (lf 132505178595529) (lf 140203907735787)) (node (node (lf 120407194820755) (lf 15033573472) (lf 120407194820755) (lf 120407194820755)) (lf 103916399583387) (lf 136903762026649) (lf 745531)) (node (node (lf 29140078338083) (lf 117659958689846) (lf 29140078338083) (lf 29140078338083)) (lf 9371810785588483047582) (lf 140202833862871) (lf 3227927))) (node (node (node (lf 1679493) (lf 3457393) (lf 1679493) (lf 1679493)) (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (lf 119860593524939) (lf 13282196226605524254760)) (node (node (lf 47832446984211) (lf 1187847) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558581) (lf 981902380739747986) (lf 9372026984762097385646)) (node (node (lf 12684894365) (lf 102264782405656) (lf 12684894365) (lf 12684894365)) (lf 35738221977629) (lf 122610245066955) (lf 17114800321)) (node (node (lf 30239724216359) (lf 125356808634426) (lf 30239724216359) (lf 30239724216359)) (lf 106115557105825) (lf 53332690051153) (lf 3227943))) (node (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 106114751766697) (lf 139654083887216) (lf 106114751766697) (lf 106114751766697)) (lf 15906480325) (lf 62129722712165)) (node (node (lf 7896026202252887867526) (lf 14362402902) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524816023577) (lf 1761367) (lf 2023635)) (node (node (lf 12819112095) (lf 102265856147496) (lf 12819112095) (lf 12819112095)) (lf 851282596235411612) (lf 68725718556749) (lf 3227907)) (node (node (lf 2751766537) (lf 136352327729216) (lf 2751766537) (lf 2751766537)) (lf 125907840344261) (lf 15504023779) (lf 3375425)))) (node (node (node (node (lf 1220741) (lf 3342673) (lf 1220741) (lf 1220741)) (node (lf 102266259734699) (lf 136353669906516) (lf 102266259734699) (lf 102266259734699)) (lf 1035941177416278150) (lf 131407143297191)) (node (node (lf 12013756563) (lf 12482723845) (lf 12013756563) (lf 12013756563)) (lf 101716973740197) (lf 16040845519) (lf 1080994217999302828)) (node (node (lf 7969822190145161576596) (lf 12080783412) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184537) (lf 119311441764505) (lf 136905775325369)) (node (node (lf 123705863954585) (lf 123157382692916) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117039) (lf 69825498701911) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 3408225) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906349229) (lf 131956025983066) (lf 15906349229) (lf 15906349229)) (lf 119311039013001) (lf 8121016361)) (node (node (lf 117108525670547) (lf 15435874309) (lf 117108525670547) (lf 117108525670547)) (lf 101717107957927) (lf 132506252353741) (lf 132507192058063)) (node (node (lf 981871590655615122) (lf 15704342545) (lf 981871590655615122) (lf 981871590655615122)) (lf 102816351084699) (lf 136903761928345) (lf 8523604031)) (node (node (lf 55528894341157) (lf 126456051843126) (lf 55528894341157) (lf 55528894341157)) (lf 35738221944865) (lf 122610245099727) (lf 3424537))) (node (node (node (lf 918828892453732484) (lf 3408249) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819226791) (lf 139653278580836) (lf 12819226791) (lf 12819226791)) (lf 6241787981) (lf 130307900334251)) (node (node (lf 87421443301523) (lf 10201653272) (lf 87421443301523) (lf 87421443301523)) (lf 35737953558553) (lf 186922681532436) (lf 7584194641)) (node (node (lf 14832607389) (lf 117657945423896) (lf 14832607389) (lf 14832607389)) (lf 68723570810925) (lf 999920078253801626) (lf 16712081633)) (node (node (lf 88858040197222780681601030) (lf 136351925076026) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7121298999747529801888) (lf 1585320401457250336) (lf 3375413))) (node (node (node (lf 663569) (lf 3383707) (lf 663569) (lf 663569)) (lf 8855234388183685070992) (lf 5436465223) (lf 68727060930637)) (node (node (lf 18143619768341) (lf 15301927012) (lf 18143619768341) (lf 18143619768341)) (lf 101717107974297) (lf 188022327394326) (lf 1728691)) (node (node (lf 14966579355) (lf 117659019165736) (lf 14966579355) (lf 14966579355)) (lf 35738356244527) (lf 123709890977949) (lf 3449251)) (node (node (lf 101716705222823) (lf 117661166649416) (lf 101716705222823) (lf 101716705222823)) (lf 1026932878649892996) (lf 1876069) (lf 3506497))))) (node (node (node (node (node (lf 548899) (lf 3195205) (lf 548899) (lf 548899)) (node (lf 6789194545579406164104) (lf 128656283091016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687899719) (lf 125909249589412)) (node (node (lf 1204243) (lf 1187845) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 7449862223) (lf 132507057873125)) (node (node (lf 10330428900450345582600) (lf 16107044871) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101717107875993) (lf 118211661586583) (lf 16712130743)) (node (node (lf 1318945) (lf 131952670539816) (lf 1318945) (lf 1318945)) (lf 69823350956087) (lf 1008927827197329612) (lf 3211529))) (node (node (node (lf 188423) (lf 3539285) (lf 188423) (lf 188423)) (node (lf 4094009381) (lf 125358687682646) (lf 4094009381) (lf 4094009381)) (lf 5436416069) (lf 1108012517094375590)) (node (node (lf 46732801122323) (lf 13422862408) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571364) (lf 53331750395977) (lf 62129856897071)) (node (node (lf 10404369013426501156891) (lf 13422960712) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9150449853405433495704) (lf 119311441666201) (lf 1024091)) (node (node (lf 8265006124671624773776) (lf 136351522422836) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866543) (lf 69825364418591) (lf 3522835))) (node (node (node (lf 630829) (lf 3424615) (lf 630829) (lf 630829)) (node (lf 7449485359) (lf 126458870415456) (lf 7449485359) (lf 7449485359)) (lf 972891882211819656) (lf 8121000009)) (node (node (lf 117110136348821) (lf 16107217008) (lf 117110136348821) (lf 117110136348821)) (lf 7010591510958326464662) (lf 8855446076609772716176) (lf 131407411994831)) (node (node (lf 6241361941) (lf 1015825) (lf 6241361941) (lf 6241361941)) (lf 855786745484361882) (lf 1794139) (lf 17114718399)) (node (node (lf 125906229502117) (lf 139650191573046) (lf 125906229502117) (lf 125906229502117)) (lf 11806208974138999439392) (lf 140202699579599) (lf 3211553))) (node (node (node (lf 1302663) (lf 3539321) (lf 1302663) (lf 1302663)) (node (lf 62126769446959) (lf 139653412798566) (lf 62126769446959) (lf 62126769446959)) (lf 13758980293) (lf 129207851638955)) (node (node (lf 118209782161559) (lf 12482723847) (lf 118209782161559) (lf 118209782161559)) (lf 35737953542169) (lf 121510330671253) (lf 16175194321)) (node (node (lf 6375612447) (lf 128653061865496) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 68725987057755) (lf 139654621561024)) (node (node (lf 127005875364007) (lf 117660629778496) (lf 127005875364007) (lf 127005875364007)) (lf 46734412128323) (lf 15101321377) (lf 3359031)))) (node (node (node (node (lf 9798992004) (lf 3227975) (lf 9798992004) (lf 9798992004)) (node (lf 828759099802173576) (lf 117661971955796) (lf 828759099802173576) (lf 828759099802173576)) (lf 98531217785703672605851654) (lf 6912794663)) (node (node (lf 10134659219) (lf 10201636888) (lf 10134659219) (lf 10134659219)) (lf 837769598330101906) (lf 14966989007) (lf 130307900350637)) (node (node (lf 119307817394327) (lf 1106044) (lf 119307817394327) (lf 119307817394327)) (lf 106115288703129) (lf 9076798002144061571222) (lf 16577781975)) (node (node (lf 35736342732825) (lf 100067638165556) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405495) (lf 1008927826794610844) (lf 3178765))) (node (node (node (lf 1237127) (lf 3473751) (lf 1237127) (lf 1237127)) (node (lf 12684992683) (lf 136353804124246) (lf 12684992683) (lf 12684992683)) (lf 119310502125765) (lf 8121016421)) (node (node (lf 46732801187861) (lf 14362386518) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 114912858317001) (lf 110621361578709332567834670)) (node (node (lf 120407060603027) (lf 14630469649) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 123709622493337) (lf 1040443)) (node (node (lf 1306066984232058915) (lf 105565330604086) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 7084410014100092207262) (lf 140202833862875) (lf 3277077))) (node (node (node (lf 1679505) (lf 3285391) (lf 1679505) (lf 1679505)) (node (lf 11879702699) (lf 15033401440) (lf 11879702699) (lf 11879702699)) (lf 129206509478091) (lf 8121098281)) (node (node (lf 1237015) (lf 1089660) (lf 1237015) (lf 1237015)) (lf 9076653869361651826838) (lf 14698602707) (lf 140203773452495)) (node (node (lf 12684861595) (lf 92369177608216) (lf 12684861595) (lf 12684861595)) (lf 68723839311931) (lf 122610379350171) (lf 1148553160883421374)) (node (node (lf 1026919682631049348) (lf 117660227125306) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12953575601) (lf 9371954918371161194654) (lf 3227941))) (node (node (node (lf 1695903) (lf 3375485) (lf 1695903) (lf 1695903)) (node (lf 132503030849709) (lf 139653681234026) (lf 132503030849709) (lf 132503030849709)) (lf 14832771277) (lf 1062978719843958954)) (node (node (lf 118209782210711) (lf 14227767303) (lf 118209782210711) (lf 118209782210711)) (lf 66524279119897) (lf 972894631594852500) (lf 16174948529)) (node (node (lf 6375858207) (lf 139648178307096) (lf 6375858207) (lf 6375858207)) (lf 864795044787683500) (lf 53332555767837) (lf 3162371)) (node (node (lf 1384489) (lf 126456722931776) (lf 1384489) (lf 1384489)) (lf 55531042086981) (lf 15101272273) (lf 3522871)))) (node (node (node (node (lf 303109) (lf 3440975) (lf 303109) (lf 303109)) (node (lf 129204361732267) (lf 126458065109076) (lf 129204361732267) (lf 129204361732267)) (lf 127008023060679) (lf 131407143526567)) (node (node (lf 10403111059) (lf 12080685108) (lf 10403111059) (lf 10403111059)) (lf 1387141674337476628) (lf 16040714443) (lf 1080994218402152620)) (node (node (lf 119307280490633) (lf 10201735192) (lf 119307280490633) (lf 119307280490633)) (lf 136901614280857) (lf 123709622509781) (lf 2039929)) (node (node (lf 87046200935750735069642768) (lf 116560312827956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691372719) (lf 69825498701915) (lf 3293453))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906250925) (lf 125358956118106) (lf 15906250925) (lf 15906250925)) (lf 119310502125705) (lf 7584145481)) (node (node (lf 99516071190675) (lf 15033475168) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973103861782) (lf 132506252353743) (lf 132507192090831)) (node (node (lf 120409073901723) (lf 15302008932) (lf 120409073901723) (lf 120409073901723)) (lf 105015911276715) (lf 136904298930377) (lf 13946306041454304903226)) (node (node (lf 55528894275619) (lf 119858981978166) (lf 55528894275619) (lf 55528894275619)) (lf 9371806279240076607646) (lf 123710025162911) (lf 3277079))) (node (node (node (lf 1417373) (lf 3482023) (lf 1417373) (lf 1417373)) (node (lf 11745452199) (lf 131956697071716) (lf 11745452199) (lf 11745452199)) (lf 128656686547147) (lf 131407546245323)) (node (node (lf 47832447049751) (lf 1105937) (lf 47832447049751) (lf 47832447049751)) (lf 31339772813337) (lf 1744981) (lf 1974385)) (node (node (lf 14832378013) (lf 105563317338136) (lf 14832378013) (lf 14832378013)) (lf 68723839311925) (lf 122610245001371) (lf 17114734817)) (node (node (lf 56628540153895) (lf 126456320278586) (lf 56628540153895) (lf 56628540153895)) (lf 12953559217) (lf 53332690051105) (lf 3408169))) (node (node (node (lf 139273) (lf 3506557) (lf 139273) (lf 139273)) (node (lf 132503030833321) (lf 16644014200) (lf 132503030833321) (lf 132503030833321)) (lf 15906611405) (lf 68727060930667)) (node (node (lf 7896026205551489900678) (lf 14630469639) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279021593) (lf 52232641372183) (lf 2023603)) (node (node (lf 14966595743) (lf 105564391079976) (lf 14966595743) (lf 14966595743)) (lf 864795044384964764) (lf 105181121531399715726917660) (lf 3326211)) (node (node (lf 89462576903014139050622984) (lf 12885917760) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125908377215173) (lf 15772459235) (lf 3408193)))) (node (node (node (node (lf 1351813) (lf 3375445) (lf 1351813) (lf 1351813)) (node (lf 128654538801323) (lf 14228095060) (lf 128654538801323) (lf 128654538801323)) (lf 1035945575462789254) (lf 135805189808295)) (node (node (lf 14161240211) (lf 12483338298) (lf 14161240211) (lf 14161240211)) (lf 101716973740181) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 7969822186296669536392) (lf 12215001142) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 123709622509769) (lf 16711884985)) (node (node (lf 106113677893785) (lf 125356405981236) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117023) (lf 53332690001951) (lf 3244303))) (node (node (node (lf 6198790635083801870468) (lf 3440993) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8707709976289488486564) (lf 136354072559706) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 972891882211819716) (lf 6912811049)) (node (node (lf 117110136283283) (lf 15436128358) (lf 117110136283283) (lf 117110136283283)) (lf 105015777091751) (lf 132506252353737) (lf 132507192058031)) (node (node (lf 1286173) (lf 15704662122) (lf 1286173) (lf 1286173)) (lf 855787295844221098) (lf 9150593986187843240136) (lf 1720444884026638398)) (node (node (lf 88255274378863047984037892) (lf 128655075131446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11806208975238779568176) (lf 140202699612375) (lf 3490073))) (node (node (node (lf 9961593105864873607174) (lf 3424633) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040452263) (lf 128658296356966) (lf 16040452263) (lf 16040452263)) (lf 7315529805) (lf 130307900137643)) (node (node (lf 100615582834835) (lf 11275395112) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023607) (lf 1531274456545656852) (lf 7584194609)) (node (node (lf 8117414157133615939732) (lf 119856968712216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810909) (lf 990912328639266970) (lf 16712081601)) (node (node (lf 88859811084653856798556166) (lf 12483264570) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4765294659) (lf 1585320401323032608) (lf 3391797))) (node (node (node (lf 1187977) (lf 3441023) (lf 1187977) (lf 1187977)) (lf 8855301943827497320592) (lf 6376005711) (lf 68727060930605)) (node (node (lf 31338296188951) (lf 15435874311) (lf 31338296188951) (lf 31338296188951)) (lf 136901614297269) (lf 1540282755446259734) (lf 135255098540210)) (node (node (lf 12819095703) (lf 119858042454056) (lf 12819095703) (lf 12819095703)) (lf 35738356244511) (lf 121510733455565) (lf 3514795)) (node (node (lf 97318121824393) (lf 119860189937736) (lf 97318121824393) (lf 97318121824393)) (lf 1026937276964839556) (lf 130307497681093) (lf 3522881))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227973) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828759099802173604) (lf 131954818023496) (lf 828759099802173604) (lf 828759099802173604)) (lf 47834057990211) (lf 1062975421309026468)) (node (node (lf 1543675923) (lf 1089553) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 100949364644900102929465414) (lf 132507057873101)) (node (node (lf 101715094462613) (lf 16107233392) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297257) (lf 122609976533143) (lf 17114783975)) (node (node (lf 35736342749209) (lf 136350717116456) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956079) (lf 1008927827197329564) (lf 3260681))) (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (node (lf 7315234853) (lf 126458199326806) (lf 7315234853) (lf 7315234853)) (lf 5436416009) (lf 1108016365720617126)) (node (node (lf 29139004497941) (lf 14227767301) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163571348) (lf 62128917192781) (lf 69826438324327)) (node (node (lf 102815008792731) (lf 14227767313) (lf 102815008792731) (lf 102815008792731)) (lf 9150449853405299277976) (lf 136903762043033) (lf 1024059)) (node (node (lf 8265006124671624741008) (lf 12080611380) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866527) (lf 105785658228184424664121374) (lf 3178773))) (node (node (node (lf 9887797121271134814212) (lf 3457383) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4228243495) (lf 128657893703776) (lf 4228243495) (lf 4228243495)) (lf 972891882211803272) (lf 8120999977)) (node (node (lf 6641530511650192507012) (lf 16643981317) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9076653869361651925158) (lf 14430150867) (lf 131407411994799)) (node (node (lf 6241624093) (lf 1187964) (lf 6241624093) (lf 6241624093)) (lf 1548349) (lf 6376104027) (lf 17114587327)) (node (node (lf 810742502202318980) (lf 105565599039546) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115691421873) (lf 140202699579551) (lf 3244321))) (node (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 131957099724906) (lf 62126769446957) (lf 62126769446957)) (lf 14832738507) (lf 1071986469458690250)) (node (node (lf 100615985488019) (lf 12483354682) (lf 100615985488019) (lf 100615985488019)) (lf 66524816023605) (lf 990910679573217476) (lf 16175194289)) (node (node (lf 2080595991) (lf 131951596797976) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 68725718605909) (lf 139654084690112)) (node (node (lf 819750800968704134) (lf 119859653066816) (lf 819750800968704134) (lf 819750800968704134)) (lf 55531042021443) (lf 15101305049) (lf 3408183)))) (node (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 828759099802157192) (lf 119860995244116) (lf 828759099802157192) (lf 828759099802157192)) (lf 98531217821735768159698950) (lf 61029808136231)) (node (node (lf 10403094675) (lf 11274616837) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 16040730831) (lf 132507057823949)) (node (node (lf 101715094462601) (lf 17046683655) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184565) (lf 9076770979996205891734) (lf 16577781943)) (node (node (lf 53330676293661) (lf 102266661453876) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405487) (lf 1826911) (lf 3195149))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (node (lf 15906218155) (lf 14362312790) (lf 15906218155) (lf 15906218155)) (lf 110514274869385) (lf 6913040457)) (node (node (lf 83417800140907063963435012) (lf 14630469637) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1499191) (lf 132505178595533) (lf 110621361578709332567638062)) (node (node (lf 120409073885339) (lf 14630920282) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648939) (lf 136903762026697) (lf 876635)) (node (node (lf 1351717) (lf 109963377180726) (lf 1351717) (lf 1351717)) (lf 9371810785588751548590) (lf 123710025195679) (lf 3162391))) (node (node (node (lf 1286277) (lf 3309935) (lf 1286277) (lf 1286277)) (node (lf 11879702695) (lf 139653010145376) (lf 11879702695) (lf 11879702695)) (lf 129207314784459) (lf 7583899689)) (node (node (lf 47830836387863) (lf 17046683653) (lf 47830836387863) (lf 47830836387863)) (lf 9076653868811560468630) (lf 14430134419) (lf 140203773452463)) (node (node (lf 14832345243) (lf 98966247473176) (lf 14832345243) (lf 14832345243)) (lf 68723570860085) (lf 121510733439131) (lf 17114800369)) (node (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (lf 12953575585) (lf 9371954918370892693662) (lf 3162407))) (node (node (node (lf 1695919) (lf 3391869) (lf 1695919) (lf 1695919)) (node (lf 106114751783081) (lf 136355548954736) (lf 106114751783081) (lf 106114751783081)) (lf 15906513101) (lf 1071985919098699946)) (node (node (lf 6715326495144419672198) (lf 14228185172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953443865) (lf 990909030104334484) (lf 1085498367919390896)) (node (node (lf 10805829787) (lf 98967321215016) (lf 10805829787) (lf 10805829787)) (lf 864795044787683484) (lf 68725987057741) (lf 3195139)) (node (node (lf 2751782949) (lf 128655746220096) (lf 2751782949) (lf 2751782949)) (lf 97926681079912863791333380) (lf 15101206689) (lf 3391803)))) (node (node (node (node (lf 565253) (lf 3178833) (lf 565253) (lf 565253)) (node (lf 129205167038635) (lf 128657088397396) (lf 129205167038635) (lf 129205167038635)) (lf 127008023109831) (lf 127008828350631)) (node (node (lf 12013723795) (lf 12214255621) (lf 12013723795) (lf 12013723795)) (lf 1387139475112755220) (lf 14966972615) (lf 1080994218401956012)) (node (node (lf 6789122479188201341064) (lf 11275477032) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 119311441764553) (lf 25233924152)) (node (node (lf 123705863954589) (lf 117659824472116) (lf 123705863954589) (lf 123705863954589)) (lf 106115691372703) (lf 53332690034719) (lf 3326221))) (node (node (node (lf 79790579942186610048679940) (lf 3342687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12684992677) (lf 126458467762266) (lf 12684992677) (lf 12684992677)) (lf 119311039013061) (lf 7584145449)) (node (node (lf 117108257235091) (lf 15301640197) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501730326) (lf 123709085556937) (lf 132507192090799)) (node (node (lf 120409073868947) (lf 15435874321) (lf 120409073868947) (lf 120409073868947)) (lf 105015911276699) (lf 123709622395033) (lf 1711436585126035516)) (node (node (lf 29140078370853) (lf 123157516910646) (lf 29140078370853) (lf 29140078370853)) (lf 1581121) (lf 140202833862863) (lf 3375385))) (node (node (node (lf 1679517) (lf 3252619) (lf 1679517) (lf 1679517)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 131407546245291)) (node (node (lf 84022336846697872777953286) (lf 1187975) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279136309) (lf 186923151433796) (lf 7584211053)) (node (node (lf 12684861589) (lf 109961363914776) (lf 12684861589) (lf 12684861589)) (lf 68723839311917) (lf 999920078253867210) (lf 17114734785)) (node (node (lf 56628540137507) (lf 128655343566906) (lf 56628540137507) (lf 56628540137507)) (lf 12953559201) (lf 1585320401457348688) (lf 3178801))) (node (node (node (lf 270353) (lf 3539325) (lf 270353) (lf 270353)) (node (lf 132504104607913) (lf 139654620758136) (lf 132504104607913) (lf 132504104607913)) (lf 8707854109071898132676) (lf 68726792478821)) (node (node (lf 7896026205551422750854) (lf 14630838362) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719541) (lf 188022797295686) (lf 1859795)) (node (node (lf 10671579287) (lf 109962437656616) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 123709890978005) (lf 3350935)) (node (node (lf 97318121824421) (lf 139650862661696) (lf 97318121824421) (lf 97318121824421)) (lf 125908377247941) (lf 15772475619) (lf 3440961)))) (node (node (node (node (lf 1613957) (lf 3391829) (lf 1613957) (lf 1613957)) (node (lf 128655344124075) (lf 139652204838996) (lf 128655344124075) (lf 128655344124075)) (lf 1035945575865442438) (lf 1108016365720846534)) (node (node (lf 7748434236364146507923) (lf 12885426181) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996995749) (lf 1712209) (lf 62129856929895)) (node (node (lf 7969822190145161576584) (lf 12482723857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7084382990303170461848) (lf 136904298930391) (lf 136905708208312)) (node (node (lf 123705863938201) (lf 126455917625396) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309487) (lf 69825498701903) (lf 3260687))) (node (node (node (lf 7379382255801213173892) (lf 3490145) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 14630748250) (lf 1433647) (lf 1433647)) (lf 7969930299079227113608) (lf 8121098341)) (node (node (lf 99516339658901) (lf 15704342533) (lf 99516339658901) (lf 99516339658901)) (lf 135802505339063) (lf 8265082710607389065360) (lf 140203907735759)) (node (node (lf 2214830101) (lf 16107044881) (lf 2214830101) (lf 2214830101)) (lf 855787295844221082) (lf 8265118743802991411352) (lf 17114783967)) (node (node (lf 99517413531813) (lf 131953610063926) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779568160) (lf 122610245099679) (lf 3522841))) (node (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 131956831289446) (lf 16040583343) (lf 16040583343)) (lf 6241755205) (lf 131407411962059)) (node (node (lf 118207768879251) (lf 12080021511) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136297) (lf 119311307530437) (lf 62129722499121)) (node (node (lf 1302559) (lf 123155503644696) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 999919527894007962) (lf 16711950529)) (node (node (lf 100617059377319) (lf 139650460008506) (lf 100617059377319) (lf 100617059377319)) (lf 1450199766641705027) (lf 123710025212121) (lf 3424565))) (node (node (node (lf 1319057) (lf 1105925) (lf 1319057) (lf 1319057)) (lf 8855301943827497287824) (lf 7449747535) (lf 68726792429645)) (node (node (lf 10330428900450345598996) (lf 15436144742) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106115288719529) (lf 122610110881991) (lf 17114800375)) (node (node (lf 14966579351) (lf 125355600674856) (lf 14966579351) (lf 14966579351)) (lf 69823350956091) (lf 121510733455517) (lf 3547567)) (node (node (lf 101716168335497) (lf 123158724870216) (lf 101716168335497) (lf 101716168335497)) (lf 1630279) (lf 130307497435301) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dfa0fac01500221d3c461826903ea0ac45a983bc95fb2bc427b482b90be20aa57ccabd09ed2bae43d8826916f14cc29d88a711462cec2b584a910422dc42eb47bd86ee0e145a3889681fb033407e88c715d6034444b87bd05da0bcc449889f17022bfa3decaeb01a2225c07e88c7019a00540098b270e2e2bf4467870b01f2004c008885b10c62c343bc877d113e207c3de8b3b020a229c0c888b315f222da587c1c30c052c361cc8b35112600540098b20916f0a04442887f001e0b2417c888f007a193432886471186228c45b8529097a2bca576c5f50df92bae07e88c7019a22ac57582d105da0b841798893112e227c3888b7d166a226c5a18b0e95d722ac06680fd118e2dcc38b88ab161a227c00b80150026216c3bc87dd103e0a5c26d8893114e131c5ca88cf168222ec5768aea968318ec316888f116e0c2c0e1883716812e5643f800f0e5a1cac44d88af050600345c7c0bd026e027a586cb0d16e71c2457f4b0d8e2e005c009801110b6218c3bc877d103e1ef426d8105114e064458688b296a70d544654b1d83862c162fa8b038d0a180a576c64b15da105432588a2906f0a0c1af82a48f4720dc3bbc05d0eee1e8a07ec0cd01fa034444b80150026004458d889f1606224c17282970fba1de43dc8b0502092c0e5a38af996a6232a548c6f90cd103f606688ab160603f45818b1d112e21fc0078b1b171e227c28f85190a460b9445988a71146224c5b98b47119e1cb439587291522226c45788bf15f200342dd8451172704dc2af4b69899a2da2581cb1b113e2c0c381887f002e00540098011001e064408287b90f761de43bd87dd103e20f414b84db1126229c263851915c2163c2ec856109d602f40064b73802e004c3a788cb118615ac2548b7309b92e4640f887110752e3e1688b8d8e061c7a5c5c2fd0e3d2e2609b8344970f1a3c02d4b858d0a1bba58ec2db16392e0e1fa860097031c2c1cc8b34952b2a543ef4b7f9676229a5bec38d169d2dee0f1862096f30a1c1d1833e96ef105430f4b7584b601c25b9c8210bba2dc63bd883c96df2dac3fa4b6d90c61c5a5b5c8710fb92da62d4850c96cf218c5b2c8410f792d8e3818ae096c30fc42734b5f8fca2d7643d87f296b71dec42e4b5990ba217c3fb4b5783020eca3e0c86b0f812d56143870b05920f4419f4b538e4e1c8444d83a3119d2d461838b4f850e0b225a6c40503c622ea5a5c3f700b52d2626d88a6968f1c1414082fd05912d162dd84510abd2d0e1c98b4191361c9c4654b3f90e221ba59ec5190e3d2cee00b801309b52ce655587da966f0e4c5514b3585020bdc1644b338b7e144a576caed11452cbe59787e4965713245954b31964a0a4a597c781165b216438b4b2b8aee15623f1c77f0fc52ca613b820c96472c8c40f4b2791260a5c592c7dd16471de442d87169643216c43887dd052d2c7e3be8822963b227c58dc75315fd2c6614b8b1790462c5642087e0962721c440f4b1186261c7a587c72d119d2c3626385150a1a16cc2d488cf0e5622ba585c1c3040d2c2643d8878960f16f42894b0583222c0e4598b018ea22bfe4678afd8e42232a57dc28900191f4e42b87d295f3221443f83a1073e01c257bc01500260a5a57ac41515d92bce1fa844695e320ac42f887c95df1054312480d90ae2032576c4c70a2e143a575c75711852b3e56787dc95d30a0438282fd05952b9e38684150a46189437b850e95cb0d3c1494ae386d2016a570c4c70a32143256fc6050c0611cc348805a95bb1814301847307f12b5624c8ad495b71b3c24c807095b31ac43374ad78e021bf256ac25f00e12b4e234855c86631bec198855895a30f8426b479b8f36291c3918a4c959f21c442d4ac181aa034c54d484790aa211a3cdc79b14992ad626b83e10c0123e638483a70b8e1d323cdcab50f36086410b893311f222d43908725149e28cc228844f15760034038805b158204dc14583a702b60cfa566c33f03021562560c79b043224cc47c88b50e421c945278a3315820034565c1370ab12b261c8833e958f034415a4ac387d6135a55ecabd104d2ad645a88f9156a2aec5574ab5956a2b0a562c4750ccd2b0e561855f155d2b0e3cd8219155e24cc47c8ab31583170c2e08070957f1c1c2fb86fc957b1e0440e476d800e06ec3b64abb89a200323cdcab315762ad43cd86f9068a1bdc49988f9074e0e940388a4d0e4a28cc2e0855e95772ad43cd86f9068a24cc47c8ab1149e0e9c1d2807108a22aba3cdc8f912662ac45278abd0f3619bc55a88b5149a1c94519845100e20e9455d4abd9562293c55a88f9116a0e9c55dc34515730a2c0064ab78cd219bc11d846900b52ad65548137155d2ace5278ab18e422932557ca33155b1c94526479b8d961b24038478f8f361dc602387710f1d1db6023876d10ce1e32555c87b0fc92aa647c88b500192a9e1ff84f6954b11442e0855695470a0c1af833e95431be437a8a8e953f10542844a9d87d627fa54dc1d703b22a66003805d0ede21ac3cd4a978f36017254ac77b10e52a4e38b863305ba27c2548c4cf00192a3e0f18624951b030c2764a8b85ba1c5a544c1c30c092a1e4cf863313452a1617389ac950726b4540c2f112e129fe53e89ad05ce263253ec2d705ba2642537ca7b14ae29843158a6e94f729ec528863314a929ee316863f14bd) (ReplayFast.packedGroup 6 0x3ee4a38c1d181e017c46b85df124603ec18087dd123a2e04078809510b91f76607892b185625042ef8923060224543ee88590f02209c2c78bd890bb0e645518c308fbb020403e871705c20bd45ee430181f6177c4918c2b12822f8c03f807d01860c340908531184d03ee2f085df124630742b0891b17ce216c3bc8c3510ba1dec41e87dd10b21e044138c0f125630ac4a0858f00c6017c49985cb0c9617642a6892501f62474607892b17c6163c041807f00fa13e427b8bd9019a0ffc48a85311826046207dc94712361c9c4908c33060224545bc834709f203ec14a4c338732020403f804b009230cc1ed4c3592362f9c42c8781104e177c4918c0f125630742c7808100fe018c02f804b00920b4416b891d0bc21d1c2e583db0a9a30ce1b98c2d16a92f9e2ef892318562504040807d0e2e0b5c1758bdd923a245c3198b1b1271177e619886f0ef2216c2ef881f1235177e619886f0ef2216c6078c2b128230745f1858f0ac2177c2d689330c962dc438b8925122a14c45ee45df986621bc3bc885b181e2f8c02680490b12177c38b8bdd85ba0bcc5f3891d122a03740618bdc8e9313242a586fd0e92199a619cc1d0ac2251c3938921185625045f1858f00fe01f402588890e4a24bc2d684c91266192c5b88925122a14c46198737068e0d5448d80c30506048427682ab06220fd40e44c338a62020c03e867915e624d2615c947183a303c4958be30b1e1584031805f11ae22242f087470e861d3c3ab89330b96250c49184c90a9615345b889151856247416e871710b2216c3c08779104e21bc61980c30e4e2484141800d09f2033404f4c33928e248c025804912360dd41aa8c2f8e6e1c8c3938671127a248433386f9067d30ae2c78c1d0e9e250c3ab89230ac217844998c0f16e2245402f80630b9615343a3873f1856251c025804905f630ca615c947124624ac5b889150096012461588590f02209c6178c3386ea2de4618c727124130be14082c9185b033427c4c2b91ae222440f891b05020b2406e800c98532bac41c4c278c962492612c6d30ccd308e141833e98431c844a54c1f81860482607cc0f183b252c60dc721128d306638b894297bf020c03e864517bd305e59f883a982b01fc03e80e50612047a609c4e5087d304605e82aa981f012402685b30b7a1622606c1c3041d302e31f8934981317d43004c078c6624e2602cab90df9300e041807d18031054291844497ff148c38f4bfd832217625fdc0ab052d2fe625485d68fd3217c3f4484590be21125fbcb1f09ad2fd62fb866697e70bcc38b4bf1905e21043f54bef880a0fac5f6c4f7157a135a5f5c08300fa018c46b804d1112107c1fe844097d3235c444800c97cf01fc03e82d105e6047c48a4be58c5a24d25a9cb530e2d2dc617981910e2e17645b8885c95f32be426c4be3809a01242f0858c97c3020c03e844697bf111c4924bdd80fe01f402f88d701e203dc17d812097b72bac42c4bd981a213e25ebc81d01a21e0441384f897a32f4414a4bd5810201f41838b0c97a71d3c4a04bd195d61f6a5e7c4d1027106260c485da979b1c8c49e4b99810201f416882e117312d26041807d0c922d225e5c4550abd2c1e3848b068ffb17e437e477f8efe1ff25e4cae912392f1e3a9894a978b0bf414082a4978703445e0c37905692efe3238916977b19144924bbb850a00325dcc04911120a941568285019121ee3f2887b0f6d1f4600387d10edf21ac3b74bb783220f125dac18f0f1f1e3c02e4bb381060204026804b0d722ec634c86ee844b089411183c4975f034415b4bad8706035415a4bab83160e0c1e14ba98626083a5d3c0ab09b52e960c885da97470d241df4ba185ce0d24149478d8f1a011a5cfc93d0e46251a5cec08100fe0b4416b83db071a24725cdc75712952e6610681e312392e5e05584d8972b0bb438b4b7f880a13da5a9cb5310c52dce31f894096a72c7c26c4b4d81560a525a4c44112492d162668b4486df11941fe436d86de01541b64b4389921562593c09701dd2c6e17f8b0d83c60832580c46f08d6180257fc2ff058d204620b8810918f11c41fc48c388e20ff244fc89f118625dc3218a009187193c320897e91771ae449c489f913e295245bc01d003e229431e8649116722f445c88ab8be61812451ca310a32287a44fca070c92261244bc63112ed223e18b81a1023d21e6209861e903f0b9c38b481390aa204a408c6bb0c3d1f562c885d88f7b0ffc314477d839e0aca0facb1310b503f6463877d019a231c0fa82d11636227c3de889305a6225c171888f160222cc07e888b164e22ac38f853b0faa2c3445188cf103a1cb42cd87811136209c14384f7169a0b2a3dec1f505a21ef20fac8c703ea1df637f8afe83eb231c07e888b002e005400981f50f7a224c14b87e10efa208c38f853316911ef64638b1b113e03f444580cd002e004c38f85330a7614e429388a7114622cc45584db103a1e0441388790faa233c3de87290b3622fc27b873d07fe101434e88bb0bee187a3eac017002603f444588c70a66229c26d881f0ef2204429388ab0a7222cc29d88a300221d3c46588c3116e12a427a842883eb231c58d889f01fa222c00a8013062a0c2418e8893112e223c14b87dd0ef21f543fa81f515fd2d063c0882709ed2c9e07e888b1643149c38f4b0d8a66)) (q (ReplayFast.packedGroup 6 0xb407b43f9803e0fe213ec08104f9069603f81a483d700bc0f541e9805e07a21fec01f07f90fee00f83fa839b00740e641c9803a07220e5c01d0395071e00e81c69983119422a436f803e0dba65fc0d10f0132f614388269977064417283be9973056c2c68cb780b20dd265ac03b023d32ce2288556996311443334caf88a217dc3628666893b114424e4c7d98fa2872656c03b024132ae0e0820e90231c344084b778e1a2dda42fc65d0ab91f7e42f87de99531824653c1af16613296345866708ca1802651c17b067d3286343868900b51e663cc805c993f1134333435d8496092415940a7814e0d7414a4795808e20d43ca4c9d8aca283a64dc0d105aa0adc5f884fc9933033415b476f8ede001a404c83510112a46548833c900f215c4034c97848609041594c9584320cf240cc0a10529201640c886b1009324e01d811699230ffc30f4c8f807614ec08f4c8d81a22562578caf117b1322e29d871e991308ac0e6450b8de6142a643c283067932160d7829297ff1c0c5ff4c83838620da640c5bd0e9931fe3db810298fb1c8c50b4c7b8b3613e263cc3f30c0131de3908a1c970f0d1419e814d156d1ff61af83da8d2b1a445c346938d26016434a409d813a1ff23ebc05d0f321f5a5aeca1d15c31c8450f482783c60b1a1d8c17d03022b821d7c3b100d60eba166cb5d104d0b1616686f505892dee3878b7a98eb106424584990ddd080e101844698e716642ed8c7188f613da1e4c3d107920b1a56ecadd18df007c3024c6d85b231ae1bc82b296eb00bc5ba4c698036007c2764c67898e14642754c65921201c2631c6ff0e1228b2630c4550ab51e66433879898bf28f429789fc98bb006c00f84ee98b71d341c9876a98af0ffc62b41b7836e0d441494c5980ba035c3cf884d0f69315e06684fa98ab0e8c1674c53866e04e2628c9470e9e30825e3c721178d30ae3908c2a978f2f1c4914bbb8dfe252a46bc88911ae2eea5c2c08301021ac45c24c4f8a5e2bca410c85f10411eee42f87ba989b30c455cc88911ae2ae2625c31f0e3d3126332855e988f1d446104c458ea630823bcc5170ef10c061808c1c8fdb1ffc3f64c43812a2f2a180c301128d31063328344987f017c0248c3d813604e257dc88911ae2bea61dc2810df930e644488d717761bf261bc31707b530d625481910bb91de638687789867211c4164c2f8106020433886770dde1ac449e4c1f8c72307a615c94b06030c046184c1f924a2bce041807d15e5214e42a88529827114c3334c0f83ea135a602c591173310145c0cbf9185213da58ac7090a112b0614286fc9577131c2844a898be62a22411c823162a0a52437c0d105b62f641c28bf1056921b615a8ac105651e763ce805c90bb034420284fa907f033408b47e585ea2e6448b4781965e0ad23bdc841107d0c064a3830110b91de62638a9e86030c043a087790ea21d544a189410f0218cc31f877b12711e0646b88891576303a3bcc3010e82235c0268049111216342648c0506020e8c48e839312460ddc3bc874f12860b7438b894712460b74024804d0b1a2f3442c87810fca1be426480fb11ae012c0248889001a04dc2af866506860dd405e8b81013d1de637c8049009a16342648933128e248c07d856111ae012c44489410ed62f3400685f5026e24d42af86790cca0d0c1a383750e6e21b443789150ef20b6c0c887f5077d177e09b8bca8603013402483010bbe1bfc3a885890b1a304c37c8be397c60cfa609c4c9181f235c4448c048cc3190449245df860203ec02680491286177c3aa89470b122f34359874d0de21bd4383833f12721544333868517c9177e33089430bbe25025f3c725128d2f8e09b8be88cc3250c07d86610e992e0606682b48cc325045cf858b8d86301a180c8d711122ae407d8063009a012c024830106ea1d5c3a987591282250c2c685890992177c330430186021d443aa89431282162c2efc707180d162e07d8063009a01243a68b810b16177c02680490b162f7646b888915752e064a3857710bb1c94497477b8be624d2180c0fb00c60134024858d0b12132418086ff0cc31d342efcbe9026e157c1a2866308a90c06180891d06be248c4a3834712861dac16e8561010602042ef871710b61de443787370ce21bba180c049009a16342c484c906be251c07d870b0e9a1bf4180876b0bbf1acc5e643018e16018c03088d711121d3c5a382fd058e18543688661001a02541a240fb8ac2017c46b804b0092163c5f18c0f183a30ac4a080fb1286177c491877b123a2e0417e828110da17843a38933168e2174078883b017a1de4153886f06020dc25c0c77b123a177c60e804d009601241ba8b8112422de42a685e10b112e0639389468ef7177c5f180fb128630ac4a08c1d181e24ac2c7856100c6017c2f087470e8624cc2e5854b0a9a248c3bd885d10721e04413886d17b22452436c07f00fa0c542998c1e90bb01fc03e85d70bb212a40c88925122a14bc18a8c1e8ef7248c4a3808300fe01f4025804912360dd41aa82d3185e21b443788730f021de43bd882710761f7c2eb85d9052a12a40c880a1124a2454297844502320ffc06684fc8fbb06445ec8749985217622efcc1d01f60cbe3a98942860330741a38be3185625044a385610e6e1c8c39286710cf224f449789350bea152c3a4832f0cd9) (ReplayFast.packedGroup 6 0x73c3de4d7582f6027a3e4c17b0ab9064e0c987930f9135ce2ed845b0bb135c60a5808f018d35be0dc8a589adb02ac5a94d6b9a4a2a5a6b4c0bb02b9359e22e878e9acb118c25f4d63869a06441df4d619236002c4174c9d8ad632720b3c5f31705048e26384ec8113059c04481229abf05b42cc8a96964b2c9414a4d1f8ade347a6aec08709f1356e2fa86069ab312842ed4d578df218826aac3f50c11354e3f08b65020135462fb86209a9f0fd42734d4d832631ca6a5c0a509b1352624184f69a8b1e646a28a969a8f1c043144d458f1a0f943b74d439a4a2e5a6a0c5f50c051dce3cc8a970f3a1dcc3c68d2507c934fe1a48d349a7b27dc1bc89c49047208c26c4d3b8512213269cc71710b62c4c3cc879d152e1e3469283e50ee634de0528b5287cb0f9426b47b3856a0d743d980d8982b247448a8c15125534d60558cbb1a672dbc14a4d31815a0a52697c00b005d2c0e2f98b029a5b17d434686069a5717cc3014d2989263302693c6b10c3d34962b685690ee12c660558b19172d348e2b48d1e9a4319445004d1f894a175a68ec2eb0e2d346e30286010472071a68ccb01097d345e13483bc9a2b09a44664d1394ce12a45024b4196822162688c7a70161343e24c84189a1b17cc380861e9a1719345394d098df20b22683c7ab0f21341603d80770bb5340e5218a250b2228d2497c92f00161fba444c2691111001e00b800710151ece3d9879c9a03064c3ba87c899ff15a41f684d699fb33f417882e712dd33f64ba82eb132133ee67d82df05d6263267dc96f05ae25c2470c34911c1168e67d8cfd1466168c5114cfd8b2a166c5104cfb949e28c42c88a4099f308543354cf7891a125c2224cf586f20d341de4cf3894e128c3c74cf18e4628a2677c4370ddd33b6391884099d703141b582a699d3034427e4ce782f604ea672ca4f0aca2902671ca5b0c8e262a670cca10ccd337e33788d504353376393872313ad336e018802d0a1d33660bf80f499af125c20f4cd58e4a334e3918a3899a30dfc1c489ac999f018c02f85ce92232444533867714a931be00e8c6e999b126c3698ccb80d6173a2e6c01d00360aa22e4c5cd00da1722664c06900ca173a663c7270e42277a662c17f01e1330e27c8cbf97e20ada65ec3f1087d32260bf80f6807f01f401f4c13982625c416d894c98270bbc16c8950922319d433c8a52921b257406889b4921313b40ac84e691d70a1426586fc81f703ec2be88ea920f03ac16449038e4a23fe39389ce91f71fbc2b28aa891d30a1447448f7851a00b401782c491e700c4017862891df199c46a869a91d7152c2bf88d500b523a605e88e785520a9c11b81c891c71324227854b07f6139a470c2e311bb06e414948db8a5e1c7a46ac667045e19ba466c19105de0f12458c22b038d22261bc82d903aa0acc441cb5f077921fe2fa83f718250036462800c90e322b4438486b915221aa434c8a110d1219e44c886690af233442b485591922152426c8d1109921064608840906b229441a482f912a20ba40ac88d1029203e45e880e900322e440047ff91221ffa3f8c89d0fe11fbe45887ee80e3222403847cf910e1f3a015c0190055008644080208f9b003c3e64041803a322201fc019008100f600c803c8073006401f402380ea008a01bc0750071008e01180368073008c01c4071910601c2005c00b00e10036483800c90e323cc006486b91de0032434c8e90019219e471800c90af2434006485592120032426c91100192106481800c906b23ac006482f91c2003240ac8db0019203e47f800c900323ec00647ff91ba00323f8c8e700191fbe47b800c8f9f2354006406780ce0032032c065001900c6018800c805f00bc006402b80560032010c02100191f3643f800c80d301a4006402d805a0032023c7f1008d001e3f880068f171fc43c5405d906a01723c4c8350f111e4e42687928eeb21343ba47cb909a203a3c3c84d0f0d1dce42b87728f7f215c3e647b390ae1eca3d5c8570f551cd643587348f5321ac3d447af90ce1f3a3d2c8670f5d0f7e43883de8f4321c43f7408b8ffe022a3cfc7ff0f7d1e5e420882e835b21540d6473590d21cd2243c815090d0f7e40083de835b1f2c0d6408b8f4a022a02ec7a100b91e4e3cf805c808f1e5c02347918f22011a3bac793008d001e3ba80068ee71dcc0034a9b85c232fa013c027153531d60188c74813b026c04e4c4389a2310a2efc4d10bbd32962fa8ca496ab0e8c5aa4c8f863a323a56dc70f1979209e387882695b300c456d40d9804a0362207c5f715b109ae03c826a832701dc0c9419580ee0652058c013016106f600a81bc81af009406b41dd804e07720edc02703b51036014840e87df00a42064017802e0fba01bc011006d12ae03d84aa8073004401c40af802602ba1d8c703076120de187883699070c2c6414c158a4e3052463c01f118d230e00f88c2964f00b45934af58e1a2bd220fc031083d10660188418883b00c420e441b8062106a020c02b0081131604184c4897f020c25f44c38106130a260c0830981031e00d80c68193006c06440cb8036032a13dc08104f509e6040827884ff020413f41a380fe068a0d3c07f034d00f6015803c835301fc0d4403f805600fa56ac03115a903be01680ee81e300b407840f5805a03d2079c02d01e5079e01781e681ef))) (q (q (ReplayFast.packedGroup 6 0x3562737c0d1110e220400787df0fd220ac0518293056e10040d5876f1abe2a5c2018ce89cdb393c450800910ae0d5470a88b5032222641698d35077e21ac3fb8e6b0fd22b1c4564e6b8a3231a2734c3850ea2234270ac0091c29399e33c87369ccb013c00f801b00a613b46e184c90b11398e55588389cc3079c3104e5f8c8e22e4455c01f003a18ec4554e4f9c9e39764688e558e42395272dc4791ca1396612a821c97b71c5c5ed84fa9caf007c00e86089cab002442b4e53899213ba634c4c718d12ce659c829498bb00242b58c5d099221aa728c21900e1393e00487530eae2154726c8b30019392e06a84f89c930cf433483470ce21cda723c85915560ada459c01f003a18fc31988b2915722ac45e4e4380121bc43838e43101d391609a855b0cc60d12721c01f003a18b4720c605117138fe39287ee9c431c8c42b445b8aae23ea0a3c3770b1e1d320a1c0cd01ca38820a0c45908b6135a09fc143077e050409f84d88287051c0a184d89c7b14942864e3b8412224271cc69d0e7938de2c88bf89c6b1b3c0384e3389521772717c1df072a0b12714c5771c0f1fbc637c72510ad23760048e07001a237442a86f90c7e31ba6ffc01f003a37fa703c00910ae380437d800910ae381c42d8b3f1c5e1c9c3a387f10e4a1c8c1d38337074a1fbc420855f08a201c2703c00911ba21543ab88a11c0e226416e8e289c5f1d5445a800910ae38bc3ab88a10dea1be439387f10e4a1c8c14187ef108220bc35983550e9a1cdc2e185c10ce201c4718c2190cd138be37d8c5d801215842b58c5d10d5381e0048e0710ad38b61c282b29c571ac45bb4e2980122374713c71710a931be63788b89c47006400e8e229c4b03340c281169c4709dc1074e2189f222b246ec8dd112a0a0c44e8e1f8012387639388569c37187c31286bd03cd3866468872110ad384e027801b0032048408e80e3034938160288019003a37d6105820f049e09f246ec00911ba215a629ce1311692c7e593806d0835237662986f500122374168871f0a4e205416a8e0491bb1be463788b918a637d445486f5003e006400488dd0a46110c38f8415101e2c7c055888d063a385a58fc009163e385e31887fe9c0b381c4334b1f98a637d445486f50df6002418e8319060e22841aa82950fbe21cc70285610ace15ac3f788b50b5215646e78b6891bb1be463788b918a637d445486f5114a0fac46e87e1163e385c45b88911c321c7c28f84dd0ad622d270ccc531bea22a437a86fb00120c7418384dd0ac2159c2b587ef116a16a42ac851f1b9e143270bc8a50df231bc45c8c531bea22a437a800901562234293871f063a19243ff48dd8df231bc45c8c531bea22a437a80091c2e02ac44685270e3e0c6c18e88a10ffe0d5446e4e178df231bc45c80190012007414a829706aa06e443488910632083c13b864100193856709885698a7002442b8c531c271d447004bd181562f445ec4e11824204740b881a4972306445cb8b910bb1314e0048c5310ad383e3a988689c1706446f9c3550bba305c39b4c539be6013c02985890df61634634852f0012229470588b918a618bc4074c539c021bd437d86f9009e0024707861f083201b42e084910e9a314c2af4e0f8d86383639188c09c171be46374df38012215c7038df29c1319e40064e07850e380e393889c9bf309a43ff4df38012215c37d8c5d115222d42b58e03114238144398821009e006c00c87270e4a1fc43f782831be637e44178b971bf62232702c6f9003e002400e87270fe20a0c41783550e421cdc46886710e9e181c00686791171380e00488570ea6380639088d09bff19c433c8607117137f65ec8abd172d37ee08b871d023137e637d8c8901ee05dc2ac4df38df606940b78df30ab137de249855c9beb1bec28c8c689be705d40d24df185ea1c5a340c6811bdf0d5c39b4db38a2a36ca6f6c68d0d16016a6f5c3151bd3030c1534de780ae015434c4de5868e0aaa6f1c48b083d2a66204840b15313786068896c9bbf1bd419f8345045a0dd26eec33f045a0d126edc6fd012200c20c6c359031a0f126ecc8e30ab9375e1d1833c9bab1c9c3cd89d08edb24cc0058aa8836b06d43b64d278bee349a6e9c2fd058d374638485c50d9a1d326e7c17701dd3736240816d152d372e15a8247056d100620084fa9b93078c183820a8147028c14a4b4b89d613b40ad8b4a95c733ac5714dc78076110a66fc6f919bd371635886209b87006c00f84f09b83143c6dfc497083536f604680c69aa715dc51f4acf81562e54567829495ef0334445c4f901fb2f6c38b40118026004407e8af71aa6222a6ddc1031b731e7c4184b4d85ca2d326dbc4c90aee13aa6dac5b50b6234ba6d9c4c709d536c6014802509f536be023881a9b5b17cc5bb4dab8a5215dc2648d4e9b531c0438f4da785de06441e14da588ca0fea6d1cd7109dd36861948cc71b3f1cb453c4d9d8c86296a6cdc5330e3d36663bf88429b2f19b43338259043536560c781450bb1364e3988a6c9b23131c28b84e69b1f146c2754a95952a0a52679c07b19e534fe1728d3e9b1b039c1644a9f8a462a7a6c5c70111b5362624584c29b0f14bc6a74d8598ce35c45a147c98f92155a6c1c6850c0136063d580b09aff22c43364d7d8ada02b426c4d7b89a20a2437e4d7986fe35de1a48cba8f7b) (ReplayFast.packedGroup 6 0x393c1dd44a581b2028c44680e30032006c08c81731c9e00240b7828f0776387444e43bb91ba014402783e48337393c450889905a6237400483bf17460d1c63741238a36048a06cc0a3111a002406c81bd10d50366727819b11a2029c051888d11ba002439587290fde210426680d90e06149c37e8aed1c2617dc45c831d1c2e203a06cc4a51c9e228444c819b11a20e1405388b5009e069427980a3111a0b4c147801b0032002442a8d3716a61c5c056885b10c2216443188651626204c555877b0efe0ad41598d17019a0d4408c811701b2149419083bb114a07b42ec85a100451296004819b11a21cac3f784cd0e52210472788a111320e14053804f034a028c44682d3003600642528e130232033415a87ed10ca389c46e80090e060c7437e8aed0ffe17dc45c8631101d12960048e4f114222640cd88d1070a029c45a804f034a028c44682d3051e221c440801b0032003c29388550e2e21644328b0915561dfc15a80cd022e0c84252873d0b4217542cf83bf07860d4464b8d6a894b226472788a1070a0b4c42c8aab0566073c432877f00121ca442080a7116a13cc00c801d0ede12940c58e6a8edf1a7435488bd0e1a3542252ce4f11422264169885915560d7442d8b6b070a029c45a80a3110e220400787b3152e0294692842986a20a521f2c375067d066e004819b0b7a1fbc2e28071009e339c46e87330fe2134c1f2440d84320d121f2c72f118106f628d8c6881b31c5427980a7116a028c44688991c9e2284169828f110e006c00c800f0e2e216c430885910c621945898b6b10262aac3bd877f056a0acc1e180cd0316046408b8525064222940f680230002029469b84db052e15a41f587910f7e06f2011c8871102003c06c87b10f6a34943b887870f96129469183e907ca008c3b7842903ae12042064df9814e028c44688991c9e2284169801b003200246fc82b5019a046429388550e2e21943bf8d169bf3228400487e90fda1fdc43283bd1c4e228400485270e9e384c006831d1bf1345e72788a111320b4c1de80a3111a006c00c8009019a046429388550e2e216455581f10565066e3848e4f014e013c0d284f3116a028c446889911420b4c147888700a2003c004885706ea0d5473a819b0a4e149428d8855114a22a4545856b10b621644328d3716262cfc5b58aab0efe1cdc1498b59056a0efc113818b09ae03641f487710f61066e72788a1014e028c446889905a6006c00c80091c260464066819b10aa0ad43f688651515066e72788a106aa028c446889905a6002418e87ff056a1fa43a787f71a2e0032053c051009e0a3c72783751caa234400480a710e21c242d980a3111a066c73a8e3a9c6b1b3471a4e759c9e228444c88dd00a200241bb83790fe20cf473a874c8337148400d80190336038c08c4e3b8012029c4388e5511a21c2472788a110ae028c446852111320b4c39287ef16d2033415a87ed10ca393c450889915161d4446447d38fa6077270ac25f0765029e70a80a69a63237402780090b6e16e42d68ce700e21fbc397873310821fc4269c219074a0d12053c0a3111a002442a80a70a6e395426988d0975b0b4c5d64b5986a634c2269c8a50c961d5446241f184c6073c00c801d03e238ea200c71716b20efa09dc40309ed029e200800910aa226427980a3111a393c45082d3051e006c00c801d014e0c8409d86f309a639dc46883850e2e21644328aab0efe0ad415980cd039e04640c28e6b9cd60f0a73bc28f1c9e228444c88dd00a2013c00485ad1cee0ddc1bc874d0fe20dd419f833d026a39d273bc0a3111a393c450889905a60a3c028804f00360064004871710ae0dd442c886506aa2aac3bf83bf1b9a061408c413b801204ec42a4ba385a60de45d14e7584b201c4364821c9cd7098c104413b9c9e228444c82d30e2e21943bf88591556028c446828f00a2013c00d80190012215c1ba83551b9a04640c283bf070a2344721813a9b9b22642798e4f11420b4c46e8009019a03dc0bb82b502fa0de4637c33f0fe104ee051888d1c9e228444c82d311ba01440278009030a066c1df837706f20e143f888d1067e0cf409d85ad0e9a09642f5821d196601c2200c0a3111a002429688571b8615dc71f40a780360064004811d024205c407b40a39132029c45a8c6f0ac2002472788a105a639ac42a88571cb621ac27488ad01a20d544438881001e2e5442d885916d62aac57580a305260ad46e582b70356370c27d8bd90a52373445284010edd13a600f801b0a2a131c2744e6d84162242637c0091c9e228444c82d31cd621546378d6d1151396e1aa8ace98df029c45a8009003e006c63787ef099215dc2774c6f801231ba053c009014e215a6b3cb9510b62c4c5cb48fb8b222f62053c0091cd6215444c8e4f11422e54432877f10c61dec42d8b6b167e06442e882d3051e2374443888100a2013c0078355014e0dd41498cbb044a0ddc1bc838107061fc419e833f1ace15bc47d8771026a2a5c72d8cec9acf06444438881001e2dc439b85dd08fa359a735c8991c9e228416980091c2a22d442b8e6d1cde0e144358e6b11a139be1aa80ab0ad6208a735c8991c9e228473683830702002442b83551c2a22d40c882d31cca39ac29788ad114a39bc41e8c5d1ce717742548e718e9e231262ec8b50012317447d4d598b32)) (q (ReplayFast.packedGroup 6 0x1584391872510821fbc06c8c5d1a62223429b81b7114a1d3432286f11c8103660048001112a226472788a106f21fc442b80a310aa1c943f7872310822a2c42d8b3f014e158446e801b003a0aac36a838511a20ddc028805302de34c40cd869b036e1d3437886f301b219a20dbc8dd0d921b2c72280708337007400f85f50c09029e00487371cce1c8c053416f8012028c42a8e4f1142226454588650efe218c3bd885b167e022c45a8c5d03221cdc2ee86df0789028e0118001112a237400d801d0e3a0aa2011c001112a393c450889911ba013c00f801b00a6002400e802306ee0de41c287f111a2028c155834710ae39942c68c5d02de1cdc0a287230ce222e46ad884082df028c00088950012226472788a10046237400d801d055622d41a382a9070a2344045887310ee2d6c3bf871711920c4c18a87ff102a23341348e70828b0d1c46e80090e6e399c39187250ce2231442087ef0d6605142e185c100e2134c10c85550cd505163a686f10de6392406cc3330ab1028e72788a11132008c1c288d100121d54051800c814f37fc42085f51171028e00480a311662152051c8991c9e39a445040238046022e000889511ba0b442e640238002225472788a111ba006c004801d00461fa43f687f710ca1c5c46482a905560c4c18a83470ffe20541df83bd04d20644462875b1169008e00480230fee2d6c71388990566073c15a80cd0002225446e801b001200741548313062a1ffc40a81d501a222f44388ae7116d010e1f68d07015d008e44c82b30002225472788a111ba006c00e82ab068e0362007c56709b1000672e8023014e028c446828f1c9e006c00c80091c3e1fc4000800f01160e9c021408b9c9e0a3c05380091c3e1fc4000800f0146223400d80191bf6022c0048e1f0fe2393c14781770775022e727828f014e002470f87f10002003c01180a3111a006c00c804381ee37ea007c8dd00a2013c0d2817302dd00060048e1f0fe2226405380a3111a393c45082d3051e2374028804f0036006442a871710b22194555877f0002003c1bb804307ca0462021c0091c9e228442a8899004622b4169871710b22aac1478051009e0dd46e6400f9132029c051888d1c9e2284169804f0036006415a80cd03360462000c899004622b405388b50012215472788a105a61c5c431877b10b22bac55580a3111a0a3c00088a9008607b41908145001e0e040e982b2801f393c450889905a6008c45680a7116a1c5c42d8b6b036e2d6442c8aab175a218c3bd8b130012387c3f888871102003c54b8d391a4a1dc40e8814105660adc04585d6828b006c00c859918e6389427c40439132002442a8e4f11420b4c38b88650efe216455580430702325c25283bc8087393c450889905a6008c45680a7116a002442a871710b62dac00088a916b221645558bad10ca1dfc02182b50566034c09281450356129414941458e2e216457588871102003c69c859909ee2a6420387d103b904961a8829304460ef2021c023014e000429e84211c9e228444c82d3115a22d400488550e2e22a442c88630ef62bac70f87f100860ac404584f707fe049209dc6330019049645a801f00320024220849f0bae15ac42b408b86ee1c5c430884711ba0144004858f0b2213d43f7808b117a1c1c3a68e350d9e1b0c09a821d0689022e308869d1c861d32021ce4f114222641698023115a029c45a871710b62dac5ac885915562eb4432877f15d62c4c4438881001e0adc27c84fb0b22357c2cc87c10f3a049440680430116135c1ee802707dd022e443800f0baa34941a882250525010e052808a8003226472788a1004622b405388b500122154169871710b22aac5d68aeb0146223444388810a6222940de83810b3e010c00080d3056e13e427d8599080a1f4c3ce40438e2e21943bf88630ef62164575885b16d6221c44080431abe04ec54b404389aa221c44087a9028a35643eb8042828b063c1dc80b10529010e3d484d50012010c05884a50529010e0218353052a0f140a28e3304d5167e1478e4f03da0c840048e1f0fe206f41bb80a70146223446e8051009e006c00c859f019a045c1f2c1a502df05bc1f2459f801206f41bb8899004622b405388551c9e2284169871710b22bac55582b703aa22f438384f90b1e1d3435c876a837b00240de8854833706140d2817302de066a0dece4f114200240de84a586aa215a0dec8991c9e2284169871710b22194555877f056603660f883bc8047028c4468e4f114222641698009094a149c42a871710ca1dfc011889d06f20d243968ba311a206146fc402391320024051888d094a149c72788a1014e22d406c81bd115201ac1478051009e167c0bc817b02de04d43f7856300460e1446887090e9a0dd446e8051067a08742d0c6b30ed5008e00480a3111a129429388551c9e029c06c80e3037a22a444c88a105a622d469b828f0036006408b832103da1c5c42d8b6b16b221943bf88630ef62164555886110262c4c29288a502be13cc15a80230565167e72788a111320b4c051888d014e036407181bd11520024252852710aa22d438b885b16d62d64432877f10c61dec42c8aab10c2204c5898525114a057c279828f003600642cf837703020e9c0b982b50566234408b83210e5607b43f784cd0ab2158469b80239a2e0d44011459f851e) (q (ReplayFast.packedGroup 6 0x14fc01e8440916f131c28c84e6916b1c844e248b388ea056c02d48ad83c21882455c91d0016219a454c9f513ba31ac4e1484b8e1e1f42341c227036a1184023884b0d0522962648df71685228648a800b1029227616982b29133063c2b685d8912b1bec37982c7059605f40784891888e378c221478f92de267c4c689a3132222244c741bb84ce1e3a027c1bb009d0f761ee84f6911b132c5f4400180022b8a443c0011b6922060008dec907f00045a548138002376a406c0011a5d019e00080668fdf000466447d78002338207dc00101f501960008064805b000401647d3800223da034c00100d100be000802e8063000401847d1800223ca3e5c00119b51a5600086948f7f00045c347b5800232823d9c00115bd016e000805a8f63000455b42998156064414c81051a861e1401b478782b6053c1a0476f88e60fea36fc531018d1736298811889d3000437a86fb09d1167e23284528a5b08cc13e44e98a32336a240c14d027111f6115821a880f17dc383862888030a9c155831303910fbe2cd886e87db166c2eb43e586aa1cda0dac3ed07ce06d21adc001005e00c4316880f056317dc358862282cb13ec24084f880e3033c27c816501fd014e1768ace80470bfc1c68ada803f0e6417f82c48033034407f40098bee1b1c718400180120064000801f112a0bf442a805311720be4011404f86b62cc200fc009003e013c42b405182ee03c2027c00100e222f438780090e462104028804f051e0edc1ba800111ba002439087250e4e23443f787f107462de46eb81f1026a394200fc00900a622e40008019003e21a214cc35103760a62102c40503a3164427b41bd81da05c62df850c8287106c289407180a622e40048001003201c418381bc814f0d5459840718012014c70b88b8803f0c0c42a82ff0045006600c80010012395446883990ea6050a00cc053117200240b888550032007631f800c8037127c2204019803600240b88855040a22744508009056220bc1a4817110aa014c45c81d1003200741bb87170c8e2194448877f041e098c1de401b803e0064004801b10e2029c41a83e500e212cc208844087cb00240b88143840a2152038c00107420e7c03840a7801205c442a80530c8a22e200dc00902e2215402988b90a5a029c004817110aa074438b885915d60f9400088dd00360ffc27d8407019a22f416482cb03ca104c1d08070803713cc000801f003600642208443097a12cc2a0847d116a045c06680e1028631ec038858f11a21b041cf874c87cb00240b8885500a622e4000870f07dd06f63168854836f064407f41718012215c6298009056220bc02988b9014e22a445085d11caa23440db888d02e214ec45283eb10ae0d542b584d7104221cc7338e70836f0024158882f014e22a445081d11cde215a0b8c04f0036006470840a780123864004817107ca2054158882f11421d4442b88b506aa3174732852f114a06dc0538e70836f064443a877b1ce505c600481b702e238a42744171836e002442a817110ae10040de8e008803002402987231082000446e872111a21c2c1648cc50e9a1d543618a6e836f002442a8171102a0ac441788a1116a06442cf885703a2000446e835508020ddc0db82c88b3f014c45c80010032007410282c10c8e39b2296c6451149081602988b9000223743168647117a209c448417180a622e400482b1105e228400088dd0036006420388bd0e1e05c4296847d022e215c1aa8205104e008a102c81f10ca1dfc02988b903a2000400c8009003a0ddc16083bd04c6081401144a58b2213e223ec00111ba013c08681a502e60b220b8c009009e006c00c8121023a370c0b88e290349101e029862d11710fbe316880e87cb006c00c85330242370c2f58e64848f18ac00641d18012091c4648e5511a2383c00482d1056220bc17181d111210eee2b584d68773114435a866683a31d3c0e842b191ba1732123c2d100a622e40008019003a18b445e8e5f1122078c10542418aae088e24d866683e31b242e0874c83bb0e8c3a641d38c6e1ffa045c25b03d1014e72e808b119239c436a8051003e014c00e86090c0a17d434b41d18ea638120dec0010746380a0b7cb3f0fe9022e004808b11561ffa045c009011621a40b78e4c836f1c2c700419b907e13ea0b7c00105fe388a045c00902de20bc173808a82df000446e801b003a0be4154408b8012237400d801d01160d1c15584a5105d028e12380a2828b06ac14940a384820ef2045c0090116003442b871710b62cfc0008009014e1c84393872518ba158439188d10fe21fbc420870b1a620e8c0db874c8117002472b86851c1a215a011c6470ffd0006004808b1c9e228401180a310aa1c5c432877f00020ef40f888990012028c42a808b0e2e2164555802305650006000889511ba006c00e8de481b3177423e84aa8047000444a88dd003600746f280091c9e228444c838511a2008c0518e4310a9008e004885719da008c4628e4f114222641c288d106ee007c00e86b30e9a1d5406c88b90d0a356a06cc0091132393c45083790fe20e144688001112a0364051885510ae2a2c42d8b3f06ee237400d801d055631740a240d991ba013c02985890a9a170c2e084d300e1008e00480a310aa393c450889900460de43f888571516216c59f838511a20ddc00f801d014e) (ReplayFast.packedGroup 6 0x311e697894317a624946738c1b129624746838c471c8e306c4a58d070e2d34c659782b69a5f2f4c49283011836252c38380fd010601f42978445111a204c2754d23959e2d0a5e9cc1b129619143208bd3128533261cc8afe976303f460d894b18a625045d880fd1836252c629894117aa332268bc3ff082a13ec4954d0785b60b84197c32f1245339e0e780fd1836252c383862119c31b0c5cf4c538e0e1ae43104c47819a034457a892a987f020403f82ff071a0f6a3fec2f70ff90ed61da83da984f17642b18b49125d302e2998da8980f2f744974be785ca39ba5a7c0fd00c2017c031872b0dfa13244974b4b8502374a5a4cbdd0df92c6e3218940959f01840258be9026e086a28ec0910df905b64a3851d183a020c0b68929159e2494294807d088e1d544a0816d12522b3c49283f518152b3e60d894b0eaa1d445a489409597018402f80630992314a3fec38d0ff9234e040807d00c2017c03187170c72191432882d1127224d448b8b1b041e24740e182d71ac105b64a3816d18410fa62b983e909ad048603f807d0092048408f808d01951e8e184871e837709940dd45a787462d3a0b6c16d0b4e1d444a1875912461d544a087a3180e2d0448e864d15ce245a3d1c16d0ea2250c3aa8acf1281169e4958521010601fc49583010b6617c22d2c2db01560d5459c8b4a819f033c2d284f88b170bfc4134485890a3522198c4d1159505b61988915128e1744469807300c2017c0318be7125e1c8439387231296248449e87550b5a1d643a8892312860bcc5f9885915562bac613858b123a03445ec8dcb158e05940b687a30b4d162e4a189410e16162c3a64c2786ee0e8c563891c8663251c198851d988e250a198c3310a3a24d25dcc56709ad1476180892b128e020c03f806100be018c392892f0b5214742f843319256245426a894701fa018402f806306622ee43928721125e252c26687090eb2248c61c8e5b1ac12f9607e85590dfa0a0c61f4331860224ac4a380fd00c2017c03187250e421c9c497894b124216a426683310e121bf25dcc91505a20bb417a891b122e070c5dc4bbd85060aaa28ec51d17792f7e10d866e970f09a41e24b4b870a2b1a567c537184d1b665558ac68d3318b44a143c18db20f02330c0b5022d185e1bb8cba81fb251c61580fc8c2704dc1a140fd8c26185c4a186f7009a03f449484e70cc224d41fd862d0c7e24e44a0869917c9198630b89430be6307c49c40fd81fa184c330861712861bdc3788b4b0be624e45f4808d0a1a2b3a5a5c61309aa185c4a1804d126a0ff45ef40fd8c2e250c37c80fd122a2d2c16882ed05e6246c49182a706be30c25a5c66100fe020c30985f112661bdc27589290ad6185c4a1871710b62c4c26b8b4b0c260f8430b894317be24d207ec07f0c261bdc275892900fa048408c82d117d2198403f80830c2617c449986171286037c06e892b01fa2e1a650c7ab015d184e5a586128c2b0d3c14a4613926a185c4a18083010201f4025804d0c7e191431686471282249449c891719421a6437786150c2608341048441039a0ff418585290ec919863308c2099b71be437882ff05912f9630b89430106020403e862d0dde111430989388cc3185c4a186610d3224e46708cdb124a2f94041807d0bfa110422384ff19ad3386025804d0d2e17d434d4699809601342fb85f30d31336e65089390c2e18e44a14ca18bee17cc5d94c6986aa0a525f5cdaf09552d2632589428cc32d2c49a8661169225025d8c63f12852d2604180810e861bba30bc61718d224d230bc5fb0c2e01345d8852f124a0fec3178b4912712ec62fd8617009a0ff45a489390c5e24942918bea969319844a085fb0c2e020403e85f7176218543098b49122e2f8638e820c9763020c040804b009a2ec2330c62b127217dc5cf461786021bdc041808100fa012c02686611252139c2758c5112822f8449a83fb19422fa405e8445039a185c1048cc98c86245a650cbe1126a3144637894097c331444a086f70602198449485f31b0e24e431a89248cc3198462889408cc331a449a8661009a135463483fd17c131be315893898d317d45cf4c5d826e15725acc1eb04112d2e2fa8bcc96831c5427982af16962d041db832116b22d0448b8c1b12961d54326894098a71c944974b5989e6314c1808b5898a7251c2798b4b05a224cc38b885915d6012402689290b1a2e1e2798b4b05a201fc03e806100be018c2b58b530142046406680f709f2129404c80950b1e15644974b5980fe01f402f80c3023213ac04c80f68efb1df43104b4180c6018402f84f3055e2d2c1888d61062e248c168807f00fa2d0406681190142251c1aa829516d6216c5454b4b80fe01f402f8ae29683306c4a5808300fa0b445a089410c96249422283ff17b52d0638389470e462f6c49e83ff1a4d2b9e040807d03c60c141064ae38242047c04680f68c4f1bc43134adf8e1e1bf256dcb410e2d2b3e305808300fa018c31c88f712492ade06184ea91ef107c22247fd810201fc3fe473b871a1cec0a58aa28e770bdc15345a78e76169a341c723167e2c4c2b584d71a9602b4341873681170b2c04582c891a30aa4152815711a123ce14182a511bb0d941b3805a91a308ec02d48c98eee2142462c28b10cd230637a833f068a056c116805a917b0c4c18a803c9173))))) (q (q (q (ReplayFast.packedGroup 6 0x114c26483b5157d0dce1b989408a3b062c5da404985d214743ae8941009224f41b9c9470cea066a024cad101fa0184025806300921b4c1b98669076b2fa4145821a86e72b2c28e8ad1009a10841fc806300c201243698373169e252a1b9c301008624d40b680fd00c61c0c334887f199e348a024cacb009a10841fc8ad1008624d428e80fd0e02180c5f484cb0dfa020403f806100be012c02488d715f6071c5f4831905160dcc1da4ad18ea61472567c709098e1bf228ec94712863084325851c91a7234c4a040a785ce029a565c0fd008624d41748600957305b4499806100be018c2c78591125e2f745f24a898e160a1c1d182c692370a0438880e505f60b2a174c67105d1204e3a98c1c85d3066c4a341ef8daa1daa0cdc2e9125205b4499856b00c2017c0318c4d033607bc40989431236250454488730e4a1cdc393892f068e24846108393067a2b3c5514a89808624d441084d70c660f8432689391512245a48dc1ef11a71c845cd488d95a2110228ec757128107be0f7851d10e62d6c60c8813989a03f4030805f00c61f9448d469990261bf228ec1ef02da24cc0cd8c4d05d224a42b580fd00c2017c03187210e4a1cdc4a5892f0a3a250c37f8b488a3b0d1c0b689330ad6010c49a80fd16a6028415581c3122e2f74442863b127107be0b689331246066c62682e9125215ac021893501fa018402f806305a207bc3928737125e0d1c15281c3122e2f7417882d90dfa250c382891c83df0b444918043126a020403e81ef12860bc4606891683df21d43bd887310562084168892302da24cc07e807f00fa018402f806306b2245c17782d9122a305448e84d90e0a02846458117124a033463d894b0dfa2f74497874f0b222fe44a0419b85d224a40b689330ad601fc03e806100be018c6b081ef05a2147434c892305c60b4c1f282e5122e24744398915182a2f54410882b024214ec26c8939124a0284202819a8d33311428ec2d100c6018402f8d6105d224a40b689330ad6020c03f807d12860bb417389151246048428e8873104220ac5ad88d3124a149449584d909ae02841f0811718ae110228ec2e7124605b449982e9125215ac393873712420d1c5ce41ef8a3a250c0f7806300c2017c6b082e9125205b4499856b10421a620f7c51d1286018c030805f1ac20ba4494816d126615ac0f7869990e60f945e341ef8a3a250c031806100be358462682e9125205b4499856b01fa20ac0f78b9709b2135c48a80a107c21a645ee86fd0fcb1bfc61046999256010c49a816d126603f403f807d00c2017c031892f094a033408b831d1a3507be031806100be3584174892902da24cc2b58b9709e61fa43ef851d1286018c030805f1ac20ba403f807d122a30542938121063a0c6c48b892306aa0a4c14a80a1023203340f782b68a3b30c4031806100be35840b68933189a0ba4494856b00c2017c03187210e4a1c5c4a5892f10b62cfc1f2873712460d1c1c98be286b702ac16a829485d3010c49a806100be018c17489430e421c8c3928727129624f449789210dfe132455c8aec86b3010c49a808100fa2b92174c06100be018c1ac8d6106b624545ca82ed10b62dac1748049018e0244390869912950d6e17480b717d10ba656582e91272010c49a8c2b09de0fd428e435986b2010c49a81c311ae0d6c06184df86220aa21adc043126a0ba449c8c1f02da010c49a871501fa1f941fa84df0a861c841ad8c388fcb010c49a8359038603f4302451d8c722492174cc210e0e1f9407e806305d2106430f86c317990ba66108be90e0e223407e83010a3a0ba44a1451d8a3a319a174c7e5124a0ba4325894085d3010c174893495cb070c5d447e586b2010c49a80fd00c2017c0318c4f15e60fd44a185310c0a2a2448a81af1ac21f945f48b950996216c5b58ae512420a2c61088858e0e1bf21acc043126a245c44289391636250c32683589637245c4428939008624d462789250c9e0d62573c3851139221602189350c7618f44a18c4f12490d6e384894a86b32504174cb851799010e0218c1b1296251c17486ff01fa018402f806312350ba646b80431836252c2fd804b039a0ba448b874f16350ba602182e9122a020403e831d041d01ce29884ea8087250c17489151836252c2fd816d126601cc442862d0c8a18fc3238939124a25044a389170e0e30bc5738bb31a4e1d5c48e841512460b74495835b0e2e2d04042885b0a622c4c59f89290ad61cdc34083e509b2135c1ac8042960f13345834b73862214c40618cac92371bf43928c068d331c9c490806300c2017c6b080a11ae20a541a38355067e0e4c49142e99236250460d894b0e9e0ba434c893892370ba4637484b80c6107a409c4cf17d10ba6174894317622f4c4928c1b129603e42fd8bbf0d722dca174cc1b12963384174891b1836252c38380fd0c3e2e7c6018c1b12961c1c07e861f11ae17ec42582fd11ce024c4094c038e0e03f4310806103cd2e7e60d894b17a62494601892b19ce341a174cbd3124a339c60d894b0e0e03f45cf86c3188e250c601892b0c3e0ba448b8d0797aa247468380d1056e2fc468b42e9976224a417481b902da24cc58c856b128d311e60d894b173e1b0c5d88bd3124a03e42fd8715177f05b407e808300fa01345bb854107fa111a5d8cd2f1286311c5d881e3177d) (ReplayFast.packedGroup 6 0x348e02181c3161e181423988d09a2f1bc43798c069a0f133c07748dd80862372000c0431bd20aa40008ce7846e33860ad8370999f08ec11c82ac97d7175c6ca8bea994f1424289852501dd2486021870f05961894490862099471c8c52e4c9d892a13342af8b070aae32660a78aca98df26ec4e08633137d315e04680ee98a306046514389870a0e244fa883713b90ff61fe80590399313e02185810b06016a626c57d0ab9311e1c2873c988b30bc61fc4d11873215c618c721109930be6108c2b94f2309e3928a4098431c8460fc72b147d30765388c1b8e4229ca60cc04300161fc260acc0d0cd5303e1bc886d85ba21b2606c2570435301e02183f51a9e1804302890908ea08e402d4c038ea62eca5fbc6f90dee05fc6ba4be98922114a5f2c043089e016c2bd81290ab12f8e07582ce97bb0a2c4174bd78d9e1d32565c17715952f56097834297a710442844bd186ae099c1de4bcd8e462682281c58f019a140c27c8996979305f404f4bc7863a32b25dfc0db00c92eee2e18d60976b148c26e4bb3934e1c844d44bb18a3e14225d4c1e50c412e7e09b8066973b1c844d34b9b8e9e268a5cac46708a92e16392899896eb0b4c5e04b4f93b22d264e9862b13a91e3e4c8898f069a1e3a5a0c17d07592ce62af8557029e04e2591c0550b192c6e393898e95f71c9c4ec867913a52bce393898f07ca271a568c727138d2b2e04a8138957326444c6894f131e2ad616d83791ac52a66317862b140d25ee021800b005921fe4cf887f1489159e64e8a110ace28ca4a5c9470abe155c0a7846d0b19251e244846309850dbe1b7855f0aae053c238858c9287077c16341b781560b940db4941834a069c0a8803b023924f60ab837492730c1c0f4493585a603440558191158e21ec07f493396722b1a495c0430016215a494c443088a11ac1fe49259a7e25aa491c251041924860be8ad4923b2894318897a922f00ec107491584ba2032483c0ed0a192036021880c91af010c2e3800b1156234e017802d059d21fe4b18be713d906d614881b48ffb0b5456346838de221fa313c2890ff9188e021814b00b5161e31386228b0b161402b8586836b004c3414015802a06d245dc0291531223616a8bd0832701dc0c9487f8dee1f2a425c6bd1159204e3808c8a8ffb1c4448344078d86101a3f2c2ff1c5d1dbe1438dd68bfb095410d44dd8922106a1dac5fd0edd0dce04a8dce86b317dc420432f8886122c223429b8086002c407419b8e4e272a0b6c74f140d0486021800b10d103f643c807e80a30254028407f8086002c3e8407d816e027a031c04316e9018653c8c7b145d010e021894680bf03fc024c79f1049010e03e806300c2017c14d8d61008624d40b6893301fa066c1aa867106b2180c3008929035e0f842b58049123a012c5fb87e08093066c3388359125203f402189350c0606bc03f891500c6018402f829b1ac201f402480a712850126024892501071c14040c309191501fe03e806300c2017c14d8d6102da2f9c499407d983a0cbc03e88bb125101f61b989171246251c0b6893300922494031806100be0a6c6b0808100fe01f40cd856b0ce20ed442d885916262dac55580830242247426e8915062e083c10681af039e0a5c0508c9919251376031806100be0a6c6b08043126a02ac5fd84dd035e0f84304466183d60832090c06300c2017c14d8d610e4e2484040807d05fe30fc1078347194d020e0b689330ad6018c030805f053635841da885b1626135402489250106020403e82d105ae0bb4106891d122a078c0908525109622321dac06300c2017c14d8d61010201f438b82d105ae083448e81e3127218cc4694373928e05b4499819b0ce20d64494856b008624d407e860107c2303c031806100be0a6c68e8d6086b301244928043126a03f45c1430187ea13ba14dcbe90602250c14d8359122e0bd448a82df123a0b4403f807d01ba19821acc29b05a2010c49a808100fa3032180c29b05a20124492816d12660c045ff892b128e0dcc40e8aeb0fca0124492829b05a22ffc4958359010601f403083b509ee13e41ff80cd088a14ec48a8bd903d22f221dac049124a0a6c1688bff12560d6448b8701191624541778bd9124624743a987fd198e251a14dc29b1246204c1da47e58b362eec55c471b9646135a34cc0a1054d0a6e14d83b59286251c38b885b16260dce0cd867100922494021893501fa18041da83f512510a6e43f891d008624d402489250602313c494869912560a6c1b98c8b122a251c55c8bd707690dce3f28946853724ac0248925010601f4031829b0e021c6c47b429b82da24cc18a89150322010c49a8049124a313c494830101fa251c0cd83b50ce22c4c301883b05360dca34cc8d70e0603f434c487f90fe22ee0218935009224941fa8aca90ff251c494887f12861c5c42d8b13076921fe1408043126a0124492816d12660c04627870505fa24a45ff8c8b125624540c88373107a20844a383b5808624d40b6893301fa066c2b5867115690dce0b6893301fa018402f80631572309a174c35500970b4c14940498092250c628804a809301240b687150eca012c1748083010218e445d86ee809b0e140ea889c8097012c0b680490ecd012e174894106e624f402586351271012e565842101fa01840258063009a1b0c333866907f2)) (q (ReplayFast.packedGroup 6 0x28227b1c17b1d993d860f282ce9ebf14545b44f5d9b4a0fec238855686ff27741bf89f49eb7002c09c4ab99572266a7acc3a1073e3a0a5c9cb9300d13d5e1438f558e0a1bf27a9c72314a53d4638685089e9f29c47a6c72314cd3d2e1438ade9e93085c3364f1d83023c727a3c70d0dfa3d1614587ca9e871bf414580649e8317dc76a4f258df23c9273ac97b1cea11443354f3f945e269c4e187fd12d512762e086c909393b062de8ec09e370a0c78d4f3d9d9e085c334866d08a21b4a79dc17d12f53ce62a5866709361b4a3c7c78f134d3cde4078f3590aa18ec3ff4f338dfa0a140324f318e1630ea797c09700593cb64e88bf913913cae2bd805a9de70aac15282fb01910be617c8ef29e5317047884f2786922222792c09f00c93c8e39389da9e4337ec153488993ba270c4fa8a6314e222244c44f1f851201a278ec06d02f233042af4f1b91ba0aaa78cceb11e2f1c8478acead14e532ce2688cb300153c4e0bc806509a21562788cc190e4e24aa787ca770e4229d2769ced31df53c361988ef50aad3c2e005849318bb134462e4f0993b61c9c53a4f078c722992608c28518213c1628985090a4e0dca781cea114f13c0623283f89dff02f405d836d047a016a492c925134d3bf667688569df736844ef4ef980de0eb277bcced12553bd60348cc09de70a041544ef1938a0b5c4d44eef8e4e2762353ca6b0d4e298a776c311054d3bae0e5823c9d7f281475f8a5c9dd300b40454a85950a270416989f2950b29f45424ee78b82155c772c4d100d1364e6c9872d0e52275a6c9cd9313bd3b360478ecc9dc713440334ee194b6282c76fc62f14c93b7602b805906e13b6e4f58355133913fe27f84189db3282431c8a62922306040bc8b428ce7244452c8a6b0ce629c276bca13142a18c44bc4ed59d463a62769ccc71da31cb44ee4ecf84be095c3344ecd829604e2765cda113b93b2666e89dd0e6229aa763c9db0e6229a2065c11d023e05440654ec594ea262431d8a629d870e643b54ec1899a2c52753cea714613afe5bf8a289d7b1c8474b4ebb861a37a275ccea31d2d3ade3908a629d6b28247548a709d670c4c1524eb194b2298c31889889d5f29e4517859b14993a6e74d8a249d5b296c755c62b14c93aa631a8a629d4f293c5058a1f14ca15ac5cc4ea594be10145034ea38e423a863918a6c9d3f293c1dd8a1e9d3b28b42cd8a4a9d37166c5214e9994f23a5e3948a6a9d2b2f344d34e9394d23a463918a749d1f1c342874e8d825e055c1a14e3f9c7e1c2c7424e3f9c7e3a2e0058e878e4e1fc271fc00b115605640ad8e870e2e21943bf885915d62aac42d8b6b1626053c0aa856100aa04f402b80210f9e1f340158031101a25ec37a88c106860ddc10e87211c5e101c3848393053621c40908e3f0afe15ec435876d056a0acc563863b01a603540eb81d9102a1ffc45d811709ee0c442cc8d61024a3512744c02705653a1e37a82d105ae0a9c4174e858e4238ba741ce2f0e4224aa740cb45026e01a23ebc05b089e1f5a73fc2830cd21a1c3da8bd591ba2f520bbc177012a03da73ec57f18cd39ee0e1830b055936fe37b85f30a1e36fc2864e7989922294660855c9cef13bc0508b249ceb1ad435b897a9ce7016c6fd8dfe9ce31b0c3a64e6f8dfa0a140184e6d8df20aa2735c5f30c3d39a626780e90a2539960df82ac9cbf17cc3104e578b8e395a72ec77915ea171c2e2897a9cb7037c04f4e578b8a203272ac5f301f9390e2f98c068c53171c2e28e5503ca390c37c80310c51390e0f28e429cab0a2400581e517c5394601782ce9c9f01a46a44e4d8ac62e5a5e9c51717a539260ef82ce9c8f13b448480c69abf1b346af4e4581da3832721c2cf17c600b2720c355077d38ee182803f023138d648a8624951f17cc5474e338302126c12f8e2f801621321cac0eb099e144a17bc39700c60a0417b839512f60b2a714c4cf1099389e14082f9104d389620b800b0061388e00588709c3f0a0417c851084fb0834105823104f93876364874c9c330a0417c89429c2f016c1fb84e69c272824708c7231409383e0f283a9058d383636686cf12f5381601f853d02392f962d78be49c071adc700c2710ddd37fe05f82a68a23078c38782ca8a17142c2884dfb86d60da402d4df79bee15626fcc4c9168637de2ab812f089e016a6f6c4d1101d37961de8b6f0525378e18483070079376e381851915752bfe2978ad9860e1c7a550caa112aa0b744a84aa185e60b844d64895805e225200fc1e30e1e0e6400f8aff01c21be45508ad916f5375e38783a917ad369e1348da69a1f188468786249ba70d8c1b0805a9b9f1c945104dcd87462a243a682cf060a33126e5c3391819370e35a86b7001536d62a289029b5f02dc0394d759aea25fc31d8a509aeb18b432389809167296432389888087010c45948bd808622f2460c0431181234602188d091e7010c47948b9808622e2443c043110d22060218880907f010c41f47d780861f5a005c04300151a5602186948f7f010c3df47b580861ed256cc04315b11ece02187b2807b010c01e4039808600e256ac04315a9016e021805a8f63010c3d84d6b8d76357e20985869ab728fc3958a789a93010c406800b0062161a6a1c0430afe15f402d40018186000269cc237039934be11c82aa98cb010c2e085c318c9) (q (ReplayFast.packedGroup 6 0x17d41dc50c388ce157a1a7cd61069e3062303c6b30d0a181a860cb431ca605e476650b1a1622d0a303c5f51d9e19a423e86069fd331941d288551fd242fe1459026a02b114485e90151549396e2288e5aa17b1ed41dc4c818e12320285dc723145d409e2a690269fef42ec3918ff6a17721645758ebea1732c8c80f4fd79fae29aa0eec70b03b93d6e7ad8723216f27d452689c3145e42d44b54f5ba16e28a25e5cf5b179542de4f78a4712ca26f485ac191003142ce00587ff0c8e2002858cecd1ca542be8578b7f14c542be5bf8f76a15b0ad44e190ab8e4e26aa624c6f7026e312430950a98cd21be41a2503580aa40d2853c6f5054d429639b87271f5d3e7e7cf8a2ea147170c78950a1874e21ae005886aa13f41bc504509d944628bc4e68d6313c9426e06f802c9b971d1c6e5855e80e703040395099a12a213200ac0a500291e2e3c5880aa12f263c5cb8952a12b085c30950938a62139a039c4c900e542462cd8c46a11f133444a485f825e217c5ea508d8896107a21fc4c3087d396e46a8df89067132409b828b1cb515d602388330ae922562688894a1170b5c15a508992a61c9c4b550878e4228ba842c531156d420e12b833e979f155c5e7855aa103084c19e4cf98f6a1adc67c507f8bf23f9283ec2e71ced41ee03d80770bb941e6143838d20ef374c82b4e5b816e396a833c68920cd41d61b281bf05060a92839c06908a941c639389d0a0df1c9c4e4506d889e40c60ac805a955321ac2b58aa897930a2c8188bc9001541ae5ea844f0cd941a6097855e97ab0a0c5ea805aa0cf0d9413a8217037e08f2832c1351bba40f2831c4cd026e0a2c8188b45068a16fc10c800aa0c30a2c8184189808e1dc440d8a97095606226fccd431bf1417e14188dd20ad11de343844f09720fc42be8476a0bb01dc03c83c2a0b7002c3ff50598e42251282bc33f067a04bc82a473b9bf60a041c6873b067a415610b805aa0a7113c23b502b899214a4815505184560722827c0eb0061413639389f4a09702f47294c6180da16bc6304a8d8a622a32824c0dd00592a362648a8c9b4740f46a18da2a08f1c9c4ef4ac19bda2b0440750358992031481a5045899a1c441ca8c3aa0870e3c74150419bee156c37d865d068540fe60e872114c6270c4fa86a1188d40f66a18b42a07340e45044f35874e0e940058f34a077115462e503993f215ac4ff4f0b9e160cc279ac3a5074e3cd414d50379412101451746138516184a81acd4309dd407e1418137203e0cc2819cf8b09d940c609b83311bba0cfc2af8d431e56056c233858c9ce70c34739502f8e423d9a816c00b10a9231614388c49c631adc7184c959d9e3252795c5791e55050e4bd8142a05715dc27350298506132409b8331017a407c2be81c51e350e5638883952045409e6ee8d42a04b08dc6a14b2380b22c8a811c6f1204300b4289501f8abe119c46e901d98460d0c12b821ca03708dc1ba50198bce1422530ce711d91261e53089870c62295a80bc7030a253fd67fa81e8a02b053c2af4cd199a234f22a7c6fb0a9e3772809c5e71d813ef646e82831f792ec63818bb0a0231f7c174500f837e0aa27f9cf1b050608ac7f9500da0121daa805c031005a142a777ceef14e140266e98340a00f27244e88b9913a9401639189ee9feb09547fa4ef385023bca801cffb14e12d2e3828b4aa0030a0c37e4fff941226243248a589ffb26dc2b589b09ff728243208a589faf3f5c5234ff98e423ac2193c32705912ebe4d88baf12b13fde42c8aeb1ecd3fd6127823c9fe7237419e4ff183be09827f7c2dd05be25d27f6c7cb0fdd0cee336833b0df9310637c855518813fae2ae83330cd93fa62e1828b026e134c7854fe78aae1564232812f00b53f9614586fc9fc7317461c4fe194b63f7e318898a9fbb262c31e8a0a80bf034402f4fdb9f7e28627ecc28306be3aea7ebc56b142d3f567a98a589fa704d42d7855a9fa33b8c10e4fcf826a3bda7e6c0690da7199c7c386d2999701bc6654fcb89923f267b184ea9f8f07941634fc589923d8c73c8cc100da3b32612cf87048230927e1ca51130227b4470899e9f830a0417e88e69f133e2450a4f919f2228ba793cf2713e93efe538856b14913e267c48a629f7b0aac1528315019131b60ea8c6c9f771c247608c810932106a7dcc4cd0b52155a7dbc80d12f60b127dac4d11ca13ece04a802c9a7b34f44ef4b33899a2cca7d8c6f30f913ebe4ee89d10ad6272a74ece9d14ed3eb6396872113b909062288240844711441114fab93520b9c4fb4fa993961c9c50e4ccd999a155a7d3c4510b56155a7d2c0670da53e8e4f189f5077627a27d0ca2717b2258a728c6fb0de639427cfc72713993e767b585589f37002c0968f999ef6016a7cbc0671e213e563a187d09f2726bc5bf89ba843701540968067043524c668289309f23288c2b58a0c9f1f13440324f8d938a2f644b64f8b811a00b27c4c56b14893e1e33382590cd93e1616b82ed12a13e0e4dc899d05ae0a527c0ca1d134e2e9c4b54f7f8b9a047418b81a49efb2bec39b4f7b8d9608543344f79851201927bbc72713a939c63838e709eeb1d347b885569ee706fc1524abb8b522aea7b8c49519813dbe11682aa9edb271c1c289aa9ed704cc0324f638aae3d8c2ae4f69939227345bf89d49ecf28bc7b2ca6316fe) (ReplayFast.packedGroup 6 0x37363858dcc9a6b0b9469a488385a6220a21fc02b087d4056141901c8c531b3c31448d78b8a235a696c5f51a593fce2e090149f8f01647f94fc589ca3f12789c1811e253c9637b8f249c7738ec08d40738afe01ca67cc05519f138ce3878fc6872b1bdc1ca4e0f8dee408a10dc12f04352aee28a8aba9b5f132c6d74dbf8de236fa664c70b1c1d31363858cc880fb132c03e4be3899231325ebc70717ad1c463888be295df1c345774cd1865233421bdc3b706f52a161478a8489ff125c27f4a8f8e1e2a3a57fc70515fd1d2e3a58e3297bb0a0c5ee40438476010a48bc317122d128e25185d680f301dc03c83c4815b02b42b68822a25f16740c585d8a24b0e1c355873ca24306d405350c58d0a4312885cbe70692014c53a51018df61344879c02f005a0b2a873ca73209f18d450550178c6e262a5dac7030a1a2ed480b4fa19f4226ea78fc7050a46143482785089a7f19044f04b218e062c8269dc96d135234fc4fb4c8da216296a621cd7716be1ff2506cc8d1419032606487511da50df631e898881930df4064870318861c748734b87943a2e1c4d34c438192133438191210a46143428484111a76310c0164d97899a143469dc5f50dfa025c805437d86fa3b2c1be8cc698db31b431e8635130931b6503863712ed1f4e0e1820f041609bc0f54521938631b44c4437d86fa03248908b8d0a4e1c0c26687530e9e14842fa8c3b225e1bf45938e6f160d0df676480c90e0644841be875317fe13342fa86fd0fa634ec14647d3899a026c04b8b450836405a1bec0c922422ffc3e9876706fa3b223e9c0c917fe1d3c3e98eb49aff44d453847d39afe3b2489080c9171a133438185f51af61bf43e98f1f00ce44026bfc0c90e0644847d48b8d0a4e2ffc6bf8727179a44944e84d7f899a17d437e828d0136025c5a28d2588362c1a61dc5f5187524ce1e6820c8aeb117c2ba47f181560b5449940c981921fc44ee87531b3d1fc63f88cc6978f14ec5e347f18ea603263f890f301910df66cb837c8fe3331c3a880c886fb17d434286010c063c046bf437ba24e0b6c4a740c98fe23b2c89087f106f61d3c75a8a710dfe293451789f513ba03244e1837d15cb0de40c880d105b62f0c3f587e916ca1fdc0818da7078600cc4c4826315c90df6798896a86f71fc476587f113ea27744d38a1d145e298c52689451216232c37f874f14e22e1c38f913704cf0d240c880ab05ca34fc5a6882306fa0dec3ed87e116d62bac3bd87f518e60f1454b82671a4944de4b5853b226b18d450447f19eee1fc46634d978bea1a1430086031e0207046cb50ef87c20eea3f8c7f10e4e27243a7863513b133867c3847d0cd91fc666386ff0e9e1c9c67087f11e630c5464547f1a1de1bfc8908f310bea1bf414287f09e63448437f80c9226e148438e88bd2269338639389c7131e27444e5874f13b21bfc5f3895319160c7444ac63712e5032637f82fd0502322c064889519c217d4798513792961bdc58084c3091e30f289ac445083e126461ecef90e9914862908ce101921be41428c3d00ae01540a78697226a155a670c5590abe2c8c233858d19c21a5c0ac82a70df20a1489acef50c01148603685210e9a05e45cac559172a157a899c173034d44c618e8c8aa25f17d47994d639ac644b65af8bc385b62f0a893c2d305aa25525c3ca7113ea29344ee8349170e25ac18e830911112e1e1a482d1032234fc0558379052a270c5b583070fea2e1c4c45121a242449c895ca592253298c3158a70a24f44845a751259b26271a891c72712a544863a78ed2a2031bfc2668523028605e40be91010abd05363908a4e8193032415382a91dba053288fc23700b50326047814b019144766ea8a4ca2370c7438f511993ee25b45f389a8a22f2f9c4b651159d5e27d4889cb9112d544465f78a08a21f0dac0ac90a6a21b3abc7b34a5594aa297a871c4d121c6157a885ca0b0c92262a884c6411415441e26485f50dfa0a247434883910622726c9cbe712a534ee69d872d1b2617d437e82890fe134ee78185f51a761bf2793cf2713b92d3e3938b4e9e0b1c0c26685590aae13747824a5594aa18bc503510584b607aa881ca710d4229e21bfc37f1a7d440626e9016a19b43344b550ff88ea1a6a87ec06500d2019c5e5500fa0960a1405e900f1a8510fe0188069087d43ee26485770a56139a87cc02d15d143de7c588e6a1eb0fac50550f38ea23b2a878c00b100143be26887f0a1db1c0c28c90e6a1d71c147e050e7899a439c2864fc185fa0a047e08f8b011543a63938a62a1cf142426e8c998aae32642af50e586f234fa00ac0ad0029438e24a8454a1c3070c17c50df816a0192398c731108143764f782dd137942d64e889c71356273485a89529df301b477c50db8e1643661d4874c829b08dc0a6805aa1af26c44c68b9712a11486036806b0da103be29080ee99631b2465850d59e562f942ab4c9d89323272621c0951886157c23385589fb73f6c81c86351f113e6e7cd8066a1a743445ef4d2d8afe350c4408d2d045619a2868c45111a93b0e3858ec30e9923be22888ee845b1ec41168370823f05cc0be811e9c13002c70488009e430c2c7904ac5889e2b125e9c70917a5433e7bb8a62979f015c23a8bcea19b28745cb89a6a1970e9c864c06520c3134483050c78d221a54097903ca18b)))) (q (q (ReplayFast.packedGroup 6 0x15a43298017101221220a6c927029906c62e9871504ce2e6c1f186e30ff2208459d8b9b108a1fa43ef835517ce15ac6a5860f0e9e24fc4c28c6d010626fc5d6804b03aa06c444e8381117618421f1c6ff10562084370831d22621d3c524893f14e23efc7528a07077613ec1f180cd12f2169c4df4979905613dc2cc84fb02d620846a58b3b108a009c30840a990561fa4054492790420eec1f08ea31b063072054c94514f23abc88684f70106102c20480a9138523b6898853b00761bc43b384470dd21802453c3e110a7360c76a46e18dc61b843fcc74f14911b8e3a78a708dc32f9c307c74f12cd174e38a8267142a174c3fb89e31432183c350c63712f1183e508899518ee287c37f8a1d06aa1c8c50b80810c6a27e4898895919760ddc0f88ae08ba71c541338015142a28644ca89e30fd220ac2e9869f0d42285c50f85f50dfe18dc31a897913f244c437f869d12b20b9474489b10c1e051c563460f92b226c4674860f175d174e38a8267002a285450c85d30ceb1b543b345d393c6284450c899511da249c45386ff143a19d46b985990b3a18dc31a897913f244c44ac82e50322174c3708df30ae215bc0dd45d386aa0f143fa87f9167e214c1f285d30dc5445659f83e49ae7278c50e86ff0c6e18d44bc89f922622564172863712f21c8c50b85f51ae63a267ab8307211d35ce4d8882b0fd225645d7860d19d1305e253856f0bae305c1f24675943a19c433a8a170bea02046588ae1a03a21aa50cca19143a1d3c57047358e6a2a5a49bc1b71b7213e20c4c1911ae60622054c38505a63a2202fc191225e33cc054805f09b10a662fc8d7a82f720843dd87df053100560bd871504ce00544d3872113521bfc5e68081067240746b0401582f61d9c0bd912b0dfe05ec38a8267002a3d4c47ec33910ff4074878808180ce0a2c09b84d2802b05ec88a86ff0e2a099c04088fd126e29144f68f8914be0d5433c873710e620843ef83bb10fe13641f580151406012c29d87a3137502063158080a03b170c8654e09874a0e9c09040818dfe29244f88fbf06aa020443987230e6e299c3388339203a451c70486cb0432019c09b90a8a28f170c830800ca03b0e941d38e0881030d5448286ff10421f7c1dd8be709b20fac4b3901d0102281a88aca13143218ac50a43398b8207c422886c91dca3b9c2af8b2321fe0ce433550a1874a428280ec9bf127e00540254fdf964643fa0bdc74f176605ec037806d0e9e1c541338fdf14c6287452c901d0ac23c2c034501d9d5e251448588cb13ea293453c8a2f0daa445480e89c282f71c54133874f228e173c0bd817f030231143f7828b18a2377449e809e92731c1414382c912720b3a8a3c74f17661d3c38a82671fbe28bc53c8a4d14c628744fa8a591d5e45344e19147222945364a2890b11961b5480e91478ac20cc442b501d85a60e145f7901d107a21f42eb912f224a1cf43548799102e12ac0a0881d155645240018e88a03b20843f4882b1a962eb444e84f703b2407288ac7051d5e2934517911517de0c246458a089fbf1d3c39086d514ca287c52789f714b62f9c4b68fdf138a1c141848c8b0c5e282a7efca1f149e2f9c4b683550ad6252448788cf14620b4c41180ad228e20f4439912f0e6e1a047ef867f0f1a16643cc81d9070222743f38b6b036a0a4a7efc0a117de282c2ec8185178e3f7a8a3ca1f149e15ac4118949121e20843ef8e9f002a0a4a834c45120d242f289dc06b026a15642af84670b1a05645e48064a26f1c844e150eba1d603242d6913aa26b14d438f50f7a10e28c2875d1470191367e0e1900684cf099c6cf8a74a00f083c105824f03d53da60c882db178621ec00c4e199c320a0487b82c89b3f099c7914d838bea360a133cd9f04cd3a9e7538a72912b11ec5f54267a19e099c89a898f112a44ec38280c90b82170c60c83a91c323b8c4ee90eb19b922564e689c70192163c4d5913713b2401c4ef86a1070a1cf443e882b17b23da44a981751129401e89b89d91356271c4e680c90b1e1bfc7d789d1200e1f747988952a26f44dc4ee513584ce453489a876697e32f645f88bc2a26b03242e185c10dfe453489a8727134e24ac53883a91c32453e31b8988a1d730ec87551358e4e27d44d38a71138618dc4c49135149a28bc5388b110a7625ac572912aa29b1d3c6d0486f90de25aa8a5ce1921d5099e1338f08a2932aac5758bad113a13dc80ec1d71175099e80e82670b5a44ec80e8267228f16b46d0514593ee2d344b6514388fa19a2133d0cf04ce367e3a98d9f22773eb44ef4d9f8ea636825c3cb9712d9099e80e913b13ba099c6d041758a7600ec67b85cf02fe05d46474267a03a367c89d82670dfe0a3c5388b87191644d289fc00b1069099e80e913b1b3e099c89f514185ca2542133ca4d13ea232c4a28a2f14e2242c133896aa27f44ec50e4d9fa03a44ec6cf89dca27b17d43428ece9b3f407489d874f1b3d44ee89b8727139a331c4e58faf13a2163c4e389d9200e2e444a986ff19160c7444a89d8a27311bc26151378e9e331a811c2730382245a80ec0c913b61c9c0648a7497d7004c5f54f7f80763dfa6dac3291b6918a61d4862891af1c2446b471185121c42744c2b501aa034c744429985ca0a620c4cd0503112fae6828bea90bf217c02d4bc9826e2f227bfc5311efd) (ReplayFast.packedGroup 6 0x15ac1698823014a004c056879d100e07cc2c7874d06ee22740eb8d450cfa2f440b783e483e715ac5cc83dd002e118460b41db8d3e1bfc38a826703e626844c685f503b507ce35186a50d3e15ac34e814d104220ac1dd8be71a9636c41f0838703e60b8c27c85f50b1e07744de438780f601dc36b8df285c705344158db110421a8c35286ff0d3a07cc27c84fb0b1e10140ee90d7135e44c468d41f386aa31640c5912f02d220ec4218b3f0efe0f041f2414d90e61b5c1f241478dc6242c4a289a70dfe1ce434e83290a8a1a7c35286a314d617d40a689c3028e1fa45d68734828f1bfc53585f5029a051c4e1417586a233ca0a3c6ff134e051c4b581f310e618d42d3414781a224d40a38936829b35ec42b405f8ba61c5413380150cea05d439089a914e6053402f88731042229c1dd405f8ad60f94338805f1d4505d638a8267002a004434e910314f23abc3538ca50bea360c34290c51c62180c334892b07f222c403284d11eae44ec4e1817510dd004600a871504ce00444fa872113ee1bfc802816d8bea05b470486c904cb434422881b18cde3b946e5416d810207c480e8120815318d44f0401180220b8a023cddd043900460238011015225bc31b8b9a8153011c00880a908421d3c63640a9802a011c00880a910e6174c0b681f30ad60f943918671036201c431b85f50e9e299a0d8c05f130505b602380110ba607cc5f381b10c6e05b20f9d14f0dc505b6307816d01061d3c4df41b183622532023c0a910fa005402389a90e5242444d0898d0bea1c140edcd7b105d011e008804703b618f44c541db8e420df20a6ca79138a1c14143872314da311457640478ba60044054887d10e6005438a8267008e1b84848856b07ca1c8c3388a6d00bf17d4038404790fa053402f8721229e011a02fd11714f1011e2cd87210e7a3af453889c312d60ddc2fa86851c6224dc0668938802300440238993176618d45cd40478022224c46f85d3015221cc41e87f7002a1c5413380470dfe2e6c89889a7129e15ac5e681910bea1774744898d06f601d402f867d1bdd01d61c082650785011e5d98011802a02a443e8873107a174c38a82670022108431a804700ea1d3c7df8a710e46299c2fa80710ce20f92038c3550c0601c430040758dfe01d429f871f0e9e0c1c4df40758dfe0c743a78a71137e0a1c880872315da299a023c63500ea011c1838165a26e271203ac6e106aa15ac39083e514e619c475185f51b06180c038c3e1035e0eec58b804a808f01c45bf8abd008d01c62cd8eaf138a1c14143910115da3a8a023c0470ad60eec21285d6808f29e44e18ebd0e0a0a1c8808aec8023174c0548873107a1fdc00a871504ce01c42d38715008e0b4c0ed801111b2244c307896b06aa15ac1f280ad225e1b6c36e867d0cf6175c1de87710b320e0454b404780ea011c412879f17ce07ca023c07503da17ec023858f17ce2e5c4e18561060e2a24198802e80eb1bfc4b589510e460a1c183908f15da2592023c0470c1e25ac2b583e50db6175a038c0a910fa20f43fb85d3002a1c54133860d07c6076c0c882e5015607b42fd871502ca20744128aeb0f3e36c463981b700e204140668075006e1e0c3c487991092194c13283c306ee0e1c4e2870516a1076e0c882e50156034400c89370f6e2aac57584f509f505965cb856103da17ec023858f0b360cc44264047972e15a45d38d7d1676064417280ab1a0a011c082816503b630cc1ee40478f721edc5b58aeb07ba005c4058429008d076e01b81650f061e1400284090f5e1dc430883510146076a306c5d3002a02a443e8873029a0b4c3c588250fc61b841aa856b07ca0a4c33881af1a823a8a27ac60d09ea0ada0a6c14d0e42270c0418a088f1742445058a7907760f8447646e194f23abc62345a78dfe44c4504903907ca1c8c3388a050bea02046588503a03a44fa1f1c96d0b361ca439e8965070a17d474489508153174c00a871504ce208441580a907c625d431b89f113ea3e8c1f08d8320090f8e4f483e30c6a2dfc4f8859b0e9e27da1f1c9e91322278428191310a760c7437986ff13ee05d42cd8c7b09ee1ca406683ff13de0f8c64790c522762502281c9e912aa2e5c2b589f487c70c7401d853b191e371c222894107e601b4261414d9416020c4e240a98152053433a42e38e2a1e6c1334165806e1e2c00b414d815220ac38a82670dfe053448c88df133618dc31a896f132644c44a78165131a0a1c1d1830705921c7c016850320c105960c8882b0fd21eec1bd80d117b213ec0b281030b3a183401b82b90f060e043cc414d8e2a099c37f80a90f76174c0a686370c6a2624504913103e7293437f896b01560b940db90b7019a0a1c1d1830705910536054871504ce00542e9879b06aa1c5413386d50fbe20845f3856b07760f8431b8635029a31b44a6808312e2012c0d786050bea1c8c4c1414d8dfe07cc18e913105c605344d742e386aa1f7c02581af0c0a17d470841f38dfe20ac41081f321ae0a1c1d183070592033401684f90b1e41820f9c3550fbe012c0d786050bea1c8c4b241b192ee020c4b8414d850e0e8c82482c8815306c45d981b10ba600540a68a4d002a174c1f18821167602a417187df0f7625ac0558191020a07cc5fd43e3949a208459d80a90bf61c5441588211d5e43347c08b7f07ba)) (q (ReplayFast.packedGroup 6 0x3754622816f1ba6415c1c8838f1c5e07ac22882010b1e155c123c55f025e1632100c3190ad63a9c6fe896d007624ca0a3c71504ce440c53886371312051c1458856828f00447578a790e2a099c0a388810d160d8c097905706860ddc32e873d188a157443e856102b20554410882b219a2f1c88641478bea180c0e08c4502de374c02d9057192a04bc1c8892b08a2088c2af40158bea1c141818d7b005a2df2008c71504ce004400a814703a61d3c37f8081067202b20a3c0110e2a099c0a3801483a742ec5144015a1ee004600a80110e9e3b5200ac011002a3f547a7862b05c5044652a8fd50c82384a067cfe114c90046123874f00221c5413381d31872040466582470e2a099c0088283002a074c37880cf1f8230e436a81111b86040409b83b300163c2c6ee833f091a010c13c86ee822304042c781370dee0a0c0af860d18a206045fb88dd1882028422b8c5d0ac22d741f68af909b2101440e8aeb1f41040609b86f7189210a42af40cf83a61bdc00882470e2a099c8338c39026e033c66582190abe113c5ea40cf8e2a099c0088283002a091c0e986f10ba630e409b83130e3e1bdc36a81011b860ecc0058f0b20be418419f85611186010c22b84af0b1e335c3778b5d0402401c73681110072028421084d907da20745758f8d09f2033c06a89508403080422083870e42299452d8bef14150e1e531911114b1040638a826700220a0c00a824703a61bc42e98c39026e0c4c38f90670dee1b54036815f0c1a0e1c307853f200e23cc0508421097210e401984570d0e113c829855f0ac2163c1f689e3143e26c45068959070a0b6c36c87b702010fb62d38af909b200a4241881d16262bac41d8f8d12623e843558799102e12ac1f6879a8ba71bc438a82671872174c1cf914a8ba7174c6e183130506002c78584510ca63acc73680431f1619ac1968b468ca7174c00581370dee11442af848d1b860c4c14186530c260a9c32d8f8b0dde07dc57446538ba6002c09b84510abe12347858dc305060a8c021809f1cea1bbc19681f71695174e1d080e7168d074e0088247002a1c54133828303a6194c61c84d109ea1bf438c82830ba60ee403684d1026e183430780b9014223cc02c844f0fae31742af869d0ac2163c2d38ed68ca71c541338011048e174c14181d30626419c61c84d1026e0ee4036860d070e183c75988f30142055c343844f0fae3fac2af869d0ac2163c5ae85a789b220745848aeb0b4e1c847c643b9826e0ecc0058f0b067e010c1dc4387826e1344141806d0c1a183c151861318a20e1a307c13709a2027c66c8bc88c1b02d406d809e8ba71adc10c8e7e8b4f27d437089c2848f005438a82670ece1bfc04088fd067240740058247053513d682881c9046e184a214c44f11b90f0634d90ff15a50e1e09b84d1050637dc830855f065a113c81882a6822302d4088809e83a71c146bd802f21f1005600a874f03a5092e3478c7883a7005438a82670022074c1c383c108521bdc38a826700221bfc27a85a70ba60c54125805916463174198849308a9174e37b871504ce0a0c73682a511e61c7c05a83650a7e407c1f98cd70c1211bc45c45a7826e0a0c759831306ca407c2e085c30e8e002c1a2824d04aa081a27ac02b005e11fc189820a88530f0437b83870e2a099c008801503a6070c23f84290f3511fe00687ff0c6e203a214c1c50dfe1c541338283026e407c80a858f0b860a8c04f80cd01ea13e4798882b107a3ad47ed85d70e46344a1e0c71504ce004400a86ff050605b41e086fc87c7015c1f1442593861c8c4de43e380aa1a5a1e0c4d1001a1ffc31b8ac0870f1c541338011002a074c14182fd07462a245a3802d1f1604dc7e38e5906890b8e52e872314c5074e37f807905062bb426885f502da074c006424b8506407c09b8cd9202a0a8404f424980aa07143d9424591ba016c0979014802b005476a41f398ba21320edc4b90881005638a826700220a0c2fa80150ece43146c186851c62180c0e281db20be237402d83b318a2019426880b91791076e22784711fc506c618a814c82df17d4345844f1f0e309479c855f026e3f320b6c3131a45053614188dd11e60a9c0e280bf00b501ee3458bd4802b17d417e87051af61d9c3428b0f1dd1004638a8267002a004403d81478dfe28bc67885f50102051c1d38e2319621144364868d0361051e04081f1015b4074711407ba1ee004600a871504ce004400986ff14c6328c03cc5f5010201dc1d3829b0d924344228866f1bda372a03bc08103e2407414d40139d6e2992008c71504ce1e6c38a8267002a004400989f500be1bfc3a7816d13e21a7c4f7405f8e4227da009c71504ce0054008869d0ba6017c39c814700262e6c1aa807900f601dc2cc859d0e9e24fc482877710a21c8c357407b848a092c124888280ef0d542b582d310461ce403d87df0fd220ac0258bad1b621c8c03b874f107624fc0da407b8e7220f4897872300f601da03cc6ff00f217042e180a50e9e02047a640a5901a25ec45588c518a901ee3a7890480f31d3c0ee89be80ef34142eb847f11921aba009c6ff0e2a099c34e85fb0d3e076c00989a10bea020403b85c1177501de040874d074e09946b040138d461a942b5869d06aa0b4c0a688210fd220ac009807b00ee01e46cc85dc802736c45d683bb06aa) (q (ReplayFast.packedGroup 6 0x23dc2f485e30b4905be0658011002605bc23f81430ffe41842d5800a8fff050c1dcc0f11271050e2d7814282df032c00885f502de3d5c26883b88bd717ac4058ed48bd7004c00885350666032c0b7847f8bd61ffc23f45eb8a6a16bc09a906101e6060c2f585ef18c23f4c1f9908d087905be306847f0b5605ba306c5af21910cce3828ad88197004400980cb0c1a01bc4058067051604dc3518ddd068a0dd402b8f2b08aa0cca405c2191013019c403c28b171118363068e830fff16ac3fcd06100d105be228816f0af60cec795460d8b5e1832065c083002214d401d831d0fc601ac57185e520c203dc06547e383d609f2009c0110eb6004a199c3331fa215723ddc2391f791ebe19880648f3b1bcc46085588f1708bc24183428a73287c51889c50a7226a23c3ca2f143a269c3f8896a8e73287c51889c5135222344b646278d0a17d471845a58662019a23fc1211256388c4358e2f115622842d28d6082230a1c38286d3026e044462e4013802243ac008875f0022004c2f08626867717d410b88810cd9004e009833a809718d453940139daa1ce438286f50de61bc400886270b5e163c0a380131e02155423f83770766095c11f8ecf0d4622041a388dd1d1a054c3c38a65143e28c4467894913ee27144d4804b0a731fc44b6404b8e0a1bc429c87190236181407b81af010a45243ed804a8f0f40fc43e882b205d044622a8ddd02211ce676a8c3f15da0a2c61c455b86fa1804234805a82df0cc42fa8fcd02de156a313c6270677062419d46e3987204dc830855f08a23d62313c6271da91b4e14388d28c4f00442fa86270af63cac4408f49042e3cf42288551215241847d24627866230e223fc5f5068a197430043b9805a39421cacf3d042e010c1a1437d8c0a08e4300433b94c62a6452c433985162bb2129c37d1411050e1d090c88223015c1ba401180221334381833b0b7a032408885231d821434208901d12f60e94830860e82230cec3a9874f00220cec2de80c9022213343818253067241fc2de8703099a183a088c011067616f4064901d04a61c0c26681430102044219bc06d2275094e008833b0b7a032438184cd072a094c37183b9066e40740a143b980220cec2de80c91e0a2c8c3718627043a1b4c23f83b90e6b32e43094337899a2bb40f8833716891b8e2de83a50c1b418423f425380220cec2de80c9072a1c0c1f685d300724074129806f03d61832129c5bd0e0613340a183a5190224541298be0872b13342de83a31eae4184018839486773b4c19d8ed48da7133438186fd0506071c301462788ea1a5a307c03120410cee00880eb06761b4c31385230c1d1b4e2918703099a14242868411099a402c7c59063071e2f2219dc0eb0eba0cea313c5bf0b76418c1c7800a86771e740088627099a1c0c19d814715da0a2c39a85bf0b7603ac82180110c4e1334381833b028e2bb414587350dc616ec2668aed050617d468d878b1e02086436980130f0e220239ac011099a1cd478246e381d6004418c8bff1daa1ce400880eb0eba0c645ff86e30f3b400c39086228dc7004438180eb06322ffc313871f0dc6149c0a380391ba6401c0e0805b025e1e2c1c7821906811e2e2df85bb1d051ce600884cd01d61c0c61c9063026e0e441c78b4502851cd62c6812f0abe00b45da462781d60e3414383030022189c38190f28d5309c40ef820c8a43277429089f481d73b4c0758ed48d47420c1a1404d94c6269c4fa8989009a270a214c50d01be1f2a075c0110f1603ac26687391ff2033a1dcc0110d4600c470741898e423b820bdc4290cd503ae0758a4f143e00443c587030a462c443ce8a7881d73b5439a80110e061d9c3c58523162210840f683ed01d62ac439086d5143a298c465896b134e29644fa89c3128a242c1c2817b1a6a20f443e834706a20d4c1dc858f224a1cf4354818887731334286900b01d2418c1458c490772095c309478b8e6a1e2c770479d87da44623c5c7350f133adc3908a590c5e28223c2c81b09551cd600884cd0e6a1ce476a469f899a142428684110d3d1ce629187031e8a2bb22e9c4cd0ba51cd63b3801106763b522e9c5090a1a13742e9433b8e0613342fa8d830d0a3c0419d88c70ab91b9e390896a8dc70fb401c85f51b061a147808e310cce07ac373820c8dc31114221846b09851b7618a871e8db7277c69e8a1f1a76293a36bc3131b3d1abe406827c8d5736844e346a7939219244b946a598da297c4c0864f14051a8e00884cd21723c1234fc373172919ee5388643131119d6143839f1285196e4f88d3f13d5194e16982b48c47296c8848a728c1f1c0c26687ca8c1b1c7413e45d386e6157a2d3c4cd0a1213742ab44af84a60832241c23b06e903ae3818287060e43cc313813701d60e845a2806305950fb618e8b20802717d4612816f0ab900460088753002643da13cd0510679004e008875d00221d4c0098f1704f10e1e3158a7284f344ac009c0110eba00443a980110e2a099c0098837038a0c3c141835f054e3b541af8283028e415c02d862307220e3c0ac8e83002b1144772855c802700443ae80110ea63b54008875316ba0054009416f825e22020a3c5f50d16113c0b78ee50da500560a38721183a26a400a901684030c6c64540158e2a099c39080150516213200ac71504ce004400a8721138a) (ReplayFast.packedGroup 6 0x10142548ce91852176a48cc9dd13ea29344e1896b134e310c51749138992153407d84e30df2027c03349059b4a0ed433548fda096019a479c72707ca263a1dacda5076a19ba476c31320e902a605489f091bf0ad45af8e4091b3290c4b089b913a63da451248d392c6291451389d51ed226ea054c0a913d923261428ad6915b1b1c45648c58d8a23ba461c41904b521be3808a9e87f32b7468d81c700b20fe241ac1e3060e248441347ff8d8e19ba166c337203a0cdc3a782cc87731ae46a442cd866e032438083b910de0b3415782870746230c09b87ff067e17040528cc901020bf442443b98ea60cda166c337106a17042de858f10de032438088c3051604dc00586a30d9e0e940408347100e093412a88490b0e0ffc20c83b9118a0b3463e48c5862a204a166c1370516134407a809f01423d3c462872313ea28bc4c48a4d138625ac13488cd059a33a2462ca291fae2be21dcc3130771230e19b88350b82032445cc067114f1d0c6a4483590de1ffc41a48938e4624aa3ffc0c9066e223426881370662002c2af845108961ffa446c3a517ad20d643780c90e02183437b85f70be60034018802b00ce01a48788641106a10d44618441110711b4261486f8ea20cda428c0430ddd21261ca8cb92075043e2f986f70e02105429189290a1e1c7c087803c866f03247a08336908b0c7444f482f8b0e019c12a8806901f01ac032828b008d1b8e4fa8385138513764d38ae713e90cde06487010dc60cdc03280c90e021b8c38084dc84b3095412c8d46808f011c1a2480b84aa09643104337866e032438084970936187a19bc0c91e820cda3ddc99d144a26e43fe89608cf728c44d489c50ffa25b22a7c54f1e5514e633d8a58866f0cdc06485390f763b52400cb87143d1eee22886c521a23b9479585568c5f085c34486688a730324380862f0f0e14e2317c0c90e021ebc7a1433781920cdc37b85f70d3604dc19885df0abe2c8c037844b0f75177e09b85df066111fe30d86ee872b015c65b435b95621c844e1835b13e90cde1ca862f1daa0cdc7729068872b03241ca806f08fe1bdc2fb8069026e0cc42af84670fff2c8c3ddc58d043a056c309447f872a032438086e300d10e5606487bb0dee17dc23f8395026e177e86185de8f7718bc19bc0c90e021e1c19b87af89a218323c3c25b00c62b5431047398d462f22312c7010c4a1b8e2688fe48c5f4184064862f0d3738841ac40f381e606a40c1462fa0c20324312c7010c1b00bc018862488ff032437b85f308fd17be1418ad6872b0cc406486f70bee17cc21a83948bd73ff486b447f872a0dbc4a5847e8a73418486484dd806238d43e8447f806200ac22044358662155c78680310056251c220435b8b360d6a1dcc71f086a08321cac00d1002190441a4165851605921adcafd21210ce65128a5b1d3613da12dc625122a187a12bc70102c908be198806883131254248861e82f7188424c862482cb10640178624819303243a88010828f0dec8a04143892a2e4a080c49108790326008875f0022004c2d480c90e0613340a18ed505061bf40808c388287004400985a901921c0c266851f0a1a2ec40a18b5d1766051c208816520fe00c20b2c0cd099a1b8c61c8f8b02ca418c145813701be2f2489383770d460ad41a387e716d60d6c3739144828f004400985a90192050c0c48a0914c618bc52c4143899a16a45d8851f0e06050c2148f1f0d3e0ce40184143899a1c0c2d48bb10a3e169c26e857b1e560cec76a4013802243ac008875f00221d6c00940cb845e184a009c0cb0026050c76a8011028e05ec12b88dd0d36015484a87ba84af15e42278fe282f70a0c12d8c39026e04042d585af1d06385412b817b0d45051e2fa814704b61a347958bd5043219747e983b284b73b3c1dc8f8f0765050e0a18f1901963b540a3905e8027032c3828011002614d45c5414381960a0c00880130a6a2c4419983130de21bcc0b681431daa0a0c1dc839504be094412d8257040e19bc0df844f0d350e561d985af026a3c4c1ca90d487733b3c79e83b31e560d462d78df68287032c00880130a6a0ccc00882830a6a2c44378816d1e2e3b5429a8a2f14f22c440b286f320be183402c85791bee3e9c2c785eb207e2bc44b540cb8022004c065814306a20ee423f8f1886a3050c0658377002217442a283510e4214e223fc14301960ddc23f85750e42299453989f7138a26a44c5835504d20754441457594c6453c538447f88fe3b5229cca1f146227dc4e289a912da0d543f8447f8a8a00442e880cb06ee050c00983b906a217d423f82571d9e1a344408f2b025e3b8c2ac858f0a720d1c39087388a73184c033447f8bea151400885d101960ddc0a1801307720d441d985af026a11fc3468f2b20820d1c390853888ff16bc79e8f2b0f5d0d4651788cb14f225144fa89c3134e25ac23f87fd06a60d443f38b13219a15d47c043b98a6a00ec18e811f076601bc2f5416f801633b20a1c01101960e7c1d08e830b563b5477286e2819705bc0a180cb02ca3c5484383b90b1e40fc43e882b17b21b9a2f5c53500760c7447b85ef15c511fe4fa83850f0d0ee68308c388287004400981431daa0a1c10c8b9f0689050e23f81431d0616ac83083b888ff14d419982870e0a0c240f482c682df00440098535019617ac01e816f00de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192489f44ff9b521d3c3a186af03c213fc2c3427d8e9e01e413f80390bf2227c019888d0ea61d3c13e802f0d2713241458137219603d419884e3013d03ce1d3813501e517e66d480328a07262427ec64314b113165e6832f86aa140a13fcc0b0065087e33c8ae280f300cc37f80790bee1b0c6bd87d080f300cc37f832f00f2087c6d2827f093b0fec2be871d1f9509fe6d284c9055e1bfc1fd8f5d0afa17042e18c5d00ce029210fc2fd060e0c2424e871d099200cc0e586ff09ce13b4723857d1ae20a24046821f0b82170c00583a91ec1087e3a984c9172a01bc3a7821f04fe1a4c77f449d85fa0c241d182870e3a107626484e71c8e409c830407980661bfc03c832f8be635ec3064079899200cc03c86ff065e369438f84e11cf2155c3e48ee700a2106412d87471a110cbe0198079065e00e437f841d0b82170c3a387431f6e07946ab8e32883b00cc3a986ff1bae1d3c349841d04fe127414088e921e512761b68429043e3baa20ec1e304f90cbe37f83a3050e0b246648051008d01e637f8d9a8067132401980790b7a3c7c03c85bd0a3200cc87683a31f7501e6019874f0ea21d4c37f84c900f214bc57f832f093a1e8c7e0841d05a20c246f184c5154a07c42b083771dde13f40dcc9f5131229644ee89a704d206e41a48de489fb2c6c56883551efa21dc3bf8727077e27440c88952898b107c37044af816e10fa197c52f0e3e0fd46f1832f126d127601984c91d9217e47ab441d80f214bc163c6ff0e3d0446143902680f31d3c75a807902221bfc01987a3220d01e6019874f00f20c1c352407982221b4c26486ff00661e8c3a787510ea61c7c20e858f0e8e01e47e082c71b4a13842ae8e8700a20a2404542c786da072c743828901160b1c066808d1ca615846a18eef1fea19c4579887310ea1dec796882b0fbe3f0c48e84fd080a225c500441d8dfe1d3c01984c902221e8c3698751106612bc7e0842900b2131420e849d1d0e0a246bd808b1932039c32f90d912f512be37f8033106612bc140900f21e520ce2648f5c895f1d4c01986ff0e9e13243d186d300721d442148059098a107424e8833095e3de46c6806490670eac1d486ae8f470abc1d1808103e2252a088c1111d9110a62648da2822300cc3a983a3050e10a409b906116f2170481381111cf2412a369c0330dfe02a2214c6ff07461b4a054c5330f4501e62e085c30e8e3edc0ef82c5058e0a2466240338e9e1bfc264803300f220cc05485bd0a323ad4214869e815300cc03c874f0ea21324054852f127e44aa419c081203a051c49540a980f21d3c75a407980661bfc03c85bd0a322d8c80e80a9128e1a7c419900a928f01e42de874f0a321bfc2e9911b0d4902a6040814712f501e6019874f0ea2132405480790a5e24fe1fa89370b820a3603481370abe251c080407989921bfc01980a90e9e0a340408aed00f240740a3828b227e18d400641238a66446a054c0a90a5e00cc3a787510246020480e81470016248c499c0310dc1051e264893e8247328c7a6862b1ea502a63a78753015200cc3a787510ea61bfc26481230a66051c040901d0cf224cc18e8ae3124624fe2e084511725248e005802a8cf306940a8815509d5051e6518f4d0a66446c0a34503952a0f920a3cfd50c6218d44bb412380661d3c3a887530dfe132401c8933051a02040f58923127e140c4cf8963148a289c4dd8077028e048a281c79b010219e41bd863512ae27ec4c9819101a2237c1bb81f10a0519e60408951135e26344dc8191095219e46f98561154a252e80e80a4927f02044b389bf149228ac4d1819105b6034446f837703e2407449cc00b0019248e189827c851b328c3a78f4d0c6a3842091c19101a20ddc46f40338e9e1d4c37f828d006614cc36e871f063a1e3c793892316c643b4083812307ea2d3a491c0330dfe14cc38f831d0ea61d3c36e878f1e4e2d3c49f86a480670a343a786ff099200cc28c90ed0d3e238c5a7912a91c717d460347e395f623ca019c28d0e9e1d443a984c91246277453889f5149a270c4b58a2f06f2064416d8bc301a224643f58ae516ca296408186430066262447187e292471d4c5688923127224fe297828d0e9e1d443a986ff0992361c1fa8937180e15f4276806d1df217d40348ecd21c61d3249cc7510e9e24e2491c75312462b42499c74f0d49248e3a8874f12661c9c4ea863513911f8e37f83130fc612be3a684af03e212542af809d167112be3578915095d248643b877f15720d5465d912291c70c4c47187e380d61f8a471cef9075a018c491428d8e9e1d443a986ff0b7a17043a18921051a1b7429989a722363c9a146cdd5051a24dc5a7428d8dba14cc2648ec911c617d437e80fb09d602dc14648e38a66163c26488e30e4e27344ea89d91392101449f4943816e13b236ec5330db924fe5c085611f9124863a9894109921d4c3a8874f0b1e16f43a18ec9127e17d407d8d87124227745388a4d138625ac5178a0903222f0c2548e630bb524863a890710ea21d3c2de893309921d4c2c787431d9224fc2fa80fb1b0e248249fc93f128341344e3493f927227744e1896b17e228ba49cc9330e4e2d22490c727139a27544d589c91242254a49bc4c90a5e361c1fa857d083e130c21e49358a5e2c42499c967137e292451589d9124f44b455a49218322) (ReplayFast.packedGroup 6 0x25e4499816520dd260631c897980f2298c4b18f7702cb170c2e0808102c90296052870b115521ee43d866a92eb0bec16446078c66181a4b1c03312c63a4a4b8ca5d12df18cc533496380f2258c52e86391409258e391895892c309cc655495980f23b624a6c3a31299255613a81bf041d24fe09b85df21c6157c24486ef045208cc309491d927e24724a6c2af0e160a1c0ee8ddd0d821afc09a80a49297132478646498c5a18e4500455b80f21924319855a928f04b477a493f994618b47a949378c5a0a6a499c6391411248613a820f04721bba48eca63117318b452c48a78622348a324ca5f0c0f18e4503455b8c96280a0b2c1650535146e1a4907c82cb18e489f40958e4622ca03cc70700f216f404a8e7102ca156c324851b0c0e13846cb464980f202542ad85f709923fcc3aa85bd02ca1b0c7ae86490afe350c2be87b5097e19a443dc2290ddd1b4e52689dd13ea35dc4d34649a18239c22adc079012a16f428d857710a1146e73885f70e0e1324552855902f21e1a0b2c6c30bee16f44468e5b11f2352204acec9012a01e435c85bd0e0e132444686d311f2352420b85130a12146c1b980cb207902567648079012a16f438384c902ca1b342ef860e82cb16f4383803318b502562de87071ebe2cac55d8095006101e6264887b00f215dc2d68b2b154a39c40bc841900c6101a03cc87b0d8617dc383807902ca156c2bf8851217a19222adc87b0d8617dc38384c9154a192203cc87b0d8617dc03c87070992156c7ae88a71fe61922453ce712182214636187071ce217dc0198d4321a221443b5889f873a01fa2adc5c10b8621ec2fb84190e0e096a1f1c5f30312330430083e30ab5225e550871690f701e4764487794e218fc52c41f984e60f6c0fc823c90eb28bc4fa8bc3138521465eb884587361daa419c72713a6191c4b945ef8d9e17ba3f1c5c30b82229a03cc70700f217dc36180810f46396c73883a700fd1e8e38385c10b8601fa357c00b1ded19ce1d290bf00cd0a766a1857d0a9a084c80640798e0e132403c827f1eba01e438385c10b8634a420c825b0be60a7462e88b880f31c1c03c888d0da619cc35c874d074e35241178d490992350c065c069026e157c24484910b0e079c13a86ef0476032a339c0790d5e19ca369c88d0e0e0abc0ee83a3050e1b3483280a48d5f22342bb8b2b066204d4353c0691ded19de264827e8ce7132403c80330e0e316c36685df111a3bdc2a1c135172913a60cc8c3683ff00cc3b54079806617042e185ad02ca01e435c8d490e8e07fc27444ff897e1bba274c4c91ca6139c2a180b700cd0d065348a570cee29d215dca591db63e0a12bc6450c8e25da0ffcd430afa1534109826d097e21441a041658e0e17cc27f409b83c2397a03cc079013600cc2d684c90b86170472984e70a8602dc0338c65227e1914878409b87261c1c2e090270df2059203cc0330b5a1daa019c03300f2026c2de877881371bfc03c852f00661d442648e431b161d3c3a9809b03fe17dc3618abf0c3e188420982bb005e0244475809709da13ac217856101f639c41bb806302e6046448c8ad11baa24843f141ff9d92026e37f80790a5e00cc3a8874f1b16132412b809b111a13a403686cd0826357c07e81dd03ce1be421a8069223607fc09b80f50886139404f44e98992177c0158932893b15f421f409b84ae132401980790a5e17042e187470e863524033828b026e409c73c84e680f300cc26480790b7a2d8c6ed84170136096455f809709d1096664c8455172a015c565409b806616f46ed84170a321bfc26482570bbe1f2a03cc0330ea61bfc03c809b0bee1b0c12b86730b82170c24e807f0832096468683b50cd119ce36185f70dfe10a4324449d813600cc2648abf0d8617dc37f85c10b8603ec03f84ef04fb024403342578066132455f86c30bee1bfc14587d0813701e401987530dfe132413e85f30dfa127427f8429172a026c12b44ff8b82170c461449d8dfe1324019827f8be61bf4145860c84fb09f413f84ff1b4a127227fc27f09923d7413f80331b4a170420c829d18ba1d0c0178586853b15f41fd427f8e9e09f442284c909fe139c2be84ed12120a7403c80330ea61bfc13f84290ce635c45ca4673899202f487e427f899213fc14e827d006617042e1827f0626391c3a1800b0bdf1064262c1e10b0d0a763a7827d108a132487d829d09fe139c27680a10ac21d4c339827d05a201e401985ef0626391c8308377098a270c517896b134e1ff443d90b6898b1314802469b865e266a2fcc18f077d17be18f85ef017a1a6a27fc71d04f90a7613e80790e3a211426484e70a9a350c2768753053a0c4c7238747217d0a7618f829d06ca1a8c2fc42c785063c6c1b2822b068509f601986ff099209f416385f31b521bf42708e7901361832163c27d00661d4c2648da5058e14cc27087c90d5e155c2e0803909fe3ffc39386a713a51abe264827d1b4a00cc16384e10f9214cc01c87531e1a3b9c27f8da509c2317403385f884fb09f476446a5949a270c517898913ba25ac1bc912d1b4d192620c861e88531b3461e427f99ba3ffa13ec0330ea61bfc264827d0be636a437e85ef06fa14cc1458d1b08521d3c3a180391cbe01a42e181e10d5d09f63a7827f04fa1d4c01980390b82170c27f889e8bf3170c2e090f120b6)) (q (ReplayFast.packedGroup 6 0x7403c80330772025436888409127071430446d18b82170c44941398d72161a04ac09500f22a34019858f003a04e42b0829d0eae07fa150c49f05421c5c76342a190c61dec4ca41ff9d8e422466e81ff14990a761d2829c827300743ab80951ca601e454685bd198a00cc76480a1074a0a0c09c870b05920b3c1508255067904e67498897154204e204ac5c30b82007403c8033012a0ee61fa806718ca43c431683b9053519ce08d85cd00760c8204ac5c30b823bdc04a8ec8860b0c1401d86a887933dfc190811a812b19cc04a43278c5a0b8a130c6d1064d052e103804104c102562e0807909920f2404a8e53029611542ae485184e23fc228dc51b0c5a10d2294ce93112e04e64318b651eb5007609c85ad00f22cac294801d011e36da00ec01d027201e46d584c90aee2a94033803300ca2034018840714dd1f4611d8239182104e6019813900f20fd43e88a6f003a132438388511ce217dc55289110f0d1f4600e87d100f204e41fa803314de23662e085c300161b2c03c84c90e0e17dc55f80fb01222364275491393a2254c5db89c691b310b430f48d38412082c13983228fa300cc03c801d02721f441fa8a6e910b234c4f647d18e0e17dc36187d090eb21d44ee4845808634ba30ac70b1af509160a3901d001504e600e81391a86260409c801d048a00cc4288a6e896301b42288b38895f21143a6434f8646081a09cc245003a01e42648aa50aae1564227834f210a40d48258d911ca6028409c84af00ca42c2257c01d0066132409a905f050640b41c98abf140104e6035808102710d3e122827d828601e2122c27d095e00cc2e0827d0afa130c25885bd003a01e436f86cb01f61be42fb841f048a0d3c66c861508791e8e5428a7f13491b7e2e18f288c2b1b2c48944af8afa01e42648531095e13b213ec4b104fa412c2e185c11f2d0d3e0ef8c4d0ed509f625885c30b8201e401984c909ce14c413e8c6512563584450834f133d09f639f801d0992394c30a85f504fa1bf230ac61512c51b461d48e488c2b00742fb86c30da21e8a089ca7f022642d430a90b68da300742648e5304fa2afa258c5c30b820074019808118ca20340058031001a101c319829a8347292c4ed89f3138228b47b489688227266c4a7898d132e10fc4c8401d80f2132400e85770b5a14a459585570da2330403684b1092217c422287590292068c0898db68da301e4815801c8cef1c1c2ab8f7519823c741d680691bf60f2c24ec285054d10d646c89ea851b12445ca401d803a3b22109c3171969050e264909312f1007600e8143051a40a421a807907ea350c2be81c504263c6a21ac01d00f2132421a428d828600cc00e828d14dd0d661d29080851b0a0c01984c90e0e22344428c5b203a1b342ef892b0e460d620a1c01d0dbe0a3433b803309923b0c1d181430da24184033428d803a1b7c03c83f50992286414684c9003a177c50c86df00f20fd424e8a0c94330074349806914311a4e03c85170a621a4a50cc01d0992177c77e46778e0e19da36fc0330dbe3a4a506c4c90ab20cc409783c8940f0e9c09a8ddc8dbf21dc39186af94ce18fc529443f83220b6c00c401d80660074749421389c610fa00ec01d1d9107fe5b889f4803b00746a185c30b821abc1d2821310110076764801d09921b7c2e1807907ea412c2e0828313e207fc6418067053618ec82d4a018eda388c4508121014a0a6c170819115262d9c00c49f18be6221236fc6df1d91267e1768e768dbf0074264807907ea394c6a785311ae215744f8899f014207fc033828b011a1a8c1a38b550dbe268c7c28e768dbf1b7c42d86330e2e2a1c16b89ba8dbf2dac36f8e9493e3170c2e080790016025422a499f8e0e0f8a28dc99f13da146c4ea49e39ed2270200ec033003a29a40198e90853b0a0c813401d803a17042e1829d1393002c398c6731d910a762e185c11dee00747648033074a0a7222fc7311831116622f84590bad265666e85d71499007600e8ec8848b00f4220409580ae0fc41e4401d8b86170404a800b003a43c204ac3a5012a0a0c4ca88dd067a084c122499580f20fc447e4095812a258e0198a6e8dbf3e1414a43c98992139c36f8e52812b0e942e0807900661c1c4b1876b099201641f881cd00ce0a2c09b88070d460954126834707a20f241038995012a26824caccfb1ced258e22a8c5d00cd01e601980791e1201e44b180330102051c2add01d205901e603c87550ab525663178df889ff04b4033416595d6217203cc16512c6156c359899500f2256427f85f50d0a43141248ca50c0619a481e8f9b08f92566264806d1f3a15fc6a1857d0f6a12fc37782330462304403244ff80f2156c4ca89630d6605944ac857f1a861ed427f806f08a201a43358cdf017a11f47b7407992c6156c359899500f217d434290c51a32180c33486ef08fa09c445840798c9201e227fc55b132a258c0b289590afe350c3da8f1112c61acc0b284ff0e9a1bc47bd495989923d7485844ff899209447ae90c10afe15f43da84fe80f325642ad899500f23dda4d8c6852286180a4cac0790066258c0b286b31bf2051c02c86890c5e12fc37786f104ea3cd43a6498599020e743b549818bea0df24bcc4c90ab235c472941658066258c0b28fe91e1124ce32486390c7617d43428b0f12ed05964c0896300f2) (ReplayFast.packedGroup 6 0xd1c2ae809f0cb233647018cef1c32098c16889870e2e21943bf89130e4e29344fa896b119a262204ac7b500b609b467740518002007404a80510347350c0a1c54b19f1025604a86de813b1ed47cc40518e7e007404a836d00f201442e185bd000200cc04e8143034e068c52589db145a06fc0b38854837f01e400e8143006625a44f984770d6613243da805b19de3dec03384eb0df20284046826113c5068e2e18079003a00040a181a7012a0db404e873f0346059c03341a3806616f403c801d000201440a1809507ea11dc35984c90f6a016c6778f7b00ce13ac37c85f70142023413084350c5a22120a1cdaf00cd027623b826d00b6019c03981a702cd025603c805107ea170c2e08033003a00043598fe9010221fc6a4893680a3170c2e08033003a00043598051012a15fc6a18d2d0a961ed467c866b18ca2034491847d04520824859409580a2170c2e08f110e8e0074028836d0b7a01e400084770d6600cc264809d028602543da805b042a3dec11e85f70bea072c27788510142146c0d14167825a35a204ac4c90129050e03c84c921250276264826d00b6025603380bb09dd01462e185c10b1e00cc03c80011fd2020412280a50eda0484491803114fa1c5c220844310c6127c298877b174a2282000c01d0eae000404a80510afe350c2be809d09ca3b24080c01d00f200cc14188dd129a3c6c1638a07054e06fc09b81a5064a00ac01685cc813b01446a1857f012a007404e86951125027604e8079012a2a34028857d1a8615fc000801d0992040438581670d721b0435f8bcb0dca07fc0a1841e83ff10f422084e3007a06fc17c416785021c2c2be857f00f2132486d874d07562f2c0b38299017a357c09c82ba82cf15fc264857d21f90406019809d00f202545468001054209f4763409d80f2025454680510afa350c0008033003a0a0c46e894d140e0d6408082a11dee1afc14188dd06b23bdc259809d1e36211411886ee813b028427181ff088d014604a800100f213242ab8559210a059c1fa828d1f8a13ac21c8051057a027477a42bd9f8a3304036807907e20fd400e80330e160af419290a711d2120215eccc100de251c02d81bf04ea2d62028cfc50992156403c90850aae33045e9805100de0fc41fa87070cee387c6af8f7505020aee15e88e6851b13240008f0d02cf132404a8079210a00042ac801d1ca6364405081670d821afc76481db806604d405288a1024240b43b68e23087e2d9c54541679d92025403c8d912096132400085590aae0074141813502ce01a44f88067083e248c0ed907282cf00040ee80950506394c05084c900f2364481a90850aae00cc00e81670966112c248844100b623740ffc03d1ee60b4429441678992156409a803303fe0e946a4816683ff13242ac813500661d3438385a502cf43c449b902c812b00743ab8094819700ec2e640959d920254000801d0992032c7b886c10d7e157c2ef8fce819701e404a83f107ea00cc00081dd03fe15fc6a184e506420a3414e82a105760ddc1d280cb02ce3a4a065c1dd003a13240658d48857701e41f8832120c2019c353428d83ba007403c84c9051a0e944bd8bd302ee03dc145878b127d0a360ee9061190203da0ffc001129602520b3c89710b22aac3dd8f3f0c5a328a0a1c517120d04e60f18d5e81e70a342af40959d92000400e80f30eae0252079c033003a01e426490c70286059c3048d430afa070449f8f36812b04e4000801d03fe02542bf8d43129a0a8408082bb0d7e03cc77b42bb806601e400e8001012a350c4a6810103fe15f409c83210575040600e807909921a4c08042bb8646350c77b84b3057600f40188440857712cc13a86ef047200bc10341ff8272000403c801d099214c415d857d020207fc09a83210abe0a34372843c8203177c09b81010abd07fe000801d00f200cc09c85310576350c4a6857f0ac213240ff4321826a0e9c460874c83ff14c40d28ef70966111c21e803b082607fc5e98321014203dc08d41ff9aea07fa15dc4c90aae15641988135020211540188923097232f2080c4b3020104e609c8ec8854301e438485170d3d0a760d28531079109f644b88591556422466e88748273007404a8d4304da15fc2b080010eae1b040198079099222341d281dd0e9a1bc437a837d06b2010c80d86ef093e04e4191841d0876083c6ba8a4b134a29d41a089f31c1625a209cc53109da028409c81ff934a29d41a089f3150a0cba09cca7f0e2e216c5b583270575025613e8001803a1d5c0198079003a02542e085c3001604e43608d2910820a8414e85610b1e00040ff42a187e239e462e8fcb025a016c13687d119dd000604a8841017a0a14019801d00f204e41f885c10b86002c360858f099242142b08d43053a09b442280010dde0b4415043b98076082209cc09502720ee4142904b017a350c42288928773025409c85c10b86002c39883b88a9b33f438b43b9803a01e436084c90772394c05d8f630d2a11543048059097238040e34139803a17042e1809500161b042de807909922104142904b017a2a346a1854d09da027c422826d19b21c2c14c81e50da204e2488c7171e11210604a88410b82170c4e4426187520982420c5c1012a170c00583b91d911b4621886ee8773007409b8c5d05160e9419f84550eae0e5204ac5c30b82))) (q (q (ReplayFast.packedGroup 6 0x128c04b42618066014400080c90dfe095c3a985f70d9602042de858f145e27d44ee89c313120de416c826107fe13dc41887ed0ef909b60e7862084c31bfc00080c90bee170c2e0825a84af17dc456409d8eae052a028c033010216f4000809d04ce0144122c757047b052c39381db93b2059e31989d4829729c4065c63314c50276019809d14ea0204791409d806616f40408f9f006617dc38386cb175200cc2fb87070d96170c2e0809d0e2e096c456880b19f619bc2a98e6e813b00cc2fb87070b8617042c7885915d613dc1ff825a80a300cc04089410b7a00cc0408f9f000216f40a580330102099c3b590cf00a21c5c31c863b05ce032c499899280a300042c785bd047e00cc040814b04ce1dac0ed82af03ca1c2c1d490cf02ce21640288aeb09f203347da862d0c76447439382af14b2027461d910b134d08b68388a4c82cf059c316881f0c76274c4c78b1d12e506963428b0e82cf27447d78b71123e239442d885910c6059c5898aeb0ef6102c26c84f9225e06920f2c001006602047d441db9f523e7c4a086d5047e079486781ff0052102c20481db0e2e18ec53f80cb1265076e42d885910c62c4c555877b167624c40ed41ff82ce1c5c5f986390c760b7484f8727013907964e888e5123e27544ee8faf13562a2c42d886302ce2c4c3bd840b080a0eec89785d70eee11643c241db981e072e39389c2812f2cec4e889d913ba3ebc44c83bb225e175c22c8cf3012e19f485241a59aba31620a5c03301021dac784803302960ffc38385f710961b2c04085bd0b1e059c38b8fef0c420794541414b8e0e349a089c0011f51025616e82b2806700cc3a98e9300661d5c04a8101803a3d3a04ac5bd03a63b24749803307361b3c38380950e2e0b440338807051604dc12a824d19922a8c72f814b19f5025601986cf0736163c42c8aeb09ee0ffc4174033812a1d3c01940cb8e2e2fcc16e809d0e4e25cc4a98305135502764c4896b060a270a04bc56b113244bc3cc83570f1900ce76480950066025c0898066812f1704080403380663b22028c85915d642bc84f40339d26025c1d280010b7a00cc2e1858f013a3fdc38b82d110120e9412a824d1512225c5858050813b1924501864514a1025e7648e930b82025c04a85bd0d82032c2a68717013a29fa065c58f0b7a00cc42c8aeb01963afa080c09700cd032e2de858f0e463d9485d409d850e077c6e640338b86170438380cb00660272065c0950196040403381131d91059e42c8aeb09ee3e7a0a8c9f505ba270a089c6c1074a04dc4038c23049a237425c86ef008611a462e41018b7a17042f7810114ae34844bf41018b7a17042f7810104ae29a2080c5bd0b8217bc12b8e908197170404ec0671d92025e0008137051621243514051807e14f457181a5029205440a98e0500a20cfa04ac76b00fb000403cc2cd1d91014604b8c88806717cc12d8ee31cdd007631982e2800300743aa801d0eae027400e80010d6615fc3da809500a21324019807d00f201947b58285017a027c0be874d0de208b4334847d182101e603e8079003a0004359809d1a8615fc3da81cb012a3c4203ec03300f2007400086b3013a350c2bf87b5039602540288477203a09140808923006213942718442806702746a1801d00021acc2bf87b5012a014401980790992044c0ed80651ed6032c784807d0e12145c074850c80fb01f43a6837702e60eac5a08a7f03fe246444b886502ce1dfc844909d01a242aa0ffc531016e19ca03ec6f10dea1c2c5c1866903d611f4114807d0646081c4198ec480fb036c03e40cb8d661c1c73885f71a4e05cc1d58b4118a619a40f3847d04521bbc219820f064602dc06541db800201e400e8051012a027408986b31a8615fc3da8f11039712cc228887a828f1c1c2fb80fc8227350c00e86b30afe1ed4019814712b2407410b8d490de21be440689230cd61d342a88f35068609d480d8208813b00743ab84c9000201447ce8095154a3c442648079013a42140008051003a3e7404a8cb3154a25ec0188b070ab211dc6fc812f03b60284080409d803a1d5c2648001154a02540288f9d12563a2c2648001154a00cc04a8051003a1acc7ce902d1256358409082e706aa32cc4bd881f10b62dac14a80a1052606bc015880d00f235242ac8df912b2253409786f1053a1d344698f34812b01440198079003a000423b86b3099201ac040875721b6068c04a857f1a861ed40d2809d19f2085413686f10df217d42a886ef00ce1d341bb81ff022602f404f80f516e63b146ba8f2282270db411e8113039507fe28b8b150a1a10ac8194113822614c405b807d195a0334168891102cf216455590ac82273c2407a8897013e216c43180a116d62d94089409580f2059c00e84c900a2156400086b3010202520dfc727034f18b44e9409580d63b3423b84c909d613fc04a41a380d601bc3838e710bee1e1a0b3c001010201ac26480510ab23b342774051803a1d5c2e185c10b7a163c0198079003a000435984c900a2059c6328d4912f61db4090892319ae068c45080c30a6219e408c41a39246352414d82f303221c5c431877b0bb6127c22083f50c5a43c20b3c001003a068c2e184c900a201e484281a7006616f40008081003a11dc35987470e7e23f41fa8067050a02f447588d909d610dc04a8167025a) (ReplayFast.packedGroup 6 0x160108003003600340028247048a003400d800300fe00160018021000a00940b9800d00361c9c3ab85f5012a076a0b9c00d003617d404a875703ca433a04ac7071ce21b0c44f40258006001400080210a8a3e7c7d48095219e05cc52689f513ba270c16e802482e71c9c86789d1138e26ac545885b16260eec1f08d830c66276204ac003004200142fa801b0d8626c43b540058006006c0068005048e00ac006801b0006001403fc70b004200cc1d58f10806716843a64005806600042a28021000a00ae3ab8a6e800b3e7c867800512823ea40d3802505ba072a012c71710b621644328b130f422aac575877f1676072c01281a300a20de4635905d027e0ad40ec81d7152e034c3e0802b0ee500ce00080210006006c00687071ce21b0c2fb807f06ee0e745a081730ed63ea47cf8d270c4210644a081cf051a0a3c13380950e2e225c168803321be324a04ac859155602540e5426793a2226c48f89dd1f5e26ac4e98a8b05ba216c42c886516a62c4c555877f04cd0a3653f871710b22aac45482b3215509f62fb8265a1a20986606866e848f1c2c73886c30bee0eac03f41ff8e2e2164555877c8277002c09d829a8043000c00d800d0042156c2288ee50abe02b609b88548043000c00d800d014a008405684511dca157c09b8870814b0abc38583a303e24324052402180060034010808988a201de7728b92804301dc1d38001001a006c00181ef125622ac005876d05362aa40108633011100861d3892b000242841c98e091516216c58983bb07c20b741bb88650efe04fc42c8aab16a6002c3e780210f9a1b5489082611b0621fa03bc00300ee1bc437986f503fe1b246588aa500862b1482b41ff80ee003483080032192000400d81ef053607fc864892b0dea1bcc37887bf042e37dc71f823d958a163203bc00d20c2000c00d81ef00ee1d340ffc6b3027507be3838e710d8617dc1d3826500fd000e0018e9283a71c8c4b740038006074c04e81ef0eae3d320f7c1d30039011638b804518dd074e76481d3001a000c3ab870718b61b34006839320c2006c032816e83a7000c764800d0eae1c1c00d839318b6418436680651255011e2ac86fb008d000e74980031d91025e52280058c5a290a001c003055e006c00681dd0ed61afc80e80a480073b240e9842503de08f404b827d123a3d3c16e871710b621644318b1315d61dec01280030f3615ac1dd8b5307c2028483d872314ba18ec4c191211342070c304868f1e35000e16e871710b22bac012800d128a293453182470ff20ddc0ff82dd0e2e21645558b5300060764159400385ba1c5c42d8b1310ca1dfc09f885915d601440d18b3b15562dac54b87a910da2b1c0018005015e04943b9427da00a27d2133c13f04c1091e00d901d125508f676481d30e0e00343b586b90e9a0ddc00d809704ce397c11e81cf14fe1c5c42c8aab048e1c8c15989bc848f091c4fa426780361ae4383800d0e9a0e9c6a4837704ce1c8c52389ef137a294c5458a9b0c8e191442d896513062814589803b082612cc877844084cf1c1c00686b90e9a0ddc00089c314b222cc54d864512d62824772803b082612cc1b7844084c32cfc5898cff0d021dd43d682b5158e034c057423d8be61c1c11e4247839e17cc4e18a9b113a25ac4d38bdd114e079a11ec7af200108be05a80688347102c0d1422183b20e0415941ff8ac208ba014c2810051048672a812101c3078c72f402981c225d2012c029004a13ec47841bf8e0e397a0d1c59909ed0486325864d12ed02261d3893880f3284454e8a4280370034000801b0192068c00080790037003400d808918c604841cd874d0d963a4a090c08914ea003400d8c6302420e9479141218e9a1b043b54089824206fc365801b01123e7c640913d001a022409081a3219e07fc39388b883ff00340d181a7219d06fe00681210d96022400d84af0e123e7a090c0891d9104064c986411339022600d8081074a04043608c8103a5011616b8a868037000427980450036099c0408e9280370114000800d0a8a04840df8fa904421b043ab90db219e006c6ea87270eae1b0486d89ab138e2a2c42d8b1307760f843918d8313ad006e279823f128a232c4858a4d13ba270c4fa82dd06f21c5c42d885910ca2c4c3d08aab15d61dfc5e18c6b056a014409f81d701a622ec0ff85990f321e4c00d87c30f1a00ae044802a84430114090823c83cb18cc53841bf808a04840d5d0cf037e22e2090c045000201bc0068081074a0404360874d0de21bcc09085a5035618046608471048d06ae34a868f025e1e72090c0811239040604080450201025e0008c7c80a316747254045801a22340d18ec880670b74540402b86960ef4110832a80371e4c3d6871710b62dac58980450ad22d4c6a280af03562e82006c0010b82170c019880d001600c400680c9059a101c22f400d8b861704019800b0eda16f471180010b1e3194028892b155200340528e8a801b0a6c000886b0016006c09086330eae003200dc29b001600c40158a8b10b621644318b1315d61dec1dd8b7f0bae0f8400d913e80a31f8c019c03300a2025c00080c90dfe17dc3658ba8812f0984000858f0b7a17042e1823f0066020402880c90dfe17dc3a7875303ca1c9c4e888e5123e27644e389cd1f5e096c1ff84f7105220ac5898b3f107a)) (q (ReplayFast.packedGroup 6 0x14bc68b40ad814a36a406440a5860e0c6461783371a7a27dc18989a9138a287c18e896d13be0d243f88a31135227144fb896d143e1c0c19b89df06922d343ed8aab16ea03345b486da812b17442798a410b4615943ee4081814201fc07f8db9094901fe5208337017a213203bc9a90cf625b43f487f71975011e797850e8057058c0b082b480430b8438b401d80023b52006c5f30622348c37a825a8007287c87a8a5a8003000c3a88001001a008400e8f088043003453a8f23001a0004040855a801b00040018755001a007477786330002003400e80030eaa1d640108f7700de007403680030b5a1b2404a81f1075a048403f402180061d543ac806f003a01b4364809503e20eb4065801d0d9201bc00185ad008e01fa00ec451000616b403b400d80061d54000800d003a3bbc00185ad0002003400e802b0e4e000c2d68021019500ae0b380219ce20ea4123401d800616b404080a4801b000c3aa8001001a007477780030eaa0034065872702cd007600080030eaa1d64006801d2156000c00087590eaa003400e8ad105ba000c2d68e7106ee17dc361870703fd00762fb86c30e0e270c4fa82dd0e2e2164555826d1151003600185ad010207bc80e813a80030004749400583821eca000c00500023b24001801d0e1213342d68137026a00840158031001900ae00185ad0159000676480030eaa000407789708003039436680030b5a1c1c3a6837703ba11e403687590eaa000401580050ba203bc50b88bf120224ec53389bd145227bc86e8a8b10b62194589877f027e1abc2f98e5501da0fa450240ed951621943bf8bd110b22aac3b887c501d903be391802a81db417407680d501a206ec0ca83c281db2f6c3de82b881cb00ac002901d02dd00ae00187550056052a056c1dd092a12648098fb8805700ac76440478e0e0384022c64d131100ae002802b000616b41d181dd050e1b344958135140e3cac023402b80061d54002802b0e8a1b34495813510ee000c2d687070eaa011c1f1854f0abd00ae001875913ea270c16e871710b22aac383875514e200142d6874d06ee0e9c49582b3039e357c72f8ffa803b1c2426680030b5a15640799018801b1c2426680030b5a2c1c0778508800b3a4c0018755000a00340e98ca280371bc4301400d80061d540a58005800616b44468ec880070004006801b0006032416686ff000a39c436185f706ee1d4c0568d0d008a091c5a0801d099a39bc2868527128200ac0cd872713a2364c4c7402b943a293449289dc803b000c37f80010192001436185f70c42006c0f380010006032400286c3015a3434166800d1ce200ac20c801b0dfe1d4c1d685f70c42073c1bb913100ca3c4c3d788c90ac22c8c48c85fd0cd219c45688919003a17ac1bd82b30fce2cfc479401d903a2aac393801c815b000400182cd0036003406480051ce21bfc36187530e9e01fc1d685f70c42428c5918fdf0bfa19a203fc5f71ce2091c1d58451195e2f3c462407da02221ca022c001019217cc37f817b00561854017402b8dfe000416680c90ea610a200ec9ab113a263a002c07d0007001478480050006006c00e855b015a2d1200ec00514d23a44002c01d001a000c0028c9d190200ac2668ec302e63b22015c00d000a000c00e8c9d099a00040158045168a2a942fa84b1025a08f2015c00d0006001400e8c9d00561d5c64084cd000201142288aa5164643fc60a40459d92007600080050006133400d800d008a02941d181dd1ba21afc24a84990aae2c1c2b080e5208a31f400e89671ace268a00ec00d0036029400e4045800a000c384800d01da011436490c518b5011603f8003099a1c24002806d001a01141c99061194e320435f8dd10c0e0b8a022c003000a133402240ed800a000c7408003099a1c2400280ed20fe01a203fc0050006133424c807f190103b600184cd000a374403fc393008b006c006800100d20cc4591821d203e1cd2015cc9d1df23202012c283054d00160018709099a006c0068021000a04cc01283ab01da00cc7bc82c9059e0bfc0f44025801a000c00d84cd0e12008403f8003001a006c266870900420014000901d026600ac0bc8757004a044c2fa8e6f008a216c58981a71dde18cc87441a79f5e425a012c709099a038c0128d2482f3001401585f50266003400d8003099a1c24010901d00660ddc0be8179160e156420d8e6f0ac20094089889710b62194589877f21121b4c5cb8ab8805704cc0158003099a003400d87090042407409990cf034e000c384800d099a006c0108005006605f480e8133160e106c0128001112e05e42ac90890abe113c2c6815910ca1dfc0bc817d1e4a0ddc2668f330e4e1b4a099c005001a006c00184cd0e12008480e8e710d8617dc1238377073a2614799828d039e314a03fce69005a2cca012c0e31c79001600d8003001a1c2400284cd004209645ca8b07026600c2010c00b0c1d0016001800d099a177c384860e8007008478480210006006c00286c9012a07c401283990ed6431403f81aa82e71144364800109622a942af8b23025a1ed460a407f88a217dc20790d10bfa1882012c00300420014364801b012a07c422880250bea0992012c00300420014012807f0055025622886f121a501fe00680030042001422886c904fa39c2012cef903e21bc43798ff30ed5) (q (ReplayFast.packedGroup 6 0x29344fa89c3147e2824517819111f600d40688dba806315840e587010eba02046d4831502de00c44b589f51386040c53c83ef145d00c62b081cb010205bc2b287010eb6043426484eb09ce02f40188fed1e1a3f12086c7211481040e63384c7017a1f2a040c75d0eb6072c29985190a5e05ec0e481d31baa14bc29984d50e4227dc4e2898b114625b4505810d1826064401a81030f6e2aac5e189df01022ef20e9c96b131229344fa89c314f228bc504838903220b6c01a80d10db231fa0e4c1cb0a3214bc380875b020a15840e986f70bee072402c83fb09de02f442b87ef20e6116a0e9c1c9046208e463a8e1a82f7041438e817b05460a7c473417b8396041438e88e90a3214cc380875d0eb6074c0508c3112d627d44e18a7905b605ea0e9ce6d0c19072e3a781a680631c0469385f7119200c20d5cda11f5d069e769819d859a30ba0cdcd3d19a23db20ccc90d1441065650483eb14b105ee4b589c3071228bc85b86d90f6d05e63a7885282e7334415941058be61c0430682850dfa1d3c6224049809204120b7c75b2239058e09d841b00da315a063cddd127a0cfa046c519098e023427584ed08e20fea046c519098e058c2c78b63011a391c063805707f5058e6b885190e061c7c18c82d102e605bc3f0877b02f229e4526896b1386269c4fa8191070a058c1df417982de1f843bd8b650a321c0c38f82d10632028439089f7149e282c4b681910bb6109c082416f8a321c0c38f82d1063202840b0816f0a321c0c38f82d1063202840b98161173a35c401c829506aa29344b589c303220e1414b83c3035e098c10481cf1c5a1fac3bd816282e702843fb87df02c22e7405087f70fbe05843fd877b1ae20a540b1816f8e4227d20b1c519098e0d54526896b032217646178ed50ac237646c2416193ee26a46348a78828f0d246998ba2827f3dcc02d413b8a32131c3818dc116c504ce2648c2e824314cc2658942823f15ac53c411390562172086c4d50a663784451410988da1bdc6c340f38ace28fc5268563143903be3928a7081b717dc41a409782fe03da00fc20d041609cc0e6400d80760c5c077800b04ee2ca448b880d0332003411c822b046e07040fc811f073a14c41fe801f0c3610c4490401f88821b9400f8d271da9007e37886691da9003601d800b04ee0c5c5948917001a016c01783170166036a006c05700b212e40e683f30d2a11fc220400b803e0c5c00580b519260f5c18b800b016a1272005c00b062e00ec077806900ca215c70380011d09002e18b800b014200341428097054d02fe50e8a2f147e158c3ea400d862e002c050803b0276003429d802f017d025e00580a1003e0c5c1eb8c928017003429285310a6e14ec18b803b00160ffc079813b14de1d5c04b8a2d144e18b45124097812e286c53a8a4b1d3a15ac57c4097812e284c3168a14812f025c0848829162613647c4856b1171042619c84f70c5a166c53240f38226002a05fc13f0419002e05f8109001608bc05f8109001601bc006853b003e0c5c01d813b192604fc07980ff079e2cd205fc01f062e02fc0ce8c928213007c18b803b02121f4c140839719b6348a084c01f00760c5c0cc811700d6003429d813f122e03fc151839709d103fe18b80df80761982005c00d0a760c5c01d80df016a002c09d812104de083448a8a6f09721bbc239844081bf00ec18b800d0a6214ec00f810914de070c3e989170fca3bcc1e38fb6801b007c18b803b023a223c06f80b501fe04348058133028e04cc086801f0426066401d8317023a030c0068928828f23dc22186e108d6255402d4133803e00ec18b811d022702d4018410d803e00ec18b822f0239042618b803b04ee00bc10640ff807633dc00f803b062e047405a80310076007c1098199111e03dc01d8317003e047405a80c30d0600bc577891b0fa624a207bc5cb0002173a06fc317017e067465640dd82c2136200fc0f7003e0c5c01d8f8b195a037c01680dd03d60f6410640df803e04cc07980f7062e00ec137820d03be044c06f85050a0e183a07bc01f062e00ec0778bbf12f6104c7c5813281df0784137820c803f042400f80ef062e00b414282a700c70d7c7d6401f82120c5c00f81630559007e07f83170076007c1af806304de07dc0b74063841a0784031839d02fe2982031ce0d028e3b2200fc0ff003e042418b803b021a1494031816f03ee0f6c1ce849d01ed05be6af8bbf12f5059e3168a7482c70f5448b40ff80760c5c084813b0a7603fc537413ba1c21f4a07fc10d062e00ec13b8917027637ec01681c3021214ec18b803b01ba29bc25c80ff038611042398a6f04ee1bbc106825d03d505862b38563147d04fe13b8a6e8277018c10683db058207aa031c06f00d609bc106806307b504ce18b803b195a1114221819d08d604866fd8e6500b503fe84d8317007603fc1069049022707ac037841e81ff09dc1ea83d91cf62f1c53740f3862e00ec85380f307aa0832079c3170dea0aa48538f21007607dc0898bc7195a14dc07f870703c2186430e80f301b620342568763088211cc6774113862e0f5c85340ff862e429c1b4835f0bfa0dac378803b022e0b0c0f5825d0f623b22079c317007600b40178c9307a60832077c84d062e0a141538a7906be331a06dc0db0332324a076c63f14e50396265884c8197) (ReplayFast.packedGroup 6 0x10644d4825b06aa3212074c6890de60a34017cfa7185d003e13689c50ec227dc16e8a790bee1bb4375827504e2003c017805b032e067c0a9814902420ecc4b688111462034438b8bdb10b20ffc5558d2717821bd419f89de805f09d435885f700ae1f5c613400f84e209d435885f704fa016c0078c9f0241003e13a86b10bee09f402d826d138a27dc16e806d001e0ac431083ff0e1a199c518846508320a4c5ed803b1bc1003e13a86b10bee09f43eb8a4100b609c4131826d138a27dc16e8a79039e07ec0fb81fd02e6199c4ef8465005e04c414581170c3e00bc036871710b62c4c1498e29110e03a4286809f0a2a0284007429387fe28c420c84470a6e37845ed4117839e27144fb82dd14f21c34518871710b621645898b6b1556045c15480a1017a003e0078a1e84fb09d435885f700ae0a4c333829904fa349c3798be5185d0a6635885f705621884379826e852709c40908caf185d0a367958c2e822f27140b082b701420334068811712d905ce67a8b5f02e509f630e85f717d21ebc137cbe517d109b638781e304c1099e5188801157a3e32132c6bd0d760482130c5f71b89097651a864312f903be0778a3a84b70ee41a74259845209ea123cda50aae1f2407b824108e62312122cd43210904e61d483ab0272048211ec6f5050a18320e9c70d01c2074c0f18a8f15aa05f47bc82ca8473000411c86690cce303402c8be884730004345868d17d20982117c06f0765087e17e82a6843b146420a8779042733dc37041ff80b2071a0fcc563163104867418001024224ba0f8c5910fb907563808d2682eb032c46d41218e4a24aa046cbab00ea05d41e24055862600c2026c1a7009a01540f88766809b293407887031622013452680f113ea270c53c8385134e3b2c3b38b8d011a04843f48653019a3b5426388e3027504864d3870312d6270c1c287f719761cac3948347147e29ac0ff81d4809b01345318da9063a02343b3404d94b2293453c860b03f21bc43798703145e03c4026872b141228fc3948a6b0c5629c409084eb09ce03046d290bd0aae3ec42e741f9a23627d45268a7912d603c40c88ecb03f2073c6178ed5098e182c4e189a713ea0b4c1c281ff03aa0d1c1ca8d39077e1fdc3ef87e9052a194c05080cd09da39f4287813b085e016c119820883ff0ec42df90c883ab131c0ea81ff1256086430987ca83ff125c20885d283f327d44e189a7149a03c4765896b14f20e1426e87e90fee32ec3958729068e28fc53588570c26418c10c83b107650756284850f0b7e16ec1b9897b164e1a8a02aca4d01e214643818c4b14c6270c4c481d5149a03c428c8703098e27d44b5819105b629e41c28ed51f5a0acc14187e915da1fdc42b83bf068e01520f8ca4d01e21c0c28c871f011b07c42638519011a1d3c27581ef1d9507c63ae81f8811b02343a78ecb0a32131c7a3408d83e20c4c3ae85f31f1607e43ad8af50e9e02320fcc74f01e21d6c52641f190ae02f43ae831e8243101453c85d10de230bc76a8fad06b6350c34e862e809b03c429980f9145e1744090804d01be1d9a026ca6309aa29e42cd89f51386251448581f103f2013441c8d950fd61fa43cb887d1aba424489280b1090a1ea40288a9681bf14cc01d911b063a1bcc10f806d00d623dc37680de83f3270c4d389f505a626240f887db1ab6132476a829711c635ba0f8c9f514f2270c5848aab212213740268ed50d3a073c3808d5083df30bc76a8d430bee1ac4317412190ae0c5406182851b5e04846f582a908e2056c88f40f181e228ba0f5c70b15b1079620a8928823f047c50f41df8502348a0edc70d0a0e05fc12d41d9920628fa0e9c1e30e1a17cc388860c83971c145c541c98002279c0bdc757147505be4968001129104362cd8591138a00044da41038a5636da040c83d10562f6202ac283017a132c04084ed09d6100423880550b11020627a8c1080ff29e42ca8a3e806300c43a7807f14f21cb40ce89dc80ff00c43a7805f8e42067482340318eb644740818c0b1b1600e402f89551b5214643a7875b0eba00c42c785a31d5e15146a1807f0e4e05ec4e6407f8b1e166c4fb89c512da01fc0404031820636a428c8c0b0e9e00c43ae90f701e21c844fb89c50fba25b2078c0f112d5040e081805f8e9e041402f86b11da903c64fa810d1385017e474806500ce393a018c10500620bf402f816f11d2019407841ab99ca29e20cdca23145e159451040f180620bf4082805f02de23a43808b8b0a32302c14080f1005e0b2a0b7c03102071d3c1408f411069017e3a7875b020500c63ad870100621d3c588805f0a32040a02fc70100622c443a7875b00be14cc081c0f3059a06aa02fc0310e0215843ad8105223a017c4e18ffd0aca24d44da90ab10ce412c6d28c5c80bf1d743ad80310e9e447402f810302de0b34079416f8ac223b40cd81c902de27d42b289e7066221a20e4c56112d615944ae83311029066e2b08a2f0aca28840bdc33110e105be2b0810d0aca1c8403fc0e500fe29047f38e52821b0fbc53c41038eb644743a7875d0d563eb453c8a3112da020649389de80bf1d743a7808100be27d2040ccd90eba1d6c3a7911d020629e4518896d0ad60b6c50f80810336358c4ef41038e9e1d6c2e48fad059a02062e484c905062e3c3f740318e9e00c201ac96b1312))))) (q (q (q (ReplayFast.packedGroup 6 0xe64220841f19ae0e2a1ccc4c3091a0e2e77c8e1c85f323ac02041b1844617d40b6807b0d1a22043458685036239cc17c836d868e240c44442238bea04b437f86fd02da0bf40458099813201020a9c71d0be104b603d8c2e81fb22b407e409f825a010203dc07b02a502263468f2b00f622042fa804109a204b42ac820901921c0446486fd01221d7c2f2836d02b901ee346807b059a13246a18209044501ee044858f00f6220409780010d1a0e2c2d48f2b0b5e16ac09082190732154c145829b1d1a0e6c53b8a311de2010457b809e873702241c585af0b562204097868d1e5604841cc828b04321a2c1718dd31d1a0a6c2a985a900f6163c39089a714ea2a140738af7145d0e66771855c87170004342876284470224440812f0d1a13246a1855d114a1974145834506863a345768181107e140407b4089910204bc145826301120104021815909a21ce203dc881025e1a3403d865d04460afe08f855e84471a3403d8657110204bc34588dd05061a8c0008c5102423b945a28223002a125c5768c830e76443c0f3830f0b0e1c4a03dc5f500f641aa111c5f505060004772822315da1a2c44088dd20be217c0ac90a7057e08ba09bc137008103f609086c501f90d761c5835d0e790e5e824808a871300043b340c1818215fc275438594e2306c00080ee862f2ddc3a8831686f70c4c26486dd0a66030c55b86f51dda409415443798a321c0c38f836f86321d9a039c6f900e50c9658683cd1c4d073618381cc81e303c45264231864a25444c682e5135904364db810d1365060e1d7818282e314cc18e8da881c7133429380e302e1076e0ed8b76839b3724586823103990dae1838da886b71c04588435993163674539434f803a0ce2040c0810bb50ce666a833914d50d2e1a7834a86a3279c39289f4869f1334146434b899a2aba0fcca4f143e29040fc896c86831b9c4b643398e5e28fa19bca7113ea25ac5268c3514110cc64fa896b1386269c5268a1d21ca2772197c4cf0dee3e52149c293143d0cae31a89fc864f0284870432586f6449c4c8427d87da1b5c189827c864723845b78d7881cf027c020402d81ce00b2190c313054d076e291841510de126c0ed43178e06148c20a87670e861c7c2858e451c1a038c18f431193120c4413dc00104f50c464be8725131109ee390898a84530a1c1ed827b04520cf213dc28704f6093419e42ab8bee2b7a11ac5f30626070c587820f046a070c6fa421384261b84284850b00da341a142c523180210546d6848f0dc102e614280b905550bde2db82f68617126c07b43058de21bd40b642ff85f202e409582a718460574187913285f30c546ff42f78b720482171c28b0d450b661368ed481cb2bfc53c8a0b01ca296c76f826d1d41039653c80e50e0a1c9c4ef828715da3a82165c75b058f193c53942c38a5e238a160c71914b6039415ecaed05170a2c02042bb8d6a1adc09042b98a6a1d9a117c06d045d0ac6334866f08d2114a151c4cf00810a8627b84fb0b22243214ec2ff16f90a6e1cf840c8533032461342938ac62902146c751185d09f65ff803884eb220c47b42718b8e0482137c57f01910826295820909d602ee05d804084c70cc4020423d819230ba10dc4cb008108567a885b103b73a3c0ed8f508413313c70b41fd8bee01bc3628bde801b17dc2348be90019065e0b987010bee1ebc464804082e71d4c617415380023b2c0008cc68293283c3928a1c816b02d4020413f87220482094c2850081047e2688040822f25b44e28a3105c2034444540bd946a18fc51d406780ce01a42398475008202f426584ee81d31c3c17b8e2680e70a9c032c0bd008301940204069861633ac6fd813e80cf1be411e404180d2019c090402f8eb230ba006c6550c3d000e0018a4f04da271453b876501d219c434287b50d12003437986f50e1a04a4017885b0e2e0b84778800b12d900be13b802f14f22c4c59f8725148201cc50f811f09b21cdc0508cc7068e3c8409783431352010448b880080e728c413b802f04da27146a1807312da0b84068871710b22aac08b814909d610b415b81cf0561052605d884c822f40d433d872706ee045a094ca5b025229da006c0030eca03a43428a77001a296c094c6451415003635885f70c3e0ffc13689c514ee21e400640e984ee00bc001826d138a1ac42fb8a770dde03a430f83ff091612fc006c00d16ee25b451882e101a22f6a074c00301d2073c13b86b10dde09b44e285f714ee1c343338a3109123594006896d05c203446984117a0ee277a074c2770d621bbc01785f70562122c25f8669086610ac59482091b060c2c020402f8d6217dc34386ef001f118c33340038d6229dc00780030d0e12ec377400394ee003c2fb8003109603a43448c45051a003c2fb884b01d21a243da86b10c3e045c0178120822f09bc61781290ab903a635885f70dde17a42f184b5024230bc3d78f9c800709b44e28a770ec227dc16e8a790d6217dc37980e90bd2178c2f686e9096a12f433486670e2e216c58980031f3a156410d8121042a016a001ca410b3e360c2738a1f00062ee2074c6f314ee003c53c86b10dde1a24146872713be03a41a88c2e81d329e453b800f0d621bbc3b089f704da271416e86f30e1a1a2438b885b0e4e277c1468b6b0bee03a409081e1056208643ff8be910be) (ReplayFast.packedGroup 6 0x8f61ac89a91416262c646823d020a0b1a1acc34f1416262c1638c8d0bea262c1478a0b0d0a2c1445886690d6208f20eac3ff080a07545324299853229e2165c70501510b0602f8a78847b18f4532419d931606741658a0a83e717ec5058219120a1b1c76f419d833a29947f0819d069e17d40d88b830479067653c81f30eb60d3c29a83590bf636a4160819c87b319a4336849508a50f5619e83a1073e0482187c0cb02ea08043b3417582ea1d9c1878319007a07fa09cc139060e0a2441343d380de01ac07b888c8217293415e896b0276287407980bf172220f442189a710421dfc26c80a102160d1c68a89890272389a1e6c52f0436390a1e4ca3f149a20ac41e864f1c6e26240b880f2878f02d4073431b8636366a1e1c61f082e14343a6817d0f0d04662998679016e04621ddc4c91eae098c09b812d0aba22940908f1318810ee62fd871519c618b40018a6486970d2c35185590aba0eb62498120869704d456641ff87ea14bc2238443091607fa10fc4c920be113c2be8215826e15720a9c28b13e1042e140821e820f131c083851f0216054c2f085810b062d8c6de83fb09d9054e28f87030ea236cc7c58b69185d042e08580651b65042e3a88577185d041e08385d10696147c3a883ed1da6054c758810b1d31054e3a8851f0ba20d2c08383851da61c847568f03021717dc7a341078ba20d2c28f87030ea21c7c1dc85f3042a105c1d68c2f0a3e1c0c2d48b690216041c0a98db71e56231c1be43b98e06147c3a88c2f0b52169c2bb80c8875f097c79d43ad960213021d5c1e71a1d0ea62fb821b1ead047601d8537016a412408e439d85f637a2138c5c504e10e6e751800106710e660008ea286db078c6b58289104e14440be812104ca094435484c508661bba19bc5bf0b760482195c2fd00610c9e3788d0886131a445c142d38bae176422e851c857b0c2440941d3860e074a0c3c383030e0f0a06dc28901b50a6e19384d883ff0fd489c84c303fe1822084c4470886122c89c84c302122e0a122c06521c108162b285910e920812109c9dd03e707cc769405195d601420f2c5230e062c4401e8c01082a072c10981e50bc6131c5d8423192062772116c017100a12aa104c0a101cd07ce000890280cf019c58741ef8846135a0f5c21b0df9012602484d881bf1d7406f40dd89aa03720ecc00103e506ee0009098836f0004612419b8436082204ac7210129051e16981468173086c05c416d83de3b4a056c001015905ae077880e81831324060416389920912075c00101d5004e000801282630a8c78f412d850e0a6a095c6c317e90106095804081df04c402040b38166010205bc0b70081024604880408127024c020408f811e0102042c085008102360238a750d0a052a023c07b185e00d6342807b006a06c4023808d0ea203cc0b987670dfe03bc0a4812d133228fc51b8a331442044c89889fd02c62e62096caad0e4a269c1cc89f5027604b20b1c591065628da09dca3f149a1644517412da262444a046c047036200d403d8881027a1a142fa83ed06da023409682a31eae240a046c0f3119629c44858945134e28fc50e8a4d12d639344128b130f3e1dfc41d8c2f0ea627d41c5833705ca06dc5c885dd0a4607ac0b58593094e270c0dd808c825b01ec023836d01e606c41f680350ce230bc3a9813b170a08c409682bc827701ec0238148825b1c94089c9e717ce2572023c1b111021a142fa82c30436044c38183ed0a320ccc09d804706f2160c6d9816318ae16d46ed4047959e2c7c0234113836201ec08981230dfe30ba089c07b051a01ec0b98113043617d47ab82c3006a01ec342867101de08b40b681d90b2204b41ce909e825b20f441589031ecd044e161803500f6220409e86850ce20e6c11880ef155e05b409688af125a266451f8a3711ea26d44fe819913ce257425483550322044c6f988df0fee20f42b78383078a35640dd416d945e265c0cd89fb12b627942548e0a825b1644096882b107a0e740b68a08873b16442548e370bb615941c5439b80f605ca161c21b058506c603d81b1185d0d463718a78857b266c4af89e901561a6a0d8c1b10ea200d403d86850ce217d43a98385073618141f0835101e60af41ce83e517090e76439882109ae1a8450a439b8d1a071a03ec999147e26d44f3807d07c90e665318a3f149a28bc6028a08871729344fa819112d506c610d81b10dfe17d437e82898512010217fcb7f13f90af68a78a6283631a1403d80350dfe1d4c0d8822384360af20d8c78f12063c9a0b6c9ff13fa255c4d789e10aca07c2096cfa11f2613e45bf80d112ad02e62c18208806b04a4345812d006a1d4446e85f50dfe01ec44082f90b0a0bfc02040358362088c2fa812d0dfe05b403d838b05a20c3c05c836d0dfa0a8c481803486db1d4409640b9825a1d441c5830f0bea05b40d8803d044604b437f807b11021a2c342839906da3be41cd8523017217fc20f8440873700f447b8447159e0f84079839b09ae28745078db513950e6e40e8aab219e240c290436d8d0a1a2c09686ff04460e2c18783990bea05b40d8803d0dfa0e7438e8cf7073502e6020836d01710e762fa816d036200f409686ff0dfa38741cdc71d054623da1c5c5f502da06c401e8223025a1bfc37e868b0d0a234438f87530bfe0a8c3a882f90a7e)) (q (ReplayFast.packedGroup 6 0x25b44fb819114ca29e41028a41000a017c0258281004e3a841dd80650642394c76e83fa8097017c0d3852f0a6600e41898955149e13544518a0b12da27dc0c88a65040a290426480050a3227141a7892713be37dc10f8ccb16ad0046532896d138a135428c852f1146282c0b288390fe61f6c3db8011009627dc1748a78802327144b682d5149e0a3c02f81ed121e252400889f7032210fc1128d59052201dc1e28381070601743ec863504d503fe145834a81f7293c52081ab1c6d012e07d852f0096282a07dc9c512da0b5406481f880972994008c75d0095001e38f84eb05a22062002c0010006296c0028a7300be004400381711d55019e01d80ff00de09d2003c001000a29cc0018a5b1d56000400280110aee1d9c000805f069e004453c8d43063209cc6c58039000e083a002c005002300040ce40058002017c00884c91a8615fc2bb8005069e1ac43ae81710e0217dc46a90d101f606a445686fd0c5e15440908f2f030500160008577149e15fc6a18a790022271402f80670eba27dc06d82d1063a0c4c4b689a9032200145188ed30002350c145811106ee0ec41d988df019a0d3c0a18b628223350c8138ddd06e62d8a002c57f00ce000402f80111a8615dc06d831d06261d744fb8a7913520d54527896d138a13cc493807713be0ddc00240db8002017c297875d13ee293c53c89c50e3e2ffc51880df12da034416d89270322277c47689a911be0ddc09b8dde80cf00040018ee080630dec01c8954800b0a2c00240118002017c00882d901ca0322008c34f0022000402f80db01910046000834f0afa15dc3b390791da5000e000800314f2004402f8333069e17d403d860109c2065a013c105048a0322008c00114ee29e400180110ac2009c3b18cc71d460a1c31390c51c5e0e8409a90c90a92044419b8097143e08245a9402780023b4c00080031daa0a1c2bd8f2b0676085c2a8845102660d1200dc1370685000e000800314f1001609b8ddc8007000400185f51d41000e00280030036009c064834f054a350a013c001038a1d8a00dc00100be1d8c7958723006229b43018007846e06ec82340058002000c532800514ee001c4d48031161e18ec4c540078002000c002800714ed0016000805f000a0322003c01b0002001c50f82071df5001e000801b0ec2293c1db89c50006299400885fb0ac2233c487854502de135439387171a6e277c42d886110b2218c589840115d61dec01883990c4e4314090815f072243242c7854b066e175c2ec81170cda28c474f814101f208440d18b7f07ba001c6808027036606b200dc001051e1b5400180110ac215140b789f706aa006c50f80c914ee0a7c5278f2b0d2209da00dc001000629946a18309000a3f72001c001002215140b7800300ce29dc00d8a4f0ed21b540ba829f02da287a14fc9a914f227dc487871710b62dac89081608037000400180670ac200444fb8a7714f215dc50f801b13520d5401882778e360f8465440678be6000402f8067038b3cac0e0829f069d019e000805f0be60e240d380059a8615fc00240038be60004001817500be019c1604175800229dc00d85f3002229e43b182491a861c5c42d8b13006218041f08e9e803717cc0008f2b038a006c301400382ea1d8400081750eba26a4001896d0022158417681750be6350c2bf87b3038209da0bac001000625b44d48305072e350c3b1817500be0c6401c8960872f00044d4800312da0c14000819d0ec50c160088561000215dc182875f14ed0c160008d6d143d0bb650f8d6d14ed000e000800300be29dc4c58d0b00061d8413bc0010be63bec1038b23038e006c69542079a8615fc1b087b3045604dc1458342800717cc00080031a8615fc2bb817103821ecc3b140038002081c13b90231e56000c3b142a583820a7e03d860284ef081c0008a0b000209dc001c0031da909de0008a770c9629ca103c0010581004600880318002006e03d8ed48023000400889a90062055430181c11a8629e40cb8a77003618020cbc001059a411a0aac5f5069d00c602f898b05d629da008c2d10002004401881c300be262c53b82df05ea055410389c512da010c14f84710c021bc42f98396806339b415680430c050046168800104ee29dc02f83051622179c271801100620d3c0cb876684ef000413b81c313160bd405a896c84ef0b440008277054a1be4301807b1e0509de0008043016a18244b6847105e637ec4fb420785a200040aa88dd008637ec6738e6d0c05055616882a7055a0a040e189c505be262a00dc71505a2000414782ed05d63eac778896d1316055450f83f51a861394270857703820a243b186910036412416483cf1c75055638a800102aa3cac0e0902304e6081c50581e31e0d055626a8471000229e43b1858d04ee056c0aa83db071a411a204c135159110161c78f87089e41da200cb131af908f62fa823d0c050ff63e480f70aad0fce08f815701cd0fbe2bb81350b5e2d0a1f4c0b709d90f8e11b815700b50ae61448f54847b070402d809f207906761668ed2819f17d406741798572072a067c6030c0222c41f983d880bf067411e80cf00be0c3c160405f94f2033c11e805f07ea05e2099c12d07420482067c0cf14f2017c1a781330e0217dc77d835985161bf20edc4c703b50b1e1a785f70e0230ac26490011da5) (q (ReplayFast.packedGroup 6 0x1c0c380801301961bd41af883720a2006a030c34f01861c0c38080130dea1bcc378807b01ca350c12083fd089e016c03080c500f2027c04b903c80c31c0c380801301861bcc03d86f101ca350c12083fd089e350403081c681cb030c03d8d410dfe1bd4115823700363b4a061c6ff000a1c043c440af9da61c0c38080130de61bc4057844f17c606dc239808f1ca502be37f87030e021bd437986f120ee0e3c1c8812111de114466640638e0a270c37f807680c31bd4379823d0382025c2aa805b0176039a02eca630c7a2822012c577002500762fb80fc802f0c3400e80170a4a02d484d811a803b02d4094830d07ae0a9a00bc0e5002e0074005830d0eb21d5c38b88630ef60004079805d004a08c41af828307260cf403083db030a17645574061849a0962012c0010276373c00080f300c22d4c050821306be0092030ca0f0b22284202ec32900a30174118401d80020c3429880c31fb204a415481011bf60fc427684f10dee010c2338ce10671005e617801702c60da40804017985e007408880e5061a03e4076806318ee02b404a8421076e1c5c431877b10b22bac5558b0910b62c4c14780ff1f221c845588fad1d5e01842b4856d00a20d74069812f015e136c1ee81170f32064c40188170bb6005c31f84aa822f0a0c204847918e604840c28116825f02b404a87a70f561e643e38d4c81ff3eb45a982830d3103b60088a78803b30bc76981a1003a14dc00580ed1bf60c340a680b505060ab408d905102ee0d0a00ec5ab0b5e048407f801d14f21cb44ee835f071e08646434117871e321c12683da822303ec4e1410182523aea07fc721002103ee39289b5000222d2072c0e505be191c31d864d137226ec06c89be81db12dc2bc85f081cb002c4c4827b00161c944be40ad815a242a06cc5f30252092c1248e72815b02b4390890e815b000439288f480fb13dc5104079823e027c073405d92061ccc51f405980f2036418e85f70e021b0c30f82571026017437d805880f30364361831d0e9e0e1438082570ea617dc5bd80ad02e200043a880f30c3e0ffc4098079194a05345f4812b0ce22b740d780e50e4a01f2072c385145e04ec50483c909ed01e600080f30bee1b0c30f83ff01ca373c2fb86c30c3e0ffc00080791422283c4fc8591170101e62fb86c30c3e0ffc00080ed0b1e340c73883a702420624337828b06b20cb40498eed00f2135c41088730cb604041aa8e6680f301e41f5859113f903b627b8bed105601e441e8bf90e4a27f2072c0f3145e04ec50e819517d903663a886c30ea617dc5bd87010c3e0ffc31081cf04ae02b400080d912ba1c944b540d981ca1c9406c89e705b626d2072ca2f13ea04ec4e180d105b6330a06dc591193503663928dd5144206644da8cbf054102e65268a3f13ea270c4b581f1145d01662fb87010d86188430f80010dfa337c0068be90cd201642fe40ad8bee1c04361861f0ea20a8c1388e251ce20f0c47c83b10a4e084c79987270661025604a905902dd0296020805a812b1c944a2408985062d2c0f4806f04aa0f5203bc7210009017637e82a30832124446a81fc80970ee4076402781b21762008ccc71d4630bc008805d009607640138f2a80bf01ec1e0821706850176617857b025e0d8c62280fe804f0d840dd4011985e3a8c663800514ee1d8c01380108097113c6e981bb00b5009e00190c50c4e0764717828b089e0e4483b40118772296a002c005002214d4013805f14f202b461340278096017c0088a79004e29cc1a782c314b600146638c2f0aee13247d383ef0242095c755404b8022009c539834f0586296c3808eaa802300440d340318c02180c1fb81c10172016a008c011051a0012013c75b00090046002801114b6009c044834e804f017c0028577004e35041a740278382066a008c00521f613242bb852b0bf60d3c6d28fa71f961f240f98120800b017c0088005004e0dbc6d44027804e00141a78a7314ca00c452d82c3209d00c65328005070d009e14c805f004e0c740088da8804f293c02f8011015a0a4c01885a305321c041b58267004d00c6381801100be029438f40278022017c58889a8800b069c76a8c2f00be00443ae89f7149e001426484eb0142009c4ef8fcb089e02dc4b68191009626a4062803100b5012e02f80e5028e2712018c35b0626072c06d8030804f004400284c909d6009c05b896c804f00141dd89c50022132427580a100be1d744fb8a79149e0b6c01386f10e0628c421f87b916d631a44d480c511da087c6fc874b0fad009e4e2805f00221d744fb82db01f202840028a79149e2c444d48d7104c60d542ae816116d60d643fa861718810046527805f034e1354299852f114625b450580110e02012c4fb8027135201740728a79138a249c04a89df000a0d3c131826103aa163c0e78c9a80bb1d9c025c1a70eba14bc311804b0022069c1a785f700be1c04297851900ba180c0fb8d0e80bb01ec615404b8022069c3ae834f0bee1c0402f831914f229cc2978a0b0a6600e44b684d511461464586820f041a27140d781cf01a2086c01389a905aa0adc3f387eb16d61c9c3bd829713be03ec05080051ca609fc123402780220b1c0d3401180221d7402581a68023017c0d38533004e26a400880e50097299429790e6804f1d9c0d38a4f09aa228c2978a0b0a66) (ReplayFast.packedGroup 6 0x12402c803d1386006409d8a2f006e01d4898875312d61f744fa40378ac2051c0794019807a0164024875100022ffc29187530032131c1fa8d4f00ee13b41f4812f00ca0c7a00cc05900921d4c4fa874f14e2148c01e80190ea2004c03a911b04fa25ac1c58037134d01d63a78a711312006431b8a62807b01640248751149a0004041875312d627d43a7803d17fe0c1c6f182fd134e07fc0798a1d1722163c098403d80920164041801900ea14bc57f803d02c501d63a88a4d00920164041896b145e0064000813b0ea60e2c4fa801301e6287405f8b91107a269c410882b05fa0a0406e84f901420334870808a80b31d3c52c91290033012400c8013057a44c41a780010bee1b0c310861f08260ac412a81e680331d4c4fa874f14e201243a88a4d000200d4009896b0716016403a813b145e02ac49a852f1b16262401e812917160b444e186a511f60204418849f0f3e1dfc22380191b4e34541f883f501420ddc1a382791e3502ae3a880490e9e016403a8753071627d4538800101e6042c05c407583ca2ffc45e828480b31d4c3a8838b12d627d43a78a710092269c02c8075006e043c18b4075882a1d3c3a88ddb1cba08743a184c5007901664b58751000228bc02c80f3069e17dc36189a70ea2293400080350026188430f81cf07fe036c4e18289069e086c55f40598ea200043a9838b13ea1d3c5388049017204e4085803d03fe140a024c74f141229c4754804900b22622024ca090c9e29c201bc2e503da10843a88a4d000200d40798a1d172202ac726813b0b26165c024882517fe00dc3bf83070f06270c03a806681330fd45c186f707d101c637b84ea808f00d451e864712f900d601a807104ba011c51d408f8e4e28fa038c071147d011e3a780468113004c0914077898e146445b89090b1101c601a8a3500ee1d3c51d80710c5628da038c07700b301641a7404780ee28fa01ac03502e6279a01ac0130e2a308400287510e9e00d44cc804713fa3cc4038803d0112317c1fa810881133084002874f00e2004c01a8999008e27f4798803d0ea2022438e808f07c2055404c408f915e30840028a3f0ea228cc3a78a3b002600d44cc804713fa3cc44ae807112fa03cc507808905fa26d426b82ef04d206444128b130efe20ec68a818d030e01d42ee8357011d02661be8601088e026458086968133180422384430d163622044cc21000a1d4451980351332283c0798155069e022458980dd09ae014405083e1050618041538367110102261a7804713fa2ffc5108c21000a1d445198013006a2664798895d01e601c44be82ef0e9e28ec1348191147e22bc3fa883b1a2a06346d385dd17fa44bc1a3834d06ae0ddc047858f042601d47388089136901c600980351332011c4fe8c21000a1d3c1db8b11038605b421c81550c09011e61080050e9e28ec1db803513321084023864f12f9011e00981c3162205b401c81150252137a01acc21000a1d3c51d8751146628fc1db8013069e01442fa8171141e03cc08980cf03da0c748988059006a0fb44fe8a37008e28845cc8071021a3d5c14380990591033e6108005147e0edc3a88a3302e2283c089834f0bea0144147874f002605d44fe8083019e06c418b86c307a639820bac171069e17d4147842107f105c6028834f0026088a0b7c1a70a5e0fd40b184470bd222da0b6c1c30626082c107824f046a14b45e29006806b25f46178051067228fc1c983a7074a0e8c2fa89e7024226d4364816d147a1d4402c8dd5006a19a45878335133207ac038814882db30bc19c81210d9218cc3258a371caa27f20b5c633146d05963a686f10f7d058e1fa889082c3004c0a6c28303d5051e10d8d868287131c6c7414180de01ac4614133839a2bfc01c412f87ea11d423682031aa9046e3ad874f0099045e408826517520482070c70f01c1044610d83008207085c8044101826a377419f83f306e903fe09a80ff207a00041458ddd07220fbc3b2813501fe2d0c81e8001051637741c883ef074205f4264800501ce138c05b8721009903fe07f828b099206040bf902701fa1f2207fc06d0992150c0c0816a81fb04d419f8ddd089e0fcc02d40f9823e0852009c6ff002630ba076cd8314d5039618781a681bf0bfc51b40cb86a617e2056c06700350256056809505a50316056809510d9030e0568095036902be04a88ba813f02b404a8d44811f02b46794069815a025454b4067812a02b43cc4063815a02543bb4061812a1e5202fc0950f21009604a8770803702543c6401380261bfc75c80048027006c38087030026040c032801b0eb61c0438180250de63e9c00990fb02061bfc00286f50e5a084c1f7812104323a34030847300b608ec5cf805e80c31c0438180250de63e9c00983ef0242040c37a86f11d9e101404780c68037006c37f87670e021c1438186ff0026018400d8063000a037c39080f080c71c0c380801300c2032c37f806280371c0c380801300c2032c37f801b00c73fe4002401b80361c0c380801300c214bc04f834f00c61bfc00287050dea1bc43ae8c0321ee2acc2cd80691a8609cc03383410e5a084c6e9840920ae0ddc1c787fd02421fa4868887d1c7101a637f87010e06004c03080cb069e1d74057401b8e061c0400980610a5e027c37a80690035027e379857d16c1006e37f80611da6)))) (q (q (ReplayFast.packedGroup 6 0x41541ec408384be02060c0849b024101de10c821701de048422680a4801f11bc007403d806a28f436a8633007a193451b81e112f9011e1c7813e807b00d451e8a3b0c6628dc0df80bc80730144023808305a200d451e803d00ee28d40e18c8313ce0b7417989b512ba00e40ef4077808e00d451e807712ba0bcc04440778106011c01e8035147a02044da808b00ed02060418047007a0b4401a8a3d023a01de32289fc807b00d451e897d05ea0bc416f895d13ce00f44da404780ee02040238a34810300d451e807712fa0bc44f3808301020d7c4814081810600d451e807712fa0b7c4da828105ea257451982d1054e0e740508a0f01ba07d40404077806a020c51e8077146a02644da82dd0122279a04cc08300ee28d40e18035147a0b44140809113ce0bcc4ae8039114d0246641890280ef020c1688035147a17ec322862d017a27f451b808b136a0a0403b836d1c4e387c38781e31bce05f46b58f8b01d204841538ccf0cea0dc2045c035147a0b7417089e700162572041c999006a28f416b89b505d625f417389e7010628dc01188fe811300bc4f34083806a28f41738c2f0c660722040c035147a25f46f8895d00ea0bc417589e713321934328863b147627f406c8a3680ff034c057407b85ee1daa03bc035147a191c316897d04da28da03ac0350e2e28f2039c57305ce1c6c38b8461222a216a038c0350c7e28f200ec745003a1c1c04d8e55074e3b2200ec7070be61b0c00e861f074e08e2031c757185d017610d84e709d60fc405d805a80b317dc1ac402194ea270c010896a80ab17dc800404d92fa00044c54049804a1c94457402b90ca1dfc42c8aab070600ac1df403f8eaa30ba01ec1a105f60d7c1c68761045100e605a8e6c80630b7442d8b6b052a21943bf8859155604948458cbb00be021c6c0401f803e19aa00cc0870569004e3148270800f00640d38031007a146400c8013000e1d743ad804c8063004c003803d00321d7408d852b01e1004e00c8a79000e004c1a78fad18420eec07f826f1a860aec3da8217026e19ac096801f88a20482009c01f0026262200fc007007a00c43ae80550266007a009c01914f2004c4e180070656269c0188a59007a25ac3ad8a4d0eba27d419189dd050e0d3c61084c9055500de031881a80270abc009801f800e1d6c01e80190236146407840138eba001e018801900b2001c28c801306f2041c3bc81db15ea3e2c2f08070802700c429c4007803e1d7c02c803f000e007c00c80591d3217dc01e852b00261c7c18f816100e9001e00f852b145e016401e896b003229e4009835b06d61d7c4d389c306a227d43fe87e716d61cac6ad8d5309920d3c00380370091007e00c8a2f00b200f44b580311d5e01dc4c4807b0632017401c821b00fe270c068807500e6269c00f82d5039e330a039c01306be01cc800407f86320c940e6407b80321d9a03bca71006213f2032c5f71e95017600988da80b300c4895403d81120b2c01e403f803229e47d683a9069d00f6018898914b200f43188a62807b004c6cd83150a66006453c831b05a200f45388da113ba1cac51f80c1069e09843da800903cd00f6018801906a21b540dc8e990aea30bc01bc5f7002613241ac4031807a1d6c5388037141200c43278988806300fc01e80590be6006453c80310e5628fc394807b14d500fe01f801914f201740648c1e80bb17d400c801300ee132437e828b1d9500fe53580190e5229e201ec05d007e006453c801300ca03c401e8077099201d41438aed1d2d00f600c805d007e0194078896b1d5e29344fa80370026287429f8b8b134e2e4401e80f280cb004c03289c301520162032c01900ca262404481a680cb07b4157803f006e004c0328a630be605041d5406583da00dc129405d803230bc02e8a63003217cc3128eca80bb00dc3ae8d7e807f01943ae806500ba041401f82a312d6269c2f980130eb6293403f803d0a32046c0de8116807b27d400c8a79007a287203fc01900ca1d6c4fa803f12d6017408289a7149a01fc0408a1d01e62e42040c06500ba00fc15185f30a320ae408d403f80ca017401b8081003230bc3ae85f3020a00fc009875b099a038c84d811907f101760408989006e0172040c01300ca1d6c526801907da1d744b589f50102020c1838b3d143a0324079807f17fa2e4441e89a710420a6a041c019023614640648d5a81030064032875b0eba0fb408281d30236146419882cd1ab501de00c8d5a80cb00640d38019006e14640098065098e29e459e83d1079601dc37e828b00e901de37c8dbf1da23ecc19f407580323b2a032c0190ece019400980750bc2319c04881ea80eb2d8c28c80191f1636dc6174065803229e42fa8e96806f00640d380370a46131c471834e80b300640d34037803200dc0d340498692084a01bc3cd006d00f6166837f042500de00c8013007a00dc18188db034d00de01e8019002600dc89a8de302dd00de4fa803d010625ac00c8a79149a3abc1c580490a5e032450e80bf006e2e4441e89a7104205e426b872907c203b2024c0191d5e29344fa803d010625ac009871f1716378c4d381630192287401b8b90807b006453c8013007a14ec89882010aea1d6c3958a3f01d6030434a8098807b006401e875f0eba039201ec01901e2069c6d58c2e8033004c0008751149a) (ReplayFast.packedGroup 6 0x26d402c89e7005e2a2c42c8aeb19aa1b0c2fb8707120623e41d380330b1e324403e4025985e33543838903003201544cc401b99aa17dc6178707003226640a68902803330bc66a8903007200d451e802f146601644f388af06aa1c5c598885b10b206bc5b58aeb052a028400c856101e615ac2b8856f0436006c23c8073004a004c38389b500620ddc019858f0ed6013c02f87ab005623e45108d5d17b202c2015c5f7024203dc10c80091c5613bc58183b4804b00bc00c80f30ac201644f38355007200d451e871710b62dac14a80a1146e00d451e86390c5a27f40888a34803700d451e8c2f19aa01c466a8035147a00e402c89e70e2e21943bf885915d60d541478c2f1206009400d8061078a39041bb824300ce00ac0b489b509f20a1c0ee8a2111ae0194045812d047601041ba4061915e00bc51980190ade15c4012804f00be1eac00d856b00b2279c1aa8039006a28f438b885b16d60a54432877f10b22bac5558c2f1206062c0c88067016208fc0518d5d010e288415b82710131013e017801901e6086c2b0805913ce0d5401c8035147a28cc38b885b16d60a5405088650efe21645758b31185e240c0278225146a0644088895d028628840a980de803700bc51980190ade15c42b580f30ac201644f38355007200d451e871710b62dac14a80a110ca1dfc42c8aeb166222bc3d3801b044a06444ae80b1028635745104025805e28cc00c856f0ae200d451e803900b2279c38b88650efe21645558355166230bc48188af0b1e17540ee83c51c8208944da8c97070602b200cc035147a00e402c89e70e2e2164555885b167e0a3c6178cd512060f943388073011600644fe8091125e00942c781dd136a18e451b8e7102560ddc248889d039e101a012c073051e01644f38035147a00bc51980390e2e216c59f83e50ce2022c00c89fd011e0d54598822716d60a54431877b10b22bac5558c2f0e46240c39088af1a3e365404a864b018600940308221013307744da409180e601644f38035147a00bc51980390e2e216c59f83e5003227f41aa8b6b052a218c3bd885915d62c4c617872312061c8447c8a210122163c68f8d950bae13dc5bf81ef004902466178903074e335401a8a3d1ce218e451b408f806a28f401c802f14661c5c431877b185e240c23c84a10242175c47c8599144101ce01a8a3d185e3354038c6c30d6601c451b401980b2279c1aa8039006a28f40178a3316621c5c42d8b3f07ca089c3388b6b052a21943bf885915562c4c1478c2f120622bc045807306ee0e8c1d38e4101960ef465d89b5125e062c64b889d003211e40a2809f00ce3442039c28f00b2279c01a8a3d005e00e438b885b167e0f94338808b185e33540398a210e1209c4019407399aa240c02c89e7006a28f40178a3300721c5c42d8b3f07ca19c4210828f0116023c334866700ee0d54598822716d60a54431877b10b22bac55581af185e22bc89780910e0e1c2c6ef8a37136a04f411080990b32019c00d80730cfe283c6aa8a348133175c27b847b01290246019858f0ed6175c27b86d508ba2252047c05913ce0d5401c8035147a00bc5198b310e2e216c59f83e5044e2dac14a88630ef621645758c2f19aa1bc42fa8033146a163c1388e670cfe175c5108c7117d5022e6178cd5120601640378219074a2a44335839508a5018630584210b1e09c406f8a20804b00d451e802f146601644f382e70e2e216c5b5867116b628e41aa808f139e29044578a3700261c1c0958009136a112417480310056089c1bb838100c200940198069109e163c138876b0942288436a84030d5a121a02cca3f19aa28fc0458a3700b21c9c4e78c2f00c70e4c7384059947e33540458a3700c6308451f8035147a00e402c8a410b8e1c5c42c8aeb14421c1c2c786c3154e39aa031c035147a018c05e4059985e28fc393808b146e02443868a3f139e0cbc02c839a812300d4017808b146e28f42e4830b01ee1c1c3ab80bd092e022c7358a368117022c617405d8a620172045c08b02f501d61418aec80e318cc51d40658ede077410c8270802700d451e808f139e0a1c1d180130b1625f43ab8070802701942c787070026288401a8a3d147e00e438b885915d630b415780650b1e1c1c0098a21006a28f44f380751332024404789cf07460a1c167821b03c625f44f886471469024601a802f147e28f401c871710c61dec42c8aeb10b62cfc5898a33115e283c0798d7d17ce01cc27c8d3707ca029c89780d7044e1e9400d407593ce023c4e783a3050e00d451e802f0e0e01940098a3f00721c5c42c8aeb1442163c519807501e613e45b880cd12ea257203ac70700ea28e42fb82f880e3193451d403f8c5a28d2017ca3f185e00d451e803f00e228d4017864d0c66192c4be8a3713fa00747388cd2807f00fc51d408b806a18cc51e40758e4628fa032ca3f0e4e273c0ee86c3067100be01f802e807b08642fa87be805f00bc51d8a4105ee022c01e402f947600d451e816b006a28f401789e70122288404c808b0b1e01d403286f70de6324456d4065805e279c04c806500eb00d451e82dd05e20b9c4da897d1c4e2662032c035147a00bc4f380911442022c2c7807510b22aac3968729139e28e456d83ff00ca26d471681cf0b0d02462d9809081331d1c048cc211481022e3a18c2e8113)) (q (ReplayFast.packedGroup 6 0xa2c003811f06961c840014007800a000476980070e42004400a836511ba113c07c8f2b0ec900560008ed30016001c3908011072a007c145802104c6005400b812d024206040bf8100802f0054131811f00021c844d489f700360a2c07d801700b6055c07380cd02fe048410c834506ee009200bc0010e42006c10b823b0cd217d400b4021800e1c8401040118002004200fc001000e1c8400d801f00223eaa00fc001000e1c8400d800b1da615141af836511ba27dc22782f105e60b7407c804d12da27147958ac5209200aa003c00500023b4c1458a75000e27d400f82f305ce0b744b589a7138600a408f83c6803f0014000800714ea002c769828b003e23742278be301f2287408f85610abe00245a9817f0411007e00580011da60a2c011812d023e00a40738157018e120c19683a1003d00a60008ed3001604b4016812100120052011c9f5134e002c0008ed305160d444e18023000a29d40008ed30516047c0738027819a00965978652804700141ca8a7502ae0f8c063805b09060cb411986690bee17d48828ec514c6096c324400b800a0004769828b0016113c228865f0cc619541a283431d9e011c1d78083068e237409080ff07421e8c08f85590ac2039c05080210e42269c4118a1c80430004001c01b0006005e0258a5a80170afc00280011da60a2c005849b023e03e42b08f2b1a86020c1a2833f04320cdc787809701ce028401087210022287c65c89f716a602d4179896c8017085c6ee834304be08ec33686f70102157a004c0011da604dc00280011da60a2c2b08a750012015c0ad857b02b215fc3519057149a01e400b8121045e27d45a290491d5e2dc44b54009800a0004769828b0ac229d408f800713ea00242288b450abe28bc2c785ab149a2dc44b5800b01ce033482484f913861e5c16e8b6c801702dc0104009800a00040058ed314ea048410c82e300861ec400485f514f5002e00280011da60a2c01187b5026e001c0058121043242a412886ef0bd21d92011ced302b6053c351800b0241001e0008ed3004600940038016804b047c00a855d008e113c1459076802f001450e80cd023e00047698a75004a011c1c6839108a22d1400589c301ea157c5178a710b1e222c16b864b134e005c5044025800a0004769828b019a047c53a8aa3067e0d1483b89a7068e086423380530abe25ac2c78337209228bc4e182d71115008e0008ed30052001c0118024800f350c003857d0205008e2b08022804b047c00080271da5008e0008021800a287453a80a109b22c4c42d8ed316a6008c05a896b00420bcc4fa838d1545008e0028ed314ea269c1738d1d05ae27d418889c3004600940a54029800a047c0008ed314ea1574227828b01ce0d2c05083471ba623744fa89a705ce2c92013c28b01cd002e0028c2f14f23af453a86b5218a22cc53c8ebd185e431452c800b0bee00a4531400b800a29e475e8025138630bc53a8ed300de3a0408f84510abe125c036858f145e431452c8015217a2b140ad803120ae009c5ab80cd01ea222c16b89a70c8a002c5044031800a29d437a8d27005f18b45314027985e29e475e8015217a056408f80e6804b00147698c2f004e0aec012812114ea09b453190c5117100ae0028ed30de20a743b24029800a059a013c00504da298c1438a7500d60e8407f813521920cfc6ee858f0b5e05fc19b811f01fa0fcc51787c90f6a016c238846d004e2b6c27b82d1105a0b141938847039e199c34e8610804f001408f83ff206e10f422080e7022a1502012c219073e2142006c5f70432002400687fe800b00140128012800f1324023801508a215f46a1855f1ba6085c04183430df24342002c001000a1c8400340258e4a001a00dc00514ed00662cf8600802728fc00d86f1002628dc00c899919aa00d451e80250c7618b4018897c804b00bc01a80590ed5006e6178cd5006a00bc02c85a1004a004c51b8903003226641418c2f19aa00e401a8a3d005e28cc02c89e70036057c47c83a7144200cc38b858f18a21dac42c886316e2237436a8aab15d61dec4ae845716fe13dc2eb8029081626d42558221006d00960098a37120600644cc8cd5005e00d451e80f30436009200dc035005e01643b5801b141e086c015401b804e006c090402780b2279c0178a33007200d451e871710c61dec42d8b3f16262d4c481801913320a0c6178cd5115e08641d2803d02ca28d42c7868119fe02146ca8b711942017a00dc035147a00bc519805913ce00e438b885b1626135c431877b10b22bac59f8b530daa004c51b8c2f120611e400d8a21004e26d40ee858f0bae2dfc22c83dd17d61a04116402780b2279c0178a33007200d451e871710c61dec897885915561b540098a370032266466a82210c7625f401586f7004e00c60d28a34804f019c40b806900b2279c0178a33007200d451e871710c61dec42d8b3f16262b0c3408cff004e063c024402b802628dc00c899919aa240c01a8a3d004b01d401f401b807200d451e871710b22aac42d8b13003226646178cd5120617140ee8e1d136a0ddc15a82a3019a01d42898a3508222b0c4fe4013804a0a8c0158035147a30bc00989b500b2279c017801b141e2a2c42d8b1301e63354361870712060f4c090876b09ae0f842fb887913fa2b0c6c18a34805700d451e8c2f0026) (q (ReplayFast.packedGroup 5 0x1440018009001a0a2c00a80130e4a134c1388a2f05ee1e6c2c7800714b21994249859f08a603dc04b800f074e1cfc005885915d607441ff801714c600447b389c317b225ac31889890076110200bc01319220742005c005000230bc009872514ea001c52c80030c5a002c32288b310ee298c1688a090eae0db40a8401589a60d1433583a707590036002800100261c940038a59000629d4028800d0cd201dc3334011800a0b2416781e9053a07ec377876a8013001400080130e4a001c52c8a75001200362fb802e801300140008009185e004c3928a75000e2964738802e801300046178741000a0004001866700a219a410c8c2f074e0484226808900261c940ee89c314ea0e4c4fa82dd092211e419a837700ee11240038a5911960024517800b10b6216455582b3056a2b1c0e780cd01aa25ac20380b314c6039c11080c503ae01fc10d83df07ce0522005c00500261c9438b8a7480130a8c28980cd0f01001e00280030002004c3928a7500a230bc2fa86690cce086400489f5000e07744e182dd00161c2415188f90e9a01d40908377134e124401385128017001400080130e4a00244fa8a75185e014400381dd13860b7400185f50cd2199c03b8217145e002c1f0859f08ca01b41458089001a1d34738833f0de62304531815701ce033407a8639141201740a4871b0a8e222a006c001185e1d040028001000617d433380510cd2002400380130e4a002c196846501120a2c2cf849107c227d453a8c2f03ba270c16e807715da39ac10d809314c6052431d87170e36262442d856101e62c4c0ae8b0f033e3e02005c0031811002600380050002004c3928c2f00a229d4031809c800f000400185f50cce124c00c4003800a0004009872514ea000c342808d070a001c0708044800f000461780130e4a000c0468051000e018c3ac879b0e0e2204006800513861c1c53a82711cd628bc1ff849703a203dc3cb812710c62cdc38b82d7134d001e0008c2f00261c94001808d0d0a0e1402880050e0e29d4325864d001a28244c4801d000d000e002800100261c9453a800310ed001e002807b0e99000e002800100261c9452c8a75000600bc002800100261c9453a85f716f622ca001c0050002004c3928a7500a230bc4e180030e0e1d543ab85f70f3627d416e80071312314c4258d2707fe2cb40e7800100261c946178aab15d60acc0e88377145e395c7384007800a0004009872514b2191c53a40038002004c3928a59000a00040098725005e29d2000c0011da604dc0008ed30516002c003833f0686085c08f834b0022000c0044011823e06040be855f20da039a001c0011da6) (ReplayFast.packedGroup 1 0x1a780050002004c617872514ea000c36186b30295000e002800100261c940038a59000629d46178009025600ba004c001185e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z474 := (m.sepC 10 (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h81 h97 h122 h126 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3623,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,Z4106,Z989,Z989⟩,Z1748,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3897,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1246 121),(R u7 Z1976 7),Z2771⟩,⟨⟨(R Z551 u44 44),Z3969,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1407,Z2202,(R u121 Z3027 121)⟩,⟨⟨(R u71 Z732 71),Z4042,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1539,Z2366,Z3341⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨(R u6 Z1060 6),Z4123,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1799,(R Z2642 u116 116)⟩,⟨⟨Z421,Z3914,Z421,Z421⟩,Z1307,Z2016,Z2811⟩,⟨⟨Z579,Z3988,Z579,Z579⟩,Z1423,Z2256,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z784,Z4058,Z784,Z784⟩,Z1572,Z2392,Z3388⟩⟩,⟨⟨⟨Z190,Z3763,Z190,Z190⟩,⟨(R u7 Z1116 7),Z4139,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1848 u116 116),(R u52 Z2659 52)⟩,⟨⟨Z460,Z3930,Z460,Z460⟩,Z1365,Z2060,Z2841⟩,⟨⟨(R u6 Z648 6),Z4008,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1478 u125 125),Z2272,(R u128 Z3244 128)⟩,⟨⟨Z884,Z4074,Z884,Z884⟩,(R Z1611 u64 64),Z2422,Z3443⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3862,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1158,Z4155,Z1158,Z1158⟩,(R u6 Z1924 6),Z2739⟩,⟨⟨Z506,Z3948,Z506,Z506⟩,Z1385,Z2154,(R u52 Z2878 52)⟩,⟨⟨(R u7 Z691 7),Z4025,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1509,Z2329,(R u128 Z3310 128)⟩,⟨⟨Z931,Z4090,Z931,Z931⟩,Z1693,(R u128 Z2464 128),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1000 u116 116),(R Z4111 u126 126),(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1760,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3902,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1258 121),(R u71 Z1988 71),Z2783⟩,⟨⟨Z557,Z3974,Z557,Z557⟩,Z1411,Z2217,(R u121 Z3037 121)⟩,⟨⟨Z746,(R Z4046 u126 126),Z746,Z746⟩,Z1547,(R Z2379 u126 126),Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3718,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1086 70),Z4127,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1821 u44 44),Z2646⟩,⟨⟨Z434,Z3918,Z434,Z434⟩,(R Z1319 u122 122),Z2028,Z2823⟩,⟨⟨Z610,Z3994,Z610,Z610⟩,Z1428,Z2260,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z791,Z4062,Z791,Z791⟩,Z1578,Z2409,Z3413⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3799,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1129 7),Z4143,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,(R u52 Z2663 52)⟩,⟨⟨Z469,Z3934,Z469,Z469⟩,Z1371,(R u121 Z2096 121),Z2846⟩,⟨⟨(R u70 Z661 70),Z4013,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1482,Z2303,Z3254⟩,⟨⟨(R Z894 u81 81),Z4078,(R Z894 u81 81),(R Z894 u81 81)⟩,(R u128 Z1617 128),Z2429,Z3472⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3867,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1181,Z4159,Z1181,Z1181⟩,(R u70 Z1941 70),(R Z2748 u125 125)⟩,⟨⟨Z513,Z3954,Z513,Z513⟩,Z1389,Z2165,(R u128 Z2899 128)⟩,⟨⟨(R u7 Z703 7),Z4029,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1518,Z2340,(R u128 Z3315 128)⟩,⟨⟨(R Z947 u81 81),Z4094,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1704,(R u128 Z2475 128),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3653,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1004,Z4115,Z1004,Z1004⟩,Z1777,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u65 Z402 65),Z3906,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1286,(R u71 Z1997 71),Z2792⟩,⟨⟨Z562,Z3978,Z562,Z562⟩,Z1415,Z2221,(R u121 Z3041 121)⟩,⟨⟨Z758,Z4050,Z758,Z758⟩,Z1563,Z2383,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3724,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1095 70),Z4131,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1830,(R u52 Z2651 52)⟩,⟨⟨Z443,Z3922,Z443,Z443⟩,Z1339,Z2042,Z2833⟩,⟨⟨Z618,Z3999,Z618,Z618⟩,Z1460,Z2264,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z847,Z4066,Z847,Z847⟩,Z1583,Z2413,Z3424⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3825,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1144 71),Z4147,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1892,(R u52 Z2667 52)⟩,⟨⟨Z484,Z3938,Z484,Z484⟩,Z1375,(R u121 Z2109 121),Z2855⟩,⟨⟨(R u70 Z670 70),Z4017,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1492,Z2311,(R u128 Z3296 128)⟩,⟨⟨Z900,Z4082,Z900,Z900⟩,(R u128 Z1626 128),Z2435,Z3500⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3875,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1196,(R Z4163 u126 126),Z1196,Z1196⟩,(R u70 Z1949 70),Z2753⟩,⟨⟨Z522,Z3959,Z522,Z522⟩,Z1393,(R Z2169 u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z717 71),Z4033,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1531 u126 126),Z2345,Z3320⟩,⟨⟨(R u52 Z958 52),Z4098,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1730,Z2483,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3690,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1045,Z4119,Z1045,Z1045⟩,(R Z1794 u97 97),Z2638⟩,⟨⟨(R u65 Z409 65),Z3910,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1295 u58 58),(R u71 Z2003 71),(R Z2804 u126 126)⟩,⟨⟨Z575,Z3983,Z575,Z575⟩,Z1419,Z2252,(R u128 Z3085 128)⟩,⟨⟨Z771,Z4054,Z771,Z771⟩,Z1567,Z2387,Z3382⟩⟩,⟨⟨⟨Z164,Z3758,Z164,Z164⟩,⟨(R u70 Z1102 70),Z4135,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1840,(R u52 Z2655 52)⟩,⟨⟨Z453,Z3926,Z453,Z453⟩,(R Z1347 u59 59),Z2049,Z2837⟩,⟨⟨(R Z627 u69 69),Z4004,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1468,Z2268,Z3211⟩,⟨⟨Z860,Z4070,Z860,Z860⟩,Z1590,Z2418,Z3433⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3858,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1152 71),(R Z4151 u126 126),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1918 6),Z2732⟩,⟨⟨Z496,Z3943,Z496,Z496⟩,Z1380,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2863⟩,⟨⟨(R u70 Z677 70),Z4021,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1497,(R Z2325 u125 125),(R u128 Z3300 128)⟩,⟨⟨Z916,Z4086,Z916,Z916⟩,(R u128 Z1633 128),(R (R Z2458 u44 44) u64 64),Z3550⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3880,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1210,(R Z4167 u126 126),Z1210,Z1210⟩,Z1958,Z2764⟩,⟨⟨Z527,Z3964,Z527,Z527⟩,Z1403,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z726 71),Z4037,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1535,Z2357,Z3331⟩,⟨⟨Z979,Z4102,Z979,Z979⟩,(R Z1741 u97 97),(R (R Z2537 u81 81) u97 97),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z991,Z4107,Z991,Z991⟩,Z1751,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3898,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1249 121),(R u7 Z1977 7),Z2776⟩,⟨⟨(R Z552 u44 44),Z3970,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1408,Z2203,(R u121 Z3028 121)⟩,⟨⟨Z735,Z4043,Z735,Z735⟩,Z1540,Z2368,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3713,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1069 6),Z4124,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1800,(R Z2643 u116 116)⟩,⟨⟨Z424,Z3915,Z424,Z424⟩,Z1312,Z2019,Z2812⟩,⟨⟨(R Z602 u5 5),Z3990,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1424,Z2257,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z786,Z4059,Z786,Z786⟩,Z1573,Z2394,Z3390⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3764,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1118 7),Z4140,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1849 u116 116),(R u52 Z2660 52)⟩,⟨⟨Z463,Z3931,Z463,Z463⟩,Z1368,Z2061,Z2843⟩,⟨⟨(R u6 Z650 6),Z4010,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1479 u125 125),Z2274,(R u128 Z3245 128)⟩,⟨⟨Z886,(R Z4075 u126 126),Z886,Z886⟩,(R Z1612 u64 64),Z2424,Z3446⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3863,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1163,(R Z4156 u126 126),Z1163,Z1163⟩,(R u70 Z1935 70),Z2742⟩,⟨⟨Z507,Z3950,Z507,Z507⟩,Z1386,Z2156,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z694 7),Z4026,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1510,Z2330,(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨Z933,Z4091,Z933,Z933⟩,Z1695,(R u128 Z2469 128),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1001 u116 116),Z4112,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1763,Z2594⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3903,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 Z1261 121),(R u71 Z1991 71),Z2785⟩,⟨⟨Z559,(R Z3975 u126 126),Z559,Z559⟩,Z1412,Z2218,(R u121 Z3038 121)⟩,⟨⟨Z749,Z4047,Z749,Z749⟩,Z1552,(R Z2380 u126 126),Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3719,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1089 70),Z4128,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1826,(R u52 Z2648 52)⟩,⟨⟨Z437,Z3919,Z437,Z437⟩,(R Z1320 u122 122),Z2034,Z2824⟩,⟨⟨Z612,Z3996,Z612,Z612⟩,(R Z1449 u25 25),Z2261,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u1 Z795 1),Z4063,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1579,Z2410,Z3415⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3817,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1130 7),Z4144,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1880,(R u52 Z2664 52)⟩,⟨⟨Z472,(R Z3935 u126 126),Z472,Z472⟩,Z1372,(R u121 Z2100 121),Z2847⟩,⟨⟨(R u70 Z664 70),Z4014,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1483,Z2304,Z3257⟩,⟨⟨(R Z895 u81 81),Z4079,(R Z895 u81 81),(R Z895 u81 81)⟩,(R u128 Z1620 128),Z2430,Z3483⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3868,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1186,(R Z4160 u126 126),Z1186,Z1186⟩,(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨Z516,Z3956,Z516,Z516⟩,Z1390,(R Z2166 u122 122),(R u128 Z2900 128)⟩,⟨⟨(R u7 Z704 7),(R Z4030 u126 126),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1519,Z2341,(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨(R Z950 u81 81),Z4095,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1707,(R u128 Z2477 128),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3656,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1032,Z4116,Z1032,Z1032⟩,Z1778,Z2632⟩,⟨⟨(R u65 Z403 65),Z3907,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1999 71),(R Z2800 u126 126)⟩,⟨⟨Z564,Z3979,Z564,Z564⟩,Z1416,Z2222,Z3050⟩,⟨⟨Z760,Z4051,Z760,Z760⟩,Z1564,Z2384,Z3376⟩⟩,⟨⟨⟨Z141,Z3749,Z141,Z141⟩,⟨(R u70 Z1097 70),Z4132,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1832,(R u52 Z2652 52)⟩,⟨⟨Z448,Z3923,Z448,Z448⟩,(R (R Z1344 u25 25) u59 59),Z2043,Z2834⟩,⟨⟨Z619,Z4000,Z619,Z619⟩,Z1462,Z2265,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z850,Z4067,Z850,Z850⟩,Z1585,Z2414,Z3425⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3829,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1146 71),Z4148,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1900 u69 69) u97 97),(R u52 Z2673 52)⟩,⟨⟨Z490,Z3940,Z490,Z490⟩,Z1376,(R Z2112 u97 97),Z2857⟩,⟨⟨(R u70 Z673 70),Z4018,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1493,Z2313,(R u128 Z3297 128)⟩,⟨⟨Z903,Z4083,Z903,Z903⟩,Z1627,Z2437,Z3501⟩⟩,⟨⟨⟨Z315,Z3876,Z315,Z315⟩,⟨Z1200,Z4164,Z1200,Z1200⟩,(R u70 Z1950 70),Z2754⟩,⟨⟨Z524,Z3960,Z524,Z524⟩,Z1394,Z2170,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z720 71),Z4034,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1532 u126 126),Z2346,Z3321⟩,⟨⟨(R u52 Z967 52),Z4099,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1731,(R u121 Z2516 121),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3696,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4120,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R Z1795 u97 97),Z2639⟩,⟨⟨(R u65 Z411 65),Z3911,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1297,(R u71 Z2004 71),(R Z2805 u126 126)⟩,⟨⟨Z576,Z3984,Z576,Z576⟩,Z1420,Z2253,Z3088⟩,⟨⟨Z772,Z4055,Z772,Z772⟩,Z1569,Z2388,Z3384⟩⟩,⟨⟨⟨Z187,Z3759,Z187,Z187⟩,⟨(R u70 Z1103 70),Z4136,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1843,(R u52 Z2656 52)⟩,⟨⟨Z454,Z3927,Z454,Z454⟩,Z1350,Z2051,Z2838⟩,⟨⟨(R Z628 u69 69),Z4005,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1471,Z2269,(R u61 Z3227 61)⟩,⟨⟨Z863,Z4071,Z863,Z863⟩,Z1601,Z2419,Z3434⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3859,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1153 71),Z4152,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1920 6),Z2733⟩,⟨⟨Z501,Z3944,Z501,Z501⟩,Z1381,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u52 Z2871 52)⟩,⟨⟨(R u70 Z679 70),Z4022,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1499,(R Z2326 u125 125),(R u128 Z3307 128)⟩,⟨⟨Z919,Z4087,Z919,Z919⟩,Z1634,(R (R Z2460 u44 44) u64 64),Z3563⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3881,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1212,(R u7 Z1965 7),Z2767⟩,⟨⟨Z528,Z3966,Z528,Z528⟩,Z1404,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z727 71),Z4038,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1536,Z2359,Z3333⟩,⟨⟨Z982,Z4103,Z982,Z982⟩,(R Z1742 u97 97),Z2541,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z998,Z4108,Z998,Z998⟩,Z1754,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z368,Z3900,Z368,Z368⟩,(R u121 Z1252 121),(R u7 Z1978 7),Z2780⟩,⟨⟨(R Z553 u44 44),Z3971,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1409,Z2211,(R u121 Z3029 121)⟩,⟨⟨Z739,Z4044,Z739,Z739⟩,Z1541,(R Z2376 u126 126),Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3715,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1074 6),Z4125,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u52 Z1811 52),(R Z2644 u116 116)⟩,⟨⟨Z431,Z3916,Z431,Z431⟩,(R Z1317 u122 122),Z2022,Z2813⟩,⟨⟨(R Z604 u5 5),Z3992,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1426,Z2258,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z789,Z4060,Z789,Z789⟩,Z1575,Z2401,Z3410⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3787,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1120 7),Z4141,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1850 u116 116),(R u52 Z2661 52)⟩,⟨⟨Z466,Z3932,Z466,Z466⟩,Z1369,Z2063,Z2844⟩,⟨⟨(R u6 Z651 6),(R Z4011 u126 126),(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1480 u125 125),Z2276,(R u128 Z3246 128)⟩,⟨⟨Z889,Z4076,Z889,Z889⟩,(R Z1613 u64 64),Z2425,Z3470⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3864,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1172,Z4157,Z1172,Z1172⟩,(R u70 Z1938 70),Z2745⟩,⟨⟨Z510,Z3951,Z510,Z510⟩,Z1387,Z2161,(R u128 Z2893 128)⟩,⟨⟨(R u7 Z695 7),Z4027,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,Z2332,(R u128 (R Z3313 u126 126) 128)⟩,⟨⟨Z942,Z4092,Z942,Z942⟩,Z1698,(R u128 Z2471 128),Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3645,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z1002 u116 116),Z4113,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1769,(R u52 Z2604 52)⟩,⟨⟨(R u65 Z396 65),Z3904,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1263 u81 81),(R u71 Z1993 71),Z2786⟩,⟨⟨Z560,(R Z3976 u126 126),Z560,Z560⟩,Z1413,Z2219,(R u121 Z3039 121)⟩,⟨⟨Z751,Z4048,Z751,Z751⟩,Z1561,(R Z2381 u126 126),Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3721,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1091 70),Z4129,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1827,(R u52 Z2649 52)⟩,⟨⟨Z440,Z3920,Z440,Z440⟩,(R Z1321 u122 122),Z2038,Z2828⟩,⟨⟨Z613,Z3997,Z613,Z613⟩,Z1456,Z2262,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4064,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1581,Z2411,Z3417⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3823,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1139 71),(R Z4145 u126 126),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1881,(R u52 Z2665 52)⟩,⟨⟨Z474,(R Z3936 u126 126),Z474,Z474⟩,Z1373,(R u121 Z2102 121),Z2849⟩,⟨⟨(R u70 Z667 70),Z4015,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1485,Z2306,(R Z3263 u125 125)⟩,⟨⟨(R Z896 u81 81),Z4080,(R Z896 u81 81),(R Z896 u81 81)⟩,(R u128 Z1622 128),Z2431,Z3491⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3873,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1193,Z4161,Z1193,Z1193⟩,(R u70 Z1946 70),(R Z2751 u125 125)⟩,⟨⟨Z519,Z3957,Z519,Z519⟩,Z1391,(R Z2167 u122 122),(R u128 Z2905 128)⟩,⟨⟨(R u7 Z706 7),Z4031,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1529 u126 126),Z2342,Z3317⟩,⟨⟨Z951,Z4096,Z951,Z951⟩,Z1710,(R u128 Z2478 128),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3683,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1034,Z4117,Z1034,Z1034⟩,Z1780,Z2633⟩,⟨⟨(R u65 Z405 65),Z3908,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z2000 71),(R Z2801 u126 126)⟩,⟨⟨Z568,Z3980,Z568,Z568⟩,Z1417,Z2250,Z3052⟩,⟨⟨Z761,Z4052,Z761,Z761⟩,Z1565,Z2385,Z3378⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨(R u70 Z1099 70),Z4133,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1834,(R u52 Z2653 52)⟩,⟨⟨Z450,Z3924,Z450,Z450⟩,(R (R Z1345 u25 25) u59 59),Z2045,Z2835⟩,⟨⟨Z622,Z4002,Z622,Z622⟩,Z1465,Z2266,(R u61 Z3129 61)⟩,⟨⟨Z854,Z4068,Z854,Z854⟩,Z1586,Z2415,Z3427⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3830,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1148 71),Z4149,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1901 u69 69) u97 97),Z2729⟩,⟨⟨Z493,Z3941,Z493,Z493⟩,Z1378,Z2117,Z2859⟩,⟨⟨(R u70 Z674 70),Z4019,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1494,Z2317,(R u128 Z3298 128)⟩,⟨⟨Z907,Z4084,Z907,Z907⟩,(R u128 Z1628 128),Z2439,Z3509⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3878,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1202,(R Z4165 u126 126),Z1202,Z1202⟩,(R u70 Z1951 70),Z2755⟩,⟨⟨Z525,Z3961,Z525,Z525⟩,Z1395,Z2188,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z721 71),Z4035,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1533 u126 126),Z2353,Z3327⟩,⟨⟨Z972,(R Z4100 u126 126),Z972,Z972⟩,Z1733,(R u121 Z2519 121),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3707,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1053 u69 69) u81 81),(R Z4121 u126 126),(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R Z1796 u97 97),Z2640⟩,⟨⟨(R u65 Z412 65),Z3912,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1298,Z2005,Z2806⟩,⟨⟨Z577,Z3986,Z577,Z577⟩,Z1421,Z2254,(R u128 Z3097 128)⟩,⟨⟨Z777,Z4056,Z777,Z777⟩,Z1570,Z2389,Z3385⟩⟩,⟨⟨⟨Z188,Z3760,Z188,Z188⟩,⟨Z1105,Z4137,Z1105,Z1105⟩,(R Z1846 u116 116),(R u52 Z2657 52)⟩,⟨⟨Z457,Z3928,Z457,Z457⟩,Z1353,Z2054,Z2839⟩,⟨⟨Z633,Z4006,Z633,Z633⟩,(R Z1476 u125 125),Z2270,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z868,Z4072,Z868,Z868⟩,(R Z1609 u64 64),Z2420,Z3437⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3860,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1155 71),Z4153,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1921 6),Z2736⟩,⟨⟨Z503,Z3946,Z503,Z503⟩,Z1382,(R (R Z2143 u44 44) u58 58),(R u52 Z2872 52)⟩,⟨⟨Z682,Z4023,Z682,Z682⟩,Z1500,(R Z2327 u125 125),(R u128 Z3308 128)⟩,⟨⟨Z921,(R Z4088 u126 126),Z921,Z921⟩,(R u1 Z1644 1),(R (R Z2461 u44 44) u64 64),Z3564⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3883,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1213,(R u7 Z1967 7),Z2768⟩,⟨⟨Z533,Z3967,Z533,Z533⟩,Z1405,(R (R Z2195 u44 44) u59 59),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4039,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1537,Z2360,Z3337⟩,⟨⟨Z983,Z4104,Z983,Z983⟩,(R Z1744 u97 97),Z2573,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3635,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z999 u116 116),Z4109,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1757,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z370 1),Z3901,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1255 121),Z1979,Z2782⟩,⟨⟨Z556,Z3972,Z556,Z556⟩,Z1410,Z2214,(R u121 Z3036 121)⟩,⟨⟨Z745,Z4045,Z745,Z745⟩,Z1543,(R Z2378 u126 126),Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1076 6),Z4126,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u52 Z1818 52),(R Z2645 u116 116)⟩,⟨⟨Z433,Z3917,Z433,Z433⟩,(R Z1318 u122 122),Z2025,Z2817⟩,⟨⟨Z609,Z3993,Z609,Z609⟩,Z1427,Z2259,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z790,(R Z4061 u126 126),Z790,Z790⟩,Z1576,Z2406,Z3412⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3789,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1127 7),Z4142,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1851 u116 116),(R u52 Z2662 52)⟩,⟨⟨Z468,Z3933,Z468,Z468⟩,Z1370,(R u121 Z2093 121),Z2845⟩,⟨⟨(R u6 Z653 6),(R Z4012 u126 126),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1481,(R u61 Z2279 61),(R u128 Z3247 128)⟩,⟨⟨(R Z892 u81 81),Z4077,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1615,Z2427,Z3471⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3866,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1178,Z4158,Z1178,Z1178⟩,(R u70 Z1940 70),(R Z2747 u125 125)⟩,⟨⟨Z512,Z3952,Z512,Z512⟩,Z1388,(R Z2164 u122 122),(R u128 Z2894 128)⟩,⟨⟨(R u7 Z697 7),Z4028,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,Z2335,(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨(R Z945 u81 81),Z4093,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1701,(R u128 Z2473 128),Z3574⟩⟩⟩,⟨⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨(R Z1003 u116 116),Z4114,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1772,Z2613⟩,⟨⟨(R u65 Z399 65),Z3905,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,(R u71 Z1994 71),Z2791⟩,⟨⟨Z561,Z3977,Z561,Z561⟩,Z1414,Z2220,(R u121 Z3040 121)⟩,⟨⟨Z755,Z4049,Z755,Z755⟩,Z1562,Z2382,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1093 70),(R Z4130 u126 126),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1829,(R u52 Z2650 52)⟩,⟨⟨Z442,Z3921,Z442,Z442⟩,Z1322,Z2040,Z2830⟩,⟨⟨Z616,Z3998,Z616,Z616⟩,Z1459,Z2263,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z845,Z4065,Z845,Z845⟩,Z1582,Z2412,Z3422⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3824,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1142 71),Z4146,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1886,(R u52 Z2666 52)⟩,⟨⟨Z481,Z3937,Z481,Z481⟩,Z1374,(R u121 Z2106 121),Z2850⟩,⟨⟨(R u70 Z668 70),Z4016,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1488,Z2309,(R u128 Z3295 128)⟩,⟨⟨Z898,Z4081,Z898,Z898⟩,(R u128 Z1623 128),Z2433,Z3498⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3874,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1194,Z4162,Z1194,Z1194⟩,(R u70 Z1947 70),(R Z2752 u125 125)⟩,⟨⟨Z521,Z3958,Z521,Z521⟩,Z1392,(R Z2168 u122 122),(R Z2908 u116 116)⟩,⟨⟨(R u71 Z714 71),Z4032,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1530 u126 126),Z2343,Z3319⟩,⟨⟨(R u52 Z955 52),Z4097,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1716,(R u128 Z2481 128),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3689,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1039,Z4118,Z1039,Z1039⟩,Z1789,Z2636⟩,⟨⟨(R u65 Z408 65),Z3909,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z2002 71),(R Z2803 u126 126)⟩,⟨⟨Z574,Z3982,Z574,Z574⟩,Z1418,Z2251,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z769,Z4053,Z769,Z769⟩,Z1566,Z2386,Z3380⟩⟩,⟨⟨⟨Z162,Z3757,Z162,Z162⟩,⟨(R u70 Z1100 70),Z4134,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1836,(R u52 Z2654 52)⟩,⟨⟨Z451,Z3925,Z451,Z451⟩,(R (R Z1346 u25 25) u59 59),Z2048,Z2836⟩,⟨⟨Z625,Z4003,Z625,Z625⟩,Z1466,Z2267,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z856,Z4069,Z856,Z856⟩,Z1587,Z2416,Z3432⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3854,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1150 71),Z4150,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,Z2730⟩,⟨⟨Z495,Z3942,Z495,Z495⟩,Z1379,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u52 Z2860 52)⟩,⟨⟨(R u70 Z676 70),Z4020,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1496,(R Z2323 u125 125),(R u128 Z3299 128)⟩,⟨⟨Z913,Z4085,Z913,Z913⟩,(R u128 Z1629 128),(R (R Z2456 u44 44) u64 64),Z3545⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3879,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1207,Z4166,Z1207,Z1207⟩,Z1952,Z2758⟩,⟨⟨Z526,Z3962,Z526,Z526⟩,Z1402,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z723 71),Z4036,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2356,Z3328⟩,⟨⟨Z978,Z4101,Z978,Z978⟩,Z1736,(R u121 Z2525 121),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3708,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1056 u69 69) u81 81),Z4122,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,(R Z1798 u97 97),(R Z2641 u116 116)⟩,⟨⟨Z417,Z3913,Z417,Z417⟩,Z1300,Z2011,Z2807⟩,⟨⟨Z578,Z3987,Z578,Z578⟩,Z1422,Z2255,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z778,Z4057,Z778,Z778⟩,Z1571,Z2390,Z3386⟩⟩,⟨⟨⟨Z189,Z3762,Z189,Z189⟩,⟨Z1110,(R Z4138 u126 126),Z1110,Z1110⟩,Z1847,(R u52 Z2658 52)⟩,⟨⟨Z459,Z3929,Z459,Z459⟩,Z1355,Z2059,Z2840⟩,⟨⟨(R u6 Z644 6),Z4007,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1477 u125 125),Z2271,(R u128 Z3243 128)⟩,⟨⟨Z882,Z4073,Z882,Z882⟩,(R Z1610 u64 64),Z2421,Z3439⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3861,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1156 71),Z4154,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1923 6),Z2738⟩,⟨⟨Z504,Z3947,Z504,Z504⟩,Z1384,Z2145,Z2875⟩,⟨⟨Z686,Z4024,Z686,Z686⟩,Z1508,(R Z2328 u125 125),(R u128 Z3309 128)⟩,⟨⟨Z929,Z4089,Z929,Z929⟩,(R (R Z1661 u41 41) u49 49),Z2462,Z3566⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3896,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1214,(R u7 Z1968 7),Z2770⟩,⟨⟨(R Z550 u44 44),Z3968,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1406,Z2201,(R u121 Z3026 121)⟩,⟨⟨(R u71 Z730 71),Z4041,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1538,Z2362,Z3339⟩,⟨⟨Z985,Z4105,Z985,Z985⟩,Z1746,Z2586,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
