import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1925227) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 3391829) (lf 6912598055) (lf 6912598055)) (lf 12819243169) (lf 9076798002144061472918)) (node (node (lf 86321931657363) (lf 17114783975) (lf 86321931657363) (lf 86321931657363)) (node (lf 3020251173) (lf 3375485) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 68725987057741)) (node (node (lf 50031738740763) (lf 1148553160883421374) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661720085) (lf 138550948364346) (lf 33538661720085) (lf 33538661720085)) (lf 129206375243971) (lf 8265145767599913156766)) (node (node (lf 1297054836638056472) (lf 3391779) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 103916399648939) (lf 2080894) (lf 103916399648939) (lf 103916399648939)) (lf 5704933395) (lf 13134550210374361710628))) (node (node (node (lf 13423149193) (lf 8389484645) (lf 13423149193) (lf 13423149193)) (node (lf 89464347826477860678582280) (lf 3195229) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1153025970829394080) (lf 119311307448473)) (node (node (lf 47830433718291) (lf 136904835801273) (lf 47830433718291) (lf 47830433718291)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (lf 118211393151171) (lf 139103322218709)) (node (node (lf 981886983818403986) (lf 3227907) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825623063) (lf 125358553464916) (lf 3825623063) (lf 3825623063)) (lf 6241755205) (lf 141302345490649)) (node (node (lf 2886000675) (lf 3309873) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 8043744303020015894674) (lf 13208364209916567371846))) (node (node (node (lf 1204243) (lf 69826438291503) (lf 1204243) (lf 1204243)) (node (lf 128105521225897) (lf 3539301) (lf 128105521225897) (lf 128105521225897)) (lf 14161600707) (lf 104576584825608357357961242)) (node (node (lf 18143619768341) (lf 2072701) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 119858042454056) (lf 16040452267) (lf 16040452267)) (lf 12101532530700077006856) (lf 53332690034719)) (node (node (lf 10805813397) (lf 3260685) (lf 10805813397) (lf 10805813397)) (node (lf 3825541145) (lf 123159932829786) (lf 3825541145) (lf 3825541145)) (lf 6375989323) (lf 9445746397716005191840)) (node (node (lf 55528088969251) (lf 3506491) (lf 55528088969251) (lf 55528088969251)) (lf 12685058221) (lf 990910679573217476) (lf 9076870068535266394310))) (node (node (node (lf 12013723795) (lf 1007699) (lf 12013723795) (lf 12013723795)) (node (lf 10994736881380318609451) (lf 3359091) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11953940565911115702338) (lf 999920078253801626)) (node (node (lf 119307280507017) (lf 1720444884026638398) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557187603) (lf 126455917625396) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443769540) (lf 123710025195727)) (node (node (lf 6375596055) (lf 3227927) (lf 6375596055) (lf 6375596055)) (node (lf 136901614182553) (lf 128658162139236) (lf 136901614182553) (lf 136901614182553)) (lf 1712209) (lf 15772459235)) (node (node (lf 125905692598437) (lf 3342663) (lf 125905692598437) (lf 125905692598437)) (lf 11732696719070832476190) (lf 119311441748167) (lf 66527500509225)))) (node (node (node (node (lf 1335443) (lf 7181459499) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 3539285) (lf 127005338443943) (lf 127005338443943)) (lf 12685090977) (lf 136903762043093)) (node (node (lf 117108525670547) (lf 2039929) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094042157) (lf 3506557) (lf 4094042157) (lf 4094042157)) (lf 56630151028807) (lf 105180088500219139439820828)) (node (node (lf 102815008792731) (lf 141304358969569) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 119860189937736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314800843) (lf 9371950412022486253726)) (node (node (lf 10805829785) (lf 3227941) (lf 10805829785) (lf 10805829785)) (lf 105015911276699) (lf 6107586627) (lf 128108474179749))) (node (node (node (lf 147339658756124) (lf 8389484589) (lf 147339658756124) (lf 147339658756124)) (node (lf 92919941079177) (lf 3342687) (lf 92919941079177) (lf 92919941079177)) (lf 4765294659) (lf 136904298930329)) (node (node (lf 5838659603) (lf 1121531562716496056) (lf 5838659603) (lf 5838659603)) (node (lf 3154468903) (lf 125354526933016) (lf 3154468903) (lf 3154468903)) (lf 963883583378350274) (lf 139103053717709)) (node (node (lf 1946378261) (lf 3416479) (lf 1946378261) (lf 1946378261)) (node (lf 4228276247) (lf 136353669906516) (lf 4228276247) (lf 4228276247)) (lf 13758980293) (lf 141302345490593)) (node (node (lf 87650737709102135901454371) (lf 3473717) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810909) (lf 51132995510293) (lf 13208364209916567142438))) (node (node (node (lf 5570207763) (lf 131407411994831) (lf 5570207763) (lf 5570207763)) (node (lf 8560081976655523119240) (lf 3457383) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8338874188302428700867) (lf 122610379350227)) (node (node (lf 18143619751945) (lf 141304224522429) (lf 18143619751945) (lf 18143619751945)) (node (lf 8781505959783715651750) (lf 128654135607336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013063) (lf 69825498701903)) (node (node (lf 14832345237) (lf 3211535) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119913) (lf 1785946) (lf 66524279119913) (lf 66524279119913)) (lf 7449862223) (lf 1859683)) (node (node (lf 55528894308389) (lf 3309885) (lf 55528894308389) (lf 55528894308389)) (lf 16980091037) (lf 990909030104334484) (lf 9076870068535266164902))) (node (node (node (lf 7748434236364146507923) (lf 679987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129204227498147) (lf 3506547) (lf 129204227498147) (lf 129204227498147)) (lf 117111747289283) (lf 53332555817045)) (node (node (lf 119307817394325) (lf 141304358953151) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840803) (lf 138550545711156) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769480) (lf 140202833862871)) (node (node (lf 12819112095) (lf 3490073) (lf 12819112095) (lf 12819112095)) (node (lf 67624193466427) (lf 139653278580836) (lf 67624193466427) (lf 67624193466427)) (lf 1513262256791076940) (lf 15504007363)) (node (node (lf 1026915284316102818) (lf 3457353) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 17114325167) (lf 119311441649815) (lf 136904835915977)))) (node (node (node (node (lf 1122313) (lf 131407411962027) (lf 1122313) (lf 1122313)) (node (lf 126455515512999) (lf 3473751) (lf 126455515512999) (lf 126455515512999)) (lf 17248526497) (lf 123709622509721)) (node (node (lf 117110136316053) (lf 206716307046456) (lf 117110136316053) (lf 117110136316053)) (node (lf 499757) (lf 3408255) (lf 499757) (lf 499757)) (lf 12027664488512367419458) (lf 139103322218715)) (node (node (lf 120409073885339) (lf 17249050873) (lf 120409073885339) (lf 120409073885339)) (node (lf 99517816152213) (lf 128656283091016) (lf 99517816152213) (lf 99517816152213)) (lf 1053962173398221003) (lf 1585320401457348688)) (node (node (lf 123705863938201) (lf 3408169) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844221098) (lf 14698586323) (lf 1044961022799544484))) (node (node (node (lf 13691617436) (lf 1639378440795291692) (lf 13691617436) (lf 13691617436)) (node (lf 101716168335497) (lf 3490145) (lf 101716168335497) (lf 101716168335497)) (lf 5033746499) (lf 9150562459341049888920)) (node (node (lf 118207768879251) (lf 8389615707) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468967) (lf 136349643374616) (lf 7449468967) (lf 7449468967)) (lf 1035945575865442498) (lf 9298167940976811344028)) (node (node (lf 4093911069) (lf 3547567) (lf 4093911069) (lf 4093911069)) (node (lf 1396149973103820822) (lf 123159664394326) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 14832738501) (lf 141302345474257)) (node (node (lf 15235063971) (lf 3408183) (lf 15235063971) (lf 15235063971)) (lf 12685107373) (lf 12544200348022960848916) (lf 135805726957799))) (node (node (node (lf 3422773267) (lf 140203773452495) (lf 3422773267) (lf 3422773267)) (node (lf 1400875) (lf 3178861) (lf 1400875) (lf 1400875)) (lf 46734412128323) (lf 121510733439131)) (node (node (lf 10330428900450345582600) (lf 140754468700348) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11879702701) (lf 139649252048936) (lf 11879702701) (lf 11879702701)) (lf 128106595147913) (lf 52232909938719)) (node (node (lf 2214846491) (lf 3326223) (lf 2214846491) (lf 2214846491)) (node (lf 12416622745) (lf 125359358771296) (lf 12416622745) (lf 12416622745)) (lf 16040730831) (lf 6778806307)) (node (node (lf 10773348927599370608674) (lf 3547567) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 1564735) (lf 47834326425623) (lf 57731273498697))) (node (node (node (lf 46732801122323) (lf 2023603) (lf 46732801122323) (lf 46732801122323)) (node (lf 129205167055019) (lf 3408249) (lf 129205167055019) (lf 129205167055019)) (lf 125907840344261) (lf 51133398294605)) (node (node (lf 6789122479188201341064) (lf 140204310388959) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170899) (lf 117660227125306) (lf 12148170899) (lf 12148170899)) (lf 58829979623499) (lf 122610245099727)) (node (node (lf 14966579355) (lf 3244315) (lf 14966579355) (lf 14966579355)) (node (lf 94905178124558541550665770) (lf 138553901154406) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 114912791199944) (lf 8634112179769926238370)) (node (node (lf 1368103) (lf 3244363) (lf 1368103) (lf 1368103)) (lf 1144019321196232862) (lf 135804653068487) (lf 136904835899561)))) (node (node (node (node (lf 145140367032329) (lf 130857656139946) (lf 145140367032329) (lf 145140367032329)) (node (lf 57727112241189) (lf 3391835) (lf 57727112241189) (lf 57727112241189)) (lf 17248428193) (lf 123709622493385)) (node (node (lf 954862087519248530) (lf 136905775456441) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879686309) (lf 92369177608216) (lf 11879686309) (lf 11879686309)) (lf 127007083520195) (lf 121510733455517)) (node (node (lf 120409073868947) (lf 3162371) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571348) (lf 139651399532616) (lf 846777897163571348) (lf 846777897163571348)) (lf 630859) (lf 1585320401323032608)) (node (node (lf 1335331) (lf 3162411) (lf 1335331) (lf 1335331)) (lf 855786745484361882) (lf 14430134467) (lf 61029942616103))) (node (node (node (lf 1433759) (lf 61030076833839) (lf 1433759) (lf 1433759)) (node (lf 128104984289445) (lf 3375461) (lf 128104984289445) (lf 128104984289445)) (lf 13624713411) (lf 52233044189211)) (node (node (lf 117657945956498) (lf 8523833403) (lf 117657945956498) (lf 117657945956498)) (node (lf 12819243183) (lf 102265856147496) (lf 12819243183) (lf 12819243183)) (lf 57729259970569) (lf 1826911)) (node (node (lf 10805813403) (lf 3227913) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 1753174) (lf 1515577) (lf 1515577)) (lf 5436465223) (lf 123709622460577)) (node (node (lf 15235113123) (lf 3522871) (lf 15235113123) (lf 15235113123)) (lf 103916399665309) (lf 121510599237829) (lf 128108608413863))) (node (node (node (lf 10403094675) (lf 1076488969238724782) (lf 10403094675) (lf 10403094675)) (node (lf 58827831894059) (lf 3285391) (lf 58827831894059) (lf 58827831894059)) (lf 55531042054213) (lf 122610245001371)) (node (node (lf 119307280507029) (lf 69826438225983) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466419) (lf 117659824472116) (lf 1466419) (lf 1466419)) (lf 119310502109321) (lf 69825364418591)) (node (node (lf 2080595991) (lf 3227925) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280857) (lf 136354475212896) (lf 136901614280857) (lf 136901614280857)) (lf 14966972615) (lf 7181459523)) (node (node (lf 99517413499043) (lf 3342661) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 1540278906820018198) (lf 57731273269289))) (node (node (node (lf 46732801187861) (lf 135255098540210) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944579064430763) (lf 3506553) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1026932878649893058) (lf 68725718605853)) (node (node (lf 7969822190145161576584) (lf 1153061708850118878) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482805) (lf 126456320278586) (lf 1482805) (lf 1482805)) (lf 113813212455107) (lf 140202699612319)) (node (node (lf 8191210140627843104918) (lf 3244321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124557991190806554) (lf 138554169589866) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1728595) (lf 6778806341)) (node (node (lf 56628003282983) (lf 3211601) (lf 56628003282983) (lf 56628003282983)) (lf 17248542909) (lf 9076798002144061571270) (lf 1117020816129425576))))) (node (node (node (node (node (lf 548883) (lf 7449960547) (lf 548883) (lf 548883)) (node (lf 10847144907794660253730) (lf 3424597) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 17248542897) (lf 9076798001593970114710)) (node (node (lf 99516071190675) (lf 17114783959) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009387) (lf 3391869) (lf 4094009387) (lf 4094009387)) (lf 47833655337027) (lf 68725987057693)) (node (node (lf 50031738707987) (lf 141304359002361) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782372) (lf 139650460008506) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314784459) (lf 9371954918371161194654)) (node (node (lf 1297089471455674396) (lf 3522851) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 103916399648923) (lf 138555109113976) (lf 103916399648923) (lf 103916399648923)) (lf 6107619411) (lf 128108474425541))) (node (node (node (lf 368669) (lf 7181475917) (lf 368669) (lf 368669)) (node (lf 89464347826477860678565896) (lf 3277149) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1153025970560958624) (lf 136903762026649)) (node (node (lf 2080579607) (lf 1153058410315186392) (lf 2080579607) (lf 2080579607)) (node (lf 3288719399) (lf 117657945423896) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 123709890928797)) (node (node (lf 981886983952621714) (lf 3260675) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228325399) (lf 126458065109076) (lf 4228325399) (lf 4228325399)) (lf 630853) (lf 123710025179297)) (node (node (lf 3422871587) (lf 3375413) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 1744981) (lf 13208364209916567371814))) (node (node (node (lf 1543675923) (lf 13503516619794991923246) (lf 1543675923) (lf 1543675923)) (node (lf 128104984289417) (lf 3359079) (lf 128104984289417) (lf 128104984289417)) (lf 15235342531) (lf 104576584825608357357895706)) (node (node (lf 13745439023113) (lf 8389615709) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226791) (lf 123156577386536) (lf 12819226791) (lf 12819226791)) (lf 119310502125765) (lf 53332690001999)) (node (node (lf 12684894365) (lf 3293453) (lf 12684894365) (lf 12684894365)) (node (lf 8120639529) (lf 125358956118106) (lf 8120639529) (lf 8120639529)) (lf 7449731147) (lf 9445746397716005126304)) (node (node (lf 55528894275619) (lf 3522875) (lf 55528894275619) (lf 55528894275619)) (lf 12685058205) (lf 8117540287063797563540) (lf 9076870068535266394278))) (node (node (node (lf 14161207443) (lf 1007667) (lf 14161207443) (lf 14161207443)) (node (lf 102816082665643) (lf 3391859) (lf 102816082665643) (lf 102816082665643)) (lf 112713432342723) (lf 990912328639266970)) (node (node (lf 119309428007063) (lf 14093884496544365527102) (lf 119309428007063) (lf 119309428007063)) (node (lf 483379) (lf 128654940913716) (lf 483379) (lf 483379)) (lf 7969930299079227113608) (lf 140202833862875)) (node (node (lf 6375858207) (lf 3277079) (lf 6375858207) (lf 6375858207)) (node (lf 1116994424494424216) (lf 1867876) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 53331750412361) (lf 15369789635)) (node (node (lf 125906229469349) (lf 3375433) (lf 125906229469349) (lf 125906229469349)) (lf 12819325103) (lf 122610110881991) (lf 136904835916005)))) (node (node (node (node (lf 1597587) (lf 61030076801067) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 3359063) (lf 127005338427555) (lf 127005338427555)) (lf 17248526521) (lf 119311441764505)) (node (node (lf 117110136283283) (lf 25233924200) (lf 117110136283283) (lf 117110136283283)) (node (lf 401453) (lf 3539325) (lf 401453) (lf 401453)) (lf 56630687899719) (lf 105181121531399715726917660)) (node (node (lf 120407194837147) (lf 17249067257) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 123158724870216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314768067) (lf 1843297)) (node (node (lf 123705863954585) (lf 3309861) (lf 123705863954585) (lf 123705863954585)) (lf 105015911211163) (lf 6107586579) (lf 127558718603460))) (node (node (node (lf 1417373) (lf 8389435469) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 3375457) (lf 128104447402149) (lf 128104447402149)) (lf 5033730115) (lf 136903761928345)) (node (node (lf 5838725143) (lf 1153058409375531192) (lf 5838725143) (lf 5838725143)) (node (lf 4228243499) (lf 126454038577176) (lf 4228243499) (lf 4228243499)) (lf 1035941177416278210) (lf 139103053717661)) (node (node (lf 4093878299) (lf 3449251) (lf 4093878299) (lf 4093878299)) (node (lf 3422871575) (lf 138552693194836) (lf 3422871575) (lf 3422871575)) (lf 14832738507) (lf 123709890961617)) (node (node (lf 11208532131) (lf 3506485) (lf 11208532131) (lf 11208532131)) (lf 11658617006051033448476) (lf 1531274456545771588) (lf 13208364209366475784230))) (node (node (node (lf 1812127763) (lf 131407411994799) (lf 1812127763) (lf 1812127763)) (node (lf 8560118005452542083208) (lf 3506535) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 122610379350219)) (node (node (lf 10330428900450345598996) (lf 17181941980) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1450033) (lf 1376296) (lf 1450033) (lf 1450033)) (lf 128107132035271) (lf 69825498701855)) (node (node (lf 14832607389) (lf 3244303) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119897) (lf 136354072559706) (lf 66524279119897) (lf 66524279119897)) (lf 14027448523) (lf 6913040483)) (node (node (lf 55528894341157) (lf 3211583) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971885) (lf 990910679573102740) (lf 9076870067985174806694))) (node (node (node (lf 1220629) (lf 1666398938913718322) (lf 1220629) (lf 1220629)) (node (lf 129205167038635) (lf 3539315) (lf 129205167038635) (lf 129205167038635)) (lf 125907840311491) (lf 53332555817037)) (node (node (lf 101715094446217) (lf 141304358887647) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840787) (lf 139650057355316) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443753096) (lf 123710025162911)) (node (node (lf 14966595743) (lf 3522841) (lf 14966595743) (lf 14966595743)) (node (lf 33539064487963) (lf 128658296356966) (lf 33539064487963) (lf 33539064487963)) (lf 114912858317001) (lf 15504007331)) (node (node (lf 1026919682362613922) (lf 3490121) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 17114325151) (lf 135804250415255) (lf 136904835915945)))) (node (node (node (node (lf 40134926082057) (lf 131407411765419) (lf 40134926082057) (lf 40134926082057)) (node (lf 126455515504802) (lf 3490135) (lf 126455515504802) (lf 126455515504802)) (lf 12416589985) (lf 136903762043081)) (node (node (lf 117110136348821) (lf 206716307046456) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686315) (lf 3441023) (lf 11879686315) (lf 11879686315)) (lf 12027736546106405347394) (lf 123709890977949)) (node (node (lf 102815008776339) (lf 17249050849) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716973625493) (lf 1638472) (lf 101716973625493) (lf 101716973625493)) (lf 1679437) (lf 1585320401457348640)) (node (node (lf 15100813469) (lf 3424553) (lf 15100813469) (lf 15100813469)) (lf 855787295844221082) (lf 14295916739) (lf 125909249589412))) (node (node (node (lf 385055) (lf 1957999) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 3514795) (lf 128105521160359) (lf 128105521160359)) (lf 6644359235) (lf 9150593986187843141784)) (node (node (lf 118208171548823) (lf 8389615675) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449600047) (lf 138548666662936) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 9298167940976811278492)) (node (node (lf 4093878293) (lf 3383707) (lf 4093878293) (lf 4093878293)) (node (lf 1396146674166186006) (lf 125358687682646) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 990906280989769924) (lf 123709890896033)) (node (node (lf 11476983971) (lf 3424567) (lf 11476983971) (lf 11476983971)) (lf 12685107357) (lf 1531274456545656852) (lf 131407277777095))) (node (node (node (lf 5570256915) (lf 140203773452463) (lf 5570256915) (lf 5570256915)) (node (lf 58826892337187) (lf 3309933) (lf 58826892337187) (lf 58826892337187)) (lf 55531042021443) (lf 121510733373595)) (node (node (lf 88520954929301) (lf 16980345020) (lf 88520954929301) (lf 88520954929301)) (node (lf 11879702697) (lf 102266661453876) (lf 11879702697) (lf 11879702697)) (lf 119311039013061) (lf 69825364451407)) (node (node (lf 2214846487) (lf 3490067) (lf 2214846487) (lf 2214846487)) (node (lf 16711622837) (lf 126458870415456) (lf 16711622837) (lf 16711622837)) (lf 13893198023) (lf 7181492323)) (node (node (lf 95119098552483) (lf 3178821) (lf 95119098552483) (lf 95119098552483)) (lf 4228341807) (lf 52232641372183) (lf 57731273498665))) (node (node (node (lf 29139004497941) (lf 1859795) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167022243) (lf 3424633) (lf 129205167022243) (lf 129205167022243)) (lf 125908377215173) (lf 68725718605909)) (node (node (lf 7969714099905612644488) (lf 140204310388927) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (lf 58829979639883) (lf 140202699612375)) (node (node (lf 12819095703) (lf 3277083) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124558541550665754) (lf 139653412798566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123159329751244) (lf 1876069)) (node (node (lf 2751782947) (lf 3260747) (lf 2751782947) (lf 2751782947)) (lf 12819341497) (lf 122609976533143) (lf 128108474212521)))) (node (node (node (node (lf 110512261243017) (lf 130857655943338) (lf 110512261243017) (lf 110512261243017)) (node (lf 89462576903014139050622984) (lf 3440987) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 855787295642878112) (lf 136904298930389)) (node (node (lf 954862087519273109) (lf 136905775325369) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685025453) (lf 98966247473176) (lf 12685025453) (lf 12685025453)) (lf 118211393167559) (lf 139103053766861)) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 828761849185206420) (lf 117661971955796) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436448837) (lf 123710025212113)) (node (node (lf 2617548835) (lf 3195179) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 14430134419) (lf 61029808365639))) (node (node (node (lf 1695903) (lf 69826438324303) (lf 1695903) (lf 1695903)) (node (lf 101716168319113) (lf 3391845) (lf 101716168319113) (lf 101716168319113)) (lf 14161584323) (lf 51133398278171)) (node (node (lf 117658348617879) (lf 8255266907) (lf 117658348617879) (lf 117658348617879)) (node (lf 16040468655) (lf 109962437656616) (lf 16040468655) (lf 16040468655)) (lf 12101532530700077023300) (lf 53332690034775)) (node (node (lf 10537361557) (lf 3178765) (lf 10537361557) (lf 10537361557)) (node (lf 3825639465) (lf 136353804124246) (lf 3825639465) (lf 3825639465)) (lf 6376005711) (lf 141302345441441)) (node (node (lf 8338730055520019054755) (lf 3359035) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021045) (lf 121510599237781) (lf 135805726941351))) (node (node (node (lf 12013707411) (lf 1144045712696787118) (lf 12013707411) (lf 12013707411)) (node (lf 58827831861283) (lf 3309935) (lf 58827831861283) (lf 58827831861283)) (lf 55531042086981) (lf 120410684874907)) (node (node (lf 88520954929289) (lf 1720444884832075870) (lf 88520954929289) (lf 88520954929289)) (node (lf 434227) (lf 119858847760436) (lf 434227) (lf 434227)) (lf 128106595131529) (lf 105784551419033653416149022)) (node (node (lf 4228112411) (lf 3277077) (lf 4228112411) (lf 4228112411)) (node (lf 12416524441) (lf 138553498501216) (lf 12416524441) (lf 12416524441)) (lf 16040714439) (lf 7181459491)) (node (node (lf 125905692565667) (lf 3162439) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 1540282755446259734) (lf 66527500738633))) (node (node (node (lf 10182836931263069331474) (lf 17114800375) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1053944578930204834) (lf 3539321) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1026937276696404162) (lf 53332555767885)) (node (node (lf 7969822190145161560200) (lf 1153061708850118846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834773) (lf 128655343566906) (lf 33538661834773) (lf 33538661834773)) (lf 120410416455883) (lf 140202699579599)) (node (node (lf 1318945) (lf 3277089) (lf 1318945) (lf 1318945)) (node (lf 105016045559987) (lf 139653681234026) (lf 105016045559987) (lf 105016045559987)) (lf 5839167571) (lf 6778806309)) (node (node (lf 6912548903) (lf 3342673) (lf 6912548903) (lf 6912548903)) (lf 12819308721) (lf 8191327264458147414166) (lf 1049465172316979368))))) (node (node (node (node (node (lf 548899) (lf 7449960491) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 3473749) (lf 96218610196643) (lf 96218610196643)) (lf 17248542881) (lf 123709622509781)) (node (node (lf 117108257235091) (lf 16577781975) (lf 117108257235091) (lf 117108257235091)) (node (lf 368683) (lf 3416479) (lf 368683) (lf 368683)) (lf 56629748359235) (lf 68725718556749)) (node (node (lf 10404224882845128286226) (lf 141304359002337) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782356) (lf 116561655005256) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410416439491) (lf 9371954918371161129118)) (node (node (lf 10805829789) (lf 3178789) (lf 10805829789) (lf 10805829789)) (node (lf 103916399583387) (lf 139654620758136) (lf 103916399583387) (lf 103916399583387)) (lf 5839151171) (lf 128108474425509))) (node (node (node (lf 630813) (lf 7181475885) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 3342685) (lf 97318121824421) (lf 97318121824421)) (lf 1153024871049330848) (lf 136904298930377)) (node (node (lf 47830836387863) (lf 1153058410315186360) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 119856968712216) (lf 4228259887) (lf 4228259887)) (lf 127008023044291) (lf 139103322218701)) (node (node (lf 1286173) (lf 3326211) (lf 1286173) (lf 1286173)) (node (lf 3825524759) (lf 128657088397396) (lf 3825524759) (lf 3825524759)) (lf 761933) (lf 141302345490641)) (node (node (lf 6644097059) (lf 3391797) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 51132995624981) (lf 108202919607636519910162470))) (node (node (node (lf 1812111379) (lf 13503584176538449985582) (lf 1812111379) (lf 1812111379)) (node (lf 6789194545579406164104) (lf 3408231) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161633475) (lf 104576584816600607743361050)) (node (node (lf 18143619768329) (lf 8389369917) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452263) (lf 125355600674856) (lf 16040452263) (lf 16040452263)) (lf 128106595147973) (lf 69825498701911)) (node (node (lf 14832378013) (lf 3326221) (lf 14832378013) (lf 14832378013)) (node (lf 8120639513) (lf 126458467762266) (lf 8120639513) (lf 8120639513)) (lf 6375989319) (lf 9445746397715736690848)) (node (node (lf 29140078370853) (lf 3178813) (lf 29140078370853) (lf 29140078370853)) (lf 16980091061) (lf 990910679573217428) (lf 8781695141208057757862))) (node (node (node (lf 12013756563) (lf 811091) (lf 12013756563) (lf 12013756563)) (node (lf 129204361732267) (lf 3424627) (lf 129204361732267) (lf 129204361732267)) (lf 117111478853827) (lf 999919527894007962)) (node (node (lf 88520954912905) (lf 141304358953199) (lf 88520954912905) (lf 88520954912905)) (node (lf 417827) (lf 1474612) (lf 417827) (lf 417827)) (lf 8560226109437932765320) (lf 123710025195679)) (node (node (lf 10805829787) (lf 3375385) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (lf 53331750395977) (lf 15369789603)) (node (node (lf 125906229502117) (lf 3408201) (lf 125906229502117) (lf 125906229502117)) (lf 12819325087) (lf 135804653084887) (lf 128108608659657)))) (node (node (node (node (lf 1597603) (lf 109412288176132714901618730) (lf 1597603) (lf 1597603)) (node (lf 95668787273890) (lf 3408215) (lf 95668787273890) (lf 95668787273890)) (lf 12685025441) (lf 123709622509769)) (node (node (lf 99516339658901) (lf 206716307046456) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094009381) (lf 3359103) (lf 4094009381) (lf 4094009381)) (lf 56630687883331) (lf 123709890978005)) (node (node (lf 102814874558611) (lf 17249067233) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973740197) (lf 125357748158536) (lf 101716973740197) (lf 101716973740197)) (lf 981897982156300482) (lf 53332690051153)) (node (node (lf 15100813471) (lf 3227943) (lf 15100813471) (lf 15100813471)) (lf 102816351084699) (lf 102157552558725185994768402) (lf 127558718603428))) (node (node (node (lf 1679517) (lf 8389435437) (lf 1679517) (lf 1679517)) (node (lf 97318121824393) (lf 3408225) (lf 97318121824393) (lf 97318121824393)) (lf 5570601027) (lf 9150593986187843240136)) (node (node (lf 10256777031044749778962) (lf 8523849851) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 7449468971) (lf 128653061865496) (lf 7449468971) (lf 7449468971)) (lf 1035945575462789314) (lf 9298167940976811344076)) (node (node (lf 6241361947) (lf 3482023) (lf 6241361947) (lf 6241361947)) (node (lf 4228177943) (lf 139652204838996) (lf 4228177943) (lf 4228177943)) (lf 14027432133) (lf 141302345474265)) (node (node (lf 11476967587) (lf 3522869) (lf 11476967587) (lf 11476967587)) (lf 11658900734477227884572) (lf 1531274456545771540) (lf 131407277777123))) (node (node (node (lf 3422740499) (lf 140203773485263) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034123400) (lf 3539303) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734143692867) (lf 122610379350171)) (node (node (lf 10330428896601853558792) (lf 17181941948) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 167129056133164) (lf 136350717116456) (lf 167129056133164) (lf 167129056133164)) (lf 114912455614601) (lf 52232909938767)) (node (node (lf 8117414157133615939732) (lf 3260687) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279021593) (lf 138553095848026) (lf 66524279021593) (lf 66524279021593)) (lf 14027448519) (lf 7181475939)) (node (node (lf 10773132750418941878306) (lf 3309887) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100905971869) (lf 1761367) (lf 1908841))) (node (node (node (lf 29138736029715) (lf 2023651) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816082649251) (lf 3252619) (lf 102816082649251) (lf 102816082649251)) (lf 125908377182403) (lf 68725987057755)) (node (node (lf 119307280490633) (lf 141304358887615) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550840499) (lf 109963645616186) (lf 12550840499) (lf 12550840499)) (lf 1663051) (lf 140202833862863)) (node (node (lf 10671579287) (lf 3162395) (lf 10671579287) (lf 10671579287)) (node (lf 33539064422427) (lf 1884262) (lf 33539064422427) (lf 33539064422427)) (lf 123709085573321) (lf 15772442819)) (node (node (lf 1026919682631049378) (lf 3162443) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200551866543) (lf 122609976631495) (lf 128108608430249)))) (node (node (node (node (lf 145138219417609) (lf 129207851638955) (lf 145138219417609) (lf 145138219417609)) (node (lf 1384489) (lf 3539287) (lf 1384489) (lf 1384489)) (lf 17248493745) (lf 119311441666201)) (node (node (lf 810733705035423890) (lf 141303956300009) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11611234469) (lf 3473791) (lf 11611234469) (lf 11611234469)) (lf 113812943986883) (lf 121510733455565)) (node (node (lf 120407194820755) (lf 17249018081) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996881045) (lf 136352864600136) (lf 103915996881045) (lf 103915996881045)) (lf 5436448843) (lf 12986944728738600452128)) (node (node (lf 15100813465) (lf 3457321) (lf 15100813465) (lf 15100813465)) (lf 855787295844155546) (lf 14295916691) (lf 127558718357668))) (node (node (node (lf 647199) (lf 69826438324327) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 3260771) (lf 128104447402121) (lf 128104447402121)) (lf 6644392003) (lf 9150593986187708924056)) (node (node (lf 118208171532435) (lf 8523833451) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702699) (lf 139648178307096) (lf 11879702699) (lf 11879702699)) (lf 44535120453701) (lf 9298154428528259072156)) (node (node (lf 6241361941) (lf 3178761) (lf 6241361941) (lf 6241361941)) (node (lf 1396149973103722518) (lf 126458199326806) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1695823) (lf 141302345474209)) (node (node (lf 12013854883) (lf 3473719) (lf 12013854883) (lf 12013854883)) (lf 16980091067) (lf 121510330785941) (lf 131407277777063))) (node (node (node (lf 82814444134824463330082835) (lf 1144045712696983758) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 58827831877675) (lf 3342701) (lf 58827831877675) (lf 58827831877675)) (lf 46734412161093) (lf 122610245066955)) (node (node (lf 84122774184073) (lf 140754468700348) (lf 84122774184073) (lf 84122774184073)) (node (lf 11879686313) (lf 109963242962996) (lf 11879686313) (lf 11879686313)) (lf 128107132035269) (lf 69825364451359)) (node (node (lf 4228128799) (lf 3178773) (lf 4228128799) (lf 4228128799)) (node (lf 101716973658265) (lf 128657893703776) (lf 101716973658265) (lf 101716973658265)) (lf 14966972619) (lf 6913024067)) (node (node (lf 99517145063587) (lf 3195205) (lf 99517145063587) (lf 99517145063587)) (lf 4228341791) (lf 1540282755446358086) (lf 66527500755017))) (node (node (node (lf 46731190542357) (lf 1859763) (lf 46731190542357) (lf 46731190542357)) (node (lf 837765199746654370) (lf 3449251) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377247941) (lf 51133398294557)) (node (node (lf 7969822190145161576596) (lf 140204310257855) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824083) (lf 123157785346106) (lf 12550824083) (lf 12550824083)) (lf 58829979607107) (lf 122610245099679)) (node (node (lf 14966579351) (lf 3178785) (lf 14966579351) (lf 14966579351)) (node (lf 94905178124558541550600218) (lf 1917034) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 123159329751240) (lf 7047258211)) (node (node (lf 56627600613411) (lf 3342667) (lf 56627600613411) (lf 56627600613411)) (lf 12819341489) (lf 135804653068439) (lf 136904835670185)))) (node (node (node (node (lf 11275534473) (lf 129207784521898) (lf 11275534473) (lf 11275534473)) (node (lf 89464347826477860678582308) (lf 3490139) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1153025970829459632) (lf 123709622493337)) (node (node (lf 1237015) (lf 141303956185305) (lf 1237015) (lf 1237015)) (node (lf 12684992677) (lf 102264782405656) (lf 12684992677) (lf 12684992677)) (lf 127007486189767) (lf 139103053766813)) (node (node (lf 981871590655615122) (lf 3195139) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846776247694688404) (lf 119860995244116) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241787981) (lf 141302345490653)) (node (node (lf 2885984291) (lf 3309867) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 14698569923) (lf 61029808365607))) (node (node (node (lf 1695919) (lf 69826438324271) (lf 1695919) (lf 1695919)) (node (lf 128105521160357) (lf 3424613) (lf 128105521160357) (lf 128105521160357)) (lf 15235326147) (lf 52232909905947)) (node (node (lf 117658348609682) (lf 8255266875) (lf 117658348609682) (lf 117658348609682)) (node (lf 11745452199) (lf 116559507521576) (lf 11745452199) (lf 11745452199)) (lf 12101532526851584983048) (lf 53332690034767)) (node (node (lf 12684861595) (lf 3195149) (lf 12684861595) (lf 12684861595)) (node (lf 3825639449) (lf 138552827412566) (lf 3825639449) (lf 3825639449)) (lf 7449747535) (lf 9445746397716005191888)) (node (node (lf 1351717) (lf 3391803) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 119311307415701) (lf 131407143297191))) (node (node (node (lf 14161191059) (lf 1144045712428351662) (lf 14161191059) (lf 14161191059)) (node (lf 10994520702001000833058) (lf 3342703) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11953868503918762827842) (lf 999920078253867210)) (node (node (lf 119307817394327) (lf 1720444884832075838) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959857203) (lf 123157382692916) (lf 3959857203) (lf 3959857203)) (lf 128107668971721) (lf 105785658228184424664121374)) (node (node (lf 6375596059) (lf 3326229) (lf 6375596059) (lf 6375596059)) (node (lf 16711622825) (lf 139653010145376) (lf 16711622825) (lf 16711622825)) (lf 16040845519) (lf 106993846205060452603936802)) (node (node (lf 125906229436579) (lf 3211591) (lf 125906229436579) (lf 125906229436579)) (lf 8523341871) (lf 12617996332616565440534) (lf 66527500738601))) (node (node (node (lf 10182981046451145187346) (lf 16712130791) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1053944579064422562) (lf 3187075) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1026937276964839618) (lf 68725987057749)) (node (node (lf 1269787) (lf 1153061708849987774) (lf 1269787) (lf 1269787)) (node (lf 29140480991253) (lf 1523770) (lf 29140480991253) (lf 29140480991253)) (lf 129206509478091) (lf 140202699579551)) (node (node (lf 53328528793625) (lf 3293473) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559979) (lf 2031736) (lf 105016045559979) (lf 105016045559979)) (lf 6107603027) (lf 55531981545509)) (node (node (lf 3154436131) (lf 3227987) (lf 3154436131) (lf 3154436131)) (lf 12819308705) (lf 9076798002144061571222) (lf 1117020816129196200))))) (node (node (node (node (node (lf 141841429446674) (lf 7181459531) (lf 141841429446674) (lf 141841429446674)) (node (lf 127004935774371) (lf 3490133) (lf 127004935774371) (lf 127004935774371)) (lf 12685090993) (lf 119311441764553)) (node (node (lf 99516339626131) (lf 1144050661371723990) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703013) (lf 3441021) (lf 3288703013) (lf 3288703013)) (lf 47834058006599) (lf 68725718556701)) (node (node (lf 10404368998033204142098) (lf 17249067261) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363446580124630417428) (lf 117661166649416) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206509461699) (lf 9371954918370892693662)) (node (node (lf 123705863954589) (lf 3195173) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911276715) (lf 139654889193596) (lf 105015911276715) (lf 105015911276715)) (lf 5839151123) (lf 125909316706469))) (node (node (node (lf 630829) (lf 8389484621) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 3318163) (lf 101716168335525) (lf 101716168335525)) (lf 1597507) (lf 123709622395033)) (node (node (lf 5838675991) (lf 1153058410315055288) (lf 5838675991) (lf 5838675991)) (node (lf 7449485359) (lf 123155503644696) (lf 7449485359) (lf 7449485359)) (lf 127008023109831) (lf 139103322218653)) (node (node (lf 2214830107) (lf 3350935) (lf 2214830107) (lf 2214830107)) (node (lf 4228276263) (lf 1736788) (lf 4228276263) (lf 4228276263)) (lf 14027432139) (lf 123710025113761)) (node (node (lf 6644129827) (lf 3424565) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 46734814781461) (lf 13208337187768711561254))) (node (node (node (lf 3422724115) (lf 140203773485287) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123428) (lf 3424615) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235375299) (lf 104576584825607806998102042)) (node (node (lf 31338296188951) (lf 1711436586065559612) (lf 31338296188951) (lf 31338296188951)) (node (lf 16040583343) (lf 126455112319016) (lf 16040583343) (lf 16040583343)) (lf 110514274869385) (lf 53332690001951)) (node (node (lf 12684861589) (lf 3162383) (lf 12684861589) (lf 12684861589)) (node (lf 31339638497305) (lf 128657491050586) (lf 31339638497305) (lf 31339638497305)) (lf 7449731143) (lf 9445746396616225063072)) (node (node (lf 55528357437477) (lf 3277117) (lf 55528357437477) (lf 55528357437477)) (lf 16980091053) (lf 972894631594852500) (lf 9076843046387410583718))) (node (node (node (lf 14161240211) (lf 811059) (lf 14161240211) (lf 14161240211)) (node (lf 102815948431523) (lf 3473779) (lf 102815948431523) (lf 102815948431523)) (lf 125907571876035) (lf 1810525)) (node (node (lf 101715631349909) (lf 141304358953183) (lf 101715631349909) (lf 101715631349909)) (node (lf 417811) (lf 136351522422836) (lf 417811) (lf 417811)) (lf 8560262138234951729288) (lf 123710025162959)) (node (node (lf 10805829783) (lf 3424537) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399003) (lf 138553766936676) (lf 34638710399003) (lf 34638710399003)) (lf 1513254010252525640) (lf 15772475619)) (node (node (lf 810742502202319010) (lf 3424585) (lf 810742502202319010) (lf 810742502202319010)) (lf 17114325179) (lf 122610110881943) (lf 128108608659625)))) (node (node (node (node (lf 13020446866) (lf 131407411962059) (lf 13020446866) (lf 13020446866)) (node (lf 126455112851618) (lf 3424599) (lf 126455112851618) (lf 126455112851618)) (lf 17248526513) (lf 136904298930391)) (node (node (lf 117108525703317) (lf 25233924152) (lf 117108525703317) (lf 117108525703317)) (node (lf 368677) (lf 3383707) (lf 368677) (lf 368677)) (lf 56630687948871) (lf 123709890977997)) (node (node (lf 120407060603027) (lf 141304224751841) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996995733) (lf 126457259802696) (lf 103915996995733) (lf 103915996995733)) (lf 1053955576194228418) (lf 53332555735073)) (node (node (lf 10805813401) (lf 3375401) (lf 10805813401) (lf 10805813401)) (lf 7010609527555859234970) (lf 14430150867) (lf 1044961022799544484))) (node (node (node (lf 1679533) (lf 1639368545190641708) (lf 1679533) (lf 1679533)) (node (lf 128104984289447) (lf 3440993) (lf 128104984289447) (lf 128104984289447)) (lf 6644342851) (lf 8265118743802991411352)) (node (node (lf 87421443301523) (lf 8389615723) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243495) (lf 1245208) (lf 4228243495) (lf 4228243495)) (lf 1035945575865450695) (lf 8265136760400524181660)) (node (node (lf 2214830101) (lf 3514795) (lf 2214830101) (lf 2214830101)) (node (lf 1396149973103820838) (lf 119861129461846) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 14832771277) (lf 123709890961569)) (node (node (lf 12013838499) (lf 3359031) (lf 12013838499) (lf 12013838499)) (lf 12685107381) (lf 1531270608053633044) (lf 128108608643271))) (node (node (node (lf 5570224147) (lf 140203773485231) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034107016) (lf 3391851) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 121510733439179)) (node (node (lf 10330428900450345598984) (lf 140754468700348) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318524526761) (lf 138549740404776) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906183) (lf 69825364451415)) (node (node (lf 1302559) (lf 3293455) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 139652607492186) (lf 12416622761) (lf 12416622761)) (lf 14966989007) (lf 6778806339)) (node (node (lf 10773348923201055662114) (lf 3350935) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 9298010295745849426076) (lf 52232641470487) (lf 66527500755045))) (node (node (node (lf 46730922074131) (lf 2023635) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204361715875) (lf 3375481) (lf 129204361715875) (lf 129204361715875)) (lf 117111747322053) (lf 53332555816989)) (node (node (lf 119309428007061) (lf 141304358756543) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170915) (lf 116560715481146) (lf 12148170915) (lf 12148170915)) (lf 50033081294923) (lf 140202833862815)) (node (node (lf 12819095707) (lf 3195163) (lf 12819095707) (lf 12819095707)) (node (lf 34638576115739) (lf 136354877866086) (lf 34638576115739) (lf 34638576115739)) (lf 123709085556937) (lf 15772442787)) (node (node (lf 1026919682631073957) (lf 3195211) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 140200551866527) (lf 118211661586583) (lf 136904835899593)))) (node (node (node (node (lf 145140366901257) (lf 130857656139978) (lf 145140366901257) (lf 145140366901257)) (node (lf 22542605918217) (lf 3359067) (lf 22542605918217) (lf 22542605918217)) (lf 17248493729) (lf 136903762043033)) (node (node (lf 954848893111279762) (lf 136905775456473) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12684992683) (lf 3506559) (lf 12684992683) (lf 12684992683)) (lf 118210990497987) (lf 139103053766869)) (node (node (lf 120409073901723) (lf 1157564759124410592) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571364) (lf 138551887888456) (lf 846777897163571364) (lf 846777897163571364)) (lf 5167996997) (lf 1585320401457250336)) (node (node (lf 1008894837821505688) (lf 3522857) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 846779546229620890) (lf 14698602707) (lf 1892455))) (node (node (node (lf 148439304618014) (lf 61030076833871) (lf 148439304618014) (lf 148439304618014)) (node (lf 97318121808009) (lf 3309923) (lf 97318121808009) (lf 97318121808009)) (lf 13356277955) (lf 1794139)) (node (node (lf 86871620378770) (lf 8523833435) (lf 86871620378770) (lf 86871620378770)) (node (lf 11879702695) (lf 98967321215016) (lf 11879702695) (lf 11879702695)) (lf 57729796874309) (lf 9298167940976408625308)) (node (node (lf 6241624093) (lf 3211529) (lf 6241624093) (lf 6241624093)) (node (lf 1396149972701069334) (lf 128657222615126) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 5436465227) (lf 141302345441489)) (node (node (lf 12013887651) (lf 3506487) (lf 12013887651) (lf 12013887651)) (lf 103916399665325) (lf 117112149942421) (lf 135805324288167))) (node (node (node (lf 10134659219) (lf 1144045712696983726) (lf 10134659219) (lf 10134659219)) (node (lf 58827026554915) (lf 3162479) (lf 58827026554915) (lf 58827026554915)) (lf 55530505183301) (lf 122610245066907)) (node (node (lf 101715094462613) (lf 2089087) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318457409704) (lf 116560312827956) (lf 97318457409704) (lf 97318457409704)) (lf 128107668906181) (lf 69825364418639)) (node (node (lf 6375612447) (lf 3195157) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280873) (lf 1835104) (lf 136901614280873) (lf 136901614280873)) (lf 16040714443) (lf 6913024035)) (node (node (lf 125905424130211) (lf 3227973) (lf 125905424130211) (lf 125905424130211)) (lf 8523341883) (lf 1540282755446358038) (lf 66527500754985))) (node (node (node (lf 46732801155093) (lf 1728691) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053937981860438178) (lf 3473785) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 954875284611965122) (lf 68725718605901)) (node (node (lf 7969822186296669536392) (lf 140203773386943) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 837768498751226002) (lf 125356808634426) (lf 837768498751226002) (lf 837768498751226002)) (lf 12175328513094859710530) (lf 140202699612367)) (node (node (lf 14966841503) (lf 3211553) (lf 14966841503) (lf 14966841503)) (node (lf 94905178115550791936065562) (lf 136355146301546) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 123159329734856) (lf 57731139264549)) (node (node (lf 3154452519) (lf 3178833) (lf 3154452519) (lf 3154452519)) (lf 12819341473) (lf 135804116066455) (lf 1117020816129425608)))) (node (node (node (node (lf 13423018121) (lf 1071985919098699946) (lf 13423018121) (lf 13423018121)) (node (lf 89464347826474012186542088) (lf 3178845) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1153025970829459616) (lf 136903762026697)) (node (node (lf 1677910035) (lf 141303956185273) (lf 1677910035) (lf 1677910035)) (node (lf 846773498580123812) (lf 109961363914776) (lf 846773498580123812) (lf 846773498580123812)) (lf 127008023060679) (lf 123709890928845)) (node (node (lf 981886983952629915) (lf 3219847) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163456660) (lf 123159530176596) (lf 846777897163456660) (lf 846777897163456660)) (lf 663629) (lf 123710025212065)) (node (node (lf 6644080675) (lf 3178801) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 14698569875) (lf 56631493189671))) (node (node (node (lf 13825851550) (lf 69826438291535) (lf 13825851550) (lf 13825851550)) (node (lf 128104447385737) (lf 3457381) (lf 128104447385737) (lf 128104447385737)) (lf 13624729795) (lf 104576584825608357357961290)) (node (node (lf 1253401) (lf 8255135803) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 117659019165736) (lf 12819226795) (lf 12819226795)) (lf 12101532530700077023240) (lf 69825498701915)) (node (node (lf 14832345243) (lf 3244301) (lf 14832345243) (lf 14832345243)) (node (lf 8120639541) (lf 139652339056726) (lf 8120639541) (lf 8120639541)) (lf 5302214727) (lf 8302034753247350751392)) (node (node (lf 29139809902627) (lf 3440955) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 121510330671253) (lf 135805189808295))) (node (node (node (lf 10403111059) (lf 1007715) (lf 10403111059) (lf 10403111059)) (node (lf 10994736874783114616866) (lf 3482023) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11953940561512800755778) (lf 999920078253867162)) (node (node (lf 101715094462601) (lf 1720444884831944766) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187619) (lf 125356405981236) (lf 3557187619) (lf 3557187619)) (lf 128107668906121) (lf 123710025195735)) (node (node (lf 4228112407) (lf 3211543) (lf 4228112407) (lf 4228112407)) (node (lf 16711622809) (lf 126459138850916) (lf 16711622809) (lf 16711622809)) (lf 8781650092566125297862) (lf 15504023779)) (node (node (lf 99517413531813) (lf 3227975) (lf 99517413531813) (lf 99517413531813)) (lf 8523341855) (lf 122610110882003) (lf 57731139051561))) (node (node (node (lf 10182981059645553156114) (lf 16712130775) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1417261) (lf 3219847) (lf 1417261) (lf 1417261)) (lf 1026937276964864197) (lf 53332555767837)) (node (node (lf 50031738724379) (lf 1153061708313116862) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638464533) (lf 136351925076026) (lf 31339638464533) (lf 31339638464533)) (lf 120410282221763) (lf 9371954918371161194702)) (node (node (lf 53328528777241) (lf 3326241) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559963) (lf 2064508) (lf 105016045559963) (lf 105016045559963)) (lf 5704933443) (lf 7047258149)) (node (node (lf 6912532515) (lf 3375445) (lf 6912532515) (lf 6912532515)) (lf 17248542905) (lf 9076770979996205891734) (lf 1117020815994978472))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x197a66dc8cd19b6328a546c8ad118e2a044998a8d176136d603080b699470f246514db39b661a944654db3919623343538ca29b6330d42864daf91f223f41f58c309b5b14c423b4dab96a2183c5994da98a6211f26d3cacb16261f646c98b6c9b3f367c5b14da58ebe1e426d1c8cb119a0f1c5ee4da1868e004c0684d9f96261f7c5654d9d8d7e2d2a6cdc16702e610825eec69d17b936661ad819501f1365e1e283189b2b12743e04d9390a200fa664c60b1991364623387909b1f304c4454d8d83ae362e3b2878c9b13077c16a824e925324a451687129b0f29c44454d8590e61e326c1c205049536060d5831694bf2a4c495888a93d3297c4f44c85990a222a496c4bd13d224b453b888a9aff1d7c3c54d7d83e21f2a6bdc6bb0e2535e6236878a9aef0f5c6944d75992229c26b9ca07111a24bc53c4d71853a00c26b7c359114d35b61ac88a49ad732442d94d698672229a6b3c339114935966408a809ac7185c4544d61873623326afc6c51a52357662f85d4941f29d45074d5b97ea17526acca8f1415355e14e831a9aab0f2c4664d5389161e826a8c76110f1353e1da8d4d8d2223426a5c3bb1a931a5c4694d478ec21e3268dc53b1a35351617683af062d25465148927806e249c4a84d4387420dca6a0c5830d76190269fc875103134f608c86649a27165c6894d3b886e12aa69cc83f11b534de16d83069a6b0eec469499782320e62498c931132d264e53a89929a670c2c698cba1118d34be64c8c4098d700c423a879297432e844d34a4b98d6292a696c74b0f4134ae3a587a69a531b1446f4d278df6349642888f89a47127c3e04d21990228aa68fc2c3007d2fa65f48a8c9a3b1b2438b8d1b8a7a236a68cc9c50759345e1a988a6934b2a144d24d158faa2242689c6df0bf928ee5428a3a9a230f1446a4d0f94f225a651989689a1b21fc6194d0b8d3e342623785c0925724ac539496d94fa25b2683c7f5191d341646f854911b9340e333839b119d3406176839299ff00dc083894912df29fc4b74cfd9906237a67dc5d50a8e236a67cc3bb072533de18a879299eb078c3f9878c99e711d40184cf18af616ba677c9a9043e2656496899499db24144654ceb90d6268c5478a6099d31bc4673c5090cc933961da88cc99c711a42e04cbd910632f2670c7eb19bf0d744524cdd92de29fc4af4cdb8d52232a66cc89119af231c66aca7115072a145414cd390fe183c668c9151145333e30488a8999b18244534ccb86a62292664c58f0bfd331e30988a2998b0f9c5d94cc392522912660c6bf11bd32fe35c85fc997b163c30286e90bf932ee3b1879298a7314c10f4cb98dea180a65bc3bb119932d63af8cb383c61e32655c591195532c66548302995f142c3324cad92222332655c68d0cbd26b649889ac994f329c5004ca9934a329e4948ca594e2223a651c3c7006132864488a71150a26941834c9f8b5e32764978a06993724444534c998b5e28fe51f8a5f1409325e1838c95940e324e51989aa99232a145004c8f86ae22a2646cbff1351322e239879499130d3c643c1e3048d321646e8c8394de32065478a8c98ff31145374c7d8de6180a63dc66d118d31e624487a098ef27a452f8a7698eb2374639ca8d126629bc447498d94da2632638c371137724cc4dd4c6f893e3152629cc53132931b63f188a298d712f4634c92f13d5319e30f88a298cb1a844654c63891e17542a487a098c3238c62fca0f14ea2a4a62ec49f0f8d277e53689de98b71d4c4354c598b061b3424785d498af1d7c5c64c558b1e181c2ff4c53925a29dc4484c51921a18343748744989f2244608cc11134931364838c4b878a2332624c2dd07420c0a623c2db067607ec18387a7134631165478a42988714c40184c4188b21e0261fc87b121230f631488a6987711d42de8c39863a30de1e183c1006130d629588ca9867163c30485fc9863156c6124c2f90a630b62ad803e985709cc40f4c29840e1fac3e34c2790fa21e2612c2c7007d308e13683989843241c4654c1f90ee0e0c32f4c1d84c60e5260dc3ef18330fb401f4c17920e23f260ac76510f1304e51d8c11950a29c2607c0ab01522e9a606c9b51493297c5244c0b928e00da604c06b0b59301e0308878980b220c1f786fd1201300e08c865e98030f941c94bff925a28fa5fec0a706612fee22c85aa97f307ec1974bf789162a9c3158b0a97eb2fa45054bf38df22fc637b803e97df24a44d2830497db22043b3887897d701c42d64be9926627fa5f3c7930f161fc40f34be59266282c2ea4bc1800e072c5e04be38cc62f862cf8bdf8b3a003a5eec69b00612f6e1df83bd00612f661798bd785ea003a5eac50300612f4e4278bd1909a00fa5e7c949123f00a448f893c979b24640034bcb8eda142c40e4bc98eda2f1e3b7800e978b01e45e1c007178300a448c8a7d12752efe1978bbd94de2eee54789ae9773251c53e89f6976f0ef44694bb58a121bdc32e4bb385da0ebc1c94bb187ae23725d7c49f0bf12eb622c8b0a975712545d4c50508912e9e0ff8201174b001c01b891d14fe25225d1c949006d2e864958a86973f29845478a6e973b10f421c8816973716642cd800e9733081c3e34b97837a1e4a5cac46d0f252e4e04585c6972311b42e34b8f83aa0c6a5c6c4730f152e2e04885c697132df45b187cf16d9) (ReplayFast.packedGroup 6 0xc127bdc1ad0721250e0148a2712853de636785830ba93dde0a4873e9eeb19b458e4f738f16112c25d4f7190f622927b7c2db014e0cf41998e310bb53db65418a0c9da33b441994f6b8e962c8248ec91d000d34fe69f839093af29b44eb4f6984e20e427b3c86d0f15275653f89d49ecb1fd47b1c62b11553d7e41988d91ebd3d8602c813b01313d7e2ed84810f893d760d681ec9eb7006c0784f59836a06cc1c84f57803618ac07c4f55814e2a827a9c7631e613d4631588a89e9f0a541c84a0b9416222a7a6c16b032d3d2e442887317322e6a7a4c1f106653d1e0ff87570f451e3e0eb878e9e8b344c2fe859b02393d0e41a88da9e83159c5dccbb9006d3cfe13583949d771afc75d4f3d84e60e4279dc86f0bf53ce624b85fe9e6f0bb41c84f35873606f41814e4b90fe392a799c87f11513cc6233878a9e5f078c6a24f2d892e17e2795c6f312013ca62cb88789e4f059409c819694e729cc3d04f258fe22292791c7f51c953c863fa88a89e3f141c40b4f1d8a0e1122736c583163929ce43285d8941729bc5478a0b14e629d45498e6d11b53c6e238878a9e330af440c4a4380ce290a4edca7d13b53c5e17183d706e530ce0b9817718653c563ea848b1116387c2ed4edb950e28bc3418edb118d3c4e1ef86d911bd3c464318cb09e1f304418146a78d561aa401846a58d4a1a9c018423b847a08ec2754f0d8d861c5c29c85d49e171f3c4468c7f0f4d3c2618d8317028e025a783ca6310d53c1625a87109e072bbc5768af31e0315f45fd4eff8b2e197a77ec58f0c12171277dc1730c05111632f8661088a143a6efc74b0e9a2daa500cddf1402381a4a3ca7d128d3be621c850e9def21ac50085d49deb0f9c480493b8052210c49d8a5794fa295a6eacdd514153bce4198e449de30b741814a3f8b5628fc3c04eef9d6a1752776c0c11bfd3ba64818ee89beb22b46fa4eeb941a376a497c077125e2a22774c87b11f13b9e32788789dcb09cc40e4a0394ea280a771c50b102d3b4e42388f8947b29d451e496794ea259a717ced3152927ae71789ea9dc3242c4534edf902a199276ec8690b59279e53a89e69cf3181c73c4edb82621c4a76cc753106a391276bc08b0631378616d833f1bc126e64e889b89dab1d843c54ed394921e82768c09d0c053b3e005805f1bf13b3604e8dd69d971d84764c1e30f253b1e45a88dc9d8b20541cc4ec380ca046a760c8850016129405b86029d7f0d6c20d4ebd8662218c46e4e79910a39e275dc8b71cb13ae62458eb78baa1e8475aca4914213ace64188da9d630bdc43c4eaf9c7a236a756c92b11253aae10387c29d5320cc40b4ea78fc61f0a60ac765182a3a960d787929d4713b440b4ea191163a7e6ba85aa9d3b220c2fc4e9b85e221e274cc58f0bf1324e3af81e30fce1e42503ca0719260c1274bc88311f13a5653888908b43002400685a09d272eec4ff4e918fce1e2a747c32d0f513a361988c0f065d252e4a580369d17122c2ec4e898916376a743ccd511153a1644088f89d0722842114e818b061aec7034e7f806e253452c897b030139f669087129cf7237c71f8330946328cc5184e798b1e2eba73bc00b023237e273ac8770a1619941c68bca9ce7220c2fe4e7190ea205a737c5831c0d39b643085d69cd71f8c3af878c9cd322cc1d088c69ccf23c440b4e65902e21d41c94e639ab228aa730c1fb0665333643f8ccc9bcb1d2c6f24e5f90ba205a72ec09101f5396e6b288c69cb3297c46d4e57950628b2605c7530f41246e48d8201181530ae3b78c2a9cab0f4447d4e0d89023832728c06b1ca1394e045831c9ca3112c2e34a439c5a21e2499ca6f1266290c7224e4f90220e62726c6171add392e30988a89c9301dc1834e478e9639160fd87a29c8724cc53082db10d5330e0fd886b0f46330c5314e41865e38fe54989b394ea26ca71eca93148f29d45234e3b952e32742d54e39867e223a71bc077194f329c2d64e358ece205a719c12f0e2538c65098e2f946626da071c0ef01c601a2716c00900161dc2500ca0d150a298a494c929140138ae2bd848b08b217545fa85aa9c53110c21e84e49c4f0e6c463492f925e281c6ff4d5b9ab637fa712ca0b126628ac3894e239ac20c12710c57b1c2d387e6ac8a6e9c3b1f844484e1b8af6381a70cc2db0609385e03b8dff1c2b27fc05389331416175a705ce0b0609384e33387429c2315ec2d54e0f8d761c42706c8330f41382e6ac89a29c13167c08d4e07814e175a702c83311f1363e3ed8d8f1881380e1cd88d29c030d5c4524dff8af616b26fec17d0e2d37ee3e78b9f90d62e7c4484df98a1e199263ec88318f937de41a87a09beb1b1446d4df38f9e222a6f8c48b0f4d37be3e6888a9bdb20d43d14deb8fba222a6f4c5851799379e33388d29bcb07ec3d34de38afe16045e14de1977a0cc24d7c9af151e25926efc8bd05c621aa6eec6971195247653f891c979f2f3c01b4ddb814e17626ecc0a70665375e16d83309bab24cc6e9ca6f11153746039830499e301dc6784dcf927600a26e6c6b90e85372e66a888e9b9315ec6e3c0770b5937161a5888e9b870f441c84bcd92362f326e0c48b0ba936fe445807714f232742d64dbd80ee0c12674c59719d136ee01b8843129e289c52d44f5820613d42788bc293db29f44f64db9887214a423e4db78b22)) (q (ReplayFast.packedGroup 6 0x2b0c5a8834911fa223c4408a7120a22d4a829c57d05ba19a48298ac5069223f4447888114e229bc53c8b5f1922285c50c8d5914621d5c3a987551bfe16ac31f8c590e2201c428d84f7124227c2829c2dd209e23f4440902b111e2b1c53890518e962862827c2dd06921f740e4888f1d4229c422d84531922269450c8dff06061d4403c8071207d41365998abf0fba222c47e8a71110228643a58b34a0632d0c56090310fba361a821d009208a410c57a8af30d762bc2821d04911fe20cc821885f117e23f45a18ac1209722043ee8349111e24cc5a2504995ba411e56d86bb15b1410e16e904314e240b2822cb1f163a1aec58d504391fe40c42be8a1920822d4435d8b32a0831d2c3a690370d7640f65a9884716a940de59b8847166940c65a18b2f0af623f450c88810e962d12804d027201e40a48188b2916b22d945a58aff16762b9c334857d05ba40245498a91152e280c4c08a17146240f46ff5031a01e40a4813903115ea2bbc55c8af715a62bcc57887dd0cd215f44458ebb14e229bc53c8c91142e35646408a311bfe190431f85d711be1c4403c8071206d40c68079029204e40c2807d027170a2da45ae8ad116062cfc8078b2d169e2bac0e48583111622fc334834905ba29c47508c91134a285c50c845b08a616b418186410ea20114094903f873a2f0a81ec74f0ea219043898045025201dc5e68101207725d40c050398afa19a438887131a3625044bd8181024e04bc32085ad1406286a81bc159020a14dc159903592de2e8a819c34915ae2b7456f8adb0fba19a42be888b1d7629c45378a791922285c6ac8c811462190446f810107b22b5c56e8adb15b219a42be85d50b5a1c4c32085d70a8e04bc02280c11746255c03d4d1d8e26347433d8bcea0633fb4549902f925640b6447902b86860cfc55b5029917222dc5795027a04e40a45a086cf166140a635f86c5165d409e5ae8b3f0d762d3a812c2e3065d408e132881aa0432d643368b4aa03f1bec80ec6fd007d406e2a7855909d1406600784430bfd405e04983c30631405605385daa0270d141a18a98a02321bc2df84390cc5403e5b487dd15a1403616082c50375402e10587caa0132bfc7f68b84a00f09cc40c50058aaa205a801c8b3115e2bea800c5590aaa11227ffc17501753ff67f68a9c9ff7153c2ba4ff98ab212c27fbc8b1115e2d1a6f6c7531bd93fd60b8811a9fe72dec4108b689fe32dd47f7c82116c53fb61eb88de9bcb2da45688de516e53fae37f855d0e0a00e40ba885d0f6617fa7f4c55d10ba3f9e01c87069fcb1dbc381c2ef10f11bfe381803b0dfd3f8e45988ad16053f862c9876d10f13f7e23784e29fbb05d405e4fdb8ed21f027ecc2ef10f206c418b4fd786320c7c17781e89fab1d847714fd3857a00fa7e8cf070d661702783c5c702921702760c2f10b2a21e26d9c8b111662bca614c2d705262062547c09101e929ae00482f114d52a163e187cb099e1ffa53fc74b03f629f650c87a70ba317441994a33835a28ca53ac1c9189129b6325881694d7022c534c31b06320a740f44a678b22142c281864b08f21702532c61f14c31fa44544a598a16112251bc61f146b1fbc4544a33852a079a513c9131b6528862cc8ec0939f21f46144029939e00a2003c9cf000d25fe4e7897e92bb273c4ae4037944e00da4beca2712f91d7652c875c928329644a0492594b22492491ca59124527ce52c89f28b1b29b42c6492194da24824c4ca6d13112586536896092b329b44ac493994da24e250eca7f144127be53f89ee933729fc4cd498794fe261a4abca7f12ad266653e8998930329d44c04a19950a3c1a0d4ca850351285e5428a18937b2a144de4953951e254a4e8ca8f142d25164e88944938727444e1496b93a225aa02aca3300a9284e5198a1c93fb28cc509486b94d621aa4c1ca6910d52606532886a92a72984435494f94ce21aa3aeca350eb9253651b875c8b1b27f42c641a9930206a24a2c983035101564a98054806f253c01b4941929a00da014c945005124fe49f8028924b25040144007924a001a491c923000d248649080069f9f223c5ac4a4380ca290a767c59f1d9d39de2cf8e769e171d2c7854f958ec23e526bbc8b91aed3d961b08f6499bf1fc466f4f5786c23d5a67cc2ed19f12ec645c8bb098531dac6144fcd915a23727e5c7ef1c953d7614a8f5c986721fc6194fc9922233927e3c3531a893cbe1a78f2e98df22146374ef98a523be27e2c7f111513f0e3a587550eae246600381cf123229f44c24fc1803603e27dfc5090cb93ef6284881c9f7715ac2714fb9816218d27dbc4a70f953ed63a1873d032a18c262dc8491f65298e5428a6318b53ece28488169f6314243b38849102d3ebe2bc85d49f5b14242af4fab867a2ff27d4c92b111d3e9e00d80fa9f4b07841274d23910a348a7d1cc731be9269e53a89a69f43221443c4f9f8d9e2c727cec1e10f19293e5428a4e9f3704e420f4ce190fa33827ccc87b11f53e5e4568f871076252601b8949127b29fc49e8829104e00a27cac8171f2714a43c54f9182e20e4a7c7c58316353e361358390928f251c01b4a73891629ca7c5c8830dd223f2605c48b18153e26147830288c312fc260842908c13e1e3418f858752231a7c1c2b305620cba7c0c3df1eff1b2c46f407380e60ea41824f7d826a) (ReplayFast.packedGroup 6 0x19a43a590531d0a15ec5b7904f158d41ae5618b5915ba0d2416e888f14e228643a58f031d0a2d4a819d03316c5419e22f800713b110ce21985390b5a16ac03884b50a36419a819d033164d40de3a5874d1646211c592503390f60f448198b3d157e2cbc56c8b311dd207242be82dd0cd2412c4d8903d13fe254c3a5874d206d40f62d685ab00ee11645518b070c56229c45183390fd22fe459a503387a215ec8198ac115b62d340e482dd119f3ba481e895310d627fc4d190590b56114c19d88cf03e626e4197503d8e961d345a28847168d40ce2bd887b07a240cc81e8ae91dd220cc837906b20db0b8c50c506b8cd215ec5068a2d148a17542eb87110e2614e483689ff193a2744320863f01fe040c218851520d6260a837c74b0e9a2b844238ae2a0db16b42d58043018204bc22c8453153601ec56a862b12aa228c4ed8bcd0f9a3d1c249503d8cd215ec43d82dd13e62b3c77490531432260c77b89b1145a327438885392079414e3a5874d158e211c564503d8af616b42d5807708b2114c54c8abb0c56229c45183390fd23a3456350338af60f445ad8ac315ba3ba40e482dd14fe26c450685d51e06260c4358c9d142626b482c863f0862403e19d832f03e6233a781c74b0e9a40f26b3d0271ace4194829900f11be2a4c5488a971406283c4958a311e0641b483790750b0617542eb905b157a40cc594505b942e19a42d6863f20b616aa83acb3b20662afa837cb6520662b12836cac1169640ce819888e9e072b0c5ac90331f9d359e8138af515de2c0c57b8ad315e62bc4334902911be359c2be8a931922285c5078f031c2237fc320863f0966114c03c807120dd414e813906520a62cb45908b1d16362b5c59588df0b060b745498a91141e260450b874f0ea21d34465866720c3190431f8103124227c483085d4a0a74194813905316662cfc55f8b2f15b22cc446f81c90afa19a48258a90a0d30d7c4535053a0ca15ec8298b4f16822d0c5608adb11be0724548833b2011414e2bd905316a22b7c5b4866905ba237c5498a91152e280c5078981142e28c42d58dff0baa10cc31f87110a2e12d40389068a0a715ec8298aeb15ba237c3348a9315222a5c5018a0f142e28c42d58dff0baa175c31f905b8e26116422d8453025e010c8365053a0a6237c5ae89f315a1414e16e857b15262a445018a0f1302285c2ea8a7f0cd218fc29f905294ff2d6c56181c920b50dbe53f836f20e721ec47e436fa04e0dbc57a8aef16062bdc5698af315e219a4814857d1ace324450b8f030b5637fc320863f0966114c03c807120de27f46ac8a971456237c46d871302aa150c1599071a06a0412837c5d50bae41540ac8a19020a0b7c818c92112e1359e5778af515e615f48148669141a28b454885d50bae1c4438988df11b614e40a982b3124e25044fd8973024e190450d8a031e0616ac259845b0acd049e0a9804b024e04121b7d065204e359c5758ad715ba2b7c56d8ad90cd215f48188c91142e16ac320863f08b2116c229810101fe040c83685d513fa2a5c46f88db07b20dbc2a18ba314321d4448e506d8a7e415450c906b85d224844f8893f104a13da82ac74b0ea24152832c8b9117e2d3a6b3c2dd204e359c5968b2116362cac58e85832062285c50c874f0ea21d3446586670c8218fc0808103123a24844f890610baa27f454b88df11b60f642a18ba2a0c314fc28c84f69acf0b748138d6716a22da45998b430cd2160c8188c91142e28642d58dff0c8218fc217807700e2040428b90650baa4184834c53f20cf117c4e989db179a1d5c249506593fa356454b8a2b11be418e1ec9038a0c3175425a8711145641366408feca08725844a54d6785ba409c821857d209a2b0c56886692062324450c85ab0e9611643be8ac71576402443e87e91acd417e50c8a90a09b07242be9027209a27cc5ae8b5b20b640c282ecc35089214c4465505b85ba32444d28a190e961d3c3a88b5310fa233c19c88a50fd22c2c22c85ab20b3199c46548cf85ba0c1c778807900e20e6c1ce8921119e24fc3338e4693e715f433489f3141a28b42ea85d70e221c4c0a9833b0a7207242be90590e9e1d4482989ff141227444d686410c7e3bc407f81030a2a40fa829c7510e9e1d2c2d58dff08b201c48295059839215f416e8981130621ac50d8c9d135a190431f8dff1de203fc28a8077073a415e0c0892512f527ce334857d05ba324450b8a190b5637fc320863f0e961d3c3a8874d08b2116c03c807700e2040482a85d51ab228ac38887130a6e060427b89f312f5415629f90538926001c4f0504d839215f459f8b310cd240c4825c2dd1922286480485ab0e960ce422c8b35160e21f43f488a4a087409c5a78b4115822cbc19d857b03924024818ca911fd9402616e8c91134a28641838ef10e9e1d4403c8071073a2f346e7867b1c8f116c2d54a7fa01223fc4198a7f16522b345b28b4b15fe2b9c45f857d05ba23f44408b6f0e961f4c6614a7fa01223fc419904314fe2ae457b8ad306921f7444788fd14ee22045248e4715f129fe47f883314fe217c45f88fd16862b048258ada94ff29fc5908abd163a2c6c56b83490b060b7444788fd14e2220450c874b164529fe8188ab715be2b643ee888b11fa29c453b8a6f110229245dd902b15c20b8c53f503185ba40c42be904d20a6))) (q (q (ReplayFast.packedGroup 6 0x190431f874901fe040c08084ed21822d944038b7720d62334465881d02960a5c16086af04ea14c40d68792a18310d43a68751123a001c4bb89f503021c5428a853709ed42de85490b7169142fe2bf8581179942f633d9096a177185c83450b790fe2a4c50190b7164e15f43348dc720f6185c557507b9146229c1af8aa90fc641ec55550b790fe2a4c50190b706720d1c45386170c262a8454f90b98afa19a45fd50b783922a4c4d38d611de142d603b8a98a167428450c90b18b162482857c7811746148c48f50ad8c1221fc45150ab8392394651d89a50f02394418350a98d7e2d22853c88d214b29bc851cc81176142863ac909f8b12286284ec1f903ea2e92759ceb31119426e3359096a1331f5c56550978aca1c4284ace7918de348c2ae81750e09424e225878aa11f2a4c495908191162df2831c39d209b0714181500993b6274a742cb491b631afc5ab41f783ee1a9c46541f78ec2233414e82970f26206440e846d0aae36c2050d065204e02843b9907d03ee2cac5a68b5b15d22cf45c3866905ba25767f684338af62a4c54b8a03141e3a144c041f78ee6409c832895d03ee2e145ae8ad1167e2cb45a7900915d507de4ae902720ca07dc58d8b3b157e2cbc56c8b310afa19a41a4888f14e229bc53c8c91142e320451885ad0c82237c03b810120c507de4ae902720ca07dc55b8ae71fda2a4c4958343111d07de832902712ba41342198ac316b20d240fb8fcea09b4134560443385ba1dcc832904f0b062a4c54b8a03141e24ac4c08a310baa4204447834908662af2840c43316512f965f28a6e886719a4219506b8ec2205c46588cd186a42024aecb8112ba2ce281cc8070c7d25763b9902720ca40e4846906b15c62b5c56e8adb0af619a47f68a9315222a5c5018a0f142e28c42d685ab0baa175c31f86410e221c4c021842909e203fc25a80c108be01ec4ae89d8a0d70b74846902720ca423c2c1906b16aa41d45a9875f10fa22947f68a931366283c2ea84810f8e07c419c909187ae4092847c2dd163a2d1c2bd9075168a21f4452833906be2a9403b8fed1526280c4d385af060e112c0de8da4a0d70b74846902720ca160c835907520f62b22846c761119623343c585312103052c357506ba04e419483585830ee6175424090810ebe21f483087c7058a422e106908983561e32840c2dd164619a48408feca0732b9481c8b48a10f317c46d503996ae160c3f7907f2072420c2ea5039941a324481c8b27210b01dc33485aca107122c589508195262a5c5018981146210ca81cc9fd1ab22a5c51588df07b60f6481c8b26a0ff1f8c5b6507d99b62dfa83dcfed07ae0cec0fd8e3f204941e61af88aaa0ef0f5c19850758ea620d450c8a9111b541be2ad84a8a0d727f454b8feca0c31d7c3f1887d0f81416e3f2878aa0a7164c2368448a09f41947f6504d9696359e1a4888f03ef413453740a18dfe0d940fb80a119b62d9a050c6ff06ca07dc2d1902720ca028466d8b4d16b62ba45c18b3d159e2e1c2c18f030392359a825cba31046247a824c3db07b22f3a781c349111d359e5388a6f14f2269450b8d59190228c42ea85d71e06237a050d0270142336c59e40a18142336c5a64a7f90fa359a050ca7f0142336c574504187ae34a481fca9305c62602807c103178502860508cdb159d028616e858320ca403c0508cdb170e34a454989810e9a1d443a7858315262a445078a1720c1028616e85830b4602844a98983134627f482085d6814319ac33786670392160c3a5874f0ea2232c5c38b711a5221f45499045134e283c55985d7068e028481f8ef0a08b188c834504183920b742c1866f0cd60cec70380a91de20c1c03e839d207b256449f4f0382be0f6446d85471282251c4ad897b207a190438980ff1e0540f616e866f0cd6373c1ce83091de2010c1a3807ca01f336c1eb8b869e070d9c0c083471de1359e3f488a294ff336c5ad436f8d52328c46641f786de0f446b381f715f927ce5228e44919f0b6c50c41f787a227cc822904905ba29fc4678f0310be22fc5a08ac1165e2d2c36181c90d8e0d243ee888f1e2229c4537839f073a28ec5dd878108b6373c19781f7128d3c0e8248f0316822cbc2bd90529e0715f483586bb1676413c55f48cf919e22fc45e8b4d20b62d1a53fcb5116661aec5a148cf90f6412416e83d1119e2cf455f8b2f16623ba40e4857d0cd241048258953136227fc81e48cf85ba0f442bd8a7f0d762b045a681c9119d29fe16e83d116b62b0c53f8ee9039226c4781895313fe268c82c85ab08a6403a4f9c3d113e6217c4308863117e22f458e8b4315822b6c5a68b2f168e072482d8b4b06921f744478f1114e229bc1cf839d14762eec6ac87810bae0fac1f4845b007e373c055832f03ee14d44a3505b9dd240de163884d20670fac01f49f3a06627cc5908b65158a2d4456f8b33168640261a482dd0af619a44478a7114de29e46488a191ab23a1651885d5086710cc38849f393e62af458e8b1b15ae2ca42c182dd0692223c5388a190e9640dc7428b2293e727cc59d8abf165e2b645988349039215f480449f38af641ac4f98ab715ce2b6c3ee888b14e229bc53c8c911ab228c42ea905b0bad27ce2bd89f320a72b045a5904f83920d24804c88f201229c24f9c2dd0af627cc566904f12a629bc71c504f93e6) (ReplayFast.packedGroup 6 0xb741d090f3042f3e1c5438a81134e26ec10b50f38c6e0b741d090f311be2a4c54889a713662a0c4de83311cd20dcc0ac8681221d43ce31b82dd0d8a449c8948b1b150643cc550512b9f0e2e8403951298d921b2c16e83a1224e2a1c54089a713763204182837306e223740368cfea24f1b2436582dd074239a43408c71123e250c5d18a53224e23745498a91134e26f48878372a24f0b741d0883d055a0dc441789bf134e29d2638c2dd18e140f681e807ca24b2a245188712a12f1a0484b51238086161c2eb511d923e44745d15121906a2dba88fc29b024a0f3a88ec6c921b2346c34090570e2d446e404825ea23311cc2e051179de2418c88ac1bf1785444e2c3804b0bad444623685c0a21f0b748318305124a0114886c973020d442e654906aa20b1b2468d81810e2d202e050880b16ba2b4419d9104a213055438951058cfa39a4543892b134e280c16e83a106ca3f8c4478ef120b2418c1828a75170a06f40df807100ee2da455a904f167e15ec7088981089610bc3a48791179a1fbc6e784551631202e05083651fc60f5c8828b5680470b745438a81134e26044dd837306e2069c405825f004607140838071061131c6831828518e2268a883c80b04bd441633e8e691502320446f86c90d9623741d082dd13760dc41568373150e269c501863717d625045d18973020e01e418485ad033a43ba881c079061140b636486cb0cfa39a4543892b220640b456651038c6e19f47348a87134e280c16e83a1174625bc5f5810700f20c242d681bf21dd2fae2c08beaa20329244a750ff914e1fbc3174cfb8dae33ea6aec6d71aba34e24ccc34905ba0e845388a6f150626944de8e6920d63bc482c83050a4a06fc03885a51b9e24fc490895312da26643ac810704be0dda86cc6c921b143f643e87caa1f71d345714451928e2e8c83d845121de329a228c07500de373c228891ca1f31d443a7891ca1ef1b1485750ef8afe160448e49ab935625a464e89a913d22ffc03b801308b243bc6d0870f098143d60d98274a1e7165c43f861721cb26c4548833111be32fe04e8cbea1b7223c53889a520c6416453c8a3114de320445c81bf060243941ed83d911b20a9a68ec57b167d0ac630a849f0bfd0a9e86d81811a39086e16e888f14e22694183807700e2418c82c8a79146229bc6408a77132a26f446e88df0d961b2415390e3128e2e8c49a8975133e373c4b7907b0302041c38c83790aca068400b82cd04350a9e15382ad0562086c1bc821d020e1f844b88939002d43c607e865ea1df11643ef85ab10ca3102876c2a705620872874c2ad179d253650c85af085e2532871c88f14e232448714301911e29bc64088df0d921b2c46e8a71134a41644de8c91037e0b7487489bd192207140df81c905ba19ec83d90c512862e8c50c883d10820ab44a6842f06e20c042d750e9a1c243a42bf85ab21d710bc50c50e9924624844b9894b020e0ab41bc50e7928e2e8c6e7907b08b616ca872c88f14e2269482c8a6f1902324446d88dd0d961b241ec90e3928e252c5d18dcf20f6114449090e18b0201c465344518afe11442d550df925626fa821c3311f06410c05650dd8b561d242258792a1b725d44bb894720f6436668d8710a1af433412f50d58c2629fa869c87f198d43463158a7ea19f415c38950cd8afe432e3ac8980a1931dbc1348818a15f15ec2eb505985ba0e7c03c83049e6b05ac21040c3a0b22cac5678b831e6a1b1436486cb0d720d244478a71134a41ac5378bbb14ee27a44de82dd215e2364061839f042f0c140948372818720cc59e89a5159e2e0c1a48b2b042e0c1c198832f1f06010c0f881fb17462dc44ab891f0ebe221473c87cb00fa2c5c24080c32191085e4198acf17060d241978f8303e207ec10b8ba316e2247c3af88851cf21f2c58b84812193159425f50c780260882857cacf17060d24852888ea09714644064f358d8a2cf436486cb0d722b3c5c185910692223c53889a520d629bc5dd8a3b05ba2d9c3ee8c4f073e429441988d91e6a412c5bc8b710ece2214198832f013a07c454285fca0fb1d843c950658026130282cc7d70fc22dc473c8b16a09707243a58841215d3cd641e904a8e2b060438a4e23878e2332627c1c90fba313c77840a18142368c5bf4cff855a33fa6b3c5551df10286572907d1ace2d6c56180a116b20d24654906520b22d0458f8ac31c462d441a4857d1e6942ee3aa875717493cd616e888f14e2324450c85ab0e92112c4668f350f25388e1a4857d05ba07243ee888d14e232444d28a1920d60c1c3a7875100f201c45e68dcf0ce2391a050d07d1ace2c7c5a0857d15862d6c05090bb209e2a9c03b8e231356327482c85aca1831f8c3c54e2385ba388a85dc87f06720d1c4538617154d359e6b38b80a09f21fc85d4d67a0fa02848328acb209e42a46b3507b8cfe19ec48f506b8692418e16e90628b4f0c1c43285a70f01359e6b38acaa09f41948278b2b169a2e0c35f8fed10fe1afc334857d05ba2a4c5488a971406260450b8a311b8e18fc3208ab301fe040c0808617218241ea827d06520d642a482750c5837e07146f150c3991a0c1a85bc6690afa0b741a380771b8e27fc50489d1135a19041b38304992f01dc64b8dc6a0d72a5c5188a91142e2a4c50182dd06ca42dc5948b4b0afa19a435f89811b8e)) (q (ReplayFast.packedGroup 6 0x8c56540a1950626c2011c0a10186085c1eb88b91aca0e8489986cb0d9243cc33e8e691502320446e82dd150226ec1b882ad06e62a1c4d3803712822e8c4ce8973004616048778107037e440a879c8b91aca43cc58e51339172237c5488a831cd244ae33e8b26a2531e343c987ef08ed2e865d08e689b7b0d1c6de512797420c12717c83f091238bc69c4cdd88e6171a4b3c5850ba9085e05089670d8a1b2c35f83a111720b7489483d70676449c10b8a871502269c4d989bb060a0cc41b98045015a337453d512991720b741a3912b0d7e0f5c89449678142259c45c91329caf39a472b8710a29b19b47344967814240bc5488a83117218dc2d183d70676259a8a5c33b0609278e6ac89e2a29318243f18f32a28f24445bf51458c2e3cca8a1c35f14c321f4530512d8af61752530c62b14c1443e0de8e6aa1d3184c5d74a6590fa299286dc6bf205d40b63a5898081432dfc0618911014140867fa866299ff154c2874515a1b61972061c0c321d22b3419d8b59074222e416e851507ae2ca467f867d1cd22a044dd8c8106e60dc446e902d11bd14565ac8acd074222e416e910f1696408435f8d651cd20f6c1ec8a8715022a244d389d1190228c4624830520c606fc28a912ca1d343a45ab502d855a40b2874d02b18e6030c45c83d711be3414365888f1172085c1d08a71150639a434090e8944b19f4512510f91720f5c10b85a311720f5c88751418f2628cc40e513782a60cc27d4c66f226d030e0618b7d15962a4c1a48fa88187030c5ab513d8ede21e289bc0ff0c81030e45c80c31fd9436e0b88662a18b1c5c28e87129c071f84009913688a304ec02c80948187030c5be421b82761722061c6c50d7e1ae410d85a3117211445678b3d01862d32228ce030696223c53886bf04360f5c5a489bd0d7222e416e86971b6e03f42284e039c06086a85bc2dd2281380e35f8b490d8a1ae416e85911c062b3c5598b3d06923c0c3058a6f17760f5c812833103f602745b888850bf9380e35c86971b6e03f445c902b111e29c44de8e031e2d11467018372860307ec5b6421b84362d5a153c7e51a45086e10d90a915960a9c59388b911be42dc89e8b4b0cfe19ec22842a7964e0a9c5be421b8602086c817494d9066436a228c077068e22e446f83d907b6236c16e8dc5221629c464889a5060e07240df8451128634e441d90c5129945061cf8f7ca05f22e47f6421b8cce0b7435c86c504362b3455e8abf0b2e197c07e86c90d9622e41eb88dd228240bc4df514186f20dcc14182ad20f62e8a180c8b91fda0b7436586c90d8a086c5668abd2056223c1eb8bb121c229c45378c91134a2eec82190251f0601dc6e38ba3060e066c877421b84362c9c31b8b7d0d921b2c22883d90601086e593863716fa0f5c10d513d9172237c1ec83db227a2df289fc1bf060d44f645c8dc508a229e451890d89ba30b741cf8dd0860301dc1a388b905ba371453889a506020c1a228c077068e0b746e2910b14e232444d28307037e114286dc25110310a9e45c88df07b20f6c885913d1e0629e451882a684370d2445c90db043544f61a4888f18224162885c349221544ee1d1828506e144e61ed83d9174544de68d8547097d44d604e833920ef0b8c83b40a181422b927bac8df07b20f6c463871121b20e8c28f8bce977f1f5c0fd8bbf111902860508b808eff19f47ba40a196ae1dfc1b280a11fc644ce1eb8d65169144b686c87132077251c097903a8a2b44ac0368514a023163c2e345158d7e43643888ba3123e247428a85890c7d36763e6878c9acb19b435f8e691aca237a67fc67d1cd22a1c540892b1902223c6ce88de94f705640258106944b372c734477f8efe2e02511c1630d862e8a50fc74b0fa61e023bfc77f16ad26a616e83a11cd214946388689025a04d41b9880b860a269c4df46898d122494511475d99520c12029c52505ba0e843448a1f144a288c4b6802920c60a1441489a3135a0ddc53d8107111a000400180530fae1d744a9477f901618dc16e80a107420d947f183d7225a2af42c889a9067233fc46f8a931522269c4958a83137a39a47c3837306e2199c34080fd04a20a1449f895913121dfc566901122630cf454c50118b22188c45385c50b8221b4438887d10fe404403580851b6e198c007913106111dfe1a5888b050a44cc03e8309033a1dfa899c001008a0c243bfc77f039d33fe19c86c5157e40ac6668acc93530b741d082171352237c5498a91134e2a0c4de8ef1060a39a41b98371050206740228681127e250c4928989133a25cc0e78107104200cc12f49a9842e0b741d086cb0d9226a45438a81134e26ec640830506e60dc446e804519fd26a63628abf0d921b2c35c821705ba0e8473486670d021c34874888f159a21fc3048efd215a170474c806b0f9a112c24084c5060a2aec4d489e9097543a616e8a7114de26944de8c811de20dc446e828f21d144b61b28fe3067644b2898c555037a1c1c897c1bb00720842896c217221d259e10b8966a24f449c10bc2dd0742085a887c63705ba0e848878a871502269c4dd8c81060a0dcc46f80450d96041c4b88959225201f2887c63712cf0b741d08e690d0231c489388df15262a4454b8967134e26f4518830506e6247c4928045221e27e44ad803502b2054403e8717019e004c2b350f38676) (ReplayFast.packedGroup 6 0x19041e880fd0725271e1d68925138d48fe3a58ef6a21718a4885523d86360fcc18e4a25867e289291dc9b90665470e2be91c2a4730ff43a0523786be30fa91ac86f11f144263639108a46702ac2eb5231924a271c1d5522f8df219728e1c077238548b64a98a6ea4570ed41c85229878a0c72913c3af0721489615d82d69eff22e41ed8f7e9a9b244c6a65223920a23e228ec51b0a3a3842910c137026637fa90fc6150bf948760e190eea43720cc4705219870209d290bc87107ce243490ac6e311f9484e6f38ca6a4230f747c188dca41f09c440c4779992228643bc85aaa41b05fc38c520b82ee05c41ca52098c1e481e48a8d16930b42fc4c281cca40b1d3c3a88bcc935707244d58306a32f1164620830710ca465a901ca070b65480630b91ff86c2229a8fec87110ee471e37491c6a3f720b48fcc74f0ea22f0a781cf03019947de3a1889d0e7d382e2bd80771c16381a8faca19141a381a8f9c7e9095147c61f391ef921623f28f6c7a7014a42728f5cbeb0396070c03c91e988b6114c5e151e792a62a028f2c9111195478e3a98eb6a3c31554331518d8c0a46328a7c1fb0eaa453c19951df81220c628eec5d923b73ad43d349e38916004c6ed89e3097d4766246848f1749475e1e583cd0061310e46688cb07960f3462151d5919a232c3c6814b1ae12fbe4dc886a93d715f4842489b9136112c16d887d16e621fc59f833917de2da41af8ab5014e0d744f58ad1163207ec2398333165a26c42bd8077192216ba4f5c87f167e21f45b9848b1136112c16d833906be0d7455a8ad1014e07ec3ec8013066627ac25e51d38af601dc50385ae97df0ce443e887f167e226c225835d17dd474621b84b0a39b1b0c80a4bef96e61d2c3b982db15a207ec0e487d3143e28e45208c45177624c46f287a30666087c245848f1f0602ac053918491370d7c44d49a397de26c244dc86f11362ad48e6887f167e029c16d887d16e60ce48e889a317760ccc0fd835d15a1474616d889910da0ce418381bd0f222da41ae81c915a1473e1c982970731473603580770b8e2cb212ec1650e7d068615481a104b9472e43383029783070c5e051c98ea20b7c50c51b3923e46ca8e3cdaf0bf147165dd895306620cbc3aa809f01462e9a8e1c3a10ce632561828c950b5947061a88d44a37f220c37d8851120146f6485904ea37724347c551b982da02da8dbc769236b1dac00751b38a8a058c5d151b186620abc19951af80da0b8418251ad8b8a171c0a58cf2a3131fcc00d84e6a2af1e24299511788de44ca885c19501f5435e3698d38a19b17fc2ac8d3aa197156c69d50b38afa1902831c057012931c641987cd1d65313e0298aca982301dc6e28a5398220c12140c19d0502097a4d4c4930bb126660cf81ce842f15ec2eb8e1f111d014e8c49155042e014a156c9152089085e62783d7042e18a430d8aaf164e0d1c1564217842e0cec156c3a111720b744cc8a871502269c4dd8c8118920c14831837106e6237468281bf00e20574156894b006e24844ce90d693330e8445c82dd1cd21a143438c711286247c5298999105e29d44d189bb19020dc41b988dd1a0a05741568ba2933322e416e863d134e43341828071222d18f645c89bf1526266210bc33b164e0e8445c82dd0e16085c5438a81134e26ec6408c49060a418c1b8837311ba34140df806b008a0574156894b006e24844a8899d1692097c31e90ca842f2c9c1d088b91cd226a4367821716713c0e4b58a14989f0e8445c82dd0e160f5c46f8a9315222a0c4de8e6922760dc41b9833b025a14944a18a53127e269c1d082dd14ea3124182882f037e0114404892121664334344421985360b5a029d18922aa08641d088b905ba1c2c5be8349189e3c0c8858a7114de2a0c4d289bd190239a485b85251286294c417805313330dc440288dc80a729c45418e6911720e8429289a5069242dc4de8c4f07b60f6482486d31332014a10cc21923113fb62e286671cd108665be9157069222e462483d71fda2a4c4d9892b204a086444651ab993a260a8d4c1950e81469e2a58570a34b3bf42e3869f2347131421b8478a34346845d149518b221a342e246db92a21b6a8d0d0f912a531b643e8c6ca33f10fc2a984a8a33b1d043a3854f0ae1466e5238a0f22f146663ad8920a32f32542d751958c36229a8c9ca2722a946460e4821e9b4301dc6d0518f82a6060a8c6c58f0b89462e23a8570a313460c8aa51878d22232a02ac57d05ba01c40818054a30b251c00bc935002d460e5138b7e8547088c10f82a30599460634886df0e8145fe01489faa0b71d7c82d42a78ebe0a9a8bec0770b5d45ee30c868d0b2244625d7c60d175d45e624591778f4221942ea51758d060e944635173945e3b6c84b8dce9ddb283c5018eed215d45c6110821f050e0b328b7c761171945b60628220a2d707ec81251698eae07d43d15167887245962948478a2c7197c8b0c4510b9145568aa8ae498af1f9462b515f8eb220ba892d1251cd1457649c893ea2b715f42d551598eb224828abcc111e05120e2418966a2ab008c5c0515388e644ca8a8c75b229f02a449051338b1e181c2e0511b808602b2881c60b0b8943ce15282209017164434b85c48c730f545d1402380462d5a0d3c1a72235085e16e86670c723bf41b9806b1015030e3158a348047)))) (q (q (q (ReplayFast.packedGroup 6 0x349a86bc8b721ad0ac644282b0a0171dac8054f1791723c5a772c76f1dc94a5e43d9296a587211c961489b90f6226a0d3c285034d414e3b19052a1eb0af487a537d8aa64df290cc1b724314b360d692cca373017c8dc4d959b2a00fa9f8c08500d14fa633e889314e2324454193e8a7df2cac5c390f716794fb60f38792a7d7032c4b58a08a7d3231c43085aa91a30ed446853e788961e529f2c4730b914f8e1718332a7c30b8c93a53df80d60c629eec67d212638429edc00903ba3c229ecc06b0b654f5e1798878a7ab220c9e9c58f10f14f462cb865ca79f1afc3368710a79b0cfc18253cb80da0c1a9e4c31110f14f1e2ed8c5f1a514f16004809499df004c6778e48a78701dc19e8304a7831b2469c53bf81224ef61aa831a973312a45cc53bb83c64ee61a78316a76f220443c53b5836a08329d9c5d11c0d4ec691d8a4ca75f1f8c43e88a8a75b21ec4859044a75706b40f453a98c4217129d3c06b063d31f62cb8c7ca74b002404c53a386aa18840488fa6a7430f9c47d539f801206ac784539d801a11f29cdc2db06654e661da88d2a72f21047e682af270d4e5629189c6a727172c2e2859308f1430e19d90c29f570b6c7d55391801602529c7d04f016d4e3672d88dca717269418553898a4a147c38c53878e961e8a9c2c1ab03d14e0e0538a93141e42ba9c0c8970b814dfe127824d035607b29bec43f09554dee2cd8878a6f3466c5495377814e29ca9bac5830d9e37029b9c00902354dc646f936f82be175a9b6c57b1d414dae34388c6a6d31a1422a85aaa6cf03ec07c805701314d965d387a6a6c71e2c3c9823d0ff94d863f188a4a6bf1de422f535d8b3a21e2514ca3322511b764938a290db933ee6ac8c8119f5300e2cf8c02a6b7077418e535990823f329abca931406424c2d553558a1619729a9c01901a14d460be8712a69f110c255534d888612c29a5c3c511a5304e4458c130f014d2608c8396a68f02143195345825e4d0e8bf8566a683292454a8df49d7315ec75c533f887a11f299ec1190cc54cee21e8478a673286499bc9b117f9417e2c1905f2529301e0318c06a27f0b7c89f533586b603e2999c1f10f8d4cc63af90928f9321b43e4532f87a2237a996c0f901f6015c05e532b8ace1c5a994c0910b894c9e27491d109d54c9623588170ab61122991c3bb1e6d4ac644092b08ba321a42e85165973a4592990cb031db22bea98fc1491b5a4c760058096a6370bb418b83b9876e0ee401853198f9a351a98bc6c511b617542a38492a62b21b440c53138fd6323a988c87107260e640a58297006147b66228d5922ee17542ed883f10ca16142c391eca2ef31146ac91769427284c54b530b8b1e4c2a987c7650f254c362cf86f5022a197a985c6090b8142c62c490b0a61304e408e5307942e22dc31f90b311be150c0ad804502520acc4a0894b174625cc49090f9020a0ba450c5305877a2332838c6470c7e056c0969070a60715f45cf530184121f0a97fd0970e221c4c2b18131179d4bf624c87c6a5f70fac47e52f9920e214c1f488faa5ef242c670520990fe482297ac68d23194bce17792f185e2003a977c02914aa20ba976c77b239535f61eb8bb1065e20cc6be52eb8116024c08e51e18b2247846db523f85b648fa974c14701294b9e972832f066207ec0538aaaa5cb2cd48b58af0a5c7135c6d652e1917e286296fc31b00ba3c224b3c42912cd4b760a5813f072947ae8f58dfea5b722dc36788daa5b3188404a52d78a52143290cc29724314b5609e811aa5a709f414f52d188ea1722967c1490d5e16fc2dd84e2a59b0a5413a52cb852a0c72964c4591d414b1e0a08420a58b05140cb4f0f867e0b6c787888ca5871d9c44087caa58322143e552bf8d8a1c425e0c45b08a62f02145c74b0382373414552bd8bb215142eb428ba13a2e8c10e828b123d37360fc90ed0f45071e2eb8dcd019507060e381c117854aee0e182df060d4ae63128a7e9aeb35d42d752b78af64ad603b8c9897432e8462452b38ece212c90752b1908e23ea64cc7df08b232648cb52af8c4a228a956c48b2557160c35d85d48da31bd42fe40a5814a1b4485752a98daa237a953c6d71a714a961628f18a547245c20f529d8b064a728cbc1c9232e219c62052a1906a3b1a227c44f0e9e1e0294fc56109c94a7636785d6a537346c2b45299926a005294bc61b1212229a94ac8b70d9e237a949c5830d76175a948c7cd14bd4a3e2ad88fea51b19f4708528b92222292944c65d250f157440b5285909a1bdc480528382aa055c46f5281915e231a93fc18d0e7d49f61738581143149ee29c85688a771c6429d8566a4f311345e14dcd82f6373293bc3bb063949d64578a62a4e719cc45888c6a4e3220c43c526f8afa19cc2d6526d87da0e42935c67d1cd140463059010a4d315143d0526784e20fb41cc5187921e461a88ac1c52229499636b84870ba9498e07b80fb24c3059c05e525f8fd622a292ec8df1a0a1b6a92dc8bb0ea6260a503c077140e372292cc90f119538562be8dc90d9e38524d5c0771355495e5068a0f1506285c54988c7073649024d7c0cd135e0cca92ac1fb24a7122c7b7519783921f7c8cb5251841a1f2a927c83b128d49361ef833102c2237a925c045020949261ef80a30661491e70f85d8a48b1a5c921c5910b91490635f88b711be) (ReplayFast.packedGroup 6 0x3a742fe84a72ac302cc01f555f81224042aaec7cb0f8a1d7c3ff555b8ebe1f9c3e1500f81fe403aaaccdb909c9555e0588068aaab25b4082555388da55463b1878aa87f181ca1f554f832e108aaa6c5c71e0e0252aa5c7210e3a1702911c6ed244555261698244a94b2144a525547894a003aaa2c7e70f8d550e25287caaa8315c43a3553f8aba05dc612553d8aa2138aa9dd1b70f9554e64258849007d54de4c4893eaa6b142ca305533894e00fa878c66721e149ee25e927b098154c601884750b8154be01681410ae21cfaa96c02b03d154ae4108b109a1f0d3400988931a1e0332629c34d0026314aa94c29905ad549e30e946f0b8954960ee831aaa472144429803eaa430c6c18c8a6922ae30daa8fc0210c5a03daa8ec1e50f25546e24d86008e77008407b80f10e7618b2a26c6e528995466177800eaa2f1f3ca8ac33f1121544e2bd8ef6aa230adc16b550f9036205c0dc8274a49f20f4927550d87d623ea923c57b248e222a79dc08d0631180679d8600aa1719cc32255098afa19a46534bd597aa197aa83c5911b6e2f5632e811117a954164d989810eaa3a32a81c59f001d35b66b68d6f0c561feaa80c87f0c123a62a7fc3bd1f1953f645e88bb15e50dd61bc837505d20bac1d283a3178553ee43e87e925153abe41a8eaf1bd953e60ea831698cb243c63254f7989e2b62a7ac91119b541be3e1906f0f8d53ce0ee8792a9e3163c59c54ef803a138aa76c26f007d53ae437923511f653a60bb86ed2869539e4838cdaa9cb234c1fc88caa9c721dc0ec83cb063953860d98279007a40343e587c30fca12a2a6fc86f29bb214c47d4c6ba9ba0f2c1e68c6aa9bb21dc18e85b511a5536e1cb816f023953663369240a9af0ecca6ac3b10061534e5ed88d2a9a313c45e74c6b90e631aaa67c8731031533646683bd0d4d532e437887310a224042ac87caa99323746828dbaa98f2a44a62c9bd1e2d530e1338390a98323ec47e82c1297f157401f54bd86720c6c8154c7b8c6e36cc63d54bb90e621b45d754b9810a4ea2a5bd4b7158a1f5c5af54b78f9e1f7456354b596ce1f7456754b396b219a45a554b1852248c2a57c57b245a223aa56c57f0b022e9aa55c90719c952a60e594a785220c0aa52c49d0f89528e38e86aca9431a6434a8030a93f21dc2c98595293b0c6c0ea800ea93702440a1814523be21dc2e25499853a07b2a4bc13d023952563b18765001d524e37c803ea92321b45c6548f8e821d142978570a91b166c05b548b98e64a52a44c08d06a23f5aa43c88b14f228c45378c8114e22a0c362857b0cfa37d44568f870e2636fc86c88df25060acc73f54858fd21394270862b0039520e7d8803ea90317e43018615016d51fe2ce803117ba13fc32e547d8aae51ee2cb866518fa1974a3cc13f28193e466e685fd0b1e166c04b4dcd80ae02da68cc3ed07220b044804c4582ee3e42520c4890ac612fa144c33b03f61f4c3a581c90f0228e45208c45177624c44d693870f4e0cbc1998dcd043a0c0c183854702be0a2409989471a3151de43888750f8e3f6ca3ac2c5041951ce005800908fa00bc0f654718b8a172430c8478a8df1a7c3518030a8db2384a35ce3d270d51a634a8662a8cf51945c388b1169d519645688b71699518e5bf88ad1701518640e8817058209d2a2ec81728ba206aa2fc86d11e6205aa2ec76f057e09d2a2dcafd117e2d22a2cc1490631515e4888da2a4bf21f492f4ee190f63b82a2ac1fb0fb21e9aa29ceb50bb551462a9843f0a19513e006850704ed513628180310d26042c32f4c5d8fda3172a25c1d720195126179800ea88f214c480540d82da5032a22c7e50f85510e09c8742a88309ac40c543f893617e2a1ec177283d50ee0ca8744a497191431f815d249550e63a68b9ea86f0faca1ac3e9007d50ce05a800ea86305cc03453438cfa1b14715857b115a2a4c5488a971406283c5418a311c2237fc2ea88c7257e116c099848f105a4d0aa17c3611f4d50b65488bb0a8570f5c1718336a8534554569405180a20412a13c2070495509630785f8a847286454888e2a8431b6446f815f0bb9507e370803ea83b32044e888df11b618fc15985431b75506e05391dca833142c254541785c62b4aa0ac52b0a1d504e57b81c915715046332865d027e046aa07c02b0d6d503602f811aa38723f48e188f896831f44589477f8efe2c7c3398b40899b02c404c80fa898f131c2668532a817501c332865d027e502629786b6a80f152c2938572a80b36e4332865d027e14c435b5403816617f2a00c2bf10314ffe37d93fd909a23e29fdc84f11f54fe61638858838f0b6c2bd80a700ee0cf45fe89b1136e32444b489fd0b5a199c0e349a393462ff29fbc4b127eb139c274852d08f94c9640b8ff0a38705cc61851978036093a80cc2c5007d35f61718d7c80a7085402949ab868e26aa608c34b1821313e46b8c4e80470be40114e0b8eda470a42bc2db1c15215643690188f9304ec01847c58f921f12358c855007a215a356c6ad005a1ac288ec8ad2239014e46b80528fbf1f7c8cb49ab8fbe26aa627c2f9189d44ee459913a9acb22cc6b2402391ae008a83ac8b520e9470e27c9324a2eb0b748e14e0b867a382a82ac8b322e93ea645f8fa8886b10d482a50a1917642829f9c55d200937de3a98df6a03321cc80c4d279106)) (q (ReplayFast.packedGroup 6 0x44860de83d10f9a4484b21cfe32bff57fc5c355f38f9a44866ef95f3182644845b4564194722ffc6408a7711be22345c2563f8012046c33088ef119656b2b1ec00d08f611dc3b28789005a14a4b1cd6392c7705dc0b78660ac73002401f8d1f02360afc3318877037558de01d9635807a0fc2b19c1d90061581e09d811a86fb00ec1be803d2c0e0fc2b18c7f12c5f455457e560983aa06ea6f8cb3f16e637c458c5607ac0e16441be803d0076002437b8bb50cba478427d85530aae046c015813b027a04e413c96092c5b135c2e2562985ba350ab04c591001a112c23c87650f121714b04961d2c5221ec44e88f8ac531f343fe962910e206d447c840307fe58ae122892d80222df45b68b131672122c496562990f206ec4748233045e1092b0ec8810f9606d443c560998fa4f543058db4ac0f0df401e803b001a112c3e696070eca1e24b0484fb0aa614242ab8555225211dc26b84db0fca1fcc1f896152c3935d66ba888aac4f03dc07c8141013158963a987a2ac3b002405e82112c3a21dc43882ef0cbe23e47b083ff01ee586ab11cb272c4315ec59c561f964a1d4c591561d801206ec13c802b052e046c32f923507fe101499683172c372df4b0ccb39111629c46489617964e2b946788aaeac2b165c74e560986fa00f401d960907e1584e65188d2ac23577c8aa960f95e215ec577560d89ae13142fc560b9b822cdab04d6070f121d941be803d0076003400486f72c06197408d8877005a00ac23b84c509aa1f943f9855f109a09e4af0560786fa00f401d800d001211f46dc802d0236580c1f85605922256b2aded5bd1641580e37b8660ac0340ac44655ff915a22d45bc55fd86a2477aaf9cb7716ca20845c151219bbe57ccafd8c1322422ddaafdcb61106a2d7aafcc8df1526280c495888b16522d64afbc67d0b5557765c28b87165a57745ae55f591162dbaaf9c8dd152628f4495878111162d92adbd5b716e13fce7f98b86abe3304c5b355b796a62dbc5918ae1290e2cd2ad9c31d2382025a1bec2f3007a56dc1be91e10b220e2ca3695b30eca1e24af7c7f12bc156ce1be91e106fe234cad985552b6157b61ab94f8abd70d5c18b55b385e656dc1be859128da47841bf88d302220e2c1b2800d0012112c32e84fb0aa6142423c80312a02135c26d87f50b8a56cc0ec8ff105132d9c5b88acf15d20b6c14455e9970e2cf43628b5aab8f571c59955e796a61b1459a55e597022ce43628b56ab6700ec14f83fb08023f1c9968094a8db1dac613437dab6e0f9c01e800d06fa1d943f787890fc61fc423b95b30a521bc4772946d0af21ae43f787e30f9a478e59c8b8116da2dd4841883523c5578e5c08b6d1d5e2dd2ae2c3d12b962ce45c088df1526283c2eb80a7155d420e8418b6ca8db0bcc331838b2bc10df6adb83e705e600341e887cd08fa36e423d802f0a5a3b9426287e90fea576435c95c510e63fc45bf8d3511a607bc1be81bb03e22e045b68b7516c620d4a364ddf9bbe2d843a98b5eabc308440dd55dbabc22cfaae5c8ad115e2deaadbc2f32b961d943c495b723c21644239847507160dfc0888879037600c43db829f2ba30b543fe55b7ab961e243b283e705e600ec22587cd2b6e1bc42ac85550dc215749cc95d12bbe15e4adf55d18fca18b435c876505e60f443e687e70042574443786570f9606cc1cb83f707e60ebc1cd83b5265a2b94aed8b3d1656215c55955db967256bc64895e1115a575e84788deaba30bcc43c86630f6e0e2c0dd55b7ab961d941f3844b0f9a56dcaeb95b309ae13543f295db0af25744aefd5df16fd57865ae928d1659577e5938b7d16ae577633e8ea0abb70bccadf55d99dca1ac42af55b3abae1e243b283e705e6003423b95b30a523b9433086b107161ed40dd55d78f121d94179803d001a165c43c865d0cbe221427d838b08ee57560dd87f30421574639e84050e7d572eae591e106fe574428495c0aba72cec3628b58aba3572c8f0837f11a656c2ae7ca5f11bd57363b581d910f21edc0dd55cb9b723b94ae4d3992b59571e3628b50ab8b3b9433195c386fe570646995acab7f221c43c55bd8cfa2d42addc317063a0d5404b55b98e9a304aadbd5b509f6534aadac66106fe234aad9c7890eca0bcc00684770a5214b4330855f071612b43dc81baab633b94ad655af936229c44458ab11f562cea692c8811a4956b67f88b7eab571b940b4873e89a7134c2968476ab530bb422851c5910a17fa85dd1c512a60f7485d55a783f63762ad2c6f5007d568e28f94b0ab430a445e7559f8a06205aacec16d00be02f2acdc50f0cb956665b88673168931a6245857b097631a44c15597805a00bc1e7559581f63f140104c7f8f9e31fc9c353558b3a4d5231cc3d30c71564e0f1834f063d564617782f315d60e84581558f86963452ac6c1f910721e8aac5c52d0a621d1a93bc2ed24ed562650689b12765561e2c891e11df2198a3aec5c900d61d72ac2d165102d560e70885ab0afa2cbaac0c46309ca149c224557f806230dc79d557d83aa509aabdc269103931fe63f8890aaf314c461b42eb85d6254aabbc847120155d69798878aae721d418d55458ebe081caa255718ebe1f043e587e7041955be2cd80b50c0555b63b388471a4555ae17882ef2a8d55a60f187e70f19559ea78860b265155960ef831eaac7) (ReplayFast.packedGroup 6 0x595c1f8837d11d259a4b2b91650b222ed401f55c38b22197432f91672cb258b28b2c37d11d259a4b2b8591089600f416382bf057250047b08b9d22ca1d2443687670a06003c26b84db098a1354a5c85c52cb2022c02b80891b6e315401886b907d21c1cae187f503d60a7c48a9662ab8716442e2961301160ae416183d10f9a570c3fc8245037a2df4b358a932c82593c46f564196062e1c4599640acd728f44958781111a0d14554564196d25a0cb208780acd336e4b1d8f61007e2f8432e93f30aba4cfc017945cacc300bca304f61858e408ca2e48e991d24e641be966111d23d84ae2c46d2b0e3f7608c800e9ec30df4b30878911d259acb4787832d4a1fc43f780212d3a4cf4b348fc7001e167401f967f0cc61ae43788fdd07123d845bf88791132225c07b96232b895a961be96610f1223a4b35968f07a21f341f391212d2e1ae4a729685001e1674235866307160dfc08883892b6600c414f82d516fa5a945c0569798062f7cb3fcc032d0a1972b35c03d057e0ae45f08ef9267a198c007837f022211acb4b54e5807e155499ec59f267923a6a72968f2cc21e241be88e92d5e11b42c8847308ea59ac3f183f1007a003c77c84ab2d6a5aecb5e87070c3659fab5ecefd10fe182402b85fead775a04b5cc61b2c615adeb529646ad6b30dc729c2f11ca55ace9508af905ba0e8431e56af91d25a3cb3087890f060df43e683f1007a2f8477c966b0fc61fc4b5788710cc6596491e96acad5f5abcb5686b92d1e0fc401e8ef917c2400c1e8844b06a65a8c1cd8c3708d6003c178923d00d65acc36f8b271702237c5498a032c4616bab59cb8111be2a4c5488a4715062d5c89596b196f22dc476c8acea25744ac46356af97c25a1ab56d68b17015aae30185f90c2e46e2b35c8e92d1e0fc401e8ef906fa2f841e8966b0cb95aa680196a794de320446f8b80acd71ae4801966aad4b58e446f56a3863e596433156a18d72400cb36569f81c20912990caf926422ae2b23cb0305c6591a91cc3ff24715a76294843908ed5a6e445969995fe2e146278ae691d359843c4837d08961f341f4827d11d2164423984752b0e5a64440888310f623d4109865d2d0a043c01887fd05aa0a7c1f9962aad335a3c1f496610f060df4b4c48e987d2400cb4787890f060f4422587cd17c25a6c4388881110621ec47a88e90cba197c77c85290872152c07e965908ee135c3f9873d16fa2dfca5e888b14e229bc64889bd177630e45ab92e5251a2bbcb148ad6a5cb4b9455f561b81e6586ab4dd68f2d332fc4b435697853e00c2b4acb01170e313c57454f7a9ee2bc2b49cb8516ee2c5459d8b6f2542122c71e8df6ad23583c5788e0715395a3e01d8ef92c755a3652f964cad172b946278afcad134554581568790f2197c32e80652d0b10e40075413a8262b4ab40c5912d021982b41c33f15d55a06b2c85c4acff1714b3ed6592b0d59ee2629679886e12a2b3bc3550631582e6408d5911be218445a8b112c162daab3ac7eb10fa4942b39c9b31bad59c644a8878acdf596cb36c3d12cd71f34aeb5669807e599e37b8be10cb959960bb83f0acc356b4b308da2acc70fdc3a3566187f2234ab2fd2d511a5597609e940cacb7596c45c88b515f5596e58188bd16f5575eaeb8b80ab870ffcae1565980b2581aa9dd1c5110a017ca9d5003a0062c0445e8b78aca3229cae1c3fd0e8d56ae26a852d08fd4086262843708f50df61be90212cae00fcad5964b2ca2570ab25c7650f12592aae1d5ab2042570cac3565583b20a7ab1cca9312565802ad5c37d2042595c01f82b9057e0b1cad587650f122064b2a8ef92b0e58e407e813d0272234cb2c889d1142109292acb6d15962c4c55792551671596668f803f057e1d940dd82c705de0b6440c87cd2cb1178e2f184a8acb30f445bf900315fa2df4572888b21be350ab2bc17702de36dab2ac59100121714b039586ab5756acb28c76f280156ae01c90210b22003400495870236581c016962d08f140861be800d204256ac3b287891836592c01f811702ee198477c850304e611dc40c87e510b9592e17982c32c7f09b40dd55f387de00faad5d02106fa00342258db908f61314ad581772b6b0f8c01f55ab9dca0bcc1e887cd2b6a198432e8117071621cc437803f1a3e0b1c1f681bb201606f4ad587f51fe6377caf9963d958a2d7c5b092a12bff38f476c55f38f0228e464095cb96da4a845ba55ababe64486ae595fea0430034004912110e61e0c23e8db9005a408432e512186fa58f426a84c509ae112c3e691210f121f943f984710fde58fc77c9401007e56ac0bb9401007e05bc0b4817307a2180432f857910ee592c42e881904d200c4b0995dd2c9e59345498a0312565944b29d1552c022bfab28cc37062e053419c806b112616bc594564f9fc622e4580564dabca237ab25d401206559265df8a98ac872bfc5778c11153950061639400ac7f0f44b1c963f0d7205dca9f803f1a3e205c15f81bb10ee0b641778663027a234c1f496432c8e237c549892b2c022b3457f805315cd591e5688b8515d60d245688b73177e2e12b1fc661021600fc68f82bf037621dc32e512186fa58f426284d7001a112c23e8db92c7600b4b1c802f001200fc08d82c70cc2205cb1f866310de165c805870722421fd490381eea2434484b22c9131195))) (q (q (ReplayFast.packedGroup 6 0x56562ce9594ad67071cb30878306fa5acc3279037102d5acea00853107d645ac35b813f2cdb1994284803eacaf0d0c5df52f190f23f9497855958016142cb2b4da39b5a4b8c2629614838f59843c4837d0a62199c1e8844b038e05dcaca846d2e0a59b43f187f11b465b2c37086930d2200fc01882bf05720a7c61b96b2ad9705dcb654da382ee1b7c6d19708ae172b445758dbd15695c263f886b70292052cb17970786a60c7ab36d7052cb6071c35c966cad4f5a9c44556a98d2600c2b50c177110a1bc468f803f058e1f2aacac1c702ee0df432496610f065aa434684730b7e16e4b8296a10fc65b2c0bb887f0de221e425585ff1b6a0d7c82784052b295a86b82837d2d521a5cb5081c6ae0b071c0bb86f728695c0e5be970191165bfe5388a832dfb2dfcb67d6f515f95aa60e3817706fa59843c487830a621f346d691290fca1fccb6796a91b472f741f88da31946100c15f829ead531ae41e887cd2df65aa4b4d56fb8c925be497995beadf31b7c35b96f7a5e65462b67c6490cce112c47a887922d61bcc5be96e9111629c46488a8325e65bd45958e111679071e1be81c700161674b6756b3ad2a5b5c5c094f71c2227fc5018c81150e2b94b7a96b315f558d6592963516595bd67348ae4ade75a64b77cb812dd253dc627936d15ad480e57f8ae70742480ab5fca0312565afa901cb2915fe2b345588ae700ee0d1c16e9202ad9b5b344638b0116562e0c5748ab305ba3042b66ca87150224ac640888b11ba2e12b52cb2b26da2cf2b1ad2a1164554660a4814b0639071eb30878906fa071c34685bf2d9a5464b529630aa331a5c34690030b721a64239859107a21f34a8c8b7d2c6e12acb1a96e3ad1a2e02a8cc68d0b7e1e2429887e72c5e5ad4a8c923cad9b0df40e385b90d32598423985910f065b24b6696e32c2a5bbc43d88791d86199477c85572de3242c47c56efad9a0df4a5086970b7e598423987890a62199c1e8844b0f9a1ff41f496e716fa222c49682d5200629c45378a8317762dfc463839b053e09f40d9824506720d6c57282db1cd20cc457880a715395b9e61b9592ad9b16441be94a12cc21e243c1888110f20fa4b668d2508060fe414f81b704f95b8e2c884ad26fa4f547618664838f59843c4878306fa14c4333844b0f9a36b49719129098a13543f287f3038e5b9c5ee86910d3a5b8c6d18ca308060ffc14f96ed062e0afc177827caddb5a648aa96e995de583c75056e78a620f44b7481490d6e5bacb738c37062e016ca8c56eb87fa0ffc3a256e987a25a94b73d68b2c8d5a96b52923cadc7165cb1a56a5ad4a5462b6fc1bb001d5b5e5778b2d189e2b5a0e3c1c722d7241c6d14d739ae638420e3c53122525854b6f8693038e45ac2cf809728772434a1d516bad9259643328ef90aae24343a288f9032a0ff41fb8871062e026a0e3c5312c2a5b7c34980310cce400c1e8844b16fe0fa4486874507fa065420083f7063e0a7c13e81b722d62ca459d8ae7038e2ac28b5d4bd2c0245ac5388a6f19222eecb6b516b918e45ac54356dfa00614c433383d108961adc5be8149027e052c5bf888b14e229bc6488a831776231cb6b831d10ee0bbc17896ddad0a1992b6bd02b25ca384457283a115dd5a96178923cacdf00240dd80bd05de586ab30d66f06fa59843258f6102ee0fc40bb8bf0acc35b5cb37837d2cc2135c26d96a50b221a342df94a108ca5b7cb7187f52dba00ec01c817302de5abc864800f00d20bc4b1756dda94216441f882c72802432443696dd06be4114202932cadc71a3434b83d10f9a42045378c812dc62c04b72cb5b167a35dc5c356e394de32047f1964d17015b867f2962e9f7b09a401f876f1f795b76b6e83f0adbf0df4b37966109aa14c48d183eb07d25b6e5e896daadbb50047b0800f017621d43298068adb73eb401f56d9977e2ae28b5c9b31256223457f8acd22d62dbab30c5312cc211fab6bc37d0a62468c2cb96d911061bcc2fc84d72dad5b66b37837d2db205dc3258f6107e15b662cb966f06fa14c48d196d709ae17e4300886d02e650041f856d78b2e14c423f91670d3216e4b6856d5986e0c62b69cc37063d59862c891672cc211e2b1ad6d10c023be40b99634ada31804a068664ad9f10e4b2b56cd807e5b2601d816f1df21992b37c37d2cde5b1634b95acacdf0df42988db9204236a499f847f0016167426b88e92b5a1a4433281772d8a59bcb6496cbac6a1c1ab64c87f0bfe21e46da96c79222413ab37d6c50d7259bab62c59d001a002c47788f5119a5b0e8eb8eb0ad7f222c5948e1116755a966d4859d1b725986005965791d219928b2cb2b167a4db45c148e9827e05bc08d437d86fa23a48b296610f065004b52846d2cae5aeca72800ead4b23a4b308783280245941be96bf02ee5394b528467001d5a96b5f916511d25a74b5256c187720c72b30d6612cae4594b5f96c129ca23a41be96c308ca003ab61d1672d495b061f19164ad7f4594474837d2d7b4d54b5dcc03001d59868b288e91b725984b52d53f2d495abe3f4885cad4b205c40d88730716198ab30c65d0cc221cc1c5881ca2cb23a48b2878328025984b47c1772cd34fcc01f566382ee00fab30c8e922ca1e0ca00837d26aa59840078fbf8b3e3efc01f566182de003c2cf865eac835a74b308476a2cb45941be88e92cd2) (ReplayFast.packedGroup 6 0x58d443a876f2ba2192c3299501072e0e6c1dc8289170222b472d964caba3206c16396af0aba34f669e800e9d9b0fb41f78cfdac9200fa619c37d0a620dec0e383d118661e0c3c487f12252164434685bf0d2e5284b64964707ce448476683b117b221e467e887f0ca62b941cb8b8104ce59340078a9300d226cc04e82db06620cec5654cfd8b220f443f187f10d2e2f64a5083b10d1a44843f7857719fa507c57295d10c9a0e5c133800f00d202745c0964d152626cc16d833720fe592e0fd8acaaba31ac4a7bc55f007d507eb3295009d9b071c1bd837d0a6230cc3c1878922521644a5083e70b7e1a34b25970e99fb12b4255887f0de25a9a619c37d0a625b1423e43fb85da5b021bdc1c706fa14c433383d108961f34766859d087210dc21e94bf2d925a843c4846708da0dec5ee8691077a2334b8e803f0aee0feca7b8403053e30cc1c588790cca1ae437888872bae1f9c67e8b85116a2dda67ec86120563a849b388b516490fee5f888ed0abd0dee76696a108da119c3c481c70b3a52fcb64843d086e10e41be853108961f34b8b869300620f9c89095d116fa0fec443887907120dec332971d283d0fee00580bd0d2600c42ce87cd0fce008467e971d007e1b84b7686650e560e2c1c4829f2b660fecb13971aaddb1b84332855f07125bb2b8ec2bf05720a7a67ec66707a20dfc1dc86652056580435c8cfd26cd5c6eb008a7119225c66b0b8b38aba31b7c332838b06fe0e2414f8879110a5742b8bc59d07a21adc08886650d722fc489095d6ae2b199409f86b6ad43071c76694bf06fa5b14b5054bf887a10e42ce881d28022e741c5866502ee52fab50c37d0a6211fc26b95ab1d9a10f421b84390b3a071c333844b0f9a5b24ad68bdd077a5a84b8a86b126da0f8c01f86f10abd5c561f6803f0dee157c47688ccad431f34b50936d964e2ce49b68b7caddb1ec443c56a18b3a5a84b71c8850bf12fc61f68bf0ad4f19941c48878a9070cfc56f545f84d620729b3cb2d1ae62cfa766c1c706fa14c41e887cd25c64d9c2c8868d0b7e1a5ca50945f2906245cb8a87830f1211cc3f396352c8e4484b71964b07ca0ec416a829f18660e2c13388792dda084cb538ecd16f95a9e2128245258a036c9f8800e9d9b0ce44468a6f2d4e2eec35c8ae51d9a1802b25c7890f06071c1be8531007a0ae4b25800f186604640348e770bea21e2b8ac37d26ce517c2989483038e11e43f694a107621a5cad6826b2c6a1dbc43a9711a692003aa41c37d26ce1a5c346945f0b22071c1e887cd07c60f94b88878308e61ff4b8694832dc74484b718b7cae272cdc3628b54ae23071c1be936707ca0f8c34b87f9290656b2b64c1772d915c3e01e80392c961c1c73b800eae1b2214b7dcbd910f15bb69be85f10cc95b968dc8600ad830bcc0f55661967a2ba47d58ab2ac931bdc4268facac2b1bccb0a564785da5b029b3c37d25c6071c298844b0f9a36a46d687830f12136c26284d50fca1fcca2f96470d2600c49b39635a80209ac40c881d0a1221729b3c6910d26199c1e891212cc22df45bf902b2c0229c45378c911506320457288c72c6a2e0446f86b92dd659240ca9366ac9316cc17d80772c922aaab30c69126365becb7556479b5214c422594f72c8e15e443b859f0ca2193c32496612d1f3b9400756618d62577c2af8bdd077a0e5c15f83e5007d591eb2394012b5e5984284881d2d1b0e2c3325661a802217440c83871aa2221c3008173007d591e33383d12cc22f741de88cd08060f8c1f28c3310f2221cb23809d0c025996378803eac8f2df48159646acc30f445be902b0cce1adc48b802b029205140a5964707c6027416b80f306c61092b23d60114de32045dd96351d4221a419854f78a620bb4a8c931b0d6e0ffc6215305a60a2f72a2fc3e7038d48f6135829e98670e1c1bd829e91ef1bcc6d141c786fa14c4b3087830f12071ca0088f729ee4b8ca2f87e30fe21fbc89480210b221a342df83f102e605a4619923d01e6494e8aa8af515722c0c5698aed15f22bc454e81fb0d8a494aa7bd68f2b29517e47b81c72cc21e0ca00837d28be16443278dad102e1f94b1b885ca8bf0df447b81c72cc21e0ca0094f70d1a5994a2f54f786fa4b8c47b81c72cc21e0ca00866707a2112c3e68dad098a1f943f995af07e205cc300888725e2591cb6b969926da53dab29d4f7167d56be32588170aba2172971c5b925c5517e47b81c72cc21e0ca00878906fa199c1e8844b0f9a517c23985bf0b721a5ca50963707e205cc0b4923d2ca61f9c16a84ab10ba245c30088192d1a0a5c212835b2b5e2a0cb728a931256222cb848b82adcb5b945808b031fc65932b72ce692dc9594e01091552ca603cc5808af515fe2ae45818ad315da29dc5379013153a3f8c16d89e919022efc00984bd1a522be424091c515e148f6978887124795a365758ae72c9e5a32a2fc7830cce112c3e68dad25c613143f287f307e205cc30096ed110e4bc247bc1c72cc21e0c1be88f728bd5ace43d890b1a2d23de32588f7102d517e0e396610f060df429895952d661a4c018945f0b3e193c40e8269001d517e1f5945eae132bfc7348ae6a8bf5004a2f5705862e0c7c1788096ad670df40e396610f065004b5985910d320faca2fd66d10f2517c284943699af335c445566d9d8659b2b65c8812ae9)) (q (ReplayFast.packedGroup 6 0x4b2e1e2962e91870974a5f96a70dee220497c803e84bb112cad6825d10e616442cf8da908fa11ecad58db9005a00bc26b84db102e2074bc3946118fe230c8bec6e52e99230e01d92cd04a2167c2c888770af21f3496587f910ba2df437c866101fa05940b688c30132025c1a780f89187222c5388c9101e65e0ca0b88c316562ba48be8ab2af1719f45a95783869e0c6a965c8330b2e16442bc87cd108e5774b2792cb15fe2e0cafcd5d307ae57e2965d64f111629bc64095e511b531fe08d94ed0aba198212ecc7f06fa4b2c37295d10cbe135c26a825ca59731fc96587cd2f065dfe5be86b92efd5e26bc385032e662064132972caf0f205c160881caf0b1d9c425973310320994b9685c4af0731fc1be865d2b8636e2bc0cbb115ed4b2e1be86e32ba2197432f84d709aa36e439f81652b8531fe3e68c7f0d724b2c5be977f911629bcbbecc812ef72e04bbcd02f15f95dde8178af8aeeb593c46d5773ac9e3acabaec2652ede003aaf8cda908fa36e4016802f0cc61454a068ff50012518443685ff1fd21c1ca39c81b007a09d2965d5ad25965b843fb84d7098a585463f86f909aa592426d87cd28e62df4bae88752be25dc6a50976baeb600faaf8c7cd2b5a4b2cb7087f709ae31fc26284d52c92136cb0a947316fa11bc37c85c52be25daabaed5ad25965b843fb87cd09ae136c63f84c509aa5924b0a94730df25d74a50864b007e5db64279022aebb1f34ad692cb2dc21fdc26b84c509aa5924b0a8c7f0df2136ca39846f2eba1714bb5c06b2ed600c4bb68d86aedf08140dd576d838e269401f884f059e0994164822b053e505c1cd93cda79a2b92bb5c0892ed300fcbb3c84f2ec75ccc007575dabe216fcbb194a0abe317140458093006200fc4279724a8e71be42258da908fa36e4016802f0cc65ca4a0680fd1fea3b0c01f8009109e518440d874904a243d415a8b7d111629c464895f128e6505c122835b118659ae59e8b2b15d233c455948c3911629c44de976715fa23144618376abe30d3c18c831b01ee0e6c0de8c132be259acade8a872ec131fead692cb2dc231fc3fb940508de135c3e695170cce16fca50970325e65d8ab93c1d303755b6e1ad80f6acdb00e442e9730aa2f197428485c52b865c9c99ac03910b931fead692cb2dc21fdca02846f09aa131426d84d7038e112c3e69615266a199c34c85bf29422df4b36886d10e25d6cb6d814f2eba20ccbb1976916ce2cf45b88ae90e96545c19f8c1314ee31fc0de81c3149207c410087a123b20104007826903755da65be976791165d965388a832d9d5d8e0ef8c38aec3231cbafc8b315f95d765be881921920a5c14a829304260c7412283392dfe2232badc84f04ca2062b36d6491202213cb36876f101e199401f9759822a003ab36c8fd05aa24044278b7d10f25d54b36800f00c201941098179082e09140de8b6318265d5e3a58b6caeab0b540db81d3036a0a7c2058244a66b56b432f865d25965b843fb84d7280a11bc26d81c70b8a570cb9387c900b20594409880f001e074c99a887111ca06ecba9c233045e108a99ac16d02ca4bc499a8450adc31fb47d887672e9e459c23c95d1102e51a44258171007d4b2ead681c70ffe1fe4262974f2dc216fca5092cb2e5f5d4cabb52cb8ff21d9cb1795cd001e0bc476087b110320a5c9655577910255dab70d5ad0ffe1fe426b84c52e9e11bc0e396e12ea658bc3b385c525e2022c04987b12e5d5d4e3b38fb125621be447592c31fa62062b70d5ad0cbe1ffc3fc84d72e9e11bc2e2972700b2003c3d888472dc15d463b38fb1110a5b8c37a803f2a7220643e5826521e95d3e3b38fb11b5211f46dc802f103a1454a769460ae9b198439f816502355d2e42982090f955d2648097410cb95d1e0ef8316ae8b1b7c74c574385a61072ae6c2ef2b9a0764b9f437b86f6561cb8d85c4ae83155c77c573f852e0c72b9ec31b063a102c2048746ae772c0c5c38aeb1fc65ce61d08376ae6f17fcb9ac057001d5cce3b794ed103155ee3b7957aae63042c08a972fae4a00c2b96c0312e57022400757298cba5c6c33157278cbe1f2402c9725a192003a901cb59165219f49015723acb20c72b90cb3d16e2370458b571f979a45caa0bc2db282d202eac3880b2e3705c4b2c4ead86723ab2b8bd01311195c3e1eb8b00a4c303ec535926101ed2ef65808b83167a2acc17183d71116404c5de8bfcaddb135c26a873cad830b8c1eb8f171762493489d8d05074a3e0c5e756a78cba0dec6dc55d1a2ce11e4298865ca97f1a5c6d44e3d986e57f45f8cf2708410df63468da886f71974ae1803b1df10a264738a42838f112c3e683d106fa14c40e3837b0512167421c843d297e5b24ae8846708da1f8c3f88bf12d4e00ac1f1803f1f921adc89086e10cca0e2443c887f1c7a2e024f1cb6d16262b2c59c962313c62aba71ed6b111ba38f45b68b131672302c5ba56b196da20d45ba56a78b3a0f445ee803122420444349866517021ae446f8a931406291c5ab96b107c600fc3788b27251a2ce2b50c353063157460e38289297e0dec766cfc92b5930ce370855e97e316745f8887b2d4d0a261bd81c706fa14c461982890f061e243f1912929420f9cb1a428998660df4298837b038e0d9433383d10896468c23e84790b221a3434b94a109aa1fd43f4826b1d9a) (q (ReplayFast.packedGroup 6 0x510ca70961715ea4a34577561791665ce2a70caf12f3239a29bbd78300d62d666ba8b268513071c02086f904ba038cabb80390f121e0c917865f0a52059408a9731001e204c144887111ca06ecba995e08513010437c865f022a003c085922f0a5200c40e3825d01c605b40b2957700761e0c22587cd10f223f497882d9051211cc3fe84ab18fa2d62901caed15f22bc49bb8a9c96b324b4baa428988961f34b4e82890132135c26d84d50fe603cc39f97a9240658045388c9115062d64a2183a115ea2bbc9468af0a8872b6456b928d15b92d66b0b974c81c71be401c803b0f121e0c77c865d10de21dc2c885970b3e240400788590fca1ed423b81bb005e5382020c25d0f06071c5ac859108ea11cc02086e31b6e038c5da85711fa6046c48694429fa700fc08788f1aeb600c2071c6e30cba2434ae9404184ba2d6423984750b221e243c18041176a58ac438888111061ff4478803f109e5d6cbc482d3103200c42e28fd3021e038a478c1c704ba2d6423980412c56220c2c888810ffa2ed405e969f1b6e23c4bb1569facb2046c2e2813d02725ecc31940e38c66038cb4f8068ac572d642c88041176a097423987890f06071c22587cd10f25d24bca86f311d659ecb9988192e5e1ff4007805b007e3f4c2e282b50c660d6cb1557958b222ed4bd0574991fa5e7447d404184ba2d6423984750b22168c3c481c70f9a400cac396590b8a5d24438888111061ff431980bf277a505c5be888b14e22a0c5728b7f067e0d6cbca865d11ce3e6c018811b04fe0b54020841d0736231c46185252f613e6e09e8f9aaf2b1f3422587fd0f12071c77c803d2f2a00c408d82d50012084cb1557b1826a40f2bcac7890f0604f409c9795045e106aba4d6590f0621e4ba48ec300ca1bcc37b802b027a04e4319967b2b3a5ec43fe97b386b603c4121841aaf631f9cba792252f5f23ac21057ad82721082bd5ca4928a95a46245945496b3071c5ac86e32d2221bcbcdc90d11f95e5e08d802d027211dc26b84d50e7d5a465ac86e30cba5a7448696ec96b32d642cb844b2c371f348becb7d1ccf222c5388c9116fe2ce45ab928d164d39861718ef69c3f2c8c58d8dc116092fd643b900d17c12d6612e87890f06071c22587cd051245f4b0d8bb52f1a135c26d87f308e25a444388e672f2e1ae447388f10cb25ccc40c800f007e5d6c15a80312f46505c9638069013a3ffc0c7932d06722d645c18b2b167a222c70f90ae96b3027435c8e6116b22cec594928d17ea42ba963c147258d39864458a6f17761ae404e8fff031e10841cd979b1646398455e579b911629bc6ac979aaf47021c61c57978f062ed4bc684710cbe5e5c472976bae665e7cbb58030af3f043c007569184ba1e0cb0d8bb52f1a11c43f984db09ae0a2422587cd10f25e7cbd186b911d65ccc40b800f0cb2016c01f82f100c25d6c01897a52d225ea65c18b2b167a2ba4559857b2f4f01dc6ba5691af4a5a4490157a5831e03cab48d601205629c45378c9115063564bd2814d031e5a44b0b83a115b22b5c56e867d1ae55e961cd814301e65a44b0bc8b3118e585cbcc57a3976a071cbd0d79312015e7e0e388fb2f2e5e764278bf2af3742bc9f48b30af332cc433e8b1aaf2f2ed40e388ff2f27213c01f4e679cce1972bc6d69d2cdf5e1c01f561b84ba0a243c48783038e112c3e6961b10e25d2437b8ef90cc65ca47618065005a04e423b84d709b6003c0da81b72cdd586e0e3825d08960a245be87cd111629e45188a711506400c8be87890f0621e4bc684d709b61fcc2388b7f16ae44ac1cd97931df2574c01e86f70422197cb2c959d18725e54018811b001209f414f84192c355e5677c803d0056043c13c81bb2d095e4e1cd865d0cc65ca435c88e72b3a30e4bc9817b118a1c4abc9c41f01e60d8abc6d69d08ee1ff432e86632e521bdc4739783007e565c1699751883a10841ad8f26aba73be4ba086f711fd45f63c187e511025a7423b88790cc600b476142898de6220c32e960d2d39097612e94bf051221cc2c8859f1196234c23e847b2b5636e41cd802d09ae136cbc6803b007245f4ae988172ea221741e2840b08221fb404c80fb282e4554ba6d64315a50736a9b81ccabaf35d409a8ea0aba70974a5f82890b3e1644ad58db908fa00b423d84d72f1a45f42cb8c212cb6234c2bc87cd078a5d343f68ddf282e2e04aeb95d32f1f48b4445578d8512164423e802f005a36e42cf887304ba52fcbc68817103a31fca30578d84ba0a242c88db9297e167c23e802d0236198435c87cd2bae5d4612e94bf18415d3e01f900b001d0a2612e94bf051200ec28a8ef92dc3140cb094a5381524762461ca5311190a261448a2704b90a26144825d297e230c3fb84d7098a5b842379612adc352fc6dc865d184257c2b53c2e306ed230e144825d297e071c7d8974f2dc21ffcae184d7098a5d44b97870685130974a5f964504ba52fcb5381c70f9a230c3fb84d7101611f46dc802d005e198c08d800904f60a24bc6978eabaf596c5c095d72f230f5c57e578f910e290abc6c6b12cb603f46ef86b90de200fc46588d30736103c1648b8103e25ac446d8a931522291c4de87a31e2e2be2144c11b0512232a461c25d297e5a9c35c88c32f1a234cac3839b01fa2e0457e94c7205d5e36461825d297e11ec3f6974d91a6) (ReplayFast.packedGroup 6 0x2a0c4d28c8118fe2c0c575966d216e39a29bcd69d08ee5904bc68817103a55ec2968833244a09449bc8917084205ac0b28660a6f314542cb969f0dca06343188661083603f41a894172d3629c453789bd19025cec63fcbb115f924b6372866102ca1d0a2fac0410e4209743c48783038e1f342fa87fd2f3a164423a95f9125a245c1208c7f10f2480cbbf8db6a40704e47614c7f8b22221c5b78db70bca17140a080311e9a0b541ad841c96df59648818f2684834a8c1208420925b164494495f9240636dc36f888710f231fc2c886df110e21e435c928925e60bdcb99803f10660aecb608031032624b420d806b0672564457f8b1516de2e1459d93791761564616c97732f4256445c352038e16164494485a30c6e596497a96e70b8a221c30e8879003e019476182f7024a06d4b99803f10660aec122833924062bfc5c28ae716762ac41eb8bb1014e59cc5495203911629c453b8a6f150629246408d592cda2ec4901566d970e5644bda55f98b224a2401c97492f2a59b442e8917110e36dc40c887902d606dc13a82d5084131fe02d803f0b8a1c8c49645f58e42010412e87890f06071c3f984712d06245cb538c7f0bea4a2628492888beb071c12e87830f12010439087f32d06245c23896a718fe131426b87cd2bf21ae438385f510e217fc6da80b1001e0bbcb9996892d3240ac41997728beb1c1c43c85f52e5e00fcbc3865900d25b0401897a3010205041b192a2ad830994b5bc2d1053d57e612e87f309b6135c0208783038e197cafc959d2cb2221c43c80651d863e6cbd283631fca003a63fc8770b3e540c9f4803d0a12447c7de8817103a31fc33082d72f595a9e01d80392cda21746148421030a05ac018865f2192540ab41c25d08e61fcc26a84d700821e0c22587cd2d3e5a0cb9c96a70d721b7c443887905b25b04178803f2dae5a6cb4a96992ca60a845378fe319023564bbc96b6ad830b6435c92f32dae5a6cb4a965305ee29bc7f19733007e32046ac88330542236cb4c96b78af640aca5796b71aea42bc2ea912302be5ec2b53d73904ba11cc02087830cbe57e4bcb888700ca21e2b41c4d509ae5a7c12e84730f121e0c43b859f2a064fa428486e12f2e1982afcc4712f2a165c26284d70f121e0c32f960d0c0221c402f972ea7d353b4b6f5287a9da06ea88fc509250d3f3e57a86c515e12706b369658925b5e1c32c814d00620994167829e8e43010412e8783038e1f3449687e50fce3ec439089c108ea30dcb1749c1922e112cb4e84772f1a205c01795970a2a20cc91285790b2e5774b2789c10cc21ae40b588db08462a4c19c8351140624acbb98bbd1f9e2ca49468b3a93835774b27891702ca108c19c8351177a2704afc8afe93835794bb947219f620e6c31b870b1382168c2c88475186e5a6cb4a969914e229bc8158a83137a32045dd93e91b6e1ae4b4185c50e461c8430e83632f6a447c21154c785360f3a9f4cfe30736231c29294170e1618dc07e97b5026a230c57596c115a527061cd844b2d3a11dcbc6881d005a14b43728515031a5a7c12886610af2165c3a1863101fa5034205873b00d64fa457f8b83165222cc17183770b5e32744e053e9911635d45388aef165626f445996a6925b010412e87890f06071c22587cd27d21ff4bce8475125a5dfca635683a82e0e6c0358147079e0a5c40c88332f425dd4b4157a1aee6230c57554c7986e16441cd865d0cbe142407e966d027a596401f97a9079e171415082d310f209fc14b88871032182c4199019003e091419c94c7282e222c5388a6f150626f46408bbb2f6e3f8cbd08eb317015ede5808b872e1e22e41b957a19fc6231c2928b8111ba058cb2e86830d922f3ab2ed6c115e924b661b85910b461c2cb9c97490956597444388792f5236dc35c892d00b600fc2e282d30e461c84211833916fa0e6c31b888b14e229bc5418c812f4220cc40c829700620494bda8b01205e2e1abdacfe3118e1494344828f2f673c3c572492daf5236dc2c8973905ee5ccc01f883305762df435c892d0e461c84445842314de0ce4bd0d77316e62cfc58c848b22ed24b605e85c5028e02544968d98acbb1b7c302965caf3b5a7423b9641102e2074bc3802d001231fc01d885ca7d3010412e844b0f9a135c26284d508e61fcc23893e9186e5a7cb4d96952d32505cb6b8a6f1fc640ac6408d592f42594c443857b295e35d4bce88772e725ea432f86b92d6e42bc89185d502be00fc15097b12eee1e6c46d57b196e61d5c8ec57a9827a3b0abcec7832f3a21e2bd0c6df2cb95e763c487830b3e4b54b9785090dc21982a63caff170a531c5d8565d8b2e197cb2e8600af2b165c01d966d0dea197abaac509102e5d4e7f4865ca7d30e6c22587cd08e61fcc2388c372dae4554b4c969515722bd4569834927d15d26b9c86e52cda197ab9cc5090dc21972b97d6df29da003ab6fc81920325b7ab4fc6e524fd01068b58040ac57197c33186f71df14dde59a8e0715550a2648097410cc1038e55790831bb5010612e81c700821be40719577051215e443788770b22165c2cf88fd1202003c486937685570ddc1b982ab04bd4dde01c825d0f121e0c9bb87f308e2578440982690cc253860858030a6ef09743c4878308961f343fe969d103a198412880fd16fe2df44458a7119222a0c4de9377282e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b92a5ec5910b8a5ca4bc995d2a887345c1a98c370b7a0c7a97ac1c7008208bc43d92f508fa11ec016802f09ae1fd44858d1711fa23ecacb86f9244a1074210835f032d4f460f481ad103a56b297ac04110f6071c3c187890fde44a46d6969d005a097443c890b11fa23ec37c86f717ea5e3442c52e39b462c8a965d799167948565bf867d16ad368ebc58b7096ef0c7418b8359012d097643b86630a2a3b0a117c87b12124852020c7cd04ba1e24020822f0d2e36b43f98da316fa1a44b1786970a62199c2258b769b4745ac117cb7d008208bc12e87e51b5a1f34a5085bf0a62199c3c497010b225ad4ae6800e96df3f8c463422f96fa08bc02085310cce09743e68da31b5a1ff42df8b6e9be33f8c66b4da3a5c614c4333878908961f3426284730fe6368c2cb92cb2df230dc6f8960d0c0205244388057062e035c04b52cbad2a5d94b004df18b2e14c4b7c8c3910e258326d1d6ef16ef2ddc035888b14e232442d98b2696ef4bcc61c422f845e2df247bc18906c508be020825d045e23dc23985bf0a621f345bb87fc99fb220cb0a8f2b0ab612aa5bbc66716df5b9cb804b15918e217c4598aed15f2354c57848f78a62199c3c4844b0f9a1adc47b8b1517062ca459d8e1114062a1cb7b9708962b199cb74888b2d4a29c46488a831cd25bdca21422f80824b8c12e87890f06071c3e6868d0dc636b46d184c509aa1fcc5be85310d2600c434686e30cce112c11796a5121a1d1447e886f10e20634b74888b14e22a0c58a95d32dea5c8c3324b15aeb633f2117c68d0dc614c4333844b073630dca1d960114e2324454197612cd5010612e8041045e234c58a87e716de4b2a58acb7d00822c545c082798f9a09e22f2c5e510f12dbeb22822e962b2dbc7d8825d0fce010411788cb11a62c541cd87832c8a584c1e283c70792102c294847528c2205c40e978d22aa00240db87b1282e08d456980991e52547cb214b6f84ba010411788d3162a1e0cbce847519452c562388ca2929f029c83b473b96062dec5b98ad11a3a0b8c0fd87531be2253a2fac61d2651105e20b95f511162ddc58a8b29167620d43a98eb8882f29c45378c911902236c20b883516e22cd4591928d16a5105e5bc8b3716aa4a34592422f845e17d4020825d038e1f34b4984170e764bd45b7962f0fce2df45c091a7a34e222a9dcc5590955469eb58900314de3204bc888dc96df4bd448b84750b2e30dc8d3824116de561a8d3c7890f061f343fe888517022df423a96b50b2e1734ab39013016e224c5378c812ef21ae48d38c3b0bf931de4458c7720c94bd6b3e92f48e77105cb49873a925b165c36f865c8e771f345c0873b0d72423cbbc473bad3a4f42203c31b080e0c7220bd6930f9a24b439d84169d5b30dc9dc44178f121e0c3e6841716fa2e04b4584751702164461b94bd0d721c1cbbc85551d5952f62c891a708ea59f461c4417ad261e243c187cd16fa2e0423a85912d1630dc20b86b90dc25de477c8ead95263ab4b51441788ea1644b5a84171876469e43882ef2d0d105e61b85912d02469cacd854b2d0a1cfc1778417062d24b6b4987cd0e765a4c23b8513005a5a74801878908961f345be8b812d3658444458a7114de2a0c4de8c8117765de435c866101fa5964761831d063652f41cd892cad371f345c0969b0d72297cbbc569b8f125a4c5c084770a5a00b4b4e86612cb25e5c76180092d165cf4a9083510c611cee3f3873aa34f1cf48d39680ad272df43f287f317025ac43e6888b14ee29bc5248c8117624c82b41cc4f15c959ce57d8c4f15c5597602f800eac83224c5be55f9857a0a7a6f8ca491be132e62cb8cb8abbb21bc28a537996022bd433e8aee977b3474aee422f8bea00ec77c804104ba071c11785910a291cee5c0937904f35ac44458a6f190231fa11ac175177908be01d8ef900721e243c1844b0f9a1cec3f387f308ee00bc2968279045e08d428a4f3582da180a11ac5792bbd08be372818d2d3e198407e811502da003c28a87cd0af221dc2cb81bb0c6208cc117823501e2106c035839b17023cd49bccaff07ae5a4a79ac88b1aea29c4a628aee977b05b4330473b80763be43c4844b1e6a11dc296873b0f9a14545c08917007200bc16b90030b2e2df44458a7114de2a0c4de8c8117762ef433086b902d6237c81784212e1e2bd41cd912a977b245c01c802f05ae144c80180fd02ca1084211839b2b2e0ce4496c351177a44acb2e473b8f9a1b94b4f892d0cc203f40b6873b0a29347668e8b2c8e7715e443b85970c622df44458a71137a2e04b4583510e760c5c035839b1aea3c5c5774f3580763be422587cd09ae13543f2969f0a2a1c865bf85790b2e2df444595dd167229bcb588c811bea2d5a2fac04104ba1e243c181c70f9a1c842fa87e50fce3ec49bc859108ea3cd4b3988792c8222143d887072e6657e46db56738fce3ec43f2859110e259b440c9733007e0af4afc97892aba36dc2f185c4acdb212c01f56419f62164443c87b12e6657e46db803f2f0a5b04bc48723029a00c2afcd79f00625b0401f5591ad6a003a79ac7cd04ba1e0c02087210bea1f9c7d881c70fca4de423a85912b22245c79a87b125e258ba79ac0392e6230a479a8db6ab2316442d187cd0c6e1c2c3728db72e62045441987b1001e21e4978969b2d2a5a645388a6f2056) (ReplayFast.packedGroup 6 0x195432b8ee50726524c1cc4f0990ee21bc77a8f090cc259f608895b1806240861d894c29e9f167c007847110ee01040e38f4f0dc21b9432b8c23007d3d3e26a88770082071c39f873d0822064cb3e4f0990ee5d0432d85e584e60e62120c041038e0bb478482410a6216fca5083b91e9e591a120cf090b22010417682410bca408426b85bd1142225c8b3831b10f24cf40d8800ea0433c242c885c5008209042f281c72d02459c81051e5a37217fa810c5910b8a022c0078d352b61179617687830f1211d443c8899263509060208f090482135c2de902122ce4cf48f287f7001e0bb43b585e50c661ffc0ea93bcacf70bb41d795fca3cb3c242c8824109ae01042de90212ba2459c28a933d0dc24794b4487fea3cb3c24020824109ae16f43fb90218f1238f623a964684833c242c885c50126479499481c7008234d4b3d8e3d01164084ae88f4d22ce11e4a34800f0ffe0bb43b581d5040e4edc0dd8917070a090271ec09305da1e0c23a93b7077200c448b83911a020a4c71e567b80823c242c881c72cf559f6a618030a3cb071c0208f092cfa16442e291e501165a1c8b387ff2ba214543709689801e0bb43b581d5040e5482b43c5910b8a5a06045809320430bb4810567d8b2259ee2e291e50116024c17687f7204311bc81051e58116024c176847520430ee4018902107213c2602081c71e1214c46d48dad0772340408c91e48bcb165c2f2865cacd70c740778316ac8719f45924289822e1be4144563f96aa37d459b563d8cae0e62a5fd397179d3c2602081c71e1252fc69a933d2c2356c400755f5822e1b9433055f1aa4256ce102803ea97f01043c48fc7297d524e1c2826d0512580ca4954bf8f1201040e38f09267a52fc3f28477005a545aa8fc5970f121e0cb3d951eab13003ca90d63f007d547e437974f17ea00faa8bc2ed075e56caa5fc041038e3c2499e91e51e5e1ff2929c8172f0e21725accb5916f947963c482ed08e20ee4b2383911a021f24810c267001d3c2617685291b720ee43c483911a02591c08c87c904ce5a12020c0410e763c24a5f91e49e131cec7b780411e12408492987eb2c5e1fa48b38479005a14c412e87eb0b224f442de88a128da29a27f3c03d1fcd494e81080411e121cec7b7925322ce11e4016802f0a6216449e88609112e290e32e86630a2a3fa47fa8707001251cc52153d18b225ca42e25253a0423dbc02087f52c5e3c2423780410fea1cec1a98c3714d6494c2df94a1063e076400749c190e222644e0829d0631494e26b8f090b221714ae68f0908de010426b85910b8a024c018808b098a408439d8f6f2a2e494c43f8fe52e6d494e0078fe9219140860208f090c36254439d837d0b2240848b39728a04301047b787f52d5a3c2423780410c3625440e3809300620d4c61b8915240e10744388299062d3c2678480410e7611ec3fa8f6f2d593c26020873b08f61fa43fa84db09ae11f401690211b7236a47b792531e1221b4439865d0cc657c45218ff49e1300bc0168db906a6097478493d1062d52f61eb963c9e1356b41a98e5f2f0e207443785970b3e4b34a5e8f08a4a7010439d847b08fa00b46dc95ab1b521fd426b8353122a481cb76886f10e25ca4331952100123fd239dc0410e76494c34b91e4a4a71cec02087ef1b5a47924d7ca4716ea37dc8418b388e7701043f887891ede1cec23a89af0b7e1a34b1783532da5452e54989b320ed27064388899063526be39d84750b2201043f787f10fc61e243c18f6f038e1f34a8f89af2d7257342e249af935e188c3049588935f16442e28591251227046db86b900d6505c25589af10fe5e54ba285ff2e6e507c04e8dcd01a65ccc15d835f1066106c1cd914b16e22b3c5c3970f03f6593c46d8e3f066d452ea0b8fe32d12236c54989a722aa2ae48a58ad2a337391455b49af8b224a244e08db7004226bc383816b02ea494c1af80f8935f164494489c11b6e1ae40358571122a5d243a38193032a00c401f97892d8220cc1cd9695282e3f8cb2989af11b62a4c4d3919b189e0c1419d8ab8a3372b548cd8ae0935f2dcc5688b1915d62ad40fd80130676029c4d755cd8b225ca4ac38ef92b2f00ecb2c55898c36494aa8fc73b08ea01043c48353186e4bd697983169cbf5e1c9448e5e8e7701043f787e30f121e0c7b781c7225236b4bce9003005e00b43f7969d1b5a1fc43f187830f9a097439d87ef2d3a09743f880210f121e0c1a992f506365ca443785970b3e025ca5e889d01d2108c16b82b5056e06ec5f054bd86a635bc208932d046a03e2a21c629240d1ceea21887910fe1ceaa21c7e320061fbc3f887cd0b2e1ceeb45873aa5eb09745bb831d0b3e5ca27b7c041038e21ec97a8f6f0fc61fa48b3847908f600b4298859104ba5ca443c85c50f5a547a97ac0411206377446588cd0a6236a45ee829d0f0644a27b7c1c7008221ec3e692f50b22510cacb84d7098a1fd4b0a8ee112164eb419c835311fa505c35c94bd0cce56245b38b71159e2cf45748f6f15655626ae68afc9edf1d2c0e481fb1ede3944ac455cd96c62b2c572959b83922e82a5ec8fd0dee1be4a5e88faab2f164443d916708f25744016853128d21be437b97291fea00fc2e28a43109e547e44e88faa887010497a887b0f1211d44859443038e23f437986b9275a1fbc3f89255a4aa)) (q (ReplayFast.packedGroup 6 0x1f2ab49cb8100425a2c18f83510c622df4bbc959d15265e944959716882f1f3435887fd082e00fcb44c2d3083608cc16452f991024be2733d3991ccd5a1e56b81c91579586e37986e32c3656b2b40c7ff2cfb2204ba5566f814e4e6ab32c38310f1586e225846d2c3558661cd829e9ccf0a2421c843d27d2167433181110a2a399cad6561187720e42afac9172ea1399e22587cd0f1211b4235803116fa399caf7c3b12a3d399e01f86f1007e1b84733551f84c65adaa61c03f041e0b22a43c57b1b8128761318a1d053d4fa62ce8515251259ba390cae516722c9ca498e21155d0a26390828900824fa4a6194870cba197cb3f951f183e3be41c2946d077a0a7401e95ad0f0657baa43c72100823f2402094c305124fa46b3866307061c84a43887b2b5a577e3c18878a90f0104144872129864fa46b386630706521c1c295ad22421ae43e687830f121f8c0dd81f12bc5548659b88571559530e9f48721051201040e388d32a4259fca8f82f329855486a4382f30722099c13681b92b5a59c43f8887905ae226420e53e985120104a9095df1806197432f8bd5183e045c14e8509001e1dbc9f455dfaa42071c02095c91e9e010429494d6aa4301040e38f3d2a425aeaac4c38d103954860e380411e7a577c7a74ec5903a0e3443c47218e420a2402081c72a425724afa95891d8a3d3aafac1c700821c84a9095c91e9e1c840e380412a425724aefc65917ae0e4aae4cee50cb21792762c8750cb23b1279ec2f31e795626ae4852929cb572432c85e517ae0e6413582710062051c007958929c9575e929865917b20e4aae4c663070a20722f2c2f30bc956260ba8068978f197432f8bd50a1209acac4826b022e300c60f829d178e5b7aa90c0410e420a245ea826b1806071ca909589a8920e42a90c72100820a241d88bd4aa07081416447218e4256b446980410e420ed4ad654d5ad62236a20bc6b92242105aa65c2db18211c86020828929961c840e394d527321e0c17988790f12112c3e691212a061fcc810951f0d72359c3318515022200c423a95892a42105e37886e1082e2e02ac4c2052cca221aa8fc65d0cbe14a40888030a0430bcc81055038f060bcc3c487fd08e2540c6b3967d0cc5540e179865d0cbe3be4088803d006208445ac54d580820a243c194cb05e61e2439081c72c56045c08895030cba1bdca90803f1eb208143fe847129a9540eb15811105e614a4ad854cb80820a24b3f94879ace3d3a784c8b51d651c8602081c70e423ec49598f0905e609cca0dc03f27d7045c1cc4f099e1201049f587ed22ce3d3a9f5c7211e1201043b38289038e1ffc26b96bb253621c43d88f4f103214a46dc865904d600c42e2814707254a6e007915985ea21e2784c7210ece0a240208f0905e6401c3d88d509e130a243908041038e3c247a785290cb245644389680a2b32f5c6a84f4fa67a003a784d6bb00813abe2ac855d0f951c8639095c9008130ce179876b2a42082c01f4721851201043c187890e42561c23a8119022200c4a2488790f6f1edc0078b5984ce06ea390c7e500820a243c1878904825a7499e85150cba1c849cc944910f222143e68b590dc22e045728b7d16fe2c9c59c948716ad2d6643c87b72b111c86a2493b6851301042c8859f0e4236e4b47828900823f24ad687218b220a242cf80410fde5a74b47828900823f2443982890b221e24894852d0b2e2d643f784ad2d3a1fc40208241038e112c3e695031e121ac489085970af21c845ba8c33022e3abc3304c338af2165c5b68b81224221dc4398c331d5f1ae48f14c33abb254840f895e51d5d1c862cb859110ee15e443995f5186600fca90826d03e23d641cc839b0cae24543a181950e422b545708ae315b22a6c245875328351c867a78b25166e2b24556833b0e413d3e16d8f4f13063274b8c4f4f85b6587c3a98ac7166a2aac19d91d29e131e2443b886f10e6242c47e8f990dee403442c4b598fc61fa423d4a1d84560b22390c2db23a50a26020939905111a2e7d884d3a56600fa144c2890b2236e42cf961100810a262cf800f1e9e3c2402085910e42135cb4e85970c5a57d423b851309a61e242cf8241038e112c3e681991dca0a24a8f8b7d22422dd42cb888b14de320429a870b0b2215e431b915916b22cac59e96a5170e575c46e8f1307ba1a2c50e8ba2a2b31c2c2cb8579106630cc2408b3914de35642ec85d502c22e0453b89e914de32049278b1313ee4a6c25d4b599672222c5378c81164e2b945c08b591f9a01c416d8f1307ba254c8ac894a9e9f167c00780410f121c8426b859109a65a742cb862d2bea1644b4e80410b2e12b443781c70ffa3d3c370979b2bb11c8612087211e1216443f284770a5a5a743f3859f0b2e010422587cd299657d4a8f86e10e7e05ec0ca9619159a2ca459d8ae715620cec6788077014e4faaa65c5910af2577aa49d215164d0a2643b886f10e60a24a498f5929965482a49c87710de21cca4983990376195c3da89008e431e242cf87212d0e003c2c8969d008257d423b852d0b2e12b43fe8f4f0dc21cf448695d8ad0f164478485790896577e3e695de9e9f21dc43995f09e134e6402047218b22010423894d30082071c3e684711e9e167c007844b1e125a1c7728720ad0f21dc32d968187260e6414b83b300613c2643b886f1e12) (ReplayFast.packedGroup 6 0x1ac4332855f2def045c01f56dd8c9207ac29881c72dee00c4088814b072621dc17982f52db95c26285800eadef1e0c32481eb038e5bdc26284d508ce0a2435897092e33157c3278f6f8ca63dbab84c1c703d61e0cb7b8467051200ac3c486490a6239dca8f9707807e045c13d800eadf3535c1c856f7838e07ac32490210a6200ac35b969d08ee1ff43c1945f0d6216747b78117086e00ac29894d72d120b5401f855f0e621ccc21054f783f62af2810c649038e4084a7b890b20e53b1676295acad73077c18d54f78c9207aca7b86970d321644b5c8041001610e421e86652ddf046c01d92532b595ae60f594f70d2e071cad694a12d7209ac5e554f7a04207ac34694a10d3216443248531038e1e0c3c487ef08da15dc02082891ede046432981172dde547ca7b56ef90fe003c17995dea9ef1ac425694f6ac23591c17682952c215b4e3a58d52ad87517c3298bd6a04307ac34b81c720421fdc23280412d7256b2b5dc2052e4d5ae6a50828910ea1dbc7ee91cea04307aca5085910c92071c236804120423f747b742898512517a7b7c66504f6473c17a96848513194c1444bbd8fc61fa423f49af852e2072324cbbd03d6192c29889af0de61bc43248f6f0fde1fa499f9253283f515cad64f6f8c9226bc37a86f10de61b7c5de81eb0a62071c23f8789007e515c7b74f9b95962db40fd95e29edf1adc0a4814b1ede5c1cb184f6f8296051496e82b52dbd19260f5864d038e528432484652d7119260f58697177a26bc32585310c92468c99d96bb283d2e865658b7f16c62bf45728aaf03920d1c5d04bd7a9ae0e52324c1eb29422ef443f864d0c92071c5eb49af977a07ac3248531135e21ec7cd8bdd120623341de8f6f0016003421e96c2a8a7302c24594529f3726bc37c86f703d6192c2988f9b2da64cfcb5d803eada707ac29881c7177a26bc1178f9b0d6e052c0a2802b0fe254aa7cdc9af1f3607aca5086f90dee192c01f976d2b595afea2f95ac9f3707aca5081c7177a21ec326864917af577c2368bd7008126be4d79457177926be5de81eb0d7214c47cd96bf1fce5b4c23e933f08fe1fa47f495af135d5b4e7cd95ad2d7e07aca5096d3177a10f40e38bcb223e0a5c149870702d65b7e210889f08355b4e0f5864d038e5ae2b5fcf9b03d6192c1be843d1d6e5aeebc395ac9f372ef40f5864b0d7214c43c187e30fde3e6c7f48fe7102e5aec4d78476ad7707ac32681c708da5284b5cc28900813e6e5de87ef0fe21f8c3c181eb0c9614c40e3868d0d261b84372871d0e3e11dc0189253007e003435882d10842083c14b82c8977b3e6c37981c703d619345de8bdd2b4a30743e6977ead4b0b0415e92c09f3707ac7cd969b8cce4b5622587cd26d930761de8c1c977b3e6c5de81eb0c9a1ae429881c708961f3496a86b7029205140a5917d0de65694ad689170f9a1e245c0969b2d4a1f9cb45831f2ef20ce4b20ca9312565902b52cb8122425a8e3e6961aad370e5415a8420a5ab3e6c0f5866708961f3436f936c9f372ef47cd81eb08da5b125decf9b087a00340f5864b0d72199c0e3844b0f9a2e745e5911f2f0e20cc75b95a5007e1be40b592d5177a518414b829308961f3420d83392d364d9e9b38b84ad372df4b7488b91d652ef637c86b90cce09ac5ee8bbd22ca22b446d96bf15254b567cd81eb0c9610f4bc3911f007e1be40b58eb71796071ca508697052e0a4c7fac91708413e6e0f581c71f3601025ebc27b17ad3e6e298864d262219247cd847d17b2577a7cdc64d29420a2613d8bd7239d09ee1798267073107ae144800b0b3a10e421e827b1f3607ac32e4f9b91a6232c33185152ce20e0c96a41eb851210e421e93e904f607ac7cd8ff52b5954ae43d890b0842489447d4ff58df21674b15800b1fea00b421c887b001a1e24aef969b05ed3e6e0f58289087210f49f4827b038e54ac01c8f9b2b5a10e42ce878908d658c4b4dc353186e5a8a7cdd5ad2a5610e42ce800b08ce11ac01e85710cc624547fa8f9b027222843a3552b8d7254ac4d795a58de25692a0fc6f5283d54ae2ae885a9d6f1b84372803e9bb30bb443c41ebad4a0a2421c859d0cc6044428a86b9087a4fa413d81c70f9a5a6c37b86f312163e6401f96a729ba20ccb448ddf1bb207ac3fa8b2716fe2ce42bd8b6d1d6e122ca958b0c83d75a2400681eb0ff6118ca8f4dd992163e64160846508d24eb43fd94d71e4e3762b4dc2890872167433181110a2a10f49f4827b2d365ae2b21d64316a95ae635c803f0aba1bc44d7c43d086e0034b3a8b812242535454995ad0f9a119c4d78b6cad6f2c9c59c8857155d5a9e17683af06a65a4ab52c2890b3a10e428a86e1007e10f49f4866302225a6ab4fc7f12b595a6eb4495acad270e4415a841ca56f2c445648b3715c62c9495b8aacad131e24235951fa9ae547c0184f9b9f363fd2b2fc871072109ee14484390b3a09ec32e4e67986e399c18e831702160d4404b4e67a5aa5c8a13dc289087216740058e6704f6198c28a965eac372df452f94d484f70a2421e843927d2586c13d54dd910253726ecd68905a65eba20bcdd9154109ee14484391cce10f49f481c72b5a003400584390b3a198c7fa802b04f604e428a92d50d7210f421b844b0f9a1e24233846d082e1f9c331813900565ca4b498885125a245c21092252a22))) (q (q (ReplayFast.packedGroup 6 0xfc164840f081a5afcb6e56e98b2252842e492d90b815b768908b7f0f9a222c5388a832926231ab5fd3672d5156de02087cd0ad613ecadb94a122ad58fe51996b122421ac414c829d03b62df4b1c839110ee0bd410782c9007e2eae5d5800e9eb301043c94b5987623d645ac55d98e7a104439f55b7ad6215ac27d85332bb24d9c240849b2b6e222c53b8a6f149232046fb963f16f15aa63a184dd0e8158e61e8963911b95a6e3c981eb946607ac0f3557f86a255fab44c173029201a2745c57b1d1551269b38bd4a81f21dc1cc536da5ba1ada7b4d4011ed14d9e34796a8a67f180c0598634a5ab4df430152d38d1a17028dad4b1118d438e1d388c6a04317042e480910c653fd642089469edf0bb42c880090232300c04587b10d2a0794b234ec5a39e5282166c947133e0b32733c29d294133be282800e97d3141401f4bbd82320e4a57fc02f281d1ec6332852b07721cae6808397057e09da324c33b05b607ec67741eb853a0e520e3c35314d1010612080410fd207ac2988bbd0d3216443f191670c92199439584790016046c0b286972942071c3d68bcb052e0a4cb6f47ad8fc656b2395c241008221f40f58531177a16443f187e92676459c32486650d2e3b12020c72b0c92071c120888111fa241c0e382410c921cacabb888112025d043d688510f6623f4a2381eb0a622bfc3d8804128f6002c006859d007e09f4332810b00622fa423288790ffe0b5417b81df186e0a7a5f4c7cd08962fa23d8c7b70f6236a257fc1c704821924395957711022404ba088510f6623f4a2381eb08961f3457f804128f611b45f4c90d22f92bfe3f287b71b5a1ec62c887b08f6f16743d8c03f022e1992395c24103d61cac34b87b1008210dc34e859d0c9210e4332940d0016046c969969a8f6307ac395869717ba090432485310cce071c22587cd09aa1ec48d1847f09ae5b8c9b647b1838e07ac3958bdd09aa09fc34b86910d3a090432485310cce112c3e687830f121f943f385772d3a11dc332945f001610dcb449517022e00fc29a855f10661ec4aef82d926da180c04e8b7d17021edc45a8b748f6f58045388a6f1776320464888db11ba058c8158acb164e2d5c57285b3273646c403c81f321c51cae120864903d614c433381c70f6e468c39580410016167421c8665027e503408d803102ca4b4cad68bcb052e0a4c96a868d1fe91cae0f58649038e1cac2c894a11ede1cac2c882410c9207ac3db94a10cca0464b5f843d23691cae3db81eb0a621caa3dbc64903d6071c57f8591294211b40208f6f03d62bfc120846d008216443c194a10f121924332811928921edcaef4aff84821f9c3f287890f0619240f585310cce071c22587cd2d3a11dc005800d0b3a10dc332813f00621adc810940d023600ec01c816525a6399c5ce8bcb10661ec414b829308360ce49b3933f16522cec57f8e1117d22ec299fd6e9111a29bc6408bbb1af9399e42d96f32ae221c473352d3910a32e2810c59d0cca045c9b696e30c222882120d2d328ae408412081eb0a6211fc26b91a30cce112c3e6933f2c2a4db299fd021048236e40f5853108fa167432492d30d3a11fc26b91a30cce112c3e6933f2da24db299fd021048236e40f5853108fa167432492d30cca2f74ad5933f2346071c1de945f022e1fe4358855f007e0b3c50e56cd90fe5832969d021048207ac298847d0b3a002c23f84d72b5636e432494050cca1a4cb6692d3023605944868744ad9b07ac2989021048211f42ce8649280a1a4c6dc866500164cfcb7792d383d614c481082410e5711f42ce8649280a1a4c0188db9267e5afa120c24128ae1caa39dc87f0c0509060f585310c924084120873b0b3a10e4233872b0016071c332813f023600c435b803b02ca2454a4788a1083e0a6c2114df1912e2254a47472b9be245ac3954df184821cec00581eb0e561a7421c859d0c92199408d803900762f74233800d0f121e0c2988ca30ffa494c16a92d28e57090439d84390b3a002c810864903d614c40e38665027e046c01886b7007600e40b2872b1be22f2c14b8293121a10826f8c859121a23fa4f1cabf166a2cdc0fd96248e57090439d84390b3a1924332800b03d604fc08d8039007614c4018902108ce10dc00687890f06199c0e3844b0f9a1ff4929827d0e562df48b282d5053e0e6c6f8472bacb614c409f86b702360594018940d0cce180430186110e5a21c498f8b812d620b542108c390736505cb6683d72e9909063c48783204219240f58531038e1cac12087ef225208bc839969d0b3a240cb8a42418e5645ac12044d590ee19448e742418e56408432481eb0a62071c22587cd13c6135c26284d508ce1fccb0a824122fa535c3498031242e2434a1d839106c635ce149841c93c71cac810864903d614c433381c708961f34b4e84770ffa167421b8665027e00c435b89e3121a535c59382d5083a0ce45be8d731671278e7c5872d2c291cae3c48783204219240f585312dba1fc43f791292d3a002c2ce84370cca04fc08b803128be5c1ca2b813f0016026435880210f9a1adca12959d2a3e00fc2af85610e561ccc07989e2ae0f0ee41768b76a84b21fca1256dd8f121e0c810864903d614c40e396dd17ba1a74348951f2e46131426a846705121ac4b8c84671cee5c1ab91d69d08ee15dca2f859d086e) (ReplayFast.packedGroup 6 0x2504095910caf7f52841df865d0a061f24921574b905a5d2a11ec1492a3208f418c53a7837a4e9aa9ac00d0eda54d2bdec2ef03aa56eabddc1d304d20a7abdcc35b032a10929dec08327795bbe2818ee4a97f3e1ca5f543185ea5bbca18803eaf6f21cc327945eaf6b0b6c4c057b18eda3b8ab46d68d10355ebe02092d2af5b165c08c82f52dde33a41cc86f52f5309c401f50078ede401abd2cee51e7a140ca6b57a385ea5bba6fec029123e27ec6fe57a1907e123c3d04dfd9746159c6fe5507a942541ab2ac2692ca9423e3b6850b211d58b6a5085912b6e024cb16579da05e2bd29a2c88b14f228c453b8a4914e232443338ea10e22146c9a2883f0a721e829a2c66717ba16b4389871104fe4d12bcdc7130e224a0c4a389f70a3e159abccd1d711a55e5e69c904911bd5e5682a9048af0b1c5c4fb8566a1db0ee417682af87260e440889784854b43b47e682a5055e0872bc8c8ad0d921b2c33e8947223a231c4fb81310ace1c6252cc76d14b15e360fc8841270d5e2e595845b0a4a4592bc4c03103265afabc2c26b00615dfe3a58a71105629bc6408a7714924e5c5418c9111b2058c3d085452eeb22b4ba586daaee7140c299536b87524daabb2c029123e27ec5d1856725061c5a969c5910c324b4a9d5c29527555d468578329295d46d633e8edb1eea46d2ba6c481013a1802ba5c6d91746247cba4c6872442231aba2c4910f4d396641a8e589bdb37dc2a28ded116a22345388a6f134a320441288232542058c15791b3174601e495d90ef119d5cf6921862108a15cee24b800eae5f29bc64094d4ae472db46f68b74ae3321d43c941eb83d62e024a6c08b248509e6b8c971283d709044a682790ec21e4c0f5972303ae0784a308bdd2dc15c8e120894d04f21d843c981eb2d160f14b895719853a1d840ee91d72e2b140ca30571383ca2f74469427996fa07ac13c5707868a2a6a4a6c94d170117ee2cb86df0c1a17ea8d3c761190925364a68b7c9d1f18845c5494d9d1e07ac12087cd234e1fcc57e894d11154296046831e929b593cb838a6f19024294bbc88d91066253289acacb2cae2db24a6c2e314de2eec53889bd12561d8494887931032205c4a681e503ba0944281839b06f22f84007803101fa0bc40438069226a0c62b83cafd2d462234b79c34315952e2e2c88b8aad475ac485251a79d1e07ac12087cd0ffa078c83e91a6ad13180c26785fcacc7075c3c94b97934a2e5a747d66303d61f3474794170ec2593c44583d715ca2dfc49583a112993a3e0f58afc94e7122c7478a72acc707ac3e691a6a2c30efca509160ac730b8cb2b55b78b22024cadb44bd924e27ec25e4b97972e31224a6c9bf15260dc44a688dc82af05840ab561b87420b741b8560b929643ce3ab914e897f07e4879415782ae033a25ec4bd097e146c2b453058b221a342fa4cef8a2600c2546c3a115192ef6b5888dc877f52846db438399de599a144c3890a0a19920f5c041070607ac3b0879325220a245ee88d3077e00c4281933d2d1d0a263b0829d2c6a0a2446943bda60a232a0f5cb8116fa07acb5883830f9a4e645ee83bd111629bc6408bbd07a23b1c5ba4bbd90ea2ef4a4a54c38d2259120f5c38300821e4c0f581e12985396645a8e5883d70e0c02087930ffa07ac0ed94c397ba4e620f5c793298628cc35881e7053a4d240078a3303ce0a749a4859d175607acafac3e52b695396640960b2bce4a84b89534985ea4d22a61cd3503ca2f720f5c1e7053228cc0f5811729854a462ce8c8487070e0c3b09291223e5394aebd4012cc5539688f92530a161954325850329ca575a948c3830ec24a442ce859f2d1e142432d8be104e6179440c940110b94a46020838320fa1d8464295f52d1e4a44281850904e6076c40c8bd500622174a0092dcabeb0bd408c96ef18061994b1a94010a0614240189689007d4a46020800f190b142c22488170f63156c9294383970244841c187b1190a2df489086b925225352642cb7d0f0a0bb464283391a893216b5887cd10e622345378c8111ba0f44b7794948f6344843d886b92d451ec61c180410f262df4b5891210f9a32143d855b7a94217223d8c1dd17c2078c0ee82ed2dde07943d8865f0cba044401884ff001d1ec617696ef0f62194c17688790ffa221c007908f892e11221c1c7cd070656dc5be887510e65ac489094952dde32161e88c8487075ac489087cd2b6e0e0c1e8908f11b956de89086b92c350e163c981e129410e0eadb87f300820e149b1879303c208e443b83830cbe19949b3852b122e00c40a5841c87070bd4179887702220e0c01895f5001d3d662ce865f0cba044427f8030870b2df4adb91210f9a58e47ac81d7070a0e641c8811902220e6c018800f0b3a5bcc5bf438597c221e4b7783850cbe19942959310870b2f841c256f389fe19743338cd6870b04440188277070a003c15a95f589fe19749b395f4ac7356dc02081e10f2556de89087cd2c7256dc4398875292a5bbc35c94d5152624acb008b7caddf046460191cf07261994a50936702965ba629586b6adbb1d8c00755b78f9a56dc35c963fa2423e6aadbc7cd2c720104adb81170f2628cc0f582f3073158e6b5891212c722df2adbcf590f9a01043fe963f03ce0bcc0048a3307220e6409e80312dd22df41cd81e7035628cc3fe86b12b6e)) (q (ReplayFast.packedGroup 6 0x4b52b03c35b084557e6803800eab6f164432f96590b914fa61359314a7533c3c56953458eda142c9f44edf90e6046476f93489dcf1dbc40c8817036e3b9a969c02b2b6d4796b168030a36b21c418c5049829621c411e4ded86aa03ec11f831e97831bcc74b4a5987d61be447f4a438b3a296238cc08f275107ae5e5800e82af2e040f58b6302ae2df2265c4512b0d055e38c91b503d61fdc3e680410996377c0ab8b6d17822b94b588aaf16ea290c1a588b5226657947594bc1a5a62f02521d6b11485055e26581eb1bbe1c648da81570f9a1a5c5b68bc1ad622b94521cb27155e2dd41a58dc5116a29dc7598a491bd9132e5b6804102ae07ac3fb8bc109964794016802f0a064124bb9856b24a621b44399399148547960ab8bc12c25132e5e080410e32055c0f587f70b2e584c28197731cbe198c26584dd10da47925e0c74b0e3246d40ab81eb0ff21f3433386970d362f7465182d517814606a0385730aa2205a5e0c88b14e232445728b2717d62f026dfc26b26912f065728aaf164e0d2c6e280771b7e29c44308869192226942d385b3037a2f0414f8dd104d62bf238cc71916f9282e15e81b304251c665b681eb0ff21fdc0ab9181236a1f3438c8b75116a282c30a888b2bca5cba505c1eb0ff21fdc0ab91b50e322dd457287cd14162c9c2c886972f29282e3a5888b14ee29bc5248c811e860cfc6f6471986b61c641da8ca30d36140c020853309ba15ac929887311965ca42088fa68e3346043e68719268a185444595e5167229dc5378a0b22ee12342478a49181e4e1a9a2c71923020d6c00d87cd0082234c3a5869b17ba0b544458a7714924e1c3d081f1090209142718f5d280e15cc2a8881a8e3346045ab874b09661f3438c86210c2a2c9caf29623268a234a38cc841107e20cc8c08b5706b6006c46984b30f9a199c34b8bdd164e4324445804114e229bc53c8c911ab228c438c809d21ee2ce42cb908f2af302c4007471981ee03e4035817b0b661c4c38c845b0d963d028c0c35b00361a4448981950c4e5aa48c086e52659545631085c0a75316449d4429b853a0a6c12254bf8aae21728dac15703d61fdc3fc83c5236a0f1400d88d3069e0f145ee81df05aa5f0c18b82ef241b57e410951b591a60d3c1e2869717ba1a740ef9704a09315bcbb9437583be00c20abc15717010cd62c8811905ea0dd20abc1eb16c6055c0f58b7d0fee12cc3e6833516fe2db4a318b572bca2ce43a5888b14ee29bc53c892b105629246408a311db620b4bd093972ec90cd60f587f716fa055c8da8b5715ca518c5b68b7f0f9a4834a8a8b6d28c62dfc2cb8a7114de2a0c4158c81048220b47c388db29aa237c69c90491066423c1e8833515f9483636486cb067e22345388a7714de2a0c4158a49190220b4a5f51b5a41a46d2aa4d55f2af2119497951b589661f345bf8b6d28c62d5c8da8aaf1be629dc5378a79125620ac5248c8114623b6c41693971a7237f28dac7cd14be1f3444582f914e229e44958a83105628c412091b52abe2c9a906c4b30f9a552490655f1a9421702906cb7f16da2d5c55786c90d9637cc53b8a6f14f220ac5248c81146220b49cb894713ee373c2b38683241955263e68a5f09661f345bf8b6d16ae222c53b954914924e5aabcd55f2fa255e4afe554996fe02fc5388a79150620ac51882412abe2c9c416979082af07ac5b1815716d90c86bd2800e840b0814aa4415796fe07ac3fb97d903d62df43fb87cd02ae222c4568a7114de32046ac824111b6535446f83d12be22c9c456874b1672588c857975106422862af8c8330b2e423cbbc8335a00e5eb4007415796fa1f344458b270e1607ac5be87f70ff21f3431b8a7114ee29bc53c882119222a0c4158a4919022eec4b48b7504824e5c19a883f11b2055c572882d2eea05846ebc33f1bad0cd65378c811f9a20b4bbf4157915a20cc41f88d902ae5d2c59c41578d7222b438586370b9a165c3068f2d211e1b6c0a781612506055c19a9287868a2aba19ac60d069e065400d8d9901f602c4b9a8bc903aa0cd457e9607285633a40f89286866b30ac28495f082af05842598215066a2abc0ab80cb105a006403a915c866b18341a781950036366407d80b12e6a41dc19a8bc903aa2bf40f897db84e606eabecc24125a55f5e0a0814306313cb64388f2d25e55f56347856f0e795f4e6ea9486afa3188499442eb9b9e42fc1758bccaf9f0bcc1cb57cd857e0e4abe3c65f2ba25f1a704c65d1c121982be5c9b906695f261318390af8f1144921538ba71629c2be2d4d707c610822d3ca3b134a169c50c558f8012025a6b5d58f00ee35ac53857c3869e077c1224f43916a3d0abe0c06b1185487651d8a19243a1e02bcac2410b81555e2458667294209fc8178a9315222a5c5078a47150628c48bc85db16de1c4c420815325fd443660787a69dff122c80a4985a9ae0aba1bac0852aad066e22c874b105619f441683751dfe2a1c5408a3d1406291c4dd819a86eb11643a58a93152228f45018a47137a066e62085ab115a26142bf819b033a4e1c46c854906ea05748864ff58b6616ac03c8de29dff22b436486cb20aa5e546e78ff511b927e62c885c0926f0edc0ef82ed062d18c649b89f9002a49ea0c8d3670e7a1d0c0c881391dfe18c2886c8690b0226140cd819d270e2364420837906e2) (q (ReplayFast.packedGroup 6 0x5b563e6888b14e22a0c43a878529260c5cb67562d8f26078cb67560d8cce5b3a82cc23302ae0e14a1b8233048209d482c960980724e1e3b09774a0b309040ab838509be12bc5218c0f10de1d8401f9059245f197432f85032ed541663fe82d30ec20904acf86b7028a052c9b1841a981f5dfc48044df82ae165c26f43858ec23eca13ac2750466055c12087cd070a50dc480886d111629c45418c0f0dba56da607ca711506164412086dd223236dc32e92430c42042c08a84512a3a00c427f879303ba003a5e0cb3916ea5f6456546dd8cce1b74a50491ba94241f414a8818870b055c2c8827509be08cc12087cd0ffa246c480886d070a222c538859120422b9419f8b9715f909f6120827c923708cc12081572f220fa413ec66704fa528226fc8832fce3caa13ac23302ae09043e6803b007a56dc33394a104ea23fc47c83d110da09f43f98e872de6137c3c9427582ae08cc120803b2b6e5284333803d0f9a09f43f98e87007a09d4480886d0dbb1e4c0f296ce84eb0f4420183f92de609d426fc1e506d35bd4a0b96d915f109f63e687fd03c20b54445907d14e2400c54188c7073609d683e879304fa0a7a119c15711ae1f3431b87f704ea08cc385836912362dc45b38b2b0e962f04419823d11162cf453b8a6f0af629246ac8c63270e1e8426f848d2c5a08046079003215e213c01f814f0db92f065b3874b178223fc47c888b10da29bcb1690031f6650da48dc1570fee09d411987f90f9a583426f888b14e22a0c48d95ad109e00fc0c696bf2d520b54333842107365d8248dc2c72065170e09c8e0886d31a3465596ed2d5205942e1423384662dfa11ec88306d223f2119c2750ff2055c3e6905910de21c44418233111656b45388a7719222a0c5248b6d047a23cc426884f15fa00fc0a794930f9a5d84734839b07460e9448d8b3316422b7c6ff96e900d608e4203423d84661f340ab8275111629c4541905910de56b4438886d0ff223fc11e8bb50cbe05bca00803e846756b43e6888b02ae416443696092c1a213c01f88f310e221bc13a87f914e22a0c917866726aa36dc32e8115021605942818813001e00c416a97270466108a917d76107365b3c1a7922f0839246e419874b270e2ce441587a11b9e123c48d560d82ae4164436960904ea50dc47f5609ab5a57764268fb2a0b3055c13a88fd11f20b1c81984df909a56b21b4c2c70b2e4b54618947d007d09d60ab890d2b5a2dfc3fb827509be055c1b4884f11ca37bc53887f916da416401f8afd2952165c32f816d2d11416653890592fe552a65b188b30e9641b282cc66714e22a0cbb0839b109e20cc3e685972d125834847803f016a05b400786650ede140c40986b702922bf4734905915be47ae1a781d5063d416653b8a4914e22a0c9c396cf03e20bbcb04436989be09d43fc81570f9a57745b88b6716022cac44594370e9629c453b8a6f2ee624044d28a491776356459e886f10e25e2c2bd8c632c5a0da49aa865f0cba140cb988b0105c600fcb2c82a120922ba419f94a920b2373c48f89470c7245960558dd6a0930d3cb6a436985c61f344458a7714921d2c5958b3d0af629bc6ac8c6310da2eec5388c910cce2bfcacf91650062114c8248ae923d60cfc78883691d19577626f827502ae1f34aee88832feb222c5388b6d2fe75fbcbf8c74b16c55fbe57e88b320db588c836423d8cce5d841cd959f0d6e08f4b6755dd82ae50dc4804df98d2a1a642c886071bf1137e26f95ac9bf35a24b0a940d092e37e2917c239062d137e5bf81570ff21fdc13a943709be2db2407c2d50835137e2c887cd2bba20cc42788e5007e203c9aa8db7245e045408585031026003c018804103a60b5414f840b09be07c44458a7714925fae9c38b6289bf0a6c26f85c0901f5774427803f0f9a222c3338a7115065d841cd94a105aa1644bdd97eb0a16203c0078ec12d9d5fae5388a832ec20e6c332816508365dc61a796ceabbb240443697712fd64d546db95dd2fdb140cb9857eb8f9a199ca508695102e142c743976107360b5401c97bb1032003c96697e9ad6a5b3abb8c90110da5dc4ae1d5c32b6d5f9e1f492d5007d09d613a95acac5b2c04595962d16795f96441943e8b8716443468cab0c3259642e14275afca14240ab884d007a205c40d88730ede09d45da890d15fd5f962848157109a00f401d87f70ff216445da86650d32528476196590236205c00482d510da24041ff83f904260c642c880411036171c7ae84df04895f8e7839243011e18cabf0c3ef001e5e8e2cf97a2afbf197c3a18165007d5ba6210841d06a23c9c32f8665028a5ba247bc39b007e108447b841cafbb0794a509020afb31d4c53e57a18a56199220bcb2329ee105abcacad70cfa2b72b0dc8b32c355e466db924302de596213ec76504f95dfe3b094012eeb2064966879293770bd476242eb8e9622cc33e88c7150e28f44158a811376280c22c8c410b5616cc41688690afe0dcc1b88129033a0baabb9c8831e5529f65378bbb14ee2924538834303f60b8c53e576585c628642c28587181e2e9c3638f149de73bcc47f575197ba34d2ba5d74b16193b163268ec486571e9c1958952ac87590c5bc574b96be2c84a438b32ae5f2fa428752d58de605cc0b792d50cc95c1648f883710722e8ab16c57b05c6254a96ac8832d12) (ReplayFast.packedGroup 6 0x46d247bc90d246909f63e68afd048209f44369601205629c45cb8ae491e70b7454189bd2d9e43c46a146dd846609043e688f310da2bf436e8b7e91e72dfc119824111e616744398a2291e708cc120818711e6366c3e688f719f93b262ad85570892003a6cdc03b0072216247bc18704661fcc0ab88f3292a366c57e87492006035c12087cd11ee222c743d06d14e1366e13a8d9b269e180a479cb7f046609043e688f310da33f657e86dd9d92222c53886dd15c9303ea8e936691ef1a34adb48f381ae055c13ec90d11f1064648692fa830f2dfc0ab827d109e035c11987610322577412087cd030e21bc47288f32ebe00fc26f8793052a0a640ed81e51796003cb00811514e2197c5418667267d061e0ab827d109e035c119876103221ff4aee82410f9a00fc47b859d0b3e003c42787610f264b340ed881d0a0600c40c3890d2d7d23de3b0887909be41f414a8299035e07945e5800f022a5d7cb00865f14e2199c54188c7121a0fac47b427d846609f4120960884fb055c06b82330ec25774120827d10de1d843c988171032140c28582952ed62efe9b3865e89bf4d9ca26865c8323035c11987610482137c9b393550322288e2cf9663001d1b7619f8b9684fb055c1198241181d06460ab80d70466090426f87f326ce09f436e865d0a0615c4018890d03211b76120803d109a4e1a13ec24122f6288c3fe42758ab651f206bc0d70f9a09f413a888b20060da457e42758dba09d406b8bbf10b200e413e87fd046609040ab87cd0b2e220cb448d9b292a222c5388b7f1506524c2cb8cfd001e37e624b94809b37017c767866514a714ac32f46dd84ea035c5df8859007208cc12087cd2b6e1a54529850f0ec62dfc74386dc9783220c6fc4bbf84fa035c13a823302ae1f3401d855714a6222c5388b7f1506155c01e803b200609045df8bc117c2524c67ec79303ba5b3a5e0d0030cca197409f866715fe3b0c08d88c705ae21e4004839b0f26239447996e903cd2efe43988750f0a199432e96590cce231c1cd831d2d9d294e12087cd0b2256dc33286990236222c5388a8316fe1a5433386dd0f0a5fa213ec0d704ea20cc119824102ae1f343f9827d27f2294c4458a7114ee2a0c5248bbf16fe524c58a962d07365dc4b6a4bbf91162efc5bf8a711506524cb164bbf9106165c3b19495269e33f47dc860294a709d406b827d10b20aec16080390466400c12095b70cce52845bf81e10f9a222c5388a832c32231a13ec23304ea09043e6855704fa222c5388a8316fe524cb16887310ea1e14a4a866500b25e0cb67427d807a00ec11987f3048256dc13e8b7e870b204c0dd40d784662f043f9827502ae213c42688330f9a035c5b88b01007e222c567814f14ee29bc5248bbb22d20e1444188e511e62cf477982e3068607ec5df914f0f520f4c247894a870b09d441980d716e208cc5e087f3159e1f344458a77149245a45378bbb02ae2134427803f029e2c041209135167a0b8c1a181fb177e0ccc3d483d314a5035e1c2823317821fcc13a8157109e21343b082410f9a035c437887111ca23ccbaf888b14e200fc3c992cd2a522f2c40e850325e207740f2800f00620454043865f00d2052c6cd52f1950640acb6c933e81af0e141198bc10fe609d40ab884f109a1d8412087cd226a222c5388a83007e5d7c3c992cd2a522f2c40e850325e2167c327865b001e076c0ee80312056035cb6cd379172e5e5206bc8c707d606141cd81790836053406b80b8a5e321e497881af001e079c08a961595fe197a9b1d35523cb2bfca9a51358ec2165c847968910f200fc05a8ea5001d0e161198bc10fe609d40ab884f109a1d8441982410f9a3eb489a8b3d16e22c045ad803f159e053c17181fb0686224c53b8a6f14922eec6ac8e450666409443280a907a60e1289ac157046609043b08275109a213c5e087f30f9a44d447288f311165d7c5388a830f264b3440e85032a524d8c0f291e4a6c7164499f866722325cf46db533f91ee231a89ac84d109e00fc89a85910ec221e4978888b14e22a0c3c981af001e0454b068db6a26b54d483e9059852a2f2a7d6c5911106423c303968927aa171c78392f3007e02cc0308094978308cc13a8b7f0482055c426884f0ffa288c26f8bc1095e290c3e6888b14ee29245388a830ec220cc01f879303ae003c2cf81150cbe199c0ab83eb04821ff426f87610f9a2c541cd93630f26075c11c94610836140c0c280309783055c2cb8883007e4b54a9a84ab267e33f2511c5912f7e137e0f0907c870b1d543ab891d23b2288c2ea427596fe08cc3e690590fe60e148018afd04ea137c445836997822db213ac7cd1d0e055c29a823320b21fcc1c28afd200609d43e6836916ae44ac82a83a322fa3eb429183d507a62f3a7d6cafd05c644d2795c8750f0a0c5a1b4c03b0b2e220c74b8f2b2d12126c1fc83ff07a25854a40861500c2017c02b90130cbe0c643338368870b055c119827520b21fcc3e68fad111629c41c28a830ec20904bbf890110de21c4b6c86670cba197c9aa8503270e00e4bb556d98ec25d7c463839b102e20649c387930a06142c132826f007228ccbb58031001e021c18c806906a202ea7d6c59709be126ca058faca0b3416413a87fd02ae08cc3e6888b14e22a0c8019493118e0e6c120962d10da5b5447c83ff1201))))) (q (q (q (ReplayFast.packedGroup 6 0xf3e14d83cf16fe2d8c06b87f50f9a1d2c43d8afd116627cc4858e04879f2dfc5b1829b01ae21ec0cd87cd121623e4419874b15fa2ce4b118b1315ca22ccb6982dd22010a6e06b864f0fea0a6c97d80d70c9e1fd4ad683cf0e650a6e06b864f0fea35cc399868f08fe0a6a399c19b01ae1cbc6b98b7f282e3f8c3e68b39164e2d8c589874b08b2508463481950ac247da397c87f0b2e197c32e937d2d55193e0cd96ac853756b406b873306ba1ccc1e793670336035c3fa92fb05aa2454349864f23de2274436876f114e18a4397801f084a108c14d8ee78586084a65dc03b2669227634980d70fea4bec9b38915113a21c465d85090ca637c40c68195007e02ec04d8069001e074cbae4cbb99764d9a44ed36705aa245443c88a70c521cbc00f842508460a6ca008ee70425193e3279366879f035c3fa819b15fe35cc43f92f1114222741e7959aa8e71dbc2cb8cfd0e764d3c2ad9472879f54d43b7800f10fe4bc430b83cf0a124df4295956f00624b1401f814b05a610921e7c87f25e2185c2cb8cfd0cca1cec09f8f27269e0f3cb1b841eab3721fc9788617003e54d42cb88791dce003ca3080612af74df439d4ee7836e06bc77381b5103a155c12282bb10b935ceb748b808e67199c399819b067235caa77c2d1059135ceb458d7315d5281e59c8b27140e2aba6b9d68b170e2c0c5b4959b15a11cce0cd962f01ae1fec3128915114e21b443f929101ae24549b387fb0c4a32ec28484b10e6624546b982d12802108a399c1950e6653ba6b9c9150ff65abc614803f1032063414b84249977494c40e9637052e35ca327c59f0b3a193cabd800e913332ec007419b81ae0d4c44c82410336164406b977510da225ca8e95f0aeeb22640cd82410b221c0cbba894d2486003c3b1887906221e4abbac19b11320904b5cc6952942079461b8f2b0f251c0e3b28702913322640cd95ad0082035c3fa96d506ae164496991ef2d72003c1778fe52bda225c2e08695186d5ae64a682f101165ae4a5051ef948609f425748998336035c3fd88992b5a010443d85911fca187c2e085c70116003caca91ee987f5e045b44899833656b40208c3f01ae1fec30f85912ebe3a3c2e085c7003a1a54a50808b2eea21b443888992f160c5c14b918125222074271850909615e2e0ec9789a522003abbac5910b8e022c7f2800f0eda4a42bafc5910d1a186c2e05731827e3b0a2b4c1dd261d066e2b480d703361fbcb98975f234d5dc6795951caebf035c43d92f1113a37ba8d3c0d71216035c3e687f1200621ec47c8833234d5cc62b4972701ad15a62b480d703361fc43e696ed970257feb588b75159657fc63f56d98e7a152c2938570a34f2bf45ba875313e515a606b819b048215a474dc76110fe165c8d395748ad315a474d4eb595e2583c55c8a9d091607ec6ed8eb50f515a261a993db85de4f6a2b4c0d70ec21fc43f78021048221bc4388899112e469ca8e879303ba518428485030ad200c401c800f2fae021c087932d25ab02ec0344e9b8ec21e4c94881dd17c23a6c007456990ba4e1a0cdcb7f0ad24b540cd8b62a5ab165c06b887f2d121fd4612d2f1113a41cc6f78e9725aa4ffc61256898b2e035c43f87fb2387184cb448e9d1216470a175d73514d1066e06b96d906ae1fd410a8afd1fc615a443f87cd0c6e4bec97886170e960be45c08b271626524c5ab8aaf08b20f5c171882b03360bac41688df07360e945498a971472373c50189b3146242fc2d9871303fe030419b56d98ad25b6461fc7fb0b2e035c43f86130bf2125c79696891fca5cd40e3456996fe56b45b196ed01ae1d2cb9887f506ae15a461f942195fa2ce4b119083155e22cc6ed8bb9a0da28322b4c0d72e621fd43a596ed0e161f347f18afd16722e0459396231626420c22c8d5d20da0b8c5068a45152231a4b699421105615a44208bb8ae7b00b401785030d1e137c704573181ae5bb43fd8625122a0d4c90397d510da21c4bc48c37062e0a5414c8819103a107421282c70a12063401f56ed96fe5bb4ad649f3959641b44f956edadda035c5c0972790f6242c839903711f15bb6b048afcadd32d8c46b8b39164e485458995e51c555b664108b74ac132d8c46b8b39164e2d5caf29608a4c302441ac862324c15b5643f860925e15afe6ed80a706825f2c50a56a993fa260ab31ca4528a94e9e0ca862901f24cb40b9841e9473116469782d912a628e44ff8c41274e16ba697c45906320c5c03581bd1a5d58660d5800e9abf122c6af5609a68640ba978c59725e217f2a5ed4bd15ed51f62c8868d0c3651e602085c0a89b002c05b533f87ae2bba97dc87f0c1e165c68992f18bf24df467e514f967e20d459b5135abf62da2878cb25106a2cb27dcc03b005a1a3c27d8e089de70a6414e84209d9f2134aee886d11f137be4418e971bde23f252ccd9b14b13ac619d8ae69bdf09d49fc40d781ae2df267ec65d28f2199267bc0a706820cca607c1e1053d2e5e1a883189447076c3c948f78aae143a36eccf711a50da600687631d6109f601d800b0a0a046c33240d781ae45ac0ab423dae7a27e2119cadf0e962b820c3c74b295d035e5bf8def02ae1b7411980d7030e243411e8afd20061f341b4423381ae055c47b81570466035c36e87fd04fa090448688ff11f229644368c0f0cbe5aa4b2c83f707fa) (ReplayFast.packedGroup 6 0x288e3b28a2293f31a5c4fc4bf590e62fd22f1c5590bc54cd61779524a63f00f4a2753098b7e4c7a971c8d72c9d480e0b29202a5af0594984529f88724b5a8f3c2dd0cfa22cc8f38e68a32f0d6c8cb51d38a46117a89cc8db0f3652ba7aac83904025892776c04505550286a2b80a084f31d8413c878c9d37120494f4e13ac462ce455795e51c0d37be5c095ff16d926ae5b18ae5155e2c4c4d58aca93e73d5458d40a181ae028466980a113e60d4c1ae96ad177f21fc06b890b114621fc74b8def20e64ffc4278eec93e72db489c80a113e6384c5df8fcb26c61cbc6d68e9aa273384c05089f301ae2efc79986171f96007c87896ed224b2c4c3ec8acaa1e3424c0f18ec7849e092c16982129c27028406b887f121622925dfcb7f01ae3dc45df8b2716ae2a365468afc977f028443f89f301ae3f2c2cb876126c621e43c681af05ee165c032806119d212ac39d4a8d8cfa2e0457296b1151902864f980d701420d4c7098915234e332c455886d10de21c43128bbf186e1a3ca394bbf862e0c640f28097177d2c165778b2316362cb4550933f160a2af4a7b80a7091650acb5f89b510ca5eaa709cb7f1672384c06b89f301422c9c1a98f7115fa3b1c5b64de98b0e37a2849c1dd1b1540de57e857b1d8e2d4caf3937718be35da763c57b16ae5794a1782e320ea1d845ba4e1381ae0284612c3531ee22e02503c5310f15268e16e857b1cd24d5c543964d254e280c4c0913917d61d543ab891c92bb4b8c555892f925e39a2050c9f301422dfc59c8a0712ba2bf457280d7234e2c9ca0b83a113461d848d390932249257657e8a071fc6035c8d3941712ba15ec5c08c2515c22b8c1eb8ec6984b5ac448a968319be21bc1eb93351761268e4d18aae92bb25745964a0781ae469c48a887b045e064447c88a3114a337c1f483fd0c4a0ce46d3903710663094a0b93f915ca15447098a06984b309457c4a078742281a4d1c3d700ee0cf44d14ec7906a49d45488ec692bb3f8ca0b8b2315ae4cfc59290f115420e847d5833d136226cc4d289bd24ea2a4c8d78c492c361614471819d04b21b5c36c8ba481432dfc4f9877301ae02844ae876123a62bbc57a8af1285e2c0a8e9cb3913e61dcc050895d0ec2035c8e98b2716ae50be2bd867d0d8a4d5cbbc51d38ec22d745968aeb0cfa39a45438a032126576a8a7c62b285d25767f1941712ba531457c495d92ba453c59a495da3a62c8c971895d16a5474e593857b17025ac45d88a91150649d4b2196f4814327cc06b887b121641cc47c88a3114a337c6d783e906be18bc81b835f003a505c801885915ca1544272844b1672028420bc3a115f902861af83390142474c55740a1963e105c050912a92bb2b845b986c512b944965968aeb224a2ad2a62caf515e2583c5818afb0d8a41d28a7d2cb15b22cfc8a78a8ca8e74ad432e54599df21e2aa10c62906b222aa99ac8f315214bee0418318a56b5a743c551f9af0e4b3440e51f786b2030a8f7c14502f1470e43c81af0f19358e1b080c286d3197c332852b0a1e23dc1b449f396fe358c06b8cd316c62bf44f98b6ca34f24543149078a24b0b8c1d0833d23a527ce3a58d63122a035c4f9912511560d7ca1051258e9618a4a1049f38e9622cc6b1891501ae1894455833906a60d74a0b91252c4627cc43589ad14ea2b2a892c9150c4a22ac43d822f03220fa4398d6eb0ada00fa1bec73109d613a421b837c9f5b0d1c95a4d6396fe358c1a9835f164e524c7a88afc9ee3242c7b84d639ac621ec48580d711493bb62cb8613007e05bc0b9957b0cc9358e75a8d6316ad3ad61a9835d2c5d358e5b68b7f1d6a58bc06b8eed1ac62bf4593867d1ea3505c5728aaf2d9e0e8419e8077224d358e43f80d71ac53bb65c096e91dda18ac00d8f5110de3eb2776cb270cfa2bf459c86c515ca2abcb6791251dda2a1a7d6d405281613aa75acfad1d6a2dfa7d6c0d710fe22a430995ad0e5e21fc2cb8fe501ae22a43098aff2a6a003c178887928e614ac35b8c3728b13ad657e8e05ac122e0204bc0590276025a6b9d1b501d259640b7841e9a870d844544c69a0ee2b42604c2d910d2302418c4bc18e9611640cd48f78016167c47b8664962b455457c4ad3989e2da2545d0832a25066e8d585aa81af035ca2b819b16d90a6e03891f883372dfc0cd80d705362f043f78ad31ae6400c63449c38742350c4df89c3148e2a2c58a4c698c9e2b942c880d70f9a2bf459c8b1316ea242c6344d7381ae5c9c5694c6990f641cc47c83d1106623cc5228c0a984b3ad45764bc181ae0a6c3f78ad30c9e5c9c8d34ad38336035c14d87f12d5927ce569968315d5227648a8629032a0d7ca47803b26591cce3a983cfa202354a14dc0d7053616441e7887f0c123434a8087330c9e5b34a1f84970b82171c5e0973529421dbcbad8fac8e67035c14d819b0e661fd4bd7962e8e67035c14d96d5079f066c06b83cf0fea0a6cbd7962f10f6187c48597271b5e4eb483988f927f20074020953c879f0a6c1e7819b16c62c4c57287cd01ae2ce443d890b275a41cc47c8aaf07a220cc7d58c0d2da50f3e5bf819b15fa0a6c06b87cd0e662e0457295e5079e0e848178db7152203f4a6247338b221a34baf95c322ce14521e7cb3917022c4caf2955716ad0a6e06b829b10f60f3c2cb91c30c9f165c06b887b1849)) (q (ReplayFast.packedGroup 6 0x30abc5d78b001d5e36a2b8b7eaf17142c73a8fe9102d5e0660197759eb2003abaec2e71241356e2bd8d5aab5f020c0578068990b16742858e5f190a5e1cad79404aea3077cba8574b8df25f8298dc76105da0774bed472b83ca1e321dcc2ed07724c6c18c81e5012e1caab90ce27152143fe87f88a4ae171d84281978724a6397cad78e0b0cca0464b4756db85da0ee498d831903ca023401856d58fde3d8ab69c79300821e32b66c65307295afe3b092672d260fbcaee803ead27499c9429521007d5a368e78276acc71be41f788fcaca719fc0bfc17f0e25585e01f955787de54829c3d3431836548401f9267a70e0bd408c9266aa43045c2f2942f80721be49ee97e09a8718ac3fa8d42a7bb142c3db5387909e09c4aab876d26bb142c40f53438dee4a14284884d256b30ac5f0968ca3eb1204270518791b620cc803511fa68634a43628e2b0af61cb43a582db13020f74517979aa0ff1db49ae50418c4a1fbc455503781421b8c35c903716d940fe21282b9083d40de5c08b39164e15ec7b6d7f11c093c963f88cb29caf22cc45c8b869c0b22e472b47a58f4a2df25fbcc9127b924be4d883328f4b2db4a2b8b7f125e1e945728bf70ea61d2c3a48e0515e22bbc57a8f2515ed38165fb80a11fd23f9c3a987491c0a3db459b911f24a64e1c5ce88190a064b348944f6d964e02847f483530d723c945ae8b55205e2a4c507948716161fbc81b8f9523ee30dc438831703ca55fa792c0a11fd23f9c5c08b75285e09049c34bf78ea61d2c050887b0dee1be448596d301421bdc37c83531ee21f3443d890b2db61ae45b18f250fde09045ba8acb1626420c0fd9487142229243d488332efe23ea3d2cb6d15ca2bf4a2b8b7f16721e944598b5717022c9c2bd90408f4b515c05086b90dee2bf41a98f712d662c9c59c87cd121621ec2bd8bf71e4a1fbc7b69437159e5c8458b88fb03f62844245883314921e927b6c8b320da2b2c58990832cc52fde2bd8b7f11663db4171895d17ee3bda7b6cb7f116619f42bd8b631c562574589862b155d389e6488a831432389c6044e57a07e40ba4aec2e323e924be5be889bac2e24bc4ae8afd0dc61b8437286b916da515c3a48753164e226c72b97f1189e1fc48d39521256a494a72bc9150c4a368e6278ad386ba1fd4455489ba8ae2c9c3ab87550ea61d2c48a8865167e2e1c01f8b6916f60e8444d8b19290e283464889a526d25a4c48a889b10ce1d2417c9787268a140cb4e91290f1606f43f891cb00425c2c19c8a8b832a18a4996489b8c4a1fbc44d495d96da2bf4497918712b9226e44d88a292bb585c497895d16fd268e0538a9e92bb22cc17c86e50dc21b8c35c8b27122a25746d189a315a62a2c59987f12ca52b4e7b287ef15a5268e4ae88b313461fc43fa8a8b1665368e48a91a713460d7445587230c4a007c01f82d30846347c1264a8b85ba2a2a58ad0831ded268e45983a105ba0be46278d1d19d65c2a4aec8b305ba588c4a98a1915022a44734936b105a1a14bcb8b809137226c455492fac2e5b34a2b892f166a2c8c5a98af910ca1ae417c8da316e2268c58a895d1cae39a4b5f8a87161e280c507928d096a17524d1cb7116462cd443d86f70df2242c01f83e911f6213c6ef895d20fe0d7c452492fa8ae2bf459c885f2daa1d2c17c9155164e1d2435c892f2d7e3db43f88b7f16ae50bc5c0492f85f2455449787f113462d7481b8b5a93470be48aa892f0fe22dfc5c0867d13453db65b395bd2e960e847b68b6eaddb38c47d5552196f20e84a90492f96ce56f44978aa8add34b3440c56d58dee1be4b6a56dbada22cdab6ac87b12161d4c01f83e911f6213c5ba56d3ac3e5b469fd803ead9b2ce457e8b2728ae2dfcb668b56a7f70fa49fd56cd8af6479ab5fc62b00361fd480d870702ea05ac7ab4d0390ae340c71056af8016003417b56ab8b0a123477b56a78aa248d2b49c66726ce16b45f5827f1789593e16a81e1232d58a614e87948317189c0c58740ac3b11c4018561781422df2b08c0790cfe16b2b04c0790b594c1e2be93069f2f20f47cb437b8b220dea539c7d514e54c6600d9318abff235cb264fd3822a3f4a82fc8b720bd202e34b880a98a71f84629548987865222af8c7d12da551ee2be947aa7ff220c9ff4d559aaa1a9446555d7908e21ec48488f90ece1bb4aeb88fa85171f4c145541d916e50721bdc37b0b8129f63eb8a7cabdb1644bee5431823250c298cc6212db535ce1a88d729fa757747e94d5d83c64c62396c48f1ab90df6396837c847b1a5c11e55db87c65a4a395c2ed0e552d661798b589017202c4fc55cd8b2e5b42ae1c76b2c39343e3f08d0eaac72214ab1552f829254baa44c02b29114e5e3e7939680a70be4029491b8ec2246aacdc3e32d4d2eae5f08baaab2b1f4cbc6558d805e5842abdc5bf2b99559e43f96aaaa171d4cac64cc1916e3302a3dc8b12a1551de00694769c1f19a4707508d8de651ea0fbc1f721193cb643b8f2c8e331a6438c55498b1e5522aabc84f2bf106463778190aa7b0b54be1508f8b3a423aa92c2dd2c2d53deaca9354a9d722ccb1454c585de57b2a5cc90d29d551ce2ca94b8975f22145d7543f8b1e50faa22c75f288951a62e69566a8971d94a2553f18b2a4fc2a27c59128d1511e440944698bb221462e513f869244fa8fec90d23f9) (ReplayFast.packedGroup 6 0xfbca908d9a888f179c223941e93bb07242d34447962a27742238f3893bb179ca0f84470bce2c5405086f50de21ae443f9457170258fcbbc835d1f8a1fc45498617134e007cbec8b2713ba06f412595b31d8d2776a0b980b15ca2a3457a8aa707424f0a2f3cb15088e028435c887f0b2e1734a2b85e70c263ce475a8f2311521f34b178b7f1fca321443c8a690e9201ac5c08b2716ae19f4bbc8a9115062db45b78afd074a0e8c4ee4f399f961cbe1a9835d2d59179ea2b85e7162a111c05086f50de21ae443f85970b9a2c9c01f8b571d6a4a947f2872f190a21e4b8487492f8629a40358b7f0cfa3ce45b68b6f15fa0e941d18b8113bb19f4bbc8e0515262a5c2bf8a03148e28c42d98523123e373c4ee90bf03fe3d1c3d3883f1e0a1242642c87505e23214007570985a63f945ab86b920fe003c5bf867d1e722dbc1cd8319062e021c0ef8f4d0062106c28182c728b91cbe95285e728ae2c5422380a10de221fc30b872f10ea321497952a5a8ae111c05086b915ca2d5c5938b7f0cfa3ce47348afc9e735df4540472f8b2e41fc43c84ab0ede5fea2f3cb15088e02842cb887f0ec221e42f396ad05e23f9437897cb001d179e3b0844701422c5443f835d1f8a1fc430b801f2b4a0b4c952824c888f2c5439786f50de2111c2f38fc92b5a184c43f85971f964f5c06187ef1e72228c17a8119007e102cbe6472f962a111c3098fc90bce21fcbc580c32b59111e2238fc90bce1cbc35c963faf8658fa9c3c6170bf11cbe7e48b150e5e2bfc2f3844710fe165cad693d7270e1d8c00781192f4619941f1852b04ee535c9a453878b2e21fc9eb887905da079c3c6824117cd179e58a8fc90bce57249c3887f0b2e44f400795a50eda142cbc355c98c2621fc2cb85f90bfa126c24b913d0b2e003cb9a97ad07c650c29c3c6f50de256d4bd645e79f922c542f393871f922c5443f8597227a5ffa9c3cb151f92165c43f93d72dde354417a95c90dea1bc4ada8b151f92165c43f93d72dde354417a95c90dea1bc4a6b803f04e2003c1ca850b0c9a4e1aae4cb150b2e5c243974447a8ae111c1d78f2f298a56b4c0397fea933006c8cb824d1eba06aca4c83908bcf1bd4378803f30020f8cae44447962a515c1ae887f0b2e3c8c22386f10dea601cad68fc50fe24f5c30b85e7003e3b1c0f0980d001e0bd408c803f2f9a01a41d9809ab0172ba416d980ab01b56941f195a52aa20b4c235824d29ae00c415e81110729602e5748ab330130cf47245807962a21fc37a86f128ae165c89e9801807e0f8c13897ad03d5111ea2b98012b5a2c541ae8f230e5e515c43f859719be3f143f893d70c2e007c22383e308066016109824c888f2c542cb887f27ae2bfcbd19803016e180c00784472f19600e01d8039022e003c3db82770a562f5ac00cb1528ae21fc2cb913d30025ffa791c87f1e455ffe58a8597280a5ffc00797ad02320f941f18ce9007d600658a859710fe44f4a2b835d1aa23f2c17a872f2dde5c2635b81112e121992bffc44725215fe65b88b670e965fe29ebc76527ad5f36be68396affb17f42fc80b1092e559ea4a93d7001d111e22384432acd5fee00780b10bfd3ce600780b71e71559e2cb95670cc95fe63e88c40a27b0bcc89e57bf8052276422f578b8b2e17e42fe978b09365efab85c5970bf217f49be970aafef13a4273852d0ae55fce1ac9144afd3051c46957e78fea5f761b09144afb31fc41ab90f0af97142c92957c3a24a2db2bdfd1b9282b1994a0a865eaf5f139c21e93f4af5707843ca57978e2e34847a157958aa61992bc6c4370f155e2e2cb85f90bfa10fcb85d1b90cc95b3614e81eead7f165c2fc937d0cb954ae3fa88a2aa0b23245ed850326794e1e3b08e5ea24f5b34a2f4b15962a2ce2720ce4111b9447e89388c6a1ff46ac6e34d2f8e961f446974b1591121e9487f8fc7075e0d4c58a890b07ce3dc4acd841d047254a258acb1521fe515c5938b5706a622243d282ed075e0c6403582f906ca5e3433e8dff14062d8ca31882b2bca2a1c33e88c71db652c287fcb15283e22243d2945721fe21ec9c350ff962a515c5ab8b2716fe2e045b688ad0cfa2d8c88f8ae4962b2c541a988890f4a0bb41d783191f8e0794797950510f6242cb5983e72a5603a487f5505964e515c44487a5162a3f1c0ee81e506a60bb41d783192a0a2dfc890806b16ae19f46ff89ff19022e0436294d4aa0b0ebc17696ef055e00c43e483e507c6052401f8be38a122f8a7abc35f0c5d2c565938b6d28ae3d5ca82887b121622243d283e711fa1ae45bf857b16ea1d4c4578ae50e420b6c0618b14aa0b2db459394571eae2d5c8908b810ee65ac436288db15262a445018a832a0a19f48958ae51bfe0bec21955058d8a15ec5748b7905b641d27abd45711121e947ab887b2d7d3d5e5938b6d11121e94b7794d71eae0abc17a8f3d2f2d3d5e5c088890f4a0f8c1f283d11eae5e542bd978b2bfe2b74561803f15260b6c19d85352a095bbeb77970aaf175e54bc6876111121e94bd583d12f4a1d84bc697952f560f4444487a52e16535cbc582aeaf5719f42bd95ff1abe4d5c3f78b12af170bd4bc557978ec25e2a7abcb812f1a1d84a2b8f5716ad5c2e5f0970a9eaf1fc42bd867d17ee1b145068a2d0bae1754389809d210605ec7ab8720af2b515ca3140c386be))) (q (q (ReplayFast.packedGroup 6 0x572432882f30d362f745ed828984ce0e5a0f7c1ef0f7a028443e8be107f621e4144800e960b5e8473b47bdabea07ba39dcf931a3e30c43e1447b858e216a1fdc59f22b107be0508fc92f4607bc2cb83fb0076129cb71873b0c2e02da1fdc0a11f925e8c3de81ef07f656b4a1e80a087f7165c7e497a310fa1f8c9eb954707f6506a0f7c0a11f925e8c3de81ef08f62c14ad94ba989462ea2582c03d15fe21f43f18a29160a1e343c581ab0a6209dc9b64b059092401c83084a3001d1ef68db80a088f711ec0508fc92f4607bc263c4c72b5915d61768c26898f21f43f1878d0f16506c21b853117b2003ca6b8f7a88f702841fdcfc928790c864888ce083df02849d381ef29de0c84ae495ac8643028443e87e31452353c5ea41ef9806028443e83fb10ee16745e3800f064211ec3f4941b26221ef442d82bb17ea0b0458283910cb60ebca6b83b1098e07bc1ae824c88f72f1c19083fb0b3a300c2ba84a908f50c8605083fb0b3a21f46018bc7001e21dc3f1844506424c44088885b17ea076c5efcf1b00612f1e1fd95c918060284a9093eb17bd0fee60180a10cba197c08b8bc7007e0fec5ec946d001d0fee38f887d1eb210fc1d8941b281e0e443f183fb2bdd2f1e6019355178d572648888d0ab6b0bcca3655b39f6256b2ab3c03d007616745f4865ca9df300c42493552bf150f6a9084d2a8371f1c3e082c510b5503e43e87eb04121f1a23dc0a110fa2f64007847b10f24c3c42d8b050e3e2fd4088865b072214cc6b853ebacda401a9edd66d2e9d4e9e0508c03236d4e3624c9476935726ac5ab53118f86082c0d9941aa61f21f487e974f03664faa893c69b17b62f741359126a0832c845998b692b8e44b27c9c7c720321f0273ac49908ce290a222c75f095211143c64d4f8aae154c3e04bd5980619742ce96191b0928a63e1855b0f8d1116b0c87c6864319847c9844481430c8458a86e3014221ec8f8489b8cca04641c4949510f11cce2a687448e63122c91f4727805e1a3c5ea4321962a07ac43f86df0c1e028475a8915209e5c2cae4978a83d72c54444832103d6226c572891506a6410439941eb962a2454190862515a607ac1768fc7075e0d4cacd95292082109418c93ab032a025c1cb41eb962a24546a783210c4a07ac1f283e30e4e00fc370856d0e7a5bac9b388a710da56ca393c3e3122a1894820943d07c60f9439841eb9f921c9cad68b151f9240dc51486e1007e09c44cb97a503d528a658a83210c4a24547e497a32faa535c4c28f3d1ce91c9e58a89150642189456987ef234e228c00e887114521b8437293270ade1c9ca6b842107220ad401f4a298c4a24543f788a310e221b456997d529ae1e2c1c8846714514ade75a95ac9ceb39d400750378dca54824cbc2f5132d3ade5998b0d16be5a445624b61a56e2d82678c86d241d30a6456938c960b1c7ca07865e951721bc988865e8e3f300c13682632ee90c8658a83210e3e1cce81b8afc8e3f2c54444889b15ca0d4c48a80a10dca1b8435c8a8b003e4f6cbec97c3160a1c7c59c857b23c51c7e3b086b10e3e50043b0841d05760ad440c471f87e22174614841c8d631d8461b83c12e290c8658a83210dc21b9448a86b10e3e1a3c9b3803f05a25f12358cb1506421b8437289150d722344358803f164e0f8cacd8b7f170222b459c857b0e662abc7038a0d192226945728cf105b601dc19e8a19060e1df45b14733922a469c1af81950c524cb43fd824308451ac658a891511a20c8437286b90d623adcacd83e31516448448a873324aa36fe1ae97429517469c1af81950c524cb43f880208e670e6c39987f1234e5adc5724733964e5884399489d86be2a2a358cb15122a5bbca6b86b105da3f1c1a98f2f2b360794a9483190062050421246b186421ac4b778b150dca1b8443895b513091ac658a89152dde535c19086b919be008492a891506be4e9a26ac76128bd0ee631491ff0ff6228a190cb151d6a0c84ad68321162a245475a84d51b7e1a3c9b3930f004222741dc86b1261f0d743f882d503c2469c00f824e9b7f21bc436865d2d3a1e2c44b96d889ab0c8458a89151d6a337c01084d50d1e227435883b986a64f6c1dc46b1ac4636fa26acb15122a337c01083211d6a13541f283e3113a1ac42bc8be12d1236fa358cc0327ae19745f4800e89ab300c58a891519be0c843588eb5261e4f5cb6e84d4a61f2c54010889d0af221dc5f0930f012e36fc1a993349b7f4484399cb8116da5ac4be18ae505b62ce45ba87331625135660193d710f2197c32e967f041e0bb408b8111071a1354018800f29de2fa226ac02f17cd0c8658a956706421a3c9b394d71b7e1354b1a88730ede5c2226ad3671b7e3cf426a97088643300c9aa832107ca0f8cb1f803e8643300c9aa8320a7870b6c9e15567962a24543b096ef2d864d5423b968f0a1215c439e9567112e1e2aab3d6c32d1e1424b77956710ee57d44c2568fa6aa300cb4756c3adde1d849b3826b2c6a5b0abbed45f26cd5c26007876d0a164d54347847f102e290c76484aeac7f1424b47530f8cc20e64b4e930eaacf4d546019566ab6758d4ad6530f835a4c3aa90d3dd022e5e8c2f2800ea7bb00e401d93dca54b079418e4f3986c23f1275ac90f07792c5658a887f088e1bcc8f880a0990b0f9c47e4a8da4ce56b22f3c03b180a) (ReplayFast.packedGroup 6 0x319e3f78c6691432284665925491432dfc801859104823a0c03592c70116065ca0b842308420ce4450839b0b82199c88f8ae497ab2f5447b8d79274e003c3b295aca74f23dc5ea8d790ec656b26bcc90b1bb92f565e488f6845f1a3430d86e3045e48e494b48f7a622242c43d859110f223dc00482f317aa00fc37b88f90aae50425eac87b12164c4447b8d790b2221e46ee81af05de00249d683e9045e23ec15d93871d062f529c3d2c7012935e69fd803f0dee4ff247bc87b0b2221e4988890b1af201949c393a70dee478447c869511ed4e9e2c8887b12164c446bc887900ca4e1c6ee805b00164eb401f941507d21b8c47d82bb1d06228cad6878b0b72561a741c591008217242e392c51d054e1e9fd803f19cf1bdc6734d79a62221ec2c88d790dee003c28291f1282135e643d931112165b446bc4dbfa6da122c4328dda9af34c449d68d7906ba4a5c01f814386ba242c43d83e91b7e0b4c47e842302863d326bcc87b0b2221e498893ad121600fc1f4800f045e23f447d86f305764e1c25793a719960bdc7e48d792b594e9e2c887fb20a6090432585c90b824b1c450954ea70f4eb4232861f2d6655329b6c48b03f60d0405393b128a94c4648586f907d641ca980c84b26014c3e2548f92a1d321f487452b7921e228a8f9c87d094a4e1c51051598b3a142ca0850fd8f1656b281bc84b103d09f68128afc827f199432e813f04f90fee050887d01360fec37c91f090b7003401f84a910a6402a1fdc09b07f6028442d87e30dee00fc1f6926729ba240cad6485b81360fec37b80a110fa2a3442d803f07da499ca6e899712062f1c7bdc75f2b593d5e1ac8a609ceb2cdcb218d5a951b1dac179803f1836214c988485b81360fec37b80a110fa216c3af800f2f1a3e4a42dc09b07f61bdc050885b120600fc44dc3ed29b9216e04d83fb0dee2a3401f44d390a6003c24c8fda87f7216c04d80a11b0a0fec44d87e31cea134c01f4e7581421f8c42d83fb236e216c1fd80a10136361401f809b014221445f0800f17523ba4a0243fb8142026c6c280090b3e0464601803f0cca214428484fb1dd20fea6c2c3ed288d226e0508e750ed6026c43e803f10a228a46a7890103563d5c6c2889a9eaf39d401f80a10136134e4288ee909a539d604d80a110fa46dc73a4eb58a5e15ca73ac00f18321ceca23803e9833214425187c090b7026c05089090dc608bc6928c1881bf1d7c439887d093e184cbd785ff1152037c00e409b8142026c3af8767283d1a2e15e8996898f00e400782f518b508b67ab88a48137026c345811702ee131c2f28be101361a2c0bb8117098e1794050887d045a1f8c3f4887905ea003c2858f7b0f66205a116c09b0d1605dc08b84c70bca05ac0ba86f50dca028443e885b1aa20bd4007850b0a2a39d4bc68fc910fa1f1ca3b844906ba11ac7e294d70d6e18bc20d8149045a03c242dc09b0d161bd42638fc900761ae442d9037090212a421f881710663ad281bc09b0d16216c0bb8117098e17940508fc90d7221f43e088331ef6003c17a8997188a204c1cd85150cce2dfc72d8b809ef7142c2248e770a29396e4568e5b11b53ad65c08b7f115a236c5498a0f1dc539de298847e90b7026c34586e5014205dc7e4811717661bd435c91430e41131e04d868b02ee045c37a80390142216c62d8877098d216e01c803b10b621f400682f31cee47cc98844c781423f243d6809b0d16028401c8177022e316c5ec82f51f9200ec43e941b087e131c28a468b81421a2c7e480a10f5a026c050887d1e3600fc39d8bc71d6a21dcb1e4eb5814256d4050887d01363c6c39d803f178e265c5fa8f93001e3ad421f89151ef6108439188a29ef7028443e94d70d1e59943314f1b8ab215743e04ee39672588c2ea4eb58e0e551c7c94c5bad1a0e625fac2bb056e1f0a5e3c2bd05821f0a328d3b510f1134e32895ac8137028404d87670ebe134a393cadf16663eac55441ef978e2b9204dc0a103de026c75a8c5b0f5a1c9c05081ef0136316c75a887d145206ac5eac78d2b592f1e5939623160b2d8c5578acb1f5a2c4a393c0a10136316c3938bd501411c9e0f780a101362f8401e887d1452353c32e86650d1e4d9c08c800f094611243e08551041a21f43938f9d08fd1c9e31284e9046222a204dc1ef0142026c393800d160a165c48a8ce117ea1f8c3f484a91cee00fc619959b2d9a2f1a73bc2f3001a002401c83e510b64c3a5fac87d2836228c31284a8978f0bcc0d581ad178e43f25eac1ef1d6a1eb25e3c47b07212c165e3872783de3ad4050809b0f5a026c050887d17c2506c3de800f086e1e2c269d2b703dd026e050887d0136002400687270fd256d42cb84a927b602840f7809b1d6a0f942694727814207bc75a809b09a621f41f2873a89a754849f5409b97c2028458287e903de1c9c2b8809b09a515d6771800e8137512401580a10aea3ad401c93dd206e003ca18816905ea026cb3886290e892c160f78eb5014221f458280a110fa2f849ee929a960b1ceca1e47bd82322c1460141ef81421ef401e81ef10e61da43b58767001e046460186650a563f241fdcaff0d6e09dc0a5934883df1ef405081ef07f62f5432887ad0142194443e8a2903563614ad646518a1219425eac1ef178f0bcca3680a08ca3212461543fb83de0bcc050887d10f2)) (q (ReplayFast.packedGroup 6 0x11d423682f70482112c8b58b7d0df21bdc35c880b00ca043c02f803f10f200c43a4878707d230e416888f5053e26ec47d883316da2ce458990830faa45dc6e949bb87d22df447582c90822102c0f880f100222db459c8b1321061f5452587a691eb2bf4128885b96da2c4c5bf8ae50faa222c86f95249017003c3b291c28707050c37986e322d60adc2c890212486170431980e901de023c1c188e711ea107ca6384228707164450e8c15143a490c37981430dc616442e08633010a0adc0078763137621e215bca1d05ee050c5be82b70482359c23684752b0e4cf4088803106f7003c1b4c1db1b150ade0a182f70de61b8c2c8837b11ea239c438886d143a490c2e0863301de03a437b84af083e108c1cd8bf30b2240841b482d3056a0adcbe181bb037a5eca1bdca1d17e616449eb86f302861b8c17b86f7095e0fb41b4d2430b2217043198085001e52542c884490cb213fc5eb82632fc600c217bc2f706d21bcc3db4369943a1d7c17b86f3110216441bd885110a60e0c405836928b21e2c67e85b90bf90da617b8a1d06f62144429838311021bcc40594a10ebe164402087b3211a194ca8e836890171d7c2c888790cba197cba08ea500ca56dcaa38f34870722043af859110f24f5c17a800f08da35fc3f3946c86f7220450e875f0b2221e417b86f32ee60dec1c1869924a250bc3f383eb2a661f021c1d77311021d7c2c888790de6197432f94472f2205bc032803f00820e0a1bdc6f311023bd217bc2f706f61edc17b859117da211c3b388810dee1be4536880b1faa12a4ba7804100b6490a1bdc2f706f61ede42395770ece3ecca1790328aeb3c64961437b91021bdc37c885b05ee1d9c4238bf302860dec254800b0ae90dee44096811f250bde4408a1d0ebe164443c82f706f61edca1794590cba199434c80651d861e2c01d846d2cf22e649da87c6a8b31d7c6a79458973346dc5cc800e844f0b5420d8227053d0bde1bd87b71102050c2c88a1d0ebe1f9c43c804128ee1a6492888510d1a52842c888790f2657b40ed836900ca0bda928c143285e22042c8890124a24ed401f8ec32f2a5572a3bca1d008222042c8875f10f20dec3db81430cba197c03295b7248617040858ea5001e13fc01889bb0c3a547404a54478b22197401e80391df256da928c881007605bca0a8665001a1da421f9250a85f0fa4a235347920a56b2922d791120124164828ddc943b56b42f1c9071bb90dee1bd880b0bc5270e440885304121f0ca1787c4901722043af8d7f08da51da2f1cbf325f256b21bdc1430dc61f341bd86670d2e1edcad6875f0fce220437b86f910b6164443c85e3001e0bc45be96ff2c01178ead6846d16fa56b45bf888b14e22a0cb6795ed0f250dee37b86f9007e220437b86f910b61b8c3db81430bc61da43af804106f6003c9a392428bc7214c44086f70df2216c37187b7028616442f18879101612a44e1974e901716444dd45e3ab5a220437b86f910b61b8c3db81430b22202c43c85e32cfa1ffc4dd800f1387016c03289c29377002c236902105ed178e2c885e3086e10fcb9492448f6f1edc3b3884724ce2fcc7d995f32aed23461f689bb001d1ede3db88810b2223446c28a1d0ebe4f5c3f3887905ea3bd4428800f28db164443c82ed27ae11b401f83ef022e5a6a50ed6c511a2361444085910cbe045c6c98ef491a31bdc37c803f110228743af859110f20bb417a81430f6e1f9c37186f90dee216c1f6800f11a211b492185c10c6603bc07493ed25370ec4168841a943b1edc02086f90dee00fc0a188810df21bdc42d86e30b220fb44688a1d001e04644e18ffba68e170250ec1430dc616441f688d10f6e1ffc4298ffb0ed259f421f8663022214cca6b82d3143a00c2468d4a10d2a19341318bd68f6f22042c888d1183251b43db4c198ebe11b49eb929a8f6f3614ae8916718321edaa36c8d111021bdc37c8d67151a59e47c987690ebe51b47a74c1991021da460c48d19afe23421c1c881070523464688d8511021644ad686970cbe19746018117007e0e0e6a7876b07053afe0c48ebe91a335fc46854c18412556a468d4c12b5a241c46854c187ce528434a864d17ae098c5f9450f99fa143ca0a802d281951de37b86f9261d51b634a933b00823e4aa24c2090f8950f61769647076e0a541cb542f8ed212a2860c75f2181506e2c8800b05ea0464bf080bb1806503e2dd8068a3a34744bfb53eb8b2257442dc9354a2c316448b053db8c463ce29d3c591274d4ec603586670b894e9e37b884d0a123ecc332876d1fb9339e9d392670b22339c01f876d2bb94e9e01d942e99cf499cba5800f007e046467352c78016003417b8fe0a3e3099416782c89d0702142e34b8b8c460d645c58041115138b68b3881a9b4f188c8ff4d79a5d20e525eac61f2a55270e2c8962b2485050e485814313862efe37b8d249387242c0a1822f11ef4c4401f48a180d60332117c3e929b9050e6bc9311275a242c43d859111ee1d245ea8009028600f437b91f120e623e45df80d707a220cc426855719963dc445190032cce1994a0b835d0c3e199c07e8b391b4e08bc5b88acf162e4db4559422fa82e08bc57c89c315c108bea0b8acb155e4db4589414397aa23dc6bc822f26224eb4485887b007e0fa49fd814311fa23eca608e2d0d721bcc15d89971142) (q (ReplayFast.packedGroup 6 0x19209fd0c90b2200f4284813f001e206c738808b259a5cfa2b2d3552ba256da13cc1e520f906be525806505ee164460f81af11d2035c13c888325e23f943058be90aca00ec6b994a10b72084c3c888331daa26ec4458a771492007c5b1874b2a7a3914565479187d65dca2b2c06514960bdc2c888831fca4bc401f93ff176a33a44268509027e4a1400786990d2a16e42dd8ec312360ffc8248a6a84f30bdc0d78065028609e4be18d5d171109e60d7814300ca292c47482f701ae09e45f48b13100235fc3b08565089657b43c845658ee6222c53b89e914e22a0c59c8b5715fa420c42d9055116612ec3868565118e0e8c9774d7f911629dc4f48a6f1ab229245388b3916ae2bf48418b63116634ac3a582e32eca07ec0ff8a19148247346f4929884f3050c0328a4b035e23a417b80d716fe164434b827926aa574481048e9835e01945259507076e00bc17683e7055d15de426850918564e9a0d7cc1f00ca0bdc5db85e30aee23a4426803f16da26ec4458a71150606bc5bf4d73a6aa197c255816d18f906be032884d05ee220c52592f10c16035c0d793eb2c1a33562c89162835f1d84441878b0f1a4f5469d846d035e55bc00748e98aee0bdc5db888314964bc4305801f0bc6035c60f80650b225dcc74b83eb08060ffc01f8bb519d2199c2dc88e92efe0024109824d174115de5db85e305ee292c2bb8be916fe2c4c41980d719a9339e59895f116a133564dd888b14ee27a45378d59149229c45418b5716725b3c8418d532be245e43a48b630e1a3dca2bbcbb70aee178c17b8a4b183e01945b6803f07d624044368b7f1376222c5388a830b222bf45728e690cce205c9aa97ed0cbd15de525806505ee16445da8509027e1a5425685772c912ede52580652a0e2edc1f383b11e7a339a5dbc697176d307e5258065109e0fa4480886d183e5d6ca504c1f80ca213c01c803d149616449aa922e9497050c5258b7c982b1d54b554a4b8df21bdc01f8a4b1625302ea508b998c965db2525c6b90de61b8c0a18be900ca213c5cc85911816292a5cccbe913761be437b803f16261ae43798be900ca179c2f18b7f111629c45418c0b2c1a2e62605c44b10b62ce25ccc06505ee1bcc37b84af14861b8c0a1884f0df25ccc5cc4be985ee2db25ccc00f0b223fec9214a4ba0422416a50864b2045216e3ea888b14de356453b8a4913d2122c78a84831b8212ec8bb804f0156219429e93648bcf499c5f94065828601945be42558c3a46a2032c25500ca24342c8868d0cba2414655870b05ee168c31b8a590bce596442d95b70a52574cba08ef9186e23e42a591b507fa1d0a42dcb7516fe2db442d89bb8faa2c4a42dcafd111629c454189a52d9e2b9419f83a11e1e42dc14788270d11179e48685910d1a197465583e70232485c47f95d30aae21642e085c90e3e0aec30e8391075e4e1a12dc1e50f29095612a814316f9095603282f70b220954a5086950d2e096c441885b0bce4bc406b85b92b5a0794381878b0ec6564242dc25b11060954a5086970cce019417b81430bce4bc406b860b003e2dfcb678a871256222c44797c317120ce4405c2d51f49179e0a182550d2e096c441869529421a6403282f70b220f9cbb997a30bce56b49eb800f0ec611b4764878b007e1ff40f0951e84b7202c12a86950d2e096c17b806501ae5284ad681e52d6a52543c6480b84aa1a5c12d8667056e2dfa12dc14304aa1a5c34a94a105ee0f9c1d8825b05da56341c885bf052a3ab43fe97c311161e5453b8ddf14923adc4058b7e84b70bdc032825529421a5c1f397a30cce56b45bf8ae504b652543c5846d001e076c5ac425b867e223c53c8a3114de2eec53882db04fe1f3412d8dd7065e2dd4541928116da2c4c5ab8b3924ea080405585cf25fd096e19f888f14ee29e45188a4914e22a0c5ba928107522db45898b571672209c60591092e0909663e787d51619095617b859100ca19749be865f1376292c2c880650cbe03f432e82f70286178c5cc8be92af6459c77c85290a6a1714ace863304aa30dcb7395fd06a2008490180f084ab400c57e825b16ea2dfc5ab8b3910b60adc34086c704aa09643418bce97d30bdc03285910cba197c52585e31732035cad695b71b361e2c436924497330f9c6018111022e2fa400782f3007e13ecad84a4b85ee1644032865d26fa197c4dd80650b22197401e8ef9007256dc2c880650cba00f477c814320420fa432f82f70f7a1c7c50e9495248617043c584510ffa03bc07482d32536106c7ac8c1f001e512ca8149bb91065afc301860b237123d6048831e901720845b58b3716225a44564438385e600fc136827b98360e42032c1430de60bdc37b84af143a019433394a10d2a1a5c325905316fa09ec5bf838310da21c4405957b056e234661b92a490171e2c3e687fd11163354b16438396fa164415b8703186e0794729800e856f2b94b678a87125638e213dc0650c9a528437b82b7183609ea15bc2f70de61bdc2578a1d00ca192c82986f911a200fa032ca1d02861bcc37182f70d72164415b916b20062df41c1957b08ea561c2e280fd0c660194473880b04b62bf2405cc371ae5096e1718b6d16722c4c5ba8b7f16ae216c3ea8f150ea6222c12a825b01525aac495971e80cb1bcc0a186e3143a164415b83832af61714319958701fa) (ReplayFast.packedGroup 6 0x52840a185911bae035c4788ed50ae62eac4198bb709c216ec0dd4bb7971212045be8231976e222a0ddced5148613943c8800f03be1dbc1778269063608c40dd4dd78d2e08f4167d267059d352e5c49700983f08f41678143007e3ecc436890107a22df4a0b888b14e229bc5418bbb2d9e2cf45598ae906962ff20dac23d01121edc0da80d71daa046c11e8089036a050c3db86970cce2e24b814bb794ee29245b697f10f412eaea5097b12e49292e4458a7114de2a0c5dd96cf167a2acc574834b2cdd06d611e8089023606d434b82ce929b220ca0148f180761424a0842cf8aee585a0dac23d0f6e1a540328591007a00e4933884f0ae6035c0da82cf00161e3c43688711106205c05d84b10ca6503c270478f87d22402167c23d007a00e4933884f22b25d8a0dac0d700ca164431085c709c213ac04280d522b239cc258411b811208f42c893550cba197c28181b525a62534018811b059e5e4400795770bcf1dbc17781d904d23ab4af042cf847a0f9c876411b8072499c08d41b5811209ec03240898112192ca50823d2eda2fca044c5e70de608f40328591036a0224be892d3129a490cb94850b0a06501c5db803104f21be437b823d00ca050c3c8803f001e09943b782ef2d7502260448bf2844f1fcc3c74089811221b411e884f0bce164492197290a06142c37c86f711e25d8a044c23d109e179c2c892432e52142c37c86f701121d8443c805b2ec5022611e884f0de606d42f3859124865ca45db94070a06142c03285c10c42050c37c86f70d722e243c897630112016c7a6803110f209943a48b7d111629dc5378a49177635645b682cf282e0fa416481f1044e1e9c1cd8a4b150b0cfcb834a4b8eba2a6c9d98ad8836b2fcc2f381b491e3022447841b5847a211c3b3888100ca050c2c885c124862fb482d972900b6142c0078a4b036a2a122f3c5e70479287602d800e847b08f4032917b268d096e793841a847b019412d8473047a11bc13395ac845308a410648e785e20c62133c6972f31096e11e826711ce28740328591183e035c7b380d71756096ca504bab8b22197c5d595b6983f220460f875f0e0623a4760800e847b178c032823d08e656b211ec14316fa239c032823d04f65284133905b01ae1e2c3b285910ec6003c43a86971a9619946509415280e138401d97e50c4216ec96a4d4ba0b6199c02c85c70c0e5eac801902b1bae223a66ac1e1048d08f6b62823c9943154c21f9414847b239c03285910cbe08f4ad64bab9b3605bc48042f786b63f0213dc5912a2a3352133c8e704f60bdc7b78e3917560bb4a5083b71c321c7c133803e9757239c17b827b00ca11cc71c8f6f05da164432e865f022e2eac01783b70e3e099cb974bab8ad25e0238fc3ed2f910bde17b95ac8acb1c7c93642f79a9609ee0a18b7d11ce159471c806508e60bdca50859104f6171c5d582670232021433294070aa6138427187f300392eae032856508e6164413d85c700d6239c3de8ae5067e0b6ca4a878b0f261f340de8ca084f7239c2b28e3900ca11cc17b869729421a640a186211756099c729886d10e22e343c987f314660a7413d4bab80ca181c31080092835099e01e806508e652545d5878b03b6099c17995d49ca73bd46cd885927f252540cb878b0fe60d8c94d4e3998ae019217bc5910cbe300c08882f69c330fbc08b91ce8acb5b142b24be98526106a2b2c8e72b5a0194601856529a5239e0a18b7d00ca287423988e729421a545f481e52a3a5ad4a4a4be991ce528434b866700ca287423986f90dee2fa470c92c5007e0fa416896ff1116223c3e683392c52106a70ccbe911ce1a5c3338065143a11cc37985910c42315c2e38085292a2e343e687f31116400c6ebca7115065b3c70c8b7897d3239c32686952942019450e847307ce2f5c76282952e31239e0328a1d08e61bcc2c89119248618845f4894d22d6239cb948c1f1bae52543c54dd7a0061f343f9888b202629bc5dd8dd7166e2bec5b58aad15920b8cad34dd791162db459c8afd1bae2b2a70ccb3d16e22b3c5808dd78ea629f2473ca1d0b222fa437c80652232188423992d3032e253437b82ed07ce0ebc1c8803f292a0ad443c88e7084135e63af93b697d328740328473248601ac2f18be91af2105e5bf841715c92fa650e859100ca11cc92191190c4211445f9814300d60fb45f482f52f9a0e6c6bccd791ba729c46c5c88f1aff0cfc5724d79934a2b9419f8e1897d311cc5f482b504da490c2c891190c420bdc974800f0282106caa887f306c5307e44087e528b12fa64cb85910b82490c31084511af1292e4408a4a976f10fc7fc451b8a42146c3884a4b8fda0824269876b0f85246e5bc874d16cd23a624c84488f231fe400e84e48acb00b423782f686f7102c208932c85ef16442e092d9248506be1f4884f11fd01960a18b7d0aca019452581af0d1a4d5465582f70b221e4406b88e909be04541bd48e980ca16440d7868d176a5e4c0d7859114961a3432e8cab0aca01945da850326aa1d84bb54791949606bc032868d0b222ed465592672ded15962c88065035e1a345da8a4b0cba140c2b893551956159401c84df022a5f7c00782690ede1e447f288e510311e4652581af0b2201943468bb50cba140c2b88cab0aca059439f861d26aa5f1a2b2ca4b035e16443468bb70aca))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c4445888f0fae0cfc2f38aca8caf15ec5fb8af527c22d52326c57509a6016c8b58b8916da2dfc5b1888b14e217343a597ee8bc7596432f44d384ce45ac93385752b5a178c5b687d716fe48545ba8acb09a63cbc6e945e799662b922f1d16b0aea499c1338b75111629c45418b6d192215ec1b28b7f242a49d49408dff24420bec41394b08aef1b1c919457580ca50ba092c3ed120e0ed447e8871024915965ba88bd16da1d4c02d8e8689b3501caac41258aca1c7c5ee411b8fc61d7c7c9406597e6019408d805b0142049448592b0847b1d9c3f59300824b016c050876710f6213c37c86f70de60b0c15f873b2586207c3f4941882371bcc59c826700ca499c379805b02361e948b583e9109e1ae45ab82a116fe19f457e88b30182222c44787cd17120ce419f83450ec22b948498bf71f2a1ac45068a2d225a42bc3888713015614e40bd8e7f083604941688030818319f45388a6f14f224ac6488d5914623b6c6ff912d215e1c4438985390181046e5be86f3167201943b38881109e046c44587cd09b1046e133806514de35643b3884f0d7244b4240857480cb016c03280a1121608ba032cb7d0de62ce4032805b05421ae408d84b304ce45ac5ab8b7529262dfc5b688af0ea608f45c487d71596134c5068a2d14e242bc89687130e22223c2478153018e249c73f89fb004a159a269c57b19222a0c93a8dff250201ac1cd82fb2b262b9211ec57b111629c453b8a6f14f224ac6488a491ab228c476d8dff18c642bc06087128237019402d86b9164e2c4c5b687d52fa501963798b3916fa099c03292f910a6220408d84d3111e222c11e95ad288a082481544d3a5f2220437c86f70d7229bc6ac912d0902134c7bd8f9289a74be42f1411b84ce019497c805b0de61bdc35c8577111e222c3e6823d138640aa032cb7d07d2046c42988810df21bdc37985e7111e222c19c87cd151a1934269899702320af415a8bb3288a0194815464d8f9a270c6cf902b05da35e22f3c26700b64be442988810de60fa435c8a6f1ab244b4240900b0aee178c269868b0f89178e3f295ac8aef29e45188a6f1ab229c46488b5716fe19f40dd928c8183054c0608e7e84b3096458787db16bd0b3e57e88bd20d908f613387cd10a6220437c86f70de61ae402d8b7515fa0b3c5b1823d1626270c3f08aca859f22f442987db0e9a1f745898acb03a612045dc912c84cf016c593423d8ebe51143f2820b1f262f8424c957483a71fb4a2441bb96263c1477141b5acf21e2a0a1c9bb16d904fe5ee864d1839046e43b865718462f8208acb1f1bfe2cc2073c42101ce107205ad4b711190226650866480cb091c7ae82c880b7016c371806519561864044805912a1022611e805b0dc616443468bb526aa050c01f805b0dc61a34032861919560594486874080b708f40328591011211bc02d811b036a06ec178808b04ce0b3c06b81d3027e00ec08a865f2b5e01a42dc80b523a2386400e413f807e3efc426813f2941074e032808908de06ec11e811b149506ee0328089023606d402d846f08ca08f40dd81d3001e179c72941d38112046c0dd823d0aee00fa0ddc23d00ca11942bb814380725d9a08dc05b00ca0224237823d0b221bcc37b86f902360bc4045803f109e2414a398fff00d2196408790230061016e02d81d3047a01942c8814311065f9430385fd016a06ec01f41439732050c044805b036a019423985e3047a074c1678b7d171216445db884d007e045432f86672e012ede5cc85e302860194044847300b606d45c481d3047a2edc5e38fbf0cce307a5e3c14301120194239805b036a08f40e982cf16fa164408a865f0cce352a5dbc23d059e01942c8862128e602145db886d120223e41f583ff080a00fc07a850919f92ede11e8fb3102e00fc32980af27e221c41f5890097330224032805b047a074c2378a4b909e1e3c4368fd32eb60efa4a6c7dd159513665e3881880b702240328473047a1bdc0e986f9007e499ca7381430de62e6402d8b8916fa1ae4427800907d22d8c6058b6d0b2218dc1208d7f08961d2c609828f037a222c53b8a4914e22bf453c8a31134a0a8425985a315ca072456582d309b207c452587a30f4e149485b86890a8e37f455744d988de11948f882492e5a136202dc6f70df200fc42780650b2222043b38bed14da016c4a685c497330194044823d0dee074c37c803f08de1c64a398b990061253626184d70f81074e11e811b03a615de2c8857711e1074e0a180650112046c0da846f08ca08f42f18bb72aae003c729802b16fa253404a81d2929b164411e8065011211945db800f0bc6555c08d81b5028618844a68e3883a711bc72980d708e62e242c8888b14e229dc5418a4916da432441997eb03e25bf4b25866703a6136626c85c483a7074c16a82489ca753841df4e3981ae11cc5c4846f0896188438c91d10062006c5be960114e229dc51d8a4916da43244198b630e96466c3c081c915952ede032808908ca5da411e47b7909e20620ddc84f0f1d06d63db823c823708f4044806508ca1be437b976717e5022611e806502861644044811b29421a5434b87b7036a3a3c0dd800b0116171c3038bb701ae3b5470c8e39109a04fa71cc57309621e4270cc08b1baf0bc48244bb78b22499c2bb9430837701940da8e8f047a022408d87b70d2a) (ReplayFast.packedGroup 6 0x281c018450f80b602844858bbe895310fc25442b7ab5a099e044931100b602240508065120634945f9423193fa1762087c33d223d02260448b7c81c3045ca0a408980ca022415b826704ea45ac2cb805b046203846748bb50ec223c408789c281c308c403282b70112099c13a8e972ee60fe41ff805b22d600ec44185970a1e31f42fc855301ae038430a91b91b9a36d432f8667164e0c646c58a7119222a0c4d296cf10b103868b58065056e022413382751d2e154c57e80d70a1e42342828597110617e463e82312ee6100c1ff83d10cae038405880d9001e4cd4572864f03ae093a327d00316fe5f0cb0088f314e1154e15b80650b2e220c2878c7d013a099c118808904ea5dcc1e881250ebe55c43e087032a8a1f345728de12c01143e133916b200608c403282b7011209d474b9773080610141ff83d10076165c092849b0aa6129c3278afd0cae50443328cfd0012596410980f1004232245728d8b14e223cc5bf423180ca0adc044826704ea5dcc8b5859700b608c42848c1a84cf022415b888300ca1be4133805b22d6022415b88830b2e01941f397732f4646fc2ab94950cba19946ec866702222b9435b85130a623b240cc8b271b1629c45418b6d16fe2dd43a988af25020b6c50c936b074e378a133c089056e220c9a18231a2d656b2114c2ed0631022603282b7011204942cb8883007e45acaab82290462143c13387912ade423465c850b02da003c32f87030cce1ef242ccab330162ba40de80770f2a1e9622585b28f230adc03281250b2e220c01f808922d6555c11482310a1e195c133876101ae125caba8afd0f22199c3d24791892e165c986865f0a2a003c0b6810b0a0617f401884c303b61e52118c2b70112016c2cb916b00ca50140928883007e555c11483eb0a1e195c847977310662e24a058b2704621204ab7908d19721e44007850302da197c33386b7029605248f587bd95fa1e967a88b7e8caf220c02d863525e1143eaab88830b2e016c05983bd18fa35cc8f284aa877b02cc90f422980ca04946058089856e0194092803f01125dcc42c82b70b2e019402d8125110600fc044865728165dcc1de87a50ebe1ef48468cb90bf25d04059850f0c6a00343f287c709ca08a43ca47bd8f4a1d7c1de8065056e04942cb8883007e022432b8267094a55d45728afd16ae28945bf47a580ca0adc092803f0112195cad640898b2e05cc0b7808918f9195e15b80651106305a1ded4ab056e019409285970f7a57cc02d803f022e505432f800d15fe600a15bc05b056e0ef432b87a51f620adc1de806500b6195c3d281251815195e1de82b722d6195c4268a4b250a307443995dc983b1424426805b18372ed457f945c8caf2ce402d82b7077a45ac60d8b7f00ca049460580d7164e30745ab8afd0ec2195a60ec76116a62dc457c8a2515c22fdc538888f11160d0c6ae8ac69837306c02d83bd1712222c5388b6d15fa52a45d64c1b856e04940328c0ba06655da601c1b304191be64268ef4877b0f9c15b86f910da57741de8065056e54845f9c125007d270eacf86b68df30ef4b4982b6877b0adc09280650df2213460d803f27ba045c2f283bd001e300ca828edf224d1be609280650df2270c01f8a4b90da3eca4e1c065024a1be4480803f0a124ad215bcb7d16720adc03289c301ae45ac02d8a4a9773465c0d582129733424c1094a4ba0062c9c57e857b16fe2db44a6921516ae2dd43a982e317722e640cd8a4b2de5270e59c805b00ca45ac59383e72f4604945bf8b5707ce016c5dc83af05da2ecc1c881112b5a545c0ee81e504ed0ade5d6826700b645ac4e19003056e2ce490a962316ae2dd457e95ad0ebe2e641a1956915952e66171888f295e29c453787590eb62a0c5dd8d59250241542bb83a3104e2e6215bcb570cfa0ada5e3c92b1b15270e5d6826700ca22040928ef510a22f1c1d782ed138600fa5e3cb3916ae2ee65ba8d7f115e19f42bd8ca715ca0b6c8708079104e20a4a57893f0eb246625dbc74d0f1f0cfc3c74bada2d62dfa5ccc93f1b9e248437b80a923612a363b58a689497112c4cb49c3822e0fbc1c9499783c61e524a6cddf16ea2e241678d8692670a5413b490583c60d5418b46c3891e1b0a3c7c2db295d1be608b83ef120221bc545869b0cbd1bde4a38bcd01524af2379c06b24251b1e3af95688d871b0c89646b188b235d2345cb7d129a2d8a326cb7d0bcf2d8c3ed8b128aeb2c7c5d68b50824b0494032805b285e0282092c12516f9134e0058df8824b0194092884f09a61e3c4418b38824b016c092916b00ca50bc57e84d31672220c3c782bb007a00e480c883301ae2c9c5ab8b7f16ea2db47f78753144a2b946448acb0fae24cc44543838cce16b2092c3ed00b6134c93381250aea2ce4bb988331106165c03297a3007200f45938b7f242a2dd445787531fde52546ec8ae5067e0b6c4478a7114ee2a0c50c8a4925024dac1cd83a7104e0e0c6e7800f217e37e44dd8f468aeb01946c28b6c824b019409244d396fa016c032916b0aea134c593864d01ae2db42f3876116fe2d5c57e8657944a2fdc5728a7111161f5c6598aca8bcf016c032916b0aea134c06b864d0b9a2c9c5b6857b007200f42f3901905762dfc5ab8afd16ea15943a9888b111e479c3eb833915ca321c56545e796da1e3c4368b7f0cae)) (q (ReplayFast.packedGroup 6 0xc7c1cd83c5075e2e625d6c7f321e12e665c48b2716ae2df44458a7114de2a0c6ac93ef0cfa2dba574c1e30c2a1884313862b013a281e5c48b39164e2df42bd888b14de3564af285d68f8b1dfc3348b4c8f7f60143ddc03d00720b4c1268d1f083513261ad801b1f4e13a4273818f0a5a12c661b956500610fde109803d007212c21fac35b003646d41fb824d081e10347b28fa70c2a1eec443801b06b646d41fb824d081a03c416988711b2e412418d81d507ea103c7b293a31f4e1eec264803f0c2a02f40058ae91ff24a3a264c6270c2a21bc43680af110e003c02d9581086e10fc35684c90a651eee1ad91b500360fdc126840d01e20b4c438831b03aa41246cb886d196621bc3dd803f015e281c00747bb893a29643e243f786b621c418d81d5236a0ebc8248d9710da32cc437801b044a0fdc8a78fa70c4e1eec44082090f7e56040078a4b07e2245c21147bb86b621c418d81d517590fde1ad8871063607548da83c1075e41246cb886d1966006c0ca818907ee10447b28bb701ee4c6430a87bb173200f4162888700b61c0447f4b99a1ea21b401f856b178613942ad8b98978736e45dfd4612b591eee1ad8871236a365c4368cb307820ebc87a87bb17312ede00d80dd176e08243df803f0ad613a25dbc213007a5fdc2fb84b189622ed600580bc975b0d6c8da83c1075e43d44388d9710da084c1628b99903256b2574c35b149646d44388d9710da32cc00d82d3081e103401f8f65274603c47d3856b171217ac31384e5089645f2545c77f16fd296642495ac949702bc512c1891eb5281e24c958093870d2c17093ca91ef11c47b348f394e229bc53c8c911ab228c470892ab0e22112c74d48f18aa215743a248af808e04cc5e1485983ba1ef62c98595001d1e463f794908df3024c1ac8623293603ea371c57d169d1a461e28cac8caf243c6aa45e3816246dcaa392c08b8755842fe450f90ee444226fc6092616459c9e8440791d623b40bc43ef8ec21e4c0f281dd28c214ac01843eda0b254d213ac75f1f41074e06a8600823304645be418783c60d3c18b887519e904fe0f887c4823304645bf8187027e29bc445888f0f9a0ce419f834506862b945578acb2126078c65a8ec716da006c4dd413fa9862d5c02d8b8116ea22d435c8c811ab25de47a188db11be3e0441d883d07a2249c4a589e1027e3b8c13a81d30eb2124a09fc6f50de204fc01f41d39ab2588c59c82750bae120c8a8418796fe016c5c086b90d2e074c572833f18e6061a133ccb521e104fe09f939882ab055489b41d38d2e4d2a08ccb7d16fe1ae402d81d302322e245c08b751cb22db20e9c05b0dbe1a444898d1103a62e045ba8b63164e2ce457288b5176d074e4898ddc82331ae402d826717022dd45b18b57116a04643e687dd0fb62b2c58983ed0dea1bc424f803f05a608240e9883311b62a4c495888f06720d14126801b155d0fb65b18b750e9a016c5c088b5164e1ae4b118b391c0a2bf43c78ae5069e5d446a24119964e2dd43a6805b170222d435c888b14e229bc53c8c8114625de446f83d104ea22141f6811915c90fb645a88db10763e0441e8ba30e9a209416d921d20f61164bcd42759ab2588c59c85d70652254a08cc2ed19f2046479442678b221a5c5b182670fb62c4c1f6805b17021ae4639827487db0d1419f8aaf2fa22b9213ac697030d099e02d8b810d2e1ae4133888a823304648db426794de32040c3d3992ef101961ef916480b7061c03286e31212016c0508bbf088a23da0c3cb7d04ea019437182671d9e09d413380650dc645ac5bf81af059e0fb402d8b2716722db401f955703220fac0c68afd10da21bc43888b305c65cf426f83ef1de62b94092833f030e2d8a1f7c0650dc6137c0c681af059e016c61b8421083e0b5414c8293080e0d44af08bcb2e6a025c0bc43ed80ca1b8c2cb88831f16143c01f817302de344c63e86650c1a4df2167c8811da509d65be80650dc6099c1f78657059e09d474b42cf96ea0fb45d6826707de195c5df8b6d00ca1b8c06b8fb9059e0ce419f8ae5186e170c37c96f28b8700ec03286e30b8623e491a85e323691be646093672b5a0b545cc8cd4859f1d4c02d888f059e29c22e1c5510aae00ec03286e32c06170c3a146578cae0fb41338a59007d195e03283ed1102193e0c8803e87df2dd45d6826700ca1b8c1f783e7242e23f447f886f0aae3fbc32e868f26ce535c1c8829502490fbe1f6826707de00fa2b2c827105224fa2a9d49519650fbe03286e307de045cb318a8b10de1a3c32f43ed80ca1b8c133850f07da2df2287cf8b058e3a5a1f6cb7500ca1b8c1338bad07da111406b8b6d07d223fc57e82bb058a15947f7888b111e1f5c19f8acb19122b921f6cb7d04ce019437183ed11fe0b0447e887107220e6c4378f8b00b6535c1d7868f0cba149caec8fb50c4e2c9c57294cb155d1116440885311f10ade3af957484cf2434032412590da5b4a044c1892c0d0196044887b00ca016c0508125108e5bc2092c0650112016c050887b07f60adc3f1875f28b204942cb88790cba19941339730824b016c04480a1056e1114092850f26221d7c3f1887b1b2a30bc08d44458112143c02d808901420adc3f1887b024a00fc133859d0b3e1112133c05b0112028443d8267056e1f8ca2c875f00ca19743328aff0216) (ReplayFast.packedGroup 6 0x1c140ab8ec72b020dd2073c05f05ee062400d835b01ee020c0488bc31b320f141fb800f01ce1c041fa803103be0b548cb87ed0fea302c0b98c4d0e091c0624b8495087b1c0402d870681cf006c1ad805f01ee020c0488bc307ee003c6cc843d0932039c503c05b088e51fc0ab844383be3b1a073c05f05ee0f1407384051199039e02f82f700360d6c07b808301222f0c1fb800f0312125401f82d30886110424b8499078a039c4838911110e4f2400d835b00be03dc041809117860fdc00784971b320bdc0c48495007e0b4c1e280e7120e409c96b8cf90932110c21f9197048a1f340f882c5057a23ce40f965b2bc510f600d835b00be03dc041809117860fdc00783c507ea00c40ef953d05aa465c3f6920c87eb118c27180af8a5e234a02fc35b0036017c47983f50fe61fd40b980af2a9202c40598bc3140e0f141fb800f092e166460b8f2d2902365c18b886d01a6077c11c80310836118c21e8b9909c5305e02f88f307ea1fd40b980af2a922f0c50380b107ee003c24b8c4d078a02cc00d8c0b007e1c1416989132f71302e01e854f0426138ca9e84630061281e5038c17087b02bc05980b111e60fd43fa817300be2f0c08e835b0036302c60d8c1d05a60b0c122953d03aa00c400784630a02125c21e8448983b00fc1f8849b075e0bb41cb826b04e600c400784631f75306e05980b106b6166400781d5040a47041f84c0b87d200fc24d86fb18164ffc796859907f253e40074c1787ea1fccad64c0b8df63a725e1c35b011a063c7d34b99ab561124293854b0a2110f60578599092e02cc47983f50fea05cc02f801b10da21d421e84d309c6153c01f8d1f07d254f4382856f2afd281e1fa80af0fe602cc058805f06b6006c5038b99092e16642718bc30a4e11243b695ac9787017c1ad8bc31f4e063c2584bc386b6023406988ec97334bcc00781d5040a00fc24d84e30ad630dc18b4a07815e02cc05888f306b6006c50380d3031e2e6401f84b108c6003c0ea8204973300f45cc800d08c6084ca9e803097334bcca4e4a07815e55241fa844b0fea23cc0b987cd00be0d6c7d3806b0f7f2c9c5be8d750afa2d22057c05f06b602bc9d18091293e06242e397d1017a14c46eb40af91e60fd43fa81730f9a017c04e835b003602bc996817b032a10065ab840116362ca458e8dd5252510065ab840116962ceca5986bb1c4a4a4a200c88b14de3564574417380b6055a057c3f50fea1f3402f809d06b6006c05781891f4e02340b98481164e2df49238b38846b222c5c2417382e623b403587f50f9a0274200973508c6138c2b0856f0a5e149c11a934b140d10060b988ed02ea1fd43f987cd013a00341fb84010f7e138c2b094070a5e08d4503cb57140e222c5388a6f192235643e28b1b25262c723e2c4c90f8a16b2503cb2916962cec9498e631c1d1efe1fb800d013a36e46d482352f7a0e6c5e144c98afa15ec59744018ade138c6d4873e87ef075417783c52b750fd6479805f06b6006c1fa803b0166062487893a307ee00349fb43f780be0d6c1fa81891f4e023405988f3003643c401d932702da05ccb9a87bf1d8e139c18881df062a4d3421f80310a5e0e4c8fc95c087eb23cc02f809d06b6006c5cc8fa707ea13245d68195031e341c1fb803f0936406c2ad854d017a13ac0048ec70426077c12680310832100423788ff140d0fde02f84c911e60d6c00d82d3232e09340ea83f701625cea5ccc8f300be0d6c00d8091010602340698b992e6a1efc273849701792e6600681d52126360c01f80bd09364fd23dfd73508c630dc01882d50f7d23ce02f835b00361fb4abe820911e600fc24e84c909d2139c04880832e6a154423397af1a4602f2479c7ed06b6006cabe805f015e05cc0c4800f1f4e126404684e909ce14b4476cc37101e00c202fc35b0036189c310861511da1fb4abe805f0076305c1cd83c5075e2e6461b405f80360d6c47687ed041223cc06c83f501ba1854313862b007e127402f8c3718160c7c11287c710ea4122605cc37017a0bc46cb89170849017e47687ed0036017c605420984120b4c1264b99813a02bc00791b7093256042ce8b98982f036447687ed07ea0d6c00d957d01ba0c7c3dd803f015e05cc00791b70836126411287c6981712745f9c56b09c9017e06c88ed176e1fb41ad801b2afa1854310862708c614c400782f100c6017c6cb83191b720e6c1d7809d0cc62e625dbcbb72dcd23ce30a862101b2189c04e835b00b623cc18f839b078a2f0e1d78b98976f11c464948f38c2a188431388f307360f141d7805b013a2e665bf8b99150e283c574cb4916ae4a4c59c48f391da1fb406c83f506b6006cabe80dd0c2a1eec47982251786106a479d4a5007e02bc00791b725f923b630a8ae9176e23b41f3959d1a0123b6574835b0c56189c06c86210c2a037400d8bad176e2fcc4838b89063e016c476841b047223bcbfa8b7c91df2dc45b38b8316562cf45ad8b4d1be619a435d88f291db016c5d68bf3120e1ab418f81df23d623bc47683e907d6100c01f959d0f7e053426e84cf0062157c27e95ac97e7107c5e1c3eb11ce02f25dbcae900b6006c1ad8bad0c2a1884313862b013a0e6c1e283af171242045388a6f150635645cc8b3d16b64a4c5a64b998efe5d82574c01b06b603645d686150c42189c315809d15d2))) (q (q (ReplayFast.packedGroup 6 0x2c7a473c6cf22591c1e68e805b09931c1c2648b1a90ab49bc2d787bf962e11645b34707899239b22e9c4dd1a7600ec6e645a98dc215b439e456b825652c226cc91109b112762c785ff0bf205d424e4553899e373227dc8b5116e2d1a144c2f3051113e6ba3803089bb18242c7887f09b91366304858f10fe2f5485688a71b4e1fc43f5835700ae136426ed0cd1a191366304858f093a133e01d81751a76540224ecdcd016e171400586a908f1015e2c7887f0b8e553402b800b092b34349dc85fe8913290c70697b0888f188c2ca8e82881b12142448ba482ff19bc0bf440190ee1664b0c831687ef1b9ca8d438fa40a457a1bdd1c905be20bc163c75b1431092e858894a848b21f43f588a4846b18dc315862316262c9c22c86692b0508160ba843c83db593cb0e40af849a092c16a81ec80bf039c31080af046a017c102801b06b61fb41048627048a0bc40418a4b007e2edc7ad849d09b20b1c126837b075e43d41c7881b2b590e3e00d82050fda0d6c10482450106292c01f8bb7015e29621bdc35b048a020c47342c7881a0c62122c37b046a00c4102835b00361fb4abe82c7048a126400742c788c6003a122c37b046a00c4102835b00361fb4abe820900be003c24a8a2501ce03a41bd82350062006c10287ed0c42189c64984d9015e0d6c104862b0ed21254474886f0f8e091418a8225083610941f58916848b02bc11a820506b6006c3f6957d1a8a2efa057c37b046a00c4102835b00361fb4abe8209015e111c041800f0932118c2724235840a1fb4200420586f6039c30a86210c4e18ac02f835b003608141c787f309ae13742678235096200c404180e92a7a0fdc77388ec846b0f141ad82351b2e47ac178800f088214ac4694235878a0d6c04180e907ee003c11a82d308360b1c15f83e309f21db440c423581060fdc00780e902e60f141ad8213046a154c37f84fb1a8a0c5c122812110ea21dc0bc840320b913ee2a9803b10ba00bc11c841b07ca13e4280950e89f325345be423581060fdc00780e9078a0d6c01f84f9088259ac11c82350835110643a8877089108d61e8803f00d61f341e2835b0472109448386ff204e157c59388330992234c33385ad13fe32446408a7111c208d21c7c205078a0dec07386150c4218ac1ad801b071e0b541698031088e020c07483f7001e02bc2318e29092a139422084fb2b7e154e48383eb083d13ee1888ec6888f0f1402f835b0036365c7ad91eb05e2062427d438f840a0f141bd80e70c2a1884313862b00be0d6c00d824d232e07c40f181df03aa00c41c78d971eb646d40ab887505e20bb40c48447001e0b1415e8fe7140e409c5c488d30a5623ca1c7d19703aa0d6c00d824d040a0f1407380e90f76084a057c3c5015d0816102806b06b6017c073862b0c4e188430a801b175a3d6c0bd856b071e06f45c4855316e22d9c5c18b2b16b623bc445874b00b629e460995e9146216a4389455380360d6c102806b175a039c3158b890c4e017c7ad817b0c4218542a9805b164e2df45ab888b0cfa29e451895e50e25154e00d835b040a01ac5d680e70c562e24313805f0c4218547ad817b16ae2df44458a791462154a2b5c7cd02e62d5c5be888b14f228c42a98b2b167a2d343348d7a8aa71dfc3898b490d762ce227dc00f092b118c01f849517e5111e07386150c4e055c01e82c5058610f448043f596722d5c4458a6f19022bf46bb8b80871f017c1ad8f5b063e10348cb437b80be0d6c046818f1eb508161ad801b175a039c30a86210c4e18ac5c48b2716fa2ce4445857b14e23244a4985ac82af0d6c00d8bb90499039e02f835b003603dc6cc82f700d60244041817b0312039c0ab837b040a13ec1c7855307ea016c22381732fed154e1bd805f05ee062400d835b0fda082401f43f5afee1fcc3fa83f4871f017c00d835b01ee020c0ab82f703120dec10284fb01ce05ec048806b178636640078499088210fc2a9838f0fea174a1c7c05f05ee006c1ad80f7010636645e1809101ce055c1bd8189040a13ec0078499088210fc2a992d7007e0b4c240817b00d64c9c763824d21e2158418a83111a3e406415e838f10360fd46ef90031ee2409c59c8b57164e15ec5b68e752f2e3984581455380b6111c0b9865d28124c9a27dd73b0c010dee0ab805f2a36154c0ab801b06b6017c07b809100d62f0c6cc837b00b6111c0b9870705aa00c42b584fb09d6112c29884710cba2df45c48b270af235d2383c55300be006c6cc835b01ee024402d844702e6020c5e1824d232e06ac00781e303be2f8424a97af2b0200c22a9cbc300361fb424e84e90ad600c4200c1df05aa465a1bdc03d00be0bdc0c4835b003610043fa8f6506f61064a6298048803039c02f82f702f6006c1ad80f7010602440358d990ba6154c1facb5717121c1c1fa84008ba71f342008b570e0e0fd64458a7114de0fd46488d590f8a2c6c58e85d325551c1e5948b4b167652cc3e286bb1251055e02f801b06b603dc048806b02ae406c2ac854f0f9a1fb43fa817309c6112c3df43f594e229e46488a310f8a1c4c3bf8b2a82af017c17b818900360d6c07b80831b3210f4102973b00360d6c02f82f7031208146cc80f701062f0c0ab83f4840b0754102803e87eb006c1ad805f01ee0dd6041800e82af10f4006859910aa47142ff888310fe) (ReplayFast.packedGroup 6 0x38c483b50eda1da43d28bec0a719e945ee6c397f70bf2180401d948ca2f3129415b51298fde44a2076c0ed2ae63c92894d1f710da21c439590df079a44a28bbc177087938063f88e00a2d70d4ca7d4ced8eca079a621c6a519d91bbe4f985d887df32dc46588cd1886052c1f74087810e003a376c6ed0ddd459604b8318a2c70d6431493aea2bf41cc47d8d9b22b3157421e4c31986218028a8c91119bd453e43d89091145332e48a8ccaa2832e6c6ec513785da0bc4b429460a2530d6479d51278282442620f842505720b5a87ac761119a232c0a58031053a201c89450f18fd65f72876c8cb186a14c425f50df8fde2f7a377c6ef007d08c61188982a0df00343b5906ea1bb24548aa50cda53e155c40c407f819e0344021807e945328a40da87c68f6b003400496190f6a1e3285bc4ed097d08b63f1822d18d9427e5cd8274a11f0bb41cb4bef85c62fbc812508d90e6421e40c855710393ede4248fb6985f21fc1768fc7075e0d4c9d5831907223c641cb83e3007e016409d8097237204742c786090bfe3ec461750818a62171a83dc08f02961712836c62306b2024407b505d86be326a82cc669169d31865c085d72d623182824c2f526f51efe854946516921efc85e8b7f203a280c5438edb296249ca3dfc57d28ca28bc5168a031506285c3df936924e615ae2b58640a07b3c8c00f502193fe16b280ecb131e022d8a75aceb5264d385e56e8b311c2e2a9a80cc3e72007349c83994dd20393fe65528aab1ff22ab27fdcb4916da2dd47fcc2db24b53fbe43f92009fbf0fec7e486ac9fab186c7c585c522225caa7e9c2db30113f068418d2a9e073c0c8574fbfa24253527ddd7d7032d3ee62be926f0b564da403a806f24f132be2ce8cae9f6b09ccbe74fad90820f6446e4fa58eaa427a7cac5950b26003c439822788e6089a7c9c6eb24fd2e4e23c8b93001d305e8e28c172dc53e2ea37953099e71e343c581e519e53dee04986a30b893dce01f820d1d5d3dbe3af87e51ecb3c6c7c94f5b90ee4b7a7accc7f17013d464328d749e6b21c418b4f1987ca0e42115c7c104561f2a2f3c5e711153c4643a87690ed60dd46cb4efba50e223a77ac6030bfa127c31a4ef3a052236a777c1771df532364888cca89f30d3c80b8c3709f1042e0858662988b0e6c62247df80ee072419d82db1c9232343ef4edf965a19cc5a74ed38d9e2d32767c1fb1e153b2645c88bf167e016c5974eb795462afc5838b1b1f5a2cca756c90d045d3a9614982d69d3731cc8174e97ae5256a43314e8f85c62bc2743c09300613a0e30c91189ceb1afc7c08e719c4a4bfa2e7cc81177640bc2e79076997f32fc83b4e6d814e2ff4718929c9cc706ac106492f813a24ba72cc09d1979317e94a8c5f2539394ea5097d0981b3b646068d609c9b070c00092bb060604cc81e4429923a43bc21485ae9c731f6c4454e2990e2229a712c8db0566237a70cc7eb189d38363f88f709c07266c48e8103055537f63f98b8c9bf321ec0c8890927f600fc37693fc9be70d4c48a88aa938321bca1085f501222704a374df18ec2232c3c58de38a6247526f0cb13155e3d945654dd78c1e4ada2dac6a70b6a538a6eac3531935374e22c8a9e9b7f237c45b8b489b531a5c04d4cad877632b26ccc2ed077636626d3c6671a693666a6d93229b0f406cbfb4d85990227449204d8390fe242c9fd93ff007e0fac37e90729ae70c1c18181330522271a42fc85f10c63c44609830702660a449ca451b8a3616aa6b0c34303f642426aecd39107e15143d44d55a49a43cc953894a9aa721a443287d71c8a2364b2b4a7d8fae3b62539c02f03cd298e45d8a62897f1d848a043d3868629bc5dd81fb204a0f4c1ea82e31ab23164b058a7c802f29bc5dd81fb068629dc52487d70f46219c199832f02be1d543d491691ab2265453980a7015247645e68017097d352e64890dd143134ee1ee86c9128d347e86c8d1d9cfe1c4a689c6690afa325a688c1e32f0533f677787a899eb4a74367908699d326b46b093c299ab07ec19d82db014e36fc65cce31273532d6ac5954099571e4451b4ca18ade3f7a644c5850eb22862643d097115a3b6c8b9911d1c06251a63ec5c10c961122631d53926b930be2ac849b2e15308e2e385311df9307e2409014983b183424f86008f7f1efc8ad8b4c98370b8c5804c17910a17cc0ba8f92981722dc98388da97e721fc7264bd5aa52106a594c91116512f0e43e875f20c22efea3a87c6977321fc8d38195113a00ec6f84bb780d602442d68b2c935f53c42e24937922a1894569438f82961db41c7480782961db43c9838f8a6210e44d7803086f70d3c49b42fb95063244458857d24e616ac14881330a46373c492802912b6276452a8807176e01ec17d837b071e28625dbc003008e4d7a403cc910afa16ac29188b1142e1164226882f06f601ec02380451432201ca3d437b992216ac2918beb06f62f325d6c8b100060114a3d90b30a8213da5ccc58f1dfa171c23a86b28a1f163c760870310f23764007846d07de143a5a5c17501f12cee9a08d529653163c43f86230df22e2caaf93290a621aca52cc2ad234e21f43fd4a4b8c362542512c02b0d65281e7408aa891e715f4479494d8b22309a494cb31167a19b4597459f90e616742cf800f040e41ba479cb1f0aea16aa477cb310af6)) (q (ReplayFast.packedGroup 6 0x21f445388a90b3621dcb1380f701f2023420087290c02129c3d98899882210140c4841916ee00fc9d582c88e53165c439887d0e5205ac75791bd0e0910062cd841108011cee0bb873a847b2c9c5c0823d155e22643f587f50fe22db40508b1316c61d2c5a488b713d619a42be8c9d24262bf47e48a9516fd08f6bf38b27047a2d242be8669170222dc43f86171e722d8c80e89ff21e22db43a58e42847b21fc30b8f3901421b44a0f8fb1047a00fa44cc35d05f221fc5938b810e162abc03b928b16fe518ca49889916262a545a4809b15fa105c16e810e952b1afc4f589ff1922280c6408a2d150e1c4c939817d074e39c244cc35d1e45025602d8b81014222a4a3e8fc5242e2d5c0508591008217042e38f0716ea016cb58806b0142528402087cd28ae2de45b687532466226452481bd14660a7414c81db152a466ca6a88dd0d720f4406b97a3072a5b7c04a800f0ca6034c1c884411a1a120456c8c47157d2266b5880410f9a02842c8945716f248cc5248a9529aa237435c83d101ae5e8c9eb8898a467016cb5880a116f237dc2408f9b0d721b14a8089e2a42f02842c888a900825ae42e04e6786ae16445c5862301224ca443896771cce0c6a8f3c60910fe0d74454519b8d8a3efa76bc8751dae46da874cb752bca42167cb88da89975d7c34684caa0eb188c1b0925e8da3165c30b80b30da140d68748d229fef21d4754c2ef242d374e1718afc9b8f21f49894b8f86ae2e3a6d4c4a51fb535966b285c096f32de402d91212cb636a4ae44d6588ea534a122c36104892de66b28b46888b41cc69284452be52d1e7fb8b4716f135967e491e69a4f240c5bd4c31872e5f3413b4b7ba99a232a27dc4fb16f622ec5a746498bc205442c785972d8e0d7c8de9145186219245b687e317022c9c5a4870b28ce45545898a098e162a2c3df8b7f159640745b182db067627fc5048c91039232044d68a2d060620b473a46498c920542618c59702a25b1c8de94670bc2163c5cd85791862487c5938ae505b633a63858a8b16262f045b14c3182a246f41af91450f9a165c2f0858f0c2e166c5cd88770042589c05996ad19d200fc6188b810f2e48ba618c273211925ae846803e8c9343c45b645e182a2413c2efc91516ad05463248b570bbe2e042c78b2702a214de2cb8b4882a315e42ef8ae50c9217845898aaf0d7e19a445b807713d627fc5048c91190227444b58a2d0c7e190438887130a6e05445658347002603348aa8e25206a049a2f0c6bf0cd222dc2c78b9b0af221cc1ae921f154a27fc64089d10c7e13b42f08c30939f3f2457e45e19736273c2f0925e98631afc45b88db1d525352584c2db192d2bae1eb8d64954b371c2d58dd315511926513860f122a1cf443f88a706ba334c2ef859b0b3219243f18aa50bda1b9c01f974f109656b2552c59b016e180455287b30e8b2c24ad6473d80760634375948e8c931fec2cb83390b1e166c2cc887710e602dc324860109561534b7587450e7a102496b86671b5a0e4ca0b8793037a2c9cb4a96cf18622a1c4d38e4915c919262cb94670f9a163c2cd8b9b10ee15e443986b90dce00fc67494171a4e2c24419900d037a1924b4a96d7186219cc575863f09da47e2575ca1b142e269c5488e4911b62baa7fccb49155e2b948ba8afc9a4f349c5708b73189e2be2693d417170241d4b394ce984da0f8c1cc949707212a9601d8aa482d305a4a474c3195362ad46278a9c968f22ec5a64b09973653b4a674ac18b3616642f686fd11d65d3a552c4a7016e18022efc90b1a4e30c4485858f0b2e2e6c43b857910e621fc5ab8b470d72177c37e86fb11463b8401f87cd06720d749fd83e911f620cc160900d037a19246748b25155a2b8c16d8d128c932a945a28b1d16122b6c3248ac099d32b9459388bb0cd233a4842875305b6466a674c9ff141232744e889ad1ff242cc72480fd0732505a5a3c87f121641cc1f583e9007e4ffc91a8c8507a220cc2c78c3116ae165c2bc8b4715562d145918ae1210a2be419e9175141233a45b84b47a3ce505c4858b4719be377c4a989ff16922c9c749c66920392d1ebe18b2723361d4c5648aad168e2b8c1a389eb1d262fe28cdca1912a629144ff8e4523362a644f58ac09863242c2cd887f032246ec30786e929724e3c6185059a0b22cb2917c4fb16921afc7cd50058bf217fc0ba8feb200a1c1290fc7f11b1948765a48aaf1a262b9281ec7f12fba5f641ab903ca10b2aac5a28b53210a2b8262ec20718b9485e1789547177d13ce27994d0a4270b744c151db8916476c6e0449d8bf217fc24e81751b9a171a906c86910ca160c5848ac1154a4db45a25201a67e2cb28fbcddf23ce28626eecddd014147c6858893e8fbf2d0c5848ac115b62a943ef8b1ca1f719a40cd4eb79d6e2b62034c069001d2b7e87d8ade827f120409f51eb87d610828f3d4fd15f622fc5a346e38dc62cb28eac3570631473659a86cf1689378e6f188caa1d3184c3f4849f21d2157460b51c390f6242c9d0503385da0eec93b839700b204ec6cc4d27845e349c8199002a37f40cc47e51a991622a0c50b88c70c820e6c07e8394a3330654313874683471d5c50c81a30f4d374e6e98aa0977f2efc3e05137879a00ac469907d2a3243d61779136a14b0d54852504795b2411c362805b15d538c605383411c0e) (q (ReplayFast.packedGroup 6 0xcec3e9919088af0ebc6a2959b2a521092073c35f0c563b845c0845710fe2ce4367858310da22dc572863701362db405f80e70fde44a465591a716fe2c9c3bf822d16ae2fdc2b080ab145a2a4439687c50e260916712903a81cf0d7c3158ee11702115c43f8b390d9e026c5b68ae501ce2d8c3a5824488af0d7c3158ee117022b94073809b16da28d49038b6316ae1d2c35f82458b362bf417683af291218dc12293ab25f6115a2cdc2e307ae381482f857d167255245934457875e423c78c811c889f06ac1074245a3820c6c57e80911c0a15f4593422d96ae2ce459390f703771004506409b88ae026c37b87b306be113a04dc09b045a115caf28b570376324451689ff140609145c08b39017e2c9cb1191471ab243dc64088ad1db619f46948e2519f61c4c0af8e7e88af245412241bb848a08b45c0809b167221f422b8ae51eae0d640dd8629121e458c92f8b7f28c600842cd8b8b012229ac8368e5d169246dc04e873519ea172c4199167264906ee22b809b16722d5c37b8b270e2e2d8c3d98b7f03764a323d9c91104891c5e122809b08ae1bdc5938ae51eae2c4c59c84591c222444a4946f795ca12d61ac8f570136188c83a93af0042498222bc24506be244448a859b089f188c9d78b6320ea29946cf8b13004208b45c08b7f159621f4454809b2bca2d5ca318b390f2e115c38b84b5145a28ac2278a83190200cc01a8821105620b47c3893b1be912d69d78b63013608b4af28b5717022ce43cb80bf212e1c4c3d9817b0969113e0e48a2f145a28ac51e8a0f150632042278781105620b47c38e2510ca1d4437b8dce8e2f2d5c5bf86670cda2d242c89478896b4ebc5b181c9013608b4af28b3901f603e4035809d0bae219443490c30f01115e31193af16c641d456581c914ca2c4c0108b7f045a2e0417c968b013657945ab946316721e5c05f844b08ae111c3d98717145a2a4425a8d2902f64a0c1e880fb01f20b6c19d806b013a02f40ba830715d254844d38a8721d11c5e05f879701362ce41168b8120ea2b2c31193af14ca2d8c58984570f66112c22380210b462a0c4d28821105a3e1c6e7891f14ae25dc38b84b5145632046fa8e2510860b6c19d92651c9a37a238bc0bf02f6060407c814f017912d622587130e2e199c25a8faf0b81178e01985e28f67283c5178a931db620844168df51c4a373c88e8a570bc700d4421459b848a24445bf809b122a2d5c59c8b27251a06ec5b1845922862c4a0ddc24512222454a498b27013608b4af28b5716fe2ce443e80c30fc61d7c5fb8a0d145a06ea122c22d1702026c59c887d017e0d7c82286d1164e588c5b1824528c61ecc58984590b3618a490391a715ca1fac56580210676442c0358c988b372dfc5938b5729264a342b0c6c513fe32445018c8119f628b476d8f131c4a3472122c09b045a0d7c43e8c9b0c5257945ab94fb208a588c59386d117023f2457e88b916c62c4c22c8afd05c60f5c11a87671196515c3338b49203a27fc64089d111c618fc4198ea2846b2dd4a2b874d21f62d22116c09b167221f402d8b490b06242c1228b7f21a22c4c1af93ad1f9248dc1168c9b164e2bf4a2d8b5716c6116435d8669046a27fc6ac89d10c7e13b42ea82e30902066c2cd887d0ece211c9fd92c3103e1f040d99674848b230448582450c52575c63695ac848b2d5c04d8b39275a242c1af86d116c6016c5a4866d0d7622c4460858310fa02fc2008a0d145a4a4c77185770e261c440548561048a229c45291431596178c11a87cd16262814501848321362ffc76d81c103021e04902897491330f9c20f47b38c561fa445547298c46229a368c87d26c1178e240844b1e0a52145894401964e2d245bf8b570cda324417d87c4813710042f191bd0135178e3f482b1206a0a6e05891b68137100430b887d053635bc6e38021066a244404d433586b2185c9948b290e6a397204dcb270c2e0a6c6e380212fe61f8c17c8b13170210049048b57242a178c19a83d70f7e026c57e45e38c2e371cbf987e329120d6443e8d6f0bfe03dc07c84a70f7212943d9808325e6226219acb13164e0a6c9048b57242a185c6e397f30fc62d8c22c946316fe0084200872910fa35bc1ac8b8101660cd480e85b3169201ac07d84111fae0c7c18c829525e6318cad64335816627fc64088df11ba1ae485488331fe25b8c7d897330f72178a14dcae521e22b2c19d861706be4ebc43e8c9b17021004b45829b07a2282452c8a610c2e0d7c43e88a90e521b4419a95b52e1a551c8f9804118f9298630b840110fa22a439493af16c62dfc4108b752e1a129480243039a620c0a504cb7f1702313c565833b0042518c1af82db16262c9c04d8b490ce628245ab8915032a442c20f806b0736447a14dc61706be4ebc5b1887d1936518c5bf8ae505b62c4c5c0840121ca269453083a9082e0a6c83a88a91596008439481c910420c1c5ba806b2e1a404407d80f7173a059ca9c429b905a3244593809b08b22d24339857d0b622864415829a94c32a0c41689a50606231c18281c30a4a4bb4333813500d6373c50c8efd217e2c9a394d1b70f5e02c48e245ef801a12945e1440186be10022cdc74d16e910065cd88730c2e21f49d78401016617bc39487cb036620642cd4729a75e21f4a9c859b993656b2200ca610b1e185c9d790f10042) (ReplayFast.packedGroup 6 0x89635f81fb0916160c9568cfd23b62854507884113722a4c6aa4125a9ea0bd45bf93ad1702091411f8ae501362db40578b1310e221fc59c8225234e2d5c0738475024a2d242c1866d255a2bac5068a0f066a2bf2092c24529ea0bd4311822501ce11b423a93ad10de08fc5c08289006204941b4829d03c20a5400793492d150a2604786990b890896122822510fe2ce4438823f15ca53d45bf93ad1702091416d809b16da188c0578b130b060a243a58b630fe20084196847516ae19b4956968b141a283c19ad4d7142e2a4c920432d90fe0d7c19642898f9a2c4c5b6887f1672122c43682f5079e286441996b1148a5614a2a87f11595091612294f516fd091605782890042111c311824500d60d7c19a4245a75a0912196c195113a2d2c5dc42458c46091404d8b6d047e2b945c0904510de1704333835f1c52413c144836111820bd4565833b015e0084892844705b62c4cb45838f223e22746228bb8848b0a241b0823f118202bc010809b16da4494223862316260cb444f8895275a0cd4035808f055a2e04b4582f516ae0e3c2c7930b048a02549174245a92a44f4bc48244871f2db456581fb15ca2ce4af2848b1f362f243c981bd1466311c40c8865106633f219ad01124c50cb61b0862306be3d9c4544289847e2b9431180af1626026c5b682890b820cb45b1838f23fe3fbc43d83351672122c5c086a113f257945a48583116e48fa1c7c32d228e0d86460833585ea039a196c6230fe23d9c79c42f596fe22c4a3182f180b62d22144c3610c4621bc2c888a71f8a2d244888b7f1162039a11fc623015e02441218289047e171c43b8593171e003a11fc0af04860a2404883590c460bc443b887105de38a49948c8f001e14c411f831f11920e3c5bf8b7510423f145b1423f83be08fc37c803085e302441ac8623277e477c5c781df001e10ec234907b00610a26311800900160bc42ca8447277a4ca40f185311725090e04883590c46008437c8e5d20da059c1218289017a4984178847523be35c418d42898b1e0cd45f94243a0da0d643118e5d02ce111caaf80bc844b01045a440e796c6188c0578b1301362db41af93ad170253d45bf82250ff6039c016802b011e063c9c980fb0d3251bc0a5824316922d5c6f684252dbe1afc44a83d111be2a4c50792ad10422ce45ba8649016240445e482f4844b53d45bf93ad17020d7c04d8b6d16c61d2c0578b130fa2188c8d388a9228a2d5caf2886d10de2ce459d848b2b5a20ccac284470b82171c1128091247e2b92112c58317562d22073c0af01361fec9d68b8106be2db45b1874b0c46039c73380912cf62d242588afd044a2d5c35f8e050af242049944225922a27041dc40e7a75a2e0404d8b6d16c61d2c0578b130fa2188c57282db01ce21b4437887f112a2ce4245822516ae06541448b490d9e160c82f8a19141a29142ee832d1f810a26a0f868d2ebe5ce465a422596fe4eb45c0809b16da2d8c3a580af16261f4431195ad0d8a2cec39888330b062d2421980410b821a54a508a6d102e5ec406b8653001e535c14440e7ab5a039c1128b490b2221e45e484338082111a112c2ad16ae2b949d68b8116c602bc589809b16da1afc1128b390b061cc2112c0af013619240588bc910f102c605884dd088d039e04d80af0c464eb457282ad044a21dc43a80e7048a170417ad167102e3fac86585f8848b1acc29588170f624012073c09b015e188c9d68ae5055a08945bf8b81048a2bf420b80e709be0f5c41986671851091643b887506be188c89e82f5001e142c12296bf0b8a170433195a509ba11a43e4838901a64a6a122c50b045b517ca50422590ee2d5c5bf8b8116da2d8c3a58b130fa22ce4af295ad16761cc441985831692039c89e82f52f62003a073c87501ae299c536825c815f039c5a4805b0136028438c843306be32ac5b1824515ca2db43a585910b4618ac25980bf05b608b454189a5143215845658de1126e1fd46a18f2312222d5c4388b3916fe3e1c2c28587105a166c057882b127d02be00d8ae5017e2564490807d03320c240578ec71dce105c11294988b3706f40e1919712420b54677893e8ac30b6c3a5833b0fa642aa116c0e71692026c050824515ca0b6c02d822d08672e0445c89cf28c509162c8835f1ca62e2c04883c1236908b6548835f0136039c5a480a119562d8c02d8b8109662db405f82f9045a2b2c6f0893700361fd46a18f23283e24445ab95e516722dfc6fa97791066461c6788213015d08b65488a45136226440fd833b0fa6166caca8d5d249a4612073c35f0c5612cc04d8b6d017e039c16d8ee1170222dc1168de12daa413c19d8b6316721d2c0e4858310d628644d694a7043908b61af862b017e026c5b680e71dc22e0445b82db0c6e244448a8b7f16ae1afc33686f716c6030c3f78cab1f9621b4593822d1672588c5fb80ab086628b439687130ac209143e246f792222dfc48a8b570cda039c1af862b017e026c5b68ee1170222dc16d874b0dee2b2c19d87d303920c0c1d383a9043a269450c85a7105639348f8421d8fa607ec4c889b1148a2a4410e924d2b2a357416646f781362db43a5877312222dfc48a8b570cda0d7c31580e71dc22e0435f88b705b60be43fa8d431e4621c459c858320be28644c08e0507a22a4450d8afd2932103c920459b83f6))))) (q (q (q (ReplayFast.packedGroup 6 0x13821e9c8bf07a51cb65ec8d508e33602c595471781062aba38ac06b24dd1be63398e148def407c2fc46c3980e02e2351d3770bae37044d146a18d463f52324c90910f641cc47d884f0dd918b67608fe1001d185eacc8b22824f1094093841e8bbb0f4420f459bad4a40da2cac35d24bd0ee698083b88acf112c8c445639cae3f8c58044df89be00fa29cc57b17ca223a26fd4ed206d12362bd8cfa889b15ec74f888e888f0d44b6d43ef832a189c39f43b9807e21246ca438f85b62b941e288d305b20b6c57283c5062e365c6e9866700d62df443481a3164e329c76e8343068a32445658aaf14e23cbc02f85e683470524353869701160a546cc41818b9a1c2c35d82f12bc905663ee943881835514ab840658b9a01943109623164e12cc05f815914e229bc53c8c911ab228c42bb80c100b62d2435d86691c1e4aac6ff87130a3a14e42b3812f030225fc4fd40c180ca1884593815914de35642e696230aee030453c8a31190229c464881a309661c2c05f8b812bca40bc57e838f07722b94b0883ef079d10ce1ee8f8311c10fbe333939915f90f3e8968e110e261c444b381810a7225d44ed84928773020c5be835105da365c0358da7194d0e3e2e6870b2bca05645378c81170240bc57e80650c422c9c0418b7d1ab244b41c780a92c4615dc0608a7914622eec53b899514e2324425980bf0d8612345d383b915ca017c8e08acb037a1f5c00b821f108246121dcc5cd0e1657945c082db2c223a341ee89471cfe27dc862932a871f1c2c2e690f715d20d8602d8b8082b30194041815916f9068e032862101062df438585cd017e068c02d840114e205620d1c70b00ca188417a8b7f0b9a2c9c0418b7d1702579405781598182223a093c2b92a5103060418b7d06860cfc565805f15c902be53780c119023892032c08316fa1c2c2e680bf162618b42d180af15961f841a1889314e229dc5378a7912562a0c4d289e919023564518806516fe0bd4093805b170257948178df51e26389457e8c8702b259ec57282db038a0c1a093c70b0b9a02fc5a48ae90d76426c33680ab1db6231c38981018522415a032cacb01062df41a187e1112629e45188a6f1ab22eec6408a71134a168c38585cd1182336c4838b812bca40bc57e967b076a2b9416d8064815f020c38585cd0c5a02bc5c0809b0106049c6bb8a9312560402093c12716fe173438580af2bca2e0404d85a301062df457e967b076a2b9419f82db020229c45378a79134a32045dd8d591462019603281a3116e08fe6a48b488347020c5be8ae5017e38940ac93cd060e0a3409b83ad138a27244a3897d220904de09881370e250566712912302b204d4719415980fa25544ac894712f24412093c5cd0e1602bcaf28b8101362c4c0418b7d017e22b40808a7114de29e449589a5190228c476d8f131c4a40bc84b911d15fa59ec572833f05b60e9c7c440af81362c4c041870b0b9a02fc02d8b490b061aeca738b7f05ea19b40808a7114de29e449580af1506285c6ac8a31118e190457487130522049c4b6917282032df4445888f0c9a0cfc3af956915c902be33686bb0b0629c45378a7912562a0c6ac8a311db6231c2bb909b0e260e8c82b409b9626420c0418b7d16da1f5438585cd111629bc6ac92ad1692016c5c095e50faa370424185db10c22194717888b14ee29248864083817e026c5b680af162602c459380a1169215f404186170c522ce45ab848b255619a435d8a0d141e38ac6488a2f16c638441af84010e22244425b81010fe238340fb91e282032c4c0508b490d762c9c5b686691c562d8c080836105e904065658b6d224a2c9c58980a1169219a424592ab141a32447088455089a283c5178a111492285c35d8d5b0afa42cc31f81a3025201145e6892112ea27c41c7823f09ee056c0ac81011002514c57e8c611066470a1c7c0350ac61c521b0cb79066b312c876423f942e15f4859863f03460114490909d13e2252c3d4883909ed020e0418911037741e404d80b101422d240dd8b81116e020c593857d015e2c4c5b687cd20d221fc59c93750d9e478c5068c91142e232c3338e11203a18fc22587f107de42da0ddc08310f6240c83440838106026c05880a1169202bc5898b6d0376283411f8b3909164dd49558b81229e2d5a11fc08306be45120ddcc91013602c40508b49164e2dfc339857d017e08fa041c083246e02c40578b13066a2ce404d8b6d01422d2405f8b5703764ab219ad1bd01072e043e6809b016202845a48b2716fe19cc17a857d015e2c4c5b680bf06c22ce40418afd05c60f5c19a920916ae1afc6df8a931522280c11f433597025a2cb6787f1150e40b45b1408381060cd21b0cb810ce6122c36788e71ab60bec506433595ca0b6c1af8b81013602c40508b49164e2dfc33982f50afa02bc5b680bf10fe08945ab823d19d22b2c010922f0ec207ec19d90492c4e02749cd89b1192208fe17d85ac844b2454827408390fe0d941af8b81013602c40508b49164e2dfc33980af16260be490491c105da0ebc5ab83190f7e020c0ee9495228104965b68b131366283c9cd92ad013a137459c40e7813a4e6a058c245047e2b9416d809b16da188c0578b1306be4eb45c094f505ea049445482ad0f9a2d5c07387f108da0904565968b245e2d2419d82251672163c058913d001d) (ReplayFast.packedGroup 6 0x15648480cd10f6015483441698dd23a74399948e819b05a46fc890910f6015406688a718da23e483993f907fa23c20b4c055019a21ec9038909229e1fc43f78c6d0d721ba492a40cd888a033402a89090ee2214c4288e2b0dda00fc01d81688ee3242443d8055114e453c22282c08caf3194ad644459212111446683c71885111606684450dda213cad64445819a0154484887b2e4e229c53f88fd2dd615b49fc42c186ba1fea066c90910f603344f892232a1a50d2066cdf92b59015602a8657088a0334aeb95ac80cf309c5348f5b00ba54b498e4055888a0b0406695d700ce0f4446b860f0c361c1c31286291212016c3b8941716f22bf467080548ee318a455740558fbe01541a0833d156d015675b80a716c22ff499c89b1136e2b7c3a68759192226945908ac51b9237447e980550ce24452222c0cd00ce183c31289090ebe1f8c43d83e919c2390a066c2c115fa183c30d862900b603345978b1b1546111456c833d22ea289c59e46498e96116464f9212888b183c06682c10c522a8c30d8b1b00b62cbc3128b0700ce0f4446b8707121221ec385889b1d1e2bf47648b350ce62f046d58e01157e004c3ec834103f64b945f789b1136a1d5c6488995036a087c1438220819b0b0403383d10c1e186c3128629121221ec22280cd1362283466f88d70e0e192455d8a991d122b1a324cafd05c64b9c1a08716819b111430782c115fa019c1e888d70c361c1c3128629121221ec02d82e30c922c3c5a28b23155622fc50c8df916d632243ad80cd19be2b1a066c0a700b62d14171870b00260d045fe89b712d227f406780cd014a04bc037891d12ee060a324c44505822bf403383d111ae183c30d87070c4a18a4484887b1bf20b8c5bc8a190ea638d45568a15014e26e4198834119be2b22222c60f05822bf446b861b0e0e1894314805b088a2c345af8aa909160b8c6ed8a0d1bf247da222c05b0c1e18a4312861b11ae1c1c1608afd28b62db4071874b05c65aa2071c0e316710b061f380678c1e186c3128629121221ec02d86491c66385422288fb20e620cc6cd86b90dda0b045938e5305da0e641c8813d023a1f2403388790e921dc470097c316263ae45b64e53a0e61ae446b87070d4627f402d8ffb15c9393619d83411535046e721803d0072046a721d08b145138fe0c6841f08460f0416b4e3596223a2455641b58ce63ee208dc1b50235385657e89091c6a38545b64e358c922dd47198625162618a4557805b1692186c59388d70c1e1c1c71f8a631c6a0b745bf865715c938fe589848b1dd538d63398c9114c60ba44148fb89c67183c59c4e2b92123856a6e86ed20e5226e32b8b3c888b2424222889b0dd9383e5438a931f023e5a6f4c68319b13786373943e843b0b8c8fb41538a624cea09bc2db0392087450c85790ac1013635d866d14e229bc53c8a831ab228c44638291142e160c2eb81370e2628643208153009a373c1b595549b4f20a47a192a1236637da6cfc6791f090956a378254973f160c5cf4d9985b633ac9e14d21910a34826cac11717650ae615c803e9907223c64192da9ae30d7c7b84d6f9c7e35da6adc69f1df90bee33982fa858f0b94163429b910a3d2c8e285f901660a6c7b24d558db24dc2698c2e3068605620b6cd3102da1f22698d65d02da0472690c605094e17e268ec18d23d533f669c883f24d1072e22c87db10ca304c0e481cb038642fc49a8dcf0a4a147c2d984c100ee0052678d283030533be3f3817299db3d7440c4ce9867e0b6c9264cd185b60cfc1d48f7d19b132d6a1b901f11f9326648792b88b2b21f430990d5093e24548bd85950039323e3af9356990f186c6684c7d8f1a33cc0f281dd0d4131ae7f2800e98cf186c9034c638c464e42630c61f14fd311e3f48597206931163f193309853245495c4c0d893e165c36f96e2980f11cc2b98b8d0f2a00bc6764bff9a425de25f9c79118cd2f963048f3297931d8c0074bb989ba171a5d5c62b20b92ea68fc96d29727188c454479f90ce1e7c1994a2b838628ac8e44b8f944e2dde580856300b636ca5a5c8b915f92cee34b961296533564640857710c23e0201ac57d1162190431f8bad020a00d427b485990b231aa54ac6eb01663072536c68714d701d46534a678d0a148c2264a6190564e5c5e74a598d964a0c3894a3d8d964d4217dcc9105f649ba51ac2e100e20c1a515c86110ca21a42d34a118ed21dacb9a4a09921a4662502c61d13f71714045808493f34a5c304843c93e3240c7cc49db8f7a21e24e0c8ad1ee9268e89c85388f8b168c3e2497f90ce43ca351c5cd0d4525f646b8fbe92f31b149e3493b80b64a42473c05b1cbd0bae97982ea8def166437b46a18f7a1a82470d41f02e5227e43b8e96913b22e47d648958fae30322cfc5970b3d134e2cc84d2898f0264263489397365cda144c59105111f762c88e528b3b16745d441eb80b607aa091c58f2fc9044e4238e348117164c888400f8116003a086c10d001d0266089800e810302040074085810a003a033c067001d0186030800e80bb0174007405980b2003a031c063001d002e0058098823b002c08e41218016048a05cc00b0171002600481208f93002408e40b7801202da05ec00901791efe24d86150c011ece53187d71d291ec65318b748eff1e242714735a1322232398c56d0936)) (q (ReplayFast.packedGroup 6 0x28cc23884671355366e225905a9aaf433440e43cd9f920f3264fce17163d32365658aaf1c622ce2622c7ef21a50f361e6919315f90f363f783cd10da32321e6c7ef0f1a1fbc79887ef0e56077486f83cd25e62a22612c7611a8e47e43c5929f08e2119c01e92cd13552fd60508be1184d2fbe9c692f286b30d6405087dd0122355c8ef4be58a5e138a582c46d0e592ba60488b6a9513021cb5047338b1e182443f95010bfe05d439949f18ac229124e7cf6910b926fe04285c48b53186c43793e90d423e2a22bc6251a2e21c41a98fc72b360ebc22b93ab2d42423c78c8195012e4bac01f868d0b5105be0b787c89357206440e85570a19263e806885c8e1300f401c87089073245466f47af8f22030c31e47ad86ae3f1231eccab06a60d7400e8a7e81d71fbc2398be501d6404220bcc450b550d1e007831882a70d7c5c941518b1e182477e81530b8d03fe07f8b7501be2e041a38417106605445bf8ae50e2e0cf402d8b490e2e470c4858afd215a45d459344179066016c5a4805516ae1c5c59c86bb0b06470c57e880314010d1e07f80df184908f61a98f7082a321ec64689f107a2015402d8ae5131e20e206fc0ff2d6221f438b813f16fe515c5a480df1672029c36785830bae28544dc928b067241dc4e740df827e2dfc46b96b110fa03fc6eb8b57068e037c11e8c8d15c9037e1a396b101fe20cc0a880df1a45054609f8b7f01fe5ac443e8dd716ae515c5a48347164e15f44198da90106105c57e8cad17b22b940a88275137d105e38b8acb068221f46eb808305c6323490e910f13550d1e09f8b7f01fe092e48890ac827f04fc593871704962b9403b8b7516f20b6c1a383fb169215f4937880323550d1e38b82db11822bf420b8c6d07ae269c31e42c393fe356494e424b90665ac443e80ff1fe21d7c75381f1027e1c5c0418b7919960d4c5ab88a92126092c9798cb3159608341a0803917ea0b0c7dd841b07360ebc8958afd150e0b8c1eb89b3065d092eb58883320c2020c64f84990c5d04feb58887d01fe321c125813f141e1c5c46b8b392bca5ac441980a7202a2ba42409061283d04fe07f96b110fa04fc1a988a911ae321c12595e511822a4cbbc83af05da3b5c18c85bd21f904fe38b88d701fe5ac443e8c8716ae092c59c95e516ea2de457288331c1e0cf405389b3141e4e6c09f85da849703fcb58887d190e2d5c5ba883b107a1c5c0418b79199e18242c791e706720d4c565859515ca383c16d8b13134e26cc03992491f2e251c5448a831462439446c90971b9e0e9c82642358ed21dac00740ff8e2e1eb4b58887d049608d407f945716921f8c5b18b7916ea1d346328b570d7e0d1c3048dd515ca5ed45498fc92ef10d1e59c87ad2d6203fca2b8b49049608d43f58acb18ca2d5c35f8e31139d092e07f94570f5a2d24b5885790afa160c593824b166e18243f487e30fd621f4b638dd5093a59cc25287af2e19092e3d680ff28ae2d242be8b270b0621a443285792d621fa458987e316c61fac3e6883d10761c5c5658b39002618245828ae503920d1c72889911362087c92481f304952c163d680ff28ae2d24b58857d164e160c59c860910fa375211ac23501fe2c144f2cae5195a374a11acb750f5a2c9cb5887e316c61fa43f580ff28ae1f345bc874d0e2e2d245658b131432004c22c89e5104a208c11a819b24f619d48bf4b058f5a2c9cb5887e30fd21fac4dfc08316091eb64df87ac90731c5c5a48b5710722ce24dfc0ff10662e044c7c9f11dd20fa480f4903a5f2407a3d6c0ff10662e044f883d100aa515c3d6871716922d5c59c8ae510735bb474040f3810a03ca402c583067a0b6c99c47ad9206312a3c1cb1316da2d243c18b38838f01ac17681c681ff1eb407f47838b06476a092ca690f06171a07fcd9b0f9a03fcb4f8aca81ff20ccb588b8123862bf41718b6d00b62d245ba8753106e20e4589871716fe2de400981fb06824db459c88271052201407f8609164e15f45f7895307aa263c166822081ff20ccb588b8123862bf402a8b5700b62d245b68b75106e020cb598ae51ff22c9c02b8125137e586ca92863901fe247a6cdc7ef2b5935e65378c811eb1356e53b8a6f1492320463f8de49953183c2cc887f284a17fc375944c8bdf1f8c2f74c9f90665ac4252906098db0e849e14c4390fe1d9c79492f31d52142c25280410881301e1d3828f23952f2643b85c0972b12cc2f34a8f86a22a3a5b5cb6103ca46b42e3831908da4bca5b0c9fd06352b2603e80011dd929fe23987ef0c3e13ac273854d180d25364a683fa943b029c2409333285526de5ec8d7890b31d8c5ca46dd8dba0f2e35383cb136d1b7642c8a1d0dba29a63b28bc890b32164511c5c9143b11d4bcc49b78d4e07944db831d13fb21d45ca92f2936f1a9c0f285bf0f26288c5e4430b99520c2a484c66d21c523f601793ec91372214158861501663dbcb7148518ed621e23b8cb490e2e27ac57245d3922a163c112860f10fe174ca1285ff0dd61dc46e68d5a8ba742b42e9858f0c1e46922e9d0ad10a2163c1128055113610dc2e987eb0f5e5c34b56489b90fe183c85688510b1e089402b8f070f5e12949e28a1d10f1214643f8c668fbf1ebc25295748ee3163c307887f284a17fc37587339b9a513423c85c6888b1d9cb8643fd828e0e52066c679127d) (ReplayFast.packedGroup 6 0x1b34142913b06ee056c31d810712e2256453a46cd8092169409a8525124a256c53a4033934a0b741d08309150622cc46381351de200cc2d2804914ea2a0c45983a1118e14940c689bd05ba25544ad896d124a20b4142913b16d20ddc1ed863b020d00ce4d282dd07420c2454188b3118e04d42928ef100462864019834b00da47ec5b2403385ba3fc440089a507420c24778802305f200cca418b648c9f49cc03e4033950622cc1d088c7026a14944de82dd105a4724492894312e6256c4ce8ac9055619cc01941a78ec25b4a019ca8311664dac1d088c7137a0b742d280711432041c0ad961b29d600cc0d344ef950622cc1d088c70cf214944de82dd1d1a13ba2b2cb4924e62c9a277c99914310b3e48693fb17a10636011818d16f906be374890d035e193a128c90d1102211c47c418d9aae243402d8a17137a269445983a105ba159419f8c49060a01ac3ae86ed11f60b3c3278bd110da21bc5a48b6d16723e942c18a19033e1d2c5b1818d109a3a5c47f418d9692160c0de88b3007e06343a1828f0f26380c94f881d04a20dc41bb8639201e1b34277863e8e87199c33987430e822c9c30c918b0b912f4648688f903222f42327c90d11064ffc32748fb8aca2dd23aec56516ea00f41d088b31506355c19f890d00b6213c9fd886f118e1d743398b488ebb016c4de8a8311660e8416e88c70cce395494f875d164d159619f805b169226946248a8311660e8446386790aca14944de88b307420b7447d8e8d143123ee459875b10523a2247cc8fb29d223e274bc3d107d2586c3768251262a23e2744c9bd214220247444e8d8c7642c40ce95249aaf016c6ab4e559036205c128886d1caa0dc2744d00f06ed355e5418d568047008c5418e6b00aa355a4ccc28f2a6e2662735c05b0047008c5c04e69a5625c9c39dcf1b0e75386663d8b489aaf2d5c8a68b48914b0d747e24023934a2a0c1d082dd114a008c30d8e69060a01ac6ab886f1fd9355e01189151aae0be466f96829aaf008c48a88a50c36355c453835d189d355e01188a50c3626941d082dd1cd20c140358951137a21b443785c707ae586c7f882511aad36f617c8e4d22611c9e19e914b205d008e4de89a5150622cc1d08365118e1494011882d10422d5c38b8c7b0d06250c492899d12e63c5c1eb833d2c3631248d78281006700cc083402396ae1c9c54188b30742235c4638667114a269416e836518f62d8c01187f123ce2d242c88e890b9211d42368dbd0ec208343c68fe91fce5ba26dec8a5150622cc1d088c70cce0d9463d80230fe22d242c882dd134a3a242e489bd1e2e03f4ac34727914a0be443e8dbd1cd60f5c70c802302a6479c3938d6f166539ae1d089a50fc61d7c3c681bd1de239a619e87169b7b21f44d283a116a21f8c3af878d02a606f4553833d1de122964528a831182524c7344a75867a01f2452cb271d1a02844d28a75122a0b741d08dbd10fa22926dec7eb0e2e36f45654a7587420b7419c835d06be31241828a75037a01dc7358aa894eb0e8416e830518920be453a90b52d0d30f61af8c3c9d1b2d245938a83074249ca744c06b061206f4b6987950ec255ea4ccc77b133110b621690ea9ce319e466c46b59226336a29fc02f00561ad221ac42f0c7e44b428b84350a7e117c80484928b63247c28c8523249616c20abc7f50036055c01e8eb48913291c2444e67a9423b148e791b91a19397e23293910b8d39767f0800e9caf112c9ec4e538d8e2c5271acbe12d2e359c3314aff95fe559a600c117180124ee3b6850b11d224ea719c1f306652a3e3108a8e9c57221477a4e178c2a138c275849f02e52f963de86072abe44cc2e38f07003a003c018849717c938561f197870a062612106c761041a5b4a707c515087a19726fcc7e502e537ce3a882e912a5201e4668df120fa232c40387f31b59042e5f0814b028e042c28580689baf1a3408b86e51b6d369e098813301a1323604285c6951300343b789aa8f8b209c6d344c3853a051c018420d83ae0784018979f077d071e3e1920f0419019e06f8b8100ce482448a8c290142132422b8b3915fa071c1e6c6cf1691071e5c080831919019e1a980df1702019c3f480a10d2237345938b5715163a145bf8acb16c61c5c5a48b6d105a15f43a5882b1c4e28b45228a91147a05fcaca93c1179d019e1a980df0d22392c2618dcd00ce21f40508b270992071c38b406781be1a446e683531c96130c454862b00ce02845938aaf0992071e8138b3916ae2e047038a0d141e324454987c52ef2461c0e3406786a622a43158e4b0986037c6e88bef0ece0d4c454862b0d22373472583cd10661f0c9cf8066879b2a241e64dcda8ce0fec2b14a899702409c1fd8c7e8987037c34895ac879b236c5c040df97021fbc5448b790106037c1a98fcb1b9a0f34261902729aa37465498a0f1c25130e3128df2879b037c1a987ef21260f3454484c29b9b1fbc06f835321260f3454480a109871d7c9d78bc3098643f206fcdcd1ba224545448b81164e037c5bc8dd71d0a236a6ebca9314061dc63b88b569ba30f345c08c4516fe2b9437cc717164e2d2437c8b3895132a246e88dcd81420fec6e68afc9ba336ac544c7610fde424c3c6878b03ca11c423390f5186e2a240184dcda2aa437495c4dab8fde1d846d54dc99f3e2c6a6d5c78d0f16))) (q (q (ReplayFast.packedGroup 6 0x15ac1f786b90e120b5c5648ec100c52b26a33835105f2223c5378af319020d941d78b7f08362b241e888df1dbd2b264478a7115063244a338dc88ad7244c69e856f0a260a14a338627032a2a3c1a882f91112199c34f8531111e29c45798c9115060d942b584e109022b246e4c8c716723b8c593456b86ca223c5388a171922519c3e68e8f16fe132466c8ee91b9215ac58e4ee999b23ba459c4e8f970e2cb459f8ee319b1353600694609227244c6254d3d8c4e30dc7648285032a2a3c1a8888f15e65b6c5c08b39111e29bc5388c9128ce13245938b4919023c4c6ac86cf253a380c04e8b670e2a03d2579ca6f190229c46488b39170234f404e80f500d62bcc900929516392bce6408d4d15e649bc5804d4d879a40ba69ecd59177641dc94e8af2850b189c0ca8ef1061e30dc6a6870b151e223c5378c8117760a142b18ef517023c4c747924c850b065477886271e36017c547870b260a0c3c61b8d4d1e4600fc2b6873f0cce223c5388c9106a25b6c69e806b050a2cf46ff8b2a9a7b0bb418f80f5275656741cb4285a6ce00fc7f885091f7a0a14bdb8d3c9e4730dc0a78ef505da300277ac88f14de29c42b18afd177632044de863706a20b8c5c0907724220f5c8488ef517613c6e31381951de20c3c61b8d4d151e0d440ca8627061e30dc776870b0ac62e041a88c371dda0a844478a6f1776320453889bd0c6e2bf4171907721220f5c5d8924d1deb0274682925d01ea250401b85cf011a25cc4ce89530062069413f910706e30dc41bc812b14f53bc61a886e10dca00fc0ca86b9151e2e044478a6f190240bc77883af15f93bc657e8eed87c63bae79b82b508353ba64478a711922299c771d22129613b2676095fc951f0d0c75a40af915a02ba478c1d906e90c3e2b7868f0e7d02f6313819506a20c5c18c81e503ba0dd4abf8b9b0ec6118c24b856f089214ac39f4063832a552404895fd151e0f040ba8bb52a4e02f403142b9832a4bcc43883511d9223e407a88f1061e0ae21bbd2f310ee18841bb4edd91163b5e17d8a709da74bcc43a87cd17de3cc4a5b4ec990e247f40c88bb49d834bcc43b837781220dda212c53f22110ae6438890d0322109415c841e831706541a8874103164664373856f007e30dc81f4eb990da21cc18b97fd1fb207a275bc6e70dd600fa6c0c76b110a127c6c087c69d6b017c5654a8d94222a32753c49f054e265c44287b58f6a1f1a52fca5f19813a8e3f6849f0c2a0a6a2cac7e92286165274fc883075e0bb464295db203d062e375818a99bb181c66e4e978fe645ba746cc8b03c21a9a6eec8b10cda231c31f86410522146409592ee921f243c6ee4da590e61d943b18c8c9a471f943af8885093e348c3e384e11b4a06ac2a88b9b182d3a26172975c8b631b4c36a888d14e22a0c93982910ce629bc6408a1711622e8c2d8936b1d1116c64b7857d142e32442d84e89852215f47508ca70a4604cc48f92311d121b543698ba29d1319041b388de9cab1844a1d4e4795ca36f47fc4e039ab242bc0548c81091a237c712832923412e0e58d866916612b265c18b3d16562e1c56485389b232f84bcf80689a172bbc580927315e52e3e5c78c499b6622fc5a64bd1a08e2b725b2c7cd0f162e22084c27304d60264084850100610b0e5f580a905852b267698b3c94eb407cab149998d0a391a00cd15d0031265e5cd889b893e226a4b8c60708e63e5478348fb90e642245cd4169921a05a246acf95223122ce3f981e3062e21d46c892f290130014652475d8fe652423a1c10d00611cae437861d2a4e1b360478f8a8c931924350d3bf03aa1ef2327c7f3132d192604893bf03be549a31dc6bf29a916966c18ff08b1b11942e0453b894a32a2277c3cb11a90dde23285c686131d843954305800a0d2474a42ffa5e613e2155c53b0e250a163b6850b2efa4d120c6c34f1a89041ea508e0e81e318644378d0a819b00c4a378d0880a701dc32440338f161e3423a81d703c21a840184005831a2e04002802316f9001654188b3074200cc4d282dd05f2014c066800516ae041c9b580f105fe4f32083c2f9150622cc1d088c70a4a00cc14789a505ba1a2409a93cc800b014c06688c100460d940c682f92d5a2a0c45983a1118e1494019828f020e02fc4de89a505ba1c2c9358f872926249449f89431332256c4ce8a19000a208456493cc800b26245a4828f037a2d8c0e78cef000200143c68c8b0b1a1d7c04d41078066008c4de89a5150622cc1d082dd16fa2abc02988c7019a0d2c6088073235e0a3c2928925127e1a2414289731312371441081cf14de067464083771efe041a142ca8311660e84463852500660a3c4de89a505ba0d2c039892512861a249778973133a37140e182ab14de041c6408f7e81e322cc16e803315060e84463852513322864147870b134a0c142d28689019b00cc541828f11660e84463852509de0332024c0f101ea189c0104033934a0b741d083091de226f454188b3118e149409a80330ee60124142892525de25cc4ad863b06962864404837106ee056c022864f020d18ee54188b30742231c29289a505ba0c240198773026a0a149778049031a008c4de8b8514320f5c404961a850b26941d08ef1067e008c16e89bd227606341eb8b848093269416e83a106122a0c45988c7026a3bc44de85a50092) (ReplayFast.packedGroup 6 0xc7c6cb971325e63cb49d58bcb02310fb6031861506a222242008d9707da3cb2200c063078a2a3c44483ed11a60f141a886151e5a0c5c02f97132756165c02d8bdd0532076420d837507a2125c5e596e30c0252dc04e888d14de32045dd8b812d623af21f6c3c511820d4408c95a526963bb45ee864b05a23d8420d410380be018c6268a8f00f6040c1e280630c2a017c1a888891b2e0c5c07280d307da00f424d87bf1cc6406c2a7855d09c61e243fc8f1125810fb608183511b2e034c1e283170312017c0318c4d0c2a2a3c382803f0c022334240849f092e101420c844f06ea07740d694b726460f3e164888d1066356a1b9c03d2c6e2f52081c05f00c6552462683c5151e0d4444488d300f6365c18b808d0d5e00bc29785310a56040c1b983d3079e2d5a1e9c1b106ea1d8c0f443cf80c62a3c02f888916ca494c44684fb14ee29bc5248c81079e120424b837503ba379485494d4879f185427087f903ba2e6c224837486e70f1430a805f06a23c44691849f110a4e149d587cb103a4894173c47b0835040e30a803d0936398c27084e301aa1efc2ae810303d21fe40d892c0820707747958b9b20020dd203dc61510ea21dc16c887105da4bcc7968ed3092e22342ff8a6f013a02cc5dd83330e0a07c49f98eaf1bdd018e0318c4d151e018c03d80bf02060b9a194c37506310b9e4478a7100b61002172c2b51d4908a66d988c68207016c03d84c900be0d4425981950c4e2434114888f05ca2e3c5388a6f073630dc5418a171ab215bc685943b14120b8c35c86671432231c5a68acf167a2cac1e98641089a040c21a42e580b64424093841f0a7e5c74376874084530ebc44c4115875e08a203dc05b06a21884048967b1d820c6c7648d97186e11bc2e385cb10e614ac8fc8b4701220d443108ec11b2e3b2461b846f0b8e1ef499a85cb10e60c6cb3d852b23f2199c2bc839b111e29c4541807b05c60f3a03dca831432231c48d4063822a018c31087dd07823b22031c11500c62a3c02f8351017e12cc5c083ed111e29c45378a79192232045dd8a3106e6448421792cb2c863c4c03d921119120b9458f8b2b0d8a3e8c34186811076493c29a42e599022eec9088f131ab252bc246857b0eb61d4c493894b13c2259c490407bac864b2c8908d59190221a467d82e5163e01ec5ad42e590d21b1469483290bad01ee17382e510d23c4c05f82f90d0e15ac1ee8329128e2e8c2ec895500f610a2217d121111e29e45188a6f14e22a0c4958493085e0b8c28e83cf87360ebc4638b0086e7223c53c8a3114e22a0c4958a6f09660f3c1cd8c37075e140c97183730926231c60d842e86e74b8c4478a71137a199c9bc82e307ae3a6c1b986b901fa19821e7c88f14f228c45378c81125612cc37983cf16362c7c59584930d8a35dc45688df26f20f441768c01230e0abc1c996bd1fba1c042318a42879f12cc4478a79146229bc6ac8bbb19021474965857b079e218c4568b5725c657a433d867f165210cc29089470a6b39fcbc2452185da300429a8f0d007e05ec77643cf89661bcc28e852100d60f3c18c452191124b2c4478a6f091a32047898a71192215ec6ac84b30b5e112c29089a305b20b8c9bc8c0113a626a46fc8ed493a70a841ee8e25007e237435c8509106630acb5e49a985ce0b944a58ba31d1210a422990409347223c537848d19023c4c538857b1ab22eec90894af085a251c4938ba313a6278422f90f90e96259e05489a88de7223c53c8a31125629bc33384930a3b223c5388c91181210bc43092e3194e0bb49ef442f911e29bc5dd8c8114e22a0c648924d242210bc5988b5b091a299c46397492b4110be4478a6f19022eec908924d14f228c453890d9128e252c5d189d312c210bc55f851d0b0243bc0568e328a3b32442d58779085a474a217c88f14de32045dd9211249a29e451890d9128e274c5388c91295e4afc2bd8e110d8a10bc28e8e0308bd124e6408b1b163e2cac59486c5115a0a121f6ca8f00c604545c084b3078a223c5388a6f192232041f6934b0cce2f743798b4b09262c6c58f8d7715dd124e5dd8c81078a0d44604924d2422124c1eb95fe89273564640960f15e22bd467d85ab0d8a249c4b385d51346278424946f385da470413581d917965c421f6ca8f00c6223c5378c81078a2e041a883ed166e2c945aa8d770af62bec17686f31b2d0fb61e296231bce0fb22b5c8b52c990fb65478063022a2e0445a805f111e29bc6408a7106a222241f6806b1b2e0b641768a192ef21d343a995c72bce37e45f743ed994e2c9a1e7c31f05da0fb497942859c4a3b6c68f411580c62a3c02f84b3050a0f0408a86211d9104561a880bf079e045414c8d44850b018c8138a8f00be02fc2598285079e04541d782ed05ae0f8c15a8390822b409c1a880bf0992223c5388a6f19222a0c50b8c810ad60f141e782ed1b2e01ac56488d30cce0454653924116392b265ae9059176d0f3e4478a79146229bc6ac8a71142e324426490270e122b445ae8b4f20b22cb459f8b031f5215dc1e983ce8e133a6c57e456b9112519c48b8b811d36237c1e8841d07360ebc6854285951e017c1a88621012259ec7608ec91b2e55fc1cd8b8108de171c2e587bd0cce4cd4bbc8a93152224ac541888d16de52d2031ca8f00be06543138285122634f401785130ade)) (q (ReplayFast.packedGroup 6 0xb2c1118aca81f3062405980f481b70bbc1a88319036206b40ee82ef0012018c938810305de0034004807b005a0ac40319549151e017c1a88fd901f222143e4839702d9002603d802d0562040c03195490b9a2a3c02f8351017e21cc2bc886f10ee2e6c2cc8317063207740d680db001206241f687c90902127c24d8397007e1004a5b83e912022234141884f043a29c2004c1ab035a00bc016829905920fac0598f19001205e2164c88905a21fe41de94370592106a1dec61509361efc06a93f485a3127ca9192c08533222448b812682db222430a85cd017e1004240860101aa1fe49fa40f98c2a173405f80b31e321804240849f0801036e5cd81ab035a21dc43788730b9a02fc44480f902da0ef40cc87c9072e036a0b6c6fb0dfa049c475874481f317b45cd81990b3221dc43788730c2a173405f8889031203943e493f5072e036c37d901f07d21fe456094de81b71c142aa855d1d5e207c21a407b80c60d4403d887717360c5c0ec957e80f70ac4031861506a203e4168844d089e01ec0c487052036036c07291b50bfd01ee227844d00c60ac407c82d10c2a0d4403d80f50bfe02344388f3500620a6414a81d9083610a40bb811d08f61c1203dc44f089a018c15880f905a2040caa486ad0c2a017c1a880b30e0a406c2a780d509c20c7c03d80310832053484984672cb901ee1a8831f0562018c547805f00560a6414a816d083601ec23dc3972c6d113e226810300c60ac407c82d12a921854547805f06a23cb41f696e30c0202cc18c83172afe023406a81bd052a079414c816d09ce52dc20d8397089636e444683f11ec229c46ef8ff314761e04a5e444d80c60ac407c82d102061854547805f06a22224240849f092e126c226844f031e00c423d85fd236a23c479a447b81a655e40ec831e889f22242e68351017e10a48498401089e02cc01f83e32545113e07a85fd011a58cc79a444d86a21c140c483bd82ee4a8a168c6152a920d4444183bd0df6407c37e82d1031e00c42b98447092e17cc979871f023e1134072837509d6424c23e444da5e60c7c0ec8068888f18542ff80db1b0d0b4680f83e90df61854aa4805f06a2106c16885730062023407a831f0be6138420c842fa126119c2144419a73a07a21dec8830c2a552402f83511d3a0ef426985fd093655e401f909307d211f42b984eb01b6106c16882c9a44a240207cc2b100c62a3c02f8351111203e40c78031089a111c441818f00621f3402f83511112407c16883e9083a23ac4468a6f177610bc1688351031e185420c85ff052a02740b682c9176607c46e98332889b06243e682b10206018c30a8a8f00be0d444449467111a29bc6408b81122e111c35c870511be126c1e8841905321072223c3ed085f127c26297710ff1106618f8f3501a617fa090c16d0bfd03e6031861506a2048424b849b09a210a407c80fb0166023401f803105a20764b8e841a82431f34158810300c6552430a8a8f00be0d44444888d14de32040908f2d2dc60c5cabf81e50ff10486356835111121ae420c8883203e1bf41f4841f083623ac1689511006202340a6953b0ff2111c381812108511066a3383cf91122e0448b85dd11bd0ac608180630c2a22242cb82b1083230dc136842f02e60f3cb71442f80c6185421783cf1e5910be1a882b1083230dc0318615020609b4227842f0852113401f8eed2a920f3c23d44939e7600c223dc44f186e165c1a883192afe5964b0a444d8c2a55243788f2d15fe55fa217c0630c2a040c02d82b1083230dc13695490b9a2a3c02f8351017e00340cc82ef2126360423e84e1085e10d43b7844d0ae5113e05986f50c0111362a88fb2886b158ca5b888d14de2eec6408a77149229c4990804f1fe510be2cb8eed2b4a502a136c05b00c618542e68a8f00be0d4405f88890902127c24b817325e610a48498401180209b2200c5630801106615881031112016c03186150b9a2a3c02f8351017e00bc48b83cf22120ebc2b184190902127c24b8401085205cc849442986ea55e407a4419805a165c30095cd281a294a200d4b7111a29c453b8a6f149232045dd8de505060b8c5d8902f07ae013c926854900030004821428395f22bdc7678ab8809f26f41718bb1205e0f5c83b9211249a15248218037009e012c4ce8a191e2e0de4141910687db1854796860101a60c62136c2ed075e125c24d803f07c65f3479b826d1fb90ac60c480630b2e016c08186152a920d444448917079e3cb4a05840109360ac41f6803e8803165c30a96e30c0205cc06d84e885630d44547806302060624444805b05620f3c30a8f2d02f6165c02f80bf093e125c24d8173007e0a842009335063255e461b88f70bf910065c08709296e2d5c57e888d0d960b8c1eb8b7f14e229bc53c8a83137a3204518938920aa44ec88e43cf80c6569435c805b0206222448b8a8f06a20f3c1d782ed2bb50f3e02d870917010ac602d8889122e2e042cb95490c2a0d4407280d3056205cc1e786b92b4a361c24b92f31d362bf41f6c3af2bb50f3e2cb82b102e61854300940b092e385c1ba90932809040e0318615151e017c1a88889078a040c02d859707da062420080e501a60ac40b984291e5a1efc3008317007e12046259713089e101420c93ab296e3cdc1e744298c2a361c24b85f11fb20dd2200c3c51182) (q (ReplayFast.packedGroup 6 0x21ec5c086c510da5de46fa8fc710664eac40c420d90fa21fca2b81eb00821e44ad64041808209b443f887d03d621ec438886f10da5b4c0f28295053a08343c588972c62171c1cb824508a10836020826d10da5b4c0f0829d052a079443d8b8110e208341cb968a841b21fc43e81eb04da11b4020886d2da607840ed81e510f63f74b174041841a09b443f887d03d621ec5c0886d29420104b6982c92b0e11d423680312f3e04440eb968a808321fc43e81eb294221fc43e81eb10da5b4c0ee82c90082561c236979f19e50b26437886d27021e2a106c26d10fe21f40f5887110de21b40d382c929424d149448e0f0a0600c4106809303ba3644bcf8205077d083643f887d03d609b4437886d059252849448e0f0a064d140d3820d006221ec0f3962f2a0e04448bb85e4859309b40d3887b10e207840f2829503b60a745e597112c5d0a665498a47141e3bfcaf88aa884db515cad6945710fa21ec5ab887f16722e0458981eb053209b43118aaf014e0ac457e856307ae420c4bc42b190fa21bc43682b10a06239a158c87b10fe21f4438886f10da26141f183e52eaa00fa14cc87b17021b1443f887d03d621c434a82831aee2bf44c283d111be22b45bf42839526283c5b68eff0e2d09b643f887d03d621ec437886d0b8256148b3975284530d4c8aa420d90e221bc10681e103ae081432c80312e5601a2111c68d03d508761d78f1883633b942958a88835751bc7439470831751bc8c6416d82e24562081d77716e502f63f687670771018e98e9734802300b44d5400980c618540048011152a127c03d86e9121a5b8ca91923480f7018c00486150022303424f8a9506a2244caa48a8f00be519c03d839b186e0ebc2b780bd183a576404e86670a6213845c087cd111a33645378b01177641da05ecc0d28ce221424f86e71ede00fc5c08103238a02f443a8a8c817b221460b87cd111a29c45378a8319022eec6be8d0a80f7018c0048615002230344899467110a127c54a8a8f00be01ec35c86e7007e2e0408191c5013a02f443a82d917de1f344468eb314de20cc5dd8f490f9502f600880630c2a127c8e28351110a02f2081c6b9110a21cc5cd8f6518e2402a05ec319142221e203dc49f152a18546068351032a017c79696e3297602f45cd8317291207643e493ab270a0e5c9608373244a54e4173401186a2018c0048913032a1854aa4805f1112004436f8173061e3cb461b80bd04da17ec18c831701aa049c273837d1b7224b2008c35100c6002448981952a921854547805f111200441d782ed03162434a33807b0a7e1c7405e8eb9296e1fe45c0888d14de3204ad68f6905ae106c1e883e511ba00fc41987311b72205a03dc0091226018c1a88011075e062c486946705da0654aa48615151e017c081856f02da3e4c39f888d0d721b9c5388a6f007e32041f1807b08362d3c5c386e31dbe0b948d441038012244c031835100220ebc0c5890d28ce0d940ca9549151e017cb6d94b717022c9c4468a7714de2924640810316fe52dc5658b4916da2d8caca85b082070bb41d7835111be0f442498be9072101ee35c86eb0dce25f446f803f04e2370a008c0630012244c30a85cd151e017c05f807b186e0044081888d14de2eec0d580bd031624345c08afd08025d3483b418b9226065430a954900be0d44212818a8357185438d8725031502f630a8f2d0179040e0ca861500be0d443e694b721263d4c214401180120654031861500be0d4408187cd296e10bc0084103951e018caa4800912262e3c0ca8c5116fe01ec61b861500be0d4444681ab02061ae41f78f2d0a7e124a0d5c88d14e22a0c2b28b7e80f700244898b8f00c60654aa48615151e017c1a8856f18a22dfc03d873f0d7205b44468a6f0206320466c97791dbd05b6a5b84710021040e5388a6f142e3204bbc8ad1169e2c0c5b986e31dbe190417183672cad01ee54780632a9200244898b8f032a15bc6288b7f005e222430a85cd00be0d4405f86670a62004466c839b2212528c79680bd0ff247d420040118c2a1f34a5b909309c2125c214400980c61854aa48a8f00be12cc08182b100120e6c61b83af0a2601ec3b984711a4606ac0b68010835731245bb416d8206018c30a805f151e55241588009186e0ebc03d84711a463ad4072c7d716d90046545888d19b229c45a68b2b16b62c045b895090afa0b8c7d28a191d4200443ab804320cd01ee1cd8a8b01ca22345388a830452342c5a688bf00f503965ab8b49296a372c63d407b85c60e6c545888d19b229c45a68b2b16ce15f43bc4011911a29c45378a83177608a41998acf03f62dc2004c06306a20044004849725e900261a880111e6a0c7c004807b00c618542ff80d525ea118c271852708820c5a008c00900f600bc08180630c2a2a3c02f8351111200440f4899708e2036c24b87630892149c5b284e3111a29bc5dd80e5236a0c642ff82d9013a0cccb258b6c81cb039406a81270bfe220c48b40dba5e60ca2008c1bd001201ec031810305622a3c02f835105de07740d681b101b605b47d080110be221e2008d4b70d721854444801128ce22345378c8103561fe427380e5079d06ae4468a711476112c294881d1bbe3fcc3c091351d650046441901f07d200420b6c2ef172d00464448615296e1fe444684471b0e29dc20d8011132a) (ReplayFast.packedGroup 6 0x2ce401a800716fd02c62d1861f0c462a7c1588aa6800f1c5c058822d04da0b6c43d8023006a519c43f8007204e2e04053833d0b06175c67a8a0d142a28644dc879d066502c6116826d0b0621ec011803528ce21fc0039027170221f44388b530cda2bac57e80b124ae381a058c87d050e02c455542b18cda0ac45068a0f150628bc54988c7121239d2158c2db0cda0abc2c1848324ca4a4c2bb82b115222a5c5418a311f0e242484d90ce856302a416d8d291c4a0a14191894b134e2564490819f23960c1c1d4807c850b28bc14242af8b06417c50c898107be28345168a911d020a12143c023045a21ec43f820c845b08b4136c023169108b601a80070b062b945bf822d16ae09167408716845b001c43d802310fe409c5c08871141a283c50b8a932ef22d5c1d794d884471ebc06f4035806a0b6c4f241eb995a2b9201ac02310f62e0401a8fc9205100d643f8023122200d466d84c8834f2b642c18ada806b3f24003887b10fe008c8138b8115fa381401180071222069c01a80ff29ea07ac43e81f7afe22db20f5c1f70fe20cd20d3c91110f62e041eb8ce515f900d643d887f0046001c8138b812846238c5498a03141e00d438b8e1b16622cbc4f5869115b100d643e803529ea01067b58b22806b244443d887f0046001c813887d19b6387cb0f87ef03ed001e0038915006a388c3524035a4b2001a019c21524a9001e04181eb0446001c0fd81a7004621ec5c0887f1c9a01045728b39155e029c65c8e1a800f00cc59381a710fe008c019887b1702001c5a686f915b5001e0d38033004621ec5c0887f000e24dc55b86f9159d001e0d38ae510fe2ce4589887b17021b3c16d8223034e008ca33887f00661324436848b290e48fca898c15141a1d4c3ab89a5000e2d9c56787f10f1a469c0de8718800f324450b86cf0ce600149379369058601e4003892313ea25cc01a4223834e21ec0118033170221fc43e8b710df22b82106c6f9170107360fd80130682280c4c98a47043e08847a382870369069e43d802310fe2e04020887f167221f443f887b1702008c1068033034e00840e6891509921a8c5078a9306a636fcbbc83d11f8e0ebcacd9529083908360f5887b0066069c43f802309922e0443e886d1e4a083459a91cd161e185c5af84591c2227fc6ac80830d4508364368f2503d621ec01981a706a6008ca33887f09922e0443e8b39162601042459487141a28ec648822315fa3f1c1d781bd041a5fe2111d7f11cc1083643688711e4a008c8ea8d2f00d649bc5a141eb80662c9a0e6c6290659069e49b8066826f1f6409b415798820a3c0e64137891607ec05383411bb6477450a8867247500ce011887b170221fc43e8c6528ce00cc1a9835d06be04dc0ab813b2d0620cc07f8afd200e16a20abc87f0f222b2c5728b390e2e3354589413780660d74565803306a621f4572861b067221fc59c835f155e029c5b682db10de07ec19989b10ac22d8a019c1370066195a09bc03301fe186c48a88ab10f6008c6329467170221fc43e87910fe20084196813b026e2b2a09dcb35168a45f455541378c36245445587910fe20084196813a806700cc30d89151156008c0ab81a7169221f443f887b1702008c6328041042a1fec59c9467122a186c2c18b7f16c61c5c3a583411c0a20b457e813708ae2b920d3c87d16d9055e019821510f6008c6329467122a186c5c0887f10fa1e44010832d02762cd45a291cd15564834053929d1c6233d45078afd10662a4c8c385a8827722ac3e6802310f62e0443f80410f22085443d8b8110fe21f44378b390e2e2c4c92a9083014e0d0400991ed16d62594450408b83f6236c54989b3141e291c3d18f470f52219443386a3160e2a8c1a08e4124921e7c1ee809f081900ce565887b00462e0443f887d008200cc5b64041879a2ce2019c87b170221f430d891515a6319445587f1162621fc59c848b0f9a008ca338b6316921c5c3a58583014e317c3c183270461008e43f887d03d6008cbaf82230066561c30d8a4b28fa010409d886f01163e2c1b48058808300cc43e8023121e56b2019c87f10fa07ac011975f044621bc43680330082239c49b91668083008c43e887f044621bcb9c81eb0c36292c43d887110da01047bd934511ce003c281803103b2263c8644041804621ec5c08ae5189e2bf443e887f044621bcb9c81eb1bae00fc438886d1c2900ce011887d10fe088c437973903d65d7c525887b170221c4436947d08ea00cc0d38c7d1466130c40c885d1ed25a2a011c20d10f60914011915515fa0ac4106887f10fa07ac020861f04da091443d802322aa2bf4a6b887118020abc1f1803f0a1221b41164023848a21fc43e81eb0082187c136820d10f62e04438886d15ca2ce45ab86c50046528416a8157155e029c3938afd29ae300415783d107c63eac01f89b31f662a4c90d402390f62e04a2b887d10fe07ac020820d16722d5c362861f048a2b943fa886f0b821714158972915fa5de428483d715262a448e889b30046006cb30424590fe21f40f580410c3e09b443884f9048909b643786951a110916a2b887d10fe07ac020879116722d5c4388359155e08341368afd16fe21ec5c08245152626cc4a7829d86822b2a136c87f10fa07ac3c8887110de0ebc7e382b12d424eaca5085bf072e076449d8fdc848b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c9caf241b3a5e653dc6579203083d068e1be8b5680e301c45e241979586060455f417385e22e0207bc231148a0c94695408987d6022200bc7d7002e224204dc09b01ea0f1407b94e70d6a53d46a488d30a421a9c0b9829504ca084c0bb801f2a7a2e047429779152624acb8b8b7c82ef0d4447a417381360f14469842507961a9c3338d4901ea539c35a817310ea4bcc40c881d106632ec21c8557007e5004b6082bb06220c342e3841b02f64b14305902702ee3bcc5c0417795262a5c5238a310e262c2c6738b5282e7026c1e288d30d521a9c35594e701ea352429080f70d6a53d4afe84f902e605dc61c8d97037a0ce40cb8e852c825de20cbcb8516322dcc55a8ad103f6314a0bbc00f0eda206440e8cbb0aae065c01f96c105760c4c20d4173878a234c29094e719b60ffc6cb800f0eda206440e9401297d03d61e28cdb05da35249cc86a704d653fc81983ff0346365a04dd4f516fa53d435a94e701ee026c0bb8173076a35244458a6f190229e451881b30cce1a9c13f8b1316ae2abc5b68e85169203d484d8a3d21ae05fc4208bce83674e640b9d4f50d6a03dc0bb817316fa222c5378c8116ae2bf486d8b4882e7026c00f80f70d2e234c66d839b29ce53d435a81730a6a06cc8aa969928264ea20d9c3c7081e102c9bf4177a9ce2e0204dc6b501a62ce404d8b5681ef53d43e685350c9903d65be8b5716923aec5c040d38b1e336ca7386b50c1603d41f681770d4e1aa434b88c901a6163c135945f288226aca288507086a3a64b718871139d03d666d860b29ce1ad407b9399076a1a9c35486970a4209ac0d98bd9010a55e41c8840507fe03d20d9c60b0b1e119424b876d0ac240448c0843503a6138a07bc60b01ee2bf20bbd4e70d6a4e64069d62f06b6163c1f68cdb29ea034c46985c10b8a103c651846908ea14a4042881d23f206cc0db824710f222143fb40d386b6163c1f6854d29ce1ad466d94f50d561a9c354852111920b542a985bf010a15840bb803f0e0a5004bc3880f28a2034c300417781663afc0bb92c70c0222141ab456189423c722a9c2d506b6163c80880f9023e154c2368439103a47e496388850fee282c1234553aaf226ac034826510e200fc9f985fc87db1d843b6876f010a0fb464640f786ca153435a855306b6006c2b185210ac21db4042957901ed158e46991171945158635485212302158480880f708ca55e22b0c085092e4b3a2a9d4e70d6a45522a6c6972dc24f4229fce79110a127c37a8f648a6b1d846a3878b08ea11b46518b3b1356234c14a86a68a4f4e2c44645218d521a9c34b82691511147643985c489f720cc696443da3c210f2267d727121608f41a996b30c3e1fec95883eb099e27e20b6c353121601540038cc5190a3a7c0b691c289ef072458444e9a00e276a23dd30b08f63bf2270d46b11b90d5e21f84e084cf0d4c7e587f12fba007c13340ed800e487c1ab81e30f5a13a4076801e89d3078c3f883570d8e3b1a117c7e30ebe001c39d87e30ebe001c66f822f2006390a273c0071cd11386250925289a711045ec44d185da489a267c5550225131e39b8739024d130e765847509f1124e1a08bf889070d74706447d9222411223dc55309b9118e23984e709d615349a68b8c88af133c26e444f8a62468c399444d800e457a223c6b92a0257921b3c36709ed10d6905870481d713645138a7f01d60072217c7f31d1910a63f98e8d22a510962da87bc82471bec09144198b1e440a200c02f14490fbe3b08cf287db4cec35485c4879f0bbc42843cd86aa55921dfc8850fbd0ef600785c48773024457493350f7900f601e8039261d0df60c08b3886e7281c5a140eb81d629fa1b7c76911d10da643b86a086cf27bc5d14359894a414a19ac09106aa078c5b0432790de0c9c3de432d8bfa54bc831432b800e4f6c1ae8a37003e0c3cbec432983c2322a11dc4730a5e08ec6454327840e41ba187c1e31b8e0d5c64985bd16c10b9e0498a692a3a00c2168c87329e61ef2165c1e30fe6322a149c36f184109de0ba8db483731d8c3b2837482d73e549f24119838a0e9c78740ef83aa0632070c0a71a1d008e165811701c2008cb628db6804703841f28d950046003408b859102d6046428a8e3509fe17242e0827729ae2f5c0158293272203bc20d411981c20b2cb62410b904635ca070c3e50046045c2c8850b0a2a513ca50826b17ad008e08b802317b20efc1f291ce8047008c5ec859102ee05d4762810b0a29008e5ec81170076164407081770732131c0dc8119004621e208cc591007603841658ff102310b2e08b859107ca0b2c5ec82e7239e0e6443694a1077e14540ba810b098e06b4b69410b822e0e4c8e785030bca042c01842cb85962f2c9a2826b29410b2e2368763001a0b2c1f281170072316c176878b19de5a6a13bc00d00721644a5082770a2a482c27f94d68597045c01c859100464f5c16594a1077e14540bb82d10b920b9c27f850b006209dc0a3920a85cf4f5c39684c685a31644236872d2b0d0b2e01181170b220b2c2368bd90e5a5b248e742cb8b22008c9eb811707ca473c43a82ed0f161fc4b4d42c9867e32c2161c829104e373a158c6470c8642c4337893e850f40ac7588acc84db07748e0422d90ce29bc5dd8343002e25fc7c1894a806b29bc6ac8a7714920cac2ec400790fe) (ReplayFast.packedGroup 6 0x56a129c25704a62ce212bc115000e20e2129c21100ce046c5a48067022a01545c086cf01064952108c11500ce168c09480a082371d7c3f18007023504a63af87e319a6155a033c11500aa189411185a3022a01543128067025224dcb56420d822a01542d1820c841f07247e94129822a24dc094416d841e084416290068253045461488c10b460454094805515ca0fec5a4857d1b9a0b6c5b68083155e2d8c56581c90e9633ac7e941298c4a0154033c0071a0e019a08ac11504a6095c09486132d6504a60948b6d04ae094c08a805b169222c42be83a1207a2b2cbe181fb02da2bf41718d8301fe2dd43a991012c490e865898b57010604a45b6825704a6045402d8b49116215f433e8b631d262d045e0874b08b2280c16c82e31fe228fc5438afd037a49cc1cd95eb185d0a2e3f78c2484af045402d8b49116204a412981a302da2bf402d8b490afa168c5b68b3901062abc4ae823d2d661d2c31787ef16c505b6129816d0229094e57282530252045402d8b490afa2d5c8de8d83155e27ac64e8ffa84a7020c2d183a08413016c5a4857d15562a6c54c8dbd04122aa40fd82db182a2864435898112a63bdc0cd8a0d143627fc24586a30aee18fc5f596110b32145c8339115155a251412b825309e5082616d8c150e9648fc0e48a1910d6254c0cd848f1322283452289ad13fe116c2bb8a352c220a2a094c2090106168c09483a18346230439042098252020c08a85a3047a5acc3f4862e838f366c2d54129822a4bdc0e387e30251071e2d281148253045402d890b2032020c11e8e46822b168c10481151692028486085a3038e08245ab81151692105c07f83fb15fa2e0433e81292dea428c540412996ae2e0409481a30d72168c0e38209022a2d2420b80ff01421f8c00388c128b20fec57e8dcd1ca6424c2f78bc308ee36b425385130cc25d6401f82a117621b2c364867d15222a0c46390552b4104a62d181c704122d5c08a8b49082e03fc05087e307f62bf43af8b81118219f400381292ef2396c549839b0742280c5728e531d5243f41a98e570631105e050875f0b2d04a633e902f2c424d5a08ac20916ae19f42be811502521f8c647412996ae19f45c0811515222a0c46085a31b9a1afc2be8a170c7e146446382910c8204ac54b8a311526291c1048773025210ac01489d908be3c149e78b6d1bba12dc6fb4129822a2a4c5018b570afa57da08acb5717021afc2be82091182168c6e6867d0a8604a493785ab00d6112c5c088db106625f4bbc87610f161e4c40c87f114660d4c08a412996ae08242a1857d0cfa105a022c045025204122a1cb810d7e15f446085a31b9a19f44ff8a0313a22a1c463815b85221904095863f0a32237c46d8e2502b6150c5e74209838e08245a4859f16ae2e0435f857d1182168c6e6867d0b6a2a4c5488a031506285c7f888c70c7e190428c880102560a449778f01161e250c3a589c91302381416d83aa8b6b2d5c5c086bf0afa23042d18dcd0cfa237c46d902f07a220cc57e85bf13fe280c4e88a870c7e19042da8ff08b7f3a4c5ab45b5918e13b407e839b1cc9167e5ab82091692071c3cb8b810d7e15f446085a31b9a19f42cf8ff110023a4c4ff8f812839167e5498a031d2508260e38b811182168c1fd82090b6a16fc2cf80ff18fd167e050859f188516fe2d1820907f62bf42df8b808b3f02843b383fb000e1fac2cf8c2725e647949a245b58b460fec57e8ae516ae49ac54389a718da1c5a104c5a307f6071c5ab88c10cfa2a4c5488a0f15063fc4b678083003e082470945a980ee0bea0e3cb570b52071c2da44f7868213da2dac5a301422d244608dcd01be019c572808305b615f433e8aaf1b7a43fc689877b16c5071e2ca85cb0fd216a45c088c10b46373400381a31fe2019c3b3968b0b6a236c8c38833038d16d604185b48b9716a42d180de8b7f068c81745a98b5223042d18dcd17022d5c0038d430b7e02841fd941f0ece2bf462381a30cfa2ce42bd85cb1ffa2aa417187791521172e9c1902e8b7f001c6a187f516ae2e0446085a31b9a2d2435f835d1c9616d446f83d10b9616fc39045cb97021afcbbc45bf97660ebc17680972d4116d62d18dd08b53001c6b187f516ae2e0446085a31b9a19f4111835d0c26068c2da80a1099216fc2e593570b523cbcbbc45cb8cfa23043a4876112fa5c8457245bf8b46028410645b58b46230439085b19166324c2388c368b532a6c56c8bf7141a386a2ccc05b1b55165e1fd8ba92d3a4302104c3fb01420d4c003876718863ca43f5820925e656949b145738d7e39f4817456ba63a00ac89344df97c21d9c37086e50caa137a2b1ca0f0d45155e00388390fc6046a2a9c74b1985114e5068a0f19222a4c70885ad08a6302a2a6c0990725148668d8f4089c71fac8f342eb877e163c74c91c502ea0baa21ac3cf001d10966b79076881f001c30f8f2088171d2c4f88e44807b00f47214405800e51f464342238fde0fb400388a504450fb60038915255d0fae3b383c7908e1f0c192c819057b0af460142eb816e5134175430d9cc22bf210cc219083d0bbe514878b08da00f484542bb955e2d5c59c8ae51d02355c5064295800e4f5a132c7630b32220c6ec424785de4d6a118ccdf22a9084e00382ed075e376453496a083a7001c3f180d71f8e1e146ec41b78d72)) (q (ReplayFast.packedGroup 6 0x44803800700ba05447f08059073105460a8805d0022401c3de887505da2f6440f84390b82188c9c8845107f9017602e815182a205be295881a82a30044a6b8d3e80bb401c3de80070b8a172430f8b051c590046003805d071200444ed87491fc23f745a487bd1aa20434b2e805906fe0f44a7a95f507ce5a840a88b8115ca05bc59c41518c123bf40a886e307ee1aca0b7c2db20bd0046003805d07123f841c5913d0ede1644008816e80bb001c02e913d04e64234afa41b184e606c202ec7bd00ba1ad45a483d1000e53d41f283e728ce0e1cb7d84db0e920fe41f98729114e333405d861b0dfe1b421c3d5f5000e3f843b68507070e207226dc3e717021ad4a7a946707ca57d43de805d07a2001c5ec872d2df60e5c3a4826b102a153c034809d0de600c426d80bb03162b945578e8505b60cf473d44db800e0d7c31182ad1726063c7e880fb09b611e2379c7bd0dc602ec31190810d491b8e3048c228a9f519c5a483d1000e5cacb9a808500621b442a785590dc651bc2dd88930dfd1b8e00385330b7a224c37f89152ca11b466868ae5155e201459c405d800e0bb47f083af2d423ed402e8c6a8d6b001c2c8913d0b2257d45f185090d2a528433294d704d654fc1cb88751f651ab63f887eb11c11a963de8623137d0bce3b782f28d431dc459346838b82318c2e4467194d2288a2cfd1d905c2167a023cedb218a373a021c0470085000668282e30002013a337ca690f0e38f232cc8650efa35d232bc8d31a7e09ac35345d98f3e17622f1c6cb0bc6236a32ac8850f8119061f395768c6329c45378a8319024212314c2e50835189648392f9110234948df461791064ffc9fd8cb487570f749ac42ab852227144fb8a51075600940998131055620ba307c3af05da0c7418c834f03d117ee3b68816855716cc22c82aa8213042440b45f39e7a17940b8813d0f9117c62ae8cbb0e0917beab585f88bdb20944118dce8bc318147c545dd8916172e4a3929909791636194946e88b71ef42c6845a86531fcc19443bd8f7a16341de45b5812e49da2cfc587143116764e683e08b370014a164599a0ee492404f8ba689fb0b6c908410984e209ac084803f09fa4c7c3a14035806a22422cbc82b123d060e0aa8182832322044868ead0322364c47c456b869e16c22b1c88f14f225a46d38de88aaf024432488772a4e0f041e645438f7a338c1de453b923e18c228bc74b19fa2982278c1332461137e3ab8920896f223c53788ad19f6299c5e742f385e65f6a254cc5d093e2e6c301448f80ce2dfa13dc6b9204e528413d42278eca089a22fc1d70fce509a22dc7bd0b821714237972c877b1ef41de445380464d145ec8fdd07324784bd444179256056c14243fb94e2285c45d866d207201321d0d2f30c590d3619292c28447187c1114257913e095a198cc190b3a2f6212ec8ad145e2a1c5498edb0e22231c4e095a284af142c3b3859126aa490c9f984371c1e166c01f425380065efa112c52325dd08368c78d0e83cf0d3486341b9837255ca0e6c84f203d06ee11d81e7191506ce16d91b0832713c4338863e82b729e45188a6f1902296209fca6f17763204538909103e6013a093c587174d04565c8872c81db18a40dd40a59a9e12a2033c115000e0734a2180a500ce1d9c0768ff080cf07340338353024d019e07685a301422d24339857d00ce2a1c501822516c5049e08a8055170203b403388c10b4602845a4857d039a19cc6e680a50e92389c5488875000e49cc7f8839b0ede1db418c806b012e5cd442a89ff12a60b8c57e8d0107a24a5459c860f041903b605281cd022a168c003875f01422d240768a8724e60e6c1a98f2b199503b603381cd01da049c52380a50ebe019cbe1811500aa2e043b0813f039a48244f141278b4602943af80a1169215f408a805517021d8409f80670d9e4b6c2b18a92814b0734033811500aa2e042d1800706a6510c48a9209014a1b440508b490992049c5438a0f16721b3c35141278b4607341a98115122a029436880a1169248249398b390b46073408a920906a6245405286d1014213245a4805500ce001ca218b810d9e158c0ad40a596c6001c08a81cd19961f34033920928860d4c46085a300aa37345c0812716921324339819301fe20040528a8714060892052c67324e60e6c5578b131672116451c86cf0b561d2c22989ff014a50720c9c6730b4613245898b3908b238ec96d4127839a04542d18ff1122a028467083fb000e481ca21835304ae094c09381930e4606ccb50958f17e9095e1e08c3707864d9c281825d10f2137c70480392c7638fa129c31f062e15ac979422597f62c4a021c0430661083643985ff0bfa1b9c9a7400b801655e20e6c115000e245461e8115122a01545c085a3000e07341ae8ce1114e0284572860f0df1073608a81cd00ce168c02a8b810e162b946278afd07f608342f08cd30ff614ec2228ff0842339346de8ab6839b0454003883900ce0454094806704a60454112870b0bc208445a488c10b4601546e68b812d16095c1d086d50da607345438a9324e62b945de83a907ba251c1618b74839b0454385806704a6178402a8b8104222d24112968b04ae04fcbe18aaf16262b2c0e68b6c87435f0c7cd4257800e01543b096fb06ae32a20adc6730afa23042d1811500aa37345c08a1b1526) (ReplayFast.packedGroup 6 0x16c1114107a23210040dd86b2817318242c7803d01720164b2e8cdd177102e62c78294807b041c0ba875f01721f8c0038c57218211b401e8bd927a500f63af803c82eb0044766415188a210f20a4cc571fe105160d18e6f1661041e05c8011020e32b418795ac820f1fac05c90750022001c643832106ba4bdc6678a6524be2e0400f8327028a1d7ca2c880b016225341988106816300445bf81a301fe2d2459c801116f202c20a2c011064256b209ec6090b1e1b8c2e38479086e1cca090cb7f022b00447f8410f80ce3f245bf40ed922a03b2008c01101733f2404ccb7f00bb019c5934011a9ea02e400880990f7a17942c880fd0be62d242bc810f00ba2dfcb938ee5170206dc458883309da048432340b9802202643de85e50b223cf409e87c902ca06c42f9861b122a1d0204cc10f00ba20cc0088007227a02e408a8bd92df604347ee809910222f4c1c8814502920ec4a3741498cce0e6c5c0902702921aa472d8b7e82932f6c3594145800e44f405c81152df6016439685c90a3a187c23c802f0c1e001c89e81150d4a02e402c96fb0a3a043c7ee805d01322f4c30d9027169220cca7a8b81116e05145bf4115817200440038fe10eda0e3440e8439022a4b7410d41158172001c7f0838d0eda207421c850109da44f40a482ed01fa04543418b49021e017441986670d66349c5c09027116e190c090ca1311b5045605c80071fc20e343b6881d08720bb430d85c7022a4e4205cc007002201741c38fe1227a02e40a881210b8e17240a0861b0c4605d20a0c14116f504862348121006105d630f800702922d245bf88b1021e06dc3b686c31fc20bb402e88330022199c2dc86b308022f9c280978709a612042ad84af108e2e040bc817b11b62a4c54b8a0f14623de43898b3082a3001c008805d070e02e47f082ed01064e420a4c151179505064648f3f0d4d045600382ac8173001c008805d070e3f843b6913d021e00b405c81470292023c0a0839508a6234c361827110260454232846d0b7a05d40c28571122a1d1a0c2c55d0aa21cfa0bac17502f32dfc0db8b49116220cc5c086ff02f200fc42488db02762ce414c8b12822b001c008805d070e3f8408784d31e0e156c30d861f095e00fc42382048173001c008805d070e02e421c881325ba172205cc007002201741c38fe10eda043c40e83810172187c08a811317a6213425784410b7206140a64115800e043c008805d070e1db405c86230d86186c89e881d02a22d247f083812f0e0bb437f9027022a234c5bf8b81116e188c4198145967202c60588cf4822b16e40a284d302f230b205cc007227a004402e83870eda20740a88b492f0e00ac7f0810f10663c1c2e2811508ca1a9ca37814516fe06dc45880b902ea2e0437f8179007e212446d8b3905062c4a0bac00702262f4c2038e290582228a05cc76d021e2ed405c803b02ea5c9c003835f115203ec01087eb24a5043e02e8011000e163c89e810f051204341c342898b1e1824783802b005a001c3b6846508da10e421b87332f0e17fc2fc8289011e549c37b80b30aba1c12087c0070b1e44f402e8011021e00c437182af06fe0e1e5ec8e4f2df50dfe003858f227a043c01886e3055e01747f0876d08d21404176930b09a61584bc3944f272251bc252803f016634340e685f0855f01647f0876d0a025622090c87517b210e4a2f410f800e00442c78609076202161358391072a21d45ec945f179610fc090405da00e1ef402e826b010a21d45ec810f0c12205c5ce85011e0e00c2102c6ff02f1043e02e8085071a2f641768875000e0044803815104e209ac3de91c3021e1bfc10286230d860abc9c8814102f23c7c01f42af800e021443a8011200e1ef402e826b02a22f6408782050c461b0c8e186ff071a09c415785c9102e1404283803123de00fa157c085173a2f62102d4f5173a17047e8852b102d043e30d946f173a1702042c0070022401c02e815104e209ac3de8fe113b635443b3881506fe0e4c04286a5021e17042e2845b267614b4b9a847b095a470c1c382050dfe2454ac542058abe05e401f410fa9ea186c3048b7f036e001c803805d02a22d244ed8fe1010a1a941bf87490f7a08140348c6b23862e040878b39016322c430d80a701622a6a087c61b0c122dfc0db8b491162043a102c61b0c122dfc0db80070022401c02e8151169222c44ed8fe1010a1a941bf8749013a02ec0ba89011766043e157866d12522b7416d8388810b00441bf8393000e401c4ed87490f7a3f8402e815104d6199c0a586a728de00c4087808500d21b8c1028901055f2e045bf81b7169200445d982ae8713160cb5485d6855f22c45ab8b3915ca0b6c157408580ba001c008900702a22d2413586a716fe22c41bf83930cce0e6c3de8fe101090e1e00384090822229a087c0070022401c02e8151169209ac3538b7f11620dfc1c9814b0062199c1cd87bd1fc200ec1c3808580d631ac0428ae5155e0b6c08743878f7a1bcc034437f80ba001c80389db0ece20543de8fe102a209c4135810d00b20264018803f0dc60e1ca3785310a5e171c30f837e870f001c80389db0ece1ef47f0805900ba09ac08680310dc609c404c803f102a054428e85c90c36187c296837f895a157c8e186fe82a309c413580232a0e528401f855523c23d3c1c6907e80bb))) (q (q (ReplayFast.packedGroup 6 0x10200cc10701be235c0908707018603b43f487f5121601540b9801115fa001c0a88099175600640d8818515b22a6c119895c830b015446b870703620104485805b1692065c5538aa30cd206120cbcd0316662e0c27b4019820e004457e8ac3157e065c54c8ab700322af20a8c211000e18ac6b44121820e001c0908bab0131048608380df018603b46c180ff0fd2377c48580070c26345c3fa87cd00222bf4171805b169205cc5b68099119a0e6c593857d15ca36640a840ed9216001c0908cc7036203b2090c35f1ec503b609088d70e0e08f4485805501da2dfc466839b2d6d061648581731a0608241028aa88243235c383823d121601540b9801115fa2b645e88d71153625743a48adf09ce08ca061c0df1216015402d8b4911ae041c0b9801115fa001c3b980c30fde311411e870701da2dfc61081210cce2c9c0d881ad15b22a6c5718a011c361d6c3ac8a0d1922285cac185ad032606120d8c055034506b67b88339002208f4a0b8055164e235c38380ed16fe3084333848300b62d240b98afd193e06b45518abf166e01dc4f58c97192a27fc0df81c5073e274431f84f5216506b602a823d11ae1c1c0768b7f164e242c681871681db004457e806703462c6c5508ad7035a381a06fc107170203b406f801115fa0f5c3f783ed000e030c1ae91511f962dfc03381a316362a844f98c5f0e4e2d2456b85b1162903b608380ed03622dfc083805c8363004457e8c99064245ac8aa40ed81da026451381f70142409c2648b810022381457e4041814213240b9801115fa2c6c550804112b903b6309801115fa001c04c80ed1baa464a083c107162606c459c859516da2e040088afd07ae0b8c00381b706a6333c3e68c670f5e552455781d315962d8c0fd8493136a26cc5248a931a565dec2408446836f074c30f8ae5170206ec0db41d386ba103a0ddc01121ba2bf20dbc0111b462bf20d8cb390c3e001c48588a30f9a31845f98ad32d66163c6c180ff16da2b2c5b1840b15c90256304858f06a62dac0498007199e0494287809483031ae435f81d31691041e0088afd000e041c0c08b0b00aa460c48a82ad18ce186c5c088a7153e505c56a83d70672001499b4181830201545ab41818c3e0604008872e8303001c2ef88a6820f06040b9801115fa041c9d68b8107ae237c5488a831626001c0a9847d16fe188c9d6870b00221fd4b178ec917160e6c70c4107836e06c4a7a861f003a004457e82e30e1617340b98b7f0376041c0f5805b16925acc2c1866d2d9e2a1c50789811d020dcc102c74b155507ae0088afd17022abc053829d084906ee0088afd18c229944858228836306dc0088afd05c606040b98abb153e029c1a081b11692160c9498e31141a28545c08a171372242c7d48bfd066646c41e883d503f62c3c9588b1129ce2dfc336863f105213ca0d8c01103622bf20dbc35d081e2c4a0d8c05b084a2e020d6c0051419006605388571c4201dc33d839d073e0064781417380222bf445f88b902e50616037906681cf403c07341519552154c54c412180220a2a087d2f31e5a125c13b8c5481d70c4472e40e7856219ac32140b9adc609dc8e240b18a16164428a8256811700f459c86091dc20d74565403d807a360c59c403d807a539c5bf403d83f62ce438b80bf068200f43ec808a807b18240fd801115fa02fc1a0808b002600f4b598ae300ae001426e89b101cd022e304801115fa0b8cb59805715aa1374002892e807b03fc0fd801115fa0b8cb128a4d126226e410f8333037a027407588591fe100ce19d82db273649240d9802383e62e92008c0331f922dfc0088b79017200f408781a300ba008c09082f91f36020c565925516da1f4c31e8b62804700cc0118fdf164e572424740238066048417c80b90022001c04586230c3e007c7e4835d021e2e0405885910046507c356880b27ae5284ae294a1248605448b0408b81162dfc076c00706ba326a045c011000e230445295ac8067001c8c18067122a00cc593835d232900ce076812105f200440ba861b0066132c4a84033a30600447f88055170200f405c8033239a05d4076891500222de45f980ff011500ce5a480b9006605e62c18b388067460c0088ff11692001c01e812102ea321c3e680ed122a01545c082db05f202e40088b7917e603fc565803319861b3c3a98b3682eb01748c1412182422b948c18067000e319c593413b941e3bfa090c1eb15ca3f1c09d81e3024104ee5bf805d06a6001c09d88a901722dfc0d18011021e2e0409d83532cf605d46558ff082eb004407f80b9007a2de400387fb012a022a09dc0112b5a2dfc033810f027605d45938591042505d60088b79017200f45bf81a31702019c07f8b270486022a09dc61f01bd022e565813b2f86022a08ac1ad1265043e05c803d0022242c1f3844c820f187c3f7846281733f245bf8115021e2c9c04186090172163c23685c71e0e1d8c0038dd9272102e62c7800727ae02e2075c6090b1e001c24a40b981722f64304858f002203acb9a85c5020e00ac0a58c30820f163c0759735020e18242e38bd9000e577c30480070496321c5cc410781d655e42c797350c1217142e38bd9007a00440038241012a399c1ff90ac81d702e45ec86090b1e00f40038d0d0bfe01a42ac800f2e5612ac5f98cab08e61fbc075954b020e) (ReplayFast.packedGroup 6 0x1592033c76308761e4a02ec00716f9015e5ec854c80ab042440c4053aa6655c2020c845124e297201ec5ab0b5a01d48f44019876e098c84740118c42118a003c0190966010402a803d00ce001c5c0890b2e4e4bdc11784ce800f015402e8b490082004401e84b500ae014c0038c6702e62bf41eb88df1526283c050808302e6014c0088afd07ae237c5498a0f00ba09145a4408380ae2ce2033c08300ce56b4625804081075814033c04100aa00f400380830fc62dfc84987bd00ce0ada02ec04100aa001c6338b570082015402d801909662e04008803d096a007c02b835315fa1c5c59c808b00ba5284053842506822b2c3f58d888117015c59c805b0e2e010402a803d000e2e04029817301fe022c46d8a93141e507c19587e32126307c5df408b807a1d7ca0f4067807a01547f8846d2181017602a8591008200f425a800718ce1d9c61380b125e500f601e8b6c80af00f45b6804100aa18241a98007199e163c25a91491b8e0baa029c05500820d4c00880070d72015c02986090b1e333ca8096b317021afc5a483bf01ad015e02a8041000e319c5ab4053800e010402a8c67034500f6003804100aa319c00c84b30f2e014c10a80570ff6017401e94f100ce06045ab4067802200f45ff80190966014c10a879700ae1fec02a808b01fe00f441f88411066020c5bf804100ce02545a4800718ce2d5c336801100ba53c41a9860916d6024c0928717212e05fc3898a3d02f6251c6e7827f006211d4985879302de0c5417292cd057e5b7a045c0190966014c10a879700ae1fec0418b7f00aa010403380951692001c6338b570cda00f43b9871700261f640b9801115fa236c5498a91152e279c5238a83137a285c5188a4122d2425c0bf8a3d011607e41ec950b0f464bbc433913a8117252c4a390b105863772033c05d167100f602e80190966014c3cb8055007a2e0202ec01900a61c5c02e83611692160c09b405d800e010402a8c670b9a068c00880670032001c020805518ce173402e408380aa010448883c509dd015e003804100aa319c1a98ccf034608f45c0801100ae019e549977880af006402b8007008201546338353199e01760d1813b0e2d015e003804100aa0d4c6678b3880a71c5c565805d10d221942bc80bf0f2e001c020805518ce020c5c0806700ae014c59c8b7f16ae022c5a4858b0b1205cc0208055169219b400c800706a6333c3e68e2f05f209744d9801115fa0f5c2b9817d174e09f406383368117001c020835300aa333c3e68b8106561e5c00c84b30022507c09e847b2ef231ac22784891525015e020805501062e040038c67003205cc0088afd09162d5c1eb80568107010402a835300b62d244858583199a2ce202ec79700aa0064259805d01162b2c020879700ba2e0459c806704ce00447b68afc80cf1ae45c080070082015463383530022068c66780d71d0901760088afd00ce2e041eb805c80cf001c020890b00ce1d2c5b18e011595019e00c848b000e010402a8c670b9a068c0b9801106190176003804100aa319c5ab801902e6357a02bc0a712f10156593806716fe014e3488041802201048c1805700ce015448a805319c25b5a020c05300222bf4041804116fe015c02e408380ae026402992f700ae006425980df0236020c1af81ee8107014c06f8057003212cc77080830c5d02860a28aa680af030c02b8053000e041c83a87eb25ee0c846438b8116fe02843b38ff0820f015c008968b1702242c14980112d162e0402a8b5700b62d240418b7f0cda2e82076c2190845030e02b8053003212cc0088afd0ba6030c5bf84d922aa037e48186248187015c2d2805300ae004457e80190966174c271915480af014c00c84b300222bf43f1812900ae242c06191e722a9030e02b890b170224445bf800700a61f8c0a98019096604a43af80a18346014c0088afd000e40bc5498a911366283c0028ad91536287480a4057800e014c3f1801909661d7c66f90ad05dd014e05080530022016c5c08b5700ae515c5bf8afd01862b92050c0a100a5030e7358a912ef1028620280a080af014c02d8b810e16028400886b90346035c8f3968a80a7014c59380df1702539c02b8b4901862dfc38580df17024eb400882bb15f9037e02b80c3169200640b9801115fa0f5ca7a8b7f15d62b6457081a71abd015e06180df17022d240088afd000e015c23e8b7f15d62b9202bc01101861c2c06f8b811692182400c84b315fa001c02b847b09ba115c298944d08f22294a7a8b7f15d650a206fc5cd003212cc0458b6c8187030c5ab817500aa2e0448a801115fa33341ae96828187177c0618ae500aa2e048c1805316920064259801115fa001c0028a0d01be160c36780ed1646411435140ed969201545c0805301be004457e9183000a28349ba801881bf004457e9183000a26c402a8b81000e2c6c822861b1546229c1eb833d06ba4b92061c053169200640088afd163e2b745a98b3129ea160c5bf81a3000a28346e0405380ce460c5ab80672306168c5a4857d0032014c5b686a115ca27fc64e8d59255a2ce46c18ffa80a72d240338b7f1222460c0088afd000e014c1188b6280a700642be817300222bf45b6871700a62b9200cc0191625010619091548033030c06f890b00aa041c00380ed0fea1fa409080190d2235b45bf80670346)) (q (ReplayFast.packedGroup 6 0x9dc157833684f70a2c26a8ee504f510be9598767200e205c1458287050657d401f94d700ad0c2e3b3884906150d261a488168167065431380b28853249c52a89470cfa0a44155882f20aa0ece73f938886930a0c01843299d6e170a005c32900150bde1ee83df2239065e24385da82e71b9c25381bb2dc6081c5cd414d807e53b40cb4147831e0bbc040c1111f6a053413b8081050e0cea059c01b1f4e0bdc22f9735093205ca005c61500360cfc05980fb007e002c0a387ba816702cc19fc61505ed0cf630a8fa68653006c3f9856d0c4e3e9c80d8f7685371f9c253829a86170a2c40b430380620444198427b887209dc118c28b03170ab419b408f9f16023c0c541ed87620ecc7c5411f94de320435f866d082d03a6141833680174e9400540dd920e063c178801b036e1fcc61081ed00622f7c6c6852f09d61394a55886d10e621d43b180e901ba36bc08f8068844f04f419f834515ca017c557416b857e4e62090c29304ce3a0a06bc2f90692048202ccdfd044e10bc7ca8c5700b2004433880d7044e10bc0b588d307361fcc2398795037a3e54338806b00ba0c2c572422798ae01640088f950596089c1188e8301ae01745c082f5111e29bc64081a329a908c602e827b0b1a315c02c82cb044e0174239888f065208c213dcc5700b20b2c0088a8484632e045378c8104f625f2113c2f118ae01641188179044d08c662b8b6c844f01741138ae505e20b6c5ba8a631949089e62b80590022035e542805c80231fcc62b801b0021016621487f308e644cc3338b8d10ea061453482270ec60164303875d1126126c7ca97350bfa1ae42238b7f089a035a07bc33f1f2a181c3ae8227030a1fcc5c687632e6a17f4449849b085211cc6d291330cce01ac17a897105e250dc65e901f06c63d3416982310f2a106c0de839b1a65035e7ca86070eba089c0c287f3171a1d8cb9a85fd1126126c2398da514d244cc333842905ea25c407b80d717020bc4a1b8cbd203e0d8c7a682d304621e5420d82db067a0c0a226c4290fe62e340c28a690c0e11cc6d282270eba1d8c4498b7f2266199c43a805909363e54b9a85fd0d72111c17a897115ca2abc5c0834b05e250dc65e901f06c63d3416982310f2a106c16d8303837a0e6c181444785ea5ac446d8a9115062dfc72d96cf07361106afa8392887b0cac198443b801a1da42528b9b089110e614a829900610d0608e80588443004c1a08220886b10fc67f44258fce1e2c4838de2882322145df440f83fe50aa205c1fb19ed10263af87e71f390fde17783f6880f025c1f643cb8b1e181c23991330ad23c1c1e58be5005e0d8a202c75f0fca3a9a200c53704e90ff635f825c87f7563c12343f98ec621e21fbc2b700610fce08e835f06e90fb684797cd0229082601c81151e31006629b88851a6a0bb41e7887905de0adc3b480310656082400c8375142204ec144c2b1051200fa08fc171023d0fae30588850c061144252843487b30cdcb8d833a877f359c77c959706610ede3b5970c873f2b2c3f08b12873b0af4961434d8ece211c1a643918cd2022a1c7c753106e31e21c6d4ab282d0e2e6729416870f160c41383fa87031f6c358437f8b1e1272028c86900a1090e2528242815f1b14057410f8c0e043a118c7f304610ae648682b880ab401c02a41939176064a1bbc8711fed0306a6080c086e71d8489b41f7910a07da0e9c6e703a506ee44281ba86c718dc35943618c6e1aba1afc6370f91047631b811c86bb18dc2d043578c6e14421a9c6370a19047e31b811e8677198c5a443378cba2d22198c65f16910cae7ee8b48864f5e7c5a443218c962d22188c50516910c3e34a8b48861b1a645a442ef8d3a2d22175c653169104460888b48822f045c5a442c18cb62d2215fc69716910aee27f8b48856f1a6c5a442b18dea2d22157c6e516910ab63708b48853b1b7c5a442998d262d2214ac68f16910a4e3468b48851714245a442898de22d22143c50b16910a0e2818b4884ef2f845a442678b222d2212bc8c105ea3e1a125c8c105ea231a03ac7d100e90136458804c80a3218c0284245867e13f2121c76d06ad005e1a180168483168c552423d8ce62eb211dc1a30e4108ce9e6805c821f0ddc087423184762352117c53f212908a62c98e5e844722f4698421f91622422066c619019908764429178832715f40c941e78fc2079a10dc88107d5086662b846284271f8463b41ed8fe607b2108c34f11d90826017943c840b1db42b041f98b1e0c9a0fbc7692a8507be176821c83d7243468e41d38b1e34820e2c8830ded06fe43a90f483771d9c7db41b78fe6593a0d8c34f096106b630c8ca0834f0f8c94d41978ece40da0c2c58f19b90606354911682fb1dac62e4175910a36a2090d02b024105ce233918882df19845a4415d8e965e3a0a9c6651691054645c88de828b1d9c32a4007800e0a1a09ec0070d1504ee0038e2a826f001c5b24129800e0e3a092c0070c9904860038acc8237001c1b14109800e245a083c0070c6503fe003863481ef001c57340d7800e2ac2063c007110d030e00387fc8163001c3fb40a5800e1ffa050c007171102660ea976e80a318fc322815d00a1025605287c081171f6c96440838f9e0b6cbc740758e96160c5cf848b00e900d6245803480eb286407b405b80b601744478a711506) (q (ReplayFast.packedGroup 6 0xc2c17541bb964e179c5388c91024a2b94557857d13d615d4bd3418182fe2e6c79e8207037657d20bfc8850ece111443c84a501710506513977916ae05fc7e7400382820afc0018a27269608ba0a6c14d2c250506001814109260604549892b18e6089e113888a830306045a58a27099612d446c977883030604267c4f910e2043a249c003144e0dfe227888f056b29bc640825b9b625de2117c44f111e29bc640820484531fb43b3822e80070ad40a0825b02d6289c227888f14de32045388365096622dc11484cb096a2b945ab8003167108a645b8a27089e223c5378c81076a181c2c78181092600ac1148bd906fe142c5ab437f98de39e48dc86b9265e0e4a12dc3b5047e113c4478a6f190222dc1da8a271b6213920a0ca2704b6113c4478a6f19020504102cb5715fa05fe1eb83c8828305fc04d825b099e22142c7844f111e29bc6408767076a5bec252837f27320afc2dc88b709ca081435c95f50c0646e40a044cf944e113c4478a6f1ab2320408384e31696133c15f84e0899f113c26584b511b25e7474d84ce89c3099c2e084e10b89146e0d1870889c7289c1da816b116e132c27184b484b705fc04d801f078a0d3c07a934b057e1a9c35586a905aa54f4ba381df03620b64438824f0b761ee41bf8aaf068a146a0bfc25b144e113c4478a79146229bc5dd8c8116c62dd45728aaf16262d5c45a8ce9104a09141e483d715fa4e6433382bf21b21afc5d1817f2136247a15ac37b0d4e4e6212dc34f078a289c5b18b1316ae38e45378c8107920f441eb8afd031a134467c8115056a096a294c3c52775149e5ba8b6d112a2b2a059c35b016513fe5728b6d05b6414210bcb390d9e2c9c27f948b0a72085c159854702be36ea28ec57d1f1d02a6054929c865b22140e986050b1e39e4196451b97022bf459c8aaf07ae39b2022cc91008a2fac81841b3923a06ca279c7b116d9055636081550e2506ce4af8ba3015a06ca26fcfa509be286224ac071060e1ddc32c43bb87763ed40ea85b4887f1af424a43678ec2220442381130d8e206415e92c3288a10fcb4e84f3233d057657e8b6d117e0b8c0ae431b8d7e15f445b8a7114de29e40ad8c91142e3204a0e8a31063616ac31f8e2521ae10ac1b340418a92010228ac74b0f9e223c5378c8114e24f04515978f0a2343bc5d1431b8cf6146a022c57d1922011217ed2f306ea0c6a170c5ed104a32443a68a2b217e286417091e90b5e0bf4adc4045942e16b402290b28a1f1c440ad85208a1b027409d429794e229bc6408bbb20ee000404e80bf0275052e46588cd02961d8440c8817052e30d4018450b916e18ea16fc8cd11960adc8eb4159839222ec2be874d1122056453882df05c228ec64888250f0247a42be86752c11142608b82af0661141e3678e9a8a0b2c9c5728c11155d140eb588c7489ff320c59c41738c1a1f34050813d093e1d9c0b98f4b182d09f657e827d05c6493427f41458f9a028424f814489ff52b450c44fd8a46149470844f78a6e2eba27ac88510ee17ba279d2f30ad2427a277c2af007d02ae36c80ab042d114633a8a6a889b14dc19b443d81861e2a1c0cb2716ea22d45b1874d024a5e3c5898d8f05fa0e021cec2770879014e3b0844d1102211c1ce8c05200e014a0fcc7e708a207e460c439d8ec2211c40c8113110202548cf87e7073901f63b0900728821ef4353876111a60e6c5ed84750b9201ac03e44eb80da027c065449797a63a7424b805689cf070c60944e591be236c271c3d11066195a001c2b311b235646408a17116e160c7bc816319f6252c4ef8003262e1e5c3cd95fb2392167a001c003086241c2270d16707b10ede44296e30bfa12941db957889bb163c4418605238d136eb918b8089b32e0494a8b3889a722141e743bf84ce0efc2e244cf953a3a0457844cd98e6132e96d88db0d7e2cc21dfc26707b20efc2e044c9813a39ca1abc43b094a0d5c2aa8e98898710ec1ab803b0aaa2882188cb0d16664ab45af418b8622062a25accc1252a2cc2258c543006102560898847012912b60588a0b049112ae7f08c6b0639129e00f80b1049d065e36b819682c7058c9b7449d916e1afc759449b88a2102423a86a72c2501f63c587930f9a06f42934043808601f224ac6c11745124e01886a72fd217120a6c02f11a61d9c1da814c87d7328c1f583c507922f1c54943eb8d5259121e4ccc104ce0afc2498ca3076a0f245a588df11ba1ae419b83310a520a0ca0685c10b925ac41f581a28927330411f446588ca0dba247c28b066d12263af87e5093e2efa243d2f329f2003a1a3c8750ede1db41a3448390ee53e43de447d83c627f4261447b862e21d443b92f30f260f64233969c80ab01545d94479875e0c2c95995f5007e045c6804463974e252ca1589610159117e14385fa84030f74420820109c1116e3b58eaa80b33a5c02c44578506494a19fc33b210e0baa19dc8750eda0cac1cb41718c2a006c266833e829b0c2c141946106760cdc0b8814c85d709aca2f95f505d62f5a229c67f0cf6271a228c75f1d21113e6bf805c889b09c43db44479e8e10343aa8920881b3d1c3d187a104021032179c61d03f2171420486cc83af075c10382f284f70b541d8826b181d02063b0819504f657d404083b1101d02060ca8439088e0a0ca6b80810061111ebc38ee5007e) (ReplayFast.packedGroup 6 0x113c28d8afd05c622e45ab800300c2034c29b8b27111e3a6c3658297049104a60a082bf0c160efa00fc00316c6007c5ba874d025201ec8e0967b162606f46c78b2682532d8c00f8b750e9a22d45138b57076a000c2278ae505b6008c59394af111e2ce45388a6f19023e0412480f51d4604f44ee8aca81eb2d8c4478a711922049458982e11456209441184590cfe3fd2011cae516ea289c5ab8b6301ea04f4011823e81eb2dd451380f5047d042e0328b3881eb0b6c5b1874d116a2d5c01180a1024a3a8c59c888f0b0648b2011c6bf05b61d3445a80bf111a3c245388a6f1076428450c8c81177615e42c1858b1f022ce40d9860b0386394200fcb630006007c03d835101ea0bb48e0812516262c9c6cb81bd08b201ac7a88d8e803f2d8c1b280031182113c57282db00c205ac185801f164e04f4b008acb004629c40e48b6d134a217c3a585a680c3113c4008a2716ae01840698b270cd20c6c4474061916e2b942278b5716721334447858314e229bc27f8c8117762ca467d8797048a36ea011c767045e4e6200fc3b5028d006629b8289022d000e5138003027a404c00c801f16c622345ba8acb155e2d5c57e8a6f0446149c17183d70a3632045dd857924920f2414b401f8032000c8098a2715962d5c57e82e307ae455474d851b2cae1afc5b685370ece221443c92f306ee0a1c25280a50876135c05c40198006404c09e8a27076a007c03082ed16c62dd45658aaf16ae37ac53b8a6f1492356476c8b6d00462c9c70981290031008e09e8acb16c6289c6f58a7714923b645b688b516ae29bc6408f811ab22eec17683c907a20f7426893ab2452042c1be8b391e124054703883b0ba216142c38022825315f43348d848217163c11a8fa080c3007c1b28003202604f4460811b2c0229c44d28b6316ea2b2c57281290392042a00fca27003e01840a68db100c50536001813d00c2222c53889a50299018600f8a271b6205aa00fc003027a007c4458a71134a0184031814d96c62b2c5938ae5041e2aba031c3b505da0b7c9cc82ef056e00c413594ff211e0ffc8b24061800604f4513801f111629bc6408801116e461c46f83d100c60184593406385da2ecca7f80970c1d007e1da8003027a03d4b008a6f190205ac45b84e48007289c001801f037609340a68efb14de3204bbc8b570d721afc0d18c7f2d6214dc9a5817d02760bbc15b80630361053612681bb003e289c001832116c62c9c5578b5703462bf41eb83450d7e1b240a688b9111e2db45388a6f0e9632045dd827c864309345578afd068a3a6a0a6c14d017a212c144424d83760d3c5138003164e0bb40c08d9700d6025c5d983d1061622dc2be8db111be2a4c5018383269506ee0dd8003144e113c4478a79146229bc5dd8c8114e226946488b2716ae093436586c9134a113c5b18b7515ca2abc3a682db116a01dc50c824525761442126c44f16c62dd45728aaf05b610cc45a807718224924724965311b60a3441d90e68483113c4478a79146229bc6408a71142e22dc0308b570d7e19a471281930a1d06ee0018a27089e223c5378d591c26289c00181bb282e007c1bf8b5704821ae43658b27017a2bf445c8249889e223c5378bbb19022d8c5728b6d048a145205ec53702fa1d9c44284a9017a46e4a19828702a509060dd844f0e1106ee4008003144e2c9c030830a822f123c1988117007d0186227888f16ae19a418d401f944e000c2f38a6f190201845ab801f069e0604bbc86b90d7e1b1459c853726960bbc15b81b100624c74ac7973505aa077c09d84a683030f141768d45080e365a00fca270006179c0308b5714de320422781bb003e5de436586c5167214dc0c081cbad6231fa0c0c5e7052e2bf200fca27000606ec03085e714e22b942278b5714f228c453b89e9192203fc00f8b270492072c126866705de0adc120803110c2060416a85030d720f44190887124563d74256424d95ca0cfc35c81808493179c5378d591c25072e51385e714e22b945ab8a79146229dc4f48c9101fe14dc0e582b703021ae409d96e3237210d40a941cb8a6e179c5388ae516ae29e45188a7713d232440c086b9066246e409d418196262d8c55783812ca6072a030ca270006179c5378d5900c2384a0a6c34f078a1d9c9a5845f05de4bccba3834880c30534030834f078a000c00f81810162234c17782b7036200c4ac78442830314dc3b3934b110a39dc43c844525e505360a68061078a289c00185e71bce29c4648818114de320486d88f3163d060657a8af715de42e4576414d80c20d3c1e28a270006179c5378c8101fe007c17683bb1b2e025c6258bb307a2100c0a68181096a11e20a6c0b11dce0932030ca270006179c5378d591c26289c00181bb0616053417782b70062328c16a97bb00c2289c00181bb029a0adc177803105aa007c18585e714de320407f97790d720c8443680b1089e179c5378bbb19022bf45d89091106607c46768248888b14dc143824308910c8629b85f90bfa4df48dc815280c314dc3b3888510f25abc030813b05120c84bc3414d944e000c0dd830b029a111214bc8b90b9a29bc6408e9b17620f5c35c8296888b179c5378c8101fe0cfc35c9778867f14dc19b833126fa5b920a6ca27000606ec29b814c86174e641da82ef056e00c413582d52f760cfa117c2b70062))))) (q (q (q (ReplayFast.packedGroup 6 0x52a044c00315ca01c406b804529ce241c178861715962db45938b750afa0e2c3d94071808a000c00d8c210cce289ca738ae505e2235c0388707071a2d5c5b68b39164e068c7108aaf00ca02245ba88bb0ea63bdc0cd84810ace420a044d4e7120e37c40a58bd3100e08e404440718006006c22780451842199ca738ae5120e0bc430b8b7516da2c9c16d88bb0ea615f44c190ff143232745578a710b5a0d6c448806b1376037419e40458006006c04d86250d72539c46b80df0e0e289c3af888125f230843338ae5120e0bc422780a9015a053c1c58acb16ea2ce45938045141a29c42ea889109021f345df87c706ba1942022c8bb1922269450b82c7214237fc0c9807120d60112056c88105e200fc8ac8f730ab20d74ae140a98006006c3af84248137241c423814a8037000c572801b01ae04f417880ad0136000c572801b01ae04f4a55941716c65d5c054409b80062b9400d80d7027a0bc404d80ada9ce2c9c5b18acb02b22dd204dc8810c4a4be448388470ece54341928eaf007d006e00182f1089e2b9416d801b01422d8c5b6874b01522dd445d809b26062c9a054c003120e0bc446b94e70c2e1c1ca55889115fa4b84538401b80062b9416d8b63089e0bc40c880df0c4a02a45ab837d16722dd42c188bb0e9a286477b838914e212040538891155e1f34092801b00ca361a054c8810c4a4be448388470ece5434b34409ba9ce000e0018b8080fb0d440c7808d01f5018e04e91b0803f1d9c05e87ed093e22141588f648007000c031801f144e01ec03e809b073e222c5378c81015202b4bbc86b903462bf4293853706a20f1413a821d110a13d430180d911a60c7c0f283f6815b0d449cc82b72db502a61a883c504b609b417691c12db60fb46cb8209005a0d0204dc063003e01ec1e2800327761b1c0f19593066a21d40a1806b11162c9c53888d30f2632440be407d80c6007c03d8351078a02fc0018a271002234c36e866700fa0e7c4458a6f190202a404d83f704f236b45ce883318fd02a61cf888b01520c6c59340a9916e29bc6408a7119222c7c561857d068616b4035831905da2bd4bce86cf027d01f636e83c511a61d849dd86c703c63cbc43b92f3214a41f4b4e846b173a494c1b08cbb0aba00967618152803f01f400f8063017e000c513844f01522d5c5728b2716ea0b6c45a888f14e229dc5378a79149232045dd8a311f02091407a93990cce0fdc87090d9129625840858acb025212cc01281a30d8a14dc056889b06024e6a012d0d90e221c4c29080251cfd04a6001806300fa02a45938a2716ae2b9416d8b75116a113c4478a7114ee29245378c811f02007c4d28a7914622eec12280bf01ea4e6433383f721b2042c565894b12c2251c13f90e116260e7c76c8b6d0252068c3628401015a2f649cd842703e606ca094cae505b642f43898dcf00f204c4119410b83c206dc2048d4b16da050ca5684da81eb3e0457e8c7f07ae35dc00040d388aa16ca054c44f003e018c05f8003144e026c57e8b570a3622e41eb85cd111e3a6c5388a6f0d9632045dd800118fd026e9cc83f7056e050203ec01f000601f4031816b089e31cc094407d857e026c4698ca308ea0a0c25f401f944e007c5ab8b2700fa2dd4334857d0d7e2b9445b844f111e3a6c16d8a7102b60b1c850804480fb289c5ab801f164e19a4400831b1b15007e572801f2d16289c0018b5701ae01f403180b90d7e22dc16d80a918ae11cc7cd8da5026d02a6513800316ae01f45ba8acb00c602e435f88b716260e7c70e8f9b1e12573c5388a6f107a20ec1ef90a11ab2252c0698b390152160c163892081a71d7c2c788852e1a359423686a906ad007e5138b570006026c227888f14de320400f850a8173182c0854063944e2d5c5578345029a2c9c4478a6f19023564709806316ea22d47c080b915ca03d40a3853715fa034c63f40f5878a320412d857d0cd20bb46c240b9944e2d5c1a2888f14de32045ba88b51f0229e45188bbb14e226946488b2700061dcc4f593c31fa6091429b80b91762034e14b96b081730a3445a88c108a643644a389c514a20eb4012883080c705345138aaf068a223c5378d591c262eec53889a519222c9c5ab8003100203d457283c501a6234c56586670636018c05c8afd1ac22db207ac07727863f4c1cd80f482fb199c3d2414d80061b74513800316ae2abc5728dc514de320410283b5047e2abc5728dc514de3564640834500fa2dd445a8e810a161afc59c94f10ebe221446d827527ae20cc5ec817508da1f9c47e84c280fb026c29a86dd0f9a2b94b45816b00fa20cc24e4147878a32dc0c082ed07fe051a05cc5370802221410e84d30171051e1c98097273256341fb40b9891203fc05c41418ec20bac14584d481eb234c0de86670f4a41f2069c52925e60f14ac981e301360dcc98e409b8ec237f424d809a8047252c85886da803f126c001ca27000602fc00f8b6316ae2bf445c83d7004601ec0928b131c7229c453795cf192232045dd86bf0d8a1b2c1028c7f164e000422c834315964d2c33382ef056e16cc03581b080c30b8c45c874b113a5e3c93e857f08c5008e00f8afd05c622e45138b570006113cb568ae50a3601845ba8023164e03d474d8ea30d960922011c061144e007c2278afd07ae2d5c00183eb00450186513801f16c6) (ReplayFast.packedGroup 6 0xd6038803481cf01c4073404780e2011a000c07100010eee038863082b701c40ad43b580e2105a1d6c0710ac50b1e03882c6827f01c409f428580e20a121d4c0711be50e4e038842c809f01c4027437180e20dc21c6c0712e910e2e0389210871301c492e438380e233f21c0c07127810dfe0388d5486fb01c466b437980e233421bbc07109190dce0388fa486c301c46ae435d80e233621abc0711c490d2e0388c88869301c460a4343800643f211dc00304750d06038936a867b01c4a6a43258006524a190c00326f10c6e038912a8623000cb87430b80e257fa180c07129910bde03890ba85eb01c4a5742ef80e233ea170c07124f90b7e038924c857f01c495342b780e245ca159c07120950ac60388d04855f01c487242a580e2436214bc07112a50a360388a1884ff01c476d426180e23c4a12dc0711a7109360388d1a849301c446d424580e22372120c0710c7d08fe03886448213000c084423980062aca11ac003165508be0018b708447000c5ad421d80062e1a107c003162d08260018b3c840b000c35b41e180e2190a0e6c07106f10726038880c8387000c5b3417980062b3a0b5c0031601051e0388f80825320b42cb41239e7a1ef430381230252073424b4129980a5ea469f402980522d8a041c29301be045c143828304e2020a06fc26705260cda06ecba7088e2364197402980a22db409b805100523fc4038880115ca0bc43e7888d14e22a0c6cf874b105a00145378bbb14ee2924415893f1286267409488692162070c0ff8f47065e06a41598260805301445b68003005201445728b7f00e22e04050888d14de320453b8a4914e22eec5418b57105a095c06e402980a200a45728b6d0f9e243406f816b11061ba464281471d2905ae0288b6d0f9e3a54014805105e205e4094c07109fd037e001802900a22b945b682db02d601c4001874b05e22cf42c18dfa8053014406f813715ca2e045b685a3014222345388821000a2bf45378bbb190229dc5248b750252099c1498029053a006419b827107c60a1c141808397b25be2014c0a10e161d2c59c8029021621a40414029905620b4014412980e20284541882d025106ee03886d507be237a0c9c0710f9e22345378c8114ee29240c983a51ce1064e038882d0f9e1d2c67e8a6107ae4aa20a5c07119d104a66cf80dc80531d2c0948029010501460288b62828b1d9c44092c32cfa07c480f8ed080a3064c09b81bb00a204945ab82f11fe220ac3ba8847028a052c59c405180e206ec09b819315ca0bc44468a7114de29e45418a17000a2eec6ac8a31105a367c57e8b570cda3fc441592b30226373c32084ed12da1ae480f864300a22ce40aa9113020906ee09b8193036f09447f8419b8526099c0cd41b3977632041eb8cbf02a1064e5c08b630366064c57280df036e04dc03881bb16ae3fc4416882b0452049444682db14e229bc085800519022eec6e78afd1f020914217894710661b2475941bb80e22d5c0d18b39111e3e8c5378a79125632046ac8a311db620b441588df1c4a373c59482f7128e151c80a41b7826e037c1498267111e29c400281b715f906ce0d98b62836f066c7f841b3800601c40c98ae50f2e06cc09e8b7f2d5a2b2c5ab888d039229c453b8a6f150626546408821105a20ac12b82a516ea373c52b85e3128e1b2446d8833085d06ce00180df03260a4c1338b7f2d5a20845ba819b885e4acca9c82af022d064e5b18b81111e01c409b8ae514e22a0c4168d9f14f228c45378bbb1902064c5ab866d0d7e20ac712891f19d243645d1419380e229c4541882d1b3e29bc5dd8c81000a037c4108afd16ea091467481930b1e074c3028071110a20ac959891f007e3adc5d185f90bfa1b4c25291872865064e3cb8181967205f60388d591902160c36792db19f635547128dba82e7151c6dd414b809a223a0a0c01314f225a45378c81123e24fc4bb8959029a01fa06fc05d164e037c5b1413580e215f426f40df82962c9c5b1844f026e0504572813505e2037a09acb57111e54242d48a7081bf04dc0a08ae51702037c09e81250fb604d47518ff10482007a0a0c141164d0566001815882d706bcad6415984a256b20a5cae5089e02840a5414f80e2145a0a0c14116c505360388cf08283113c0a04147800a2bf20a0c141028e2b920a5c0df026d051e001812501be2dfa0a0c44f16c62b9409a813701be05cc7f8413580e2223c53889a5192204dc41681350f1e2ce209bc00316fd037e4478a711922269441680df026b219c09a40df80e2037a09ac8650ea21d3c4cc849480f301c41d4868700f2447a098c3a90d0e01e464a412980e21f3c4458a77149229bc640939719fa20b44f4848b010616142c38d2b10d204a45308947097a4274085893506960052094c0710db2573c0af8f14805316142c38028821701c41d48cd9026a230a014c0291b9e27645e6845d09cd020e038808281eb1a1422a8d6a81bf22345388a83145620ac416936b1b9e42fc46740dd8e9633f46748a6081b301c44478a6f1ab232046aa84b6817b01c412240ad9dae223a054c0710f1d026e143843a81130a7427b407180060bd2022c0a72539005e5dd894e800701740018c4d002d006e1888b50802f000c48382f111ae2b9400d94e7008a01c406b80890e0e0e345658b6d16721ecc00b8b751066)) (q (ReplayFast.packedGroup 6 0x1c2c0058043164e2b944478a7100da0bc45c08a8306822abc5378bbb190229dc52489a500521dcc16d83ab029609ec04087d501ea00545e74081911e29c44d28fd314de32045dd814b07560b6c541834100ee29e44b48a771492020412d883f0a8a020c43285810afe1eac0ff89188107223c5388a83068201dc6488e370b5e0a3434282531f85005641f83831e8e21943aa80150d0a38da040c941129625ec49c818326a5010e005888f14de3564014800700862e04178890d09ba2ce42c1805901c5010e0058aaf111e29bc6ac8a7714922b9453880050052010c59c804515fa2db4003826705263a0c0a18b13210637dc5ba82312bea020c35c8efe8087002c5578ae5111e29c40028a7912d229bc5dd8c8114ee292450b89a500522db4003870b00b20b6c1d5814b02862c4c039827b086a435c1b9894112962e8c4b9897b123e060c33b84eb01ba041428c81e080172b944478a71000a2bf400380bf032a0d6c0058b8105e224341f382fb083e108c59383b105a61bb412a400b95ca223c538800515fa00a45b6800700862c9c03682db008e2dd493a962316da001c0148ae5111e29c40028afd00862c9c036804716ea29bc64083ab15060d0453b8a490016050c3e2404786b60202005c35b032a002a021c0bf15ca223c538800515fa29bc5dd8c8114ee27a44d28029042a2db4003870b00b2050c58983790756052c0218b39057e420c2e5404395ca052c1d5861d0b460d6c0ca80bf042a011c2c790d7011e07b401b8941101e262c4ad83d10085032636c83db02a1002e3f9800b02e1011e29b829d032a0a4c04785090e7e0cdc0d3854b007d001e0038136802b250c49f898b0191001e5ab8ae5002a001c54280290ee62db456582b7155e1f5c39a82db03f6595c182811914e229dc5378a791256042c1e8899513d229245dd8a3108760ccc59c80a3008e2e04178866d00da0d74593839b024e209c291851f16ea41940918b12824f4bbc4a18f550b39011e0fd8bbb0666027c0518c812cae1f5c1b083dd05ee251c1668d5322da011a00ac01516ad03260e789c31241005609382f10cda2b940038a8500521dcc5b68aaf05b6223c5388a7714de29e454189a500da27a45248bbb1ab228c412b821f2d9e2c9c74094f11672220c00a87d5051e2dd4977872d2712147c2918859098206f40648306851f3d541c78408824f2b945c08007051e2d5c542888f14de35645dd8c8116da2abc0d18b3907020b6c05381471c0e0d240938332851f2d5c5c08455000e2a144478a711506095c53c8a3114de32040148b6d07560e0416d83eb028e2dd45d1827b123e147c9e7853701d109ee1d3828f059103a6289868129ae147c13d871100621ae4088842c80cb01b459340118a6e03a2003c13716ae004457280bf00ca0bc433688d7000e00a43b98b6d15960adc39a87d705b604640fd965706ca29dc5378a79021629245dd8a31066602740af832f03460f84388851f25dd0cbe178866d017e17344418edd164e53c43058cc90bfa120435c901f0f521c4c38882a10a7a39fa032cb8116ae2b940038b6d15961cd43eb82db03f6595c53b8a6f14f2046408583df07ba29246408a3106c239fc0328ba2856f2db457e8acb0fae0c12119ca6f19020c940d183b4802304dc5ab801105e219b4572844f005202fc5b682db111e02b45388a6f14f22c9c5418bbb1ab228c405c8363043e092c0aa805916264ab459c94f101ee0a848d8901f099103de33692ff0d7a10fc73f8065a712247a00acb1301ee2c9a008c13715ca2d5c05f8b8108ba2e0405f8015018e113c4478a6f1902047c014801104ce2db40d18b391626019419e885b076a354422586671791005610a80bf08be0ecc593844f0052168c0a1888f14e22a0c12b8a79146229bc6408a7713d21dcc05f8b6d16260e0416d81470756252c4a38e7f1272275c00a82b72712447423083a70e1a110a021c2db089e00a43b98043065e08cc69b81ff074e073a15bc88f14de320449580bf076a0adc33383a72f82106222fc44f005202fc02c845d964e0ece227867d08860e9c4478a6f190229e451882a502b629c4541825700521dcc5b683eb07560ecc977445595ca04dc227880915f9114e54190551efe053a01ac7d50069111e3368b1e87c3224453c8a3114de2eec53b8a4914e22a0c3a9866d104e087c1b1804d123e2afc4e582db1eaa05541f08bf886430c845778a9d0afa38da1c3c6bb070d11163398e368887372c125406d992216a49374017911e005c5374033832e343c036803285870fdc1614441911e29bc6408bbb029602f41c4443b85b6102a16ec005152226c416e83d70b360b7c7c18388886b0a4c302829d067d0eee1b182c3017a052c92789470da609221abc66d14f228c45378c8112561afc124835702b60a946dd83bb04b910ce53e8a98885f223c5378d5919020dfc5388a83068226941d580a9180e12da216c153050e0a2c5ec844087d729c45378a831902095c1f54425861a00c21f5c829104e0fac6e7441783fe097a204c66d02aa2522203c30d061e00c2201c6d502a10ffe33683c487ef493c4a383dd04890fae0a38f97049234ec122407180e2137a1e4c0710a0509f6038827c840301c4100411f80e2047a1e2c0711a810d8e0388d9e8007000c1b143bf80e2573a03ac07100e9) (ReplayFast.packedGroup 6 0x3c5a02bc005012251a4186830f0361014618782890021011e33683fc80730be4002401587623e32002c00500b9002e14e8761000e00bc26a8287051657d400a40078a6e0a7421c801106050016003800b03220012005c137089e002a019c3db0805002e5c08ae50066002c02380768067002c02b80470072001c028800b000a315c4478a7114de2eec6ac968b03362ce45578acb16262dd416d80a7069600ca023cae5170201e401c800700a2002c3cb8b3900ae315c1cf888d14e229bc5418c811776011a03cc07915c9021612f837080f32e0400281950072001c028875f00165ab402b8c570c3a099c1498021140a14249eb932d0e56076c5ac8c33055a48e202bc2db1672588c4478b27026229c453780a9015626946408bbb180e0e2c25b403995ca2e0401c800b00ae01de447807394de01966ac8045967201145574057800e01443f382150ebe00143cb8b39155e223c4048a7114de2bf44d28a4f19022eec6ac82db014e052c7d580bd00e609ec9cd81f11ebe092436b894b006e2e8c4c6899d123e080c0d08a67034a2c9c159819b16e900e65728b810016001c3cb8b39111e29c45378a8319022eec01c8047877605f201cc00700a2223c5378c811776202457e80bd14e22a0c6488b39000a02cc0238b75105200e4593962300a70e3406c40398fce0a4c179400b889e001c442800515ca2e040298039155e002c59386050b1e021457e888f14e229bc5418c8117760eec0bf8b7480732e04029800700a2001405f80572d5a01943088195110a315c0e9858f011e07b401095f5065200ac1318039072a0d7c08e965d01e5015e0028611017e014c572800700a222141ad829b00ae01960568b2680af18440ca858f011e021419481a715f9014e57282db000e01443b988850b9a001438580890a6e0a7416e8b1315fa028c5578053164e1414447844100ee01e41cd83a714e229dc5378a7907a20f741ef8c91134a293c4f48c8112d23f4c0688925123e25ec5d18065029a093456580cb0fce015c04e88330c0609242408541018202da068c68501a50306419870b127e24944c4897b039e05340cf819d01a2072425c8b750b6654e43338508816f06f49f384ba80af1f9c44280c108b653040ba80572a65028e14e85370c220eda032c077041a3682029c29d05260cb48c64005826e001c05182f115ca02dc22780510ee6035c44780dd01462b9422780b7000e035c4478a71000a0144178806515ea2a9c0058053163d019622780b7000e028c57280d7111e29c4541805105e20194178866d2d9e014e2c7888105e226dc9eb805303f211b442c8a730985035e227805118ae223c5378bbb04761f9462b875f11020a9c24f88530f8e407c0f888fb0a1a4e6a05bc0a315ca0bc400380b7089e01443b980d7111e03765388a8306c629e45188b571626068c59c821f21360e1c97740d7800e02dc0518ae505e2113c4478a7115060d8c53c8a3114de2eec05f8b57162602b4336821f05b62c9c12581550c16163c07b82a114e902de0518ae505e2001c227805118ae223c0328a708147113c57280a3000e02dc5ab8b810f2e223c5378d591776320455781a316720b6c1c5814b07d640540b98248816f028c0038b81017e02dc5ab888f14e229e45188a6f1776320454180510466315c06b40b796ae028c4478b81017e047c538800700a200145378c81125608cc57e81a3167209841f580b904ce0a145ba866703ae27ea051c44f15ca223c06e80a3023629e45378c81016e0e7c5188bbb14e22a0c00380510ee604245c0879716ae5ab4565825705b60e2c0a583eb02320c045ba83d125de4acc9c4817b01d902de06e800700a21d7c0519155110a04245c08c570fca0a9c24f88330f8e3f3412482c507a21ae408d8489057a4ed40768f27016e04ec29b8399064102de0b380b681bb028c5c0888f017e001c0288a7114de29e45418c81177628c420280d7873e2d5c565825705b604640a3838b223a1a049c482a51cfd028e2278ae51702223c003805114e229e4518800515061dcc3cb8b5715fa0fac12b835705b62dd429b827b01d24bba042c2db000a0f5c1574007800e04da041c09f05ed0206143905280db0f9c8dd401587620bac79e839c801715f4222400796da2b9400580d70e6a2b2c5378bbb002a2abc003843b167100a62848231007d001e00a8aaf16da2b9400580d70e6a29bc5dd8c8114ee292453889a515961f5c0038b2700ee01b489f82f117020b6c0fd924907564e6c1b08ba3013e43bc17b40078b9a00545578b6d15ca002c06b873514de2eec6408a771492265456587d714e200a4003804305b607ec08c837327360274051809f197a2e0486b83ab05ee252c166886513be079cba240438b1e0a4c7418434802b2db4572800b01ae1cd415b8a71002a2ce40218b272c4601b4178842f1701010e59c8b6d15ca035c39a8a6f1ab229c40148acb000e010c62c858305b6595c14681630459010e17882670526281406393d6802b02fc5b68ae50016035c39a8a6f1776320453b8a4914e2269456587d700520adc00385cd0c220b6c0fd81192cae0de49cd83d1013a057c00a8b2700da0bc414e8b810c020eac1b0848112822e8c3d38963123e219488d8685194d0056308858f197a023c0f684db005609acb2f80848017113c10a8b6d000e))) (q (q (ReplayFast.packedGroup 6 0xb8c1eb8bb1071641dc00095cb164e252c04f88010afa01c46dd404f911a29bc2e68afd009e1c2c01e404f800a14dc013888d14de320457e80112ef21ae402780ad0ec202ac016802b078602dca30828725e64eec00e80b3011e10f205bc005001a077412392f32a32025c19840b3800a00b43b09181005614dca30828705164bcc043832710f230e403485eb0bee1dfcbfb40ab8156022407f8205067d02b65378c81039502ae00280ab08e215a405140ab800a14dc0188205061209e419884c509ae5b92027c00502120d4403d96a3009e00ac1e1808d031e564c884404f8112013a051c02f0ec20a0ca30408fad3a353423b400194de2eec6408a7107ae00045d84089800a00bc29b876105065e1ca308289001a15a46d68336809f001461b8031040a0794002847b063d009e002888d15fa00442c78027056a18147bd8f8b005e07941e08077000a2234537804f01860fbc2934077800a11cc1738184809f00142c7834f1e6a06ca023c039008d009e0088077004610d45b680110046168c4468a6f1776320453885cd15fa1dcc047804f0112009c5ab408f94de320403f83d72b9501fe23e8004804f00e44468a6f1902227453c896914ee27a44ca8a71150641547bf83811746251c4b78957130e266c4ea893d133e023c009917100fe07d4051802707461184387835c814700e40e882a2811f29bc5dd8a71137a31a453d82e307ae42440e6913b082d02266b08aba810b0aac1d5894680ef00141a8860b0771008e0028473030a022417340118022008c117816b043a070c104874b0f9e01be171888d14e229bc2e7828c80a70b8c053889114e229dc537828d14922eec6ac85870b0a2ff49f191b107aa07fc5d391d90f42405441b804080472d8c5c080110046023c011806f00221f3c4468a7114ee29bc6488a831492320441693970326014a011c06f0022008c57c8b35164602ac17183d7111e0bd4537874d19022eec1c58300804701bc008874b0f9e22345388a7714de324454189bd1492320441693970706008c385807700a72bc4b07805315dd008e3e7888d14de320453b8a49272e29c4541882d1922004457e8453004501be008806f010a023e57c850716690216037819315f901be002801104ce01bc14985f5010a2be459a801715550216037870b0e961f3c4468a7114ee29bc54189bd14923204416838315fa01de01e80c914c20e9403b824a80df001400880a3069e2bf44478a6f190201bc03cd5e7020501be008888f14de32045d88a71105a29dc5248267018e1f3c41a807908a62d5201bc687074a092a011cb31163e23bc0294011804600442e6822f02d608740e18037046a1d2c3e7870b05c622345388a6f051a15f401e40238b9a01bc385802316be2da457b888f14e229bc6408bbb016e00f61eb82e319022eec01e902e80472e04037870b002217340428af91646223c5388a6f1922023c416802305f5023e57c83d705c632045dd8103007b0e2c158803c810b01bc38580110b9a1d2c3e7888d14e229dc5378a4919022eec9cb838315fa064c04283d704f9013e02781ff2121021690082e305be0e22041c03924e613c4937406f807200444478a7114de29e46488a8319022eec518806f16be2da45a88af7187e2c84ade889d028e0e04171909120ee20d41258429295a020a037cb81111e29e45188a6f177632045388a83002201bc57c8b53164620b433e9055028e20ac15282e3011d01be4478a6f1776320453b8a4914e217343a587cf272e20b41c18afd015a114cbce82e3007b0b7c36d40238afa19cc93783a900de00f2008c023002208bc0b5821d02f20c44b1c40119702008ca5b888d14e229bc5dd8c81010a17340088afd006602dc5638103027e0b8c5d8909120ee1b4c1c58dbb03e6027c5d190a11239004600286050b1e1734149829d135e17047f880df0022459c143833103560ef4796965903b209a43b7912e80470214059822f043a070c3a587cf02d61c2c2e6888d14e229dc5378a4919022eec44e838305c640bc84882df051a07fc01140bd800a077c0ea946f096102ce0508b81111a29c45378bbb19022bf405985cd16da02de019819321ae30fc17183d7212200041b98598816702147f8800505260a7406f8011050e0bfa042c5cd006e0214051cafd170252dc05a8a7114de2eec6408a771492028c5af8d611589028e541882d01662d4c081882b20aa3dfc17180a2816720b42298d61158500de117816b043a070c11183110f9e1d2c1718201111a29c453789bd19022eec660824505624a847bf909120ee00dc4a080010b3226744b9839306e20a04609408595fa0214050888d14de32040598b6921b62d42059c88d14de32045c080ad83262d4c35f810281530e941ae4085800a021412c84cf01130c3c88b4085800a163c7f8808510da21c427c82832f0e0142042c005069e2e0403cc801111a29c45378bbb190226f403c8b5f16a222741c08f7f05c6424483b83d7174607fc89d896f1336021203cc005100222345378bbb1902168c416807907360e941a3887905b202245a9810310563dfc051c6c9011f0e2c5e74089911a20b45378bbb190229dc52482df029d01e64468a71150620b45378bbb190229dc52489bd06ba149403c905508a6250c0818a5b0d920b8c1c58843176101e63448077825a) (ReplayFast.packedGroup 6 0x1fb4ab68ff08043012c446401d87f6001200dc001003a006c4478a7119220084593857d0ce6071c7f84021800a007401080011fe21d7c3f2856b20b61e345f7847108ce07940ee803104ee021c193806901563ffc05d803b1df2054a055c8850911006e00d801d80021e5c40087670156007444780590002221424f8b8114de2eec64080011afa2bf203fc92b00a5007605580210002315c059801d027a22345378d5900fe0304022c045170103060028619110a127c73c858f18de37840d68eb70dd63dec066944d06a6212c811407f911a29bc0008b8100fe2bf444286070b1e06ca059c00500021fb40598619018221dc43892f31ef6033424c84651fb602f41e082d510260a7a060c0050c321fb41a7876709f2405c078869f08de15bc2a180bd0a66081c1c2845a81670004114807e81570084000888f14de1d9c05580178e162bf45c0803d002e2aba055c001111e29bc5dd8c8117022bf403f8885093e35f2051c8331eb1027e002827703aa3d6a03fc51b1701016610b8b8080a72e04013c04716ad008603d8004803705240004003956a2a9c6bb8aa2800304dc00d80030002009c0108143112229c45378d5905e22c9c5578b130afa038c59382f1035e019c5ba4021800a0004001801b0042009c17888d716da2bf45938aaf0ce615f417180591672014c3e687d71596078c1a78cb30e9255cc14b806b2041014e053889100a629bc5dd8d590bb1016600282f10afa1ba430681af1e5a2dd43a987b3052e2b2c4ff87151a2101260ca890d0dd218440b48e552d4e523a013c0050002000c04f819506a2008400d82f116da2bf45938b130afa34541718a7114de13cc6488d59035e0b3c9378b3910e201ac7458d11013a0122010c0a1003600041788b6316da2bf4593874b0afa224417180a28037006c0018001004e050c4468a7114de2eec0028021121a0bc457e80ab05c601fc0f1834f09e62d842c180931672220c37486050e7a3e42013c0050006006c00480590c32007405987cd004e0862059c0050002000c00d8059001222345378bbb01572db457e8aaf15960b8c0fd840b27c6396459c401b8002000c00d80aa8043001430e809106a2065415c80fb0c920082055c90d05e22d8c5b68afd16260b8c03a84dd1671006e050888d000a000c30c8009014229dc5248001121a235c5b18b6d15fa2abc3a580531672220c3748de11d3250dc24084fb11fd000e09b8b570156050c4468a7115060004178801b00061dcc059401b96ae000c055800105e2050c4468a71150631ec148801b14f228c45378bbb14ee29243b98b6d15fa2c4c557905505c60a3c5ba92ef00fe147c2918213159502ae00180010156223c5388b5715061dcc17880b38cda31ec1488afd20aa32445b68b270afa16ac1719275044902ae001800500020bc400d82cb079601c6447804b94de3564020c1a3167239bc557400380020bc4050888d14e22bf4025800316262d5c050888d14e22a0c00082f10cda3fc44008c7b052229e45188a6f177629dc52488d716c62db43a5815d05c6162c0aa840d1f06010497f404b95062bf40508a1719222db47f8880116ae19b482a8c7b164e0a442be926f1d42148c6e7893f13da08f409a82e9115e0dac215947a80070004050888d14e229e45188a6f1ab2006c5ab8a8305e22bf450b866d20aa31ec7f8839b0522000c59c858325261aec1e2804b26ee1c441b5851f00e224fa001c00505e2220c2c78607021e12ac43c8fe5068e0ef4075834f0b8e07a4237802b0005006e09b80bf00020bc404f8143004a001404f8143111a29c454180ab01860d4400d800105e22d5c002909318f60e6caa980da803702ac05f94b70182001400082f1013e0d44059801a8157001405580cb066a2d5c002800105e2050c4468a71150631ec1cd959300d6542459340cb800a02ac0a18355017e0004178801b0166030600080b785e2009676e8b268037050c4468a6f1ab2006c5898b6d0e9602dc0128b30816f29bc6ac92ad167102ce00280910c1651a4aaf80f90a623fc499d8bd32b0902ae02f800481470a5c537409f80120012033cc910afa0b1c41481b4806b00e44488a7115062bec57a8a9d15da2ae44138c7b00260eb4a5840258b0600d2000c001026d0046002858f0c0a3dec1f7802500ee030a000cb8115fa0004008888f14de32041eb84d8804b001423a802f0ec202ac16880cc8023027c57e80110182009403396b10102050c853408188e202ca033c295005a028a012c00515fa000404f8011018e0204060834f03c630dc033802505324eecb7390a51eb602dc97940c1911e29bc5dd8b6d1ac22b2a033cafd07ae0f22012c005002200c40f28c3715fa000404f80c701021d84184907d0f9a22345378c812ef21ae406080c32d3a11dc9dd925300ce00ec01240c1800a00c40f2907d0ec201ec23392f3187221e4ac782768103048404081432d62429a05bc28707b1028e3b080a30506494c01d82ad26e605ba059c64f000902ae0028cf30f26078c061409f8002146a047c00508ea11b43c495908103001414982670ec23f9411883a1095e0202000cafd0002223c5378c8117762ec4848879916d9013e0728aca80670e8c6e792ef07ae493c7e64027800a2e3453481848003173457e888d14e229bc6408bbb004e013c01997790da6)) (q (ReplayFast.packedGroup 6 0x9bc04c4021800a30dc01088772775008600281e3186e4eec8528f3525e600c410882432d823bbc1f8400d800a015c001870b042a000457e9287164e017c5898137001a02845b68b8100722e540108a6f190240bc1eb8a71150600dc5dd8a3b113a2d8c1c4874b10560584207815680af000c0009287006b155c002400d8142222c53b8a4914e22a0c6488a6f071a2e040508c8101922db40068b62804319cc2be808a803f0014118828b05320a5404381528007008401d801f000604941fa4003800a000403d801f1702089c5378c812ef22e040008fcf068a000a00fc001250e04dc00f80010672008401a85e700fe3fc402b82830ece29bc64080a3102d015e23f809b00e100d600288850b1e024430594692abe002407c853110ea4bcc27a8c37036212947b2818f1bd9007e0028021000201ec01a8efb00fe007c7f8402180020084943403d800a061c0408c36804300145c0805f028600f44458a6f19020c2c03c83d7004100f6002805f028600f419a888b170204dc03f80ad0a6e29bc64097790d72078c000833903721e4cb4e8057011232ec0a996592dcd015e0a1888b1702205c056403d800a173402f8143017e2e0457e8b5707ae222c1df8a5f14e229bc36486cb00ae32045dd8b2716da01845b14035868a08e2019c2ad09dd00860008fcf15e22bb41df83231e290036416814e8013001430584f9265214c4aaf4001826e00cc00680210012000401e8a71006a094400282f10d8e0e7c02c403d800a1d7c44687cd19660e7a01ac005001a008400480010d8e0e7c4468a71006a00f44008058807b0014004802100021b1c1cf888d00b629ba01ac0050012008400086c7073e22345378bbb190200cc385879717022bf4bbc8bb105c600f4130806f0dae3e0c4018dba806700140068001004200244478a7100660bc4363839f006a01660128b1316ea019c593403586ce0012019cb81001a223c5378c8114e22a0c0108773006a2d5c04e8afd06363dfc82a8032806b02ac447401796262b2c55780e11671003600680010322001401c8021001a016400080090d8e0e7c44880170e16168c3af8797006a02745c08afd16262dd45658aaf1052050433c80a8806b001402c803508da11d4979806328de4c244684063900229bc031918d0035018e0028475186e11b497980930b7a003c01881dd2caa0c5c20a8413233900d600285690f161e4c168827928de17242e0800f05ce0c4c18a85010069016600283510c3a0ee200bc0050002008400680090d8e0e7c178888d14de099c14985f5002d00d62639156801b001401c80bb001a002401080010d8e0e7c4468a79146229bc5dd8a77132a29c4541875f0ee603045ab866d18f60e6c148809d00c606640ee8569048e05dc2db85bd006a0e94171893f123e05544c481d100b21ae421f86bb2362132459c4063800a000400480210ebe1b1c05d80c1013a0e7c4468a71150600345ab8c7b052202cc4408a79146229bc5dd8a77132a26f43de808f0f2606f406585c7017200d4083806300d102764138b7480d30014979866d05c605541d28291123e016435e843f0c7246c4812809d055201a407e81cc80b30a444a189a10e26016482b91b1018a0a8c56540cb800a0004010875f0166023c3c981bd0f7a0024363839f111a29c4541800d017603045ab8c7b0522220453c8a3114de35645dd809105ce003c01a85130082018e33682e302aa0e9448f842706b2129427680cb0d7210fc031860281970b8c3368a1703c2016412080e706da21940fe81a88183044c423881901820af48cf92c281770014006800900420004363839f00fe2232059c005001a002401080010d8e0e7c446875f0f1a554c0ee807f0042000400287bd0ebe5b2a02cd2ff16250036002800900420004363839f111a29bc00282f11702099c6408059016600340ee856925e630ec5ab97790d8a2ce444281b315f902ce00282f11702099c3af808f0f2607945ab97790d8a2ce405984070b9102ce002800f05ce0aec1ac4059800a099c363875f0f1a1e2caa98cf303ca077423a92f3001e0c9c186957f00d2171402c8106814b0014133827905ce10942e44095807222345388c9106ba13c42d940598bd21042010cff10012008405280d100021d9c0598881012900860688009000202ec40087970042147402c82511626032c593808b81162d8a010c00501a20004004812501761d9c0598881108e094408988190042467c1b4967d04562fb490c817681a300240008767110a034405283c7016503460008009024a22345388c910176034405982510b7e2c9a068c0050002163c4428009024a1d9c4468a6f177602cc9ea84d307420b642528144819719cc22340c1800a163c442876709a620641d082bd03ed02ee17880b38012049444680ab94de200402dc0010f2e2bf45c08bbb1902016a043c097036101c600285370ece2214aba405b85c60f5c1c582df0601012e00283430f1a11c423381e503ba0c9c018403b8d8e001200fcea3003d006e0c08b808013001401d80010036315c3f2856b0012086c4478a7114de32446ac804b000a0bc428e875f11020d0c59c878d0896077402d8bbf118a12042d586ee809700142b587e50ebe220424f82a70f6a122201dc0050002006c00482f1007606dc038403b893e00ec1a68ff08077) (q (ReplayFast.packedGroup 6 0x1c00f82f0800b0004003800501623fc200dc76700a600b410397da802b002400040079fe200040038005164e00dc00440079fe200540008053000a001c40080050f2e222c00d8a6e802b00040048004800f1d9c442858f01160262002cff1000e0bc400f80050006222c5378d590002001c1788053009202041f380471e7a00543de809105ae07a402d800f0152047444181eb0081001e0038ff0803f00dc5934007800e000c0029013016a29bc6ac80451702001c0028003202602d453885cd14de320453b8995142e2abc5b681bb21ae0eac5b1892713c22e8c4168acb059a04a40fd86791e160884221849102561624218823e800f2e0400f80071672222c0108001008e01245378c810056199c01482771e7a3ed41e882c1048a20cc615401f800a001c000826700a6012406380af01524eac056400780662c9c4458a7114f228c45378c811922000440080530092011c00c866706fa00f400f8006807b000c5c08aaf16ae28f401a40338002014c024804700a200641868031003f005413595f5015a421a002c01f05e200dc0028b2680572c9c4458a71150632441c6800106ca0df427e8062803f3fc400080470006001401e8b270056014c4458037013e008401480330872007cafa8014807b00f47f8404787c609c4044403d800a2c9c01e80378afa19cc000836511160df47508a710522148c01b403d800200f44008005164e000c5c08aaf250e22345388a6f14f232446408a31000e011a01ec049007a0b5491e404796ae0c9451e8035088500167f8804705e22db45b1882b0e96021c59c888b14de01346ac8b5705e22ce42c180030002014c024802b00f2018400280cd01c5021e00080530b1e4f54441876d0ede024c039c0790121011e001808d1702011c039888a808f000c0008053250e223449580470056021c0308b570c0a02f2046cff10002099c02980490056023403d80790122028c187809b08ae3da408b8469200102c644080530ece211c2744067861e0c34033803f006102be029826710f102b63b7833a800b120c00240ab87da0012054c4ab0009015602a800481470d1c002409b890e001204cc62d000902563378004812731ac00240918c1e001201cc03904b9023e1328004811b03bc002408b879e0012044c4d10009021e0c68004810b07bc002408394d20012040ccc50009003e007800480ff3dec002407d99e6001203dc4f9000901e61bd800480eb37640024071a6360012037c039246101aeac6800480d330e40024067ac8e0012031c0392961018680b800480bf3cbc002405b8126001202ccbb30009015e18e800480a70bb40024049875e001201fc1e5000900f60ef8004805b0754002402b869e0012012c29d0899000e002800105da0ebc1a880032db609b44828319005a0dd401282f1198a0f9c08e84d1031218a2012c137000a0d4400082ed075e000c18c806b120a59ec012807b073e222c5388c9124de2c9a012c00506a2000417683af00060c6413683752db609dc0128195052a14240c595f51dd600fa012c00506a2000417683af00060c6413683752db60aec482802f062e0f4c235827708922e0408491092bb601ec0c49529073e222c01f841d14de128c70584a107a25392001c001005600940018136804b00141a883af05e233141f384d127560b9418f841b011a06241f94003800a00ac09e80012cf602fc0128b63000a00ac000807b2cf62c9c2f38a71162604f400186871fe20014415800115965bcc01e847916d900f622c8a3b03f61d2c50f8f0b05c212140e04003ade6000a015c137000a0004b3d805f017e00ac1788125004900de6488a83010500ae002805f024a0004b3d80bf004a3fc4002805f000259ec01b85e714de35646408a7713d21c2c0928b27042a02fc00480b1162600ac59c857b17020bbc1bf8b6d09160eac2e5402b800a0d441d782ed0c220a74003802b002a09ac0ef82d5079a0f941cb8f35049e03547a24037800a017c00085e712563fc401b8053001100de00280012cf6017c09285e714e23fc44008a79146229bc6408c9117022c9c5ab867d02b60df401ac0390cfa0a940008365010a2db2004c4790009000e1ae829100020d9441584590129000601b8001250e04dc002803500020ce40f181b9000600140f18d9c8007000c1788009017e009201ac00500be002400182f1006a05ac0e18235041e0b8c01e8049041201d40ac822e807b15f41c88222806b001402f80bf0012049405b8002801300140048335250e0002004c001250e001405f805f006a002409b8125111629e45188a6f1ab229c45418afd1626000c1788b571672068c336905518f6160c6bd8577212e0402004c00506d2024400180010672182ca34955f001214c49798c37036210dc0bb818f00fa071411b83e90835000e0018037ade60002010cb8116ae2ce459380af026d00362c785e080070004943800500ae0034001870b042a02fc02f803b026e2bf42f38a7114ee27a4541812516262d8c5938459105620b401b853a801b000494380bf0006015c006803d0e1608540108b8116da050c4458a7714de32046ac8afd13d222745898f592c462ce441f837f0bb900860008003001a00f419c80211702050cb588d7911150086002861103c606e40ca8021005e1e4c296853108d606fc39f82fd1d6e) (ReplayFast.packedGroup 5 0xba04dc001800b202600440008365111e29c46488a83001e001c000804900120004002800b073e001c006875f0f9a014c02580ab0f190046593800d0016001c0028c57073d0036005813d0009002e003803b1fe2000c0068b271df629c46488a8300020d94005800fa4de19cc939915b02660082006c005024a0004003801b0f7a014c03d807308de003c280836e80170054003c007000a000402f804e800f0284002c137000a0034005800700320bc2006c0050002017c00383e701120b94040804905e2003448681eb084204e41af811d0f7a003c035946f25a200c2006c00d00060014000805f000e404c04080fd05e222345388a1716720ffc5ab400d80060014000805f000e0f9c04482e5001a404c040804900a60d9404793d5110601b42c78765012a020c08685c900ae01ac44680310cce0454495851306ba34645ab82910d7209fc037400d87ce020402480530ec23cf404c805517a623940b291ea800f04dc003800500170004001805f2025001e003801917020014005800700062234537806500021d7c442858f00e9001e5c0800b000200140298401001a001c4468a6f190229c45418c9116ea2ce4593826106ee0e341614007801600040028053080200ec006888d14f225a45378d59190224ac62b826700221c2c0018b7516722b2c5898017155e029c13080068023000c08381a316ae005c9d88038801b0014005800d000622345378d59008a0052006c00100a6427c13a807104e6082c042896a801722345378c81000a000c000805300162e04ae5833d001a0f4435c80c71672012436286cf16ae01640888011003a09dc1fc832a80230a4c015400d801622345378c8114e22a0c002800106ca572c1e8805f0022007c0068b2724e6004c04e8062801b0014000800b111a29bc64095cb00be0f44008850b16ae014c2c78605001a01fc017803f00ee01a4061808300f9004600080030092017c044805905ca04440088043012e0074035832b087200c415d8024802304245f8400b9702000400280530016031c6a88011111a29bc6ac80030089004613b807100be05b2005c00b002200660148b2680230014000805f001622344958011004d002e011800500022004446804700160064333835d14f228c45378c8114e232445ab815b0069008e0008047164e000400c80050006008c028806726120292015c267015e4f5c3b1839c801b163c302807f001900a64468a711506324400083650ce615f49398edd22b629b4010c52300c5007e53b8a4900062ad455584331559004e2be8450800b001409b40078026065c06783f7025e25d40a64005800a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438848 : (runProg 6 (evenMask 217) (s2438848,get4 s2438848 0) p2438848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  intro h27 h32 h44 h54 h56 h58 h59 h64 h91 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u96 := (R (R (R Z4098 u32 32) u56 56) u120 120)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2700,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z916 27),Z3708,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1621 96),Z2221⟩,⟨⟨Z448,(R u121 Z3036 121),Z448,Z448⟩,⟨(R u6 Z1063 6),Z3873,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,Z2343⟩,⟨⟨Z596,(R Z3263 u125 125),Z596,Z596⟩,⟨Z1286,Z4088,Z1286,Z1286⟩,Z1884,Z2430⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3479,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,⟨Z1459,(R (R Z4164 u56 56) u120 120),Z1459,Z1459⟩,(R u57 Z2074 57),(R Z2565 u58 58)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u54 Z2758 54),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z976,Z3743,Z976,Z976⟩,(R u96 Z1637 96),Z2264⟩,⟨⟨Z478,Z3098,Z478,Z478⟩,⟨Z1110,Z4021,Z1110,Z1110⟩,Z1783,Z2367⟩,⟨⟨(R Z631 u69 69),Z3321,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u27 Z1325 27),Z4116,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u6 Z1923 6),Z2467⟩,⟨⟨(R u1 Z804 1),Z3550,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,Z2112,(R Z2615 u59 59)⟩⟩,⟨⟨⟨Z368,Z2824,Z368,Z368⟩,⟨Z995,Z3783,Z995,Z995⟩,(R u65 Z1681 65),Z2299⟩,⟨⟨Z528,Z3158,Z528,Z528⟩,⟨(R u71 Z1152 71),Z4039,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1825 u44 44),Z2386⟩,⟨⟨(R u70 Z670 70),Z3376,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1383 27),Z4132,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u7 Z1973 7),Z2484⟩,⟨⟨Z849,Z3595,Z849,Z849⟩,(R u96 Z1518 96),(R Z2164 u122 122),Z2641⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u57 Z2924 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1028 u5 5),Z3833,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1718 u2 2),(R Z2326 u125 125)⟩,⟨⟨Z562,(R (R Z3236 u59 59) u64 64),Z562,Z562⟩,⟨(R u57 Z1226 57),Z4057,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1846,Z2410⟩,⟨⟨(R u7 Z704 7),Z3425,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1421,Z4148,Z1421,Z1421⟩,Z2011,(R u121 Z2519 121)⟩,⟨⟨Z884,Z3651,Z884,Z884⟩,(R Z1558 u32 32),Z2198,Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u54 Z2707 54),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z3715,Z931,Z931⟩,(R u96 Z1625 96),Z2252⟩,⟨⟨Z454,Z3052,Z454,Z454⟩,⟨(R u6 Z1071 6),Z3878,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1752,Z2351⟩,⟨⟨Z609,Z3296,Z609,Z609⟩,⟨(R Z1294 u58 58),Z4104,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1892,Z2434⟩,⟨⟨(R u96 Z771 96),Z3491,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1466,(R u57 Z2081 57),Z2583⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u54 Z2762 54),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z980,Z3757,Z980,Z980⟩,(R u1 Z1644 1),Z2268⟩,⟨⟨(R u27 Z490 27),(R Z3102 u122 122),(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u7 Z1122 7),Z4025,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1794 u67 67),Z2372⟩,⟨⟨(R u6 Z638 6),Z3331,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1334 27),Z4120,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u70 Z1938 70),Z2471⟩,⟨⟨Z814,Z3568,Z814,Z814⟩,Z1500,Z2135,(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2844,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1000,Z3789,Z1000,Z1000⟩,Z1687,Z2303⟩,⟨⟨Z538,Z3200,Z538,Z538⟩,⟨Z1158,Z4043,Z1158,Z1158⟩,Z1830,Z2390⟩,⟨⟨(R u70 Z677 70),Z3384,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1390,(R (R Z4136 u56 56) u120 120),Z1390,Z1390⟩,(R u7 Z1978 7),Z2488⟩,⟨⟨Z860,Z3603,Z860,Z860⟩,(R u96 Z1523 96),(R Z2168 u122 122),Z2645⟩⟩,⟨⟨⟨Z417,(R u57 Z2928 57),Z417,Z417⟩,⟨Z1037,Z3840,Z1037,Z1037⟩,Z1724,Z2330⟩,⟨⟨Z566,Z3244,Z566,Z566⟩,⟨(R u57 Z1234 57),Z4061,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1850,Z2414⟩,⟨⟨(R u71 Z720 71),Z3437,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1432,Z4152,Z1432,Z1432⟩,(R (R Z2035 u8 8) u56 56),(R u121 Z2528 121)⟩,⟨⟨(R Z894 u66 66),Z3656,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u96 Z1569 96),Z2205,Z2681⟩⟩⟩,⟨⟨⟨⟨Z141,Z2739,Z141,Z141⟩,⟨(R (R Z949 u67 67) u91 91),Z3721,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u96 Z1629 96),Z2256⟩,⟨⟨Z463,(R (R (R Z3076 u44 44) u58 58) u59 59),Z463,Z463⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3882,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1768 u3 3),Z2358⟩,⟨⟨Z616,(R u96 Z3303 96),Z616,Z616⟩,⟨Z1303,Z4108,Z1303,Z1303⟩,(R Z1902 u69 69),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z778,Z3509,Z778,Z778⟩,(R Z1476 u125 125),(R u121 Z2096 121),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u54 Z2779 54) u56 56),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z985,Z3762,Z985,Z985⟩,(R u1 Z1653 1),Z2273⟩,⟨⟨Z504,(R u57 Z3111 57),Z504,Z504⟩,⟨(R u7 Z1129 7),Z4029,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1798 u67 67),Z2378⟩,⟨⟨(R u6 Z647 6),Z3339,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4124,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u70 Z1949 70),Z2475⟩,⟨⟨(R u65 Z828 65),Z3574,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1509 96),(R Z2142 u58 58),Z2625⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2849,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1004,Z3810,Z1004,Z1004⟩,Z1698,Z2309⟩,⟨⟨(R Z553 u44 44),(R (R Z3208 u118 118) u125 125),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u96 Z1191 96),Z4047,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1835,Z2395⟩,⟨⟨(R u7 Z688 7),Z3390,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u96 Z1413 96),Z4140,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u71 Z1994 71),(R u57 Z2497 57)⟩,⟨⟨(R Z870 u2 2),Z3620,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1534,Z2185,Z2650⟩⟩,⟨⟨⟨Z431,(R u121 Z2938 121),Z431,Z431⟩,⟨Z1045,Z3859,Z1045,Z1045⟩,Z1731,Z2334⟩,⟨⟨Z574,Z3254,Z574,Z574⟩,⟨(R u121 Z1252 121),Z4080,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1860,Z2419⟩,⟨⟨(R u71 Z727 71),Z3445,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1450,Z4156,Z1450,Z1450⟩,(R (R Z2060 u72 72) u120 120),Z2537⟩,⟨⟨Z898,Z3665,Z898,Z898⟩,(R Z1586 u91 91),Z2213,Z2688⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z2748 u118 118) u125 125),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z955,Z3735,Z955,Z955⟩,(R u96 Z1633 96),Z2260⟩,⟨⟨(R Z472 u66 66),Z3087,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1095 70),Z4015,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1775,Z2362⟩,⟨⟨Z625,Z3317,Z625,Z625⟩,⟨(R Z1318 u122 122),Z4112,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u54 (R u6 Z1915 6) 54),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z792,Z3517,Z792,Z792⟩,(R Z1480 u125 125),(R u121 Z2104 121),Z2601⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2819,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z990,Z3775,Z990,Z990⟩,(R u65 Z1673 65),Z2280⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R u57 Z3118 57),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u71 Z1144 71),Z4034,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1815,Z2382⟩,⟨⟨(R u70 Z661 70),Z3353,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1375,(R (R Z4128 u56 56) u120 120),Z1375,Z1375⟩,(R u7 Z1965 7),Z2479⟩,⟨⟨(R u65 Z837 65),Z3579,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1513,Z2154,Z2630⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z2855 u120 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1019,Z3823,Z1019,Z1019⟩,Z1707,Z2317⟩,⟨⟨Z557,Z3231,Z557,Z557⟩,⟨Z1216,Z4053,Z1216,Z1216⟩,Z1840,Z2401⟩,⟨⟨(R u7 Z697 7),Z3415,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1417,Z4144,Z1417,Z1417⟩,(R u71 Z2002 71),(R u57 Z2505 57)⟩,⟨⟨Z876,Z3641,Z876,Z876⟩,Z1549,(R (R Z2194 u44 44) u59 59),Z2657⟩⟩,⟨⟨⟨Z440,(R (R (R u121 Z2945 121) u122 122) u125 125),Z440,Z440⟩,⟨(R Z1054 u69 69),Z3863,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1742 u66 66),Z2339⟩,⟨⟨Z578,(R Z3258 u125 125),Z578,Z578⟩,⟨Z1269,Z4084,Z1269,Z1269⟩,Z1879,Z2424⟩,⟨⟨Z735,Z3471,Z735,Z735⟩,⟨Z1454,Z4160,Z1454,Z1454⟩,Z2064,(R u54 Z2547 54)⟩,⟨⟨Z905,Z3690,Z905,Z905⟩,(R u96 Z1617 96),Z2217,(R Z2695 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u54 Z2701 54),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z921 u3 3),Z3710,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u96 Z1622 96),Z2222⟩,⟨⟨Z450,(R u121 Z3037 121),Z450,Z450⟩,⟨(R u6 Z1065 6),Z3874,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1748,Z2345⟩,⟨⟨Z599,Z3291,Z599,Z599⟩,⟨(R Z1291 u58 58),Z4089,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1886,Z2431⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3486,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,⟨Z1460,Z4165,Z1460,Z1460⟩,(R u57 Z2076 57),Z2570⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u54 Z2759 54),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z977,Z3746,Z977,Z977⟩,(R u96 Z1638 96),Z2265⟩,⟨⟨(R u27 Z480 27),(R Z3099 u122 122),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1116 7),Z4022,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,Z2368⟩,⟨⟨(R Z632 u69 69),Z3323,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u27 Z1328 27),Z4117,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u54 (R u6 Z1924 6) 54),Z2468⟩,⟨⟨(R u1 Z806 1),Z3563,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,Z2117,(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z2829 u56 56),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z996,Z3784,Z996,Z996⟩,(R u65 Z1682 65),Z2300⟩,⟨⟨Z529,(R u54 Z3166 54),Z529,Z529⟩,⟨(R u71 Z1153 71),Z4040,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1827,Z2387⟩,⟨⟨(R u70 Z673 70),Z3378,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1384 27),Z4133,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u7 Z1974 7),Z2485⟩,⟨⟨Z854,Z3596,Z854,Z854⟩,(R u96 Z1519 96),Z2165,Z2642⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u57 Z2925 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1032,Z3835,Z1032,Z1032⟩,Z1720,(R Z2327 u125 125)⟩,⟨⟨Z563,(R Z3237 u59 59),Z563,Z563⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4058,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1847,Z2411⟩,⟨⟨(R u7 Z706 7),Z3427,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1425 u91 91),(R (R Z4149 u56 56) u120 120),(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2016,(R u121 Z2522 121)⟩,⟨⟨Z886,Z3652,Z886,Z886⟩,(R u96 Z1562 96),Z2201,Z2675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z3716,Z937,Z937⟩,(R u96 Z1626 96),Z2253⟩,⟨⟨Z457,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z457,Z457⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3879,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1754,Z2353⟩,⟨⟨Z610,(R u96 Z3297 96),Z610,Z610⟩,⟨(R Z1295 u58 58),Z4105,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1895,Z2435⟩,⟨⟨Z772,Z3495,Z772,Z772⟩,Z1468,(R u57 Z2083 57),(R (R Z2588 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u54 Z2770 54),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z3758,Z981,Z981⟩,(R u1 Z1647 1),Z2269⟩,⟨⟨(R u27 Z493 27),(R Z3104 u122 122),(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u7 Z1124 7),Z4026,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1795 u67 67),Z2374⟩,⟨⟨(R u6 Z641 6),Z3333,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1336 27),Z4121,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u70 Z1940 70),Z2472⟩,⟨⟨(R u65 Z821 65),Z3569,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1502 u32 32),(R (R Z2138 u44 44) u58 58),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2845,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1001,Z3791,Z1001,Z1001⟩,Z1693,Z2304⟩,⟨⟨(R Z550 u44 44),(R (R (R Z3205 u118 118) u122 122) u125 125),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1163,(R (R Z4044 u56 56) u120 120),Z1163,Z1163⟩,Z1831,Z2392⟩,⟨⟨(R u70 Z679 70),Z3385,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1391,Z4137,Z1391,Z1391⟩,(R u71 Z1988 71),(R u57 Z2490 57)⟩,⟨⟨Z863,Z3608,Z863,Z863⟩,Z1525,(R Z2169 u122 122),Z2646⟩⟩,⟨⟨⟨Z421,(R (R (R u57 Z2929 57) u58 58) u59 59),Z421,Z421⟩,⟨Z1039,Z3841,Z1039,Z1039⟩,Z1725,Z2331⟩,⟨⟨Z567,Z3245,Z567,Z567⟩,⟨(R u57 Z1235 57),Z4062,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1851,Z2415⟩,⟨⟨(R u71 Z721 71),Z3439,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1434,Z4153,Z1434,Z1434⟩,Z2038,(R u121 Z2529 121)⟩,⟨⟨(R Z895 u66 66),Z3658,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u96 Z1570 96),Z2206,Z2682⟩⟩⟩,⟨⟨⟨⟨Z161,Z2742,Z161,Z161⟩,⟨(R (R Z950 u67 67) u91 91),Z3722,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u96 Z1630 96),Z2257⟩,⟨⟨Z466,(R (R (R Z3077 u44 44) u59 59) u64 64),Z466,Z466⟩,⟨(R u70 Z1086 70),Z3883,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1769 u3 3),Z2359⟩,⟨⟨Z618,(R u96 Z3306 96),Z618,Z618⟩,⟨Z1309,(R (R Z4109 u56 56) u120 120),Z1309,Z1309⟩,Z1905,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u96 Z781 96),Z3510,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1477 u125 125),(R u121 Z2098 121),(R (R Z2592 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2806,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z3763,Z986,Z986⟩,(R u1 Z1656 1),Z2274⟩,⟨⟨Z507,(R u57 Z3112 57),Z507,Z507⟩,⟨(R u7 Z1130 7),Z4030,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,Z2379⟩,⟨⟨(R u6 Z650 6),Z3341,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4125,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R Z1952 u118 118),Z2476⟩,⟨⟨(R u65 Z830 65),Z3575,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1510 96),(R (R Z2143 u44 44) u58 58),Z2626⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2850,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1011,Z3816,Z1011,Z1011⟩,Z1701,Z2311⟩,⟨⟨Z554,(R (R (R Z3209 u118 118) u122 122) u125 125),Z554,Z554⟩,⟨(R u96 Z1194 96),Z4049,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1836,Z2396⟩,⟨⟨(R u7 Z691 7),Z3408,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u96 Z1414 96),Z4141,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u71 Z1997 71),(R u57 Z2499 57)⟩,⟨⟨Z872,Z3632,Z872,Z872⟩,(R u27 Z1545 27),Z2188,Z2651⟩⟩,⟨⟨⟨Z433,(R u121 Z2942 121),Z433,Z433⟩,⟨Z1048,Z3860,Z1048,Z1048⟩,Z1733,Z2335⟩,⟨⟨Z575,Z3255,Z575,Z575⟩,⟨(R u121 Z1260 121),Z4081,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1866,Z2420⟩,⟨⟨(R u71 Z729 71),Z3446,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1451,Z4157,Z1451,Z1451⟩,(R (R Z2061 u72 72) u120 120),Z2541⟩,⟨⟨(R u27 Z900 27),Z3666,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1614 96),Z2214,Z2689⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z2750 u118 118) u125 125),Z187,Z187⟩,⟨Z972,Z3737,Z972,Z972⟩,(R u96 Z1634 96),Z2261⟩,⟨⟨(R Z473 u66 66),Z3088,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1097 70),Z4016,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1777,Z2363⟩,⟨⟨(R Z627 u69 69),Z3318,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1319 u122 122),Z4113,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1918 6),Z2463⟩,⟨⟨(R u1 Z795 1),Z3519,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,(R u121 Z2106 121),Z2606⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2820,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z991,Z3776,Z991,Z991⟩,(R u65 Z1675 65),Z2283⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R u57 Z3122 57),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u71 Z1146 71),Z4036,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1820 u44 44),Z2383⟩,⟨⟨(R u70 Z664 70),Z3372,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1377 27),Z4129,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u7 Z1967 7),Z2480⟩,⟨⟨Z840,Z3589,Z840,Z840⟩,Z1514,Z2156,Z2638⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z2856 u120 120),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1022,Z3824,Z1022,Z1022⟩,Z1710,Z2320⟩,⟨⟨Z558,(R (R Z3232 u59 59) u64 64),Z558,Z558⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4054,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1841,Z2404⟩,⟨⟨(R u7 Z700 7),Z3417,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u96 Z1418 96),Z4145,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u71 Z2003 71),(R u57 Z2506 57)⟩,⟨⟨Z878,Z3642,Z878,Z878⟩,Z1550,(R (R Z2195 u44 44) u59 59),Z2661⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u121 Z3026 121),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R Z1055 u69 69),Z3864,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1743 u66 66),Z2340⟩,⟨⟨Z579,(R Z3259 u125 125),Z579,Z579⟩,⟨Z1275,Z4085,Z1275,Z1275⟩,Z1880,Z2425⟩,⟨⟨Z739,Z3472,Z739,Z739⟩,⟨Z1455,Z4161,Z1455,Z1455⟩,(R u57 Z2067 57),(R u54 Z2548 54)⟩,⟨⟨(R u27 Z907 27),Z3696,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1618 96),Z2218,(R Z2696 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u54 Z2704 54),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z3712,Z925,Z925⟩,(R u96 Z1623 96),Z2250⟩,⟨⟨Z451,(R u121 Z3039 121),Z451,Z451⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3875,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1749,Z2346⟩,⟨⟨(R Z601 u5 5),Z3293,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1292 u58 58),Z4102,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1889,Z2432⟩,⟨⟨(R u96 Z768 96),Z3488,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1462,Z4166,Z1462,Z1462⟩,(R u57 Z2078 57),Z2571⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u54 Z2760 54),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3749,Z978,Z978⟩,(R u96 Z1639 96),Z2266⟩,⟨⟨Z481,(R Z3100 u122 122),Z481,Z481⟩,⟨(R u7 Z1118 7),Z4023,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1786,Z2369⟩,⟨⟨Z633,Z3327,Z633,Z633⟩,⟨(R u27 Z1330 27),Z4118,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u54 (R u6 Z1925 6) 54),Z2469⟩,⟨⟨(R u1 Z808 1),Z3564,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,Z2124,Z2617⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z2830 u56 56),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z998,Z3786,Z998,Z998⟩,(R u65 Z1684 65),Z2301⟩,⟨⟨Z532,(R u54 Z3178 54),Z532,Z532⟩,⟨(R u71 Z1155 71),Z4041,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1828,Z2388⟩,⟨⟨(R u70 Z674 70),Z3380,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1385 27),Z4134,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u7 Z1976 7),Z2486⟩,⟨⟨Z856,Z3598,Z856,Z856⟩,(R u96 Z1520 96),(R Z2166 u122 122),Z2643⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u57 Z2926 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1034,Z3837,Z1034,Z1034⟩,Z1721,(R Z2328 u125 125)⟩,⟨⟨Z564,Z3242,Z564,Z564⟩,⟨(R u57 (R u27 Z1231 27) 57),(R (R Z4059 u56 56) u120 120),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1848,Z2412⟩,⟨⟨(R u71 Z714 71),Z3432,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1428,Z4150,Z1428,Z1428⟩,Z2022,(R u121 Z2523 121)⟩,⟨⟨Z889,Z3653,Z889,Z889⟩,(R u96 Z1563 96),Z2202,Z2676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2726,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z945 u67 67) u91 91),Z3718,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R u96 Z1627 96),Z2254⟩,⟨⟨Z459,(R (R (R Z3074 u58 58) u59 59) u64 64),Z459,Z459⟩,⟨(R u6 Z1074 6),Z3880,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1760,Z2356⟩,⟨⟨Z612,(R u96 Z3300 96),Z612,Z612⟩,⟨Z1297,Z4106,Z1297,Z1297⟩,(R Z1900 u69 69),Z2437⟩,⟨⟨(R u96 Z775 96),Z3501,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1471,Z2086,(R (R Z2589 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u54 Z2771 54),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z983,Z3759,Z983,Z983⟩,(R u1 Z1649 1),Z2270⟩,⟨⟨(R Z496 u3 3),(R u57 Z3106 57),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1126 7),Z4027,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1796 u67 67),Z2376⟩,⟨⟨(R u6 Z642 6),Z3335,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1339 27),Z4122,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u70 Z1944 70),Z2473⟩,⟨⟨(R u65 Z824 65),Z3570,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1505 u32 32),(R (R Z2140 u44 44) u58 58),Z2621⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2846,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1002,Z3792,Z1002,Z1002⟩,Z1695,Z2306⟩,⟨⟨(R Z551 u44 44),(R (R (R Z3206 u118 118) u122 122) u125 125),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R (R Z1187 u8 8) u32 32) u56 56),Z4045,(R (R (R Z1187 u8 8) u32 32) u56 56),(R (R (R Z1187 u8 8) u32 32) u56 56)⟩,Z1832,Z2393⟩,⟨⟨Z682,Z3386,Z682,Z682⟩,⟨Z1395,Z4138,Z1395,Z1395⟩,(R u71 Z1991 71),(R u57 Z2493 57)⟩,⟨⟨(R Z866 u2 2),Z3611,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1526,Z2170,Z2647⟩⟩,⟨⟨⟨Z424,(R u121 Z2936 121),Z424,Z424⟩,⟨Z1041,Z3854,Z1041,Z1041⟩,Z1727,Z2332⟩,⟨⟨Z568,Z3246,Z568,Z568⟩,⟨(R u121 Z1249 121),Z4078,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1852,Z2416⟩,⟨⟨(R u71 Z723 71),Z3441,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1436,(R (R Z4154 u56 56) u120 120),Z1436,Z1436⟩,Z2042,(R u121 Z2531 121)⟩,⟨⟨(R Z896 u66 66),Z3661,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1575,Z2207,Z2683⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2745,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z951,Z3724,Z951,Z951⟩,(R u96 Z1631 96),Z2258⟩,⟨⟨(R Z468 u66 66),Z3083,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1089 70),Z3884,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1773,Z2360⟩,⟨⟨Z619,(R u96 Z3309 96),Z619,Z619⟩,⟨Z1312,Z4110,Z1312,Z1312⟩,(R u6 Z1909 6),(R Z2459 u64 64)⟩,⟨⟨(R u96 Z784 96),Z3512,(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1478 u125 125),(R u121 Z2100 121),(R (R Z2593 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2817,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,Z3771,Z987,Z987⟩,(R u1 Z1659 1),Z2275⟩,⟨⟨Z513,(R u57 Z3116 57),Z513,Z513⟩,⟨(R u71 Z1139 71),Z4031,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1800,Z2380⟩,⟨⟨(R u6 Z651 6),Z3351,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4126,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z1958,Z2477⟩,⟨⟨(R u65 Z832 65),Z3577,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1511 96),Z2150,Z2627⟩⟩,⟨⟨⟨Z391,(R Z2853 u120 120),Z391,Z391⟩,⟨Z1013,Z3817,Z1013,Z1013⟩,Z1704,Z2313⟩,⟨⟨Z555,(R (R Z3210 u118 118) u122 122),Z555,Z555⟩,⟨(R u96 Z1200 96),Z4051,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1837,Z2398⟩,⟨⟨(R u7 Z694 7),Z3412,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1415,Z4142,Z1415,Z1415⟩,(R u71 Z1999 71),(R u57 Z2502 57)⟩,⟨⟨Z873,Z3633,Z873,Z873⟩,(R u27 Z1546 27),(R (R Z2191 u44 44) u59 59),Z2655⟩⟩,⟨⟨⟨Z434,(R u121 Z2943 121),Z434,Z434⟩,⟨(R Z1051 u69 69),Z3861,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1736,Z2336⟩,⟨⟨Z576,Z3256,Z576,Z576⟩,⟨(R u121 Z1261 121),Z4082,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1869,Z2421⟩,⟨⟨(R u71 Z730 71),Z3469,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1452,(R (R Z4158 u56 56) u120 120),Z1452,Z1452⟩,(R (R Z2062 u72 72) u120 120),(R u54 Z2542 54)⟩,⟨⟨Z902,Z3670,Z902,Z902⟩,(R u96 Z1615 96),Z2215,Z2693⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z2751 u118 118) u125 125),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z973,Z3739,Z973,Z973⟩,(R u96 Z1635 96),Z2262⟩,⟨⟨Z474,Z3095,Z474,Z474⟩,⟨(R u70 Z1100 70),Z4018,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1778,Z2365⟩,⟨⟨(R Z628 u69 69),Z3319,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1320 u122 122),Z4114,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1920 6),Z2464⟩,⟨⟨(R u1 Z798 1),Z3524,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,(R u121 Z2107 121),Z2607⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2821,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z992,Z3778,Z992,Z992⟩,(R u65 Z1676 65),Z2289⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u57 Z3123 57),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u71 Z1148 71),Z4037,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1823 u44 44),Z2384⟩,⟨⟨(R u70 Z667 70),Z3373,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1378 27),Z4130,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1968 7),Z2482⟩,⟨⟨Z845,Z3591,Z845,Z845⟩,Z1516,Z2158,Z2639⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z2857 u120 120),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1025 u5 5),Z3825,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1715 u2 2),(R Z2323 u125 125)⟩,⟨⟨Z560,(R (R Z3233 u59 59) u64 64),Z560,Z560⟩,⟨(R u57 Z1223 57),Z4055,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1842,Z2406⟩,⟨⟨(R u7 Z701 7),Z3420,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u96 Z1419 96),Z4146,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u71 Z2004 71),Z2511⟩,⟨⟨Z880,Z3644,Z880,Z880⟩,(R u27 Z1552 27),(R Z2196 u59 59),Z2662⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u121 Z3027 121),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R Z1056 u69 69),Z3866,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1744 u66 66),Z2341⟩,⟨⟨Z580,(R Z3260 u125 125),Z580,Z580⟩,⟨Z1277,(R (R Z4086 u56 56) u120 120),Z1277,Z1277⟩,Z1881,Z2427⟩,⟨⟨Z746,Z3473,Z746,Z746⟩,⟨Z1456,(R (R Z4162 u56 56) u120 120),Z1456,Z1456⟩,(R u57 Z2070 57),Z2551⟩,⟨⟨(R u27 Z909 27),Z3701,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u96 Z1619 96),Z2219,(R Z2698 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u54 Z2706 54),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z928,Z3713,Z928,Z928⟩,(R u96 Z1624 96),Z2251⟩,⟨⟨Z453,(R Z3050 u91 91),Z453,Z453⟩,⟨(R u6 Z1069 6),Z3876,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1751,Z2348⟩,⟨⟨(R Z602 u5 5),(R u96 Z3294 96),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1293 u58 58),Z4103,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1890,Z2433⟩,⟨⟨Z769,Z3489,Z769,Z769⟩,⟨Z1465,Z4167,Z1465,Z1465⟩,(R u57 Z2080 57),Z2577⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u54 Z2761 54),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z3756,Z979,Z979⟩,Z1640,Z2267⟩,⟨⟨(R u27 Z484 27),(R Z3101 u122 122),(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1120 7),Z4024,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1789,Z2371⟩,⟨⟨(R u6 Z635 6),Z3328,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1333 27),(R (R Z4119 u56 56) u120 120),(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u70 Z1935 70),Z2470⟩,⟨⟨(R u1 Z811 1),Z3566,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,Z2126,(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2843,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z999,Z3787,Z999,Z999⟩,(R u65 Z1685 65),Z2302⟩,⟨⟨Z533,(R (R Z3181 u58 58) u64 64),Z533,Z533⟩,⟨(R u71 Z1156 71),Z4042,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1829,Z2389⟩,⟨⟨(R u70 Z676 70),Z3382,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1389,Z4135,Z1389,Z1389⟩,(R u7 Z1977 7),Z2487⟩,⟨⟨Z858,Z3602,Z858,Z858⟩,(R u96 Z1522 96),(R Z2167 u122 122),Z2644⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u57 Z2927 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1035,Z3839,Z1035,Z1035⟩,Z1722,Z2329⟩,⟨⟨Z565,Z3243,Z565,Z565⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4060,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1849,Z2413⟩,⟨⟨(R u71 Z717 71),Z3434,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1431,Z4151,Z1431,Z1431⟩,(R (R Z2034 u8 8) u56 56),(R u121 Z2525 121)⟩,⟨⟨(R Z892 u66 66),Z3654,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u96 Z1564 96),Z2203,Z2677⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2738,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z948 u67 67) u91 91),Z3719,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u96 Z1628 96),Z2255⟩,⟨⟨Z460,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z460,Z460⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3881,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1763,Z2357⟩,⟨⟨Z613,Z3302,Z613,Z613⟩,⟨Z1301,Z4107,Z1301,Z1301⟩,(R Z1901 u69 69),Z2450⟩,⟨⟨(R u96 Z777 96),Z3508,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1475,(R u121 Z2093 121),(R Z2590 u118 118)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R u54 Z2776 54) u56 56),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z984,Z3760,Z984,Z984⟩,(R u1 Z1650 1),Z2271⟩,⟨⟨Z501,(R u57 Z3110 57),Z501,Z501⟩,⟨(R u7 Z1127 7),(R (R Z4028 u56 56) u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1797 u67 67),Z2377⟩,⟨⟨(R u6 Z644 6),Z3337,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4123,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u70 Z1946 70),Z2474⟩,⟨⟨(R u65 Z826 65),Z3572,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1508 96),(R (R Z2141 u44 44) u58 58),Z2623⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2847,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1003,Z3803,Z1003,Z1003⟩,Z1696,Z2307⟩,⟨⟨(R Z552 u44 44),(R (R Z3207 u122 122) u125 125),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1190,Z4046,Z1190,Z1190⟩,Z1833,Z2394⟩,⟨⟨Z686,Z3388,Z686,Z686⟩,⟨(R u96 Z1412 96),Z4139,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u71 Z1993 71),(R u57 Z2496 57)⟩,⟨⟨(R Z868 u2 2),Z3613,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1532,Z2183,Z2649⟩⟩,⟨⟨⟨Z425,(R u121 Z2937 121),Z425,Z425⟩,⟨Z1043,Z3858,Z1043,Z1043⟩,Z1730,Z2333⟩,⟨⟨Z569,Z3247,Z569,Z569⟩,⟨(R u121 Z1251 121),Z4079,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1854,Z2418⟩,⟨⟨(R u71 Z726 71),Z3443,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1440,Z4155,Z1440,Z1440⟩,Z2048,(R u121 Z2532 121)⟩,⟨⟨(R Z897 u66 66),Z3663,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1576,Z2211,Z2687⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z2747 u118 118) u125 125),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z954,Z3733,Z954,Z954⟩,(R u96 Z1632 96),Z2259⟩,⟨⟨(R Z469 u66 66),Z3086,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1091 70),Z3885,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1774,Z2361⟩,⟨⟨Z622,(R Z3311 u120 120),Z622,Z622⟩,⟨(R Z1317 u122 122),Z4111,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1912 6),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z787 u72 72),Z3515,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1479 u125 125),(R u121 Z2102 121),Z2594⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2818,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z989,Z3773,Z989,Z989⟩,(R u65 Z1670 65),Z2276⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u57 Z3117 57),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1142 71),Z4032,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1811,Z2381⟩,⟨⟨(R u6 Z653 6),Z3352,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4127,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1962 7),Z2478⟩,⟨⟨(R u65 Z835 65),Z3578,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1512,Z2152,Z2629⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z2854 u120 120),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1017,Z3818,Z1017,Z1017⟩,Z1705,Z2315⟩,⟨⟨Z556,Z3211,Z556,Z556⟩,⟨(R (R Z1212 u72 72) u120 120),Z4052,(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,Z1839,Z2399⟩,⟨⟨(R u7 Z695 7),Z3413,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1416,(R (R Z4143 u56 56) u120 120),Z1416,Z1416⟩,(R u71 Z2000 71),(R u57 Z2503 57)⟩,⟨⟨Z875,Z3635,Z875,Z875⟩,(R u27 Z1547 27),(R (R Z2193 u44 44) u59 59),Z2656⟩⟩,⟨⟨⟨Z437,(R u121 Z2944 121),Z437,Z437⟩,⟨(R Z1053 u69 69),Z3862,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1741 u66 66),Z2337⟩,⟨⟨Z577,Z3257,Z577,Z577⟩,⟨(R Z1263 u91 91),Z4083,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R Z1875 u5 5),Z2422⟩,⟨⟨(R u71 Z732 71),Z3470,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1453,Z4159,Z1453,Z1453⟩,(R (R Z2063 u72 72) u120 120),Z2545⟩,⟨⟨(R u27 Z903 27),Z3689,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1616 96),Z2216,(R Z2694 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z2752 u125 125),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z975,Z3742,Z975,Z975⟩,(R u96 Z1636 96),Z2263⟩,⟨⟨(R u27 Z477 27),Z3096,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R Z1105 u118 118),Z4020,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1780,Z2366⟩,⟨⟨(R Z630 u69 69),Z3320,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1321 u122 122),Z4115,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u54 (R u6 Z1921 6) 54),Z2465⟩,⟨⟨(R u1 Z802 1),Z3545,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,(R u121 Z2109 121),Z2610⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2823,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z993,Z3780,Z993,Z993⟩,(R u65 Z1679 65),Z2297⟩,⟨⟨Z527,(R u57 Z3124 57),Z527,Z527⟩,⟨(R u71 Z1150 71),Z4038,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1824 u44 44),Z2385⟩,⟨⟨(R u70 Z668 70),Z3375,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1379 27),Z4131,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1971 7),Z2483⟩,⟨⟨Z847,Z3593,Z847,Z847⟩,Z1517,Z2161,Z2640⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u57 Z2923 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1027 u5 5),Z3830,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1716 u2 2),(R Z2325 u125 125)⟩,⟨⟨Z561,(R (R Z3234 u59 59) u64 64),Z561,Z561⟩,⟨(R u57 Z1225 57),Z4056,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1845,Z2409⟩,⟨⟨(R u7 Z703 7),Z3424,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u96 Z1420 96),Z4147,(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2005,(R u121 Z2516 121)⟩,⟨⟨Z882,Z3645,Z882,Z882⟩,(R u27 Z1553 27),Z2197,Z2663⟩⟩,⟨⟨⟨(R Z446 u2 2),(R u121 Z3028 121),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨Z1057,Z3868,Z1057,Z1057⟩,(R Z1745 u66 66),Z2342⟩,⟨⟨Z590,(R Z3261 u125 125),Z590,Z590⟩,⟨Z1283,Z4087,Z1283,Z1283⟩,Z1883,Z2429⟩,⟨⟨Z752,Z3475,Z752,Z752⟩,⟨Z1457,(R (R Z4163 u56 56) u120 120),Z1457,Z1457⟩,(R u57 Z2072 57),(R u54 Z2554 54)⟩,⟨⟨(R u27 Z913 27),Z3707,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1620 96),Z2220,(R Z2699 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
