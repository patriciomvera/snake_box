import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195259) (lf 286725) (lf 286725)) (lf 95668787273862) (lf 8560226109437932765320) (lf 69826438291535)) (node (node (lf 1695879) (lf 13422878792) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 186923151433796) (lf 140754468831452)) (node (node (lf 100615985488019) (lf 138548666662936) (lf 100615985488019) (lf 100615985488019)) (lf 4228358203) (lf 68725718605909) (lf 3522835)) (node (node (lf 8117414157133615939732) (lf 15034122324) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228358177) (lf 141302345474257) (lf 3162439))) (node (node (node (lf 1105927) (lf 1187845) (lf 1105927) (lf 1105927)) (lf 128105521160357) (lf 7315497029) (lf 1657386792662171696)) (node (node (lf 1812111379) (lf 16912449543) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 188022797295686) (lf 140754602934462)) (node (node (lf 1261025489527668744) (lf 100067638165556) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4094124061) (lf 139103322218709) (lf 3277089)) (node (node (lf 12819095707) (lf 14630551642) (lf 12819095707) (lf 12819095707)) (lf 46734412161093) (lf 61029808136231) (lf 3539285))) (node (node (node (lf 7379382255801213173892) (lf 14228168788) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102266259734699) (lf 7449747535) (lf 2039929)) (node (node (lf 83417800140907063963435012) (lf 14227767313) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101167217803412) (lf 123709622509721) (lf 1157564758855909600)) (node (node (lf 50029725442067) (lf 117659958689846) (lf 50029725442067) (lf 50029725442067)) (lf 139100905971885) (lf 12913288357382577569822) (lf 3244331)) (node (node (lf 2885984291) (lf 17046683748) (lf 2885984291) (lf 2885984291)) (lf 56630151028807) (lf 1941675) (lf 3391845))) (node (node (node (lf 1417373) (lf 16912523388) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 62127843418185) (lf 1040509)) (node (node (lf 30238247673875) (lf 16912621692) (lf 30238247673875) (lf 30238247673875)) (lf 101717107974313) (lf 9150562459341049888920) (lf 3178761)) (node (node (lf 2214830101) (lf 131953878499386) (lf 2214830101) (lf 2214830101)) (lf 8523341855) (lf 140202699579551) (lf 3359035)) (node (lf 98967322140804) (lf 1477224663142154248) (lf 13429788193594314162220) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 1663051) (lf 16175194319)) (node (node (lf 927837191354318982) (lf 14362402902) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 121510599237829) (lf 1153060608667254972)) (node (node (lf 6715326495144419672198) (lf 102265856147496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105016045559979) (lf 12839352759550854397980) (lf 3227927)) (node (node (lf 4228128799) (lf 136353669906516) (lf 4228128799) (lf 4228128799)) (lf 175926021685296) (lf 141302345375905) (lf 3457353))) (node (node (node (lf 581639) (lf 10201636888) (lf 581639) (lf 581639)) (lf 6789194545579406164104) (lf 14832738507) (lf 141303419363561)) (node (node (lf 10403094675) (lf 10200743953) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328720) (lf 122609976533143) (lf 141304359002353)) (node (node (lf 101715094462601) (lf 117659824472116) (lf 101715094462601) (lf 101715094462601)) (lf 4094074925) (lf 139103053717709) (lf 3227941)) (node (node (lf 14966841503) (lf 138553095848026) (lf 14966841503) (lf 14966841503)) (lf 97926090784102505085681668) (lf 1612349146650951718) (lf 3473751))) (node (node (node (lf 630801) (lf 14630821978) (lf 630801) (lf 630801)) (lf 3288703013) (lf 14027448523) (lf 3080313)) (node (node (lf 99516339626131) (lf 14630920282) (lf 99516339626131) (lf 99516339626131)) (lf 34638307581975) (lf 123709622493385) (lf 3195139)) (node (node (lf 102814874558611) (lf 12214648886) (lf 102814874558611) (lf 102814874558611)) (lf 1135011022429913244) (lf 123710025195679) (lf 3375413)) (node (node (lf 55528088969251) (lf 17046683750) (lf 55528088969251) (lf 55528088969251)) (lf 56630687948871) (lf 16040681643) (lf 3539301))) (node (node (node (lf 253969) (lf 1105937) (lf 253969) (lf 253969)) (lf 8707709976289488486564) (lf 132505178595529) (lf 1040443)) (node (node (lf 47832447000599) (lf 98966247473176) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297257) (lf 12765570287955624935450) (lf 3195149)) (node (node (lf 6241361941) (lf 116561655005256) (lf 6241361941) (lf 6241361941)) (lf 105015911309471) (lf 123710025212121) (lf 3309887)) (node (lf 56627600613411) (lf 128107132035271) (lf 16175177901) (lf 3457393)))) (node (node (node (node (lf 73733) (lf 3441023) (lf 73733) (lf 73733)) (lf 1333091880732508196) (lf 14698537163) (lf 17114718415)) (node (node (lf 401425) (lf 819207) (lf 401425) (lf 401425)) (lf 1450033) (lf 120960776315076) (lf 8523604031)) (node (node (lf 1253401) (lf 119858042454056) (lf 1253401) (lf 1253401)) (lf 104466222637226) (lf 139103322218715) (lf 3490073)) (node (node (lf 4228112407) (lf 15034138710) (lf 4228112407) (lf 4228112407)) (lf 175925887369248) (lf 9445746397716005126304) (lf 3211601))) (node (node (node (lf 1630343) (lf 12080685108) (lf 1630343) (lf 1630343)) (lf 8560118009301034123400) (lf 15906513101) (lf 141303419314385)) (node (node (lf 29138736029715) (lf 12080021521) (lf 29138736029715) (lf 29138736029715)) (lf 169328817643556) (lf 999917878962077846) (lf 141304358904033)) (node (node (lf 119309428072601) (lf 12080431156) (lf 119309428072601) (lf 119309428072601)) (lf 8389107741) (lf 9298167940976408625308) (lf 3309863)) (node (node (lf 10625473221738958618640) (lf 16107962480) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 112163609419908) (lf 136904835670185) (lf 3195229))) (node (node (node (lf 630829) (lf 1089636) (lf 630829) (lf 630829)) (lf 7315234853) (lf 13893198023) (lf 141303956054201)) (node (node (lf 117108525703317) (lf 1187940) (lf 117108525703317) (lf 117108525703317)) (lf 1396149973036613654) (lf 119311307448473) (lf 3293443)) (node (node (lf 120407194820755) (lf 139650191573046) (lf 120407194820755) (lf 120407194820755)) (lf 4228341815) (lf 140202833862863) (lf 3506485)) (node (node (lf 29140078370853) (lf 138555109113976) (lf 29140078370853) (lf 29140078370853)) (lf 113263121064070) (lf 68727060930661) (lf 3457383))) (node (node (node (lf 647199) (lf 11275395112) (lf 647199) (lf 647199)) (lf 4228259887) (lf 132506252353741) (lf 8389501021)) (node (node (lf 47832447049751) (lf 116558433779736) (lf 47832447049751) (lf 47832447049751)) (lf 136901614280857) (lf 122610245001371) (lf 3326221)) (node (node (lf 12684861595) (lf 13422592072) (lf 12684861595) (lf 12684861595)) (lf 140200551833775) (lf 141302345490649) (lf 3440961)) (node (lf 30239724199971) (lf 128107132035269) (lf 139104396091565) (lf 3408249)))) (node (node (node (node (lf 1122437) (lf 1105925) (lf 1122437) (lf 1122437)) (lf 128104447402149) (lf 5436448837) (lf 62129856946257)) (node (node (lf 1450129) (lf 16107044871) (lf 1450129) (lf 1450129)) (lf 7583703085) (lf 120960574849172) (lf 141304358756543)) (node (node (lf 18143619751945) (lf 131952670539816) (lf 18143619751945) (lf 18143619751945)) (lf 104466155389082) (lf 121510733455517) (lf 3277083)) (node (node (lf 10805829783) (lf 136353804124246) (lf 10805829783) (lf 10805829783)) (lf 55530236715075) (lf 195720318328900) (lf 3391829))) (node (node (node (lf 79791760533807327459983364) (lf 12483338298) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082665643) (lf 8707854109071898132676) (lf 8892402629997261095088)) (node (node (lf 29139004497941) (lf 12482723857) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447573) (lf 136903762043093) (lf 141303956250849)) (node (node (lf 7969822186296669536392) (lf 139650057355316) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399665309) (lf 52232909938719) (lf 3457321)) (node (node (lf 1008894837821505680) (lf 835684) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1630279) (lf 136355079848104) (lf 3318163))) (node (node (node (lf 1679505) (lf 16107217008) (lf 1679505) (lf 1679505)) (lf 12684992683) (lf 16040714439) (lf 140754200232120)) (node (node (lf 7822122132367603810436) (lf 16107315312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104465954168982) (lf 136904298930329) (lf 3482023)) (node (node (lf 981871590655615122) (lf 119859250413626) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228309039) (lf 122610245099679) (lf 3424567)) (node (lf 88253503491431971867082756) (lf 44535120453701) (lf 68727060930605) (lf 3309933))) (node (node (node (lf 1433745) (lf 12214919222) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 8855446076609906966672) (lf 141304224653533)) (node (node (lf 118207768879251) (lf 10201366552) (lf 118207768879251) (lf 118207768879251)) (lf 1116994424628740248) (lf 120960977551514) (lf 3260687)) (node (node (lf 14832378013) (lf 138551887888456) (lf 14832378013) (lf 14832378013)) (lf 1144019321196298398) (lf 141302345490593) (lf 3391811)) (node (lf 88858040197222780681601030) (lf 128107668971721) (lf 62129856897103) (lf 3506553))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (lf 100066833784966) (lf 8560262138234951729288) (lf 69826438291503)) (node (node (lf 1433759) (lf 14227767303) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 186923151433748) (lf 140754468831420)) (node (node (lf 118208171532435) (lf 139648178307096) (lf 118208171532435) (lf 118208171532435)) (lf 4228341803) (lf 51133398294557) (lf 3227925)) (node (node (lf 1302559) (lf 14227898452) (lf 1302559) (lf 1302559)) (lf 4228259873) (lf 141302345474209) (lf 3227975))) (node (node (node (lf 73735) (lf 1089553) (lf 73735) (lf 73735)) (lf 101716705222793) (lf 7315628109) (lf 1657386792661942320)) (node (node (lf 1812127763) (lf 16912539772) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 188022797295638) (lf 1153061708313116862)) (node (node (lf 88520954929301) (lf 102266661453876) (lf 88520954929301) (lf 88520954929301)) (lf 8389107771) (lf 123709890928797) (lf 3359011)) (node (node (lf 14966579355) (lf 14630568026) (lf 14966579355) (lf 14966579355)) (lf 55530505183301) (lf 196819964190790) (lf 3359063))) (node (node (node (lf 7379454313395251101828) (lf 14362001413) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 6375989319) (lf 3080313)) (node (node (lf 83418980732527781374738436) (lf 14228267092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366241058964) (lf 136903762043081) (lf 1157563659344281824)) (node (node (lf 10404368998033204142098) (lf 119858981978166) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905971869) (lf 123710025195735) (lf 3309867)) (node (node (lf 1306066984232058915) (lf 16107044966) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 56630687899719) (lf 15906463915) (lf 3424613))) (node (node (node (lf 1679517) (lf 17046683653) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 12396576851988690042896) (lf 1024091)) (node (node (lf 47830433718291) (lf 17046683665) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974297) (lf 9150593986187843141784) (lf 3211529)) (node (node (lf 4093911069) (lf 136351925076026) (lf 4093911069) (lf 4093911069)) (lf 69823216672815) (lf 8265145767599913156766) (lf 3391803)) (node (lf 98967590576260) (lf 1477224663142137864) (lf 13429788191944442740780) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 1486237360290627659) (lf 16175194287)) (node (node (lf 1187857) (lf 14630838362) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 121510599237781) (lf 2089087)) (node (node (lf 7895918115861830975622) (lf 109962437656616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105016045559963) (lf 12839492372788972978204) (lf 3277079)) (node (node (lf 6375612447) (lf 138552693194836) (lf 6375612447) (lf 6375612447)) (lf 175926021685280) (lf 9445746397716005191888) (lf 3490121))) (node (node (node (lf 1122439) (lf 11274616837) (lf 1122439) (lf 1122439)) (lf 8560118009301034123428) (lf 15906480331) (lf 132507192074449)) (node (node (lf 10403111059) (lf 10201735192) (lf 10403111059) (lf 10403111059)) (lf 1080961228892078224) (lf 122060287959238) (lf 141304359002337)) (node (node (lf 101715631349909) (lf 119858847760436) (lf 101715631349909) (lf 101715631349909)) (lf 4094074909) (lf 139103053717661) (lf 3162407)) (node (node (lf 1318945) (lf 139652607492186) (lf 1318945) (lf 1318945)) (lf 97926681079912863791333380) (lf 136905372803273) (lf 3490135))) (node (node (node (lf 368645) (lf 1835013) (lf 368645) (lf 368645)) (lf 4094042157) (lf 14027448519) (lf 3080313)) (node (node (lf 117108525670547) (lf 1835025) (lf 117108525670547) (lf 117108525670547)) (lf 170428463505446) (lf 136904298930389) (lf 3219847)) (node (node (lf 120407060603027) (lf 131953610063926) (lf 120407060603027) (lf 120407060603027)) (lf 1135011022429847708) (lf 123710025162959) (lf 3391797)) (node (node (lf 29140078338083) (lf 136355548954736) (lf 29140078338083) (lf 29140078338083)) (lf 98530627489893313900199942) (lf 1663147) (lf 3359079))) (node (node (node (lf 385041) (lf 1187975) (lf 385041) (lf 385041)) (lf 1433647) (lf 132506252353743) (lf 745531)) (node (node (lf 30238650327059) (lf 100065759117336) (lf 30238650327059) (lf 30238650327059)) (lf 136901614297241) (lf 122610379350219) (lf 3244301)) (node (node (lf 6241624093) (lf 117661166649416) (lf 6241624093) (lf 6241624093)) (lf 140200551866551) (lf 141302345490653) (lf 3350935)) (node (lf 30239724216359) (lf 128107668906183) (lf 16980484301) (lf 3482023)))) (node (node (node (node (lf 172037) (lf 3473791) (lf 172037) (lf 172037)) (lf 1333088032240467976) (lf 119860593524939) (lf 17114718383)) (node (node (lf 663569) (lf 1106020) (lf 663569) (lf 663569)) (lf 3288719401) (lf 990910679573102740) (lf 1720444884026638398)) (node (node (lf 18143619768341) (lf 15033761832) (lf 18143619768341) (lf 18143619768341)) (lf 104466222637210) (lf 123709890977949) (lf 3522841)) (node (node (lf 6375596055) (lf 14362116182) (lf 6375596055) (lf 6375596055)) (lf 1450199766641705027) (lf 9445746397715736690848) (lf 3260753))) (node (node (node (lf 1122313) (lf 12214255621) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 14832738501) (lf 141303419314353)) (node (node (lf 46730922074131) (lf 12080783412) (lf 46730922074131) (lf 46730922074131)) (lf 169328817643540) (lf 122060220711062) (lf 141304224751857)) (node (node (lf 6789122479188201341064) (lf 131953475846196) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723570810925) (lf 1826911) (lf 3375401)) (node (node (lf 123705863954585) (lf 16644833400) (lf 123705863954585) (lf 123705863954585)) (lf 116561655931012) (lf 136355549880520) (lf 3277149))) (node (node (node (lf 9887797121271134814212) (lf 835589) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315365933) (lf 14966972619) (lf 136904835801273)) (node (node (lf 117110136316053) (lf 835601) (lf 117110136316053) (lf 117110136316053)) (lf 105015777091735) (lf 136903762026649) (lf 3350935)) (node (node (lf 120409073901723) (lf 109963645616186) (lf 120409073901723) (lf 120409073901723)) (lf 4228341807) (lf 140202833862815) (lf 3522869)) (node (node (lf 55528357437477) (lf 139654620758136) (lf 55528357437477) (lf 55528357437477)) (lf 117661167575174) (lf 62129722662989) (lf 3506535))) (node (node (node (lf 647215) (lf 12080021511) (lf 647215) (lf 647215)) (lf 7449485359) (lf 132506252353737) (lf 8389500989)) (node (node (lf 84022336846697872777953286) (lf 117657945423896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614182553) (lf 122060556427466) (lf 3162383)) (node (node (lf 14832345243) (lf 13422608456) (lf 14832345243) (lf 14832345243)) (lf 140200551833759) (lf 123710025179297) (lf 3522881)) (node (lf 56628003266595) (lf 128107668906181) (lf 1135039063399170220) (lf 3424633)))) (node (node (node (node (lf 1220741) (lf 1089543) (lf 1220741) (lf 1220741)) (lf 101716168335497) (lf 6241787981) (lf 62129856946225)) (node (node (lf 1712273) (lf 16107233392) (lf 1712273) (lf 1712273)) (lf 7583703081) (lf 990910679573102740) (lf 140203773386943)) (node (node (lf 1261025489527685140) (lf 136350717116456) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1548349) (lf 139103053766861) (lf 3178785)) (node (node (lf 12819112095) (lf 138552827412566) (lf 12819112095) (lf 12819112095)) (lf 46734412128323) (lf 195720318328868) (lf 3424597))) (node (node (node (lf 79791760605864921497911300) (lf 13422362629) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745468587) (lf 1695823) (lf 9445818464107209818288)) (node (node (lf 46731190542357) (lf 12483436602) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163456660) (lf 119311441764505) (lf 1157564759124410608)) (node (node (lf 7969822190145161576584) (lf 102266795671606) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100906021045) (lf 69825364418639) (lf 3506473)) (node (node (lf 1008894837821472912) (lf 16107044964) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 47833655337027) (lf 1958125) (lf 3342687))) (node (node (node (lf 1286277) (lf 16643981317) (lf 1286277) (lf 1286277)) (lf 15906218155) (lf 16040845519) (lf 136904768684216)) (node (node (lf 7822230220957683957892) (lf 16643981329) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101167352037526) (lf 136903761928345) (lf 3514795)) (node (node (lf 981886983952629915) (lf 15033909306) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228309023) (lf 140202699612367) (lf 3473719)) (node (lf 88255274378863047984037892) (lf 40136939708425) (lf 68726792429645) (lf 3342701))) (node (node (node (lf 1695889) (lf 12482723847) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 8855446076609772716176) (lf 141304224653501)) (node (node (lf 100615985504407) (lf 10201382936) (lf 100615985504407) (lf 100615985504407)) (lf 1116994424628641944) (lf 122060489179290) (lf 3293455)) (node (node (lf 12684861589) (lf 139651399532616) (lf 12684861589) (lf 12684861589)) (lf 1144019321196232862) (lf 123709890961617) (lf 3490115)) (node (lf 88859811084653856798556166) (lf 128107132035209) (lf 62129856897071) (lf 3539321))))) (node (node (node (node (node (lf 548899) (lf 3342715) (lf 548899) (lf 548899)) (lf 100067236438150) (lf 8560262142083443769480) (lf 13503584176538181550126)) (node (node (lf 1695903) (lf 14228185172) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 186922681532436) (lf 140754468700348)) (node (node (lf 118209782145171) (lf 98967321215016) (lf 118209782145171) (lf 118209782145171)) (lf 4228341787) (lf 68725718556749) (lf 3277077)) (node (node (lf 2214846491) (lf 14227914836) (lf 2214846491) (lf 2214846491)) (lf 4094042145) (lf 141302345441489) (lf 3375433))) (node (node (node (lf 188423) (lf 1187973) (lf 188423) (lf 188423)) (lf 128104984289417) (lf 14027432139) (lf 1657386792527724592)) (node (node (lf 1234000593027235859) (lf 17046683655) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132503030833321) (lf 188022327394326) (lf 140203706269886)) (node (node (lf 101715094462613) (lf 109963242962996) (lf 101715094462613) (lf 101715094462613)) (lf 33539064504349) (lf 139103322218701) (lf 3178789)) (node (node (lf 12819095703) (lf 131956025983066) (lf 12819095703) (lf 12819095703)) (lf 55531042054213) (lf 196819964190758) (lf 3408215))) (node (node (node (lf 237585) (lf 14362386518) (lf 237585) (lf 237585)) (lf 3288703019) (lf 7449731143) (lf 3080313)) (node (node (lf 99516071190675) (lf 14362484822) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163456660) (lf 119311441666201) (lf 3162371)) (node (node (lf 102815008792731) (lf 15033876534) (lf 102815008792731) (lf 102815008792731)) (lf 851282596235411612) (lf 123710025195727) (lf 3178801)) (node (node (lf 1351717) (lf 16643981414) (lf 1351717) (lf 1351717)) (lf 56630151012419) (lf 1958091) (lf 3457381))) (node (node (node (lf 1679533) (lf 17046741118) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 12396716465226540220432) (lf 1024059)) (node (node (lf 30238650343447) (lf 17046839422) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297269) (lf 9150593986187708924056) (lf 3227913)) (node (node (lf 6241394717) (lf 138550948364346) (lf 6241394717) (lf 6241394717)) (lf 96114251522628260181950494) (lf 9371954918371161129118) (lf 3277117)) (node (lf 1368103) (lf 128106595147973) (lf 16980517101) (lf 3408241)))) (node (node (node (node (lf 9798992004) (lf 3359103) (lf 9798992004) (lf 9798992004)) (lf 26940786663433) (lf 13893214411) (lf 140203907735759)) (node (node (lf 139273) (lf 1835015) (lf 139273) (lf 139273)) (lf 16040583343) (lf 119311307415701) (lf 8523735135)) (node (node (lf 7896026205551489900678) (lf 116559507521576) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103916399583387) (lf 123709890978005) (lf 3408153)) (node (node (lf 2080595991) (lf 139652204838996) (lf 2080595991) (lf 2080595991)) (lf 1441185969645944864) (lf 8302034753247350751392) (lf 3195211))) (node (node (node (lf 1237127) (lf 11275378728) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 14027432133) (lf 141303419347177)) (node (node (lf 84672462880915) (lf 11274616849) (lf 84672462880915) (lf 84672462880915)) (lf 1482805) (lf 122060287959190) (lf 141304358969585)) (node (node (lf 119309428007061) (lf 15033860148) (lf 119309428007061) (lf 119309428007061)) (lf 8389107765) (lf 8265136760400524181660) (lf 3211559)) (node (node (lf 2214846489) (lf 1835108) (lf 2214846489) (lf 2214846489)) (lf 117111747322053) (lf 136905372803241) (lf 3539287))) (node (node (node (lf 368669) (lf 1835141) (lf 368669) (lf 368669)) (lf 7315267629) (lf 14966989007) (lf 141303956185305)) (node (node (lf 117110136283283) (lf 1835153) (lf 117110136283283) (lf 117110136283283)) (lf 170428463505430) (lf 123709622493337) (lf 3227907)) (node (node (lf 120409073885339) (lf 136351656640566) (lf 120409073885339) (lf 120409073885339)) (lf 1135011022027194524) (lf 140202833862871) (lf 3424565)) (node (node (lf 55528357404707) (lf 138554572243056) (lf 55528357404707) (lf 55528357404707)) (lf 98531217785703672605851654) (lf 130857723052202) (lf 3408231))) (node (node (node (lf 647185) (lf 10201653272) (lf 647185) (lf 647185)) (lf 3288719403) (lf 123709085556937) (lf 1702429936700833850)) (node (node (lf 47830836371475) (lf 102264782405656) (lf 47830836371475) (lf 47830836371475)) (lf 101716973658265) (lf 122610379350171) (lf 3260685)) (node (node (lf 10805813403) (lf 119860189937736) (lf 10805813403) (lf 10805813403)) (lf 140200551866543) (lf 123710025212065) (lf 3375425)) (node (lf 56628003282983) (lf 119310502125705) (lf 16980484269) (lf 3252619)))) (node (node (node (node (lf 303109) (lf 3539327) (lf 303109) (lf 303109)) (lf 1333091880732508168) (lf 1679437) (lf 1144046262788145326)) (node (node (lf 1187977) (lf 835591) (lf 1187977) (lf 1187977)) (lf 7583703087) (lf 120960776315028) (lf 141304358887647)) (node (node (lf 13745439023113) (lf 11275108392) (lf 13745439023113) (lf 13745439023113)) (lf 855787295844155546) (lf 121510733455565) (lf 3162395)) (node (node (lf 6375858207) (lf 14362132566) (lf 6375858207) (lf 6375858207)) (lf 1613893) (lf 9445746396616225063072) (lf 3342673))) (node (node (node (lf 40134926082057) (lf 12214902838) (lf 40134926082057) (lf 40134926082057)) (lf 1400875) (lf 15906480325) (lf 9445818464107210014928)) (node (node (lf 46731190509587) (lf 12214255633) (lf 46731190509587) (lf 46731190509587)) (lf 169328347742228) (lf 123709622509781) (lf 141304224751841)) (node (node (lf 7969714099905612644488) (lf 136351522422836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 95509714816837451367415836) (lf 52232909938767) (lf 3408169)) (node (node (lf 123705863938201) (lf 16913268860) (lf 123705863938201) (lf 123705863938201)) (lf 116561924366468) (lf 136355549880488) (lf 3342685))) (node (node (node (lf 1286289) (lf 1089638) (lf 1286289) (lf 1286289)) (lf 11879686315) (lf 16040714443) (lf 140754200363224)) (node (node (lf 117110136348821) (lf 1187942) (lf 117110136348821) (lf 117110136348821)) (lf 105015642742935) (lf 136904298930377) (lf 3416479)) (node (node (lf 120409073868947) (lf 116560715481146) (lf 120409073868947) (lf 120409073868947)) (lf 4228341791) (lf 122610245099727) (lf 3359031)) (node (node (lf 55528894308389) (lf 139654889193596) (lf 55528894308389) (lf 55528894308389)) (lf 117661570228358) (lf 62129722662957) (lf 3539303))) (node (node (node (lf 9961593105864873607174) (lf 12080701492) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 8265082710607389065360) (lf 8389369917)) (node (node (lf 87421443301523) (lf 119856968712216) (lf 87421443301523) (lf 87421443301523)) (lf 833265998702641304) (lf 122060556427418) (lf 3211535)) (node (node (lf 10805813397) (lf 131954818023496) (lf 10805813397) (lf 10805813397)) (lf 860289795624386718) (lf 141302345490641) (lf 3547567)) (node (lf 56628540137507) (lf 119310502109321) (lf 1957999) (lf 3449251)))) (node (node (node (node (lf 1351813) (lf 1106053) (lf 1351813) (lf 1351813)) (lf 128105521160359) (lf 7315529805) (lf 62129856716849)) (node (node (lf 1204243) (lf 16643981319) (lf 1204243) (lf 1204243)) (lf 91882494582086001678942224) (lf 1761367) (lf 140754603065566)) (node (node (lf 1261021641035644936) (lf 138549740404776) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4094124085) (lf 139103053766813) (lf 3211553)) (node (node (lf 14966595743) (lf 139652339056726) (lf 14966595743) (lf 14966595743)) (lf 55530505150531) (lf 195719848296484) (lf 3473749))) (node (node (node (lf 110512261243017) (lf 13422862408) (lf 110512261243017) (lf 110512261243017)) (lf 12550774955) (lf 5436465223) (lf 9445818464106941382832)) (node (node (lf 46732801155093) (lf 13422362641) (lf 46732801155093) (lf 46732801155093)) (lf 103366442524836) (lf 123709622509769) (lf 1157564759124410592)) (node (node (lf 7969822190145161560200) (lf 109963377180726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100906021037) (lf 69825364418591) (lf 3522857)) (node (node (lf 1008894837687255184) (lf 16643981412) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 56629748359235) (lf 16040960203) (lf 3514795))) (node (node (node (lf 1417349) (lf 16644087928) (lf 1417349) (lf 1417349)) (lf 11879686309) (lf 8781650092566125297862) (lf 1153058409375531192)) (node (node (lf 7822230220957885309060) (lf 16644186232) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 855785096552431766) (lf 8265118743802991411352) (lf 3547567)) (node (node (lf 1286173) (lf 12483067962) (lf 1286173) (lf 1286173)) (lf 8523341879) (lf 140202699612319) (lf 3506487)) (node (lf 99517413531813) (lf 1477224663142154308) (lf 68726792429613) (lf 3162479))) (node (node (node (lf 1302663) (lf 12483354682) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 1744981) (lf 141304224522429)) (node (node (lf 118208171548823) (lf 131951596797976) (lf 118208171548823) (lf 118208171548823)) (lf 1116994424494424216) (lf 1810525) (lf 3326223)) (node (node (lf 14832345237) (lf 117661971955796) (lf 14832345237) (lf 14832345237)) (lf 1144019320927797406) (lf 141302345474265) (lf 3195205)) (node (lf 88859811120685952352403462) (lf 8560262142083443769540) (lf 69826572574799) (lf 3162491))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 8560262142083443753096) (lf 17114734831)) (node (node (lf 1695919) (lf 14362001415) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 1531274456545656852) (lf 139104060407996)) (node (node (lf 118209782210711) (lf 100066832859176) (lf 118209782210711) (lf 118209782210711)) (lf 11584834534455803985946) (lf 68725718556701) (lf 3162391)) (node (node (lf 2214846487) (lf 131955623329876) (lf 2214846487) (lf 2214846487)) (lf 1441185969645944864) (lf 141302345441441) (lf 3408201))) (node (node (node (lf 319495) (lf 10200743941) (lf 319495) (lf 319495)) (lf 128105521160329) (lf 13758980293) (lf 132507192107241)) (node (node (lf 10134659219) (lf 17046757502) (lf 10134659219) (lf 10134659219)) (lf 797232803100295312) (lf 1540282755446259734) (lf 141304359002361)) (node (node (lf 101715631349911) (lf 116560312827956) (lf 101715631349911) (lf 101715631349911)) (lf 68723570860085) (lf 139103322218653) (lf 3195173)) (node (node (lf 14966579351) (lf 136354072559706) (lf 14966579351) (lf 14966579351)) (lf 55531042086981) (lf 196819494158374) (lf 3424599))) (node (node (node (lf 368657) (lf 14630469637) (lf 368657) (lf 368657)) (lf 3020251173) (lf 7449862223) (lf 3080313)) (node (node (lf 117108257235091) (lf 14630469649) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 136903762043033) (lf 3187075)) (node (node (lf 120407194837147) (lf 12214632502) (lf 120407194837147) (lf 120407194837147)) (lf 1135011022429913260) (lf 140202833862875) (lf 3211569)) (node (node (lf 29139809902627) (lf 16912449638) (lf 29139809902627) (lf 29139809902627)) (lf 56630687883331) (lf 1958059) (lf 3506533))) (node (node (node (lf 918828892453732484) (lf 1187847) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906349229) (lf 123709085573321) (lf 1040475)) (node (node (lf 47830836387863) (lf 92369177608216) (lf 47830836387863) (lf 47830836387863)) (lf 101717107875993) (lf 1794139) (lf 3178765)) (node (node (lf 4093878293) (lf 139650460008506) (lf 4093878293) (lf 4093878293)) (lf 105015911309487) (lf 9371954918370892693662) (lf 3277119)) (node (lf 30239321546787) (lf 119311039013063) (lf 16175177933) (lf 3441009)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 14698520779) (lf 140203907735727)) (node (node (lf 270353) (lf 1835143) (lf 270353) (lf 270353)) (lf 8781505959783715651750) (lf 121510330671253) (lf 8523735103)) (node (node (lf 7896026205551422750854) (lf 117659019165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015911211163) (lf 123709890977997) (lf 3473689)) (node (node (lf 6375596059) (lf 119861129461846) (lf 6375596059) (lf 6375596059)) (lf 175926021586976) (lf 9445746397716005191840) (lf 3178833))) (node (node (node (lf 1368199) (lf 12080021509) (lf 1368199) (lf 1368199)) (lf 8560118005452542083208) (lf 14832771277) (lf 132507057856721)) (node (node (lf 1220629) (lf 11275477032) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 118761685827734) (lf 141304358969569)) (node (node (lf 101715631349897) (lf 12080414772) (lf 101715631349897) (lf 101715631349897)) (lf 8389107757) (lf 9298154428528259072156) (lf 3227943)) (node (node (lf 2214830105) (lf 1835110) (lf 2214830105) (lf 2214830105)) (lf 954875284611965060) (lf 132506789159081) (lf 3359067))) (node (node (node (lf 630813) (lf 819205) (lf 630813) (lf 630813)) (lf 4094009381) (lf 16040730831) (lf 141303956185273)) (node (node (lf 99516339658901) (lf 819217) (lf 99516339658901) (lf 99516339658901)) (lf 170427993604118) (lf 136903762026697) (lf 3260675)) (node (node (lf 102815008776339) (lf 138550679928886) (lf 102815008776339) (lf 102815008776339)) (lf 1564735) (lf 123710025162911) (lf 3473717)) (node (node (lf 55528894275619) (lf 139654083887216) (lf 55528894275619) (lf 55528894275619)) (lf 118211393167559) (lf 1941613) (lf 3424615))) (node (node (node (lf 385055) (lf 11274616839) (lf 385055) (lf 385055)) (lf 3288719399) (lf 132505178579145) (lf 2072701)) (node (node (lf 47832446984211) (lf 109961363914776) (lf 47832446984211) (lf 47832446984211)) (lf 136901614280873) (lf 121510733373595) (lf 3293453)) (node (node (lf 10537361557) (lf 15034024008) (lf 10537361557) (lf 10537361557)) (lf 140200551866527) (lf 123710025179345) (lf 3408193)) (node (lf 56628540153895) (lf 128106595147913) (lf 139104396091597) (lf 3375481)))) (node (node (node (node (lf 565253) (lf 57349) (lf 565253) (lf 565253)) (lf 1333091880732491784) (lf 7315497035) (lf 1974385)) (node (node (lf 1319057) (lf 1106022) (lf 1319057) (lf 1319057)) (lf 3288703017) (lf 118761551593620) (lf 141304358887615)) (node (node (lf 18143619768329) (lf 11275124776) (lf 18143619768329) (lf 18143619768329)) (lf 103366643761306) (lf 139103053766869) (lf 3244315)) (node (node (lf 10805829787) (lf 131955757547606) (lf 10805829787) (lf 10805829787)) (lf 46734143692867) (lf 59930162274341) (lf 3375445))) (node (node (node (lf 79790579942186610048679940) (lf 12482723845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1342097980676988962) (lf 15906611405) (lf 9445818464107210014896)) (node (node (lf 46732801122323) (lf 12215001142) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674136010772) (lf 119311441764553) (lf 141304224686305)) (node (node (lf 7969822190145161576596) (lf 138550545711156) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399665325) (lf 69825364451415) (lf 3424553)) (node (node (lf 725166411895472272) (lf 17047486590) (lf 725166411895472272) (lf 725166411895472272)) (lf 954875284611965060) (lf 131957033337000) (lf 3162463))) (node (node (node (lf 1417361) (lf 16107044869) (lf 1417361) (lf 1417361)) (lf 11611234469) (lf 14966972615) (lf 140754200363192)) (node (node (lf 6641530511650192507012) (lf 16107044881) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 104465954168998) (lf 123709622395033) (lf 3449251)) (node (node (lf 837756402579759250) (lf 117660227125306) (lf 837756402579759250) (lf 837756402579759250)) (lf 8523341883) (lf 140202699612375) (lf 3408183)) (node (lf 55528894341157) (lf 1646665) (lf 68727060930637) (lf 3178861))) (node (node (node (lf 1302673) (lf 12214255623) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 8855378520966094717072) (lf 1711436585126035516)) (node (node (lf 100615582834835) (lf 15033630744) (lf 100615582834835) (lf 100615582834835)) (lf 1116994424628740264) (lf 999920078253801626) (lf 3244303)) (node (node (lf 12684894365) (lf 136352864600136) (lf 12684894365) (lf 12684894365)) (lf 1144019321196298414) (lf 123710025113761) (lf 3359043)) (node (lf 56628540203047) (lf 128106595131529) (lf 69826572574823) (lf 3473785)))) (node (node (node (node (lf 1613957) (lf 139269) (lf 1613957) (lf 1613957)) (lf 128104447402121) (lf 6241755205) (lf 1657386792662171728)) (node (node (lf 1543675923) (lf 16644104312) (lf 1543675923) (lf 1543675923)) (lf 97318524526761) (lf 52232641372183) (lf 140754603065534)) (node (node (lf 1261025489527685128) (lf 139649252048936) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4094124077) (lf 123709890928845) (lf 3244321)) (node (node (lf 10671579287) (lf 15034171482) (lf 10671579287) (lf 10671579287)) (lf 55531042021443) (lf 1603340847750348836) (lf 3490133))) (node (node (node (lf 6198790635083801870468) (lf 14227767301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12550791339) (lf 6376005711) (lf 9445818463007429755056)) (node (node (lf 46732801187861) (lf 13422960712) (lf 46732801187861) (lf 46732801187861)) (lf 103366442524820) (lf 136904298930391) (lf 1157564759124345056)) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (lf 139100906021021) (lf 12913148743045081579550) (lf 3162411)) (node (node (lf 2617548835) (lf 16912449636) (lf 2617548835) (lf 2617548835)) (lf 47834058006599) (lf 1941707) (lf 3375461))) (node (node (node (lf 1679493) (lf 16912449541) (lf 1679493) (lf 1679493)) (lf 12685025453) (lf 1712209) (lf 1153058409375531192)) (node (node (lf 1237015) (lf 16912449553) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 9150593986187843240088) (lf 3383707)) (node (node (lf 2214830107) (lf 12483084346) (lf 2214830107) (lf 2214830107)) (lf 8523341871) (lf 140202699579599) (lf 3522871)) (node (lf 94569275629700) (lf 1477220814650114056) (lf 13429734148748914294828) (lf 3285391))) (node (node (node (lf 1433735) (lf 13422362631) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 51132995510293) (lf 139104127525053)) (node (node (lf 118209782161559) (lf 136349643374616) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 51133398294605) (lf 3391763)) (node (node (lf 14832607389) (lf 119860995244116) (lf 14832607389) (lf 14832607389)) (lf 4228358193) (lf 123709890961569) (lf 3342661)) (node (lf 100617059377319) (lf 7969930299079227113608) (lf 69826572574767) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c452d4aa786361a12552c5d10b352a8e3328661106e0dac4314aa186760c4a54fc6cb0b4d2a7635a80170026004417286590996135441f883b090a1e6436a878707be0f0c4294a9b8aa22a66308869c952f1fdc36585a4952b0b9416c4a938db21ce2548c555151f104427d4a8d9012201a545c4b90cb12a2600b801309092a1e25c84ae950b27a43a44a81897e2a02541c4b5150315342564a4f949e1d5253fca13056129f6303869c94f70ba416d4a798a1a13d23a9c6dd0ea529de2b0860f011129d63cc8a738daa29c63f8864694df295c3234a6d8c921fc4535c8090e960ad2534c2e105b5299e36d879e94cb1214531c7c50fd61e72530c79f14bf1ef43a84a5d90121e6252dc2ef0cb52966503874e94af1fbc406c80f101929562d18a5394561fba528c59d142b2854324481f8fe61fd43f348178aae12ca0fec6af0d6a218c330885e8003207c000881700ea07f437b872f8fda1cba3b0c6df0ec1293e36f8a4d8fde1922525c01500260ad2521ca430e71292632587f10daa1f04523c017002a16744274a458db61e2a521c6d914831fdc3244a3f8792128422385a2947b1bdc3c1c7ed0f0528ee29a83c9094128e60f78852946f12dc2574a138c92284c3a54a31802e00445184a3585ca0b6a519c6b90ca928c61ef843d07c528be19382b0945b1d24515c80f0f9528a61d2859c944f1abc26c8658862b10a418a4a25897212b250fc459143d288e0578a21838a0b0a50fc28d01112876356869c94370a6c0f781d50b4a286610887cb101e1cca18ac42b0d0108e611c8314942f1834354869c942b1f04509c8090fe1284607880ef13c1283e16585a5141b1d6c365c7eb0fa1070e36585cb0385282e0aa84f494131664503c6d90f8927fe07482cc93f70e94240477783de0b2a37ac0bd0dd3128c241821b93f61e8a0e1c88f109a1bd40e189b70cce086a0e1c6f5111e21340e189b50cc6086e374899e83871b2c3bb89ff0d961bd42e386cb047a2334426817300ce0c3c4f38433085e1ddc11f888f001a1a0c35289af0156053c35380891366115c2af81c313221c8c4a287ef05be0b6436f81e50402087410d87cb0b4e10041e1896e8deb281c36587770dea13ec4cf8667136e198c4da89ff141219e434e4a09940e223c46686cb0eee1bd427d899f0cce26dc33189b513fe13f411e884d0d06003435386a513660d3c1b589450c861fbc3f886df0daa1d543cc82cd01be02b4057817d00ce14a42418980940f171c36549ff8b821a1a37ac7770d9608fc11e86f5133e199c33189b7136a1704341869906251bd6466888f109a13e450389b70cc226d437a851d00cd1dde365823f119a223c1868777136e27fc4da8663133e13ec503c55d0ab602224ffc777136e1b2c184830d047e0cec4ff892c940b1b543a582b293ff27fc35385c70d3d280e303869e93ff26cc18d86450fde1fc436f86d50f461d2c15980af119a223c42685c7001a1a94056853301be069c044855f094626424fec0b7090527ee36f879693df001c0eb89ee8eef1b2c186823d119a21343308667136a267c19f89fa8deb146c27c46cb919a213436583170dea1ddc4db86610cce26d44cf833f067a27ee27c89f58a36019a3bbc6f50d960c5c18c88cd111e21341b7836d13f602242e689f3136a198c4cf855b09f51bd6365831706322334447884d0dea26dc1b7836d01121034208877693e70cfc4f34777933e198c4da833f067a019a37ac661136a0cfc4fe46cb911e213436586e982aa0032365c6cb02e22334426899f0dd2198c4f946cb827e2334447884d119622344258a01013a055405581490152053c4cf83110cce198c1a789b7136a0dac1b689e7128a02244fa843b081a1144229840909661a1c34189ad135e264427e852d0d4e26cc32387ef0dbe1d543bb87af05960b3427481f503ee03c4074849f00ea23dc37a86cb0d92001c1c98399072a27fc4b74a01911e213400649ff89a2125a374c99f0cc626d44fa88cd111e213418d830b02e20cf419d8067125a10a4374814f00191ba64cf8663136a199c4db8681135a1aa435389b1136619143f787f10fe61b7c36a86d70eaa1f2c3a5877105620acc0ea81d70dd2244a4fec8cd109a198433389b5133e0cf4207806693eb2334447884d0b9a00340aa814f133e199c4fd89b68dd32134466899f0cc626d44f38667136e223c0ac80ab13ea1ba42e689fb8c26184404446e9815e1054466888f1196212c214840d084e0224309828f0522126416f8389072226044a2835b02c202f402981b10dd2200c38e49f5815e1054466888f1196223442581e513ea10a42068427011209ac0ff89af128a169416584990bf20d6c4c08075017e27e637a89f780a61b2c37449f58b9a17d42d289ae93e7279c4da46c58d8a001a4f8c00713df014c36287ff0dcd27b616589eb8fde27a6407875493cf17b42f5806693cb10444f1c55b09e51c8e32189b2838710ec447884d001a26bc2e682350a66157c2ad8991133e198c4da89ad013a232c446884b0c861fbc36f87230eaa1e8c3e584a3094203a407883c711ee19ac4ad81c313c307d40fb89df800e01d436488030de9070e04e88cb111a212c16585a504f201d437a86cb0d92001c0e181c5039e24b419d80c50585277637a807493b70b9c09d49d981fe12ba4ebc0d3092d) (ReplayFast.packedGroup 6 0x230c3f7880f0f46128c25083b90fe61fd43b88641093a026c04a88ab09c2044c05e840111661a74350834f07160e3c18d868305862cd4313822111b20a6c4574b7d91922dee33188e096f31aa453e4b778bea18ea527ca4f0599201e47088070cc62322403c8e1119a1abc35888dd11b2201c2b284fd10d62094006815511a213ec2e885cb0cee0c6c18b4b758ba216625b9c5c906312dc6435882500192dbe30386a496db181c3614b6b815e0aca36fc6df0f4612822b4c4cb119915962b2856911c22d8633188c90a8e2332539c36b0d3d201e53988068ad32d842b4807b00ee145c290856296d3203c3f14b6781a604f25b2c8e116c719844724b6196c2159647285650cc223822b2c56900f601dc28b85210ac92d862a688cc96bf0c6c2e7868296bb0d3c34f4b2787722c9a5a6c0af16992d5e1a78b570c412d6e06f84ae96b30d3c5abc5f50d3d2d5606682c296a70bec1604b518d522cc25a7c2f701a60bea5a6c395092d2d060ea859a95032a043aa456980b201542b48b410a9a155c2964b41968223322e3c5c706312d2e2638aca9693173c2cc4b4794561e5a51eca3d00e92d1605e82b4968707bc2d24b4191ca15a42a1866711911d663fa87588f9f1fd43e74ae183aa0ac452c8a288dd329d424146db8bee235236cc7ab0f7a1d722b4c5691199086e1e183a50942086c24046d58136025403d886b00b220941ea83b5080115a646188c50a6613f404d80950ad21b6446e86470fde1fc436f86d50f461e64250848107720e541ff88bf0786235236cc07b00ee016402a86d90ad6159c35385308db3196436d88c5118614cc27e8097012a23342b586e911661b64455813505e602bc45788c311a2075415a8ae10ea11b6637488b3017a120c3cb879d0dbe1b643d187c5166622dc17488af094223541dc809b012a0f0c45f83ff11a20e5459fc1d50b391ba656182f105de22dc45588af01d2128c3d187a90dbe1b643cb87d10dd222fc4fd88d08deb0a6c10a46e98136025446a81ef0902169c1ca83b907fd1b6e46680df118a14cc36d8b3d11b91b6e46184fd0a6615ac37488b301be231436d86f511551b6e04b809500aa209436d80f705d6036c09e46db81be231404b809500ee21ac45b810f014e04f417988af167e1d7436d87ab09452cfe16781ef11a91ba604b809500ee21ac3748b3f11ba2b0c08682f102792cfe06f88c5167b1d2c2514b3b917e0e9446846e981be231405786e8967328e43f74b378f5603a41a886db0eba0b3259ac0af017a0afc4594b3381d2128a3a5c74b0f552c9659282b29663026c04c8607165f179431d4b2d85361882595c31b05612ca62a38590964f17d42d14b2594721d22591c5f50d392c8618d8686963f0bbc32b4b1d942a166a58dc5110d092c6635486828ee71aa434046dd8dba1dca58bc4bf11992c5645f8b1389aa2332588c099012a0ba41194b0f87461662586c0e916170d441664b098d6e1a02583c5cf0d0d2c160f785a693d727ac1664b03874e1662580c0af05812bfe26184b9117e0e944614afd86ba0b4257dc4a507b6047205cc1af0172046a364c8030d9127e64fc807495f303a42524af7849e09241c84af581720aca579c0bd09092bc618e838a95df08b42fa8aed83ca1692575c31d05611b9e373805295d302f42414ae7874a1662363ca650b311b1636386c495cb0f0c2504ae38c8602f43fc8ae194ce120a56fc0bd05652b761d2859914c612021a4c42707690d1e1a48061068d2b6e34286830a562ad256cc31508250ebe21983ae95af10cc1da4ad5812e026c46288cd097e164a524c02d006212cc44449f58a3a27d2518c4d70b2507f652481fc9077077416048199032003c00647898fd61e22419c647151220ae52e87f08e97191436d87f883fb216c000882703fa00540098a31159620bc15a874b0daa196439a82eb05e620cc41d882a95970bc432c41fd83fa216a551c1e505b52a763038a1c90770054008883a9503203c3df47a78fea1e9a51cc80f0f4528c626c884a907728e410947b794561efa3b3c6f90fbe1d9a3c5c5e50d011cee1e185a280030004524885a8e73123c16146fd8ffe1eda369c7bb070b01d436986fc8003037c54080e901ce20cc39c882f03fa005400982b500021d4436d879f15120e1239cca951546217c54e884a8e1f1f2c4078784870b20fc265884a800320cc000884b03562b0c4178017002a004c008865915960ba441d882b070a085c39a873b0daa1b6c3a587990f160adc1f1832d08be217c2ca84fd0a42121c41f4385802a004c1c282b70e9e1b6442787c515a10006008801302421c3c36c87890e7220cc00b80150cb22b2c174883b105628c41ef8213042e0a4c1e180009503037c5408842957b055427d4a81909612fc54088630cce2af20fec1fd10952b4e19d86868e7b1b7439e47378fea1cda568c017002a167255ac5ef15692b3e2fb85a2959b17dc2d24acb802e005400886590caa0ba42d5882b10ae213c14d82170b3a2b2655b873494ef1a7c53b86a0958f0a240444ac58772168a561c2e50cb12b063b78abf90121d2a55ec8471577150c2564ab98f0e2ade40487c0956b17c40334ab393d21cca558c1210ff21c463de8710955f2aac3224aad8b5619523b6c755101e1db236bc6d70fe51c563ff871495571fcc3fa87709553)) (q (ReplayFast.packedGroup 6 0x1c0405240758df601d2376c6f900e9014e37880528dd71bac02946d18dda014a003c6d1000d1b3e36780068d9b1b340034a11804a28424f0c02713c11976179865c853b024414e41b1811e06c2061c0130185076600a81d883b700540ed40f3804a03ca0fdc02703f507e601381f8879700a41e543cd80520f321d5c01707550ea600b83a888c7024c2314039802200e201bc011006d119604984648077004401d40c1802603020f1c25703c52fa604c8be89493026c52443af803e0eba56bc01f15ad0f5601883d487a700c41e943d180620f421d9c01f0765010e015804288f7026c23d4475813611d223cc09b08f111de04d847681af006c06b40d98036036206dc01b01b50a9e04c82a68557026415541b7812e06da0ddc097037500fe015803e837b025c0de40418056010250fc031143d04260168108821700b4085410d805a0432087c02d021d037600d80dc8553026415441b9812e06e2101c02f040508160178204840300bc10043b5803e0ed21d8c01f07610ede00f83b697d700740f141df803a077a0f0c01d03c10d2600f834897d309541544be782fe14c45f2c06506992f8e20884f297c318dc227863e97bf104422e4bdd807a04f23fac5c309f11d363fa874c97b7068c1894bd98bce17a40334bd78b9e18825eac9e70d052f4e11e83108de71bcc03a4bd18a9a1a825e7c5a105952f3613c827705951bbe02987b90ddd2f2e31b84310c791d9e3b380748d931b240034bc984e209bc165477d90061df232ec5b109b619725e3c03d02652f1607488f0978717dc4c24bc184ae0c425dfc5f50d492ef61418318977707d42d24bb98b62130c32e4bb7872a16725b4c5570d491f2e5b487ca976716c432d47a38fde203c3d184a28f031ffc3c04baf8a2e1a141bcc4f509e6099c0b8831500cd0dde1bc808306ed2ea61e186431672129a5cfc52b0a52019a598c5250a4e019a597c43d09412c7e031806506892b660d4837a94a7191452985a694ef0b0415e817b01b1292621884749407292453b802d005e01f403f8875146a280c5c085e51631280e3568a0295730d441654aad8b5a2c7a53bcbb316621ab453b8ab904fe183c3568b310d3a15345d98aad175e2ea45974ab996622ecc04485611539283e0f78a0e950f2ae41ef4a4997661ab45568b31093a2a1c2ab86a10d3a29243078089034a2e7a563c02f158d2a1e5d986ad0bca181c58c869f150e0c2456c85cc976b183c1b6869e9767157c50b4bb18546183c31e4bad8036007c24b4aad89862ab2543cb310d5a1a7434f854d0abe158454386570caa131c2618bad05d20dd413f8baf8c6e18f42f78474975b0ab417a8371111f223c0444a878d5a2cc434f869d0abe15842a6831b0b5616b45d48bad06e2022401680311102224c4388ae1150e22125d6c37504fe2cba5d5c4b909292ea63178475085e1a02598c6ad16612e9e1b985610d412e960ea8b9d16812e8e44f8088974306942594b9f87a212ca379c7ff0de52e7652c82b08f6f168c3db85989737006c00f849897331b0c34e47dd8ffe1f72385c07501e61be43ef870a94c71204531859c972f0dac16f4807970612823ccc6a70d3914be270852f0f311fae35686548f3313845c787988f8b0a6c312479991c21d5446a85650136025c02a805909fa230c29888070b26136426a88ab117e0f0c468809b01320e9424087970f321e7440788090fd61f2c3c387c50b460f7c43585f5006a236445785ad0c791e6e3fa879a8f871fd43e14b938b8a13ea3aac4e10a5e2e4c3aa88dd118a015402c84b9097e14c25c9c4e1171e2e4a5cac5cb09f52e4e2b2875511ba238404d809700aa01642988593100f1abc5b14755918a297c3aa8b648ebf1dd43af47558eaa23645a8880697231ac453e48078eaa2364303856511c21a7433288068eab13843aa8b8f8a1a23325c6c5cb062d2e2e2e583188f830d74472475589c214bc461875500aa01644708531097a22fc32187f110121f0443588d097130cb4159486b8ba22b9a3aac565104a21ac3aa84ad020a00323aac75511a92cee1d284868eab22dc59d80df14be23842b284ab0cc2239432287ef1712203c2fa87550d4a0d3c1664807900e22ea5c4c3b914a92cee2b284ac94bf1384297c511119913862b2809b012e015402c88c909c22cec296852f14be1fca5c3c3c3170b12842d18b838d961ea25c0c33b06e91fa63f587e895ab1ad42c94a5f8d56164a270c565119a15f427088c515aa237427e84b5118612f445f8b7f11a11e7e3cf8a5f05652dfe1d28a7594ea1202270c8cd0afa23242b284fd09c2237426584d5118622fc46883a509021e5c40787cb16fe239429b821b11a92dfe34e85f50e7623525bec0e916660d743e8c6d90599138646488cd0afa159427e84e10a6e239459d88c30fa222dc350836b0cd622ea3e8c8c90a6e239429c85350c8e1fc43fb87ef10121fac40787990fa21d543d18483090223545be834f0d4617d45bf849f059216a25bfc8670116208425283c3078e22fc26b88ab016627842d24b7d859a219c0458821093e03a445584d7117e0e5c50885a696f70b3450882ca8def1bdc03a4b3b919223342908b7a966b295432144e1919213843f9c66711c91386466857d0aca13f432387f110121e645be85211186120c240839509c2135c59d44e1815e) (ReplayFast.packedGroup 6 0x85408f838305a134262d584069a0f0f1c1e489de9a0b0d041a1806687031e5c3d089e90e260b341c0811a9a070cf419f8b9f00ce10d43404d01975e145c3428681067a0cfc21a806699ff053427c4cfd817a1e7c2424cfb88e6101267cc4730b2933de1668a05940a1d5a67ac31304b20c62679c32d174933c6191876c903f187c40f864499df065c2c64ced8536188a668ccd10b3133ae5968ab70fc933a63e1859a90c332f42868c7709ea218427c4cc38a421a0434282671986019c218819d8b1616540ce81b6998705dc0bd8cc299cf0dac1884ce5838619ac4ad4ce38cca33860e1895a911f233444749ef839e27ba66fc49d0b4e079416b82db06e6042a66ec4b50921336e0cf810899b30b3413a82ce99af0eec2524cd581620aca648c3ad1921334e00d801f0935115e257845707a133461ca8490999f024c04683e31179333605380d699971adc3424cc98a4214344d44cc7817a284a662c0b70d99177e37785de81471c540514cc38d6a148424d85950b1e1134216865507e211da660cbab092e147c65fc3e5076132f628684948da71b4c29f4cbb88be164a65cc1d5042532de04980910c4532d604b809b0eaa1642658cc4903aa233a656ccb1195932ce00d801f1082148424d4cb1812e026c2b28594995f148424a4cad812e026c2c94cab805200942524ca988c6014c3ca4ca7874e174c61a4ca598062682139c27304ee0852651c1e90b49328621383b0993f13d464ecc770931326e1e183dc99331b943754c8b99160f7264bc13f09f532560578a1299270eec2504c91896e1242647c5170929323621384f88bbf1f642ef4c8b94721e12644c5dd13ed321e33c84f2990b0c7460d4c83975631dc27a4c7b98f613ca640c31b160d31fe01a83de98fb068c0564c7b834613e263cc6ed0e4131de0b780a901ad2bd632380bd0fe22afc6124325864a2bd263ac5dd101d31ce0f789ed93da1912638c42508e931be1d083e2831b22cc00587de81470634051814298db06440c4811e98d7142436887b29427284c15942478382091c11b4c69813e128a000c0130022000408e4c67838e27c25b5cb6b0929319622284a098b31bcc62c89dc98c70e9c4fc4c61926617dc4984c5f8176048262ec3a507bd316e05d80b318b31b9c1cd86c898af19a44db4c55817e02dc37386eb0d8a314e37281e918a300e41094c4f8f3e120a626c4c7182d312e1d28484989302340488216988f09cc13b8210988b02dc374439b87361202621c3a50b3d31061928c3f817e0aca61ec00b005d30ee01a8214987300d41f14c3783aa29fa61ac1d50b3d0de634283790d012ebe28b86850d02099c5cd8baf186a05ec033831509f202a45f64c358a2e125424c84cf186710d41d84c3189fe3012542ca85180530be2f080530fb530b625c86549857234c44a89f8969b075455b8abf0b3a2d3415a4c2981fe12b2613c1ed03d2277a612c31d0565308e22f863a984303fc16c4c1f83a20ac260ec2b306361a22296c17f0a59306e14d83889833134c60bc2eb0cb1305638186ea9827108c3734c1186a22542595cb2b0d05303e1758c0d89b61962464c8c900161e4a3b6c29b0ed9302e32389a6981319a433589aa980f173c3404c05874e1202601c31d10913006334866712b12ffe4db899f0a6e26425fec23b0b992fee1a8832307112fe607484a697ef068c0ac4bf5806a085a5f9c031005a12ba5f8c1a702192fbe22b83d497db068c0ab4be9923e27245828950914f116c30a80830acd228e00e801b0581227e040807d0acd226e33288978cc2259a449c1a70215222e1d683fe9113069c0874043812a010a438c94710e22482442c8f501d2250a440c49702fa124243ec10505b121e6331866512b121d6031815690e30754517486d819a21a616082bf04c6077a430c40f09d60ec4248484983aa0ac240ec35107111db61a881ef05961db41c4480f83a6166a006c859001920264228808900b21044024803906a200a400c86110011ffe42e87fe8ffb21943fe47ed907a1fb23efc8310fbd1ef641487bc8f7321543dc47b190a21ec23d7c82d0f5d1eae41c87aa8f2721243c94089904a02223b5c8230ed500ae00c802a8043206c01041e3803a078a13dc27b17d1010e00c8042807f006401f40418032010201cc08d007100de04680368077023401d4039804600e201bc023006d00ee011803a81132074044400b80160222006c89b00192026444800c900b2214006480390f20032400c8a300191ffe44f800c8ffb229c00647ed910200323efc87500191ef6436800c8f73225c00647b1912600323d7c87100191eae43e800c8f27222c006476b90d2003203fc07f001901f603e800c806300c4006402f805e0032015c02b00190086010800c81030204006402d805a0032029c76b00a501d63dc8074800f1ee400346ed8fbe1bb2368c7df0da11b3e3ef86ce8f1b1f7c3c946cd8fda1b32394c7ed0e511c263f687088e071fb438146e58fda1b92336c8030cd91dee40187b08ef3200c3c6472790061c9a37fc7ff0dfd1cfe3ff873e8e571ffc39547078ffe1c1a1c9c8090725029640480a48ec720243b14775901e1eba378c7750de11c4e3ba87128df31ef437c47018f7a1eaa336c8010cd91bfe3fe866c8df7201433643938ef20e4a37cc77b0725029637f80a48de3))) (q (q (ReplayFast.packedGroup 6 0x1fbc40689e914ba0d743fd86dd1abe0b3407880ef05961fdc3c483811046206c0078bc9179a07c41c786930362127c38d871d0d8a27dc4288d7b07353206004866110020ab441a835d1b2a210400487ff0c8e1fbc4f482cd01be006c1c088290032170c2c3813305ee081c2be80f10ff61b7440687f70f121fa43f88a5d09ae20f435b800d1aca365c14a8c811ab1365e6af88231036003c4ee86f30dc21c6c01b81b107160ca4637c9f71ac231ba2e1c2ad070220a424e8d8f05ee00242e187fe95e32ce457245c3840e36544208835093a0e0441488231036006c00c800f0012191c3f887ef0ff62adc52e8abf101a27a451c86dd1b2e170c09a80df021e366466c82cf094612940c1831b08860acc15886f7016e06fc3978d0703f5170e41a800903562bc42e187aa95e30d4457845c3870220a40d981ab106a016c00485c306360e2c1a7835d10ca1aac6cd8159063236743518d21850e34826cec55101120a1c34f4d9b8d5614442a3868109e616f435145c3870220a40d981ab1b2a210441a805b0012366c1c582cd0596357c1c7832901de03c45e48d9d1b3e0c4c1888159163614442bc84f30b861a1a6cfc8651b36208c40d805b001e00241be8285062e056458d85110d6e1a1c00685cf1aca27744288b0313ed3676411881b00b6003c00486ab0d0a2c6c27e815906260db4044843b18b207d43dc4d9b906a016c004834f06ba0c4c43281590d562c6a6cbc6470ff61b743f789e9070220a4156805d00b6006c00c800910020d341968d991b2e04d26ccc835093a002406f810f033e0b340d2835106261eaa6cbc381105220d402d8009035606cc1c5834f06a20d743d5886506260c440ac85470d4a1a84143858317c602226cac381105213345d64d8f803600640048139027a1f460cc810e87031f4400483810ffe363c4008d8b100a13f45cd4d93803e006c25a84929b23150c55d84b3097a0ee462e883c9b1f002441a83810ffe21343e884fd1b1e0cac194831b1046206c00d800f0d0a1aac432835d0c8a1fc43f78a5d157e27a416682cb01d203844048d0f108202f415a81bf10a2121420f8d169b1f00246638b9b10091f4600483810ffe1f4457188409b170cb466347d1909a002400f801b0fa21e4c28684988fa320d43e8835d10ca00241a887ab069e213408882ad1b16139c426800900b615442a98bf70112363611f83188fa3213441a8d8f0cce21946c6854d108a03a43e84d8f909a00242998d8d10ca14dc40484b517593636426800902220ab46c5ccb31b03198c4004cb388fa017402d852119661aac342869d068a06f4350859106da0dbc227c44f01110e061c0884c890f2fdc044828706310e0641a8009090e21140748d810d6a35b405e8381164a1e7c1598afb0a6613f43a887ed0e22135408d81ab0b1d0e0624388451b0235b405e883501d2361c1c08d669b0320d4243884501d20024400832d1b02132c26a8841107a2bee05e8cfd05661d243a88a390e222bea6c0c00910020cb400d8d8109fa1e7c4028cbd1b13198c3c9479f817a1e7c5744d81865a20d4243884501d2007c00d849b108202f459282b30a661d243a889e90e220b3408d835d03562194357858e890f12fc5d68841090e13f405e8d87056636044284d8780120c6c19688010d6a1a126c0c4bf175a210424384fd02220ab4004874f140e361c6c088009b0f1d3c50381110d6a196432a82f50b6220f41d28c07980e1662243c009090e200419684bf022202f4159874f140e36066968d809b0b16ac6bb4d838ba219da6c0c32d055a002432c865505ea34742d8800d10a221ac41e4487897e044415686b51ada196432a80bd05ea16c4428883d074a121c3ce87a1140e1d4c2cc8b5f056535fe0ea8a289afb07444fb4d7b8746106c1ee4d798c8e2ce42524d77803e006423984bd080d35d600f801b1ae7145c24c47658da21d926b8c009100a13346594d6f89722eb26b6c009100a132c65947838f060f323e8c7d1166535ae4f482ce96e7054c5b984f69ad300ec08e4a97952e191269fc0df01fe34fa612c0bd1849359e27e84829acb17f429d869282c70e3c0b183889ac71aac34e4d618832106c2404d5f9aba0e2c0b28161090535760b581670905356e26284ac990332041c44d59852a2f343104d578a8e1a826aac9f7032627726a9c1d706520ac26a8c6b11099353e1ae82ca9a9b10043f64d4b88fe0ad26a4c6470ffd351e0ea8b1c9a8b154450b4d438aa602226a0c1ab026534fe25188449a7b183c306808896ef07bc16587570eb62adc54987890d96166410a83e30b4a173c148845f16ed34ee09e813901fa06e269cc6b5109934de02e8019003a08bc119827d055134d600485ad167e1eba699c4fd0d0934c617986589a5f0a6c1084cf38ba233ca696c6af1a5719844324d29865a19da693c4bf109934962c8864d0b19347668e8850903b0a6c40e4d238a6e2192592c0bd164a2cca674c1d5053633a43b883889a4318440444d1f8ba2003268ec0090b5a16ac3d78ae11079346e4fe81d7039e02fc68cc3a71a2f0e7c4f84d1588a613e2689c1a106e934461a785738c261a7a0dec1bd036e15cc0cd86a08bbb177419786769a1f12d424a4d0d81a60afa685c31b05852e0e25287139706169a1c1c1ef01d20f0c01a8af90f521eb454987130ebe) (ReplayFast.packedGroup 6 0x2dcc41a80091a3a1ffc32387fb0dba349c1c4824d07161fbc4f487f70f12049c418801b003a354469983a3083a0f8c106882d05820bb43de8117059934ce0048d1d0ffe349c6a88b730c8e1fec36e838b071234cc6a188049aa320d40048d1d0ffe191c3f789e916e60b2a6a1c823001e350c4fb874700360074093883105820e5c68e83bb04de0a7410382fb1a9313344264d43877606bc42684cd105134ce0048d1d16fe1ffa693c1271a1720c400d801d1a152fde55b886a872f21541dd80091a3a1ffc32587f114ba213441a812710622dcc3f789e9059a006c00e82c105860c6c3fd86dd07120a6c41682ed0f7a03a440484b510820e2c08984bd107a03840d78299059607d40048d1d0ffe208c40d800f0dd2121420f839713e12dce0938831003600746858b7310b220d41ae8865069e181c6a8869e96e7002468e87ff106a049c41883510f56319c40086470fe22a341ae8865069e349c27e86630f2621345fb86a50c22184c5b980889a4f360c4284d218a221e2a68ec0090776347469388089a3b00243dc81271062006c00e82c105e21ef417787af077620d442684d5070620f2640c533153931e60a984f498cf006c00e8c1f86760b0a412c7bd01d20b42243c55101110eee426883507760d744328009090e1aac3588801001a20942e88850904b002441287ff0c8e1fc454687f70d96049c418801b003a0b0c18d87e9106a0d74432835b06b20d3c411881b001e19dc5fb84fd0d4a334c2fa8841103e18843dc85070a0a0a642d189f7087a2772243c3bb106a0d742438864904b20d41ae88650d5e121a36bc5511a850eee09388310036002400e83bb0eae1d6c3ac875f156e297436587710ff6191c42e82c105860bbc178831b0f5e1ef41c5838905260a6c14b81ad035e216442688250d721ee442885a7154e1b5c4024aa79046206c00785a70b4a11144ee89f7074e1664527c42309011b5e00487b91ade21141e186550b561fb21ddc009149e1dc436b8d49106a0b2c09383bb1061293e41a82cb149e209442e4a4f906a0b3406f81271062006c00c8009003a0b0c18d838b035604d432587bd0fe203a40898a5d101221345d68841149e200419d883900122aec3358792949f2134004880911122aec3c948898a02120a412c127106220d41ddc01b0012007416082ef07761eba378c329183d15fe19482b1089f09241c44381816e1bc20e5c31b0625049e426805d00b60ab4093834d089e219400481cb101215341c08829104a15fc41a8009069e0d443d583111a421a92412c4c1003600640d980fd026915fe00481cb1012113c432854d024e20041c08829098220d441286630f262aec25580df01fa0b343af87fb0afe1a7450f8bd08aff191c357885c889f00242c381278012072c404812710ca113c2a1857e8b872a9c1c5444f906a049c432835d070220a400481cb1012130422786b50ffe19143f789e9059a037c256444f906a049c432835d070220a400481cb1012130422780df059a1d6c3af86cb0ff612ac1dc87b91a92002432c82f3160a1eba227c381105200240e58809098212b21d0c28d06f9049e1c088290012072c40484c1106a1534355869d0d42121c14683a10ffe170c444812701fa113c2c948898982209400d8019026a12c40d98a1e8b8720d41c088290012072c40484c10036006409c856d81be293a1d0c009144e0bcc2e187ae83970e044148835001212740e584d91b1e0bcc3d783a110ca1abc24385c3070220a40e58009093a13646c782f30742219435786551b2a210400f801b0032222409a856d0aee2fbc6c383ff1a3a16da243c83500b600241a783510d421a7c3d585510aa6151c2434bf780b600242a885530a8e2fdc04487930cd61eac38fc23f06da0c622e1c6af0d3a17d45078854874300241d085878cc220021d0c009074215fe33387928743072c41a835d00120e04414849d09b2363c17987af07420b2c1ddc1ef10a90e862888d870eae2afc15881d510a107c61968388839736544208835070220a400487ff0b86135c41e81f110ca19243f887ef0ff62afc4f486dd187e07440e5835917920e3c0d8871d0e3e1b941dd41d186b603c416641cb906a365442080090ffe0e0441485c309ae19243f88abf187e1fbc51c87f70f1220f415688231036006c00c81cb0dc627741df84a1094a10fc06f80ef07ba0f841d08397006e081c17b81330b0e15fc0e882b106360cb4342880083a3208c40d800f03a2319a0e5c8351b2a210400487ff070220a42e184d703e2219432487f1157e30fc3f78a390fee1e2441e88231036003c1dd86e10dca1bcc1df84a1094a10fc07783dd07420e5c37586c90652072c1584c3f865630fa1ddc6490fe22974411800f00120eec18d832d065220044fb86ab1a6531be358869c877719243f887f7157e1e2415982b1016e208c40d800f07761b240e381cb006e31ba1ddc823001e0e5c1dd848107ba0f7c20d8d7d006d07c61c088290b86135c41e8d95108200243ff88351046206c1ae86470fe21fbc3fd8a5d13d228e436e82cd1abe03c46408d9703e20e2c1c481b1179231e20f8c8350c8e1fbc51c8d9700121fc44f48a5d06ba1fec36e8d5f059a03c433088011046206c007831b065207c44ee89f71a670e8469984809b2f14ec1df84a083e30ca441a86470fe2)) (q (ReplayFast.packedGroup 6 0x1ebc00e885101c20ab40ea82d105d635bc3de8841017a072c15b42d185a22ef410042bb81c2020c0838396855f041c16f408981ce038c683405f8a221a0202ec3990b39007600d801d00ba20f41578d2680bb002436b87ff178e022469b87af0c961fdc3f487ef14720aec432838d108a350c004800d0536007c00c805f0802100c22f862519da173c2fa805d154611e42c2869e80bb038402e8087089a112435285cd06d609021c6c01f00320e346998402871b038400483b9079e2a8c3dc82d703ca294a15dc0090dae1ffc5e38089001a34dc3d7864b0fee1fa436582bb003e0064200845f19da17dc42a42bb87722b3c42a4089857620e400488a30fbe0c7436b87ff10a2121c42080e1055e1fb41c68b390c860b6416b87f1157e300c159882d017a07fc0448828967320e400488a30fbe0c745e386d70ffe214400c801d069e191c61b87fb105a1b74119829107112a8e5a980e0871b2f1c00486d70ffe007c00c846908020ee41e788450f72191c59c8aa285772f1c00d8009003a34d415d87df1a82202415787ed1aee2132157cbc700121b5c3ff84871082214400c801d074a192c3f887fb156e1b74621882d045e08cc3dc8291145234b405e82af10520e345c14d4180121b5c3ff86470fde28e46a0883d0f720f0c5514d4180121b5c3ff86470fde28e45e38d411a870ee455188549a83007c00c840108e62132551c0e1094a294c06f8aa29937214422f8473107a0e9464d4d358636038469a8d4110ca0dac35482d90d3e1a840d38d3c9a83002463387df178e1b5c3ff8851090e2104411881b0032003c00e86470fe21fdc3fd8ab7157e1b2c36e884d0d6e17946a1883d188620b4117823310aa079414885a51a82180452983891452180c3de83bd06c2073c37b8cd50d99350e00f801908e635dc200863508b20f5269fc537094534d600d801d00ba016c160834c978f006c00e8bc71a4d022607d80889a5719c453a4bc780121b5c3ff864b0fee1e2454987f1157e297455b8851090e210440d800f178e2164695882d0b5e20f43dc83a50b3228a412881cf1a5a02dc05e80bf1a6a1074211839b07c61b1437080369a6b208c40d800f13ee1b9c37186c5006e0ef41ef4d2d94ba1212695c8510012075462187b90b3a0e9c66fc39f10a20754411881b001e0ad437880bd18a9310e6bf8850978f1b5c30b85b50c2e002436b87ff0c961fbc51c87f70d96121c42080e10f7216cc5e38d4305ae038400481e503fe169456685f510ca1a9429981a71a7e02242af8892978f002430b87b90ff61b743fb86cb01c2017400d8019003a0d3c621822903ca0b54566886506d620e418e8cc7071620a40d58bc68daf2144243884101c2002445187df109a1b5c40086b50cb2195c26c84d5097e1ef441e8845017a0e9424287970f3a28ac5038d35001a1ee41e18cdf159e219236bc84d1a561abc6c480e106d61a7c16b86a105161b5a243c4871aa22134004847d1ada34b44004d518cb2132c4264d4989961abc32c4487801221342438d931a4714846a844878012352424388011a4634ac070836b1b13199441c4d2380121ffc32387f70d960384330886505b20b5c44981e50d4a17d42d287b8890f00243ff88a3108a191c3f78a39109a35240708d750f26121c16c80df1126128c6598d22890f00246ba879301c2199c432837319660dc42434d7d86d61eaa6b8c6a90d4135266a4800908fa016c00d8019027a04e46698199037235c46a8c50d1b1220026a6c32d024d2e0e07082d905ae037c07f81e5108a0f0c5c14d4385b203826a0c7fb0dba1fdc36580e1003e0064004801d046608bc14882a303ca169c1dc838d05b203fc07d884501120f0c2358d4c871b038400d8019069e0b546a0838c9a4f0b044184d1d8c22156c3524c4384fe0aa2609c6a50c521a825b9c0ff09822aea5a9c37106e60222587c1b70b251e861c486dd0f4120d61448200904b192c3a3c7f70fd22cb21ddc1e505bd0e5e10082de85a3038416b82df01fe0bf208bc275022d049e0df82b0822f09bc1c440e190a2002468e87ff072e21645b98835024e20c400c801d0c8e1fbc3fd89e90dba349c1c48291022e1fb46a1884501c216bc3a3823303ca0bb441240e196e6002468e87ff0776191c3fd86dd1a4e0e2c08b87ed1a8621143f789e901c20e245a9824d14721fc452e87af161e0a4c4208c4305a220a426b884c85a32dcc41a88231036003c07481ad16660b44252844303ce1bcc6098c589a870eec699c4bd109903865b9883500120eec16680e101de20a426288089887002468e87ff0c8e1fec36e87f114ba2dcc6af4b538012045c3f68b731a3a1ffc32387fb0dba349c1c482910fe22adc1cb88591aa207943a387af0412166a587cd1d0776049c418801b003a13445a94747803200742d7822c822f002468e87ff0c8e1fc455b811718862c3c3a34c43801234743ff8d27022e2dcc32387fb0dba0e243f88ab70492166a3a3cb73001234743ff86470ff61b746938389022e3544137838b0fe22adc1cb8823001e34cc0b289f70e8e350c14e88410412310a08bc0091a3a1ffc5b988350c8e1fbc4f482cb1046045c211800f16e6002468e87ff0c8e1fec36e8d27071209341c5816513ee1e443a387f70f120e5c1378d43053a210410683a507c60f7c21e8464822f) (q (ReplayFast.packedGroup 6 0x3861998a7e80b7067c085401d874a29946bf40198d6a003e26a865480130024070801d00320b843ef82e90ffe0b9c3de805b1082214432187f1157e02f408a8cc7063a1eac61f8d8b023a20243748d2d0012200407088511046003c1d386d10f662134285866710ca15341b586ab0d410476428800901c2007400c82e10fbe0ba43ff86430fe22afc17387bd00b6210405e81150ff61b743fc87110fde28e43fb86cb14ba081c411881b001e28fc24283a7074a0e7c15a81cf023a0cac6af80b9035e33541c880e70d9209c44ee411d9046206c00786e713ee1b1437180e31ad1045619481d7056d016e02d884c81130f44259405b8012038400e801905d21ffc32187ef14721fdc36587f1157e0b843ef82e70f7a081c16388231036003c02d8d9319a62114264883d0786294c2d1827701121e4c6ba8801065a335409381f90e5a1cc43648cd7147e2b940c98074811300243ef80e1058e208c40d8a3b15ca14cc29b853910ca1bdc659872f100235340fc405b8012348a00fc0df05bd006600c884c80371d9c1b240198012016c3c98019100a002400f801b093214846c0401990a200243d7801d01c2022400c87c70f92281c53387530fee192c42e82e505d61f7c3de81d5017a2ba415b84fd1b0d022600e80e100121cd454987f70c96217417282eb0fbe1ef405e86d6803321440e5884500121ebc00e80e101121ef400c81d5039220c417287ff0c861fc43fb87ef0ff21fec52e86cb14721c4436e8a3f03d2045452985a5023a22244008c6708990476411881b001e02cc683829304f2085408c838e822b21440e481d31046206c00781ed04162774379811d0176316c27f89f68033002404487bd10a2072c42287af003a0384411881b001e1674514839f0fda045442e82e509aa1f7c00c80bd08be11cc36b800d0f4a1f343f2829b147e07a41088623184e168407184a4822b214400487af0b3a0e7c1d3859b0b9e28a404487bd03962114411881b001e190c3f887f70fde29743658a39147e07a410685a5052e0454623848313ba140c4fb420d8396211432187ef147207a400487af0fee1b2c51f87e90fe22974411881b001e07b461386f30166038c3c78483111234fc252846309fa200443285a119da1dcc42c41e981ce07a208ac0bb0426084408a820f03d314e4251408990a200243d7801d01c20bac17187ff0fbe190c6a381d50fe216745148abf0e8d016e42880090f5e007407082bb1082016c17582e30ffe1f7c3218d4703aa1fc43fb8ab7157e2a4c2ce8a290e8d016e0e5884510a2139c00487af003a03843de805b05ca1ffc32187f10fee1fbc55b8a5d15261e243658a39147e102c0f485a50bea08340738417011207242cd82130422173c08a82910536083c24188590a0e326c31d86b71001105e2fa86030bf6219442c854718dd083642880090f5e0074070805b05ca1ffc32187f71526139c3de81e9052e072c42286cb0b4a17d420587ef147228fc3fd86dd0ff21c443f88a5d156e128c299820d082e06bc55386030bf621946378858852f0a5c0e98210882f072c422885100121ebc411881b001e046c08f80bb0166083c1c7821104f20724683420f90a2208c40d800f052e0a4c1078c630b39083629980e1001206b429e819510ca0e2c35284871af907a620581cb108a00243d786430fee1b2c3f78a39147e1fec36e87f90e222a4c3f88a5d156e07b40f480890946105c0d68195023e08341c7441783da07a404488511046206c00789dd1a0e1dec0598483090a047408d83a7041606bc2858c890b350226411881b001e0222205c1cb108a214400487af0c861fdc36587ef147228fc3f88ab70ff2208c40d800f094a294c07380e303da309c4ee839f0df21de42cc8417081504764288485073e208c40d800f023a048407380e3035e309c109821503a60a4c553405b80121ef40e588450f5e007442887df05fa02f436b8787071a1fb426a805a871b0f0c1d28c7e80b700243d787df0f7a02f436b87e50f0e007417e81cb108a21441c6800d0536006422f86230c4a17d42fb85d110ca20042a387988033016c00f8019080e0ffc32783d517de0214587438d803e006464d8d08857714345cd41cb8012007407081cb05762194426854316e61c341c68c670b0d1c3600487bd0f5e1f7c17e8d6f097e210425684ab017a037c1dc86d70e1a1f3408e8acf006a21646c287ec8e8f108466f46d790a216160ea8a6a8577072c1c680e100121ebc1b5855705761a8435285f51a7a0034426885100121abc35587ff1002190c2e88746871b20e433488650012007407087af03961b5c41882e50ffe0b8c3de88510c860e3442087f70d961e2402d85570b0a213425e883d006a364416981070d42055c2be84f48daf20e44288c03157e1fc4325885d0012121c6b7884115c21fb4261801d0e9e1b2c2c2866910c916160708557095612b41dc82d3177e168a243c31d1a15072e0048793039611363358838871b2eb425a884c85a30c745d241cb80121e4c07081cb06d6199c43241cb80121e4c02d82bb02b20e340e582d11061072e00487af10a2072c52c8b40871b002402d82bb02b21e4c00e80e10b9e0e343ef81cb0ea22afc53387f10c9621741758d6f0f7a210405e88890906200427e8d390d010e36004879305a3319c6c041cb8012) (ReplayFast.packedGroup 6 0x222070c38d11ba190c3f880e1157e297457780bd13e516ee28285db0b7527ce1c688dd0c861fc452e8abf01c22bbc05f87f71526219c045882115e20e941cf844d13e631544574af1956e0e3446e8d2b0b312bbe433808b10420adc24184850a0e141468b4a6f80f601e403b834b031a015c5f589f116e220a424c80a909ea17fa4f8c8d1071a237446a86430fee1b2c3f88ab70136026404a8059072a0ec42cc859d07e6173c2e881d511b222bc577863886970e3446e86430fe229745b8805913e20d2c24c86d58daa0ec21a5cb7111a20e3446e88d50c861fc452e89f1105219bc03c807700ae015403d805911860ed453781df069529be1c688dd0c861fc452e89f1105219bc03c807700ae015403d89f3038a0d2e161834b141617fa4f9c38d11ba190c3fb86cb0fe22adc04d8099012a2a9458e8a2911b2173c45f85af08022c9c31c49f1905201e403b807b015e02a406684f511862224464482996c22d8a3f9ca6f18cd1b5e57886428dab132446645ff8cc623222ddcb7100f201dc03d86770cc6199418d88c9117605542b4cb8d09f114be50a8598871b234462885690bfe236462888c3071a22fc26185ab0da90e362ff88d90b7616b44578c510c9a0e9446a809b013214bc31d85cf0b321f1c52288cd097e1364462838d115514be2dd8c510c9a23542fa88cd0a5e026c04b84bf0b2223142998b868b7717fc46c809b01321b5c2dd8c6f0c7d1b5e04d809918de18f22ffc52f00b21fcc45986d7076217fc4618499019a2dc22ffc5ff11c2174433088e50dae22fc297807900ee01ec5b28add119a140441488c88daf2c4c62845ff91aa27c43f988b318a214bc04b809500f201dc03d805916ca1a0434285cf0b7e16ec19d857713e623943cc869f0a660dd42ff82e50ac6195c27c80ab015204cc5cd8c890dad27ce3f988b30a5e2d94342833b0cd222ea4f8cb1718a11fce628852f0132025402b82ad162a1fcc5f584c309722bfc45f88c30b32167443585cf03aa238445786810ca2193411947f3962a314402c8c4b117e0ec43f989f111c221ac2b488c293e314bc5b286808fe7015c1568beb18a214bc03c807700f6173c2df859916820e9445788c313e2134c24c820518ee2c4427c89f30fe62322625cc510a5e133c36a85b10c9a22bc5a085cf0ba21a044704b1598a22c546288c4b115613644664c4b80b214bc6288c4b1912230c1d287c714ce2bca644c4cf07621262625c7c714ce31442b48055055a322445f80af1896230a644c4db099e0372637c6b9119931466288b65919a1ad43578b6498cf1b6c33488bb16e201e403b807b0d26199c1a788c902aa2e2c27c4c5b82aa13e2628ccad1199311e51c8ae48bff132c26a85ff118622fc1e183a509421664621cab70f4917fe462854d19690d8e1b185ff0d2530f651c8d9697e70c343434bd9827a04ec053810e97ab026c04b8533178f16344664b8f971e13825dec0d309292eb61ea8404973f16b417486568dc30cec18841c98fde27a416780ef01d20b2c0c887f70d962a4c2d283c3179a341c37981c90dc231425cdc2db106a0b625c1c2bd06730cdc19c80668fc30e143f04b7386da184c3524b539456168a59cc2ef05e200fa598c43702fe019a594cb0f0a4e213441c833d0d052c3e3428681067e20e256dc82d06861a1255ac4730992162a553c8b70016200a551c9651572253a2cfc017002a167a2efcabf151a29741968d2913fa29fc6958c3f04a2113421085de94ef345427a4a6b9156002c3de4a6593ea0b2c16681ef01d223ea52cc90512622484499876d124527d63bb899493e7079446888d50b6222fc32989f30a5e19342d6805700b217cc342821911a216c445f865300f21a7c4fa820500ae01541b5834493eb173c16080af16e2033446183a50d8d27ce2e785f50b4a1f3455b8599074a230c6a488cc93e3026404a822d0ca608a24f7c29913f103860eb80e08013002468049e78012340a451c0091a09227e0048bd490cb0024661437980120de242ec009187901fe004807e90b3002444f407d801201f2016c009005902060048080805f00240174031801200c242ac00917e521460048b9e909b0024598484580122f62420c00914ed20f60048ada9073002455a4831801227d2033c00900cd20b600489e6905700244f948298136025c59448239a36120a40dc4d102691de621384128553097c154474782e2055a37cc257048115de2bb86f90ffe191400487b116e2279c1a185eb0bda1794018802b01021fc452e874709fa14ac598817d100a0ed423c82bf0586077c110848108020e943f6474780122dc43a389e68aef1be43ff85e5001a1ff43228767001215dc40185cf0bca0034017802d0fee1fa45968a690f5d15de00487fd16e2279c03e807f058e0df433487ab0cce15dc550474786861d1c34247678bee1ee23a3c6ab14011c3615f82c305de077a37cc0090bda2dc44f383430df21a145988a008df31ad450046d78b6213722d0c53d06c21a4a2bbc14d0f25121e3558680889b0e9c1cf89ee882f129422184a2881707b462385a48667039c251818b0235074e0e981c913e10aee0ea82b4856f073c15a42978b56003a149c82b0909007605e801c84e3153454e420f8aee0ffa106c5ad1465002600488548417110423141cb8d521a7a08ec6ab0d3d))))) (q (q (q (ReplayFast.packedGroup 6 0x31562a5854f031931460d280ac84472eb402a8223007d312e07488e8985711dc2c54c27897e12aa5eac3a5178f0f0c3db4b8f92c225746798908971b25740ea890890e321c44834b8192460c8c52c4b71834a0dd25b2c4fb09e605cc0ab4b6380c214c25b0c9610ba225725abc6651a52248a5a8c0ab02ad2bf602a86a115fa1a72593c055001600b2224c9810a02267a212c449084a11e258bc1ff05ad2c5601e8138962705ec1a64b1185d208022b9c3710ae52c262af8a98940b28144ff4b0780aa002c4004aff8806101421683b495fb069450f4af18d5e1a72577c28b10b92b1e08384ac90bb015442e4ab380aa05bc03341d3802a074a226c015089929be0148d0694bf009c6134a0f90a630aa4f9c4b5195d27c6141824093df11441e848e58156336a470c05500161ee202dc0ab00b5237606380ac91b3015456348d5865a0ac2468c35d0eed23361968a7e918b0dac16b48c381fe0b8c16d407b80f62e6a45fc0d311770bb416048b789a61d96179865a866b1d9419a48b3958a0ffa457c4d1092922ae05782c490cf2adc2cd40bb81761ba2414c1bf0b351f863f0860484270b3c559821290430e9c53a47f385c60af23e0c5d50dcd1eee1ae8a0e8db70d3c16f44e182ca0e2a21fc29513dd0e362ec82990c41087606081b1031631a20b5ca3506f9022e05e832d140a022a070c3850f76150204dc0e70a7a128a04cc44718c9025e14d8bf4812b10fc223861e81170d744ff407996ae0e2203bc29b0721016619d8b0680ab015446a4057874a294202ac8cd11a20e3446e8057118601e432187ef101a1fc455b807700b201544708a5f097a22fc57385cf0d02121c35b80e080f301dc02c838d11ba01544708a5f00f22334656854d0d6e23943f988d880f70b04053884080ef14cc02c88d1071a237402b88c300aa238452f807b0c861fc43fb87fb156e1b2c36e8077117e2b9c2e7868706360f4425984ab012a022c5b885a30b4a0ef41e084e0812b016402b838d00f613944f98b70811701544708a5f0d021adc24388d90db6239203cc05511c2297c04d8097178d01de02c805511c2297c5ea84bd11990166468838d11ba015c46188670116208446286430fe21fdc3f78ab714ba1e243658a39147e016445f8a2915ce0e941e18ae504a2120424285a30b4e12946bd816904ee355202cc07b07aa0e3446e8057118a190c3f78a3900b20ed402a88e114be026c04a807900ee10041ff809901be128c299816b16e2232405584f482d7128c299805511c2297c04d80971a7e233447286ab0b210266468838d11ba015c46188c50c861fec36e87f70d961fc452e805511c2297c0458821043a02642e78687063605ac459833b117620a46af8389049a1f042408a5108461bac02987290fb617842dd829b0b4a06fc0ec47c1813201544708a5f0b9e1a1c18d838d11ba015c46186430ff61b7419d88bb10520e2412687f114ba357c3e04829869e0d4416f88b68f83015c46188d1074e01544708a5f0b9e1a1c19d88bb0d020e3404b80950116208402987db0cd2178447286170d562dc42da84df05da0314099416b80aa238452f85cf0d0e0c6c1c688dd02d629fa3aac24d071105ae468838d11ba015c46186430fe229742cb8485017a22ac26b88cc813323441c688dd00ae230c32187fb0dba1fc455f8a5d156e219c045807900ee208403d85990b360e9c1cf8b71013a1d5416f88b701320634411844d08fe05ac159409991a22dc404e81c5071a237402b88c30c861fec36e87f114ba015447088670116208404c88af0b6a074c5a887c11abd02661c688dd00ae231432187f70d961fbc51c8a3f13d201544708a5f0136026404b80950116208411482ed1156137c59980e90a66164435588e50a7a278457e475591a22dc404e81c500ae230c1cf83a710ce022c410834f105222cc3aa88af1abe074a3aac099012a01e403b822905c21d541be4829869e015c46188d110ce022c4108d5f08991d5602b805511c2297c1c6807900ee0b841768b8109be0cce3558684843b23441c688dd00ae230c32187f70d961fbc51c8a3f0ff61b743fc87110fe2297455b805511c2297c433808b00f220840f285a5040208142d78219043a236416c85fb069e2dc46af809d0b76166c1998599089a0b044594333813a234402b88c31abe219c0458821015e120c242841f089a22cc06282bd11560c6c19989ef071116ee2e7861b0d0e0c6c1c44057871a2374468805511c2297c03c807700f6015c1ca85bb092a02bc5b880cd031a19143f88ab7157e16642e7868706360aca36ac2df043a0b622ddc0590daa015e46685bb071a237402a88e114be124424c88d50c861fbc51c87f70d96015c5b880cd17d6031c45580a70132025426484b5117e23141e185a715f2079445b822d05fa0b6a2ddc05511c2297c248838d119a13242d985658bca2c22070c0e111b1138604e808b104203e408288ab116e27841ad81ad0715038663388e480ab03843aa85bb1186016402a866f0a620e3446e849d09c2159427e809b012a01ec46883b514ea0e9445f83d516e20ffc2be86610cca239445d869d02aa2e4a2ddcb8f01c10d2e0aa831681c320a404b809b178e0e3446e807900ee015c03d88d111aa2dc4321809d0fe22a341a5818d17d627c453788c30b7603824f9c4c501f2) (ReplayFast.packedGroup 6 0xe542e2869d1c2a281c3fb86450ffe1abc4474e1599a216742e881c51b7600326e9c2210692316c2798e3f0d36374c70a85869c7f173418784f897c72f8c00542218442336c1bd8e3f19b608844f288271c83151c447482789e613d46508e0b07e61252110ce3f19b60e54043828504fe38f4650840f00fe0fcc1f283f11662125470580cd014e032c27a8a371c82159c11085b103c2067435a88268443125406680af04421a1c18d8e499c92392e4b1866913a5392672386450fe22afc33482b31245391e5098938844308841bb4e4593a6390e33089d08443029c066827f050a0a2416d882704420bf2720c0cd166209fc142834f06e21a643408827038a07842d88e41137a167455b8df89c8329444ae8665137d38fe1a48e0d1c7a21d4279845b076a01946914875869221d427c4e3d851a2ff46914e3b8016114c62d4e398c8a274a71bc9651c6b19a44ea49f5928227d44874827819a032c1a3826900cd000600088269c67255c59988ec95eb2bd449b4e31810e0dd2717c4b910a92e365c689229c5b002c42a4e2b895a12ac08280309c53033403f4e278ade15c431d4e258156042a70fce1f0c76193435e4e23865a33a2710c2ed057d387e1f8842d08e9387631985af03c20d1c1344e1b8016003243ac00b10ea0ed270cc17116a1382e0548e0a9c2f0b4c35f86589c2b1a1c18584f89c27226c708c66912c9383e4b18955198e23b2706c1a9034213da705c16f02ad382648b895f190a24c2149c2930c85036e09c813b02ea036a702ce051271381e4e98a51138138164e9891f1382380e0ea8a509c0326fc4e3891d129e355449b4dff923e270467989389bfb1b043404dfb857a0b0c17680d89bf31d5c3f88643129a23fc4ff89989bef0cfc03349e193c20b2a6fac661160d334e19c8cd29be706940cf83189be30a241be410f833e02ac0874a3d938e14044d145f1868217c434141c983de1fdc36585a5088a1fbc4f481c9059e0b2c5e683cb032228f26f7cc95093137b6304860b164d28c62398a30897712ec5de42c583ba0b123bac7750fdd37ae3b483649bd31aa46d647db81ee0bf22f1c0530fb6178a6f3c3730aa61a926f2c02f05bd072e30781ca9bc712dc661488183fe0b7a06bc4971102035a6f0c1ff05b9377e2b88dde9bb30b9c6ec4ddf8ad612426eec5511ac5376e1b9810105bd37661b980fb05b90abe1b982ae9baf0cb41c54dd585ce010c09a4da584fe18ea665c6811b4a332a6e9c1a908b60a346e8c00b0ff9317e0d78c5e84c318f431a8261054d373e39486ea9b9b002c4044dcb8d861a826e4c2e1162d210642080d900c2077a6e3c4cd1a9a12526e2c3cf0961370e1b586a49a0715246814dc18c160a8c31c4dbf848217326decbb50d3e1834593467f8cfe0afc06788389b7718cc31682689b7313d4279814d081e019a6dbc38915820ac26dac4b9095536ce19e8bd2866714841994db18d562f426d7c5b1099e0ba432d4dad907a36946d44dab899e16ac3f54da98d061a0429488a29b4f1a143408da58bde228a6d1c521090d36863558ada9b3f06ac1c54d9d862e06840ac4d9b8d0e366619f833d00cd2d3e1b588c50d4a0b7c173889296530af45a782c28eab1adc594425384a61d52227c24f089d365e41686869b2b1a7c350828708b6002a6c9c30f1a293646304860b00152cc606388ae80ab01545984b3980aa2ce25c1c05517052ca602a8b28961f0154587400980aa00224f3c05513cd228e02a88a2913f015444f486580aa21921bcc05506f12ebe02a8bae80170154005485180aa2142426c0551099211602a8844907b015441e483980aa20e2418c055106100fe02a803e808301540204a1f80aa287a033c05500cd20b602a882c905701544154d8f85620ad42ce816708421baa6c5c1d70b36094c1584d898bca17326c3c0550a3214540334d8582ee34325f5c26317d535a6541854d096a041408386a5095611645938d69050e0c640b881589b030b9c6104d7f84ca0b0a5d1c0550ab615745d14d7d8d3e2bbc16f44a989522fc26bdc58f0b2610bc23b43e98a9a2f4434e828d06ea2dc40cd84b107d2164a19cc055067135de02a833f067a0c2c0338831081e13da22ac4551aeb13ec40b84f31adf05cc5a84d6d895a042605381089ad30db418882870d492f6e0d48bda9aab07bc0ea859d0f7e1f244f4873d0ea60b2c108837f0561322e64584a49aa3125424c84c90761353602a851f0a46019a6a1c51509f135061ae86929a7b34dc4ea8d398cc626aa69bc6610cce26a269ac9cd1a5b19844e74d0b80aa2b6c696882d0a4e070c6854d3380aa002c2bb4d0b80aa342c56d8d2d105a149c4ad4d2d80aa342c341833b15b60d04426895a9a4f015400587aa9a17015456d8d050cd6342c1a0884d133d348e68a85cc9a370d445bd4d178c0e173434f8d15850a0902685c0550cd62b6c682889f0a4e267a683c9610cd62692682c0550a361474451889e95b7015456d868098fb069c63e4d0380aa103c0338513028e13d2680c58f0b2212f423b4b51833e2d4266fc175036d336e0d48cb499af0e941ee4cd3829a0c5a661c3cf095532d60d084f4996717ec5374cad947e2dea64dc37306e20632644c1ef03ea0762637c32f05320e22270c7fb0dba1fc4546833109c219da633c6e71ab21bca632c60d0d39)) (q (ReplayFast.packedGroup 6 0xc1a6cac2fb10d1086609182191d4a3652755c66912b93a9673e85471d1213cc27a83f307e20d242c68197104d086609182191b2b36547224ea19c4a17dc713c66912c13896334895e9b2b0e543228e130fe22adc73b48a795ae0ed41a4806300ca13e463d8b51095e229c2b385cd010e090210cc2191d2d2fb650a8b748433048c2d9810d1c4e0f941f88bdf17da15741ca82191b0e13ac5388ea1160d29c63098bfc8433048c71285b307e60f941f88bdf1c4e15740868bed075a3a941ca8495015e36540338a71021a0e5455b8abf16ea184c14f823b051e0864134831b1d563abc75682b3126d3abe159892e9d5b17446684eab856624ca5bac00b16e936560658d949d4b0e5475584fd091e3a946c34eab892a03346cac6430fe22adc03f8b75960e1ec45ba800c97db157456b83b50692018c27c8bed1d02184c2e686c31b293aa64c5893715e62402713c1231c4e0e547228ea113693a9e6f284949d43190c3f88ab71d413a960ee82c3063619143f88a8d136a3a8e33b866516c13a8674f866516ea257274fc66512c13a5e4b1866513a1389e091810d1b95389609185b490fb21f40ff82d705be0b9c7124e1f83ba0af270ec2590585224e334895a8247048c74187730f161adc726487186ba24ea150c4af014e2152091c893072a048c2198ad7091e361c73e83b11ce60fc415088710b8a01f40a884fb034e02b2438c2a10d7a1f6c31d807d04ba097c72d82c301be040462b8e7b10e2258a150c6bd0542364450042a18c76095412e82a104be173420882c31cfd048e44981231ce616bc0318065084e0ecc74484f91d2a31ec5f68d910b9a090424a80870546389c70f47db82a201f21dbc2df05ae1f6c01641239126048c44d8e7a8247224c2dc83f3021a387424a8123072a37942a48e9f18ae258c1db895c824716e41f983e511263a740868e1d092a3a5420883ad07e2209c2b38e9f068e172c74b81e100ce36ec2ca819d024604ac16c4e7f9cfe2c1a74fc0cd1c261ff274ec4af1d3704140164e9589e63a3427c4e1d876a0d24031806509e613e40d18bed16a236442e689f193e20b7a449c893086632fc1d883f117be04343038ad71b0e39cc2478e1d1cf63a542ae84eb0b9a2ff412b8259058639fa74ac10d182539fe00587af1a4e1ffc0c687b1064630da70ec607182615742758bfd10f921c632287f10fde2adc55f89e910e225745c6859c90e32c2c4384de589ea209c054807c91273a542d7889307e60fc473f8ce31cf5224e0868c130aba181c34f8e9507e60f9473785af13ca3a5c74c83ad092a019c70584f91126172c70e4893977a03344498de49d330d2443a85cd09f20a0c5a882de9d2f018c1da849501a2035406582fd1d1d3a5674485330a8e155c4d98e938c861fbc51c8e910cca254c4ab8ae512bd3a464cd89c715ca25e2747c02d05b13a360d18e0a9d1716e41708e0704320b7243ec00b005a217416f486d90fa21523e8c13d10da1f4409c4e8999420ec421984f29d0f0d5c4b24e8583aa24da741c51715ad3a0600581569cff151c358858b1cfb143456b4e7b92ca253c1a88e5688bb151422e4e7986d20d9c73acdf51ba139b655e808084430a1413f8268821b08847368e75021939de4e089cf16ea275273ac50d038539ce2d783b09bdb2c9c6f684110b9939c64cd894f13fe24025efc55b0c222f7a737c557095539b656b82209cd706945934e69805608a25c0cb81126d399633289629cc729d44024e5d95be240a72cc51300cd394e334898c9c2f05f40bf82c29c0f0b841604a37851a1a72169c2e305810436110810d09d638f456b850d03520b4c1bd43b7971a2942169c1a90ab6394c1ba410d844210cc65f8395146e0fcc1fb83f115ae14342478517021a0edc1bb8e5d05a60dec71e807f1c2e39aa169c2d3051a0dea169cbdf1cc6236413f8e3d00fe13bc2da80ad05a608a40e28e131c0d0ede28b850d0b560eda726cc5712b50ede72e8e4c821b088451b8ad7091e0fc41fb83f3076e10cc65f8e590a2e39947348b930a32143434e864f021a39760d28e5c9ba70c746e9410d83720dd409e8e3d00fe0434735c4ef015939a628b850d0d86399e34e8b93851a0dd40d08b929ccb0dcc1b88e630c223982731cbdf1cc32c1c72fc6651a4d39661108a3707e210cc65f8607076a143428b8bdf0c0e28747298e589cbb068472dc0ad00f939662d7834f1cae199449d895f12c631cc4844e57929e271c4e88c7312393956332895c9ca70dcc728c371111d28de21983b0876f08842198cbf076e06a427585551c7a2c9c1da8a3707610ede1108433197e0edc1f984aa876f10cc1db8489095539361bd86bd1b4b0a346d24e1596a213ea6e9c965129e271c4e6876d12391f1e3e38a0714ce1fdc32184811311323619c82c2844308846e98687067a0cfc1858c8d00cd374e7268cdb044238546e98e3b1c9f161c3fe4e4d99b638546e98e418ab639026e9ce151ba6336c1108395010e0a341b6828506ce01fc71f8155081e328418b83f307ca0fc45988339092a04240658a3700ce159c19e819d1c9a16ac2d88e010cc237fe6ff89ce9c9b1aec2d78e010cc2381270acdd319b6088450584f509e601fc3d88081061632843438b071c2a19843fe4e158442282c03f808119b613d41858687160e0fcc6dc823d09e6) (ReplayFast.packedGroup 6 0x1945b143b584c60d32186ca75130904361868433021a0ed26e5c35718212ea619c8ec695af398c3ff419f921a07bc49f412388d61172086c1231d9a067c56b830d086632fc091810d1826145c6c3848f05820ec41f885b119ea054c0aa8b7317be1ebc583818d001a33cc3d8419f82460c3456b810d033e143428b8dca82470c3408681230a2e361c67a81551c9d067e1868433021a0e54091819f1ce6361c5d48cf49d7328347624ead9d3e2732753c953121625cc762893c9d1f3b044e84ad7861a043409184ed063208f46c38ad69d170d444ae4e85924e07544864c37865a2b825e9c7ef14723a425e0c35d12992d3e3568bb4861b048c086830d141613cc5a78e4f0b8a1a92186cbc1061a048c5e9833f067a1a0403386a70c9a1ad42138c5b1dcd2f4e0868123061a30dc0918629021a2e2c0914bc1824604343438bc117a636e25e0c10d02460c345e08c379aae380a5e0c10d024618a427883128c53316c040807f18f639d2186c123021a0e545e08629186e2e2c62d84f918f61ffc03f8081061a190c2e687f10c2a2adc34a868116e930de314810d02462f041ca8b8b0d0e316c747462982463a1461b8e73084e316c27c830d0b9a181c31487fd0d02161a61bce85021a048c5e0819f06362e2c62d87ff0fbe1ebc61b87b0971713c45c54e859782048c7428e73084e316c34388010cc21ff42a38a009d0b048c0cf810d072a0c4c5d4c1551751380e5008bf98aba055438f8e3a9783048c1ca84f309ea2d3c2138411178239cc5058e4f02a62dcc5f687fe9783067c091839514162ea63ff87df0f62380c3d74b4f824636e4436c33d0d0d21664e0891f127235544a848339d0a24723dcc833107d114e1ae894887e737e44a0419f82460434436819f0866123c6c382c186722f04646419f90da048c086839515a6067c5a7845307e6123425c864d0ca632841d88e890582316c63d806503be1fb403f87b11002020440488590b5a238434f800d078617d42e887b688a721b424a80cd177a2d3c091819f021a3b6c65083b11d12350c3dc88590aaa0f4422988e5095d1ee62998495019a2ef45698ec308a61fb43d888010f721ef4404880307862fe43d287a9156e1b2c7568b05001a16b43d74b4f90da067c2658cbd019a04346ab812315a6393a0cfc123169e0fcc6508c5b140204344368123169e0fcc24684b51d7a328462d819f1d163a2429987ff0fda1ef43dc8803101203a45d44b4f9d7221b424a80cd01aa2ef40918ad3021a3b8c7538427075a31ec27985b90a661ffc3de8b4f1dcf215442c4b4f8f72020403f87ed005e3b0c3038dcd175203a45a788029dc70e547474eb990da048c0868495019a2ef47718ca10b723a2463d8ebf0a6615143ff87ed00fe1ef43dc8809175203a440182e11d713b8e24a8edb81aa0eb4753c33917a6019a436cad702460d2462d886d14013a3e3ff807f010201f45f6486d82460d245698c5b10da393a741c1530a9213da436c54709e5114e1728e8e824704341ca81231d9a3b6c74186810d0e193432786b30d6a0c6c7718b1f076a0ec464785b11d2a3a9c229886d14b2315c772c95d1212257c6aa893a90db21b42b381a717353b8e0918edb1d061a0432686871146109c7718e95191d3b8e76d8e8302461a1c45184270d02193c1d985b11d2a21a20cfc19f02153b8674a84949dbf271c4e6891d129e1eee2fb87ba9dab3b544ea4edd914e2e6a76dcecd1db3384c76bc89b13a93b564b389c9139e247c67889509d9b3b3409186a7175e2b5c3404b8f971e248a769c9b9122e300c4984ed185ca21a2767c74913d23b12766c10d0246355c765c95b1d9319944da4ec785860af417880d89aaf1abc6ab4ec583de2ae2761ce6f16d211641e84ec194ea262a75fc54309e53af62668bbc9d7705941c84eb990ba2c9c16e4eb7815600b2608cc1112cd067e0d3819f09ed3ad60c080669d670b8415e4e198a8613d470c84b09d631f6c27a4eaf882215142794ea580820be41144e99932a2ccc47d4e498c8e1fc43b18e3392b63abc4a24077922601dc4d8424d8c46093430f4147828e019a525ca4b105d295632183c314a9383e1e18b0493eb255c4a0835113e937e649e8ae5129137964c2897d15ca25a26e7c0bd052533be7078922989729442cc85d516fb373c0ec4a4d86a2252a43ac351127d0f96149816914e9086614d891482470864741812307ca31ec65083f307e21a0443a86c10a9233bc27a487584323a0c1f28c7b069232841f98c8f0aba37921f2c2191d060f9475288750d0e1a04413831b0ae232f40578e95081e228c724487587ca3a9410c8e83024604341da83b30692018c1f983f709e613e474a85b516a214cc2a285430d0221f42bc813510ea274c4cc894d16fa23fa43aca4d147221d4334899d12a22ccc48148759c6624ea1f2c2191d06048c08685b30b6a0fcc1fb83e510ea1a1c1d68c8f0d02209c18d88a3015e382c0bd86c1068a29dc2ab869504be096445386d51896258c49a894d0ffe2cc41a882b3157e37e2625ce991662002c147864b03ca1fc43f78abf13d2251415982cf189624a274cca130fbd229e053802c90eb3a0c1da834900c613cc27c8e9516a214cc453813f0ab6155c43a86130b9a3a643438235063606e409a89b30c861fbc51c87f10ec625147198eaf86a2))) (q (q (ReplayFast.packedGroup 6 0x77411e834b1bf505d60ba89c9057616bc4bd89d30a6226dc29985430dae267215dc17513a60aec4db891f138219243f886f112721adc55f8c031e5a259a15dc175057626da66ec63b18e2173215dc2bb02ea14c42d7897b1392150c4ce89d30a661b5a55ec7f1156e203c65142bb82ea3b5c2dc81750a6227044e986450fe22adc40789b713a619143f889d5194615142a48dd10c2e263478b82bb06722af215dc9c1157e247c4e988a510c6238c49c8e050bbe11fc15d4abd9e2e08fc18b8cd309e2053478d453182ea14c46c789b68a6305d44e089d50a62226c18d8abd066a097c19b893919ba274c32287f1157e0cd42f480650a1a1af415881d5123e16bc79784fb082211d42e2863a9e5f05543fe4abd93a6263466e831b09fa3cbc19c8429157a1ff2797c9390c8a1fc452e8abf13f60ac44bd81d50b5e247a298c17513aa14c433289668a6305d42988cdd94161ff2298c9d50cca259c79785311e621ff42088abc8a63054c2988cdd1dd914c60a98313034a1ff405684fb02fa14c2798cdd10ffa08fc1a54f2f9cb208f41a587fc9e5b14445874b9d973a1672795c5170f153ca655b880e9e3721143058bfc806f1b8c01b4cff906213b467f4e439b321a2267fc33d19bb08f418b41759e3605d25e9c31d07112dfe334896282eb390c0ba8e128b0f143475f8ca119b905d67808b7f0b0e05d42d7850d19fe33743308bd30c8533762868cdc99ff04346508cff10893c9e330897896ff2dfc7214445888a110466b4f1788e23c5a5bfc1750b5e185c330885f11be26fc4bc898b16fe0e9402b864304a21fc452e89fb07ca108c61745878b0e390a792c12703f12dfe50a8b7e9e3f05bc65084989157071445545878b0e384a01bc03707c53a96332895e9b4b19944a94d918cca1eaa2c3c53302ea16bc2c385cf0bd20cd432187f1156e19844df8b7f92f22b9c4c54587999605d42d78b7f0b0e14cc19a8f1f054a08f40328a0102aa3b0c1a584fb04c6104435e84750c7636946c88c5106d2031c1028ea48b0f14cc286858698a33b0c628800a9e47054c4474cd399a6019a5bfc1750b5e14cc5bf85879416161a790c5f503ca2a5a5bfc4fd0cc225e45bf898a9e1311c47844f1f866e0a9411e81dd04d1179e72c8db882eb05d42f38d8f136518be0aa8ec315220c642ac823f0015180630083c90b45179e0ba8e42866b361c6dc41758b720cd42f385e90c5a18bc4228d8702ea338278ec9231a8e24220bac4c90b2a05d465e45e7866a179c6704f158072085a789c31b06213c4619c8c748bcf043465185b888df179c207846f075a145421c4f0d811e02441c74f078cca256a19ac3351e32363c4d743359e360cd277fc00b0f5d3a1e21e85a29bef1794207846f0a3610e2419cc751b6637da2f0c8a30d0d0cd666583351e29102e42f893710662d046c585e0866b33842dc84731e2e0cd42a485450816198446f440b8c2e1f5c32287f70d963c143f88ab715a2384c330840b160e24dc11f83391d0e0c446398367129d0cd632287fb0dba16e477f8f07066931d61898311029a3c3219ac3350faf19844c543358c8a1fdc3658f050fe22adc56884731e2e185c19a8c751e3a1f5a19ac6450fde203433487f70d963c4c78287f1156e2b443fd86dd147229742398f170c2e198420589371d0e1a4c6398601129e3c444cd8e8f0946357c19a89f70716061c4ee4f1d9d0e102c49b4eff9dfe3c6e6c78ce18cd2338277fceff1e3319844e34f178bce04347844eff9dfe3c56330891c9e2312f47154eff9dfe3c0633089b49dff190c2dc84731dfe1fc43fb87fb156e1b2c36e880f1e023c2478386611e263a1c7884f1383da180c2d24e87869e3a1c19c8311062608f40ef8ab305853c463fb86cb1e0a1fc455b8ad10ff61b7452e87d71e26266c29d8f109e2714cc25e84ab07721a342d14f119316266c747853d1abe27e23ebc7fb0dba1fc455b87d69d1f262c1d38e8f1e1f108c2cc4f078122023c783838e9e1b08f40334f0b8b9e166a784c5e7081e143c21c4f078122023c1a78357072222e418d831302aa1daa780c7f70d963c143f88ab715a22a4c30b8f010cc224dc205898a9e0b00a401385a69e070ee42554f01996222c277fcccb1b1e26b2731c8311b71363e2888564999719844df4cc5881e10e2651c4c91cc5203e1ca8b4902191f6612b81de8faf094c40745db874e176c2cc46f18a221adc66545e18bc21f6437780bf0569102e0ea86450fe22adc2ce8d4708421fdc3658a9308161fec36e8abf0de218043eb836104a617843ec8c3f0ddd1f5e37987d71b161782378c1d50c8a1fc455b859d073e1fdc3658abf1a8e328c3788d8f198a0ad277ec19702da06da77dc50d15693be6066849893af13444eb4ef781ee00b277ac4b307d612b2766c0d51d990f7e1c2879507bd11960c984649de70cb450944658316047a1efc3df07c210642324ef18a1a3af2777cd350cc2271c4a785f71a812f065e089d29ddb361c27a4eeb86de0dac1b6800b1dd538ee71d8a0a9dd70d3c1b6836f154e23843ff8c730f5d31962ad8c649dd30c4c2768c129db725e41e1899a9d9b361c24c4ec382aa282c67a831309f6361c72c817f0a6310a4298458f9cb20fe62c883f90b1d3b0600587fe9cb3143c72c4e7393de12ca044cb270111398e286849096c7) (ReplayFast.packedGroup 6 0x14c3da850b14e9114e0c381b086c70d8c0ba85b3017626f422986c10cd2257455e8d051bf91bc623683fe88a7114c49786450fee1fbc3f4880d0a2226e44dd85f70cd2257435d85cf105a17b44158abd0c4205346dc85330af21a4c0c0837f19291aee288810d0a82366a229c6bb0de23aaa1b1c45302ea02ec1b187f50d822dfc55ec82d0a3a20ac34245318b3611342cc436388a627140ba89cb0a6224d41b180bb0b662af441685ed170632a42648cbd01961ffa654c999105a05742e788ff11b6227442d866f09ce262405e86c7074e17dc65487a50f9a1f9404d8acd0c4209bc14c86e70c021bca654c0bd14ba2afc574811519952e0e2a18e6316fd2af605d851108a605d42d9810d0a822e0c34344538176114c0ba87f50b6614c46c789af105a057449886450fe22adc429889511a6173c33784e7105e26142648cd0905f19143f88a5d156e2c742cc81d7105d114e0ba85b307ae02ec29887f50b9e20b40ae845319522af40ba89b0957b05d42d980bb0a621fd42e7882d02ba114c1eb8abd1953190c2fb87f10fee2adc3f486cb15a2166c2cc8cb70c3e2b3c0eb841919512af633784e711ae215c44c86450fe22adc52e880f0b36166465181d7130e20be1d3844d00a62af44fe445392663184496882f11620f5c73b89270992328c1fb84529cef190c58e87f10fee2adc3f486cb0b32188430f8acf074e0924654c43d1951363e2f688308feb05d42d980bb0a620d8c08687f51b1e15046fe4d8f9bfa328c343831b1b32363a713c23d069538660168ef49b1f19a46774d058a3636643414cb382aa0202459c4d109210d8e05d81750b660d8c4598cb30d822dfc4158d990a361a02659ccb310562dfa659c511021a15045c1cd9916fd22ce0ba8363017622cc3608b83105a14743424b838d0602ea459c0bb0a2222cc41685ed16fe05346dc85450a923b04559c23f062d22ce05d85110d0d0d8e05d836311662acc4158892956705d445986c10fea1a0405d48b395660d8c05d8b830b9e20ac4594b8382ea16cc26b8ab306c61fd42da803d0a6202ec08685411b3238945c18345036a05ec09e813505ce037c32287ef13d219a4510893a9707190c2fb825f04c61fc43fb87ef156e1fa436589e915a232dc5668acf03ca0ee41148e1905ce19a44ab893b0c020f1c1ae8a1105992ace1b187f5017605d42d986450fe22adc4078ab30d822e0c3404c6b881e3662559cab3170720ac7134ab38a82366471343638fea02ec0ba83630d821a12510c35d05990d8e3fa8531017605d42d985b51442365c34385cf06c622ce71281750b66135c2da803d08a7190c2fb87f10fee2adc3f486cb0c3e117c45943638b9e06d4030815d00c6135c01e814d1b72060429985430a8a152405780d10d0a15d455982e70c8a1fc43fb87ef156e297455f86cb101a27a4459894912622614229899506c60ad40eb8d65090607442cc841f141d22ce2fb880f11652ace09d8bd9164e0d9c63a4a218cde24cc32287f1156e29746cb86870b9e166c2cc81d71c4e06d40ae885711ae139c0a68181015e03444c383a71996120a3fac0bb106214443fa833d11251fd60ba80bb0a221b0428e889e8a6314c40ba80bb0b66083c36086bb0de22dfa3c8c14d0fea334a298c0bb02ea14c40ba85b30176144435d80630bc2173c064c0c9038a2c72064c0630bc20d0c16180c90aed1bc628880630bc201844198cd31b720a142a285491a651aee288882d021a163e2c786868cf7135c17680cf036a2f722c7c51115b6228c33d854188da3312298c6c1041d0aee23c83fe841f341456d40e3881e228c2f085cf0bda2c745598a20817714c44db8e450c8605d429889cf138227542e88e4509ce1fc455b8a8d1cee2a946358531057626744ea89c1139205d44e787f1156e2a940e2880f0ff61b743fc87110fde28e43fb86cb0fd21744452886311c639142d983d70b6a081c35d86650de2259c4c685db147e083c48180bb0a82128c25080e701c6163c1c681cd1965163e37389f70de61e442fd8463103d15061eb84e70a6611941218af70356163a05dc5070175119637389f70dfa1b8c2a0803b08c9083e17684d7007a2e0c29984a30942037c1dc820f02752e0e26b82ed1b1e2e0a15dc53113821fc455b89d502ea273c5528e77151a174472284e7057631ae49c81d71272218c471832d1a52284c20f816908fe31aa15dc1750b66150c29889d50b6a1aec33286f10576259a6fdc58d07e2328a665c053157b1ed428545319e0205d472285b30a62332c55e86428de313242868ef1197a124406a83f1033914c60ba8e450b6a14c429985430a8a152478c8dfb19961f5c37886430fe21fdc3f78ab7157e1fa4365880d15a23c143008d350cc217dc65b8e8f126e2c1c2d0826b1b1630fc4fc4dfb9c8a1bc432187f70fde1b2c4068a391dde128c17080df1a6a384c3308acd160e07941b382dc8a633c646658e131bf605d42d987d70a62391427e8e5904863c6c378864314ea1fc43fb87ef002e0e9c1cf8a5d0fd21b2c40684831e0a180469a86610bee32dc56689370b4227f405f86e70d8a07cc3794f1b9c8a190c25e87f70d9634d4781cf03159d37ee6fd8e129c0b23b433289009bf705d415d85b49b1f143c236858a8de319844cd42bb857614c65058e4e8577144c2878e590672)) (q (ReplayFast.packedGroup 6 0x379c1b88d269a3f0d3c0f085b30176102c77a80df164e0dc475586449a2b002c68f87b088bb0e7c4118a7f06022dea1f7c1e10b660fac2868a7909920fbc0cb8dfa87df143424943eb83c21b0a120c0bb0c22078412086a51a2a16cc361846717be0fac1f7845d1b1f3a944e34b51886e13ca22ec085069e1b0c20889e509f600c427e8e590a26160c5a88e0b013a099c13281350586190c3f887f714ba1b2c7028f051b2236ea120c1e11a2a104405d8611010e02142d985cd0df2090412c86a513ca13ec0408061069e13f45b1858116a2382c04e845d0afa160c16183ef026a190c3f88ab714ba38146dd866516c2395443d8d8e9b77262c57489369b231fc455b866516c239546c7c8b91246255427085309a2b02ec4f2850d0d8533161e18a0d9d8a28345824be786de2dbe761807c82db065c0b68e80915f064c070482789ea12640d08e0a8d770a146c484eb0f15078605d86bb03c226ca37dc36b1b7a35f22efc5570df6177a319c63312e11bee71d8ef518ca304c3078e6a8c6726e457289928c6317d430788e10016373439d87ec8c5b26144be873b12d1177e2ab8e3b18ca304c307840b011116e61b8869e8a830dcc583440b8aae06940d084fb1dea39ca0f0c1e10bd202ec20585410a8e179a2a0c0bb03c218b420586070bca1bec30b85410c861fc434e8e030aba156c27e869f06da177a2a0c1e1108a102c05d86070c5a38ec2f485cf0df6146419a89e50a6615745fc807f031a15043d885af1a8e1eba2a0c6430fde28e472b440b83c202ec303862d1c7617942e786fb18ca1a74299855d1d2616bc2a08665081639ea2a0cf1d12b9124e4138346881715cc583434797ce13d20f0c40b0176181c5b78f2b03c222bc2d783470d3a151c70143478c0e14346c385150c660a9431d41e181761bec2058b6f198a15042ae85470ab618c4303810d0b7216bc73f81e1068e01fc68a84931b1d34561a3860704421a7a2dcc5b908ea18ec65ac2a3111d15062a3855b0c62181c28b8d87196a16bc2a04cc5817629f45b7c0bb0d621aa44da80bb0d622dbc78344938296032c249818109a206ea65ac55d0ab6361c2758a711cfd2f9e705849896df02ec358840b16de1a647018b739b0e13b467a4b6f8d62181c19a8b73047a17345b784110fe922be20586fb0176192c78087f11b0e36e455f8bf90fbe1ec43d78801065a2122319ca7d0ab611d2318c06300ca363a2a0c2a508ea18ea205c0bb0c0e18c45f3840b0b5e150453e855b0aba280400582a30c76337423a823b115d150605d86070a8218c65f3840b0b5e02ec35486b10c861fbc51c896f0c62304c2998557132218cc517cae5138d18ce5728ea48c6302ec34c86fb081616bc5f386a90d6218cc68a8631021a331432187f112de2afc55b8347196a280414284f50296019c13481c512b628bc4df8a29131528be517892c9a2b0d3c32187ef13d2181c5b18d911a46345420784ef00ce05f405680df034a37b41b88da5859a366e4a78d938cca24ea5f3c40b0b5e02ec3038be70d52364c3518cff0ee5364e354860706da190c3f78a391ced2f9e20585af0df602ec3038be70c861fbc51c869f0c0e0db473b4be78d62190c3f88d9317ce380c6094be78c2e13f45f38311047e304c2ad855d0bbf002c2ef4d938d62185c1b6836f0d32366c27e8be7172a177e2ef8800972b05545ca834a8bbf1dac3ef8805004220642ef47f586de223a205c6fb0176192c3f88abf1b76102c418877288171fd405d86070816319434e869f0aba151c6d2440b81761bec3fa86170d62192c3f888cb157e2adc78389bf13162474747840a98eb26d43328b8d119a248a3fac6fb0c961fc455f8dbb0b72043405d87f50d5237dc4188e428feb1bec32587f1157e36ec05d86070fea364c0a68f190ab631d405d86b11c063c623fac0bb0c0e39645f387f518ca31d6775869e8feb02ec3038c75081e17343fa8ee898eb02ec033814d1e321a6463a4f198176304c5478eea9b7702ec3038f011b761aa4632869d0d3e157478c84eb0ee53c6671e818d0016349c3d78c030f6136ee05d86bb1e02181c0f083471b76319434e869f0aba08844474dbb81761aec5b18f01068e07846dd823b196a156c2ae8e7e996b304c5008cb517c53c0605d8607047a17342088eeb1716304a766c0611d993bbe166894e9d571fbc4f48665059a24ea6c8cd91100139de1b78e3b0d3a3194299800b1caf37344708ae50fd938ee2ab869c9bfb0dcc4474d8f915e019a37dc0bb1b1e1bec671cce3136936961a78a0100160dc47838e569b3738ec5004d93821a181c033840f198a38fc318869e9b1f1aa41074d17900a0dbc0054cd180162012654cda512f12e0e07c802c915f103c68b480f89be0ffa3fac6991b2613ea37dc0bb0d771ac430385418a8e1a72068c0d1115d09be36587e90bf61694137862086c70ad40bac597090902ee1b180bb136d032605b844c81770d8c4e0817513a6229443188e3017619bc2d984e70a82173c416815d019224e43218b1d0fe2075c55b880f0b32328c4c68531074e02dc0298a13063a1bea064c0bb02ea16cc1b189d30a8220b42e78511019227022a0c9cf0a2204342a085e11272190c3f88abf156e328c4c689c1114a218c471866f09ce1aec4b3831d15d631046c58e47016e14c422685d30f6b) (q (ReplayFast.packedGroup 6 0x236c44e885b09ce13f428b8989053a25341a8845d061a028c2cb82950f42120214ec51d0c261844760837305390fae1cd81e10b6602ac05d83eb1b6226ca064c0bf0191117607780b719ed0fe662780b7189e0c3405f844d0f8e14c2051c351189e0c3405f844d0dce028c39f824681470c741a887c7090216643cb85d313d21d843738b0b01460c1a1cdc305015602ec6b189b2861b0ac4531874f0e920e7c36589e9147232b2182c0ab1d2d0c0e4a58ec512310c0628b834684db0d444f54269810a38c20fec3710d4902ae0f080ab0b6905b60c68aeb1a4d02ae0fe81e1017616cc05586ab0a220fe46b186110c2605b427b81c18b7a121a055c0ab0382171427941c1815607f427e85170382083c6fd895b0c861fbc51c89e90fee1b2c0f085b30176184430982270bea09a42e28af484d3002c47080e315ae373455387b1100a1dac40c85a5059a0e7c51f8a10844f3bd470c8103164d07060fe851d0a2e13f405d80ab0c2618442fa81e10b66081c1348a1f113e0c6c136895b0c861fc455f8a4b09ce0c0c0c1892d0c861fc455f8a4b0fee1b2c3f48a5d15d60c040e08875149a0d4453a8cb7128e21dc41141c19426190c3fd86dd0fde28e44f487f70d961fc43b18abf156e0e2c11381c08607190c3f78a3913d21fdc36587f114ba1172113c161044d0c0609381cf0b4a26e2136c6430fe22afc52e86a106e6326c0058dd91a4d09a60fe867d106217b428b84fd0156139c13686430fe229744ad830104d221d41a88355124227f43a242698c861fc455f87fb0dba1d8c134892c860307f405d86970a3a0a72134cbd3063a2bac14881c504d208d42e48c97060d0a762e28e150da909b60fe80ab0176145c27e86130c2207842d98ef501be2c9c08380fd0c8a1fc43f78a5d0ec6256c4f4826d059a0c0418283031c6509b649f892115d223aa113c6430fe22afc52587fb0dba1fbc51c89e90fee1b2c701892d0c861fec36e844f1e1a1fc455b8a130142050c38b87190e521b440ed8221073622544c280c90619088620f8f0e815702ac32440e386a22a9a055c0bb03fa362c0f085b3040e038c13680ab044213cc20785bf0bc1088610780bb1062146c33c867d03ba0434110808508f20f5403e82c3057a0314113880e84430774352822106e902ae1078ef516d22dc401680ab09ea13ec2df88310cfa0774110426d8fde27a405d81fd1b1607842d98d910539070618e8bd3038209b418347459c7624841a887449c771fc455f874515d621d41a88c3f14ea251c43b88b50899117600588e1031a373455387b10ed60084402845d15ad0a763f88abf09ce256c3fd86dd0fde28e44f487f70d961d8c55b869d0d4a0d3c14e83750306336c27e88310cf219f403e809d0e8b1fc455f8a4b0ff61b743f78a3913d21fdc3658e03038a24b43fd86dd1e1a090c3f8876317a60c74148838b142609a40b08235060e050c38c86d1135e0e6e3f789e90fee1b2c3f88a5d1e0a260453a839b074e1b3c4a381f505950a761a78a4b04d638ec27a813f0383292c701892d089e3c345e9831d0716284c1838161038208dc3a187410e7e1bbc394874503b60a742e98599074e0e744c2888312fa24fc51f8d1a9c770d3c41886790cfa08840e28e0288bb28fc22e4e039e1a2bac497893110e6249c494892114a228fc1cf8b7a9b233bd45b480df069e0b344a240e3817607f46c5869d0d4a0dc41b98d911bf613d42798be301c61ec26fdc8310cfa37de0ee8eb29b231a941b9837112b636446f6c9e5111d3646352837306e20d3c34e87f1157e297427e86791b22326c0058dd995d62b5c3d8876b0042206441188049b231fc43b1841109f6173409f8235060e0c744964d8b8a2e13d43ed84929a3f099c1614c4b8afa13ca57ac7db09f5116672c8d0309e5115622c845484830f3c73741fd83c202ec34584e70b6609040fe885f1142237c4e3869d0bea287c321899b0fee1fbc3658a39147e16942d18611078e15044a781f71422128c3098b0703060382562c6a1051a0dcc72f4a1f87d61a822edc3c9078e346a2a0c6a1051a15021f7c31d142507f605d81e10b660904350869d07d60a342fa834f0c22397c1b986430fee3aac36581fd1d4a169433285a31172255c49d83c9078e28421f5c28d08163bd450f8455164d090632185db138e26fc05d83eb07de262c0f082410b6a16cc3f887f70fde1fec55b8a5d157e1b2c4f48a390dba2b144cd8e8f147e271c4b288df1142217c4e6820709ce312c2fa86970b4616941e381e51a36253c3098b071bb2240416b82e115e9312e46f88a110be1a941a78d1f129e2dec6af8005073e29d46258d8b1995347e6f38371160d2b163f789e90fee1b2c4e384bd1cde12b41dc80df0b4617d4352834f08162c1c1b88eee8bb73a9405d83eb07de09040f085b30b6a347c34b86430bea0f5c3fb86cb158a176c30985f50b4a079472f86d51bb600b2562c7f70d9612f45628e6e8bb71fbc51c89e90fee1b2c3f487f1151a2adc3328f0512ba20dc4b088b912aa2d844ab893b04de176c2cc8a3f073e2dec1ad83850f2a118c312829906fe319c2838ea29a3f02ec1f583ef048207843528d1f1b22190a09dc19b034a04ea6c8c6a50fde28e44f487f70d961fc455b834f0cca3c144ae8837117225545b089570b3228fc1cf8b7b1276) (ReplayFast.packedGroup 6 0x1364178865e95830bcc32f489785e6195a097cce3025e225c4a58e36912f04bc4cd8e37025e271c4df898b11be217c67180a309ce1abc34e85f50caa13544bc829d153a2732097cce3025e309c25f84ad0cca225a4a5c4bf095a252c6134897912e252e3578afc825f39544a5812f19c6028c332895f16c2225c4ab86af0d3a17d45ea895309aa193444b4a3185ca195a203c5811cfa101a326c6af0ca9102e0518654855300744a942239262245c47d801d12e504be67186b9014604bc25f8654825f338c154894b014604bc17282e905d619944ae8923121223b400e8222825f338c154894b0cca257449d840b09b20bc4179812f1246242461b89528817255c4af80a311da102c111c95309aa088a205c3a507860e0c57c89090f4a0bbc52e8af3124504be35c84731462162c0978e7d1a11088e35c84730b26162c0bc8e59036e021411183798bd218fa154cce301461ae432b4203898602240d081a51ce613ea06cc0a902de03620cbc4c70ec9028e051819704062ebc28b864d092a13d4248816f105a0432101c0a3032e2b5c3538af10406144458d848704ce0d140b885bc8407065c0518ad70f321a9c350828d0bea19bc27382030b6216b420582a906ea06842de84fd135e0de457089ac86f3265c4ba898713760e9439d8b4709010aa605181970d4e0de405182e9032e1a9c35083730b5a1e64418851d051a184444f885d00160aa41318e688b931e7c47b4203832e028c56b86a704061a843cc828d06ea06842e485bd8d4e1e6434085bd09ed1726051819715ae1a9c5788af504060c0c350834f0a3a227c18d8a59158224245c685c8958329641818afb1c122b047694afb950a244a516ca2d05612a163b6829b128e07546db4303923225844e189bb12662a14181420395ae065c05187990d4e1a841b9828d04052bd60cb8b7915ad2bc656b819701461a9c1074105820a2e6a56bc0a3032e2b5c7264ae19302212e42588cb12de0a744c84ad78d6a14441bc4ac5863a2b82526c3a514c510ae35a851116361a04451842b16a1275e35a820e8b930a6c6db4197832e363a2a0c5410d390c9e350869d0ae60dcc101c611111d065e051832713ae065c4da85c90406028c52689d6832f143465183f11a4a29e40cb849293af0c9c05189d7136a028c1938f0713af143441d8493194231ea193c2030b92028c76c89d7064e102c2d889eb970227ac6e989648817102c05143278406275c2e480a3064e16c45628965137e24744a7893703de2a145514ac5814629362d889eb8cca2e3a193ced901461724273832710be237c4e689bf131625e44cd89b50d5e2c8c14e43278b92275c1018ed9014627ac4c1895d12e2251c4978993064e3c1c6ab86af04d21a743098375033635ec26c88f901d22bea4f5ced90146172474f85d10cca255c4aa8953074a256c5e385f515e1275e76c80a31d961abc34e89d70a8318442a049d795322b12407c9eb13691ef642f88df139a26fc4bc899b053a193e4e685f713a90fde6dd890087d710dc2f942278cc23842101c20307ee0fac05185b11d12028c1778d49044e28021f5c3f70406028c2d88e8901460bbc1f543f7901e080c05185c90b6e293432789d7072a04341d683f70b9e17cc13382650f8e2d5440487b10f5e1ef4401859901d207bc6b587be93af133c41d89d70922125c01f8515019a0aee01880810575293610185c90b6e293408683ad0be6099c1328b551c9d29362e480a30b6e133c24b80cd1c9d203e0518203101e11742d88e89149a193424b80cd114e00bc51a4a4d8d421a742b9861111d520ee28684cb0921203e172845d0b623a241f5ce4f044f3be4066883b1b0d080e40782270406028c2d883eb1369080e2e48203101d089e407864f044d080e101864f8146193c2d8840b87361934350869d08162c2414680888c9f028c2e485b709863bd42558afd0c9e229c43442278146089c2d8880f07d627ae33089b685570e944bd4227901e1724101c5b70146130c25583cf1dea117405582270406229c2e285cb06ee0a3c155825d04be0b0a407c5c90146139c765880f12ca217c46f89cd137e262c4cd89eb0d5e1a742fa829d12f216c426a891d1586253c525ceb9168527ae4df85c9139a237c42f80a309ce27542fb829d12f216c44f5429d874a1cec5e387cd0baa174c14e49eb8b922754051845d1dbd203e72a8ecb0146172440785b111361abc34e85f51d3e17444a5866512ae2f544a9494b8cca2552475c37315de2c9c51a4875881e143c279480f9d96172405185b709aa226c3578ac30d3a17d4332896116c2242449d87cb965a1f2c5a147ff80161ec23e8c1c5160117260518a9d0b923b5a3e3c0d305e2134c3e847a1921e2b84494474589b2305a36ac4d9159517260518a9d1c250e6e1cd84ac88bb0b9476e8ed0853b2974240829d09090fae25f8abb073712ac4f780aa861b25944bc891d198a253a182c51706f10a760b48cca815713cc6b784fa81470c14055830d01460c14055839b017627140f085b507d60a741fcc6130c223ac4760429d9332258c49a831d137a236c44e885b09fa145c4c4829d129a0d441fc40a3860a02ac051830d8176083c35589b281470c14055839b017627140f085b513960fac30986111d82028c27a81510ffd028e4cc8963126a0c744de85d30baa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144c72c82a517c2096c6c8831088b3080c28d8e150bd2116270ac2030a361ae42d686551c2a0a9422c4e158406054c35c863f0af613d2709c99b131624dc50289009c23164477e84f48f7b37343f588e1154e29ac1c18efe81172c1c6e68cd11ba22a9c535808b0319146e10186410f7a09f628d827c99ef1364621cd310b6e19523deccf70a66080c68284e707f21ef433089c9133a25ec4e789c115ca310c4354e09970e088e11189b894f70ba453d88d905b1341635a8cc499ef080c1f584e707f21ef47278a0b09fa19844bd89cf13822b762e88adc98c7393c0aa8ec309f6104473c47d78fae25423dec7bd138d2bf61b48b6e87d71ad42888b1b18c60cfc6cc8431062a16442c58e8309b206da101cd051b76155c0978203098639bc25683cf15fa1a9c5a48b7f164d080e6828dbb0aae0fac35685df040619521f5cd051b76155c0978cf707d634146dd8557025e33dc5a48b7f0111380e49c8661126d37ee03180610be53786018802d096518d64ad89451d8a244a254c03102aa1e442ac84a9001602b415c8ab2850318fc31a8281054d35be6b785cc9bb304140174dd58cc2374a5c1cb830959374e4c589bf12f20e947004dcb880a100c2168478984b251c762891491ef256c4c088f7184a24b254acea10cd221c43494a35946a236454a4bb385d22eca6ddcce1136d2c5e1b38b169b6f12ac4f784f29b23099c1a64d8f898632b262dc67d1b32103c62d402f805a00bc16d4d8b8fb20c425cacb4f0d5a31946888dcc8f2305545ca8d6f09f503d606280f5015905ae19d87911c4e36cc017807f00fa00b40b5479190622b4c2f587909aeb3b7c4ea4d6f881e0ce23fecc5b0ff935ae5bf8d1d169223825cbc85d164e2e5c5534d6985ea195a6a4c359052a0e3a690c3c70b45345e5a4888e9a2315741b786a09a1324fc0cf8d4e9a0b19040e1822e996332c44564ceb99d62d0267cc35d13c133de3538cc5957a318a64dc2950c41318e682868098af2d245834be796921ffc5bfc07f02aa1c7a5a4c55d17cd1d9626d85b10ec90fae2ad8d1d082218444f184fb16c60fac18785cc96230db468b4a8585b22c4416f4a4981920ac24ebc55d111d1f5e330894e87f31f5c4c6427d84fa248c097854713ae089c4b3427d84fa275c524812e84fb04bc2a38a84845f0fe44d94205846608bc13e820487f3256c1fc8c571d921a9c107892c96332cdc5994a858cd224e2186c30d13350fe628d83f9150a151c7254a858a3626ca3f1c2e71bc11aee30786a90d7506060a581808a370fe428d85470fc6257c33489c88fc70fe428d85470a8a15242998a8512ae349c135896712aa0ab411385110d6a1a043428267068a05740bb87e312a62b943d486cb0bca25842fb873a8fc7173c35a8967117220dc43d84d5169216544b0845f0bee257430f87e70fc61f0c3e7880d0b32314430085a118c52a161fc851b0a8e15142998b190d6a1444340868504ce0c6c1568b1f068a05dc5bf8e53198a11dc2ca84d9150a19a44bd8c9b1cb9331635a84d50b9e19a44e082d1123e32b62d8865496ff1ad46904b4989aa33e258cc3f90a3629262a38a48950b19a44ce4a498cca38d2425cadf11f11fb61518b7e8edb18f452486368a3726bc28d895a8b933b3c601451b98ae0fe428d89811e0e14cc2ad855d0b922644273876d136a1a9c60787ed07862e142fa8e510d3d1fb62b987eb80161fb23b6c31d136a1a9c4d887eb10961db4489484b954e241c6888a848fd719744d6894512de212c1a883a515ca086c3d287ad09fa2adc36e85bb0b3117261fc8f070aba156c4c08533136a264435385c90ae6223a3d0c57314d5172647b831d164a251228dc95b18ae0fe478386ad0aba156c4c08533055a17243f58b49112e146c4c9851d92d60c743d0451b8a663c1c4c0855b0aba1ab45a489ad0d5a1e2c27e851b0a3a20c410d84751072242c58c8c0304be1d3c31d86cb0c612d264cd8b07137e25e430783a515ca1a7c3d2827f050a2adc5a48cdc8b9317244da46bb8d76072a64dcc470e91172635685c8992f13f43c545c9863a1e2c27e85c898cf0c7456f8c0311cd308e1488c22912f1acc2d688968fd716ac26d87ea982f27f42984b7f8b5a18da1fccc1718ce14440978b7f13a60fe44494c67825e3a5a628c5d503ae166a60bc12f13652a1618e8a8490cb1ad443247738bca1dca5fcc6b70be221346d349e1859a03c407789e08b3f167c6334823802e208a1f4c4bd07d11e463c8806697a7055462842bb80560aea5e2c0610bcd21962658864880f15f420348eb851a23aa160c06505812e4e6ea8136971f155c6ba4b8186d635a2068c51901a12d465fc8a0a968f0bfc6e5494b8a86252a449c5471ac51d1e28b8490875f123c1d7405584ce01520f9c9f70dce27740f986c48c07023c048839083e717ec0f985a489ef17ec08b85a4885717e44ee432786be180c349412f8e8e04bc05183270d6a14442158b1b0d022c7c416817102ee195427b859109aa104423b432791260c9c4db4afb9d3225223a3c327025e1acc3c585111c9916f631f8be108e90c9e09787990d4e1a841468afb06e60c9c30885111636002c3a385bc95f704bc353879917261a8257acbc512f9080e34e86a118ca183c1014af19d52107c6654a05817a2812560c4d915812b8626a8aa895af) (ReplayFast.packedGroup 6 0x303401f4641985a155c34e84b9143e0e6a317c6a10d3e34742ae8613160e23840058eff1a4e2a9c678800c850b16241348593099e1954051855d0d360dd4142862f1c521252317cd870a2a13ac23c85cd07aa0ffc02a82650e71164e2c485b70caa164c34e86131d120dd45b888270342122c72d45938aba1a6c1ba82850b2618bc31ecca118661732317cef900fd164e6c384eb091617341328d1e8b1331946d58607153a15742a385890b5a32d43b645898c0e1a7c1a78a9d0aba164c6d58c650b122d3c5ca8b970fd6238477f83c30c5307bc1658a9f0eb51626303869f153a151c2ae8c651ca22a742a38dab0c0e1a7c2c98c651e561624142827f19ba17a46c38c330922134c18689af0cca255c49d890912a60e0c47645df89a634c22c9c5df1859162650e869f0aba0dd2186c30d138d15be769895e8a3730cc086400980121d1a232c4cf195911662ad8a8e87f3210443443f78fb20c5a1d9c35d129d0e864c9894713fe23e21cbc99d12a227fc48142a380c62f9209dc98d12f624e448f8903003a2702097c08b0406151c0978d570d5e1a742fa83eb0276135432a85b10b5609f6308836f06da2e5c3ff800b11c22c1c77f800d0ba21f2a09dc2030116151c54e82030116151c09783eb0d5e1a742fa8d57129618441b7836d0fd62c443ff800b11c22c1c6e6800d0ba22f52085c2f1144d03e65938a7a8117080c0458543025e0fac07c87911c9d03e6101808b0a8604bc1f584bf095a309c1fc8e0302760f3c06f8c631c9e229c3eb862f02aa03e45e9834f15660b3418d8757157e2b7c0858e5c8277080c0458543025e309c4f784fb02aa0fac727408b84061904045827c82171984480408b8406022c26a810b0b5628ca085c10b072e04ec1018d0505460fdc19c85f300c2389c1d942a39c9e05543c885450a9239d41d082851ade2aca09dc13b0216080c151833b06720fde287840f0c510e5e09d845d021504ee085820315c2022a085c2030116042c2328397027634142c4439788ca042c1a7808b0406139c22c83970cc226344ce89511272240c1968a04872f266c42f89d511be253c49b8901072e27fc19583290eae297457883f68277135401e82f302760df4043856e88cb042c101808b06d20d9c28d845908c9146e101810b06ce0da43a286b508cb39d42a28c62869726fc4e6893719d62472085c08b0406042c28d84590b12042c28d82030116116427383d707f21f5c103834b133a218c47189cf1382275449c89030ba20cb467e879f15be2c941d385070e9e1d4450387e90e22314404a84648697080c045851b08b20d2c11f810b1e261f5c33083968a370d2c04180870216022c101851b0ade16266ba8dff0cc235d22b7c4d50b6200f456082f3175a16245ec451b9a0a080a1cbc35d1c250d2e1018d05069639d42a28ec31c9d042e101808b072e042a22cc4d50d6a1444342833f1b3211b40ce410b8a36341422c8e750a8a3b0c0858a848a3713545d982eb04020b5a22cc54915f90d2e2a48b6e8117080c320808b04f9048e4c989711372251c70789148117146c091860b0406146c35c808b02460e5c13f828506963c5c19c856e86972f2c31b833919a60d2c03083b285470c4c188814d02aa1f64763408b8246022c28d82030eaa0a8c22c456f869601fa22cc123072f08fc18c815500fd0a8e1b3863c850f15ec32a41238116146c10187550d720a8c143812308ba0e5c315845906fa3b0c2b7850f0a260ce46c58ba888b318ac5b7819b1e2e349419c807d1c4e39621cbc2030a36022c091845d0eaa0a8c143839708e211641be8f1088b30ce40a98c79062e08f472c43978d720e5a1d9c26517510e5e78b83b306723c4431d837d054e389c03e41238406146c3aa82a3050e1ae41cb81230c5611641be8085033634942c9851309b203745e9807c88b3080c28d875501160a8c09186b90e8a2bf430484588247022c28d82030eaa0a8c143863d04061d5435c874515fa116423583b30c760a9c12f806104aa06dc18b8d2509de0f4c09143978406146c3aa808b05460e5c31ecdd31baa26344bd89c1127230dc48f456f9c2213642c543b3978a21121cbc2030eaa3b0c35c874515fa042c1cb42a38a8a152473a42878a36080c35c82a314620a1c1be83b319b601f47848e590672389a143c2030a361ae41518ad71462022c3aa82870ade2dbc30487bc8adf2f2c78842a38116146c10186b9054635a428d82030eaa022c15186b915fa1164235860904c111665358eff0ffe1fac668801d03190a8e28d82030d72136432a4287854e095412f83108117146c10187550d7216b45608041011615142a48e7505460a1c177865f046215bc145863c850f146c10187550d722e7c2d68ac1011615142a48e750546010414383a10c7a15bc32a4287854616b43aa86b90caa15bc143863c847319846e8408b8406146c35c85ad158201045cf87550116020c151823905de08c46f88ec300fd08e628d808b0546020c10186b90b5a2b040208b9f04720e846f887ed045a09942f342398a36022c10186b90b5a2b0402087550472053442282030d72182c3f6423988b213d472c80550471116615185ad0d721fb4143c083010e0a1c5778319062208b40a683b48117080c28d86b9155a080c28d86b90b5a2b045cf875508b20df4045846b1c22)) (q (ReplayFast.packedGroup 6 0x15740058b7f00b609f42ab80c31d2e190c3f789e91362145419a85d11369030e13e808902ae016c2ad8a010aba002c3098b7f075a0e540688b3100ce13b42758a710b9e237474b80df01ee1b0c34f8645069e1fc43f78ab713d21664166894680b7156c500855d00162dfc2ab8157011209f428b8b3100b626cc28b83950c8a14543f885cf157e1a1c086831b0b0e24b41fa82b3015e323a02dc27d136628042ad855d00160dc413e855702ae022428b8b3116fe09ac1ca83d70c861fc43fb8ab7157e1b2c06182fd076e0b640f280df00b613e42df8687063615bc78285a512b626b42ce811f125a075419288e6823f190c3fc87110002232c3f88763156e14bc2ce892d03aa239c08f8918818702240ab8a010ab6157400586130aae145c5988371058e2dfc135809d075a0e541eb847d040e17a443e81ff01be13e411d85bf00ce1a1c0ae831b135e256c4d686430fee1b2c78287f90e22000446587f10ec62afc55b852f0b3a094449681cf018616940fc872d13ee1b242e98d21132d030e12880010566030c4d8811f84a2174c2fc86e70dd61cfc37986e5048e00ec08f8c6d030a0c1a061c8fd0186174c60a458785f226cc28a85cf0d0e0c6c5f5820514b2161c77247238c5e11d20a3c1471dd9161e32187f10fde2afc4f482b1066a27d40ea8907161a239a28ac6430fe21fbc55b89e90b320cd2232c0cd03ba2d54703831b0e461fc43f78a8d13d23a8c702876d12c90aee02a8d7e82af161c15d81570a2a1194308884100151b5e3178b49001514560ab82bb0a2a11d4232851700fa39822c3c27d02ae145c15d8b988a2b0aec0ab84650a2e18bc68b4475810a10445b244658a2e116613e86131731102e17c822a82af0aec4f284f508163b3477c81571e4601f41a3415781062dfc0ab440b8576116404442bb8ab6157423a88090b0e0aec205800b0dad102e2758d8714e201541328b550dad0aee2c382bb04fa11d42c384eb09da361c27e88090aae119453885cf00fe197c5f8840b01590aee28a808909a20aec24b4587901211d42c38ef90daf15742ad807f1cc1197e36185728b0f202413e84750b0e3a5a2f4c371110111d613e85171ae611d474a840f0bd23b3441685e08bd326cc2c3c95b0f7a24b223ac7df198911664598c9e88030dbc0a98cf487430dc439c4335928e3a2c1d043018b6a00fc200408984fa022419a86d7060a27441808e64866b09f404489b28603022436b827d066a2dfc317883304bb2d2476040898dae02245c880890dae29e43ed86d7011214342c389e504ba3bc4413864316fe2e5c3f788e10fd637345358a390fad097636b80890a1a209c13e85b30112161c36b850d13ca0c1419a8b7f10da2d4422c8be7172e08f442e88e10fd616246e68d150ed62064006864319e62c743f887f70fde3bfc0e28ab70d9627a41168b750e76097c1cc85f906220d3c4f040898dae09f4180860703c202242f480851d6214646c38515108a11d431c825f04ba2d5403e45e981120c044a586070dae209c28c8d87108a28141e9c087082202042e680cd0df23872044c301129609f40f0860707a62da42f483d10112069440b45e98c0e279420885191b0e2e3c422844b04a9022636b860716d2197c04443d38602181c36b86a50602181c13e81e112960f4c04286d716f206842f48c7487a7275c36b830116f2252c4f586430fe21fdc5468789140a279427e83d317be117c6548e550cca248c4ab83c3119a2d5c2cb83dc940b0c044a5827d03c21b5c5bc8e610c0e1b5c32f86a4904f3a241a3465f84fe3a2441385190a2a211432f49eb93ae0c044a58ea48bd313ec7768c710bd20a9431c49d78dae0c045bc89b4929709f40f086d70c0e0cd431780650bd211d431c82a51dd61a92436c6d7066a2dfc317883318ad21062e2880b82a213ea180c80b1e0e202c4da86d70a2e3ac4180480b8dae0cd4419880b1082184468b48418dae0cd4419827d173120ce28b85ed10d9202e13e86d716fe184c0418b9906033a2418042558b9a095431c46d784fa151c36b89b2901315742ad8b7f111d1fb617182d88daf14cc2ab854712de26bc36b89908fbf1a5434c851710662e2c2f585cd17e613e23ebc3c315f11f2e1b582c71b8633d4307860d02a62e5a3dec31d1bdd1e464f386848edb266c586894e860b1aac18246a98d523caa39cc6c30d3d197e23a86388caf323419b8257062d19061ea8dca8577031c15d429f858e0dac5bf8d1d053d18be2ad8593882239b22c4c00b005511665bf8b490fbe06340aa8458853f2d245cb423b84760a7c147427d84fa1abc3538ce2850b133c554427d84fa0a145d785890ae60ba432b80a308cb156c2ae8e60850b34445bf828516fe344413e85df08ca0d3c720869d0bea18445cb88e1001629ac3f58089101227fc3ad86cb0e7516262c48e670d4116265d78547136a151c783440b815e26d45ab880b0e9a2e24496427d84fa0b1c2b9840b1a220dac68e8b96881709f42b9840b1aae1a8468e89d6881715cc1b9840b0d3a184400585c516c9102e1b98e40850b355c68e888e84fb0a145bf8cc51a22162413e869f1a3a35ac2fa8b97160e002c77f8d150f96003213ecb7f1a2209f4720869c84fb17d413e4285850a132c2a3840a850b0a142c48baf13d50a165d785890c8218bc14285931672) (ReplayFast.packedGroup 6 0x1b2c3f78a39147e27a43f487f114ba35641d5834f06b60e8437985f50f1e207c39d8d6108c50eae3fd86dd0fde27a43f88a5d09c20b2c63782cd03ea03c407789dd18b214144fb43a180ee151c352439b86d61a82120c0770a8e09041cd43059a420eaa0fecc3f105d06ee03b854711260a343504157946e2f420a5c60f0b7101de02d812f136606ec03b815703fa0c1422a814b16d10c160ab81bb19662a420fec157037601dc02d841113ca0e845c784fd079e0c14321415780ee07f40dd82fb07ce336c0ab81a509fa068472d83ed815e1ba21f3c07703762da40fe82fb0b8a202c6f040fd81fa356a19ac635135d0c163f88a5d130226b44fd896e85f7002c6f041bb837626ca144ca5d157e292424041bb860a01dc14481bb0c2234740a5c69d0d861044308805b08ea279427d8b630296211469142a58bf60bea144c3050376016c4c0828912b6190c3f88a5d15122afc03b81fd054a2de433784e7119626c44d68335125a075c620882f0ba6165c3da42a58c22104434e8085054a279427d85cd0cfa382c37c82c284fb0c7418341bb932207f40dd86430fee1b2c13e85f5135e223c2d281e51bb6280213ec07703fa37f435241bb82ae2514273868b060a190c3f789e9135e09f40dd81f705950f4e16680ef0d9e0aec38c814303c10ede163836b1a3a2dbc5cb430580ee164c182836f03fa223a182c30500ee1a945b686a0874318441d0869c860b0c1430881fd0fea01dc0fe86a1111e01f47318c5b1c4d0c1603b830503fa1a7444783a18822278c7318679047a173215dc6eb0dce1b3415d80ef19b100be005802e866b256c575892c864b10fc1c4431f996e2a24310861f1ac210fa182c36f0d490bee0fb85a485ef0dcc70d40fb81f61fb215dc6f30d8a03bc20b4289805200946bc888684630e94149422f92ee0e944de41fd80b604bc4d9864700ee2dfc11882bb045e26444ad86650fde27a43f88ab70c262da4051827f05120d3c0fe8087129e26fc73d82cd01be205c25683d107da0f9c1168dc1038a3c2a15dc0770c262e64118c077010e2dfc30981fd05762da41a7828904fe1a741528e3d081e01dc32187ef13d226bc05189450c6a0b3406f8817095a0f4426283ed046208b417c81dd1062178215dc22f13210a962df8c8684fb256c1a8894484ab1c9c0ec422f82ae127402d8b7f045e09ac03b868b09ce184c0fe81bb8c861fbc51c8cab0fe2297454489e90fee1b2c4d788cb12b606ec2508d79147e22ba122c61303f908ee1e383c91422128a0f0c31f0712091418341819e1a10fc4fb831f07110546372829b1e2901de2ae855b00ee223a0a3c18d14d23bfa044c0250e1501de03b805b025d01de67186bb0aae264402d855702ae2dfc11786430fde28e40a88371028e14cc2ad83d50946037c2f485b50c861fbc51c84a301be0b64044895b00ee0b8c26f803f15fd051e2ab8533028d01de32187ef1472128c06f8029058e232c3fd86dd0fe22afc13589af125a0f2418e88f71426331c3f18c6900ee061c385415182a2155c4c884e70d16016c299855704d62dfc117866f0c861fbc51c88cb030227a43f88a5d151206ee01489af0bb625120a8c05b0a66155c5bf8151045d060643d895f12ae24ec25084a3079203c433689dc82a30544323415780b626020a8c7ef1472051e2508990826f1d2c25041038a3a24a2068c97515ce26ea044c9af12de2b944c8405b8112016c06885470d623bea068c05b0c0e0544068810300fa1f6c06680ad034a1a92081c1030112016c303827d03c206046c38519108a08ec0a386a91cc1040e068808900b6181c13e81e10302361c28c88450476051c0a8846f0d522d2436b81370b1200c4247848b080503460c0805b0c0e051c0a8827d0112078435481bb04aa01f44d980d1096e040c25640d18d4a0d3c0cd837316e203444da864702ae38144c880e91b25034626880c701a1095613e808900b607840a88147030206ec35486071b0e14644228e61047711a420882548377361c02d86070a322114354827d0c5e2d2411e885d0b12173435284ef1dd60c5c15283b5045906060a88eb1028e37b20abc7ef13d236920a8c55d0ab6223c0a3cb7f00b61aa4765413780b6022413e83390f96323432b8401057e07740aa81b905f600ac016881a823f381c01f40f7807a206a07ac03d0459034609b881b007a0bda061ccb11161016e02d8547011229e426480c3015232f2061c05b0a8e0c1413e8ee300b6328c044405b811209f40ab83ad00b603dc06880cd023e030c0518181037608ec0428151028e13d407a80ad09fa1224081864108ca00fa11dc00b17c618441e98d86837702240ab83ad00b6034407b811f08b106060dd85f2823f145c758811e81a3055c02d80f700fe02241d680d10e460e5413e807d17da3b0207bc05b0112055c1d6827d0aae156c2ae80f7019a002c309811f074206045988bf1015a13c40a5806717fa06ee133826516a906066c384eb05762ff208fc0cd0112145c2f088a3166206ec0c0882c81ef15742ad805b0112055c1d6839504fa034403f8bed1745034628b85770bc1016e02d8a011d96030e5bf86d680b7016c500808902ae0e5413e851709ea3ac45a88b31092602a45f18c8f0c2612dc1fa81fd0b0d016e2ad8a010aba002c13e805b0cbe055c1ca855b1402))) (q (q (ReplayFast.packedGroup 6 0x11d4005826109a621546e688e10786124c55384df1ba20d742ef86291dfd137e1308493154e002c3568e2f11c237341e184b7100220f46d6831b031a1ec426f8a6b0bbe3bfc58281d51459137e1eb8af901d21ea43d686cb0ebe18c45ae82cc896f006c2ff4261825e232433184b700161ec413088e10b5a3bfc40283a509262a9c4008a031b9a0f0c50687ab1aaa0fdc0c644b7825e23243338dd084c311d40058261025e232425b8dd109be373450184e18cc62c1a26fc3d7093a19ac33187ab10021d5444b84dd0ca912de097845f8cce2322130c00b04c204bc3c94261911e002c77f826110021d543d5845f17f2063222fc00b0f622b144024261801620143d88eff074a1404240879d140e098459f818c84c31e743c487971456002c3d88eff100a0e942498aa715ae238453581ef0b4a30e42fa845f04c1124e44786b90926374425b87551be912de593885d06f60b7a249c00b00361bec464848f8cd61eaa23ac6b9111d11be25f888e88cb1fac44784d508c911a635b85210f15101e2038b0688cb16ac67d445988da222a22bc7550f5509ee1ae82cd0d26037c2998b35077212c20f1c1e304f608a209ec4b905e204f40698d3a88ab231c00d88e28893198c4a8801b1285101e2e88e228807132c65e43f78d662c3c19d86831072385c0b983f6880330445a3887087eb22144c743d3911212141e0c979074a26fa1dbc35d12850e8667a8b1306250dd6290879086470c8c08440d78972035a192ce1f00cd0c1625c830481af029c18284b901ae0c8e04281a707a236d206bc109092a14a41d840a7892e035c053830588ae289217bc6830d0a17b442842d58ba61f02169c6850bda2132124c3bd0782277a104c59b0c4220a4124820916f90b26672899e855711244da429f8a96371213ac6830d020cf4426426d80aa36a212ec7d1090909160d382418ac6006c2b34233803602ea107c6810862165209ec0d505e2134c6c2813c838307bc50c8b4283771ad4341868102db1494451415783aa298a08fc32d0a021e7a055c6b71569028e6ae82b280ef06240c382cc80b7263415589c0803f191452b8d408037016c09780770036007c308862f11263a5a00fc01b003e01dc2a3869d0d42184c760836f023e3a5a00fc01b00ee1aac4e88e6500362dfc12e401b80ee151c00f8a99003e006c05180770a8e02ac53e8e9e814701dc2a3801f0146006c53e89cc8157028c03b854716fe0edc53e83048037007c00d80770a8e2f440ab82fb034a06840b6401b814602ac0dd80770a8e016c27382c90cca006a0ddc0770a8e016c34584e70a82253c1d0826d17a2055c06f8d1302db2aec40b84fb097a27ba055c617014601dc2a38b7f076e0c12051c0770a8e2de40dd86a1023e386c03b854700b6144410781bb0d420d3c05580a3023e349c668818d06ea1624321831d0fe21fec6638abf0dba1e840b68c1b0712071477f829105ce08ca08fc0770a22224c0e08e0c81572af46bb8688803f01dc35886ab003e18bc756801f0156199400f862f00ee151c05580a30c861fc43fd8ab7157e1b74120805b0c5e255403b8087010a151c68e837508221ac45b0895d0b3621ac0e284f309f6254c705840705a6047a120c05b00ee007c05580870c5e02142a38d1d06ea0d3c2088923065a0ac41598dd718360e2467781c5015e06ac484829105ce08cc115803d05aa312c5c940ab80ee18bc20880ab048215f475f40ab80b601dc3558d1d138e190c3fd86dd0fde28e43fb86cb0fe229744cd898b069e357c03b86ab1142217c46f805b1316151c3178411087602144df8b6509e6027427e8e590b0229d41218bdf074e0e7c1dc81f31af2064c250401f80ee1aac358854701560a7c122832504ea265c4b089cd11ae22644e182f706461a942fa8e1b0c8e1fdc3f787fb0d9628e436e85a5022e007a13ac0ab04ea0c9603b8547048a0f4c08382fa84eb01dc2a380ab0d560a7c02d801b0cca09d20a3cb2710ba051a13ac0770a8e1aac12289c7160e190c3fb86cb00ee379c2fa86ab0b4a07946ed8800803f01dc6f385f506e6060c34584e7147e169407081e5003e128a00dc245058e25544b2895712be349c00d8de70bea190c3fb86cb0fd21fec36e87ef14721fc452e8d27030622e443d88371abe28fc18f85d70ce60c9200dc6430fde28e43fb86cb117221ec345834f0d4a17d43098d27030628fc2d28275003502ae03b86ab0d620c1475680770d621aac1828d9b00b601dc35886ab060a139c2a382c907a6190c3f789e900ee151c05580df059a0d3c2e28b6884db2594136864287a701dc55d8817097a0f42164c68b0742364c33286470fde28e44f487f70d961a2c41b887b1172255c4af8a3f05920b2c16689e103ee03c41e380e109410b264af86470fee1b2c4ab87ef147222e443d8a3f0d160d3c1ad835901c2128c16483ab977e16921d0c94f138e266c4c588df10be22844b2864306a21fc43fb87ef0ff629743b187e90d9627a451c86dd1abe2a8c16681f703ea03c40778a6f0942038404c80951a420f4c210842314e90c1602d8b7f16922c1c6688b2700162384553876b103200840068031102e19146e687f70fde1fec36589e914721b7451f83ab0ba2175c695867309ee0f9c1a7835b074227742fa877d0e760c121f3c9e10712186c69043ab8fee) (ReplayFast.packedGroup 6 0x1ad4315828682fb173431d846b082505ae35a81478f1621342f2868304b214443038d450267121c2e68525082504c6134869f08b61a82096c4ad09860f4207cc0f90d6a04b4164411f823e1a4a096c0f90d4e05aa08fc6670bee2692089c26503bd03e619d8685113e01840be870c81770564559837d062500be040807f00fa00ba010c33b1b3a1b82006c7d90579002e470800b164e217408988030db6002c0898803005e3b0401080f91ba2192c3f7880d164e217433086670cd220043c987ab001a373416f8b9b05f6215429986930bea17dc70d85e519fe38fc569840f09e20bf46cc8317026204b411e8eb4801b00bc76080f91ba2192c3f78a390fee1b2c0068ae50d1a1cea006c7eb111e03e4017800b1ba2199c3c980bb0cd21eac33088010042144400685e50d6e11cc344833d0501003600580f91ba2198440086670f26044c0178ec10c961fbc4068803164e2174006823905bd044e0178ec100423bfc07c8dd10c961fbc4f488d081f300bc76086490fe2006c46484e1157e002c3d8802f1d82006c46480211dfe03e40c6864903aa0ac43fb87ef0cd62a4c4f487ab172e07bc165837f042103e6699888f01c71aac243816d0d0500ae35580da80431ffc01081c1160d00860058021100a03e46e8802b0666223a015c0f91ba2002c099802f1d82047c00686430ff61b743f78a390fe22afc010880501c61dac40c8b2706360acc1c4838b056202bc14a81cf005629ac66a8113035a223c5418dcd094a29bc470402b8356002c010880500562c9c09a84cd111d04ce099818d01f237446d0888e8267002c01081331009047e0058021100a047c099c521111d047e07c87731ba1008607c8dd10016006c46481330a02200444786ab09fa008456d818c804300bc76081470c8e1fec36e87ef13d21fc455f8a5d01f2374400d88c90266223c28184ff01c6081c005876b1032008416582cd0afe1bac39481c7056a12140df81db089a0e9407787eb023e37320e3c0f91ba2006c46481330a06002c40c876b09fe038c0178ec1028e191c3f88abf0ff61b742bf89f70e3a1fbc4f482cd0a02200444786ab09fa02f422985c2828f03e46e8801b1192002c0e3413381f2374400d88c90016071c00581330f5603e46e8801b0cd62322099c147031a00bc760813301f2374400d88c900161ba432380af0fe21fbc52e8a3909021ec41d287eb0cc6200419d8e2114d62ccc1304147805e3b04071800b0ed6206401088e10c861ba462287f10fde1fec53a80bf157e27a436e82cb0afe07d468c87fe826703e46e8802f1d82038c103800b00562c9c0f88803172e1eac0a3831d198e1ba43238a6b015e1fec17386dd1b3e04ca0f8c1f1005e3b0432387fb0dba038c1c4838b03161ba40b081ab0fde27a43f88abf14ba02bc005876b005620640108b2705960b345e4809f022629ac470813303ea0bb40c6857f05a507c60178ec10c8e1fbc4f487f114ba1ba400581c11002038c3b588190042059c0f882cb059a064c04f88e103ee07d4169cc590886111c59a42619b9a047c44741f1863603e46e88243111e1aac426868481c703e46e8800b0382200407187ab03e21aac44741f1911e036e06d827481c70d3c593885d05be038a0e0c0f9096e374207ccdf5001607c400680f90fde203444788e10bee070433485330cce1eac3c982391b66179a11cc5110d160dec47085f7038214cc6bb86870bda36e20f8c88f001619a422b41c1964e21740058693069e0d7416f8802823f002c25e885481f300bc3238ec081b720ac1694031847a2132017c00b111e00bc0c68031100215dc0dd40318cde047c73a402f823e3744447802f0d6a37d2017c11f1ba2223c0058031001a2c9c42e80db1dfe03e4401802f0ece0bac53581c10cd21eac16f834f0cce1a4c3c986610a660fac40041c190060bac006829b102220543cd86dd05be0d3c0f8838910020c6c342886509fa2ba440240f9823e374422f800b0062223c06d8eff023e374400681c114d613641ae812f0012101c3d840db81f22a9c156888f001600ac59381c114d60bcc2ef84d901b5070608f8dd106ba08e46e6888f001603a44ff86610eba20043808d3f0cd21e4c68287aa823f223c005801b0d5e23240e084cb09b213544028a6b04c2047c400800b100a02f43f587b1074a33f45af86c684c3223c0e084d50fd61364535800b099620140c682391b9a2c9c51a8aa701d2002c018800d11c21ec41e183a515f2322c3d287a9156e1b2c2cc86190e75070644786af001607043d78261031a0bbc32c4261801600ac59382ad04c229ac17985df01b5098611c8dcd0cb2195417485b1154e1fac47080e9078612943d487ad0d961d7c39d8b590599070600d88c9001607040e3cb97091d07060058031001a238411c8dcd0536223c357876b103207bc13080e901de03c45358acb031a1194165834f06b21a7c35085f50a6611bc53781c7038111be40385a888cb07bc3ad8a93042207543ff426191c207bc0058031001a08e46e6829b111e1abc1308701094614cc167875b0eb21fa43b886a10d3a0d3c2fa838f0c4606ac65d426183de1d74167423988de38b2018c00b006200ac232800b04c238bc6e6847514d6137c6e8826109262a9c005823910021acc79588c90a6e2c643d58755111d08e626f823888eb)) (q (ReplayFast.packedGroup 6 0x4ea045c0bb08fa14b40b785ab0b5a1acc28e86671272270448f813b00b60754045451d9342263c48889a312560e9400e81d511ea16743a287bf17fe311a111c22308fa2b943d28abf0ab624bc0b5895c817714b401780bb17fe1d54101cc010a8102ee0b785ad040624c44dc8917074a02ec0ea8ee5063a2e72101c16f0b5a14b41fc82030a3a199c4a8451d8a3a157633389388a3b05bc2d683a50d6615740f781231a9e21621fcc9a11222250c4d189ab125607bc0918d4e820b0b9408283f886f720f458f83b0824b134c0b786b3169619640178533144a12ac0928495092e14a465f4103932625ac4a0890f132a255c76281231b5a24a2017c52d0206280c01789a10407199c4e0402f8206280c01789c91c4a02ee3aa89ae805f040c501802f04061acc0b785ad0b5602ec1bd89510ac2147449d456182de16b448381d50d662c3c23a84fd149a34221bdc16f0b5a040c50185ab0ac20dec23a805b10b115861ae87770a5a05bc2d686671221080e0b785ad120a248476289230eaa24b2017c1030d66080c017892c84071d5c55f8ab70d6605bc2d685ab0206280c05d8561120e080c5af8b408ac305bc2d686b302461576489802f897e00ba091c75b0d962a4c3ab8ab703de2c140ea8cb907b6167205dc971124a242c49e897312f607540f7835d1a9e02ec3ab85cf157e2caa081c52d02de16ac08184750246155e0d989528247040c35981230f1614844d64123820611d40b785ad0246255c4948941121e17244ca4123820611d4296812312be19ac4d14123820611d42968123081724ec3358942824705bc2d6852d020611d409183c3160a0fce488866b1211055e49580dd12b1048e3e9870115c9040e0b785ab0b5a040c4be8969121a261449f8de503de0f0c3894103820605bc2d5875512de05bc2d585ad02ae18cc3d486cb0245055e3598103161e13f40b785ab0b5a0e94240879714720fcc0ab8ae508163554487415782de0e942d6893102ae245a081c52d02de16ac2d686b30aae040c4aa895712a6156c4af41038a8e040c0d945478cd625fa081c5570a8e156c08145478a8e24c22adcc970435155e4ae899312e226e461286d915c9151e56289168a8330244b3452d8d663cac0974527826213fe080860709fd11d635984751079147633489508a3300d45bb4281850224a2154c92312aa2574154890882df17940b7451586ae2562056c0ad00f9072e0e584e11ae113fe34f81a90d39040600582410c1e2872016c101005913c64ca85371345080e49089471092241a0b7c6b30d021a0c0bf865502de019c12f863f0af616f4267820309d505be29285290591008619d8c1f062e02a40b7802082f335ec0318179185506ee18d817c810306ec040826702f913be5848573174e002a275c6810a5a1a0a067c0cf09d513b6426848689d70b8c15f44e18aa2154c00544a98c12182c005446b9a0631ea045c59d140e1fdc23e8a630c92274c04589ab0a0226dc0ef89d488bb1bac6298d1883bf1ad43a241598d6a1a02096c5f91d0e187a089c6c9073a27da05dcb4115021dda03fc07f010e08fc559831106ce0a3447280bb05860afc09681df022612e40328bfd025e104a096c087095e077c08984a900ca104c5fe40bb956608fc188836711ca0db404180a902de036405d84b9144a150c773407f80fe0af415f87d906220c5c0d08159001501fe172846b0fb20b0c03e88a701520c4c22e800b035204b403f445d810a11741be446b86220c5c23581a111ca002c22ec55f161219442564159815205bc06c81590972155422e8d6c89bf06a400544b7954a2b24697449386720ae424a8433092d123e1b38d8c88eb36643598529161d00662d88019136d082662885d5041111be56d816d02f911ae18b831103420df2164c12f0591119655b8a5d182d117e2b0800a88af0a341b784478c22002a205c92515ca24a2203c519025d032e065807c87d7282c03e43cd825e34f21bdc9c912a2247c762896686f3035429184948103213456d407f83522e8203ec07d010201fc00542fd8a02120217dc98d0a0226aa179c41b0f8901c625184a101e601c41e642d38cd219ac4ce801b131d0a1e4af8949161a23ea140c8f3121e25ac4be801d132503d607a840a84cb348c352426185c6308211cc0d303e3133465741db804a009c1678876838f148434241c19536002a017c02f0cb106660cc86b502fa0c6c06d8adf0ea2299c3a78a07017a07040e3895283831ad40e041c788fa070409781b283830e9459d84fd180d06ce335896c83331ad426a8cad02220ab417a8658831b0dcc005417d8d0a149c44f416b855a0c7415881c118ce3a1206ecca5122100be35a878b0bca149442685110d06097c12c817d005e06345fc816b12721ad406d89230f1614444958521124e179429285270d06213412f825902fa24c4304860b09fa0de432985ab0b5a24bc49280dd020614dc10d40dd8016315456a81b31dfa066406e8e5a805f1ad42f2878b0a4a1444341884d04be09640be818d06f2194c01741c19096260a017c6b50bca1e2c29285270a221a0c426825f04b205f4304860b031a0de42d685ab001617d418d852109fa2fe406d83d1005e02bc06e82a105661d143a787490ea21b2c4f48a6702463a9c4fd862c805f00bc63e8ad503663bf40cc8e5a831b) (q (ReplayFast.packedGroup 6 0x3004333820b02ba20b42c7420b9996142c2ea82990f661894310878d04150a7e337829f1426199c18d89670d5605f214fc9650c8e1fc452e8abf01462adc41b88b912b225741b180711996075c6a58a5080e3191c3f8801b157e14444ae896714ba028c45c887b0906311453a8289089a0c6c58e85cf0d1201c443a829e86c7088441040a3817e028a1a3c669053e255213dc5f704f50a7e1138c010a2219a40ac89630bc2248c4ae86b712c219143f88abf187e2adc6288a5d106e22e443d86670cc207f42e9836319962c8414440718cd2089c35b89610c8a1fc455f8c3f156e31443f78a39101a1fdc5498a5d106e22e443d86671802198429985790a8615c4205895712762cf40fe80df0ba60d8c6658c69017a27ec476807112a60a7c48441578cd23004113895b02ae145c343831b0d020d1c28b8d51195e15c443a4347815e3a54509840f0bc2248a0abc5170b9e17b4416895d02ae19143f88ab70b320e546b98747068e05ec2b88b1a8817256c1138c010a2215941638a9487f311841f143f7815e02b2038cca703aa351c02b859d0baa0b541cf845d0e0e1e0403843f38d5607042b983e789c21a821f0c59b0b32073c08943b388ee112c2a584aa87371304614437b8d4e1a7a1b9c60307cd07ce78281f2841301441044213893a084a178c01b0ff902ae29080aa819b006c5c0407d819a01f20a4c14900f9053e0a7807c818f031c03e415582aa01f2054c0a900f9027604e807c855309642e642a78a9a1b0a14fc03d13b50a064c5866312fd088e1d989d4824b0494490421b95ca25b2109cafb1bf2128c57280e911dd07062b983730381072e35781b706de0db40e041b78d5e1a8434f81a58c2613820cfca3d1309055e72c846a828b12f414f413d828a065c09e815718850316062807c8337199c4e74197939a198c69a801b134904ee02187c702762d2a0bcc1ef1971055e0ab81790036198c4d241799a5a055a0b7c0d310d1055e4e68157027a1974607830301b626c20abc13d09b62b2a0a5c2f7067a20ac4288680828b13644d8413d8d6a26c209dc2f1098e2ef409e858316cd04c628684cb0a86065c52d8c82824b0d7449c410586de002a080c29b03de0402081c76519ed04060ea8a1b042217d4399869f13d20d3c3bb40fb8a9a1a7206bc0d701bb066c6bd40d79af605e40db40bb8c22184c005408b828a2f6c18981a5096100be432801d805e0074359808b01762b0c25c84bf130102ee05d86b3005e022c626801d0a5a05bc2d5810109720dec05340bb803a02ea045c01d011602ee3aa84751301022e017801d0a5a05bc2d686b3011602ec484895912be25544ab8c1911da03745c680fb0a82052c06b895a81f700d41e18537170e1b7c2fa87330f0a17945fa8c2307c10376359801d1b5a255205dc01d0a5a151c045852d02de16b405d866b134624ac4c780dd0e9228e46048c8115c9035e6a2818d039502ee3598dac805f14b40b785ab020a11d42ab810502de16b42d58043017603ec3e3802f0a6611d406b852d0d66040c092873b0bea1e642a0853707f10496082816f0b5a16ac02180bb01f61f1c23a852d0f9a1f5455f875f02ae04140b785ad0b56010c05d80fb0f8e00bc29984750a5a1acc29b8541066a287429086270d01041606b80bb003a05bc2d585ad0d66260c4b4890d127e04144be8a031696263449381231a1104161e18a0d12aa1d544c040d7803a05bc4c285ab017616b402180fb0f8e035c08240fb824a02ea06bc01d02de261405d852d0b5616b402187c709e200ba05dc0bb0d6636b405d80f9003a14b408040bb803a14b40b785ab0b5a02ec06b847512d225fc4868985127e23c4742819f006a084c57a8a030275035e00e852d02de16ac07d898501ae00bc27881058436272207dc01d0a5a03ec080c97f0cd6255207dc52d081605bc29685ad07e605bc2d5852d0aae05bc2d580d70a5a03ec47a866b11d903ee1c182d312ad02ee00e816f0b5616b448a89711372260c4a388f901ae0e0c4c9401d8d6600745018101017604c410d8bf909fd02ee00e816f0d66052c05d8c13142e063205dc01d0d66052c08080fb0176280c23e816f0b5616b429984e109ba2b0c1118280820303ec05d801d140611f40b785ab0b5a1acc3aa83f709ba0a0432c82f507360dac299869f0bea382207dc01d140605bc2d686b301f61d541fb8105005e14cc6098a1706de040207dc01d08fa1acc07d821b0e8a179429686b30d062c7c275421b990200ba07dc01d140611f4359810b01f6149a0b5c73b134503ee35985f11b4e0bc40858a030a5a05bc2d6814b0cfe0a9c275842f0c76183408088eb01f504161cd82eb06d60b640d38dbc817705bc2d5808b0eaa25ba045c16f0b5614b42ab401d82de16ac00e852d12da199c4bd401d88fa00740b785ad02d602ec082801d01f210040b5808b074a05bc2d686b30436247c4e489030a32254210dc01d01f214b460040bb803a022c29686b317f202ea0b5c01d011614b43598b4b02d602ee5ff80ba82d71acc36a40bb935e264410d84fd15b5022e5fc89ac803b11f40b785ab0b5a1acc05d808b189a007449789ad11f21d5405e82a902d61d445338c970905007635980bb01163134296816f0b5a1474488892b003a23d228ec16f0b5616b423e86b30176022c626813b8cce) (ReplayFast.packedGroup 6 0x496331892b0036198449c410589c20412084c109025e24ac49680710ab90426482892112620bd408484cf0cb616ac49987bb127201c449641099242241417a893111d224941c189290972196c32c85b70d7224b2081c9210d160494639893081af03ec25f80d7021204cc2b5851f0a46289466681028267343c4538304821303ec25f8133184e12bc2a781b30216042414f41b3897e07f46164133985a04cc09ec4bf198104ce25f8c2d01f604cc1d78259197d04ce25f80d701f6029a06bc4bf01ae30b432c82ef0b6d042e25f8c27095e153c08481038762125a06bc6b501ad021604283d0820301f468740fb81ae1ad467b40dd8d6a036a06bc4bf00e234f42a18db70a1a04ba040c5fb085501c603881a5010201c40d986af0d420a3454e8447010a0372040c3dd0d5e006c14b843301020a1c0e5818303820c0c33589a312862444080892a8103072c357843300e217d400d8183038221e44a789c714962472038c6af01f601c406b86af03661964177864d1586117400d813c80e306dc357845d0366035c5618071020602044a7410381ae1abc22e81b315861934085810300e21a741a78533026629943ae87010102266c599890082671abc0d9865905de006c17e891082071abc22e83e881af04cc35781b30c9a084c22e81b50b5a040c06b85330a9a060c00d826905fa250a134c2d3003619ac58c88f481af1a8c13480d6836b04cc35781b30c9a084c22e801b0b6e09c409ec5b7003a21e418641338d5e06cc32c8433042604f41bd82f5069e193422e818307ba006c0be81330636173c416805502ba06d40bd859507e20fec24d81350a8e037c04e82d100362e9417e892a85a3241448388ad10de0b345408530827b10cc0d9864d0b561abc32c821308ba060c1ee801b05ea04f422f82d110f22472168c6af08ba060c168801b0ba20bf44d4445f8cca24da22ec69f0d3a0db4270420f8d3a16e4270412b8256083a1eec01b13420bf633581cb00bd0a1e35780808367072c0c184bf03660b4a109c6af038106ce35781c10396060c26a84d9036625c44dc894711f20f0c59b8af88367072c0c184cb09aa136400d8287003a0f7452e81b3042624fc4a1894f074a0bf2109c4d909aa0a1c22e821287bb1e94109ca9d0a66084a143c1cb0996135426c86af00360f744b9898511f60e9422f8757050d117e4c28a5d09022bcc27e819f15b624c21eec01b09b2135426581cb0306341c35783dd042614cc22f8ab715a221e4335869d118e25b44bf85f50539117e0e5818300361abc26c84d51a0e0f7410985330f9a06cc591873a87bb132c26a87a50f522adc3c486cb08ba24fc49e83a507861cec1ee86190b3111763d6875f0396060c26c801b0cd62c3447a444d91ea02f44bf443389aa16c43264105820a1a8207ec3df1bc603f4005442f807a135c0628ef70271108e2a78ac684ef169c13b85a288370b8c686440b80c611c4219819c87c3043441d43df8abe117a1bbc6b1176a138434e43478ab21554005429f8a3e2eaa01bc0510846106c1f08c35006d09b626089d884b3018c216819c838307040db420b85ee09b456d40e787861e1c3d284a51476039c1ef41fd8cb20ba42db419989a6196a0c1c05f12b505de2d78bb080bf017c0acc9651db201c600d887880bf01c402f89670d56051c1f98d0b12c224ec491815912c61a04226852112be17d44aa895d0332286c476890909b234c20acc95d02b214844aa805f12ce1aac0a389611a16248c41b88b910f619143f887f70ff62adc55f86cb0dba30fc0be844d063617d4309861114fe284c4af8d27039e02dc2d1853109ee060c16a86f3078a1b120acc05f12ce01c4243405f92ba3004288807102b2258c02f81570d0e05dc49185e1081e25541058a75072a0e9421c846d12a505de1568b1f068d017e038805f180101c60bb83f312ce300403889630d6a2ebc097407182ee0fcc4b38c0112ba17ac2e7815712aa082c038892311462c7451186e882ef20b40ae85ed109a25742f285cf02ee258c12c86ab03fa0d3c1bb8955053e10ba1bbc17712c625742f286450b9e20b40ae82590d562c7468589230fe22adc2cc8a5d117221ec105882284b3258432287f1156e16643fd86dd0fde27a440687f70fd22c7449d88b910f6259c2008157081628842278955032602541d3859e83fb173c4ae817712c624ec2f289610c8a1fc455b85990fde27a43fb86cb0fd22c74416815d0cde22e443d8d0b1246075c0fe896717a2257c4ab812d03a2167c20c881f0bea11320fec6450fe22afc41b88b910f6199c0ab81fd12a905de416815d0bda21342f285eb0b9e1ad40be817b02ee09640db89671802100c0974259869e0ddc134844d04b21a6c6808956889b006c43c8965028e04cc2e7882d02ba1a7434f854d069e10be4ab8259803621e44b283f3127625740be831b12c2342c4918ce9121209644b1810311da00bc0cc895484b320dc45c887b0c8a2c743f887ef0ff6075c55b89e90dba07444ff82cd071603bc0d883e10e3904ce0be801b09da09646ee8132853f27cc0be868102f620b2105c20b142a0882105c4fd0cde20dc45c86430fe22adc10583e50b3a16642e782511996199c24389668417190c3fb87e9072a0e9423f820b053e248a105c95309fa19bc41b88b915b62fe4355896112ce))))) (q (q (q (ReplayFast.packedGroup 6 0x8c0c040e180460064070427d8032008c144427780460c7a044c019011107ce00c81f284e3006461742698032178a12ec01919f109660118019087d08de00c829c8193006401180c8842b006466542138032008c29842118032008c68d420f804600645bd420d8032008c36941c9804600640e441eb8032008c2cf41d3804600640e941e78032008c41141df803229ba0edc0230d99072e01186c482f3008c00c89dc82bf008c00c86f682b3006401186f282a3008c00c8384828f008c00c86ec80eb008c00c8074827b0064368410580321bba029c01900a503e600c86ea818700644fb409780321b9a048c01914bd01ee303820e805302440ac40278cc21122012c54b0a9e002a011c895004e008c78287d50e7a224401280971e0a22443ea875f0fa6291407c81050186221c03d8bb9005221fa03dc2e903b500a6061888701f20414011802900f5009678288910fa62914061888701f20414011802910e600946c782ef10fe01ee5458c5d1105009607c88731e0a22443e68ab70faa04140618887004a21dc1728ac300f62a2c26181c5110628a443f40258ebe009c01282ce80f72d2c1728a8b00f504160148027020a294c44e4105820a229433088a10d6a2232082c071111903e644e80270052294a061c0270052169c3e987011955025e65c886e8127017c048c8790cd626a2036c6630b46268a035c36f029e0c4a034c505180900be00c8011193200ea00ec0190022008c4fc4019803200bc46f4019803a236c03488c700d600640bc4069803a01a446d406b803a236c09788c700d3232c038866711c500be330802e803b232c00e88b500d6238c1ae806880d701ac03688df011f1adc0a3406d955e01b2046c6b106ee2ed4306810480db007445a8091011e0e3c5fd834f06ba22e447186b1176a0f9a035c0910126235c465806b11be190c3fb87e90c4a1744467406b803a22d4048809300d2190c1a8835d0fee22e447187e90d56188c2fa845c80d319145558f0c808f3664199401d803a011c46b401d803a22c432387fb0dba180c18e88b90396237c3aa88ca808f007445886470ff61b740e588df0fee232c035806c803b007445682e1008e01a446540479152007445682e1011a023c32187f90e2204840578047057d01ae3f48cb70bee234a034c01d115a01240358069119d01b61f988e280d7007421788ac80d3230445e8643074a04f2024c0d3117e07746e340459d6e0b7a00ec01d11b6290c00e88db018622c40228047955e025a022c06900d6011c03680450092283c048808d003a236c10a81ef116a31240e2808f057a0b0c17180af11522ac432540c3840e0ab4061801d0c8a236a061c7f71526030a00ec15100d201ac023806d008a0124507815f11be007446b85f7196e1f9c39b8207018603e433488b883970cb430140978636180a017c66308a9006635a88ca800f00bc04b8007003227540978d38812f001c017801913aa077c4e789c10ba2025c4db832d09aa34f4286883b16d60e54504874e812f001c01789b709aa2aa449c402f805e025c4bd802f131a04bc4d589c1136e273c0e589d501ba15020e5c50115b900be0e5802f136d077e4db84cb041a001a0e5c9b7107614342658ca105e23b820bcc14b175d057e330815191c601c4465413d8fee1e2466740e79cb226da053c1d502120544375407f82f602b202ec50d02a6152427a4035818e125a007c15509f231ac2b440098cc226a2003c9b7123e00244bd8007139e1ae407384cb139200d456189510276240c0078c2d0cb20de402e810b077204f450682b900fe060a02ec47104b100d6004897b123e001c4e780e7139200744ea86b9127227040ea80a7133a0f0c01a89030e8a2fa43e68abf11a900d64e789c9133a0f0c4e081d5003a275447188a5006a0cb40af8395107626ac15883c30e9e2afc365805c82bf2a1c2ce40a79272001c4e780e709961ae4004815f014e102c1d8415f81ce001c4e789c91382247c0ea800912f6132c00e89d50d721d144a8832d169a2e7439a87cd02f20f6c5f440e7800e273c04bc01d0799017613b80e6800f001c4e04043818e1252007c95107062672003c617001225ec48f804310c6229400789d50d6a03740be846f03060c6c49c829b03aa300c3a78749157e281c54989e90ec21dbc02e80970422240c0ef84d901f62544200899d1616079c0f5838701be03bc0d581350d8a001c0bd871b0e860d14229824302be08dc13e400f8012185c2e8866f12f6226c69e812f0a1a3abc41d80d7072a32844ce85991d061efc0058a2b047e18f42fa873b1391002600486b50d72072c49c8d3d025e01f42014009801e16ac004893908de135410942598a3e0672109c9d5123e2724561895103de27044e784b7038a3b5432c83cd092607f603e82c28013003c2d581cb01ba135400485408397247c4e789c119e62752017c071181234f4017805e8013002409741c78cd2060a0ccc31106d20d9c005412b85d60662017c4cb0d6a19642908375038e00bc24d812b1b31070655b8a5d04ba16720dbc4cb07c2196a0dac64f138d04ce1f58155091e13e453b800b19b62e2a092c15509f104262ea859a820724140848935024a040c49c4125824a24dc4828109126a04cc49041b38d3a1a7c1b683de826724c432487ef13d23b14491802b1259) (ReplayFast.packedGroup 6 0x19143f88ab70b361fdc13786cb0fd22a340888675027601b40828254822317446c18d2906620a22085c009134e174432287f1156e268c2cd87f70fd21b2c096859904de1fbc4f48a8d108e10640858d830bba34a4198828901861ddc086c35b02f1042e2e88009134e19143f88ab71346166420c859b0fee09bc3fd86dd0d961fa433a813b00da1c9c3bd8105070a04cc30e847d02461422082c6450fee1fa42e886cb025a1fbc4f487f1156e3144779816903d5030627086c2809320a41654039838a002418d803912fe0124594409f858e24442268d81131e268c2fb85a50c02027a058ceb7063102861458045808a123a04fc1bf0619023e17f808f0a2a26ac1a889430cca26a41f9899e811f01e43f88abf15d60c7415987fb0dba1fbc4f48763156e023c2bf838b071232144888295134206ac0b0831d108e073c04f8247060e061405081430e2e1c6438a81db027a0aec1ce8598813f02bc42387430e821cfc08282bb0b320e9c1ce83a312fe076c4b6809f01622c2c47a894309a20dda047c9a50cca26a4334899f011e26aa034c13110f100e608882ad049e00244d388470ba2190c3f887f714ba2fdc3f48a9300d204344a18331012e030c3ee86e30072030459687c50dea1984220827302150306034824f027a1c141448003018219d4241410d863607143f940118012269c2e8898f0c861fc4546866512b229740db80690fde28e43fb87e90cde11f40868011165a1ba42408b1d0bea34f41cf81d31b8614cc634410d8012269c2e886430fe22974488810d06360cb449582e10cea120c4558b1c821b244400489a70c861fc4546866512b21fdc365847d0cee19844cf82fb033e04344954227831207aa0dbc5071aba360a04ac7ef14721fdc3f48099012a2cbc40f419f8d160dac1708b1705ae13840f283ab1392006c4d1418981e20b340ca8b3c82df124424a83ad0196019a007c517001d054e03a8dea828f244400d891e826704cc00489a70c861fc43fb87e905a61b2c55b897f0a0e1414423813b00da030c1c682990bf218940ac878f08c621ac4d0406d810205e430f843d00d904ee3fd86dd0fde27a41ad8077071504ce2e889a0821b25fc3388abf021a11fc55b8599134104c63378d3d0d62181c0a9412b92fe02f452e8483157e043633a82b28023191414d87fb0dba043414d86450ff61b7409187f70fd200443388b2c82470cc475d40118c8a1fdc3f4812b05362a4c00887fb0dba048c0c48675072104ae2eb82f28023004400a8216824709e432287fb0dba1fdc54987e90536048c03a814702a205643b487210f2a199404b85d9065e1f14330839108c60a741b281b103de30ea091c66f0bf2067a086c6750711042e0f7860481af094c2278b1c80bb04342e64035870e0f3401a80d7099e16ac17a403581ae25e409184b905ea16b448e805d129e271c0f7803512f2048c182838713aa26d46a7851f0eb6042c36583b91609048e02e894f138e00d4480899b02460e0c48e412381ae16b417a84cb136901761c380d713aa089c69b813300ba101c6c384a9108a08f40aa85cd091e0436208800a81f7058c029c46300a61e5206bc16f136a0e1c0da89d501ae3c9c07d883b072a1434201807d1c6e04cc70040fb880600d41c389d5050a36bc2d88c770446253c0988a791ce214cc3ac88111a81035e4df89c7070e06d401a890107ae203c06b883b1db60e54177891d0f6e20ec26585cf021a296c4304035806a0e1c45b85ad0bbe1afc4df8035138e0e1c45b85ad036a1d944bc80fb133634f439d883b1e521f3201ac38702460bac60c813b02de00d435f81b50696173c0db4035824605bc09584d30b56146c01a416f870e0c7c1c3866713a904ee09182eb02dd048e178838713aa048c09d85ab1dbd048e48e894f138e07bc1c389d5137e24dc6ba8d4f0b56048c4bc42f189a619541d782f113990ebe1c386171ae90e1e03889b4870b16941c68c88839702dc05f81ca86f7335c30c8ae686f30754536437785ce2f721a2c5f716850c8e1308835118501e60048c0a801b26944888009134e0a6c32287f70ff61fa436e899f064600344d581bb06360d0427685cf00f106ee0be899e801b244414d800d03760e22191c99f122200244d389a50c8a1fdc3f489a1135217443328b2d12b217d40a9c45d1a790036156834f076e14541ab815305c60cec006431f933e03760038d3d01ba3002182c305175500264cf8071000e0c7c35a8008863f01c40038661135201c406d8c01000d0c4e0438083048105b656d816d113d0c360af872f03f10c16191830485530aa469143038d56082a162c2ed05890bf603e849485eb1954178c6b9136906361b8818c85df25e44cd8edb0e761c3c63f42e98872019a172c2d905be0806170820082a724ac370895880ff054c67a831300fe0d3216ac9d3152e272202ec15305aa13d428b805d0036203a16ac1a9034e2dcc63d8153062633d4207807f00cd0b4e2fd8c9a85a3358c22b8db0846f2eec0ef85a28437086c4d141cb8396025a053c847046e268201bcc890b39006600c80a68047008c00c80368103008c00c80808413006410442bb80320b5214fc02300321192089c0190046044a124c0230032092214ec01900461f8214bc02300323462144c01916f908ee00c823a850f008c00c82ba8303)) (q (ReplayFast.packedGroup 6 0x191c3f88abf0ff61b74044857f0fde27a416680ef13fe074452e8d5f14721fdc365884701861c740d8838f1a92096404c823713450046006801100c90226032800d011226a4008c9a1002200e44a1409f83220654251408981120d3c35589ab0a2a027c050cdb31099027e050892b01121aac4d585150cde003400489a700ca191c3f88abf14ba2adc42380a70636366420a89a1013e314405f821501b5029e34385cf013f028449580890d5626ac1b0835f076e0d3c04f89a08143022435589ab0a2a0d841af800d0012269c32387f114ba0d3c19d80a10d0e268c2e7866f001a00244d38065131e191c3f88a5d0bee025440f81591ac21e3c0538462814313f44268483015e0b02044c34f0006022435089aa8113033405580a11352003400489a70c8e1fc455f8a5d156e0d3c42383b706be0d8428a833b1b3226844958415013e02fc023808901b709f424140bf87ca02fc2cb82b4813f00244d3800d00ca263c32387f1157e1fdc3658a5d08fa211c04a886702b2075404f8044819b02840be89a8815702844d48009134e019432387f70fd20d3c001831b06fe02ac42680cd0d461a0c2fa8bd6819b0d3c4d58db30a2902ae18d80a10d0a26a2050c66f069e000c3508d3c81272afc61f8a5d156e0d8c02380890906079c13e8b1d065209c2044c47f022a0852023ca750b3a075c10a404589060454242841f187e025a006c0a113560114495808f12b2003404689a4801b011c4d4800d0112250a006c045125625fc00489a7001a25b432287f70d96023c4ac80a11356000c0554047808a24ac4bf80a11356000c2908da306661aac0478959008e0cfc218858b0b2213340de404592fe02844d58009134e268432287f70d960c0c4d48045001a25b44bf80a11356000c4d480930072250c055c0cd1b86263c2fa816a814319844d189a90cd2256400489a7001a25b432287f70d9625fc3aa89a5199217dc567873b0772263c25a82a11a1d01a615d859880cb269402289a90eaa25640478110808b01a44d2400d92fe000c4d1804500ca00344d2407b89920bf2032c943099201944d5807b0bea000c6b1809080f700244d386430fee1b2c2648003166a2d0c2d283b9122207dc03d8d210792211c00489a70c861fbc4f48003099226ac03d821112b228e4107835b01c22ccc47a803d08b2011c048407b8956263a032c009134e250c32187ef13d220341db85f7003e2cd4166827b093e263a022c97f0992268c02280651a9a05ba032c06500c201ec4d48cc91b2e178419e80da80f700244d380030cc226ac33289591b860dac11e85f501620eec54b404580f617b4133825b13521984022407b9a9a13240b74045935619946738958801b02ac03489a88007000c03489a9001a26ac0018669023d003600489a70c8e1fbc51c8045131e0034299821a801b00344a180030d62138423981771222268c0f780790fde27a455c808d12b1003600186b100f5000e0068003135613844d28045014215c42b586ab135219944ac848f13420044054849512fd02862b989aa801b26944a1800d012326a4044c0391341003600189ab001a028408e4003934a14cc00489a7134617dc00f8943058e00244d389a3008a263c29989a50bee29544b68661001a048c4bf86430fe21fdc3f78b530f46297455f87e90d96203451c83c901be169419385a102a207943ca82dd0112000c634830d0dd21214676841f08c502261e483c7058e211c04481df012206fc4888b4505c224aa091c9a9001a33242648c011b6605ba022c54d1356011469b411197f224aa022c045022224ac047811f8eaa2562088cbf9008b15344d58133134a15344d58025001a04444a180450012269c0f289a30bee2a5a088c54d13560d74299811100f100362998009134e0d3c098811f0012269c09889a5024614cc423854d0d320dc41b6898f128625640068911134219140a187ef12da28e464989a30c8a1fbc4f487f70d961cec2fc8210828700244d38959011e24ac4c780390c8a26a43f789e9161a23d433d816c801b00244d3808f1256081c32287ef13d22c3400688f48263048c1a78009134e04c434c83711286050c4b6847302ee244463989a2828700244d381310a9a263c29983d70c921fbc51c821a826326ac09881338cd22562098c1311355048e1a784e115b226ac09189a502631d5469b41238a66185c00489a7023f26ac32281118fde203408f89a28143116c08880a1034a26aa06dc92b011e2562050cc011a6e036c34a8d3d0d6e26ac101845b0bea14cc03c87ef101a35044a180a10c29044614684de82170a34082c1a908b6002a036c0ef03bd00e600489a7108e174408289a30072191450387e90d9600140fa87f10fde16642cd8bbb0b4e2a344f481cd05960d6c040877d0216360c099822100da11f41ec83a882170cc41bf80c308321892036c5d10012269c08287e90c3e17d43e289110c4a281c2cd882900da24ac0e28661135619bc30b80790fde27a433289590216250c16782cb01be0dfc09988bf133e2a0c1fa410b85c2370c1b58b1701821a7a082c0091482269a036c5d1039e2c7201cc009134e174432287f1156e268c2cd87f70fd21b2c096826f0fde27a454682c7108e042c3e28625053201b41108d831a52267c1bf892b03b200e4166872511ea03940ac406d8ba2) (q (ReplayFast.packedGroup 6 0x15400d80291a7a06cc15386a480cb173c016894f00aa34f402ec0070d3e03043524055800e006c001866313a2065c4df80291a7a34dc1a7836d06de002c21d8645163a27b43f887f70fde06fc55b87e913d216646ac82cd01be01544cd80f1007201d414e8731104a07ea02ac0070006198c0148d3d03661b0c541814507820a0201cc00713a231cc48e86450fde27a416680df163a1fec36e844f0fee1fa46ac87f1156e16644f6885f13fe083c078803912020e7c1ce815912f2262c0f58725018e322407b832b1b3d00e632487f10fde2adc4f485990732083a016c01b005234f404680278006198c4da401b80363b640aa801b1db2009c18b823d0ad239640e1402780363b640168661004e0cdc19c840f01ce0492013c01b1db200b4151803907d629dc013848f001606a40d3807e804f001c53b83eb00361984013805500ce05ec05680df034e002c11f8319069e0b343af87fb1c710156003802714ee006c33089390062139c67a825f04c60d3c66d88d90466272463981471de608ac11680af05f204a40564039803600b43308ed9011200c418d806500aa023c11e8cf5015e17341a780ad0822191406f8df30fde002c4f4848f059a009a016c007003627440448ed9005a0ce42078d43024a262c27e84fb00721ba40d383f6805b022400d8ed9012a123c01680ad02f60e846c8830906d20172016c01b1db20224247802d001600e453b40958036088c4a78091000e27442b680ac8123001c49b89d106363252044c5c50111023e00d8e470061022627d800700363b64044845b024a13f472c8d8702160c6411f83471c8a091405680af01221984374898c811333d4146810509f500e600d8ed902aa00e428989b480730224003809d0036023c76c89d110be002c135823f091e2acc01c8319129e0c6c19c88d904fe24dc1da8d750c8e29fc4e381b5046626fc0e780f502762cd41248978811f001c00d8ed9012a21140aa808f001608fc18c823304fe18dc31c85810d79025676c817f02e62acc047800a8123001c4c583ed13a1023e69e8089882226d42a284fa80f3001c4d9400f8036000a003c00f030601e4334800680f3006c001800f00e319ac0c1400f80f2003c038812f01b901e600782c8807310dc21485cc806b104c3bc84290931003e0078003006a01e404440358072003e00d8007001e198401a40898cc600d203cc6a7029501960bf834c809320ac41685c102920c5a01cc0070cce000a018c00713a5008e428816e804307546a383790562059c15d40118b362bdc14b400d9146033c192400981a63882001c99f00ca0084495808f12b2008c00880030012250c16880908013008c00489a7001a008449586450fe2004423e800307e626a41cd812b11e9008e4d18011004612f44d58009134e019432287f70d96000c781402393561984010892b001a00244d380230c8a1fc455f8c3e8047003400489a712da0194010892b108e268432287f70f121fc455b8c51074a373c1498a75016e008c10a40218012269c0328021122219143fb86cb0062250c4d18039068a26aa01cc039006201944a18049012100e601889430012269c010891100ca19143fd86dd12b2080c332881d13520c6c01c4049867600e635581ba806300c44d48009134e191433289590fee1b2c0088003134619844d58dc30bea02ec57682ae8063268c010891107e6080c4d58009134e019432287f70d961fa400885f7159e2cb41dc85cf15a609d42be8e9c804326840108959007219a44d586ab1a1500864d18039040e0ab400489a700ca003423e833b00f21fc43fb87ef0ff21fec55b87e90d9627a438886dd00b2307c0108eb3057a02bc4a182ed054a23d406c808915420d3c06b80310b3604b4024825502f100c62e7803115a501660e281dd0b36213402c4039934600244d38065000626a44d080390cca19844a1895913560b846e18f21118902260d680e5023500464d080110012269c00680650ba60e9c29740118166173c00489a7001a190c3fd86dd0fe2297455b89a10022029c4958089108e357c04a8911017e166c0e2844f042a2c0424140958012269c006898f00ca190c05985cf012a1fec36e80890fe229746af87f70fd22adc4d088470f8a03362cd8ae7089e014a05fc009134e00344c780650c8602cc2e780950ff61b7404487f114ba357c3f789e90fee1fa455b89a1014e24ac1708943044e113c08440b38012269c006898f00ca190c3fd86dd0fde28e43fb8a930fe229744d080a7002226a404488471abe033427e884d14ea120c121839f018603e438e8703017e244414d838f043a02cc08c81d3042d02fe3f88a5d001a263c27e8483015e00444d480a7125621341a085250fde27a405f81dd1d6632344a1888516162562066c0111352029c495848715a6080a05fc4fd109a120c1a080af0589029e4d080bf014e250c00489a7001a0224032898f0c8e1fc452e87fb0dba357c3f78a39101a1fdc5498ab7011e004423e884718a2025c10a8a7509062ba41d280af089a25b400c86ff09ae24446b282e706ee00f409c81ab01be0e3c251853d04b102fe00489a7001a019432387f1156e2684055c5d31605029e0068009134e01944c786470fe2297405387ef13d2022416680ef0ff61b746af8ab71342174c10940a7801a00244d38065131e) (ReplayFast.packedGroup 6 0x1f474d8085015901b6019807900da00244518341067617bc29480e7023e3a6c08880ef029e38f44f84079804e0024451833b00fe03142948155092901b60a6802780120cec01386670cd6259a013c0270011018e1c48063071501ae333890280c706b40a440358c961fbc51c866712f626741df8535094100ce0198035007f33940074035860600ce01980c50066082c04a800911460cec294831b00f2039c08f8003034604fc0a782351c9100ce0048027114614a419d80790202192c3f789e90cce00a6481802912a1009e45185290676039c05d80268053259c586899c804f14a424c8145086a36a2004c07900f6082c01a80d3083613441618009038a1f6405a800f1bd20ccc01388510a5614a433c8497072a00cc01480fd024a29c2019c64b0fde27a419a864b0fee2a4c03583170372043c09a8a51006626ec48a8219042d00d6105807b004e148442885290cf2018c6fb803f016a37a4036803503fa095c08980d50152122420240d587aa114406a411388f2109406ac6110b9902d6091802680c702d4013c0630666365c06a86870b9e01e4013849880f701ec2908ce50225048e0898521018b199c4db4085818a048c04284b2816b01f442882c303ba02d2013c395004d018e343820b0bca02546cb80d500c6354206ec42d01b9056e29789c0810701f424c406d810601b203dc6871b2e30cc06a849880f301e4290807b041601e435580310a42054406a8d970676228c333815581ce02ea0a8c6ab006214843338caf093215c4650811e829f12a46c4414d812a082a0a0c53b028105260d78258828f051463b8003023a109c6ef4145892a12642b88427023d04361ac810c8287044c78f8d96827b04f43d94141877e129a07ac0f501e2042408f4139822a000a099c0f7023d04c608d811c81ff05a410a40f581ea03fc033412f86761b8455080d9057e0b0c17087d8820f02f40ba8b4481df0444077800a818b068c09140bb823e3a34001408785660172041c3711b92020c043800f0c263a6c6ec82df05061b842e6812500c610a40918687057202b2036c3df001e13bc036807d1d3602b417284b3034206341b5869708a2048c030826480db13bc03680bb0d2e0abc083820105b101b61f983df0d4a06346e18e9b096612b41e7845100da0aa41328323018a0b12095c621083a188a094c4bd004a330c005404d89ae00f41ff846d08ce078c6cc819880970134025412589ce104a091c4e702b5000e27c8002823f13cc001411d89ea000a08dc155000504560a680028227145c00141118ab2000a085c549000504262a28002820b150c00140ff8a26000a07bc511000503d6287800281e3104400140ef8aaa000a073c40f0005012e025820881cb09f462740dd876611ea06dc18d1af9004e00981ca819f17dc52a4017802e0a5a014c55f00510036171800c819714a464840c18f72027205fcd0b003502de1cd802503fe03fc17382da800f001c16a40b5800e3652059c0071c9502c6003822e8153001c18040a7800e2f02052c00712350276003885a812b001c3604091800e0be2047c0071299023600389ca8113001c4bb407f800e138a03ac007133101b600384e480cb001c4c4405d800e24d202ac00711fd011600389c48073001c2d94037800e26f201ac0070b6900a61e784c50955009e29789ac8037006c69e8027005202ec1b7814f0b8d00b655b81f703ea00b403683c9078e05440ac877f0f2a1c94231861f049a0aec01b8141075202d4052402d854a08da013c01b1a7a00a401c80270e3e0152013c007007214cc00d80030cc600b44e880291a7a04fc05480270abe0f7c2a6823f0b9a102401a82ab0c861dd42744027800e00e40d18533005a006c001866313a200a469e80a9004e0904005808d08ba15c41b6823f0aea15ac24a85cd17de190c1a487ef14723a441ff83fd0b6a089410f828e804f006c01c8d3d0aa2009a01cc0070036000c33189bf005a274442f80291a7a370c4a786a50d3a02744e3834f06da0dbc639800b123a10ec4f6864503ea07dc3f887f70fde1fec36589e90dba0b34022814906160c3c05485cd08121144206805d00ce266c121820f13fe00e4078806d072624040bc8e2102260cac49b4045800e006c00186631a7a00a46e1894f0d4a0d3c4e889bf138e19143f789e9059a037c3f88abf14ba27b40fb836d06de002c21d802d10be02b40578065126e024418b823d0b9601d44cd8e7101e2031c0ac8045050101d60578663096612b41e7844b07a6262c065848b091a0ba2032c007015e006c00186631a7a00a46e1894f0d4a0d3c4e886450fde27a416680df0fe229741b6836f0016031403e8901050203a41e9899b028a339201cc0030cc6217c69e82cb059a07dc07880ef046e339435881970bf20dcc01c405d8ada12ca02ac4e1038500b600385cf0036000c33189d1005234f44df802d1bf601541b58dc314e601743618087010608fc247854d0aea15ac2b88ce7016221f4133834d07aa0b6417e806705c60a0421a852f06020f0202ac0550036000c331806480ab001c00d80030cc6173c016894f00ea266c02a89d11bf626fc42f80291a7a08fc34f86a50a660c4c2b585710c8a2c743f887ef038a2adc51c8599166624041888267069a0bf406289c7050228bc45d839f026e072448e4075800e)))) (q (q (ReplayFast.packedGroup 6 0x16c4dc85fd0bee0f5c33786450fe21fec55b8a5d0dba199c346868f132a214c6308d5f18a204dc1b1804701f20e7c3c1405b8002261202bc0010cde215c4c389bb00aa24cc32387f10cce024a02ac66700170cec07b8d97022a01545598bdb0212002a024c37f024d010e04f8d5e804b1e3c0384015804a005403c8030804b000400a8065011201d401b80b1011a00c404e866f008a17dc333873b17aa1f342ea85d314ba120407f8484803b004c10a8c4e802b009400e8967000227044c689cf12f619ac32287f114ba2adc3378014803b0004012805b131a273c00e89c1139e25ec32287f70d9627240ad85a30b4a17542e98057077a07140df8231015e004c60f8938803b000402d89c1131a25ec32287ef14721fdc3c487f1156e218c222801d069e00d40ad85d50ba60dec1dc83e5018604344a8826d120604bc6e78938806b09e44c68863133a0f9404f815900d100764bd8001131a270432287f70f12111402d87fb0dba1fc455b8043006a27240ad85fb0baa174c30d861906f60f8c1dc826d1206058c1c781ad003900d6000805b1382263401a897a808700044c689c10c8a1fdc3c487ef13d21fc455b895113922f3c1bd40358c8a1fdc3c4899d1392056c1e1861919ad0096021835700920004337802512aa25744a986430fe22adc52e8084804b0d3c01a8db30cce21340828025023a039c08a8066806b0d741af835706c20d3c00086430fe21fdc3f78a5d0fd21b2c02f807d006a25744ab88370106254a01ac7ef0fe22adc52e803481070e940414035806a24f43338db300aa03d408d810b091e002a01ac087132630f40ac80cf0069021e33780858cce0052041cc3d07ca056403fc2bb04ed01f6000862c80bf190c3f88ab70bee17f40ac8985006b291c4dc8973074a0f9401a40438086190c3f7880d0cd21a4c333805f0a66015203dc27704b21754029c0530c4500561b183a513f62b9c02b83e50a16175400a813c80f301040354071857601b623182590c49010e02485f7137201240008bc30bee010a035c66900bd010e32187f114ba2adc021897280c72c0c0c040438cce19bc1d280c109020d8c02b804315cd015607b81308093000432387f1156e29744ba898710ae19bc4dd83a50cce27ec1b1805701a2010e1f28251042901063338039820a03dc012811d01ce04546cc8d96806b0aec57340338a7200a60c38b3c804b0414099402384c204ba004c09b00a9000e19582ba8003000401f8001136e3384000c00107e611a400189f3018e0024000800313e612d42118cdf004600cc05780250cce00c2012c0090081008e4f98c770a4212d4248802301ba16342478024804f07145db40038006008c05980090006008c2648caf015e055c01c40238a42132401140038012009c01880290a42000c26681f10922328433380ba805301d404680310112148401b8035099a12441ca8375008a17dc5e385cf0cce1a1c0148d98806b00c4333806a804f010c004803500922c7c1d88026809314843438c33004f00d42908009004e24e43de8966804f00d4001c6670a4200240248003163e20b434083b10932377c013400382f605c424c8ca10005012629082f7009232840a18078809302ec08f8571092900d6004806b05fe0004163852100921a1c18d8d99082a199c32187f1156e291c3fd86dd0fde28e43fb86cb139e267448189c9006a07a427b815300c501ae0a5852100da01ec6cb40638336018c0354001800214842438333001e20ac03840618cd6017a000c0010087148426680428053031c0a240018002132429080290062008c0e34029800213240048521005227cc01980af00460106333803992720fbc4b340298002132429086470fde27a401c8023005100e632387ef0cce00e2011c041067a008a020cd9700c2008a01cc9e9000213242908009195e31dc001811d01e2042c005807d00da2aca000c4690012000405380310072199c0194039811e0154044807513fe03a43ab875b0eba1d643338abf0f121c043b88141001201740468089013a00dc01c831b07160acc031811907460fe201cc00900ba14846cb82f700f605440c180af063a021a000c521000227cc25a80af00820024048807f06362fac01c82051426040a03fc49118661a1a000c0090c8e1fe438880010fde28e44f487f1156e01fc04186671272270448189cf12a22674014839718a207a401a80e906b236640ac80b9082a025a041c00900fe14846cb868702ba173c33386470fde28e44f487f70fd21fc455b89391382240c4bd89cf12a226741cb8c510fae07a401a835903d60a74230881e80ff002401986470fde27a403f806d00f901fe00480330c8e1fbc4f485210d0a365c03d807d82ae00a203dc139022a328403ccddf023901b62908d99028e0c544f38c9d000500ce29089f3020a009e63b811c8013009c0048239007d002600488a30a52009c25d8341067600cc1058095018a17ac29480e7023e000c18981a3095236fa019c009114614a475e80278012228c0198027001e01b4065807a80db0024451852900da0eb4041406d801200cc013806d114614a403f82fc80db228c29483430d56038c21a8431033a06f42c885510aa6036c4538498804f01b401380c480db0024451806d075a14a419d8155093101b6019800900f201b403dc3430676) (ReplayFast.packedGroup 6 0x240c0d680bd024230c40174013957e297455b810715c6140c1094007801627044e480030002263443180150c8a1fbc4f487f70d961fa43f88abf156e007425e83d712a20a9400b80070b462d0c02583b9123e008449c8c3f002600241ad8022802719143fb86cb0b460ee45dd87ef13d21fa43f88abf087a04b41e286230ba6004c159837f00472d6c16640218002263452e8ab70676016460f82bd015e0bb406c8aa11566359c1be808b1b2d005e00589c1002a000c00086450fee1b2c00e89c912a20a944c688630ff61b743f789e90fd21fc455f8ab707ae17e4010800906b601dc09d89ed059a0e3c12581f501d6186c00b8598804300044c684bd02ba30fc416893915a60cec05f884d0ad612b411e8b8311ca0c5a00fc02306d20d9c094401d939e0036035800b8082000e0018031133a190c3f78a390fee1b2c0058a3f1391002e00189c10016007c4b380310002273c4ce898d0c861fec36e87f90e221fbc4f487f70d961fa43f88abf14ba2adc431801507ae19bc013800d00de0d546af8021123e27240038d2101ae009449c831d0cd6049c1b1801c804b0b1c55b82e103820e541d380c30e5a07e4335882901ee173c02f85e08043209414d804e801b00c443183d7004231041f28d5f004a24e41ca83530536057c48f86e50076272462f85a312060ee426b800d007a1bc2013c03110c610044a88d5f0312008603d85d304ed007e4b380310002273c4ce898d0c861fec36e87ef147227a43fb87e90fe2297455b8863002a0f5c04c8021139217ec00f891f053600940048355071e062c014402586420e440b081650dd1007e4b38031131a190c3fd86dd0fe2297455b88630cde007c1aa8d5f01ae009449c831d0cd60d8c10a80e4804b297455b866f05c207041d3866b01ee08542dd84830b3602bc0e28e06803f081c4e485fb006226744c686430fde28e404c87fb0dba1fe438887f70fd21fc455f8a5d156e218c1eb808102be0564372801f007600d41ca83a7004a05746208c5f105a24e448184d7001a00f4292846d08720ffc20683d4804300c4431840112a2357c0c48bcd01ae0082005c2ff000600c400089c1139e26744c686430ff61b743f78a390fee1b2c3f487f114ba2adc431801507ae002c01389c9000e28fc0258033123e0a6c0f68047008600b2019c031133a263432187f70fd21fc455b804b0fde28e43658a3f12a20bfc3fd86dd157e297443183d70cde081c01b8939006600b41b180a30186025c39686ff03f214e40f482b7167a240c05780df09ae0b9c58a4033852a045c1958046805b054c6af8020804f000400a8003139e27040058031133a263432187ef147227a43fb86cb0fd21fc455f8a5d156e218c1eb89c9000e168c69082a5177628fc11d804b06c6062414380e1014600b2005c2ff006226744c686430ff61b743f78a390fee1fa43f88a5d156e218c1eb866f0132009c4a889c90bf6011449c800b006e30c448f829b006605640a98d5f004901162fd8031133a263432187ef147202643fd86dd0fe22afc52e8ab710c6314405183630042025c37f853900662cf430d80ed042500de19d80591d6500ce04f8033071d009e4f48abf14ba2adc0188863139217ec1b1818902b200940ae80a31abe20b449c834f01422b4a00fcd5f0576018a001c00300d500260ac878f05762c0c0364003802a000c01b8075003e01540248811102620543f486dd013a01d43e780451a4201743ac860104ba023c0468acd03ca168c1dc87c318a21e9c3a6800100ca0f5c0288c3f0042011c148829b014a0024173803d009a009c1144009801201d2028c35f052a058c310804f8baa011a024c05d0002019401b808d002a0114024853b07922e12024c09d008a0f5c33780530eae1dbc3e687e5159a348412e804906be0a5408b81630652011a024c5a10cce0f5c0ac80510d260d3c6d9804f0f921d4c61f82bb165a1884024830c809f05643c780f707ae3144010804f02ba118c41680670c4611b4073843905360e5418681bf0b3901460ac869100ae009403f80510f3a281c0104057987e29846af40538b42199c55b8a5d157e314461f8021052a011c3f387cf1a4202ac10a89fd03e5011e0958052804305e40ac80c305762c0a00fc003011a17dc02240038cde015c023802100aa000c4278993125e191c3f887f70fde297455f87e90d9620342d089b90146180413b800504d20ca41288a7e800b1084527400380aa00840238057002a0f5c32287f10fee1fbc3fd8ab7157e1fa4365880d13d21b7402d88431252199c61f89950b462a5c0018073025a110c21e82bb003e1a4c67686230e560dfc7924003952e1b2c2d186dd000601bc1b08693031e064c0c582cd07020e3c109829b05761cac3c081f9000a0f2a001ca9700060c9c137853f0dfa0aea001c003041a007a02dca39101a2afc52e8ab70cce16841b180f70002030400a83d70cde016c498860100f605746af83e5105a0d3c1ca8db300ce017e23680e70871016e6288c3f01f201ec10a87090a76105c57189fd003e03ca010c04700ae00541eb8001107e260c4be8055124e19143f887f70fde1fec55b87e90d9620344f486dd18a216844c28a970c02348412e800306be0a54311812b01f5000e32287f1157e2adc0ac8021061a20a40018126808f015c00a85f700aa)) (q (ReplayFast.packedGroup 3 0x412004c0150006000432287ef13d2001c005896712a22ae458584011382263443187fb0dba1fdc3f487f10ec62afc55b801d07ae2f344e481f50bf219ac07b8105023a04fc2dd81e10b32166c0048077027603ac1908010801305e4004872718823222005c06b000f005400180010c8a1fec36e87f70d961fa43f88abf14ba2adc00e80390016218c4c689c11392001c00b85a30772007c49c826d1206041c5718013186204b430f86210a0633541bf80cc802f27244e0898d10c600e432287f90e221fdc54987e90fe22afc52e8ab707ae17e42fd801f1272314461f8009002e247c2c28ca7017a006200bc207016e) (q (ReplayFast.packedGroup 2 0x185c33786490fe2297455f800712ce31046a9800b000a09c2005cabf156e166c2cc829f019213f460e400980061d5403540078eaa000e001800d0061000e0058015000600240038967097a19ac0828e2a8013001c0058967002a000c32287ef13d21fdc36584bd12a22c2c06f80091392168c1dc84b10cd6) (ReplayFast.packedGroup 1 0x6c0018001001e00ac0304003807e00066dd8001001200c2000c009000627045fc89390002263443185e50d6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h48 h52 h58 h59 h61 h64 h113 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u117 (R u113 Z2519 113) 117) 121)
  have u115 := (R u121 (R u117 (R u113 Z2525 113) 117) 121)
  have u97 := (R u121 (R u117 (R u113 Z2531 113) 117) 121)
  have u81 := (R u121 (R u117 (R u113 Z2532 113) 117) 121)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3867,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z947 u81 81) u115 115),Z1848,Z2823⟩,⟨⟨(R u71 Z310 71),Z3956,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z512,Z4030,Z512,Z512⟩,(R u61 Z1432 61),Z2335,Z3410⟩,⟨⟨Z682,(R Z4115 u48 48),Z682,Z682⟩,(R u32 Z1590 32),Z2475,Z3642⟩⟩,⟨⟨⟨Z88,Z3900,Z88,Z88⟩,Z992,(R u6 Z1924 6),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3975,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1193,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4048,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u32 Z1484 32),Z2367,Z3472⟩,⟨⟨(R u71 Z726 71),(R Z4133 u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1704,Z2613,Z3715⟩⟩,⟨⟨⟨Z189,Z3918,Z189,Z189⟩,(R (R Z1051 u69 69) u81 81),(R u7 Z1968 7),Z3052⟩,⟨⟨Z442,Z3993,Z442,Z442⟩,(R (R Z1319 u89 89) u122 122),Z2256,(R Z3315 u96 96)⟩,⟨⟨Z587,Z4067,Z587,Z587⟩,Z1525,(R Z2406 u48 48),Z3521⟩,⟨⟨(R u1 Z798 1),(R Z4152 u114 114),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1752,(R u117 (R u113 Z2733 113) 117),Z3776⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3936,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),Z2023,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z477,Z4012,Z477,Z477⟩,Z1403,Z2273,Z3351⟩,⟨⟨(R u6 Z644 6),Z4086,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1544 32),Z2427,Z3589⟩,⟨(R (R Z895 u81 81) u114 114),(R (R Z1824 u44 44) u52 52),(R Z2777 u53 53),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,Z952,Z1852,(R u117 Z2835 117)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3960,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1153 71),Z2154,(R Z3210 u122 122)⟩,⟨⟨Z521,Z4034,Z521,Z521⟩,Z1456,(R Z2351 u48 48),Z3425⟩,⟨⟨(R u7 Z694 7),Z4120,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2481,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3904,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z998,(R u70 Z1940 70),Z2890⟩,⟨⟨(R u65 Z399 65),Z3979,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1213 u96 96),Z2214,Z3292⟩,⟨⟨Z561,Z4053,Z561,Z561⟩,(R u32 Z1492 32),Z2372,Z3491⟩,⟨⟨(R u71 Z732 71),Z4138,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1715,(R (R Z2619 u52 52) u59 59),Z3721⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3922,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1069 6),(R u71 Z1988 71),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z453,Z3998,Z453,Z453⟩,Z1339,Z2260,Z3319⟩,⟨⟨Z612,(R Z4071 u115 115),Z612,Z612⟩,(R Z1530 u96 96),Z2412,Z3563⟩,⟨⟨Z849,(R Z4157 u115 115),Z849,Z849⟩,Z1763,(R u117 Z2742 117),Z3783⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3941,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1105,Z2043,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z484,Z4016,Z484,Z484⟩,Z1410,(R Z2298 u41 41),Z3373⟩,⟨⟨(R u6 Z651 6),Z4102,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1572,Z2462,Z3611⟩,⟨Z902,Z1831,(R u117 Z2783 117),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3883,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z973 u28 28) u52 52),(R u117 Z1892 117),(R u117 Z2846 117)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3965 u114 114),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1163,(R (R Z2164 u105 105) u122 122),(R u61 Z3227 61)⟩,⟨⟨Z527,Z4039,Z527,Z527⟩,(R (R Z1476 u89 89) u125 125),Z2358,Z3437⟩,⟨⟨(R u7 Z703 7),(R Z4124 u48 48),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2485,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3908,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1002,(R u70 Z1947 70),Z2902⟩,⟨⟨Z424,Z3983,Z424,Z424⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R Z2221 u123 123),Z3298⟩,⟨⟨Z572,(R Z4057 u115 115),Z572,Z572⟩,(R u32 Z1497 32),Z2381,Z3505⟩,⟨⟨(R Z761 u48 48),(R Z4143 u48 48),(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1742 u97 97) u114 114),Z2693,Z3743⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3926 u114 114),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1076 6),(R u71 Z1997 71),Z3097⟩,⟨⟨Z460,(R Z4002 u114 114),Z460,Z460⟩,(R (R Z1347 u28 28) u59 59),Z2264,Z3325⟩,⟨⟨Z619,Z4076,Z619,Z619⟩,(R u32 Z1535 32),Z2416,Z3569⟩,⟨⟨Z856,Z4165,Z856,Z856⟩,(R (R Z1795 u97 97) u115 115),Z2764,Z3789⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3946,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1118 7),Z2051,(R u61 Z3166 61)⟩,⟨⟨Z493,Z4021,Z493,Z493⟩,Z1417,Z2317,Z3380⟩,⟨⟨(R u70 Z667 70),(R Z4106 u114 114),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1578,Z2467,Z3616⟩,⟨Z909,Z1837,Z2794,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3896,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z981,(R u6 Z1918 6),Z2862⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3971,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1178 32),(R (R Z2168 u105 105) u122 122),Z3247⟩,⟨⟨Z538,Z4044,Z538,Z538⟩,(R (R Z1480 u89 89) u125 125),Z2362,Z3446⟩,⟨⟨(R u71 Z717 71),Z4129,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1696,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3708⟩⟩,⟨⟨⟨Z163,Z3912,Z163,Z163⟩,Z1032,Z1952,Z2908⟩,⟨⟨Z433,Z3987,Z433,Z433⟩,Z1307,Z2252,Z3307⟩,⟨⟨Z577,Z4062,Z577,Z577⟩,Z1513,Z2395,Z3512⟩,⟨⟨(R Z789 u96 96),(R (R Z4147 u114 114) u115 115),(R Z789 u96 96),(R Z789 u96 96)⟩,Z1746,(R (R Z2697 u114 114) u115 115),Z3756⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3932,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1091 70),(R u71 Z2003 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z469,Z4008,Z469,Z469⟩,(R (R Z1371 u89 89) u123 123),Z2268,Z3335⟩,⟨⟨(R Z628 u69 69),Z4081,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1539 32),Z2421,Z3575⟩,⟨Z866,Z1800,Z2768,Z3816⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3950,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),Z2061,Z3198⟩,⟨⟨Z504,(R Z4025 u114 114),Z504,Z504⟩,(R Z1424 u96 96),(R (R Z2327 u105 105) u125 125),Z3386⟩,⟨⟨(R u70 Z674 70),Z4111,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1583 u96 96),Z2471,Z3623⟩,⟨Z919,Z1842,Z2812,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z948 u81 81) u115 115),Z1849,Z2824⟩,⟨⟨(R u71 Z311 71),Z3957,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z513,Z4031,Z513,Z513⟩,(R u61 Z1443 61),Z2336,Z3415⟩,⟨⟨Z686,(R Z4116 u114 114),Z686,Z686⟩,(R u32 Z1595 32),Z2477,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z994,(R u6 Z1925 6),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3976,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1196,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3262 u123 123)⟩,⟨⟨Z554,Z4049,Z554,Z554⟩,(R u32 Z1485 32),Z2368,Z3477⟩,⟨⟨(R u71 Z727 71),(R Z4134 u115 115),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1705,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3716⟩⟩,⟨⟨⟨Z190,Z3919,Z190,Z190⟩,Z1057,(R u7 Z1976 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z443,Z3994,Z443,Z443⟩,(R (R Z1320 u89 89) u122 122),Z2257,(R Z3316 u96 96)⟩,⟨⟨(R Z602 u5 5),Z4068,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1526,Z2409,Z3524⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4154 u115 115),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1754,(R u117 Z2736 117),Z3778⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3937,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),(R Z2033 u48 48),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z478,Z4013,Z478,Z478⟩,Z1404,Z2274,Z3352⟩,⟨⟨(R u6 Z647 6),Z4087,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1552,Z2430,Z3591⟩,⟨(R (R Z896 u81 81) u114 114),(R (R Z1825 u44 44) u52 52),(R Z2778 u53 53),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R (R Z1876 u5 5) u53 53),(R u117 Z2836 117)⟩,⟨⟨Z315,Z3962,Z315,Z315⟩,(R u71 Z1155 71),Z2156,Z3211⟩,⟨⟨Z522,Z4036,Z522,Z522⟩,Z1457,(R Z2353 u48 48),Z3427⟩,⟨⟨(R u7 Z695 7),Z4121,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2482,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3905,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z999,(R u70 Z1941 70),Z2891⟩,⟨⟨(R u65 Z405 65),Z3980,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1215 u96 96),(R (R Z2217 u105 105) u123 123),Z3293⟩,⟨⟨Z565,Z4054,Z565,Z565⟩,(R u32 Z1493 32),Z2374,Z3498⟩,⟨⟨Z739,Z4139,Z739,Z739⟩,Z1716,Z2690,Z3722⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3923 u48 48),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1071 6),(R u71 Z1991 71),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z454,(R Z3999 u48 48),Z454,Z454⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2261,Z3320⟩,⟨⟨Z613,Z4073,Z613,Z613⟩,(R Z1531 u96 96),Z2413,Z3564⟩,⟨⟨Z850,Z4162,Z850,Z850⟩,Z1768,(R u117 (R u113 Z2745 113) 117),Z3784⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3942,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1110,Z2045,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z486,Z4017,Z486,Z486⟩,Z1411,Z2304,Z3375⟩,⟨⟨(R u6 Z653 6),Z4103,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1573,Z2464,Z3613⟩,⟨Z903,Z1833,(R u117 Z2787 117),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3884,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z975 u28 28) u52 52),(R (R Z1900 u69 69) u97 97),(R u117 Z2847 117)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3966 u114 114),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1168 32),(R Z2165 u105 105),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z528,(R Z4040 u48 48),Z528,Z528⟩,(R (R Z1477 u89 89) u125 125),Z2359,Z3439⟩,⟨⟨(R u7 Z704 7),(R Z4125 u114 114),(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1661 u41 41) u49 49),Z2486,Z3692⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,Z1003,(R u70 Z1949 70),Z2903⟩,⟨⟨Z425,Z3984,Z425,Z425⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R Z2222 u105 105) u123 123),Z3301⟩,⟨⟨Z574,Z4059,Z574,Z574⟩,Z1499,Z2382,Z3508⟩,⟨⟨Z772,(R Z4144 u48 48),Z772,Z772⟩,(R (R Z1743 u97 97) u114 114),(R (R Z2694 u114 114) u115 115),Z3746⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3927 u115 115),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1077 6),(R u71 Z1999 71),Z3098⟩,⟨⟨Z463,(R Z4003 u115 115),Z463,Z463⟩,Z1354,Z2265,Z3328⟩,⟨⟨Z622,Z4078,Z622,Z622⟩,(R u32 Z1536 32),Z2418,Z3570⟩,⟨⟨Z858,Z4166,Z858,Z858⟩,(R (R Z1796 u97 97) u115 115),Z2765,Z3791⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3947,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1120 7),Z2054,(R u61 Z3167 61)⟩,⟨⟨Z495,Z4022,Z495,Z495⟩,Z1421,(R (R Z2323 u105 105) u125 125),Z3382⟩,⟨⟨(R u70 Z668 70),(R Z4107 u115 115),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1579,Z2468,Z3619⟩,⟨Z911,Z1839,(R Z2805 u114 114),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3897,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z985,(R u6 Z1920 6),Z2863⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3972,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1181 32),(R Z2169 u122 122),Z3257⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4045,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1481,Z2363,Z3469⟩,⟨⟨(R u71 Z720 71),Z4130,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1698,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3710⟩⟩,⟨⟨⟨Z164,Z3915,Z164,Z164⟩,(R u117 Z1034 117),Z1958,Z2909⟩,⟨⟨Z434,Z3988,Z434,Z434⟩,(R Z1316 u89 89),Z2253,(R Z3312 u96 96)⟩,⟨⟨Z578,Z4063,Z578,Z578⟩,Z1514,Z2399,Z3514⟩,⟨⟨(R Z790 u96 96),(R Z4149 u114 114),(R Z790 u96 96),(R Z790 u96 96)⟩,Z1748,(R u117 (R u113 Z2727 113) 117),Z3757⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3933,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1093 70),(R u71 Z2004 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z472,Z4009,Z472,Z472⟩,(R (R Z1372 u89 89) u123 123),Z2269,Z3337⟩,⟨⟨(R Z630 u69 69),(R Z4082 u48 48),(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1540 32),Z2422,Z3577⟩,⟨Z868,Z1803,Z2770,Z3817⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3951,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1139 71),Z2063,Z3199⟩,⟨⟨Z506,(R Z4026 u115 115),Z506,Z506⟩,(R Z1426 u96 96),(R (R Z2328 u105 105) u125 125),Z3388⟩,⟨⟨(R u70 Z676 70),Z4112,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1584 u96 96),Z2472,Z3629⟩,⟨Z921,Z1844,Z2813,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3872,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z950 u81 81) u115 115),Z1850,(R Z2832 u53 53)⟩,⟨⟨(R u71 Z312 71),Z3958,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z516,Z4032,Z516,Z516⟩,(R u61 Z1444 61),Z2346,Z3417⟩,⟨⟨(R u7 Z688 7),(R Z4117 u115 115),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1601 32),Z2478,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3902,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z996,(R u70 Z1935 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3977,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1202,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z556,Z4051,Z556,Z556⟩,Z1487,Z2369,Z3488⟩,⟨⟨(R u71 Z729 71),Z4136,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1707,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3718⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3920,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1060 6),(R u7 Z1977 7),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z450,Z3996,Z450,Z450⟩,(R Z1321 u122 122),Z2258,Z3317⟩,⟨⟨Z609,(R Z4069 u48 48),Z609,Z609⟩,(R Z1528 u96 96),Z2410,Z3545⟩,⟨⟨Z845,(R Z4155 u115 115),Z845,Z845⟩,Z1758,(R u117 (R u113 Z2738 113) 117),Z3780⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3938,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),(R Z2035 u48 48),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z480,Z4014,Z480,Z480⟩,Z1405,Z2275,Z3353⟩,⟨⟨(R u6 Z648 6),Z4088,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1560,Z2432,Z3602⟩,⟨Z898,Z1828,(R u117 Z2781 117),Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3880,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z957,(R u117 Z1881 117),Z2840⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3963 u48 48),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1156 71),Z2158,(R u61 Z3225 61)⟩,⟨⟨Z525,Z4037,Z525,Z525⟩,Z1462,Z2356,Z3433⟩,⟨⟨(R u7 Z697 7),Z4122,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R u32 Z1611 32) u64 64),Z2483,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3906,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1000,(R u70 Z1944 70),Z2896⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3981,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1269,(R (R Z2219 u105 105) u123 123),Z3295⟩,⟨⟨Z569,(R Z4055 u48 48),Z569,Z569⟩,(R u32 Z1494 32),Z2377,Z3500⟩,⟨⟨(R u32 Z745 32),(R (R Z4140 u48 48) u114 114),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1730,Z2691,Z3724⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3924 u48 48),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1073 6),(R u71 Z1993 71),Z3095⟩,⟨⟨Z457,(R Z4000 u48 48),Z457,Z457⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),Z2262,Z3321⟩,⟨⟨Z616,Z4074,Z616,Z616⟩,(R Z1533 u96 96),Z2414,Z3566⟩,⟨⟨Z852,Z4163,Z852,Z852⟩,Z1769,(R (R u117 Z2750 117) u125 125),Z3786⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3944,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1113 7),Z2048,(R u61 (R Z3129 u53 53) 61)⟩,⟨⟨Z487,Z4018,Z487,Z487⟩,Z1415,Z2306,Z3376⟩,⟨⟨(R u70 Z661 70),Z4104,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1575,Z2465,Z3614⟩,⟨Z905,Z1834,(R u117 Z2788 117),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3886,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z976 u28 28) u52 52),Z1905,(R Z2857 u115 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3967 u115 115),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1172 32),(R (R Z2166 u105 105) u122 122),Z3245⟩,⟨⟨Z529,(R Z4041 u114 114),Z529,Z529⟩,(R Z1478 u125 125),Z2360,Z3441⟩,⟨⟨(R u7 Z706 7),(R Z4126 u115 115),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1693,Z2487,Z3696⟩⟩,⟨⟨⟨Z161,Z3910,Z161,Z161⟩,Z1004,(R u70 Z1950 70),Z2906⟩,⟨⟨Z428,Z3985,Z428,Z428⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2250,Z3302⟩,⟨⟨Z575,Z4060,Z575,Z575⟩,Z1506,Z2393,Z3509⟩,⟨⟨Z778,(R Z4145 u48 48),Z778,Z778⟩,(R (R Z1744 u97 97) u114 114),(R (R Z2695 u114 114) u115 115),Z3749⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3928 u115 115),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1086 70),(R u71 Z2000 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z466,(R Z4004 u115 115),Z466,Z466⟩,Z1365,Z2266,Z3331⟩,⟨⟨Z625,Z4079,Z625,Z625⟩,(R u32 Z1537 32),Z2419,Z3572⟩,⟨⟨Z860,Z4167,Z860,Z860⟩,(R (R Z1798 u97 97) u115 115),Z2766,Z3792⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3948,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),Z2059,(R u61 Z3168 61)⟩,⟨⟨Z501,Z4023,Z501,Z501⟩,(R Z1422 u96 96),(R (R Z2325 u105 105) u125 125),Z3384⟩,⟨⟨(R u70 Z670 70),Z4109,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1581 u96 96),Z2469,Z3620⟩,⟨Z913,Z1840,Z2806,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3898,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z986,(R u6 Z1921 6),Z2869⟩,⟨⟨Z368,Z3973,Z368,Z368⟩,Z1186,Z2170,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4046,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u32 Z1482 32),Z2365,Z3470⟩,⟨⟨(R u71 Z721 71),Z4131,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1699,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3712⟩⟩,⟨⟨⟨Z187,Z3916,Z187,Z187⟩,(R u117 Z1039 117),(R u7 Z1965 7),Z2910⟩,⟨⟨Z437,Z3991,Z437,Z437⟩,(R (R Z1317 u89 89) u122 122),Z2254,(R Z3313 u96 96)⟩,⟨⟨Z579,Z4065,Z579,Z579⟩,Z1516,Z2401,Z3515⟩,⟨⟨(R Z791 u96 96),(R Z4150 u114 114),(R Z791 u96 96),(R Z791 u96 96)⟩,Z1749,(R u117 Z2729 117),Z3763⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3934,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1095 70),Z2005,(R Z3103 u123 123)⟩,⟨⟨Z473,Z4010,Z473,Z473⟩,(R Z1373 u123 123),Z2271,Z3339⟩,⟨⟨Z633,(R Z4083 u114 114),Z633,Z633⟩,(R u32 Z1541 32),Z2424,Z3578⟩,⟨Z882,(R (R Z1820 u44 44) u52 52),Z2771,Z3818⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3952,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),Z2117,Z3200⟩,⟨⟨Z507,Z4028,Z507,Z507⟩,(R Z1427 u96 96),Z2329,Z3390⟩,⟨⟨(R u70 Z677 70),Z4113,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1585 u96 96),Z2473,Z3633⟩,⟨Z924,Z1846,Z2814,Z3865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z951,Z1851,(R u117 Z2834 117)⟩,⟨⟨(R u71 Z313 71),Z3959,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),(R (R Z2143 u44 44) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z519,Z4033,Z519,Z519⟩,(R Z1449 u25 25),Z2348,Z3422⟩,⟨⟨(R u7 Z691 7),Z4119,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 (R Z1608 u28 28) 32),Z2480,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3903,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z997,(R u70 Z1938 70),Z2886⟩,⟨⟨(R u65 Z396 65),Z3978,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1210 u96 96),(R (R Z2195 u44 44) u59 59),Z3291⟩,⟨⟨Z559,Z4052,Z559,Z559⟩,Z1488,Z2371,Z3489⟩,⟨⟨(R u71 Z730 71),Z4137,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1710,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3719⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3921,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1063 6),(R u7 Z1978 7),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z451,Z3997,Z451,Z451⟩,Z1322,Z2259,Z3318⟩,⟨⟨Z610,(R Z4070 u114 114),Z610,Z610⟩,(R Z1529 u96 96),Z2411,Z3546⟩,⟨⟨Z847,(R Z4156 u115 115),Z847,Z847⟩,Z1760,(R u117 (R u113 Z2739 113) 117),Z3782⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3940,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1103 70),Z2042,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z481,Z4015,Z481,Z481⟩,Z1409,Z2276,Z3372⟩,⟨⟨(R u6 Z650 6),Z4089,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1571,Z2433,Z3610⟩,⟨Z900,Z1830,(R u117 Z2782 117),Z3828⟩⟩⟩,⟨⟨⟨⟨Z35,Z3881,Z35,Z35⟩,Z963,(R u117 Z1886 117),Z2841⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3964 u48 48),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1158,Z2161,(R u61 Z3226 61)⟩,⟨⟨Z526,Z4038,Z526,Z526⟩,Z1468,Z2357,Z3436⟩,⟨⟨(R u7 Z701 7),Z4123,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2484,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3907,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1001,(R u70 Z1946 70),Z2897⟩,⟨⟨Z421,Z3982,Z421,Z421⟩,Z1286,(R (R Z2220 u105 105) u123 123),Z3296⟩,⟨⟨Z570,(R Z4056 u114 114),Z570,Z570⟩,(R u32 Z1496 32),Z2380,Z3501⟩,⟨⟨(R u32 Z751 32),(R (R Z4141 u48 48) u115 115),(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1741 u97 97),Z2692,Z3733⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3925 u114 114),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1074 6),(R u71 Z1994 71),Z3096⟩,⟨⟨Z459,(R Z4001 u114 114),Z459,Z459⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2263,Z3323⟩,⟨⟨Z618,Z4075,Z618,Z618⟩,Z1534,Z2415,Z3568⟩,⟨⟨Z854,Z4164,Z854,Z854⟩,Z1777,Z2753,Z3787⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3945,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1116 7),Z2049,Z3158⟩,⟨⟨Z490,Z4020,Z490,Z490⟩,Z1416,Z2311,Z3378⟩,⟨⟨(R u70 Z664 70),(R Z4105 u48 48),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1576,Z2466,Z3615⟩,⟨Z907,Z1835,Z2793,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3895,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z977 u28 28) u52 52),(R u6 Z1915 6),Z2859⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3968 u115 115),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1174 32),(R (R Z2167 u105 105) u122 122),Z3246⟩,⟨⟨Z532,(R Z4042 u115 115),Z532,Z532⟩,(R (R Z1479 u89 89) u125 125),Z2361,Z3445⟩,⟨⟨(R u71 Z714 71),Z4128,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1695,Z2560,Z3707⟩⟩,⟨⟨⟨Z162,Z3911,Z162,Z162⟩,(R (R Z1027 u5 5) u53 53),(R u70 Z1951 70),Z2907⟩,⟨⟨Z431,Z3986,Z431,Z431⟩,(R (R Z1295 u28 28) u58 58),Z2251,Z3304⟩,⟨⟨Z576,Z4061,Z576,Z576⟩,Z1512,Z2394,Z3510⟩,⟨⟨(R Z786 u96 96),(R Z4146 u48 48),(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1745 u114 114),(R (R Z2696 u114 114) u115 115),Z3750⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3931,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1089 70),(R u71 Z2002 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z468,Z4007,Z468,Z468⟩,(R (R Z1370 u89 89) u123 123),Z2267,Z3333⟩,⟨⟨(R Z627 u69 69),Z4080,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1538 32),Z2420,Z3574⟩,⟨Z863,Z1799,Z2767,Z3810⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3949,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),Z2060,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z503,(R Z4024 u48 48),Z503,Z503⟩,(R Z1423 u96 96),(R Z2326 u125 125),Z3385⟩,⟨⟨(R u70 Z673 70),Z4110,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1582 u96 96),Z2470,Z3621⟩,⟨Z916,Z1841,Z2811,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3899,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z987,(R u6 Z1923 6),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3974,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1190,Z2188,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4047,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u32 Z1483 32),Z2366,Z3471⟩,⟨⟨(R u71 Z723 71),(R Z4132 u48 48),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1701,(R (R Z2567 u52 52) u58 58),Z3713⟩⟩,⟨⟨⟨Z188,Z3917,Z188,Z188⟩,(R u117 Z1045 117),(R u7 Z1967 7),Z2911⟩,⟨⟨Z440,Z3992,Z440,Z440⟩,(R (R Z1318 u89 89) u122 122),Z2255,(R Z3314 u96 96)⟩,⟨⟨Z580,Z4066,Z580,Z580⟩,Z1517,(R Z2404 u48 48),Z3517⟩,⟨⟨(R u1 Z795 1),(R Z4151 u114 114),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1751,(R u117 (R u113 Z2732 113) 117),Z3775⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3935,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1097 70),Z2011,(R Z3104 u122 122)⟩,⟨⟨Z474,Z4011,Z474,Z474⟩,(R (R Z1374 u89 89) u123 123),Z2272,Z3341⟩,⟨⟨(R u6 Z635 6),(R Z4084 u115 115),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1543 32),Z2425,Z3579⟩,⟨(R (R Z894 u81 81) u114 114),(R (R Z1823 u44 44) u52 52),(R Z2776 u53 53),Z3823⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3955,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),Z2135,Z3204⟩,⟨⟨Z510,Z4029,Z510,Z510⟩,Z1428,Z2334,Z3403⟩,⟨⟨(R u70 Z679 70),Z4114,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1589 32),Z2474,Z3641⟩,⟨Z929,Z1847,Z2815,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
