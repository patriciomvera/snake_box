import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3195157) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 131953878499386) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630151028807) (lf 141302345474265)) (node (node (lf 1695879) (lf 3490135) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (lf 7315497029) (lf 131407411962027)) (node (node (lf 18143619768341) (lf 12080685108) (lf 18143619768341) (lf 18143619768341)) (lf 1515673) (lf 120960574849172) (lf 9372026984762097385646)) (node (node (lf 12819112095) (lf 12482723857) (lf 12819112095) (lf 12819112095)) (lf 1564831) (lf 121510733455565) (lf 1153060608667254972))) (node (node (node (lf 565253) (lf 3408169) (lf 565253) (lf 565253)) (node (lf 8560118009301034107016) (lf 14631469140) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7896134315035445444742) (lf 59930162274341)) (node (node (lf 1234000593027235859) (lf 3457381) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12148170899) (lf 6376005711) (lf 68727060930637)) (node (node (lf 119307280490633) (lf 15704563818) (lf 119307280490633) (lf 119307280490633)) (lf 4094124075) (lf 123709622509781) (lf 141303419347177)) (node (node (lf 15100813469) (lf 15704342545) (lf 15100813469) (lf 15100813469)) (lf 17248542897) (lf 53332690001999) (lf 141304359002337))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288703013) (lf 138552827412566) (lf 3288703013) (lf 3288703013)) (lf 128107668906183) (lf 128108608413863)) (node (node (lf 46732801187861) (lf 3375473) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447589) (lf 62128917192783) (lf 1135039063399170220)) (node (node (lf 120407060603027) (lf 12482723847) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504365) (lf 136904298930377) (lf 25233924152)) (node (node (lf 29139809902627) (lf 131951596797976) (lf 29139809902627) (lf 29139809902627)) (lf 1597507) (lf 140202833862815) (lf 17249018081))) (node (node (node (lf 1286277) (lf 3539273) (lf 1286277) (lf 1286277)) (node (lf 1433647) (lf 139653010145376) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 136905372803241)) (node (node (lf 47830433718291) (lf 3375485) (lf 47830433718291) (lf 47830433718291)) (lf 12819161239) (lf 8855446076609906966672) (lf 140203907735783)) (node (node (lf 12684861595) (lf 15704342535) (lf 12684861595) (lf 12684861595)) (lf 12685058221) (lf 999920078253801626) (lf 1024059)) (node (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 53332690051105) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (node (lf 10920724715757726105608) (lf 116561655005256) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 98530627489893313900199942) (lf 9445746397716005191888)) (node (node (lf 927837191354318982) (lf 3211615) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030849709) (lf 139654620758136) (lf 132503030849709) (lf 132503030849709)) (lf 13758980293) (lf 1071986469458690218)) (node (node (lf 10330428896601853558792) (lf 14227767301) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16711622809) (lf 188022797295686) (lf 62129856716849)) (node (node (lf 14966579355) (lf 14227767313) (lf 14966579355) (lf 14966579355)) (lf 12819325103) (lf 139103053766813) (lf 1720444884026638398))) (node (node (node (lf 1613957) (lf 3522857) (lf 1613957) (lf 1613957)) (node (lf 129204361732267) (lf 128657088397396) (lf 129204361732267) (lf 129204361732267)) (lf 8486466157489704943750) (lf 1603340847750348836)) (node (node (lf 10403111059) (lf 3408231) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 14027448519) (lf 110016824881924623630434348)) (node (node (lf 6789122479188201341064) (lf 16912449541) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399648923) (lf 123709622509769) (lf 141303419314353)) (node (node (lf 1306066984232058915) (lf 16643981329) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 12685025441) (lf 69825498701855) (lf 17249067257))) (node (node (node (lf 7379382255801213173892) (lf 3227973) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315365933) (lf 15436824678) (lf 7315365933) (lf 7315365933)) (lf 128106595131529) (lf 1071984270166999238)) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (lf 6936804533563976614036) (lf 101553310987325458780586000) (lf 69826572574823)) (node (node (lf 120409073901723) (lf 14227767303) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810909) (lf 9150593986187843240136) (lf 141303956185305)) (node (node (lf 55528357437477) (lf 102265856147496) (lf 55528357437477) (lf 55528357437477)) (lf 13624713411) (lf 140202699612367) (lf 3187075))) (node (node (node (lf 1679517) (lf 3178833) (lf 1679517) (lf 1679517)) (node (lf 7449468967) (lf 16643981412) (lf 7449468967) (lf 7449468967)) (lf 129207314784459) (lf 1117024664621465768)) (node (node (lf 10256777031044682629126) (lf 3473789) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 104465954029718) (lf 186923151433796) (lf 140203907735727)) (node (node (lf 14832378013) (lf 16643981319) (lf 14832378013) (lf 14832378013)) (lf 16980091037) (lf 53332555767885) (lf 1702429936700964922)) (node (node (lf 56628003266595) (lf 131953475846196) (lf 56628003266595) (lf 56628003266595)) (lf 117111478853827) (lf 1585320401457348640) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3244321) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 13422592072) (lf 128104447402149) (lf 128104447402149)) (lf 127007083520195) (lf 9445746397715736690848)) (node (node (lf 401425) (lf 3408225) (lf 401425) (lf 401425)) (lf 11879686313) (lf 14832771277) (lf 1941613)) (node (node (lf 84122774184073) (lf 1785989) (lf 84122774184073) (lf 84122774184073)) (lf 101716973658265) (lf 122610110881991) (lf 1657386792661942320)) (node (node (lf 1318945) (lf 1785873) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 139103322218653) (lf 140203773386943))) (node (node (node (lf 581639) (lf 3391797) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 139652204838996) (lf 102816082649251) (lf 102816082649251)) (lf 44535120437257) (lf 196819964190758)) (node (node (lf 1220629) (lf 3539303) (lf 1220629) (lf 1220629)) (lf 31339638464533) (lf 14966972619) (lf 139104127639757)) (node (node (lf 7969822190145161576584) (lf 1187847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911211163) (lf 119311441666201) (lf 8892402629997261095088)) (node (node (lf 15235063971) (lf 17046683665) (lf 15235063971) (lf 15235063971)) (lf 17248493729) (lf 123710025195735) (lf 141304224751857))) (node (node (node (lf 630801) (lf 3162439) (lf 630801) (lf 630801)) (node (lf 15906218155) (lf 16913219708) (lf 15906218155) (lf 15906218155)) (lf 8560226109437932765320) (lf 1071983720075411622)) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 132505178595529) (lf 69826438324327)) (node (node (lf 1286173) (lf 1785863) (lf 1286173) (lf 1286173)) (lf 12685107373) (lf 9150593986187843141784) (lf 140754200363224)) (node (node (lf 95119098552483) (lf 131952670539816) (lf 95119098552483) (lf 95119098552483)) (lf 15235375299) (lf 9371954918371161194702) (lf 3326211))) (node (node (node (lf 385041) (lf 3391829) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 131956831289446) (lf 16040468655) (lf 16040468655)) (lf 129207314768067) (lf 1925227)) (node (node (lf 10671562903) (lf 1089543) (lf 10671562903) (lf 10671562903)) (lf 66524279119913) (lf 121510599237829) (lf 140203773485263)) (node (node (lf 1302559) (lf 17046683655) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 68725987057693) (lf 8389369917)) (node (node (lf 127004935774371) (lf 109963645616186) (lf 127004935774371) (lf 127004935774371)) (lf 918844288368394372) (lf 123710025212121) (lf 3326221)))) (node (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 6789194545579406164104) (lf 136352864600136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393151171) (lf 15504007331)) (node (node (lf 1450129) (lf 3514795) (lf 1450129) (lf 1450129)) (lf 8855234388183685070992) (lf 15906611405) (lf 59930565189709)) (node (node (lf 119309428007063) (lf 1089636) (lf 119309428007063) (lf 119309428007063)) (lf 16711622825) (lf 122060287959190) (lf 132507192107217)) (node (node (lf 10625473221738958618640) (lf 819217) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12819341473) (lf 9298167940976811278492) (lf 1153061708313116862))) (node (node (node (lf 1630343) (lf 3277117) (lf 1630343) (lf 1630343)) (node (lf 837765199746654370) (lf 126458199326806) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142137864) (lf 128108608643271)) (node (node (lf 46732801122323) (lf 3309933) (lf 46732801122323) (lf 46732801122323)) (lf 1387139475112755220) (lf 16040845519) (lf 1135039063399416012)) (node (node (lf 1270046982769180699) (lf 11274616839) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 855787295844155546) (lf 123709622493337) (lf 1859763)) (node (node (lf 12013887651) (lf 102264782405656) (lf 12013887651) (lf 12013887651)) (lf 1153025970829459616) (lf 123710025162959) (lf 17249050865))) (node (node (node (lf 9887797121271134814212) (lf 3375433) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992677) (lf 128657893703776) (lf 12684992677) (lf 12684992677)) (lf 1663051) (lf 136904835915977)) (node (node (lf 7822122132367603810436) (lf 3539321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819308695) (lf 132506252353741) (lf 132507192090855)) (node (node (lf 6241361941) (lf 819207) (lf 6241361941) (lf 6241361941)) (lf 103916399665309) (lf 121510733373595) (lf 1153058409375531192)) (node (node (lf 774711505958748292) (lf 102266661453876) (lf 774711505958748292) (lf 774711505958748292)) (lf 46734412128323) (lf 9371954918370892693662) (lf 3514795))) (node (node (node (lf 1433745) (lf 3359063) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 131957099724906) (lf 12819226791) (lf 12819226791)) (lf 5436448843) (lf 131407546245291)) (node (node (lf 14429642899) (lf 1187973) (lf 14429642899) (lf 14429642899)) (lf 12416622761) (lf 120960776315076) (lf 9372026984762366017742)) (node (node (lf 6375596055) (lf 11274616849) (lf 6375596055) (lf 6375596055)) (lf 12819325103) (lf 123709890978005) (lf 139104127525053)) (node (node (lf 11745419427) (lf 123157785346106) (lf 11745419427) (lf 11745419427)) (lf 1630279) (lf 123710025179297) (lf 3260687))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 136351925076026) (lf 1384489) (lf 1384489)) (lf 56630687899719) (lf 123709890961569)) (node (node (lf 1433759) (lf 3244381) (lf 1433759) (lf 1433759)) (node (lf 11215841098488869093392) (lf 138554572243056) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315628109) (lf 131407411765419)) (node (node (lf 18143619768329) (lf 12482723845) (lf 18143619768329) (lf 18143619768329)) (lf 2039993) (lf 990910679573102740) (lf 9372022478413690945710)) (node (node (lf 14966595743) (lf 12483436602) (lf 14966595743) (lf 14966595743)) (lf 2089151) (lf 139103053766869) (lf 139104060407996))) (node (node (node (lf 1122437) (lf 3424553) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 123159530176596) (lf 1400875) (lf 1400875)) (lf 8486430125394151096454) (lf 195720318328900)) (node (node (lf 10134659219) (lf 3506533) (lf 10134659219) (lf 10134659219)) (lf 1532083) (lf 6375989319) (lf 68727060930605)) (node (node (lf 119309428007061) (lf 16107044869) (lf 119309428007061) (lf 119309428007061)) (lf 105016045559979) (lf 119311441764553) (lf 132507057856689)) (node (node (lf 15100813465) (lf 15704662122) (lf 15100813465) (lf 15100813465)) (lf 17248542881) (lf 69825498701911) (lf 17249067261))) (node (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315267629) (lf 139652339056726) (lf 7315267629) (lf 7315267629)) (lf 119311039013061) (lf 131407143526599)) (node (node (lf 83418980840616371454885892) (lf 3408241) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103916265447573) (lf 62127843418185) (lf 1957999)) (node (node (lf 120409073885339) (lf 12483354682) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504349) (lf 123709622395033) (lf 25233924152)) (node (node (lf 55528088969251) (lf 138548666662936) (lf 55528088969251) (lf 55528088969251)) (lf 4765294659) (lf 122610245099727) (lf 17248952545))) (node (node (node (lf 1417349) (lf 3162443) (lf 1417349) (lf 1417349)) (node (lf 3288719399) (lf 15435874404) (lf 3288719399) (lf 3288719399)) (lf 129206509478091) (lf 132506789159081)) (node (node (lf 47830836387863) (lf 3391869) (lf 47830836387863) (lf 47830836387863)) (lf 104465954128038) (lf 8855446076609772716176) (lf 132507192058063)) (node (node (lf 14832345243) (lf 15704580202) (lf 14832345243) (lf 14832345243)) (lf 12685058205) (lf 120960977551514) (lf 1040491)) (node (node (lf 25841275035683) (lf 12080414772) (lf 25841275035683) (lf 25841275035683)) (lf 55531042086981) (lf 53332689952801) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218145800) (lf 117661166649416) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 98531217785703672605851654) (lf 8302034753247350751392)) (node (node (lf 1187857) (lf 3277151) (lf 1187857) (lf 1187857)) (node (lf 11879702697) (lf 139654889193596) (lf 11879702697) (lf 11879702697)) (lf 14832738507) (lf 1071986469458493610)) (node (node (lf 10330428900450345598984) (lf 14228168788) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12416622761) (lf 188022797295638) (lf 62129722499121)) (node (node (lf 12819095703) (lf 14228267092) (lf 12819095703) (lf 12819095703)) (lf 12819325087) (lf 123709890928845) (lf 141304358887647))) (node (node (node (lf 73735) (lf 3178801) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 131955623329876) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 1603340847750348836)) (node (node (lf 12013723795) (lf 3424615) (lf 12013723795) (lf 12013723795)) (lf 12550824083) (lf 14966989007) (lf 139104396091627)) (node (node (lf 7969714099905612644488) (lf 16912523388) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399583387) (lf 136904298930391) (lf 132506789224625)) (node (node (lf 11208532131) (lf 16644186232) (lf 11208532131) (lf 11208532131)) (lf 17248526513) (lf 69825364418639) (lf 141304358904033))) (node (node (node (lf 7379454313395251101828) (lf 3260741) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686315) (lf 15705260138) (lf 11879686315) (lf 11879686315)) (lf 128107668971721) (lf 1071984270166999206)) (node (node (lf 117108525670547) (lf 3252619) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571364) (lf 101553901283135817486237712) (lf 62129856897103)) (node (node (lf 120409073868947) (lf 14228185172) (lf 120409073868947) (lf 120409073868947)) (lf 11658617006051033448476) (lf 8265118743802991411352) (lf 141303956185273)) (node (node (lf 55528894308389) (lf 14631108648) (lf 55528894308389) (lf 55528894308389)) (lf 15235326147) (lf 140202699612319) (lf 3195139))) (node (node (node (lf 1679533) (lf 3211601) (lf 1679533) (lf 1679533)) (node (lf 11879702699) (lf 16912449636) (lf 11879702699) (lf 11879702699)) (lf 120410416439491) (lf 1080992019110232232)) (node (node (lf 87421443301523) (lf 3359103) (lf 87421443301523) (lf 87421443301523)) (lf 104465551376534) (lf 186923151433748) (lf 140203773485287)) (node (node (lf 12684861589) (lf 16644104312) (lf 12684861589) (lf 12684861589)) (lf 139100905971885) (lf 68725987057749) (lf 2072701)) (node (node (lf 10846892702916925472774) (lf 136351522422836) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 117111747289283) (lf 12986944728738600452128) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 126457259802696) (lf 128104984289447) (lf 128104984289447)) (lf 118211393167559) (lf 9445746396616225063072)) (node (node (lf 663569) (lf 3440993) (lf 663569) (lf 663569)) (lf 132503030833321) (lf 15906513101) (lf 62129722712165)) (node (node (lf 101715094462613) (lf 15033171973) (lf 101715094462613) (lf 101715094462613)) (lf 136901614280873) (lf 122610110881943) (lf 1657386792527724592)) (node (node (lf 53328528793629) (lf 1786001) (lf 53328528793629) (lf 53328528793629)) (lf 17114325167) (lf 139103053717709) (lf 140754603065566))) (node (node (node (lf 1122439) (lf 3473717) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 14631485526) (lf 129204361715875) (lf 129204361715875)) (lf 1477224663142154308) (lf 1612349146650951718)) (node (node (lf 29138736029715) (lf 3359083) (lf 29138736029715) (lf 29138736029715)) (lf 33538661720085) (lf 16040714443) (lf 139104127639725)) (node (node (lf 7969822190145161560200) (lf 1187975) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 102816351084699) (lf 136903762043033) (lf 9445818464107209818288)) (node (node (lf 11476983971) (lf 17046839422) (lf 11476983971) (lf 11476983971)) (lf 17248428193) (lf 123710025195727) (lf 141304224751841))) (node (node (node (lf 368669) (lf 3211591) (lf 368669) (lf 368669)) (node (lf 11879686309) (lf 17047437438) (lf 11879686309) (lf 11879686309)) (lf 8560262138234951729288) (lf 136905372803303)) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163456660) (lf 132506252353743) (lf 69826438291535)) (node (node (lf 2214830101) (lf 1785991) (lf 2214830101) (lf 2214830101)) (lf 12685107357) (lf 9150593986187708924056) (lf 140754200363192)) (node (node (lf 99517145063587) (lf 136350717116456) (lf 99517145063587) (lf 99517145063587)) (lf 1017924579749298371) (lf 8265145767599913156766) (lf 3416479))) (node (node (node (lf 647185) (lf 3424597) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 136354877866086) (lf 11745452199) (lf 11745452199)) (lf 981897982156300482) (lf 13355938164705535279146)) (node (node (lf 118208171548823) (lf 1106053) (lf 118208171548823) (lf 118208171548823)) (lf 66524279119897) (lf 121510599237781) (lf 140203773485231)) (node (node (lf 2214846487) (lf 17046757502) (lf 2214846487) (lf 2214846487)) (lf 1432179320012783646) (lf 12839366271999003951132) (lf 1711436585126035516)) (node (node (lf 11745435815) (lf 116560715481146) (lf 11745435815) (lf 11745435815)) (lf 954873085387358340) (lf 141302345490653) (lf 3162383)))) (node (node (node (node (lf 73733) (lf 3227941) (lf 73733) (lf 73733)) (node (lf 8560081976655523119240) (lf 138551887888456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007486173379) (lf 15772442819)) (node (node (lf 1712273) (lf 3375461) (lf 1712273) (lf 1712273)) (lf 1482931) (lf 8707854109071898132676) (lf 68727060930661)) (node (node (lf 101715631349909) (lf 15435874309) (lf 101715631349909) (lf 101715631349909)) (lf 16711622809) (lf 118761685827734) (lf 132507192107185)) (node (node (lf 10805829785) (lf 1187940) (lf 10805829785) (lf 10805829785)) (lf 17248542909) (lf 9298154428528259072156) (lf 140203706269886))) (node (node (node (lf 1122313) (lf 3309885) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438178) (lf 128657222615126) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912455614661) (lf 128108608643239)) (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 8781650092566125297862) (lf 1135039063399415980)) (node (node (lf 102815008792731) (lf 11275395112) (lf 102815008792731) (lf 102815008792731)) (lf 846779546229620890) (lf 136903762026697) (lf 1851570)) (node (node (lf 15235113123) (lf 14630977560) (lf 15235113123) (lf 15235113123)) (lf 1153025970829394080) (lf 140202833862871) (lf 17249050849))) (node (node (node (lf 1286289) (lf 3408201) (lf 1286289) (lf 1286289)) (node (lf 15906218149) (lf 131956428636256) (lf 15906218149) (lf 15906218149)) (lf 1486230763086635074) (lf 136904835915945)) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819259559) (lf 132506252353737) (lf 140203907735787)) (node (node (lf 6241624093) (lf 1106020) (lf 6241624093) (lf 6241624093)) (lf 139100906021045) (lf 122610245001371) (lf 1153058409375531192)) (node (node (lf 810740302977712260) (lf 109963242962996) (lf 810740302977712260) (lf 810740302977712260)) (lf 55530505150531) (lf 9371950412022486253726) (lf 3547567))) (node (node (node (lf 1695889) (lf 3408215) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 136355146301546) (lf 16040452263) (lf 16040452263)) (lf 5436448837) (lf 130307900334283)) (node (node (lf 14429708439) (lf 10201636888) (lf 14429708439) (lf 14429708439)) (lf 12416622745) (lf 990910679573102740) (lf 9372026984762366017710)) (node (node (lf 6375858207) (lf 11275477032) (lf 6375858207) (lf 6375858207)) (lf 12819325087) (lf 123709890977997) (lf 140754468831452)) (node (node (lf 127005338427555) (lf 12483067962) (lf 127005338427555) (lf 127005338427555)) (lf 47833655337027) (lf 141302345490641) (lf 3293455))))) (node (node (node (node (node (lf 1204357) (lf 3162391) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 138550948364346) (lf 26940786663461) (lf 26940786663461)) (lf 56630687883331) (lf 141302345474257)) (node (node (lf 1695903) (lf 3277149) (lf 1695903) (lf 1695903)) (node (lf 97318524526761) (lf 139654083887216) (lf 97318524526761) (lf 97318524526761)) (lf 100344827939109294114947140) (lf 129207851638955)) (node (node (lf 31338296188937) (lf 12483338298) (lf 31338296188937) (lf 31338296188937)) (lf 12416524441) (lf 1761367) (lf 1974385)) (node (node (lf 10671579287) (lf 13422362641) (lf 10671579287) (lf 10671579287)) (lf 17114325167) (lf 121510733455517) (lf 1153060608667254972))) (node (node (node (lf 1220741) (lf 3457321) (lf 1220741) (lf 1220741)) (node (lf 96218878664867) (lf 14227898452) (lf 96218878664867) (lf 96218878664867)) (lf 8486466154191170060422) (lf 195720318328868)) (node (node (lf 10403094675) (lf 3539301) (lf 10403094675) (lf 10403094675)) (lf 1466531) (lf 7449862223) (lf 68726792429645)) (node (node (lf 119307817394313) (lf 16107217008) (lf 119307817394313) (lf 119307817394313)) (lf 105016045559963) (lf 136903762043093) (lf 141303419347153)) (node (node (lf 8264866511433774596240) (lf 16107044881) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685090977) (lf 53332690001951) (lf 141304358969585))) (node (node (node (lf 110512261243017) (lf 3490115) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009381) (lf 15034171488) (lf 4094009381) (lf 4094009381)) (lf 128107132035269) (lf 127008828350631)) (node (node (lf 99516071190675) (lf 3441009) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 62128917192781) (lf 62129856929895)) (node (node (lf 102815008776339) (lf 13422362631) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860085) (lf 136904298930329) (lf 25233924152)) (node (node (lf 55528894275619) (lf 139648178307096) (lf 55528894275619) (lf 55528894275619)) (lf 1450199766641705027) (lf 140202699612375) (lf 9482770506747171700960))) (node (node (node (lf 1679493) (lf 3244363) (lf 1679493) (lf 1679493)) (node (lf 7449485359) (lf 15704342628) (lf 7449485359) (lf 7449485359)) (lf 120410282221763) (lf 136904835670185)) (node (node (lf 47830836371475) (lf 3416479) (lf 47830836371475) (lf 47830836371475)) (lf 104465954128022) (lf 1744981) (lf 132507192058031)) (node (node (lf 10805813397) (lf 16107044871) (lf 10805813397) (lf 10805813397)) (lf 16980091061) (lf 122060489179290) (lf 1040443)) (node (node (lf 56627600613411) (lf 126455917625396) (lf 56627600613411) (lf 56627600613411)) (lf 97926090784102505085681668) (lf 53332555735073) (lf 3326217)))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218129416) (lf 14631370824) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 113812943986883) (lf 9445746397716005191840)) (node (node (lf 139273) (lf 3318163) (lf 139273) (lf 139273)) (lf 132503030849705) (lf 15906480331) (lf 1062978719843958954)) (node (node (lf 10330428900450345582600) (lf 14362386518) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12416622745) (lf 188022327394326) (lf 1657386792662171728)) (node (node (lf 14966579351) (lf 14362001425) (lf 14966579351) (lf 14966579351)) (lf 17114325179) (lf 139103322218709) (lf 141304358887615))) (node (node (node (lf 188423) (lf 3211569) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 136353669906516) (lf 129204227498147) (lf 129204227498147)) (lf 44535120453701) (lf 1892455)) (node (node (lf 12013756563) (lf 3457383) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 16040730831) (lf 132507057873101)) (node (node (lf 7969822190145161576596) (lf 17046683653) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015911276715) (lf 123709622509721) (lf 9445818464107210014928)) (node (node (lf 11476967587) (lf 16912449553) (lf 11476967587) (lf 11476967587)) (lf 17248526497) (lf 69825364418591) (lf 17249067249))) (node (node (node (lf 237585) (lf 3293509) (lf 237585) (lf 237585)) (node (lf 11611234469) (lf 16107913328) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443769540) (lf 1044962122311188646)) (node (node (lf 117110136283283) (lf 3375481) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 114912858317001) (lf 62129856897071)) (node (node (lf 837756402579759250) (lf 14362001415) (lf 837756402579759250) (lf 837756402579759250)) (lf 11658900734477227884572) (lf 9150593986187843240088) (lf 141303956054201)) (node (node (lf 55528894341157) (lf 123156577386536) (lf 55528894341157) (lf 55528894341157)) (lf 13624729795) (lf 140202699579599) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 3342673) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879702695) (lf 17046683748) (lf 11879702695) (lf 11879702695)) (lf 129206509461699) (lf 1117020816129196200)) (node (node (lf 10268893331) (lf 3383707) (lf 10268893331) (lf 10268893331)) (lf 1515577) (lf 186922681532436) (lf 131407411994831)) (node (node (lf 14832345237) (lf 16912449543) (lf 14832345237) (lf 14832345237)) (lf 139100905971869) (lf 53332555767837) (lf 8389501021)) (node (node (lf 96218610196643) (lf 138550545711156) (lf 96218610196643) (lf 96218610196643)) (lf 117111747322053) (lf 1585320401457250336) (lf 3260685)))) (node (node (node (node (lf 1597603) (lf 3359011) (lf 1597603) (lf 1597603)) (node (lf 128105521160359) (lf 128656283091016) (lf 128105521160359) (lf 128105521160359)) (lf 127007486189767) (lf 15772475619)) (node (node (lf 1187977) (lf 3473761) (lf 1187977) (lf 1187977)) (lf 16174686381) (lf 14832738501) (lf 68727060930667)) (node (node (lf 119307280507029) (lf 15033475168) (lf 119307280507029) (lf 119307280507029)) (lf 136901614280857) (lf 122609976533143) (lf 132507192107241)) (node (node (lf 53328528793625) (lf 15033171985) (lf 53328528793625) (lf 53328528793625)) (lf 17114325151) (lf 139103053717661) (lf 140754603065534))) (node (node (node (lf 1237127) (lf 3506485) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 123159664394326) (lf 129205167055019) (lf 129205167055019)) (lf 1477220814650114056) (lf 196819494158374)) (node (node (lf 46730922074131) (lf 3391851) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674337476644) (lf 14966972615) (lf 139104396091597)) (node (node (lf 1269787) (lf 10200743943) (lf 1269787) (lf 1269787)) (lf 855787295844221098) (lf 123709622493385) (lf 9445818464106941382832)) (node (node (lf 12013854883) (lf 92369177608216) (lf 12013854883) (lf 12013854883)) (lf 855787295642878112) (lf 140202833862875) (lf 17249050873))) (node (node (node (lf 630813) (lf 3227975) (lf 630813) (lf 630813)) (node (lf 12685025453) (lf 15033204832) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443769480) (lf 132506789404873)) (node (node (lf 117110136348821) (lf 3473785) (lf 117110136348821) (lf 117110136348821)) (lf 12819308723) (lf 123709085556937) (lf 69826438291503)) (node (node (lf 6241394717) (lf 15033171975) (lf 6241394717) (lf 6241394717)) (lf 16980091067) (lf 122610379350219) (lf 140754200232120)) (node (node (lf 99517413499043) (lf 138549740404776) (lf 99517413499043) (lf 99517413499043)) (lf 1613893) (lf 9371954918371161194654) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 3473749) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819226795) (lf 138553901154406) (lf 12819226795) (lf 12819226795)) (lf 1053955576194228418) (lf 131407546245347)) (node (node (lf 14429659287) (lf 1187845) (lf 14429659287) (lf 14429659287)) (lf 66524279021593) (lf 119311307415701) (lf 140203773452495)) (node (node (lf 6375612447) (lf 10200743953) (lf 6375612447) (lf 6375612447)) (lf 11732696719070832476190) (lf 12839492374438441811996) (lf 141304224653533)) (node (node (lf 127005338443943) (lf 117660227125306) (lf 127005338443943) (lf 127005338443943)) (lf 954875284410613892) (lf 123710025212065) (lf 3211535)))) (node (node (node (node (lf 172037) (lf 3162407) (lf 172037) (lf 172037)) (node (lf 8560118005452542083208) (lf 139651399532616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023044291) (lf 15772442787)) (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 1695823) (lf 62129722662989)) (node (node (lf 119307817394325) (lf 15436128358) (lf 119307817394325) (lf 119307817394325)) (lf 136901614182553) (lf 999917878962077846) (lf 141303419363561)) (node (node (lf 15100813471) (lf 15435874321) (lf 15100813471) (lf 15100813471)) (lf 12819308721) (lf 9298167940976408625308) (lf 141304359002361))) (node (node (node (lf 40134926082057) (lf 3211583) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944578930204834) (lf 131955757547606) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128106595147973) (lf 131407277777095)) (node (node (lf 46731190542357) (lf 3211631) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608667668) (lf 1712209) (lf 1080994218401956012)) (node (node (lf 120407194837147) (lf 12080021511) (lf 120407194837147) (lf 120407194837147)) (lf 855786745484361882) (lf 119311307448473) (lf 2039929)) (node (node (lf 8338730055520019054755) (lf 10201366552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1153025970560958624) (lf 123710025162911) (lf 141303956250849))) (node (node (node (lf 1417361) (lf 3457353) (lf 1417361) (lf 1417361)) (node (lf 15906349229) (lf 136354475212896) (lf 15906349229) (lf 15906349229)) (lf 1486246156383649867) (lf 128108608430249)) (node (node (lf 7822230220957885309060) (lf 3219847) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819259543) (lf 8265082710607389065360) (lf 132507192090831)) (node (node (lf 10805813403) (lf 15435874311) (lf 10805813403) (lf 10805813403)) (lf 139100906021037) (lf 122060556427466) (lf 1040509)) (node (node (lf 810742502000967812) (lf 117659824472116) (lf 810742502000967812) (lf 810742502000967812)) (lf 55531042021443) (lf 1843297) (lf 3383707))) (node (node (node (lf 1302663) (lf 3424599) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 138554169589866) (lf 16040583343) (lf 16040583343)) (lf 6241787981) (lf 130307900137643)) (node (node (lf 7895918115861830975622) (lf 11275378728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16711622837) (lf 120960776315028) (lf 8855513644349823500462)) (node (node (lf 10805829787) (lf 12080021521) (lf 10805829787) (lf 10805829787)) (lf 17114325179) (lf 139103322218715) (lf 140754468831420)) (node (node (lf 15503515811) (lf 126456320278586) (lf 15503515811) (lf 15503515811)) (lf 56629748359235) (lf 123710025113761) (lf 3522835))))) (node (node (node (node (node (lf 1335429) (lf 3211543) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218145828) (lf 139650460008506) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 56630687948871) (lf 123709622460577)) (node (node (lf 1695919) (lf 3342685) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 138555109113976) (lf 11879702701) (lf 11879702701)) (lf 14027432139) (lf 1071986469458690250)) (node (node (lf 10330428900450345598996) (lf 13422862408) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16711622825) (lf 52232641372183) (lf 62129856946257)) (node (node (lf 12819095707) (lf 13422960712) (lf 12819095707) (lf 12819095707)) (lf 17114325151) (lf 139103053766861) (lf 2089087))) (node (node (node (lf 1351813) (lf 3506473) (lf 1351813) (lf 1351813)) (node (lf 102816082665643) (lf 126458065109076) (lf 102816082665643) (lf 102816082665643)) (lf 8486466157489772093574) (lf 195719848296484)) (node (node (lf 12013707411) (lf 3359079) (lf 12013707411) (lf 12013707411)) (lf 1466515) (lf 14027448523) (lf 68726792429613)) (node (node (lf 119309428072601) (lf 16644087928) (lf 119309428072601) (lf 119309428072601)) (lf 103916399648939) (lf 119311441764505) (lf 141303419314385)) (node (node (lf 2617548835) (lf 16107315312) (lf 2617548835) (lf 2617548835)) (lf 17248526521) (lf 69825498701903) (lf 141304358969569))) (node (node (node (lf 6198790635083801870468) (lf 3195205) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315234853) (lf 1785956) (lf 7315234853) (lf 7315234853)) (lf 128107668906181) (lf 131407143297191)) (node (node (lf 117108257235091) (lf 3457393) (lf 117108257235091) (lf 117108257235091)) (lf 103915996881045) (lf 62128917192777) (lf 69826572574827)) (node (node (lf 120407194820755) (lf 13422878792) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810925) (lf 136903761928345) (lf 25233924152)) (node (node (lf 29140078370853) (lf 98967321215016) (lf 29140078370853) (lf 29140078370853)) (lf 13356277955) (lf 122610245099679) (lf 3162371))) (node (node (node (lf 1417373) (lf 3457357) (lf 1417373) (lf 1417373)) (node (lf 4228243495) (lf 16107044964) (lf 4228243495) (lf 4228243495)) (lf 129206375243971) (lf 1117024664621465800)) (node (node (lf 10256524826167014998022) (lf 3441021) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 101167016493206) (lf 51132995510293) (lf 140203907735759)) (node (node (lf 12684894365) (lf 16107233392) (lf 12684894365) (lf 12684894365)) (lf 16980091053) (lf 1810525) (lf 876603)) (node (node (lf 56628003282983) (lf 128654940913716) (lf 56628003282983) (lf 56628003282983)) (lf 112713432342723) (lf 1585320401457348688) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3162395) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 123158724870216) (lf 97318121824421) (lf 97318121824421)) (lf 118210990497987) (lf 9445746397716005126304)) (node (node (lf 270353) (lf 3375457) (lf 270353) (lf 270353)) (lf 16174686383) (lf 14027432133) (lf 1071985919098699946)) (node (node (lf 88520954929301) (lf 1785861) (lf 88520954929301) (lf 88520954929301)) (lf 16711622837) (lf 1540282755446259734) (lf 1657386792662171696)) (node (node (lf 14966841503) (lf 14362484822) (lf 14966841503) (lf 14966841503)) (lf 140200551866543) (lf 139103322218701) (lf 141304358756543))) (node (node (node (lf 319495) (lf 3309873) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 138552693194836) (lf 129205167038635) (lf 129205167038635)) (lf 40136939708425) (lf 196819964190790)) (node (node (lf 801725406134829203) (lf 3506535) (lf 801725406134829203) (lf 801725406134829203)) (lf 33538930286629) (lf 13893198023) (lf 132507057873069)) (node (node (lf 7969822186296669536392) (lf 17046741118) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015911276699) (lf 136903762043081) (lf 9445818464107210014896)) (node (node (lf 12013838499) (lf 16912621692) (lf 12013838499) (lf 12013838499)) (lf 17248493745) (lf 12913288357382309134366) (lf 17249067233))) (node (node (node (lf 368657) (lf 3342661) (lf 368657) (lf 368657)) (node (lf 12684992683) (lf 16644784248) (lf 12684992683) (lf 12684992683)) (lf 7969930299079227113608) (lf 1071984270166769830)) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (lf 828761849185206420) (lf 123709085573321) (lf 69826572574767)) (node (node (lf 981871590655615122) (lf 14362402902) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107381) (lf 9150562459341049888920) (lf 136904835801273)) (node (node (lf 88253503491431971867082756) (lf 128654135607336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15235342531) (lf 140202699579551) (lf 3227907))) (node (node (node (lf 253969) (lf 3375445) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 128658296356966) (lf 12819243183) (lf 12819243183)) (lf 129207314800843) (lf 1117024664621220008)) (node (node (lf 118207768879251) (lf 3441023) (lf 118207768879251) (lf 118207768879251)) (lf 31339638497305) (lf 1531274456545656852) (lf 131407411994799)) (node (node (lf 14832607389) (lf 16912539772) (lf 14832607389) (lf 14832607389)) (lf 9298010295745849426076) (lf 68725987057741) (lf 8389500989)) (node (node (lf 11342766243) (lf 139650057355316) (lf 11342766243) (lf 11342766243)) (lf 7822338331541218279556) (lf 1585320401323032608) (lf 3293453)))) (node (node (node (node (lf 873787397950718084) (lf 3178789) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289445) (lf 131954818023496) (lf 128104984289445) (lf 128104984289445)) (lf 127008023060679) (lf 15504007363)) (node (node (lf 1319057) (lf 3490145) (lf 1319057) (lf 1319057)) (lf 16174686377) (lf 15906480325) (lf 68726792478821)) (node (node (lf 119307817394327) (lf 819205) (lf 119307817394327) (lf 119307817394327)) (lf 12416524441) (lf 122060287959238) (lf 141303419363565)) (node (node (lf 53328528777241) (lf 15033573472) (lf 53328528777241) (lf 53328528777241)) (lf 12819341489) (lf 8265136760400524181660) (lf 140754602934462))) (node (node (node (lf 1368199) (lf 3522869) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 14362116182) (lf 129205167022243) (lf 129205167022243)) (lf 1477224663142154248) (lf 131407277777123)) (node (node (lf 46731190509587) (lf 3178861) (lf 46731190509587) (lf 46731190509587)) (lf 1387141674337476628) (lf 16040714439) (lf 139104396091565)) (node (node (lf 32437673615379) (lf 10201653272) (lf 32437673615379) (lf 32437673615379)) (lf 855787295844221082) (lf 136904298930389) (lf 9445818463007429755056)) (node (node (lf 15235080355) (lf 98966247473176) (lf 15235080355) (lf 15235080355)) (lf 1153025970829459632) (lf 123710025195679) (lf 141304224686305))) (node (node (node (lf 630829) (lf 3260743) (lf 630829) (lf 630829)) (node (lf 15906250925) (lf 126458870415456) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443753096) (lf 132506789404841)) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12416606359) (lf 132505178579145) (lf 110621361578709332567638062)) (node (node (lf 4093878293) (lf 15033491552) (lf 4093878293) (lf 4093878293)) (lf 103916399665325) (lf 122610379350171) (lf 136904768684216)) (node (node (lf 99517413531813) (lf 139649252048936) (lf 99517413531813) (lf 99517413531813)) (lf 55530236715075) (lf 9371954918371161129118) (lf 3482023))) (node (node (node (lf 1302673) (lf 3490133) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 139653412798566) (lf 16040452267) (lf 16040452267)) (lf 1679437) (lf 131407546245323)) (node (node (lf 118208171532435) (lf 1089553) (lf 118208171532435) (lf 118208171532435)) (lf 1515701) (lf 121510330671253) (lf 140203773452463)) (node (node (lf 4228112407) (lf 10201735192) (lf 4228112407) (lf 4228112407)) (lf 1564859) (lf 12839492374438441746460) (lf 141304224522429)) (node (node (lf 15503532199) (lf 14631256122) (lf 15503532199) (lf 15503532199)) (lf 954875284611965060) (lf 141302345490649) (lf 3244303)))) (node (node (node (node (lf 303109) (lf 3211559) (lf 303109) (lf 303109)) (node (lf 8560118009301034123400) (lf 117661971955796) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023109831) (lf 1053968771877191842)) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (lf 12148170915) (lf 5436465223) (lf 62129722662957)) (node (node (lf 101715094446217) (lf 15704342533) (lf 101715094446217) (lf 101715094446217)) (lf 1531963) (lf 122060220711062) (lf 132507192074417)) (node (node (lf 10805813401) (lf 15436226662) (lf 10805813401) (lf 10805813401)) (lf 17248542905) (lf 1826911) (lf 141304359002353))) (node (node (node (lf 79790579942186610048679940) (lf 3277119) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 136353804124246) (lf 1417261) (lf 1417261)) (lf 128107132035271) (lf 131407277777063)) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (lf 103915996995733) (lf 62127843434569) (lf 1135037413930401964)) (node (node (lf 102814874558611) (lf 12080701492) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 136903762026649) (lf 3080313)) (node (node (lf 1351717) (lf 128653061865496) (lf 1351717) (lf 1351717)) (lf 1153024871049330848) (lf 140202833862863) (lf 17249018097))) (node (node (node (lf 1679505) (lf 3490121) (lf 1679505) (lf 1679505)) (node (lf 8707709976289488486564) (lf 138553498501216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1486246156383641666) (lf 136905372803273)) (node (node (lf 1237015) (lf 3342715) (lf 1237015) (lf 1237015)) (lf 12013854871) (lf 8855378520966094717072) (lf 132507192090799)) (node (node (lf 10537361557) (lf 15436144742) (lf 10537361557) (lf 10537361557)) (lf 139100906021021) (lf 122060556427418) (lf 1024107)) (node (node (lf 810742502202318980) (lf 14631206964) (lf 810742502202318980) (lf 810742502202318980)) (lf 55530505183301) (lf 53332690051153) (lf 3178761))) (node (node (node (lf 1433735) (lf 3473751) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 139653681234026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241755205) (lf 131407411962059)) (node (node (lf 1253401) (lf 12080021509) (lf 1253401) (lf 1253401)) (lf 1515689) (lf 118761551593620) (lf 9372026984762365821102)) (node (node (lf 10805829783) (lf 12080783412) (lf 10805829783) (lf 10805829783)) (lf 1564847) (lf 123709890977949) (lf 140754468700348)) (node (node (lf 15503581351) (lf 128655343566906) (lf 15503581351) (lf 15503581351)) (lf 47834058006599) (lf 123709890961617) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23543a34b29880e1424252862e964f0c3c3df8752964b105c3264b2391962152590c2f716312c7e291851a963b1b8439a4b1b8e8a2a7e54f883096330d941df4b1785360bf41734b1586ca1df2589c34505692c4647688a6961f0f843134b0d86c201b2581c48b16052c2e292851895df12dc5774b098dee12dc0444b07846e1a3a582c6d90d1d2bbe13e808895d71e943c94ac98c32005a22dc48d04a201b2055c0ab14b21d8c5308ac908b62b461c6879a959302ac52c875f14be1d8c5308997148a116c4ab8aef071e1e8c3ca4479891a158a22dc45b015629643b18a610ebe297c5228997122a11e43c5877f06be0d74036877b091a2b241948562959302ac52c876314c211e4522879112ae265c5778277067a1cec3af8a5f08b61e2c3bf891506ba0d6c3748a5b15922b440ee447988b602ac52c876314c21d7c52f8a45132e255c575878d08f212cc2b083250efd2c0e246877a96030ca42af4aeb815629643b18a610ebe297c559c7a30f2d22ce113833888f30e441c7808888b70a8c0558a590ebe297c5228587132e24542c4806d06ba160c511876314c2255c4ca8aeb066a0cdc1118251044e08ac0a4814b0aae005c04483c1093a1df43ce879f14ba296c3cd86c314aa1cfc34988cd119e23443ee87d30faa22cc44e88c50ce6188c386847908b60f845594afd89d20fe41ea83d295d702ac52c8763071a2982570c6190e752b6e373879f0f252b5e44e8a9f91ca233a402c8c911591e0654f800286470e3419b40ab8f02298456b880514462b6c0558a350646295256ec2a3066d02ae3418685046a08dc4cb8957122a244c04484af08da12c428f801701561cea489c3910b9e1e6a402cafd14be2b6c56b822f132e2454402848b0b2a01b2402cafd14be2b5c56d86850cfa1e0c193873a8f032bf452f8adb15ae08d411b822f132e255c48a8add148a11c42378469002e0224036814b0556162457f4323932e255c56b823515b608bc48a8afd14be2c041af806d08c602240b8848b08ee08dc5708017013a0d6c4f08323064e0cfc341899512aa244c3c0879b0f3a167c0c68a5d15d61cfc46688cf0fba1f4c43c88310a160adc15a80c1017e073402c87e70f9220140734b0195fa297c56b8adb0cfa1e0c56b8adb15fa2c0452f4afd95b62b5c11a8237045e265c4ab89150eba2984522847108de11a400b808900da2bf40a582ab072205bc19b4b01845e265c48a848b00da16245224aff866e063c2af4afd95b62b5c11a8237132e255c48a875d14c229142388aef002e2bee0a5855e95f30dec19b478195ae2b6c341867d046a2be452f878106462b743ca8a6095f3265c4ab875d14c22914577879295ef1f5c4504af587c213a2579c50b09d62b96572887895b72b5c11a822f132e255c48a8adb15e629843ae8a5f148a05240a5814301122b1c555806d0d0e161c25c855c95e72b6c56b8235045e265c4ab8915148a05240a5814315de2b54563806d0aba2bc624c868695b72b6c2b28a4495b72b5c11a822f15b6291233cc6790f161df256dc99712ae24542b18aef14c21d7452f8adb0b1201b2577c5cb0b920222576c6150e752bae17682e495cf13a4572c7dd10dd2b0e00181cd15852b6e2c3856295af265c48a8ad715b61ce419d8ae515ce29843ae8a5f148a0d7c1ae856315d3161c0364ae795ca2b5c56d8739067a265c4ab8391071e022452285c90ac92b9656b8adb0e720cec19e899712ae2b745308391071e02242378a4495b7255c4cb8adb14c22b9456a868f15ae24545708a4508de02241c78adf06792b9656d8a6115ae255c48a8391067a0aa4155801715c229142e5856495c70d7c5554adb95ae265c4ab89150eba297c5228adb08e22b7419d8adf85520aac00b4add8eba297c1af8adc95b71a3455585890ac52b5e4cb8957122a2b5c0b08a450292052c5638ad915aa29843ae8add14be2aac56d4ad98d121a3c12e848d00d92b5e56c891512ae2b1c56f82a9002e29144cb8957122a05240a18acb08e22aac3478a5f0eba2b5a56fc91512ae2b1c4cb8335030e2b7c344868f091a2b8400b8a45028611bc036808904b609e40de4ae188e2291256fc187132e255c48a827d01121bc42598a6115b61d7452f8a4502862aaa56ec997122a1d7452f8a4506ba11a40364adb92ae2454346861b0c3a005c56cc14b14892b5e5308ad58de61bc404447f58fea2b3e02c8acd8f9a1fa2564c32b02c2265c48a814902962b345648a610ec61d7452c8aab14bd2b364ab8915159a005c5658ace959b265c4ab8ad1037a2b3452c86890d1a12cc13d808895a71b143184ad18c3a2b3e52c8acd8ebe0d5452f47c78f8e000a565c61b08e21a32564c14b02920cac0b08705132e255c48a825d00da1264246855d0b9202241aa86bb0de61a3c563c61b0c3a005a562c003158701643e38ac191b61f9a55fc79d0f252ac655887f2957b0a8c19a4abb8f3a1e5255cc509156f21e455ac7dd119a1cfa559c4c910c62ac646d8868955f229c3174aad871a0cd2555c6b30d6201b2554c46f154f17242ae4aa5853a0d3c19b4a938e722a4a551c40d154311ac1e94a9f80ea1f2c46e87f4953b1fd403a4a9b8faa239a54cc3cb07921a1a54bc30502612a5607a851a952707dc3264a9181a613fa547c14d000a01b2546c025014a057c0a6807700d9) (ReplayFast.packedGroup 6 0x10b660b89ab085a0c64187897b039625fa216c9a3037e10b43e988a9182e26ac666897b039625fc5f18c9e999f0e0c4d94ccd8132025410c822103c2198432d89a715a6267a656c2fd1959332e4cb8cc9898e1c32663c4c70e25305e60b842c998b026404a81f70431330e1dd83551305330617b83be997f0f7c3114cbd86ca25fa65acca9134532c63db877a885b10b44bd81cb196a32c265dc29b05a132e61ea8500996f1a443c14cb585ee25fa658c9a3196232a2659c56b132d32c6216897b039625fc0df8365195932be0588c0a995b0a6c1654cab853e0a8400b46998d320f8c3114c5b81360264348869318b532a63af89ae994f11d41e8873a994b194c3e64ca38f621dea650c29d193f1d9c4c14c9d8f3a1dea64dc77b135d32662978525130e0f844c54c858136026434886970e6e1ee44d74c838d26188a216c42d133e06fc04c809503ee0bfc10c47cb91ba1f2a560c09b012a197420b84508feb1fd403a4aaf80b22b0440e47cd8136026402f805d0dc22c7435f8730885b268c64289a70d261b1444e81bf0132025431187cd13561cfc46688d10fba1f5445388c50c621c3c0f081a70482086421682f912fd1f363e6898707c2262c2928537131e265c423c403098e1fa638688c111da2aba3e6c099012a1994641442d840621c4418893111ea026404a808b0e7e233446887dd0faa229c46286310c5e1c3438781e1078611ec216821905da32643e687cb0fd2211c001805907ca02dc15b815b09d532661318931103e07aa642c9a3190a1eb464bc763136518ce3618632992b1eb44d94c938132025c62b4c919316323e2c18992991702ec15b4c89817e13b2642c1bf0132025464289ab19160bb410c81e1191232363188ab5956a229a644cc891345322e4d181bf190a26ac04c80950e8a23343ee88a705fe08640f0863119131b0c36889b3190f0e0c3ca4c85813202543308c83860e0882640c57d13252c7604d80990f3e2c7263fc69318d931f62e289928fcf1f9c02c4c7b85da1d1263ccc6d130d31962cf8c6498ef0ddc1da4c7586fa0eea639c54712ee31c605f84ea98df197417a897a98db0f843114c6b87c231a660f862298cf0bcc3a14c658aba264a631cb550c451f264d985b513251f1e3e487c698c316c44c94c5f8806142262ec73f017e316662c88d698b71cdc4d34c5996b213aa62bc3830779315605f82b698a7305c4714c5188a2261a627c3e10c4631365a984e890c7236c4314c4b879212241fa4b7b8f7231245af86b516f531263bf877d0b2a2f2a623c1f7043d2d7e1b48b5e988b1b940fd864a98870bfc1714c41893201b42c886be987f12541f74c3d892a0fd261dc0350072147c4a74c3980ba017c04d86bf0e6d30de61986b70d6a2ba40368c3586d21dfa619c77b0efa0d9c5744c3185de00f40864c2f8aca157428f80a90b120532574c58915d130b637384d10e6930ae1c1879698530c5c0d18130984f0d941664c258a4e146a611c6550c95162e2c584f8974f05a424c8ba698430a5c1db4c1f95ae1cfa60ec1d303da087260dc4ed183321c460bc7d3182b233c39f4c1391de30465cc873e981f232442e4c0d83ae302e14d82ce981321743eb8c0791aa1cfa322c6450a3d30165a688ce8fb31f644514c0386121d52600c3150ea92ffe18a875297ef2d34277490992122fdc5c44bfd8fba2fee43c850897f30e0c1724bf790ea1f5c4508bda97eb1b6c5754bf391a621f25f8c8ed10f12fbe588889a97db01d41b9883f8ff222fc41f4beb897a183a5f4c4030c5d2f9e2c1878297cb0c2c5c64be3853a0d3c1654be186160a5c1da4bdf898e17b25eec7390d112f6e5e6891697b30ddc1dc4bd78bca10e25eac3c708451916322873a97a70d6c3c14bd182960cf2414c3650efd1f6e3ed88289047234c4114bcf96aa2c3a5e6c021003e189a5e5c6b5174d2f261c18b6e95372a6c4394bc78d9218ba5e2c4030c692f0e364863097170ddc5c54bc183ee192a191c2a306452efe37a8792977b105c3244bbb83ee2d6a5b1c79516c61e5a5dcc27901112ede3ea8892976b194c3a84bb387f218ba405c80b0fb2235c3a14bb1861e1d525d7c8e510612eb62d885189757216c5d4c8e511392e9e35b806c974b04345d1c8d7174322644054b9f8b761e5a5cec65f0ea12e6e1f684f897331f54468480f91b6203a5cbc66516952e562b3833f0efd2e4e14e833697231a6c3124b8f85460b941d38336971b0a5c1de4b8b85460b925c4c021003a13b25c3c29b05fa0b92412c7d710492e162e1846f0ac92e0e1aa8adc9703196c5bfc3190ea52df6370879496f7164c3bd4b79919e2dde47288e296eb1f043a84b738a4a1d525b8c30f0ea52dbe14d82f705c92db6595820896772cec4124b6b8b8e147a5b4cb1b05692d9e238856496cb15e42af48378fb620da5b1c5cf0dd202225b0c8cf0e852d7e1b3806c96bb1d1446788e510620ae25adc29b05f20b9a5acc7d910ed2d5e3da875496ab13b45a9c8a1119221d25a8c89910692d3e42d8b4d91ca21c25a5c3130ead2d2647688ea968f18bc5a2cb1111992d0e56b87449683234446988c4967f171428f4b3d90ba2cee46488d496730a9c1528016966f1ed459ac3030ea52cae5958824966723343a24b318f461dea597c3030ea92cb620b8b1e90bf1f6442f4b2b8fae)) (q (ReplayFast.packedGroup 6 0x176208cc05f00b604642ce85b50b35046603b807b15e6174c2aa898b131e34742cf81191a3e0a944d587390b3e159c49988f9054e005c57e87431a4b0bb46824afd919a233c3ee87d310f221c457e85089a3f262c18182a50f3a1d4c39c898f0ace24cc47c899b0fae347c375899f15ca261c220844707a60a9c00b4d1f8e7201e402e87950d1e0cb411c4d17898e142443c87dd111e179a08cc73b00ee01ec57985d30aae347468f81189a0b1e8c6494119933e1e8c4c5898f15e634742cf85670132025c4cd8ae5130e345c08c89ab0fae1d3c68241198ace167c4c5898f15e6267c4cd8ae5130e345c3d18d1d0132025c39e854d023233dc33483171a0b0ef41df879106fa1de4682411993361e8c04b80950c520464691c3010251348600880130c3d347e3d1873b15da2b244cd8629015e347c31b8c869a3f266c3d1898b131e017c02e87cd0d7a1df41b2897f1a3e153408cc1191925347e5e78753017e0c6c4bb4d1981da02ba572c40307c2142457284e89a2f026c04a8d15079e0f2c2284d158136025403d893300be23e421483f508a12b2649988f90c2e2b22579c5f11a32262c68a89ab15e6159c68b89770e7e026404b88cf0fa621c427580bf12fe0bdc1de83bf06ee0d944c18761135d347668c898b1a2a26ac579856700f601dc2ec8d1712ee315c3a188cf0fa621c468dc4eb017e2f244bf4c578132025c1768c569a2f025c04a8d169a3301ec03b805f00b617cc2ec87a30b39345e098812b05da02c462ccc590e852ede5db88d09a2b01ec03b805f00b62cbc2f985d90f3a1672689c1cb0579343e1fc809b012a100c4c3844f133634361ea8d0b8396189a63dc3f9089d2bce4c5859f0ace01ec03b805f00b6342c2ec859d15e626ac3ce8b2e95e7263c06f8097012a2bcc28580b110f234343ee897f119a02fc63d89769a17037c4c5898f0b3e159c04b80950be6342c4bf8d0f1356142c5798879016202fc3ee8977119a31ea687c98b0ace167c2f98d0b12fe037c4c78d0f12ee02fc5794d0f812e025402d88f901da0c2406d81329a17342c6868bb11355343606f898f0a1621e43ee886f119a34342744c7b98f604ca686c3d51a1a004c07689771a1e261c688c3e11335343e04d809500f624cc22b844f085231bc3a24d0d812e025403b893301fa0bec0994d0b81be263c0588af29a132fc44664d058ef601e402e8d050472341e0dc81bb0e75341603d805f0d161a242aa83d108e533de04d80990db61aac3994ca1934610b43eb8c910c4a226c3ee88a71a022f3c04d8099012a017c47c87a50f9a1cd44cf86c30c5e0fe420189870a76151c228898b12ee0fd405f83cb12fe328439d4c918d2633dc4d347d79346325c4d187d71951323e2da860e8faf10b44d187d70c4a1a4c4d3865f130e2c3c64747d791361f743eb865f0ca6261c67f899e991f262c64789928faf1d2402e805f0d7a1dec648856711421f5c43a874f0c52268c02e88f909d20f844c3866518e625fc65082cf03b2316e0d8873a979f10b44d1805f00ba2f3c29d85411316265c62d87490cbe269c35e86930c4a22843eb887509d6159c2b58c9a98b7340462d879d1969316e6808bcf0a76262c2a08997085a268c04d8099012a017c02e8c5b0c4a226c45087dd0fae229c43a84eb09da159c2b583d5135e11441fc877b0d7a1f3439a899f1a071b0c3174d01992e268a675c3f908a12f3e5e78986991f14fc4bb89870c5210b44d1807700be017402d88f90f4a323c35f85830a021dfc1f883c90796004c2b1873b06520532647c09b01321cdc39986610ca61b0c4bd899f007a100c31788a70fba216444d84350c4a0f5434b85010b0626ba5e7c9a3085a2f3c4c5805f00ba33ac35e8c97196a1e74647877a99d7268c64b8ceb085a268c3d287530ca6267c67f87dd113618943488697135e323c66d4cff88061e9443c88a70a1218bc67ec59f0d861e4a675c42d1346026c04c874d0e9e316c39a86250d86226c3ee88a70ec626cc3e68cea99f30c1c1734cf78d2e316c3d889ae8c5310b44d180b10c5225dc67c898b19ee151c4c38bcf87c22f3a67dcc1f161d33de4d589a3085a18a44bb8cf901621d7c4d7898b0e7e233c3e98871113a13ac312856719ed33e63af89af0a7e13cc4d5873f119e1f4c44e862519ef1a4434989a719b6325a67ac7b90e6533ce19f87828c5318a465a4cf186261d4a677c7a9136533ae5f4899e99cf026404a82ed188d329660f86248c5318a43d18ca499a71d1c56b8624994b03fc6698629194a017c02e805b11f21df43bf86bd09e6037406c801100260a8439d861f0f9a1b8432a87930be2154a652c05f00ba016c47c879d0efa1dfc35e84f301ba0364008801305421cec652861e8c5318a44c94ce583fa194266fc1fd0c9918a621680ff19a6337c6738ceb016201ec03b805f00b623e43bf856709e6262c06c8013014a11d42b285d919ca26ac64c862919db2d4c2774ceb932633a62be877e99cf33943da89aa99cb307c66f8ce3885a189266fc9a30d2e1a4c4d789a70f72337a670c4750ac9337e669869113461a5c3be89ae99bb1e7c3be4cdb8f3e1dea66ccc6d07c22d5266bc0110026335630f873a99a703fc65a89a300f6017c02d88f90ece260c4c9835b01ba035c2798013014a11d42b14cd18e061cd2666c6d10c5d) (q (ReplayFast.packedGroup 6 0x10746d54da3931e329c6808993023203e403b88f912662b1c6d14ca785be269c4c9811900ee01ec02f8db50f3e33dc6c787970f26267c361873f11aa2324456862f07f2147c1c682dd194e30ba6dac9af05be269c6b48db49b6f004c0548ce09b6b046416f89a70f5a1e4a6d9c6eb10bb0e0c3cd42df93260b7c2bc899710ba148c4c384c70b0626bc39f88d51192231c6ac838302321e6c36187d30e1936c6342833a9b531a1419e4d9d8d921b1c4cf86151345327e03b805b1b490b7e4c98d9d10ba046416f873f119e235447288c9113a22b46d48c9f1b5f36ac6d6c3cd0aca369c39d4c9f8232264c42e8d9d05be1cfc46788e5113a235446488ad1b5236b44d1873b0546327a6d6c07711f224cc6d14dab96721cea6d4c8f9126636a428f80f9158e305c4cd4da9933e0fe431786c90c8b35d44d942df9326046403d805f05be03d428f841d1672191439d85650c2a11d259cc8f912662ce2322c0f51b4e191418082e69b4f01dc02d82a31b4b0a9c0a642df932636742be885d0e7a046404c80970aa6105c28f80f915920b7c3bb873b05ba0b5c1da42df8232264c42e873d1b3a15f42a984170a3e03e4564870500ee23e449982df1b471cec6d0c51f01f20a8c1528c2f08e2005a16fc07900f61cec16f82dd0ca21e5c37f4d9d9316217402d805f135e16742948d9d130d367e37587929b3b1cfc46788e5113a36644cd4d9b85361cea6ccc69b18d9217608c885d0a3203e44d788f912661d7c3b089a313062b1c6834d978d861c326c9c3e109dd344618b83b490bb364c4d98119132615f44cb858313161cfc46a88c9115a217428b83f9178e267c20b8987098e34442194d9581520cda6c9c1191ae93646563873a9b1f1e7c37087929b1b14243178d8b900a21fa6c4c09b012a24cc03d845508ae0fa42144d878136026436186d10e661aac4d14d1f8136026403c807b1a7a347c39b4d8581be360e09589769b0334243a34d7f9192231a6bec403098e10ca56fcadf0471301639f8c0509d135ee150873a96a321dc5a882b69af3268c2168b8e9633026404b830f1631305e4d18693182e18923fbc7f700e92bce1798af312fd35de06f812899cf0bd4673897a9aeb1e8c61548979132225a3eec38d0fb935ae009814b19c1359622789869a0f0a8c39d4c9387aa188a3eecc9302321f746838d638db61e6a683cabd00f20174683823a9abf06e439d4b8f8d2618923eecc93023201e403b805d00b61e6c1518335066e2e3c0a780110fba1cea5c7c14b171e1cea5bccb790ee535562388acb06661592649c2a30eee046403d805f00b61eb43d78c930b31354634d862299271e6c39d8b8f0026052c2b2833d0d0611d25c7c07b00f224cc47c8ac9158e1bf23eec68104751f5606f850e8fa71a6c4cd41199aa204642f9c9ab0be31ea404c809707060c0c1de41199aca26bc6a88d5500ee24cc2f98119179203f40548383154a35ca08cc5f31ad6269c08c859f0ace025c04a80d3061a04cc2f8853d1abd17ce6b18d510ace359439f88cf0fa617cc46887d5112620c446687dd10f235544c7859f00f601dc4cb85d30bd2155c4d7897f0ec2260c5c7830112ee0c8c19f850b02020ada5c7c3830132025c02e805b077a2e3c1da45f38e7e23343ee88791aca35544c78d510b3e026404b807b00ee017402d82ed192617cc3c785d3076a155c5c7c36f171e037c2854d6b9aa21eb46b54d738ec2260a6b5cd651ad635426b8c38d0f2935be331897a9adb268c36d87329ad726bc1c187951ad31b6c6b3c75f134535966aa811900f601dc2c1858d0ba5358e08c8d618af2264a6afc9971a66261a470cb1111c1230647688c09abb1c043434d5b867e0ed26acc9af1aaf1d744d94d5598fa35464d98d511aa71d744d74d51823201ec03b85830b1a175a6a7c2a50e753536362862e9a971a443be4d0387f2340a6a4c6c30f29351e06682d09a8703d46124c6181a625da455c1cb0c49166e1ea844e8233017c02d81190b3616ec2e285968b37166c4c5859f00be016c4d98c610b2e155c45589a71a02350c355809b01321ee439986c3198623ac3ee889b119a1cfc4d5865f0cc21df44c3897b13360d941f08d0b12fd330e04c80970f120dc43b28cc29a8b14cc6004d438d56026c04c8d3d0d861cdc3bb87b11356304c6a0c7890eca0dc456e89829a7b026c04c87350eea1cc269bc6530e6922ae4d9811918c2265c02f805b0b2e15542b3859f131634dc4c388ab13561cfc46687dd114e23ac3b189a3136634f430a873b054634fe3b289829a7b1c144d9859f0136025403d807900be23e44cf87010d9218c469d87890c5e07841fa876506e20fe44c1844f0546144c17548ab93661c142cf809b012a01ec03c893300be23e42978d2f133e1c043648763134634ec1fa844f07f2145431788ab0faa23bc3c4876506e2260c151873b05ca0bac30e8307040134ee03c805d002a186c347873b054608e269bcd2911221f4c4388d369a731d8c4d14d379a2213a269ac6910c4534ce6948d31976e1cfa697c09b012a105c32c852f08a934b629787569a5702fc15c4d29898e179a630cc610231349e46988aa989b0f84626862a9a3f1aac3814d1d81ea0c040984b218c2a1a1a57ec0f502612bce04c80971641166e08c805f00b616742d8859a823301ec03b811915e6) (ReplayFast.packedGroup 6 0x17143cb879317ea30ec3748089030e062c2af85650a3e161c5824ca9872a02225dcc037177131ce3748c4d871e1e525fdc5cd15b52e76012802909fd2d4e2978b9c960b0f3423a4ae792a6022256fc52509f92b1e248873291df25ac04448eb8316147a469c5cf11a30e543cb489f82c2158a3f9c8db0fe5223e1e4847490ef293c29d8a0c90e318bc5f7862290ab00940b58bca9063009401485009023267c32289b307de04644d7875f13461d843758ad1130519166a983ef93360fbc08c832f1356264c2be899705be160c4c58505013602542b3873f180a204446683d507c215344768987089e21e41fc85090b461912408c99f05be264c2c1898b065e15f44cb89ab0136025c04a85670e7e301446788d1119a0f541f083dd11ca234c4768987113a21c4449887909d602c440885a3136620c4227812b07f221da408c0ff1262022c284850b0bce17a424f817302a6102c42a88cb10220662418c993065e26ac08c807900ba23e44998d8f134e305c30a86eb0f261dd456f43ef85be264c2c1898b0a0a0cbc2be899713560464498808b0ace0fbc2a680ff10621cfc46788d5119a239446488ed10e222b443c84eb0c5e2ca431a850d0a1209a404f85a501cf01d407387f9117e2022418c32f13562adc1fc89930b060cbc16f85050afa159c08c89ab132e0fbc2a4854d1316025c04a88311366168c39f850b119e037c472887109d602c46914831933626ac316809b012a34943a288cf11ca22744388831111e13a41ea84510cd20c5c682488f8f4633dc21686250d22337419f8365056a25fa3ecc4e916a6189a1f7c99b13160fbc3ec89b290ef037c28647d98c5a141404d809500ee016c499807b0e7e301446a88cd07aa0f8446488ed1aca261c4568879089e18d4286842903c2037c00983cd0aca369c0a68643871a0baa1f7c5a30e7e301446683d511da35945fd432f913e269c321899f07de0b7c4c98d9f0b0615f44cb811900f223e403d805f0ace0cbc4bf87d913661c042d186c91b1a35943b183f513462a643ba8bb08fb31e745d8432f9336262c04b809500ee016c47c805f0fb226cc3ce879719520cbc6b2862f115222b447288c910e221fc275850d016202fc6c2432f87ea312c00983cb0aca1cec197814c8fb3026c04a85a30d922b944c38d8d07f2359422a83d50cca13a44bd88770fb2343a1f7c5f107dd21f61f08433169e13a2439c69f0c490fbe2b3811905be190c6cf89930afa265c2c1898b113e2b9c4d3807911f201ec02f89b30e02168c62687770eea1d2456388ef11d62c1446988ed07aa2a641f7887310fa223c27785470a1617a40808976958f190c4cf889f134e1b244c98d9f0afa265c16f85a311f224cc6a087650ab2260c343814b158d3136321899f113e269c4d986c91326367c2be899705be168c2b3858313162c64661897f11de23ac46988ed10e6223c6398c4d130d2b9e03c807b13461bf455f8c96913f367c16f87b113362b9c67b8ca1113d2b9e4c98d9f0b06262c4cd87b105be15f44cb8643133e159c4d98d1f0b46197c5728986913f268c4c98d9f0b06262c4cd82df0c86267c2b3889f0cbe261c1f08ae719fd36b63df87369b43078431a4d9f994e26ba6b2c09b012a0fe42018d649aab0a6c1664d3d8be226ca654c6c30d921e4c4d94c5185460baa582c09b012a23bc47588d311da21f444785091a520fe4628464393262c1465486430c2a046439d8b3908e2159464f8d550eea2cd2655c8f9126632aa582c6430c2a264c08c873b1672185402e805f08e2159464f83331aaa2c143604ced91a621ca65ac3330e7532a63298ca9135e017402f86c10c8618544c9807911f224cc56f86eb1aad32a632c89871336194c32182df132604642b3857d0b06265c4c583e109d221c44728891189a1e746cf4c4d934e26cc2d18d288c87264c2b389a30c86194c32c899b134e261c3498ca90b06313c4c548a196a6188a321c9a30c8632a444fc8a10ea1190e3218cb48faf234c44f464385be190c3eb8c2f8f9a34023ebc9a30fae22863ce8c968faf159c16f89930b06262c321899b0ea6269c4d1842d179e1a4c17e897f017e25dc2a38c4d130d190e3eb899a85bf264c69e85831316263c16f89ab1b5a14cc4bb88a10e7624cc08c864300ee0a6c4bf80bf11f236842b3899b085a326467686269143263c08c82df1356264c321851f1b5a14cc4bb8d3d0b06262c03b805b11f201ec02f85670e7236d46db8c2f01b20f444504db58232263c321851f1b5f23e449980f9158d30be28f87390a6625dc4c5807700b623e403d805f1b6e11d406c88a1985e266c64c842d0c4e2284464887509de02fc4bf82fd06b60b32321c98f05be26ac6d6852f130e264c69e857d132e24cc03d83f91b5e0f3c21186430c2a269c4d1899b098e326434984331756188a6d7c993023236ba6d6c2df13562cbc16f89ab0f6a34f26d3cda716720f342b24d878f521d5269ec9af05be26ac653c5f11aad0b7e4c782df135e329c6ab4adf8e761a1c344847103722b7a16fc98f05be269c08c8d870a3e14646d68643883a2ce439d86390c8634f26d6cca713260b7c4d38119126601ec6da8d1f0882108c1e78dac9b6b0b7c6d1c7b9134d361e4c78ca705be269c07c80f512ee368c1fc8db50f72267c4d98d8715e62d1c3a14db59592)))) (q (q (ReplayFast.packedGroup 6 0x5a46ec90d11b9236e48588da919724ac46548c9922a232245fc927117d22664978898911b24844464881920e2202433c90110cd215e47d885690972474425484592322112421c8fd108521064828840903b244440e48ed86ee2e0a044c8f90111206e47c881a8067008c01948df804e375a025c0230095011e01180468093008c024401b811a006a01fc08d007d010e0468042803700ac00d403f805600fa021c02b008502264798088801f003c044400d801a0222005c00b0111005e4b3801691bb253c00b48db9296005a465c96f002d23264ab8016917f25ac00b489992e6005a446c963002d22064a3801690cf24fc00b4857926e005a425c95f002d21164ad8016908724ec00b48419286005a40ec953002d206e499801680ff01fc00b407d80fa005a01cc039002d00de01b8016806700cc00b40818102005a01ac035002d016642080588007210400147e590821f9203ac88d00e91fb645f87ec8fa322fc3e84819917e215a40ac8bf10951f3e46587ce901b232c40d47e391961f8a400c8dd10311ff646e88008ff7236c40e41a991da06a2050c84301411fe6421880c878b22641e247f191322202242c8c909091da646f8768890b219c24243c5908a0f120d4c815035102863fe80a080eb1fec03a47ed8ff201d202cc7f100b11fae3f580588fa31fb402c40038fa2000a3e7c7cf00052c1e30e8b0686eb1b241ba4ba7812e2e9a254c0390951335e0568cd6986f1ee461b4c39813230e26d3c6c517d1311618e8dda97f70a946d34b0986022fea264c6191889066601c8b088187023c0cc401d803a030a141c0910505073e00f81ce81d300b407441eb805e07aa204c0310811102e018840a87cb00841f240418126132200dc01b008100fe00d803e8997024c26540438036010a6ebc24d1bad38763da8dde9c370c3c5f14b198f6a2c625b1c09b16c52f5601c8bd499ef1e7c67b4c3f805230fa61ec029187910a601c8428884300e4210442580721092213c039084d108e01c842287e700a41f9404b8066012a271c09b09c5137604d84dc89c3026c27044df8136137a06bc02501ad036601280d881b7009406d429981320a62023c033008d01260198048834b025c0d24aef80722bba07ec03501f9037601280dc83bf009c0ef4201806e08021fac02907e90fc601483f087ef00a41fb41dd804e07720ecc02703b1076e01381da9b8b025c6e24dd9804a3762447c489111d312e0148c4a9c330a8c6da4e17808a04c270ac46f0ab9384e237868c9c2313342274e0f86aa33a2706c41f0ca1382e355877c9c1312e425587349c0f1cbc25687369c0b11bc30a86ed0d0d21e61bb88789c0711bc25d4e018b5236ea6ffc5290a2d37f6022813291cb19f42b148b591ca22d26fdc189066d37e626c860e974f1df45d3877e9bef1ab4357806c9beb1a443874df395561df26f8c22f06691fce3f980749bdf12f42f64ded81760d2415b47ef80b222343f74deb982223126f4c1530bdd181e30387369bcf060c1de4de58a561d523e5c7cb00052136446884c959b0a0c02c8acd10592f765ee83349bc701641f287eb1093232c4244de1867e02c415b4ddf86aa1df26eec6650ea5376e33285470eb1374e3328dd29bb302940af80da9baf06b40ee4dd5808a04a26e9c5470ead374612683349b9f1bac3cd483f9b7e1cfa1bac6cb0d9a01d441f83749b9b199429787589563132c55880749b9308dc19a4d95853a0cd2463c2ab1b2922b62cf8516913b1b2439f88cf11aa2394464889d118e22b4312870f0c6206fc6e44dcb8b8a1e6a6e4c2811b8f078410c4dc582fa05740d24db987aa364625e844e9a5b1c3c0df82810431238e330875290f30bfc43c8a2d1b721d4c4c5894b05fe2e2c15182e303e621e451688e31462084c1db835515ab1d7451748c18e1a229e46088a6943f199469648e38f52238a504c6650ead21e643c8a1f0e7e235446488ad05fe0a8c17181e103ee289c5c580fb1296262c0f98089141228c456a8630991b11b41e94ad592960bfc15182e3171603e448581f7144e1b446c84a098b9a3232471c7950f2e12e40c6808890f321e451882ff05460b8c0fb8a2703e607845c5873f119e235447288c911c622b45048185031a0c8c5c1879b0f2e0cfc51787ad15aa28ac34d8a249413252c4c58089141232363cd86c30c6128262e48a2090f30bfc15182e303ee289c0f0873f11aa23244568879178a282243cc2a305fe2e2c1718c8d0d8607dc51386c914560a5c06f86631b8621e45114dc38f86136c39a4879919a23b443c8dc18b46142a646c2ff05460b8c0fb8c8d144d36fe46688ed10f2142a646c2a305c607846464dbd867a0cd40b08ad88d770d3c1da46b98d7201ac35d4ad59296262c3b987610ebe159c51089f31452157c0a48ad49b770a0c03a87f31055214646d88509b731ed43d48db7945e1d745184db583ee0b8a6c8cd911451369e0fe82ea9b1f01a403386bc9b0b160c3bf8d418abe157412e8161160601b2691c4030e7e34242874cdf8c32337a254c421095212dc3984d1f8b2a164c0364d0f8b1e16440364cff874e0e6c1714cdd898e1b1434a870c99871d04654cb450c6930ee16782cb02d603625fdc38101e20b925b1c49309b92c16582895317f617c43d28b63072617c45fd8ca8960b2fec2f887a50a0a) (ReplayFast.packedGroup 6 0x2e3a7abc7c1165d3d563e08541165d3d2e73985911e953d4e6bf870c9e6b024c79a42df812e026c16f860e9ea33b3c0e589989e9f068c18083b89e8f3d1c04b809b0232184a7a6c58d09f914b60d1852c9e9739cc6f983671a1d3d262be8d409e8f025c04d86109e8b16343bf4f43806200b42864f41808221b602c886c8a5b14b468e4f09854a3c22798c1e50c613b9e1e48eb989120fc274cc1e31dc13a1e2af8cb99e0e14020f1c31f1c4a1d946188a8b0f6a078a409cf310865078e3b28a8b13ae26c44b8892d14c230c454482f1197228c474388cf11aa233446b8ee71d722ea45d78825112e29b40e58ead05720c8405f80b9161e189431387b909020f742738a850fd61f443f187cf1026006c0d4820d03c61c2c74c8f3f8bce05d42f74f3d898a120438643fb87f6142265cc76513ae2a241788741119e2ebc5d48a8b14da072c15c80b11972294a755c52309f132e62c18cb91d553cee2c184fc9e7312242b14c5585de315279bc6a10e193cd604887109e671efc5264e578126395a798cbf110b13cbe1fc85089e5b143c43f8c0f1d013cae26386c90e193ca62a3865906121d5a793c4c70e213c961fc83d2996f32dc3874f239c6e158a790c3c7087a0fc278fcf070abd3c46788855c9e3b15b478dc0c109d539ae153873a818717a42f38173018613147354f19898e34a40aa85ec9e2f0a9478ac61d0e753aae1788ead1d560cfc65b4f13807a10d2788c1890ac53c3e06187ed10253c360ff86509e1700ac017820903962562784c1f905c53c1e0af80a501ad3a06018802b1d022512782ce9d13193c0e7528a9c9e030fe4645c43713090d0e1a18c8a9d730bc43a18a9f1d713b9e1788ee69d33395c74c4eff8d4e24ca77ec97f0016003c00688669df715ac51045738ae61f444424ef996360ada77bc00d10853bd600688be9de3149c7784ef3813e142a778c0f505ca309417482a5054e13e41e380369ddf252474189349ddb1d044d44eeb81ea04ba774c4391309071e15a81c703822b12773cb1b1d4530c6618831f1c493b9605c84ea8eb3197c3ac4ee38d4a2b12770c76513dd3aa62c1877b1d521dfa76fc6150ca13b764f486c913c93b6e1fc8432816f1fcc54e8ea518b213a41f183dd0fce02dc3e54e7587c210d21ecc7f3153a3a9462c80bd016a1f9c1ec87ca986339d45ebc765151520d67528c70906720d45d08b591066303c05f803d07c22bd45eb8c309db306cc11c4e759cea1d943b38a7f136624bc73c4ed78ace0f546024ed39da607f428f85c31d693b5629884170a353b4e0fe841f1d693b461f084ec9d9f0234048820c9d9b14c474d4ecb84ca09a41034ec78e86233c5a68ec69d931fcc54e87e71d4a0f8c2774ec78fe61fdc54e87e71d4a0f643e780b918b10f661ec84e89d8b22446944e7791f639dc4834ec38a5e39fa75fc77d0ef63afc1b38567106a2ba45ac8005000e002448683030eaa14cc29788fb110202fc6c94ec18b1230d275fc77d0ef60cfc1b3832f056e2ba405f8ebd921a3a8447d4ebb8c3a08b43444eb98686030415b4eb783060eea75ac00f001600da759c03d08713ac634e84c50e193abe3b18a649d5b072c5b44eab839618aa754cd4106d22d7c58184970ac63aa42804d418efe35043bd4e799ce6161c2c48e789b0b12c4447489f8b061dfc3bd825d1062361444f816b00da2c0c2b18ea9814a38da44fc25d0b0620c427e85010a76125c1f8806d0792227a753c6d90c913a962b68569159d3a8e17881c69d4314cc60148bb8d52016445d4e9f933a25743fa4e9d8a4e3a6e07a85189d33030c2f74e9783ce07943c04e958e7e293a1a0c0f505c9071e1a081c705693a4e53c84c714293a465fe88cc9d1f05bc2cb4e8d86361d6a745c4b708413a2639c82e49d0f0bc43a04e8581be0b92741c53f18053a0626384369cff19643a84e7d8126023c2f64e7b9ce616542c98e7995562d7c3be4ae793262b9a73bc547180539d63b28a529ce71dec3bf8369155539c615282009cdf1a443bd4e6d818639ae3e888129cd315a41f184e89ccf294c732c76513ed398e5298a450b4628ca730c2290d15397e27f83c70a3539762e685cf001d396e25584b508a9396611b8dbc9caf131426087f49cab03541b182cc9ca7060c0d24e5184ee09ec0de4e4f83f61942726c2371bee1a22725cdf70d0d392604384b11c8f1a3c49b82389c8b1d84721c75f13fd390625a84b107a538fe01c80350a3538f625a84289c771d7c5254e3994fe1a5c5364e378312053271ac629133538ce34b86229c63188c42246958d2a29e434b8a669c5f12e43808e2d81061762715c027004a0b3a2eac61d053e1cea2e8c5d5010a1742714c08100fa1762713c71d0e421a1a712c7611c471d745034e218c361cea70fc18d01f937961f4844e9bb7185c3244dd7859a0b4c14f81d88097025402546958d2a1a6c5324ca389fa13e406a888f170705342b149738d36291a4b7c4ff02da13e24a5c1190b02252a4b5c0f905c9259e3b089f6928f0044150894692c7192c32884410cdd257e01a803705d1256e034814c92af00e401b865092a71a1c49b86c0929f072c589494b8aaa161449b806c928f03344a1c2cf059a09640ec493f8a7619643ab493b88e20f4a49bc68704a21a3a499c1c90c4924ae3d38de491e70cbc6514017924a)) (q (ReplayFast.packedGroup 6 0x167c7f94fff8f761fa27fecf590fd133a63dd8ce89ff7056c7fcc15709d53fde00480650962155423947e98012001c00287e89feb0a2c13f4ff38c1e0a0425e87129fe316d43cb4fef8dee02227f4c7bb0efd3eb67d6855e9fa707cc1bf82e895b7002400380050052009456d850087fb2b3c0bc8a9c85ab0014003800907fa232c3dc82d487fb0ff47e54fbb846a1a227dbc009000e00142b3856b1062236a1fec7ad05ab0ff40048007000a3eec49782d50dd21b9c04483871f6e1e5a16ac2d50f293eee0048007000a1d8c3ae8765111a232c42086ab1bbd3b8e15c862109dd379e0cb85ee95b715e440e43fd8012001c00283fd0fd3232c3b087e887fb001c004800507fa236c478c029004a3eea1fecfe9125e0ff41c187950f2e1ba4373871b1bce02221fecfe9125e13941fe806100ca1dec56d83831aea1e547e986e90b2e172c04443fd9fde24647f4892f000e0014004829b10ce041445f806300c2232c1fe82f111fa0a5c151838306de0eda1fec009000e001408288bf11ee23c40118019004e1d1446788d517522ebc40282b5056e072c0e281cd0172030447e82971d7a198c32b8219120e212c0f083e10c6a188c1fe8ee29fdf3fa44978007000a002414d8867067e1df4465834510820df463987950f2e0ee4373818301113fb61788fe49fd71d744654fe98012001c002878718621fa275ec023004e3af27f3c009000e0014082873f117d3f960e58cd29fbf063c0c4833895b701840328adb1faa17242cb4fd58b7e2b6a7e9c7950f2e1ba437385c101113f0e5f8859f0a153eee7d385009d7b0a5c1104c638a1624325cac6e90dce0222448c009000e00147db4105820a3f0a419c7c117610416002800700123eec46587b502090cb60e588330571041619681050ea2002400280070a66215c3a98fa51216246429782ed017e3eec465890707c22e547e9830711f9041648c8fd5120e001400380091f76232c1968fa5121614141f08ebd017e3f7c17682ef0eaa23f42958661122a005c08285670ef61a446314105898e13bc43a8b4d181e224421c81050bdd3f8e2cf8fe19aea24ba7efcfd5120e0cb47d2890b0a0a3af405f83e1000a001c0048fbb119623e40308065172a2c3c0e588fd06321d5429586230d221dec75f85969fbb002400380050cc23f6e6858842972b228c4528b59106e0adc5ca84ee9fb314cc7ebc31d0ea93f56196852f165d3bae01280231dd53f4e4838fc187c2342a66cc60f0e92182a196c005000e00247e0832d0012001c00287b31fa620c43bd890b0d220c0c3aa85450a82215c483829b10ce02fc66c89189fa73d64196c32d1fa33f344974ec59d8a24627e7c7b50ea53f361518fc58eca24127e1c29b12013b160048007000a2b941f0891d09d2194c5a68ec5002d0cb6151832c9f4f160c40e4a8f8c7e0ba2196c005000e002419688cb151e3e9c7dbc5cb10393e9e0048005000e0cb44658a8f0f3a3e9c3ca84b9120a0224379876712413e9e002800700120cb44658a8f031e3e9c1c980889f4f00240038005157f172440e4a8f854600240038005103a2afc3ce879704fa23e4031806100ca0e540448a8f0966159244ac37d0b331ea43cb432d921a24547d3856700c201943b585990b3a2e7429d832d1f6d1fa61518840865b241c48c876b0e72018c004800700ca00143a487e90ca6005c360869b098e3f0c69488951afe1d7c386888d0eba1d843618689125e210419687949f870024032859f0b4624bc3c987970dd61bd437b8fc28fd324644838009000e001442584031f8a198400b869b098e1d744978d170b3e1e4c36187e89f8b19ac7e28fcb8eba24ba7e2cfc50b92172c0448fc98dd23f1e1c987949f8b00240328aeb17ea1e5c37486e71f8711d404481870ac93e9e0048007000a3e9c7e0cfbb11953efe1c18fbd8b3e1e5a7ddc2a31f613ee634d80169f6f0c0c15189050ea61ea47d74fb59dca07340e280c11f670f8c1ee8ac49f631d844824fa7854624147d38faf8eca24ba7d6c4b10ac53eae0128023033603c40944fa790621e743bd8d7506060e0c59a8b2f0f2a1c5425c8fa71f5203c408b808904e20ef27d4c02500460ba4094827b033602227d3c30300c601840028e1f1ca6152c17483bd0cca09ec14c4fa58a4a2e727d1c1cd0c493e8606982cc9f3f14346c586348f031014203878086db0dac1b6806c9f3b0d741af8d1f00da125c3bd4f9b913e160c3bf877b06ba0d7c24b806c9f33050c2b14b51817e2d442764f97878e10a27cac337049e0cf27c9c70d16821d027c8c17d0c153e3e7b286229f1b1cec05382a900713e2e5d488c29f131d847c3c0ab13f13e164cb800d00162322561c1c515853a9e30a8ea69f070bf41714f818a4a145a7bfc30d17c53df62e686f50f352e7e3d78b9e9ef7185c30c888c9ef307dc183821c9eef02cc15b4b0d9caa2c32723c7391c8d3dd61f68eaa9ee7003400780349ee3068c0994f6f85e23ab27b6c6d90c953dae01280290a052f5628d84b517a93da61f08a6a9ecf14dc5974f6587aa13e2488c57d13262442774c093011a3ba2488c9111a1d3d8e0588ef89ec30a543994f498b623d2254fc0bf18ce2a7c15b4d819b02142a261c0b90f9d121626184849ebf1f047414f5d8d361c4a748ce910e813d6e2bc84fc9eb315f44884b8f8396) (q (ReplayFast.packedGroup 6 0x159c20185ef1b2222027dec02500460a5c1d98fbd026540161768009000e001447388db1ee222fc715886705e223f408290371b6936860048007000a239c46d8f71117e0bb4715886705e623ec17888fd0046009c39f88d511ae201444b90050a7a149c7de8907121a0a5c2018da1043140160028009000e239c46d8f71117e0bb4715886705e223f417988fb1f6e2454012802302663bac7b58191121a159c2f4859f0b4630ac4974fbd8c5a008c013853d0a4e241c333890d0806368410e4fb78a7240127b8c2ed0012001c0028e2b10ce24ac42b82ef11fa3f4423e884b002e2e647b38e7797323e944868007000a00245ce853b120e23c420189150eba3edc4978fbf1a2d2e660048007000a1ed43d48fcb119524ae29f8b9c91cf39dc4738bf317321cfc493892b206e0bb40048007000a40f4819892f11fa40e47e8866510964074483492b800e001400482ed1cee239c5cc873f124e38ac4338d27020a215c17788fd1fa211f4495884b002e41144974e7785da04140048007000a3dc44938e2b10ce39dc4548fbd125e410c42b82ef11fa3f4423e884b002e41165e181e105c61d941bb8840a0873ef44978e7710f63dc4493903f207941062998eeaa07f0ddc7e2503d85da041417280df01ea24346e08fe71229407608282e505c6037c07a81e1121a100c7cf4fbd9cee21ec1768f71124e04141c187a905ca037c49580f51f7a2432495c2ed020a0e0c17182e50f52001c00280091c56219c030885705de23f481c8213077a05fc07e892b034939de003800500120bb47b889271c56219c0828e77125e0e0c3d482e5203a215c17788fd207a06343cb501d85da04141c182e30f523eac81e87951fdf001c7f7901ca07b0bb4082838305c61ea40f987970f2a40ee25c80889d8b15ac2744e779cee001c00280091ee2249c1bb89051d8a3f863b088ca9d8b1e1c003800500120bb471588670f6a1d4c7f0884305de23ec7f381e29cef001c002800905da3dc44938e2b10ce0414172903b10860bbc47d8fe701ea2454486876510821d7446587b506aa3b1473b503b9ee2249c1768009000e00147f0875d1f9e232a81cc2ed206b1ea43a9503385da041417280df000e00140048e2b10ce0bbc47d8fe701ea24544868dc1125e1ea47decfbd0a1538ae0828e2aa033008c013821d03c200240038005002e2f0c80c4fe1923200240028007169a2ea417681050cca241c1f08b0f1c56219c15884ec9fa3008c0138f798cb63de27b8c73f1ee2245481988fb119a2fc41769035206e3eac0828009000e00147f088cb0ebe1d843ae888d103a2104497833520563f427f0d03901ea318c486859f0b463f8281cc10505c940d681988fb05da002400380050a9e232c448c355120a04143b2892f1aea0e0c172859f18c5153e2a7833f1232018c030876b0ad60dbc3b983770eba1a6c49789250f5a22422a7c009000e0014418854ea0670bb408280250012001c002802720653dc64668bf105da04140128009000e00140139035123a40dc6da884305e23dc281bc3831f530ddc7d44901859e240281ac73d09ca0bb408280250012001c00280270a5a215c819c2f31ee3240441882c90a9f232c1a78fb08a5b008c2968f710a86153a818c5431ee140be2ae902d89721a1a815c6f10b921e6a814c79b0e3a1e5a813c301204b03d45c5502385d60c0407e502184f2080280fc795203b09ec100501b8f5a321a6bbc33f0569153e4838025004624342a785490806068c6bb850ca0330e0c4975017903e07aa557caaf03d52e561ad82d091231e543cb8891172940561c78334a02702e405048f191e2232a808c52709fd403e11a833ca01b14542274fef8dea3fba805c235071e0cf22d5c7ab0f250ffe2d583ff0a1122163e888850aed402632d8756a00f041c0c8860c9cdf39bc311432d817e0cb27f3c5451fcd1d663df875888fb198475e43df87be11f42195005862e3dc2801c7431a1334242864fb79f6e2452800c029004a23de2c18500803302fc47b801918ba13b40ad847f1fff0d347fbc7d1107130863dc8c209d8b1dfc2b387530b463b127f3c31b1ee12d460048007000a15142a08857120e0f845a84f71804a008c7b84fd1846a022255fcabf01110d2e3e8883906953dbe2e5855c95b70d5419a4831820a009401387e986ca0b4216ec34f06690b561768218820b20c42b382dd122a3f9c46b88970012001c0028105117e0a6c43387e905aa018c7e887a31aea0e0c7ff859f0bd2064456d88431f9a0eec19f8f6f12313f36138829895b70b7448a8fe711ae225c4188567000a002400387e91fa235d42cf85e903223fdc1c187a315b623546bf82a305aa005c39c806305fe0ee41de877905020a2c387823912321a4c346888c9f533ebc4824adb8d863ffc7e84831906223ec7f388cd17e21fa47e6892f15b6318c7ff83011aea0e0c25c8fa89fff1fa47fec7a3190d318e06f80f518c52b6e7e6892f0fd2167c6ba48319062242c7f388cf175e00240038005020a22fc14d8867054624143f482f3017e0adc19f877f0f463eba16ec009000e001408288bf0536219c3f48adb12163ff47ff877f067e0b7442b8ff385e62a7a16ec0050012001c3f48ffd1ffe1dec3488fe7119a2fc446a8d7f05aa005c0128023060214b40d1890d0252037c16e850b077a) (ReplayFast.packedGroup 6 0x40d432c901e80c709ec3ca4061820a0094497838305ca009c0028061124e1ea46228dcd1ee101860048005000e0414012892f070636d4425802700c2005c17182e51b222354466880517e23eda030c6631d7900963ae8009000e001446584a9125e3f140048007000a01847e788bf11ce12a44978743119a2fc423e88d717422354402810500c60ddc5c588ed06aa0cd4171818504e607840128dc507720ed43dc8299002e07dc5e1884a80c312a44978007000a00240138061124e19943da87550a5e151c3b28b5110822e645c54061895224bc01388e70e8e23345f8847d01122454217903f00c206942548009000a001c42b883110ce041417282e301fa084c482854f11b6148c5ce4213820a018c1aa833507720ed413987b904260a622a7ce99153e084c6ad442f895224bc082838105ca037c07d842e895304141c18d750952063417240898f76239c3a388cd17e211f446b8ba11232001c00280091062219c08280250702067417183b9077a0cfc1098ead108500960028027004a14a407e8b8b1f8900963dd8009000a001c42b883110ce009c4738105004a153c04482e501be3d3448580bf1eb2401a044c7bb06fe02242678f590c11153e81f81050052008c00282e505c603f428a85b9089e02242fe852d84da0ef223ec0271f5612a4818847c895304141c18d750f460b8c3ca827b207511f648a8105125e3ea417280df01ea10be6e0890c8593400446d402791ce246401280230012001c002890708fa22fc3a388cf119a2d345f884a912160f84478890d09d2009c48a8549059215ac47d88cb025e037c6318dc11fc5009e254890b0012001c002847d117e239c2178747119a2fc4013852d123a153c465881d112233a22a7c007000a002448388bf1c56153c7d883771c323d3c3e1866e8a9f1dac48c88e70e8e233c1f08007000a00244338ba900c601841b783771c323f6a013c4a91216246448383e10012001c002847d117e239c3a388cf169a13b40828025004e215c05f8900859324641f088e70e8e233c5a68009000e001416488cb1062322443342c996ee2d3448c8105004a00240038005004e15ac2a78d93059202fc43348f1920e12a44858009000e001423e88bf020a40dc17280f510ae04140128027120224641f088e70e8e233c5a68c88895310bc0048007000a11f425488f106ee241440e90011fc123c65ce8009000a001c08282e50a2623e47e588f091f3041449582e28953041447c80df095123e647c8fab0012001c002847d121a10bc08288fd125e0e0c171881d070600240038005117e241c495859f0b92348c04481ff123923f60028007001220748008fea91f30024003800508fa22fc473842f0e8e233c5d78b5111f203f470f82e1030a05fc47e88ed11963f2c495c7970f361eb431f866691fb001c00280091c56219c473891900c601844828765125e35d4465836f129e0ed410988fc91f30414254cb8b05ca24141c18fae88fb10bc48388e7020a002400380051c56219c25488f911b63e944958b9d0e9211f45a88b9917160b94482838303c52e660318007000a03f4170808302fe08041de865305312d46082800505c60b9c490c38101f911f60048007000a3f4423e884b1cee005a47cc9151232001c00280091c56219c1f088f91086072c49088a3114a2d6441b84e90ace15ac46587b51aee1dfa490cfc1123123e648c83e109ca24540038005001238ac43388f900c201947e8847d1096005c5cc84c71242366431188cb0d221dec2b385971d7e100c43e492192320f840038005001238ac43388a316b2217c219840311ba41046448856895324640038005001238ac43389071fce1f0442b8f6712160f8405f8b55001200140038e2b10ce1f047b3890b12320f847ee80171b32188c46586910eaa1df419f8b50885f10bc4938b990ea510be48388e7020a008c0048007000a009c3a388d5100a10bc47e821d03e607dc75e81e11096005c5e18cc3203224bc201863105ca237436180fb011217343cd442f820a00940138901120e401447389190e8e235441288cf1752072c68586251232072c1568907020a002400380050d2212a4490869711961ee4217891d1d4e0b9417181e103fe081c1408e07077a05fc0444ea786ee0e0c6188904885f041421781e105c60e0c3b1892e8953001400480071232241c1f088db04060414254884b1d4e0b8c0f0842f998610bc1044ea786ee0dfc1c08383120a022474c86dd0f863ef2254c90700121b6430a8ea70c9607841038209050200f425488fb0a4e3baa685cd0b1231401648c8009000e001400b900511b6407434d88f0a03b002400380051232239c3a388cf175238ac4558866a00b239c48c8747119e2ea463689190012001c002869b119620c47e088669f7b134c3964fb7800a07840f9863117861b0c497879b0b3e063463180890b9a387a7b8ce1f0f2d39be2b38e6e9ed714dc3d387549b431e7c3cb4d918e8e239e0048007000a239c46d8f71117e0bb4715886705e623ec17888fd0046009c802884b0e7e368446a88051f7a08640f086351b2214f42938907080624326c8c009000e001447388db1ee222fc802884b0e7e235440282ed1c56219c17888fd0046009c17988fb1b423ef410c81e10c6a0fe446b88971f6e2454014802502663bac7b58191121a))))) (q (q (q (ReplayFast.packedGroup 6 0x233c5d4807900ee01ec311869115ce354c02e805f0f06157c546835b1e0d359603c807700f614246b28c4b1ea715745734f4f92fe3d2e06984fc9e9311547cb84569e270f546b24ef18f76354a661c741198623542018805130e2f0c33189a68d77026404b86ba9dd70ddc775815f15493bae17b82cc9da70da454f4ecb8cc22dfa6cac35b1b293ae654c8eb89d7f0b9c81082e49d7b004c06c4eb5846e1a32756c35706b201b2754c235066a09f43444ea78b8e051c2af4e978a4a13e273fc49902de01b25e5ce7b0b222f2c5a8835d0ef939ee3bf877b06be2d4273cc4db0a6a182273bc1f50c9532fe3528cbe9ce71e8c72cc6f71f8d393626d87c30c25392e3a08ad7190538fe4bb800d001e002c42b4901898a15a44804e2b82d6035a61fc447187d332e0f0899b0cb6267c33289870cc2269c3a78ccb0e92321a714c67b1c33158c5734ccb8d221b0c31888a91a4e2ea4462862307c2262c7b58cca8437026404a821b0e9e08622fdc7a10bf502260e680889bef0f0c2844005800a3e6a6f9c0051f392c360028b0c86db00141b64def800a3dca6f0c0051be536f60028e7a9b2f00147a44d91800a3e326a0c0051a8135de0028ef09a3f001473c4c33800a30ca687c0051d69342e0028ed2992700147544c8f800a39ca631c0051c9931260028e5880ff001403f4c41800a38a261dc0051c95252e002894a80fb001403e4035800a00d24afc00512bd02060028080806f001401b4c37800a38fa01cc0050071255e0028956974f00145d34c25800a347a5e5c0051a1d2e760028dbc96f700146fb4b5f800a30ea5aec00518912d560028c4096a300145e54ae9800a2dea571c00516bd2b660028c36958b0014574445b800a116a036c00500d92aae0028ad8953f0014555492b800a2b8a492c5c515cd1c9657385fb8136025c64745f782de058c19c43af9f6a13aa15fc005007200cc40d89250d223e9c4228b5d12560afc29d88bf075e005c39f88cf1752324c280845110aa1c943bf43af800a211401c892b16ba0afc29d88bf124a1a440198a9f0e7e233c5d48c9308a2124c2fd42bf9f4e0afc3bf8b55000a3e9c15f877f124a356c28080371256211434880330e7e233c5d48625037e17dc06a88671156210c10d83af043917de002803700721ce4495864d10962d747d382bf0efe211439f88d51afe2204492869110362f2c5558017111a2b1436285f716a21c3215fc0051f4e24946ad8501110200dc01c8739125619344258b5d006a206c685816b057e005c55580d7111a309429f88dd117e24be55a8da692572d747d38925125e14ec29f87491ab624ac3bf492f800a2d747d3892510362e743bf8c63088e140442a816b155624ba631cfa7173a1dfc5ae89250d22206c6858c63119214e46ad892b8a0205ac4954d5b892e0fc2685c6b510aa0fc42804c63800a220445f8739006e00e400b8667098e194439f86c31ea623525cec005117e2d7442289250d221ce401b803500721c8439f801711aa2b146bf85f711922e7446e8b1f1102199c2638d970ca12e760028b5d117e211456285f70a0a1e8c7144b998536035a5aec005108a3e9c492881b09f20f5424b83f116ba2f2c5558017125e22343bf87b5117e307c6414b5d924a3e9c27c83d509fa2114348816b0efe188c57b88d50e7e2d563da88be8bf70014422892501021c9427087b30bf62b1445f4b51898e2322562c0051f4e24943488081103620742af855d091a11d4555815f0a02307c6494ac3891a11d255fc53d01ad2a7e00287051f4e249440d877f1cf624be12e86bd1b1e0fb427c85010a7a24ae15f80d6924f001449349259f4e1dec4928782924f149471f4925800a0e6c1d3895e923b05840a649198d86194248ac16d0b2e13dc279844e921b093411c490b82ca0eea483c169034924160028037006a0a6c17b82e691e3001447849018b46179a47ec3e307ba2b0a22ec5830f06378428043c59652101422e83c48387239c0e188fb11f9070e3128933038523f674b8a9d040e090c56748fb83ce3b2c31848f981c6142c0ba810691e31eec7a548e78392070e0e18ac491230bfc1bb8e189063071415c454f870612a617f82e888fb150473f4023817e008a217c6610eb50b263e08f6684271bac3ca41058f3e1e52044c34716d101960c280fc80c31c64307402583962d72011c3e116aa3f0200cc4230a3d00266f7844e800f100c1f08f12800b0024003800500460c0c45f82f710ce0c0442b891905fe210c0e588e71fca1cfc4678b4d17522ebc0128019125d00a607d82ea804b0e0c48c8009000e001401288cb0d361a5c492888d004f1eb436d8794804b1e8c012401991ce002400380050eba1d945b488cb103a092400c82c8804b24640e588ab0d2235dc3be4023820a00240038005004e0094497838305ca0b8c0308089117e084c01187950f2e06347f7402383c20e0c4738029004600240038065000a1eb43d7842f10960804661808707f211f2217c029004601940ff842f0f36191c37a847d89c21142217c009000e00142174213804a24bc1c18009000e001401380610112041417282e304261eb433481ff0c7e1e6c217c18d157d084e012892f0706001c0138061011204141718213124a195480f4213820a0e0c17187050cd218fc3ca4089800e04141c182e30f52) (ReplayFast.packedGroup 6 0x167c03c807700f61a6c39f88cf119a2ea45bb8bf1182e188c30e861b1bee206c2f888e111e7239c4cb48e188fe10ac00389ab011601e403b88f500f615ac2b8898b07ca140429e80cd109e25dc77e805905e602222f8c61b0c3a206c39c807900ee01ec3b98761067e2b9c4c1814b1b62158a06ec3cb07aa001c4d5805f133634e41f885f1134e0374331844712f613f439f88cf1752188c31386970396268c4bf861d019a206a33ac7ab1e8d17c600389ab07aa0cbe34d8c6881bb026c04c87310f161cda003c007133500f62cf8f52800f17c4197873900be00f44d38bef000e037471a861d0c36206c05188e10cea1d3c3308ebe91c301ec03c8077000e017c19785f101ba38d430e861b1036029471446758136026439887370db61ec46ac400797de00f44d385f10136025402f898b1a72001c4c3852f0cbe2382003c03d134e17c400389a31942263c29589970cea23cc4d786971b8d19d64d1803d134e017402f86bf160a325a003c03d134e19d4330897b0be21d241f08bef133e026c04c8c2f0e661a443558623135e228c6e3885f132e14ac2a2898f000e25da617c03d134e19d42f88749065e1b6c38a89b30ef6354a33acbef133e00f44d385f101360264617898f1942100c64486c30db619d46c689b30e6e168c3de89969913026c04c87310e6a1a4435587bd189e32cc4d74c2f807a269c2f8809b013214ac4cb8c2f19121cc434886ab1b8e26ba644c03d134e026c04c86751b5930be2f8852b132e2fbc01e89a70136026403c807b134632446e389af0f622c146684bef807a269c30a8653185d2c6630e861b103500f601e8d9e91c334541e784508e9b19fc2ae403d807a086e58c897e807b17c41978099012a0174156803d1af2185430e821b03ba14bc2928c99130e262c31186271b321a440e589af12f61dec3a687490441086e4c7899f007a0ab42f889310116017447a805f0c3a186c0ee881b013a2fbc4c38d830806322464e89af0d3632fc6cc8b910c4622ac4c581cd038a0f5c4bd85370f9e086c4cb87eb03c215c41a4863511c21dca64ec32f19371ed43bd4c89855a17c4197807900ee01ec348867b0c460f844c5853f0a023c1c70c4bef8be20cbc29d8d150cca1d244bd88ab0d221a6c64d403d8be20cbc498808b11ea017c45188a516b220dc01e80dd13162fbc4c3852f0a8e15044c78977132e31c405f856d0ad613b45e789af0c2a187430d881b1a2a0274332874911fa25ec3bf82ef067e0af25f7c05f065e17c401e80dd1316228c42f8b590e0a01741f08bef12ee14cc2a2898f132e13a4263856b086626bc201899f0c2a340435e8c9c97df017c19785f1007a03744c583e111462d6464440dd8a76360c280403d9146217c5ac889b16220ab42f8805d00b638d430a861d133e077406e898717de149429f8537131e25dc4cb8403098e18d421b81e1007a086c4bd4bef80b60ab406e898701623b444c540dd8a8e14ec06e45f18be233bc2f8875d17dd34e61e583f49a2736743b189a30eca344c4c14bfd80f201dc03d805f0b3e2ff44c785170a3231941e78ae708ea157c30e80a91035344e30e861b10361ce403c807700f61e241b88ae7029636a42b14ca78296158a5f7c7b5135d17c63aa82ed0ea20cbc03c807700ba01ec02f899b1a72329c4d7877f0ef60cfc34886bd0c360bf477e85f1131613e427e8f8f07e202c44528665106e344c4bd45f1933601ec03c80770ea21d5469c89a7065e329c4d7877b0d2217c44d98d9d00ba017c35e861505fa3bf44cf861b1e8e265c04d809509ca0fd477889870cca113c4bd83f911562fbc5e34ef1898e0f843868f8b0c4534e62f889b31aa617c44d9832f0ef61aac69c4dc78ad6313a6b6c09b01321a4434b8d6c9b070f2c1f84c758132025c63a4d658cea321a392c3cb1ab517ee2fd8ae68b770cbc39242df931e16ec16f4d0d877a0df41b748e78b6a2b9a322c55f15cd0ffe5f883fe878319144cd873f10220f044678ba91b06261c4738b4d1a1a35944c54d0d81be0f842768d0d016225fc14d875d0eca2c3c4d78983037e2e526c1c645133e185469c4d65933601e403b807b00be1d743b2876315ce26bc4c189a309f20f541f8862307921a442b1868d06561e0a686c097012a13b405880bf1b05239e322881117fa20fa1e0c64510222ff439f88cd17e2142c3228d650e7e23345f88b49119e2d345d480df133e20445fe899b078225dc04a8097026219744bd809b00f201dc03d8f2f05f6113c6868efc8783037c4cf8655134e19744bd881117fa266c498809b012a022c47a805f01c23cbc22783d51b8e262c1fa84e909da0f040ac86230c4e1a744734dc78ec6268c30a865d12f60f541f4843d1de21e241b88bfb1b8d3bc630a86c30ca207f46e3c81b0c4e072c6bd897e9acb19144088bfd133e026c04a805f08aa115c1fc83c707ea2a347484bfd8136025c2cf85a30c16265a546c099012e025403c807700f60bb46738977026204cc05180d3103607f477e821f05e225ea322c6451de2265c2d1899b1de21cfc4668bf111aa20144678ba90a0a1e1c03d80770bb22a344bb8d651eca189c7a781bf0c5a141404c8095039625ec5fe8403130e362433189a717860c5c6e34ef19de23d1a546c99b0e7e23345f887870a0a01dc03d85d91aca13f47b280ff0e7e)) (q (ReplayFast.packedGroup 6 0x1dec2d487a313650ff606e89af07de09a41fe850d13662ff42d48529132d143606e89af07de18a21fec4a501ba26bc1f785051262022c54e87ed11160f7c5fe85ae87bf03744d783ef0d221dec298852912ee265c6d182d51316266c04588f50e0e1a7c7528de7159d08564cd800713560b544c58931011623d44c7873f119e23544668ba9169a303c4028bf1165208544c38b0f18da0f842018c5f048e13a4276862f0c6a14341ef815904d20ff210ac07b0c5a11744cd800713560b544c7873f119a2fc44678ba900be34e406e89af07de026c04a807900ee1144227821501be142c2cf88e7134e305c30e861b1911239e4cd800713561cfc4678ba901ba26bc1f788e7124b1dec34886ab19c5239e3cf87b71366168c4cb48638f7220a2273c62d00f207840db863104021b0c33182e1134e1e6c5e189b288bb0f3c2144215800e26ac39f88d5100a18b406e89af0e72085417682e705ca07840db90210cc6269c5e183c59a0a26ca10ac98f01ba26bc1f7821508ba1a443c18cbd01ba26bc1f786910f060cfc00389ab0e7e233c5d782b51336001c4d582d513161cfc4668bf111aa20144678b4d11ae24c404588f5085a188412381c50ce213a42768483018202e43f587e70f9e218c1e2445d9336001c4d5873f119e2ebc5a68ba90c5a1ce4311862505d6266c216861d0c36206c04e81bf000e03744d783ef08ba25fc27386690d561d363bd839b0f05139e04c809505f2086222ec2d51316266c498808b11ea0ebc47e84e702b60ada10ac007135618b439c807903c206dc10082151986333c17242d5800e26ac4cd80dd135e0fbc03c807700f611741ea83cb0e9a13f405882d50c3a206c06380cd12ee3bf41798741119e2ea45d786230d221e0c19f82b687830bac10a82e485ab268c3a6805f08ba360c1ea899b013602541e0898f05aa11541fc8417133e239c4d386c50d2621c2473c99b00be11746c1874d0136025422a8417133e0fe41ea88e711522ea4642862291cf03744d7809b0132333431789b30d861e7c39a42d58782263c4d180dd135e0fbc3a684fd00be11746c183cb07aa001c4d5843d163e145c0518ac9103606c40db82d50cc625ec4738af711aa1d0417882f518c225fa473c74d08ba0f544cd80dd135e0fbc03b807b0c46189c34881cb0ef61e0c66d897f0f6e175c1ad8ca28783268c3a6845d07960f5400389ab133603744d783ef078226cc47389250c3e06c40db82d519b61a4463442d59336001c4d58099012a269c33482d51c952496473899b000e26ac02f845d1b060f5439f8655119e269c5d48c8291cf001c4d5874d078226cc282805f08ba360c1e583d5133603744d78d89163a2a3472589a68e9b11741ea80071356266c3a6842d0fbb1cfc56b86268e9b001c4d5805f08ba360c291898f0a6a265c22383d5133603744d783ef0136026403c807700f61cfc46788cd17522d2431186910fba26cc2ec85a31a26269c573874d0e611f7606e89af07de266c00389ab08ba0f5439f88cf1752188c314c6911661117603b807900f62b9c06e89af07de14044cd84f90c52187430d881b018e25dc00389ab00f601e403b80cd1dfa0bcc39f88cf175e02942b1867b08b91a0649289b28233078439c8cfe81bb266c00389ab01ba264c08c85670e721d7439f89b3119e2ddc64888e70ee61d843af833f1306268c3ee861b0f26206c3408c1982960cea473c69b134e04ae3d68d6c81bb001c4d58c1f00be239c60c898b09f203746c1899b07960f54095807900ee01ec31386230d361a5c4d389a30c2a187440d80a3019a146477e8d89039635ba60cc0dd012e026c473860b132e15ac09580b1000e26ac3e9cc1909d504ae00389ab0e7204ac4bb87d305da0bcc4bf82cd069e35ca617c6970c491f4e06e80970136239c305899709fa262c2b5800713561d0c4678b4d16ee13a43e98c91134e239c4c58c9707aa026c04a899b07c230bc4c3861f0caa115a64bc3d5013602541e7899b089e0f844c34c899036191605486448257037404b809b11ce182c4cb84fd131615ac04a813302560bb406f80ed1592267c644898f0a2e0f3c40d8c918c3a359a644c00713561d0c4678b4d20063c4c2744c7d88ea3d4a629c097012a0bb4076812891cf239c617c61b0c3a206c06e807900ee01ec5738afb1ae530461a48b6897df03e428f48e79336001c4d589a3085a238634b8ca48d7f1ce417f82e48ceb1cfc4d545f18b622b9a06ecd570ed6017402f80dd17de304447389870d7e187430d867b103617c433a8c7d0136025403b807b00be10a42e9844f0ac634e405284fc8be303743b5805f00ba239c4c386bf0c36187440d80071356266c348859f0e7e233c4668ba916ee2fc431185f107aa31f4479898f131637dc29a88e1132d304602e805f0d812fbe02e805f0c2a1afa473c07900ee01ec4738007132e10ac06e86910ed6017402f899b0d7e360c6e3861d0c36262c40d8c7d09f22c66280886d818e154206ec0dd1632269c3d6809b013235a439944cb82a621b4265486b90d6132a58cc00713562c6427c898b185e23ce03c807700f615ac4794b1980f201dc03d8bef18fa239c0038987182223144cb85490aa214040638ac9133e337458c89a29823001c60889aa985f314c3e9c75f13461f4c2f84bef9336001c4d58c7d131e) (q (ReplayFast.packedGroup 6 0x1e0a479c01301ad239e181893e91171d744d787b50132025c18183bf06aa34fa444c455078e0fd2441c3e31809219617d82ca8fdb0a6c7c147cf835607623e4c6ab0f051a06110821f0356077233dc07700b619ec0088237029919ee03c805d1036052c11c4645879a108a2fdc6ab0ef517c6053873a87f731bc67340e187f6038216fc7010d110856003873a81c30b7c07089af0136025c30782150b6a355a16fc2df1ac2262a16fc0e1135e0b7c6ab45bb86ee1aea2d7c1330262028c06d42df8f5e0b7a2bac2e51ce20ba216fc57505be3d1c2a289ab0a86261c4cd83e1180915d607089af0136025c2b388f30c1d117e04d80990dc234da16fc45f13660fec16f85751356315c3a1457588be26cc1fd807900ee01ec2dd42df87f6117c4d98fbf119a2fc44678b4d08be26cc1fd82df12ee026c04b850b01be15d430785671a3515d622f87c8894306cc19e448585fe36d21fdc0e107f626ba16fc2df08be26ca16fc7af05bd117e0708d5287f71d743d789b287bf001c2af873b053a327a056c73b015a327c154881a85ab0364168421b8942129438640e18f76038208cc4710ab903867a382d5043626ac0708af312ee150c29c898713161cfc34888cf175231b44cd40e18136025c640860f00f201dc03d811919021dfc65e821b1356266c04d80971902183c1ef877f067e26cc16a86910b3e3d1c2ee8b3301c2262c29c853512ee261c3a288cf11aa2ea45d786251eee2fc41fd86910ed624c447a842d038a073433886ab0f9e269c43283ff08be0adc441898b011623d405880bb0a021fac2ba83d50909038610d89ab0e86026c04b8c810c1e167c7a38bf10a161dfc19f82d50d22233c5d48c6d11ae2e844678baf169a24c404588f5130e150c4bb80e1017e31c427682bd10620f7447e81cb0f9605543f0854980860432286c0071b35139e1c1821284373d1c29b898b0a8a25dc2a0898705aa1a444cd83e10c46228c5ac84ed017e086a1efcc8100f201dc03d85fa85ab32043bd421580f201dc03d8ae6823317c44c740dd83963bf2003c2d51316266c10a898707c2001c4d580dd135e0fbc08c89a707be1d1c4678ba90c461a443dc877a87bf04644d380dd135e0bb404c80971a4a1ee41de83771862260a08cc00713560b544c5899b042a261c08c899f0c2a268c3498c6a842b085408c899f00be0b5469c809b012a115c31c844e842b017c03d8119133e185430b847501ba26bc1f783df18ca08521efc119133e18544cd842d000e26ac6528119133e18544d180dd135e0fbc4cd86910d2632c44d34215842a25dc08c899f0c2a38d4273850d133610b416a898b000e26ac3a188cf17520f7c76a8b0f130d0f7e00389ab0232267c30a8e35042a25dc1ef89a709ce1d0c4668bf100be0b5469c809b012a263c2a4865519d61422286c119133e2b2400389ab01be03bc6c0898e89cf04644cf8c5315910f7e08c899f0c2a266c21689a3000e26ac134c6931949085608c899f0c2a017c16a8d391336001c4d5809b012a03fc2a68553082e2b04228897b0caa0bd44d3874715ae305a08cc0dd135e0fbc08c89b30c52266c00389ab042a1cfc4678ba90c4a10b408c89b301ba26bc1f787a31aca1dea08cc99b000e26ac10a873f119a2d244678ba9023203744d783ef1a26269c3dc8924842b08544cd8007135618b416a898b01ba26bc1f7807b0e7e233c5d48269130e0f7c636851b0d221e0c07a833f000e26ac16a898b01ba26bc4bb8ff319790ff616780a316bd09a600389ab05aa1cfc46a880507fa085402f8d3901ba26bc1f787390136025422783f90a2a18d40f082690ef61e0c1d382e684d3001c4d582d50e7e2354402805f1a72026c04a844f07f218d431783fd079e115c10a807900ee01ec134861d13461b4434042699336001c4d582d513161cfc4678ba90d2218940d3862307ba09a431680dd135e24c447a861f10361aac04e86690f96080c80b43fd842a145c28c83cf07f9128e0ca85e887fb0ff406e89af07de01e403b807b00be206c30e8c7c87fb03744d783ef00f201dc03d86448233167c10a899b000e26ac31682d5131601ec39f88cf175204644c38b0f07fa0f7e1e784228233266c00389ab05aa262c39f88d5100a233c5d4859f042a10ac08c81bf07be188c1ee84a309ce10b4286861d0c36069c40d863507f22fba273c6c305aa167c10a80070c5a017c69c80dd135e0fbc04d8099012a115c5fe85191366139c3c9879b0f3e19a416c82188a1b2354402842b094612942cf82150a0a266c06e89af07de24c4045807900ee23d403d8529085a265c30e861b103602743e587cf10a6102431a82690fee1434573867b0ab9128e2cf82150a0a266c49888f50c5e18c41fc84a30812069c28b8853085a1f2c30e861b013a206a1efc1191336001c4d5873f11aa20142cf821507be18bc1fc83fd8a3e145c6d7842c87bf04644cd8621000e26ac16a898b0e7e233c5a683df090613a21efc4a50d22001c4d5873f11ae225c46a88050b3e0854282893101160ff431a83f90a2e14a41ef89971112143454e86d50b5d0466215899b000e26ac16a898b0e7e235c44b88d5100a167c10a85050fba32941f183dd023218d431883f90946102428b83df10a5046606e89af07de001c4d5899b194a1a443c181190ef5143606e89af07de) (ReplayFast.packedGroup 6 0x23d403d87ad1ada02b431181af1dfa072c0e681c512f6198433189ab130e1cfc1798cbf07ae233c5d78ded0ec21f9c4c187c718ea0cfc7bb41af80be26bc0f189b3000e269c3d6812b9ae60d3c63a405f80be001c4d381e313660fbc67b879f0ef61a4431183d50cf5017e02f83ef000e269c0f189b300be33dc04d8095035e261c09586250c4610b41ea84570cc625ec45583fb12fd04ae0f1812b136506be4c58007134e078c4d9805f18da04ae3488cda80bf262c00389a703c626cc4d7805f0f4a35b4056865f18f102b60f189b30136026439a86db1871017e4c58007134e078c4d989ab025603844cb873f119e2ddc5a6856b011623d431286230ee60f8c122876109d631c405e834a800f017c0d789af0d362e440f189b30f5226ac39f88cf16ee001c3b98761067e260c4c9897b039616ec4bf400780be078c4d987a9135606bc4d7869b0c460f54070899701fe01e403b807b0ace15ac2b7898b15ce13e428080070aa210ac056897f019a1432003c00700b6171439d83df014e035a02fc1af135e1a6c31183d501c2265c0f189b300f201dc03d8ac913561cfc4678b7700be117c2b3856b13162b9c28080cd0a1a17141ef450d81fe01dc07e8bc888bf1a6c0f1845f1365017e03d807900ee3bf40d789af00be267c39f88cf16ee2ebc1798ded0d3622ac04488d51afe188c0f189b30a1a02b423f845f8ec21dcc4c1833f18e902b60d789af00be267c39f88cf175e0bcc6f6808911aa201434d8623011623d402c884f015a117c31783c307c902b60d789af0d36017c4cf88ab0e7e233c5d782f31bda23d4045808900b2213c3f387fb1722071446a88050c461b3436580ad0a930f941e181eb83d618d2286c69b01c2265c04588f5197e131c6638acf1f2620b43668282835f078c4d983ef035e26ac3ce877b0a1a1a440f189b300f201dc03d8efd115618944bd81bf060e026404a87530eaa332c10c41af83c626cc69281e313660fbc0d783fb8f4620a20d7c1e313660fbc31481af0c460f541f780ff000e016c28085f101ad0f663fd81ea835f01e403b807b131606bc36183d91dfa117c34883fa88bf017c4cf80e1132e1cfc46a88050c6235fc636870d0e1e130413180ac87f70fbc6798ff287b306bc36181e313660fbc156862900be267c07089970e7e2354402862f07f218c44c58d7f0e7a03fc04d80950c4a31b4311870d0e1e2ccc4c383d507ba13041208205039e113c40b854d10a2141420441af83c63ff44d940ad81c2265c39f88cf175e02fc41888d717422d34498808b11ea22ac31281cd106a0f643f081950a9100f61fc807900ee01ec4c784290a120f3401e405f835e261c056845f12fe2b244d585f30cba19544bd82f50e86233c5d4859b07f6269c02f881087f706bc4c385f30c820fea408c9ab013602542278c170f9b0a6c576405f934e017c1ea83f51896320c69d89a28b3718fc31e859a8be72b244d580ad035e261c0f189b301fe026c04a8ce70f9a1b8437589a71036268a22fc1e3136617cc0f189b308be1bac056898b035e261c07f873d05e61f3432e897b03961d0c4678baf1a551f3607080070136025402f8649177a10442a683f508ad117e056898b017e06bc4c381e31366026c04a89a3102226ac179845f12f619743e689a710371d0c34988cf1752188c60b8a8c9023026c04a805f1a5e19644c78bcf1112115a22fc2ef035e2ce44c340ad835e261c316881103c626cc03c807700f602b44d5845f13460fec57981fd03ee25ec40d8efd16732d0c0e581e31366026c04c8b8f0c4a269c34886e10caa1cc240dc007167235ec40d4b3987d219ea22fc1af130e18b440880ff00b6117c00983e91c422e64280445f96722bb2056c1af130e18b440881e31366001c04d809500f2017402f865908be14ec3a8845708aa1e741f486c1015a1bac344864b1db2364427e40ad835e261c32c853b0136025422b83e90c5a2044003807900ee01ec4478ae7015a158a33dc4f91c6a14020d7c1af09cf2b244d541af81c2265c5fe89a7098e078c4d981af1a4a1e8c3a388d51afe139c38686c3190d139e0f189b30f461a4c27341af8e7a10ac5fe867b0cde078c4d98099012a01740fb838305fe121410c829b035d19ee5fe89a7135e1a6c02e805f0d8203844cb84c7085618b440881e31366001c03d8ce70e8e23546bf870d0d8619243af867b13452ff65fe81e319292ff60f189b308be26ac370809b01321cd432b897b05ea2d0c04c809b03c626cc37087350cae25ec39986910c4a188c63681cb07aa262c4bf829b17f9139e27389a297fb18b440884f915da10b222fc7a508bd19ee3438689079a108423985c50cf6157a599c1a70c492c761c18c4295e70bb417a82f312f625fc1c1829b1b690fee56489ab07f62b244d58743119e2ea4579859b800e078c4d9888b134e026c04a86510dd6268c60b859b19052bce00384111b552b260f18d3c951b0f5422b488b8dc2308a0f1c07b00f201dc2868efd01c21e1c54681e3130625ec44588cf175222ac348875d135e0fbc560c3550f052a363b289831aa60d544c9c099012e0bfc63b493f89023ffa0d7c1af03b916ee17b85ba9117222c33a4925837e3292431c30d05363e8210ac365124a0fbc02e805f10c61af449f8cab04292136426882e927f0a6c710492587de)))) (q (q (ReplayFast.packedGroup 6 0x18e6673845f0c72147a6f8c6e90dce346a6f7c6f10f35378614d82f9131d2e8e30c861700691d1e3a38ba3021136f612982989b6307fc1c982e29b5f1bd437b899e9b5b012c0984dab9a02147a6d1c26d0531367e24c87b51b3e0eec1db8169063601b41288339066a37140be82ab0afa053a6cfc49904ae01b40b185f7066e09ac15482990d5608ea6cec319076e0ee4148816900d9365e3458687037608e26c8c30117153426684873e9b1331cc3ca86e7133d35e606782cc9ae707dc1734d6f8e521c8412f4d6d86c60d840364c018abe15740a1846900d92ffe5ff8c010a8e19aa5a9c7bf16a535a61ae8df08eaf199429d83070ead359e3b389f69acb0e4c6354d618f6a344a6acc77f0ef61ad41b64d578c963a2c3264233846600326a9c6f70f29350619d8187029d34fe1a9835100d934f61af8d3b86ba01b2692c79f1a492f2e3db8bca9a6f08ac19a4007800e3b4a697c0071cfd2f2e0038bca9a4b001c73d48f1800e23c2002c0070009347e0038df2961b001c586436d800e0db268dc0071bdd34560038de09a27001c6de4d0f800e365a686c0071a81227e003889e9a17001c68f4c33800e30ca682c0071a15324e0038c92991f001c6474c63800e318a624c007189130ee0038c3a801b001c006400b800e002a007c007001d34060038e5c984b001c6124b9d800e2e725bdc00716f52156003885496bb001c5ae4b55800e2d525a8c00716a12ba60038ae895c7001c5714ad9800e2b62562c00715890666003819888b7001c22d4047800e011a024c00700912bbe0038aee80db001c0364aab800e2aaa54fc007153d24ae003892a99ef0ad415c862702ae12043f54cef839a189412482b499d7195437184150c9d339e00383fd0016003c00680390c9d2bf61828afc99c7001c2c2858100d9334612c81dc999f0c141a04ccd8c32185c45f4ccb800e003c77a48ef800e17242e588ee998b1e5447a82ea9987001c7564cbd84ba096c1694cb3819e0c346eb4717800e2a7c34440618e2e0182658c007001e3bda498c00705ce1934498864a995712cc2b28b3f0aba328e0b189a699430e3c19a82770f35327e0c78dfa993b16042b14c9994a6325e3ae8a50992b2a0c3ae8a8499231a34343827704713226003800d0016003c4204c858d0e321434547fd8ffa201a642c61d04ea08e2640c0070ec61d943ae83771cca281468f89fe98fb001c3da8d1e98f322bc3f885a318bd10be18c87bf085d31de25783cd08e531d600a846d04752c9632e8b2498df03e41754c6b8dee1e6a4d3c185134d315e0c78c5698cb0f842194c6182860cea47ec66311f9315e0c3855e98a7068c3084c438dce1e4a61cc6630e6d30c61c383851df9308e14a83be982f062c0574bfd863a37f22fec0070bfa06845bd8732979f07c410e4bbd8a56145a5dcc3e110e12ece0d58ff503bd2e6618182e296c311c42104b3987c22bce20188709593122c23a4a8d93f6072c4e449b38aca15740b1814c935f019c2ce49ab94021a6c4fd49a7815205324d1c0070f2e24c43c9499f800e002c6f7499b9df629124cbc2310669129e253848709c1264e62585650aba058c24a859c931f07cc171498b860e261e19e81b3040125fe1c9897e93071734378879292ff1bcc3ca481388060f84263881318bd25ee13e86fc92ef001c006800f0016232a4b5c45308aa123c1fa493183162bba486c045044123f6022821e91eb09ec1fec00707f9230600385cf1cba00340058889806e00d4175432d85de0cb241ac2a712d51bee003815f00d91be637c80870df5030e73e80c2803f007c47e478180621e0240dc08f1e1d205e48d8e9e902312e472446bb8c32393a33dc61d1d6919d63758ede8c8b0bfc7e946298a423d322f9c2a3155917c61398ed88b7712bc322459b835a2432286c6151ef5139e003800d0016003c42540658152019222fc0070016003c0068956885b001c5dc43fd801a343a1f7ca8b1b8229021efc3550efd0f5e14d82f707060b8a10ac2a90e7502ce05982b883c737ac386412b898e1b144608da6800f001c4cd40e185460e3417140ad853603d417d82e68137004406b40998d9a3c0a04bc29b16be0ff40088ebe812b0c2c165407b8a7e01e618e875680ef0aac39d405f8f523a0a02ec3cd1c8d001e564800680b706b40ec400783c626cc02f87a3000d00f65d9844e800f001c4bb830100f601e403b812b1dfa03840568705135e1a6c003897703c626cc4cb809b0132025c04a805b06fa0ed419f8675119e23345d48b7717e21dcc31285670ad606fc0e58623131625ec1ea822100ba3314333803d0a7a113a02ec0071aee25da02dc12b03c626cc04c809700ba016c1b78383076904ae4d7800712ee078c4d9830d1ae60df435d40ad80be078c4d987ad134d022e29e84fc80bf26ac0f189b3011626bc09581e3136601ec03c80771dfa315c4d7800712ee02b418b897b00be2d82056c099012e017402d8d0d077d017e5d4805f1155022e4d5807b00f201dc10a8efd015a25ec1f7877b0d22022a056c00712ee0c1405643c5969a13a20d7c1ef05c502b60f183c48117078c4d98c571fc9017e0f189b30d3635b44d34007800e2bdc46a873f09cd001e0f189b300be022c00389a70f5a26bc0f189b31ada1892045c05f135e001c4d381e3136624c4045807900ee) (q (ReplayFast.packedGroup 6 0x2025c1c325189630f40098b830aca39c482a5091944a30145344a2d91462bdc5ac88d50e7e13a45165007989630f47d4c0131e732e0c2b24eb3945e30145434e718b923bd25c1c163030e05323a6ccc305a10c963a68b830f060d741af83251e7201b25c1d0071f52315c3a6909d2142422c7598b831ce20fa4820cfeb113139c662b8ee7212212e48208e70a1430e243a6509d98ae1d347598b8302322bec2af807f01020c943c18977200e1d7444c50418eba25da803c38d0e993ea63a68eb31706312c8038ca70aba3ea484887911ce212e400790411fd5426e32f86590e01424634583310ac53ea613e8a9900fd3ae60058ccb001e236c2da8fa91f09385670a800a8e9b1d341bf8b831d66424462b90992136004c0058fad097240648028eb8a1372e0c759909118ae426c84e83e9213f3894465509d9dce158c0a6806900ce360c648509b86fe3acc62b8aa912ee3acc62b837f1552423e3b08c889d733ae484783f0a13315742af8ee72032401284bcef913dd425654490938eba2a1a848cc4b200e42344ad855d102212e469c908f80d632124adcc4b12b5423613e8e611909422e00584b1194d422657d90750ab9421e50190858ec22a1a841cd6d1a8f0a846a34b0d85360bdc58682caa10329fc3af8a8aa0ff280c83ec765151141ee5eb8a04a0f31d944fa50779d32281a759ceb31e9e0c943c1838d1f1941d644783c901013ace3a68e44951b2a344ec4bab97563aca839c2f7128541c62e1800f001630da837c43d20d141b6292906b860e1d52834c3c70841419e05480fca0cb0c441665063888a123c26e50618ac6052c82fcc37188138ce01a88bf006e2234422801705ce0bb47254ad78e7e2b5c719505d8536309a4adc563001e002c4ad83f4a0b72a2460f9052a0ab415482cc76520af1d8c4ff5055940e1d9c53f505394da29fc6418a84a0a306fc10c5019814a4062722ce45209f28143b38a7ca09b3eac543504b888a123c1fb4ff5887a0f1c1f94b8397063fd462b903ca093075412f4b839fea315c5c1800c8a2314442105047943629f453a8a41125e2a0a821c1a100d91a5634a904314d52e0e5c1861d206d2e0e0418b83002a00447a7814d203201a480283f0a08b08c40de503f871e0e440064b8397063fd4625903f031e40f2821ca7d0d262a0a820c783064a158a81fc561029240f61c4800c9f1b3ec47c6503b9c4a1d945025039940627cc7f989b8a06f09f413a8688970700541fa8c4b00d22e0a819c7c30e652e0e5c19007831e061c2b04b8380222e0a7fac3771fea401c223808500223eb480c84fca063405c80fce991c454076152900101aa0754036501982be053280bce991409401e0428377002a00441f88069029a3eb25e2ca4314ee2f1450e5005888e13f24f2ca6b13ca2a0a66ec62313f527966418a7c914f369c4538cdc93bb27944ee89e71b4e276a801cae30f0540066b68ffd85ee0b2a7cdcf9b14493fd61bb80851896004400a83f500d22e0a7f7c6271c66279c7f3c1cb139d3e2e3ae8f8a873b0e7c1ce87329fcb0c347d04fe38f5618227f0ca89151628c47d48a609fa73f4c5454fdd95121f745364fdb83961f727e9ca8913ae29b471c8fd19fda27ba7e5c2cb05a20bec06c4fc59f623ed650d8fb515053efe5458a410b46297a7cecf9d146d3ef652b85a314713ede5428a3d0b46296a7daca8b148229f452f8a7518f2369a7d8c75d1f5f1d7c53f4fab8ebe29ea7d4c56b18093e9e4e88a6715023fb44f44fa583de06f27cec5a314a93e6e2b58a549f1f0b2c168831101b1085630c82149f1b2a2c7c5c76314f93dee51b8a3d190628ea7b9c35f00d93dc617682e69ed701b42348c3a98c3330c6304f6780d201ac1b74b45968a18c272ec00d1cb93d9634d8ca49ec70a2c7acc37f07793d4e56283670b1215f4476837702920edc1dd830103490dae1b586b70ef92e5614e8b949e9f3eb444785629e9b3d8c2804f479f5a158c44785009e5f0f9c228848707a535e60368d6d1af12f3e0e98bce968b2d143a24f138e720b3a70cc1d705a537ee3f0803e9b5720ac1414d0182a6206a637c0ef015d2e8e0c482a3067a327c127823a8c8f191c014c5cf0b9a2e8c3c7878b0052230439c845e8053173c2e68c6f03fe00a439c82a51b5e1942014c1ff05d600a428a86ba98df0a9c00581ff18dd2e8e32385cd0b9e2e8c07c82a700160e4c6624ba3990e191c2e285cf0dee34046fd881c8c8f191c5d18c2a8c8f00445f7864707260e5470c464797de0a9c3cd864718dd2e8e6d5879b17462fec6d7851e9b570e4c1ca878d1bf6386478980810c2e36ac17086509e27346c31c4f0f854a01f2781c30105d1041637481049df7012410c4ef783e60baa77ac393072a003a76cc4ff12de035a76ac501022a13e2769c65d08222a4a768c28b043136ae00784191b553ad607882e89b5f107401c4ba381f636ba014c02905d631bc6d78ba31d5a00d2014c395005139c67278e709d5b10743284e9f86ee0cda745ce5307753a0e57187849cff24c42424e7b82ca0692738c18f097209f472ec00b001e2262727c4b9031e09f40064e49870210b414d82f706fe267c1734e358dde1bb44cf480d901a1faa714c471192136d614d82f91b69386620e841f001600e26fdc1fd0c32003437a8e0c9be7003c005800d11b9) (ReplayFast.packedGroup 6 0x449c3b08d5113f5449e3b08a00a13f43143cd86f3213e187433f85651ce244960a3807ca13f1e6c37990c50e76427c787c2a71e1d427e4cf88f509512a5e722855f0aba18ac83980dd0cce111c4c983ed089213f484c910d0cfe06140be909b152e3c1a839c65d1c0a18548908ee707e243b43438c9d00d21bbc0c48e708c57391406e82d907aa19bc334843d0c5635ee8928dce8c5719a430a862b20e635ec84f51258c2a381410985cb0f1619d4344827308bd18ae83d8e9920fe27ec4e48a8d13b226ac31582f11685448e30a8e050a2e2cb42e3899f1c6a1a2432882290be1448630a8e05187a0fd4625806b0d1a3c441198c909a37346c833c1f305c60bac1829066a22f1bdc0fa86509f371e6c824855c93cb1a541ea8c4b0aba16d48268a2d0e7e233c5d489e50c463e6a885c1d70595441e2d88516a0e70a7c570423d847a3d3c87e84fca09312cc4475043849e0b4276fce9920ad037656c80dd05b20f548839043092a30f427b8ce30e52433c14a8edf1ada4124839871d05ee0eda839cedf1d7601f41509072a09312546b68c3d19c60a54867872901ba0b64824871d07760edc1868906a093125461e8ce309ee3aec82486890e7241ca824c24d18a5410e88380dd07aa410c788846918963b9c867844722161c7c34191171dbe412427e5117833a3932824c0d5019a35b4036904900f9442e06e90431e223b9c2238469219e312c88383d5222e157c27e85b71dbe0354066910aa087037416c9043219e198c034806b091243b42b18e370152004435f8c90a087441c06e90430dbe1b7481d8e5ca2370bb4174504381ba443c222843d088e441c88d83ed213213f4888846f223a447c2ec87c31c9a3d84821511f8a36028c61b511d8c3a08cc344511b87ea312c034806b0aba158c343868b1c6e02a430e82390a36021c14790330bb1446630e822d0d19445e09e81472217442c036511580da08e4065807ea227146c39d80f90c3a00d2888c55d21fa158a887cee70cda1b64590510d8abe426437d80a522173aec03e5109a0320b42883c0dd220b1b6c80d51039896256c345856304e6269c1755101948229d462f8a1aa1ff0b94171803503f2267a79dcf4f1e7643f60c49018a1f7335c71b50f9880a142287bd0f50cda0be4800821105d143d639d863b05d543ce0ff82ea9a37002c68d83fd05d5037606e9054a1e3157411e8c4aa1df14845d650ed9dce0fc4875c4950ab943a64d383c0a1cf072c4f650e58b0630f2871c28f0e6543862e485cb214539c6005814c8e5315e461e423d8aba4264042888e81bb0b6411e90290b96172439490e10cc60f54738810511de00341fe800b1962267c42282eb0fba0a6c06e47298c3e06ec00681b70dd21e54394827e9ce30f5439d8e71054a0a9c45f807f00fa428446550e185b208f477383f107e601a424a8c9d1ede427211ec6550dc23b9c1f883f30f2a1e6c034806b193a1ca42e585c9029a3694008800b047a09fc31d873aa1bf437c36486c714dd437e53886d114f143762d984baa19b3e04866851aa1930a7486450918cbe0fc2516ca2d212228945158c83145142465169091180a29ec6418a80a1b71a545168623212143661c785c9001d435e117868ca1ab0f2c68350d38976003a868ca6d150a354454550cf8cc60fc2866c5c3133d0b661bb82d8a19721143ee88bea1930aa40ed50c7801a41c2862c5c90de2380a861c5c50a2d1d3614e874ca18340dc11786890d1a11bc38050bf8316267a85ec0151e7220440c7800ea1770e74602907ea173155434384b90e0130fe2788c3ea16f3a6464450b58ace35566298d54a1631d8450150a585960b4c15080d8a1371cec2ea82a100f93ce600984711e7142362bf806ca1071cfc5444eb980fe3ae2803cc05145d400617c8c0a93bb27744f44fdd94fa286c5208a751b4e2a0a6aad07f1d3230144f94c53853640025c1c1bd00fd0e764f9876514610c963d78c5285b30c945c1839d031e155484682d9153212e400742d997060c941ce8555211a063c6aa8ce31c26160c27b85790aae429424a83f108923f742ec8c41097239c434580af0b36092c16c82e1210608648184fdd8b06063c7d4c5c9215d3b7e74c89fb14062a343ee4d55892a30f469c80151022003a1cecb83064a125479083d51f52111c2248445200e15e42c284f70b06338c1f48383073a355476f86650cb23f7413e909b1c2611bc7388303204215944d382e69fbb380c1bf89771c92407a76fc7c51dbe1b0c13e8e13213e002c702846f0cd2159414882ff134e04bc6e283bf04b208640f08fdd0e7e40ec5444fdd91aa2014318903b14ed384e116800d0c3a384a76fce031d7642c4216826f206e423403f8edf0e72156433480af05b208640df903b1fb90e7667185790cc60e7436f86dd070232240068e9921670a6c8394d559e2e42ca1cece031d7642cc1bf8f61073a32241cd8d551d3142ce0c5818700fa0a9c05750b19c0642be8478976a14b2e0c19284951e4242940c785550b864234007899f07ea2c7c1f850a5864a125479090a5088e145a852c49507ee3b9c2c284f1214942b66b682cc97070c945c190ab8b0639127d4c4951dce3ea41f850a983ee1942853c7bf1ec1429628e89a70ac9428e4bb88ef2143003c006800b111a2b5c422509d99ae0532738c2a5054e))) (q (ReplayFast.packedGroup 6 0x35414e83ed198601b419a822b006a43d218ac4fd019a3d2c18a8e611dce19b402490ed1e2216cc7f1807f05f2452a7f1c29d03a6003411881ed051a0cd416182189cc313f418a80d5053a11141f68e61198601b419a822f1f190c5606680d5053a199c1f68cc300da0cd4117822b208216d484441ad987a06b216ac2d102460b2a160c92f111906b606e82d91896329c5e983d507ea0fcc8258ff500d20b0432f865905aa22841a7829d066a06b418a4a978ad628a2450c8db108a005c46588c90d36228476242d5994e2f4c14e8ff11fc6410433d86f921ba0b5489849e583f209fa16ec29d15c10b0606e83f305b2312c4f2866305810b5611882dc8583329c1fa806b00d20b0416a49e581ba2f4c6258ca707aa1f3c33d89e51f191f3e45f807f010201f454b42c1853a07643e781ad066a0b041714ad7911a2b5c4654fe3829216dc2b04f7f970e0bf489f90fe9ed7411400642d5853a0d3c7bf82d49cc316d47f14c9b8db63daa11cc687227a1c0206ec0dd0472439464d423981ba398411c86591dce0fc424a91590e9e3b9c034849522a60b6417289a7193938de89f80fc847343ec06e8e610c6e443432f90911dce01a4035849522b214942ae85631e2238dc2ec801119ae021c36e82389c5b021c716510da1f603747308637221a3b9c1f8806900d612548ac8525182b15742b18f111c5e38dc2ec8011182a335a11cc2390d15456688884fca21b43ec31b80dd0cca40c473083ed01ba199431b830f1ada251c88684f719c60b4c0ea9040a21b111c73084fd1ece39841f6844709fa035403680cd087a43ec31b910d22b2175488f5159988238bc75d515783fe0b8a87dc0dd0592398631b80dd07e61994730903101ba0fcc2238f569cc303741f986590cbe111c1fa80691fea312c61e863722ae15742b18e6121f5455e06e83f3088e20ca7b3d1111e9e223c04290189abb44f48178d5c8c6f037416c91591ece196477383f107e601a424a915322221cec27e863722ad456606e879d113e30f43bd4f6785b203747b3915922bb111c1818d86a2b719fc39d51599dce0fc48768069092a32742e585c9222238dc73884fd19ae1bcc8abc7490f29250e14d82fd18161cec0d889429ecf0b6406e8ff107ea0fcc034806b088e197c33287a917621e5c3ca8f670b963f341db83bb063606925a7c9f1140a27e44fe89f314022d3c4fa5155950615ac52d431585a20b2c18a80d8a2a7158c7888da49fe31e9c7f851518602394c615514f94ea29045418a5f1afa286a089c2e302260baa8a6ca7d14b23b14514514b87fa267c17451498b6215728a3c765140145160548034a28728144fc856b13e544fe0c6913ea283061428f513f830a158289cc0d109f940be237902ea26b08a4897c28704bd08ce1198b82a05b11bc816512393f2168c4fa409585360252890c1611b49445623785b30ab92e0e34488f517061c02881c8f505d143c62af85630b92223a868c71104861c3284ec13d00d92d3e26384031d8a2d3c219495f85fe257a5a3c73f08062d1a485c16b121541ce05f8c1aa0b739f44ca4eb98b923ae44655039876e0eec18b8dc49dbf40e44ec480d901a073a4adcc1b02b23012224c45f0d76255a06ec44921ca03740428f11111e18ae234900281bb112431588f10c56112487280dd05b23b7c3338447087a256c1f690029f23028c01a495ba1ca0fd462580690aba158c6d28e610b92256c37991029dbf18ac22490e501ba0b64702912120e619bc84c8447087a448c6bd85d88c571124872862b0f761dea315c44921ca43c406e862b0cce111c79d83f5189601a484e85628c57112487280dd05b218ac3c1823d1e9e05842238da5090a19ba315c62b0892439406e83d507e619743c1905b06ca3b7a315c44921ca2cc2224c62b0e5211242db90ed0abe111c2228f9088930374722862b225e1ca416c91350b6616c489c86670cd244c4223844921a21ce430e807f222a0fb427e9111019619fc342806d050a44da88acc4b20ce158a868d1310e520f5489e8c4b226244f4234909509fa445413d827121a21d041768219227e01b40e8807f01460ba289fc16502d60ed288ad13d08d244743448229222944f634382770d1944e6722862b225e44d42d980dd0e524484839866f088e0fb489c8c8922771d9472e51398c2a1bbc88e86890452445427e51358c561ca42ae9099189544be39485b521da15742af8447088a312c305817d213118ae06e862b225d43464678ba920764342898c977224f1d7472e4e61987a0fd4625806900d6158c78889a71c6e004428d8e2f0bb230563458087047118ae3159086952f307c6a8462b81ba391431590730cce0b642238a97087a111486290c32262172c1ea8c1519c61554730912712ed39863798e60982b0374722862b20e6199c223843d088a43148618a970b960b6489883ed07aa13f489a806d182a0b641ea8ba91aa21bcc1428229226f07cc13f4d518016354289ac0cb0e7e233c5d48d510de644ce88e807e9aa325dc00688451aa2005a898c5cb187a0fd462580690ac6369468d4a9781ba2a5c897c3d5212a449c83d512d83ae4002895c1d1037944362ae846f09fa4264886909f81061c0254bc0dd1c8a18ac83986671326111421e82d9152e161484f51278e7e233c5d49126a2531dcc3b089aaa24f) (q (ReplayFast.packedGroup 6 0x146c2856306523c446538027035a0b640ef8ae1064e1724006873b036206dc1af844922ba0fca224c449088e13f40898e2a889319ac02f828b06323bea1afc7a518e50c9e0028f8c846706dc17141df9b0a329c0ef41bb800a037416c87830376422482282a91a6d06ee6c28ca71e2206ec2e481df0552265c00641df911a1d7c46541bb8376361486141bb85520cd40dd8d06800b009c06e82d9064e001457d855d0abe30046bd8b01029209640ef915b0f35077e244909108de0374820861d1efe08ca002c327004e037416c90dd000a0d7c1ae877b00da1e743a487b309124182002c2d901ba4374002859f064e0cfc01381ad07aa077c7f884490b8a2f7442588dd002e219c46588a1108a1a6c311889b114a2fc441b8c5f1102111c33284fd108602c40e582ba83bf0b6406e90dd21860b6406e90dd004e12c46d48ee70cb20b7c39d4005864e009c06e865f1dce0fcc2b1832b0d161c7400281de864f037416c8783064e30041178abc864f0b6406e8d1b064e2f7401b80351fb6158c6e48888864f0b6406e8d1b064e430a444ccb50d190c9e2ad8337055641020efc02701ba197c7738ca71196020403f8035006e3c44848806b00d20b6464d402799b6077c06e82d907aa2e0c86e802711120c9c6d48ca70ac63c4445f807f01020cac7fa87410d16233c3808ba90f161dec6a8432787aa3e6c2448d3d21ba0c9c5ee87ce9113009c16c80dd19b62e0c86e83d5111236a43c18ca70f9d22260ef802705b2037466d8b8321ba0f548178889194e08e4343878b0f0a1f3a444ccdb004e0b6406e8b8321ba0f542ad8783066e0aac3e74027804e0b6406e8cdb1706222486ec67b0ab607c2444d0dd0e7236a465388889b531ce42ad8da8a1bb3e6c2448f9b0ab60a8c19e822f06a601b2013ccdb01ba0b6468d8027219e01a40358489194e3c443c18037006a01fc46580811937326c6e4c73905d5326e64d91269a370aa46e4402783be19b421e84471706336c06e82d90f06009c86184890ab6312c19b833909fa0aac117911f188201b40d08e4c864f3e6c2ad81f1205e0b7c19e822f046a01b40b590411a36422a16fc2ab064e01fc16f50c3994e41027edc55b06453e6e2b1832b0d1907c615481f09a3706340574bdd8b960aac0a5900b21152e0e66d81df01ba0b641ea8afb0aba157c6008d7b091211bc0a4822f21da3c842238bdd219e2e0c19a82a9117e01fc7fa8f9a970708bc0a48afb1602096468d8b830c3a410268dc1492186346a7cdcb431aa12f7666d80dd180208bc0ef82d90cd20d4419a8bdd21921c7c12f4e61836e044a66dc0dd1fb6398406e82d921e2052486e8cdb0cc63b9c553800d0dd208c40f6828d04fd336e86e81df0cda11147cd8cdb07aa4384871c6e90f5a438a7cdc2d91f35437606e90f10292398415481df05b219a43338447087a430c7cd85c91a35432e3af8a869cc303748448d85194e223473080dd05b242246c28ca71fea432c03f83d519b64382865d0891b0a329c45f888d108a0f547258016a08b15742af8489028601b27fac035006e446a75cc1490679374632a8657221d35ee06e8e371801112670282d91af61bac21e8dcb0841077e0ef80dd042b185468341df81ba077c32a8ee7035a195c653821507aa33320efc0dd05b2077c7a781490296112410a8eb888930f547cd85c50b9241bc6e88619001a1bdc2244dd180fe38cc15f90e083bf03740d683d507ea0fcc6258ff500d6197465385631e2215740ef8dd11fb53f8e1548f7e9fb72b047c64f7f8c323dac0fd800c9d732234730c763113137462e48dd11c6618647b5863f089138de1ae87829c6308ac0de4dd186520aa43c18eb8999b22fc43388451fb6210a5f0c21104fd2eae87389d490e329ac4ea8fed13d91d3e8aa8a2a85830b0400b42dd80da0d4469b41f1846e0cf20d6c0dd05b20a740d681f1092a13dc6718cc31ba21d320f8c1ad01ba0a7416c83d517a607c45f082dd088e13d429287490e9e3b9c1f890ed059e1cec6538f1100d606c40ec888100fe2114465808111ba310432d866109ce1e5400b84030d861a6c43842dd97c203740d681f117a60a741ea84fd1e96033416e86590ca6196c57080171086220442288cb1192215c34d84c7175638c216ec1ad09fa033406e81f1053a0b646668ee721da0b742e18f7e85bb07c406e81ad1e960b6427e8ccd1dce033416e4ccd81aa0a741f68cc300da0cd439d822b045e187a5f0c1ad03e20c5629b883285bb38dc5c341f181ba06b414e82d907aa07c422384f51dce329c18a82dd006a43da56bc29d069e3f9218ac66d062a06fc0e990ca862b400433641f181ba2f4c0d682d907aa13f406a80cd03e22b5c7738f1117c2195c8878d070c32333403f831497c306b427e80d505b203745e981f1019a2b5c6da866e95af0a741ea83ed198601b419a8b93045608bc1138149117e0c564658081214107c606e81ad07aa0b645e98f4b09fa035406681f115ae122464e8dc507da19b418a834f17c12b5e14e8cc300da0cd4115822f117e2b5c4224315853a0f5433383ed0f9e330c69b806c83e306b427e80cd1e9603745e9829d05b20c540f886551dce452471b90f483e30b6406e81ad17a60c5427e80cd1cc23b9c33790ed1e2216d42d99041053a18640e981f11ed5398618a84fd019a) (ReplayFast.packedGroup 6 0x77c16c872703b63fc44c941db83b606b4002849507ee1c9c33283f5002a004c223904b1896077c16c89930aca15fc4d3814d010605f410086110e960ba20edc1ad000a12541fb87270cca10f41fa904b1a72312c79081df05b2264c2b2857f029201b486b86f90976003c3e08cdb03b51c9e0d68005092a0fd400983f7088e412c62581df132615942bf8a990e4e05340be87af0c211c9e16c8005092a06b41fa81df13263c8454c857f00da312c2b28d390ace0f540a490d7145a1c9c3d5800f0dd21e6254cc005092a06b41fa81df132615fc625856500260fdc223904b1a72159c1ea8a99029a02140be86111aaa389c11c4d558f86436a54cc005092a06b469c8d068b331ebc61542df94f6301451441ad83be0b640d6859905bd1c0e6c18d0685bf077c00287030b06161416f80dd00260f241e58565029a021411c8f8c85bf06b40ef8005092a3c847c085790e06160c67182d905be1be47e28c3d088a0fa40a585590292410425d82a9045644c419a81f904aa09fa16fcce305be08bc5654703835a077c00284952122004c32f8d831dce15e467185850aca2a64683814d010a020c8318703214d2a660d6865f1dce077c2b28005092a360c8488ce305b22a64565913d0dba1c7c127800f02fa38ba0d6c0050b06338c0ef849505b20f540d6866707d203746aa8c3d02961f3c154822b1a7e0cd26aac58319c6355439c861d1f2a052c3e747278dce1e6439384ba9adf42846654d5599c608bc86b855907e106b616c81ad03be40a20d6c0050b060b640d6866707d2037416f8f8c9a7707b489542df8b06338c16f87390c3a3e540a5904085bf435c117855908de35ec7ca82df0671333611390d2993700e401a851c987b15946bd8f95055641d20d6c0050b0615e467181df05b206b41e483cb07d215943368f8d052a2b2c713824f207106b60028ce3092a0b641ea80dd035a433c69f82a3066e0cd40a5822b19992b86671868d0ab230f256ec2951a7e097a31bc65907ed10f632f83f685af093c34641df83be00142ab849505b20b5c2d885c50b86171c31b8ae1088e10f4332851b133e2b74620859d00ce05b40b7903105fa375a56ecadd11662b1256ec59d02de2b72570c637000a1ca624a83f68c6f0b5c2e285b1000a155c16c84f119c618dc1f480dd1f2a35ec155905e8c6f00142c181df05ae17142aa84951e42360c64d8d3a87e334fc19c42d783be310439482d903be3fc416b8005092a0fc42ce806702d205bc6b783f687e31ca42e4906f0b96077c00284950c6e19641f88d8315c2003a31bc2d70e52001467184f103be0b642ab8c3d0c6e0fa433583071b0d1ca60ef872918831ed4619472985ae077c002849505b21ca47168c4107ea34e41fb859d002a196403390b9047617dc7224c418e5200140ef84f719c631046aa865b1cbe43547214e5f8e5200146718c4103be0f2c16c8acb205a093c12585d9030638be1dd874b07693556394800519c631041f482d71c5e35547e243278ebe0c9a620c0050aae0b646204d55800a155454c868b045e0372394c0050aaa1ca41e58d37193744f47c64c4181ba35ec7ca82ab18810b5e0ef8005092a0b6432f90911b060fdc27884f71936355472f873b05ae1efc3aa4c9b8f4a326a6aac00503be125432f83f70af2160c27b86611b0635546838e4392863a6472190169aab00140ef84950cbe0fdc2bc8ce31b0642442aa82d915322b2c8168e270e3e093c75b85d883bf00146aa8e6103be159c1ea8a2c91670d744594e6195b239827bfc29b1f9539866aa81df000a159c1ea8e611e474134803873f119e2d343af914c9cc3077c2da8f8c9aab077c00285831c8a0b640028c918aae338c61ec2a31f29077e0ef83cb002a00142aa849507aa2b2c816913d1a6e003c2e58c3d1cc232442cd8067049e167477d823907ee197424a856707aa355277dce270ef939862e58567045e2b147f0875d1d6530f60ef80050aaa0f2c89e902d001e172c0c18d3715960b646718583049e092c61e8c3f8f8a0eea61ec1df000a15541e5913d205a003c5658ce30496093c0c182d91c4e0eea0efc00505b203740ef90e5092a0fd42ab8c3f19c615e46bd8f9505560f5461e4d7b855208ac19e4c3d80fe438482f41df800a0b6406e82a30aae0cf41178ce318790016002801307920f2c6bd81de9b932e1c80f4d7b8f06158c788873b065224726b7c6650f520eec7e687949aa3387c881879483bf077c00283c90796009c7224abd8d2a2af45414d3b8b8e14948664d378b6616dc00741db802a076c33583e708912af653e8a1b145e29ac55e8a5e952f2a5c52c4cdb853a0d3c187826b866a09ac1db44499a7e11240364cb5851e0eea64dc5c90b961e54374800e97c301a47914bdd923a44225c1c1bf18a52c06146913695c31bdc7864abd8d8e3bc24cbc78307d634ea1f9c3f31429228688b866e9087210c6b74889919a2fc48804843a1920cd2255c76314f51126113912e87e729bc62f8a3a8467089c5f0825e83bf435400241bb895612e439940279e2240bc89e800e800b03740d682d9000a06ec0138afb0aba422458090ed1896111c27e8d071cc238aa013c1bb000a009c06e82d91b0a329c2b1832903be1dec3ce87490e961ecc39d823320bd0c9e5378a7f142a28ec52c90df18f22fa20efc0dd0376)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159c60285e708f617840e148b79d3227ea354c00b196117863698243893e18ba0e1c567158a13ac2f485e7047e132a0cec5291ad23dca05bc36d0f05006e40780b7003606740e18d3120b5070e56a819d203e19b481d875d041a1cfc4678ba9169a33dc73481c305da0bc44f6903d06ee0d3c0358d1b03b22f8a0e1c8cf175e2ea4338870503860d3c81e806b0d5a11a426b849b0cf6159c0ec8c59016232ea0e1c92913da2eac4558cef0d51067680f866d09b6070c12182f10bc21d7426d81c3033a27b2121d01f0cda136c0e182430bc316dc2d985e08bfb050c71945e1a0761d744bb87c31a7e1b7c14783790bfa0eea261c75d1359090e3a088d5104a407c336824315aa1d0446a88051e62233c5d48bcd09b6070c3ae819d15c227b436184c28b4f330c14e8529866e0cd40a190388487136c0e18b831cc1006e56c801a841b1d947c3401b8036081e3ae8a7483871ab40028fe08037006c05bc75d13a9006e39f85291a6a167c80f866d00360bd43ae8fbf1d9a270a00dc8d5100a411479888cf17522f3446b8ba1104a2ebc5a6867108561c143ae89ad145e297c2d385a9016e1fcc02980571266072412187df0c4e083410383dd0036078445b81c313da02d414d82f709d60b9c2f080df020d1fde17b829b0826103c724883521fd079630d893a816f235440290451e62233c5d48bcd169a168c2d385a9016e07943fb45298e7e19b426d8d350b3e407c4678ba919ee14a47f0875d033b1f0c6b68ae10e3e1b7436f8977033a3302822c1e70daa18c2759ca2f07c63acc7b0c4830c452e0e5c18ece95c3136c3e18ae10d5e3d82570c06d03422b8281ecd6d05360ddc7758335207308bc0364fe18d5a11a42bd849a8a5323544028f31119e2ea45e68825175e167c33887051cc21d744f68a2f17560bc42618fed11f6189c36186d3090214a445b85ad14813cc6018802f0c6939864be82f11ea134d62cf901f0cda203c3db8f9d1a6a27ec74c829b0e76175430d884501f239845f74d358d5634d4117835d15963064422861d0552346c38188430676061c0064d35958a30023dbc57d0f6e17ea591c4690935203e3ae8a6a8273203c3e381392025079659181e48a531f0c26d85291fc218243578726887b14d421e4cf787aa34d40d6405b849a016a05bc5a9016d079600081e5081218d245cc3e30d4a188a354c2f10d5222e43f780c10571130e0e582f10e82233c5d4862707ba23544028baf1fda3cc467784c2916f0bc43f988b719de1aa2261ccf709860ae280fcad91f19405e27c85010a7a3c1a803c84f07c939e62bc8e789fc31f0c26d85290b623d843938608985f072c6174fdb8a46145a7e2c52109f13eee72482e48da327f436889fe9f3703342804f2394f22964749870c9e0716dc2af4a918a7a2a4277dc0ed00693a7e28f8e618882146265cce2d19c632e269cc0d51a7126de17882f5136d397e17b8be29c870d4412883349c6734fc717c2a31d3d38b6671855e9ba3422c57d4dc98b92310a6bdca1b080629026bcc38b207935be0a4800c98330aac60c4d5585460cea11cc47107a61a1c25b82389a73338c2804ccd881e0f4a665c55f0aba050c232806c996b29f46a68a82987f052c57d8f95066e1594671872702de122c2ce4c3d99c62afe2808abf09f12b86393860c95472a8c040460d8c1e112c3064a99861a35e2547c00b199526be3938c0090871b7c7dd47278af6423238ec5bb0a3d0066007899f00311c0e23786dd0d0d18de1bb8f028c230de465a443d8af213e216cc4f90a02034c2a841c19f2a338a0d4c1c103ca06a20efc46b001d076e03589ae81bb2e4c19d8275047500160028495035a037432c81df0c6e161477382d90aca076c4d3843d0f2e1e6c3a58a8e887b06b406e8659000a125431b85851dce077c2b281db134e13dc2bc858305b2196c6e48943202d076e0d680dd000a125432c870281bb06b40ef80050ace0b641ea81db1b9e40a406e85831459037616c81ad03be076c6e7879b209218fc37a8797205231ac0028567087a03740078565030a18441f4854f0cdd18461ea87af1e4510f624a83d51ad615940a48d6f12ed0fd600781490ac9076e0d6800503b6160c24a83f70cba19542be83f501ba2b142b383d5145a2b2c12690b487eb00140ed8583158a06b424a856707aa312c69c83f721ae0fd20edc1ad03be001424a856705b2076c06e8013079215940b1814d00da05f47c68acb1ba2093c125843d0af230fa21ec3d521750fd632a8a2c83b700140ef82d907ea338c21e85591f2a30f439c81da887b0fd40d681df000a338c1ea8565029610f430887390796185430c8e328c23435c7c6443d835a001424a86550e050fd6002849503be159c1ea8c4b1a72264c759857f00da435c119c75d2101076e1178ae0835b076c62081ad000a12541fa81df03b62b142b382d907aa08cc8148a2d1596093c3d1877c846706b46258005092a0fd40ef81db0aca16240098d390ace0f54119814d010a10f411c8a2c887b06b46258005092a0fd40ed8233158a34e482a8acb049e3bea119c1ad1896001424a83f503be076c2b28ac5209634e479082d906ba435c0a4843d0cd21be425d800f050a08ca21ec1ad1896001424a83f503be076c2b28149158a0d741fb904b1e420b64331877d0e3a333442141db835a) (ReplayFast.packedGroup 6 0x2ebc6bf8805174233dc5e383f9051a27b4444826b1d6616b42838405110e270c05f82f318e2041c084883102aa010c3b281390fbd221e2ee83170346150c02281330262113c05880a301b612f4275815121a222122bbc8870aed22262cf8dfe851b167c14d903b069e0a341bb87b71dd63f2a353c6a70e7d1abe0b2816705990a360eb81d30e4e332c57d904084d71d74520401b95b21abc00d8a6d15122a2c1358663051a1cfc4678ba919ee38945448a6d14ee2a2c50e8a610e7e233c5a68de314622354402859f1112290c5e28d2303c2037c17f837705d122265458a890e7e235440285c30b8e39741bc8fb111121b7c62488b71131378e2b58af4851b006c5458e2504d6006c35785b30b6e39741468663151216c42cf87c306f2378c3a282ed077a0edc0d1834f138a0bcc4f74de386f2287453b8a4308062354466880517e22f140d6850e84d7006c545826b1c491a9e4678ba919ee10f2135c66d0856006c4eb8a8b0d5e167c5368a77151224b44d8826b14c238e42728f8713de3f4c0e582f11fda24ec3a086910d4a1a9c69f88cf11aa23340028ba9100a2fc431388891f4a290c6fb8c111bc53e962e185c720713e1e5368a77053a0d3c64f873f207a233c46a8ba9100a33dc7cd8eab0bb212c425c8fb111122c1c44c4e398d5e006c5368a77151228c42b5873f119e2ea467b875f14fe38e44f782f11ffd38e639f88d5100a0a741a78c9f1c72050c0a58b7b1f0e3e9444c4e39869e38ba135c01b0cda2a2c3578a890b6616dc3e184db1cba38e44eb8a6d04d63f4271cc28f0d2238e436f903284d716cc2db8e5d06f20a741a782f704d51abe56c86ae9e9714f47a546af80361abc822ce2515153ebe036884383ae314a357c01b15161abc4218fb095bb0bcc4e2484395f6411408c8d3f11321ab461f46af80362a2c7d78a3119c616047d883510d5e08bc4218c1915ba412c44c81d121920cea7d7c56700363ebc4f78a8b14da2a2439f8fff119e0bc45a689d70cc62bd450e4fff94da2a2439f88cf13de3ffc50e866313ae3fb40e5876f16d140f653b858519c61cfc46788d51752201467b875f14fe22245bd822f20960cea7d7c34f00362a2c81e90451f5d40f600d8a8b0ebe29fc1a78377207a38bc68d84990296210c44c4e31855238c2825c5590296446444c504595f6046444c82370552346c19d818702862dec7d250399f4a397444c82351831407e154833a9d6f063c75b4f4784ea0cda5aec227066917ee2c18b5d0bf61dec5a8885502c23d1a7e2c6b706ce1e127c2c00f1f092fde63380bf17ee233a631c30b03ae086203bcd2100ed006e56c801a982f06bc41a895e941f282c2d18a0e8e67024c04785ee8037006c7c6448386e212a200dc01b212506be15281ae8037203c00d903a835b037c0f084a88037304c2418c170036198c3ae8a750e7e233c46a88cd175220145f88cf7111244040d68c49119622dc0f8871502923e920d6c1ad0eba305c39f88cd17e2006c331848314ea233c5d48cf711aa2014444910111ae225c1b887890d861ccc63188cb15f63a9c1c4908a98c7187411b8b070552318c344846f00ce1a4465d86250b8e06fc2168f6a8e67297c2b38ce30bce1abc149822f1d7612f4465873307363062444c4711f0e050c2c28562835b120c60b801b0cc615e40d68fc50eba222439f4fc58af23f12802c093011a26342018436835b06b47738f9916f5307e322907092b734fc2944483a12619c400d86630e0a1d7449489ad14d6286c5178c1f07c233ec39f8247119e2d3457a895b090622ea60bcc17212531be0638c6e9fff0f841e24feb845e306473088be982f305c7c64ccd83ae025260fcc1f19993f86665888c9fb7020423a4fa58c3a1c0c7d2800c9c53005430d8e289f4b1b7c88e4c17982e40ea7c3c61b08e20f4c6818c3a9ee71d844fc4e6183a208b412f403f807e10e26aac31703460efa69ac61b08e224da60bc59f0036198c60b86910d5e32ec39f88cf17521d745358ccd943631b45174c17982e203a61fc4690cf5305e00d8c170b3e32ec1178d350b3e32ec11788431fd60d4460c4c178036198c2cf8e61199a30042cf88431aaa08dc11a8c170b3a11a47b94c1782da050c2b2846f1fd60aac61f8c17001535562cf88431aaa1674234867b1ee715940a58fea9aab050c0b78d549087186c238870310860fd2766c1430ac9318614e8c6100d933360ed8293023208bc0358ccc9cc300142cf801b0cc626bc26c822f05262b2c6664d358c3a0744677c2a91f49333669f887904be30640df81d119f6220226cc4d91fc1006e56c801b212531660a48f951c5931260a582ab187e2e1419e85c7046a002a45bc61d055231223dbc2ab187d178636984070c5d12066fb83e48037407c240801b0d562dec535876118b227ea00dc4810cda407c00d893b199a160c3db80b70bc222da666c481101d32ee6718c009963186c2388ccc8903006c574848098b3050c5c1c3531c5d2b866718d3901aa4012240d01f003619b449d903b0eca1d7449489ad13aa40f44f68bab05e23fb43a088cf17522ebc3138cef05720ad424081571ffd24ce69f8377126524ee356846909ae0fb42c0849a92670a8c29447c98b3e3f6c7df401b80362b64103401b95b2006a2f0cd3d0f91070e39f88d7112e235440288cf169a)) (q (ReplayFast.packedGroup 6 0x37c284813107f2064400441c39236159c2c18ac5144e08fc0a9403d8c1a0c5c022803d0d622a7c2c4819f026604c4068815f170a2bf201ec317008a0014658803d0f060d54571836908d2158c88889a7025d00f618b8587158a2b8c1488e61109603bc0978131014a066c5c2864509cd001e00d8669062e199c02281c3000e1a4444e4007800e070c364801b0cd2199c083860d062e011401e873f11aa23346bf880516922fc45e181e115621a4c52c8a3b0b4637043c480df090500f630680450a62146c01e8c4b8f060d5482a403d8d92080c2b38587158a08fc39f88cf11aa235c5d48d7f100a225c79a8f31178600f425e84e10e22179c24e82631c01307e3b18a288a371d8c52c40078386006c3348667020e183418b8045012a001c225853d088e14c439f88d51afe20145e181e115621a4428d8ae30b0e2c8a28dc73f119a23544028bc303c2233c5d48bcd11ae225c5f8851b0f052ac63648d2d1949146e18b80ff0ace2b1411f86b30522398410c88df15962ac428d8b8390f21d944f9451b969a054c28d4ab191ba306483c41538b46370427585e902a6030a28dc8c918321d944fc4007803619a433381070c1a2ac41aa8ae306ce0da4003858708d2001424d843f182a158c4d3851a9563070c00d86690cce0114558869117052bf627085630abe312c8064ab195621e0c0834ab18386006c3348667020e183418b8045012a161c56286b305221cfc46788d5175220145e1803d03c2129c2708219095a237c34546d59d36066c60f46d3829602020e1c01b0cd2199c0838095038613be3b18a7883870c5c0e1835515c6001c2c38469000a126c225877b22220eb46fe41c38c1a070c27785310e7e3edc51e88d5107e1d9440280df140218c431bc1e10c6d13be0e1860d14b60c5c02284ef0d622a7c0cf81330262057c06f873f119e23544668ba9100a2fc467b862f1b820fe451e844f170a1382277c0050f06161c56282910e7e235440286310c5e07841fc8219089e237c25384e1095a1a2a0e1c60d14b627a44b28923134a10ac36986d509de14f4298873f14563edc51e88cf119a070c5d48b4d17e239a46e087830d222a7c652862302a2073400f8acf01ca2a72277c6d50da61b0c3068a5b062e01142778783153e067c09880df0e7e23345f88dc115fa28f2277c965134a10ac2b38583158a28ac3598ebb0e7e001446788cd11ae2d345f8889709de037c6e08a3d196203bc00b44ef825e04c4058819109de17a42f783e30b522ac2306c317008a15f43dd81a30a8630a430685b30b6e3d8c4cf4c498a7a13e25e2c25904aa08625c1c73f0d92233c46a8ba91afe201438684bd007b1b2467b803c95ab2a7c3c1480f956a2f0a0dec4b30e010256083801b0cd202540de87df09560c2c443830b03a6203c82e41bd812a006c0838669037a12aa04ac107003619a41b28771012922260838365003619a418581bd0fbe1e0c3488ca5037e221e1b282cb05a60a7c40748438d222492407c3650f061ac454f86b3101e032488884711209203e0a188e518c11f7e18583650b062b142c481d7214906f61b28771053606f23b8c58710862b1204ac7830d22249404a450789aa2c8a0dec78320ca033c54f41ad89c2113a083c01b0cce19a484a810714ee29b45428a8b0d3606f453081ad13de13ec5188507138a0bcc6338cd30ec2233c46a88cd037e281c5d4880517e233dc7c685ad0f92290c3b8889902961f7c69f846919391f7e155814b18320cdc13a822f06f6338c6e847c9996222640a58c49170a0dec1bc8e5c8a0f425439f8107003642545368a85151629dc0de8a610cd2199c0d689ef09f628c446788d5119a2ea44028bf1172233dc3b081bf140e3e342d6850714861dc444c814b0556031c68c47718c3611c41e983f90a1218bc2cf86c30d4f24dc65d45078a0e32c444c45ad8c3a08dc677450782960aac63744fb8d3615ac39f8f65119e2d345bb84eb05661dca0d6ca8514da2a2c84a830b1eca06fc0d641bda12a1cfc00d810714da2a2c84a86690cce233c5d48cf70a0e27bc3b08a070b5a271417981bd146215e429a84fb01623c1c77c833f1c5d16b618b81a30a8601140998131014616b421e8a308b5b13946ec8b8301b5141e0838a8b14da006c54288cf17522e440df8669061606b20decff30ee231720d6cbe31c49041e40790950e7e006c3348107037a32543ae88cd169223544028a751f7e29043648bc31b7e06b43c441bd8036041c3e290950cce19a42d6873f0a0e325435388cf11aa23345d4880516921d8c3ae8a75138627b453e86c917860bcc67b878903c240ec65883711892232c30e8d1b046e0aa419f81bd037e2da2353c2070d921d7452f89c313da0bcc63388cf11aa2ebc4028bc707f21f2456a80bf183634ac62e86210bbe3e4a2d6c01b0cd2199c298875d1d3603d42e185c70c8a25da283c507040e0c2c39f88d5100a2f0c0f0829b19020b8a283c75d1505041e083880e851b20d40d79040820f081c00d90950cce19a43ae81070e7e2a0c36488d5119a20145a48bf1178e2f0c3c483f9051a09ac28581ad86e206b2146c5b11bfd041e00d90950cce1a9c08341ed86fe419a083d095020e1cfa09cc1ed1da1041e00d8ad50eba2a0c36489ad12da24a484a8667085619a410188cf11aa235c46c8ba9169a) (q (ReplayFast.packedGroup 6 0x2ec4f78107003619a41018a770082298401e80b91462160c5448667000a1e0c27c8501067e14f40588add212d02ee0838007003619a41018a770082298401e80b91462160c5368a8906ca0c2c3c1884317c6415205cca8514fe1b145368693151225c449689b10e7e233c46a826917522d346bf8805047e414c3878ad307ba090414181a7105620b43e388011d4a3b940e7403d800e01045308a6d14ee006c5428a8912e224b44d881070ed6199c2158669040619c405c89ef007a1a4454f81510b1202ec5188137138a0bcc6338ca5119e23540e68ba91afe08fc67b8eab0a023c1c2af8fad0bb205c472b8f930e261b2c6dd413781a2022a05dc73f119e235446c8ca5175235fc40281c5039a188c05d83e307ba2b3c02c881f105a214c3b4823f05061c3c38986cb1cae04dc80980e5081207aa11fc8051afe1b3431882630e1d00f6083800507b2001c05c89ef1512041c518803d138a02fc179823f13de2714518856718b900f605c8041000e2a24083801b0cce19a4685803d062e011400290030f0601a459183ad089616ba11fccf3212d00f65428a770b0e2b14571823f052239845308a310e7e233c5a689ef0ace3b9407f88d7112e23345f888d5100a2ea40028a6d12e224b44d884e909d60f7405880c1007a290c594860d1cd202ec56787e70b4a169c3e38a9d03d307a4318460d8186142a2d3c6cd0e0e3cfc54e403d996200f444c4577845e146c56588988173001c53688891511025605c801e8083001c5368a7700362a145448971125a26c4083876b0cce19a42ee857d0c1a1eec41489c51a1e27bc52182f30e82233c46a88cd11ae2ea45a68baf1afe20145f88ba119ee10f451880bf18e223e4418809514fe1a4c3628d4d15a60104387815b04c63ddc3c040958bba1dac04a8691153e054402044ab87be324a24fc5830efe1dec1ad836d092e12340a9d1110a01001e0038eaf000e041c0a986b1153e17f4283448384820ad20a9c01b0cd2041c0038a6714d2298c36481530e7e233c5a688cd1692127c25584828a0f1d944fd44ab937a278c2b3858318e2289224fc3650fbe1e0c358849f0f121d941b885a713f5127e1b28783153e0c2c2cf8119110e157c0e981411209054e003801b0cd2199c0838a69087e29545318a670d9201140a9849f18262a7c0cf86b109561e243b2837113f6050c47283f089573e742988d1c893f006c3348667020e001c5338a69087e29540a984838eca2b044fd4153862e011407f89170ace160c2c38ac5144a2b8c11f86b30522398439f8005119e233446b8b4d17e2225c0a98a370a6232c442280ef0daa04c221fc8f11d5d02563dd857d000a141c7414007800e12ac0038107113a02521ecc5830a022b0480181c388d2444204ac007020e02540e140bb8c4a007c3114095800e001400d81070cd2120c004403d854e03e474f8557015d001e003803d020e001c21f8a9f0eca27f449581431c5d01061798741119e2d345d48cd30c4607342bb4007803619a4333842b012a001c21f86910406203486f885709de0f64272873f119e235446b892300821d8c5d48805174201544df8623178e0bcc0cb80bb078604341f280430fca213a1ecc73f21be080c491804110f215b460f4041919e23545998ba91afe201402a86250e1e1c345e38bc3038a098c24f804107b221a2406c01b0cd2199c2158107012a10fc3488203153e054440688ff0e7e248e36488cf11aa2ccc5d48d7f100a2f3431286231e6a1c3c79e8bc3038a07341318aae91ff23fc00d86670cd2080c0838095000e10fc3488a9f02a220345c189c118ce233c5d48cf70c46248c2808eab1e0e05ac2af8fad0ac6176433e8fdf228d248e34889c1194a073463388cf175e0bcc4b28923134a2a7c0a8876b1456451c1f1801f063e1fbc7bb883b069923fe00d86670cd2080c0838095000e10fc3488a9f02a2203421585dd11fe1cfc599c6c9119e23545d48d7f100a2f3431286231e6a1c345e381cd08f6305247fc5dd0ed62694491896513820bcc3a088cf17522d3467b86250c4610f40e68a2b0aef0f8c00f80590aee3b92406c9e91dba25f447f88f113c21cfc65288cf11aa2ea46bf88050e1e3ac45e182411666203260ac49f1e812e0e2b38583158a1acc43cc8571706307a21fc107087e312c00d843f000e025408386690ace160c82a885710f22e0e62e8763137d215e3b189e6887f0014083801b0cce215c21f8b8300d201ac2348507158230525c1c10710ae400a21fc857000a041c00d86671962400c2348b231aba10fc22587392225215e0038095020e006c33485670b06161c562873f119e2d345718b8310ae1d944ec8c711371215e1178acb10ad306625384e1095a1a1a42bc2911cc221e428d885718ba219a57ec9d905e626e228dc22f1831001e003851b09552ac6562877505220eda28dc007020e146c44ec6b1153e1d942fe8a028a37006c3348107000a1d945018ac109070d5456282911fd6186c11c41c3958200263b28a02800f006c3348667020e001c004803d8ec629ba004c60d14ae29c418b80ff0012112c22385310e7e3ef451c88cf119a235c5a68bf1112e142c0e180df007a1ac454f819f1baa057c3b28e3313f900f659190028013183452b8317008a00f47de8a390e7e233c46688d717522fc444b8cf70a16) (ReplayFast.packedGroup 6 0x268e2978e9f0a2e1ea44d1423384661a7451680c895e70f8450e4a2d80421754332829b0e76186c8208bef01f216ec2118b170aca0214108901920011a760648ac3004219ac29785171d3e03ec3fb415987c22fa457988a90d3e1a740ac40c99c8a28b401080c91fe21e9c419c7930de61bc41ca88f5133e2c5a064c833145a0a6c2ea873b0c3641045998c53113a075c064806c966711a42bd855c906700845168ac30cd615044194a2d804228b4578907a8133297c5208a83135a25b44948a1b07c2100c2638813229e21f42d085a510b621645d48b11161e188c5f48247013128b67228ac3004228b4332876113e627c44fd83e1169d0fce00583f295e31ea46154ae1837e32ba561c0211c8a2fd4561904495bb15146014acb835600da54bca970a312b0e0108e4517ea40ea516c02112870c3c2ea829b12861cec75f861b1f2113b65858a2d1f0105665a684e902b213b2557c52b175a2a5e28b8a2d8b7603024bdc5831a1922163c9897b0f2d05660ac88848083248c020497b917a25ea060c55d19461592010c0210182001c4de8021210d26fe08c91250abd030653d87671405025606080948e570e1439543af896611d20e8c58307b1008601e8669137e074400387a31a1a1e8c6498567158a28b41b387710e7e233c5a68a971a961cfc4678b4d17521d9c4f3802114ca26844b08a29075e189254bc02113f62504500898113e627fc4ec83af04d1278e042801308d605342b249c182c201b24dfc1d1000e26f63d18d0a92df11fc7b0494f85f603f249bc4b709660f4c0404923810a020c37e48ff93fa28044f889f5125e27fa47dc7af11a122f625b8caa909f26041a5478d88de24da1e0c46f12a507460e88c2b000d074600387af03a1093e8a580f105360f020e8ce45007a213c3348007049e1b0c379878d0e7e233c46a8ba9100a074453a8a6b12ee18c43178cf703c20fe40f2888683a300f40e8824f0e7e23546bf88cf16ee2d345d4876113e6450c8948ff9117923e6005800d1f722112472c30b03a60b4a45ec6c313f6240c500898113f227cc5c88eb109f621e6122834a849f213c003824f10f1227618590ac849f00f4427824e91131d844fe486982ae0d2a42bc46915e1093e334800710ae1e6a0e8ce45109e00f4334800703a229d439f88d5100a1b5412781190f361b0c379863112ee0784443424f8daa29d439f88d5100a338c14888790d861bcc318897703c221a4443825d049e2b2a443c2ff1e1e0b8a43cc79b0dab0e1436a41d1800e00f4334884f10ae074212fc291076907463cd86f3211e21e408c855f1ede051c09e84690cee1a0c03e806d03a20a4412f83a7035d21e63cd86f3211e338c14885670e7e233c5bb9129067e21a617f83b502fe05f4172856508e23c3a42bc385070e0e841cf800f00160ff400688450066005c8288f6490a7011463d484f807a19a40038383010a1e6c2598565154e058c6d290e8908712642ae481f945e31c44f6479f8f3e17ea3efc6e9070a1e62395c395151d1c7e4b7850101a2154238ec3910f6e01f20aec55f0c1e05f40ae8e708daf122c2b243459dfa0d1464446a78abe14040c390188d4b0d3c56b8e8a85bf0aac0e0413788de1a9a01ec03d000e04dc814849b11dd04de1c1800681772dec38140b98dd21e5201ec0bb007a299456c86a4807b001c3d6813715b2001c01e87ad017202ec16f84cb0b92172c3af849b12ed132e3d68c2a85bf1cfc46b8897119a2fc446a8805181e233c5a68ba90f5a1c1453789a1123e28a451d8a7d14b21e048a682df117213ac1f086631652273c77f8c2b0b3e17a426585e68d4b1d7c535466d85461c7206bc73f11aa201406b449b8dd2406a06bcbe90d86406a02cc75f12ed00f60038059007a1eb42fd875f185617242e587de80b302ec00387ad0bf6391201ec0070f5a02e405d8a6f147600f42da85791cf2157450a8ee70e7e23544028be90d8601043cc837d07b100f605d80070f5a17ec53e80b91476299427287050f0e1cfc4678ba919ee207c336842b10860df402c834f15ae2a946e283bb0e461c7c39582950f3200f406b855b09350166537873f119e2ea44e78eff119a2fc446a8805104a247c4d089e71fde0bc40e58fed182223ec3528acf00b222f442783e507862ca436b862e9087273c5d787ad0bf629f453289ff1086279c6158bc905ee406c2e589471be1210e178894e903f001c3d685fb017602e451d873f11aa20145378663142a2fa43618d711c8920364ce900513091f963af8a408e3b0e346c48cc487e70034007884485bf29945378a591452285451d83f308060f8463285df05bd02e62e280b90e391f7e63989768383155c0e04781952e29f205cc0b91d3e372481486e9217d1da6738800f19c11c762e280b91b9240a4374866700311b561ca89768ccf17140c581870aca3a7c38e45af871e22dc03f444ba1320f662af90190a010eb61c68d62826f16d461540278c3611c4013410780ce34e206bcae100d902ee8828006817317143c94041870e172c3cc403d86fa1e642ab8aa4803703bc01a40078036001c5428a6d151229dc08386690406199c0208a61007a29fc05c8a310b0602ec4f781371b1e0eb44e282f31c960f542808f0701ae3eb42b1801315850eb629e808b09f2125c7b386bd05460ddc7214137800e)))) (q (q (ReplayFast.packedGroup 6 0x21ee7118a049027281c5c18c7d20b11b56092860517ad04962e585c91946167c65e812513ea28044fc8c890daa0c6c6c389fb0a8e204c4f846d58f520e143ca86f31c8a336476081a4824b328c2e485cb197a1ea42cf82ad190e0c6c36a8df3070a1e5447a8271077a0edc0cf8cd318823f3c57183671b0e1f1c2468547024a454c335821918b6077236ac31b0f521b546c3854710f6336c6688f8499b70c6c6c3854718fa1ea41c287950d863634201876714293346005800f001a32ac40988448dab0c6c3d487610daa361c3ca85470d8636342018a1a990f1ea42e585c919a231f47608e5319b21bf46434cd9988231f43d483850f2a09c41dd8ae30f8e123448ec56319ae2472669c761148133463d4876112ee1b543ca86f31c8932f63d489f3195e0e143ca86f30ece28a2651cad91946281471285c90b9632cc6444bd78ec22f5a3acc31b0a8e1d62651c2ad197a1efc6514cbd8b92172c65983030706452a659c385196132be005800f195d32c63d280b89957002c007800d110121ee5338a1707c2317c5728cab10f532be00688da99572ea47374ca39d963a62642c49309c131ee42e86f3151d2d3e4d18a030ec22d3c5434c759cd22ff45678ea51e352ff634f8fa2819315f4064424f9bc2093a5d9c99f1765237e46f81dc8ccf00443334ba38b0631ea3bcc18f1745181e3bc8e1c86c70d8c63a42338e0a08ca1acc35917f908f611e84f886231f0c30340c98f6a03220d6c0330359093e188824e97670ff47b848df91be2eca333c2a70ccd32062c19016909f240c42740dd853a037263dcf3b17890ec61d891508c73267c31c4ba381062e8a3bcc7791b3d23062e688c098eb019c65948f9801e23e2443c381110d31be1bc8cda98c7186c85e4c6185523daa625c1ff1a0916be37985ae91f7170447d4c1f8522318a119c62d04653056290910698273ce408c4c11831e4362606c61919c9300e17f8f6297fb0a6c7754bf58f723f123efc7ad0fbd2f162c184f8977b0bdc82e4511896a14425dcc08718e92eb6194912097071e1c81d47c784ba34ba0f4cacf0fce2a740f487c6969f1d946ba8a88921b0c5c48646cd8fce3b1c3e385a521f107a636681e895c308fc76449a393461ed45704b23891a1af2586c2fd05361cec1668d2101b12b860108b349587151c5fe4abd8a8a0c743ad4ab1a27a166c3464aaf8f8215147464a2d8c420aea303c297043e08840d58cd103ba0efc12d860693472bc44144947961e2b846c9488994be1d74530487d861e0c6481848299c4a41ea3fbc0a502be0362214c403098e21f2010c42900411dc63aa81290a951da62c38ac506da096c3be466781f23afa064cac50b12161c1838c4115c60a4455883bf07020692010c0210192181663e90548c071ed43b8882886d72c8c05b42db86d631043da830f1d820d944148ac517fe096c65e82db059513b651d8dc114b10dae3d8836b158a3562222c75f14dd0b6e05380d8819303240f6c88914e90326561860305b600840f680c909da1994222903089db00840f684ed0c07008406481ed0c0619942228af1206111162bc843d088a33645b2817d0895180e214802103da2b0c7128a8314d6286c5458a4108062f1c4548c791752297c67b8a2c83db07b4214caf100410b6e01089a30cce00820f6c1ed1c890a362958f5683db10a401082db0cca07b459983f7051910a6561802105b619944428993051a07b608c80210cca2b0c21486030c0a1f04599855f222a137c0ae808303d9180e08c855d0e7616ec30e851f17de00d216dcac30cd600847aa87f6851b0a344a38ac300422abc33282da82b324a44d68a8314d6286c520869d02b10b6e183857f0af61c9c3e0829115ba2cbc02486031ec60efc1de8bc507020b6c0f787690e76278c30f4aaf9eaa19aa4a3c0c915860084442866520612216840875d15791a7654186c9151517fe042909e88530a941539040851b008421483070cca159c064828d0e4e2abc2bf87c105221d5456e85ff0c0601247b183bd077e1a741c08bc5084a44c40f08e030d8618c44548b4d1c4a207c4e1428d80420c1c3328ac303b618144198e29051a0e041bf801908de030464284b70a3d20ce24c86c08c0b38945358099145d10a60108303158619ac01087f70a8215ec3aa860510661ce430d861d1d7e410407680c1008e11bc22780f9085120ce39d82a5054e410479c84710182254c174827b0ae91fde06490308d3b07944f18426864f0c3c6c341ad807202040d64233a1be1b1453f40c98536008417e80c9158608cc442873b064e1ae46908005020e1a7430f81b703622c5c7c18c0b072a034c07e469d85361cec4f183d11dea03045c34327853617544a18e210cca43b4193874909fe03347c88037162d0c9e419879684670a6c17e82330d720014193853b0eae2a4427c84ff128e160480e8ebf0d3a03f43fb8f808d3b0a6c041838104023e0a193c2330d720014516866b064e1a747da4a2d8af214dc27c4327864e1a7674b858119c6075c586423385360bf42ea89431c42199487690411f3603346068ce281932b0c01080c9110a08cc5458a8314d628bc364869d0cca286c516869517720fe45de8abc846703244428232945b28b4442c02115862d3c3328667952e1d243cb88850f26199c4c1827d00312d3e0108ac30cd6) (q (ReplayFast.packedGroup 6 0x11bc3768b068daf1b5c6b54add8af610b4577864a957b00dc01c864c9543106c55049a3896612bc60649878f6a0f7a4afc00f001a1cda48bc6170c321cda011ca31143a27bc4eb89c5004629b22fcc64b03f606cc75c8ce68af7193447a864887ef12cc25786488623108401b864c8083010406d85b513460e347f8428d87220e3c32140db80820a340208f5501b504c6154807e824b0aac5e840db80821cf4092804102621ef406d829d069e0c3c1668377069e2a941dc81a30fed036e1bb813100822f2c18880870106036c18183f717161edc07e4311826201043de831105460c0c56e8b8b05c601944c343118f7a19841888abd0091146e032833c885f38fc35483f3195632bc0118efc82b32bec1188227199601fa098c0410e7a0564092c125134616cc2db842f026227620acc04102b216cc2db83f682cb05941df43f78f823d5c1bb83030bf20ef4618826d2295056602089171f1a010448b8b530bba36dc0ac857b0e4e34fc28d8cd106f60de4898895f0c3a0fda4afcdb721820f0434886c30eba257a668c7270a36346c1fb4b538082245c3e08afb023241041bb8303166a06bc33549378d36313a1fbd0410c3611c408c857b07ee254c0f28937084d257e53b8a43143a2ce4536415982b229d24a1c91d02921edc0f8807c923b020c04285ae922f1ecc7074041808203242e28895134508e61c687968193032411c905490fb1dfc1b38b23123908e602080c91346171c2e18c7d122e2d4c43e8238922f31f402080c91346171c2e1830304721efc3038ea11286238c0b3c28f06fe059a471ccab1f0a32bc3548e3f1dfa0cb41f94239a2620dfc41a8f092082388430d847104721cac8a9806900ce1b023fac91f12c226843fa4885922e25644cc87f48e6f00e401a851e8df32e44536460786321efc47140c986ee032425d82a30606010461888351a0e06dc0ed8e211f1912ee3da860707bd03260208303171603ec1bb883518620a8c1a088850d5a06bc1fe895f08d610642b2855d028603242ce8491092a126425d81e50df21efc14b86610e6d09ae07a830904d60d02637c1f3043d2e1e7a3833a931f0aa478a4885860e1ab444283070d5a263a5b1c45508a6123c2704b59962e10b45c34b0d860e2822564c5651592157a553c3071b99263e2e185c70a260ff455343cb88a60f2c4b548858b86171c86346ad85460e244c7425984b23aa2135c42d05cd076e01a803705cd010639e806300821ea41be879716c633620b3c3bd076e059c0d240418082290c39e8063153609aa020c0410f7e1cf40318cd100822b640ed8f8c85b70ddc74241db80821cf403182a306ee256c3568c3f06060b9461887bf1d962cd45978e210402197c03f80ed0a95010639e80630082386c1a7830f03b61ea41be903518de0edc10b8dbc83b70104187873d00c60a741a782db1c360d641bb81db161a0cd44428dd300b5081e1038a7683b70c3c14e834f059a0ddc5c38e211a363e42020c73d00c6076c0208b58997b36743034b5983b63e3439e806315371ed4474cc4107be2b1412b8f5283b71cf40318c7d11d21ea40ed8331197923a663e8db719c21cf40318c7d111215ac1bb82a306062e2c6188e2112b6037c0f084770eba27bc53b8a6d125a25c44d88a850d363e7c20284071536275c455889b11462bdc5888bf116b223a42858f1d1dca1dcc2d2834703d12a6e5c58377035e257c07688c7138a0cfc6388a9b0ee53386444873d00c629d45418a8b06ee0c0c5c58c3101be07841f78d8b1785336e237856299a332cc66840418f520df4020879719b31e542e488f506060382668cdc9197b2d8c3214ca395f63f82409c0c501d602ba3b4c8130ed2190a409c331001a40fc4094c8790ae01b223cc6c1106611e211cc4711aba08e489e90b913251c762e5871c81bb330c036814301b9226665388988c870ff44cf82a30c85316e7ca823a98630a8c1714b638b960e443cb4b4f832e17a2557cba9169a31d2553c2a319f1262e6908e6a90f70e44409433186620aac0a5900a902705240f887698106172c2d7871c80f3151c33280788b5f11c41fa43318de608d42d7861b08e21a3a0edc5c9205611bc3788aa70aca076c41983310d151d465f4862f1d6210141f2472b83b620ca368c61b0175181615182e513160baa296c46f1d9a02ea217c30f0f823d5c14d8e4905c617e4296914a8263268c2da8ee080c7018c83f8063026227ac501829b05ee42143d183fb06ca1da416540b98f5a10bc6e488ef0e5602e2217c7ad0f2e37243954063826210bc16d806310f60b6c0318bd68c0709ac5214063934617242e5806285b7180c16d40638f520c3c1c187ed00c6452a217c9d91dc2268c4ec85c90b961ea46188efd0f2a1bcc3b389e6874b0c4c6ee4131824a280c83e90850f461d9c6858a7a824b2d3c09285b50262204c4fe4131969e04942da813113ea27cc50387c1170615f463e8c4119d227ec368869115c62ce424983a513e104c65a781250b6a181409843a58a82184c1d28754826719943a84131969e04942da8bd681b71f0455781a3063615143ac8661009604cc09880ed133e036c147837f12150c4618c8311085d1b5639a8b630e5d04965a7812513fa1b54409c76514ed1b562e485cb09ce1ea41c287950de629bc3b389fc824b2d3c09286d51025) (ReplayFast.packedGroup 6 0x20143118a6314ce2b4c532411388d602a4060c5c50b96172406088ef1a5a139c6f9800b1956003416040c188d616d42e280a90b92109c060873b00ee04c2060c3d30ab611941f882270e3e01b2054c0a9022617146e787210dd618542e28649026e244c31c40a9822602a43708dcb072a044c2e280c101521b846e581530b02088c1c9863884471714043841f17de268a0a9c0a90182044c3708dcb0b8a157477386a68153030485580a90182044c2e2855d0abe3b9c1ec8ea7030a245c5b58519083a00e429383af00d61cec14f8cb88153030408980a902a617143548223083643b40e88e44844717143548d650c71030608985c5062102a62e290ef16ca30540548185083e10740cc8039018240fc6e5415382a6160c1118e448897171442e422388d6054c2c181130b8a359434a858115a21b0c37a863d209a147c4cf839102921cfc2b288cf11aa0fc422c88b51afe088c3398f2282a7044c2e2855d0abe3b9c0a985110c7a450422545118b8a0fda0a9c5c50abe15743248afb0292077c39b898f0019044e0a981130a22373c390cc1321da1c823d0c39508591c866e786a70af71bac6e7861519c61e346b2845f870e117a288c1530dd618542e485cb0c8214442bd8cef19f115ee37586150af611c42108675085a09cc10987210d1115ee30a8cf31c4e09d410945118b92172c67481530c2a1bac4a58641022611ac2bd84210a22004c2388be1179515ee450857a8a2310841e3851117891aa60428d4e8cdf1e844bd41538226054c72243f78d4e1e6a0a9c15307e71e8c4bd415382a61e7c2e485cb19d208f469686a8847b1eb472c4153822642ac11e85c90b9633a40a9861708420fdc2da85cb0b923e146558ce70016005c44684c707e50fde37b8cd882a708f42e585c9022633e42bd83f7078e054a11ec113215611ac2da85c90b9633a4089823d191223bc6968f851956002c00b888d098e0fcc32087391a1e0b64280886722222ecc7a6876108ea0cfc46585af891a1e0a1f9c46b11de17242e586c307e6078e34981e2847b17242e58ce90b6a044c23585af0c2e343c11e8b1900fd16be08985af08d6172433786b9222e001421083cd02a516be37b811317463c34288c511078e0f3488888f6822716bc08946418b92172c22f411382260c422fcc0cd1aa1132630b8aa1001d044e08985f90b92172c67484c919c6160c2aa864105be1aa6005805885bf0e3c16f807e8c831b8430b8c111a5a2df411382890e4209fc002864107a513262e585c919d216d408985f90cae1b842358d25099221b4477800b08be0fcc3548977111a343c34b8fed05b2219a436c7ad18e517e62fc831080b30164446478f85520afa143c351050e0ed22fcc5c9022611ac33785f920de00146878d5b222e34b22fcc5cb0b92190c23585cb0b9233a42da838f07ea132403f814b112a21b427c44c98c2e341a1facce30b02155c11383f08227044c77383f50b92172c2fc84c920d21b842bd8ce71bb6360c03f814b19390fd632490ed1dce106c1fa45f982260f5423585c90b9636142fc90690af6185c3928d59194e01fc673878b0ef64382089c1130621106e30b841a86231924568838d05461bd462c864284db066c688411388d617242e585b504da1b846268ce70f1e0c4428084f90aa20a8c0ff81128623338c2c08557044e0a2426e8ce1067109b6188826d0f460f7a136c31106fa17242e585f90d2a11ac2da85cb0b92140427c855102460474063826d11de34b46558ce71f0a005c26386c31fea3e4a136c07f0c2e0fdc39d826d0ac62eb41da431186fa17242e585f919c616042ab81c107e21ce415582271a5a0c426b5ca7b14b234cc50a498f8dea2b424abc6d712ae0fa4019803916c5255e27c8581035a1384208844c8183030423a8ac900d2269a2d7caed0dd618544c7833105561b4c4ab8d2d0b5d33e62e485cb19f135662c085831b061ae4002857a9aa707d43274c4d989a339a6a8c29d0e9a0d5c126833a9a9f1e6c0c38ac90aca0f346ed4aeb8dc22baa6a6c39321e5352e5e284f91db207043db49a3934626ca31dc63b05cd268e0ef89a31fb534e67cb8b629a5f13e427f85811296031c30d81ac80cb01941754d2d8b92172c00746d38b921bc423781370aca186c3694d218016003c019428584520a1413f4d1d818e13fa5cbc53b172d346629f8fd69a1f1c940024b999c560ce2099c53b02652256878850088d71ea423585c9185511ae44a846b0e72342c3d4800b070a1e5447a8b98912b342c3d48d0f0b9222543c984b3136511ae6a78e6b1a16343c2e4808108d622544d94d0f80be342c3d48af107060c0c2e28d509a1b0e0c18185749a171ea42e588d09a0b1bbc73b43c18dda0f0267cc4210af533de0fb83071cfd0fde1fb83cd0af533ce377868e957b00e401b807f157a193c30a86fe93c715942ae816313c533be0ff86170c9533a600a800d08421bdc35d45f98c320aa4006903f0dee17e2672c38f1aa531ae37b807f0822376a324c38f18d5106e37a841b0c910a365df828c99c31f1c3984cd983fe193a0edc0411a0e185430c86170e720ddc181915703b6052c6064cd184e60492657c08300fa0aac60644c98992003262dc55b08ca0fc2606cc5b067909b6138826d0c952f460a48ac89797255c23889528daf052c36b8afa96a7))) (q (ReplayFast.packedGroup 6 0x391206ec0130022140405380a31a9a3352060c669008e114203bc5cb0b92190c2e585c9071e01dc14e80c11986088c19a822701b903062e280191e960fb47cd8e1f179102e630b861900fd01de05c80c100ee00642e485cb1a7e088c03f83e90bfa2afa060c0b900320fb4035806900ee30f205cc38f0b96172400c87950182040c23a8d3f0171040e03588df1fc601fc155814b024a2e1c1398cfe81830fa420886170ca20f4c1398c5a8173329c111807e81530fb42468c810ac5006623580190172040c05480c106562ccc2bc8aa909be05f404187af02b905f605480c1020615e4554846b003231ea054c46b00320cac50182bb015211ac00c8a7314d205f40428a19150229742638103018204642ae842321da28fc16c840313d60d0c3618677108e2fa434d88a9115e2a1c5d7885f11ee1e0c21980b1067e28b21a1c1030666157a0bec01908d60cac50180c102fa2aa415dc583210905f62358019020631ec06040198206030400c817d0db616aa0bec0c1003215e4081811916ca0aec0a3807d0baa040c00c80c10af22aa42ae846909be2d9415d817d0c1614e408c90ed1d0d0aee08180190af20aec1a180c08577006406085791552035a0e8cebb010e11bc4f180810d16391c066859b2085006606080190db6040c3cd839500320aec00c81d1015211ac01e80c102061b6c1a185850b022dec26e87ad0e590d0e08c90ed07b10cce0c3879a85771eb46e441d18182040c1d640198576074419983430836030408180a9152e00644c18aa9170a40ac2c284f31b4a0e6c1cf82cc8687074419982bb07ee0d0c847841b8206030442e829b1e2e388484d807d0cfe051c2b2434388d6030408181d101520d0c53a873f11aa1094361885c8687160c08c90ed05b10cce0e882bb0182040c65d835700d60a7429483910c860b06378846f160e1b4a0e8c2bb02060304054832b03a2106c54b852706661b0c378801903da1cfc46788d5175e35fc4028343084e0b02211c1190abe108c0c28b3e884f1b0c3b089f91402131c4d5870c868705c44f68929135a25b452f8a1b150628144e182f3068629ac200c4c721a23c9c5a28eb10c5e098c3f384010fe5106e19581d106661b0c20d873f11aa1094160873f11aa20143b0842688b32fa451a44278d862fa44fa4425900a286c5f48a40883702a419581d103d90fde08180c101522aa423789e30b02109427190c48667040c42e41d1820603042c181d11e2e26fa195c2bb0206030465d82dd06fa0d444a18d1b0da6190a16ec5830d6638da15dc10301820a1e379885c83a3160c0e8811921d9040e2358103018223bc1988a0303c64212081c0c1220a040a0f1c7a31a25040e2e585c90182078c08990af018209842e285b5050e078c089859f02060aec160c76113e10aee2cf85c50b6a0a1c06081e30226098408187610e7e23345f88c5f13e9040e39f88d7112e23544028c0f12da297c50d8a4115062fa42018d231e32131c36584370bda05cc081881a850f02a42e585c90182139c198811303d9078e2e585c901af0cc432140c18182166423580d714f6432c06083f2826f160c2ae855f02860a1c568838d1b2a412478388f681af035c2c18e4501ae160c09b80c106fa0aec6e586c30582297c50d8a7d1506131c0f18a6a85270a4c0eb8220826f030426580d70b0602a409b80a90182035c15d8583208e2174160c6c30d2a1cfc46a8d7f0ebe3c8a15dc37d0f5a1e5a098c1490c85035e06b80c10995035e06b80a9018215742dd855f0262147c0c2899f09662172098c0c10aba0aec05480c10aba157c06b83f302620f6449183f682630df457d81430292077c09882a9001a118416e42bba0922172143c32b08b61e0a06bc0c10aba021c041888f070a035c6e5879711ea09dc1ec8231854633fc2f940d781821574043888f01060f6406087df0aba021c447846b05b202a41f9873f11aa20144ee8fdd181e20346bf88cf175e2ddc34a855f02861b5c1c282610106140427c80b11e0e048c08e8287199601b4098847704460cfc3b980ab0ebe3d3415d8571123e285453c8a6505e207345668cc6818303042da85cb0b9202a4235803d05820304054846b007a17142da85cb0b9208c42738df301ae32aa160ca8f04631ba43d6828f0da9088e154800d046240fc19a4153967a10e2098c88d002e232446e88811096229c46540c1818211ac05485c50262421c09bc73f11fe235440287611fb904c606081138f46324a060c46b015217142da859f0182159c2c181130e7e02ac46a88d7100a225c7ee85e70ebe3a4a060c46b015217142da813107aa04dc06081310e4a2cc2098c0a901821ce423581310b6a171428084f90aa23b5409182e48257172c2e48d2d001a187a089ca7b150229a4349812a818311ac05481310b8a16d408986c30f1603041ea81530d2a04ac39f88cf11aa2ea46bf86231ef63c8c5318a67125e28420a9cd1f0efd030623580a9018204c62e585c90b8a30441c7903f11de139c6f9800b058232aa089c46b015217142da811307aa04c409bc69502561cfc46788d5175220147bd862314c6299c5088da714c904c60898f4f0286361465383d508d602a42e285b50e761e3c4cb83331a5a0fac34886bd04ae09fc0f081310257286451f8a7b14ba2a040958a7282631cfc46788d51752) (q (ReplayFast.packedGroup 6 0x49e6718289044a0e4c4f241258936016208dce1f014f0e4c0fc82a505d501de2e585c900b21e7c1a180590dd2006423580770b0a338c2aa8289014e00f43d683850e5e1f1c1db83bb1ca6049c08d84fe814f02e405340f792fa3d444bc40a78226222c0fd807e80ef016400c8abf0a021eb414783851215016605385b500322d9429a8059014a3d6a02cc059014e16d45b2866f0af22aa408c80f708d601dc1ea812500fa3c5c02c4125801a1f3a03bc077014d03de04186f3024a01fc30e80a8814f016400c80a707da04c40ef822b04460a8406681e302ba00840d8824b03a202140a382270abe204c05784f101ee34e40cc804683a3002c70a86f103a2338a125c05903be0a1a0d8c1b10d81077e09885c90b96088c00880cd05b2002a0d8c25d04b6351a098c1b10446016409881df10b904c60d8813082bb0cc40ae422b80320fb402c857b1b9e18543758aa918ae10b456e8f210ca106c602c85c90446172c0058331014e0f5423581b1210e08ac15381b504961d84535424b98d21f741258bab03961a6c4f4424b93aa1a6c4e8422b9402281419789fa844f42747164223836211ac00c80a707d20f5402c8f170f9d0666066912c81af18bc53a40a78332016405380d70262077e378800b028e159433f8e6a82bb0b0443d800a829b14f468e40d781ae0164053815d029a11ac2bd81310b0642bc0cc86c3036e0fe40f28f1700f906de0db873f210d06de46a88050c5e07b20ccc0a710b9057602c80a701ae04c42c182c10ed10536042846f136504c6143805881af029c02c8aa90232157c06b81071f36049409883d90baa01f2092c0830662053206bc199014f029c092846b03621724053858109c2035c2e2805900320574379894b0e72185422e81b5018105762e58fa8824b160402c80190a7a13fc06381250de6252c30e8d2e814f035c2e28059003205740538f4b020e3e6c280911108e211a4253822700da172c2e48059003211ac06081b707fa00346908c1e836f01fc114861d053e34ea0dac1f3163902a6034806712a61b042389132814f035c0d885cb0b92006423584f90a7a029c47789771dfa38fc1a280a8814f016437985c502ba035c2809111044e129c238801909f214f423581b10b96172406081b5014e028c1c98ef6836b13e429e85011e0e2afc0da807e82bb016430a86eb0c82035c0ae41b580ce11e488e415d80b21bac30a801908d613e42808aed2222029c238807f02ba06d44b140d78b96172406b80588363078c02cc01900b215e42da85350aba06c444784cf0f5e18220d8c05900ef10f400c405980ee0164722407780ee0fca0d6c4af079a2b220ccc103003105664918332826f0c5c70b411f80d2119403e814c820731247434059820601dc235805914f6432c08f801880b3040c03b801900b20fa41f681370d2a056467184f71aa21d340a581bf03aa3294422415980320fb41f481b70ab904de081801900ee047e2c18f4b026d0166081815919c6160408f8059029617e208fc29d06ae08ac556405982060a740ac8ce306ae06c408f846b035a01dc0cc8019152201645518081079e2b442568ccd01810166007805883630e3c5ae4159835a01dc081829d0aba157c0a481b100d60d5c0ac81df036f0ebc568415982b240520d8c55f029215742808f9b0df611840d8834f044506c666588cb0ebe328a0d6c07702060064548813683330a74324873b0c32185c0cc8ad10e3a1bd436b89770ebe14320ccc58317a615747cd848d1fb5040e03b846b020629ec86580190b06157c64081ad0ab9047e1c881491f29040e0d885830d72338c03b801902060fa42788005023e0a8c1c6873b0f2e187c0db822b0461047e00c864915a2412437a85651ade255a081c1b10b02338c03b80190206047c42e82a3071a262c491873b1a96148c69f80fd194217cc17586bf0456080208fc0770621040e0d88077003211ac29e84ff023e066442e86fd096e12b4081419980ee06c408f8019036216142c085830a7a021c27086b90e7e235440281990ebe29e45328f65037e11220ccc69510e229d44298cb4823f006429e858119c62b4437a84e103320e440a4856515920f346f283f11a7e066c08f824b076906663248199001a348422741b180ee157c0a1855d15f6006455f81ada0922b42092c5cb0b9234b400681ac81530bcc7a640778b96172400c80770f1602a416f801900ee1e2c05487910b96172437b812506560fa41f68d8503620eb42b141b199ae01fc14f873b03622f7466182228657049403b80190f1602a43c8832b075b391414e81c0865704942e2846b003201dc3c586f70b96041c54881a504e21e4428086a52222129c11380c106160ef2092c07700321e2c3c8812501523244722412580ee09dc00c878b01521e4419581251c890cae03b80190f1602a42e585c906560fa41f6807f1c8a34fc111432b80ee00643c580a91c8a01dc13b80190f2213e4280853d1e0e2e62054c583093e1dec3bf80a904ba1af216fcd2d00160caa16cc3931bc242ca03bc0770b0617242e582d90022004c00582df1c890b6603b85830b96172416c83439a5a0cae006805885b301dc2c18e45071e0fd215dc7671119089e1e68e3c82fb11fc23d85e682bb19740fa8c6b0c32192a089c41107a5040e226844f008a19a203bc0770226) (ReplayFast.packedGroup 6 0x840198059008e018c3cb8dcb01321eb437e40998c8e0082031c18b030e037459f40478016257a010c0330032049409380211b66018a010c12500420e0c81540218186049c092801900b200cc0a683831ac61e6c361873f119e07b408d8b4d004202ac3b0873f11aa20144bb8a6b01ae026431883f903c2051c4438f0f1612011a0aecf8914bd02ae4fc8a05228613ac4fd873f119e2ddc5d491291402055c055414d9b9e1bac30a845e828f046476b81e4824f049402c8033024e04c61c6902b1286190a093c12500b200cc1c682a3205635a40ce8643158a11a40a48560824b0494061904c824b030c7228125006630ac3d683830f36248c06187b7024e078436181018e7e235440286310201049e151838320460382092c0c300b200cc615885d0dea39143218383054605240928c0d03fa33fa092c14907220cda073c7a3047102e6126823a8153101c2d08508814f00c40168d091299016600c80a700b20102053c033050e029c0618e44814f02a41c78331014e020c04380330172372c3cb88f504ee08c2053c0190a0a030c02c80a700c60cc482640a78066029c06182871c8902ae45c8b9109f609143b0884e814f029c01987de814f006406180590662039c18f82610d2a1cfc4678b4d16ee2e2408080ab014e26848a6878114fa29e453283e30ee6329427d8ffb10f1029e098873f119e2d345c488d5100a1b14569875f014e29aa080c44514e9039e06183310032049a061c0331ae902a6019838f1565029e39f88d51afe3cd44678b4d175209a43498699034e1c3c102824105062b344168f1d1002073a03bc29b05c6253c17540599aca00ce2e585c900b20034696800b007200cc00c804103b632241fe8675057500ce2e585c900b200cc4bb8643211d00ce02c85c90b960034696800b00662b6400b403380b217242e588ef00ee139c0068d2d001600e4019899f07fa17146f980190b3e1c1439f88cd17e2317c65583830a9e452c33483010a9a2d8a03bc0591a5a172c2e4800b001a0ff401c8675111a190c3b38c8880b3016403b80190082029c109879d1962185437983310b9617242e281ff1e1a192c32c874b084239ac6d884711a6a02a489e883322a5029e00c80410c2a1bcc2e585c90b8a09e413a8add0cea1a3c32c8b6080ef016419885c5137a053402c81250662171400c814700c609842cf815d00ee1cfc2b588cf119a235c5a68bf1112e1d8427585090a163d0c82d85e913fa3bcc20381730202039a03bc59f00b200642e289bd028e0cc4031812502ba1bcc80d8261150626b453a892912da281439f88cf119a235c5a68baf17e2225c284850b07f2101c20280df014e2f24322807713da275478e82f11d46030c2b481c70d9a0c840d440c39252207c061415d937a0cc47b98a5e828f01644de8331210e01644de85c50662051c0a6ccd313e9051e02c86150de6167c786812b87f22ae2092c059003226f4198811b945e1d844f940778e7e23345f8809d1de601fc60d83d503c9011e2a6804712d5016600c805900821ea472c40598b8a006403b811b00c60164826411b8b8a046c51d87e500b21d9c4fa411b893601dc00c838504c2167c08d812b024a29e4098c75f15050496092896114b229bc3c0873f119e233446b8b4d17e2225c275850b0a1217a4080840702e63402092c73f11aa23344028bf10a1604943af904e824b037c3af812514e904ae2cf80770e7e23345f8850b01be01643d183850b9617247e388f504e20ba46198ec1076221f43e383ba80b31e8c1c2835500b21dfa08dc019144628a45158a270d8a289439f869304d2233c46a8ba91afe2014641870f15a61d441208205109a0a0a03bc5c51ce601dc05cc7e5147501de7398e451ce6413439f812b003239cc37b823d0b8a0e142cf88cd17e214241fc86bb026201dc6358cd10c9d01de2cf88cd17e214241fc811b0a16233c5a68b8911ae225c35c8695000a02e47d388710ebe279c03b856b14ca273c78e82f10112317406140b98d760a74552814b017104c60988a790f0235aa098c75f119e2ea45418a1b18fe29aa095c0191ce6049e514875f145d02e605c807f0ca20f4c139855b0679049656981e118a1046e32e8d5280ef23345f888cf175228d403b865d03ea14241fc864e80ef296452a89e1171e273202ccac50aae22ca00cc01900b201dc2da87ab1cf101de03b910500b101de03b84cb00b103760d6856480ef11ac00c8059007a01dc2e485cb0016037408d805919c60a2400c86e90726262c0ff864f04fe10ec1288730823703746c2801907da01642e485cb00ee002c374846b007a3d3c08d814100da0a243d687350886456201ec6550079037602c85c90b9601dc00586e9003211ac06e858519c60a2411e87ad070a00f439787c70776053472940dd80ee17242e580dd0015046e00980590032329c23a84d7091a438a03bc5cb0b9201643cf846b024a0f548518019024a0fa403b80590dd201fc093801907d201fc2e28f4b0235049603b85cb0b92016400c81251a5a0ff40068039026204ac6cd41318dc21954327412580ee041c2e580191522069402c812519c60a243d6838506c20eea092c0770a02006454885c51c3e04948888d9b014e0f4403f4125871e0a7417282eb058609cc19a40778b96172402c879f08d601dc1ea81252145))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c06480b11baa064401c853d0a8e14c42a18037000e0574527873f11ae225c528899b0bd22f247314037806a0c5c06480b11baa066c09c8127008a00e42a3814d037e074c01b821f052e0a2c07788cb117e211404088f9194903be1f380ef001d00de01a8317019202c46ea819b0272049c022803707ce069c21680ef881a03ba0d3c03516dd067606480b1006a0c5c6ea839916dd053601a83171baa0b4c1d4890c819300e4298853d0a86151c06483f902990666654873e829b069c00c8db7212a180c444873f119e23345a68bf109d614242b58fbe81db083c09240c98072053408e80c5027214f42a18547006a0c5c02281b101da087c48681ab17920b1c06487c51981053601a83171baa2dbc14d8399059904e601a8317019e067c6ea4125870209b2076c1b105020a5c0d380191b6e4254444873f040e233c46a8c1b169a35fc1ea84eb08a21d3c2b584bd0d3a1c42064c317008a0a4c0368317008a0a5c26b88fd08a20f9c01b4039806a0c5c022812f185203b409b80b101a603140cd8125029a06b409c81b7007206640ce80190192001c0e34199807206b401a81370336011418b812f01a619740cc800f12d506760ce81c79e92114c5b1848f052601b20cec665034d00e601a8137008a0c5c09780c5035a066c09c819d007106de28e840f193506b60db814d008a0c5c01a812f01a603b461481ad0032032400381c7052201b4266846121d6115a0e3c1b7006a01146148317025e034c00c80c9000e0314076821f121a06ac01b81d7081a0f2c797806c836f03b4022865d082a1154266806d03ae0a4448641ad961a049401a8045062e04bc06980b11852069a0a6c125006a04dc0c88045062e04bc06980b11852167c0d68e5b0cba1994003815d1d2a233c46b8b4d112e05342f4899b145d06b60228317006a04dc0cd8139185206a40ce81ac8273074c09c800c835b011418b8035025e031401b80ac8353174c00c85d8824b011418b8035025e031406980ed0262241409b819b024a10340cec645001d04960228317006a04bc06280d301da04c4482836518523ebc1f38453089e198c2668c8509221e0a01ac0f50069047e24c859681db0c5c06780eb833e37f201ac11f0cca00d418b804501e203b414d81ad035202c4067810f036e03ac0ce812507aa071c6db8c1b2129067626784d5133e0dfc0ce4125808a0c5c01a811f01da0a6c0d681a9019e043c0db80eb0cca037c22783f9024a071e19283830b7e093a0dbc36502623dfc7c881d7042e01b41da83e71c92103470840eb835202c414d81ad01d6047c33281b1800e069a0d4c29b035a03ac08f8665000e00d406f8317008a37f45de8191034606a20d6c03501a613fc44e84951e9506a6510815d149e28cc39f88d7112e233c5a68d0907f229444cd8ec51b7217ba003c019000d069e527873f119e2d34510814d830e13aa098c1d3053e0d947c7411f81e200d418b8045029a04c40d3899f081a03b408f41a7862e01140d4414d806a0c5c02280c5019e043c0d38f91029a114c206899f03530a2c63741a7802a047a0a6cf9107ce35b40368291029903ae01a8317008a19740cc80eb133e1054098845501a612b41e58bc081d7197418b8045179e00d4075818b033601f46fe8411019e1154229848f033b35b412f806c833307d4145821e81df133422840778e7e2a1a01ac1170a62045418b803501de0b4c0cc837d17260ed44638185041e01da0ccc035062e045c07781990f4600644b38a5083330e0c1dc40ef806a006418b81170a7a150c2a3833f06ca0d3c0cc80ef052e1eb461688fd0f422f920ccc0190cc603be74a88cf16ee29444cd9128806b0c5c08a85310a86151c06f803505a60d941a78889212a1cfc4668bf11c4a0fba01ac0df0a8e150c08a8531006a06fc5de8198806b045c18b8045052e198c486814d1ada074c0df8531022a150c2a380df01da00d40ce83e701de06620cec115177903be022866309ae03bc22841998c06222484a873f119e23345d48bf10a160fbc6e086f91f6d061e4cd8a50829b087c17083b4828f021c041828b043e10b41da4131862e01146fe845508a6067c24781279ada386403640ef862e011409380ef0826103c0798035183a267a093c317008a049c10f829b161203b40f9899f081a047a093c3f901be04c41d98ac3024d04c606f8cf1024f0a6c18b8c27024b42546848602823f00d40e981ef0439046e00c85d30f3102ce17980b282230d943da877c82030c1c804804081cf076c52940dd8e7242a206bc01913ed030e27a815f1e0e2a7c1b540c18b0627da055c1110a39018e3dd857d095501665188af314d900ce4618712803300642da85988043003c005800d111900660108033003201040318aeb0186016430a814d08de381442183c08133196c67840638042342c04c80210032076c020805900662efc007800d00c502663d4802080c7002c56489b30016047c23a40218042030c54390b10042016401980e7150e04c47d54021813200cc0108063117a112a04cc0190186018c0108059006604c41c68ad11efa1b9c25984b7095a15742b28b3f0a2e050c07a859d0aa6125456886c30546030408081e11639018e01080590066011c03180ab10f6026407d8b3f07f20e546e586c3036d02ae4de8062813300cc02c814d00c7) (ReplayFast.packedGroup 6 0x139432f866100961ec43b88855077d0e5e27281b90f621df43bd82a1072e2b1a078c7b1165e0f6c32f84e50a9606e432983030cc21c5470e83e701e21b741ad43e784fa09ec1e0811705d103c600580f1070215d2136c3db0ca619843d88b0519662bc480d83cb1a1a1b9c01b423b83722ba4510416580d6019c2cb8bf481b32ef414d816501b22d7a0dcc3db0ca61ec42fd8040820b3f540828fc904d902be057807c820b04141b58da082c7058c2fb8337037208ea1edc7b116690d6e6b38a4a82bf1ea46b840a5853a0d6c5ca833b014a057c12543d984da1e5a1e8c1a30f860efa1e7c29b015a03d45848c4a82cf020c0b343cb9f920eca1b7c73107561cb2145c28b06de272c00c8e9913920a8c1e589d506aa23b40a1814b07a235a456283ce87a300644eb8763139d0f3e54f8d1b004e3fd21e6c73f176e2f7a1e5c9cb00320f321e4c3930f290a2e4e382ed05e60a2c3dd89d50f5e0f32145c9b503460a2c1b783bd07720dbc12a8fcd1b460f243ca89d687930dbc3b28c3113910dbe1c1837713ae1d944e4428b936a068c145836f079624421b7c9b503460a2c1e483bf052a0dba1e4c9d5136a0a2c1e48383079b1d744eb43c9936a068c1de825506df1c9c4e5428b83460f0414583c900160e0407883b9077a09541e68543009604a40b58d9106dd0f360d18e4d1b590f260d183c88517068c1e0828b00160f2626983c90c1d0f2e1b38c22879316cc4e541bb8f0a0e5c0dd428b83460e04145858f0d6a1dea1e0c28f1eb10ece1b58c2a8763068c2a18612875f0d941d6c7bb0f09047e3bf811f0ef90b1e5368019148d036616380d882cb0d945a886b70e4605946eb42a18ef63a3c3be429f853e0a8403e40cf819e0bec166436b8b7e0daa1d4c79707331e544918393897206a21b5c5c100150aae155807c86c30c1475a42bd802a18646ab401d8216043404f801c82b71b7436f800a8167319c4678baf017e1a7c60d80bf05e620c431080b3057a056c7d942438d96090c386435d8f960f6c56743578702002a1a2c68909661a321a1c6ed1c190cce17f8b8a86630e24807431b86362d5a10bcbc514a508465498d72814715143a4850505360c4c1b28bbd0596085c10883b701462c5a197c6791fbd0cae2e7800a864f34fc3da8cbc8197032c03e432589f213f41f68f071a7e0cda190c11915f601f2188c6af03490b8611b901e85bf1bb416ec6ef00150b663ae8a5285af0dec00542d5819e2ef215fcdaf0ca20afc21642c180da165c1488d548147028c49042bf831e23aa03fc65b0f6a2dc203ec07d00fd02061858e551ada067203fc08100fe002a15dc4970a0104f609e8562851307dc32b828885730c6c299875a85271b94371800a85171eec57183b8851318547b6427f8c2a30ea13cc019149909d618b8b8c84db0e54005424f8f121b24526424b853a0d6c6a08d9484931e74187811106ca0c9c1fd824b04921504335424b8f3a2ffa124c24907721e5c0b48e5284930e1c1c28907077e095c14c423194ee0064524422b8f52055e4bf898311a608c20a3c53909f100365b486250fba0ae40ab8249127d002e007800b001a08ac0a38840845708c489d4147933e0ff41bb8c5081db24ec4994021804203b206dc2970cc6370a010c92b028d005e01080171eae3e12010c0171f0a267c29b85450a82036c010865b16b210ba06dc23101b6003c006800b157a008600b8f850a6e08aa00bc2310016003400780db002e32ac125802109cd092e32c8abc8043011c72e85dd035218b4007800d00161d743b187651196207401088410082160c16e8c00802f011c6f9800d0016003c06d80170496139c11882251cb9092e1188e5d001a003c005824b11b61d8c3ae850d11960afc39d424b801a002c00784e5103a00640ed8e5d0eca210211ec30307060ba2023c99f07fa2c5c11e852b0a6614bc006800f0016249c06d830305d2011c1c185d700822af432d88e2847b003c005800d186d036e4cf83fd0f7e0c0c1748383166a181c329823d01b62b9a11ec99f07fa0c0c174838317162c5c16490b684630064573422b80822b9a113c7b91c1508962018c79178d088e518856b1515087e1fd81111b1e047a10ecb790e7d083e05880d309d628c2103c7c702de186c24a83c905ae01b2102c027113107ee00c8a4d220a292a0fcc991003226c20fac5371eb5077e00c81de83db194c59341df948e294434b8a4a83a33da450d40d981b205b43c241c78cc22d2a093cd3d024e0cda0dbca01178e27f20d8c7b520d906b676d8f80834f1d8c525419da21601b20aec52517aa2c2a0a6c1e51a0634d20a3c77f0d66244209cc04114a504c60fb8b24824f0aac3c740ef86ca1e0a076c77d0ef60d7448840c58cb61d4a01cc6150cb633da01bc18d035100d601a8bbb027200e429e8035006e0d94076844708820314666806c818b0d9418b80c5184e23941508905023a122c2d740c5818a0d94077411d8e720f4a077cf7f04222d6a076c03706ca04e401c853d006a0c5c02280ed05220a2c036811d018a04c448280ef05360b54107838105d104761b28035062e01146138dd511ca0a840cd80ef120903b601b8bbd027224340eb806d062e011410f803706ca00e4062811d1596051c07680ee819303144824037862e03240588037054206741664037806a)) (q (ReplayFast.packedGroup 6 0x11f62bc81491e0511ce06384fe8443005430e8464830332640ed88288047008c1e081811ac22a2a0c0c0230782294c3b083b901ad04e610290d719c5039e0738a8b0302294a011c0230782294c0ed80410f9a41da073c14f14a5008e16480e7150a1ef40118bb50271008e09c82210a8a039c54281ed0045039e1e080e711e22a2a073c3f701ce1c14110853708e619ac5ba4473842a0f02235caab05c1088611082c902711196344868d096611ca22ece510e01109619a830f87160e240054257810e020c2ed424980fa0b3210fc30f206906060ed876101ad045e3ce828d022e0924189821f07f6044468c8c250f8e095c0c043fd80323e32119c23314ed0ee616e858112650b761518e211a0e3c5c190814b0662158c7d6800b18ae36a212ac255170e157c2b184b1001509560a48afe83230e0c18081a303220ee412a82991f9a3f1a120c70d0e2609041328acc84df07c445b8b5302920b720f9c1f31bc209bc10c81d703a601b41f580f88027004c155428d8f4e0a34597438f8f2a1e4c1c7836a851b0e0c29585450f4e0ff422e828d0f2a10943cb892306d616fc13b84618546146c662445d87fa006422e8a4a88bf26ec05f8a2088bb1d9c06b44258f4e0d7c212428d8f4e0a34672836a88b7196c5e044578c2e03e20b3c6530f7e0c0c0b38d0d15e2406c25c803688ab0ddc61842a18dce0a843cb432b8b9a0caa229c7c3052e136c61c43bd85fe0ef2023ccb301e2234c023444b86d61e4a224c5b90b7a002a1f9c65707e5111e2e385c30015077e3b581de888b0c1407a82111ae61074066444387aa39021abc37f06ad109e14d8fba85c70dac3cc42738caa134439641858f5a1b846b840b9869e0a741ac82f706ee2e2c1718011067209cc0d980b917c5004621381850021109e8a2818500250d6e18083d084eb068c3e1827480730a9401c42218f8211f206bc0d71c46088218dc54706350886502814f13ed06460d183010779030e06188f10253109c1ad40c3940a20a400c8966811725bc441403b819a1cea002c7650f0e41545c1800511e227e2002ce651706160c3b2890313021e1c82a875d0bba00ec00288f7178a02c48888469094e030c2af859f01de1a4454f808b13f605440838ca513b22bf439f8ef9039a235c44b834d02fa3fda077c583200500162c183d5011603bc3c1877b000a11144ec8afd067e2da457183ab037e0fb402482211519022e3488c6913f500ee7328b830b0628043c390550886140404584fd07aa27c4293873f098e27d446788d5119a235c2d18ba9181e2fc444b8bdf0872142c0c8803b01be04a4222869119b911163c183a70ef5110e2c180d12222110654f862a8877129413287f2885f16a4251442780324152212c36b0f2d0d763128623038a0d72211c6170c323e420f4cf3103d1108600c87c88187160c06142058032081220fc0190aed106e0669112882b00646ae424980960922208c56b043905660c48158881b051465740cf8536033a13fc6d904fd0c9e193898686630a8c19842a78dd62c82152ced30199053e63e8116819b0a940a7407d819a01f209fc13f00f905160a2807c81f303e403e40c7818e01f20a5c14b00f9053e153807c813b027403e40138026053a008c011029d03f600880fc850f021c04181a9050d0ece3d7897f07650e1e5298a4d149229147958a0c802f1ea44bf87930f2e1bc41c38016880f159c28143fd8f4e1e5c3ca86f306d5088e1118a6087ef1d845034141828201f21fac1f11c9e2c1a1f7c46f1af10aae15482aa849705b46128583019a093412543e786ee0d541ef877d076f12641dc83b702d2095c03640d381a62ef215fca17057e2a0453885dd0a0a1cfc4668bf1149a00647db8c5e861303442c284fc84f309e464a40038006401a15fc279057e2a143ae87b515050afe13c8c9504f22a148a388e9149909ae18485331d362a5420f83e7031e0afc39c826a87cf20d41f342bf8a662a5420f8e9b031e09ac57782a5054e0afa1f3cdaf0a2a2fea0e3c525038d0f6e62383a11b6907761fa853b0092149432d81dc857b14fc18e900883bb0c1c0fb8f79188e0af412981dc822f045c1f785870afa2b1462087b515c6095c1818181877e0edc0c08906822f0fbc2c38ac507b601041fb830918821ed45ab8ae30e52095c1df83b7022e066c1f3873b06fe39ac15284c900f90f9e39c83e687ef0f6c794804087eb0c1c80443f383ee193a1f7c04b07b601040ed8c410f6a363c3bf8ae31606158c8a989a70e760f9e181863b16690f6e1ed87b5113d0f6e2c18986878308ec00c8f8d153641521cbc9e70ec627ba11dc35b037208ec1474391863a0312146c28d0f2d0a861c8800a851f38ec528426d8a5628ca11dc79d07be38741be8499064d06e60d38a52833f1b3c86840f18b9a310a025c23b06060f6c3d880f10efa1dec02580d98b1e2b8a025c3db0cbe1ec40258ea104da198427283030ca6199c06c8023037203c470e8e6481e31ad43918ae3174e0efa025c1b909ca059418187b1165e0f6c32f854b01e2012c08b819f072e1ad43918ae3077d067e3d8830307820f6c0dc866109760ee41de8ae30e462c0c6cb835a809703c418184e503720f6c32986610f62012c3bd82a1072e12442ba828f19e9012e3d88b2f07b6197c272854b16a2067c1ed87230606) (q (ReplayFast.packedGroup 6 0xee3b58e251f62326401d80ed00b200f415580430cf60464044872680b31dac7128fb1007603b464c805900d6008c5448a6d020e0ddc68d4107846e187434887c71556445447a892518c101ae3b58c991f62389401d80ed16f601ac1a88479065238840a5406b8ed632647d88e25007603b45bd8107054601ac4d78d37046a0de419a406b80d624ca083c2ab02960cec128847881db32642bf80ec81130d4420f40598b6e0dec4a1403d8c3611c401390d70e4d00ee0448a310ed62f5c64c8fb11c4a008c5448a6102d6088c01d81070e7e301446788d507aa01645a68805007a13ac05882a3004605ac64c80430cf609fc08c8a770b3a135c08486c302b618bc1bd8149128606341fc81e5015d042642b87310e5a0dbc30d83a102960cda021c469032634fc036849b0086384c20f41078ed63ec47128c9900d224ca01dc023151224b44b889b10d222dec5368151194a301420883e3048a0d2c0e2803a81131dac64c8fb11c4a008c09c808902d62dec2c280ed82860d4c0ba408980462a2439f8e250ed6326423e8fb10af244540058379046a09842ee810713ae03b450e8023151204e4536869109ca24b44b889b1119e235446b8ba916ee2ebc6bf8ba10c4a188c65f81bf07aa06544f78109138a022454284d916f6050c1f841098af2051a044c2f31bda02242b98acf04821dcc25f843105662a740848173021906561858be2820f008c544876b19323ec4712813914da1a447f689ef08423292076ce251f621dac64c81390d22008c54480ed13ae29b47f689ef15ae271417a8741119e2ea431183d5087a041c5bd816a827304e430d861d0296064c08c8c9d19c634fc20f41938c3618740a587390d0a11a469f833a8273064c24d813908d211bc69f8043001504e633d813883270aac1548471027103b6536876b19323ec47128023032603b40b541938ed632647d88e2500462a242bc847d0326445472e81950e82233c5d4862307aa10f20cac2ed0d59064e348869b08a62a120bec7b30ea5046633d820481cf04642ae829f08d20202011c0e7078235845458a5300460b741fb41758ac6046e12a8471055501860d183d109a6381c39a8e090f8e0182081c795070a112a080c7951a1a1bc401b40e587760a647e680870106046a062c01f1321027634d848e812b2cf4406407591aa303c77440578032254202ac7bb1a25010614d80ad20420d0201dc73f119e2d347728c051e3a3eca01cc3e911e613fa011c01900460f0401c865b0082160c545858112660fda01cc3c100aa006401183070082076c08086151a0a07dc01c80c50c0200ec3268729083a132463183610a95015600c83c10b061604499882880a7008c4eb82f11511010e0a48af8803f195c003400395122a1439f88cf175205ac53086250c4606fc00f8043098e000c2538a890e7e233c5a68a611e3a0ab450e83d50e7e235c44b8a611462294c2c18bc5020614f42cf8b4f1389000e54284c7143a054402a83d5037e2a2439f88cd17e224b44b885670bbe15b45298a3111ee2f142528eab0a7a27bc4798a43013607146fb809d0005010e0298a89150a1cfc4678ba90c460f5431281bf11ae225c46a8d7f136225c4247870d04ca010c2b381550ada17b45298a310b3e2f1425289ef1d0e072c2938283148620ac2d2843a80871cfc46a8d7f0e1a123c1328053119e2ea431281bf11ae225c5a689b112e217bc2f381970326086c4e28075105e0a0c7f689ef06ca0c3410782d2803f2a14544873f119e2ea431281bf0c46235c44b88d51afe29844d88971003e015c23b847f08f63ac40be85ef091e086c0ba826500ea20bc1418fed18a627ba00fca89150a1cfc4678ba90c460f5431288d7174223345f888d51afe2d340b58a61136224b44b884ab039607140e689d704821f9c3f584bd098e130442887e3143a010c0ca8a3107ba025400f84eb0bbe17940728a430812085c53b865d082e114402289c505e6043210bc7fb100a08fc0f540e58a12142c0728ae1081506562638a1d125a26c43f5884907aa13941f2848d016206544e2853d042d065639f88d7174223345f888d505e6131c50e892d12e2042408680df032a178c72b8df7047e290c5968a7689572a2439f88cf175218940df816b094f27bc252c36509470a6c7fe416b95122a1453089b1125a2a2c536869b2106233c5d48b4d02d628c41118411194a1d84045824509d613ec434416b950a29b484188d51afe233c5bb8ba915161a6c5448a61136224b40b58a1d098e128c4f7849f1eca3fb465f824089472a2c5428a6d09462a220b5ca8b150a29b4544816b09473d94210c1bf1cbe38920b5ca6d2106235c44b8ba1119a2fc446a88cf14c22a2c542869b16ee27bc24f8ba9151232940e589d71f1a10840b58a42893f0d242b8877282d724b44d8869b09ca10ac65281cd04061d845038a531afe25c4311849f0ee60acc157816b08f63ac40be848f0b4a10ec1328daa82d706fc101842b09ca35fc4d8892d12e21fac12087e31092010c1f28df70b3e16942f18cbb1cae0434148823f138a05ac486449f8ade1fac12088490bbe1202210ca8b150a1a6c5d48a891f1a3294545869b0ec2281c52981bf0c460f542d6842089370de489e846912b5123e39f8b410e25123647b8a5282d7197453b413d82de05ac09e8471015d) (ReplayFast.packedGroup 6 0x24c07687431362235c44b85ed0e6602442b58988800300cc4bc807300e201bc028804d009e0be414d8001006a261444280c513123e8456b8365003b26043b089ac800326644ba82ad00820234037808f009a00044c28075018a14143a288d717420434085801d013e1ff4074400192ea0a6c019897905f20104046807300e201bc028808f009a013c215809d012a205c3a28001119e235446b898d175220145d0810d0216027c0734095853600cc4bc82f900e601c40378051009a013c0fb8db517761974498818b0c2a108c78980950fea06fc6758269134900061568041006602340388051011e01343a288cf11aa235c5d488051742043400e80b10ffe200c16787fb102a06fc31383e5000210140f5409d813a26544ba8041011a023c06d88cf11aa235c5d488051742225c086810b016a039c4c68e7d0b4607e2073c06f00e2013c039804d00a200cc4bc80df1776205c156850501d22d6c403880903c2200440c8635081200041e181cf0c4d036e0208742813b01cc038806f00a20134027809d11090316020808d01260f840a98744813b25d414d803312f20be4020808d011e1d1446b8ba1021a02c4166809d018a269203ac975008200cc4bc808d011e01d45dd80df1016042a04ac03312f2002c1ab8de08113018460340418082269439f81f911aa01866bf8c0f012a3cd2020c061132a01044be82f312ea041c4d68089015b01cc038806f00a20134049804f0b3e35d44d885a3012226344c480f51d36147c298888507f226146048c648113023c04980888123167c2d18f04808303b4019897905da018402080ad135a265404780930122159c2b5899113121cfc46b875f112e26842f6859f01cd02460308091132902b614b8bbd06ca1ee461083bf070239ea020c9b100820162048cd310e6501060198979006a2614039807100de0144026804f15ae2214020898880c30244049806112ea0bcc4be80ad018a26946f58710818b1f0c0198979079626c406284c2815b00cc4bc80ad134a1b0c06d898505360234039807100de01440268093009e1cfc46a8c0f1dd210dc1ea83f907e6203444283e1131214842c58080818b1f0c14b84a506ca075c660891103422d441d740ad806625e414d86c3015a26c46048094815b1ebc1c181b505c501860198979034601844d2873f11aa35fc6078f350d8602544d887af0706300c17140958d8600cc4bc808d01261b1c36489a1133a07dc30a865117820fe432e8c8a80bb0174066406185da1cf40198979052e1f0c13a8357018a018203ac0950e7d010639f83e100e900ce020898d023226a40fc808f012600cc4ca85a3011334c42f64033823226a404482f512ea068c178897d05da1cfc46a8d7f006626943e180ad069e2f62056c1f900b31d944c0403383f201bc038804f00e601340288033102e024404986c90e21010608c89a901120bd44ba82f112fa016417681f90f0e00cc10180ad008240940d58981028e2f5a044c1f9098604644d48b2b011225f41b2808d023226a414d8ecf037e023c16582d105f602c40a7408984060ab404488d5104a03da044c1191dd900ce044829b006504261f484f880b30bc414d897c8067013c039805100e2013403780590fea02440498109037e221408a89a50d2618945d48032822b04544d68ad913210456027805100de01c4039804d110a04544d48109037e016447087f482130424044c97d022a26a4178804f00e60144038804d00de22140e58088822b01641e0410980b204241e089a88213013c028806f00e201cc0268059022a04244d6414f8e862e944ba4115828e0454058808d011e1cfc46b8ba1021a25d41b28864828f0bb41b282ca822b04543f489ac822b0164027807300a201c4026806f02131d7c3fa40ed8f0e07e202cc059135a1d8410a898081131d0459d8ece80b30164035c1151351016603589a504060244049805901121d0446a8d7f104a1c4c07b86911629022617a82f112ea25f416a83651a29016630a808905e20162044c7bb132a01ac4d282030122024c3a088d511ae35fc41288970e2603dc34883650f06159c399406b80d61ee430a86d90d561a1c396848715c6089a035c06b023226a2035c10901da0bb430a820305ea0bc44ba897d06ca2ef41b1829b05962a7c584805b00d6022431e87168233042408ac14f132104264d681078eba07e2076c107135219644c28653134a013c028806f00e201cc0268885040603b407b88271046217c4628ee907c2262408a8d61135903b608389a90cb2261432989a5009e0144037807100e601344428091011a024c07681e10416209c411885f118a3ba41f089891ac23d744d640ed820e26a432c89850ca6269430a808d01260424413882310be231421b83f901d9042608389a90cb2261476781bf0211045604880931eb90426046808f01260a6c65687ed05fa2c5c0c582cf01be02241fc843710c21fe40858975022a33fc5974107809e0144037807100e601344428203012202343a088d5104a303c07b820b1d9e07840df829b0212269404e82d1020e0b2a084c615011a024c36c86551e02194204ec09101260d9404e89ac820f02c4046808f0e8a235c5d0810d061a25d2076c9191e69022630a86511c6a0b9a035c6150c7e07f40ff80c9001611b434340599b3625f2021c1bf1ec9)))) (q (q (ReplayFast.packedGroup 6 0x13a4275850b1cd22ca41ee80b1016a02f40718c0b013a06fc4394147823a277c1898147141a199481a875d0045051e0a386071499051e49b8a46828b0a3464c411d948e02fc0a28a0d1b2621d457b8607149a04746cc8a50823b291c05f8145141a364c43a8af70c0e293463f8a4b063203fc272873d16ae23c42a5811d0456035c3b28022828b19940a28a5106323f3a0a2c6650eba008c18c90348283035c1af82a10f2504ee1c68795097232cc336818d03121812080c22b12fe0a341c18100826304747324123851a012c1c18d75165e2aec1d4832b0a2609ec11e411d949e38744c3849906ee0c9a08cc9670ed63264191833f0439045608e82aa821b021c04181a881cb0e0c1db82ff01c9004e00c83f1066a0564009410b95c60eb2083cfdf0bad03f66c1859309f903de1c68065064503c63ba9139153d03b61b28fe8813718743464069813601a448e84710c363c44671822f21ae09747ef409b80d200540a4808305460e2c6064085845e0fc2034c14900d238b4155838b1f2901a603482ab031e06340e080e91e2101a6155808517a2063c0e08f1108ea01a40a4833d081a06cc64f81491e9e14040c6818f01360b0c174409b82923d3c27c8501031a063c04d812305d103a60a483371f2a11a40f8813d00d9039e0a5856281b7292462f8a0c8003000473640d380020902015c00100560d72062c02b00022fb2059c02b000202ca006c001001902b6000802b0801029e0008aae813f000463a409d800207a204bc0011599025600088ba812700ac00085a681230004752408f8056206a046c02b00022a72044c00100561fca039c0010fa101c600087ee80df00043f5406b80022b3a031c0010fcd0186015800106e901660ad8c3a80af2c5c3f6839501f9013e331844c8007000c5364031833603cc096402d8f5a03c4016402f837e128a016c7df001500ae039806b006200ac4aa806312a100ae018806112d200ac016893905ea0bc449a80d3127900b6030896900b22574044802d126a11144a68ab700dd00b6030896900b22574179893d06ca013a015c959005a24f40308969005e00ac02b893903962db202bc06112d200c402c895d15d225943a0808d119a25145f8808f00e100b60308969005600b402b8935177a02c43a3405781a600c64ac894900c225a402b893900b2257439f80a711aa303c0188945011f105c32e82ff0262084466f8456806300ac0188e7480af01844b480a700c225a402c895d00ae0bd41788935127a0f3c4a8405780c225a43a088d5104a015c785893c80af015c4b8808f0eca2502047c02b005e23544128209037e01644ae834f05360bdc812845506b20ddc16982e503fa3af407c408d80c2023c4b4408980c225a402c895d0cae1974046896480e301bc4a6406180ae01644ae8061128a19640388b37030101c602c895d00c2239c4a2406f805a00c428785a300e50186030894d00ae25c4038842b005a00c403789550b463cb2037c089126a3d7c037408980ae25c40378061129a03fc044859f0b4625444aa857903ea3c7c18a806e811301bc04482c912a902260188061129a00b4287887f181e01c42158e8080e301cc4b2804b00d501be030894d005600c44a4895907c210d442c8bf11e85018602c895d00e22e04030893500b225740388ec3128a25640158031127201bc295852512aa25241f0832d086a24f442d81ed1752259463f87cd12c101be02c895d00e23b0c4a2895900c224d45d8893d05de3c2c4108ba906062dcc7e0894880c30164135895c80b301bc0448061129a3cc445488b117521f6c04880931272016478582ef057224d2049cf3112b222bc42f806f011201844a683071b9a2514030894d00de02240158031012502467988959115e217c030894d00de02240158031127a02445538313128a024e5b98e7512910246037893d1e6225644548ba9011201844a6862d05fa2ec40488b730a5e06fc4a48b0f128902466a282fd16e6025a047c42b011b3024740408980e201ba03acd430122103c066407180ae25c43ae807080e7015c4b840718f6a25b2037c969005e00c40cc406b8eba25b2030c02f006218d445787f11e85016602c896512b218b449c866b1e1622ac177869b126a0c6c4b6405992b2197c330894512723c2c17781cb161e1efc7774051828202ba027c29b03ee36d417c8bbb1262108c166404d846e08bc0a2813b08ce01b2020ca4d0096293a01acd29141900ce375861508b500060fc84c3000201aa00ec13f00d90006039807100de0144026804f00020a8c4c08761135a00744ca88f10ece1fd200ec0010546260402087450ec226b403081f8800301043a2801d136200d44ca800106ee0162000c8d71742130c000897d008200cc04489a4806700cc4bc808d011e09d44ba810d017e2ba44c4401d806a265401989790f5e06d41b582391aea007201ac0410e860104046808f0126235c5d08897006a037c085897501ea26340fc85a30bd900d601a89ad006625e417f806117f226c2030c8d711aa018403a89a4812303d46678b1f1d3a12d41ab4075912e023c04987b900ea25d405685ec80eb225c5d0800112fa0104046808f012604342f680bf0b3e26244bd8990806b00cc4bc82ff000225f4020808d011e00d44ba8c6711ae1d845d0898105b6042a01ac041011e) (q (ReplayFast.packedGroup 6 0x17c0048ac1184a08bc6b480a5073e092c6134009853a344c54f86b11caa0354040839f172a016c6ca40079ac200241aa805f149e001c02a820d15d201546898031000e00241aa805f0e7e235c44b80790ace29343ba88d51afe01044028a0d149226ec48780490d920bcc21780ad148d01e6574805500120d5439f88d51afe017c0f18ac10d220e1a02fc58315aa050c08d8f98808327a44ef8be70d220102004c0071ac22ba4002800880930d545608be70ace291450689bb098e379a020c9e113b63b746644007806201240f18a531ac2078c689805515d2001c001869117ce04e41b383ab074e1a0483b403183c601546b08ae9003601040188a8914c2287453b8a430e7e23546078d7d07aa294c47b858301a22a7c09c81c301dd010651e82bf14b500c6574801b01fe00c45318a111ac229a43648b47146d00c66b080550062246c52b8a7314263ef451c84c70e7e34cc1e688cd02aa2fc41ff80410d9e023c0b9850a80831cfc46a8d7f107e43447588040806301546b086c9006228645078a0b0e7e20fc46a88cd0eca20145a48bf116522f0c3c4805784ce05dc06240318d9201546b0803108b22ad452e40318d92344c6b08ae9044a28fc39f88d5146635fc2c18cc90d221e0c0778ac106d20e6c1d38469193a10544d38e888037344c0f180550a4e03c400d807900fe30942c985830eee015c0188e990181015e11790d708ca31dc23681070a2d006e689852701e2078c02a805715820d5461285930b06011c117805f0556031c00d833507460e7c096405f8a4e0fa4207861b00f6404460c81070156113a02bc52700be015c4fb407f9a2603c43c1839b074e35da018c07900621e0c27c84fd15c60fac24480c71abe1a32018c31700f2015c0f180551a2630942c980470eee0a4401884f7018e01ec092800b0bae40dc89e825f18ee043c28e407b88323232018c317202200c403d83c7152901ee00d84650452002c408851880f3186c30e80c701fa11ca02fc31f00ae015402f8317008a00d454f807b008e01e430d80c7003604ba03dcad51eea2b8a03cc593008e306403c9011025e0fa400d4079818e103c48a405f83c6015474c403581a200d202bc583061211048ac404b854a07dc73f40478b2630942c1822d044100961788024806b0c5c0754033871e326200bc035009629443ce80330476323c00b80470f8e2b8c58182a70201011e01a823b0456012c528879d191e078c023828d0efa047c359816901c9012e1e08035002e1ea4019876101ae057c3758100808f00d438281fb008e277c01989cb00ae26ec1778a470396012c52880350f4a30bc45288371626035c0a081850275015e5238759141a00d402f8a2107c20a3402581870066272c02389df03961f62023c04b14a200d43d2828d148e07b4524821f0cbe283402389bb00be351451081871466313c57281df0b3e005a023c035043e0a3401980ff02ce00d43d28046808305cc00040358046325c39e8130806700d401985670f6a323c1e04035806a00cc0a28186806b00d44dd8d190082291414687b300fd010601a89bb00f6198452682bd14920c7405e8041004608943ae8a3303622942020c03513761ea468c403580ae29240208133141a00d40198567060e3b2c5b98a4d146602d401183831a92211c52386910d361dec5284057808203fc04c81dc808303fc03c89df06262e5c02480410cb60f6a020c03500f2277c18980bd01fe2e5c02480330ace291c52480a31466100c0209001037e14041ea86271136228c5888bf110be18d421981e10bbe1f5458b4041949200d403c89df01fe2e5c02480a314660104528829b05b20f04710807d03de015a051ca47062602f45cb80330ace06c40e38e9715be05745288a4d07aa0354263869b0eba188c0f9802311460cac42f81ac80831cf4020879d016a008a03cc0ff055a01e40ee8a4880f301e451987bf149a028c05ac035044a036a03cc1b1016a294201aca45051a008c07187b3192d00ce0198a2100f200d452280e38a6e41aa01ac1110cb629240198a2100f204cc50680e3149a177418c8b731466089401a802314a2344c091411180f22dfa071cecb00f302d403c40db8eae283205ec73d141a21dc50440b58eba028e3d4802280f31ed45284035948e291452682250046100c34d8d1719fa211a019c0a30046291c01a89bb00f2311450683e1016a294405e8a3309d221bc5f887610ebe035c5258033047102f6051802304560f02019c0330b3e036a051c0b5192d01e679980b514a2028c52280351376291c34d8dc700f2283205ac7b5006a26ec03c8a0d0e7a01040518a45148e0e447ec8a49085228ca051c035137615140a287b31fad01fe64b8022806b04744ef8313028e294401a8a450f6605f43aa80a304d900d608e89df028e294403f811d13be051c528873d00820c4c5238a49016a28cc50f8a0d006a008c3648ef10d22044201ac11d13be00d42cf814714a2012c3ce8cf1002e045a05ac0351492177439e814714a2010408e89df148e14142148e63141a1e741d24035949204744ef814714a21cf40208a47006a28cc2148a0d0f6a0e9201aca49016a224c0a38a510e7a010408e89df0626287c01a40b58e7a051c5288041148e04744ef83130fae33b405a8a33143e251c50640b59a4e2fcc67687d7121e) (ReplayFast.packedGroup 6 0x10e405980911bf500be5238017149e00444ef802b14a20084522890f005e28840188a331cca294c3d180490e7e233c46a88cd014e20145f88b29070635d402f879502e20634361808d0c62079c0f084a9139501267328a531ace07ea018cd67149600ac528807f1ccd00be6b38a4b005629440f18e66805b005c527801113be319c3a089bb05e201d2015c9670ed632640158a4d005a1eb401081fb203608e433880488057005c527801113be0084522802b144213ec523402b80621dbc523802f002e293c0108741119e2ea401540318022277c00b8a4f005e00843a088cf16ee235c44b8031040601e403d84e5119a2fc446a8d7f175e2ea4522890f1df20ad404987730ade034c26385df141a291c5fe8623010201bc2918849090228ca049c6cb002e293c01780210e82235c44b8a45121e1a84351876d00d6024a03dc017004200bc5278a45093e15c41a48707014901e60188203002e293c00889df005e00843a088d7112e23544028d7f119e2ebc5bb8a4500f2025c051807b093e15c41a4870b014b37a477c40a3868e120a04bc4c51e6d01ee487809704c618c203cc9730e1d00c671d803103c20a8c1bb862d1e2e01e41758e2101f101e6151837700421d7452980a305d601e46154031802e293c017874111aa20145698a4b1e2e2d1415183770c5a008436186c914a62b443ca807b014623042e682350061028e15182870402038467f830101ed01ee1bb879515a20a8c5c582eb074e080403d810c805700ac3114099869e0a7416882cd06160762008c09914a2028c52983830022259a051cc97013302945258017149e028c52680ad14a602640f087cd101e2922056c02106ca029452581e307f61e8c08f816d177900b63d6802d1f920caa016c7ad11a200b2055c3e11441029633880b90251028e1b2822681330bdc22a83d71ccd01d603a89ca80ff1e8c0ab407b8be62b4411a832a809b2924014c017149e01344fb82a3071a12144e58185149a00a44ef807b14a2291c0e58f64809b01ec04c4029802e01ec528802f009a00a4519859f149e0e0c5b780df1b0101ee026802907061e8c1098a4b00421e8c1c1805f031223b46b34079831a017a026c04d13ee35d404c404d871a373c6ba828e808f05dc0bd850a8067042403c403185461094018833c80430134023807b14a6028401087bb192d0086019807b009a011c25c807f04ae1bfc7338021193101fe03f807b008e013422482710776399c1aa8c9880ff01ec02385f51cce0f7c64c407b808e00cc526804d0f5e1e441b582710de6292c03f83bb0bea1dfc528876100f501fe3af8a5106aa359a023c0470b32294a023cc97008e1eec3bd87bb008e24441b3877c808f005c527873f0eba294402381a100fd011e348875d14a21eec0198a4d009a1b0c46a8d7f008e164403fca9f034d00ce026803300fe1c6438d87c30d6a2d44571859103420eec30780a184fa02260c784b9001500ce03f8017149e02244ef8033141a114c4e582f109b61f0c050878507620cfc4dd8ae914422c6c62a40a18ace16344888a2106ce0a5404489df002e293c62e835b137500ce04489df002e293c523803314a2029405089cb0396028c2c68a2116862c3a051c08913be291c05089cb0396005c0198a51014a293c3e18785067e2da2050c03314a2029452380ab1492005c52787c3009a1b0c04489df01421e1419f80a304ea26ec63388cf11aa2ebc40282b717d202c422f86291465028604489df002e293c2b3858d014228844dd83e117ed028e0198a510f86041405140a58f8602244ef8017149e0bc417989cb137609d40d180a106ae06ec05240ab809a1b6437081b8814b1f0c6fc810a80ff00cc528404d80fe29443dd804d020606e2026c07f11e2294200ec235045e0134005846317720072051c3771ccd02863dd858d0b2224442c78367058102663b08a508113022416c80890ebe0ecc525408994a2129452887bb11e22c54076825b16a900465b7835900222a92031c2f705360d5c1da831102fe109a017c76b0ebe32640fd8967005e0bb400b8a4f17c6010c523402f93be005c52782f313760bb4017902512cd00be3b5828f002e293c51982f313760bc44e582ed0ed6259c64c8377054606d45c58b090e7e037c00588cd1f8637ba015c017149e0cfc01589df005e3d92015c017149e329400b8a4f148a13ec7f683470692243c15781c505661d0446788d511ae23646bf8805047e225c121809900561c4c663847b00c601bc3fd88490a9100ae5d48fed0506025c384882b105a25bc044802b023204d4050817302f217aa04cc70f1e7a025a040c69b01620acc1588741119e2ea45bb86230ee60f542034049871a0a8c3738393006e062402440338066259a03fc76b1c760ecc64c407b8e0a00644fb837d173e1ebc11c88fb0f2a16fc1b58277054611840da819080f313e427e83ed019601b202fc3c9185501263bc84a105d5011e5f5870c80671dac64c8e3b0f561b6c019404183b6005a018c1610021001e0038031153e03545de4031800e0d943c18c25006209342524031800e0a6c00383650f0630942ca81e3008e01545748fe500622ef403e861b0d121a342ff84b3034a002c89a8271058a0ed2018c3650f06011c0f18d1315d20e7c613807d0c361a243469037037900261b28d13053a))) (q (ReplayFast.packedGroup 6 0x186c41480a1031e1a3c4a582351462003c2218c04804b006441482ab006e009412a803b0051009600c803b006e00644148d3f08d22c1c0124037803220a4155803708de19fc3418677067a40dc16b40378aca006441482ab009e12e41fa80e70ace1c9c67180a1067a08d42238037015e018401dc75d0075013e7ca827d0112159200fc471003e158a01fc0191052050c2ac804f0296186c01f4051919e23545d488050c460f540a6404f8066156400c88290292050c5458a87055208dc30e8b070136056c24c87c7150601b4294825b1c6207842168b53101e29d2014c01f003220a4014814b0ab22c1a014c0191052007c155804f02de05b42c282e100520142027c0191052009411b861d08d5007e00c88290c3611c400f8143007f052402c8033003e155c01f84710c36159c543873f11aa201402787270af228bc60283d503a205340898a74809f00cc00c8a870e7e23345f88a831482297c7df8d330a12286c1fc81e507d2264a00fc033007e2904238861b003220a45438b670b3e007c0c782a3066e081c09583d2803f2d9c30d8015003220a40278d3512961c9c00f81a8809f0e4c3938d37007a08bc12e827d067100fe00c8829007e2d9c1988446807f11c430d80191052050c0a4805900662a0c00c84710c3620a45458a8714d61cfc46788d51752201401f81e507aa1254311806d0d22435a01fc3f9083a2f1c53a4025803220a4012804f007e00a65178019105200a41bb8033003220a41558a87154a0cdc4f6833f1fe63bec4e14029803220a430d847116ce007c0c6830f00d2003a012c0191052015c01f8029004900fe671803f0b020212014c0330162159c54387d3145d009600c88290052006441482a3004901a611a913d09320fc2012c0191052015c00f830f16ce009419e8235088d00960198057148200644148a87015e2d9c00f830f066e081c55b8024803f2d9c30d8019003e16cc395902c80c300cc5178a8701621f4a02bc0191052013e2b1846908e20aac69f825480530aac05740258b3e155428483f903ca0454057401f806632644148a8b1f161c145438929010e127436e846f009e336c00f8a6b0aca29042b389d50b3e16cc52f873f119e233446b8ba9169a2fc444b850b0bce037c01280bb0e06252c0a88691145e3294636808b039200a2012c033150e1ce430d80af016213ac0128a2f00fa27b200fca8b1f163264414801f02b6015c005846f160e018403485b30ac901a601988291932007c0ad8057001611bc583804f14822a1c7df873f119a2fc428580df066620a2030c1430da2052a027c447170a14b430d814a803f00cc1448a7505462a1c041838b00d205244a1833703e23e542cf85b7031a111c074813d14823c445bd806d092a124400f8e910a120bb443f82e91d1220140f086330d0d007e019801f07f235ec0f2804f08a202bc090854c80af08d41c48b00806700cc06b873d0eca015a02fc5830021015e011804d80320042024cf99002101060a58010807f0c3c66d846f0b02338c2b28d3f045e028419d87390f1900ce020801107720f02017c0d71405008e0118a88805b3094019402b9e3a39a463683e119f62bd412390730396024404a87e1098e00fa014c06b10d5008614d836d019e067200bc4130015004e3c1833f1e9900460088c9900260132008c013149200ac0148a33005a005c527801113be0084523802f149a1ee402485d70526015c4e582f10e82072c7f688cf0d222ea41398ae90c4e02ac5064057852e195c70440498f7200ac0c7818300920a5c1de4049802629240158029146600b400b8a4f0022277c01089cb1d323fb44fb86911bbd00be5238013149200ac0148a33005a294c00b8a4f0022277c02489cb1cca0bc43a088cf17522e3c0174049802629240158029146600b452987630036292a016ce73065500a601580131492008428280290ba100ae0108013149200440158a53005a3a644fb8763005f0854525402d802629244488e6480571e8c7398bbf07b1006e30a81f706860d5c24284a9019a03ec71a8eac802700bc1bb802b14a2006c0108013005e00b40dc83550f461e5411c832b04ee1dfc2fb811e805b004c5108021148a005c527802d149a1cfc46a8d7f119e2d345d4802b14a2006c017831f0022277c487807f14a61b2478e8a4717fa3ac4038883b069a3fcc81389ba805b00ac5288013005e00840b287b906aa047c1ef8227174e18440b1401b804200ac528802f003600b45298355044e069a016c7b906aa0df46d0879507263adc38d8dde803700ac528802f0c5a008400d8a4b0ec6294c3d1837d073208e200dc021002e293c526873f119a2d24017802b14a2006c0168a531cc6093a016c3550f460df411c8795065e0e4a00dc017149e004c5108a330042291439f88cd17e202a446a8805119e00bc18f801113be243c0238061148e18c405382670119004e00b8a4f156a00ac528802f15d22934316801314a61b2400b8a4f063e0084318862f07f2006c5198e630bc21cfc41f88cd1692015c127401b809200ac528862d000e00bc0098a5315d2004400d8523005a23345a488ad049e0dc41518d69184a0c92024c02b14a200bc31681b900272ba41aa81e30f460df41ef877d184a164c2ca8251002500c61f0873f098e33ec63488cf11aa072c0e68c0f078a) (q (ReplayFast.packedGroup 6 0xa6c1b280cf153e2b5400e805b003e075404d848b1531007e02d80c90c3600dc346401d86ca033c0108ad4801b1d9400084a5037e2ef4058829b06ca003402d8017194a1a443c1805f008601a44f9401786ee2b6a006c4a5037e0d946668ca50d2201f2004c37700120122000c0011d5e1d94000800d0e7e233c5d48baf072e01e4029400d800200340948001003a0044813873f11aa23344028bf10ec629bc2768bc301be18da006c89120ad0006000800b0a0d00063b28000800b03d401380830c8a005a000c0050022007400f800b06021dac48189d90e7e233c5d48baf000201e4546800c800327cc39f88d7112e23345f88b4911aa20144678b4d1752240c00081b713fa0fe43648031178627c404f883d004e448c4fa8789008e099c1b940278a622a52000c9f301fe009c02589f5000227c201ccae315a9009624281f700ea03341b08e350052037414283c7184a3b5200fc0110419007600e876513f6002c757401d80221cfc4678ba9175e0074012801f1d32014a012c011003a1cfc46a8d7f004a437c09482ff06aa0ddc4768dc500a20ed412f806d0502010c65b4025912204a200ec01100721cfc4678baf004a3a6401d800b86aa0ddc47682a31a3635a456d8235003a013c028804100162a7c036861b0d0e12e401f403b803e2a341ce89b91a562762012c01100721cfc4678b4d17521dac1068bdb00761d9401289b913b227cc6388bfd00e500e601c80051d5d00f64768f0700a9001601e80048073015c002402d80b2148c78b8357005a104c03380390835016617f8523182e06bc04580388053185402e4015802a00a202bc01111da3c1c6e2805500b2007c6f5805680b300444768f0700aa37143a088d51afe015c3a088cf175e2ea418f805280af0ddc1aa82ff1122097c1da90df184a0a046fa8ac080ab0a8c476837706aa346c6b48c25042a2b54280800707d204fa029cbcd0ed61d8c1cb8fe70019012614e8aa51ad21fdc04c403b80760d5402c8043153e01b411782911cc2015a01dc3550f062b540248037007619f4155830f15b500f61aa805f00c201fc56a402980be13e404484fc803f26dc00f401180221eec014401191e2015400887bb00ca28c45428a4314da29dc03b8a7f0d262ce450e803d13de02043a2805305e601ec4e24081950a233c5d48767171e281c4eb82ff07cd019602a84ef0e7e1eec46a88050eca1d8c53789ff17860ddc47682a307ce0784180806480f7150c03d808080ab00f402a88f1150a29b44f787bb14fe02343a282ed07ce04a2046c8cf17521d9c5c78a071122275a02ac7bb00aa0bb41f3808c80ab10fc478803d0e86233c5d48baf179a0e5c3b587630eca023400688911fcd00f601e80ec80231eec2c683df00aa01bc7a2825d16462b8c00882ba80fb01c43c1403f808601f2014c03d007e00a2025c6150cba012a046c7650185017606e8f1700ba1cea045c06700590226773801080c3017c3c18ad50d62014402484b1006e0c3c09340298ef61dfc12e802900c22c0c4e040878e72187430d8248810b00d434640838336020a02bc085068a015a042c7390c36010419d40818f76020406c83b109aa2b8a02bc22f21ae0c3c02b83f080e715b42b4834d00e620e2040c7bb1aaa1e14148891080f7068c35c87bb01021af4249807a810703cc298813681030a4412e8d5480ff0144030407d806a00a203dc7bb1222184a000c9010b461cfc2638f19079a235446689091afe2fc41ff850b02e600040cf808e80f30ab4178801e80ef08cc542407583ee12a2038c059008601b2010c043004101be3be877b00862b8a008c02921fa0042035c53d173501a639f88cf169a13ac2b380b68023158c00840618abe004202cc5890021015e2ac801080a3050c008404f82920042021c587002100fe2d88010807b15f4008403b88de004201bc471002100d6234801080430bec01040338a7a00d2013c305004d007611b801c803f0a2c00f402781ea009a014c55d0021009e0fb8d7305d21ce4066841d1d5a028428f40198ec60062001c033000500960198ede803f00cc4e94019806629ea00ac0330aa1003e00783fd051d003e00880191052007c00782ab029608dc30e80150d1e0fbc5ce4015802a00cc00c8829003e05240ad82790052003c155814b0eba00940b580270c3a445400580431ca100a600f803f003220a40a4815b004e003c0a5861d0556050c01280290d2219dc2ae8e4f097209bc492845c8053187461f902f00da002c12c8e50804f00cc84a40158032007c01d803e801f00cc00c8829003e05240a18471004a003c0118a8b004e157439f88cf175200a4361815b04f205ac01e869b002a188c11883d50dde1322014c61b1a6a321a013c0330032003c0118829003e0094238861b0286155c0138b7b02d634dc11a8cf30d1e29dc361873f002b1a44238861b11aa0144402806d0c5e125c792400f803220a400f802508e2186c00a814902861d7401f8321004e1a445bd82790052233c46a8ba9100a188c1ea83d31c820fe40078bc7046a33cc53a4029806601da012ca6b0eba0b1a00fc01910520a8c01980290032009400f875d08e2158c5b3859f0c3620a419e83371f2a08d410387c70e4e111c1e9868702d6290c1fc86c30db2363453b40298032009400f875d004611c42b1856716ce) (ReplayFast.packedGroup 4 0x780010f7201bc35b8b5100e230d2000c04d0002008c00c80010046002c3b2802e800301340028365002200045428a6d177a02c40038a310e7e233c5a680030d221e0c2b384ea800f12940df82f7177a0d9443180d504d229fc0438a9f15aa30941268253068a018a002c00100222a14536801300020044002800b20ed00160008a8514da004453080071462002418080ff13de24b400a8a1d008a00140258a4314ee000c34880170ace002c180806f0f060e6c006861b0c3a3bec35f40178e7e23345f880a9119e2ea45fe8b4d1cd23c7446b889711aa20147728c050c1a0f742d2809c802b19c439f88d5181e233c5a68ba9125a1dac015400780022a14536801100260024000801100be002c83b80150036001a00ac02515da0e041bf82df00510026008800113de271463388cf169a00245188baf05e62a14536892d002e000a004c01100022a145368009002729fc3498002801300044f789c505e6004401e90770012017c00a80030d221e0c00983ed15c5006e019806b0071005e05f80b31dc5003657183670756021401a85f115620862000c00109de00043b2800b1401002600d802d000d0006000800d1d5d000600084a505360034004805b002e141a004c001003a003425281d30012141a00ec4a5177a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  intro h32 h44 h45 h52 h58 h59 h61 h64 h91 h96 h105 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3413,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z947,Z4086,Z947,Z947⟩,Z1752,Z2473⟩,⟨⟨(R u71 Z310 71),Z3722,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1163,Z4162,Z1163,Z1163⟩,(R u6 Z1924 6),Z2739⟩,⟨⟨Z528,Z3908,Z528,Z528⟩,(R u96 (R u91 Z1407 91) 96),(R (R Z2168 u105 105) u122 122),Z2857⟩,⟨⟨(R u71 Z720 71),Z3987,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 (R u91 Z1566 91) 96),Z2360,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3509,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1003,(R Z4114 u45 45),Z1003,Z1003⟩,Z1794,Z2560⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3780,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 Z1252 121),(R u7 Z1967 7),Z2767⟩,⟨⟨Z568,Z3930,Z568,Z568⟩,(R u61 Z1437 61),Z2250,Z2896⟩,⟨⟨(R u96 Z781 96),Z4005,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1622 96),Z2387,Z3293⟩⟩,⟨⟨⟨Z163,Z3613,Z163,Z163⟩,⟨(R u6 Z1069 6),Z4130,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1833,Z2630⟩,⟨⟨Z440,Z3826,Z440,Z440⟩,Z1306,Z2019,(R Z2805 u114 114)⟩,⟨⟨Z613,Z3951,Z613,Z613⟩,Z1486,Z2266,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z847,Z4028,Z847,Z847⟩,Z1640,Z2418,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3660,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1110,Z4146,Z1110,Z1110⟩,Z1880,Z2691⟩,⟨⟨Z478,Z3873,Z478,Z478⟩,(R u91 Z1365 91),Z2061,Z2837⟩,⟨⟨(R u70 Z667 70),Z3969,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1518 96),(R Z2326 u125 125),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z898,Z4055,Z898,Z898⟩,Z1707,Z2439,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z975 u52 52),Z4102,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1768,Z2482⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3752,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1193,Z4166,Z1193,Z1193⟩,(R u70 Z1938 70),(R Z2748 u125 125)⟩,⟨⟨(R Z551 u44 44),Z3917,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 Z1411 91),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2869⟩,⟨⟨(R u71 Z727 71),Z3993,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1571 91),Z2365,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3515,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1034,Z4118,Z1034,Z1034⟩,Z1798,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u65 Z405 65),Z3786,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1260 121),(R u71 Z1991 71),Z2777⟩,⟨⟨Z574,Z3935,Z574,Z574⟩,Z1460,Z2254,Z2903⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4009,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u96 Z1627 96),Z2392,(R u96 Z3297 96)⟩⟩,⟨⟨⟨Z189,Z3635,Z189,Z189⟩,⟨(R u6 Z1077 6),(R Z4134 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1841,(R Z2641 u123 123)⟩,⟨⟨Z453,Z3830,Z453,Z453⟩,Z1316,Z2033,Z2811⟩,⟨⟨Z622,Z3957,Z622,Z622⟩,Z1500,Z2270,Z3095⟩,⟨⟨Z858,Z4034,Z858,Z858⟩,(R u65 Z1673 65),Z2422,Z3318⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3689,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1129 7),(R Z4150 u114 114),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1886,(R Z2695 u114 114)⟩,⟨⟨(R Z500 u27 27),Z3877,(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R u91 Z1373 91) u123 123),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2841⟩,⟨⟨(R u70 Z674 70),Z3973,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1523 96),Z2340,(R u61 (R Z3129 u45 45) 61)⟩,⟨⟨Z911,Z4059,Z911,Z911⟩,Z1721,(R (R Z2458 u44 44) u64 64),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3471,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,(R Z4106 u114 114),Z981,Z981⟩,Z1775,Z2486⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3759,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1200 96),(R u70 Z1946 70),Z2753⟩,⟨⟨Z555,(R Z3922 u45 45),Z555,Z555⟩,Z1415,Z2201,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z739,(R Z3997 u45 45),Z739,Z739⟩,Z1576,Z2371,Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3564,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,Z4122,Z1041,Z1041⟩,Z1812,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z421,Z3792,Z421,Z421⟩,Z1283,(R u71 Z1999 71),Z2787⟩,⟨⟨Z578,Z3940,Z578,Z578⟩,Z1468,Z2258,Z2908⟩,⟨⟨(R u65 Z828 65),Z4013,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1632 96),Z2409,Z3301⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3642,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1093 70),(R Z4138 u45 45),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1848,(R Z2646 u123 123)⟩,⟨⟨Z460,Z3860,Z460,Z460⟩,(R Z1320 u122 122),Z2043,Z2817⟩,⟨⟨Z633,(R Z3961 u45 45),Z633,Z633⟩,(R u96 Z1509 96),Z2274,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z872,Z4044,Z872,Z872⟩,(R u65 Z1685 65),Z2429,Z3327⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3708,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1146 71),Z4154,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1895,Z2700⟩,⟨⟨(R u91 Z506 91),Z3897,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1390,Z2154,Z2846⟩,⟨⟨Z686,Z3977,Z686,Z686⟩,Z1534,Z2345,(R u61 Z3168 61)⟩,⟨⟨Z928,Z4078,Z928,Z928⟩,(R Z1742 u114 114),Z2462,Z3380⟩⟩⟩,⟨⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨Z998,Z4110,Z998,Z998⟩,Z1783,(R u121 Z2529 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3763,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1212,(R u70 Z1951 70),Z2759⟩,⟨⟨Z563,(R Z3926 u114 114),Z563,Z563⟩,(R u96 Z1419 96),(R (R Z2219 u105 105) u123 123),Z2888⟩,⟨⟨(R Z760 u32 32),(R Z4001 u114 114),(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1616 96),Z2379,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3602,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1051 u69 69),Z4126,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1825 u44 44) u52 52),Z2623⟩,⟨⟨Z431,Z3816,Z431,Z431⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z2004 71),(R Z2800 u114 114)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3945,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R Z1478 u125 125),Z2262,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z835 65),Z4018,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1636 96),Z2413,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3652,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1100 70),Z4142,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1852,Z2681⟩,⟨⟨Z469,Z3864,Z469,Z469⟩,(R u91 Z1354 91),Z2051,Z2833⟩,⟨⟨(R u6 Z651 6),(R Z3965 u114 114),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1513,Z2311,(R Z3103 u123 123)⟩,⟨⟨(R Z894 u114 114),Z4049,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1698,Z2433,Z3337⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3716,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1153 71),Z4158,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1909 6),Z2730⟩,⟨⟨(R u91 Z516 91),Z3902,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1403 91),(R (R Z2164 u105 105) u122 122),Z2853⟩,⟨⟨(R u7 Z704 7),Z3981,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1562 96),Z2356,Z3204⟩,⟨⟨(R u91 Z935 91),Z4082,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1746,Z2468,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3417,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z951,Z4087,Z951,Z951⟩,Z1754,Z2474⟩,⟨⟨(R u71 Z311 71),Z3745,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1184 u32 32),Z4163,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1925 6),Z2742⟩,⟨⟨Z532,Z3911,Z532,Z532⟩,(R u96 (R u91 Z1408 91) 96),(R Z2169 u122 122),Z2858⟩,⟨⟨(R u71 Z721 71),Z3988,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 (R u91 Z1567 91) 96),Z2361,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3510,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z4115,Z1004,Z1004⟩,Z1795,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u65 Z396 65),Z3782,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 (R u91 Z1255 91) 121),(R u7 Z1976 7),Z2768⟩,⟨⟨Z569,Z3931,Z569,Z569⟩,Z1456,Z2251,Z2898⟩,⟨⟨(R u96 Z784 96),Z4006,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1623 96),Z2388,(R u96 Z3294 96)⟩⟩,⟨⟨⟨Z164,Z3620,Z164,Z164⟩,⟨(R u6 Z1073 6),Z4131,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1836,Z2632⟩,⟨⟨Z446,Z3827,Z446,Z446⟩,Z1307,Z2023,Z2806⟩,⟨⟨Z616,Z3952,Z616,Z616⟩,Z1487,Z2267,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z849,Z4030,Z849,Z849⟩,(R u1 Z1644 1),Z2419,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3661,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1116 7),(R Z4147 u114 114),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1881,Z2692⟩,⟨⟨Z481,Z3874,Z481,Z481⟩,(R (R u91 Z1370 91) u123 123),Z2063,Z2838⟩,⟨⟨(R u70 Z668 70),Z3970,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1519 96),(R (R Z2327 u105 105) u125 125),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z899,(R Z4056 u114 114),Z899,Z899⟩,Z1710,Z2444,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z976 u52 52),Z4103,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1769,Z2483⟩,⟨⟨Z315,Z3754,Z315,Z315⟩,⟨(R u96 Z1194 96),Z4167,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u70 Z1940 70),(R Z2750 u125 125)⟩,⟨⟨(R Z552 u44 44),Z3918,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u96 Z1412 96),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2875⟩,⟨⟨(R u71 Z729 71),Z3994,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1572 91),Z2366,Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3545,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1035,Z4119,Z1035,Z1035⟩,Z1799,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u65 Z408 65),Z3787,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1261 121),(R u71 Z1993 71),Z2781⟩,⟨⟨Z575,Z3936,Z575,Z575⟩,Z1462,Z2255,Z2904⟩,⟨⟨(R u65 Z821 65),Z4010,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1628 96),Z2399,Z3298⟩⟩,⟨⟨⟨Z190,Z3637,Z190,Z190⟩,⟨(R u70 Z1086 70),(R Z4135 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1842,(R Z2642 u123 123)⟩,⟨⟨Z454,Z3854,Z454,Z454⟩,(R Z1317 u122 122),Z2034,Z2812⟩,⟨⟨Z625,Z3958,Z625,Z625⟩,(R Z1502 u32 32),Z2271,Z3096⟩,⟨⟨Z860,(R Z4039 u45 45),Z860,Z860⟩,(R u65 Z1676 65),Z2424,Z3319⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3690,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1139 71),(R Z4151 u114 114),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1889,(R Z2696 u114 114)⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,(R (R u91 Z1374 91) u123 123),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2843⟩,⟨⟨(R u70 Z676 70),Z3974,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1525,Z2341,Z3158⟩,⟨⟨(R Z919 u27 27),Z4060,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1724,(R Z2459 u64 64),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z4107,Z984,Z984⟩,Z1777,Z2487⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3760,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1202,(R u70 Z1947 70),Z2754⟩,⟨⟨Z556,Z3923,Z556,Z556⟩,Z1416,Z2203,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z743,(R Z3998 u45 45),Z743,Z743⟩,(R u91 Z1578 91),Z2372,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3568,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1043,(R Z4123 u45 45),Z1043,Z1043⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2617 u49 49) u52 52)⟩,⟨⟨Z424,Z3801,Z424,Z424⟩,Z1286,(R u71 Z2000 71),Z2788⟩,⟨⟨Z579,Z3942,Z579,Z579⟩,Z1471,Z2259,Z2909⟩,⟨⟨(R u65 Z830 65),Z4014,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1633 96),Z2410,Z3302⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3644,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1095 70),(R Z4139 u45 45),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1849,Z2678⟩,⟨⟨Z463,Z3861,Z463,Z463⟩,(R Z1321 u122 122),Z2045,Z2823⟩,⟨⟨(R u6 Z644 6),(R Z3962 u45 45),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1510 96),Z2275,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z873,Z4045,Z873,Z873⟩,(R Z1687 u105 105),Z2430,Z3331⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3710,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1148 71),Z4155,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1900 u69 69),(R Z2723 u49 49)⟩,⟨⟨Z507,Z3898,Z507,Z507⟩,Z1391,Z2156,Z2847⟩,⟨⟨(R u7 Z691 7),Z3978,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1555 u27 27) u32 32),(R Z2351 u45 45),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u91 Z929 91),Z4079,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1743 u114 114),Z2464,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3491,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1000,Z4111,Z1000,Z1000⟩,Z1784,(R u121 Z2531 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3775,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 (R u91 Z1246 91) 121),Z1952,Z2764⟩,⟨⟨Z565,Z3927,Z565,Z565⟩,(R u96 Z1420 96),(R (R Z2220 u105 105) u123 123),Z2889⟩,⟨⟨(R u96 Z771 96),(R Z4002 u114 114),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1617 96),Z2380,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z141,Z3603,Z141,Z141⟩,⟨(R Z1053 u69 69),Z4127,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1826,Z2624⟩,⟨⟨Z433,Z3817,Z433,Z433⟩,(R (R Z1294 u25 25) u58 58),Z2005,(R Z2801 u114 114)⟩,⟨⟨Z609,Z3946,Z609,Z609⟩,(R Z1479 u125 125),Z2263,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z837 65),(R Z4023 u45 45),(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1637 96),Z2414,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3653,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1102 70),Z4143,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1874 u5 5) u45 45),Z2682⟩,⟨⟨Z472,Z3866,Z472,Z472⟩,(R u91 Z1359 91),Z2054,Z2834⟩,⟨⟨(R u6 Z653 6),(R Z3966 u114 114),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1514,Z2317,(R Z3104 u122 122)⟩,⟨⟨(R Z895 u114 114),Z4051,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1699,Z2434,Z3339⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3718,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1155 71),Z4159,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1918 6),Z2732⟩,⟨⟨(R u91 Z519 91),Z3904,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1404 91),(R Z2165 u105 105),Z2854⟩,⟨⟨(R u7 Z706 7),Z3982,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1563 96),Z2357,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z937,(R Z4083 u114 114),Z937,Z937⟩,Z1748,Z2469,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,Z4088,Z952,Z952⟩,Z1760,Z2475⟩,⟨⟨(R u71 Z312 71),Z3746,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1190,Z4164,Z1190,Z1190⟩,Z1926,Z2745⟩,⟨⟨Z544,Z3912,Z544,Z544⟩,(R u91 Z1409 91),Z2170,Z2859⟩,⟨⟨(R u71 Z723 71),Z3991,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1569 96),Z2362,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3512,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1031,(R Z4116 u114 114),Z1031,Z1031⟩,Z1796,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3783,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 (R u91 Z1257 91) 121),(R u7 Z1978 7),Z2770⟩,⟨⟨Z571,Z3932,Z571,Z571⟩,Z1457,Z2252,Z2899⟩,⟨⟨Z787,Z4007,Z787,Z787⟩,(R u96 Z1625 96),Z2389,Z3295⟩⟩,⟨⟨⟨Z187,Z3629,Z187,Z187⟩,⟨(R u6 Z1074 6),(R Z4132 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1837,Z2636⟩,⟨⟨Z450,Z3828,Z450,Z450⟩,Z1309,Z2025,Z2807⟩,⟨⟨Z618,Z3955,Z618,Z618⟩,Z1488,Z2268,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z854,Z4031,Z854,Z854⟩,(R (R Z1661 u41 41) u49 49),Z2420,Z3311⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3665,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1120 7),(R Z4148 u114 114),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1883,Z2693⟩,⟨⟨Z487,Z3875,Z487,Z487⟩,(R (R u91 Z1371 91) u123 123),Z2117,Z2839⟩,⟨⟨(R u70 Z670 70),Z3971,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1520 96),(R (R Z2328 u105 105) u125 125),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z902,Z4057,Z902,Z902⟩,Z1715,Z2450,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z977 u52 52),(R Z4104 u45 45),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1773,Z2484⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3756,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1196,(R u70 Z1941 70),(R Z2751 u125 125)⟩,⟨⟨(R Z553 u44 44),Z3920,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u96 Z1413 96),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3995,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1573 91),Z2367,Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3546,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1037,Z4120,Z1037,Z1037⟩,Z1800,Z2594⟩,⟨⟨(R u65 Z411 65),Z3789,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1269,(R u71 Z1994 71),Z2782⟩,⟨⟨Z576,Z3937,Z576,Z576⟩,Z1465,Z2256,Z2906⟩,⟨⟨(R u65 Z824 65),Z4011,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1629 96),Z2401,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3639,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1089 70),(R Z4136 u45 45),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1846,(R Z2644 u123 123)⟩,⟨⟨Z457,Z3858,Z457,Z457⟩,(R Z1318 u122 122),Z2038,Z2813⟩,⟨⟨(R Z627 u69 69),Z3959,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1505 u32 32),Z2272,Z3097⟩,⟨⟨Z863,Z4040,Z863,Z863⟩,(R u65 Z1679 65),Z2425,Z3320⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3696,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1142 71),(R Z4152 u114 114),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1890,(R Z2697 u114 114)⟩,⟨⟨(R u91 Z503 91),Z3881,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1375,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2844⟩,⟨⟨(R u70 Z677 70),Z3975,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1526,Z2342,(R u61 Z3166 61)⟩,⟨⟨Z925,Z4061,Z925,Z925⟩,Z1730,(R (R Z2460 u44 44) u64 64),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3477,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z4108,Z986,Z986⟩,Z1778,(R u121 Z2525 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3761,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u96 Z1204 96),(R u70 Z1949 70),Z2755⟩,⟨⟨Z557,Z3924,Z557,Z557⟩,Z1417,Z2214,Z2886⟩,⟨⟨Z746,Z3999,Z746,Z746⟩,(R u91 Z1579 91),Z2374,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3569,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1045,Z4124,Z1045,Z1045⟩,(R (R Z1823 u44 44) u52 52),(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z425,Z3803,Z425,Z425⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z2002 71),Z2793⟩,⟨⟨Z580,Z3943,Z580,Z580⟩,(R Z1476 u125 125),Z2260,Z2910⟩,⟨⟨(R u65 Z832 65),Z4015,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1634 96),Z2411,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3645,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1097 70),(R Z4140 u114 114),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1850,Z2679⟩,⟨⟨Z466,Z3862,Z466,Z466⟩,(R u91 Z1349 91),Z2048,Z2824⟩,⟨⟨(R u6 Z648 6),Z3963,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1511 96),Z2304,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z876,Z4046,Z876,Z876⟩,Z1693,Z2431,Z3333⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3712,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1150 71),Z4156,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1901 u69 69),Z2727⟩,⟨⟨(R u91 Z510 91),Z3900,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1395,Z2158,Z2849⟩,⟨⟨(R u7 Z695 7),Z3979,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1558 u32 32),(R Z2352 u45 45),Z3198⟩,⟨⟨Z931,Z4080,Z931,Z931⟩,(R Z1744 u114 114),Z2465,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3498,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1001,Z4112,Z1001,Z1001⟩,Z1786,(R u121 Z2532 121)⟩,⟨⟨Z368,Z3776,Z368,Z368⟩,(R u121 Z1249 121),Z1958,Z2765⟩,⟨⟨Z566,Z3928,Z566,Z566⟩,Z1421,(R Z2221 u123 123),Z2890⟩,⟨⟨(R u96 Z775 96),Z4003,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1618 96),Z2381,Z3291⟩⟩,⟨⟨⟨Z161,Z3608,Z161,Z161⟩,⟨(R Z1055 u69 69),Z4128,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1828,Z2626⟩,⟨⟨Z434,Z3820,Z434,Z434⟩,(R Z1295 u58 58),Z2011,(R Z2802 u114 114)⟩,⟨⟨Z610,Z3947,Z610,Z610⟩,(R Z1480 u125 125),Z2264,Z3052⟩,⟨⟨Z840,(R Z4025 u114 114),Z840,Z840⟩,(R u96 Z1638 96),Z2415,Z3307⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3656,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1103 70),Z4144,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1876 u5 5) u45 45),Z2683⟩,⟨⟨Z473,Z3868,Z473,Z473⟩,(R u91 Z1360 91),Z2059,Z2835⟩,⟨⟨(R u70 Z661 70),Z3967,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1516,(R (R Z2323 u105 105) u125 125),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R Z896 u114 114),Z4053,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1701,Z2435,Z3341⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3719,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1156 71),Z4160,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1920 6),Z2736⟩,⟨⟨Z522,Z3906,Z522,Z522⟩,(R u91 Z1405 91),(R (R Z2166 u105 105) u122 122),Z2855⟩,⟨⟨(R u71 Z714 71),Z3983,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1564 96),Z2358,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u91 Z939 91),Z4084,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1749,Z2470,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z973 u52 52),Z4089,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1763,Z2479⟩,⟨⟨(R u71 Z313 71),Z3749,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u96 Z1191 96),Z4165,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u70 Z1935 70),(R Z2747 u125 125)⟩,⟨⟨(R Z550 u44 44),Z3916,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1410 91),Z2188,Z2862⟩,⟨⟨(R u71 Z726 71),Z3992,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1570 96),Z2363,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3514,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1032,Z4117,Z1032,Z1032⟩,Z1797,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u65 Z402 65),Z3784,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z1988 71),Z2771⟩,⟨⟨Z572,Z3934,Z572,Z572⟩,Z1459,Z2253,Z2902⟩,⟨⟨(R u1 Z795 1),Z4008,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1626 96),Z2390,Z3296⟩⟩,⟨⟨⟨Z188,Z3633,Z188,Z188⟩,⟨(R u6 Z1076 6),(R (R Z4133 u45 45) u114 114),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1839,Z2639⟩,⟨⟨Z451,Z3829,Z451,Z451⟩,Z1312,Z2028,Z2808⟩,⟨⟨Z619,Z3956,Z619,Z619⟩,Z1499,Z2269,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z856,Z4032,Z856,Z856⟩,(R u65 Z1670 65),Z2421,Z3317⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3675,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1127 7),(R Z4149 u114 114),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1884,(R Z2694 u114 114)⟩,⟨⟨(R Z495 u27 27),Z3876,(R Z495 u27 27),(R Z495 u27 27)⟩,(R (R u91 Z1372 91) u123 123),Z2135,Z2840⟩,⟨⟨(R u70 Z673 70),Z3972,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1522 96),Z2329,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z905,Z4058,Z905,Z905⟩,Z1720,(R (R Z2456 u44 44) u64 64),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3441,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z4105,Z978,Z978⟩,Z1774,Z2485⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3758,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1198 96),(R u70 Z1944 70),(R Z2752 u125 125)⟩,⟨⟨Z554,(R Z3921 u45 45),Z554,Z554⟩,(R u96 Z1414 96),(R (R Z2195 u44 44) u59 59),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z732 71),Z3996,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1575,Z2369,Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3550,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1039,Z4121,Z1039,Z1039⟩,Z1803,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R Z417 u105 105),Z3791,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1280,(R u71 Z1997 71),Z2783⟩,⟨⟨Z577,Z3938,Z577,Z577⟩,Z1466,Z2257,Z2907⟩,⟨⟨(R u65 Z826 65),Z4012,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1631 96),(R Z2408 u45 45),(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3641,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1091 70),(R Z4137 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1847,(R Z2645 u123 123)⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,(R Z1319 u122 122),Z2042,Z2815⟩,⟨⟨(R Z628 u69 69),Z3960,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1508 96),Z2273,Z3098⟩,⟨⟨Z866,Z4043,Z866,Z866⟩,(R u65 Z1682 65),Z2427,Z3321⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3707,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1144 71),Z4153,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1892,(R Z2699 u114 114)⟩,⟨⟨Z504,Z3883,Z504,Z504⟩,Z1389,(R (R Z2143 u44 44) u58 58),Z2845⟩,⟨⟨(R u70 Z679 70),Z3976,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1532,Z2343,(R u61 Z3167 61)⟩,⟨⟨(R u91 Z926 91),Z4062,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1741,(R (R Z2461 u44 44) u64 64),Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3488,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z990,Z4109,Z990,Z990⟩,Z1780,(R u121 Z2528 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3762,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1207 96),(R u70 Z1950 70),Z2758⟩,⟨⟨Z560,(R Z3925 u114 114),Z560,Z560⟩,(R u96 Z1418 96),(R (R Z2217 u105 105) u123 123),Z2887⟩,⟨⟨Z752,Z4000,Z752,Z752⟩,(R u96 Z1615 96),Z2377,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1048,(R Z4125 u114 114),Z1048,Z1048⟩,(R (R Z1824 u44 44) u52 52),Z2621⟩,⟨⟨Z428,Z3810,Z428,Z428⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z2003 71),Z2794⟩,⟨⟨Z592,Z3944,Z592,Z592⟩,(R Z1477 u125 125),Z2261,Z2911⟩,⟨⟨(R u65 Z834 65),Z4016,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1635 96),Z2412,Z3304⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3647,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1099 70),Z4141,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1851,Z2680⟩,⟨⟨Z468,Z3863,Z468,Z468⟩,(R u91 Z1351 91),Z2049,Z2830⟩,⟨⟨(R u6 Z650 6),Z3964,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1512,Z2306,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z882,Z4047,Z882,Z882⟩,Z1696,Z2432,Z3335⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3713,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1152 71),Z4157,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1905,Z2729⟩,⟨⟨Z513,Z3901,Z513,Z513⟩,(R u96 (R u91 Z1402 91) 96),Z2161,Z2850⟩,⟨⟨(R u7 Z703 7),Z3980,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 (R u91 Z1561 91) 96),(R Z2353 u45 45),Z3200⟩,⟨⟨(R u91 Z933 91),(R Z4081 u45 45),(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1745 u114 114),Z2467,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3500,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1002,Z4113,Z1002,Z1002⟩,Z1789,(R Z2537 u114 114)⟩,⟨⟨(R u1 Z370 1),Z3778,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1251 121),(R u7 Z1965 7),Z2766⟩,⟨⟨Z567,Z3929,Z567,Z567⟩,Z1428,(R (R Z2222 u105 105) u123 123),Z2892⟩,⟨⟨(R u96 Z777 96),Z4004,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1620 96),Z2382,Z3292⟩⟩,⟨⟨⟨Z162,Z3610,Z162,Z162⟩,⟨Z1057,Z4129,Z1057,Z1057⟩,Z1831,Z2627⟩,⟨⟨Z437,Z3823,Z437,Z437⟩,Z1301,Z2017,(R Z2804 u114 114)⟩,⟨⟨Z612,Z3948,Z612,Z612⟩,Z1481,Z2265,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z845,Z4027,Z845,Z845⟩,(R u96 Z1639 96),Z2416,(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3658,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1105,Z4145,Z1105,Z1105⟩,(R (R Z1878 u5 5) u45 45),Z2690⟩,⟨⟨Z474,Z3872,Z474,Z474⟩,(R u91 Z1362 91),Z2060,Z2836⟩,⟨⟨(R u70 Z664 70),Z3968,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1517,(R (R Z2325 u105 105) u125 125),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R Z897 u114 114),(R Z4054 u45 45),(R Z897 u114 114),(R Z897 u114 114)⟩,Z1705,Z2437,Z3351⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3721,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1158,Z4161,Z1158,Z1158⟩,(R u6 Z1923 6),Z2738⟩,⟨⟨Z527,Z3907,Z527,Z527⟩,(R u96 (R u91 Z1406 91) 96),(R (R Z2167 u105 105) u122 122),Z2856⟩,⟨⟨(R u71 Z717 71),Z3984,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 (R u91 Z1565 91) 96),Z2359,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u91 Z942 91),Z4085,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1751,Z2472,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
