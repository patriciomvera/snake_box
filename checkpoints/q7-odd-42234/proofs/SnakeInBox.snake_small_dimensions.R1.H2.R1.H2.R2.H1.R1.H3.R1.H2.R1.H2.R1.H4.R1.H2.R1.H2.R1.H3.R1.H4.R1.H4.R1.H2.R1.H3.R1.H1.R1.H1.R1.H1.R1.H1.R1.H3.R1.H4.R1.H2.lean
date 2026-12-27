import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 102266661453876) (lf 548899) (lf 548899)) (lf 12819226791) (lf 8781650092566125297862) (lf 1728691)) (node (node (lf 1187977) (lf 126459138850916) (lf 1187977) (lf 1187977)) (lf 16711622825) (lf 14967070935) (lf 3195149)) (node (lf 12684861589) (lf 12953575611) (lf 131407277777095) (lf 3375473)) (node (lf 11745435815) (lf 98530627489893313900199942) (lf 139104396091621) (lf 1785863))) (node (node (node (lf 1351813) (lf 14631256122) (lf 1351813) (lf 1351813)) (lf 1482931) (lf 5704818709) (lf 1702429936700964922)) (node (node (lf 46732801122323) (lf 138554572243056) (lf 46732801122323) (lf 46732801122323)) (lf 105016045559979) (lf 9371950412022486253726) (lf 3162407)) (node (lf 12819095703) (lf 1581121) (lf 132506789404841) (lf 3391869)) (node (lf 101716168319113) (lf 128106595147973) (lf 62129856897071) (lf 12080021521))) (node (node (node (lf 630801) (lf 139650862661696) (lf 630801) (lf 630801)) (lf 846777897163571364) (lf 8120885273) (lf 140754603065534)) (node (lf 10671546515) (lf 68723839311931) (lf 15369789635) (lf 3277119)) (node (lf 12013838499) (lf 9445602264933595545760) (lf 8855486620552901755048) (lf 12885991488)) (node (lf 129204361715875) (lf 129207314768067) (lf 140203773485263) (lf 16644186232))) (node (node (node (lf 647215) (lf 17046683732) (lf 647215) (lf 647215)) (lf 66524816023605) (lf 999920078253867162) (lf 17249050865)) (node (lf 120407194820755) (lf 139101174472877) (lf 130307766132933) (lf 3162463)) (node (lf 99517413531813) (lf 55530505183301) (lf 62129722712165) (lf 16912523388)) (node (lf 12684992677) (lf 15906480325) (lf 132507192107241) (lf 131951596797976)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 14027448521) (lf 141303956185273)) (node (node (lf 1812111379) (lf 138553766936676) (lf 1812111379) (lf 1812111379)) (lf 136902151184565) (lf 14967038159) (lf 3326221)) (node (lf 2214846491) (lf 12953575599) (lf 131407143297191) (lf 3482023)) (node (lf 15503515811) (lf 127008023060679) (lf 139104127590573) (lf 15435874311))) (node (node (node (lf 581639) (lf 131953878499386) (lf 581639) (lf 581639)) (lf 1532083) (lf 1540282755446259734) (lf 140754468831452)) (node (node (lf 99516071190675) (lf 139654889193596) (lf 99516071190675) (lf 99516071190675)) (lf 103916399583387) (lf 14966988961) (lf 3375401)) (node (lf 10805829789) (lf 11806208975238779568176) (lf 136905372803301) (lf 3383707)) (node (lf 8560118009301034123428) (lf 128106595131529) (lf 69826438291535) (lf 13422362641))) (node (node (node (lf 1679505) (lf 128656283091016) (lf 1679505) (lf 1679505)) (lf 846777897163456660) (lf 8120770585) (lf 141304359002353)) (node (lf 7895918115861830975622) (lf 106115557187765) (lf 15504007331) (lf 3473729)) (node (lf 15235080355) (lf 4765294659) (lf 131407546245323) (lf 14362001413)) (node (lf 1053937981860438178) (lf 5436448837) (lf 9372026984762366017742) (lf 17046839422))) (node (node (node (lf 1695889) (lf 128657222615126) (lf 1695889) (lf 1695889)) (lf 35737953443865) (lf 1567320846287601692) (lf 141303956250817)) (node (lf 981871590655615122) (lf 7084401006900703232156) (lf 1062977070778040516) (lf 3391845)) (node (lf 6641602578041397330052) (lf 125907571876035) (lf 62129722662989) (lf 10200743943)) (node (lf 1433647) (lf 5436465223) (lf 132507192074417) (lf 98967321215016)))) (node (node (node (node (lf 1335443) (lf 131953475846196) (lf 1335443) (lf 1335443)) (lf 132504104607919) (lf 16174948553) (lf 16712007864)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (lf 106115288604825) (lf 17114587295) (lf 3260687)) (node (lf 6375596055) (lf 12819325103) (lf 1071984270166769830) (lf 3408249)) (node (lf 31339370061863) (lf 7896134315035445444742) (lf 9298240007368015970476) (lf 16643981319))) (node (node (node (lf 1630343) (lf 12885590080) (lf 1630343) (lf 1630343)) (lf 12550824083) (lf 122060220809366) (lf 1153060608667254972)) (node (lf 810733704834072708) (lf 102816351084699) (lf 140752388325584) (lf 3162411)) (node (lf 12953329821) (lf 106115691421857) (lf 136904835899561) (lf 1106053)) (node (lf 1400875) (lf 1044949476249747592) (lf 132507192090831) (lf 14362001425))) (node (node (node (lf 1417373) (lf 14362001492) (lf 1417373) (lf 1417373)) (lf 104465954128038) (lf 121510733439179) (lf 17249067257)) (node (lf 720660063086346376) (lf 103916399665325) (lf 1876069) (lf 3227975)) (node (lf 29140078370853) (lf 13624729795) (lf 131407411765419) (lf 15301640197)) (node (lf 7315267629) (lf 14027432139) (lf 9372026984762097385646) (lf 105563317338136))) (node (node (node (lf 1433759) (lf 139652339056726) (lf 1433759) (lf 1433759)) (lf 12953526453) (lf 139103053766861) (lf 3162371)) (node (lf 4093878293) (lf 9298010295745849426076) (lf 1062977070777794724) (lf 3359079)) (node (lf 8412526040113757855876) (lf 8412634141899923931268) (lf 139104396091627) (lf 12482723847)) (node (lf 7449468967) (lf 14966989007) (lf 141303419314385) (lf 117659019165736)))) (node (node (node (node (lf 303109) (lf 105565599039546) (lf 303109) (lf 303109)) (lf 7084346957107568115856) (lf 14430134419) (lf 1024059)) (node (node (lf 14161240211) (lf 136355146301546) (lf 14161240211) (lf 14161240211)) (lf 9150449853405299277976) (lf 140202699612367) (lf 3162395)) (node (lf 14966595743) (lf 140200551866527) (lf 128108608659657) (lf 3539321)) (node (lf 10920724719606218129416) (lf 8486466157489704943750) (lf 62129856929895) (lf 17046757502))) (node (node (node (lf 6198790635083801870468) (lf 128655746220096) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1387139475112755220) (lf 5839167561) (lf 141304358887615)) (node (lf 118207768879251) (lf 846779546229620890) (lf 140752388227232) (lf 3424565)) (node (lf 2617548835) (lf 106115557171361) (lf 132506789159081) (lf 11275378728)) (node (lf 102815948431523) (lf 120410282221763) (lf 140203907735727) (lf 15301640209))) (node (node (node (lf 253969) (lf 15704342612) (lf 253969) (lf 253969)) (lf 104465551376534) (lf 122610245066907) (lf 17249067201)) (node (lf 1270031589472165906) (lf 139100906021021) (lf 195719848296484) (lf 3342673)) (node (lf 125905424130211) (lf 8338874188302428700867) (lf 1071986469458493610) (lf 15704563818)) (node (lf 12684992683) (lf 14027432133) (lf 1657386792662171696) (lf 14630977560))) (node (node (node (lf 139273) (lf 16107913328) (lf 139273) (lf 139273)) (lf 12953526441) (lf 1826911) (lf 3449251)) (node (lf 14832345243) (lf 69823350956091) (lf 196819494158374) (lf 3506535)) (node (lf 10846892702916925472774) (lf 1630279) (lf 130307900350669) (lf 688135)) (node (lf 16040468655) (lf 16040714443) (lf 9445818464107209818288) (lf 131952670539816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105565196386356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 1712209) (lf 15168323762)) (node (node (lf 1319057) (lf 128658162139236) (lf 1319057) (lf 1319057)) (lf 16711622809) (lf 14967070927) (lf 3244301)) (node (lf 14832345237) (lf 106115691405487) (lf 131407277777063) (lf 3408241)) (node (lf 15503532199) (lf 118210990497987) (lf 139104396091597) (lf 1785991))) (node (node (node (lf 1613957) (lf 125356808634426) (lf 1613957) (lf 1613957)) (lf 12550840499) (lf 1531274456545656852) (lf 2072701)) (node (node (lf 46732801155093) (lf 139654083887216) (lf 46732801155093) (lf 46732801155093)) (lf 105016045559963) (lf 17248805085) (lf 3227943)) (node (lf 14966579351) (lf 35738356260913) (lf 136904835915977) (lf 3416479)) (node (lf 128105521160357) (lf 128107132035271) (lf 69826572574799) (lf 12080783412))) (node (node (node (lf 630813) (lf 13422461000) (lf 630813) (lf 630813)) (lf 846777897163571348) (lf 8120868937) (lf 140754602934462)) (node (lf 118208171532435) (lf 35738221977645) (lf 15369789603) (lf 3350935)) (node (lf 15235063971) (lf 9445602264933595480224) (lf 9150634525732254580904) (lf 13422862408)) (node (lf 129205167055019) (lf 981897982156300482) (lf 140203773485231) (lf 16912449553))) (node (node (node (lf 9961593105864873607174) (lf 14631485526) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 31339638497305) (lf 999920078253801626) (lf 141304224686273)) (node (lf 120409073901723) (lf 139101174472861) (lf 130307766132901) (lf 3318163)) (node (lf 125905692598437) (lf 55531042054213) (lf 68727060930667) (lf 17046683653)) (node (lf 15906218149) (lf 15906611405) (lf 132507192107217) (lf 136349643374616)))) (node (node (node (node (lf 1204359) (lf 14631206964) (lf 1204359) (lf 1204359)) (lf 62126769446959) (lf 16174948559) (lf 17181909224)) (node (node (lf 1234000593027235859) (lf 139653278580836) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 101716973658265) (lf 17114587351) (lf 3162383)) (node (lf 4228128799) (lf 12953575583) (lf 1071984270166999238) (lf 3539313)) (node (lf 15503581351) (lf 118211393151171) (lf 9298240007368016167116) (lf 15436144742))) (node (node (node (lf 1122439) (lf 136351925076026) (lf 1122439) (lf 1122439)) (lf 1466531) (lf 122609976631447) (lf 140754468831420)) (node (lf 99516339658901) (lf 105015911276715) (lf 17248805025) (lf 3408169)) (node (lf 10805829785) (lf 11806208975238779568160) (lf 132506789388489) (lf 3441023)) (node (lf 8560081976655523119240) (lf 1044949476249747652) (lf 69826438291503) (lf 13422960712))) (node (node (node (lf 1286277) (lf 136352864600136) (lf 1286277) (lf 1286277)) (lf 12819308723) (lf 122610379350227) (lf 17249067261)) (node (lf 2214797321) (lf 106115557187757) (lf 15772442819) (lf 3522881)) (node (lf 8338730055520019054755) (lf 13356277955) (lf 131407546245291) (lf 14362386518)) (node (lf 1053944579064422562) (lf 6241787981) (lf 9372026984762366017710) (lf 92369177608216))) (node (node (node (lf 1302663) (lf 131955757547606) (lf 1302663) (lf 1302663)) (lf 66524816023593) (lf 14832853197) (lf 17249018049)) (node (lf 1286173) (lf 9298023808194401697964) (lf 1062977070778040484) (lf 3424613)) (node (lf 8412490009117514285188) (lf 125907840311491) (lf 62129722662957) (lf 10201653272)) (node (lf 3288719399) (lf 6375989319) (lf 141303419347177) (lf 102265856147496)))) (node (node (node (node (lf 1597587) (lf 136351522422836) (lf 1597587) (lf 1597587)) (lf 106114751766697) (lf 8855378520966094717072) (lf 140754200363192)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 136902151184553) (lf 122610245099727) (lf 3293455)) (node (lf 10805829787) (lf 12819325087) (lf 1071983720075411622) (lf 3424633)) (node (lf 10920724719606218145828) (lf 8486430125394151096454) (lf 9298226494919463764140) (lf 16644104312))) (node (node (node (lf 1122313) (lf 117660629778496) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 118211594469526) (lf 2089087)) (node (lf 1237015) (lf 855787295844221098) (lf 122060556337312) (lf 3244331)) (node (lf 12953329817) (lf 106115691389089) (lf 128108474212521) (lf 1089553)) (node (lf 10994736874783114616866) (lf 1044949476249731208) (lf 132507192090799) (lf 14362484822))) (node (node (node (lf 1679517) (lf 1785940) (lf 1679517) (lf 1679517)) (lf 104465954128022) (lf 121510733439131) (lf 141304358969537)) (node (lf 828746454143238280) (lf 103916399665309) (lf 59930162274341) (lf 3342663)) (node (lf 55528894308389) (lf 14161600707) (lf 129207851638955) (lf 15301910628)) (node (lf 7315365933) (lf 13758980293) (lf 1974385) (lf 109961363914776))) (node (node (node (lf 1695903) (lf 15302606948) (lf 1695903) (lf 1695903)) (lf 12416622761) (lf 139103053766813) (lf 3219847)) (node (lf 10805813403) (lf 9298023808193998979228) (lf 1892455) (lf 3408231)) (node (lf 1368103) (lf 1026930679425286276) (lf 132507057873101) (lf 12483354682)) (node (lf 7449600047) (lf 16040730831) (lf 141303419314353) (lf 14631108648)))) (node (node (node (node (lf 565253) (lf 109963645616186) (lf 565253) (lf 565253)) (lf 8855301943827497320592) (lf 14698569923) (lf 1040491)) (node (node (lf 7748434236364146507923) (lf 138554169589866) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1531963) (lf 140202699612319) (lf 3195163)) (node (lf 10671579287) (lf 17114325167) (lf 128108608659625) (lf 3187075)) (node (lf 128104447402149) (lf 1646665) (lf 69826572574827) (lf 10200743953))) (node (node (node (lf 7379454313395251101828) (lf 131954281152576) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1387141674136010772) (lf 8120885333) (lf 141304358756543)) (node (lf 10671562903) (lf 855786745484361882) (lf 140752254009504) (lf 3473717)) (node (lf 2885984291) (lf 141300197728417) (lf 136904835670185) (lf 12080685108)) (node (lf 129204227498147) (lf 129207314784459) (lf 140203773485287) (lf 15435874321))) (node (node (node (lf 385041) (lf 16107044948) (lf 385041) (lf 385041)) (lf 1515577) (lf 122610245001371) (lf 141304224751857)) (node (lf 120407194837147) (lf 106115557138605) (lf 130307766132963) (lf 3391829)) (node (lf 99517413499043) (lf 1613893) (lf 1062978719843958954) (lf 16107217008)) (node (lf 15906218155) (lf 14832771277) (lf 13577312605488510795824) (lf 125354526933016))) (node (node (node (lf 270353) (lf 16644784248) (lf 270353) (lf 270353)) (lf 12953526425) (lf 69825364418639) (lf 3482023)) (node (lf 10805813397) (lf 69823350956079) (lf 1612349146650951718) (lf 3178861)) (node (lf 96218610196643) (lf 56630151028807) (lf 130307900350637) (lf 1106004)) (node (lf 11745452199) (lf 14966972615) (lf 9445818464106941382832) (lf 136350717116456))))) (node (node (node (node (node (lf 1204357) (lf 109963242962996) (lf 1204357) (lf 1204357)) (lf 16040583343) (lf 12396576851988690042896) (lf 2039929)) (node (node (lf 1450129) (lf 131956697071716) (lf 1450129) (lf 1450129)) (lf 106115288703145) (lf 17114587355) (lf 3260685)) (node (lf 14832607389) (lf 106115691405471) (lf 128108608413863) (lf 3441009)) (node (lf 11745419427) (lf 127007083520195) (lf 139104396091565) (lf 15301640199))) (node (node (node (lf 188423) (lf 126456320278586) (lf 188423) (lf 188423)) (lf 12148170915) (lf 1761367) (lf 1711436585126035516)) (node (node (lf 46732801187861) (lf 138555109113976) (lf 46732801187861) (lf 46732801187861)) (lf 103916399648939) (lf 14967087265) (lf 3309863)) (node (lf 14966841503) (lf 35738356228145) (lf 136904835915945) (lf 3441021)) (node (lf 128104447385737) (lf 128106595147913) (lf 69826438324327) (lf 12482723857))) (node (node (node (lf 9887797121271134814212) (lf 117661166649416) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 828761849185206420) (lf 5704851481) (lf 140203706269886)) (node (lf 14429642899) (lf 35738221977629) (lf 15772475619) (lf 3408193)) (node (lf 11476983971) (lf 9445602264933327044768) (lf 9150666052579047833768) (lf 688133)) (node (lf 129205167022243) (lf 1053955576194228418) (lf 140203773452495) (lf 16912621692))) (node (node (node (lf 1302673) (lf 125358687682646) (lf 1302673) (lf 1302673)) (lf 66524279119913) (lf 990912328639266970) (lf 17249050817)) (node (lf 120409073868947) (lf 139100905971885) (lf 128108474179749) (lf 3514795)) (node (lf 125906229469349) (lf 55531042086981) (lf 68726792478821) (lf 17046741118)) (node (lf 15906349229) (lf 8707854109071898132676) (lf 141303419363561) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 125356405981236) (lf 1335431) (lf 1335431)) (lf 62126769446953) (lf 14027432137) (lf 140754200363192)) (node (node (lf 10134659219) (lf 128658296356966) (lf 10134659219) (lf 10134659219)) (lf 136901614280873) (lf 14967038111) (lf 3211535)) (node (lf 6375612447) (lf 17114341567) (lf 1071984270166999206) (lf 3252619)) (node (lf 8486285992611741450374) (lf 127008023044291) (lf 9298240007368016167084) (lf 15704580202))) (node (node (node (lf 1237127) (lf 138550948364346) (lf 1237127) (lf 1237127)) (lf 1466515) (lf 122609976533143) (lf 140754468700348)) (node (lf 702645114753925252) (lf 105015911276699) (lf 17248788689) (lf 3424553)) (node (lf 12953329823) (lf 11806208975238511067168) (lf 132506789388457) (lf 3473791)) (node (lf 8560118005452542083208) (lf 936859236700815496) (lf 132507192090855) (lf 688145))) (node (node (node (lf 1417349) (lf 138551887888456) (lf 1417349) (lf 1417349)) (lf 12819308711) (lf 122610379350219) (lf 141304359002305)) (node (lf 88520954929301) (lf 106115557187741) (lf 15772442787) (lf 3547567)) (node (lf 1351717) (lf 13624713411) (lf 130307900137643) (lf 1785861)) (node (lf 3020251173) (lf 7315529805) (lf 8855513644349823500462) (lf 98966247473176))) (node (node (node (lf 1433735) (lf 136353804124246) (lf 1433735) (lf 1433735)) (lf 66524816023577) (lf 16980353243) (lf 17248952513)) (node (lf 2214830101) (lf 9298023808194401697948) (lf 1044961022799544484) (lf 3457381)) (node (lf 8412526037914533249156) (lf 125907840344261) (lf 110016824881924623630434348) (lf 11275395112)) (node (lf 7449485359) (lf 14027448523) (lf 132507057856721) (lf 105564391079976)))) (node (node (node (node (lf 1597603) (lf 138550545711156) (lf 1597603) (lf 1597603)) (lf 132504104607917) (lf 14698602707) (lf 1040509)) (node (node (lf 14161207443) (lf 139653412798566) (lf 14161207443) (lf 14161207443)) (lf 136902151184537) (lf 140202699612375) (lf 3522835)) (node (lf 10805829783) (lf 17114325179) (lf 132506789404901) (lf 3449251)) (node (lf 10920688686960707141640) (lf 8486466154191170060422) (lf 9298240007367613317292) (lf 16912539772))) (node (node (node (lf 40134926082057) (lf 14631305280) (lf 40134926082057) (lf 40134926082057)) (lf 1387141674337476644) (lf 122060220711062) (lf 1720444884026638398)) (node (lf 10256524826167014998022) (lf 855787295844221082) (lf 140752388325536) (lf 3309867)) (node (lf 7084274890716363292816) (lf 141300197744825) (lf 136905372803273) (lf 1187973)) (node (lf 102816082665643) (lf 113813212455107) (lf 132507192058031) (lf 1785873))) (node (node (node (lf 1679533) (lf 15301640276) (lf 1679533) (lf 1679533)) (lf 101167016493206) (lf 121510733373595) (lf 17249067249)) (node (lf 828750302635278472) (lf 139100906021045) (lf 195720318328900) (lf 3178833)) (node (lf 55528894341157) (lf 15235342531) (lf 1071986469458690250) (lf 15435874309)) (node (lf 11879686315) (lf 14832738507) (lf 62129856946225) (lf 10201235480))) (node (node (node (lf 1695919) (lf 15436824678) (lf 1695919) (lf 1695919)) (lf 12416622745) (lf 16980353229) (lf 3227907)) (node (lf 10537361557) (lf 1564735) (lf 196819964190790) (lf 3424615)) (node (lf 56627600613411) (lf 1026932878448541828) (lf 132507057873069) (lf 12886007872)) (node (lf 11879702699) (lf 13893198023) (lf 9445818464107210014928) (lf 125355600674856)))) (node (node (node (node (lf 1122437) (lf 12482936890) (lf 1122437) (lf 1122437)) (lf 8855301943827497287824) (lf 14698569875) (lf 1040443)) (node (node (lf 1220629) (lf 139653681234026) (lf 1220629) (lf 1220629)) (lf 11584834534455803985946) (lf 140202699579599) (lf 3244315)) (node (lf 12819095707) (lf 17114325151) (lf 136905372803303) (lf 3219847)) (node (lf 128105521160359) (lf 5436416069) (lf 69826572574823) (lf 10201735192))) (node (node (node (lf 237585) (lf 136352327729216) (lf 237585) (lf 237585)) (lf 103916265447603) (lf 5839167513) (lf 140203773386943)) (node (lf 118208171548823) (lf 1548349) (lf 15504023779) (lf 3522869)) (node (lf 11208532131) (lf 141300197630113) (lf 9150666052579048063176) (lf 12482723845)) (node (lf 129205167038635) (lf 129206509461699) (lf 131407411994831) (lf 16107044881))) (node (node (node (lf 647185) (lf 16643981396) (lf 647185) (lf 647185)) (lf 35737953542185) (lf 120410684874907) (lf 17249050873)) (node (lf 120407060603027) (lf 106115557138589) (lf 128108474425541) (lf 3490135)) (node (lf 125905692565667) (lf 55530505150531) (lf 1071985919098699946) (lf 16643981317)) (node (lf 12685025453) (lf 15906513101) (lf 1657386792661942320) (lf 126454038577176))) (node (node (node (lf 401425) (lf 16913219708) (lf 401425) (lf 401425)) (lf 16711688377) (lf 69825364418591) (lf 3547567)) (node (lf 12684894365) (lf 69823350956063) (lf 128108608643271) (lf 3309933)) (node (lf 11342766243) (lf 56630687899719) (lf 139104127639757) (lf 14362001415)) (node (lf 12819226795) (lf 16040714439) (lf 1859795) (lf 138549740404776))))) (node (node (node (node (node (lf 1335429) (lf 12080283700) (lf 1335429) (lf 1335429)) (lf 8781505959783715651750) (lf 14027448525) (lf 25233924152)) (node (node (lf 1712273) (lf 136354743648356) (lf 1712273) (lf 1712273)) (lf 106115288703129) (lf 14967070879) (lf 3293453)) (node (lf 8117414157133615939732) (lf 140200686117051) (lf 131407143526599) (lf 3457393)) (node (lf 127005338427555) (lf 118211393167559) (lf 139104127590605) (lf 15301927012))) (node (node (node (lf 319495) (lf 128655343566906) (lf 319495) (lf 319495)) (lf 12148170899) (lf 6376054855) (lf 141304224653501)) (node (node (lf 86321931657363) (lf 139654620758136) (lf 86321931657363) (lf 86321931657363)) (lf 103916399648923) (lf 17248805073) (lf 3326247)) (node (lf 1318945) (lf 96716463925156082222497824) (lf 128108608430249) (lf 3359103)) (node (lf 6789194545579406164104) (lf 128107132035269) (lf 61030076833839) (lf 12885426193))) (node (node (node (lf 1286289) (lf 14631370824) (lf 1286289) (lf 1286289)) (lf 846776247694688404) (lf 8120868889) (lf 141304359002361)) (node (lf 14429708439) (lf 68723839311925) (lf 15504007363) (lf 3440961)) (node (lf 12013854883) (lf 9445602263833815416992) (lf 1925227) (lf 1089620)) (node (lf 837765199746654370) (lf 1679437) (lf 140203773452463) (lf 17046683665))) (node (node (node (lf 1433745) (lf 126458199326806) (lf 1433745) (lf 1433745)) (lf 66524279119897) (lf 999919527894007962) (lf 17249018097)) (node (lf 837756402579759250) (lf 139100905971869) (lf 130307497435301) (lf 3375461)) (node (lf 125906229502117) (lf 112713432342723) (lf 68727060930661) (lf 1187975)) (node (lf 8707709976289488486564) (lf 1695823) (lf 132507192074449) (lf 139648178307096)))) (node (node (node (node (lf 1597575) (lf 128654940913716) (lf 1597575) (lf 1597575)) (lf 106114751783081) (lf 16174948557) (lf 17181909176)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 136901614280857) (lf 17114587343) (lf 3244303)) (node (lf 6375596059) (lf 140200686117023) (lf 1044962122311188646) (lf 3375481)) (node (lf 1384489) (lf 127008023109831) (lf 8855504637150434525356) (lf 16107233392))) (node (node (node (lf 1368199) (lf 139650460008506) (lf 1368199) (lf 1368199)) (lf 12550824099) (lf 122060220809414) (lf 139104060407996)) (node (lf 810731505810817156) (lf 105015911211163) (lf 17248788641) (lf 3457321)) (node (lf 10805813401) (lf 11806208974138999439392) (lf 136904835899593) (lf 1089543)) (node (lf 8560118009301034107016) (lf 1044945627757707400) (lf 140203907735787) (lf 1187924))) (node (node (node (lf 1679493) (lf 139651399532616) (lf 1679493) (lf 1679493)) (lf 12819161239) (lf 122610379350171) (lf 141304358969585)) (node (lf 101715094462613) (lf 139101174472891) (lf 8634112179769926238370) (lf 3162439)) (node (lf 55528894275619) (lf 15235326147) (lf 131407411962059) (lf 1785989)) (node (lf 3288703013) (lf 7315497029) (lf 9372026984762365821102) (lf 102264782405656))) (node (node (node (lf 1695879) (lf 138552827412566) (lf 1695879) (lf 1695879)) (lf 66524279021593) (lf 14832853149) (lf 9482770506747171700928)) (node (lf 4093911069) (lf 9298023808194401632412) (lf 1062975421309026468) (lf 3539301)) (node (lf 8412526040113556504708) (lf 918844288368394372) (lf 132507057873125) (lf 12080701492)) (node (lf 4228243495) (lf 14027448519) (lf 132507057660081) (lf 11274977320)))) (node (node (node (node (lf 873787397950718084) (lf 139650057355316) (lf 873787397950718084) (lf 873787397950718084)) (lf 132504104607913) (lf 14430134467) (lf 1024107)) (node (node (lf 12013756563) (lf 131957099724906) (lf 12013756563) (lf 12013756563)) (lf 136901614182553) (lf 122610245099679) (lf 3211543)) (node (lf 12819112095) (lf 140200551866543) (lf 136904835916005) (lf 3473785)) (node (lf 10920724719606218145800) (lf 8486466157489772093574) (lf 1957999) (lf 17046683655))) (node (node (node (lf 110512261243017) (lf 125357211287616) (lf 110512261243017) (lf 110512261243017)) (lf 1387141674337476628) (lf 999917328870719638) (lf 141304358887647)) (node (lf 10268893331) (lf 855787295844155546) (lf 1153043565163184288) (lf 3391797)) (node (lf 1335331) (lf 141300197744801) (lf 136905372803241) (lf 10201636888)) (node (lf 129204361732267) (lf 120410416455883) (lf 140203907735759) (lf 1786001))) (node (node (node (lf 918828892453732484) (lf 15435874388) (lf 918828892453732484) (lf 918828892453732484)) (lf 104465954029718) (lf 122610245066955) (lf 141304358904001)) (node (lf 828750302635262088) (lf 139100906021037) (lf 195720318328868) (lf 3244369)) (node (lf 99517145063587) (lf 14161633475) (lf 1071986469458690218) (lf 15436128358)) (node (lf 11611234469) (lf 15906480331) (lf 1657386792662171728) (lf 117657945423896))) (node (node (node (lf 927837191354318982) (lf 15705260138) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711622837) (lf 16980353181) (lf 3416479)) (node (lf 12684861595) (lf 35738356244511) (lf 196819964190758) (lf 3457383)) (node (lf 56628003282983) (lf 1026932878649892996) (lf 139104127639781) (lf 13422878792)) (node (lf 11879702695) (lf 14966972619) (lf 9445818464107210014896) (lf 128654135607336)))) (node (node (node (node (lf 1220741) (lf 117660227125306) (lf 1220741) (lf 1220741)) (lf 8855301943827363070096) (lf 6241820741) (lf 876603)) (node (node (lf 29138736029715) (lf 136355548954736) (lf 29138736029715) (lf 29138736029715)) (lf 105016045559987) (lf 140202699579551) (lf 3277083)) (node (lf 14966579355) (lf 9371810785588751483038) (lf 132506789404873) (lf 3342715)) (node (lf 128104984289445) (lf 114912455614661) (lf 62129856897103) (lf 11274616849))) (node (node (node (lf 368657) (lf 138551351017536) (lf 368657) (lf 368657)) (lf 103916265447589) (lf 8120885321) (lf 140754603065566)) (node (lf 14429659287) (lf 35738222026805) (lf 15772459235) (lf 3391803)) (node (lf 11476967587) (lf 9445602264933595545776) (lf 9150666052579048063144) (lf 12483338298)) (node (lf 102816082649251) (lf 129207314800843) (lf 131407411994799) (lf 16643981329))) (node (node (node (lf 385055) (lf 16912449620) (lf 385055) (lf 385055)) (lf 35737953542169) (lf 999920078253867210) (lf 141304224751809)) (node (lf 120409073885339) (lf 139101174472885) (lf 128108474425509) (lf 3277149)) (node (lf 125906229436579) (lf 55531042021443) (lf 1941613) (lf 16644087928)) (node (lf 15906250925) (lf 14832738501) (lf 1657386792527724592) (lf 128653061865496))) (node (node (node (lf 663569) (lf 17047437438) (lf 663569) (lf 663569)) (lf 12416524441) (lf 1576312102153994270) (lf 3178765)) (node (lf 14832378013) (lf 11732696719070832476190) (lf 128108608643239) (lf 3285391)) (node (lf 127004935774371) (lf 56630687948871) (lf 139104127639725) (lf 14362402902)) (node (lf 16040452267) (lf 16040845519) (lf 1859763) (lf 139649252048936))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4e018839286e7008c1b9403b805600ea209c087082502be00f80ae815b007c05640b1803e02c210cc08504310876042821c843f021410f4135810604d201cc02b0071237601888dc819300b4064436f80460dba10dc085043505c60108170831b00bc0c6437580460dd21b8c02306e10dde011837682d700840b5416d804205b20b4c02102d1269e1e989a685db008c17649ff83aa086a4fec05505e527ee1df845e93f30efc2ad49f7871e144a4fac133097527ce2b8862a93e30efc2aa43f187fe0fc42fd49db93b6210a4f7c3bf098a16f42aa49ed877e10024f5c415085d1c5601b80d68d731c5435c49e981e60d024f3c11f056927962b9857500ad278e45b862a93c306f4159468b8d16018a4efc1db039127761ef84ee8d0f0114371868693b710fc428493392660aca4ecc56110b105be09f816e828f051c0a282b293af16ec32248b99172018a4eac1c50565274e11182b293a3059449a49cf870610ba4e6c4150c0527261bc89c89397214422087d49393100c1d649c78a6218324c7c2bb056603dc346458d8abe177a2c5c58b00aa163204cc099131d1b3e38d86ce938b062412c49c380a601442c749c188be079407b88d500ad25ee264897a937f0c4c46e49bd88ea11dc02b49bb80a6015417449b98c0e23f427c49b7848a090408080ac936b0c2c05d825291c7238c01184ec936704842184921805e24824d8c78300ed26be29484f0935b0c7432149ab862a19024d4c121086d0d5e230846306ae0f12345c71b0d15269e1a683c4927b13d449e84d4934b0c5412c49a3841a177a375c7150dd51f263db846d13461f04023895d0f8b19443e486150f89268e3d987b7082a011c21880bf0f3a111c3d745538aa60aea4ccc5771331268613c8346933f08b4073499d8442180a384c2290c051c1e38487069337158426b468f8d1e018a326c64d12a1266630083c111760ac423349978ace13524cac2610c0d14de29b860a932717442aa49918b3213d24c7c7ab0c0526360a984d69317145c2e849898abe13524b5c3890a460ec2023c96b008d1bd638a86f4930f02fc13d80d48f57004400984ce809312f430140478f5e1ecc4c387af01022624041804701aa1e7421e87b2808f26243d987af0106020402387350946262c21e879d01a202c4009860b0f5e1ecc043808100d21d9c0248735131a0dd421c87ab0a460e641d6498d8a5e10e43d5498b851e26324c4c7af0f66261c3d784a313121ecc4c5898d887a1e724c5c0830102011c39a80b7050602c406b49898f66246c4c3c43b0f81261610685d893070a0412a4981851a18324bfc8cd09ad25f60c4851292f70624287497988da18b2365c6490c5119f633e86ca92ef169427b497584e20d1a4b9c6610c5125c62af862e92df158426a46818d02018a4b6c261057e08d233fc67f008925ae24087b68d771aec26b42ed869a0f4c1ba42eb85da0144175490585c624124b4c5b5030e14324b3c27904a1259609884770969258e314862b08ee24124b0c3df06dd257e1ef837492bb020c04384b892af254c2c3858912ad256e25e84ec92b3254c2c2858312af22fc02b895585c618b24a9c6290c560b8445fc473117d25461868642929f0a4409980d4929b0b7c121494b8e2e181a4a4c17d04a91ade2448387086919de35b86770e22181a4a3c18904a9251625580d49287096c30849418b5e236a49fc28f0c1d24f637886e689f705cc27d493b880612da49cc37d09e924de25f8602842f0a1410b46e18e361b8249ac22305920902499c5ff0aad24c60728466922f105448b492f85aa18ba496c0e5057524ae16f862c8d5b1c54356401b8036006426c49158b062452494c59d09e9249e2ce84f6921b0c0448649258b8a18fa491c3890a1524861008076923f1474305491d86f213d248dc2770c1d240e481860692331c8c35b4917890210c2374c7230dd124562c280569227122c32149118a6a182a389c389086919e633c87128d331c6c34c47298a761ca238ec22305691a6e38e869a921f0b5415a490d8452094a357c6f709ed19ee33d86ae9217162402b42938a4a0a4c30647218e461c8247bc8f70d5d125e24b8436842f085c1a349098b2e1432483c3c108cd1af633e86bc920b0b8402b49038e22240639186b7047123fe32e860e8db71c8c36d4729851a184235dc6ed0d751c9e394872691fb1bc438748fb8e261c5438248f9892a10da1bdc37b09e923de38487168d471c3435148f584fa1832479c27d0c1d23c628b860a91df15dc31548ed8712143a368c70d0da1232e46586b691d7088413b825491d31474473c6670c151bc639486f091cb194430748d587aa2352471c4ed09d60f841b748dd87fa2372470c1c50ab9237e2d6855c91bb081403b48db8c9e18fa46cc3d703b6015a46bc1bf057523561eb862891a71804153846091a3132430148cf8b6e192431f48cd8dd2232e39187108def1c2437b48c98a76182a463c2b5024a1182462c0e508c11bb633d86ec91870f8c2aa48c1898a180a338c00302aa19c245fc47100ad22f616c88b68d1b155c2ae81e507ae015a340c68d0ce7011433986809177132c1e0855a8ce30114338871b0cfd22e6345871b0da922de2bf857d00ad22d61df849908bd22ce1c4842e91631a3403148af869e0d342aa48ad82fe143a455c0bf0865) (ReplayFast.packedGroup 6 0x1114513873691cb08a435f423d800a001c004824b0e4614bc29d860f0ea61b0c0a988e50dde26342af823d0c55064e106819291cb096c3a386bd15c208e2125c8e515d2183c30a87650496244a574c65115c92b9e00f801d14ad2b9630a876495c3028c141873691cb002400380050e961d1c570828311ca1d94114861d0e7d2b8e00280070012097c549873095c310f43714abd82a6083455e86c7065108f611e804d009608a413e82e895bf11b43584add84421cea56dc50d0a262b66291839095af055426b45938af615e402b43ef80a601442c9435386a60fbc1cc4ad585ca0b9c02b4ad381be1192568c34b07312b3e20884ba959b0ad40ec82ba9597175c47dc8fb0c0d2b2608984b2958f1c7415c81fd13bd2b160a98abc9587166c26a8ac1930a2afe3748702957b1bac26b4119823204d255dc315056519c60a786709473131451c4ab984ee094249ac28712692ade2e28644956b131c264870c956714cc01b83ae9563138c27283e4955f0034007802c955b04cc06b4a3d888a212a421c26514791ede2d6850c88931124421474f88da1edc3a789bc9497103c25d47f1813a19da0e6c2150bf106ce2408a4a827704ec0e681b28fdf1fbc3f84aab89022952554c0a100052a9e33584b0954b159c2ef4aa38c0e21ea550c65d11e52a7e0f282e8953b0e841a58370953711b43a7499b82a6266a549c66b11e52886510847715252a66246848914891fbe21d87ee950301fc5404a978886214a485c58712152a560f881530f71257625f85770042008c277404792ba020c04380470975261e0998986949711b45254a939442278c17089bc952310ec42d4a8f880a011436c4a69897a29a2546c26504ba20f2545c43b10612a2615f8a30950f287c3034a6b845629aa0bac17509ed2a161a683d306e1277625f89dd097e13bc27585e50a5622bc1b74a8389d613bc297836e950301f42ee4a7f8506184253ec523124528ae15f8a2a94f7280c2324a7987ea0f12537ca6f08bd29de20e8a75845a180a539c22b14e313343014a6f823e1192536c18b0a2529ae0c2825094d314644914a678aee18ba532c57709dd1e8e3d1800b001e00343724a63944e1f6233bc677046d298600686c294bf003438f4a5d8a5223d252dc4bf09dd296630387be94af02fc0694a55882a28d2529c3650d012946316862b0b1222fa527c4bf09d529360a281c683e301e403e819883db07b40f8819292ab11cc4aa4a4b882a2702524c4cd0376155a523c0a5046d2916007800b005d28ce27684e9027a28ca51fc4bd0ade28fa521c4bf0af613ba520c4bd147f14542754a3d82a619dc11a49c18c5a18a44e0846092c72884238847312c528ee1fb89a6947316b42854a3786f224a23ddc51712b51e263dd87890d0128d605f84309467078c0b44a31841a0ca2517c0bf04a505460a88234945b08342ee4a2b841a09741944a2984ca181a513c2830c1d2896291860a92c722dc4b149b18f6e26c2511c61d10fd2886314862d05c622da50fca1f04d609843f44a1f8fda0994401476f857e1dba50ec61d1041286e0db85589433127424f800e942f28241aa8432942b07144c74a1383fe080c0a54a11830e144a507c9e50aa9283603a83f70aba1dac0e34a0b8c32185c4134a09806200b42194a0787f60e62502c61710ed28065008565913a15944454a03823e039a500c4d51115158e2b188970aca22124ffc021003e09123ccc4cd044a180a3cac5e50bd615523c9c6190f1f1854417478d82460322124c4c70a1502061218249044a05aa01dc0810075158e2b1856711051e2e06282528f0f1864410478383aa155a3bfc05301cd1dee018802f0a2516562aa876b0b291dde2778767827e1d9a3bac245048607840b547738a4618423b7c25d02a608d23b6c3c106b11dae2aa81db0ab91d9e0eb8168802f1d6c00b47618e961db239ac7470ed51cc63a087668e471d84391471f8ebe1c7a38dc7650e351c363ac870c8dff1d0c37f46e58e761b92371c7370dc51b763ab86dc8d9b1d4c36646c38e721b0a35fc73f0d7d1ac63a786b080ef1cd403b46a78e6a1a9a015c01d005505be010816e810b07d4042403b803a00ea01cc01d007101de3988076801f003c03b400d801a01da005c00b00ed005e3c780168edb1dfc00b476b8ef6005a3b3c775002d1c8e3ca80168e3f1e4c00b471b8f32005a386c78d002d1bfe3bb80168dcb1dbc00b46e38ed6005a36ec78b002d1b363c380168d871db400b46bf8ee6005a358c783002d1a9e3b3801680db01b400b406b80d6005a018c031002d00be0178016805700ac00b406f80de005a016c02d002d011636180448d431b0c35340638dc6018a342c6ff0d0919d637f867480071c3400146958e361ac2349c71b0d411a4639186be81171b3404546898dca1b72310c71f0c41022e34a808a80c71a4c03146858d22018a022c68900891a0e34180448ceb1a1402240038cea000a470c4cd11c1026604b809892b3198c4ac49c58b3224e24dfc031137d26d611589c492d309ec4da490f8446243a4b2c4c912d1237e3328964816b131446f4025804a02d20bcc02702f10e060148380880b01fc20249d18a5e18420b7c1d702dd021604289fe850b0a144e84961804625824afc02312bd0e660188398872300c41c8439580620e521cbc031072d)) (q (ReplayFast.packedGroup 6 0x1e002800681970014353861d0d7e088c16a804b0aee15fc45b80cb0c6a11e435880df0572153445f84628197001416a8223005e00b417a890f01ea095c123827302d5012e30d870c804311f417e8634803f192c314401d86ca0d7c338400982ee07b427b40078cca2882002c009000e001400e873b003e09dc13a88e50e3d007e025801d8012001c002802104b600743af801f0e6e1d1c39286ff155a1d0412e8739161614ec0d6401f803a2b8c3af401d84b6007c00e8009000e0014130826504ce1cc439c873714ae2bda010c0210ea60024003800501961c7c58784470e6e10ec3b08ae704fe1b0c0a986070e221ba4354842109b1032e5878009000e0014065873905021c9437f8b0b0a7606b41f886128197032c20f47258012001c002844508722b7439b441f8012001c002860f0cba2ba439140cb80421d4c0a98b0f0012001c002828304fa1b8c3a0844501461bfc35486ab0d8a1cfc4c684d90abe107c11c86b90e4a1d0c58887230cba244400b820d0332032c19747438012001c00282bd058e1c8c32e862a8e7f1bbc35e82388e6713142df8af88e5f16ec320470b8c921902360c11b01911aa6010875302a62402327c0c704b11836306818c8097012c39d460d84062c522f7c379137113c6324864287e3002400380050cbe194c57287228097012c4ff424b88be08f61ff85548217170424c8644809f19142f28642809b09ec05f890c806b09ec064402380e20322010c0230042042c3af804d006a1d6c2c089ae806b0024002800702161d7c12586dd009a25743ac80230042174c2cc804f09e2157c11e860d0cbe1d040d680350d8508f60108023009e13c42af804d12ba1d640048005000e042c3af824b0dba1664140827d0d861d0401ac20d006a1762027c10b0ebe092c026895d0eb2002400280070dba166429886c3009e09f43048741041a00d42ec855f1535013e085875f11fe013201ac007000a0024085875f047a1b9412e824b006a0bd4385867d15121afc18a804e85ff08040c6424b804600843dd4035809a042c3af803500ef19743054035809a25743ac8009000a001c36e807702161d7c02585310a5e1b0c3a18035031a09441418009000a001c12540358e82001c00280090e86012c01a82510506092e58c86e2806b001c0028009047a1b9412e820d02e6080c32e860f05061b8c01a81970d521bc44bb86410ec901de026810b15421d7a026c04d009f2b843b2404d82161d7c02680230042013c3ad864f14ba14a4306895b05022c1418d831d043201dc12583f111b5013e17f8009000a001c085875f0ba61c8c0118021009e13bc25f86170eb108f6025801f004209dc122404f8d82145c2f7804b009a013c00284db0b22180c11e825104b20a0c304864308561e3211ec009000e013c0c68075040607ec322823d0ab91b060268023009e008458445ef8502271c298865303590bfe002800700121c8c18a86190e7d08f622b83c28217042c3ab80210046256c28c8af48217002400380050bde1b0c11e86050046007401084f30e961d045778017041a181c38b87070dee042c2af84ef09e212fc2a287590b3217744e484f48217002400380050bde1b0c11e86070e3219f438b87070e961d045778017041a1ccc3978afd0bb20cbc19485990b3a167c2d0810b0e1a1a144ae86c10e46186417f4afd8e961d040048007000a17bc3618aef002e083411e804b003e008415e82470dca0b1c30387230e2e25743838afc95df002400380050e8e110c37f852b15dd2c1602580070c82190c12585b90246063412c474b8012001c0028b050e962c7621d8734960b1d1c223873704f62b9a11ec04b04b6099411e4ae18012001c002861b0c2a1c344ae87228bdf002400380050bde2b843984aff825a12ca54dca9b0c512bf63ac85990bb12b8613c8009000e001457b8ae715c12bde3a5844115fe1cda2f7c007000a00242f7827f11cb2bf437145ef8046007401088e5160a14b40d785ef15ed2396003800500120c8447281ad0a661bfa0f7c1ef16392c7e09c8234963b07ac1944a65897e299258dc2d5048d2c66222874682a30b0c0a841cf858608d40e78328811702840454b1783860aea58ac1fb0aad291e0e1831705751b7e1628a4688d319d436f8468962719743164b118012001c00284450dfe2c443ad853515dd2c462b38624961f002400380050e692c360fd81c8961714e45774b0989e2164425f84ec95df008c00e8aee960b008c010852d09e12bfe1488aac95c32b843a34adf8936117a4c3c30f0cb2124432148e588861d1a11ec9ff0e75012e56f8747045208844728009000e001411e871f009a012c00f801d15fe10ec39b8761130e02fc58282e901a212ac31645a38b4611ec31a40ef865a03bc1944b078c9618fa582c60108612c0e325864295bf0024003800515be23960048007000a1c8c30c88e4860f0c1c32c8b01890a190a57fc009000e001411e871f15fb111c39a4afb83020c2412b4aad803e00745564af98386155a57bc3b315eb1d1c221874295e7042c3404af182660d1a577c41107652bb60a9897f92fe181a575c125023e0ada467c48f119d2b8622386e295bb2b9c3b0424b8b7216dc03b423d95ba0024003800504961c8c32e823c835b013400e8021035a06bc0fb821a847b182c3a3823d0e86) (q (ReplayFast.packedGroup 6 0x12c25abc61f10412d561a9817d005d160e31686290b0600120e0c1c10019056e300815b05ca091a5a9c5c70c812d4646c862e969f0b341658056969b18bc5a5c2d905ae015a485c66112152ade2fe85c50c8a0fec28941d3891e2ada0e8c1d303a12d260dc82b285c716c42d9800a808f011c171490f808e243a146c0470519242e023890a800f011c0034005808e0012472c04711c9236e02388da91b3011c46c4593808e164a45fc047117d06ce02381b2917b011c45e48b7808e22da3bdc0470ef51d7e023875e8eb7011c3ad400d808e0032005c0470015003e023800e9433011c50c49bf808e26fa3a3c0470e8d1d0e02387428e7f011c39f473b808e1cea39cc0470e711cde02387368e4b011c39246dd808e1b7201cc0470071237602388dc80af011c02b468d808e1a32354c0470d511a9e02386a687e30ae4159811d07e11a0e11a823909b203c41e78682968f055426b81d304692d1602387650016003c00680310a212d0e02380050c562d060f1824694bf011c0078a5e967f19045618258967b10ec43843db896a12e41ed84129223199c4884957808e255a040c0ab050e020259dc0470d52155a59cc04705b20b5c15180570e4a0eec2314a61808e003c5304b3787f22cd620a846711f2117c07c8aee93cf04944f34b33845a00444758277011a1dd2598cb2d083a106c597c7230c2a1c6a596c87f1657185443e4b299142185445140cb808e002c00780ca964f156c2aa81ff038d2c8e023800d0016003c35f474b808e241459182e50e952c962aa8559099a07f40e34b23808e241423b88be9643011c2388473000a22fa482c047120a18a23ddc0470cbe1eea58cc3f506a20f0a58ac0470776015c23780db08c12c46292850c91db149c4764b0f818a0962585c5c70c892bbe08d8aee960b04945824b0981be0ae2582c11d08c12bf609984b88b6f16dc31f4afb806e0eb257bc121013524f620984b08953011c25481310e8617e21bec36306fa24f257ac3d507892bbe04980e695a3011c3218ad10c7d2bb6023800b11b52ba60c0825095cf04041794ae585020aec0a2818c95c30c6c5704ae38b8218fa570c5c30c812b7610285cc95ab011c006800f00161c8a1d7c3af07620f641ba4ad182422372561c2030ec92af606384308ecb011c3b24abb808e127c50c800d00162ae6017802d04b127762b08ac2876b132c1da478b845a1e2a2e5c04701ea015a2e4c5c900ea172a00ec25d1579006600c801c92c715bc4ee43b5876a258a3c4c26515d91d563aa878882a309740a84a0d87fe28323a9c5fd0ea528462648a1092b313344ac41ad8b7606b213cc27915f52ad61148aba949b07ec526408387ea020a20fc13f083d2abe2628ab4955b011c006800b001e1cc2360c0930d812a86023800b001e00343ab4921808e24823b2c00d0ec92a6e14189d095330b3c3164a8984ee274252ec01102be1d0252bc22f0c05294632f860a948b08a418a82509443088405f827504a9285e1108741137200444ad4a0f8a62283a50ac28b0489283e14b8610921305cc4844a09827e05aa48ec91d075923e620a88f892971bb44a549ff802204f43a049e58272135a4f1c2830191274e1108ab88f9310544d847c5827a05aa3e0c26b0c0d1ebe11489cc8cff15ac33f408386a20e4a034c5710c51019e111860280cb17442ab4047808e1f04033806500d21ebc3e48082808f1f1402349c9828a0aea4e3c41b0c05231620e88c49383180420c89bd815a091a3d9c3c108bd021e106832e810726c40438083096612043d787b292e30b544b849b9848a02343a041d183a20ca20cec259033a094a4dbc0e5057126be24089b08f8b19743e2498f869e0dd24bbc0e508c91ebe21d87ae92df0ec456883b292c715e41b5855507fa0d62171c2e30d511aee0a986bb0edd257616a89d292b7095417f825292b307142ad495785a20b4c02b4953862e170c322491583860acc1028556851b0a341478038921f0f8c08280569217242c23b874b0e7e0b5c315490b8c5a18a416c873e920b1aa4173862c861f0c3c3214901882219b425d43858a1a142c1c2818900611e3630388cd12dd025604a878c8f3b1e74006800f00161b8a1a9c60104a2095409080c8815f0ecc1a983ae8123024405748ff848a02443a04005800a2b52472c0051531236e0028aae91b300144854593800a164a45fc00513c506ce00281b2917b00144e048b7800a29423ddc00512c51dee00289528ecb0014522475f800a2852036c00500d91d6e0028a0e80d70014035402d800a00b2037c00500dd00be002802e8eb300145044031800a00c23abc0050ef51d4e0028a168e9700144de4747800a263a3a1c00513c91d0600289b68e7f001448a473b800a255a39cc00512091cde00289588e4b001445f46dd800a236202bc00500ad1a36002868c8d53001445b46a7800a22f2338c10501f20ada309c3d30785108607b80e6883f075c0e343f181f203a20f6c25b04ad032e06580050d4e15fc20f80050d4e22dc173864b0c59032e00286a7116e0b9c210871f044215c400b83f10e62184c01780310e36181c0f680ca8c27096c136824301561b8a065c71b0e1e1c9c065447d8486091c146816a884300142bf86a7116e0b9c32e862d083f22fc35843f18d4e001a0f6c5970b3a1b740d6c4c50a25) (ReplayFast.packedGroup 6 0x2f7c5eb4be58016005a5f1cbe1063d0ab6156860297c30c545c04bdf801e002c0254bdd805a1c7c017870d0d9a005c12a825b0f192f4639a8bb58e3e253621d8b6e908b0c7c1768117179e119407282ad17a201b219ac43b0886211218fc117066a0c7a199c22112990c7e1768bb1176a0c7c199877f17b22e6a199cbc905da1194300841b083a00b4017833304a92ed61768bdb0efe2ed25edc49908be2f6620d841d00dd1dfe007800b0efe0dd219ac2ed022e2f3c5d5845f066a2f4a5ebc8710876229a5eac0f715dd2f4e5e9861d0c36209a5e9c82f0c3e227219ac63b0c510cce19a8332974b023c5d24bd1869e180a5e7c41b083a01b2199c33309752f3642f8bcb887621ba424c849088621625e4c3a707b20dda5e3c43b10b12f16029805505dd2efe1d0834b06e52ece426843f10dd2db610688368ac7213c21f88708403158c5df8888822f2db400a81171766130c2728bc104020034071812508c6269c1dd81c506de155c28c852b0ba108061178201178706fc0a54bc1862e0c640064bb3822e2db41768bb3024a2eba5dfc89b0ac222825dbc86d087a1f8a53dc5fd0c5e0a8c2324a019152280453d4bb388c6038c5d7c31100192e2e33784b097032e2c5c04a7b8ffe1f044204117802a004408b85fd09ba0dd4176805314f6117a08bcb6d17660e9c5db84e5175e269c5dd811700192ef63c9861d10592eee10281fd0aad2ebe5d78bbb024a003449081fd0456052a5ddc46301b6003449081fd0296180422f4bb796da2ecc1d0801506ea0bb45d88053175e015400682050aaa2edc5088bbd0a7605c448d865d17752ef65dd862f0c521984332853f02ae26ea5ddc79317032e0445445a78b4e21825dccb73114d2ede00880e7176b12142314bb3802a0dcc1b784c309ca014c1e98baf975e2ec6092811d08c52ebe008800d1242039c0fe84650c02052a5d6c31d063600325d2c0f501cd2db65b6807500e62e941df83ed07ee2eb418f84b1066e12ca5d6c01f1757282c416861f11352ea65d488590c2e217a5d4c0fb0876207c30f886881f720ac069c61f113102c606980d501f602c25d2cb6d09062e925d3c7390c5d2e9603980150022118c5d1c0e700a603cc1b78b9f874e12ca5cec49908c52e0630a861b11352dce30d8898940323345004b6d89062db45b980150a560dbc1ec8b9d173e2e025b9c483002a2db4176837507b22dcc5cfc5e50961159645488a70ffe222c2b28789102d2db65b68ba30a5e120c5cf4ba396da0c5400a837505da0dcc1ec83a10a46120c5d04b8b8c2a185c44e4b6d89062e2c18a8b9f07420e9c28c8b6d174325642e48400973f2e7427284c3062a08bc00a836f17020f4c4ac84630b920abc281814a973b130c11789cc96db12c4259833716d91fe63fc8885113e1e244084b8b89060c5400a837507b22e2c25884b3066e19ba5cdc48308bd2e664308b8d8c3621625c5cb83076e2d325c1c463054618ba402c809102610fc4024b8189ca130c117801506de0f4c1ec846308020abc1ca8b7d8a0a052a5bac3a709612dce1ba837307b20e842004b6d876e00545b3c3750a5e2d343374b0985b2015a08bc487022e12ca57ec05707761d6a525c95716110bc6029805505e128c63368afc91fb13dc47e86068f6708c415d45a788761204438428788361eca0bbc1770b4e13da10bc66d02660a1c5258347042e084410a8b67096a12e4518840f0076015c08180d696cf12342448b1a94970a1c099866d16c20b6c2078a4b0972243c2468489163608441a28b830bf12c6e0068b80949719b4525420f841e0c241a2458585ca16143154b0f84462c6a55dc5b10b662bb2518c411097128662ff8244933712f40bf8b8c8ea712f428d850c8d6309ac5184509816e0a6224fc31d0922191224ec99b0ac22b02127c24f093e1274284863b0c6e1ac455d85ff15411ac624f849d0d62062c3a985ff04562e4c2894753831609645c5842d14211ac6116800b03162c3a284c24f093a127c28480c5045a002c18d8b3e8a13093c24e849f0a12190418d8b7311b61d4c5504509849e125424f85c714322dcc358424f8a12093c5cc450980222df4284831b063a2dd2284cb7d045a19142848b0e849f093c3228b0b16d226d45c9843716ce18041c5c02f04b1093e18d831d0c722dcc5ba8b6d00de131c1c5824f0a252db646d8b6c9733190c31f831d16d2237421a4b97845601aa385c5b90e152e560c082568717003c1c58b6681830c74060825897270e340184b69818e2da25c5c64f04b22c3c5b48b6b171600b25c8c44708861f4a327c31d0c9d26fe1c789bf06220c4c5b64b8396fe2e0a5c7cac30a1d2e3628d850e97170e342894b8986020ad25c3c41309752e1639c8630970704941ff82051703002c007871a96ff0ffc092820500192df60628419086d2dee1858921044209c41848aed04a92de62df85bd15d92dde1e08b2696eb0e341c7800b00612dce0c484c9001a17144fb4b7181fa04d25b7c00f001600343b04b6d968a2a8427e85fd086d2dae26484c700592da62e285c715d92d9e50c8417086d2d9618a8644962b121c58a4b638442288405f8a2f12d21adc49045f38be617ac0f34b6185ba0b6c02b4b5f87c2015a5aec46108be037c1dd805693c30b5c4f04b5b8c96244a5acc53b0502184208cc4bb0232)))) (q (q (ReplayFast.packedGroup 6 0x96412885090059047e62f8097023d31ae2438b74919b233426c4a038866180c06284cd00590b8e22f8c6b08c9047e1ba82ed00a6015422f8465023e280c4cf8aef05c6156452682588caf195c3204c77949201aa63acba5048d317e62f8bd298e7180412c825104ea0252638c25304a200b40c28aec98df118c56480e698db169c4534c6b823e2e92634c60309fe096246dc00b11b61d9412c4c67913a185c4544c6592be318e176845e98c32a141b883df08bd317e04b8485009d306600580e68b4b014c60c429f853e16742cd888c853f223c2d28896812f0a7c04b8c5b869e314620d8708855b120c2004097812e0f7c1568c5109ba13945414c5192be025a60ac22318a127e6294853506e1124e21c886c855f216422387de855b0a7c4fc82ad069e0d3420d855b177622bc1578467024a124a156c09708da0a7c4fc841b182a0d3c1a68c5b08360ab262ec85510ca10ec4434c5b97020c5c24c800e98b306f42ad42ad855a119a62bc401001d3156296853906e130560928c1498a713743014c51845e05b2627c6171149313624a8c4311ba18fa4f6c4990b8227b2621c49513d530861118c2093f3025c14f83df12be258426e85190a5627e423780571886312e5dd81bd1893155c2ad8c47877e1742621c46d0f5e310c622c2ab1149310e5cc843b10e22ed630a886e941b1c9416b88b693f30c5414f42ab8c2e226214fc09707be0a7c26e84e5176a2eec1558a8313f10aae00a82ab141a049400749f9812e27e45da829f09ba2eec4b083a10a3214ac61d8c4297ef10ec5fb4c4393d631066128c01187f10ec61ecbf710e130ee226855507fe17424fccbb5053e1374272809707be30ec1558a8313f130ee226863d0aa927e65da829f09ba025c1ef8c3b055611bc02b89f9083a11442ad81bb181127e64fc8056982f002c3ce843d0e6927e65dd831d13f2180c60b822d17a10aae20d82aa98772ed404b841518760aae00983c1055530ee4b083a113d530e632f873a986f11bc02b4c35844a089c3ac4c0b80da302a617cc010ac618746174c33848e090413a80ac986321744368439109530be40e881b0872207a616c61b109127160818105048d226e44d884d10de224c4e288a09857081431f4c29933e119a613c14b00d9309640e861d10c11f5e223843b0fad2ede5db885c984709d45c1449387fe003a14fcbb5012e124c226829f024a0f7c4af898f002a283400749f98376003426689f8983f053426c4c1b886a2bbc2334c198132039a60bc22b045a01ba155c2ab08cd3056039811d134e119a5dac09708da2eaa249c09705da257c00982ab0836119a1b5c85f10de10ec45242ab81f20474073411794ce0b5c16c82a100ae0f4c2ad4097812e306426e8bbb06d6045c1558bb5024a304424985190a5e14ac1b4806f0ba2306c6048457183d124e5da812506d6025c60c84dd1776304415581171806306c1ff800f0dfe124c4c54bb5812e306426e8bbb09ca0dac08b8287118a305c60a873500de00b401883bb1506297c21a8bea8557306426e836b012e2ed431e8c1b0aae115c1558936976b0dac18c8097183213745dd84e5022e0a1c4628c170e6a01bc0168031077623e45418bb49843255c1234c1f98221d6260cc36b012e045c1768bb112ee305c60c8c1b0c7a0ffc007837300de30742408c08983b14d429185d0983715542ac85fd055e119260cc205115e01b260bc45f08c617f4157855a9317002c21f44938a52262a1b5c09706d613745dd8117182e0494506800f063e14bc092800b001e124c6044c0b8016297c24a8c0a982f025c1b584dd1776045c143831f074214bc60a89fb005a10d460449fb883a27ec0054c15823a01ac20e8460863f300c18f836e981f117c2308c0301ce0e9c5f0c0f309650dae08b836b012d2c9633b88169437229c3bfc61511490dae1768bb1053e0dac5ec845f141a0ffc4c7805516490dae176877f001e11941ba85fd063f0154593429f840a286c5924097822e0c7c04b8be10c5218bc16b82d9053e015c1e9836d06d625dc017802d04aa1824607443f80de1c7c21f848116dd2f865f08096982723145f1845e9823002c1fb8976981f13743d78c03180a25de20e89768dc71b8c3b04c0d882a302638f8bfd8e6a2fae21d8760853320bc30c88a8812f0a64549829906122ff45f58c09012d302e241800f00162c7658e8b6e9813120c58d861d1645301e2e78aa0980b1d8438f86e3887e1bfa249c4150925025e14c8117012e180420d841d0e3e1cd4017802d04aa111c13d86e2812f0c7c26e8117012d276e19a89da866f0cdc2584bf197e22182601c3d3069a0dba600c82b17ff18744534bfd861a0a6253aca7501cd2fee4168bf98c3a22a25fbc61d103d2fd642f8bf390de10e44264bf1909e10e4438429985322f4a5f7c33504c220c25f6c2211372095214cc48505312fae03989a717612fa65eb886097cf186c41c4299863e139426e8117063a025c300841b083a00bc015802d17c609542318ba501ce014c07b80f306de2a0c123853301a20a6204bc60308c2117c04b8be3934e0d340374bdf90e2213c21f88a69707088412244938926003c0058758908b0e841a583908c77024c064401d858e007218fcbe30c52197418f82ed17c62e0c314863b108a045c5cc8b830c5218ec5d884810906) (q (ReplayFast.packedGroup 6 0x31e2422c41509ca13744228ca898f31394520866f09ba00d44bb8c7909622bfc2418845194e32a43014bc397860032654cac916da301a653cc8f1911328e24d800c83a725dc24281d308c6275c58580e3001a2b544dec6170e190a1601a8223012e325c142897709ca14ac1b7805307b2137464089bd0906121c6028c23801a06fc15d84590c0526f6640839512ee24d422f8463096612c407181350bca0ab461180cd181924d611182c9126a26f264ec5af15f90a1601a892f09ba025c64b8977193215141b7828507b232746514ca592b201bc64f4ca38cde12c4650c4831702327e2aa8c8f0ba1327601a8097192e25dc64c836f00a60f6404b8c970a8a13941118285090a118c25980e3026a2854066819c9937212444c4c9989ca088c1b689570e3a037c6194c9784460f4c176895709ca0acc38e8c2101ca172c0de81b917c5325618f80c898df062c1284c3f811a256a01ac035152600d45c1837500a60bb45e4895f012e31bc1788253063e2bbc2318465090610746384ba38cba18a24c9cc8f0496264a5c1c0350a5e145c29484e509ba2e0c04b8a8312c22e8c61f4c6f8c120a0c08c4c3f87b214bc601896109ba014c178860305e214a428b85c90a5e105420e8395055a31bc6458c0198e22b7c14180949707025c08f80349603153c3014775844209dc5c1860302861dd24cfc24704820a3c05642f18c021194537899e823f19445804035806a11b401a811f05e214644b042f185e23004178803512c20e845e28c3e99071864614cc951039272e303826b0fdd0cf621d883285e300d408f84e509ba025c4b085330a560f7c2378057090a0bc4321846f090a19645d58c83043a079c0dd860d067a191428485510c021cbc614433d8442267420e8c3285e3121432183df08de015c0ec865905d62eac2ad8451133900d64e58bd3192e047c4e580350c5e0bc419e4c97823e272c01a862f05e2137464b852d1745325e314862f05e213742a28c030f290bc61d082f1188130fe61f8c24992b10ec40f40cf84a2033c12c4c6588c631940734035806a2eaa649c00d0dc7002c3714c918eca2bb412b4c81882a120422f4c798cde12042584c65883a117a249c49310b9309e4308c0f8886213a545ca8b1065303620e8ade981718744144bd5812600b24c5c1850ec9125e20a8496863f048c08d84628383002c4c586fe806b047c01a852b09ba300c1b7831f0aaa156c3ca83d90b62070457fc48708c6044c25b424b877e092a4fdc41d18191fd60e08bb6806b272c08f84dd006a2e8c01a811f067b137404b89ef18060c7c3fa855b045626d463c812308c508f61df823c85b7205c1308840836f08841398240806b0b6c4e5811f074e2f546008c25006a120461f4035874e2bfc1b683a109ca025c5ba89eb096604c419e805703ce06dc0dd89fb00de00d46074bd58cde12c42408c409747300c1b7831f0aaa156c64780530022319403985d092cf03dc4cf42f1890210542308bd508690b6e08f84dd012e2e8c16d851905e22d84110827107a60944281855485b72e8c08f84dd012e302c2a282db05e30bc41b740e19736121c070846085b72d8416d822107a6156c593814512cd302e4e583a1184a300461f8bc5890227aa5cdc3bf17352ede2ab8ac3184e174201ac60118e200d456f4aff890e2bfa5d1cbc5139619bc08f836f05d6139426e8097074e2dd425d8487090603f4177811903b2308c13a8557019a2b0c12b4adf8c0209643b28c0b005d29d63228c6b08c5272e53a849b15be105420e8ba3074e12cc09587d7976e1f5c4e54ba386de300c02983d919152e7e2a881bb08c6036c02b4adf94ea126c2308adf02262e7c60149e981ee27a253ac11f09ca137404b848514ea180420e864516da2e8c23183f915862bb412c4a75890a047c26e845f08c2300c1d384b301e629d2605c601030a09625b6c60114262f3a3facc03063e323c00645a58932302a08fc95f0b4a10745e482ed06ea014c645811e8c772db43fa411f8c761694176895f083a0dd402980e708c618a45df862f0c02047c04b8665090626ec640853f191b09cc6384c81882a10742fe8ac9158631ca564caa114221d5a2d2c95f0b4a29bc54283a7090e2b2423045a58b4a257c08f809706ea0bb4640805308be119429f899f18d3120c24088da811b023401645a592be025c6318483134e11941ba85a506ea014c634463b975618ec2fe841d12be0dd45e482ed00a601542aa855b164e3194645c48718dd319607381c107fe118a31dc95f0c76121c6308461074e2b2231dc11f1756322c4af809718ca120c2408c8d0a7e322464885ff05da18ec2324c9199120bb4647c55503fe156a646cc811755322e4af848518c5322656a8c878c2a2c6a642c17b0295265e0058ad5001a1b344cb801681c301c42e880e09907170c0db8556972f20ac30c88a48e5f08b45cb41ad93ae13144f7872f093618dc0d6855703f62a82640c4c513de257c1ba82ed00aa156c53781c1164d236e46d863b8302094412c827f0c7531fe3228c6b08bd31f60b0824098d70fe44d34c6995de267c6344c5f8cc201a208fcc5f023e17f44af837506e60bb402a85550ab61e5459385b118d6070263dc4cd0382155a08fc95f023d31de26681bb0ab5038606d80e118ee015a63cc11b01c209640a2806a8a13) (ReplayFast.packedGroup 6 0x54c132894b09b1086e1fd83ff0a25021e0bd8017006a05ac1ad837506e60bb45df80550a4e25dc537845f02e2021c10d83d989060ea6117828589922f0c0c3800c84371c340e9c61b0e35021e24c81d30bfe021a0e9cbdd09922f0c2818ac8835b0b5c317419f8372052a0cdc48518fd05ee28c8035002e137428a8c0312ee29bc22f80870c0608bc28240878c0608bc2d24017806a025c300841d02f60bb400b89591571005e00b8ba3033610740bd8017010e0dcc29a8b2f0b920dd402a816b0a7605c40298bbf05da2f243008035012e2f6c156819f19120bcc0df866b057611645ba419b802e025c08f417b802e107420a80350a5e300c0bd89590ec105ee00b8ba30bfa005c2728a8307b201540298415010e14bc1ca8c030a5200d40b5809702f6047c2e4819a833f18042fe82b5028e11645d08bc2833718042fe8bdb055a00345e181bf028e0aec1798459154d05ee20e86011571021e28b852306e5005e01a817b121600d40bd862f0c52005c04382ed083a17f40cd85550ab6329431b88048337005c043853f006a2efc1768bc9083a18040b5809706b62f740d685c917b60ab4142800d02de067c0cd8206835b007c0bdc097006a021c0bd837500aa05ac1b9853902e2014c5df82ed179227ec5ed86010bfa226a0bdc017010e0dcc1d48bbf05da2f2420e85fd02d600d404b853f035a2cbc65285c917b60ab46448285037e05ec0cf8206835b1054176841d18020dd402a805313ba06b40e9828500ea126432184b30cb204d4179821b028e0aae13f81a683a718040b782b3090a0bcc32c84b0835b10744de8722802f021c1ba8055177e0bb45e48373083a180401a816b012e147c293817103a618bc1678017035a25640178508835b2f6c20e85fd0a0a32a42418400802f0dd402a816b06e6149c0b8851f177e0bb420e85fd006a025c0d682ab0dca1b343ab80170d861c3439885970939074e043837500aa05ac1b9852702e2147c5df82ed1792107420a8035012e074c600841d0c0217f428289351952105424184b30962235c337450580da01bc0358c0683a7021c1768035012e074a043c41d082a021c28c8761010e141428c836f07b2300c28a84e5083a10543008035012e25641558bdb18f2211424184b311af04cc3eb440191ae18042fe846308020aa45be48d78c0217f428183ff029620161548462855718042fe89dd0556051c55b8bc28a0b107428c84150ec200d4317851906de0f64601851509ca107430085fd012e25641558bdb108a120c23182a90296141428182ac855718042fe8ca30576052c22c85030c89021e272841d082a021c15588050ec31cd437f84390ec1201601a8c0317b60dbc1ec805500a610541ca86010bfa05ac04b88051137226c179866d0962120c4c5489b97b618042fe82b5028e11645e184b10bca0ab2402cc03006a25645ed816b06de0f6420a83950a8a0a1424184b1174219644028c4511362fbc303489b8e2e1bdc44d861719350aae043836f07b210541ca8c0309ca10742fe80351216007c5ed8545194a17241568c05050b18042fe8284810f00d41b68b4d082a1074604852b06da14cc1d3860102d600d404b80870556120c243845911ae0032155c3a70c0200d404b84b309622d9c19d81311391021e20a8601090a12cc3218645024e19645b6895908c6037c02b81b905660af41b582ab143e181c38c867d0c2e225c41c80870fed2db63008c6b08ba29d60e282ba93932d2402b416b806a025c0b583df12be25844ab871d01ca3262142c00d02f62f0a0b5c035012e325c142837506e62f245df805502d614d429d8523139128062cc898493bb038c24d8a74939325dc4978223023e2f6c59789590b920ab464481bf05660b2410f8185040d24d6264807300e2038c2e782bb028a144a0b5c28506e605ac1ba805500a600d44978097192e25dc1118bdb1402074c4e482c9056624d403681c8926b088c16482b312ee04fc49a49c98a4e147c1ad866f13922dd42418b6d0d861c34366801713ba1cc25b6c2230992308a500c035012e325c5ed8c8112ee27bc4ac873317a1262e0068bc3142607dc2fc416b850a0dd402a803506e6025c64b8977044632045ed8b6d0a7230040b5898b0bfa133c22f8149090631c412c8275192905ae111816b0f8a04fc159823f04a1262e01a8097192e0a141ba8b6d1792014c5df8bdb190225dc111898b08be120c604800d030a2f0a4c5c977044630cc4c58ab893932804453498b9902088c4c58459139231ca4c5cbdb08c612c415485e502960ab44c54c0192b230225b6c035012e325c5ed828506e60ea41ba805500a624bc5df8bc912ee088c1ad853f16da2cbc4ac85c9055a32325edc0e3090e118a5b6cc8112ee24bc242845f08c612cc25885fd01c61964322813518022db40ab8bcf17b617325b6c2010516165c2fe8b6d0436069c0b98c5d09aa1b9c37884f7112232c642b8caf8876219a656c855194f10ec4324c0193da323c4ac8bd0850b00d404b8c9709ba139414285290a2e14bc54183d91801328e15481bf14ea2e746514c0192ee047c652870919020e5408f85c9055a25dc1118ca7090e3002655cbcf0391329e08f8c81072a172415689770446118c25880e30c1231c2142c4e5006a025c64b8977125e088c142851906de014c1ec893503a6))) (q (ReplayFast.packedGroup 6 0x3e40738113069613942f88963115e179c25c45f188ce06d41d3c36b19062ee20dac0f915de10d2043c097036a047c04343a18c02114c5664087810e11b400b4087836a13740cd801707be025c46983a1074e0da462187f513da254c237805718b211540438acd046217c2469c1b509ba066c00b83df18060dbc20d834b08ce03e402b8c5918861fd61b586170fea21a20dac4e509ba005c1ef81b518a22a0a466c9570446267a0dac01708da066c00b83df012e06d402b80df020a19c415a8601045e08c42338be307820efc0e187590be301ac46641b5812e005c26e81b50be20da41528b80919b297c2f9c00d163917c626e8c03100906d60cd8097009e13940cd801707be14ac601836f08360d2c23380f901c6015c46682d7116e17c42f281b50be5233626e852b1806005c1ef819b06de106c23380f900ae201662c8b808feb2f1c44c47d388160ab2366c86f109a24e444942a598b206f422a83bf010e2b3415282b6836b06d462b4637806200b421a45158a2e148c1bb443f8c3220a21a7cb4f056d066e0cd8097023e005c236834e8803197c3bd434f8802005c226895f069e0c1c6478b808803066c28b84dd0802005c2268ca08803066c00b83df06e714a429a8376837308844e6419b802e11b40cd84851701066e0cd834f002e113464783068337005c227844b012e00d40cd895f0e4a314c04382310e6a1c7c3ac8bea83370f7c225837518a608c4117894a810f08bc0dc82ba802f005c009841b069a0d3c043862f08ca29bc30182a70841021e0cd8017069a0d3c0438baa86e30ffc2e743078906121c00742c984460b2414482b303ea0cfa142c86910b210e421e87d283db108463a419b98b6005a0b5c43b10c1021e20d8a6f0496323c0074017802e00d4043845f03da0bb2043c087174600d41428017033628ec23282a701be021c0b5830718a60dd402a82f30ca623ca183c19b17010a160cd8087002e00d404b862f050a304c28a822f16910a1608f8a3b14de0a1451d88d6850b08bc40241ad899e1c220cdc087002e00d404b819b060e231422f846116ba06b446980e303c20a145808644850b0f4c4fc83bf006a2cbc26682850fe90c1e0438ba3012e0c1c0cd8087023e025c01a893511ae0dc404b8035126a021c00b83f70aa62a1429182a50c050dc604b8035126a021c00b84dd0a2e092c1528936860f021c294853506e5066e0438017006a025c32b819b0c5e0c1c462845f16ba01b403781bd1266047c2e88c1d0a2e2a12183c097010e047c04b80350cae10fc46b41ed89ba1c220cdc097006a195c31780870a5200d429a8a8512ee1c8c037806d005a00bc00b8a6f13f2015402980970d99021e0cd8087002e00d404b835b060e0dc449a8401119a262c2a9897708ca29bc38f806d00de0aa40f686070ab21c442e886e90c6e18a44cb48cd812e00d40cd8307126a23342a9862f12ee252e2428b2e919b066c00b824b010e100404b8035060e24d4317894a8803100404b803503360c1c49a8371002e233249ac95908b6226a466c8cd0bfe154c4bb8ab88aa717fc22d8552919b0bb446644018336005c01a80970cae100462a805300aa0f4c4bb8a6f0c5e00bc016806d0e4601bc366c6cd0bfe0962366cc9d190d195e11789d48803021c1b88543060e066c01a816b012e18bc1ad89350b5e1b3432b8400926b0d6c46b83d308b60ad415b8231037a100402b813112010dc6183819b010e005c01a809709ba139412583710a5a24d44c5c8cd07a62d2c24285a5919a116c44d824b054a0aec0de81c300ae040459785a518210a9611882a500cb01b4032493594ce24d44a5c4850a43327c21fc45b056a08c4597437189ca1374183819b006a025c2908a6706e214ac21f8935845e07140a3814a887f121446b845b056a0adc11881c300d610fc37f48d792ee2cba1b8c19b0a42299c00b84dd049613941838087006a025c1b8452189ba066c00b80350a4214ac60188cd88ca0aa42ad452189ca1374183819b010e005c01a80970a8a0db45a5824b06e3148464f845b06e2226e1178a748b4b048c04d452189361b342d2822f0a411b3624d823101ca291c60843078336021c00b8035012e0d6c462845f08c22d740d683d3077e038c0de8307153a1b3462a88cd056608bc38f806d03da226a466c1bd01c6231446981e1119a2edc2668b2e919b038c62188da9137252c4cb46cd860e05ac0cd8035002e2d740de846101c6117c1df8087012e0d6c29f86cd056624cc60a85e903cd1b3646288d30596078420084cd0a431d7c509800c88031c7c37286cd0d862a1c0a988cc860f005c22f83070a66300a183c0350336005c5ae81bd09ba155c272845f077e021c20081e70bd207e42e88307043910060cd8035002e234c49b419b880200d4485819b1701100601a8017012e021c290840118c628ec2328a6f0a7e08bc634484582fa09440d1814a900b0acc0df84830019066e00b809703351cc6430870d888e1f9a290c035002e137452b84008a2b117c23083d301be015a200c017006a304c51d89770e1a12140e941ed805a00bc0f643d981c60aea0d6c017006a06b45ae4371965e05ee1188602810f005c0438035098a1c22043c01702f600d4043851f18c22a14537816b0a4225dc200837100aa05c41ec440186b61c7c37286cd0d86) (q (ReplayFast.packedGroup 6 0x7cc2cf8af28a431c5c383861511261ff441f88a1041a16742ec44e58f5e286c2b186151765137606f822312ae2714249c2b90a9a25dc23286010836105415c81c51811116e5ae84630c02153415c445781fa12da226c04b0ade2e0219dcb4f054b08a45c44207866a12c204bc4990b6d012e00b8097009612fc277823d040e0cec29882a50e4a299c16c8057077625dc65242a5897e078462582a514cd0cee25f852d0bca1d9c2ab4207941a18a2025c04b040e087e299884f114e110c4304207840e130c02584c10e3603942ff809708da18a4497862f118a199416b8483090e113422b42078096081c29987af17bd012e5b9833b0a66087c26085fd012e11b431782d905ae015c02582a314f62c1423083b709020c44649404b8bfe012c46284810b8a0672025c4c30982012a19dc21f09ca025c00b8545098613042ff829f08da18a4497862f0cca0b6416b8a8700ae1c3c206872707ca0cec23c845b0c6a0bd422b433b8bfa231423082a30675087e04b801709de1484103853302b2058c42587250c5218bc16c805709ba1c7c46284810925081e04b801709de13942e48545047a1d9c23686290c5e199416c82d7043e015c0b4840d027a0f941db82070be30c4c5d745218a4214cc61645a58462107430144dd883613741dc84a71561148604b801709de08f427285c90a8a1d9c290815d027a1c94314862f0cca0af416c8a1f043e015c303840d0e320f9433e83b7040e0bd430d8be7112e1ac43fb452189de08f40b481e10a1311b431744e59216025a22bc2bb161a1422226c3111635081e11782bb040e038c006436f846226da11ec92f02ce1c9204bc017012e2e0425f852109ca115c298871b083a0dbc11e844d1776049458d453188361b32272c4e5047a11345dd8125092d148625f822f12b207142f883bb077e155c0ae80570ba2037c5dd889a89cb139420d841d0e3d1396366836f0e3d115e5c084bf002e115c11184ef02be14c449b4457970212fc04b8671047a11345dd812509c9113611e8c9f0782116c22b844d0776226c2d285208ce32e0425f8097002e1b0c38b86f716521854449859d09ee05cc338841b083a2cc465281c5077e11743714671897e1b341b78ca50e460eec1df822f038a19c40a546c3970212fc04b86070dca106c20e8ca5077e11743bb86c28dcb025c3038b81097e005c366836f194a0efc52d86c302ba0f6a361c6e500d601b431b8265074e14cc3614777838a1b8e44d855717761742338c15d0aae2d7402b85d1177619c21b7c23101ca0e2c462846718962eec1dd83bf00ae0dbc00546cd87820d642aa83fd193d17c64ac81c502960efc2ab82030ba1171605b87d68a63106c20a841d17f914ae1c183588a2b106c26ec46108be037c1dc805688970cd422f438b81ca231456683348677130c26085ff006b00d41c5421d866a12d20e0c4b1067612ca04bc0170a5a2e040e084bf04ae0d2c58d84dd097e095c1a58b1b01c60c4c44d84ef0ece025c0b441c1843a2e0425f852b0a5a005c28a822309de059c0af81c113ce0b4c4ab8afd0776179c1f2844b0c05070625f834b04ae003c0e04515897e0d2c12b87770ab6116c272812504520aea272c61515a908765c084bf0696095c2968017043a125c27284dd844613bc0af84dc86df04841b744e5897e095c1a5849709de038c3b388bb09ca05a4189889a89cb07840ae82b904621c7a24bc00b14bd08765c084bf0a56005c10e84ef02ce057c11184bf0696095c24b83a709bb24dc20d841d00d5125e20a83da86df040c04d421d970214ac296801706de08721d3c00d001e1b8a10ec4bf09de0e9c10e43db866a2d721d3c7670aae165c38b86f70c2a1b321b7c4bf0a5614b400b8777082a095c45d8393085d0d2e2d98af8866b11ac61b4257877e16c42aa421d8fde181c19a8265100d079e4e28c32836b1c7415c81fd0391066e0f082f2812f078415b40358982130c0164017810e00d400b83df0a2900d600b846d012e021c0cd803513ae191463585c51616005c0da8bab01ce257a0dac097010e066c01a89d70c8a31ac2e285011616005c28c85f10a322584073c41b001e038c2334035802e11b40cd801707be06d454e81e7006a004c20d834d08ce03e457780e7092e31020f3c1b5002e0f7c54e819b05da263c1ba841b085e0dac237805718b2185463341cb887621520dac0870a3213740cd801707be300c1b7801308360d2c23380f918a22bbc0738497185d021e00b846d012e072c08f81b5002e0f7c0438377039614ec1ba841b002a004c5e482ed0336025c233846f15de039c0388113031a12e430482568397021c00b83df153a072c62181e706d6320c5cb41e7802e0f7c04383750836263c38441cb802e0f7c04383750836066c23782ed08ce004c5e4898f153a06d40738c1b00e6044c25c83a70f2a327a0dac01707be021c237805705da263c4024087802e11b40da8097023e005c1ef819b09ca021c5c1841b069a0da40da83730a62005400984dd08ce03e457780e700ae01cc0388113193e06340e581e70cd60f6a0f3c21d03ce23ac17541b5802e11b40438b8306d20d2c1a6819b036a17c659a836b190630c20dac08717060d3420d819b08ce004c00b80f901ce01cc1a584dd0be2327c0da8ba88be3021c5c1834d0836066c2338013002e) (ReplayFast.packedGroup 6 0x9cc4f587ab06aa133c0a1874081bb1054240825708da118464083c707760014096857f0d52172c06e824702ae18da386c70d10b51db64308aab167913e627c8a1b0ac613e450d875f95561cc217bc2f710a91cee6588857088e2aac3ee473795561f94223885e89f3185450d84f908911c6e20d841d16a91c3622387e08bdb07140a545eb899a052a22bc457089115960b484b08a731864411445788762ed212bc9cf1869085e235840d096100260048c6d04ae1cdc00482990012095c025821708ae159429c88608acb23143b68287169e1c6c2b986828a73229c29c856488af095c22b82cb066914e629c8c0e88af002422b421784ae002445388610876111c43882170fcd115e3868c6684af0024025888b08ae0af44538257102e210c39d87fe84af05d412b445784ae19844bc42578012012c445875f04ae1dda1a5c17311f9067e117819e84af22a430b889d114e21841a582570bd617b40f2845684af22a430b889d050e231438d8861114e095c0718461082a2cf21a5c8a9057a185c44e81050e860d2c3bf895707aa256459889310e351dfe40b82db0c0e1c4448c8443046a213c0a985390ffd1d7e3af877780120a623afc0090ebe1db40048c668edb2314143871b038a08bc32b82b9023a037c3a182568ebf22a463386190e1a20ba39dc539184d1c3623783350e861c340de834b0b6216cc1b78b1b0e36038c390c22f05711c360de834b14920dbc38d46fd83fa0ad2295c0110159103e5a784da840f103c10340098a56217400485391096111421c87e3155621b2372cb1f02f114ae00485390a56276a12bc4cd04ae1b9400646fb802a132c5bb46e58b6631ea371c29115e11b3626583c10ed51b0e2ba84578e86037c19a845708b51a0e1dd8958871708c41c58af700150d2e26583c104ae0d2c07346718446292c02b46258bfa114462c452b955605da004c009034a242c295460d899a08bc3af45e992b2195c1dd8b4e8b5308c41c545438b520dfc27a452b80121dfa254c3130622125a1e3c4cb078214aa1a3c22909b50cf603d807d065905a61d189ea801305a400483c70c2a224a004c169078e0022108c00b14c107361f484f48397136c4f08b08825b001431740098096072c00486150ff9002602581690a861044103800904b609ac132826f042204b4240848709060732108c831100e1f543368b61026624041a382150669073619e866d08761f5c4048b6f02660c245b08340825b18542088207107e04b440a400982d2012c2a18411040e07342408487090617940048bbd0c2a20fc56a866d169e16cc108830309520d0a2f2c7ad004f10ec3d840098ba6112430387170dee009c38886e90036151c5de861500122b5440a81c312ae088c18882b2839b012c0b481cd0a85136e15a82b301be136a0e6c1cd0893185442f41cd8c2a07345e542078ae6005c22441cd8822245c0638abb039a15d42f582068b8b29543f2458189961db20e6c41513d610c41c38383018a31ec31b412d8cda2d840e685e90b6216cc56a812d12e915b642f84f9979a2aac22387e4839b104433684f90aea073227cc0570262087226dc1bd00ad11262b983bb005311ac1f240278052009c27c43cf8e4a2d721e3c46d18bd072e42a81cb078d0f2e1dd83e4878f219455582f7888e1f6a0b4c61b02d1021e1ad8989010d07460eb8a0882d321640b48521088e105451a87de82eb11b4330858282a30f84043400982a6099430387110dd213643c483cf0e2e1bdc33d80090e3219f448c81510b5205d417e81d10ada1bf436f868682eb099434586fb168e15b20a8c15304ca181c38886e909b20d7c38b86f712321e240ba81510d062aa411c421f822607ce0798134837310445184177972211243ea416989021482025c1f30bca05a445381f3067621040bb84bf0aee012c277882f029a138440b8995119625b20bbc169043e05a444e88a70b8a05dc26d81b882ef05a42c088a3112a166442087ff0c1a20bc2a2839b114e1e5c3e381f30a120af400283c707961c5c38c87070dee19f4516817713221ac41f4840505ee22e2306c169114e07cc02588d90b0e138c610886101561c322e2c1691082160445187ff041a229c44a889d0b32205c4ca87170e0e17642af804b17a51386312867082d317140b481a58c3a20aa0b4c33b03e618342bb84bf09de17140b4853302b2058c0d281a3164e1c941dd8a6700ae040407e84e101ae1f5a0b4c33b03e618342bb84bf09de17140b4467182ce1c9453341698aee12fc28481e10c4a05a4612822b139a2fda312c1e10aee12fc0af800507762c9a1e5c60704b60f2c4e58a8a8c1b17145e945e58cca1cea2e4c073090e0d5a2e2c1f3009615dc26d87af177216de30d85208b0307cc249c58108da25ca0f9c49303e60a620dcc1b90ac705ac4384531988e155a296c0b7005914865e3886889cb2a44435444d8c1a11340c28c4889c31204041c41513d610c404184df88be119c2378aee89bb111c3e6449383e62ef2226c1450c190f2e1108415133a130426184df187e286219dc4e1010d07ce025855f09b6138c2268b810af2164c2bd80eb01be1374114833b09ca14cc19a8493057a286c50f8a870e221c5c38c872112321c1c33e85210f8e1d8c3cb889511521ffc4208817114618944d1820d0d620f2c2ec832f02a2))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc65685c30b2e13dc04384f502e60de402582ad0e5e09440ce80c1034600b4266814b0aa206ec19a831e85ef105421880c705590bbe34681d905dd095e00480d10c8a095c64142ad8c322c8a12bc009082a05a4218831b15d9091e1dd88c281a303445d54217881201cc5ce8be118c9071e57d87d681a300241df85c1008e01cc0e3820f0b2a14f420489ed074a0e1c068420f80a60f8c63240d180e60efc2fe88b508ce11bc2578aef174a03420e3c047077e00242e0807500e614f42aa85590bfa13340e388b508ce01442568aef174a0ab42578431074a034606887d683d70c7424b4113863216a403540f3822603cc60c4151897e2eec2ab841f09dd03863248150809f0c6c24b4047801212140048047062a013a023c00901c2011c242846d0c7e17843654047808e2eaa0dbc31b0c8106ce18e8ad482d312544d94155862e183403641518b5e18fa0a1c5570bfe0aea070c6550011029e24a863e8097106c2c04047801216bc24286550c7d006e37b87070b4213dc0f585d88013012c00d8009114e13e429e853f008e083c33287e70366110443840478096006c44588950012228c45384f90a7a0e6c29f818f1082011c44e85610b32029c0a1881705b626544bf878d11fa2b2c38b814f079203820a1cbe9082a12040a8825702850546145846d1902085c1eb8004814f22742cc856110820e6c43080a7102e0b6c4ca897f0f1a23f45658717029e0d94070c7070dee17644c8820b0795029e236892f17a5011e00d88410096222c00488a70f2e1d8c3e384f90c4614f42a380470abe1aa407580a7102e0b6c4ca897f0e22055437484d510c200641b280a1008a19dc15f8620814f13e402580090a7a006c453853f02a21cc2023c84108da005c1238861025a205c16d876d0fce0384051882f057e2c9200dc4f90096002429e853f0036221c023861b1105011e44088850b3a029c40681690fb6099c30387170e1e1c1c39381b7106e199417b855f0d52011c2ec81310412268217bc66508da005c1238b84836f1f6c133846d110222142ce861d104603842af86a90afe1a9c06585d901be116c23c84ab0c6a041c19187f082d311b401b861d104603842be86a90afe1a9c06f812f08b6120c243827f0ce103862368017048e2d32053c4cf0b960bda00dc01b014e2dca065c6a908e61a9c316401989ae006426a40a78036029c27c80e10afe1f5c20a8481079e069200dc01b014e05a200dc009009614f427c80cb014e14fc1cd81b708da0e8c14f83990abe063c386801b0c0e265413387d10cca1f5c240856480371c4438b801b0dd21c1c37b804309ae17642eb8929124e053c0f583cb87d2101436a869302f10e8e004804b0a7a13e406580a7036e157c35480eb07320e6c386801b0c0e265413387d111be12043eb401b8b3a1c4438b86e90e0e1bdc00d84d709aa2a042eb892902aa0f241f48a8e82d305a43ee41b7814e03840db439989ba201a0dbc1b7088e2e320dbc61b0fbd05a6223885681c3029c3eb81b7002e13e402580090a7a10541e380e1174e0eec1e58993074617fc50140e18096002429e81b7014e005c20a83c7048e1204070846103e605a4259436f837a0dba155c471169618aa053c4f90096002429e853f041e029a148c0e500dd083e148803708da1994099894f096a120c243820f15d9029e15580a716e50aae053877f0096002429e82ab0a7e032c05380d7006e13e43ca85611072203c4ca87110e2e1ba437b87770c3a10345a588268557029c1cc82ab0eff186c44642ab8abe0024053879501af186c44b40a789f2012c004853f0a7a0aac06b80a68a1311c431440d7806e142406b86a88a1311b400b824716960692053c2ab09f211b41cc86a90afe069409780df08b6041c2418487014e125c0e182b90c0208bc23283c100d90e6628484f885571dfc1cc84f90556157c35387e08557012c004853d0efe0e640db853f006e032c27c8017048e2d2c3ea82ab05d2035e097810104fe035a155c7af03ba078438b86f7124e05cc155477f873206dc06584f90096002429e883b1022098430387110dd2021c3bf86a718151dfe1238b4b18150e660db84f90096002429e853f07320374317855f0efe1f863ca87d58c3a20923cac04b001214f429f803701961e543d7caab0f571eac4ca8a8a8f57201c21d88088f2b167438887170dd21c1c37b85d708061dda3bfc12f00a2014c01b80df08b6120424184870c5a129c338825b0c0e1c4438b86e90dee32c43bbc59d010e2472338c0d515da08a418884da873303743178c0b00a2037c22d848109c90376354862e819703745b980dd001213e4025853d099e032c0d24217882a320424083d704ae31f42c741b788da13e20a8c5cb099d037627c80dd0096002429e853f02a21f5a065c46d00a604b417380510446037c0e5867108b607f40e28483090e032a0a8c0370b9606dc0028151000a103416a85cb006e11b41d6839907ca157c3138777042e281c20d82f105c628521ccc3b707720e620dbc46d0c5e157c0db816116be1dde0a6816109ae015c373840d0de20eb42728a371961133e23686a9002e133c31745cb851602ac0978714899f11b448280050c4e091e20683ca81bb13e402580090a7a037429f41579642241206ec4150902095c2368c8105da2aac06e8143939a) (ReplayFast.packedGroup 6 0x3f427c8b870cba157c30e8bd3108215dc44586bb11921ffa27cc65d08da18a42b88bd289e70244271c4850c322fe204cc465013210821c1c00b001e0e0a26fc00b001e003437f44dd8f3a2b843ef4383801a1cd20d2c3830ef5024626e846d074a024444c81a5114e11c432585c30b82125c3eb812b096913761d28b9686a715ac56b41178aee045a16ec41506a5020616e80808727174c1c944cf8cc216143a7858283fb16ec328863f090a13142478641024a24842898aa103fa15745dd83d716310e2e072838a896f2f6c64540fb84e203ea0f3c22103cd06d611181b4895f01545a1408180a20202256c223158d0b2618182c88957106c606449584ea2d8a0aac5c302a90e4e279839288e713244be4471890a2c1a199c2710665116e1538966885718cc5de4095885602521a6c34d0c2511460f2890e887f01ec03e832e882715dc52743ed8b3e22c21e3c2fb0b5618d21d2c3c70cba0e9218fc3d70b1d011e236831f12f218a40f283831376011c17443cf8cb6182a144c2890c210f2e30e889483e712dc0f984628793323c20f855a878f0f245fd801d078d0f2600e86190f1e0f1e328860a86a7088420e841b06a6058c3a043a7811e03d405643a5803a182a1d1c80d0ac2203a19dc277142d011e07b80fd06ae118c1f684b6803b011c00e833b0cba11b44bc862903ca0e0c174838781fa12d21c1c97908da255439c88d507ba2bfc632433b803a011c18fc65d08da25e4314800507ae0f7457f820e861f197448d419d913a15844c28abf09ad007600e88930c32209200ec047003a14bc0ce8083067619445138bab0ca218fc08f831d11ba08142e0804b16de2eb460b42eb8c7e17040d9421795da002c058419d808e067400e852f01050676023801d0a5e309461e81410a5e18745f8401d8732011c175819d042e0e0c08f865105ea18fc187853b003a20b444487fd102a20fc0d986bb0b82080200ec539087e159c30c87eb10320074400430f97ea14e42cb830f087e159c30c831e8707011c20a808308620314063842f070e0e0c5688aed0c6e182418d8a6a87331e4c5fd4393853e166444e4363801a2f921acc22514b90bde1b1884e85d7011c17b82eb17f50c7e40f837d10350c3e30c881c85ef011c3c982eb8ca2246a10bc65312a106760238bab1282067429a808317e106760238bab12822ef20b1c13d005d050621c881a81f708845bd8c70811b09dc3cc82210eea180c4ad84cb0119036e5b7800d0016003c37f84390e69034e2c385088123187c415408789be245a023c08701f6011c19d8087001212fc175857705ee13bc27080910ece155c2e18497063a2c0a048c4bf0aee13bc0b181590e4a1bec38f8b27083a0eec10b4047810e024462280470c9a0022048c047061e021c00485c10b86024424b4047810e20ac0698087061e011c29f80090b82170c175819d0bfa180420d8415083a1c7c18f80db02ae18e40a0431f8e4a11442bf8c76833b021c18780090b86170424b80470a7e067423682ea833b0a1c2308b0502361cbc0ce430f85d62c1c0044247848e1652027c49f009e1912175c087172d03ce1fc83c4810f0024023808701e6095e325846d160e030c175841d12f2190c210825715b90bae236864b1179095e1fc8462843b0c6c322421794ce11840f081d781ee015a0d1c7a3155a25b459140f3810e0024325846d096a2c1c2e085c301e6118c0a8c549003d050620a827303461c6a06dc5c102821aa42a4846301b603dc46d86390c5905062e185c10c5218bc31c89bb033a2bb40168b9f108904a60168430820f225c3fb8a2d1071033e1fe83f906b201ba061c07300e21732053c65912a1021e0438baa8123196418740878012029c2e18087097e011c0a08545042e0cec06180d102a2106c20e806b019e13bc0af8090819f164c2a4846f063d024620d841d00d618042e184bf09de107c0ae813d0ab60cd41dd845d00ae04a410e86590c720bac08380cf0121054625f860304ae15ec52181d711761cba068c00f001617ca053c009010e12fc02381410a8a085c24f80a701a21912053c009010e12fc02381410a8a085c19d863f0c8a196417a8151014e2484271846f050e0e4c4ce8601083a07b4231854d0296186435f4393950e1c6433e861910521fac4008819058e1ac210bc5c1077e05a419a821685ef17044f84257866a2c5422f41418012021c25f833b02c614cc19a828702820e4c6218257083a0bdc2e183a700d6056427785930a920c7e06d846285ef0024043833b02c614cc19a8047028219140a880a70af2104c0bb812f0965095e043833b02c614cc19a80470282117c23083bb08262f8402b4141973610546418bcc818712fc20a83c70862180c576811b018600b423381410a9213ba0b1c1631485071e1c38c4282d30efc3b540a78b260542043c009010e071c05381691799029e0538bcc838f0024023853d010e14fc12b8169038e190c102831d0559071e2e083f307fa162c00b81c684af0024043863e82d305a432141b38c8608140d941bb877e16520b4c205082a05a421888dd166e2bb2043c08710be2f3422385c481a3127c18d8ad4810f1cec5d580090cb20344023853f04ae170c31c80870c0e096c06087d70f56068e64880bb04420672060c4150862031c57640878b861c4438b86e90dee)) (q (ReplayFast.packedGroup 6 0x13e43ff40999112228441f881509f21ff201ac035005a026406480d31702050603880750452070c22482bb01ca17442e5806c81a71974236862d05b22d2c2068118819308a451382830cba094c53580b7165e11245c0409996b208a404c80d3069e322424184090b520324271825901be087c0c6814705e612cc0a483a10e11034e32e82ab0ad6120c2438307028200340d6409996b208a451382830cba0944129834f031a051c05b845d0292037c2c1844d170100d6016852f03e60ce401c860b006a01d4038896f094e026201ac1f3005a034c1a780350b52120c005403581a60d3c01a80c909c612ac10f845308b21024259434f890e0f2a19ccb59005908f60ee806c840f13bc2c141f3953600b20eac335078a07520eec2311259034e23680d2805b18140328a93005907560df82a9195611920a1c483090e103a09ac957054611441eb846281b7088c38e82b301be03940e8899e805b036c0168667026a07fc102820303a904d606d831101b601d41cb802d0672199c3058135005a199c11e41358386081c0ee83730286039409a41dd8ae61d0c1bb80df0f6604d20eac229144e096436082ba826b1834025806c81b700b4333891b005a242c06d837d03aa179c3338a270796103c1fc81f308de04d425c41d5805a0ce41a780db1216199c1148a270796103c20583950bf208640ee805103aa0d521cac40b12160f2c3338a2704521b0c1f7844f0b060d5609a82b90966115422987d30e120d541ca444f93be1b7400a800d072a1f4a06dc483090e036a207c79d09be11141c1437d91ce00b20d5c07100ea07fc56182bb056606ac06f819a869f00b43338536867300b429488e68283025425540998b5200d406484aa805b1814016806582820262016c065090600b4227846d066a08a42cc8acc860712fc0de85930ab500b60168b81005a197411eca2704790a1611482810a122484129423d97e2186c142402d845201942418449038216640168553099a235a0e0c65d0ad5034e32e80d30c5900b60328487090608a43848a77089211640164065855601945c040cf89da13a41eb805680cb0194155823d03820ce45f9846b066a2d3c1b7834f060a0c0c644837d0bfa1334067437d8672312c1be81ba869f0cd41b786570742033a0e0c2ab047a0ce45f98065118a0a1c59784cd03820c141818c89077e32941be88e0838323141438b2f045e103c2f4865707ba070211ec0650cd608f41a7853b077e24f229dc287118a12fc652856508c50d3e11e84bf08de0cd42c981bd1896316422a834e819f2cbc26583c1050e11ac1bb85950096033c1cb4065855601945c0445d84520aec0df814509c6278c29d406584520aac032833917e6112431085fd083a2cbc0e2845d0b320efc652855d06fb157c2cb8615112a21c4427837d1115117620e8b2f0bfa226c32b80df08ba32942c189d304ee05f416e854114fd188611484490b962cbc07285a908ce0efc2cc406580ca17ce1558b808ba318046388adf05061b0201ac5f304521c24260803480cb12fc032846f066a164c3128c59037a312c2f983bf08aa0f040a185a900da1742032c4bf118a0a1c032862101be11742c98ca48c43019414388c50c420aac23183bf00590ac607e84b2805b00b42f88b2e805b226c0168ade80cb0a1c46284bf173611845ae85f3126e0ac42bd806489db13b40f184e88c430aac1e5451581ce038c2d4889b00d5039e038807301cd0f2e071807104520c4c27182bb159a16a415a80bb066a145464a806b079605142e489d300a60bca155c65d08da25e41558b4b07ba12c2309c7510f0a1ee4340454d817e0a0c2a68a2e8be7130c52b45e18dfa0ae205cc0b90865172e1178a708677119c57a8460833b2254420888b11461ffc44e8393093a067440b814d06751716114831115d116ae2b0898487470e8c408459986220c4c644459183c205c22c3c1c5089a25642ab853b077e08142e8458583c605c22c1c1e505e5160605f89488afb078448a456b81960aaa2a6c92104a908f62a6823c8acb037c2c9423d897e15e41dd823d17b2327a2a6c5790d05044e0aa800d1782044a277c05309dd14fe27584ed07c22334277c0510b2108f625f85790776323c64f899318760ed423380e51949005e25f8577047a13bc00b84ea8a7b1d9457682291349072656681c88a7708a4128453989360c6432140d381a62d2a284c229130513e6560898c85570aac31444f38632044a0aac15504620394523411381c6226c038849b0226039e1e080e682ab170c0e1815509960f042ae44e38452094c57282588893132c4e343cb8782071403543398892218204cc339103e200440e809908722a2440d4099874a121404c878f10590ce619c830f0795026632e846d0c5a001446a8905074a121c13b8a2705ba02621e5c4e307490ce61d284850c3a205a048c091028220ac2428bfe85d309fc5ca4141812212140a083cb1049050604884850906121c19c881f16462a4c0f4882f103a08cc40c84f308da1974314862d03ca0ba407580fd0282157c32e882f0f4a1cf43b88acf097620a4201859d17a615dc41185d70e0a1c0437586f50e4e13541a985430042294a279c61510590ce60488485090613cc236865d0c5218b427c873907ba12ec19c860e89f3197423686290c5a079411989bb05d2) (q (ReplayFast.packedGroup 6 0x1214321846d023a2ec446a85c883c3034c10785390a790776325856c830f12140f04183890a191417a849f105a12f40c187fd04d6181c38c867d14561ac440a82bd0442267420e8bd9030e057c0f381dc847b192c5e6421b890a11c41028642841f1214100831b0c85081e61589128407171c31f42018c96080462241bb882a12140dd42018c96080439b8aab0c2e0aba100c64b0fe907de24d89ac836f16e40db40cd898a275c0ea831d077e27bc10780cc83e714944c041ed938a267a0f0c41516ca0ff421741c1882a048408e81c111f104a6005812883bb07b45ce41d593ae16ec262831d1541042e18a810b0a2a14f20e9c15f02950676110819c8307060c3a9419d817606720e4c43b0ef906ee23381bb085d05ee316817b0c5107060dd8466837f1e8454a879e83770fd41a8833a835b04b40028b408357131c264806c834313cc24b419d84ea094a0cdc8d900ae18bc0f084ea82f7270c54f4163898e1324035415d86a209220a4c4c70c05051627f825481cf09743e540db8016003c01540d389322492066c5bd0375011e32e8046815f02641a880b680cb0194016402f851e1dca016c029004600b426384c9098a02bc0718125005d02be01488e9152600a401680af09fe149425e84c5098e17fc0118483019a039400585e101ca002c59980d3062206b40ee8acd03a9034e32e846d169623544bb40cd8992131c0e98aae815f00a401684c50992131c0118481090602bc1c880cd1242050428840cd819a2d14288806d03f60772066c37103fe08f2057c029004600b406d80af090612f426284c9098e17fc30586110cba03342838031168a03944bb85e114760f141d9828d035903361d883ab00560bb44bb402f80e201ac118815c805b008c014802d0a3a03240178965090e0032017c029005a008c243851d01920524066802f0016034c0ee40cd8a3a032400785b501ce199c06d85fa81930fec1ff850a805b008c014802d0b4a051400a822f11a2273422c817b00e2049444d85cf019a2b640644145805205142d28163083607042824163828a008c24381c10052169430185050cba11b44bc8b4b08b60ee42324145805a008c01487090c02106c20a845902c605ec03881250576226c0a285cf15b505ee00681bf05760524102852302d30e4450841638e1200b40118bcf090e32220aec1c90575039e0fc81f70a19036e253860a81a707ec0ff850c815f128c305402d804600a410d870903122f62011c2ab0052008c2628b80804700a401185f3031a0efc2de816917b2112a011c02911d200a401680d3002a036c20a80230cd60a4c30585170a460e44073800d07520b242c880ae81cf08bc00a801100e20c142e780c8815f08bc09e813f01ce144a011c0db082a034c00a8029015e148c1c8802d00460ea403885cf08e5008e06d841501a6005401480af0a460e44016822f002204f42898141004502be069822f005a00a4057815d075201c407185cf05720514286415d845e04f409f850d01cf050415940af81b600a420a80d3002a00b408f83910c22004415580af01ce255c169823f051a11ac20683a9096e269c1d940e7802a047c1c8801101ce16441d480710b9e0e12073c22f02fe2c442e781f9142605040d081aa815f005400882ab005202bc10384eb09d205740cd839f066a0ac206dc19d01a700b401481630e1100b6014802d0be2145406d402d8052034c291802d0836107420a8760805b00a40698517055600b41ed80e702f623141b7800b08a21cca0bdc17b0b7e32220bdc75707821652069c2ab0052052c01683db02f605242d480d3005e15ec1e0800f0b7e16520bdc0290296039e073817b00d506b602989fc831b0efc0c6419d845e2344014418d8b7a23820c3c3f907ea11ca0b1c41b083a14120a5c41b083a00ba0a4c0b71242237428641478bc20e2a0a0c2050b9d00be01780310a1d04a6007800d025104d6430884f088a1f9a069c5a90a2a1ccc007800d0062034a08fc50f0a16080c2e740db8c1a16fc00640d3971e2b22066c50d030e05141ec8b448193144c564814507b1008e0c48473136a09442e78283004502de2878ac30a1502be28b84bd0a7e057c282408d897a0e4404688e281330fe41fa850a811b058c2874029805212141d28065862a047a01ac03515da0a1201ac2810b8900b602a846b16b900a60148481074a0aac5c0802909020e9420a82ab0c4100a63028065152600b44888099006a00b41878277069e2744014859908122e0424182770446023422483bf0bfa107416e8bd9194a071409a82410572090c09e845311d603342594029805a09dc4e8830f0446094412980db12ae0b44235840d0f8a26e412280b7019a12cc2418c8918e205041b383b90b1600a204cc0350e5200b201ac035005a0c4c1888b59028e034c0578c890906032404c819c81930c4c1888c890452112431083bf019217f420e8bd9049a32940e28585029502be016814701a62d6401c803506220c4c29789d1049a2e0411484bf126e112453b80af029206342bd8335190e120c1df853a831b12fc2758ca50ece14c20a4c4bf15aa1c8c1df81c50296139c4ac4147805a2d6401a831106262a6c51382830cba322424180c917010266100829f0c2a0262064c621077e17f45ec88e10b0e165c2af80990c2a228c420888b102e) (ReplayFast.packedGroup 6 0x7fc32381bb040608445a981dc842307dc06681ff0c8e06ec101831703b9080e321892504060c6400541ff940a21f20ddc0cd03fa07dc3238092818710f4431409384520c540dd864107fe030c2e68b3f03fe2ad415d82d9012603a2066c0e110fd02c606680b10346180414b8580816300ec20c82830161039e10887d101ce1f32108c21104c6097c3f64211900609a43f4420f8b82170c0054207975a0e3c23940cd882a03320bfc17f11d907f610381fd10a5081e0fe83cf0a6a211c0fe865b088a298a0fec3cf0a3a00a20dbc8cf03fa06dc0474201906a0be4410409b813601aa0fec70b03ba13c2066c853019a1f620fbcb5710ed0256291838911660ffc04a41ed8ac2261438286790f8212744098801101618cc01641e792a2261c0f341eb93821c220f3c48f00150786112822700d5007e0f082e505ce236400f41e18c96078200fc74f003d0786315862d0b121d3a018c5890061077624784910015076e118806a83ab0d341fc8556839b16c42d9800a838f167c0e685d683830eac42641b584460ae20d9c5fd0aae0fe42ad41af8b7a27da0d1c419082e01aa0cec311162d05061ea8b18822b264443b4107850e231403540fb8836241a063c1c50e4102de263838d085e122404ac433016e10ba048c7d7033a05dc0d185fd082e106403581b3012214640af8359133629a4275825b0072165c2af83b10806178c565870c81231f5c0ce81770346106420b86010bfa024421a86b7091a002c5648ac3040a0962048c7d70346105c20c806b0312068c04a87d7033a05dc0d985fd082e106403581af0a3e1c340da85270072180428980c7020e03ec138840904a20eb41ba895f066e0242083cb790b2e00e408a840307e6041c005814104b631ba08ac3ad12be04545c541078c0e1c5c3838107159617742b0863a818f031c3eb41b582ee06743eb81a30bfa105c20c806b09161c4c0c48b690a2506ce20a887a835f0ebc287817f007104561ba895f07c20244317811516e1068e3eb819d086610bc09184810912122c0d1800b16d629b42df887b0fb2111c5cc41a3833a1f5c06284328343180447f419d8fae0e240bbc1770fc628f442e41878886211a055c0ab0665058e5c9851302c624820c1c05704261b8a0b7c41d083601aa0b1c1251351055e472843682ab13143db415184ea28ba09fc00b091e2b8a04cc09911b211dc16c862c81a3175419740cd888a211a047c31d001501be3168477117d00be32e802e80db09dc121402f805e0194036402f85aa18ac31683e3005e088c008806f117e015c256808f095d01be028810308f901b616a862b0c5a0f8c017822307e2076c02b81ed020604fc23e406b80de01b4035800a805f088c16a862b0c5a23bc46c858901f227140af81b48057276442a400d81321a9c066400b81a20034007800b00561cd40a88b6f087210f426f879d02ae085c017815482af0034005800f01a21cd40a88b6f087a0a0c3ce4155805226c20a8c00f001600340a840d182aa1f240684155801a002c007875901a3034424b4151935e18da094c051037a2cea090c66313e502160b78085034d02de2168123016d047e1c4896b14fa0fcc08f411d8f6a00743e34067898a019a089c4c902c606ac0378b4482172b3457382b481c3186c43b40db8ad219fa069c65d144d0336316857f0e9d032e014887e816302fc05840c186920e0204cc62b0c520b5c3a7409781320f12004c01d0011024620683ad12be12ca002c65d0c5618a423a8004810700742d3404f90c20bdc445401d803a1214328863f0052034c101806503fa011c0fb82ad0365007604b801d009e17040e08471172d013e00e804f090a025c31f86430b8607aa027c01d0106025c242804f022604740608639092e0244409819d0fad020e00e809702aa068200ec097090a020c571801c810f15d43c185f6803b025c041801c8063059c275401d803a121420a8913040e04a40908916803b00740188c83090a0baa00ec48501c2086c32180cb030e00740038aac803b0c842a3848508e211b40ab821b0b76190c17a8087003a032c5918383001a1e8c06d8995057e09843888719088e246433e84dd03461ac4194814d0422082413f81ae819711b423881511761021e0658b390c61020e04b865502160efc0e0808709ca025c08583bf0382020c043c485082a021a041c0970216020c30c80970216070461440838cb207043258655107e0334041823c819b07042e08075090a060c06641c1877e170424288e117b20f6c23386cd0521061e00783628217025c08580c1890a0474060410b812e042c6148619047904762e1821c8227275c18d81d4821712140aa810a8063055408984f30706003c576800b006223e44a640978402061c08e81c1012e227a0e0c11d1132061c10085d3189e034c242823f04ad061e08e820f092e08040fb411d830e282c08e41bb862a190a041c485038e020a0c3c1c1090a083c20a81bb01c6061c09441c18a42185c08ec48503ba047448981c1189904760ee8bcd041e1214238846d0c86047446e81e111f232041fc8aec83c30474107848503c2079c12b88cf01a1079e08e820f03ce253411fc4850c8611b423883f9173a0a8c4bc41e7890a0474236847107060fcc25841e1823a11b4107848501a6078400589790842118c46a8356823b)))) (q (q (ReplayFast.packedGroup 6 0x21c3de84d1098a063c03e807f0f4206fc355867b0d5a246436487050ede10fc2ef8a810f4a0af42af8597025218bc28585550e4a0502055c0870f7a13440c7807d00fe05443d381970156181c38b87190e0e19ec33e85df150206fc2af80d10c5502ae13782650f361e8405582df117d065e0a886650f4d054604387bd0102131403e807904d6181c38b87070cf6048e5408909032d021e040818f03fa1efc04386630f4e09ac040807d00f2181c090c7170cf6065c073c17302a9021e26285ad0ae2155c2aa85f70bea021c0fa83d104321ce40904081831e048c0ed80810f7e001c32e8151144e039a040c1db0246096c0d884c5031e09ac13782650f4e1e6c3d082df0666020411082410d5225a40e881bb03a6140459d4005800a1ed20edc7c30246079c3df802784de1e6c01387ac8247048c3df81db02a21f0c0f3c0f903c3185401a41db831e048c3df851d0f7a00fc020805900b6017401e81b10c2613140df86ad0e0a076c3e181e100fa01fc54085df0b2e157c2ab8ba303b21d3a0f0c65d00dd076e03e807f1549048e30387170cf601f403c819702e606c40c781bf098a076c30081e101e61ec41c68513085e048c21941db898a03cc3d889cd0f69034603d82bd05be03443d341d583561ea20e9c4c50a262de412a41bb898a140c0c4818b0152002c1de8554836314643d485170f7e06ae22187ac834b020c22f416b882a158a08fc861006a2f5a081c43b10c5032e0d880ca81871314036408d8c3a0472013c7b51556009a01cc08d10e200e43af88a6811b007401c816b114d00e600e8034805b14bc54480c3007212fc081802d071225ec0d14039811a030c54d8039023e00a40ff40c39536051403280c2828b05a401a411f8a5e12f408f40bd817a16f45c74103897e14bc081802909d613a43b3836d06d2069209ac4bf082615dc3b384e9019707542ad4075897e104c2bb83c909d20d341b6836900ea107c0d240778626002a01ac0351146199c48f80ca806b01dc5f885d300ee00d409a80778196148c03b8144834b155c2ad83f90785067615983130622002a038c07500e212820cdc8790b3621da0b1c3931129051643f80650531034e32e800c80db16b42ab405380a61784230846507ee002a029c0e3118d011e110806c806b03e4023802910fe011c01a893f0052185402940b182320512029c65d10f900ee2fe8052806b034c058803b0336058c51a84890069066e07c8398807729fc01d80470a8100ee53f8a0f007602c45138609017e2514218417b8b420fb207cc65101f203320b4c61d0159058e2468abc82bb1224246800a82b710cc0acc5fd115a068a0abc3090616002a08dc157023600420abcbd50236004a0a8c65d0e95052e1c48bc4816702cc2144149818a24da0a3c13304f60d12056c147015a050e0a181f6828f20b41cc801d0f0d02b605680f7105d02b60a480070afe1d3c07b882f143a051c415865d01a61f3c056881d087a207a0a3c0f7105e051c50e41498c3a2874215846d174620ac0a3c81d088e10ec3e78aab103d05160d18a21146a060447240bd891a02f43894143803a2f4a07fc0a1047103de32580ff01ed048e0918b7881270074049413f818a280a096c1a302ad046611585808227266404b40b7882e02da083c229033903a61108150800b1eec00240c5845603a2035c0c500d502a6054806a81cb039403540e9845a01aa009c01301d1004600880e8820b196457081e68187214c06187d8820715dc0648b2d0ca203e607c80ff95c20c7409f40f98ca203de32186410b860772079c43b0f59032600e857700460e6205cc1591909008e0328023003a12045f48023090215dc30a836a815f226c5bf88e08047164c06f80af018e041400e85770ade008c2bc8b4f0cde0e1a057c59301be03ec04b857b020e02bc0358451020610740a340af820e2f641df846701f2039402b83b500d502b6240841508c2087c25a4097845e076a04ac301059e2a6431583e306820cfc07f81df00ad0236297807680a7014c27e80b8808f0a0c05f80470c02251c0d14047850628d4455838f008e049404685ff0a99011e3c58046811b22ac1c78a35024a153446e822b045a058a023cb93085a26d2016c0951245001623681fd0052007401680050cba23c4307893f052a05ea002c65d000a00a402384bd14ed011e0fe8029003a0014023802d02f607cc20e86290c5a079418f82e30ee9011e002841d03fa00a400e802d1872100432f89c30c5a1ce446a846505e22bbc301827d028a23d2002c1fd00520074016809700a6001461c84010cbe0a4c4e1862d12560bc42c88603083601ac02385230c06106c4e681a50286120c5098168808f2944002c02900a6025c00e802d000a145c02388d905e2066c31784eb0c06074c4dd40478052001428b8053003a00b404680c9008d02360148097000a02b400a80290a2e320432e8a25011902b628b80530296119407b865d116d00160fe801d005a001432e817a80a7131c264806a800b07f40028053138604b2002c0970052007401682f1000a01ac20d8148800b02b40148097003a00b417888d102b6015c002865d07ba046204bcba303fa00a400e83d7012e145c2c781e51625025e057815d0226025a057c3f90b9e03cc03881ab015d0336066801d00ca2f4a066c1f7019a) (q (ReplayFast.packedGroup 6 0x1d3c42982e1042a111c21d87d910c604cc0dc809d068502c60468a9710f50276102815c8127023c43e406f813a21dc30d809310fa01bc332864110fd0276049800710f9024e3118b2d020a2812048c66508ee1d3c23a82e1030501be0488093061a21fc04e866500dd027e35480e0813b199439c833108ea12ea049c30d10fe055c33284070e7201ba048c87d06021e1a037c61b00de21da044c0e70fb1016e0448852805f214c017805b0113023443d843b0886111c4318847092a1f6202dc02f011a21ec41a826d0fb202c4081402f9016023443d82670fb209943f98261106a001401780bf034609e40ae8a34808f0234551404585660aec16c811a805b192c07b89ab0126190c2e381dc80070c8414d861910fa000c17a820110fe2d6c002c02d10c5000e046887b022e1c4448c896d029a186443e8261057e08dc38c867d0e2e1bdc34886e902260a6c0e7832b065228ac3f9820b0c3e050c0018873097e104c2bb8a650a3614cc43a8847000a032c14e400581da042404480d90d3e1a6c02d800506f5000e09380ed057e1d340a7804502760a74084808901b21a7434f86990006011c03a835d09a9011604e874d0d6a1acc34a804500ea13541ae83610006211c04f80910fb1044e0898878822f02344ca887a805b0234016887a8227186443e861d10fe19240db408f811e1e1a058c08d10f6096c13580b10fe503e622387d881eb023443d860704b60984136880b0fb202c401e40f3845e17b203fc07f0c8503a649d85d6811f188c5968a050caa16bc04740e7811a21ec06dc44710a5035601781a281a303442ac40a3901e028c3ef40bb825602ec06a40d38b7623044eb82070345019603280f902890196032808c80f305f403c40d1877e002a066c0ef0083101402086d88187288c50e882e817b222c44e878d114502d622087d88153099405440ab84fe14b412a40a982a6240a048c27f0e29004611180bf01d209d45108435137e090417f815f0021023e4d58b2c811b03e40464029899a00a2008c223048609040e881b5002e0e9c07a8011002602a2046c035019a2cb40698a1c80c7018c3518178810f158441b40818c3621a203fc31b011d01f6266855a80f7202c4ae882080f307142f5402782de03942324005804e00140bd4075800a036a039c00508d1006600280270031000e013800280db009c00288b080c7009c002868e80bb0014013868a80b7009c002868480b3009c0028062808f001433a4045800a1a1a020c005008900fe0028672807b218c016c43b10a5009e3bc80270f2207243bc803d005a1da201ec027088e1e42018c3890a4e0564459402781f21e5c3c08065004d00be13f8118805b2aac3c040298d1a071417740278c3a1dc200bc07303390016002879f002e1efc1408027002e1efc07c865d005e1f1a013c0170c1e1efa00bc5e5002e2aac3da4017802e1e6a002c0290f7e009c08e8005005a00be30a87c2800b047402c805b007e017401e8041000a1d5401487bf0f7a167447d8a80805b00b43d081750f6900b60c78233005a1c5c33d81bf09261ed2016ca590053001401487b4802f111c3d64005800a005c06687be802f03cc3d881ab0f52052c3da4005810200b400282890f7e07543df84c50f5a024421d87b1071202f44914005810213143d3802f0f7e09ac00287b900621ef42b78a41029a005a018c07d00fe005c303814d0e2e13ac383858c800b00bc3df87a7000a1f0c03e807f0f821c5c3838031154a1ef2018c07d0f4e00bc3df826b00f2020409087c0805f02044a1802d11d21ef43d38081000a1f0c091843f067a0af416082f50f4a011c53f83a70e3900b600287c300fa017402d8059008200f403f803f005e1ef401686130ace177c00287c30f4200bc3de803f0082016402d805d007a00b43098567006100b60168081098a13ac06487b4805f00b40178a3f0f7100be01787a1000a1f0c040815502e601b403d87a7058e01d203dc08102aa05cc036808d0f4a19ec38b8301054a28a43df806504fa19a448689e9023501d633d86c904ba10fa017c02f005a1e8402e805b00b2010401e803f147e184c0ec808102aa2934040815502e601b433d871714521efc03287b4805f16b43d08081098a017402d8059008200f401f802f0c26021c03a807b01ce01b203dc2bd00fa01ec33d808d0d921e943a3868d05ea0b343d3825d064d021e04080050f8628e405a8351012e18643d240758b5a131404687a50572155c3a180df0f6901b60a9807d00f20652016c7a1098a063c02e805b00b2010401e803f0ece00b4309816d02e204f40f1807500da1ef203ac0050f860204262807d00fe159c28685970bb600c65628704805f15bc061402d8f42063c3b3802d029a00143e18081098a00bc3df8a330a1a16ec0f0402d829a139c061802f0f7e13140c787b5003a156c0168c02805f099400bc60711ee07c2002c0050f7213140408577005e00c400b874f125d005e20980170aee13a41e480751805005e00b84e0805f063c04080050f7213142bb84e9082604d43b389ef0aae156c08e85bf07a6187400587a508da121c08981170395001604080ab0f7e250c05587bf000a1e9c04387bd00fa01ec068802f0f4a048c19682f90239048e04084c500fa01e436386c90d5a1c1c09140d1810202ac3df80050f4e) (ReplayFast.packedGroup 6 0xe2044ca8b0089020e16d801080ff117c001407d88c6000a03dc0bf04fe095203bc4c1098601aa032c06502ed01c603287f880cf0194254405b80ca1f5a029c0651519012e03287fa808f01943ae404580ca20f201ec065113100e6032889e806b0194425403180ca21b2014c06510b9009e0328812804701943f1401d80ca151200ac0651121003e0328886801300240ff801d17010026001801d0732003c00a809701ca071426680090aba00f43a34009804e00741cc800f01c6002400a809701ca1854014803101be00d42a481a48013003c004801d0732038c00a80e5012e037c01480350a92008c22f4035899a1a0c1258057001615f45094029803a00a4018c065143500a620a8457003a05aa013c01d001e009c0044015803a00e430a800f0012005401a402380ca007450d80830c2a00c2007c00f003a0e6404b80230572031c0de816f066a014a011c01d0046009e30a803880470074023802307320114168895705a60eec0148026808f008c00e839905962d3c1dd88e1004d0116011801d0732025c083804502de011c04d81010216160c150831301a1011e032801d0732008c02288a50a5a01ac3f2844110dd0116470889b007b0efc2f84023803a0e6404b8023077e153c2a8854905762eec03b4023803a0e64011846708c605bc0e2807d08a2031a011c01d0732025c01180af004f0cd40134023837a2b3415c820503ca156c2fe809d08cd003e00e83990782106c07d8465066a1b341ff84cb037a31640f282b715d608140074009803a0e6406f8455007a0394265802300121d6c1234009803a0e6401e80e5099611540718009001e081464783e308a20d1a004c065003a0e6401e80e50046229407181cd1142165c44484cb08aa037c2de83fd11260024025835b07be015c62c81df03c6157c26a86e70dda1ba437887170e0613dc30385d902e6096c0c881a90ff900f60328455003a0e6407180df115208bc0e284cd11c201f42cb81cd0abe0f8c22880c91142015c26d888903c6067c46e8173124206341f988930012249c37986f50dd21c1426a85d706b60e740e0402381c6037c20d83c10996008c1818c8f00ae0ed40054035803a0e6407283c1006301944528c81179900be0c2815c805b0074001401f95a6000a00bc0e50005004e26680f2802300d4453400d82a61e24054823501e201d2002c1c50365000e0028017049e005c0068835008e00444058003104200142e9803d04520c54016887d002601bc0444017802e007c43a4017802e023443d8853000a00f438980bf01f1007e046887b007a00140068835008e004440580031042214c13086070e2e1bdc00b887f0b3a03e41148a35017e068c35b84350be20de427d8258802f023443d818710a500460178005007a0884008887d0c2e21dc009822101a62cb2009c08d10f6003441a87f304d6181c30b88770c32208438b86f7000a00f443a861510fe2d942cb820f0c9e05cc27b4011811a21ec0068835005e1fcc13580470c0e1c5c37b8707000a00f400f887f01860b54008801310e6005c43a859d130a157c49784770e9e059c02d81ea802f007c00280c305aa21fc00b80e0802700bc3f9801f01860b5443f808d10f6003441a826b008e181c38b8707000a174c0098875002e21dc0cd85aa802f08842628067034606240e281af0339004e01787f3003e030c16a887f0442023443d800d106a09ac02386070e2e1bdc38380050b3a24a44c283790abe158403d892f10ee06740da81b3002e11dc009813e803f023443d800d106a00bc3f9826b008e181c38b8707007a03dc00f804510ee21cc43a8561140100be002803d005e0594110827300de26e40d08430805f00bc023887300e200c42b0887701ee030a018c03110ea21cc002808d10f6003441a803d00de1f64136807f029a25fa03fc27304422fb44dc817313fe06042f7812c80e300bc046887b001a20d4429822305aa03d438886e900e2090414580f880f7011c2af8561125e21dc0de874e80e305340b084d70e9e25c2017c03110ea023443d803d10fa00bc30c8615104221fc1398b65148a165c1a5405b800a011c01e85fd097e016c2174031800a023443d8853007a00c40c3404790f2023c023406f81aa28d2023c87d10f20034023883480b70de408a404792162084001805a808b192c492807e807b023443d803d008a122c5964045808a011c02dc4cf1015011e022800d106a000c4858820808b122c43f8a1d10f20034245887f02ba011c114805b04b201140e180e080b70a6c41a808d10f605cc0c581fb10ea01ec2ce89950d5e1c5a023c0470636011c43f83111439011e0ae8004801b01bc023805b10fe02c4006866516550036049805b00de011c1ff809100e2173c061800d16590246048805b008e01bc0ae81f90686030c1678b2c8123016c02384a501862a64596405b808e023443d848b10c602d4037804703ba07e431e8659028d011e02380a710fd011e59580470cca18a433280470e9e0b843154047811a21ec02d880b0c2a21f4332809f008e099413387f30fb204cc04884b4813f185443e80cb0262027a065c55f0c2a21f4332809310f201bc2cb87170e0e03a423b809e8163081404ec12507fe002a049c093011a21ec0588847082219b404e89f501b61f6204ec08d10f602c4423866d00de))) (q (ReplayFast.packedGroup 6 0x157c009855b0996026a005c04700621bd400a8045004e150c01c892702e613d41bc86eb06a61ae4014839b0dbe00cc104820d0096016c13f80370126069c1ad8c1e800b01f40154003804e00a40078039008a011c015801d00fa005400c825b04be014c011804b006e02ec00183e708f6150c1bf806700161be417486890165000e00e802b04b600dc05d800500a601f405c80210736006c37984f5124e0de40b98063012604dc17680a701c2000c00f80c9002e1aa42658c9e8037008437489190035001605c81e9078e002c23c84090162037c07d80e10d52001200dc35304b6016402e801b0d4a1b5402182c5014a101411d814d029e01e40bc80a7124e1bd438285dd04120c940d38635030211e407d800a803301f400a8021008e188c00c847b0b46150c1bf86f30df21bd437486db12321a24382843d06a610a401a86df007e01cc34b802501fe028411b84230646134c2ec4019808e01f400a839b00321b14379870309ea249c114803b05f6082c0f780ef058600ca01dc02100ba109c31a82f513c200ec37786bd0dbe01d44c285d9009e018a01dc05d0daa02e41cd83530036010c07584050d52015c2ee840d01520f94106835b00c604e426c401980421ba448c83530dbe006c10583c700661c1437a8018806b0d942b484d48067036c020401b80da017401f807506ca135200cc42709e9003600080390056167403e80148003022401a8ca7005e00d401984e5005600741cd803b0e221c5c38787190dd2246438386f70e4e10ec3a4880900de1b7c03e886709ea23f40008061038e0fac1f480750c6a28b42ee869306461b92000c8fd0dee13d433e800d00be0bf431a810f02220434045832d0032083403a86930d9e05e40008380801b23f400683c7003611fc3708074806b00cc272802b003a0e6c3a2885510a200bc403806f0c0e1c4438b870f0e321ba438386f70e4e19f41a9802100fa215c47e8543001a0bec10585dd01b60332006c6070e222464374805d001a018c4f28107163d00ce272802b0b3a00d4019403b8876181c1308808806b167403e8cae806701f442b402f80560b5405c80e5005e03742a58102805f0b5411180b901ca03742bf80d500aa1784074402b828600741cd8035084a00ac008889d10c2228c445856100ca205c04187890c0e02f43ff871706ca020438386f702c622542eb84f5038e01fa015c01d006a0194019803b018600ac1d1806f0c0e1c5c37b80d70c36223449483790452111c3ef88ab017e068c35b85f1005d00ee00e803500ca00cc14d839b007603b4038818f053e10945c6861b1072220c446880f00de26544bf88fd0e221c5c0a786e90e0e1bdc00d84d51252071c1af838102f21a84369403b853601c414f80391022223c03788fd02e608a403d808c80670a6c1c4808100e2030c043802b07462a1c50f87110e2e1ba448c87070cf6035c30d88830fee08340a98193033205cc019803b0b2e28b420183ad06b6136201dc5110a2600ec051823880e301c40478045007a003c04e804a811f186c441880f0f121fda040c389011e149c05b806b02b501fe06084050da21b5a032c0e5006a270c03281e3063e0122032c2d504462c3c12082750211013e1918b1e806b03c42b1808108762e6200ec03500ca004400e861d009e02b203ec4c50172024403e80cb019204a403f800b05b203540e185e10aba02ac04b4099813e0124055814880fb16fc2de807d0196002a020c0410bb9024605c84c500fa04a402a407d8b7e16f400580d300fa02a42a48b4c80cb276c062809f146a019203fc6a901ed015605c8055015202ac5a5805701e60354063405591c20382028c4bf0aee014405c80f5016a02a45a5404f818a02e404f804901b202a406a8b4b01b900760a1801d01e1012606280b9013e01fa00ec849006a013c06280b9013e007406c82a301aa2d4200ec0990172027c073862f00fe03645a582d9054e0aa460180d3015e0344024800b01e6130c048801d019d013e02a861b0106013a02ac223006a031405c809f01ca01fc06c83d701f2163c02a8a35074d039e46c862701aa039a07cc10501c900d64ed8034809f013c05e4035806a03e401841098a560e9c25640f3814e03ca083c2c500e9041606a88d880df0984037410381aa06d2074c9e701d10406314862d03ca01fc06c88d503ad03ee058807e81f310e401440b5991e256400580a7019601fa028c0b100a2256405a40f78aaa02a402b40b5816a029c05880c900fd030e061803c81eb02e431740e181720382017c43304b210d401781a281e7005c06c40c3805a186c00840b5816a030c02b40f1802203b630d803c81d3032400540e7856a180406c40e5817224ba071c35114f10386053807e810f20ec0438838805700ac42d40db8bb20f342ee406f9006287c13387d101b620cc062806e81bf04bc06184b281b710940444093806e0eb4559840d081202145a5809280ab01540d6405180a20c0a001c46500050366230800281ab037c00140d381c6000a068c3b90005032e24380028193120c00140c58902000a061c46f000502e62368002816b11ac00140b1877e000a057c3b7000502ae1e0800281530eec00140a782de000a04fc415000502762cd81ec813703140554079845e01e2049c2290339024626180b8811f13240bf408d8e1a) (q (ReplayFast.packedGroup 3 0x433280b90092031400284b107a2038a001c007000300b4000800d000602b4005861f0079002e00580010cc202e404f80c50201003633080b900d1002e4ed800101721044330862d0c521cfc07e84ba8007242c000c00b0006000404c814280170004001809f018a1c2403b84308007000c00881690002014407880038ac605a400080510b6d000601580030001001604f80c5085d000e04f80c5009210c40558a7300d5000608f8169005600740008039001e00c4006802f00061cac39686eb0dea1c1c002801509ea249c1bc81730016009c007804504b6097c0298023009600dc049808506b60bb426c84d5029a) (ReplayFast.packedGroup 1 0x24000800301850006016800500022184223843b0fce21c40268007028500160008007000a0004332805b04f602545fb8c24800b))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  intro h44 h45 h52 h58 h59 h61 h64 h91 h106 h112 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4049,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1153 71),Z2005,(R u121 Z2944 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4147,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u91 Z1410 91),(R u112 Z2409 112),Z3373⟩,⟨(R u70 Z676 70),(R u91 Z1561 91),Z2626,Z3826⟩,⟨(R u91 Z929 91),Z1768,Z2790,(R Z3961 u45 45)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4081 u45 45),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 (R u91 Z1246 91) 121),(R u44 Z2132 44),(R u61 (R Z3129 u45 45) 61)⟩,⟨⟨Z431,Z4163,Z431,Z431⟩,Z1456,Z2434,Z3498⟩,⟨(R u71 Z729 71),Z1587,Z2680,Z3874⟩,⟨Z991,Z1828,Z2813,Z3983⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4101,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1317 u122 122),(R u44 Z2233 44),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u91 Z512 91),Z1485,(R u121 Z2522 121),Z3610⟩,⟨(R u65 Z826 65),Z1636,Z2696,Z3914⟩,⟨Z1043,Z1895,Z2846,Z4010⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4122 u106 106),(R u7 Z297 7),(R u7 Z297 7)⟩,Z1388,(R Z2325 u125 125),(R u112 Z3304 112)⟩,⟨Z619,Z1522,Z2579,Z3750⟩,⟨Z882,Z1705,Z2754,Z3936⟩,⟨(R u70 Z1100 70),(R u70 Z1950 70),Z2886,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4053,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1163,(R u112 Z2042 112),Z3096⟩,⟨⟨(R u1 Z373 1),Z4151,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1414,(R u112 Z2413 112),Z3380⟩,⟨(R u7 Z688 7),(R u91 Z1565 91),Z2639,Z3830⟩,⟨(R u91 Z939 91),Z1780,Z2797,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4086,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 (R u91 Z1255 91) 121),(R (R Z2196 u41 41) u59 59),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z450,Z4167,Z450,Z450⟩,Z1462,(R u112 Z2470 112),Z3508⟩,⟨(R u112 Z769 112),(R Z1609 u64 64),Z2684,Z3881⟩,⟨Z999,Z1841,Z2823,Z3991⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4108,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1321 u122 122),(R u44 Z2243 44),Z3292⟩,⟨Z522,Z1508,(R u121 Z2529 121),Z3617⟩,⟨(R u65 Z834 65),(R u1 Z1644 1),Z2729,Z3919⟩,⟨(R Z1053 u69 69),(R u6 Z1918 6),Z2853,Z4014⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4127,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1392,(R (R Z2353 u45 45) u48 48),Z3308⟩,⟨(R Z628 u69 69),Z1528,(R Z2588 u122 122),Z3776⟩,⟨Z892,Z1722,Z2765,Z3943⟩,⟨Z1110,(R u7 Z1965 7),Z2892,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1198,(R u112 Z2054 112),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z403 65),Z4155,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1418,(R u112 Z2418 112),Z3386⟩,⟨(R u7 Z704 7),(R u91 Z1571 91),(R Z2645 u123 123),Z3859⟩,⟨Z956,Z1794,Z2803,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4091 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1261 121),(R (R Z2219 u108 108) u123 123),(R Z3210 u122 122)⟩,⟨(R Z472 u106 106),Z1471,(R u112 (R Z2482 u108 108) 112),Z3517⟩,⟨(R u112 Z781 112),Z1616,Z2688,Z3898⟩,⟨Z1004,(R Z1850 u108 108),Z2835,Z3995⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4113 u106 106),(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R u91 Z1370 91) u123 123),Z2307,(R u112 Z3296 112)⟩,⟨(R Z575 u108 108),Z1512,Z2541,Z3645⟩,⟨Z856,(R u65 Z1679 65),Z2742,Z3925⟩,⟨(R u6 Z1073 6),(R u70 Z1935 70),Z2857,Z4019⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4131,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u91 Z1402 91),Z2363,Z3317⟩,⟨(R u6 Z650 6),Z1532,(R Z2593 u122 122),Z3784⟩,⟨Z897,Z1742,Z2781,Z3951⟩,⟨(R u7 Z1129 7),(R u71 Z1993 71),Z2902,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4077,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1210,(R u121 Z2106 121),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u65 Z412 65),Z4159,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1427,Z2422,Z3441⟩,⟨(R u71 Z721 71),Z1576,Z2676,Z3864⟩,⟨(R Z977 u52 52),Z1798,Z2807,Z3978⟩⟩,⟨⟨⟨Z188,Z4097,Z188,Z188⟩,(R (R Z1293 u25 25) u58 58),(R u44 Z2225 44),Z3246⟩,⟨Z504,(R Z1479 u125 125),(R u112 (R Z2486 u108 108) 112),Z3566⟩,⟨(R u1 Z795 1),Z1625,Z2692,Z3906⟩,⟨Z1035,Z1883,Z2841,Z4001⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4118 u106 106),(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R u91 Z1374 91) u123 123),Z2315,(R u112 Z3300 112)⟩,⟨(R (R Z602 u5 5) u45 45),Z1517,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3696⟩,⟨Z875,Z1687,(R Z2750 u125 125),Z3930⟩,⟨(R u70 Z1091 70),(R u70 Z1944 70),(R (R Z2881 u52 52) u64 64),(R Z4023 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4136 u45 45),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u91 Z1406 91),Z2382,Z3333⟩,⟨(R u70 Z668 70),Z1538,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3791⟩,⟨(R Z919 u27 27),Z1746,Z2785,(R Z3957 u106 106)⟩,⟨(R u71 Z1146 71),(R u71 Z2000 71),Z2909,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4050,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1155 71),Z2011,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4148,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u91 Z1411 91),(R u112 Z2410 112),Z3375⟩,⟨(R u70 Z677 70),Z1562,Z2627,Z3827⟩,⟨(R u91 Z933 91),Z1774,Z2793,(R Z3962 u45 45)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4083,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u121 Z1249 121),(R (R Z2142 u41 41) u58 58),Z3158⟩,⟨⟨Z437,Z4164,Z437,Z437⟩,Z1457,(R u112 Z2464 112),Z3501⟩,⟨(R u71 Z730 71),Z1589,Z2681,Z3875⟩,⟨Z992,Z1831,Z2814,Z3984⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4102 u106 106),(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1318 u122 122),(R u44 Z2237 44),(R (R Z3260 u123 123) u125 125)⟩,⟨Z513,Z1492,(R u121 Z2523 121),Z3613⟩,⟨(R u65 Z828 65),Z1637,Z2697,Z3916⟩,⟨Z1045,(R Z1900 u69 69),Z2847,Z4011⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4123 u45 45),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1389,(R Z2326 u125 125),Z3305⟩,⟨Z622,Z1523,Z2580,Z3756⟩,⟨Z884,Z1707,Z2755,Z3937⟩,⟨(R u70 Z1102 70),(R u70 Z1951 70),Z2888,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4054 u45 45),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1172,(R u112 Z2045 112),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4152,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1415,(R u112 Z2414 112),Z3382⟩,⟨(R u7 Z694 7),(R u91 Z1566 91),(R Z2641 u123 123),Z3832⟩,⟨(R u91 Z942 91),Z1783,Z2800,Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4087,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 (R u91 Z1257 91) 121),Z2209,(R (R Z3206 u122 122) u125 125)⟩,⟨Z459,Z1465,(R u112 Z2471 112),Z3509⟩,⟨(R u112 Z772 112),(R Z1610 u64 64),Z2685,Z3883⟩,⟨Z1000,(R Z1846 u108 108),Z2824,Z3992⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4110,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u91 Z1349 91),Z2303,(R u112 Z3293 112)⟩,⟨(R u44 Z545 44),Z1509,(R u121 Z2531 121),Z3619⟩,⟨Z840,(R u65 Z1670 65),Z2730,Z3920⟩,⟨(R Z1056 u69 69),(R u6 Z1920 6),Z2854,Z4015⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4128,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1393,(R u112 Z2357 112),(R u112 Z3309 112)⟩,⟨Z633,Z1529,(R Z2589 u122 122),Z3778⟩,⟨Z894,Z1725,Z2766,Z3944⟩,⟨(R u7 Z1116 7),(R u7 Z1976 7),Z2896,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1200,Z2060,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u65 Z405 65),Z4156,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1419,Z2419,Z3388⟩,⟨(R u71 Z714 71),(R u91 Z1572 91),(R Z2646 u123 123),Z3860⟩,⟨(R Z973 u52 52),Z1795,Z2804,Z3974⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,Z1269,(R (R Z2220 u108 108) u123 123),Z3211⟩,⟨Z474,(R Z1476 u125 125),(R u112 (R Z2483 u108 108) 112),Z3521⟩,⟨(R u112 Z784 112),Z1619,Z2689,Z3901⟩,⟨(R Z1027 u5 5),(R Z1851 u108 108),Z2836,Z3996⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4114 u45 45) u106 106),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u91 Z1371 91) u123 123),Z2309,Z3297⟩,⟨(R Z577 u108 108),Z1513,Z2560,Z3651⟩,⟨Z860,(R u65 Z1681 65),Z2745,Z3926⟩,⟨(R u6 Z1077 6),(R u70 Z1938 70),Z2859,Z4020⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4133 u45 45),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u91 Z1403 91),Z2365,Z3320⟩,⟨(R u70 Z661 70),Z1533,Z2594,Z3786⟩,⟨Z898,(R Z1743 u106 106),Z2782,Z3952⟩,⟨(R u7 Z1130 7),(R u71 Z1994 71),Z2903,(R Z4039 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4078,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1213,(R u121 Z2107 121),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z417,Z4160,Z417,Z417⟩,Z1428,Z2424,Z3443⟩,⟨(R u71 Z723 71),(R u91 Z1578 91),Z2677,Z3866⟩,⟨Z981,Z1799,Z2808,Z3979⟩⟩,⟨⟨⟨Z190,Z4098,Z190,Z190⟩,(R (R Z1294 u25 25) u58 58),(R u44 Z2226 44),Z3247⟩,⟨(R u91 Z506 91),(R Z1480 u125 125),(R u112 (R Z2487 u108 108) 112),Z3568⟩,⟨(R u1 Z798 1),Z1629,Z2693,Z3908⟩,⟨Z1037,Z1886,Z2843,Z4003⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4119 u106 106),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1375,Z2317,Z3301⟩,⟨Z610,Z1518,Z2568,Z3708⟩,⟨Z876,Z1693,(R Z2751 u125 125),Z3932⟩,⟨(R u70 Z1093 70),(R u70 Z1946 70),(R Z2882 u52 52),Z4025⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4137 u45 45),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u91 Z1407 91),Z2399,Z3335⟩,⟨(R u70 Z670 70),Z1543,(R (R Z2619 u52 52) u59 59),Z3810⟩,⟨Z925,Z1752,Z2786,(R Z3958 u106 106)⟩,⟨(R u71 Z1148 71),(R u71 Z2002 71),Z2910,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4051,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1156 71),(R Z2033 u48 48),Z3052⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4149,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1412,(R u112 Z2411 112),Z3376⟩,⟨(R u70 Z679 70),Z1563,Z2630,Z3828⟩,⟨(R u91 Z935 91),Z1775,Z2794,Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4084,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1251 121),Z2170,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z440,Z4165,Z440,Z440⟩,Z1459,(R u112 Z2465 112),Z3505⟩,⟨(R u71 Z732 71),Z1592,Z2682,Z3876⟩,⟨Z993,Z1835,Z2817,Z3987⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4103,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1319 u122 122),(R u44 Z2238 44),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u91 Z516 91),Z1493,(R u121 Z2525 121),Z3615⟩,⟨(R u65 Z830 65),Z1638,Z2698,(R Z3917 u106 106)⟩,⟨Z1048,(R Z1901 u69 69),Z2849,Z4012⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4125,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1390,(R Z2327 u125 125),(R u112 Z3306 112)⟩,⟨Z625,Z1525,Z2583,Z3763⟩,⟨Z886,Z1710,Z2758,Z3938⟩,⟨(R u70 Z1103 70),Z1952,Z2890,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1181,(R u112 Z2048 112),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z396 65),Z4153,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1416,(R u112 Z2415 112),Z3384⟩,⟨(R u7 Z695 7),(R u91 Z1567 91),(R Z2642 u123 123),Z3854⟩,⟨Z947,Z1786,Z2801,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4088,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 (R u91 Z1258 91) 121),Z2214,(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z469 u106 106),Z1466,(R u112 Z2475 112),Z3510⟩,⟨(R u112 Z775 112),(R Z1612 u64 64),Z2686,Z3884⟩,⟨Z1001,(R Z1847 u108 108),Z2833,(R Z3993 u106 106)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4111,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u91 Z1353 91),Z2304,Z3294⟩,⟨Z554,Z1510,(R u121 Z2532 121),Z3620⟩,⟨Z845,(R u65 Z1673 65),Z2736,(R Z3921 u45 45)⟩,⟨(R u6 Z1063 6),(R u6 Z1921 6),Z2855,Z4016⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4129,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1394,(R u112 Z2358 112),(R u112 Z3310 112)⟩,⟨(R u6 Z644 6),Z1530,(R Z2591 u122 122),Z3780⟩,⟨Z895,Z1731,Z2777,Z3946⟩,⟨(R u7 Z1120 7),(R u71 Z1988 71),Z2897,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4061,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1204,(R u121 Z2102 121),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u65 Z409 65),Z4157,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1420,Z2420,Z3410⟩,⟨(R u71 Z717 71),(R u91 Z1573 91),Z2674,Z3861⟩,⟨(R Z974 u52 52),Z1796,Z2805,Z3976⟩⟩,⟨⟨⟨Z161,(R Z4093 u45 45),Z161,Z161⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2221 u108 108) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z495 u27 27),(R Z1477 u125 125),(R u112 (R Z2484 u108 108) 112),Z3524⟩,⟨Z786,Z1620,Z2690,Z3902⟩,⟨Z1032,Z1879,Z2839,(R Z3997 u45 45)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4116 u106 106),(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u91 Z1372 91) u123 123),Z2311,(R u112 Z3298 112)⟩,⟨(R Z578 u108 108),Z1514,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3689⟩,⟨Z863,(R u65 Z1682 65),(R Z2747 u125 125),Z3927⟩,⟨(R u70 Z1086 70),(R u70 Z1940 70),Z2863,(R Z4021 u106 106)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4134 u45 45),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u91 Z1404 91),(R u112 Z2369 112),Z3321⟩,⟨(R u70 Z664 70),Z1534,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3787⟩,⟨Z902,(R Z1744 u106 106),Z2783,Z3954⟩,⟨(R u71 Z1139 71),(R u71 Z1997 71),Z2906,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4079 u106 106),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1214,(R u121 Z2109 121),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z421,Z4161,Z421,Z421⟩,(R Z1449 u25 25),Z2425,Z3445⟩,⟨(R u71 Z726 71),(R u91 Z1579 91),Z2678,Z3868⟩,⟨Z986,(R u44 Z1810 44),Z2811,Z3980⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4099,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1296,(R u44 Z2227 44),Z3257⟩,⟨Z507,Z1481,(R u121 Z2516 121),Z3570⟩,⟨(R u65 Z821 65),Z1633,Z2694,Z3911⟩,⟨Z1039,Z1890,Z2844,Z4007⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4120 u106 106),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1386,Z2320,(R u112 Z3302 112)⟩,⟨Z613,Z1519,Z2570,Z3722⟩,⟨Z878,Z1699,(R Z2752 u125 125),Z3933⟩,⟨(R u70 Z1097 70),(R u70 Z1947 70),(R (R Z2884 u52 52) u64 64),Z4026⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4138 u45 45),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u91 Z1408 91),Z2401,Z3339⟩,⟨(R u70 Z673 70),Z1544,Z2623,Z3816⟩,⟨(R u91 Z926 91),Z1754,Z2787,Z3959⟩,⟨(R u71 Z1150 71),(R u71 Z2003 71),(R u121 Z2942 121),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1158,(R u112 Z2039 112),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4150,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1413,(R u112 Z2412 112),Z3378⟩,⟨Z682,Z1564,Z2632,Z3829⟩,⟨Z937,Z1777,Z2796,Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4085,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1252 121),(R u44 Z2175 44),Z3199⟩,⟨⟨Z448,Z4166,Z448,Z448⟩,Z1460,(R u112 Z2469 112),Z3506⟩,⟨Z739,Z1608,Z2683,Z3880⟩,⟨Z998,Z1837,Z2819,Z3989⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4104 u45 45),(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1320 u122 122),(R u44 Z2239 44),Z3291⟩,⟨(R u91 Z519 91),Z1494,(R u121 Z2528 121),Z3616⟩,⟨(R u65 Z832 65),Z1639,Z2700,(R Z3918 u106 106)⟩,⟨(R Z1051 u69 69),Z1905,Z2850,Z4013⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4126,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1391,(R Z2328 u125 125),(R u112 Z3307 112)⟩,⟨(R Z627 u69 69),Z1526,Z2586,Z3775⟩,⟨Z889,Z1720,Z2764,Z3942⟩,⟨Z1105,Z1958,Z2891,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4058,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1194,(R u112 Z2051 112),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z399 65),Z4154,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1417,(R u112 Z2416 112),Z3385⟩,⟨(R u7 Z701 7),Z1570,(R Z2644 u123 123),Z3858⟩,⟨Z951,Z1789,Z2802,Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4089,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1260 121),(R (R Z2217 u108 108) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z471 u106 106),Z1468,(R u112 Z2477 112),Z3512⟩,⟨(R u112 Z778 112),(R Z1613 u64 64),Z2687,Z3897⟩,⟨Z1003,(R Z1849 u108 108),Z2834,(R Z3994 u106 106)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4112,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u91 Z1365 91),Z2306,Z3295⟩,⟨Z556,Z1511,Z2537,Z3642⟩,⟨Z854,(R u65 Z1676 65),Z2738,(R Z3922 u45 45)⟩,⟨(R u6 Z1069 6),(R u6 Z1924 6),Z2856,Z4018⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4130,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1395,(R u112 Z2359 112),Z3312⟩,⟨(R u6 Z647 6),Z1531,(R Z2592 u122 122),Z3783⟩,⟨Z896,(R Z1741 u106 106),Z2780,Z3948⟩,⟨(R u7 Z1127 7),(R u71 Z1991 71),Z2901,(R Z4037 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4062,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1207,(R u121 Z2104 121),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u65 Z411 65),Z4158,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1421,Z2421,Z3424⟩,⟨(R u71 Z720 71),Z1575,Z2675,Z3862⟩,⟨(R Z976 u52 52),Z1797,Z2806,Z3977⟩⟩,⟨⟨⟨Z187,Z4095,Z187,Z187⟩,(R (R Z1292 u25 25) u58 58),(R Z2222 u123 123),Z3245⟩,⟨(R u91 Z503 91),(R Z1478 u125 125),(R u112 Z2485 112),Z3564⟩,⟨Z792,Z1623,Z2691,Z3904⟩,⟨Z1034,Z1880,Z2840,(R Z3998 u45 45)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4117 u106 106),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R u91 Z1373 91) u123 123),Z2313,Z3299⟩,⟨(R Z579 u108 108),Z1516,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3691⟩,⟨Z873,(R u65 Z1684 65),(R Z2748 u125 125),Z3928⟩,⟨(R u70 Z1089 70),(R u70 Z1941 70),(R (R Z2880 u52 52) u64 64),Z4022⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4135 u45 45),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u91 Z1405 91),(R u112 Z2371 112),Z3331⟩,⟨(R u70 Z667 70),Z1537,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3789⟩,⟨Z905,(R Z1745 u106 106),Z2784,Z3956⟩,⟨(R u71 Z1142 71),(R u71 Z1999 71),Z2907,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4080,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1215,(R u44 Z2128 44),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z424,Z4162,Z424,Z424⟩,Z1455,Z2427,Z3446⟩,⟨(R u71 Z727 71),Z1584,Z2679,Z3872⟩,⟨Z990,Z1826,Z2812,Z3981⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4100,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1306,(R u44 Z2231 44),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u91 Z510 91),Z1482,(R u121 Z2519 121),Z3591⟩,⟨(R u65 Z824 65),Z1635,Z2695,Z3912⟩,⟨Z1041,Z1892,Z2845,Z4009⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4121 u106 106),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1387,(R Z2323 u125 125),Z3303⟩,⟨Z616,Z1520,Z2571,Z3746⟩,⟨Z880,Z1701,Z2753,Z3934⟩,⟨(R u70 Z1099 70),(R u70 Z1949 70),(R (R Z2885 u52 52) u64 64),Z4027⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4139 u45 45),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u91 Z1409 91),(R (R Z2404 u45 45) u48 48),Z3372⟩,⟨(R u70 Z674 70),(R Z1560 u27 27),Z2624,Z3823⟩,⟨Z928,Z1763,Z2788,Z3960⟩,⟨(R u71 Z1152 71),(R u71 Z2004 71),(R u121 Z2943 121),Z4047⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
