import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2463722 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (node (lf 127004935774371) (lf 116559507521576) (lf 127004935774371) (lf 127004935774371)) (lf 118210990497987) (lf 59930162520101)) (node (node (lf 1695919) (lf 3539285) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 138552693194836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027432133) (lf 136905372803301)) (node (node (lf 118208171532435) (lf 3506557) (lf 118208171532435) (lf 118208171532435)) (lf 30239992635415) (lf 120960776315076) (lf 9298226494919463764140)) (node (node (lf 10805829787) (lf 1835143) (lf 10805829787) (lf 10805829787)) (lf 4228341815) (lf 51133398294557) (lf 208915598770268))) (node (node (node (lf 303109) (lf 3522857) (lf 303109) (lf 303109)) (node (lf 89464347790445215167578120) (lf 15033860148) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12101424440460528091144) (lf 1062977070777794724)) (node (node (lf 1812127763) (lf 3228003) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 15302656100) (lf 12819226795) (lf 12819226795)) (lf 7449862223) (lf 61030211084387)) (node (node (lf 972865490711134344) (lf 12080685108) (lf 972865490711134344) (lf 972865490711134344)) (lf 8120623145) (lf 122060287959238) (lf 7449927727)) (node (node (lf 123705863954585) (lf 11275477032) (lf 123705863954585) (lf 123705863954585)) (lf 4228358193) (lf 123709890928797) (lf 16980582641))) (node (node (node (lf 110512261243017) (lf 3440955) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831861283) (lf 131953610063926) (lf 58827831861283) (lf 58827831861283)) (lf 7969930299079227113608) (lf 1908841)) (node (node (lf 46732801155093) (lf 3457387) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961228892078224) (lf 136355146301546) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 114912858317001) (lf 68727060930667)) (node (node (lf 120407194820755) (lf 15301910628) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051498) (lf 136904298930389) (lf 13577312605488510992464)) (node (node (lf 11476983971) (lf 1835153) (lf 11476983971) (lf 11476983971)) (lf 55531042021443) (lf 123710025195727) (lf 3293443))) (node (node (node (lf 1679517) (lf 3408201) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 119860189937736) (lf 3020251173) (lf 3020251173)) (lf 1053955576194228418) (lf 57731139051561)) (node (node (lf 1237015) (lf 3473779) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 5839151171) (lf 132507057873125)) (node (node (lf 10805813397) (lf 11274616839) (lf 10805813397) (lf 10805813397)) (lf 8389107741) (lf 51133398278171) (lf 811059)) (node (node (lf 99517413531813) (lf 102264782405656) (lf 99517413531813) (lf 99517413531813)) (lf 125908377247941) (lf 15101304993) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 125355600674856) (lf 100617059360931) (lf 100617059360931)) (lf 127008023060679) (lf 13134568226422340206628)) (node (node (lf 270353) (lf 3473751) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 126458199326806) (lf 3154468903) (lf 3154468903)) (lf 15906611405) (lf 136904835899561)) (node (node (lf 7895918115861830975622) (lf 3408255) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12752183446) (lf 990910679573102740) (lf 7584211051)) (node (node (lf 10671579287) (lf 15436144742) (lf 10671579287) (lf 10671579287)) (lf 516127) (lf 68725718556701) (lf 1711436585126035516))) (node (node (node (lf 1351813) (lf 3309867) (lf 1351813) (lf 1351813)) (node (lf 128104447402121) (lf 131953475846196) (lf 128104447402121) (lf 128104447402121)) (lf 12101532530700077006856) (lf 13208364209916567371814)) (node (node (lf 5570256915) (lf 3457381) (lf 5570256915) (lf 5570256915)) (node (lf 16040583343) (lf 16644833400) (lf 16040583343) (lf 16040583343)) (lf 16040730831) (lf 59930565173291)) (node (node (lf 32437539397651) (lf 12483338298) (lf 32437539397651) (lf 32437539397651)) (lf 991285) (lf 122060220711062) (lf 132507192090799)) (node (node (lf 1008894837687255184) (lf 12215001142) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4765294659) (lf 9298154428528259072156) (lf 138555110064352))) (node (node (node (lf 237585) (lf 3440961) (lf 237585) (lf 237585)) (node (lf 102816082665643) (lf 116560715481146) (lf 102816082665643) (lf 102816082665643)) (lf 8560262142083443753096) (lf 57731273498665)) (node (node (lf 99516071190675) (lf 3309935) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187603) (lf 138555109113976) (lf 3557187603) (lf 3557187603)) (lf 123709085556937) (lf 59930565189709)) (node (node (lf 1286173) (lf 15704563818) (lf 1286173) (lf 1286173)) (lf 11584834533905444192282) (lf 136903762026649) (lf 13577312605488242360368)) (node (node (lf 55528894275619) (lf 15436226662) (lf 55528894275619) (lf 55528894275619)) (lf 55531042086981) (lf 122610245099727) (lf 3449251))) (node (node (node (lf 385041) (lf 3162443) (lf 385041) (lf 385041)) (node (lf 4094009381) (lf 128656283091016) (lf 4094009381) (lf 4094009381)) (lf 6241755211) (lf 66527500509225)) (node (node (lf 47830836371475) (lf 3408249) (lf 47830836371475) (lf 47830836371475)) (lf 33538661720085) (lf 1744981) (lf 130307900350669)) (node (node (lf 14832345237) (lf 12214255623) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 12765570287955625001034) (lf 25233924200)) (node (node (lf 6641602578041397330052) (lf 119856968712216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412670172895966150788) (lf 7181475939) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 136350717116456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023109831) (lf 130307766132933)) (node (node (lf 1319057) (lf 3391835) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 138552827412566) (lf 7449468967) (lf 7449468967)) (lf 5436465223) (lf 132506789159081)) (node (node (lf 1677910037) (lf 3539327) (lf 1677910037) (lf 1677910037)) (lf 450613) (lf 1540282755446358038) (lf 7584211023)) (node (node (lf 14966579351) (lf 16107233392) (lf 14966579351) (lf 14966579351)) (lf 4228309039) (lf 123709890977997) (lf 16980484285))) (node (node (node (lf 319495) (lf 3391797) (lf 319495) (lf 319495)) (node (lf 8560081976655523119240) (lf 109963377180726) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 110514274869385) (lf 131407277777095)) (node (node (lf 10403111059) (lf 3424615) (lf 10403111059) (lf 10403111059)) (node (lf 7583703087) (lf 131956697071716) (lf 7583703087) (lf 7583703087)) (lf 14966972615) (lf 13355938164705535475754)) (node (node (lf 50031738707987) (lf 14228168788) (lf 50031738707987) (lf 50031738707987)) (lf 335897) (lf 119311441764505) (lf 131407411994799)) (node (node (lf 3422855203) (lf 13422960712) (lf 3422855203) (lf 3422855203)) (lf 97322144410151951708749891) (lf 6376087639) (lf 16644964576))) (node (node (node (lf 630829) (lf 3391811) (lf 630829) (lf 630829)) (node (lf 129204361715875) (lf 125356808634426) (lf 129204361715875) (lf 129204361715875)) (lf 58829979607107) (lf 66527500755017)) (node (node (lf 117110136283283) (lf 3441009) (lf 117110136283283) (lf 117110136283283)) (lf 3959840803) (lf 8265082710607389065360) (lf 68727060930661)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 4094124085) (lf 136903761928345) (lf 16175194345)) (node (node (lf 88253503491431971867082756) (lf 16107315312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 117111478853827) (lf 1004422578034032798) (lf 3383707))) (node (node (node (lf 1302673) (lf 3178833) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 117661971955796) (lf 11611234469) (lf 11611234469)) (lf 7315529805) (lf 128108608659657)) (node (node (lf 84023517438318590189256710) (lf 3506553) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12617949332) (lf 1531274456545771540) (lf 132507057823917)) (node (node (lf 2214846491) (lf 13422362631) (lf 2214846491) (lf 2214846491)) (lf 139100905971885) (lf 14967087323) (lf 2072795)) (node (node (lf 56627600613411) (lf 128653061865496) (lf 56627600613411) (lf 56627600613411)) (lf 56629748359235) (lf 6913024067) (lf 3522835)))) (node (node (node (node (lf 1597603) (lf 3326245) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 109963242962996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8486466157489704943750) (lf 129757943210180)) (node (node (lf 1543675923) (lf 3277151) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 128657491050586) (lf 11879702695) (lf 11879702695)) (lf 6375989323) (lf 8855486620552901755048)) (node (node (lf 720660063086346376) (lf 10201636888) (lf 720660063086346376) (lf 720660063086346376)) (lf 450601) (lf 122610110881991) (lf 61030076833839)) (node (node (lf 2214830105) (lf 16912539772) (lf 2214830105) (lf 2214830105)) (lf 105015844192414) (lf 139103053766869) (lf 25636487230))) (node (node (node (lf 1368199) (lf 3522871) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 15033876534) (lf 1400875) (lf 1400875)) (lf 128107132035269) (lf 130857454854310)) (node (node (lf 46730922074131) (lf 3178857) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030833321) (lf 131956831289446) (lf 132503030833321) (lf 132503030833321)) (lf 1712209) (lf 15906726059)) (node (node (lf 120407194837147) (lf 14630821978) (lf 120407194837147) (lf 120407194837147)) (lf 11511308763640348606488) (lf 136903762043081) (lf 1080995317645164718)) (node (node (lf 3422904355) (lf 14362484822) (lf 3422904355) (lf 3422904355)) (lf 111063963566275) (lf 6376054863) (lf 3195139))) (node (node (node (lf 1679505) (lf 3162439) (lf 1679505) (lf 1679505)) (node (lf 1053944578930204834) (lf 136351925076026) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 120410282221763) (lf 62129454227529)) (node (node (lf 117110136348821) (lf 3539313) (lf 117110136348821) (lf 117110136348821)) (lf 4094074931) (lf 6107603027) (lf 68727060930605)) (node (node (lf 10805813403) (lf 1187847) (lf 10805813403) (lf 10805813403)) (lf 68723570860077) (lf 52233044189267) (lf 16175145169)) (node (node (lf 125905424130211) (lf 16912621692) (lf 125905424130211) (lf 125905424130211)) (lf 125908377182403) (lf 15101321377) (lf 3178765))) (node (node (node (lf 1433735) (lf 3391829) (lf 1433735) (lf 1433735)) (node (lf 15906250925) (lf 126458065109076) (lf 15906250925) (lf 15906250925)) (lf 14027432139) (lf 132506789404841)) (node (node (lf 100615985504407) (lf 3391869) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 121510599237829) (lf 139104127590573)) (node (node (lf 4228112407) (lf 14362001415) (lf 4228112407) (lf 4228112407)) (lf 1135011022429913244) (lf 999920078253801626) (lf 1794235)) (node (node (lf 56628540203047) (lf 98967321215016) (lf 56628540203047) (lf 56628540203047)) (lf 56630687883331) (lf 106993846205060452603936802) (lf 3162391))))) (node (node (node (node (node (lf 548883) (lf 3195163) (lf 548883) (lf 548883)) (node (lf 100617059377319) (lf 117659019165736) (lf 100617059377319) (lf 100617059377319)) (lf 127007083520195) (lf 59930430971973)) (node (node (lf 927837191354318982) (lf 3359063) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 119861129461846) (lf 1433647) (lf 1433647)) (lf 15906513101) (lf 132506789388489)) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579116744491030) (lf 120960776315028) (lf 9298240007367613317292)) (node (node (lf 10805829783) (lf 15301640199) (lf 10805829783) (lf 10805829783)) (lf 516155) (lf 68725718605901) (lf 208915598770236))) (node (node (node (lf 565253) (lf 3162411) (lf 565253) (lf 565253)) (node (lf 97318121824421) (lf 125356405981236) (lf 97318121824421) (lf 97318121824421)) (lf 99135754491495030974873608) (lf 1892455)) (node (node (lf 3422740499) (lf 3375461) (lf 3422740499) (lf 3422740499)) (node (lf 16040452267) (lf 15436873830) (lf 16040452267) (lf 16040452267)) (lf 14027448523) (lf 61030211084363)) (node (node (lf 972865490711117960) (lf 12214255621) (lf 972865490711117960) (lf 972865490711117960)) (lf 8120623129) (lf 122060287959190) (lf 110620845065368920025317422)) (node (node (lf 123705863938201) (lf 12080021521) (lf 123705863938201) (lf 123705863938201)) (lf 516145) (lf 139103053717709) (lf 16980582625))) (node (node (node (lf 6198790635083801870468) (lf 3522875) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994520702001000833058) (lf 136351656640566) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560226109437932765320) (lf 62129454243941)) (node (node (lf 46732801187861) (lf 3309933) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 138554169589866) (lf 3691421747) (lf 3691421747)) (lf 123709085573321) (lf 62129722712141)) (node (node (lf 837756402579759250) (lf 15435874309) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051482) (lf 123709622493337) (lf 13577312605488510992432)) (node (node (lf 93469629776035) (lf 15301640209) (lf 93469629776035) (lf 93469629776035)) (lf 46734412161093) (lf 123710025195679) (lf 3326211))) (node (node (node (lf 1679533) (lf 3424585) (lf 1679533) (lf 1679533)) (node (lf 7315234859) (lf 15034024008) (lf 7315234859) (lf 7315234859)) (lf 1053962173398221003) (lf 66528037642313)) (node (node (lf 47830433718291) (lf 3506547) (lf 47830433718291) (lf 47830433718291)) (lf 29140480991253) (lf 5839151123) (lf 132507057873101)) (node (node (lf 12684894365) (lf 11275395112) (lf 12684894365) (lf 12684894365)) (lf 68723570810925) (lf 52232909905995) (lf 679987)) (node (node (lf 125905692598437) (lf 109961363914776) (lf 125905692598437) (lf 125905692598437)) (lf 7822338331541218279556) (lf 15101272273) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 126455112319016) (lf 127005338427555) (lf 127005338427555)) (lf 118211393151171) (lf 13134550210374361710628)) (node (node (lf 401425) (lf 3490135) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 128657222615126) (lf 4228243499) (lf 4228243499)) (lf 8707854109071898132676) (lf 128108474212521)) (node (node (lf 7896026205551489900678) (lf 3441023) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12282282134) (lf 1761367) (lf 7584211047)) (node (node (lf 12819095707) (lf 15704342535) (lf 12819095707) (lf 12819095707)) (lf 4228341815) (lf 12839352759550854397980) (lf 2072813))) (node (node (node (lf 1613957) (lf 3457327) (lf 1613957) (lf 1613957)) (node (lf 128104984289445) (lf 136351522422836) (lf 128104984289445) (lf 128104984289445)) (lf 114912455614661) (lf 13208337187768711561254)) (node (node (lf 82814444134824463330082835) (lf 3506533) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8781505959783715651750) (lf 16913268860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13893198023) (lf 61030076801067)) (node (node (lf 50029725442067) (lf 13422362629) (lf 50029725442067) (lf 50029725442067)) (lf 3557105689) (lf 123709622509781) (lf 132507192058063)) (node (node (lf 1335331) (lf 12482723857) (lf 1335331) (lf 1335331)) (lf 5033730115) (lf 9298167940976408625308) (lf 16913465584))) (node (node (node (lf 368657) (lf 3522881) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 117660227125306) (lf 102815948431523) (lf 102815948431523)) (lf 1663051) (lf 66528037642343)) (node (node (lf 117108257235091) (lf 3342703) (lf 117108257235091) (lf 117108257235091)) (lf 3959873587) (lf 132505178579145) (lf 59930565189677)) (node (node (lf 2214830107) (lf 16107044869) (lf 2214830107) (lf 2214830107)) (lf 12819341499) (lf 136904298930377) (lf 13577312604388730732592)) (node (node (lf 55528357437477) (lf 15704342545) (lf 55528357437477) (lf 55528357437477)) (lf 97926090784102505085681668) (lf 122610245099679) (lf 3482023))) (node (node (node (lf 647185) (lf 3195211) (lf 647185) (lf 647185)) (node (lf 7315234853) (lf 131954818023496) (lf 7315234853) (lf 7315234853)) (lf 7315497035) (lf 108807751456828358694338600)) (node (node (lf 47832446984211) (lf 3424633) (lf 47832446984211) (lf 47832446984211)) (lf 11363464594523139899412) (lf 51132995624981) (lf 130307900350637)) (node (node (lf 14832607389) (lf 12214919222) (lf 14832607389) (lf 14832607389)) (lf 139100906021045) (lf 12765570287955625000986) (lf 16712016089)) (node (node (lf 8412490009117514285188) (lf 15033630744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412670172896167501956) (lf 6778806339) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 138549740404776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7896134315035445444742) (lf 130307766132901)) (node (node (lf 1450129) (lf 3440987) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 15034171482) (lf 7449600047) (lf 7449600047)) (lf 6376005711) (lf 136904835670185)) (node (node (lf 88520954929301) (lf 1187845) (lf 88520954929301) (lf 88520954929301)) (lf 3691421737) (lf 1540278906820018198) (lf 7584210991)) (node (node (lf 14966841503) (lf 16643981319) (lf 14966841503) (lf 14966841503)) (lf 105015911309487) (lf 139103322218715) (lf 16980353213))) (node (node (node (lf 581639) (lf 3424565) (lf 581639) (lf 581639)) (node (lf 1044928033423917192) (lf 116560447045686) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 114912455614601) (lf 128108608413863)) (node (node (lf 84672462880915) (lf 3457383) (lf 84672462880915) (lf 84672462880915)) (node (lf 7583703085) (lf 136354743648356) (lf 7583703085) (lf 7583703085)) (lf 16040714439) (lf 13355929156955920744490)) (node (node (lf 10404224882845128286226) (lf 14362001413) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 991273) (lf 123709622509769) (lf 1080995317913796814)) (node (node (lf 6644080675) (lf 14227767313) (lf 6644080675) (lf 6644080675)) (lf 13356277955) (lf 52232909938719) (lf 138555110064352))) (node (node (node (lf 9887797121271134814212) (lf 3457347) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 126456320278586) (lf 837765199746654370) (lf 837765199746654370)) (lf 12175256455500821782594) (lf 66527500754985)) (node (node (lf 99516339658901) (lf 3457393) (lf 99516339658901) (lf 99516339658901)) (lf 3959840787) (lf 8855378520966094717072) (lf 62129722662989)) (node (node (lf 6241361941) (lf 16912449541) (lf 6241361941) (lf 6241361941)) (lf 8389107771) (lf 8265118743802991411352) (lf 16175194289)) (node (node (lf 88255274378863047984037892) (lf 16643981329) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125907571876035) (lf 15101321437) (lf 3178761))) (node (node (node (lf 1433745) (lf 3211601) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 119860995244116) (lf 12684992683) (lf 12684992683)) (lf 6241755205) (lf 128108608659625)) (node (node (lf 87421443301523) (lf 3187075) (lf 87421443301523) (lf 87421443301523)) (lf 12148048020) (lf 1531270608053633044) (lf 139104396091597)) (node (node (lf 2080595991) (lf 13422878792) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 14832853195) (lf 2072763)) (node (node (lf 56628003282983) (lf 131951596797976) (lf 56628003282983) (lf 56628003282983)) (lf 47834058006599) (lf 6913024035) (lf 3178773)))) (node (node (node (node (lf 873787397950718084) (lf 3211559) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 116560312827956) (lf 1384489) (lf 1384489)) (lf 1646665) (lf 129757943210148)) (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 131956025983066) (lf 12819243183) (lf 12819243183)) (lf 7449731147) (lf 9150634525732254580904)) (node (node (lf 7969714099905612644488) (lf 11274616837) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 450585) (lf 122610110881943) (lf 7449960527)) (node (node (lf 10625473221738958618640) (lf 10200743953) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015844126878) (lf 121510733455517) (lf 25636356158))) (node (node (node (lf 1630343) (lf 3178809) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 125356540198966) (lf 58827831877675) (lf 58827831877675)) (lf 128107668906181) (lf 127558852591782)) (node (node (lf 46731190509587) (lf 3359083) (lf 46731190509587) (lf 46731190509587)) (node (lf 797232803100295312) (lf 136354877866086) (lf 797232803100295312) (lf 797232803100295312)) (lf 62127843418185) (lf 1071986469458493610)) (node (node (lf 102814874558611) (lf 1835013) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 119311441666201) (lf 1076488969238724782)) (node (node (lf 6644129827) (lf 14630469649) (lf 6644129827) (lf 6644129827)) (lf 1613893) (lf 6376054815) (lf 3219847))) (node (node (node (lf 1286277) (lf 3211591) (lf 1286277) (lf 1286277)) (node (lf 1053944579064422562) (lf 138550948364346) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 129206375243971) (lf 62129454227497)) (node (node (lf 6641530511650192507012) (lf 3359091) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187621) (lf 5704933443) (lf 68726792429645)) (node (node (lf 10537361557) (lf 1187975) (lf 10537361557) (lf 10537361557)) (lf 68723570860061) (lf 52233044189259) (lf 16175145137)) (node (node (lf 99517413499043) (lf 92369177608216) (lf 99517413499043) (lf 99517413499043)) (lf 117111747322053) (lf 123709890961617) (lf 3195149))) (node (node (node (lf 1695879) (lf 3424597) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 128657088397396) (lf 12684992677) (lf 12684992677)) (lf 13758980293) (lf 136904835915977)) (node (node (lf 118208171548823) (lf 3416479) (lf 118208171548823) (lf 118208171548823)) (lf 3691405335) (lf 121510599237781) (lf 9298240007368016167116)) (node (node (lf 6375596055) (lf 14630469639) (lf 6375596055) (lf 6375596055)) (lf 1135011022429847708) (lf 1810525) (lf 138554170359994)) (node (node (lf 88858040197222780681601030) (lf 100066832859176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 56630687948871) (lf 1876069) (lf 3211543))))) (node (node (node (node (node (lf 548899) (lf 3244315) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 119858042454056) (lf 127005338443943) (lf 127005338443943)) (lf 118211393167559) (lf 59930162274341)) (node (node (lf 1187857) (lf 3408215) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 15034138710) (lf 3288719399) (lf 3288719399)) (lf 14832738501) (lf 132506789388457)) (node (node (lf 118209782210711) (lf 3359103) (lf 118209782210711) (lf 118209782210711)) (lf 105015642742935) (lf 118761551593620) (lf 1957999)) (node (node (lf 12819112095) (lf 15301927012) (lf 12819112095) (lf 12819112095)) (lf 516151) (lf 68725718605853) (lf 208915598639164))) (node (node (node (lf 1122437) (lf 3195179) (lf 1122437) (lf 1122437)) (node (lf 92919941079177) (lf 126455917625396) (lf 92919941079177) (lf 92919941079177)) (lf 12101532526851584983048) (lf 61029808365607)) (node (node (lf 5570224147) (lf 3391845) (lf 5570224147) (lf 5570224147)) (node (lf 12819226791) (lf 15705309290) (lf 12819226791) (lf 12819226791)) (lf 14027448519) (lf 61030211084331)) (node (node (lf 1269787) (lf 12214902838) (lf 1269787) (lf 1269787)) (lf 434217) (lf 118761685827734) (lf 132507192090855)) (node (node (lf 725166411895472272) (lf 12080783412) (lf 725166411895472272) (lf 725166411895472272)) (lf 1441185969645944864) (lf 139103053717661) (lf 16980517089))) (node (node (node (lf 7379382255801213173892) (lf 3350935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 138550679928886) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560262138234951729288) (lf 66527500755045)) (node (node (lf 83417800140907063963435012) (lf 3342701) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 136355548954736) (lf 3959857203) (lf 3959857203)) (lf 132505178595529) (lf 62129722712109)) (node (node (lf 981871590655615122) (lf 15436128358) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455803985946) (lf 136903762026697) (lf 111225344864161882050265136)) (node (node (lf 1351717) (lf 15302008932) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 123710025162959) (lf 3350935))) (node (node (node (lf 918828892453732484) (lf 3457353) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703013) (lf 125357748158536) (lf 3288703013) (lf 3288703013)) (lf 5436448843) (lf 66528037642281)) (node (node (lf 47830836387863) (lf 3252619) (lf 47830836387863) (lf 47830836387863)) (lf 4094074901) (lf 6107586627) (lf 132507057873069)) (node (node (lf 14832378013) (lf 12080021511) (lf 14832378013) (lf 14832378013)) (lf 68723570810909) (lf 52232909840411) (lf 203416228479026)) (node (node (lf 125906229469349) (lf 116558433779736) (lf 125906229469349) (lf 125906229469349)) (lf 8412634141899923931268) (lf 8302034753247350751392) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 128654135607336) (lf 127005875298467) (lf 127005875298467)) (lf 127007486173379) (lf 13134568224772871192612)) (node (node (lf 663569) (lf 3539287) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 131955757547606) (lf 7449468971) (lf 7449468971)) (lf 1695823) (lf 136905372803273)) (node (node (lf 7896026205551422750854) (lf 3473791) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104465886920854) (lf 52232641470535) (lf 62129856897103)) (node (node (lf 14966579355) (lf 15704580202) (lf 14966579355) (lf 14966579355)) (lf 4228341807) (lf 12839492372788972978204) (lf 2072797))) (node (node (node (lf 73735) (lf 3277107) (lf 73735) (lf 73735)) (node (lf 792726454291169416) (lf 138550545711156) (lf 792726454291169416) (lf 792726454291169416)) (lf 119310502125765) (lf 13208364209916567142438)) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (node (lf 3288719401) (lf 126459138850916) (lf 3288719401) (lf 3288719401)) (lf 14966972619) (lf 58830516477995)) (node (node (lf 50031738724379) (lf 13422862408) (lf 50031738724379) (lf 50031738724379)) (lf 8120606761) (lf 119311441764553) (lf 132507192058031)) (node (node (lf 2617548835) (lf 12483436602) (lf 2617548835) (lf 2617548835)) (lf 5033746499) (lf 1826911) (lf 16913465568))) (node (node (node (lf 630801) (lf 3547567) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 119859250413626) (lf 129204227498147) (lf 129204227498147)) (lf 58829979623499) (lf 62129454243913)) (node (node (lf 99516339626131) (lf 3375473) (lf 99516339626131) (lf 99516339626131)) (lf 3691405347) (lf 132506252353741) (lf 68726792478797)) (node (node (lf 1946378261) (lf 16107217008) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 123709622395033) (lf 16175194349)) (node (node (lf 55528894308389) (lf 15704662122) (lf 55528894308389) (lf 55528894308389)) (lf 97926681079912863791333380) (lf 1008928926708908190) (lf 3514795))) (node (node (node (lf 385055) (lf 3244363) (lf 385055) (lf 385055)) (node (lf 7315365933) (lf 136352864600136) (lf 7315365933) (lf 7315365933)) (lf 5436448837) (lf 132506789404901)) (node (node (lf 47832447049751) (lf 3449251) (lf 47832447049751) (lf 47832447049751)) (lf 103915996881045) (lf 51132995510293) (lf 139104396091621)) (node (node (lf 8117414157133615939732) (lf 12482723847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 12765561280206010400794) (lf 16712007896)) (node (node (lf 8412526040113556504708) (lf 125354526933016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1630279) (lf 6778806307) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 100067638165556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8486430125394151096454) (lf 128108474179749)) (node (node (lf 1712273) (lf 3277149) (lf 1712273) (lf 1712273)) (node (lf 91277957943850287122169894) (lf 125358956118106) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7449747535) (lf 9150666052579048063176)) (node (node (lf 119307280507029) (lf 1187973) (lf 119307280507029) (lf 119307280507029)) (lf 3691421721) (lf 1540282755446259734) (lf 7449960551)) (node (node (lf 8191210140627843104918) (lf 16644104312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 123709890977949) (lf 7449862207))) (node (node (node (lf 1122439) (lf 3359031) (lf 1122439) (lf 1122439)) (node (lf 1044931881915957384) (lf 117659958689846) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 128107668906183) (lf 131407143297191)) (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (node (lf 7583703081) (lf 138553766936676) (lf 7583703081) (lf 7583703081)) (lf 16040845519) (lf 13355938164155175485482)) (node (node (lf 10404368998033204142098) (lf 14362386518) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 991257) (lf 136904298930391) (lf 1080995317913796782)) (node (node (lf 2886000675) (lf 14228267092) (lf 2886000675) (lf 2886000675)) (lf 13624713411) (lf 6376087631) (lf 3162371))) (node (node (node (lf 1286289) (lf 3195205) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 128655343566906) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12175328513094859710530) (lf 57731273269289)) (node (node (lf 117108525703317) (lf 3482023) (lf 117108525703317) (lf 117108525703317)) (lf 92484965266054652776169490) (lf 8855446076609906966672) (lf 62129722662957)) (node (node (lf 6241624093) (lf 16912523388) (lf 6241624093) (lf 6241624093)) (lf 33539064504349) (lf 9150593986187708924056) (lf 16175177961)) (node (node (lf 95119098552483) (lf 16644186232) (lf 95119098552483) (lf 95119098552483)) (lf 117111747289283) (lf 15101321433) (lf 3211529))) (node (node (node (lf 1695889) (lf 3342673) (lf 1695889) (lf 1695889)) (node (lf 11879686309) (lf 15034122324) (lf 11879686309) (lf 11879686309)) (lf 7315497029) (lf 136905372803303)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (lf 103366241058964) (lf 12544200348022960848916) (lf 139104396091565)) (node (node (lf 4228112411) (lf 14227767303) (lf 4228112411) (lf 4228112411)) (lf 851282596235411612) (lf 14967070923) (lf 1925339)) (node (node (lf 56628540153895) (lf 136349643374616) (lf 56628540153895) (lf 56628540153895)) (lf 56630151028807) (lf 7181459523) (lf 3227925)))) (node (node (node (node (lf 73733) (lf 3227943) (lf 73733) (lf 73733)) (node (lf 26940786663461) (lf 117659824472116) (lf 26940786663461) (lf 26940786663461)) (lf 44535120453701) (lf 127558718357668)) (node (node (lf 3422724115) (lf 3342687) (lf 3422724115) (lf 3422724115)) (node (lf 16040468655) (lf 136354072559706) (lf 16040468655) (lf 16040468655)) (lf 6375989319) (lf 9150666052579047833768)) (node (node (lf 972865490711134356) (lf 11275378728) (lf 972865490711134356) (lf 972865490711134356)) (lf 991287) (lf 119311441649815) (lf 7449960495)) (node (node (lf 88521357631641) (lf 10201735192) (lf 88521357631641) (lf 88521357631641)) (lf 105015575691422) (lf 123709890928845) (lf 210014103650366))) (node (node (node (lf 40134926082057) (lf 3359035) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438747488291) (lf 126456051843126) (lf 32438747488291) (lf 32438747488291)) (lf 128106595131529) (lf 1071984270166769830)) (node (node (lf 46732801122323) (lf 3391851) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080961229026328720) (lf 138553901154406) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12396576851988690042896) (lf 1941613)) (node (node (lf 120407060603027) (lf 1835141) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399019) (lf 136903762043033) (lf 1974385)) (node (node (lf 11208532131) (lf 14630920282) (lf 11208532131) (lf 11208532131)) (lf 46734143692867) (lf 12913148743045081579550) (lf 3227907))) (node (node (node (lf 1417349) (lf 3342663) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 116561655005256) (lf 1417261) (lf 1417261)) (lf 120410416439491) (lf 66527500738633)) (node (node (lf 7822122132367603810436) (lf 3391859) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187605) (lf 5704933395) (lf 68726792429613)) (node (node (lf 12684861595) (lf 10200743943) (lf 12684861595) (lf 12684861595)) (lf 8389107765) (lf 52233044189211) (lf 8892402629997261095088)) (node (node (lf 125905692565667) (lf 98966247473176) (lf 125905692565667) (lf 125905692565667)) (lf 125907840344261) (lf 15101305049) (lf 3244301))) (node (node (node (lf 1433759) (lf 3473749) (lf 1433759) (lf 1433759)) (node (lf 15906218149) (lf 131955623329876) (lf 15906218149) (lf 15906218149)) (lf 14832738507) (lf 136904835915945)) (node (node (lf 118209782161559) (lf 3441021) (lf 118209782161559) (lf 118209782161559)) (lf 4228309031) (lf 119311307415701) (lf 9298240007368016167084)) (node (node (lf 6375858207) (lf 14630838362) (lf 6375858207) (lf 6375858207)) (lf 1135011022027194524) (lf 51133398294605) (lf 2072701)) (node (node (lf 88859811084653856798556166) (lf 102265856147496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 98530627489893313900199942) (lf 59930430972003) (lf 3227927))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277083) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875314855) (lf 15033761832) (lf 127005875314855) (lf 127005875314855)) (lf 127007486189767) (lf 13134568226422340206660)) (node (node (lf 139273) (lf 3424599) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 125358687682646) (lf 4228259887) (lf 4228259887)) (lf 15906480325) (lf 136904835899593)) (node (node (lf 6715326495144419672198) (lf 3383707) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12752183462) (lf 120960574849172) (lf 62129856929895)) (node (node (lf 14966595743) (lf 15435874311) (lf 14966595743) (lf 14966595743)) (lf 516143) (lf 68725718556749) (lf 1711436585126035516))) (node (node (node (lf 1220741) (lf 3244331) (lf 1220741) (lf 1220741)) (node (lf 128104447402149) (lf 128654940913716) (lf 128104447402149) (lf 128104447402149)) (lf 12101532530700077023240) (lf 13208364209916567371846)) (node (node (lf 3422773267) (lf 3424613) (lf 3422773267) (lf 3422773267)) (node (lf 16040452263) (lf 16107962480) (lf 16040452263) (lf 16040452263)) (lf 14966989007) (lf 59930565173323)) (node (node (lf 50029859676187) (lf 12482723845) (lf 50029859676187) (lf 50029859676187)) (lf 434201) (lf 999917878962077846) (lf 132507192090831)) (node (node (lf 1008894837821505680) (lf 12214255633) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1597507) (lf 9298167940976811278492) (lf 16712081633))) (node (node (node (lf 7379454313395251101828) (lf 3375425) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218878664867) (lf 109963645616186) (lf 96218878664867) (lf 96218878664867)) (lf 8560262142083443769480) (lf 57731273498697)) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557187619) (lf 138554572243056) (lf 3557187619) (lf 3557187619)) (lf 132506252353743) (lf 68726792478821)) (node (node (lf 981886983952629915) (lf 15704342533) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584825526706189451290) (lf 119311307448473) (lf 13577312605488510795824)) (node (node (lf 55528088969251) (lf 15435874321) (lf 55528088969251) (lf 55528088969251)) (lf 55531042054213) (lf 123710025162911) (lf 3416479))) (node (node (node (lf 253969) (lf 3490121) (lf 253969) (lf 253969)) (node (lf 4094042157) (lf 126457259802696) (lf 4094042157) (lf 4094042157)) (lf 5167996997) (lf 62129453998121)) (node (node (lf 47832447000599) (lf 3375481) (lf 47832447000599) (lf 47832447000599)) (lf 3557072917) (lf 6107586579) (lf 139104127639781)) (node (node (lf 12684861589) (lf 12080701492) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 50033349713947) (lf 2039929)) (node (node (lf 125906229502117) (lf 117657945423896) (lf 125906229502117) (lf 125906229502117)) (lf 8412670170696942895236) (lf 6913040483) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 131952670539816) (lf 127005875364007) (lf 127005875364007)) (lf 127008023044291) (lf 13134568226422339960868)) (node (node (lf 1187977) (lf 3359067) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 136353804124246) (lf 4228243495) (lf 4228243495)) (lf 5436465227) (lf 136905372803241)) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (lf 104465886920854) (lf 1540282755446358086) (lf 62129856897071)) (node (node (lf 12819095703) (lf 16107044871) (lf 12819095703) (lf 12819095703)) (lf 4228341791) (lf 123709890978005) (lf 2072765))) (node (node (node (lf 188423) (lf 3375413) (lf 188423) (lf 188423)) (node (lf 1044931881915957412) (lf 102266795671606) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 128106595147973) (lf 13208364209366475784230)) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 128658162139236) (lf 62125695688745) (lf 62125695688745)) (lf 16040714443) (lf 13355938164705535475786)) (node (node (lf 50031738740763) (lf 14227767301) (lf 50031738740763) (lf 50031738740763)) (lf 8120606745) (lf 136903762043093) (lf 131407411994831)) (node (node (lf 2885984291) (lf 13422362641) (lf 2885984291) (lf 2885984291)) (lf 6644359235) (lf 52232909938767) (lf 16913400032))) (node (node (node (lf 368669) (lf 3359043) (lf 368669) (lf 368669)) (node (lf 102816082649251) (lf 15033909306) (lf 102816082649251) (lf 102816082649251)) (lf 58829979639883) (lf 62129454243881)) (node (node (lf 117108525670547) (lf 3408241) (lf 117108525670547) (lf 117108525670547)) (lf 3691405331) (lf 132506252353737) (lf 68726792478765)) (node (node (lf 6241361947) (lf 16643981317) (lf 6241361947) (lf 6241361947)) (lf 1548349) (lf 136904298930329) (lf 132507192107217)) (node (node (lf 55528894341157) (lf 16107044881) (lf 55528894341157) (lf 55528894341157)) (lf 112713432342723) (lf 1008928926440472734) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 3342667) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 138551887888456) (lf 11879686315) (lf 11879686315)) (lf 6241787981) (lf 136904835916005)) (node (node (lf 84022336846697872777953286) (lf 3473785) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12617949348) (lf 1531274456545771588) (lf 132507057823949)) (node (node (lf 1302559) (lf 12483354682) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 12765570287405265141786) (lf 2072811)) (node (node (lf 1368103) (lf 126454038577176) (lf 1368103) (lf 1368103)) (lf 47833655337027) (lf 7181492323) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447494) (lf 102266661453876) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8486466154191170060422) (lf 130307497435301)) (node (node (lf 1204243) (lf 3342685) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 126458467762266) (lf 11879702699) (lf 11879702699)) (lf 5302214727) (lf 9150666052579048063144)) (node (node (lf 119307280490633) (lf 10200743941) (lf 119307280490633) (lf 119307280490633)) (lf 8120623157) (lf 12617996332616565440534) (lf 61030076833871)) (node (node (lf 2214846493) (lf 16912449543) (lf 2214846493) (lf 2214846493)) (lf 105015844192430) (lf 121510733455565) (lf 25636487262))) (node (node (node (lf 1237127) (lf 3424567) (lf 1237127) (lf 1237127)) (node (lf 1044931881915941000) (lf 119858981978166) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 128106595147913) (lf 130857454854342)) (node (node (lf 29138736029715) (lf 3539303) (lf 29138736029715) (lf 29138736029715)) (node (lf 132503030849705) (lf 128658296356966) (lf 132503030849705) (lf 132503030849705)) (lf 8781650092566125297862) (lf 15906726091)) (node (node (lf 87421711769747) (lf 14630469637) (lf 87421711769747) (lf 87421711769747)) (lf 8120508441) (lf 123709622509721) (lf 1080995317913600174)) (node (node (lf 3422871587) (lf 14362001425) (lf 3422871587) (lf 3422871587)) (lf 13624729795) (lf 6376087583) (lf 3187075))) (node (node (node (lf 1417361) (lf 3342661) (lf 1417361) (lf 1417361)) (node (lf 1053944579064430763) (lf 131953878499386) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12175328519692063703115) (lf 66528037642341)) (node (node (lf 117110136316053) (lf 3506545) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 5839167571) (lf 68727060930637)) (node (node (lf 85837127663781805736280084) (lf 139271) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860085) (lf 1794139) (lf 16175177937)) (node (node (lf 99517145063587) (lf 16912449553) (lf 99517145063587) (lf 99517145063587)) (lf 125907840311491) (lf 15101321425) (lf 3227913))) (node (node (node (lf 1302663) (lf 3375445) (lf 1302663) (lf 1302663)) (node (lf 12685025453) (lf 125358553464916) (lf 12685025453) (lf 12685025453)) (lf 7315628109) (lf 132506789404873)) (node (node (lf 118207768879251) (lf 3375485) (lf 118207768879251) (lf 118207768879251)) (lf 103366241058964) (lf 1531274456545656852) (lf 139104127590605)) (node (node (lf 6375596059) (lf 14228185172) (lf 6375596059) (lf 6375596059)) (lf 1135011022429913260) (lf 14967070875) (lf 1925307)) (node (node (lf 56628540137507) (lf 138548666662936) (lf 56628540137507) (lf 56628540137507)) (lf 56630687899719) (lf 7181459491) (lf 3277077)))) (node (node (node (node (lf 172037) (lf 3309863) (lf 172037) (lf 172037)) (node (lf 7046766631) (lf 119858847760436) (lf 7046766631) (lf 7046766631)) (lf 57729259987013) (lf 129757741613220)) (node (node (lf 5570207763) (lf 3514795) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 138553095848026) (lf 11745452199) (lf 11745452199)) (lf 7449731143) (lf 1925227)) (node (node (lf 972861642219094152) (lf 12080021509) (lf 972861642219094152) (lf 972861642219094152)) (lf 3691323417) (lf 122609976533143) (lf 7449927759)) (node (node (lf 123705863954589) (lf 11274616849) (lf 123705863954589) (lf 123705863954589)) (lf 860289795624386718) (lf 139103322218709) (lf 210014103650366))) (node (node (node (lf 79790579942186610048679940) (lf 3391803) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831894059) (lf 128655075131446) (lf 58827831894059) (lf 58827831894059)) (lf 8560262142083443769540) (lf 130857387475110)) (node (node (lf 46731190542357) (lf 3441003) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080961229026295952) (lf 131957099724906) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 12396716465226540220432) (lf 62129722712165)) (node (node (lf 102815008776339) (lf 15301640197) (lf 102815008776339) (lf 102815008776339)) (lf 33539064487979) (lf 123709622493385) (lf 62129856946281)) (node (node (lf 11476967587) (lf 1835025) (lf 11476967587) (lf 11476967587)) (lf 55530236715075) (lf 123710025195735) (lf 3260675))) (node (node (node (lf 1417373) (lf 3375433) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 117661166649416) (lf 3288703019) (lf 3288703019)) (lf 981897982156300482) (lf 66527500738601)) (node (node (lf 7822230220957683957892) (lf 3424627) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661834789) (lf 6107619411) (lf 110016382146554406048989228)) (node (node (lf 14832345243) (lf 10201653272) (lf 14832345243) (lf 14832345243)) (lf 8389107757) (lf 51133398278219) (lf 811091)) (node (node (lf 125906229436579) (lf 100065759117336) (lf 125906229436579) (lf 125906229436579)) (lf 125908377215173) (lf 15101305041) (lf 3260685))) (node (node (node (lf 1695903) (lf 3490133) (lf 1695903) (lf 1695903)) (node (lf 15906349229) (lf 136353669906516) (lf 15906349229) (lf 15906349229)) (lf 15906480331) (lf 128108608430249)) (node (node (lf 100615985488019) (lf 3473789) (lf 100615985488019) (lf 100615985488019)) (lf 34638307680295) (lf 121510330671253) (lf 9298240007368015970476)) (node (node (lf 86441664369572614550798358) (lf 1835015) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1564735) (lf 68725718605909) (lf 68726792364093)) (node (node (lf 100616656707747) (lf 109962437656616) (lf 100616656707747) (lf 100616656707747)) (lf 98531217785703672605851654) (lf 59930162520133) (lf 3277079))))))
set_option maxRecDepth 524288 in
private def p2463722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4825e2c0fd178931060e68b12987f1c2c3cb47c991621f244858796987b08743a14c3b8d7a181a3e8c7d1120a2e8261cc095011e102433d8539088d30de29c876c986b07d43144b4383ea1d943148b4311b920de47688369867242c618c8ed116130be07e8120985b015448a80fd02060372615c351068530a644288fb11b92bd626b83f7078e143c57a84ee984f02440478335184b04844ce4c238ba62702610c4491361307e048808f00e2256c0918108983b2e6c4734c1b81ce1442441c7d11106144260cc2b50e85305e26b84ee982b024c0478bd698271c243cb4bc38cba2f0c58a4c1189ae13c25f7c093011e0c8c5f74bf59786182259fc20d0c7d212e106863a8f9f1f3c4254ae1967e183243ccae1114d1f1e43c87c711d22fd2607c6450ed12fd60e28093011e30344d08bf50ed1303632f876898170f143034c09877e0fbc2124bf789c21ed243ccbf7134221e419989d49807035c1794bfb8d8e1e0a452c5e90d920f24303487997ee26840e689a5114a21e40e289cd0bd22fec60189b90a7226c43308c089807300c4da8545136219844e685e91813181c36386bf13b21e844e84c0389ae13cc600c0b505e52fee5fd89b10a9627025fbc1c50126023c5fb89c91802275433e823698032fdc4e488a5038a2734049808f1802300c11b4c078e0a18da602c5e90d7e195c3034c038bd2190433c86070d7e2742600cbf7139207144e68093011e30044d482070459300660089c08f7323d43dc47db8fb601ba600c605139222942f48c010cfe26c45f489b50a860c8c4ce4c01838a024c047823697ff07bc1164bfb878e26d42a089c097ef07144e68bf717f52ff635a86b108d6114a5fdc5e90126023c116823703de1dac4ea876911ce1f444568bf98e2a18a25fbc1c50126023c5fac641046d2fce0f786288fb31f640294bf195c623aa5f7c235040e26a25f6c4d717d703042784be98cba2f9e1e3860697cb23a43b44be385921ed25f0c7c711f22baa3dbcb3f0c0d1ed63db87b497bf0fdc2874bdd92021f342784bdb86ba1e125ecc3c70c0e2cf427748c980de1c8c3f6889b119121a6479886886f30ed423d83e886ef0de402f837697af081c11a4bd58906120430c4bd38e5a082c31c4bd195661cf432c8acb081229b25ddc41117752f3e24283e2979b103c5e686370a521cb4395810501052f3600c840f0c6e18ec3968210979714e42a58a84979312141f448bb91762f244ff865b14c92f263338659141122ee5588a6b0cc2283a2b1c78711ee1f4445d88db0d5e158c3b24bc7880e18da5e2c5310a492f0e5808768978307fc1854bbf92162d843b4486591aa21925decb1d0ed11f2e43287cb11de1da25ddc72b0c6d2ee635e8618976f17640904bb587be14225d9c9470d8e24fa5d8cb3911d12ebe1c28798975b0f7c2824bab91461c2c3e889050f3d2ea60f7830a974f1e045d2cb3311ed2e8e29e876c97430e143cd4b9f9642143a5cec8ed110d2e6e483888297332c5c4514b97972e250a454c8a90f321f2c4864b97965624fa5cac1e50d0a186a5c9c5ef0c962e461fb8626913b079434286e10c35125624984948fdf22743e2c06f0f8a1fba5c7c35706852e365c0879697170ecc20a4b898e3e1e5a5c3c6ef00c920863e78820970b1b843ae4b838f362e0659988a296ff064c152839a96fb2cfc58a4b2b804600845954b7b87be186237ac6f30de92de6570887a96ef1c2c5bac5e70c4d2dce2f3862a96e3179c38586430c512dbe103863896db102431b4b6b854a020a24ac4950f2d20c647d883096d316fc2914b6791f6229237ac6f500c92d9638a862e96c70f6c2804b618f9223aa400c8f310012d7e349876c96bb1e6c2508798900723d44014b5b8da2190c5894b578046007c5ab4b5987c201925abc4d709e52d561a9878496a70f542804b518df201925a7c40f0a512d363c28b4b91d22d2647d88f8968f14bc3b64b45840e0c2a58dc023003e2c6a5a1c7c7115d21fe2e585288f9b1f3443f4b418c162cfe2798b3d9152235443e4b3b90c22ce647d8878966f17bc38a8626966b239c599c90712092cc658b88e6965f23ac47688d0965b0fd43134b2b8bce182a594c86511aa23ba593c8e5103920f63e8883c964b143c24f87969633102458c4b2387be1122433c7cd10cd2c8644388ed121516be26f85af07f6143a58fc8e70fa224143cd4b1d91ce1f444828798963713642794b198a5a149258bc90711592c561e3860a9627179c3044b118a5e148a587c61d0c36121c3788064961b187430d848707c52c0e2598b02961717a435f86b0961317a436386ae960f23dc582c90711752c0e15480829603229447d88e895ff27ac0608a20916723544594afd8f9622a257dc3c709dd2bd644187d110ed1f9e00381cf15e91f6e3f387bb80a61eec3ed4af98e0e18a23dac7b5000d2bde0038af580a61ed447987d8906b241c41a4af38cae1822578c8830fa2239c3b44aef87161e62576c6d115d70d743c14ae9881214820fcc1f703f22b9e003806f0f7223d43f34ae58fce01ba571c78115c31f2447e4adf81fa149256ec2070c752b6e068850495b3075c1794ad781ae141256ac64b0ed12b4e0f2861c95a328943258a28959f0ccc4fd4acd863626a2565cacb15662aec3218ac495972b2c556864b15612b2e32286571571) (ReplayFast.packedGroup 6 0x69a10ac0390429086601c8218842700e410943e980560fa21f2c02b07c90fae01583ea83db00a40f641eb805207aa0f4c02903d1308623d8c2086f300ac1bc4d178d121db268ac4110c7d344e62a87989a2310743a04d0f8082111a460c8d51181343611284429a170104091483391da20ca684c5b114e522f647d88bc9a0f0f7431046e58dc61b9403247e58fca01ba622c3f718891f86029889b0fc134162d884df0a1d340e0b485e49a031b043c14cff87da14823dcc7b9000d215647a885499fb1afc53d4cfb98aa1d0a67cc0e713c933de5908c1a99eb01042244cf3974a1e0a678c1f70be618a2677c47f0dfd33b638a879699d70f4c30c4ce996621da2629c6d10f0522b662988ac99cf137c5394ce58e861e0c5a488ce970f0f7430c46fd8de22e1a37dc6fb00c61bf242cc8f310b1338e103830699c3196c60c4cdf85960e2c1a14cdd841a0c3a1ccc18f03262c421cbc39900fa0e5a66dc65107ee1da460e851499b316ec3cd4ca78ec2015c3cc48b1994e22c266bc413094a12cc3ae4cd58b4a168c0324cd383260e6a668c2f305de059c06e4ccf86a62952586cb0d005618725ecc5e717b1237646e8764999b076430d4b3b967610925b5c03916d5332e26c8afa99930b141618a2e998f14bc2814c95831e14a2614c5e70bd22ada3f2c8f30fc930861da846097df189c5cc860691f31d94614850e90f7272464c89d9120a27544e280550fd215ec4e0858f136a135c47c86410cae197432f89d11362268464a878111fa23b443d84ef07762fbc610854d133923e63b48c8911d20f1c47d89b111f21e0436889d10cee3252662c06f01de1fac46387fe967b13bc59e860a998703842894cc18d8e1e0265fc2b50e952b8e30388a795c6229a632c095011e0fb41fb8c64997b190c3034b85812a024c3928b84920b24143ba87e8997723b443d84ee994b1b446524cb591da21ea652c3c7191b13bc571887a920b24143d389c0920b273464c89d913a21b043f4857b0f0223dc4838709120a1e64643c383195130b647688a680ab1fa4643805480af329448640558fd2328465a89d50fd2015c4d489d900aa01642bd85ab0f4e27441c28c230f32242447d88f91919308e4e887091939015e4dc8cb513aa1fa461189c10b1e14d42918c2f185a267402b8055064e2694178877906f532e6340876c90c723b44314cb59372015402c8c99195e32d462185aa996f14b45744cb59846177429180fd19670cd44ce4cb18af623a447d88f90fd22d546544caf863a26a2656cca10fd132ae2f78715186932a63bc89ac9073213441c4ca791da242c3cc4ca59166189a651c99d01fa26a2650c58f1381327e2f386d117cd32763ba89cc91d71da447588ed12162eba64dc37f0f3132663f48c878b2627023f4c05500b21fa43c685a88fd3321c3f44c9787ee32162878627187322cc4444c1f812a023c4ad8075088e11241e8841897e32cd43cb48938c862ddc619879a8fd31fa44e28c85137a308c02a80590af627642d38c1f13a21b443c088fd11da22c45f889d5112630e44dc85210eda0fb45bb89c90cfa26841988325133a317c4d24bf18fd22714642805500b2169c60f89d10cae27642bd86d117e1307e3d389d50652310c60f4c39938a1e9c44989d1137219643218c38992b025404986bd0d8e1d7439289cc912727644e287a713a21b442d888930f01221e10086388fd332143c6805500b2169c2d489bd13b2221c611857b0fd2310c4ea47e98f4e14841f687e899231c143cc481d86fe0c1a3f4c9d1192e26b43f48c6719211fa64e888f7120e24143f4838519291fa647b8907120a27444ac8085191e272438587990f2e05f41c385b500de1fa4472881d19221c2c47f88d5118223f447688b10d8217bc5b286b10c4e06d432781fa992f0e0c5aa88f7120e241464ac7990e162724647c66f0ed9221e4de89b900aa01643c685a70b62221c4ea87a713a2323c449c8f7120e24143cd8c130706224a649c7771359323e02a80590f1a169c44389d50f4e27444ec857b191b2d546338893992226b2443cc85137a26e426f85b11126242c47688870a220384613489380aa01643c68c850b5226f44dc84df0b6232344d8879b0f2e0e0c38289ad112623b444388eb191d224e3c689d9137a26e426f85b10af6224c47e85690f021a8c648c7771399323604a808f07be3234220879707da2e7a647c7690a1e190432883ed0c6e2722646cb230ce21a0c4e4870b13a12c8e04a808f1645234e46a88d29917048c4ce4c898ed22ec42774c1f983e2692643c59f138132162ee89c099070794339861c99030e0c3cc4c7f8d7e31e263ec70b07ee31ee5cf87968f8f273435f87c718f317a43044c778a9a26c263ac7e900dd2fc65f8876898e70fdc2894c7198ce2d2e5a5876898df19b430c4c6d8d0a2682635c33717de2682634c6511391319e360878098cb11044d84c63960e1ac2630c3d90c3218c41dc4c5f8122023c2a48c5098bb0d5c3c24c1f863a0cd461389a9133a03d406b8c1e98b70d3c3c24c598c821da262bcb1711ed31564828c53920e233261cc9c9187226c2628c0d70245313e5d28784989b2e943cb4c21812a023c320865d1841312e385864b18932efc3cb4c2f8122023c6174c478e0e31162f7862698870244047831d066a26a44ce80fd0a62)) (q (ReplayFast.packedGroup 6 0x14e45744dd581360d226e9c5451b45374625584609b9f1b8430c4dcd8f7236e26e5cac10bd22aca6e4c4bb0d861d026e3c03d084920463ef88109b8b083c31f4dc384120c1a6e0c15b015e036a6dfc67116d936f63b78aa49b770d643c18263068134e63898d389b730e3c1c68ae491c31b744704db7934a003c00980111121255e5d2879a800f1154437805312ae001a0b9c173014204d26dac58b0f8622526d9c01110a536c600888a0814b145428780a501dd36be43c87829b5b026427185109b571c5455d4da98a5e15244f34da78d5209126d2c3df0c41368e1ef85009b430f642804d9f81860baa6cec53d1aa1366e26e80bd09e1366645987ec964b16e4592449f893e143a6cbc5b9173e2e226cac5e9144d364e514870b1449364651387091451363e1e384249b1b19dc5b64d8b8bda17ac3dc4d899546361e38a8aa49b0b2a9c3848aa49b07136c26e87b884a707041294d819afa083429485c91ad935fe29d84090a4935f610684111ad935ee1e384f29af30f1c3074d7795621c245574d7583de26326b9c4db0bea20226b8c4d70a2135be26b88089adb004c00780389ad71ac423586b49ad31bac30f4d67807a10a26b2c66d0c35358e0e6860e9ac31c9431b4d5f905624426aecaa30e162a9a6adc4db09ba1ed26acc4e70f79355e4e389870fb535563348a649aa714c46a8c0fd0a45353e0f981f115cd2f5630e861904fa07a2268cbd509a1353607e83089a970ad43a44d4990d21f626a3c211003206f45864d4589ae31f26a1cb210f2d35062f78715109a24243cb4d3f8966104a69ec66f0c6d34ee1ec83b89a730abc3a44d37871e0e343ed4d3582622bda4dec7b90ff603ba422c9bd0026003c00888449a670b144264d3192d634be42689089a5b00cc24b83ff000e2172695c3c909dd34a62f3884c9a4f0ccc19489f89a4b3494190832d142934964fc831713f5348e54985b11509348625384b1088d0c8e19189fb066e277a191c3230642276a68fca3f0d8e28ea68ec6fd00ca335e1f0861e97f30a8c15381c296ef082c31f49998cee18da4cac4b1095a0ee24c8c03b006e14924c6c5ef17f125ce4b9898987061e6a4c2c96b1482304c51f49818e0e1aba4becc2912ef1b1c3034973974228ba4b7c5e90c0d25264a48abf0d8e2ac24b5c38b0f35259e03e85ce92c700a401382f292bf0644084495b8cb619945594047811e011a4aac95513f60c6c4ed495586620c644ef49498d821b4455749458a0a05a4280493982060c22483c015120d24c662e87810da2288a494c0610285246601d80390c7d238e0df88e2922b190c505490781a223ee17982f104f607aa47ac54511e719ec3b648ed8a8a2396343876c91c709c40f448e183962c4a3e3c6570f8d237e3218b768037253400d48dd9262237a46dc92511b923564aa88da918f24f446a48a192a2231a44fc9491141226e496889e9123248444d488f92322242445c945111d21ae4a0888a90a7247443548519252214a422c93910a1020e48a8844806b009401a4047804a011a021c025008501160128044803b021c016801c8027004c04140118022020a007c00f0105006e4c8801a91bf25dc00d48dd92d6006a46dc999003523564c0801a918f265400d48a1931a006a44fc9730035226e4b3801a9123257c00d488f9312006a445c985003521ae4b1801a90a725bc00d485192fa006a422c95b003501e603c801a80ef01dc00d403b8076006a01cc039003500d601a801a80f701ec00d4037806e006a029c84500a5001e42280069033211440c406f913601ba3e0c89b0f811f7e46387de8f87231c3e147bf918e1efa2fcc8e50bf11ef647287bc902b239440a47fd91ca1ff23fac8e50fe91f5e47287d6909f23d4435482591ea2092411c8f310451fe647987f8901323b4404484d91f623723f5c8fb0fd5210e47d8890907f23ec41f47f1920e1fc23f1c9070fc520b6483888e81572134055482b909a210a0bfc89f02fd055e44f81569017227c44543b191aa0ec214ac8d505291d9647187649013237c3b247f191b61d923f6c8e10ec917e645085f88763214c1d847eb90a20ec23f1c84f07610b5641682d4852b20ac14a417f901605fa0abc80902ad02ae3f880aa80df1fb403747df8fd601ba029c7e300a51f763ee80528f871f7c02940078f86001a3e0c7c1000d1efe3df80068f7b1ef40034bef8bce2fba5ecc64717b12f360098bcc83f300c40fc4c9f8076335a620c64d193d2e4e3838b9296cb17bc5b244bd8c923102078c02f01e1066e044819a818f007c06341d1804207420e9c02103a503be01780ee83fb00c40fe41fb806207ea1fec03307f90ffe01983fe879b008c1e643cb80460f2a01fc08d0979007600e803e897f023425f40c5803e031268dc687186d30be29e8c2e970b19b45c24b8b80762e2a5e7c02b179d346633e8c14979300ac5e4441980761062209c03b0825105e01d8416882b00ec20a43e780560f9a023c035008d134604a84d089ab025426a44d3812a134a06dc02701b5037601380dc81bf009c06f42bb81260aea15fc093057d0b0604982c0834b02440d24043806a010a0d4c0910351011601a8044960700ec5814107806e041a084c0370211042e01b810a842f00e410b421180720842086c03702190f8e01583e2857b024c15e41a78122) (q (ReplayFast.packedGroup 6 0x1ed2740ce6f11a939fe02e8025005239f6119823705320af273dc41d0c4d39e61ae8e77856a39d63858ce4911f0c9c4474e738ebe13ca738c76b0bc939be3d1893c9cdb0fdc6234e6b8246047c0c181a69cd30f241e08af69ccf1af4368861f128139963f888f69cc717bc6424187830e069a730c6dd06be1e2272fc52b0a0531e60e78c788dd71bac37480649cbb035c1784e5b869e0bd272cc513187218aa72bc3f907f62b9a72ac37106e6019220cc3b30831394e45786289ca30a240da82429c9f079430d4e4d856a19943a44d118cb617a43848607187b33845b388ce918f1fb4303485583ca1bac37482ef05e6059c032481d9382004400788c68fcf07243f3450d8f320ff60f7881c878b0d8c1d4c6dd0f050bfe2f682c710990a1e36885e70c861c2c61e8799050e189c4578c31169223443c183a10e850a1e3858c3d0f320a1c1bf87970c86179c3688033078a127468888d1119e30b46188b491626181c5958b710f021e0c1d481ef08e605541348e4b10aa216c1fe850d05fd215623981ef035a0dfc42a87b90796137417fc80905fe0c1c4d34e4b8066393a688c70b187a1e5c24e83c500661e64143817d0c86179c3688e0f0e821f944388d110c0e2bf447f878108de00fa688c49d08da00fa61ec70b0c86179c368890b121224346168c311692234c589860716562dc461e87810f06383c13481ad08e605543f0881715d607421e2c70b0c86179c36883c50f2e242c4868c2d11a6344430343c587ee1c2c726870b0c861b441e287431c962cac4518afd166623fc3cc83a10f050f16019870b0c86179c36888d1119e23346168b4916662c4c3038b2b0f021e0c3cc8269078a05541438e4f8f763912726c6430bce1b4470789bf136e23444678c2d1692181c6208781077626cc2bd852b0a01392e019870b0c86179c36887410e8612ec20e860711462bf459988ff0f321e043c182871c8a055413387ba850f1c2c32186d1051e0a1c5b88e49915a1d0a723c189020d391624e817d15c9390e103823296b3140c282816b16b12be62f78af89bd30f6c6f44dcd8022004c01b43ef87de0fcc6e64e418b6a2e2271fc7250c7138f6013802b0a1138ee2928e3989622e2a71bc3e118dd38c60468087085226ba70cc5b50f2d20ae2d88a86875f13642b54355815a036a0ddc7a5153d05ce1628de31c320d5c192899f12362584507838303760d5441583af142238dc2a785350a961e6c706879916ba276c50189ff0b7616c438480c100de05cc41488fd11ee20cc41e82eb0aba0d02415c357058a23a44738b6116922ccc62e8df50f36161c2c487bb10550ebe19789db0a9a38c21aaca010a8615044ed832f142106ee4b0891b133e0d5c16281bb1a4e284471b879b1c1a1e645ae87090e16283450583af11fa23dc419883d06820d0c0bb87df00de2b9440388290aba0bac1aa80bd026a13644048d8b191e282271bc35712122d2462e87830afe1b045028775141921062d88a029057210448583431c1a2d740bb8ae48377258448d899f06ae0b1471b8a11037620ac4848e0d0f322d743848a0d075e23f447b8833107a0d041a181770fbe01bc3fb88290aba0bac04d814d1c570c9c063455d835e098412243af92c2246c4cf855d1c7106ee50089611236267c1ab82c50f36242c4848833173a2d2441f8c5d0f0637d41a083430af6053c36b86d11b6a1f0c3f087dd0ac204c43fb8817101206ec0e987bd05d60ebc05a8e2b198e044428a8a029c6f280448d899f1c6e1e6c3cc85ad0e122834692832f13b6354c50185b11c731dd45024e3786ae0b14485890910662d2441f8c5d0f0637d41a083430dae1b440a787c30fc236d43fb88170ac220240dd81d305d60cbc7154c7b8e220fcc63d4e358cae28220d9c1b303a538c64ff89118cc61da2415c357058a2d2441f8c5d0f0637d42ae83430dae17e60a78db4847b21044858e3082e7135c1ab82c518ba1e0c6fa85890b0e1b4436087c30fba1eec4038ae51c1a242c4848b9d101220fc1a08343047a04d40b980030a260fdc2fc455d8b6e16d41ab82c518ba37d42ae85830b0a0d0c3dd882b15ca24447064e338da21d02718c3410d4a1e62717c8f7105a15a2716c82b120538ae098812d018d38a603f81089c33378c70c83250f46284a713c4f31c4b1f343b24e238bd22022710c4d71401387e21783b307c938762c7850298ff196c63f47ef8fde16f263fc1cd18fd386e3cb8c130e162ada70cc3251a4e284270bc5c70b8a35b270acc051c272e046094e11867a1e623f6cafd0fd9383e046808b0e9138361c687130f312d4637b8b508d5b30b4304434986921ab42b74e0b8b3e140a704c033005e144a703c5ef1099381601f805310e9367e2b78569026204b42be8af686ab0b141aa8d9e9c0717a4700c6bf0c0d37fe29f858f1b452ba62998ae89bfb0fdc6fdc6270ebe143a6fcc6750ed937de3be87ae9beb0d646f9c6d90f0530f65b886d1187a2c4a6f1cde3144137c629d8d5083e317cc0f886289bdf0ed423d83e49bdb1a043d74deb89b213ba6efc3ef1bbd37a629685009bcf14c428148119022066a6d3c1bb1b4d1d1e01f87469bcb15444724de3864a281a6f0c61b0c3e1a1c1f140578e3e0fd402b8b889bbf13842874ddd8c821db26edc4d70a1d23ce2a888f29bb303f429e81209baf) (ReplayFast.packedGroup 6 0x32a202ccc1f1392256404a808f1226106c59189c510f60cb402c86410cfe19dc3b489a113a223a44738b671736319428a851117e20fb43af84e309c21c4422083ff0776216c30581c70f71319660f89c900b219fc4d08091011e0384612c3371849016660f8b231392142c04a808f00b2111c22483b301060fa2196c095012216b42f289c08107024c048808f00e601c403a8c6b133a048409180ad021a035c041820d1b6e08d419689a09647307c4e480950122023c3388b23088e11244da83ed0776135c6328885167213cc05a8c6b1915319626b8c1f13920244047851301c230fe0908c6b1339307e2858095011e3aec6588f0511de239c4598b331736321c63289b1183e26d426b850f07da111c3418c3f13a131965cd8b3312b20254049808512260fdc5ef85151bf61d7c27184e10e0a1c2c38a871f0f3618ac4e889cd02f21b846a78c6d0eb9307e311850b183e1a0c1ef89d118ca1c2c6fd4f058a163aec3b44cb18a163aec3b48cb111cd3aee3118095011e01d432086511cce26c2658cb1716662704038807300ea16c442280910b5a02542f2858f136a135c2c989d90af616e42dd8959010a244c3b48c8911d20eec59c8b4918ca13c43c0878502a211d413687bb15ca1c8475d862c990f271464389c09933035c2814c878c8a1da432287671932276465888e71666142c04a809100e201d42f285ad0ba2321c3cd4e67888e10642244c9991ce2ccc47788b311d22d9c2f380950122023c64c87a50bca27442d6870b16e2237c3ce83ed07ee31941c289b10776111c30581ad11ce2ccc47788b30c4617ec4ac80950122021464c87a50bca274434b85ad0e162dc446f821b0f3a399c1fd838700de207e40f81fa9e070d4c5174f018d7e1aba77fca2f1956295277ec30b1cde0c2277dc01701b93bce17982ef02ce3bca77cc2ef1def0d9c1b480649deb0bcc177861b0c3a059c2438ef384fe0192778c7810f0a1b5c1ad87d89bf72c5c5cd8dfa9ddf0aa41cf807f0e6d3bb6597874297cf1afc5f34eeb8a5e1402774c48902d601926acc4e51ab105662bc8779030205640a14ee78a561482772c6791dc7081431c4c0b8db6302a770c9a90022003c00988da9dbf163c72f4edd804600843074edb922e266c3f04ed98c7218dc201820d00753b5e75c82cd0f793b5602988c50dbd3b4e06880d902893b463838a269cab0acc3ed40098012395270bc0091c2d37360048dcc96a300245a846eb80121baa42ac00910a92d660048b589afb00246be4d6d801235b26c0c0091b0134760048d1c80f3002403c4077801201da01bc009006d01ee004807a8073002401c49918012264201dc00900752466004891899ab002466a46fd80121bf2372c0090dc933460048cd08deb002437a4b0f80122c3a032c00900c93b0624383e49d7f16c43cb4e939d261da275ac27705793a060ae81429cff1c1431f4e678b760e243ce47e787920f043f34e3d899e19dc2214c418a2612742884bb1976213ca4b1c6dd12a30d7c3c1494d8b62304a4a0c67916dd24f62e58522926b137c2d88bde925b0b4c1a049218e161d2248ec36111bb16143c248a18706125244dc5b917112246143801a911f15fc644400d89be003224ac7150f3101760708ba880b7125425f402b870e392a014c7d30039009e070837f061100961c487da801b16c4288400b8b621e6a004c00d0016002401488dd004a3afc4504025801a002c00489631122223c02d8027004a1524091811f1c7a060c2f081a680530034005800912c62244447889b115e221476089510056002c004800d12c62244490805b004e0094192891d125a00a2015c00b001200344b188911242399c4a08309060e038407e81ef126a0c9448e8ed1111600ac5b8868f129900a602e8025005208b4119868f1d9524b61828119023e06142a781a69137002c004800d12c6224444d832510a5226e7608951125a3ad473f402b89ae00ac012800d00160024289893d07da0fdc44d854b088924b67338941001a00240058ed111162d9c3478693003624b46208e809da3248401280291c8719f47214ecf89ae144a766c20719c608b4765c29b05793b1607e853716d139be15282129ccf399c7608e6f12a1399e0058009001a3b044a8896311222354765801b1d8a399c32086890cde214c73c888a9d973b044a8802b00521a0430e4ec98e0e3b1e15a835d19c93b1601580290c393b0e3848c809d83002c004800d1d7f258c75ec32911213aee14787989d730b3c26e884c885310a42128491097d3ade1de8af69cb7396c3c24925878213ba490c92512413ad63d3893c9d6715fc3c24eb189b215fc2784eaf840a18f2756c5310a093aae40a81d29d53127431349578afe16c44ab8bda87e716e41f9850e9d4f1c243cc4ea583060432751c67d0ed93a861e087bc9d3f1e6c5ae87ee924b0c444924e9d8f4623523c4c6d10f11394e0fa8e529d371c245854e99842218fa74bc71b0fc937ce239878086c70d8c6f94c1d983a144a74ac5870f010a2614487e487570eac2294e938fe2239a490c96312412d0e38385ef16853a460aa8151182131ee2dc8c7a9d1f0d4c3c14e8d96961e0a733c02b0052399a745c8e918b117fe5a485ff0f013a263928d8c8bff2ce442685ff09dd3a1e31d872d04213a16091811f01f6069a741c5eb0bda)))) (q (q (ReplayFast.packedGroup 6 0x307e6688c8b002a3bf260ac68917091f463e888f697e30d5c3c14b858a921db2566cb491d1d276626b8ca493ab06fc0f549d1816a0bda4e6c0d70a0d27260ff8306938b00540de8cd0938317b40d686089373195c2f48c8c936b1c843cc828f12250ea61ac83a89363005c06d49ad98661e724d4cc4f0f3100ae01589c0934b042477e49a18a9237e24cec3c9191125661c4879a9227179c31449058d8e17a45fd860910930d3c3e3c1c505dd024e0de81ea80eb1b543ec4073870a179c32481f5116218a2038c7091a26338202ac3b7082900ae02a89b50f8e2764039807100ea00ac4ea85410f4e2744049899d18be36dc3b68311064a21244d4409381262b32424c9a11a321a245f8402b80aa26d442489b90056150c659484980aa310c4da47d382a636d21e1c79b012305e4288408f89ae322202ac7c713b2269404885370a9a26e44d884d70fa623a45a480851672025402a408586c2016e2c4878480ab1f4c4d280910a6e26e426b87c713b2023c4ea88e7164a2ccc02a8959010a244c02d83c30f761f9469c8ce90f32272438989d106660c744d089a90cf230523e9c9a5012215344d8808f13aa328c634876887870d7c4ac808511d2239c5a48b33164a1e0c3f286dd0d9e1b641c389c5139a27443cc8b850e42272202dc9a5012215344d885371372023c4ea80550f8e2764087808512261f4c43887d906be0ccc18e89a1003a26a402d89c91946338c60a8b6106fe19e44e882b31092395202dc65107ee1da447488ef11ce2d244328b330f06109c36c805a812b161c1e184ee8123023c65089d4811f269404a809100e201d4482854f0bca023c1c28383135226b461787790ba101561c489a5011e275402a879b12162e745b08c1e811f02444d2854f011e241404a85e50b5a0484070879b121624245ce8c271ae226e2613cb49134a153c3d389d10122241404a85e50f8e2764039807100ea16fc613884518ca2732613c091120a02544d2854f0bca1f1c4ec807300e201d42df88450afe2d546494c1f9946272460f89b90a6e309a60fc9a509ae307c5ef8c7699471da418e83330c8226a460a89a080ab2694039807100ea16ec2db89b900aa211429b8ca29cab1f1c4ec8085122620343ec819b06be0e92158c2b11ca93c1636c82b30e8532461bf8c90934b267456687c713b2267465989d50f4e2744049c093011e0cc419389a1134a34644e48287138a079434482369d7703942dd8510893f128424f4b2597362ccc5924d3992b202141c3838915c933a64ac808511362b94658c3870e421e625f8c9c517e22722478c90b121232d45a488f109dd32be5ed8cad96f23ac23f4c1e505dd124e24984a10e811f1e04a80910fd21e8c3d289d50f8e16b42f28cad137214dc6594cad8f4627543d287c700e601c403a85b10ee22112654c67315b9328e04a8091194617923f4c5930fd11f1e3e389c506660ca44d089a503ca1e3c1774ca38b7e00ac4dc47c793a21f1c3b789cc984f0c74613833519451f1e34f8c13121630b43e38ca180560c746138335194626e264ec79b0f2e1f641c383891d2d323635f8bf499170bcc0568cd096031da4580860a972733a45c94c878ed223a45a48b5497cb2ce45f24c6d8d8e1822635c5830f0131962bf8c6695c71b445714c418d82323261fc57f0f01309626b8c968e771cec3ae4bf18f460a1c4ec4bb98cb22f9a43dc8cf1692319a196c2cb1b31016626f8d2f001500ae60f89c90056038402c832d0ce62684048808f18490cb602c8641183e21ec196876911ce2ccc5d089a9183e0164320876911ce2ccc43d832d0056009c3cd4b2381c20c221f7c7bf05a9016660f89c90056038402c4083882618da02cc091011e30fa015c0591362307c4e4850b01260244047807107de00ac3b4866918d626844ce8235024604841038bb880572c8c04189b509ae01644d8808500e601c4489807511d2239c5f88b3916922ccc5cd85b1065a144c42289c10af6164c27789d907861e043c2879904da3a440154b23810626d41f780591362307c4e4850b0122023c038870516461da43348c6b134226745b78c23824604845dcc0ad02192c8e26b807300e201d447488e716722d245cd8511001a0cb442289c10af621ec2c984ef13b223c61dd8bb90f01020e656808291071af43ae408387de307c4e4832d110614541f68083180e2fc2041c0591362307c4e4850b0126024404780710ed219a46358083134208d44ce8017040e0434090488380b226c460f89c9173a202c48588f10ed219a44d087970e0a2dbc65743ef91060fbc4da8cad0a010fbe60f89c907de19b44e886731342190402c89b112b202140398071122601d426b876911d223bc4738b391692234c5cd8511001a144c62085bb065a21144e0857b0b2632244ec83c3083a1e143c0826d1d221eec69c8ae4910719041dd8b23184626d464487690af6239c196888298472c8c3208cad065a2bc42884b2380e601c403a84d709be26d44228b2319420cb2591cc1f139219043b488e716660fbc038807300ea137c422866d13a2304c64e43ef8c82016460f89c900e601c403a887b065a1da45f888e717361454288800d1ae21d7c2718845136a0fbc4d0867918450fbe60f876911ce2ccc43d832d0f3623a45b38501136227144ac808512260eec30581c707de) (ReplayFast.packedGroup 6 0x2a32816ca7b0bde29e27bdcf7b140d40ae52584d7149140a600c80150af2050c03083e3204f10ec2178520a04b1de4811c08100fe0e6a810d01f200230b4618860b2039407e485879aa03b2abc5438aad14ca406e1fb8b36a0332b045598abb159212545c0897ca02f40543cc5011a002404480a8b011b5736ac5605015955e1c5455650138ed22aea808c799121630b45b0860b0ed22aca793c94915722afc5588a8d200e3c9a807ca13148a0c4c516500d95460a1c55042bf857e0a02805ca8d1cc72ae455f90070e2a398a804cab91f2e2afa803cab907ee29aa802caaf1f2e2ab2801cd11156d40066148aaf0bde2ab27ffcbbf0f353ff65638ac91586385455a4ffb951e2a1c5468c0515153fe624083e284cf099c6da4ff78b1e14fc2678e1d11233d7c2f2486b912221aa7facabd0afe2a5a7f9c1231a2e011a7f8c68316f51c660f987190c5139b62f78e6c9fdf305c27784d915053fb61e7844308f20ee279ac1d71e693fae3428f7c9fbf14fc7ef4fe985a61fc27f3c1010a513f960ec8b0c8a6314c475680d70a06121466a80091fc7078417b4ead81ae3ab269ac6730c7104b60968d349fc31b047634fdf8ce23da261ecc7f0d7e30f2716ce2d06853f761ab8d009fb714b47aa4fd98a0a251406d4fd78baa174c2804fd581f20c327e9c40f00753f46339863a9f9f103c31f4d3b9a7618546454fcd8e621cbc7854fcb8e561cb47854fc9902a1f727e3c6fd0eb9339615a8ce49f8b103c208800f00753d063608f409f8708d4119827505793f067e081691ed603727e0cfbb01ba3efe03283e10a013eee03081611f753ef61bd806102c605ac7ddc4d30bc93ee666880dd00be07aa7dbc639041e2f1a7dac2bb193d3ece2a18f6b0a053ec60ef82f29f5f079c779861e9f5b10142934fab856e1d7247cc4d711f13a5e38e8e96983b135c60e87689f53034c1784fa78afe15b27d2c75b0eaa0a027d1c52f0a413e8634985450ed93e7e19a831d13bd3e7619a89f084af09cc12b4f9b841e0c1a7ccc1d90c393e5e38a87c913193e560988d8a9f27075c1774f918c7234fc31d4f319e6223da19fc90b121222f4404833f0d61094612880109f1f08340ff869c86df19c45e3436d86de0db40324cd796a2335a7c6c333140522a638488a89f172cd46404f8985e63492774cee91412194c5564ee98c8a197c505402b80563ba2779c02b1de53be60158ef89deb00ac77a40098056002270bc02b1c2d37360158dcc96a300ac5a846eb80561baa42ac02b10a92d660158b589afb00ac6be4d818056360268ec02b1a3900460158010801f00ac00740138056004a66ac02b19a91bf601586fc8dcb00ac3724bcd80562f3237ac02b0de92c3e0158b0e808700ac021404580560112581c02b1605019601580649f0f19dc39584070c793e160058a9e9f07179c32286068b2f00ac2cd859700c93e060b18e5c98db17a46364db18056004c6d84f7f8056335437f4f7d80560794727861d090e3bca7bdca3903ea2a8a77bc02b1ded3de613d8f7782d60dea7bac27f04fa0bda6d9c02b002636ca72ac02b061618ec72a86389ee707941794f718a463dbe05681069edb0a9c1084f6b805616742d080648f3b1e74619891290a300ac008800f002621427b4c02b07be368c30c861d128a122413e806498730fdc68c8c390a2904a625583b708bd02ee33e863881571eec3dc80bb025202aa7b3c103061d3d960ec8bf89ec7005c0844f0f83123c3a3abc7570bc93d862f38be89ebf05840d24f5d8d82289a7adc66d0c713d661a98a169eaf19145124f55880a14827a9c715144d3d4619a89dc9e9f28ac18e8a149e9b0d4c7594f4b83ea07dc0e84f49820201da7a3c38b05960c0a7a2cae30ebe32927a1c0f300ed3d0646987429e7f31343c047d18fa21e0279ec287145109be13782ba9e77029c0994b3b807a2cea79ccc811e6f2e947474f35840208ca799c5350a413cc65998c809e3f0f1c78f4f2f841e18e2796cc4d19813cae0dc82449e5316ec3cd81790a2d3c9e38a8bee9e4b3a3c791cba51311232638a807289372ccc416879b0f2e15a4149849b119125de2f489769e430fdc78fc64717dd3c7650b82cb14293c6e73287809e3327f41898a2e9e2f29440e689fc9e2b0c44789c32513f53c4652b86d114a13c3e05881429e1b1b445ed8a229e1700ac0078dcc9e13179c7844cbd8bce32f2768ca291da22892784c6270c92190c5074f0794ea15fc5494f018c86179c772c3c715c53b5e07d85229cdb36646234e5784060c1a46ac02b0022004c00788d49cab063c5814e47854e31a2722c1050a4531a60158c689687193c5a14d118d7e34424bec69f12f931e63658c788e6b00ac0ad80648e671ccc04087349b3f13646cf4e378ec23b5a6dbc6d119c91f9e01087e69b4f00cc72b417385ae05ca6a7c0311a9d2e4e3288b929aaf250c6ab4d6d8bd23c0269cc6ef1c6d34b61d68d2c91c319244704d198c9a39b25dcc5e91771344e3968ee499d300cc7224cb38a56382a651c2631b4d094e14f825280ab12ac02a4ca18162391a222c445094a112264dc02b0022003c009888a992732945184bc7978e3236015800f0026004448c4c779422081c55d4b6b80562daa634c0111ad931961ef850698bf326c1834c43802a077c6684c2f81fa0c2a613c01501b5)) (q (ReplayFast.packedGroup 6 0x418c51250a794a63bfc4fe4c8d8e6e323284ec47b076a0f8a7fec5231ffa1482837ca530e16295a2aac0fd020600dc2aa83b30a4141067878578a04329646a2c17314552f9e5538aa3154a28e483d8a068aef1dc4837909d07360204810829b05422f9c30a8d4507b20f8403c90a70a0615dc059851b2081429e06880cf06ee0a040324d45a0de16b484e839b054a0e5c5f3861506fe0eec32090a70d0219bc344868721523514731904594b605cc5164e63a08a1e6c857890b09ae398c5ce8c310a1e40d481983f702e6291a857ca4b02e628726a2c30b01c20bcc17780b5069e42b45408a91158e29bc6a28abca15b42b4822ca7b1492411453e50ad8f36242c4848cb5173a2d242798d710f0640bc855c6c1151542a62df87aea14f41bc2d6909d07360a94154808106fe190485390a9212218fc7ff909ea153415c83750a7a0de16b4810909d07360a94154808117ce18541bf864120ae424431f90a705e6032403c83d31ffe4282853d09d07360a941cb86152105429606680b2a1470fdc6e3508399160c2a837d09d073602046109021054a0e5c5f385790ee241bc1ec9082a1432b045368a8f157612541fb8c33166d427603f8c21207941be1cb8be720420e6c04082a5184215e4837909c98570b14615509d87360204610857920720a6c15282a90c2a01e40ac814307660f4c1eb815d0c7e0bd484e90a10d0240dc2698e70a1430dfc84f87ab0d0a349a84fca7f14b22b045478abb14560b1426b8d2f8bde34bc24a509d872e148429480fd008a08b484a8681213714d484cca2102e6293a84bcac913ee0cbc51650959a4e424e4fa8a2b065628425f3c7790ee22f9a78bcf17142d40ee295903aa11f242c6168c310c0e407283fd07f0af13d4e7a98a24a0ff40e42814bef87ee2fba81dc5230a423c2c7fec103081600ea5f3cbe7207640841bf83bb0c820e6c1cb808105520a9483f85ad211e1ebc2df90911ffa150431f90012126417682e8b8320e9424e281830b193203440844ffd810242441dd86411ffa18fc800869520ba10ec1e8850301a201e2848c42f2109423e81d839b20fe02041cb837f20fa1e9c81d839b055241fc1bf8397010241f42df85ad054a02041dd8641210e3ffc80c50878cee421a83ec5ad077619042e7907d0f5a1a3434786751716149407e9089211b284c845c33113ed42265508b8312fa2a9281dc07f207541fe0408c2120fe15e2843c63f210b0ecc209507f97ce01f481c8503054a40841cb907d0a56150c83f9083a0de01e2840cac30e2a2af283fc01702120c2a83ec76b0f592f9e3bc8be69d3319f474c507b83ea2be283bc3290622290a5f3cbe720ee41e60c5839aa0ef2f9c1bc8cd30af141c62d685c10f36242c5b08769155138063cd890b185a2d843b48ab3158238045625039815e40e2831c2cb09ae2d0a5f3d06317cd411e5558aa7050e2a8a5f3c39720be0a94154863f20021dc4833837906fe0eec3208be7087641c42d68b830f3624245a4907520ba41cc4249046a0eb2ad45618e01158d41ce4a48782a0e315e43d785e502b241be058830a97cf19041dd877120be0a94154863f200201f41bc837f125215e42d687af0b7e2e0c3cd890b18624074303894915862a045638be714dd418e831877120421a34347906d87d61e9c031906103d60bbc6f1506b850e2b12834c7710f5524a61f383eb002e24a2833c43909020faa831c39720be0a94154863f06f20dfc1dd906700c241a48318578a0d33c3c1855067a0be18fc3b8837907760fa41f58017087610e43d6906320cb05642f250638c821dc480c85ad1ffd4186030806306f5417e21783b307cd40863bc9020a0bb25243cd890b121230b45a486070f0640961ae8a2297c32f844845021a04a40ec00882a116d6408430a81c2a0ab29bc5618abd15222b1c4fb8c3914894126520831513e541062ea85ce9873039c61c503f8a32104a81dc193031641242bc50218eea0a84152807d207e409400a83bb0c82308482a9021087640ec0e181c520821a4c34687710b5a40041bf879b1216243461688d30c162ad480a8ab11412252460c5041854a0a840e19055077619040e2837f202140ee2bc90390a05408682a9025184201f400c801507760f9403081430af240ec0e285ad06fe190481085ad0b7e410282dc68f0f5d41060e2864115424004820505991fe3a3a82bc5bf0f5941561549055085e2dda82ad02518420aa403e8019002a0dfc1dd864107ca018481d8143038a15e43b885ad16ee104c2df90550cea415c827c949209e2ad282bcb830c1e2a8282ac7710f5940fe3bc903ea0a7093c0e150518b5a4004826879b121630b43038949209f2b0c35f8ac6a09b28245568aaf14761254825cc331955400e8018ab8a07f409481f8615207641263ba8c20a08735743cc503fa04a40fc217801907760fa41bc903d00c240ec00a81430af21dd48215047a0020dfc823504380220aa45bb837f20021dc42d681c50c82410c34690479706182c5288aaf156a2ac4822c6c11e49410e3209010a0832e0c305503f80320f9c1f1861508f640ee81d903d8326062c2bc503b80222dac15081c2a073056c0a150378d12378a5c7c2c5171d40d65128a1d144e346450c503394160c945124bb197621da206fc11f0242058406f50318bde18a2817ca7d09ae) (q (ReplayFast.packedGroup 6 0xc1c04982eea1931d6c3d690b70b5a0e7c1dd864107ce439c8748679219143a62d6864121d60c8e8748543064543ae52c8ab315822b2452186c712d62e044b750e98646326469250e78b7e17042e18dcd0d3643961848e571e153736872800f1b9a31a418750e58e5a083c84350e3a0321da447488e716ce2ccc3cd87972196426c38a897d1579432686490e18ed223a44738b6716664374868879aa1bf0e2c52150d7a1a2296c1c58a44a1a343441c590d69d4b048c4838ea5023d437652d8abd1586291486dc71515dd435e86b8a50a1a3434451d50d792ee2952868ca3f1a3e25ba3adc39f0f5a42dc1dd864121a2436c21d842f087219dc34885e520321d443ad90d7042b0fa41bc80630af2056425b8181002a003c10a82590555436e85b83bb0c8237bc1f283e70af2018424081251e1e434c86c854312aa19e480c876911d223bc4738b67169220fc4598b33203a433c52d8abd11422b0a78bca5114aa3c5c2f4860aa1b315e42f2818120fd434e2958b68a1a319041dd90d3087610e433b86910bca406486890d79fee349a84dc38314a13fde28180d11932056484d8ff6a1a30fa41bc90d0a1ab0e0c52950d39bde0f94868c57900c23c3c18450cfa002181c68f909312fa1dfc66f8a54a19b0e0c52d501994b20e0c80c50cb87062952864ca5914860e2c80c50c1839a28b285bc58f1791426e03f8c20a12742dc3c28cc1199d0e7e3bc839ea0af415c3858709156d415e55c8715157d405e2e084b69ff71a0434683e49c070a8414d8280988329fc5608ac5151e31045644c05a02e380c53b8a7f14fa301453d4e03a02e3fec82b808f1582380c56250118c0e2bf45b388ff119e1d0c5638cc1157d3bbe51d831714452e665cc8caa9cff2b045368abb158a2a3c5648c6718ae346262dca2d148a0c544fb4bbd831e3c2a5a6ca3f0d8229021cfc775073d2d2e52c8c5d145515de5a68768873f15dc2b8839e934b2a0426b8a90873f269430a85770af60dfc1dd86412182005c00c83b507660f4c1ec8771219a0e7c33786891696316c8229097215e305c43b8cb516662c5c47e9035177a42c452a4c4189ae310262dd09b0a412d2e2bd837f072e0bbc60f82f3069e367405a85db8bb61e145618a8114de2a4455e8ac70e2a0fdc26b8ca71cd9176e47e88f7196a2ccc27b90c914f50e7e3b88615090a15ec1bf83bb0c82316c1cf869d1696176c1cb4b4ba1422d2c85e90cb177b317458eca2918ce289a2edc7330ee215ec1bf85210a52063c2aa830501fa176c0228b1d096e08b414d8db0873f15ec1dd86410ce639fc294818f177a3bbc1cf8b6b0c7d2ef61dd857b1cfe2ef46f14e7fa04242f48578173011e286a5dec37f1d8a14a41828e7f177a424a62dc57b218a16ac1cb82ef18b63b146684c5ba0d6316c47e8cb516c24042866d0c10aee1dc44d283d907a60ecc30a848507761904342866d0d02431c2bd85dd0a420dfc8508b4b217a2d54865ca81011e2a42864c49514f1431e2d58de3218b05a40b582f4a18315dc860858f0b3243143d7439f80fe0e7a862c577218226943409074a06b40d451450c3958629bc5488abd1a322b1a860c9a50c2a15dc2428bcf1bc21a0c3d590bf8b261ec285eca492056322284bca4902e6286a58ed0970ed223a458e8b491da2317483749a58eea269285dc18f031602cc03b50b796aa29425d5cbab087614825d5c48507d613e429049a5934a15c42bb49a58aee2eac2cc858f216e41c485b89a50aee12145d585990b1e0f9400c87af0d1e19d4737839b072e42e60c7830aa16f15dc5d590758b32163c3d649a58aee121470f8bab0b3613e4290859909fe163c03e82a9054a41d400b801907a218fc3d68397034e1ebc34780470246269283ac5771756163c242859907ca1eb4838c68d0f5d0e7e040839e913f413c44f50598d8e416457e897c97571dc45d5505794ee023c559501791562bf43e688ef20231da453f8c17151d2eae2bb848507d62f242bd837f0776190480881931756004c83885c10d1a19ec555904f202d2eae2d6857b06fe190482b868d0cf6400485b8ac720ea2eac55e50039416400c55650578102064c82b85d30b9d40461dd8577090a0de482f906717920fac2bd8641202242ec34686930cf642e285dc7ab0cee1a443a88019096e004c0c78efd072d40462bb848507d6417c1dd857b0c820aa4152863f20221a3434990b9a16e2ad45618ac71a22284a85bd04f06fe405e8009016a02315dc24283eb0876417c29083bb0af61904808906b95022a440478ac8a02315dc154905f054a18fc80083bb0af60dfc3209011209e405e3c088fd11ee30b45998607202d40462bb84850552417c152863f05360a841f583bb06fe190434890190af640443d681c50b2a01941408c5b11fa23dc6168b330f320ccc80a897d1419227e5b38b490f0241d22bbc7750aed222e77b82f490a72acc564906b157515de3bc85768037236c44f801b10a6222c83d90b598661252724c2b50e0e1b04724481d80262072859c541206d3f7652c8ac115922b147ee8a2aa14729a45068ab71516428c4f850b1892a294c1628357047a2fc2855d02f09ae42aa854c90b18622f9a831cac3148a2af46558a1296872d0c8318a1c968733240b98a55205628bc52989fd1686295a831ca29142e28545138a1b13f2) (ReplayFast.packedGroup 6 0x8565e482150bc94196031830720ab024c893401b8ee2006a6f6ca4f20ae42a46404bcf996a13ca00dc257179e37b400d504182e640de4fc8fe193ba0c7c50a4ded8b1e37b215fc5bf21b1006e00d8bcf04ae1a2433786810c821dd485982bf1c53418c7318173082f27e418c8a14857f095c3408689179e006c30a83e10eea0ddc1cf8503057e105c71487ae9cc727f45298a57142e29543858fe09c53434c082911e882f1a0433787330d0e40dc20b8e28857f0354065830700ca00e46e181c1057d38a628183e10d0e1a046e08de1187215e480b85c3061202b45c64de1984215d4448c07f0946224200dcbcf04ae1a1c33786810c2a0e7c6f08e290eea398c343866f0a06326406c801b2082172c2e48f6f082a149200dc6810d0e0f8461c801b0f5d30e6269807f094e41fa00dc3e10a06036403280d1193219bc34086870d12185432090650b5a415461c82ef070626241399057003624340e188d303de40248a28f970d8230645055145947e40a618c8a0c9c53095c30a8681179e1dd4610807f095a128c7148e6389fa0bca714c503193203640d285e50f5d378618482f309fa035c06887750f5e3784889911f021137863ba857500aa30842908e28979f095c3438615073e37845e7909d00c21dd481486890cde1a047318b43213214d42df90409cc71a0434386890cde19048a28307061207bc78785790b5a146c73151458d021a248a290410b7e42628a2c6810cde1a1c3448641060e0c240f78f0f0af216b4731d0451cc643848a1cf9721a941068208522a283135c5424f199e32285a824c8790c0d30e65238a531872295a72dd049145130e652589e1145e30e452a475b856a36da12bc77104ae1d6c30a86410f561a0c5e784ff0b1e396c554513f96422f7a791cf2316a9396e2bd858f1cb544f61f68b369cb71da44748b491556396c89b513b94b244e67988b54990f321c85e51378f0a0d4c5ed8a169a4b0d4c1ae8a168b7b03e478543238f0a1e0466786c116aa295a12bc7710eb619043ba82570f561a0c33686850b7a3494191912ea0c7418c61990dc86470c8c88f8f7a9f132ccc64090a686470c8c86f8f7b8ed223bc4598aa321463dec4c643238646437a692c5bd0eb61eac342868304ae18547c48d24a25f29645608a111576290c38a8cab18662bba7c4d09d07c601847c487aca25b44b451e8321141544b685187151891428e5068321147d3e262df857920723c3c5b485371f122844521831f13e9349632087750eb61eac33686850b7a428c6928d9994b22b045088abb14fe290c54782cb195617bc26b8d98a1471d6c3d5868307c640a630a91268b7b1d6c3ba82570b7a0e7c30a87ab0d0619b43429029223e2aa432087750eb61eac341866d0d0a16f41cf861504ae40a488f87690cda428a450c8a1149d40a681485bf1bc6443e6a68c1ea0530f8c030909d205215e47878529061e105404082128b7b1d6c3d5866d0d061dd41cf8641225a16f485087692147239c5998ebd954a3476897910e8b7b1904341866d214219041dd86830cda1a142ab90a30d0a19b434183bb0c82155c1bb85bd0c2a150c28180d50196347475e830703823e92851d0a1202616f244cc71516622e422dec76911de239c43288b3166638c48519133166e263438a849500660a3c89a83f50f2e05f43ef83f7113216f289ac383148d44ce1998a0aa027150c64c4c25a266404c3b48ac114da29fc54787150bde3092899c8e7166644c66c48796a25f1c54551512d8eb61eac34183e30cda1a143ba8615224e1904895cd27214144a63cd9125a24a432a893d06105dd449638a90d4a24712c420a5121a0ae239c599879914720e2c527511f8b7e14ac83f8c210956148288eca5317e2289288dcd01148144463608742930b26148888a54a233284488bc31914852cd62d68769166a25ca88aca55131a294a237ca5702e628a2133c6c11a02319c38487430e8205542378266a1c329540b98a26816302c401b4f5d9eba28a246bc86711ad095e3ad87ab0d0a19b43ba807f1842444c341841510fe190430a911504ae43842bc425780fa085c0a080770386095c1778d2721bd445603f8c2122260e7c18450a194b20e0c85051138322444a86fca5921be4282889c1890af144466098a56a21f3204527510d86ae2bbc50a510b81aa3eca884c383149d441e1a08175026944164118244a2072a8c5c88a6298372a2460d89ee848b0d1c1a1828b048944065188bdf147943fe53c8a7117be29723adc7710eb543f67e481d0a1f72ec40a98c88a1f3183c3a190f7856a282287ac2cb14853856165884c9c0302b401b48d59c0223541c58a5914a2295470a8a5691ab28ec51f8a431c2a2902435c00f11aa326c008886aa1e7050403b50f183c20bba877ca3b050e2902868cb8121a143b626b88c68eb71d6c3d54b77895e308248cc91916ee41942e185c100211d6e3ba875aa1d30e1451750e786ae0d1a4c8c525015a2642870c5c30f5943266198c809e3b40e417a4cc995222af45ef8a6e9733332478e4b8d86120c1c01b82091e151d6e3b8839f077619043ad85ad0f5a432421d86770d222e348708ab3158228445648a4315762e644be4b8d877616b48738ab315822b2455d897d0e2a2e32873d0b70b8616fc8738d27120e32640848308a1cf0fa403190611a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1204269906700fe020430a866f0d12096c1098307168515d615f83b50ef2005c0ac83d107aa15d43d74697a0723a0417845758a8230e42f242bf80321de4340868d0d1e41b433a868f0d020ed400c8779002e05641dd8641057e15d403e911304260c3c5e445758d1e15e481c8e8105e2378a15fc5410eb1099e3bc82bf1f261dd40a1839f04ce1eba1f4c6892131099e13389770b5a00641dd85bf07d215d4349867b200216b4320887f2006415c848890b18622fcc1834575a09e0eec32083eb0aea19f446a457580c61a640f5906105de15d21f4c26712ee005c1dd861507a61a2402385bf0b5a1904337807d2122242c61890c307d21a5c183830905e60bbc0f780e1016a0d3c88a838321591a5e66885d918450fa6861903502e6398a133c7af12ee0f441ec84e90b5a0eec32085570b7e226433e90910d2e0fa44858909121a30b45a488d304cd226682784e90b5a155c34c8b351132242c484890d185a2d244698b811586284c8668ab500e22b1a5c0c64104cf41cc6678905127e270c1338ab0966b16b42ba497792ee1eba4d6c4b50e6d25de2e085c300252356800908f212122668488f9b21811d463a8896f144d21fe80190511e32246414390528ea325bc6b18a0c857f050c3d08143073e3e4c00c83b50eea1d443bc86750d1e1a042d683bb0c820afc18383090426444c040907d219a422486990cb1702226215fc2bf12e51d463d381428d2f2b0c5378abd1522433438a89ad1889050e0a19068887744843b441439f261a5c1cf81430ee21dd41dd864108761a965548769155623a45b38aa512ee2a8221dc3b500321dd43bc85790766005c320861507b219b43428de304b601f4889821310fe0c3c7bd8d9884b73a0478e41439f26005c1da869702b21d6421d86971f26005c1da825b00321dd43bc83b3073e050c03f807d222621fc35286790ea2421c18482109133426c4bb90cc8d4b444c2bc81250ee20eec35247598eb217920a1c579024a1dc43bc83bb2072050c4948edf00be3ecc5fc86a50cf20c244aa46a58c82406444c83090ed223a44778b67169220fc45990cf2039096e7c983b50d2e1de42bc801707661854342825b0a52148488985371d0240e417a909484b70e7c7c9801700320ed434b87750ef218541e983d907ae19b434287710af2049432088d500fa04e4889825b0426019418790631b323e941a7876911d223bc4738b49107e22cc5998783214e0e0c1a28c8119be1a9451f48d58c823a0481c82f522551a5e3b887791f260e7c61287a9166a1dd42d683bb0c8217042e180130d2e3e6c6e68e128d2f19041dd877520021a5c87288d4966b1ea41e985ad0c8217042df85c30026435c3398f9b166a446286bc7750c821a74848890b16c243943b490de984b30943d64dcd8ed223a44738b671666435c3cd4c258b7e170c2e08f930ef21dd461285ad073e0eec32090e31b9a2cd48754c258b5a0e7c320861507a60f643368685223e30945548d27221e44b288fc5ad0b7e447c47387692141447e59990d2a1f32efc869d1290f2d384e5608ab3158a1afc70950d185320a02709cac115662b14709896ea1831e6c8598c1320a542de26b8bde959f0c7456750b3974228fa854c6c71549424682b8796a0ff304c3848cfaa0cb092c0e14c638d82318c680505fa182284a82ec709158d414e1c28a40a09b0e1451e5017917a1ac2806c35d1a013e4e3bc82149e3328ec1c2904c99a3153c668489995922af45488ac314de1da42f788989e2f25f443c8bfa9c532b046068a0c9bc32a245018a8b119228d26e1ca79140229ec4648a32991b0e145214c23984633424c2c70719c9095e8298010842b1dc412b8215130a19d43d74bf9a22604224c2c21504ae006c1cf89850d1e2fe46f149678102259a5fccffb0d1e018c1dd90610eea19041778093060e2f2615f8ebc971b2aac8068f2690d701e403d807710d5261610a87ae92332af455a8ac7142629141f3c70b00e50de61438a50857f418c4858c2d1862429c552897d1309085612b821500360e7c1dd8641216e15041bc867b0cea19f46f783e509021dd486c82bf0b5a17042e19091191a0f9c2bac6750eea413c33e86411f3625cc870890b185a3c5c4b7842f82e6288a1f3c5411c3a1dd486c85c10b8632342d6904f20ca034448c80790e0a2fe40e289731216243461688d30c1e43e4558437984ae1e9c12b82150a82387400d90b7077619041bc8def07ca1a6424090d9057e16b42e085c310d60f9c1f4c7752002417484d90cd21aa0a1c79343e781a201e48308f9286f30f9c12b8693087208542a08e1d003642dc1cf83e901aa033c0b085e50b82170c43580791b860de21f4c01b04ae1a4c1f38439042a150470e90b7073e0eec320877520be15d46f085e502260c2471443e784ae08542a08e1d01a2006c85b8c990d2610e4217839f077619043ba904f0e66400482b8de1202e43642d685c30f2e2e344858c2d1862429c303898486f3410478c4215842a095c00d83e70cf61a4c34683e900c20de45e4839f07761dd482fc6411c5219043ba8307061240040f78f0f0af216b4870914320b9085612b801b07ce1a3410a87ae930b28ec1c5904c842b095c00d83e70cf61a4c346843b20be419c1cf864107760fa4832806305821dd43999063042a16b482890d11309) (ReplayFast.packedGroup 6 0xc843d28aa4864319043b488e911ce2ccc56185ad141a19041908aa50a7e163c5c08758864323bc45989b516ce23845a48b390b5a251c4c589cb14f60eac1908337147e27c464e8b5d189237c45454c9d928e262c4e5837f0f2a35343138a8b093a31262dd8ae50f76176e2c48e910f090eae1e486db0c0d071e18b86411892282c55681c71d160eac3b88abc8757250c4c389c716ce2d24636897d19822fec0e5847302aa2efc64e41c7955a400432085570ed223a40e385db1579071e3638943138e2d9c5a488bd18da25f46608bfb04d2071c23981550fc2014c414886f07562c24359871d06a6090a1d5c49907553126320871519ca0ccc6cc8c48892f1e5c48488bd1692242c6168f2d18da25f45fd8b0908e609a40aa84971a920eaa6cccd990f4a281a6ccc99f1236284c3b48d6b91d223bc4738b67169222cc5998c6d12fa33045fd8b37136a1254134847302aa392a69dcb6716922412672c317066628225c0cff70a01176e3d28aa28a1b12740be87ee862f1dc43bc87750c820c5c55d8ac91582296438a85db158a2e043458c25142110e638a88fd11ee30c4599850d20610cfe484833f0871337e08184010075309664082b51e8224325c0c771062e1dd42ed877911aa19042ab869d19be30922edc779062e1dc43ba88d50c821a143418a110bb62aec3ba8ac10e2a1de452c90a11902242c618903103de30bc44fc33113e9176e564889f0bb50c8e0318fae862f1dc43bc88d5062e0c8c5c08cdf83ca187c8938ef2970319045c04bab86660cd44ed4b818ee21de43ba85570ed2415c5c088e911de239c5a488bd11662ccc70d8593190243345d589fc97030ccc50743238c821a145c087790eea1da489288e716660c8c8994b818d4a1de419989fc862f1dc43bc87750c82349c342868b062e2e0466f86bd20ae339469d8d638652286269dcf8b122133965638a291e622fc266fc68511aa190430f8227060e0dfc5df859299a332045244c879902285a642ca5715de2902638c8c11219315e3d28aa8988316242c387d8984b29b45608abb158a1c2c52c89d313263f7447e88f718622ccc0ac8d1921221e6470683f5071e1fba1accb49117a0d646804c2386a633925f9c54715ad21560f288550c3d03d607a8036979326dc4bc87ee876b2b1c38583b49757294c38589ab222a29540f985ef0d822cdc63386af19d2124c1d68469109e114a309c6130dd23bca5d3c0d305ed2e362f886268927124c24e88d118622cda21ac529086a148a5c0ca4714a6295c52a8a171726292c19789e11d8a293a18bc3170ed2415c47488e716922ccc86e910d15de446c51f4317942e0c5c51749778f8a21d44bb4b4386ae0b141a04977884a109c23684be9253163c809435986b20d6c19e8d6b1a6d227e897876911d223bc4738b61169222cc59990a7113e24a455b8a3d05960e2c1a9823d0f0524a68518cab0e2a2cdc4c684951246269c5188c4507ea0fc41c78a351a9e0b4c70384dd11320cdc75689de91ab184400d489f9416283486d89fa8d4b3e2c3b445db942228ac1898a428b571e6c3cb90530e1641322c9d0570f3115ce53783f7152115c61ca8393002115565998aa3092a2a9221dcba70f3110e65a48d0087d7003c6d84099813203121f4c58f0a010e860f3888a873f1c546424323892a08561998a0c82b32aec59b8ac08287050c242801b02b219d421c85990b1e1eba0acc01b028605642cc8485042a0fac33b90be842b050c0ac8593003619b43d84159803605640a184850af60eec32087750ef215cc10a83b306462eac1cf43238af60eec320866d07b20c8c1d985210a5219b41ec86730c2a12142bd864107420fa486285370b550fa61d98d3a876b43343cc43a1a04241142378c7121c10e7e1cf858f0d490e7e1dd864107d619dc602432392ee310200dc7710ae2050c242801b06460ed41dd86410ef21dd42bd904f2002415c44f89090f32433484d90cb20220e8478b43238776006c2b88775028615ec242815907d6409c3bc864112ee406212dc35d1455006e3b8843b0d12050c2428571076a1de400d83d30766006430a8159073e0eec2aa877504b616541f4425b8c8215ec46a806504b60bbc1a7830703de0bcc05a85db20ae433486a90cb0646315c818425b86ee2d0c183825b04252356831832320ae23f447b8c311f11155679985ab07d305a40b582f707d110ee3b8877900360f4c1d980190ae205640a1857b077619043ba88d5125214a429085dd1552155421d48d58eea15c43bc801b07a618540ac81430c821a141dd857b11aa0ecc29085dd090a431a59aca0315122a2c51a81f5206125de643906a925339fc8359057227242f246ad06b190e428244cca0103ea28ca2b8c5710286163c2cc8159090a0eec320889911aa387c7d187750ef208541e88b8c91ab0f647c948998ae2050c2c784ff090a1a043478ffb003223ec6f145758bce2e422b8d075028510e6337867b07d50ed6340868d07d50afe5078ab9148207d480442679e46293a12dc29f21a105662b88143873e3e4c00b8019076a0ecc0a187750ee2099c2bc8779057e15d40ac825b087219ec43f4439925201fc03e91130e6e10e433e887fa08e2a8221cc69906123a6212dc3b5002e190430a866f0d120fa412d9113061237b20acc7790af205647388f330872)) (q (ReplayFast.packedGroup 6 0xb2c51c4b17878e0bc417780b5038a2df24bec1bd00711d567108a0283eb07d47a341b582b21e9c55181590ed61a04800868d0c8206d452d8ac314de4204640890b18622cdc5c883ed0a422a420dac755028605643d3876b0d0206d4280857b212623dc59988a191422a921fecd3b115e24244c683fd092924a66ce8c1e836b0564340868d12524004347873d0c82400c73f88f7166612fc0da8a69226a12520dac1b5154912fe557909b092906d61e386c70e2a25f478f88a3115600cc1f683f507e22c5c58288670a42263458486b10a7a06d4503893b149e12fc4f5500394ea298c55083c7154a1b1c38a8bef1509359e59c9003182d24a65408a4914f629dc80986c71e7112fe6b3892908ca21c425f4db39b663962801d00309e50cb64ff8a6914ba291c51884d7065a32aa809c71514f54046509900986322912801c1530b1938b616583531d1e0e047164d6f9ade2a3a7fdca5314ae29543838ff794ae30644fe4fe9895e11827d7ca410632283a7d2c37121e13e4e18e8a3e993b09ec0ae806488e711cc64e4f8b858a381a7c4c1a30bc926062f789809ef706140c781209eeb1b447474f618f021e141a98f109c2b40bc70a8a409e83298c5428aa3216e29d243cc36710f13cc64e38497135d3c761fc87bc9e2f141c47d82f303b6165a76fcaeb14413a668548aa09d172d245558e7f949e2a848548e8e9c972ad458a8a809c53298c1e38aa0922703dc01b470f96aa293a142c8b311a61c3c48982850e851f9e2f38b130fce181a70dcc3311bd09de13d8277045937c62f38bf49ad732045d78a2e99d30ca45124c0b8a9a034c0d18d0a82b31dc40ac4bf39aa230bc6a685c90b962daa44bcf750b2d006e5e180d717e6006c2cb458d80a6225c2c6415982b21eaa0b0c16102c60bc25ffca7d050e2a025feca8d050e2a425e1c5471931006e7ba801a9253356c7f487b490f3092c0ed8fa48fab0b143f8479596ce2e023acc4d71465143600a80dc89ef208c728431793660f1c71841598ee205620d6ca4f058a28820acc3170c82155c0d6877509ee2acc0ac8ac889ef19040d687750ef243e224ec2690f05125e0468087136e0fdc213433d9212262217ecc0b0ebe0252140c2e309e506b618b81ad15661dd46f841c798f221e41e241ad862e071c348821b0c82155c3ba9001035a270c4c18aad202a2994557876911d223bc47388bd11662ccc4c68b37092a0a3c24e8ce907e205f463a884f164e2ff40da82fd03f506b63ba83172002071c348821b0c82155c0d6899713ae2af45618a6f21021da447488ef11ce2d9c45e88b31666263459b8495051e127467483f102fa31d4412884f164e2ff40da81fb0716394436582610c1106b60d68775062e071c32082810ed10ba61b390f0850340043aa88e916ce2e045a486410ef20a0417484970d8e44744748b670d8e3b745a48bfb11ce2ccc45e87151ad61254358833d13550ba62cb88e916922d9c32089050a0e035c7ce42818c821a444748b6717021de44738b33117a2d245b082b905d2125c3638c6d17f607141a7828104721ac47a987952161125e1948a2685d323a45a481e105d22fec1a782ee85d3392c5348ab711de22cc494858f008a14042958a8b07ee2ffc5b941ad8eea0c5c0e386910c82155c0d689c313062ab480a8a65155e1da447788e711662ccc4c68b37188a14320d6c3170eea40040e386910c82155c3bc876911d223bc47382e916ce22cc5998953132e275c55e8ac314de2a0452d8497131a2cdc24a8bc3078e229436581ac85d3400410d873d11d223bc7148b671692219417482d711d22d245b38e292002086c27b8c6d17f63304134875889ef23a45b38e29200229a45e18be904d6386a174c2e90faa29a45138be9078a13da725caa3154a24ec4df8d6a8fab1b1c76e8be9135e35ac53341ad851e06b424e8e4b0faa36e270dc2d72002086c4748e1b0eb238a653c8a7b136624bc6b5475991d22d9c3ac8edd17d226bc5338d6b14d11d662c488e916ce0eac4738b3311de22cc41f86c70efe272c4a38ab714d229543ec87dd0eb226d458a8823102a15740e882d10681386e5a490928fab360c87d450d892a0a3c28644f78d8e1b6c4e5894714d229ec1e38589065e1eec214c7d510e6007421442e996ce2ce45a48cc10f0a29a453d8a27162a0f1c17484f69c270f143ec49d1838a27426f9c0c905e5315e0bb87ee892f2af45378f611501071e0e38c57038e1dd46f9415995762b0438a89d3129e125c3cb8c3302b137ce18b8ab31be32b2456086c715761c5479c877914b100961c380249b9b1c7c1fd86269b6707bc1834db1872a0e4c1f548e191c221e44b14d99801e36ca6a4c4910c4d122e265848a99cb07cc3908912993b11dc3034c4996922d9c36d8df31f0530ee01980310c551d662f388e916ce0eac4738b3311de22cc4da8b2b16922ce43ca817d1226189c018849d18921fba0e3c775038d1a6e1c3879886430e0c3bc8a5080b70d9402d41c7862e1a6c3209001038e2abc19087591c5223a45b38b81154a0fa629f83e8970319041dd8c3b00351d665068ab7155e40043b488e716661d644c4877314a9275613889d48eb31da44738b3314f62b0c3cd87970e422e244a3898b139623a45b38b4911c20eac012c08500490c860e38ab7062e2abc69390010d36) (q (ReplayFast.packedGroup 6 0x18620bdc3f709ae20cc5ce880905d642dc28985f10be602f40bd89bc9043208446c4d1d83be2c32621ca4f00aa329c02a82891b3a29d477f8c430eea3df45528efd127625fc4df8a850bde1c5468e80e109ae3ce489c890b1212213436786cd0b122e7416882d30fba3c742894eff93d6394e18d8a389c4b17bc708c7751549367602a8ca7193b27ac1938a2090730c9c4f84289993a0a2441c8f3307da2ad455e8a5b0f4e237e56384352192237a41cc28915022af455a8c9d00aa155c3d38ac70c86398c41c486d8eea2522144c289193a14d471242899b3a3274708886d155a2ac454384d71c4a152c532864d07ee0a22436cd9d10da0de4529486d9c223674729886d15722a2453386d106a6135c32c83c713b23a3c2c4858711fa23dc6168b33107a35e4303876118f643547068f25068216ec1308d5690db394c6ce877510d939b62a7876c9cc7152c3b64e53993a152c712c0550ed938564f9831b148138466ce8ded97fe29e26cec7a71939359e0c181a48c0b181417545f99b7617e41a14ca78aa21db25ffcbff14ed32765558aa30eea22845d28e7e990b135c4c48d331211037606e82f105e6418464e4c4584f6019206ec0af02b6037261cc343101205dc26b87ee916f179c1e388b691932a845038aa5119228e25f7ca87143a280c61e8a8a9793288c35f8a26966b288c67089f880ab1dc402a492b82063bf2494c7a31bc522de71284ee911b0f1c59e44939772298a038c6bf00e10fa63d083e78f462a9a0dacaa1140e0f9c51c4055836a056402a849311aa02ac55141b5836a015424981591546163c2a080ab07d237bc0a184870ed730e486c44bf8d1205ca249c1b500aa2af45298ab902b219043ba8ab720ae1b0425f8689092512fe0ac805514a62af43ba8ab714f2190455684bf0d26299c1e39058897f015452981b515722af43ba8ab720ae1b0432084939846282a0fac3130656277a02ac15903ea1a2402a81b5208a01540ac81f50d1206d432087751cc611bc82b90e102e61b0461189f886b3235c21341f582b20d640fa43e987d2050c3ba86fa83eb124c0ac876b0d2606d432085570eea400482781f51e660fb425f8ab5150229bc21a8f1e897f0de474788fd11ee30b459984bf050e181c53e83c714d507d60fa837910db413c82b886d155e2ac4532888d150d21b65fe828717fe29ac8038f1e8ed701540da846f208a1dac1bc483992a6275c5638ab514de2a4421a8bee8ed70a1c2174493836a2aac6b38aa0886b1c2c56343f58e162ac20fac95313ae2b1c55a8a8114de2a443858bee80ab056402a83f5036a23540fa43f582b201541acc1b50eea1bec0a181f58f5e02ae2c785410a0101560ac81f50d1219043ba805520c601540da815903ea1a2434380ab1b3a24a462181e71dfa040c1ac8aaa80ab02ac3ba815903ea1a240da864100aa415c6f68f3307da0fd48a286c1188e22cc618890d11a232047fd43f5957e283c520904b190901560ac80ab03ea1a2434381b51b3a24a462181e71dfa040c02a83599b3a14d47fe8fbd1f820bc2196c43918cd015632081b502b207d434386890eea02ac5538d9d18863bf40818aa50d8210e43c18781069e15ec17880dd02b615e402a876b0a4102ae3ba815903ea1a2434381b50c8202ac5638a81152229bc56190c309ae0fdc45a880b0a26038421a901081571dd40ac81f50d121a1c46a81b50c82155c055835914be29a42f7832c86b3415c1ac83f514aa27f477f86c1186223447fb43f5a0ae0d641fa883915162cd46198492907322348a243f58d8245121acca57157e17bc70a40aba0ae20e4055892b12e226bc52e8a4714be29a426b85ef0d820cfc3cc889b06fe0d6418388af1ae902ae41c9057015622dc525893312f229c45018a8b0bde124c4858909121a0cfc61888bd11a6137426d8b3703e226046e487bd07ea21b422944938f2e1e647068493071e2f2245bc3f71e72295481585ef1cda36cc1bf8ca6911b17bc68c88af11662d2445e890d1a02384435840aba0ae1af436c86c10dae187c52a89471316272c5068a7b1516077c85583f718f63bf40708513111222345ce88b3121607c45c887990ec217c40558db89073415c5468abf205e29ac8038c450bde36cc457837f194e213221ac30b061207bc1bf90b515f10ff62a780d303463fca0fac1b502b20ff47298ac7156a2a0438581f50d2629bc3ba904f1e3e0fb47998aaa83eb394c55a85e7036a2b1c1fe870b14b60564320869914261dd429c8435209e148407083ed1e1222bc45b8b67107218240e2892903ea2912729c1b506f2394c558870b036a1dd4801d04f1e713c9e70088fa9ca706d41bc8775209e0a1c55f87151e71359e1438aa687fb0ff45408a91156a06d456389d712a6056432085570e162fbc537869314261dd48278ac3219a01c25f7c4d7078e15d45f788af0daa1b4c6b343fd836a1dd4827837907fa405479c43fd8eea06d40ac864107fa1a4c1438bff14d60f1c79343fd836a1dd472981b50c820ff2144cc7d18f616ec3858a511386260c49f909b06a63ce46409139194e1b6436b890b12121624618883f0fb218b414483409b670c240708db29ca70a1c7d74e15941e290470a8e529d4b0c645204c01838a30021bcc37914ad0ff614383fd157d06d63ba81b49c43035c2a48ea496fb) (ReplayFast.packedGroup 6 0x282c3338a66a13f2b0c5168ac7187a284a249caa1154a29d42498aa6a1332a941c29092a12b0e4c72b5093a16a2cda847c311063227e2844ca39210f0c445104bc9979228a2840cc4f0b5541f614e8234978303f45e0507b96d60c2a83ac03700720c2a58bc5e70c8e2c5a836c37f0f3941ae65a8bec9d4332d440484ef059e0b347504985955a282455a8aaf0c9e2612834c2cf0f79416653b8a7d14f601c45005051955a2ac4504864f1e31411e1ca80ff061103ce06480f3016540fe3778b868dff018402f86fe9f83017c0f38b0e9c4b3bdc77c82f103ce034c0324b8d87f22e326d9c7a1155534c653486551419329e39e87ae993700cc01780311cb132162a88b5e827b1d9c3bc813c97fb2ff45434bffa1de291226ec2890b5a13745258a53149217e43d38a570e161e5c4858b9d216e23e45234b7d863227f22fcc7a314a6296c3d3837889bb17e43d184dd157a1e9c3ba8fc089bb0a242d684dd0bde1e9c4c4890b12122e745a488f9190a2df485b8bfe990b23e43af8a7114fa31f452e44dd851216b43d38989121624245ce8c31169223e426e8b7d216e2a4454683531a022ffe3ba8a8a96fb29ac53783531a021dd453444dd94e229f426e8a5c9263153c68b48f98a962392441c6891ef917e62fc88830f462af2441caad051216b479286d10fd71e9c55c45f98f4617e454387a717f917e62fc8775200117e62fc84d7051216b43d38989121624345ce880911a642dc16982d10fd6254c4cb8ab514de2b1c21a88df0c86152c1fd83f916be1ee45098873056a33843a486d3007d1fae4c4890916920d4c3ba90728bf31e8c3d38bfe8b830b2c69844a78d163df209ec13d155108660f28cef046e08cc14c8218827b2a8c7128aa3149e04f453a87710f5e0a243d0896719a616b451085c10612064478584a7096a2aac1848307150a135c2fc8a6307ee36cc32086470eda2a842a98cef022a3dcc10945f989ae0384346876d0aa214446458885037a2d241098e8f0446220a2e0c5ad0b8117663468ca68b832a145be905089b7190c67088ad186904f681f90470b5a416426d8761027a294c2f385f10be61e8c52d8a491356249c4b687a714ae1c2c3cb890b121220cc5a4835d15d602145ed836308ee205209ec7a30ec217042e185ad0aae17e409e8943138e326c55e828321aa3c8c792879b0b0e16244848b49107e36ec5a187e11052328a09ec5570b5a17e42f7813d0eea432c5458a690f36106659090b6827b155c2d685f905ae0ddc3b085c10a961e9c4c48173121624243498833169220fc2ec85d30bae1fac09e83271bca27da09ec3571d1e1af430c861b07ba10641e981c503c6076422382eb00ca00d405a813d02d91fae2f985f10bce1d8416b8ab52136270c4c1893f156224c41ab805b1b76161c40a44dba08e16b426d8a791512321452944dba08e41642e085c30b5a136c525902b10a229242ab87a30fd5137638584dc8fd70a0c4d5892712da296c8348a4707ee42dc47c8d97110a2e7416382c91672242c04a879b19da0e243e28ae510de1ee422b83bd0fd541a652d854b0f4e23941bc44dba0b21e8c26d44dd8c9a2e4226dd0470b5a0b142ab85f9190a26dc499897915223c8c1c183510b0e16244c4890b121220cc4048b49107e137426d84eb1b760d0417587dd035e1ef22fcc2c5136624bc54083511e460e0c792898908ee24245a4883f0bf1416682c8e251545419e3b887ae897b12f45075063974a25aa82cd059208d120e24184d4a0b3293c2d682c514ea2a14828c4d71012242c4c4504b92123202687c54d099e343a40ac7d90fba1ed440a80bd05d60c940e95047851240fe52c82d707061dd484f41cf8daa073c589433f8d820cfa778cdf51de130963848c249257005449545758c8e15d27ddc64f20f53e9e26c8fa69b2f0fec6cb42858c860a120b4c1691f753fce6f28ff2936b19144da4ce58c92339238cc5ef0e3136061078d80a0730b148734f7f89123dfa6bec20f1af916662cc850084ff12c481f402b84fe00aa813c09b0489357e732913685131dc41444c2b870632046af8c2a8f231e4468380089837306c51e4cdf8a72148c66f852099f3450453a47ff99f229c2144c0550ffe0a247fec5350ed9236646c86550c9a283a46cca6b0c9e27fa144caab00aa0a243ff8d1b1ffa1dd43b6853d149e2a8c552871522723ce42bd86bd01ba236280cca39202b0c645034ffd8ffe01547fdc76d0a7a32727dec9e514660c7c5004bf789c62fda677c1df1de920e624286188fff01543ff883914b62af43d384351902242c618876d0a961dd486148398ffe0a2402a88390f4e39b43b680dd0a9617742bc909d0eea0c8c67786189e3b152c5af48398ffe015473688391da327841938a16907301543ff8f1d0eea3ef476888392156415c79c4839858a3f0482b8c810eda24242a78e0710713b465148ed11e3e289a7e0cab71572415c78f4fbd94f229f453d90131e3f1b0479c4f1d8f4e1ffa784cc43142a367619389de98870c4418d89dc937b28bc450c31b13c11ffe5558aa3149e015462187751b3a0be43b68553021e29d449d89bf150a298c55284d711420fdc38a89bd12163ce489c82d3173a1b343678589216e144c3e185bb0ffe03ba6cec77514ea2a1451c84d7059626f64508aa51c0e242246cc579213a)))) (q (q (ReplayFast.packedGroup 6 0x40520c0c68f0ed9058e0b18181034d166601d8b468a631e2c30d42bda38e3dba01dc7a30a5e1a4c33e803b0a620af407e8d53178a38ec25889450b32061c2e68dd9073208a418642bd8f46422206dc57b1dd500ee01d878d1dd500ee33e86930d1238ec8e180db007633543c990f0807714bc349867d1c76040c082803b0a421e8c66380d9057a00248788064857b121c1ea81430ee641d42e689c90102334a01dc3b3171600ec04089c90ee60e6a06dc6930cfa38ec34491c302060af47d18e1f00c2168c06d8cc6857b14bc34486930ee219f471d91c3020a19043d187a10b5a173404082bd0f1a140a15ec103008a036c030805f07ca0af400c877303da08b40f7876f200a415c5518f9721961e7271dc52f1c762c428e1c52f2386471e03f8191238b2e2c7d151c39ede041c28180170b460f927ecc5051fb202b400b91c19622448c292512b8a9244aa03ac6d300e946fe0f3806493830064132c1bd1f21087658987431382099410e90fca37b3c1c5554437886e011a7d6c5c51f5917d674185f50dbd46ee17f82c70dbe46e62fb884ca36f397406b8793001246d61ed8508a36719f489251b1980213ca8d7cc1918aa32028d6c42d07c6104c27e8e5ea35712ac230485d8f8a217426b8d710a1e331400183fe8887100c1e98442970f01945a88b86966319146078b3116e52be65628abb15f22b027f6c4d909ae2a0a63cc1d703fe08ca16fc4031fd907265b38c6d039231e45a485e919822fec23982df06ca21343ee8d591b692bde04e815115ed46a606c876d05e60bc430a816b0a113e0606c85491f02048a43ac03f03a2206640c8874a34f462c53f51a59d1e308c47e8a0d141227fc6168bb899eb079c30d4811898633d20b8c6731c9d052e0b8814b1021468e467874a9d2b1b3436787dc8daf1b5c74a51a18bd239928cfc013224d0c0e0708302a33b202c289519b8de21d728ccc66d0c6d3bc65c58618988337d46208ef0838307041085197826a0d1a8cac3291441464e5518c0f15411e460f2879105dd09c61388254a3230acc36287429a6b081c69a518f81f20c22767c033005e3b3c4bc5175806600bc60e89788ccb198c33289fe9c6b256c56291751561256e4ad8e35142146368a88ac522a72ac432e8a6aa2a3454c8a88a6ca31729b41e38ab29c5338a453a5189949e2aac51c8aa515421b1c71651538cae454a8c3c66f219146160178cc4a3070c7451c5181a2aa299c8bfc65d15593abe33f8eaea2fb29ac5f48ab0a2bb45745338663157130466088a74a2f71bf47f85179808208628bbc0411ccd45d632f8a0ea2e7284c3688a0e96eb2ad45ba8abc9e9f41dc7a74f998d163e628b8c67120f545be0ef861e960f2c1c584516d958617a455a516b88060ee28b4ca290cae288a8b3c043088545965138a291a0228b28b1ca850aea2a828b0c7630685457e14b875ca2bb192c3288a6aa2b70ae40f08236a2b30cd44f5515783ba186a8aac6450ca2299213ec2b9046e09f43ae447f8956308430c86ff08fd454e3318a64a2a31964559514f958e3064509514d8c22050a8a5ca31063227fa8a4cac115661b1c56451478cba197c4ff5145880610fa8a1c3b70c6d45061038fc2a26f0c944ed502597ee1f624c2d025130944be45690bca25b196c571507d98d2391c83e512b8196141244bc5491932035c44b854915ae050c3b651298d822a92771c7311dc5449e20990c8a24b081c890ce5519c5447e3848a8b13b229a288eca4714ae199c4fe511b89560edc86451198cfa081c05d863b1606338a7dccfb911f544562ea876ca2271af430c904e98233044542510f82c2069a5e9cbd30021313e6278796a21b1af46b250f9870a2912877c4b1096a18da14ec29d053218e2875c29f054618e284fd09f15692fbe5f78a8ca1cf27cc1958a0ea19f433c53e50e588223cca86bcc6d21ad43868708a44a1c729ac3848a68a1c30e1485a50dfa1922dac5818638a1bb0aa439b50db8e121afc2f48c718d5e31c43cc50d9807200ec31d50d79af229a2868c63b0c6e0a9c39b50cf8e1229ea864c63b1c8e18da255c4af095618da6cec639096618ea621cc431b39431e78590a0851304f426e85bf0ef20a22862d0ad13ed43061438073141d42fe2f786b0a17b193c60c4fbb957a2b1c5098a4515862ebc6198fbaa16b2ad45638a1300e22b0a763c64f1d8d42ce679879aa16300645ea44dd827a1de426e447fa0f6186423f80648eb31d6451a4bfd97fa2a22856c9ef13e60a1c4f650a78c9a424a83dc61d04fa18625d7d057175d404e5ff8a3c930b413c4c28ab09e7b28945168f3d14453fee8098a789d17251c4c589cb0fb5392e49f898313861f6a2e4c53916bd0ade07e907b1a99086615b8203046904f62e490190b92419c7fd87a1027a1de414485ad0d1e1db48568539008a08644b98775183f3a2c4844bf3957a2ad42f390a68b93419c7fd87a1027a1de414485cb0b9216b48588775216640045f98c1f038a428428d876d0c821a34869890b121230b45a48e7f1c96298a859c68119de1db428d8efca1631a3c3b6851b214142b63478ba29ff7419c09e8de30d1e3fea5f9c53d17e5370e6e18a76a1571b1c51350a9820a3c2a853c64716294136853904d0f35429e67690b2a1471a2410c50a186162dac1844c6998d23f0a46cc8d91572) (ReplayFast.packedGroup 6 0x2f6a2e7c51f0322432223ac52f1f02035c74241859bb235340c2910e889f196453983c7153e46f47a243cd9a7a3db431d43bd9afe363407d8fca85c332a420782070ce6367469a8f6721b233747b290a882a3113c38b86ae80072d2459c84d91d661e04277826d02a211d43ec87c300a61fdc42b88c5077a000c06282e10b9e17d44264003800602742ff83cc877b2ce426c84ef08ea210c1e383bd0dbe173c062809d013621343538fa68b9f2ce427784751b3646ec3da451b998e14141f085a688d745340554267890a169a08ac5411c3903ce02f85a6815b23dc5998972807302b43d381010cea37e43d080f3022a099c2d68aab14ea1c3c52788fd11ee0d4c65a8b33107a11ac2ab851b150a304460b80b5190238a438288f31dfe0bcc06e82f104f63ddc892857911f6005401c451b996a0e0c53a89bf12fe14e4781875f0ec632045ae8341051a30e2235ca751a462a4c29c84d91e05099e08a80f30f4237e43d387791a4614e4555846b14e9045607987a714ea04543d08df9015a1e9c5558bcb04ce11ae3d38101154203cc05687790eee2a4c55284d919822de478141158f421e9c55581010f4e02b4079811511e6142c49d897f137e2a8453a8cf91c523c8c60b8a4f10ee32d43bc8b33105a2c9447e8a930f3615a43c08e6108d6009208ac50b02021e840798675015a1e9c08a8aab147229d47918a4f0896146c47e8cb5173a30446b880b501c22d1447d451b8f4e040455080ad1db113ee7c38f0a8897083413fce55060d045628589eb19f233dc5d040f38f4e268477f80f31bf214bc47a86750f4202b43d38101022a348c13f8a0715422aac5428a63152619847918a4f0896221469d8e468897137c483800d0a1e03841f6830910960e5483a88fb223613f41dc427f9a4628e45508e87155504566fc89a10cea1e9c080844b04fe1cac396851b0032004c483852f11f613ec08a89548a3723d4297890721b23e44106895484ff241c29788f50a3618e431b897d04fe104c177807f05e61de474084fb0af1146e29780190c6e18e41d9840d0a36173c4838f1709f61de434b85788a37241c297807d0422045427d8f16889737e429788f50cea112c041d1430956020a225c10108961e843d387050e4a1de428d40398c7218dc10683b7007104565fc903d061102b6056811513421e9c2e5ca0709430cc44f54115894203ce33a9124815b12843d086750f4e04040569125237a1de43b685cb022a0c2c18480f3041e41e22e5c8f30eda14f417989c111f503ce8de87790af60c2c184820f041a334c1cd857901e61dd42258039076e18dc382851b95562a945508b071cfd02b63d384a10f4246f43bc86750eda040489280ad0d66146c2e58d81061502b633a87a70af612843d091bd0ef2037489281010af21dd425580ad061608347dc80172356018c82a40ad820219d40568bd3041a063c18340ad91f602b47dc46b392ce334c1838309041a3c9c00b895e89431e9c08086750eda1e847f38ba30a5e46f451c8779149e36cc25090630eea39fa250caa1237a1de452785570a1615ec2d680dd0af21dd42258aa51cfe17a436388ff11822c2435984a1047e25fc4df8c57231136ce3d38db29fcf1e843d38aab0cea1db47f3854902021e9c55087a1237a1de45278a39059633e43ba8aa5234239fa7f3c7a71dfd3f1e00c8f909e0729d471484ee9db333047234e879e461f4452786c71c8f1ddc5524d1f863228e2673c5b11bb5327e7818a4498c328cc53887ff14e600345908798885b10b47f68a7096ef0e0c874479d9a3e29123c6ca95153e1b1c54c474d9d6213cc268ca6f078e2ad20d4c3c70f6d042e1c28a368203040433a8cee820319d408080170f4e06a4085876d224a134469e8f5b1db2103c1d9840d041e154c0238619233e067437e44d18f4e04043a68b768217040408587a70f1a28e2085c67523321e74085442d9fda339a0d4c1010cea3f0469c83d900ca18640a0c0d90a0e00ac178410b9d0e4662080c1010cea4364441810b00fe01f40a0900501fe084431c863b0e9a104c30c842d0ed90506085807d00fe1e84080867521b2220c7e086fd00ca18641ee847b0826358431d8211208e05043bd410b820219d486c88831f8206a4268810b0dfa019430c83dd210a327c04082ba89a318e46ce872d001d06a68cc872b230d042e33a90d9020218d406680610f42220c33a8fc1191e0bc477b815d1eee02cc0d48de5178e042c1528f9a8353104c13f8081095615e415d877b0dc2327a080c67521b22eec0d481012192003c7238409053a134437e80cd1bf21474178815d016513463ae87a709a1040633a8bbb11063f0403e81010576318428c90051b7e13447e341a98cea436431c863b0e0a1cb47e281010616146480286fd1fce06a2802c137214914662e385350a4506a633a861908122e8c3d08df9020214bc28c83e300c206a40ca813f01b93f9e080837f072e0e640c987730ef2148c29a91bd14ea2aac54984d911e21e62630c1010c6a084480a8fe696ef1c9433a861916ee1cb43958e4f1f820ecc1e983d7002618ec023806504221db40b0900518c22f34082901583260c22802c0f92009067607c819d200b034c08c4c8389fa42ea630cc6107a6154a0a0c0ff02820c24059903d019a1214032479d8e9a393a3c6c3b31906)) (q (ReplayFast.packedGroup 6 0x1de449e80131886419c01c8771177612ac5cc493d895e0a246218289095e24f460f867d0ef21dc483380391abe16b44b98909169239fc51c916d14b626942e04d5f80fe18dc20983b71733462409285790af62e645528aa10bd22aac67c8d5e983f0a243bc87710e0a3cdc3d391b3183d24f629e80fb1279307e60f8d6a9e6f12bc14490671887153c75145cf8b9e2db2257c289095e46cc62187a72111316e18d8a4498874464257877118b61de488c8771209e310c5bb8f371379310e25791191886364288cc2890cfa44645b7807f00fa1cda257d1d10ee20a2401c87af05123a8c33e80390ef21dc42ea854b0bba011479a8077095e03742bc44af88b212ba8e8c2891d4619f401c87790ee2005c8e885d50a96177429a80dd0af212ac20990d0a3a31dc48d5c289228700e43d7511b8a96011285ecea7154912be257914323553fa62078636895f12bc39b8fe900fa446a1bac16704f60bb41ba4caf9e0e32ba7acd1d113ed1d6e5148f5913f21d6c5114e7591a642f236cc6d906be39d289bd1d3226e27728e9c327066227e28e8ca2d0656284a8e7c6890f462e8c4418c9ca08f1a245d19047214547362d88a04a3972a5c26c8a78a3932a5426c8a76a38727fc5018bdf1415406e1c18a4c9b2b28344ff901b140502ce059807681ff3654511403781fe00da6ebca890b622a5a415c82b1529173e29c867b0812375c25a85cea37f1e8c52746ad8d5a23428ddc33113d940fe341903ea3432d2442187850ad60d3c092834ca33f28343638a08a33b1fc44518877162a0b9c27951538be621340db862a92cf259c4f2515194ae2a6c546914d8b62262289dca0f13fa3b0c506513594d629a489a8ea6a243334c1cd85e500fe134a887c67121a138162478e04a1d3039c4d04e7d808a09e60f28171046e09e473e50b9a1721db273ec1e51cf9347600c8d1ca1b30f5c0324ff984ea0aea67ac0cd00ed1be637c8cf4885710ac7fc50c98cce3062863c54f191d42e629a87aea163152c29a8a5d12fa29c226ad1bf05dd12a6221840309aa12a469e50a98cfa2e8a852c687170d1d968ce8764a0fb081c33c9120a0e315147b44b7fa0e21db2394cd9d0c763e4484290b08e4f1c9c3948012845335346178b7f045138be7178780a0f319fc6a4c76d0a961eba386c6430e1a35243a04c538f3226a4484857f16922a6c6298a94a0eb287c50a8a1d143616c42bf87d09e6f3cdc3cc4d158e5e3452831c0d502d6140a82dc54901ae047a5ffc41121de3e8a5f1d023061108760db86430bce15f42c081cf1cd22f8c30541cf8c86073c36a821c97c706dc16d90fc85c73a8c26c8659078e086c39e85fb0f462ff44a989d7132e27dc55e870b0bce2ffc4858c2d18622024303860b16ea06c436a86d307e20b8c2c0807517c643f2171c3c70bf60b8c82d8f3c97ff1e5c3cc85ad070a35445ff505b985a32d43058c01980213d282aca6b14de29941438a66a08f172402242e3985a32d44048b1505c613d281ecb21126940563858ebea00b057c03242618a823c6c2818da1019f033c03b41319c1a2d747538343068205dc130813115c93f9e143900716e51e2e3d386b78eee424228ec2f305e223ec0ed837a8873186435e8cef03ca347c77e876d021201dc29a85390a5e147414483b90f161adc21c4cad995a30fa21cca071546298c53a8a9315562a9432a8439187d347e77e807d031e084c18344a19a3e106c10d8047030a128275bc4d91d6213bc04a80bf01723ada7e5c721071a1e627e1c77502521aea7dfcfc300fa41f27dcc3df1f313db689d8ac89ecf004c10582510e620aaa7b2c40f1e4f14842e285ce95b70f9456d80768497018c1258ef70699173e29285cf0a413c6e7b58fbe9e2f171c29181830bc93c2e30d861903ce0f840324ee181b216842814edd8e1227c276cd0ef21913a763398f7c9cc3398454a4e879dba24fa742cf7b16d53a0631c8d9d0e6d398632b8a9a992b064c64a4e478e122b12312c4df0c4901e654a8a9913722a6a03bc07700f101ee3b4915122a501e603d8079002537e64fa831b14851b8e3c085b120c511e639280630dc61d7423c87770d76094c71f4db3840e19e471f4d9994fe15fc54e472d8e5a1cac0094d819c2e14a26bfc5b1153d266620389989ae3313c5644d43952a196c5024cfd956a196c5094cf78a02140c1ed80d900c903de5dd85210a4603dc07d8bd31fa500d62a68041006905860b081a499831bb45ca4c97837a0842634c0d718af150c7054b9f89b23c6a41ac00b16420032312c5b1173e002a0fbc2cb106a3d1c31281f71ab21fc2581cd3505c2081c65490b9160530e63cb82930f3504c641287b9026209125fcc68b16f52f2e26c85b1192d0e7e2d8839e96f30c945024b07890e14024b3c3c713c5236e51f8bb9147508a65d1853d030a30bc07e8229086e149a435ccfd14ed20762c386cd0f010fae38390bc806b133c34884468027003c46d83ea8023202c288400f8022003c009881d1d3a3c2c8508ee10efa00d418c8d98806b259c0098011001e00d463486890cfa21aa4d0c00d0b62350a4bec4df0b6231f24b3c7a71039236e0098011001e0c7486388da92bf14fc2cf8da2920f416c3b648c58a0a1c5e2428cc68e1f1e9c55546b38a86368234bc4d11bd62a7a2ffc0fb01ee2f4c01b45f596f2) (q (ReplayFast.packedGroup 6 0x3046568be59536281473c8a9696ff033449c4adb803644da49cd08f1e2a2852495c3851429220600d8a29064e27ca420c0b501c2047a288cc1b220214445ef80e713c5185e0ef81c2819b1ddc06686eb0dce1b8430b46e98a821eba30bc7af0a823b82066c6e70eea1bac37486e10d7a184c779861721721ebc47c80cd08732b1c5488abd153e25f453740cd91061ebc47c88d90eda153c85c842d19de220421c8efd019a0384178834f0f0623f45ce8905125621048e1492b801a2a2473b8a8c920b281419889e8910323645bb8fbd110215fc7fa8a9b140a293438591ae91ab3fd453c488188763ebc436c70b147a217618c8a0a901f36747df478b9272272403b45b3863a29022d7ce0d055e33ea2b8c64f0c9a28442538a6c87cf24bc5f28b5687a733d4178430189ae2c920c1c3d322890436009872f178d00ee2998fac8037006c2a78aa680370f9c156803b05122a6c00d8a6b1572060c442810d126a2a32086c10d1745060e59c82ad00760a2454d8a7d158e15fc26c810f139e263c4a5818283ef1d841fb84d9110a22bc85b85af0a262e4431585b301460c041488cc481bf03f4023892b030a037a0c1c00309e1043632082ad00760a2454d8a7d158e15fc26c801b14d6060c0868a410ae207dc791877714ad07de156801b14d600ec53e828915361364563857f0c82060c0868a410ae22ae420c8a8d139e263c4a585ad0b6a16dc29180e10eee295c89c81f70e4231d20fbcb55227207dc47b45719572273c4c7894b157e415c2c990931a5e26a421d890907e20d8471b8e94821b0ab455c801b14d600ec53e82891536060c20c8a8d158e1ebc08682ad1572006c535803b14fa0a2454d8419151a35342bf8f2314ae0e5415b85c51aa110662d884190015060e01d8a7d055a0a2454d84d9003629ac55c837f0706414c1848a5701c203f43d78a8d07ee16c428b8b210f1504362d68d5080770434514803b23b104362a480d70a0a006c01d8055021a060a1f4cf8100c9060e06b85491806397456c81e100ee0f548318064821b152400a8017225637cc64c81e5090a2b6a02ac0d7008e3e0402a84751c420f8472e8c4505e5015682d854918a2060c8958ead021900ee2a4805500762b5c514403b80aa15241f48a8d128a15c46a8876d0036061c3d78dd90076011a1f4c01b14d60ab455c83f70a160b5c02a85490eda190455387a301562a6c2d883e9121630c459b8abf101e1ddc344846e87d30ab43c5915080ab15243b680550c2a300c51482ad0036017454688d51536137c34486410b6205cc52b8777201501561f48ab1055a006c02e8a8d077629ac55c8055209e415c790405580360ab42a4876d158e2ac402e8a8d0eee015202ec0fd1c75015602e85ad0b62015202eca6b15720fdc3238a57070601743ba8a9a80bb137c005890b173a30c428b805d1fcd203e1568ac70a922ae40558a9b0ae22a342d885010af63c8c3bb83788ae33f5c6a84551a342242200dcc85141e006c75244378eee415a00dca0f00360c94514401b954e0ab48e8877d086e147454685510eda006c54d8a0f1572379455886490b621e2c4848d3b0a4f1ddc55f434b86960bba28ec55101fa353477e85711f5a2dfa21bca5702e628a42a882ad0eda10dc54d801b80360a2221bd1d10efa37942a88a5702e628a43b68437151a16c4791857b0afe29f406b851d0a1210f47c04437a3a21df42a882ad17462dfc7d780fd185e0c247d68efd0412334c8508527086e3dea02ac05515350ab6553885d196a23f443e8afd10ee2ccc8ea8a8d0c46043c4e7898f0a9e1e8c563907914fa40bc592886d218e3a8c4798ab1141e22ec1568779153624142d8857f00160e2424d42ad996a23f45588963010a22043e788771666273c4c7894b14ae3d841c183531312161c2dd87d90f761f9440782ad03360e92436ca7d11fa28a4575835d1d662a6c833886ca0f3153c8ed90791451476e257885d10ee2e6c8ea8a8d11e6225c06b80471536475c08f485d90ba28a44798aa70a9e3a8c02391db23bb31442f08c98a3b7217451488f3154e153c7518047218e2ac43d18ac714d647545468a7d205e0f1c60b84f30afe02d454d81230ef2068c28e51d781c2003242ec85d156219bc7368aa6a0cf1de42378d170a9e419a42ec85d14fa41e62578325141d217616b91d5151a188c08789cf131e475c1e38a6b07ce2b1c42e8a9b0ef241e423751d98622290242ec35d09ae16c44ab8eb3070a0e241c388fd11ee2e74592885ca3af475454684d709de474416b877d0afe1ebc54d854f0ef23a8c23744758a7a326423a85e118a1475629e8ea3141e3f4c75251d187ce2b1a7e9c53d1aa22b7c8e889391fa5474629e8adf082235448c4c193056d3f4e7e9851f19b944660c990de8b9f19ec2e74fc781ae39aa79bc54516fd39fe3d3887e83db21fc0f687150f4e2a8a6afc52f030121fe0f680bb0ee21bec6af81430ee202ac43f4b9999da2e6459b4d5f8ee21ebc05d8c1f8a821db25ccc5ad07da3e8a0f6c0bb0ee23a8c2a0914303d924f66d7860e83db02ec2578ea30a8a01142a0852f0ee224f433e81ed0f5d24f605d84af040e3c220f6c23504663f1c15c81ec895f152475140bb851212bc47982890cfa307c05d8b6f127902ee10280ba927b24f4144867d002643bc144867d095e) (ReplayFast.packedGroup 6 0xf6458c806481e3186c78581e701b2140c2d285970ef503b632084d3158a0b7c53f80ed15664634565895b01e22a3c0a284d705960e2c0868a9d0eea1dc45608ac90e1217a419f8798821b016400585e90bfa24245608b490ede30fc56440f1825e2aa2076c641158a03b4508866701e2043453686f9170e0dcc5088fa9113d04be20485331e4d043632080ed158a28443278abb0cce29b416f84d3159204bc3ba8a9d1b3207f4521810d151e08162d88f2283fb29fc26c8ac90c8207f4382873f1b7e1b8c54741fd91e22bba097cac909a62b1456087091e3d0436204863b16da0a9c0868105192a0c22078cd4509a503b616f8a7f09a60cec56280ed15761c2c3268a6d01e21dbc3ba8ac91b323db2078c4a715762b042f78ac50e16134c19d894f1326274c51582c501e22b247ee86c106ae23f447f88f718c620244608b330482360c4c090910b2612646dc40f1858a1dc454e84d91012242c64040ed843617ec16f8a7f0c82134c19d894f1326274c31180f10c7618dc65481ef040a1c145218aef05960e2c4858909196a20dc5ce8b49107e3d1c7be80e1145604bc56090d1135a3f746b9848d0a521dc4547842d153a16c402c80ed01d617dc3de87b518ea22e411f866b06820b946ed841f09e504be3b78775159236645a540f185be1904269833b01e21dbc3ba8ee30a1e2b2454e8d99224a290c1c58f7d14562d2c47b8aa916660c54005896b13ea2a3c2d685371dae3f12078c623043617ec16f8a7f0c82134c4a78993158a2b0438480f1083610243358a8f1172135c0978145a24a290a097c40305962bbc4858d73101217dc3da80971f3207641008431046503c65628ac10e12188c10d82df14fe1904269833b129e264c0a28b090a16103c35c8b0d012e290c0f282cb07162bbc515890b121220dc6b98b49107e210c18a8fdd0ee22a7426c8d330bee1ee43fd881b025e03c47a381ef03fa0a0c740412f8b6e04bc1a44b09958a2b0438483ed09a60cec547912514862bbc4858909173a2d246738bd115390b7e3208ac505be29b48c6864d0cce2aec50891251612290a5e8c7711efa3f7258cd15701952c267be831114551ae65628a6d0cce28443268abb231a19045b78cbb05c212cc86e450f83b2080430d86b903850b7e32082df1582143c547852d1ed22b2c58c8cb716da06447e6450f8c82143c7b4853f155115c601b81370165143e16f8ac10eea2a742d8876f1592134c5628ab30da23c9216fc64109a62b1434f87090a1e2a3c16f8aa90b6214fc54e8f690ee2400c564450f8c822b142968f6915962f4465b90ef21a10b7e562869f0c82304c4858909173a2c245218df31ed20f7c5bd854720f618747bf85070a1e07940ef80d9008601dc032857105be2aea287cb490d3e134c19d8a2b1fba0b143b88a9d09be143c1f690211c0e32a455d4df38c822b14565912512b52c265628c13121222f45a4890b106e1c2434f864109a60cec4a7899313a60b2c6f98a9d0ee22b247ee86c11bfa2acc79f8df50f0617a474d8b0906b620241208469204937f63208f6907be151c30e89f503ca039c508821f1e8d37ce17c8c13121637cc5598f690a8e37e26f9c4df0596388a679c5430a0636840654cbb957619043338c770c75134e52c87730f55129626984a50b8a1482622c9810ab61e0260dc5371aa12ed626c8cba839f1074277405180a2073a06fcfd301bd144628585108e1b179c3864af7803e2bda1cfc5ef073d26163be898489b7179c26d45718c9615c203dc76700f505463278ec8828b00647f240d18bde054203bc0d100ed04ee09d8076826f04dc03b413f827e01da081c10300ed032e06580768193032403b40af815e01da04bc09700ed005e00b8144802b00540a24107802a041a084c01502112dfe505833113dd2bfe19889fe8dd70cc450943b5940a15fc50041f7886a43e43cc417b81aa16845da40cd8eea1b9c37086bd019a0ed43758b7f02f607dc55e8a9f15022a4421a85b11d7e242c5ce90b715fe29ba0fbc6891cda07dc57fc54b1a2d07de3448d1703ee29f453c90b114e507de0fb8aff198a278c4f7897d13d12bfe0fb842d15fe0c9c50f4aff8afe16c465688f10182364c3cb41f7943a2a0c62289e682f729d455391bd085a1a24555878111fa2d2465a8aff021e379427884ef003e0eec30e81c5150a2a4c4bf8a21137e2a8c531831106ba05ec32681f695ff10b457f84f096ff0ed434486e70dc242e2375c3b51836150468b46118c9a37f21dacb7f11da1b8437386bd11b21ddc3088abd086a0ed462a914e8c231b84375877516fe1ddc06686bd0c2242bc67985b119f7287c0b98a4c99e734946798797131241ba60dc6e10dce1eba308c52f128a18443b64b7f8dce03343708b7f17cb1ddc8224b7f8eea033437086bd16fe28a450f8a251b2627e450d8c3f1cea23fa5bfc7750dc21af45bf8de517ca33ec60d89f3188a2a6a67dca0b065627ba60dc7750dce1b843858173183613643bb8a4c988b03046564c1b8d0e346c47c8d23237a23c43cb4be58dc21af453e8a7914021c2c7634b7f8dc21af446c8b7f14fa29e473c8a0096ff1b8446c804716fe1b9c3ba86eb0d7a1ebc60d8be5187e23f45ce8c4502e6331473c877713f9331600d89f2988b27bc2a781a31bb204848eb8a8898371af4370877511b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x249c3b483f709c2138c47788e710ca22cc599849718762e44315829108ea08fc6a78c7512ee1f5c19a801c962b1df44c08b152291156658485850ab230e43cd838912b52c663be89812292106c19083350652203c44f8d5116323ab2596c77d13020cd48a44b199c722b7a0a1c14301552566065811e8e330c8480089bd18762ecc584895b12b21c6455749bd937a0c863be899d0efa0c8458ac31d0f39223e26c83c7111d2c2636d86cd155d0c864a4877d064219e40c243218efa0c84103818486430c8431c4ad7860a18fa526c5c50b8e004a31ec679040e18f2190ca4d12921cb419089271d32171c0828528949b25243968321124e041431a830a86433a644a487a70efa142c3828a4d22920c84363865d0ed2239c59987991d7e1e343bc90ca93331cac4cc4a4d91421df40c289490d7a10ce1038f870cee338c5a2818f00261cb414d82191d5e10cc3ae4321949a239c59987990f2e0c844154a4d8efa1da432091250309285e8aa917e937b2ab43638ab6935b15fc00146a38d4615a24ced149130325243d38e9892db0b348dc40fb8a4a148407d8ed88bff103c20885fe92d703f45a2495b92b62abc36e8e8a92b71b3c3638e4a92b31b1c36e89cb05ca2ada1e1c5bb0785249e54586c7150d22e653d86c714ed228653486c714c90616827818514260ccc3879148830b467c0c283332292413c3d38aa0830b467c450904f0d8e0ccc18c832522921e7444f80390bb22adc698804714d222e41bf818514f6035c2a48f810f4e39aa0c2c6c7156e413c27482890f1a1e9c0c28419151522e655b9001060e35340f78a8b07ee18ac4578b67167222e40e2809304f62c5472e8a7a91730bcc60180b509ba29ec2168d7a914342348cf8331101d227e8558a22901f27c436389ec8ff71fec0c480148ff702c40c480168e7f29ec61f8a98890b14ac208852087cb12141f2471797121c7c75446b98ce605622cbc53715bd11d638f8b2c883f16dc4ac4379866a27821a4c35d1d650046527837908ea0042074c0c1195d004620f8a2f06f200447e989e1149e14d42cb4011949e03a45248a47083e40ac517834914ae00441bc87a314b63294528866f1cda278402287fb040e203c5b7441f949e107c1a48a5706f21ae40748a490cf6291c3378a51078e19040088f448d7322843b6854f149d07ae2a08ea281d303a47688379095e27f439f80e986f207ac07484af0cd723cc02a45f99ed61422074ca4f06f207ac2a080e883d70de42fc81eb09fa3a8c4fe81a70d7107ae1bc81a70bf219ac17982f104f623d47518c8f03d60064428871707c9069e47a84af0a92035c6018e5d008e047c13d8f8118a203e403281a70f4641822fcc5f90a922b5a2fcc66b0bf1214610682a0903702ac7b5877b03b609340e145f986f227842cbcea30ff50a86183830b031e0422008c2a11496293c0088a490a82165c3d18a5b06f21db43378a510f4e295c368867b148e190475189fd0af6249c4d5896d0a0232641dd89e11a2229543ba8a4d09be16142c18c7b05be17e457e834f0f8f1f1c30742a1949e004452485411036165c1bc876d0cde294475189fd0f4e295c2bd8eeb0776344452a82a107663e8c29285c50b8e3f346e28850854315043b6866f0cf63bac6f78e5f00ee0f94760820d09020c1c1858f1707360a847e686ba8b2f0de40088a49149e15047518596903b35f4187481b945e293c1bc8011149215047518b7c8dc706f40f4401186f2293c00884758cf6398a074cea312a900461bc8a4f002214d475189fd08ea03a452844758022291c1e38379149e14d475189fd0f4e295c3d18a5b1a2215fc52a8775149900461bc8a4f08ea1e9c0088ea30cfa153c3d18e7d14b615fc526877510fd00465238379149e1e9c4fe911d002203a686386b8802327f452584e92056293c3d38a57124e26ac4b68a51078e1e8c52d85890b0e3c4463d82df15fa234c24c86071fee1eec3ec871315ca3a0c2dd823f01d2004448742df91fe24344b182de8bf30ad46db893d0f061c4c0e588fd0f762e7475d8ae488eb0de423a867d0b2f1cfc4fe4475949e285c736832713c10de652785f911f211d41448a4d14920de42bf859686f30de452740df8a7a037a1bcc47505122934524881b06f20d3c759841e86f31b8c1bc834914ae291c23a8289149a17e452982ef0fd2077c4fe8efd0662278407e897d1495206e47b8b330dc60d2452b8475051229342fc8a530e1640543cc8a4b06fe14d46a68d1713c21fee19889fc86f311d45248289149a136450b91bf14b62f6c47e8cb517d627841bc832513f91b8e52789bd06f21b8a35cc33113c111d635c89fd08ea1cfe1928a1688eb17e4527873f0a821e9c52b86b914a623b43b691a9148e011c2358a4d12fa292c23a8f1b00c6079c19184a505de0bcc1ec8e3b04e613fc03b81050386058410485e50b8a214239fc6b90dc727f418c8a2e8d7317e468b866b8a82293a2fece3b0a0917e62fc8a4e8b2f46fc52d450f8d12186a1bcca53083e1e9c2a78d1706f1134e45587cd182d11ce239899c8933196436a81cb1af110c66178c1b0406385a20fc7a314b50d263d38a4e867f021440e87d9004a3a5c3cc42e5989226d43ed42df83fa1f6c11fc38919b107f6389869a80072ce40018eb0828b28ec32b8a40821b03545a8861907c2) (ReplayFast.packedGroup 6 0x4ae2f5875f1396251c4c5841f1d161f14572886f1b161154095856c923b29a41e3841d14f634140858a8a91b715247c08fc691ab19ec82b48ad8286361244cc54102861db243dc435157921b65208a3f188e28f240dc66f0c31203605a86308faf14d46fb475b8a5e14d429e8f070efa46ac64e4631869e0bc22f0ccf5016516963848d6c8b3b19fc5eb451f883601ea240c41f0fca3a5c70c445b85e6079c5ac82f087fb031c0009026877340546198b7084df43ac137875c86e333541b88cd503ce0ee417a43eb87b2187a1dcccd503ce16945a884ff0c3d0ade3d38a208217033408587a30a6a0adc3b643b58eee2b0a171c28705830c9450542b7a26e19f479e8327218909de4d88c271321042e29a8ee1019a01140858f330a4a17142e385d31fae004c72f8f6f0eda09dc34c820f1f361e7431f42778406395c14d822d03c2075c03283d50205042e29a810b0ed9092e5d780db1211042e3d185351dc20334022810b1fae1414055850116223dac3fd82b7014609dc34c8485081e18cc009824b00ee0e4c40d4277a1e209dc10181ff20750ade05585351dc22c443fd87a31ee20e6412590c50636404a125cf6b0f46103c31980770496206a085c6410f4603341dd8e1f0766018c2ce8481090e397c0a18077021616b42e285c70a3e105400990a10cfa18c431982c1056e1ddc1278257209e0aac0e2837f05c62e0c30742e3a376282215bc3971ece1dea085c5351dc22c446b38e70819b14d415b8ba3019a326475680d70bc2174c2ce8ff31c3e3e8a066c2b71746190429a87a30036042c68b90c707fa011c14482e300220fac5bb90110262203406681df03ce1854489806508b60ee41f6886d202235ac485890918622d243ad862d11320d4c4d48eb3076a10de18c8a36819b006c15b85350f46042c68b90c707fa0a2402382e307d62ddc8088ba30c8204c406682ef069e0dec0f38d6904e6427435d870513520ed418c87d687d703f41848c2f20463a12171d0c70a6a345c5d186410f46006c17180fd10190b8e14487771f7604c682b8131076a235415a82e30afe40b4519889914f60e147cb86c10ab631c2171ca37153244444568caa826304c44fd8a3d147e2d3443d83ea82630e1482b843b0d8240a2085cba30f4604c4171867d1fa61ddc87082e31fa62e8c33e8131003610dc0858a33070a1ddc82c410b8ef2236c1da857f021601c43bb8a9891b71b443c088fd185a2474518877711b524763c088f716660e147538777205110de504831914750b8e098877917461e8c00d810f0d3237b4218901320aa0e141718437155a2a541fa857f08761ddc4c04437870a1de400d82870da2235421b843a8263004448e87a317461a642189013059637b414486410036043c82a838305c60d4c4938c530e162ab44c38943138e2a5c3ad88d5078e1b442f685eb11ee420449e8b33107a04c2218cbc108610b8e3d185350a162ad41718a9e924f0e0c1a98c530e162ab446a8ee4923b2e8c7e98b770cfa1e8c00886410036043c285891d147628c44fd8c9f134e25a45228a33056a3dd436883c71b6e23f447b89030e221c4c616883d0f9e181c1d2876102960d0a48ec319141227fc48d899f12c2284c50091731eea38b41e38f251e7223f40bb87110e2630b457287ef1f2a181a15bc7a3113e3ff448e867d1e7a14d418890130146306c2e282b6923b3ff444f86991fa624e245cc777216922863bb904e913f14d468b8047101a03f449c480f864a2832406cbb70a451f8e7248d1882a31b040a847d7946e15fc519479d85522ef23adca971e9a29e20fac1f51fc1082e394875b010201f41059127230e0ecc5ea475b9a8e1ca2217c57f1d6d013e2378011208a10bc368804f1d1d066e6168cb50c0e13cc05c8e82809f0044237842f02e628744fc865b1346259447b8903166620f43e78e0d1a4a1d6c1c182b5047e1c441d287e515ca474c0a58c25101a20941a183450336013c79547198cfa2dba2accc1909c7315475f40db96ce2d2430387810776036a190c9ff064a286200ec77d133a1d9c00e88a1137a0c8480089490efa138c47488ef11ce2d244598b330ab219040ac86910e2e1e348cf841f123a1c622acc77d030a3a6419a880f003a22844a4877d063a0ca43ce84e1113d138e19a880f003a228419089490efa1da418e86411dd20ca43ce889f1d3213860208c79099e153468784490766032407a811e877f17147ed40a38b8e391200ec01d0efa106c19089812292285c4de876911ce2ccc0518389092a1e6c2db878d1d322cb44078ec51f25028e4de877d130245244738b331962106c1908a17200223bc4598475187623a45a4801d0a162c244ad804906c202143c288b90b0a3a643f7852b1632413200ec77d003a106c19089812292285c4de900117662c24493876907ee326c47488ef11ce3a4c6cb886511662ccc5cd849722a60a4480e8b37047e31cc6828ae50146213c3dc8457077e1f8a148c62b0522189a00ec321200226f43be89812292106c50b801d0ed223bc45988e7166623a45a48b0908ea2c5465884e10f0a0d844ad83890f362cb42d6880f18363a62270c77d130245244de841b0642285c800801d0ed223bc459847511ce2ccc2ac878d162a3a647628335101d007620d83210efa26048a48a17137a40045d989490e7a)) (q (ReplayFast.packedGroup 6 0x2241ab877d0d1e08f43d384dd170a28ca26ecba3190a2e1453b91bd0a1e137211ecedb12ba27944f689171a2e230c3ec8da90dbe090411e86a917ee2022156c32706221df427482ad108e1e9c4f548478f4e46f45508a3905123794581850f995234d440d83b31a7d0ab619287a7140d04565a48bdb107e0e0c5c7814f15d611dc5a182c51b7602244188357022a007c04d87e10fba1f6441487f510020c9c0638f4d09d604d40368ca3109904561758325064e00840d78cc50fc22bb4453408990622d241ab82c50112022c15689b30652274c575838317b626f435e83a50af6273c4238aed1666270c08a80b505d60c940e2850f133d26f615689b30652274c3be8325133e0c9c3d3899b133b15244834115998e26dc00589bf022a26ea4c0c5611099256e36888de92532ca479842ad9692317427488310afe26fc4dd832913a60a2449480c11336153c15689c30f4e345c0b942ad96921e9c7ba82ac925313a4144806b00d2019c026804900960d5c16282eb064e266c2a78c8f1c9607344cf8927a3660c444d341b38c0206ca27ccc2f1cde353222dc4ff09f2116a46fc769165e1d2a45cc371139922c62f682d10fe1229e40b81d2909f03f4187820f109e004a439cf9b0b7a0c22427c53701451b4e13d816700c9049e09387ae815b02b47b04527870a002a093c1270cf63522232cc5b13ed049e1e9841b051237b42328527109e1e5c4858909121a30c45a4884311a6229c4a9899713ae284c55a8a9f157a33f45ba82b5183214743a486d30daa124401f887110e61f943dd8581024e0eba453c0850dae24a44e18a95155a282449f90f7239215fc32786d90e9238142b4484f9bda1c2443d870b23963fd45058a971286271c4c38aad0da2213c49445279bda0a2454d8ac70afe3c8c008852711431ddc0954527958e3c8c0088ab11e5a149a232c4650e7d14766728721070e22c21d5c6db114e0eaa232c5ad07a637b4144841b105622e428e8ff514162a5c4a189c7130e2ab432d85b70b6a1b4449488fd11fe23dc65a88d3105a306465f87130fca2b94438803f079211947d391cb124d14761e98ded05121c2c1438a95141215fc28e83192025147689c801119be14744e2830706fe228421d48b98a960f4c55e891919be237c008851d138a0c1c1bf88b891bf2ad467f88de90572ff44158dd70b6225261438a9e92530a1c3688ff50f01213e71788f7105a119e2b586d10f0223dc59988fd196a1e5c3cd8c390e2205d4572884f124e119c1e08454924f44b427a809b1b151a1e5d28c3e840b15fc10243d387a61a1c6a4453189920f7422444a99a1229c21e9c9290d0e14c434386f9214a01846f2804303be0f4c3d184a9124e1db468f8efd0a723d8a493c7a31bca3bfa1e9c6870df2077c852837307a5214615d80631f85203606b845a8faf3acc4068eb08f6f02d417846ff8eee0042374c57f0c6316c462744e389c61d222eac08100fa17420c3cdd9128a061a289ca5f152229c46528a8689771364703412b897600f40958ac6807b12ec662803d064e364201ec4bb007a066e00d8e14807b00f43b687d7007a415c38286370976006c82b88510dd240bc0cd877d209e144c55f8d770bd200f43b690cf154e152c871804508260f1c040914111f622ec05a87b68a2712ec55f8d770bd200f486790570e0a006431b8fe908061c6481790e3117623ec05a81a8833700f4374877d0976006c82b87051a7a3bd40f383ed21722a3428983b32226186437f8efb05e20d3c1bd87830ef223f40cd8b9d1a09144e25d86e9007a1df485c902f151a1db43d7854b0bba175482b87051a7a0fb4677847f219e104c49383091c0218c428949278dd2433c01e837f20461de40cd857f11e2002a289c0e10162144c2bc888503362d2475946e9807a1db43be86e8923b0c9c66244bb897600f43b644bb8976153c6c244bb8e1204ac5619057007a2a9448e90cf124e12ec5068ea30a9614d473e8d7710fe447c2bf819a927308fc5908eba924f36441938edc923b1c24552803d183d23561f68d04915b040c292419b95361c2454c414396ce2ce48d8860a807b00f4095c7a31b0900f682b866f025635dc0cd86fb209e2354320870914d600f44b783c7115a29f201ec19b0e1222ac4338aa70256066c384891d151a415c33e8a0f11aa29ac662803d0cde35dc37d8641028616fc79990cf07da363a48ec19b0e1204ac48e877914ad24760cd8709198a235453590570cfa283c01e812b0cde35dc82e904f0df6190448e8143154d24762858709139e263c2f490cf205e0f1c3db896f118e22ac57e82d10f9a219c47f809518121e0c1d48af68337415c337812b1aee413c37d88d50cfa190455f8ac314d228343898711154a050c8678779078e00440cd89f1019a2a2c88f85870b12333c792893d0b76072c745419b8ef2004453483c7141a272c4a3898b007a066c54585bf1e660fb42128acd10c1066e1e389d909ae161c2c4891d11fa30b40cd84990fb1247626b8c411bea1f940cd8d370b76407a095d0570cfa04ac39fccc50662283a095d0570cde361432088d50cfa1c246bb904f157e2b0c5068a99064a1c443898a2702561e0c39f834f1cba12ee1988edc82572afc53488fd11fe23dc6168b9d11a62ccc4168cbf09762474303860f039604ac2c2841f1d15) (q (ReplayFast.packedGroup 6 0x355c327808b011a0734368823916b5005e17782f1060e0c240de82131a3e380414f834d0ef2056c00b42ad87a2140211ccb67234508860e9804b00d60134034804900ce08e474582211c9617a415681c50116023417586410cea273c09586bf0d5a1d12175c2eb137d088615681c50472022c043808d06ae26bc19989d30cde0d1c4e7812b0cce0d8c11081ef0c760fb41ac8e0e86c72084707435784360d1c1e981d2868f0ccc4e983178f4e26fa156c2ad05e60c5c197c33113350c5e11c833313a6012c035804d00d201240338e8b0116023447980d7007226bc4d989cf0256199c3a488d1185a2ee44e1866f1de90bfe045808d12b508e60e989bf04720bae198876d0a9e266a156c325134504a63708dcf0e4a1dd435d847b02523582131c3c70f9638c211cc239066608f611e89d28473275c0e9804b009a019c034806b009208e472586410116023433a89cf0da21d2c4678b4904c5099e4d78541062d098e7478777135509064eb823d8f4626fa11cc66f03a70ccc4e941b392f63afc4bc4175953e341454841538ca21da209ac1350b0a160c3f041358f0a1e041b086db0fc1031e0328f6b16c502de45188f70c1221243c140a98eea39fa04fc0d71cba326444b850520c6099a044c6fd0de2442a036c329169203945f883570f0a11dc036826b004202a4044883f058a264c1c18b43171e06bc0a787e10f861f644618895013e21346ad82ac813f09ac30086a90dbd026e08c811d0a9a011a036c831058a0d5c175801f0152022441f8b4917e21e1423b815300da17ec04f80b70f863b5440387f7018e0cbc42686a906820d1c0ba809b03a604d2063c08901522d241ab878517e211dc41882c505d6007c03685fb02a602dc76a809f01ca20fc0d98a43109a0e2c06341b381ca264c04480a916920d5c3c28bf108ee20c416282eb003e01b42fd8153016e3b543ec809f0d7a06cc41f8383064a2d0c5c78d2f1422090404d8abb18ee1a143da843316060e9c7c840c78d522d0a05bc2c5107e2d241c18dba813f20c4162835705d62d243c2815317e20394044883f09d6027c05b86cf04c636ec1a381750ac204d440287f5018e0cbc5608775153902de04f84eb02a611dc00f87c30fee38aa036c831058a0d5c1758b490f0a054c00f806d09d6027c7158b4906ae1e145f88477011220fc16287f30fee20043e182631b760d1c1c78561026901b641882c506ae0bac5a4878502a62fc423b801f01ca0224426806d065e02dc4c98ab31d06384a036c2c5109a2d245f8801d0d3e20c41ab82eb0f0a054c23b81b3003e02a40728089107e0b5c0368ab313063b5477782631b76349c6d98347155a026c2f985f10f7e1f0440387f710520e340e9ceb3018d01b65a483570f0a054c5f88477003e022441f82c5078a0bfc3e187e1100e1fdc41483fd048a15fc03641b3815203941948ac481530394044883f10622d241ab82c517e21e1468083630d7a11dc36880a909d2074c2ab858503660bac00f80b50f761f0c3f087f710520ff419781110656264c5598aa914222fe42878a6d151e137c63d8db9106906ce0e9883f16920d5c68083630f0a2fc423b80890b0a00843f088290fb6158440b82c5109a0c940d941d383a60cec16b8b4901ca1cf45f886bd0da20d5c3c280a909d211dc1b1808910620b144a78a9d1566408435c861b038a1f4c17540a9969202240728239129e29fc62088231002016c11e83570f0a2fc441f8831058a0c94054858b05d508e611e81d396922fc4368836306ae34043c2883f108e0c94054814f20721f6c0d78eab104d02a60108b4917e21b441ab878508ee0d8c6808089107e0b143e187e10472201c40b8829109a074c3ed80a9035e441a036cb4900b60d5c3c28bf1107e0b1427580bd109a04d40ba806c908f2d241ab878517e211dc1b18d01011220fc41882c505d60cbc00f81530f861f8440387f710520ff42c5c4eb017a2134036838d871a0e3c651919680db2d0c5c7806d194508f65a4835701ca1e145f8847706c63404044883f10620b142ab8eb30b0a366449789750f861f843ee87f710520c9411e82eb065e0ff211ecb4906ae1e142c28bf108ee022441f82c5047a162a3edc357058a0d0c81c828b0ab9162e11c884c8a1f15ec72f8d9888f329dc2bf8a948827264c4a78ae6847b15846ac81af207108e61358fc9036507d68779118822b0b5c0fa89fb062a276a036c06d0269039641f8b49058a2bac1c18bdb0d7a2d0c5c78239022a08f42fd801d0a1e104c0728a790512179c4c08a7281cb2d24575823d0bf600743ba8b4917b62bac35e883f07062d0c11c8115047a17ec00e8413171e039416282d716f240cc2b08d2881cb04546af87a7022a1a3c1628b4917b62bac35e883f07062d0c11c823d0bf600742098b8f029e11dc6dd808916ce348c542898912162e746188b851f422a8c53183f70c8e24d42f382910a2a015c595897b13d203943ed44138efa19d43928e3f1ac21aec3ba83b71f8612ac031847905320aec3d391bd1abe23d4209450f96920d5c759877509bb1e9c54942ad96922f6c41f8383171e053c5758477058a21342b0858a847b04545a48aeb0d7a2f6c16b8325055a08f450091371412152465c423d96922f6c57586bd022a0ab419383110e7a20fc1c18b8f029e11dc5a182c51b76) (ReplayFast.packedGroup 6 0x9044c98329094e259217fc2eb12c209044c98031130e19e417f89710ed219744c183291efa259217fc2eb12c200c44c386790482264c18e8969040e2d148bc8f870b790bae1208333132509e633f84090a7603ea120c031130e09044b8867b1cc625fa133c57b1ba50906175827912ba09040188987095e258439e841b04ce25e4017832512ca225c02a897b034e22844d0427992fe090401889870a823a8c19889608483099c4bc802d006625d413c8983078e25fc120888910ca109432c82fe84f300c44c3827912ba431c4bf42cd8cde3df213cc41b04ce00c44c3810f008a0b343378c8f0aa61e9c198832712c209e44b242cd93060b341938964859b25d41e3826712f2135c0188987005a00cc01c898f0cb2109442f8b9b1c11099e4bf8031130e1e9c29a826712c21db433d80cd06622572133c0311d46261a11ec5c5183505663778d06806308f44c9832f047a05644bc826712ca0b344cb80311306264c19a833312ba25842188cc10f6100c611e8993006200cc59842cd8efa08f44c98159059a25e2197c31d12d10c5e2968bac859b0cd4199831d12ba25844b484310f59099e11e82638652264a11ec23d13060b344c78287132e1e8c4bf423d847a25840ac8979006200cc4bf87a7131e1c2c327862d116624343cc833106320dfc4ae8d4d12d108f60ac897912fe06ce29a8d1682b308f4131897b09be0564018802f006616c428b888911662d944c581b31326192c3298645131e25844c186e104cd06ce4bf803304c625ec26f802f0b62145c5ce890b0a1606cc38582ff8f4e263a11ec26312f6137c018802f006608f44c985b10a2e2224459862d0e160bae4c782cd8f4e25fa11ec26312f6137c11e426384c625fa133ce4f06522592131c2631326142c0188033059a25c413389751d9e22244598b650eea262a166c031005e00cc328876911de239c4598b9b0c561d7c639426784c6264c01880331bfe2cc44c142638c4600c40168033051225fc2a080ab0b1e0eec3d3898f0e16098c31688b510ce1e8c4cb82871306368c212897084c7190c32689831b4625c20acc623006200cc32081591326099c4c185e716e622bc45a8b67101609044ba826312f62e04055897e84c700cc018864104ce260c5b988b5101600bc131426792fe05644c98681131e1904018802f00661c2c31688b5101609044ba846b12f6098e26f85b10a2d09062858ece82b3188c3b3815912f6137c320823d95e2382211cc2cd20d1074e38a9093075a31c2046c6410c322b2a045c57f146e0c6c4f440879afe2a4202ec05d148901ae0348aed08f101a6786878080cf18741d98b0c80bb324c51d404d8b0e34aa025cfa120a901260258049009a019c034806b03a6274c0458d570472275c11e89bb051226fc02e89af1bfe0bac120405d847a26ec0e989d301160a244df80ab0776150413189b700ce01a4025806b009201346ab805d133e021c04683f7084221845b38d170eda392c2f38b80847b26fc0338069009601ac024804d0116355c13189b703a6274c11e854b135e25f413342eb83a61e9c4e942678f4e273a11ec1d313a608e44eb806700d2012c0358049009a022c6ab805d133e345c72587a70479098e4df81d313a6019c034804b00d60124026808b1aae01744cf87a30f4e14d44eb89cf1a2e0a1c72542419c9608f614389ce8117074c4e98239047a268c01c87af03a6274c02e899f047a268c01c89cf0cfa1db411c89d7011601ac0348067009a0124046804b0a9e152c73e89af1c961b4432c826711ae1d2a11ec05d133e074c49389d28473074c11e422186e2141c1f0800905e9074e4df81d3063a269a0e9c1d3066a266a0e9c1d30652268a0e9c05d133e10c40e681d30442270c7be805d133e190433989290ed1074e02e899f039a074c05a8431136e26cc26b806b00d2019c0268049009608e43b48bb111de0eec46982410d2219fc4e78d570e16383a120c04b009a019c034806b009201744cf854d00820904725808b011a13844e788df05fe1afc4eb876f13950906345853103ca3bcc310423980ba267c32084e1139e192c89289c683a726cc02e899f086226dc035806900ce0134024804b1ee6392c11081d305e508864d989af0cba098a0e9c1e103ae15340208c0b023e019407080f509920f3c22484410c820fb460e41cd81ae300c0f08fb280bb074c02e8240830f011c46d405d80ce01a4025806b009201341108d5704361df418b89cf00ba268c0c38127050e23b44e14187830e26dc18b89cf00ce01a4025806b009201341108d570c9e26bc4df806700d2012c0358049009a355c1fb808b010e02343858e0f09c623444dd8863051202ac1dd8422830f0c5c4e7806700d2012c0358049009a08846ab89bf050e270c68d80cd065d017618b89cf00ce01a4025806b009201341108d570c9e022c046805d11a2248202ec21b039a26bc18b89cf00ce01a4025806b009201341108d570c9e218c18989a70472017424b80cd01bd017618b89cf00ce01a4025806b009201341108d570c9e073443189af092e019c034804b00d6012402682211aae0c5c4e7864f0626269c11c81cd05d6086c023805d1aa203340c342eb90c60884798853d04730cac4cd41cd839a152c4df41cd862e273c0e688e5138507360338069009601ac024804d0442)))) (q (q (ReplayFast.packedGroup 6 0x22c1988a04886f1e8c54f43778e2616ba16fc08b140a10dc1a78005011607cc4318377089e0b7c183827b0125113e0029023069e0044549808b03e60ddc83082df13aa0dd413d88fb01260064185845f0f3a1e9c0f98a95153e022c5028a9b0e06350c36886bb0256308a16fc08b140a0bcc05a833113d2035c15740058eee0012157ca7303e62a5454f8a9301161e9c54d8127019a1b44530842d0f060f1c5e788fc800b001450f81f3152a2a64431878d153e2a4c0458a050f4e2a6c0958d4319c2071e69d88ce800b2a6454984dd03e62a544318a9f0676022c50289371a861c2463f81c711462bf45b38b0511fe233c58585a518ce34048888e3308d20d94157848f07fa208c4348243000a114a14cc1a700a9022e4318a9f03e62a544448a9b0da2113c14c91bd0db22a5c53985890b0e24dc3168ea30eb6152c541842d14c2011432c8c7b05be2bf46bc81c51c86022a444c44f05321f8e3d391bc8db3113c14c91bd153e07cc54a828709bb1e9c54d42779dd609dc663444f83e62a5454985410f4e1e8c36c8a9a8533137414c8a7303e62a5454d8a930a82113a36cca9f050e3a8c54b462d8f4e2a6c2a781f3152a113e75187a312922a5a14cc299089e29845af854b1525113e31681f3152a1b643be84e9089e07cc54a853513b22a0a36cc1f3152a06047518a9b1e022a5a14cc863153d045e0f28d170532011408b82f283e707cc316c4dd153507ce4488889140a218c54f89370e7a0ad43d788c3114e2a5c327832511f2287c53080cd10562a0c539842d0fc61b6454c8c7b18fa16ec44a83f71216242465a8c31169202542ed862d07fa07cc22048c390c61cf43d788910e16431c54b48a7a18e224244acc810dfd224648288899112220c50f429983ca1a24119823705323ad417748899112345c2a78a9291130c9c4f448638f462a4a308cc31173a184214ac1b703720a520fdc45b164e07ea08dc1a11e86046a132c2650c3520763368128857b0fdc1cf4277857a38ea127c0130726370413b80cf02ce093c1a6427784ee0d5440e841490c3079c77c485f91a223346188b33173121760818efc908f471c71d48318ab22872415c54910190fa65c283db087a0fa20c3c187104f15148db48218b9a47123c9c0d719aa1e4c7f148158e161562079c06301e5202e1bf9092900f01dc28146f3810201f4893448b8b461bcc1ed848a900b201432d8914900b283c3248ab88c430f8431047ff93f228643338a288e331d4c38c47ef80be466c13a8b0e8fcf2eec3968f2f00251f963418da48ed7151c28444618b1e1dac44884608ed7163c3b547e18eea1f6e09587da8fbf1c1469a905682b307940ac8ef88c431bbc31047dd803a1e023edce4715811f66185830903de41b23e9c6cf0d9a0ff23e5c9130a451f264b1808507f91f1623d845a8f87287426f8a1e8f83410400847bf93b22ab23dec47907f91eee3ff88348f7308745b847b5915e22cc5a4890d010a107c3afc44107f9106642e838508321d2e18c8a0288330c6450289ff083228023a4ca03140a282c507897d13fd1d16505828714111b7e5448a9721d227ba11ccbfd0b6220ac54d4135957a021c43d85730f922dd2016c02d0471012602481348827012420946b980923b52356c02d009226b2354c02d00923a7a240c02d0092120216fc02d00920b7a172c049005a0b92001c02d0092000a19fc02d00920cfa028c04900a108760168049043901d60248074885f00b4024842e8c0300b40248e688393012401681c8829700b4024814a8be7012487e45f1809246122e0c02d009220522dec02d1d410ac6016804905611636024858c8b17012401687e68ac3012401687ee804b00b402480248aa701240168976825b00b4024812c8a7700b4741452d805a012474b449b805a012424d4515805a01246cf450f8092369a275c02d1b151326024802d1a6d12e60248db4892f00b43e0447d805a1ee223dc02d0f7911e601687b488cf00b40248ae488b700b40248c748883012401687e4886700b402487c4884f00b402487de80df00b4024806e884b01243e140538092014a211c0490fb9108602487ba87fb01243ec41f9809207e21f7cc330ae90f3e34086fd1e150f1632a8b90875b12d42e843a7943a0e361928a028717288c1928a0886e31e6c1c289fa86c700b41f74359a28e3554504435798da2ad4540916d09a2182a1a3c6bb08fa3f0a097c677025d0cbe2a6916685ff3dac29f8cf685d72a7c55a8a8109b2134459e42639ed6397a120d0f514b105b652c8abb1566290c2f385c0826f3ea40324113953615fc53e4033809200b42bf84d90da238bc3c088f7166620b460984668063079c22d861e805f033c09b816c805b09044c9832f0482264c016833312c100b60188987005a19cc7be802f12c900b64c18031130e00b45a2402f8482098a016c24113260d1c4b8865d05fe0bac1208993005a00bc01980fd12f21da447788e710ca2e6c21284270a2a34141dd84b912fe16b44bd85430b1e17940898508868f00c44c382070cfe0d1c203835712ba3954439435784820cd44c943478062261c33f8adc85d709044c982eb05ff0cd44ae42eb85fe0bac4b089750482264c018898711ce2e6c767896b065d0bfe175896112ea09044c98031130e0bfc4c7891112e209e48ba86571306) (ReplayFast.packedGroup 6 0x179c1d584d909d238a449d8f0317b22cf445b8877196a1b740d88b3311fa390420f80850f9217cc28e8440829b1df48a14135827a3d02088c77d194d03ae531897d150902ee18f8a0c81431e8c0284087858a3204615890b1212202445e84d90ace169453d40518e1e0284028853916be04d405081270a2d01463d7813500a21de40508087024e4112043cf1d014101460438a9100a200144c48ebf1142296a028ca91158e0ed4485890d173a234c0ba80510e220fec2488abd0176284c67e8d4a817702848d98c8508c901461da8ab5026a2a045488005121632d407589a5010e038c5ce817507da24344698c2d158e028420d89530176108436a82b300a22af433d811107fe21644388c070e8d044665a8c2d152204d40508a81076a044455a40bb876a2ad409a8a81152200144858cb501d6269404380e3173a05d448688d3185a2b1c050841b10b602ec36a805107fe04461e085eb182e181c8de8f1d19f901465638953086a01441dc40eb879215f460b40e39212210c4858cb50b0213c40a6856a81772a44002890b173a0034070890d010e04d44d28ac715020ed455a895307fa038c4fb80bb148a03ac29d82fb1011038e1fe8cb51272038c15884670a761c4c1c38809052a180408884f2817702841da8ab5017623cc55e40bb958e10d432187d8814304d454083b5156a254c53784d101760be40ed800509b20bac08784dd06ae284c02386610e1e2b1c555854f019a2a440438c7b06561264050857d0b0210841fe862d1216242465a8b9d028613cc6d6853a8c5b107c61c84668143136460b887716662e6c416841f187200342b580a10be11376516835709b90cae26c88a3065622aa1abc0bb05d6076c0028a6f026a2a041da8ab523662af42f386470e1e21ec5558bcb019a2a42175c1351502076c00284d901760ed42688a6f13ee0bac5168f59018213cc43e8afd236618b416d8bf285d702ec17591b321190bae05d8a6f026a2a040ed800509b20ed42688ab5157a179c3238b170286221445789351522423417582f32106322c0b3850d03de080c5b983ed1b022aaa175d08d03b60014537813515022af405d83b5156a191c26884d90bce050c4428935152224240e282eb237a14d43b68181044e21ec62f432b97361f34006884109e5076e05d8a6f026a0ed455a82890ef200440ed8a2d058a1a5c509905f0cc21dd41ab8fd3065627da1abc9a506ad1a5e8d9828883b704d414480bb236604d414480390ef20ed48668775216902ee0ed86970176284c522831f13ed02ee55586d903b60ed409a85350dd62a7c3ba80ba8dd727dc5228a9101ce43e441a46d983b61a5e2a78aaa83b7076c8048ea314250d5e55a8ac322da1fb41ab41f78f4e03320edc1db03ee284a0edc21b076a076c3b641f7830204d45408289000a13641da8ab5157a179c5228953158e21ec0fb890b121224346168cb51862202475c88d30f721a5a316c13515020ed455a8abd0512179c00284d91c4d04d63878134837b173c0854135837a284c09a908a837b1ebc2a08ea3026a27dc37583b5037a10e620d804a837b06f41da843902162aaa0dec7af076a1dd437d8898826b06f45c2868f0f5e0ed455a81bd095e2af42f38b850d1e21ec3208c8514de033454881350aea02ac3ca88ae8bf3354456f85ad07da386c3cb41bd837a145e51684dd864a284a0edc70f0d3106f626e8abd0c5a15241da889701ae300c00288fb03b606f4617830b060e2a4404380e106fe137c7c2890b173a145c2b98f3707d217e226ec62d170a152433d86751fa6011c3d791dd076a013c3bb84dc8c5b18b45c283b5201e015434689188c5b19ac5c28675076a2f9487044e18a82323a1dac3b509c227dc31683312366284a316c46509c30ed48638aaa876b13843168aab076a1e9c3ba8438876b0ed48668abd15562b0c3d384e10c5a15cc53790a7158d0ed63168779010e2af436c890b19da0ed236ccaab0c5a138461887a70eee430a316c70f0f5e14d468b84e1019a4232314cb3b09e516be2978ee11e3621741ec832289c323e455541c1853e0702109c1bd04251376095909e898b1bbc41c413d827a348a260c82508cd10f621e850888a71b0445f88fd188907b63148f051e9504f63be87af027a28e40f68039210d07b609e908908a61df43d7868f05122e1409e877900223e8402290a30eea2a9400e81ed1e71114e80c813d9c2204f4503877900220e0c1a9845305122a8c2f78715092a242c4848c3116922fec55088ed14c60f145424453827a1df43d780391bc504f622991b30279114e3be87af0ef200441c183530eea1a3c5c28fa1008a2a942608aa3092a24245a4806d17f6114a260c68f0e322f5a229ca211efa2a82227caa3154e281c8978be6888b07bc0708e58886f298c8b18aa2880f03d418542df8ffa116a157c407098a111a13ac041055e019422283d1046a07fc07a8958846b08cc13a8234855f0f6c260844885331a44270408b800a1da454e4005811607cc54980051a861372002ca9309ba0a6400282ae85332a4c0f98a950da210da002c005089e27a2002c73d000a2a4c04581f3152a1e8c54f828719f62a5c4798298855f1cf416f800500222a4c04581f3152a29cc67d845314c20f1c22789e90f462a7c1a9893d13a20aba229c73d1526022c3d18126889f)) (q (ReplayFast.packedGroup 6 0x3400d8ab113e629ac49c83c701ba00140898fef0b6221dc0808af50d3e126a006c05d01860dfc18480e1001a01ac002400d801a037c44240c380d6001400580df121101ae02e802703b601a427487790d2e00443ba88bb00d502b6343800a80bb009c034877d09d2000c061805d021e153c3b68641015a0a243bc8ea300222ddc09084d7029628ec4918a31193e27ec36883c713b231ec1bb85890b0e066a0a5c77900222ddc090801f05ae01a40a583191411066e859893d0b76072c3af414b8da20b2c26b83531eea3c9479c8e2d11fa23dc48185b90b761c4c0a58c2d107a22c43e7844106820c641d2914b1026097c0e88d7882431d2c51a40ad8006153c0ed877d015a2ff451a8ea30e9502b6002857f03b616c4080877701590176061802700d21df427480dd000a10b42bf851300ba16c41c2879b106a242c0738cb513da259c7f740dd804e076c3bc80110eea007401e8f388187076c0cd4027803e01a401380c303b6045c00190c712a9030e00f806909d2076c08b800305120014061801b019a10645188a3d12fa28d2013c4e903b6000c01390c7051200142bf80dd0b623c8c00880df12121ada06ec00300d2007c01390c703b6006c06684e90512001408b80df00d213a414480050afe2a2438591390022280c15a81db11b2233c88887771515009e00f877d00d213a40ed8117000604843378c8f222a42e42ee80dd000a10b4013813193ce0cc450140dd8cde1de43ba80dd08fe15e2013c66f0afe037c2d888f1110a1e6c013800c8243007c03481db022e0484507833113e504862748289000a037c00f806903b6045c46c88af12122dfc385879919020dfc008830703de04844c6877713e104862748289000a15fc03481db11b20cc419687771419037e00f8b3916921f5a061c06903b6007c08b89548177068407c8120803f000c3d3801e80670f1c330896e803f02ec034801f117600cc3bc801108de1dd4035c01d007a4692019c069003e0c84002857f09b2007c01980bb00d615fc26c8a23194a28a2035c4e921ce01ac65288fd13da32d45f5401f80d200cc00f80bb09d21df434b91b3000a42b479e84d90afe03042fa874c8067007c05d80690efa13a4001854f0f4e006c06680330d2e3a8c002905517fa15fc4be87be806701a400187a7019a02ec3be8033009d007e00187a7018602ec034877d09d2000c4408f090a9e033406f8779000a01ac00f88f716663a8c11c85aa81bf01a400180bb01863c24066854f0efa13a4008804f01ca24247518973051208e2061cf090176288c00184e903b622043688a15125601a450c891f021e033450e907509ae276463d87790b12161c0088d251d1e3ce47928e2d12061c4c2dd814b0f9e0ac41d240bb8006037c29a8d1701be000c29a8c8f00d2037c00187a7019a030c15980050afe1f043bb80bb0b6e16d409888fd12163acc3c08b1d0b2609b41b28b4d07221104105894b0fa62afa105c6d718ce3a2a098c00300d2037c3be84e90566001406187a7019a1f043bb80bb0b5a3ccc1f688d9186221b409889f3063e283a05dc8d90afe424415f890916921e046338b4d017627c206fc0df03b71e9c00140df81860acc00281db01be0e9a0edc0031262076a06fc0c3056601a4274820b01be006c72d40df80d2001406f82fb12fa0c8217dc3111479037e17d8a1881870acc002806901be19bc340832b0186286450e8a2905f725f451240c381be0cac3448681056600142bf84bf069223f447b8cb51666107c26c84f11b36030c17d838c8657037c344868100d2000c175c0cd226d037e001877d01be1e9c85c40df800639b417c82b3000a01a489b82eb0afe000c3d380df00d2286450e897d224a289217dc5b1166620b4592862d0ad6200c09942eb8afe13641a488fd11ee32d45ce8b33083e2fac2bf84d913ce278c4ab83f3001a366c1c385f0841719bc10542b380061e9c3bc8d2500221dd4095904b0efa2d24072916480d3000c2a58069052b1e9c5af83d283b7076c4ee831b1429076e0ed89e713be0e144ab41db8afe0d2418888fd20d628d2034c0030a962d7c03440df951a28a400d80df13e501a6001877d09d21e9c2a5829503b6000c3be84e90f4e152c14a88f3226d00ce3bc80050afe0e9c2d887770201007e2bf84d900d223f465a801f11ee2ccc1d3838b0b6200cc1b8429596be049a0edcf3d123a0c943a241758a962d7c3d38126803f008c00f84f4826b22146ed4111825a0d8a080c12b189a1f72074c5bd08b5000e0018df6817b2a8c5538a070c9e2a9409586c1089d000e001868d186e02f455180e91b0e13a41448f07027a3c8c37f40e9817a13a414480030bb227ac2748f07000a04f454280e9189e3afc510834f121632d43db8c1081bf17d45f640bd81be00142748cf9027a2a1439e8039144203a405e40df827a1de401c801102022882001c0031442037c19389ea81bf043c274877d022214f409a8a39120e037a09ac003210d04460018111144213a4542813d19f202f43bc80110203039419e40bd86ba24ec27480051e0e32bc4ab86ad189e02f41c48385070e221424f85f10019000e3be8175000604043d7400382ea044455386810006220c2e5400389d20a2478380051276043c5d18135000622120bac2d709d205341448aa3000a3c1c5508a630c8e) (q (ReplayFast.packedGroup 6 0x1454e807907260a5203cc19306fe0a9c2d6884519a60e7425880791536059c54a82bf0b5a2c7c04542bf800a2a7432f8645140a18f454b4167963e059a03cc73d000a2a74026833306522a7c5028a1f06d60bbc0e281e50ede01e2153c4b5054e0aa40c98012854f0a9c3d2804d153d0a9e25a82a70baa0eb439c8005153a0c741998335057d0a9e0028a9d149a0a9c18e8a37066a0c3407e89e8857f28dc50289e9040e3f52159c6db0841091659f8ad71b0101361228a93009a07b453942b196a6201a0f6c005153a0ccc19a8a05039a27a2026c4e9152609140028a9d03da013454a81e505e602d418e8335146e27a421884a7150610b45308f7d0c821a143398bb115362a5c1dd8b9310aa2a62026c005153a0a1c0028a9d052a043c1228a9303da086c2748005153a24dc2188a83085a013454d829914c20f1c32e8769011e43ec47488ef0b0e2d244328963084210a20f6c00503da2a7214ac31d146d0a1e19a89e884bb179c38b82e4848b001454e8329143d08e614781fa82cf001454e816703db0ccc502416782ce001454e8329066a287c4f481e501be3dca0b3c00518b22a7201fc5e71c6607b42368819007d05060028329153901360028a9d0da2195c541876911d22d2459c81411fda013449b816707fa001454e876911ce2ccc0fe823f060211020b3c005153a1da44748b4912a105062c48e910f11033e27990fb018900ae3388b7b00561b843738244805719c47b4854502ce3f7c01583df22e205045bd8f7f18ca3ee40678b870f51059e33883df028200ac30e8403047208947e8402b8ce22dec0a086fd00560f7c3768d391f7245c412f8d1304ba059c1438403019e31942cd877a850f050433883df0c3a2dec8cc8fd10e9e34320b3c77902ce45ac067813b0166063c1a6425d8e5a0dba0b3c4ab08c500ae0b3802b18c905063388fdf07be18740a081df1bc505063388b7b04ba1bf41ef814117a909b63968f5a84bf43ac12a425d8ce23da42a28fdf0f6109167b485451fbe1ea211ccfdf07be19c45bd844322d6128c2414221860a3952105c17313f107e6392875c83e7088427e861e83d718641dd8dc683b707cc4aa8a3903b6028400181eb1465076e0ed8a39014215043d3877d1a2e404a0f9c1f303f228520f9c1f303b620ac105866b00aa1a3441390128417076c4158a3b01ae07cc32085490d1e3a8c5208a3d0bce3264282857b0f260eec5718a4483f3076c2a48f131d46048451c41f3970a076e519800303b50436086850283b7028451c41cb8d1e2e120d9c3e11171066e25d8a7e82d307945a88009174d052e299814a825304a4392826e82a316142c190150e16242c484890d18622d2441f884311a62e340f88df507fa04b4411886908f215bc1698d41048a11543bf848f0e81052e204867710963d944564121801a0282089c68307be14fc26780e50892078c02140e58a7e3dac6d140df81a62c3a06ec44d0afa15a2061c8af12122e62035c541052901a64598c31121a114c848403d8bde16b42db85b508a61484618880907da18bc27284e703f1003600f806b155a00342a0803d16be01a201ec06b003e00f40068775000a030c00890d501ca24240058a890f4e042a061c777007901ae3d3803d00d605cc37f406b801a15045af800d0a821e9c01e801f0efa41540858bfd07ee0c44809876d0c821dd400284df00d6002c80a837f15620c2418385e7088901ae81e8004807b007c006877d003a2bac47b8b33007a1e9c02ece7f2122017411c403d807a007c00e8aeb11fa30b416b87a7130a0a1c25e403d803e2ab401e806985c61faa01ec01f001a1e9c73f8005003a2bac47b8b330efa00f475f8bfd00bb3e84085401f801a150468b800d0f4e1504160817300221de40f98777007a007c02e880f201a054447e88f718622ccc75f8a031732368c46c405d8f4e0b5c56d402786ba23f44858bdb0f06009c2c287d2803f1e9c01e817300221de40f9835d0a820b5c2bd85a11ed62f6c4d48c4f04ba23f447f88f707120e1c2d685b10b6a30c44608b3308ce209400f801b151a2afc5888b9906aa2eb446c401f864a280c50685210d8217bc85f83ed1ca218ba006c003051229e400f800d00d2000c02e800314020b5c39e8151212e1ddc53d4069800629cc3d381132162345a006c0030efa0032013c41f1c82110200fc003003e29e43d38a7d0e161b0489c86ff14f5007e5ed88f7166623fc4698003051229cc53c801f14ee009c02ec7a714f9009e00188f914ba19343859015183229c40d98a00803f000c3be85fb001b1e9c6f6400383b6007c034877d09d2000c013800d0a6a033402e800505121de45b485bf1d46004429090e511761dd4207803d00d6030c47e890b20e62bbc1a78c9f02060bc40b4850c8187007400f806909d230b486b81c5191501ae00e88bb234a2ac202ec06903b6000c00680cd0a6a009c3be84d900ba23f447f88f7196a234c599806b14ca2ac44f6874d012a02fc0618ea30eda2ab432083f51c82107c0fe8f051c95030e1988a0880d701a40ed84d90afe01ac75180c315fe278a061c57f199501ae3be8afb20a901762bf81db004e1f743bb8f60801b009c0ed801f00d213a40068a8d150e297c03586d10cb20f1c002842d187e15fc47e8c2d196a30046bc400d804e076c03484e909ae) (ReplayFast.packedGroup 6 0x3dc42d689950b9a003c7b5824906ce079c1a68e030d7a3cfa00dc01507b214bc4a2850513621de43b98da100321ddc03e839900362c4428c818d003d006e03e8779128a1dcc2828777002e328400d801f8b4e03cc0e382550c3e0bb41a6401b86463daa00ac02b002e0054476801b208e015400f810700fe064420a8fa2803f14bc8e0401b802a23b4297802b002e006c7ec8e3b108e041a00dc01500360774832877911da14bc0158017182a085c040807d082a148444f85cc8037007c3bc80050ee60144015801711da14bc3bb81db00ca3c6c1f081c70a023f6430c857b0d0204ac00d8a21058644a479f8aa5127600f455140af802e076c1888416803f0054015801711da14bc4a28e3b108e041c60a80d5008e140c0b28122802b0054297802b0eee005c00f8e011e920c5c2828503015e017c2cd816b0b4220840408255073a0d32057c01f1c02056c03283a1003e38043bc852f0056005c057877300a2146c0068416815f14bc281857b00561ddc00b81db0b32014428d800d0f4e3d4c1c28f5d0875007e297802b1622149425888ed08290056297802b002a02bc05883170bf9005600f87790ff600540c68b108057005c13082ad063e045435e814d037600ac337881b0c360f841ec88e303d214bc132834d0276455c39a90050a0504ee0a682ad063e045435e81bb04c219bc30d88e3002e00ac40d83d903d209941a687730ef204ec108426597fe0e6486f42118a5e1fec0578b110a36174c28141e984ca1ca437982108377045418f82ad0eee0074153414d8eee04540a6801d00a21e8409580a10375053608a86bd063e0ab4130802b0cde206c30d83e107b21b4c13d81e906da09940a68cc6822b045418f82ad002e076c5108313140d06ee18f82ad037504561308541191e098418f82ad002e06f41828115206d0c163bb82ad063e02843d38779000a04ac5f7830500350cf63bc8004863f005c15682610cd62552156c261055a1dcc751854122850c566af87ae85ff287418a89e6855b098425780171e11098614a831f14ea005c0ed8779000a09843d3801703b60e14156877714f604ac53e87990d8224344698ea318322802156c2ad14021de4002801703b63a8c1308a74855b086c1928a1b007229f4333865b14ba0f4c53b4261870a028400185350a9e1eec53841c789122c1a0adc52f1189005e3bc8016829b05ac1be4017802e0a1a080caa515462a142f79102803f056c0af8cc6802f05343be80170202007c3bb81c70a5e241c061d001003a2a845528aa3140e192406141c78efa071c4858c311b123cdc21b41c7827a44c20a6c7770efa005c3d780170202001400f8681029a2a945318aa30eda14bc09e8a85207a33b20a6c68120e10406080801f029a19d45c291b3226d05363be80170f5d04060a68017800a007c3b38541002e040475187a7038e0ab45048ab111ea37740858a870ab21ddc3ed41c789c2007a080c01f0a82001400681011a2e1e9c03588d9038e28946c98a2913f21ddc15a8f5d144e1d0c42f8830838f007c2a081c71ed609847d880d91e35071e03188608203007c00b85410efa001455687a70eda0fd4558864102022824156881518322ff442f8777155d04063d38ab1155a3e84025810b12fa2ff200bc01f0a821df400285fb0eee00740e3800d2002005c3d3876d1e7a190419e805c802f00143d380168187036c0614017803e1ddc0e3800d0bf615043be88051e7a04043b68bfd0d32028c17f83bf06ce003c1c98016838f17ec2a091b30f4e0d5c0de81c7020304ac2fd801d0b623afc080890b121215ec6168b490a021e0c1dd834f0f8e1d420e3c12b0bf600745468a03151633840e383a6837b1e9c0de43578efa17ec3208d4911750cf659980b6860b3afc484890d1692234c5758b34824f003453a401f8eee007c19e80510006280409383050f4e0d5c1e985cf1bd90d5e00180cd06ab0cc44f241278ef2007c19e830500a2000c2548a7b14020d5450d87a7024e29f415a8a5d0d82199c83f43558ef2001419e805100060c145388a7b0f4e29f43608be112990cf63be80a1065b0a5453a432b81c20dfc195401f8ee6007a195c83515090c863be831f814229d200fc0510006007c3d38a74803f007c0288003212a0c146f68ea30cfa4504736911a860b014408bc00314e9007e0288003212a29d468b80510006152c3d3801f022e286a00fc6891a2e39b42a587a7003e01148a042a780a21e8409580a103772a9c55081bb14410a5600182878ee601420ddcaa5187a281a0b3c01114b10506228844d0f79033e0048fa909a901e621186010fea033a026c2c908f500165498005153a0a540268005153a01e460d8286809b001454e81bb0e7a0504730876911ce2ccc0dd804d153e0c141534141809a2a7c0a08a1f000a2a740b38fed06660cd450289e91ee6079405a80d31efa2d44320861f07762ec2182c1bb0e7a00143d58773203506ee02681bb1535059e5398005153a0ca40b342fb8a563c6a171c89b05830fdc014c4410052154a15fc54310190ab63bb801c854f3a9c3b78a9880f3013403c41ed855a201a03cc1bb00f1059e0f68a1e80f301e454b85ad153600146258a9c80f301e40028a9d063a0ccc51b8ce31409022e2eb875c80f301e415280810326001454e85d101160e5c61782868117))))) (q (q (q (ReplayFast.packedGroup 6 0x267453a401b970a1524006801511b6035c601804705e23de421e400f9bc600360508003002a00443b3800d07060d4c007801b143600b401c82cd1d4629f453b85350da23ce485987db0eea12a2016c0a100060a2453c8005005a14d42a58a7114ba00c61fb8624805b0284001877d0f4e345c6f6401b801e0284001800d02420c9c62189e4801f0284001800d1402003c1928a1a801f0034050800314021df4007817503ee0d52007c00d0142000c500892f002a0044538833113ca39b432087a714fa309453d800f051229e400284a9085a00c2007c0a1000600343d38a7d002a00441a98383218e1dd453b84a90da242ca006c7a7001a003c2a080a10efa3a8c7d08d1702162ff2007c00d0a82345c0548015002202842a0800d1a2e3a8c7d080050706002c4848b4912162e743be90550c4a24d48038f75155900362a080a1002a0044006802d001e05cc01e846f04161ffc6128a270eea247c28580150022028400287c30b62323c6c9801b144900f6007802d001a00fc01e873e807f142c2a0876d0cde11ac3a4403d9056005400880a10a821db4320866f08d600142d884df0662245c4f780318e16006e0a89138801f00b42a0800f00360014235876c801f00b4006803d13f201542a080a10efa005450189f900620484051866f1e4e2ffc6be800f0c721cc43bd403d801a0c941758a1c8037155c016800d105600f400d8130807b00b441589548063150405583e10b1e368470e8015019a16fc3ba8460803703342a080a10efa00547708f1b00c6129400d877a805b1cfc006810b01421df400a80110ece0e0c1a9802d140628248b990b31e721f848e6402d802a00440508353070615043b686991176042c3be876706320cc415a81db009e069c4f689e70da236dc85987db0b6200ae3ba8004801b1504050877d002a01ac00688f50e7e1d1419890c51806397406b8f7904f60fa4284400d80d602843be8015001a06f4027400d81421df40068f3c803714d47708f1b03ce028c3b68c8f0c2605842d78031049a070c2f282091499005e0df8270802b0a5400b8321002e00ac00d85fb1bda1ddc00d8051002e00ac53d8779002a3fec25487e31e59005e00d801500561ddc00b804b1bc201740258015007a072c01f87a100a21ddc00d85fb003a00b40158c29002e076c323838505fe155405b404b807e1ddc00d802d002e076c025864707ee4262025c04b00bb00fc7d08a62809700fc3bb801b0bf600b400b88c8807f1e9c01ec02d003617ec01580150eee04ac01e803f0f4601745fe83ef009500fe00a8a85003600b42fd8777007a21fc553864300d20014095802b1852005c00a81db09be1dcc028813d007e3e8405b8b9b0a22152404f403f89be190c76f88fd11fe30b461886111012234c5898cbd05861c3401f40af8982090a034c01b0bf61ddc057403d8eee04ac016801b0bf6005c0ed8069007a02be3b9904e80d34304050403d8056006c40287770256005c227402d80562a8c00d877700562adc0168ab90d7e30a42fd801703b6150405087a3001a2ebc79e8b331bba02da016c7a700562a8a00dc287002e076c00d802d06221ddc15b8f5c805b005c0ed8385005a242c5ce801b007a1ddc00e88ed002e076c1c2802d12162e7400d803d0eee0074415802b008a428c4aa403d8eee0074001801703b60e1400a802b0ef210b425490ff0eee00ac7fd8779002a005c6f28c608037005c0ed8385005a24245a4890b1862000c01580150eee006c01e80690ef229cc4978a7b14f229c481687810f0601646788c710b0a0d7c167814080d31ddc00b81db070a00b400d890b1862005401580691e323e8480e4069802e076c1c2802d12121ddc5a48aeb007a006c4858c310056005403487a7015e40d4133843a815f1de42a08c31002e076c00a802b0eee20ac68b88ed0dbe0c646ca4069802e076c1c2802d007a006c4858c31005600543bb88ed020100f601587770ece1f6c3d38d88805b00ac00b80150eee164c82687a70279006e4848b490006005c0ed8385005600543bb87810f0605541af801b0ef23fec539892f14f629c48168c710b06114402c802d0845006e4848b490f060d7c3c08155069e2bac45e890b18621df400b81db070a00f46ee854105e21ebc00d8aa0807b15ec01580150eee0cec7a98a25144e288c50e891f0bde42fc6e98c71143211a41fb83fd09ee2d9200dc0d9079d005601e87a100a201a43bb80150056006c3d380c280d31ddc00a803d0f420144001802b002e006c6e1403d850e00f400d802b0eee005c05e403d807a006c0158777002a400400b81db0142414400e8805049500f63bb812b00360054015801703b60a5453e8a79140229dc43584da80371ddc057812b00d200ac00a801b007a1664028801d0a5e400400b8aa715422a8c510864301b62d7c45788cf013e09dc53187410af639ec57140af9abe006a034c01700ab0c440ed403d8b321e9c21c810a803700540158295065a028429a877d030237b200ac0150ef200140158777002e076c68d803d0036028400187a714f629e48168a0114fa3fec46c8069186900f600a802b002e473c82380510006049c50d401f8f420f4a00dc77300a2045c00ac015182a20ac05740158a5e00546d0857b07b214144a28777002e26c43b983cf00a21de4095801b1da6) (ReplayFast.packedGroup 6 0x24243e9880100a10e2e09c81ba87030edc6e8436386c6065a1bec7a500190d8e00683630d7a0df409d8b95020d0df606d81670702061c1b780eb0d7a0bac06680c31d4e24241668171013e0dde0cd801e86e309c4291436f832e1af41b2836f172a0b321b7c0db001a0bac061859f06de065c64c802c86df150c18d80a886db1dcc0b34365801a0d8e0a687a506090d765e291231aa50d5e67784f886ab081c74040af851602ba1a8c3d90c310cbe3b980c2804b009424a41b38366033a196c6c50d860ff2191c82d0d450c862968798863f338c5a28679040e408c082879d17a63f3c081431986d6397218bc0ab02460c944a08106862b210c18a84510ad10c56421884d075e0b4409643138cca283c3348a6a860b03ac06686bf00d50bfe54586bf150d0bb64358a7c85d703ac36080cc82f700747474113895a0a22072c0e502f645ea072c11301ca1bc43f24051908625b470382cf0282014216fc4d91cca3aca166cacf057b036c18c810684db2dac136427f8cee09fa15bc533149a3d5400942a5985e0a946a642918346099c2f240018c560a440fd80010be10abe5268c1a80a31d8c02841298cda04a2156c5c509090a9e2ab877a852b155c2d442898aae117a0a3c557028d00168798004850f117400241398272001213bc459000909d62e1800484e316fc00242678b2a0012132c591000909862c7800482531b8409440e389b2038a12dc54704e9095626f82bc849b137c1cf424b876646b2124d17d0199015602a8100818f14fc06340dd89b20372121c6451be10566341815884830cbc21f423580461802010c0210be508a62a68810843b293481d42198cee0aba0bdc54702f5060e3388182842f1a448bc42118b660332105c5a31bd105160a280da83ef0f9c08041f1a2d202aa0f4cce9013d07767c980ea83b73e7407541cb95a202aa0e3c3b3085506d624b881e817701042a680bb036906fe3968940836b081c02081b4835b010433f81ac837b46246a641bb8af200120dac67f168a06b410c84fa814b19440a983f711ce2e6c6fd80a50e3e1c8416f41ad840e167411a8ecb19c5069e51683290185000e0018daa8337000c0cd419780063d3a0c8c0031c69061e00182408303000c209416d800605b2046c003011905fe0018dca81db000c076417580063db20b9c0031ae10596001918c82c3000c57c415b8006469a0a8c003231505360019148827b000c6d8413b8006445a098c0031add04ae0018c8c824f000c12d4123800641da090c0031809045e0018852822b000c810411180063e3a085c00318ed041e0018a108203000c4a740f380061ec2075c0031581036e0018a42819b000c56240c380062b2205ec00314d902de0018a8e8163000c53f40ab800628aa054c00313e90286001869c813f000c55d408f80061a52035c003156501a60018aca80bb000c3d64055804624fc4a1892f1266191404740518ad215b40bb8f3a809f01dc40383e50a09012e18e8a3b181e28f201fc65d078e322201ec69122ed00e634880410a9a399a016c0031f3e37e200dc0030f65005621988ca8023029c228844d0221003e1948f50801b000c55440078f56000e0068003140e0cc40034003801a003c00d8007043600b42e4800323660c6c0ed400394ea000c02887a1154e00540088aa112762a8c1448d5d0bce001464084d9121624346168cb5186220244698f0316e20b4c10e402d801a166418a401b801e00348e7868900a2000c5a38a74801f003400a801100361e84028813d001e3fac510898900da2422007c00d1542006c3d08051000629d409e801500220d4c542800f154624ec7d08a6307ee0e0c85989891e46189436d86dd1216242425c8b9d107e053c8b08bde803700343d7801f001e0054008800d0706410c4858c3100362a9c5518a85000e043c4be8a630d26327441a80e1061607bc5b887911541006e0068e53000d003e00680150022003c028813d1312242403691431441003e0068a85002a00441c18007021e1dc40028eff106a03845a24007801a0054008801b001e2a141c180071216002c00fc7710009001e00d800d13d6001c642801f095e00b43d08c2d0ede124a016c00d001e006c4f58007003e00540088383095e33e453a87a1198a24ec2fd876f059a1dc455290bd035a28840028d231216242407183511a6620cc6b9883f10860d042fb80dd0476170200fc00d001e2a1400d89eb000e321453187a1198a00540088aa30c9a0fdc1c190931b79003e003801b0f4200344f58015002242a42cc91cf15460a2453a8aa1000a179c26c8d5d1902242c40482cb035a08a40ed4007801a378c006801b0f42331450389eb002a00440038383003e14f4647800e803f0054008800d0706006c3d08007140e3314542801f0ede19bc3b88cef000a20d431280e107da43445f183cc803f0e0c007caa100e236f2003c00d001e006c003801f14c60a240028aa3140e1e8466284a101d5001e006800f14ea0a2400284d9002a004400d87a1198a281c551864f13d60ad449d8aa10bce06d41c1870b190201c428e8229121624244878a851a4630c4404884309c6205444987d9171a07c46e682d308e21b54070812d0a2a143c003819702fd003e00d800d13d6061c007401b801a27ac028800314ea00b400d8de2805b00344f580510006)) (q (ReplayFast.packedGroup 6 0x27c84984950c82193c4858107186233345b28103175100961f6837f019a02f4853809f1a6a041c01280a781fa009e19880a8804b0dfc06683ed017a429c04f8d35081e041c33380270776009469a81070c7207d486f820d183642ec054801f016a13643144027817a03341f690a7013e1864012c6330615005e60d80e50a56397c0518da10a423d7c20a84c70bc9004600b86bd001a014401380bf0f4a009407580c30d9e004460d80a9064e02ac5ca808b8662041a008c7a50186027c17c80eb020216b45268271000633b4485890918622d24421807d0162066c26c857f069205d41d78569072600448d081b7052e0a8c8188641011501f613885c5149a171c072852b1cbe14046d08b8b06ba264410482a704ae077c1274025802e03ac00680bf0f4a030c04f8003014e041c09c807d004a02c203ec167016e039405e83f70caa01f2012c107016e030c36686cf013e17bc080814d004a0f1405e40258186041c09c8167016e1b34367809f0202133c34180af07da0fec1208025077632d426b833d0afe13ba057c09f016e04fc057414d916630c4486889b004904fe1c4838709ae030c080813f0fa6365c220413f82ce030c2c483610c620cf2057c4952126242c61880ae827302dc04f85ef02023204485890918622d241e280bd01ca02c4098808505a60b443e98479171a0fe4057c21f16c9029e06186bd015e03940588139014e059a09cc0b702b2049c09c40af8186029c057816682731ba419e40af817a02dc0ab833c814f1a14640890900da393c055407d849a0cf202fc0bd016e16c481e879e806f02dc75f8c330789005e1be814d0cda02bc00b8fc103c6041c19280aa805f001409f82a6802f02bc35e800d00a20df40a6866d01ba01f400b8037004e057463780a71a72019402f819f109600ba053c6bd001a01441be814d0cda02bc06e807f018600dc03e801702ba31bc610802701d6017c42580a7054e09d40dd813921b20012053c0b100fe0cf41ca857f069a029c0c681890a5202da02fc07f184218d40af839500be0d320afc2a704ea06ec09c8f0f03160c3a017c351005d057633680dd00fa01fc4a082bb0eba133c2f180a304cd037639689411e5e004c2638ff90eb902be1be910d0299017e0c4830e806f0df40a686bd1aca0df40a68051004e003435e866d18de00dc5dd8363020a171c051852901ba092a01bcc6f04f619b4057807f184200dc1eb83b300ca32a431d815d0dc63bdc1538275037500de13d8c6f015e017c3368037207e1b4c032844b0ae100de03f89c107c600dc06ec19520c102be336872d128246647978bc7210a10347da405f8cda039469c83511aca09ec369806504c627047c886f30ae2081c15d80130e5a131c3ae4027801a1e94013405789b20e0c3cf89091086037418a4027801a015c26380510d7a053402f85d3004d017e040872b0cda34d43ae87ef0575009e061814d00ae020403f8051001a03ac08086bd013e000c2ee805f015e09847b5815f1dce08741f691570c820a9c8498b3710f20e1c6188027015502be00680eb00a2015c04f85dd00be02f42f780c30d9a1b3c2468081020202c40128cb5173a30c405784d9101205cc05b8199085e0abc0544199836e33fc5b241738b6242da057c57b065d017e075809f0bde000c06186cd0d9e05340068057098e12342bd81010d7a03940588175004a0cf42bd817501621a0c246808100be136440480af02b20aec3ae84b3088e10fc02183dd1c4902be06191390156049c5ed82c9058e05cc4d488ff0b6e0e1c46080af0302114435a402591fa242c012415f817a02dc0abc4df1d7e16c489f4057801a174c02b405f80c6017c14a40578622015c05f837d018602dc058857b00a2003407580a704ca055c5aa813282af014407580c3014e135c47b833d02ce05d435080030faa19b47e080aa82670cf40b340a789ae04042d88f2302ce04f40ab83610fa620040af8909108646842b585690d4e2134053813302de004c14f830682bf30e424041578b6218c43c2832311ed02fe1be814c80af003402b87a50299015e00687a500a20c442bd800d01d6030c1b7826502be004c1b1809f000605d409e838d01fa02a42ee852107da177c2f782830d9a1b3c05881010d7a015c05f82a322bd02fe89c85ef09b21b34367839116ca02fc2a88796817f1b3c2da85b700de110441487d31ca20d8404280bf033223fc48081571182159435a439189b222bc3da85b52341015e08086410d06189c05e87b50b6a015a1c6c5dd0a45057e028857b020a057c0018175032b04f4184415f80a204140b78311001a030c2bd80eb02020e340a4819f02be1f4c0ca837f027a059c1a9852d13510e36336836f04ca131414a436f8af6018c02f829506de1774051436f86c60cbe001833d02e90c462bd8051001a1af4130859f0b423dac0a680e50622354c2958ee701460cbc1b1c66d0fcd0cbe20a8b8b07d614140f389b08623039418880b7017a030c2d88797121624245ce8b49126a2f6c04f80ab03ce3592188c7050006099e63790852331095612a80b684cb0994133806480a30d8c19e8363065e0b3400e80db0d7a01440018171062202aa028c01d06de02c42bf86bd00a205c40958127135101461b780b10afe13641b1833b01d6027c36780db020204ac4d4879906c2) (q (ReplayFast.packedGroup 6 0x7c44b74109801204240ab8773021a059c1c180b70156033405e801f12fa1894192809f07da32a4083410d82ce0e0c00480ab058a02dc00f80590ede05fa084c10902ae167c3b9815d0a861acc62b810d0a02032c06a861507c2044478d81c3048e0c1c1cd81a122410576004800e82131dbc3b9801f02ca04243b441578012065a0a3c1b1004104e64f3914d13c104661c18a568213239c599810382062a2c5468ec31495040e2d8800b1312432c4a68a5681df002c542409381ae024a059c2b100c9023e19a89ec80ef0cd44f1400980ee00240479158801300242d1808f0212300c06b8e5d01de075c28383d501ea02cc0b18119044a101a077c077011e0ccc503409387b61daa047cc6900ee023c19a80ee811f00240308063021201dc5d580c7008a024c3d28ecd011e1bdc0f98f1a811f0114047815d0466080c75a40ef80ee1e944f98bab038a07944f689b90ede076a049c7a500ee3974177876f038a076c5d581e5066a27cc4dc89ec801301dc0048e5d05e20bbc06c806503c22eaa03bc109027201dc07081031806397413d80ef01260c2a077c10301ae042472e8c0304f633541b980090632043c03b80e105f20b5c10d81d70672141c41d83d50ff2025c05980ef02de051c00f410381520cc40838fa50206002403280d905e1040e030810901520cc40838fa500ee03845a2815705de1dbc08180c702be1dcc184830b01e6408c10182270446132c39d415f80c21bd4079410381521dcc081816682bb0114047823682af0dac0b3806101520cc40838fa50206031c00641038706040c05e810900ee03841988107168a027c018801e827306cc0548331020e3dcc0f287e901b2335c004407782ae01dc08383310152300c06b8e5d0a8e09ec0048cd5236901de08481571f4a33545e1815f01b2031c032820b016e057403b813904ee122c079415f85e2141c1ed800882bb07fc150415782ae040e05b801f0212040c06b80a9008a0cc40838fa519aa1dcc084810301ae02a4198810701b2057417790f103ae01940af82b082bb042408180d701520cc4083800906ea0574280815f8a5600320acc1ff02b227220aec4fd07aa0ac43c581ff02b30c2c116818f05360e6a081c2f305e209ec1b5800906e633546f385030a0e02a41ea8331020e2b643c581031906051c0594157803e04e609c8834821300b46349183005a31a400640f1800615d404f409182fa0242071c01101d602f403580b102b6134c01940bf845a08bc3488044815f15fc5cf40998a6e293402b87ca8103181c30785ed04d2008203fc4111b3a43bc0f783030a51017e020868b098615346858d211a05015e29b8f6480a3192c3858eed15a90096327864b020d006619380a880231af4075800d00a2004418282eb019a030c36286c3003202c42cf877300ae026402f807f0102009408380af1c1636848118325015606cc03b810919b902be057810680bf02644af80e3020e017c057c543004d017e04c895f01c6041c2cf85011c1636848428325015601dc1068b3f00be1cda04cc59f055a14ac65980a300263684107805f01560264050c325020d026669a90dd05c1017e03b8ee10c2e091c78d405792be02f43b98167003e1f6c075859f019a040404f864d00ae382c6d083832126017c1f683f1132206ac3c7812d185602ac07887e90141015e2958254803303ac00882eb0186006405b8099013e1dcc00f81670b62033438385ef09ae1b14080838300ae03b405740a787f211e204cc01105d6030c00f801105d6030c00c86bd00a20c1405380bf01c6041c05e80eb019a1b0c362809881c732a433990850c31026605b85b10fb6135c06681010cce0ad475f89a109c6242c0718cb5173a108c1988d050fea10742798325013102fe33890d107da1dcc00f8167016e0e0c31240af9a82424c2c082d305a20fe423c832c814f014400882eb018600643ed80b7003e1dcc8118b23134100963398354803313a4008830505d6030c0668051001a03ac35e80190b8a00940538ca9013e1c1c05787730a4214a40b380bf213a187c0f281d90156040c16282870336412a05fc011001a1ccc2f184b6815f14cc05f40a781d600340288011060a006401285c5020e029c2944025819a0fb420884050816027c05e864d1016033405e809f0c9a2cdc45a88670d7a1e2c08380a1047a07ac054401980220c1417580c300a2003435e8025015e05640ab815d0e6610545c580a10032187c115822703c61dcc1868259020a0aac009415d8c660c1a0abcef105c2055a0acc3ed01d6102404f80ed212604e61c1836c815f00441828139221e0044399801105d604e4061877302ce0e0c05741398022003402882eb01861f6c18280cd01d604e408383310b2e02a20abc107109e009a09cc597017a32a404f864d0272242c09fcc8106d904e605484e9186226340f78156804b0044006805105d6030c27480eb019a0c141bf813d21ba009405780bd0272027c24a890b186204fc326898d0b2e07bc0548157829a0c9c055414d83ca420a09fc107014204541ab8026827318fc56b8b3f1b8a3602057c01101d603341828051001a1af42998dbf013e12544858c31015e05840f780bf020e30bc01340bf8d1633342928ceb020502be32781070b2e02a419384a7015500961bf80cd0d7a0fb401284090802) (ReplayFast.packedGroup 6 0x4fa067c0eb1d4e0ddc484408d811a349c04680610232015c02880871756033c27c86f707ba45ba046c11900c2014402b8121001e03f460d803b0379021e2998671010d018602b805102321dcc3b78009011a033405880b7002203ac3ed816709ae3204484890d11a6018406a80ab1f16027a030c121020e0cc460c80a90c820182046c115011a0ca482b81cb177e321a046c11502422eac06786f707ba02341998bbf227504863458790822b19c48928d271756018637c80cf00c22e1a06ac0ab022a0c9c06a411980a2015c0cb84a7059904461938325015210c40834103801e10c469340ed84e21482043c4091e4d01c60168c0b059901a61938123064a02a40d6810680a31dbc02b80090ee6014403480cd0fb601ac0bf816700e202ac043801e80e3002402b877300a201a40b3817f00d61f6c05880cd01d6004420d82d701da0e0c64090db00e2242c484890d185a22f446988a5028a1822034c069024a04442998d2702a209e400740698a66040c6bb833513da04643208069081203ea08cc8eb14760ccc2188a088207040c03481910cae058a081c41b0206048409e8a5521961da44738b33131204642c9413d85ae1c2435f813d121624244868c2d16c222f446988a5029a30342d2814596161d048c8848f035e21d209ec709190235ac753837f1a9a0de2090ca5702423204475890b14822d8419a8c0d13e610c45074121a0ae04844858b61181a058c5074121a0ae295c4c481198b5a2ba2081d0cf19a2242c5b0815f066a2792028c7730012040c800806920ae0144080801101d60334058806b013e059c1c18c8100e2074c485890d186204c4142816105960b4416981b480a3415c034811900a205c45574051a0ae01a402886a514a90146034905702321afc5df85930746014486a41198d4a295a081c77300ae106c00486230206040407580cd01621f6c035817f016e059c26b83831902436c038890b020e2e74404818705a20b4c5a28d2d1985040e3b9805702320514081411982ba04f400482ed0ee6015c3be8abf1562046436586c902d22afc55885e914ae252c26b87691ffe3a4c47385bb0b720b441698b3319020564090416f87821f120aec77300ae00240b7815d028b064432b8335063a27b40d6814482bb05740ee81db066606b4506415d82ba05c684d8bbf1d4d05763848333066a05c44fe8a030eaa246c500838302b905c65df8d6b190206b44f0416f8ee6015c004894b157e29f45588a8d205e295c08c815d02d306440b1c211066a02ec4f9415d8bd21da47ff8e9311d2239c2dd85b905a20b4c5b38b330c0e32040acc3c10e3a1f120a8d057001e07a42fc8196829b17a4579413d85fe2a32092c329144504461948a2880af1dbc02b407f872604f43978411048a345203dc125068901d61998335063a28244f68431147501be500843113c9005600a872280af00243b9805701d629a455f8a5514f6432c48888e716661e642c9806f03ba1f7c10a406f81d624444738b3311d220fc5b38947155e01bc0ee8215151625ac0ed406f878e2d740fe866309ae08fc87d8bb100de119c2208075105235e45f4855d0ec23754275405782ba1dcc03d81110e12002402b80bd02ce32041c1890b1212243441b8c3111a605343268667013e041c0a8807e829b059c0088c19020e01fc0a8809f02c2311c1bb81ef07da0b142cb814d015505463398d3505c20aa41aa407f830e036c1bb809f00fe07940cb407f8ce601fc03390d080af00240a8864106264574331833513c6015c58681e51ac505460a88bbf22690546004870902c624444738b330f2e35ac0fe81510b5a24444738b331d4e05f41bf88ef11661c24475850b18360b8486a85ef08ea40c42b081ef029a05620b1cbbf19a105763b9807b02221c240ae8011017a059c640890d11a6058c864810682c702f405b870902ce32044858c311a32027c1c1816319520fb4312801e82c719cc06d819706362b4c0b880a9090e05a20aec77300f604440ae86410626198c1948f7d143105763b981038ed2239c5998103003d04460668119022205743cc890b16c21da4189915d160608420aec0cd0e0a415c0ae864106262dbc108415da0ae1c14066876911ce2ccc1088d3502a30ccc89d4111819a0444320831306523df45144111951a04640668fff0b62007a03dc77300120594088807b0022059c058815100d60e0c454896e80f7057403d415f94ee30344758a01086228ca0aec8e7166623a45b391350e123a9c84d8bb919a104460b28773001203344a58a6b14ae29f4558851f078e17a447488e716ce2ccc08888a519021b2c38e801f09b2120487d83fc824329f44a580cd020640bc09090fb0b19056648888e916722c6c4738b33182616d426c8ea702fa1c2447788d31b9222cc8c881fd0652120451283fd2062311c7038581036e07ec0e78e4c82af0ca450d4111849229f2026c2c7009903560d680a880130354004800c82132a8432e8a6280130354004919481ab1e940ab80d5021203f42cf852b0a022b7c1d980a3047a004c65980cb04120c2a086c00f02210426004815d022103562cf8157021214fc0048e0b0a020f443b9810d022a044406a80cb0082031c0ea815882230064055410d821214fc4af87730b3e14041dd8009003e1dbc081890b185a0ca45118a271792)))) (q (q (ReplayFast.packedGroup 6 0x43c6938333007a017c50c83f70ca2054c08480a511de239c2dc8865166632c4014403d8666349c087832901fe2874512805d032e0be439e801b1446015c01c8a190ed20fdc08480a511de239c2dc886511662ccc4da80288073150c01c869104b6168401e40a58212029207fc19700ba03fc08880aa81ff03fc02e418b86b623720c4c72d1f6d0346336875d038e31ba026c09f0202030c0758011000617bc57588ff11ee230459990bf01a21abc20f8ced092a0a2c228855b08b601342b141858d0e1e5a02fc683099e153401c8035008212cc298827d00ca068c02f4017820a0e5418440098a5614041f08da11cbe005c2e2800917160a2437087270d7609444c8417d8a6e3c9c2ff83708073133c01c41798ca619444ff4089811233cc0bac685199905c63e98c6b07f901f659c857f17da1ab201ec4cf0d22010401e825b1a423e22004c00900f900be004802e82d3002415341658012069a0b1c0090ae50586004818482bf002487c415d801205d20acc0091349055e0048f7682a3002466440078012001a0a6c00915850176004805c828f002452240c38012030a092c00913ed048e0048a808243002455e411f801229ba08bc00915210386004837a819f002438040cd80122ad2060c009142502ee6768f971212394480b40a18dba0aca048c76305a60f0c287843308ce3414437847d08ae0ec200acb9b1666137c2d88ebf164a0f0c61c801480b72e6c59984df00b602440054081883e14b434d848080d300ac00e405b966600942968ebe807f133c33b826e804b2e6c59984df00163afc1e183f30526005200dc00900b6006c08b801b0156016c012806902c90096004801b00d6030c02d80cd0da202c4055812700d22bb40ad88fd127a30b465a82e71ce6181a00dc00900b6006c0ab812500b6009400483291e790096194800900b628b40f88a290da2065c0078d27066602ec4b58a190ed200941e3803f11d243ec2c38b671692020202dc0a100b60032050c05b232902360048aaa80b7033c03580a1013e179c05880ab00b602f40ad8647011a065c8ce84d709b202dc1388c1b0031023632385e701621d8c16d82dd1681016e05080cf013e02c4055806b032e016c04684d709b202dc29982711aa20062046c197016202ac09080090bce1fc447b80c30c92041c0468e270c062baa046c0b5018202a42a68041006a023408f83ed016e03843b241218012030c05885e70fe220bc47b88a30156048471381270c0a1e0a090c0090bce030c173860b09da2f6a02dc009099e027c2f380b101861d8c16282c705920b6c16e82d902ce016c3208649020e048436e8ae107760c9c054854d011a08a401e41218012027c2f380c30246048447e87870b1208d45704121985a32d4306812109e1016e00482d905ba0b6c16482c70ec6179c05880c31682016c11a86dd1b5e162a02dc0090ec60b7402d80c2828b1ddc0b3413f8b0e0eaa02dc05b0b122f72086cb37131a1254147850e821316ec7ff817919b5033e0678a77014229e450d800915021914497813f0ed1040e2bf805501f5033e1948a230142015c51280cf01ff040c0cb40fb828a1da2079cb011f0609ac0a340cf801228b448f8a1d004a1da46cb88e911de239c59c8b4911662ccc5cd85db07860b9436e849d0485028600480ff016202ac061810d019e14dc05080db058603cc33c80fb013217fc008817f02a103ce15e80a192d60282067c0ff0156033c0cb8db30141033e07f80b1016e135c055806b021a00440bf819702b202f40ad80cf121205340838661021203ca0acc0bb0141053610381bf128232447ea40ff82ae0ca407f40998e4a19e47718887013103fe0048a2d123e03fc086810f0e7a053447486ad00550206040878282a302bc1b840ff865203fa0a2c6ad11d103fe086814d11d22d9c5a480ff143a00940a2414d94461da4606865d13f2286405d8196828b00245168a271446247c47488e716922ccc5cd83010786258c19f40ff801228b400e80ff187e28641388ae8827f23a40e4806d14f61ddc52440ff8012288c516801d01fe2fa209ec31b01b5048e3bb80108243162411a410985ba06a2079c06b0162056c87640ef854a084c617409794a229245f48a46804b286c26b8a1c80131dbc004401f8e4a3d6a004c009004a0032004c025021200243b48641232a0ccc7be8a06801300943b99109149e2a9400f80090212048453a84d901e61bb447488e716722ccc75e8c81083e03bc3368c6f0e0a14b41dd8b6f0c723fa43f9832909de13cc503820d012e160419b80c4824300948c14109804a00340128aa10212009400f8c0d2326281c18e8a39040e0484185832b060d04260128123154a00944738b3319da2a8c01288e716662e8451c8025154203cc09e8c0d0ed2281c08c8108827b00944738b33131204f2091c0250246464c4738b330ee63af2091c01f004a048a09ec773149d048619a8c0d024227aa091c5b1150a460c1999159024325ac5034119840e09fa079c02501e504565ab893281ab04ac3cc40258f4a0092067cb6716722134140860c811b085c15740878c8a424a030c00f1a4e2d1407c81be80af3d5c5114051863a28c432e8a3a804b002402b805100c20234066876f010e027c01280ab06da0e0c16280ce804b00443858121020e009460c88cd1666) (q (ReplayFast.packedGroup 6 0x13640114035801e0a64009803502be04841f68086814319e40be409b8a6e03da04cc4cd0bc9025e3209125230101f619e800080bf2ed447e402594f2191453b40239912008c07d401b801e3a344248bf48003001c007800100362b3c74e801b0002017402f8acf005a01dc0488013066a0144012405f801e2b3c01680130cf201dc29b809901223a7404b890912e616b407b4013801e19e460580130dca02ca02dc00f01923d0c08e40478bc2003a00dc00f000241f45d5805d00b619b40658cef00be011c00d887304da08840d0819d01361bf403280c907ae31ba00dc00f0cda33bc39590232332006c184405f801e19b467784cf0a9a06240c181a101f2032408e405b8002016c83e805d175601bc060810f00be0d64012c0250ed223a4015809680bf003c33b84cf0a9a26640c4844b10e6068407c819306fe04742f280c90af6100c31b8d610e0a058421d405b80020c7c5d5804d9a9a0a948118cd301fa2d3c06740258002188c39e810b0ed223a44738b39169201f40c586ad14e2297453b802500b60ea40b8400180022b3c5bb804d23060284052831d009628bc51e8923146a28ec3ac8a3311d223bc47385e700bd0286007802d039a2b3a026c00f00ee00b456791830a6e013434281e51c9e3f0406f82f7161e1af41a78157034603fc859404da3062b3c016807701220cd439e831d009628bc4918a3311d22d24356804c812307340074077863a051a000c05d00022eac00c8f8d00de03040079133175601dc048864100da194c6778fc1099e153481f89fd00ca04dc06981a302d6026c2f280f50b5a044435e8f2481232eac03b9133021e1cf40fb876911de239c4328b3311360ccc6588a0101da03ec4ff800f0d06133c2a6903f00563f04869806500f316b41484077a2663ba40fb876911d2239c5998b491672226c199823f196227f45008a0908ce3a3c2ed80a080eb0ccc500406f801e035c72e8c0304f63eca00cc2a5055d0006007805d05f2086c00c8121066a04940e68299086202940918159023e045c0b180cd23021da46cb8109183a179c47788b30001006600c806f00ea031c03b8645014a023a03bc00f0ed223a447788e711662ccc03b889d03ca076c6ba908280ef0cd459c807d169227844f389ed13ca0ea403b4075801e01bc00c821b00ba1cf40878299014a460403c811500e901e601e876911d22ce403e88e7166620fc5a48b6714a62ab45338a79151243541a98c8107520bf426b83010bb608fc6ab88b100f20a3449640758ed223a44738b3311de22cc4328cb100ea29dc5438a65060203b203ac03d196220fc5a48b670bce312438b807507060d4c4c4809101da29c43548085078e05dc079834281db08fc16040919692258c59c807d14ba297c03bc5db047e097203ac00f149240ac52383c7028501be052805d0862031c08d805d0862006439e806f0ed223a45b38b97066a0242037c03d0862031c285821b0ed223a447788e716ce2ce45a4883f11662ccc0768077066a01d465889e100de179c1e382fd13120e0c1a9808508ea03cc2b08177068503b6015853303b644f40764019801e01740e68feb018e006408dc645011d0066007805d039a031c07080190ed2239c59983350271006600780e1039a086c13080bf003201da063c33513dd00663b488e7166623bc432873d066a32c44f089e700320b8a05fc00f039a14fc0f68ee103fe075c06382b9017d038600781cd0a56028c770805705de038415c80bf03fe080c10e40c18666030208ac76911d2239c59c8b9b00fa03ec53c8a71126a2972081cfff020616c453841118d0633aa086c3fd09920c82017c00f0cda3474637909d0cda032c1328d6518de037413a80ab037601941eb802e803f19b4065881d04a6007a04bc01d16ce2d243c18ccf06a629442f4809680d302041af8170805316142c183fd00d200a2085ca471492223c528402594ba009453840ff8b5a1d5a067c00f1a9a30bc1068b6b019242ea065cfc1001d00fe26786770e4a07e46b0803f053a2142059c00f099e1534253804122b6112424380ce8027003c26786770a9a010401a8f350432100c00980c90235024e0078f6b01260192009c72d1f56004a055c26504ea0e2a052cfeb001d024607d89e4807700ec5b540899efa003a03ec115125d01b60bc8a670cd2282a034c2d308f1018623b86b880bf2d9c4268b33173622c432285e71166373416983c308e63f2c086816f0121015e00781e103ae3dac059404d80d23a3a01ec2d7001d00e63bb814c8053160c2c283fd025a4412007c00f000d006e20680f4803316ec1c7879a801f065c007862302ca00640558317064a0c9c38287250e5a042c05480111faa0e5479c81668033065c030800f801e02ac00c80ff001e02dc04f80ab018601740cb82f9064a049c083801b00be02f41fb80290162135c6cb803901d600442f78aeb11fa23dc5ce8c3102622ccc7948b65058e08e424a4039816202f401c888502e600aa01cc10101861cf4036807d026500a6014804d04c20222014c6850dc20d440ba861b0196078c7d9401b801e02ac192810701fe02dc04f8101018601740cb801b00d613a401c80bd0c8e00a407580f1039222ba014c00f013e03fc05b80ab00d605142f38383058a0164015400f801e0ca407f8a1d144a01740cb82f90e7a) (ReplayFast.packedGroup 6 0x13c0108009001602c400180b70b621ddc00d40038002013c010800b016215fc004833b013e00640758011000617bc0c28c3f087602bc2db85b511fa23fc1bf812b070a0e1c65a88c11a9a109c35880a90372021c05c8eb08037004400181848017000400480210016027c00d8107003203ac00185ef001a039405e80370002002c0068009003a012c01a809280331ddc004c001009e00840058167001202c42bf80811e46030402e85b1020e02dc09d8019004d002600081670016027c01883831902242c4848c31169220fc0408029016e000400580c1020e04ec02e852b0012028c39340318002059c010800b013e000c3708ff1017a0e0c0248031016d0126000800300161b84382802100ba14ac00e8063006a0fac04982730d763f0c024400980161b8400e803507d635a4031852b1fe20084051800909fe01b413983470d760126089852080530004027806906a617ec39e869f0dc203047f88107017a0f143b08b551d1e36ec1a1814f00c1008619e808e8017013c000802900d6008405b80910b6202c42bf80710eee002a014c001009e01a401080b7012216c426f800b0676027c03585e709d21ddc0758011000601c46768d410b0a160c4858909185a30c45a488bd01e2258c02486b10d5e014c40b88290372114442b80bb0796192403a860c8043000401480a901160004027806901220174014800b013e01ac2f3802100ae036c095877701d600440018495087631c448589090b0a157c4048b4912da0b3c4b1814080af14ac05980570146026c84a808d034a3dac52680988043086c010802d0a66028c84a82b68043000402780b10afe136403585e7017a056c03b807d0c8e37ac44686dd0db632d40d888fd010a0082014c0010016027c035805d0052041c00c807281230cf4005407381b601cc3bb80028053013c034800100ba043c005809f0e7a024421880b102560cf43bb86ad01d6242424a400b800200a4054800b0115022602790491d1d0166000802680530004027800b020e01740b3806b059a006405b806f016208140278069000202dc26b809f0c92179c09f851d02ce020434f802902ba3c8c5aa871f0b7623f447f88f7086604c4458886f05a6143c0c0845707820ec2014c001009e01a404f86490bce04fc05b851d11c2162421080290b7616e42334029809e000403480b7013e179c4c48f251e46242c36e86db0b122e7409883fd1bb60b4c16880a68017000404f806b0016022402780010162059c1a985e705be15fc26c8eb305a60b440ae8f2311fa1c7c39085b7196a24940c0400b80d2013c000805d02ce020434f838306a6027c03585e7011e025c05b84df0b6201640058f251e4605b4168890b12121b742bd8b9d107e02fc0148ddf0179025e02e809101c200b2047c0010113059c01580818002013c00880031e7101de0008077016101f600080b1116e02f203bcbd9017901c6000804f01d6000c796406980020402027c0c3000300040384023847e14b2000c023005a013c00086412249013e0118bab0002190404480010046023c32280c6802f005c1b14001800e000401180a517550116064866d0e4a04a46e781c70c6d007629580b305f5006e0128685018a188437e8077012d00060118001066a0492000c0070002007400d87691d1a23a44738b6716922ccc74387dd02aa01f42c1857f06be29ec04083fc8037008c5d58001003a1cf400d8623004601f403480cd008a013c3b488e911ce3a345b38b491d0e1f742c2858306be0ff45998081002a2a2a027c6790a563d94059804f00ae08044438753046103360118119005901a603e8001003a1da474688e911ce2d9c5a48b331d0e1f742c28069154901c60118baa803701c400090010036008c0474071803a00063bb80008047008c003400f80e2003a064ce9d001d03165ca800e809f013c00740c1913a003a059cee1001d00f668e800e804300f4010409b85d2003a04bc88b001d024e177800e811b3be40074087807a0b5203bc0d9001d01d601e81d080db0bd4007405585e2003a028c03d0189012e1b3800e80770da4007403583ce003a012c1e5001d008e01180a5018200940008023014a00ec01a806c8077000401180a5007600d602e8acf001e19b47128ef50dde00d406e403b80460294567800f00ba01f401280010046029439e810f057e0454077834b1a9900960118001001e40fc7124023804a030401d805d004a1cf403e806f06b2043c025802300e9012e037805080770094567807d00ba009439e80010072012c01d8ee9021e014402a80fb0ed215dc0818a7714f223a447788e706be0e241b088b31666097201dcc2f1a9a03f400b803a80a315fc03a404b801e300c72e827b06d2024a020c6bd007e007201cc677031200d61ca918e804b01f401280cd008200d408f865d0ed2239c5cd8077001e073409184d9086241f408b85b102a100d60008041004a033401a803880830234012c07d00ba0094020809700a1010600781cd0e7a043c020876911ce2ccc043804b0afe008a025c00f0cf2073451983851742002c2d6809b14e1010600781cd0e7a043c218907d0229009602e807d0166003c34884cf0a9a010422483bb00260a640e680250afe37ac59c88e9009502ce00781cd00260a6439e8087821e1da44748b67172e1ab418e8a328047))) (q (ReplayFast.packedGroup 5 0x3400280b700260044056801b0255003619e8001009e003c00880eb001a04ac00480b1000a02dc26b8167030e0d4c7478f3911fa23dc404883d0d560d02007c0030032002a006c001009e01a400280b7001202c400680bd0016000c33680cb00ba099426b8045067a00bc075801102ce1bf41a983831d1e3c9479c814911fa23dc2d685bb0b721c1465a8b33107a020c04a810d037608ec03d400d8016000c33680cb00ba40fc032800d001d004e02e800b00061b84060803e801b000400580030cda032c81f806500ba002406480450312266400880ab003a0e0461080431c790016000804f0006002c336800901620034002812b002613642bf88f10f321c147ad919900ce009464b81c1053a20740088169195a034405a86fd00760152009c05d0006002c336817d005900160048003001619b4006803d00ba0324022801706c604142e38169179a00bc00280470df9003602e812f0005002e000804f00d2003406d800b001202c439e812b002602dc29388351212039c3564013809e0004006812b001202c4005857f0006004c3c0843b11fa1c146c68cb50029004e027800100060024058800b0afe0d94744815b1bd632d447e8b550289003602780010012002c009800d02b602c42bf805f0f010036009800b001a006e0278001016e000c08c8677001202c42bf878111fa32d45ce8c170776017426788d504810036000800302960032009c04f00020024058800b0afe01ac00186230e7a0d943638db300ba041c020815b00b2004c0008d4d00fe013200ac15b1bd5004e05b8c17002a21da005c013005a000400980a90016022a009c0010012043c00d80b70026056c00f802b0002013c09580db0162135c03580eb002205fc01385870b1200844b188fd11ee32d44048b3309e60b3c01187f300a10086000806901b602c426b842307fa1fd4011890b121232d475c805109e5007e000804f00d2006c05b80090162004c05e815b09ae043c035802b01d600440bf800b020e19840718033118e04fc0d4858915fa027402888ff0fee258c2124013809e000400480b1003602dc26b805d0006004c020801d003e0cf401040278002013c034817f01d602c426b806b0fba10ec3e888fd0e3a1c6c2dd80e88047000401180d480430004027817f02ce061c732817a803f0004027800300261534267833d007e059c37280791e490076000804f000619dc2a68039089606240b381a100b63ce42018c068037000402e806b0012000c1de80a1017a056c0838661005600440bf80890265006619e801e8013000400480a90116000400480a9027a002e83e8002801301bc02e40038002) (q (ReplayFast.packedGroup 1 0x2c001866d019600240588005016e135c006857f0b623c8c0b3800f007a23c43cd8ebf06fe1c14022825f233246841f68134801f013c00080090162) (ReplayFast.packedGroup 0 0x38001009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463722 : (runProg 6 (evenMask 217) (s2463722,get4 s2463722 0) p2463722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h48 h58 h59 h61 h63 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463722 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z928,Z4037,Z928,Z928⟩,Z1774,Z2548⟩,⟨⟨(R u71 Z313 71),Z3715,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1105,Z4121,Z1105,Z1105⟩,(R u70 Z1944 70),Z2684⟩,⟨⟨Z513,Z3878,Z513,Z513⟩,Z1336,(R (R Z2164 u105 105) u122 122),Z2804⟩,⟨⟨(R u71 Z714 71),(R Z3964 u48 48),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1535 32),Z2336,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3515,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z974,(R Z4055 u48 48),Z974,Z974⟩,(R Z1821 u44 44),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z379 1),Z3769,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1150 71),(R Z4140 u48 48),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1978 7),Z2701⟩,⟨⟨(R Z578 u92 92),Z3908,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u28 Z1384 28),(R (R Z2217 u105 105) u123 123),(R u63 Z2824 63)⟩,⟨⟨Z772,Z3982,Z772,Z772⟩,(R u32 Z1589 32),Z2368,(R u128 Z3301 128)⟩⟩,⟨⟨⟨Z187,Z3593,Z187,Z187⟩,⟨Z1022,Z4073,Z1022,Z1022⟩,Z1847,Z2647⟩,⟨⟨Z437,Z3806,Z437,Z437⟩,⟨(R Z1215 u96 96),Z4159,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z2038,Z2755⟩,⟨⟨Z619,Z3926,Z619,Z619⟩,(R Z1450 u61 61),Z2261,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z830 65),(R Z4000 u48 48),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1701,Z2410,Z3325⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3653,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z4104,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1901 u69 69),Z2663⟩,⟨⟨Z474,Z3839,Z474,Z474⟩,Z1275,(R u57 Z2078 57),Z2780⟩,⟨⟨(R u70 Z670 70),Z3945,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1497 32),Z2283,(R u57 Z2927 57)⟩,⟨⟨Z882,Z4018,Z882,Z882⟩,Z1736,(R u128 Z2477 128),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z4041,Z935,Z935⟩,Z1780,(R Z2563 u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3721,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),Z4126,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1951 70),Z2688⟩,⟨⟨Z522,Z3882,Z522,Z522⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R Z2169 u122 122),(R u63 Z2808 63)⟩,⟨⟨(R u71 Z723 71),Z3968,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u63 (R u32 Z1544 32) 63),Z2348,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3524,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z987,Z4059,Z987,Z987⟩,(R Z1825 u44 44),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z386 1),Z3780,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1156 71),(R Z4144 u48 48),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1994 71),Z2707⟩,⟨⟨Z586,Z3912,Z586,Z586⟩,(R u32 (R u28 Z1388 28) 32),(R (R Z2222 u105 105) u123 123),Z2836⟩,⟨⟨(R Z791 u96 96),Z3986,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u1 Z1644 1),Z2380,(R u128 (R Z3311 u127 127) 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3616,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1032,Z4079,Z1032,Z1032⟩,Z1851,Z2651⟩,⟨⟨Z450,Z3824,Z450,Z450⟩,⟨(R u57 Z1226 57),Z4165,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2048,Z2759⟩,⟨⟨Z633,Z3930,Z633,Z633⟩,(R Z1454 u61 61),Z2265,(R Z2884 u64 64)⟩,⟨⟨Z854,Z4004,Z854,Z854⟩,Z1710,Z2419,Z3333⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3661,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1074 6),Z4108,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1914 6),Z2667⟩,⟨⟨Z487,Z3859,Z487,Z487⟩,Z1286,Z2117,Z2785⟩,⟨⟨(R u70 Z677 70),Z3949,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,(R Z2297 u61 61),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z892,Z4023,Z892,Z892⟩,Z1744,(R u57 Z2493 57),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z4045,Z945,Z945⟩,Z1789,Z2579⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3735,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z4130,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1965 7),Z2692⟩,⟨⟨(R u28 Z530 28),Z3886,(R u28 Z530 28),(R u28 Z530 28)⟩,(R u32 (R u28 Z1376 28) 32),(R (R Z2193 u44 44) u59 59),(R u63 Z2814 63)⟩,⟨⟨(R u71 Z730 71),Z3972,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u63 Z1552 63),Z2357,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3564,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1000,Z4065,Z1000,Z1000⟩,Z1829,Z2626⟩,⟨⟨(R u65 Z405 65),Z3787,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u32 Z1172 32),Z4149,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z2002 71),(R Z2722 u61 61)⟩,⟨⟨Z599,Z3918,Z599,Z599⟩,(R u32 (R u28 Z1392 28) 32),Z2253,Z2845⟩,⟨⟨(R u1 Z800 1),Z3992,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1661,(R u63 Z2394 63),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3623,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1043,Z4083,Z1043,Z1043⟩,Z1869,Z2655⟩,⟨⟨Z457,Z3828,Z457,Z457⟩,(R u57 Z1234 57),Z2059,Z2764⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1482 32),Z2269,(R u128 Z2890 128)⟩,⟨⟨Z866,Z4008,Z866,Z866⟩,Z1721,(R Z2434 u127 127),Z3341⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3689,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4113,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1921 6),Z2676⟩,⟨⟨Z496,Z3863,Z496,Z496⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R Z2140 u44 44) u58 58),Z2792⟩,⟨⟨(R u7 Z688 7),Z3955,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1525,(R u125 Z2305 125),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z902,Z4027,Z902,Z902⟩,Z1749,(R u57 Z2502 57),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3496,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z4051,Z950,Z950⟩,Z1798,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3754,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1142 71),Z4135,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1973 7),Z2696⟩,⟨⟨(R Z574 u92 92),Z3904,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u32 (R u28 Z1380 28) 32),Z2201,Z2819⟩,⟨⟨(R u32 Z751 32),Z3976,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1583 u96 96) u127 127),Z2361,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3579,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,(R Z4069 u48 48),Z1004,Z1004⟩,Z1837,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z425,Z3793,Z425,Z425⟩,⟨Z1202,Z4154,Z1202,Z1202⟩,Z2011,(R u125 Z2735 125)⟩,⟨⟨Z610,Z3922,Z610,Z610⟩,(R u28 Z1399 28),Z2257,(R Z2857 u127 127)⟩,⟨⟨(R u1 Z809 1),Z3996,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2399 63),Z3319⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3642,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1055 u69 69),Z4087,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1883,Z2659⟩,⟨⟨Z466,Z3832,Z466,Z466⟩,(R u28 Z1270 28),(R u57 Z2070 57),Z2768⟩,⟨⟨(R u70 Z661 70),Z3940,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1490,Z2277,(R u128 Z2902 128)⟩,⟨⟨Z875,Z4012,Z875,Z875⟩,Z1727,(R u128 Z2471 128),Z3372⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3708,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1099 70),Z4117,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1935 70),Z2680⟩,⟨⟨Z506,Z3874,Z506,Z506⟩,Z1322,Z2154,Z2797⟩,⟨⟨(R u7 Z703 7),Z3959,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1530 u96 96),(R Z2324 u105 105),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z916,Z4032,Z916,Z916⟩,Z1760,Z2511,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,Z4038,Z929,Z929⟩,Z1775,Z2553⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3716,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1110,Z4123,Z1110,Z1110⟩,(R u70 Z1947 70),Z2685⟩,⟨⟨Z516,Z3879,Z516,Z516⟩,(R Z1348 u59 59),(R (R Z2166 u105 105) u122 122),Z2805⟩,⟨⟨(R u71 Z717 71),Z3965,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u63 (R u32 Z1538 32) 63),Z2337,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3517,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z978,Z4056,Z978,Z978⟩,Z1822,Z2594⟩,⟨⟨(R u1 Z382 1),Z3775,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1152 71),(R Z4141 u48 48),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1988 71),Z2703⟩,⟨⟨(R Z579 u92 92),Z3909,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u28 Z1385 28),(R (R Z2219 u105 105) u123 123),Z2829⟩,⟨⟨Z778,Z3983,Z778,Z778⟩,(R u32 (R u28 Z1592 28) 32),Z2372,(R u128 Z3302 128)⟩⟩,⟨⟨⟨Z188,Z3596,Z188,Z188⟩,⟨(R Z1025 u5 5),Z4074,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1848,Z2648⟩,⟨⟨Z440,Z3816,Z440,Z440⟩,⟨(R u57 Z1220 57),Z4160,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2042,Z2756⟩,⟨⟨(R Z627 u69 69),Z3927,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1451 u61 61),Z2262,(R Z2881 u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4001,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1704,Z2412,Z3327⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3654,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1067 6),(R Z4105 u48 48),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1902 u69 69),Z2664⟩,⟨⟨Z478,Z3840,Z478,Z478⟩,Z1277,(R u57 Z2080 57),Z2782⟩,⟨⟨(R u70 Z673 70),Z3946,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1499,Z2287,(R u57 Z2928 57)⟩,⟨⟨Z884,Z4020,Z884,Z884⟩,Z1741,(R u128 Z2478 128),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z4042,Z937,Z937⟩,Z1783,(R Z2565 u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3722,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1124 7),Z4127,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1952,Z2689⟩,⟨⟨Z525,Z3883,Z525,Z525⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2170,(R u63 Z2811 63)⟩,⟨⟨(R u71 Z726 71),Z3969,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u63 Z1547 63),(R Z2351 u48 48),(R u128 (R u125 Z3186 125) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3540,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z990,Z4060,Z990,Z990⟩,Z1826,(R Z2618 u59 59)⟩,⟨⟨Z391,Z3782,Z391,Z391⟩,⟨Z1158,(R Z4145 u48 48),Z1158,Z1158⟩,(R u71 Z1997 71),Z2713⟩,⟨⟨Z587,Z3915,Z587,Z587⟩,(R u28 Z1389 28),Z2250,Z2838⟩,⟨⟨Z792,Z3987,Z792,Z792⟩,(R u1 Z1647 1),Z2381,(R u128 (R (R Z3312 u96 96) u127 127) 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3619,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z4080,Z1035,Z1035⟩,Z1852,Z2652⟩,⟨⟨Z451,Z3825,Z451,Z451⟩,(R u57 Z1229 57),Z2049,Z2760⟩,⟨⟨(R u6 Z635 6),Z3931,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u125 Z1458 125),Z2266,(R Z2885 u64 64)⟩,⟨⟨Z858,Z4005,Z858,Z858⟩,Z1715,Z2421,Z3335⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3663,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1076 6),Z4109,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1915 6),Z2671⟩,⟨⟨Z490,Z3860,Z490,Z490⟩,(R Z1294 u58 58),Z2124,Z2786⟩,⟨⟨(R u70 Z679 70),Z3950,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1514,(R Z2299 u61 61),(R u128 Z3095 128)⟩,⟨⟨Z894,(R Z4024 u48 48),Z894,Z894⟩,Z1745,(R u57 Z2496 57),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,Z4046,Z947,Z947⟩,Z1794,Z2580⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3737,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),(R Z4132 u48 48),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1967 7),Z2693⟩,⟨⟨Z554,Z3900,Z554,Z554⟩,(R u28 Z1377 28),(R (R Z2194 u44 44) u59 59),(R u63 Z2815 63)⟩,⟨⟨(R u71 Z732 71),Z3973,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1571,Z2358,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3566,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1001 u92 92),Z4066,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1832,Z2630⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3789,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u32 Z1178 32),Z4150,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z2003 71),(R Z2725 u61 61)⟩,⟨⟨(R Z601 u5 5),Z3919,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u28 Z1393 28) 32),Z2254,(R Z2853 u127 127)⟩,⟨⟨(R u1 Z802 1),Z3993,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u65 Z1670 65),Z2395,(R u128 (R Z3316 u96 96) 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3627,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z4084,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1874 u5 5),Z2656⟩,⟨⟨Z459,Z3829,Z459,Z459⟩,(R u57 Z1235 57),Z2060,Z2765⟩,⟨⟨(R u6 Z651 6),Z3935,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1485 32),Z2271,(R u128 Z2894 128)⟩,⟨⟨Z868,Z4009,Z868,Z868⟩,Z1722,(R u128 Z2464 128),Z3351⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3690,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4114,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1923 6),Z2677⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R Z2141 u44 44) u58 58),Z2793⟩,⟨⟨(R u7 Z697 7),Z3956,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1526,(R u125 Z2310 125),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z905,Z4028,Z905,Z905⟩,Z1751,(R u57 Z2503 57),Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3500,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z4052,Z951,Z951⟩,Z1799,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z373 1),Z3756,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1144 71),Z4136,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1974 7),Z2697⟩,⟨⟨Z575,Z3905,Z575,Z575⟩,(R u32 (R u28 Z1381 28) 32),Z2203,(R u63 Z2820 63)⟩,⟨⟨(R Z761 u48 48),Z3979,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1584 u96 96) u127 127),Z2362,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3581,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1013,Z4070,Z1013,Z1013⟩,Z1839,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z428,Z3801,Z428,Z428⟩,⟨(R Z1210 u96 96),Z4155,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z2023,(R Z2749 u113 113)⟩,⟨⟨Z612,(R Z3923 u48 48),Z612,Z612⟩,Z1428,Z2258,(R Z2858 u127 127)⟩,⟨⟨(R u1 Z811 1),Z3997,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1693,(R u63 Z2401 63),Z3320⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3644,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1056 u69 69),Z4088,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1884,Z2660⟩,⟨⟨Z468,Z3833,Z468,Z468⟩,(R u28 Z1271 28),(R u57 Z2072 57),Z2770⟩,⟨⟨(R u70 Z664 70),Z3942,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1491,Z2278,(R u128 Z2903 128)⟩,⟨⟨Z876,Z4015,Z876,Z876⟩,Z1730,Z2472,Z3373⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3710,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),Z4118,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1938 70),Z2681⟩,⟨⟨Z507,Z3875,Z507,Z507⟩,(R u28 Z1325 28),Z2156,Z2800⟩,⟨⟨(R u7 Z704 7),Z3961,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1531 u96 96),Z2329,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z919,Z4033,Z919,Z919⟩,Z1763,Z2541,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3445,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z931,Z4039,Z931,Z931⟩,Z1777,Z2560⟩,⟨⟨Z315,Z3718,Z315,Z315⟩,⟨(R u7 Z1116 7),(R Z4124 u48 48),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1949 70),Z2686⟩,⟨⟨Z519,Z3880,Z519,Z519⟩,Z1365,(R (R Z2167 u105 105) u122 122),Z2806⟩,⟨⟨(R u71 Z720 71),Z3966,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u63 (R u32 Z1541 32) 63),Z2339,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3519,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z980,Z4057,Z980,Z980⟩,(R Z1823 u44 44),Z2607⟩,⟨⟨(R u1 Z383 1),Z3776,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1153 71),(R Z4142 u48 48),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1991 71),Z2704⟩,⟨⟨Z580,Z3910,Z580,Z580⟩,(R u32 (R u28 Z1386 28) 32),(R (R Z2220 u105 105) u123 123),Z2833⟩,⟨⟨(R Z786 u96 96),Z3984,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R u32 Z1611 32) u64 64),Z2374,(R u128 Z3304 128)⟩⟩,⟨⟨⟨Z189,Z3613,Z189,Z189⟩,⟨(R Z1027 u5 5),Z4075,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1849,Z2649⟩,⟨⟨Z442,Z3817,Z442,Z442⟩,⟨(R u57 Z1223 57),Z4162,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2043,Z2757⟩,⟨⟨(R Z628 u69 69),Z3928,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1452 u61 61),Z2263,Z2882⟩,⟨⟨Z845,Z4002,Z845,Z845⟩,Z1705,Z2413,Z3328⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3656,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1069 6),Z4106,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1909 6),Z2665⟩,⟨⟨Z481,Z3854,Z481,Z481⟩,(R u28 Z1281 28),(R u57 Z2081 57),Z2783⟩,⟨⟨(R u70 Z674 70),Z3947,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1500,Z2291,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z886,Z4021,Z886,Z886⟩,Z1742,Z2483,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z939,Z4043,Z939,Z939⟩,Z1784,(R Z2566 u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3724,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),Z4128,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1958,Z2690⟩,⟨⟨Z526,Z3884,Z526,Z526⟩,(R (R Z1373 u92 92) u123 123),Z2181,Z2812⟩,⟨⟨(R u71 Z727 71),Z3970,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u63 Z1549 63),(R Z2353 u48 48),(R u128 (R u125 Z3187 125) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3559,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z998 u92 92),Z4061,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1827,(R Z2619 u59 59)⟩,⟨⟨(R u65 Z396 65),Z3784,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u32 Z1168 32),Z4147,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z1999 71),Z2719⟩,⟨⟨Z590,Z3916,Z590,Z590⟩,(R u28 Z1390 28),Z2251,Z2839⟩,⟨⟨(R u1 Z795 1),Z3988,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1653 1),Z2382,(R u128 (R (R Z3313 u96 96) u127 127) 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3620,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z4081,Z1037,Z1037⟩,Z1860,Z2653⟩,⟨⟨Z453,Z3826,Z453,Z453⟩,(R u57 Z1231 57),Z2051,Z2761⟩,⟨⟨(R u6 Z638 6),Z3932,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1475 u89 89),Z2267,(R u128 Z2887 128)⟩,⟨⟨Z860,Z4006,Z860,Z860⟩,Z1716,(R Z2432 u127 127),Z3337⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3665,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1077 6),Z4110,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1918 6),Z2674⟩,⟨⟨Z493,Z3861,Z493,Z493⟩,Z1312,Z2135,Z2790⟩,⟨⟨Z682,Z3951,Z682,Z682⟩,Z1516,(R Z2301 u61 61),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z896,Z4025,Z896,Z896⟩,Z1746,(R u57 Z2497 57),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,Z4048,Z948,Z948⟩,Z1795,Z2583⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3746,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1132,Z4133,Z1132,Z1132⟩,(R u7 Z1968 7),Z2694⟩,⟨⟨Z557,Z3902,Z557,Z557⟩,(R u28 Z1378 28),(R (R Z2195 u44 44) u59 59),(R u63 Z2817 63)⟩,⟨⟨Z735,Z3974,Z735,Z735⟩,Z1572,Z2359,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3572,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1002 u92 92),Z4067,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1833,Z2639⟩,⟨⟨Z421,Z3791,Z421,Z421⟩,⟨(R u32 Z1181 32),Z4151,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u71 Z2004 71),(R Z2726 u61 61)⟩,⟨⟨(R Z602 u5 5),Z3920,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u28 Z1394 28) 32),Z2255,(R Z2854 u127 127)⟩,⟨⟨(R u1 Z804 1),Z3994,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1673 65),(R u63 Z2396 63),Z3317⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3633,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z4085,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1875 u5 5),Z2657⟩,⟨⟨Z460,Z3830,Z460,Z460⟩,Z1237,Z2061,Z2766⟩,⟨⟨(R u6 Z653 6),Z3936,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1487,Z2275,(R u128 Z2896 128)⟩,⟨⟨Z872,Z4010,Z872,Z872⟩,Z1724,(R u128 Z2467 128),Z3352⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3696,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1095 70),(R Z4115 u48 48),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1924 6),Z2678⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,(R (R Z1320 u89 89) u122 122),(R Z2142 u58 58),Z2794⟩,⟨⟨(R u7 Z700 7),Z3957,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1528 u96 96),(R u125 Z2316 125),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z907,Z4029,Z907,Z907⟩,Z1752,(R u57 Z2505 57),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3501,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z952,Z4053,Z952,Z952⟩,Z1800,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z376 1),Z3757,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1146 71),Z4137,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1976 7),Z2698⟩,⟨⟨(R Z576 u92 92),Z3906,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u32 (R u28 Z1382 28) 32),Z2205,(R u63 Z2821 63)⟩,⟨⟨Z766,Z3980,Z766,Z766⟩,(R (R Z1585 u96 96) u127 127),Z2366,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z161,Z3589,Z161,Z161⟩,⟨Z1015,Z4071,Z1015,Z1015⟩,Z1841,(R Z2645 u123 123)⟩,⟨⟨Z431,Z3803,Z431,Z431⟩,⟨(R Z1213 u96 96),Z4156,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R Z2033 u48 48),Z2753⟩,⟨⟨Z613,(R Z3924 u48 48),Z613,Z613⟩,Z1430,Z2259,Z2859⟩,⟨⟨(R u65 Z821 65),Z3998,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1695,(R Z2404 u48 48),Z3321⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3651,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z4102,Z1057,Z1057⟩,Z1889,Z2661⟩,⟨⟨Z469,Z3835,Z469,Z469⟩,(R u28 Z1272 28),(R u57 Z2074 57),Z2771⟩,⟨⟨(R u70 Z667 70),Z3943,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1494 32),Z2280,Z2908⟩,⟨⟨Z878,Z4016,Z878,Z878⟩,Z1731,(R u128 Z2473 128),Z3375⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3712,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1102 70),Z4119,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1940 70),Z2682⟩,⟨⟨Z510,Z3876,Z510,Z510⟩,(R u28 Z1327 28),Z2158,Z2801⟩,⟨⟨(R u7 Z706 7),Z3962,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1533 u96 96),Z2334,Z3158⟩,⟨⟨Z921,Z4034,Z921,Z921⟩,Z1768,Z2542,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3446,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,(R Z4040 u48 48),Z933,Z933⟩,Z1778,(R Z2562 u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3719,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1118 7),Z4125,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1950 70),Z2687⟩,⟨⟨Z521,Z3881,Z521,Z521⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R Z2168 u105 105) u122 122),Z2807⟩,⟨⟨(R u71 Z721 71),Z3967,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u63 (R u32 Z1543 32) 63),Z2346,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3521,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z981,Z4058,Z981,Z981⟩,(R Z1824 u44 44),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z385 1),Z3778,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1155 71),(R Z4143 u48 48),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1993 71),Z2706⟩,⟨⟨Z584,Z3911,Z584,Z584⟩,(R u32 (R u28 Z1387 28) 32),(R Z2221 u123 123),Z2835⟩,⟨⟨(R Z789 u96 96),Z3985,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1640,Z2379,(R u128 Z3307 128)⟩⟩,⟨⟨⟨Z190,Z3614,Z190,Z190⟩,⟨Z1031,Z4078,Z1031,Z1031⟩,Z1850,Z2650⟩,⟨⟨Z443,Z3823,Z443,Z443⟩,⟨(R u57 Z1225 57),Z4163,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2045,Z2758⟩,⟨⟨(R Z630 u69 69),Z3929,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1453 u61 61),Z2264,(R Z2883 u64 64)⟩,⟨⟨Z849,Z4003,Z849,Z849⟩,Z1707,Z2415,Z3331⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3658,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1071 6),Z4107,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1912 6),Z2666⟩,⟨⟨Z484,Z3858,Z484,Z484⟩,(R u28 Z1283 28),(R u57 Z2083 57),Z2784⟩,⟨⟨(R u70 Z676 70),Z3948,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,Z2294,Z3052⟩,⟨⟨Z889,Z4022,Z889,Z889⟩,Z1743,(R u57 Z2490 57),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z4044,Z942,Z942⟩,Z1786,(R Z2567 u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3733,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),Z4129,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1962 7),Z2691⟩,⟨⟨Z527,Z3885,Z527,Z527⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2191 u44 44) u59 59),Z2813⟩,⟨⟨(R u71 Z729 71),Z3971,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u63 Z1550 63),Z2356,(R u128 (R u125 Z3188 125) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3563,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z999 u92 92),Z4063,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1828,(R Z2620 u59 59)⟩,⟨⟨(R u65 Z399 65),Z3786,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1170,Z4148,Z1170,Z1170⟩,(R u71 Z2000 71),(R Z2721 u61 61)⟩,⟨⟨Z596,Z3917,Z596,Z596⟩,(R u28 Z1391 28),Z2252,Z2844⟩,⟨⟨(R u1 Z798 1),Z3991,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1656 1),Z2393,(R u128 (R (R Z3314 u96 96) u127 127) 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3621,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1041,(R Z4082 u48 48),Z1041,Z1041⟩,Z1866,Z2654⟩,⟨⟨Z454,Z3827,Z454,Z454⟩,(R u57 Z1232 57),Z2054,Z2762⟩,⟨⟨(R u6 Z642 6),Z3933,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1481,Z2268,Z2888⟩,⟨⟨Z863,Z4007,Z863,Z863⟩,Z1720,(R Z2433 u127 127),Z3339⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3670,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4111,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1920 6),Z2675⟩,⟨⟨Z495,Z3862,Z495,Z495⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R Z2138 u44 44) u58 58),Z2791⟩,⟨⟨Z686,Z3952,Z686,Z686⟩,Z1517,(R Z2302 u61 61),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z898,Z4026,Z898,Z898⟩,Z1748,(R u57 Z2499 57),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,Z4049,Z949,Z949⟩,Z1796,Z2586⟩,⟨⟨Z368,Z3749,Z368,Z368⟩,⟨(R u71 Z1139 71),Z4134,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1971 7),Z2695⟩,⟨⟨Z568,Z3903,Z568,Z568⟩,(R u28 Z1379 28),(R Z2196 u59 59),Z2818⟩,⟨⟨(R u32 Z742 32),Z3975,(R u32 Z742 32),(R u32 Z742 32)⟩,(R (R Z1582 u96 96) u127 127),Z2360,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3575,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1003 u92 92),Z4068,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1835,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z424,Z3792,Z424,Z424⟩,⟨Z1196,Z4153,Z1196,Z1196⟩,Z2005,(R u125 Z2734 125)⟩,⟨⟨Z607,Z3921,Z607,Z607⟩,(R u28 Z1395 28),Z2256,(R Z2856 u127 127)⟩,⟨⟨(R u1 Z806 1),Z3995,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1679 65),(R u63 Z2398 63),Z3318⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3641,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1054 u69 69),Z4086,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1876 u5 5),Z2658⟩,⟨⟨Z463,Z3831,Z463,Z463⟩,Z1269,(R u57 Z2067 57),Z2767⟩,⟨⟨Z656,Z3939,Z656,Z656⟩,Z1488,Z2276,(R u128 Z2899 128)⟩,⟨⟨Z873,Z4011,Z873,Z873⟩,Z1725,(R u128 Z2469 128),Z3353⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3707,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1097 70),Z4116,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1925 6),Z2679⟩,⟨⟨Z504,Z3873,Z504,Z504⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2143 u44 44) u58 58),Z2796⟩,⟨⟨(R u7 Z701 7),Z3958,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1529 u96 96),(R u125 Z2318 125),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z913,Z4030,Z913,Z913⟩,Z1754,(R u57 Z2506 57),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3505,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u28 Z960 28),Z4054,(R u28 Z960 28),(R u28 Z960 28)⟩,Z1802,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z377 1),Z3763,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1148 71),Z4138,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1977 7),Z2700⟩,⟨⟨(R Z577 u92 92),Z3907,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u28 Z1383 28),Z2214,(R u63 Z2823 63)⟩,⟨⟨Z769,Z3981,Z769,Z769⟩,(R Z1586 u127 127),Z2367,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨Z162,Z3591,Z162,Z162⟩,⟨Z1019,Z4072,Z1019,Z1019⟩,Z1846,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z434,Z3805,Z434,Z434⟩,⟨(R Z1214 u96 96),Z4158,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R Z2035 u48 48),Z2754⟩,⟨⟨Z618,Z3925,Z618,Z618⟩,Z1433,Z2260,Z2860⟩,⟨⟨(R u65 Z824 65),(R Z3999 u48 48),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1696,Z2409,Z3323⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3652,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),Z4103,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1900 u69 69),Z2662⟩,⟨⟨Z472,Z3837,Z472,Z472⟩,Z1274,(R u57 Z2076 57),Z2776⟩,⟨⟨(R u70 Z668 70),Z3944,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1496 32),Z2281,(R u57 Z2926 57)⟩,⟨⟨Z880,Z4017,Z880,Z880⟩,Z1733,(R u128 Z2475 128),Z3376⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3713,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1103 70),Z4120,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1941 70),Z2683⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,Z1333,Z2161,Z2803⟩,⟨⟨Z709,(R Z3963 u48 48),Z709,Z709⟩,Z1534,Z2335,Z3178⟩,⟨⟨Z926,Z4036,Z926,Z926⟩,Z1769,Z2547,Z3427⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463722 ok2463722)
