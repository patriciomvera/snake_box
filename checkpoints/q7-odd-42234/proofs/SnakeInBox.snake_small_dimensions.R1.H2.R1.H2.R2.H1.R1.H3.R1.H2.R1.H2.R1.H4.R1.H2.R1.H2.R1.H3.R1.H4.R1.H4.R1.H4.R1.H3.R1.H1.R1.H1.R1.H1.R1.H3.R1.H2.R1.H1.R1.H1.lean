import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2458922 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1153058410315186360) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 17046683653) (lf 95119098552483) (lf 95119098552483)) (lf 855786745484361882) (lf 8120967253)) (node (node (lf 927837191354318982) (lf 3293453) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 123155503644696) (lf 102815948431523) (lf 102815948431523)) (lf 7084410014100092207262) (lf 69825498701911)) (node (node (lf 1253401) (lf 3277117) (lf 1253401) (lf 1253401)) (node (lf 864788446912512144) (lf 123158187999296) (lf 864788446912512144) (lf 864788446912512144)) (lf 12027664488512300269574) (lf 61029808365607)) (node (node (lf 2080595991) (lf 3375473) (lf 2080595991) (lf 2080595991)) (lf 31339772813353) (lf 16040730831) (lf 13429734147099646853164))) (node (node (node (lf 1597603) (lf 69826438225983) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 1106006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 68723570810925) (lf 122610379350171)) (node (node (lf 10134659219) (lf 3162395) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 11275108392) (lf 4094009381) (lf 4094009381)) (lf 141300197744829) (lf 1144037465621479630)) (node (node (lf 828746454143238280) (lf 3227975) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550856883) (lf 14228095060) (lf 12550856883) (lf 12550856883)) (lf 127557309087940) (lf 8781695141208057757862)) (node (node (lf 14966841503) (lf 3187075) (lf 14966841503) (lf 14966841503)) (lf 66524816023593) (lf 1008921229322190992) (lf 140203773485287))) (node (node (node (lf 1237127) (lf 1153061708849987774) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 17046757502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 864795044384964764) (lf 68725987057755)) (node (node (lf 46732801155093) (lf 3309863) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 128654940913716) (lf 4228243499) (lf 4228243499)) (lf 4765294659) (lf 141302345474209)) (node (node (lf 120409073885339) (lf 3424599) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447573) (lf 136354072559706) (lf 103916265447573) (lf 103916265447573)) (lf 129206509461699) (lf 136904835915945)) (node (node (lf 123708011454617) (lf 1105925) (lf 123708011454617) (lf 123708011454617)) (lf 101716973658265) (lf 14698569875) (lf 7584161873))) (node (node (node (lf 918828892453732484) (lf 3260675) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335497) (lf 1187940) (lf 101716168335497) (lf 101716168335497)) (lf 106115691405495) (lf 105181121531399715324264476)) (node (node (lf 1237015) (lf 3391797) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 12214829110) (lf 1450033) (lf 1450033)) (lf 8338874188302428700867) (lf 7181459523)) (node (node (lf 6241624093) (lf 3309923) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091763) (lf 128658296356966) (lf 105015777091763) (lf 105015777091763)) (lf 14027432133) (lf 130857655943338)) (node (node (lf 15235063971) (lf 704517) (lf 15235063971) (lf 15235063971)) (lf 94905178124558541550600218) (lf 6376054867) (lf 135255098540210)))) (node (node (node (node (lf 286739) (lf 8523849851) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 10201653272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738222026781) (lf 1549304248285167640)) (node (node (lf 663569) (lf 3244303) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 10201464856) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588483047582) (lf 69825364451407)) (node (node (lf 2214797333) (lf 3408193) (lf 2214797333) (lf 2214797333)) (node (lf 3959857203) (lf 12885819456) (lf 3959857203) (lf 3959857203)) (lf 15503777987) (lf 13208337187768711561254)) (node (node (lf 6375596055) (lf 3359091) (lf 6375596055) (lf 6375596055)) (lf 35737953558553) (lf 14966972615) (lf 69826572574823))) (node (node (node (lf 172037) (lf 14093884496544365527102) (lf 172037) (lf 172037)) (node (lf 100616656707747) (lf 819207) (lf 100616656707747) (lf 100616656707747)) (lf 95509714816837451367415836) (lf 122610245066955)) (node (node (lf 10403111059) (lf 3490077) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 136350717116456) (lf 11611234469) (lf 11611234469)) (lf 106115557171361) (lf 1144036915530023070)) (node (node (lf 50029859676187) (lf 3342667) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550824083) (lf 819286) (lf 12550824083) (lf 12550824083)) (lf 127557309087880) (lf 1908841)) (node (node (lf 53330676293663) (lf 3416479) (lf 53330676293663) (lf 53330676293663)) (lf 101717107974313) (lf 5704933443) (lf 140203773485231))) (node (node (node (lf 11342651529) (lf 141304358969537) (lf 11342651529) (lf 11342651529)) (node (lf 31339370061863) (lf 12080021521) (lf 31339370061863) (lf 31339370061863)) (lf 69823350956091) (lf 51133398294557)) (node (node (lf 86321931657363) (lf 3457321) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 139650057355316) (lf 7449600047) (lf 7449600047)) (lf 6644359235) (lf 1153045214564941984)) (node (node (lf 120409073868947) (lf 3391835) (lf 120409073868947) (lf 120409073868947)) (node (lf 828761849185206420) (lf 126458870415456) (lf 828761849185206420) (lf 828761849185206420)) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 8265006124671490523280) (lf 11274616837) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 136902151184553) (lf 51132995624981) (lf 1007699))) (node (node (node (lf 385031) (lf 3416479) (lf 385031) (lf 385031)) (node (lf 6789194545579406164104) (lf 1187952) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372719) (lf 121510733455565)) (node (node (lf 47832446984211) (lf 3522869) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416605737) (lf 12482953274) (lf 35737416605737) (lf 35737416605737)) (lf 55531042086981) (lf 15504007363)) (node (node (lf 12684861595) (lf 3457381) (lf 12684861595) (lf 12684861595)) (node (lf 101717107859607) (lf 139653412798566) (lf 101717107859607) (lf 101717107859607)) (lf 1695823) (lf 8389533803)) (node (node (lf 12013887651) (lf 15033475168) (lf 12013887651) (lf 12013887651)) (lf 105016045559963) (lf 6376054807) (lf 17114783975)))) (node (node (node (node (lf 1204357) (lf 8523833451) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 12214255623) (lf 1368103) (lf 1368103)) (lf 68723570860085) (lf 51133398278171)) (node (node (lf 1204243) (lf 3391763) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 98967321215016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738221944865) (lf 105784551419033653416149022)) (node (node (lf 84626873552489231146975240) (lf 3547567) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3691405347) (lf 14227783764) (lf 3691405347) (lf 3691405347)) (lf 13356277897) (lf 131407277777095)) (node (node (lf 10805829783) (lf 3539315) (lf 10805829783) (lf 10805829783)) (lf 66524279136281) (lf 1712209) (lf 69826572574767))) (node (node (node (lf 1220741) (lf 141304358887647) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 15704580202) (lf 127005875314855) (lf 127005875314855)) (lf 103916399665325) (lf 999920078253867210)) (node (node (lf 14161240211) (lf 3277089) (lf 14161240211) (lf 14161240211)) (node (lf 12684992677) (lf 102266661453876) (lf 12684992677) (lf 12684992677)) (lf 141300197728417) (lf 6510321745)) (node (node (lf 50031738740763) (lf 3211601) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 16643981398) (lf 33538661834789) (lf 33538661834789)) (lf 50033081278531) (lf 66528037642343)) (node (node (lf 87045020344130017658339344) (lf 3539325) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115288719513) (lf 5839151123) (lf 1144045712696983726))) (node (node (node (lf 630801) (lf 141304291852480) (lf 630801) (lf 630801)) (node (lf 89462576903014139050622984) (lf 12482723857) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823350956079) (lf 68725987057749)) (node (node (lf 117110136283283) (lf 3244331) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 12214517814) (lf 16040468655) (lf 16040468655)) (lf 13624713411) (lf 1859683)) (node (node (lf 1946378261) (lf 3342685) (lf 1946378261) (lf 1946378261)) (node (lf 34638441930775) (lf 15033401440) (lf 34638441930775) (lf 34638441930775)) (lf 630859) (lf 61030076801099)) (node (node (lf 6644080675) (lf 12214255621) (lf 6644080675) (lf 6644080675)) (lf 9150449853405433594024) (lf 12544200348022960848916) (lf 679987))) (node (node (node (lf 647215) (lf 3383707) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 92369177608216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200686117023) (lf 1008927827197329612)) (node (node (lf 87421443301523) (lf 3473719) (lf 87421443301523) (lf 87421443301523)) (node (lf 91882494582086001678942224) (lf 126456320278586) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14295802051) (lf 1053968771877191842)) (node (node (lf 14832378013) (lf 3424615) (lf 14832378013) (lf 14832378013)) (node (lf 7010591510958326464662) (lf 139653681234026) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7449731147) (lf 8389484589)) (node (node (lf 55528894275619) (lf 15436128358) (lf 55528894275619) (lf 55528894275619)) (lf 105015911276715) (lf 47834326425623) (lf 2039929)))) (node (node (node (node (lf 1335431) (lf 8255135803) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 12886007872) (lf 56628540153895) (lf 56628540153895)) (lf 35738221977629) (lf 104576584816600607743361050)) (node (node (lf 5570207763) (lf 3227925) (lf 5570207763) (lf 5570207763)) (node (lf 368683) (lf 116559507521576) (lf 368683) (lf 368683)) (lf 11806208975238511067168) (lf 140202833862863)) (node (node (lf 101715094446217) (lf 3227973) (lf 101715094446217) (lf 101715094446217)) (node (lf 12282405043) (lf 126458065109076) (lf 12282405043) (lf 12282405043)) (lf 15638077637) (lf 135805726941351)) (node (node (lf 12819095707) (lf 3424633) (lf 12819095707) (lf 12819095707)) (lf 31339638497305) (lf 12396716465226540220432) (lf 69826438291535))) (node (node (node (lf 188423) (lf 140204310388927) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 16644104312) (lf 127005875364007) (lf 127005875364007)) (lf 864795044787683500) (lf 999919527894007962)) (node (node (lf 29139004465171) (lf 3309861) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719399) (lf 119858847760436) (lf 3288719399) (lf 3288719399)) (lf 9445602264933595480224) (lf 141302345490653)) (node (node (lf 102815008792731) (lf 3391829) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 14630551642) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410282221763) (lf 62129454227497)) (node (node (lf 123708011454623) (lf 3441023) (lf 123708011454623) (lf 123708011454623)) (lf 136901614297241) (lf 14698586323) (lf 7584211049))) (node (node (node (lf 9887797121271134814212) (lf 3187075) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582280) (lf 14630469649) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216705567) (lf 68725718556749)) (node (node (lf 117110136348821) (lf 3211569) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 126456051843126) (lf 12819226791) (lf 12819226791)) (lf 14161600707) (lf 6778806307)) (node (node (lf 4093911069) (lf 3490145) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835947542) (lf 917604) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 761933) (lf 131407411765419)) (node (node (lf 6644129827) (lf 12885426181) (lf 6644129827) (lf 6644129827)) (lf 1531963) (lf 120960574963860) (lf 2023603))) (node (node (node (lf 1695879) (lf 3178765) (lf 1695879) (lf 1695879)) (node (lf 32438613270563) (lf 105563317338136) (lf 32438613270563) (lf 32438613270563)) (lf 140200551866543) (lf 1008927826794610844)) (node (node (lf 711652314142883974) (lf 3440955) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783081) (lf 139650460008506) (lf 106114751783081) (lf 106114751783081)) (lf 1630279) (lf 1892455)) (node (node (lf 1302559) (lf 3342701) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651826838) (lf 16644014200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 100949364644900102929465414) (lf 8389533773)) (node (node (lf 55528894341157) (lf 16643981317) (lf 55528894341157) (lf 55528894341157)) (lf 855787295844221098) (lf 5839167513) (lf 141303956299961))))) (node (node (node (node (node (lf 155655) (lf 140754200477880) (lf 155655) (lf 155655)) (node (lf 99517145063587) (lf 17046741118) (lf 99517145063587) (lf 99517145063587)) (lf 1548349) (lf 6510256153)) (node (node (lf 139273) (lf 3326221) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 10201366552) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751548590) (lf 69825498701903)) (node (node (lf 18143619768341) (lf 3277119) (lf 18143619768341) (lf 18143619768341)) (node (lf 864788446778294416) (lf 12885721152) (lf 864788446778294416) (lf 864788446778294416)) (lf 12027736546106338197510) (lf 56631493189671)) (node (node (lf 4228112411) (lf 3441009) (lf 4228112411) (lf 4228112411)) (lf 31339772813337) (lf 13893198023) (lf 1957999))) (node (node (node (lf 873787397950718084) (lf 1720444884832075870) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 14630469639) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 68723570810909) (lf 121510733439179)) (node (node (lf 10403094675) (lf 3195163) (lf 10403094675) (lf 10403094675)) (node (lf 368677) (lf 126455112319016) (lf 368677) (lf 368677)) (lf 106115691389089) (lf 1008928926708908190)) (node (node (lf 828750302635278472) (lf 3342663) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12282388643) (lf 139652204838996) (lf 12282388643) (lf 12282388643)) (lf 114362498449544) (lf 9076843046387410583718)) (node (node (lf 8191210140627843104918) (lf 3219847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524816023577) (lf 1728595) (lf 131407411994831))) (node (node (node (lf 1368199) (lf 1153061708313116862) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 10200743953) (lf 1384489) (lf 1384489)) (lf 1564735) (lf 53332555816989)) (node (node (lf 46732801187861) (lf 3375401) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 12080513076) (lf 7449468971) (lf 7449468971)) (lf 5033730115) (lf 141302345375905)) (node (node (lf 102815008776339) (lf 3277145) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 14630748250) (lf 103915996881045) (lf 103915996881045)) (lf 129207314800843) (lf 15638257833)) (node (node (lf 7084274890716363292816) (lf 1187845) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 136901614280873) (lf 981901281160872082) (lf 7583965233))) (node (node (node (lf 253969) (lf 3293443) (lf 253969) (lf 253969)) (node (lf 128105521160359) (lf 15435874321) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405487) (lf 123709890978005)) (node (node (lf 47830433718291) (lf 3424565) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622121) (lf 139650191573046) (lf 35737416622121) (lf 35737416622121)) (lf 1613893) (lf 7181459491)) (node (node (lf 85837127663781805736280084) (lf 3375461) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107957927) (lf 15435956326) (lf 101717107957927) (lf 101717107957927)) (lf 14832771277) (lf 129207784521898)) (node (node (lf 11476983971) (lf 1089622) (lf 11476983971) (lf 11476983971)) (lf 94905178115550791936065562) (lf 5839151175) (lf 17114800375)))) (node (node (node (node (lf 548883) (lf 8389615723) (lf 548883) (lf 548883)) (node (lf 774711505958748292) (lf 11274616839) (lf 774711505958748292) (lf 774711505958748292)) (lf 68723839311931) (lf 1549304248956256280)) (node (node (lf 1319057) (lf 3260687) (lf 1319057) (lf 1319057)) (node (lf 129205167055019) (lf 136349643374616) (lf 129205167055019) (lf 129205167055019)) (lf 9371806279240076607646) (lf 69825364451359)) (node (node (lf 1677893641) (lf 3440961) (lf 1677893641) (lf 1677893641)) (node (lf 3557187619) (lf 136352327729216) (lf 3557187619) (lf 3557187619)) (lf 15503843527) (lf 13208364209916567142438)) (node (node (lf 6375858207) (lf 3391859) (lf 6375858207) (lf 6375858207)) (lf 66524816023607) (lf 16040714439) (lf 62129856897103))) (node (node (node (lf 303109) (lf 1720444884026638398) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 1106020) (lf 127004935774371) (lf 127004935774371)) (lf 106115557187765) (lf 122610245066907)) (node (node (lf 12013723795) (lf 3522847) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 11275305000) (lf 12684992683) (lf 12684992683)) (lf 141300197728441) (lf 1843297)) (node (node (lf 50029725442067) (lf 3457359) (lf 50029725442067) (lf 50029725442067)) (node (lf 6863008549520194945170) (lf 15435874390) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 127557309071496) (lf 62129454243941)) (node (node (lf 35736342732825) (lf 3441021) (lf 35736342732825) (lf 35736342732825)) (lf 101717107974297) (lf 5704933395) (lf 140203773452495))) (node (node (node (lf 6198790635083801870468) (lf 141304358772929) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061861) (lf 12080783412) (lf 31339370061861) (lf 31339370061861)) (lf 35738356211759) (lf 68725718605901)) (node (node (lf 99516071190675) (lf 3522857) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 102266795671606) (lf 11879702699) (lf 11879702699)) (lf 6644392003) (lf 9445746397716005126304)) (node (node (lf 837756402579759250) (lf 3440987) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846776247694688404) (lf 128657893703776) (lf 846776247694688404) (lf 846776247694688404)) (lf 1679437) (lf 7449960491)) (node (node (lf 1335331) (lf 11275378728) (lf 1335331) (lf 1335331)) (lf 136902151184537) (lf 46734814781461) (lf 1007667))) (node (node (node (lf 647175) (lf 3449251) (lf 647175) (lf 647175)) (node (lf 8560118009301034123428) (lf 16643981329) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691372703) (lf 121510733455517)) (node (node (lf 47832447049751) (lf 3359031) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695672361) (lf 119859250413626) (lf 62125695672361) (lf 62125695672361)) (lf 11953868503918561476612) (lf 15504007331)) (node (node (lf 14832345243) (lf 3539301) (lf 14832345243) (lf 14832345243)) (node (lf 105015642841239) (lf 15704391786) (lf 105015642841239) (lf 105015642841239)) (lf 5436465227) (lf 7584178253)) (node (node (lf 8338730055520019054755) (lf 819205) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399648939) (lf 5839052823) (lf 17114783927)))) (node (node (node (node (lf 1335429) (lf 8523833435) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 12214919222) (lf 30239321546787) (lf 30239321546787)) (lf 68723570860077) (lf 52232909905947)) (node (node (lf 1543675923) (lf 3522835) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 100066832859176) (lf 1417261) (lf 1417261)) (lf 96716463925156082222497824) (lf 123710025195727)) (node (node (lf 88520954929301) (lf 3391811) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405331) (lf 119860995244116) (lf 3691405331) (lf 3691405331)) (lf 15638077639) (lf 131407277777063)) (node (node (lf 12819112095) (lf 3252619) (lf 12819112095) (lf 12819112095)) (lf 35737953542185) (lf 62128917192783) (lf 69826438324327))) (node (node (node (lf 1351813) (lf 141304358887615) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 917511) (lf 100617059360931) (lf 100617059360931)) (lf 103916399665309) (lf 999920078253867162)) (node (node (lf 7748434236364146507923) (lf 3178789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846773498580123812) (lf 105565196386356) (lf 846773498580123812) (lf 846773498580123812)) (lf 7121298999747529801888) (lf 6510321697)) (node (node (lf 50031738707987) (lf 3342673) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782372) (lf 1015894) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979607107) (lf 62129454243881)) (node (node (lf 87046200935750735069642768) (lf 3359103) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 136902151184567) (lf 6107586627) (lf 1076488969238724782))) (node (node (node (lf 368669) (lf 141304291655872) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582308) (lf 12885426193) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823350956063) (lf 53332555767837)) (node (node (lf 99516339658901) (lf 3260715) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 119858981978166) (lf 11745452199) (lf 11745452199)) (lf 14161584323) (lf 6913040483)) (node (node (lf 4093878299) (lf 3318163) (lf 4093878299) (lf 4093878299)) (node (lf 31339772698647) (lf 139653010145376) (lf 31339772698647) (lf 31339772698647)) (lf 5436448837) (lf 61030076801067)) (node (node (lf 2886000675) (lf 12214902838) (lf 2886000675) (lf 2886000675)) (lf 9150449853405433594008) (lf 121510330671253) (lf 1666398938913718322))) (node (node (node (lf 9961593105864873607174) (lf 3178761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 98966247473176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015911309487) (lf 1008927827197329564)) (node (node (lf 100615582834835) (lf 3522871) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494649641645491191824) (lf 128655343566906) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 117111747289283) (lf 7047258211)) (node (node (lf 12684861589) (lf 3457383) (lf 12684861589) (lf 12684861589)) (node (lf 9076653869361651925158) (lf 16643981424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6375989319) (lf 8389533797)) (node (node (lf 29140078370853) (lf 15704563818) (lf 29140078370853) (lf 29140078370853)) (lf 105015911276699) (lf 12617996332616565440534) (lf 8121032761)))) (node (node (node (node (lf 1597575) (lf 8389369917) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 14227767303) (lf 56628003266595) (lf 56628003266595)) (lf 68723839311925) (lf 104576584825607806998102042)) (node (node (lf 1812127763) (lf 3277077) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 11274993704) (lf 3288703013) (lf 3288703013)) (lf 11806208974138999439392) (lf 140202833862815)) (node (node (lf 101715631349897) (lf 3342661) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550840499) (lf 128657088397396) (lf 12550840499) (lf 12550840499)) (lf 14027366537) (lf 135805189808295)) (node (node (lf 14966579355) (lf 3449251) (lf 14966579355) (lf 14966579355)) (lf 66524279119913) (lf 14027448525) (lf 69826438291503))) (node (node (node (lf 319495) (lf 140203773386943) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 1015815) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 864795044787683484) (lf 1810525)) (node (node (lf 46731190509587) (lf 3162407) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 123157382692916) (lf 4228259887) (lf 4228259887)) (lf 9445602264933327044768) (lf 141302345490593)) (node (node (lf 120407194837147) (lf 3424597) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 126458467762266) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206375243971) (lf 66527500738601)) (node (node (lf 106113677893785) (lf 3473791) (lf 106113677893785) (lf 106113677893785)) (lf 106115288703145) (lf 14295916739) (lf 7584211025))) (node (node (node (lf 1417373) (lf 3195139) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678565896) (lf 15033171985) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216672815) (lf 68725718556701)) (node (node (lf 6641530511650192507012) (lf 3244337) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 128655075131446) (lf 16040452263) (lf 16040452263)) (lf 15235342531) (lf 7181492323)) (node (node (lf 6241394717) (lf 3514795) (lf 6241394717) (lf 6241394717)) (node (lf 11437233557518980268054) (lf 16643981412) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027432139) (lf 129207851638955)) (node (node (lf 11208532131) (lf 12885991488) (lf 11208532131) (lf 11208532131)) (lf 34638576115739) (lf 117112082825364) (lf 1859795))) (node (node (node (lf 1433759) (lf 3195149) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 116558433779736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866527) (lf 1826911)) (node (node (lf 819738705199775878) (lf 3506491) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106114751766697) (lf 116561118134336) (lf 106114751766697) (lf 106114751766697)) (lf 56630151012419) (lf 61029942616163)) (node (node (lf 2214846491) (lf 3285391) (lf 2214846491) (lf 2214846491)) (node (lf 9076653868811560468630) (lf 139654620758136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14027448523) (lf 8389533741)) (node (node (lf 88253503491431971867082756) (lf 16644087928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855787295844221082) (lf 8120967255) (lf 136905775456441))))) (node (node (node (node (node (lf 286727) (lf 136905708339384) (lf 286727) (lf 286727)) (node (lf 99517413499043) (lf 139271) (lf 99517413499043) (lf 99517413499043)) (lf 35738222026805) (lf 8120868889)) (node (node (lf 270353) (lf 3162383) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 126454038577176) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751548574) (lf 69825498701855)) (node (node (lf 2214797335) (lf 3350935) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 126456722931776) (lf 1466419) (lf 1466419)) (lf 12027736550504384708614) (lf 13208364209916567371846)) (node (node (lf 6375596059) (lf 3457393) (lf 6375596059) (lf 6375596059)) (lf 66524279136309) (lf 14966972619) (lf 62129856929895))) (node (node (node (lf 1089541) (lf 1720444884832075838) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 15033171975) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 95507501207548606221221916) (lf 121510733439131)) (node (node (lf 12013707411) (lf 3244315) (lf 12013707411) (lf 12013707411)) (node (lf 499757) (lf 128654135607336) (lf 499757) (lf 499757)) (lf 141300197744825) (lf 1144037465621479582)) (node (node (lf 828750302635262088) (lf 3195211) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12282388627) (lf 14630469718) (lf 12282388627) (lf 12282388627)) (lf 1044949476048404616) (lf 9076870068535266164902)) (node (node (lf 1318945) (lf 3375485) (lf 1318945) (lf 1318945)) (lf 66524279021593) (lf 5839167571) (lf 131407411994799))) (node (node (node (lf 1630343) (lf 1148553160883421374) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 10201735192) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244535) (lf 51133398294605)) (node (node (lf 83417800140907063963435012) (lf 3408169) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 136351522422836) (lf 4228243495) (lf 4228243495)) (lf 6644342851) (lf 1153045214564942032)) (node (node (lf 120407194820755) (lf 3293529) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571364) (lf 139652607492186) (lf 846777897163571364) (lf 846777897163571364)) (lf 129207314768067) (lf 16712016041)) (node (node (lf 8264866511433774596240) (lf 10200743941) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 136901614280857) (lf 1744981) (lf 13577312605488242360368))) (node (node (node (lf 385041) (lf 3326211) (lf 385041) (lf 385041)) (node (lf 128104984289445) (lf 15704342545) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405471) (lf 123709890977997)) (node (node (lf 47830836387863) (lf 3473717) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688745) (lf 105565599039546) (lf 62125695688745) (lf 62125695688745)) (lf 55530505150531) (lf 106993846205060452603936802)) (node (node (lf 10805813403) (lf 3391845) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091751) (lf 136354877866086) (lf 105015777091751) (lf 105015777091751)) (lf 14832738501) (lf 1071985919098699946)) (node (node (lf 12013854883) (lf 14630469637) (lf 12013854883) (lf 12013854883)) (lf 94905178124557991190806554) (lf 5839151127) (lf 16712130791)))) (node (node (node (node (lf 548899) (lf 8389615707) (lf 548899) (lf 548899)) (node (lf 810740302977712260) (lf 11275395112) (lf 810740302977712260) (lf 810740302977712260)) (lf 33539064504365) (lf 1794139)) (node (node (lf 1450129) (lf 3293455) (lf 1450129) (lf 1450129)) (node (lf 129205167022243) (lf 10201563160) (lf 129205167022243) (lf 129205167022243)) (lf 1581121) (lf 69825364418639)) (node (node (lf 3825410069) (lf 3473729) (lf 3825410069) (lf 3825410069)) (node (lf 3557187603) (lf 12885917760) (lf 3557187603) (lf 3557187603)) (lf 1035941177349128326) (lf 128108608643239)) (node (node (lf 86441664369572614550798358) (lf 3424627) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 31339772715033) (lf 16040845519) (lf 62129856897071))) (node (node (node (lf 565253) (lf 14093884496544365527102) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 15435874311) (lf 100617059377319) (lf 100617059377319)) (lf 106115557187757) (lf 122610245001371)) (node (node (lf 14161207443) (lf 3178785) (lf 14161207443) (lf 14161207443)) (node (lf 11879686309) (lf 139649252048936) (lf 11879686309) (lf 11879686309)) (lf 106115557105825) (lf 6510338141)) (node (node (lf 50031738724379) (lf 3490127) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 15704342614) (lf 1482805) (lf 1482805)) (lf 1663051) (lf 66527500755045)) (node (node (lf 53330676293661) (lf 3473789) (lf 53330676293661) (lf 53330676293661)) (lf 136901614297269) (lf 6107619411) (lf 140203773452463))) (node (node (node (lf 237585) (lf 141303956119745) (lf 237585) (lf 237585)) (node (lf 57727649128485) (lf 12214255633) (lf 57727649128485) (lf 57727649128485)) (lf 35738356211743) (lf 68725718605853)) (node (node (lf 117108257235091) (lf 3162411) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 105565330604086) (lf 11879702695) (lf 11879702695)) (lf 97322144410151951708749891) (lf 1153045214564843680)) (node (node (lf 981871590655615122) (lf 3490139) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 15033303136) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 7181459531)) (node (node (lf 2617548835) (lf 12080021509) (lf 2617548835) (lf 2617548835)) (lf 136901614182553) (lf 6241820693) (lf 811091))) (node (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 1015825) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117047) (lf 123709890928845)) (node (node (lf 84022336846697872777953286) (lf 3408183) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446953) (lf 123157785346106) (lf 62126769446953) (lf 62126769446953)) (lf 11953940561512599404548) (lf 15772442819)) (node (node (lf 10805813397) (lf 3359079) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 136355146301546) (lf 105015642742935) (lf 105015642742935)) (lf 5436465223) (lf 8389484645)) (node (node (lf 1351717) (lf 1089636) (lf 1351717) (lf 1351717)) (lf 103916399648923) (lf 52232641470535) (lf 16577781943)))) (node (node (node (node (lf 1597573) (lf 8523833403) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 12483354682) (lf 56627600613411) (lf 56627600613411)) (lf 68723570860061) (lf 104576584825608357357961290)) (node (node (lf 1812111379) (lf 3178773) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 102265856147496) (lf 3288703019) (lf 3288703019)) (lf 11806208975238779568176) (lf 140202833862875)) (node (node (lf 84122774184073) (lf 3178821) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959840803) (lf 123159530176596) (lf 3959840803) (lf 3959840803)) (lf 14027382921) (lf 135805324288167)) (node (node (lf 14966595743) (lf 3375481) (lf 14966595743) (lf 14966595743)) (lf 35737953542169) (lf 62128917192781) (lf 69826438324303))) (node (node (node (lf 1613957) (lf 141304358756543) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 1106032) (lf 127005338427555) (lf 127005338427555)) (lf 106115557138605) (lf 999920078253801626)) (node (node (lf 1220629) (lf 3195173) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (lf 9445602264933595545776) (lf 12986944728738600452128)) (node (node (lf 10404224882845128286226) (lf 3227987) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782356) (lf 17046683734) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12175328513094859710530) (lf 66527500754985)) (node (node (lf 106113677910169) (lf 3383707) (lf 106113677910169) (lf 106113677910169)) (lf 101717107875993) (lf 6107586579) (lf 1144045712696787118))) (node (node (node (lf 630813) (lf 141303889002688) (lf 630813) (lf 630813)) (node (lf 89464347790445215167578120) (lf 14227767313) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823216705591) (lf 68725987057741)) (node (node (lf 117108525703317) (lf 3309867) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 123157516910646) (lf 12819226795) (lf 12819226795)) (lf 15235326147) (lf 7181475939)) (node (node (lf 6241361947) (lf 3342687) (lf 6241361947) (lf 6241361947)) (node (lf 34638307581975) (lf 15435874404) (lf 34638307581975) (lf 34638307581975)) (lf 663629) (lf 131407411962059)) (node (node (lf 3422871587) (lf 12482723845) (lf 3422871587) (lf 3422871587)) (lf 9150449853405433495704) (lf 120960574963908) (lf 2023651))) (node (node (node (lf 1302663) (lf 3211529) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 100065759117336) (lf 1400875) (lf 1400875)) (lf 105015911309471) (lf 1008927827197264028)) (node (node (lf 100615985504407) (lf 3359035) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524526761) (lf 12483166266) (lf 97318524526761) (lf 97318524526761)) (lf 14295867589) (lf 6778806309)) (node (node (lf 14832345237) (lf 3539303) (lf 14832345237) (lf 14832345237)) (node (lf 9076653869361651925142) (lf 1015920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449731143) (lf 7584129101)) (node (node (lf 55528357437477) (lf 917509) (lf 55528357437477) (lf 55528357437477)) (lf 105015911211163) (lf 6510272597) (lf 206716307046456)))) (node (node (node (node (lf 1335443) (lf 1711436586065559612) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 14228185172) (lf 56628540137507) (lf 56628540137507)) (lf 68723839311917) (lf 122610379350227)) (node (node (lf 5570256915) (lf 3277079) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 119858042454056) (lf 4094042157) (lf 4094042157)) (lf 106115691421881) (lf 140202699612367)) (node (node (lf 720660063086346376) (lf 3162439) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148170915) (lf 14227996756) (lf 12148170915) (lf 12148170915)) (lf 15637979273) (lf 9076870068535266394310)) (node (node (lf 12819095703) (lf 3473785) (lf 12819095703) (lf 12819095703)) (lf 66524279119897) (lf 15101206735) (lf 110620845065368920025317422))) (node (node (node (lf 581639) (lf 1153061708850118878) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 1106044) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 864795044787617948) (lf 53332555817045)) (node (node (lf 46732801122323) (lf 3211559) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 12080414772) (lf 7449485359) (lf 7449485359)) (lf 9445602263833815416992) (lf 141302345474257)) (node (node (lf 102814874558611) (lf 3359063) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973740181) (lf 128657491050586) (lf 101716973740181) (lf 101716973740181)) (lf 129207314784459) (lf 66528037642281)) (node (node (lf 123705863938201) (lf 3506559) (lf 123705863938201) (lf 123705863938201)) (lf 106115288703129) (lf 14295916691) (lf 7584210993))) (node (node (node (lf 1679517) (lf 3219847) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 15033573472) (lf 97318121824421) (lf 97318121824421)) (lf 69823216672799) (lf 105180088500219139439820828)) (node (node (lf 7822122132367603810436) (lf 3309873) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 12214730806) (lf 16040583343) (lf 16040583343)) (lf 14161633475) (lf 6913024067)) (node (node (lf 4093878293) (lf 3162467) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835849238) (lf 1015908) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13758980293) (lf 130857656139978)) (node (node (lf 11476967587) (lf 14227767301) (lf 11476967587) (lf 11476967587)) (lf 94905178124558541550665770) (lf 990909030104334484) (lf 1859763))) (node (node (node (lf 1695903) (lf 3244301) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 10201251864) (lf 102816082665643) (lf 102816082665643)) (lf 140200551833775) (lf 53332690034775)) (node (node (lf 819742003801809030) (lf 3522875) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 797232803100295312) (lf 12885606464) (lf 797232803100295312) (lf 797232803100295312)) (lf 56630687883331) (lf 57731273252903)) (node (node (lf 4228128799) (lf 3309935) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 17046683772) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 8389435469)) (node (node (lf 88255274378863047984037892) (lf 1015813) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 855787295844155546) (lf 6510272537) (lf 141303956185273))))) (node (node (node (node (node (lf 548871) (lf 140754200363192) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 10200743943) (lf 99517413531813) (lf 99517413531813)) (lf 35738222026797) (lf 8120967193)) (node (node (lf 401425) (lf 3211535) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 128653061865496) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751483038) (lf 69825364451415)) (node (node (lf 3825410071) (lf 3375425) (lf 3825410071) (lf 3825410071)) (node (lf 3691421747) (lf 128655746220096) (lf 3691421747) (lf 3691421747)) (lf 13893165251) (lf 13208364209916567371814)) (node (node (lf 4228112407) (lf 3482023) (lf 4228112407) (lf 4228112407)) (lf 35737953558569) (lf 16040714443) (lf 69826572574827))) (node (node (node (lf 73733) (lf 1720444884831944766) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 15033491552) (lf 96218610196643) (lf 96218610196643)) (lf 95509714830349899919622172) (lf 121510733373595)) (node (node (lf 14161191059) (lf 3277083) (lf 14161191059) (lf 14161191059)) (node (lf 11879686315) (lf 11275206696) (lf 11879686315) (lf 11879686315)) (lf 141300197744801) (lf 1144037465621381278)) (node (node (lf 1269787) (lf 3244363) (lf 1269787) (lf 1269787)) (node (lf 12550824099) (lf 15033172054) (lf 12550824099) (lf 12550824099)) (lf 127556637982856) (lf 9076870067985174806694)) (node (node (lf 35736342749209) (lf 3391869) (lf 35736342749209) (lf 35736342749209)) (lf 106115288719541) (lf 6107603027) (lf 140203773485263))) (node (node (node (lf 9739988966106397196292) (lf 141304358969569) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31338833174565) (lf 11274616849) (lf 31338833174565) (lf 31338833174565)) (lf 35738356244511) (lf 68725718605909)) (node (node (lf 83418980732527781374738436) (lf 3424553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 12080611380) (lf 7449468967) (lf 7449468967)) (lf 5033746499) (lf 1013431976714698912)) (node (node (lf 120409073901723) (lf 3359067) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571348) (lf 15033204832) (lf 846777897163571348) (lf 846777897163571348)) (lf 981897982156300482) (lf 136355080093864)) (node (node (lf 8265006124671624773776) (lf 10201636888) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115288604825) (lf 5704933397) (lf 1007715))) (node (node (node (lf 647185) (lf 3350935) (lf 647185) (lf 647185)) (node (lf 128105521160357) (lf 917521) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117051) (lf 123709890977949)) (node (node (lf 47832447000599) (lf 3506485) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446959) (lf 116560715481146) (lf 62126769446959) (lf 62126769446959)) (lf 55531042021443) (lf 15772475619)) (node (node (lf 10537361557) (lf 3424613) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091735) (lf 15436054630) (lf 105015777091735) (lf 105015777091735)) (lf 990906280989769924) (lf 7584178277)) (node (node (lf 15235080355) (lf 15033171973) (lf 15235080355) (lf 15235080355)) (lf 105016045559979) (lf 6376054855) (lf 16712130743)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389615675) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 810742502000967812) (lf 12080701492) (lf 810742502000967812) (lf 810742502000967812)) (lf 33539064504349) (lf 52233044189211)) (node (node (lf 1712273) (lf 3326223) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 139648178307096) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738356260913) (lf 69825364418591)) (node (node (lf 2214797321) (lf 3522881) (lf 2214797321) (lf 2214797321)) (node (lf 3959873587) (lf 139650862661696) (lf 3959873587) (lf 3959873587)) (lf 15637995717) (lf 135805726957799)) (node (node (lf 10805829787) (lf 3506547) (lf 10805829787) (lf 10805829787)) (lf 66524279136297) (lf 8781650092566125297862) (lf 69826572574799))) (node (node (node (lf 1122437) (lf 141304358953199) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 15436144742) (lf 127005338443943) (lf 127005338443943)) (lf 106115557187741) (lf 120410684874907)) (node (node (lf 12013756563) (lf 3211553) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 100067638165556) (lf 12685025453) (lf 12685025453)) (lf 141300197728433) (lf 6510338129)) (node (node (lf 50029859659795) (lf 3178833) (lf 50029859659795) (lf 50029859659795)) (node (lf 31339638579237) (lf 917590) (lf 31339638579237) (lf 31339638579237)) (lf 50032947060803) (lf 57731273498665)) (node (node (lf 53330676293657) (lf 3506557) (lf 53330676293657) (lf 53330676293657)) (lf 106115288719529) (lf 5839151171) (lf 1144045712696983758))) (node (node (node (lf 368657) (lf 141304291852512) (lf 368657) (lf 368657)) (node (lf 57728185999397) (lf 12215001142) (lf 57728185999397) (lf 57728185999397)) (lf 69823350956087) (lf 53332555767885)) (node (node (lf 117108525670547) (lf 3195179) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 116560447045686) (lf 12819243183) (lf 12819243183)) (lf 13356277955) (lf 1153045214430625952)) (node (node (lf 2214830107) (lf 3277149) (lf 2214830107) (lf 2214830107)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (lf 6241755211) (lf 7181459499)) (node (node (lf 2885984291) (lf 12080685108) (lf 2885984291) (lf 2885984291)) (lf 7084382990303170461848) (lf 5704818709) (lf 811059))) (node (node (node (lf 647199) (lf 3547567) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 1187964) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117039) (lf 123709890928797)) (node (node (lf 84023517438318590189256710) (lf 3424567) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91880723694654925561987088) (lf 12483067962) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 13758931139) (lf 15772442787)) (node (node (lf 12684894365) (lf 3408231) (lf 12684894365) (lf 12684894365)) (node (lf 135801968320663) (lf 15704490090) (lf 135801968320663) (lf 135801968320663)) (lf 7449747535) (lf 8389484621)) (node (node (lf 29139809902627) (lf 15435874309) (lf 29139809902627) (lf 29139809902627)) (lf 103916399583387) (lf 52232641470487) (lf 1144050661371723958)))) (node (node (node (node (lf 1204359) (lf 8255266907) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 12885426183) (lf 56628003282983) (lf 56628003282983)) (lf 35738221977645) (lf 104576584825608357357961242)) (node (node (lf 3422724115) (lf 3195157) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 105564391079976) (lf 3020251173) (lf 3020251173)) (lf 11806208975238779568160) (lf 123710025195679)) (node (node (lf 101715094462613) (lf 3195205) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 14227898452) (lf 3959840787) (lf 3959840787)) (lf 15637995657) (lf 128108608413863)) (node (node (lf 10671579287) (lf 3408249) (lf 10671579287) (lf 10671579287)) (lf 66524816023605) (lf 12396644407632502292496) (lf 69826438324271))) (node (node (node (lf 73735) (lf 140204310388959) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 16643981319) (lf 127005875298467) (lf 127005875298467)) (lf 106115557138589) (lf 990912328639266970)) (node (node (lf 29138736029715) (lf 3227941) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 12080300084) (lf 3288719403) (lf 3288719403)) (lf 9445602264933595545760) (lf 123710025212113)) (node (node (lf 10404368998033204142098) (lf 3375445) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363446580124630417428) (lf 123159932829786) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206509478091) (lf 66528037642341)) (node (node (lf 123705863954585) (lf 3408255) (lf 123705863954585) (lf 123705863954585)) (lf 136901614297257) (lf 102157552558725185994768402) (lf 1144045712428351662))) (node (node (node (lf 630829) (lf 3162371) (lf 630829) (lf 630829)) (node (lf 89464347826474012186542088) (lf 704529) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823216705583) (lf 68725987057693)) (node (node (lf 117110136316053) (lf 3178801) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 12214632502) (lf 16040452267) (lf 16040452267)) (lf 13624729795) (lf 6778806339)) (node (node (lf 2214830101) (lf 3375457) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947558) (lf 15704342628) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 630853) (lf 131407411962027)) (node (node (lf 6644097059) (lf 12483338298) (lf 6644097059) (lf 6644097059)) (lf 9150449853405299277976) (lf 990909030104334484) (lf 2023635))) (node (node (node (lf 1433735) (lf 3227913) (lf 1433735) (lf 1433735)) (node (lf 32438747504683) (lf 102264782405656) (lf 32438747504683) (lf 32438747504683)) (lf 140200551866551) (lf 995415378645057692)) (node (node (lf 100615985488019) (lf 3391803) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783085) (lf 12483264570) (lf 106114751783085) (lf 106114751783085)) (lf 954875284410613892) (lf 13134550210374361710628)) (node (node (lf 14832607389) (lf 3309933) (lf 14832607389) (lf 14832607389)) (node (lf 9076626847213796245654) (lf 17046683760) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7449862223) (lf 7584129069)) (node (node (lf 55528894308389) (lf 1089648) (lf 55528894308389) (lf 55528894308389)) (lf 102816351084699) (lf 8120885333) (lf 141303956300009)))) (node (node (node (node (lf 1597587) (lf 2089087) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 704519) (lf 56628540203047) (lf 56628540203047)) (lf 68723839311901) (lf 122610379350219)) (node (node (lf 82814444134824463330082835) (lf 3490073) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 401453) (lf 123156577386536) (lf 401453) (lf 401453)) (lf 106115691421857) (lf 140202699612319)) (node (node (lf 828750302635278484) (lf 3211591) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12148170899) (lf 136353669906516) (lf 12148170899) (lf 12148170899)) (lf 15638077577) (lf 9076870068535266394278)) (node (node (lf 14966579351) (lf 3539321) (lf 14966579351) (lf 14966579351)) (lf 35737953443865) (lf 15101206733) (lf 110621361578709332567638062))) (node (node (node (lf 1122439) (lf 1153061708850118846) (lf 1122439) (lf 1122439)) (node (lf 8486322024707362447494) (lf 17046683655) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 851282596235411612) (lf 53332555817037)) (node (node (lf 29139004497941) (lf 3227943) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 126455917625396) (lf 3154468903) (lf 3154468903)) (lf 1597507) (lf 123709890896033)) (node (node (lf 120407060603027) (lf 3408215) (lf 120407060603027) (lf 120407060603027)) (node (lf 99517816152213) (lf 14630649946) (lf 99517816152213) (lf 99517816152213)) (lf 120410416439491) (lf 16712016103)) (node (node (lf 123708011454621) (lf 3539327) (lf 123708011454621) (lf 123708011454621)) (lf 136902151184565) (lf 14698569923) (lf 62129856913489))) (node (node (node (lf 1679533) (lf 3227907) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 819217) (lf 128104447402149) (lf 128104447402149)) (lf 96111964126363120197550110) (lf 105181121517887267174711324)) (node (node (lf 7822230220957683957892) (lf 3375413) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 136351656640566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15235375299) (lf 6913024035)) (node (node (lf 6241361941) (lf 3195235) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579116744491030) (lf 17046683748) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832738507) (lf 130857656139946)) (node (node (lf 12013838499) (lf 14228168788) (lf 12013838499) (lf 12013838499)) (lf 94905178124558541550665754) (lf 120960574849172) (lf 1728691))) (node (node (node (lf 1695919) (lf 3260685) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 119856968712216) (lf 129204361732267) (lf 129204361732267)) (lf 140200551833759) (lf 69825498701915)) (node (node (lf 819742003734659206) (lf 3178813) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864788446912544912) (lf 119859653066816) (lf 864788446912544912) (lf 864788446912544912)) (lf 56630687948871) (lf 61029808365639)) (node (node (lf 6375612447) (lf 3342703) (lf 6375612447) (lf 6375612447)) (lf 35737953558581) (lf 14966989007) (lf 8389435437)) (node (node (lf 88255274414894044026257412) (lf 1089660) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 846779546229620890) (lf 8120885273) (lf 140754200477928))))))
set_option maxRecDepth 524288 in
private def p2458922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac013873319551aee09186bb0d8618c4294852b09a2160c28640258fb2270c01280d717fa0d1c65ec2b1069132ae176825a986f1ca43a08cbd13d627bc1aa86d30f1230dc6504c5b8e521cfc6558c5a997f240c4f74cbd8e521d044f589ef19421e244b4882510da26ea655c9ef195627aa481cca113d5117e039845f111625ec4814cbb88160f7a65cc86f133d32de18d842b0689223e4aa886780e6219c4474cb58fce200a659c41107bd329e3c48ca1194e208a658c33b195f106c4fe4cad8fba1d7a12fc729109228041d987e70056009c6198c010632110c2508211104e0d144d9825f10e227244618256991b052431c4c898f32208a083c3ad10090416082810713c2039c64485ff0bfa32344e84cab99163282654c1490801232e43788ca918f266c4634ca79836258a652c7451391328e5ce881c991b27e44f38c0f19193286016802b1825327e3f5846d18652e765ce88e2993b1e2464dc6d30e0932663698708992f1b4c3c4872b0e0d32562308c5c992708c438f4c91864211dc1fd4c8f8d02209a644c0e713a2038401580290bfe17f42f4810713f2279c3f38c8d109a211c64489d913fa27d450084430892314c4ea89cd0642106c1ba833b076e23844e4886905da242424d4c8d8fce00b4015802710061ffc1db83b30e521cfc4e489d913ea27bc4f582ed0da6096c37b8c8b98f22312644c84d108e27644fe89f51402209c4d98871120e125c24c841b05da31ac4e64c878f5620f24abc8231836255a642c2d90101320e1d68802990331ec4844c7f8ba2277247fc8ff084d316e01580270e521d1462d4c7d877e200a63dc9a911c131e64d48964913f256c44f4c1f972a1e2460f4c778cda31d627a85d491d723ac4da8906933321ac4cc4c7391ae22864d088a098e326644cd890a98df08644e44c6d843227ba635c9c918d31d146124c67904e15dc4124c6580e604dc44388a39346228a631c7290056009c12d82ed13e9317e62f88de98c31e3c4114c5f90e226cc4134c5d86420dd262dc25713913166015802908360cec46f88e110e221a44d98909104a1ef424a4c57933a31564b9870698a71f9c18c83ad06e93146205881c989f21b44644c4d8fa6237c4da89889897150c31c4c4989e61752623c74107922002622c3371887237c43889b31045310640e8c3f932e269e4d489a6987b21343ff4c3b805600a4183833706ae30e65d688de9753119c5d44c3792ca1c1c61ac86912dd30ce18c83a706e9304660888c8986316e43318632985f21bc4744c2d904e2802615c997185326a44708336984f21246064939935224e2612c3c31009308e37b8c2197c2239260fc825183b265460dc9b5136530664fa877313d5305e4b68994982b190440e4c138da61bda608c9871339303e4238c0d940220244fe48bf932622fa605c3b3100130261ee88f590e223d2603c309180b00ac014833698070ecc4014921932624825f6cbed11c1300618c87e7075a0dda469c97b11a52ffe1848411066525b64da896c97fb1f643eb85d90bb60d1c0bb856500c12fee0bb86750abe1d8a5fcc7e3108e200a5fbc43500c1040e18389b3137221c443588df120e23bc19a849702060d625f8c58b17e12fd6146876497e71f943f04bf185ba02025f7c37f0e561f1c176821903ee1c1c5e3c25312da26d446143ed8fbe0fb43194bb5976a2d2c5e38b4c97db26a44cb4beb81d603a45d24bdf9502030455d4bd591e225ce4c38972978f1d9c5a34bb5976a2d425e2c87917892ed65da8bc705160a341428a5d144e27a4404880d16a62cdc2a285430a7a2f54011808100c22f7c0a4832908f62fa60bb83fa97cf0fec0d0863297bf2ed45e3828b051a297451389e9101220345a98b370a8a2f7c0118be5829218ca5f1c46507f52f86436896897a7039c1ac4bcd84320d5a5dac9e9144e2f1c1468bb517aa2f325e2c77700b12ed65e98be114ba289c4f48b51101a2cdc0a38149178a2ed43ae4be197c218e45e64be1978e0a2c5e68a5d144e2f4c5efc69f0d3a02025eec86911c20cd25edc7e90dce1f825ecc4f516fd2f5e3a287fe97ab17042df8022978f2f4c5ec8bd517ae1f742008a5d144e11ec5e34bd997aa2f5c3ee840114ba289c5e48b5308f611e4040854317992f5e5138a5d17922d4c5eb8bc50ebd2f5e5e48b5317aa289c4f4847b08020c9c19480230ec615145e64bd594ba289c4f48bcd028e05245da875f178a2f4e5e48b5297a3138c2ed4bcf816a176a5e6cb37179720345a84bc990122d425e3c761178b1ea43d380809787221c5e0c05910bb217443d4bbf8f0a1c1a5dec76716952eee42c80bd1773215c0074bb78dda15143b14bb58dda1bbc0114bb3801e016442b89a110f12ec61ab8baf932a2eb64da88ea9757150c34e863097530c6c21583fa97271f743ec8b92974f11544124ba5843a087c5d1c00f00e6216c4d188869743221c0394b9f8ee62d325cec86b13552e6e3e98b91131226d44ca4b9989aa13443ae4b97876a048a5cac7310fe92e4e118872297231cdc3fa4b8f81ae176a5c6c39715992e2e56683a115252e265c38acd072e2aba5c3c38507162aca5c2cb8516b62d943958b72970b2e145aa873116b12e16396873716c52e0e59485fb168d2dfe5bf8b8197022c442fd8b14970318042fb8b2696ff2c7c59885f5169d) (ReplayFast.packedGroup 6 0xfe266dc443107d2f4605a8bd099b303441a54cd7998a1f8266ac1f70ded334e3ab8400995720446554cd184321c1a61ac2190fa61c1c61a898a999f113c62d8ccd86ae332e4dc88ef933623ba664c9b912e3266c4b84cc78dce1d72662c01d003e1bc2661c1f70675330610c8cb985da0962641c7e7190532c649e8994995f30e41ac4cab8f0e208a653c5c1029532963c1883c994308dc393490f8a9218e2437c86f121d322e340882298df0c3c1ac4c6b875a0c641a24c638f261c1a62ec357048a125262cc5af10b131160738c3b888a0d6242dc9a310b52f0e5e18072986f0c1c1ac4c2d8352113424c4c29817e0cd2613c405092d303e1cb8309080a0cca5dcc7430e3921e643c805890b321645dc4c0d88da12ea603c41b10392ff60608334940301cc3ce888d12a625f2414c449105110ee268855d09ed10e621d805b08710da60ed8369069127562dc8632938708c413849c1875e0dca4b4c83d108211c45f849658aca13da49bc46d108121b61e388698382048a12fc02510d22724436839b04be2732438c50b0e3921b643489c913c2009443885e904be2734015802910d9097e12f89d9020a27141de89e1004a03842fb85fb13ba279c0e088e891c33304470486d8fea21b44cb87cb185121c6438802484bf009443489c90742097a474c0d7023d23264748cb90fe921a64f0802512ca04144e2804901c225a44e689c1024600940158029126e270c46481c113b21fd44cb886911c232c24e1c02513c217ec4f349c1804a04144e2802b00520df41da89d1060e0cdc4708869132e1fd449bc937004925a601289e1020a27141e0804901c2048406b89658bee2772464c37d004a04144e280e1024604840e080d713b20e5c4e648718e7627aa436c02501c200ac01480270fea26544cb899d10e221a443689b311c2232419b8c0704ae0c1418389d5042227441bd844308ee30b249bc9f50e6e27aa481c9dd0bee2782435c455191d0d4e227882484bf27d401580270e7a0bb43fa8c1104b500964fc802504be0df41a9896510050d4e01289f912ca27e40128c2713b2097c1a989cd072627243a289f9126e097a1a9c9f9004a309c4ec825f06fa03841a987291205097e01289f9020a271412f886b12cb1f8c606486b8f9600ac01487ff0bd6273419b88e110d2200c46283cb079a32ac4ec45eb878a200a12fc0250f9627e40158029184e276460789e704be1f9c3f287e30fee27444f089ef1402113c34089f50f1220ac4d9887111be0cdc5fe89cc84bf00943e587c7005a00ac014825f0e5221ac4e683370bd62392435c9f904be038466145eb90da25a437b89ea84bf27e412f880486a720144fc43518dce1c7212fc9f9004a309c4ec87cb020a27140158029078a0ee41e689cd13a231bc4e4402593f2097c01283530bd61f9c4e883510fc628043f289ef13c217a41aa89f512c61e2443889b3105917ae1be880286a70df4403402584be27e401289650fce1f943f189d113c227bc500835306a20dfc4ec884d13ce27d46478789137221ac4b889ef0bd61c2c39589ea92cb0df4070802b005224dc4b289d9109227f450089f51382274464a89d50612104419c88e510da25a41aa49c1870230dc4e449658726329249bc37d10091aee60d89a4804b097c1be89f9020a27144e689650fae1f9c3f287e30fee00944e889e11402277435d89d9109a17d44f346bb93c216941be8105138a03844e0802d00520e1c2f485f51392316c4f389b3009221c409189fd126e1b0435d85d092cb273412f837d13f227844b289d9109a21244f38a01138627d24b2c37d100a1ca407089038056009c48189d1180208444fa8c6913920bb412a88c510d225941aa4903870e31aa1aac7290e7e32fa12fc9f906aa097c4e68105138a00ac0148c3b188a1f9c3f289d113de0c1c19b88e510da25a440387291205311608289c504be27344018c3b805600a41dc83cb079a27444ec89c9060e0cdc4708869118a318c3ff87e50fc627bc5008219089e30ea1aac9f904be273407089e1195e0d544f3884d108e27644fe89f514023164221844f089227444ea87e718b90d56657825f139a0d544ec8849140227d43408c4513871a044e18804988b00ac01487e70fca27444f783070f1231124e1c7290e7e27ac65389ee86ab32bc1aa89d10fce201439487450e7e27244fa89eb13de328464589c2998326a44624355995e097c4e6802b00520c1c19b88df11c221c443489b3118a24246368a010fc60d546528804995f097c4e68105138a00ac01483b907960f344e889d913920c1c637c33711c221a4462890906ab00ac01389f505da09441aa8caf092931b63408c5b889e209a4a0c99b1281097e08289c504be31ba49ec9b51279097e4f08cc113b22124500884d13ce1a0408289c5078a03842fa89dd004a31a440289c904be1cfc62d8c6d13a1330608289c5078a03846378cc114021f8c4028cc398d21cfc62d89c913de084410c8c0113a131be1e28803100e1f9c3f289d113de1d146378c5a998304144e283c501c233044e887e7180220141088c5a998327842f4844f104e26cc43888c317fa27d461b8cab98c627225fec9371186179408289c5078a03844e0802d005220143eb87e513de00944ee85f50ba2279c31d89f5138627244fe80490d77191c35d89e49387)) (q (ReplayFast.packedGroup 6 0x12e017804a808f020c01b80468037006c04040198032020200bc0170101008e51a8022931b2884011498b943a008a4c4ca190045261e509802292f728f40114961944e008a4afca3900452576520802292b728c40114953941e008a4a6ca09004525265178022928f28ac0114945941a008a482ca15004501de03b802280eb01d40114045808a008a021c043004500fe01f802280f301e401140418082008a02cc90500b1003e482800e80e7254c039486392a6218a49ac953128921fe4bd887e90cb25ec432486192f621822dbc9930b6d217e4c9885e916f264c45b48999326226243bc99310ed1b964d186e4924b268c49248cf9346233a45ac9a31169225e4d188969123268444848cd9342233245dc9a1117522a64cd88a8925b26a44c544cd9352133204fc9a9013d24ae4d4894891ef26a447b4893936a224a488c9b5128d0636488818c9107244444148fd922223f2445c95b1115058e4ad81629227256c4a64579930e15e23e9c9910fa522ae4c787d2915326343e9489393121f4a372c95f0dc922464ae86e4911b258437245b7926a16da2bcc92b0af1222e4968578899b244c266418d915606320b1c8a902c5027e448809e9107224c04f4073911a01ca43fc88b00e50166441805890fb21f402c486590fe0162007c865001d218e431800e90c32184007485f90be003a5fac6ef17e9040e1c1810297d700e45f54ba580762e92058c0af0161243e2e0890e92d301144b448578056215a69bc6d31a6d0da6191836890532054414486b902a21aa6b6c3cd1ae1120e19184829ad30f346b44d478fda36c2699c7ed1a8d2e9e1d88d3281df00e407742f3810e0bca178c08705e106c604281b0836702140d940c78052031a4b2c815174d07fe01581fe83f700ac0fd41fd805607f2111c03b0445088601d8220844b00ec1124501807a1402282c03d0a09140e01e850289db00b427644eb805a13aa2cbc0890b2d011e01380468b3302242cc40c5805203122d0c809104914361548d6c86070efc65b408d811a36ca01ac03512c9036e022850c811f023c2d040318062036a06ec03101b9037e01880de85fb023417e4301811a0c020e1c08d0605022e04581c2809700fc02541c9811607220e2c08b03892fc60228bf081f3010407c40fd808203f207dc04101f508fe021823e8477010c11d40ff808203fa17fc08d05fd071e04581c68483010c120423d808608f227bc03509ed083e019820e841700cc105420d80660832104c033041135be0188d6e9a4b1574692443b806a10ea42bc6d30dba1b7c00781fd10ae26844594db3854e0bfa6d8c3211a8d36be0d78395092d36b60bb86791b57017c2204da98a8618c26d3c5430ec536964268da3879235c26d0c1c10d9d367e3d18d9a9b3b26044124d9b8a861d726ccc5430dce1e8c3ae4d978e8220126cacc8f1621364e2a1858e9b231a045884d8f87062f4a6c6c7291009362e02481249b130ccc471c99b11c5361e58e8737162d36163438b12988f059425b48878fca311a43dc7e3107d1e564048d810f2a01cc44389a310f61dc43b780589b07066c1fd4885910a01ca6c0c6571aff108c40e4d7d85920b1c1ab4d7b817e108c19a4d7982be0cd2440c05912a622026bbc641162535d61e4880690bb1b4c58b485b90b6003a177c2ef00b2217446c4cad995a0fe248cc993123135ce05a8334922f268c48b4d718e8a201a6b7c0a302ce037a6b6c1dd041d35ae0f281e307f135a602481229a93352458b4d6785520fe26b2c7831089358e10e86df0e0d35862cf86c69abf14f43184d5d851a0fe26aacd551639356e024886c9ab317fc53d4d578ece2c6a6aac7731641354e3a288049aa32c746a58b209a9f16b45894d4d8dce1d7a66bc2d30ebd02c60588cd6923b268448e4d4b8ee62c5a6a4c7731639351e11883729a8b0c3c22a83de9a872e9c412848588922b32241c23706f50de6242807b09050dc61bc87d906e1324e3f68c929a83117469fc68f104d34f65f683329a7712ac25083729a7306842434d378e5a1fd460b87089a6b0d241a2817301b934ce23580f506e934c61c3830f1a5f11141ab498b93161f4a696c3871a3b086468e8704990b010c642449d893a200a695c309060e2b2a694c6330c6a13742a44d278da61b545b0488593422212692c4d10a91348e1c5835881db01cc076888b12f62272690c3090665347e23b837a9a3b2f541ab4d1b8fc620f268cc8091915345e14687629277266c49d4d158a8a1d72689c7a11079259e4cd89669a2321244014d0f8eb618e2685c307180e0dfc6854cd58da61cbc66a4d0d8db61e4c6684d0b935623bc1ac48f3922223ca684c8111049341e3ad84009a0b02bc0a54d038f962092680c1f7066d307660e882299ff1cac64e8cc9104d33f6664882299f71f9467cc73f100933de115871e99eb314461f87f499e714b43ae4cf193761f144c2c987130933be22488248b87007401085c299db0d645f5835691132224039495992b62562487c01f0292243a675c7df0a8a18e41fb8bb699d31f743ae4a6f901e104440e48378b72187c3f088370eb929865308a6e98a3203c6284ce792da26924d9c81d03ee26c46178332930326cc4da898099cb1edc3ae4ce386360fea670c0d7024929a635d881c94c329a43b98a6099bf0c1c1994cdd8642) (q (ReplayFast.packedGroup 6 0x29bc32c865b10f21dfc5a34ea9861226ac4d288e3115223d41ef83dd03b21d4c13d805303e604dc05e83389d4f0c242088ea518ce3a764dc89b711c6269c47b8e6d1c8629bc1ef86591d3a228443c4ea58612104443f8885114e3a9453786590cb621e4604ce430532302446f4ea5861226ac4d288e311ea3a741ef4ea3861210443288a6f134a23d460d83df07ba20944138c8f0d0a3a0c3018a9b135618342088ea307020e4c71a4ea38586238c1848d211c860cd474e81ef0b8e229c45488d31d431d4c13d4e9f81860ce274ec3091cda0cd405e81369cf3317c22a84491d0639e456a8e17160139e622484551d3a39e45494e9d9d3e0e6422484551d393a7e3288a6f1356238c22484550612104419a80c11d3b17d471a4e9b9c2a29d274cc27b07c5317e62f8ac69d2f1a0455b4e958db21b5c42d4c5f98be2d42749c5a90b56216a748c2e109753a3e0f1828e81db11640764e8d8b4a2cd2745c5f516693a26587844515c53a1e191832512993a1615e82c704a53a0e2e28b7e9d0339dc13d4e7f8f122c1273ec449160539ee1e583b314e939e63018e149cef16a4370c6e1115139d63408a9a9ce71bbc141875e9ce3039c5384e6f996a2a4a736c309081e030c19a4c5f98be387e40a8b7c98bf317c70f4e6b8036005c0214e69866a05441ef4e679146233c13d83e3012a04da732c6e70fc20c8c1928d1512b9398e6478b329cc306c435a48c983ee1cec4648d209cbf238c72ec335016a176262fcb7d18be396e3408b3298bf317c5ae4e2f937e21bc4db88f71372238c1848449080a38ba62fcaab18be2ccc2fe8e1515c2383471b8b668cbf01644a8865e8ca70b0c632464f8ca6193c5e04e598736390e1848e428b970cdc3e685cb0ded131626284ec987330e44d04e578b5216ac42c4e5590062c0c1e58a829ca7392c4968e518b6a217a727c1f70da62f4270cce1915a539360fb8bd198f231ec37b8bd1066d392e3708e498b6624b2723c217042a2e8a60ecc1d0fe9391617684949c871034720c1f3066538fe12d8259039a089271ec2ed132104c62da85b302622e8a62ec44915f92bae1be830907b20ee41e58ad315fe2bac6de8405137226fc47188ef10de31746904e3b991e36bc71cc86f137d38de6da8455070208646658ddc9c6b38545684e3385da0e4c24a4e318796201a605c7e7181538be19a83df1b5e125c0a7809502f604dc0638899114938b622a83589c5724b4714c9b71045389e5bd8b530bf62cd2712c5fd1505388e17287c49c432d4470fcb790bf62cca70ec45908ae2f0a70dc0c710c2226a70ccaff1c2f1f9c6014e0d8fca383270ac7e710060ecc1dc8a789c271f9c1dc88029c2304cc5d94e0f913221f2706c73f0ffd382e5a38b290cfa2ce26facdf5162d263e176898e9c1323cc1ab4e07861224b2702c3cb1005380e2fa8b469c031f8c4204dff964237f65a88dfb8bea2cca6fcc76716e937de5768ae70bea2ba26f5cdeb026937d65a385f5165137ce36f850281db115c0764df19b6a37be49689b69bdb1b4c4964c55843231526f4c6d71bd1317e2248c5f134137ae4518ba09bd31b645d14de7924a14d26f2cde507420e5c5484de5952e0e6c5594de39bc60e3c1cd8aae9bc72a441c28a9295d72bac24249a1880a2682575c81510262baa6f0c8150909377e6ef8de1166e1a1c5934de18cfe1a045924ddf96a62cd433e8b449bbb0c3c1ab4ddb84fe1d826eccb4f0c822d022bfc57f0b1214a26ebca9f1bab17ec54d4dd38b2a164c5e14dd18a1a1db44a44dcf81b210dc1a34dcd8fae174c26886369b972d4c3208b449b930b5c16d81ea9b8f08d43934dc5851a1d7a6e1c5850eb937060cf80fc9b7f06bc35a4db78b12036a59ec80d10162cf2631c6db18c512162428db69b7b112422a8acc890b209c6da84849b7736d456e8cab15b536e60cd814a9b6f2b9462d8aca943b28745b5876d16b136d622a88269b6716343db8db180f61a9a352c6ef063a1f82350c6a500fa1a826b8c07900ea1a9a64ec80f10122be2520c5bb147b1bb43f04a39833e03e251ac4f50a4528c6278852293bf27cc4ef4a2f8dd21c72515c7390e7a2d6a513c347069a0c741054a2194422a4c1c48a7094430e7c1c38a74943b1da43b98b5694331dcc5ad4a1593d21dcc509cb470c822ce2507cad713962aba506cb250c822c9a4f9c9f3164e17fc5404a098dda1bbc0114a0382ea27fe33a85d482eb176c0ba85d493f70c7c2de87e093ef20344078aea93e717ec3038a7c93e3256c2fd89869353007418f89a893d329bc4f1c7731579277e5a78b310bfa2a2a4edcabb156e17ec56249d780ba052a4e9c04500861c9a2f8c6d3043224b438485f106b508260ee8208939f1cf43fa49cb83ee2ffa4e3cad707722a0a4dac61f0eb926a606889a386920d1c158820a93430c241c981f70665266e22283870929264e2a284e0932306bc1cf849a84130aa4104498f861e11141c3821906ae2636475849493170e1c10c82590bfa011a4c4c72b1939008e4fb8022930f278c4c6497b93be262a4b0c9db1311257e4e9898692bb27fc4bd495b93d225824a9c9fb12bd2536501895c929327cc4ad4947939e254a4a2c9c7129924164f889488a1b27b44a3448393962512046c9d7120900fe3f68482805f00bc01f403380661432040c2cb0119) (ReplayFast.packedGroup 6 0xc5568c5f0f2a234e4d588e313962d7a3cacb23155a16e44698b7b082229bc3ca88e517c218ec59185d509c638345af8cd516d1296e369872f0ded1e5631d8794948f060c5a948d3882223245af47958612397204cc09501320f8c49682c111b1000e13b860d07b2317c64e8003153e234c523838107360e4c1cc8ad5169e1e545804a4794b6279c51283090822282c4d589a511c623d460d833507be20944138c6702a20254757818518c9282e184841114de1564604811102aa057c1ef833511c623e2469c45508922b54580800707360e645a787958f2a2a02003c4491602115456a80071c2e2d3a088c65d10ca253a003c41111922d1a001c2770c1a0c2462f841107b232740018007153204441be8e75104e26e44db88e3134e23dc53783df07ba18ec09382751baa2aa44698a71070639ba469c5b9100617642ea87d50fb21f943f38dcd016a03344ea863709063a2c19c46538032120a088c9c9148e0c242088e690222209c4dc89b711c6269c47b8d21066a29bc1ef83dd052e073c04a865510fa220443288b711aa229c0fe81370eda01b413d41119cd2282c523830908221a143418d951356269447188f518360cd41ef83dd104a02543294007861210441ec8c9d0222001c1be838107360e4c1cc8027104e26e44db88e311ee0f7c1ee89a704ea049c2dc830908220f6464e8a6f1b0218ec32a829911a6200c70a85d90baa1f543ec87e51b9a29d405a80cd13aa18dc19c895f1d1716140f686a703d601ec11f48d393f229ac43e889916b607dc19c8095018d1d4e00c8952804f1a0471a8026800f04442dc860d061210447348e5f1356269447188f5183630146908e43066a0f7c1ee8c8f104a209c0f7809505861a1409b88a5114e226446980c704f61d4c45485b7000e295c7074e5f86121044537863b1b2a209c72f89b8995f00946028caf13a139a618484111cd136563568a6e82232dfc6ca838107260e640884d95861210446ca8acf1d1639a66c089ab134a238c47a8e689d1729544ee860d061210446c88827137226dc47188ef134e23dc1ac8a6f07be060432a8b529b2b18346ca87e71c5e300c57d4e799b022e746bd4e0f8d061a1418484110f2e26ac4d288e311ea306c19a83df07ba209405b86528f2f1a0c3428309082229bc32a8c09178222045d089770f2e20944dc89b711c623dc5a983de8f2f0c24208879705861e441ee878111f2238c4e54c0986123022503ce0f018d000e22a844900062a4c54b8dd511cf385c55440038892115413b83d918be3274001837d0732239c4468a071006385440387e515b22b447458681134a306c73c88229d171ca43408455149a27442dc845708b20c242088a6f1b0218ec32a85d9016a39e441189b911c625c419c81f3048e2f0438584ff174139e63c48adc940f000c1cc844908aa0442473cc5f07b2327413b80030736227e5ad877316e51bee0f98338804f1a04598400388921154001802714a6385c52640278006115c22c860d0612104401388e3180a34847218335139607bc05a86fb1af617f40848b110b72176431d8a6f134a26bc47a89591452094435a888b9ba62cba37dc8e30892115412dce15141d044670a8ace804f183447c89ab1372096c53788e511be239c35686b3189e227c44585fd004e287c37d40278052009c08281108df7208c30686fb123f1e3c597488b88921154445845508922234411860d0df61e3c70a8adc84a3115c22c830908221a0c12848d98e9e09ea37dc45708b221fc5d088a70df5223650b8a110f2a281a445c9c513b227443cac7e71c091bee53786550822360422b845906122f043ca81f305321dfc14f83e3026e0274004800b11261b9437d870104a5096e4d58a6f0caa10446c089b911f2115c22c8309180a3484721825b16a607bc43c83e3119a09ec50f874b1a31000e00185059356238c4e58b5b0bf62ca2128cba117821dbc733400388ae1164184841114de360431d865511b209444718999180a34847218335139607bc5e0888110ca02d448f889b0d5a1ac44458607018e002c04c88a9000614145d0488b963e1d362dc85d88a0b1fd42fd87350a0a22343ca874d1046222c4de48d9882229ac4648a5e84a3094408089de84b726e447c8a6f0caa360422b8459061210446908e4316a607bc5e0888107c62e8446a868304f61e5441142519cf2096c12885fb13f1096e2fd8a3684a326e468c87830d0229bc32a8d810892115c22a84590f2a17ec56f8b6d16b628640fb89cb0efe23945e08c4f10ea23645d0804705e6322412d825116ca1ca410887ed0dce1c7a741cd211c8607bc5d94e7988222cc44648b2896a70c24721833510ca0254453813684ef09dc7458b5284ef0c2462f841107b2327473c8ea313ce296c13b806d164e16943478ead104d09de7418a9f14ba296c4f3860d0612104475582b51d3a0e041c9839915aa2c0454087e7164e16947578825137226dc45489a711ee1b4453783df07ba196432d874f04ea09dc4328b4b176e229c3af81370ec602442c3895b06462e9c00c4e9d94b6279c18484111d5e3a744124eaf8f222d32755ca9f14b6279c306830908222c9c2d28eab1d5b26e44db88a9134e23dc53783dd0cb2196c3a781d90532220446a827a9d5728944f38a5b08222094633887f00e6221445388d51d52)))) (q (q (ReplayFast.packedGroup 6 0x2bf232fce6f0b8a0c24306865f182626e44db89bb1c46259c4778971130a2c347328a8d07962474570838106ae086467d8b66923b2dd440a83090fce363472d8e4f1d163abc124c9fd1476171467c8b6716ba1b4c67f8775192e24b437b84c10492085427587c5122a164c48e88590b621402745c7e71d162dd2727c7e71b1a16e41848e4e9ccb16e418483991cca2b84755c3591d47039c5994e658fce0ecc6c68e638732393e67c8b671c9e2d72609c8151cc51dae1ac8ae08df736e431b465f9cde116422a8457089239944dc89bd12ce238c4ac876b06fa2b843f38b751b1a396c757837d0b720c2432f840f067202d42ed84e319f22d9c6098b5c8cbf3a8c4fe8a6d0cbe1bea751c77716b91bee1cc89fd14da28ec6ec88af17821dd45ae465f8b7218342e2863b0cbe176405a840d8612103437d476b9cde39944de8959137626144db88f71372238c2248455161a2b8473a87e716ea363472d8449161a29b451d845708b2110c30685c5102a3aac7518ead0ed6103c6908eaf83ee2d723b5ce43061230146e98dd90f8a1ad445782e1034a2f04259876b08060cd469081ef1ccd3ab67218309180a30a432f4eab88922c345368a3b1c860c24602845708b2110c2e289291ba63a8c3e282e10cbe1ad40d281090966100c19a4ea388aa3a765708e978fce3a2e3c48cf916cd399622a88151cb6208c3c185b916ea2b8465587890fce2dbc7328b669bd337a43184e7587662b82737c84f000539a661f8a6e9cc3170419287e09be7233413d46438c8637ca72ecbc110f22e8442c878f0a6215e2717c4491c5b10146d74e23902a0e4c717465f8ab2197a70cc3231c2b1bbc3f04e0f9b2a17626f9c12d0c2d153e30b854f0c35140e063800b0126140c2f94de9833618da6eccdd31cc1375e0d88dd590fe22c26e6c2390e4d372e11983729b2b059c05180309aef17ec5974cbb82ce17725d7c73504321fd45d78ddc996b1fd462fc73d165d30a61848c288f2f1e0c3cb4c29881e35e2601c55917812a7e5d08a4b919e09ea524c601159d281613d81d304ad24a6184840f18511e5e13a875e80070f6462f8c9d00062b245488abb0f2e2ae432089db125226e44db88ef149524a655d8ab90cfe24a23cbc00318be0f6464e8ac91492273455d8a910c1a1e5c50289b9136e26fc47788f71496195432b8a9f155e0c3c22a841310f2228465a838d18060d6265ac30f08aa32d4209c41305320f7265aca7308aa195c32a8a49139a21e44508cb5061e0df41e583591566026c65d4cb58caa2734524865710f2228422a830f10061f9455f821906be300e04d881b07bd2a7e43787e71c2629cc54f8802969f1e447114aeb88b2115c5d04a9f86fa0ecc4458ab29497269c6288a4b0bfa2ada525cab314e6384c7028aaf156e1f941878455157e08641af85e5125a1b4c55e4a058006317c1ec8c9d15921e5c55d8e97125336d44138aaf08921f9c6018ab291cf1dfc5e048d3861e38b2445c449004d1e5e00189da87b70f741f08317026d09de39a821917621fd20c0c9ab134a244430b861502660f6c2b88de91151009e20581af092d001e5258017003600644a3400398be000c003802681db14bc30a4027955a06045568dcb11a629ba003c00307b2317c64e800706fa009c54f8a9d0a9a11545498dd7196a2aa2013c0070006317c1c0839b0732009c13b83d9193a15340768b408a0b1aec5374027800e0e641cd8381004e09de56a8b4f1c262a02013c00707320e4c1c0837d00060c241ec8c5f193a009c076864114de26ac70a8e35100616b43f288a915b21b4c56b40ed95a6384c53f4027800e0e4c1c0839b0732317c001802708ae116418483d9193a2d046ec89f9146e29ac53789ab134a25044888c1b10462cc42d688a90c2a185c2b884cb02662e8444480ed10b624846f985f284b719446bb40078006317c1ec8c9d000e2a7c54e854d08aa11245498a971bae239a003c0030612317c20883d9193a096c59b800704ee237c61788f5183626c41ef88270c1e29ba13bc9cb168d026647b809884b7000c1ec8c5f193a096c734854d13ca288c52c8929168209dc46f8c2f183626c43cb882684ef153452c8a2313ca39a413b83090822348472181ef0a0a29fc7078827137226dc4d388f714de397c1ef83dd0ab2168c4408b531152235403688d88a0b153428289a51836323c59245058a9a296451189e51cd2397c3cb87d715d6200a12dc4550892141412d8c2f136229bc3208e1884b71414224845708aa11641848411180a390c19a89cb140a190433f8a6f135e256412d8e790bfa042451486b50112222a502c44908aa3862282ca050c8214145374cd582e20492502cb41125317ec59242778612104413b854d13ca288c52c8b130ca229bc4d288f518360f74412882718ce0b0c3428ea48a9b190433f8a6f0d76209a13bcb7f04ee2c4c3208a6f1356238c4e58b1684ef112422b8459061210443288a6f135626944d788e31222306c4ac8c051a4239b47218335139607bc05e80c104ee19fc2d388230c2a22a42b8875109961534456c53512520164502800e8a9b01442a686b50bea06c44568a1f110909de060844908aa2b4c3f38e548007000c556827703030e041cd839915c62dec7098a8e8137060404d813698cb0cd405a8a6f0f2b18ec2ec427784ee) (ReplayFast.packedGroup 6 0x6a41718ba08f7f000c5be475185760962358cdd503651abe2628b4c8c9f076446c460991c60cd2206c6590cb638742e6840c8b8f220446a84110612291a2ccc81511be30bc60d89b1104629bc3c7856f8cb2196c4a140038006140e5a68b51098b1dcc5a3427998ce20940f7818505862e843c38a4a8493269c47640038006092412acaa700a71dcc5504003849239bc00186b100a620542a6841104aa1a14341868104f2194453789a51836209450f8a5705d70c244d288f507ba0b0c1ef89ab11c62854039887f174223544538ea90b563a4c09b81ef1d3d09e66c88255902a209c4db89a71cf109465ce8a6e80a7014c42941f387322ff2029c0530d0206c45888a57143e1a045978309082229bc4d588e3134a23d44d68985104207cc12a877b061229bc4d288f5102a104422c80c30d062bac451867f017a04dc1f189ab11c6285412881d90b8e22a212ac339049e092c0fb86af0f8a2d620f9c3090822285433f881517fe0cd47218e6d11cd06c63288b1083032e7419a405388aa104440a8e751cf639e44d289af183625644118d4d00a619047588815134a306c41183091356238c50a89af12b2244447a844908ae11643f881b10b4e190c0c088a90c2a193c75a84cb0ea2015c6f38aea8363205441188e30892115c22c8309163a32ac3c7860880a7205473c89a51836208c22a8eb11cf226bc4ac8d4d102a269460d882311ea26ac4a088e3118e112422b845508b2104418481b100a6015c0f9840d0a06131405e85f5123e2bac43388891bae228c4998877117e1ad409b80470b320f8c3c482eb0f7e09e41128254898b115c22c84c48a07115c22c8651098b2c743c7878915d6219c44b8923018e2c442d88502836339e44d789591a9a20544d28c1b10460c2420889ab11c6285447a8ead1bb206c402a80c3067207bc0fb84c51d6a2baa262c93b122e3a4c45484c50ba106c640a8823061210444718a150892115c22c864f03ee0ce405e85c711523a544578aeb036215bc35a464f9d6a193c5ac4dd9902a208c1848a150892115c22c8b1d19561e3c575887f119e22c46ec8eaf0f761ad2756c6571d59353652a86511a993ad63c78b589d5b19543288e1d0f1e2c7273cca6f0ca2352273ac41106120e6473a89ab11c6272c19a80c1162d39d640a8309073239e422b841114de1954328864113ba295450d8b1d0ed21dec70e88810f1e235441189b9136e238c47b8a4797fe291c75646b18006214c1248e750d613a2e3bc8e8a9d3b002404a840d04f53a5e12587c49ceb1a0472fcb2f1cb71dcc5944c658ee62a0a50ac02900560ce2506c7290e663aac40249438ef63872473c1ef04a11ac612486b1141a2854506881510461e2473782490d62239c6328e748c1321fc5758943119e24943048eaf1bad182635a85950c1216b44548615099614d26a6c089010a1ad2632c8151cf60f2c22a854d14fd283673782490d62239c5198a89167e0f2c3208a6f134a306c72d48e798ca1dcc6a688e7136e269c53785fd1419239e1cc8815061239e44138db510461e2475588e69ba719045374d4d8766353450ac9b7134e28526a6c8151b6a2b5a632c81506120e6473c8b3f0c8215345378455134a2b7460d87e70766239c41146b19cde092420885b918ca3a744dc89b71376238c4d388f7130a29bc31d8eb50ee63adc514881508221dec3b48a6f0caa18ec6c085b90612374c72f83dd0bb202d419c824f049635343c486b09a9b16e431d85d9016a0ce40f7802b14ca1ac635887c494cb09d43c1879104f623544408a651a9a298a6e9c8150ef629bc31d8d8108ae11642dc84110612176405a8335067200ac1258dd3049e3a5c3e24dd38112374a75bc81506fa39ec22a8e5e9d6b0c242ec80b506723ace0fb8b589d3b20546da88231cf63a74758ca3314221e243f38cf914593abe029830902ae053c19c8ead87c607bc13d4eab8fca1f9c56c4e9d902a36d473d8e5b10463a5e3c48e7599f639963b98b549cb72cbc40a8db515ba1f9c402872914ce27d4413845708b217141848cf916c62d6464481f70da62bac44289171cb626ac4b388a90dee16bc731c77d09d5396e5378d810caa1dfc43c4c658b72092420883090732396c4dc89b711c6269c6324795816a1e5272dce6f049217f440a8db515a220544118399104e0c2473c87e70766239e67c8e4f1466239a727c7730f122d52473c81513ea299c5b18b5919122bac3be88e684932aac1248dfb164136362d28b3298270f2c67d464f974221fc32788b11bb1197e192832312c1092640a83090b8a197c51d89fd168619fc1248b0d089210141c98827137226dc4df88e311ee21bc69083351c860f741ef8e2f092a07bc096813305c6393a124ce5b137626144dc897112ce26dc737865f1686363454683cb16ea19fc40a83091cc633ec5b38e370e662b843f38b5d03ee1b4c45487890492304a731cb43102a115457087e719f22ccc5b38e6516b9396e737865f1686363454683cb16ea19fc40a8db51d3a208a6c6ce97137226dc4778399102a0c246c684551d5536365708e750fce363467c8e6316ce2d742d18e5a9d2f2dd433f88151b6a208c5708e751d2d3a2e1cc89291c862f02719c4051c6539962d68e5b8da622a2727c0c7112a233442c8e4b04f5388e22488269827168c5e8491d8bfa)) (q (ReplayFast.packedGroup 6 0x26dc4d388f714de104c1ee83df14ca28de1c98381146d29960aa8559110225dc43e88e308220c244e58bff066a1e040f780950e9e217c7298e770221296622a8449146f2b745848897909a385a041c279112e020a47ec68b0d12104440a830914de1dec307864b0c9a0f7c5e088fd174226fc6384a238822205418488f518360f7c6388c67030a3a92127ce1d081e093c74b48fb88ae11644428e92917b228c18480550aa6174405e8e67026e07641f148979bca2864208881506120e6c39e89cf132e26744ca89a718f623dc4c28c1b14de1dec50a833318e230a43bc876903de225c1ee88250f12299244bcc290612104450a88151042022443c85c7119a183c74c474b87ba1d2c41247bb861210442e68334810709e440a8de501061eec41389b91332225c47d47bb8f76225e1cd8b308f771eec4dc8999139e2cc23ddca23102a208c52b8b310f1e1e247218309180a115c22a873d139e265c4ce89a7189e29bc61487790f7a21f470e8037917e00dc71f40838f7e09e40418de48dcb15bc537452f8cb6196470e408381060e6c50c440d8c96193470e4083882220541848a23066a225c0418827137226dc4cc89a7139e29bc2e68b1e810722f404185ad0a5e10344dc89b71332269c4e78a6f0c8e2c7a297ca6b14aa273c3238e68881b2054411878f17fe07bc721830908220cd4602877315d610344e78b1f1cda02f43238e1d10b629bc29789a512221852206c81510461e3c57588cf0f1232ac22b84590612104419a8c05132e26744d3892d14de1b942648c290c961eec04c8e5c8107115c7218309180a205404189b9136e26644d388f7139e29bc5358b1f0cb619643b485c68107115c22a8459117a20544118cab081a1e2404148bd946e17dc50d408397fe07bc7218a6b0106273c112899714b222f2206c81510461e3c655845708b22ffc0f78e430612104419a8c0515d629644cb89cf163e39b42068e6714de304647e89b094b30c242088335134e23dc5378c291ccd288e617899f11f5225e208881506120cd405a8ea9112e288c4134897912e288e4dc899911f7273c50c489788ae11545ff81ef1c860c2420883350b8a1dcc40a882319561e243c78a59144616b444b88bd044a020c575803d007228dc2f98cb1139d020e041808714d61cf44e78c1104b1225e44b88cf04f639bc1f188f911f622a448986e50996186a737c133025a031a511cbff03de390c1848411066a2d0451189cf185239a252cc81510461e3c655845708b22ffc0f78e430612104419a8c051af602dc51185ad14b226ac4d289991222273c51b8a6b1112387442f864b01d929661848d7b0f1e390c602877314de192c5148a5f1c39288e22b8459102a2d045118a59139e2bac4cb88f71ccd37965b9839b0822379213cc279155538de36a88a897fb07043644877872a2ff213cc877102a0c243df8e371cde28ec5368b75161a1124202839304f13a562248de69cf726845944e6f96ea39bc5994a4b902a2e845758a4a9cdf1a1c5a1868d0d1e21345ae89fd14da28ec33d88150612385c5708455070239bc46f8bad18360d646388e949cdf1ce40fb89fd14da28ec40a8309066e02d47548b21018239bc5468ba1038239ec5254ea98b72198c2ec488f911e1a4274acba10bde03a474a88929d47213470b8ad09d3f1a1c5974e379c6e2dd45868dd78726375a71bc8770f7e213440a83091c2e2b8422a83811b6a38dc4dc8b6711de1f941ac880307963a8c546487790ee2aaa749c92f0b2d3a462fb8a9884f309e46f34e7b8b221b32737ce431cda291a6eac7671651095e0fb82568113022404387c498e3205422b8a058f22209243bc8771cde2dd45868dd5089231c46f3487790ee2dd45bc88150f7e0e6c39e8a05139d372e4428d9190e6011a43bcdcb102a1efc5ba8a3b14da2de46ea839b0e7a26744ca8c4f1836209c6da88230886116422b8ae10f121e3c4448877117e3644546804703820ec47488e3e9cf3165c02c8932881f0c242078e9e97772eec43c4e75963a17dc5974dd7902a11246f38e39104d372e3df8dcb1bae2142737c39b07262c2a72cc5f715f509e64858909120e238c47b8c1b1c8634841ef827907b9379e2028e449bcb23245ac4dd98bfe2cba6ebc81516f22dd46ea873d140b265c4ce899518f623dc6278c1b1bae319c41287870f2236445998e59073629b451d867b102a0c24347868711122e845a18877119e011c2fb8b210cc627545ae812703ee28141f24dd7930a3644599845515c22a341d881c11042110c39e839b0cf61a1c5a185f71642198c3638b5d0b2223243e2840305c212ca6e5c8151b96375c4134dcb9b96375e4dc89991bab2de45ba839b139d372e22488151046372c5858de5161227645298a170e7a1e3c3fa899718f62c0c72c88c9081e1dd470e4dcb902a208c22b845508b2110c51d8a6d16f22dd4570839b0e7a1e243c787f51112267443b88bf189e3644546804703820ec471f82e10966100c4648b5c9b2317fc59946b38d66125a445c39f1115292e3c882e5149535363bd8d4d0ef221e26a6c657082a20725cec3231b951efe3df8b9d19e3278c5614b9d8f7e2b1a525ccf11049291e3ba8bc092870e7c0d78498924708646ee42158dbe085438347bf8006245c3df491f8ee62d7a48bcb5f11cf1dcc5bb48d99782) (q (ReplayFast.packedGroup 6 0x7f2005ca990bee2a6a002c2790f7e020c01b806900ae00141c9838114d602643b9800507260e641c0806b082220541848a11001626ac4d288f518360f741ef8c71104a319c0c2878705d62e842d388cf115207643bd827a801700141c9838114220e640358411102a0c243558a6f0ef623f432c865b0ed2219402c8bc110f2229c49985310d1e1a342d28ba10f220b9463889b9136e26ec45488f7130a0f741ef8247026e002c4488733021501ae40a807100d602245298a431d561322038c9d9138a03b44e8406b84b220543558071136e20943b9806b058501c620888150612269c47b8a6f0ef623f41ef877900df0554088406b8f123aac2648b02800b058c098824b08222054184806b03de04c4125800511be01ba002ca6f0cb620543bd86591102235420887690c8e0c2447a8c1b14460f74638800504f501be09887bb14dd01ae40a806f00d601c43448ea68263092c0b1813084971fc41848caf180a0d3c63d8a6b12123a520b1c77314bd022639987891b3a0222098c411102a0c24355813102c607be4d589a51362238c47788f5183621bc5ff8e4307ba0f7c63888251d2a07bc0c2878704f62354039803906b228420b1c81514161a1c50f88fc826320543448c670d76282a02bc03700d204c41848411049626ac4718a15134a23d44d782bf0732112422b8455102a284404c82c30ef21dec3b4852f00ae1a245758e1d119e030c757812d02c5015e35582bf049626ac4d68985134a23d42248455142202643bd8779061210444718a15073220842a9868d00ae093a2a9c455089214c2297c44908aa0264508867b0c7615bc346857918b9015e22c845710ce255444483090822238c50a856f15d624ec40a86910b4a22a447d855300ae174473b86e3017a217a02bc05711790afe224845708aa20545358a110132092c4d589a511c623d47368e430ef21da470e86890b8d092e22484550132284453586e50d1a3a8c62e413180d200dc0988773089211541cc837d104219ec208830905860afc5068599135626b447189850a621a1c2978ea90cc602d419c824b0f8a164473e884d0d89166633d8a6f0c7639f42bcc84d17f904c601b844908aa01a420883090ee629ac5088099057e04c44d588e3066a02d4754852f0d121a1c5758e8b0a632bf44268e348a5f2bfc44b8ad2826311542248099142229ac22b8411102a0c243558a6f0ef61de43b481311852055446f88f507c62ca43468aeb119e09ec0ec85e1112513264268e04858729e44268e9a857f2bec44b8ace826304443448e1c80d300dc52c8a6713ea28cc0348a370822205418481311356269447188f518362ffc19a8e4307ba0f7c4128c6703de02f40c282c3111201cc42f88d51d0104c62088815061229bc32c865b181222045e0897702621e044e588df11ea306c1ee83df104a319c0c282c3174104c640a83090262238c73b8335017a3a0a098c81511f226e43a54069946e01a2076c84d1c2501a658e8a6713ea28cc208881506121aac03489ab134a238c47a8c1b17fe0cd472183dd07be209463381ef016a02540c282c3111201cc42f8ea911aa2cfc13d86130dc101a653389f5102a3a7c50540378822205418486ab14ca375c01b8827137226dc4dd88e3134e23dc4c28a1514de1dec1ee83df0ef21dcc3b4815514be21944408bc110f201a445388d512620e0450880ed0c8e04c4123827b1cae01b445481370016224439985971495091e47181ef03b20ce42e488a8826301bc0388e9d026d03b66eb83811422055452f887912e2205418486ab026204443998789042a091a034c8e30612104419a809517fe07bc0aa8a1511de2054355888117822354498827b00da01a4038879105ca0afc5a98e831bba184445486dd1d5603b4394810b8b2e1f12076c0ed0ffd00de532810b102a269460d88230f1200dc22a8dd70ee604c212cca17109a2232085c03706fa115c22a8dd7082220541848a6f0ef61de43b98769142229ac04c810b0c9a103444088790f1e23544118a0d026226e44db897111ee085413d83e3048f04cc30888590dba22a2085cdd708aa10443b9809914d628443b487790ef629bc01b845708b2042c32d852f0b32219444088a711aa20543c78823137626144db88f7137225c41be8dd706122834098821504f60f8c09b80bd0672091c125870b0ada1f12085cdd7013229ac508837d102a0c24355811102be055450681310f12208c4dc89b711c625c447b8339042a0f8c0858a9e82633aac1cc80ed1ca9042e0f783990fe2205418486ab0f1e208c4db88f707c609ec46a89350c1503b64268b02806f115c22a84591bae104440a8309142229ac04c80371356269447188f51222306c5ff83351c86208c65581ef0f1e2e84467827b07c6054404a8bc11cce216c325813101d902665298897149900de40a84110ed21de4537877b1bae11545358a1108ae0c2401b8e1d10ca21f4440878f113622fc46a8823137226dc4dd88c711c623dc5ff83350b8e07bc04c864710be031c2d985311152132436e8579044a1f043e1810b04b129ae4e8889713b1284650b8897142100de22b845508b220541848c2902aa239446f8c4f11ea306c1f188230f121e3c3de87b914d609ec46a88d1006e01ca535c1ef03a6094a532c411102a0c243558a3313ea299c52c88271372) (ReplayFast.packedGroup 6 0x39ae00c8e6a9efb11546ee4cdf86fe337a7bdc44f04323b6a7bcc8490fc631f27bbc4dd0a8d3dd63f5832108ee0dca7b9c68318c13dc64048c6c8dff1bfc68c4f6f8816292a7b6c68319113dae06b83c106913da63f487e09ecf113c76d4f6583ca08ea7b1c7e310923812480c1dd041510a648084289ec308a41b94c6f888a31ba7afc3c101ae362a7aec49709360aec1784f5b88ce20fa7acc30706b5270623689c09eaf1e6c2d082c51e99363e1838d8e9eab007c0184f53999220aa7a8ca6910493d3e14f82a509353d3636987069e970c642a94d0383b6082a67cc7ed075a33e2479c387089e1b4c39782190e0e25d44b988f31376340c52e4f4982b6125a7a3c41b060e0cd27a2c64d0c962f027a1c7b70ebd3d0620f8f3f8cb6207279ec86f09353cee1dc8804926f1fac49b4f398912078c2004f378b7e1f8279ac3890182106c18387c11e553cce3c8845b0b413cc6060833a9e5f0ebc6994be58b822f920c6c45303193cb63c38a589e57113c5e94f298a8a18c2793cc1b175a209c3e58bd29e4b0d240508d3489b7136c06d4f23853e1252790c37b04c60dd278fc14907fd3a6e74d84969e3b135427b4f1b829218da78cccc910493c5e49688ed17a53c562d68def1d5d3c4e2dc87e09e230f1c0914f0f824a048c05080fe8e4b1f543924f0d8fda1f82785c0d70bb13c2637b87cf066d3c1e294888d0a553c1618d83f89d771fa475d4f0395962be46868af29e030ddc74f83749dff0c6c1a28efd886210cc0304efb864e0ca44af4ef988f20a2c3d48ef7908a1f543af4ef585160fe416e875e9de71d046124ef1903a1de420a88789ddf1f641fd840102ee0aac0304eed87860f140254eeb922626f2728c77315ad16ce2d98e509dd30c6c4644deb8c3618540c181551bd53b9e4b388e30d221bda772c22f0e3d3b8e2388840910f21244434a4f949e006400b801b12bd3b864128c671d4a0af45d04d2f961a2bdc6978ae09d2f3a5c188885e9dbf1bd43484edd81a203640a649778b7225dc4ea4a45948a006400d801712893b6e183837f06ad3b66175835706b208640738a8492472a4455f8aaf15862acc4c78ab085d72cac4918ae88023004417542bf80220afa735c0111cd501de008807680eb004403a40418022010203cc01100f1010e0088042808b004402249d38022274a69ac0111a69018600880609daf05dc0b583fc9dab204c34388229da715742a34ed1855e0bfa6b8c0111ae13b3e154828e9d9300447644ecd85520d2a0e2c171038934f61c283071a7a1fd2765c6e70fd21c9a764c7830f12274c4824ec7868e0d2c1e1820a9d8b085c74287069d870ebc2308d469d8307c418583369d7f0ebc1b8425184a22ffa75ec6e70f4a299275dc7a1107d3ae60cb80f89d6f1a1c65542e9882e07e419d41f585d207d41294eb58d16209a66bc23d05b6335a684c7931a113ac62298bc29d5f204c34388269d5b1b7436f885e9d5718c42c6875c9d4f1e9c34e88449d4b05f40bf88269d470b3c17f4e9f85b208f274ec2db04793a6e4d389089d330ec40e084b285730b1415c41cd83aa073419942b98572125274bc3130b5624b274ac09317653a2e108835c9d07191c406881c9c83105c7204e81882e0ccc14dc29b092939de05e88829cdb17ec4a94e698ca229ba733c28b0801397645b81fc9caf15cc3824e559212269c6034e5385ba122271fc28b08f2100271ac63b0d91379620d844f060e0dfc4dc89bf1bc3238c477886f06660d5c1228d9c9baf204c3438cce9b3b106c24a4c2786fe11146134d4d8f0e3422677c19101fd32c64138c67111d1f0e40e840318b9117610c87c2831311741ac8189104d32be04a813498bb19fc40988270c2e110c09383fa884f109c480c8651201315e25186c8884b21944808424986b203c6a64c218fea3026449899497ef08641c78c57139d2fb621583f88f0b1e1436d8c3497bb0b4417e41598932056424a4bbf8f0620aa5dac69510812d4e116846906e12a7e0fc8417066529ae22d8d7d10492996145875e94bb113c1ab4a59902a33ba529c809180d29362fb898693db1b5c36c8858802b0f34401401385da094a008c013002200544ae89ed0045292e176899a9487213463e4a37824a04840c881c694471d9c0114a178e7e1c7a50ac7d91423119c506c8491081282e3b980228187030c274c4e909ce2eca4f6c77313d926be44989a492ab1f7c0e3818f12aa18ca4bbc5850c6d25560ca81c6926b1f6440148fd8d02378247dc2190dba0d6c074885e919f0f14464c0d7068d22f627e84ff1745224647987d2911b133c06d4821922e2df23e1c96f0e0d1f065ee88ec8f771f641fd8401055611023a5c3fb05561002372c40b131d1b860c786c68d231f3c1994613832a022a305c47707f1171e4078bb515d9166652e8019002e256a2bcc6d9061622a22b7c6d9061624b22a9c3ad06e514c61de8cb68a5f1ba43758948816f02dc186833485d7373c5fb42e58db62efa161c73b0fe90afe00c801b00810a5e0e0812484f31a24644425987362322127c5ff1651092e52d824789c617520f7cc2114b50766344882283a32ce43438b2882c7169c30b41319686042e3438b328133265c3fa40898cc62d0a041c279000a0952038c06907b901ae5f6833480d3073c14b827a80af1cdc550403783a2))))) (q (q (q (ReplayFast.packedGroup 6 0x9c81d8908a0b71dcc5b342ff84e209bc15682fea0b30c641d48fb4a0af1bac3748040a0ab0ab417e5035a06a2cca829c9430bb130fe61f8c50a0a311f41b9504f8f561eb47dd504d90aa20f27fac4771089255e34b8ff48d6b255c35a504b81a60d1a824c2310fda0dda823c5f716513a5618082b29b3b10dc21a8060848b091431948bb8b722754122c631028214f4030422388360ae424a83331d02091411188bb03f91c06404844f0e021b7474a4c038836202448589ab1372367424b8c07053e3b840ad8c029c6b106c48589ab092e301c0d28e34a08b12546408332a0870ee41db804aa0831d141db8804a07f40fc53c838b14e940fe1d183911599184e36786130d893a5620d837f060e20944dc89b7137e238c47789a710de0d5c1ac8c071d020cd40e6815f0ab23a5281ec1b708fe03d40d14cfd8f2633f4631503b934e305281cc20306893d164d086d3189910360418ab683b320644cb8995134e306c6388f45081a1e3c0ec440d88b21dec40c840d110a3bc27a2c995183631c44cb89a70ef620644138c670d1622145d08f451de1074e22281d2a06f2cbc72d8b32a06b2cb43b48b2ea0670a2400c50318f5a20fa817c3f907fe11ec0a6442f885e10b4030502d8ee62cca815c7db0ebd40a623083729e472a6c1d08afc85430a94791429b85420a6a60ac60d13ee3052813c0cd0bb140968128aa10e6a2d52812c72d0e762a8a776cb5d0e762aaa530ca611dd93bbe5308eee9dff298477f42bf94c20afa00cca610031005e53080168037298400d496994c225a2025ca6100952fc65308bf080c329840304425854a1092811c2a506651c862858720a0432d0c7578b7ca03f29847358017003600640228720a03b2984335866900c1406e3ef85bb0b7a0d241018040a033035c0b7817111921f7c2ec5017872e2e52604c309072e30245ca501581ae0042809c2b1041d40461ca80b68ea7298400d87529f2f17dc59a4efd96ee113c58441d38716074c3fa4e9794c23bf2008ca6111920d240088d83856205dc21e4a2781a60ef4513465394c2006c329496b94c21fb41bb87231f2e1c7a47fc16b1f81123e0d08d82853b0e0410c872f0da607dc37b896312d625b45d688cb185e3d34384835706b63b141298333066e15d40c3829d091e057444288fe92872984336866f00c1101e1768943151a0f1439c8495080605645368a3b13fa1b4c10c840715ee0c6c7748345164207b412988c5118631e44b68bad0dee1c241ab87750eee130443e8a478f963a5a203c6d3185a12540ac8ddd080e23c44b987090e0e15d43c68a471741403e4158cc91e993d4e3c48f53192d40363348636a017113c4155009a0122df44068b44a01320244098b42a00f2dd44048b76a00b1d8c3ae82d7051d400e5308019002e006c0464fff8eba3ffc3b050018faa20e43ae4ced871633b27ffc6ef1ffb0b541474ffb95ea206459f4d978fca365a688c7e31a213fe62c184d70a8d3fde010854105213fd6530853d00c2199c09d86329fe7007c07c4ff18f5a21127e0c1971f813fbe0a083fe9fdb0a143af4fdb95863f6c55e4feb88163a0a45dc8bb116537ce10c821d03f532be466887883a7267c4378995175a265c47b89a7101e102c1878c510ef637741ef83dd0ab205543b488790572074c6f941858c3218540c28cae9fd301242914fe7879a362a7f2c455061e0d7a7f1c0f100e93f86115826e9fbf08e438f4fdd925a26dc4164fdb8ee62b1a7ecc68f104e061c2f94fd78d76388a500cc1b1222209c4118615059215c45004fd595620c3c55745498abe152261dc37f18753f4e5848fd18ee62c0a7e7caef03ee2a52507ca0f15253f361bf83931525248e5598ab10816248a7e5c19d09013f2631c863102d6052a7e3c05b0cf13f1657a8fc38ee62bba7e0c0a902953efe1c48445004d3ef63b98ac29f77298400b82be9f731b4c382872f0e562a9a12dc25b162a191c59b45158a2214542b3457b8af6156c0474fb7887618e4318816b0aca19e27dac22d06e53ece0b984409f630edc20081e304793ebe16a875e9f5b067c7c84de7934232046f34fab88fa3e9a7d4c7a710793e9e3d4883e9f4b0b743d947c18f822f4a7d1cc4d13413e863b38b6e9f3f298400c801b002e25727cec0db1f37149c294856109ed3e663ae8a1c9f2f06745f84f959f122b5a7c9c04904e53e4616d8e6a9e57180c53e4e6b94c239aa765c773165d23f66fc8b5c8be31cbc2f847858e661e12002c24300091ec624688fc8107207c0414003865a000a3d7c3891e551c96530816700c11c8639287208ce71ebc03f87b08ce319c402e86729d2f1f3c74b4005903e00125fbc73517ed22f601e88bc81070cb40414413901e104a2a6c80f0a99000e40f80029c8f00ec7234dbb902a36ea6a1c8151a85388e40a8e229c830e4c72046439032190a725c8171c95370e2c68dc284f3204c13c4dc78dd6371a6dac8151b69351640a8d449a2f1bbc68b4b538f423b2a327c3af16a5182e190860a85330a643274e8f85a63a3a767c1dd1d9d14be373852e9f1f149c2be852a9f1b1dcc5b14f8b94c2006400b801b12093e263b98adc9f0f1dcc5534f858ee62c227c1ca610032005c00d89609bf337e45b7487190e23e0275cc0a91d713e065308017003600644e94f7f819a02ca642ca611909) (ReplayFast.packedGroup 6 0x36a400b4869833201d42e08632893f127c37d90bb13ae44242dc8fff10d2005c891897690d3127c37d90bb13ae44248a4848b090e147428c84f100f201046b8905f222a225c3a985ff10d225128a4c49f0df642ec4eb91090b722eac7cf86fb2176275c884849f0b722eac00d913d802e42b287fc01713e13ffe2dc91230c65127e37d90bb13ae44242dc84e300fe0b7416a82cf1f5e451c5cc86d10faa1f74373853d00ee147428c90270bb243d406880cf13aa018433d8fff0d4e43fc3a2820d056644f4426849ea1ff16e42ec80d1059e0b64221872922920de488a874704d207b485b914b137243fc8868826a1ff2be45be880f21fd452e4b389990dee1fd456b8391150543fe5af912b21fe1bda8a4c0a101a20b3c16a82d908d20ddc89e826707ad3ffe06885b9204e0b3c16a846f0d2a44f4106874513bd275e21d90fd228e275c88c86311b86163478e805f1ffd275e21d89d7003618dc27b87db00be40128a3c2dd1bb63ffa8a2cbe5225e18c28a1c0170b0a3c6e2e08f1a949b254c526897a844707341114cd99b3a0c7c66c4d0d96de2b845b38d0d15553c0e5788f03152945065bf86930036005c82f85f712f544e689c8af698af129462b513fa1d60e9c2ae912d21ea18d2175cad105d62a6a89ec0d1019e10e41598060a2772bdc5be913981062b1a206c40d15d144de57485ff14ed44d6184840507bd44ce08e8367024944c603f8480a25f34942688078a25b0c641a44fcf9f9e2ac2895cae3070a2b22894c3a71345449e0688076a06b2bbc5818b5f15422d1c54190351c45449605480f8a24743d42ec512187820d1a88fc7e706421f8288ed0ad12b9288e511850c85cb08641724b8d971a2b7c1bf8b0a971b2e1c5c6511b8fee1f8288cc5bf0b8201e24ebc01b002e275c27b449f893e1b3a88ac4a5222943d605190f4a22f16fc2e08076a22b128c3675113964218045a85111964217dc59950bda08e2c5a6fcc05d00be10f237dd0bd0df6442400c8df92175443e581841b157944260d0819913a944161768b02a20311a41b390e990a6200a81ace39111537e63778fae9a4f0a1c0f5496388f211ec00c46fb8df642f4010844309c61ca427b843b0ac2345c28789630342006423c84731a4e40d43a2906b1a1228746fc4a8b966217e4545503fa07e1fd281acd171635349e39f8b1b9636440481a49639a2e0c9c22187290c6a18c40a383f50fb61f5c00c8c8505ba118c23c847303d6371c0f691050e8a41ac5b88d090dee349c4b18b6f21d22d9a684caa116aa2d5c56b8d0919923432693c6f712c6306c69387731a122daa693cd2716c544165bf88510d89202e40591048df7008400e91090fb613dc21d805d0df618c2886cc9d102a2bda885c827104a43543c490d69f5f0b747d75109a17a10ec87e801905ba441e3ae90baa20b43945be4f979f2e2c8a881cb5716ba1da45ac51018bee438287fc96317c2306c4ce88270fea2dea87ec1a1033218d287dc47f08fa0062879d0f321f31efc7e250f7864643ac06c820500c143d60b3814aa1e71efc57b50e99836342285ed0e9217a01f400e89770296059c3a64cb3861232ca878c7e103d61fac11f50ef95462bc45828e33157d43b658e85a5165d41363f5846d209943ae6ce83a7068933f65be8b6f19fa2d9a874d0bd00fa008400e84f70876017402f814b0c6a16347ff90ba95832dc437b876d158207dc55250e79bc61fd2872c80910222dba871c3bd119143865b68b5b0eda2de286fcb3321bb17ec5a85039878640e214ecb5d147629b45b38aab15c22b1c183829ca01f086480750db96fa2ccc3408b50a1b31dcc863d0c71651435e5a48681165543565bb8b2f0d022d32869c6eb17e543465bb8b6319fa2daa867c23f03d5349e3b38b6096e3349c5ab86db16a9202e404880b16e143365998b21219717e454650bda17a42fa864cb8316b51c5637582050fc21c540f550c78d022d1a862c7ef0fc1430e1a2834b078203725decbbd168d2c6e58b8b1b0ece2c72795ca870ece2a0a53dcf2b218629ec2fe8b14a18717d42fc8a809e572c9c7958b10a1830e5c1838276a17f345c85d4c878fd2321a85ec5432177287447e50b996de1d9c5ae50b796b642d65b9877316f13b2676487890f0e14bc48250b38ee61432858c31b1b2942be5d28356a15b282c2864fef9d2e3fba855c19d032e1002854c197015203fa853c05d00be10fa852c72d1e9a428e60b87f49e5316fc794506f803241ba850c2f908d212ea84fc5b912ee349431b509d80c236748254fe184063f8284dc2830ec542662fd8ad0a12f1e8442250959ca22b82849c2070699384656e877315c104b60968e10a1231da456d4e4587423912847c47f0d362112846c19b0642100424782ab0521422e579876915e942261918074a10f11f423f801aa10b176c0ba803097271d0c2848b92a10711fc07b837a8e431eac39050818b12211283fc47f01ea0dc283ec50d1446252283dc41b092d41e67c88722a0ef2d7c3b98b7ca0eb0ebc824507388c20fea838c96b1e5d41ae8358b76a0df005c00d894ca0db16340d082dd003141ae5b8876716bd41a62c08522a0cf11ac6428319074e11a47dd8376a0cb1e943d18fbaa0c722dc43e506186320ea4699505f8036005c00c8986a0bb0c641d49048a077215442040278816)) (q (ReplayFast.packedGroup 6 0x39ac1bd4b87970e2e34557517395ee11545704cef824a26a46778120a2e31464362479395ee2d9c5b78ae10f26259273ece7d15dd45be57b8449161945b65798449160d45ae0fb8ac6a2cf1a7434f8dd0a2c7005c0a5515f8cc600d25d7caf716f22aac5708b0d071e11145d74c8d8c623ffc03e8d248b1f1114581448b89161e243c38b6089172d8c3c98b6a838b0efc1a340118022122c0e2449f8d26163a0e2d0bb093e15940e2801107b218ec22184e30a1e13dc2dc8663203a14643a2873f050a457c8ae87dd0dde32342a1862707fe100c74b916308ea11cc89e5163853a245c4048a69221532363b082dd229616346468078a2bf11e423d8d9322d53da616a82cf0565071600881c5091742ec26a84d10b7e1d8c7d78b9907ea18e40d0848a8ed72b5c1c28abc87ab0a143b141c5893e458c33183d522ce213c80e85d300221ca428e87430ed61194230842d05f642ec142915d05661f7413383ff097a42a409081c48ed7198c80e866b0b723da485d915d0dde1f743b58489033a051c8af476b888642ec03d82dd1bb601dc0e386270166038407e8d8b06fa1dac3fa90b68ed7265460d8bad1042442c3e588090ed53da6331866b1ed1459e0089167093e458c80e846508c61d1c85d8d9922d7369c89e5167893e00448b1901d07aa459c2dc874721760a143738ebd0ebe122438787e106520c9c03a51678b720c843a387ed0fc2459637390baa2671f74377915e9ed311d48994e6d96662b1c5708d8f15190f5624f91630cc60044233866b08f6071c23b901d0ba616e42b2850f0a3a146473683d51ed2099c8b24f698e8e459c10683271ed10f5615482b10636081c1a383ff07aa42a408e4e6d88ee11ec23384790df639b48b3874321760a146d382411b263eec7cf811d22d5364e34e87a71b2545ae3ee83d304d23b441ff814922d314343b98a08a2cf1f743a38bdb217539b623d847921760a146d3875f0f4e005c82f8e6d0b311bee18d86faa2c700d424f515d9f5e0a148adc75f0ec6150c3db51558bee10362068b34a2a7187c3ae858d0f6d453e68c8ae89247248c5634c4b865634146258016a22b16fc88a4277871e09da8a3c7e10d4a0c7c03a5115803e151488a5123955a2b240f98a8ea203199c0304d8d9b1a2c82875c3a92259128e25184a50d99381618c90ea99b307ac03b4c1195ce2c8c0418ab4951718142fb8a7c949b0c3c3c2461d95162c7a1bcc3ab2259004624f90bb0022068430f914706f22e64245c58d00350de685d849f0022187c8a381a106f240746d385d30cc6188430e85650a3a2934353848b090e35c42c6914f0ec202cc76782a706ce0db466c826921e529360d0869d22790de62b280351e3a370c00d4011a176127c2b2850f0a3a146489185b90cc619ac2e9901d09e2304452680110e8a0de403e807b033a06648a58e7300ea02cc18f90f286f30de480e85b909160b747d78e730faa458c1e58e05094e3c3a008c66322aa004274fc6a521e514167e28af680230de4331901d0b7218ec221848b05ba3ebc73987dd0dce458c3a383c7002242dc86f8fc5193a389c4ed850522152936526915b0e8a1cfc3f3910105ba452c2438da70a86453c1d98e9f0c723f041bb51018fce364c7399101090e3e7c83390f8a2031f9c7d7914700ee44048a94a4d80fa01ec8ae83230dde39cc52687e0a2b7456c16e84871b4e447400b8d990a861d1c31c83af1f8204844ef4da7850600643778da6a2b7456c2349132a2cb04944ef5163a2c6122a894c319225145760ce819900ea0c940594c11893e42ec89184f1203a174c28c851d0a1e3044238846f2003456c3d38fcb803244f2608d01d0b72457480087e30e8a1cfc60882dd106612047e588030326066408e83cf0c721a943aa89fb00e930463f1901d0cd6198c2dc863b088639cc41e87fd22ca06740cc8075016626a43ee83050ebe09d46088af7161a2b1c8a8c40522a130464918fc5082229bc4078c1107b945960e38481024a458e7d7914700ee03f48a9c7dd0c4e02ca800d01d0cc616e442a900105ba454a8b0c41108162aca800ce73107a1f543ec90011f5e189c2408fcb22bf02cc03a515d88fe11f48ad87a721f644f28adcd931ce644f689e8f9ea2a712047e59152975f2bdc5708b6716f22ebc555515995de314458151579b3a0d1a8aac19d22a7064c08e89dea2a32bdc5708b0d16ce2dd44c78aaa9ba33e7c00d8019002e37428a7c323064a01e2899c1c72266277a891c43b224545265908b330bee2de2891c0350b7e007c88ac63902d606640a54a4d8e1e1eda37dce970695127e5269109093e445489191430df613c488e4753929a2574404804100f219ec2dc8753104e26e44cc87f50bfe0df44a28f0b0246001c0e083971f05448e88a867b149a44242dc849f07b242ec37d844309c601fc16e846308f20b542398faf1d7a448c8a487dd029214f41ff8519204e3a5c2ec80cf0d4e184c4288745053a245c4048827229a1dcc7288b03157a3794550514d95ba2a9c5848de5158544565269109093e42ec37d8f2917ca282e03b850d00f2282c7cf50fd87161fd2526c49f21761bec21d90fd1e36445489191491076163400d8079149a452e39f87b6a2931d743b087db07ea18da891c2dd173201da88ac6310c6a1f6c1fa87629b5326dc2d049d78b82) (q (ReplayFast.packedGroup 6 0x222e5798b6f16962c1c552888b150d045e1b9811706f547160ad849aa29f39ac7dd83709b7736ec8a78af29cb3396457e51c395ea020c56140a981520102744ce8915f147063eb8de8a37f2bc42248b04a37b067c0cb86349d1b3a3459151a9a352208a8a7ccab15e9322e6458a5915ee453c5764eab8a863aaa8ddd03319b139fe73f8b08a3730abc21f5155a2aa30428dbc06101b2414a046c08d0fc1460e2a1875d1b6618c2743d1b50d2e460c319408d9d0e0c8c192808d0106251a8dac5430d2618c266cc75f1f2233643db51b39f220dc28d7c3dd030604da8bbc7df0fae0dec735917700850a7e14f87c49e7b0bb479e899e8c3b2a2c30e51a387c60f7c160827aa33b04ec030518f901e463a8c9c017027e312c030518788362b92623c169188d0bae5748ad115fa111417551778fbe1f5c119837aa20b039c54041b183622c9a87fcd25232e1a7442141fba0c607ea862cb09088a2b726e3d1051541355e7c08dc713a51d4e07488bc80d701ac3fa47158142010217acd57162d02be85d80af0fb616e42e0803509ee146421d805d00be1d743b1900504fe0bd4370c69723350bd62dc8b7e84ff052c819858d0c6902be057915f04fe1a5c31985190dc109fe85d80af0e2a457c0088729232619ec34987530e8e42dc7e5851d0a3209fc3ea87dd0dde01dc86284f50bb2409c8c280d1019e1d543ad806105ea0b7c11691af0fea29d455b85ff14e5431633d84f70876017431b91851f8244948d787f506fa0484545ca8b1aa109fe7e5915f20de09fc21d4e119c222b5a13fcfcb20de14f485b85d904fe1e0c16d82d121fe1fd41be826922ee01841008077014202941b890c4a2ef05b40b986cf0966214213fd06f0a7a46343af827f230d41be3ae82d70ec51d4e85d80af0e2a464c349915f00221ca48ce87430a3a13d48d180171f76006482f900320de1d4c0418455128e257c18c9176a3471b9c3d2918d0ebe09fc8c385d8a32702bc8af86311ffe10ea53ac385073a29d241bcaef12ca2b5a38ad15f0d2a18c4319851908761b1c0c78ffe815f42ec38a8743015e20dc4f891a300fa01ec0cf819b0f6e46cc6b891930fba3dfc4ef5193a2a6464c2ec51b389ea1bbc739915300c2176406a89dea34742ec38a8743015e20dc4f88db30d4e01fc2a1875d0ec21f743778ecf051e35c415591a30ba646128d1d0b721be19ec2ec834b0c7618840598e2713be4324079877323462bd456e89b71b6946be4ca90ff183620848d4d1a90f122b746da8af4a3532bc46da8ad8a1ff265460d8821221a208a4f8c03509ee10ec02e805f0c6e37a46dc801d1b661a9c3b0807f051d20de85d850f015e1a7c28c8d9316fe42dc41b87dd13e240746258fca93e342ec057850f0a32364c5bf90b7106e1f7427a869f0bb246a40528061189600644f84837a17602bc28785191b262dfc34f91af203a20dc30f86ef21fe46c63d48ddaa35f42ec38a850f0a32364c057869f16fe13d42ec91a900c2277c81389f10dde40cc1008019044e07aa8d5cad723562af28d6cadd158646ae1c28334a353033c788cf1123431ea48bcd18d00ed02be85d87150e8602bc7db84f50a3a004439490010c7619ac2e9901d22f246848d3c31d063e44728bcd0b721be32744278e2713be43244ed91a3132e26dc3fa910b06fa0e141cb81211b1645e47e0819105f618e425a854305623eec134822d2133426456a51a5840207aa8c1c07b0f6e4602800c6310a8617647ff91830e4b01ec3db40afa1761c547db85190a1e147400887290e4a18ec33585d3203a42dc05787d50fb21fac62590012342437c85b89df2192276c8d189970fea0df45c681b51b15468e4d387732111468610383490782277a8cfc81d22c7203c7e25147a11227a47e1508995ea29bc5614c4b8f5209fc3af40af9b2621143d480af0dde1d5431c9163028a01d2057c84110aa21143d48d930fc2451c8448c4b00ea02ac05781a3036a277a844c2fb03d208040f282b3095609a275fc3252111312e7dd8f9100323afc6255147a28e4002788cf9f1d3f00648564725a17618cc31887151f6e13d428e80110bb23ffc8c187250146063c0cb87590eaa01d41008e9f0fb207ac131812313bd3a7e0cb818f228e21046ca8f1110a91c5685d80110e8e143c8ce8e9f0ba6407438a8ecda33e425a38ac7470dce43cc38a911d063e27ec387875f05563b3284bc7e9212d3a7e85d87470a1e467427a80111d3e467c8798d990d4e1b9c2ec914701a203643878d711ce601828cfc6e71b323aec34f883116a61fa43af82d31f013a7e85d86330e8e467427a85d91ffe460c05180750e1e1e8474f519d8dce366401a84f70876017c3b18de9206640128cdc6350d8e063c0a542bf857e4496116837306f60ed48925199840e0d128bcce7d1f0a2c3238ac31d0e2a08148ca4c8d991a427c8bc85d8a32f161c692519585560d2a8c9c0cd13bd4646572844f1595463e20883e2a31b1bbc819875ea1371bbc84d5181827605148c08060a3170864852518999922962645cb0f15fa2c048868c8aa30f018414780cf00ed461631891790c6d460e3198fff0e4a028c8c0ce7300e93f562228ae09a5734ac7ea517f86ea0dcc02082331f7545f61de8122a2f711545675179833643d28bbc7ed0fc21c341bd5175999220b215fc017057e) (ReplayFast.packedGroup 6 0x2ab6146840093e30234008831b13e22ab42b285d3203a3a5c6b386fa94472b5c581844f1a1114be511852e98230c6c21590e295831e0c60e4aad811a27c42dc80110bb2036406884f506363a5c03083f905020a1483e49f1806a023421d8f1b111742fc88e47f7828e1a5c31a46e1963217dc59546139a4e0062206c80918390b7e68b807904931d7483787b6815f17d4595408d815e1cfc04640b180fe36c2046c08d03be02bc3a290f3049202c427a80af0e8a0efc6ce89a905be174c80e834d040a447216fc0b10b7217642068e94849302bc3a281df011a43cc0ef808d015e02c4309863b0ba64074370874510a6320c16f82490f272d9c5ae8b7515562c3457086738f1223ca124c2df049219ca370c7d90ff6458415883468ce70b7c8868485136e269c42985eb206a197e3b991ca8493435c86a82491f85184e0ef808d015e1d144298c8305be02c42dc87291e1610342458c8b0f2626e44df897110de3c0c445876d0cbd103605884f50b72176406c806101a202340ef90011ae236cc73942df955a2df2046c0af0e7e023213fc23906e50236057915f03be14643a282df04fe0232195cbd317a223b2046c2df015e1d1428c80b11d52457c0ef80111042023406a80cf02da1b3c36387f70ffa1a4c34b8fcb00ee2e74105408d81623aa48af8e9503be02bc3a282df1042443405884f50a323aa48af85b90022400474391b50cf63f2c0468485239e26e44778ce51f8902363f38ac1011a2e743ee87151e010b7e05884f5015e3aa400880d900c20b7c1df8d9d109a290c25a87d9055a0d1216fc0af01623aa406880d90b72457c78584f50a32077c30987f721763a1c8da86a5038701dc7e540b183be02bc3a280b121e602c4057873f0e8a146401a81df038609fe42686cf0382225c410820b9a56473c5578fc4838702c4057873f0e8a13dc02f805d0876146401a81df0022070c13f8d2b1042082c608910d0da21f6c20686310b4a19ec45489b9090909fe39481c31042422c3c9420b991a1d7480287630b821b8413f41c38fce2b046828375237a3f0431a86370d2617048bf40b1815e1cfc3a2851d09ee017421d803503be00440e1820b0faa1f6c318863713e202c46dc420b80be017421d820b05be0efc682832b23ae0d1232fcad708aa3422195d0bb077e323483787630fae1704767865f1a690b7e21d8c530fce0c642a991bd1a0644fc6d991068417017c02e8df923ae0caa0e1c0af0e7e1d1427b805f00ba10ec28c803503be004416f8df903860cac0f0820a85bf1d141df884d148645c43eb87d9230a18dc4d1801d1b71070e01a843b09ee017c02e8df903860cac10581dd03b600743b186e1233619cc34982df1f95473e6958af716ce2dd45558ac715c245cc10c878912ca0e046664aaf81062b0c55f8a9114e62abc10c8789071a11546668964a2c31f643fd8348a1672a446688aaea1172ab4845808322c22b0c55f8a911566263c5574e958b72461484f8d2500fa43d2672c083157e2a445598d31155d02363f3808c991b41bc7558ce4955b2be45b48b77155a2c3c3728ae2984746f407c4ac18ffa0ee4309465f877e17ac2588f0f237a048a195cd0523a60d2c2e0918483bf02bc39f8011015e2ed43f184e30e52476c3a281df1a2221247b1837d077e0ecc420883f0d3e1a74195863b203a187c32f8a0f96a22ccc4b0c5fd1519197e7e291e50cbe2d645538ac303ee094232fc9e91356259c4718971141e197c5608b5705ca2a8232fc7a92136005c003850d1396120a195c8410d3a1a7c41f85b9191a1764195918503df1d543f041df802202bc8ed896109c61ca43a281df15ee2d746118b6683bf02bc3a2801123b6258421c85b90fc607bc31d901d03be3f1421c880f239e26ac4718aa30cbe2d645538b0913422b0a551cb5515462c144d08abe8cbf478c85d91b121360c0411e820d05663a5432f83250a1a120c4d089469d2b1f8c3f083730eae1ff441f41df8c3e3a54422820d232e1d540ef87e083df1d144b085b909c632342ec91851f8a47948598b59154e2c2456181f703de2682859d1e323ce029419190b2a3cf1f8c3f087550dde20fc38a87fd1e0125865da85b90fc61d144b08af716ba2d445b38b7515562c348f385d321fe2b8469891e9888a0e1c477890b080d479e2dc8c8d0bb21a94068895c92c31d142dc87e31f8a258431d85d321fe09248f2ce6516c509268f18aa716122b74698824918a1478e3b991e195422c0c3728ad6a1ff0c641d6912d0fc207844d149618e8a146428785b90fc632342ec8d930d4a034438a848300ee01d44b089050046314c3728a4e865716e42ec9185014a43fc19591df8f52006274ac61f108a465c3d487591d294776582844515b1476e00880af176a37ee6a885031bf647662fa8e5e98472aac5868ac70da607dc61189a0a3af082c0ee8763217506c60d88b32a2a3454458651d596ea19445a651d386960d141e280dc9a0b1f7c31b8de91a092ed63f1884717693f5e7eb8c50a3a3327440e46bb98a21aec52c4c3f8f122962005cc3f001534366868ae680171fd41d0800a9a63086469851cf903a45845588c0715c9461e8b091871561473607a8fbaa3972bd46288b08a3930df409151c79c72296273fc8151c4639fc4114d0d8bee2ba23c9cd0d19921e4a579c0e711a5)))) (q (q (ReplayFast.packedGroup 6 0x1b7c47d4751842e1d420d5c1ab17853f0e2dc86631e153ede2a580609e9710bc78e4f439e3e401c4048b6715c22c343c4900a9e3f209c4118d050f12339278ec32120e53c0e80e89d49df711d423980189df30ca478f4dbd8b7e1514270875d0b1609226c9d01d0bb9256e80e895a97ab16fc3198631028214e4030467982922f943a583fb0c72407446b81770abe19e2560c8d70d91256e46b8b7e929b0ef484e494786423bea46bc665220118963a5901c881b221446b82f2816316e4005808d8cc6175201ac05f1f8d00c65b38aab16f22c3457090c1158d004615884408017077c39f801103be02c420690970fd221148cb87ab10823fc4018863b006a02342788729216e2dfc8a487431096002a01ac50f006a16e431c81471ba1143e2df801b028e18e2206c1df016200c4206808d0b7e134431c816b1f82007c0a5818f09e214647db851d0e861b3485b885122aa45f430e440d806215940ef80b100221ca420685b90ba6407456d862509a2189c3a5895b0e861f742874625881a16e40ef80b10062407431c8149128e135437386eb20f9103601885650819143e142894c89ef2b442fb8ace83bf00c42b281df09ee16fc05880110a1e18945da8fb68a1f077c018856509ee16fc00f851d0a3210ec058863b0e523edc31c86670c4a143c7e0814b031e1b344259149216e343472c8c51135626643fa91c90c391896018856503be13dc2df80b11f6e199c21d8639003e3c74287814b00fa092485d450f806215940ef840d89ee16fc0588fb70cce018421d8f1d128d0fae6de8e88801734340058e5885031f7c312874a83bf0fac14084f103bd0a0656080b10062159428783eb00221f8c80e85d30b72138c56d851909e21d1414086272176051c0a48ef91b26103484d91691f3d0a061ec82810e960c8419490ad05392b6e37d831b05522b6a560c0310162159400883eb09e2023485d901d15822f52766cfd515ed2f56331901d050a0f543138eef12a640ea1f5c031002213c404690bb203a0fac560c7dd0dde1d2c4c3c14922390fae1ea82850c4e150c140874b07d60ff24adc63905021d2c194912e929b198c80e87630c4e0a043a583fd06522b044c3895b0d02253258dcbd51a610e665538b7516b22bd45618a8903ee0e641284953885e0ff2058c0b10d3e1a74018861f0aca254c78e84f71636006a4a9c0b10062407434f869d0022188430f895303be006c8d890ba92a71d2c3ee894787aa42ea058c9470062159476680b112a63c7439f91532175254e7668031203a13c44a94efda05a2cba4a9c0310c4200444a94ecd8062187c8af84d51d2a2c6e83790ba92a70234140874b065235c24a3c9531636251c26a80310c3e41bc74a8b7f12a713c44a3c031002202344a3856509ee188480e866305021d2c194895285030c9c140840092a701dc8b38d70928f00c4008808d0c3e251c76687dd06521d8c837895300ea0a1480e91409d9b18842008285203a00d2764c7e71e953a5634986970035373618d87e09abb2b543288ace9a0f2c7459785f9151133f618d842b077e0fe416584b499b31fa4818458f8b1e2bba655c7ed1b992e2e0738f5895b73a5c1fc4a15904e25546558d04806300c426884d5111642ea505cb0318b62b5a4f8cb8b07160e3c54b4955960e316c56d49458bee2c8a445c5bf1bd23aac3ddd06f0035180e5a68b2f090717d458e4235901633f20e1d11f219d00c685d81c311160234008803109062f943188633048a0fb40a382b1046a1f8c42088450eaa446a11ac543011a447437782352375120e008808d128e00c466c8011011a251c6d88011011a251c0e1888b13e215742c2862d120a10ec217873f0bb20fac0b987bb0fc100c60e1888b011a27c4008870f09062f94319824500ee01d4017807902820a141fc8cad0fb20c848a58bb5142a21044ad89550ffa3c3c01889450bb2180c4bd4483802202343878d071b6110363b183f70fc1070e85d8483111602344f880110e52070c4a38d5d081a241478d8de91415103674a855d128e103466cccd922393576008808d2176070c4a38d5d1b633c6c88e4d5da176004404681c3128e341e31683fb12bb0ca488e49479a2e18b455649058fba18b4683470f864e3572206ce950c5a2ab4755867b07d61004142828b00c205cc2068db1228510364a98947120a008c4a6895d0e1e1e2420643eb86520fac03b8f4295830ca419083eb12a625344ae8de30ebe20245604e958c6e0fbc3b14aad864e2ab26d8c19f0165336634f8329029238fc8a141c3a176120c445808d00222f943188633048a150c0a3828519b20fe419381c299b30a140a38be507da0ac46d88cd91b671bbc88e4db1828e3be47e54bd98916208a4afcbd900c11c3e020804306fa0e141b8895e8907023400890bb1b323af42418327051a00640a3840089071d0c85d8db3011a1b9c44589f100221ca46dc867b09061f643f6870f1b621d7c2ae843b0c5a0a1403085d902e60fea241c67b09063a1e19487e08907254c4a38023129a120c4ae8ec910120e6c60e4db997ca44726d9c0110a1e3b326d8cf1b0eba254c4a6895d0f06378c2064d678b12163439342358dd6184c11a80189a6b0a040f54d27a2d62aaa445c5b908761704445808c9a13345c88e4d059dfa2b72672cb05089e2b62645d1d51639) (q (ReplayFast.packedGroup 6 0x2b2c85d4ae58e521fd481f909d170d2b2e4cb89a70e523f04565819913aa18ec32f4acb9f5e43d2528d0bb13e71e9c6cd425f84be2dfa3b5c6c123c918d6843847f1d3d097e2eb8267108220f416e878308861ca414790f508e2066423f89d50c76002c4ed8fc1132e267457289a712e6097c8a18d231e9a1b4c407870514a22ba456584ff09fa2faa147c7a72175099e13389f32221099e8f290bb0bae47ac42589f3051e1d1c39486350f5220cc41782670fea0df473a861d156a1dac72c90fd09ed357e52790fd1f051dae8a780f506323c82133c729133a25cc36090bd0f521e0c39486d31e9a077c382821109f21a1474f8ebf06e63c84841826700821bbc0f587590506235c8de46358bae47ac42589f30e8e1ca431a87d50fae1f643f586c10fea40fc1be8b870ed6483c1a2820711ae357c030520f8ebe0aac21e46c19f82265c8b186c09f8327ac52f8b5915de2c0c0e98ad68d831b4c90746358bae47ac42589f3051e1d1c394884524221fd473a861d06fa2ad4024876b2426485436086c31e5218d406d843b1f81485690981231e1e11f47dd5213832606740915211908a265c4d39163242227ac52f8b5915de2c0c8ac81d30c762b5c794908f08fa3a7a908c9a70da6348c31d8f2924223a7c23e920ea4231b4c23f920f9f8a1dcc8e04ae5932e26544d38bad15ca481e8ac8d23903a3f143b9840b16112b963e5880f15ca348c56551eb93e62dfa8abc3bb22ad4706876920715b927ce4f990baa13709941a249db8fea40b44ed8385213127ce4f986631862426c0c791eaa137077c24f49f393e6437a7ffc46f08e23e7a4f9c5d70e8e0a3c42a920f13e53fa617d84b293e716e484d8fe90f5243d480e866905f6023c4f983c7009206d409284b30ba60aac2918bb701b53fa642287d51ffe3fa479489d5238214f48c04fff908a1f547ff8fe98eba151406d81df0cd2023c7f489f2a41f21548fcc46f08e243d600d8e9f802e3a7a147c28f21753f067f4861c8a2f2bdc5908b3315c216941878892893f16e433191f918610a3e90785430bae1e9c03f807d0eba1d843ed86ef051e2eac31c805b006a1af47e090f5093e1b0428b811d0c39483e2a1807d0b7218e487a920d8b72002c2ed520b88f601d433cc5c10cf148262af86389f8f203c7e35207861e24b2902c0eb1179480e00c801b0a19189631d909a8c4318843124ff58fd63fd2900c47d107d47fe23f8f9ea3fb0f1c25d51fba25e01da7d5c7eb1f5547e687a85dc98e704dc63982f091171bb42a2888a9a1f1f6c0a48d0f1df1364e02d8d92a3ef1f641a351f588e21a7c42146858b7e1a120d8cb3303622bf46288ae8a3e71a7c43451f19602314457651ef81aa1d328f6c57b011e16043ae4e29902a381c71451e38ece2d8a8b3c14900f1381e40a8e0684d30ac41578268956b2ad480b8e58956b2ad42fb8ab68f2f2054224840506121e5a3b5c3c101a606f46c54683811e148a2ebc821216e175c5c185d7216e1dac3414d77969217ec595476b8ee6437a341cd771699175e34190b70e8e1ca48b38b5916aa2d743c488091652175c60e837d0bee17fc58b8769150616e43318b571f86070402491b50ed6049409180d501ea3eec17c8469045a12cc13490130562441c21f45d7a2ce42dc3418b290cf6478c8f690ad0b72198c3198d9503be175a8f6c1c10cf62ca42fb8b170cc647aa8f1d167216e2ca48f185ff1505478e7e190aca2cf459c8f151eb8d8e146404651e3a292459c3b98e75216d416e14681ea8d0742dc8f191cf21921a0c758d05b16c51a0e3418b510bf63bf2341c7290ee6202453389f514662c245a691eb15860e5c3fa8997133a26544cc8683134e1df44b98c1b180632243bf8d811eae3ac28f5c7730c0e077c5c78a88a3cf1bbc0f551e3a2ce473a8e4d1c92179476e5b191d7a0b62d5261fcb75161a30fc57b51d582da05bc1a351cfa16e42f485b91c9a39235528e5c6650b3e1b128e4c5f71df9466e10890a49a6b0c9c69a5197864e0ffa8bec3091fb9329e16a83fa8c6b18c465386348b33006c2cc45cb98f231ec2e5892ca2d710141cb8494a2d3056c7ae4f6186463d828b3c1df01194586190846122b710bc2d051559e9a0b1441251538862081c18d8344a297080414182b2a2872bc46288b04a28314f468b4fef9fde14f43b14fef86363fbc03046238fb6188c1ea513f840e0aca68ac6ed1a2944be3778dc4a20f345c387853d085d19e61948678a2031e6427f87049177407445d4e8586363a5c2d04683932e26744ca89a70efa25cc60d877f1eae1a0a329c0170ca5264e6448e1d104d16861fd83f90282435a15dce850b420aec16282528d0b1bb44c9468390121a0c3428ba11782195c20f881c842f085c3cd8f4c837f01840df8ac0a1af0a1403050cf8cca159a7a4c99f10de265c4d3841f1e922072860c03d00761c22856c5f7162d3cfe2118f3e92030aa4480509d83be2e3a0b2c18f02ca022a84dc00b0ba9422e48d84ea98c72d8c6318b6aa0cf419c1ba507d87420e8c53850738b72175281dc07d0d2e34a281ac65b0cb221e2818c0f3008140b65bf8b8f13bd223e52b8a1f111d400636e8704971f16e45c74fd599ae3f54119915a9b2716e406c8d92811b16e4046479791f226e41ee879710493f560f18cd69f8f104418483dc91f7) (ReplayFast.packedGroup 6 0x59c06e4acb879a2012558c7e71e752a8e010820e931b43bc6408aa28dc32a9c57a8b6316b22b0c5848c390bad18d60418b5e815f2c640578b4888bb2cb42fa8b4a86570bb482240df81be476a12fc98d1db506e66958ab1155e2b2206fc0df04be16e40dc87290e8a02c4879832b15ee2dd45ae8aab158e349c369830908ba2b84147838115ca2f445b7896f05c911761848b5116ba2dd43f18729156a2c344d0839305da101482288e518f642ec2218c4f12123a9c420884504a626443fe87a904222a3483f8f9e865706e406f874504be02c487987e306562d6455e8b4708ba1fec4248acb12d23d8c700883d1f4a012c005906888bb2bbc20883090e8a2a842dc834f156a117458189ab13620e4c17688e310de0cd424d8991016a069454189c70bb6189628e8124865706e406f874504be02c487987730da616e43948af5165e2a9c56181f7061218944248ab51ec634447008add15120df4221832a8c4b07dc2dc8b0907261894128445d8b7218948ac428fa2a22bda12fc1b904be34ac68e80df0e8a0a3c57b8b7516ba2aac5708ac7070208647d08ae5161a30e4697428f81be1d146958fc5101e0a3c5ac8b1715422b5c59485a50f0a2d5c56587fa851f037c3a287290ee61b4c3f18af51b26203c22e88491949097e68e80df0fc606e455a8d2d108e20f431a828f04bd18d650e86e10c6936ce3b98d938da62bd48768aa715862c2440783091f45357e00b850c9a5b37fc6fa87450ee62bd45538c8b15862c240fb839304a1347606f87451a39348e57b89fd147629b45ba8b5d16422aac5be8b331a4e1c9418486d30b4a443470387d312de26dc61782172202103c3ba8e1d10f220b434788848417082c48f4d1d837233be673913b1f8a2fac48f4ce7a3862dda5f5c77301062af2506c2d904811c965ba878916f91bc65ac878916bd154e03e872483c31bb46d941b981be1d140f081b901be154c85d872900161f8c2dc86a5011a2e3c2ea85db009619a40688683148244543428305108a13e43c18a0d0de226a457b8b5d15562a345868ae10da60e342228d1c93531dcc3fdd1e115dd1bc657a8aa716b22b7458490c50da634b2341c04500f21a0a2a9c1b92176002c06f85b9011a2e3c2ea85db009619a480e80d10aa61f543ec87fb0de20d1415591ed1b7a1d8c291854301b51bc61028dbd2239154e2dc85db01a21a9488e86ed1b79078618c80df075a1f9c0dc85b913521f845f58cc50016364c67386f103ce07846008553225a11fc06b80f899cf0c643f387e10296137c84386c118a52fae2dc874512ad26a618c83ad0fce16e4005808d20822e3c2ea85db190626a4334885321ee3c0407c83190fce01ec235823d0aa506fe38a89a28373037c3948dfb037e2bdc5ae86d303721f8c423883d0f061d145558a4319062c345708b1b963633420dcc0df0e8a42ec5be80df03722fac3c941bfa17637ec06f81bf16b22bbc67787e3176a211c565883d16061ea43d3840b19ce2b5c4c78aa107862fe2677c0df0e8a2d6457780df154206e4581840b131e2b5c5f5cbeb0fb6255a673c47f1f223eec60041bf81be1d146fd80df0e5206fc3f18847190620f43c18fc50da6203c3b9845c837f037c6fd81b91f8a32743698ce7157d06e642683bf1486472c3ea87d9037e36741a2820505520ab45db875f0ec612d425e911d05ba150c0dc801699cf1f9c4ab8a430fb62fae18c87e71faa30042a98b87833a3ebc2434ae58fc62124700883d0f4e3ffa22ecaa715ba470422e4acb8fc62124700883d08de11c43d38ac1802e480a55fc773154e2b748e08b0911da34c255ac849126d29463b68b6a93b7035c1e28cee92af1f9c41c48ff83b6010a41cc3ad0d4a0c6487f87e11e021bb438a476ba2f62b9a370c7a713e61f5441e46c18c6223fc31c40df81be42da32fcb630baf2c2456e8d31154d144e03e913089731fac23e8844829701f400f853f029618e224fc2b102d20182168cabd0da62afa133c84b126d098e4258ee28403235c4ab863083bf1d640f541bd8fd6413442240df84ce077c13191110bae099c0ef82630e8e1ca424f8783051e12e43fa86e10c3a0df48e580490c6a197c42087d50fb206f403d81b70f662b0436486cd024a048c02d863b0a32144c05086850082037c1008283218607ac20184350422467c7e08ce71e9906f63fa837d1cea3e4478781c1037a2ad46af806105ae0b44134913e8cbf0b7490992150382120225cc2630e52265c4ca89a70c6a1dac36090bb0f52197c0dc8ac10d920bec31d84b90806467a360c2dd08e2197e8018f8b0036006482f8017149e203c4bd850d061e169432f46358fd6210416e8634893f175c13381df04c61d1c3948843107a1f643f5849f23ca1b043fa8e750c3a0df48e58049242a484c0de81c1190a018455a820704d20d12360c6c123ea11bc87a465f8da6224a24fc5d704ce20f43ea8d9b2175098e3318c3122e21b240c7849e84bf1fac42082dd23fd077e86f8b7f2176175c12f87eb0e52098c0ef89da84c7175c12f87d50fd6294456587a921ea20e43ec87d704ce1d1c4cb89a70cbe2b9431d8f2913aa18c40a2813b031e14f43ac807500c20bec8d2826309752b968cf8403228e0eec84d84b48cbf1ca43128fc1132e269c32f4acb8bae097c3ea87eb14a2099c42191f915ca))) (q (ReplayFast.packedGroup 6 0x209c32c865b136e23dc2098fc71102235414c41b18da6183433d86ab0d2a01bc5af8e7f137226dc47189a711ee1b7c36e86d30f9e1f1c1968b5d1cfa2c0c52f8a2913d62d644f484111e7e104c32c9026807700ec52e4195a07a02bc34a867b032a2d9c58c8b2b0b4a2bc42088b69102a0c2444989a51c0e26dc53189ef145a2d8c71491d11e7e1dec41385590f1e38720cac505061240f405786950cf606546a881b116662df42d28815125a26dc392882d112e45ca0d8c6950cf606546a8884d0362127c14d8d6d0c690a6e3a2829a893f21341058d750537203c2088309065a020c7468c4d224506c64078309194a224c49689a5136e29bc79f877f0cb21dcc51989f514ce264c5bb419586121aac306806f032a295c59a89e1143e2bf459988151fae112420286590cb6388c4dc89b711c622a447b85ab0b52172420983dd067221f40e7885e832b1694572849f122d01be1848afb14aa27745918b21080a20547eb84491c4615644db88f700dd02be81e8651015e37dc0d8832d0f7e065453d41b18d3a1a7c0d887e310921b4c560846f107e1ea45b841b190ba37dc3f186df0dba1b6c36987cf0f8e0cb43068a7b1c06278450f8b2715fa06c420289ab134a26c469688e311de23d44378ad119be30ec613844506fe0a6c0d6900d2055380e3698e029f4f11bc7d3497b8bea417a2bfc017003625ea0cac0490e8a15fc353819f032a35a224fc49f1cfd194682086511bf934b61dc8d2d100941063288b2092f700644bd4e1b86fe337c19a81f11c352b965868b3315ca2df2328cdf71a92194487685a51cb5194632886aea07b059c5ad8167216940e63698b5aa01b22dc806885ea0572294468809b2345409e43c887d10b222dc806c0bd066a0ce41c981fc8877115421d4407870e101a0e1c327038528563bd8a149fe3207c885402787b2009a4f9c14513e53c564098f1481830c1c0604a2783423fc221bc437144d0b9639982e49f471bb47d14e77861a39da650c7ed19413bc63d087e3108e20f43738699107e06847d78f809dc30d6407580e9215d28064098a008387434c0e14a15901e3bc2380c81f142900ee01d8700810f021c770425f86fe097a341c02f0d0527ce4f99192881b021c2064fff80f644927e5c01b1f953fde146902a9fe301ec8464a2780b6289a7abc72d1ead0016196800499fb118c67e42178e5e085a56dc05f15b521a60d088689f471f6c8994613864e184a61dc307187539de2d58e768f630f643d8466b8cd647ba7d0c7a923f5098e34d826284ff1fb413f4f938612463a7bfd1151e5132ce4078cb29e6b0c7481c4ee38fd6423a769c69b20793afe2de902699431bac6504e43875e42824e0c7eb138138d62de8f7e9c6316e48064db38fd23fc21f5c3d907d52e361968b8c9b271f9c8204d2380fe3fda4d7c4d11da5086e5e088791742086c42c46518612194440789af14dd34761e38f92810b0214043849a84371e3410d870699031e3415c870698b31e2c5d04c578da62d7a622c095234530fe8e089b6984b2d3459785fd1511302e2fe8a7297a338b44758d8e957f332c46949cb909a201a3e0c5b118b10d7e381835e818303041c187c0938f0f34403496988922f423fdc0cb068d1aee8378ecf0ec5145e47587f883e72c345be8b750e4a46244c4416782ce2d9c6fd80df0d7607cc5be910d109a2d743698af716ea201c395837d07660efc1e48517158e348c55588df1c851aee0b38b21166616945b38b5d0da62bdc06f86bb16fa443461f89b9136e22a4703830f158e2b8464087e710091aee6fd80df03731f8c42387fe82cf37ec06f816703722bbc5ac884d03e6201c5af83bf07922faa0dccfc503723e32105c84d1c6106e66fd8167109a037c60586d3101e37ec0b3884d01be201c1be83bf07920f2c69581f3194a06e43e9820b185e272c55341f3909a201c1e583c900961f8c5da896904c611bc62b84a30a4e167400d915e82cf35240b38b290b4a2d545778b0308162d644078a5f13d637ec06f860d03e6211c5af86f11cfa209435d89b9136e1de43bd865b11ee219444088a711aa10ec56b87e7184910ee477830f1a8a22a41ee809b0532087c7f241f395de2c0c2058b59101e2d546fd80df100e0df43fd834f08760edc55f89c7157a2a845da830903e6110c4718e348ff70df45818aef101e2b5c3fd830f0b1e0f341e18a83157a2f4c4778e3482cf059c7e2443b8fce0eb440041679f1a059c06f8ab102ce37ec06f8c451a3a01246c983cd087620126c9c6bd1b2614aa21dc7d70c6218cc21d90a9009235a4361852a988b059c06f8807079a0f143b986e082cf059c7c64bd188160c245e847f9861e0e2462241679bf6037c0b387e70ff2211c612c805157f0edc1d68cee8ff3037c4038c83076e36ca0b3cecb0da637ec4078d4901be059c77188470ff23afc6128abe9dc71b4c4078d4901be3b8c1e18abe9dc73afc3f187fe82cf37ec6a480df100e211c75f880501be1f5c3ec81670c6618e435e843b0a42135c2c180da9d7f1dcc5bb8b0915122b7479a8ac29d3f037c3ff4df5965217e45414d938a52133c8af406f882601bc1ef4d1d8da6203c55f4ca58ee643b2640c3ad07861e4a61cc8a918052f461ca80c1169718246014ae58b4a388c24fce07136d059e06e8347069237e424f40dd8146) (q (ReplayFast.packedGroup 6 0x340c792834901e6044c363869322fe13bc29c90ce849300446fd8c691b261f543eb8249217609167d7915d0912235c34b82448493004485d8dfb18d21f543eb8e850cca14f48da8248802342ec6fd801105be0fb428684431c2235445488917206e16941408b711f5e1b448448f850ee6299c51989f5087710ec5614b718cf6245c244807d028e06743db8fdd0c76235c14288090ebe1b443ee8fa321120ffc05a8f850ee6100c7da8ac287db0b7c0088443219a03041f6910f1f0a106c7de425f88360bb410c825e95232d9c5be8b75161a2b845638e1f15561c94548830711e21ccc10c89730e0e1f1c66640c196462cd45878ae315922a3c20d80c08d87329c77c832700ed143602483cd2426122403f86c285bf00446fd847508e63f2c34990bb08ea11cc7e583210fce0c5c81381658a861f6c2e082de802305940088e111aa2208481b85a50a1a2dc483f90e5161a2b1c1a989c7860e37ba286c165002220841f684030a1a0a2c3878ef91e6d0fb681b8e111aa23424820902b018233c2008c50d00f601fc0b28dfb1aa21b0c5728917206e1694140867b002242ea140ce1115ca3d0c4dc914d11de1dcc5818b5513d628a452f803b15790046145867900221c3c1fc81c399d64472008c6790516004433288d71dde0a045db81c2802319e479483ed00ee00443778dc9225d1b0e3a28049138e0f3478386c31e1d143628690ba9a132c3422790868a1b37ec4f78fcb0d26150c33c8d090a8637ec34986ed207905966fd8165217601ec03f83210fce0a2c18b84010292403c0e1ce1500ed05966c983210fce3f545ea8fcb0d26167433c80f90a1a0dec0a08165047a35ac0ed81e308821b1c0f3828103853f566c983210fce0ee41b9823d03ce3f5485d4ca98b3a1b1a5eac69717a927be34b8fb084130ca46544011841227bc0084ce38636338c1fc8141029224048e9508d8faa2992844cb29160627ac5148a5f157a169421d4f5190123d42843cb3316422b1c841c0c1151941fe2fc9040a0d30f2c0e08f0ea09b237c66f504198ca2a22777c7d51dde189c3b1503d9e5240ee1ea88d6a05734142278fd0a04f0c8418b8e15223a052433c86390a8635d2807c7df22fe45dc1dc8eb8a01b3a9424b5001a2ba42ea1a9c48b06a53f7661181470c663fdc4344fb5860e0dfc0c04fb19846051c33c8aad00e9308e03d807d0a1d2f560a3807b064211d428684010e9619e41fd80f511ae2f546118075062a078c81d8ec900ba11027d0c9e921113e265b38b7d15562b845ae872522e6403a7bdc9eb1452297c5e14f6180923474138803303b6404c1fc4f37976e4472762c22d04e13a366658484994f329c1ff4e1f96ce2b1c5868aab1ef62b8270ac3271c29380e29485270ac2023a32fc65f15e937de14883fc8a9318e42a4863289ab149c26a8f9a9be30c842398fb496c32d844798aa495230dfc1c38a90986f0dfc61b4da39d2e14f43b04d7588e611d47e54d5f901229a47a14d2d85623bd268fc04100860dda666cccd104906060c0881c9a1f24041fc4ca58a86446431b4c5788ee3d82626c31310bd288e5aa8b5916be2a843998a22987f450474b4acb82921f6c6878acb0c7128f64118809147930e606580f1016528f65868a3d15c11d4e314801912c61d4a17fc3c30e8a0bfa572c79316f92b2e29e8e9694c71a7c90548eb91d60d724a3ce6b00363eec52789471a3d29767fa8adc94ab1d2c1484a3d96fa436c8054a2d89fa40024f7c141080100ee183837f007610ea4c9c69f08f6210248ac307115121763c487770eea0bb41c9872b0da6259c46389710dee3b144c49101042a130427589151236221442c805908a60c3420c9044905b11ec3a946db8db61d4c56086298c520ca40a48e3e8ea7051c556865a8db711e44b1847b0036357a32dc07b0d3e143c905465188f211ec7c146358e8a2b2a287c5450a1d18a63d4828b1f421bb42d5c5450ec916a61838f88891f0ca4247874b1f6602ca286c7e706420dd47d8837a893f208c3c1912e88772024183844f06fe30e218bc6ed1e6d0c562a2828d00e906fe0b386970d26225c34a867b1f96476c15a83bf104240dc7088d510b4a21346d188070e5206fa0f9c6d31fb906fe1668db50da61b7c4dc8a5f13d62a8437888ef128225c410c81bf0e1603ac3a94195832a14120dfc7cd0be61c0c7f24195a3b63f6c81b81670d2a06c46a886930d2e19ec30685a5032a1b443e786d30dba1b7c5b88b0316ba2d7c52f89eb1452102c7eb84491c4618ec32c865b137226dc44588f708260f7443e887904ea217c45088cd0ec6024421d86290a1a2b5c4ab831d040646ea0d8c80f1c3d06566a885a502ce1a5434986970cf61aac0ca87e7093e39fc4dc89bb1152261418b8315036227f451d8b0d16ba2dd439281f30e5613fc27e8c6910b62aac49882ed0f8a1dd42cb41b19fa60c641d687e71f963f5c50e863b0362222c16c82dd1802463463481be893f059c34a8820832b065483b9095059b20541878df0853709cc13782cd048106c682c831906ea2e740df9117147906565bb8815187e3c7a057c32501f101be81e80af032a01bc57886d315dd01be34a806f053606c45b4429b98ae06c64268da3010501be3e787c70d2a1a4c34b86ab0cf6183403781b113de298c7c58b69160a2d9c15a91bf1fae) (ReplayFast.packedGroup 6 0x196c4a347f78b723c0c80e8e0e8ca700643f1865310761fdc7e9483b8f6a2b1c31a828e8fef1ed431a86e11f8a394422287f6900303342ed47b5878a2e3c00588048e47247458046538032001c42386530db72c247e88b0c8ca7283c28bc6511f8a1dcc5a38a831652145c56b465195122b745a68b2f15ea145e28b8fbe86c31a741b040078fc62f5c00341ef95ee2c345a88ae1151a2b1c5e88b32800f42ec3f18007069e3eac0f7899308ee3a9c4a341ef8b721f8c85d80071f5607bc4208ea706c31a7c7e541ef8fc63eac23f8651107a037c3d38801002e0d840f78fc88ca311fc34e8f9f002e006c87d80230ee62b02003d0bb0fc616e439189930c5238540038ea71f3e005c00d80230ee61b6a003c65121761c8c3f180190ca620f43d380068ca71a7400346518fc642ec2dc87231c2a18a44c98019063629042f586511d4e3f2a328c6291326194c41e86950ca1194e3d381948ca3110c34e8651128e291482f8f8b002e16643298a21035e039c01182ed043223ac24c4723a17600643f187ff01be1a7c391869d107e477c3da472380321c8c491828f08863f1437087f793522632391c01921761f8c2dc86a50e461ed6420883f1d4e1a7c3d48f9f1f063e2c00b86530036400c52786e500451c8e2dc90bb0fc61a9400c87ff01be1a7c41d848105aa1c8c2ea85d91732449a391c61f0ec107861e191528033212439181e10f661fdc00d80171cd600643da804516a51fde34e8c868f6b21240f087b30e4637423d9c46f19b1078642487e303c21a745088e9e83c307843d9872310921f8c00b8fa71989078685d81e10f671f8c42487230f6642ec7d380190d3a3ea23d9c5b90fc621243d987e1014a48343ff47b38e461f8c2dc87b30d3a01e429f8a111f911ece3f187231ec621243da87b31f4e3f2a3dac72310921f8c55a846d076620fc51c91b28f671ecc1e48d108f671f8c2dc87e1060a1c8c7b188490f6601dc7b184f11ef242123d9c653003629147c587b3149e008c4a482e5107e08641c6897508863822391c8490d3e11c470046798f4a3b92315c231076e25ac69945a98b7e15147e442878f4a1d920a5c6390c6205ac0a540fb80221f94060828700fa1a7c23d81471422425c5da86790b520c9c1fd84010e46078c2198ec90ac603ea2d4c14708f61a7c03d807d14c60fb42df831b0c661c8c01a8df68ac70f1467d45398f5a01dc2848a2e8a1b11e46d9448f8ac6023a060c01122ca03021a9c8ef186d07264048a691045030606082870d2e00440e48c1314f50a1e00890bb1d7a36647e54209961a113c57041c98a72030400887e504121f7c3158353039201ec0d08401155a078c3da8a1683931f9400c828708021cfc0e44353841217042df85390182445c2868d708413004418a801106a614e4060820921763af47e58147091e01d42a2875d00161c44342450d8d2e3f2a104c20900221f94286448f833e06842474589903a1dcc88743ed94aa1002104c0110a7203043f28697037e07241f690bb0f4a0a2c3b282090a8a01121f6c6971d2a005c1f6457b85a60b5c38f4539818200443f2807f1ace16242c6871d0e8214e43f0911f1ec914e603f807d0fbe446431582371e71030600891650181122e55e8b2915ae363c5414281966a2b245718d8f151d030600880c11b3e42ea12fc84d1c19030685d80110e7e004412f8281051a0c9c3f2848b039211d4232814707fe100c7fb8783187e00443f281c903260674221880506fa030429c857b159216a455e457b8af6239c2d4c809104a1dcc8a6457b96062d7c56b8aa1101215ea29ccb7515c22aac5638b5d161a349c183832a818308ac6b481eb219a07b40608809104a26e44718cf1066616a416f42819f620a02245c53904bf004439f80110fca097c00887e50916308c743807484bf072412f4525829214945f247239b5a34a4333c05d1b5515ee6f288248a730c9c86980108a5f161c2c18ca08a4b4824487450d90a61ffa245c5bf0b820fb20e4c1bf190a2fc438f40fb81f607240d143ed80860114391435386362fca18ac32721a50b7e55e830715ad097e33c8fb11d7a006c00c804504bd0a0689787a50031097e83c8d5684932f943189145008a00bc2bd8524848b1bac374852e837f1c8c7c8871c82cf161c2c1871c802300446fd869502ce2ed423d87e3108e20f45f88a110ffe200c0ca859d0d8a1b34333800b0116046c291419588f611e44b1801b227905961e28bf8800f11ec23c8443000e258c32889470036005c7c58f9f0ca6097c011406f876e37c2008cdfb0fe2004403781951fb606fc28240119bf60044426816508ca118c7e586930b3a1b1425188d710061f54800416582ca42ea0e1d041151905960088dfb13de05943498fcb051608248838f3682cb37ec008884d0cf2472c217915b0e1e070a008c0110492059416f8245050241ac7088a2309163e145b091e30ee623cc55342459bf60c6c12286ef0dda44740a48acb0d261a5c7e58e5305aa368c65342459f5e45741228fef0912235c2e083150fed0b7e0b28249002237ec6718e9715ca2874332853d1e364504445911c8503202c5b38b7d16ea2c345558ae116de0d4c66482e482cb09240088dfb17aa0a046ba90bb0fce0c6c4ab831702c90a063f38dfb075a0c6c1b9837519c63a5c21886650b3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c2cc869f0d3a001c4bd857e8493001c0a287a9023200443f186e70e7e15ec3af42018fd648020f2c40504b105160038603028a11740a28dd50bea2ef20a2c00705e904fe2d887d1071607947704119800e2dfa03cd0250fe90116024811c80870a44305401b845e005e024826c800f005c34a8c31000e028c7544007a17616e400b86950cc618c429e8c311e522eac0038f1100ea063c35286c9105e4602003d0bb002e1a5461885b90cc62eac794824900363f2c03a9109031e425c363851b002e1a542dc90bb0cc62eac4168c31031e1b2442584390d8e164400390b7170a065c10085d907a602d46ca8d2b1712048c3fa83d1132e267463d89851ce61e0c8a582e10f8a14348d6401b811a005e85d80070b72098409f8045063e149400d8017028a30e44ef4017802e275c3d380792039006e00d84f5008a42ec09f800700850116003801b027e011413084f509e242ec2dc8301023201d432886ef063a0a0c10290f11ed6277a08cc01b027e0c0485d81191f950c0685d84f10232092603d91a0827f098400d84f52176001c2dc869d0d3e0d8400e831f01a2005c3d4836304923afc6e080b30c5a04fc6ed806084c3098428790bb000e16e43148315037a16a43d387550602005a18ac629000e006c130804509c642ec2878525216e037c5c285b9062a1e0c3d38017028a18cc31d80a106e201244ef4371a1ce265c4ce8c79134e25cc1b891da862b18a400382610a1e277c85d8525000e16e475f80cd062a1f54422883d10aa11c425284a7002e047c2a186c0862b42ec0038d9b0eba005c31380f11c6a1f644228315107918a6003801b04c242ec28784f500871ea402187d513e6312c78145258c52149232dc73b154d0986003826113bd194e7c38aaa84c3006c85d869d0a1e1a7c00b84f50cd63afc13080608a732d645a38a831542371c4c88b028a1f42ec1b081190a1d071e5ae8a5b155504662dc81c70231143e00389df0b7242ec00d84f10a1e01d41e9882d06c2011400385388ca34674781453981be2e1427a84e30cd602840308049216e439c4cb899d18f2269c4b991db1ce61e0c29c80b50e9a18ec1b8c3710da642cc37b81f71f9e349c4f48aa68a73439c4cb8c7b1a56194429c8abc8ca3439c4ce8973132e31e46f18d2b0da642cc37b806b1f9e1044693450f803613c478890ba808b011485d4361a176006c278869f0d3a46841b0401b8a1e006a30fcb5d19362d9a2d4c7eb1cc1006e00385b9003620044ef4525838e20b400b401b8b72006c84243d38fd638621b8cb5915de27a45ae408f96662a345638ae1073a2e2a00dc52520e60f4c85d80450cd2001c2dc85db0036023c08cc07d0a863f22047cb8501be023c7838521022a012408c84f901b6136c01085451efe08f43ae83710f0642dc873899d1aee43244b98fb88a732bbc5ae84112355006e85d81c70ea620b400d43d3a1760114334807f0c52023c06f83d3003e14e2021c04310890f4e85d807f00f618a43d485a922f109ae1e9826a8a73036c2904525a0e6187c80e90bb23620d8228bcb8d17122b12288cc2b0fe9006e00d86828a1f001c816450d96ea2b0c2088af486c71fac23e9059107e44a442a432996de1b545ae414b8a12138203cce730b7201fc2a1814b00f21d8467480d11d9e465218ac47110a90c060a28638838f1e9c2a18bf5038d0bde3e0892c84c3187c8d84249a03a187c6ed41ef87560dd20f2c44d1749052659980ab8bfe2a32022c7a10fd220f484b86e7000e366c022885508e23e02052cb750e6e2d72022c7e90f5a36cc021c83d08de2152017c42d05ee12ca00cc42f07f1001e3f180070e7e1ffc42385b919f6006401790bb0dce1e845ed871d0e3e1424285836303ca010c05289fb0156176c2ec8511136a425c2218c850326047400581ef0ee6145c581402f8fc6001c39f87ff108e33ec2dc831506020ca4286802f00fa1eac285872110e23fd4517823b0fba092403c863504c2052407e85270ba602ca017c5b90a4a143c278802f008a380a287c5b90baa19a4341808f0a121482194c3010b72001c18a87e30e7e1ffc34e869f106a20c480f8539065205243108399a13e1752180c0070b722f6c3d086e70fc638543148329038e274c32d850e82db06b424b407786361bec21882a907fd002e5ba86511611001e3298007108e00643f185b91b2642ec41d883900160df41dc87fd208601dc0508bab1d4e150c31d84430732083434e8639024e05b2106cb0d15562d7457b8de7158d05b64f18fd10836467c4d289b111ea21bc659849715da06bc53b40a1911a380a03bc6530016410c00387fd07721f8c6c985b9217620e470c820d210a0c04293801f1b6d002e00387e3108e194c2dc8d93217620e470c8019100a1fdc34e869f106a20c40b6914f00ee002c2ed9085064a02841ba407791d613c428e8077019a0492475c5b90baa176c33489b5019a1bb434147f781be3fd488f8f7503ce3a72180c7f7003216e43f18653107610e42ed90851b2a398431c87550eb62114159847d060120ee1a784770c523854753883a8cb71a7434f801a8ca7194c47590bb0fc616e43148e150cb6071c7cf490f88363ed2475c6530fc616e485d86291c2a196c87a81c78b721a743d385431b3618e4376916682db071c0b681710bb1196e03e865a9077) (ReplayFast.packedGroup 6 0x2f62511cab106421f9c51180112012209c411849f08861e0c1ba80f3223a1bb488d84dd0eb919463288b6694470c843f38a4114464024413849f0886347c0798374944702c45584a1f86320de41a389a3040a10f250bc7e706320eb4780807b033a08f47644a15851a465a508c79b08ae2092503c6dd1c9127ce6ec8a888cdf036433785d88f0f2a3c3c38a8693df2d7c5a3867f1671277e0cf8f0e93b711941fc47a58f461e947e549d788ca3f2a132c265097917062e085bf223916461dd8dcf1b3a16424e9ca1f14ae27845998b3515d22cbc0ec8b24827704ec31b49cb9646191c5a249c1963e191c5a049b595e22c1456c87f9150926a65bc81c916f5264e25b84bb188e46e24c8cb5d0f671ce4555426b90961eca00bc01704d5263615382fc8f9b2d8c56e918b154d00f68c290b10c6d00e63e6803d007217ca4bdcae9061e2b422f7cc1b175a36d42f788d28a670c44189885f0a6637aa4b1d01d1e15257e78589558bb615940bb8674929307c40048ec1066605745034947961e001c57f49239222269248ec8230592209a47fc741010523d63f18263108e3e9c475cfcb0d323ea2446c3bf139521b65448d6d154d20ee23f8fca905701fc24447519056209c4098789167d109e19b833302ba0a94213457399121e642b9870a8e6b1f3c185830d10be391c444879b0e0d061e4ca8bad04320e3c4ce89730e6a1c1c3e7835b06ae061c36e870b042a313c07380e9117a21646c88750906b07c42d9892c90630e5c601482f86123d120a2c307028920b6227837f060e120a400c59f1469005642980148fef05dc33b45618ac2159436547af8cda35823d6cd2f15ee0c3c570441787260bb40fb844f18b60c1c66789b9208a084c47188a9082e10643ba83370dae2eea362c773168505c636286cd02e2022a3b7cc410fe91d36406874c8ea71a0433e874d95c6001c56947218bfa2b4238dc05b0ce91216411848512aa1e0c18d86e7225e29044fd89d28df7269460d84848dab2df433f8b428d833fe43ae46b18b0a1352353cd5d15c11a8e54185fd16511a7e59285fd14fd1a561ff83f90332394a06dc69501b62c421f5ce8907d6464234ecad3089e2bfa34ac0db1a9d1a0e586864715f5196e31a80d7078a177c402851d13b519468048b7d0e4a208a31ec22d138118b63a58fb307f518ae349859d0d890d4e62d844f06a626e2314cca7091116a66a191911049166655d8b010b322b522d2cd0516122b0c61b8adc8b33113c61b4591a33201822c7ce391c5915fe7f690528afb1dd45e2425b84b62d0c5a8863d164114a663d892d0ade0cec1868859083221e2241c41b16950b8e3f3863516ea190440682e316d60c641dc87e70b5a19f43558529003a00843778483119e384c06b84030692207447f89a506e634ec48888530c2a20cc679452986320ee44d180d70905141e27a85de89b71b9c3a0862a85c71d2485d41ab892a125c17181aa89ab067c18f420f84e209bc17d820e895b1f743ef84e086c70f1c024836304e101d603a8049078e048443680d71bf50dbe5a1833f96721dcc59f431f8d46001c35341138376362a03ac075063e0c6408983c701ae406c2ed91570aca3c2a18fc3c7067e3d7c06b901b036a176c78580ff0aca0c7a19fc07502271d148e740f18bee40da06dc5a70b4a2c9203ac0750092036c03e81b51ebe03c40108f9c81e30f1c06d81b51b16034c03a80f5009201f40cb819d0e2a03c414d8527067e0d0c26d84d707f61aec85d40db80ea0f1c02481131b160dbc2c781c1037631a406d8fbb0a0e15f42bf852b003a03cc14d820712bd036e2c78075078e012417c8d1d04e2080c11680da822701d41e380490196034c08984ad0e2a03c429385071f7603fc17c8ec481e31c542778d9d00c20bec2c84075878e01243a1822f00ea3eec285858f0a52035c065858109aa324c07f40758e860f1c0248fe101e206740da80751b16142406985290a4e15846ce8fe900c108be11782f904e10c7e18f91568b23164413884b306da09022c8c07f00f60be41388c850965163e1e380491b1614a429381bb0ac23674849806081b7090403f807b01b515fe02084ad81fe080c114826e86df0f1c02491f706de09c42568d8a86df0f1c6c583c70fb20d241019157009207040da812100920dbc117871b1cd6166c294436f86de090403f8e0301b7036c2bdc01f01fd15262c0858d0d99049606c83c520320492292c38704322f1c668450f88360bb472a8494894f106c2278a53180637844d84145872a113c3d7803591de300a003c035028a001c00882599de242ea0a2d0b7028a129c12c44b98fd2344a253c4a70ee6411a253c0071a9512963d484b889033b8424a87bd1459053e0bd814f0d6111763b7877110f910e63f5847710810dc654b83a514f10966003911084931c1460b90fc828b001c73a4119836a47f201ac007023203ec12482590022051484b87e30f4220f4424837109023dfc373873f0e3e00d421c91f2806b00d4747875e86e336641b8443983c61d7a0c0c38303010f4e0a3854887a31dec81a8a14862b1e3418a423b83c608ea1b8c7eb212e1e84373847f1f010d8e68e81db04810d8609b83e2862b087c7a641ef863203d40f743018b1e2b5a17ac05716e6196c5ac40579456015c554426187162c0a12cc2490d3a)) (q (ReplayFast.packedGroup 6 0x25c445489111e9a32643c18575108a219c444867b12fe14cc3cf41ad870e26ca08acb75154e03045b1802315ba086458481151586106c76d88ed18f62fba08acb750186001c59f880d0fc6008c56e814f154e2c240608b6314ce28cc4fa83c5063605944028b59169a1ca432081151d2e3bfc1a38a630359045618d800700ba152c08a8403068e0d140d6c0cb120240ba08ac6d304320e1c40e89ab136225c4437877f19a2326424b84950aea06b446c4107878a0c6c46480d70cb63a5c4d1855f217d00d601a8eda8187008c6828b7516ee2a9c0608b6315ba0864584838714ce28cc4fa8b590e5e23cc3cd80c315860f1408a88e1167e041c81b411593ea28cc5338b0916ea2a9c0118add16ee34145ac80c3158603045b188f30f361cbc10c8387100e214c5978107167e3f0c00841078da63abc78a89b906220c4c477897106ba481464c40c3870e0c1c5e84023829e2a9c5ba80c10fce0ee419080f300462b0c0838ab1077204540608bc501862cfa08acf7508ee211c700887b0d361a647c840c3901a2d640fb8b090726106c0608b630e5e299c51989f50efe287408a8d550b4e3a0c32389ab17aa238c2bc8ee7061a030c19d411586420ee43f380c10b4a384a083c02315862dd45ac83b90fce2a9c58480c116c62d340838b3f000e43a2083c1f70726106c3978a67146627d44068641180e2f544d589a50fa20c2c18688e31dce24443bf833b0efa041c33e8b2e820f185c30a815109862eca011c7e70182041c59788e1167e008c1718b4c804703045ba814f165e0ee43f3810711c22cfc2d685eb03ce03d40708b59064203cc0b28b770d0e288c4dc89410eda17cc5b584f912ae08e44d1802301a60454269814d0a4613a42ce8fca847300843b6823916d5079e19083b90fce0ddc78081db03ce0de406b80110b86446a0a7c14f16ee001c59f86e107721d445618bf90f632d341718b2e8ea32a9c57a814f16ee2d640038b3f16ea203c58480c116c620bc2d68b2e8dc303040a78b770ea22d340b286e08ea3030432f88ed134e053c5bb8007167e2dd45848af5081630520a7cb7516122bd4205880f0182040459787510cbe053c66587b08ea32bd40418ac301821f9c0838751167e238684e80108ea32dd43f38af501062b0c0838b2f078a2c243438fd70c76191c58e80d7143e177c28e8124829f2bd45848449154e2d8c5338a3315ba197c18783870432333447688ef0f321e6c47b890b07be053c24b41f58726390447081f48b4b290411c42458886306c3a840f3803a03cc780423986421f9c504911d22360a344e3875f0f6e3bec5ce40c196ea08e45bb8809048a304c5978bd7065a0304477873f0fca18d45588d05229a16942f48826848b291470682391826214c5848b77165e1cfc2b18ab11586470c682824481832c7458489ab04722ddc561841b1d062cfc0608af5143a1b9c3cb4245a29a09147578b3e848b08e45bb8a67146627d42dc8ea9016a03344168245223e2b725e8c1f717a108e611c8b7493430c1c0fb8893209908e612c82391ec62c2226ac467096d08e65a684d515ba001c59f8641101a2d6411c837d079a0f1455389b3158508e611c870d8e7e201a26ace130473001c3f28849108e2c245ba89a117ca0ee47ba832108ee08e4386871306ea211426a85851f312f9656e8b3f16ea2d34320880d0c0629145538be51356238c2b18ac308362fbe7598cde97cb301c40e8ac308060f1477449b388360c1c4d942399eea0c8423b823906ea03cc07a904f1f76415c840871c93432d640038b3f16ea20344248b09108e2d343208af517ae301c4d588e3134229145534bd78ac62b0a5eacca306652f46601841b1b1120ce3af88331d912f1e2fe8b2e978b02c40084a3781ae28da3a9cad50ea62b425dec7e51de52cf61db8d969017205c003880a902f2cf440b8b6e97770bb410c873306fe1f2c0fb8bef04a61e0c461883f175a110c5e64bb585b208fa253c393094d2eae183844f20892e961e48d968a9b11542a649239246185a40bc81716852e3e3d387a91f952e364248e1697171b9c75d84b90342370c18f4b8991961f4a51cc37506e628e400e823c96e311144484b619672169c58b476b8ed62c8a2c7c3eb15d22c9c53e8ab715fa2b442c78c5a81ef16cc43e40b381664472020c0f700812d2e3f188491eb511c62388fca95e320344d3892b103a185c201812707f92bb612a8aaa854f0c842598aed054e0fe2576c32105fa0b2c1fc4aa59c6e2a92562c7eb126e098c5624ad98d0e388a565c6e71e1915ae2b58e789593161c4d74ac58d323f2a560c0d319a92ad677586149553034c1d583468d871a643614a698ef204b2531c3c52095216e25b84bd059e0bf2361c69b1f9507a63618ca703d22572294c9af0b0e1d7a174c39303ee1cbc3698c7918f61bdc17483370aae139c3e587d10a5120ae03e882a89cb216c2728bc094af0c6c1ff4891861e22446ee49c78fb61d7c2c38762924f271c62d473988363cc2322c5650bb513a62398e6686630bb439c825283f7249c3b387750a6907560ea872b0da61914324877710fa13a445f86f703f60cc40ea81fb060e0cbc640822093df19fc4f78a558d8a2cfa527c3ff07f20664244448f891e3c1a522c3cd1b2d28d63c48ed4819f033c88e4a2b9e5236e2511ca231016) (q (ReplayFast.packedGroup 6 0x21aa235c5ad165111a6234846b1f952f0e18c906690871b0c4214bb39766065c00e4bb38152065c00f4bab8fae17525cec84b18192e5e64487991cad2e4e4b5837295e30e141838188958b0c1c1c284231af21dba418c44f10612aa63458453104d1036373840c947b0ee467d4a23875a0c643f2823706e63004510c19d01f11a9635280d0943f13442ea44db8b7a136a346c68d18c128463f3847f09a527ee3c4873313f528261ca907b1e9e11445e147038f9e1c0c1ad49fb87260c1c2278219179a333447887c718a926ce0e083b1097526868b18af68aef15dc15e888492c71df47ab8bc292bb114c69f494b8f22114441248fb95ae1cdc56e48f38dd21bac38a48eb90963682240c3250fc1021604284808437430410d41ab873e06aa01ac37f0069163e40f858e827f16bc09f48e1903e357a2bcc48d0af1236e40f8a3c91b3207c78f487b8f9e23ea436c37f17551fee0038dbc8fa7001c646450f8726143a01ec7df00791ec640a8a108e730e5439c475186322aa2397c5b912c50c56395831489d30c8427446e58f42331a2decb9302990c962dd8324829b0c8c0a640d181a2447209ec13d2239050e0a1911c8193032488e40cd819a4472065c0cb2239029e053911c864b16f488e40a3814644720a6c325223902b6056911c8123024488e401f803e053200ec01d029903e600e80f881ff007407f4013873e004a370c68315fd1a665448a7914e238cc53b467fa0122df439282091049129603f807b063e1292335c84b1f562b1232dc049172d1946590880d1625180e0118c248b971b5432845a580462a22104c20916f911c642487e31f4e20f442087a708e111fe7d5847f11d515e62998b2e804f11140134573944229e454b838d159914ce5688b3316562ba454d86e515f914c63f1884709a611ec23c88ea89a7211c3f18e01107e1ea436144bd93f6290488e429b897a0a6c25b443b8046341a206c7ed1cc2386488e42cf8cf20b3a0d8c1b1193a2bda1bccaad20da2fd217fc32712b90b8e0e086c6859f3f2c3d1887081ef1aac33e80f721a90a6e167905484bb008c2fd8b728473001c5bb8a67146627d475480b5105a2dd2107cb75101a401c07bc007167d03ce09280608187035c1bc40c187aa4072011c0c100460f2c0618b3f000e00442dc8115200e03dc56e87e7112e364c40290f30e52118419090d506e6447c07982111412434207bc02301862cfc00380c1002219ac80383cb16b204545618b630da616e42e28a67146627d41a7830701ee269c63d892d03ce2a9c6d287450c6a2d343ec8b2f16ea36042d785b10efe08e4107877d10f9083e0248ac3020228cc4fa889910be031c0e58339041e0a6c506850d04ba3d8211cc1ed03e2347442f82fb1f6e21f20f3c3070da60e043978e4c81ef008c0618b3f0182004408a8ac3060e001c80380f6822b16e41e589630f6a035c21a91f681ef26dc1a78023079603040618b3f16b2001c5bb8b630202299c519832d01ee2a9c6d280490e8a18d485d8b4d21aa2cbc5ba8d1923521e0c24f908d0482083a07bc9b712de23b4462821907021cbc0f382170ae606246e540c380460f2c24680c116c6040451980c315ba04541838d1116ee204c07b886d07022d6459786d303ee16b43e9892d185e408c12b40f796b2008c5ba884d169a190408a83cb020203045b180c315ba34445bb8813060e12345338a3313ea1b4c11c8aa707021cbc0fb8bd50842108c12b8c7b125a172c3be894901ed095e3978219118a23b44b789b704a6062410b8573081908e60608b630da6008c5ba884d169a19041e580c315ba04546888b770cfe204c183832d0e8a18d43ec8b2f0b5a3c5449688a9059a110c4db894b1f8a3d842578c5c83cf08641c0872f04ad06b62158cb719fa415425e411580460f2c6888b77165e1a1c0618add01822d8c561807516b21b4c5ba81e71f8a0c6c21584370c1a045448087fb0359079e18784551e2a2cba0d6c42b14ae276c0a641158a620d2457a80d7059a03b62d38b1c8187008c7b180c31586225c3d840c396b203045b18d93154e1cbc196802307961f9c5ba880d16ee2cbc2d6868701862d3487c864108c20c841b980f3042243443018a41223a078c24f8af1136d030e07680238046030c083cd9315b9030e0838b3f069e008c0248b7501822d8c5ac86d3018604545618635165e1f543ec87e316ee341478a8687061e357c7e28a1d08063bd479a814f84820bfa08ac0c301822d8c5ac86d316ea041c59f880d0046090c5848a3313ea106c183837f180e3ed45ea89ab136202d40fc81f1115221bc7f385b3034a236c7ae4107804635b45ba8b090182299c51989f5000e00445bb811510a5030e0118d6d16ea2c240608a67146627d40618b7710a6041c59f8011022b3f0c7548ac3016a20b2083cb75004635b40618b770c7603045b18b590da62c245338a3313ea191c58e8635165e1f5c2d68f0b0875030e0038847167e19045a6402396ea2c240608b63154e008c56e80c3000e1f8c59f880d16b21b4c083863b0c8e2c7432d8ac3165e106c2d689a0820f2a9c0608b6316b21cbc5ba8b0900462b7408a844b089a110c0618007167e20340a787e304320f640d68ac3078a0c6c0838b1d0b4e079c74184031a1e0d120f3c6d30886001c59f881f14ce28cc4fa89ab134a) (ReplayFast.packedGroup 6 0x352c094c7731be900e63558039128e208400886db1aa21b1421d898f104626e44db89bb12e2269c49589850ad627f451d8a6d15562d745a18b671322187c17682170f8a1dd43bb856d0b2e24bc49888851782192409481628ad73d043bc877314be2ce45aa8aa113d6371c5b086470e661dec3e2856b0c29263e72785308d8b208400886c516b22cfc3438efc842f085c3cd84511e311b16410801103a340dc36281d0807320846fd884d04be223444b801101b603744a38d51206e141401c81f383a21a1c52a40399c220c3c4108455206e263c01c8b5d16ce14c40f94039861e1ca46da82cd137226dc4b3894112e2269c495835500721dcc52f8b3916aa0f4432386170f12358c503813310b1263e2fc85a4930327bc2814947a01203ec0d8490595122c2456e87f9165d23e66c28b108a5314a43b148f5a2c219a426948f185fe1f82474c0d71192176c27a8e968f1f0f14008872f01ae32f4464462b819a17620d6c7e7223e0c845208325051a211c4e3878e81bb31f43ec83bf060633f421581ad1202071452b89db0382037476e8fcb0cc618aa46fc1990039224618d8dc5097921a610583cb038212ec25b90a7055e01840bb81730d9e147c14b48478ebe1d8c2c385468f1f199c392478d9b921eda362c6870d891a564c087c485b30fe434a8a4f05b21c7a392cd7507f1039603f807b0d51038e07280e317451ade06580b28ca725845a84613964e2b5459b8abb0a922a022f5c3cb100915e637486eb01a115262d68383060e3c5a092c3c5024a28da289c0b1100900f62dc87e71c3200f419084d3062e4074334898716ea0a148b083ff020e10c47ed403d8b4a00f43318512807b16e43f380230a9229043768f290a8a370c6f4803d1d520c7a2a4c5b9081a001c5bb87e71b2620e48e144d38fce0c8418b84d28a631c945b344d38b721f9c88f8e191456261c274863712ee3f2c43489048927124c65386330c6e16147e54493828e2f9a113c07f044e184a134c7df0ba908b62348fcb1fd208b413443b18e86270a100c46d076207044d984b7055e0bf45ee820084730ef447441079612106c07d849311c6180c2698239020e2a9a289cbc71699134e07d85a5072a3aa405a8eb30675124e07d800716ee16e458485a5072a0cb453389f51466008c48589ab1372300c22184531a0a0c842498ea909473654316449386422c2420d820f103a15645bb8a6713ea28cc5a681af0cae28247b68b6315962872235c67d0d02251a1a5c0c70012311219eca351992325a180c74319250b9607d87e51e250966409878f0d1230720dcc5fd14f105c637587e082cb0824548411b8c9a21f2087c78d18b1004e009810f0d861ea485d410f8026211c3f1810f08e2200c7068841094616747d2410f9802211c70687e31006043c009830102ca0f6423b819508f616742a4858b02e2046c2f580230a46138c3b9829c82cb211c3f1880306fa06e43948c011c1a004c3c183010a0a42ec5088531161a2b845b38aab0da62c6a087c8471c01004e12c88470fc6200c1e1837d0372320c0b28a4311be1414180873f0a62004c2698b0d16ce2aac5ba8ae1088a0b92009c8470fc6237c12c8a43190606e440183c30e7e0c041be853115c2211c3f188df04b2290c64181b910060f0c39f830106fa14c45b387e3108e237c282830f0886200c1be80070da6004c7fd8b3f0b4a15e459740138da61f8c42388df0a0a0c3c5218c8303721ca440183c30e7e05941be85311a361b0c16a8bb50a26110c53080070ca611ac10c8ed911e223bc62789731216326427c8b0d16662a341768013197217e40f68b21021e124c201833d0a4628c44d791a70eca0d2c37780d0867b1adc28c85df0baa0cf43ed81eb064911ae42387e310060f0c1be8165000e2a745388a9b08d615e2329c505061e001c40582e5153a29c454d85798b5a3c5a172c505061e3b64478897305ca2dba298c00713ee1414298844323ba43142698579088a42422bcca9715fe2b3457e8b070b5a2932298c9f70a622a5c57f8b05159a2bf410c85ad0da62242298c9f70af21dcc59f8add154e2d8c2d686d316e1096660088470fc6200c1be853104b20c0485d88f5079e008c32984d3108e1f8c41e86c305aa23d446f8505000e1dcc3af8b4316ce2ccc5868ae10da211ac2d68b7091bf20fc41e84790d850c0618084d322050c06180846f0d8611c485d4531908e284485d4301908e0c04508910288d7202c40c853113410c065ae8c0d1606443c60b830108d63bc450e446b96b2305c2828c0d157a2b5c1bf877b000e2ce440682df13d628a452f8b55131e28743a4846b11be1b7436f88f911c623bc19a83331876024c42b48f9901a23e4534913491bf0dfc3bd8891125a22a4449821f043a242447c88df184e0f7419a815704f61de4657446b800e11ac59c4c0d96ba303460bc531143930365ae87e314862c0c5ac884710060f0c5508c8315ae059454185051ede242c47787f916512dc610c8b7098031d140dc4beba386141440f8beb22752fe63a08c92807f1b9c190911f1d7a0c9468b828d0a5e3bec7e590ab007d26064c08ed497e70f0451b42c78e120b1c3824bf188a640325f7c3ab11912f9674d881c84af0c1c0fb8257125a168c0f34bd7819a04825eac64d1afd2f464a18bfc85e30bc424c4bc59996)))) (q (q (ReplayFast.packedGroup 6 0xe0e1b0802b134e1dcc4078411103a15643bd8769009a23dc63d83091e7e0f4444088a1119a22e4160804f066a0e6c0fe8009026f073c8d7404f934e203c79f8411103a23dc18485c9017a24b409b8183009d0d864d3880f082201a440e863b0ab21dec3b4804d11ee31ec184832d1a420ce41be839b073a00a40af8aed10ca220443e88a7113623541a585c9017a24b40278443053228fc8358b452256222c0a68d331d5a2da214cc45708b20a641b0404f9f8e32cc02782988213269c407841100ca01a440e85590ef61da402688f718f60c243068e830c9a270459189dd14362194440887d11362354002806d1a420ce41ce834a80db269c4078411103a19342ac804d11ee0c2424584b880d3013447b8c7b134e203c2088309000e103c40e85590b0217346028bff066a30a415188651102229c44d88d502121b841c187690582025403481371d0639bc3078b1080d301b422380691f8d0e0e59f8e831639042663d8309134e019c20785810b9a30144078411103a30a4026855917fe0a8c02c897910fa1aac2e28111021228cc58483e307061e02084c9a7101e1044207881d18f6019c2c085cd185201341848c050ab22ffc15186ab0b8a044444088d51172219444d833511ee1da43b9834b058218444968109006e2c0c79e89ce8583203c208830907be3e4c16080688c1f17fc2c045cd872e3f4a2c0c065113d12e61ca892c88df212c7d38580887f1b0c364440f80ca103c5b98769081e019c0328b6d08ba10fc5b2445d90961fa43d08528887f01942078b31101e001c5a085ad061240e4496440f80ce212c00389a7101e1044184843f08ba103c3618a1d097211bc59f8b63165e16b449686d316b11606425852904c61e9c7e5446f98f60c24602880f134e1dec0268411103a1564614805912a2019c355800708de19742fb8b2488df203c4d3877b082220742ac804d18f60c246028c2911022354432889b066a23dc741834b0bfe40da207ca1d00fe31ec2088309101e269c033843f08ba0cd442587a91f4e1f5c40e85cd000e23dc4d3880f08220c2440e863b081e26bc2ea8d4888bb212c1be839b073a2bb440e845d0d8611bc17c84bb03822a1c7d58a7488bb18ec425893717fa29d221fc06710960cb41ec876908ba0df41cd8385073a2a9c56e8a8908da07044d98993096e390c17d8ed3087e1b0c7e5884302ee1604365445d8ed227d45198007167e31ec5ff83e3809a269c4078411103a193422e8559009a23dc407841106120f8c245892c87c7203c371877107c514a641f883d08de1b0a209c0b508250f8e47b8e4b0e9e0f8a245c6110b66073c7c940678822269c407881d000e019c50944138b461762033c00700cd103e3b0875d04ea1f5466d83dc87c704b41f1438398f6203c2088309072e303c76f883480cf269c20883d90ee6019a17bc9ed125901961c189a705ee004c0328773168e374c59c440d8efe1dec5ac43958546418c01b43838006245a19fc5850ec10bde0018007122d019e5a68c15167d01965a68dd3167d000e0018067109a019440183c901050196001806518f6104418482f7066a02d47548067112e23dc3ea87d70bb6384422a8fc7143a09d429442f78006019c4268065112e23dc4d3832d06fa201c40187d51c2211541c18fc70b4a09d44f48a1d0c761d8c3af8bab01622b22076c383157e36d2001c065009a23dc63d89a7101e10441ec881d0ab2000c3b9877f0eda28745a685a513ea305432b8b3f1102219401e88d5114e2b746a2845507063f1c5ff80b700d2013e03681368007013c5818b4701da269c4078411103e207432b83d9182a013447b8b5513d62d6437887690ef630d400188a1119a364c20883d915ae20dc6a284551372026c7e388ef1fca087410f827a81db269c4078411103a18ec032832d07b21f945a38c15167228742dc888b081a2b5c22a88ff0bd6122c5e28b2880cb269c0328d4901da39a45a340ed80ca269c3b98c8b14dd0196033806504be0042033c04f1fa5019619f841100ce1dcc58e80ed13ea28cc0324067934e3a0c58b40658eda1df43bf804d11ee31ec40784110612381c2b786d70dea04b48d1840f195d018e40285d906fa35ca027c9a714a623dc2248cb302aa15647e383090826013463d880f0822013c0148095110221f443c88b911aa2264450806300ce1dcc0328d21072a031c7f585c9026e01b414c892c80cb073c03281fc80cf2c7443b85a480cb294c0aa8449065a0f6412191c30ed238cc034890700da1e4460d81370c1e20a2031c9a714a6156447b8449196605541848413009a10444078c7b1f8e013c014887d1132220445c8879012a1714063839517fe073c002805183fa00dc3b98a3305ee2cba027c33506720e4c1ca802b039e1694440877313850136028804d00ca019c02780631ef61dcc53340378dea00da33bc9db180d155e326876e891f017c02d8676830b2f042a88557030a17421b1c74500920d8c03f848e945713c47aa85da94233af47e54a09828e2f8a3fdc6ed0a8a052c3fd49ef88c641bc29e915a93b718ec2ef49c3917207f209dc5c102ee05cc09d8545016526463f6827f239a0dd24c7c663028e1a5c4ea46fb80421bbc42346c5856205cc0304039807237ea2b5c6fb240d00e601c85630ad6341a324c44f1d5d15ae01c8563219a) (q (ReplayFast.packedGroup 6 0x3e5c02680db0ede01544ee88f9162610940a9861680ab0134257876f0bee27845928b2f084a3ccc0a9805502c50f966ce85b723910ad64ca8c1b13a625142fb876b1d5e2c4a04dc1c10b9215ec7e186ab09da08e403a85c7132a306c5d682b50362026c4108d4112f6062215ac1c10b920ad403a823909da1aac7e1857b07ca3f2c2ce86c72222235c7e58a1d0a86369c04e8623130e18e21f2cd9d02f2026c18d8a088137171c4ca89970362343402684af175a306c47b860d077a0c3c41088d314d611547be809b12c90ad62e484ed04720ef40e0857b1b3a13dc7e186ab00ea06c47cb804d095e0ef46ce84f7056a171c4ca8bad1836265c47b860d1a1a0c3c4698f7d08aa25940c4809b81c2319c658811f10fe01cc2f780d3114e2354449806103ae0a4c75083dd07ca054c04d45c99f8644441de86930d2e3f2c0e0867b1f8613b411c8075122e171c4ca8c1b1b6a17242158fc48b9313dc68645c78b8e32d454d45c78bee1fd429aca990e7a2c7227bc4631e0a0b2c25944ed95c2171c27682390a6a1dbc20184f70b6f055487145358a6a070457083bd0c7616dc5698647159e035c0aa80ff19c2177c28d82e28b6f14d47e184f68a6b2b8456a85350c7619043538f0b0b722b4a29acad515c2171c11c84ed0ede100c2db85348b8f20243a644ed80ea13b454945358a6a2b522dbc155149114d68718a4889db1cf456e423989da0e3c84c8535038208e42db90e30f5e36722bdc59f0cca1b1a11cc4ed071e14d427b80ff8382035c8718239086a067c2bd905301fe02b22dbc4ed071e13da29ac4ed071e14d22c0c51f0d9914d627b8155a34e1f7c06b815489db01d457644d780ea0ef406b8c1121c62a6c1a48a9508060ac46ce8aab101e0c3c39784f5153a176c2ef85ad0fb618ec2af881d0d762a8455289aa8403212c10044b98ebe0a3490744af946628ec3b98a288917035c7af82c100920f040db91a7063215ec09041858622313202ac04d0d121a2c3fa8997134e3a0c15286470b4e24ac49c880d11122e8448c8925030a01540ae81530ba2186426185350eda13b20c2c04d1146169c49589390309115e2fa8b12868f0c641189061075241744b588f3068d111e4d089f710322d0a1f1c28d050a050c09c853b00c10f7e03d807d0e4a293a172c4af04e209cc115901280cf291403341af8ee6382a033c013088e103c2238013000e019c59b85fd1649019e22380130f421b9c5fc80670e422b52033c447110e004c391844700261d043d086e70fca1c7c108822b000e0f8c1c481af164e039c1ef8bbd09022aec1728f590a0a019c47641af888e004c3d086e7000e0f8c32085fd035e0e243a087e50e3e08ac38e8a7b177a120455b850908362f9417f84450a09111e546841198ca16921f1c3e314fe203454643e387c6103e599840d8bfa2d421f1c80d0d3e171a1efcb15110e2c045de8abb16a2096c4878a4517bd0b9637387e50e820bfc17288210f421c7426b86e485cb2c9c5d28b0105ca2c045e4834f18b626e447783df148a44121efcbbd0b310b9602686e7103e279c5128ddf05ca291418d832115022aec56a814516a10e0e6348fda823301241e381c11ab63c3c0cf819d17a20bec08c4361827a0182160c2f705810d2e408882685ef3dac10183248583035c7b5820720a50a660a684f104d109761909028839f13c42ea404d809a29b20aac4f10bb504de29b876082371b9c393906506ed043634b8632821300dc1cd8098817b03442ec409d8dda151481d888a80db01b4326864b110101b640e841f0efa2202034c7d718ed0146030894318e9013e4a1806109ea2eaa01bc069006e2ddc4d3880f082220742ac804f005600dc0268309146600140368051013a171479f839521da24b204ec0371466269c4078411103a156402782a30056013447b8309022205547c98b2f039e2d64151802b11ee203c3b686f5234624b446a85b10b5e218a028c037000a28cc03689a7101e104440e8559009e0a8c04e802b009a0c247348d8110fa21e41ca88b7125a02f40f88050817b22dc15181fd0012003412e85b6813b00dc0328b7314662a24002806d0c0a269c4078411103a156402782a30056013463d8309073a35ec303811080db013c4d382a3101e104440e855900560134036811a809f31ec1848411067200a4690803700ca013447b89a7101e2dcc519881d073a15640af8a1d16b210343a48865110221e444d88d50696172405e82f6806f013447b8c7b134e203c2088309103a1da43bd8559009e171404e864d006e348419c802910ca220444d88d5021a0d2a01bc09d11ee269c20880690ed2203c3bd881d0ab20134326802b11022354160861111721dcc184892d006e00145af409d809e17144d3880f082201a440e85590ef6013463d832d013a0d84015810904860e6c3df8c290d560442084c09d06c2269c3b9880f082220743bd876911ee04da04ec0651431013e4d3804d00ca0e0c4fc8069163e0f4446688a1101e3cfc5bd81090822207447b8c7b0612001404e83390b9202f4027892d05320f7a1c1c109134e01a43b9880f0ef610443b4881d11ee0d841c18b23000a04de04e81551f260b040e78e5d11a1027601589a70ee6203c208881d0ab21dec3b4804d11ee0c244328881072a229c45c88d5125a07f4160809d026d) (ReplayFast.packedGroup 6 0x35c0e187f90a0a07842188793143a0a1477a8a4e871b113c7ed830714a6095e5b38b5d16861b4c78a40dd81ba0f2457680dd077e1f947ed837d07ca40dc1e581c301ce476c1f2830700ca1f8c41087d704320d6c47688ef03ce26e459c8a3516b1037606e90ba83e745d47a640dd83e62134403806507ca1f8c3f387e50faa12bc2c0875d06de14b43f287e3104201940c28243206e4024426848d07ca16b428c85310f121bc42d286d3071a0b343bf850504ae03747ed45198fc640dc2d683e50432208403281850e52402442687d7104626e44db88ef12e224ac7a687070e1618545ae86a90c7641042ea85191b41160610c8821030a40dc3949009109a1e0c2a9882305c626e447789711e9a1c1c3858b5d0d5241040e0858120d11aa6073838d0e0512be3f291da83e73694576418583e640da036c4af03090136026806c872b01341ca46a7895e013441840e3895e01340714257895e095a087c4af009a043a2bbc04d095e15da22fc4af009a117a34fc04d095e258a01ac4af009a00d20eac4af009a07522bec04d0af9139602684af09c91a2e026894885d312bc02682e8830f12bc02681868ccb013425787348cbb12bc026882c890712bc0268482835712bc02681aa884f01342134145809a12bc0a24417809a12bc20b413f809a04fa1e8c04d07a1195e25787c08c9b12bc70d421b809a086a177c04d05dd188e02684af10b900ee257804d00751866257804d12d11846257804d19d904b6257804d0259183e02684af1805182625789ec83a701340e941d9809a12bc0ec4607895e01345004429809a10a22f7c4af009a37aa2d9c4af0b6517462578a46810f12bc04345cd895e21ea2e4c04d11791686257804d15d5167602684af1c3904460268110801f12bc007457b895e218229ac4af10bd13de257885889db12bc0268ba089af12bc0268888894f01342578884887f12bc0268866878712bc026887e80e712bc026807286c701344324303809a220202cc04d00b10b3e026887c820f01345e040ed809a21e2058c4af10ad019685d87e50022019475480b507ca1f8c41087d5020e02c47ed830701da14146d286db06fe1e5c202860881630f0c3f280110fae19bc16791b51d521f8c3ec87d50162222c3e9888d01a214f41018f351dfe1e34907410780ca1f9416787d7236a004475487e30fb21f54083866f11161f4c068853d00c208143c68e72820f01943f188211fb6020c28280ed8fca0b3c3eb91b50022263c7e5828b1d521f8c3ec87d511161f4c7d78ef513de1d7c29e862d0d8a1e3405140658fca1f64032878f0143140c076903680cb028403287e30a06214c81b8d6d01db17f40e140a180ca1f943f188210fce028431d82cb0f7e14143c98fdb0ee6041a050c0650fca00441f287e310421f9c3f887d70bb202d402684af206e140c7ed87930db61a044048353004a20b2032d0bb0fc60c0c03287bf0a0a10fc85d87e50022129c18187e300ca1efc282842f0fb228242d084631f96150c3ea80c080cb0c0c3f28011094e42ec1f287e310421f9c3ec87d51fb640dc281868100ca407417d83630386039c0768505085e28242d0844308c6363c7e588ef1b3626e45df40658fc620843f28011217640dc281868106063f6c3a283e50fce1f5c2ea85d9087e461428281b12352150c22a89b9136e02844778065009239b2181c7e50022129c3ec85910605129e3eb866918e90c0e3f188210fca40dc28186810fb21e3c0e190bb0fce0c0c28284d70362129a26bcf8916ba1ecc5ba44a787ca1f8c41084a7137223bc57984d5871a0952181c7e500221f643eb842b060610fc0e28901203a174c1ff82050ff6261a253c7e310421a043f387e50faa46a468c83030f0624043af446b960211ac57e443f8fca1f5c3ea843f0a7a1f4a21fc7e30fca1f643eb87d522b6118c23291831f9510961df87be87cb1f9c70842e38b1a1aa2167c66300210b2e02684af157a2b5c16f89eb16062a842538b5c8587345c2af86fa856b0ddc5108372847343ec1b940ff8e861b9c167405d80ba211a04dc7cd16b1015611c84ed00aa026c3f880ff16fd058e165898c81ff001c04d8075077a070442580ff0b8e058c2238997080636744d3859f11d618ec40e911082c7001c42d829b096e123c7b4843e81ff10ac26a409b800e0ef406b8c1102aa0d242db8d9d09ea176c2ef87db0abe1aec40b80d7077a05542db8d9d09ea176c2ef87db069230442af86bb0cda18ec2d1840309ae058c4cb89a701360c3c07f41638fe20b0c864409b934e24b440e832880ab026c02a872f086a16da02ac055170103fe201842b103a2bda04dc055013610d42db8b80813701546ef87f116fe08e403a87f101ae30440aa85b701fe25342018e2709ea176c2ef87db0c76157c837809a81ff08e403a83bd0fe2035c60881550b6e0d244a684031d9e389c27a85db0bbe1f6c31d8bfb013736ec4dc89b71332269c3fa91d11dd90156276823900ea070404d83e500be152c2cf816305c619ec07282fd00aa055407f4055a0120ef4196848d0b8e265415a8c1b07b210ac88884b300aa110c41389ca80ab171c4ca8c1b132e24ac02a416387ca152c04d84ed047201d4196848d0fe218ec33685c7132e265415a892b18360f648a4805580aa058c2fb853482c7317c54d4055a012))) (q (ReplayFast.packedGroup 6 0x36c06e403ba06e06a4027806507ca1f8c41087e5018a279c59b8b49160216b4227803b01b607ec55d403b8fc601940278ddf201206a441083e5018a2c0462d89b71256269c4dc88ef206e2cdc2d687e51692279c06c87e70fb21f5c3ea825b0ce200ec8f8881d0c2e185455d8403024e14b41e28a6307f6329c1ff91f7068a122415481dd0196484c03084ef0a2a1382062d0370352031406385f515f5031e03281a9018a40dc3f1900907ca036c5598307018d031681b87e300ca40241f288211ee226dc4d380c501b607543208c071fb5075606d87e300ca40241f288210fae279455c8c070f2a197206dc0d9009e01943ec87d703a903161f287e3104240dc7b889b7134e013c03290091bbe096c7eb881d180e107420f8457009e1f8c0d48065201226dc4d3825b103a100c28280db125626e449d80d90202377c3f387d90c2e1854093855107f6329c244817903e604d445288a711320d8c062802d18fd07ce027806504b6036c4db90370fc640241f287e5062603a449685f504162c6206cc04f14f6013c3f181a9141e40dc1f2882103e603642fe89e71576051458041f3809e410450740d9a06e1f8c1f28065009e06a414b85ad01ce40246ef88210fca1f5c3ea82d103e618ec32085d90baa2d2458080d909e213d4369844f18b60e240688061059a26e4102850511de3a2c69a42d18bfa2d1a14bc5fd166d07ce07385ad0bfa279c5a48b01168e113c62d86d30eda1df43bf89b9136e3c544a089a712560c4418985f3103a185427f84fd083e22b20eac8cf01ae257a0d4d037009e07545a881a9065a1f8c032900907ca1f942e580dd137107560d487e300ca013c6ef81d507ca0c1c41084830b5a07cc80487f1052e0b4401280e905fa28d42d242fd937226dc45489a71256281c36f881d0c2a14d421184210aa20b3a168c1a9009e075424182970a0616b41f283070fc6019480488210fb21534282820b125a22ac45489b7122626ac3e1420b8b5a1f8c032804f1bbe2084105893f136e1bfc2f9420b8b5a1f8c0329009009e377c1f288210fb2269c495881d0c2e100c0938c5d07f626e422188ef1282082a14bc483009e190428141f3809e0a5a0eac04f0fca2d242fe87e5150a2d543b9802283533f6c02787e3077e07545a885fd151a01d40d4803883ab1f8c02781f303aa0a5e2fe850283e729ec03a803883ab0efc82081a98fb21f5c7858c1101ae191480a40ef936a2caa063c7e70fc601940278ddf10421f9446c89b907ca03bc45480c7089e075467240c78fce1f8c032804f1bbe20843f288d913720f9407788a90b8a26fc43788ef11c626dc30181a913ce2d2455d8b010b320a5c6c7837f13f603a444a8e810162337c19b8419018d06a645487e3009e01946ef83e510421fc40f981a9004a0d4c4ec41a9915223bc47187e3009e01946ef83e50fca06a414b8b05186e03a43048b54852f250447786df0dba13dc074820b86be17ca0f9c7e505a106a60d4837f03e506a66c785c512560d5c1ac81d701d603a40d481f383aa2c120d4c8951d0205b407680c7066a0cdc20281a9167618fc2a78615026a132c2bd88a683532f3405840ef91b226fc43789bd12b226e447788e3136e053c07785ad15fe1a742f28c3681df27845938b2516562bf45978a070b6a113c7b38c3706fe1e2410e8e8109ee15ec44e816d01da165431f86b51b7e06a4077416d883205b20a7cab70b5a2ae2072c44303e5013e1ae83e50a32086412184af0fc60194804814f109a013c06d88210faa160408083cb041607042d28729030a3f6c3c483070f0a0a5c28f8da10d9a123c072885b05fa1fdc25d90a70abe110c1f381f30ec62d5a14bc14f0b0207041e58519048612bc426804f0fce1f648348297242635bc43484bb02c610022c0c581206e17e40e14581809e354228cc14f009e36945558053087512be0a7804f0fc6369401c414f809e35440a7848380ca0dba0fdc37f0c1e23bc01d414f87ca1f8c410814f089e1b6a0eac6d31605053e36d87e31042204c1ae804f00ca0f943f387e50fb21f54241803903aa061421d86470ee615ac47090bb080637d479a8ef50092053a0eacb5d0da627f441081311666204c06d8b750cfe19cc7a98cff1e2a26e44db89bf09fa13fc189896712e224ac43785d103aa07ec30a44838fc62084409835d00ca0f943f387e509062ccc06e89b90cfd120e1ae804f0fc6208432384830f1210ea241c8211ea2106c7ed438d89ee03b21aec04f0fca2c641ae8a8523ae008a1aec7e50bf22caa12bc9e11666197455b41e18dfa37cc37b40dd96ce2d745a18ac70da616b448a404f80ca0f943f188210fce1f943f887d701ba402481b81850db63d0c22789b7134e013c7ed838d060e0d4c1bf863b004a176405a848304ad013e25780dd0fc61f9441087e700ca06147a189b911de0f9436d844f206e1f5c3ea866f03c2176478581c301ce1fe41c4835d0a0a084402784f101a2081469a41e1895e03743f187e510421f9c03281851e8626dc4d389b911de1b6c81b900907ca18ec4a185d30b02070c3fc85050a3207843c945818cda1f643eb83c511d2405228cc0650fc61f9c3ea920715b6287441589af07a912be06e87e30fca20843f38065030a3d0c4db89a7137223bc36d903707ca1f643eb87d51756176c31d8943071a) (q (ReplayFast.packedGroup 6 0x24ca147c1f5011a0dbc5ae8b670da62df401d820d1b260e0c5708209060e3c54599420d87920b32046c08d02cb0364507408d91fa07d42988b7d02ca023427884e30cc63aa42dc803b0d4a2b1c89d808309a60a720b2cea901b207d45be803b18d236946c98d95161a08245708c311cda19ec47789b92015036617b81f5007605941dc8e1301b208342898852841b2d741478d27158e083406c8b0d0b8a0dbc5b38aab16662d740fa8b7d13fa2dd451a862313710a3e0fa80d902ca0ee401d831901ae030c4d1820521d203cc11ac9430bbd083651e816483cf07d45be8beb007e23f206cc16500763cec39f8165112e2d4401d8f3b0e52384c1dc8b5d03ea2df45b3853103ce06c487987b50632035c46486d5134634ec1b480d883cf2d9c5ba889700763cec39483b916ba07d45be825d04222ccc86d833d046a23d45a1416595562d740fa8b7d00762b840b28b67043208342648b5116ea325c4b789731376172c2dc87b503ce2b1a106c16503ea2b920b2c73f166600ec40283c50ffe0df42f58b7515c22b1c1838b5d1a4e07d41048b0d16fa2aac4fe82ed041a214c47e816510da10640df836f026240246eb8f1506a6084c36b80e909ee15f20dfc6e70076023433185b9002a46d447884cf037d08ee60d8ed48437101428241f596ba08ec5b38b750e56086c009803b051e0cdc54686350ffe201442483c503e90cde009840e851f086c0098b5116662ac44b0423b895a086c01d8a3d0c6a23f437387a10e3e1d7c169823a843742ec0098a0f0e7e2d9c5ba801316a21ca45ae87451556129425781f5051e086c18d84bb225e268c06b8dfe851f2ccc009874515562dd42578b0d05da1294570873f16ce2d74369872916a21e0c3d487a719a23f2c4ba897102f2232c43789831316101c3e288730896164c253421b95c22c341c382190a0a47a43d641f595562b84586838716ea0bb45b3821916ba1b4c5a889fd158e349c14783070a4a0cc41ec81f50f1623144618c4f053a31ec4b68bad121a337c19b87091eb230b43ba84190982024c10d44bb8ffa1d1455584a515c212bc58683870e7e2d9c10c8b5d0da62dd4003836f002600ec59985ad141e0f145638d27060e2eec5c48330895f004c5a88b331a220f2c4b044a5971a42ec39f8b671666001c1b785ad095e1ff4586874515562d7400984a509722b1c25d8505088e20ba25dc013094a001c01d8f75047a1bbc70c81ad0b8512e6003831912ae12ec6358349097205cc23b8f7518a608f45d98aac8977255c3ed89011066076c11e44b98fb60c640038c6b069205cc6fc920f087a1e9c1558f770ec512be70984ad9666004c329448f8ef2041a241c169176511ae340867d08b720840d7c00706dd03de22d81af1042436407b41af88b6001c0d780f688b7116c26290d488b7001c0d78b4c82272c241c58adc81ab03540894457875e16f41189070801f1f3c185830d0dee003c845438f87360e3a210c7db0bb1044e1e38112883b0ed4818837687cb0c942ec43d380920f0403a83d301b50f7e81b85fb0d5e437a1e9cac117e50e6618188dc871f1cec0fb85108713106c19d8691066602d437b87cb09c619da1afc0f50cb50d7602483b506ba01847c784f1055a08a48188bd6855b09bc156827086bb13d42cd852a86970ed46c543238dde12e218ec03b09910c4e897848085fb129c2be42f7879a0b3601d8d52856b116c50242a98bee194214bc4ad05fd096e18d8bec80ff01fc03d831e849f135c45f8220823b06dc7f1811c841715dc07641a991de2bca03bc1a90f4e01da0f9c323056907760688a171fe5075601d831b051a1202079c03b078a201427a851d01e506a62a9848682e3017c38d414b863a05c209dc31917dd03de07b8b2e824304b430b40e598162ada06ec505089238bc34c40db81ae0f040248f0b20360482060c6e9029502863ef82f680ef11f441d4065849e2a0a00ac07b028e263c05080210182005418d83ed03422754781866900ee035c09d40158182036c0508021131e051c03d85b9000e037403280e50342289c1f68305143a13c400a413b943a283a072c14701820374003806501b6263c050802100fa16e431c8d2509be447c2408305143a00564108b6f21b62b1c5078209161a2b845ae834b06fe26e42ed88e3016a0cdc00a8d2681bb0374060c0a10b72151437680c11bd103764c790e1143a437a06dd0bb08ca02840a385b90a8a37a4718901d050a254a050c14701b63c0c00382ff0e96119406e828507be0ac423a80e501421f543af813b03d61c643f7413b81ba051c06d8f03050a275400382ff0e9611941ef80a10faa1d7c3c180e50806263c0ce84430c7616e405980cd000e283c7a88e268143051c06d898f05fe3c0c3a580dd033a16e470a80b3019a0282072c14701b62754781800705fe1d2c23280dd050a0f7c2188403131e11d40ce84430c7616e403288211c2a02cc05a80cd141e202440e89a51836209c3a9846b04ae243c6368aba81b7037417f85b90342067c31080db1bd103762dc82ff00fa0f4c0d08621028e0e6206dc14707f61d2c29e8aad0276018206cc37706ea084407240c7851a479a062cd630b92326a027c7cf132a2eb41c781870b9a35f426b403b809e00ec6ff803b0fca013c5a8903700ca1f8c41081a920120f945868c6d1372) (ReplayFast.packedGroup 6 0x33a111c1f7071102f619281cf017900d620d8035060e088a1afc5b112590d4e86b884686a30b740d0c1a10b1a3f2a19fc30714d50cf6145828507c63f2c29b8d2306c10cde23189d686571df4083426b8fd2212c13582630a521eac7e5431d81ae141a174c325189202f2171c20306860f9216dcc71094e0f4216bc6d3172e1a7a15bc1b506bd0a8e36183de849b03a42e441fd8d8621520bdc1fd0f8a326c2b684ec82af0c8416b82db09d20fe4241837a812b10141848397137226dc4df88e3133223dc4378c0f066a1fd41ee9135092e3a0424a824d02ae0adc0bd809518e507f63e282a30aaa041a004c009017215f40fe42d98dbe14d2165c7731672001c5af42a7864e416a140c9ab134a23bc60d882705010a3e1b6896a84db1d8c3af85530b0e3e42067c3250baa176427a80cf00c102f619280bc80370124136801b04563f2c08ec0cd023909e68d384bc84df1b4c64c82c7049d097e7ca801084bb0c645654245a0fa0dc210dc21f08960d5a087c7bd021e05f624a817d093507ee20f91c483eb040454541e78366126a0e8c1c1075610ac23082a6835b26fc43786b28117022c0084151894617642ed85650cea05ac5f440d981b21d820a2c28d0e1e199c37d41039fa6022e8f2810300262084094808b1c223f340a8866303a1022e50e80131042040c041850502520cb404587db0b7206b2045c129143a004c41081030106141481b81f5002604a441081030106141450e803b0642290470a911f0116208481b8987030a0512045c321065a30c4274818503ce176406680cf0c5a11d47e5808b195107d688f803b1c2a0c84520801310420cb433d814509d2079c2ec85d509a6033c31684f508ea01847e582e3050a0cfa0f3c63b1286198c529874b048a26920a2c809024e261c051836f084216b431d892314a5040e00988210836202401d8d930c6a3844820844f020620943c489f5028a40da0e8c821089e40dc40487f106de06142d68353004a07ea0a8c41b060e113c0a8802b13ea0cac4e44151889e197420981fa825300e46a440fb955209e4253409381260d6201cc5c502a2004c01c8fdb0b8a0544009803901f604a4282803b19de18d48208151002620847e986190bf22782094c5c502a2004c01c80fb1b4a33ba07dc0fb0b8a04a421d40fb82a20c7401d80fb0c6a41fc81b40fb82a2004c41085c5007203ec1b78647128e1aac0fa8fdb0db6074401181e683eb054400985c5007203ec1b7864703ea086c0f3cac303ce2c2210dc151002620842e280fb06de191c2d389470b12269460d89111cb61a1c76a8a1d0c2a1e0c3738cf283eb054400988210b8a00e407d836f004628f43238773059500e601d8c690071079e0a880131042294c4d588e3082217e439c8b2903ee2a6a0e8ca53134a306c4d6898500a60bb43b9850f16aa1bc422984510e6609e425387c50ef23a4a0c6c773136221bc29c418394e2009c54b4165983624444138823123a185430b81830ae2117a0a8d1d90d5d04c604a81510269018e5a5884900760ecc21c825d192a16347d6401182ca018c09880fb03ea2df45998011031a00e489d418d80c603ec0fa8b7d22e62b842828b21007636946348b0d0c6a2b1c202908282cb018c6ff401181f6004401c8bea8263018c5908165026236946fe41319666018c59090cb026205940fa8b7516fa0dbc5998b5d18260cf45b3413182ca018c5908131109a37f2098c21102ca0f2c03181f500722b1c5558b7d026236344a38b5d00761c3449a8b670a621b4c10c8ae106e60974221917d0a0905960fa8b7d02620dbc5998b7500c62c845ae89fd161a05944dc89b712ce25c42fc8a8d031a2d9c19e8989042213e40e88aab0072349c5638a5b0b9e0ba20e8c03b0e8a31a402483cd04de0ab45518f9a831b07d45be8131166605944dc8063164217e454688c7031a158c563873f161a07d45be80631b1a2dd44a38b2116ba27f401d8aab11fa44ec693841707261b9c570833107720c841088b9282cb2c340fa836f16fa018c4a3803b18b6388c76a882715c22bdc3c185312176110c26d8321093e1cfc373803902ca3f7c28486c110e2199c0dfc14307f50636031803b0c6a43320b2c03b0f060d4485d414b9552247427640c78452031a008cb3d0021022604481b281b3150c7e5408d8c1215f2031c08d02ca097c0314089878622c2031c063011a022467c81e68113018c5558b75161a0bb40b2808d11fa1cfc37381f504122b8406c8a8d15562c341cf8b3316fa00ec40283cf01120c6c0df81d502620b647938403120e1252044c74903ea08245708b0d16fa0364546803b0a0a06c43fc88ef13723abc2429021011219ec2dc8ea91e52052c068406382ca2ccc04680d9151a07d45be803b0e822ef459e8c3d158e2b841048b0d060e363c47688ef18f626e47579021011216e485d8063037e086a097cbc511a5038e27586f6811b2dd406c8a8d16ba07d45be8b67011a0dbc1478aab01c62ccc19e821915c2225c20640e3851e2aac0fa8b5d16fa2d9c0469009161a085c5ba82ed06de1cac369853101b22a344fe8337042a2ccc0e88a350d2a440451689bf0aaa038c2fe8597125e129c27b812f034e063219bcb7d16ce402410b8b7505da1cac298897312e226ec4c185cb04f22aa43e284a70eea3a4a02cc59700b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a40a9838c82071bb41fe876317f6287a02ec05d176d033e0088e5b0045027601d8a410636016c3c1803f04be004c04e84c91042033c1b78013201220843438c43063600fc12f810302ca0dfc7ed41658206004418d803f04be3d1c7ed410380761324008831b060a00fc12f8ab30206291454b8b03070234020a7c03b0086016c09b84f102e904de17f8cd311e102a63ee82ff09a20f5202dc05b01520bfc3ee912f050a0c943ae8b990a7605d403040cf84ae2bf2054d12f00b60a140678043026e0fec897832500b60a140bb80610aca176c02d828b01523f2c01d8043225e0174142813707f6250c1928a410d4a1c543168b4b029e1a840d1414f807612a42588802815300ec021912f00b601741b782850022203409b83fb02ee018431d8403064a290401f825f00fa02a405a86a5019a3f6c0e18307030102a619280a9016504de02d803b225e0c945208285027a028c0308645007644bc2408a4100df028c210405d85160a1400a88bb203a3f2c2c289771b620fdc18b405b808644bc01d805b00ba1f742d582fe80bb29044c3840080b7010c897803b00b6017452080a30801017602e912f064a1f7417f8a1f0ec9017602d804300de44bc656875f1d2e10bc3ee86ed014618b202dc05d00b601be2af876080b7010c02e8ed700b610bc656405da25e0f9202dd12f064a00ec02d88f11732176a02dc04300c22b6c373842100c619d2021c04307ea016c01d83f31482028c240803f033201740378421027a261c0a7882b002604dc33a414f80ba00fc02183f500760fcc520805b064a261c051819900de1d84053c547135e157c2ee405d8076010c1f9805b09021b44520898706de028c1f48443007e097c23381c510423f6c81b83071e29016e01d804307e629041fa8e150dde16e402e88de808700ec021805b014e38541468a150df6271c19b866681fb0a3416140a7807603f452083f10dda1d8c008803b01fa2904053832500b6010c221803f04be13442a08195104209a42ed863b016a14b41b7880d02ca2adc0a78687156a3aba0b2c80d02a103f601d832511e21b4417f80a700b6010c1b78443007e03f40098011101a05ac31d864102ca184a0b5c36f0022203400986d104be05ac05a80cd02a20394309416b86de00444068013064a097c05980e10c06278c6858fd282a3243c7e940fd814e00fc01d832511e21b9c368805b0086110c008806301fa0dbc410881301ee184c140864101ca301c7e940fd85fe0c9401f80cd02ca02cc0b8819d071e18a2031c0630021029e01d80fd014e128424e40fd866e00ec52086ed0a820fc43b140a7807e097c233804308ca0c9402d803b05fe23c41ff86d1050a029c05980a900c203f401d83cb099220140dd8625140502a619280fd0c8a0592053d00906de110c0668fdb0386152481b405b80760c6c520805b0856071450a80a70d49016e021836f0022203401d8443007e016c3ed85a3064a075450a8e9711221e0c836806f032611ec4108825136e24ac1618d170a5a156c36380f70c2a19045cf8a1280b700ec18d8a41007e38546e686a50166067402d806f0ec20a141f38ec680df2e3c729405b8eb6295c74b855f0aba1772021c03f0076001c2dc80151c2a016c244804305aa295c74b853d1c61016e2dc8337194a150c334901d0c7210bc142835107fe1f746cd4043807616e40088015000e110c01f882b0912394c02189d50c6e151447886e700b6018e0818fda80b7005418f4043800e208400888090c76198c68a81e9080620744d28c1b01ee209a01fc03b064204a401f80070b72208485d8a4109a638643318669203a261c0089161050a214c7e985030e9620241ff8e130886100c74b81c31fb638ec81b403f864200ec01f847700c60edc0378c5706ea02a41f68bb300b605a402140a9807e00ec23b832100c60edc1ba812918ae0c940098a4101521c5464889550bb1018e094826d064a054401f847700c6004c190803b02e205ac0bb838f1d92314c5d9840105a608f456583ec82d711dc190860b192205ac5d9837b05a608f4565829084db054401f847700260e0c136438f82ee11021c1c70f0dde0a345fd4151807e11dc031832104da0544897828d171e42ac629814482a304a401f803b064209b4520847700c6004c192816517b620e40a8426d943a00420b2c3250c55055e79585a48117127c5ec403f8022022c01f836f10422604281864100760ecc64a8461091a2084409812906420d3c1ec9037143a16b45208165134a2074201870f01523c72045c03f0a06214c70990410bfa40da01fc03f112e040c0458abd04da04a401d8a1d10721f6c19281d5225e271c0ab87b684db00ec1c1408b811600fe094803f1439022e1c7889701163f6c3b98d93004629441d68129007620e43ed832503aa09b40f9438f912e3e12094c1290021055e2398156815b136438b80ad06f50d7e014802b06750a561cb8a9e82bb07dc1c7833302ba15f204bc5c9061a0d7a049c0970125021e22480870922228c083829507b506b622481ad0d5a388a1f1c31b0fd60eac23b875119222ecc1ba43d1861a14d2177c1f7057505ee177817a879f1c1c38586dd0a010f0e19e875c87730e9c18c837286e31c3c556819b02d200721b6c7eb08fe21021b0c77d0221073e8978ef7050a250c067c325039e) (ReplayFast.packedGroup 6 0x9c031840504be111453e803f1b5d000e013825f00c60dfc0128505010e23bc04e800b000600e441080070c060dbc222805b048634ac03b8d8f0b5a0d64074806701262a1400886410ef6094405888a881270bdc02d406780b6291401c882100b6019c0128505004e097c2228063010e23bc6c780030c062a1c3b48010810f0274012850500722084003836f00c610144d58c15002100e6013825f00c60094282844500b6027400180770072242c4dc8e2f1fe2323c5228a7c8073000c0438039004e097c031837f0016009469588ef0a0a234c070840511c60cd405a805b000601dc6da858f137e0f344378c27034a047a01cc0630152009c12f837f004a141420288e3088a23bc0058d2b066a024c1af809d000600e443589b7137e21bc0b680cf14f6171432685af0dae381a067c02704be018c1bf80250a0a0274202886b137e21bc61381a511c623bc0058d2b11a6038419a80b500b60f3408f40a980b6000c01d8b2905a218d45414077804a141440c881508b5018e005805b013a00ec31a80e480b7000c301805b00c62c0a02dc00b0006180c02d80631579016e0128505004e000c301825f080a016c5258aec80b70094282803f921200dc00840279b26009a01cc815089238ea013c03b004e00fc79d802300b600e4003836f00223994008800301ee008c72d809d0c8200942828c51134a24444d58967103216b4321861706aa04cc03b830911521b7436f85350ef21dec16740778016278a01fc03f00b73f4c008403f807e02740058c0b013a00fc235802700ee016c2fe8a7080ef02740128505104239fc71c80dc80b700fc01380250a0a001c1b788190b5a016c542882f1505016e2fe809c807f002c04e80250a0a2adc53e8afd15362cbc2028e3d1216238c73d4027804e00e601285050006002c3df40278016027400180250a0a001c1b78a3d0022180c8c38641031a3e82005d0bb001600e4067400b8072009c012803b18d2002c1d68c83015201f43ed81f303c608cc3af807718a603e425c85528017009c01c803b18d2027400180250a0a0044407805b000e0dbc320800b0a6600fc4d59206807f097c04e80250a0a23bc077803f0bfa34c453c405b800603dc0128505101e016a054c03b18d2009c41c405b904200941f585731d1a016a01cc03901ae0f1401d88050006049401281550a3a23241a48d830bbd00e601180110072352a013c563002202a404e8003004a141457e8a7d19f638341be83ad10a6097c003802706dd02a62b180a9019f000c53d40a98152001c00188531c1902a6067825f01520094282836f1032158c04e80030022002c32080f300ce15cc9038183136221bc2fe8f6f14f103ce1b7809d0022190406780250a0a2064235856b1041033e05486e70ac600ec18c8a23097902a62b1809d0bfa055a04ec00301132d340318b46810f03dc008407d863200ec4d181dd1e01018e3b9801080bb242c4dc81590932319c55480888007000c094405b804a141412f830f1db2234c73882ea8007000c01ece5f0021000e01e803b18d200f400988210022009428280631b26365c522825f07d634ac1be8003148a00ec2dc8ea90cc642ec6ca810d01fd000e1b78eaf137226dc477800317a629ca01ec011004a016c01e86db00ba014c1c3839f04be070c18c80c317de035c6c182b101e6177a02ec5a5073e2a9a01ec0250a0a00444078013104200ec02e8cfb100a1b6c224803d104e19ec06f8184807b0044009882100ba33ec36d80250a0a01f45538b5916c61dfc40782170da627d42d2840b089200ec402872900b626e44db89bf11de25c44d388f710de175c3b68a1d240e125c01e836f0ab218ec0d3804d017a06ac46a81cb0f3209ec38283e109f604b203ec40b0892014c3b982ed16aa125437891c680bb017402d83ad078a2a9c012850500222c2420589f50026208412f83eb101e2cbc48288ed11de269c47b890b1372481c4cd849712ba3abc2ac815b010d0176009802500b60eb412f83c50a0a00444108e5b1fa2014c3b98f6f150606a4485405b80260094677404384ca0a6a01fca710bfa2a6a012c011143a04a402e8043004a0c9455685b9024e0dc41b785a300b6004401f814508e2345c41080f7101a1e0c29680a90c3500fe0218025064a2ab42dc8d170e1e05a400e807d135e1f6c07e807b00b600fc01d85df06820d0c40282a70e2631a411f406f8ee61a8a02ec043004a0c9455685b90e1e05a400e818f01fa0dc436386c9109a051474b855b1a2d009602d8783008600ec70a802500ba0bfc47880a3130e050c3738757171e0fe4037809d128610b456d8062813b18ec20188211bbe0724008406f80763854012805d00de23c202ec025008600ec52086ed07ee1d8c268805d1dae32ea02ec025007629041fb86ed0ec6134429d8e1500ba02744ff40a99dd6208a04ec025007629041fb86ed0ec6134418d85db016a02747aa40258076010c02d81371482053c01285db09e602a4030402580763854021805b026e01741b7814f14820c6c18284bf007e097c05a8f55013a004407b80cf101a040c142828b0eb201842a584f3052e175431d80251ec6008c0a889e2804b162c27c8783007600942f587110f6d0096410825f0b5a004440687f111b626e44db81c9128222a449582a5221e17cc30b86d9004a)) (q (ReplayFast.packedGroup 6 0x2fdc55587a900420d3c120807f1da2018c74b8033002d01fe217826310961f5c2b084e080cf0044804844700262e3c23d807f034605bc033407f800600441b7880d2012004c5bc8b8f0d360f7a03ec01106de203480480130f422d9c2238b8f08f62b840298003002240241b7880d15c2004c5bc807d171d016e001801106de2034804801316f2111c5c7847b06fa016c57087eb06ea01f607a814880b7000c02d8b7880ef00448048013088e2e3c23d83fb0272019e0308063800600441b7880d16f213bc27085bb2221014e001878316f21fac1ba837b06fa466a01ec00300220dbc406900900261e845b38b79041e1cc43c1861f12e6267401e4039802a004422387d906360c8401c82968077428c30f40398006004480480130f420dbc40c880d09c60a743d48021048200cc5c78b7909e219443008bcb04c6020400b4015800600441b7880d2012004c3d08b6716f2083c3988447171e11ec0bc87a70f0627f43e587c90eb226bc26e801507f20ff4305831b024e2b845638b33070a00f4852899d133e087410f89730c3e03141268e7711062f3c5904015800614ec009802100220dbc40690090f422d9c5bc820f0e622e3c0bc87a90f06111c3e587c7080610bc74b8b0d1da22b1c8098397202e42944cb899d133e084463d897310de0ccc0e6861f1902349c0fb8b3309fe005c1a7824e8027000c0089009088e005400986ed0ebe0a2c361803a8027000c009801500220dbc4068b79088e402417f8e3f0545004e001801106de20345bc8447002600fc37680a30fb6005480480390ec216140539110807f0f0c3af4015800600441b7880d16ba004c5bc89fd088e40243e587c90f8e3fd4570803f0faa1f7437686e7108a20f40488b67088611e423d84670e5a09dc7e58b0d155615a41c5801521fa087410f8997133a26544cf8973175a21bc1ac8063027a0fa41fa80a30ec214b429b806116660a4c3088bd300a603ac12684cd151a13b489084e508322b1a031c00300220dbc4069009088e3fd4570803f0faa21142218b7908ce2c341c587cb16ba1b9c5b3872d21fa26545d6835901c21bb43ee87db002602cc0318b331cda03341544063800600441b7880d007e1f545bc86ed0fb6004c06586a5151a1814328405b87160e145868ba9158d00fe001801106de20345bc83df000600441b7880d201200fc2238b79039e4442029c00306de20345bc872d13fa40243e5835706b2087c07580e9018a17ec5e5884b041e2c343c58084807f000c008875d088e1d7c145900908f63f2c29b854106a60dbc4068ff515c22de42338b0d0716160c2b483f10886004c19e852d16ba27f43e587c90f8e2ccc01e8997132a2eb41ab835917a6084407080eb151a2d4c0648b670166086c308821d049a0c9426684e70ca100f6001836f101a2de45c8820e80770dbc4068e2080730a2c1514031800620fc0fe8844804f000c75d81fd212d009621f897e8047000c71040158f960e2c5d890fc8027004489784468023001c0d88013002a261c14686ef0ebe004c00381b1002a261c17f81470282004468b862f0dde450475580611f9634b46e44015802600444454013800e00540138012802b000c00381b105fe00541ff8a15050a17044ad8492802b001c0138003002a001c0d882ff16f200ec586802307460e5c1c58a8d158e2b8401880390b821ada011c007007600540d8802508623a5c219853d0646008a01dc015000e06c4216842f0a7a2fd4011c0231b61009600a800703620bfc01284e90062170401c80b30c5a0f9c23a80d88073000c00381b1002a00c45bc9031029100c65fa8aad0a863bea012c015000e06c417f8209004a000c5bc91111d52437a012c0030cce2b1c5bc84030f9602d40b986c50c5a01ac030832307ce1ca4157875f0dce283400b8030802b001c0d882ff004a150c3aa875908023ebc7e580150006001c8a4802790122082012c0070362009431c8d170b810096001800703620bfc01287830cf60de46d8863b11ae0d441fd840307be26a2012c2850e960b743b187db034218e2009c007036215142df86370026008e0018b7911ae407488940138dda0f52008c0070362189c00989870dda1d7400381b10026261c3768627028e1eec00381b10026261c37686270282162c00840138c4e001c68b81b080231a142b283d500c1002e8a48003825200f40058003004a00447068cfb10920f241df8cee8023004400980888023000c00883b3004a0efc69583cb0792141455788208023000c01d8803109a140a005c00300761aac00583b3059a33ec5c6880500222084394803906de00fc011802700a500fe00885fd208100e600183b30076009428282cd19f62e3470b87bf0632201408a80df00fa01fc51c81f303b6128463540278022393c68c89b9136e1dcc3bd877912e224ac4f58b55145a08542358077004a14142d686410241002e235800300ee0094282825f00163d8c4108455104e26dc4d38003007617ac0088f630d5600943a290f90b6e1ed42018c1506dd002e005800304be0094282830f0d5601dc00880270072001c1b78f790b5a19047d089ab115217f471286d3150900e600880250a0a20840e180e709aa04ba013c003004a14147068cfb10921092005c20d000702740018afd012606e2001c05b05ee000c04e80250a0a) (q (ReplayFast.packedGroup 6 0x4b63438eaf1c4645b475b8af4824304b40904175920a2bd20b9c8130d0e1c020b8cb2d15a22cbc2278d4c82db0ba403040ef863234cc82485790e8603ba050c7d7064a028411481f282d708dc0f940c189e2030209bc363129d046e08d813682b71bac67b40f981aa1d0c02481c101f2356a09cc15b012102e60a88115200a04e409b819b017105968378d171f96044c092813680b73af4373912f0eba046c08b8115066e3f2c217805a82a31b9c3d1815082b738441c28fda81f33c3c0cf819d0f5e018408c80f91fd102e67e590330171055e36987891c55054e089813282a3046c3ae41238236048609081368197048c4ef86c8818b0e6c57640ad85621b1411a4093803e00740654053a1761fac7ed83190dce1e843af8053018a11f46558289015a2b2a029c1510f421b945c5805301261ac464f41518dce1e843af86e50fd60c641358ee30d86009c7e58ff50b0614bc7fe8ecf0e4e0aac1b28344829f1fa405d802681d70db47d586c2809f03ac027414d873a141401b8a8c82971fb437582371725051e2aa87c4828b26246648a348287043408f8136809b203402640018616000201fd12f007d03be1b380ee8283122c1e9401d8c1a007200fc60d003d04f63068546827318dc1b741378c620dba099c63306dd04be4c3836e825b14fc1b7412b8cd20dba094c14106dd049e0a3836e824b1a5c1b741218d260dba08fc66306dd046e2a1836e822f15141b741158a7a0dba089c5c106dd04362dc836e820700246c040fd8012301a000c0010d1503ee1c2833e8137204c0a5406b813601aa07cc4ab05c903de40980fa81e71fb408d408f875e08b2031c08f00c500f67e0803c80ff240c03f4007800e0f8a077c36b051d039e0a6841c81cb1fac11c40df90262aa2063c327018d03763a1845681b300ac1ca40cf86421c9203dc07b044d03261d38bc2818b1fb47ef402f88c600ba05dc6e70cf102e637382868167019401e40b1822601aa03bc8fb00ed01166c3804480fb396403e40a5814a018a054c7eb20a1028e02487430145029e31c836e814708c42de83b1055a3a8c699409f8e621c1a04ec815104d000e00182f480af000c02b4093800606f2048c003216d02260018bae810f000c1eb40858006214203fc00313f101f60018b0a80ef000c56f406b80062dca033c003109d018e0018b7880a7000c42a404580062c7a01ec00316b500ee0018b8480730a84178401780062de457b8b5d03ca2aaa00ac6c304cd004e190811709450046001861c8013202c008836f2012111c4068013171e11ec00a800916b900563ea87db0dde1bb40a181368013000c01c801106de203480480130f422d9c5bc820f0e62111c5c7847b02f21e0c4fe87cb0f921f1c00a874700121c3c02d803b161a014c3ef831b064200f4563851715c2265c4ce899f214a09244b9821d043e018c3ac83fd024e065c09c818f1666093400b8e77013e2c8405a80451455018e001801106de2034223800900a640240098b8f08f61c3c02d803916f20a5c278911080a70044223900900262e3c23d870f00b600e4029403b8022111c8048013171e11ec004870f0076016e17f81be807700240089009002600e42238b8f08f600ec029c3f9050a1d6403b403b80220dbc406900900262e3c3ec8263004500260018039002a00ec02980112012004c3d0836f101a2d9c5bc820f0e622e3c0bc878313fa111c3e38b3300c62c345c890a50492265c4ce821f09fe26144b980c5094e00245638e970a9617ec02d4009800622cc01d80112012004c107836f101a2de45c8899718f6014c3d08b6708061d1c121873113fa1f2c66f8295001201aa031c00300220dbc4069009002600ec02984030f421d1c121820f16ce2e3c0bc878316f227f4223848d085e10ac2a58ac700c61cc43e587f5214a01ac69e899d043e02e40fc898512e605ea02dcc79043e08743e587c90f8e005c12684ff09fa10fc253891b126622cc2cb829f0afa078409584eb0176027a029c01106de20342238ae1064201f201dc0030022402400987a10e8e111c5c7847b06de203401d8ae106421fac790819700b500ee001807f16f100e6001801106de203480480130f422d9c5bc820f0e62111c5c7847b0f0613e430f8973133a00f401c803b00b6065c042403b800600441b7880d2012004c3d08b6716f2083c398878309f200ea01ec00300220dbc406900900261e845b38b79041e1cc4223831b06422b1c57083850fe900e60089009088e004c5c7847b06de20343d08b6709f20fec0cb818f00a62b8401e800316f20df41c5838507222c345638a8d096e212c8719112802b0044804844700262e3c23d801505fe00e438781be8073000c00a80390022111c17f836f101a402400987a116ce2e3c23d8b7900ce02160298ae100ff0e2c1c28b0d08562b1a033c0150022111c17f900900261e9c5c7807d00ce050c09c8d1706a626bc2ad852080cf0044223900900262e3c23d8aad0122018e001801106de203480480130f422d9c5bc820f0e622e3c0bc878313fa2ccc85180168073000c008844705fe0dbc406900900262de45c790ab051a3f8c0a44017862a031200ac01106de203422380150ec60f5401c807707de01f40338023000600441b7880d16f21f1c80480130f422d9c3c1820f088e2e3c00a819f0322) (ReplayFast.packedGroup 6 0x2972016c3df00062dd40128fdb03aa1fd44cb8c79134e31ec50e845d154e088c58440298b5a2cca012c02520ee00a40388b82805300a401f8035004a3f6c0ea90bb00e2016c0328aef006e26dc016406583aa047c0868094805b002408f810d0f72209404a8e7d005a20da02dc0712176075401a811f007e04347ed87f5132e00dc02d4029801200fc01a80251fb6075402b80830fea265c4ca89a718361dec03290bb00e22d1c57781031ee600245a387f5132a306c0ce82ff218e2474413849f088604bc1fd84030ede19547bd8179005101c60128773007d019601f81d5006a04340128fdb023e42ec041877300b70254577403f96664374004803f03aa00d408f802516ba2e444ca8bad1836265c47b8c7b021a3f6c599868d21721d2402d8b0d1296257403988d5012a00245868af722de01c202dc1d50dce1d0c08f810d01ba038c736805b22e500fe0ea8035023e00945ae810d22721d9c0dd802916dd00d61ef8025007e02dc3b9806500122c0c4f580251fb61be45948687013606440cb8ad714161a9c22789bf11c621bc01a409b80121a1c4cb8995134e306c5ea877b0d1a123c04d4065804a02dc3b9803f0e86038c03240b7807e00945ae8b91132a306c06f8b6f0dce02dc5998ed51d5e1e0c1808208816f00240ea802516ba2e444ca8c1b01be2dbc3738bad132e029412c803f0e863f6c2e2848d01c62a3406e8ae1060e0ad457884d7094e00244958c7b18f227f42be8929017e02dc76086f50b6624b206fceb7166500fe00480251fb6015c04187f504b2265c4ca899f134e306c43780df17aa1dec3b98aa1007e371c2c48b03221e05f4325894b1ef500fe0048aef0fea265c4d3877b17aa26545d68c1b133a261412c86ab2176002437389eb0ef23af407681071262165c5a784a702f22bc43d28fcb15ae3e6401f85371e95037e004802500ae1fd44ca8c1b132e31ec12c8fdb0df227f45ae8aab01f2252c06f84d7094e22fc0ae87d1060e06a207ccb5d004a015c3fa899718f23f6c693892b18f6020c0ea85c5016f00244fe86ab0eea1ddc21381370f9e1f4400786f70986042a012cb77004a0f7a04ac1bb00530544508402583aa00a408f80b7161227d45ba80f9021a3f6c37c8b2f21761d2401281bb03722b742ec80b50cb900960048b7515ea060401b809514b2319c484895d037a009207ccb59016e3f6c0ea800316ea2a9c58487f503ee265c63c89a718f60e2200bc017161902de05b80291fb60f7c5ba81d5023e043407c8997006e03ec57a40b7816e2d6207dc05b143902de1ef81d50052047c0868b7519ce1db45b5805b80b63af43d28125023500a65ac8b7701f602dc3fa80291fb600245848b2f13e616b4343819715ba1bcc49340fb816e00a41ef80f98fea1ca40c880e383aa0f1c06a8d5b009203e411780f506ba3f2a05bcb7500523f6c4cb8999006e02dc4fa8af51612183c2218d051a8e0ed44f940b796ea3f6c01483df132e00dc57a8ec303aa27cc1e380f880532d645bb8fdb03aa17140b08b75000600243be877f0df21fd44cb8995133e266463c89a718f624ac01b8c1b10de2f540148303020e03b446e88af1142038c20d860f01fa037c228864109da1a2460e857101f63d740d980b7026a186c2d68a9a81f700240fb8cc3066604c43e8861a81c700243bf877d0fea265c4d38bd5059e246418188dd118226545d68c1b133a313c63c8a9701c603ec0ee413793fa057c09b41619fb61be40ea85c5091a000c3fa8161132e26744ca8c7918f6313c60d8bad00522dd40e48aa703bb00243bf87f5132e269c5ea877d0606237417982cf12322304083876d132a2eb460d899d189e31e40fb80e304a634f45788213103613b42d986890c0d0586004834f091a3f6c37c81d50b8a1fd44cb899d132a31e44d38c7b189e306c0148b7517aa1dfc3be8303059e230446e8919154e038e0fb82bb05e6094c112800d0db2038a085c10b0c29057e0af8161067504de09b866083ab472404841cf80122fc20a6c00905ad039e1be8139018a0e743f68ec301ba16f411881ab0dd61ba479780e708862a34547814d15121e1c6d441cd80121e6c8aa40018bfe000432b41cb801215bc7ab89a70efe1df401b892b0d0e2f5475780ed0d3e17bc27b84c71fb1072600480fb05de2a4a0e2c05514f502be32789b3015d049e2348990814f045c053411b823604cc0938fca833b04340ce41bf95ba2b0c5b183071bd900b614c80dd20ea23cc210402b940e0b644964029805a00a40158f09139901c6184840500e2303a0dec2bd22d506ee09381250265007600e8aac80fb3c8c03e83a11d2106e63f680fe83630b9c15c841900b106ae37387ed0e8608c42de8b92828f02041388273040e3a3a02cc14700b106a61c981f7132e26742b78c4f044a0cc20d0cb91132e31ec253815d049e06840e6419b8bda066a094c12900c1016602c87c4834f29947e54025804a1e720d2c06d09ad068e18583d0834310642be419d822e03020cdc56f012d060e0c18a78832f0ed4051419193e62e44059418f88ea068a0c6c3970db5061681f80b30e6e27ca0c1ca7d14ee2b64547418196ee112457a417b98c62dda0bbcb771d5e2cba0b9cb0f151e2b8c57c87f9166905c60b9817115f904b60968b0715fa3adc584412d825a2cb45978f2d15d1)))) (q (q (ReplayFast.packedGroup 6 0x1fcc1c2837d001a1184002867b0f5e10bc7f480be800b000409c846115860e7454483df03aa2cbc08f8299021a0adc5b18b590da61fcc0478005137226dc4b8809e800b047c08680570116006c09180050f06069a04fcb2f0da61db40148b6b0bc6048c64d809f1f961e0c84682be811f07541ef811f021a356c0708049038204e43e880c7127e26dc2f9805709f2048c400808f017d031e19781d5023e043463c82470ded00365bb8b6316b21b4c0ea85c515860f7c282850d061200dc4b789b722023d5c04e84d71232031c00681f1067223945f08e630ded031e08f810d04862d8c137824f09f205ec4008123011e018204ec68f08b2027205fc1291e9502ee8b780b79d5e2cca04fc4e91f9604940db80f5031d026e217806104fa033a04cc105138900163768004812f118466e40098012055a04ac00917a90176004805c81170024045408780121a32041c00914d50206004894a80f700242d440738012127a038c009240d01960048a0a80c700247a4405b8012236202bc00917b100e60048c1c806b00240c440338012319a016c0090be100ae00488a880530024496401b8012208a00bc00907b9004e3bf832a8003002400d800113d62d7455e8b5516b200ec5ca8997133a267c4d38c7b12e621bc3bd8013035e1de45ea82cf06c6041c45880170d560064581910f021e2ca42d68a2d03463084199802b01b24044176817d03cd006600b80130032009633590ba8033002400981af00022d7455e801b16aa2d645ca8997002e2ca42d6884b13d6269c3bd803b0ef22f541678995175a075456b82df1842173455081190165005e0008b82802700240008b5d157a006c5aa8b59172a265c01b8aef134e1dec4cf886f132a306c63d803b13d607542e28b5f0de21da44118b570cf6004c5a38017160616244a5863b0ef2009408681430222046c099811703f6057c0978dc703da1bbc03d401780122d545ac803b16be1bc40098b4716ba2e544ca8c1b104619ec3b48b57183e110c4cb803715de2ca451a810d023e050c08d8117022a0a2c00c40138012307c5ae8b95132a306c411818b132e269c3bd899d12e627ac7b685fb02061de47bd82cf058a24841e74005819a1082000c3df0012006c0ea8001035e3f6c758872d000a1fd44cb8c79134e31ec65f801317aa1dcc3bf8b09009a23043be82cf002e015c59740178e5a088a009c01b00023f6c758872d000a1fd44cb8c79133a313c009800904861cb43fa899718f22c345ba8777197e267c437899d12e6261436981af0d562ccc2d68c09125a42ec2b78af7060a0c1c57087eb08ee005c36180311aca2e3c04f861f02f213fc0d88034802f11dc3f58fff1c7d004e5ba8b0d1fb607545558d27002e0cc40e390bb042208642718ae10fd603ac23b83211eea004c1bd808701ea177c5c786b91089001600d8eb10e5a026400280011096006c0d790bb01d600a42d68eca805300243b981be800b000400d8eb11fb6212c0168b75035e00a4002402d860e2b8407590ba800b00243698b9a8003006c0ea8005048600cc01d8fdb0fea265c63c8cbf1f1a1dcc5bb80391fa63e342e2803b0fea265c4ca893d183626744b9802d021a047c000401985fe0062000c00900761fd44cb80370a0a31e465f876d0ee62dac63d90370002108c562876f1c22057c0f689f3018e070432d9031022e1bb40908164800300243fa89970efa1b4c3bf8995127a306c4ce897318f6053407682cf000224b47ec84fd034500b6004803b0da62e5c63c8cbf005a3bf202bc0090e5a1fd44ce8973132e1b4c2d6856f125a0c1c0d184fd1a6e0b1c110403980121cb43fa8995183626744b981cd0efa1dfc4cf886f00ae3a942298f49073200e202bc0090e5a1b4c5cb81cd029a01cc20f88dd22d21dba01fc0090e5a1fd44ca8c1b133a25cc01f84150aad00fe004877f0e5a1b4c5cb877d0d3e167475a4033803600cc563403580121cb43fa8995175a26744b989970da6025c69b826f060e04fc496403380122d9c39686d30fea265460d8b7d133a25cc0e6899713fa2ccc5ba85311312307c60e818b0335001600288e703aa006c81280051fb601e44cb8f8d0ee62a9c4ca893d183626744b9903700121b4c5cb8c79197e00b4086811f03ee092a016c0090da616b4496830d0395009600487f5132a306c07b80ed083e155a002c00900362d9c3698b7d1a4e2aac56389fd204a01e44cb899d132a31e44b98c1b14b607345cb8b75000a14c47dc8c1f192e2fdc60e84c1031619940d0845e80370f7c00d8b5d004a1fa47ed81d5005a117437387a1221e00cc01a87f50e5202cc0ad871d01fe0124284811c806b2d7422e8fdb132e00dc0118aee80672c0c5ac8b5d00ae2a843fa8109133e2bbc4378e450886009e75e8026805b440c00dc02d0ee6006a011c7e90e8603fc23d814e8037008c0168b91132a2eb44ce8c4f004a00d40ea90bb08ba1b9c3d0875f006602043f4874306022ee4284850b00361c7c1088062806b3f6c5558d270ece2dbc22e86e70f422c3400b833104222d4c285819514ca009a016c3df005a2dd401281d5006a1ca43f481af143a1b9422e86e70f4202ec07f8167029e1c7436181930a121ebc09e403580123f6c0d787f5132e31ec01b876d16d62bd422e87a11612106c5978edf0b5a3af449686c3060e) (q (ReplayFast.packedGroup 6 0x5da00ac00f00220fac0c2899518362eb40c1817702e617fc4f0801480370004008800f021a006c001803d0fea265c4ca89a7175a01c431d8f0b006d006e0008019033a00440078141030a265c4ca89a718362eb403881730c7601ec3c183df0e86009400d4011943a0044021800f0032013c00187f5132e26544d38c1b004201c2008c0111439004e0098af48023010c02580108027003c5bb8b5916122cbc0c08012809f00041d481aa8097000400c81510dce010c18c87ed001e0eac0cb89910b8e3ebc69c8997090e269c07a819900e20ddc31d823702a5010e00780190086012c00187f5132a306c027812d20d5013e00c800f0096000c3fa8997134e01c431d801b046e1bac3f6802b00020c641d58373170e0dda025c00107521d0c07790eb068e360c17140438032043450e825d0001003e0008019001e007402a804308ba2872021c9f300de1aba01fc0010e861fa437387a11772056c2848278803b0014029400f943a00fc0078010802b076489b400f802a010c01f800f00061fd44ca8bad122e27cc89b801d03b20264469400f800200643a183df00961f7c3ec91a70cde014428480c1145e003c21a82fb0eb20aca025c0010e860eec37385911b9e01a433684f50b3e0ba400785670456077c0ad4015807e012c008400d9836005404e800d010e0b6c6ac404b80020064373810d033a469c3f0804b07be46dc08f80bd050608143af871903d5012e08686e700be04ac05c4043807e010c008404180020e9c18c87ed02a211a406483b904fe3ae411b8fcb022601040cf80a68087000400c86e701ba012c1d383df009e015c00d9129128619b406885d3086a381428485230d7a1afc02140578fda05aa027c001074e0c640a5801b225203442e985090a4d00fe000801900aa0ef403a8319024e00fc50e80190b8e01fc0a88e751f8a1dcc0ec8b5e807f00041de8319024e142c3f68ba700ea16dc06184351a0603cc50e40358002250c18e8060804b000437391a70456056c10187d700d207ac14191b680431a0c3238b2315ce2b64588401980420524010800b00020f7c00c802116ce00940aa8141006a01e4061813b132e07b46fc8c79038e138c056403580020b040444021804200640d7803b006a1fd44cb89a700e2191c6a4403587be006401280350ee602ca01ac0211a0d0096000805500ea0802010c02500761fd44cb89a7132a2eb4010803d006a00de3b98174806b000401d803d00e218ec06d87730cbd0086012803b0fea265c4d380710c760064010802b93e631942ff8e5a8043000400d8021234e030c78580db075624040ed80e5138e2872012c01907be009401a8e6500320f7c012803b0fea00d44cb8fc5035e31e465f802b08de42ea015c0010fb201a43b9859115ae2ca4550830f005500d6000805513e500be00080d706d244a2015c5ad001100764e881d915b9004e20587f519ea004c4ca801d035a306c3bf8eaf06c10076224806280330064005801916ba2d9c3968b3316fa1fd44ca8c1b003a14c476a401d800200641ef8b33021a047c78580aa802b0054568401b817a000200cc019165242b400c801b00762d7c5aa8b290d0e1bc401c401b8002006408683df023e3c2c05940199f1a239c28287731cea000439687f5132e31e465f803f0ee604341ef811f1e1627ca00ac455061e306c5d68db5010600cc01a888e8027102c3fa8cf5132a267c0318659183621bc3bf8e2314b2073c1058494801f00041038203128605b2002c32d000302447ed8005031a0002002c091000a003c13583de801f00140078ac701ce0062007ccf10032039c002400d8bfe2a22004c219132e26540c38029175a1e2c027835a800b00145638009151a0e740004009800a2b1c006800516ea07541ef8ac700022ccc0048139004a14c45be801516ba0f1c5b3873113fa0354007896f136e187c2f3801a801f1b4c09c81d50b8a31e4014832f21761dd400e800f09fa0512004c00515ee001459983c707be07040ea8001027200244258b9d1c860bec009400996ce2d743698ac706122dd42988b7d002a002470385e712de262200acb5d16ce178c2f089891992006a002c0151cca001200acfdb000a000409c83df002a009448f4015800a1cc400080c5073a00bc00a87730f1204e423083df0d560754820903713d63b5434385ad137226dc4dd8941134e26146ad80490ef6025407085f309f213fc4008059085e0b8474c401587be001400081390056031448f884b0fd611b400a82630c7a0be4057401d823e043400e81231be201a404d402f800204e401b839d018a00141be87690ee60f7c0ea8a8316ae043408f81c1003a00bc6f88069017d00de00282cb005700041cd800502720d3c3c487311f8a40dc01b896f136e006c3d8809d010e179c385870503ae093a00ec1bb02463f2a009c6c317a100165618005001b0314000400587be000409c802507be000409c8ac3073a2a240ea8b2f01aa07041a582b71ab601245b18b590da61fcc4fa8b77000a16b40068fc508c20074014832f002500762d6868701c224fc4db85f3011613e438a8801003e3d2a009c1d50b8a31e43be8a1d001e12fc00e9030801b16b434386d3061238a478a802b0f3216844d58095002500165bb83df158600041ce8a89038204e40ea8b2f069602d406a82b70092) (ReplayFast.packedGroup 5 0x1c34380250fea00d401c89950f06306c897805b003a00da024c3df002e4722022c3df001a00bc020800781e23522000c0070001010e0a0800080830b04000403f8276000201ec1ef000100160028428806f268c000403581ae0002019c00503fd00be18d8000804310cc000401d8756000200bc001023e043478540158002030c09d82b1086600d2009c00d002e004c00083bd085606bc5d4846704b624040b1834d0966034c0da80928027004c000800d002e074402a40138002005c0068c1100ce071400083bd0856118425a8163012d003600a802b002a004c0068b0d07462a3200ac013001a005403e8001002a003400989f1063200741be80d7018604ec4d182051a06360c21e80a901ca47541ef86c3195100760068013003a008403e402996120e845534025801e1b6c1d08254804300040068013003a27c4122813b01860ac421e816f1b06035c042837d19c2177c28d86cf07bd00760068013002a1b6c1d181c2803302c403b873704c100560068013002a1b6c1c58e10802b4724000831905820f7a009d1c9002a003400c801320820e9412a4019802a00042db8437086a00d41ef40158002006400680750029006600b81c303ea000400683df06320df40508dcf0b22017c028401780ea000200ace110722070a009caab074a2a32008cb0d07162b82007cb0d07422aaa006c00d16ba2dd45c8899f10de26545d6899715ee0064007801d15c20c3c0d789fd166616b4014832900222aac0098b0d1d9a31bc72280e908120232009c00100aa11743294011807e002a007c00d16ea2df45ae8b91132a306c007801122e602da008c00d0016000400c87ed001e00345ba8b5d1722265460d8b7d01be2dbc0278b3301763abc2218c33077200bc055400f801a2dd45ae8b91132a2eb460d8b7d15ee003c5708db511a617a4599400f801a2dd45ae8b9116fa265460d90b915ee31c44cf886f13fa00640278aab001e2c348b78e2305da00cc24c815902fe0bf2007cb75217200041d3831900820544093400d943a00340d7800f0022004c00d8997134e01fc03886470d0601145678ae703a62c72009c011001a00643d086e7001e00fc001803d0fea265c4d388f700e23f1440d87730ebe431456e8275061e005a008c0050032014c006ca1d001e005400d8997132a269c60d807100420054007801b00fe00440068003007a1dcc009401b8fea39d40228b91208d00367e280150022003c0428019132e26544d38bad00fe01c431d83df0d56006c0068172803700043a186e700920f040a380cb0ebe06dc3d240158002003c00883eb003600540a08003007a1fd44ca8c1b0ee6))) (q (ReplayFast.packedGroup 4 0x2400780370fea0c8c4ca878304762cca004c00d005e01041ef4007802e0f7a001c01f002a002402480070026003400190bb0032008c00d8e75122e1dcc4ca8c1b0049007e0048007002600740518002802b00241ef800d005e01040014009801a001c00f8773002a2ca485d8917001200c200ac029002a00c62fb8d488053396c00f4015802a007c024800707be1aac0098101001a00bc01a804113e21fd44ca8999183605c437380290d0e3b540398783064a15fa014cafd15362b4404082ed089e0172012cb290d0e019200ac015003e1dcc8238d48803f012400383df002600340178b09165e39d402080290fea265460d801515ba19245bb90bb00131fa401786e70f420c4a003c03b000d0006017801d217611dc3f58375007a2e3c8978031206213a40008169003d001e006802f217601140038009003a3dd423b87eb06ea00f45c7912f19ae1bb48184009800e207c0248045002604044f88079132e26744ca899f189e25cc5d6886f183200943b9877b1b8e2c0c5948ad716aa2a842d68cc1043200240238253062221d445a8032804b30644d390bb0e922d645848aa716c62b74597806b0efe1df4026802d0da608644be87090aea13f43cf806d057a0b240ac82ce802b0f7c00a800c800f012402290bb002600340179037122e) (q (ReplayFast.packedGroup 2 0x1fd44cf886f132a2eb44ce8973132e2d745708b75161a27f400690bb0eea1ddc00284430412112c226802716ce1b4c10c8cd119322ccc3c584fd034a00b2002c01300062c345ba82ed13fa00341ec8e4502b20012003c0030086002a000c0032176002c006801d0006004c0178035007e0084003800116fa) (ReplayFast.packedGroup 0 0x48800300020522001c02b0003000c0528003000e2aac00980010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458922 : (runProg 6 (evenMask 217) (s2458922,get4 s2458922 0) p2458922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h100 h107 h114 h120 h122 h125 h126
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458922 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3100 u122 122),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z872,Z3937,Z872,Z872⟩,(R Z1480 u125 125),(R u44 Z2235 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3378,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z4024,Z1035,Z1035⟩,Z1581,Z2388⟩,⟨⟨Z527,Z3602,Z527,Z527⟩,⟨(R Z1214 u120 120),Z4094,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R Z1768 u36 36),Z2607⟩,⟨⟨(R u7 Z697 7),Z3826,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1377,(R u71 Z1994 71),(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3231,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,(R Z3960 u107 107),Z919,Z919⟩,Z1499,Z2306⟩,⟨⟨(R u65 Z396 65),Z3441,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),(R Z4041 u114 114),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1617,(R Z2429 u107 107)⟩,⟨⟨(R Z577 u108 108),Z3645,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1255 121),(R Z4121 u126 126),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R (R u100 Z1846 100) u108 108),Z2643⟩,⟨⟨(R u71 Z732 71),Z3866,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1393,(R Z2061 u120 120),Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3260 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z3978,Z950,Z950⟩,(R Z1533 u126 126),Z2332⟩,⟨⟨Z437,Z3505,Z437,Z437⟩,⟨(R u7 Z1124 7),Z4058,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1644 1),Z2477⟩,⟨⟨Z616,Z3719,Z616,Z616⟩,⟨Z1307,Z4137,Z1307,Z1307⟩,Z1890,Z2682⟩,⟨⟨Z784,Z3896,Z784,Z784⟩,Z1415,(R u121 Z2109 121),(R u54 Z2871 54)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3323,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z985,(R Z4002 u114 114),Z985,Z985⟩,Z1561,Z2355⟩,⟨⟨Z474,Z3564,Z474,Z474⟩,⟨Z1163,(R Z4075 u126 126),Z1163,Z1163⟩,Z1687,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z653 6),Z3773,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1349,Z4153,Z1349,Z1349⟩,(R u70 Z1944 70),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u65 Z828 65),(R Z3919 u107 107),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1452,(R u44 Z2171 44),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3106 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,Z3944,Z892,Z892⟩,Z1484,(R u44 (R Z2247 u36 36) 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3385,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,(R Z4028 u120 120),Z1043,Z1043⟩,Z1585,Z2396⟩,⟨⟨(R u44 Z540 44),Z3615,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1223 57),(R Z4098 u120 120),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1775 100),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z704 7),Z3833,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1381,(R u71 Z2002 71),Z2811⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3235 u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z926,(R Z3965 u114 114),Z926,Z926⟩,Z1506,Z2313⟩,⟨⟨(R u65 Z405 65),Z3456,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4045,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1625,(R Z2434 u107 107)⟩,⟨⟨Z584,Z3670,Z584,Z584⟩,⟨(R u121 Z1261 121),(R (R Z4125 u107 107) u114 114),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R (R u100 Z1850 100) u108 108),Z2647⟩,⟨⟨Z749,Z3875,Z749,Z749⟩,Z1403,(R u57 Z2072 57),Z2847⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3297,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z956,Z3983,Z956,Z956⟩,Z1538,Z2336⟩,⟨⟨Z448,Z3512,Z448,Z448⟩,⟨(R u7 Z1130 7),Z4062,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1656 1),(R Z2484 u108 108)⟩,⟨⟨Z625,Z3735,Z625,Z625⟩,⟨(R Z1319 u122 122),Z4141,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1901 u69 69),Z2700⟩,⟨⟨Z791,Z3905,Z791,Z791⟩,Z1419,Z2124,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3331,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z998,(R Z4008 u120 120),Z998,Z998⟩,Z1565,Z2360⟩,⟨⟨Z490,Z3570,Z490,Z490⟩,⟨Z1174,(R Z4080 u107 107),Z1174,Z1174⟩,Z1710,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z667 70),Z3780,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1356,Z4157,Z1356,Z1356⟩,Z1958,(R u54 Z2755 54)⟩,⟨⟨(R u65 Z835 65),Z3924,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1457,(R u44 Z2177 44),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3116 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3949,Z898,Z898⟩,Z1488,Z2283⟩,⟨⟨Z368,Z3403,Z368,Z368⟩,⟨(R Z1053 u69 69),Z4032,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1601,Z2404⟩,⟨⟨Z548,Z3620,Z548,Z548⟩,⟨(R u57 Z1231 57),(R Z4113 u107 107),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1829 100),Z2626⟩,⟨⟨(R u71 Z717 71),Z3841,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1385,Z2011,Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3245,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z933,Z3970,Z933,Z933⟩,Z1512,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z412 65),Z3472,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1100 70),Z4049,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1629,(R u44 Z2446 44)⟩,⟨⟨Z596,Z3690,Z596,Z596⟩,⟨Z1274,(R Z4129 u107 107),Z1274,Z1274⟩,Z1863,Z2652⟩,⟨⟨Z760,Z3879,Z760,Z760⟩,Z1407,(R u57 Z2080 57),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3312 u120 120) u126 126),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z972,Z3987,Z972,Z972⟩,Z1543,Z2341⟩,⟨⟨Z457,Z3521,Z457,Z457⟩,⟨(R u71 Z1146 71),(R Z4067 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1673 65),Z2488⟩,⟨⟨(R u6 Z638 6),Z3749,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1328,(R Z4145 u126 126),Z1328,Z1328⟩,(R u54 (R u6 Z1915 6) 54),Z2712⟩,⟨⟨(R u1 Z802 1),Z3909,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1423,(R Z2142 u58 58),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3341,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z4015,Z1002,Z1002⟩,Z1570,(R Z2376 u126 126)⟩,⟨⟨Z501,Z3577,Z501,Z501⟩,⟨Z1186,Z4084,Z1186,Z1186⟩,(R u100 Z1721 100),(R Z2537 u114 114)⟩,⟨⟨(R u70 Z674 70),Z3787,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1369,Z4161,Z1369,Z1369⟩,(R u7 Z1974 7),(R u54 Z2762 54)⟩,⟨⟨Z854,Z3928,Z854,Z854⟩,Z1465,Z2185,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3124 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z3954,Z907,Z907⟩,Z1493,Z2301⟩,⟨⟨(R u1 Z377 1),Z3415,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4037,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R Z1612 u64 64),Z2416⟩,⟨⟨Z567,Z3635,Z567,Z567⟩,⟨(R u121 Z1246 121),Z4117,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1837 100),Z2638⟩,⟨⟨(R u71 Z726 71),Z3860,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1389,(R Z2034 u36 36),Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3255,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z3974,Z942,Z942⟩,(R Z1529 u126 126),(R Z2328 u125 125)⟩,⟨⟨Z427,Z3495,Z427,Z427⟩,⟨(R u7 Z1116 7),Z4054,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1637,Z2464⟩,⟨⟨Z609,Z3708,Z609,Z609⟩,⟨(R Z1294 u58 58),(R Z4133 u114 114),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1883,Z2660⟩,⟨⟨Z775,Z3883,Z775,Z775⟩,Z1411,(R u121 Z2096 121),(R u54 Z2860 54)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3318,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z976,Z3997,Z976,Z976⟩,Z1550,Z2346⟩,⟨⟨Z466,Z3546,Z466,Z466⟩,⟨(R u71 Z1153 71),Z4071,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1681 65),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z647 6),Z3762,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1345 u59 59),(R (R Z4149 u114 114) u120 120),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u54 (R u6 Z1925 6) 54),Z2742⟩,⟨⟨(R u1 Z811 1),Z3913,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1428,(R (R Z2166 u108 108) u122 122),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3372,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1009,Z4019,Z1009,Z1009⟩,Z1575,(R Z2381 u126 126)⟩,⟨⟨(R Z522 u107 107),Z3593,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1194,Z4089,Z1194,Z1194⟩,Z1746,Z2594⟩,⟨⟨Z686,Z3817,Z686,Z686⟩,⟨Z1373,(R Z4165 u126 126),Z1373,Z1373⟩,Z1979,(R u54 Z2767 54)⟩,⟨⟨Z863,Z3933,Z863,Z863⟩,(R Z1476 u125 125),(R u44 Z2227 44),Z3085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3101 u108 108) u122 122),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,Z3938,Z873,Z873⟩,Z1481,(R u44 Z2236 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3380,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,(R Z4025 u114 114),Z1037,Z1037⟩,Z1582,Z2390⟩,⟨⟨Z528,Z3610,Z528,Z528⟩,⟨(R Z1215 u120 120),(R Z4095 u114 114),(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R Z1769 u36 36),Z2610⟩,⟨⟨(R u7 Z700 7),Z3828,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1378,(R u71 Z1997 71),Z2806⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3232 u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z3961,Z921,Z921⟩,Z1500,Z2307⟩,⟨⟨(R u65 Z399 65),Z3443,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4042,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1619,(R Z2430 u107 107)⟩,⟨⟨(R Z578 u108 108),Z3651,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1257 121),Z4122,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R (R u100 Z1847 100) u108 108),Z2644⟩,⟨⟨Z735,Z3868,Z735,Z735⟩,Z1394,Z2064,Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3261 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z3979,Z951,Z951⟩,Z1534,Z2333⟩,⟨⟨Z440,Z3508,Z440,Z440⟩,⟨(R u7 Z1126 7),(R Z4059 u120 120),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1647 1),Z2481⟩,⟨⟨Z618,Z3729,Z618,Z618⟩,⟨Z1312,(R Z4138 u126 126),Z1312,Z1312⟩,Z1892,(R u100 Z2683 100)⟩,⟨⟨Z786,Z3900,Z786,Z786⟩,Z1416,(R Z2112 u107 107),(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3325,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z986,Z4003,Z986,Z986⟩,Z1562,Z2356⟩,⟨⟨Z478,Z3566,Z478,Z478⟩,⟨Z1168,Z4076,Z1168,Z1168⟩,Z1693,(R u57 Z2506 57)⟩,⟨⟨Z656,Z3775,Z656,Z656⟩,⟨Z1350,(R Z4154 u120 120),Z1350,Z1350⟩,(R u70 Z1946 70),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u65 Z830 65),(R Z3920 u107 107),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1453,(R u44 Z2172 44),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3110 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z894 u114 114),Z3945,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1485,(R u44 (R Z2249 u36 36) 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3386,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1045,Z4029,Z1045,Z1045⟩,Z1586,Z2398⟩,⟨⟨(R u44 Z542 44),Z3616,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u57 Z1225 57),Z4099,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1778 100),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3835,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1382,(R u71 Z2003 71),Z2812⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,(R Z3966 u114 114),Z928,Z928⟩,Z1508,Z2315⟩,⟨⟨(R u65 Z408 65),Z3467,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),(R Z4046 u126 126),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1626,Z2435⟩,⟨⟨Z587,Z3684,Z587,Z587⟩,⟨Z1263,(R Z4126 u107 107),Z1263,Z1263⟩,(R (R u100 Z1851 100) u108 108),Z2648⟩,⟨⟨Z751,Z3876,Z751,Z751⟩,Z1404,(R u57 Z2074 57),Z2849⟩⟩,⟨⟨⟨Z188,Z3300,Z188,Z188⟩,⟨Z962,Z3984,Z962,Z962⟩,Z1539,Z2337⟩,⟨⟨Z450,Z3515,Z450,Z450⟩,⟨(R u71 Z1139 71),Z4063,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u1 Z1659 1),Z2485⟩,⟨⟨(R Z627 u69 69),Z3737,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1320 u122 122),Z4142,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1905,(R u54 Z2704 54)⟩,⟨⟨Z792,Z3906,Z792,Z792⟩,Z1420,Z2126,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3333,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z999,Z4009,Z999,Z999⟩,Z1566,Z2362⟩,⟨⟨Z493,Z3572,Z493,Z493⟩,⟨Z1176,Z4081,Z1176,Z1176⟩,(R Z1715 u36 36),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z668 70),Z3783,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1360,(R Z4158 u120 120),Z1360,Z1360⟩,(R u7 Z1962 7),(R u54 Z2756 54)⟩,⟨⟨Z840,(R Z3925 u114 114),Z840,Z840⟩,Z1459,(R u44 Z2179 44),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3117 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,Z3950,Z900,Z900⟩,Z1490,Z2289⟩,⟨⟨(R u1 Z370 1),Z3410,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z4033,Z1057,Z1057⟩,Z1608,Z2410⟩,⟨⟨Z554,Z3623,Z554,Z554⟩,⟨(R u57 Z1232 57),Z4114,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1831 100),Z2627⟩,⟨⟨(R u71 Z720 71),Z3854,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1386,Z2019,Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3246,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z935,(R Z3971 u120 120),Z935,Z935⟩,Z1513,(R Z2325 u125 125)⟩,⟨⟨Z417,Z3488,Z417,Z417⟩,⟨(R Z1105 u118 118),Z4050,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1634,(R u44 Z2448 44)⟩,⟨⟨Z599,Z3696,Z599,Z599⟩,⟨(R Z1291 u58 58),(R (R Z4130 u107 107) u126 126),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1869,Z2654⟩,⟨⟨Z761,Z3880,Z761,Z761⟩,Z1408,(R u57 Z2081 57),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3314 u120 120) u126 126),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z973,Z3989,Z973,Z973⟩,Z1544,Z2342⟩,⟨⟨Z459,Z3522,Z459,Z459⟩,⟨(R u71 Z1148 71),Z4068,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1675 65),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z641 6),Z3756,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1330,Z4146,Z1330,Z1330⟩,(R u6 Z1918 6),Z2713⟩,⟨⟨(R u1 Z804 1),Z3910,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1424,Z2161,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3351,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z4016,Z1003,Z1003⟩,Z1571,(R Z2378 u126 126)⟩,⟨⟨Z503,Z3579,Z503,Z503⟩,⟨Z1187,Z4085,Z1187,Z1187⟩,Z1724,(R u54 Z2542 54)⟩,⟨⟨(R u70 Z676 70),Z3789,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1370,(R Z4162 u120 120),Z1370,Z1370⟩,(R u7 Z1976 7),(R u54 Z2764 54)⟩,⟨⟨Z856,Z3930,Z856,Z856⟩,Z1466,(R Z2196 u59 59),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u54 Z3178 54),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3957,Z911,Z911⟩,Z1494,Z2302⟩,⟨⟨(R u1 Z379 1),Z3417,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),(R Z4038 u107 107),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1613 u64 64),Z2418⟩,⟨⟨Z570,Z3641,Z570,Z570⟩,⟨(R u121 Z1249 121),Z4118,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1838 100),Z2640⟩,⟨⟨(R u71 Z727 71),Z3861,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1390,(R u100 Z2038 100),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3257,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,(R Z3975 u126 126),Z945,Z945⟩,(R Z1530 u126 126),Z2329⟩,⟨⟨Z428,Z3498,Z428,Z428⟩,⟨(R u7 Z1118 7),Z4055,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1638,Z2471⟩,⟨⟨Z610,Z3710,Z610,Z610⟩,⟨(R Z1295 u58 58),Z4134,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1884,Z2662⟩,⟨⟨Z777,Z3884,Z777,Z777⟩,Z1412,(R u121 Z2098 121),(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3319,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z977,Z3999,Z977,Z977⟩,Z1552,Z2348⟩,⟨⟨Z468,Z3547,Z468,Z468⟩,⟨(R u71 Z1155 71),Z4072,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1682 65),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z648 6),Z3763,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1346 u59 59),(R Z4150 u114 114),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1935 70),Z2745⟩,⟨⟨(R u65 Z821 65),Z3914,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1440,(R (R Z2167 u108 108) u122 122),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3373,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z4021,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1576,Z2382⟩,⟨⟨(R Z524 u107 107),Z3595,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1200,Z4091,Z1200,Z1200⟩,Z1758,Z2595⟩,⟨⟨(R u7 Z688 7),Z3823,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1374,Z4166,Z1374,Z1374⟩,(R u71 Z1988 71),(R u54 Z2768 54)⟩,⟨⟨Z866,Z3934,Z866,Z866⟩,(R Z1477 u125 125),(R u44 Z2229 44),Z3087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3102 u108 108) u122 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z876,Z3939,Z876,Z876⟩,Z1482,(R u44 Z2239 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3382,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z4026,Z1039,Z1039⟩,Z1583,Z2392⟩,⟨⟨(R u44 Z534 44),Z3613,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1216,Z4096,Z1216,Z1216⟩,(R Z1770 u36 36),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z701 7),Z3829,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1379,(R u71 Z1999 71),Z2807⟩⟩,⟨⟨⟨Z35,(R (R Z3233 u59 59) u64 64),Z35,Z35⟩,⟨Z924,Z3963,Z924,Z924⟩,Z1502,Z2309⟩,⟨⟨(R u65 Z402 65),Z3445,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4043,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1620,(R Z2431 u107 107)⟩,⟨⟨(R Z579 u108 108),Z3663,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1258 121),(R Z4123 u107 107),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u100 Z1848 100),Z2645⟩,⟨⟨Z739,Z3873,Z739,Z739⟩,Z1395,(R u57 Z2067 57),Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3263 u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z3980,Z952,Z952⟩,Z1535,Z2334⟩,⟨⟨Z442,Z3509,Z442,Z442⟩,⟨(R u7 Z1127 7),Z4060,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1650 1),(R Z2482 u108 108)⟩,⟨⟨Z619,Z3730,Z619,Z619⟩,⟨(R Z1317 u122 122),Z4139,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1895,(R u100 Z2693 100)⟩,⟨⟨Z787,Z3903,Z787,Z787⟩,Z1417,Z2117,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3327,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z990,Z4005,Z990,Z990⟩,Z1563,Z2357⟩,⟨⟨Z481,Z3568,Z481,Z481⟩,⟨Z1170,Z4077,Z1170,Z1170⟩,Z1699,Z2511⟩,⟨⟨(R u70 Z661 70),Z3776,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1353,Z4155,Z1353,Z1353⟩,(R u70 Z1949 70),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3921,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1454,(R u44 Z2174 44),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3111 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z895 u114 114),Z3946,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1486,Z2276⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3388,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1048,(R Z4030 u126 126),Z1048,Z1048⟩,Z1587,Z2399⟩,⟨⟨(R u44 Z543 44),Z3617,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1226 57),(R Z4100 u126 126),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1798 u107 107),Z2624⟩,⟨⟨Z709,Z3837,Z709,Z709⟩,Z1383,(R u71 Z2004 71),Z2813⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3237 u59 59),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z3967,Z929,Z929⟩,Z1509,Z2317⟩,⟨⟨(R u65 Z409 65),Z3469,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1095 70),Z4047,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1627,(R u44 Z2436 44)⟩,⟨⟨Z590,Z3686,Z590,Z590⟩,⟨Z1269,(R Z4127 u107 107),Z1269,Z1269⟩,Z1852,Z2649⟩,⟨⟨Z755,Z3877,Z755,Z755⟩,Z1405,(R u57 Z2076 57),Z2850⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3309,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z964,Z3985,Z964,Z964⟩,Z1540,Z2339⟩,⟨⟨Z451,Z3517,Z451,Z451⟩,⟨(R u71 Z1142 71),Z4064,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1661,(R Z2486 u108 108)⟩,⟨⟨(R Z628 u69 69),Z3739,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),(R Z4143 u120 120),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1909 6),(R u54 Z2706 54)⟩,⟨⟨(R u1 Z795 1),Z3907,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1421,(R u44 Z2130 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3335,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,(R Z4011 u126 126),Z1000,Z1000⟩,Z1567,Z2366⟩,⟨⟨Z495,Z3574,Z495,Z495⟩,⟨Z1181,Z4082,Z1181,Z1181⟩,(R Z1716 u36 36),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z670 70),Z3784,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,Z4159,Z1365,Z1365⟩,(R u7 Z1965 7),(R u54 Z2758 54)⟩,⟨⟨Z845,(R Z3926 u114 114),Z845,Z845⟩,Z1460,Z2181,(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3118 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z3952,Z902,Z902⟩,Z1491,Z2297⟩,⟨⟨(R u1 Z373 1),Z3412,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z4034,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1609 u64 64),Z2411⟩,⟨⟨Z555,Z3632,Z555,Z555⟩,⟨(R u57 Z1234 57),Z4115,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1832 100),Z2629⟩,⟨⟨(R u71 Z721 71),Z3858,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1387,Z2025,Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3247,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,(R Z3972 u120 120),Z937,Z937⟩,Z1518,(R Z2326 u125 125)⟩,⟨⟨Z421,Z3489,Z421,Z421⟩,⟨Z1110,Z4052,Z1110,Z1110⟩,Z1635,(R Z2459 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3701,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1292 u58 58),(R Z4131 u107 107),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1875 u5 5),Z2656⟩,⟨⟨Z771,Z3881,Z771,Z771⟩,Z1409,(R u57 Z2083 57),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3316 u120 120) u126 126),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z974,Z3993,Z974,Z974⟩,Z1547,Z2343⟩,⟨⟨Z460,Z3524,Z460,Z460⟩,⟨(R u71 Z1150 71),Z4069,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1676 65),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z642 6),Z3757,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1339,(R Z4147 u114 114),Z1339,Z1339⟩,(R u54 (R u6 Z1921 6) 54),Z2738⟩,⟨⟨(R u1 Z806 1),Z3911,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1426,(R (R Z2164 u108 108) u122 122),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3352,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z4017,Z1004,Z1004⟩,Z1572,(R Z2379 u126 126)⟩,⟨⟨Z506,Z3589,Z506,Z506⟩,⟨Z1190,(R Z4086 u120 120),Z1190,Z1190⟩,(R u100 Z1730 100),(R u54 Z2548 54)⟩,⟨⟨(R u70 Z677 70),Z3792,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1371,(R (R Z4163 u120 120) u126 126),Z1371,Z1371⟩,(R u7 Z1977 7),(R u54 Z2765 54)⟩,⟨⟨Z858,(R Z3931 u120 120),Z858,Z858⟩,Z1468,(R u44 Z2224 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3181 u58 58) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z3958,Z913,Z913⟩,Z1496,Z2303⟩,⟨⟨(R u1 Z386 1),Z3427,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z4039,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1614,Z2422⟩,⟨⟨(R Z575 u108 108),Z3642,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1251 121),(R Z4119 u120 120),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u100 Z1841 100),Z2641⟩,⟨⟨(R u71 Z729 71),Z3862,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1391,(R u100 Z2042 100),Z2829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3258 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,(R Z3976 u126 126),Z947,Z947⟩,(R Z1531 u126 126),Z2330⟩,⟨⟨Z431,Z3500,Z431,Z431⟩,⟨(R u7 Z1120 7),(R Z4056 u114 114),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1639,Z2475⟩,⟨⟨Z612,Z3716,Z612,Z612⟩,⟨Z1298,Z4135,Z1298,Z1298⟩,Z1886,Z2665⟩,⟨⟨Z778,Z3885,Z778,Z778⟩,Z1413,(R u121 Z2100 121),(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3320,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z4000,Z978,Z978⟩,Z1553,Z2351⟩,⟨⟨Z469,Z3550,Z469,Z469⟩,⟨(R u71 Z1156 71),(R Z4073 u120 120),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1684 65),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z650 6),Z3765,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1347 u59 59),(R (R Z4151 u114 114) u126 126),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1938 70),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3917,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1450,(R Z2168 u122 122),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3375,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,(R Z4022 u107 107),Z1032,Z1032⟩,Z1578,Z2383⟩,⟨⟨(R Z525 u107 107),Z3596,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R Z1212 u120 120),(R Z4092 u107 107),(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1760,Z2604⟩,⟨⟨(R u7 Z694 7),Z3824,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,(R Z4167 u126 126),Z1375,Z1375⟩,(R u71 Z1991 71),(R u54 Z2770 54)⟩,⟨⟨Z868,(R Z3935 u126 126),Z868,Z868⟩,(R Z1478 u125 125),(R u44 Z2230 44),Z3096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3104 u108 108) u122 122),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,Z3943,Z882,Z882⟩,Z1483,(R u44 Z2242 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3384,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z4027,Z1041,Z1041⟩,Z1584,Z2394⟩,⟨⟨(R u44 Z537 44),Z3614,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u57 Z1220 57),Z4097,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1773 100),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z703 7),Z3830,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1380,(R u71 Z2000 71),Z2808⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3234 u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3964,Z925,Z925⟩,Z1505,Z2311⟩,⟨⟨(R u65 Z403 65),Z3446,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1086 70),(R Z4044 u120 120),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1623,(R Z2433 u107 107)⟩,⟨⟨Z580,Z3665,Z580,Z580⟩,⟨(R u121 Z1260 121),(R Z4124 u107 107),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R u100 Z1849 100) u108 108),Z2646⟩,⟨⟨Z745,Z3874,Z745,Z745⟩,Z1402,(R u57 Z2070 57),Z2846⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3296,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z953,Z3981,Z953,Z953⟩,Z1537,Z2335⟩,⟨⟨Z443,Z3510,Z443,Z443⟩,⟨(R u7 Z1129 7),(R Z4061 u126 126),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1653 1),(R Z2483 u108 108)⟩,⟨⟨Z622,Z3733,Z622,Z622⟩,⟨(R Z1318 u122 122),(R Z4140 u114 114),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1900 u69 69),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨Z789,Z3904,Z789,Z789⟩,Z1418,(R u44 Z2121 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3328,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z992,(R Z4007 u120 120),Z992,Z992⟩,Z1564,Z2359⟩,⟨⟨Z484,Z3569,Z484,Z484⟩,⟨Z1172,Z4079,Z1172,Z1172⟩,Z1701,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z664 70),Z3778,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1354,(R Z4156 u126 126),Z1354,Z1354⟩,(R Z1952 u118 118),(R u54 Z2754 54)⟩,⟨⟨(R u65 Z834 65),Z3923,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1456,(R u44 Z2175 44),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3112 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z896 u114 114),Z3948,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1487,Z2280⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3390,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),Z4031,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1589,Z2401⟩,⟨⟨(R u44 Z545 44),Z3619,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨(R u57 Z1229 57),Z4101,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1828 100),Z2625⟩,⟨⟨(R u71 Z714 71),Z3840,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1384,Z2005,Z2814⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3242,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z3968,Z931,Z931⟩,Z1510,Z2320⟩,⟨⟨(R u65 Z411 65),Z3470,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z4048,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1628,(R u44 Z2440 44)⟩,⟨⟨Z593,Z3689,Z593,Z593⟩,⟨Z1271,(R (R Z4128 u107 107) u120 120),Z1271,Z1271⟩,Z1857,Z2651⟩,⟨⟨Z758,Z3878,Z758,Z758⟩,Z1406,(R u57 Z2078 57),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3311 u120 120) u126 126),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z966,Z3986,Z966,Z966⟩,Z1541,Z2340⟩,⟨⟨Z454,Z3519,Z454,Z454⟩,⟨(R u71 Z1144 71),Z4066,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1670 65),(R Z2487 u108 108)⟩,⟨⟨(R u6 Z635 6),Z3746,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1322,Z4144,Z1322,Z1322⟩,(R u6 Z1914 6),(R u54 Z2707 54)⟩,⟨⟨(R u1 Z798 1),Z3908,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1422,(R u44 Z2132 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3339,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,(R Z4012 u126 126),Z1001,Z1001⟩,Z1569,Z2368⟩,⟨⟨Z496,Z3575,Z496,Z496⟩,⟨Z1184,(R Z4083 u114 114),Z1184,Z1184⟩,(R u100 Z1720 100),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z673 70),Z3786,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1368,(R Z4160 u126 126),Z1368,Z1368⟩,(R u7 Z1968 7),(R u54 Z2761 54)⟩,⟨⟨Z847,Z3927,Z847,Z847⟩,Z1462,Z2183,(R Z3050 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3122 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z3953,Z905,Z905⟩,Z1492,Z2299⟩,⟨⟨(R u1 Z376 1),Z3413,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z4035,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1610 u64 64),Z2412⟩,⟨⟨Z556,Z3633,Z556,Z556⟩,⟨(R u57 Z1235 57),(R Z4116 u114 114),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1835 100),Z2630⟩,⟨⟨(R u71 Z723 71),Z3859,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1388,(R Z2033 u36 36),Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3254,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z939,Z3973,Z939,Z939⟩,Z1519,(R Z2327 u125 125)⟩,⟨⟨Z424,Z3491,Z424,Z424⟩,⟨(R u7 Z1113 7),(R Z4053 u107 107),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1636,Z2463⟩,⟨⟨(R Z602 u5 5),Z3707,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1293 u58 58),Z4132,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1881,Z2658⟩,⟨⟨Z772,Z3882,Z772,Z772⟩,Z1410,Z2086,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3317,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z975,(R Z3995 u107 107),Z975,Z975⟩,Z1549,Z2345⟩,⟨⟨Z463,Z3545,Z463,Z463⟩,⟨(R u71 Z1152 71),(R Z4070 u114 114),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1679 65),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z644 6),Z3758,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1344 u59 59),(R Z4148 u114 114),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u54 (R u6 Z1924 6) 54),Z2739⟩,⟨⟨(R u1 Z808 1),Z3912,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1427,(R Z2165 u108 108),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3353,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1006,Z4018,Z1006,Z1006⟩,Z1573,(R Z2380 u126 126)⟩,⟨⟨Z512,Z3591,Z512,Z512⟩,⟨Z1191,(R Z4088 u126 126),Z1191,Z1191⟩,(R Z1744 u114 114),(R Z2565 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3816,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1372,(R Z4164 u120 120),Z1372,Z1372⟩,(R u7 Z1978 7),(R u54 Z2766 54)⟩,⟨⟨Z860,(R Z3932 u120 120),Z860,Z860⟩,Z1471,(R u44 Z2226 44),Z3083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,(R Z3959 u107 107),Z916,Z916⟩,Z1497,Z2304⟩,⟨⟨Z391,Z3437,Z391,Z391⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4040,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1616,Z2424⟩,⟨⟨(R Z576 u108 108),Z3644,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1252 121),Z4120,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1844 100),Z2642⟩,⟨⟨(R u71 Z730 71),Z3864,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1392,(R u100 Z2048 100),Z2830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3259 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z949,Z3977,Z949,Z949⟩,(R Z1532 u126 126),Z2331⟩,⟨⟨Z433,Z3501,Z433,Z433⟩,⟨(R u7 Z1122 7),Z4057,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1640,Z2476⟩,⟨⟨Z613,Z3718,Z613,Z613⟩,⟨Z1303,(R Z4136 u120 120),Z1303,Z1303⟩,Z1889,(R u100 Z2681 100)⟩,⟨⟨Z781,Z3886,Z781,Z781⟩,Z1414,(R u121 Z2107 121),Z2865⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3321,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,(R Z4001 u114 114),Z981,Z981⟩,Z1555,Z2354⟩,⟨⟨Z472,Z3563,Z472,Z472⟩,⟨Z1158,Z4074,Z1158,Z1158⟩,(R u65 Z1685 65),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z651 6),Z3767,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1348 u59 59),(R Z4152 u114 114),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1940 70),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u65 Z826 65),Z3918,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1451,(R (R Z2169 u108 108) u122 122),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3376,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z4023,Z1034,Z1034⟩,Z1579,Z2385⟩,⟨⟨(R Z526 u107 107),Z3598,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R Z1213 u120 120),Z4093,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1763,Z2606⟩,⟨⟨(R u7 Z695 7),Z3825,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1376,(R u71 Z1993 71),(R u54 Z2771 54)⟩,⟨⟨Z870,(R Z3936 u126 126),Z870,Z870⟩,(R Z1479 u125 125),(R u44 Z2233 44),(R (R Z3099 u108 108) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458922 ok2458922)
