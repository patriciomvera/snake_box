import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2469668 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 68727060930661) (lf 286725) (lf 286725)) (node (lf 3422855203) (lf 3252619) (lf 3422855203) (lf 3422855203)) (lf 279256166205636634) (lf 5839167571)) (node (node (lf 647185) (lf 62129856716849) (lf 647185) (lf 647185)) (node (lf 57727649128485) (lf 15301640199) (lf 57727649128485) (lf 57727649128485)) (lf 140200551866543) (lf 51133398278171)) (node (node (lf 7822230220957683957892) (lf 140203773386943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992677) (lf 98967321215016) (lf 12684992677) (lf 12684992677)) (lf 12027628456416746422278) (lf 140202833862815)) (node (node (lf 981886983952629915) (lf 3195173) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973625493) (lf 139651399532616) (lf 101716973625493) (lf 101716973625493)) (lf 1679437) (lf 62129454227497))) (node (node (node (lf 1089541) (lf 139104127639757) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 12482723845) (lf 29140078370853) (lf 29140078370853)) (lf 4094124061) (lf 50583239802948)) (node (node (lf 1187857) (lf 132506789224625) (lf 1187857) (lf 1187857)) (node (lf 128105521225897) (lf 11274616849) (lf 128105521225897) (lf 128105521225897)) (lf 34088887386144) (lf 122060489179290)) (node (node (lf 100615985504407) (lf 138555110064352) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 102266661453876) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 53332622934096)) (node (node (lf 12684861595) (lf 3309873) (lf 12684861595) (lf 12684861595)) (node (lf 12819308727) (lf 131955757547606) (lf 12819308727) (lf 12819308727)) (lf 15906480325) (lf 136904835915977))) (node (node (node (lf 1368199) (lf 69826572574827) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 15704342533) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665309) (lf 51682885648406)) (node (node (lf 5570224147) (lf 1761463) (lf 5570224147) (lf 5570224147)) (node (lf 129204361732267) (lf 15033171985) (lf 129204361732267) (lf 129204361732267)) (lf 111063963566275) (lf 68725718556701)) (node (node (lf 101715094462613) (lf 3178765) (lf 101715094462613) (lf 101715094462613)) (node (lf 7583703081) (lf 117659958689846) (lf 7583703081) (lf 7583703081)) (lf 128107132035269) (lf 7181459491)) (node (node (lf 3468267126628559306774) (lf 3227975) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 66524279136281) (lf 136354475212896) (lf 66524279136281) (lf 66524279136281)) (lf 16040730831) (lf 1925227))) (node (node (node (lf 368669) (lf 140203907735759) (lf 368669) (lf 368669)) (node (lf 127005338443943) (lf 11275395112) (lf 127005338443943) (lf 127005338443943)) (lf 4228309039) (lf 136904298930389)) (node (node (lf 46732801187861) (lf 16980476092) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009387) (lf 92369177608216) (lf 4094009387) (lf 4094009387)) (lf 125907571876035) (lf 69825364451415)) (node (node (lf 50031738707987) (lf 3326229) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405331) (lf 15436562490) (lf 3691405331) (lf 3691405331)) (lf 12175328513094859710530) (lf 130307766132901)) (node (node (lf 2214830105) (lf 3342685) (lf 2214830105) (lf 2214830105)) (node (lf 101716973658265) (lf 138554169589866) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192781) (lf 131407411765419)))) (node (node (node (node (lf 548899) (lf 68727060930605) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 1089543) (lf 6644097059) (lf 6644097059)) (lf 105016045559979) (lf 50033618214979)) (node (node (lf 647215) (lf 508967238280806448) (lf 647215) (lf 647215)) (node (lf 3837174995301750308872) (lf 15704342535) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 860289795624386718) (lf 423388948615282762)) (node (node (lf 30238650343447) (lf 17114800369) (lf 30238650343447) (lf 30238650343447)) (node (lf 1433647) (lf 116559507521576) (lf 1433647) (lf 1433647)) (lf 118210990497987) (lf 140202699612367)) (node (node (lf 2214830107) (lf 3211559) (lf 2214830107) (lf 2214830107)) (node (lf 101167217803412) (lf 125358553464916) (lf 101167217803412) (lf 101167217803412)) (lf 7315497035) (lf 66528037642313))) (node (node (node (lf 565253) (lf 132507057823917) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 14227767301) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860085) (lf 50583239688212)) (node (node (lf 663569) (lf 811059) (lf 663569) (lf 663569)) (node (lf 8560081976655523119240) (lf 12214255633) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 53332555816989)) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 119858847760436) (lf 16040452267) (lf 16040452267)) (lf 44535120437257) (lf 15101321433)) (node (node (lf 846764701413228692) (lf 3178813) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12282290327) (lf 123159932829786) (lf 12282290327) (lf 12282290327)) (lf 5436465223) (lf 132506789388489))) (node (node (node (lf 79790579942186610048679940) (lf 69826572574767) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 16643981317) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100905971885) (lf 14967054551)) (node (node (lf 10403094675) (lf 2040025) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 1884177) (lf 102816082649251) (lf 102816082649251)) (lf 46734412128323) (lf 105181121531399715324264476)) (node (node (lf 119307280490633) (lf 3293453) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030849705) (lf 15436529718) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443769540) (lf 59930162520101)) (node (node (lf 14966595743) (lf 3244363) (lf 14966595743) (lf 14966595743)) (node (lf 31339638497305) (lf 128658162139236) (lf 31339638497305) (lf 31339638497305)) (lf 14966972615) (lf 59930565173323))) (node (node (node (lf 1286289) (lf 131407411994799) (lf 1286289) (lf 1286289)) (node (lf 127005875298467) (lf 12214919222) (lf 127005875298467) (lf 127005875298467)) (lf 8523341855) (lf 136903762026649)) (node (node (lf 86321931657363) (lf 8523726910) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315267629) (lf 109961363914776) (lf 7315267629) (lf 7315267629)) (lf 117111747322053) (lf 69825364418639)) (node (node (lf 87421711769747) (lf 3277079) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482805) (lf 138550948364346) (lf 1482805) (lf 1482805)) (lf 129206509478091) (lf 129757943210148)) (node (node (lf 87046200935750735069642768) (lf 3277151) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1116994424628740264) (lf 139654083887216) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 101553901350691461298487312) (lf 129758144315562)))) (node (node (node (node (lf 1597573) (lf 110016824881924623630434348) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 10200743941) (lf 11476967587) (lf 11476967587)) (lf 104466222637226) (lf 6107586627)) (node (node (lf 1695889) (lf 16175194345) (lf 1695889) (lf 1695889)) (node (lf 128104447402149) (lf 16643981319) (lf 128104447402149) (lf 128104447402149)) (lf 1144019320927797406) (lf 414381199000682522)) (node (node (lf 47832446984211) (lf 16980582625) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449485359) (lf 125355600674856) (lf 7449485359) (lf 7449485359)) (lf 127008023060679) (lf 9371954918371161194654)) (node (node (lf 2214830101) (lf 3162411) (lf 2214830101) (lf 2214830101)) (node (lf 34638441930775) (lf 136353669906516) (lf 34638441930775) (lf 34638441930775)) (lf 6241755205) (lf 13282160193960214593576))) (node (node (node (lf 1613957) (lf 139104127590573) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 14630469637) (lf 99517145063587) (lf 99517145063587)) (lf 4094074909) (lf 14497259668)) (node (node (lf 1712273) (lf 2040039) (lf 1712273) (lf 1712273)) (node (lf 1400875) (lf 13422362641) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 68725718605901)) (node (node (lf 18143619751945) (lf 3285391) (lf 18143619751945) (lf 18143619751945)) (node (lf 8781505959783715651750) (lf 128654940913716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 468418346611146760) (lf 15101272273)) (node (node (lf 4228128799) (lf 3350935) (lf 4228128799) (lf 4228128799)) (node (lf 31339772813353) (lf 131956025983066) (lf 31339772813353) (lf 31339772813353)) (lf 6375989323) (lf 136905372803273))) (node (node (node (lf 6198790635083801870468) (lf 13503584176538449985582) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239724216359) (lf 17046683653) (lf 30239724216359) (lf 30239724216359)) (lf 1135011022429913244) (lf 119311441764553)) (node (node (lf 29138736029715) (lf 2072701) (lf 29138736029715) (lf 29138736029715)) (node (lf 837765199746654370) (lf 16107044881) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530505183301) (lf 69825498701915)) (node (node (lf 7969822190145161576596) (lf 3244303) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1080961229026295952) (lf 138550679928886) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 8560262142083443769480) (lf 57731139018789)) (node (node (lf 12819095703) (lf 3211601) (lf 12819095703) (lf 12819095703)) (node (lf 8120639529) (lf 139653278580836) (lf 8120639529) (lf 8120639529)) (lf 1712209) (lf 495455339820105802))) (node (node (node (lf 1417349) (lf 9372026984762366017710) (lf 1417349) (lf 1417349)) (node (lf 8486322024707362447494) (lf 14227767303) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705583) (lf 9150593986187843240136)) (node (node (lf 117108525670547) (lf 2089199) (lf 117108525670547) (lf 117108525670547)) (node (lf 3984766962290204688420) (lf 123155503644696) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 7822338331541218279556) (lf 105785658223678075989245982)) (node (node (lf 120407060603027) (lf 3244315) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661720085) (lf 119860189937736) (lf 33538661720085) (lf 33538661720085)) (lf 120410416439491) (lf 16040927463)) (node (node (lf 725166411895472272) (lf 3342697) (lf 725166411895472272) (lf 725166411895472272)) (lf 1531963) (lf 132506252353743) (lf 68727060930667)))) (node (node (node (node (lf 1335443) (lf 132507057873069) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 12080021509) (lf 29139809902627) (lf 29139809902627)) (lf 104466155389082) (lf 51132995625029)) (node (node (lf 1433759) (lf 16175177937) (lf 1433759) (lf 1433759)) (node (lf 128105521160359) (lf 17046683655) (lf 128105521160359) (lf 128105521160359)) (lf 4228259873) (lf 122060489179290)) (node (node (lf 84023517546408279781031942) (lf 139654890193136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449468967) (lf 136350717116456) (lf 7449468967) (lf 7449468967)) (lf 8486430125394151096454) (lf 53332690051153)) (node (node (lf 6241361941) (lf 3309867) (lf 6241361941) (lf 6241361941)) (node (lf 252231819058266134) (lf 123159664394326) (lf 252231819058266134) (lf 252231819058266134)) (lf 13758980293) (lf 128108608659625))) (node (node (node (lf 319495) (lf 9298240007368015970476) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 15301640197) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810925) (lf 1761367)) (node (node (lf 3422724115) (lf 2089175) (lf 3422724115) (lf 3422724115)) (node (lf 58827831861283) (lf 14362001425) (lf 58827831861283) (lf 58827831861283)) (lf 3615931174303144902723) (lf 53332555767837)) (node (node (lf 252219172996694024) (lf 3350935) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 7583703087) (lf 139650057355316) (lf 7583703087) (lf 7583703087)) (lf 110514274869385) (lf 7181475939)) (node (node (lf 6375596059) (lf 3293509) (lf 6375596059) (lf 6375596059)) (node (lf 3825655833) (lf 125359358771296) (lf 3825655833) (lf 3825655833)) (lf 7449862223) (lf 9150666052579048063144))) (node (node (node (lf 368657) (lf 132507192090799) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 1187975) (lf 96218610196643) (lf 96218610196643)) (lf 4228341815) (lf 123709622509721)) (node (node (lf 46732801122323) (lf 8389361724) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944579064422562) (lf 16912449553) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681079912863791333380) (lf 53332690001951)) (node (node (lf 1269787) (lf 3178773) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 117660227125306) (lf 3557187619) (lf 3557187619)) (lf 50033081278531) (lf 468429893160960036)) (node (node (lf 1318945) (lf 3178845) (lf 1318945) (lf 1318945)) (node (lf 101717107974297) (lf 16913318012) (lf 101717107974297) (lf 101717107974297)) (lf 62127843434569) (lf 495454789460115498))) (node (node (node (lf 1679533) (lf 62129856946281) (lf 1679533) (lf 1679533)) (node (lf 22542605918217) (lf 14630469639) (lf 22542605918217) (lf 22542605918217)) (lf 96114251522628260181950494) (lf 1794139)) (node (node (lf 117110136316053) (lf 17114718399) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218155) (lf 131951596797976) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 123710025195679)) (node (node (lf 120409073901723) (lf 3244321) (lf 120409073901723) (lf 120409073901723)) (node (lf 270245118056103956) (lf 128656283091016) (lf 270245118056103956) (lf 270245118056103956)) (lf 981897982156300482) (lf 1071984270166769830)) (node (node (lf 1008894837687255184) (lf 3211631) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 33539064422427) (lf 132506252353737) (lf 59930565189709))))) (node (node (node (node (node (lf 286727) (lf 62129722662989) (lf 286727) (lf 286727)) (node (lf 6644080675) (lf 3187075) (lf 6644080675) (lf 6644080675)) (lf 279256166205571098) (lf 6107603027)) (node (node (lf 385031) (lf 62129722499121) (lf 385031) (lf 385031)) (node (lf 3837174995301750325284) (lf 15301927012) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200551866527) (lf 51133398212635)) (node (node (lf 1237015) (lf 17114833145) (lf 1237015) (lf 1237015)) (node (lf 15906218149) (lf 100066832859176) (lf 15906218149) (lf 15906218149)) (lf 12027664488512367419398) (lf 122610245099727)) (node (node (lf 981886983818403986) (lf 3227941) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996881045) (lf 117661971955796) (lf 103915996881045) (lf 103915996881045)) (lf 5436448843) (lf 66527500738633))) (node (node (node (lf 73733) (lf 139104127639725) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 12483338298) (lf 55528357437477) (lf 55528357437477)) (lf 8389107771) (lf 50583239802900)) (node (node (lf 139273) (lf 16174948529) (lf 139273) (lf 139273)) (node (lf 128104984289417) (lf 11275477032) (lf 128104984289417) (lf 128104984289417)) (lf 34088618950688) (lf 53332555817045)) (node (node (lf 6715326495144419672198) (lf 3162371) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040468655) (lf 109963242962996) (lf 16040468655) (lf 16040468655)) (lf 44535120453701) (lf 53332622934048)) (node (node (lf 10805813397) (lf 3162419) (lf 10805813397) (lf 10805813397)) (node (lf 12416639143) (lf 136353804124246) (lf 12416639143) (lf 12416639143)) (lf 1062963875027697860) (lf 136904835915945))) (node (node (node (lf 1630343) (lf 62129856929871) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 15704563818) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021045) (lf 47834259308566)) (node (node (lf 5570256915) (lf 1144050660230742198) (lf 5570256915) (lf 5570256915)) (node (lf 102815948431523) (lf 15033573472) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 105180088500219139439820828)) (node (node (lf 88520954912905) (lf 3195149) (lf 88520954912905) (lf 88520954912905)) (node (lf 91882494582086001678942224) (lf 119858981978166) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107668906181) (lf 13060772240729089523746)) (node (node (lf 10805829787) (lf 3342663) (lf 10805829787) (lf 10805829787)) (node (lf 3825639465) (lf 138553498501216) (lf 3825639465) (lf 3825639465)) (lf 13893198023) (lf 61030211084387))) (node (node (node (lf 630813) (lf 140203907735727) (lf 630813) (lf 630813)) (node (lf 127005875314855) (lf 12080021511) (lf 127005875314855) (lf 127005875314855)) (lf 4228309023) (lf 123709622493337)) (node (node (lf 83417800140907063963435012) (lf 2089087) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315234859) (lf 98966247473176) (lf 7315234859) (lf 7315234859)) (lf 117111747289283) (lf 52232909938719)) (node (node (lf 10404224882845128286226) (lf 3162391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 128655343566906) (lf 3959840803) (lf 3959840803)) (lf 12175328519692063703115) (lf 128108474179749)) (node (node (lf 53328528777241) (lf 3162463) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614280873) (lf 139653681234026) (lf 136901614280873) (lf 136901614280873)) (lf 62128917192777) (lf 130857723322570)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792429645) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422904355) (lf 1187845) (lf 3422904355) (lf 3422904355)) (lf 105016045559963) (lf 6107619411)) (node (node (lf 9961593105864873607174) (lf 508967238012370992) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121824421) (lf 15704580202) (lf 97318121824421) (lf 97318121824421)) (lf 1144019321196298414) (lf 3468402267056396386330)) (node (node (lf 47830836387863) (lf 17114800353) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719403) (lf 117659019165736) (lf 3288719403) (lf 3288719403)) (lf 127007083520195) (lf 140202699612319)) (node (node (lf 1946378261) (lf 3227943) (lf 1946378261) (lf 1946378261)) (node (lf 103366241058964) (lf 15436775508) (lf 103366241058964) (lf 103366241058964)) (lf 5436448837) (lf 66528037642281))) (node (node (node (lf 1122437) (lf 139104396091597) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 14228168788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860077) (lf 119311307415701)) (node (node (lf 1187977) (lf 679987) (lf 1187977) (lf 1187977)) (node (lf 8560118005452542083208) (lf 12215001142) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 51133398294605)) (node (node (lf 18143619768341) (lf 3227907) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226791) (lf 123157382692916) (lf 12819226791) (lf 12819226791)) (lf 468418346611163204) (lf 123710025179297)) (node (node (lf 1302559) (lf 3195197) (lf 1302559) (lf 1302559)) (node (lf 855785096552431766) (lf 125358956118106) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376005711) (lf 132506789388457))) (node (node (node (lf 79791760533807327459983364) (lf 69826438324303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113757855876) (lf 16644087928) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100905971869) (lf 14967038103)) (node (node (lf 10403111059) (lf 2039993) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 1884305) (lf 129204361715875) (lf 129204361715875)) (lf 55530505150531) (lf 1826911)) (node (node (lf 119309428007061) (lf 3326221) (lf 119309428007061) (lf 119309428007061)) (node (lf 132503030833321) (lf 128655075131446) (lf 132503030833321) (lf 132503030833321)) (lf 7969930299079227113608) (lf 55531981545509)) (node (node (lf 10671579287) (lf 3293515) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119913) (lf 131956697071716) (lf 66524279119913) (lf 66524279119913)) (lf 16040714439) (lf 59930565173291))) (node (node (node (lf 1417361) (lf 140203773485263) (lf 1417361) (lf 1417361)) (node (lf 6715398561535624495238) (lf 12483354682) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 34638576148527) (lf 136904298930377)) (node (node (lf 99516071190675) (lf 8523595838) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009381) (lf 116558433779736) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 69825364418591)) (node (node (lf 102815008792731) (lf 3326231) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834789) (lf 139650460008506) (lf 33538661834789) (lf 33538661834789)) (lf 120410282221763) (lf 127558718357668)) (node (node (lf 123705863954589) (lf 3318163) (lf 123705863954589) (lf 123705863954589)) (node (lf 1116994424628740248) (lf 138555109113976) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 123709085573325) (lf 130857655943338)))) (node (node (node (node (lf 1204359) (lf 132507057873125) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 10201636888) (lf 11476983971) (lf 11476983971)) (lf 104466222637210) (lf 6107586579)) (node (node (lf 1302663) (lf 132507192074417) (lf 1302663) (lf 1302663)) (node (lf 101716705222823) (lf 16644104312) (lf 101716705222823) (lf 101716705222823)) (lf 9371806279240076607646) (lf 423388398255423514)) (node (node (lf 47832447049751) (lf 16980517089) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243499) (lf 15436415016) (lf 4228243499) (lf 4228243499)) (lf 127007486173379) (lf 9371954918370892693662)) (node (node (lf 4093911069) (lf 3195179) (lf 4093911069) (lf 4093911069)) (node (lf 34638307680279) (lf 138552693194836) (lf 34638307680279) (lf 34638307680279)) (lf 7315497029) (lf 132506789404901))) (node (node (node (lf 1105927) (lf 9298240007368016167116) (lf 1105927) (lf 1105927)) (node (lf 125905424130211) (lf 14630821978) (lf 125905424130211) (lf 125905424130211)) (lf 8389107765) (lf 118761551593620)) (node (node (lf 1204243) (lf 2040023) (lf 1204243) (lf 1204243)) (node (lf 58827026571307) (lf 13422960712) (lf 58827026571307) (lf 58827026571307)) (lf 5570617411) (lf 68725718605853)) (node (node (lf 31338296188949) (lf 3293443) (lf 31338296188949) (lf 31338296188949)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (lf 114912455614661) (lf 15101272225)) (node (node (lf 6375612447) (lf 3178821) (lf 6375612447) (lf 6375612447)) (node (lf 31339772813337) (lf 136354072559706) (lf 31339772813337) (lf 31339772813337)) (lf 7449731147) (lf 132506789159081))) (node (node (node (lf 7379382255801213173892) (lf 132507192090855) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30239724199971) (lf 17046741118) (lf 30239724199971) (lf 30239724199971)) (lf 1135011022429847708) (lf 136903762043093)) (node (node (lf 46730922074131) (lf 68726792364093) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053937981860438178) (lf 16107315312) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042054213) (lf 53332690034719)) (node (node (lf 7969822186296669536392) (lf 3260687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1080961228892078224) (lf 139650191573046) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 14966579351) (lf 3244369) (lf 14966579351) (lf 14966579351)) (node (lf 8120639513) (lf 15705358442) (lf 8120639513) (lf 8120639513)) (lf 53331750412365) (lf 495455339820105770))) (node (node (node (lf 1679493) (lf 9372026984762365821102) (lf 1679493) (lf 1679493)) (node (lf 8486322024707295297670) (lf 14228185172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705567) (lf 9150593986187843240088)) (node (node (lf 117110136283283) (lf 2089183) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686315) (lf 125354526933016) (lf 11879686315) (lf 11879686315)) (lf 8412634141899923931268) (lf 123710025195735)) (node (node (lf 120409073885339) (lf 3277083) (lf 120409073885339) (lf 120409073885339)) (node (lf 270246767524986916) (lf 123158724870216) (lf 270246767524986916) (lf 270246767524986916)) (lf 129206509461699) (lf 15638257831)) (node (node (lf 8264866511433774596240) (lf 3309933) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638710399027) (lf 123709085556937) (lf 62129722712141)))) (node (node (node (node (lf 1597587) (lf 139104127639781) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 12080685108) (lf 55528088969251) (lf 55528088969251)) (lf 1548349) (lf 51132995624981)) (node (node (lf 1695903) (lf 16175177905) (lf 1695903) (lf 1695903)) (node (lf 128104447402121) (lf 17046757502) (lf 128104447402121) (lf 128104447402121)) (lf 4094042145) (lf 14899962010)) (node (node (lf 87421443301523) (lf 139654890193120) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 138549740404776) (lf 7449600047) (lf 7449600047)) (lf 8486466154191170060422) (lf 53332690051105)) (node (node (lf 6241624093) (lf 3178801) (lf 6241624093) (lf 6241624093)) (node (lf 279253966913847318) (lf 125358687682646) (lf 279253966913847318) (lf 279253966913847318)) (lf 15906480331) (lf 136905372803303))) (node (node (node (lf 581639) (lf 9298226494919463764140) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 15301910628) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810909) (lf 52232641470487)) (node (node (lf 5570207763) (lf 2089143) (lf 5570207763) (lf 5570207763)) (node (lf 10994520702001000833058) (lf 14362484822) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13356277955) (lf 68725987057741)) (node (node (lf 252219172996677640) (lf 3178761) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 3288703017) (lf 102266795671606) (lf 3288703017) (lf 3288703017)) (lf 119311039013063) (lf 6778806339)) (node (node (lf 4228112407) (lf 3342661) (lf 4228112407) (lf 4228112407)) (node (lf 8120639543) (lf 15436873824) (lf 8120639543) (lf 8120639543)) (lf 4058707078566841499718) (lf 9150634525732254580904))) (node (node (node (lf 630801) (lf 140203907735783) (lf 630801) (lf 630801)) (node (lf 100616656707747) (lf 10200743943) (lf 100616656707747) (lf 100616656707747)) (lf 4228341807) (lf 136903762043081)) (node (node (lf 29139004497941) (lf 68726725247036) (lf 29139004497941) (lf 29139004497941)) (node (lf 1417261) (lf 16912621692) (lf 1417261) (lf 1417261)) (lf 97926681115943859833552900) (lf 69825498701903)) (node (node (lf 17044376608787) (lf 3195157) (lf 17044376608787) (lf 17044376608787)) (node (lf 3557187603) (lf 119859250413626) (lf 3557187603) (lf 3557187603)) (lf 58829979639883) (lf 486444291670442020)) (node (node (lf 2214846489) (lf 3195229) (lf 2214846489) (lf 2214846489)) (node (lf 136901614297269) (lf 17047535742) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192783) (lf 131407546245323))) (node (node (node (lf 918828892453732484) (lf 62129856946257) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663433) (lf 14630838362) (lf 26940786663433) (lf 26940786663433)) (lf 105015911309487) (lf 52233044189259)) (node (node (lf 117110136348821) (lf 17114587327) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 136349643374616) (lf 11879686309) (lf 11879686309)) (lf 47833655337027) (lf 123710025162959)) (node (node (lf 120409073868947) (lf 3277089) (lf 120409073868947) (lf 120409073868947)) (node (lf 270246767524872212) (lf 131954818023496) (lf 270246767524872212) (lf 270246767524872212)) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 1335331) (lf 3285391) (lf 1335331) (lf 1335331)) (lf 34638576115739) (lf 8265082710607389065360) (lf 59930565189677))))) (node (node (node (node (node (lf 286739) (lf 62129722662957) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 3219847) (lf 2886000675) (lf 2886000675)) (lf 270248416591036442) (lf 5704933443)) (node (node (lf 385055) (lf 508967238281003088) (lf 385055) (lf 385055)) (node (lf 3837174991453258285064) (lf 1884167) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200551833775) (lf 52232909905995)) (node (node (lf 30238247673875) (lf 17114833137) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906349229) (lf 102265856147496) (lf 15906349229) (lf 15906349229)) (lf 12027664488512300269574) (lf 140202699612375)) (node (node (lf 981886983952621714) (lf 3309861) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103366442524836) (lf 119860995244116) (lf 103366442524836) (lf 103366442524836)) (lf 5167996997) (lf 66527500738601))) (node (node (node (lf 172037) (lf 139104396091621) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 13422362629) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504365) (lf 46734747664404)) (node (node (lf 270353) (lf 8892402629997261095088) (lf 270353) (lf 270353)) (node (lf 6789194545579406164104) (lf 12080021521) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 32989107322912) (lf 53332555817037)) (node (node (lf 7896026205551489900678) (lf 3187075) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11745452199) (lf 116560312827956) (lf 11745452199) (lf 11745452199)) (lf 40136939708425) (lf 53332622835744)) (node (node (lf 12684894365) (lf 3277107) (lf 12684894365) (lf 12684894365)) (node (lf 105015642742935) (lf 138552827412566) (lf 105015642742935) (lf 105015642742935)) (lf 1695823) (lf 128108608430249))) (node (node (node (lf 1122313) (lf 62129856929839) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 16107044869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021037) (lf 51682885550102)) (node (node (lf 3025491222364862709779) (lf 2039929) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129204227498147) (lf 15301640209) (lf 129204227498147) (lf 129204227498147)) (lf 46734143692867) (lf 105181121531399715726917660)) (node (node (lf 101715631349909) (lf 3244301) (lf 101715631349909) (lf 101715631349909)) (node (lf 97318524526761) (lf 123157516910646) (lf 97318524526761) (lf 97318524526761)) (lf 119310502109321) (lf 1876069)) (node (node (lf 10805829783) (lf 3162443) (lf 10805829783) (lf 10805829783)) (node (lf 3825639449) (lf 139653010145376) (lf 3825639449) (lf 3825639449)) (lf 14966972619) (lf 61030211084363))) (node (node (node (lf 630829) (lf 140203773485287) (lf 630829) (lf 630829)) (node (lf 100617059360931) (lf 12080701492) (lf 100617059360931) (lf 100617059360931)) (lf 8523341879) (lf 136903762026697)) (node (node (lf 83418980732527781374738436) (lf 69826438225983) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703013) (lf 100065759117336) (lf 3288703013) (lf 3288703013)) (lf 125907840311491) (lf 69825364451407)) (node (node (lf 10404368998033204142098) (lf 3211543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 131953878499386) (lf 3959840787) (lf 3959840787)) (lf 113813212455107) (lf 130307497435301)) (node (node (lf 6509830173) (lf 3211615) (lf 6509830173) (lf 6509830173)) (node (lf 136901614280857) (lf 136355548954736) (lf 136901614280857) (lf 136901614280857)) (lf 101553310987325458780586000) (lf 130857723322538)))) (node (node (node (node (lf 1204357) (lf 68726792429613) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 1089553) (lf 6644129827) (lf 6644129827)) (lf 103916399583387) (lf 5839151171)) (node (node (lf 1302673) (lf 508966138500743216) (lf 1302673) (lf 1302673)) (node (lf 101716168335525) (lf 16107044871) (lf 101716168335525) (lf 101716168335525)) (lf 1144019321196298398) (lf 423388948615282714)) (node (node (lf 47832447000599) (lf 17114734817) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719399) (lf 119858042454056) (lf 3288719399) (lf 3288719399)) (lf 118211393167559) (lf 9371954918371161194702)) (node (node (lf 4093878299) (lf 3309863) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 128657088397396) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241787981) (lf 62129453998121))) (node (node (node (lf 1220741) (lf 139104396091565) (lf 1220741) (lf 1220741)) (node (lf 88255274414894044026257412) (lf 14362001413) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723570860061) (lf 14497259716)) (node (node (lf 1319057) (lf 6577340466) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123400) (lf 12482723857) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570601027) (lf 68725718605909)) (node (node (lf 13745439023113) (lf 3252619) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (lf 468414498119122952) (lf 15101321425)) (node (node (lf 2214846491) (lf 3277117) (lf 2214846491) (lf 2214846491)) (node (lf 1515577) (lf 15436824666) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 136904835899593))) (node (node (node (lf 79791760605864921497911300) (lf 69826438324271) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 16912449541) (lf 1368103) (lf 1368103)) (lf 851282596235411612) (lf 999917878962077846)) (node (node (lf 84672462880915) (lf 16712016089) (lf 84672462880915) (lf 84672462880915)) (node (lf 129205167055019) (lf 15704342545) (lf 129205167055019) (lf 129205167055019)) (lf 55531042021443) (lf 53332690034775)) (node (node (lf 6789122479188201341064) (lf 3162383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 797232803100295312) (lf 131953610063926) (lf 797232803100295312) (lf 797232803100295312)) (lf 8560226109437932765320) (lf 59930430971973)) (node (node (lf 12819095707) (lf 3342667) (lf 12819095707) (lf 12819095707)) (node (lf 66524279119897) (lf 136354743648356) (lf 66524279119897) (lf 66524279119897)) (lf 16040845519) (lf 61030076801067))) (node (node (node (lf 1679505) (lf 140203773485231) (lf 1679505) (lf 1679505)) (node (lf 8486285992611741450374) (lf 13422362631) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34638576148511) (lf 123709622395033)) (node (node (lf 117108257235091) (lf 69826371108926) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315234853) (lf 117657945423896) (lf 7315234853) (lf 7315234853)) (lf 125908377215173) (lf 105784551419033653416149022)) (node (node (lf 120407194837147) (lf 3162395) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834773) (lf 116561655005256) (lf 33538661834773) (lf 33538661834773)) (lf 129206375243971) (lf 129757741613220)) (node (node (lf 123705863954585) (lf 3342687) (lf 123705863954585) (lf 123705863954585)) (node (lf 1116994424628641944) (lf 139654620758136) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 123709085573321) (lf 1941613)))) (node (node (node (node (lf 1335431) (lf 139104396091627) (lf 1335431) (lf 1335431)) (node (lf 93469629776035) (lf 11274616837) (lf 93469629776035) (lf 93469629776035)) (lf 855787295844155546) (lf 102157552558725185994768402)) (node (node (lf 1433735) (lf 16175177961) (lf 1433735) (lf 1433735)) (node (lf 97318121824393) (lf 16912449543) (lf 97318121824393) (lf 97318121824393)) (lf 4228358193) (lf 122610245001371)) (node (node (lf 84022336846697872777953286) (lf 16712081633) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468971) (lf 128654135607336) (lf 7449468971) (lf 7449468971)) (lf 127008023109831) (lf 9371950412022486253726)) (node (node (lf 6241394717) (lf 3244331) (lf 6241394717) (lf 6241394717)) (node (lf 279253966913945638) (lf 139652204838996) (lf 279253966913945638) (lf 279253966913945638)) (lf 7315628109) (lf 136904835916005))) (node (node (node (lf 73735) (lf 9298240007368016167084) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 15033171973) (lf 99517413499043) (lf 99517413499043)) (lf 8389107757) (lf 14295793812)) (node (node (lf 1543675923) (lf 2039991) (lf 1543675923) (lf 1543675923)) (node (lf 58827831877675) (lf 14227767313) (lf 58827831877675) (lf 58827831877675)) (lf 6644359235) (lf 53332555767885)) (node (node (lf 252219172996694036) (lf 3318163) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 3288719405) (lf 136351522422836) (lf 3288719405) (lf 3288719405)) (lf 119310502125765) (lf 15101206689)) (node (node (lf 2080595991) (lf 3195205) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136309) (lf 138553095848026) (lf 66524279136309) (lf 66524279136309)) (lf 6375989319) (lf 136904835670185))) (node (node (node (lf 7379454313395251101828) (lf 140203907735787) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10846892702916925472774) (lf 1187847) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1135011022027194524) (lf 119311441764505)) (node (node (lf 29139004465171) (lf 8389492828) (lf 29139004465171) (lf 29139004465171)) (node (lf 1053944579064430763) (lf 16643981329) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042086981) (lf 53332690001999)) (node (node (lf 7969822190145161576584) (lf 3293455) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691421747) (lf 109963645616186) (lf 3691421747) (lf 3691421747)) (lf 1663051) (lf 486445941139456068)) (node (node (lf 14966841503) (lf 3342673) (lf 14966841503) (lf 14966841503)) (node (lf 66524279021593) (lf 16108011632) (lf 66524279021593) (lf 66524279021593)) (lf 62127843434573) (lf 495455339819909162))) (node (node (node (lf 1417373) (lf 9372026984762097385646) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 14362001415) (lf 1384489) (lf 1384489)) (lf 69823216672815) (lf 9150562459341049888920)) (node (node (lf 99516339658901) (lf 2089151) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 15436283928) (lf 11611234469) (lf 11611234469)) (lf 8412670170696942895236) (lf 123710025195727)) (node (node (lf 102815008776339) (lf 3178785) (lf 102815008776339) (lf 102815008776339)) (node (lf 270246767524986900) (lf 125357748158536) (lf 270246767524986900) (lf 270246767524986900)) (lf 129207314800843) (lf 128108608413863)) (node (node (lf 1008894837821505680) (lf 3342701) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 34638710399003) (lf 132505178579145) (lf 62129722712109)))) (node (node (node (node (lf 1597603) (lf 130307900350669) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 12214255621) (lf 29140078338083) (lf 29140078338083)) (lf 4094124085) (lf 46734814781461)) (node (node (lf 1695919) (lf 16175145169) (lf 1695919) (lf 1695919)) (node (lf 128104984289445) (lf 10200743953) (lf 128104984289445) (lf 128104984289445)) (lf 34088887451696) (lf 122060489179290)) (node (node (lf 100615582834835) (lf 139654890127584) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 139649252048936) (lf 11879702699) (lf 11879702699)) (lf 8486466157489772093574) (lf 53332689952801)) (node (node (lf 10805813403) (lf 3211569) (lf 10805813403) (lf 10805813403)) (node (lf 279253416822489110) (lf 15436791894) (lf 279253416822489110) (lf 279253416822489110)) (lf 14027432133) (lf 132506789404873))) (node (node (node (lf 1122439) (lf 9298240007367613317292) (lf 1122439) (lf 1122439)) (node (lf 125905692598437) (lf 1884165) (lf 125905692598437) (lf 125905692598437)) (lf 95509714816837451367415836) (lf 52232641372183)) (node (node (lf 1812127763) (lf 1892567) (lf 1812127763) (lf 1812127763)) (node (lf 10994736874783114616866) (lf 14630469649) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624713411) (lf 68725987057693)) (node (node (lf 88520954929301) (lf 3211529) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695672361) (lf 109963377180726) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035271) (lf 6778806307)) (node (node (lf 6375596055) (lf 3162439) (lf 6375596055) (lf 6375596055)) (node (lf 31339772715033) (lf 128657893703776) (lf 31339772715033) (lf 31339772715033)) (lf 14027448523) (lf 9150666052579047833768))) (node (node (node (lf 237573) (lf 132507192058063) (lf 237573) (lf 237573)) (node (lf 127004935774371) (lf 10201653272) (lf 127004935774371) (lf 127004935774371)) (lf 4228341791) (lf 119311441666201)) (node (node (lf 46731190542357) (lf 68726725247036) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703019) (lf 17046683665) (lf 3288703019) (lf 3288703019)) (lf 112713432342723) (lf 69825498701855)) (node (node (lf 50031738724379) (lf 3227925) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959873587) (lf 123157785346106) (lf 3959873587) (lf 3959873587)) (lf 58829979607107) (lf 486445941139210276)) (node (node (lf 53328528793625) (lf 3244381) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107875993) (lf 131957099724906) (lf 101717107875993) (lf 101717107875993)) (lf 53331750395977) (lf 131407546245291))) (node (node (node (lf 253969) (lf 62129856946225) (lf 253969) (lf 253969)) (node (lf 57727649128487) (lf 15033171975) (lf 57727649128487) (lf 57727649128487)) (lf 105015911309471) (lf 52233044189211)) (node (node (lf 6641530511650192507012) (lf 17114718399) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685025453) (lf 138548666662936) (lf 12685025453) (lf 12685025453)) (lf 47834058006599) (lf 123710025162911)) (node (node (lf 837756402579759250) (lf 3326241) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447589) (lf 136352864600136) (lf 103916265447589) (lf 103916265447589)) (lf 1053962173398221003) (lf 66528037642341)) (node (node (lf 2617548835) (lf 3309935) (lf 2617548835) (lf 2617548835)) (lf 2287666513556575436826) (lf 8855378520966094717072) (lf 68726792478797))))) (node (node (node (node (node (lf 548883) (lf 68727060930637) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 1105925) (lf 3422871587) (lf 3422871587)) (lf 279255615845777434) (lf 5704933395)) (node (node (lf 647199) (lf 508967238281003056) (lf 647199) (lf 647199)) (node (lf 3837174995301750325256) (lf 1884295) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200551833759) (lf 52232909905947)) (node (node (lf 47830433718291) (lf 17114833121) (lf 47830433718291) (lf 47830433718291)) (node (lf 8707709976289488486564) (lf 109962437656616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113812943986883) (lf 122610245099679)) (node (node (lf 1286173) (lf 3162407) (lf 1286173) (lf 1286173)) (node (lf 103366442524820) (lf 123159530176596) (lf 103366442524820) (lf 103366442524820)) (lf 6241755211) (lf 57731139051561))) (node (node (node (lf 303109) (lf 132507057823949) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 13422862408) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504349) (lf 414377900465750036)) (node (node (lf 401425) (lf 811091) (lf 401425) (lf 401425)) (node (lf 8560118009301034123428) (lf 12080783412) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 68725987057755)) (node (node (lf 7896026205551422750854) (lf 3195139) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226795) (lf 117659824472116) (lf 12819226795) (lf 12819226795)) (lf 44535120453641) (lf 53332488618016)) (node (node (lf 12684861589) (lf 3309875) (lf 12684861589) (lf 12684861589)) (node (lf 12819292327) (lf 139652339056726) (lf 12819292327) (lf 12819292327)) (lf 5436465227) (lf 136905372803301))) (node (node (node (lf 40134926082057) (lf 69826572574799) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 16107217008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021021) (lf 122610110881991)) (node (node (lf 10134659219) (lf 2040041) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 15302008932) (lf 129205167038635) (lf 129205167038635)) (lf 55530236715075) (lf 105181121517887267174711324)) (node (node (lf 101715094446217) (lf 3260685) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030849709) (lf 125356540198966) (lf 132503030849709) (lf 132503030849709)) (lf 128106595131529) (lf 59930162520133)) (node (node (lf 12819112095) (lf 3195211) (lf 12819112095) (lf 12819112095)) (node (lf 8120639541) (lf 15436906596) (lf 8120639541) (lf 8120639541)) (lf 16040714443) (lf 61030211084331))) (node (node (node (lf 9887797121271134814212) (lf 131407411994831) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338427555) (lf 12214255623) (lf 127005338427555) (lf 127005338427555)) (lf 8523341871) (lf 119311307448473)) (node (node (lf 83418980840616371454885892) (lf 8523726942) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094042157) (lf 102264782405656) (lf 4094042157) (lf 4094042157)) (lf 125908377182403) (lf 69825364451359)) (node (node (lf 10404369013426501156891) (lf 3227927) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 92484965266054652776169490) (lf 136351925076026) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 120410416455883) (lf 129757943210180)) (node (node (lf 6509830169) (lf 3244383) (lf 6509830169) (lf 6509830169)) (node (lf 136901614182553) (lf 138554572243056) (lf 136901614182553) (lf 136901614182553)) (lf 101553901283135817486237712) (lf 1071986469458493610)))) (node (node (node (node (lf 1335429) (lf 110016382146554406048989228) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 1187973) (lf 11208532131) (lf 11208532131)) (lf 105015911211163) (lf 5839151123)) (node (node (lf 1433745) (lf 16175194349) (lf 1433745) (lf 1433745)) (node (lf 92919941079177) (lf 16107233392) (lf 92919941079177) (lf 92919941079177)) (lf 1144019321196232862) (lf 423388948615217178)) (node (node (lf 47830836371475) (lf 16980582641) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228259887) (lf 123156577386536) (lf 4228259887) (lf 4228259887)) (lf 127007486189767) (lf 8265145767599913156766)) (node (node (lf 6241361947) (lf 3326247) (lf 6241361947) (lf 6241361947)) (node (lf 1499191) (lf 131955623329876) (lf 1499191) (lf 1499191)) (lf 7315529805) (lf 66527500509225))) (node (node (node (lf 1351813) (lf 139104127590605) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 14362386518) (lf 95119098552483) (lf 95119098552483)) (lf 4094074925) (lf 118761551593620)) (node (node (lf 1450129) (lf 2089209) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034107016) (lf 12483436602) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 51133398294557)) (node (node (lf 18143619768329) (lf 3260675) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040583343) (lf 15436513332) (lf 16040583343) (lf 16040583343)) (lf 468418346611163144) (lf 15101321377)) (node (node (lf 2214846487) (lf 3309887) (lf 2214846487) (lf 2214846487)) (node (lf 3825655861) (lf 128657491050586) (lf 3825655861) (lf 3825655861)) (lf 5302214727) (lf 128108474212521))) (node (node (node (lf 110512261243017) (lf 13503521126143666798638) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239321546787) (lf 16912523388) (lf 30239321546787) (lf 30239321546787)) (lf 1135011022429913260) (lf 123709622509781)) (node (node (lf 1220629) (lf 16711884985) (lf 1220629) (lf 1220629)) (node (lf 129205167022243) (lf 15704662122) (lf 129205167022243) (lf 129205167022243)) (lf 46734412161093) (lf 53332690034767)) (node (node (lf 7969714099905612644488) (lf 3211535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1080961229026328720) (lf 136351656640566) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8560262138234951729288) (lf 59930430971941)) (node (node (lf 14966579355) (lf 3178833) (lf 14966579355) (lf 14966579355)) (node (lf 3825541145) (lf 138553766936676) (lf 3825541145) (lf 3825541145)) (lf 8781650092566125297862) (lf 58830516477995))) (node (node (node (lf 1286277) (lf 9372026984762366017742) (lf 1286277) (lf 1286277)) (node (lf 8486322021408760414342) (lf 13422878792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216705591) (lf 136903761928345)) (node (node (lf 99516339626131) (lf 69826371108926) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315365933) (lf 119856968712216) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 105785658228184424664121374)) (node (node (lf 102814874558611) (lf 3195163) (lf 102814874558611) (lf 102814874558611)) (node (lf 29140480991253) (lf 117661166649416) (lf 29140480991253) (lf 29140480991253)) (lf 129207314784459) (lf 1062977070777794724)) (node (node (lf 123705863938201) (lf 3309923) (lf 123705863938201) (lf 123705863938201)) (node (lf 1116994424494424216) (lf 139654889193596) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 132505178595529) (lf 62129722712165)))) (node (node (node (node (lf 1597575) (lf 132507057873101) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 11275378728) (lf 1351717) (lf 1351717)) (lf 103366643761306) (lf 1744981)) (node (node (lf 1695879) (lf 132507057856689) (lf 1695879) (lf 1695879)) (node (lf 101716168335497) (lf 16912539772) (lf 101716168335497) (lf 101716168335497)) (lf 4228358177) (lf 14899962058)) (node (node (lf 84023517438318590189256710) (lf 1144052860462170336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243495) (lf 131952670539816) (lf 4228243495) (lf 4228243495)) (lf 7896134315035445444742) (lf 1843297)) (node (node (lf 4093878293) (lf 3260715) (lf 4093878293) (lf 4093878293)) (node (lf 279253966913945622) (lf 119861129461846) (lf 279253966913945622) (lf 279253966913945622)) (lf 14027432139) (lf 128108608659657))) (node (node (node (lf 188423) (lf 8855504637150434525356) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 15033475168) (lf 125905692565667) (lf 125905692565667)) (lf 8389107741) (lf 118761551593620)) (node (node (lf 1812111379) (lf 2089191) (lf 1812111379) (lf 1812111379)) (node (lf 58827831894059) (lf 14228267092) (lf 58827831894059) (lf 58827831894059)) (lf 6644392003) (lf 68725987057749)) (node (node (lf 252215324504653832) (lf 3326211) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 3288719401) (lf 138550545711156) (lf 3288719401) (lf 3288719401)) (lf 128106595147973) (lf 1013431976446263456)) (node (node (lf 4228112411) (lf 3227973) (lf 4228112411) (lf 4228112411)) (node (lf 3825655849) (lf 139652607492186) (lf 3825655849) (lf 3825655849)) (lf 7449731143) (lf 9150666052579048063176))) (node (node (node (lf 237585) (lf 132507192090831) (lf 237585) (lf 237585)) (node (lf 10846928735012479320070) (lf 1105937) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1564735) (lf 123709622509769)) (node (node (lf 46731190509587) (lf 8389492796) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944578930204834) (lf 16644186232) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 97926090784102505085681668) (lf 69825498701911)) (node (node (lf 7969822190145161560200) (lf 3326223) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959857203) (lf 116560715481146) (lf 3959857203) (lf 3959857203)) (lf 58829979623499) (lf 486445941139456036)) (node (node (lf 8191210140627843104918) (lf 3277139) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974313) (lf 16644882552) (lf 101717107974313) (lf 101717107974313)) (lf 53331750412361) (lf 486447590205374506))) (node (node (node (lf 1679517) (lf 1974385) (lf 1679517) (lf 1679517)) (node (lf 26940786663461) (lf 14362402902) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672799) (lf 9150593986187843141784)) (node (node (lf 117108525703317) (lf 17114718431) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992683) (lf 128653061865496) (lf 12684992683) (lf 12684992683)) (lf 8412670172895966150788) (lf 140202833862875)) (node (node (lf 120407194820755) (lf 3211553) (lf 120407194820755) (lf 120407194820755)) (node (lf 252230719546621972) (lf 15436677192) (lf 252230719546621972) (lf 252230719546621972)) (lf 129207314768067) (lf 16040911047)) (node (node (lf 1008894837821472912) (lf 3162479) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 33539064487963) (lf 132506252353741) (lf 68726792478821)))) (node (node (node (node (lf 873787397950718084) (lf 130307900350637) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 12214902838) (lf 55528894275619) (lf 55528894275619)) (lf 4094124077) (lf 51132995510293)) (node (node (lf 927837191354318982) (lf 16175145137) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160357) (lf 10201735192) (lf 128105521160357) (lf 128105521160357)) (lf 34088887451680) (lf 14698496154)) (node (node (lf 118207768879251) (lf 139654621692128) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 100067638165556) (lf 11879702695) (lf 11879702695)) (lf 8486466157489704943750) (lf 53332555735073)) (node (node (lf 10537361557) (lf 3244337) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091751) (lf 128657222615126) (lf 105015777091751) (lf 105015777091751)) (lf 15906513101) (lf 132506789404841))) (node (node (node (lf 1237127) (lf 1957999) (lf 1237127) (lf 1237127)) (node (lf 125906229469349) (lf 1884293) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665325) (lf 51682885648454)) (node (node (lf 3422740499) (lf 1892535) (lf 3422740499) (lf 3422740499)) (node (lf 102816082665643) (lf 14630920282) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 68725718556749)) (node (node (lf 84122774184073) (lf 3227913) (lf 84122774184073) (lf 84122774184073)) (node (lf 7583703085) (lf 116560447045686) (lf 7583703085) (lf 7583703085)) (lf 119311039013061) (lf 7181459523)) (node (node (lf 6375858207) (lf 3211591) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136297) (lf 131956428636256) (lf 66524279136297) (lf 66524279136297)) (lf 14027448519) (lf 9150666052578913616040))) (node (node (node (lf 630789) (lf 132507192058031) (lf 630789) (lf 630789)) (node (lf 100617059377319) (lf 11274616839) (lf 100617059377319) (lf 100617059377319)) (lf 8523341883) (lf 123709622493385)) (node (node (lf 46732801155093) (lf 16980484285) (lf 46732801155093) (lf 46732801155093)) (node (lf 3020251173) (lf 17046839422) (lf 3020251173) (lf 3020251173)) (lf 117111478853827) (lf 52232909938767)) (node (node (lf 50031738740763) (lf 3277077) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 125356808634426) (lf 3691405347) (lf 3691405347)) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 6509830175) (lf 3277149) (lf 6509830175) (lf 6509830175)) (node (lf 136901614297257) (lf 136355146301546) (lf 136901614297257) (lf 136901614297257)) (lf 62127843418185) (lf 130307900137643))) (node (node (node (lf 385041) (lf 62129856913457) (lf 385041) (lf 385041)) (node (lf 26940786647049) (lf 15033491552) (lf 26940786647049) (lf 26940786647049)) (lf 140200551866551) (lf 51133398278219)) (node (node (lf 7822122132367603810436) (lf 17114587327) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906250925) (lf 139648178307096) (lf 15906250925) (lf 15906250925)) (lf 47834057990211) (lf 140202833862863)) (node (node (lf 981871590655615122) (lf 3178789) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 138551887888456) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173398212802) (lf 62129454227529)) (node (node (lf 2885984291) (lf 3342703) (lf 2885984291) (lf 2885984291)) (lf 279256166205636650) (lf 8855446076609906966672) (lf 68726792478765))))))
set_option maxRecDepth 524288 in
private def p2469668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x344e3358ab70cca2acc3c38acf0e72216e3aa87f70fde2b6c4878ad28cd7180431283db819e0e221dec15b15460894553821b0446085c567873914aa282c0508069141e216c55d83bd15661994335866f156e2b0c54f84d5099a180468686230d72019c4a089251246002c05980ff07120f6c55583611159343652a8a0b0142034c06e8c1c877b056c55184d3156e19a454f80470cc22b0c26384d110b62aec3a98225154e086c1118217159e1ce41de88b515563434680838515b634462218aaf1a1f0d744564d0d83ce3432680c8d708360e121dec669153e19845618abb14aa282c050860f0016248c492894100ce078c54f8abb077a22d455543bd877a3402686c3ad07b62aac680c10d0271056e10b80af01562b2c0ad8ad70f46233c157485b8cb6194c55984d3156d056e5658217159e02bc055808f00d6056c68082a9049a097413182d3055e2b3c3a28d011a0a2b4c42d8adf075a2aac05880af011e0234036806b092211941ca88e906ba20fc55788a5182e20ea682c7390fde1df43aa4d018e721dec3cf87550fde2b4a0adcacb159e3414569815b131722fc555493583c2036c09a415b959622f40ad475180162624292ca05124d056e2928ac30ea21d4c5658275042e295450580af0156028455d8935049a07f415487a51566134426385e3111a22141728311108609544c3898913162494494892d1282249c4a880670016022c0f2811102b61b6423181c0926b2aec4628217015e02b405589350206043454f8d01075a0ed4157814d154e1e9407c86709a031d4c49a87391a020e542328c189a170794612cc250115342636587229a0309d452a8a0b06aa0e4c6808d0785d633f6172849c926b2aec56189350c821b5c60cc8b715bd24d645583bb073114963a88753159609d439c8a55141633f43d28ab319ba13442638ab70cc6193c54f8abb07820434292839911560d543218d010a460b944464525821a295450580a103fa24d432185230a4a2234442813702720b94188819104aa019c60c8986926b295450588ab0c1e0e5c00583171266095449a898c99fb130c10b80b1015e02ac15482af049a33f2682c2171596130c05880af01561e7c15482af049a098c5558d05158633f667e84d3156619b432b854d153e2aec27c8601021a190a682c74510b62b7c681ccb5117a2aea42dc0b1015e01b4035885b120a20ec4524d0184020d741b0822912fe24944918991001612ac3e88cdb0fad33fe17582e5094933f655b83ad14aa282c32f86630c9e2acc54f8abb098e04341cc88ab04020d841aa8643001614944918137027224940f0895901cd33ee2f1888499f30d6c06b860706ea066c3114cf786aa0e5a67ac1df08c6128a679c0db06e933c606f8c7299df107424f4ced91822aaa675c3c706ae10741b94ce9920a2b4a673cab30fde3372672c94100cd338e56f884115a533863008cdf81be188a66ec78319a9336e18a82ba984324946104cd98866236266bc0df06e93356269875499a7022c427895513d627f2668c401115a030c0b24ccf856a0ae4346868902ba05842ae85571839271650189c488a312f42cc84f6889f114403a844e999b1dac51d4ccb87923326023813a998f2e9c3298b94998b1b2c6594cc384b20aaa660c7ed0ecd32fe3668722997b29043fb8a3899770c442514cb988ca23a265bc7ed111132d636b8cb388ca23aa658cc75145132be1a0828898ab31540868a1d117e28f2656c23f0f561da24d5ca05135532ae0138025193d32a611f87ab10261da2648c5ab1921278e50189e292af27b449cc08b1272255a62acc551459329e2148400994b178c3924ca38c161b343464ca19156189264fc35506ed3276413807a9937204c4524c998fda235a64bc4ed0ecd323e4158c8e992b11fc2094c938656027a648c5ad11cd323e416807a991b13b43b54c8b89d218b2644ca0312d9321e0ea8490990b23ac2dc88e89907022c0b2894f12df28144b74c818dae23aa63fc63f0b6e239a63ec84711cd31ee37088ea98f3110c2094c7787061db263ac029004a31ce300862498e3108c46c4c6f8e0615d43504c6d89c618b2635c83100f531a636588e698af00a40128c5698cf1b444754c65918228b2631c6a711b13186500898a98bf10741ff4c5d863223a262dc35718b3009c0128376938328044e04c578c06189262ac8bd1479265e4b989fb132d314e1ab842906e531462698758989f0c2c15d4c4d938a280c4d94c4b8ed61da42d0882900f531263b587690b4213c2623c2cf0fd5311639c87ef0fa5310e3128759019e085c1c54c418e721fdc3e84c3f8fee302261ec59b05f201ea61dc59b0d3d30e60678622986f085c3b64c35882630ce0ea869a986305ec34d4c2f821a0e5a616c4d30c41306e0058227183530ae2238c1298531f943f583050b3601ea613c32b042930964a78c2380ce24a44a14c219246002a60fc0e1183b002c60dc067124630665018940982f237c2084c158efa1d5a609c823104201ea608c575181f1c2434b4c0d88de23a2605c801181310cc46b45078a0e301e2b884c0980b002c0458927140a253a601c94f0115300625e87e297ff03e43194bfd847e1daa5fdcbf517ee0eec11f8bf987a22c0a5fbc3ad070a2fd61dd83c7163d2fce5eb8bc70efa2f525f8c02d0192067c0be808d00f5) (q (ReplayFast.packedGroup 6 0xfb41c44497892e1c8a69fc3e901f20fb269ec83f11cd34ee3f687549a73037c1bb4d378bc61c8269ac8410fc62b3a699c41d080134c627c863e9a5f079c3914d2d844a0dea695c6010c8134a63b38ac69a4f04343204d238682221a690c6010c41346e42088e69a2b115c4754d1391622b2a688c1e7027533a6269862499cf1e0c628494189861892492c37b10b7106c47046f18c02188a0adc73902b61d5a0eec1dd0e4919ae033855f138a250232dc45f18cd182636b88e687e70d741cb43bd8bc622320f1c0af0156098c152415b959e056c55183bd15ae078c32d885b07e61bc454f8225154e106c3c283ad0436088c39c8d0115b6110c557866b124a1ce452a8a0b0142079c0f08ac30cbe2acc0238608924b127c252845f068233a456f46f18836089455387391a460f64555841b075a085c378844311562abc491c459072a09dc24e43f382b62a8c32d8225154e085c1f98a9f11b703e41c543f382b62a8c1128aa7042e0e2c1de8ad703c6056c551878510b60eb432d821b04462b3c39c8a551416028406788db020e0fcc09d81e703c22b0c32f8ab30c1318240058923124a250403387f9135313443aa4609898e13ec29643f382b62a8c1128aa710b6078c56783bd15ae196c3c283ad019e236c086810701e6086c11187390e8a295450580a1008e09fc0978ab30cbe2b0c68984a307e6182456d8ce7115a2504498c60d1841182630b8acf14aa282c05088d113521c8c392819b0b1a019c4a08947124a24c449189ad13be002c21e86c70c120fd42ae8692935301b403586d715be2384482883687e7115c5678a5514160284048808d00da01a41f98aaf06ce268c4d28925126225044d4892f0016129c2bd8ce7087a066c209872302fe3436365869699cf1ce43fb84370eaa23542c8806691b70eb409b8135008e2acc32f81e71585216e0ad8aa3044a2a9c10b83850cb6078c1de8ad702b62a8c10b8225154e216c54f83d511b62b0c32f8ab3008e0e240678137021a33465558c43917e2b2a4b6c10d125311641cb48db842e346a42dc0f9071119ae30789268cb70ef456b81e302b62a8c3c28225154e086c1118217159e01a45078ab70c02346446d8ac30cb619ac1c4838509a6033c20d8ab30c4619b454f80ff07aa02cc42d465b959e056c55182230436089455383bd03c62b5c3c28ab71a32236c39c8601042e295450580a1012201b40348a0f12522b6c3788a9f0cb625b41c58c4301fe133400d80b30192002c2bd8923124a250403386af0d3e2afa32dcd190cb6188c2668d0c92db2b3c10b815b1546088c10d8225154e0ef456b878503c61ce455b86011a32236c1d6892915b6110c55788ad06ca106c3788a9f1586216c6828d2690b7086c1118a5514160284266861f0016248c492894100ce078442d492d84fe1292494cac3156e3464300873914aa282c0508069141e1fdc3aa8cdd099a2acc3368a9f1a1a188c360806712822494491800b016603fc1c5841b1a01236e39c8ab70c0218e410b87170ce624a431086230ea6033c1c4838b0de2106c46d8ada92531ce43008a551416028435b86b915b6019c4a0892512461bc43358385099a110c0058aaf124f0d9445646f182960f641c58d111555078e0ad8aa3077a2b5c1128aa70436088c56787391416028455d8ce7075a078c32e86550cb20f646908ab3156e2b0c55587ed0fee1fe43f7875315b62b4c37886a30d72019c4a088e1124a106c221890512da2abc56f835d08b232cc36e8cd08de3295450580a10c52188405d86050c06002c4918927124a24a44a089e500ce07940cb87270e46127c2eb846508c61bc20f1cabb19ce0ef456b815b1546089410b8acf0e7224b455b81e315b61fdc66e8ab30cae2b0c684c6b711a9078e10b815b15460894111821b077a2aec673892d156e2a7c56b8785154e2b3c39c809100da01a45078d15019e0dfc07f801b016603242bd81e31a522b0a0f1cd1914aa282c0508d2b099a002c49189251282019c35c81e30c46180c55f8d090d4134ae39c8d250ea934561de815b1546085c1128abb19ce24b455b8d2b1a2a2b0a695cad7159e1ce4694c657156633743f78d2792262b4a68acacf077a2b5c0ad8aa30f0a085c11282231576339c4968ab71a322a7c1d68aa714aa282c050838b0836345422183ed01a6037455781e7071e019c24f84a51282117413f89250272258c08c492d953e2aec55186170ca2193c5598ac3125a0fb2692c7ed11c1348e56d8d018fee235a496c047075a2a9c52a8a0b01420e3c0f3813b0272033c05a838b0836127c25281bb066e04644b18967124a24b44ac895101ce022c0cc85d70e4d339e0ad8aa3044a2a9c10b8acf19ce2b6c3fb8d009a43197432a8ab319ba2ada673c15b15460ef456b8785044a2a9c10d8223042e2b3c52a8a0b0142339c54f865d0caa19645598ab71586134c68c8389019e18a43128d1f8d72347630286071839339e0ad8aa3077a2b5c1128aa7042e2b3c673864f15860e1468dc3db1a2b106c6894ce7844a2a9c10b8739156e0e1420d83db1a2634545618ad30cae339a68cc7390ff2345e26a87549a2b344c4898ac29a270f540f3885b894a09fc09d465b8e721d5431486210ff234521dec15b154608945538217159e1ce41de88cf1a262aec32d8ab30f0e216a68ac6051a19) (ReplayFast.packedGroup 6 0x1df40ad401f948e007a52eca2f14d129665158a6494af287c5304a4f949e2972519ca3714b1283e5258a56940f294c5034a0594862812501ca271405280650d8a0093f7284c4fd49ef947e27ba4f5ca3b13d5276e50b89da93af288c4eb49cb9466272a4e3ca0f138d26c650689b0807b00ac01e4033941200ca4d3c021134d027e0178dd680ab00ac02a405180560142029c02b00a5012e051804a8093028c024404d81460132025c0350095012601a8048809b00d40264017802e027a00ac015013d004e009809e803f2a3c00f4a6994ee007a532ca73003d2986534801e94bb2a5c00f4a5994fe007a52bca93003d281e54d801e940b2a2c00f4a0394de007a500ca65003d27ee52e801e93df2a1c00f49eb9506007a4edca61003d275e535801e939729ec00f49c794b2007a4d8ca57003d025604a801e8127024c00f40438086007a020c041003d00f601e801e806700cc00f49a7940e007a04bc097003d00fe01f801e80cf26c4033400b9362002a4bec9b112f925ae4d8896a931f26c44c7496193622582045c9eb011524ce4f58932934b27ac4e5494793f6251a49bc9fb126d24be4fd892e9257280449549839402260a4b3ca0112cd2576500895c927f280449f49a3940a276a4c9ca05138d26465028992930328144c0495b940a256a4a9ca0312a5261e501899092c7280c4c349559406258a3a1c9ef0e8518564eb861486cf26941b3495393460d9a4a5c9a706cd022e4aa808a928f254c04540679296019a4a2c94500cd24de4a38066801724dc00549339266002a497c92f001524ae495800a8b7f010c2df4935878a24d2337c3e70cdd32ae1da8caa822f00dc08b4343814e0d0a0f4c0a503d1039601280e481cf0094073422d804e08b2114c027045108ae013822a823300dc08c4115806e045212ac03904a9095e01c82568a0b00ec28245038076140a280c03b0a01136601484d889af00a426b44db8052136a2f2c0a90bc9012e011804a8093008c02445e9815217a22f3c0a90bcd0136011804c81c700940714dd785ea375a64dc7931935147e021851e8a2f010c28b451b8086146a28ec0430a391466021851889eb00c427a4055807a01522fdc0b10bf517fe05885fe8bfb02c42fe40fd805a03f207fc02d01fd04060168100869b02bc1a64351815e0d421a9c0af06a507c605681f083ef02b40fb4051807a01420fcc0ad03f1014e01e8052989f0b746274123807e048a092c03f024909c6020827084d701041354127807e049a278c03109e10d3e057834e849700bc12541f5815a07d2137c04104dd09ce020827284db010413644f7806213da279c03109e509260178248848b00bc1224247805e091a121c02f048507ce05681f29b2716646c9445180621142711c8a906be08a43ab4e21903a1da270fc1e7078a127a70ec07908a9386e2ba86969c3315d43f14e17849a0e5270ac57510ce1f8a709c04f0aa1384623a88e89bf3013c0ab494f8fbe1a7a4a1cdfd1096022c4a78a05128637e43ff87fd00cd383e275876e9c1b20743f185990ecd382e0e784129c13182c5c14e07902e206403d4e05858e1042701c19911b125364a6808a9c0315a43f14dff85f20b4a6fec6bd1bf710ec46c4df991ae235421d84390d76019a6fbc31b06320e526fac4770dba23aa06dc0db08760dd26f9c19906e9252603389eb129137c63708def8c1618fa6f6c8a70ea937ae3f888d69bd31a9c5c24de78d762352292c525001526e64f589b89bcb1a9c6a849b7940226da6f1c30f061a0e526f0c41b0821377e4558d269bbb27444daca051369376e3f78b8c9bb313e43bc4dd7842209226eac213082119be027866f02a9374e35388d49ba304345754dcf85ea10426e6c5f30e6d372e16784109b93085c1b94dc789c21d9a0f9c1c3033a07ca6e2c41b11ad370e40088d69b83182c5c24dbf902e1f8a6dec4eb0ecd327608183aa906b106420881a1185120a64148c9c906720cc03c8834937b280c4de4dbb8eae1d7439d84d69b731e046914db786ba11bc200448d80ee01d441b448b891a02642454d7f8d7a35fc46c4db588ee36ce37588ea9b632c3c5df8bc516ba0d0422f849c8b7f145c2df85cb114936be3518d589b5b1b543928dab8b5218fa6d4c07700f211326d3c1d5091d36961c48385034e03fa6d1c42316c5312662480310ed536861ae8d9f88b20e526cec2330ed1324e0208c929b3700b401886329b330bf42264d9786ae0d5459d46538ca618c26cac73917a52536501894c9b2712f42bd4d91805a00c431a49f7940627da6c7c08b022a254c4fd89689b1b0d5c1b94d8b89a614aa6c4c355185d361e3fb88d49b0b0d044464c9b816202bc4298c9a9b070d042514d819156188a6bfc1930e4535f641f87e49af7115c4744d7988ca2aaa69ac83f1a6935de05880af0fda1fdc4528853159d35d6023852c9ae720fc4744d719aa62b7a6b7c797159535b630586cd0c7d35ae55d88bd159535a645888749acf14a41444d378d9a34da6b2c23f0f321daa6b1c45f11d135863f78d5e82b72b3c3f7815a9abf1ce43ab4d5d8f321d9a4a8c9510115356e3c987669ab31b446974d578c1619026aac1e70e4d354e45b8aca9aa31fc446a4d4f8c16349a6a6c42911b1352e20d88d89a93200446a4d4790ea1f8a6a2c0f902ad350e1aa83729a83))) (q (q (ReplayFast.packedGroup 6 0x13b45c0878f1f1203947b780470a5a12d425988ac9f1302dc05d8405115a0c4c7bb4f8792de05927c2c3570852353446b85951d8a3e0c0c784009f071b0c49b89de9f0300544ed4f7f816e03927b1c015141d3c9e7938b4e98cb23ac1ab86d718ca31647c08dfd06ae3d8c01b839714cd319636b8c651efe3e064598ab89eff1b5c6fe8f63118229d2655ccab14393d8e36d86dd1a9a1aec7628c2318063d8c4744e9b9d360392765c6bb1d951916322863f018204527bec0e51ef702d430786409ef3175c3924f278dae3c9a7bbc7cb05793dd6012802318aa04da7b9c63117213dc6276862c9edf36347628f6d843230727b5c60f017a19027b4c4e70c593d9e1ab8ec506ea24dc05b897302c9185600280090c293d960d887229ec70d5c214831507fd3d863e682bc9ebf0d5c788837501b2059263fc6e918fd3d762db863e9e431b6c79044c9929a13246014f5b8e722cc27accb3110822cca7abc0dd02753d564a68c031dd63d2c311862109aa133467280d70a493d4e7a586208993339426485249ea31cf439d85249e9f1b5c6954f4d9dd6337c7a5c6050c0e14927a4c4c30ed53d1e4a68c0312a224ac6728eeb09913d1610982d09e8722cc5d24f339e6633aa7a0c41d1c3d3cfe3008ba69e7b11645a94f3b92e225cc49589370d6a132279cc1590d353cde188831905053cce47586db0dba23a47888219004e0d5c79982210432089401383570d6a3bac7728949180622b442683150e8612bc1ff83710c493cce7948f330c0a188479ac4af11593cce497892b12e625440b28f31862a101a797c15908013cb64a68c0319ca3bac26a86289e5725344a88c0319ca3bac2648f29125539fe1ab82250f0a3b9c73f4f298c0e036431144c98c0a13243104e81872e37dc74081169e4f23045d14f258c423c8e261876c9e4332443904f1f89a61d724cbc165132e0af278eca3b103620945218841148d3c6e5e5884117913c6639c8b9e9e2f0b143f24f15883a3c4e0ef849e9e230d5c2138f0f81c20dd2786c01700260102785c047050d1f663e985890fb13c264b78991057a101405b81649e0f204c7814f05808e14c2781c7930ed13c0640185e111093a9639c884d1d493be61ab845f083a3be277fc2251b193bf6112875c9df7019c4f086c699070c546414ef986ea100424e8e1f093e02dc0c4833701ca25744a84ef78b8a364a77ac73b0ac13bce37386e51da61d042928c0308e23bc642688e89ddf0f2c3018ac1146a29f41ab8225115a3ba41bb873b0e7a038406c8c2119ca3bb63558e7a9dd71ae435a8c229dd30f2c762c3571d893b9e1bb861d914e18743ac4ee58432088468e4ee38c0a181c6104ee18d6a3b2a76fc61312553b76408806713e93b6e25485049db32b245428c249daf1e3c5ba4ed58a461c82769c73f0c2222b2768c41d06e93b3e32a862c9d9b1a94765c5dd0e413b263b587670606090a763c34109393b162128ec384420dca12bc289050e07f412b4ec1937a26ca75fcbdd0bc62de275ec9c519c93aee26c80e312c226ea75cc4c3042e1daa75bc7a70ed13ad61a083c309393ace4ae89709d6311bc1cb4eaf9a4e2d32756c4ed17013aae3b4876b0fda20942768be917023aa63c5834107793a9e3fa8c229d4b1d5c60187f918453a8e239847118493a8622f8c809d3f0394497895e9d3b058460e4e9b92ba251274cc59519c93a5e2f1852e9d2b02f43494e93815202943924abf957e005c009801513953a4625a85a90c42148c2c58e849d1f0d5c4564e739ce6058a746c92b12e13a2e0d780bd0312058a744c4cd0a013a1e39e800a9d0b13644d98e83937a1402740c96712a1002e01d85af0a02002c4e14e7f86ae22b41bb8d8d0e761cf407080d9084a30846728e7d8d6a39ee26a86209cf31b345ac4e7796521b345934e75970e2e143668b829ce725bc6014e7192b6038a737c3d1078e2c02736ce6d077e0f2c58f4e6d96020ed45814a7b883a29ea735ce6b1cda2ea43708b989cdb1b4436b8b969cd72f145d386cd176d39a61ae83949ccf2f043538bb29ccb1164211849c9cc70b3c41a4e618bc2176c6124e5f96c6397622c84008a7f14fc2a188a49cb727ac6808a049cb3396458183d515c939661e083bf15c1395e5a587f7168d39561ea80470511394e5e8878516393946414807b09de1db2727c329065a0852726c2cf1c0e1f92725ce070fc539262e485c50981391e0e981249c8b2ef43538bae9c6b38d4721c45f11d538f671e8e4197c61fdc5e84e3f839e05f271ecbe31c622f4271dcd951c731fdc3aa4e378846340271accb3167538ce50289eb1c631ce43aa4dd79bae2f743fb8bca9c5f11bc4754e2d96c22d241ae846f07fd38ae04c87128e2300bc01683888e1b1c4404d870c9c53025c04987129c4f224444a87e29c4b1e043c58bcc80ab02ac02a4e239c462c0c1dc8ae09c470f3c1db8ae49baf1fc44008bc895372ee43538baa952f2bbc0868b4294cb299446a88d708522cac3538b28952712f42718a72950700645414a8f80ee05f2539c7e314e620f2545c76d14d708445354a87844a314a541c0f314ff0e241c383010489299653288d494f70d5c1e1822506e529de22c83b7093929ce3f182f90fd529be0f383cf094929ae17a824294d3300427785790fc529965ae86a716b529861aa8e2282b7) (ReplayFast.packedGroup 6 0x243c5f48341163a29dc45a8b5285030ec458e8add153229445e28bed07960a045ca8ab91cfe2f4255cc3b117de2f1458e8bed05022e5477483cb1572247c20e8ceb1ebe2e5410b88251e4a107436583570c02180c5d38bb70d360564200845911822d4a7afcadd1532294438d8eeb093e116422d8f8916a623045d34f3b8bc2164c4424f23842e3c8a772c74111592ae61d88bc5163a2fb448f8b9514a20d5c1e5841d06ea03647d28add1dd22a6467582191e76085c41283f111c236a47f48be315721c8c39081df1e4a33ac10c841d1f4a3ba41e583570c063b947af85d30802116c7954fe98eda1da444887a9180213c2784c6030c413aae39f88ac95731ad430d8945115a248e39f892a85030ec458e8bed07962fbc1ab891f083a3bfc5e88ceb05023fa455c88c112462d4a55ccaff0d9610741ab83cb06ea033c6758219042e3ba4412861715be2b7454c8a51178a294c1f88e6b174e19e455c86970d3618d447086670aaa16640ac81a109862e0403d82f71d562f8c2008f0908b603547c4852509f6183439f84b89d572b7c5298c2911223aaa784c1590db20fc4200845b1f12256c78480e50f8202cc6c9809b02f93fa620e8357163a2fb41e58375019e2f141f881291c3e11645a988c10d9639ac55c863509da19da140c3b1178a2c745f682811fd13fc61ab8fec9fdf033c3184fe995fe0f2c20e83571fd219547f6c6311fd7033c1ba4fe9883a0f2c1ab8aff0c2e2a645288bc5174e33ac1ba8219019e3dec3188667170229bc07289591842319627d8fe294df07940cc872285030f2c20e8eff17a22b7454c8a5106ae34bc0f38ee919d60dd46798725093e29bc06780d10b1a116422d845d050209fc6328f6f1f9e04e43088965180636b408c4f7789da3ada77dc0cf0c693ade328862c9d5b02d408b4db18caa18c2632c61715ba294477d85910b1a18d47828eac87630ec46328b0f1b622f0c75b8f769e633cc40f44eb7878610a446b87ed14f6314c5dc82171d6d3dde63283b11b622472106c20d1eed3f9e1ab8fdd8cfa10026d8cb0f07e2243c20e83c31b6131966328fdd07613f962cc869e9e870f2466b4c659e860ec422f83c318c93f8e306863e9fc30cf440488869cc302a47304fdf916222d45a44f4387623d0c7eece430dae22cc5854fd38c1622b27a1c3b11fa6390c36b8f429fb713e47ecc6010c7d3f4e4878fd29faf12d42804fd39fa63f5622f8eb49fa7117c6408fd191662e827e7c3c919e63b146114eb5883a3ad27e6c0b7080d3f2e20d83749f93170c2bd4f339e661a5a1d8c3b111a2246a7e3c4ed0f523f1640987669f870bdc3f24fc18d6e35327dfc6b901c21bc27dec5e10e413eee4c382bc9f631e4c41287689f3b1aa47ce4faf97be1ce45e643b18762390c7d88fae9f5b05641ab8fac9f73177c3f988849f5f39ac7d4c8bd1775349620d8d249f3b057434645878d1a161c34943b18762390a799c1cf0d3d3cc64a3897a9e4f1c942c687229df31e3c0238f9c9de712d431f4a9d917e2f1a1fac19f019203f21d8c3f506ae0fc454e8b1917d6117c7a086d117661b5c5d186cb1e4e2bec1d8865515712a7636886cb06ae2a747d78b0c953b2a741e686db0dba1b441fa861708be3bcc53c8abd1df13b6e2978edb0a613bce36583570d3605646994e97807600d474b8a6c9ddf22f45d64ab99b2218b4318869b0d2e033c0cf80c902fa12f42cc83750136023420d857b1826238254ec6d70db61b741fa8357153a2a5456c8b1b122e2e941e5887711822d442378c0d1bee3a041cb808b018202f44fe88ad080e1f344274a9d8db61b743688617153a29e455e8ef2953b1b5c365835707e21a6c34b81591e620f2c7778a9d1572230432a8aa90c5a18c46db8599019e2fc420d837711c208944188ac49e631b2c34d81590d2e364436b83f115462c2c57088c10caa2c0c31686311b6e12f42cc80f701da106c0be88e10136304c2bd442786ae109a779cfa916193bbe36b835707963bbc01b803914ea0e644608a669ddf0f2c36d86dd0c2e3be21facf3317862f047218b87161e2b0451a8a7d06ae3ee45d486e50dce3bbc5dc8fa51dd20fd4355867d18463e846018f3111d10fd63018b0f07962b0451a8a7d06ae3ca445686211de6130c5de881b0eda085c5358d8d0fd21f942aa883f0d220fd44744fb9961e0f2c5c38ac114fa19e47d2845f11d2321420e8c8386ae0dd420083ff01b206e46414f339f72390c3688a79157a2c345c28bb308be3cca7dccfb11c853ede40d88e0884f109c6f94fb58b2a308a7d9cc0313220af27d8c6cb06ae3ebe34d81591f5b117c6994f3387963cca7d5c81b0ed933ce1ab842719e53ea61e58ef89f4f02a405287269f4b0f2c7884fa38856235c17183fe9f4311cc2388c029f3f175c27e852e9f3b32442db852e9d630d747584f9b87fe100c1b281649f3322f45974f978b2e17ea7cac4231f27079c24f4f91899e14c27c7caa70026005c00a8a009f1b04ac3914de98d6e37a27c5c6a71a9906d60da80bd02c93d9e6a6842906ae0dd40678ec5172a3bfc5e88dfd15ba294435d8635128a13b44ae840117023d9c05b81b5035a039402381389f1306fc36a8c02896710a46a68dfd11ae1aec2148b951dfe2f441ab8add153229446c68ec506ea08644a28949019e25744cc86350986)) (q (ReplayFast.packedGroup 6 0x44007800d0206049c0e5839703a2116420989d6a1df364450986631b3542c6016802b001a054c0ab81c5024d364650f800d0022003c1d783551b22293c87a90b0a197410c2924f1d88ca432a6c8c00d0022003c50f83af21de283c6c88a3706aa43dc20d802d11c2244c48387ed003e294c6668465217e0e5c86f810d14ba420451580df06ee3c7487cca0d141242ae4758c8512ad3c768558f1d11d143de1aa8011001e003466b90b0a1e322f44f74d918022003c00690ef143e0da409483eb06aa0ebc015802f03ce36441ca84a3049a0ccc15289db04f604ec06f90b09b2300340078011143e11945298d91145643c445c8a5ca1eb10cc66b50b3a16628da877c00d0022003c87788b314b943be8778a370022003c00690f1216143ce30586cd1a4d43c650f810d03ce0ebc06f8134a1df244450f8355075e0044007800d149e10cc878866121dd43c6006800f0022293c2198a1f06aa0ebc018802d0c6e43be66b8a2aa1db08941bb50eb90823112874c2211845439e425894c88ef11dc1cb81bd11d543964058efd0b222352871c0b702c5438621c8ff0a1bf11dc0848396935b24dc4d650ab8c0642aa86ec6bf11a9436e255855e9ecb1b647b250d98226190286bc6b71a9133363bd8031005e1df466650d58022003c00690d3916e27ba868c70b0d2d3c5622e8f14a19f211c37488eca19b128c0c9849c9a2f3d4468b50cb920e294a864c58b0b1a3482863d0c5093e06540c886f0a18b066c0cb86f0a187211c860c6db11cd42fe19c8df7110d31f63748c7ca17b108c46b50bb8852235a845c031005e422a85cc227085e0dca85bc2ed184911d623a8df711d142d616687e4a1670044007800d0d6e42c66c88a58a15f11941ca50ada14a2352855c8ad21531d2c31250a78c3e0dda852c8ad0e8e1882851c785044a1d5a850c1d5039e105284fc73b0e7a308284ec8a70c49426e2198374a13324545235097868229da84ac15702a607140fa5093902a1f8a848c0e1211f13542668c1ca11b3364500508b8fda2004844c76d1475421e3008d26a10b171434f41c9839207d2841c6d71c692376406843511b9420632786309abf089c6af507f903e207403d507d81f20e1a83dc07700ea20ea83cc41b071541de224844b00f541d60b9869ea0e7037c31250718bf21542837c4bb0a3d41b60868afea0d70be420b506988260bdc20c506783861cda832c413082e0c9c6ff5063847e1da2830c3410f16222a82fc7811c6132362f28c8d13a1417621b81e10949416e1cb904508c62532804c8d711aa10dc21a858d201141663ab905791520dca82ac58509ad414e5618015002628ca60dc21f1835414621c904f901a235a826c73d06b222b2824c03b18464122825c1cb024541262da9047837e300a822c397062e0e62821c60d09f6190a820c0d1207f0d6c1ba503d8ec21d8c2d1503b89d23ada81cc015002e00fa81bc7cb08093bfe1e58efea06b130c3164ab189de356a051c0a9014614c455850338dca239a818c6030d1940be06380fc9fbb22f45d24fb392262ed252fc2811f663b1458b845f14bd2a8681583fe94bf3f744758a5f142a2a8421483571a9a3fcc35f86c1184610048098c850372300a816c3c501c940ae0ff82df05793f7650a8aa10e2e3f744754fe78efa2c427eac20304553b167d982811faa3b127eec42906ae353446b8ff31fba1004403818f1f053e1606c892a9d8b390c22f8ad1148a3e141e184291a9a235c35f86c11d8a25244f98fe7150e203a7f3c357204d3e161e1871715a229142148d4d1fce3e127eec42906ae3f746a6502990022212813c3ff0f8e23a2810c16102ba03927d9c2811f6640844888b1aa04b0ce424e5023878a335a806d00d180540763c0901c92af255c37650219f660a044888fd517cd407e25f85c30a2d40761128d609fff346c5e94fb386ae3ffc58d8aa114be2c6458b845f083a23ac80988e9190a20fc4208b151f662c4440d901b8fca0ac41ff4fb3883a0d5c67583ff0802087c11381b91f65406606c8f50a02f273c2f250158152029c445501388e2404642488e898d720bc635500f899e14aa806cf511159402e01d80370c8540262f2806713a9401e26a88031df940063f787549fff0f0c7218fff200140164a38c0313d21bb43018c232007133c3558620a0030f0c1ab8be5151a2914568845f083a3b14675837508020ffc64288e9043206e405b818b062a022c4a38c030a4a26644b982bd1da605927ffc45f083a3b1a7fec65f1ee13fee35d880711a93fe635e8ff7885a23627facd7f1d9633927f9c42b1fe3202446b4fef86220c641434fe985da235a7e7c7ff11ad3e9645a8b1e9f330f3c7c4c1e709450a061408b2b1672117c6408f679f322c9a7afc62d1e4b12f4663c59909e532364da8c23044636ea55cc69b07ea18d2259c45f1f250a061d88b1d05020f0c58e84b3150e2f423d6c8b117b512ce5e284b31f822e52259c7ad163a12cc5f6861715ba2a645288bc5157219a46638aff0db21b5464686bb1a9932367e78c0308b63d0255cc4291fe11eb658e84b317da314c10b842906ae0dd43d68b810c2e2b7454c8a51178a3fbc3348cc715fe036c0688d4d0d7631947b747ad8f5a3232259cd4d178a0f2c7e086a709663d9a140c3b117de2ae41404e7f927e251255ccb1d083a) (ReplayFast.packedGroup 6 0x9d413d83ed025243dc0f48f9f145d1876008800f001a233c50787830e22294c50f8ccd093e2834504802109a618a431081911156181c302861d128a0e540fe892a999b01bc50d802d005e41e2513c7270b56179a441c011001e003444190e9149d220e6a58a370022003c00688cf141e294c50f8a4b0e2201bc50d8031005a00bc8868ccd07120e2c511841b06ba0e5c24e849f0682285c1f089fb021a04ac0978a5d0c9e195c5158a27147e359451d84d31b36220c2984d9b89a6427466e4d4b94a6287c388806f143600b4015802f221e106c24e849f06660d040ec81e7142e284c1f0814d054a040c126839a94a701bc50d802d005e41e46cd8a47143e1194529890d001a00440078a1f08b2275c0378a1b221a293c016802f1a95366e008800f001a287c0378a1b08b2275c8868d9b149d233e525806f143600b401788cf0711352e1c590b31a95366e84588d6949701bc50d802d005e0e2c20d8a1f001a003c0088a4b06ba275c8868a4f11b201bc50d802d005e0e2c20d800d001e00440378a1b143e292c1ae89d7221a293c6cd8a2b0d7e1b0478e8a5308ca1c445068a090042235c4748c8511d6127c24e831103660ba46124f1d94960034007801100de286c50f835d13ae443452790fd1b3628ac35b8a37221e106c006800f002201bc50d8a1f06ba275c8868a4f11ae1fb4018802f1e3a4222887c06f143600b4017838a9e3b0034007801100de286c50f835d13ae443452788d710023c72886c02d005e442e221838aa21327ec883c10d073543f60378a1b005a00bc83c88d8a1f313343104a4b80de286c50f802d0022003c006802f149611644eb90f90716106c2218a4f2166236287cca1f14961194529800d0022003c483890d149e007c874d08b00de286c016802f21ab37141c54a4b94961c460378a1b075a1c426c8c6ad11b1292e0378a1b005a0044007800d005e43545258d9107120e2c51b83e508363e4c4fd50d5918a287c1cb8395049a040c0378a1b005a00ac008800f001a00bc1c4838b0836127c24e81d9035e0ccc6f1814f13f60fb4086812b03ce09d41548a5d146e366c51590d5149e366c5158011001e003487c89cb0c0643a487e50f9806200bc379864d0e6e22f448988df0a7a1db43db50d5801a00440078a5d213222e487c8a52a133180c35686229b2301bc50d802d0022003c006802f07120e2c1f1841b13b612741a0909880df3644517806f146e43545298cb5143d3b0e2178ec2a20b1204208475189fe1d4412a4cfd885e33f41b95103886244060f2849ea1fb22e452946338caa18ca6c8cd9114260044007800d21fa43dc52c50ff8d6e336287eca1f1172294c232806f146e36441aa83af141a282401090fd1bea23ac4748c850e3637dc24f8c03085e3baa87ec63906aa28345048f291bea23a46428e80a1f70b3420c50f78caa366a878c983045501be0068011001e01bc52e8011001e003487850ef864a1f92874ca0d141222b4642839508ee25441048a42a16f0b343f550b1865e12427c8c2cd09021062037c06f116228fa677c6ad19b114be219849c80e30b4c20b406fa1de28ac50f87171b22284c1aa83af0022003c0068a0f00de19b45138cef14a63e447878f6d0a5e11846f184a303d225dc4bc893f00e13db61aa83af08c6044c1cb452fa1de28ac008800f001a283c6c88a1300de19b46778a531f22289c3008369141a2824016802b216224f460184fd0c7e190c2d581030a5e012413a83e90e660532110c2211ed942c650f83af06aa43bc5158011001e00345078d91142601bc3368cef14a63e447878a270c022834504802100e224ec49f894d09fa18fc32185ab022214ac26784c5128a1494217821d06e53c3e2188f0e80e30044007800d00e210cc4838a4e9f23289c3c48f1d921a291a038c37506e603645068a0900423c742928219043a01240384f1d941a008426284fb1a4214ac296858d21d2012213ec333049a00ac017877b04fa0aa450b4d258dd213f431f4cef801a003c0088a1f21de28ac1d78465218e0d541cb81131a4a33bc5274d25943e11941aa83af141a2824010843311d2302466c8373190a37dc35f90b699df0da450f8355075e11948778a2b0022003c0068a0f072e040c0168d91142600ac0378733029a0fa413a81130cda289c38b8913003e33348678cef067242fc692849c99df431c5068a090042300c4a6893b12ea01240f4849f085e01c661190c91f2101be1b48d91142618e485883e904ea43bc5158601143e18e46c88a1306aa0ebc5068a09005a00ac006807100de053c081812721ee41141cc86410c8606ac20d85b506e625440fe8a4398c20952037ca1f0022003c00681d900e601bc4eb4073875e1164677406f83b2287c1d7806f08363c7424f406f9b22284c0f681d921de28ac50f8355075e01bc0158011001e003401790fb093e0e5c1ca90c7094610bc0888113049a0ccc6f182a90ef6241c5298073082610440bf89130e5e1a5c470801f0fbe290c68bc84111d101ce52990fb141a28240378011001e0084039800d09220274193841702fe244c397869711c2007c2bd87ed219e3edc6018a3b1a2e308a87dcf1d143d01c650f83af1b22284c1b4807100de00b40158011001e00345278455086643dc0a781d9093e11948698a52a1ef287c31c8355075e)))) (q (q (q (ReplayFast.packedGroup 6 0x3461e4c4b801a312a03dc00d00f530a60068c28982700346094c2b801a30aa88cc35511593d3606f81e72166294c09d8f4d127a013288bc5a109e544562798634a2271b8447351118e7222b2887c66701f94436333814ea1a716642bc504787a63e4a780c1a102f9313e17a82d08f470ed46a1465d8b56411a01ecc4f001a1e8c50789c71826112c869800d103627ac40a801f0f46283c3be89c71826061c3f680331362269c4838a331176295c32e8885110e36e478085db06720cfc6728949007a2614530905a989f313c52b90f7917e27ba869c3ad07a60e1c07a89fa989f281c65c865da1a6281c232800d10361e8c5078815003e20fc1c789c71826112c41088230082010c50389ef0ef222f452e8c7b189e43dc4e58a031c6a1e9436582450d362fc41c5403d801a1df40c3803f007a00cc4d38885110e36e42f1833f13b6280c7308109022627ec52e83e101ea19740a947a39206003402088b514ae271c609844b102a208c40d8095007a281c1a78465221a0e1412282ad0f4627ba886c01f07ca0f8c4fd89db068224447cc8a32989f281c00f8c4f13d6206c502884111d227bc884c465117e295a627c00d003e1e242908a07118a0104021803313621d1462789d708be358c80988eb190a31ec41f86cb0dd6272c4f7808b0ef2263445f87bf0d36295c13a815906ba0eec7348407040a0952627c00d140e1fb44e380331362269c1f890f7110a221c2ef85d906720cfc87e808b1806266461181871826281439c8c450eae07fc62750fd8dd611a447650f7801a281c0498095138e21044f78a05182622fc52b849108ca31e463d81731395306e26a84cd183543d64298778a1df17e43ce854c8b6b190c2da86409e3b042c32081b3026909fe3ab822304363c74446827f027604dc0ca810718393c768778195026a04ec083827f1256221c4e98f1ca1df019c4a289d51256179408385a90c8543a6111821b183942ce10f835906ed42760868134943f037c50f508b90d242d2844c6e11c853c762d685e49d33011c7828f9f0a59352e4068d41886a235a666c6e11a35287e3c38a1e94a710bc113837a94970d941ff41c182be11740e04a478676088c1414a3f827209ec2514a3b886e28de35988d8945f1b9c4754a2b84da0cb48774a238d5a1882506c60b1419287e11290ed1152314250dc5d10666229250bc4c70e761d62509c6cd1ef528363708640941332442f448cf8d6e233a4cfc3391cc1233e87a88ab19bd220e2348c248e23182c36686408c3b1adc690430d8c0222b213ec6010c85081e34b806f8b9a1f8a018c1b1036623aa017c4c50c4900b63f68c08801b28fc45f800c805721046b1402187ae0e22007c317001d004610381fd06e5003e186849c801b0044006800f13de008451d8883148e00c401787930ed50086008800f001a220c5238a53143e1c440378a1b005600bc666849d093e0ccc30e8a031a8228bc01087b3133e0abc12683e1221100863888a530022003c0068a4b199a127c30e8a031a8228bc511849d04fa0ba45068a090042276c01683371456285c6a58a130cda28dc0ef88cf12a2251436a858f0b2a1c82467c011001e00344678a0f143e1c445298ccd093e09f424e82e90c3a280c5118d41145e276c19b802d1456285c6a586010f0a01bc5048021127e257402580e30c4a1d4c2668285049e24aa6a5c60114a6287c3888a0d1412008408681db1a4e0e6c32185b5049e253474c84c89a83292c008800f001a197432b89fb03ce28da511ca53143e0044007800d14961c441b08397020a0444509865d14b9285e008800f001a292c3888a5303ca431c51b865714b914ee1b08607115909f6008800d001e1874501871114a6292c666849d0666220c5238f1d049a09f44cf89db04ee1d5c51f87390f3a281442988d70ef2293c29d8815114900b64678a4b00de286c016802f0cce35024cfc02b005e1ecc154461d8e22294c008800f001a233c5078ccd093a220c3c18a231e3a0c3450b861d09a21d740fe827704aa0d0c630899e942f33345118f1d049a1c44529849d0666220c523802b005e0cec50b8a3f0f3e0aa230ec71114a60044007800d119e283c666849d14463c741868783093e220c50680210c3a0654611899d1a960d0c51582771e3d3c7650f8011001e00343888a5300de286c73489d711ae3c72511c011001e00344678a0f0f061c445298a1f199a127c24e806f141a282401082e9144606542ca894519ca260c844839b072a06bc454836106be24ac2638759045209fc19b85310a5a16a44a65089941a288c2ca80210e22294c008800f001a233c5078ccd093a0ba424f8195184627444ce878311060c346a58343145609ec26985310a5a1c7c7cfc5a90bd1288e3888a53143e0044007800d119e283c666849d05d21e0c24f806f143600b40178f9f0c3a13442c7880b0a62293c13d910d142e0e2451183e106ba27ec09783968c3b0044007800d119e283c6668f9f0f061c44529849f093a18746a58a589f3f287c008800f001a1c44529806f143639a44eb88d91e3b44345274d4b941a008478e8c23133a00b4017806f14360e2444188cf14960c341a1827507da198c6a581df146d3c7652581e503c228dc3318a129a9700b4017806f14360e2444188cf141a28240108ce5184625344bb899d0686) (ReplayFast.packedGroup 6 0x2a7c32b8ab30f12193c55b83d30e2e29540508a0b09a601b4470841b19422a9c2218aaf08be404c642849f093a06cc099c1e1067e4012036c4d3153e1fb446f8d9b0eba033c06f8217232101ae05680b112222b5c4838913230e1b2c39b8adf15a6023c046806b012201b43708abf182e2b1c0ad8133156e198c34d865f0d2e15dc27991150c6a1f7c1fa8bf122a6310c2484133815a02c44888ad7120e244c8c386cb0e6e0234047809115be1b8455f8c17158e2b4c37486eb0e2e29540508a0b0c02078c47081330836358c55784431f1e0f1c13f81290cda463c559846708ca134c8268c0312a218944b380d9022a432a13fc91115ae0244047808d1226241c8c38adf0dc22afc60b81e311c202b405886cb0e6e2b1c56981331ac62abc2218f8f078e106c30b863914aa02845058a9f0cea410406f8ca10a42456c1bd41e3815a02c44888ad7120e244c8c386cb0e6e0234047809115be1b8455f8c17158e2b4c37486eb0e2e1fb446f81e30cda2a7c1e98d7904fe244456b80ad0162241c48991870d961cdc38b8ad315be1bac374808d011e02443708abf182e2b1c3f688df03c619b454f83d30a421df452a80a114161d543ab8217070a46528add15b1835466e8548d3884ff244456b80ad0162241c48991870d961cdc38b8ad315be1bac374808d011e02443708abf182e2b1c3f688df03c619b454f83d30efa09fc3ab8d7991522b2c4c589dd88ca30ba13fc91115ae02b405889071226461c36587370e2e2b4c56f86eb0dd2023404780910dc22afc60b8ac70fda237c0f1866d153e0f4c29086010efa234452a80a11416085c6bc86250c461354266874b04fe2a8c4ee8aab07ae46567c7830d06b6306c1b5915ba2b624d24eeca55141611948638c2f0d8a44a44ee4d79819e037c8c841e38c2e2b5c3be8639156619d42698cdd1b3604a43ae80cf042e2b2c0f183ad1af246461c58aa6a31b15dc34b4d7994aa028450580d906e23d448c784671805078e3be875d042e033c094808f011a02441c68f8f078e3bf41b88aa3231e078c6bc515b8c0229540508a0b156619b454f810701be3384312837b2166133460d82250a4a065449e804d027534d61a084a48267238442488e50b7202b405886cb0e6e2b1c3be871714aa028420d8d3502521964336866315762acc55b86eb231a134c300894d07a2189449d8975009204cc44085309a6b02b40588737158e1df40ad8d350aee29540508a0b153e0f4c8bf849d093e0cfc1a0912f03c226046119115156e13543aa8ca10eba1cf41145115815a02c439b806d0cbe456c88a4c17815a02c48c386cb0e6e2b7c5699191156e198c34d8159182e206c7db841b232a20fc47287e5056210342018aaea32b2b7c04780911ac62abc20687e510ea22fc65c8aaa982f1a5c34d808f00d602440368acf1b2615ec4208635003a23a48ad8bf105a6115c60b5191a30e2b7c56991912329466656788e91ac6115c557841105621f548cbc5550d2d46565678cd12327210465c51918cf22b7c38b8a550142023c046809110363edc20d8c4315560eec232849d093e0ce41a081b3154632e42dc8939159627b43cc86ed20c646348c58f8ea31f2954050849d093e431c19c8f30a31b1ba43758a5501422394424849f218e3cc28c3cadf230e11946685185816202b48c28736a317037c6508f239e460dea8c4c78b1a45461e4758adea30b1bcc8ae8aba938f0b3c4e3518391d6239c672846708d2439a650c3cd19ae037c650518185d212728bfc7ed10fa238420d849ca2fb05ec20b517b8fee1d5a8bcc80b11a945de35888d49c0710ec701837aa2eb1ab46a851738d6e18828b8c6ad11a945be35b8d5099ab1dfc66a516d82f61a7a8b5c273055102be05780ab04c60f74156516986be093c8575167819e18ba1b3c92f06cd45962618766924b033c492516382ae055406381269983130c66088d4a2c318b455b515f87aa011c09b515da2ba2b2c47588bf1af1457605880ad0d961b5c39b8ac2a2b701ac03688e10d362fc422183f4a2b303e431851578eb222a41bb506f8aa241bc2a9515588462cea8a9c443082145463f787d0998f3004663514f803603fa8a6c2cf0fd145161c48385034e45128a5c385229310fc220807aa28f0e241c287690ed6069c2d09145860a01ea8a1c93913fd450636b88e70c7e16dc2804c278fb60c0c6138834a27f0b3443687e4a27b0b34208832f0fc944ee1879010826712742508191026607a289cc8d511b2201c2168ce499ab1fbc66a4edf8c223b7a89bc363115939ce3498689036e063c73951358c6a1d941c549a9901626a22ebcecb0e421c8c2eb8193184944ce55580150026005c52b51318e36127a897c8e9190a00c41888c02a25b2da46cf8b50a25700a4013875ca25314ec1af892aa24f019c4fa880ea24b1d2482b512381e603ec0bf5085a10a1a6a890ca9f002a005c00989faa23f0d541d78394a23b079435c8722a237069c07e5077867e30927f1c4a91fc500360069076a073003481c4c6b801a31aa83fc00d20fd3c360068f0c9ca300347284e4d801a3932731c00d1cc5025600680949c5300347144e4b801a392a049c00d012500fe006803e812f003404b4041801a0102021c00d008520a60068828906b003441a4e07801a381a6d2c00d1b49323e0068c8e987b)) (q (ReplayFast.packedGroup 6 0x282627c211189d412e065904aa31f01a400a8013002e27ba649c06919253c3600a8f0ca3171adc46c518797262fbc7a78ba4a30b090c3b6516189da18d28aec1e72139456e0868f4e9b4b006411c8da4a2871b4439151238866350e1d78d42a22b033c3144d0b83be342a865c8d90e460bbc01885d6a0ef1b44353872080d744ec035505d808e0f3c14440fd803203f2827c01b02f9401647986969fe3037c1d983749ef3108c84b4ded87c20e226bcc6cd0d1135c6232911e9adf08441224d6b888623824d6c9ad0879358643b89209a8b199c3184d13859e1f92681c1110731338e22c83f299a30f8433380f91bf1331e24f84a5061e0d0a565c8af124101a60348aca993737b43104c1986aa0e6256fc10902712b6e39e81fd0ead2b5e8a18850959f106c1c3406980d23062561c77d1ac12aee215904e956f085c3ab4ab3803603f2034c06915952abe2ca858f0e4d2aae1738342954f1b6c7bc4a9f8dba295623488ea941702d41ba48cf878a233a4c5c7f70e7234040adc7570836085c1c24069917e01a2058c80519c901a65658aab00d2340c56140ad908236e2055c6d11965028625f851880d72124445406980d22adc0358ab30cbe3342046c195093d01ae0468aaf00d22adc05880ad02b62b7c0358ad70cc222d4050406b82b62b7c0468aaf00d22adc05880ad00d62aec32788c101431cdc55586cb1c5d01ae055806b15b60234557815b15be117c2118069156e1c5c0508a0b22ba198c24f88d7153e07846388c7b093a16541748f8282b702345578069156e02c4056890b1ad622ec4798ad715561cdc055845906ba198c6178a9e811b02346b840ab80d22adc05680ab075a0f4c1e38a9f154e198c6a2408d815a02c40348ab7011a2b5c33087370d96262c473408d931601a455b80b1015a023455d864f18d21cda048c433011f0d541ba408d91c601ac462891910ee2b6c4c58069156e1c5c52a80a1011e0234048915d0cc61ca454f83d311ce23a487e86e90dc2115c2338c9b129a2afc4d1899b0d2e30c4663815b11b21654361806120ba06640ca8cc90685056e0508a0b083610dc21a841118461ff40ad8ace998f1ca4618869700d62b6c474845711ae106c8cc815b0821262e6638acf13162b5c485891519c5262e4c58cd19ad602b4058873722ba23cc56f498b9ae201a455b8663153e193c55d8cc7159e21344258acb1316295405084651b6a33446014cc79a2601ac56d890d15be01a455b808f011a331c3f68c0911ae2a9c20d8d6f157623043279081092246148918412998f20fc6bc8069156e14843f18cc71fe2193c6b78aba9fe301a48b04d799a26243456f8069156e20fc04888131ade2aec327918514d218b26b7cd13121a2b7c48a8ad700d22adc52a80a122ba198c54f83d3159622fc55584651b6a04346428cd107360c646014d139a2635c26a9c1991f05344e03588e31a262462549c4e71525334652a8a0b021a0f04821839706be0d842924c17803205f2569c8eb015f06ec320406980d62b6c0348d790cb219b455d8ab30c022b1c72a80ae958f10dc551c6c111b102be0348d790cb22aec3008d5315be01ac56d8d1315ae31fc6b781290e2e29540508a0b19a22b1c49b8c23129a25ec64d81e911d22b2c424831115a6128c1e883bb15462aac3cf80ae958f10d446b880d0ffe20245638acf182e2b4a668c0691a262b5c6b7806b15b604a438b80a1141625d467281e91eba0eec6684f5d886a235c17484a49cab1afc26786209af3354c56f915d1ad535be6a98adf08d223ac6a98adf0dd635aa621c3bb073528fe19c907684ff1d9c3b6829f0f79078e22b8d7280d335ac54f806b15b6185c047808d00d202440f186ad157e28fc56b890b122a2b7c5698c431556124462e8aa704fe106c2118aaf082605ec07f88cb070d09fe23283b911ae1fb44008ac704fe418c7638aa298bb0ee41aa89dc988728fc45a8ad6947f2a7c1e9806b15b6078c35f86ad0d8235ac3008a9f0e2e02845058c431556043469386430b6a35bc21a806713da28fc04284610dde31741cd4a3f814229545058ce520b60d7c4a4898d18464124601839b03b628fc12a4d77909238426b7c10d0b6a349c0358adb0e2e235c0508a0b1ade0ba40338c2313da35dc37781db08c6127a6bbca5501421194897849e9adf2954050849d08c211942318d29927227b43774ced886a3fc2670c0df06f532be2dc8f5c99372954050846708d2300a60bcc9b15952fc611c838a83c735ac300863900d62b6c30b81e315a624544868adf22ba19d431088d509861fb4565879d1aee34a24e3c78d12cf011c1e78cae84ff1e5456541e39ad6180454f863900d62b6c30b80a11416188c3108ce111b2235406e84c30b262a9c17787ed1002019c56389bb0eda1d9c10b823f0ef62a8c0f18adf04fe148456587950cea457213fcac71ade2aca0f1c90b15ae0f3c1a08e550512136409684a90c85056e2bb89c6826710d424e406d8b5616e4442406b8e2e02c4056808f011a02444888913120e2b5c569918715be1b2c39b806b157619643278657153e2adc559806d158e305c55f86e50dce04cc40d8acf232633b2099c8e107a629540508a0b0836462c5538443155e117c809849f02661272036c91315a6244456b890715be02b405891870d961cdc0358abb0cb2) (ReplayFast.packedGroup 6 0x45cc5e052b58ec6027400e88c10d2e1a6c45e8567081e13c410a87af04e14ace5d186d717814ac63b98214a53b23d495588f5253a2462957cbe115862f3a956c6d717714aae37a891ea5531adc5dc52a7870a0e2c1f080fea54b1ce43ac529997ce4a645f552a397122e345c78d0517214a865d1929f97362e846828b9ea53b4a742b39216a53b1a7420588e08eeb1d8c00e84f10b32167434e85cf081e146c3ba8214a52f4a5c59a529b97ce4a665f08d05179d4a5e5998b311a0a2cb294ac44700f54a4e2ce84f0a5232344471887712314a3e2c68f82a51b025c04a82d3140a01e4420857b18d21a5a945c173034e105a944c49108254a1e03d856f1c954a163f288171c0e47268a491c883970cac24840cb8396032c093528397b21ab45d6446d8f52325a235c46b08da300a92cc01524b118166288f290c521814310528188862daa93fd0851b261a7a93ecbed076a21dc20d891f00e60dd48d280cf025618c43318afea4f73fac31a52799a4218843018b96a36708c48d952778f5647e293ac799046631224d7c65522b111e64d78478a36b46d42514e9d82ba3a72763c3d11d8d18ce07c8632a4e724145a8527182f2463a937cc8902c549b63518cdea4d710a46f55269920a2f52933c9a1198d49960f384331816331a931c25f07554986394862ca4bf04841d5525d8aee1f8a92dc1e7178949660098017140d495e683833b05113d5e0f08f56a4ab260c4a252538aee4782928c0170026005452e524f8d4e34ba08cc0b5023149362108e60a497129c2b052498f162c4a79ccf3908013e7e2968f9f0a61491e03d84ef0c59491603b81a30bfa1cda921c7290c6149063318630a47f015433881528a1b1434326523d80aa054c0a687330ce148ee5ed8b1d167235945e851d78df2475a91cc859246f0d2445250e7909a439a807d0c9201d48d62218d6b070e03d464744978dae1adc46c8497190148ce356869086a3027404d807b02fe15d4918835110660c1a918c89f112a0c1a917c6030d46188a7dac69b0d2e05cc2b7807a8a5f10cc297849f18123364174912f032a3ed2702c4451c0948b61eb9144a4570f4c1dd8ae4992b106c20e8c9516c1469e35191a6a4530bdc16a522783da121c09081d6a44b08cc3b5522386823e62910c2310709487e42390329f7711647dd42cb85960052134c26904b61ef290ecc6b11c1486e20b81cd02fd48660f88736a42f238490ac4472427111403d521188ca2d02907c3851a7e0e2a669c8e9190a334a668cb2f17162c4c57a8cd116ed46061779180a2d30edc8b4520d90ae2164009520b81da3512904cbc70f0a2c4a613cbcf0f0a2c6a034c069184d45160349144a29701a48a5514780d2451a006c069001931ae0348c6aa0ff01a483f4e5180d23942726c0691c99398e0348e629c9701a4725401580d20052009c0690025005e0348016905301a4414483580d220d2703c0691c0d323e0348c8e987b01a461e4c4b80d2312a028c06900a1014e034805280f701a403d4c2980d230a2609c069182530ae0348c2aa40f1e7442e850f0ef148165da8c7b17dd480e0348f0d0026005c00a80430ef1480640a87e6a2f71ce48bd51ff860209228fec3c5208147ee181838a9ec701a400b8f62a3f301a411f90630ed616848a251f796a647d645f8bdaa3e711945f451f188ca0e5a7ddc3bb1f7545260349148a3df256c4bb51ed88b23eea8f5c06918261f928f4c06900f615ac34b4f8180d2005c7c04123818e048a705c1d51c15479e1128758a3cb18c431a865f09e5478e0348013002e00f28f0c7e90fc60ca416851df80d20054009801713ad477619382d0a3b7170c25f8578a3b300742b982d2a3af01a42b7807b23ab05b434d51a1839646828e9c8990e6d47460d181f0a39f07548e54d8b8f06362a8e6c7391a021fdc6c3884d0eae26a40cd82eb126e308c4ef8c030dba1b9c36151cb839a1a6a8e4c173082d471e16387e4a38b0f4c57151c387822c7a8e0cb3507762c7a8dfc4231b2146f621a833f093946ee2ef84d10a55438e6728945129a260c53090be9f77108c1ae8c71217a3fcc734840107fe16540c787f119ca003c1028fba83731a4434481b921c5343e3008d0e9f2f16f47cb439d88de0d741ce51b98236024a8dbc2f3069946d60ef8e60a367097415551b1860210428d7c0690aee15bc0b9817b00f6309c04a51ad91d6239c344831b0b66334a8d5c7391c7146a6590835d163d469e3668720a34b0ebc49451a396be089458251a1819605f27cacb1f15c62c841dc84591f29467e66c8b2ca07301a40099038919f2e2c5978bbb119e2bd260fcde9170e1ab45d446058c0a087c60f45ff8b7a165c2ff519d88a21a5a8ccc1a708a946560348015002e004c527454f8a9e15442ce84f6a3230cb4786c0691e1945466f488d49d23229c7484ec584ea3b1282fc7ef20bd335e1e68cd694bf238c52f43b186d20ec24eec3b913b938ee3e08e3a9b130ecc6c44d5f8ff6357a438c069033e01ea437c86f013a21c2646c0a9191944a645491289d8b238c76250e9804e43a260dc0271835297e1b48a5e8763238c1d84ed9947a3b62803c73922a13b0e1e18ec29563209c5584e878f02401a005c4b1001512de25b8e8699ab1ce466a465d8152197282ac4ab20a90836171820c9e8b0c947a240a18b86))) (q (q (ReplayFast.packedGroup 6 0x240497391dd06a2463461886972396025c9918797231d4cbe45b918ea1ef45241c54901a66224048e791dd265e43dc95c848906a2115c99984df25c94cce792869f081e1fa2998c8fb265f47742448351231a30c47da82c7265e1f940f18a06a65f12248ee932d9f6a0b1c47c87e492034774244835108ae114496d916d0d2e4cb43f189010b9a005c972532d865e300404a51dda39e122497391dd091d4cae00992e4a3bb473c244835111f64b9c34d932b02fa01d48ee87e511f2123a995ce1b002538ce9918e3309e14c4e34b869b1e4a4c1496750f7a5ce12227f2cb6b16720d5c1ba4e3380f24782244c4891c6623842058445088e3f9403d4e3386a238cc244845721ee139c93f932902f623fc972d2fb140d43de1a88e330ec61224989932b25ca43dc2485313813a0c9c1908d9322da1a7c04a840b02e6139498950f7a6564ca4972845708f643dc3cb84e113de4ae600985c522d943de46086cb098643dc00b86f511d64ae45f750f7a64645b487b532ba5ca130c24093290e121bdc38280170026465492890530c3a2962994cc3125ba1a5a993d30524fd49ae5b38bdf24d62faa992cb6106ae10a481390baa63b4ad4300931ca2df2fbc5f18b9517d245bc5e2531fa63e2da27accf5916714c8e2cc84bd09e149ae5f2926b16694c865b38bed14be2cd298dcb67166a0d5c2005313860e01ea244d3130d9612242458457117e4c6a98fca5f166d4c763f88b9ea63723ac5ed5313a5ca1224989848e94233dd4508531997c61fc45f4448991f6122298bd29d16b2349c573530788461002972c09b1b264b6a699c3571a654b8e1408b6a98b7316c510448991761a6c34b81cd1b2602742444e339c660d4493f817b25ba1a5c20588e108ae130c97192e4a5bb364c25e8096a347468c5904e339c66473c96e848f2626122c04e93070e524c5693f93050c614c4e04e93119b261a5a985c4bb0a2d2336466891aa5bb23ec96e52ed87c20e1a96ece3324fe073498286970b3212f496784f29c674b7422892ed1c654b265e88be30e724b2297ec013003d38ce1a8930b1c66114497e530f93d6341400f4e3388a24b6c261877b181e005c0099195140a27ac3fb8e32a6174b74228845709021a7c34b840b11c24c2a986c3c7075e2d3a985c4c325cb1b2c97252f587762cfa96ec45125b64bd4247845125b6303c96e8a8f802e004c54784f6a6132f3c5f0873920014bd6228869711f6122c45a92f4a5ff3c0447052f58132114497a869711f6122c365809d08ae130c97f8913260f230438952f588a24bd434b530581924b5295bcb9117d62e8c30092b6a5eb130c3bd845711f64bd2980cdd711ad4bee36588eaa5b301dc03c845286a30d448e7801525b24bec9739300a5f71d8c97d530388662cb2980d2d906a2473c00a848124fe102c4708d9325fb1a5c26192fca5ff23ac97752fd8d96115c972c77b25e54b661a891cf002a4b643b192e48c8f191c28b52d9a5ce4b62970c6f312354b6604c92d900324b842a1863125aa49fa970c3511b26007497084f2a5e3375c9788bcea5c723ec34b52d986a2007496c92e30ec64bdc97d801502f2075434c8d930ade0b3c27887e50f2e1ea443a52fb86564be61648214a5ef12042418014a5c74b641a88457098611448a6869703aa0054649848125c54bd636592f391d61dd2978cbe10fde2f9a977d2eb17d94bb6470840b0d3d4bae5e88be31a0a2fa2971c2c90d961dec10a821711d62f449528be2a0bf417c5ea52d986a24b8c3b192d91b264b9c00a81d525ce472c00a52e9a57e23aa973c32f064e1f9296cd2d925ce075497252e78d3205b4972c01519260c9c10a52e3803a13dc22892e180ee4b6296fc4231bd54b7647d8698a5b34b6496dc1d5039a1a6296cc01902fa1a7a96bc09b013a123a96ac19f02f94b4e1408b60a5a308c410a52cf8a8618c2653c357194d4b3610a88bb04e10d461a8809d013623d424752c796262d8475a8b2ea577054c0aa81a302014ad65c7860117414aa65c78b3319e22be294ecb590c022d5a3cdd2a917110d4604e929d210a103c1a887630f561e4c95d4351a10a102c470929d003a115c261877b06a21ec43cd84f30b32453460786970d9623ac69fcbe317de38ec5e843a59b2a0e7e3ac8e3b1662089458a4351873e421420588e106a217148a6877b09864a741d287750d9634521a8d29d210a102c4708173081e007400c84c30ef61a5c2b3857509e61e743d98351042e11fa3bace3d17dd11fe6ca8759178d0e96842817301360074607856709e6150c2a387b31172243423f807b03ea18c469f916307ea08d48a5439fa53a00741cf87b10f4e13d21cfd29d013a026c00e801908ae4b1c3d487630f5613c403b92cd0eea1b2c38186f5123635ac47081010922106c2048215074a0e7c91e88eb17da2f1457f8e6f1f251dd694e92c70f524ad44488774a59b1ea43848861256a1dd2963c451258d4b269648b38a58f1a7c34b840b0dea1c2496352cb8eb22f428f3cb1323ce2f1a964cb1d23ce2f42963c8e112354b1610a83a7118548861f19220a5870f8c1c2529d918e4a72960cbef174a1b5c5e152ada55a2e6a95fcbbb0dae2e7295ecbe917421b5c5df505fa0be2f4a800cbe717c240045e74d959b2a2f1a95dc215074e09c295ccba7178a18745ca52b79722) (ReplayFast.packedGroup 6 0x24829d3cd93013a01d40b882d5042a4b729c9c8cd0f524c8c802538ba4aa08a29c2c4591699419e31281990c412a3e1ae8b4e919b23345478f331e4a150c2a09385123e1be4833869aa70b2a3c79984511e4a150c318809b1b2615bc38588f127152a3e9d488cd151e4e149e4939311c24c4c20d87290d961bd431880cf2732069c2b78f2500f600342a382fd06020bdc9d387b923d620fc8c882a5075a239c7f253a7a7524e4c4708a8f270a4c4c3948631273215bc00686f508364e9c9e78013002a477c7c78f631f023bfc4f55393951e13dc228807700f21a7c9c9817ca7ab2e8c5c893d5169d4f5e98b8e43272b2e9c5ca8b53210e2bfa98bd31716754e1654788cd272a4f5c9894a8fa75223341a8919d27b21bdc37a86f31b261a7c9cc938509ee2a3c9ee807700f21ee48d088e111861134931c3d724c54e163949384a7bb13dc27a807700f2150c2a387a502fa468400c88e1117e1cbc226814f27b70fb453f53d9a33a23349ebc8f3123d4f568438afaa6af4d5c5c453d38d6e2eea9e8c17d0596173434e539d865215bc8d487e505824e72194c7e306521fa29e7c86923521f94160939d0c614ea646693a9279224629e6c3b5079a2b929e5cb5f181a2d1a9e4c6f726da1a5c34d85430a82114439b81c326254f1e5b08e2f16914f1612c8214a7872d1c9df8b2ca7832d3459993bf876a0dd29dec86d277746a404a53b9974a2e4c59b8cf115f94ede1178214a21b07d488653b5813221d49c453b3813221d29d8c86d275f0b043f253ada6ca4eae0bb8092a753233449053a78f4a385479284f326da1f8c34f807710d2073c9b24893a5e2224a8b9d2f10986114434b86f7256e4a8c94d879b0eaa38c44538b8d22e62ef2800c23b0709224e44990010eaa1e6a7cac5c71b2523367ca88cd26a21ecc03b859926da1a7c7998e3f241a1f8a9d2cb6b16a64e7e1ae845907f923367ca93970a8623344708891273e13a4318800d034e113417b91eaa65b0a0499693a388ca2cea9cdc429080946a616587e4919b46a49cd93510f66166427a936d273218c439488cca7433ccc2b7938927421a6a9c4c16d02ee4e2403d53a18df2246a9cfc4510fc54e6e8d48f95272e1e742a1939509d218c49cf889127161b2c37c939b25a54e7e7ca93970a8646a49ca8631273215d427493130d964e7c42c92591c86477a9cfc7e527360b2c9ce82c127234e448ca539d80f60b440788094a73703ec079807b1e2e281c72189d6a7331a5c9c1869ea72f3c943dd88530fc54e5627b845100ee01e434b869f1c7e4e4e00c91e0a723004c7c091df1ec63e3c9c7c9eb271b108c77f51a9a352150c7ca88550fc615bc228863111e64e2e34d931310e203249c4cf1701254e06982838aa3533e5442a8f250fc5365e6cb91a8a6cf2d8495f8e429f2b4d9c4898f94a6f311bc59f5363844a2c0a7cad19d26f2150c9c284f700f2114434f80771c7e006416b879d1f2a1ecc1a8877b270209bc46181cf0e064d944489362a7034e149c08bdaa70f390c5b35385a4fe18c49c1c1cf26094e0636584c309ee11442c0869f039e230438985a511d64da49b892a515922a1451e8b8b16262d845dd8223223a3a8a9bcd367233a1b2c7ca83511e4a13cc34f807711c2056471f91a1083636a406493791c6a2dac5a9937d86ba39729bcc8bf0f760f5c010829107554d9e7ca877b233a4d9c3ce84c30eea1b2c9be53679f2a46749b38351098613cc03b807927021b2c3bd877523574bcc8d59378a7031bd46c986f90d9622fc3dd869f1c7e4d9400c834904be0b5c198883f11ce2f6a9bed37d25e54dfe475937da6d24dc471d8bd8a6f70eec9868b1ea6f32da42378b50a3574dd423791aaa6ef18ec45651aba3562d7a9bad375168d46ae8d58b62a6eb2d2c72b8e30a6e709bc16b8330a6e3117c5af536f88be2d829b6cf250d2d4dae22f8b68a6d3117c5b153679f2a246a9afc225166d3e564828f950a86243445c935ea6cb004c0be535f916e1dec8ce870b262a2f64261935ea33b467434b93130136364a9b1c89f06614d7e9af8e3b26c32e245cd879b1a414d7e6d1935b971a462c5de4f959e4a401271ccbd91c723e549ad8b609c733e546538b5f1c722d8a9aec22525494d6e85d84591cad417e82f88d91b0e368a7cacf9516554d665ea884117a54d56457891ca5534aa45d0407188f601c2999c4bd0fd24b9c600840f0d42075499952a3a6aa4a8a9abcd0517194d5669092a0a6a72d1c1da8b2ca6a31eac3d984f29e333c645cd534f909a3b629a6c75913d54d2e825864ca6932e9459b8b51268f362457e5345858e4d0e42a87e4a6834b9c16387e50fd215d443a533f881e1a8299ec2f707154cee5c9860117494ce61ab8cd68927026c249533796b20434573533587b20e2247cc8f90b9d4cce2e68016a65b0a045ed8b5919022d728eec1d1039a472e0668092a0bf31c45af4493813a124a449c89320012406589905f178d224e97888d489132e4c6908ba486a3115c1a8848923ba24043b192e72396139c8e788ff11264ae404b932a912723fc9738c311f6a1a6c04b82c708161f9418388930ee221d247fc8ff26594cc62cc87e8a397122448092e723ba0d4422b93312396075495c933309c24b92999d1cb03aa1224973933106a2115c99187e30b9a005c99551cb8912)) (q (ReplayFast.packedGroup 6 0x1dc43f1543d802a099497c543b86a20b64a0c9004a8731d649b0d361179d50de26182d906a250646b5916d0f2a5094a1ac77b286350c45e35433940a38ec527543197b238ec5e9542f88ca2d3aa12d14d13dd1e5616c8351283235aca1287a70f2a4d548b6890b283e22d4a16cbdb28574d64a14ccb91691509616c8d6b284a22dc3b18f0312314be697c8014a84f281c97c9258a84b0b641a894191ad6401448d82d906a250648b68763200a503434b86f50df227bca11c0150592085413288c2a8432154943541fa29a025ca0ec7e3065221d2a0dc2c313dd50662cc845122921d8c208841321ee05ec43882c705864b72a0bcf4f173938ae04e8e2aa82b4e643185413a6b2358aa00d39924fe364c9fac09b2609351e19482071a8d0b6646382d8a7db200485e53d388b22d229d4d34f17154e969e48ba4a6cb2f9c35b8bbea69f4f4c5ec52d387160e141f280fea4fb22ec5a74ff9973a34845c54f659eca175a719cb6917de2e947508bc292c723642118cd916412336211843316411a7604993928bbb23c43f242d9919a0b649698793123e233496987990f260b6434e85dd11c23fe420d88d112c613bc93f88bf001a05646cb927d1c662d9c22f840092c71e643c9841b09861dec99184f10b02258c5b38bdf17da00ac5f249638cf21c5ca068963117e4fd434b497d96063b1c5a6496396d62fa45ca8b1d17022e9c79f83d10682348483386c513b227847639097094a258c4be845d08b6095c02381e8a5a70b6446685dd11c24d3c9b284ef001a247c3d592d2a6cb3fe49918bdb26ce1a5c36588c1278d4d3e16c869d0bba244c995cbdb264f4d64713d36f11d11a7646685dd1c4e1e4c3cc869d16322f945b388e1083622fc84b8b4e8d3b389c46687990f260b642ee88e11ff2247c470841b0d3a13bc006927d117e38ce9f993271c662c12993ca5f1602117c763527d96d62fa459c835724fa4c5645f8b528d3b385499188bf27521f8c3f486f9107e0ac434e8159274a358c5828b651c672cec2328ec69c4f233416c85dd11c23fe471387ab1c6613bc5ed8b6111c2247c9da82071c861b2c34d81a126ca01ec16091eb258f20fc6b14e2791c23fe43de89131c4e166400692d29ff31e5c3d784eb0f52003472ecbdb27e64dbc96345dd85b223343bd932b27da39743d487930f564c54a008bd70986230c9938bdb25a626bc72c8b6117b22f4c5a48b7716262eec57a846f06ba3fe47d18f05181a11dc64285dd269d50460868eb0a81f246ca06c6f30d2d4c5646082d9119a39743c993ed2656500498a940ba6ce2f6a98ac79317ae1e4c5ed87170c2e1eac3c987a909861dec33c940b0cc64c52a05c0a317a628f45b08b1326de2bd41e88bd9084642f4638849f23021ff40f08f82a813198c8ac5407832a1292a02cbd9173a2e2c30e8bbaa8072f845cf8bbd0c3a2e328c5cbd91716462c5dd535ba6b62f82a00c8cd1cba1ea416c879317b64c8c9fe8696a7ff3c3481c83aaa7fb1b2c9fdd36f11d54fe65ca8f3f0c494c9e9939080a7ef033c1c553f58d9638d29f9cb6514be2cca9f7cb6314be2cc29f6d32b0136364c7994f3d9e7a2daa9f5cf0515e94e765b48b5d0d6e2d5a959d2b317d93cfe79f8b94a65723349f582d91cba1d8c9f6891b040e4fbc3f291a927e64fd434d87290c624e748ef845f26554fd69e78e5105824d929f9c20723521f9492c8a07273a0b0431887291ca24fc60b8869aa7df20fc42c91df1ac649629f6c8cd27d613bc16c8e5d12361be434d889127114fae4668e5d0f524c8c71353e981ee18c29f3c0f72481081e2ba820680df15d403753e588be4f8e5ae86d716b14f861e38b38a7a30f5c1c24e33a64613c471987e30fd20ca403b801927a2026c43a53dfa4820fb29dad3a70df24ed434d53a78aea1bd434b4e5d92320b6616c88e1274e22ec9ee88f30d2e166400688b71b2e056420d8e5ca7bb1a6c34f87091b254e9e47993a6a7b30ffc0db8164a74f0b64470869b0d2e06842cc807b05ee23c48f5539f930e1502988cb9d1a4e2bd2868cb5d273e2d1269acd3516251506202840106260af216cc2d90e161504868869b0b324c1e47893888a831c2c04d931085b323343b1854109de0b6437b869b121a4c1c60888bb274e4ef60098171276201ea983c90d260a056445b88bb277a2f649838433165d4ef61c5841b17b24c1e5a488d7260e1fc45b1835d1cbd4c1e5b2835d270a4c1a9d3d3bd27273d8c00a91df232a44cc00f89a713623eea16cc2d9124140de62c8a1885b3150416c8c11119a1d8c81b937d91e61a6a81bc8550fca46a49e793d91ca10b6649088cd0a8223cc16c4aad87d2053216cc7ab0f2649fc0ac87630d2e364c45d809d04e24e9c728817d00320b64918841b155a2da49be8b50955b235c55688ab1cbb2d2472e8b60955b2d245b0835d1cbe40dc4564541a7261bdc4668763098622e445b86970d36166499193050a86151c2a087af0f521cdc0ce81f100f605f48d0812902a60b6c05983ad11764f745ec83e906d20e2c20d88d7156a236435f86c1263a189401280e312be24dc0538aa91cca2ab29eecc11275213ac34d88f123521f949e7807b27b34ec49b253cf80ea05c404a82d0a3db3a4c5604ab5956a28a45c78b3f23da2d5a9e4cb990d6e2e0a9d4d3231c660ca400a5393a726) (ReplayFast.packedGroup 6 0x24b4222807b03ea13a408088bb13b7032c94b814f27aa4aa49ab8ca115ee3414579492da7ba05e43d88709002a09640b9917309d201ec117866a8f63130c95582c30822106c22291cb26024a6a0abc12705b20dfc261876313f6006480287ab0f520154958892d1226238420d8445088e394495581c92646040434f8f33081a08540ab809d0e0609c433883a307524aec5eb8b8b251a2cba0abc6cb287a1c4c1f487b102ae276c7cfd3b911d5276e7cf8bec925b049c3b189fb200a1eac95887a905b20dfc1a8877b125a3bdc799940f1186276ca1e52b78e061bd4a02503f82e611527cfcb3916a62e5457f835519ad24b643b81fb09861a5c9558d9305b60b0c335809d0b4a1044138841b1182246c38b8bd71cde2f6c49688e7165e23ac18d8bd311d62f645648a85147a2e745bb88d911ae319423487fd12a23b644958199207d24b65ed8bd31cde2b245428a3d16262cbc5ce8bd916ee1bac46c88d70a5e119c3fe894d1db2273c7018195125a3e7a958c2d911e61a5c9558d9305860274966500585b227ec3b18127200a246448f88e1088a4aac37a86f30df2508a955c6970d3616640b9807aa52311945a5500585b227ec093837f06a240149ee8173117607ec3b1874509861dec2cc8d9300f602742d282db058619ac9668411049a09d43d7841b088a2d248e5937b165e30641aa87a3006e0e5411581bb12fe028c230894ca3972f7c5f28deb17d527ee09382d926523bdc8b689ee853b421c03d412785b20d440938e1521160a748e589fb059e00540bc8418a3971e743cf939693f7049c16c835113f61dc44708e050fc6111c2cc807aa10f111447049fb824e0a744fd87a51e4a50fa4fdc127116e0a7416c837f06a2130c3bd87bf0a8627ec365877109ea1f942cc84510d2a0b1c03d8631034e104a4fdcc3128490a7609382d906a20a743b88e62853b049c16c908b117e22dc3cb879900aa1e4c70a837f053a3edc48f8445088e0fa47da807b0d961ca439786f30df213bc95c913324a2458c52c908713f50a7609382d9211622fc45b8e1506a20a7436584f50b321a54209841905ee01ec0d3929103a6472a948c6cb247f4964659913289eb45b4a1b87e2853b0b6445b879318624a42093c2d906fe1dec093829d0f3a1e7c79284f324fe45b403c824b09ea48fc470840d256148fe09382d9053a1e749b68f251e661dec1bf879f22da22dc27a84f300f2092c27889db8dea246a3b9cbdf17922cc458a8b4b044a1e8a27ac4c313b50a7609382d906a213d493f817902f622dc3b9923f0f4a4db448f825d0dea005427882c9053a511291fd27f02e61efc274807b14bb0b0c208844512311dce261930e89eb049c16c837f098613dc27a845100f21e948b68f330d2e092c45b930f255613c697c82670029049e16c87630f26049c93f84ef02f205ec0b9807b116e1dcc278866b85860852278c09726521b2c9ae41278f2e1e6402a82d9117e1e4c3b1837f098613c499180770b0245b434f8f330d2e040436588b7117a1dcc09388e1123e1ca4397840d07d2055c10a89fb14b229748438a56824f22fc45e81270ee61b2c3bd867926ba169404b86f5042a4adc158866b07d248fa9aec77325f2509c00f8d1b1409276e50089eb13b64d74502543b85220cc29afd35f163550ce14e8330a84b28044f58a4f003e276c4008efc9127224c9b0492392462542a0dcbe710822fba8f9d1f316994ee62328b488cd739649dc80a3142219ac5c68b31173e33c457b466ba55219ac7ac8841172a2e9c6788afe8cd737ac6a887f10336221c3e987d505ce1cfc3355365a6ca2e3a9a6c4331bd54a366508af49b9f0b3c20c4795a292373c87b437f918e0b646b5879509860dfc2a1862b251a3c949b6916d28664d346b5941aa69b1dec3dd94251b2a50ec10b8231269950ee3dd8ded0cee1c1448d5437907e239c50354338f2a0dfc2a182d90c564a34394936ca6eb11949ba528d8ec613bc87b437f85b235ac946837f283722dc48d5419916e245a1bfc7950c6203cc4f782d90f2a1dec26183511ad6456431880fb01e64a34a0c94330b3213a402987bb1e66506c1bf8c0f123550ce8a4807b08220b0c163943313d55066a0d876309de39448a49418a83750ec277941aa51b1e5431880f3019e456416c8351251a50dca24879d0f3e3c949b68f33281a22fca238a0f140627ec4ed8a5d14ae512e086915ea88f1bd444f9446a8930d4416c87951ad650dc318928d01e6512479287bf26da3ccc37b86f528964a46527801f2522281aa25c23104ba4be2a24c631251a03cc07d84c309d2452403d8411058e0b0c987ca05261e283aa1bc631251a03cc8ac9449286e3c943dd805326da3ccc37a89ef06ff08c400a82c904b20d24208837f054950de31880f301f650daa24d28d01e603eca1dc7b7286f13a4a0dd14900f65066a0d8410a51b03cc07d84ef229201ec20882c705864ca437b8a07251a007c3c989ee8f63192434b47a18716052c1c2479585b20d44a0c84c30f2a13d4a1b87b10f6a1e84a1d54418d6e2e32a1dd16d13de453448054378f2a13d416c8d6b286e1e74a20943b122d224e44987392805510e10b875ca8831e5427a94370f3a0b646b5835128321deca2094430f3a2462a23c01504ce0b24a22c7710661510ea069172a8830b641a89419287f))))) (q (q (q (ReplayFast.packedGroup 6 0x239c18d91ed151229045f08b79171a2ef435b90cb1a114a66316863501f219da4a1c46912854a3612090f6a47b15c404b52138ae2005a8f3c413082e0c9c16951ab8f56028c8d551cb98fe3b628d5cc310eda1a5c34d8173235629ac8c5841108ae2f5c7378bdb165e2b245428a3d0a5e2f628d5c241047201ec2b589eea3170c0422a4415860210528b7c01702f21a827c2d2ad0fc1397e2198b349c7f11646c44e3996c21004711c45f1e792ab602a8aac9a7f00343d04ca1970e178c5b64a1fa2924b4a4fdc2fd0661276e28d85cf231d23de42a8c00919f010c01f864c8eeb108c5b5477398e22d72397c7030e0e005a1d4cb450d6e2cfa1d1d4411779049e0938e3116610dfe17e8410824f38c477e8b148147231c09384bd01461a5a1a8cf012701040644e87368147049c25e801b0146040434f8f3325fd0a7620d93008537165446b410182021bdc49081010dee1c2409384bd1e66005c382801d02ae028c00d869f1c7e01d416b819d030e3c049cc84a706a2130c3bd829d0536137c3ce87b31b2a50e49b0802706fe2da454a8ad917262c6c5e18ba50912088c10d86b519ca30841b2830c86ff38ec6d1935a8537218c0ac84c30ef60dfc3cf83491b2a0cc414882990536097c1c680cb029a38e21bfc8b70f750d1646987f71cbd0a8e22c8b5e853b1d8c27084e70f261eac02a867111760e2c0658bd907d2055446741018986049c05184bd02ae04043bd829d0eea1b2c45f91aa853b1b2c261877b26fe34fa080c9190f2604020e4c6b718e1040636593fb17b5028e09384bd0d3e05cc1bf83a31e660d440518709002e22dc48287b70f72137403d8445068a23dc4fd40a38146247c1bf8351024e12f40ab829d0d3e05cc1d184dd01462384206841b098634f46b5801b02023ccc37a86f3002e1b2c3db87bf04c235ac45f87290e5e1dc419882a313b5028e093829d09ba12f434f817306fe0e8c69e8d6b02ae3ccc261877b01461e7c4708913039202741d441c982e6072420d92c900aa006c08086cb002e1c0c33888bf01961dcc0a78e2319422f345be8b9116322cd450f8afa994323ac3f092a51f0a32842328b1e994308946508ae09f0b2c941128b089a7b23842719212814721dc09384bd0d3e05cc1bf83a31ad6055c79984a709861dec14e858109ba138c3dd82751a7a106c05189130e262f5c4608d950d964dec7cf8add14a22a645f18b9517a22ce45e292cb16a644746af821f06aa25147c2837481471b2c2d286f5014534f6470837e853b049c25e869f02e60a741bf43a389ca0a721bfc8f3024e12f40ab869f02e63ccc36584c306fe0e8c69e88bf17f24bba6e5c2bf082134f6365835109ce139445f807b1a7a452420882bf002e1bd45fc916e9a7b34f459c8bef2632302269ec6cb17f323ac1038d1b23e50e8e1bf8127097a055c36584c307461ec497743a3824e12f40ab837f10de1a7c0b98f3306a2130c27084e709ca1ef495b807b002e0d144fd82bf0662106c12f88c3281a462a1bfc127097a055c799869f07461e4c36584c30ef622fc1bf47e199662d1a1d4c8bd0e250e8e0b9835109861dec3f0840d2862106c44f8891003a006c26184e109ce1eac27292b72292005c080891b06621bcc13783a3165e0ea491e8b8b251a2f5a3f0c7e1098650d24fdc2bf28760c1a3f0c4c30ec6139c27292b700f6005c15f923086ff0dfc3ba44f587762fe21bfd2f326ea0b666598b50840f32cc5a541579e66081c1948016824f231c27a835105b2055c1bf89fb024e1f824fdd14d0d2a373a449c7a314ad1f862a38599242a224c2a3869508320b343f089ef27424ae227ac15705b20d446e584f4925b50849438d3d24b113d6093837f02ae0b641a884f511270e7c4f744f58d9613d434a84128a8f1a7c2a1c40d0fd10e7e385817b1f224ae21bfc15705b23ed4163869b02f21a5c2ba812706a21044618830113de398c727801482af151c43b81270a8627ec0ab82d906fe0d44261877b125a1b2c77b869f1e660e7c44982750f664d442c088e1083610344898891113e3d9400a85a501472f6c5eb8d9511d6028c5e387590eaa0bb44738b2f063645ce5428bbb078e11a44a68ed9133607946634f6584b20cc2449c12702ae0dfc3bd84c311250e7e16c892d1dee3ccc3658547024e150c4fd815706a2130c3bd839f0f66472c20882c9002a1c0c37a877525e62f648b98d9501462f1c47387550eb238ec18d880d11a6009c5448b9f16f23d945de51cb8a8e0e7c9a8807906fe0b644968ef7207e1a7a8b9c8d7200b2f1c52ec7f717a50e7e0ab837f024e1dec261839e925b151c09382d913f6055c1bf835109861dec9b692ab0f660b0c2088445073f36545e3839f26be1d62449cd9523ce2cba2a3c12702ae1edc2a182d913f60d443bd85471dee1a7c7998173112623841a882d9024e055c4fd85430a8e3bdc799869f10de1ee4206891f0dea1bcc00a88c304b250cca1e489389864a64980841b08220b0c164807b002a13a438186f511251ec69ac88e68a8f2974955454393f6055c16c835127ba05e42a185470f663c94607801510c60b2412c83490661151e4fd812711e60b641a892ab058646c4958454385b24f740b9817913f600640ab812706fe0d44261877b0f721edc2a1854711721ec436587090dee005416484110836) (q (ReplayFast.packedGroup 6 0x300c61193a18d82431446c538189aa202c3aa4925924a136c3dd877b16262f1c9c093a117b2501447553a1947a2a14564917b1c76361c68082230b22460e0cd9182a7032f1c6ca877b0cf24f545ec93a112264afc6ca8bc7280a2e2c9c0940f91822d229c0d16927014e8644a891301463adc95f538191d2213464283d11a3214eca0787fb27024e848638ed8a81f321451e8a85159238c4266892b274225429c0c8e9109a321451e8a85159219e43fd93a12701501622b936f18f205cc6478d6aa7ab1fdc51e8ac922f638ec6c38d0105d6086c2c8819b1292019c4cc89cd26fe31043eb884d08460aea9bfc5b121b53d562d080a2924b2f4c26d937f1b2a1dec5898b2f178e428c11283cb0fda1fec3fc80a3124a2e2c5978b1307962f1c1128f54924b249431a4f55947a2a1456493d510963d5447584691d4a0384218837a9eab212c4268a3d150a2b2433c88e527423a948638f54a7431b749d053d591ce23a40df846727aa4ffe48992bea7d7070c9eec19d03e14f5633c86391eaa1b6c9d0c91317753d5651e8a851592255c76c8f5506b23c3a9cbc62d0c6a199c1fa53819eaa255a9bfcbd917a6136c96c537da32e31029bac61f06f54b665978c3f178d48b62b58094a3c348b496c93d095c30f441e98ae09c7303cc31a44db89b62f6a449d1e11f6d136e5eb92f309b638e440d876d042e224c9ba823f165e4dee6758b60a6eb4bcc26d8e3910361db4449881b11c2478453593618fca4d7641f8e26a3c30c0440d8239001a15bc8f0535b9ac62c8271cce3911264c9a6bdc6f90d35224e26d889318d6111c0b98e3910364d646bd84129c73136c4128893122638e4987d3fb11824afa71ccb6116920d7472186cb11c21a6c20d81591c71136e26d8bdaa47b1b0435f8ce497ff1bcc32b864c8b97199c5ff44dba61e48f426d85ca823b047401f45cba8262f649798d6325fe390c3b68241107e1f8c2b7807b0472172c36593f113dd4c9607a838ca5ff1fb485e523da47a4bfc5b0845f264a0d5c5975357a176314c3f68c36a64b2cbc5ec842921761fb46be530fa47a2d8297fd23d09b64c9a545ca5f165d136e5ed92f31516136c409876d247a2d841208813047247842b7807b0aee117c47488eb107e1b2c3f293cf0d354b9607d86349afb0ffc47482b11af92a2e91e84db10261eac9798a8aa04f10a41ab83fe95172d846b1883f15161f9226dc4db17b526d60f08c2489b72f64972923d204e1eac589877b0f522d8443b874516ee2f4c4608b9d1ac6212c426842311b2235c2ca87ff0f8e136c47584030dd6063c76c44db909628f45428ac908e623947d08ea321ce31944da86c10d7a273c5c584db17762824a0493eaa04f2d845e98b4906ba11bc211902711ad4bce3af80a2a5cb48f45ed8bd916c22cbc5e9845f26494b2e4a78416a593192431652b9a6b223a291ec919112a224a496d42f17d922865bf8b6d0d6e2dca28ec89301461db449682390a3a120424188a1207b4ae461848a1981e463a28ec0a30eda24b411c82410f52224c28e9149113a168c9be91490ace08e40bd8179081a22ec3d5826f231e218c04a83310ad6228481e451da3ce10440bd817305a6303c03d80950ad6130445c851c925b028c3b687ab112629ac496918b02e623d420c4c0fa47a303a496c8f50821224e051892d11261db46b592c90b964b2c7db844700f615bc8b6941ea5970c047db52c98f562244500ca6b0fc9224e5ed8bd7125a028c3b68d6b042e4b2c9ac92c9046608f414f891f11c2106c223807b25ca224c2058c690d35224e4498c691861224e04b8093012a28049ff8892a5cb443c2b5872d20794b2649680a30eda35ac965935910de1ef453592c9046e083c48f88e1088e0d4c03d85f30b46159c6bd92e0a5972f6c3d580a3125a1db46b58a6b259608dc10788e1113a224444f844700f6168c2b392e108ae102c97d869aa5c31064198817900294b2e3d5892d01464b263b68d6b04860c0447052b784860c045358410a553452420945cb8aee13043f185cb28394a6e8a682cf042a15d43f2832d10e946ae28484c0a21f1a6c34b81730ad601ea4a1c635221e18b2283c507012d24b648c892d17b510565358415048524b68d58943216a1eac051929b0eda090411c826d125a07540e987071c160df41d588c2925b1b2c85a90cb002e004c9728457125a05cc2208412a5372a2c3f2883f18d13d8e0098f62a357250c05191ab0eda09047da51ab928642d486587ab01461db453587e5107e23a422b91ab236305e434d50b590b242d28d5ca6b002a46c412150cb8aea215c3f1494397b646ac3d487ab01461dec94d894317ae432c9309298a1970da436590cb0dea1be45648a8517b22c4c5bb8bd317162e748c78601061231fc72a88e711d634ac0dd90e712b24aa409492b70d823b6495dc7ff1a814ade37888d9032e02d407152a9950a2b245ce8d2b03762544630860115ea4c441ea804704ae3d5c19d8ed892874a6c8d587a901461b2c9548bd915922a1451e8bd3165e239c475831b24c2250c5dd52a991ce23ac5e98bd916ee2e2c5978b9d0636212c3008d2b1caa06ec95486c11db24ac621c8fcea5531bc446c80e108723b6294dd2e12355432e47388eb21960c6c4258bd916ee2e2c5dd8d7f269e342477087230ffe077c76c50cb91d6) (ReplayFast.packedGroup 6 0x28f45bb8b8b09a6244c5dd86db0416229c39d86250c421c6434b8d8b0ade1414a2089bf20322cba105c6dd0db6134c365943916c228f45428ac9102a21dc6738cdd05da082c47494051f422cbc775821f1ea5082e5428ac90d961f0441f88e519a60c248c6869b0d2e15bc2ba9389231d036e3bd84db018e1ecc10580db17b22f1c6ca8ac9150a28f45bb8bd31352103c6c391831a01103e406875705d6235a06dc91b01b6082c9c380c70f66036c26d91cd1d12082c83a840f166a23ac316892d17d630243f687290fcd036e26d80db178d1cbe4608e3481b7036ca3246458c5a18d407d8e070e524b5206dcbd901b631bca34820b018e09d443b88e711d60c6c8f6872f147a2cbc5ce8bbb277241447658d7f1fea0e3c21983c708d2308c4aa9173133a16dc93286448e5f239c41f88eb08ae398c49289ef0aee463485b872ea35715bc9064c6fa39a031c3d984db235641d4964929881b7473410584db018e3a242078bd90f6641d438b861704ea21dc33c88e711d60c6c316864f0cc62b245428a3d165e2e7457a9051079a336460485951f0631bc06d88ab18fd41d60518f2520ea381a207ca5d081d51a606387b316ed31be2199468881f514c8e4807b081e4b9463780a2a39b2f5c3e0820b09b6031c3d988770ef647345648a3d16ee2f1c5c58bd9165e414455188e711d60c6c72a8ce513ee213ca35c5b70b5a362a72ac9a9114e3952a34ccd908d23e0c045819524cd519e1b78624a39b4734a32c20b27f53a262fb8e88a39b031c52e820b11ce23ac41f845728a601dc94351ab94ba3ed2105c20b17ad181626986049a3b18a431080e11a39297640c91aa8417136c5e38bd914ba082c8e680c6a8c707b498252cb887e4002906c89d0b4547363bd87b32399475685e8b60a39b2f4c30b86cb0fee4df4895884b15922a148e68b7694bb136c5e384db0416031c3d98bd91b2a2e2c52e8d4d99ba2dda105c89525961b2c26d920d24a6082c34d86970ade01ec0b68171275e27aa105d20d01461b2c6a6820b17b1353634d86970ade21c431a420ba596483410591d51a9a4fc65dd86b717154cb68288ce4a3ab494c05186cb265a01ec9f886cb13de47549d7d0cb275e0052929c01d24a5082e96580c7241a246c05186cb265a01ec5b093f10d964634051932d00f6082c4f78891219608c43d991a903d6040433a80f51bd9082e0c3918d0f8250349d3869b23ae056422f90bd0846352c6b1880b0806100441f831504160af48d489991362269c4a453af90b246a26a6cb611a9a2cba906c91b0d96463490689ef11223c5a906c69b274e05dc009920d275d51860248530a8bf31c45b0545d98e22d5aa2dc0c90715516663889d6a597225496554578ade4532a2aca590d6e28caa28d1c90ade1fa2a18c577219642d48b751c9a39201ea996c5f7286146ae21f834b23554b2e365889124bb471c7da51ab858e08ec1834c6fa2924b2a063c0c717ad279606e81348fcf1f9c61889e510ae21648d88f6293cb398c92e8a0e8fcf11f423d8f630aea215c99f87e6924b05ec6188c6f08321c1c1668012910714bc1f7c467110507760338c2313aa300c2f381dc84db15dc8d540c789b61eec49289e5289e514440a80a311c251043168eb70c6a244c33383f5034e0fbc88d869b210a01ec00c80c70e2638ac22291cf04da0eac9965451912a5142967d2e501f64b3aa28c9e528a2246aa29d1491f31514605184db283e1eeaa27c8170ade51362fa944789d2168a9bac0a5014e128a96ac69b231a38e431a938925a9279649284db0f7627945898bc726ea20540519447122623ac22b940505024a545b05375a6ea205c2b785f50146168a9bacbd917161dec1e88e4316c223ac22b8f990836452446b88d9165e449411293750eb151260098f80a88f2054a22c56f0bea168a94acf991c0a4a52a20c00d11c150fe1bd80df03d13fe64e785e69fef1b047fb4f99882610440b9943293cb136c49287bb0a4221dc3bd86cb284e27944898b1317162eec1e8943916c21b7451e8a8515921b2c3e08ff91ac63e6466982231e6d50e640a8fb5058e1114865913d24e2105a7fcc4571ff24dba7ccc6dd19a623a419b8f37063243342518f9904360a1c38d804b127624f47718e7b18454f568c087569ff338147da49e5a84e136c49287bb0a4221dc3bd8ac9150a28f45898b8b17b227945dd934f257e342436d86dd11b2202c4068ff927aa0c3c1df940e861f3cdc474830f062e0a0a9eac21b0ea618a431081971a393fe65428ac9129a50e476c49e587a22792744c817014650c24f2c717171628f45428ac90f82148443b877b0cf22b1c6a58e890c7223045a493b911d232149ea80851bee1bb44548ff913c94f564ab884f08ee27e44548ff9a702308a744cd4b17162b1c51e8a8515922e7437486eb0c023fe461193d512ee26fc19b8467094623a40f48319050e04c409786251d1209f27fccb8b09aa1afc7fc5439939e064c2f38726a86f1b6c36e8c0318461af421b88d8a86b16543aa5433858e01eaa18c8170675023621b808d11b150be4608b3ea84f136c5e3542588ce23a219dc56f0b4504ce19d8132a847164c46a4aa388762a8a8bcc6bb22f1507e32f862c9a771dec2618d3b0145504e61189ad1e26300a6b7c2f51add220e5638882924b24945e953d58dd6))) (q (q (ReplayFast.packedGroup 6 0x3f0c384870b11f64ebc0ab833b231e0254846807b01e218d2846c89f22760b04a1d4fc3873e227452780a3018e21548c6869b06763f0a123c0c7120a19141cf844f121a293c05187b3211a1c2438593af048e055c9c8944f012a44ec03d817101e218bc0d4866703ed44ee1609230a11b293ca27839f0146031c42a918d0d363f0e9c48f2fa60a18d21cfc0c71e5e1c2c9d7839f02ae27ba797c85524b9293e79780c7120a24344798a4e82af15dc0ab4a4f90aa432c3f1856f0aee1a6c9c493bd275e293a797c0c7120a19140638855121a4d1447a8e630fca0b347da87090e160e7c00b919528aa4232322c8951e5e028c7e192e50f66028c063864500f244ea322c85500f6297432292990e0a4b527e1cf2f0f76513c7e192cf00f53f0e0638f2f10aa3f0c45d87e505ea483a797c8951e5d3f9607a92ec9e5f3cbc063890510aa3f948c1807700ea494c3f292c9149e03bc96251aba3562e92964d3af0e164e2434d52c580ea0b449e780950d361b2c38280cd02062f648d58d2b171546ae9d2919b98e22d628c1cfe51e5e031c8cd9421120a215478b823b21961f943f193b105ee460a8cdc0c710aa028c3dd944500f63c5c7f28f2f120a432c3f287e327620bdc17a91838aee460c527ca4f28aa51628c1d45b00261c2c34d4fe5818e21547f2807700ea05cca2991c91f22120c3f182cf207a15dc4f74fe5a27629747f2513b814646ac03d4fe581461eeca22807b018e21541639284823f120c97b80170026296201fc11f007d3cbe48680c69a1b03dc6a2453d81b2306a063c0c717b5136e5b5841d1fc90a660d781e884db4e6431a40c7818e509a0aac8ab1e1d031e5eb80c709b61dec33c826d0fda2a145ea81551b2a4d645e98755110a221c8038d1b11d2162c648913b21b6264c32e4155a306031c136877b09b61edc14c815517aa247c6098187165e2bd451e8a8515921fb446886790e2e14f45c5865f0c62507c1fa81a7034603c426184df0d361a7c797875d13de1bcc3ef8217258a373a29ec3cd01be14f445388a9233514f660a8755044e14f25ffc3f50c6114f626a8c1b00ce4b24794426d818e09b49ac8bd51a1a2f4a136c0a302aa0a648c184db018e1edc5978af5079a09b45ce891f281a507c5c58cf10c02485c5b083571d1e1d2c69c426d89b6031c3db8155123e028c136940d0de6195c9da869b27ba1cdc29e8bfea8730c9410982729a1b401c68d85551a1905565eb80c702aa247a9ebc6670c5905563bd80c709b61edc29081551b2a2f549ac86790e2e2f4c3f78d05110a239c2c585ab0bca1f444e789c521b5478e12d82a482ab05545eb5197859a105a0aac0c7123e055420d82992306136c06387b70cf219b48f18c1318564fa48cb51e389b6031c3db815508360a648c186790146503490a941f232f2b245428b2f17164dbc5b083c706ae0dd40708d6311d632146414155818e055448f503988ca48320aac2992306136c06387b70f7235f40f781551e5f2cbc9b78b61078e10741ab8375019e3cbc0d4415583de01d403b866d009e3ed436586f30dea1be40aa83dd1f3d05560aa9163207211ec7cc4f559ac632e459d4d7d9826238269dc3c7165d253e22f841d06ae35f234cc59b0d2d14de0b9894f23910a66063891f2306136c06387b70532197c318941f01f650e46ca8d3a8533460c26d80c70f721dec14c935917aa14dc22188e927f64da43659197200d14de9ac8d9511c21fb42468757042e389c953801902f6419214cc4db0a6e031c3dc87b723063d54a1c80772882478c14c823126de23ac365918d0d3605c401e429988964f449eb86cb231a01dca20844b070a0e2c14c80ef033e00f434c87df0429478e03b944100ea4a548e48fb5064e0b3c37a86f923c53d563bd83e11bf250e46ca9465001a3d5400685f3009e19b42a5946911be168aa34c5670ad6147aa32c8e10fda518655b8384a873304c051943911c137e633683e101ea07bc6fc5439801a237ca06c5f30675233e47092ed01ea304a29bd18309b6031c3db87b9123e1bcc34d88cf2812507c29b8bff97fe230482548cfa81a11445ea88cf118250e2467c6570de61a6ca06826d0ade0034a208823182621c40b8838b0462233aa2bc23b00f550e69ac8555200e4a4495c540f9a4e2d4aa02c8d7158e22b421a89450402260c11453ff86de1d629c3c06725932784362520d876a33da8e6c2cf0429460e06389188c0b31441138604a2e7199c8ac49279dc6249c61050b7902e515a83ac24504225142063c0c717b5414e44a88e0a033101422e81649feb0b1c20b4f53864e104a773c601167d347e00b905284173b9c45640db803203fa063cbd709b6082c06d80c71a3e2f1c9fe86cb04ea21dc3bd8913112a35ac470841b242a16048f68bd3165e357c47588e708ce212c8b94d1f81b63d4c5b0869b02b2225448988e108364fec6db940f257d18161ab821f0c0a347c4564f53818e036c618869b0d2e05e444a8891113e23842229215081a102c887856713de3d948c74ecb927a5182105c20b01b64fec40a80a311d6115c8d5929484172f5c26d80db018e082c5e34e89a6e223a2637c41d078e1272105c7b3102a028c10593fe924b2d641ab8b268fcf2d741ab8b2a84171b2c40a820b0d361a5c31686350ade1954a2083f484171b2c31c8815150a) (ReplayFast.packedGroup 6 0x206c3b4547383be1c8a865c813219550c605b85409c6738cc48888b3286151c640d8767280b50143b45431a8e250c445a947316c151d620e8d42a8e7388c9745471a8622f6aa37cd95115951b646f8e0f00193abe95a8ba115f24af47575465a6222d22a2dcba716d62bfc4b68b52a8b3166c41b54459ac62d92a1dc2410ed150c64818e32a76b32240b24dd19ba22e0a8a3c23f27a124c630789309ef308e48a34e3397b222d45b0851d1c6639b49da891528622d245ea8f79162550c611f83e3228d4ed645a9431147a2a145648b2f17b62d249b793b4a86b11949da5431921639b2a13d3230ecd508611f8deca81b08e46245405a646500e1948c4f0fd14fce0d481c703ed38ce7198bd8a76b0ebc2974e33978e2d8471993ed17a925b61ae83b912d938ce48a88af1c662d745e28bc3084622d434d8b45276705646db4e6d9cda2f62719c8b31c664ecc9d288b527e54ece45a93b3276a2daa9d9cc7127662d629f9c6b707524f7665a8b9481ff03240cf80fea79722ac61c8386a76b31c45f753b3996a2cea9d6cb2d0fde2cc29cecd6316b14e5e3f780aca7233e145e8538f802627aa9bed3f317d14de604d93b2a6e74f2c5e853458cc218b297ec01525f949f62698b80a33b15bc34b448980261222463c20f00811476463851ca3074de45ab4895a31a4eac34d453d81c214f228ec51d17ad1d8622c927c8bbb04441cb451d818e23c444a80c7048e1774483918325e61a6c34b919d0a3a4dcc47a876111be0684224800d0eda0d4c8f48567047209bc16b833127591d864708c6b0ec24d1263bc63525ca31ac63b88e0a6e71a5c34d92f311ea4df403b8075034205b40b8835311c21d849b9857b013a303c16a92cca6e700749b99212a6fb31ac470876d060211328cec0c7112a1a6c0ac890723064bcc45d919d047e1db463588df268b067c1c552d5973e30bc57b52af977a079c57b519d96c22d2422c919c804308fc010519da55e2d828c1c2470f7217743db80c7230622e445d919d25a94c4e1dd8b4aa5ab2d846ca8b9d17160c341ae8b48a33b1a6c8ce83690a4209d430b913b0c6a45cc0e180cf245633465ce8bbb16924574668525d96ba2cec5ac915d15cd460e12385dd1b2a1edc063919d0d3605649cb88bb1b2e22e492e8b61083a460a92ecb611b2e49728c1cb25061a2c9a449cfb70d360c040d0807a8bbb225412391830f72031c40d92f30eda224c53585dca5a333ac597525da4ba10024cbc49d093e0c2c0d68996a59f15bc3f152c98b2250d2962c2f705a1460e0638895230614745b0925d0d360564957cd33165d49769e98b60a3071a6c8c68c110d2e15bca208c130fbe05b40b8803d002a096612c92d0912b2f64123889516c22f5496f8bd29f8325dc0f44895818e23c444a91831f8249745ec4fc1a5e602647e0881f23bd497606391831c364bcc92e87ed0ec241fc34d930503420e2c1cf525d8fc63f042b78577246346ac34d4e1990d638628efd1d70d2d46ae8d493bd01293f0e83f8fc2a3072f641238bd5178e4fb45b0445398520bdc229513f94722b145e58b5f1f762d1a89dd3131e5d38ee85e8b64912b091c4904605a55e2f9a123c24717ad147645d80c6848f091c0638605120a2254384870b0a3a38ec8c7451d818e241428e4895818e091c302913b0a3b225428e513b90aa204c89f94310fca432c167918f211b30c40494605818e23cc3024e6d97164d3ca2f4605818e241406388bb121a39b45ec860528be4e7422c83a89cdb2f6406388bb048e1eac97987a91172243444a876d253239b46cb8217211a18d406783771642116458f508d818e22ec302c69b02b22d845a484230c093cbe797869a9f874b9c7e0c7e5189e1db271dc8952169091e1238bd6987f381c86548a18b220bac0cd8f830c325012244c015002e27aa1a2c35524f5091e06388f3018e0d141238d95091230fc4508bd3178e031c4828bd9018e22ec486877b1c76361c014859107520eec6c38d010ef645ec175819b08361fdc1f8937d0d2e15543eb82b103fe0c5415d84111332115c9ba894891431ecc45d889501462434482877b0b960fb472c88b90c6a033c5278ad913163e02244c0c7120a2254051890d048e1dec61f8fc311723f045e3848911422f6471d84d317153f0e06388b925310e8e1d18be0987f031c482824717a62f1c5978c3f17b112266c38b9316fe134c2444fc197922e345bc84d31172500a7c0cbb917362d1c8ae8af295b32f0c5a88ba522ba2bf2527ca4f173d29ee431918e8c0b0d742004345818e23cc12380c7120a24346ca834514f62da45c9860523561804456835d0c892a5630f875894f7417c9ce879b1c6e0e8a1a2c345018e241444a80a3121a091c3bd86350c5a033c07c88b90cee1ecc45d83ed17b239645ce8a4f13162f1a527cbbd15ee45745a546059172031a1a2c0c7120a2254051890d048e36543bd8345149e293454a8ad9179e2da459b8bc317c22e4c53d8d190c0a2c6c3d98b7e949f417c9ce879b217a1fdc5988bbd1f822e321a2c34511f72da459b889d883a0f1c1ab927a868b1a6c0ac905f0c6a033c45d839f1b2e234c72b83452785191645d8b50848f2254123444f8902398c04a439fa17a3024590433b8026477c7c7938f1f01091e52780a30c8a031c42a8905113a0e7c22782470f76)) (q (ReplayFast.packedGroup 6 0x141c27080969c67151c48a8e32a6830b3441a52d388ca395a1bfc34d05e60dfa124c30304914b0e5d29347166d45f661882c9057e443c04a4e338a8e38cc8be86cb29454a6e6c48afea50b47243b3859b00f53b9e7738b409fe30d547f8517d8a8e46c445a8b49250a45f45ed528598621a5c9d38fb5250a0054034913d06024a6a957c81f1f694a168c689eea39f00c424f51c98ed60c0c3b3517da6b232e26bdc1791af545be1aa83af06e945b68b681791862373c049516d8132026c8b74d3997d220045e84a8994822a245668c24958b28e45408ac518490ece1d98d389ea73d4c20b50b78fee2cc283ac8d911ae0e8c3fb879a9f4b0d241564ebf97aa2c4c3c68b769c932ef49578ebf0e49391e1d783b7160138a647085a3242933de9d68b32987f0ebc67b4a1f968e2d2c3f78b4c91db4ee447645479166151a125c3010495242618284548f4f473c9ee92508a8f2e743d38909121e151c5e38bd317b24ea46c34909915e2422503c3611255242648e8bdb0f4e24247d288c50392110c5dd8547003235ac24692d30422454c22b8a069213242448e4a078dae23b2484c8c503923e942218547121205ec8be91e705ea4b6a484c8c503923e9422185470f4e2424503817325a609141818d6a91db4d644764a07a3ce105c03c80751ade287a484c8c50392110c961823b2666479c6b585a10b3605e434b8e491c51151e46281c91f4a41d450389090a8d281e1679341250a215c00a8179082e42dc8a445479f4a1e9c46281c90a8e281c8e488cb229615bc8b64547918a07247d29075268222d41f18a5d140e40f461f92c32296205c2b78546987f05ec61f8e470706382c7da4e4782f603347238c30987f03ac08d80cc940f23140e48fa520ea4d0445a8c3f140d4d0642c82cd250930fe2bb8fa520ea23140e48f33002e124461f807728a5281e5038095012e024ca4a5075915e41d28e7c44f002a4bdca4c51c99ade0914180917ca0eb1e9c46281c91f4a472448e82cf0032110c8a99221082e05cc60992d3268241d28e4c8c503923e9445a91c9297252dc1c2838b07ca03fc20b8413059a473c24854b7a29210fc2b794b713de05ec61d86a100de5072a5cc8c5039252e41228d6f06060c049a08410a97323140e4823b296e27bc0bd8c3b1f6a01bc389941d1c1615bc8a44c3b987620f2a5bc577296e20f42d0918d1e6639267248712a96f15dc6a351c98886472496dc8cb070947268e4824506064d0470251c9847635ac4108536a11b209c6de47a7915e1e9a619c07700ea20e2519c23923991e9e46281c91f4a423461987a7116a5294519801d0472312c03b844102e6472420982c90922026c2bd92da946752945199332a94b01d41208c4aa667452403d817323cd28ce41387672666209c51953338b3213948b68a0694671d9c2cc84e522da295c65a8a32a11b23140e48fa5116a30cc3d394a5102642d43b48239296e514c8a493330922382c84654b78ade13948b68a3314ae32d45034c339f4a23140e48c33123952d68a4914b070e090407a807aa96720748e44c33920652c445a84431ad631ac417883102e6472463c9065059230cc24854b1903635aaa57c76d01461da265bc49d0946106c38f8cb711c152b683482d2a957118419c84a2a953178c51f888aa94f22d457254a58f4e3f127d2cb9d1f4a2eec5ed86d729472f6c45a8f9ea5d32fa497488b523e5527e45a8b4c9f4b240c7d253558672221a7d2cfa526a94e3e24194989f234e3ca4c8489089f113c0bd8f90a93305e46e793dca71f120497b8483002e4e3a9eec0990e1642348b7c57722dd113e43682cd089e15dc3f5411f8902047a7d2c90f12124f745938b2b167232d47d253dda7ba2f629d2d3a519b14f769ee8909293e5262a50c79b19b1527e87f8a3514fa2b04a1a88b51689527647588e708ae20fc73153dd921222d49ee549b8a7a0dcaa4ccb9521fe2f12a4bc3550619525668f9251196a44ca9eecb83170e4f7459f4e3396c238cc3658e431c661bdc5ed4cc18d6e330430e41c983922f5aa49c96d15f50c7e15782ab063e09caa45c1e703ca038a0e4ce330d960722a44c73d213e24ac6728971083e06d46db41c996c2522c5c58bbb16c20724a44549199662d1216cc2d917dd523e0b881a8a91b206ca3b8c4f0fc9522e7218bdaa913240c5ec540fa81e2bfa501c013002e00545014e9f875e350c1ba821f1d3d384e33685f91c25521e67289451842260c06c837506f20f0c115548592e606d2a41c45d1a65504e07086b90c454ef60708622a2733fcc89c510d809e443270cc1771c31499638b83b0a467180c91950e3a256438a7a6c3c51e993a4e9ba9412990716e464141dd9d2607722ebce930bad3a964258ea4a0130f149324c8da2563232054c0a9201114de29b807a97f3238c5fc512f814e44ba6ddd12b1b75386670c93bc874b1d141d24a61a2562982a40c789077946be3ef91ae80d30b3c0344ec586d23b123cac0790f294c7630b931ca4eb007493a51bb8efe46ea8d2c355234951fe1e39102a1070fc4841444f90da113a9e7c173279d4e6e1ab939aa44f1c04913526d8c0649b2711c3f11c454dfe2c2937e8c8f172432351d9813a476286dc58521b5434e25e90d2a8fb3cec26c547b85ca0bb467f871d11193c4e22e8f12a8f3029405384a4a8ef) (ReplayFast.packedGroup 6 0x51049c9d1fb106d313682a8c4d21b54db62d790daa3f7510400691faa5ef287c3f7896d15f14b7e2c8858b0e4149c65f08739179d130628584c0a3571f5c5cf519d916e3652865cb4705465312688c07709d2250a507c6670c5d23fe13a920e82ef2d146888ae4811f432c48688b711e649c428e88ff011e22bc8ce8177141d467696f808f11e649c48ce8c11115e23fc4838beb0d3646345b38f6310da4bfc8d54a0f915e23fc96f890717d62f949388b6727da2f320bbd18d0d2e1a6c2b7816d02ee01ec83f889d141d477e9c78f6291ff432c486808f11e6432c8c6869b116e4db497b88ff0a3a477c47f808f117623cc34b856f231a304434d8f2f272621b4a715393811e3044479918d120e22bc0099392a9c746ac83f876502e20d4247fc08f11e61a5c2b78fb528a6207c47f51dfa3be05dc40f889d01254bde86588f324e222dc28e890711764bda938c8f3011e304434d88b7089e49c29b6c08f2196304448388b726da4e3ca69c8bb27314db6479936d116e023c608844f231d432e479808f116e22bc96f8855048e534ca7a94e31026432c7e28e0d0ed21f9447b869b2356313a99ecc4f267953d68c686970d3615bc0b68e072711538e96f94d311e64db69b68f2ea9a7023c479885529863ed29e0c93111594bde5ea8b2f16c22f64a7a8b490f46235c10b87ed10021da45e352dfa5ee4b7c565539997aa2d84a7b8b48a5bf22dc479851d011e1a6c8c6869725be15bc983c16d18264c1a97bc08f11e63ed456590879046421a96fcf2f26da13bc4499476a3ab22ac20050b7863a1f926a9d1d517b12b3645d9132859308ec154408f917222dc4578bd7011e241c45b82c9121a2f645b08d5314822b345ee8fbb13dd354e5ec8b6125be2f52164c8b716ee22dc1648bd293df22ec5a442c9916e023c483890d1aa650245ec87170c2e19e4164843f11762d249158a1105b62b245ce8bd515ea1e243f88d511bd604340cd8f830bbe2234a69849b04764fdc09a42c9916e23cc0478907121a2f6434d817302f205ec34b910f00f6159c5ea89ef1bd6106c1644d53916e2f4c479808f0d361a5c0bc88bb216e241c0b9817b0e2e22dc30b867925ee0b6c5fa8b49165e302466c8433269a0d543fe9479278229146a952f7a21e115403d8567059227ba85bc08f20bf241c45b8bd89efb01ec72dc829114a0bec6254e1d916e2f5a047c08f1a7f22dc4578bd691f70d2c11d82ae85ab0eb483e424b97a6361c5e3408f9172092c45b88af05aa091c04788f30d361a5c47d94011e4a3e546c98599013616f431886771a7e5294a7c807b069a05c4452876506a134fe457824b11f6500447986310cee04a416a8905116e1a6c0ac8617117629ec4b18bd317762cbc5b08b491efa1c6c0394a7b96a22cdc5b4845929c523ee45782d5120a4a6445b824704964e6431a80cf11f622ec6cb905f073e234c85b424b916e22bc16a824711e61a6c34b817304963c9499492ab1052227611b8768849723cc34b869b02e622dc45782d5048e4a1445782d5253223cc047869b02f222dc44e88f50495242600a8e5a913b218453d424b915e23cc34b869b02f205cc61888b7048e18d431683f5029605248c785670b7a303c03d82c325ee104412592cc85ab22e44578921115e023c479869b0d2e22dc484851d113a4e64a0086310cee166445d80cb1bc201d40b8819d05aa4b7470e82391a7d38765fa8d97155a08cc10a824d1692367c5b04de198d601ec47083010ed12276792889c921323cc047869b0d2e22dc0b981790bf623d420892150ace463a2fdc40d187a2382047c8b9011e22dc4578247120a23cc34b809d1b26026434d92991e5e218c04e848102e645f4208890908aa38741a385fa811f22bc490809d11e61a5c6c98099116e22bc31a8f2f019e12048be9153090222ec6f0808ea9fb077c51f4f7d947a2b245ce8bbb165e2d84a7a8357078e42ec3ff87fd1afe24dc1ba895f1ef94e6631a862d273219dc07b9284a9f70f1c84d50b797ea4f0c1ba90b6a5b34b645e952f786960abc18188a48593005416492f7082153e61f091f8a9ef28f45648fbb17b153d6597842917b1227694c8bd716c22274597408f97ae2d245fa808f165d428e5e78b3721462c6aa79c78916e953c63bf8bcca9df2f9c3be8bcea9db39bc1ba54eb97ce348c58d54e98d2e027404c8d931e5d539e6d08b44a9cb1fbc44254e39a662da2603cc07002d17ee2fd88a4a9c32f7c5e687f717d54f0e5e793032785537e3c18785160d53765a78beb166a391c72f83749cb746547c784331cb5536e2858548a9b309843bc54d783ce2b9aa6ac43322dd534e5ea8ebf1b0a2c4a5ffcbff0d35534679287eaa99f2bcc5a38b5f12da2e6aa66c8690fd5532e2328b50a9932d04773863ea95b52b420c54c7965a53165cd8b471b122bcaa5bd4b7171d530e16388190fc952ee8bd94baa9832dec4208b789e373c6c5e854bf9162151a70ec0771c3952f61618416a00f21048034c078a26301aa5dcf1f16f1484e04e809b24261a5aa5ccb2d06aa2d1aa5bc841171938ce27592148a8f38cc4858546a94701e47da503fa5c2104420c82fd207d526622b92b8a92b1be47da53dd8d963e7a9d6d2b917b54ea6a1a8b32a5372e9c5a9929b16714b0e5f792c316a14d1e9f58736a587119496145079b3a)))) (q (q (q (ReplayFast.packedGroup 6 0x22dc5c54e37916e386601e8b8a9aa7431c6a24d0d8daa1b6430083bb18ea402c8639375128e300c4a6897302ca34341ae8e6907fa25b46a98ce487fb107c24e82dd07f9354e4a3895f00ca1ad431184c901c607f46754d45a6ea28fc611841f093934365b28b5f0efa39f47a88c2328f620143ab4cd1883e308a650c0371b1d2ffe40d947725e61db23a8c03b083a33f475a80110ea23caa56cd0bd16ad092e9a7824a959b2ddc541c783178d24265c68b891a022e4a431ced51fb1218639c830c8ec3107477f470b9cc23612382c5e309fa0ef4a7e87248beb539c5ae45cb86122f542e1cb2f17a647b45c58bc7173a05f6561821f0fde44ac68c8d5f1a0a0fc4300900b1fb234ac29e8bbb1f7e306c672810f130e271479682bb108605f22a2c84320c1147e20d8d42874b1e94a6c429796f633745e541f799422e3a0bec7d526da38c2047cb770f122f5201ec03d121a05f4479803d10aa53d40fb8c11011e22bc527829686a3194431841f7811e0d4401e890511e61a6c0be918d10aa22dc2278099260a513c31881f702e2025428f93ae86a305f4227809911e63cba14bd203231d07de703807b068e14fa0f9c89b216d05f60fb88f3115e023c01e8a4f0d2e1a6c8b981f3052e50043188545116e50046c9809b011e13a4276803d115e22ec0be83ed070e2a0c780417d9b26027404d817d02e24b74118835082fb01ec0be823b069600648b54297915e07dc04788f30d2e07cc6c985c3007a17bc2748a4f26524aac45d9149046a0e2c1c2920f0c56154414b866a83e707dc047917311e61a6c34b88af007a293c48292e50c6a3adc06781f310c6218456683a483e707dc31a80cf011e3adc97288f30d2e45cc457803d149e24140f983a591764a143b041f391e622ec0fb8635019e023c75b92e50d3645cc0f9869706d222bc01e8a4f0a42185c1d285ef0ace22dc2e1854d00f64524028900104ea0eb466843a591761a6c0bc8635019e023c75b9173074a12042e543a591761a6c0bc8635019e023c75b8e3922e61a5c01e88b70b9644141d2914900a217d4a34854c8b97448468f925122ba44ca1d2d17d220a0d247b2922d229107de45d808f11e64f5c34d815903ee13b401e8905116e1c2a0fbc08f27ae137c27688f3007a24140fb8f9510c621843508c3102f224220fbc8f31176023c9eb84ed098622bc01e8905149e1a5c34d8d930b8622dc0bc81730bde22e406581f707ea0e9422b92d926910e969559329058600f40478411060a0bf438241f78cce172c2a880cf009e2f640fb8b35169e0d54a6e41f7a4120e940fb45cb83ea199c2e54acb84c229ee02782a8949f1e741234761a99e1d849158a4f15b238dc92e470ba5b229ea382c53f0c61172e88683e902a107dea5c93c2807b00f437b808f0d36197c0fb80c90c6107de2e5803d0dee1a5c2b7808f1ffa241c34d918d182207dc9c788b711e24e2428fc7ed1aa507de997809910da35148e1403d811e147c2748705007a172c4798acb003222540fb403d8a3e1c142e5808f09be13a4565808f115e51040069173182600f407d88bb07160e1c11883ec83ef03cc0479441001a482c0fb948f18251c16565870517fe023c28f84e90b961a6c0b88c131c311c263c28b168e0b172c3848bff0e16004c2278705011e482c45b8e3e97ff2b2c047851f11e613a426f85cb0d364c1c479869b0a3e22dc04784e90b96421c0b98d0d17fe194471fc8bb173a2bd45978b491c7e2d82865d0cb1659421e03d908702f9489610b90f68bff0fac153451f91e6172c04788af1822463434b869b0ade17fc9eb917325ca38e475b863500f6033c8e18acd1e5e024c45b8235058a147428f88bb259a08542a68297228a51049cc8760959b22bc0bc8acd1ec5470e04c844f02f9470698691c09a8b01dc03a8a73107a15dc9dd4c778f5e48924a1d3cd23862b8a3b0cb67169e524c5d145cb811e172c37b865f0d363ff4483869710661d846c980a3013617b42e187370aa206740f881430c611d862e5941f011d172e4578e1d0b96250c3b088af011e13b42748921280253122e5cacb011e1d842e58369128623cc29088af0c2e1a6c75b86350d2e38e4a7481f3019e155445b88bb18ee46749158bf31f0249745278b9d25ee1d5c3eb82170562334413a92cd241e34440064761915e250c6a28b67166a23cc34d8159083a1d8498d4d45811e4f5c27689432802130c45786311a8a194445b88bb252e432c5ea8d0517a547263cb91c8a7af023c4798ab89a2301dc2b5809302f92ae69eb8ab8928734444a1808f09da4b94a718acaa9ef08e43b654e398d635aa688c94311e63444a7b8acb011e13a44578bc122e64aac57d88bb23f622e4a7154f79a22250c457808f0b962bec5e08eb70c6a22eca71cba3019e45745a74d119596250c04794e309d245241b488f30a4222bc30b869b1ad645cc95581f3060622ec8fd920f17ee22e445b80cf1a21372e2408dcaa9c7538c5655105a2fa4412a71c8af11e6250c45b808f0b960da429086170d36110c6b58eb70c6a22ec34b81f32456516418180cf241e344613a8cd09287023c4798d1109da1a6c61881731285344647988af124222bc0478c310d3605cc4a188b717e646742618d11242a23843f68755178d45760f383b921392b3668f925122422b341e0915ca98b) (ReplayFast.packedGroup 6 0x1474044881b28ee51c43b384eb112502260be88f3120a083c4328bf3023e0ff48e1851d107e1f0433c8b4918ea2eec5b0835d0c0230941dd84591b3e4dd48638bd5178e39f42e5808904a6158c12345cb97aa34342e5456398ea1b642b188051d790ff601e88651715083e0be88f3120a047c01e820f0cf222dc34b851d0aaa463c0d5889503f62e2ca4691c3048f31d45648bbb16c22f545a493d3178e0eec86386011cfa1d44123873b099a348425c8cb709fe28fa123c35d072e04444978ab712e605941fe411f82fa083c08f8c1123bd047e0be820f1176047c60887a6823f05f44798d1d11fa047c2ba933f0fd5047e68e8483007a2fdc107817d116e46548998013002e005468f94551242120c8ca803d023e187426183bb08ae431c30086230026005400b89b10066269c12390ff133e3f147c84d1d82fa3044479817d22da083c9974bf791e605f47da88f51c092fd639c9496956f2514672892b2406044482249ab984224ac6728971056a10944adc1650809092e1eb91f882fb22dc5ce817d12b622dc5ea82471c32092c5ec8cc11775267e3008e7d11ba133449b894512be44a41cb8c2f0222038a4adcd6102fb22ec0be47c3a19a46d2385c0cf25d9177611f946d27a1170e17a82d282fb22dc0be8bd68a8b08fc1f0838482fb22dc93488b717a622dc01e867902fa2e745c58601177628f45648a8516c22d249e9835d07760c3439f87410a8a021415b9045218e101c0888e8d02c905f645b817d1739141e19f87f5110d05f643b88b70a0e110c0be8bf30f162eec5a48b13047e442c1c280cf07c210f68ae8af482fb141c45b803d02fa2e2c8e1844317f600f46588b8b177618041b483f111a2083c4798ac9169246c461285a5087a170c86386d90fe61fd44d68a3f0939170e22184570e1631e40c381e5218a05ec69a823f254d10f63008c25159200f4658844306d20fc44688845180625444ad89ab127e31842e18457218e17743e18ec7244610f417792571d52012a3e1cb1304aa08fc1af8385185e0f8457a45dda18e1804612839507360d84894810d01c6188c31286b51fc645fc51f87191119170e63c817329c505f628388b7007a2e2c8e1803d10ee2e2c6ca84430b8616940be83bb17ee287c55b8b4682fb31d430086791776110c4688ac916922f1c6128ac302fa085c22b8461221631e460180cf033e05ec31192a71dd6088c58945c3841e23cc8d84507916e23cc2e1820f0bba1e243c58b771626141c8d845dd916e2fd447985c31c322eec8e18745041e46c42d285dd0f862cbc2d28b49218e405463a8601184a0d5488f8eff0db233f43f98c23147e019c601888b094632dc4dd82530e3a34747f1947c8f8718045a4870b28262cba385d01518ea1804612846118061b643f98ea68db3405463a8887110a432451f45dd91e6083c45b85c31c32470c5dd91b10b4a31d44228b2f15922d241aa8f6d1f7e300c36c870b162617742838b768bbb3efc7b68c752902177451f920d1dc218f4807470b9d861c2a283c7af18621a6c283817318d5177629085dd29011b663e1830c8bbb0cfc24c8eeb1cc1170e01e8877116e2fcc5c5803d17ea470c33c8bbb1962234410788f32362169436c85dd178e1fbc44383391c7e170a2eec31b0bb91b665e3817da6ea431c1f88ac31a32267c68380850db205f474951b1a362463a905c7ef108a348a901c94d184204442da475186ba11643008df7195e1d428f6c35d2221267e5618d070efa1fbc8958d1926ea1804863899f184621146578c02933f1fbca72899f110d47a65b184591695470e01d803704fa29d2151c2a3168d45ae3c4878b160d443615d87d6a20b134c67386251fcf085c067910a8e1338945f28709179538967128fe7163116ee27e85baa10f421c5f28bcb0f062dea843d08729e22df274bcb7d09a62f32730c3bb1d2e1c9ca5585e31cc22dbc7df8b22841f22bc10750d986ba3ce62118f38a16f2d7422c8b44a10f1df4a794f2f916e2e72796c8b91731083e45b820f1c6f22e45ce420f916e38dc01e820f1cd938de45b820f11e6113c71b8f2d048e3cbc04e869b0d2e05cc7b2cd9325093cbe227824a9e5b083c490424b84962f62780cc4b047a01ea612c6d921b1083e482820e8bbb18048058c7515922f4c5e38b2f184a05f2107c8b711e6083c28e85dd1e5a3c045ea4f2d81320274436881b1c1a4ec492992309e0300f445b8e37041e07245dd8b6117a62a145648a3d0c020c244f78545877611641ae8d9f072e22b408881130e7e1d042928989180609542ed85448bbb22dc5ea8679061200f445b8e37041e23cc28e81c917e622ec5dd85dd1a1b18048058ac916c22f1c5a48e7d077611641ae896d1b3e0e5c57a824d02260444686863f0ea2176c27e85b720c2222c5bb8b130666013c1f082ac8ea331d46a98c028bbb31d42e5cbf51b2e18045648bbb16c22d2459784591b3e3db478885dd1a1a1d4431f420f916e2f5c2e588f311e2083a77fcfb92951083e240809d1862441422388df088a45f495591e90eda025410792e104660d4a2e5ce37116e2fcc2e54e3f98ea18048058c2595922f4c5e38d191849172e300900b18ea113c18488f3007a19e445d910508364854221858117ea51e42e58c2597a62eec5e38b2f0db21b546af8fbf1849172e31c85ca9c73)) (q (ReplayFast.packedGroup 6 0x22f49288c811aa5488e88488e8a4274b7c31050718cbe41c234ec69d238f4cbc92c4d73843e3b7c456434f85fe0d3a44ac1111129338630190ac94af1ac4348858911a91a7600b80150026295c34e487393b2165467286c305da338231fc60b0dc239cc31f84b10ac11a766b9826b10e646548d88f6311c6005400b80131362269c01988eb0d96477c7c791c7231e22f445f9251092231ec34e89cb2407528ca2951df878e14ba6b9cd731a2e0a748e3d1c7231d35ce00b80150026295e2328a5690e70054009801710e6295a6a9c9131a3d21ce8c788e3071e12442328017002a004c8e3801f10e61e943cc8a031ae6354c68b826a9aa746c47b18017002a004c3bd88e3071e124423283bb1362269c01988bd24a231f463d89cb23be21248fc923f252a1b2c37589d72276300c7588a590c7a403c6a951f990424b3a8efc017002a004c6b188e713ae1b2c8aa8fb49ae711946b9487391c6005400b801300863c343bc883f10e622f46b188e724a2275c36586e11c0a3ed44e551c7802a005c00980431e1a1e7c6b9877894af295c45f918e85e70bcc15451c38bf21ecc2a850f58f3e43d28dac15f290546c6458918ea2fb1b84659516d8f2e1de28aac075058e47aa89cc81f238d3aae3068eaaa26b195c288864ca25b198c7b4510f972a1adc5f750dda25a2da41ae8b50a1b3037431150698836364282fc0fb22693076672905b08c20d541af839b04a24e2a55ecabd007a2b72608c6031b22235431082ef032e164c672893700ce257c4dd89f520be41a4071836d182230744565069800e02e485684d8a0bf180c310859309a613144078c1101c602e405b88ad0f9248ca608c6210b263ca46088c20a07f001c05b9233206240f62d88560a02b1b5c3668b53007a2d0a7f9d2f326893fc633086309f7f0adc1ff4cd1884233427c8c8bf16a123c65db860b11e13cfe5a28af112da2d72798cf3116a13cf65cc8ba50d4e2e5a79cc3a916a13cc65f792c1196509ee13d839a9bbf377c4ee4ee199662d0275ecb990c022e1a759cf3f007a367a753d15516a13a4e20b8411039a42c2746c457082239b26cfcd9f140a2e0a736cf3d1c464e8a72bce5716a139867349337073539067208bee9c7f2a5c5cb4e1da132189470dcb7f09a62f3a70ccb3f1ba20e6a6e5c4651685370685e8b6a9b3f28146e04d8f9c4639a26b0d0692332104a0e1c1a5038607d269accb3163d024659c8b5301222fba68ed215082534365958d0d168934468f98b33187e2d32686c465187d32de800807a8163200c0584c49848201ea618c21706f5307e60f8bb517861a8c5c9450d8df6143260ed09f0e7e203a608d04d06b23b9440749b5893a127c19b89b483a7074c3874c0f9272270c3008d2b0c7e363c003850097ef142c270854c8e2701ec6358dbc8e1f1c3c01e8712818f00f40634a058c0618045cb42ab8462096c155436ba2f6087c6af87391b0e3404964836b087622b44a28edf1f0527ee3cb8766933f02e40cb8c1c91fb0e1c8a580fb060601ea478c7170c7239ac69348c798361892450c88f11c1225612a8989131a1494045860d0daa13fc31f4893967642ec58f46f7849a1de2227c1b1035e0e5a1fec5a70fa108163cc91f881132e5493e8bd0807b022448580890dee00f470d82050112241c5f5844f16ce22ec5a7845906ba0ff23a8c3b915f5113e102803d089e477a102c03d01121bdc70d88bb04090a7600b92fc840b0224483890d007a1d4445b8205053a2f9a102c089120e1d4433c87c117b22d24102835d16c108161dd8b61084611647f98d9f125202341ff8401040a02f44cb48398b26165469047a78f32418a3a8c44f116e4e3c8c7403d807a387234cc1ad03123cc230ec5d11b09172e5738ff116410ff604486f71e7109fe3fe87ff128900f645c803c84d7005c00980151409094e1dd88bf168100f6129803d011222dc48688d129a500f645b803d17a502a640390dc807b22dc5ce88b7007a02244868bd4807b22dc01e83bb13dd00f645b88bb169200f412983fd0b4a22dc5c58d510d7e1fc446b843719da02a423084631db102a613583fd0136094c01e8d51207a303c0fd87f111ae10cc04486f724261c5c48685a5116e2e2c35f91c318ea10dc20d8ced11a219e49ba85cb128a31845e3827f0a4202a430e877b0f162cbc5898239254e30cc831461d910a22346c28845147e0954089839a84ff2cbc11c8c49070a4bcc3de827f18664a9a2e5d34d1aa237ac3f887390efa2b0c66a8e311142158e0548d848a3b07a425143fd811209ac37b88b723610afe1a082511e62128a14ecb65270a022437b8b6521b22d32135c8bb1c3a22dc0448907121a4e64478829d0902022437b890718622434135832508220afca5783050d3220e215fc0890dee231c15f910e84d7120404486f7120e30c404e826b057e443c04a917d047240fa15fc3011b950a761298089121a241c45b86f718624bc45f98bc71b2a12043ab821704d60c9414e841084d7120404486f70132027497c8095221e372c15f89fa84a7417c044c8af0111072634d8697002634442bd411f9d66038a044c8b9007a047c04488b70391091ea4d862084273fcc91e9138811300f408f8089116e39b20bec21304d502260be8c110111083e10b947481133cbc45d817d11e6047c01e820f10ca) (ReplayFast.packedGroup 6 0x31ec54b8642812b025c04a801285171b846a741eb91aa48145d2411b8b2e1f8a020c28b102a214c3f181eb117e1e7c5f682951f2e2294199804100ee0b0459c921702350b0603b944082372dac7368c6e80830a2c40a88530f3e07ac3f182951f2e22941a58333247222f45d388bf16a62fb41dd87e500f64a1c2b68569176e39ac38688e10a2e004c305841b21ea09747a280410bf6102425281d903ae046ca07429583d622f45d388bf16a62fb414583bb102a214c3f28bc50f3e0a541608aff009e144c1a5915505ea2dac7368a7b06ba385a289cba7102a1f8c03d92870b32165c5db8e6b0a9a182c69842c1902a1f9447082f7250e23c214ac29511c201dc22592151cda4a6a14ac077174e2d4c1dd8bc504ea2b7454c8a5105262ce47b688e1083648545b58d8f19c6003c0088894852701dc0068fe48517246c0f5c79f10a62fb414581eb102e17dc45241eb92262fbc3cf8853117a07ac3968731113217c42fc87e50fc60a4ca7a918d23521a6c9e78013058201ea149cbb721a63f143168b9501121ab493c41eb97da244c1458bef0f3e214c45287ed1c0e206485e8b6b052605ac0f5949517de2edc46b8c0911aa106c59c86ad035203ec5ca429392262fbc5f6828b10a61e7c45287ed117e2d4c1dd88bd103242f45b582930026098487a82cd299a476c25f85370a2e2ce42ff835508663722149c8bf013a124470388130fda22f45d388bf17de214c85e93a716d62edc41a860b11ae302446a87df08362ce43568fe508262e54a07819f23ca1b2c28985ce851722fc5a983bb12262fbc451889b06960d241458733052601ec0f581ef034a06742488aff117a2e9c0868ce308262daa149c349069622fc5a9879f10a62b7454c8a5100ee4a1c5db88bd1c1a1f8c5d38bd10b3215a4305862d00262e540f686ad0c462bfc46e8ce101ba02e493c835f211d0a2e1a4834b10a615cc03d828b1c02004a145c34b10a615cc9438bb700f622fc5a9879f01360a2c87a84f9117a1f8c5d385990ada182c28b8e150c86013c836428b8696214c2b99287176e01ec45f825d05260a2c14a87e30ada30640204e1589f22e9c28b860b0aa619b48368642983309345a983bb17de22f45d38c190712033c0799099172915ce1a588bf16a60eec5f7885300ee15cc04d8e150fc63994149828b2296475c59c8bb721a60d542198cd924f61ab45ca4e65a27643d270ac333117e38545a94573866622fc5a983bb17de15cc70ace6516d515ce1a480131c2a2edc45f849100ee2fbc4298e630fc6476c2b990f500820a4c145816f22963c0c6b08b3923ca456e6778b9498332d4c59c80911832033c081810d029a2bfa89dd1d723b544ce5ca86ad176d44865c886ad1765442642f885d00253e3e3c28c031272308c4ff880b109e23547b1c58d1b093c365b08b4912da2bd274dcb890efa2e3a2ffca7b0bfd376e5ac835d1681367e07d807a8c7738bc31d8eb09ad319b402791c29aa707b439b4d1f843e00148598373032e3a6a5ffc5251e962966254862494071ebca7c47c98f921a224f5c8e7063623aa4ebc7af192d272e5a991131681121e24380129363027424849a7973e4e5c58548cb95f2353c5a647bf97160a7645f8b3e8087240c488804308860a74465838701fe104c45a8457297e22c445987bf17322e5c5a080ab174d1efe7358d9f1776503c3df8b85167e374450647bf8f7e31ec5a147bfa2b631ec577469d8b4218b21f2c0fb0c610a766b58443119623f42d0826b919218b20e4c62d0c621684438404388860f941c380f520fa52fc0758043070a084417a8903116a09ac04c82d31826072403d809b121e15b46b487e284d705fc7a992888393025c04a80932361010e221921b22a500ce4008dd2803f2dd43f78b78802f376c5c440138026471a00ac0bf22bd004e471918f0d3a51248d88f63002a005c00989b1134e00cc00f919507a2442429788eb03923e3c36588bd24a21b844e5804304d622fc2489202808746c47b1801f232a004c7868015002e463c88488eb244620fc45e92510dd6010c3bc877b0d3a51241e8808d026626c44d380331a2e439c14e8ce50f261e744f58a030e7226a2244c6bf077f1ff446a433b8152308a0e4c017002600544eb91b11ec6007c8ca918f0d3a512402189b1134e00cc78688e9190a23ac41f86cb0ef222f492886d70dc21bac68f89cb06763e3c45f81c922661f041df835d1bee30bc4a68cd32242084ca048a588677005c009801513ae46c47b1801f232a463c34e836914be1e4c19d401f91c6463c00a8017002644246a9801f0912206c916883f117e22f43f2849124a231ec4e58bff23f24a54627401f8026005400b918f2446005400b8013227629643df8a0323623d8c8c78d531e1a442434e944907a2238c02189b1006620fc45f8779117a44cc248879d24a2007c63d90c7108e272c8fc923f252a1b5c37589d71b1e25b415f513b8e8a354c8c780131e1a005400b910911c6010c91688bd107e494445f877918f612444e591f9247e4a54365913aa45b463c00b80150026488a3dfc521231e005c00a80130f7e20fc91147bfa3621a743a28d53231e004c7868015002e44244718043117e1de445e84910f7e494440a8c7b0fca1f8c4e5856f20a64a549624d538026005400b918f221209ac9118841053a))) (q (q (ReplayFast.packedGroup 6 0x1bac5695307973e1fdc5cd52fd96f21fdc5ba4d0b8e421c8c2c78d0aa5f3339405882270eb93b2e03285950b1a132c77e8ecaa5ef134c3c188a70eb233741128227043e3b8c49d8ce50b2a163c314853101be0122979c799018d4ba659092cd16ce2cec6cb93bea5c30ed41aa84769be710ec6f988d8a5bb11948ef4a558dce2952853c74b214d424637886211e52424296cc769048208e446e52cf8f1a3612966c8b116c14b1606986248417087c105904ca57b16e4188894c8eff1dfc40282231e3d4abe2b680b29bbb13646ee85e6a557180c3468689207e058c0438560a54f1e0c71852958d824362949c6bf28463482944cac7091233941f790e711d14a1e402842f044e415c60a4db388d236ca941c849284949f636e80310e4549e60cb86289823304484c4cf586b603641bb420b914e22ac10547c3931a0952265cf510eae1d5410f84ca8f031e041a08cf5219a1f0c4a680b11b0949a65a3877d16993efe83f857292471f543eb88451086248a005c00b0e821f4a235c35d125614944a8846b1f7d497e33186311ed203b2788c5230c410afe1db82be9d7f00dca4449b5879e26d2641cf111905259e75f8966a41718e4a32499f804a267a725c36929d9351e01e8d469b1f0e3c6c743238f02482a0f9c77d29c9060e19181f281e7214c725409381e6024a0b7c16f012505a60b4809282eb05d404940e981d2024a076c0ed012503ae075809282f705ec04940c98192024a059c0b30125006e00d818282ff006c0bf41858036061200cc0190305497600c817e92cf2c4c57a8b7712ce2f5292cc6ad161132565978bd717162bd464a933916c1495e3519472a007180c80152538c061aac2c58620a4a31b8c926c1131a5548fe5da8bc30d9a2e92419c83315f148f60679098a467532c5f7466f8cde2c7a916cb491626425c5b0511b9786079c57e510f84720852842d283171524768878bc481e3206c01e80f11026247229bc3bb169905c60b8809284db3de40778386824b08cc9e240f19036204c01e806f123103362bb84e704d901be037881f103a21c47f894be80df1a6c36588b500de00f445893c70f5901be40f907f02e601bc06694bf0a6e4f9c7f888dd01e2446c44c40cda55e1b2c037907f02e600f491686f30df21bd400982cd0d3e15dc3ed8f53106a3384945841b192642145f68b39174e2d4c9198093019a040c0928d2b24822e52919d2f92463085c3d15085a55e41fc0b9869f0d964212916c03d1036204c48b50858fbe345420c4537a55e41fc0b9869f210a1f7c20c928b03aa18c4324870e80df41fc0b9881f0a6e1f7c350881f20fe05cc40e91491ea6382c03780128a6f52cca28406f80de207429b516f8c0231fa84dc4e129b5143632b850c8c33229c46a86190ea9400631c87170d9a400495e41938326066c391501591822e82800c03d17613f4607c933499873c9454991170fc520ce419949e95a32b445d0483390662ec41c788b3174222bc568cbe923e631ea419c83311a222c45688a8d148a00f42a38be9123a50249d4490381320732419cfd117ce22c431c890312224ba21efc085010e213a021c915008507d60f287248087010ca5f88b110660eb41f183df165e2d241aa81f51fe2033c84d8bd8921f08bc1574833807a010c48e8833297e3fc49a2940124fe0324487900124424ccc2718092921f010c45892f1165e30245ec4833808620cca5f81f5268a028c7f8940124fe05e4064890f28120f8c1c192cb22924aac27484e30dea014c0498cc30025243ea5f81f51fe222c420d80cf116a2d248b78b2e919344243bc466f88ca2ce2135cb45202a2d020fac043007a24720a0c077091a5102021d4bf008609aa09fc1a706020e0c22640438086500446486308087232491889110086243c3168631098649fc0b9817907ea07d491688b1027e24043378f250d2e1b2c3d8413f8c62010c316927f07ea04fc0a0891102f205cc0fa88b51166458a918c03d0f5948b62778c6b242d0cae1958270a44721ac4368012a3632ccc8d88b2ca43705ac705841303a21932902cb410c162d0a8c1d1831729480e7ad873907622d8a8fcc45f16b5476e63d8b26a3af2c3c6408b0aa38f033404945cb9676172c5ab4f5b9eb62cb28e1cb6b06ae2ce28d8cb2319aa2c924d2c5b1057626644d2808b0dce4dfa846c7a92119465658b8b0500562c528c7c45b08ba107c926518d87c24c9273bcb271cee1b5c01e8b38a2770074a0650fb89ca01ea836c23f0f4e31ac46f93249f2f0d344524e6581ea0f641c340ef81de024a380c831287514462888d6d170514ce29992928dff1bfc3804e178b9a1c3a624cc4907091c06380801287bb0f7492f40e7827204ec05a80e690b3215c42c80129c2b294c1bb90b306f60d6c218908e9c031cf412a433ba37a2b1c19d4dc998f62e824d8c09b1361132e29284cb184534c63f285c70fd1338623d90fa98330dbc313407180e2104a53dc8bf15e9073620b8411039a1242478c4830902004a46ec661248e18c47b488a381e2024a1d9c355076522661678416912b13b463b42f3845e0bcc9db45978a16152626f85488597004c13382cb10d20cc20e2c1c50e6d15ce3b48767048213bc03d45138606091214ac295175510268958a388583097410a42958efa2ec204ac84117c9024e0498094812f) (ReplayFast.packedGroup 6 0x9fe5c78801171100ee05284292176236435989e104fd00d685d86170ffe10a468088d90b2a1c5c052835718b2314c1ba842724f63e0c067827f09863b4c31889830cc62784001803514b600ec11549e18b2a0294214835713c229f445649e18e821ffc4f04a7592161c5c01e80a7153610a446c90bb0b2a02941ab83c719d6316421382ed1f0625143058a7514f92a6e5d9860b17452a1e5488a4918092a06486890a93c33b4c3e589e094fb1a0476f81ff2735242e01e842911b2242c54d90bb0fda2a046318a8718a6085c53e8bbf1e062eea53ec4291502318c51a88d92176165435980a5150e314c176894512ba25244cc835706ea29f4468803d183e242c54d8617014e399c3f68deb1c8a46148209357098613bc27384ed27122dcc15884050d0222b43348f6f008e12d479a4a878852236401e80a7078e399a540c03d085223640538e67078e00f4485842911b242ec6298217014e234454d87ed124226767818bac921700f405380a508520d5c4858bb314622ea49c68dfd217623648288d010b2a1adc6118949128a26744cc895d078e0dd4804918493c33a74202490b807a029c0528429217623648288c630b2a399c3598a7d146a2514419c42906ae0f1c67591251ae519a6176925514d9029e05388af0f5912860428164814f3024053874501061fb44a740a7814e21dc66c845f194e063c60485950fda0d5c7d180a511a2128462c8c531292085c4f9880f0f82020c78186690c2e151c84246699812029c43b835708be3e8c66c8595014a329c0c784a118b225244f9880f18a6409c3e5898503fe08ac13a806713c2194e66c845f194e063c604859506ae0ec445687170d021b0a250ccd918121fb405384a1078a0ebc1ab8429294e245445a8b3f168e2d143348f8b168629e431844a1875e234430b8915116a3ce2053ccd908be329c0c78c090b2a409c1ab8fa3014a10a40538025016e25244a28ce5130a26644ae8c890942194c60588331b1a0f1407291bf0c360594042820d115920ce0ff8ec50455194e5c79023106512866048cd90b2a117c653818f06ae3e8c0528429204e029c012894512ba25244c28ce5016e033c30b865301ca0f1462981ff1d8a08ac5368801151a4f045d040a786ea0de41e183c5004e07fc419894918164f12052ca8115aa029456e8abd12163e2c56040a5814e0294214845f09412a0605380a508520f1c2524a79819e0de410b94ae94db1d247ea403b879210a41ab8375019e3d0c8208a8719e609d41b48f6f14e22a0453c8a7d00763cd4536945189da197c3174a798e2e0a04631803d14f13cd63c7852c895b12b479a44af895e1a247ec8585096e16bc742544f9e521884a09908ea8931e2c5f4511589864452a18d08b0025508e3d68b1d07962fb2a0fc3bb16a5503645e8bda818f1e7c06345db8bb61b3c39053bba77652ba9ebc0fb18d53b062808ec109ad495e3699256a26f1cf489b53d38bb64f3e42181f2a78b261411553c3926e25144b9892b095606e29dfc301034e01ea9ddc233047a01ec0b8869aa76f2be45a6896d17414ec61c080ef20fe1da29d7c5f309d6154a9d4c23700f54e8e318862d01ee304c69e539783ce0f3c09c538f8eda139c04953898fca1fa42e38578a6db27542f24e4f9c9e21d29a4c41108fa11ec009533f9ea6004a99cccb9167d042e085810718094c2e04e930aa66f37643215335976221045d741c182160702992c8b126b222bc5ed531b90a61f92983c4cd0eb130d607791c6918b1d144628e5300822f6a2e2cc351ea61a6c34f85c5002530d60bc8c349fd310e47f49056a5fb119c778503394aa25348739032a4df0fd46b0518581ca0014a18412d89f612bc821812d0a59417e36f86e312a13e366b5905f18d5391e3668f8d0e212a964028c148ba71b3c35285d30e41298e03c882f2309293e5978ae3149e2c7c969810d141a22dc59c4a4fa4de2c7c7238b0116524b4c58f8ae3021a00f459c91cf107e19bc5528a1914c627748b4839b115222ac1b0824d063231fc6da86431806253427c85250ef212a4821877b1646293c3cb8b33165a0d043aa90cd01614b4e45e8b26a4df22c459751cf91c619bc47450eb847a0aa2802cbe721d62f827d3c6b31289395e5a186ad167d384e81a87549bf7182c371810b0c81152602782ab0bf219b47098553097603ac08e81528a1314242a44dd791823e7a65ec469239d0fde1ec907c8147028c9a241938d9a1a9c46c82ef0c1619040c987231f4e22b434681af017e33941fb926e94131acc6fd4083a00a234404188b129c1020e99c88d1010639046eb890d2635020e46888bf1cae0eec969808d117e4b4c99a8c85010601f403f9324810722fc96988d11cae0eec8c093351bae21dc99c8cbd18462744504897719ca278c64488d1117e395c65986cb25a63214474931b07764cdc042808308ea213418c831111560d741b0835f1792310c24e84a31842058c08188d303d204bc08693070dda44d434892fd09561e0c2985337917e4b4c6429335264a36cc99b533991a222fc72b88b71c8232d499bc8bd260d288e30184d31445332e0ca8ccaa66b202c3fe8bc884c71e7c1318778a6674424649877898231ab46084ee586be3b92997d10911494c6e98d8bb8a64b4c945e4880d15114c963ff87f715894c6e3fb8bbc95a7)) (q (ReplayFast.packedGroup 6 0x165405d8027014a0d5c33488ad08be06de21488d90176409c65381ff0d02030a0c7c0a7217610a446c859501760bb4013820d014a0d5c548845f204e329c0ff818f129224dc67289f313be06dc45686811dc6030c13a8652836f0bb43a487cb101d033605d8027217610a446c859505da0294672845d06ae0da401d88ad05023b8c34140c3817642ec176842911b216540528027129226644a28983126e25cc1ab822b1a0215040618165010a06dc4854035884e000e1ab80a50176009c21488d92176165433488ad05da25244cc871706ea186c7c180cd0d02000c53880350a81031e05d90bb05da10a446c8595004e08340528357271a117c1e58ca706ea109c89382130c36031a066c0bb21760bb421488d90b2a009c052867d1f4d031e3408f8281770d5c2148379004a363410680a5217623642ca819908e21d1405d80c7126e449c4b9895f019a0f3445687cb07fe10140db80b709420592066c0a5041a10a446c90bb0b2a0d5c1bc802508e21d140cc80c7224e02ec22e80a717da0b8c5a788ad08de0332171c0a7117e2f5a109d0bb06ae22b422f80cd8f96409a063cceb06ae3e8c22e80a708be2fb205dc47106ae10a41bc88d9033242ec2ca87ed0426033c6c680a7014a0fc430d80bb0c921ffc1718fa3080a06dc0ac868102ca25c4644895d13b203943618129079a0f2438b8bdf17222ecc58c80cd018e3dcca578c970d3608cc33b864b238d192605d861b03321654012893712be40b2238c35708520de446c8199004a3634238861b017640b421488d92176165422e80a506ae25644af8c89126e41441718fa317a21014239868102c911c61ab842906f223640cc90bb0b2a00946c680a7014a22b423883cd01a22a445e6909f265911c61ab90bb01061f0421483791b1a029c1b48471179a2a749a944a19b220392238c42911b2066485d8595004a02941ab9051209a24dc4a4897312be26648c285410d5a1282109c20d014e33ac5f2420d88ba029c052842906ae42ec46c8deb21c216541068617042619e435984711b1a0de401280cf184624dc4a4895f133246141e68a9117da399c4f08ba318fa3e8463d4471842610a4053845d10ee37ac87088d92176165405286b3004e25244cc8a6902c21a044c2893712be083430b880106ae0da41f888ad14da09d4762932105022a64a118bd10f163dbc1ba84b5095a033c8c294511aea2e02109c20d0c2e10a422e88d92176165487080a506d2084c23880270c9209d41e58281084e1a0e38b8f828c93084c23890bb100210a446c90e11bd6256a109c3f106d22344053845d10ee42ec3f688010852236410686170b2a43846f580a506ae29245d9926b179a4c840ab89d725e61da43b38a79042e13bc7b983792776066449b89491f06257c4cc8717230a04a43248676841b0294053886d1492117443b8b910426261c6448aa317da1a0c21488d921760d5c762883306f2186c06c84a1115a0834200486d8d06117443b90bb100243842148deb11b211c44368b951d8a256e419818f273629a40ff90f1132920ce01390bb100210a446c859521c237ac0528357126e25243348973130a2664456822b14d2030c419486d88e2009c85d8801085223642ca90e11bd602941ab8aa3042625246448987130a29a42508375079608ac002883383fe4f62250caa30852236485d83570c3603644568165036e1282238c42908ba236485d859521c237ac052835706d236341bc83cd004a066449b894912e6257c4cc91850c36036445684a127c208362388473041a256a250d027194e128410646838852029c22e887711b242ec2ca90e11bd602941ab86791b221acc8908b95145229c449b8949128a257c4cc8ec50cfa36341bc83cd230919f621488d90d6642ec2ca80a506ae29f452d445d814e0294214835706d20fc401e8a81217623642ca8683078e31646298375084e0bb449b894912e6257c4cc883310da37ac5348159016e11740b28d91204204a433e8b83156a22f464a445d810a1174485d02b204d21b65d88d91171d20ce1ab890b15021a0c1e38c590852236421380a52176165462982ed00ce27d44a287170c2e3e0c4368a8d007620cc407486d8852236434183c7084e02941ab8c592176165462982ed129226646f5886d14d310a41ab840127360c4c815486da176242c34183c718a60bb421488d9084e0d5c62c8595014a185c38b8f830d0222b42148683078e42ec62982ed11b2109c1ab8c590b2a029449b895f129226641ba86171bd646144c28a6d0f16308c4c48fbb06823ad4252845b0262095a33ec4290d060f1c82088d9084e42ec2ca80a506ae316462982ed129226644c2860b115a29b41018541201619f47798f6e8d0729d42148a8111a2029c46c90bb0b2a292401e8bb30d6602945f290e1184621b422e8a9108b6300c2d2912110022f341b483f124d625244cc934d0fda242c1ab8c5306ea4d5c81580cf09da29a420289e116fa20fc341867d174616ee2ec85ba94eb029c4368459169e10a454088d9007a2ecc35990bb0b2a02945248be521c225244cc893712be4d346c8835707860f148c288c106f229d452dc669115921b654088d1014e00f485d8be510022f341b483f124d61fb44859027194e0ac40ac87e50fd221ac43690d300264d5c1e2930d244e2bea4f0d0812241) (ReplayFast.packedGroup 6 0x15c97c4c03806e015c8554bff806e015c6854ba9806e015c8194add80ae00dc848446b806e015c235492380ae00dc49144cb80ae00dc2654ad780ae00dc95e478180ae00dc3c04ad5806e015c94449a5806e015c4d24ac9806e2ffa560c05719a12af601b918e8163015c0584ab780ae347a19dc0570675088602b803704412ad602b80371c292aa601b80571f1d267e01b8057133d2a6e02b803715ad2a6602b803723bd18fe02b80370c7d2a4e01b8057181d2a4601b805718392a3e01b8057211d231e02b8037118d21ce02b8872936b00dc02b89b486d7015c01b836a9357015c01b89aa8d3300dc02b8698951b015c9c54a8b806e015c55b4a85806e3512540c03700ae3d1a53ec03700ae34a215fc057006e0afa123c057006e091a382c057006e1c1236cc0370db129e601b80571dfd29d602b8ca0926300dc4984a73806e015ca544a71806e3a7a536c0571d7d29a602b8edc94cf015c01b9434947f00dc02b8a3e924f00dc493453d80ae00dc29e4a5b80ae4e1a513c03700ae3d32441c03700ae220a0eec03703b9255e02b803712ad0fbe01b805707dd281e02b8037286d27d602b803719a5278601b80571d3914be02b80370a5d26b601b909e932b00dc02b90e692b7015c7dd495180ae00dc871494f806e015c8d6494d80ae26b24a4c03700ae39ca4a3c0371dbd251601b91288baf00dc2eb4939806e44ba49bc03700ae43a2499c03700ae306a32ec0370cb924be02b803720b524ae02b9048922b00dc7a54911806e3b8a487c0571dd5242e02b80371d49240601b8f5091bb015c01b8c82918b00dc02b8f2a90eb015c01b8ea290db015c7c144c9806e015c264483d806e015c7404833806e24ca407c037125d149601b85248f9700dc49547b5806e3082361c03700ae300a330c03700ae25422e2c057006e25322a3c03700ae24e21f1c03700ae251a045c03700ae022a0e5c057126d055e02b894880cf015c03340c780ae2512052c0571845028e02b8ce480df00dc02b8cce80870c0c8a2403b9162151c45788b50d863fc49a28661007649fca00817900de0724182830305f210440218f690192072c10a4043a68a1eb4021832b0cd64f74994406f9162151c3619345007649fc3308ff10146029448a806e814b067c7b49247113a0322037c03b1162151c36193450986010c480403b91621b0c45787ad018e055c597803b014a253c966403b80de1b0c48a88b1274e151c3309345122222bc2d0883d060a00ec43a87db065e3e64a0a403b8d862454458891100de151c9a285a1107a0bfc18288af018e055c7f886610f5a22d46618a9300760fd434d85c50d964f1a0abc8b10a8e19849a283e507c6055c2d094572289055e1f188b10a8e19841f28915274e3fc448888af02ae351c049856f046248848a58e4f08a5031e361891511624e9c2a38661268a3fc445780c707ca1ed40ab8d47012615bc03d82351c9e3c5a3dac5a100f60c1418192da818f01bc361891511624e9c2a393451fe2244445787ad165e297c9668d7b00260b3494580a50b4201ec18280c71f3246bc1978a72814b22c49d385471af6004c16689151fe2244445781571a8e4b9c89e87e50ade35849df8e4f019101be361891511624e9c2a393451fe222bc3d6806f1fe613bc05294af25b229ac9df87e510ea44f454592cc8e934afc7cf46fd8106235237dc08321791b0e45888af177622cc5ce87ad196a3f7a1b3c03706cd1a0ea6f8ed716211a066cf91e48b732a3c5b342e1a78e2f6a060c057006e0d746068e2f08de3ac423a84770b723a0404580c1017a26644568db7080e0b847b0467d81d60e1a329c9c30a01192e585878b174119265d286f1172506d66ed8476831b0ffc203818d0369186e584878b171d128637d86fd002500e63c48cfa806f186c54c84a115222a1401c8037117e299c2328c428c3722dc54244a191622a12238c35f140d117602b8d2b022245bc47589eb07264032109c16b1af9063e73b8b2a82eb1dec3b38bf2813f0b3c163817502d615b403d40818132026c9a481cc80ff09aca64407d813e09243f2405b8d7e39ea02cc057004639fc026405780b2015c02d807d00fe020476c8213031d10a631a84ef001a0e2a1e4c1032269084e10983c926e9109e0b7807a8427020403f807d00b6015c02c821315ba22dc76c43798d5a3482109c37904251016331924101ee491a1f3c2f903910f261bc83bb15510de645f8ac885c713e413e423d89be18b2109c46515510836409931a836f51dc40d876728061664a20418f91622b52078c8c50efa2fa2066ca270e45031e0788ff51875030e06186b30d622522061c8d911aa10dc40589488177197c64540a7991601ea052c769046608f446e403b8f6a0f9c9f4804f01da243c03d4035a7ce20a2001c0a706d2117401a8bed00060a0438b842906ae508c1ba80bb163a0864774938d1532009c10680a5217623642ca8199126e449c4ef803b019a1b0c39f948680071174053803517da0da413a80c701864f8400140c3818e09d422e80350176009c052842906ae2f1463190bb11b20bb42ca89370cd225cc45681b7018600140ff9018818f117401a80a717da10a41b488d927c2109a01ac213031e10a446c836924ca39bc1d880c70069084e0c7842911b209d410983c7084d084e85d842911b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14844128829213e22dc45f81d50afa39ac4498413201a0b5c2494893833e458216bc2d714c915f63cb8c97104a22dc7fe8f710cca22fc7648829213e13b46b288950cce3ddc3b5821723921fb42908ab922c21b2c71588a305a6301c672900d09263a346cb90bb11262cd45938ae3128630ba249cb511c5e2fba0eac797192e22dc45f882915623b2444a84ed1aca3dc433391c90ed64584451850b0982124c999857d03aa2ae2249c49323b2434a850c8eb2535427e0d391609d931e5c7b886670cca3ff47bb84ed0ed6085c64b87ed0a42427c4128ab110263b2411c8211116e4284869c63507ea4efc20b50ab8d962ae473550a185024b8c9f1900c9d931e5c64b909f105213b49728ec8a13f22dc848cf710cca3ff448f508f9ee219947fe9418a01b2d9c5b58b2116d22d8c5ac8ae716ba28848064a6591ae106c2088a64a10b1fa43f293790b8e464283cc85311493796316863109d2228c03d4acb809e0aa4565825d00262af6076814e801709ac5a29079169a00f49028b4116862d2c0058de516a1002e5a68ae500762d3c01e8b430e22041c6fd8d6d0a422d2c4718a1d07a6079c69786a90d4a36b43928a3f157a128c252841b11c21fb423c88450626002c3ea4479811611e283cd273168a00f45a1826b249e2b927f0ccaf1ec7211436147c98d4e374c3e481929df71db410b8efb06f53c2e46b80fb20f1395e45b8b489bd318c431680f709de378232ecb0d007a2c722b1c8d511b22b1c177859318b1147628e86b10d5a28a4052451d94622e1435f80a4889f118c227849e836312740d884a483671b0435f862506ee0dd48538203087243c4063402f87de028c05288e915ae25dc28e402387a237a43c58341004625147b181b3093a46f4251802f11a6029472b8d231b0a25dc4e885ad0bca423c01888bb226506ce1e883411ec61e2c4a280231bd2158c7f090611a4602944698977094a06c40f481b313a219742d583171e1617920d9c3d106823d8c2b188d111ce06ca7b1c437280d158e3c583d1128a0d04011856308d2118c89988bb1cad25164038f628047008c01382888ac70c6c2b185c519da028a2b1c8d1108e06ce84288b7226500be1e883410f1637a424e91bd219a128c4698d231b0a16342d6802f14522e142b180a3014a031c4fb8977211e021401881b3035a113c45580370d261574428402f87a21e2c1a0849d11a6348c6c285ad0b1a10cc25190cd237a1ab45188563014a031c4bb895d211e076c22788ab06c22514071802ea11f0d043c581e920be0c647854fc1814a3f0282fc87b0b5a235c2e284350145416e0f484a49e170f54785504995de2d6c1e0941108de0d7486f8c02a0670eec232913119652f5e01d8bd6a05b0d548224d558bc21a946aa502781162682811cbd92033374c5dd500d879a235c3048e03087221344258841077e0772805c0f51895402690a8fb6a003155c35586889ff3212c5e94ff5a4de18c21dfc6bb077d3fce2328b3e9fe31f2c4e4432d816a0e5a195d1b1166109c611283b284df09bc138832b065a398a7efc0e3101e257a7eac029004a189a7ddc0091f4f15840dc4fa1a2ca1882748cfd91d22469a7ccc0b70316058a7c7c0ab16793e2e19f8a609f0722c40b14f73820a107c2108a809edf2acc88b4f61834607e27a8c4d50d5634827a6ca5513d61b0a7a5c25b23993ce679c81e89e8f26540514f4399223cfe2e28ff89e730f8c4bd43258bca019c4ea417d864a05f279ad4ab0b8912f625e87669e67177c9674f2b90f61c9a786c9910d853a7674e8bbe9dff036407088ae9de720cc3e143cb879643b2775cd05177d3ba628785ef0aa118be219837b20ae033c3ac84c30c5d3b8e7778b969dbf2b5c25145498f66152276ec8470d853b5e1638e929d974a0c64a4ebf813a026438743cf81a624da0a7c1ed2372053a08cc1e7079e4e5c08c813a90d72704330448f80ce26ea242c48f10d61212247d379091d29e60f281df14f13a9604986309d472a143614e9fa7d2304a4d3c9a717353a768008ba09a1b2bc45cc8b45021a3432740c82b289939fe4c986c29cf703e4a10476f89de1dba739c2ff21d5396e03a8e5a807f00fc0a744878f56092a242c485090d3916a01876c9c2b171480b4d9f827e1db26bdcb1d0cb62c126bac789194a35841de4d73977234bc5794abd9bf60f4c0f38a3f09462af42524d6183be28fa087c10f0f69351e5d2864f1785025699280949a8b22fc9ac476f904e1dba694d1491ea50b263bd82c90d05347e2c88d0b833621b267dcb9b16ea512c5a34095812a2f7a672c01d01320b4c7998635214215ac90a919899a74f341b94cd18ffe1ff40514ccf97822e8c95986cd007a2eca649c6930d1e251c35480c6864f004c6498327221d330e0f281df276a028a653c11119431f2c33048b59e7e2e62459cf0d173922c64078972915f1ed4051445d89a631443aa82ed151900ee459803b115e1eb445a88b108b932562e280a288bb11745ce4c83945a2e945338b2688e31a7403d445da77231ec5d64037806e11c2061c03708b9015e02b80c2950f015c543466980ae19a262cc057224d314e01b8057289d30ee01b80572785308e01b805725ed308601b805725b9307601b805720bd306e01b80571d95304602b928e981f00dc02b8c10821700dc02b810a980b) (q (ReplayFast.packedGroup 6 0x2ca441f823d05b623543f680970f060a6c4ce8baa812f00ec5d98b8500fa2dc41dd8bb1042607ac232808d196628c454c8b2911d220fc11e82db11aa1fb421a841b190a18745d580971016028c06386f721020e2c5cb82171b6a285c2e280371bed1bde07d807b1c9a17dc049856d1802168a30ecbb1071e00ec19980fb00f62ac45d6433387160e1c11f93de85b710d420d8b8500fa2dc438b803b176628c44698d0b182216042c8807b01f642041c58b97042e0a6c3ae852b175613e431e8bad18861e4c37b429b80762ecc3c18a65175608fc586423d80762ecc23283bb0e2e28c446c829b2302235a0f5c03b176611941dd871714622d6c0f5835d08463e8c14d4213847a108c1098b5a847b08f416d803b176611941dd871714620a6e046829b10d9084e01d8bb3071e238c03e8b7104262e1211ec03b17660e3c471807d16e22e140f588d90427106c2198b2904262eac3c180971dae530a109c07510520904656920e83d731c45ad407d80fa2eb20e3c23d1bc9025e5d587171a962eac5188baf01061bf46808d1f1c6101f645f8b8503aa2eac5a1807d0f3a1e945d88b0d0046084c5da407d970a01f404b8bb103d607545d58b4300462ed422b865f11e6241c5db848b1a2e2ebc470908b242a12440e38dcc83d707545d58b431762008c5da8457117a2e5c32f81eb1a2e2ebc60983e51d3e2ca46c48aee83d707545d580231f0e2ed204bcb851226025c5da407d80762ecc5a183bb170a07545d588bd172e1c5c518807d161a29941098bb500462ec42fc890d176e372c6da88e91a960234642883f03d61fb440587f7114a072c4fa833312f63cdc7f784a303d204bc54841eb80762ecc5868b43176a28c45db8c211652352c6e58b8514ca1c5c0f588d71a16106c2c89443241d084e32f891317623e1c1a0803b176629945a183bb11e6372c76384a30836076447087370fda187203ec03b17662d0c1dd81d5175622f46ec85f91762008c5da8907176e372c03e81030196338c61f8b5b18f22ca203ec03b176637642fc8bb11b9607545d58b430776345c5d78023176a0a542f985ed0ba223cc45e865f0e6a417c24e833304262afc165826110d2403403e85fe8427075c0ac8db716b64854109505f883623843f6888d093600ec5d983bb172e18c474f80cf213a2bba6ecc03b17662d0c1dd865f11e637645da89130e6e2ec40ec8907176e372c68b849f175e106c6be81a30c6137665a181d51756008c5d8809791fe2d0c01d88bd172e2ecc5188dcb184223a4594883f28122bbc71f89dd188622ac1268dd9012d41265cb8a31140a2b1c13c500d847a3a926d5c907176923ce6d588f3176d3e1e4838bb69b5736ac5d64f7f87b231e475ac0ff221536ae36588bf1b55370e9d180ec9b5732cc5a1472d8e5a2292636c1e9093d2b6ea1993889553115c68b442786aa11d204fc2cd058e027c009856923b2109a08dc59f0235299601d8bb30f1e1e145b88bad03aa2eaa521c80b014927e65ad803b176641244f4c35d08e911c603c8471266218b24cbcc6d1d49256e01d8bb319ca0eec5a148ff921a2eda428d40915dd06b623186c2804700ec5d9877d10022eb40118851205235242c681ac90a300ec5d983bb15b60d7c857885080472eb4011884710a322dc5db41ad946200ec5d9877d1002235c21a83bb1a92066c0d690bf014a26244288255072a1254231888720be2232428c03b17661df44008db91b0a16b401141ad80762ecc3be838f100228c445483551a92235c3ab92c91652066c20d8435042e06b454688ff22a1008e01d8bb30efa28c44ad83bb071e20046e18433086e10d4594885100464a0c6e58cb311aa25144cb88a90eae4b2450381ac932f0eec1ca84771552263e5218660928b2b6c1af839490a320046a8917b1c621ce442285910146261c4e290db0fae07fc15d40239a921df41dd8dc3086a10dc219841b071e200442888a906be1d5c9648a8d042e09d4907802290a3200485f8851153627e44ff8463014a263c1ca89450bab2b6c12a41ad80762ecc17588010efa28c4454820106c235243aa8a8f2592342a0b2c3f102ca47e45db845914c9059620e803b17660f1c24f835706ea06444f48eb5093a33f46758a3107fe34cc0ff81ad016e0c2c4cb816512e225cc4c181cb07c608ac2ea93ce93d310741ab83f100762ecc1e38bb11f0e2edc8fc8d631c86321424f849d00622b5c188895907c627a46d586ed06ea237469981e503ce3dfa7c3cbb1000624145da4ec99116221c176858f014938ae45b8bac9b572d6c0018bb51b56241401d8bb3078e2d6c1ab841d06ea2edc8fc86eb093a127c6998191127202dc7c34dab96b6000c5da8e43120a2eda672c8bf1759325e266874b006e22b2603c3bb0efa055c4a8898514c2224a55cccaf00da36ac4424a6591762d0a52ccbdb007a2eb24a1cbab007a2f42449c113072e19960df8d2a8afb189483380e284f331fc9498c9483670d5423a88ad1fd22a8c1cc839703662bb49498643125634aa0d9c35501be0ecc311813704f206ca249c1d50a422e5445e8eb316a62bfc5d3810d1672037c3d68bed12864a6c816940f0b6a190c0df866113820b5e52c850083ab1e5c64b81d51026206c84741d5916e4244764889509da35943cb8f710cce19947fe8f770ed6085c8e48c970fda) (ReplayFast.packedGroup 6 0x9540428de31f12045a2e9c027044e087c1128d7b157e22fc7368c6716d601045a9841d1a662f8c78a81611da611ac2e989e0957f2f6c55ad36f18cd2a9e6e186308b8f44f43f487e5039a171c9a449f3878e42e2408ca691022440c0f289f308d2119c553808a955f261c4e282bb21b61f5254bc84526a92a467938723014606642188374885318d421484ef0eca5102536ce63106a204c0f587e3013e104a532c03b1235242e1e38c650f0614946af90b3043e29bc4854a318b8a28c46bf8f27014528c65038aaf1bcd28165028959065a038c0cb9100865b02e41964a0592aa171475683190735084e3118d810c0e20f2011c21319ca372c01149f9801a399465b499d88be24e424d896f014a0b747cd494187b200347328c48800b32141ae80c1000a20f2011c8eb0046238c7778e6a91e71cec282475388be44c472140bd86ba116467183ff0802127c24e82dd017a330a144c78b05111cd645390a88def031c547895d0af910ae07c92ec87b74b7c26b419591c2106c93d416786b61f2a09ac6dd07be239a084c7ff0856235a030c3c700c210c478780e106f622ac1ac835b0c4a188c26984c5032a1ed4252897f068208aa062c3c7250e0312011c023175903162698c2320e6189431080d91836296a04bc031094500be0ed81090269008e45e809716521cd45da80231756241c5db80c50b02003437b802f1a2e3edc5d74023812e2ca439a8bb5018a1604006806500762ecc0118b97140a00bc3be880309aa3484312858d019e36144428d190eaa1d745868caf175e22a439e8217045235f49e8838d12fe46345a183ad152e24ba062c09716521cd45da803b17661d4c5d588f3018a0f441e98b0d15de059c39c8baf10420a5600688ce82cf00ec5d98735176a025c594802f10ee1d4c14a80c507a22c341dd8b4311e61fb45d58757042e237c9e840c591e61fb401d8bb300462e5c01788770ea60a545d58735012e2ca437b87171462431c0b38b0d128203143ab82171a0e296c1ed86f0818b00ec5d98023172e00bc43b8753052a281447987ed15721bdc8638bab0e6a2ed438b8a3111521cf439d8907176e4a0c6d983e30cc21b0c51f897312f61f2c54280c50945059e01d8bb300462e5c01788770ea60a5450288f30fda2ae437b90c717561cd45da871714620d046918d850946256c454873d0e76241c5db88491b660f8c33086c312e625ec3e58a85018b07a4069810702ce03124adc75719ba341c192494180762ecc0118b97005e21dc3a98295140a23cc3f68ab90dee431c5d58097165228c413a83d707c22d0c5778c2f180e22a46838aa491e7256c47948ff8cc20d943e548f380462e5c01786f7218e1cd45da8097165228c44838d6b176e2d6c86790131b663a8a3a9c735176a025c594803b1766008c502875307760f441e98b43161a2bbc010823f019e03d4635885192821db23a9c735176a241c5db86f700462e5c0178a31219e345c8638baf1b6628fc24e816588363eda04bc09700762ecc1e380230dee00bc5cb90c70e6a2ed40b28b5b0e2e30fc6c48355022233f43a9858110a20a644bb88f3120e2edc68b9009175d214601d8bb3005e05945ad8735176a1d4c2c0921500462e5c1e386f706aa33f461f81111eda431ca558851176e433c68b86c3175e3edc479c87700762ecc5188bab052a200c26548518e6a36aa3a9c02300762ecc0178b97078e1bdc1aa8cfd1b123db48638735176a1c5c51880a512ee07a42518a3f219e3e1a39ace2b005e1bdc4ad8023172e46f45db8db325064122332c1bb0cc91bde37b802f10ee00ec71589188def241c5db8ce51b95187683380e10ea62ad228ed2bb15a900be01780968a2b4ffc312429b8de2294c3128591099a028c67c87ca805f2ec47d98bb111fe119401d8bb30776008c30b871714622b1c4748cb3190a0a6c21a8ee30c7236d49499049005e0b6e18c91068537127c46b849d11b2460428e89388047008c109ce2b176d07ae8a484ef0eda0e0c31a41898c9e491a011c023012f33945a1407d86823bf41128d67259d008e01d8bb314620eec232809703d62eac0118bb51a2e2ebc1098b2900fa304c6be8d6b2882106c5ad8581093e12746db835d190a11dc0c48a3e80fb084c594803b17660eec04b81eb17560e3c03e8b71170a28c40c380fb21022e5c14d8b5b1c6a0d74758863b0c7a044445691bb0e7629b214dc09703d62eac0118bb5170a084c59480fb21022e5c01d8bb308ca345c5d7807728821fb403e823d22162bbc10b89dd11523052109c03b1766119404b83bb03d62eac68b8baf170a008c5da8877071e01f44798717146205949438c3f16b6040c1098d7d047a38fc32790810c9a2eb428a9244847b01dc33180f70c6e4e8c279412b987e0d5424f8375089e04ac05a81e9099625da109cc3f06aa106c90a849f06ea113c2c0812b03223f020f5c03b1766025c23283bb170a28c40f58b2902ca0d545ad8a991a2e2ed45d7881b1f6e106c90a837309de30da0f5c03b012e21dc232838f170a07ac11e8bad083623a499a821320fe03ec199421380fa2dc401d8bb30f122e143d38b0d241e0d0410b905d10a107ae01d8bb3012e11941dd8b850e2e2ed4a048d17175e206c6b589f8812f2ec47d98bb108ca00ec5d983bb00fa2dc45c28a310426023454c88e91966))) (q (q (ReplayFast.packedGroup 6 0x25fc4c185c5183a19047f1810e83eb16a43058501138625ac42a81148073178c0fa8d75108600e253cc7f50fe6079453c80a51ec529ce3c48ca503be178c0fa8bb51d9a238c6b684fd0e0a29cc54d831b22fd258628080e312c2270a7b5c8b7165d0ef62f18ca51ed607d40ef85c501620ef27c3c43501493e063b3876d0f5e29aa7b5c5e30e4a3b343524ebb9ef63aea79ec1110a493cde8dc80128f93182c3e487fd1ba50ede27a8b4f076e2c62565c5ab2192494c4ab458f910e163c445422f9ad2143c02785f90b2e0d2c5658303045e2294076814f22113a460f787368ce3229c3384c1b8d9a3a4202fc05f1835109e1ac84269e1b1d149014f05882a3e02780c8a9214d38763018e1c812337940484eff9c4a4c220e0c1db0381330e03c91fa8e2b344c66146798cf21c5200dc6790035006633c80188e1b19e492e417f8cf205fa0c2c679030915e633c85788aff19e42bf41818cf2060234fc6790e19008e34f80228d2f1a5c011469b8d36008a777d3ab004505ee0bd802282e305c401145718ae2008a34ac695004505b60b6802282e705cc011417982f2008a2b5c56b00451c1e38380228df31be401146f58dea008a379c6f3004515d62ba80228e071c0c01145678ace008a2bbc577004515be2b780229dd32ed448b4ee390ee23d2338c8a90ce11e061db87809d231a8c7484c3b804a30ea60dc59118352ade35692aa93570d5c4d54873968621ca213c001156d091e1238374876b0ed42134ec9804e3b22265d12b09953b5e356903e82ef10540bb406191a241d202ec05d00c1070637181c0890b0cbc24246078c0e4b12760c3c7250d0a5e14b8b909d474e645eb46058c0a2df274dd0a316f93a5e89f88f692fb25f45a740a78cbe029a6eec7ab1e0133262c58ddc87ab180c80043b987aa3322017c3b9005d39e60128efe9ceb12a47604c558f1e3c12085cc55021515261ec85488443009c1104e6b87c241b2547c029151d2a360138a8c93f30f644fc4e678f3a3ba2334c0270cd11426328850885570f5c1554e5f8f2e426a5fbc79717ed32ae6558a488a6f14dc5c8464b8c962bea40fc81f287503c607887ac9ca749a45a74041807a010271fce9b15b538ae69d8bd69c4b53bc5be4de7a6262e8a6f2d3e10f59309e6138b7c9bc7394c3d64533897614ca6ecce6f163137366e188bf1a75372e45f8dc28d431a840114a1b9f6a008a2e9c1e707a61c9450d84a4807700ec2e9433380760cca6e1c03b23811c2601d8708999f00ec6674db780764f6a2dcc03b0b712a1e01d8a8682eb00ec0ba4dab80763eba2ffc03b0bfd010601d80409b0300ec8434d7b80763a5a6b3c03b1c49358601d94e0955b00ec556492d807624b26a7c03b1cbd347e01d929899f300ec9864c9380764a8a5f9c03b25dd2fae01d920e97cb00ec9904bdf80764a825e6c03b252d09a601d826887db00ec1f64b1980762c625e0c03b1781292601d8a48923f00ec48f4673807619ca5d1c03b17bd0fae01d83ea87d300ec1f44b4f80762d3a5c8c03b17c9245e01d891696fb00ec5f54b3580762df233bc03b0ced2bee01d8ba28ceb00ec33a4adb80762e42536c03b1669246e01d8afa918700ec46147bd80761ef23dbc03b0f6d23de01d8bcc8f7300ec3dc47bb80761eea47ac03b17e5064e01d803d1235027e54f89eb0b8900f645c88b7120a243404f803d0326008a42acf6b0d19064e5dd8a3d17b22f1c5ce86a70c161b3446a88d9101a202c21b80a303261a347b589ac8ee72eec5ec86a728bd1d8601d8beb16d22f3c3b08b1a8ea342f46e98b5c8ce31cec39e8a8a8ac71ecc027866d20dd105601d922b0ea22d3a04fc90d11ea00ec3b9856319f221544098d130fc6027c45c88f71f8a1db43d487ab00aa1054209837d08820e0c84a8a6d0ce123de3b98563120a33e442a88131a261f8c04f88b9007a008c47b859915b6104c07488b70836471c0818d1f11b2324c5e14d1f920a22e401e80231e7a355c60fc6cd1775158e4828d1f1172215440987e30aaa1d1401e802311c61f0443b88bb2456353c7598c1f0d12284491f8e750ac618826a7c03b19f2215440987731a261f8c04f8905117211b433b88f50c5a104c7fa859922911dce42a88130fc622e445b8555120a1dcc01e80231a9e1a24305919b1749353e01e80231a662f623b9c03d004648fc3b98d338d4e2eea3b9c77318e239e268fc8b910aa204c3f18555120a00ec01e80231746182c6678beb1cce1a2267cc81326852d9e0418b66924300ec4904ce58106235a2a6c5f30a99330e3f2809f0fc532de2a389fe99271c445d240dd8c42188c06e8a8e9893199c7b84c37878e4712603c4431f192fb601d9409123d246601d8918976f0414292468f93c21a3a00fc01f16f52ed601e80228d4b07946b0468f99261a943474bb3a19a128c6428a551e71100e0af84028b8708442e142bb9e1a0aea5d8c037018d29c61aa8a70975f353c5cc4bad8fba3a4a2e6c111120117062e685c10e6d2eae5cd8d3716e92e5e600862c970b488c8584b718b9e004a47ed14911f92d9e6e988d708662caa10cc2190a492d6e5dd941717152d0e012802706f50ebe51f83af094a52ac2178c9496534b345b347ad8f5a2fb2586c55d0aae22ba577c6930e361a42042c35d1da622b43058613072a338c29289651312) (ReplayFast.packedGroup 6 0xb541d6800d07ee0e1c1c280fb00f608ec570507d81f6323a761c0530f6e0aba6abcff505a924ae740891e87230e1c31a84e900190e26327891e85ab0e2416a907d0f590b561c482d5082a26bc57d94091c82355c5da4389882a50244d783ad12563b0c84142d5882a0edc07c863505aa00342718103075a0e2411891c702b2106c4958b4f0b722ca41c8840085ab0b5420a50838776395c5a9507d882a26bca0483ad12563b0c1d68415125650244d78bc11e672bec8418b289d870eec5a08b4521062cea720cccf077609aa495c44320f916ee8e1911088f339046048bee83e71eb44218bdb03e622148308bd10fda357458e40d597d22e045ed8be307e2182c23c80af01aa210c2ad86df0b7502be0df80ae88f3118498a40d58c161eb41e38a510cc21b0c2e2847918c20d547728ed30a4a04441cc86410c860954761892b086203541ba492ba1523ccc495518d83c228fa8c2d16b07ea008c34d859924c145ae31886350e52166434b481196f2238c5208bbd123e21dc4084c3198621db2072c32d01c9459636986c2835b11840d6516195f2341457b4eeb977a3bac5dc5151906e44fe03d8631034e238289ec92508022d6289ac4df098144ce6be8fb7033e44c679286348d8f1b1c897c1cb13bd39ce2ba8696988f00747268c4700ee15e23e9c0fb0f4e1e646b284ef09ce01ec049825d1ce5157e3eb87d31096157a153c2a5054e1ecc02951298ade1fa2893c173224239340bd51218aee1f8a887c8bd11e943a687494270d2d08ce119910784ba4732194c32900261be434b4edd90923b72880cd771bea3b744734c7790ce31da87dc6cb0d2d43b687687e2a1e31f8ca6190ed8ade01ea874d0b11b3a0cba873d16f1b6a1b0a871c7550eba1cf41758a8c8227044c0888a86a173374c5e040e982e622640d480e90aee008a84fc16d0d35408e2cf85fc98ef15d43f149d7900e029244ac57510d71bd434b4645a48e03dc84044a182e6008a1e2c60b222627ac5699141195e21aa0bbc3c5112a12848b089d718d6228c25384ed0f5e1dac10b8bfd019e07546248ffd04ea2cbc290837714220d541ac835b0a4a24f402681770a3322ec48f43c58f5e13b45fe8dcd18921ebc2768bfd14da0f1448d44a19ee2128432f891689432ed40ea8bd903aa2f4c5ea87f11ffa408a1a9cafb079a2bb2198c3550c89071625085190bfa004c0e2864c84cb13ac2f985a30ad63e0420c817902f6004c63b826506a60cc21e1c3c314d90cbe0bd869a86430c84197872c9ac30f64a5a496b93d62ea2127cff5049d17de9919284849f093c87444d99a2e2e42127c5f70fda093c26c8d6b16fa25ac6b0914921721664272802302f608e4873505f8dea1cda477c793119117de3f6905f049e13646b58b7d12d635845da88ef213e1044040841713620c9c0b9817b00f615ac2fb84e50b45427e47787ed049e13646b58b7d12d635845eb8f031ab608442e18fc982e624a687d817a91df1fb41278d6b16fa25ac6b0824121cd136682f8ba311de2df426c90e31721136647784d916f923be47787ad12522b6c5d18a491f92427c5638cd0a13f21345d44fc98f5a3e2649688e891df25ac486905e897f12fc7e447c78d961a6a127cb29169e417c5d184591f12093c5368b2909b2000c5be44d99226417a127d05f049e13620aec40107fe057c0ae87c7056e028c47786e50b89093e3f6824f213e439e7818bd6a13f2d3c594845920be3e245d1424f969e2ca422c905f1746093c7c4c96b17222df44838d170f59093e5eb8ba3165216e411f824120be244c1278b7d08460edc11c8b4f1f1203ac48687ad19c6040c9d991c6849f2df43f68d5b076e2c645a784591492129c27288bd00f62bec0c38cd119c604443da824f07293e2611f891b076e2d3c59484590b720e5c086909e92532d3c82f87ed1f12439c8748bd715621e4c78187a7216208e41db809321020ccc9208afb2292246c0868b290b7224a2874d05f21ce244c5be8a6d21d224343d650eb8986356a874cb4f1492299a873d05f174625ac5c88b7d21c7241c86fc7ad125a345a7c4d05f09b335844898f88891f180c34490310aba13640c5848ea0bf417c5eb50d3870e0e2c11f83eca0bf417c45b87aca0bf2f5c47188bf125a417a42fc79910be09841a48779114a14cc3b342bb86260aea858c4e70ecd1f662c090b10fb143066b18b28a1770e1c1c280ff0b8542e66ad8bd6a1630ac490a8410a1531fd43f980a2813f31fc04f50a7894e1ed2851cbd7213f22f457d509b91d2213484a45c3882e3d4c2e15095953e321436150918132170c040508f90964302843c44322a631e407f838707160f5c6b75075953e2654474506f97ae1c1e45e8cce8e071c1c3818012a0db2304667505f978222f46408afaa0bb1a5c9c18022a0933bdc6c993f50d353e5645f8b4e8a7f3bdc2cc8f251f2a1a6ca20853f03423662645c667191540fe45e8bd6a00324b47fac8bf17ad3f06a568ebf0d353ed622183f69f6707940ef8c949f5f22fc4964cf9917e33e27d1c3ff080e2b040af86c288071f1c20189949f373e740ae91d49f1b45ac58b878f16f51a3e36687390c1622b489b83651f3a3194586868e9f132e8c5c887ef11ed3d8e91482149aeb2e7c3f78b9a983b005c5c7496b97461fc45c84855974a3f645c9410f8c16)) (q (ReplayFast.packedGroup 6 0x7e2146d11311ce1b445cc41f983020c8c55a902303f212cc47088a120a61fb4146838b070e085c1eb88bf202d0a3631886350a6a0e2c1c383ed051a1de44615023956a247a80bcd9524123ed63ab8bc69def008c77b869a956b197c318489f917a1432191c323113d143655a8bba864703ec0c08323207601ec328900d0a1a2eb448984b303023ff475b84c325d63cce45e9326975b0b0ca5e80810e19143675b903b00f619443798d9f175a52f434b904b0a1a364a775d3fb27ca0a4a191c323113f03ec214c91f191e2382191c1810a421c5c32f900d0852367c7fe8eeb1226227c384802b17c62f445f98aff174e2fa458e87ef1bf6182c55c83231b0a17142c590169dd7060407d80a70302197c806823517d610a4470823505f20b044594d9fa0ba412431644298302197c80680fb0852029c5d6c2c3297a02049a493eb0e1a17b482f4429896635ac21489130302197c80680fb014e007403c8235058652f404081cd0e1a02742bd84f10c5a1a5c26186cb11da4baa495c8ab0d2123fe241817e8b330a4c5f18bd116a62e9c5b5860b23d91636460829e8b0723ac5e2442b871608d4215838a8a333ccc5e2442b847636da14fc6cd0da22e9a13bce6d05260e445e28b5321e62e9a0c0c18104ee0a7c0c08fb708550a7e483859884ef06047db88e1102a35f407d8077123e09dc1c5838707ae367c289427783023edc4708815123e50246be80fb21021fb403a818700ee006c1b4892b0c6218d48f287330e523c9425d81a90d2e09dc14f88c284ef05642618d811cda420c0c2809905a2534441f93731396221c442875d128a3984172875504ee2a3445385830b1a1a4214fc8fd21ee36dc146829f175a1de20c0c1811176060445c818111c2241416a8907176a12cc28c80f91a3e16849c945198fda14640678f0511fe39262618d1e91ff36047758e3117be1b3472443b983ce0ee22fdc60b17d22f8c5e892eb0fde444489b8ab9098e2a5c47f418183022304470818107ee17ec28c907d123d17ee0c091f503023ed42fd402ba0462e7c5d0802b16b1408e3708c7b1c864da46668b649f6b244c45f8c17a6b221ae8898b9c8bf72384214891302821fb42fd886b222e18d4930905d01261a6c2cd8c17013615ea435c86b0d2e008c0e7904e90d7155445f8d9526b24ae43e893688bf723842148913028217ec88b92610d2e30f48a988bf293117ee47084291226050400e90650ae24d242fd82f90d2e1ca40e445718ae221aa139c82d0d39060613981810966006c47089130fda10a40a08d8128123ed45a98bd115fe29445c08be917e62f8c5d3810d09a22b0c671821716d6442c067909d026e00bc0f08529110a22344218a3e9f6b36043f684090d3a2fe437486eb0d9620b434b869b1e4a30f42cd86351f6a39b4982809b0af6129c8418d172506408c3305083a76e2d927dac69d17f21ba437581cd1d1a0274184857b0cc2129c7da8d1720472d2c01b92d49f6b2be45a6803713b920b63708bf88d3b2e7c5a09193174110a69eb84288527319c63d8b9884e706040fc88e1123e323c07d8519105a0a4a0c0c4b30302193c489862d09863ed497589af1f6a193c316908101f6244c02988e10d3a445c8a8801d06060bfc45e8beb0f6e0aa413987b1013a0264365902324313ed684080fb24393cce7368f33146a2ee45de8b5d168a1ce41ae8e2f197222b437386e50d0e213420386610572251a799ce6d18cd3a867368c67177506060fc88e1123e06046478f25117a2eec5ed8ea11cda4fec63390fa9d431284728c6d11f3d07e60fc891e830318d431680fb0c9e0602507c0f9141d393e31a8f252805367e00e91e49aaf0034221882f09de367c31a489f84624f4226cc99700f512ce7fa889f2812136444f84b30cbe40344958c078892112c053492b9afa03ec1c5838704620fb2259c4d9113e241c49687ad09660b5449580fb1afa304c221800d027e07c457d8c7b14f715bc82e41f18c9e18b44cb8f250fc622f4727937903e21702495c9070f5a420457d8c7b0c6218d43948f250d2d227e2598d3f123d10ae4708d7d00ea03e421588db048a007488b86348b3335f407d8631117219da259c4d91226241440a87ad096603e45e08d6b1b623cca259c9050f5a13644898bc1102a006c48d8d6b11c22ca420d84b289b3136469f87ac89b32e8c5a7846509b2244c2cc429381f2456431a9117003a0a4c12287a08b332d3c2b2cbc1207e32d457d42d58852301c07d8c6b288223842778d9e83f32094a20842911c201dc03c83831ca1006e16a88bb05aa07e4460801a87232bc46338afe854b216490041f9a10629ec03b81d39ad60606647891e80370eb416a8d5703022b8453d908307220a9403b81f9113e115c0e983ab24c6096c049892b00ee15ac2b2801b0d3e075c00941d380ee46842cc905d0ace074c34d489f87a62bc457f8c8115d916661e982ab95ce2bb48448afe854b014c33b8d1f132e13bc12d823105560a9445f889f0f6d0e461c885198cee18c20c0d08314f601dc16a83ad1fa203e47da83f7135e146411886350b32138c08e91c70386053414783ab1176477496b81810e1e1a5a28ccd5714f626bc16a8fb50a3224148c783d1161e2c2c7508b04a31f0f4458e4a0f89d2283a28cc2d50a3229eea048d5707a629ec16a50839aae) (ReplayFast.packedGroup 6 0x3c0ef858303e2516c71a86cb0d36174e34b859987ea44c22c1c01b001e077c6be84b328b638d4365869b22661a5a259c4a102e63c9401cd2610d35006e00781df0072006a1fdc1a703423bdc31a401b8036003c0ef805307d623848c28c6b10620a3c1fa8173039218d4736872909ce1d7c3b286970af602741a782af28b6420c68b93ee851f1a6c77b92608037003c0ef801b007307c4736945b2106345c01c8b9e83e3461490a401b801e077c00d88e083bf4204379814d87ea1a6a087c2bb1889006e00d869d174d006e00d8b23167a2ba45c0810d2071006e6c09185106e0be43f68e8d003600e65988af716962f8c08692912419006ea63929b1c621ce44748c851a2e131c3ab884d1eb2344457c821f0215003e0a688bb0966006c087800d1aae003c507814d120a26bc4838443083600e43e081df216e07c41478b4108b22d62147cbb50d9a070422c8a1d14e62cf20efc01b021e106c259800d1aae003c507814d120a241c22180391042077c76389af01f2347c7929403116e37b458941df916e2f520e0cbb50d9a28845b28a7316a900e650789af00720a8c0e081f0807326bc2c0849d093e00e45168b9f17362e645d093d30d4900e6507849f176a160430582770d9a00e45da860b1cae0d748ce88ac8073077c6c08a2116ca2d8c5af8b5527a629e401c427797722d745a291ed17790536087800d001e283c07c8d5708860fec7e8814d1042393a0a6c01b0966043c0068d57001e283c4d7827707f63f4410b858108860534147853f117e2afa29fcbc508be2d72147c29314a22f445b58b81174e2f8c5e2868f0f061ce49ea414d801e0fec1ec8fd104ee043c00689af141e03e46ab844b08862fb42fa8635105614fc77b86970386468475f8da7029a0eac147805487f7043c006800f135e09dc6ab85810886106c00d8e6d07f6247c2c182dd852612745288bd116a62dac5d38bc506ba113c1ff860b053e3e6c45682dd0ce1160e410856f0d2e008c0e788590fc50fee08784431cda003c4d782771aae1664087800d001e09dc07c8d570b02110c20d801b17da17d431a882b0a7e1a5c3658e6d0b0638d45288b53017a2daa13bd409001f003c45d89b904ee043c006897d207614846ab85810886106c259801b0e3e0aac1fd87c1116a247c5b58ba7178a21dc22d8f130c160a7c0f38dad1e7e1c921fdd03b0ba62f445b58ba717c6247c5e287390c163a0414f88ad0aaa0fec34945d3851a3bac22f802b107e23943ce8b5d1056174a4dcc277021e00344be903b001e110c20d801b117e26e452c845f27c64fea4dcc49f26ce26e253dc8bf0a1925f600788c112f926e692d8afe92fb09dc007810f001a110c20d801b0cee265c4be85f4916b0a3422f88b50b6e37c45ac497d83f61c7c155897d16d62e045d38bc508b61b346b6871118ca13f4085497d917e3baa38fc2ab0526496c24f45f5858229ec3184277821e112c22480a71226003c2fa871f04ed22d6234846708be1b0c5ac8993141a041e083863e91432fa422f8b648e3f043c22185fb917e4dbc5ed45f59182003a13bc10f001a003c2c0841b0036284413b82a50a6a0e4428cc49d0a32127a29acaed18f62bfa28cc1db23190e4690f8b81174e13f436f8dee854b37245f4427784ee22fc9d6400f801e22e4087800f088622dc45941f1a70a2d920e0d1e91c923412007c1c103e2247c43b87c1021e110c736841b0966006c152800f0bf62f12007ce6d18ce38d42fa86e7001e27d2152c1f10382247c087800d088639b420d84b3003615bc34b80230d96073c0ac82a5056243442fd8e4329ae127a0f8c10f08961124053810f038209dc489800d1042355c2c0844b0886006c1c89081027e07c21c8ce6d21062844a2d88e9190a31ec41f884916b2376c61482b11f4509de00684430ade41748b541c1821e110c736800d083612cc00d81c104ee40ec45a85fb19023e4c57642778382043c2218e6d1aae106c25982770a32411c1c84277803612cc0878443001a070413b8581083622f45088e6d177614d42fdd04715fd14d67cf86dd16c2127424f81e5133909de33b827705810b565c0878317a10b066cf86308383043c6038913021e110c73693ad117a043c0068d57088639b420d84b3003606048b58d9f20ba04fc0e087290ad625f434d80931cc24c1412680991ec507060068443027e367c82e87290ad61a6c04993050582026491441819b0228440158b8115fe2dac5d381c10bf5043e0c0810f1afa03ec47088150fda3edc31a84c3071622dc10b88f503f31d745e34181821e35f407d88e1102a408c0c0410f830207e448282d5021e03e4507939311c1043e0fc88bb021e07e416a89050302238431a84e9085620da172c1590a69043e0fc88b911c207e445d81f9120e1fb406782d5120a043c1f687091e0a0b946ca946085cb22dc0fc410f83f2241c0c082d500162414290801b0c2e09d445b80cf0fda365447a8f050eae22cc5da80cf1b2a23d43f6840917761c7c3aa836905ca115c47889450b4a341c1148985137241545ce87d70fa20c5408742e58fda033c1b4915308260ac417c815910e216045dd871f0fae14d433f8ee505c91c7e57b915d173d14d66518b9c85cb1aa454682e519fe1c7c0f3888d15f10c8e22b91531cd907e60fc9173030107e6191818106a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1c647092150b02111c20d800f07ea18ac55980fd1c5215fc04e85a5295a115c0384073964e2ce45988ccd166500662468011001e237c00c4071854a146429a4019803201e42d0863507ea03f4038401980f60be420b934901020fd48f2817f0ae10046483891300e60044331800f08e236c481d8eb71eee03dc26184df01da0c7c5e68bf30f6e00641608123169d0c7e6d88eb709be03b407b903b00f6198c49a8c13058a1fa43f28d310af21bcc45e869b26f24c1200cc01108e236c40398eb709be03b407b903b0cc61edc1608019063d1ede03d921505862eb420886f3136215ec34b469997221eb4496846a88e301cc0088663001e370c2388b3916a60d547fe89510f6d11c603980110cc6003c6e18ffd08e21a6449a8d9712a3490406780f71f9635f249acc8b1d3e485a34cc01100e63ff42388129001e370c38b8b330cde2c9c86792411916033c07b8d7d0836485424f92e91b2e4a0c34c840088e30044331847111db00ac160447180e600443319241191618b407b921522a2137c470830305f203b404081cd175a02742788d9321f623b211ecf59239d01ce489800f00e6004449687ad1b862d3c49a823d14da2ca420e83551fd6490211ec663274608f457d8db11d9e20ac07b80ed08e213ca11ec6631056198c9d1823d1afa304c90a8c7b114524d65c8846b9a2e2e8a039c0110cc6003c0398db11d9e03dc2358d7d182624d46d4844d05ee1a9489687e91a6215e42fe86f30e6e518c34d46a59e4a1fa2235c01100e636c4067800f1b8611ac6cb86a508d639b4347807288d700440398ecf0986198c415940d117a4ae494891f308ca34145a340e58de625f2039c0110cc6003c6e1846b00e63edc20d882b1b2e03947f68b3881cb0044331846b00e620ac0078fb71b52206c8968663248244fc07682c50fca20fc7aa407388d60044094800f1b861c5c30b895116722d4c1aa89b91cda2dac61f841d00e60dd40c8829923de03924dcc663047a35f420d8fec92a3003c6e1846b0022198c09489511cda38d447486cb12fa31ec3738b41000a2d624becf5f0d2d254611e89359afa48543318aa708e30b3c23848b58cde476a451c56f22d61c7e8a680ec88d70044331800f0e3e228c59c8a5117d22f8c5a98ba706aa3db44158e6d05822dac7e98eab187e0e4420e8741022211aa451c82b04e60b02415c62d1bd213bc3af92168e3f0044331871f0f6f40d45f9471f8022198c139862d1e4a1a5c095c6cb17f10046489800f00222d3c3d690a314da0d544ee891a8023004432f800f0256420406783f5063e17d46cb8dc3117a2cbc1ba8685883a2d8218fcf771d6e130c81d92eb1e66077e90a915120d62382095c0111ffa077c008865f001e04ac342945a8257003c18f81df0022197c6e187170d0a365c736908321963d5481b853518f61df45938b4116b23b048bf841d19e604aa342c6310beb0fd42fa81a7088a03f40e345f59afa226403a81c6863f077c008865f001e18c41fa80230d3615d436586f900260c7c2c1ce3528b50c7e0f88f5283bf004432f800f038a3ff40ef41c58c5a006e31883f51ded00464898011125a40fc00d412391ee2e445d18dab200e346c34291188037003c5368b4f1236362457d40118036071400890810c9e18b40918fb710363da427781a700f60bdc3f48d310af1048e0678053001e0fac6e181230836069c07e91ff117a1edc18f8a4f1c960dec1aa93632971048e6c0800f0c5a014c1f58dc31afa23843f69117003a12ec12488bd0f6e0c7c527812317a22e045f4807d80fa2c72091cf9f14be1b2c5b0864d2436048a008c1c50036003c6e18a110b063edc20d85f516722bfc5c08be916a62e9c94d9041021a0d541c88399208606b400885248beb106c40d800f0bea365c7368f5518f620fc80d8b588beb370c508871e8b07003c6e18a11038a006c38b85830bea2ce45e88aff17d22d4c5d3945b25363b046fd8391021a118490a85c5126a160405145f5883636046e18a110e3e39b4865908318f617d45938b4100ca018c401812a8e3f106c90a8c2b0b0217d48f98391242216041f887c10c16444c3708ad3107e0c6c76e949d132618fc95787e28beb14d41528c850a31160e6c0800f1b8628440e287c1003623446be88e1030e1fb438f85f50b0639b238fcd811b862ce45e88aff17022fa45a98ba7253601f47608dfb072211844a88a9b0b0f177c4424583830e1c5c30b85830bea47cc318873303520564908860b22261b84569868d1dba161c4d186c88beb531c29a8c7b054a23ac4748b2716821b9c76e8ec1241a04142654583819e0fd444c88a3094e160c22b84128b07370ca63853518f60a9447588e9164e2d043738edd21662edc90641c58036003c6e185830bea420432780cf0c5a13bc0e2841b242a365c73683750d1e2ce20e2c01b0b0617d4007908107ea0714736800f1b2e006c2fa9081019e370c34786a596723b445b5468f917a4ae20e2c64f0c5a13bc7b48d1d136222f47a981c48beb003c1398b39174e516c06a929a8b07006c0078dc31b02077c840864f019e18b42c184c3179a238420d837506aa52e45a58a1f1c61160e2468f6e83bf09cc59c8bd117c62d4c5d3873906aa3f4a00dc00f03be006c2c18fb7103607c4a2d8e351eaa1b2c41f869b0fca068417b844c8b07) (ReplayFast.packedGroup 6 0x534407982cd081a146c8e385cf1e6d070e73180ed038507262b687e2838719dc7b083f5156640bc31681d71e4a1674a6880f3059a276a0d3c56f00460606893817910b104b6008812d0f5a333c5eb814399663e52096c011001e37340a18b3914a22f8c5e88bc517022e9c39c87831abe04b414f8ecd0e22182c7e98c65017e41343e580c7086229bc0c0412d82862f8c0078b39002237345e88b810f06357c5d38bc514a2185c0968429083648542c08181019e18c431a86771e4a04a434b84270d9631945378f7b115d06061ba816b86aa47da0a1c00f0022050c146829311ca069c31886350cee130c0948181071e070c470841b117e2f1c6ca8b2f1ff22ddc0b58a830eb20dbc0e2cfd31739070e26187ed117e2f1c6ca8b7715061d520c0c011001e3734149828d11ca22d410387e10e72070c3c187591c621fb4470841b03020dbc7e98ee083873e3c5b941a78022003c6e6814305260a3447280cf034e04a407b8429083606041c788bf1ff205aa0d3c0cf0022003c6e681430526115c14688e5063620fc04d83f111a219dc1fa862d0986069c20984190836485422388df0b02138c2ce80fd295a02cc18e88a5117e1dec5e38d95165e3fe43ac8755044e20441ba87c5115625220d3cdcd14220a4c14688e5063622d47828d0d040e294c4b58f8f1d9a212c95380a30d522ffa0a1c00f0022026c0968c8f085248540a186310c6a19dc2618f251dee34f42ce86970386102c206817902f6191c3658ebf1c2e069c45f81c9038a085c566847e83930dfc3dd88a4838b096c10a41a781962ab47cf814d8f3e06120a1c011025a10a420d800f019e050c094814d1e4a3bdc34b81790d963afc00985a5034e0e3c45f816b9b9a27ac597837511560d6c5ce8ad302d5069e6e68180829b050c6e6814d117e2eec95f8a3d178e2e7447389eb1ff236cc5bb8b2f0d8649ec5e9835b1215053609480cf1b9a05340c0418584ba1de20c0c20711d6239c4f5884b0cde0dd4455835506b62d04234816b94ea19020a6c18f068a09aa0a1c67707ea3bdc316412d82e63bdc31a862d01ee19da04dc91f0023241c489801080eb2c9c8448b2080734fec3708b9c80331b845ac8f19083a117c74786872279004600888c1001e004400c80390cbe18b426f8631019e05ac03a80f701da029c04d88bf1afa304c162813f210a085204dc0190cbe18c4008800f0072033c476816a80eb18c4067800f00220534318800f07ea004434d88bf27f900e632f862d09be13a43188ffd242a238403a893501ee03b445f81df22a200e45d6830305fe17b437a86970e6e12fc0a281430aa2478c3dc40758c5a13a42fa83f503bd006600c8ff50021006600c801100ea198c89692411bd218b407680f70ebe1d8c1349247042a0bdc470407580ea003c04d8181167229446f28be9174e2e0457f91c316d61e243058dfb083a33ac1c888ad20820dd4101812d0a4a1b0c19c845b18dd06060088103838a22fc9fd88e50101026e04d8011117e296204dc0110032026c03a88bf001e46147db881b27f61b2c34d81a100f60bdc9b0409b80ea004445f932a80eb006403a8663105501d60088019117e003c03a809b10363edc2229215088e13bc92381030c69026e60b8bda80eb07c47db88e1051e01c60b98c6a80330064331800f248218b407b84c31e4a01c482e8075182635f422682f70d4901d601592ea80e30064331862d1e4a130c920801100e222fc03a8e9f27461c7a03acbdb26b2444c94f40718032198c31680111e4a25f401186cb0dea00e490a88df09c622fc45187b117b500e647083e72691006603880191b02003c01c8075083636a404d863523ca129c0c0883f038a2ce45288de517d22e045e88aff23862dac1b989f323fa087c67987cb0f6a02c42c380c68303237c600409b801e01c403a8da9034e2acc279809a80eb006403880391b0235f44708077030e01d43f684090302033c31a863123ca1ccc00e81a9030a02640d582d129a220fc0e28be917020e4444288870bbe28fa0e2d1132739060600c80710072003c008814d02d72ce46f284da829b053445f86e127f505364928b2706a63b445ac409b80e2003c0a68b391bca470c04d8b6a829b003c038814d003200e463d816b26dd0536492814c82d722fc008414d964e0d4c5ac809b883a49ea01cc00f007201f42268c1305ee1a9431a9261029901f60d381a10c6a3c94011403980fa3c94899803880fb4174921869680e3003c00c8011117e01f403883f519c2040c3168f250136474400985c10fc5026e04d941c82071ccc398872902d501c60078011003201c445f807d11c22f6c22386351a7a3c948a68181238e040c5068b9c83033c942a1416b91c2111c90a83f50c5640bc6708e290ad2004c091c47d03ad01f600c8011117e003c0388823182630ac410807d07ea05ac31a91e51e4a12ec5ed812303921f7416687310e522dc2091d4d103c6104203ec7ed1b0222fc5978ce11132104c1a7824908ae14d415283a1079a3b0c0408b8100fa2f42040cc7b173901c60f884b31af900660078019038a01cc81a80808033003c00c8071030200ac6f24071801e1ca42e9828e8033003c00c88e10e6207c403980810052130c31a83c700e102065f98bdf0dc2444c5068df10c1627ac78d94c1195e13ec826810b22c1)) (q (ReplayFast.packedGroup 6 0x3c00d8f6b1b9a0064096800b81da006400d819500223ddc0ea84ed1ee218d433380cf1176002c21e8b9c832b06545bb800f1b9a006c0ca80ed120a38dc5da81e3011e2ed436687111ada28f40eb8bd4832b22dc00d412d9036070a076c011025a006a04dcd5d1401006e00c809b104a11b41a8801b01da2f6c008850c81db006c5ed800f0022006c1a8801901362094470819501da4ff46d4841b0d361a5c0d080a12342193446086551bba39b4140904715cd03b607693fa832b003c1a88019013620944708da9038200446e68bc50fce2d740ca83b109ce4d447218de10d960d4e0d0869a82cf0d640b3434399fa0d0a1a8c1c10032026c412800f1b9a070e470841b242a13bc77d41c1801e2cbc00dc0110032026c7d882170382098c00d8ceb16d62d7436881c284c700644128ab1242d070600c809b104a2ac4007801116722cac90b8b2108be319c00dc793104a42c47d88ab103aa23846f0830107f6068489f931b10a61a6c3238f450ef1006600c801b17ad00ee22d90248033006c5e380191176006445c803b001e365c00d80111b9a00647b58bb504c600f45dd8bd503820d3e3058b9c83832d8420e8375176a07045098b9c84c7003c00c8f6b0076365c0088dcd176a185c4828262868b20cc3a141c1915a1cec82689f319561f045da8617135a20cc4ac8999038210742a0837513c2355481041c1915a1cec655904d101e25cc4d689f3007a1f045da8b59167607043668d6d03c63db42908a91096e058c577431fa2222ef2168c77d0c22184c56193d31a0a1fbc10f8a97128e1ed433089b30da60ef41ed42c182223bca131cc5b04c6182c456827722221cec366871116c62d2c69381111f3a1074538426397322d645d08b9f16824f4c78a826283e31ce488c403b803222e400c803b1e5d05ae10f87588077006400d81f100760b0445d8bb50c162d240b59310858300645da860b001e3dac6ca88ad04d30d544f7426386aa2e6c3be8a2d1e322e7c6ba88ad15863b4c85f8613043e32820f8c0191a7e003c0088dcd003224146c0803b025a07c451c8b751736098c5e541f1801e004400c89051b9a00ec0968f6b003628f445d81f084c72ed40f1871103ae35b20f8cb9d176a182c5a48bd506aa44445398b7683c707943548cbe83af2ed47668ca514e613f438281af14f104b645b8bba807700645da803b0d9a3cba01dc0111776006e45b80198032006c0eb8bd1001e470c6f28b3916d610741ba80cf06a2003c8e18de516722dac20e801106ea033c3d689f319d6247c43b92e304ea2f145d3803b1e2a1074528861711a218c43338aff03ce3d04679812d198e116c36a9026839f2ca400881ce83af004400d81d7113e078c0eb801b03e1092645e8b6083e31b2c39741e38032075c75b84df0ca218c400d82c1207622f434d9305019221c40b682c526ba47aa0ebc0110036006429081d705260a3429f831b11ca390c5ac8d6d0c1632bc15783c483af003c008801b01da075a07ec577226903b6365818f27c63eb434d401b80365034007801100362f1459c8019174e03b407e8be323ea0a7c5d3860b281e05ae333893481fb182c5e8873902d622b2076c7ad00222f14528800f1672185c46881e304922bfc0f380fd08ae51fc1318e1e8037006c13486d101da07c2134c0111f5207c600d801100321484149828d04d207c41f882d105ff22fc5ce42d1863623943058df1015e31fc33089c122820abe00384b1129107c60088293051a0c6c47283f100321484770860b015e31fc04589fd03e21f0448f8877109d07c6103860b078a001c0f84269851a2394a4888bf177507c62ae894880370064008800f03e20924134865100363ada134c0110032078c68a80fc84c710bc09642498cce322c318921501ee10a207ec1f1001e092490a844709d2322c31a83f501fa3f02124c429040705cc20941f1923e205447081a72429078e00786cb0d3605cc214921509d242aa03ace431651006603a940d0031077e5dc878316e505261da89f480eb00644608075003222f47cf4075802201d43688fa9003101d600c8075281904b63918f270d8d01d600c800f00ea1b2c076c8bd1bad01f645f949080eb25f434d86970caa166200cc00f0022026c076807d00322ce46f291c316d62f445e2841d0076363200cc0ed0022077c04d8019102a01f40768011001e373403a82931cda4dc429f812d0076216c1b9412d86ae00e645f8b60803303b403e800f007201d400c81c280fb03b4008800f00fa04b459c87ad14a237948e18b6b17c62f445e28b81174e107439c87831e2649ec45683751d56130c792860f19d61d5434b821f0ff21b2c53789aa80fb03b404d8011001e2054470841b00fa11346cc82f706021a9431a862d019e19dc0a4814b18522244157828123462ca45908dcd06f504b60768011025a077e59481cf999e390a096c01101da0b0433b809b001e04b431a84c31e4a3bdc34b81cf0d961c3c70b93fb1c6a23ac2e4826326e20a0478691a30d061d62096c00f00223734160862b01ee323c09681d7a7f6070e45f8e34825b063c9f18357032903b604d8011001e04b440a88e1242a111c0d3869f03862f145d3829f0c162f6c42988bf01e6344c0e4940f1e4a03b431a41c3834e0a4c1468457107e398c0e481c30c6218d433b8f250b3a) (ReplayFast.packedGroup 6 0x4964548fcd120101ce0398125281901ce0928b810f5a0044039800b172a1e247598bdb174e070c2838fb9117e1eb45b58a511cda2d4c1dd835d1dca224c8638eab1515070e5d3800b1d662e5438b8caf108a22fc0e142638dc606bc69541c3974e1eb45b58a511cda516c5a9812907760d7477290c71b42224c6718eab057e0b02096c6af21b10496008807310823d542fd8d1680e72fa4450868f00e5036e45e935880330064873407380164ad45d088a117d223ac37586e911d24ae442686c3117e00665b28a450a6e2d341ae91f11dca3aac79e4011802200645d18b911182437a00fc6f30d2d006600887170016007c0398a4117c62de45c6878900322f2406d860320062954941812516620f1c02e921f07c6198451f8a8912f610bc25281e920e6335c2628166824b002c06d8a551ad622f43f68c6b26b23ffc0c388870dca28fa00cc00b00e62e3400f8b790f122f8c520871711a20064598805d1d8203148018a55243e3b2a00cc00b00e62e3400f8b790f1200643018ce9019e35ac88587ed042e3c7a039c01100e6503206dc6f3024a1a6c2058173243901ce0088073003e04b406d80110016098c0e18281917a2dda0e1c00b1a36345c3658457024a22f462b8d1b0dca21047dc81c3165d04960e788e10d2e1a6c90a8447081a4c8c0bc85670ad622f4009832f024a1ef49424263908204aa0e0c01717122c9439c806d982a089c10f806c81b7007c008800b003204b406d940d08861c5c42081c119722cf48a38b0703e70d0490f88e70dce163c83092831c2907060e088412006315c68d8d6b0dce1b943f68c6b110e061c51f412d801604b400f8011108207040f98cb911822cf20f9ccd51182003a0e0c841001604ae65c942e81ab1ce42218c15042e0e145548f7e8033110c008800b0de635ac34b869b0b3601c441b8cc3060603fc1c286590031007e00f801080e722f4047401f917a2f52008c01117222e8c86f8ff50023007c0058011167229446f28be31d662e545f48bdb17022e9c02e807301aa400c98a80ed86aa49447728ed319fa2a2a039cbe317d22e043c48073174e2e0427e85d90a56130c0f94073974e2e045ed8be9172a3acc5f18a510e2e4c543c4805d06aa224c7728eab00e63ee42838a8a80e721147f08a7d0a4a044469540118022023c45f80730f122de48c98b3c80e70044095808e8023002c00f801100e607045978b9d171632c45ea92b908ae073c47092150b022f4c63e81c316ed01ce03980ed18ae09cc131839103ae2dbc5cf90030385098e1398ba103af351488941c18016007c38b812b0382075c5988b79173e36cc9418c7d07c625ec45f8db300ba29049488b4b040e48346c4863d0532403c1d741d783ae22fc34e41d78022002c0958d1b1a2e115c0e788e1242a160420d81bf1082007c0e08cb10c0231f40eb8b23078e141c94186c3014a419c0708f2283af002c0958cb10022345c22b81cf11c248542c0801f038222fc63e8d170cde070e68d8d17037e21040e141cf98d6237c10141c1a96e32e414e412b8016007c5ee8ba1171e4ad48b788bf021f36cc5228b33169a34441aa83b51dca04447558ca0803f00440058443003e2cd43d68afb17220254087877b0f1a44ec5eb8b191cd6451c3d390d318d6067c832410f97ae444c12784431ad601c441891e724ea348c58c401f8022002c06d801f17d22f6c6b58b8100162e547598ba7021e400c5f18a5108861c5c3f68c6b152e061c45f8bfb16a62ae49288ee507c61b0c3308a3f12f60294630888d025622a439f85250222190c1cc85270a460954303828903d233fa095ca97115a04ac5288b531572494401b8660825713142ae84fb0971043e0058b81172a2f8c2218d6b00e21fb44188c6b23ce2a5c0fd927517e2197406780f5157218940878afe81b7110c3bd8f8d011e44ec735823f0f4e3ad4832401f8022007c9ac84432572115c209886b00e301c46b5401f8022036c00f410f898a042c8af40db917e09ca00fc00b088635ac4188c6b02e6479c2e1927517e20e1407a88bf07d900461f8871700162344095810f0886036c6ca8b8b178e007c10b8385221635ac0a0801107b2006a00fcd810eae339c00f410f82560cac1e3812d039e07040768c570c06043c4548f191ea21b848b78f4d13e63c3c052410f821e22b400f8ce706de33a20e0cd8106560f1c0e088a90e7240dc5bc8bdd171a017406241cf82563604195812d14722f245ba8b9b17962e2478d8fb91b6645bc0e1d28300ba141c64a41c1821e007c60e8ce709a6009c1768bdf192618042ca81958c3a296a087cd810eae089c10f819500da2de466e8b8c80db346c68b884100da06fc0874195852e2e3a096c08925d504ae47b8ba3166a2e4466a8ada81db2e345c78ccd1705036e45f80108037036c07f90648023110c47087ed001636041b4800f0022229c4548f190e722f8c5bc929117ba2e345a58ce91bce0e5c85f90c721ce30bc0888e708023002c6c0800f088623843f687550eae022410b8273070a442c008812b0033050422188e1001600640a287370b3e17f42de86968033453c06d832e8023052c33a400f97922f445e59193168d002e0058d3f00162f5c45e800b0f5a073c0058011123e098c5eb400b801e006c7b5801901da065427681d500163eac10b937a81db))) (q (q (ReplayFast.packedGroup 6 0x3372108cd8108ca119c22f846908ae002c10883af06a22d7c5ac8a2108522d521a8c00b06a210f45b7911301ae2dda22ec443210e39946be443d86a210f45cd9113178e035e4348867064a035a21ec4d3089a239c36580e9147a2e74214c4d30c0210a21a8c43d16de0d4459e445b99c2004a21ec43d1c0a116c5cd8351a2260d4222dc4d3089a31a4101444d8c06315c17688e720ce1b942e28a3f0162221a21ecb471682287477384d3085331f4833840d8b8a0ef605886d8875f002c3df43258df2004a108c83f108e239476e85c512de264c3df8325075e2d7c5ac8a2116aa4a7410843af88ae1f041a883af16ea2dbc083c2ed1526041c69543af8c06398c80183af0fc615543498a9d1f3233a21d7c7c1182630ac209815902de492c3494325968e2d0459e8a1d1dce08462698ce920ce3dec05883bc80030764008800b000223a440d883f0fc64c8c7d58767042e3edc1088295117a2d843de823f25a10a5620d8d6b118222f45a487a3165d084640d883f0fca1f8c9918fab05ea3edc20d82111d8e23ac365829518f62e746ae8b0a852b206c890837f02e21a6a000c00111d10a4636c8a3f100a0c9444540e981ae455410140d790d2219c00981790d4215bc3ed9216812f22fc5a3400183b2002c008829101ae0004024c8bd178d00066c080e911820ebc52a801f0ade38d40de804900022d547588b3c809310541db82951b8500060188639108e00042518097137e26f40244097910221f46c588f319b9000631c8001143a3dd40608a20809324ec04b84d3110221f41a0853119ba366c02480d3120103a646080e888171c5c60143f58c060bb45608a85093e1abc0c8862287bb02c414042ed8c063bb2140c5e5147e2232074c0e90776049645e8b4881d3211c42485c51dba18e46c087170502134c601860318ae400c83380a50162341c78f40d7801600440ec82911b0203a454e801103b23604005829101d2035c6d982fe81af03a40058849108e20fc3e0871711a23b7433089a3127e2704176812507a20f4c02481c309a614c4296887b0bbe102466e8d9b19361cec48080d70d8a31ec28241c3917e2dda092c1c313221714658860118f6431c05883dd16aa44dc542806509aa0af431281250ea90f764d18981185a031466e8f1f0d8a1cf468385df07b7361411442ed86a231ec17f41c387b62dba074c00b108e1f0438b80e9079a3b740e18a3916be2dd45cd8b4706ba390c1dd82ed23e10f361e683bb03690f366d98b40836b0f9c0da41c39092211c76e866118c2070c5aa8b6f167a0d744b683bb1b420c3486382bf1c01070e1e683bb16822cec50e81c2879b17141ed8cb1079a070c59d40e9907e0f745cd8b4718f64554101837f0d96111c6ef80e915e50f7641f83dd14aa06ac8aa820306fe1bd42238173232e004a1f3c6eb24990f764248847107e1c5c76e83dd16de31ec8aa92fb04050f761ee83ad0776370c7738443070e033c67443dd89a6268c2e288d107b632c430090c71a4231ec1e68ce9018a02c43628b1f019e3c7c2c0922487b7134c2e28a2d1806180c8019067147e029460280b1093a1dfc87143cd996218048638ce901620cb41dec90119b90a4614887be876322fc5c5437f982643b21a8d15504061be437a8013059a11ec41a429197162e2445e8290852f1bcc101429187762e2c514883f170631ec1488b5706ba3ac431d8db3115a04444808edc8523455410186cb0df21bd46ef801315d60b3484591eb185603a60f780e884071a5c2b78577242a01ec197817311310766008800b04062d9445081d9103651c46b1883f0fc64c8c7d5821719d62ccc11f94410f7a15bc45e82a483b3080c4508b65001600443e088d11ac620fc14881d907a20f4c1e38b1715f22ccc46089f9054a20842b787e283b3234400580110f82080c5b288a1052223045bd8b8f190a358c5e584d311d61f044688ba1256a431c69086eb19d20a5c06788a900e60c4418a84a3093a101c0ec841b02b206a46be4291971e32146b188eb0a6e2d34758837f037a01ca101c00b00220d4422b846923e6119c1e68e050522080c1e291132029080e5bd8b8f0e2e2f2c26988c1171e23445d092b51a4a3484889906707c6277c3628581242a080c03d429188ae2e3c41f8e630762206c9a08fb71ad61f8c20d921516664c8c6188e0d14c615a47d580df0522004c1ee8af887632dec3e083b117950d4600883bd06a10f361e883d3078e2c5c57c8b330886233a1dec8bf17a90d460058537169a0d44474883f07790f1640d889511c20ca42b79214877b206c3f193231f6e35ac7d5841b24622cca1a8cb8f0f8223441a888e917962dec3e088d106fe0ebc1d8d46b00e50ebe52a83978de6007c34d856f02e648546be437f97962dec1888df7219a22a4455829718590d465bd8b8f1796134c5d092b51a4a431c690829711520cac4744297979636045bd8a4519ce0a5c9648d0714d10cae4498df700e50b06454835506be4b2422e4073996e213a008c717001600440398be316f22f745b18b8d26d223a46a28ba3190a4a0c474878911d629046f38b4b1d620d7423b86c305da0b0400284cf15821462176d0c70c7a403c54242c1990a4a0c60186c30c06400c8338a848387134c64292830f1218046d990670c4a022c36185c50162266478f8cdd2056) (ReplayFast.packedGroup 6 0x17148628f0f01c226044e7837b06b21794830822a838331d430087ef100a200c30e916f250636cc54440ad98ea18045ee8bcb0ff61fe48268add0c3a01b60518a5b0dc225aa007c3f10a42003c5eb8bdb173a2f540e08bc6801f0fc4056800f14a22f8c5ca8be917a23acc5d38b391bca1ce43be92eb182a2ae4113821f152e4444266835b02ce2a3c3308665218d003e0078b9f17422e6c78c8b270efa01b2007c2830a42070445f800e83831df414b81c10c02221c44290fd0672432412441c183822e3214bccb1296e3d641e382958efa3b043008849108e082c6d98edd0cc2171414d80e101b2132a141cbdd171e2f2c5998739292e035645f8b4c8023004406a8bd6828b110c0a240d581aa35aa0a5d1131741035600880d517b50516885838507c2006a06ac0110002002c9ac87ed0a422f540a28b9f173632e406a8b40828b4d6424687ed11ea1c5c0a2845708d2119c8a982b105f201ec2c0814b0c022214124cab91c29052e5c68c45171105169ac88f50e2e2e2c442888721fa433c86483391c2900466b58011015b1eb45c88faf08d50046005848d0fda110c000801117c62e545f48bd1174e1df4561821722160e14718801b028a052c0a384c307c22c746c285d10e6e152c3658fda8023002c3f6844300020924008845708ca454c6b783851efe47cc9488b47015a2c0a008c7ed0002148438b800b0022092445f8709134e32c41db80c50c022ae468b800f218e2d2c58a8db907ce361442490c90b8a098e4e783dc84931234221800b117e092400d910b0856170c118807b28b21a74416817b0b421302124c7a507c24bb402783852366170c18180eb10e2142c26e854c818b52dc99c4011801629145ee8b8f17962e8495a873900221c2458b88eb0eae0f4437582231a3223a48638f468023002c5c78739148a0da413a88bf0a6e2d3418683e706be0d8463f88e9109a2654361897f0a4a13343ad8d07045100060008bd7117a0044062800100163ebc57d881b17221eb410894710f322c641a08b2911c2106c53b8f94842331ec1e240c580022f5c45e80c482cb32149418a55131e35c2062c0012002031208ac8ad28ce3142062c00117ae000457d87ad18f6031206bc3ad1a0d0316000800b00221eb45c88adb1b0235ec47b8afb018a2ca408a8a6d1d8a035c401880500162b6c57d8a6d0c02292438b88d10c4a038452d862081af1d543d68afb018a22fc63e80d7169d045657d80c5165204542258449258e0dfa08ac00b17222b6c6c08d7b11ee2bec06288e10fda045445f8b29202631f45a783b70eaa1cf439d81131d61045645f827518fa2d3c3aa80d78e761cf45948db3250619840898c611c020e72062cc7b00b90006062800128190316062800117d200445ed80d704222e9c0058b951702035c3328eb310361e245288717078a400c0b293f920ce3edc6b5841b1672379467880d9072228fc25281e912ea25dc4bc89550b8a118418d81151d92410c0b3837282cb2e9c0058b951702199440d87890f82130c7d58d5d042e463c58e839106820a0c14483170a522a6c44540d780160594a38879901ad05965d3800b1d66206c5ca8b8114a20f14801816520ce3edc6b5841b1bca127c24e839104c628fa0b2c81b0986357406bcb1d02ca3b1a062c00117b6035c0628211917e39b2062c001018a2f6a0ecc01f039315bca2041c387763682062c00101ae004438b88bd16d6002c0448bd1172a2fa45c08a5111a23acc5d393f903864c543c4906707760d744b6832d112603141768391147e44dc36c8c6f100a1bda062c78920ce0314456857d135a25620e1cb8117a22e545d38b6b0f8251ac98a80e987760d746fb88931535035e0008be900222f6c45e80d701d2002c0448bd1172a2e043c48a511d662e9c833866500ba4c5423083910819035e45e80e907e2002c0448bd1172a2e0452888d11d662e9c9fc906717b6017498a82ed0f120eec1c89251147e1b6424e8805129a19c41b88ce680bb035c02e40e980162f445ca8b810f8251ac074940d06362e545d38665153503a65ed8b810016022445f800b16a650345e88b951d662e9c616906717b60eeca35883f07e21e2452887c111a201741769251147e2a6c24e8df706320d541608a47129901768aa80e906fe1be437a844702e64cfa01cc60101850006000803900ba2304736405d807200440e1881b0002076400583c503922304232846708d21c5c0058b3f167a287447386e507c61b0c2e2897b1ad61e248018dc30cde01740518a3f1d9210bc10841c9903620fc3f193231f563edc10b8294807300440e1800108be07640e480391cd9090e13a87bc8393002c40d846708be11a438b83c50392444c4738b6f145a2e0c372878920060f8c361897b1f6e35ac20d8b27078e017451f8ec9042350fc25241c9878a206c22b87c1107e211c76e8e630fc61c548aa8993264631e47d587671f6e090c90a87990b0207245ce80b30c7d070e000845f03b2004410881c30492119410882971b022304232846708d22d1c59e84d3089a1bcc07493b8852f002ca1741c380220764000821108be0924005801103b2000423484650422211c76e942f11ca0d4414b81c316790d4654e8b46852f264c4b7846708d2171422f84570f82134c70282970c06315c1768ce920ce3e6405886931dea)) (q (ReplayFast.packedGroup 6 0x2dac3d6877d14a239b45a990c706ba224c14888030db101760058ba7172a3acc3e08caf23ea2dac3d680e916a5012600887ad001e01246f2918f07a6110c4678afe809300448fb800b001e00445f48bd100922e9c7598bdb07e21eb40058be90efa2e5452880010a421c5c02e925105da041c14886df157216d47ec87ed100a02c408885af09fe35ac3388c890f6a2ce40b1821f21662a54345410780ba002c5ca81870d5e304c3788d6b01c22ce2024cba7172a3acc65791f70f5a29445ed83f10f82234402e925105da2a6c19c8461063237dc24e90cd223e22a44a682eb1549004600880491652041c6b14113867252ac8668298820f012457d8011001e2f5c41f8b2908be000463d810719f229b414b88bf082a37e41db410797222124423800b15b6180447b8ff5169e16e45949137115a47c439d81128093004402483171c4d01260088001001601245c48b9b178e18045e58849108e2d7c9b885210e2e36cc7218edd0b8a151c4ba89c3020e21fc45f8b4707760d741868fd70c86431c4ee82990945041e045898d178e28e408388bf168e0eec8638a84820f2f1c30088391596361445f8b4706ba070c45680ad84120952024c011001e000402488f5173a002c5c586011962148438b8db327f61b843748bd510923b744c080ad078e38ac1e883d30776080c5898af51692061c83389f91826130c1ce40ad9dba260437488490b8a239486380b1052a080a024c011001601245d08b8304a62d6422f8849108e28b40568edd07ea102a056c8bf0799012600787c11b6601243be8249117e2d944508b4d13d227d2024cdb3001e1f040008521001601243708c7b1c8627ac4508b57108e3b744c981068093002c6588db3001e012442388491dba17140e083c7015a18041418294815b02b45ab41c19b66002c000800f00923b744c08849108e32c441f85210e2e070414083d307762a4c1018187052e372a101c5c5139e02c4101429798260dfc03c94408503003c02481c11b6600042908717117e212442385c5139e3b744c0800b196239b471a90c722fe080e14084d515961d743aa873d052d07066d98edd00162d5c0e083bb0539070665880ad853a0d7431d8ce30b9a22b2024cdb30f822d9445089f50632070c06a401180222bec0078bd700ba2f5c7d78c7a8023003c05680111736444c02e8bc6802301240e080ad0022003c000852104062c9c1e38a2d11ce23a49418469173a3b043be805d0c06487c36185470cc2270c28183af115224047878cf501b202943a586ab0c4d0ebe30188ad02ce133425c87590cf63062101c0010a421c5c0058cb122260174101439d8be60d462b785a2840743f4300877d22de4a0c2e28661139e0ef403190670bca13344428747115a059c5974049815a003c005804911d2115c232845d13950706056800f00162e0c889805d171502b600883f1001e00042908847109202b40e0820317362f1c300805d0dc23f6452a8c7b055f151c1578652840721244238203173a28f45978e2b0c0236cc14a85c50507187405842038efa212442383f10f82148402e860314aa3b740458993131a041c5168b27078e41341018b0b044a33d448093070a49080e13a88bf04aa35c45a0410794aa31ec3708465020d07060058b8317160174370812b99660a72056c00f001601240568b9b0dc223ac22b846508ba2d1a056c011015a003c02480010a421c5c6b587ed1826061c424884714aa171406dc77d0c06102413184d50d561d747f38626815b003c024800b17061b8463d8cb308ae117459f4011801e002c5d092b50022444c02e8bd48093110c6b58d7d104605cc1018f531c161bd40094011974232bc6d98bd50f82017403984670549003e0058001001e00440248095812a1eb2024d40d0092443c09580db06a2070429087ef117a02b20e0cb6501b6358a095d4b70255004600780010e2e002c00881c117c62f4475985ba838302540e088f507b60a0c5d041c1873a07045c68b9f16622d8c9b483c7083a23ac370837191ba358a0e0c3710a4207021b8cbdd256a2ccc5b287391d1d004600780010a421c5c005836900221eb45288be3172a2fa45e88eb316d61fbc3be8739158644441b18bf31a321334493897f139e0a5c2f2884307f90a5e4468d85067e08a2008c00f000200449ac90c126b251141b89359052e0d466b18b62852f23d49ac94450a421c5c0e0c7ef052d00460078011012b02548604011801e0d4400881c100163074658916f250636cc2e283af06e30dc45e443af8fde02c49b483af218d0d46007800b00220d441edc77d073b3c6c744435186d20d445208b8d17922e7c5b193690c0223ac8b791370dd6404c361839d075f22fc6f3439d9302431c542806509aa43241ed875c86e34dc468b435190820c5e45f8f54852f21044738d05110a16ac2c585e5139e401c01589c526fd00460078bdd17961ce40084249917e14da008cb651742002c5c7830d06ba0352007c00f00225032056c71726b223a49418469110a341464884d51c29004600788bd00222f4c68b88c127710046007801126b232e44608b4c802322f4007c0010e2e002c008800f038202b45f18be90fde2f420e0cd75174102b600888d100161c5c000800f049e33dc1e38c1d0a4202b40e0824f17923c6c3fa87f321fa45bc9418ac50d86) (ReplayFast.packedGroup 6 0x28b2082d11d01461ad47de409f8dae1fec04f80a28003244c0004103915a519c3ad40ed86ae10745508cea81d3037c8fe88c706f503164608b9c815b357c05140958c061abc9de40818c0629541769137190a23a439c884d132a22b433086c306ca1f2c56084cd093a419c71882e9014501de2698e9880e32d5c8448b8280cb2954024c47513e900fe6878b6a80232e3439c8b88801f05e437c869a800b15745434001800201c45eb400180022304008400180ca004445e80051cba00140328d970002003c0088049117a206c32b800b0f5e367447094770ece106c6d4813f09c237840d2803f17162cbc66b8af4807f013c01f40058002003c0088065009222f440d8e6d0c72002c0db81d90f5e0edc5ed8bd51eaa487c9fd922d10922e2c3738b4916c228f45898421083e3b648b480051d621aac08284c880cb0044007800100ee206c0568d6b00ca4de404088c11709020604083c51f6e485422384eb14c61c346e74077802223040244071917a0042024c011117a50b2008c011117e2f5c000800f002201c40248095117e34ec45f881b075a0314570894100ee17cc27594f70b4628ac2b6811d075612147e14095812a22fc0748de5078e4d649ad40e9818a463c1e89194818b1ebc2ee40718092003c0008071103602046b58dd91cde0f0a038c0111fea0124008800f117e38ac1d6844301da0e1c1c28ae101ea170c11c90910cfa05fc038404980223fd402491f50021020640d87af1b7a4022024c011018a040c062800f0092206c008800111c2020420d800d005622fc9fd8e2711ca2cbc46e8b6081b70dc447540c5801e012440d80010a421c5c1e28d6b00ca20fc0a5911311d2115c0748e050f5e1c4c03b90088093004402488bf264d012600880010056036c062852107e2012417f40ed8886451a074c64b03e62c2a06dc0111742075c062c00f0022000445f886f2572115c0e78d6b11c2111490a85f309d609942b385a28057002c1d84011801e00040088dc3082a280c1db401180221eb45c88afb125a2d3c0158d17174631ec007881b0f5a00044708081001a2f943d78de10342331434d40818be613ac1a8402b925a1eb400782110d3100460078001002200ac0408b53018a1e5c5ed40c596d606dca3b820f167102060158e6d001e004440d80011eaa38d441f86cb0fc61f9406280810f2e51dc70684bd189e02742bc40c590361f943f188e10ade0bdc1a9807a80570044056802b17b5019640d87e500ca3e02015c011001e0f1405683f100021484005802b15a201245ce40ad801e206c00089fb00cb13ac80440498c061b847ec916f1b6623ac94182ae80570f1400ccb8322fa2cfa008c00f0002148438b800b002239b400c8a5117c62e545f48eb3174e2d4c5b5835d115a3aac77290c719c636844b688930222043c3e585250f6a25e44c490a90226462412a401980563d540058e6d018a00649ac8841108e2124056879714822e7c5a58b630e0218041f3835d0e263b74456818712de26445428ce31b4206340328209057900665ee8ba1256a2d345b2835d08ea0062008c01117b6002c0088b95174e2d4c7598be917c629441f880010a4201249288ee501b62ce41aa94971e1e3b4c08780ed01d2156c36f85b50d2604447c140e988c203a40d640ed86aa3c3c7729251241a03b467e81110fe6155c1ea86ab21921f5436f84c906162222087c845195e3f84074c6610a4a27040888fd70c85036e0058ba71d662fa4007874500021c5c1b484431ad61fb463580db23122c7491d8a030986434c06793f881b7061c221883f108a32bc7f085c512ea036c22b832318f2067c5f890d325da05bc0be850b22d9036e0058b9501b604a473581e91b062c7206dcb5314a22bfc8698c2f021a033c1b08ac90c85012600780010f2e2d4c0058b9501d2012463588df1672124c0b981ef0352033c64f8eb90c490046008942a8093110c0388d6b08263d4c0249064802309cc000800f01d21e5c06d80110e2e002c0568cb91696345c22b81ce81d3238471989fa815b52dc420884710923d645cf8b4b2522525c1aa83e70cc231847878d891ae20afc05640db88861c040388d6b18f2479c7a98049905e321c4d8801d0af61a82008c00f00021e5c0058bdd171e2e8495a91f3169a45bc47482a51966043c41f80711ad61b2c22187010d42479c20b882f097e06140be916c801f003c81f8010801f0044460800f07760494008400f8022503400780010022002c07488c11cda38d47aa86cb00922d7c5a38bc70792338a024cc85250618e438b88bd16c228f45c58b4906ba11dc60183f51db9003e007804917b5003e0078011072e000488780e90a421c5c02488c10c722f1c0058f9f285228f490f928314aa19844e086c3171623942818b4901b62cbc1aa820b075e3c3c61f8d7102ca240408282be81b7239451e9283243e29542e2844303822c4c1a090cd0162036a0e0d21f25062954330893f04ea01341b486030d86260410186af1eae188c3858af481d301245ea408789462aac24f4049917a004600887ad009201761dd91f68093012400887ad00162f445f4877d174e2e54759805d010e2ae4402880323ea03a2083c5a90b563f62074cb6b14a239b45a990c706ba19c4186405d801e00445e8804900ba002c5f48ba7172a0004290871723ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f445f8a3d00022eec5ce838f0e7e1d04454802b257e04746e68b2f1a5644748b78db313d6042c4628a75085e282a05ec0bd281a063405e803f005600340608f550f9a22f459786851c59030673686390e8222a40c28825000232b41db8f55190a21343e688bd17762d2451e8e2d16c22a7c0608f7323e1063601f8185001a20946b58dcd031e2f6c0c68b38831f00040068185104a00ac01f8d6b1b9a049405e8741115222f45dd8f9f16922cbc9dc8a9f0db611d48818cfd118902f601f802b030a00344128001031e29445e28b5317b62e9c1dd8fb11ab6085c2618d210d6a238420d9057017a4a0459c418f807e00340008749031e39b44548185104a00047aa8e350f9a4f8c470841b07fd063e0c28825000235ac6e68139031b20947d8821710b6415a09ccb2b1cee34d201fc13923ea00fa09cc03f118200fc1c7802b0002002c45f8139021e4afc5dd89eb11ce2a7c5ce8b5b165e212c1868fd9017e29d4361835901be2b2209cc03f117e04740009366823b061400688251ad500fe015811d17b62d4c0c2800d104a3ec410b803f1672216c6a1403f917a2e9c6b5803e823b000408e8bbb027237347cf86dd0db6049401587490c722d24232853b11d22cbc4268355223e440c67e883d150207f41d94139823a3e7c000811d1776003401587490c720614412887716921b7436d8465077614ec4749075213628f4426899b027222ac48a883d22d2079c0434139915a0d746b58b60823b00ac0c2800d104a00047d88d5b042e130c08e8139117a373454f818d1966239c4f58ee1163e212c7a78cf119ea29d20c6ca9f0dae1b6c135818f08ca14ec1aa83b3107a23a209cc11d030a20943d388bd000204e46b58e348273043c36b826b161611948b4909b122a22b46b58dda823b0614412800100162d14232949111d23214426811d1656525c9708956823b047445e8ebc823b22b41ae8d6b16b900ae015800b172a00045c38b3f171632d4056c8bd170500360068bd7001a02b40a187ac815b00340008706808b503414f400d801a01145ed405d815a357c39c820b0271011645e800d008a2ce40058b9517c62e9c5e88739292e4c52022c00d00ba00345ed8185008a002c006800117a22f8c39c811d1bc622fc45e8b53172a3acc5d3940f031a00fa08ecbc5117a2e545f18bd10e723acc5d38d2b023a00fc98a411d97a21ce445680bf06d22e5452888d107e222fc5a98ee507260472022c00d008a2f6a09cc911115a0d6c547862506de4a92095c94d02ae499a026c7390ff604aa022c8bf117a002c0068b9517a22f8c39c8b530a760eec0008bc514a206144688eb3174e22b477294970daa00fc1ae8b39088644145c0879d008a378c08e8393035a0c8c3218ac91ade4fda022cb81174e3acc5e28a5104ea063457f867303ce043409c8643008a013427c854f214e24ea0c6c3e1246904768638e7d0e72035c4a690470ded027e311807d9f3240c2006c07d178e0004006807d0016061443b8d9517163e7c5dd8bd3071e2304473884b147a2a7c4f5911d173a2d6c300809e80fb003403e8103917e1f8203ec10300fa003445f811c8257088c3ab411d917a061443b800b040e4474087873911ce27ac6598a9f1dc2212c7738f4f013f22b473e80bf013e29d466e81e71e861c92081c00d001604aa03ec00100fa0036000800d0da22eec00686d100021b8403fc8bd17310036006818d001601fc5c5818510ee040c46094288207365451e8bc711822f4c47286dd0db61b5c426899516921b0c4ac899b077604743c2808703ca079c38d8102815b3464056418d917a01fa081c53b031a0d5441e407f801a1b5c0008b9f1e324afc36b8a2d00162e0c5cd80010dba1b6c0c2807f1b9a063c0aa819f1ac623a49f1845708ce19842e287d9014627cc3fd88ab02ce1334081419f9b9a063c36b8a2d0dba1b6c43b884d11ca26541f186c3133625a408e87830f0a289c043871b1e52045c61f81a080ff1b5c5cd8001033e01fc4748465034322fc135419f8002067a03fc6db0dba21342a389c3132a266c4ac86c311ca0da436b8a2d00162e0c000818510ee04743c187850a06021c0f281e70e36063445f807e831b14ec0718212823b273c68c80d7121e028c08e8fb30bce127c269927881af1fec6838756801b00045dd88bd00022ef45dd800117322ee439c800b170e063400687e706190036000818d0a7e2d745dc88e900022e6437586e900162e1c4268995011619844c6819f218e27640008b990e72002c5c38a35030a21dc468830d06ca0d8c3e580d7099a003469085810d8906360008b990dd61ba40058ebd17721ce45c38a3511a206340d08dcd16560c341ac88e908ae119c3ec83e30cc217144ef81670536133407086c51a410686000844311d2115c209817303a506360008b990dd61ba40058ebd0e722e1c51a884d132a2394045866112ea26340c68dcd16560c341ac829b218e037c1b68c6c833f22fc720418d88860004005818510ee234406b818703a5035e4cd897517323af439c8b87146a035c3c288bf168a3904186808706be07a412a810d1885035e4ec8739115a346405186c50ff64f2c06b8756830b000448f415582aa504a0b2c81b0fca1f8c53593231f5504fe0148025004e455c50c41259956286208ecfb30227243c393410f98ea) (ReplayFast.packedGroup 6 0x2f45a486030c42133462b81410c0630b45ea8b9d0bb620143668d6d1d0604120a0c8f524ae1d5c4548b9d17aa42fc0f185db15361b62066c03b01832eec05ec8b7000101fe0228017000200ec01e87c1176a238c35186af0d5635ac51a8bbf168a1fb403f8f2c810b14ec547407f8efa180c9288ab90db228fc4468a9b077611846fb88a912b501d645c8000808b002c71c8000802f000445d8016807f22ec00040178002241401d8001176a002c00b8a3917722f2c5c48bc9168e180c35183bb0c463b9492b85db007e0a8c5af819f1cd20cb41ae8ed3001a14943da841f0d8642a45868845056e1f5201fcbb50d46180c31180cf0886442c2e18159194622e45cd4017801600ec0008bb506d200fc3be80170c06315c02283f1226e09dc35185db00ea2d2c6f391e924ae0d7403ec3f5214a42fc36140758efa180c3518621099a176c3f7911106ca1f2c03a4045801600045da803b06d200fc3be801718ae0bb43018045177a2d2c6f38b63245e495c3518443019e18842ed910b099a170c0ac86910ac227344e48547031e429485f4045801600045da803b06d200fc3be801718ae180c56187ef1a0a011413b8b3b27a6325c03aca9724ae1982022c03b001600045da8369007e005c3018d05099a2b0c10b873905da442c067922f0c462d14357853b028235ac49b8145161d005e005803b00022ed41b4803f0efa28a45c68b87002e2cfc39c8ac31a0a4f4c54b83bb042e01145ab845901ae25143c08084808b35ac22183852216130c0058017170e00045da848d028a006c58487a1028e36147548b8b0ba217840fb8e750a22152a01fcbbf148a2e3c5ee8b4d0c061a8c39c922f185a3b9429d88ad05da18840c784cd13a6203c066895f291500ee4838000801b0d7401d9097080205847794001801600040c2800d00ea011401f8bc115b61eb403e88f70da2196c594881511ce23ac41f8457017a059203ec7ad14da2f04524807d07e21a8c3688a551e52069201fc045000200fc03a8185001a2054005807f172a2f1430186a30c42130c0d080c10ecd06865ca8bc51672180c3518621245e036492b8a5117a214f467581a1034b180c31084cd209a22c404f41a18b1a2f120b2c7151a3902f68468e0d0f56059203fc00d001600040c28075007e02f403f411d9e4201ca05ec8770f8206341d8407f970e295405e8bbb11ce27ac3e0887700e645bc03f40bd8dc223045cc407d8cb62ca2022c075001604745ca8001178a1a8c3018185001a205431084c3017a01d4005811d172a00045e286a30c0618849178a51001a1f045e88e7d099a01f45b59137008a1a2481887210b4e158405b8ff0831b1a8c36886030349047603a8185001a20543e088770002002c52a811d0c0606840008075007e01f429f88c1052504765c3865b1ad62d5a060c7a90f5622440b2403f830a00340608075102a0004005818d030a003403a87c110ee0004005803f14aa180c08e8b4503431b44351894e823b01d4000846501563ea414940c180ea06140068001001623440d080c1023a2f0432d87ac823b388c1f8811d172a2f145e88b530c061a8c1dd86230c4244dc26a832d033e2f6c54788bd083e0b7208ec11d0776196c5a2411d8f8221dc0db86d1168a0d7408e41a19b861f0443b81a114a22e545e28bd116a62ce4301922f0d4603c41aa80e101b2091c3108933085e135453480a3135a1d5a0d0c7c110ee06840dbc03f2922180c35181a5a4fa253a0d0cdc30f8221dc3688b4516560d5408ec46500c9030603a800100fa39b45b58c6716b901f60c280c1001901d603e81a1000241b403e87ad030a00340d0811d00e9068603e87ad125a23ac03e800120dd01f603e81a123e9036e20e80da83430614006807d023a000445f930e823b20540c081a719c24854209841708fa0b1c009807b0aea128203ec11d00fa2f6a0cfc1e50842127a03ec00d030a0004020807d03424b8a08ec00d0f82061443b8001033e0694736811d177506960068185033e4ee440a88e911d620fc36591211a260cba0cfc001033e061400688150f8221dc42987e5056206847368d971b9a3d540d28a9f13ea37dc1888b3b18de2c7a0d2cb5d18be2caa0d0c00d030a205442987e30ade44840c0908b1a2648542098c87065d067e000818510ee01f400680c11cda2eec3e0811c831f22ac87c8036823b2d245b083bb06ba38bc36e8048818320546b5407d830a003440a88530392424a015c6b524250036015800d1fe900ae0068b4f0f5a00042b2400d8056061400688250002002c03e818c817b356c5ed407d800201f40158a7b017901f603e8bdb0056002c03e8b9500022f143518603030a0034412811c80fb0fc4015818f0182067c03e8bd2813f180c04f407d8d461b4447389eb10962954361922f12de01f20cfc0c100022eea0c7c00b1716030645f80bd8056061400688250002002c05e80c1031b2e545e286030d462f6c08ed0eb0c4103067368ea118ce31ec03f40bd8056002c0608b95017a2f6a060c02b0002002c01f80bd1ca22eea05ec603030a003441280011f62356c10b8d6b0986188435188e1168a147c595403f970e02ac59f402b807e00ac45f8bd2807f00ac0008be3177a4a446408b9f117a2f4a015c0bd118200ac05e8001117e502a015c0bd118202f445f8bdb007e)) (q (ReplayFast.packedGroup 6 0x9c45a940e98002059445f8dc3034a04945519051036e037c07483550766320c39a830c81d32a8c77380e8836f2bb4572929307ce06ce3389496834b00045d28b5115fa0434919920c82cb22fc0a38ae3164e003458f810d0c8613e4527866f21ea0934621414782ca051c0cfcb9515d62e0c62e8b3e828f067c0a38bd117c63acc0f88b52828f020c6e188d7024a10e421d86fd0d7e028c0a381a195e62e6c5a38601021a06ca0a3c14715ee2bb45fa8ae4828f037c85989110c4a3c040a3419f80022d44938933b2231063e0638a170f9503a621980e8830b2e4c219890882eb020c6044165800230dc5088b37165a2cc459c8b25164e05866a5815f9b66052e8b78ad4828f22b494a835906b62a3a0a0c84b11cd045e32f8552822312fc25040cd8e0602d2061c6011bea030a05ecb45175e2bc205ace730d3605e4009409f96be2d5c66e8b54813738bc98b406f8d2e1a6c050934a807f24043aa403b935a028a015cba10dc22e3c0a58c7b1fb234ac18d85b7037601ca006cb250c022c9a005c6031c11001680f86968003000448280011176000401f8005176a002c56d8603019a1a8c31084c301362f5a002c001001a3dac5da800b007e2b6c5a783551b8603347878a4917460014594841d08b20dd406c841d0d46180c8da83ff056a0ae415b806f0d9e2a02002c03f000200347b58bb500162b6c5a78dc3019a2e4401d83f10e8a0d543518ba3013e0dd406c824f149200ac92b85db1a8633f416f821d08c20014491409f885e00aa022c0a502ae06b43618985072a0944115402b8c060d543518f0f1492188466f92570bb63ca4311802b0c7202d44b780a50aae06e2015c6a30c06188c38b8a4915f6333c69b802b091d00fe0008905007e00340008f6b078e03345da80450c061a8c31084c324ae055408b9037017a00ec3a288e3013e1f0440d8fab02ea085c1b9842f028e1a8c2ed86030c4248bc06c926d1692050408880b51e7602920a3c0bd17a9027e91780d917a6027c5a44117801a00047b580bd04d102d64b286c3022e40b204dc03b001a000440d886501363eaa04fc35524ae1a8c9368c570c063b4c77288ad0a4a1f2c60d896512e2045c8d29045016a027a03ec1630d2500ee01d807c80bb025462b805c828b22f45cd41079d82041604a8105209a01d6456835b151e145201dc03f001a00ec000800b00ea00f46e68f6b176a049445b8bc71716180c08341418d46176c31086cd1ada34dc7f1802b1d0904466fb8a9a820f413408288ad06aa2d145a686a31d82314a082c8a905da27cc826873b018339e439a837680eb00045da8075018218e4006803b1ed624146e68125012a0414301810717722f245a38bcb0d4648bc93692571da63b942ed8f290f96149433089651d5a40b2083c603115a1cf439d831f05da27cc73c922e820b0494a5c83551ca601745a540c1801a00ec0008f6b176a002c5148b8d170e2e24060890505a22e3a03ac00d007600047b58bb511c6002c75980c1120a01d478c88a91b9a049404a81050e720c7c1768bdd169630947608670820b306c5dc4075915a0d545a28075168103065c68b3f03e22e2205ac6cf22c901fe1f690ba80fb02f45eb400d817a2f5c00088bb001901d692b86a30c42188c3668d6d0e22469c7238fe31e2207d200bc3d70409003600088b900022ed40228603002e003440d88b7120e01d45dd86a30c42130c72285551af22e7203ac0172962003603a80b5019a02f40008bb500fe180c03e8017120e1d141b48621001a21dc5ce86cd1ada469c76a8fe3020e3322006cb490776003205ac0cd017a01fc03e8001176a110c91780cf22160b942e1400d8c06188c3108c57016a11641ae8da1033e0cb445680c1095a0824006834481833a745d08863028902d65ac8b650d9a176c69b8fe3028d01fe03e8001120e2ed4471800b171a2e1c59f807500fd00361ae8ed31dca22b4006841f016a05840af89e107f22c343f98922816b1a443e7840680ff0eec5148eb317063b943668c251ada1c440f18ca30e421a2408885a90aba2c34292880f0d8606b48c08d07056625cc19a82f1083e058a03ec001120e2ed402286a30181005e01f803b0002005c3e08bb5001601fc03e8a3917722e245a382a316be180c35183bb06ba48bc456832d0c4239a42568209068901f603f803b0002005c1b4800b020a38e4000803d176a180c0a08c570c42188c266807d167644dc45c826b168234bc88e8f7b1fbd01f60008bb50c0600f40a086210c46315c03e88bd17aa0eec266860316c2070c6718459033e44dc00680b5083e2a3a03ec3bb0c06188426692570c46315c61681450efa176c0a38b591bb6116403e4147a1e635b438881e3022225820a2c60316ca3a745d0835d1ef612bc18641418c0628d45df8b4516ba42dc1dd835d0c42188c45684d5099a1cf40e1832d001a26b4210841f0145041603f803b0002005c01e87c1176a002c71c86030d461abc3558a35177e2d145ae90b70efa0eec1ae88ad0e7a1cec0e1800d0836107c47089e101461fb42038987217e0af203fc03b0002005c01e8369176a002c03f8bb917962e245a388b90d46180c310922f17562e6c29086cd21e6078c7f1802b1d7501fe00088b9008a000400b803d176a180c03f84430f82238c0668623019e442c1c38217075a) (ReplayFast.packedGroup 6 0x17e43cf804f045e154c27493e700f5049e0008a19166e02346a590bd196623a44368b210d9620fc2c0832f0d2e1a6c0a681731c9a12fa08ac001166e1fb404188bd0272214c3f1856f18ee1e7c2fc907924720d2c009807b0df2427a085c00116662c7c5968a19166e02346a58cb311d23214365883f021623544a290bd16421a6c0b9811525922a343ab40d9928a0952019c001117e2c7c59c8b2d14322cdc02e861716021e1406c88011a9200cc46b819b1a9636146598719182103660008b2d16021e1445f8b1f1672286459b805d0c2e2ccc083866f1a9632cc8b488e9190a0234365883f0216235446b90bd119a1a6c0b981152592025405290951cee036418480cc822b3d6c70387148217020c3fb880b014627dc427830908ea02d46cb404988de11dc0244107917e2ce445e88b4820b295405280748067352440088d70336487c01986b101e2028c9418a550b8903c63be82eb067a1d7444682890a523232074c2b12691037e33f87d681b3000459b8d4b22f2286446a86bd0146029454f8b31024e423c84d899508ce2aba061c05f132a444a04ac19b0eae4b24175886c80bf182c63d911315a6349418d807280bb017c02e8b9114da23dc0008c0b16f901d63618edd192240a202ec00100be036400080750186000402e805f00ea03a477486ad1a9229145df922f01be303a02ecdcd0002017c03a8e2517862f9c52680e91dd2082c30186a3245e025402e82ed0bb63ca43108c530a7a133455290570f9610944b889c91f4d03a60008b371656435c59940758002017c03a80d9964a2e245c98c0b171d01d603a8b2d178e00045e7809719de250a04bc001179e28e4610809680eb017c03a8b2f037603066058bd480eb017c03a8bb51ed60f1c6778001176a180c712810717cd01d602f80c101b201d43be8a4517d222fc6108b4c80eb0f1c03a40d9800203041e3805f149a38945f38bef04163b0494180d916a248cc1aa8d7125c2321478785c50116028c4c68e8704a90366000805f078e38945f3871701b222f40009283149a2e9414a916f1b6610a447388850a8e2b2c9b640d98002017c1e38e2517ce3b0438b8803118200041058a4d174a4cec082819515b903060008b3700be2ccc59c8a191a921afc3608d4b2506029445f8b1f21ce4b4a02fc0010182017c5e08b7d14da43fc56d40c1800203646e6800100be0304061cbcf0f36467a060c05f018603a4060807521fe077a060c001149a2dfc70d8bc30f0605541058c2319d239f408a88a90e7627cc73c4075a0a2030409f8074818322a4060403980022f0c5f78df5149a4b0401c8ba481d300047b58b3714322cac59c8b230d6e34242698c2d24fa203440588d9115618a47908197014a2cbc3618475117e2c7a061cdcd0002030c06ccb93164a28a40c2803d172a30843df40c38002017c06c80c329422f3a061c00100be03640618bb5007a180c5b39271066222b2061c05f01b2030c0dd90ff1775030e000805f01b2030c6049051010622f407480c1061a4e92074c8bd021e4144454807501e222fc07440c38002017c06c8521149a042c45e80c2821700041aa8f908183229c39e80c0818700045e18bef25824cec5d2918710aa27ac82688ad018645bc56984b502162a4a060c73b00b6030206cc0011ed62cdc5958b39092e3d9a02fc0d900be2f5a0e4ca8f0eb5036606c805f171505ae306860f00ce028c4dd87b509ae05aa06cc90d01b106060b98e070301036602f80d9178d070e37986570bf206de39b93eb0d35036602f81b701b206ec5ed805f038328f431c80c518422d2206cc1b7078e017c0e080d917b501d6105807481b328f482880d917390706000805f17b101d68288aa32702028c4888074837700045ec41b7965e017e486800100be1eb45368b7d149222fc6e1892d0a5d017e486800100be2e4c5ca8b25145222fc0d0cc21167d017e45e81b7078e017c45f81a117a22e6c5a39293292e0f9c8b793a11fd20ed456241a1917e017c0db83c7024a414455181bb174e3acc5a9805b034106ee82880e883672b4c13c41a19eda06ca074c0d901c330845a040d9a52645bc441405f800206dc1e380e902522e945e7933b117e2d441aa81a116fe386c3c18d21209a22b4312873b01c2036402f8e79044e415c177875c834300040d081b7078e2fbc45f8b5110a603a409485210f3a19b42fc81bb009e35a42a9850b08a236fc27b41bb80020d545e78a4d184e2c6c9af88ad19ea26b4480893b00960a1412890e6836f2cb40d080e9117a000443b8a1902522cdc59c8c0f164e00349d08ad300b6070413a88bf1b862c7c01c86cb036e2c8c3c184d30376203487188d683832c0473780010f0a2cdc02d8b39164e2b4c9d08877143204a460788bf163e00e436581b71646134c0dd880d04461d720ddc0c70ce2257429d857c836f2c7c59c88530f8221dc33685f91d2219bc70390f111d227d46cb8df6834322f40d041a5824a303a0d0c1a502ea06820d2c00103422e949388001292e3e420d0cb39117a2c9c0068001166e2cc45968a1922de2b4c6a58ad481d32434074419f8f062db20c2c0010309059634b8577065d03a645e88bf01d229b448d87ad028f2bec62e8b4e81d322fc0b2819f0002059445f8dc301d228e45e781a117a103a60b288bf028e03a457f8041163a))) (q (q (ReplayFast.packedGroup 6 0x302c43b8f1b117a2e6c5e492f11a36345c63e86cb0dd64dc41f886970aaa1f443ea874121c20aea081c7ed100e040a07ecbb901fa03b44f588eb293a115c0bd84130836236446b86bb0fda040e56281ab022903b645e92ac81b300cc0318c0b007500b65af800f005a045201dc0011fba000401d8bc30dae22fc16c403b80c601f4019805d00760364290810318fa03b2081c0010e2e2e946a380e481db000413a8bcf01e21f0443b8e25250636cc045898d133203b400781150fda17546b88f9081e300045e7887717c23bfc80290071a36345c18985b126fe06fc73f40d9800200ec13a805d00fa018c5e788771c4a00cc30b88bd174a31f407887c1250636cc045898d133203b400788bf022a2d4491987ed01b235c2076c00116d24dac07640f180022f3c43b8be11dfe3134803403b8002017403e871700c62f3c43b8e25149a00cc30b8b1b26be4c7c80e800f17c204543f68e9b1dfa416408188a71152351c331865f079631fc57e8b7f032e034426880f10075040e0008b1b179e017474d8efd1152130c8b383ca81ab201c8bb407d80c600cc0578c0b117a4c0c51c806300662e6c3708a0921c2235c63e89d71e99018e0008a65000203545288bd117d22fbc031803300ba185c38b810317021e0c001836b20a22dac5f1807d00821fb458e88d703062352081c00100c603545f48bef020601040a48083073d040e000806301aa2f445f48bef027e00ca06ac00100c600cc06a8bcf17964c0c0828bb90206235c66c87ed01061d4c0c28b5e82074ab4081410580022f3c9818033024e235a06ac033020a04f40008bbf17ce10cc66c903301a904f60008be7006610cc031800311ae4c045b287ed001e045663b9430820b00040828063022a04f45324155824a2a6209ec79f006604f40079109029205d403e88bd1c0e12842ba901f00264ccc9a0414980ba003c884879f02aa197c2fc81b70dea004c1308349074a22fc1f582ad0a72498209ec05d0066233409e88bf1cda365c97d86971e4a49ea09ec1550cbe17e445f8e6d25f606da08ac00114ca00cc031810500ba065409e8001174a22fc08a8db316a248cc39c8148832b055445e88bf03230004961418b80022da49b58357083a358c7218c6f197a0c4456b899b068504560008115174904160008063006604145e78bcb2606235c0008a6500022f3c093c0830fda01f40018b5e820b0004031803300ba185c093870917ce29149be8b17044a10cc60488d90fda020c406880b020a422c82b8373061e21b406380cd0eb2059c5038fe31741049e0008063024e29920c2d08b0199049e45e8126827b1bcc327897c820304f408041278066049c09fc13f1811060e8728d0a827f017438b86170fda020c406880b00fa233445f8d9711b2392c6f9802510d904e642987e50f3a17e44528183236d049e000805d0066309c58d935f174a1d840938e9b20b21d7445492710836130c1e5807d019e381c31b817303521cac34d4127800200cc3b087ed00fa49c408ac8bf16a248cc1aa8cb326ee483203ec85318ee44848458d13064a0cba031c06317a222f45cd86e10205018e0008063006601f45f4804108f101f600080af00c600cc08a807d14c9045e146829311ca41dca484115948a14bc45f91f280fb22f4001805d022e1e0c03e8a25117e045203ecc090fee22fc03e802529aa287208bc7170006017430b813f06d601f445f80e1822a017c070411598422cf203ec79f20a228242fc865f0b2e3024041880b117e055c0e589fd12e601f437080e080fb239c4f58e351dc252741ef884f0c1602cc2d9807c8187182c370911318fe2b4c4f58072815f00047ee80978002045c63d40638066018c04b8bd080d3182c06180af18f5018e000803300ba018c5f78de3181200045f78b1d20a229448728a09018e0894219862f19b244941b986a70eb2059c5e284c70cbe2e02031c03300c63024034410b94aa042a034c00100c600cc02e8617149a309c58d935f1d361d7445388a90e720f2c82c819700d227cc06389b71b76017c7ee4069800216442c286890dc23f72031c03300c601a43c28a1514ce22fc5814069901620340018a09027e055c05280a3134225dc64484330a5e336452a8c2108ce1a9c36186e511ce16cc0348b03198e07a4820816311821a4c3058b0a80d3089469683731f3222ac3494063800200cc02e8617149a309c58d935f0ec20fc40318127022a01a40f281052285049e0009181022f22fc919406380c6164c2ca85890eb2455c453873d0e7606e43488971016e1f2a034c00114aa293403481150862449469683730eb202e40c5819111560d64495849f0d1a12ac23386e5194104560008a55149a29a4051810b932a50945d44069800229340828068820f1e742fc8116820b06640cd837a80d344bc364403380022cdc50c8b2d167222fc58f803304ea041c43b880111ae04142328cb3047a233447486cb107e1a5c34d80b50ade15dc0b9817b0e2a01a403d41059a92200446b819b1aee1df490f86b1020a35243588d7710021df417582e722f6305444388a711521cec23b80750cc2264c4808c610ac238041ca839911ca3a52083c03304ea22fc58f8b39165a017459981070cde042c3c18b23022a049c45e8138824f00043cf8b370c2e1c5c2fc865f0b2e049c46a41558cbe) (ReplayFast.packedGroup 6 0x4463c985f10dea062c34d8ab102e63df207bc5f922121e4c07b805117ee42341358e5b00f605cc25081230d3503de0ea910901ee004c42f83a5102620a4413811081ef481c37a857104ba0cba06dc00f01ee036c0d181c1a2121e4c00988bf02d622f40c5810502e6128480f8779266605f420c41058f2620a43968321068e0c74082841083471e4c37a818b8d361a5c0b985f682d722f43c9816b0026098442f88c91052407c250416b8dea1e4c874869b02e620a206dd10901ee1e4c2fc866d1cbe036c8468e5b04d601ec74884a102471bd42bd40db8cda17e43c988bf1ad2013c28785530026098442f83490eca17fa006c1a30142061438b80630e8a21dc06d8a1902d62c8445e88cd08be003430b88d7011a258c8c081018b2a21b2006c45f164e05ac50c8b252526235c046800d23023162006c16b02122c9c50c8b25001a4a4c8b793a115a609e443a8ef081b702840c2806310ee036c08081b1024e03640eb818b083a390c6b18db306ae31bc24f833715ae24e44fa89750246058c7558d8d20820862091c717025203dc0f48f0f0291040606d818501421c5c03188cd0202048c46b87ed0006258c62d8b5916aa2b9c54c8f031b66119c10b8e0306e621cc4558d250b89048e466806303aa000c45f85ca82031e4c0e080f70006040409140f79562198c01a86311e06497c07b93a8838317e40ea866d0382204c63b813910be004c37c8d528383000c091ca2116ae2d641398b6281b722f4050c18500c6036c050817514da048c1278c0881432f6c59780a103da070451e81bb17a62e2c5ce843304e74a4c46b87ff22de0fbc54c41c1838206ea0f6c0db030a018c091c813112a42d400780128243338400986f903da048409142378bf2158a0fdcb7922be2bda06dc0db034704f41418b3881b702840d1816b029203640eb80da83470a045974101902650147e240a1830a018c05081751a9e0554080827282ab05d45368003165102865ed818500c6055405081bb11862cbc0808ffd0512028400786170e2e068c5088b7717a62bd458992b119b230242ca886d0332332a0d1c38f1ffa04a4331925f0c6207ec0678405046e50f433585a5074e375420d8b4306ea22ac1ad8b9d15a62ddc5e992fd0d8629d4821852482030a54050cffd1182193c84086f300de0a1434b81a30c8a028444e81010c990a260078299051220a40b983fb0d361bd499f42898f560a24858817b051d0a667fe829100de0a5613888c280df230432786f300dd05560aa8295143205ac5908b27119a258c46b8db308be127c2ca808d052f267424e4295850206ea148c0350512497a0aac8c11cda2cbc0aa81ba85131eac6ce41a39052068c8e942858c9e1bcc92f806e8507000c5b5428180062d8213bccd122ee028a135c20d14d63c1a031c26b121a018a135c02d02ea1eb45368a4904d622fc0168bd684e7093c46b4271801e060444a845a84d7299c5a74269807a059a031c167005a2f040ba8185176a1a9c0314193932a38442e240018002064a132c0010ee50956000864884a7000480242518002506a124c0011239091e000911a847b0004798422f800248ca115c0011c3902460008090844f000470d422580024cea111c0011d4d087e0009270843b0004751421180021812107c00129d5082e0008e2484130004619420380020e8a0fbc00108a507d6000918a83e700048f041f180024b020f1c00126c9077e0008efe83bb000497841d980024d3a0ebc00126d5074e0008c26839f000486e41bf800241ea0d8c001149906ae0008918832b00045f04185800229920c1c00116a105d60008b7c82d7000459b4167800224820b1c00115f905260008b92828b00045f3413f80022f0a09ec00117dd04d60008b7e824f00045d2410580021152081c001107503f60008bce81db000458d40d980022da2019c80d148500b60168033178d01ae0d8905a80bb1c4465f8e8b194500ce000802d006601745da8bd917761a9c6a48bd500c700f437e405d800200cc48b8001006600b402e861710ee2f645dd8b2f17b6018c0008bd90866000c66c8c0916c21a9c819808300d62d22060c817034d01f62ba86a080d703340c08ce080c728f45dd92bf173a35fc8bc905113d6031c05189b700c6229c455860d1262087c213837300d61e0c0ee84d71e42234c3ad406b915635fc8289179014624c410f8373114e055c4fe89eb02d630248bd813511a6175a031cad3239500ce01680331ed600045ec890d018100ce016803300c603045974063806600b45ed802d165e10cc51e871700ba185c0018d0120a2302466c8b6117a61fb4405806310da003c0c3885921e1018e0168b2f181221dc02e806b173a193c031874f1182448c5a44063a0a228f4604880b1412072c4b9805713fa031c0528433224a3404001862f043e2a644a38cbd08ce22b476c835b02ce1b94031406b88663404061406391ce0f7c0b18f4d0ab21a4a01dc42d146d00ce0008bd9005b22dc000803300c600b45f78c0b17a100b603188770066017403e803b005a041406c8a39177201ac45e80ed1736182443c8d7f117e23548708e530d760294880406b9772000c8708dfd16be430c07e8b750bc601ac0818c08820b21dc6058bb91e3618240a2402d81b2041403e803b0066000c0164105800200cc031807d0076)) (q (ReplayFast.packedGroup 6 0x154c2d08102836b000c0df87ed00860a94736829f10ee01543e088bd0082381c6fc88d71eaa088c730831913ea36d40da8b82837f000c14f80550f4e06fc041814f11ae0abc6d142b58d5a2b62157c05500860a9445e816128b5053e00185f90f3a19b41f0804f1ad246cc733850b055e03ac0a741bf80860a9414f85f900aa1e7443b87c1117a010471a86cb037e0ace0618071233506fe83c834b10a631dc3f182af0ade427c03d404380060a9414f805503aa0acc15a82b7037e0aec02883ed020e13a402181028577000c15c8303060a236a15cc003141e01ea15bc055053e0a9415985f90f3a0a74028810720e213a415b877711490ade00182b7000617e43ce865f0b2e075434041b7800617e43ce865f07ca09aca04862d014e08d41f681b709d22fac8a286f905fa4cba15bc2fd05f62faa15ac0030cbe0f9470381388567015414f81d5054a0ab4159883f0177000c2fc879d0cbe165c0ea826b04ba053405d862d0d0214e417942b381063d546e042afa21248dc0094215800617e43ce865f281206dc1f2826b0df207d4053825d221208541a582f90e590ab62fc879d0cbe165c135800303aa097411880bb042a0b1434042a5917e01520b0c291217a2d5c5ac816116bd01c6356807117290a8e0018b63160a2d7c3c2898a853f0154140c8b70309092e5788d0915d50876148828080ab0154125821c853b5024001429b9d3a232c5d042998c063e8214bca450503303c5c7405591760152139c23f0f56402c6f64265a4ee000a125c055121a01541328bb48477315c60740c58106235435386fb16b9015602a81ba80df2304093405583562f6c02a806f1cda2d845a4835d084628f40628bd311b2235c08486b102b9031643b87c100c901be02a8b612112031202ac1ab17b601bc02a8b6117162d241258bd304762e74a14929307ce212c426827302123b6211dc055030a1c5c31c823a84972d8402a8b4906ba01bc5c58e6d030a1c5c43b87c104763d54642832a80ab01bc51e8b6126de2e2c21188c1173a4a4c24f827300aa0a5a080c24b000501be5ed8003030a50241408ffd00de185c080848711650406508871716c24dbc589945f217a09cc0998100852b13bc03c881d014e000c2b9876d047e1ef2148c10f14510a3e5bb878f16250a2607f869a83f707ec58a4281850206ea142c0030d2e15dc2b7868123ca206478b809285030a045ed428386ca1ed2140cbc7147a2d849b78423093e235c1398033127212720aacb59253a05545ab427388be0232135c0030cbe4032121cb99170e3af40aa422188de0d741108e2e84772d845a4846f06ba0b84110c475190a11dc4ab41f5800608ec11884d883db0da40014105916e04f2001c003116e07b2068d28301b500b65da81aa80072f5c00181ed165e04145da4003837607b459781f516920d5411084331b8600b45da800301aa23643d194fb1be61a9c10b80cf1776302484094510fda2e747e9876904860342110c00317a9086635886b3014627849cf41f5917607b600181aa838320742b78895065106963798a1a834311cc517419197422be41458b4c82ab4e840d9414780622b7a092c8070bbe23542c88c54823740f455b40f79ba623543568b8681c3430c3618ffb0149036e90f80d5192903463d1866911ad0246007889500250156375847311d50116277856f0236168a001c0031b8622fc5eb8b2f078e000e001890d000622dc0018f6b176a06ec6998cd8806b20a4707807a801b1b343e44003801a000c01a813d22b62ce201ac003001a00d40ba80f714d900d60d0800302aa0034031804500aa1ab401a8cd90cde31ea031c127045e31ea02ac12910ee0694022c0db164900d60058127164e2bb45c186ad19bd000e0aa806301221e4c006818510ee2ac40ea81a10006011413583e9006a03440c38c4b00f607d402a82f51205034652780e1027a1eb45d38b8116a62c7457f8be319b210cc086835522be1ac47698cd301a2088202ad10903aa2ac43c98829189601ec858889d05f6396c2df85f126664ada01ac1d500aa00d2022c1a100c602440ea8ab102aa00340c2874510ee37740c38291024a038409e87ad16722e9c5a98aff00823364219860b021a0d545f186b111ae3b942278cd30ffe16d402240e181c229b40a3891a81c3049445a819101c24ac40d1c10b04ed000e0d08063012207540aa800d030a068c02a83e9000600d601a8ab10f260702001ce6d2536293c85086e1024e000c5ac41c18cc6458c0f7882900f6227492f41a3834239b40318155001a0614148929b21421b840938b5900062c9a0d0c8bf0121062e4e59113181a2d6201ac66303aa1e4c02a8035080a42c444e8abc82ab22f404840f799de2b6a048c00d012205540dd8b2f17b621dc2198a3d173a2ddc66c88d70d66030c0348cd0812300340c28091165e230407b4155801a06140318ffd020a2cba088c593086a3162048c13d167210cc46c86ad172a193c4608631019e0242082c1bb19de2e2a07bca3d03764ee429740db94520682050c12703ae31ea006c18500c602840068a6d0f5a03dc45e80db15f6246c62e8f94800b1e4c002877881ef0554006c06301420614006800f01b603dc02991090f26044400981c1117e0fac091826b031604140b983fb1ea5062e34d869702e63d92091c2611f49) (ReplayFast.packedGroup 6 0x10c06c940902c60a9406f4155808604f40eb805502aa07de63d818b917a049a0aac043027a03f443b80d900aa055445e8225117e060c1ae91110091055602180d900aa042445f8151842a06da084c13d117e060c45e81f11c5d037e0c19411044101c60c580028087015445b81ab00e20424021805f856a2352021c0550086017c03880b302121fb46ad84c3054a037c0a888bd0015042602f804300e20154059810911ae368c45e8291117e088c6e08f551c6a20fc42686cb000a09346c7843502a9042602f804300e2015405987ed1ab64c8c45f8e6d03ee29445b58be3172a2d4c08484230ffa0d741f984011fee072ca4241f7a1f638d20dfc003002e1e9c6b28e7b04121684029807b0fa60c14869418b81f22fc492f416d80061e6411f8f0b1f7d036e52a80da80e306ac00181bf00be01543c98169156201ec07d807100061d4446b841b117e0cca038c00300aa017c558879302d201ec07d8187037e21dc45e88bf1cda0614920833328b605b450880710836062c3ff840304ed06fe0d5800300aa017c021879302d202cc558807b01f618d427381bf04722fc4781841b193106d64f186ee836718040d9419183222fa2092cb1d024a2e020d0cb6d0f1e2c220aecb1d0f1e2e0208ec7ed0531037e2ca86ad11a62e345ca8a2916ae460c59f87ff06ba057205cc24d09f223ba038c07116d502ce3c9816910a608347838fc51e8a313c45e930b0ef1017e02f8083217a07b402f80830342010c6c08e3b036a02e413a811d176a235435893011b46066c5af80b319da1ce4546820103fe037c45640b980be020c85e800300be020c021868311ae368c20d8409023a2ed446a86b10d662d545af8b05016610d471882170436031c26389470f96444405c80bf11b6457c57341b580be010c04f41a1823a2ed402f80c5921a031208ec05f0086047404fc08311ae368c2118b5f0e72027a08ec05f0106010c08e81a100be020c46a86b30812235c6d190bd16d6042c21a82768353000c30b87391c62025426187171a3d068602f80830086068408ed0bd0239068602a861700be020c46a840911ae368c45f81a916be068439c8717012906a602f86fa83432dac5af8b5d1eaa38d46a586bb109a281a0cec7831c7905860448e3c823b2d543c18b5e81672d8c8bd8b5e80e74fb45c4405f82c206ac03987c1008621dc01e81b500be0acc0ce405f836a00f403987c10086017c5288b6b17a22e045d38c71084642f4305880d226e02cc39d84c709f6319433d84b881671acc35880a30506086202fc03d008601cc0da80b310ee1f0404d805f18e20684358829d055628440618b9b1616117c21181a880bf2d5402f8b5881370a4c146809b06361a9c54f811c816700f443b87c100aa22fc0208e6d18f602cc5ac41ef96aa2d5c5118b5e835332146a589b4833b2e540448379174d05c65b68b9500be2e0a0b6c0c300e202ce0248b4081372e645b9805f178901ce0168003176a010c43b809b033a015414281b501661fb470388d703ee122c20d87c102da516c1f6828900e505b60018e07112a07bc07a81a902da0074289838a82db381c0b6801310a6145c0b882670596225c3bc41f78006106c0c3868308462d545ab8b5f013e2c147328e551b363c7c39d83cf15cd02ce02a809b10a631dc3f28d6f03ee1a6c0f68bb5054a39b402a8853224231dc0ce81b505220a1436586f91c6a46a45b58bd1172a4e5475980b3011a42f48c0880b025244dc37b41f7800644843f1856f0fca0a7c03d81f7058a03241c5429fa24205b48d48170850b2ed40c2419d800601544298bb5117a22fc0c2828528121b2c2c1409b800601545da8043117e010404d88bd030a38d436581e30fda381c46b841b0d363f940ce867523a5078e4298c770fc6448480f814d21ea09840098eef0d35026e00188530136381c40c80fb0c6a445ca6884bb1e8a43d204dc003117a214c3f187e52242407c0a690f50126098499e8f4480e7010c98b809b11d6239c4f58b3d16062b942398ef900e501261ae8048836b22f402a4161916e0152021c055116e010a04ec80103c5010e02181aa80e32b9c59d828b16b100ae0158be880870a7c4868003013a1fb402a804302c2235415288d70446106c0da83ed117a01c4a2d809b05131b2c144838682c302743f68055008622f41578003053e17e41528043036a015404e88bd0cda0a8c3f681611052397c0f780f511ae106c0d48bf102e10a8e3f682a3055f01c446a42a38006381c07a88130fda122c02a8e910df21bd444d82cb0a26435204ec055036a010c152829f027202741f682af0546356c26188bd001601c40a842a3810642f415142af80060154021809d054a06d41f68051053e04e42fc879d117a0584a2d908d02d22fdc7bc8e3500f605c43e3409d80aa0a7c0da813900861e7445e809d02c205a6a528002813b000c14f866d00aa22f40da8139008617e43ce8161211a356c7818e5f00f608e404e81be82a31884a2e409d800607bc0758737013a0d344529109237205a40a8837d0351027604e80990cf106fe0b88ef682c3020c46b8da302c21dd20dac043054a0a7c02a879d037e1fb40da810311ae106c6d1822311aa0abc0018e6d117a3594730945b00e2093447592070d96434c6c980ff0d41040e00185f90cda280c1f0804f11f6)))) (q (q (q (ReplayFast.packedGroup 6 0x6143369158846f040c43b8005117e08dc460812901b10a363568b8a846f000c7e883f70602110415c4103830a007c0028103046e0a346f18b1d172a2d4c563804f010b2f440418be31c7a186439c804d1dca0212146c1030a4208ec45e82830513235437e87ed02710a0e148871710ee0014027808311ae0a0c103828902971e145818b151616352c0a542838336020c00886bf05060a265a38b9b179210d40a5c3e702950a0e27a81291a96031c033893f13fe012c1338465033e23a46428b151fde213a133cb4b02be2d0211dc0050476096e02786fc8477482451e8005009e2f1c0418d951716186496487570eaa103c36080c7192e2d2211bc1030a42061400f88c1117e2f6c109c0050426086646c86fd08360604670805e842748241c78717000a09c404188d70336004435f8bc703da48240418d95147a00141f887570c321d54207946f099a031c10089c106ce02fc5ce916f0a0209f2103cb090f0a2e220f9cb4508ca0a4a0f1c4090fc206a410341d1800603e400283d907ee29fc20d806119c9067e39c88d5033600141f8912b1c624b24207806702ae27344cc8465196632e49bf8945109a44320cecb8b033a020c6848bba833b0014030803a821304245854103a2e6000a00fc003025209d400f819d036203f409e819f281205243018103026a089c3c18c2d20ce189452a8069044208bc0c18c7b11d2321419682c11079040e0cf819d0205067e0ce813f027a007c034822f18cd0676001801f10ee04a40c2940902b6000ca04887702520674050823b0006502459f846518f602b20cec003281221dc09488c1117e03620adca51181e2e52050c129147a028201cc60302b5007e0018005003e06c407e813d00721c5ca04804f0292065410f8103026a089c3c18d190eaa1fec0dd88bd044a049c616906700d9040e08181ba807307b409e81b1025200141f8813f007204d454f8069044208bc0c188eb190223a464281f1140a037c0a48d9b042616548c086b9129a40ca01cc00322e605240348183007201f645e81ba80d322fc0dd401f800600140c2940900fa007c027806901122f440ce8b8080d3000c002804f010650240348acd117a235c21b843505221bf409086bf0146054c3c187e117922d1c5cd86eb0c0234940c94153967a2dbc5bc8db522de064a090c19f171101a60018005009e020ca04871704ea01a446b84090dfa22f400880cb01ef2f245ba8b9b1b6610d43008d2515a9032e0f686bf11ae066c87186192976134c266861f0e6a0bac59e8bb1115900462048b8900220252034c003000a013ca0480f6809f000c0c08023012215bc694401f800601f40c2940907c2013c3d981030cda17e46fc88fb0aa601ec228801f046e01a40658153019e000c3d9804f0cda17e42a984c3020650245c58c73173901f60018005030a50242a4807d117e03de0418d95178e35345c5407d83022254090406180060604030403b800a060401d84171ea6104c22b8c87092223a435081d1107e01f2062c00304623d2a04fc0050302338401d805e80fb15dc3ef825b21e1018616788992292205c894405f800a0604209845708fa23ac00986cb00f900ee0018005083645240608060800b001401d805f11761052039d38f0005017e00280730006017c01d8bb5000a08fc73d809f0442052401081f30c06033c428409f8006017c73d823f03c6027c001803b176a1ab400283ad11b2106c91e838c813f4bd40024073807622ec27a405f825200140f1822100be027c039800303c60014110809f0a6e3a5c40080c4813f00140f1805f044200ec01e809f0006078c002822101060316a048005044200ec3a88bb480bf00140f1822100762ed406285371d2e200407b829d00bd03de0018005044200ec5da917301ed031600281e3044200ec5da803d018907be45b81ba80e700ec5da829703de46fc03941e3917600ea0adc6210052303a0a7c00302b6235a01dc03b035501a637a85670d4100ee0018005075a086403484f5040a000c0028069043239b4a0f8185117a13d420a8221053a040c1e983ad007623ac365809f03c61fb470388d701ea2b3a081c0030f3e37e40a78e070205096e61a80028447060c1e0816280d322fc10c403b90ee07bc148803b181e2e0c5b68b8902e201a455d82768433086400283bb169108861dd81828433086400283d1162508660dd800503ae000c4608219030a00141d681290a92099456681ed05222d845ed8bc716ee2e2c5ce936f0846358c55d8e550c0245bc9d08db31db244dc37b8315149508660018185000a50240ebc3d315e9073e00194090cbe40341f2825b0462029c1a582a682ab0f440764109961e125c58440df935e000a06cc2910143303c5c540818dea0c9202ac7a91b8d010e2f788571149001602a88b70356010c09e8055000a0a94024c8bd00c5001602180550102012409e80d9054a060c71786cb1ac6073c45e883f049a0012024c043010201540ea814910ee04f406c81b1117e060c1ae88bd024e0f9c1868e2f0dd2012423a8eb11d561d04653408190ee010c09e80d90362015407e81d702aa04d43c180a102920424040804901bd042602a804301b204f407e80a10292042438b8877054a060c1ae804910c2088206fc8bf0305028602180d9027a015408480df117a028206fc0030e2e) (ReplayFast.packedGroup 6 0x3ac8a68b8b263a1892146c00d023e2f5213cc29d003d06969418278823f20045e3402d917a00b206fc08f05fa07b2016c005001a007c06f81a5023e2354146802c834b22f40d243178d5a234c5848b951fe63b1a0f6d24917a906960948005001a007c06f88c1005a047c14b88070fe2069403588d905de2e2c3018fd50065034652a80d080d713d400f8717001a04a435686b10d66234c5148b8f161220241a081cb12f601aa0d2c005001a007c06f87ed005a047c094806d01b20c0417e82e50556106c14b876d0fe2139499180eb229a36445c640df917a06940b380df03bb0a3446a41a581be059c006827f0d5a180c0ee87c102520a5c4008807101228e40cbc03311b1059e006802c82572ed43f681dd034a0b1c11b85c6822b01b4102409d813a1e6a071c7ed022a0772019c1290c46065c03380c7139a257476b80e2803f059c006c00d03de007a006c01f121a007c45b801f007a00cc5da8bd3173a28f40068bba80ff07b4095400380fe000a00bc01700050c560f690e2862753dc0014311a28e000a187c7d300050c36869800286173584001425984b2000a182c8db00050c0e65480028603151400141eb83d6000a17fc99700050bf6501800285f7403400142f99d4a000a17bc33300050bd65fe8002840b081400142f39cf6000a164c2c900050bc6193800285d336dc00142e797e2000a172d4b5000509b6136800285c3207c00142dfa762000a16ecfbf000503be07780028127024c00140eb81d6000a16cc3e50005039e0f680e685a315cc00142cba276000a162c7a700050b0647e8002857f07b454640218042000a15ed4f900050aee51980028573262c00142b794ba000a15ad2cb00050ace68f8002855f1e5400142ab9bda000a153d3d100050a9687b800285472fac001429f9b4a000a14cc1ed12990a268a480028507452c001427ba0c6000a139c1ed129509c60f6895284b735940014255995a000a07dc0fb000503e607c800284830e14001422d83da08b2114c1ed045108fe1c5800284730e1c00140e383da038a11bc43f000508d6220800284630e0c00142198702000a109c2410005074611a800281eb08e400140d9847e000a05bc231000502be1eb800280db0f8400140339172007e019813d003e02bc036401f8006061400f8005053a01b43c98039016d01b60dd8033800a007c43b812900da29440c28033181e2e5406c8bda8067000c0c2806d0066007c002829d17b61e4c05bc1692276028607a8d5b009e3f2477b406d800a007c43b812900da02840c288bf01b222f405b40d9800622fc07c8ab122920cca050c06d000a007c43b818501b20284461811f8006196407c86330c8a13bc94640d98006061403688770252502446080d880db000c0198005003e01b43c994a501ea3c0c6ad818504720a74991804f1dee128449440f58006204c414844102e603d45f8906480db007c036811f1186000c14e8291000a35840e08b8b02b72e740aa860115a505565ce8b8b17a6180463f851c823f01b4461800300da001400f8d61104e047c5c58bbb092e2e7208fc00303d60fda036c1ed000a00cc00f806d0252230427a8185053a4ee464288e9107e047c5c58b13147a2ddc563813316922f4c8b4848915aa031c051847712ba24441b08037098a15f208fd4c3034901b613980028067007c43b8129189201b4019815a82074aa400140898006204c85a881f1f2d00ce036801f000a00cc62488770252022405bc291181e0062044c01f000a00cc0368c490e8a21dc45e8b8b03da04a400283f10c061ab47ea91711b220bbc52a8ac72772321456a8c5914ae164c2c48627037202dc08f406d830a001400f8039809e000c3d4908d294a452403d817301ea2fc48f34033800642346b0401f8066040c07e801f027a074c01c8069045e02240f6815501da01a40c19169029206c409481bb117a049c863806d04aa348419684cd1fbd01b638b81b1000a013c0ca8d19009a01b2081c29d007300cc09e813f00d208bc6408038811308bc63d803980fa049a019c01f10ee04a4002818500661a0c0b8803914a202245ca8e3d181e013a01cc171003e00cc08184f5030a1c5c43b8129000a074410988d911aa1bf420d87ed0432214c38a841308ae31ec45e80391705086609480391715084e09486ad0d661ac45148b89167e352c52a81cb01461194659897b11d207a476f41d1800a096c34184f50e2e21dc002804f0106235c204819b00221afc0e88b11168e2dd43f08bc9086a119465c80c700ce02940518c85109a27044ea89950bd2439c01881bd1db609ec25141d183da1a0c27a8005009e020c38b88d7002208ec35f819b081204a430c80cb2976352c10d86f7117a0a0c1338d9b08ca0cb20b8c00328120612081c033030a21dc081829d0252074401c8b891b0e23040b841d1853a22fc146410380060f6400f80330d06061400288c103a203dc138816081ef0a4438b8005020609c404188d7002203dc001841b0c3252ec10b82eb071a033c6cd8b6f16f245bc5698ad48097012c109410384320012025c00504e2020c5e38d9519ba2e2a019c185003e21dc0948103046e0a640ad852110ee00cc45e82890d5a0062019d209051a23540418a3d0f822f1c27a88d90252295421b8033127a4ee458989f500963fbc47442998006)) (q (ReplayFast.packedGroup 6 0x73201dc00b017a2e643708bc4805b0bfc17d807b058e1a92006c00d005a2ed401d808303b900ee0168bb50f8200ec014c6030d5a00141f888d90c4210dc21a8029213223542c98067039627344b981b90956046a01dc00d171500c6759803117a100b60168d950106003413a88d511ae2f1c5c5819b0c32016c20780318eae037c456402d801a09d40058031147a00b457a8b9d03ae2e2c30093a100c21ab435f803b169204342da807111ae10d406380a3130624bc5308bc680e3002c57a8d3911a6119428c8bd480c32e2c9d08601147a235446c8d3910720bbc63f83ef036640445ea403b800a031405786b702ca2eec36580911a5611ec12f8c9c805b003401887c1000a21dc019804f00c200b40068005009e027c5ed40318f820034005800507e200c457a8b8b147a230401d86ad0c0642646c888d51e124a5406984351a72164c03381cb277230ec4e68973190a3eea01dc8c1006200345c580050076235435b80cd17760b34379825902c900ee5a4800b15ea001469c812b08ca2eec04e88e903ce3cac5ea40318f82003443b8031007628f45c586ad0c06364446a82ef181e42647848ac701a6164c62c80dd215a0d7c5a4403b806200340578b8b21323644067841b047100c6002800d009e0184460802d80762f6a006c031176a0034016827500e2365446a8bc700fb1acc3588757081e0afc10081ff115a182c33f91aa80e300c4006802d04ea00f445d8bc7001628f45da841511aa1acc3588071173a2bd45ea8b491bf633b43384071976a235435986b10eae103c15f8201038900c6006802d04ea00c46ca8071015e01aa038cd950c2e235451e88d703362f1c964840f0eae0afc10088ad00e21c5c1a7809480e328f446a8d9517761aec9c8806d91aa235c0cd86170016103c18a87571c26031c15f8677136e002429084d680d7053c5e3403183561f0400688770066007a006c8b9005a00340188d95178e0e247094031978e00b446088d511ae066c13a803111ae106c00280cd1ea60b3474987eb04b21a540b2400d805a00346ca806b178e235470986a70c9e2eea035cd950c7200b430b827511aa28f45e3806991ae066c3ab840f25920afc0e58615040222b2006c02d04ea001400688d7178e235435980318d620c54261862d0c9e4062016c11f010600b401e8bd4805b00b404187c1006200ce5ce80c317b500c60418005005a1fb44608b4917b6119405588e9177620fc3278d13172e0be2016c08317aa007e002800b009e0adc0608181051201ec20980fb27e50036060818105123d4c066400b801a002c0a2801f041601ac3c5811501d9007e005801f030600cc016800b006203b40368205037500c6005800d028a0d0400f822102522ed40dd88bd024e08bc09e8c8500e100b6005801f044200340a28129005a03b41a08069041e36142d68031024e07bc038c183027a08bc9418db3196a433479c84a28063002c0068145068208840948639006222e40c1813d045e4a0c0558bb28063060c5da813d045e4a0c65984a300621c744ab4069801600b4076800d003e088407e81451006201403481ef045d01a6005800d028a0d040d8800507e23b1c8668298805b002c00f8183005a00ce019812722fa04140dd402d84ea0034005801f044203f40c18145025200145da813d045e4a0c65980f111d232140dd883f005a00cc09381f11b6632d414e866107c605244c18c6112f6431c2ea81e9215e3e2c2514033801601f2016c7ed01c644846898715237203ac8e3401f80d2002e0068129005a059c005877b04f200cc00f82bd043a23543c59258803f00cc13c800b02ce00348b88e3e8017059c016801f0e2e04a401981f904f2002c14b807122e232c459f83bb11aa035435988d7083610d40e580a512f6036c5c4830101f22c2206dc167006609e4038917103f22cfc1dd88d50d6632c414b80d511ae10d40e5897b018e31844c180a5014600b4005801f0e2e04a406d80f9a3120d046c285ad035a128c0f481af0dc6190206dc8d7086a0eec53088ad217e26b47008d0280e300cc0b3802d22e22e0a019c033005a007c00287ed034a07e403880db05560b1407c8cb1116e059c016803301b6182c40488070fe22e5418b819681f303e4172c1eb05ed0aae006803300e222dc69c40db916e2e9a038c1f9034a20243f68167006600b44718279055632c437082e5058a13d4473807110922b1c06d42e582ce0aac37081f9034a20043f042ab83f2069440087ed02ce00cc016801f0e2e04a45cd8b41058a0eec5858b4125060d042328bb2851b2e6c37087e083f322fc01941a582ce09e414b40719012201c1488b83172a2cfc232928318fa36cc0468c94806701c45c58167006645c2038c01f000a03e433181a500e218dc2778288834b007c33180f900d600cc31b84c311ae106c182821703f1037e10082be80d7003406f88f4806700b415582f3051a0a440d2800b052e01ac3f888071012236401982f317150696179828d05ca202452c802d05223e7c5c58b9d27421bac30081a4851b0bcc1468005061616040b382970fe220245c586ad005a002c46c829100650a5e0068129052d0bce155828d003e003462487bd05ca1fc45e982e108090b960068bd485570a343f6802d001a001403682f301b20bf417282ab0eda033c26184e52646) (ReplayFast.packedGroup 6 0x3ca035c8e9197627d201fc1ff134900c600380150292180c005816301fa06c4113822b20ce034c058803e802b002445b8009000e00c40a2813d002a06540308d16802b001c09e80090062051407e800b02c606c400288bf117a060c117812713ba04341af836111d231ec6da88a91156190c76e80150a4a12a43aa4031801222dc0038031001204f40358097024d01ae45e800880c322fc11740318012001c01881950016058c0d88bb5117a04f40938db300c203b403588bf030608bc0db8cb9021a45a44ee8c85026a21341b09043194101ae5da88bf04790186005800702c6002401888bd024e0f4c5da813d032a06c413a88bf030608bc11e8cb9021a27741cd8215109a0d7c1b0813520863bca018c00b000e058c01e813d003e002445f88bd03060a2c09340098376001e00388b70011009e7a980810d35008e05b9106801300240d54015917e1fb4071908b02f2003605a8023190e15bc0814009804e020c00688d708121bf40cd80090d621ab421a8b95171a004608580a28013009c041800d11ae1bf40cd840910ee002400a871700221afc21a80a5014627444c389c500d601b40b08075001600c40308e3121b64dfc0a0406d80d6009c041800b000e003420486fd11ae005438b80110d7e066c00283f1001210d40518ae100a201b458e8bd1174e2f8c71e8eb3010a44448bd84c3040209c487780bf05c501b604188d7086a1bf435f819b0812001c03680759792057c5cd406d8a42235c21a80a3138a02944df800b00a2001420d861900da1ce4718819f0986133413390ef0abe143c074406d80162bdc58a8b9f036645bc233833711d2128c7f7812f02620b5c13e406b917a001a030c00b000a0fc4a5d80310e721f5c62081ff19b500c657b8b1500ee2de200ac00b00122b840138083000e003446b86fd040609243cd819f117e0ea2004c0270106001c00688d70dfa066c204827500121c5c008801502c222f401880cb086a099c5e48b9b197221340d94031815e03da00ac0270016001c00686fd0106235c13a80090e2e004435f819b0a4222f445f8415086a016400a8bd117c61ce401840158106235c37e819b08121afc21a80c71306028c005826708ca321400a8af31792051c0c940158016067c53092d48013066c0418409040609243cd917b0e720bac96480a3057e271400481ff0abd0036013808310ee002c03088d50812235c0cd800d0d6201b40358435014601a458e8bd115fe2e045d38be31c7a182c8bd84c72222086c49b899f002901ae03580270106018446a800d0d62235c0cd841b0812001c327862d098638f445f82a3042e10d43ae80a302162f22036c06b001a009c041800b00c2235c20d8051000e041c45e84c3117e38f415194430519003601380830016018446b841b11aa001c45f83ed0472033c45e800d036e01ae00380270106002c03088d7083622fc1f68239117a033c78282b900522f8a030c027010621dc003800b04ea018445e88d708121bf445f86b30d62105421a80a300d22f4457f8b53174e01f46fd867080d3042c0618b9e80c3001c3cf8617004e020c00280610e2e085445f88bd001e235c88488d5086a102468585911c7a078c36586970d36407c0a6877900cb05ec13085710025018613a80270106001c45e88bf081201945e8806117c50196041840900523e14030c8d51c621ce42c8806c80532d2c5de8cb5173d009e43b80070f82009c02d8029172a030c056405b800a015e0278184804f001400388532986002c01388bf07da018400583ed000a1f8c68982e9048a024c2b68282805b214c32f826b1cce311a013c01f000e22f43e08877001609d445f8041082a0a3401382ad018628445a08b6f1a96119402b808d00ca2614454835f06c226a4114818e804f026c01d811705262954290917908ce3d0a00fc005003e016a006c00b081200340d48af319f62c42006c00b15ee2e7c5a5810d03f5001e0038bb5001a009c01680831b2a22ec98088d508361ab45c582a3042e3ed2016c027000e2ed43e0802d03ba00a413f402d804e001c5da800d0c2e28f401688d511ae1ac4359841b0096085c5e3800b086a031c4db8dbb0a42259a025c8bb054500b65e3802710022f52013c007007a020c006800b117636541f6806a800f00b40418d95000e2f1c98088d5033628f420787552592029405189c517b64d643d892b900964dfc2348467188201d45ee4007800e00b46ca8083178e235446b87570d621acc21a802701462f6c025c10b17a5001e5ed8091001a001c034804b047501a60168068812300b40038069005a020c003800b178e235446b8d950e2e070c6a6801080d3020c46a81d91715001e002802d1b2a020c006800b07e2185c46a88d7033628f421a8bc70eaa1d5c0a792c9012a01a426183ed018e055c38b82b3071e26dc03685210436135c0038273095901a631c88d7086a002c0cd86170eaa384c0a792c9012a01a4261865107da029431a838f12ca033c0488aff07722e02048c00b153e2bd45bb8047023101c60e180e4805b06ac3e0802d012200140278070812300a45c5407197b600b404f819c805b21dc00287c1001a00b4019805a80c3205c160405b818206041448417082635bc15183a1048100b6002800d030a193c16c8e07118209bc840862d005a473416790b50462))) (q (q (ReplayFast.packedGroup 6 0x8e2023c0090056008409e8049000e002401980210056002c0b18149045e060c00288bd024e08f40868c4304fa003c05c4033801204f400581630362001c01081d5026a00ac0c18223007608bc0a28d77190a00bc33088bd024e04344ee9043006d00ae45f80218376002600481ab000e0eb4005826515c100260158021008e002403f8be3172a45d45f44009808e0084015800b000e0024508874510ee28ec0148b950d5a235478487ed21d500a601480331719011e010802b0016001c0048a110e8a075403e81bf147601fc57f8b1d17d22e041a089c701aa33b4023828703fa031c4c1822c80ff28ec0058a1100fe00a45ee407d917e00ea014c10b04ee33446a040218056002c0038009142222f40148aff17c62e9c0428b951d662b1c0438be9263237ac54b8ab9083601f40ed86651e3a128c0678341061a008458e4087805202145ca8ac70012001c45e8eb3174e00ac5f1800b15fe28443c988bf19822d4c017940f021a09f42da8a7d0dde411423089e713c622a401b8c4319a212c418c87d0810b00a40158be300162bfc00380091422185c0ea88bf0076247c5f481bf0e2e33b46f58d51024a342a022cbdd171a2d2c9488d770676439a014c0090056001c02281ab000e22f40058a1110ee1e4c45f80290e2e017c97e80771b660214563916f00f902160058aeb167e3fcc6e889dd1972310c4558081907e093499b407780162bb45a0802f08ca300a02fc00b15ee2e7c5a59291021a00bc4748c43063227d2014c00b142200a497e805f173252445c386eb0dd22b1c03e405fa5fa002c0038a11000a2a7c84783bf0d86171402f80030836235c46c86bd19a1017e3c980d9058a312c3f681871f0e235a022c8bf035600ee00580050f260134558816907da0a2403d80fb047100ae0058007001228443a2800507e21f0445e802b15fe2e9c022860b147600ec5ca86ad1b2245c484c8f09086a1fb441c80d30986028c62c8c3b13f632244e283911f7500ee45e8ba700162bfc00281d5117e017c5c08b53163a011c879810d026e00ec067830d05ca20741444045800e002445e802b174e002c57f8a11000a015c02288bf123e2fa45ca8eb316a6503c676802f0e2e2b1c054810d014616d40da402b800e002445e87c1000a003403b807f005608343c9830310a622fc0be8fc5011214cc3bc407f8016284451d807e80ef001c004800d117a002c50888bf147601dc0c8807f99da034203bc8bf000a1e4c409818505ba03ec172400d917a002c0028057008a22fc00683ed00da01dc0e0828900f605cc013407780162844757928319da090c8618a9f14620794070400d917e0b1440e907f051205cc7a9800c808b001400588bf00be0fb40368045046a03ec1864045a0fe0b7403d87710089017e0b687ed058900ce3568d9122e204447844009801206aa008c56b0d2d0026019800900222f6c087861702b500ce0088bdb11861f0400888770066001c4098005216a017c0d3828880230024003807700222f6a03ec5c50d86334446a88d70d7e3e1a017c00b03b6118c017807d093d004631c8877000e002c00888c100ea28445e992fd27722d24642807f25fa342454f81e70ffe28c203fcc03197a00bc03ec41b019e0c32008c0070e8a1ab43018d9122e23f541778ac71e12164c0088c5880ef002c00288c100ae01ae6c8841b247a0c32004cb8b00d6230c5ed838f000a001c026806b0012002c03b8ffd15ea2c4c5e98b9d16ee4bf46d9804700fa212c37488e680fb002c508808b07c617144c6895f04ae01f404680e719a2126c46b407d892a126446c813b0332039a03bc07517a62eec95f908f25fa0efc54f81e71afe3d7476c407580162bd2035c009000e002c00288c1171601341f6806d00de01ac5ed406f8c9e0b640c4406d80f2084c141406b800a001c026800b14223e7c5dd8a9f0db62bd49dc8b1317a6079c09992fd1461013606c87ab04aa1dbc414803f81f60a92018c6a71ab1002600487c110ee0014019805680132e2c003881306060014460826f0576061432782d90c6201cc1098188800f001c45b8008802b180c0964007800e03f400283f1027a00c40ca92fd002a0514108825103be094c8038d1b0a0e00fa00ac00701fa00540a48031032a34640d8887700d603b4026806d00ea028a036c06d000e04f4018819525fa26542e288e711d21ba4037822e80eb002c0038009002a05240b183d3117a049c03090c680db001c004813d1b66062a035c009000e04f400a81490016058c018819525fa03f468c821f07a606c400283f104ea018464288eb01ae01ac2e2899b01460784043406b8362076c0de89e500fd00c600380150292002c0b1813d01fa06c40358145250601b438b807514aa180c90f82ed0b8a1b0c0188521025a098a03ac0070016058c07e801502920f4c03581bb00da1c5c09e8145250606c401180ed068222f4093822522de36cc2e289d900ea02c46c290c90d8a30b4131407583c243142524023800a04f4030802311d61b2c0b2406d800e04f400a81490016058c035814507a606c409f82470376018494190c3153e1b0c47484a3067e2204089406b800e01ac002804f03761f0443b813d0186062a035c877000a1f0400380150292002c0b183d3027a04fc123818d153e06040dd806b08ae104c14482350ade) (ReplayFast.packedGroup 6 0x235c35f86c1086a22f450880a3006a0b54003826702a611943c188e9179200dc5cd402580b6020c0058009004621dc13a80070a4222fc20a86fd11ae066c508802500561c5c01786bf086a019c051805913da27c43c8803f17c62d4c75987391dca14ec15f81c8807f002c508826708ca32cc4748c85007e051c37682db0b8900fe57b8aed006f36cc4ca402f801610545758b95171a2e0c7f98b3f25fa36cc4ee8e19190a022c1af87c28057002c20a8a1111ae09241d4820304964f2465a8db3021a10d45c38ebd0b6a2b52012c8bd0011008e011802b004a00bc37e4031800e002c579878315d100be00488bd005d009601580230dfa002c00488bf008222f41568293004a11940188ae48057008c43b8009000e002c35986b1005622f40178083006a105446b84351422028c03482d4806b22fc004402f90ee002400387c1117e0104061828d0f062dba015c6a70012001c3bd8005117a22fc01280290cbe17e413580bb0b2e02dc12e885d0afe19ac4479447007e01ea014c1f31789009600488bf00820ab40f94023803e1bf400580050012007c45f84150106185c003802300a6235c20d819b086a0074508817902e6061438b886d0b0201ec1a582c904ba0192011c009042a061200ecf530826321c34d4009837600140118bb5000e002c00e81ed007a22ec0048b8b20d2000a004c01d000e002c01181ed11760a3c5da80090ef600847fe830d1776106c631401d80462ed400480d9005e00745c586030d5a364420d8024803b001c0478009003a05da012cc39047d008e0dd8009000e008c01281ed1716036401486030d5a00ac6c888d508364c64188942a8057001c3bd80051c4230e4152402980460094004800703da023c014800501b2002c0158289006e0a92015c0070ef613ac17a4029923e009601180090e8a001c43b802f051e2e2c01586030d5a00cc5ed862311b2009421b80288067001c3bd800b000a0b84409908d00aa42d43b4834d051201ec07a804302de09b4009841308fa0fb2015c02f004600cc02d8005000e2e2c147800911b2235420d87ed00aa00ac003877b0016001406780ff0c52170c7a44033800a001c5c5828f00121adc5dd804f004e00cc11f82e70b8605cc0bd882900a900ce0058051000e1dec00282890066209c9d780f500aa1ca419740278016001407f8027046200ca017c0230012002c0178b8b0c061ab401a8623019e41a41864035800e1dec0808008805f0024011802f01b2002c0028035047e00de07f8026806b001406c80070ef608d46254033800e1dec0028237046a00d2017c02300120364003877b171600bc46c841b047e44543b5402f80464fc2015c2e7047e05ec10991e680470024003801d0046023c0bb81ec80470024003877b000a013414784ed0c6a008607d882905a1007600480070ef6002c00282dd046a03ec186810103da3f1c1474009800e23d40dd8009171600745da803d0d5a1bf200ec1bb00462f6c00380091716061447a8ee3002a2b34005808322e2070c5ce860115a628440aa40158016284400380050f82013c3568c0f1e1236448b880150b261d341778c588013001c47a8009176a00f4041890d203100260038acd11ea002c0028009010600745ce802b004217e432f88d708362bd45ed8b491f3e0a2c3659347004d00ae0038acd11ea001490480af056a0024041801d039e235c20d823901f601ec2c086fd03360a9c05b8093173a170c848817f00222f6c5e386cb0e1e36cc4f585a51a963b62011c00b03ad00760048007159a482447a877b000a194400e80210bf20b6428480a703ea01e41528093000a0b0c11b8259039900865e38a3d17b62f4c5dd8f9f25fa45e46a58a068013001c566920911ea0024461800711ea4824566801d815e073c0c24009800a0adc4608009059e09640e6903b0511002632881c6800f002445b81bb003a00245da800700160084011830d019e42645c54023801200745da841b1b222e2a010c8bb001100760108005001200bc45d800b006e00cc5da800700460c3402380fb01b205dc0158483090223c437f8049003a1c3428d94bd082e01ec27785eb062630f447c404981f601cc049817f20c900ae0178037000a002445d8033000e002c011804700ea2ed420a8a3b1422036418680fb0822104ca1c8159173a182c9058dfb17aa295c36f8ced014a1b0c184802b0cd601ec27783130fda2a5c5e9402b9bfe01ca011c41b11ae1fb40f54021801200bc45d800b006e00cc20a8bb50536284451d8ced01aa008c0e589730042307c0154037800a0024003804d008e24340198036808f001400380091176002c1f6806d176a0c3415180fb01ea011c2e188ff0191011e5da841108260b4c064809902fd00de0038005051213bc84682b2806722e4004402f8012001c0058005007a00bc01988bb061a03ec14a82dd20fe01ec10982c700da0c1c150804a80670a2411a8294805f09a4004402b80122ed4005924f0179008e0048bb50016105406a8a3b19da28440e589730042028c0038b41173200bc35381e70bb63cd2010c00b000a0fc45768af10d4e0172004c0070016001400481b102c604f401980210056060c1118047028a35dc117802f11d2345c642883f032a198489c88bd024e08f403189dd0046070401b83ed051201ec253829f01de)) (q (ReplayFast.packedGroup 5 0x1a5a008c005125a1eb4008817b0039004e00b879f0ae2004c1a4826102460aa44648219097618d2008c28911d61b2c008832e804f0014012891b1652006c5a7801f12da2bea012c005000e05c45da803d049e243485c4023803e45f457d401f917a005a00dc8bf002d006612788d4802f00145eb40158512104c0b980ff055e01ea006cc7b15f5002e327807080130014524400782ea0016002800b000e1dec004800d002a0514105878b0f1203b409a827b01b2096c00c85a1054a138414480230412006a00ac0250016002400a800d027a058c003877b117a049c01a8183045e00ec00b4015801a04f4004806103ee00540068009000e074c07e8783026a22fc0c18061027a002c0b1877b042a22f40938017844a0434474808118850056004800d117e22f411e400d800e1dec00f8029002a2ed400640158d5a047446a400d8016005c5708009003e00545088029004e001c00288bd0056192c8b7800d0c022b4c01a804500062b5420d8fce8057005400b800728921972014c015004e005c30d8006802b002445b80290056002c01a801f00d600a4003801702ba002c01a8e590056002400f8877030a005438b8a11004e001445e80030836017c56388d725fa1ffc0d980768057009c00b81a1000d00a6014801f211a00141448035004e005c00580028053007c00b8032804f007c00b8009000e1dec005800503aa3e345588021051208e401a83ec803f005c0038709003e2ed4486803d0051007e00b80070012378c00f8083004e081c46b86fd033622f41488035029610d45cd8bc925fa06ca013c017000e1a0c384800b00a200243bd8005006a0fb4013865f0bf2041c2cb84e905120a0c11c80fb012607440534027804e005c00f8029800e1bf43538bb90f0a2c3a013c017003e020c0038de30d061c2400488bd117e06dc46b841b054635bc7c28e8d0f0a475a00fc017000e378c6b387090012002c45e801f040e2b8400a81090f0a1e6c9568d72803f005c00387090d0600240058051000a007c0168184802f005c012c8b70011008e00280d900120b1412d85a1054a0814003877b04660b7a00cc00501b20024162825b0b420a9400581d500a60c3a00bc1ab001222dc00c8009000e1dec06c8c4b000a0b1441382a5009a002c07f8235060605a400b927523cd005e002801900120b143f6801711aa036441382a50606013413a88bd005600bc8b880268033002445b8023004a006404186fd11ae1ab4359843514522e540d18b8c803300940048023008222fc45e87c110ee002c061841500322bb46d780150051009600580090046001c02d8083004a048401883d30dfa) (ReplayFast.packedGroup 4 0xb88b70356004c4868005002e1eb400f8afb00021b840a14001800a001c00580130002005c3c9816900120b2c00d800d049e0044050800f02d637140014011800a001c006824f002100360048017001a0002004c007000a000400b879302d2004c005908d00f6006c0048019049e235c85e841b165205cc00a800f23ce26c417840198026000400b8813060604e2004c007000a000400b801300720bf459490bd0fda04e4127400180022434002801b169e002401187ac8003001c002800b15b600243568001003100260028007050a2ed40058017003e2bec00d892d0012214c0278b29003a0ac497f87e4803b001c0028b29084616e41ff4009800a001c56d88f71746002437e800680131afc3608009000e00746a580a2803b00143d680371f11004685e8b288017004c48680050016005c3c98169002601bc57d80110f5a006c8be8b4e8023002c00b879302d2004c558807b00422ed400d801107f60bda009c281002d004600b800b03aa003602b80b28017002c45b80168017001400d892d00161eb400f800c8017001c0028185004e009447b8017009e22fc0058ba302a22cd4029801116320fb43c382b88023005c45f8151001e44240098011016e0534278901f0b92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469668 : (runProg 6 (evenMask 217) (s2469668,get4 s2469668 0) p2469668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  intro h32 h44 h51 h58 h59 h61 h110 h122 h123 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469668 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z800 1),Z3854,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2067 57)⟩,⟨⟨(R u7 Z287 7),Z2869,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z964,Z3965,Z964,Z964⟩,Z1575,Z2283⟩,⟨⟨Z472,Z3257,Z472,Z472⟩,⟨(R u70 Z1100 70),Z4032,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1769 u51 51),Z2418⟩,⟨⟨(R Z630 u69 69),Z3489,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1309,Z4112,Z1309,Z1309⟩,Z1905,Z2660⟩⟩,⟨⟨⟨Z35,Z2787,Z35,Z35⟩,⟨Z856,Z3911,Z856,Z856⟩,(R u32 Z1484 32),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨Z315,Z2904,Z315,Z315⟩,⟨Z995,Z3981,Z995,Z995⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z506,(R u128 (R Z3316 u96 96) 128),Z506,Z506⟩,⟨(R u71 Z1144 71),Z4049,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z667 70),Z3550,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u123 Z1355 123),Z4128,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u70 Z1950 70),Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2808,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z889,Z3929,Z889,Z889⟩,Z1513,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z383 1),(R u123 (R u121 Z3041 121) 123),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1034,Z3999,Z1034,Z1034⟩,(R (R Z1687 u105 105) u113 113),Z2348⟩,⟨⟨Z556,Z3372,Z556,Z556⟩,⟨(R u32 Z1181 32),Z4067,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1837,(R u57 Z2506 57)⟩,⟨⟨(R Z709 u143 143),Z3645,(R Z709 u143 143),(R Z709 u143 143)⟩,⟨Z1385,Z4144,Z1385,Z1385⟩,(R u71 Z1994 71),Z2700⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2840,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z931,Z3946,Z931,Z931⟩,(R u32 Z1539 32),Z2261⟩,⟨⟨Z440,(R (R (R Z3209 u110 110) u122 122) u125 125),Z440,Z440⟩,⟨(R u6 Z1065 6),Z4015,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1722,Z2394⟩,⟨⟨Z599,Z3420,Z599,Z599⟩,⟨(R u57 Z1232 57),(R Z4084 u51 51),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1875 u5 5),Z2580⟩,⟨⟨(R u32 Z751 32),Z3749,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1415,Z4160,Z1415,Z1415⟩,Z2025,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2768,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z808 1),Z3897,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1456,Z2075⟩,⟨⟨(R u7 Z297 7),(R (R Z2883 u64 64) u184 184),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z977 u148 148),Z3969,(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1581 u96 96),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z480,(R u128 Z3295 128),Z480,Z480⟩,⟨Z1110,Z4037,Z1110,Z1110⟩,Z1774,Z2422⟩,⟨⟨(R u6 Z635 6),Z3500,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4116,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1915 6),Z2664⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2792,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3917,Z866,Z866⟩,Z1488,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2927 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1000,Z3985,Z1000,Z1000⟩,(R u1 Z1644 1),Z2333⟩,⟨⟨Z527,Z3320,Z527,Z527⟩,⟨(R u71 Z1152 71),Z4054,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1812,(R u128 Z2467 128)⟩,⟨⟨(R Z682 u110 110),Z3598,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R u123 Z1368 123),Z4132,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u7 Z1965 7),Z2685⟩⟩,⟨⟨⟨Z162,Z2815,Z162,Z162⟩,⟨Z896,Z3933,Z896,Z896⟩,Z1525,(R u123 Z2202 123)⟩,⟨⟨(R u65 Z399 65),(R u128 (R u123 Z3084 123) 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,(R Z4003 u51 51),Z1041,Z1041⟩,Z1698,Z2355⟩,⟨⟨Z568,Z3378,Z568,Z568⟩,⟨Z1196,(R Z4071 u51 51),Z1196,Z1196⟩,Z1846,Z2548⟩,⟨⟨(R u71 Z721 71),Z3665,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1389,Z4148,Z1389,Z1389⟩,(R u71 Z2002 71),Z2706⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2845,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z939,Z3950,Z939,Z939⟩,(R u32 Z1544 32),Z2265⟩,⟨⟨Z448,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z448,Z448⟩,⟨(R u6 Z1073 6),Z4020,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1730,Z2399⟩,⟨⟨Z607,Z3427,Z607,Z607⟩,⟨Z1269,Z4088,Z1269,Z1269⟩,Z1881,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z761,Z3754,Z761,Z761⟩,⟨(R Z1423 u96 96),Z4164,(R Z1423 u96 96),(R Z1423 u96 96)⟩,Z2035,(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2777,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z3903,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2081 57)⟩,⟨⟨(R u71 Z303 71),(R u128 Z2890 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z981,Z3973,Z981,Z981⟩,(R Z1585 u96 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z490,(R u128 Z3302 128),Z490,Z490⟩,⟨(R u7 Z1120 7),Z4041,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1780,Z2431⟩,⟨⟨(R u6 Z644 6),Z3517,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1328,Z4120,Z1328,Z1328⟩,(R u6 Z1923 6),(R Z2670 u51 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2797,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3921,Z873,Z873⟩,(R u32 Z1493 32),(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u123 (R u121 Z3027 121) 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1004,Z3991,Z1004,Z1004⟩,(R u1 Z1653 1),Z2337⟩,⟨⟨Z538,Z3324,Z538,Z538⟩,⟨Z1158,Z4058,Z1158,Z1158⟩,(R (R Z1825 u44 44) u164 164),(R u128 Z2478 128)⟩,⟨⟨(R u7 Z694 7),Z3613,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1377,Z4136,Z1377,Z1377⟩,(R u7 Z1973 7),Z2690⟩⟩,⟨⟨⟨Z188,(R Z2832 u51 51),Z188,Z188⟩,⟨Z903,Z3937,Z903,Z903⟩,(R Z1530 u96 96),Z2251⟩,⟨⟨Z424,Z3158,Z424,Z424⟩,⟨(R Z1051 u69 69),Z4007,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1705,Z2385⟩,⟨⟨Z576,Z3385,Z576,Z576⟩,⟨(R Z1214 u96 96),Z4075,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1850,Z2557⟩,⟨⟨(R u71 Z729 71),Z3690,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u32 Z1393 32),Z4152,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2011,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2854,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z949,Z3957,Z949,Z949⟩,Z1549,Z2270⟩,⟨⟨Z454,(R u128 (R u123 Z3242 123) 128),Z454,Z454⟩,⟨(R Z1079 u150 150),Z4024,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1741,Z2408⟩,⟨⟨Z613,Z3445,Z613,Z613⟩,⟨Z1286,Z4104,Z1286,Z1286⟩,Z1889,(R u123 Z2625 123)⟩,⟨⟨(R Z786 u96 96),Z3800,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1428,Z2045,Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z847,Z3907,Z847,Z847⟩,(R (R Z1480 u89 89) u125 125),Z2122⟩,⟨⟨(R u71 Z311 71),(R u128 Z2899 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z986,Z3977,Z986,Z986⟩,(R u32 Z1595 32),(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z500,(R u128 (R Z3312 u96 96) 128),Z500,Z500⟩,⟨(R u7 Z1129 7),Z4045,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1795,Z2437⟩,⟨⟨(R u6 Z651 6),Z3524,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4124,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u70 Z1938 70),Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2803,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,Z3925,Z880,Z880⟩,Z1499,Z2170⟩,⟨⟨(R u1 Z376 1),(R u123 (R u121 Z3037 121) 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1022,Z3995,Z1022,Z1022⟩,(R Z1661 u161 161),Z2342⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3328,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u32 Z1172 32),Z4062,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1829,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z701 7),Z3639,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1381 32),Z4140,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u7 Z1978 7),Z2695⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2836,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3942,Z925,Z925⟩,(R u32 Z1535 32),Z2256⟩,⟨⟨Z431,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z431,Z431⟩,⟨(R Z1056 u69 69),Z4011,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1716,Z2389⟩,⟨⟨Z580,Z3412,Z580,Z580⟩,⟨(R u57 Z1225 57),Z4080,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1863,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z739,Z3742,Z739,Z739⟩,⟨Z1404,(R Z4156 u51 51),Z1404,Z1404⟩,Z2017,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2860,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z954,Z3961,Z954,Z954⟩,Z1560,Z2276⟩,⟨⟨Z463,(R u128 Z3246 128),Z463,Z463⟩,⟨(R u70 Z1093 70),Z4028,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,Z2412⟩,⟨⟨Z622,Z3471,Z622,Z622⟩,⟨(R (R Z1294 u58 58) u154 154),Z4108,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R Z1900 u69 69),(R Z2643 u113 113)⟩,⟨⟨(R Z791 u96 96),Z3820,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1436,Z2054,Z2759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2765,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z802 1),Z3866,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2070 57)⟩,⟨⟨(R u7 Z293 7),Z2875,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z973 u148 148),Z3966,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1576,Z2285⟩,⟨⟨Z474,(R u128 Z3291 128),Z474,Z474⟩,⟨(R u70 Z1102 70),Z4033,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1771 u51 51),Z2419⟩,⟨⟨(R Z631 u69 69),Z3491,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1312,Z4113,Z1312,Z1312⟩,(R u6 Z1909 6),Z2661⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2788,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z3912,Z858,Z858⟩,(R u32 Z1485 32),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z2905 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z996,Z3982,Z996,Z996⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2330⟩,⟨⟨Z521,Z3317,Z521,Z521⟩,⟨(R u71 Z1146 71),Z4051,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1800,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z670 70),Z3553,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u123 Z1357 123),Z4129,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R Z1952 u110 110),Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z892,Z3930,Z892,Z892⟩,Z1514,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z386 1),(R u123 Z3050 123),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1035,Z4000,Z1035,Z1035⟩,Z1693,Z2351⟩,⟨⟨Z564,Z3373,Z564,Z564⟩,⟨Z1186,Z4068,Z1186,Z1186⟩,Z1839,(R Z2511 u51 51)⟩,⟨⟨(R u71 Z714 71),Z3651,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u32 Z1386 32),Z4145,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u71 Z1997 71),Z2701⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2841,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z933,Z3947,Z933,Z933⟩,(R u32 Z1540 32),Z2262⟩,⟨⟨Z442,Z3211,Z442,Z442⟩,⟨(R u6 Z1067 6),Z4016,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1724,Z2395⟩,⟨⟨(R Z601 u5 5),Z3422,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z4085,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1876 u5 5),Z2583⟩,⟨⟨Z752,Z3750,Z752,Z752⟩,⟨Z1416,Z4161,Z1416,Z1416⟩,Z2028,(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2770,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z809 1),Z3900,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1457,(R u57 Z2076 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z2884 u64 64) u184 184),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z978,Z3970,Z978,Z978⟩,(R Z1582 u96 96),(R Z2298 u173 173)⟩,⟨⟨Z481,(R u128 Z3296 128),Z481,Z481⟩,⟨(R u7 Z1113 7),Z4038,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1775,Z2424⟩,⟨⟨(R u6 Z638 6),Z3501,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4117 u51 51),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1918 6),Z2665⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2793,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3918,Z868,Z868⟩,Z1490,Z2158⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1001,Z3986,Z1001,Z1001⟩,(R u1 Z1647 1),Z2334⟩,⟨⟨Z528,Z3321,Z528,Z528⟩,⟨(R u71 Z1153 71),Z4055,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1820 u44 44) u164 164),Z2468⟩,⟨⟨Z686,Z3599,Z686,Z686⟩,⟨(R Z1369 u89 89),Z4133,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u7 Z1967 7),Z2686⟩⟩,⟨⟨⟨Z163,Z2820,Z163,Z163⟩,⟨Z897,Z3934,Z897,Z897⟩,Z1526,(R u123 Z2215 123)⟩,⟨⟨(R u65 Z405 65),(R u128 (R u123 Z3085 123) 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,(R Z4004 u51 51),Z1043,Z1043⟩,Z1699,Z2382⟩,⟨⟨Z569,Z3380,Z569,Z569⟩,⟨Z1202,Z4072,Z1202,Z1202⟩,Z1847,Z2551⟩,⟨⟨(R u71 Z723 71),Z3668,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1390,Z4149,Z1390,Z1390⟩,(R u71 Z2003 71),Z2707⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2846,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z945,Z3952,Z945,Z945⟩,Z1545,Z2266⟩,⟨⟨Z450,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z450,Z450⟩,⟨(R u6 Z1074 6),Z4021,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,Z2401⟩,⟨⟨Z609,Z3430,Z609,Z609⟩,⟨Z1274,Z4089,Z1274,Z1274⟩,Z1883,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z769,Z3756,Z769,Z769⟩,⟨(R Z1424 u96 96),Z4165,(R Z1424 u96 96),(R Z1424 u96 96)⟩,Z2039,(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z3904,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2083 57)⟩,⟨⟨(R u71 Z308 71),Z2892,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z982,Z3974,Z982,Z982⟩,Z1586,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z493,(R u128 Z3304 128),Z493,Z493⟩,⟨(R u7 Z1124 7),(R Z4042 u51 51),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1784,Z2433⟩,⟨⟨(R u6 Z647 6),Z3519,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1334,Z4121,Z1334,Z1334⟩,(R u6 Z1924 6),Z2674⟩⟩,⟨⟨⟨Z88,Z2800,Z88,Z88⟩,⟨Z875,Z3922,Z875,Z875⟩,(R u32 Z1494 32),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z368,(R u123 (R u121 Z3028 121) 123),Z368,Z368⟩,⟨Z1008,Z3992,Z1008,Z1008⟩,(R u1 Z1655 1),Z2339⟩,⟨⟨Z539,Z3325,Z539,Z539⟩,⟨Z1163,Z4059,Z1163,Z1163⟩,Z1826,(R u128 Z2480 128)⟩,⟨⟨(R u7 Z695 7),Z3632,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1378,Z4137,Z1378,Z1378⟩,(R u7 Z1974 7),Z2692⟩⟩,⟨⟨⟨Z189,Z2833,Z189,Z189⟩,⟨Z909,Z3938,Z909,Z909⟩,(R Z1531 u96 96),Z2252⟩,⟨⟨Z425,Z3178,Z425,Z425⟩,⟨(R Z1053 u69 69),Z4008,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1707,Z2386⟩,⟨⟨Z577,Z3386,Z577,Z577⟩,⟨(R Z1215 u96 96),Z4076,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1851,Z2560⟩,⟨⟨(R u71 Z730 71),Z3691,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u32 Z1394 32),(R Z4153 u51 51),(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2013,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2856,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z950,Z3958,Z950,Z950⟩,Z1550,Z2272⟩,⟨⟨Z457,(R u128 (R u123 Z3243 123) 128),Z457,Z457⟩,⟨(R u70 Z1086 70),Z4025,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1742,Z2409⟩,⟨⟨Z616,Z3446,Z616,Z616⟩,⟨(R (R Z1291 u58 58) u154 154),Z4105,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1890,(R u123 Z2629 123)⟩,⟨⟨Z787,Z3816,Z787,Z787⟩,Z1429,Z2048,Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,Z3908,Z849,Z849⟩,Z1481,Z2124⟩,⟨⟨(R u71 Z312 71),(R u128 Z2900 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z987,Z3978,Z987,Z987⟩,(R u32 Z1601 32),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z501,(R u128 (R Z3313 u96 96) 128),Z501,Z501⟩,⟨(R u7 Z1130 7),Z4046,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1796,Z2439⟩,⟨⟨(R u6 Z653 6),Z3545,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4125,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u70 Z1941 70),Z2678⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2804,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z3926,Z882,Z882⟩,Z1500,Z2183⟩,⟨⟨(R u1 Z377 1),(R u123 (R u121 Z3038 121) 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1025 u5 5),Z3996,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1670 65),Z2343⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3351,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u32 Z1174 32),Z4063,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1830,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z703 7),Z3641,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u32 Z1382 32),(R Z4141 u51 51),(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R Z1979 u167 167),Z2697⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2837,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z926,Z3943,Z926,Z926⟩,(R u32 Z1536 32),Z2257⟩,⟨⟨Z433,(R (R (R Z3182 u61 61) u64 64) u190 190),Z433,Z433⟩,⟨Z1057,Z4012,Z1057,Z1057⟩,Z1718,Z2390⟩,⟨⟨Z581,Z3413,Z581,Z581⟩,⟨(R u57 Z1226 57),Z4081,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1866,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u32 Z745 32),Z3743,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1405,(R Z4157 u51 51),Z1405,Z1405⟩,Z2019,Z2729⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2862,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z957,Z3962,Z957,Z957⟩,Z1571,Z2278⟩,⟨⟨Z466,(R u128 Z3247 128),Z466,Z466⟩,⟨(R u70 Z1095 70),Z4029,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1748,Z2413⟩,⟨⟨Z625,Z3472,Z625,Z625⟩,⟨(R (R Z1295 u58 58) u154 154),Z4109,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R Z1901 u69 69),Z2647⟩,⟨⟨Z792,Z3823,Z792,Z792⟩,Z1440,Z2059,Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2766,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),Z3868,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2072 57)⟩,⟨⟨(R u7 Z295 7),(R (R Z2880 u64 64) u184 184),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z975 u148 148),(R Z3967 u51 51),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1578,Z2287⟩,⟨⟨Z477,(R u128 Z3292 128),Z477,Z477⟩,⟨(R u70 Z1103 70),Z4034,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1772 u51 51),Z2420⟩,⟨⟨(R Z632 u69 69),Z3495,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4114,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1912 6),Z2662⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2790,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z3915,Z860,Z860⟩,Z1486,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2908,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z998,Z3983,Z998,Z998⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2331⟩,⟨⟨Z525,Z3318,Z525,Z525⟩,⟨(R u71 Z1148 71),Z4052,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1803,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z673 70),Z3559,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1365,Z4130,Z1365,Z1365⟩,Z1958,Z2683⟩⟩,⟨⟨⟨Z141,Z2810,Z141,Z141⟩,⟨Z894,Z3931,Z894,Z894⟩,Z1516,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R Z391 u137 137),Z3052,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1037,Z4001,Z1037,Z1037⟩,Z1695,Z2353⟩,⟨⟨Z565,Z3375,Z565,Z565⟩,⟨Z1190,Z4069,Z1190,Z1190⟩,Z1840,Z2541⟩,⟨⟨(R u71 Z717 71),Z3661,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1387 32),Z4146,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u71 Z1999 71),Z2703⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2843,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z935,Z3948,Z935,Z935⟩,(R u32 Z1541 32),Z2263⟩,⟨⟨Z443,Z3231,Z443,Z443⟩,⟨(R u6 Z1069 6),Z4017,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1725,Z2396⟩,⟨⟨(R Z602 u5 5),Z3424,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z4086,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1879,Z2586⟩,⟨⟨(R u32 Z755 32),Z3752,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨Z1417,Z4162,Z1417,Z1417⟩,Z2033,(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2771,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z811 1),Z3901,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1462,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z301 71),(R (R Z2885 u64 64) u184 184),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z979,Z3971,Z979,Z979⟩,(R Z1583 u96 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z484,(R u128 Z3298 128),Z484,Z484⟩,⟨(R u7 Z1116 7),Z4039,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1777,Z2429⟩,⟨⟨(R u6 Z641 6),Z3505,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1321 u122 122),Z4118,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1920 6),Z2666⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2794,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z870,Z3919,Z870,Z870⟩,Z1491,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1002,Z3987,Z1002,Z1002⟩,(R u1 Z1649 1),Z2335⟩,⟨⟨Z529,Z3322,Z529,Z529⟩,⟨(R u71 Z1155 71),Z4056,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1823 u44 44) u164 164),(R u128 Z2469 128)⟩,⟨⟨(R u7 Z688 7),Z3602,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1375,(R Z4134 u51 51),Z1375,Z1375⟩,(R u7 Z1968 7),Z2687⟩⟩,⟨⟨⟨Z164,Z2821,Z164,Z164⟩,⟨Z898,Z3935,Z898,Z898⟩,(R Z1528 u96 96),(R Z2218 u105 105)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u128 Z3095 128),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1045,Z4005,Z1045,Z1045⟩,Z1701,Z2383⟩,⟨⟨Z574,Z3382,Z574,Z574⟩,⟨(R Z1210 u96 96),Z4073,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1848,Z2553⟩,⟨⟨(R u71 Z726 71),Z3670,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1391,Z4150,Z1391,Z1391⟩,(R u71 Z2004 71),Z2713⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2847,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z947,Z3955,Z947,Z947⟩,Z1546,Z2267⟩,⟨⟨Z451,(R (R (R Z3236 u59 59) u64 64) u191 191),Z451,Z451⟩,⟨(R u6 Z1076 6),Z4022,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1733,Z2404⟩,⟨⟨Z610,Z3441,Z610,Z610⟩,⟨Z1275,Z4102,Z1275,Z1275⟩,Z1884,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z772,Z3757,Z772,Z772⟩,⟨(R Z1426 u96 96),Z4166,(R Z1426 u96 96),(R Z1426 u96 96)⟩,Z2042,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2781,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3905,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1478 u125 125),Z2086⟩,⟨⟨(R u71 Z309 71),(R u128 Z2896 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z983,Z3975,Z983,Z983⟩,(R u32 Z1589 32),Z2317⟩,⟨⟨Z495,(R u128 Z3307 128),Z495,Z495⟩,⟨(R u7 Z1126 7),Z4043,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1789,Z2434⟩,⟨⟨(R u6 Z648 6),Z3521,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4122,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u6 Z1925 6),Z2675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z3923,Z876,Z876⟩,(R u32 Z1496 32),(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨(R u1 Z370 1),(R u123 (R u121 Z3029 121) 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1013,Z3993,Z1013,Z1013⟩,(R u1 Z1656 1),Z2340⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3326,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u32 Z1165 32),Z4060,(R u32 Z1165 32),(R u32 Z1165 32)⟩,Z1827,(R u128 Z2481 128)⟩,⟨⟨(R u7 Z697 7),Z3633,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1379,Z4138,Z1379,Z1379⟩,(R u7 Z1976 7),Z2693⟩⟩,⟨⟨⟨Z190,Z2834,Z190,Z190⟩,⟨(R Z921 u51 51),Z3940,(R Z921 u51 51),(R Z921 u51 51)⟩,(R Z1533 u96 96),Z2253⟩,⟨⟨Z427,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z427,Z427⟩,⟨(R Z1054 u69 69),Z4009,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1710,Z2387⟩,⟨⟨Z578,Z3388,Z578,Z578⟩,⟨(R u57 Z1220 57),Z4078,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1852,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z732 71),Z3696,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1395,(R Z4154 u51 51),Z1395,Z1395⟩,Z2014,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2857,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z3959,Z951,Z951⟩,Z1552,Z2273⟩,⟨⟨Z459,(R u128 (R u123 Z3244 123) 128),Z459,Z459⟩,⟨(R u70 Z1089 70),(R Z4026 u51 51),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1743,Z2410⟩,⟨⟨Z618,Z3469,Z618,Z618⟩,⟨(R (R Z1292 u58 58) u154 154),Z4106,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1892,Z2630⟩,⟨⟨(R Z789 u96 96),Z3817,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1431,Z2049,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2785,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z850,Z3909,Z850,Z850⟩,(R u32 Z1482 32),Z2126⟩,⟨⟨(R u71 Z313 71),(R u128 Z2902 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z990,Z3979,Z990,Z990⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z503,(R u128 (R Z3314 u96 96) 128),Z503,Z503⟩,⟨(R u71 Z1139 71),Z4047,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1797,Z2444⟩,⟨⟨(R u70 Z661 70),Z3546,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1348 u59 59) u155 155),(R Z4126 u51 51),(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R u70 Z1944 70),Z2679⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2805,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,(R Z3927 u51 51),Z884,Z884⟩,Z1506,Z2188⟩,⟨⟨(R u1 Z379 1),(R u123 (R u121 Z3039 121) 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1027 u5 5),Z3997,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1673 65),Z2345⟩,⟨⟨Z554,Z3352,Z554,Z554⟩,⟨Z1176,Z4065,Z1176,Z1176⟩,Z1831,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z704 7),Z3642,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1383,Z4142,Z1383,Z1383⟩,(R u71 Z1988 71),Z2698⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2838,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z928,Z3944,Z928,Z928⟩,(R u32 Z1537 32),Z2258⟩,⟨⟨Z434,(R (R (R Z3184 u58 58) u64 64) u190 190),Z434,Z434⟩,⟨(R u6 Z1060 6),Z4013,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1720,Z2392⟩,⟨⟨Z590,Z3415,Z590,Z590⟩,⟨(R u57 Z1229 57),Z4082,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1869,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z746,Z3745,Z746,Z746⟩,⟨Z1409,Z4158,Z1409,Z1409⟩,Z2022,Z2730⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2863,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z958,Z3963,Z958,Z958⟩,Z1572,Z2280⟩,⟨⟨Z468,(R u123 Z3255 123),Z468,Z468⟩,⟨(R u70 Z1097 70),Z4030,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1751,Z2415⟩,⟨⟨(R Z627 u69 69),Z3475,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1306,Z4110,Z1306,Z1306⟩,(R Z1902 u69 69),Z2658⟩,⟨⟨(R u1 Z795 1),Z3824,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1449 u157 157),Z2060,Z2761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2767,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z806 1),Z3896,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2074 57)⟩,⟨⟨(R u7 Z296 7),(R (R Z2881 u64 64) u184 184),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z976 u148 148),(R Z3968 u51 51),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1579,Z2289⟩,⟨⟨Z478,(R u128 Z3293 128),Z478,Z478⟩,⟨Z1105,Z4036,Z1105,Z1105⟩,Z1773,Z2421⟩,⟨⟨Z633,Z3498,Z633,Z633⟩,⟨(R (R Z1318 u89 89) u122 122),Z4115,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1914 6),Z2663⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2791,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z3916,Z863,Z863⟩,Z1487,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z999,Z3984,Z999,Z999⟩,Z1640,Z2332⟩,⟨⟨Z526,Z3319,Z526,Z526⟩,⟨(R u71 Z1150 71),Z4053,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1806,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z676 70),Z3560,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u123 Z1366 123),Z4131,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u7 Z1962 7),Z2684⟩⟩,⟨⟨⟨Z161,Z2814,Z161,Z161⟩,⟨Z895,Z3932,Z895,Z895⟩,Z1517,Z2201⟩,⟨⟨(R u65 Z396 65),(R u128 (R u123 Z3083 123) 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z4002,Z1039,Z1039⟩,Z1696,Z2354⟩,⟨⟨Z567,Z3376,Z567,Z567⟩,⟨Z1193,Z4070,Z1193,Z1193⟩,Z1841,Z2547⟩,⟨⟨(R u71 Z720 71),Z3663,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1388 32),(R Z4147 u51 51),(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u71 Z2000 71),Z2704⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2844,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z937,Z3949,Z937,Z937⟩,(R u32 Z1543 32),Z2264⟩,⟨⟨Z446,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z446,Z446⟩,⟨(R u6 Z1071 6),Z4018,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1727,Z2398⟩,⟨⟨(R Z604 u5 5),Z3425,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1237,Z4087,Z1237,Z1237⟩,Z1880,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u32 Z758 32),Z3753,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨Z1421,Z4163,Z1421,Z1421⟩,Z2034,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),Z3902,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1468,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z302 71),(R u128 Z2887 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z980,Z3972,Z980,Z980⟩,(R Z1584 u96 96),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z487,(R u128 Z3301 128),Z487,Z487⟩,⟨(R u7 Z1118 7),Z4040,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1778,Z2430⟩,⟨⟨(R u6 Z642 6),Z3506,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1322,Z4119,Z1322,Z1322⟩,(R u6 Z1921 6),Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2796,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3920,Z872,Z872⟩,(R u32 Z1492 32),(R (R Z2165 u105 105) u110 110)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u123 (R u121 Z3026 121) 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1003,Z3988,Z1003,Z1003⟩,(R u1 Z1650 1),Z2336⟩,⟨⟨Z532,Z3323,Z532,Z532⟩,⟨(R u71 Z1156 71),(R Z4057 u51 51),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1824 u44 44) u164 164),(R u128 Z2471 128)⟩,⟨⟨(R u7 Z691 7),Z3611,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1376 32),Z4135,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u7 Z1971 7),Z2689⟩⟩,⟨⟨⟨Z187,(R Z2829 u51 51),Z187,Z187⟩,⟨Z900,Z3936,Z900,Z900⟩,(R Z1529 u96 96),Z2250⟩,⟨⟨Z421,(R u128 Z3097 128),Z421,Z421⟩,⟨Z1048,Z4006,Z1048,Z1048⟩,Z1704,Z2384⟩,⟨⟨Z575,Z3384,Z575,Z575⟩,⟨(R Z1213 u96 96),Z4074,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1849,Z2554⟩,⟨⟨(R u71 Z727 71),Z3689,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u32 Z1392 32),Z4151,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2005,Z2719⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2853,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z948,Z3956,Z948,Z948⟩,Z1547,Z2269⟩,⟨⟨Z453,(R (R (R Z3237 u59 59) u61 61) u191 191),Z453,Z453⟩,⟨(R u6 Z1077 6),Z4023,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,Z2406⟩,⟨⟨Z612,Z3443,Z612,Z612⟩,⟨Z1277,Z4103,Z1277,Z1277⟩,Z1886,(R Z2593 u122 122)⟩,⟨⟨Z778,Z3773,Z778,Z778⟩,⟨(R Z1427 u96 96),Z4167,(R Z1427 u96 96),(R Z1427 u96 96)⟩,Z2043,Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3906,Z845,Z845⟩,(R (R Z1479 u89 89) u125 125),Z2117⟩,⟨⟨(R u71 Z310 71),Z2898,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z985,Z3976,Z985,Z985⟩,(R u32 Z1590 32),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z496,(R u128 Z3311 128),Z496,Z496⟩,⟨(R u7 Z1127 7),Z4044,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1794,Z2435⟩,⟨⟨(R u6 Z650 6),Z3522,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4123,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u70 Z1935 70),Z2676⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2802,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,Z3924,Z878,Z878⟩,(R u32 Z1497 32),(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u1 Z373 1),(R u123 (R u121 Z3036 121) 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1019,Z3994,Z1019,Z1019⟩,(R u1 Z1659 1),Z2341⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3327,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u32 Z1168 32),Z4061,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1828,(R Z2483 u110 110)⟩,⟨⟨(R u7 Z700 7),Z3635,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u32 Z1380 32),Z4139,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u7 Z1977 7),Z2694⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2835,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z924 u51 51),Z3941,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1534,Z2254⟩,⟨⟨Z428,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z428,Z428⟩,⟨(R Z1055 u69 69),Z4010,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1715,Z2388⟩,⟨⟨Z579,Z3390,Z579,Z579⟩,⟨(R u57 Z1223 57),Z4079,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1860,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z735,Z3703,Z735,Z735⟩,⟨Z1403,(R Z4155 u51 51),Z1403,Z1403⟩,Z2016,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2859,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z952,Z3960,Z952,Z952⟩,Z1553,Z2274⟩,⟨⟨Z460,(R u128 Z3245 128),Z460,Z460⟩,⟨(R u70 Z1091 70),Z4027,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1744,Z2411⟩,⟨⟨Z619,Z3470,Z619,Z619⟩,⟨(R (R Z1293 u58 58) u154 154),(R Z4107 u51 51),(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1895,(R u123 Z2637 123)⟩,⟨⟨(R Z790 u96 96),Z3818,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1434,Z2051,Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z3910,Z854,Z854⟩,(R u32 Z1483 32),Z2135⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z2903 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z992,Z3980,Z992,Z992⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z504,(R u128 (R Z3315 u96 96) 128),Z504,Z504⟩,⟨(R u71 Z1142 71),Z4048,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1798,Z2450⟩,⟨⟨(R u70 Z664 70),Z3547,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1353,Z4127,Z1353,Z1353⟩,(R u70 Z1947 70),Z2680⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2806,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z886,(R Z3928 u51 51),Z886,Z886⟩,Z1512,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z382 1),(R u123 (R u121 Z3040 121) 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1032,Z3998,Z1032,Z1032⟩,(R u65 Z1679 65),Z2346⟩,⟨⟨Z555,Z3353,Z555,Z555⟩,⟨(R u32 Z1178 32),Z4066,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1836,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z706 7),Z3644,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1384,Z4143,Z1384,Z1384⟩,(R u71 Z1991 71),Z2699⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2839,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z929,Z3945,Z929,Z929⟩,(R u32 Z1538 32),Z2260⟩,⟨⟨Z437,(R u128 Z3199 128),Z437,Z437⟩,⟨(R u6 Z1063 6),Z4014,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1721,Z2393⟩,⟨⟨Z596,Z3417,Z596,Z596⟩,⟨(R u57 Z1231 57),Z4083,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1874 u5 5),Z2579⟩,⟨⟨(R u32 Z749 32),Z3746,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1410,Z4159,Z1410,Z1410⟩,Z2023,Z2736⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2866,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z963,Z3964,Z963,Z963⟩,Z1573,Z2281⟩,⟨⟨Z469,(R u123 Z3256 123),Z469,Z469⟩,⟨(R u70 Z1099 70),Z4031,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1757,Z2416⟩,⟨⟨(R Z628 u69 69),Z3488,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,Z4111,Z1307,Z1307⟩,(R Z1904 u69 69),Z2659⟩,⟨⟨(R u1 Z798 1),Z3825,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1450 u61 61) u157 157),Z2061,Z2762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469668 ok2469668)
