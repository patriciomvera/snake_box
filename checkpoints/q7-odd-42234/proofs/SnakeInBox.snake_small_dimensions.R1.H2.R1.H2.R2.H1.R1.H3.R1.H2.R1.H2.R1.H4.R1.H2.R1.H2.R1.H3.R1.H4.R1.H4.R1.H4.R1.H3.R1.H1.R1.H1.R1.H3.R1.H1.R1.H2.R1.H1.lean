import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2458864 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (lf 89464347826477860678582280) (lf 8486466157489704943750) (lf 1908841)) (node (node (lf 3422724115) (lf 109961363914776) (lf 3422724115) (lf 3422724115)) (lf 132504104607919) (lf 16040730831) (lf 131407411994831)) (node (node (lf 1269787) (lf 125358956118106) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 136904298930377) (lf 141304358904001)) (node (lf 87046200935750735069642768) (lf 35738222010401) (lf 123710025195727) (lf 3195179))) (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (lf 10994736874783114616866) (lf 128107668971721) (lf 132506789388489)) (node (node (lf 810733704834072708) (lf 14631207002) (lf 810733704834072708) (lf 810733704834072708)) (lf 1499191) (lf 132506252353743) (lf 1153054011731607728)) (node (node (lf 981886983952629915) (lf 128658296356966) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557187741) (lf 122060556427466) (lf 3350935)) (node (lf 3422855203) (lf 9445602264933327044768) (lf 9371954918371161129118) (lf 3375425))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 499757) (lf 129206509461699) (lf 130857655943338)) (node (node (lf 118209782161559) (lf 128655075131446) (lf 118209782161559) (lf 118209782161559)) (lf 35737953443865) (lf 1531274456747098132) (lf 16712016089)) (node (lf 14832607389) (lf 69823350956087) (lf 68725987057741) (lf 3211535)) (node (lf 6641602578041397330052) (lf 6778560579) (lf 8302034753247350751392) (lf 3424585))) (node (node (node (lf 1695879) (lf 16912523388) (lf 1695879) (lf 1695879)) (lf 12819243183) (lf 14832738501) (lf 69826438324327)) (node (node (lf 84628054252200188107210772) (lf 16644571200) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184553) (lf 122060220711062) (lf 141304358887615)) (node (lf 10671579287) (lf 140200686117023) (lf 69825498701915) (lf 3277083)) (node (lf 100616656707747) (lf 56630687899719) (lf 13134550210374361710628) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (lf 97318121824393) (lf 99135754527523827993837576) (lf 62129454243881)) (node (node (lf 10134659219) (lf 102265856147496) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 14966972615) (lf 140203773452495)) (node (node (lf 10404224882845128286226) (lf 125359358771296) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366643761306) (lf 1117015867454570648) (lf 141303956250817)) (node (lf 106113677893785) (lf 11806208975238779568160) (lf 140202833862871) (lf 3227955))) (node (node (node (lf 1351813) (lf 3473779) (lf 1351813) (lf 1351813)) (lf 129205167038635) (lf 8560262138234951729288) (lf 136905372803273)) (node (node (lf 30238650343447) (lf 15704948842) (lf 30238650343447) (lf 30238650343447)) (lf 11437260579116744491030) (lf 8265082710607389065360) (lf 679987)) (node (node (lf 4093878299) (lf 131957099724906) (lf 4093878299) (lf 4093878299)) (lf 139100906021037) (lf 122060489179290) (lf 3514795)) (node (lf 11476967587) (lf 5033746499) (lf 53332690018337) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 3408255) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12685025453) (lf 1053955576194228418) (lf 8389533803)) (node (node (lf 118209782210711) (lf 109963645616186) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974297) (lf 1761367) (lf 1153058409375531192)) (node (lf 2214846487) (lf 69823216705583) (lf 123709890977997) (lf 3326223)) (node (lf 8412526040113757855876) (lf 112713432342723) (lf 9445746396616225063072) (lf 3162443))) (node (node (node (lf 927837191354318982) (lf 15704580202) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 5436465223) (lf 69826438291503)) (node (node (lf 88520954929301) (lf 126457259802696) (lf 88520954929301) (lf 88520954929301)) (lf 9150449853405299277976) (lf 5973401625) (lf 140754603065534)) (node (lf 14966579351) (lf 140200551866543) (lf 53332690001951) (lf 3211553)) (node (lf 127005875314855) (lf 98530627489893313900199942) (lf 1892455) (lf 3473751)))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 128106595147973) (lf 128108608659657)) (node (node (lf 1220629) (lf 125355600674856) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 1712209) (lf 1974385)) (node (node (lf 102814874558611) (lf 16644833376) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311931) (lf 51133398278171) (lf 9482770506747171569856)) (node (lf 7084274890716363292816) (lf 141300197744801) (lf 122610245099727) (lf 3473719))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 12175328513094859710530) (lf 9150666052579048063144)) (node (node (lf 47832447049751) (lf 17047126142) (lf 47832447049751) (lf 47832447049751)) (lf 104465954168982) (lf 680003) (lf 2039989)) (node (node (lf 85837127663781805736280084) (lf 16644964464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139101174472877) (lf 53332555816989) (lf 3211529)) (node (lf 55528088969251) (lf 13356277955) (lf 12986944728738332016672) (lf 3457347))) (node (node (node (lf 1679517) (lf 3539327) (lf 1679517) (lf 1679517)) (lf 7449485359) (lf 663629) (lf 8389435437)) (node (node (lf 1253401) (lf 126456320278586) (lf 1253401) (lf 1253401)) (lf 136902151184567) (lf 12617969311018801217558) (lf 16980353213)) (node (lf 4228112411) (lf 106115691405495) (lf 139103053766813) (lf 3277077)) (node (lf 30239724216359) (lf 8412634141899923931268) (lf 6778806307) (lf 3211601))) (node (node (node (lf 663569) (lf 16912539772) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 6375989323) (lf 132507192090831)) (node (node (lf 119309428007063) (lf 119861129461846) (lf 119309428007063) (lf 119309428007063)) (lf 33539064487963) (lf 53332287234073) (lf 140203706269886)) (node (lf 35736342749209) (lf 7084410014100092207262) (lf 69825364451415) (lf 3178789)) (node (lf 127005875364007) (lf 118211393167559) (lf 13208337187768711561254) (lf 3391835)))) (node (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (lf 8560118009301034123400) (lf 119311039013061) (lf 136904835915977)) (node (node (lf 99516071190675) (lf 12483723322) (lf 99516071190675) (lf 99516071190675)) (lf 11289668611578869858322) (lf 101553901283135817486237712) (lf 141303419314353)) (node (node (lf 120407194820755) (lf 131956697071716) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311901) (lf 12765561280206010400794) (lf 3195139)) (node (lf 8265006124671490523280) (lf 7121298999747529801888) (lf 140202699612319) (lf 3391803))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (lf 3288703019) (lf 129206509478091) (lf 61030076801099)) (node (node (lf 100615582834835) (lf 117659958689846) (lf 100615582834835) (lf 100615582834835)) (lf 1515577) (lf 5839151123) (lf 138555109966004)) (node (node (lf 14832345243) (lf 17047683198) (lf 14832345243) (lf 14832345243)) (lf 1564735) (lf 68725718605853) (lf 3260685)) (node (lf 99517145063587) (lf 1613893) (lf 123709890961617) (lf 3227975))) (node (node (node (lf 647199) (lf 15704563818) (lf 647199) (lf 647199)) (lf 7449468967) (lf 13758980293) (lf 69826572574827)) (node (node (lf 31338296188951) (lf 138550948364346) (lf 31338296188951) (lf 31338296188951)) (lf 106115288703145) (lf 122060287959238) (lf 210015244632126)) (node (lf 10805829787) (lf 106115691372719) (lf 1135030266232406172) (lf 3424537)) (node (lf 56628540137507) (lf 1630279) (lf 6778806341) (lf 3391829))) (node (node (node (lf 1712273) (lf 2031761) (lf 1712273) (lf 1712273)) (lf 91882494582086001678942224) (lf 7449862223) (lf 132507192058031)) (node (node (lf 7969822190145161576596) (lf 131955757547606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11584834534455804051482) (lf 123709622509721) (lf 141304358969585)) (node (lf 53328528777241) (lf 9371810785588483047582) (lf 69825364418639) (lf 3408169)) (node (lf 1384489) (lf 127008023044291) (lf 1071984270166769830) (lf 3342687))))) (node (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (lf 89464347826477860678565896) (lf 1646665) (lf 62129454243941)) (node (node (lf 1812127763) (lf 16644243480) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 13893198023) (lf 131407411994799)) (node (node (lf 50031738724379) (lf 131956025983066) (lf 50031738724379) (lf 50031738724379)) (lf 104466222637226) (lf 123709622395033) (lf 141304358772929)) (node (lf 106113677910169) (lf 35738221944865) (lf 140202833862875) (lf 3309867))) (node (node (node (lf 565253) (lf 3359091) (lf 565253) (lf 565253)) (lf 102816082665643) (lf 8560262142083443769540) (lf 136904835899593)) (node (node (lf 1237015) (lf 15033860192) (lf 1237015) (lf 1237015)) (lf 11437260579666835947558) (lf 132505178579145) (lf 9445818464106941382832)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 999920078253801626) (lf 3416479)) (node (lf 3422904355) (lf 9445602263833815416992) (lf 9371954918370892693662) (lf 3408193))) (node (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 129207314800843) (lf 15772237994)) (node (node (lf 100615985488019) (lf 16644489270) (lf 100615985488019) (lf 100615985488019)) (lf 1405158271937331224) (lf 1531272257321074708) (lf 16712016057)) (node (lf 8117414157133615939732) (lf 69823350956079) (lf 68725987057693) (lf 3244303)) (node (lf 8412490009117514285188) (lf 6778593349) (lf 9445746397716005191840) (lf 3457353))) (node (node (node (lf 1433759) (lf 1474567) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 990906280989769924) (lf 69826438324303)) (node (node (lf 84628054252196339615170568) (lf 117661166649416) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136902151184537) (lf 1777753) (lf 141304358756543)) (node (lf 12819095707) (lf 105015911309487) (lf 53332690034719) (lf 3522845)) (node (lf 127004935774371) (lf 56630151012419) (lf 15638241477) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (lf 128105521160359) (lf 99135754527527676485877768) (lf 57731273269289)) (node (node (lf 10403094675) (lf 109962437656616) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 16040714439) (lf 140203773452463)) (node (node (lf 10404368998033204142098) (lf 126458870415456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104466155389082) (lf 1117012018962432152) (lf 141303956119745)) (node (lf 123705863938201) (lf 11806208975238779502624) (lf 123710025162911) (lf 3359031))) (node (node (node (lf 1613957) (lf 3506547) (lf 1613957) (lf 1613957)) (lf 102816082649251) (lf 8560262142083443769480) (lf 136905372803241)) (node (node (lf 47830836387863) (lf 16107602032) (lf 47830836387863) (lf 47830836387863)) (lf 105015777091735) (lf 8855446076609906966672) (lf 203416228479026)) (node (node (lf 2214830101) (lf 16644915306) (lf 2214830101) (lf 2214830101)) (lf 106115557138605) (lf 1810525) (lf 3547567)) (node (lf 11476983971) (lf 5570617411) (lf 12986944728738600517712) (lf 3359043))) (node (node (node (lf 630813) (lf 3441023) (lf 630813) (lf 630813)) (lf 12684992677) (lf 1679437) (lf 8389484645)) (node (node (lf 6715326495144419672198) (lf 117660227125306) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297269) (lf 52232641470535) (lf 2072701)) (node (lf 4228128799) (lf 69823216705567) (lf 139103322218715) (lf 3178773)) (node (lf 1368103) (lf 125907571876035) (lf 6913040483) (lf 3195211))) (node (node (node (lf 139273) (lf 16107233392) (lf 139273) (lf 139273)) (lf 12819226791) (lf 6376005711) (lf 110620845065368920025317422)) (node (node (lf 119307280507029) (lf 128656283091016) (lf 119307280507029) (lf 119307280507029)) (lf 1531963) (lf 6510288969) (lf 140754602934462)) (node (lf 14966841503) (lf 140200551866527) (lf 69825498701903) (lf 3277089)) (node (lf 100617059360931) (lf 113812943986883) (lf 61029942616103) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (lf 8560118009301034123428) (lf 119311039013063) (lf 136905372803303)) (node (node (lf 1677893651) (lf 16644374568) (lf 1677893651) (lf 1677893651)) (lf 3691405331) (lf 53331750412361) (lf 141303419363561)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860077) (lf 12765570287955625001034) (lf 9482761497348356702400)) (node (lf 8264866511433774596240) (lf 106115557105825) (lf 140202699612375) (lf 3522871))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 12175328519692063703115) (lf 9150634525732254580904)) (node (node (lf 84022336846697872777953286) (lf 102266795671606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101167352037526) (lf 679955) (lf 2072805)) (node (node (lf 10805813403) (lf 138554572243056) (lf 10805813403) (lf 10805813403)) (lf 139101174472861) (lf 8389369947) (lf 3178765)) (node (lf 55528357404707) (lf 13624713411) (lf 12986944727638820388896) (lf 3195205))) (node (node (node (lf 1679533) (lf 1474565) (lf 1679533) (lf 1679533)) (lf 3154468903) (lf 6241755205) (lf 13429734147099646853164)) (node (node (lf 18143619768341) (lf 128655343566906) (lf 18143619768341) (lf 18143619768341)) (lf 101717107875993) (lf 12617996332616565440534) (lf 2089087)) (node (lf 6375596059) (lf 106115691405487) (lf 1135030266232520908) (lf 3227927)) (node (lf 56628003282983) (lf 1026930679425286276) (lf 7181492323) (lf 3244369))) (node (node (node (lf 1187977) (lf 1474577) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 7449731147) (lf 132507192090799)) (node (node (lf 119307817394325) (lf 123159664394326) (lf 119307817394325) (lf 119307817394325)) (lf 34638576115739) (lf 12691792317210438467608) (lf 141304359002353)) (node (lf 53328528793625) (lf 9371810785588751548590) (lf 52232909938719) (lf 3227941)) (node (lf 6715398561535624495238) (lf 127007486189767) (lf 128108608413863) (lf 3440987)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034107016) (lf 128107132035269) (lf 136904835915945)) (node (node (lf 99516339626131) (lf 12886376512) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 101553901350691461298487312) (lf 1153054011731804368)) (node (node (lf 120409073901723) (lf 16644866148) (lf 120409073901723) (lf 120409073901723)) (lf 11658630518499585654812) (lf 122610379350219) (lf 3219847)) (node (lf 1335331) (lf 9445602264933595545776) (lf 140202699579599) (lf 3440955))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (lf 3020251173) (lf 129206375243971) (lf 131407411765419)) (node (node (lf 118207768879251) (lf 123157516910646) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558569) (lf 6241853523) (lf 17249018089)) (node (node (lf 10805813397) (lf 139654889193596) (lf 10805813397) (lf 10805813397)) (lf 35738356244535) (lf 6510321741) (lf 3293453)) (node (lf 99517413499043) (lf 4899512387) (lf 123709890961569) (lf 3342663))) (node (node (node (lf 9961593105864873607174) (lf 16107217008) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 14832738507) (lf 69826572574823)) (node (node (lf 31338296188949) (lf 139650460008506) (lf 31338296188949) (lf 31338296188949)) (lf 106115288703129) (lf 122060287959190) (lf 210015244501054)) (node (lf 10805829783) (lf 106115691372703) (lf 1826911) (lf 3522841)) (node (lf 56628540203047) (lf 56629748359235) (lf 6778806309) (lf 3424597))) (node (node (node (lf 1204243) (lf 92369177608216) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 14027448523) (lf 140203907735759)) (node (node (lf 7969822186296669536392) (lf 16644751446) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584834534455803985946) (lf 136903762043081) (lf 141304358969569)) (node (lf 53330676293661) (lf 9371806279240076607646) (lf 69825364418591) (lf 3424553)) (node (lf 31338833174565) (lf 127008023109831) (lf 127558852591782) (lf 3375457))))) (node (node (node (node (node (lf 548899) (lf 3375461) (lf 548899) (lf 548899)) (lf 97318121824421) (lf 44535120453701) (lf 57731273498697)) (node (node (lf 3422740499) (lf 12080971816) (lf 3422740499) (lf 3422740499)) (lf 132503030833321) (lf 14966972619) (lf 140203773485263)) (node (node (lf 50031738740763) (lf 16644784218) (lf 50031738740763) (lf 50031738740763)) (lf 104466222637210) (lf 136903761928345) (lf 141304224686273)) (node (lf 123705863954585) (lf 96716463925156082222497824) (lf 123710025195679) (lf 3178801))) (node (node (node (lf 1122437) (lf 3391859) (lf 1122437) (lf 1122437)) (lf 129204361732267) (lf 7969930299079227113608) (lf 136904835899561)) (node (node (lf 30238247673875) (lf 15302295652) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835947542) (lf 132506252353741) (lf 1153054011328954544)) (node (node (lf 2214830107) (lf 16644882534) (lf 2214830107) (lf 2214830107)) (lf 103916399665325) (lf 122060556427418) (lf 3449251)) (node (lf 87650737709102135901454371) (lf 4765294659) (lf 9371950412022486253726) (lf 3440961))) (node (node (node (lf 6198790635083801870468) (lf 3359103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611234469) (lf 129207314768067) (lf 130857655943338)) (node (node (lf 118208171532435) (lf 138550679928886) (lf 118208171532435) (lf 118208171532435)) (lf 106115288719541) (lf 1531274456344330260) (lf 16711884985)) (node (lf 1302559) (lf 69823350956063) (lf 8389369933) (lf 3260687)) (node (lf 8412526037914533249156) (lf 6778626117) (lf 9445746397716005126304) (lf 3490121))) (node (node (node (lf 1695903) (lf 1474695) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 1695823) (lf 69826438324271)) (node (node (lf 84628054252200188107210760) (lf 123158724870216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614182553) (lf 6510288983) (lf 140203773386943)) (node (lf 14966579355) (lf 105015911309471) (lf 53332690001999) (lf 3522847)) (node (lf 100617059377319) (lf 56630687883331) (lf 128108474179749) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (lf 101716705222821) (lf 99135754527527676485861384) (lf 57731139051561)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 16040845519) (lf 8855513644349823500462)) (node (node (lf 102815008792731) (lf 128657893703776) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 1117015867454455960) (lf 141303419248833)) (node (lf 123708011454621) (lf 11806208975238511067168) (lf 140202833862863) (lf 3408183))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (lf 129204361715875) (lf 8560262142083443753096) (lf 132506789159081)) (node (node (lf 47832447000599) (lf 2031796) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 712787) (lf 2072825)) (node (node (lf 4093911069) (lf 138554169589866) (lf 4093911069) (lf 4093911069)) (lf 106115557138589) (lf 6510321755) (lf 3383707)) (node (lf 93469629776035) (lf 6644392003) (lf 12986944728738600517664) (lf 3391811))) (node (node (node (lf 9887797121271134814212) (lf 3473791) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 846773498580123812) (lf 630859) (lf 8389533797)) (node (node (lf 7895918115861830975622) (lf 123157785346106) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719529) (lf 12617996333166656897094) (lf 208915598639164)) (node (lf 6375612447) (lf 69823216672815) (lf 123709890977949) (lf 3195157)) (node (lf 30239321546787) (lf 125907840344261) (lf 7181475939) (lf 3342667))) (node (node (node (lf 270353) (lf 2031623) (lf 270353) (lf 270353)) (lf 16040452263) (lf 7449747535) (lf 132507192090855)) (node (node (lf 119307817394327) (lf 131954818023496) (lf 119307817394327) (lf 119307817394327)) (lf 34638710399027) (lf 6510288921) (lf 1153061708313116862)) (node (lf 8191210140627843104918) (lf 140200551833775) (lf 69825498701855) (lf 3359011)) (node (lf 127005338427555) (lf 118210990497987) (lf 13208364209916567371846) (lf 3227993)))) (node (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 114912455614601) (lf 132506789404873)) (node (node (lf 1946361877) (lf 138549740404776) (lf 1946361877) (lf 1946361877)) (lf 3959840803) (lf 53331750395977) (lf 132507192074417)) (node (node (lf 120409073885339) (lf 126459138850916) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 12765570287955625000986) (lf 3162371)) (node (lf 8265006124671624773776) (lf 141300197728417) (lf 122610245099679) (lf 3211577))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 113813212455107) (lf 1925227)) (node (node (lf 84023517546408279781031942) (lf 105565330604086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 855785096552431766) (lf 6107619411) (lf 2072757)) (node (node (lf 10537361557) (lf 139654083887216) (lf 10537361557) (lf 10537361557)) (lf 9298010295745849426076) (lf 6241869853) (lf 3195149)) (node (lf 55528357437477) (lf 13624729795) (lf 123710025113761) (lf 3342661))) (node (node (node (lf 918828892453732484) (lf 1474693) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468971) (lf 630853) (lf 1957999)) (node (node (lf 31337759301653) (lf 131953878499386) (lf 31337759301653) (lf 31337759301653)) (lf 136901614297257) (lf 119311441649815) (lf 69826438225983)) (node (lf 4228112407) (lf 106115691405471) (lf 1135030266232520860) (lf 3277079)) (node (lf 56628540153895) (lf 1026932878448541828) (lf 6913024035) (lf 3342673))) (node (node (node (lf 1319057) (lf 1474705) (lf 1319057) (lf 1319057)) (lf 35737416622121) (lf 6375989319) (lf 140203907735783)) (node (node (lf 6789122479188201341064) (lf 125358687682646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638576050203) (lf 123709622509769) (lf 141304359002337)) (node (lf 53330676293663) (lf 9371810785588751548574) (lf 69825364451407) (lf 3309861)) (node (lf 8486285992611741450374) (lf 127008023060679) (lf 130857454854342) (lf 3490139)))) (node (node (node (node (lf 73733) (lf 3309935) (lf 73733) (lf 73733)) (lf 1400875) (lf 128107668906181) (lf 128108608430249)) (node (node (lf 99516339658901) (lf 13423247432) (lf 99516339658901) (lf 99516339658901)) (lf 12148056213) (lf 114912858317001) (lf 1153054011731804336)) (node (node (lf 120409073868947) (lf 138553766936676) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187765) (lf 121510733373595) (lf 3227907)) (node (lf 2617548835) (lf 9445602264933595545760) (lf 140202699579551) (lf 3277117))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (lf 401453) (lf 129207314784459) (lf 15973834954)) (node (node (lf 100615985504407) (lf 125356540198966) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558553) (lf 6241853509) (lf 17249018073)) (node (lf 14832378013) (lf 35738356244511) (lf 8389402717) (lf 3326221)) (node (lf 99517413531813) (lf 55530236715075) (lf 123709890896033) (lf 3375433))) (node (node (node (lf 1302663) (lf 2031621) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 14027432133) (lf 69826572574799)) (node (node (lf 48930482233365) (lf 125357211287616) (lf 48930482233365) (lf 48930482233365)) (lf 101716973658265) (lf 118761685827734) (lf 1720444884026638398)) (node (lf 12819112095) (lf 140200686117047) (lf 53332690034775) (lf 3162395)) (node (lf 88858040197222780681601030) (lf 47834058006599) (lf 7047258181) (lf 3473749))) (node (node (node (lf 1543675923) (lf 12080840728) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 14027448519) (lf 140203907735727)) (node (node (lf 7969822190145161576584) (lf 139652339056726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584834533905444192282) (lf 119311441666201) (lf 141304358969537)) (node (lf 53330676293657) (lf 1581121) (lf 105784551419033653416149022) (lf 3457321)) (node (lf 31338833174537) (lf 7896134315035445444742) (lf 1071984270166769830) (lf 3408225))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716705222823) (lf 99135754527527676485877828) (lf 57731273498665)) (node (node (lf 3422773267) (lf 100066832859176) (lf 3422773267) (lf 3422773267)) (lf 132504104607917) (lf 16040714443) (lf 140203773485231)) (node (node (lf 50031738707987) (lf 138553095848026) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844155546) (lf 1117015867454570696) (lf 141303956250849)) (node (lf 123708011454623) (lf 11806208975238779568176) (lf 123710025162959) (lf 3309873))) (node (node (node (lf 1220741) (lf 3424627) (lf 1220741) (lf 1220741)) (lf 129204227498147) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 47830433718291) (lf 15436513382) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579666835849238) (lf 132506252353737) (lf 811091)) (node (node (lf 1946378261) (lf 138553901154406) (lf 1946378261) (lf 1946378261)) (lf 103916399665309) (lf 120960977551514) (lf 3482023)) (node (lf 11208532131) (lf 5033730115) (lf 1843297) (lf 3522881))) (node (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992683) (lf 981897982156300482) (lf 7584178277)) (node (node (lf 118209782145171) (lf 105565599039546) (lf 118209782145171) (lf 118209782145171)) (lf 101717107974313) (lf 1531274456746983444) (lf 141303956185273)) (node (lf 2214846491) (lf 69823216705591) (lf 8389369885) (lf 3293455)) (node (lf 8412526040113556504708) (lf 97926681079912863791333380) (lf 9445746397715736690848) (lf 3539273))) (node (node (node (lf 1695919) (lf 15301927012) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 5436465227) (lf 69826438291535)) (node (node (lf 84628054252200188107194376) (lf 125357748158536) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9150449853405433594024) (lf 5973401673) (lf 140754603065566)) (node (lf 12819095703) (lf 140200551866551) (lf 69825498701911) (lf 3178785)) (node (lf 127005338443943) (lf 56630687948871) (lf 127558718357668) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (lf 101716705222793) (lf 119310502125765) (lf 136904835916005)) (node (node (lf 84672462880915) (lf 123156577386536) (lf 84672462880915) (lf 84672462880915)) (lf 3959873587) (lf 8781650092566125297862) (lf 9372026984762097385646)) (node (node (lf 120407194837147) (lf 131956428636256) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026781) (lf 1794139) (lf 9482770506747171700960)) (node (lf 123708011454617) (lf 106115691421857) (lf 140202833862815) (lf 3424567))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 1663051) (lf 136904835670185)) (node (node (lf 47832446984211) (lf 16912908412) (lf 47832446984211) (lf 47832446984211)) (lf 104465954168998) (lf 745555) (lf 2040037)) (node (node (lf 4093878293) (lf 139653681234026) (lf 4093878293) (lf 4093878293)) (lf 139101174472885) (lf 68725987057755) (lf 3178761)) (node (lf 1351717) (lf 97322144410151951708749891) (lf 12986944728738600452128) (lf 3424579))) (node (node (node (lf 1417373) (lf 3506559) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 5436448837) (lf 8389435469)) (node (node (lf 7896026205551422750854) (lf 125356808634426) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719513) (lf 12617996333166656897046) (lf 17249050845)) (node (lf 2080595991) (lf 69823216672799) (lf 139103053766861) (lf 3227925)) (node (lf 56627600613411) (lf 918844288368394372) (lf 6778806339) (lf 3178833))) (node (node (node (lf 401425) (lf 2031751) (lf 401425) (lf 401425)) (lf 16040583343) (lf 5302214727) (lf 140203907735787)) (node (node (lf 119307280507017) (lf 16644636744) (lf 119307280507017) (lf 119307280507017)) (lf 34638710399003) (lf 5973286937) (lf 1153061708313116862)) (node (lf 1318945) (lf 140200551833759) (lf 52232909938767) (lf 3424547)) (node (lf 127005875298467) (lf 127007083520195) (lf 13208364209916567371814) (lf 3359067)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (lf 8560118005452542083208) (lf 128107668906183) (lf 132506789404841)) (node (node (lf 10182728842672787832836) (lf 12215287862) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3959840787) (lf 62128917192777) (lf 141303419314385)) (node (node (lf 102815008776339) (lf 128658162139236) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311917) (lf 12765570287955624935450) (lf 3187075)) (node (lf 8265006124671624741008) (lf 106115288670369) (lf 140202699612367) (lf 3359035))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 120410416455883) (lf 7181459531)) (node (node (lf 87421443301523) (lf 109963377180726) (lf 87421443301523) (lf 87421443301523)) (lf 104465886920854) (lf 5839151171) (lf 1876149)) (node (node (lf 12684861595) (lf 16913465468) (lf 12684861595) (lf 12684861595)) (lf 9298023808193998979228) (lf 68725718605901) (lf 3244301)) (node (lf 10773096719422698307588) (lf 111063963566275) (lf 141302345490593) (lf 3162439))) (node (node (node (lf 385055) (lf 15301910628) (lf 385055) (lf 385055)) (lf 4228243495) (lf 14027432139) (lf 62129856929895)) (node (node (lf 48929945346069) (lf 16644522042) (lf 48929945346069) (lf 48929945346069)) (lf 136901614297241) (lf 122609976533143) (lf 210015244632158)) (node (lf 86441664369572614550798358) (lf 140200686117051) (lf 1135028616763637916) (lf 3408153)) (node (lf 56628003266595) (lf 1026932878649892996) (lf 1876069) (lf 3375445))) (node (node (node (lf 1450129) (lf 2031633) (lf 1450129) (lf 1450129)) (lf 62126769446953) (lf 7449731143) (lf 132507192058063)) (node (node (lf 7969714099905612644488) (lf 128657222615126) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455804051498) (lf 136904298930391) (lf 141304359002305)) (node (lf 35736342732825) (lf 9371810785588751483038) (lf 69825364451359) (lf 3227943)) (node (lf 8486322024707295297670) (lf 118211393151171) (lf 130857454854310) (lf 3318163)))) (node (node (node (node (lf 172037) (lf 3342703) (lf 172037) (lf 172037)) (lf 32438747504683) (lf 128106595131529) (lf 136905372803301)) (node (node (lf 702645114753925252) (lf 14362771542) (lf 702645114753925252) (lf 702645114753925252)) (lf 846777897163456660) (lf 132505178595529) (lf 1085498367650955440)) (node (node (lf 837756402579759250) (lf 139653278580836) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187757) (lf 122610245001371) (lf 3260675)) (node (lf 2885984291) (lf 9445602264933595480224) (lf 8265145767599913156766) (lf 3350935))) (node (node (node (lf 79790579942186610048679940) (lf 3473789) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 368677) (lf 120410416439491) (lf 15973834922)) (node (node (lf 118208171548823) (lf 126456051843126) (lf 118208171548823) (lf 118208171548823)) (lf 31339772715033) (lf 1531274456747098180) (lf 17249018041)) (node (lf 14832345237) (lf 69823350956091) (lf 6510321693) (lf 3162383)) (node (lf 125906229469349) (lf 5167947843) (lf 9445746397716005191888) (lf 3408201))) (node (node (node (lf 1433735) (lf 2031749) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 14832771277) (lf 69826572574767)) (node (node (lf 84628054144109948558278664) (lf 128655746220096) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106115288604825) (lf 999917878962077846) (lf 1720444884026638398)) (node (lf 14966595743) (lf 140200686117039) (lf 53332690034767) (lf 3195163)) (node (lf 96218610196643) (lf 56630151028807) (lf 6778560549) (lf 3490133))) (node (node (node (lf 1812111379) (lf 100065759117336) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 14966989007) (lf 140203773485287)) (node (node (lf 7969822190145161560200) (lf 123159932829786) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399583387) (lf 136903762043033) (lf 141304358904033)) (node (lf 87045020344130017658339344) (lf 35738356260897) (lf 123710025195735) (lf 3162411)) (node (lf 31338833158153) (lf 8486430125394151096454) (lf 130857387475110) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p2458864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10060388498812f007c04b41c7848a071a1ffc03b137500ae01589e487fb00ac4f143d380761002146c03b07f90a2e01d83fe809300ac1e94035806a012203cc0790951027e03c84aa804f009c04f40a1804e028203bc0770519064603b828a80eb01d40c8419780ea065a022c0350089066603a8198808f00d4023419380ea064a4b8c03b12e1032e01b80ca819b00dc06641f3807207ca067c037019d0f3e01583ce839300a40e4419580ea06520fbc03903ed07d601c81f487ab00ac1ea43d180560f421ebc02b07ad070e01481c2838b00a40e241c180520702520c459148127ae01589ea953b05042ac8a9b80a60cda54cc04301f92a5e2218520952b0fec2ff49778b8a16fc0c7850a904b20ec41289769527110c31e4a9188861a0431e4a8f808610aa546c443091d2a2e02180fe95130594182473f8e7e016a543c4390c792a162c186ea9507096c12c82a295030d3c3fbc56d0db51cee02687f70e751c6638c800694ff08bc18147b3906a1eca53ec62f0a0a1b220e3c1a9038d29ee02180f494f307642ea85ee94ef08c41814a758b261bc2539c2890d3929c638684a70d4529be251869e94db099431f47b790661eda535c28f068e0be2534c94b0db222d619f88b486eb07bc15b437386ea018c1b94a67907a1ffc2a186cd025a16b2532c34f14c715ec36d4a61946a1b6252fc16b06ed297627289fe94b70d6c05e82b091bf234c18888de94b30aec52bc28f14ab0cec1514a53904a1aaa4d3c039134d294633e83690dd1293e13f867d0d45280627584af140129361e1880a94970dbc3754a4984c21a72523c2610d41291643780689487059c2704a078b96173449049ed93da281c501473f90661cfa520c3b3089120663558a0709991d5641988188167016c059874510361d52405c4bf1016178251fc0d313f528f61188642947719b434f47db90621f6a51cc4450c79202641888088eb320c43ac4a35946a21323e0c8310f8127f61ec89fc946f174c3308a128f271ea43c94a35902617b2519c67f0dcd27f64fe863c94630f0c2634a2f85be0e623efc6f30fbd28b626685ed0fd3204c3f44a2b941a1b5a514c1e30bed289e217863c944b0cfc36c47438e86016a382c7050d412006401880094470c343664a218caa1a8250fc68f0c7928764e386cc943716b436688390ff90dfe1bf85ac94331a4c31e4a17901a1f5a50ac4ed02fa16b2509c1d50bdd284627584970b551c8e0ea86ab0bde1c8c4124a0f90961e3e418878e941b212c408c8311021282e06082cf01f9282606080fc940f1f9441d882492b312b41f083c3099a256425f4a0586721b6a4dfc9bf13f521e643a86b110f1280e05684ce94030f0c25f49ff895a12fa4fec6550bd927ee25684c08f4f07bc2ff472b8e561e9a4fcc6610bd927de2b386d693eb19842f749f3858a0e8a4f8c0ad06760a924f7c4b10966254a4f6c28f0d551cd632a869e8e3320d438c47338e6a016a38bc73300991c5638b8714903b0f84266474780b619ac3a387f710391f2641987c893d70ecc22c83d486670b340f4821886630ccc19849e98cf207b42fb49e7859a0aba4e7c3fb139d279623083ce93c711841ea454f8aa2153a4f0c35f0ddf19f437749df85be063c07e49dd8a06171a4edc3f30be927662c385be93af18542fb49d58372274e0ef82168f8720843e149d187e2137a4e7c6770be927360f782b29397072c15149c9868e26ba4e3c983106d25be337896e938b0d0436d49c392f213323f3c8310fcd27060df8216937f256426647e3908e1f8a4dec80d1009268e1f085ec932311ac4d1498985b226223fcc023003e26423a4c7f90e43016c39087488fb31f6441d87fc93770ec41ff48458cce1b5a3bdc8310ef51cb6422872d100a17824dcc35d13151c9639287da936f172c2f849b586a20ac24d9c1e90bed26c61b38304935f159c36d49ad8b3626ae34486e693530fd42fa49a784d601a24d2c35b0561268e23686d6934315fc26d499f894e18b435248079076201a4bec97d109d1e8618683048f171e2c42387a08ebb20cc3ae499d8db611e436c499b8b121baa3afc8350ebd266626684770dad265e14483a0932b008c00f84ad09851df618886cc8e4f1c9c3be49938b22110c29449918a7a131a4c7c3f909c120e641d88388e471c8c407498d8ab6136a4c5c2c50561262614483a2930f111429447df8cea1b9a198c33100a91ca639487de9017202c41087dc930b20ec3ec4983908e21124c0c59309c125fe29786cc8eef20bc3bb47978e5a1e5a4bec4090f8b1ca43e2497b87ce133423c85ec92f31f9c418884a8f7320bc3dc49778ba61aaa2b7c4b50ade0f9c266497590a61ac442e480d908e20324b9c3c30bc125c6245826f00d125be37c86e692db19ec4b5c6f30dcd204e410881292d30c04294496786d616743784965823a14924b1c0ad054925860ea82a292b325643f1495f89c6136449e495d8de619bc374495b8e461f6426049598e5a1f5a2a7c54f00a91d0624386428e6b1d0438dc04d0e361cd24abc6570bdd1c5638a800692ab11143214953800e013438a88330e652546423878a929f165c290494d863a0c124a5c3470db125261fa84d8928f07640ed8945800e016c38c88350e81250e3a0805a8e4b1c9441e4941876618f249fc0c109b924f647d84e51221) (q (ReplayFast.packedGroup 6 0x524276853d0d9a0c541898ae110e6218c429856d0ad62b4c44b828f0be61b6442587db0f1e0a9443580a5039a07441df45f39146159c44f856b0ada21cc43188530be6198c4a14ad39146159c44f856b0ada14f43be889b0d9a0c54189887310c6214c1688add0e36250c2f986d9109620243ed86af0ccb21cc4318853114a1fbc4f788ab113a13ec56445f38caa19a4332865f114e22a4455861315a5052629e877d113621f4171814909c613ac44e86af0d921fbc31488aa829321f429e86cd062a0c4c3be8ae110e6214c2f9889f0ace12b44d7884b109e1f6c3f3880114ba133c2d6845509521dac0a4817e8be71df444d82e30d9a0c54189887310c621d442988850be613fc44b86af0d920a3c45287ef157222ac40389850c5227bc44e4ae18a7a1b2c175833906960d1c1a4833f112e197441e88371082210c3ac8983100211b42768aaf15c2230656f853d09da16b40bc886310e62abc4604ae190c60d241a588730e861d4c27683470a7a159c56f8abd01c30c5404a8179026202d40704adf8ca22b6a55ec86310e623064a188530cc72b7438d446d91360b44439886310ea21f42f9889f0ace1394236465d867e226c1a3889705a20d241a583390a7a21cc431885305d61b341868313062a0e741cd816f118213b456e871b128615ac2d687fb13061b5c42286550cc6197445388a91156184c31f828705022af256ec64f15b71abc45248c1867e226c1a388970a7a21cc431887510fa17cc44f856709ca12b42d687ff0ff61f6c3f3898313f6133c26689f700fa11dc4604ad38c7a1a6c4e789a915a527be55983c30c9e06c44f784be95b3172c30385e08a83004403544b9900216b224ac541092901f603e84b9099d2b5e326840095ab19844924ad3887a01e2041c4b90106133a568c76102152b3e0a585ac959b13fc5294acb90261cf2564c6290d9126662bc8998938715e44e1884488db16b436b85ab02de11b41ce83a10e7e09243b38335024605fa557c56b155d0efe39f83bf1285039e04a80e6958f075444b4ac58c2a26a21dfc717077e1c62561c5d10b9e1c62560c56715552afe25884b30e3102d604180b4957b17dc55dc1ab046523061a588c095731e3442482a50db62636051898c8be70b8c27f86c907d2030426d84dd05620acc2c885f306b200440fa48fd895a23f255bc1ef07f62a9a55ac1010a492ace1e1860d097e1a9c4b943bf89620efc25f4ab194a6230a557c9910b552ab6113863e955712b42674aa9895a1d8a553c013001e00e2552c03d08192a8e48d864712612a8645786ad11592a7e1fa861514fb19b42fa4a5b896212cc38a4a538182136a24ac4950b5527d616789e581820ac24f1c929092e23aa4f0c6b30d5e24da4ddc491080d239627284e711c90a8e14782bb054523a6307862311d125661a382a4928f124432a869a910f11f403c478b86960d2439945b1851e221a038c07100da16c213bc2770f152466323893291830d2405948b59052221e3d5884890ff05fc254876a8a7714ec43dc3c5097d21c62e785d1128921be25a84ce90d70a3c1514869922214bc482486788fe1224215486586760c441c344198832107434f4069806a192c03448619182192c45e485f84d209b40d6485b83da17fa42cc91b10af192c4954847846218fa41dc4850c7920d630a85f4906700ec01b84dc9063174c4fa482b90561b6c41488b4905f059408f482d925e192c48f482b918e27144594803900624a4325891890530d1c36d4827891a1a3c411c0630b452086488888309e223ba039c169019d009603980249037206c44382bd10f5206e16082bb10fd200e324864d122d1fd606382b08fe3090c31f47ef8c9a22923f6c051023d1fae01d80390bfd1f2e43e82d7112d1ec619d82bb070d1e2e147833b05760754151878b070d1e7e27389588037216c00d41c790c21fb2035c85f0fd501a642c87ca808f21543d8403590ae1e7a014c029038d00960128034808b0094022403f804a011a00ec06b003900b6035803e803b00b400e403f805a00fa009c01300d100460088068801f003c034401b90d6006a3f6c87100351fae437801a8f9721a400d47b190ca006a3cfc8670035017e02f801a80bb017400d403b8076006a01cc03900350186030801a806f00dc00d404d8f3e013202dc81b00b512a640d84a8800f206c0034299905e0a6224dc82f09351ebe41787ec8ee720bc3b94753905e1d4a3a7c82f0e9d1eb641a87ca8f0320d43c0474d906a1d323bfc8330efd1d8e41887628e6f20c439b41a5906206923d5c83b14a51ce641d87388f5320ec3f8479990761e623a2c8470e891c7e423871e8e3b211c38e4789908e1fba0abc7a902ad04c63d481308eb71ea43ad476f90061fd23b6c8030fd50ebe41083ae8d5720b4355476590561aaa3b1c8270d551d1641186aa8e7b20a435543af8f620eba39cc7ad075d1cde3d783ae8e3f1eac1d742998f120a620d2c76f03491c763b681a482af1d940ab41318ec604c202dc74500b5013639e804c89571cdc02644a98e720132003c71f000d126e38e8006806300c44a342e585ca29f21f4c2cf14b509e638089e080df01bc13c417f80da05fa0c0c06d030106de01081b6816b00bc05a41dd806207721e3c03307d1010601183c6803b0074020403f803a00fa24cc0710935) (ReplayFast.packedGroup 6 0x14f44ff4b2d888619c431e4b2b8a422ca6246863c829b1a142cb86f08297052c0a686da964f0ab42704b258de21a4c3754b23859e03044da4b21818213e44d0436786ce1bc258fc26b03e92c7641c87a296371c041ae86e896330a4c25987aa962f11a424c446b8b6611ac2004b1589d2280a589c5330d992c462578533098117f60f385fc961f19bc3894af186762bc2586c22f0c892c2e117836906152c262c686ff0dcd0f762bc83dd09992c1e1e0849a959f1b6c4ce857c946313bc5184ac98e122b2242ac2650bed0d3e0f985fe801b0d3c05482a48017158436d851506720404182400990aa003400580090d6201aa3ceca23060915a62b48ace863712a43ce831a960b046c294863b06152c0e18e83028caf195c2e9872284c7098c03b434b86961fda580c6f50dcd2bfe27e84da944307941ac82b48ee308bc31f45d9930a1eac2ec84be8e4f16344b6440d94b61dc40db42018b96075443587910e4e1f0c4098201081a17bc139849114412bf62e785d10e291f663ec85ac8037193400d4afb878a0f044a94af98e8a20da57bc16306e12bd6314842c95e70f941f3894495e32bb41524aef87620f4a576c7ab0f19091e182824706152bae0af807495d31494294814108b60152165c2cb055d2b9e0b080ca92af174c4ab4ae58022004c01b4ae38aea2112570c66d0bed276625089d895bf12bc28a4add850e1a8211dc19f0476088256dc57911f52b5e324892a8e531ca43b2474988220ec41e8457d8e9215f2569c3b509060a32566c58b0b0e2a9a55ec033005e1342550c04d0fa928fe323891a929313e4529414989ea2522025c04b116222144518aa1115a28fc384889b067e2af42ad8567113e14f43be884310721cac05a887d159a052415d8896957b1c2444d833f11462af436d40b5858202d255ec849107214f43be4aab8a8629e618a86cc947f2a8445689ef115528d63ff8a67092a1c5a4f7c64d15b526963f387db147e2aaa4acc4fd14a517562ea81cf0bdd23061d9845907a121fe257851290eb20042d7487187c2101a3cac4cd0ccb1994203476b895e12fa161c2c303011d6632689088ea720e43c646a78cce0f7c51a8844896f12dc26646658fc61ef232fc4ad099919763c487fa8be70cfc36d42f585ea14821ddc531077511b649585cd1235119e323892a8777040c28a43ad807a102217ac1650a4d0bbe0bf82c380b61daa0ffc1f10bfd07f60f582ae83f71e643d141d18a5a24120e6c2f7034b087431f410789c624f426d80c11105012e550804b116103863338a7881bf0a3c4ac40b5867e1352052c6db06920d2c36685ab155e0c4c2288732809721cc42988a30a7a012c4508561095e22b4052884b1092213c41c87a910021b343be85150a2609042268315020a0bc402684a90ec61f343b583ad0c6e10c423385ab0b5e13b40bf40a5914212bc45185610a7a21cc431885310521b6c36b889706720d2c1a4833f11361abc45280b50d9a02941208add062a0bbc43e871b0a2a13b44a187890ff62aba05ac83d106e1e2428a8513020e0bcc23988710ec50296168887310c6214c36687ef04822b74186831511560e741cd871b0502060c4a184650cc5012e451853d110a029445680e109da0afc44b804b1096212442788090fb620e440086cd0cba2b4c1868313062a21d2025c8ad110a029407082bf112e0b0444d88a309da14f44398863039a20f442088430fb6200455780b5135e1b6436d889f0d5e15b40e888a50ca21cfc2f987cf009602540bc84c70b660f0c56b40b58a7a13b4557834b06922304431834b10e60d243a1875312861d643ed82bf09da14f4429856715be2af418a809502f2130409886a70d522afc17a80b501be07fc0fe81a4839b221405280e1057e225c45184ed115a197456986da81c322b405282b9114614f44398853110a21f40708897057607344258849109e20243ed87e7107220043668313062a07ec44f856709ca12b452e84cf0b5a1154058887e83f714f427f86c90d5e1fbc33288ab09d618a444e41cd814a221445180e1112e0d1c147887d115a0ae429e89af0db21b6c44f855b09fe136c36486af014622940e6883d10121f6c3c782a903f607544538619113a13ac55941cd8d9a0c4c18a85f281c321f4456853d10e6214c15080e1039a212441c86cd0efa0c4c18a82c315ba1c6c3ca41cd935e1b6c44f855b1599038629e86cb05d60ce41a58349067e197441b88411306200423640d38d3618f403cc45700f10296451853d10e6218c4298885115a2b84069883d106e210c41c87db0eb21e3c4c1872b135e1b6436d899d113e156c2b6814910fa13b426a889b01c2225c14782a510d62ae454180a5039a13ec4a18743157e126c44e83bb097d038645184ed113e15b429e887310c60a840e887430ea61abc452865101c217ca26ac31102fa0e220e8c2d10caa093c334865f114e22ac30986c90bea273c26a89a50cc5052656684ff112e0a3c55c40d3914622144568ae10a7a21cc43188530d9a0c341898315029213b40e886db1096213c40487db0f1e20042d685ab08a21c5c43a8897051e0a9443580d3039a296c260487590a621cc29e85ab08a21c6c3e885ad02de1df444d886305a20e741ac835b0cc6119435788a50fde27bc200466390ea003c0098011008d07464518885115a))) (q (ReplayFast.packedGroup 6 0x1a723a3c6b10ee2226441485f3112e226c1688a6d055d0bce35886ad115e14cc21185ef106e260c3c486db0dae144c28a842f020218f445486590cc20bcc45588a71132184c42a830a8bdf1ac435688af0a661abc452864b16261934454830d11561dc431f889904ba1df434e889b08e71b0c1cd44238d621ab445786af114a099c325863f11510b8635884ad0d5a22bc35788a50ab60b8421188b10df616342c785830dd2198c450836904ce0db41af85331132225c44d877d051e20f441b87630f12173428988a9085e1912211c2e10ab61ac435688af0d5e229421188a70c9a22ac38384730d4217bc3a386c10c5222743cf852b0a661724450815f0b02198a3a3c55b05c21ac421188a70d5a22bc35788a50c9a22ac38384730d35199618288988bdf1ac435688af0d5e229432688ab0bde1a6a301c9c70be517be35886ad115e1abc452864d115609fc44282811136097c12e82610d860abc31f8897115216963308b9488e712b424884a7113a139c1e183e10c0a1992211c2e10ab61ac425686af114a17a45d787070c2617dc2fa83d90912108c2c286630c72097c44286a30922129c44e84e7078618343ca44238d621ab445786d30ab612b426488730d5e229443188a10b4a05140b5816517d614cc348863505ca20dc589830d0d3a18fc182824315750b964c187890db61b5c289825b08e61d1a170c6b10d5a22bc35788a505c2192c32688a90cda22aa170c55b0d621ab445786af114a229c17082e511622fbc5ec42e58d62229c35788a50b96195435688af0c9a22ac36b8707109620442f683d907c222742808629094e1b24211842b0bde27ac32588a90d4a19cc3218243041e0642170c55b095a180430286030c0e227445588850a021c1c17286c910fa0b5417084e9112e226c50187e710962fbc4e288b097df12342c7867d0cc517be25682d105c60b8444b887d110a07542748a030fd217ba57ac8790c52129c2808ac90b7e0b8c170804515ea10ac1d883fc97db1ac435688af0d5e192c4524beb8c9622a25f4c899051e225a5f3c45b089127be35886ad13de22ba5f2c5290a4204e408f4be3809e15625f0c8d50c9a233a5efc08d023d2f5e43c86eb176e1b9a5d7cbd70d5e1ac45d74bdd9136225c43e889917b70af419d84d497b319344554ae590f2003c57248ff8a7a14cc47f4bd78d5a1ac44574bd588be15625e9c47b08ae027a5e8c9eb0a52148409c84610ab12f3e0f282ae979b06540cb813b008603ea5e5c2670c7d2f261b68bc4978f1a143734bc58d0e1ba2332c66510392f0e137868c97830fc426c4a178bda285c4ff4bbf90f20044009800f038d2ef61e98bbb885210ac22e83d49773098410c4bb782ce25c25dac8f50c9a23e2579c04304352a9e0218218934b09b448e49638192136a48ec879154d195e48c891c8c13182432b4555857a258a2a9c55300a215520dac021036900ce0198af285df13a44d2410789da041a036c06d05dd2ece246883a93f3174c4fc46398cf218e25d8c67f0bfd28861668a209577099455d4b9189062e42573c08d15cd2ebe3f788aa9233246449649db93b61faa5a4c08d16911fae43c800f002600443f549a790f2269a553c011154d1f863ad87e0975b0ce436c4bab868e21aa5d4c53d14b92e9e06082c905652e962b58844835306a40e143e389360f8c2f64ba383c20aba5d0c51f06092e7e337870106af0d5c3744b9d80320f52072c0a901c9275e33a89d69737283436e40cd819a1ec2577caf515de10aa5ccc5cb0bdd2e5e0e481ac958313945604b958682172c30381d516ea17ba5c9c56113892e461da828a971f005408f41558db605542674b8d8632151c3664b8b944e144a5c4c5d900812e1e3588662970b02ac2bd84ce93331f8c4c1899892c70d044b14b83888a14825c0c1730b5908f611e838684170adc10582b096ff05c41c44b7d823a0c22550caa108012dee3e8840096f32c741c44b77823a149a5baca0d0db12dce3d5878d12c52dc607f80fd0112033a5b7c42b15de10b25b6c8b311b628dc46947b185662c7c15841fb86760a3c3d881fb05ed0c9e192832700a92dae3b7884e9587165408c852482a31ea42898adf0db611cc0a8807f024e096c02d874312861d8424d8ac302120a543d546398c2e12560f385f6892712542d585ad092604b439942f3906e1e2441e85150a260bcc31c876296d30fbc2fd4b6786c21baa5b2c6f716c71a2c5b0c35f0dd12d7e253870d0b912ba602688170ca512de0bd853f0b590e961d284b6801300245744acd80122b32572c00915c92ade0048ab6954f0024553405f8012017a02ec00900b900de004803680c300240304039801200e2419c009106500ee004803a8fd700243f5433180120cc22a7c0090a9d0156004805496bb050409c830696b715c436b4b5988b2111a5abc5670b5506d60da81b112a52d5616682b496a703241584b518d061dc25a7c67f0dd12d3637986e8962f1f44552c03d154a2c5c2044b4b8cda18f25a4c16101992d1e25a855d09992d1614584e082af041419e8156967300f459c4b4382ee02540984b4181920ada59fc57910892cee25a8b3a967b198436c43bd877a173c2f04b3b8ae2133a397c4a10d3500b6397802c96730f6c2044b37868a1cca59ac5710db52cce37986ea966312d42ae84ce965f) (q (ReplayFast.packedGroup 6 0x11cc2118533114113ee3588079113e229c1f084e70d5e229430283c317da22a40b285cb0c7a0bcc32a8a1688e71abc35888a50d5a22bc328864f114e2fb4454816513de22ac4b788b100f2227c25689c30b9621cc4298863085e108c29585470a4a1c5c023873f11320d243348a60884712b42e589ff10161f5c40687e30e8a1c7c2f885ed09a2068412c808512890f7e3588079113e229c5f688a902ca27bc455896f11621abc452867107b61e7c2b88a9311410f6e0b286b117da22a435688af0a660bcc22188a082b71ac44538bed115205944f788ab12de22c403c889f09ce12b41f089c30e0e21cc431824f0ce604dc2b8857b0e7e18fc43c86b111422fb445489ef115619cc35688af10e6214c35788a5044a193c328863d0e2e10f4091805480f31ac4453815b00f10dd611c806e82b7059427d84d907da0fc426d86b117da22a44f788ab12de22c435788a50b961ab4457815b0c7a190c32a84b90cc603240b080c5112e14a441988a1046212bc44c85b11295056e0b284fb09b20fb41f886b113de22ac3148bed115225bc35783db0c7e056c014837515921b2438388a307be198c117826504ba2264109804a87bf1ac435688af0a7a226c0b284db17da22a406480c5106608c444c8bdd163a1df21edc16509f613641f884db01461ac45f688a913de22ac4b788b10d5a22bc35788a50caa12e431d8663017e03240b0816710fa225c1858899068e0a3c4a5884b0f1e0a9415c82bd1592226a1bac16509f613641f683f109b61ac45f688a9017e02ec331822d1065056e43c86b117da22a431f86af114a1ab445786510c9e059427d84d907da0fc426d89ef115618a44b788b10b9621cc429886305721afc34d869d09460974121844700aa198c091810f019203140b387170012225c41983050336226452d8347051e1eac55c407990f21ac445389ef1156059435688af0d5e229444e83c30c0a193c328815b114613ac1ba86c10d7a1b1427f887d007e11cc5c884e107b61a6c23d807887b71ac427586af114a18141e18bed115205944f788ab12de22c42e586ad115e21cc4298655097219c4211863b0cc617b45cc8145019205840b383df07b6225c185803111322c64424894a88e71ac45f688a902ca27bc45586af114a172c35688af0c7a190c32a84b90ce200a433184230bda2e641ec81cb09c2085c0648ac71109108e35886af114a1ab44578bed115212e44f788ab0ce2198c32a853d02ca25bc458887310a6218c407881510262614400884d097e131c55786d9095e025419c878b11422c1444c43758d6222740ad88a309d61ab4457853d114e1abc452860507862fb4454816513de22ac2e584db09b20f645c8863d0caa12e433885ed0cc6203c0b089850a5212fc25788a082b71ac445386af114a227430283c317da22a40b289ef1156172c35688af0e0e13dc26d84d907b22e4431e8655097219c42f68663102a02fc0ad87c510fa171c27789ba85530d1c14782a885c302dc02e42d582ca1ac45f688a90d5a22bc295853305e62284292844502c204641ba805c82cb1ac435688af0d5e22945ec82e10d620b5424686af114a1ab44578bed115212e4331816502be05ac23986550846156c337870911621b5c42488390d9a0c341cf83050512012c44c42e18d620b5424686af114a1ab44578bed115212e4331816502d6108c2ad889b05c2225c4f788ab0cde17bc45844b98ce62f62170c6b111361ab445786af114a2f6415082d5091a1954211855b0d622fb445486730cde11cc33188b1114605a40b582b10dae1f2c42784ed02fa12e216ac6b117da22a435688af0d5e2294326863d0c7e1fbc455848505c2198c0b486650e8e225c15886c305a20b5434e8855848606423a3c66505c211cc35886ad115e1abc452864d1156215445884230ab61d1c44c804b105218ac4248a7310721df444d474790f21ac45f688a90c7a1214170866302ca10bc3f7863f0d5a22bc42a88b10846156c1828229061a1b3441b89830f12271444d832100aa10f443f88a08ccb1ac45f688a90c7a1214170866302ca05a435688af0d5e229432688ab0fde215445884230ab61afc38482b11136225c2f7c9c5109220e4366877d061a1992170c6b10d5e2fb4454863f00521ab445788a50c9a22ac42a826504ba08bc44c82e1009618ac34e86bf04250b8635886ad115e1abc452864d11561fbc42a88b10ab62fb445482e10e0e227c3a3857f1092228441c85ee975f16d43504a0383ca279a42fc087021121565d786f90dd21fbe0b586b117da22a431e863f090a099c331479583c6085a239c6b105c211cc44f85870cc51b7e1a387ab10921b7a211c6b10d5a22bc29e842288e71ac4170858b113d108e451853305c222842bf889e85e71ac435688af0a5614cc29088a0808f21e408e81150236110c21e84450cc60154023822d0c7e09bc42f824b0605068e0d18220826f1ac417086e7116204dc36d83390e8d04de5e588490f32212c3f386b1095a0b8437388b105e62284211852b0a4a148421e813702021ab44578771113211cc44d833f0622069417d447390f211cc1ce839b031a09ec02a413790f204dc31f822500a911ce25682d105c6225c58a887c88471ac435688af0d5e108c5f688a90ee222643a3884910721b343f7877d061a22ac44d828108e6) (ReplayFast.packedGroup 6 0x27e260ec64b126d30665038c1915ab2b544954c0f922e198448a45ef981e00642f78c1b8c52187c02445ef8bc6303c00c860107aa27ac02480530c2a18b42f74c198db2305e42588090bc2246a416c82d127517be51e85270a420c042ad85970bde06b40e4896f8d6a216642c89368bdf0ce40e58939124a17bc4b789168bdf17bc330892a982b192c48d4c1383221c4435048f787c223da476c92307c223b2503ca07122e174c48a4c0f8bc6303a56bcad71261304647d85671221303e4f58a3d180e303635a8078981714f44844c09947a301e401865682b722ac0ad88a8980b246c01ac9310c9a24da00dc01b0069300e02a843d0c79108e19384228f8b0f8425684070f8a1d9219ac05100a60cd2069c70d01a5300616c829e97ff0d641d04bfd8512185c10c4bfb8ce219cc5724bf993fe12fc25788f097ef0f242138457076d1e560dc879493bb129c4ee4bf5852e1d125f9c67f0de12fc60de829e97df09ac0f94bed93d6109a5efc0b905d12f76469864911a92f6615685fe969b19f45a64bc184fa08425a0caeb0b3a2d023e5c6890f952ede1fc803a96832bac2cd800e89ef2cfc15b84f7148a2c7401b4b3f86de2d02564c3fb06b60d645644b1d87f217fa57ac35106092bbe246816b04de0042073c17701cd2bae06384e0959b0d6c4d382c506b22b941594ac980222a82563c6830d022b92562c6770cf22b9255bc77309552ad633a87010dd92a9e222823295430fe41fd800f007510d621a848f08ba0eda544c77d05f214ac55a48a38622135445187a294e70b1c5e74a618bee07c44ed4a458d121a2c5724a2b8e261b9a50bc0250a0e03ea504c67313ef09fc34f407784be01da4f7c2cf136926ee1b086e88d3314cc28c432d8d320932195c32d065601524bec5250a42045421e805492e3172457585be92a70bf417d8295052e0c54189895292df19845158830914720e44bf489d845a004243fc5ff0bee184414643218d2e170a18fc321063e015211ec241047921f63388673001d07460e8891090f321e4566486390f22ada008c8790021003e43c800e802721e4009433190f20cc22a7c8790a9d011643c8044807f21e401f485390f225c202ac87900a92136120831a902b002445686b7123500c625884b300611fbe43c8303060a08a408a80548f970fcc2fc474785a6282238fc2d313c9150643c80130a811b2643c85970b322912193c879064d1b1626c84e109fa032a361c879056617ec5db85f68d7f121c35ec52913021484332c13902c1198e0b58a888c8f09b40f945ef8dba16c65068b988467190c31e8269046515a6409884d0cb627da280c483076a111a27fc019088208d227dc54d021e149227bc0c7056d11ce34586f082c305845ef41e382d6078a211c11506110f6e114863e85e7161c5e042d58c5a2a9a0f1c1630a4905963868a7282b7191c45240d3831e171a062c67b0dcd01e645680098d6227bc45580790c262fb4454866d0bee29f40b2896f1162034c00486bd0e0e228c2b3889f139e0fe426d863f04ca06ac3318047818a0172004c6b113de22ac03c861317da22a4336869b10f21ac44f788ab00f2184c5f688a914fa11f433685f702ca18f431f869d076a115c13281ab04862aec223866300ba01540238525001204fc182813782ce023a069c6b113de22ac03c861317da22a43368137113e273c562815b09ee1af4069415b85aa1ac409b889f02b61abc45289ef11562fb445480790cda2b1444e83c30c2629f41fc83d90bee05944b788b109b602fc06480c510fa225c419884703c6226444288290c1a00f44be42d580f21ac44f788ab0c2604dc44f89cf17da22a433685f7039605944b788b10cc618e43b881f11132225c414804b068e212c38384f70f1e1b2415c886a82b71ac44f788ab17da22a403c866d158a22743098a7d07f2273c2fb816509c613bc26d887d017602fc41981ed0cc504de35889ef115601e43098bed115229f4336816502b6138c27484e509ce21f4451889d0e0e04dc1f984a70cc606142e3415b8d622fb4454816513de22ac4b788b1095a132403c861314fa0f6433686ad115e1abc26687e710961b6c19c815b0a5614f429982f307b6228c45083b50e0e04dc292828d0cc6011c57a82d51055056e3588bed115205944f788ab12de22c435688af00f2184c53e83d9095a13343f3884b0db60ce436b87e510722614336887310a61abc45288630846176203cc6b10d5a22bc5f688a902ca27bc455896f116221cc42986af114a218c4538079113e056c29e856709ca1e7c1ef89af13ee2cfc33484730ffa2d5c2b487210faa12e6327840088e71ac403c889f17da22a40b289ef115625bc458815b0d5a22bc35788a510a621cc45383df13ee19544d7833909ca159c29e84ad0b96218c4c288390f56108e4ff89fb0d9a0f040a8830d05da228431e8899008e0c121efc53d0ace1e7c27284ad1096212442787db0fce20e440089ff13f613343668b57078a04bc1f386511541056e03c86b113de22ac0b28bed11521ab445786af114a228c383815b113a18a428084a70d92171c34d86a5097219c4331818515de21e4107804482b71ac4451815b07be198c0a286b1114e1ab44578bed115205944f788ab12de22c403c889f09ce12b41f089c30d5e229430283c310e6214c43184fb085e)))) (q (q (ReplayFast.packedGroup 6 0x21844a5888883931f04408888f080e27e441881c911da23e20e4c8110f82125c0e481d507c2223213bcbdd0e0a22ac4538885113609dc44b42e38cc209ec50f42d78d8e0b5c4b8419383261ab419842638ea61df20e4c8eb1006222a0c9c06906621bec1dc85e307aa01240e4805100a61074314862f1232236437e86b10dd61ba419a859904c60e6c1cf82e30325236637d88e30d6218c445788d9107a1f6c52e8bb48c6318c448748e38df61ac448b86310a7a22ba310c8e50c42238a48bc9330a7a243a34ac695124d1bee37d8a848663178c198490b930a27fa301c6030ef923de3be89c71449237e0ea8a5891b31b343828898912b02f45724301912a283418048c7815a037a462ca0d129522fe2bf8c209177023401b48b98682231a44ecc11127109ee2218b2a844b089413d824c835b22740d648b7806e00e45aa48b388862ca2438c4430b0214820d6c63f134a06b43474407924223ac4f188f7080d202e47d84e91105125e45b88bb1172125c45b8871117d1b4655b81b68b4b0a3c46143318b4a0cc2044c089006d16961fe89eb0b4a1482198c33111791a5629e890a8cc318f413486428b4b0ff41ea89eb00a2014c2d2465b844a18fa32cc11900b9006e008801a8c131a2c0f385fe8aa31bc429084871481107e463834111650cc61fe85510662107c33986710c11107e20f83308c37227431f45a58a4e20bc00a82328aa327ac17a43d1821e04641e88054856f0adc1578bdf006d107e4f5863c87a32ab402e41eb85620abc01b81eb15c90cc642c832d8d6a22b2194c91109da220a180c8d9124e24b4462866112950ba6230852082730a0435040ff8da21b3432588de80d3178c03440a18142196c32c89208143248c330892880d304e448b80ff014201a423083d70c5209863568c06838b187c31483d08143178c09c8917014203fe1d9864311aa2504180852902d6202a050c8bd122e0ecc09c80690d2a153c05080cd8452190a050c695027201a42a783290aa2152c23083d70c5a185420f841d0822245c1d883b30032098405083530662004c35a848d038a14a4180832c8143247c2d2861b06f2006400b8365032a1ad405080ff05d203322d2c363123624e44958893124a230c2d288e08d2b04e448b83b3125e14a4180895510b10cb6196824d0d9e1a542478012925f245c0b5885911aa25043388012923f0da41b580130b2e19ec247426182d6098230dc61b06f2059c0b584de8c370d9426c85910022186a48cc59309b1245e03489158bc60ff2486c16715c904e62f1813891e7232c5d9816b0025237628d863d091a1a3a465c017088a232a467c54d00a9232613786e6835b06b402f480b891a004a09cc13900d223cc28d88c902d60ff45d980128eb3059c0b1808f00b91b9600886e48e0b0c4444d46e5977e003c00d46d1919e1df446e46cf84de291a318c759122509860328163148214a209cc06908c20ee44f581c908220ff41eb8017083a107c09c890d0a521ab430086d102d6153c130801306ee123445e8331850e1c12130c54b0a9e1804137826b04c217fc36786310ab609bc13585ff140e098413383390dca0dcc198824d035e24e460b86da8dcb09bc135816b00ce168c2ff8261067213741558211035e306449c46cf8d9e1a82368c16b0a96153c29586e50b26165c00989a704ce09842ff8a070da209340d786ad127a246c47d84ad10152436034846107ae21643148c0691e701a41fe89eb002e232e29481398272058c08f40698bc6232c03489eb0c860c0429348db8c52186434748cb8bc6232a468ca97001d232e03489eb11962324595860993d61822464c26f0c7901a62f18068912b24b44628927146e22522f7c89f1156226444b88a9110a17bc4534833906624ea444c8d116da2222447c90f1216243445d8803111d2246324893081ff03dc15580fe906724bc32489348fdb019c1b8461b8b22004c007883280d330340348c06869f186c1a7462189d623ca0adc01b038d01a60ad862110b201a44f588cb0672180431486130092004c29085910ab61ac4457882d11ce1fb242dc00f0a8101a64f588cb129e01a2401c1d512ad18861378261181a18823f6c84b0db518862088c070d421aec42c46098c12149a034c013001e01a45df46098026003c3f683d48bdf0a3c25686088bcb2b5c49b441b80920f5c00b87ec8823106c22e83d6879f117435041c988220ec402441bb837609320adc5ef003223240ad85e50392200c008811b02d6148c520843d04620f3c31f86110c421a3a401c26b045708ac0d641c986d20dac008415b919217bc00c83390c020f544f5804900a628f4208852102d62bbc00889a704560da41b1885b02b618bc31481c90d6a2e5a0e4c82d1122200c48c415b82d6004411589a7147a236c35a81ad039218b40ad48db947a216245ec93108ce246a448c891122a245c45e8b3d141a28da464c5e3119123561378bca919300641ea89eb00a22322469c93b123e193449a48cd8e1a1a82464c8c9119705ac0b185229193005460f404b984a012c5f045698c02187c312804b1192236c46588d111a6233446a83e10ad227e2612c04b11b117be2f185ee9847192449b4a2b86ba28aa610c41d082213622f7c5ef00ca27ac00a801907aa014460fc11f0a4d239e4088beb122e23d448a88e707c2) (q (ReplayFast.packedGroup 6 0x150228ec2cb045225545be830900d6147451e41bb844e06ea1a7c445069d19862d685ab02961cfc3e78451080118ae555878a8c531f3c200425d98261a8412e86408c4b19cc1408353175e0e7a311c0490a9d188627a89a101922fec31041eb858a0fc41f68acd03d5188626c84db07e20fb4063861b0469150e2b5856d12861c6c2a183190d99074e0e986691731187e19387ee8c33129c3868add060301540c683008c2708a402a454f887a1524231440b8a9e25f2122c3f107da031c20541a9848a06a2265cb8d166d11d600281cf078e17c21d5c47509960eac1e341598e1a063c4ee407582b204cc03a45bf894e13d42df460f86a20c0a2f7c3ed0075178e56682b08b6b129402a41eb8fea07aa2b4c0b9006d146e270841709b5126627184d914a6136c5c888210a4214a42a68160892f044c29244098e421f54204440b8c3600da204c4090816113c24c445983960aba210c4e711f510760bb873288371c3c1d1441188b224e2203c44916ed0f5e2cb80c4879723540b5885a869f0fb41db4335823a259412383050a520b2c0a0845b0ab10c0616585c50842170a16bc65515590b464be82cb8a92233a13dc4f901a50986596822303ea046c2948b9109b2138405f850c84972e4427042238ce61dc20fac01315ca2d120e4c35304450716334873e823f10fc00940ff80a62f8a066c6b7115901a608e894c8097175c40a4049809601a4024846103890286009811b0a5101a6196804b0092178c23083d70c2a3012025c04b0d5a0cb4025c5e3009601a406680a10df62f42050c1c9009211842f183d7019a18bc12583d50032005c20e841113d6012c29580690c022f44294854d02c2047c032806302b20b5c0fa85c70d8e1c2c41682b50602028419a80fe8393012423085e3019a092c4f5804b17a215340e48054819b178c024846107aa005c1eb841d082227ac0258bd10a52153413d80cd023e05642e386ff18090336034804908c2178c1ea804b17a21d2413d854d00aa27ac294811b019a301c13086ff0dde004a13dc04908c2178c1ea804b17a215344f58529002e0f5c20e841104f6047c03281590b8e216450c82d684f7012423085e313d6012c5e8854d00aa033442c42778b96268a130c67b0dda1a5c2474235807600dc26f41c58c1e18641eb404b8096012428d827b038a164c2c882350c46186416b8260846b012423085e307ad071602586ad038a16642cb827b0092146c23085e307aa0b2c00941c9819a301a0e2c04b0d5a09ec02580490ab6118403485e3039209dc1ea83d70ab2006430c804f104e237411a8b5d038907262f1827b0092146c1fe81c905971984603427b80960124230824b8c3e18a41eb404b865a09ec02580490a360ee44a088b30cc219540e481ed002616642ad852b12721b5c42587db1222297447d404b922a012602483b305a21ab40258520838b071460341ed8b22165400941c58032189430781f5079607141658568839316042c28012838b0ec400c834f1066101c425884f1002301c3008811111e0ee41e586210392248c47486951421012e02483b303da012c0e2422385020e7a025c0490766012c16886290c3e005c1eb8051105e149a025c2d10d5a0b4430f862907ae014c02483b305ea012c2938115083601a424b824b0b22004c35d86b1044617ba125c62b0b46019c35d824a892f106c16886130c52187c02483b303da0bd4025882d0822149c08a855b00d2180438486b1092e1644009828104461a841818655061a22bc36b884910722fac60586cc892f20b42ad88af11ce212c36b8beb181d012e2cb804b0025106e16886ad00920b4424b83b30b0a18a430f841b0a4d147e27384e91101125e02485850b02004c16887070766149c08a822300d21bec33086130c3e15fc314855b0c02125c2da83d700a6147c35885ef866e0c0a28fc70705021ac43508655105a1b5c42588e7115d125e383861f08221b042e443218642170223fc26504d217fa168c32d05a11166461834111c10f3e256881c8497004c0c8824a8447097411142ff84860c0a168c049076607b413dc5e310b1092e23f848d0d41088e1118269079e01520f6c2f504f61984009404b8df22942024c04b00921ab460d81c58bc6301a0d6cbeb1149012e024804b00d2125c16889650a4214944be811b05fe092c0d686bb0dd506b622c81c50886012c28f81ed0359147e22c81c50886017c347863e85a3012435686fd00d2012c28f85e305a217ba24bc049009601a43568705092e1482347c68f11b6183c46047058dfa01a40258a770bc62e842f746fd983601222f7cb7702b5147e51e851f05c5125e22c87ee80930124456440781421b5a115c489091a17fa0f6c22b03da0042198c70d12ed0b8e118830a8093245402582d116ee1ad42f18049066218a4171433180960b4435a8b770bc6216451e806a85c730240ad422b8456004216bc63d0cc21a3a168c5e313d5012e19886ad009509de0338822832707c4157404b8bc6064c19880490c5218bc203804b080e0cc42f180490c3218bc31483d500a227ac1fe819300d209dc45f82d105c617ba168c2d1092d09de20383310bc6012430c862f0c5210741ea805113d610441fe819300d20b8c30082d711a609dc18042d785ae125e15881610a4d101e3588330866b20f441b88111306) (ReplayFast.packedGroup 6 0x16b4263830d025a0244426829f02fa0b7444142cb89d6139c48888fb04c315fc168406990ee21b442e86d70db6195433483390996097403488e0833b06740e242378ca218aa0e2c28905b21c34195839a833b12943114161819a246c49b8857115a143c30080b503f2033442e886d10ee249448d862d11de24dc13088d7033a24442ad816100931564024419d8786172c275864f0a7a194411b81c5107a20dc40487db10221e5c0ce42378786172c425884910121f6c4088799033b25cc0ce84be80930124165830082c3098449b855b016a18b40278237113a03fc0b04237846e012446b80b50c5a23bc066891b078624942e5887710da21742ad81f90c02143c112883d106e20243ed881113061e5c327897305ae067425f87630a8e0a54368419d881a12c40ce819f17321b5423c895302a6188216bc8d711de2494271842109de126444188c308ea13b416b894a844b06f4142804f046e235c31688ef078621dc42e81f90c0214745c1822511c2150c5c6806b0c9e1cec0cd8aad0eea19540db872d1449098613088ac84af2e6412b86d884c302d4316855b0616098444e41c58ad615b4555862b0e2e071436c43018602015427d849700d514762958a230efa1474470461980c2112227dc4fb0c31188635484b3081a06740cf8b990daa19a417e82f700b604a45684619965a153e2a780108ab30064553454f8ce6186a2a0c70d1311147616c870d1312147414f8541004d11d622289fd076d0586292852102c2092a112c1bd050a013c02982d90e1a0cac23a851d044a0a7c46880268a8714944388119001e21f432d4541830e16f443e88cc8a3b0b7c0c783a289db08d405d84da88eb1c340c3898888b310f451e4423887a04fc02a4137866a04dc00743e3827e0a7a1e5c42300a90c2e12682d0860312942a7424d864a0a1411481bd049902d619680cd123624dc05a885684bb211c51c806a844325a432041a3823a0cd44c9830b0b2a08bc00740b5816a033435c41398686132a083c66707ce17b205ac937019a012448d89250b96224c43b886d10ba18cc20186910c0202d409c89110a7a193c0d188d70ca20884083825d11f624f41ef89af108a1b5c12d862b08b2210212ec6510b96193c29e887710da2174201869109920d3c2ca859110b619cc30d806b00f609744258849109e1f6c408883910022aac02684a909561c5c3dd87d50ea20c0433385d507c50c062e584750802126c52d85ab078213b404b84c484bb1b6c414833911860b143fa41079222194443b885d08061a4412e88fb07be2114083425d8ca2172c32784030d22132412e83cb0602199c422884b1022284c5cc88c30396118e16282ae8603244432885cb0c9e14f443b885d020e212c424884f10722004555804d0e2e1eec3ea8300820f2444327853d10ee21b442e86d70db620a4334862b118621040838459900219821e5c4c9122214f443b885d06721b6c4258849109e204441c88011556013438b87bb0faa0c043338a13159a230a180c811122221b442e84750802296c2d58763020e1692110c925019a246c44989370c66172c05a8139122219440d188d70c02193c43b886d10ba100c2ad889d0ace15ac2b683010442014421e852902c2146a180c56b10ee21b442e83390daa18ac1a3883d118620441628459173108862e582210cd22dd40e9422192861d0c3dc87810c6a1c6c0918aab062a156441e88370a4a20443cb810108ea088417d41a3863a0c0430f894d060610f40d1811b045e2cb40094301965a0d4c1aa885a84bb19c424f83f1151904e625383cb0e1a235c12e85850b02216c339813884bb129c311832b0e1a18041808619050e1954338867310b6061c4f988c3118a284a05ac635126e172c449887710da2174300850f11c2194405a825d11ae17cc301864f109621242a3853d0f1e204402684ab1222237c3e688c30a3a23ec231843308de199c2f6451d8afe1882231c5cb095a1eac14b829509360f041f2873684bb224c49b88e10ca2100c34886010796244429e864f08c6187c029843d0946097432a86710ce61b5c42d8849023620e43ce425d8e220972231c53d10ee21b442e83390db6212c424884f102220e440081d3171a013438d87d508c611943338b9511860d941b1885a88c7250c20081750b5d0f2e25386230c3e14742c083ca816b24dc024855b016a10f425184630c4614ac44e834f0a5204040d188d7067e0c443be88f7106e19543cb8641043a0bea0d1ca3d023a01aa05ac55b126e1944024887710da217430081a31222227429e856b0ada0d3c32785430a82235c3be883d10861e3c39588df016a230c4ac88828a83187c2a08bac8a8719444258849102220e40e985428a8321dc436885d0caa19a44a1871b024601542ac8aad12ca01aa0d1c55b0ca218d443b886d10ba180428e88d7067e0c442a085470a8a1c6c347884b10921e3c40888df03a6230c0d1862115b51a3e188833f0ab618d443b886d10ba267436c86690346250c3c6857b11be23ec31088c283471e64328873b0e361e0c4a1815305f6068c17c454191ae0c442ad86350b9621dc436885d0a1e1b3447b883d106e11e4334878f0c9e237c461862111f615ec25689430e8a1eb414b829508661c6401983c10e6d1476193851d12ca2e0c290806b088608c411183090236))) (q (ReplayFast.packedGroup 6 0x1d4e3a489a710a617da3a5c01300221cca3a4c5fb134a17d239cc487090617d2245c5f7091617ea19ac4ad1629087610e827084930644121824906050b8e050811b066a0b8c02e40a180c60194050473785021a72399c03b006e1382396c27f0e53079410c41a383460c220f6c44503da19cc586471981922b92385c26504d60c0a04fc42b0852117404f42a5854a037c45c46af8a522f9c29246ad8d5a1abc603470986c62f3a383c2bb110915963ed8763097e0a4c1488b0688b308c4111863f0ce2004408d830908b20c9a29dc4ad137d12e62cc836b0dd50b2e0bc85ac83eb0dac0fa42218442047458541f582360b8c031859903ea028622280a084431a1c11782cb088a19120a6c597029a110c342822088031b5c32a884685a3159c50240b5888a08c402e40078012001c49c88d7115a227435b893d124a246c05a86b5126d02d647d84ad0dca2444436887710ba14f432680b507be1b5c1a586db0cd21cfc3e782d10ffa12e45ab42d1930a20e429d8236806b0a3c45a4007800e002445686b70d6a246c01a820b8e02082c1eb86c909f60b42105c70104161baa003c009124a001c2e58814800f002449e800711ad097e10d821704be07da003c8e111f612b448888ad10da217435a8815126e0e9429e877d0aca20f442087db099620045d4853b13f60a5c14a83c307821c6400387d10ea2193420085b302fa05ec04b43a589ca14f4256877d107a21043ed87e70ec620044ca8ba913f62af41d28297052a12dc2d6871502fa1d2c04b470591aa2d321e7c979079d1c0e1af8bc48dfb140c2538a8e803f12bc00f4699895e1a62052c67f169e26b4373859d01490546373858d0dd205ac052c8d50fd501c603880a4803f007c0a8449380e2124a09bc11d026d1b961f389c28c17004c37245b78c162ce20cec5b70339074e30381d28d7b164c35e43cf89ce0f3a165c687059511d62c7847482c30a0c0b046fb91962e0a37cc1f110c51bbe2c18b0089ff019c27f43b387662d6236ac2df15e51b1e0ba85ac8d8324ac3598aa28d7f1264378408b89ce12b42e5808a8d770a3c15e89f081172b2c0454135895a04d22aac8430e562f6a13bc28f15da237a09ac28f0f561e342aa408b8b960f0c3028277128e1f12013c08b026a009a0cfc605033d1a562e583c30d1d1a4e22f86a48d1f1ca425f46658d6222c2330ca0f054d18ae3b687648c471ac444c4621834e00e2100c03d068e0afc1004601801214722acc96d10b5150e252832a8a83148433285288a3b012c196891b009200d227dc35f06c2216a265caa911f512ee580854b0dea14842438bc30dd5126603287ec892f0db437844758e062d9a224c48b0d7d108651586f0881b1a1454943d185060e62180c43d07a1006e009800f0035098620689248093033402441f586d60cd402e4049809207d413083010d920c2e1b48b4c86031bcc375836906d60c02130c04903ea0984364822310b109860248b25009207d41b4836b10b624dc48d8b2d10ad07d619681f484170d841af830083eb01240fa891b126e1c04130820b0d92012438082d18cfa1ba2130c1f500920d841af885b0e020f5a105c6ed0cde215a0fac04903ea1bfc2c189371236098442b41f59222235c49b88e10622249448d85cb10da217434880490c0214f4366883d106e21043ed87e710222004327820b03ea0b4447d8b2f095a27ec1e183c10e8a25ec0408295051e1c6446187d106161082105c601126e172c46b88e10622244429e86cd107a193c420880110221f9c3ed883710da21743488693041629d447d893d165e12b44fd83c307821d144bd8081052a1c643e8842188022c942ad85aa84171a4c300893711ae238418889110a7a1b3441e878f10ee21b442e8339033e23bc316889311be230c1b7836d10b62a4c42b419f8b9614f4366883d1012193c41b87970fb613ac1e18973097e131c32886a909620be417b8127033e082a206c8df11850c2e1b7836d06030f5c42d424b86221e640e641f58b26092c0fa425d802e1122125c25d0a360f5c592867d121907d62c9825d07ae2c9433e824b03e90b5e33e836d0dd10b46271893d1232164c5eb84da8497164c0b381630a52146c12542cd831a1712165c84700bd098633786e684bb164c3734225817600da024c0491159062e28182dd013a062c54540498d6a01220efc1df178101260668c05009224e2105c71714b62fd438a41af87ca1ce20d1c267060906761408673175d058616c81bd042102d6608879f11f50126196804880d30b345d187f5116d0126066885902c2033405a8925123622b449b85cb0c5a23bc03488d7034601243f28849079e1b6c2f9882911f60ce447088c30416279c53980c9165a2472024c5cb11ae068c300862d11de1a9c1e18807130a20e44b9864f0ca206bc0ce884b0fce0f3c47d8049122214f430186cd098e23841868091180101262bf82250091067643b886d10ba1b6c2f983390c5623840ce8910834718b447784ef09d6139c441891111f62c844618829051e21243d588390976180c51188e1031e1502034c9370c5a23bc12680690fca212436b86db0caa0ce4165825d079e068c47d4069849a0bac300862d11de172c35383c310ee21744038985107225cc32781af047e01a4425884f0fce200416583cf11f60984488853d0d9a) (q (ReplayFast.packedGroup 6 0xcb405980730052216c03580c906de0c2c4dc88ac80d701cc42d806b0056244419689370a7a053446b80b30052230c0668119041619bc18088e1061623cc3be828b10860c0c3958bdb110504661968c0480d700ac488832d126e14f40a688d7016601cc0148bf30cfe0fec19c84fb056e2384461877d06220a3c41b8797039900ae488832d126e14f40a688d7016601cc014892b0232112453a83390056260435e843f023e1804324893104162384191877d06222d0406082ab055a210c0358883115a1cac0be84d507160b0413988930372084a08fc32d126e24ac01480b30232053401586bd086e01940c8811e805702cc014814d0232112453a892b065a24dc03984830bca14a4105864b15ee00ac48d411992560cb405980730052216c08a8133118603244c084db03ea1804106891b05ea03fc0e083ed081e1abc2f38119049508361968c1c826702cc014807310b6045453a8911065a24dc29e814d11ae08344c080bf110604cc346820b11c215543be4133826624aa106c14d11ae0a3c059802900e6216c08a8a7512220cb449b853d03ea1a3410588e10efa0c4419d88370f2e0be4080887083eb02cc014807310b60454495832d026724dc099819184e222420a6c04b032201cc106814d03e9083642c819180e600a413486b3054622f2015c029089229d41ae840d06be180403983f109060fdc23e85210a8203fc015869f0bce0644106820505650d7e03283fb023e10dc35e43238892126453a4303817e2bfa0e0c3ff0516143435b85e700321c7c0e042f58192260408a8ac30aa20bd42f383b50497188459f411582ce058c438898081e3003c3a540b381e204540038a9101e20454014800717e61bec19c867f0dce235c47d8911127a01cc42d82b70646059c0ae88c311c20a3c19689370e26092c29e83030f1a1df42fb85f50d7620f40e5828d11061f6c52a89fb05720aec04880b286472fcc33f882e86171bc458786ea860719fc30a8617051a18fc5d882e7835607ca15bcbf30cfe0dbc3f5411581e201cc01482a3022a07d2151c2a310b60dac5828862822b1a14221894f0a5203fc08a8c0285471a14221840b0452190213fc6d5034e07da138c67510f903c645680f10d6e2162099c6f10dd619d438940f1826601cc014800701e224c4134c6f309721562099c0290fbe1b02078c92b0d6628fa077c8ef0786246a039c009005209a4039835f04161bc434385e480e709a4014827106da23841348911126e14f4014813304e20da446b877d10861cac41b8797107a1e3c18888fb0672230c14782f917b6040444188d50a520da446b826b04de238403180670d5e2114039898109b2180413080ef01e2209c44942718dd61bc433e871284d304cc47d8269005201243604215802e0852134c68711aa29d2110c311151101263ef8048842b0fb43624133805213240998215000e08841b485e50cfa1bc210ac1330992018c033802908e61dd4401868b04d601cc43f885908e609ac033875313ae20b2099c029026609a4024c67d00920852134c1330992001c11086c0842b1bcc524821484bb2f4c5f642158cfa1bcc376413380ce1324345802908e609ac031880300e621fc13387df1262246c31f8466816729ec4494073802e17fc1da8be48053002401486c8805f00bc0594029801200a41108593000e00a403981330d7e06564988937027b193440a41338dee1c0a039c593005208840038593127a00a434382210b2e156c0998705122223ec47088d7126e12b429e877d106e01cc42b81f1105a17da099c029065a1c4c46a8b4e80e71f8c4a888fb1186133419d83d9176218240e582a3112500a600480290b2601cc00381330c321792099c6f706be0c8c18182690dd101ce0148b650d7e1792014c0090b2600a400386ab061624ac49b88ad0d6e3052014c0cd12de1aac2cb85930ab601cc43089e9100e005c0998029027a07c41b682b6827b24f433e8be911ae246c47088fb1256173425685f9118500a633e827f03ce17f40148215082a1a7a014c67d005209c4371869c8267005c1b4811d169a101c0d140738d561254356807306da2d3442c407391ae164c49e855b05ce01cc454891b0b9a227c46184ad13da220a039c0250b26141c2cc859716e20654099813b00a204f450b852704ba01ca356c369169a1ae224ac61709291aae35688808bf30cec38388190d560f643c989cb0bf122064958931154619244f0421d84e608723dbc7b7078d17f630e85fc8ea7018c033875317e521f638086e690e32114294486386d61bc2430c6150091215e0f889d690a70b4c021872c908b120c1da86ae88a70b7c54c444f88a6113c2d543b787de0eda0fac1f510b50c065c185210602149230cc0490c31086e14281bd043520ce33e8b608c3319f43808736823f164c03383fb0c322bac08f483195ce1382417c3610fd520b633f882d088a0a345368bb0905b207450c8267169d1dd634584730dce0d7c38946bf8e022d8a24ac68b09291a260c18a2e8c331a2435f411f97ca047c3ba8618904f12641b889a71771208e2cb89aa90431a0c24a481d8d061912403c68b00be0fbc2fa480386d211ca3f7c1910d3d101e3c08a9d080d1fb650e86d6891b122424685f48f8b2a74182478384ca09a42fb451f8a3e27fa3c0c05115351dd624384830f4d) (ReplayFast.packedGroup 6 0x73414d86d4824b027c27e85030a0a058402182df0022027c27e85030a0a06fc05cc2df0086086c05c8054819f010c16f8011013e13f4281850501e61adc0ca80cf016e18b405c40cf8a0613f40a685050086147405c825d02b60f24290845f084d02e616f80430512128c16a8427079200e204fc01705be010c07d89df024a114c048809902de060c35a80cf032200440ef80b903ea078c004851d013d07d605c8191002e114c0c1804305be187435b81e700262eea0f1c1f5013f2dbc214809f08ba086c02a40b9802e010c16f80fb0132033c2298183032200440ef86b502de024409289df00760fbc1da81e3017207d631781608173005c229804305be03ec04c81910306004401d83ef0026288405c41e3801214742908bd516dd077e26f83ed04690646067801713a2077c0678043024a0644004851d03c60a0c02a849d086e0ba421641e383be005c02182df01f6002428e8099024a086436a81a7007206f41f58bf700a9077e09280430c3a0fcc215849d00aa07060de82830da9064600486b5002e114c0b7804305be03ec04c809113be05840c881bf8d6e02da0c8c2df00860a2424f82190daa10ac0d383eb00710586313862d016f18c449e890511f6074405b855d0fb1033e35a804302c2033c4334161802e114c0c1804305be03ec04c89df029a00442f78043002e114c0c189df02c100460dc81df0021058626e814d8b3e00a42d1412585be02740c48a8a81db058402a4017802e1ad4067c62f0c5a189c60240b7811a07d4260408d895e12b44784017811a005c02180b700ca02fc35b80cf00322ef2067c01705be02dc0c18a8b011a02f402180b9853a097a05bc08d002e0b7c02180b703821adc35880cf15ca0fc41f5814d002a02e435a81f7043203a61448c04819f005c0e0808d05be010c13e86d5043206e40f2812501760fb426b8732816f023400b82df0086026404e80e901d6022405b842907d60fb457280cf04fa1ca2075c01903721adc4e98011029a0fc45dd40b781120f2419580550506078a046c01705be010c30e81e7011a2b941f981c10856026424089b31352033a046c61d05be010c3ca8017016e059c0c1805d15160fbc04e842b0852117419583d100a9005e16f8043032218743ca801700ca0884119832a802f010c16f81910c3a079c0df80eb01da13f4281850515ca0fcc046832b002e085c14f4017865618740f38ae507e61adc19980cf002e1ad41ea83a3084e127c387408d83221874021808d0425079e0f3827d043108ce05b805d07de2fda110c0eb0322187416f80430f2a03b414f81cd15ca02dc0b3805d07320fbc10bc2050bf5084e1f9820b893a109a046c0eb03221adc0df861d05be010c3ca80ed09fa140c28283c9081e118401b80f10172023435a820b053e0734572848b0bea081433b841a841727ac30e84e3061a0c74105821903ce0dec1d0870f158a1062105c0a30512149c10541bf8322187427e80eb0a06141427180a305be00a40df829f0daa0c3419782890d6e082e1058936837f13f40c8861d05be010c3ca850309c606fc10b830d065e088413e820504250886014861d014608640f3822106c205a455a8bf30cae082e105883d0fce08cc3268903121e2cc447c42339202242459888f4844329144ed42178322187416f80430f2a03b40e68213040a0e8c1cc86e106c2276a109c7cb15ca02dc5b4805c841b18b4602420b91fe1b320c8c2df01d61adc282819104160a7c1978c04841714140c881bf0d6a30120c8c0ed05be010c144862d05aa1b540d381e3065606e40df8505041600dc35a83c9180a010c31684a30322109a105c1bf0a0a0b7c02180b90d6a301431684a3037206fc35a8c0505121a7c10c826d03ed07d647f852d120d078e0e6821907320ab40fb41cd80ce018c13e8219134e0e620e0c2df00862a2c2158429031211740cac32b17e201520c8c2df0086064405d83f107da02fc01b89d515c9064616f80430322086436a81a7024a0fa405c81e515ca0fac0a6412583ee019c031812483231ac414486b50d6e30120a6c037019e051e0dc81e1042d04ce4f582330d4a301a092c3d3002e033a08cc681180d03c605b818314f5033605d8bb70bfd012626d80bf01e100a60048049081a0464014858300921b9c37586870cde216c0668194823f0af4441411980521bfc37a8194822b1fc434e40cd823200a2059c687092d012606680b312620f5c02440b39256012406686911846208c01485830975022e0a381250585012602480290b06216c066808b022a266a045c11f0116082c470408b823e012442d80cd0972235c05988c3051e23ec256892b02662494412878d0052160c30086bb110606144ee88ef0116205208fc04910b6033408f85e48267012442d80cd023e24dc49580290b061b9c33a8890823f00a42c186eb0233152c0f140498052160c066814d023e04cc0248119125623ec49288c311ae12b42e9828f0e8a1d8c41b879b0c9224c433e82790dda238419c8220829b0db437541339192266a024c049126d047e34586e6809300a42c186ef00921a2c25d4119819a00a42c183690dd5033601486ff0dea1792059c599149501ce0d5863e80530024014406b876a0a32015c76d09a100a606680b3065a00ac039840d10b600a44c0816714ea19bc60240298056))))) (q (q (q (ReplayFast.packedGroup 6 0x63c386819484fb0b3c00b40cb87ea032a052c0a505390626242827c81c7029c04984c30fc2038a061c1890cde257446a80c306e10ba623c82510e7d033e25785150a26033c084805908610b7e1a28a6285af15b45c04003930a000c58841c785a613f40e340cb89ea032a009c2c100250806302820081cf025407342d58c9a0f7a05cc4e50171003e49e800e859b19fc4ed41118cfe18f202ec11100b9045e08b805c818f031c02e40998132017208ec11d00b901ee03d805c859714b4363419197920dbc0c842c38fea2e8c02e411382260172145c4db09c213d414540178182005a15ec05700b219aa036c5670fae26143ed898313321ff45338a65037e01b215bc3f90be90ab61b581328557162437342a38f522e2a073c0e70a6a256c3ab40c58b360312133c26703fe01ac40e429d969e28cc0b58bb302990626393829d05ae0622047c08f00b90a765a682731665030e374816b0dcd00de06180368537063c38683a280ef0e6417f8077055d0a361408bfe8507063c28185c8810302042fa427f96d6145213ec16b0299026e04d805c84e716342c7813284db12240b48132805700ac3b242698ce219cc099416180ca058212fc28f15da21aa12ec7410c7d096e3408a94846b01940338376827f0dac1b48132826f2e0c4b2805c816b2cb411183db0c7a18fc0998c03016a2594205813f026d08ae38682cc824324dc49c88e111ee235a08cc3f9019713642c384dd0242136200ac3290466202c11a84e309ba13640b4825b0b0e005409980cb049607fc30a86831179005611981190c3a202c271823509ba031c26c816904ba005412d86b5045611fc6038ac70c7d08ae09981f30455046627182350232202a12ec6150495096e308824b891a1d2211ac80b07ea08ce44184ef11dd01861aa813280bf05ac521405d80ba018402f8132844319b434f84570c790866252869a842f0c7c1aa839e84272aec570420d83d2185c570420b8cf219dc09942058b8a170c253850a83ef21e427041f58cee1c0441d8a3283cf0fcc41a41e38c2e07ca0efc2c913c9037e4c680de82b7140c021815a83a32cd44bc8b3a80770fb401d41cd8f1220da0e3c04314a603043a3815f179907062ce859b026506fe36b825b0db5065616f8996832304cc2c68bc683130dbc099416180ce0de2005c9830f12002a036c06d0b59056e253862d085504ce5c3885a824b0a243168a7081d70a24386899e8177129c212403b89fa010c16e80bf017603ac01d412189ae05a43a4411989b212343a4816909b903c604a84c0803f007c36b40e9861a2c4a040c6470bf5000e41c8985095e2c4c25f8241025e1154254804d0ea21ed440b80e9012e000c0408b8881d3261425784bf08aa1ea41e18653012e020403f87ab0c6e1a62067c00300fe1a6456f84710861004624280108173159c4d789790cbd023647e8029011902de366844d0252213204fca69083e1b6201cc5310595006e47f89070a5a244a00bca5305660ac42c58587134d004e1c3838904ea1072008c1690299003e0e8808d0981001e16f8043002e0624003861d03ce1e540088055001e0a245fe86d5002624740c180f5013202e41f786208027128c33b869e801f010c003861d05be079c009809901e2003c1f986b70d6a04642fa40138d6a06240088055000e0b7c021861d0f2a006c35b801307de056a00dc3cd0792056a009c6b5000e0b7c021861d0f2a1adc0ad809f0086001c30e85030d6e09741db4011800e18740e040078d6a027c28284fd0312140c00b82df0022024435b8a7b0306004c106801b05120b54074808f000e04844da870b019d001e08e800680371adc04f85051809004e35b809f0a0a083400b82df0022024453d81830312065402186b7016e06e401c8219051209f400981c700c2006a009c3c90266004a01cc01705be00440488a7b030606240ca804300720f2409289a702670fac1054125813e1414281801705be00440488a7b030602dc10280e9024a06240ca898b0736033c387826d14dd049604f84fd0a06005c4dc80cf00ce09b4135814d0de103a60088091016e081400b82df14f61adc04f8505071e0e544c580cf04da1a7460240b7802e0b7c53d829f07261b52008c6b7002e010c16f801102de03d404c809f0a0a02dc1ec8c0503120b7c144862d05aa02e436a80190c4102de008816f013e141427e850309c6005c05b8029137204cc0748289024904ce31681258c62241447d81d10aba14ea074c161019d02de27e85030a0a138c05b4011813e13f4281850509c6005c00883d9082e104c35b8c05051202dc4dc8701149e033a05bc8fb126e244444e853d0a75004635b809f026603cc04c8189024a004403384fd0a06141400b82df008602dc0748219019e1b540d389b9053602e438789f282670624092801100ce027c27e85030a0a005c16f80430d6e065453d80b701d2014c24e8219019e1b54213898b13de069c1c881328313005c16f809d031229ea092c6b7002e010c16f818301ea018c04f84fd0a06141405b80e90daa033c14d835b0d11033e16f804304fe0862008c09f09fa140c28282df0086004404c800f0d6e065413e80cf016f18b428e80b6819f08644d28a6f1809004602182df0022027c28280cf024a147405c8161123a27043054161802e010c16f80f504fa) (q (ReplayFast.packedGroup 6 0x172c12f828f0f561d143b181db03b202c405787a3100a1e6c32782f705f2040c11d87670836060411c838484771dfc224823b0779147600488c3001200a41ff885d083223ec47788e111ae24dc48d84b507c2181418882bb0b961eac3a28763101e20143cd89b70c9e0be40ec8103047d141e283811f8012230c08f88e08a0f147428384d08a3b002425a88fa8a0f002448d80090b96106447d8b73110514163378b08871f050c1c744ff801200a41ff88fb096a122c49b88690a250bfe0ef88ac83231bfc0c8424985fe092227dc0091279017602e863e89df10a440f442382d6059c2948423011d13960048936851f0a3c578449b80520ffa235c56b0d4d0c1e16b846a85cf0b9c5f78306866f12d431584ce8283050419b440995c6126a1c1c41d16f509064c284bf098e12cc04b87510482109200ecab307be00741c1820284f31c0413c8833038109e63808b6704f100b621d802d08110876147831114ae219417b81cb04390e3e309838e80bb017431e410d950e015202ec22f04520434099843909fe0172030c35300c1137e327841c83ef096c3d38bd903ed0ffe1ff890489bb0a2414d44d7825e0c6a1cbc393072e0a7a26ac6651271134600488c288e3172c4db825903b901c63ff883d1096299c2d586cd00e2114423841c58cde18f20aec6cd171a090422a83a681db1284252870d038a0cac4c4815d031a269c0764077831e0b2418e8351073a1c3403b44c388b204da25dc2c5094a12841918302853b0a74571843a89730d1c5b9406b8e7201aa25bc1330942161c13d42ad8f122b7a062ca51018a070415644ab97b2138224ec53d1096212442787db10021fe424e44a9895e20f441b88410fb61e2440084c10a2a285425b807f012d128e328841a824f01fc0938108893b16b40be800283330c54229413b8276066200fc7e50fce261442589ff09820f0400f4117822e0c1224dc29d037e111a24cc991087618a224bc63f05cf0994173442b8c5a128c21643f387e6127c21541478c5a051a10bc8cd0942129410b813285c316c436c41898dd2062431e406380ce018c0a641dd887e1ddc0ee40f7830a0b8407b43bb857e258201cc3bb0cba00e224ac615094e1a6a249c0c70f610e26033867b0fdd022e0458388891b10643a2448b922223ec44e855d00522412243c22700a9101e0268406816f1fcc41e884b0a2a144c41480b6847f25cc11f847e87a710ec20d43c7878e0f4a1e8c3c707a10e9e1e38ae880070f1c00140a7874e0f1c0534485874e0f1c56742e9878e0e9c174406d874e01b200fc3a7078e007a240c3a7078e2bea009c3a7078e004a05bc3c7016d022e1d383c7011511fe1e386d0805f0f1c0174477874e159211bc3c7074e08da18dc3c70635067e1e383a7033d11d61e383a70af904e61d383c7027110261e383a7081111ce1d38afc85ab0f1c16a4471878e2132018c3c700610b961d383c705c911ae1d38492836b0e9c1e381b488cf0f1c51a4033878e00ca22fc3a7157d11761d38a5a88a70f1c1d3878a877f0e9c1e383be80e30e9c038444d874e126a224c3a70e29111e1d383c7128510fe1d383c70e8510ee1e383a70e7d10a61d383c70e41016e1d383c700b510961e384a8809b0f1c026441f878e12aa20ec3c70e35106e1e387168603246c49285cb04ef09dc49241918cde2f240c8830084ef235c470889304ee230a20cc5a511ad105e49c88d7124a246c46185cb0069034e27e80d2882b0d4c18342798e02031413c41c3973a070a209c4fd09b1034e25380d3079a103e2c3858b02650cb60c7832c84f309e409943f584162982125c3f509fa092a206c6e70dd223540e0440b878e14bc36685130a2a0904226812915d10e9e004886c80830e9c3d987ad008109be3258430808310c4325804084cf08d41bb826f04cd08c6089808e821b08c41148117021a10ec02a44078f9a10c21ffc6b111410fde2a2887a87d7082c4fb813280bb017402a43c790ee1ac443941cf8baa073c4db8477078d0f7e23585ac87af061c2de826911990f5616d829a87a70f4c29c85370e750f4e36683190c9e1cea07cc0f501f2140c01243d190da21744a2433b8dfe11d4134870306750f36140870d031e1b3c1d043c3974e2c7c4f243b7853e1adc0e143b589fa109421683f50a390e7e112808e8597158c16543998ba20a543a2439583262254158439186822cd21a1c1d30cd20d0c5ba42a78a6615c430140d7854e035c262424984921a7a1b0c3610c7d085e0c38216871f18fc3218487088d0e3629985710fd90dbe1b283630265029e05580a712890dae32f890b0fc90da616f89791709055e055815686c31e0c42a869e855b0ab437540038a66000a1afc3450fed06e61f683f10086138c01d80fb01fa02640c281b913a6216a0a3c043028e129c28186fd085a0ec404c856901f50d762c5896284b317c412c85ec86af2de4366418389fa010c4298a0b0306294c4338132867709cc373406f80de0e32199c67703cd0cbe386820b0e5e0cba0d6c6cb10b21ac40d6432f84161cdc099424b89ba136405f824a865b140c5af41558af60552191c35906b604ca185c00910b10c0e386832b073a0e6c0c6828700a90c0613986ec85ff1c0433a835685eb0fec26c42af8d860aba13ec4f904f90b3e31188d6853b15dc1a286da832b) (ReplayFast.packedGroup 6 0x106c18b8a1b02fa0bfc4414019955e1ff441c8018803b002429e800f09aa180c167808510ba18d4348884b1092213c24e88090fb61dec41c880107fe1b3450a85ad0b5622b418b888302de0e04248845108b210741d382410e621f442eb85df07721774077801d10c20d3c27e83b511261a9404c820f1515006e0048911126e14f400784d510ba18d4348893d11f6122c25680850c060b3c00d83ff00f60c5c014844b087a106c5a589250dca01f4425884905aa1f6c41c815d175101f61af81bf087501ee256853d0d9a286c41e883702fa05d43ed87e71306266426084cf00fa271402fc1bf005d00a6004853d10ba22b418b861f06721b6c05c884b109e1f6c4008ba9089e16ac20284690705006e256853d001e135431a8691093a0d7c36d801b05ca20dc3fd837f0d99006e29e800f09aa180c1678691093a1b6c19c8b5b0caa1004204874d09520066366805d0f41003e00486350d2200a41ff866f0096030c0c4814d02be017c00d893d001e217448889371236249447d848b00f61e7c042864f077200644ff407b801224f4014801b07fe1a4442e8911126e246c49288fb0916193c042879f11de18b400c8bf9078201ec3ff87fd0fce1ea42b78651080e13fa03dc00910ba16ac50a84911106000c02187e5084e0f645a340198fae26143f187fd0ade16ac3288382801f002449e86d3011a00a400d83ff0c6a217448889371236249447d848b0032224c32785cb010a1e7c30386510836107c1d2875d0f921d3c167884700f6003c3eb8985101a1f8c3fe897b0301003e004848b122224f40078bf9012e0f0450a865d019d0226289851902a6217a00cc0090c7a11042178019005224dc27f82ab10d21dbc02e813f10821e72042c31902f6286a041c86f096a021404187650ede1452037c23d00dd017e03c80090052030c0c4893710d2012c48d891100be057c0a683ff0d22022446b877d107a1f6c0d58009126e21a400484031222235c3be8841100220f43ed8837124a172c42e837d095e12340e3832911060b2c1fb84bf162205f450a83c1012a024c1ef85b30abe1f3c1c1843b0892087c14a81b303ae1c72044c00900be05341be8189018619bc014884712ce0934062855b0de20d9c09f819111de0fc424f8215038a13842a9848f032e022445d843900aa0c9c0a14191801219bc062855b06ce230c0af80290186062449b8869124a012c48d891110ba017c0fc814d07fe064418c8317095e193c0f3419184ee1b32062c0090cde062402580c3029a24dc0148869018a06441b388c302be1bc409f89251236017c0fc83ff0d22073436686510632193c004885d083e11942e58911095e079c477838307e2257c2d584770ffd079e2e5860509d61a54526829108fd0736004802910d224441ff883d10821f6c4008a01142a23bc44181c587e2104a0d5ca0111dd064601483ff038206441178b0b061a190408086cd085e073428b405f8cde017c3b880090186244400481ab005219bc0618189029a057c378855b038a079c03c81df126e235c3be8841100209ca0f3c0c3031200a400d41c5801224dc434800911ae224c13182608357235402fc00902be012c33781c10de2017c0d5813302ce071428d863283c7002418041c58cde017c0a6837d00520714280805308ae1fba0d5c00902be05341be804b0cde0fc4241847d0c66190434f82430711017e33781c10de206ac02f813f029a0df4337863d07b6079a02fc66f03821bc40a6837d00be19bc37881890186053401483ff03c613820f3c47b0711078e19c81e68357002433781c10de20ce4373815f0312030c0a6837d009600a41ff86970c6606ac42381e30a36079e06080091126220c160827083c70704378805f80be0dc20d5c0090c660704378833906fa00a428d84d900be13f40cb81330036154c2478441018e22ec04483710012206c2208439122224dc441817d06ae0c341c7415f8cde06ac4238b5102be259c0e08aa103ea0d9c0f18bb082bf002433781ab108e01745a88111085e0624061802902be01ac5698617176207cc4d8830d126e21a427f81cd0d99057e00481ab16a219bc4238111029a0df40c480c30052079c4eb8615106a0b341f7813f0766140408b86f104421e0422b824904da057c10482070856142404c8a7a80d701ac2fa41ab822210bc337863f0312030c0a6802904f22aec13281ab00a6140453e861703e60a3c155c009005224dc46b886909fe07343be428f83822c9c378427980120624061814d009600a41ff89d7122224dc48d88d710d223bc3be8277907a1f6c50042738012053450a888284e30024488893711ae228c44141f596a2273c099419183821b8c53f414d829a00245cf88e0829b00240258189123623840a689250b9600a41ff827911f612d43378b1b018610643b2876f144e13fa0c4c6f3018619bc4b5840d031106061c185aa829b09e438080c30cde09c40fa89bb0299030e33786ff0dd20024061866f0dfe24945198bcb04e5030e0048339067619bc37f82ab0322012c01483ff0bd2141409f80c30302129c461841911f6238446b891b096a172c3d582770f1a1aec441823b8c5a010c2818b6e83030aac31a8180847310ec328810308350606004802907fe141c06885a70a3a134442e841911f623bc47088d7126e246c25a86050622))) (q (ReplayFast.packedGroup 6 0x52208ac70d0cda18542538a7104320454140805504ee0634115825905e9091e33682b48237046c130824704ed0cde341865a86630184099818707390ca62b88336864f061c1ad83a081b7036c5d5431f864609c2189c3230729002e257852d00150c2e0f9819a860313645c881b285172b9c1454127895e26143d484c1024e2b7a065c61501950bfe10a894885f715d4237851285f3085426c42a5842a136a057c78f02f613443b182a50ba2173c05742e5810a12b406782e4816308740994049816201220fbc36306de1a041fd81f685eb087c09942f389de19aa172cb8500f5090e12180b88167134405982ce85c7082413b832b050e0f5c1d14123863a048a170cc0d09c90b4e00781f0859b07cc31e42cb869a19a40ed82e0844329f411088871475048e15a8b510d020184091404989f22d4402442bb89f2012208cc4f9081e046427642b596a2211c31e820703e607b40308133063e045a158c681054501262078048855f046c134805c846308c453540b18b0e0bd2057c0b1015e05d2156c671054501ae035863c8557081c10e81b2823313e408c42a3840e18f2147c3e5089109fe22687d282a314d40818151097d09c60c9827083ff04cc10581fe80a70a7c03c404f80a6013c11e42798c1a0eb213bc209041e0152139c2c500f109c65a9813284db0cac03c426b88c601e2131c4bb00f1098608d821f046d0966250821d0b89048e091813282571f6c09584c484a30cac252827a8463040411b422d8d5202140c0805f099d08162b0807083e3028440a41c18d52158413f86d682a30ab43eb413d83be01e2091c11b060904461188205026503c629f80f0816705ec36f40a5820a040c1e940a18bae026e606830a81270f941e0836a80c7024c011401180f21ad403c80110d6e0c2a008c079001e19fc31f801103e202cc1b68bc9045a13dc03186f509ca04f4050401182a219fc088800f014a1ad404d8123137207040084151801e054435b80fe82a319fc37a8150849b14cc25782a2849312bc57c8b128487134415d80c48483185415741dd83de0aba0dcc1b9026500be5d3826b03bd00062f8825903ba0004017401f8ae2007a0e7c607039d0226354808882af05c40ab40e389d2038a02ec84700b908f62878556846f14941ff42338cb20ffa089c11307fd043e08783fe8237046c1ff42318b2a0ffa10fc58507fd08762c083fe842b15fc1ff420f8a9a0ffa104c54907fd081e22183fe840b16441ff41f5886e0ffa0f9c44507fd07b621e83fe803f12d400f41cf800a073a0aec2dd02b9039e25780e683cf193c11b4199862606620abc57302ad038e25980e28083115402041e185920f0a053c975014d051e1648146830718b40c1402380461202010c02108fd075e1ac8a02839b18541f941c7858a178a00bc4f9002d07162968a00837313d417941b38a420ffa0d5c52307fd066e29483fe832f078415a419186ca0ac20c4c949081e079406082d3056500260048ad483030024245417d801212320bdc009083105d600483d082df002420b415f801211b20aec009037104860048120829b00241024015801200520a1c00904650506004832881df0024077413f8012098209bc0090995048e0048420823b0024208410b80120cc207fc0091809033e004880a818b002444940c38012244205cc00911c102d6004892a81430024498409b80121c4a046c00911dd021600488fa80ff0024285407d8012143203dc009110500a60048924803b002448d401b801218ca00cc00906fa003c3488911126e135429e801b0032138c19484eb11de2a7c492801d11ae0484301833f06221df423c86690ab616a42b6883d106e210c21d8a530f1e1e5c3958785083209841c5837505ed0076004801b1222006427588ef153e2494007832909c624dc29e84d506fa1a4400e83ff095e1584014807b109220e43d486cd0a2a0c3408083050cc6068c2d08379091224fa03dc00912220ffc2b08b930db6230c19c82fe8053002426a802917262ac2014c00909aa158425782eb0a7a21741be86351096212441c87a90d9a2e342058515061a0c5c32785cb02020c1420d876303461d740438a53021205141bc401d801222b422c801d03da047404c839e803b116403d84c304d203fc00e40198012006c48889370a7a003c26a837d0e2200642ad856107fe00a432a82690242046c2948525087a18ec07f83cb115900a6004800f06fa1c4448889370036006426a856107fe15b42b5855b0a7a2174014883d106e210c3ed878f0f2e1cac03d88d702420cfc1888079010a04044c985290a4a01f421e80ff03360154091807f088e093c334825104aa04cc492838705ee0ae420c80c9139901fe3af845f021601fc26040858012235c17c82fb0d520a5c14a8255097e1adc1e883c1123501f600484d511ae0cfc49b837d132614a44c38525087a03fc02a809b0462011c11280c70266230c08f8373043901ee0428847026e01f43e2813700fa03fc0a0807a810b130c22c80ff00fa14a421e861f064e01ea03eca39023901ee4c981a3130e108c09940298012244400784d50ac20ffc2ad89370a7a1df405a82ce803b0b8c08d80a108450066004853d001e135430182cf003a1b5c36d84010caa0ce400c807d005222b435b864f123500a600489c511861b6c19c808510ba) (q (ReplayFast.packedGroup 6 0x1a416a808501e606b2034c1f1055e03cc10e82d1010900c61708975018600a400e85cb09aa1a44167806909a205ec04b840301aa031430381d50062212c42482d510221d8c41c8a130be212c408886670f6d025e17089750a7a0d1c00e85cb011a03bc302846b09d6193c34a819f059619442598315083a107c223874f1502212c42787db1002131c16b809681ab0b844ba80c30a7a00742e58403000e01ec0a080e101aa212c424884f0fb61e3c3b1883910020d943278651022201342ee845d0faa131c0ec80db07bd0356170853d068e00741a58ba50db219a42f5842908761f54088883d10821f6c3c7880117560aa406a80d9098e0f141ef411185c2007432780f081c30b844ba853d003a172c165864f0062212c424884f10221d8c41c880101e20b5c22e80e1087500c61708975003a172c32782cb068e0d2c5d286db087610a43dd80f1107a20443b18031075626da078c2e112ea00741b284a280d30b844ba82cf01860df4014801d0b961354150853d0ca201a404284fb030212b416a80710ec61b941a581bf0fb61f9c14b8295077e03c4116406985c201a40d68273055a064c191867304d607f4132834f092501a617080c30a7a0b3c00e802900d2023404d8111010a06043cf411183ae0ab40c9406992ea0b84061853d06fa00a400e85cb09aa001c0c1807b00d202140c084ad05aa01c43b186db05de0bb450d406980d2075c0888193093e05b40f840b1816207d409140678e1a088c0de819b00cd01860de805d108e0182063c273018d08be0d1844680cf0a24033833084470d4c1178222845328f404c407985c601e2113c39700f103b6076807880ef01dc03c4223960601e210fc3d500f107860f08078837706ec03c421d929a01e20a3c14700f1026604c8078802b005403c4007800e01e201dc03b00f1086e10d80788317062c03c4209974e01e20fac32500f106f618e8078835706f403c419b85b201e20cac2c700f105ae164807882bb0b7403c414d85b601e2058c2770161048e1578123016104ee19d81ac824708a41844113842a06ca085c12300f103ce03c831d033500be0178078818301e438682890c2e001c0ca84dd0656129434e8693041605ac085402f93ca00bc11a8a5f0182263c07940c780f20c7c33b83fb0b0e1e9c09d8113018e10d418140f580f2056c316815c8003204c000409d80f20cac18182230646027412e81a9053d019603c8281050e07ac13b80f50a86042a028c079040a01443868281050e07ac13b8055029a061c1c9813303ea06ac0328027076d081603c84bb0e1a063c14681eb0b8a082413b832b050e0f520f5c21d05e9077e10484a50216087c1af41c380f209f402284f5047a07ac05d81df009e1184195822303860f8a0efc07909ea08f40f5827d008a02ec38685bf13b2103c19181fd06060f2424941cd80f2065426e81cd02d60dec19584a50799073603c825109b9071e03c870d05c60aaa0c9c0790e32071a0b6c6710409059e41c8364827701e416282b3131613841ad86f881eb01e438682db07aa063c140828704b20e740998167043e03d4085809d0b69044e56484aa821f0b3408780550cb6089c1198132821f0b34087861b022503ce03c81df174e07bc4d380990eb101ae336861700d5023e30b866d0bea0adc31c8a2915420444023823309b605b4047823701e616ec09d416980f20cac16d829f01320274243403780f20b1401b82b1062500de03c82c505620c8c0e38463032609c45a481ef026600dc0b4830a81ef01e425386150a060b74021815b0f2a07341f783eb013203da109ca3b050a19b4109863e83d30cec03c81e9058e0902197c615065d061e3868187043e05320eec0790c2a0b140ee8a7d06660fd41f78037038d0c3e0818535061e2d0a107c33d16fd03f603c818f05b613e407e406580ca08745c781aa80a301e438682c500a20634107830304b20c8a1b2c54714f10d8e58984d7162109fe0d885b704fe2a921acc079042a1c340c782db09f20b8c2e1435580f20d64162835485ff0bfc10c81fe848b13d41ae82f9054a09a4122436185120c9e03c84bb0e1a0b14193835f85ce06b21acc07909ea0d740f582f886ab0b8c0ff42e784d21a82102c207091d052e297820480c30184117841481cb052c0724261864627d2114c22904ed06461f4826880d30fb41f8832300d10326064819083931c340ac818f0392103a11ec1870e1a129c2c584f50b8d046e1aa811a8477129c11d42178a5607fe10a82ab03662e440f984e10192153c0634173817200640f8410d87b60432033c0670ce2085a08bc21f03fd016602c8173070616ba030caf505ce17fc12d8b1d1542018408b42218512185c110404f981a013a111cc0d0479006660680188243303409040ff981a03fa0d1c65109bd066e1578305034601840888207033502c613082af046e088c05842b58e1a09a434d869d09420ad2180c2150601037e4a88983068e037c36d434f83e61912110c221035905563f18983096a15c45ad899902aa06fc17941658c2e06b43368164869b1c34312840e867719b4253861506c10ad6140813284af2a7c0f841838282060c27d4247848e06b2115c66904ad086610a84f5094e16fc2e082370e1a01d20cec4f5094e16fc2e4819d081d04663368617104228a408c4149842a) (ReplayFast.packedGroup 6 0x22c535401782d6005a000c2cf001602e4014801d0b961354000807b0056134401381350109009e170800b000200ac08f84d101720b3c014801d00f6009c00d85a709aa0cfc18884c9042a00b401a808d0c0a0b2c022852b0242013e1ab866702e211d2022c215022608dc5c88830806b129c10c862d009d00ae1708029003a002c000807b004e006c05c82cf03e200ac04280cf0062156c02280ef007e01fc01a852b0efa1c9428f4035832a0aac0d9823703e601d45a48321006a1cb40994045894e18b4022804f8a5609dc09082850e69011631684a7055606cc11b81f3169200d45048132806b06540b18197046500c61708975010a00a42e584d50be6180c42586510c9e151c3f381370836197c14b8295051d00ae0ca800100520074005807b004e006c2d381f109aa1324122803f00560bfc2958277024206ac14286550cce19a410882cd08ea0794161814506ed00ae170801b00520074005800100f6009c05c82cf03e2091426a82170c05009e170897509aa02e416783110a662c4c09086031086199c3348577061e08ba000c2e112ea006c26a800b01720b3c19f8311005200742e58027010a12b4000817b02fa05bc09b88370af615e43cd884b171a0bdc04f81a304aa111a000c2e1095a03440fc801d0542051c046860507c2139c32786e5006215ec000829508e200d40b3880e800300742e5873d000200aa01ac975003a18142e5823f137a11c2018c3cf0be5009e170801b0b4e002c05c82cf062200a400e85cb09aa13240c484f909a205ec1248215004e023430282cb005a00c429581210efa199c41b84750f2e054c535403189f20c02016c2e109a202e416783111056180c424852b0f3208c2013c4a70c5a056c021842d076227ac1fe81b2803f05dc1ab401b82e6002e00e84d5005200b4005870d006201640628607003602142b8801f016a002401a807b004e134451b87e9066900d606281bd029a063c03b839d09a20ce45cd8a36803f0b8404285710a6600743cf808d0e1a009c268803500f6033c00f8334806b088c0de870d029a05645d98330804f06f4139835100ee183c57a839b073a06a40138226803700b4005803100b201140f882e112ea006c077808d095e14cc014801d018a181c2d385cb0d22013c268805500f6050c01c8a4d0ed6193c14980350fb901560de834d04461c340a6827b09420cc2027c27301920ad2022c1bd039201140f884f5047a129c0de870d04460d340ce81330b8e013c1f8818d00aa118405d405980ce07c2018c2e112ea002c0168029003a172c26a82cf0a6612bc01880c500b202142b8879f011a07c4031805f02f602cc09b86670cd21fcc328864f014a2b7a031c2e109aa02142b88029003a181c25785330b9601ec067809300e628b41f3807900c61cf419488130baa029a03cc3491736074a039c2e112ea00a404284d50ae200742998093095e172c333866900c604dc194868f0fe602ac1e2823915bd018e17085710a660a5c14a80a702ea2cec08287e50f522b7a02fc4a70e1a0a0c0c88273013a116c31e40598062031401684af059e002c014801d0b96135402c84d102f60d1c0ea87ab04be1e3415c82bf055201ec05180d3004a03f202cc2e112ea00a400e80c50c0e12bc29985a70b961a4413981c304fa0234077814300f600e4526876b052e1f7432780358f8609fa018c2e1005a002c01484d5051200c40428571064e00d2018c2e1033612bc299801d006205ec0e680eb007302340a18694806b0b844ba84af003a172c0bd87630fe614cc16780b315be199c3348103020a08ba018c36105c1002e1708975005a0df400e84d500521a44061852f0ac200c417581bd095e014400587d7106e1fec3278b130ca20c6c1b1812d025e04a40a084fb0b5e131456f8b230bba1ea426882cb10922a0424c403185c225d400e802d018614bc26a856101420df401485cb0d220b3c257816f006a00e401880d100b2021427d82d5003e1b9456080830696017a018c97505c212bc16780c30ac214bc00e85cb00f60504018814b0fda1d8c17881c080b3082413081e10ce201ca01cc97505c213541be80c300a2023425785610a5e00742e58183000e052c03d87db0ec600e4588876b052a1944031405185c225d400e81c509d61f6c0a5403192ea0b8416785610a5e007433386690ca2193c01884f100a21b6c424884f10722004183897e80a325d41708453033205e450d403185c225d400e86510c9e00c4424884f107220045558059045d00c617089750c9e19441a586db0932079c229884102f221d2016c03100d200c43868029003a172c26a82cf00a213440bd8347005a031430381d5012e021425687ab0e46097c407800905720afc2f8807900f60f84196808c812f00a40f8801d0c0e0d1c38685cb06b201ec1dd87911026284c32a8097011a03bc0a18200812f1c34253819d15ba09da016c1f1033601440bd84d100621c342d38029003a172c26a869100f2025c0428137095a212c0be87ab0f7a1f94407802d00f6033c0c380ad04d200ac09283e1011900b625681f901a2001c046860509ce0f841ee822b14ca00b204bc70d033601e40e682150226071c11b81f30515014601881f104e60814131870d00f20d540c382e705120142034c0b103e100c64ba82e1003a135401480c30062)))) (q (q (ReplayFast.packedGroup 6 0xf415f84c902022b9c27083d904f21efc3de87c70f32260c4a8875b05fa039424282531755005e00080cb002600fc3868617051203b43524013842a1c340a6818f09f209ec2e184a504ee09b4143829a800f0b844ba849b06fa1354061853d000e023407784eb002e004c04281810a3e1f6c038401385c225d4003801700fa01ec061808d09d614f424d800909a2135400e8013018a0afc32580b501e60b3c0bd834701be2ae440287d7106e17645598111096212cc0d88448802f0b840618007011a13ac077853d09360024268837d09aa034400b8085095a01b45d4401785c2007400080130c9602d43368017163a0004336863d0c7e07b40d48168802f00043368009092d004e170800704420002003c2e112ea030c29e849b001213441be84d5003a001c03d8141002602140c083350fce01c2009c2570001001e4ba82e100021854061853d093613441be84d501a20534003824b010a060427d84ad00e201b43f389fb099a02441ec800b037a014c2fd81a70101002e17084ad0a7a1344167817b13921764424400985c20074000864b006e02d2000c2d300010016170870d029a063c07e80a3017e0aa425b878d050220e407483a28003012c170897509aa00a400e85cb001602e400082eb0012021401384b50ae214cc05086350026031430386510686193c00d8005109621243f388390f522e3456f85130346013422387cd029e10c41f284d2800b0b844ba8533010a15c425a8029138a0b7c59a8409087e04e43d6883d106e04dc3c48adf0a26021c21880050531004e1708975001602e400e8009010a135401385710a66028400c80290f3e0234253800105d6172c3168013071a2d6c18683170632212c424864f084a1f9c09b87a914121d8456f8101010e0c14084814505ca051c1bc401385c200740058009010a135401385710a6612d400082eb017200a432a86670cd2004c03d80cf06d2016c3b081270c9e212459a8651002d004e1708009010a1354013857100520074299879f011a002c05c80a10032000411d818b02190026170897500020bac00580b9005200742e584d50992002403d802700260314303865106860b0425785330c9e006c010834103aa007c20e841b088e0a740548660804325d417085cb0c0e12bc299801b0c9e0b041a186510042007c20e841b083e111c3ae87c9053a15dc42588490ec61ea456f8089010e0a64002826e804325d417086510b960d1409c8447087e20f4421841d0f721f6c4088763063205dc04a81311462021c0e7829880372b8c333884b109220443d482fb0bd9005e4ba82e1068a14cc2578139088e20f441b81a30fb61e2404a84c50a2628c40204013804e006c0048001001600a434882e112ea07e403d82eb017200742e584d5095e14cc009801709a2047c08e80210aee15d400f8023059619a40ed86d90ca2193c2ee884b083e1f6c3c780d708ed008e17089750a6608bc00fc2e10632007a010c2e112ea14cc25789c51096212442886510c9e1f6c3b188390f522c643958291078e2e3456f8787004610943b584c50ec20374084805700dd005e27a819506ba1c240dc401385c214cc257801d0b9602340778143007218143b58a4d0ca2193c3ed81a1107a2e34010400992ea0b8400580b90052007426a801b0b4e004c06286510686193c01384af0a66005c2688243023a2e5432a80090cce00c4077802b0aee111c20e8b8d063220f4095835680570b8401584d480630b844ba8533095e172c32780d10992100c0168577087e111c3d7841d09e62e3423b883c805b0b84015c9c5049a2122013c01b00d20002009c2e112ea006c0688001001602e4014801d09aa1a440fc818909a2047403480130aee15d401580f5004e000c05a8849167900ae00e85cb011a1814165843f088e1dcc4ba82e10ca2068c5c68319107a09244048291036e25ca013c15d09f2129c316815b008610b401d83ed13d608a407d401392ea0b84257818909a207e406885cb0d22271442588490ca2193c40487631072000c58c8291171a03d40108023011a18142f0400185c225d400580b9005200742e584d5059e0cfc00080c50c0e19441a1802700f6004c042802b0ae22cd4301884b10a2193c29c881102ae107408384468057004c00080c5001600ac00e401385c20004062800b0172009c03d82c1003a135401483430036169c167833f0622132400984d1027e078c3c6878f10721e643d2884b0efa29ac10785110909004e1708975004e01ec00e84d50052002c05c8001018a1944167833f0622193c01685331626048430188430cce15dc3958012805b0b84014800b01720b3c0f8801b0002031401384c900f60b0400e84d50686169c19f8311048a07fc2958121009e180a013c2e10002031400d85a7059e002c05c801d09aa03440138017010a0a9c015c2e112ea021425680290b96135432780b906860b3c0f8863500560484301877d0cce15ec41e883f106e10a409b83990f9a0a5c019817508660f041d7402b85c225d401484d50c9e02141a186510a8e1074015857b0af2111a015c97505c200a430385cb09aa193c328854708361f2404284ad03e218d42f980311096212425e8809102204dc56c8107052e06d421981ae804f0b8405c8029018a0d0c19f831109a2090c09f8b950f1a1e3c33387990f4a) (q (ReplayFast.packedGroup 5 0x192c26880070a6612bc00085e90d22030c2b08051016e02343ed8a9f010a13ec005815505d620dc1b1400985c2002405c80070a66007400085e90d22026c3258011041a006426a80c502760234077801f0036004a00fc2e112ea0074306809b0032169c32780070a660004348807b002a0b0401e876b01ce1f740d187c3162d006e0b5813d03ee00ba004c2e10002026c0ee80ef011a004426a801d0c96001c29985e90d220024009c08509ce27fc0aa87d680130b844ba800101360774077808d041a031400884d50cda007432786510c9609cc1be80070a6612bc2f48691018e0c7c03080c308ca0b3c0e2856109d61f5c3ee89850fb6054423389830f121f0c3fe81a308a61f243aa86dd0a2616b43b482bd086205fc1d48278800f00740008009002601ec00a801b003e001c07781f1011a02142d3849b09aa02c401380230189001e1708009094e000430a8007013604ec0588212803f07c4009807b000e02e4004801b0002005400e81e901de0234000866d0c7a0ac45698117003d006e00080130012126c00380b9003a05240778021023a00a40f882e1018a00040a4808d042a005403d85a701620b3c188801a8053001c010800903e2126c00080b106e6023a010c00900020524077808d042a004c00a807b000e02e400e81f1003f0b842d3849b09aa000410680b1018a0b3c188833f00370b844ba860d05820004336863d03da081c348864f0c7e043c11b852b0d9a007c41e81a30f822c5a009c0090936001c26a801d0002004c04284ad0036008408e81f10cda02c401380c50486069417080b9059e0c440bd84d103f60bdc13a879b0f3202bc424899c804f01ac00040218026006c004800703e200040b5849b0cda083405882a3072a099c05e818501f20acc0f782cd0131006e1708009000e000400bc0f70275004e004800109f20be415283fb07f202fc112854f03e100260b9800785c2126c26a801d0002002400385a70026021400b807b002a006c04680ef007e00840628247004725d417084d1057e00f4071860d095a1a44167817b068e231c5b9879108e61f0c3e7864f1549008638680010c2e066c14480ed04361a8c13b81870415006e00b807b0026021425680070012134424d84d5000204540af801b018a0afc197811b059e05ec25c401b81d6001a00bc2e10026001c3868001029a030400b802500ca087c0ef826c802f05342538159079a07aa009c0070002032c00e800901de07c400b80c50002004c00a80cb011a08542d3866d021618f410381f303da09b400d823704ee0a1c19b81bb119a04cc2dc80470549006e24d84d509a20b3c1a3817b00f6) (ReplayFast.packedGroup 3 0xb840048005017213440038533000217a434882cf02f604843be82f3107a1e3c541400b82e600164ba82e10002026c336837d00161c3424a80ef011a003c26a800909a2001c29984af000a021427385710ed61f6c05b400592ea0b8400e8001013619b41be800b0e1a12540468165018a18340778009001e135432784d1000e14cc2578061059e05ec002807b002a0afc01e876b0d1e17643ed85db0ef21e34424883d016e080c006894b05d203c2002c2e1013600041be800b02ca19b403082cf0e1a1254012800f09aa0024268800701fa001405f81cb04b6186c066400b85c225d4004809b001e135400e864f0ca2))) (q (ReplayFast.packedGroup 2 0xb407785750aee1dac3eb87db130625443c4883d0db21df43668b8d05e60b3c186841b049e01743ae863d060a10bc0b080890576047c541400d85a60b84000801500160014006808509ce005c046400d85c2002400284d500020054271800b01721344003801d0136192c3368119048600b42ba85770092) (q (ReplayFast.packedGroup 1 0x135408e8001010a0e440e88849015a000a000c2e112ea00040028009023a1354006800b017213440038533003a17a4348809b0c961944327866d153e) (ReplayFast.packedGroup 0 0x804b01fd000602582d305c225d400680050172002426880070d22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458864 : (runProg 6 (evenMask 217) (s2458864,get4 s2458864 0) p2458864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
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
  intro h26 h42 h54 h58 h59 h60 h61 h64 h106 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458864 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,Z976,Z1798,Z2647⟩,⟨⟨(R u1 Z376 1),Z4020,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1198,(R u71 Z1994 71),Z2844⟩,⟨⟨Z580,Z4133,Z580,Z580⟩,Z1468,Z2266,Z3299⟩,⟨Z761,Z1599,Z2410,Z3519⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3830,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1027 u5 5),Z1842,Z2685⟩,⟨⟨(R Z472 u106 106),(R Z4054 u26 26),(R Z472 u106 106),(R Z472 u106 106)⟩,Z1322,Z2045,(R Z2909 u118 118)⟩,⟨⟨(R Z630 u69 69),Z4153,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1510,(R (R Z2323 u105 105) u125 125),Z3328⟩,⟨(R u1 Z800 1),Z1638,Z2432,Z3614⟩⟩,⟨⟨⟨Z163,Z3878,Z163,Z163⟩,(R u54 (R u6 Z1077 6) 54),Z1890,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z510,Z4072,Z510,Z510⟩,Z1392,(R (R u42 Z2140 42) u58 58),(R u122 Z3092 122)⟩,⟨(R u70 Z679 70),Z1541,Z2343,Z3384⟩,⟨Z892,(R u42 Z1701 42),Z2483,Z3654⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3936,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1144 71),(R u70 Z1949 70),Z2817⟩,⟨⟨Z550,(R Z4099 u60 60),Z550,Z550⟩,Z1419,(R (R Z2222 u105 105) u123 123),Z3246⟩,⟨(R u71 Z723 71),Z1570,Z2385,Z3446⟩,⟨Z926,Z1754,(R Z2565 u58 58),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,Z983,Z1823,Z2654⟩,⟨⟨(R u65 Z396 65),Z4034,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1207,(R u71 Z2002 71),Z2849⟩,⟨⟨(R Z601 u5 5),Z4140,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1479 u89 89) u125 125),(R Z2272 u106 106),Z3308⟩,⟨Z777,(R Z1610 u64 64),Z2414,Z3557⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3839,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1039,Z1849,Z2690⟩,⟨⟨Z480,(R Z4058 u26 26),Z480,Z480⟩,(R Z1348 u59 59),Z2059,(R u57 Z2928 57)⟩,⟨⟨(R u6 Z641 6),Z4158,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1516,(R (R Z2328 u105 105) u125 125),Z3337⟩,⟨(R u65 Z824 65),(R u1 Z1653 1),Z2442,Z3620⟩⟩,⟨⟨⟨Z190,Z3882,Z190,Z190⟩,(R u70 Z1097 70),(R Z1901 u69 69),(R u54 Z2755 54)⟩,⟨⟨Z519,Z4078,Z519,Z519⟩,Z1404,Z2170,(R Z3103 u123 123)⟩,⟨(R u7 Z691 7),Z1549,Z2357,Z3390⟩,⟨Z897,Z1720,Z2487,Z3661⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3970,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),(R u7 Z1965 7),Z2824⟩,⟨⟨Z554,Z4107,Z554,Z554⟩,Z1427,(R u42 Z2227 42),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z730 71),Z1575,Z2389,Z3470⟩,⟨Z933,Z1768,Z2594,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,Z998,Z1828,Z2676⟩,⟨⟨Z421,Z4041,Z421,Z421⟩,(R u57 Z1231 57),Z2011,Z2859⟩,⟨⟨Z612,(R Z4144 u60 60),Z612,Z612⟩,Z1485,Z2283,Z3313⟩,⟨Z786,Z1623,Z2419,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,(R Z1875 u5 5),Z2695⟩,⟨⟨Z493,(R Z4062 u26 26),Z493,Z493⟩,(R (R Z1371 u89 89) u123 123),(R u57 (R u42 Z2072 42) 57),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z656,(R Z4162 u60 60),Z656,Z656⟩,Z1522,Z2333,Z3352⟩,⟨Z849,(R u65 Z1670 65),(R Z2460 u64 64),Z3627⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3886,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1120 7),(R u54 (R u6 Z1921 6) 54),(R u54 Z2771 54)⟩,⟨⟨Z527,Z4084,Z527,Z527⟩,Z1408,(R Z2194 u59 59),(R u122 Z3203 122)⟩,⟨(R u7 Z700 7),Z1561,Z2365,Z3417⟩,⟨Z903,Z1742,(R u57 Z2497 57),Z3690⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3976,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R u7 Z1973 7),Z2835⟩,⟨⟨Z563,Z4123,Z563,Z563⟩,Z1434,Z2241,(R (R Z3263 u123 123) u125 125)⟩,⟨Z745,Z1581,Z2394,Z3488⟩,⟨Z942,Z1777,(R Z2618 u59 59),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1002,Z1836,Z2681⟩,⟨⟨Z450,(R Z4049 u26 26),Z450,Z450⟩,(R Z1237 u26 26),Z2034,Z2903⟩,⟨⟨Z619,Z4149,Z619,Z619⟩,Z1497,(R Z2301 u61 61),Z3319⟩,⟨Z791,Z1634,Z2424,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1060 6),Z1881,Z2712⟩,⟨⟨Z503,Z4067,Z503,Z503⟩,Z1375,(R u57 Z2080 57),(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨(R u70 Z668 70),(R Z4166 u60 60),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1534,Z2339,Z3376⟩,⟨Z873,Z1693,Z2472,Z3645⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3930,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1129 7),(R u70 Z1938 70),Z2808⟩,⟨⟨Z533,Z4088,Z533,Z533⟩,Z1412,(R (R Z2217 u105 105) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z714 71),Z1565,(R Z2381 u106 106),Z3434⟩,⟨Z913,Z1746,(R u54 Z2547 54),Z3708⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4010 u60 60),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1186,(R u7 Z1978 7),Z2839⟩,⟨⟨Z576,Z4128,Z576,Z576⟩,(R Z1451 u61 61),Z2256,Z3295⟩,⟨Z752,Z1585,Z2399,Z3509⟩,⟨Z951,Z1786,(R Z2643 u113 113),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,Z977,Z1799,Z2648⟩,⟨⟨(R u1 Z379 1),(R Z4029 u60 60),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1200,(R u71 Z1997 71),Z2845⟩,⟨⟨Z590,Z4136,Z590,Z590⟩,(R (R Z1476 u89 89) u125 125),Z2267,Z3300⟩,⟨Z771,Z1601,Z2411,Z3524⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3833,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1032,Z1846,Z2687⟩,⟨⟨Z474,(R Z4055 u26 26),Z474,Z474⟩,(R Z1344 u59 59),Z2049,Z2910⟩,⟨⟨Z633,Z4154,Z633,Z633⟩,Z1511,(R Z2324 u105 105),Z3331⟩,⟨(R u1 Z809 1),Z1639,Z2433,Z3615⟩⟩,⟨⟨⟨Z187,Z3879,Z187,Z187⟩,(R u70 Z1086 70),Z1892,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z512,(R Z4074 u60 60),Z512,Z512⟩,(R (R Z1398 u26 26) u60 60),(R (R u42 Z2141 42) u58 58),(R u122 Z3093 122)⟩,⟨Z682,Z1543,Z2345,Z3385⟩,⟨Z894,(R u42 Z1707 42),Z2484,Z3656⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3947 u26 26),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),(R Z1952 u118 118),Z2820⟩,⟨⟨Z551,Z4103,Z551,Z551⟩,Z1420,Z2223,Z3247⟩,⟨(R u71 Z726 71),Z1571,Z2386,Z3458⟩,⟨Z928,Z1758,(R u122 Z2581 122),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,Z986,Z1824,Z2657⟩,⟨⟨(R u65 Z399 65),Z4036,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1210,(R u71 Z2003 71),Z2850⟩,⟨⟨(R Z602 u5 5),Z4141,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1480 u89 89) u125 125),(R Z2273 u106 106),Z3309⟩,⟨Z778,(R Z1611 u64 64),Z2415,Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3840,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1041,Z1850,Z2691⟩,⟨⟨Z481,(R Z4059 u26 26),Z481,Z481⟩,Z1354,Z2061,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z644 6),(R Z4159 u60 60),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1518,Z2329,Z3339⟩,⟨(R u65 Z830 65),(R u1 Z1655 1),(R Z2456 u64 64),Z3621⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3883,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1100 70),Z1905,(R u54 Z2758 54)⟩,⟨⟨Z521,Z4080,Z521,Z521⟩,Z1405,Z2181,Z3158⟩,⟨(R u7 Z694 7),Z1550,Z2358,Z3412⟩,⟨Z898,Z1722,(R u57 Z2490 57),Z3663⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3972,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u7 Z1967 7),Z2829⟩,⟨⟨Z557,Z4108,Z557,Z557⟩,Z1428,(R u42 Z2234 42),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z732 71),Z1576,Z2390,Z3472⟩,⟨Z935,Z1773,Z2601,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,Z999,Z1830,Z2678⟩,⟨⟨(R u42 Z425 42),(R Z4045 u60 60),(R u42 Z425 42),(R u42 Z425 42)⟩,(R u57 Z1232 57),Z2016,Z2890⟩,⟨⟨Z613,Z4145,Z613,Z613⟩,Z1490,(R Z2297 u61 61),Z3316⟩,⟨Z787,Z1627,Z2420,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),(R Z1876 u5 5),Z2697⟩,⟨⟨Z495,Z4063,Z495,Z495⟩,(R (R Z1372 u89 89) u123 123),(R u57 (R u42 Z2074 42) 57),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u70 Z661 70),Z4163,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1523,(R u42 Z2335 42),Z3372⟩,⟨Z852,(R u65 Z1673 65),(R Z2461 u64 64),Z3633⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3907 u26 26),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1122 7),(R u6 Z1923 6),(R u54 Z2776 54)⟩,⟨⟨Z528,Z4085,Z528,Z528⟩,Z1409,(R Z2196 u59 59),Z3211⟩,⟨(R u7 Z701 7),Z1562,(R Z2376 u106 106),Z3425⟩,⟨Z905,(R Z1743 u106 106),(R u57 Z2499 57),Z3691⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3983 u26 26),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,(R u7 Z1974 7),Z2836⟩,⟨⟨Z566,Z4124,Z566,Z566⟩,Z1440,(R Z2248 u60 60),Z3292⟩,⟨Z746,Z1582,Z2395,Z3491⟩,⟨Z945,Z1778,Z2630,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1003,Z1837,Z2682⟩,⟨⟨Z453,(R Z4050 u26 26),Z453,Z453⟩,Z1312,Z2035,(R Z2906 u118 118)⟩,⟨⟨Z622,(R Z4150 u60 60),Z622,Z622⟩,(R Z1502 u26 26),Z2304,Z3320⟩,⟨Z792,Z1635,Z2425,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1063 6),Z1884,Z2742⟩,⟨⟨Z504,Z4069,Z504,Z504⟩,Z1380,(R u42 Z2118 42),(R u122 Z3089 122)⟩,⟨⟨(R u70 Z670 70),Z4167,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1535,(R u42 Z2340 42),Z3378⟩,⟨Z876,(R u42 Z1695 42),Z2474,Z3651⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3932,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1130 7),(R u70 Z1940 70),Z2811⟩,⟨⟨Z539,Z4089,Z539,Z539⟩,Z1413,(R (R Z2219 u105 105) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z717 71),Z1566,Z2382,Z3439⟩,⟨Z916,Z1749,(R u54 Z2548 54),Z3710⟩⟩,⟨⟨⟨Z368,Z4015,Z368,Z368⟩,Z1191,(R u71 Z1988 71),Z2840⟩,⟨⟨Z577,(R Z4129 u60 60),Z577,Z577⟩,(R Z1452 u61 61),Z2257,Z3296⟩,⟨Z755,Z1586,Z2401,Z3510⟩,⟨Z953,Z1789,(R (R Z2644 u113 113) u123 123),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R u1 Z17 1),(R u1 Z17 1)⟩,Z978,Z1800,Z2650⟩,⟨⟨(R u1 Z382 1),(R Z4032 u26 26),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1202,(R u71 Z1999 71),Z2846⟩,⟨⟨Z596,(R Z4137 u60 60),Z596,Z596⟩,(R (R Z1477 u89 89) u125 125),Z2269,Z3305⟩,⟨Z772,Z1608,Z2412,Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3835,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1034,Z1847,Z2688⟩,⟨⟨Z477,(R Z4056 u26 26),Z477,Z477⟩,(R Z1345 u59 59),Z2051,(R Z2911 u118 118)⟩,⟨⟨(R u6 Z635 6),(R Z4155 u60 60),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1512,(R (R Z2325 u105 105) u125 125),Z3333⟩,⟨Z814,(R u1 Z1644 1),Z2434,Z3616⟩⟩,⟨⟨⟨Z188,Z3880,Z188,Z188⟩,(R u70 Z1089 70),Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z513,Z4075,Z513,Z513⟩,Z1402,(R (R u42 Z2142 42) u58 58),(R u122 Z3094 122)⟩,⟨Z686,Z1544,(R u42 Z2346 42),Z3386⟩,⟨Z895,(R u42 Z1710 42),Z2485,Z3658⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3948 u26 26),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),Z1958,Z2821⟩,⟨⟨Z552,Z4105,Z552,Z552⟩,Z1421,(R u42 Z2224 42),Z3257⟩,⟨(R u71 Z727 71),Z1572,Z2387,Z3467⟩,⟨Z929,Z1760,Z2583,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,Z988,Z1825,Z2663⟩,⟨⟨(R u65 Z405 65),Z4038,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1212,(R u71 Z2004 71),Z2855⟩,⟨⟨Z609,Z4142,Z609,Z609⟩,Z1481,(R Z2275 u106 106),Z3310⟩,⟨Z781,(R Z1612 u64 64),Z2416,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1043,Z1851,Z2692⟩,⟨⟨Z484,(R (R Z4060 u26 26) u60 60),Z484,Z484⟩,Z1365,(R u57 (R u42 Z2067 42) 57),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u6 Z647 6),Z4160,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1519,(R u42 Z2330 42),Z3341⟩,⟨(R (R Z840 u89 89) u113 113),(R u1 Z1659 1),(R Z2458 u64 64),Z3623⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3884,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1105 u118 118),(R u54 (R u6 Z1915 6) 54),(R u54 Z2764 54)⟩,⟨⟨Z522,Z4082,Z522,Z522⟩,Z1406,(R Z2191 u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u7 Z695 7),Z1552,Z2359,Z3413⟩,⟨Z900,Z1731,(R u57 Z2493 57),Z3670⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3973 u60 60),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R u7 Z1968 7),Z2833⟩,⟨⟨Z560,Z4109,Z560,Z560⟩,Z1429,(R u42 Z2236 42),(R Z3261 u125 125)⟩,⟨Z735,Z1578,Z2392,Z3477⟩,⟨Z937,Z1774,(R Z2615 u59 59),Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1000,Z1832,Z2679⟩,⟨⟨(R u42 Z434 42),Z4046,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u57 Z1234 57),Z2022,Z2892⟩,⟨⟨Z616,Z4147,Z616,Z616⟩,Z1491,(R Z2299 u61 61),Z3317⟩,⟨Z789,Z1629,Z2421,Z3582⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1053 u69 69),Z1879,Z2700⟩,⟨⟨Z500,Z4064,Z500,Z500⟩,(R Z1373 u123 123),(R u57 Z2076 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u70 Z664 70),Z4164,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1532,(R u42 Z2336 42),Z3373⟩,⟨Z858,(R u65 Z1679 65),Z2470,Z3641⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3908 u26 26),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1126 7),(R u54 (R u6 Z1924 6) 54),Z2806⟩,⟨⟨Z530,Z4086,Z530,Z530⟩,Z1410,Z2205,Z3231⟩,⟨(R u7 Z703 7),Z1563,(R Z2378 u106 106),Z3427⟩,⟨Z907,(R Z1744 u106 106),(R u57 Z2503 57),Z3696⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3984 u26 26),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1168,(R u7 Z1976 7),Z2837⟩,⟨⟨Z574,Z4125,Z574,Z574⟩,Z1442,Z2254,Z3293⟩,⟨Z749,Z1583,Z2396,Z3495⟩,⟨Z947,Z1780,(R (R Z2641 u113 113) u123 123),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3824,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1004,Z1839,Z2683⟩,⟨⟨Z459,(R Z4051 u26 26),Z459,Z459⟩,(R u122 Z1315 122),Z2038,(R Z2907 u118 118)⟩,⟨⟨Z625,Z4151,Z625,Z625⟩,Z1508,Z2311,Z3321⟩,⟨(R u1 Z795 1),Z1636,Z2427,Z3602⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,(R u54 (R u6 Z1073 6) 54),Z1886,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z506,Z4070,Z506,Z506⟩,Z1381,(R u42 Z2128 42),(R u122 Z3090 122)⟩,⟨(R u70 Z674 70),Z1537,(R u42 Z2341 42),Z3380⟩,⟨Z882,Z1696,Z2476,Z3652⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3933 u60 60),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),(R u70 Z1944 70),Z2814⟩,⟨⟨Z540,Z4095,Z540,Z540⟩,Z1415,(R (R Z2220 u105 105) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z720 71),Z1567,Z2383,Z3441⟩,⟨Z919,Z1751,(R u54 Z2553 54),Z3712⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z4016 u26 26),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1194,(R u71 Z1991 71),Z2841⟩,⟨⟨Z578,Z4131,Z578,Z578⟩,(R Z1454 u61 61),Z2258,Z3297⟩,⟨Z758,Z1587,Z2404,Z3512⟩,⟨Z959,Z1794,(R Z2645 u123 123),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3776,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,Z1820,Z2651⟩,⟨⟨(R u1 Z385 1),Z4033,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1204,(R u71 Z2000 71),Z2847⟩,⟨⟨Z599,Z4138,Z599,Z599⟩,(R Z1478 u125 125),(R Z2270 u106 106),Z3307⟩,⟨Z775,(R Z1609 u64 64),Z2413,Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3837,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1037,Z1848,Z2689⟩,⟨⟨Z478,(R Z4057 u26 26),Z478,Z478⟩,(R Z1347 u59 59),Z2054,(R u57 Z2926 57)⟩,⟨⟨(R u6 Z638 6),Z4156,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1513,(R (R Z2327 u105 105) u125 125),Z3335⟩,⟨(R u65 Z821 65),(R u1 Z1647 1),Z2435,Z3619⟩⟩,⟨⟨⟨Z189,Z3881,Z189,Z189⟩,(R u70 Z1091 70),(R Z1900 u69 69),(R u54 Z2754 54)⟩,⟨⟨Z516,Z4077,Z516,Z516⟩,Z1403,(R (R u42 Z2143 42) u58 58),Z3096⟩,⟨(R u7 Z688 7),Z1547,(R u42 Z2348 42),Z3388⟩,⟨Z896,Z1716,Z2486,Z3660⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3966,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),(R u7 Z1962 7),Z2823⟩,⟨⟨Z553,Z4106,Z553,Z553⟩,Z1423,(R u42 Z2225 42),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z729 71),Z1573,Z2388,Z3469⟩,⟨Z931,Z1763,(R (R Z2590 u113 113) u118 118),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,Z994,Z1827,Z2675⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4040,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1229 57),Z2005,Z2857⟩,⟨⟨Z610,Z4143,Z610,Z610⟩,Z1484,Z2276,Z3311⟩,⟨Z784,Z1616,Z2418,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,Z1852,Z2693⟩,⟨⟨Z490,(R Z4061 u26 26),Z490,Z490⟩,(R (R Z1370 u89 89) u123 123),(R u57 (R u42 Z2070 42) 57),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u6 Z650 6),Z4161,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1520,Z2332,Z3351⟩,⟨Z845,Z1661,(R Z2459 u64 64),Z3625⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3885,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,(R u6 Z1918 6),(R u54 Z2770 54)⟩,⟨⟨Z526,Z4083,Z526,Z526⟩,Z1407,(R Z2193 u59 59),(R u122 Z3196 122)⟩,⟨(R u7 Z697 7),Z1553,Z2363,Z3415⟩,⟨Z902,(R Z1741 u106 106),(R u57 Z2496 57),Z3689⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3974 u60 60),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R u7 Z1971 7),Z2834⟩,⟨⟨Z562,(R Z4110 u60 60),Z562,Z562⟩,Z1431,(R u42 Z2238 42),(R Z3262 u123 123)⟩,⟨Z739,Z1579,Z2393,Z3481⟩,⟨Z939,Z1775,(R Z2616 u59 59),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,Z1833,Z2680⟩,⟨⟨(R Z442 u26 26),(R Z4048 u26 26),(R Z442 u26 26),(R Z442 u26 26)⟩,(R u57 Z1235 57),Z2028,Z2902⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1496,(R Z2300 u61 61),Z3318⟩,⟨Z790,Z1630,Z2422,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1057,Z1880,(R u54 Z2706 54)⟩,⟨⟨Z501,Z4065,Z501,Z501⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2078 57),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u70 Z667 70),(R Z4165 u60 60),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1533,Z2337,Z3375⟩,⟨(R Z866 u26 26),(R (R Z1687 u105 105) u113 113),Z2471,Z3642⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3926,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1127 7),(R u70 Z1935 70),Z2807⟩,⟨⟨Z531,(R Z4087 u60 60),Z531,Z531⟩,Z1411,Z2214,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z709,Z1564,(R Z2380 u106 106),Z3433⟩,⟨Z911,(R Z1745 u106 106),Z2541,Z3707⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4009 u60 60),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1181,(R u7 Z1977 7),Z2838⟩,⟨⟨Z575,Z4127,Z575,Z575⟩,(R Z1450 u61 61),Z2255,Z3294⟩,⟨Z751,Z1584,Z2398,Z3501⟩,⟨Z950,Z1783,(R (R Z2642 u113 113) u123 123),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3825,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1006,Z1841,Z2684⟩,⟨⟨(R Z469 u106 106),(R Z4053 u26 26),(R Z469 u106 106),(R Z469 u106 106)⟩,(R Z1316 u89 89),Z2043,(R Z2908 u118 118)⟩,⟨⟨(R Z627 u69 69),Z4152,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1509,Z2317,Z3323⟩,⟨(R u1 Z798 1),Z1637,Z2430,Z3613⟩⟩,⟨⟨⟨Z162,Z3877,Z162,Z162⟩,(R u54 (R u6 Z1076 6) 54),Z1889,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z507,Z4071,Z507,Z507⟩,Z1383,(R (R u42 Z2138 42) u58 58),(R u122 Z3091 122)⟩,⟨(R u70 Z677 70),Z1538,(R u42 Z2342 42),Z3382⟩,⟨Z886,(R u42 Z1698 42),Z2482,Z3653⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3934 u60 60),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),(R u70 Z1946 70),Z2815⟩,⟨⟨Z549,Z4097,Z549,Z549⟩,Z1418,(R Z2221 u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u71 Z721 71),Z1569,Z2384,Z3443⟩,⟨Z925,Z1752,(R u54 Z2560 54),Z3713⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4017,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1196,(R u71 Z1993 71),Z2843⟩,⟨⟨Z579,Z4132,Z579,Z579⟩,Z1462,Z2259,Z3298⟩,⟨Z760,Z1590,Z2409,Z3517⟩,⟨Z965,Z1795,(R (R Z2646 u113 113) u123 123),Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458864 ok2458864)
