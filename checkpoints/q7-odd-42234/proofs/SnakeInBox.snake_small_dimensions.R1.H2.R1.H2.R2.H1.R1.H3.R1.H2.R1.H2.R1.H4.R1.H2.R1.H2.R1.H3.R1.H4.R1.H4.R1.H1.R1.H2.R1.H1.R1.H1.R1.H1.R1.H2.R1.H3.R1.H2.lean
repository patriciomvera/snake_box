import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140753327751344) (lf 155653) (lf 155653)) (node (lf 8265006124671624773776) (lf 1573009) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117039) (lf 136903761928345)) (node (node (lf 385055) (lf 9482770506747171569856) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 139650191573046) (lf 58827831894059) (lf 58827831894059)) (lf 125908377215173) (lf 53332690034719)) (node (node (lf 47830433718291) (lf 3162431) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840803) (lf 126459138850916) (lf 3959840803) (lf 3959840803)) (lf 120410416439491) (lf 6778806339)) (node (node (lf 120409073901723) (lf 14228168788) (lf 120409073901723) (lf 120409073901723)) (lf 16711688377) (lf 8265082710607389065360) (lf 495454789460115498))) (node (node (node (lf 1597603) (lf 2089195) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 15704662122) (lf 1351717) (lf 1351717)) (lf 106115691323553) (lf 423388948615282762)) (node (node (lf 270353) (lf 3178765) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 14631305306) (lf 4094009387) (lf 4094009387)) (lf 113812943986883) (lf 140202833862875)) (node (node (lf 118208171532435) (lf 3195211) (lf 118208171532435) (lf 118208171532435)) (lf 270246767524872212) (lf 7315497029) (lf 486445941139456068)) (node (node (lf 10805813403) (lf 16912523388) (lf 10805813403) (lf 10805813403)) (lf 279255615845777434) (lf 50583239802948) (lf 130307900350669))) (node (node (node (lf 1122439) (lf 139104127525053) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 125354526933016) (lf 1368103) (lf 1368103)) (lf 5033730115) (lf 68725718605853)) (node (node (lf 3025491222364862709779) (lf 3211543) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3154468903) (lf 138551887888456) (lf 3154468903) (lf 3154468903)) (lf 44535120453641) (lf 1843297)) (node (node (lf 144128933447761928) (lf 3178857) (lf 144128933447761928) (lf 144128933447761928)) (lf 279253966913945622) (lf 5302214727) (lf 61029808136231)) (node (node (lf 4228112411) (lf 1572999) (lf 4228112411) (lf 4228112411)) (lf 139101174472891) (lf 47834326425623) (lf 69826438291535))) (node (node (node (lf 630829) (lf 141304359002305) (lf 630829) (lf 630829)) (node (lf 8486322024707295297670) (lf 128654940913716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55530505150531) (lf 121510733455517)) (node (node (lf 86321931657363) (lf 3211559) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783085) (lf 136353804124246) (lf 106114751783085) (lf 106114751783085)) (lf 936859236700815496) (lf 123710025179297)) (node (node (lf 7969822186296669536392) (lf 1187845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1405189058262908952) (lf 8781650092566125297862) (lf 66527500755017)) (node (node (lf 1318945) (lf 15704580202) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 119311441764505) (lf 140203773452495)))) (node (node (node (node (lf 286739) (lf 6577340466) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 14228267092) (lf 2885984291) (lf 2885984291)) (lf 140200551866527) (lf 9150593986187843141784)) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 96218878664867) (lf 117660227125306) (lf 96218878664867) (lf 96218878664867)) (lf 8412670172895966150788) (lf 69825498701903)) (node (node (lf 47832446984211) (lf 3350935) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638579221) (lf 139653278580836) (lf 31339638579221) (lf 31339638579221)) (lf 1053955576194228418) (lf 6913024035)) (node (node (lf 981886983818403986) (lf 14630821978) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 5704933395) (lf 59930565189709))) (node (node (node (lf 172037) (lf 1925307) (lf 172037) (lf 172037)) (node (lf 10773348923200854310916) (lf 16912621692) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115557105825) (lf 423388398255423514)) (node (node (lf 1450129) (lf 3293453) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 15705047146) (lf 7315365933) (lf 7315365933)) (lf 127007486189767) (lf 123710025162911)) (node (node (lf 7895918115861830975622) (lf 3211601) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366442524820) (lf 15906480331) (lf 486445941139210276)) (node (node (lf 10805813397) (lf 1187847) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 50583239688212) (lf 15906676909))) (node (node (node (lf 1122313) (lf 8523726942) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 138548666662936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5570617411) (lf 68725987057741)) (node (node (lf 84672462880915) (lf 3195163) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468967) (lf 123159530176596) (lf 7449468967) (lf 7449468967)) (lf 360328107062231048) (lf 53332555735073)) (node (node (lf 252219172996677640) (lf 3211631) (lf 252219172996677640) (lf 252219172996677640)) (lf 105015642742935) (lf 7449731143) (lf 468430992672604198)) (node (node (lf 6375858207) (lf 14228185172) (lf 6375858207) (lf 6375858207)) (lf 106115557138605) (lf 47834259308566) (lf 13503584176538181550126))) (node (node (node (lf 1679505) (lf 17249067233) (lf 1679505) (lf 1679505)) (node (lf 12416589991) (lf 102266795671606) (lf 12416589991) (lf 12416589991)) (lf 55531042054213) (lf 139103322218701)) (node (node (lf 117108525670547) (lf 3195179) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460911) (lf 125358956118106) (lf 12953460911) (lf 12953460911)) (lf 58829979623499) (lf 141302345474265)) (node (node (lf 50031738724379) (lf 10201636888) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297269) (lf 12396576851988690042896) (lf 61030211084387)) (node (node (lf 10625756950164884652048) (lf 16912539772) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 69823216705583) (lf 136903762043081) (lf 16040960209)))) (node (node (node (node (lf 1204357) (lf 17181909176) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 14630920282) (lf 3422871587) (lf 3422871587)) (lf 9371810785588751548590) (lf 52233044189259)) (node (node (lf 1433735) (lf 3285391) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 126456320278586) (lf 129204361715875) (lf 129204361715875)) (lf 56629748359235) (lf 52232909938719)) (node (node (lf 84023517546408279781031942) (lf 3260741) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33538930286629) (lf 139653412798566) (lf 33538930286629) (lf 33538930286629)) (lf 1679437) (lf 59930430972003)) (node (node (lf 6241361947) (lf 15301910628) (lf 6241361947) (lf 6241361947)) (lf 33539064422427) (lf 6107586627) (lf 68726792429645))) (node (node (node (lf 1220741) (lf 68726792364093) (lf 1220741) (lf 1220741)) (node (lf 15369281699) (lf 100065759117336) (lf 15369281699) (lf 15369281699)) (lf 7121298999747529801888) (lf 53332555817045)) (node (node (lf 1812111379) (lf 3244303) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 116561655005256) (lf 11879686309) (lf 11879686309)) (lf 127008023044291) (lf 140202699612375)) (node (node (lf 1253401) (lf 3227987) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 14832738501) (lf 15369535652)) (node (node (lf 14832345237) (lf 10201653272) (lf 14832345237) (lf 14832345237)) (lf 68723570860061) (lf 120960776315076) (lf 139104127590573))) (node (node (node (lf 7379382255801213173892) (lf 17249067247) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 12886376500) (lf 15503515811) (lf 15503515811)) (lf 13356277955) (lf 105180088500219139439820828)) (node (node (lf 46732801122323) (lf 3244321) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 136353669906516) (lf 12819243183) (lf 12819243183)) (lf 114912455614661) (lf 53332622835744)) (node (node (lf 119309428007063) (lf 3252619) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552431766) (lf 14966989007) (lf 15973802182)) (node (node (lf 14966595743) (lf 14630838362) (lf 14966595743) (lf 14966595743)) (lf 139101174472861) (lf 122060287959238) (lf 16040943791))) (node (node (node (lf 1417373) (lf 141304224751809) (lf 1417373) (lf 1417373)) (node (lf 828759099600830600) (lf 117659958689846) (lf 828759099600830600) (lf 828759099600830600)) (lf 97926681115943859833552900) (lf 8265136760400524181660)) (node (node (lf 117110136316053) (lf 3326251) (lf 117110136316053) (lf 117110136316053)) (node (lf 1581233) (lf 138553095848026) (lf 1581233) (lf 1581233)) (lf 12175256455500821782594) (lf 9445746397716005191888)) (node (node (lf 10404368998033204142098) (lf 12214902838) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416639129) (lf 14027448525) (lf 59930565173291)) (node (node (lf 123705863954585) (lf 10201735192) (lf 123705863954585) (lf 123705863954585)) (lf 11732412989545260630046) (lf 136904298930389) (lf 17248919761)))) (node (node (node (node (lf 1335431) (lf 2089213) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 15302008932) (lf 11208532131) (lf 11208532131)) (lf 106115691421873) (lf 52232909905995)) (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 139650460008506) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687883331) (lf 69825364418591)) (node (node (lf 100615985504407) (lf 3227975) (lf 100615985504407) (lf 100615985504407)) (node (lf 270246767524986916) (lf 138555109113976) (lf 270246767524986916) (lf 270246767524986916)) (lf 5436448837) (lf 59930430971973)) (node (node (lf 4093878293) (lf 15704563818) (lf 4093878293) (lf 4093878293)) (lf 279256166205636650) (lf 51132995625029) (lf 15906726117))) (node (node (node (lf 73735) (lf 68726725247036) (lf 73735) (lf 73735)) (node (lf 15369347237) (lf 116558433779736) (lf 15369347237) (lf 15369347237)) (lf 9445602264933327044768) (lf 51133398294605)) (node (node (lf 3422740499) (lf 3178773) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 125357748158536) (lf 15906218149) (lf 15906218149)) (lf 8486466157489704943750) (lf 8265145767599913156766)) (node (node (lf 18143619768329) (lf 3342685) (lf 18143619768329) (lf 18143619768329)) (lf 34638307680279) (lf 1695823) (lf 57731273482279)) (node (node (lf 2214846487) (lf 12214919222) (lf 2214846487) (lf 2214846487)) (lf 11658900734477227884572) (lf 990910679573102740) (lf 61030076833871))) (node (node (node (lf 237573) (lf 17114587327) (lf 237573) (lf 237573)) (node (lf 100617059360931) (lf 119858847760436) (lf 100617059360931) (lf 100617059360931)) (lf 1613893) (lf 139103322218715)) (node (node (lf 46732801187861) (lf 3195173) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 123159664394326) (lf 12819226791) (lf 12819226791)) (lf 119310502125705) (lf 141302345490653)) (node (node (lf 119307817394313) (lf 1105925) (lf 119307817394313) (lf 119307817394313)) (lf 66524279136309) (lf 16040714443) (lf 130857387475110)) (node (node (lf 12819095703) (lf 15301927012) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697964) (lf 122060220711062) (lf 17114718415))) (node (node (node (lf 253969) (lf 17249018081) (lf 253969) (lf 253969)) (node (lf 101166882275464) (lf 126456051843126) (lf 101166882275464) (lf 101166882275464)) (lf 117111747289283) (lf 1826911)) (node (node (lf 7822230220957683957892) (lf 3277113) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 128657893703776) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 9445746397715736690848)) (node (node (lf 120407060603027) (lf 1572997) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184565) (lf 123709085556937) (lf 495455339820105802)) (node (node (lf 123708011454621) (lf 12215001142) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117051) (lf 136903762026649) (lf 140753462198448))))) (node (node (node (node (node (lf 286725) (lf 811091) (lf 286725) (lf 286725)) (node (lf 8265006124671624741008) (lf 13422362641) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200686117023) (lf 9150593986187843240136)) (node (node (lf 647199) (lf 3162371) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 12886425658) (lf 58827831861283) (lf 58827831861283)) (lf 125908377247941) (lf 53332690001999)) (node (node (lf 30238650343447) (lf 3211583) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840787) (lf 128658162139236) (lf 3959840787) (lf 3959840787)) (lf 129206509461699) (lf 6778806307)) (node (node (lf 837756402579759250) (lf 14362001413) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184537) (lf 5839167571) (lf 1071986469458493610))) (node (node (node (lf 873787397950718084) (lf 2089179) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 16643981329) (lf 55528894275619) (lf 55528894275619)) (lf 141300197744801) (lf 423388948615282714)) (node (node (lf 663569) (lf 3195149) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 15033958496) (lf 7315234859) (lf 7315234859)) (lf 118210990497987) (lf 123710025195679)) (node (node (lf 118209782145171) (lf 3244363) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447573) (lf 7315628109) (lf 486445941139456036)) (node (node (lf 10537361557) (lf 17046683653) (lf 10537361557) (lf 10537361557)) (lf 12819325099) (lf 50583239802900) (lf 130307900350637))) (node (node (node (lf 1237127) (lf 1153060608667254972) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 126454038577176) (lf 56628003266595) (lf 56628003266595)) (lf 5570601027) (lf 53332555767885)) (node (node (lf 10134659219) (lf 3227927) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 139651399532616) (lf 4228243499) (lf 4228243499)) (lf 57729796874309) (lf 53332690051153)) (node (node (lf 252219172996694036) (lf 3178861) (lf 252219172996694036) (lf 252219172996694036)) (lf 252231819058266134) (lf 6375989323) (lf 495453140528414790)) (node (node (lf 6375596059) (lf 13422362631) (lf 6375596059) (lf 6375596059)) (lf 103916399665325) (lf 52232641372183) (lf 69826438291503))) (node (node (node (lf 9887797121271134814212) (lf 17249067257) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879637157) (lf 136351522422836) (lf 11879637157) (lf 11879637157)) (lf 55531042021443) (lf 123709890928845)) (node (node (lf 99516071190675) (lf 3227943) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 138552827412566) (lf 11879702701) (lf 11879702701)) (lf 972888033719779464) (lf 123710025113761)) (node (node (lf 7969822190145161576584) (lf 1089553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719541) (lf 1712209) (lf 66527500738633)) (node (node (lf 53328528793625) (lf 16643981319) (lf 53328528793625) (lf 53328528793625)) (lf 34638576148527) (lf 123709622509769) (lf 140203773452463)))) (node (node (node (node (lf 548883) (lf 2039929) (lf 548883) (lf 548883)) (node (lf 3422855203) (lf 14362001425) (lf 3422855203) (lf 3422855203)) (lf 140200551833775) (lf 9150593986187708924056)) (node (node (lf 1433745) (lf 3227907) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (lf 8412670172896167501956) (lf 69825498701855)) (node (node (lf 47832447049751) (lf 3178821) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661834789) (lf 128658296356966) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398221003) (lf 7181459523)) (node (node (lf 1286173) (lf 15033171973) (lf 1286173) (lf 1286173)) (lf 34638710399019) (lf 6107619411) (lf 59930565189677))) (node (node (node (lf 303109) (lf 1794235) (lf 303109) (lf 303109)) (node (lf 10773348927599370608644) (lf 17046683665) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 141300197728433) (lf 14967087323)) (node (node (lf 1712273) (lf 3326221) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 16644571256) (lf 11611234469) (lf 11611234469)) (lf 127008023060679) (lf 140202833862863)) (node (node (lf 7896026202252887867526) (lf 3293521) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101167217803412) (lf 14027432133) (lf 130307497435301)) (node (node (lf 12684894365) (lf 1105937) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 121510599237829) (lf 16980484301))) (node (node (node (lf 9739988966106397196292) (lf 8523726910) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 139648178307096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6644359235) (lf 68725987057693)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 125358553464916) (lf 7449600047) (lf 7449600047)) (lf 468414498119122952) (lf 53332622934096)) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (lf 104465954168998) (lf 7449862223) (lf 495453140528185382)) (node (node (lf 10805829787) (lf 14362001415) (lf 10805829787) (lf 10805829787)) (lf 106115557138589) (lf 51682885550102) (lf 16040943847))) (node (node (node (lf 1286277) (lf 17249067201) (lf 1286277) (lf 1286277)) (node (lf 12416508041) (lf 12886392886) (lf 12416508041) (lf 12416508041)) (lf 55531042086981) (lf 139103322218653)) (node (node (lf 117110136283283) (lf 3244331) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 126458467762266) (lf 12953460909) (lf 12953460909)) (lf 50033081278531) (lf 123709890961569)) (node (node (lf 50031738740763) (lf 12080021509) (lf 50031738740763) (lf 50031738740763)) (lf 12953526455) (lf 12396644407632502292496) (lf 61030211084363)) (node (node (lf 106113677910173) (lf 17046683655) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705567) (lf 119311441666201) (lf 16040960177)))) (node (node (node (node (lf 1335429) (lf 140754200232120) (lf 1335429) (lf 1335429)) (node (lf 3422904355) (lf 15033171985) (lf 3422904355) (lf 3422904355)) (lf 9371810785588751548574) (lf 52233044189211)) (node (node (lf 1695879) (lf 3293443) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 128655343566906) (lf 129205167055019) (lf 129205167055019)) (lf 47834058006599) (lf 69825364451407)) (node (node (lf 87421443301523) (lf 3342661) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538930286613) (lf 136355146301546) (lf 33538930286613) (lf 33538930286613)) (lf 5167996997) (lf 59930162520133)) (node (node (lf 2214830101) (lf 15435874309) (lf 2214830101) (lf 2214830101)) (lf 34638576115755) (lf 6107586579) (lf 68726792429613))) (node (node (node (lf 1351813) (lf 8389492828) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 102264782405656) (lf 125905692565667) (lf 125905692565667)) (lf 9445602264933595545776) (lf 53332555817037)) (node (node (lf 3422724115) (lf 3260687) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 117661166649416) (lf 12685025453) (lf 12685025453)) (lf 127008023109831) (lf 122610245099679)) (node (node (lf 18143619768341) (lf 3277139) (lf 18143619768341) (lf 18143619768341)) (lf 34638441930791) (lf 15906480325) (lf 129757741613220)) (node (node (lf 14832607389) (lf 12080021511) (lf 14832607389) (lf 14832607389)) (lf 68723570810925) (lf 120960776315028) (lf 9298226494919463764140))) (node (node (node (lf 237585) (lf 17249067199) (lf 237585) (lf 237585)) (node (lf 12282355879) (lf 109963242962996) (lf 12282355879) (lf 12282355879)) (lf 13624713411) (lf 105181121531399715726917660)) (node (node (lf 29139004497941) (lf 3277089) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 138552693194836) (lf 16040468655) (lf 16040468655)) (lf 119310502125765) (lf 53332488618016)) (node (node (lf 88520954912905) (lf 3187075) (lf 88520954912905) (lf 88520954912905)) (lf 104465886920854) (lf 16040730831) (lf 15973802150)) (node (node (lf 10671579287) (lf 15033171975) (lf 10671579287) (lf 10671579287)) (lf 139100905971885) (lf 122060287959190) (lf 17114718439))) (node (node (node (lf 1679517) (lf 17249050849) (lf 1679517) (lf 1679517)) (node (lf 101166882275492) (lf 119858981978166) (lf 101166882275492) (lf 101166882275492)) (lf 112713432342723) (lf 9298167940976811278492)) (node (node (lf 117110136348821) (lf 3178809) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 139652607492186) (lf 3691421747) (lf 3691421747)) (lf 12175328513094859710530) (lf 8302034753247350751392)) (node (node (lf 87421711769747) (lf 12482723845) (lf 87421711769747) (lf 87421711769747)) (lf 16711622839) (lf 123709085573321) (lf 59930564976683)) (node (node (lf 123708011454623) (lf 12080021521) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405495) (lf 123709622493337) (lf 17248919729)))) (node (node (node (node (lf 1597575) (lf 2072811) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 15435874321) (lf 11476967587) (lf 11476967587)) (lf 106115691421857) (lf 52232909905947)) (node (node (lf 927837191354318982) (lf 3178761) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 13423345736) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687948871) (lf 105784551419033653416149022)) (node (node (lf 118208171548823) (lf 3260743) (lf 118208171548823) (lf 118208171548823)) (node (lf 270246767524986900) (lf 139654620758136) (lf 270246767524986900) (lf 270246767524986900)) (lf 6241787981) (lf 59930430971941)) (node (node (lf 6241361941) (lf 16643981317) (lf 6241361941) (lf 6241361941)) (lf 279256166205636634) (lf 51132995624981) (lf 16980484331))) (node (node (node (lf 188423) (lf 17249050861) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 117657945423896) (lf 15369412773) (lf 15369412773)) (lf 9445602263833815416992) (lf 68725718605909)) (node (node (lf 5570224147) (lf 3195157) (lf 5570224147) (lf 5570224147)) (node (lf 15906349229) (lf 126457259802696) (lf 15906349229) (lf 15906349229)) (lf 1646665) (lf 9371954918371161129118)) (node (node (lf 31338296188951) (lf 3162463) (lf 31338296188951) (lf 31338296188951)) (lf 30239992635415) (lf 5436465223) (lf 61029942616103)) (node (node (lf 4228128799) (lf 12482723847) (lf 4228128799) (lf 4228128799)) (lf 106115557187765) (lf 1761367) (lf 61030076833839))) (node (node (node (lf 368645) (lf 140203773386943) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 123157382692916) (lf 127005338427555) (lf 127005338427555)) (lf 46734143692867) (lf 123709890977949)) (node (node (lf 83417800140907063963435012) (lf 3227941) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 125358687682646) (lf 16040452263) (lf 16040452263)) (lf 119311039013061) (lf 123710025212065)) (node (node (lf 6789122479188201341064) (lf 1089543) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 14966972615) (lf 130857387475110)) (node (node (lf 14966579351) (lf 15435874311) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401697948) (lf 123709622509781) (lf 17114718383))) (node (node (node (lf 385041) (lf 17249018049) (lf 385041) (lf 385041)) (node (lf 101166882259080) (lf 128655075131446) (lf 101166882259080) (lf 101166882259080)) (lf 125908377182403) (lf 53332690034775)) (node (node (lf 7822230220957885309060) (lf 3309881) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959873587) (lf 136354475212896) (lf 3959873587) (lf 3959873587)) (lf 120410282221763) (lf 9445746396616225063072)) (node (node (lf 120409073885339) (lf 13422362629) (lf 120409073885339) (lf 120409073885339)) (lf 12416622745) (lf 14027432137) (lf 495455339820105770)) (node (node (lf 123708011454617) (lf 12482723857) (lf 123708011454617) (lf 123708011454617)) (lf 106115691372719) (lf 136904298930377) (lf 130857723101360))))) (node (node (node (node (node (lf 155655) (lf 811059) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 13422960712) (lf 1335331) (lf 1335331)) (lf 105015911309487) (lf 9150593986187843240088)) (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 109963645616186) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7822338331541218279556) (lf 69825498701911)) (node (node (lf 47830836387863) (lf 3277119) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482805) (lf 136354743648356) (lf 1482805) (lf 1482805)) (lf 129207314800843) (lf 7181492323)) (node (node (lf 981871590655615122) (lf 14362386518) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622809) (lf 6107603027) (lf 1941613))) (node (node (node (lf 1089541) (lf 2089147) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 16644186232) (lf 55528894341157) (lf 55528894341157)) (lf 106115557171361) (lf 423388948615217178)) (node (node (lf 1187977) (lf 3244301) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 15302393956) (lf 4094009381) (lf 4094009381)) (lf 127007083520195) (lf 123710025162959)) (node (node (lf 118209782210711) (lf 3342667) (lf 118209782210711) (lf 118209782210711)) (lf 103915996881045) (lf 14027432139) (lf 468429893160960036)) (node (node (lf 12684861595) (lf 17046741118) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 46734747664404) (lf 16980484325))) (node (node (node (lf 1368199) (lf 2089087) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 128653061865496) (lf 56628540137507) (lf 56628540137507)) (lf 6644342851) (lf 68725987057749)) (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 117661971955796) (lf 7449468971) (lf 7449468971)) (lf 44535120437257) (lf 53332690051105)) (node (node (lf 252215324504653832) (lf 3342701) (lf 252215324504653832) (lf 252215324504653832)) (lf 279253966913847318) (lf 7449731147) (lf 495453140528414758)) (node (node (lf 4228112407) (lf 13422878792) (lf 4228112407) (lf 4228112407)) (lf 103916399665309) (lf 51682885648454) (lf 13503516619794991923246))) (node (node (node (lf 1286289) (lf 141304358969569) (lf 1286289) (lf 1286289)) (node (lf 12416508069) (lf 138550545711156) (lf 12416508069) (lf 12416508069)) (lf 46734412161093) (lf 139103322218709)) (node (node (lf 117108257235091) (lf 3309863) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 139652339056726) (lf 12953460911) (lf 12953460911)) (lf 972891882211819656) (lf 141302345490593)) (node (node (lf 7969822190145161560200) (lf 1187973) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639157) (lf 53331750412361) (lf 1621353597059760200)) (node (node (lf 53328528777241) (lf 16644104312) (lf 53328528777241) (lf 53328528777241)) (lf 34638576148511) (lf 136904298930391) (lf 9372022478413690945710)))) (node (node (node (node (lf 548899) (lf 141303956054201) (lf 548899) (lf 548899)) (node (lf 6644080675) (lf 14362484822) (lf 6644080675) (lf 6644080675)) (lf 140200551833759) (lf 1794139)) (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 123157785346106) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 52232909938767)) (node (node (lf 84022336846697872777953286) (lf 3195205) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661834773) (lf 136354877866086) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173263995074) (lf 7181459491)) (node (node (lf 1946378261) (lf 15033475168) (lf 1946378261) (lf 1946378261)) (lf 34638710399003) (lf 5839151171) (lf 68726792478797))) (node (node (node (lf 565253) (lf 1144052859522465978) (lf 565253) (lf 565253)) (node (lf 11611185315) (lf 17046839422) (lf 11611185315) (lf 11611185315)) (lf 141300197728417) (lf 999920078253801626)) (node (node (lf 1204243) (lf 3162383) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 16913006716) (lf 12684992683) (lf 12684992683)) (lf 118211393151171) (lf 140202833862815)) (node (node (lf 7896026205551489900678) (lf 3342673) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103366241058964) (lf 14832771277) (lf 15839568068)) (node (node (lf 14832378013) (lf 1187975) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 119311307415701) (lf 16980484269))) (node (node (node (lf 9740205138888510980100) (lf 8523595838) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745419427) (lf 100067638165556) (lf 11745419427) (lf 11745419427)) (lf 6644392003) (lf 68725718556749)) (node (node (lf 29138736029715) (lf 3277083) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 126458065109076) (lf 11879702699) (lf 11879702699)) (lf 468418346611163144) (lf 53332622934048)) (node (node (lf 119307280507029) (lf 3309935) (lf 119307280507029) (lf 119307280507029)) (lf 104465954168982) (lf 14027448523) (lf 495452590436827174)) (node (node (lf 10805829783) (lf 14362402902) (lf 10805829783) (lf 10805829783)) (lf 139101174472885) (lf 423386199232135190) (lf 17114718443))) (node (node (node (lf 1417349) (lf 141304358772929) (lf 1417349) (lf 1417349)) (node (lf 12416589989) (lf 109963377180726) (lf 12416589989) (lf 12416589989)) (lf 97926090784102505085681668) (lf 139103053717709)) (node (node (lf 99516339658901) (lf 3260715) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450157) (lf 128657491050586) (lf 1450157) (lf 1450157)) (lf 58829979639883) (lf 123709890896033)) (node (node (lf 50031738707987) (lf 12080685108) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719513) (lf 114912858317001) (lf 61030211084331)) (node (node (lf 123705863954589) (lf 17046757502) (lf 123705863954589) (lf 123705863954589)) (lf 69823216672815) (lf 136903762043033) (lf 17248936145)))) (node (node (node (node (lf 1597573) (lf 16711876792) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 15033573472) (lf 6644129827) (lf 6644129827)) (lf 9371806279240076607646) (lf 51133398278219)) (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 136351925076026) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151028807) (lf 69825364451359)) (node (node (lf 100615582834835) (lf 3162439) (lf 100615582834835) (lf 100615582834835)) (node (lf 33538661720085) (lf 138554169589866) (lf 33538661720085) (lf 33538661720085)) (lf 6241755211) (lf 59930162520101)) (node (node (lf 4093911069) (lf 15436128358) (lf 4093911069) (lf 4093911069)) (lf 34638576115739) (lf 102157552558725185994768402) (lf 13429720636300764741676))) (node (node (node (lf 1613957) (lf 8389492796) (lf 1613957) (lf 1613957)) (node (lf 125906229436579) (lf 12886147096) (lf 125906229436579) (lf 125906229436579)) (lf 9445602264933595545760) (lf 68725987057755)) (node (node (lf 5570207763) (lf 3293455) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 119860189937736) (lf 15906250925) (lf 15906250925)) (lf 7896134315035445444742) (lf 140202699579599)) (node (node (lf 13745439023113) (lf 3342675) (lf 13745439023113) (lf 13745439023113)) (lf 34638441930775) (lf 15906611405) (lf 129757741613220)) (node (node (lf 8117414157133615939732) (lf 12080701492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810909) (lf 118761551593620) (lf 1957999))) (node (node (node (lf 368657) (lf 17114718431) (lf 368657) (lf 368657)) (node (lf 15503581351) (lf 116560312827956) (lf 15503581351) (lf 15503581351)) (lf 13624729795) (lf 123709890978005)) (node (node (lf 46731190542357) (lf 3293473) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 139652204838996) (lf 11745452199) (lf 11745452199)) (lf 119311039013063) (lf 123710025212121)) (node (node (lf 101715631349909) (lf 3219847) (lf 101715631349909) (lf 101715631349909)) (lf 1515577) (lf 13893198023) (lf 130857387475110)) (node (node (lf 12819095707) (lf 15033491552) (lf 12819095707) (lf 12819095707)) (lf 139100905971869) (lf 118761685827734) (lf 16040911055))) (node (node (node (lf 1679533) (lf 17249050817) (lf 1679533) (lf 1679533)) (node (lf 96768164659336) (lf 123157516910646) (lf 96768164659336) (lf 96768164659336)) (lf 117111478853827) (lf 9298154428528259072156)) (node (node (lf 6641530511650192507012) (lf 3211577) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 125359358771296) (lf 3959857203) (lf 3959857203)) (lf 12175328519692063703115) (lf 9445746397716005191840)) (node (node (lf 120407194837147) (lf 12483338298) (lf 120407194837147) (lf 120407194837147)) (lf 12953526453) (lf 14027448521) (lf 61030076801099)) (node (node (lf 106113677893785) (lf 12080783412) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405487) (lf 136903762026697) (lf 15906513073)))) (node (node (node (node (lf 1335443) (lf 2072795) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 15436226662) (lf 11476983971) (lf 11476983971)) (lf 141300197744829) (lf 52232909840411)) (node (node (lf 1187857) (lf 3211529) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 14228652116) (lf 1417261) (lf 1417261)) (lf 98530627489893313900199942) (lf 123710025195735)) (node (node (lf 118209782161559) (lf 3342663) (lf 118209782161559) (lf 118209782161559)) (node (lf 252230719546621972) (lf 139654889193596) (lf 252230719546621972) (lf 252230719546621972)) (lf 7315529805) (lf 57731139018789)) (node (node (lf 6241624093) (lf 16644087928) (lf 6241624093) (lf 6241624093)) (lf 279256166205571098) (lf 46734814781461) (lf 15906726093))) (node (node (node (lf 319495) (lf 16980484317) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 119856968712216) (lf 125906229502117) (lf 125906229502117)) (lf 1597507) (lf 51133398294557)) (node (node (lf 3422773267) (lf 3227925) (lf 3422773267) (lf 3422773267)) (node (lf 8707709976289488486564) (lf 128656283091016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120453701) (lf 9371954918370892693662)) (node (node (lf 31337759301641) (lf 3318163) (lf 31337759301641) (lf 31337759301641)) (lf 34638307581975) (lf 6376005711) (lf 61029808365639)) (node (node (lf 6375612447) (lf 12483354682) (lf 6375612447) (lf 6375612447)) (lf 106115557187757) (lf 52232641470535) (lf 69826438324303))) (node (node (node (lf 630789) (lf 1153061708313116862) (lf 630789) (lf 630789)) (node (lf 127005875298467) (lf 125356405981236) (lf 127005875298467) (lf 127005875298467)) (lf 55530236715075) (lf 121510733455565)) (node (node (lf 83418980732527781374738436) (lf 3309861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 126458199326806) (lf 16040583343) (lf 16040583343)) (lf 972891882211819716) (lf 123710025179345)) (node (node (lf 7969714099905612644488) (lf 1106053) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119897) (lf 16040714439) (lf 66527500755045)) (node (node (lf 14966841503) (lf 15436144742) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401632412) (lf 119311441764553) (lf 131407411994831))) (node (node (node (lf 647185) (lf 141303956119745) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (lf 117111747322053) (lf 53332690034767)) (node (node (lf 1237015) (lf 3178813) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 138553498501216) (lf 3691405347) (lf 3691405347)) (lf 129206375243971) (lf 6913040483)) (node (node (lf 102815008776339) (lf 13422862408) (lf 102815008776339) (lf 102815008776339)) (lf 16711622837) (lf 15101206733) (lf 495455339819909162)) (node (node (lf 7084274890716363292816) (lf 12483436602) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691372703) (lf 123709622395033) (lf 1153052362329948336))))) (node (node (node (node (node (lf 286727) (lf 679987) (lf 286727) (lf 286727)) (node (lf 2617548835) (lf 14227767313) (lf 2617548835) (lf 2617548835)) (lf 105015911309471) (lf 9150562459341049888920)) (node (node (lf 9961593105864873607174) (lf 3195139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 116560715481146) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412634141899923931268) (lf 53332690001951)) (node (node (lf 47832447000599) (lf 3309887) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638579237) (lf 138553766936676) (lf 31339638579237) (lf 31339638579237)) (lf 981897982156300482) (lf 6913024067)) (node (node (lf 981886983952629915) (lf 14630469637) (lf 981886983952629915) (lf 981886983952629915)) (lf 9150449853405433594008) (lf 5704933443) (lf 68726792478821))) (node (node (node (lf 73733) (lf 1925339) (lf 73733) (lf 73733)) (node (lf 10773132750418740527108) (lf 16912449553) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 141300197728441) (lf 414381199000682522)) (node (node (lf 1319057) (lf 3260685) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 15436611686) (lf 7315234853) (lf 7315234853)) (lf 118211393167559) (lf 140202833862871)) (node (node (lf 6715326495144419672198) (lf 3178833) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366442524836) (lf 13758980293) (lf 486444291670442020)) (node (node (lf 14832345243) (lf 139271) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 414377900465750036) (lf 15906676941))) (node (node (node (lf 1630343) (lf 69826438225983) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 136349643374616) (lf 56628540203047) (lf 56628540203047)) (lf 5033746499) (lf 53332555767837)) (node (node (lf 10403111059) (lf 3162395) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 119860995244116) (lf 4228243495) (lf 4228243495)) (lf 468418346611163204) (lf 53332689952801)) (node (node (lf 252219172996694024) (lf 3162479) (lf 252219172996694024) (lf 252219172996694024)) (lf 279253416822489110) (lf 6375989319) (lf 4058752127208773959718)) (node (node (lf 6375596055) (lf 14227767303) (lf 6375596055) (lf 6375596055)) (lf 139100906021045) (lf 51682885648406) (lf 13503584176538449985582))) (node (node (node (lf 1417361) (lf 141304358969537) (lf 1417361) (lf 1417361)) (node (lf 11208532105) (lf 139650057355316) (lf 11208532105) (lf 11208532105)) (lf 55530505183301) (lf 123709890928797)) (node (node (lf 99516339626131) (lf 3162411) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450159) (lf 123159932829786) (lf 1450159) (lf 1450159)) (lf 972891882211803272) (lf 123709890961617)) (node (node (lf 1269787) (lf 10200743941) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 53331750395977) (lf 1925227)) (node (node (lf 10625473221738958618640) (lf 16912449543) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 69823216705591) (lf 123709622509721) (lf 17248936173)))) (node (node (node (node (lf 9518817198302440767492) (lf 17181909208) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2886000675) (lf 14630469649) (lf 2886000675) (lf 2886000675)) (lf 7084410014100092207262) (lf 52233044189267)) (node (node (lf 1302663) (lf 3260675) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 125356808634426) (lf 102816082649251) (lf 102816082649251)) (lf 47833655337027) (lf 69825364451415)) (node (node (lf 84023517438318590189256710) (lf 3227973) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 138553901154406) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173398212802) (lf 1876069)) (node (node (lf 4093878299) (lf 15301640197) (lf 4093878299) (lf 4093878299)) (lf 33539064487963) (lf 5839151123) (lf 68726792478765))) (node (node (node (lf 1122437) (lf 2072701) (lf 1122437) (lf 1122437)) (node (lf 12148056227) (lf 98966247473176) (lf 12148056227) (lf 12148056227)) (lf 106115288670369) (lf 1810525)) (node (node (lf 1543675923) (lf 3211535) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 17047224446) (lf 15906218155) (lf 15906218155)) (lf 127007486173379) (lf 122610245099727)) (node (node (lf 7896026205551422750854) (lf 3162451) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846777897163456660) (lf 15906513101) (lf 15839568036)) (node (node (lf 12684861589) (lf 10200743943) (lf 12684861589) (lf 12684861589)) (lf 68723570860077) (lf 121510330671253) (lf 139104127590605))) (node (node (node (lf 13490135177) (lf 69826371108926) (lf 13490135177) (lf 13490135177)) (node (lf 12282290339) (lf 102266661453876) (lf 12282290339) (lf 12282290339)) (lf 3615931174303144902723) (lf 68725718556701)) (node (node (lf 46730922074131) (lf 3178785) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702695) (lf 128657088397396) (lf 11879702695) (lf 11879702695)) (lf 468418346611146760) (lf 436900847076114464)) (node (node (lf 119307817394327) (lf 3342703) (lf 119307817394327) (lf 119307817394327)) (lf 101167352037526) (lf 14027448519) (lf 131407143297191)) (node (node (lf 12819112095) (lf 14630469639) (lf 12819112095) (lf 12819112095)) (lf 139101174472877) (lf 122609976533143) (lf 16040943823))) (node (node (node (lf 1679493) (lf 17249050873) (lf 1679493) (lf 1679493)) (node (lf 12416491657) (lf 116560447045686) (lf 12416491657) (lf 12416491657)) (lf 97926681079912863791333380) (lf 139103053717661)) (node (node (lf 117108525703317) (lf 3309867) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460909) (lf 136354072559706) (lf 12953460909) (lf 12953460909)) (lf 58829979607107) (lf 123709622460577)) (node (node (lf 10404224882845128286226) (lf 12214255621) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184567) (lf 123709085573325) (lf 59930565173323)) (node (node (lf 106113677910169) (lf 10200743953) (lf 106113677910169) (lf 106113677910169)) (lf 69823216672799) (lf 123709622493385) (lf 16040730801)))) (node (node (node (node (lf 1204359) (lf 140754200232120) (lf 1204359) (lf 1204359)) (node (lf 3615787041520735256611) (lf 15301640209) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115691421881) (lf 51133398278171)) (node (node (lf 1695903) (lf 3326211) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 138550948364346) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687899719) (lf 69825364418639)) (node (node (lf 118207768879251) (lf 3211591) (lf 118207768879251) (lf 118207768879251)) (node (lf 2213861519564692815892) (lf 139653681234026) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 7315497035) (lf 55531981545509)) (node (node (lf 6241394717) (lf 15704342533) (lf 6241394717) (lf 6241394717)) (lf 34638576050203) (lf 1744981) (lf 13429788191944845393964))) (node (node (node (lf 1105927) (lf 8389361724) (lf 1105927) (lf 1105927)) (node (lf 12148121765) (lf 109961363914776) (lf 12148121765) (lf 12148121765)) (lf 9445602264933595480224) (lf 53332555816989)) (node (node (lf 1812127763) (lf 3326223) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 123158724870216) (lf 12684992677) (lf 12684992677)) (lf 8486430125394151096454) (lf 140202699579551)) (node (node (lf 31337759301653) (lf 3277149) (lf 31337759301653) (lf 31337759301653)) (lf 34638307680295) (lf 8707854109071898132676) (lf 1892455)) (node (node (lf 1302559) (lf 12214255623) (lf 1302559) (lf 1302559)) (lf 11658617006051033448476) (lf 120960574849172) (lf 69826438324327))) (node (node (node (lf 630801) (lf 17114718399) (lf 630801) (lf 630801)) (node (lf 15503646887) (lf 117659824472116) (lf 15503646887) (lf 15503646887)) (lf 111063963566275) (lf 123709890977997)) (node (node (lf 46732801155093) (lf 3178789) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 119861129461846) (lf 16040452267) (lf 16040452267)) (lf 114912455614601) (lf 123710025212113)) (node (node (lf 119307817394325) (lf 57349) (lf 119307817394325) (lf 119307817394325)) (lf 31339772813337) (lf 14966972619) (lf 15503769766)) (node (node (lf 14966579355) (lf 15301640199) (lf 14966579355) (lf 14966579355)) (lf 7084401006900703232156) (lf 999917878962077846) (lf 16040911023))) (node (node (node (lf 918828892453732484) (lf 141304224555201) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101166211170440) (lf 125356540198966) (lf 101166211170440) (lf 101166211170440)) (lf 125907571876035) (lf 9298167940976408625308)) (node (node (lf 7822122132367603810436) (lf 3227961) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187619) (lf 126458870415456) (lf 3557187619) (lf 3557187619)) (lf 113813212455107) (lf 9445746397716005126304)) (node (node (lf 102814874558611) (lf 1572869) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703129) (lf 15101206735) (lf 61030076801067)) (node (node (lf 123705863938201) (lf 12214255633) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405471) (lf 119311307448473) (lf 140753462198480)))) (node (node (node (node (lf 1597587) (lf 2072763) (lf 1597587) (lf 1597587)) (node (lf 93469629776035) (lf 15704342545) (lf 93469629776035) (lf 93469629776035)) (lf 106115691389089) (lf 50033349713947)) (node (node (lf 139273) (lf 3227913) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 14362869846) (lf 3020251173) (lf 3020251173)) (lf 98531217785703672605851654) (lf 123710025195727)) (node (node (lf 100615985488019) (lf 3162443) (lf 100615985488019) (lf 100615985488019)) (lf 270245118056103956) (lf 6241755205) (lf 59930162274341)) (node (node (lf 3394471143134332141588) (lf 16912449541) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 270248416591036442) (lf 51132995510293) (lf 15906726061))) (node (node (node (lf 581639) (lf 16980353213) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 123155503644696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4765294659) (lf 68725718605901)) (node (node (lf 5570256915) (lf 3277077) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 40136939708425) (lf 9371950412022486253726)) (node (node (lf 18143619751945) (lf 3342687) (lf 18143619751945) (lf 18143619751945)) (lf 279253966913945638) (lf 7449747535) (lf 61029808365607)) (node (node (lf 2080595991) (lf 1572871) (lf 2080595991) (lf 2080595991)) (lf 106115557187741) (lf 52232641470487) (lf 69826438324271))) (node (node (node (lf 630813) (lf 17249067261) (lf 630813) (lf 630813)) (node (lf 127005875364007) (lf 126455917625396) (lf 127005875364007) (lf 127005875364007)) (lf 46734412128323) (lf 139103053766869)) (node (node (lf 83418980840616371454885892) (lf 3162407) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8781505959783715651750) (lf 128657222615126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7969930299079227113608) (lf 141302345490649)) (node (node (lf 7969822190145161576596) (lf 139269) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1405154423445291032) (lf 16040845519) (lf 57731273498697)) (node (node (lf 8191210140627843104918) (lf 15704342535) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298010295745849426076) (lf 136903762043093) (lf 131407411994799))) (node (node (node (lf 253959) (lf 17248821441) (lf 253959) (lf 253959)) (node (lf 58827831877675) (lf 138550679928886) (lf 58827831877675) (lf 58827831877675)) (lf 125907840344261) (lf 69825498701915)) (node (node (lf 30238247673875) (lf 3277117) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405331) (lf 139653010145376) (lf 3691405331) (lf 3691405331)) (lf 129207314784459) (lf 7181475939)) (node (node (lf 120407194820755) (lf 14227767301) (lf 120407194820755) (lf 120407194820755)) (lf 12953526425) (lf 15101206729) (lf 486447590205374506)) (node (node (lf 8264866511433774596240) (lf 1572881) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117047) (lf 136904298930329) (lf 140753461969072))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c612c7c31095308e264897a983f0f8460f8c2186aa0d3260fc003180930764b58bd112ed306e255875091231d744484889933601640df800112ae301c19881111182222446481711306000c0168029180a0d5447688130bca177c4c5897f0c6216a260cc2d90135305e34987bd109d301e4b78c0712ed305634486d1182714fc4244c1192fe2e044c38c0f8d3a174a606c5e9101d301e6038003180a0d541ad88111335302e1c08812980f000c6034c0986b60522603cc0506b621ec4cd4c058052009c0a44c0390fe262a600c4510b612ffe3db874c97fb11f42d848c792a6231a5fdc84d0a96212a5f9c81d130d240e0438171115e04ee4aa88c8800706fc07e813b0006041c4bb896f03c22fcc4c5890307c20ffc5fc89a286df0dbc5c54bf98d0a21325fbc4f708ad240e4b7897713162fdc02c800117f225cc0b788c91112240c41289a30d0a213442482cb07e12fe64cf802b16e22f444b54bf790ea2fbc4b58b9905ea207c4b94bf392ee25bc02c895f00021b040f488cf110a231c0b88bf307fe268c34783ff13462fd61f0884c97e72f6c4b74bf18b8a15244244bdb97b625da5f7c3cd06c610d25f6c02d00522f9a5f5c25713252fa6241807697cf160c2d24be588f216c23d8c7b100ed2f8e32285a897c3219c5dfc38110210e3610d82968007000c1f08983027606fc07e8059005600a4000895712ee0e344b7811117a223044b58889119205bc1ca831c871b06fc07e8339005600a41c68bbe97bf0bc421b4bdb86d60d321c6c97707c207841ba8bdb071a268c1f3897307762f761788430871b0f84411898710c20e34412897290c30dd40f08861175f0bc421c486190c22eba5edc97707c207840b3896112b201644af800112ae262c0f488cf110a22b4463816f07ce0f8c4d180870d4e21b429c81df08720b9404d400380062ed25ecc5df10292f5e12b834e970300b40148b80979b1aa42e94bcb8bbe203a476c87b12ed000e4c18003027606fc07e80590002255c476896f022223044618889111a2324458816f17962f344c94bd58cfe21325e9c6790ba52f461b1834c979b095c5db896b05ea2f325e7c5db0d4e174a5e6c02b0052095c5db8bbe979707844bb836b1712268c1ff82f110d610e25c4c95f12ae2134425854b171123b60168029067e201440382f305f625ac4b98bc9132625dc1ba83bb11da16944bf48ed92b200941938329047608bc075898f004623b4258876316fe25ea5e4c97706ea0eec448875d11d92f1e178843a978b25844ac8bc50d6a1adc04d4bc592c225642ec84b30e9e026c201885c97731ed43a9400381fa000c083896f04820d3c1b5897697131f0c0434003848204ec0df80fd00b200044ab8bb90006260c09d833b17122ed25e0c38117512e261208bc3132625dc5e0898f0ec62e225e0c02b00522f025e1c241005600a43ae898f12ee2f06178805b177f0c744b54bbd9032267a5ddc3cf00ed000e120813b037e03f402c800112ae000c5dcc96f0222230444488c902de2edc5cd896a976f0d941a74003827606fc07e833b067a000a5dac99b12ee2ece1c08b8a97630df440a4bab8bca2dda001c1310005016e1ba823b04e5000e4bb8983048200ac014800312e6016c4c98391131e0c744b58ba586ea2e0e1dd8316800725dc4c18241005600a4001805b13260e6418e83a712d60dd4471c39111230c5c4c743918dfa23b218bc23b064d016e016802716e625ec5c184ca800725dc4c1824100b6257c001895705820e4418b896b06ea224404388af1162222444688e911c60a1c125870511da263c11d8ba385e209ca476c02d00561c92448c977062e25ac1ba82c100b601644af800300022eac5d28885119e07a45d1898702e2233444888ed050e1c143dc8743091a151c2ec884f0d62268a5d1cba3132e206c5d7c99f175b18d441b4bab92ee09044b08959004a264c5b9805117530bc413c4ba7892a1d0a5d2c05b00b2000c00088c711ce05c41438ba38f721c143a1848d092a25ec5bf8b6712fd2e862bb86f6973f25444714b9d86de20425cdc2f5173300ac014831c972f0dbc4094b9589562dfa5c9c48109cd2e461ff89a2971f126c2e2854b0e852e361bc8b8b90f620425c4cb7312f524664a88918970f1c144044b8586c62de25c1c48d0ead2dd65ba897a970316142d24b7f8bba17525bec7d30ffd2dee43685e30d4e1be218bc02b00520c5a5bac02d004e2dd25bcc3cd08752dde43c880e96eb132c29d84ce96e712ac3ab4b7185ea0eb418c4b6f88d21c925b6c6fd0e452dae43285ff10252da61e4807696cf16144044b658bbe174a5b1c7310e5e14cc3d4807696c31cc4397853309092d662ae8b5896bf1f8c2ae809a96bb1f5404d4b5b8dfe1e1c3bc4b5985ba026a5abc6ff0f012d56085810916a12d4e51f80d714b52d461228247165f2cbc0074b4f88c61c825a6c10706812d2e23485a0967f003c1128b3e969317ac2ea4b47915e2d16031888911452d0e12a82de9107220c0074b41801e2cfe031888312a6228259dcb3b11592cf63d680769677254c4934b398e922bda59bc89912592cd61f3884a966712ac2e84b3188d22ada597c087110e25544574b2d915e021a595c37102c52ca608e85d4964f12ac592c2570ead2c8e11d873096432c7c11d8355064e2c7e535835914a1) (q (ReplayFast.packedGroup 6 0x1c7c37f80ab0152225444c87b50ffe23c643a8a0091331dec3bc884910962cd414f820905860a1422085130d1219fc47884f11132249244aca210e3e1bfc3878961015602a404e806900ce28a43d98833106a192c3fd851f054a1ed4031877b10962cd4454820905860a1444a88ee90bf02ac054806900ce1f4c42f87b30ff5328e50483550be6176c4f88a0d020e32661a182f319311c761798340897f088451086ff0e3a12fc5f38a2d0f6e02a40528ca18e8a090413a4c9f8f021dec28b84f0993b02a4052827a993728b45f3c86b140112fe39b8a21015602a4046808b0e3a12fc3c287870ffa28a440c87e496fb034c18d471d844202a4052875d0ebe1c7413d8a25140a0df42fa85e90c0227d45048a0d13e21d1e06b8be6897f088451086ff0e1e02a40528721097e0d5413882410e8a288405580a900d2019c5be44bf94421bfc110870f015602a4052806900ce12fc138824116fa1d1225fca210dfe088422c8747140a11a4504845d0e1e02ac054806900ce12fc5bec7b50f6e1ff451688190f6512fe3a18745092e12fc24a8a0d0bc227c45be89f906d628025becc9716fa32664fa83751401325e4d48961013a03fc0818b5096fb0bcc4d48961013a0d040a38145037603345a84747815602a405287ff04ea13843da8241091a1d1a42fc0ab0152217c5be4c959142018a649c71d0b49324613c825713f1323e2c18c8d81ae168a645c76318f1322643f8a00910b1d845be8a1c910722144414c8787c232161d384369907125c2e24c8198fa27e263fc7851001317e0548c5e98fb0ffc21c4c7b81ae0c6a63cc4690e4131de04387c5116a24f44a64c7584fe0a0c311862102d205b427784e916812d2608e8b48923f31143a843db92a6247a1ecc3db00e20f62639c31d063e0d541d3843a986315f46184c7186d631be12b827897770f445dd4c6d8a5e14ac3964c6b8fae096c3a94c6986d60d2a633c1f90cd61bd25eec4b317b9319629a80770cd61eca631c531091131863eb87fe98bf019c03480ab0f66200262ec2f305ea29a44128a8098b7206440e8b1b0cfe2bba62cc5d309aa176262bc1cd03b210da62ac5590a9a1ffa629c7d90aea1ffa628c37f03f6058a627c5fd0df131361e68328989712a43a84c498bc21752623c6a50de131163eb8b5c988712ac2ea4c418cc616c2619c23b065530b65c0897e98570bc42194c2384aa09e41698752982708bc608c24d04ed2fb6127834e97d71a9425385d697bb1f543a84bdb8f0a1cb25e4c2410eb52f1e3e98752978b0f9c5fc4b91932e1e1c4c74b7b84821d4a476cbed130501665e28992800303f4476899b0002041c4b7805906ba25ac4bb835517a22dec5c84bc58722263a5bdc96112b22edc5e8825304ae0f841fe809b132630b45bd4905810e0fc4459894b12091b1611d872e80b30004083896f020a03f402c896f12ee268c1ff8bda80b325dc0148027029201645e2896a80b325dc02c895f17a20d8c1f0834f17f207a44678885115a1b145f54b89892e1d0a000c0fd11da266c0008b8912de25dc1ae8bc5973625cc5dec36b11192e26476899b06ba2246015802918750006476899b000225bc4bb80fd12d62f441ff89a312c225641fe83fb01360d8c1a783e104ae264c4488b7b9866212c1c887b7131e265c4abc23b11c71e643974891883a224447148618a7a304a362cb8907c20d941a6400181fa23b44cd896b02062f7400086c513462ef44bb835b130601644af8029004e05240f08861131607a435388cf110a22b45bd899312ae0f845e1c375175d2dee3e9885d08022f143a949579792255a5bac57f16f5255e1ad895f12ae0cfc6088bc3048e178c5ba808690c3009c014835b12ee05240f0813117c625fc6118bc707c20dd421a83a710c2208c4c34c23930607844b08959004a264c5ca805106ea0bc421c827908022f125e3c1e1179224ec1d383bb073625ca362c96b17ba1b1249dc375178d1b16013802911da266c1ad898301fa040c4bb814903c201644af8c23109621342a586c5131607a4467888512761a6c5c0897f0bb630aa611c3e107ce25cc1dd837508692f764c1897717ba21ac4d14be3805a00a45f14c0387760c9a5e4c80505f62f244b94bdd92d625dc6018027005223b44cd835b0292078407e86c5109a0f841f3897307761b1e1ba8bdc8d8b00b401480270cf21b1c36285a912fe174c2ec85dd091a308a49fc93f1853021c44c88b698232f3c6084bf3875a0e6a476cc29130623b42f2898b0bbe25fc01680290b5219143188bf3133d23b64768c0b12ed30fe22884b6987b1f044244c3b85e60c7261ac7a700ed30ae2e98c1d8cf22132602c7990ff5000e1b988148003000c07e8001020e25bc615899b186a0f84602835d183930e6240872c986b25dc602835d12d62f445db83ff04ae268c61a8992986f1eac4004c35909621343db868f132e209c4c34c3392c200943b0875d112225ec4c783c9079610642ba807718631e9c4004b3d8f562cf2616cc2d134630be1ff8bd0985b21343428c0298570004614c10712de0dbc4bb4c278dfa1d0a60fc497180f1bf43a4488d87e60d32444c2570ea5000600181bf01fa00044ab8c0706620444461888d1162222460f896112b2257c4ab8c0506ba25ac4bb8bb704ae094c5e8899307fe0ff44d1809b0a72) (ReplayFast.packedGroup 6 0xc401a85b49acb16145a54d6385660f5a6b0c9c10135357e17a82f314d135760ec85d89ab71bf437f8b0a9ab3254c4564d5788a614226aac031006a16da6a9ca1d1a7a28a450c862f1aa5251e4a989469aa734cc4194d51810e0434459894b1189353e17a83189a9b218c4074d4b8f0e20ca6a4c2410e91137e05580a5091a125c26f480b8f961d42034c18d103a35244058a25141a019403485df0bca19da6a4c80b144a28046a3c87b101d202e69e880a9a8b1774599480b945234ec6938d4510163224440862f1a7628b441b83a710661e1405580a9014e351c4fe86b913ea0d8c21883e119e6212a6a3c82b031935164fc8a291a7628b40c6862f106635043c280ab0152350e6798b349a5b0f846964d41905627f269fc1950d9934f640e818c9a77208c0c64d3981fa176267dc0d70b512de61208c6891e30dfc218418d8c5602ac053806500d20634478867116f219d2478ccfb0cca28544788a10935b02ac05289ad011a13942738475097134de05580a90f6a1edc3fe879b144134d60ae89f09a6702ac05487850f0e1fec3e58a209a4309443a94cfb8c560634032806919f5341e6908d0713f1347e3da884a99f702ac053867319121be266cc58b19052e4e05580a517252de643986f886f312342e8418d80ca01a467d86e9031a28342ed83790ce9221622c85a086f302ac0548d32831b0634512806900ca33ec2f886750bfe27c450486e90c5e323c4fa8a010152029c1bc8b78831b28440328069031a1a3c5168885103219d2640c6ff0e4522c64588086910b28440c6868f145a33ec374862b015602a42f785f30cca28144f88c811402221468f885d0f6a1f4c35e8cd89a3f0f841ff83f913f2332c4fe48c9892e17220c6ccfb1422162c37489a9013a18bc69a8a2d0c42188c424884d0b8a171c1658549038a111c05b8087115e25544648921031a28243328d1f1451063666e85a1031a144c0b784f3072a1dd44044c8199f61ba403280690cea17cc5008c8113e134d667d8a110b161ba4315806500d2171440c86750bde17cc5008a0513e2125c67a8a1d13f21f4c1ff885c99f72844032806919f619ca699c83d100134c62c5867b19e933ee6578a150cfe02ac05480a7109221343da83e1140221d467d4d2f810e22cc4a588d303cd23c640c8a2d0cfe23c2688c7b50ff923c64788a2d015602a40538d11140133ee67d87fc89bf137c5024d2d81fa0d02694c47b0e59332607e85ca97cf162c67a4841874e20da35cc3ad106d1ac66388a1c8c571ac45f386b90d6218ac506862f140228a405580a9014e21044fc8d29199210e442d87fe999302a4053835506ee27c40838837074e10dc1f083f9199227f2694ca29015602a44fa8d2910b60fe43fe89fd0f0a34ae1d688389a5302a4053806700ca346668c8436908302a4053806700ca0ffc42084389a3320941ef4841886e20941b183de8d7b1f4c3e68a1d0e0a288235cc62b10820234044865f0cca1ae2358c62b1082023404486bd0caa1afa315c62b0d623464693ca290c5e347a692c8330f6a1e143fe4d1f815602a468f462b8d620234044862a9a470f841d384309a43029c052835506b20d6c4fa89f10bc203c40b24d1f900234763c288328c571b6431586ba9a370fcc4fe4d1990820234044865f0cca1aea68bc7050e8533b62468cec99fb032c67e4d15823a312267ec4590b691ac603486b100ca1a9c40c8672908301a40328cfd10821a9c3588670908301a403288410c5619c2689c23b04f534262f488149a07035c18e48418c5e282468186d919fa1a7450885851a1227d45008c8d13e202ac05480a7100221041bf843a9a2320043ff88410f6a10dc687c3e1109d343605380a51a1704741b681629a0f029c052835506ba341a684c6d91a0620fc40f8a01170b02a4053808b01122e1420a84369a0f27c4682c11d02c52e1605480a71709340e67e806900ca19dc34e86749a031e943974cff8b06320a67ec08d011201a4032862b0cea206435f4c818152029c1aa835b190133ee420843699f31ae441186bc99ef0dfc5004cf5820e171a679c7b50ff533c61d3831899df160c2d04ced8f6a1d0a66fc8631021217e42f8cdf102133ae23485a499d31d8c5b74ce788b21692672c6451065338e3228cdc99c30df44084cdf90f6280266ec5830b45336e0f186d099b32e2450e4c91815202941aa835b1921335e12e875699ab1614669c6310b4533463da87fe999f1edc3a14ccd8d0a2122665c10719930bec1a04cc7892e1d22662c0a9014a095c1384cc3878227f2660c7b70e8932fe1b1843a997b119c3904cbb8b1a220a65cc81d0d7d32de4398842996b21d44214cb388b216da658c787106932be40c8a2c995b161c2c48b4099571bfc3c4846b0e4132a64378810994f032c1954ca3815602a463f489585f6202225fc2210152029425f8a2504f6217e1c08a00897f12fc50e82210152029444a82750482095c13d8a210e1e217c51689f91932280407e86ff06fe27c40838a0d19461c843b18a050956176433c8ca590921ed43a84ca3815602a43c28787100221d45144c9986aa3262443c955110d2d1e5a38086912b088425f8a1d08b202ac05480a504ea09ec120825713f2225450a8ca308d228142fe85e309c227c4506848d0b06226608385c8912b2884387885f145a))) (q (q (ReplayFast.packedGroup 6 0x37f436480870f82152456684cd027237543a9447190d62b5443f8ac908e23792486c6491062018c153831888e32e2c5378bb315a221ac56a887f159221d456988b7156237ec1788a0712fe271c6cc8a5505e60d646fe8e03026a078421883a7106a20dc18d83190c921b2415380631142229c4a9894b115a234c04381e70a9204fc26641359c060bcc1ac8dfd0f6a37ec503897f138e305404388af115a25544a988a3121a226c6ff87851c0a1fec2b186d10da6211c324883108e20d0418d8135009511c626684cf087e11c2702c7910f26018a701c64b1c030ed441b4dff906a20cc1da83b30c92018a6fec2cb05920cfa6fdc3ef1bf31a2c4264d9997062b2c6cc87871b49366656488330c6a36626fbc0d3076a0c6a6fac3ed168d36f66de87349be7066c18d4df1900e0d0a454c063127a22a26f7c68f0b1617126f6c8030e4137ae31a8ac69bd31bbc4004de78ff214bc3ff4dd7970629525aec2f3020e0d5c1a148b7971629bc503897f138e12ec45b835506fe0dd451c8a5505e6209456a8b5d020e0d041f683ef1b6e33d42c58d989b6f1a1434b8087116622b44a5895311a6226c0268145028e034c0f44b5d9a12209456a8ac51bae36dc56682f1139228246e7843716ba378e6f28ac896bb15fc6d181f318c22d726e9cd39068536de5628dd7171629bc45b835506fe0dd452a8d0905e228e417984bb104a2b546e88a0712fe271c6e7843703c220a44258db7159e0cf43828b871ba611243a14dcf941226046e74de183f210da6ebcb8b14de22dc1ba8a551a12209456a82f30f6a37843da84bb140e25fc3db8acf05e2368c3fc8ac90f0a1e643cd8acb15a61bf46eb88089ba7051c0a1804d019a2274443c887001d36de1a1874b01fa12346e94d09916e0d545c58a6f06ea2954179837f1472378c0838343068236dc4358ad510fe34226dbc241020e1ed44358ad5108e172c24687411b6d378e562886b10fe2b545648de31bcb370c6cc4de38f6a37246f0cc1b1599375e41a88330e420ed41d986490886018c23688a5121f25444874dbf874e36ce065831a923f10cc6df827a916f0bc45c58a6f123e378451c8107116e10cc21c83a70776078452a82f306ae204456883190686375c1108db29bc30bc402788b7171629bc21983a7077629541798dcd15a20d6418c822104f5377e3da88470b9612343aa4ddd843608fa6edc04f02b522de17888b69bb312343a84db78eb22b3245bcb8b14de247c45b83a7077610b452a82f310f62b446ca83191b6e0884120827b0686013c0838a38966f08841208272916f2e2c537891f0976281c4e3843103c221ac56a887510fe2b4c5648ccd0d0a30546c48bf905961b4436680870c9222dc59b85689baf01240278a39020e0d6c0a34dcd8c022052684cccd1591247e5c58a6f158a373456684ab123e2e0c68487570ea2295456882410f6a0bcc1ac882515aa0d0c07e8dd39b82176248fcac51b9a2b342558a09123e374c2ea85d90bd6178c178843308720efc0e881fe9ba72b1448f8a09139237345668b8b13020bc425584330872374c1dd83bf077a073409381ff003a178c11f85d104e61a9412a809a923f0bc448f4dd584820d0a48fcacb158a373456689c91412375440f8ad3123e0e9c2168cb11b421f2c567491f895610c448f81d10bb1375650489c9158a373456684ab103e2b4c6ea8da108621f2c1d38cb1159d37560e6891e9ba712ac2f5804f04f2139412a85d50ba2046c2a8809a9ba3091438487449b9b28244c08dcd05e210cc6e7c3a707820efc1de8ad300ee15ec63f88349b9b21ac56a887f1b972b246e4c82b10522b1c5678dc78cfe37163db8848967715a459d80869b8719fc4244dc18cf221226dfc3a71b7b088418c4dbb83c2051a6dbc3a7085636da6dcc57f100136de18c822104e536ce12082709b5b15fc0fc8d9c8343072c0d081fe9b5707843684c559b5a1d0a5c5c36b18aa2e2c5684d9b874e20d262ac36b0696095c5668c5515621d841b5834b0482095c566882515aa36ac3a287051b4931566cd8ac5139228241b5834b04a62234092809b1302093c0918023095a095c5668db30eba0bc42ba8acb08ee115c26e855918aa14042f187fb10ea2b1c564878515a636d631a88329b670dac1a58257159a26044e4824f1b362b145048253111a049404d8123004612b46d98241104a2b546d587449b671bf43828acb159e11dc281c50308ad36ae1b58dab0695366e6cd8db1904a2b526d7c58b158d36b640185c89b370dac1a58d9b1b57095c6d4cacd1b4f1edc6d2c829159d368e43f857f0ffd36865048981087210c443a83a7077e0ef4569883500ee1e142bd87fa9b3f15d42704d9d986a20026cdc8490d1e36664158ac69b2f11fc3964d9586aa0d6452a83bb086130d63d48c34922b254c48a4d9384ae0d2a6c8c2fb07ce0e6a6c7cb3514d5363612e8352882712a43ab4411882602542084d8b892e172a69fc64b1a7e20da6c4c3ef0d3221326c3c55d0ff536162038b589b070e9441482d7052d3606337866d00ed35fe334866b00ed35f6039807507ad35ee3ae87489af30cac19381af01ed35de1fe8119069935d6411882b153135ce579882515152d865b080350e6135c629785809adf1bf463c4d6d84621cba60cc045183135ae2348a9a9ad30b9c3ed87fe9acf) (ReplayFast.packedGroup 6 0x29c1004261808a0982244c0350911121e01a8486891700d4245423f806608fa0d0c0a7034131162938d56971735d46b948a3809e058a09ac135139228241fa83f70136228c5c582f1188a22bc3ff4da78dee1bc40fd86069b2b07e421d4b8b826a0fe456a83e11716212a684c1f508752e2e566813507f2369c56a4b5d8abe15443ff49418ff2154c40048a3826a0fe456a887f1592228c50489c907ee0fd404d83e117ba2fe456248b7809e1392456c357169904d617881348e8311443ab41359a122ac46ca8acd115a04d45c58a6f139228244c088b71b522b443b18acb0faa31144a0874106ea29541798b5d074e0efc1de8319186a01dc11088010a561cd25aeca09130210dc0f581f3186a200463685808e8322b46848ab11b2a2b346d487d315aa28244e48c45116e1d0421c81f303a207340f78b5d0c16174a6d4c8b7177d365609a876117662b42684c2f11b2a34246e74da18956178c26e4d9585e236546848da906ea29541bf8a3906aa22b43a08b8b14de10dc4e48a090fa6311456a8c5703a2368425585d89b5334246154da584ce13826d0c4bb140e25fc4e38ac5020e212434c8db71b3b0fb44254d99809e05926cac135141226045668d951b320efc1de8077177e2b443ae82f10af636745654d999b2a2b3409a8a0913023664568875d05e22b2c21b8dad159220946e48ad49b330e046154d95971629bc56688ad026a28244c0887b15a21d743f38acb128236541d383bb077e0ef452a807705e611fc6de4d95959a04d443d8ad10eba2b2c45687e7139228244c0872d0e5e11dc23f82390462008c03b81771b05247e11c827a915b1d0409a8a09130222dc4568ab1123e2b344128ad5177e2b443b18acb05e21fe43ff8c35077e10dc0fc8b5d17ba35c248fc135141226043b0875f15a22b2c17887f9070230d41df8432915b22dc3a08135141226044158825158e2b545df8ad1115a0efc1de8077123e306c5628b838d1e212248fc2f1123d22b61788b8b14de22dc219837f06ea28e452a88ad104a2b545668da31b952d765648ccd158925061aa83591bad247e5048981159a1d742bd8acb186a1fea45bc86b15aa1d0443f8de2914721ac56a887f15923724566474185e21d043da8a091302228c1df83bd1bce01da451c7410f6a04d45048981086610dc1c08ad111462ac43b08763159a2b2c6f387f90ffe30d40fc8581115f153c3a848a38e8210cc1ba8a5506fe28e41c08ad10f6a04d45c58a6f104a2b5445188ad8ea61d4412084ab16ba2b12451c7b5159a1edc3ae87f9159e1e6456547418f6a04d45c58a6f14122604178887b15a21d041d383bb077e109c21683bd14aa365403b82f311462ac43b18acb186a1fec2958dbc91471ed46d0474190d62b5443a8ad3171629bc43f8ac9140e25fc4e3874106aa0dd452a82f31bf637f46d287659c061ef404388af12aa228c3b28dfe8e8304d443d8ad10e821d8c565887f15921d844358ad510ea2b4c5c58a6f05e2281c4bf89c708622e0c0f08a5505e60d647018dfb182a37f404388af116a255449e88a3129a37fc3e287658f1e1e340314741971629bc4358ad510fe2b2443a8ad305e204d44158829158e2b3c33f86350f6e1efc3de8741086207843664741940e25fc4e3837514aa37ec04388af115a25544a988a3128237fc3c387648d9311dc22b461988fe1cd2238c58b158904d63a0813505e22ecc56888b71562247c1bf8a3906ea29545c58a6f06aa36c42388a091302212433c86c9159218641d383bf084a0ef441b80770c5e2d0e2be86f68c332e2c53788b715622ecc5688db1123e0d541bf8a3906ea295417881350d922b2442583ef10920bcc23889c91412260421b81e103f207cc6cc8b430ff22b3461a8d59159620ac5678b5b158e18645c34d9985e62724503897f138e28246cc8acf188a2b343828b870e8a1d0c224833d092a2d4406681429b331f443e7809a826b04d43a0c81f15a504d63da82f117662b4445b8ab1123e0dfc51c837514aa2e2c53783551b6211c45048981026a0e9c1df83bd106a01dc3c287410ffa15f456441358f6a0bc448f837514aa36c42388bb315a222dc5588b8b14de27245048981086e078409a8ac903f207cc6d48b438ffe379c3fc857700ee026c1578b429ab31e743cf8076923f11c45c58a6f17662b4445b89c9141226046ac8ac905e210cc21c83bb03f6295402882f306b2247a6accbb315a236c42388b8b14de22dc5588a0712fe271c504898105e210cc21c83a707760f041df83bd03c22954569807705e60d6409a8319106a14441538dfb1c06212c60a8df49a2f35640434c55855e0a5a486c49718a9228624b8d1688e32e2c5378bb315a222dc55882f110d621d443f8ad515a62b24238835506fe0dd451c8a550d931b243a0ce0305e637ec503897f138e1d04425884907da1a2404388af12aa228c46c8e05121a20dc1d980630a3a148436984cf027204fc1a1831d040e08a23a0c2f31bf604d43a086890a7e152436584cd106204fc18d474185e637f43da87851c06281c4bf89c7010e22bc45a8955127a228c4a6890d106e0ecc3fd80630ac614843c686cb098e1f144238741067d1b266fd8a0712fe271c6ff88a112a622b4364884b10920fb434480868d9325fc5038dff1142254c456883305e637ec4e387b5026a)) (q (ReplayFast.packedGroup 6 0x3aee0e281bb028d3ae60e48683165924de3288897126d3ade00c8964912322444b745678c92159a75ac5cb0b8a02ec0864eb3815e163c2e34ead968a3ab45964eb185de2002757c7b716193ab63448e7f10c219242a086d09d571dc41434ea98052009c00081449d4f120439a4ea5890216c2751c58f016e171a750c47b0b613a7e004800d0b293a760dd86cc9d371ddc1434bf18d2e2fc274cc5490b893a5e34b8c3c9cff1a2473f445f9a2e117c5964e958dfe2982749c4690995117e64a845f110d3a463818701110d3a3e3428e789d1b1edc57c4e8b8b0e16244434e89843a0a525e9c0fd17a53a1e2c18ae4988717ac6214e8584ba12cc7394445888a2022733cd17165a3254733846b0b513a0e68b88b1165a3254733845f11163a062c480d10b45117e2c3845f0b4138561a08dfd1c2a043a73fc8610d9512f625e86d09cfb1bfc56f4e7b88d216a273cc5830b8d39de17a83ab01b20c6a73ac1d1086d39ce00d8017008939c63bd85170f0138be37f87bf1c5d240e1628902969312ac5a44e6f88d2294a736c9270ad137063da8dc09cd71c1c3848b2e9cd318e47084e678c8e190c5a24e65863a1676401859d0e49398e2c38589110539862c28e5f8c622d2a72ec11d02bd396e2c9888a9cb31e5c03189449caf0fac4264e559436276c5a34cfd8e4a33f418e4e538bc2394608e85d29c9f1c2c726c5911011392e2b187fc9c9317842d84e478c66159e2b386ca9c8b35145ca8c1b0abe076c35d4e438f4a1fda720cc6d0b0138fe1b68e3d823a0d3271dc5930b2205ac5974c7598ea0e62669c0d719a538e61f383409c6f157425a4e3588f6115a719cdd90b8938c62a785809c5f1c8c5968789168938b61f583e9168d38ae37f88089c53037444788be9c4f05b45a04e2590362aa2711c54918ed38864a687c49c3f028c05086d09c3b206c58b4a119422006c00b80191261386e17a88089c330e0c4094e1798ea1dea703ce0702dd385646188b08a83079c44b88d2801f00fc2a0849f001e2472709c6431c2311ac2d04e0f90322992706c819160d382e40c8ae29c13296433d8a569c0f04ec5964e059c0a381c573868f15b1381e33f868515ad381657f8ae50cf62bca62dcc5b15f537fe17d833e9beb16d422885d49bcb2bec31a8aee9bc715442ad84e49bbb136c3fd4dd781e60f2c1944dd5820e172a6e7ca7b0f0e29da6e5caff0c6a2bca6e4c1d103fd36f616b82db043d096e12d875a8aaf156c2ab84569b6f01bc03586731aa936c602380430ba904b60ed812c9b5b156c25c4cc18e0a33026d4caf90c6a2bb26c2c9ed150535c61f38a6a93db275453549e593ca27a658b87871611279658b89d9161127866ad89dd8f0e1c824ecc6ff0e4127561f3884c93a32bd431a8ae8939b28f40838a729393271433985b0938b16d40d885b09383048c1a649bd926218d44be49b9808e01143ad49b58b820d0a4d8c5f510290e463ae83908047261401149ab930227024d0c979137926564b889b8931326844da497d931a26c24b2c99d135525664d2895892ab26644aa495392fa254a4a8c96d12a1252e4b4894a927b265449e4935932224d2499c975126524c64c489308137259404d492f92c624ba020c02f008100de4ad803692130094484495d806635c2028c02f00a1012e04f804a809b027c026404b8072012a026c0390099026e4ae809a8037006c04d40198032026a00bc0170135008e4e680229383272401149bd9382008a4dcc9b9004526d64f480229363275401149ab93ca008a4acc9ed004525564f0802292a727140114951936a008a4a5c9b1004524f64ee8022926b27640114933937a008a498c9d1004524be4d5802281230244011408f811e008a023c047004501160228022808301040114037806e008a484c9590045024e04980228087010c01140639212018a007c909001d021e49e8086912724f4449492b927a24aa46ac93d11a9229e4a588a6912f252c44b488f9296223a48dc94b123524464a5891091572544455488b92a2222a47bc95111ed236e4a888da9187254446148bd92a222f244fc951113d24864aa892091d3255447448d992aa236245dc955117522d64a988b49203254c48048e792a6239a46fc95311bd16564998594916b24bc2ca48b3926a1652455c9310b29021e45a8086914f22cc04340639156018a452c8a500c5225e4538062801f225c00748939126003a447c88f001d222e445800e9af71bfc5b34d6f8ebe35ba5aac03b16a92d4601e8b509aef1bf46bd4b85879a2e125ffc70517fd35d60238d849ae70db46bb4c6790ee319a448c35911212d7e0238b5e821f00ec08741e78142079a0f4c0a103d1037601480dc81bf00a406f42278056089a115c02b045508a60158228822300ec088410d80760432125c03d0495092601e8248893b00fc24e449f807e127a237c02d08dd11b6016846c8097009c025456b814615aa2b4c0a30ad10136013804c81b700a406d4d71855637726abc0ab1ae130fe0238c3e98c700d463144b9808e12e225ac047096912de02384b68b0302ac2c040f5806203d207bc03101ed03e601880f883fb029c0fe4203814e080a028c04100a107fe05381fe96b3011c5ac41278086049a094c043025104b6021812c8257010c095412f808604ba242c035090903ee01880fa8403) (ReplayFast.packedGroup 6 0x1bc017896906fe3e5a017c9a50022004c00a896506b60f9c17d833f048200bc019899880df0044009801500de262403589a512e23edc4a8809b131a1b54481835702a2008c7bc89ab0bbe359a4c2c5851919240e0088013002a01bc4c488711f7d1b560088013002a01bc7c1898882a325d4095c3e71995026e0098011002a3edc4a8809b025621c4605412b92ea0f9c17d801500260044095406f92ea01bc4b8806b02a225b4018803305830dd419541518d82269404d83ad07ce0bec4b1895b004a20d435c8ecf109627545fd86131da2148c4818936825717942ff8985169a252a04dc031005e0d541ab835912d226742ff8f5080df25d400a8013002226346db806b134a25d44b883e705f6258c4ad8031004a00cc195832d06aa0e9c41b8f131d9e0e646fd8bfb067e192464a82c11a2d01ae037885900d501b622084f080d721ac4b880150026004403788190cf200c40198825104625d4498806b12da0cac1bb894b00da1a9c5f3898480db0044009801502a22622035c82512ea00540098011103226247c5882500da01ac40c830507be25c403786790d561a9c356809b130a04ac4c08f8512d207ec213c2e9086d04ae01a80310b6e1b546b3406f825625c400a8013002201bc40c898880df004c0088015084e25447e0898d00de0d641ab899d16d625a2037cfc1131a20bc435885d0802100c04d83f912ea0f840098011002a109c4a8806b00de208c7e1896903f63ee45d04fc385e63f0c0c489809f87359c2ed8b4d13092dae1c18b6a9f8321ac42e83f912ea004c0088015084e36de6db89509f7f25a41c188109d3b1a1c74e4fbd8216171a7c5c98d1b6f005400980111dc61ae44d5862f1aa9109e018803306560cb4213841710b926f644b88ff076d109e01880330656109c196499985e209d2095c0150026004440c8825104626244ba812b02a326346db89bd02a226020c4c0d71ec9054601880331dc625b4420832c8257208c0358011104a062442a885110323e2c201897100de07cc0ef8999025605447dcc6750be6359a0a8c6f70dea05443f78438933320944ba82fb002200540098823126220844cc8fb913021f4c49e8fbb8e0a2d9a7dcc5db1acd3ede0188033079a0cb26fcc3eb1bf13ed62c285a29f6706740cc8cdc9f6309547d7c2e505bd3eb61d688349f57094c1fd83509f532d147d3cb2d1f4b0fb46fe884a9f47258c00a8013004a00443da87cb1096212449e83ed1ed21d746134f9f9f3e20ca2cfc59f06393e863e58c1a9f3f202438985a09f3b0c7438f85a89f3715a40f286d29f331f543a94f97805e00cc7c74f8b8fb63e2a7cace6311ae089a7c9c7010e06220a409c38510253e4640185a49f1f0bc413d45fb8bf6203a7c6c16502c207341004f8b8fb2026a7c4c2cb168d3e1e235846316813e162c18cf49f0720744984f818bb616ca640c22519013dfe07883289efb01cc03887b29ef7126424d8b2e87ab0f4c1ea80769ef316146694f7781ae16927bac45109711a0e3418dd49ee70b0410782849ee3201418c4f6f83a207f23d1c51308d91e8611d87a30f420c9c19581af00ed25f650a8019002e25f259fc223167d3db61d9879310693dae38182f710113da601f8b451ec13d9e4048341067e1c1c07f810316a13d961d6831a9ec7074c0934f618a8e07245964f5f86820b1c1a14f5d8b1a123c2e44f5b84ae0dcc13b4f59819a0be418d4be98b6616d40d98be896d3375c5b44f57809e138a7aac47d1df93d4e00c801b00853d460fd81649e9f1a4c61e4f4d904e2bba7a5c7cb0ea53d261108b70988f15dc6234f478aba30fa5cbc5f1172d3d1622c85b09e8711643964f4189061cb279fc0a3013e133c5014f3d8afa1bea79dc5850c453ce606180f49e4321fc7904f3785de1ff279ac209053e0a1a799c20d04513cc606b81449e5f0e643b6884a9cbb07ec72e4f2d8c5e1ae272ec36d1cb93cae0fd86f49e4f3c9c5964f298caa16ca49fc19703d11a6e49f869a9e4f3a444044f258d521a947394f23814e02ac03486f68f631ebc3d84f2183f60db421a462b9e42029c055862b0df53c8605380ab0df13c7e33285b29e3b00fc01d85c89e37018c4964f19954e351454f4f178bde19547524b338bc62cca78ac74310061712789c64b1e230ec441b4f0f9a7e159c64a4f0d854e20d2785c3af10693c262f58e509e0f114c29384869e0b227c4524f038b0a1682780c875155d3be62478ef89c533acc7144eff819616da77ec5dd0b613bee2f085b29d57197c2d94215842a3aaa77cc58d0b893bde5538ef59b8a2aa2779ce5314153bc61d686b91c0620d4324879319293bbe0b0816303520802776c5ed10293bae2c185c49dd317a45994ee78aaa1422772c7990e593b8e32286b89dbf18dc76f4ee196261bfc5824edf82d2188a76ec6230a2a18a276dc6d10a361b3276cc0fd02893b5e0d180c501e93b562ee85d29da721d45354ed185ea3b42481c2f506360e6c1cc80d10386240a768c3ab1be52df617a83ab16f93b3e1d7883505460e62766c3eb07d22cb2765c56509261332764c8610a92133271cc2fb1c713b1e42683e907d620dc41986cb1cfe0ebc28e8b469d8b03f42e94ec38a4a1602760c9f5002e006c00c89509bd719146f546138736184c4264ebf835a059275ec6350d7106fe0df80b702e1)))) (q (q (ReplayFast.packedGroup 6 0x1d422e1c9ad145202ac054862f10661e142e18c0599e621222e1c9ad1452197c31788330f0a063434285c3142a19545048f43180926b63d284df143a197c07e89ad01160224046872d0e5e116411086c51d8234d45048eab01960c7417a881f13f934d605380a50b06169406580d71a693aae2d98eab031926b605380a51359197e32f8a0909be160c0458089011a171c7c18e8f1d3a284450a862f1aa619642d08a29202311645ed88328cbf02ac05490110c5e063432a865f142a28a434288490f6a405c419501189be287474e85cb194b12346524b9389be2e4c6a98e9d143a02ac05284e5091a172c07e884d07c240444f88dd513f2095c1a950178f0a1fea808c0a7014a33dc0b14e9d8156029c33c86850de628525c9c0ab014a2e4c27284e71412123422c8c058b0602ac05385c50cf21a1450a86f30c5e16824d6c35502c632444f844df8b7602ac052901709be3a746028a05135a28242c185c5091a1392602c0ab0152125c78a87b50f6e30145104e9d9432404480d862f1a7a285474e8a28935b1cdc2dd89ac89bf16ec26f90178e6e02ac052808d0ec23dd450244df8d0a2854044808b011a1a3c50880a70cf202ac37986551412160c32c8a290c5e1a5c34c89a9013a25842d0845909be168c4198837033214841548b45165a40563e1874b058e212a808d01b142a1a1450c901b142a1d7480b89f1202a1bf47a287252022285437e87370b76088c80f8497135a281280fc9a9013a25842e285cb0e923c542c7858d05921f045fc888b203b0714458501b991218aa80bca19142a40547a2875d0dfa26a404e808b0112258404687210e4a0a9c80b8a11103a28a46668d3f0f223a5c5fc87c300c62d144968b2d038a06f46c590198ad21b4280bc6fd135202744b0858b1ace3e0c6e188090b8a0b2c082810104163dea80ac08b0112023450485830b8a137c22c85a10c8a18c45149013903a284274ec685135202744b08d3f1066333474b8bf90f261e443e18e9d168d40464fa900f81e216ca806c725100a0c727bac4e51eea139a1c6c3f306c601c480581a303520e942188829059a0e34193500b86c60ca2804c2f10ff126d640389b4a00f007c07b500186560c9c0d79000a00b0f0c1e28076a0070cac193872f0e6206bc2999001857601da711c2cb0d0a3a3c2c181c51c4617127ffc685109217142a4849e82f70efc0bd81b49ffb14d40d980769cb7164472d4ffb8faa1a942b04ff993f212ac2f1857f1ff2139460d8bdd0eae1f5c4ca86a90bae048412880409ff300843a885d10eae1f5c7924b3b8cfe370c2d0846b08d23cec4268e7f0d9607041658b3a9c0f18a431081c10322381a7fbc57f0bde1bc27fac5db0ba13fce12a8752997b1e4465e4901875a0ecc1f8890119293fc62b386cb0d9a15940ca8b46932b27e400c8017003626527f7c8751fdb0bc44004feb8afe21fc37d4fe9805a00ac3944fe780c625143ca4fe58e2a3dc25b4c3e7166a0cfc3da8bc8929727c400c801b002e252a008c01116d10f5600883d49e4b00447924f5380223d4a3d8c0110f611e8600887a097d300445f44e8580223a12739c0111ce502460088090811f004404740438022010a049c0110125011600880449b6300446d840478022011a4dcc011137136060088d80986b004461a4d7f802235fa6acc0111ab135e60088d7898cb00446324b3d80222cf25ddc01117752d8e0088b6280ef004403b4fe38a66121a7f0c5270a0d3f5e1558294883f0f3420f8fd69fbf06a421b4fdd9032207c20a4fdb835a07fa7eac3751fa93f6633f89d49fab00440478045008602441788875079a207c7ea84329faf06a41944fd590320d3c20a4fd386b20bcc18c4fd187423f3e107824a967f11ac2318b3e9f9b1f2c3aa4fcb8b92151c2e34fb786d63eda7e4c22305ee0c727e3c3ff1f8b0dac1a84fc3820e050a5cbc373102125e6092834c804b21f45cb401583a604a2009c7e90ded004600a8013002225e4012836b13413f0624b8fbf8b1619ec2e24fb98d2a21327cbc12506a5034e1da80d3064125e67cb89789f6f0fcc6c94fa98c7616827c1c58b1f053e8e3db884a9f23117438087249f17158c2704f838d1e171a7a8c5770fed36de44d804a9acf1a3c4264d558b1619ec2e3486790ce2042665c64519dd30ae2c185c8837b06ec0de884c98170db45d0c11d11192dae08e85e7181d26960fe86f8933b03f44464025804a25e24ccc2ff0b1220224c8c53b0ad514f6369853d0ad1263622d8b40930311a47c88c8a92eb09041a249718c7620da4b6c5850c76168a4b4c5e10b69259646d822892c7151c3a1495b973e092a019c62f0de900c634b84930b8900be4268bfb0d350096012899d07023e5a012c02f006200cc012896d07760cb24a8c2970fae0b543a949038f7a345a36ac3ef0682071c42641518a3e20ca012c0250c5e35540a88025005e00540098011130218ec415893080d70fbc0818340806b119c28d84c6804b054403589a512e20bc4012898d10fe00d2012c35905e6258c4ad8025106e20cc7018dfb1cfe0ecc3c286d513221e447d44035806a00cc48187311321240e00a8013002220dc4198f6d076a1e143c8878712aa3e8c3fc46d5806a00cc39a4151805e00540098011103e262204dc3b9112e23fa037c875185500be4b8806b12ea) (q (ReplayFast.packedGroup 6 0x2143448bfb182a39fc61e884907c2192450e87b50a9222a448383f11a66375441a8a0d074e306c2188753140a090476481391931019e42f8a25011a022c044883b1d8201a450a806513e20d7440f8a291eda380c50089a9013a25840b2879100c622a45a2892d11ca03044fc836b07e6019c6c983a7143a3f940c68b2d03c61a2c368884d0ad23aec26284c10e4a1d241118248831b1f0c42582c7205103061ae89a9013a03020b2c069142a380c1ae89a9013a258441a8833074e19240338b4513f20306179806b1f4d019e05480a706d60fcc21840659402030403289f906fe217c512808d0116022441d8ec106b228040608165141a063405480a7014a137c110827104820cfc1a183e101fa10c46df815a80cb05945068a09107601a450a8a010e1e029c052806700ca0db4686811d02b617ac06580f9140a0074234823f069a16a466283e10c8a28744258a2910ea34da0c6c65f05e638fc4fc416594120234045808910763b040348a150d0a160c73c8bf910922fc40b28339038a0b2c17a818c82cb160c0348a150d0a26a404e8bf91092202437e86ff1c450306046808b011220ec760885f144a01a450a870f0152029403381650bc217dc5068a050d0a3be468c8cf706aa0d644fc80c119860814381823f198a09c450e8241198d03062c78eb31d46320c0608a1d01fa2f5a661ccf706aa01a450a81650bc2283434285f7140a3be40988a011352258444188871136012c7658d0714522fe44d480a9014e02741f08ecd198610c2683c08d0116022441d8ec100d2285404e89611eda3c3a67bc069142a0234045808910763b040b285e1141a1a142fb8a051df234642cb813119ee341a68cc069142a1a144d4809d12c2201c17c82f717f221245f885c711160b2c80e4d0780d22854342883b0e1e3274046808b01123b044d4806712c2088411f8319063a08140cc8e2889bf0bcc05480a7014a3f4c18e83a7019610c4696815a82cb0234045808910763b0442f8a251402029c05284df141a342c68389f905e60dfc05480a7014a058c0b280fd1a32348c1a04a2190762804387806706fe406c64e483b907628a40348a15011602240468d3d0c6a284451089f90d62209c7a246b190be289450080a9014a1d743584a218112022c046883b145201a450a8d3d0c6a28445008845014e0cc44158827082a288465883a70d8d3d1641d8a2914421e1c37f9033141234f431787230e4212fc7a24d3d940220ec5148069142a20cc41b8d4b0f221e4c1d38a211cfe34f41aa836313f240d481189fca06b01a450a8dfb135202744b08f13166a0bec64a8dfd1a2d34f65008069142a02a4053808b0112023421883e11a7a2132819c83b1452408c034883b1452285432289fd00d228544d4809d011602244b0808d1a963c4c5108ec71a7b19fc4138a10970b0884391483b94020f344228d3d103e20ec5c24d3d9a7a32d450048ad85e622b2818c01f01e921c64388bbea05f17e440a502d8d0a3baa815c5230a3a1b4a80dd01b047d40a637e8744a04f1e1c37f8cb1204b1c8c1d38221064d408e0348a150116022404688291056288450890218c6a352a80dc0a9014a09ec10c82789a4f09ec13c8219047d3466065831b01e227d2644c58b0d431a3c6414069991201a20c6c9a9013a2412034cd27031a28a405580a9014e1bdc33c80690d4228b45008849109a1ed41f087fd086e18ae3c28d9a80d301a4504862b0bb62834044808b011a28442c5818d0156029c69386f70d7e17cc4f88679140202a4053806700ca33d42e389f901fa0ffc6178d1880d3408431780689947213435ec1c50b8d01a60c68a29140201a480d85ff0bfa1af451685e70b2e02ac05480a710fe369c33c884d07c210dc6518d9aa0431af45168a01031a28a443f80ab0152029c41988370f0a0e9c3fe8f89086d407e32788369a7719345c9c4650b411af64348b9300d218ac2ff8a250bfa281405580a90ffe1ed43e986bd143a334624b87610e8501a66448cd1145a01a433c80ab014e34ec37b4c019f3e11ba034ccd1145a3224034858313e202ac0538cf50b8e27e407e8c010dee18bc80f4c0199a228b44f88069031a28a4600901f991e27d46178a0099a3322405580a9014e349c37b867919a22122693cc89031a349a7c4c3e11a3d2f6e5ed85a09e87041434c85c69e470dac6c94e998a963a625edc45917b501a64f88c8900d228340c68a29135202ac053809d011602244b0808d0c561bdc5c985e30cf21a745168a05142218ec2c285a301aa16844b888331e761884424884d08ca0aa40e085451f1132e631d8832831b21cc42f8a251e461e143158f431432063450685db0bc6282450284690ec6407a0c6c0ab014e063437b8819011a02242dd8cb8a03f1ca43cd84be9e871e94791c0ab015220020c6c65903193c6e19580c31af13aae0f186cc9d3b1e1c3914d53917a036a3b5c6210ed6212269acf1b0ad1346e49485689803022c044808d0c8a18ec50a86a114212e4e50686a71e45197e17982f51a3627e22e1c2570eb5137e5c98a0509be287432f85bb011a170c50c8d531d3a34d450488490f6a1d4460084b49a6b03f405380a50b0611a42e285a5091a032c0ae89f1020e2c944fc45c39726137c50e85c31d3a21243da8d351412160c7194d359d4216ec04689ad896a) (ReplayFast.packedGroup 6 0x18ec313508d87960f2403b508b81de01da844c5df0ba140061b29000a10f28d4842c35b14d53dbe37d8f6f0de1420e2fa8d4ca103095c04e507f87420e74180830307620ebc5a0507d84621cc283dc6671ab141e611783269c6f1d4c71b87568c270eb417a86130d710a461488018a0ef0efc1de8076a0eb0bcc5c3507389d22d1a7fec3f3069531de4258bfb18ed01960328ffca0030194800500380ca400a1eac06507a93c960328f248f6301943d847a180ca1e825f4c06517d13a160328e848033019400c401780ca005a00dc065003536060328d80986b019461a4d7580ca35d26bfc0651afd35660328d5898cb01946324b3d80ca2cf25ddc06517752d7e0328b5e96c701945b1405180ca01425acc06516b101de0328076a0e30aa44de506f8b0e16245a8506d8eba08945b682a9063141ae2548754a0d31f4c5e3875109522852833c6fd0eba1c82682c3711a09419603286610cba01da008c0f10021418e40c881d15e53a7637f8e9ca0c30adc11f505f86e238f282ec2b906593ade032801b1d6d416e032823b200540160329004802301947bf832b0022416615b905783660f7282ac0ed06ee0ca2829c6850b0619146668e030d9a323473f884d037a0b2c66150518c8a352a827c5d10bb217ac09340138fce004a691c065069e1d5c6918752a09b174c825c0c3024d412600f801d091201d411f50478b6616dc2f78486a08b0194331866700ed410e45d88c0a08301942408ea50e5a1cc44e28535057201da81fc55508aa141a81ec12306a536f61188dbca077007c0944b3b8c62161459d4deb83a637aa81cc6f50fe21bca7fdc4b30aee3fea81bc1a903f940d63b18469098d40ce02584caa0471d7452f501d894e174280dc2ed04f1404e3db8a609fcb0bc46d14fd786b629327e8c87f20113eae17d8b669f4f09141134f7b83f61be27b2c2e30ff93d8e20184011d813d86177843a9ea701943fc87f705de15f46bf8bbb10853d16090808e9d871ffc2b186ca8a9b15347614f4187ce0bec1a34ef18226023a764c0650dc607e46ac87fc9d47094c6344e89817a05ba739c25104ed395612f87529c7f156c50a421384260a1a2e6c699109a07142e64e29909a212431082cb0a8a31da711c4970ebe309a6f6ca4f05f629326f5c0c7030536fe03280171ea535e66f58ac90c762b9a6b0c11b0ba5080e129834a8403080410181a9009e05826a0c583101134f62018aac9a6f019400c801b002e2622699c4b91a5f138c272852b0911348e0ec8b589a33013c13d4d0d809e09e2683c2db140133de09285d2940301945004b6985f62da2667c35d18f527863b389e099031e2c6404901876a240259fc02b167d331e01f8f7a998b0bd47b2418985ea0622661c0a11a5d32d64c98e54995f1e9c7a0400f888e003a64ec705199d326e3eb8ff2993300fc7b04c9786d63eaa648c5db1e3d1e8e22087a2842b0a8c10a4c5f85aa3a2260cc21b1fad28b60638f629453138c2a784e6927b019400c8017003624f2512c0651ac1288662589b8802b031c00a49b980ca005c00d80191371287612b8b0c942b019460c4a01803239ca4d4cad3163a3a3c571485f8442116439a416585f60d0a055c36307fe0d2a054c2fb170d02361f38dfe80cb0194500408b819616a2044cf131c5901a633f86350d9501960348065145202ac0548875100101a605580a913521e14034886b100101a60348a15145a26a43c280ab0152022c044808d0ff61ed46e18a1102ca209c3f2416582ca217a50cc11d06ce0d3a506c01d01e901960328a190f0a1e944d48a289413007c0c14a0581ae0d5c18d49fd8d1230f24fcc0f106f60caa4fac62f106526a64d489fd00ca286441a8fad074e27d4500823b13e30dd419349a980d228540458089011a20ac6da8a1092c31ed442449078bf20e1440a485f93f22cd46a0483b90f63862358c3851021197e065832e89bf093c1a544c586f617dc0788d98897f126c3414065898a12fc0328c9a898b019465744bf80ca28b438780ab01521ffc3e68c5e87e3007410c8d78818337b42d040a785e60d0a052c703040e1c8a04ec3ff18d1019605480a7011602240468a0110be289441d8ec100ca1d743b186b11442287450289f913e23244179809d0632340c1d38a09014a0d041f083e7086e27f443a90231451029607e8107172a283204ec065144227c435889f910be28943b18a050eba287405580a9014a088464e8275048232640838a0d183612ac3e584bf09c9019e1e08cb480cb0234045808910763b040348a15140226a404e896100ce37e406083f100ca27e42628a291de2063468b44c586d602a405384c5109a0f8443a8438898b01a450a808b0112023433f901280cb217c5128067011a022c044883b1d820bd41f886fd101228040348a15018201944f8835d16fa37e44d4809d07ce275459a83411bfe19fc6fe87b7192e2cb4221813b11d21c940df8f3507410fc65008069142a217c5128067018201944f8808d0116022441d8ec106ba2df46fc82f51352027450e83f113f20f9c4ea8b35068237fc33f8dfd165a22c409d8b9f037e3f421f8ca0102cb02a40528c70818301a450a80a9014a1a2461e89d5143a31c44fc4067811a022c044883b1d8201944f88069142a280405480a7013a25844fe881f1452380c7b680670106))) (q (q (ReplayFast.packedGroup 6 0x48ce01f803d0e9148c62908832a03f0ed480f522f8c921e444194fb38c9e3ecc41b446b88d61e443904e719ce2111c24e84f11242245a2dec5470b7a112424e522d90fe48ae0fd8c4ea45315fc2f186f0a03324b480c52278bb616c2912c0fd028d488e2518046a44342fc1a65001a00244dc8df521f95221edc549521d81d616da90dcd8f15051e8611d87a10e65486608a8042a42f03b4197521594a60d64536521394aa0d64537520f985224b49075211875a0bd41cc520f8996133428c856aa41b2ac43228ab69f5f1f6c7d7520b9582125c57152098fb21ff2903c7d910b948165b58a34a40712545a852018de210b4379509186ee424275bc0171d6d47fe2c188c8a2eb195c8ba51fd8bce3dea213c3f5084d47ee2d885b701e218228fccd71155d461e6b99186a3ef1c143a451f5808e010c2eb51f394ea191453751dfa3be2be28f8c28b00ed47be50f8936a3db0d9419451eb85e20dac21851e995a2160c5704f0f820e029a4a3cf8514691f163e289471e1d0b7e12982dea3cf15442af87fca2ff1f6c435917e851b0a3410f4da790fe369a8d9d1b314e147961dd9124a3c72a948f0c7871551477e3228acea26b44d400c51dd84be0d2a8edd1a5159947668d78ae2a34b469458751d78ba2123464e51d5906e474e8b28a82a3a317cc80751cf8ab612da063c0c70085473654b8a8d0c8a2a1a8e5c1db2395446688c8b1aa397074c3164e879d0e2b528e4c6e3086d471e0da8076a38b03bc84d51c38522087a7e2c043008a3f128e0ca8d0d0a2a228dfc365064d46f654e91bb955a2a8c6658a9ea37307040b851b7873e0e6c1618286a36b2e644b551b394da320c53c4fdf835e3f7a8d8ce1f142546be56c8645158946b685c8226a35716940cd85a0a3530bec53e51a78186010a8d2c64515ed468e1ac835d146146865478b3514ed467e54889d514f146765718ad314ca1d1c524417f82fe023a8cdc237064d46667d68a5aa32f07cc7f55195875a0e7a8c9c5d5018636c28c8caaf231f2a7c6668aa2a31b2b8c5878c83158137b66af8deca3170d341a5804304b236fa8c4c3e714dd461e6df834ca30b0f9c53d5183952e0f9c53f518194ee29ec6e789d8a2ff0ba43fe517d954a352c554517b94ee0d6452e4e7d9cfa2b6a8bcc1d91b7d45de54a86b914c545d632d8076a2e72b4c2c18ae2a2df2b3c8b78ad4a2e329348098b34a2df3e8c5665161812e45828b6c365065545ae5448107146543f684690fca2d30d9c195516783b20754064808ea2cb0eb45285163a11a0ca2862c2dd2189458604c8414a2bf0bbc89d515da00a0cb28adca7706b629028acca9514c60bd41cd51579d52259a5cdcb9b12e545565548fa3154d454e04c840ea2a31edc427514b8bb6452a809d01314bd453e53f8a6515c622b4524514d95020d64533514b8ba617448a4cdbf024612b4023514795521edc55346df8dba1b7c3fe514588a212d28a1cb150f6e2c3a8a0c37b065144fe2958580a27b2c7c555513b90ea1ff289cc22104e1060e0628182a26f01cc03a83dca26b0a3c10f513390fe1ff2898c1dd03aa18b20c1c1a303052fce17a8bf2a25f1c143a2512da11a44ae1b18326a2532a242c18a86a22b4454565512796062b6c5808ab9092e3272892c3771efd3abe7578b12a2472c0c3db8b00a2432c74571868515f9445e88b8adaa23f2bdc3428adca23b1d2c55e849715bd356e6ad8b030e0a2c0288dcae515fe332c56a511995c21a1457d51178d0a2bd288ac64515e9444e37f8724a2230bcc19f510f9066443654e86451545442e26d8f678a561212735cf6710120fb4735510996a20cfa883c1d3018e04ba882cb0f0c762baa881c07300ea0f7a7bdc87f1ef544063ae9028a1ff0f8c1f28b2ca1fb08ec1ba832ea1f7209c57949598032256279ec87f1e7943e629585310df543de17283fb087143d6219843706da07fa879ccef0b42161456b50f188e613842928456a12301dc8469090a1df08bc7394c4f8afe313a876c303101143ae1188b60a1d3116459150e78bc2403a872c5e1216e03c42d985311b020f54871c237065d432e2e885d30966046c6df50b781e225a2713c1691c4d42b60a5904aa12f217484b8353216e42b212dc6b70d6a216442a89b904be0d4c86585cf04b5438608e85e70ba5437e463816ea1bb1f9c39750db823a0db41a850d98bba407286bc5b5138a03d286ac37121a941ae17282708fc31f8483550d5881a434e08c8350a1a3035c5418cc51559433e2588046a12f049484b50cba19e0d4c81e90972196010a867c40d1f2d433609283fd06a542f625983fd07f642f2865c4b10eb543261b58bd6a18f095c1b58d231e45431616887fca18706a40ff50c18ffa1e146454959802e006c4ac50bf87fa28541b183fb1b7e0d3a85ec01921651f763ef87dd1b7d42ee3ea87d71b7d42e646d88a4a16f1adc092874f0bb142663e99098a16b0d946c950b3896212cc00b8046a16306ac0fe40238036005c00c8022a15f0d945eb50ad84be3a142ec50ab8fb2341a27bc4f70ac214ac22b50a9879607fa853c89b009926462658991099d42961b28202a14701dc24185b0a1431d4c12f8a20a13f0ffc84c509d8a9e12d284dc5f3208a16ca84cc86b10b9425e3f087e31b7d42563e8909385ce1fea481c7bf120542460768328a11f) (ReplayFast.packedGroup 6 0x156450a8b590ea54d9602280470ead40b65678af9205a2b7a9b1c01b00324d329b0ca5d05e629da9afcacb15b62c2488b8eea8ab31d5c68387508aab15642aa8750a58f4b1c55d52f790f24bda9aec7050ef5251e54f894714d54d6e6f08c349bd321e46f492f700a10ace1598800a6b30ae411f5357820e28d2170c2e124e14d56028827a940b0bcc502535381ae0c7a998c2e907f64cc2961d2c315994d464cb89df143e2d1a9a7c98f13ae285c5a3534d808e010c2ec534b94ca29fc1798a6514fe29249a4c3571a054d1e173934584a609e299ecb0f160e1bf499e40f7905603da9a1c78714c14d060928dbea67f20dc41a92a10f0e445299ec75f16dd4cee06b8148a67309041108274a66f30d43964385870a3bb299ace39150503ee0d880fa84071014101533384721cba5f6c11d17d9122e299848aa66310e421981ab03fd4cbe2de8bfea65b1ed4804532b90c633828f0d1e115594ca63d38d96a64f01c411e8b62a64b15ec27053238212029a990c45909954c7e0f286cca63b3564899531b8e0a3502808c6452022332a98cc87f05d21e643e887f89bd30e046f48d469aaf1ffc6ab87f8a62f323c5254953802e006c00c8952a62b36145575313903a2ab2988c86f0d614c3e3008d4ca51f3a04947530d85d608e468c48b78bfa15fc45b4c378af630da985c0d90c8e168a984c0d90b454ac640192b08ecb1efc3b2505587964152872c37b21c9423e2c2908e871b0f141c651098682042c08491089d8f387c7634cdb9c3e336a7f8ce1f1fe138be3de8e2e9bd321fc6f44f9580563e52764c75d03191b963728ec8a1d700848754f5390fe3d4a943c5f3250d49b6175926ca2bf1eb48af519585ea4652983c36b21ed39762f38e5c9d0b1a9c870425f84be3a12939c87524e54aa643592a89fc30c1489e451386c63132036c51300d9114e2298fe080cb0aec0324d1986fe3462982c7bb048e44ba981c6851b894bfe05891b69f1712347c540f7903a03da8c8c8011282160207bd19117564bfc1c080f725e64bf2980d2f9047609ec13b82e504c14bfe07b92f3102221ec97eca9d155a2a8c97dc64523a932ee2c78cbaa5f308d4801487d90fa2efa8c8cbb323222ab297bc5ff1025464607b92f323214bd624c8bfea5e708ec1be9002a5df09ec13b82e704c146468c88879172e4bba978c7a90e594bbe6f688791022203c1aa85ff15062a7451a8a5122ca31ea974c8790bf54b8e110832ea3232a9c411882723222aba6e6c3851b99386643e85ff1c3103de971838101ee21e497485e5101d4ba69718373154e4ba455252ed90021ffc3cf87e4a5d34b8c9748a9f25da0df46f652ed8b064bae37e8808a5d30e0454e4de985e209e413d821920c208fc21d82b91bd14b9e24b8898a5c74b8c07b52e586ae28d2971c8791021068e5658b5b159d03de5d98aa317662ab45d980f71766209c8be40f78c8a2a72062c0c5034603da970c021047d4b7e29a852d10014b7615c8326a5b70b6413051a1a3422c2296cc46915854b5e15882b306594b5607e85c8926b005c49a52d385f629aa653c221194d4b46193822116dd4b3e10c8044a3232aa43db9190a59b007c0935189a3122a1a965cae50f6e2b7a964d01314cd4b1e55e87b715854b168918b08a5872b3c3db8ad4a5830ac415b8436a57f04241a052bd8802100c75b52bb953a29446818a34a57308ec8b652b79a822a7a8a9c09722a506960d28076a46b147c91a52b594ba1bf452f52b383ee1bca958c7070e12221c6638eb90b894abe0e781d902c5458e1ba9162a55b10042018d36a5570bac21852a98fb6100442e52a7887210d417783dea54b163c3438b50a547191441b525f9436497c50149358032006c49a433b8e920cec40452a1a3be2c5294fca9115122a148948c82a53b025c04c87d9081e217294dcaad253345f488a91df153a4144551529783f21bda94ac37f08713ebe2008faea527045c0215291874e0f0418d82f515314a3e37e8b6d167e1c82946ca4f06ba28ca945c2d5043a0982944c8070b454a1e0778f28a50b17f41bd80ed03ee3662835c24d20d5194e03189390ca51c761ac871ca50706a40d58328a50302d406e4ea387f63a8a93fc875108610ec0fa8b3ca4fb17dc807512d80ee08dc896527b83f2492a876ce6321da220a93cc46919f549de2468c06a4eb09048804e7583ba39d2764c2e90fa23b22939c7ad079e210a4bec01b12f949c683b83f5086d39967328808a4df007407b526d86ea08dc138526b91d224847b98c9ea4932274924526986d6137c4e08fc4a4cf2a3417a8a5aa4cb028c05086d2a4c71c942908796a4c30a9441a525f8146027c5058497099940d624b8dd48a7f152429f9034a4bb32f44018d3aa4b70c3c2d24089a4a20222788c64f1e214966178837510fe42342195257826a2a72656c5a90b42036465652558786466a929ca61075a2a4a928c7931e15493e1789132a49b3db464a465f8442197a925c87f1275492602584cea48f0dfc0fd843aa48b21fc0f9893aa27344e46745243846e0af266dc063168a24b466d52418f82126c3a14cdb965a15a466d523f86c60d2a91ec7d105d20fd476484369f37249c7cd523b8ad21b4a91cc0fd028548de0ca86d2a3170d8c25384a3217e27048c552358a461c82902d20514d505463c8815120cd)) (q (ReplayFast.packedGroup 6 0x13c17882791a32086402242e59b3e34cc172809902260dfc027940d1bb60bc42b6847309c22f4421194069b3f044c1bf80ed03ea376a699c113009e0dfc0f7815b012a0bc468c8473064a34be1fe88f088e70dfc9e642e586fe013c23980e3002e503417282791a0e15eca0c4c518226013c1bf815b05ca50441928d1888e7013c1bf8d9f008b0dfc027938f00ee0dfc02782f10af634342708473008912e6089837f009e058425c88a301c607bc6288d331b3e41ac91192ef244634cc08988a303de013c1bf816101e24e14a12801b1a5d4bbe7ba84e30a5649b69c78076a447044c451804f06fe058407184b918a234cc0f78d9f20d6011c252801b192e3dd4977823723eb15ec03b506b8bae128c8fa4d338226013c1bf816101c60dfc02782f10aea09e468c84e5043212840224c51809e378c08988a303de013c1bf816101c6314467c8d9f2446013c08988a303de31446994d9f845e41ac00c4d338baa33e2262c23705d6346225cc37f01da05360fa8d98825f49b403b41158b0a160c56b4113822605341bf804f022a025c08d811903de4c04262812f004234ca097c14d06fe04540f78d990226046402781d925de0c943634115822605341bf804f025e503c25c8dbf094e1284a05801d022a09845d444b9829a503c089837f009e0b9468c8279045e094c25c81170946173c9a6412f822605341bf804f01e2038c076814b1822469c6cf84e30942128c6df812f05ca4d12608c021045e4be460880192816129c6974d9fa34e11cc846807705d6504a089c14d06fe013ca1281131b7e12a4a0784e501c6154c4448c1b025d044e1bf804f21de053408981d903de023c6cc84a501da1394271852b182742349558076829b0dfc0278c1321de053404b9423211a5074992414d809e0dfc6099425029a17ac2fb8dbf0952509c8468d9f28420cba6cfd4251b7e12a4a0d8c71025e007c2448d9ea84f304c027941d283d509612a82e504f14c96089808f094a4c92a11c14d18260dfc02790ef029e0cbca088dbf022607640478431094a50861318756a83f12a42b684e0a83b0534609837f009e43bc23985330086500417890bb1bb9506e87e847f1645506627094178a661fea7c5c6310cf63e2aa0ac86b12754ae695c93009827053c1bf804f05e2343468c8219282642341179415008611cc027857b18261382a0ac37f009e04542bd8c13045e138429982f10ff609e416d8260a827504413c843106920982a08c099012a0b9413c8a150861503e1bf804f1b32139427181f50a56503684690e300ed304e1bf804f281a045c25384a30236010c6098dbea81b0dfc02782f104f2346410c84b91ae604541298dbf0942502a25cc2610132025425c540b808604bca04c22f049e09daa03c5331001501616d8de6897312e400f812ea807076420a5401822607bc6ed53ff9b26095c69153fd86ba0be4066831ca7f73a741118c810dfe352c658923506160ed440488a51cb624da7c5ccef1f7e1b2c22c8f8aa7f3154c2af86f8a7ef02cc0cc8b40a7eb1cb44a0880109b639029f9c5d302364d8a9f8cb3f0b494fbe5348fad14994fb654a8fad14c54fae4398ff68e9b1234120874c837706ec0dc8340a7d301b49f3c2850efd4b6656a92d916114efe9df8ad0a7af29ac51a82fb27ad4f965b68aa4a7c70ad415d8436a7c305c48db53df9466281452753dd8f1a1e3c45249558036005c00c8954a7b72dec19f529583de4a529ecc2f11a314ef654e93bd15454f5e5a68a9ea7ab1ea43fd53d384a22f1a9b1c01726c54f460b88209073d4f3e17d92eaa79b343468c821904c14f2e538835914ad4f2637f90d49f97229464a888b1f9604247af53c782e20e7a086c10d0b914ec69d88aa8a78b0aac14b53c384760dec19350d585e635025afcb2504ae222486a8b5e9f97345c44181091f954f0601f803b1856272a9dfcabf08d22c12598cac916622bd29decce515594eee17d8f9ea7734e8455353b796c63ef611c80768d0f1a1c7de53b38076354229dc6450b0634fc66e8eeb1cf23c7436586cd0a764eca9dac433087241dc84682bb03560f7a9d9c1b90266330a9d8c705275f2a0c70d8a50a75b2bdc3b08ab6a7574e2c55d93a98ec62c02650c75d19414e9e0a389ee82ab10dc0aa8432a74b3f6c21b47e184ae1f823acc7d30eb10b8e3ae8aa6845b0b8c126822d04e54e8e1b8804f268d0b7e17382dea7431d74552539f809e3dd282ec06520b9309e5838c27161d4e765718a4914ca29fc1ae8f0e9faf468c7eb8a2ea73708e413948a386fe228a28cc51f0a321b2a9cccb150dfe2c1a9cbc4a508ad0b361668c18983f2b045718c1f160d4e565428a8f1c462a229c9c7850d894e4656c8e2315e946e68dc839e9e5717cc7954cd196022ae46688ada923f0bac48f538f85da08dc13d4cf38ac633ca9c6c94f0f8d08ce119872ea7171d743b08ab8a71303c4197538785da09ec15c87faa70b0dec82d538385d610c413282bca333466454648f183de23c28f0d1e115494e065898b050f0e2c629bfc2550ea94df68a28756a6f711543a853798bea2ec23efc7df1fe54dde25a8558a6eb095c1b993739a46364a635cc6b00314dc63719270a6df156c2af875085a70b4c1678752a6db2b945338a81115a292a98bcad5262e2b929b5c74f0ff54da63428a9ea6cf) (ReplayFast.packedGroup 6 0x208c508897d0032006c00b80471b7e34c4011904f16fe19e44d586310d99392e39b8dbf14023f1c17884729b63208c508890d12fa006400d8017008e36fc7e080231b62252c62494229b63208c508890d12fa3f0401193630cf236fc5008fc7132a006c00c8017121200dc1788db112aa4c1440c8d370c6a36d441b86cd0552078e0f18ff09b6321ac4118a1112fa1f3440d8d370c6a36d436587851c952436486802305e2006c00c8017284226ac2ed8db0921b0bc44868959104628442c58dbf14023f1c4ca886d0032006c00b8047008209e413a837506fe252c08392ed12a62324a13c75912794bb62bf84e110021cac9ac490d921a211400c801b002e2804a14942700820bc443f857f04f209d49768375047d50a6486942914221a3c42487b51fc950a600d8019002e3c5ca11d4231355243648694278032006c00b804714021d5a486c953127a125ca0e8eb70ec2006c00c801700822804178827906ea0dac1bf8ec1132a252c6ea8107115a211c486542385e2508600d8019002e0104500827904ea0d541ba836b06fe0884760899512960bcc681541f8cf22752a0eca250032006c00b804114022f02a0dc3550036006400b9419808228045d454178b1a1c2c40454138036006400b884d17f219e49a6d34d0045503e5d98aaca817178c25585d6a80f14ac29886f6a80b17cc7504c118bd6013c1bd811b022e30440235365954e1d7482d8aa4a59f2b543228b1ca4ab1f4c3a884b323af12c42e98c6b8236045c63580428b9f173c0ed8558a11f03542d1503d874e25c27ccc8490cf2475a621cc431836046c85d4dbd900e0d7418d4d8d964a12c412b8f99111240f49b28d8d1b7a4d026b5c6f10df206b40fe4ce389da1ee43bc4ca786ea4952600ca0f104628aa489c58512e220cc2d082a90332148464a889700c622fc48989451ad6300406d830d194e338c4044c01801602cc6004d6b8b0a1684290846908b61e5465380db016602c4404876f211d329e2d085211d02329c4414ca98d0a19ec540882314e52e361be83699d0e2e3466f8d6b15460da4557867f15410da65c68ca906d22ab2817c28107310da64138b8d06d24bcc8be4d6ba05e2e3454e8b8d19be2abc5c69405153e2e349798369102a17a49678d6b15494b3e2d08585109a0f849678d931b0950166548b8d155a2e349798369205e45f4405848d26f73bac54e5369882636fa817ce87171a2a8c40a85df19be2e349b48cdf171a2abc5c68815205e177c9ba8a9f1b0a4dec96753d990522aa29bdc58b146a33d453549ada6f615544d64dcb9b962c729c1cad915c618d456b4369a7060da49ff53839d0e2e345d893d90bbe44341be8ca9270550068f98a7ea7b32e345358b8d1d0e0df46548aa327b24bbe9778aaca7b32e347438aa326562e345578a9f178a2a0a9ebc0211c6d4da69b48aaea79b2ab431a8aa0a7072e34556536ba3f24d129afcad90b062b22743c87919c136be74388231b5d4d169eb8a82a66b1e1441a4daf9b5e045456251f9a3f22a0a992cdcf14fd0d166ff916b068927a64f48b1ca63f2ba4578878715d927364e68ad6a62b25b42d29301958211a458352f98d1e2a7a6d7c1151b5d4ae6556863b153942268fc8dfe9beb0b4c6304b658d4e1bc2093c253013903d66c2867916ca03f495c40c38bbe030c2d985b50a62121c00f84511bea049c0ed85d08187177c97c867921122d9406190d701ea11440398486a5f341ac2ef881506aa0e040659315155e29445568a3514d62a8c179831d06360a9497785df102a0e0454d906b155a25dc4df86cd03c621341f68ff0a5df18d4967c82b1541476e2ea85d103b6476a95cd33514d5488e5548c9d154d466e8cd8076a3b7412c09385b3003e19b4243506b90de2f2a824cbb3155d09b613688109bb7086471b4d9f8f4a30e26cbc491092a2cba6a8c637263d34ce21f849c9a5f35e45788afd0c622b4a686c2f316cd338e7c9870b0f29329e7b582f70f2a314638688088fdb329c2d245ad89a6121425a85ad1f01135622a85550a1113160ed8cf8893f30a448e85831cf217146a8800b093d09de13c827705d608fa25cc889164a0ff45ac42ab80ee1ec46cb4113809e0dfca12804505e22ea468c8a0103de044c03882b905560adc11c938308764abc0ec85f702b603e482484b90e9e13549c344b989c21fb43a84113809e0114178837f17523464128811303de01dc11f84b9259e129423b84e1098a4a5421d81d9035e056a262c7f10e5912e61bf80e12801044e03980750af608fc23f8c3526d61382022c37f009e044c6cf84b9284a43bc262807705e22ea468c8c51140207bc0ad80e3008a12949674c518af6507c3ea941689730b941e68d9f097217dc2fe837f05e2207459e927f1fde14b433842e586fe013c5d4837f05ca032c19482e501963144131811306fe376c6cf940d083610b45e8940508e53146089837f1bb60cbc2148d188c030bc468642e5897217ac2fb85fd0c02044c1bf804f05ca123426a8c5125720bc4686824119c630bc4358d6908e5338e6718ae115ba35dc56d4ce39a5e2b4458c8ce315f534be6978acb1aee2b32697c5831a5e168c9af875d23b534be2d1935f180e476a628c4b905ca0dfc02780e302ae31449ec822f064a011c250801b1752098c697826085cb0b940718d9f06fe))))) (q (q (q (ReplayFast.packedGroup 6 0x26fc4bb8dff068235c407e8aa7179e09145518ec19cb618d441b83b127ba36d26b8c9b9155e1f4c00d8a6b16f637fa4dcc8071d6e2a7c00d8a6b13fe26fc4228d711b1e27545fd90891c721b543da8679048203f405d8e150ba604c47608a9b0ea621144dc881b22a93b064c48c1b1542209c8aa45bf93aa16fc71c4eb794d63adc550882b15060bec41191f9104e2aa4557801b1f462a9c6c787b527b53ade00d8a6b13fe26fc4bb858b1d6e2abc412882115062aa417d88091c9e2e1c3868aa70fa61d4424685c90212221c9ed85c50d1a43fa75bc58b14d627fc4df89770d1e3adc1c488291552359c6c48b831dee24f43da87bd11623b044048e4f0e1a1d44445848d02121722760c2fd05fe222c2778e069d6f1a3c6c24bd397a638e26d8c4b7187e007c86b4c0f99362f365b98b3304a23c9258fc57f104a178c353929d0ba61be40e680188e7f1e9436241178bce2f3200dc01b155e29ac58f90870e7e03c44fc82372136045c556881f103a43945418e0513a9045e58f90870e7e03c44fc823721362a8c1aa8f7f074e045c590cbad1541045e08b8b1f210e0d54590473f963e421c1aa8a9d1b622ab408b873f1643209c5549027181d1cfe54e8db1155a2a8439f858525722a6c2d08469164136c65358b1f210e206c40f881d15522a0c5508db11f55392e0788d058be63c7a39fcaa100362abc535873f155a207c8fc881f1506206c6b38a9f13aa19e433f915516662a8a39fcb1f14d6421c9c28aa51542006c55781171c962aa441491f91ace341439f4e4b86aa409a682cc43153d045e00d8b1f210e0d549b29385154a1d8c54d8c43153e0d54027938f155e29ac08b882b1542359c19a8f82822f310c54f8c9b270a2a944178aaf14d62a0c8fc8d671542209c5548787022e4ef42fe88b70afe45d44ea84a90cf200640f886f2822f419493e401ba10e2c7c5358821155236c44128a8305f6206400d81171a0936c637f8c0e803720845548823154229ac58f908706aa2ab417d8aa300362a744fc8f7f1b6208ec2f08aa50dfe34126d8c0f1201e16d429881b30ce5006e31a8a6b163e0bec2c285a1003611645918aa4822f421c2f381169a0b208c5508a9f0513162c404411794d62c7c843835515060bec0088a9d022e208c4108aa1155216141448b87154d303e9c28aa485131a9c92a411786aa421c58f8d05051220b408b86a90d4a0f7664d8018822f17442e984b10966045c08d89a1045e09448e14289981e1a7408b811b0ba2433c259822f04a2087c00c832b064e0a2407683dc9a0b2abc1aa8b1f26ca341455088270d3a0de49114d0594d6421c8fc873f155d2c864b88aa5074e2c8239fca83154e27fc4df89771e9e212c5ea884d1ace1f0c55186790d2a2a7c45885e70ba603f439f4c1189463042008d00f216e14c4008473f85f63d0439f82451cb62022512c9b9155e29ac512915517aa21346b38829154619e454f8a830bce3b1471c4a25954e1d845578a6b23f220a45548ef7198219fc19b8a25154526e65568aa70ec22abc53589ff12ee28d48438db11542341455281511d92392c8fc8829155226e419b8cc09c972abc5538f4f14d627fc4df897722aa3e8c42688290d2a2a0c68b8b2d05f642249288c9511d209141d88169236d36c65578827105647e48aa4d05955e3414554882910362a0c8fc8aad1a6f184c3cc86c514a134163b08aaf14d61edc6e18aa31982212c19b8a258ec21edc3828b89153e2e1c7cc85850bb62a724dcc7610e0a2024727859319823274035920293572abc4118aa0932b221c745843f0b4926262c58585153e177454e47e1881610343f080188403013c728811d1a0a0744100497d9112363412b8b2516b207641a749598ede18824aac6b70d6a00624a9c2650e61252e01d803d014e26da49ec8490596213249ac37f175d1a862c286a092672a045c18a709263103400c492f8a6616c2486c469146d1d663c783b310691466326809b8f1a20ca020c31d06320664154809a806f14642d04023987a1f042a3874a803716147cf4019944a005e00b801b0032008c1ba94188047506c760890d12fa008c4ac801b0032005c0208931126a2654179875900d600da484c7b50f0500de00d8019002e24bc4848037103a20ac4138d37126625543b28b348eb33b04486897d0046256449a899505e6005c00c801b008224c441586d50eb20f9c4994935921a25f401189590036006400b8fc507c2504a3acc33f0682006c00c8017125e00dc4258bf917f61ed470a89b9017624f439f8808808324344be802312b2006c00c8017006e183433f8bd50d7621241f082cb1f8a265417986d513aa24cc020894b06fe1d644c483c100dd1d6633f86351c06011e73f8cc30d99010600c801b002e34c49a64023921a25f4a0e8eb70032006c00b8047008236fc50088231f8e28444ca8db105e21d6413c893d06ea0dfc3b0875d1d82252c4a989351ef226ac24084e30bba34c40114db19402006400d8017008e509c7258db112a636fc5008fc7132a208c508890d12fa006400d8017008e413c4a58d3100462dfc4d58f791d823f5469b8971074e5052827cdbf10462844486897d0036006400b804111460dfc0ad85eb0bee032c01189ab0c623372725cdb112a636fc5008fc7121a0784827894b1b62392c4a9504f932a) (q (ReplayFast.packedGroup 6 0xbbc59e8d7f252d4d26384880904221d22486c90d147132de3328cb6a42f0dec90b5297879a3afe43b88429c13295c70486851046299a438c0ed1d7d1216438886f10221e94396872f103e210c6be848508a209943ab40e781ce023a7b3c4d11ecd1aae3559296a5db157c67c52eb90ca203a94bc6ad003149569ff836b155d491612b83651a4642d2869c37121a52dde2f88b76a4470d741ab8b1b15020dbc55744538bea410206fc147029202bc06f42cd8fee1fe42bb8453059a1e0a3e8c7cf0fa2006290ec5ef0bc636ba230c88708c22d12901c1dd003106ce07781b30b6520ee2fc883aa3af19fc55140e981d2023a8e1c2f32691466e94181fe931b16144b685a11a760354067898ca2cb1f0c1f4884aa2c729d44ea8a8ca1f721fc94b50d7904e40fc3c14e4d8e0e3932867c40308020062858c41b216141f6240907ca17f129485dc47509b942b625890a38ba21a9483ac5d50b9e1742827d04521453f5635485d3039a1bca7e6c0f30cce16ca7ccd36f0ab13e3e4198b1c9e333fa44c74f0184a2087a760c3f700313ade58d8ae11f062bba6b8c0770ce20bac9234d5d94960d6c5404d378bb2174c255860a9a5b07746ae4091812614cc29a921d06ea02445bdc251095f08bc5d140918122024c299852906ea023c9cb8b7b01e20c940288f8e86d342fc85a409186ea0ca419380eb045e0da4047c08f01210da61ba8327045e0ca40758f7f012614cc29a8529272e115c2d88051095e433ca1283690031233e46781e886d30dd41b492450c11024e1ba8dd7211a466a048c093012200625bdc3750652458c03285330b6d28965bd8aff144a1e143cd8d59163a20a454c8fad10662abc53392cf06ea375a512ca250f9640245574a259e0228925dcc2411f99289658e8b7b110228943c28aff1b6a43ea512c2f10a4a2dec4dc8a810f962c6c3fd8f4b04821d44246854f0b02044c60d8a4b15ca0d6c0838df10b9114963e580750f3a1fec2928a2496f72dec43f8aae944b20a4512878296f72dec1788aae96f726e43e58b1b0ff21ffc3c2879b1ab215dc58e8c9b003207b47a5824110522a6441a83a7155e2a041789245086e45341f08dfe963f41dc1fb8436944b317c7a549dd83f617f445149b984ae3d2a4d2cad10c762bba4c4c7d71311268637b86f50afe181a4c4c7d5003125d64228e051b091ade35a86b709564dfc00c476b95120bec53845a786ce38f2102cb65179e1a9c3338125134904862d885b308fa03cc03b401b803629ac0908aa11046209c4158aaf15522a0c8fc8fa3154e42241208bb9243504860908aad103e206455791f9103645545358121155a207c5418819155e0814286c7b5166908165358121155a207c541881900361432090c01b14d620bc1028aa9104220a45418121153628943e5850d96f64222090c20515523adc54f81211f422a9a090ca6b040a2aa44148a8305f6048428692eb154914361028aa9104220a48fc8a831a6e2aba102c2050ece20bc3068eb7153e18bc95c86351546176c2d884590b4e2a6c752847d08ea2a9428687870ed6419c553476b972a35147fd85ce8b4f20bc75b8a9f0c5e4ae431a8aa31f02169c2ed85b108b2006c512876b154a1bfc3b189dc8ed73adc54f8bdd0ed61aa41ee476b9d6e2a7c2ed8ea11f02174c42891a72096073481c8d6c8b4f176c4348bcf0d4e1bd40e690ac840b352c41b8833154a1e141028aaf104a2a0c3629164840b1e343c28767105e18340908eb7153e29ac4ff8977108a20b41c48205153630e454e872d08b21dac33c867f0b4e2a8c0cc8b3320e241d4553485197ba475c2e842058f0a006c4178845144a1cb422c878d0f1e048475b8a9f14d627fc4df89770b422a7465782051546176c3b586790d261a542e980fd10a2212c1f68b2d168a062c1da8077264e2942428c7b5108e25d43a942058cfe37ec49e8ff082433adc54f8a6b137e25dc4288a83104a20a440f882b155e2aa45568aa10b0a2a744c48a9b0242176c551867f0c6a36d441b893d1bf60812090c01b10a22a0c40f882b1542209475b8aaf10522aa455689891536289454f8bdd137e25dc09085d30cf2326c00c81b70d522a8c31a8db5106e24f4102c78f1fe1048600d88511506207c4158aa1104a3adc55788291552262454d8a25153e29ac4ff89bf12ee2f742e785d101fa201c36a8f5f068609043a987b5217621240908693219e22c41028e5a9313161454e8a9f131226845538f19172a4dbc2e749a18f6e2c7c7cc4851900e3adc54f801b14d626e45578823103220845508aad0b0a2a746b88a9b10a226845518bcf1a5a3f1a58fc75d20822a924d0c6351b6a45f43c28c3890a33adc54f89b9155e35c454d8823154226244108aa910322ab44ff89bf12ee21543ec87db10a217442e98019163e128c0908aa3134208147604fc58fa6306a6b8c9b9155e20845548819155a208c5508eb7153e29ac4ff89bf12ee35c41f083e507c63f1455387d31f8e2a8c31a8db51e262eb43c7878d1fe22d1433e90fe9f8f21a4353885c9f8b35c41f089b9155e208c5508585153a200c75b8a9f0ec23f14676c8690bb61a9c2e88ced10b93f164dc8aaf10422064556882315420e2455186351b6a45f49c991d49ae326e45578819155a208c5508585153a208455488071d6e2a7c00d8a6b13fe) (ReplayFast.packedGroup 6 0x48225fbc0931d460dac5e884df024a03e400c84ad08f22fdaa6ac6b30d5e0062433c7f912821f921c1c38310cd534e5808787161553465d991e2a99f0bbc8224f5190fe26247a894caa99b100c84c54cb9312006417487f898a30bf46284ecb86e23b2aa64c5d50ba2046c7cc54c78a5a1602635c4b1096631aaa62c86b0fa64022a61c9890ff53b2e08e8bd68f8b0bc43fd4567a97a52ec8d88d3f0ace3b2c73f87c4a97752ec57a4ecba97a148c8d888490c961f143de8c150926265c58185cb0f261d8c44b8ecb11a604e4a3e47c5909224f4426882f298237e41f781c5264a362c3e28aa516023edc54747c58f0e1e4c4cb87c4a98352fc581879326a152fe3c78787269d52f62dd8685222e52ee3c38af8a97317f47f554b78f0e1e4c50f8b471615328e34c8ca2a96b2b7c3c38adaa9672b3c3c38acaa9632af43c38ab887f70fec1fe8018a6874d0c52e42d5948a1e1c520421d90fe423421a843303f20bbc03b41858d562172063c86b0fa622bc3fb401d87760e341b183f3111a0d2c00e83a505aa08749e28c02803b031c0e9801c818f031c0e9818498fb21b463e54af8bb612cc2e8510b83e6442a924c2ed1001258e29884868a3730f43e0896280c30184291851b08c24922a56c4690ec6200c3928c8b044a088c731889b192a148c28e85a9099e035c02554ab837a07a2a54c5e71651529e1ac82f30da952963e08ba6a9470bc480487fb10fe1532a50c1fb10fe24d2a4fca83292a2a541ac835b149e0114519459f8e2e167aa4ec1c510990dce1b9897ca9370764094549984be0d4a3a0cb610e821cc2a4bc863172d52565d98a8281eb177c1c28bb117664b9407a5475844651d47b5549383f60db421c5491a46a3842792ca1921c2094c79250a985e221ac1ff8c2f291e2f0c0e690a8a91f0ffc1b58432a91b176c37a548b85e215fc7f288010f361e943d68b3d18ca005e87d81f90abe39d421b82dd002d522661887a517761cbc42182391afd521e5b183cb242d52163b189d8a907193c847548181960322918c64d246233ba5a3c1511d922d1aa3fc7631d3951f60de81e6a8f71a2c0de86cc9d571a2c7554913922625b2a3cc3710bd60802a3bc2f901a20c72a3ac803100e3992a39c8e50495118674887230e42088c230546781de1ec4396848308f6519c03b547184623c028acc1c303924562a37c5dd208151b623b9396a8d707cc37b502f85f6222c44388b121fe40baa34d04f28cf08cc0725465812e50f6a1e8f44a8c7010c9fbc17301914fae2f985b31d42039236cc37127fd0b8633190450db21b6c1704ca18dfa328295fc02927ed4226198908899c70bcc95f417d8e0a338a075c66527d5023e075808e82ef05dc047417382e6023a091c17d011d03e6091808e81c3038404740e581ca023a071c0e3011d02b6056808e803f007c07c4185803e061200ec01d030904a600e8128a8c328e451e89711491517e95c8aa0a8bb08c41394b938b0a18e45c9543b86ea50ea595c04f1655516e9a58ad2a8b3161454e5105a20a2b32a2bd2cf15fd27064e084df011d05e60bc808ea8ab174c2ec85e3096d514e0d68436a8a3160c5f8544f83f617f4379544d8bc62faa76ec6291dba13caa25c8031066166439054498a6a10d421981ad056a01daa23c0ed0a2514ee49e853aa88b06540ce86cca8870244362516981e245a2a20c649106550fe0b58b46a87b12c483a543b879610c27c6c0f11f193a3657b8e8d15fd50de2ef8bb0a7af28fc1ab8a7484ef4f5c13b542793121d529a2d359047e01d48c852e5a84e29aa654ca75195229c294dc57509c93d6e7ad8bb325ee09b494d4ee99dd2306a7adcbb31eb609b45d5929a9eb750dc07b8823105650ec02892e506e6095c7ad8c6f27ae0ac411f52e594a247e453592e5268950ee13692e9253550e63a982690ffd50de5c680f6a86b10ec21981cf1fb550ce2588750a86306bc15b832507ad50be9b78cf8a85b12dc2a780971ad550ae6468a34a1a32a7451a90d114a150a61078c9ea84f4b94528542384a22dca839c4ed20e51bae3758f60a84319a45dd541b85d244ea9b5ca390b0a28f2988c07500e219c493951db8ba217548ed81db2313412c2da4bbf94e2162c5394975a3122b52486c469157521be6ad880884db21bc40c881f1022203c1aa826d0bbe17e44ba45fb953e162c550426da62221bc670886f101e4dac2f285fb103a09b45df8aa5283628e451e8a3f121a161431885a0a83729445518a9d1ef22a829b5c86f10220d5440f881912eb2efc5cb936a8bf721bc40f881d103217ec40785e9177e2e5c4ba5419812e02543f240c98192023a9efca6927be2a1a74ace9514b945462468bc892eb25d4557510b880610da08fca9905ea299a021c11f0085136e54e8585154112161f3915084db12143d2872f10de09b2242c7a510de20043fc8485012a0b7416d872d0e5e31b4110881f0e7e2044407835527ea2eac2f885ff0dce442c421801f074e2eec09483531bda0c6452844858f4a21bc4a087f91002206c39688190e7e203c3f284db27ea17c43738484859f0b6c16787f89dd317a42558ee90abe41d2a09c1fb10fe10ea998c09526614f6e29a82b91ab230d43d953bd85d2100421c536588f61cca9a6c8430832479a7b0c83f1ec235fa82ac1fb10ea0ddc1e6843b20aa))) (q (q (ReplayFast.packedGroup 6 0x20bca5284950aca27a43a188230a9636a43654083818e356c91581b9271620bc2a994bb296248cc5c88b030f1e0b944f48823263e18d441b87ef03c6020c33e8ff08fdf2c0c91581b9271620bc2a994bb29620b944f48823263e18d441b83a710d64c1499282f1291d078e581922b03724e2c4178553297652c417289e910464c7c31a88370f1e031c6ad923317221fbc0f186cc8fdf20bc2a994bb037252c4915938b05ca27a4a718823263e1a0441294c11e2653a2172cb030f1e285c91580c71ab62e44a7194a52246330464e8dc51f46370c16384911ed23264789926a8373154ca5d922b018e356c41784bb037227a43f78cd90eba2c0c4eb8a17258a27f46e28fa30cfe1a2c17282d51f360b1c1618bff1ce21e027cdd4e32982345c3258f9a85cb154ca5d882f037227a49158cd90eba2c0c6e2868b13fa031c3f794b529c60b94685934322f64d849928e031f4a52fa69ac0e502c1342e2f5804f2746342c0f78e511bc6006266cc1b9105e27a425d8553297648ac0638d5b1722538c91989fd19b22c0c50b878f1b8a33047d18c9d0d160b1c7b48c291e26247448285bd066f0cdc4044cd98aa652ec41781b913d248ac4fe84bb1722538c3c38793143e33640de8b470c96065441b4cd99d9227f466c868b168e345c32589272475336669f8cd88fdf06e441789e90976154ca5d922b018e356c5c894e3297a1fbc69f9241127a333470f94c1224606f43c98cd99a6a1b423f7c553105e06e44f494bd24561d746e28b028373154ca5d80c71ab62e44a71882f10464c7c0dc94b5017319ec31a80b883731e1443581b91fd90e3e954886b2456031c6ad90cf003221743da8743091a17640e686c6837306e49548553297620bc411931f0c6a21ac2ba90cf003221743f78c591082315a0dcc553297620bc411931f0c6a06e42b1838e8c271f6c3fc438f8cf21b2a0dcc86b0f0a3fb205cc8370552162c2e394450d9a49944048623037202e464a838f21bd154e3c291ef05e2154c33c94b1105e33644f4884d07c221243da887f0f0a44cc2be86e324b210dc21c934306aa0dac309932499b319e4915882f10461a9c98f8cd92969154e43f922b018e356c3c2882f0aa6208c954931f299652c49c582f1202e006486781f3221621741d387b5106e25c45c4862f29665234a5a54cb8f0a47be43f82f11b7145d63c78dc51f463da464e4c7fa08a3fda2a9d17523de07e40f982f1105e27a42a9887f0d8248ac0638d5b1722538c63f857d0afe15dc03b92592962014400c829d26864ea415f92330a36532c58194cd074e0ed421994b706d6529c99254cd905e0bc43c282cf04ea09e4110836b1fa64c92a65c7871b8a1edc7d18c9d142e2e240e48f690d3638063208e00a457031ca694c7f85e221fc63f51ef85e221fc3c2882f22ea10dc21c8bc306aa0dac9a193250c263fb2797c62f106d184e2a982d5074e0bcc667882f13d21b045c894e30afa41dca7483e70c2620dc7e9831b1e5e0a9c0cd91eea2eb0f8441789e910fe1e1442dd32d1095154e43f885b2966154c8e58f2b05de18bc42092468aa71e14063887f03f6154a42dc1fb10fe031c3c291750aa73fb449a90090aa60b7442d87e4a2eb07ec098887f018e1e14417922b0166208c4f4917500ea0bbc43387f924e21ed416e94e929262cd49925175826202cc411882f13d252c406393a9172245d437b86f50afa179c03b94b52782449c0c5858328a2328ca5b40b3a96220bc0638d5b17224c7c4b8863b0b0a25b440485a1033202cc186846901b62c0c50b88bd27b9472e8228f2aa157176c6d885d0a02f15dc904456786ea0bc41ff8ea318fa06141a581f32155031e41780c704ef53449c040c7a3c6031ca5d882f0ace1f4c4f487b504ee4c944179017263e2cd4a7540c7905e159c3e989e9018e09dc99281f310fe1ed40db94e30f0a20bc59a8849109653a433c83ed22621bdc400862f05de20dc822917529664c7c4b6869303325302898c1f310fe1fbc2be8b1e8acf1e142b38fd129751ab635694cc8acf1e14417856713d221ac8044567905e532c98f86c10ace20aca724567818e025c4178277264a1e141ad82f105aa1fec0f781130a9a1604a58852d0ace472c89894b50d6650cc0ef8d2102fd532e4178277264a405e33f86351a7e39fca6d40c78f0a20bc4c48f51018e27a4a65801929ce52d42b394b10aea405aa73d4cb17ba0062a65c9890f0a3d44a5d882f018e27a4a73931f05d21fec2b18068818f21ac06394caa9cf1e147a88277104620aca7494e7296a53c64c4875109660f72a72c82f04ee4c94a7482fb07ce52ec39b8fa529c953be3fd94ed8aea0062a73c82f13d252ec5e29324a9b7538c6fd94da9f5316142348fa8a9cb2fec42694e30d1653040298f1329ce5392a75c82b29d32a4ca73c787151d53964ef8c76a9c71e443c68b02a9c30d243ad54df8d4a1aa400c427784ee2222a6dc93d298109de8f1898904ee52d409290c884ef20bc3e989e90b7626243da94df0976536c3c3884b07c22aa412b90d3216a0dac028827698971f5462554dfa9621e14168836b23c50b4612b84131b262f5c0ec801913120b449a3937f09ae1feaa6ec0511751536e42583e11e462a92a6cc35527fd535e3c3879113be287c4cb808915254ea69c593a8a02f0bc480b520990d6) (ReplayFast.packedGroup 6 0x372c4b885f115a9205640a835529e920ee41d8b7718f520ee63d83ad13622a8c43d93551a9e2e5c41d93d693633eb43c28b9d19ce2e741d688370c5e3eb43c28c7b05ea353c18f80cb250e0d545ec89b1060a16dc2d984830bf253e49728a9f26ea1a146e28aa6a9f321eca7bc2f123214a1e5ce83ad05ea0c7c014870f106e3eb42918e03175a2dac7f38ecf07ce4a1c4138aa906de29ea943caa106de29ca5cec3ad106e3eb42918e0316d60bd40dc8767250e2a944c7887b1fce3b3c1f38b9d14ed4a1e7d681b90ece0eb441b85231c062eb463d8b6b1eda4bfc4c38aa11152225c43d88ef117e4d542cb83ad05ea353c18f917906ae4a1a97ec08102e131ee5d9882f060a0e2497e8a9d075a0bd443c881125ee0d5463d8a34a50f2e5c5394f2d910a1cb26d9c3551b652dae4ff8b6b140e3cb4511928716e24d561108d4707020bc42fc85f526a94a1e43d8b971a8e27dc2fc835713dd3cb61d682f51e5a032c02b805300f601f402a8079250e4d3c18f8223134e257c7d68837196206e438a8809104e283c30b8e5b11d646da796c05700a601ec03e805500f24a1c9a783ad05ea53dc5078bad14263cb41ac835d13ee27fc4f78e5d1416162c40486fd0dfe286c4dc8a1e9e5b0eb4a7b8a0f175a284c02b805300f601f402a8079250e4d3c5b58a0705ea2dc4a7c88090b163cb450554f98e2a3eb2a7bd28725ff3eb441381b8a50f2dac50383ad05ea4bfc6008fad106e1e143179287142651a470c85b30142028c1ae89ef0bc2282c34286d0a8d3032c673831ea50f0eb497f88370c5e3eb43c28b6b140e283ca7a835d13de17cca02928728d23ca2a7acfad0f0a3862796cf2d1f014bfe7d687850d7218d45098e1906b20d744fb89ff13de0bc443f949312820fea70ccb7119cf08843974b6b8d72191431d8a13141e2dac5118ce713de38644ff4ce78b2e03dc97f937513ed2dae31d8a0f0c8a284c1d682f5199e27bc67385830b36282c18d8b6b06b227da673c2f5075a18ec7d68785101253d4068831f04421c5450b8ce70e6953d617a88091f5a01ec03c805329ea232c4758171042a4652a7ac2f51012269c4af8055075a236ca758d4f06b227fc4fb94f511161c24a7954f58e0e53ce8638a1aa9d71c5479954e9890217bc2da54e79046273a222c44308895396290851f1071538e3208836a9b70ba443f81fb282610e403290c4a9af11d481885b48117116404554d380a2247aa68c30d251153360659290a9831c0ca5fc301101152f646e8228a977095c1394dcb9b9620dc58e54b7832a06640a451758f1a45d2a5ac2b7035e01daa59caed0c762b3a2bcc57908fe139a9fbcf4527ed52362be948ca96307cc58f548d8cc63dba082c10502022cbaa22c1cf083e07faa04c7e121691ade35b8d44a68712346f747ed8fda1c9298fc0ef0b714bfe1d68a04a5d70fec8ee8018a4d72894588523b8132093489a522b87663c347b851e3823a0b947298c970d4a00625f4c32b047a2fa419449ab8cf61a144d5517981ba002497f50df892e2a6a85dc23b06593fc68188a0d23253e6e03b90450de214ac2d84f8d8fb61aaa755c2dd22f1205e40b92ea9ce307cc00c4cf78fa62f1c3a88265228a1cc266cc81914fd205e412881699a3297c604cacd0312290a5c8c2fb1af5263631d898c90cb28f406b8ac6902f21942f885ff102d244e0dc8d6e902f20441aa826d1766338486847ef9bf61d92348c8790be2205a2e3c58b0d2204142e345658c76244a2a9c37b1f19058602794090afe17f445b84e708a2038c90c8160871f128c85d43798d4a4362172c6a919ed0b563a482c90e8509de1b38f7e83c701cc2be85311edd030ea1b8385018506e68f180b3905e09dc041c82f0aa652ec0dc808305aa078c33c82e50f6a0de4411886b263e02cc42e863529660fe441b94e9074e0eb4892934286f3078c172854b01060b5491581b9105e154ca5d94b1018e538c4f492c51d921a2ca60864b1c063c4c41b934329d206648f28e7b29650b960f1867901060b540638d5b245606e49c5882f0aa652eca58923329c62e243a28743296a123424a837913d20b94764868b10961e1c3c994c129ae287c7018f13193224149a188d91f4e479467494b286f30b5441180b3296617842e841e381060b5491581b92716031c6ad81e3104615941c780b30f0e1ed43ed94b319a21d0c4aa85e106f1078e91581b9271620bca5880c71ab627a4a52922b03724e2c4178553297652c469f89e905ca031c6ad92331722078ca5b438f905e154ca5d8785104621ac98f86350d96158c0f2c2f10ff9078e04182d5245606e44178553297652c44268dfb07c207149928d8b06da38f4a5a4083818e356c91581b9271620bc2a994bb296248cc5c880830f0e078c1c789e903ca34fc42694b729ae3aac4158da883cb48ac0dc938b105e154ca5d94b101060e3c4f48ec90f0e078c50f80c71ab648cc5c887850d1652dc32581e51e2620dc36981990ac61fbc3da87c48fdf48cc3a1884b09823024482438f8aa606e4a58922b271652ec41780830f0e078c3c980c71ab62e44a71882310d64c7c6d480b9106e52d41d385650cf21a0441294e924a63c4c1c793510fb221741f083ff264a0d6c1238dfe8acb154ca5d88231b5220dc1d386cd03c22094a0a925283c752ec91580c71ab6)) (q (ReplayFast.packedGroup 6 0x4aa436f92a9081905ae0d183ad013a1e1441c862f1076208c422882f1b5e1a9ca2f92a902d610363ec8e71002505ae411882f075a02743c2883928be20ec42281a31b5e1a9c31788691f8e20841f0816b219e2fcc2bb86170dee29cc56381fb140a4daa0d1c2f5013a136c404883b075a1e1441c81a30c5e208c417885928be2694882840d104252cc37f899b186a265c434885d21f62cbe2bb9366934b1c1437e94b30f32266e565863b15d1216617a809d10120e2441d83ad0f0a20e40d1862f10d221644d2899b25521b7e42e840307fe1b7a4cdc8690d561b7636e82e90ffd1b7635584010a5e1fd436e86e31335269655387050dfa2aa43cc8aa4933721a49f180771fbe16ca42cc83b10b2265e64d86aa90b320ec1c482f5013a0eb43c288390346136c206862f10d22174410816b00364aa436f416b87c22fcc0c8882307fe2a844bb8aa90c7e05aa36fc0190aee1bdc20784210ffd103643480950d5a0614206801a89b70bd42fc883b075a1e1441c81a30c5e21a44118b6b13c6266c57789a50c7e190413186df09b602540c283e1104248445f98b13050609fc0b68e4f16811b7e5868859162620243cc86fd1609136e41185f915de20ec43483dd013214e40c2882107c22c4c908827f1b51098e43486a71f8e176c5e78ff716ca17442d881d90aee4d9c61f41a38c5e21a43e687d30fb21f6c3f486ab00321bdc0f68c3510dd027641d88230bf20bd4182899704c61f4c04e8b0d10b22e1c4118aef0fb21f6c00c86ab0fa621a42c28ad1179e176c0e6811b0df215fc855409d84c61f643ed80190fa6265c41d882305ea02747558403154e136c5c38bcf0bf5027613187d90fb600643e989970ece20ec41182f50dbe02740d184db0036176c17241a390761f6c35587d9003220540f98b75034520562f38d60834720ec3ed86ab0fb21f4c3da8823075a0c14855936b06ba36f45b8886501ae088439781b90346185441c46df84c61f643ed80190fa6265c3b3883b10d20eb417a8b8710de2a9c0f9872f0442353c1aa8bae813b098c3e98997104617ec36f883b0fb21f6c00c81b7104621145b583ad05ea02745df83591e92205204ec83b0f6a208c04e91ef165d02763b3858b01392cbe6d98ad6902b36bc3da876706b20c6c06580b5102a4874597858b1b672ad45afc76111412cbe4e589831006487455987610e8637449828d96813b20ec3ed88451b5e200c35587b510d20eb45908a3b06ba36f45b880cb0442205490e8ab30ec21d14120809c902b16cc317872f05a706e441c4263932e20ec4348823108a0eb417a826305a620540c28fc7165e2e1c6d78db30bf52cbe7518aa690b32d7c5774815907621a441182f507fe102c2068859003215dc55088151d0a35ac2ed84db954e136c5c34815954e205454f43d993c6266c59742d39112098a0b5cb6b07c20ffc205840d24222fcc00c828104fe05ac29c8b45137e2cb2131c26307b220ec3538fc710d217e4417830507121fe45ee82d300321ab40ec8fe1179e174c2f390d087b3265c41d82631f8e0f84908827f05062fcc41185f916d60eb417a83d913c6266c5778a7d161a393c0b5816d1c4e40bc3c6817c87b320ec1318fc70d4e006c954840326c60bc480b4263932e1d9c2fc82f507b22e1c131886f1c322c32131c99705ea0f6440486ff107621a45e387f92012098c3978aa487b321146d7883b075a0bd46d983d88dbf2b742c58aea87b321146d7883b10d217e41d6882f05ea0c141c483d91fc22dc418d822101961b7c42e83e124222fcc13e816722fe16cc2db93cd0ffa0af42be86ef238d4f3617382ed081e073ca0391c6a2ff41147b2c2ed05791b7e4228daf10d21aac36f85b30dae3d9482246df85ce1b7a6d9c86927061aac8bf86d70dba1b8c2d98db327794e0e434885d219e405c2bb82ef0842411437b4e1994f20d6470c4997932e208455449979076208c2fc8b6b075a0bd49e6882103722bb44ef899716064e0c41c8b710c7e190411288a5250e21bc9ebc6ad1ea14f3641d85f9075a1cbc1108d4f10424e0e4348b1327060d740fd8a44a7072c4c1ac835d14f629141ff8934a30f12042db4da98bf2266c4f18b6b24222fcc1408169287d2d7e570881516192c861b683ff255221743ec918694232e1c58649d185e20dac13d483b9076208c2fc83ad105e3eb441b878513a237945908b5f15ce3864411835906ba29cc9e68a3d05e20ffc8048941252a1f6c5084b5f904617e41d688371bca20bc17a8bad27ae0d541ac835d14ea2a8c51f8b5f07fe38f457b93830b162e1c6d453d7875a2eb44c589d3106e19047d6852316d60bd45b882a7114a4d5694389b1101142e6727877121714a1e30b8e5b04124652590c3ad16422eb44358aa29643208c4358ae7075a2c826d4c8211b5142e6713839e90771c3c41d4dcb8a9e50e240ac58b170d17e640a85f9107720ec7d649b1854e42e4a75483b904206e22fcc5f91046205641d90488bff120c8c845f98bf20eb441d88150bfe2f8455045f9875a20ec40a85ff102e26c441782f50d7234bc31a85df0bf229d456c8a3f0b160d5c4048b710442372c57b870511c636a26e5c35716e2088408388150bea177c398847b1c6e2e7612080a68bff20bc5798dcb0be217942ff8ad50c764c5a4d8c81510760eb4417949715e6) (ReplayFast.packedGroup 6 0x46dc05f8171010207042064005800a01fc00389d304522eb465893e0911f03740158fad075a20dc29182a716d6225c4668c9502d60bd4360887f03f626c4404893507c248445f98209017e185c49b817100fe398a42cd4691e51136e153802b19621c548db880911de163c2c6889282d70eb40b584db117621645d689d30dbd21661d6882f106e34bc2cb8fad0a460374153802b16d60bd451e8ae706ba37dc7ac8897114a216446688db1962223a45dcfad0f0a0374110872f25fd223e1148df927a121667d683ad106e148c06e82a700562dac17a835d1bee225c45489371fce23344778223236e37e40b844db8bf220bc0b58fad075a20dc29180dd054e1e14015822116d60bd46f28afb0c1a3b8c7018ad1115223bc4d882f11012136c53e836b04f601447538b052702088c6588859236d136e06e802b1f5a0eb441b8523054e2dac44b88cd0bf20c141c48d91017e05c48ac89d4859b0daca5d416b8bf205ac52384db105e0c141c482cd14fa0d5c44742cd90fe0dac166488f82d617e452383ad05ea0c6c06b8f591bee278c26d86c101ba00ac5b58a7d1b220f9c9088209053e223c41c88bb114a24dc46d888b0c2e08a4380880891770eb417a8b6b0bf2037426d816b148e37dc7ac831b01ae2b4453e8d9107ce4844104829f111e20e431780cb0a2218fc45d88cb00d605c245dc9e30056236c4458229087a1c3c823488f85e2278c43f82210f0a40248f7805104ea341c0db87710f221cbc58247718056225c45289b1119a222c404859102e105ae26d83ad105e0e2441b87711da205aa3b8c87f060a0d5416691a282d70bd45b580dd00560eb441b8fad0a4626c440482a7115223bc360831b0b3624dc36f8617000e271c0b591b68dbf03747d682a7075a20dc291802b16d619042fd88a489b721fc7d6878507b30bc44a0431f83f604dca0942cd85e20fec21c84db03e647bc00c821580a24d1a09bc57712821ffc5ae80650025037617a83ad063e00a46a78b6b1f5a20dc291819b026e1c3c10a80dd112e3f9c46688bf059a0d74404877107320e7c0e080b10dbe05c2166cb6b075a20dc7d6852305ea0c7c01481370e1e066c06e8fe7042a02742fc8b1b07b229f440483e705990f6617a85f9042a2dac1d688371f5a148c18f8029026e1c3c0cd80dd1fce284439b87851a9e0d5455583d9148e035c5688a1d187253721ecc13106620eb441b8fad0a460bd418f802903362dac06e8b4511ea0d846a742cd8ee2484206ec2f5075a0c7c41b819b1f5a353c04e85f905463b3c1cf81c10162037431d935302e2232c47b82cd16360f9c1b042cd85ea0eb418f883703363eb4151839f01623b3c0e080dd0c7605c409d93530c8a165c1f0878f1a9e02745b5882f06b2059c1668a45104e5182166c59707c220bc1668707155e517c55489bf240a26e47668a9f1d2e2a9a166c6450b2e0f844178aff15f2274c4dc8ecd234a417c74b91ae82cf0d6444740dd85ea0eb418f8fad05460e7c05881671d9e07041f0878f026e20dc0cd87850196353c41783d906b20d7406e88b9118e05c43068bad059a223e53a8a6b2942468a166c2cd14722a74697870785e21b7643f9492859b0e24397872d046211ec0649219008628fc5228a350fa221fc16643d985ea0eb418f8fad05460e7c0588ecf106e066c6a7809d0bf22c6c56883e707b2037445d88f506c10f667d68785026e17e43c78b1318720bd4767809d16362aac1f38a7d07d20eb418f82a3073e02c40b381c1042a032c6a7835516d604c402889d1137208c43969347161a11ec40487090e0e0f6406485390086006210ac13705ea0eb418f883703363eb46a7809d0bf22dac2cd80b5042a1e3c1518ecf073e070430b8171119622f406e835d1e9a2c4a10ac0b50b361c3c0cd862f0a461e14065802906aa225c7f388bf0ece0374098835d06ae2b4453e8aab05e216dc2d9847b0906120402890c7268e09ec4338239046221fc03b8de50c1205e407c80c8826f0bd41d6831f106e066c3178fad0a46032c0148d4f013a17e45b581b9042a166c05a86dd01ba0d741ab813713c62c6c5828ad114fa3db44dc8b0d10b20e6c716888f0c1a37947c08eb6911f27f449b48598c2e3d3236ec3ad106e3eb4291809d16d60bd445c88bf118e225c7b682a31d9e2c241cf83eb0c2e05c210ac2f5075a0c7c41b819b1f5a148c0148d4f0bf22dac404821506ba03344f18b051f26493210ac2f510123eb40dc8767075a0c7c41b819b0a4600a46a7809d0bf22dac18286dd160a275c5848fe722f60a8c76789b9073e2c0405887090e0e223c44988cd117e23bc10a86df92e2037236ec3ad106e066c7d6852300522dac17a8f6d1ed6225c45488cd117e23bc8bc91b70c76407c1d688371f5a0bd42cd80d1101205c40e086dc842b0fa41f58215278d1b769088bf325fa08522fdc3ad106e19047d6852316d60bd49aa440d9e6a48420d1cff3030905ae7d685970f1e0eb465888370a461b045b582f517322dc4768893727ba236c0b58007045105ae2918b6b075a0bd40b59287101105ae386878f2171027641d8823075a02743c288390c5e068c0b5840d0bf6098e43482630bb61fa45b2440d82d60eb404e8785107218bc41d8869081a1aac3ed86dc89b710cc88193b4881b0eb404e8785107218bc41d88690712)))) (q (q (q (ReplayFast.packedGroup 6 0x2e745138a1300fa01ec03c805700a601545d78635141e416c9a7875d204e300e4138a1e975f28449328a12973b0bc428983cd10ea01bc21d83fd218526c65158a1114260bc41aa89b113ee2e74513899b079a511c43a806f046e2cf41fd90910ae220025cec0451406300c0398baf173a0f842d390b524bd300e0498a0717e7191493249b19456284450989b113f60114501835506620f9c5f9908d1806289c5ce8763175e285c11d921698070bc443a806f087645840fa81ef0b02006459e90c497e728ac5088a13136227ec1f38331008a280c178835500e62ebc5ce8a27079a21d43d58433087649fc8b081ef0a5a2f068628018975f1d8c50b8c350d892e7605080a31e7e2fe436984591416191485b8a0693630114501807d00f601e402b805300aa2e948f2934f1362281a508c355142227dc1ac835b13e627bc4ff81fb05e221fca5085fb07c242342be8b6514562e7460e86f6973b14d4688884a96cb15f443f93bd08061aac00c86f70a6a4822508c355142227bc1ae89f30f4327fc3d0887f0ace2e745158a2716ca02ce43f82f110960f845e1821d086607cc1d387d1106a30c40594b6590fe159c5158b9d144e0bc43d0884b07c20874219857d074e4cd43fe47a18f6a0bc47f28a0300a21e843b08c7114351e863da8fe514062d94515809f00fa01ec03c805700a6028c02a8f3f099a116424685c3196a497c3db8a1f0f424d3c2348a070bb631040494b9d90fe0bc44cd83cd046e32fc5bacd7f03f22cf494b4b6590da0ffc093818494230d544ff817185e221fc0b84161934a05845088b41a0b6285a508ca07140626c63b184691e7d269607889f9046e426a4cdc3cd2255265e07e93a6925711d42d848f793f620ac50747dd8fba284a465c107028d231e3cc8ee511771f2c41387830a4e40fc40547dda4ca18d44138a0e8eb71d6c3ee834e9133027c05184cc911f2c748a18c268a7b14f4366485983e61bb436fc7d1226517ee1bb941289b70dd4601440d80ee41145fe4381870221ec1788bc119c209ec10c934486c3125c0838357014e22647ae9035097e4a9213ec4b90e0d00ce61a87a92389001e04e8361000e00cc557400789b602741b080dd00562dac1d682f515fe2eb47d68837054e148c44b89b1119a20242068007001208248dc4033813a0d8417885f916360c1443f803306aa0d748a68a4b02e31c1c18f83fa806702741b080dd04420eb417a831b019600cc58481711496035c56a827d0b660f8e3338b6284fb02741b083ad05ea0c6c0b88a4b01ae2b5406e82210bf22c6c36f805113a22a0417882750482176c7878ae482e302741b08033075a037411085f916360bd418d86df1586032c43f82f109b600ac5b581fb06fe528418f827307c2285490881d904120a7c0af82290be6179c46e8ad51b5e34ec4544033813a0d8406e822105ea21fc178803314960dfca50831f04e60f841fd8241067e2a02019c2f516d617e404e80dd06c2136c11183ad063609f4058822504422c6c36f8ac310fe0bc44f5802b0262035c0288ad504f609d41b582411502029c19f85fb02060f8c57281710bb6216441c81f30d5200ca36fc0cb05e247bc7f287851a3220e4525862f01ae2b54a7485ef161216e48cb845913120af68338b1084fb0eb417a831b019602741b085f9163603745b5839b232a0f8413e8209058652845258f5901ae2b5436f81f3057a47bc7f294e90bde1e144c48b0910722c443179067084b11642dc42bd83f207cc1f094a105e200ac1108ac300a209ec13a836b084a2a041f285fb15ca176c42c8b09209e30d415e4859848227ac3b180a701fa2164588825104aa42cc2ea48599b2e301a36fc31b2942292c06b8ad5019621fc1788439086e0dac540877105e2088436f85fb15c91dc68f780650db91b7e2ed86df23de01947f546df90fe0bc40288f810c5e199c032883920121ed436f8b6316111b7e58d870f194249ac0dc46dd8bde3faa2fdca4b020e08840288b9d04e9136e04e83610bf22c6c1d682f5060a20dc78981911da22bfc1cd835d155e45341f0870714950d861b0901f0bf50d861b083ad0bf201fc41b8fad0f0a037417a85fb0c9606447688641073646541aa835d1fc22a841f08209146a2a744df8aa30be638f454f84db10b22a922fdc07f1f5a0eb441b852301ba0a9c0158b6b05ea225c4d888cd101210341f589bf0dbe001c00493d0881b0eb441b80dd24222fcc1048617000d0d862fc807f15550b3632a8f2a82e31e443b8416b8be6179c8f4407f800a05ac06e83ad106e01fc0b8921104123eb41d688370a460374153802b16d622942fc89e305ea26c42fd8007101105c606e802b1f5a0eb441b8523054e2dac0b5800500fe225c47c88bf02620bd41f389b106c20c6c404859b250101fe2fc83ad105e0bd418283890316192c0c88ed115f60e6c1aa887f03f60f84953400582d6037411083ad05ea3eb441b8785054e148c002864b03223b441cd919506aa0f8410482f102ce1b744e98e3d04f634641668ad900922adc9d684db15ea08a439a88dd08b224ac4c840059f5a0eb441b852301ba0a9c0158b6b05ea225c45288a9119a236c477888f1362202400286df000e00241048399073e0fac0b8400781ba3eb415383ad106e148c5b5802b115223bc45288db112e233417a82291962) (ReplayFast.packedGroup 6 0x28c2ed8149028e032c07e8bcf0baa237c2e98a2b091a12cc35483e7099200644fd845905c216e247bce19142e1d5c0a4848d01ae132487489f291bf2f3c2e98c1d1455232e2bb80188fbb198c79e46db80b6280c03c807b00aa01f40298057196a1d843ee83e10db627fa3eec00513ee226450987dd145620944fd82fb1172282c353805b14061d84051809f136213342468d3906811f7602d8a030ec222e444c8a1300fa01ec03c805700a601544ff887f0db60f847d18a1f183a212c3da90090f321f749a746db80b626c479f84591406028c04f84cd091a22e45058899142600144fb80a129420bc443f89ef00a2052413a8279019608841ba89f31fa6035c1d38a07086e176c2e886db0b7122e602d8a031132284c04f80a301be27bc45c84cd0ec2286c0b0c753178e1ed4515884b07c2058245cc48d092e1d5c50d48999236016c501800513ee027c0518e1f11321234266876114361d4c5e387b514562cd433f88f69133016c5018e1f0cf2028c05086d30c5e01f403d807900ae014c02a8757196a1d8479f84591132281c3188645141e20745134899941626c404f80a10ba2178436fc6df0b6d1f76505805b140626c404f80a101461d8c70c84cd140e12342e885e1132e176202dc05b14361f74509891b16e6282a3eec05b14362f1c51589b1013e02843ee87b513fe15e44f7884901be051c33c8a0b01fa502a3eecfe513fd09f62bf8d690d563f948f782f10fb200640f9910b00ca1bda02dc9ff00b627ec13e857913de016c4fd87371362027c05087dd13e648942bc89ef0142028c44c8a130da21b4c06f86790c8a282c76a8a0691333f942bf87b513de26c404f80a101be052450580d70bc62fac4128a0714560e3c424867928a91f76178805b13f601f403d807900ae014c02a8ba506ea4d3c139875d04422db43c2808323de1f7202dc00513ee02840518899144e016c43f886b142628ac36883e70cfe3e8c6018a0e80b70bc400289f700fa01ec03c805700a6015400389f306ea016c139934f04421d745b68785010640243da87cd166a28aa44cc00513ee01f403d807900ae014c02a881b10324d4451587b7166922368f7948b0f431eac5dd460181fa1c722bcc37f0c0109f640f8a2682c352844ff40df800a27dc4d8809f0142232a002c9ff000a282c06f891b1425037e0b080df13e626c404f80a104fa27bc2bc81490196035ca748a068af30014505836b140601442bc8a1b0ae7095c5d4427d800a282c0b08573140615e413e8a1a8af31d8424b88988ae707ec1b585fd13ba013c6cc930d023215e403b81af0362504400c85731bc6513a002c36b01be27cc4d8809f014200145138b6b13f622345d08996800b00146508a12800b0dac3d08a27000a26c404f80a1069a417c4cb400581be27cc1f983ff13f6001451547a180f201ec02a807d00a6015c0b0836b12fa32d406f89f3103a206c507881f26a227ec38282f50f422d9c50347a19362027c05085db1922478c36fc0cb029227ba209c2571e46104c1fd416180aa015c03c807b00fa014c9a787a11456058450980df13e626c404f80a10dbe0fcc4fd8007144e22e450d90c901fa051c4f7811d14163e0c63848b981be27cc1f989fb000e289c43b836b0e6e1d7417888b90f562cf45dd8d9491730fec2bb82f107fa47bc89991e71406497c5ac8e190ba2176c50346df86d6037c4f988b9144e21fc36f48b986d601bc5dd857d0f563fba36fc00513f60bc42198439074e41dc0f988350afa1e1436f81b88f43037c4f98825103227ec0038a2682c305846d4443f8ab60fea0b0c36b01be27cc4d8809f014205844f78b6b13f626740a341618142028c5d78a2b0da249946208645140d037e04f807d00f601e402b8053014601541b280df13fe0114501843f099e11640b0934f1c32281c7bf80f10b6e0e9c1e6862f106e289a0b0c36501be058450989ff047646fc8b4899b074e281c9518a26887f037c4ff804514061d84a7940df86ca2d044f78305066226c404f80790142014c21f8a031b6638642dd8149028e037c0579043022110fe4f78365066226c404f807d00f601e402b80a100a6015425d87a111be32d43ae88b9141605240a380af087d237e12b90b5215e07642098a1091730c144d8809f00f6015c05080530eba1bf40a480df019622e445f832b11be2444110872508da003424c8249180d1e863d08a1313de26c404f807d00f601e402b80a100a601540a48147019e03f48578cb50eba10fc505891b9c3e19ec3428c00887f01e403d805500fa014c02b80fd215e32d41828331134e257c2dd8111176e2304462824111b23a4448d8c07093a003421f82270e49386604f80a308d21d8c26747a186ca1e826f2c36520b536ce4f789b1013e02846d99225215d36ce501807d00f601e402b805300aa32d43b0925e9423006485283fb13fd26c64ff8a11142626c46d4ca271943328470f4d1198da4642650c819145619fc638c81d141d26c64d889f306b227dc1ae89ef1422284c1aa8baf145631c43428c411416281c5d086450d7227ea638ca112361310633c86851de52ebe178884510d6523c6008b9d874e2eb24d8c9b1108a30045088a131032289c31a8bae93630bc41aa89b113de0d6c4fb8b9d1436095c1b48c6f082601425cec355142226c44f7835b13ee)) (q (ReplayFast.packedGroup 6 0xf401d8513136e0d0c17d897c867326fc1e6912500af26fc03f89db0dbe257c4e989d700ae27ac4e3803d00760ce49e089c31f42277c82889e7218e26dc7a0897d903e26ea36fc9c700fe276c36f93c106d625f24afc9d7138e01fc4ed83392782270c5998fe50d52262248dc2f129110ce603e89e3007200fc19c46df8076015c4f5803d136e3d044dd86df174a2442409c07f13b601f44f184b9136e0d644d9880d8476521a25cc257111212e486989888dbf015c4f5807d13c600f401d8f4106b226ec5d289b28db70bbc6bf43739312428202bc05713a60dcc4d989c7103220944f38ee31375015e4e386df13960dcc4d9807f13b601f44f18057135e0d7436d40578bce015c3f18ff28db700e401d8f3086e71b7c4e5807f13b63f144e386db1046273c2c289c306e6168236dc8230db6273a36fc9c70b764f0236dc63b0dbd0dce22c84691646275a19cc7631d2501f619c89d300fa08044e5433996ee01f49e089c6840300ec01f85cb1aaa1a14a7389ea80fb26fc48d8c0d067201441008ce100f90ce648d85ed10250806100891b101d08061008355007200ec2ef85ed101a1b6c4e34201840201fc4ed8bd91dda26bc4e380d7067200e401d835702890ce61b989b684034bcc4d9407f8672272c100807f1796271c01c803b1022203c1aa85ed0db726bc6708f31136508064f18339139608044f5895f135e26fc36d89b1136e00f401d89ee93630db41ff8e3c8db70ce44e5807f1042277c38286db136e0d644d98045133a4e2c91946db823a1b6c590495f93c626fc03f820113d6257c01e803b136226dc4f7c82502ca26ea4eec6b5240d26c610089eb07fe01fc4af803900760dac1788dbb0871257e098835b06ba26dc4d989bf0ace42a236dcc9712a9080636d8201136e00f401f895f06b226cc4df8045133a275c9c58c0692bf00fc01e8d7713ae08044db803b014e257c4d9474b8d4a4382100c20113861d8403f803d007200fc2668bff180e1d2c2b189df13ae1ed43cc87f684030ce44e586db023a08044ee89be934f0dc45f642018db60ce44e585eb1652129c1b8905f07f6080236dc9af0db626cc1ae803d007200ec01f8d7713ae2ffc0a289df01ae1e644e38c3913863b943b0932092bf26744df46db807a00fc4df899d0db501fe4af803d007e01fc60389d680ff26fc03f89b3133b0dd418b899784760f2c5b1495f937e01fc4d9891b13c61d843ae89c313ae23de11d8375062e42343d3861880ff01fc47b89ea80ff26fc01e803f10ea279c03f89bb17fe20a44ef491b90f626fa488c94b136523de43589be91733a9c11c8d808dbf20644f343398672273c1c0c58b1e390ce619c838113c600ec01f88b913861b7c61589c6917300f401d803f0ec21d2440188c88dbf0e044f1803d007e3c5c36dcd7713ad0e0639b833916ee03da19cc82313d6274c342803b007e172a170c0051cf20424a28884d127a0ce479342cf9c12296a06fcd570143153c3ff409f966a32a4424407d9bd20e0203dc27904f6094483040798e6211445b0405792aa432a02acbb31545014e3268e10804f00140138f05009900160028a23176627fa002c2cf1426015402b807900f601f402980df269e00143ae8a1b0ec6280c4d8809f0142246c50584ab1c3e19e42e885d90bd6265a167c05500ae01e403d807d00a6037c9a780050eba286c3b18a03059e289c4ff82f110fe09f47f291ef14561ed44c4878503e6237a167c05500ae01e403d807d00a6037c9a7800510e61d8c501888d13fd001602a805700f201ec03e805301be4d3c4d8809f01420b3c9a886ff000a27fc178882b103e283c5139021037232c46a58a130e4232e41d3862f10fe491c22c86df140d016e43f84370ffe07cc465400580aa015c03c807b00fa014c06f934f26a21bfc02d8241000a27dc4d889fb05f602341a188091456300407e85850b16281c5058bcf1032284c8108a26859f26c402d8241000a27dc414882113f6023451540df93fe0b8402d800510fe22e451580df20120b3c3e9826104321cba06fc2e1117228ac36d8a070f5200cc82289ef04c6037c50548b985c21b6c503887f05e230c444c8a2700b6090400289f7136222e43c28c3503f220d41d3924b086e27cc1f0911091bf20d4643884a917321fc178805b000a27dc804894110021ed46839131166a27ea44cc7a5177632da36dc2e100b6090400289f71362027c05089ff05e221fc61886db011a27ec5d2907713e6491c99d89ee8db70b844ff887f05e230c45158c011032289c4b6897101960e9c87e924713e6035c4f742e193fe284c170886b1456016c120800513ee26c470f867f141e023445c42e185e2284c1708a270db622643c28bf3140e36d4507809313e6001c45cc82b13f5226650982f105c2289c36d891b1416016c4a09009059e20048c88d071132535473a8b9d141d226662c8c57211a41dc4f98b6b13f51b6e48d8a0b00b6090400289f713621e9c6f382cf100214ac39a82310476387c13089f30cf21d3c1798dd285c31e947f78c6d00b60bc44a090091a0e3fbc50991911776315c73a891b18b2282a0b0c57d1fdd028e2bb8b5d0de1016e02d89ef0db622640b08a1280b71b6c02d8a031362027c05080a305c223dc50342e180b6280c4ff86db1172282c44c8a13000a27dc4d8809f0142) (ReplayFast.packedGroup 6 0x12dc0108260851f00642028ed71c0e03a40d7828f0749381e7f88f39293212da6ecc1dd1c7d365e6cb84f291730f6c36147b18cde1ec445c4dd3914a39b26e5c22f22d936ee1bd90e29b67023c2d94da9813202549bb4d97924222a26cac4b11c6930ce078837b1865331e2418cc699ef337c43187d319ee372c3a842b180e24f541588b6292633efc3e98dd88817102c49842058bb60812399d4310e6535865ee89891caa006269ec5f70b71345e40f8a8a99c32b8c2ed8afc99b7294c7d68a84998f1e9c39a4cc3845e136a65dcb5d003132b61528ca1833a24da64ccb1314c20d6453d4c95837220ca135c15f04d60572643cb1b161244045884c77869e09048144c7584022022638c78f0f1a1b0a620cafb15c2446433d882315dd30ae314862513c618dc3b24c298806474c69e4c1da526174a19dc33b0b91300e44588a686470c94191827a9803220c3614bf388d22dbc39082a716a91a4645286c286c30df434842e1a0ee10ca01cc03905c10016002836097db00147f34541800a15025f5c039000a52b2030c039000a01822b2c039000a1592082c039000a04125f4c00522e900be01c8005005d1fbe01c80050fdd2ede002803920e51186002803908c1241601c800512092d1e0028039168d265601c8994975f00e4002928e973b00e40028d96931b00e4002898c96e300e400292be893f00e4002849e96d700e40028f8696c3001401c93f096b3001401c93fa808300140204b55800a46b25a8c039000a3f2a5a2c00527b92d060029108967f00149d94b3b807232ea596c0051cb128ae01c90ec8113001401c80888ca7001432949bd800a26f2513c00500724ac2511c0391f29287e01c8cda8d37001401c869a9437001401c920e942f001401c8cac9427001401c8c769423001401c907e941f001401c90fe941700e40028e26940f00e47c94903807200144814a038072001473549ff800a41c24fdc00520dd27de01c80051c5127ce01c905293df001401c8b3a93d700e40028e0693cf00e40028e1693c700e472d4901800a24024efc039000a2cfa4edc0051931275e0028cc693a700147b449cf80723a2a4e5c0391cc5271e00280391c5d270e01c8e90937f00e40028e829377001401c8e66936f00e40028ecc9367001401c8e2c926f001449b49af8072001475649ab8072330a22fc039000a117a4bec0391d8d257e01c80051c29252e01c80051d71224e01c8892910f00e44434911800a00e463a48b18072001471d488b8072222a441c039110522a601c80051659229e01c80051161229600280391a2d225e01c80051851204e01c8005114d021e01c8005010d1f1600288968ee300144544063800a018a3b2c00511491b7e0028b448d87001464a45eb800a00e43b245af800a2d522d5c00516a1133655189ab153d0e0623e853686973a741a540c78696031c419434b960e2b4c9cc93010e490ce63ed8fc685a30d3ca4d834a83c7078c2d84121a08a17bc09041e383c6121a166d2d3150508068d48a94836b467c588405783f617ac02b8fea828307bc08d815e81bb4a4c0af40b7800a00e417d8b3513aa0f9c71c8fa50daa152c70a8087017602dc47788091b220e841508e9a810707746b04047807224f469f804680ff0e641d0818f037d01f607891250792426a02bc57f1ef6536ca6f403d83f652e201dc09105a100e606e803b00720ce44e5803d13ce26fc03e89e300fe276c7d080828077015c03f89db007203744e58d450cf212ac01e89e70076274c6da89cf104653544f588490f6a4dfa06ec03b0402274a01dc03900ae17bc4df807f13b60bc443f857f1fca26240f987711cea1be201cc9bf00ae01fc4ed8039007602444d9403b807a279c4df807f13b600ec4df807f13b601f436f89e2807f07d4218403b800e26ec7db894a807326fc4e180dd036a274c43f807d13c6275c3b18057007200ec01f83811396133426585c90b96158c22c858b0cf2273c32a85b7059a1bdc06589af03c205021c0c9bf138603740da89d310fe015c03f89db0bb60e040f986a90dea1f742e985d1208a199c08d81d909620bbc21b84871e8a423450685b489931a94a57438180fe276c4e180dd036a274c7a889be836b275c01e89e7036a27ac4118821139e06e46da41b580fa278c3b18039007e13342b181b5007a279c03f89db0f6a1f2c42489df0d86352a06ec9c300fe276c01c803f0e5a116406e8989036a158c26441b58f8a26fa06ec38100ae1cb423d872f195e03744df8057046208e403b81eb0369037602b872f044232bc01e89e7137e423483b89b301ba26ea0dac0e902e606d21c0c0570e5a16bc2d588130e5e088401e89e7070226ec5b886c513650e0602b872d0b5e16ac409872f195e26fc412907713d6257c43f823913a641941c089ce902726fc02b807d13c60d545f489b306ba204c4d743818cfe01fc4ed884d07020f844e586c51b1a24424afc07f13b6015c3978221195e00f44f389bf12be3d4482281f305de4c9c21d8b1f13660d545b889ba92bf015c65794f7137d144e8c8884305de360219cc05728de272a01ec03d00fa278c4df807f13b6144c4d7833913661b7e1ac90c7136d144e03e89e300fe276c1ad835d136e49144d9403d807a26cc4a589bf00fe431c4ed403d807200ec19c89af007a032c0a2403d937e))) (q (q (ReplayFast.packedGroup 6 0x36f46fb831d076632ec110898708b2119439a876500c61e143cc888b124a2bb4104877b0efe15140364cbb9caa2bbc1ae8ac701ae20bc4c385a50b52201c2c385891b7a18bc697864d0c9e0c741d383b328be1d94445820701ae3954577835d063a08844c38ce715d212ec098805110fe27441788a73186209d419f8cbb07c215dc21b887903e6341a673c46919ce1692097c5770afa21fc92c908d1276073c0fc8a15025d339e73d864f17d532ee17880d7000e2a2c72a8aef10fe339c65d8ae908d226042d288311b7932ee178887f100230d40fc90fb163e49c465d4ce79caa2bbc1ae80d7130e39ec2d48e810b462ba4232845b1006201c6de8df7063a0ecc40087ff0eca1e143cc87b511162bb4104877a8ddb0bc451e835d10ca2b1c2bf8ab50aee15f443f8bbb1bd238a431786ed086e0fec53982f3156a2b1c73d8d0319ce2ba26f4c7850f361e94576887d15d1363e6ac87d10fed335e2f184ab19ae42b407c85d499a301ac017441990d2100420184190032108440bc7d90aee1ffa20cc3f915220ffc53c82fb0802100c00c85770fb2208c57586ab10d21bdc37c8419102e411433385db1e6e30d46ac8add1ab60a2220cc4010806006420c80652411205e200840300321f642bb88690d561bdc4a38b0f07f22a441ff8817161a24ec178924714be468c6684d4d85e63d7a684c239191f17bc8228ea4981b13149d1801897c303b45b1463989d218e43104bab86fe34225cbc3630afa15dc1fd821c907b2e5c41e887526592e5e43a87b505e20dfc93f8de71775251e8af8d7e92470bc492347f383f619942f987dd24e6422c2d9443588621fcc21a487d88d2521243cc87f05e24d6c80445f993fa1ef45854003902201544178aa3153a001484190490bf22a7c00180f525de015454e800328de420c8248c7b01e9000e02a8a9d0bea000a04dc649013517e602a8a9d000a17d4001881100aa2a740029083154e41245518055153a29ac7458977187a24f46fd88a508a62a94701922f0bd33db43614005800a17e4a4a4005800a20ac72a40059022015454e80050bbe2a7c54d8aa71f822a8a002cd4d0bd239540018055153a29ac4088aa31536241c51a8aa712ee21e40028a9e90f3412441580f48bd320446a6800320922a8c33f85e91b0920465bb877580aa2a72358ca6101ae291207bc88b1245015607b8e8700a917b600c86a51ad517960f8811902c50e1600c85770d4a47f207bc5e501ee0e146f480548bcb015435888790eea203c2f285ed104e39523bad2f700a91ac602a92f701ee165c35885ed1eb63952358cbab00a903de02a8bab01ee395402a887d25ee17b207bc05510fa165c415949501ee0e1440b904910f22e5c40886b10f6a363a358c7530ea2099403c45ed94a228d431d8c8f153d0e16974805580aa4cac1c24055870a2f8402a8775070a165c4178d4d104a17b41c1d2e521a101564a3838500aa0e0c54f4055928e0154358838507062a9a02ac055128e0e144118e551f820e14987838315351ac63588c0d128f3afc3ba894717c20e1266fd0cf10b930361c28cdf10c63032358c38510c61ac2761d4e10bb11dd6a4b838597660e12226c8491052404a1c2c3850b2e113472a937501ed11364bb8055209219142c2867f1d862134424893d1bf21884311854502da0e5445488090eea11344fb8709110d3b0e02a90490cfe16141c283310c8a2134424893d0c42188c0e0854512093596a12801897b7294c06b8a36870b165c02a83851caa20ac07b8645171a2ecc8ea438580aa0e142c2864517b636d21c2cbb30709351e09d88a8870b01541c28d651caa19146a34d658c8a2a946b28a9a9a8f165c41b80f710562e348e94c7b9052325243dc0d70ac917a64148ef6870b0e1402a904918f620ac72a867f0c8a0bc443d89611d850e161c28dcd1e1d0e1602a8c7b1056395478b85e91a8e0e142c28645285531ee78b859718f6525278bc5971e2e03dc5d98b8d14a13c5e5d98a5100aa39546e68bb10bd228d45358d31153d3c3e75f8946862f0c5c591847f21193c161d889b29de709b4a074eed8ef21dec27684ef05020a0c40483030726221c427869511513b5640487790ef60c0427784e904fe3002768ceb3140d3b365698d2f1ac9374e48186c290c321846e94ec78ab60d3c0ee8a1499bf218c40b87d319be2f743a982691aad3afe5d984cc9d7320ac7024eb791d222a2756c0d101b2300274dc54d0f053a4e4528c709d23224ca394e8b8d0a19ec82488231ca9037e17880df0ea13a0e20192949cdb39345a04e6b86ee4e22733cab727222bda6f1c1c51209140e2568502829b03bc0a64d359a8a12ac3598f98965703bc59e48718cde2cf20a6c37f0299154e027837b10e2154a254c8c3114d074e254929a8397072c0e981629453046459544c5809e0dc42628077145211d480d824f243234d2262c47d0ada139a0e8cde3098a33e40e881629cc744cc2bb857d2962006272dc8290371396659d86c29cab2ecc5504e3f912e4e3271dc8a7173e092271ac807067538be897911c9c5b07c4778815c8a27367c2894ddb9bb61cba714cbbb1d7d173e60d8d45172a1f542e745138f4a21d46578bbb1132144a713c28104fe2eda70fc1cd069938660e684309c2f19e43168e049c2b24644534e118ab64132703c097012a) (ReplayFast.packedGroup 6 0x2bbc2a98a3d06b62a845398de501262ba403a90a905e215ec57984fd044208bc01d8aeb0dfa1d7439189510f0a2a2c3fd83bb07e6360c0d091ea92a305c472a8ae706aa2bbc4c390271e2649445768df913722bac39cc6fd0a362d1a27ece5515de05c42a98a3d15420d6c53980930af60bc423e8de515d20d54160832704e60e9c127808f19622bb43ce84fd106e18bc29b4553808a17dc2a9927c82e30d5472a8aef14b20d641ae8a3d0e7205c45398aa114b225440a6c5f7029a254c4adc5f71819254e0f78a2892a329cc550895109722baa4a8cae7156a29cc550800715162e8456b882515e638145fc89fd1b1624f46f143118e460c4441a48cf87c2528239cce5515de0d7451e835914e62a841aa8739174220c2429d4df21c11ce672a8aef06b229cc55081710e722bac7db8831800e2a2a0b8ce5515de0d7451e835914e62a841aa81708e770bc4a09473995ae3954577835914e62a844178ae71a5e1ce4576883726060e9c57982f110d6523a39cc6b90e6b20a4545454787122e2a237c95b114d117e05282fd067d0cf61048284862b06644de420d8a3a1b7a08ac0071516407c2cb83a706160c5455083f3022a35e43268ce7113a08347908a3c841b261c72a8aef203e1dc446e8aa1062a32ec0038a8b0b2e1cd40268ed91779045655080071516407c2cb898710663a0408a85a30b523e742c3852118161d9451e890f0e6a11ba086ca73041a001c545859728ee0434418811518162194944831c822b407c4c38ad7022a43cc9188cdd0eca0c34404844506431c24445410da8ee29cc1068af3203e165c4c3883706420c646bc864d19ce032c2cd80d710ca0bdc4608e5d1d5a2b5c24c8ca3021908360038a8b203e165c1d98835106e0a9c6bc83210b362d82011caeb05e6008c1d98f0d0631008e72a8aef15e60bcc7d294a71542407c2cb89870046091410688a919ce3a0422f420d9542008c19e898715e6146c4fe8bfb10062b9c1f0820d294228f219ec2450482261c72a8aef15e6529c1798aa1203e165c3b0873b0e722ad442588090af20cf44fd89cb10ca28f40a189fd119d008e4c38e5515de2bcc1798fa5294e407c0538853187a1f0401189fd0a8e44043b08ae717fe2ba455a887f15da0bc43cc8db890a7165c45288a910261b0c67388c5246220cc740852119f6043a2aac75d15d1134e5748823161110262d291ab01b50e0e5f892310d2109a61798fa5101248ac80f8341041a28ec91885c913a639e2106c2f301ae08342d1415b86fe03840ad41638fa61d44252812d02c62c8c11d8f672006214ca1c41639fe628840e781d90ea212943a98251025a0e0c027816308fe3d9c269826b255e038413493d500ed058e3a987511fe628840ec81cf080604b460d83831032373489e804f091a15540658731044209940b185fd0812295c52a82cf1dd510262048c29064115564a9815a870720642018409070504b661c8799025905ce4a883a4825b30e461a8e33208217d42408b230f4a32bc83e85f728de4bc44a88c9b1ce615546d284a501d205cca319187019237b433080fd025a076441687d30ea6027484c8241227a0d0a6d2c4810e6230e43a887570fd236922aac82b0aaa4e5c0748177019207641d24e73931228822aac5550a1538ce0d78065230d348e1a48d229b9f08c47394cd98f961fea5dfc5b10b6611f4074807692b351ec73f89048f9351ec023417b8f0a30d44198db527de03bc0fa862f02f629ca3bbc2f10a4a024a346c2f1086624ec80481cf13110276410809d0bde177430eca7b19b229d4538882314e632a45df896f02db18d431084e912b102764118a73104229ec4228ea514fa25bc5368f270be6176c5188a71177e02743da85c7103229fc346880902da1eec16582c50eee29e499288250efe29a427784e90c3a28420b6ce99010e25343e48761092e05b43a447778f6a21a415f87bb0d56061453c8825195e1d446f69327208a01dc07985b708f6451484e90fb22a51a3653f8a7110462efc74c87b512de1bfc386870b0e0a1ddc53b8a79104a1d44534848d0b920414165921114d6510c526416d9012084471d413d827a286a04ecf2710d2208c2ed8bbf14e217cc5188a6d104229ec5398ea514fa25bc2e3816d013a2d7c53c87d3104a29a466c81690c820ec4313862309de13b433c885d07c20e6c508830306020a04601416d90462efc538882314e613a44b7882514d2206453f863f0f1a1884313877d0ef21a340b6828305021c2c601461d8c3a38ca04ec8191e4e3a9453e882114f629b42ed8a7116be29e44128a6910462efc53f8a6b12de29ec4118a73013a29347998ed52886373a799c6ff288629da76ac80906063b52794c6ff05113c9e4108a75103229fc535886b104629cc31a8db5192a1e1417893f492b318d46da895901713c763e980de9e2f1bf460382d51c753c3e22e87209d4b2ecc5354e8ba8ce16ca4becd3f0d9620cc41b897d0a3a27fa27bc4ad09ed3a1e14086909bd33eec5684ce799ce18fc31d897f0dbd339e4c38ac70c9a1b7a106c64f0c9a169418e831b0b3e08341d9896592ca1d925b0c2f110fe2b1c1f9836b0e0e10cc51e8865074e41dc7ac832116c230c45744cbb81ae0d742d185a5061620242cf8f328e6b261c5638e5515de035c6738ae906ba200c40385870b12)) (q (ReplayFast.packedGroup 6 0x2d0c4a9475b89661d6a5a1ce5515de02cc5738987109a1a2c3448f1313e1286e40d8af093e349445a347358e6a0bec1f3803b01662b9c4ea868b12573e9450947eb95d22bb40dc89d88e0f4204550466b98321cba2afc4970a8f22946db8a1a882f24ac5df40b381662a820f2c92b1b6505c62c78808816705c472a8aef01662964360898710fe07943c287e9002e2bc42a3862f0abe1bdc87d81f3082e356461a898915da2ba46ad88350e462bac0a88c8120ce328418585991011157e0b886790abe3e34579455f92c205c200bc7e90fd621fc3d58b3d177619ac00b45479a3a079220bc1e502e2395457781f903e630d44c48c2883cb07948f78ab483cb07942a38af10e0e2ba45a18aeb0dfa3954577876310fe05c43da80b314b22d8442183a707822a2c20b82f529420c6c5c480cb10ca324456b441783ca151c578887f15d22d8442183c11c520bc40b882dd0abe27c43e6841716ca077420a4b6181662964317866516c22b1c93c8a3c93e305c40f2854715e21c1c574887f016629640f9841b0fa2210c4f88aec8abf07942a38af10e0e2ba443f8171016629641fd87cf0abe2bb44f8884308361f32383c87f0166296472a8aef06b20d745398a3d0e0e07ec5b083fb269a1f325a1c1710166296472a8aef13122d0c1ac835d14e628f41fe8706968705c43e58aed03ca151c5788ae9016629644f8816182c238a24f8ce5515de1d8c4c3862f0cca35fc563829d08d251d46558a168f9b21fc5a18e288a8f39545778ae90ec605c43da86c10a8e2bcc42487cd15d61f2c4f847cd909607243b186fd1c463b2428d869a8a8f05c43e987cd15d6151c57641e590fe05c472a8aef016629640f2876115d60bc448d898910022bc4898883083cb07944508af097430bc46184b859c7201ac07f85aa914321fc48d41e583ca2bb443f8171016629642a38aeb1ea2001c54591311fd91b8e1798fa48a8f1c140b887b5016629643608007151622848978743092a151c424884b03920b1c34d41e58166296440d88b882e305c4371887903c91df62bf87f683cb079457886c115d21df47f28ab5170a27c64f88aec970b02cc52c81e511732bc400387348f4320a4576477d9caa2bbc3b18fe515691b8e0598a5903ca2bc4371857d20ee20c2371c3a7249e1e140f2883515e107960b8866910fe07943be8f530dc61fd421b477d83ca21fc0b8894710862cf40fc8bde83cb21fc5dd857d0f560792334c87f0efa2eec334857d0f561bdc21487fc8efb21fc3768f53167a1fd46f046ed90fe251c42190fb1679150e3bd877d0e1614542a188b909e105c672a8aef01662964376817106b20d745788a73147a1e841fd4b6190ee19943358d7f0cd20f3c6b847a190ee0bc42bb91330f42248a376c0b314b21bb45788b610aee0fd44184b6190fe22ce17887fe8ddb0bc443b87ff07c215dc1fd8a7307ea2a2c376857d17751bb60598a5905e621dc72a8aef130e2d842bf86ed156a165c40d88990fe632dc5768ae9147a1e1459e86ff0ec6062c70d89d919021c745a6846708ba018c07f88b296c319a429788428ddb02cc52c88771caa2bbc49186ec87eb0fd47604b2f95ae29cc51e89cd1be233d24f8c6ff16c117ee43f85770afa006484692a908020ba48e440b381662bcc43f82f10bf62bac3e986ad1bce1ffc59792588bf721fc0598af304fa2ad417889f11caa2bbc3608761133a2ba437e8b610f9a17ec5d08577219e30325b0ce5515de2ba465e898715da06e464a8cb116c23a722fdce5515de27c443f80b315e609f455a8761133a2ba437e837505e21f348998ba1064e1e145c240b390fe27c42fd8a73172e0bc405987fe987b3ecc1c1455595d626742aa4c2995d21d7457545fb90fe17ec3da884b166a0f8454583bb181b0bc41ba843297cb05dc0b940b386ea02ca5d0c3a7211a20d42be878522652dd63c886de8bf70bc443f87ff1bce368c84685fb00a204ba5b0cc8b19592c8e73181f91ab127c657889f115e20f34925823716e927c61e689f09453537c80e401d90520072510c0cb20151c4e0498663172e21fc79e86f10e26106c26f899797ca36ca47cc3250b651c4e04982f108660fec49791e6807700ec0b883551caa2bbc47c8a7306b62a8451e81fb29420bc4925908d0afa2d943894953933a2ba247ccaa1007605c443f8b970ace1c4e57982f1007621fc0b883550ffe02ce3da80b2807739540b88aef00762ba43898a7306b62a844068a3c8e2705c401d8ae9154208ec4cb91be807705c41aa8e5515de00ec3b1875d156a2bac3898a73216a348c85747139caa2bbc1ad8aa1008a28f227ec92d0a7900ee01d882f1a5e2a8441987910f262b9c72a803b158e2bbc8288aed105e34bc0b88355130e20dc1d384fd0e2611a455a8045147a0d6c53989b921522bac5798ec90a3651ec4309237168d13f62d085a901964b8c2ce403b9caa05c4577803b14e60d6c5508a3d186603c447c81b912a613f441b4953a3ca2a2c573862f21ce2b5c5e2895190422bca47cc0f1106a13f61d3914080772a8427e81711bca2ba401d8ab51caa2bbc573876306aa409c57689b915d61bf465e8331060a261c09891e51efe0d7c54583a711f23c4c41a87930f8913f61aa817100762ad472a8aef1bca2ba43b1902715da42a457989510e6900ee0b88e5506aa) (ReplayFast.packedGroup 6 0x2b9c344868b0d0a19e44c389991012161c4e7853d0262043c1a080a7108e50a229ecac700462bac00e8a590166395451e8d37238603f410380a68a3b2b1c72a8aef003a29640118aeb130e1bfc28e8a7305e63e9440488a9139e088c7e48ce910ca310c55a451d9caa2bbc00e8a5900462bac4c386ff1f6e2c9c5458ab51cee2fac70d413995da3954577801d14b2008c5758af307c2212c3da87bf1152229c09d8b9f027212cc26585c314e5132e69c871c82730f840118e5515de007452c83fb07ea29cc6f68a8b0e3a0cfc08acfcf00fd008e0118af1103e008c5788a8b022a206c5768819027104fe234813f00960d747bb8b7d17d504fe3ae86fd16de088c1128c8b08d2133c265851d0922285c756864717d6169208ac11515da008c50d41159caa2bbc0598ae7022a2ba43ae801d14b22a2c17a802315e214f4831411580462bc440c811500462bc439b80b3027e2ad440d88750f4a0bc4988900910ce30dc16e8bbb00ee514c421453d8f6e1c1440487431b8a45946fc89fd1c2a16f209fca8b004604fc57841159516008c5788819022a2ad409fc81b15da04e672a8aef01662b9c3b0870515e652943db8cc1193a3e8c8b28df9136e2cd471d820f0922248464f41158046367c5784023803a29644188e55016600ec577801d14b22b9c4c3882515e6380c4fe802315d248bc7b68b470dbe1a2c6fd81bd1252213453983e1038a1b442b48d8b15ae302c51e814709822de46bb4023904a2bcc72a80b315ce008c563811513fa0e245778139156a1d8409f868b0a7a20a45768fa31982155616389048a7b02cc573882515e604fc34589fd003a29647018987076e22a44148aed01361d6436f413f904a2bcc6e287a082732bcc05984811dca3bf45768e051b8904564128af301662b9c31781150d121a2c0118ac71caa00ec577801d14b2261c7018833106e1e141d98b4715d214f453982f3076e22a440988d90dbe234c28e852118722ad43b084cf205651f409f8139063a029c10382288a7b008c56380b3104a18bc08a8837074e381433c83f31ca647ac5de81cd1fb504564128af3071202cc00e8a5915ce0454426820d927a256208acaf301662b9c6fd80b315ce261c69f8833106e27f449e86cb07660834454410d8b562cec8538eba804702cc573801d14b200ec3228737106620dc1d988250046043408a8a72821b00ec39b801d14b2008c08644af81fe280a1dbc3ed18490c5e15488fd124e250c1db805f0332065429e8794803b1554575801d14e60c5c57680b315ce20844148af3151637ec4fe84ae8a5f0eec1ba8328895f155457584af15e2395457780b315ce261c789852e8a7b16a4234853c8aab0c5c5768821062e2bb439b84af15e20074539873515e5007600e831713722bb200ec31715da25442578af115d602cc57389fd1caa2bbc4c3801d15163c4c6fc852f93e2254a057c0af110d0c5e3438e5515de0c5c383881f15161554539852f147a27341ad8e3920c5155692285548e0f1a1c2aa80b3062e2b5c57387e30e0e2bcc5fc8b2f87c242d23f1c0b3062e2bc4343855515ae2b9c29787e3165e04b48088ac6965f0c5c34385550a5e27340598af100761d9c56b8ae715d232546588d2f074e0dd4048868d10d62bcc7028bf9199a377c1208b2e8d0f02cc18b8ad70ece0c145738987133a2ba45b08af1007632546588e9d1686026c697864b074e088473589bd2256273453982fb282e0d0c103868696c3267457480b3062e1bfc56b8ae7079a2d844cd82210e4621d43c2881910862bcc702862f17f21b341f081e117dd2d8653980b3062e2b5c573881f15162f1440c8af28d0f3c4c3f586c305f62cec3438f130fd62d425a1c78f24c120363438833106a192c1528b508fd71e3c7854317933a0c5c2578b608eb721ac78e450d92062cd2257c0b310ea0f341ba806f103224ec1f08af3288a20f44254317862e1d9c059804506ea26742578af1079a21d40379445127512be41780b30fd6325422c862f1dfa34ba18bc75b0a5e1f8c3b384af0aaa143457880b306ea0c5c64a85cf1a5d1f8e72a8aef156a01443b18ae906ea0bc4689452f9caa2bbc0228ab50ec62034574450d8aaa207c545852f0fa61434579452f8ea21552257c52f15e612bc5a1848d16ca32743f18aea96c32d8455a4b658aaa1f8e3eb87528a5f211483184af080212343f184ab15d6155438287430f6a0ba4435900906ea35a429793b48fc712bc200809916861d9c7d7886b0fc6209425b802105320f2460647e390d602cc3f180de895f123425784a709562bac2aa8705193a1d0c57987b512aa21ac66f44af933a12bc5758555156a123464e8af310322d861ba8b64895f2d0c5b08375095d2d862588ab506ea416c5748b650dfe2d825b2ce5515de2bc45748763204d2d0e72a8aef168612c42558ab506ea094482d8ae90ec61bfc5b0902715e12d8672a8aef079a3134193808f044233a45634b438aaa2bac120848d23ed1d6e5a18aeb14e61d6c1208b6106c602cc5b28cc1225e2bcc3da886b213e2efe998895496cb04742d38c2f07c23e8c5794b618aaa2d0e3ad825714e5155672a855515dd1d6e539836301562bcc91f83fb07c20d3c42587b50eb62bb47d18aeb096653823adca7301562bcc91f83e106c63ff454583fb219a1d6c575881b15e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d41ae8a3528f22a7c02784cd06aa025c77785f7153a3bac24684e108b233bc3f1881d903a0072500c7c315ce094c5008ae714a20d7451a9479153e07445568007161a101c5414b0d98422b9a582c40715f7001c54147c394a20d7451a835515ce0d3c9d1947906c31cdc07e81191b7e15d42668a9f1cf20d8458247c197ae4d1c9b441d195ce0d540e893ff154d074640c8aa303a22aba254c761092e3c5475a87c10f8612a20e8d3031c49072e9d1804f15f62a8ca3c8a9f03a2133458285630aea1b4400c81e102324abc0e581de960b013c9cf84e5012e12346648eee95f74e8c02785e50afe22dc43980190aba156c3fb8e43270e1bc43cd8c6495e34384a6f825315e106b69d1886903592bce2ec854f18b212da578c11d06e20d3a577c7fb0fee0ba44404aed94fe47cc419480fa526203a001c0031d5d2bae0018de895d3000c64c4ae7800644f2570c003190d2b5e0018c408403000c1004ad1800634da0b5c00302d52b1e0018ee09343000c4d04a258006289255fc00327d92ad600193be9557000c9c04aa180064af254ac00323f52a2e0018da694fb000c8bb4a1d80062872539c00318b5180e001860294c7000c57d46058006181252cc00316250e1e0018386948f000c53e48818006220251ec0031631286e0018abe8c13000c3044a0380062b82303c0030c0d182e001860a93f3000c56849ed8006298a4e6c003148d27260018b0c937f000c58249878b62258e22c906692bf09d41bf805092b700b44bf8cef1305189e310862703863a224a9ca650c6a296a494d20b125125463c88db49287023c6d989630b6920ee1228dd11aee15243e34823904600748e98bad151a20ec52d492f8b6616dc2ee8fe292532bf47df8ae2807700ec8734907961e29fc9e78b0691fb118c1d78b7091b31c043818b50917f1bf4144433b892e0cea45ec003210e2aaa45cc00318e921960018abf15a235bc58248638c6a2a8a418c003155520ae2958ddd0b01204622c8720901f038406447ef95c644842e242938526101416f45c38fa6170a3edcfc713ba1e863ed80188be31a9c1b582f107fe31f495489dd1ce106b60278371104615fc2fe86ab0bca1be437884e7035a14c44ad86748bbf1f4c44444538b42168c06a8b6a807742dc298803b13f24394802905886fb17dc82043618bee2a72169c3a704db50d442140f587ca16aa001cbb3000501565058632800709b4a078055153a09b4a07845301ea218c5e590831042177c411801d0c6a0df400191d319ee0b4a07ac26d281e015454e845326ea412400180f506c1114e1368453281d0d861b08003292a3afc4f6445388a60df61be826d286e17c21bec37d171a4cac8248ef706c213323bac82300390df63ba937906fa2f645c685df154e209c00e87a1153d18ce61586330c4917d63bd8e270ef1177e551836190223bca002c7ef1999000e779800317660014779805514a20d8454e40059766177c75f800510522a9c2fa88231dea41222facaa3000a2a9c2ef8a9f003a17d43d0cfc1153517d6136940f00aa2a7455188290bea36d482081b88437086c9e2415782ae466a383ceb70509177e3d087070bbe2ecc5d88a508f431c1c835940f000700145d980028eeb09b42f8c775281d1136415801c84632a7c6988a3481872f9c56c4005971a2ecc136844d104a3ba43838b770e0e2f2c2ef8005018632bc5ee882b19362724a0e847b276e17c4128823121ba1d4a2f8c0e927ed11363838907000a09b4a07844d101e17c49728a51000a209482484cd10523a941798b99155221243f78aa2889b1c1c5bb882b0f4209b4226940e8f431c1c48380051d4a20c412092e514a20bcc3d04831825a1d4c71b87e71a511f8e54e863115451e861a19357153d1cd629a892e8a4f01a4551445380062942012c5270b6d001641588251de62ecc0028025089b20a400e836f83721c5a002c02506de114c5519049003a19fc9ba8de5000a113238bcdb5154500961b7802510210dbe136940f00aa0dbc54e470784da503c02a92568d0f525454a45bda0922c6a274c4ef09d2300220bcd81082d15ce36f8d1a8ad3354c3b2417193ae0be40b8453d8492083c0068c9e881340aca20413b97f60bec05b800912bd045640187170b49036e3b28b6b117a1022059c28700fd029e2d085a91006162406d88bf0f8a0a941548726807703c48a0402385f2222a00ecaa1003a29640538af1000e2e2c0538af1003a296401d802315d6001c54580b30dc60452059c0b315ce029c578802315d6007452c853d1c06261c576809b0eb21b7c0038a8b0276147434488a88a7b007452c80a7117114762f58848827737ec08acfb714e5029e0538023218e2baa053c81915e6029c53989d51a2d029e059867910323814053802315d6007452c8e5515de0d641ae8a73147a095c08e90db217a1762053c0b300462bac33c88191c0a029c6a2811514e6394c028802315d604e61b58572822b007452c802301662b9c40c8af30d121a2c179881f15160f9c0468e391f4a22a4453813b173e0452053c02315d619e405988191c0a2b9c57986890d16206c57681390a3a2ba40538d8d14e5029e563801d14b202cc57386890d16261c1798fa51152229c46180a710061c34385930b137e221c0689477054a0c6a053c921003a29641798ac70166) (q (ReplayFast.packedGroup 6 0x6e470581b91c1a06e46ad87850eea1d043d4874d10322c544128afd084a2b4c318877503722bf433d8825152e2c543c58789133e162c6778463102d10963ba827722d203c415b8221084a2c844358d7325da4022212d0571252444c2fb8424902f202479d830114151ea63ae874d90322c3a3a0cbd705c606e402c87410eea30bc40c80fd1aaa2bf23a0ca3515461dd46aa8fbf02022aa43c4878b154e19ec6a886c30b163f0424d8499170e287c3dd8883042240a236cc0cf16d510464d8909f06c621ac2b38bbe85af057416b90b4874721a40c242d787fe2064410878502ba1b148f0426f95c63bac569415d82ba294212dc7050f722e9a119c2ed04661fe412d82391ec9096e16b829a8457342464787a91d4d068e084888682bb057452681a314b625ac3ba825b104220945308819149e37b453289531b6a40845d68c951e261e141548b4511b609bc3ad8a5f0e0a2e1c4f18283048a08ac10b426f904229843ba8fc51872297c7dd8a5484b7068c3ba882114c209bc707415d8eea068c4108a6102ba21ac1ff8a5b103229944a98bad074e09bc12d8a5f0e0a100c33c83a288070ffc954909f00321ed40928f970e9a17621d1c3ff0d9a07848f5426f94b625ac52b82cf02d9068e0d1826587fe21b40ae81b186d60bc47518e710871068e43689ed04ca06c413e8a530ec2297c3e981a284d752847eb41b1949a21b4178826b14ae20946f681b10d4e1dd44108a6104fa294c436896b0fb63f1c84c81b70f6a297c38288090b2637443a19305173909ae13e8a53149a1dd42c58265294228bc67a81070cf2232484c8a5e84cb0bc443681b1902e3d8a0aec86b0fb205742a888b282db162c0b6415d8fb2427a070c30506ba2c640038a48803f073c0ec80970db2007c451804f02c610440ae844d10520e8ca3893290a164edca3680e0803f1b649c28083039e07540ee81d9012e007c1fb840306fe4abc0af826b0f4a1e6461a82650d7606c44d684e084d71cbc396826726f909961788c350fce0dfc21d81af02bd007e0ec81cf04d6020c0ea81dd012e007c137826504ce4aba137c72f1a021cc4471807916c61e1462287510362004c13784e0803f2f1c71b87570ea6104400f91450e5a207c22681b10f0a004c137c717155909ae0af815d04d609bc3a04c4d93f2280c531863119dd310608e8b291d8e3942262c2f50635097612e937285b3178ca6f901d0031072e50c82d90b4d046652881d115ce0d7451a811915e22a7a08cc1d115ce04645538a5106ba28d462083550b76313454d804f116e17f42bf8f750aba12846d681cb270e2ab40d68aaf18ea4dec2629045256531d63478c59800e11345414c4d83a22b9c08c8aa714a20d7451a8c410ec21b046268aaf18b2200c28d82d50a8e316e34c949d1b1531663b08c83119200c40e390150a8d31363ba88210b1620949d84c41891a52a445b90df153d236654f8d411539018640188d880bb0174030434b8ece0d2a313c8070c4d20b64028e348a771a1429d459f900a167a102ce8504091afe2c293148c1b183435f46738c1a19ca35dc60d105919d630686ba8ce3183433a450f8c1a19c2285c60d0a15141e3068506830f1834287417f8c1a061a00ec17f003905e60bc801c8a03140400e465d8cba0072330c661003905d60ba801c8303060400e44fb89f60072359c6b300391a8e351801c8d3f1a7c00e469d8d3a007232dc65b0039196632c801c8caf195c00e46558caa0072282c50500391abe357801c89f313e400e44ff89fe0072413c8270039236640288d880c3147c030434b8e1e0d2a371c3590dc51a361ba868c985700846ed44619fd21182614c82f267d02269178088984b18347664c21875e3c12389c3750e25306669a8e44898b17dc262431f90fe0c7a609c0732919244e3878912802317840084bef8bc221425efc2bb25b916b622885ac97b34e7451e425b84b6425a206c5ef081918e62c286388dd71d745b6410580523ab2000c00102091ba637486ea97af159c8544bcb90ee3d825d9c37518252dae0168b6a96ab00ac5aa47e1a9be452a0b1c7e102c52c864358b2084fb21ac13e456790d2159a5d8c09524752e66436910a871f17741c74b8d86c648825bcc06528912dde4d38f24911b21dc4464b7186ea50325b2ccd71ff122464488bb4902b1aa440a4b6189764ea25a8cb3d27b528964108a2496874eb45314b1ba796280a58cd28d0d0d2c4e90a8a1a961b45ec4df4b05a42627e2500d14d0b790e461c88bb48f8711447b3401b803620c23e0c1cf2161179623b8f5682332b9c316835515ce29441ae8a3502322f5a189c04f0bfa1794189462d93122222189c257009e1f020e8cae714a20c4c553825706ba28d44448ecb13122a7c86981d1160a2ab21b0c81b1ded0c4e1898361155a20645578dc51c490d861898a5115460d7441780071506209455792ef0f910c4e528836115361d841ae8a3515ce0d5433c84cd1ca6047454e85d9091a18b43e18aad106e0c4c2d1834f100635223e1c3610cf229442668ae706ba28d408e85d9091a2a6c3b08819155e3274712462d953a2a8c3f1864526260072270c62d00390d865738a5106ba28d4a3c83550f86094c1b08a0114a22b9c1ae8a3528f22a7c0278355012e3bbc2fb8a9d099a15d458691bb08b213842468eea961b) (ReplayFast.packedGroup 6 0x3f5c573826b245a22dc6ec8578997721d41788fef0f562cf45dd8baa995b162c5c1893d19463ffc74c8e149933280c1ae8a3a991f209454b4c4d8bb63132147c62f1f6a1962091d1dd02450966870822b0bb63e041728ea10ba240dc25b85770de508d634e86a529be1aa4353822b0bb63e042d88ea1187e1f0c8c982590d7644d411a828e990f1a94159c8731086176c64885b1035e266c61f840d0afe0aca4cdcc91035e176c43985d52952266c79c4c838bb60b946b04a2ba97e28aa63ac07500e219c2205c055106108f625b8c3f26ca16d411e90308673102c19c4c4d9912280a602c6570cb601da4bcc4e50aba3dd21ecc051123e01da0d8d1ef00a24d1c433412392f2006202ac78500aa048c43f83d8824701540d88122977f1cb48a28b24954307cc4c441b187f621fc0d848999d46537a3b7c4f90031063e75188668247063c091844c8e1715dc34f86f68c2727b443f8a4706ae0bc44e6894107ea5282286c70b0c25048e0c781230ed108061f688a48247143450181b90246063c02a878504020b9c5ee80191062109e43f82f103e630c458f4201837208040c780550f0a20c443f82f123de30c44339077084e30ac0fc8fbc8a1b06e4100812314b216f434789f90c76161452387850d8a27b417986210ede2022100c825031f048c4fc805514b21e141008831031e1dd49eb8585170e27220c7c5bd154228f441882010d0e291c02a8a590f0a2efc7a881b7176a22641f383a10732063c2868c70977f1a1c52385bd07ce29645dbcfa313912e9e846857d23f92e861ab89cc88ab11547734b99903216f2550c83100aa1a1c5238785103216f459a87b51ea522663b68b348c271c34082412390621e1409186130e591bbe43f8ba08c27048c02a87850906226451e8613174e17cc4e685db1406291c178887f12822004377843708762a841fa83550b7a04ac34346138246120c02a887f0f0a2edc5df85bd180a405c5cc86130031301643f82ef05d2411403b86ab03f21bd25dfcbbf180930ae43f892305e24024028886705b609d2602c845090621fc1789009276e219c16e8de0977f120c5df8bfd8cce4eda5dfcf5103e621fc37a82f11ce92ede02a81230906226451e8ba7a11a2bae4f68aaba0ee288e00386868247048c02a878515562b1c3328cb7103e207410088310fe638a42be82891406176c8ed85b12402156ca6f8c3f0fae506a4cdcc1307a9048e02a87850bde048c55586650b6211f47148830824708ac02ac1230b7a266c02a8785137e298c3ba89f90c621dd4505c5851e59266e4188055137e048c2de886b0bff1e142ff495f8512280a2ffcc3905e217fc39647c39a2a473c7294769903e28f2314c8090ed221220adc1f502b5048e02a89bf0c5220c43c2812313f21f0c4af8a0315ae160c4df878514c61cb422c899b147a19142d0499b92c219ba4afc3e114c6363452383e70d0e1cb44af932908ee41dc10d495f97ba0bc42268e410cfe3012494c2f112be2e8a3e1c7c311672b5c42647c385e226fc3c28bdd10961ed43fd8c1b1c811d5617889bf147a19bc7f788750e5a4fd43ea881d08b21f0c83a8c4c85cf1f5c12a82e70eaa1fec3e1872c8c5318a409188b3089a20c402a89bf0c52048c45989f914c6207451e8645133a29f2459ca5915d62722436c67f08990ac62c2844c824701544df883110da048c3438a3d133a001c4f6412390da28f44188055137e298c3c288b3195e41dc694812317ba0fd410dd333276e35b45f241239a5232bc0968a59176a280c0918a47174a00144f64123a0ee1cbc1f98da91856086c1d2812302ee26249bb80770ea2153c15848b394b222cc22642438e0a33046e89241048614f2383c2c30e0d22ce4e48dc714c521b641880550a2626fa3c0c483276d18a631488308ee72094343474d87c22f52314c629148e0bcc4f6820100aa2e944df47418cfe25f2314c6290e9a1d044f6474d94b228f43c7880714c62ed417a82f705f21a1c412844d0b7a18d433f874d09d218823a6ce0114791d0602a9393137d18a602a89bf103e1a1c17a89ed0476266a02ac70f1556015440f868689a321d41e0866f1fde210c3ea94c680ab1e1452c87890f161c3c555805509a218a2359c6b30d5e0062337c875201118a637f8b671039187e38d8dd11445185e37f82830446091410b44d194b21bfc5da880705ea27b44188875079a210c539881d0c5e1d021cbc647211d01563878aab10621d3402a881f0d0e29cc43a8785265a16f442783e7218e291a02ac70f155627e4418881f0d0e20745398a590e9a16f43c586ff14c62ed43c2800310da13441d383cd13da0bd442783e907d6015476f8bb70f020e5c31440558f161e2437f8bb50cde187c30b80548cdf0e7c3b982830c65134643a8a591086360417784d1012a219a268c87510863604177866f103e1a1c40e86ff09a20264459892906d609b2494d1251ca627b450188e385ea0a22459cfdd086e10cc1bf81fe89a321d44218d8105de19b4337881f103a1bfc45984d11406162c45c83fb21e913462ee85d30ba2006475190092492341c2688579231122ce1778875232121b63878aab106220743a688750f0a21b433a9419201121b617891e6902f17dc5fe47a993c61d9202ac7810c420a0c2c880548e9b1c3c40c8aaa8e83205c2778620884b))) (q (q (ReplayFast.packedGroup 6 0x1c2a2e5c0f706aa2b9c4f682f10366504c51e83bf1445130e178941300ca21fc17594a103f606bc50d81b30f0a3cf481c87b320ee0774410841519ce272437e84938ebe1c82218c1fb0be61f745778076834b0d5407b801f15ce0bc40d78459156a069443f81fb282617cc17587dd00ca4c7c03b41a581ee2b9c0d98a3d0f0a298c0d282b99b6a1dd20d2c35515ce03dc00f804913da0bc40d78ab514c6286c58681b3147a1e1450082b9034a10c46ac8ac7062217843af84c3139201a464d86b310a110c603981f50f4221320d2c01f06aa03dc57382f1035e2ad415c85e11402298c22c8a1b161a19e433f885113921d7c41381a487f3124c2e542b99406280457380f7009227b453181b3147a2ed415c81f51ab20d5e0028ae885732b9c1aa8a0115ae0ae45fa843485732b9c07b81b30c5628f20d9c2f1167a21d445741af809e349c15c827a834b03dc0d28a3d003e2b1c4f68b0d0f0a0c420d2c8711c9103de0248fd7174227b2036c0f700d9007e3cc801e82b7013c6cc88a31b9e469c25285e4803f3324024835706b205745338fd707f22b9c1aa901305e230d40fa81b302b6007c218826b1a2e06bc527815f07ce21341678c6b2991007e00f936682b70d54573804907f20d5c7eb835902ba332453390130f4a29940d98c350316044c3d38ae90f7e1ef41ad8bb7003206dc4d5815b160a01241ac8ae705e23f5c1358a5b0c0619140d286790d99056e08990eb186a1e9417887b503b2346ca0986030ea250cc3a9807904ce056a68dc62b14c92ede1ab804906b205746648a6720261ed47f941b3986a07d43d382f102ba299c0198a5b036617845db41b3986a03bc0fa815f0366271421a872b03b228545d14cc980920d5c1ac8cc906ae01241ac815d14ce0d545738fd707c20f9c5278d17986a07d41df8434999305744258a6686af0fe40248ae706aa27b41ab87a5186a28f44e68cc91a130fd45114cc983ea0bc43c282bb9b3610c20d2c1ef11e2046c15d81a503bd0bae17582bb248d2bbe03891c4915f0f445d543f98f0a0124573835505e21e9461a87a70f320fe44578aef13da298c1ab831f13992bbe57382f100920d547eb8359063e296a457ca0115d2062c57382f1013201244578fd706b20d6c5328cc917ba11cc5778b1299932b9c0fa8a0100920d545dbca5716372fe45e283e1149e41dc2184aef92d6297c8098761013620d49ae93051bf60a844d748af86aa27b41ab89cd03ea1e842118bdd176d1e861f083e7086241dc34344238d8222ca1fcc7850eea057443587d906b21ffc51e857702cf36d4531404995ce0d545238fd700920bc40b38a810eea21ac741817b0f0a1e943d393b5080200641fc831f14e90fe66da8a7e82f721ac178900912821e820b3c04915ce0bc466483f90d8205ec21187b50ff6059c53c88af1c81059e1fc8423148e059c53f8a4d06ba1edc2678aed904e2ba2457c17b15ce0bc421187b508551f361f0884a885722bc3fd42e7803226241738aef195e1602211c3f902ce29fc5268dc3084505ee1fc8a4702ce01247eb8ae70f0a1b0453f817b15d90fe6523816714fe012457382f1149a3f5c1aa8a7528261bbc83b8d0882cf21140248ae705e233245238a4d1fae0d5476987a5197625041fc8a7502ce07ec03d941287f31b0472043bd877a0efc82743cf8bce42b2024c049161a2934573835505e20f3c540882110d62ba421983f914d2206453f83ad19610f3e5738a47149a0d747eb835500920bc4a098a75079e49fc53f842b099f19fc31a87c88857291c7eb835500922b9c1788a4d079e49fc53f8423800e113453443cf948e3f5c1aa804915ce0bc4a098a750c5e0f3c0f081ef0da6158c211806f14fe20cc64a878508531f443fd442395ce291c7eb81f50c5e0bc41f0842308522cf468f913a885329fc692884a879f0d540248ae705e2293421d887514fe001c64a882914d101ee43f8bbb07a20f0459e94210afa458486292030f990126586807b14f21bf46648b13148e1d8c7eb8ae706aa0bc42148ed319762eec1e785630a5614b46f38d270f6a01243a1849716363924267442995ce0bc45238a4d1fae29fc2148a7502ce07ec43f813707ea3422214ca7f074e2934003883714d218d4226407b948e3f5c573835500f607bc0fa842d083610a44c490091bce2cf49da407b961a291c7eb8ae700f610ac49a83e115ce0bc41d38cc91a2e46445dd8785106a29fa68bcae705e2379c3da87d310962802215cae708560e9c526887514fe001c6588a6915d2149483b407b948e2b9c03d826b19cf025404c936680f72b9c43f807b009233245898a47161a1d8c7eb8ae704d60bc409b83e100321ab40ee8a0119ce1bdc7958563099f2c1423484ce99cf019468f87f880f72b9c1aa82f100f50aae1e882aa9993291c7eb8cc919ce0df4526835515ce345c3d2878515d9345e1be930d1a2615e402782f104f6086480487fb10ea15d42bd8a7f2802044c03b92db03ea10c41df86b914d1339e5738a471fae344c1aa8579009e0bc413d8219149a2c34693906126b2339a689c57905e20b6c23987d50225339e673804f05e209ec11093870aea044c53c8a4714fe1bac0dc88291a13001c5344cf785e202642ba94c308e5339e2bc804f05e209ec10c8ed300de10ec80492db19bf07bc4c44cc9948e) (ReplayFast.packedGroup 6 0x27b43aac2f3101112ce51e887510360bc456390090e5a32ec4a08d13123644fa023c0a70eaa1a1c57380f7003e012402b84b314020bc40988355008e528418f83f4808f280c3478a630c6a37ec0234755814e015c5018ae701ee007c02484b31402184e34789d489670bc415d405795ce0bc400f80f700ae0aee43581599d0605ea02bc05715ce0bc4053801f01ee0d540ac881b147a09ac15d873b096644cc2be8aea898716ac4538f411186043a259c5e729421cec17887d10f9e3aac35483f70282175c88194b51c0e09ca15dc0a705760562218c793044a1c8a15dca63103628f426189ec84d70bc408b816b901614947188cd882b3015c053801f01ee2b9c1aa805504d6045c531861309a228f40ac82bb13121f5c6da811b07ee1acc0b542bb86aa2b9c07b801f00ae09ac3098159022e13440538a3d00aa0bc417383f505750b9e259875082b3045c26882f103de26243fd81590aa219d4226415993121fec3a88851096638c40ac82e70861184e57380f7003e09ac05386870eaa402466f86128eab27b443a80071479184e02480a706aa2b9c07b801f04d6045c574805705e227b417990091002464449a843b1312153429591030a5a07740ea8e49105e13845828d7b0ea9045e17894a11fa20c7c4c48eab022d09ae05389ed0c261a1c00380a7003e03dc5738a3d0f4207ec135885b80f652823d0c0a70d0e029c5318a3d15d227245008049103a19fc242476990ea106c8b084151086531c8624613814e1da40538ae700aa007c36d861314c51b6e6da844c80af2b9c05389ed003e03dc1aa80571a2640245318875147a130c02a8db50c57001c2fbc44d0d0d130e41484c2885717dc2d843b98c8e190c1dc87c511fd0f3e2f990f90b610d666e887450e86091c5ce42eb8bce18aa0c0c5e729be0f3c60e416b8302077a06ecd291ada039406e40a78f421b6c0248359014e293c175816b00d20e9c0ae801f01ee2b9c1aa82f108560fd4478898900320b9c12a8fb112ba2e8a215c01f15ce0bc4215816a8f4f26243a847a180d20e9c07b8ae706aa1cea36dc16b003e03dc0898ae682b707ec2fe815a814f1b6c582806900920d641758a65076205ac1d3896b003e03dc0988ae706aa0bc4a098a5b0c8a044c58987a1161a11a43b18b4b100611ac05347a182d62b9c02480f706b205745338069074e0d541789413003e044c2158e411a851e5629d8a5688571f5421541138226025c67b46db80920d640ae8a6707ce01a41d3835501ee2b9c178941302d601241ac815d14ce213433c8bef059d0bae024835915ce03dc03483a706aa0baa135c877248e1b6c421416b80920d6452f8069074e007c07b8ae706aa0bc40b587610eba2c4c586804f1a264c3423994110ff607d48fa416b80920d640ae8a6714be09ac57492c902d644ba199c897128a22943228ce505520c5c3ca8f13135640aa135c04906b205745338069074e0d5407b8ae705e2504c52d813110362994267882682d70ccc425406982d62c3402483590f42296c0ae8a6715ce007c13587b505e21fec337856314ca01a46588aec8f4309ac3da801f1fa22b9a348c835106e37ec3c9864b168d18aea6f93f282d703dc0b5801f1a5235b4072826b0f6a01241ac815d14ce2b9c1aa82f10ff21fec43f88750ac6296c53288370c5e16dc77d848314ae0b3c6d58b1a84d718ac573804906b20574533884b07c209aa315c04906b205745338b35149e18ac40f8a648c5701241ac815d14ce2cd4527882f106e254c22645e59b862072291cd13201105ae582804906b203dc573835505e205aca098a5b05d64a8c53242eb85e2504c52d815d14ce207c40e8fd9149d05ae024835902ba299c573816b14ca0f0452783e715ce21d4024835902ba299c00f885a82d72c14024835902d64a8c52d42b9909233cc365416b960a01241ac896b02ba299c07b8ae704d621fc0fd83e100f6299441a8971106e18bc291864f0e160fd46f68a4f109a36441cc8ecf10962fec0e182c50d21007e07b804915ce0d543c282f1036605ac1ac8a65003e296c6cd9412803f05ac024835902ba299c57380f7036629944b5801f161a0d5417881af16261d8c3c28131099e20cc41a922f19ca18bc3258b05034a116422e82b91ab22ba474e82a516aa26f43b2800918a22f1445542b981de16da0d2c7210e521c0c1528b5482d72b9c07b81b30f0a28f40b58a63057205ac5318ae701ee06cc51e8785034a339458241a595ce03dc0b58a0114c60d541788049034a1e746ac81f50f420bac426442390521a1a175c67f104d069657380f7036605ac50082eb034a28f41aa801f05e206bc50d89ed161a1e140248ae9158e108c1ab45cb87da0fbc4d7442393b21c9c3af8221139209cca64825104aa12c485980e502810d5e5318bb5000a280a175c16b14c62b9c07b81b3147a0bc402489ed176a1e14175886b140233944fc85e114060d5c1aa879d1ab207d43d0842285d705ac5318ae701ee06cc51e89ed05e20bac6ac8bab077e130e3438ebd104d10c603a8d2685d7007c574816b14c62b9c07b81b3147a27b45da8b0d009241444fc85e114060bac31a8775000a2802175cae701ee06cc68e8a3c82d7069457380f7036628f41aa801f05e22c3443f81fb2942504c175806508622c14261816b0b960f7c1fa85a10c76)) (q (ReplayFast.packedGroup 6 0x143454f881525751436528872d08b2088434785851c3616946a78639075214321c9c01b00422c6c6ad881d103e2a745418585275e0c145538aa900422a742c28aa512ee356c5e68a9f0eba1edc2c2897707262024a60867919560c0c64e90e1091a28d42e88eed0bc61e2c54d845316de18f45aa4bcd8f6e1a3c1c9c8092982213c1f483eb07252ede56e8a4317434e8c42943678b4e0d9c6204b578f6e1d742c2880928ea32045c48ba105f2330427488e71ee62d5a5d5cadb0eba2b725d0cb890e962e7664086c29713161431e930896cb295c9648b8296c318bc6bf828f0b420a742318104965f1e1459e87230e42062c4ef4b2b959a2b146448ab09653295c52f92c91712294a58dc81d103e008458d8a9d15522a942c286ff275d2c6e922801a9627408c52e4b0d96ca29b453b8a6f14f6293423486ff0ec616142d28725061e2d9a582ca9d15522a9454f8a6b27922942577ca6d0ec629da202d05f080a214a284c50909c115560e4855495db1a742e840bd93ae22a405e89211db92bae2c1884b194643542aa44ff89fe14da108c2110491266e255937f1799257e2318c0292bb202492d8b6e90e716147bb40af8b063be473c8ceb298202ba3fac58300711ebe35180188e971614734410b8d32042c73c448f900a0bcc17e923517e511d60e4869a88572cf43328f1f0b6206a47f186fb08a21fa43a843d785ea0eac0c9c1930635008640c8021155e207c551881d0cfe361442487b51112206c4af40cd819a03fc0a1402385ee008a1eacc8915b10d862468f16856715cc36842ad8016111c4f5421f8a92078e0438e2082432bd43b18ab681d72d847874021903203ac3328873043e32442ed82e503c6048401090370f4a358464386f483c732443328cd7055a0de459582b28043087c07580210243176c33285b116521d2c2288c83096d00860908665043e176c2d880eb05ca324443981e3206e0144010845120621bec3f0899b00e232dc11f87f504a609d210fcaaf043e207215bca5314ae322452f42ad90e619942f7848e843f03ac97c88490f6a22241b040eb9032199409083d50be61ebc439881f01d615fc37d81f703e22cf465b842b07ae358c15682b708ea34148f387fd01ca341c10f47af8242207c6f683d5003e19943d78efb019603bc59e8cb7074e257418d8a6692bb0f5433287af0be63a2c090881f0cca3bec0778b3d196e35f4724801f090e25742288a4d149e312407e8e388f5f207c8fc83d5155e048440e85f30cca1ebc2d9895d903e04846f6801f019603bc59e8cb7074e0c6a3d7cd6714ad0f5633283d50bde21cc247c57f1ede1bec0d485b2882f01c420b43d5903e0f5443986651922176c609848f0f4a210ca5a8d008cdb15dc6d8448f8bb619942d8887303c611448ed43d5a3f204849b68aeb1039048640c8120878f0c0c443412192ba0f5433688310242439c3d78131078e2abc5418a9f1536123c55184cd17f237e45e28d8509520f8485a8aa68e672c245408a9915ca2c5c17d8f28891f392c090c81902410f4e1058b548243048400d881d10362abc551895f165e2f52090c95d07a604844ae83d50cda1ccc1e38873103a304c2ed8aed154a2a6c5578a3515062a7c1f4858b17e2123a1c9c30307262d5c27784ed1805123e7c18def2982123c0004aed955e2bae6b38a9e95d328ec6b38a4a846329ac1188aa295cf228c5574aab946634c454447a38f461dfa50ecb83109219fc56c4a018eba2c224afc95f1545257640d881912b9258622f89e292bb2574557495f8cfe3bda4aec81d003625745518dc30f6a22248a3495d9236006a461cbd51ace2b6215ec2bd16111ebe07888c28e670f541e387af09061ccc2db4935932e01da48dccb7167a03cc8f6417f80e6372c2db847901f22704064916702fd23fe30482d1132d230e23e8d3c85a3093c16848af89f6023a455c241143a1d7c66048a3908a47e4266884c87f31a5c1fc48778006388c4e4481783f617cc3ee46bd83921af23ebc68111511e8635885a48c47025c7084395900e0e54311443f93f20f3e6b78a1a86db21cc4e487670816223450d836d0cca35fca1089f90f5a35bc4df881f04650db61b687a50dde38a21b6ca1b137e1d7c3db876708161c145c48721140611649138ab480d30f3c5318069087e0db4262d0c713910db640e80690cda10fc1b68421103e1a1c43a8073167a210c1e689ed05ea206c52c870512bd10fe034866d10ea01cc59e8843079a007c40f868713da0e9c21f85b70196131221fc073167a14ac7f740698cda21d40398b3d10860f341d38817103a207c40c881b087e299c08f8b1715861e84034851316121bfc1448ae5299a3bea3d0c819103a0db42108ae5218e3f04588443f903a19fc41e88488843394c71e843f1a290f3e336887703f60f3a1abc1b919ca298a053c1f908424c7203dc657180a4234177879f10b210ea02bc77f0ef61ef42784049a0f2023a00fc7a1003d011e0f782f11002464449a852d03ba0754270401f814e015c03d80470eea280400f804915ce1f5c57489ed0cde0d5c51e47d7808e209a3d0c07b008e1dd4053805715ae258450040f7904e102a03dc0a715ce0d5407b873b03f6011c3ba94a100f628f44f68aab096721fc32b91030e160fd2023c0a700ae2b9c07b801f008e12cc501858b0092) (ReplayFast.packedGroup 6 0x370a147cd5b137e286c4fc805513921d7c63c416182c2296c4f78a5c82c3161433e89ef156e2d4c6754067808e008443a888d02c2019c33285db192249cc2d8828f1132319c7cd428fa3b6188c61f4161804207ec0d9837f0bce2f2c79e8e2880cf00844468047103221d440d80671ab62e645338b0915aa4b6452593ab02c23ddc1ae80d70cb21624138cb2f2522210a033c81d051e2264010836b008e223440d836d2756356c02882f110ea019c52a813515962b3c5668cf3150e0bd464e8cc1091a09042e882710dd20884392871f16d9019e010887505e20dac06f861b1d46019c00c86690aee251c37687c10ded019e010881f111a0db49d5801700ce153458c82f506060c0452e896b14a6297c6b787890f16161464e849111061b0c31e8b4a80cf1614010836b111a0db49d58d5b00b2019c5808b0314ba330470d82411ffa2a3a033c36d0b0a008444682f10f4217d43a58585004251d470d8b6116ae019c548461b8b0a21ba2faca5314be2dbc59b8cc08a9b33dc530428f808e0084446881b06da4eac6ad881d00b215342c2828f10121e149b089f71925153600f8845026a2b3c4ba8a6f159a28e45438ded1c9e0cfc60b8b84851f00842c2880926c237b4033862f051e16842348bda86db00841b68a5882c3299c56a92d910e6292a06fc1f307fa10e2023c02105e221d440c8161008e173c64d8bdd01be00643da81b70a9a2fbc0ee92948a9b0084863801f103e37b440e879b05e221d421584d11346299c5848b1714962a6437f8b7d0bea1e147f7919125be14ac42183a71a35134600f8ded141e1b9c268861b0a9a370c53a461b9b86296a2a6cdc313162a340908a3f07ce20246408b7d182e213c2fa861b0f123a1c1d044d18dfe1b9a215c81f0b7a291c539868707ce213a023c16100420bc443a8047188612ac61b8bbb028a26243ff937f29d9051662b8e7515a103fe06b8c8d0c86191c2d291c3044a277c01380ff0289011e0b0802110320bc4637801f008e2b2456a813514de2a1c4ea868b1905011e0b0802105e231bc3cd881910ea10ac0d98cbb09a219bc2a68ded0f6a262402389c714ce2c2458b8a81161b1bfc68649c7938e283e57a8a771fb22a3a4e3c5851c561b9e6e18af8885700841788c6f0f3620742158af514823de452e442b8b0a334c2158a5b1cbe294a215cd0d14ea3de45184161804221d444686e70cca176c21581608dcf348c01082f1111a31bc00f879b103221d45078b0d15aa25fc52a813515962b3c51c8975156229bc1798a870dfe1d8c6408b7d00d638e404680fd048224a41108725138e1c8c42787850e3e19e47f786e70ba52c36010888d1a460bc4637801f10322c345848a771482297440f8a8f07ce008444688b1916237fa586ca0f1a460084178888d18de1e6c586881c9a4700840d9837f022d2e061fa84369163470c12088b092cb0a944b24b0d8b0a334c6918b0d14a61d545364b0d8b0a1d8c2348b0d18a232ac5c085a11a1a18f45f94d2394f634345304cd38dfe1e8655e84690f41283e01082f1111a31bc3cd89bf156a2b1c5074c6f86d63b2c0288c6e941f008440c85bd0f360154446801f148e207c34383e71bfe090439388b1844224a23cdc02110ea1f2c3cd90088cfb2bd45658cd314810e6e37e82f31012393c30b906d02fa164c98288871162283c33e863307360eac2744d1b9dfe0c6a682c35d1e61340645389e30d3513de1b1809300922fdc23c83fb0aae13da67bc35d148933ce51c835d14a9105e010836b0bba270426f841729ad33c60658b7089870bec37e9165101226642c384c299cf445c4ea40398b0637ec01c4cdf8b8e2412061ca75018628fa4c0cb03157a1ac44c04cc9951e2a1c6458a849927324c5374c838b76275459a83e70cf2320a649ca77149a28c453680d71301270e4e18720913322640104c879382049427b801882b70dfc0ad4c1d811a3a4471c80ff016d2e760fd930710a5194e0ce8652967f29542c18a568e3f1e1438f8cf1108511c62c28470821304247c14a0b94aa295c347803893ef201417987211cde2952460c58b25cd1a063b08ab083771a040dd86cc821f2304454810f1a991f5e5c48b81061d0c867268321101104560828115063919f633e87d690c32be453a8af701522a32010c81900410e5e1cb86d8888318c401bc67f0b0a51ec4fb80370b42188449e8f4f0882365a3f1c54b1c7d0e4e37e875d13fa51d440489cf1151008640d8020806f190c01b4021903a0e4c3d28021153a30743188a0a8c73340c06b8c9287270e4c557430f973a320437f9475061d072e64381cb0d650c3e4e5880905f22dac2d2830f22250e4e40e8cc90726008449e8a9d15462aa455287e30c723984365947b10c1265657c8dc515ed04ce49e858319463a3c77588091c2622a44828303060202bc59f899510c204cc3684cc98726475c40e433793f60cda643ca19023a090493b85d8973b32ac5ce4c839c7204ec07e813115a130761c98aa2805700b4014802b201a25aa609c89112d50e4e1c9883097eb202492d87268727206c1c94b1b88ca116c51586c28e7f32ac6408e7713961b0a286c2f916d6496c3924393955e0e4c40f881d00422a742c2801b0a1a2a9c55487050e7e4eba286c81f0f4a0084680873f044218b440e8119153a2aa45418a5105ea)))) (q (q (q (ReplayFast.packedGroup 6 0x188c3d8850f01f62624a3681a718ae0322023c021002e1e947f7887505e225041b583fb086631b45dd4017808e005c11f806f031e0084446905500a20c9a11fc017008e01bc0ab818f831e206457241579032055a0c7c819031d06ce01088750366148a0c7c06f002e207440d811f8b162c245408b1714ce020e1798e2a80df005c023881915ca005c01082f11032063c40e88751036356c03783cd197e303420f83fb167a2502037c23f0b16047c4044017903e01bc1688021111a21141698051064e007c023881b010637b418c898315b629c456f8a891cfa295c5598a3b07ce1d8c4048c8116fa023471c806b048202ec40e8e4f08e2305c1388cb70b56005c3a98adc864f008443a83cd1276303420f812f03e62cf48628fdc86332074347858b10360b44422806f05a637b440483190dfe29dc67a8a40863329ec67a8a4485a7008443a82d285a3207c40e806f008e0b4456c8a711fb22a22168c84500de055c40e8a0f1bda206c3478f29055729ec4ea8a9284db1a146528eea82c3339c53b4157804221d41e683751276303420f881f039e2cf43b4802105e221d461b8523177609b2037c0830042011c1b58157047e206c0c78d5b00de22349d5881d16560aac5808a911576058416880208557055c041881b031e011c010806f111a207459584712756356c11f836b05562b6c5448ab31c36295c168c3cd25a10aae0ab881b031e011c010806f111a207459584711ab608fc3508abd150a2ae44bd8bcc82c32cac15b82f50c3501be0c7815700420dac1788875008e2074238816116022bdc566863116962aec61b8bbb0e9a01ba0c7d0c70041058640e8737103608fc010836b108a0bc443a804702c20f3465f9283167a063a0b0c73702c104fe09f89cf113908fe010836b07820fcc037415780420dac04182f1008e206c40f881d218e356c0ab888d0cca1fcc93982d1056e08fc15542d180420f3448d423f85a24eac6ad8845056e08fc13982411c5e4b2c471921e82af008440d90c71ab620741b5881f008e055c0b08a5f05572b744718a9082c321140b08ad92596370a0b0cd5b108a162c0b0921f1c364b220b0c58b0dce058452e8e1b151d05862c58dc313162f34546408390362b1c041816105550b4e0fd885b12450aae0238a0313f2160c40f88b882c3020c4fc802110362b1c4df84c500420dac0238a030b06206c52c82f110ea1edc7118a1b186e2eec037843b07e60fec404868712820bd459e841f13d9020e40d8ac7008e280c40f881d0b1622e4010881f0d0e206c563836b218e0db40ab89ed05ea020a0abc02105e221d41e6912501261eac1364083808e280c144881c80cf280c1798d4113f1011e010887505e2206403380470f4a206c7f78069028a17d40418622828b008443a87a51a21020e033804700d21e940108fef10ea0bc44a090090a2626249998e4105560512034c8a10041019e40c802110ea0f341ba8c0d1276207c20f81cf167a0ca44218327046e35fc8cd8157008a0d9c3b44047903200841788875008e019c0b0881b103e20746ad808300d2387457f85bd1346299c5848a4b1622047c54c92230eba20247268c8116fa164c0a58a8106d609c4136943508761e1459e81a919661c82138c021074e2eec18c851104461ea20a5c75d19020e6c30b87891801020e01082f110ea06cc2f0837f0bea052c62080210bc2052c041881d103e206443a91610cea1da42e8843b187e20fc724414b804221d42198439177620fc7248efb0a56052c3fe8f47189101a6034802102c2207440f88751036019c02382f104e23a8c20b802106d60bc443a82d30cfe370c42687b507c210cc21c834d17760f446e48c8685a74eac01082f110ea2bd452d8af715f228fc933835d19820904139822116da0c643c282d284e301a40108161103a207c43a881b00ce011c40c82f104e21774311878510e22cf477e85b308b23f7c1f08bd515ea419c57b427184e219fc6e18bd5036a37148c2921e84e3007c6f68e8d147e29d403584d080d300840b0881f10ea019c40c82f104e206cc2f0837f00d217d45dd843b00de07bc620876884e3008443a81611036011c001806710320bc42158271082f105c1fd8b5d21b109c6010881900ce058443a881b008e2724001842b06d629cc4df82f114361d7c63b812504e209b421d806f286a1eb459e81a9069224bc970827284e300841e881ff1a1e10e20b0c0671032008443a8161036617d41388aff16122b0c56a8e61103909c6010816100ce20f413885e5159109c6033802102c2011c41e8271181620746e1859884e3008441e881d1b8609c22facd0b0a45166657a8af724ce1bf45b3427195ea296c57b8a750dfa34320b0c067008e206441781611036356c3118785167a062c2fa8b1715fe16f44d18a6716122b545258b1106ba035c3ae8baf04e2419c640831b0b32386c1dc45f58bea2072321ca770c7b448c59a462380420bc443a8c3717764024433884328320b749d245f582c2206c01082f110ea30dc5dd8067008e20642fa80471ab6019c01085850c460dac40f806f07c22f5493388088c4716146ad8809103e37b2138c2f9165d05860238819004221d40b085bd14ce2c2456a92d914962c449d58f7719f60d7406b86fd0b1218bc1384161903a206c0338047103205842facac92586) (ReplayFast.packedGroup 6 0x1d7452180d7000e25b4287c44d15211346169811906ba47bc5db87850dfa0c42169c05905a5017600b805d14910cf62f1857f24521bec37294de80bb005c587835d0dfa1d7419885e30b7612ec28d833d00ba0f4e00b835d0eba51d437e80d7133e20242d282f908c6221c47089171a66301c16a8210867b005c587875d111e2c5424687d715d9052600b814902af2c744d18b1114961d741ae82d28293052419e875d14862b741ae85830c721d1c7b68156867b407c02c8f6d05a60d7464c8a430b063a5c6518b4685a73db480f9475061e200c40286fd00a63e7c1698a42861f3db480f846b0d86272c28688088293005c4cf8a4922e62c3c571835d01ae1bf44048cdd05ee0be48ce8f4308c6008c44388d1113a013449f814881ab005c0078a6512d6299c1e9833d061e0352153c87f03f6248c37a83a71e5d035600b8a5f14a62c4c95a8a65294a2974234906719d20a9c19e896b145e134400f8a4d091e201c0358b470c9e035473d448f96962024a41848e89a3294c23490670f0a088452884c590fe0bc41b580df04e61f4412988cb22650f4e5338017001e299419e8a51073721fc8f782f11fca1e146ac87b50fa207ac46f436d8e4a419c15383d2867b005c52e8a5f14ca2c4c7648151256a25ac0dc9013192a1bac41a884b10921d0c32782a513a50c662058d2b0d0d01762c28826801f01740078831002e27b451e82f106fe528418f8d0885fb001c1b6406190d21f4c41085fd0afe37d43ff87f70d560ad463286f080bb005c02e8ad314aa0cf400382fc80bb0184007805d06271f2c3ef8d2103010366651838280bb017403089b9001e04c4215882680bb005c189839b00c2003c0988ae3160e45cc4dc8a7f05e60c6456093010ec633bc7b588090b4a1c0406c80d100ba04141128f7105521ca218cc01700c21f2c18c441f8f96209c9a187508627005c532896b00c2003c187c131061d018600780610626107c2f381311d96532463584170857304c2b2441f802e179c9cc8ecb299229fc6358d0d082f1a742e943d1889a2a5a1cdc39b02310c4e18981b9001e0f440dc8835074e2c141bf873a87a3095c138862d106a434c20391d28627005c030800f15c64e648b98312873709c400f4313802e2c1c189930115821d8c4ae4313802e435453f837106250186007801714ca018464a8a530c5e00f4528400f802e003c412815d07362b4c1e6c007150d0e6e3ba8585104a20840ae80830bbe007c6f6839b148229145868a30873716140c48a8f06db38ac5494083802e4e6470d8a96801f005c0418a3d001e1f2c418887f20121e144148abe801f005c04189cd13f2102c4f6800f147a0e6c06b836c87830bcc4cc88090a323f242c38c00873712ac2f1857f15da36842c2863b11090db635f8327889a2afa041c01706da020c5698007064d0cf600b8ad303723eb4193d257150d063e4148a8e8107003c041836d031e0c9c4b3830f8aca209a0c7c0171f42292406b86bf104d020e00b836d0106063c4c78b0716062c245208a7703723eb441a8cb907660ed464a85192386529c37187710d86240c4778849067a150a0c7c36d0106003c00f839b0372304c41a83b3076a325465c864d0d3a1b0c599818f130228dc3b1830e8737005c360899f14fe2c549cc8a4905e6035c40485850d3a2ccc56087631956320473d865314090db6041801f001e299c52a8a4d06da3d2c1208829011a293a1b6c01714ca06e40308cb914a603ee34e8b328107005c00786c119ae020c07d897f15962b4c558876306cf2d640038acf05fb20a454340fb9372005c66b80fb160e29040dc80d71f5a1afc0d940fb81f606e417e8a4510fa28da17ec1b906ba20d41d983b51302146464a915705a7063c36140fb802e267c58a8a4915820d7406b876301f62a5c134c6bf0899020e0078cd714aa294c4dc8061802e297453281b91d2a322a007c2d3001e27b44fc89cd1406291c41880610f963f9455a874680cf0efc5c04061958e019a007c2d30e6e003c0308ad514722b1453781071f06209a030c01701060b4c00f8061131e2c1c1348b0880c31cdc169800f144a020c39b82d3001e1f2c00f82fd1826407c7b68061064f035c1934061947628c4918810b00c24352193c96d104d0bf600b82fd06333f9455642fd802e4c048ce40838e6e0b4c007896b14ba299c52a8a57167e29340858a0b104d003e00b800f01062b2c5678ad30f0e3eb454381351609020e17e831916122c5c6d7808315010c660dc801f106a304c1d983b5192a1934361831904d3290456d8a770b06041c1344319831e291451d93c91461063e06b8fc9139616942cf818e85fb005c53f939922e61d52007c01714ca25ac52e8e9514c229545178a57167e29340dc81072462520c41a8d410b920bec17f82fd137a322c150800f0efd0b4e13889b914a22a7455282d11eda28d454f8aa90e8e160c37f818e85a3005c556427190fe0bc41b580df0c5908fe028813883671134547418f9012055ea4182f705f22daa0a2c1071f0503ee37f94750e7e386a058ce8116d501be5078b0880d31a24023c7bd1091008633f88490f7a24f45ea86310b0a33544ac8f3b0c4251ec62880b109de300a00bc01700d2011c01080170f4a3fbc6b6887510360bc44a09009103a05140ab8c3703662eec28588191086)) (q (ReplayFast.packedGroup 6 0xe42918115221e3db40dc8fa105ee014c95b42f7802e3e8480f8f6d05ee0be45b591bc822b005c5568039801e148c25d8039016304543ba882101620bf60dc8cb880d71dd4410882500d502c600b8585161e2bf458a875d0c623dac6408b890162168208ac017022a3db480f826f236a014c1b0875d15ee46945888ce5245e51ec73f8f9d0ae6035c2a086d284df005c80f8f6d100a201c17b82f906ce2dac3ae91a50b41045600b899f163a2c3c57e875d0dfa51d40c6811507262024836868b037a51ec4e58edb0c8e1b0a08ac017163a2bf44fe875d100e0bd417985e5152e29fc2dd8c0b07a6292201cc00f0a4600e43ba8821104a161403582fd010501ae00b82f524ce2a5c66a81b9061a20d201cc017001e148c2f491b50072407c7b68053101201ac7d08b27192a47cc950859b0781014e401870300a501ae00b8d41101247642c28827192900e600b85e9001e46d439b852309762c7457e80391f42310c5939399149229fc9a58809199e1b8c0358223044a273c64188a9077239fa01cc01715fa2c74890917315c626a4137893d1ed6202401c94511946112c000849e80a71c0402981148bd3003c2918805100e0bd417982f705f217a47b6901f16d616845fa85a50c8a47cc0dc8b531692005c88d841f23b117a600b8a971f6e29fa2f2c01711da0bcc403880506ce2c748908afd15c6167e42694510265148e00b8a6514b6339400b8a650c8a05745338e7f106e29743c98787037251ec4b5853b14ae3e845898a5f031a2d1c4528f13062d034643f80d0851f0bc47f2887f06d6037c13982531452341a025c87f07e647bc7f282f106d631a45bc80df0146341a007c04b137e003c4e486fd13f227b42918a1b156a167c40485851062209c14741058f261e44a3a81048b3f1d7c37e89f9100e25722c4c3f30d0d148e291804b001e16244df41af85e20dfc0d7458993f2167c2c445cd8f0a27d22cfc01713f228f4418859990fe47bc3c28cb910661a7431792288b13272437e8d411405148e00b804b137e27b451e8f6d009627b40078017147a27e480f89bf13921bf44fc883105ee0be45b5880723de1e145fa450d8b122dac2d444d1802e280c2c189c90dfa0d9c51e44b3993a33047d182c713ad0d9ea3a88091eda407c286404b801e012c56580170d8225fc52a8ad3159a1d741b3444780c61b0c49688830ad6117424884c685a73dac7648f6d02a2001c3478e011ace1b0c5a389eb1106111c2e64269876a37cc41b41498eba3b2428d88091ed6328c17982f900bb275c78b404b802e012c3ba815d10420174583863b037220e41d68825151d0176007804b00ba1dd4410815d029216149d5863b191a09a40dc8d5b05a635bc54d81fb10de0bcc178837f18fa29b2169cc79157509a651b89131485052600b93ab1ab61dd42c28ac12602257202ec00f009601743ae814880bb012c410805d0372003c13442a797821f6a134c15d0eea18ec0a48b89175d052613e8aa6821f18ec4ad856480bb017402540d59c36323a02ec01704fa2ab2025c017001e0354025898f160e2c2402e810f029229042b285e70d3a0a9c5524149802e2c1c0038a8f01ae09a2087d3ab15722c0456d8aa5002e263c58385831d2e125c9a4810f14821a840038a8f10fe07eca508923096641da087c5831a7647fc24b901f06ba3ddc080845b11060004361922b05a9017608785e301aa012c2bf805d009e22dc27384a318c600f4552405d802e2c1c02e8a40821f003c06a804b0afe043c2fe804f12f23f94552410f802e2c1c0038a8f14822b6c2c180d70b4618ec226405d800e2a3c06b896d0899012e360800f01aa01749d5810f0292012a0abc87f1739052637e806527560164187901f28ea3dac00f835d17d62bc451b404b93262aec234804b10061c0c3808ceb24ba3db4082410f802e4eac360899f15824c0458786fd009503460fd90f710a5012e6748223044a25744038beb1396017c44d8927142e26440ce8ccf009501969d5806501a21bf49d5901f00b20c3c7b5858317d62aca068cadd13262aec2c18469203e2d2c675864d01a2257450385e880cb005c8b98ac126022c3c37e895c80bb003c02e8065021e1d740ab410f801e035402e8065021e13440a48b110dfa0b4a289c7b522650b4e4d1800728ea11ac7b6901f15321b0c4e5880905e61014540414989a2003ca3a80591eda407c0ab86fd02a23b2428d8771168e2394a538249029235da0abc5fd0afe013c45b84e70946318c01e8aa6821f005c58e8b0f002e1bf43ae899f0b76134409894750a36055c40485850b12273c34e8f0914fe529c0874157802e0bd41798a9714fe302c556406581aa017426885fd0afe003c03282d30eba055a268c119245a22dc2bc8dd929410d86a3a830e85a751d402c82d30dfa0c3a169c5fd0afe055e02789791fca2a9a032c01700ba055c1aa8aad0e7600f403291ee82af005c0078b0f0dfa1d745719173163a017406a94751012490465182f306c222da0a4c48d116d017625d80d5001e1b040a4805d003e055c169875d14862c444c98a7901ae0bcc6678aa707660ed41cd8d5b07822c2a169c4bb05a6055e00b899f14922c3c53f80d70eba1bf417988091cca51d44cc85871b7a272c112888b11360134a5b876513be48d42d4405d802e055c2dd805d09a2) (ReplayFast.packedGroup 6 0x22a44668a070a8a05bc39182230c650c665ea867f0b163efc18c8bf1055a32b2190c0170dc6529c179899f0e6e0aec1909045053a1e7c9cc8b150e46202472782230b16278c60e88eb114e0a14276877e8643005c3608737061a2b0418c8ae319c242b47f185b086333ca40184041822a0104168430f8bde15fc85f94230632266a020c0170f0a431c53f82bb15fa19fc17982f1133e370c3da87fb294e27542b182e31582391c36580410c6e08946e98b2c85c7005c57e90c714fe003c0328a491a62173c57142bb802e0bc443f8fd110021ed44c49131166a2a5a082c58b020a1af46b3426b90522a62126c87f247a537a10fc8291629045608a8a6705c6294400b8a4d14ba29941358763049a20cc00b8a5300ca28bc5328737001e18bc1868a5b0c92192c41a8dfb05761d9c7d08a57059e3754666893d043d0aee52e896b001e165c5308e950576240c48586c3054a0a843d1872685772cd43bd82a1137909ae00b8a4d14ba25ac5328737049a20cc41a819d04d6296c32482f724a20aea135c01714ca20d4419826b14b90c1e1f08de085c7294400b8115149a299c52e8a65001e0bc417183070ec6294c187883286332e547a28988861f005c3178953061b1b745508fe4860f005c4b58a650e6e20cc4a9863f0c8221fc41a82f7053a0a949288e9d149e29843e585250ffe01dc2bb806783f2019a17bc6df137a238417d83e7011a3e9422f824a85c7005c1788115149a299c52e896b14ca1e140dc879119b21f2c2b18fd114b6254c33f883713aa1b3c0ca89fe85771134527426b92d6003c2cb86c101fe209c74a424d802e29940d7c827037105261f386d5125504fe33f8d3e822b431c52841058062240c5c140ff833a1c8c91a82a5126d014e17480188063162c6b38b83194600c416581e280731614190400f807220c400b8039147a27e40078a630c8a27b40298821104a0c62029c01700a6007c1988039147a27e40078a630c8a27b44df85bd01fe272408a8a1b020a04fc4e68c0b14f904fe00b8a3d0c8a49e208ac0ff0072272400785bd00a6007c1988a6313f227b40828d0b13da27347bc8827002e28f4089c6451929041600b8a3d14c62b5c50185831d2e3b8c426893d05ed03fe029801f0162014c209801e80a700e44188017001e00e453189f900a6286c51e864513da26fc07f89c90ebe35bc5a58587020a045207fc017001e00e453189f900a62ad451e864513da03fc089837f027e3474135413f802e325451e4113802e286c51e89f914c619144df9279139903fe00b8a3d14c6332c5014053807227e40078017022612ec51e8a630c8a27b41788053148e03fc4e68d13035e013c2bc837f08e634643fd8d27049a4b6c83085632556078436940ff937e298c06b80ff022b005c51e8a630c8a20dc1d9901f137e3f242864053802e28f44df89ed14c6044c3228053022a27346858a030b06339438c85a0822b005c51e8a630c8a3de441b83ad0bed014e4df8a6309a2342c4e68f79104e014a089c017147a298c3228413148e01944e6806b01073e8464a406b95ae3e145014065882606bc0894053802e0d5c51e403985c6005c007805303a2007c01c898f160e29741ae8a410aca134c003830d18162a3a01cc00f00a6074400f803900d6020c05893ab06ba019480f800700b2030432283091f3e2fac5428c0b146d030651f8c0b151902c609c84b900a1020e00b8053001e00e400f81d100d60d7452484b9002e2c3c37e8ac106ba292457e899f00ca4cf46058223060e2a5c09f880880d7005c0ae8a6512d6296c5338a530c8a1d8c234905128f6298406085a9106e1e4c73f8199168e26e452f4053802e003c0298b07222a2bd408a8a5c80a7003c01c814900a61dd4410858505761d6c035886e80a7005c007803902920aec04180b1275611a40158053163a2c3c57e86fd031a25744038beb0726191ca3d42bb85a2014c3b18a9a8107003c01c81490106014c09087630c8a41445618c95006e209a029cf6d00a600ac1b04053900a014a041c017001e00e40a48b1d15822bf4730808314fe37ec1378c8307a109be00b8afd163a37ec4cf91210fea2b8a041c01705e231bc4dc8fb722e6020a0a4c01702ba29944b58a5b14ce294c3228ce508d22d2ca3d81b90f261e4441b88070b5239fc0cc8b470dbe297c4548fa51372293201cc017001e00e40e8826f0072007c00781d1029229741ae82f11482342c0d7830d05762c22186c01715b62bd44f98b068293005c007803903a2007c1aa852306ba0bc40a4882110d60ffca4784df074e418468c8a49196229120a4c00f0072074400f852308260d74186814915fe2c4452583090dfa342c6d78808829300e400781d1003e148c209835d0292191418483671a16290c4b3875d0dfa51ec80f830f1012088c2ce8f6d1d9227f44dd43678072003c29181d1003e0d742098149061219144ad83670eba407ca3d8baf0f2627f45a343678c8a2b742c18f9e8613191418492888293262c51f8af71a161bf49af814915b10c3600b8331163a2c3c524875d0dfa342c890917315c651444268e1b031a0bde6518904807300e4171ca9d002e09be5698a55000e04d45434039802e003c2918039160e445457a81159dc631ec5474039801e00e4291811505a23db413791b500a60b8c1b04115801e))) (q (q (ReplayFast.packedGroup 6 0x229c2a38945173e0cfc71d821104460294392852106c341b43cb433f9baa211c45643218bde3f948cb87d08487005c571868f1706162c3da8fe5231905c600b8b0f163a267c8a18b15111e2124425848d0cf207244ed892102e22b8c67085d082e3146c4538b9f1706090c0b842d390522a0a029c87f0fa21fdc3fc857700a50b2e37e858b10120be416942bb99be359a142c6791fed092e40383031946275c44b88a91bde249444384f5089d048636184e911ce4f9a08ac0170b164e6444a40d58bbe006c015c7d30d5a0bc43ff8c9b119500160028821002e00ac583800502ba06e400b8b07104a3eb4547405b802e0352015c05b00560454002402b801e001402d802b0ec6208441281b919b620d413e91d280571b04015815c822b1dd441081b91b6a20948cc40659bea1ab483483a28057165c003802b16b220844128a9280b7005c002815d001e20849cc93d300b6005c64780170fa61dd470d858b15c61adc3ad8aac80b7005c41093990eea209454b88e3002e1b043e98ae319c23f1c2648bcf28ca4d9a023d4df0ba101061f38bd31099001600b8005163a010408a8007006b113454c4005800a010401a844d15f6045201ac017155a001600b8041022a003c01a8b0705e2016c00285cf02d6011a002c01700b62bd48638a77160e263c39b8adb222e33340d788351bf6001469f83b310662fe437181e30c92172c2a4868280b7005c583816f008f3eb40d94035808204541428047001e0bc401a85cf02d6016c00785cf0b76431c2cb8f6d245e380c15d82f31bf61b8c8da86c3114a1a2442487b5286634840568a07101222d422183210e41016e2269198806b431c023800f0b2e304c0038f6d035e20d41da8035245e1b0c02d812114e20b2c536405b800e06bc41a83b5218e304c36184bb00ca009c02d81219bf61b8c4d788a50d1221242a48683089a2a2202dcca91462213449e8ebb120100d60238007035e20d44198f6d218e304c39b800f0b2e29d456c8ca10dc6529c28a851f00b6048455b8b5901fe00d457c8803091a2ee4125405ba18e29d41798065147e2d3402d882715f10a1600b81150082011c0078afd218e29fc19f83610b9e2b043b186e31bf61cdc1b38827002e4e6458a87230e423204034822308ba119c45488e912420a1402b436787ce02345fd845f08dd0d8600b8041022a011c19f90c714fe2bf41b08ac10ec6005c6fd85bb133e1cdc1e886e3166a0f9c5fd8a1302762294640878916fa1b0a1b0cc19001d0cfe00b90c714fe44844ea83d0861b005c5718a7f14922f648a88dd480b71bfc5ad87270efe1ef41118706808f011c0078655218e21fc0b7805b0d3a13242ed8361215a105c42886f1145a15f4284405b8caa0c3402d83218ec6113466d405b8caa0c3417886c10e6e165c41980071fd23db441a8b59074e03fc6508803100a147c39482211252090412a805b04961b8c15dc44d27dd016e5388adf067e1f2c1f0805a84973fa46518bf1142622a448293231385011e00b800f0caa431c1868a7f05761e1437194a704961a742ed8361215a21442e98f7d1fc6011a125c01715821d8c53f82f3133e1cdc571832104820294494824b044223844728f91063a221c04386971d650c8600b8a7f17b2233c19f42cb8ec620d4419819d1eda328436187650d0a3be401182cb0e463b4418e42cb999a2fe4165822316762034651890085730c2c59d8808843f1bc479586f5096215f40fc8487008f3ce42dc404180822a9400b804116122c1c08a82f1008e2bd408fc67f0571011e00b90c714ee2c1c007816f023e2b6c2ed83611606005c5838e0110661d6437194a70c7e4d3c3498046823f005c43f8b0702de431c53b868f106a0e9c4918be71481010600b8041163a28940dc811f002e2c746da8afe823f005c08a8a25162e268c58e800f0b2e1b0408f8ae5061e0d9c561411f944a495408f4041802e010408a821f0642220438b836f0f0a1f2c3fb85630a4d0c86360800f0b2e0c8418785db06c225dc54d8aa906cf1d8c5ac4361a15a1f2c40587df1a4242cca6f8f450ba50c867b68e0106c220cc4bb8a9f0c7e0c842c58b831ace1af46e943618f0e0c821abca9b00622a7a190c73705c7064c54f421f8082045410f800f05e20b8c3b183210b9e04840b58db486430bc48638a1d1186211c15c80c300ca2ada171c2f1043e1cdc007859700560b8c2e7816b1b6a46645ac831990522be20b5c78502d606e2171ca1d1186211c15c8b5903262b6215ccdb50c6a1e1415c421f9eda087c3b18e01001e431c178887f02de20cc41a862f0c7e0e9c186897b19b629b436f86c30dc6529c45485390d260fd442484370f6a240c0fc8fd11ab22af210fc6c11eda3804003800f0b2e00ac5ac800f05e221fc0b78833106a18bc31f83a7061a1b7c10f84c90bb60b8c33c86930d2a174c4548c57057e0062171c2f1109221343da83e11fa2348402d935904aa24a210fc73703262b7c4148a888327162c3478b8317e2328c49e81e282df1e140dc87cb1fa101061688017001e01043b18ac105c6005c7f2830f0f6a2e0c5714041802e431c53f81150dc6529c1798041133e1cdc007832115fa19fc5ea8dc313aa460c3da831915c650cc69080ad05c62b04723821f02de18dc36681950325087e00b8c81043d05be23087c50d86) (ReplayFast.packedGroup 6 0x17c007859702a2146c76481471c061ce43b280630f8a1a2c0de8dfb173e2464492884d1b8a0f840e281c102fa16ec108822504863a7c4148249037235dc8338449097a1272121c5910c6a13cc3124225952629a41b589c1087a13cc41386350c490846007805f0eba001402c86fd049a054428d8ec9028e380c39c868b037a37ec3b28b9f1012008c1088d7709220aca0becdc5109a256436886350ae6362c4138ade828f1d74003859716b20c6454640fd8eba1bf428d815114b609341678a571a7e1ce4069c063037a316c80c40bf80be296c05d875d000a016401380bf1e26192c63d8a4e817f296c533875d0dfa093439c868b1bf221245278829259102ee01380051622001402f8a5f15ee0bc408f80070a1d009e00b805f000a003c5328b0f163a034c07e80bb089a005c3ae880720da063437e851b15fa371c33f8bd502fa06f46fd81c514fe0dac6058ffd149209040a38d511db61b446bb84c1004d02ee00b8b0f0eba03f4403906d031a1bf428d8afd152e37e44098087119a23bc05d8a7f2306023471c8fa317aa02ce12280b28177005c587875d0dfa146c0c68afd1bf2021c477881301fa201c83685bb0b2e0cc4090876702fa3a7c78b8287091a112468a8595149202d405f80bb1eb2050c1d083a703c20f848f5417d8b220cfa090c017161e146c4538b9f112e249458a91431b8e14f466040fd802e2c3c37e8e1b10122a5c1798a7f06d63ff412091011052450a069c017163a1d740c68afd15c64c0c58a80d30b16209a07ac9b51aed034e37e88091ed60be400b8b1d133e2b8c3f78ca313ad033600b82f5191d017e02f80cd01a605744128afa81a7005c55680cd80be21a4410800f000a05740668775108a034c0dc827d01ea176c41285f118ba1bf43ae800719fa3934404805920ce41b454282230b26116465e88830b621b0c31783b5107103d613e88210372033437e875d0eea1b04003805916da419c07a88090b162b7c5598a8902fa0d9c51d40f58446089441081b90eea0be4185883929ca1904361888301d6209454240d380be003c002815d019a1bf43ae801704fa2b044108b15133e21a43ba805b100e162c2c9859104b62b8c5e788250be203f454b8a7f0e3a03d41a140cd802e2c3c00388251521017e02f8005001e0334069875d00b22abc090819598b22942090c75d0d82165c22f8a5115062d649ec40d3819a001455340cd8242209c0ca8a67019a048402f800f13461bf43ae800715320d9c525829315ca176c12183d3158632f406984310595034e5258df701a60bcc11084c515010b2e37e86c10eca0b2c7b5880905f2008c223845d092213ac22742cb900e0f42149c6fd0eba0bc443f858b10123dac5c785c705e62a0478b836b092e037c56187d11fc90656066875d0242017c002800f00b2209c3ae86fd049a146c22f81951c020b2c5a381b7037a1a54a5387d1109a0f840e282931052176ca50887f146629a40a1836b06c2032c4e084510b690a4e178887f151229c41b58293164610e20cac45f0eba1bf428d839b14a6293c644836714ae28bc1e9819508c22d1a126c793106a0a9439141958bb6190441b83a7033206541268ec502851186178887f036e1a543e8884d1cc60fbc1498a4c88bf0f04225c3b129c50f06928875d0dfa146c0a88b4713663ee2066c121104e017c0028b1114be048400780cd07364eaa066c00715220d9c5218e011eda264c3b386c107362aec0188add0bb60f4c1e0844b106618fc3e286c311a6281ca5593fd019a08842628a7888971e4438a86c327fa281a1e0c993197a0f043b243d38bb6356433381f9077e093481c43c193260f0440483d193c6088c67e43c193260bcc0118a791f22088426243b98d3a02947958ff70cda1bc20bec75d16da088c0be8c81197a0e4c17c830b088e190441c436790fe0d9a1c9cb871bee1ea2023c5db1d46011a1b3c923102e41da090c05f0372003c1b385db024220cc317898682430bc402f8005001e165c4c98a5f16160e4c0028b0b14be264c00783670bb60bc402f85971ab621fc3608b59192a4eac3178da301461ed43f28b5b057e1854090436780be06e40028d5b0d82003c2cb83670eba20cc02c8b6d246a20d41528ca10772299c5ac8b1687731d7428d8b6505962d6456f436785e2017c002800f0b2e264c52f8b1116162b741c9868f127a0d9a1c9c1b90d822d647b68c95106a4eac6508da30a2a1ed45ad43679ab6162c090c1b9000e3dac4048f6d192a380417c863f02410d862ed85d129be1b94983433f802e1bf43ae899f112e229c4a28023101241b44f1822324c62db20b8c57f23de13743c28962814b176c576405f802e0014532800f05a2005c3608b0f0eba1bf458e818d02e2029400b82431582209c00b8767161e1bf43ae851b031a017c5b687251f221e14290833f036e014a19fc017133e225c453894500460d8202fc0170ece2c3c37e875d133e088411183671026229c19f88cd13c6017c23392351012386c31385170e410d9e00b82f110fe529c34a8a7f109a0dac26283e10f3a4ed219fc017044a088c58786fd133e225c453894513c61e5c40480eb0045090e43f833d20f647ba052c0170d822c3c3ae86fd163a06340b8801715c61d9c58786fd0eba146c0c686c1048619541908c1f24162b046138c5b112e)) (q (ReplayFast.packedGroup 6 0xb4a06ec26b05e20dac10181bd01ba11ec24092690f8601441f083fb13a209e45ea86af0e560d242ec8af31b0d037619882851dca0b4c3828df922ca04843b085170bba091a056c2f1064209a408680ad105213244488b1115fe2c5c5618ae515021c143b0849706760bcc982825b0e92163c2c68245168216bc443894b1b1502b60868005064209a441484bf0906037444880ad16222bfc58b8ac31502380c3b082f3260a096c2268db50c6a06ec74940ad912211ec13482f1015a1e1441988350766113408f80ef0c7e2bdc51f8af914ea002417f8392815b0bc46b680ad089a03be08f8af71d1a26545a18af9156e29d434a870506b103761bf85e1276e03bc0fa8efb0b9a037225fc005064212fc57f8a810e5a1cc43c28c35044236d43308eff187512fe190826905e2001439687310f0a0884419862f0b6e032c61d835114e904360028321097612041be8ee528de22442918b1115fe292c58b8ae515024db43828107097e0bcc1a18809282e09142c7810c8a470014190826928de120477282f10993113408f8e8d143909a600384c91abe25cc5488a8d153229a4549921f109227f4134809b0d16151c28fc7590d85132600382f1151a081454c432185e20014190820310520efc75c915709922bfc58b8ae502da113228bc9c5266d0efe1f9836b1a2e35b4694921901ca032439681770f01080e1f9836b1816270410184df105234a462a8c35077e47ac0d083a4899326541a8c11f08990c86003832115222a3454c8761150a1204772921f199a51bc544432186620bc40038a91151a2a644fe818f1526081608f8826831f3e8c6e28555198105f643485db0d4e08147fa8e530a9e36c2002c00502fa208420589ed05723eb43b9417d82fa00142de88310a3e0014007887f218e291c2a0868706ce063c2bc89cd028a280a187cd0706a105f60028831000a0ae44f685171392001c343851f001e26fc3af8a1b0dfa2ed47f287b5061e29640be844c861f47bc3c282b913ea0c82025c5ef00950a2e46585ec831f003c26483f50bb6431c1878367215a0a2c0c785d30cc6199c2438f390b690a2e17894df18c215f49b8418f988e1bd437881f903e615f400c907700ee0a2c0c74047808e0fcc29184ad24d116461d28ed71f01087e007821f028d0d46178836b07f6524c13983510866037c09490608af300142b9c2b90c5627b228bc517001e001428f8573137d087e43f800f0bb6195434e80fb15da087c20b45738b2e27b45da86c105722d6452c44239392108c2a4d30314b1108e29384228a8f240c6ce88a4840337ec2f5884910961a241004541800a14f64f68527800e0ae2291cbbd1d464d0228fc00514c6145c205851f000a1b6c15c451f800a2afc15c4517905200140cf451594460ae211ac2f102d5005e00b82348a1f005c35f450d802e31d20d6c0170359142600b86ba89e7005c33840e1802e0382277c01712a513b600b890689d7005c61244e9802e3382269c01724150d2e00b834a818f005c06344d1802e4162260c01728ad12f600b945a8023005c008449f802e3e3a24ec017257111ce00b930088df005c8b94469802e4b3a230c0172801112600b89e8888f005c9da4443802e4e6221ec017267910c600b90568807005c95643df802e4a821ebc01720010f4e00b912087a3005c8a143b9802e47321d5c01723050e8600b91a486c3005c8a7433f802e44da18cc01722050c2e00b8f7c85f3005c4cf42d3802e2c52167c01711010b2e00b8a7e8573005c51e42b3802e2992149c01714910a1e00b8ad2850b005c587426b802e2bf2124c0171639091e00b8ac08487005c5714225802e19da111c01707bd084600b87b2838b005c58341bd802e2a5a0d9c829033f005c4f68a23147902ee3c98b74804f005c5838db515e9001600b8005004e29745838825000e2a3a02fd1ef20f60c82002c01700be009c5838b09000a02ec9628d5b160606e40b4418f874a28b42e9417d8372380464a87590ef218fc3b284ef0c2a008c4044169909220cc30887788177005c0138b070176297202fc02714ba005c02f8b0682970a1442441478caa21fc2ed83b88177001c0c7405f800e06ca013c017000a017c013877501762c3c57b8635017f208464a40bb802e009c410875d02ba1dd402f8005001e165c02c80bb155a005c007859700be009c3ba815d0eba2084002805901761bf402d858b15c62bf44128a97017e062c31b83ab16fa0f5c0b4819f1492032c4b48efb0a6219ca05fc017001e165c02f80270eea05743ae8821000a016405d86fd00b6162c5718825152e21ac2c88593100e2c5457e814b14fe0ffc09389dd12aa100a05dc1b91b6a2d6457c4027800a009c553802700be00143ae8059155e294400b8aad0176380c55140bb95461d7437e824d0e72001c3458dc505a62aa2013c01700be0014007802701761d7437e8059049a02fc003814715fe2a64701922f0d8605f4572882913d21c8c41a8223057105f63ae922f1c06001c54c86fd049a01640be81bd03822a041f9882918d22c5c12087bb220107066fe824715c106f600b86fd0eba20241268e03245e018c492877111de1d9448780070b2e09ac4f48b1713ca1c8c6da844308da088c12d93e882fb0bcc54083f30eba01643b28023087a49a20a3c75d000e1bf4126800500b2) (ReplayFast.packedGroup 6 0x7a643f869d245207a432d8c34841b1e6443f82f1201201543da81f310960f841d5836b087107a643f869d245236e41778c048183113406041e3850a091c12183d116be0b4a0ddcadd19822b7a060c0c1035329440d1cafb05a106560198d6d27d5051e61a81a920710306226819f000a00240a3822b01820924142824709a61d8464e80ee82ef001c54c410d904e0422060c009028e001411580c1104e113408681759532001c533410d821245c45274109800e2a445428a89243e2d7c54940dd9f5a487c46f40c185e21bbc32a822b06d601c40fd81f907b101c643f870b07f610e202ac79900a500e615c863514f9002600480391062298c4f682b91d7a1a1c41480551b6900e600488310012209c02a83270571002601c8aa300722abc01c82d1001201c439b804c80e300e41688039032900fe57d8a508073002401c8aff00e200fa04dcc710d8618fc4194071931609ac52d807100162b22038c98b04d6296c0028737025a2adc0588a7505e6001c54686e3294e01c456c80310b162fc4084941718a2300a038ccaf20ee4edc1788bdd1052326c28583f50032365403881eb04361f9c58f403f807209ac52d8007089a2a3201cc00900720be412482b3013619fc01f828719aa18c406b8037052600841c4884d09720eaa01fc0390492026c33f800500122f5442487b507c204b465782f1276e02c41d5907700e20c341bf803e80e332bc9db8071286620a46908be4813700e4004809b0492037406040e998a2068a06ec2871bf20374136824281bb320c86382ca813700e41248009000a04b465793b70162209c33082cb0136090c5e280c1889a06f204dcbdd19361acc00c817509c2113426a8b690379013631a867f099e212449e947b1cfe3aa40f1851d12f900e6004809b00722b542348a670d722a647db844d1ef210aa01cc2f1023e209c2268039149e3c4c863804c80732e6c863803881370bc40028009195e04b49db80b10136299c5128a81000e2a6483b8b8b1b6a1e146948d6d01d2086c0bb83e10c02032204dc18b023e209c226804d982600e45278a4d14c237e459a87eb0136374a01cc00714d20374549400b8c76161464685648013002c004883113f2298c15c820d14c60ae43228a7c8013002c002870f00122c4456a824915fe268c2348a671dc63a0454c901f093e20dc15494d1009a2c5c5a28039171501363b38bed0a420ac42d0400980122a8c0058009009a2a741688a510c8a20dc73f947b17c60e24a688aa710522aa48aa87050f6e371c0dd404d809a294401192fb05a1008e1e682868013002c0048389026a0304476810d15ee296c1358ad926be407c918945110523a3457c87050eb22e1c575876525ea008a0e4cca3203e0edc86a922b0705043600580c1001204d41c482f1000a1c3c0e481e9016614ec08f810d14ad07a63b38441089907260058009026a0304476838906620fcc41480b30c8a339429d88371cfe0aa452b8add15be0e9c1da818f013647ac031876103c213f2060c009001604d4114882915f23a344c5826b14b62bdc4ca884b0392407c28c87590f8a1b0c46981e9018229d417983b7170e274c161c9cb048a2ffa060c38918162ef40608b53247108a6114828510520b4c6e3844c84530bc41a8410d99ca191441b82a91cfe51ec5f1901f29a2043411487050f6e3e8c0ddcb8701ba06ec482858707b60b0c64f422997c619145f68a7b0a4240ac1db85a901ae26aa004c00b009a0024102822904d329543ca82b284530bd4003828504860f4c1438eeb10921cf46a04205950e06f429d8a88809b296c13580071519002600580050e1e0134004896b14aa0acc52f8a4f14c21914672897d0fd61e343448f13022326cc7d140098222001c14282d307a20a1c38289fd1bf245947d18b350242021c40988a707561d8446e88c5113e00241234111950e0ee40de897315222a4ca3d870501ba147434481bb106e3e8c0c78915114a53443b082c7265e2022026c2f10016013410282b2809b1d9c134800704020a1a004c4bb009a0bd42dd83311a160a4c6678d051a060ea40888009045109a63b38a8704031104413400b8016001410089ec841b20a402a86da840320c44e48a630b7a14541008a0310521522100c5151392298c5da82b90406291c4148a5913fa37ec2a381bb9c06026c28f40dd9c06037205cc0b91b6904367018b0b14f203763ac809b04021b0a059c28507a63714169400b8016294400582d100162abc0058afb154620a44368ef6815b2f5433f86350419002e178800b14ce0acc52d80ad14ae333408f8827202502b60058a5f14b60acc53382f1015a293406e8a530ec2047c4fe83b71bf6021c44b881311de249446680b30712209c53090130e0a330464e809b092213c464f87790f1e3dca059ca4d14be0acc5278ded22e20f9c0468e390ece3b3c05940dda8de0012056ca5b056625ac17880050406293c08f8f1313fa37e48b288a9015a02d64138a60815b1fac04d86de80170bc400280ad04920a1400583d31b8a212416987b50f323b943fd8c3908b2158c12384d30ec2131a005c0ad050a09ac12482f9000a037416582f3021a0f9c1d583ef07da51bc12388290ec20b4c1e8870500d2370c3a2880906b2021c44b800b016a23bc4928c9f06360a847b9410d84d62f547d180ef904e))))) (q (q (q (ReplayFast.packedGroup 6 0x21fc2bf805282d318ec9188d671d2e308441b40b794be07cc43f80050456294c6448a570d5202162ed80b6807f00f4004802f000a1c3c01f82f502d2001c17c8285050e1614042824719122d9c12187091712068c40a82928347035c7bb8d03063611944b2408582d2001c0f9887f0afe014c042879923dd05a60f9887f0d8208ac0038285048e322412184e90d5202de3ee8bfd0de900fe0de803f02d1014e35485e30df100fe0de81f310fe025c002822b01821aa42ed86f50c5e199c8228837186a0bbc1d381a318ae08f42eb403d833e00bc0048005007a00fc0298249016e0aca10dd04505de199c61a8d291002250436b84b71fe902de1688285048e322412181bd05ea18bc10d80230b0a2d9c64685a30e120a4c06580b71cba0b2a10dc1bd0cce411461a821b074e21fc02a82328437353c11083e280a700fc01e862f0012086c4b58a6714be293c5298761106609643c28a5100a6298210dc03d005e086c004426d95221d84542421b800e00140b4820d8cc62ff20d1c87f248d00fe00480050456083401f82b3010a01541684085837a0bd40d1403f801200f43178085007d08360048005005e083415981bd05a208ac1438585050a015410d420d801200f4317820d14a20014115859914a909664198837076245945f4420d800e2a0c042cd1d23dd00f6017803d010a083415b8a66841b05dc1068229850a090c6448246841b001c060ca91151232245424085810a294404282d1010a00f401781a923a600bc00480051f02032c00b8ded0635005e2ed85b109063a847c082590d4a005c61f85070181021601e802f00120014387887f010a25ac53382b314be293c529876122ca083452a8b93197225c41d783b117d22fb2106c5db1f0216c47508c47187e120c28380c122e2005c2e84085810a05de0bb8248810b00f40178009000a021414281bd05ea08341438b670e0a0154169420d850a091c3b082f510fe176c7c085b11d42311c0658c3f0906141c00c80c105d20b4c0ca8051063a4ce46604085801200f401780850353001c0b4c97300162a1a042c87f000a176c7c085b11d42311c61f84830032141c15f80c1000e2a4454287611c020212060c7990fa21e0c1489192810b25cc548921f15261c145f48168807b06a40428009000a08ac0178055007a03045b28a668183030412481e99532292c0c48ad48183030417a800703470a14121828726360b4a060ca89243e2e0a042c009000a020452880050012068c040c5e30afe21fc7f586f103f2537c61a82e91b7100be226802f0d0e14f4017c44d005d01e643f86ef20ee248a017c10d01820024017807914a2295c5278005039229840408a2f025609c4526408194ae0acc4b5800503d2295459f87eb246251447d98ca3070626cc3df884a80f31b042dd8079145e02041388a508103293c6f68a4d07ce3e94668402f8012030401782d1001203040178afa80f3179c106402f800a00bc03c8243010a020414980b105960eac456408180f2001401781bd010202142378219837a00140e482d304860be443f870f0162248c16583ab074e338c17a941718a2353c1cc8893053e52f2042c87f0afe312c6fa801903e61a8c37b865b180a30d47584081848600140968081052602c409582ca81031954096887f03f63cac019940527d61c2c351872f096a0864a13407980f200bc00281c9000e008c476901f152644a454485190eb21b0c06c8081010a151c1388a6880f3001432a802f000e2e6c1388ded00f229a20f4c65510fe3cac01986a31ea101e65448d89025a2a140e48a93195e21fc17893b7032a062c0fc8a3322d622b41a183f90482151c6ef8c7111bd00be017800504e20b2c07d887f03d20a1c5ee82f11936006417581f3052612f45028221074e10dc03c8d2c841b428c6358416805f0014360887f03d216ec003827114d2529c371802f07c221fc37782f1276e52840fc8c8527bd07a634e86551e56176c7c090ad082e1bd48d381f9141907264638799263219aa0dfcef7203e25dc5358aa922aa0bcc37185190eb22e1c4e982c30d85030622680c1021b05d412440c18182067a06ec87f05e2037c02a40c18182002406e81c903520014086820d03c50436360810d12d6295452f8a4f14ae2cfc5298fb322ca48c424b8e97194623243b088131152225c06c9349119a24b41d781bf0ad620d426382a308b60f1c1cf41c981ba030400481a9000a0724159828508de06f40f4821b85a61c1470d41e990fe15fc3cc80551b7207cc35182ef03d1072643f80050afe07244b58a5514be293c52b8b3f1f66328c8b28383053a1fac6028a6100aa07cc35186f68393001c43f9129152225cc5448a87039229a410d921f10961bbc17891ef06d60f84223421b90fe15fc3cc80550e5e07cc35183fd258207a660286f681bb037452881a301bb16ec00486c1000a209c0f480dd14be293c529901314c21c143b08743092a086a06ec005001207a441380c101ba0a141438247037a0f4416987050ec20bd43a2824103d221fc34e82f1045207ec2f3837f0dea4e6c602422980a20a4c13a82211a05086e424884b22ca0fac34d40dd800a00240f488270182002443f800505e2086c3c28c3503f2037210dc2f1001221fc804886705ba0b6ca50805104f209d41b582210046001c6f68d031465) (q (ReplayFast.packedGroup 6 0xa6004815d104a20843ba802900f2298c15c840b0d0e18d41d68839057101e60148005001251bc033886b02ba20843ba807905f20b2c16982470eb60bc4142870500b6164c05086b510aa355a050c76110d64aa405883e1219e215c05084ca8163277442e80190f6a06dc1ac4029800a0024a37886b0d4e00a42ed92a90ba2025c6d887d9188e199c61a9382812f20541c24079800a00240ae886b104a1dd42ff801680cf00241ff882510d60014178836b086610e418c81ab276d00fe1dc8a87130a28ca01ec4a30d9100be0038b9b151a2a4c544867b02d9005e7d68db5151900260048aaf0012019c1c480b1007e00f400b8737005e0b4403c8131016d0026017803d007e025c1248a6715aa18ec0049316812f019c1c480b1007e00f400b8737005e002403cc4710316304c3478bf10326328c6b3893d1f0637bc156890501d222a2004c067001201e40024067816200fc01e80170e6e00bc033813102b647e4086818102e9019e04b8ded08e2062c3478193004618a465c8066830310ac0d48a5482b7002400b80b1005e00f401f810d000a056c0988471004610ac10c82b2816300fc01e8017005e02c40c0818b08e2222412b8b251aea0d4c24692d4831711c41218a5714762b1431d8c8c830302c400b8889164a0dc46ba8d9282eb359c12140238046295204bc24903d2299a01fc097007e001400b812d195e00f439b802f276e062c5578c1314a20b4454d83570eb2026c0828a9e812f001401e8017001202c40ba8407012e04b465793b71112095c5df866703da0d4c0ed801282eb18b400b40b1802e00bc4dc8508807f0014004803f084e0014004802f002e00fc13880b1036e32bc9db818b007a019c0ba803d00ce304c6f680050012005c0e4887f005e06043da90090f0a4fbc41a83a724a621e448183e101362ba45a687eb151106064998b83166a2a22058c36703921422033c24907560d8201fc005002e04b401e8009005e00fc4c4887f195e02c417893b720121ffc33381f90aee0064306806704aa40e46f69427125216b424682210b6e032c7ef83e118e64db46f78a56807f26243a8803f0ab6183201fc5f303f621fc7bd91cb030215dc9b392c0807b00140048017005e00fc0cc94f1007a29448ab819505a100f604a8c43007906665ee812d0bb642b4a7880950d520b9417585d300a20e1c6e78f4483031cbc1f19038807f0014004802f002e00a4a78803f030209245338ad5149606242138a9883030014a78805300521c3c0c0896b0566294c52a863b0b0a168c41b81990aca168469d883313fe0aa458d898d0e1a2fb20c0c00529e2109c00294f100a600a40d481bd050e067c0c0829304e20eac45882ca83031aa404a85e71ef606043f48d20833f0014a78802903520a1c2c281bd05ea00fc14980d70b4a217c681403f80a6025401ed0eb030100a65ee803f07b9005e00b8831002e27b415c803d005e002400280291406067c4fc863b19ba035c03c89cc833f00f40048005084e08ac0ef40298012005c4f6803d005e001401489f900f227340aac0d7010b25b415c408190522962014c005001200bc01e80810bb60ef441480290cce0962014c5db077a08f443f8f81188e16c400c83f509060ba40aa806723e2164200bc02f0052005c0428aaf154e2a7c6448a9a810b00a40178009000a2944168822b12ee065200bc02914a2005c014803d005e00241688085033d005e00480170bb60b94014801a80ab0494203834c802f00a4557802914a20154014803d005e00241688085002e067e8ab819580162a7200bc0050036083400b4085800a04c42028085016f10ac54e4085841a065202ac02914a200240028029005e015416880850c761614a15408584562a7202ac005001200a4115857f174222dc253801900aa2a9c16881bf153901563cc9094805300f40178009000a00a45338055084e092405b81df010902de124822b010b2b5431d8079262d01560148005001200bc01e808114ce09240d18ad50c7616146468079149500a601e802f001200140148a5f00aa295c644808514a50156159896b07120024002808114a602dc1fb823d034e015205bc2b3000a00240408a5312d60e2410d823300ab2954517858512e232e45c9948313fd00a601e8009016e00bc0cf8055007a09d4014822884eb067c01e8009000a077e43f86ef10520bc483b82590cce07e493881de84b31bbc61a8077047230aa0efc2f10dde21fc00c93b70aee2d7487d4055807a0024002842700a9069e35481f310fe179c08d91fd0dea077c2be81a709e508f635481f310fe176c3ee86f5299e2c7a02ac19f007a00bc0048005047a0a14123876103460a1c2c2807900a20bc402a82d3170e3304179824105960dac13c423d833e00f4017821b005108ce43f81fb070a0ba46189270805304d431d85850b4600a443d421b801200140d1c5db10fe0d9c178821b188e3a842d98067096e3fc20cfc009000a021401e40b7884e0012042c87f0dde47bc1788fe520ee30d43da83071095020604085e3045621fc37782f11fca13cc0fc93f900cd00f601e819e807f1aa40f9887f010900f601e82d1007a29440038a83007b043401e802f00120014387803f12d60acc52f8a4f016e295431d816914ae014c5298761172620cc12c8837075e0ec45f6405383e6) (ReplayFast.packedGroup 6 0x25ac5338a5b14be382452b8017145e0bc4005805114a609e424b876118b6362c120884d02021d2449e8a2680170014004800714be005c533800b14ba295c52d803509023b94011403594ae296c159853b19e5005e52b8a5b1c12299c002801f066204c401a801714a500d6533800b14ba296c1be826880170acc4b580fc800f0024002835d000e28ec51f8a4b148600140058023a6061532005c00506ba0a4c4148080800f001400f800903a20d7401a8047010a001c1248b1115fe2b546d78097162d001e002801f0012074401a80850166001400f81d1006a0024042835d008e001c0058134800f002405080050046001c5468a932252025e1848b86810b0d74023808504922b540bb800b80161132042c35d008e021413582870ece0802042c35d008e20a4042400b91da002a042c007040a2a32023c331077e0df402381770212019a023c37d077e0bc43cc8ee51a521cbc6b684832432039411c93b7192e0a54a3187d11d36043201ac00506ba00240e8801f001e00d40a682931486290437e875d0622396c0704035808e09245888aff15862b940038fc10069011e9d5835d0662019c02391270372356c188406787a6090c1428017048d011e3b38007008e2a4456e8abb00621132023c3310072113405683d5156d00e654491c1150a005e62d84a88013002400b883113da001400f835510fe03444e682f101be011c377815b00ce00e402889f9268e247c06b94df003201dc0428577180a43ea023c9ed057200141aa801f01a2003c0238081800e2c6200bc009000a007c1aa811910fe0344178801714ce0acc52f808101ba1bbc03392c900a24d1c48f886700ee1e140fc88de8103299c159896b000a0d5400f80d1001e087c52e804708be2c6200bc00506aa002408c887f003e034417880df06ba0a4c4b380170dde056c01c8cf300ce01449a3891f29be006403b85650aee196c87d40678afe178c8f780e9051e1cac26e4039845608543f04017800a002408c801f06aa0344007804701c10026002801f001227b40338017139a20c404080390406055409a40398012298c00b8039010300144f6844d0a4e2c6200bc067001227b4002801f002e20c453182b918163af4343401786aa20c400b80cc80cf002453185bd13da001400f8355001e26fc418857300ce025c50d80391ffa22ac040409781d217741c78b7f0ba215d404b4067a4d2149c2c4403d81d217742e88ea30d65005e08e8c96801300140e882f10012005c53382b3023e296a00bc009000a074400b82f106ba292c51f811f052500260028355003e019c00b81d105e2056c0ac8a6714be02d400480510c164d1c35985d10ba604948a44009800a007c0e8844d06aa0bc40ad80e90012049441380f908ee00f428083fb00324cc4129939b0e5a0a643f382de82b7093ca2e400980121acc2ec40b5800a0744178835528de014452982790ec2090466080b482b3005c22680e1000904363cc842881d3128c25383fb24d1005e033800503a2007c1aa811d0012005c53382b314b60bc408f80cc802f001400f81d11816047400480170262019c1aa80cd01d209ac4c58565159103a60748249050a0a1c6e187b7088103a6002801f0662001c0568a98819b269c178811d0d66176471e83fb0aba12b42a787fb186a05e4407406780ce03344b58a670566296c2778740819b0014007801703a2007c1aa835d1482292c521875d01c23ff41208cc1016f20a45224097824a19d2033c005003e0cc4033896b14ce297415992b51626296c52f824d13fa01e40c780b480f33c4c6fc873880cf003c00b800506ba29041498a430dfa1d740d78310802f00140e8801f06aa1082004c1d1192e007a002c017000a00242ef801a80b71f4c434857f02c637d40c240298ec20cea002c005002e00240ae88210eea20945538aa9153e2a0c38288e2800b005c16880090052209400b815d000a1f4c5e38bdd1f8e28540ec8815179e01e2002c009005221a441286a7002e057402d8067253a01e400486a7000a08ac8554067801220940ae806700f32a7454181891469019e0048005045605f202dc0090052005c742801a807f18d4564402f986a186403b4029802e0024412882305a1005e00b800910d60574014802f048600fc0158284807f1dd4066805a805f00a4004886b005600bc014801700ce00240ae88210eea20946f68033007e025c604807880670bc4a50837f063e433a017c029000a08ac00b8067001205744108775005e00cc41280970143001c54840979bda2e1c2c58007151100ce5858adf14f62af44608a44805f0bc4435803302b100a600b8067001205744108775005e11c4014824305960b4c13582f3170e24c4142402f801200140148097005e0a1204bc00902ba019c16582f30eea005c121805b8b1620845c382d2805f04b43ad402980121dd4410815d002e00bc4128008802f00a4004815d10421dd400b80a1012e016a050c0090d5a53c203cca910e0a01e204bc009002e1a9c95480970052019c422815d18ba20944108775007e02846048a9081431c14003807996ce2a1a01fca93159e1ac46624017805200240ae88210eea00fc00b805b850e0b4c14285850e0a016a01fcfc50eb5005e004815d104a00a43ba8017000e00fa00bc00902ba2094435877505e23a0c0bd8785002d))) (q (q (ReplayFast.packedGroup 6 0xbc405d814d0f0a1c8c8338c8b044234cc6a482728177071414286fd0662123407487491e2e091c103843c8113001c0448aa7154a1d748878aa5154e01645578793150601e45514089800a3a8c05d93ab05e203a4022811922ae4eac003808915ea2b2c88a80b719ca32543598785027e1762044c75d15222bdc566925119ca19147898df91cfe48bc36f86c30e321c6c38888a901121684425880713960b14164821681773a8c0038059026e2c4456a8aff15322c2426082f11e26414437e8833192a09343c280bb129204f40a6858519aa1594a6083970b41053600281cb0d6617442ec860b027f04943e894ee827b1bf424680e90e860b54561853f0f8d04de00280070096016409b8b0115ea2b2c88a916519ca3c4c6fc89fd106e22a41d383af0dbe148451085a8826f001c0258059026e2bdc5668ce520a208040dc4137800a49441788ea301ba117c03c87b51d1a072c3598ac9026e17442ec860b024a00642ba813b8a0a158209bc0050dfa0d9424680e90e92014455b82412271012e0238a91150e2a341dc8a8f1d9233944fe88371a960c5ca3d88a4800f001c02582850492071437e875d037a0be436085bb22ca146c09b82cb05f6275404686d510120914680413785a2043600285db0e2502160028237045e411449a4081800a0bc41ba85db24b230345e1857d0cc61cd447c81f3188e44cc68382728097001400385db010a012c7e680812756103403a8093021a04665008b10821b25dc553810988be2a92040c109000e176c0868b1116122abc00282f10101043602c8109000e176c042804b0b76043401ac03508be3d3c53b91a105f60f9c046813b1c9a2e12086c5db008229e2084c005000e176c042804b1f9a0b941b28109021a4eac206857f06f208dc1c7801922da08b4047410d80b2021c5574109800a0d942ed82e51d46024ca6f80190cc605fc2e8856f095a48040244087800a021c22f87131549021e0028713154d02160028a91151e2a0c1788713010302042d8862f208a20cc64a83c90f0a21649254081800a1d7417883750dfa116483387250f0a06e411091ef04e63c1c120928b12124402025c005000e176c7e686550d3a47442d985b10096020404293ab0afe043437980931faa07f2042c5db0caa16c422c8085104e2792042c5db0caa16c422c88270372356c8c087210c79020634e82e515da060c2708827188a13e422a404b800e176c32a85b10d3a2a0c43f8c47014a3fdc61f40078b76001c025806f85f20a140de8249038a09ac16583ab0eba1bf417d83b717aa212c5fd8fa31bf2023471c8087102604ec5c288ef119a111403f8f350e49012e00380d700960424042806f0eba264c0408b10810b02145848af51fb229da042c059010a0ebc1d8811116222a0457f86fd05f648bc81081c110121d943b889e3129a20ea088c45f15ee19fc0da4109800a04249d58093021b19747aa4109800a0dd400380a1904e01646ad80a10c862c2207ecfa5196903960c88d9081c3001407890e70cc219745b840d7952225cc5348a99151a2a3c37e875d049a146c6fd8b470c96325409f8826800f001c1428249038a09ac37e875d031a035a06ed101109609041f08c6881af09240de8df9066204841688005049203364138bd507c22fda05bc04716122bd405ac6350e81020622f804d809a2bda003c00501024eac02c83650662025c0038085074e0ca40258049016a06e46ad80a1004d02d6002809308f2140c1fd8bf6800f001c54c4097812e012c002805906ca024c28888270372356c050883516022c2458183b1075e146c08840a1800a409c5858b1715f2093403c4097800a0d945479027104e2a4a040c0810095021641b86350c822bdc4c58aff07822bd2040c0050bba024c074803d08fa2dfc2e881250cea154426e404b954e25dc5528a83155e2a8c3ae925100f1011e1828004806b0fac7dc40239f66036200fcdb5106618ec564401794e214ec537400f8bc603a4576400b8d32395a003c0ad151900160038831000a0464003c005003e431c0028007023220c2003c00b000e0014132801e8017001400581d11061002e002801f000e20941aa886b07fe0bc4a478439063206ac22380091c3e07fa004c2f110d626c45908e8323ce33e2003c005003e0d540038017001620c4178887f0012037437781b110fe30d422381f907f604dc21d4009800e005c0058009140616f44df800f143606cc43b400f801e27b4002883110fe0bc45018bb50572007c1aa805f1fca47bc2f7804b14b22c6417a83ad0046028c317865516f2162c34783e11221008e002835510fe007c17880df061d002e00b800b1061005e0038005003e0d5400b8a6714be00d408c82f110fe011c06e86ef0a9a008c7d183e1087210cc22381f9044647bca694047800a001c01a811910fe002400b8a57145e299c52f800f14ba4ad45898ec92482011c33c868f0caa3fdc4138b28808f1b040028dc514c2017c529849718b604f46c54035800a0464005c00b000d005e003800506ba04640058a43000a0464005887f05e2007c1aa80170dde0384011c3f305c1005e002835d0232002c0078a410b2e1d741ae896705261b040708b59016d002e43f82f1000a007ca50892303f604dc1fd40078012001c2de8a631406108c4f64007801200141aa81d1000e) (ReplayFast.packedGroup 6 0x37bc40494c1093202f2026c2fb020e20242c7858d169a05947af83e5048a16ac4eb87431baa1ee43f1404b875e20e2011c005000e01340118b0116122a3c56d898f14ee0584178887f0256290403e8045248e2b2c846816913aa195c2be86791515008e023804d000e008c58889a315ca2a6454086fd0eba0bec404824d0b1603d41228b3b11ae3e9c0d78b6c80470134003802301ae008c037804d000e1bf43ae8059049a3b2422f804a804701bc026800700462a4453c8add159a042c17d83e71a821bfc495402380de013400386fd0eba01641268ec90a36008c360804b01b2002c5a383b11e2220dc0728a6e80972a245349129150e042c61e40238eba3b2437e824d00b2001c0258079004501be026800700de022406bca9114f2184c56e4089800a001c026806f01121d7402c845f151229a403e868f17ce28ca044c047143a230c423919f22c60e44044406f800a0134003806f0caa474406b8a9114f22b740958a4281af01bc32a86c1009a1bf43ae815100b2146c09e80d681b3034453840d7800a47440038a8914d228cc8b580d70bde1b742d981e101963f0a06bca89150a4e5481a84971eba211c4168b4081a700142f781e480df013400380d700de021e88f81b480df001c04f92510eba0e443db882700f22be2026c007009a2c045848a8f15b6263c0378acb02d2160c788916501b21fac4138b0280df001c0268a8f00de2c245808adb19122ae406985ef131e021a069c04715b61a3c4c78af5011318d44be406f800e013456d8a8f16122c0403791651d2e002c44b893901a6022206dc5ef0e25034e1f080dc81130014360859706c606bc10e8833106a14441d8865080df001c56d8b0915ea33344139122809b00141b1800700de02244c98b1115ba013456692310a76160c57b8bf124a23c444d980d91ace213442587bf0cf22c2c43f8b9700f61bdc87d81f31b1d013600283631bae034c06d93ab012601d4206804c81b7001456e8363204e064a069c00506c6375c56e80d327560bc4049857b00ea14442068af7223e333469f87b524a2002c49e87fb196a1e742fc40d3800a0d8c813882716150226023806f000e1bf43ae8059049a022457280d31b5e2b54a60880908d63c4418186c316d62e3c06d83db1456278406784f50932113a069c005000e0224572875d00b21bf41b19027162e034c00283631bae21fc5cb8d5905e2037c0a640d3800a0d8c8138b1715fe48bc05c882681131d7402c806f0eba1bf4126807902a204fa011cad915924d7c011406f800a0d8c1988007152225cc5448a990dfa1d740a89027049a2a4c764924100de02248948023150d0226002833100fa28cc15d882680df2a244b98a8d23822fe469f80d31209018e00283750d3a48a48f7803597be3012003c00700c62a940038063155e001c0318aa70112001c0318a830b761d7402c9251006a01e40688a6a800f022400385bb050a06f412481c500de0a1c16586fd0d820bec404858501a1018e04485bb00c61b0407e8b0116122a3c4c78a77006a03461f382fb01a2275207ec0630d820224003811116222b544d18a9915021bf40ac82fb037220242c280fc8223018c3608089000e16ec088899315222b340b19251019e15920b1ca9114f20f9c17d81b501a33e945fd80d08223018c0a881630d821d7402c815108be04dc0dc80fd8d3a03f4088805102e3001443f81b906ea0bc4097807b28d605520b1c0470dfa1d74126805900c602240038a8714d205b40b18833106a193c4de416d808e25c418a896c82c7001402381b90f0a1d7437e80fd150a33a40888a3300a2123c178812f0a26187a088c0050d3a21fc0fd83770bce01ec37a40fd800a1a740dc887f0bc615fc029833d0df20554217807a80c7011c044800700c62c045848af5151e263c53b91a1159644548b28dfb13fa0bec0468e390f6e20dc19989fb095d018e044800701fa2c4456a8aff13462a6454086fd0eba4144789922f05f6093403186c3038220244a7883b139503f6044800702222a4457b8a79159a49443228f131bf648bc73f82fb01f9044604480070b761bf43ae83911d92093428d804b022201e453a916305f6034636a869a81130344003828701120b441248005050a07140b185e300a6462c0b84163850a071437e8247087a322c1108785000a0d8c14282f1098a09cc1e8927481a3034455280d1155e034455380890d821d740a88059027e2a0c068c089000e03445848a8f15962c040028ea3131e0d8c43f82f101be056c00c8833197220d429c864d184203764138fa316050346003808902ba034406e415da7563a8c02982d881bb037456640cf8b0a18ec4b694c1019e114a06ec0dd05e2056a06ec047106632e441a864d0c9e003c48681a481a300141b180890d82001c37e875d00b2093406e8ad5153205640d780d10b0a18ec52594c110120c0c229415b800a2e5c43f836301be05520acc6fd0eba11ac419863b026d05563c281b9029b1f443fe40dd8eba054402c80890d82001c06e813f88be04f60d781378eba1bf41268833106a419c1d88ca108c61b0ca258a2a81bb001437e875d0a360d8c1988a87031e21fc5cb82f11526037c1cd87d121822a12044c00701120b441428249038a09ac14389ef01ba209c1e840bb800a0d8c14281c50eba1bf414385bb1d46)) (q (ReplayFast.packedGroup 6 0x356441981f90c5e18ec4d08ad5150e507c537404b800a02448f740298826001a00bc005002e1dd44108029003e1e1436281b8805300a400b88210eea001c096836e8053005c3ba80070052007c3c294c48053001400b8821000e04b40dc8029008a1dd42e7861d004e36d4419804b05f62be4061860f1c5500a60238007002e1dd416b90810e2d005e00b802915ce005c01480070956306c3ab87b5048229ac90d9089153100a60028017000e00a44dc8de5253100a600b8007097604b42e7809f0052455c4dc917d037220d4554819d15060ebc5578aa3099a463c324893d0f7a287a04fc5530009005e0028007013e044402291570206045409e88f7029a005c57f8b0915022b542348daf2775005e095801714e9040e002809f000e04440228fa111ee001c64a81b909820ee48f98e39020e040c6414043800a0d8c12e880b18960dcc25280431719041e51f8ce51471027e0028007025a044402285cf22ae045409e814d013e041c17d812b169a3d7c57f8b0907ca3c4c5128c9503722c5c32488350dfe1fac1c586df0ef61dfc2a288a8813f0014003812d0222173c0229157022a04f425d8a8114ea29dc6549251013e48bc789893d143e1ef43bb82aa829b2b9456c8adb14e21dac9288df9245e3c4c1f38fa50dbe2fec454413d949628fc5188bc51475045654c8a33238229a4544884919ea37543da848d179226d2088d245000900a600385cf22ae04b45258a33148228fc51d800b24a248bc789841f199a1b0c4818a44800f00a400382d0816313ac12340ab800a09ac2a9804f050e16147c584ed28f2090a003c029000e06f40558005050a159c16582fb00660a4c435882105a61c1417c8775133a09f49c582470512090c35392a9170e393c2c9825b027a0532055c00500520a1400381bd022a091c4ce826b0ec220841698705037a0be43ba81c509d6096c7e0824301560444165829305f62e1c7278593029a0f84002886b06ea375c5e181ff1b920254058414d85f637fc1a081030b550456002899d050a050c002886b10420b4c3ba82f117ae314c1658403022a0bec6068bc304862e1c1e581ff039a16146e485d30bba0a1a0a1c045000900a60a1802901fa006a0a5d05b0009050e002899d005104f61f080b0813b159451c404d95b2162c430404b94d22aac5464029813a4ee404e8aa7000e208404e81b900520134003877500b22a0c5528a35153a127402580ce809b00a40038821013a04f46ad81b90eea050c0a6814f029611c4026414b90d21a9c94e814a829f053c54182fb28b220220a5c6a710d220843ba857f2452313c2868c6503e20a9a0a1c1b90eea3a14238880915060c045528a9d093a419c235896d11fa20e2026c2cd101100a600388211ab6027409e813f0eea211402c814300a2052c0ac8029009a29aa014ca6915122a142c5802882b320840dc815904424f920acc00506ca46fc195833f01e649b20a5c8690d4e176c5e785d119da50b40ec84ad259a0ce41454143800a21a409f88450afe17bc6b486ab18fe35ac37c8237249207341eb8bcf14d62a0c026ca9f009a28d209fc9a5000904f6003836f0ee9027609e8007275609f404e813e827b001404e80071042356c0dc877502862a44566813d0b0a159c44a8a788287001c41081b9013a052c0a1414f94de322c536414b800e0014019827d05e20dd42b388211ab61dd40a68b6d044209cc12087450f6a0fc40a592db25523f1c33c8471253e22548d9414d951e29dc7d58aca829700141f8826082870274003813f904204de0dc801f0ee902760038821013a2c046ad8136827b36d457b4137800e20845858a9110d61dd403c8a7905f62024810858b15ee2b7420c8080822300141bb80108157001443583ff015630bc208812513ba341a04ec007104206e43ba809d27561d7413e8026813b001402382f106ea001c03c886b1042356c0dc8775106618bc31a863f0c82016441a83a7282a10cc0e783e10802433c29c810b075e1d9446d8111026e17ec35590170de2098c04e834505f639b47d38b6d15b504de02c8af510c2258453a4111a24a0012085c047151e03d612689bc80f3001461783ff0ace21ac5eb8bc30012024c0a78734800f01e4557800500f203d48fc800712ae4552080c6c5000903f66f2800481eb00146f2800681cb209c55440dd91da25fa06cc84b166a26cc3f58a7a81af001443f836300e607e432d821d0e160fea05ac537115e16da044c047016901e60038023933a0012003c02305a2008c5578023154a008c5538023000e1bf43ae8059049a01e45418a9f00161ce47888a9c80f30014011875d0dfa146c764824d00b20544003808908be01e409b8787153e002c454873911d20ec441b862f033606440cb8aa323a228d40a1810101ae201c2e091b7073e083c60340d78dfa2024a60821313ae0e743a188470b8902265418023800e008c14281bd0492071412186fd01120b2c05ec2fb0b7e2022044c023038a0a1437e8007048609240de82f901120a1c237880929821d7437e92410606328ca4891650966257c1254089800a008c0e282850eba1bf400382490a3601bc04480db045102260038023038a0a143ae82490dfa146c037865510fe209c1e8814b03c501be12181bd0492002c1429165038a1bf417c826b07a602cc98188270b16) (ReplayFast.packedGroup 6 0x3a44ce8ea3007a1acc2ec8125003214e42ba802b00861ed42dd803715ee2bd457f89951d9211d44254043800a00ac17887fb0ac20c2c294850116e249bc8d3403783723c4c64a883508d219148ef8649075e37e44bf806880571f3c09d4029808e290c5258a41147e0d7c51c88f30c8a51ec76488a4803700141aa80930af611f41c78efd0b6a18bc4208048802f00140238007152225cc54c8a8d002e29a44ce835b293e2a3c519826d0dfa27f41db84cf0d2203840858dfb150e0ee46648767114a0c5a00bc005133a0cc45468a91151e1d7405688270215001e00b8029002e06f4003801b006e0b2c17d804300560b42021c821088620243e987750b16306c1214037a1020b42014c02305a1006e00b82d10046005c1688017038a09240de80070e6e006c14380370052161486382cb05f638ac02d4029838a0a1c123876308e6092439b80290d82010c16580d100b61bfc05e4043800a21fc1b180d500f618bc32b80c70b52423432f4029850e091c124826b1bf201040148c830595010613581c504920be412183d317f202bca2889b6805300a408e823e806f005c00d8287049206f40038041006e104c1d58c0f02e900de2c281c504d619fc318803717aa1bfc1ca880880830a1c020882701f6110c1218d4105f6104c1654041850e0714124826b1bf201041658c8304dd010613581c504920be4198804308862c9c12183d30b3d006e0028017038a09240de80070036091c3b1808d008201fc02b86c100fa1954413829300a20b4c4ec84590b6213a409581390595015e0238249038a1d8c5fd884b04d637e441382d30886521448187bf0e46119c22e88d7112e249402b827f0506089a020cbd51ace09ac12184e9021a0104165408d87c23c8c1d5407f800a005c12481bd000e01fc360807d0526431c165812b01a101fe00b8249037a001c39b826b1bf2023416583ab05f62cd402d8e3917f63e943b68d4700fd0236863800680d31b0c4d981168053325c359808c803700140038091002e09240de800723de09ac00d867f0052275416540298086142200dc24900520b2c4ea86791a8a0f4a00bc005002e01a46f2801a81ab048c0a040698046005a032caa5153a2e445354017800e01a400b877500ca0dbc43480d4802f01a400b8007005721ac015875a82d3001404894c4811b00141b1834f17a217641fe825e80d3019400b808d00d2058e0dc8aa915362a9443e8a9c80d30194284808d00ca06e400b8069106a2aa464a81611e322a94002862f0b2e1bfc4ec80ff08b21b0454a4069811a005c034816195361d8c5524069800a001c2dd8597011a4914541808d00ca06e441a883300d22aba0a0c00506c62e5c54586a30d3e4baa091c0050d3a21fc1b18b970dee07cc4c481410246087427c8ffa828342f476141179206212a046c005011a01940dc8017000e0dd41788117003e050409c8369063e01420a0c00510fe001c1ba80171b36058208bc005000e0dd404680650372005c0b18835074e044464a81170c5e059443f873b02063034028814082c70014178800706ea023403281b9002e31bc08b8835074e32540b18165a22a1d8c9064117800a001c1ba808d00ca06e400b8737021620d41d383b1075e045c0b1c87f02c31cec9258c0d00a207cc0a0d1611ac9045e02381b9106a3c6441983df08c2130488a920d13b2119c17b40d9800a02441ba85e1022e03c4428814126de19d2046c00500ca06e441a83a7224a0232034c3af00ca06e478c819d000e1cdc0b0806914ee46840688dfb0f7a1efc324934e80d30ebc0ce86ff01fe48d46fc80690d86240c06c416180b629ea085c1b91e32325441a819d15262a3c37f923502150236002801700a20194003837505e204e45d4827b048208840468b09158651fc58b408d80ca005c0b08163011a2bba0b1ca850ec62a3a0b0c161011a29ec74e8a7682c32a4c74e8a8e829b2a145438fa9151d01960a6806500350536002882702c21e143ce8d59211a0534002927b003d0586003801702b100c65588ad500622b120acc7cb05e23f4429287fb1c62202a0a6c00702931ddc0024115800a35643e58c9b17ba3484a19801901ce4fda032c9b9000d00fe31d803e80c319e481c405b85f60522014c00506d2024c27c847d0ada197429b4017800a001c00b857f0052019441087d310d2016c6fa899b0efa1ffca0480610d560e8c15a8c7f081e073c63289a0812b026404a860c80cb045401481590f0a053455480651065013e002857f0bfa4e141bd804f271e139c299821082b3001408a80290d8a05340dc8aa922fa019624e8029000e045400b80fb00c904f6002857f0bfa0dec02788b721de074c252813d01c638b20a6c029000e1cdc3b38fa1144a0b8c4134115800a001c00b857f0bde42fc0148115029a1ed40a79045046e0bb43fd82af20ba3c04047414f9a42034a0a6d21b155d04f64c49093003104b6002857f0bde42fc3e58d2101a6023c82292d720ba336208ac111000d01965578835033a037454183af153e2a740058583070624f43df82810a85012e2f7857f1fee3dbc37d81ed0c1900a600b857f000e21fc01487d300c900a600288f7000a001c00b8029008a012c0dc8107906a0e9c04f410390fe07cc35189a0813f00147f28aa12495012e607887f00961f2c413877d0f0a)))) (q (q (q (ReplayFast.packedGroup 6 0x14005899d005200d400380011aba0bc400b887f06aa4eac028812f106a0e9c9258c0d03e6458420a8a1505ba09cc05382211ab61c8c8934035800a0bc443f878523de014409781710d460552014c0050002005c005887f000e0d54022807d29421cec1f083cb211a195c2be8a8b0cf21a8c20a90c51ab221345888a99150236bc0548b16800300144ce82f1002e002c003815b005200d402d8a9915ca000465c8ad480030014588899d16122e5c1aa87131bae17bc5618e23000a2c44525899d1612162c17887b52266356458b87b90f76125c37e880901d60c0400085c880b700144ce82f102b62e5c43f800706aa018a01ac0050052267400582f102b6011403e93ab00362c445848ac31ade2b52014c005133a002c178815b002e02745888b09014200a496c82bc805300140038355001647bc01a80050016005c04e82f1133a056c06b8b970052001c1aa805a81430014003835505e221fc06f86550e26024c03886e1000e0d543ae906716da116411085b704e6060c129876f09c1016e0028b1116121d7415e845900b6409c58b409d800a001c1aa899d05e2056c5cb887f013a029441988350c5e0e9c54580a11819029643f8fe523de1ed405287cd16f10296002809710fe366c60683fb0d3e00e2031c835074e018a014c0d70051028634f83fa813b00140038355133a0bc40ad86c10b2e012404993ab0a220164419883519420ebc1528a910dd62a3a04bc00505e207ec39d80710cae4232031c7ff1f1210ca00bc0050016001c1aa899d002e018c02e8d5d010202342c2863b012e05342d0802d013a0d6c2258a79078229da04bc87f1fca47bc3da8849109619e41f08b7924510236537835b1471020600282f110fe176c7e68085010209cc8b08a1503e61f74049405d800a179c0fd94a10e7601740ee8415211a15f4a6d8f3c80c7001400b899d0016001c1aa869d00ba021c031805102e23574002800b00a204bc4ce82f110fe001c1aa8833106a18bc1d386f7181a07cc1f09161082a212c50a82dd04e6029c1108d5b25864b1467492c680c721fc03140878d3a21fc2ed8655014a48a46238c3f0b6101760028ba70e75005e002899d05e2002c43f800706aa04340ad80df02ba3a8c16c801716222c2496c86fd0e4100f60028ea300d2537c0ab810d01ae00e4317865719e239ea01cc00501ae0bc4038802909f213840628deb006f402c20d8bd0805344b40024017800a002c08682f1133a05740ad8017003701644198cb90c822a1c56583c11599005e002810d133a0bc40ad887f001e20d41d38827181a356c1f0884b22de4b1464592c6801700140058017133a00a402293ab00362b0c02c8b1115322bfc5408ae51612125c78982fb0dfa1d24404824d197a091472c401b800a01149d5813100362bdc57a8a7522c62b6455b8e67031a36242a5855e8053001c01e8a3306b629a200dc005008e021c4fe8007026201149d5805900363c4c8b28df9114a26ac479840906be26bc17d83e71d9d006e00391c1151200e4542884d066a362a005c0050016005c4ce801b1622268c57f8ae516121bf44a880b88037001400b833100162674178811f15ee2bd4546898b15b21bf43ae858b0d1e20244268e9729820c0c1f583e900b9002e0028017000e0d544ce802915ee2bd457f8a8d13162b643ae925100161ce47888ac900360232014c005133a0cc400b800706aa00a45888b0915322b9437e875d1e26093401b808d149636bc2608ad52236530436c8cdc806f001402389a3026201141af8ac311ea32f436f4029800a005c4ce8029000e0d540468205104e06e401b8ce513fa2b32046c0050126197447f8049800a024c32e82f108fa16dc2d88049064a0c8c13984d9049e023c03fc4fb08ad012600280930cba11f42db804909f63a8c22b84a1171a0fec70c801880b7356427f4029800a011c1988007026201141af93ab11e623d447d88d500b2006c1028df91e26079c60a8409114a1b7c8b292511601006e0028277074e06bc41a4017800a00a400b8007133a00f4098804500364eac02c844b0aca015c03f897500b500f66ae803d00f729d41ad8a3e807b3c4c6fc807b06b629e44b7803d14ed01ee6fc8f131486259c520803d93fa27c200dc005008e006c4ce8029002e16ec09880452756016401e8af715922bd45988aff156e29d48b186fd0a36054478884c306da2fcc1f381c7048a0d1a01ec005133a00a402293ab0262006c00b8f1300fe01ec344803c80ff011c02c8b111612130454092d915aa1bf412689990b5211ac2b4407b8f922754230401b800a26740148017000e0d5400d93ab0141006e2ee801a80b72f54564403d904e00da014c005002e001c4ce80292756016401e80b7089601ec044805b1586398456a407b95ee0f0457f405b800a3a8c034899d0c6a2eb464a83a70f9e13dc8054057800a1784049900f0a6242da01ec005133a001c00b802927563a8c03482f106aa1acc04b803d0c1617442e984ad138203e41a4822f04e500f60028ea30d6601a429c8a19023a09042ec848d104e356c01b8b388053001475180690a722674178833101d2342c01e8043007e00a402b8ac915ea262c92880ce80af325402b805a80d300149a08b8c80b715d43e787fa80af1e146da4043800a1774049857b08fa137201ec0051a16) (ReplayFast.packedGroup 6 0x1c4000802300c6019c003835500620074301806f00da06e402080730a6a14a41788de7006e038c04d9107003e01fa04dc00502be10b48a0407fa85e1382020c041161101ce03882f100021fec295852d00be018ca51800706aa00dc018801d00ce180c0378075053201cc011807f012b07bc04a8099800a01b4003835508ae12348168c9502ca409c88a4095800a038c778815e80ff006412a8fb1284e0f8484e8a091c2e2132038c0050002008c018801d00c6001c1aa80670c0601bc01b908d00e20c2c1088b71044a08dc9c780cb1252054c12a8435082a26b41f081dd03aa13842878ac51ace1cca038c005211a0bc43fd85810132458414d86c703ea490c03b406f800a0bc40ac8d5901da07d4a1d815f0fbe500a033c031003a0004011806d0292019a036c24907560f4c4264067837200146cd912480c700140008023003a00c40038355008a017403d80350c0a019c3e5806280cf001c018807b00ba044c046406380c6019c252880a80cf00141788525211a00dc3a88f4b09ae099c3fd832f01ce3562031c00505e2149484680231752308c9c781d318be006403b81eb1276018c25290d709121fc4273406389c613943f888ba806b001401b802301221ddc0dc8093000a15ec23e8db50cba02d200ec0050002001c1aa802305e2007401a887f181e01440978c2304f61ffc40094df0f9626241858b5128d500d60038031003a00040118355006e00d40288ba918460184305808d17ba0064a1e860b15a2175435984b12166143c0eb948080c3018c002814901220bc4011809300be018400c874f1e8a11e4284807e80c700140a4809105e2008c04980610e9e176428486b280c3001402f94330ff6023c4a1852d105616da02fc7d50ae21fea01ac007006200740008d5d0b9e001400384ab06aa00dc1788035189615640ec8f45039a50ec5b98bb3200e43c413382c0806b00d4568405d85960d6c14940358cf221243da8c1a803b001400080230062001c1aa804500ba00d400e8a2516121124020cb1715864b64a42401d80820072021c0b10389010608d8c6b0f4d007600280450262001c1aa8037004600740de826b05960eac0e28287048e11cc3b18bd5109a209c33c868b05a6176459a8903091a226c819403796f6001200ec00500460bc4022816b17ba001c1aa801d13120064a198d570fbe09540718ba3065208dc20e82991f61007600e84b1286637042ec401d800a038c064801f003900d606c80e080630004a6c8006804b00944138162804b000439b814d01ba112c2b28ac515622b2c018810524a2026a00dc56501122b22000c00706aa000400d91f9155e0094573803502962a0c5538aa514d61bf417d88d8806b00144d288bc804b001400388bd06aa00d42f3802504761b149938be1065e2d8c21881f700c22132012c005000e00d445e82d1027e179c8428977154e2a9454e875d0aca009445b8c11082d00d62dd82d1006a00dc003803b86aa052a01bca9d000e42145418977154e2a945518a6b0c8a2134a3d8689098500d600380171179006e000801b05a1009654d804715062a9454e86fd16de49749288f11294a1ce45f989b3001a082442681c31421006e00280011bca2a9c9d0800500022abc5538de5003601640848a82803700146f28005000e0d54552902701c9005e01d800480030014003835500020a1400d829306b60b2c4ce81c50eba005c01a8005133a0a141248247004a0a1c178887f01be2e5c0e2803705a633041208273044210f201bc87f0fa21ff43c28d6e804b04341218c89002b001404986630e260434178887f01be01c43708015192e006427c84e1030600da00ac129002a40ec8d3802509c100d60028001002e091c142800700360a4c4ce81c50dfa1d741ad82cb049206f413589fd031a37e444b8121123a00d414384eb0176010201ac0050002001c00d829306b60b2c142826b133a071437e875d049206340de8df9024227f4066806e802f00140008285000e006c149899d038a1bf43ae835b05960bc412481bd05f20d5400b887f01be47bc7f287850f6a1f441698029050e00d4121846f1dda1bf402f8697169e010a02fc6fd0b8a126c24c804390121c843bc8303060201b201acea305b100a606d8004802f00140008285000e006c149899d038a1bf43ae835b059609240de82f904d606344fe8df9112e048448e8029050e27bc05d801680530014000828504d60924003801b05260d6c165899d13fa01bc0748042803700140008249037a0a14003835500360b2c1d5899d038a00a403e805d08de13b2014c13104920be413589fd17aa21341e986850d160384261828680370004142800706aa050c12382490036055c04b8c890485006e002833100020a140a182470ec204c4124826b00ce28642d3824107c233045ea80ee802f090c1e9813317f1002e34f87ae8003001400b800b000e26740008029006a3574050915b0eba018c8f7805f0f0a006a031c75d0182016422f405f85e221fc2bf8fe50bde017c04e92df01461bc404a87e4806b00140148001133a005c005813100fa52841f0803516222a645408ae51612016e17d88be806b2134087868f158900a60028001133a0bc4005887f000e0d540148d5d006a016c2bf80628143290c1ad8a78813b001484692592496458416e8e7080b7)) (q (ReplayFast.packedGroup 6 0xa1c43f8443000201340e2809f017e091c3c28c7880b3003400d82d30492007414382f900020e241358021000d011e006828500360b4c12483d1008e00740e29029048200cc178827304420d2ca658b6c808f00340e286fd0492007414382f900020e24135851b205237147d1818f0d160cda016c0b90082198c064401d801a0b44013800d05a200044128007001a0a1400d824907a200743608001006602b405b807b081a02141238c8909d100760068dc304d500460048aaf146a29ac0a28a9e801b006c0dc8835001a006c0dc8011154900360068001026a0074226400d801a009e00d8001009a002405c8041015a0bc4048805f017e0fd443f80d102e5007e00480c315b21a3c57f400d803e009c0068007003a2a72013c00d000204d400d8d5b037200041c4883500b23254327864d004d007631d801d1065009e052824d05422c045848b0322464d7200ec5850c7600041c488370b420aa4016852102d900360008825003a0354067801b1ab6165c4198059106a06745529235049a1c8c05482070416202400686c101fe162c0dd8ae4801b01644198d5b154619245528833106a06742cb8009049a011c39180d90eca02a4304890f001a12ec236401d8002209406a80090066033c00d80071ab6009c00e8a4116122b6c0a28a76804f000405b8221009a033c1f980c7089a21fc6da802716da2bda06ac0cf01aa006c6ad8007154a20cc06c863501ad0366419862f102216c206bc5db1545035606780010172010405b82210036356c00388330c5e03242ed8723004d03460d08070819f006c0dc4047808e0692002d0bb000903364ab80048193265c00240c7981a0012062c12f000903062978004817f1a3400240bd808e25f205dc713000901f603e80048173330c00240b789b6001205ac0e70009023e047800481632f5c00240af9f9a0012048c091000902b6653800481572f7c00240a9808e2d52053d38f0009029602389bc8147409c00240a1a496001204dd1e5000902668ae8004812b42340024093808e27fa046cf1b000901fe1c6800480f7375c0024073974a0012038c6c7000901be1b1800480db03cc0024065865a001202ec3290009016e1e18004809f0f14002404d87760012022c3c90009010e11d8004807f08bc002403386ea0012018c3770009007e412800080232aa402386ff1066067400083891fd248d407a400980120b44003801f026200c431d8010806300144d280091539007e0038031007e0024098801e806300141bd80091efe0e9c4318836803f2a74008c5850021005e88a875d07410026002800900020eec9e14009800a00048f283770776011439d8009038a005c123401b90520002004c00500020eec09891e506ee1cec4128008802f13ac0034009800e30b42b2801b15a9001e2268001800e002400b88bd01fa000400482d08003000441081b9000e00245528aa90dfe0d5400f8a9b0ec6007200fc005000e005c004800110422aa437f88bd06aa5024553875d0039005e0028017186608ec00480010eea1b141688b630f0a485c1d3801f0c7620e200fc0091539005e00b800900021dd44108aa9003e0194541401f800a002416881b9003e03c42f9909b0b6636ec31783a71071007e00482d100021c5c3ba4017800a005c5bb89a5003e00043ba8471000e0d5441085df1ab64eac01881c5050e11cc3f64031801206e45538aa5153a35bc54d401f802e06b40004017803e002400087751042005c0b18042802f00140008821003e00248b48277002e08841d3833f09a22a5424384510b864eac6ad8425106a1c8c0e2401f800a0004a0480090eea007c05581bc803f001400088210aa6007a012cacd0eba2b2a008c5a1005a1592004c005133a001c012800900021dd402e8011011a18ec05f4025800a011400880010eea2084019899d0086007e09b8000802300144ce800102d20024000800706aa20846ad8011014201748ad875d0372007600290251069004600480010eea001c1aa8011003a06f40e282850486016c16540118022001200ec001104206e409f80090eea015c6da804c801300140008bd7000a0004003835507fe137c6179219000a049c6b98019008a099403c899d00122c84245855680030014003835520b6001c00e803100022abc00f806d117a0b4409f804f210a0092036c005000e22f402782d106aa0c4c09f905b02c5013e0029285027a3564027401f8062007455791f900020b3c4518005003e001c45e835520b6347c00294331a42038c036833f228101b603687ff0fee0bb408a821080db0b9c2c0401f800e22f462188a2803b001400e80310002001c1aa82f1003e21fc031805d00da014409787ff1002262404e80910a6a07cc3038f3c80db008c0b7810680c7001443f82f1008a01f4a50873b211a15f46f392df13120774545401f8002008c0038355006e0074018806300da007c03d860900ce02343228c9510661e140ac4067800a008c0a481b91b6a010432e89968083024c002401f80620074000802300c601b4178800706aa019c301806f0372010400f87b51312212c1f088f1074e30a200fc0010046018c033800706aa00c400e860300de01b40dc8041006e01c4039848b0a52025403880010046018c033800706aa00c400e860300de01b40dc804100e614a42458099000a) (ReplayFast.packedGroup 5 0x26fc37e800f14362ad4249400f8d3a21fc7f292290cae0272005c001001a00244e485bd104e000c00089bf001e280c7118a1b00223a8c43f806f05e2037c04b800b00720062008d1ef00de02ac602400f800201bc4fc89bf001e00f450d400d889a000400480870caa21fc2de89c90d0e0034523882714b212140008a03137e16f433c8ff710ee286a006c07d00de0052004c44d001200042de8687148e0f9c4e488271f462962004c001001227e44df89c9001a286c07b8d6e801b0004003800514c627e432285bd001a2b5c05e400d800a03a475186b300d215d40158c94801300044e48001000a01bc4df800914361d7c41380a314b100260378048800f00045da40058572000600482d1000201cc0038009000200144128249009a0be40068389038a005c3b18287048e027c135802108810026000800900e604043c2806d153a32e4003400980022094004801b000e004424e8c948023001c00d8005001a26e40088fa102c1006e0008009026a001c00d82fc8013002400d8c948013001c00b800d02c218bc00b8005001200042e78111003a00ec2f7857f01a6053c85f803f04a21f540c3828d00961f9c1c0805f00ed007600b8009000a04440968230802f009c002c001104a005c000800500e60b42002c01f002e001c00e80250b0a18ec2d180cb207a0012012c00d0d022b3200ec007002e010c0178065019600947da801d003e2a72012c0170002010c0178065004a001c066801f0c5e18ec56a92c317062b142f180471ada2ec4a6f8146808f005c021802f0e6211dc23f8065016a4eda017c00100b6013c0174025803e005c021801d153a009441b83a700ca022c3984025803a443400fc085002d007600e8017808e0004412800d0002013400d801f1756005c43f80c707c200940008d670899009608c800c803f006c0068033000201349d5800900aa005c43f8053018e0fd4a26904b00b9005e0068059003e009400b8c9480ab00340198001009a002403f83f300aa05740ff807080b300340e2875d0509007e00f8047a772003201dc0090461007e00693ab000202b405c80330082006c060807b0af6023c206838f104a007c0598248803f000400693ab006601ec05680b9081a2094020857b0182023c1c7801b007606e42268db5003d00ee00080b9015a013400483f300e23a8c0d082970749003602382d100b200ec006408580da000202cc08500b20002042c047153a0004006806d808604046638c3500bf01b404c4059889a00248ab8001071218ec2c289710aca20cc78194830a42024a023c00d003b01cc000400d8002209400682d10036011c02c800d003a))) (q (q (ReplayFast.packedGroup 4 0x15f404e4009800200244188001000a000c5318033006e00d40288c2317520184304806680130004418800302d200040038a4701361a1c2de83e700fa015c4594007a18e000e0008831004600040018775000e208420589c900122194501858b14b21c144128143016222e2004c001000e000c3ba8a030b1627244108a590e0a209403c88b8800f001400080031042102c3ba8007197227e2003c00310d6001c2ed86a7008202bc03a8f9a800f000400280030eea298c31a8821081620ca001c0011062008c0008831000226fc004800b000e0004026887f0b7a272441480a11246031c205800303f20f841fa800d0022003c501868f109d0046000843e801f1a94019887f23de51349148b510119003600080ad005a103400740078002001c0028009001a27e42c2863b0d0e002c43f89c9137e1bf42de803305e20044501868f19fe005450d815b01be3f943da87d113ce2962008c00113f2004400ac0010b0a26fc37e88b88023001400082f1006627e443f89bf02b6037c75182d9079d003600080090b7a0034501858b001627244df86fd1172000405d8029001f313450d400d801604340198080801700240008005000e16f40448a6280131134000800b001a27e44e489bf0dfa002450185831171002600088270816002c00680091392) (ReplayFast.packedGroup 3 0x21fc004800300660bc406280a70ffe301408189888023001c0018827001e0034004809f1fca47bc022898918ca040a007c00d000e000c0188062801b001c0018c0f001a014434e887f00660bc406280a710021ffc602898903e6004a006c69d10fe00c40fd85e723fa1bd42be8c05012a0bbca094007800a0004531800913f2001c001823519c9001e000800913f2001c5238143139a01ac0028001001227e453186450106000a004c001106200240b4800280130004418800d001221fc0268003012202fa006c0050002002422688290816059a005c001000e20c2004c001001220c400182f1218e024443f8fd11002)) (q (ReplayFast.packedGroup 1 0x3431d800f00020034003800b001227e42c2800300222b1c45c804d013d004600180070f963f92007cab51e0500360008831000e0034007801100a2) (ReplayFast.packedGroup 0 0x220c4011800110620014000800913f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h64 h84 h116 h120 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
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
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 (R Z2911 u116 116) 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z789,(R Z3990 u32 32),Z789,Z789⟩,Z1569,Z2269⟩,⟨⟨(R u7 Z295 7),Z3313,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z4076,Z1019,Z1019⟩,Z1733,Z2386⟩,⟨⟨Z478,Z3606,Z478,Z478⟩,⟨(R u57 Z1234 57),Z4147,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1889,(R u57 Z2496 57)⟩,⟨⟨Z622,Z3918,Z622,Z622⟩,(R u84 Z1419 84),Z2059,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u125 (R u121 Z3142 121) 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z845,Z4006,Z845,Z845⟩,Z1621,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3372,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),(R Z4093 u32 32),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1773,Z2411⟩,⟨⟨Z513,Z3663,Z513,Z513⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1924 6),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3936,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3204,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z4025,Z898,Z898⟩,(R u1 Z1647 1),Z2339⟩,⟨⟨(R Z391 u137 137),Z3424,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u7 Z1122 7),Z4111,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1806,Z2435⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3793,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1971 7),Z2613⟩,⟨⟨(R u7 Z700 7),(R Z3954 u32 32),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1511,Z2185,Z2823⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3294,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z950,Z4058,Z950,Z950⟩,Z1699,Z2362⟩,⟨⟨Z448,Z3500,Z448,Z448⟩,⟨Z1191,Z4129,Z1191,Z1191⟩,(R Z1848 u116 116),Z2468⟩,⟨⟨Z577,Z3900,Z577,Z577⟩,(R (R Z1400 u20 20) u32 32),Z2005,Z2655⟩,⟨⟨Z739,Z3970,Z739,Z739⟩,Z1534,Z2253,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z798 1),Z3994,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1576,Z2274⟩,⟨⟨(R u71 Z301 71),Z3320,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1031,Z4080,Z1031,Z1031⟩,Z1744,Z2390⟩,⟨⟨Z490,Z3613,Z490,Z490⟩,⟨Z1272,Z4152,Z1272,Z1272⟩,(R Z1901 u69 69),(R u57 Z2503 57)⟩,⟨⟨(R Z631 u69 69),Z3922,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1428,(R u57 Z2074 57),Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 (R u121 Z3149 121) 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z868 u20 20),Z4012,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1627,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3378,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),(R Z4097 u32 32),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1778,Z2415⟩,⟨⟨Z522,Z3690,Z522,Z522⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1941 70),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3940,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z141,Z141⟩,⟨(R Z919 u20 20),Z4030,(R Z919 u20 20),(R Z919 u20 20)⟩,(R u1 Z1655 1),Z2343⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3443,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1129 7),Z4115,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1821 u44 44) u164 164),Z2450⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3820,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1365,(R u7 Z1977 7),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z706 7),Z3958,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1518,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z3298 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z982 84),Z4063,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1707,Z2369⟩,⟨⟨Z454,Z3519,Z454,Z454⟩,⟨(R u120 Z1198 120),Z4133,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1860,Z2473⟩,⟨⟨Z590,Z3904,Z590,Z590⟩,Z1405,(R Z2034 u56 56),Z2701⟩,⟨⟨(R Z763 u32 32),Z3976,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1549,Z2257,(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z806 1),Z3998,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1582,Z2278⟩,⟨⟨(R u71 Z309 71),Z3324,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,Z4084,Z1043,Z1043⟩,Z1749,Z2395⟩,⟨⟨Z500,Z3637,Z500,Z500⟩,⟨Z1280,Z4157,Z1280,Z1280⟩,Z1905,Z2542⟩,⟨⟨(R u6 Z642 6),Z3926,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1436,(R u57 Z2081 57),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3178,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z875 84),Z4017,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1634,Z2330⟩,⟨⟨(R u1 Z373 1),Z3385,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4102,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1786,Z2420⟩,⟨⟨Z527,Z3701,Z527,Z527⟩,Z1322,(R u70 Z1949 70),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3944,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1491,(R (R Z2164 u105 105) u122 122),Z2797⟩⟩,⟨⟨⟨Z189,(R u125 Z3239 125),Z189,Z189⟩,⟨(R u84 Z928 84),(R Z4050 u32 32),(R u84 Z928 84),(R u84 Z928 84)⟩,(R u65 Z1670 65),Z2351⟩,⟨⟨Z431,Z3471,Z431,Z431⟩,⟨(R u71 Z1144 71),Z4120,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1826,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z563,Z3854,Z563,Z563⟩,(R Z1373 u123 123),(R u71 Z1993 71),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3962,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1523,(R (R Z2217 u105 105) u123 123),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3303,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z998 84),Z4067,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1718,Z2377⟩,⟨⟨Z463,Z3525,Z463,Z463⟩,⟨(R u120 (R u84 Z1207 84) 120),Z4138,(R u120 (R u84 Z1207 84) 120),(R u120 (R u84 Z1207 84) 120)⟩,(R Z1874 u5 5),Z2482⟩,⟨⟨(R Z602 u5 5),Z3910,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u84 Z1409 84),(R u120 Z2040 120),Z2707⟩,⟨⟨Z772,Z3980,Z772,Z772⟩,(R Z1555 u32 32),Z2261,(R u120 Z2899 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 (R u121 Z3132 121) 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z821 65),Z4002,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1615,Z2287⟩,⟨⟨(R u71 Z313 71),Z3328,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z4089,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1760,Z2401⟩,⟨⟨Z506,Z3645,Z506,Z506⟩,⟨(R (R Z1291 u58 58) u154 154),Z4165,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R u6 Z1918 6),Z2553⟩,⟨⟨(R u6 Z650 6),Z3930,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1450 u61 61) u157 157),Z2122,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z884 84),Z4021,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1638,Z2334⟩,⟨⟨(R u1 Z382 1),Z3412,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),Z4106,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1798,Z2430⟩,⟨⟨Z532,Z3749,Z532,Z532⟩,Z1334,Z1958,Z2598⟩,⟨⟨(R u7 Z691 7),Z3950,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1505 u32 32),(R Z2169 u122 122),Z2818⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u125 Z3253 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z935,Z4054,Z935,Z935⟩,Z1693,Z2358⟩,⟨⟨Z440,Z3489,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4124,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1834,Z2464⟩,⟨⟨Z571,Z3896,Z571,Z571⟩,Z1379,(R u71 Z2000 71),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3966,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1529,(R (R Z2222 u105 105) u123 123),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z3307 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R u84 Z1002 84) u116 116),Z4071,(R (R u84 Z1002 84) u116 116),(R (R u84 Z1002 84) u116 116)⟩,Z1724,Z2382⟩,⟨⟨Z472,Z3585,Z472,Z472⟩,⟨(R u57 Z1226 57),Z4142,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,Z2486⟩,⟨⟨Z613,(R Z3914 u32 32),Z613,Z613⟩,Z1414,Z2048,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z781,Z3986,Z781,Z781⟩,Z1564,Z2265,(R u120 (R Z2907 u116 116) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2926 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z790,Z3991,Z790,Z790⟩,Z1570,Z2270⟩,⟨⟨(R u7 Z296 7),Z3317,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,(R Z4077 u32 32),Z1022,Z1022⟩,Z1736,Z2387⟩,⟨⟨Z480,Z3608,Z480,Z480⟩,⟨(R u57 Z1235 57),Z4148,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1890,(R u57 Z2497 57)⟩,⟨⟨(R Z627 u69 69),Z3919,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1420,(R u57 Z2067 57),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 (R u121 Z3143 121) 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z4009,Z854,Z854⟩,Z1623,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3373,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),(R Z4094 u32 32),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1774,Z2412⟩,⟨⟨Z516,Z3665,Z516,Z516⟩,Z1307,(R u6 Z1925 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3937,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u125 Z1469 125),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z4026,Z911,Z911⟩,(R u1 Z1649 1),Z2340⟩,⟨⟨(R u65 Z396 65),Z3425,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1124 7),Z4112,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1811,Z2437⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3810,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1973 7),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z3955,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1512,Z2188,Z2824⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z3295 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z978 84),Z4060,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1701,Z2366⟩,⟨⟨Z450,Z3501,Z450,Z450⟩,⟨(R u120 Z1193 120),Z4130,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1849 u116 116),Z2470⟩,⟨⟨Z578,Z3901,Z578,Z578⟩,Z1402,Z2011,Z2661⟩,⟨⟨Z746,Z3973,Z746,Z746⟩,Z1545,Z2254,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3052,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z800 1),Z3995,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1578,Z2275⟩,⟨⟨(R u71 Z302 71),Z3321,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z4081,Z1032,Z1032⟩,Z1745,Z2392⟩,⟨⟨Z493,Z3632,Z493,Z493⟩,⟨Z1274,Z4153,Z1274,Z1274⟩,(R Z1902 u69 69),(R u57 Z2505 57)⟩,⟨⟨Z633,Z3923,Z633,Z633⟩,Z1430,(R u57 Z2076 57),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 (R u121 Z3150 121) 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z871 u20 20),Z4013,(R Z871 u20 20),(R Z871 u20 20)⟩,Z1628,(R u125 Z2305 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3380,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),(R Z4099 u32 32),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1780,Z2416⟩,⟨⟨Z524,Z3694,Z524,Z524⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1944 70),Z2586⟩,⟨⟨(R u70 Z673 70),Z3941,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,Z2154,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z921 u20 20),Z4031,(R Z921 u20 20),(R Z921 u20 20)⟩,(R u1 Z1656 1),Z2345⟩,⟨⟨Z421,Z3445,Z421,Z421⟩,⟨(R u7 Z1130 7),Z4116,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1823 u44 44) u164 164),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z554,Z3823,Z554,Z554⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1978 7),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z714 71),Z3959,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1519,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z3299 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z985 84),(R Z4064 u32 32),(R u84 Z985 84),(R u84 Z985 84)⟩,Z1710,Z2371⟩,⟨⟨Z457,Z3521,Z457,Z457⟩,⟨(R u84 Z1200 84),Z4134,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1863,Z2474⟩,⟨⟨Z596,Z3907,Z596,Z596⟩,(R u84 Z1406 84),(R Z2035 u56 56),Z2703⟩,⟨⟨Z768,Z3977,Z768,Z768⟩,Z1550,Z2258,(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3101 u122 122) u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z809 1),Z3999,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1583,Z2280⟩,⟨⟨(R u71 Z310 71),Z3325,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,Z4085,Z1045,Z1045⟩,Z1751,Z2396⟩,⟨⟨Z501,Z3641,Z501,Z501⟩,⟨Z1281,Z4159,Z1281,Z1281⟩,(R u6 Z1912 6),Z2547⟩,⟨⟨(R u6 Z644 6),Z3927,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1439,(R u57 Z2083 57),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z878,Z4018,Z878,Z878⟩,Z1635,Z2331⟩,⟨⟨(R u1 Z376 1),Z3386,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4103,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1789,Z2421⟩,⟨⟨Z528,Z3703,Z528,Z528⟩,Z1327,(R u70 Z1950 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3947,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1499,(R (R Z2166 u105 105) u122 122),Z2804⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 Z3241 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z929 84),Z4051,(R u84 Z929 84),(R u84 Z929 84)⟩,(R u65 Z1673 65),Z2353⟩,⟨⟨Z433,Z3472,Z433,Z433⟩,⟨(R u71 Z1146 71),Z4121,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1827,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z564,Z3866,Z564,Z564⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1994 71),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z723 71),Z3963,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1525,(R (R Z2219 u105 105) u123 123),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z3304 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R u84 Z999 84) u116 116),Z4068,(R (R u84 Z999 84) u116 116),(R (R u84 Z999 84) u116 116)⟩,Z1720,Z2379⟩,⟨⟨Z466,Z3581,Z466,Z466⟩,⟨(R u57 Z1220 57),Z4139,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1875 u5 5),Z2483⟩,⟨⟨Z607,Z3911,Z607,Z607⟩,(R u84 Z1410 84),Z2042,Z2710⟩,⟨⟨Z775,Z3983,Z775,Z775⟩,Z1561,Z2262,(R u120 Z2900 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 (R u121 Z3136 121) 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z824 65),Z4003,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1616,Z2289⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3351,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1056 u69 69),(R Z4090 u32 32),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1763,Z2404⟩,⟨⟨Z507,Z3647,Z507,Z507⟩,⟨(R (R Z1292 u58 58) u154 154),Z4166,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R u6 Z1920 6),Z2554⟩,⟨⟨(R u6 Z651 6),Z3933,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1451 u61 61) u157 157),Z2124,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 Z3186 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z886 84),Z4022,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1639,Z2335⟩,⟨⟨(R u1 Z383 1),Z3413,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1103 70),Z4107,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1799,Z2432⟩,⟨⟨Z533,Z3750,Z533,Z533⟩,Z1336,(R u7 Z1965 7),Z2601⟩,⟨⟨(R u7 Z694 7),Z3951,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1508,Z2170,Z2819⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3257,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z4055,Z937,Z937⟩,Z1695,Z2359⟩,⟨⟨Z442,Z3491,Z442,Z442⟩,⟨(R u71 Z1155 71),Z4125,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1836,Z2465⟩,⟨⟨Z574,Z3897,Z574,Z574⟩,Z1385,(R u71 Z2002 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z730 71),Z3967,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1530,Z2250,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z3308 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R u84 Z1003 84) u116 116),Z4072,(R (R u84 Z1003 84) u116 116),(R (R u84 Z1003 84) u116 116)⟩,Z1727,Z2383⟩,⟨⟨Z473,Z3586,Z473,Z473⟩,⟨(R u57 Z1229 57),Z4144,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1883,Z2487⟩,⟨⟨Z616,Z3915,Z616,Z616⟩,(R u84 Z1415 84),(R u120 Z2049 120),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z784,Z3987,Z784,Z784⟩,Z1565,Z2266,(R u120 (R Z2908 u116 116) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2927 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z792,Z3992,Z792,Z792⟩,Z1571,Z2272⟩,⟨⟨(R u7 Z297 7),Z3318,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z4078,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1741,Z2388⟩,⟨⟨Z481,Z3610,Z481,Z481⟩,⟨Z1269,Z4150,Z1269,Z1269⟩,Z1892,(R u57 Z2499 57)⟩,⟨⟨(R Z628 u69 69),Z3920,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u84 Z1421 84),(R u57 Z2070 57),Z2753⟩⟩,⟨⟨⟨Z35,(R u125 (R u121 Z3144 121) 125),Z35,Z35⟩,⟨Z863,Z4010,Z863,Z863⟩,Z1625,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3375,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),(R Z4095 u32 32),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1775,Z2413⟩,⟨⟨Z519,Z3670,Z519,Z519⟩,Z1312,(R u70 Z1935 70),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z3938,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1475 u89 89),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3211,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z4027,Z913,Z913⟩,(R u1 Z1650 1),Z2341⟩,⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),Z4113,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1812,Z2439⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3817,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1974 7),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),Z3956,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1513,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3296,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z979 84),Z4061,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1704,Z2367⟩,⟨⟨Z451,Z3505,Z451,Z451⟩,⟨(R u84 Z1194 84),Z4131,(R u84 Z1194 84),(R u84 Z1194 84)⟩,(R Z1850 u116 116),Z2471⟩,⟨⟨Z579,Z3902,Z579,Z579⟩,(R u84 Z1403 84),Z2016,(R (R Z2670 u20 20) u56 56)⟩,⟨⟨Z752,Z3974,Z752,Z752⟩,Z1546,Z2255,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3097,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z802 1),Z3996,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1579,Z2276⟩,⟨⟨(R u71 Z303 71),Z3322,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z4082,Z1035,Z1035⟩,Z1746,Z2393⟩,⟨⟨Z495,Z3633,Z495,Z495⟩,⟨Z1275,Z4155,Z1275,Z1275⟩,(R Z1903 u69 69),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z638 6),Z3924,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1431,(R u57 Z2078 57),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 Z3155 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z872 84),Z4014,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1629,(R Z2324 u105 105)⟩,⟨⟨Z368,Z3382,Z368,Z368⟩,⟨(R u70 Z1091 70),(R Z4100 u32 32),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1783,Z2418⟩,⟨⟨Z525,Z3696,Z525,Z525⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1946 70),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3942,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,Z2158,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z925 84),Z4048,(R u84 Z925 84),(R u84 Z925 84)⟩,(R u1 Z1659 1),Z2346⟩,⟨⟨Z424,Z3446,Z424,Z424⟩,⟨(R u71 Z1139 71),Z4117,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1824 u44 44) u164 164),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z557,Z3824,Z557,Z557⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1988 71),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z717 71),Z3960,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1520,(R (R Z2196 u59 59) u171 171),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3300,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z988 84),Z4065,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1715,Z2372⟩,⟨⟨Z459,Z3522,Z459,Z459⟩,⟨(R u120 (R u84 Z1202 84) 120),Z4135,(R u120 (R u84 Z1202 84) 120),(R u120 (R u84 Z1202 84) 120)⟩,Z1866,Z2476⟩,⟨⟨Z599,Z3908,Z599,Z599⟩,Z1407,Z2038,Z2704⟩,⟨⟨Z769,Z3978,Z769,Z769⟩,Z1552,Z2259,(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z811 1),Z4000,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1586,Z2281⟩,⟨⟨(R u71 Z311 71),Z3326,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4087,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1752,Z2398⟩,⟨⟨Z503,Z3642,Z503,Z503⟩,⟨Z1286,Z4160,Z1286,Z1286⟩,(R u6 Z1914 6),Z2548⟩,⟨⟨(R u6 Z647 6),Z3928,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1440,Z2086,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z880,(R Z4019 u32 32),Z880,Z880⟩,Z1636,Z2332⟩,⟨⟨(R u1 Z377 1),Z3388,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4104,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1794,Z2425⟩,⟨⟨Z529,Z3706,Z529,Z529⟩,Z1328,(R u70 Z1951 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z682,Z3948,Z682,Z682⟩,Z1500,(R (R Z2167 u105 105) u122 122),Z2806⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u125 Z3251 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z931 84),Z4052,(R u84 Z931 84),(R u84 Z931 84)⟩,(R u65 Z1679 65),Z2356⟩,⟨⟨Z434,Z3473,Z434,Z434⟩,⟨(R u71 Z1148 71),Z4122,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1830,Z2462⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,Z1375,(R u71 Z1997 71),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u71 Z726 71),Z3964,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1526,(R (R Z2220 u105 105) u123 123),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3305 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R u84 Z1000 84) u116 116),Z4069,(R (R u84 Z1000 84) u116 116),(R (R u84 Z1000 84) u116 116)⟩,Z1721,Z2380⟩,⟨⟨Z468,Z3582,Z468,Z468⟩,⟨(R u57 Z1223 57),Z4140,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1876 u5 5),Z2484⟩,⟨⟨Z610,Z3912,Z610,Z610⟩,(R u84 Z1412 84),(R u120 Z2043 120),Z2712⟩,⟨⟨Z777,Z3984,Z777,Z777⟩,Z1562,Z2263,(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z830 65),Z4004,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1617,Z2291⟩,⟨⟨Z315,Z3352,Z315,Z315⟩,⟨Z1057,(R Z4091 u32 32),Z1057,Z1057⟩,Z1768,Z2409⟩,⟨⟨Z510,Z3651,Z510,Z510⟩,⟨(R (R Z1293 u58 58) u154 154),Z4167,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u6 Z1921 6),Z2557⟩,⟨⟨(R u6 Z653 6),Z3934,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1452 u61 61) u157 157),Z2126,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u125 Z3192 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z4023,Z889,Z889⟩,Z1640,Z2336⟩,⟨⟨(R u1 Z385 1),Z3415,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1105,Z4108,Z1105,Z1105⟩,Z1800,Z2433⟩,⟨⟨Z535,Z3756,Z535,Z535⟩,Z1339,(R u7 Z1967 7),Z2606⟩,⟨⟨(R u7 Z695 7),Z3952,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1509,Z2181,Z2820⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z3262 u123 123),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z939,Z4056,Z939,Z939⟩,Z1696,Z2360⟩,⟨⟨Z443,Z3495,Z443,Z443⟩,⟨(R u71 Z1156 71),Z4126,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1846 u116 116),Z2466⟩,⟨⟨Z575,Z3898,Z575,Z575⟩,Z1391,(R u71 Z2003 71),Z2649⟩,⟨⟨(R u71 Z732 71),Z3968,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1531,Z2251,Z2844⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3309,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z4074,Z1004,Z1004⟩,Z1730,Z2384⟩,⟨⟨Z474,Z3598,Z474,Z474⟩,⟨(R u57 Z1231 57),Z4145,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1884,(R u57 Z2490 57)⟩,⟨⟨Z618,Z3916,Z618,Z618⟩,(R u84 Z1416 84),(R u120 Z2051 120),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z786,Z3988,Z786,Z786⟩,Z1566,Z2267,(R u120 Z2909 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2928 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z795 1),Z3993,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1572,Z2273⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3319,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z4079,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1742,Z2389⟩,⟨⟨Z484,Z3611,Z484,Z484⟩,⟨Z1271,Z4151,Z1271,Z1271⟩,(R Z1900 u69 69),(R u57 Z2502 57)⟩,⟨⟨(R Z630 u69 69),Z3921,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1424,(R u57 Z2072 57),Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 (R u121 Z3148 121) 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z866 u20 20),Z4011,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1626,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3376,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),(R Z4096 u32 32),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1777,Z2414⟩,⟨⟨Z521,Z3689,Z521,Z521⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1938 70),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z3939,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,(R (R Z2142 u58 58) u170 170),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3231,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z4029,Z916,Z916⟩,(R u1 Z1653 1),Z2342⟩,⟨⟨(R u65 Z405 65),Z3441,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),Z4114,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1820 u44 44) u164 164),Z2444⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3818,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1976 7),(R Z2617 u179 179)⟩,⟨⟨(R u7 Z704 7),Z3957,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1514,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3297,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z980 84),Z4062,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1705,Z2368⟩,⟨⟨Z453,Z3517,Z453,Z453⟩,⟨(R u120 (R u84 Z1196 84) 120),Z4132,(R u120 (R u84 Z1196 84) 120),(R u120 (R u84 Z1196 84) 120)⟩,(R Z1851 u116 116),Z2472⟩,⟨⟨Z580,Z3903,Z580,Z580⟩,Z1404,Z2022,Z2700⟩,⟨⟨(R Z760 u32 32),Z3975,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1547,Z2256,(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3099 u116 116) u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z804 1),Z3997,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1581,Z2277⟩,⟨⟨(R u71 Z308 71),Z3323,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z4083,Z1041,Z1041⟩,Z1748,Z2394⟩,⟨⟨Z496,Z3635,Z496,Z496⟩,⟨Z1277,Z4156,Z1277,Z1277⟩,(R Z1904 u69 69),Z2541⟩,⟨⟨(R u6 Z641 6),Z3925,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1434,(R u57 Z2080 57),Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3158,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z873 84),Z4016,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1630,Z2329⟩,⟨⟨(R u1 Z370 1),Z3384,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),(R Z4101 u32 32),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1784,Z2419⟩,⟨⟨Z526,Z3697,Z526,Z526⟩,(R Z1321 u122 122),(R u70 Z1947 70),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3943,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1490,Z2161,Z2796⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z926 84),Z4049,(R u84 Z926 84),(R u84 Z926 84)⟩,(R Z1661 u161 161),Z2348⟩,⟨⟨Z425,Z3469,Z425,Z425⟩,⟨(R u71 Z1142 71),Z4118,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1825 u44 44) u164 164),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z560,Z3825,Z560,Z560⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1991 71),Z2639⟩,⟨⟨(R u71 Z720 71),Z3961,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1522,Z2214,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z3301 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z991 84),Z4066,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1716,Z2374⟩,⟨⟨Z460,Z3524,Z460,Z460⟩,⟨(R u120 Z1204 120),Z4137,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1869,Z2479⟩,⟨⟨(R Z601 u5 5),Z3909,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1408,Z2039,Z2706⟩,⟨⟨Z771,Z3979,Z771,Z771⟩,Z1553,Z2260,(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3104 u116 116) u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z814 u145 145),Z4001,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1614,Z2283⟩,⟨⟨(R u71 Z312 71),Z3327,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z4088,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1754,Z2399⟩,⟨⟨Z504,Z3644,Z504,Z504⟩,⟨(R Z1290 u154 154),Z4161,(R Z1290 u154 154),(R Z1290 u154 154)⟩,(R u6 Z1915 6),Z2551⟩,⟨⟨(R u6 Z648 6),Z3929,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1442,Z2117,(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z88,Z88⟩,⟨(R u84 Z882 84),Z4020,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1637,Z2333⟩,⟨⟨(R u1 Z379 1),Z3390,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4105,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1795,Z2427⟩,⟨⟨Z530,Z3746,Z530,Z530⟩,Z1333,Z1952,Z2594⟩,⟨⟨Z686,Z3949,Z686,Z686⟩,(R Z1502 u32 32),(R (R Z2168 u105 105) u122 122),Z2817⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u125 Z3252 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z933 84),Z4053,(R u84 Z933 84),(R u84 Z933 84)⟩,(R (R Z1687 u105 105) u113 113),Z2357⟩,⟨⟨Z437,Z3488,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4123,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1832,Z2463⟩,⟨⟨Z566,Z3895,Z566,Z566⟩,Z1378,(R u71 Z1999 71),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3965,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1528,(R Z2221 u123 123),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3306,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R u84 Z1001 84) u116 116),Z4070,(R (R u84 Z1001 84) u116 116),(R (R u84 Z1001 84) u116 116)⟩,Z1722,Z2381⟩,⟨⟨Z469,Z3583,Z469,Z469⟩,⟨(R u57 Z1225 57),Z4141,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1879,Z2485⟩,⟨⟨Z612,(R Z3913 u32 32),Z612,Z612⟩,Z1413,(R u120 Z2045 120),Z2713⟩,⟨⟨Z778,Z3985,Z778,Z778⟩,Z1563,Z2264,(R u120 (R Z2906 u116 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z4005,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1619,Z2294⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3353,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),(R Z4092 u32 32),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1769,Z2410⟩,⟨⟨Z512,Z3661,Z512,Z512⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1923 6),Z2560⟩,⟨⟨(R Z656 u142 142),Z3935,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1453 u61 61) u157 157),Z2135,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 Z3194 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z4024,Z896,Z896⟩,(R u1 Z1644 1),Z2337⟩,⟨⟨(R u1 Z386 1),Z3417,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,Z1803,Z2434⟩,⟨⟨Z538,Z3757,Z538,Z538⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1968 7),Z2607⟩,⟨⟨(R u7 Z697 7),(R Z3953 u32 32),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1510,Z2183,Z2821⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z3292 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z942,Z4057,Z942,Z942⟩,Z1698,Z2361⟩,⟨⟨Z446,Z3498,Z446,Z446⟩,⟨Z1158,Z4127,Z1158,Z1158⟩,Z1847,Z2467⟩,⟨⟨Z576,Z3899,Z576,Z576⟩,(R (R Z1396 u20 20) u32 32),(R u71 Z2004 71),Z2650⟩,⟨⟨Z735,Z3969,Z735,Z735⟩,Z1532,Z2252,Z2845⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u120 Z3310 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1013,Z4075,Z1013,Z1013⟩,Z1731,Z2385⟩,⟨⟨Z477,Z3602,Z477,Z477⟩,⟨(R u57 Z1232 57),Z4146,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1886,(R u57 Z2493 57)⟩,⟨⟨Z619,Z3917,Z619,Z619⟩,(R u84 Z1418 84),(R u120 Z2054 120),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z787,(R Z3989 u32 32),Z787,Z787⟩,Z1567,Z2268,(R u120 (R Z2910 u116 116) 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
