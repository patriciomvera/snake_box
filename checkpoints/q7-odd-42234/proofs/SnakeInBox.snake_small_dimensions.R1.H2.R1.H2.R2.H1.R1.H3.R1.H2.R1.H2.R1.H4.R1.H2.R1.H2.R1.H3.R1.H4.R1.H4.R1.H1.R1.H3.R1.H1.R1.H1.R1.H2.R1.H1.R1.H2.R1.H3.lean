import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2455142 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 206716307046456) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 11275395112) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738221977629) (lf 990912328639266970)) (node (node (lf 1433759) (lf 3350935) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 126454038577176) (lf 3288703019) (lf 3288703019)) (lf 11806208975238779568160) (lf 7181475939)) (node (node (lf 18143619768341) (lf 3178813) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282405043) (lf 125357211287616) (lf 12282405043) (lf 12282405043)) (lf 129206509478091) (lf 57731273498665)) (node (node (lf 12819112095) (lf 3424627) (lf 12819112095) (lf 12819112095)) (lf 31339638497305) (lf 6107586579) (lf 15906676909))) (node (node (node (lf 73733) (lf 2072701) (lf 73733) (lf 73733)) (node (lf 127005875314855) (lf 15033491552) (lf 127005875314855) (lf 127005875314855)) (lf 106115557138605) (lf 123709890977997)) (node (node (lf 5570207763) (lf 3326223) (lf 5570207763) (lf 5570207763)) (node (lf 12684992677) (lf 128654135607336) (lf 12684992677) (lf 12684992677)) (lf 97322144410151951708749891) (lf 15772442819)) (node (node (lf 50031738724379) (lf 3342661) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 14227783764) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755205) (lf 136904835899561)) (node (node (lf 123705863954585) (lf 3473789) (lf 123705863954585) (lf 123705863954585)) (lf 136901614297257) (lf 120960574963908) (lf 17114718443))) (node (node (node (lf 40134926082057) (lf 14093884496544365527102) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 12080783412) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823350956087) (lf 53332690034775)) (node (node (lf 29139004497941) (lf 3227941) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 138550545711156) (lf 12819243183) (lf 12819243183)) (lf 97926090784102505085681668) (lf 128108474179749)) (node (node (lf 1286173) (lf 3490139) (lf 1286173) (lf 1286173)) (node (lf 11437233557518980268054) (lf 17046683734) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6376005711) (lf 130307900334251)) (node (node (lf 15235063971) (lf 12080021509) (lf 15235063971) (lf 15235063971)) (lf 1531963) (lf 5839069209) (lf 16040927409))) (node (node (node (lf 1417373) (lf 2072825) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 15704342545) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 105015911309487) (lf 140202699612319)) (node (node (lf 7822230220957683957892) (lf 3375413) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460911) (lf 12482838586) (lf 12953460911) (lf 12953460911)) (lf 56630687948871) (lf 13208364209916567142438)) (node (node (lf 14832378013) (lf 3408231) (lf 14832378013) (lf 14832378013)) (node (lf 9076653869361651826838) (lf 138553766936676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8781650092566125297862) (lf 68726792478765)) (node (node (lf 88253503491431971867082756) (lf 15033171973) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015911211163) (lf 52232909905995) (lf 1666398938913718322)))) (node (node (node (node (lf 9518817198302440767492) (lf 16712016057) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 12482723847) (lf 56628003282983) (lf 56628003282983)) (lf 68723570810925) (lf 68725987057755)) (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 139648178307096) (lf 3288703013) (lf 3288703013)) (lf 106115691421881) (lf 6913024067)) (node (node (lf 88520954929301) (lf 3277119) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550856883) (lf 138551351017536) (lf 12550856883) (lf 12550856883)) (lf 120410416439491) (lf 66527500738633)) (node (node (lf 14966579355) (lf 3408249) (lf 14966579355) (lf 14966579355)) (lf 66524816023593) (lf 14698569923) (lf 139104127590573))) (node (node (node (lf 1122437) (lf 1711436586065559612) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 15436144742) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472861) (lf 139103053766869)) (node (node (lf 10134659219) (lf 3277077) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 100067638165556) (lf 3288719403) (lf 3288719403)) (lf 15235326147) (lf 59930430972003)) (node (node (lf 87421711769747) (lf 3293515) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 126458065109076) (lf 103916265447573) (lf 103916265447573)) (lf 13758980293) (lf 61030211084387)) (node (node (lf 8265006124671624773776) (lf 3383707) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 136902151184565) (lf 120960574849172) (lf 16040911055))) (node (node (node (lf 237585) (lf 17114587327) (lf 237585) (lf 237585)) (node (lf 128104447402149) (lf 12885426193) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705583) (lf 69825498701855)) (node (node (lf 83418980732527781374738436) (lf 3309863) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 12214403126) (lf 16040452267) (lf 16040452267)) (lf 125908377182403) (lf 1044961022799544484)) (node (node (lf 6241361947) (lf 3277151) (lf 6241361947) (lf 6241361947)) (node (lf 105015777091735) (lf 136354072559706) (lf 105015777091735) (lf 105015777091735)) (lf 7449731147) (lf 131407411765419)) (node (node (lf 12013887651) (lf 12482723845) (lf 12013887651) (lf 12013887651)) (lf 94905178124558541550665754) (lf 6510256153) (lf 15906709713))) (node (node (node (lf 253969) (lf 2040033) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 17046683665) (lf 102815948431523) (lf 102815948431523)) (lf 140200551866527) (lf 1144036915530023070)) (node (node (lf 47832446984211) (lf 3522869) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953460905) (lf 123157785346106) (lf 12953460905) (lf 12953460905)) (lf 126457663250566) (lf 135805324288167)) (node (node (lf 8117414157133615939732) (lf 3359083) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772813353) (lf 138553901154406) (lf 31339772813353) (lf 31339772813353)) (lf 15101206735) (lf 13429788191944845393964)) (node (node (lf 125905424130211) (lf 15435874309) (lf 125905424130211) (lf 125905424130211)) (lf 855787295844155546) (lf 104576584816600607743361050) (lf 1859795)))) (node (node (node (node (lf 1204359) (lf 8389615707) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 589831) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557187765) (lf 68725987057749)) (node (node (lf 1187977) (lf 3260685) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 105564391079976) (lf 7315234853) (lf 7315234853)) (lf 12953575585) (lf 106993846205060452603936802)) (node (node (lf 720660063086346376) (lf 3440961) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824083) (lf 14630469704) (lf 12550824083) (lf 12550824083)) (lf 981897982156300482) (lf 15638257893)) (node (node (lf 8191210140627843104918) (lf 3506553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719541) (lf 6241820755) (lf 61030076833871))) (node (node (node (lf 1105927) (lf 16980353213) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447494) (lf 16644104312) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9298023808194401697964) (lf 123709890928845)) (node (node (lf 12013723795) (lf 3162395) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 116560312827956) (lf 3154468903) (lf 3154468903)) (lf 15235375299) (lf 13134568226422340206628)) (node (node (lf 120407060603027) (lf 3391829) (lf 120407060603027) (lf 120407060603027)) (node (lf 828761849185206420) (lf 139652204838996) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832771277) (lf 61030076801099)) (node (node (lf 6644080675) (lf 3506559) (lf 6644080675) (lf 6644080675)) (lf 136902151184553) (lf 6510272597) (lf 131407411994831))) (node (node (node (lf 630789) (lf 17114833145) (lf 630789) (lf 630789)) (node (lf 8560118009301034123428) (lf 14228267092) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96111964126363120197550110) (lf 69825364418639)) (node (node (lf 117108525670547) (lf 3522857) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 123157516910646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026937276495052932) (lf 61029942616103)) (node (node (lf 6241361941) (lf 3514795) (lf 6241361941) (lf 6241361941)) (node (lf 135802102669463) (lf 126458870415456) (lf 135802102669463) (lf 135802102669463)) (lf 14027448523) (lf 1071986469458493610)) (node (node (lf 29139809902627) (lf 589829) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559987) (lf 8120967241) (lf 15638077617))) (node (node (node (lf 647199) (lf 1144052860462039232) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 102264782405656) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751548574) (lf 12986944728738600452128)) (node (node (lf 100615582834835) (lf 3473719) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (lf 58829979623499) (lf 9076870068535266394278)) (node (node (lf 6375612447) (lf 3195245) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558553) (lf 139653681234026) (lf 35737953558553) (lf 35737953558553)) (lf 5839167571) (lf 15906726061)) (node (node (lf 99517413531813) (lf 16643981317) (lf 99517413531813) (lf 99517413531813)) (lf 35738222026805) (lf 122610379350171) (lf 17114800375)))) (node (node (node (node (lf 1597587) (lf 8523833403) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 704519) (lf 100616656707747) (lf 100616656707747)) (lf 103916399665309) (lf 68725718556701)) (node (node (lf 1204243) (lf 3211535) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 119858042454056) (lf 12684992683) (lf 12684992683)) (lf 1597507) (lf 15369789603)) (node (node (lf 828750302635262088) (lf 3391811) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33538930286629) (lf 15704342600) (lf 33538930286629) (lf 33538930286629)) (lf 5436448843) (lf 15638257833)) (node (node (lf 53330676293657) (lf 3375485) (lf 53330676293657) (lf 53330676293657)) (lf 106115288719529) (lf 6241820693) (lf 69826438291535))) (node (node (node (lf 1122439) (lf 1720444884832075870) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 10200743953) (lf 57727649128485) (lf 57727649128485)) (lf 1564735) (lf 139103053717661)) (node (node (lf 7748434236364146507923) (lf 3178785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 125356405981236) (lf 7449468967) (lf 7449468967)) (lf 55531042021443) (lf 128108474425541)) (node (node (lf 120409073901723) (lf 3424599) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307680295) (lf 15435874390) (lf 34638307680295) (lf 34638307680295)) (lf 15906611405) (lf 109412288167125515646877738)) (node (node (lf 6644129827) (lf 1089553) (lf 6644129827) (lf 6644129827)) (lf 9150449853405433594024) (lf 6510272585) (lf 140203773452495))) (node (node (node (lf 9887797121271134814212) (lf 17114800353) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 15033171985) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117051) (lf 140202833862875)) (node (node (lf 117110136316053) (lf 3309867) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215841098488869093392) (lf 136351656640566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 56629748359235) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3424613) (lf 12684861595) (lf 12684861595)) (node (lf 7010591510958326464662) (lf 139653010145376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040714443) (lf 68726792478821)) (node (node (lf 29140078370853) (lf 704517) (lf 29140078370853) (lf 29140078370853)) (lf 103916399648923) (lf 1794139) (lf 1007667))) (node (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 10201251864) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1581121) (lf 15101305041)) (node (node (lf 819738705199775878) (lf 3359035) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3691405347) (lf 116561118134336) (lf 3691405347) (lf 3691405347)) (lf 12175256455500821782594) (lf 9076870067985174806694)) (node (node (lf 6375596055) (lf 3309935) (lf 6375596055) (lf 6375596055)) (lf 66524279136281) (lf 6107619411) (lf 139104127639757)) (node (node (lf 6641602578041397330052) (lf 17046683653) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570860085) (lf 122610245001371) (lf 17114783927))))) (node (node (node (node (node (lf 286739) (lf 16712130793) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 12080701492) (lf 1368103) (lf 1368103)) (lf 68723839311925) (lf 999919527894007962)) (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 128653061865496) (lf 3020251173) (lf 3020251173)) (lf 11806208975238779502624) (lf 6778806339)) (node (node (lf 2214797333) (lf 3195197) (lf 2214797333) (lf 2214797333)) (node (lf 12550840499) (lf 126456722931776) (lf 12550840499) (lf 12550840499)) (lf 120410282221763) (lf 66527500755017)) (node (node (lf 14966595743) (lf 3473779) (lf 14966595743) (lf 14966595743)) (lf 66524279119913) (lf 14698586323) (lf 16980484301))) (node (node (node (lf 172037) (lf 68726792364093) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 15301640199) (lf 100617059360931) (lf 100617059360931)) (lf 106115557138589) (lf 139103322218715)) (node (node (lf 1812127763) (lf 3178773) (lf 1812127763) (lf 1812127763)) (node (lf 15906218149) (lf 136350717116456) (lf 15906218149) (lf 15906218149)) (lf 13356277955) (lf 15772442787)) (node (node (lf 50031738707987) (lf 3424585) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 119860995244116) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497029) (lf 16712016041)) (node (node (lf 123705863938201) (lf 3506557) (lf 123705863938201) (lf 123705863938201)) (lf 136901614297241) (lf 120960574963860) (lf 16040943823))) (node (node (node (lf 6198790635083801870468) (lf 17114783967) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582280) (lf 12214255633) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823350956079) (lf 69825498701915)) (node (node (lf 46732801155093) (lf 3309861) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 139650057355316) (lf 16040468655) (lf 16040468655)) (lf 97926681079912863791333380) (lf 130307497435301)) (node (node (lf 2214830107) (lf 3178845) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835849238) (lf 123159932829786) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449747535) (lf 130307900137643)) (node (node (lf 11476983971) (lf 12080685108) (lf 11476983971) (lf 11476983971)) (lf 34638710399019) (lf 8120885273) (lf 1958097))) (node (node (node (lf 1679517) (lf 16980582593) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 16643981329) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 105015911309471) (lf 1144037465621479630)) (node (node (lf 1237015) (lf 3391797) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 116560715481146) (lf 106114751766697) (lf 106114751766697)) (lf 127007486173379) (lf 13208364209366475784230)) (node (node (lf 12684861589) (lf 3424615) (lf 12684861589) (lf 12684861589)) (node (lf 9076653868811560468630) (lf 139653278580836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1712209) (lf 68726792429645)) (node (node (lf 88255274378863047984037892) (lf 15033475168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 102816351084699) (lf 104576584825608357357961290) (lf 2023651)))) (node (node (node (node (lf 1204357) (lf 136905708339384) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 12483354682) (lf 56628540153895) (lf 56628540153895)) (lf 68723570810909) (lf 68725718605909)) (node (node (lf 270353) (lf 3178765) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 98967321215016) (lf 4094042157) (lf 4094042157)) (lf 12953575613) (lf 6913024035)) (node (node (lf 101715631349911) (lf 3350935) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282388643) (lf 139650862661696) (lf 12282388643) (lf 12282388643)) (lf 129206509461699) (lf 66527500738601)) (node (node (lf 12819095703) (lf 3424633) (lf 12819095703) (lf 12819095703)) (lf 66524816023577) (lf 14698569875) (lf 9298226494919463764140))) (node (node (node (lf 1220741) (lf 14020088513050138345532) (lf 1220741) (lf 1220741)) (node (lf 6715398561535624495238) (lf 15704342535) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139100905971885) (lf 121510733455517)) (node (node (lf 10403094675) (lf 3293461) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 102266661453876) (lf 3288719399) (lf 3288719399)) (lf 13624729795) (lf 59930162520101)) (node (node (lf 102815008792731) (lf 3342667) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 128657088397396) (lf 103915996881045) (lf 103915996881045)) (lf 14832738507) (lf 61030211084363)) (node (node (lf 1335331) (lf 3408255) (lf 1335331) (lf 1335331)) (lf 101716973658265) (lf 6376054807) (lf 16040911023))) (node (node (node (lf 368657) (lf 140204310257855) (lf 368657) (lf 368657)) (node (lf 101716705222823) (lf 589841) (lf 101716705222823) (lf 101716705222823)) (lf 69823216705567) (lf 69825364451415)) (node (node (lf 99516071190675) (lf 3408169) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 116560447045686) (lf 12819226791) (lf 12819226791)) (lf 125908377247941) (lf 1062975421309026468)) (node (node (lf 2214830101) (lf 3318163) (lf 2214830101) (lf 2214830101)) (node (lf 135802505339063) (lf 138553095848026) (lf 135802505339063) (lf 135802505339063)) (lf 6375989319) (lf 129207851638955)) (node (node (lf 15235113123) (lf 12483338298) (lf 15235113123) (lf 15235113123)) (lf 94905178124558541550600218) (lf 8120868937) (lf 1941713))) (node (node (node (lf 385041) (lf 2040001) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 92369177608216) (lf 129204227498147) (lf 129204227498147)) (lf 140200551833759) (lf 1843297)) (node (node (lf 47832447049751) (lf 3359031) (lf 47832447049751) (lf 47832447049751)) (node (lf 7084346957107568115856) (lf 125356808634426) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436416069) (lf 128108608413863)) (node (node (lf 1302559) (lf 3391851) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 139653412798566) (lf 31339772813337) (lf 31339772813337)) (lf 15101206733) (lf 15906726117)) (node (node (lf 99517413499043) (lf 15436128358) (lf 99517413499043) (lf 99517413499043)) (lf 846779546229620890) (lf 104576584825607806998102042) (lf 1859763)))) (node (node (node (node (lf 1335431) (lf 8389615675) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1105992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557187757) (lf 68725987057741)) (node (node (lf 1319057) (lf 3293453) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 11274879016) (lf 7315365933) (lf 7315365933)) (lf 12953559225) (lf 15504023779)) (node (node (lf 828750302635278484) (lf 3473729) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 6863008549520194945170) (lf 15033172040) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1053955576194228418) (lf 136904835916005)) (node (node (lf 35736342749209) (lf 3539321) (lf 35736342749209) (lf 35736342749209)) (lf 101717107974313) (lf 51132995625029) (lf 61030076833839))) (node (node (node (lf 188423) (lf 139104060407996) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 16912449543) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298023808194401697948) (lf 139103322218709)) (node (node (lf 14161207443) (lf 3195163) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 12080300084) (lf 4228243499) (lf 4228243499)) (lf 8338874188302428700867) (lf 13134550210374361710628)) (node (node (lf 120409073885339) (lf 3424597) (lf 120409073885339) (lf 120409073885339)) (node (lf 846776247694688404) (lf 14630469718) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906513101) (lf 61030076801067)) (node (node (lf 2886000675) (lf 3539327) (lf 2886000675) (lf 2886000675)) (lf 136902151184537) (lf 5839167561) (lf 131407411994799))) (node (node (node (lf 368669) (lf 2089213) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 704529) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405495) (lf 69825364418591)) (node (node (lf 117110136283283) (lf 3162411) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 125356540198966) (lf 1450033) (lf 1450033)) (lf 8412670172895966150788) (lf 61029808365639)) (node (node (lf 6241624093) (lf 3260771) (lf 6241624093) (lf 6241624093)) (node (lf 135802505322663) (lf 128657893703776) (lf 135802505322663) (lf 135802505322663)) (lf 14027448519) (lf 1062978719843958954)) (node (node (lf 55528088969251) (lf 1089608) (lf 55528088969251) (lf 55528088969251)) (lf 105016045559979) (lf 6510157849) (lf 1712305))) (node (node (node (lf 647215) (lf 3162371) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 105563317338136) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588751483038) (lf 15101321437)) (node (node (lf 100615985504407) (lf 3522871) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187619) (lf 138550948364346) (lf 3557187619) (lf 3557187619)) (lf 50033081278531) (lf 8781695141208057757862)) (node (node (lf 4228112411) (lf 3309933) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023607) (lf 138555109113976) (lf 66524816023607) (lf 66524816023607)) (lf 6107603027) (lf 139104127639781)) (node (node (lf 125905692598437) (lf 16644087928) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311931) (lf 121510733439131) (lf 16712130791)))) (node (node (node (node (lf 1597603) (lf 8255266907) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 1106006) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021045) (lf 105180088500219139439820828)) (node (node (lf 1543675923) (lf 3244303) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 123156577386536) (lf 15906218155) (lf 15906218155)) (lf 5033730115) (lf 15772475619)) (node (node (lf 1269787) (lf 3457347) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 16643981384) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5167996997) (lf 136904835915945)) (node (node (lf 87046200935750735069642768) (lf 3391869) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288719513) (lf 12544200348022960848916) (lf 69826438291503))) (node (node (node (lf 1237127) (lf 1720444884832075838) (lf 1237127) (lf 1237127)) (node (lf 89462576903014139050622984) (lf 11274616849) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356244535) (lf 9298167940976811278492)) (node (node (lf 1220629) (lf 3211553) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 126455917625396) (lf 7449600047) (lf 7449600047)) (lf 55530505183301) (lf 130307497681093)) (node (node (lf 120409073868947) (lf 3359067) (lf 120409073868947) (lf 120409073868947)) (node (lf 30239992635415) (lf 15704342614) (lf 30239992635415) (lf 30239992635415)) (lf 8707854109071898132676) (lf 109412288176132714901618730)) (node (node (lf 11208532131) (lf 10201636888) (lf 11208532131) (lf 11208532131)) (lf 9150449853405433594008) (lf 8120967255) (lf 1958125))) (node (node (node (lf 1417361) (lf 17114800321) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 15033573472) (lf 1400875) (lf 1400875)) (lf 106115691372719) (lf 123710025195679)) (node (node (lf 117110136348821) (lf 3178801) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215908654132681342992) (lf 138550679928886) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 56630151028807) (lf 13208364209916567371846)) (node (node (lf 14832345243) (lf 3457381) (lf 14832345243) (lf 14832345243)) (node (lf 9076653869361651925158) (lf 126459138850916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14966972615) (lf 59930565189709)) (node (node (lf 55528357437477) (lf 1089622) (lf 55528357437477) (lf 55528357437477)) (lf 103916399583387) (lf 52233044189259) (lf 811091))) (node (node (node (lf 1302663) (lf 3227907) (lf 1302663) (lf 1302663)) (node (lf 1053944578930204834) (lf 119856968712216) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 35738356260913) (lf 1013431976714698912)) (node (node (lf 819742003801809030) (lf 3391803) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3691405331) (lf 12885606464) (lf 3691405331) (lf 3691405331)) (lf 12175328513094859710530) (lf 1908841)) (node (node (lf 6375858207) (lf 3482023) (lf 6375858207) (lf 6375858207)) (lf 35737953542185) (lf 5839151171) (lf 139104127639725)) (node (node (lf 8412490009117514285188) (lf 17046741118) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570860077) (lf 999920078253867210) (lf 16577781943))))) (node (node (node (node (node (lf 548883) (lf 16712130745) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 12214255623) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311917) (lf 1810525)) (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 136349643374616) (lf 4094009387) (lf 4094009387)) (lf 11806208975238511067168) (lf 6778806307)) (node (node (lf 3825410069) (lf 3277117) (lf 3825410069) (lf 3825410069)) (node (lf 12148170915) (lf 128655746220096) (lf 12148170915) (lf 12148170915)) (lf 129206375243971) (lf 66527500754985)) (node (node (lf 10671579287) (lf 3252619) (lf 10671579287) (lf 10671579287)) (lf 66524279119897) (lf 14295916739) (lf 16980484269))) (node (node (node (lf 303109) (lf 1711436586065690716) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 15301927012) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472885) (lf 123709890977949)) (node (node (lf 5570224147) (lf 3195157) (lf 5570224147) (lf 5570224147)) (node (lf 15906349229) (lf 138549740404776) (lf 15906349229) (lf 15906349229)) (lf 13624713411) (lf 8634112179769926238370)) (node (node (lf 10404224882845128286226) (lf 3162443) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 99517816152213) (lf 123159530176596) (lf 99517816152213) (lf 99517816152213)) (lf 7315628109) (lf 1117020816129425576)) (node (node (lf 123708011454617) (lf 3539325) (lf 123708011454617) (lf 123708011454617)) (lf 106115288703145) (lf 117112082825364) (lf 16040943791))) (node (node (node (lf 684626317392527492) (lf 17114783935) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89464347826477860678565896) (lf 12215001142) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823350956063) (lf 69825498701911)) (node (node (lf 46732801187861) (lf 3162407) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 102266795671606) (lf 11745452199) (lf 11745452199)) (lf 117111747289283) (lf 1062977070778040516)) (node (node (lf 1946378261) (lf 3277149) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579116744491030) (lf 125358956118106) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5302214727) (lf 131407411962059)) (node (node (lf 12013854883) (lf 12214255621) (lf 12013854883) (lf 12013854883)) (lf 34638576115755) (lf 6510256201) (lf 1958065))) (node (node (node (lf 1679533) (lf 2072801) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 16644186232) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866551) (lf 1144037465621479582)) (node (node (lf 30238650343447) (lf 3424565) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686313) (lf 12482953274) (lf 11879686313) (lf 11879686313)) (lf 113263053914246) (lf 135805726957799)) (node (node (lf 14832345237) (lf 3457383) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 128658296356966) (lf 1515577) (lf 1515577)) (lf 12396576851988690042896) (lf 68726792429613)) (node (node (lf 95119098552483) (lf 15301640197) (lf 95119098552483) (lf 95119098552483)) (lf 855787295844221098) (lf 104576584825608357357961242) (lf 2023635)))) (node (node (node (node (lf 1335429) (lf 8523849851) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 12885426183) (lf 56628540137507) (lf 56628540137507)) (lf 95507501207548606221221916) (lf 68725718605901)) (node (node (lf 401425) (lf 3195149) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 100066832859176) (lf 7315267629) (lf 7315267629)) (lf 12953575609) (lf 7181459523)) (node (node (lf 88520954912905) (lf 3375425) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282388627) (lf 14227767368) (lf 12282388627) (lf 12282388627)) (lf 129207314800843) (lf 57731139051561)) (node (node (lf 14966579351) (lf 3449251) (lf 14966579351) (lf 14966579351)) (lf 66524279021593) (lf 981901281160872082) (lf 1957999))) (node (node (node (lf 1351813) (lf 1711436585126035516) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 15704580202) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139100905971869) (lf 139103053766861)) (node (node (lf 14161191059) (lf 3227927) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 105565196386356) (lf 4228259887) (lf 4228259887)) (lf 14161600707) (lf 59930430971941)) (node (node (lf 120407194837147) (lf 3178833) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571364) (lf 136353669906516) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906480331) (lf 61030211084331)) (node (node (lf 2617548835) (lf 3441023) (lf 2617548835) (lf 2617548835)) (lf 136901614280873) (lf 52232641470487) (lf 17114718415))) (node (node (node (lf 630801) (lf 140203773386943) (lf 630801) (lf 630801)) (node (lf 128104447385737) (lf 1187912) (lf 128104447385737) (lf 128104447385737)) (lf 69823216672815) (lf 69825364451407)) (node (node (lf 117108257235091) (lf 3424553) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 12214517814) (lf 16040452263) (lf 16040452263)) (lf 954875284410613892) (lf 1062977070777794724)) (node (node (lf 6241394717) (lf 3342687) (lf 6241394717) (lf 6241394717)) (node (lf 101717107859607) (lf 139652607492186) (lf 101717107859607) (lf 101717107859607)) (lf 7449731143) (lf 1071986469458690250)) (node (node (lf 8338730055520019054755) (lf 12885426181) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 94905178115550791936065562) (lf 5704851481) (lf 1908945))) (node (node (node (lf 647185) (lf 16711950529) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 98966247473176) (lf 129205167038635) (lf 129205167038635)) (lf 7084410014100092207262) (lf 6510338141)) (node (node (lf 84023517438318590189256710) (lf 3408183) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (lf 99135754491495030974873608) (lf 131407143297191)) (node (node (lf 2214846491) (lf 3457387) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136309) (lf 136355146301546) (lf 66524279136309) (lf 66524279136309)) (lf 1008921229322190992) (lf 16980484331)) (node (node (lf 125905692565667) (lf 15704342533) (lf 125905692565667) (lf 125905692565667)) (lf 855786745484361882) (lf 122610379350227) (lf 1728691)))) (node (node (node (node (lf 1597575) (lf 8523833451) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 14227767303) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115557187741) (lf 68725987057693)) (node (node (lf 1450129) (lf 3326221) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 116559507521576) (lf 11879686315) (lf 11879686315)) (lf 12953559201) (lf 15772459235)) (node (node (lf 828746454143238280) (lf 3522881) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1482805) (lf 15301640264) (lf 1482805) (lf 1482805)) (lf 1053962173398221003) (lf 128108608659625)) (node (node (lf 53330676293663) (lf 3187075) (lf 53330676293663) (lf 53330676293663)) (lf 101717107974297) (lf 51132995624981) (lf 69826438324303))) (node (node (node (lf 319495) (lf 2089087) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 16912539772) (lf 1384489) (lf 1384489)) (lf 9298023808194401632412) (lf 123709890928797)) (node (node (lf 12013756563) (lf 3244315) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 119858847760436) (lf 7449468971) (lf 7449468971)) (lf 1613893) (lf 13134568224772871192612)) (node (node (lf 102815008776339) (lf 3359063) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163456660) (lf 15033172054) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738501) (lf 109412288176133265261609034)) (node (node (lf 3422871587) (lf 1105925) (lf 3422871587) (lf 3422871587)) (lf 136901614182553) (lf 8120885333) (lf 140203773485263))) (node (node (node (lf 630813) (lf 17114833121) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 1187926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691405487) (lf 105784551419033653416149022)) (node (node (lf 99516339658901) (lf 3195179) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 126456051843126) (lf 35737416622121) (lf 35737416622121)) (lf 1026937276964839556) (lf 61029808365607)) (node (node (lf 10805813403) (lf 3375461) (lf 10805813403) (lf 10805813403)) (node (lf 135802505322647) (lf 136354475212896) (lf 135802505322647) (lf 135802505322647)) (lf 13893198023) (lf 1071985919098699946)) (node (node (lf 29140078338083) (lf 14227767301) (lf 29140078338083) (lf 29140078338083)) (lf 105016045559963) (lf 8120967193) (lf 1071986469257216176))) (node (node (node (lf 9961593105864873607174) (lf 3187075) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 10201137176) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588483047582) (lf 15101321425)) (node (node (lf 100615985488019) (lf 3211577) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187603) (lf 139650460008506) (lf 3557187603) (lf 3557187603)) (lf 58829979639883) (lf 9076843046387410583718)) (node (node (lf 6375596059) (lf 3342701) (lf 6375596059) (lf 6375596059)) (node (lf 31339772715033) (lf 139654620758136) (lf 31339772715033) (lf 31339772715033)) (lf 5704933443) (lf 130307900350669)) (node (node (lf 125906229469349) (lf 16912449541) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504365) (lf 121510733373595) (lf 16712130743)))) (node (node (node (node (lf 873787397950718084) (lf 8255266875) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 14630838362) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021037) (lf 105181121531399715324264476)) (node (node (lf 1812111379) (lf 3260687) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 125355600674856) (lf 11879686309) (lf 11879686309)) (lf 5570601027) (lf 15504007363)) (node (node (lf 32437673631771) (lf 3195205) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464596172608782356) (lf 16912449608) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241755211) (lf 16712016101)) (node (node (lf 88521357631641) (lf 3416479) (lf 88521357631641) (lf 88521357631641)) (lf 136902151184567) (lf 121510330785989) (lf 13503516619794991923246))) (node (node (node (lf 1368199) (lf 1720444884831944766) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582308) (lf 11275477032) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356244511) (lf 9298167940976408625308)) (node (node (lf 29138736029715) (lf 3277089) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 128654940913716) (lf 11879702699) (lf 11879702699)) (lf 55531042054213) (lf 125909316706469)) (node (node (lf 837756402579759250) (lf 3391835) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835947558) (lf 16643981398) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1695823) (lf 131407546245323)) (node (node (lf 11476967587) (lf 11274616837) (lf 11476967587) (lf 11476967587)) (lf 9150449853405433495704) (lf 6510272537) (lf 1958121))) (node (node (node (lf 1286277) (lf 2089185) (lf 1286277) (lf 1286277)) (node (lf 58827831894059) (lf 15301640209) (lf 58827831894059) (lf 58827831894059)) (lf 106115691372703) (lf 140202833862863)) (node (node (lf 6641530511650192507012) (lf 3260721) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 139650191573046) (lf 11879702701) (lf 11879702701)) (lf 56630687899719) (lf 13208364209916567371814)) (node (node (lf 10805813397) (lf 3539301) (lf 10805813397) (lf 10805813397)) (node (lf 9076653869361651925142) (lf 128658162139236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040714439) (lf 59930565189677)) (node (node (lf 55528894308389) (lf 14630469637) (lf 55528894308389) (lf 55528894308389)) (lf 105015911276715) (lf 52233044189211) (lf 811059))) (node (node (node (lf 1433735) (lf 3260675) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 123155503644696) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 35738221944865) (lf 1859683)) (node (node (lf 819742003734659206) (lf 3440955) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959840803) (lf 119859653066816) (lf 3959840803) (lf 3959840803)) (lf 12175328519692063703115) (lf 66527500755045)) (node (node (lf 10805829787) (lf 3359091) (lf 10805829787) (lf 10805829787)) (lf 35737953542169) (lf 5839151123) (lf 16980484325)) (node (node (lf 8412526037914533249156) (lf 1105937) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570860061) (lf 999920078253867162) (lf 1144050661371723958))))) (node (node (node (node (node (lf 548899) (lf 136905775456441) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 12214919222) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311901) (lf 53332555817045)) (node (node (lf 927837191354318982) (lf 3547567) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 138548666662936) (lf 7315234859) (lf 7315234859)) (lf 11806208974138999439392) (lf 7181492323)) (node (node (lf 84626873552489231146975240) (lf 3309885) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12148170899) (lf 136352327729216) (lf 12148170899) (lf 12148170899)) (lf 129207314784459) (lf 57731273269289)) (node (node (lf 12819095707) (lf 3375481) (lf 12819095707) (lf 12819095707)) (lf 35737953443865) (lf 14295916691) (lf 139104127590605))) (node (node (node (lf 565253) (lf 1711436586065690684) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 15435874311) (lf 127005875298467) (lf 127005875298467)) (lf 139101174472877) (lf 121510733455565)) (node (node (lf 5570256915) (lf 3227925) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 139649252048936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161584323) (lf 1876069)) (node (node (lf 10404368998033204142098) (lf 3195211) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447589) (lf 125358553464916) (lf 103916265447589) (lf 103916265447589)) (lf 14027432139) (lf 1925227)) (node (node (lf 7084274890716363292816) (lf 3359103) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115288703129) (lf 990909030104334484) (lf 17114718439))) (node (node (node (lf 756683911430455428) (lf 17114718431) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716168335525) (lf 12482723857) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705591) (lf 69825498701903)) (node (node (lf 83417800140907063963435012) (lf 3227943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 105565330604086) (lf 12819226795) (lf 12819226795)) (lf 125907840311491) (lf 1062977070778040484)) (node (node (lf 4093878299) (lf 3342685) (lf 4093878299) (lf 4093878299)) (node (lf 101717107957927) (lf 128657491050586) (lf 101717107957927) (lf 101717107957927)) (lf 6375989323) (lf 131407411962027)) (node (node (lf 15235080355) (lf 12214902838) (lf 15235080355) (lf 15235080355)) (lf 94905178124558541550665770) (lf 8120967253) (lf 1941737))) (node (node (node (lf 918828892453732484) (lf 2072769) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361732267) (lf 16912449553) (lf 129204361732267) (lf 129204361732267)) (lf 140200551866543) (lf 1144037465621381278)) (node (node (lf 47832447000599) (lf 3473717) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460909) (lf 119859250413626) (lf 12953460909) (lf 12953460909)) (lf 126457193447558) (lf 131407277777095)) (node (node (lf 14832607389) (lf 3539303) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558581) (lf 136354877866086) (lf 35737953558581) (lf 35737953558581)) (lf 14027448525) (lf 13429720636300764741676)) (node (node (lf 99517145063587) (lf 15301910628) (lf 99517145063587) (lf 99517145063587)) (lf 855787295844221082) (lf 104576584825608357357895706) (lf 2023603)))) (node (node (node (node (lf 1597573) (lf 8389615723) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 12886007872) (lf 56628540203047) (lf 56628540203047)) (lf 95509714830349899919622172) (lf 68725718605853)) (node (node (lf 663569) (lf 3244301) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 102265856147496) (lf 4094009381) (lf 4094009381)) (lf 12953575601) (lf 7181459491)) (node (node (lf 6789122479188201341064) (lf 3408193) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824099) (lf 704584) (lf 12550824099) (lf 12550824099)) (lf 129207314768067) (lf 66527500509225)) (node (node (lf 14966841503) (lf 3473785) (lf 14966841503) (lf 14966841503)) (lf 94300641436780481776779288) (lf 1744981) (lf 69826438324327))) (node (node (node (lf 1613957) (lf 16980484285) (lf 1613957) (lf 1613957)) (node (lf 8486322021408760414342) (lf 16643981319) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7084401006900703232156) (lf 139103053766813)) (node (node (lf 10403111059) (lf 3424537) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 12080185396) (lf 7449485359) (lf 7449485359)) (lf 15235342531) (lf 13134568226422340206660)) (node (node (lf 102814874558611) (lf 3211601) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571348) (lf 138552693194836) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432133) (lf 59930565173291)) (node (node (lf 2885984291) (lf 3473791) (lf 2885984291) (lf 2885984291)) (lf 136901614280857) (lf 12617996332616565440534) (lf 17114718383))) (node (node (node (lf 368645) (lf 1148553160883421374) (lf 368645) (lf 368645)) (node (lf 6789194545579406164104) (lf 14227767313) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216672799) (lf 69825364451359)) (node (node (lf 99516339626131) (lf 3457321) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 119858981978166) (lf 16040583343) (lf 16040583343)) (lf 1026932878448541828) (lf 1892455)) (node (node (lf 4093878293) (lf 3490145) (lf 4093878293) (lf 4093878293)) (node (lf 135802102669479) (lf 125359358771296) (lf 135802102669479) (lf 135802102669479)) (lf 7449862223) (lf 1071986469458690218)) (node (node (lf 1351717) (lf 12885991488) (lf 1351717) (lf 1351717)) (lf 94905178124557991190806554) (lf 8120868889) (lf 1908913))) (node (node (node (lf 385055) (lf 1843393) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 100065759117336) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751548590) (lf 6510321697)) (node (node (lf 87421443301523) (lf 3424567) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691421747) (lf 128655343566906) (lf 3691421747) (lf 3691421747)) (lf 1663051) (lf 9076870068535266394310)) (node (node (lf 4228128799) (lf 3178861) (lf 4228128799) (lf 4228128799)) (node (lf 35737953558569) (lf 138554169589866) (lf 35737953558569) (lf 35737953558569)) (lf 1728595) (lf 15906726093)) (node (node (lf 125906229436579) (lf 15704563818) (lf 125906229436579) (lf 125906229436579)) (lf 1548349) (lf 122610379350219) (lf 135255098540210)))) (node (node (node (node (lf 1335443) (lf 8523833435) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 14228185172) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665325) (lf 68725718556749)) (node (node (lf 1712273) (lf 3162383) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 11274993704) (lf 11611234469) (lf 11611234469)) (lf 7121298999747529801888) (lf 15369789635)) (node (node (lf 828750302635278472) (lf 3547567) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538661834789) (lf 15435874376) (lf 33538661834789) (lf 33538661834789)) (lf 1679437) (lf 16712016103)) (node (node (lf 53330676293661) (lf 3219847) (lf 53330676293661) (lf 53330676293661)) (lf 136901614297269) (lf 6241820741) (lf 69826438324271))) (node (node (node (lf 581639) (lf 69826438225983) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 17046757502) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808193998979228) (lf 139103053717709)) (node (node (lf 14161240211) (lf 3277083) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 123157382692916) (lf 4228243495) (lf 4228243495)) (lf 55530236715075) (lf 13134568226422339960868)) (node (node (lf 120407194820755) (lf 3408215) (lf 120407194820755) (lf 120407194820755)) (node (lf 1499191) (lf 15301640278) (lf 1499191) (lf 1499191)) (lf 15906480325) (lf 109412288176133265261609002)) (node (node (lf 3422904355) (lf 1089543) (lf 3422904355) (lf 3422904355)) (lf 7084382990303170461848) (lf 5839167513) (lf 140203773485231))) (node (node (node (lf 630829) (lf 2089209) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 14630469649) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405471) (lf 123710025195727)) (node (node (lf 117108525703317) (lf 3260715) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416605737) (lf 128655075131446) (lf 35737416605737) (lf 35737416605737)) (lf 1630279) (lf 56631493189671)) (node (node (lf 10537361557) (lf 3391845) (lf 10537361557) (lf 10537361557)) (node (lf 135801968320663) (lf 138553498501216) (lf 135801968320663) (lf 135801968320663)) (lf 14966972619) (lf 1941613)) (node (node (lf 55528894275619) (lf 14228168788) (lf 55528894275619) (lf 55528894275619)) (lf 103916399648939) (lf 8120770585) (lf 1007715))) (node (node (node (lf 1302673) (lf 3195139) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 116558433779736) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371806279240076607646) (lf 15101321377)) (node (node (lf 711652314142883974) (lf 3277113) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959873587) (lf 12885491776) (lf 3959873587) (lf 3959873587)) (lf 58829979607107) (lf 9076870068535266164902)) (node (node (lf 4228112407) (lf 3285391) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136297) (lf 139654889193596) (lf 66524279136297) (lf 66524279136297)) (lf 5704933395) (lf 130307900350637)) (node (node (lf 125906229502117) (lf 16912523388) (lf 125906229502117) (lf 125906229502117)) (lf 33539064504349) (lf 122610245066907) (lf 17114783975)))) (node (node (node (node (lf 1089541) (lf 8255135803) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 15033171975) (lf 127005338443943) (lf 127005338443943)) (lf 139100906021021) (lf 123709890978005)) (node (node (lf 3422724115) (lf 3293455) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 126455112319016) (lf 12685025453) (lf 12685025453)) (lf 5033746499) (lf 15504007331)) (node (node (lf 50029725442067) (lf 3227973) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363446580124630417428) (lf 17046683720) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497035) (lf 15638241449)) (node (node (lf 123705863954589) (lf 3441021) (lf 123705863954589) (lf 123705863954589)) (lf 101717107875993) (lf 121510330671253) (lf 16040943847))) (node (node (node (lf 1630343) (lf 1720444884026638398) (lf 1630343) (lf 1630343)) (node (lf 89464347790445215167578120) (lf 12080021521) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823350956091) (lf 1826911)) (node (node (lf 46732801122323) (lf 3178789) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 136351522422836) (lf 11879702695) (lf 11879702695)) (lf 55531042086981) (lf 130307766132933)) (node (node (lf 981871590655615122) (lf 3440987) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835947542) (lf 16912449622) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436465227) (lf 131407546245291)) (node (node (lf 12013838499) (lf 11275378728) (lf 12013838499) (lf 12013838499)) (lf 9150449853405299277976) (lf 8120885321) (lf 16040927441))) (node (node (node (lf 1679493) (lf 2089153) (lf 1679493) (lf 1679493)) (node (lf 58827831861283) (lf 15435874321) (lf 58827831861283) (lf 58827831861283)) (lf 140200686117039) (lf 140202699612367)) (node (node (lf 7822122132367603810436) (lf 3309873) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702697) (lf 105565599039546) (lf 11879702697) (lf 11879702697)) (lf 56630687883331) (lf 13208337187768711561254)) (node (node (lf 12684894365) (lf 3359079) (lf 12684894365) (lf 12684894365)) (node (lf 9076626847213796245654) (lf 136354743648356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040845519) (lf 68726792478797)) (node (node (lf 55528894341157) (lf 14630821978) (lf 55528894341157) (lf 55528894341157)) (lf 105015911276699) (lf 51133398278171) (lf 679987))) (node (node (node (lf 1695879) (lf 3293443) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 125354526933016) (lf 1417261) (lf 1417261)) (lf 11806208975238779568176) (lf 6913040483)) (node (node (lf 1253401) (lf 3522875) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 123158187999296) (lf 3959840787) (lf 3959840787)) (lf 120410416455883) (lf 57731273498697)) (node (node (lf 10805829783) (lf 3391859) (lf 10805829783) (lf 10805829783)) (lf 66524816023605) (lf 6107586627) (lf 15906676941)) (node (node (lf 8412526040113556504708) (lf 10201653272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738221977645) (lf 999920078253801626) (lf 2039929))))))
set_option maxRecDepth 524288 in
private def p2455142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30c2624c2210de1311e322883c988b255c4654c438596021a620c8e3121d30fe2cd89d48a87150c41c49019202103a471c99d11c5255e4ce8956987b1e140334c399872200261dc4a30b41262e3c786e291d723ac4d4890c9107220c4c548b1932a22c261cc98b131a244261bc83d0a9e20ea61ac075024e2264459c997116530ce605883c934f22244d3883c98630c241ae4c2f8996019a616c7f506020e5c1ae4c2b87e620a2467c8e70482221644288ce985313142d04c278f12019a612c829184726244cdc99d1335308660488e0983f190c41e4bff97fe233a60ec78d0de130662c18c189837143c3014c198c3e17f260bc31f182b221c4744427884e019a609c989133a238c18f4c1186020e4c1af4931933a24c2607c3ad101530364ad88e69817261c604c9a9134d301e4af8986980b18244144c0389b61b6a600c67f0d652ffe4bd898e918f26144634bfd878e23e644488f897f70094011831e97f31a1c3f04bbf977e238a5fbc57313a92fd618087f5072e0d7a5f9c4e10d0e1e4436d48d792ee235a5f8c2f107f20c6a5f7c2ef06d2082c18f86df11c2257e4d4895e97db12f43594beb8cfe1ac25f4c1670c7614ac29c875297cf1084033410185de269c4d688891106238448688ef063a1204080833e97cb1b2436385370f02019a5f1c6c90d8e14dc2664bc78aba2f1a5f0c2750ea92f7e3f987ee97bb1a043ac873497b71a043ac8ba70e6a2f664cc8bcd935225a25e3c2cf010d2eae3f683d90bf918b63168b53101e2eac5ab4bc192ae2efe4ce8988977b0cf436e8ba391e225964bd8964841f0834107877b97460022316c62d178e2d62058c0b10fdd18b63bd8b570c5a2ef4139827504da296c51089e3102e2f045a1850f0a1a141c5df801d010e019c09d83110c5e2eea5e3cbc70ef718b45de827304ea09b452d8a2113c620344088b591686143c2868507177e007404380670ef604ec18884691797059c1f34bbb87ce063c2fe477b8c5a2ef4139827514b628844f1880d10222d645a1850f17b200743b6c13b0bf918b65de82751442278c31687e9177e2d0c4088b570ef61db24adc88512b52ed6073833e908f082c19e477b93c628845de82750c5a2efc423462d977a09cc1368a5b1442278c3bd8bbb16b2203440b8b57168604e409d8133010e2ed43bc80670e9a18b42af85fa97771dec5de827304da296c51089e310a62d5c4088b43027204ec0998bd917762ed403385fb178714e43a6477b8ef6180c5e148479686205c3d08b588ef71dec5de827304ea09b45e58b43102e20445ac8b57179a211c3b6c76d0e992f363f5884907cd2f2e52d8a2113c618045ec8b59101a2d5c5e5862f00cd1dee5de827304ea296c51089e307b62f345ac877b16ae20445a18bbf0c062f66330865f010d1dee5e6877a97ab1b2c362872103f12f365de83db04ea09b452d8a2113c6203440b8b571686107c0338bcb8c5a18045dfc58b0b1200725deca5b13c62ef45df87e90fd60fac5e58bcd16b2203440b8b571686107c20e860117a718b40334bcd97962ef45df87eb07d60fb43f48a5b1442278c23484671776021c3a88bd716ae20445a1865f0c052f2e5de8bbf0fd60fac1f68a5b1442278c5e08b5908d2119c04385010a1a2f4a5dfcbbd14b628844f18bbf16b22f645dd875517960fac1f4830f06222f3400e4bcb9442296c5df8b5917b22eec3aa874f177a278c5eb8bd516ae20445a1850d010e119c5e583ec97b32efc5ac8bbd14b628844f1846907d20fb43f6830f062200745ea875317ae2d5c4088b430cc2180a5ebc41f0ef12f5652d89e30a1e14145e9cb4310222d5c20f841d00cd2efe5de8a5b1442278c406881716ae2d0c5df850f17820fac5e5c30f062200725e0c80d16ae107c5e04bbf8ea61de420f862f07d61fb43004bbd94b628844f18bbd02b22f0c09c813b176a2f245dd8b59101a2f045ab8779177d2f263a78755054a14b40334bbd977a04ec5e14bc790a62d5a5deca5b1442278c5da8bc7027204cc5de801d061e0f945e4874f0eaa1de42868b57010e20345e54bc7978e04fc0ad8b4310222d5c5e8c76d10652f1e5a1881116ae205c5ac89e314422ed452d812b0ef22f1a5deca5b1442278c09c8133176e143c3bc875516ae20345de4bcf859607325e6ca5b1442143c2858b43010e205c5e5c46716b12f260c38a5b1442278c16780870f6a15645ac8bbf101a205c5ab8b4302661de25e3c7a10e9d2f1610181cf03992f0e5a1881116ae205c3bd4bc194b6278c406881716ae2d0c20e850700cd2efe52d8a2113c61d4c3a886a10d46007409d81351686205c5decb5917771edc3da80869773226443cc05910f22232439c87300112ede350850f0ea52ed635086a300392ece004805910e626544454bb1867a2ebe4c38bad935223aa5d5c8150ef7214c5ac47798ef61de40334ba9888e20ea5d3c403104d2e9628484b2974701d443b899711312e8644c8074973f220c4cf4b9d895212943a64b9b84361bd25ccc2210de92e5e0f38330972b03642d24b9386fe2b1a5c8cac7171f0e245464b8d97122cd45c5c5d1161d2e262dd85bf16252e1e56485bf15992e165c18ac706fe2aa25c1c36d06e62ab25c0cb7b16ff2df459085bb16492df62e385b516692dee5968b3d0b622d525bcc02b0156055c09e807700cd) (ReplayFast.packedGroup 6 0x130601384c08acb023c2b240c78046031a5e9c80d174d2f1e406883a8adb203c5ee44e987523182273c02f190513960178bd289a300fc27242eb807e139a0d3c03f09d1011e01784d0807300e40234097812e15b206ec02b01b9037e01580de81c300ac0704095812a0baa049c093034d010e01c8042808b00e402244cd807e2f1a07bc03b01ed03ee01d80fa81f300ec07c4231807a08c2115c03d045503f601d80fc840300bc266402d805a08020d4c093035108be01e822e846700f4119422d807a08b2269c02f09a5133e01784ce89ab00bc26a41ff805a07fa0fdc02d03f507f601681fc83f300b40fc4d218a523482219c02f08653616390880a9b070c246a04d8183320df42404d7f80ca10da5fcc50d0bf525fe4ce897f17f135f61b58bb492db25ec4b64d698cda20e24b5c31b11cb26344724899933a25aa446c80d1ada1e5403a8899132e22346b487610ebe01626bdc26505a135e60c483e69aef1dbc3b880669aeb09b41f24897912e01d26b9c5010e9935c658685bf164135be29a86ca99ab137466a4d6d8c2a35ae20588289ad3209c412840b0812184c02c4d6785760ae419e4d65889e358e324883c9ac30304205831c9abf054418e489380b2252c4494d5d8c122c8a6accd5914ed356e40688269ab3170c590487790ee002262dcc5b07c9247e4c2891e9aaf09cc1f24d5587de0f9248ec9971239354e0e281c307c9354640886091049353e14b83e49a9b1e344274d4b8f1e20e26a4c27507c9351e2bc8b229a8b0fb41f28159179131463c08c509a871ac435b868309813506110835a9a7f0bdc22383c89a7b2ea441d8471887e2b1a237c22706c50d86238808108dd0d661b087e706b131263fd8c489a77194c41e4caf8d3e1fec6574d3989ca154c2ae87d49a6f2efc18d46378c7218dc0334d358926122c1ad442f80c601942174d338dfa200460386de9a632bbc1f98b0497c72f8c01786c89a5f0dbc696c2f708760cf2695c97f0fc12ef63438bbc9a5307a43634d198416346436d4c43807a310a693c71d0d99332e17882ef158930360ee8c0d1995349651880868627006400d83129a4719fc3408b64912f265444b4c0d981a0c6a690c4a50a2531be36d8c6f0d5d347e015802f0b4d34760b185a29a370bc418d4d1997460cf268bc80f0eb2209268ac80d1951344e4068824926726344994d1186121fba4acc98d12b122be4c688ae9a1334244d743b7876e202a687c71d1015248e4c689229a1b1a1c3c78cc29a17267c477833e91e7245c4794d0992ca1b6a683c815107534163a583ec9a070c043f74d018fb220ea67fcc0b107133ce679883c86270c4c3f74cfd997a20e267dc21b0de133e6611880099ef10e41ad4cf586063192532c7130de119a6532866914a929964348a6499e7302c4004cf1860e1fba677c69303ea1c543644ced887e20ea2c6c01700361632675c6810d61226e44d807499d31c44362494f92a2253a5eccbd90e6d339e3f6850f176e0f8c30146e789921b1437384b299cb1d5c3634ce387de20a2615c81307f220a203cc07914aa19cc42b8a5b0b762992528c813185519a62df8a4c80f3294403c80770cce187c3344ce1934a305418d4cdf86060f9a66ec0d90231336e63b882899b3209466bcc771071335634386da99a70bbc18d4cd182361792666c0bb1999333e0698332877b0ee406c83bc999b12d42d24ccb83ba2faa664c74707d9331e3ab86ae998b030c18f4cc384161b72660c33d197f26b4477c98d11dd32f64d68963931a258a5f6c1dd063630345f64cbb8d361d3265cc3010d261fba65bc1dd064529465288a550b66293265ac3a106bd32ce5e086b09963089c37c4caf844e1bd248ac9b30902221e4438914995b1374655c78f0db532a63228838973f2e7c4ac4ca7872e0c041964ca589ba1b7a651c78f0db9328630285a6897712ec3574c9f8af621ca64ec0e708760cfa64dc80f0eb2209a43bc99710ed2ee65dc807499330bbc19f4c7b902a1e3c63d4c9787e2120264ac37f05e20fc418d488b9116016243ac709097a1aba439c87510e5324e20188289923030c18e4c8f80ea1e7444f894b12f1323660686b0924b26544924433894a14a4269443188660184218434d83760d341984c8b8b0617f2644c3990853088412b44278852109a643c7ab044a1bc2642c39906b5320e29a84cc97a714d426949698d261b22444c82b162e1c3454f482b8dfe1c04549462f8c5e2f4a2f0c82b133222244b4897d0e6a17843f04c63931e2002474c8e918c62002640c81718e531fe2da89d485c70b8c12c4c7d8f4e1bc263dc441107531e64128c7798122662638cc7113e131d63228c73888220f2010c0250042082c38382409273263449c4935935224d2638c9d910d227842dc89d098df257c4aa4c0193d230044f24c6d80ea114444e8977121131ae3f18c6983ea1c7c3634903932e240a633c4dd0db5319634a87ee8a8707d438f86950ed61b1a2a0c5410a85318e443899298c30c0c208832c98bf0e94174849691432534440c0751102228262ec3f90791316e3f5874e98b31e6441c4c5785de0c7a62ac3971015106e20d883298a704ec1f64c518efe019a468c88711a123364c688cc989f30244aa4c3d989a20a2600c027004a30023c1c783187931365cf88e4989719fc36f4c3188a6)) (q (ReplayFast.packedGroup 6 0x3892474c1dd0e1623a468d4e3183ba1ada717c9ad1c5b2394715c31d1c5302ec2d14ded9366221c4d588fb135a2394178843f07e237b2713c2b51869389618e83c908fe3604240809d02860b5406488a7113537ae04e8dea9c47155c6904e218b0618a42d1492d925a159270fc79f0ddd38763be86c69c3723fc4d94e19870638161788e049c2f15d42bb88729c2b160443d4cf3887e0e2467947698ed201644ba48d784c6235c4544e1394be289c5dc4ccd83ba3332708c70f1629383e2e98a88999b255c47186b3199a0c7a705c6c71c162bfa706c68d0afe24ea705c1cf192933fe67f88009c13325411c847e9c0f1b2436282a303f138161fa8e0383b20c6a700c925111537fe21f8afa9bfb08ac00d81bb17c537ee6fc8b250b662c4a6fcc5b10b722c326fbcb571b962cfa6fac887136537ce5ac8b410b722c7a6f8cab71b922aca6f7c71d0d8d37b618e83c91b0212040a1809d02da37ae09380c91bd3229c45a4de7888e0cfa6f2c6870f1e24ec4d588389bc715742684de18d261c4c3f986ee9bbf2dd45ac85bb16812e265c48ddd971a2cf25c4cddb17122d526edc5bb0b722c6a6ecc0d70b51375e2c284c90965375634986c49ba72dcc6e8c5bb167d373e2258449177137363f5835c9b9716e458e4dc98b722aba6e3c12317653716453888e9b7f36fc5934dc3965e2d5c6e0c5b1167d36e66dc81249b7f2d3c2d88b36915b22b444d4dbd946e36ee49d89aa984310fc4e38c21107936e64598ba09b6f36dc1c4837f151536de5488383155936d66da837707062aa26daca8b06da2a324e3c3f1138d36ce40c84708c8319046d98b430c962cd26d9c6430c8a2cca320cb59168219045a64db185ee0cf26d7c2670ea136b613a8d449b57036c211832e9b5336a4546838d14dd36a61bc837714d5369e56b875915a5369654d8da38ba22a4a6d0c189027d367e1c68041048936765b1870b154d366e628806709961b2a6ccc2c9059a07326cbc2751aee1d3a6cacd770e99364e04285571b231d544dc82769b1f204c4078aee9b1b063407d4d8b833219c2651c68719452fae5a98609168d11c62388bea9b1310fc2238ac688e320f451b84709a8335046c3cb710eb22d8a6c1c189027935065b88ae716c534ae6918c0d8eb21aba5f5cadf18e62b12573c6810d5d28de223883c946b2bb456a82f7088e0f1a518c0810ccd199635183050fdd198e33280830cc528b603f807b0ccd28a63de87c70e992896409880d15e928062c286a10fdd27f650089fc9443063407e4a1d8d3a1bba50dc3050fde07041964091865e0cd418281fa805302440144a17942e2a341b88a6a942f0e1c1b78a6e94272d3c3048b44940f182459a4a0194022cd42e18a7c936b280c4da8a071049283e505863b0b41282e2d281650b41277e18385870fdd01e603c862713bd281e41383f9156e182455a4a039022204c5734a018b76175453c49ff930616ec00e49d7802e0c1c4eb49fd96aa2cf42de8a8493f7018c09e49f7807e00f437c49ef8e9e27ae36589b7837a26da4f3ca6d07462aa24f1c1dd17e1277e2f7862b1372019a4ebc0d3139f0cc419782a103f5272e2c1850f0a0e17bc26785a0936b26d457388111049271e178837b1387077418d49bb8a1e12ca4dcc74d05361d524dbc29703f126d6574860915cd26a60ed8bea933b1c04606401d93b600724cbc9d7136926564e789a8931b271c4ce498593ee265a4c1c9e3132926064f9898c92fb27ec4c2497b93de260a4bbc9d3130125c64e1897c92a726ec4bd495193d625da4a5c9e712e125064df89529217272c4a8446f93be252a043c7fb08dd00e64dc8940806326dc018401f803e242a014c0290071010e0148042808b00a40224015802a021a009c013010d00460088086803b286c00e49b5942e00724d4ca0f00392676503801c932f28d400e4995944200724c6ca310039261651b801c930728b400e4981942600724beca03003925ee4ff801c92ef28a400e4971944a00724a9ca0100392546505801c9297287400e494193fa007203ec07d003901ee03d801c807f00fc00e403d807a0072018c0310039242e4da801c80ff01fc00e403b8076007202cc90b00b101d64a580748013252c0044929929624a2455c94b11551a464bb8690912325dc448487f92ee21fa43ec97710f923764bb88dc90f7261443d48c1930a2302456c9851159229e4c288a6927b265c4b84927932e249a46ac99711a922964cb88a491a7265446948c5932a23123f0c98d0fc124ee4ce8d2a912b267444a491b933a24f247dc99d11f5227e4d4889e922f26a449d48ff922e23fa48cc951128112864bd84a08fc326043f0489f92fa1f8244ec9830fc11a464a986908943246c25048959232128203ac89f00e9224644e807480b3225402c488f911e016243fc89100b1002643f800890fb21f4004487b90f600225f0c6a317c1178640785e082030dac0804bed8e1a2fb2373c69d0dcd31be33f8c6e841f00d41074d39807e34e25edc80f17b534ce33f8d32869b0c2c1a6498b8d0e262a237c30b08dd32e63fd8d82990f1fec6a04c838ff632e25eec69f190d03b601980ec85b7023416d42d9811a0b620cdc08b0335032601180c8975320645d441e1804a07820f1c02503c5084e01a8212842300d41084215806a0852261c0270985) (q (ReplayFast.packedGroup 6 0x1df44338e0a80e72e0402d858f00e6190c2ea8aa31d7a2dca039c05b16f217545518b731692374c7528b671d5620645318a2f16e6163c4d98887135623ec4d6896311ca0bc47028867160e10fc1f88e451c4a0f241e3847f1a360c7403981210246074411c82370192328c46b4ea5954626b4472881910ce2c1c1f8837b1842346c5af81cf1c3b1c443498e1c9c132db43408b5e9ba726cc4438ea71ba310fc455c3f11b0117566e8805b16f217542c78dd3153226cc44389ab11f626b4472881905e2219c5488db7087e0fc464a83c9078e11fc18e82890242048c15482d9019222ac46f4dd380b626b444189b3110e23941c188010b760e0c7528eb107e238225bccdd30bb2163c02d8b7915463af67538da390320dec6f64b799b4617642c78819070637b42e88b7880b7016c5c68b549d670c2c754c6a30fdd016e40c805b107a10fc7598ea89d77246c2f54eb39d66374275cc18901713ade0c48600917b224445e4eb39032016c759883c9d6b055c05580dc9d6716ec758405b80b639ea68fc1570b4d2de64338af680b719145c0805b167d1e0e22380778e0a082c4008baf1b61016e3228a970c7e20641c18eb10c820bc41e085830c5201dc68f8c8b0bf616842d188e1023614a40ab88f907922de41f7805b0f0620ca758c43f1d4901de2c186291a3e16842d18c8b0bf602ec0ab80ab027a1294294831d010601dc1f785130ef220ca1fbc2f107ed2df65aa8b7d1649389e178831d07920f1c05f81751c4d3abe3b9883287ef0fdc6af4ead8a4a21e2755c37b1d4d3aa65b98ea790ce2c1a752c86715f53a8e1fd8827050e0f1a750c44b08922e824d4c7651351379e17b8de69d3f10fc74843cb878e0f2c17f812697631c141058bb11001025e29380969d230fcc739c199090129065208011002a004c4b84d5d8c2235724dacb4314b2278450f82f107f20f0451289b518561d5c292860f111e190459a883d0af226b44d587e111f619f41e486c702461c4c43d868916a117765a182f107f20f045128b5511d22d3c5c08e91185639cc47088f90bb93a464cc8c090c8220f2739c3f905e20c7405d8d1b039e0f044da8c2b0eae18144a188010df6168c3f486c6928726244c388fb0bbb30241e485dd10791a465aa894316aa1a441fc8d1b03a2073c178831d1c0a2d544748b4f168611242258a5913c2287c1e089b518561d5c292860f10f2224c5d088d912e6193474f8e911ce638343b34e9f931226ac40088390df6398673086c69d2323ec7484b8b8b762e2a74ec6090c8630ac74dcc7710793a6630285a29d2f16e45a04e958cfe1c043594e2b85e238aa748c09d01420f3449d82b31cf130d652c89e1143e0bc41fc8e9116aa2ff44cf899911ca23e4604831d079220ec41e8c37028a0274672817518692ff617883f91856209c2928bfd1d1e05240a883c9063a3a4e47288fc9d232c9452c89e105e20fe47468e91133223e460483c902ea20f2748c2f107f230ac41386050a4a2ff47168e8f11fa05241e44e8f8c3621fc4a24e8d9d1a1a464cf88830d213a3659283f911d229644f082f11856209c3028e2d11fa00140a8831d128730544c9869190021c3c58940058a4a0bc41fc861b1286251c4a288b100b23814143876111c230541e68993024e20040018005014e1c14348889e9d17004c4a04e8980262602717c2f107f230ac3028e891c5e20f271ec2f107f238f2744c66d185538f66b6899f1332239447c8e3c9d0f311c5904d619ada31346b04e858c8e192417883f91d0a267c4cc88e511f2302418e83c9078e20ec05e8e269d0b191c32482f107f230ac413861317fa21e44498ba112e63a1441d89ad1356239447d8e6f07913a1617883f90f2e0ad41e3876711fa23944f14bfd85e22ff26e2cdc501913a0e56685b9159137e66fc8b209d032e7c4134e7f8f1e2d9a73ece29064139ee3228b3c9cf31cbc1314e77965a39d62c185a29bbb17445254ddb9bb63772739cd1b1c0a07445d94e7189921682737c2f11c0a0c7443f809d116e049a672c2f107f21e5c3cd82b516a62d441e3869b0e2e23f447f88e5134a346c4f18827039e33945a741d985e2267c4cc88e50fc223e41e483c703721ccc131805303b2049c05f83209cd30bc41fc8891112e22dc7348c2b104e185c30c888b17fb38141438bfd11c139a6178899f1332239447c8e69079139b639982629cd703141904e6985e2390418e80bf024d399e4b2889c8d1b0e0c17883f91312261c4cd88e311f630ac4138e191a36390418e852503a202fc2ca888b111e21ec44f88b111a61a340938263079939963f986f89cc71a0455e4e618d261a545a88e5f8f1e2d4a4a6c37b07e210fc40c82f111c2238c47c8c09121e0f241e3883b107a12040ba82b50a9e050c44b8881117225340cd85b70ca915d62ba857710ed397634a86c69cb7070c13b4e598ae22d0272bcb0b08762b7272ac089011a0912729c11b0bf922b615782b9047903b619f8d67115a03b2728c71d1601393e3408b3a9c9b16c457d4e4b98820c72724c6a31c8f09ac3a74e4587e206542404e4381ce29aa46ec09d024e22dc46e82d89c830bc41fb80c5063938fe00a8011007938f618e8145079138ee39b851f0e7538d6349876b1c6938e634a87770d9538de3498e358e221b1a719cc47167d3896178843f07e2) (ReplayFast.packedGroup 6 0x11346b3883a9ddf09cc3a74eed88820cf2676c81919d93bae4068c9299671c2c0ee8cb310013ba60c7818907d13b9e2da801c9dcb1bbc37a87ab04553b8e341868510e5276e2d989da9dc3046408a817f03513b7e25f84b917653b7644f89989db7155c3004ceb830606a23bbc1df19d51dd63bb877500cd3b661d78ed781b20cba3c5c06300c21e2a76ac4df09c21dea769c42b085a019a766c2a11d993b4609986009d9f2a242e08b1e9d9b056421b4ecb87ce0a641f642b182fa19ea0d9c2b103660982764c1f50d8d3b1e201837b03ba3b12685c44105de342c5e94ec592b22394761c6b11d831f7418d4df19be21aba75fc62d15d13af652d80130022260a75bc68505e61f8270fc69b1c3d3ac62048765104d3aae34282f312753a9e1cb835a9d4b00dc43c8e969d3f0e9c6304e998d3a1a7c4bd4e978a9605ec5d04e8784420e8412a4e61817a0bd418e4c2f8b4616940b38c2e97cf36ac5f34d918fd63642723c70b100138be0098015007523a63268c58800b001421f894d11d238164378b0691d310fc4a685cb10de2bda394c38311d11a363cf86f0800b391c1fc843f089620644a6866b1d0e376c5248a0d160e27344748b0115ee3a143878989130e266c47188fb181230ac4138bf11c0a0fdc0028e2f0eae1ca40e7868d1a123982746c5d715ed3a1e437894c9d0b1c3c4004e3d805600bc2d447298a4a20644498e3d12e620e439487669cf31fec3f74e738bae170459e4e6f8b862c3a735c4cb19d139a632688389cc338dc5814e518c962cfa726c9891001391e4a6843f10ca21bc5844e4190ca2cfa5dfcbbf06390a0e0d7828304c506c60d881e29c7b3a3c3268dce9c67206447e89ad078e1cb441d468d9312266c615881907f2209c29288e307060fdc47d88e9089611246e7864d0d1a0012717c60d0c1e373a712c999122e178a47fc8ff1349382e2c1861f0b45228645086549bff12ac2aa84d09be3256c44e4c279632172c59547878f0e309a6f6ce5503ba2972120c24504820aac16d4ddb87060dec583494d929a37c26b7c7f30e2e202a337c66f090133961c38e9e992318541fe8828986b082c6d842078d16081c36e4c218b422ff62528b8b8a52133a51ec7e31c8d26fe75a85a6936b10fc739494d80b637ca2bbce9716b1076634a8d6f0d2a1b2c36387bd173a0802039c11b0799016e178881900b601cc50f89e114b22a6c4308b5707f221ac57f843f06f615dc59289b5107a30dc41d8ce503b225344cf8999134a239447c88871c820f242408175117b22f40cd494d903210fc4f08a59136a20ec1bd83f9143e30ac413860b0eae25344e38bf1169e073c38e8e60936b0dec1fc82f1135a26ac4d988e5133623ec4438e4118560f24240860b0c2e05b4737457786f610fc40c858f0aee368c61a85d90c8115de2c7837b087e29644f08819107a30844d689ab169e23944cd8bf11c0a2ff40e781d10bb226d20ecc3f905e20e0464888e1182a23e44d283c9185605d43058e68837306e473c412391ca0c72039c05b1032048c0ec89bf152a18446158999181215dc03949bf83b2048c410805b10320f045c58e9d10d610c4039886b15222a642c1858f137e28f41fc881905e226b44d58ded11ca266c47d836506fa0d9c615882707920f1c5358a8d0c0a1d5c08d825b0fea168c2d0880b0176035c3e78321039e0a9c0338dd18a5218025c5c05b03b215de21f886b1521076609183f900b620641788b8b1bb63a7443585770c2230ac4cc88f918120f2441e8c47186e20ec0ba81d88aef206474e8af906f637b474341d99432294c178899911f20f1c15a83c9133e23946e8807511222e8446c88b703b215dc2ba812703a239aa6f5cc4d1855376e21f886b1c9a2be2648c38119213586626831c9717048c1fc805b10320bc42c78ddb1716190c32486451bfe368c6b08e0b1c7a38bc4cf899911ca23e418e8deb0791382e1bd8afa9ac320641c08d611c5d368e2c186409ac3206417883811ac2190c1fc899f134a23944438dd11d2229245068e849717163c1fc881905e2382c5c58e9d107a26b44d58da311ca266c57e8c2b0b06181471785a306ca0da405d8ac706421fd40ee8e5110152e2e1fc881905e2112c224843f1b1227345248a0d14e61fd41d1880b0df61c7438b8b0116062bdc0ee867f1a12225c5c5899f12b223943f086b3064212d405d856f0b4934263cc84db1a123162705c58f10320e047058e9d107a26ac6d1899b15fa160c7174e0b887e374e2de8afa9ba3008c01283209b8318246154b8b87f230ac6b688270c261d9444548d781763a62091c12300b62184552412380b6048c4308dc1165d048e40c82f10b1e235c5c58a3313ea2d2c3218ddb161210fc1f8837b107a26b44d589b311ca23ec4438d1b063a38141e383c91ba211fc0e8812102460b546e94ddb90d6016a6e9c0c91146234c4398e0d04c52de621f883c91af016c2c785d911ae2e2c6e98da316f1374e40c8e329717218402d4b7d9b06180246bc05b087e235a5bcc86b1611235e435886116111a4675b85fa8bbb1dac362405b80b617566ed8b5480b7016c5c58a9b070617742ea8b7c8bbb206434885dc8bab163c1c188190bb2160c61a844b1d1901ce6238a9680b7016c4d688e5110601cc5ab8a9b16aa0e0c40086fb0e161c145a78b510d26)))) (q (q (ReplayFast.packedGroup 6 0x204c6484e6b8efe39aa706c81b1c19364e2af8d929b3f1c3c6cf4cab8d0e32aa373c5850dcd3e6e4098ff493531c044d44f6d8f563db2474c81711d13a5e01b8e96946f206451b4d3f903234fa7c2c6a31f0906e614381b89baf1a5c6eb4e5b858a396a35dc6bb1f353bd60e48ef49e9f06f47a74e998d363a62804c6690026004400a8950a00f19a40098011002a26527a3c0af1e8d38fe551822116cd310e3348c429b63004c71f4a4d888e36c2334c66914994016201900386ce334a800c30f0fdd331600b80dc919f01044678cc49fff203463a46d38da634527fec81307f23c1a7fdc64718b13fe606c83ab06612e6e2688b9a9fef18142d04ff587f2209a7f9c3a506593fc62208f5c9fdf0a3c145823c838b07141154fed837a07ea7f5c2750e9d318e4ad8c629fd308641ad4ec392ae238c7614fe78902121c15682d89fcb0bbc1a04a5b912e29563cd8bc7056e3f52334c66914aa296a6bec2ef1af93f8e00c80dc9fc3336c41d4fdf8e46202a7eec6111a253f6e1468293090d3f6614582d89faf1fd462a4fd58cfe1b72753c3011d4d3f4e1cb8d6e9a031d643408c9b0d620fbc0e7832c92cf0e2472348f386de110433f870104161b744b3896511e626bc6808eec9fa318246408c771a2532063218c809f9f1c8c6074fcd829a12027e5c40305de0c727e4c4071f8f18644144fc58746202a7e1c37306853f062c487ee8edb162c3b64fbf83de0cca7dec79b178d3eee40688389f73204c1f988269f6f037c1994bb588822ed27dac50f0bf52e6638a8b989f67302c6834fb19172066a7d7c28d08fd3eb60c984809f5704ec1f54fa98eb21ac27d3c5e30e5620e27d2c965135e3452795cf2b09013e8e25484d29f4304ec3004f9f997a20ea7cec4a9099d3e6e2548f569f3324ec4768bb49f2f15e46dd8f32816302cc0584f958b061fba7c9c5851ce13e4608c8117015203f237bc7e30ded3e3e06c85a29f1b1acc3ee831e9f1712ac3a64c8d8e1a077464689c697172e745c54f89958a2bd46868aee9e5f0d7c797835c9f0f0594273801901bd3e1613a87529efb0cc419681631ef93e0e181832d1f03105c20c80669eff0c1434c8331065a1b1c36481630a6e3df61528066979f1a8c39e82a3179e35127bdc30f062226327bcc7e707ce0fb40b3829900cd3dde1d683af008526c648c89b09eeb162c2c4898c9c2b14e40b380668aff15fc70a4f7386063b5a7b8c155027d36e62f585e302e605246dc4f6f92b2239476086b29edb1c647b5c21f0de112ee3b184ba948b29140098011002a26327b4c6970d3226327b3c83b186e05bc1578ba093ef0c1c34d87e7060a27dc18083031b2212ac37786f90e3208aa7b2c027004a1ada7b1c05912ea1d9a7b0c6ab1d813d7e06980db027d3b6e2c18edb19153d76177836706793d6e3f687e506b60d7c0c580f6986b2f9c19e833f0416039c5404be7967230d4572400b80162f9a769c00b1da538be0058e2e8f0f002c3c3477580161dd2617c00b185d38fe0058e3e9b37002c6cd4d978016365a6d6c00b1b5901f6005807c945b002c5164d958016365203cc00b00f101ee005807a8077002c01d407f801601fa01ec00b007900fe005803e93ef002c4fb4637801618da628c00b18a135160058d449aef002c6bb44278016109a317c00b0c5d2f960058be497ab002c5ea40678016019a5e4c00b17911de6005877897af002c5eb4a558b7229527acc16702b60fa27abc537099d3d5640b864b10713d4e29485109deb0a6477a4f5182b204f27a7c29704ed38f60ad813e9a6f0db417789f39a6e20024edc69b0ff61be2416c32f06660eb40fd41db880620b20e9c69b0f3e1bca017c209115a1b72015c1db03a62eca007c1d705e60c7a006c02f1301002e015800f001a002c4ed897693a716cc00e402b8016003c00689970056274c43489810b7e0072015c02b1c7a003c006800b13e537ae6f58bf093e718cc4ff886113e53d3634d87b31ddd3d2e40f864b19e53d2641387d70d613d1e0c280f69e8b061409f4f438e3231221ffc3ff03be0c8a7a0c2d703b608f279fc3f105e2267279ec64f1079030620580c106453cee3288c589e3308b41668f189e731e3c6834f37896e1a0c3594f35888a2ee2799c8170c9620f2743c71b1d0d05c62fd855f0e9905be0b7817110793cc63de884e9e5f0b2c1164f2d904e3cae4cd890e9e53204c4134f27901e20a2792c5bf12ed0aae15b82aa836b06d40d6831a85570aac23f4f2381362eca4bfc80f12fd00be01789529e43182c40888289c070ffc701428987fe0c6c144847e9e3f1c643784f1d84e60fb278dc54b0db53c66162874e9e2f0b3c23a4f1584e6119c1f64f13880611041778367135a26cc788c8e511de221c18d833d046e3c32787c80d0c16192c74d8eea9e1b100c23f4c9786ce10ec64b4f0b91b60b62784c17f01f9017e38d880a80bb20f461b88a0805f170c00e402b80ba00bc015805f0b4a38f42c1863a9e0f35844134f058f2a225a781c5490bd53c06227833f02f220f2718c7631c6214844124eff813a0492072c44f01ca0cfa77ec5830b4d3bee3218817107a179421c811b07cd389e7138e8e89130cc424483329df3126c27c490590fe24142064ef78cc217ea722c43d1c89358e40c844b1ac53bd61eb82769de7077c1ff831a9de3) (ReplayFast.packedGroup 6 0xfb2845c3331eba2aca844c06104d2421e1f283eb08d204fa841c2750e9e3e143da85109ee3105420980668b3b1fa436584cb0b3a20cc720c41f1c7b10740334d559aaa2d042c18b33102e39047b989871812263c4b289891132266c5298a1913b2161c3f687e91fea2cfc52d83ef1c7a0fac1f28187087204fc7b8883b186e20f40a0878d0c7e368c327908316761a043ac8d170f2e18342ed88970e720a1444550838fd241143a74a5b902e294c50c89d91936209c4148b3b0eae1d943b1860f0e9e222c3c6879f107620e459c817b0c9a1bf452d4ff59682160c59988170b0e161400e87ed0fd2219c4328afb166a19046398c1f10722b3421c878d07ca0fb46d6841f167604fc3c78185010e2ce26aacd5510a62cfa6aace411ee626244cd85870b0a00742c18b3310221fb484187ad0f5e3fd4009882708d23552841cb330fd2422459d874f0eae421a720cf731312266c2c38585003a160c5998275167639045a09083167e42263ac90879aa2421642e8b34a10739044298b409ebf0cb41de83329c83161c2c2801d04ea2cec34085831666206c0e182691ee6261c60489891132246c4cd89570782294c50c87e50ade1fa441a889f1c821e343ca878f0f2e2ce43788719152e3d7c59f863710ca1f1c59a86410836307c5598cb305ea1cac6dc4f5f8fd21e342c38585003a070c3f2827516761e3c59c86f90de213440418b0f0e322a5c37d87950b062ccc40d81bd14a628644ec87ed0b1e3ea464d903f03ba0fbc41e8ab30872337c7af83329c8320d42c38585003a09d459d86810b062ccc40d825b0e6e20e43ac8e411b453dce2c287e50fd23dcc840c6fb20fa2ce483f8de297b31a0464d875917b141fe83e8b390b0e161400e821b152e1c3c5874de38de2378c37a507d8e062c3a7b9c80118c33184566836d1ee62aca630c3650b0e161400e87ed0fca3184559838306fe2a5c57d821920d3114c1ad4c6186ca161c2c2801d0fda1f94630835f06b63d6c22980d915f641a41c48a9698c30d940dd821918c241ee54b838915f53dce1b2837306f22bec53c84111ee5323e41d8c37191d3ebe1498faea0f30dbc17c82051dd941de13483e4a0eb1e8c3d28010980b301435086a3128130163a6875305921e8c2a64a038bb2280c6025073a0e62a743828b5aa0e71bf43858a9e9c2b2d843858aa48cd319a470a4f778cd23dda7bcc6691ef13e0e3348f829eff19a47bf400b8cd2002a769c6691da51e1e33487868eeb19a43ba4c2f8cd230ba6cdc6691b35365e3348d969b5b19a46d64d958cd23652009c669002500463348010802b19a400a46378cd218da628c66918a135163348d449aef19a46bb44278cd2109a317c6690c5d2f963348be4808719a402140458cd20112266c6690999019e3348066979319a45e447798cd21de25ebc66917ad41c614989049c7b0fac1f281871c7941be3348db100220054009803f0de541b633f86fd0d5d41ae334862b0c4e019a834c7ed0b0a161c19881e70075419e06c815f02c23b5c3f685a2823b223c08e889a9f531a047d4506586fa3982831c6970d322602806c2a306653a2633480151d113496334865f0cc23492701c87710f20bcc7014f818fd23df629b85390b4d3a2e33481f51d921b2429b8f7c9af3257c5d690530fba0d0260ac6691f01240615081670869234615282a30669153633480151d1511ee33487fb06be1bd480686f0851707d41984177831e35e2017c36904161c0433f81dd0d6625544ae895f175a234460a8fd50dbe0cf41a0802f047a0c6c18f854d02ee0a2c23d814f112e2402830c6690c6218d4033483f888220fa82fd05d16ee20445a6505d901a205c5a5505b8ea61d341648276a0b319a40098011002a242a82bc74d0ea21a8c82ac2c704ed017e3f9805ea0a7082c38386de9d731fac3f4818d1d71414600d850b04f1413e334850700ce189409685fca09b1fcc38d86f0a0970204042904989a2411e00c80f6a037061480d50458f9619ea821c7110de141063058d12a07f1a0464d87591a2e1e5c35884bb02a60a3c43f8879128a2e84324864f0c3540f609983ea918b1e3c55e48bf918a22fa77fc5e90bc605d477f40978aa2025a077c0ef00f533664068cd8a07720346898c7718e540e66768c771f71409625e9024a06f08a43784cd7901e335c68b50358ca620f40bb85aea06713743c78c6e979f19a42878507026604ec0338bcf00f940c67dc902f98ee2de2816c78f11e540ae6048917107a20e42f182bb0a92323a606c681181940a626e875918dd409e25e84dd204b1bfc637502395560bdc55450218a56144a80fcedd104940761b3837b1519406e057813ca0332ab45548a6d1556405e1b8843b1d2138be33480111c5d35766ae8b250c162d0a80ac21d06b5404e0b18436a0230e841f681c30459403e3348013002a00444c2500d83161332805c2cd1b6117262e48a789b6319a46d84ff58eb21e8459d4005862a001202dc31500b52ed61b88bb49a571c9c69547778eba1dda37bc66902ae019a379c6f70de5001611a8004928720644a1402b804a00aa76ac0371da93a8e4098ea283b31dac0ec4e9d90263a7202dc83500b5379640a8de49a170d9c6854cb3870632ca709c9e91c2536ce1e08db29a7b206469e4b7990322de279fc37b1e7d380e1bd8e029923)) (q (ReplayFast.packedGroup 6 0xf2206ec5a514160372847c0f306b13c7e3d38f1ea11b143c3a6508b8b9e172c53a508988061202843c39f00520442841d07f21052e663498b98a10b114c1f35083831e157c1679081802200544be507f8abe063c1678012a0fb1ea43d58e2ea09f2304447500598a21f52801c3010726321a7fac0150022004c00e4f7386020e4c69a4e5394a20f243028e529eb7019c7a2c4cb0b413c8e58a8b1d19362c62782c69f0d3a00ea2a9c55309a13ab604a8d389d3b41842d14e9783de0cc2611cc2314a1368601481149aeb196c8274d558f2e3c12618c39b1861353606a832e9a6b08843fd835e99a716d459b4c858f9e1f1c15344218846108403348bf917e17f263ec583191622fe2fd81330a0e019a11bc403055611fc18d8289046e084c45f81e2903f203422086d50d12207a146c403101a24444cf89ad1e1a12045e98c93051a3d9c0a68eac983f16242c5895094b7310418d4a07883a35d24a1c3a110150de61bc8a7306e629ba1bcc38b06f22b1a40fc40306ce0bbc41d89ad135626cc47288ef1336221c19e833f19262e9c144831d036a05442928f228cbb1e3c67e8ca28b3b07bc365434d8b062ccc2ce8ae5140e2cfc63e8b411a6a207c32e8cd3069a2bec5668439190a250c6a68ab2903f34d44c98887130e30244c789651312266c63e8b41140e2cfc2ce8ae50ffe161c2c2801d0b062ccc5298a1913b21fb43f48da115f635540e181bb103e111c5668219152e00145598391065a36ac1f7842114b6366c59b481f93b228645298583166616745728a07167e31f45a08d351312266c4c38c091326221c6d08afb103e307a6d0c81f07e610fc5288fb9090211fc306860f1f5e21e47b34d559a6a261c5d68c09131231f45a0858316661674572881f14a628643f687e50ade1fa46aa878d190a2b3417b84471e020cf46b3893b0daa2ce464786f10d021c4459b4c859a6a261c6048c7d1682281c59f858316661674572881f0ffe1fb43f28c850872307a4a1c98913360fe41788943185532164c4899b16820d6c6428391152e2acc1fc82f1185600144a14d5596821ffc41d8ba908722b341ad8c8507222a5c0028ab29a6b16143f287e91a6a42044004c1f983e355269ac65d15f60d3421c8c7d1682281c59f859d15ca160c5998d3515663a746aac86f166934d66698acd0cba2bec2c383650fda1f946a68f5b1a6a3b5a6a6ccd3159a0d942c38585003a1fb40dd821906622a5c06c838d14f10d366698acd06ca161c2c2801d0fda1f941ad835d04322a5c1c1838d156629e406c834c99a70d942c38585003a1fb41b6837906ee2acc53c8a9701b22e5a63ec85f10ba2bec32e8a07167e167457283f30b062ccc59a8a0319f21f943f486fb20fa41fc63e8b388cbb161c2c2801d06fe0e245598a9703ce1972630c271002519763f6865c940f21945c6465d86ca0e2c19880d914f116762c18b3314a628644ec87e91ee626244c3899b11c6246c6048d55166e19745a088170b3a0fbc503843907a620ec61b883d1fea1e343278b3f104e20a43ab85250c1e1d3c59d87610f2e2ee2503cf731312238c48d89871812355459b865d168216741f785831666205c4c789651336161c2c2801d14a627643f687e9140e050420f8159167e0fb4413882904ea06f43ab852516761b1c71b87610df61c7c59c8879152e1e3c6518cab1e7220e41048e96940f3dcc4c488e31236261c6048d55166e19745a0859d07de160c5998817133631842c38585003a1fb43f28a0707da3fd409f8da1167e06140be88290c0a182459a8d4d039e06ec0f783631566334c5664d4d8fd22f945e2c7cd0cf5281e3f48bc48b3b2d042c38585003a160c3f687e50fd2167450383e5178b06f41348d9a940f2ccc40b843910761e3450383eb030e04fa2cec58316662d0440b85870b0a00743f687e50fd201842ce8439107620f43c6863f1b4621948308b3f140e0fac0c38155178a073c0f78ab31a9a004c2308455159a401457d4bc58fda1fa40e682cb1a9a004a503c27503862cec79c90848b3b160c59988170b0e161400e87ed0fca1fa41f283e71aa609bc13a81bd02b604ac0aa8b3b0026167459f8a07166a35342af8bc48b3b1df42ce4d4d8ad219ea5e2c63f0ab620e437c878f1671281e3f6856f0c123bea32ecd55166e3dcc4c4891b0b0e161400e858316661fb43f2856f1e8a2f1484480671a9a0f941f3826f04ea046c0958b3b10a6004c40d8b3f0f5a213c31f865d140e17926a6cd55166e3d143f685830b0e161400e8bc52112019c7b9898911c6261c21c846508d211642338acd00262bec3d68d4d039e07bc55988532006100c59f4d4d975a161c2c2801d0b062ccc3f687e50ade1fa46a6827503862cec40d908315660bbc44f8687210b410c59c50838fda036c1994d4d87d607340ab820321152f166aa8b371e8a3dcc4c38bad1312238c2c38585003a1fb43f483ef182a2acc6a6843908ca0f4c22c8acd15f6400c5e28f5c9a9b0fbc6aa8b371e8a3dcc4c789651312266c2c385850b062ccc3f687e50fd2353420f8b3f102220a430490849a9b00746288067210607b414c8b3b0d8e38dc0e683ed0df62ce41018da10d0e353436e4f458b0e161400e85830fda1f943f4806300ca39ac6cd8b39039e06ec0de81ef20fa421c55983ef1a6e2b3423283631e8a) (q (ReplayFast.packedGroup 6 0x2be41b98aca995b16d4606c5cb161d269e1b280291f22285c4d38b069007433487e8cd3107a26b4441880118191ba640187ee891b0d4c897843321f61ba423b8473195a10cc30087e50fda16242c5803b007a1232374c433227a27ec374513d8cbe17ec89dc5890b1601fa374c6e90bfe44e600a80110cb2265c00e85b11d7927ee00a801113f6134a89bce2f091b12341af5135962616cc59a51339ea220ca40ec81d10322054577481d95ea20745b8512f88660d4c895912f0c01055e0558156a263363c579881d16dd44be0408caca25716242c5807ca22b2cc458f85b3168143e659785c716ad43de59785b5167d334e6a08b76995b011c26a801913f52c9e6698b26986716d45954a1b80c6019421a435386a632b488e801321ee30cc87c8a1a98671a643609114943743dc1a98cad223a004c23390a107aa20cc2c18d210bf618fc18783c108c2115421c84b51866434c50d86fb0e4644aa896cb0108062ae2895d0cd005e449c41e9103135a256486f512796c62b0c56e8aa716d62c2c6c382ef06d2100c4ce510f83d60a9a50dc8091006286a619d0f7195a42841ea88330b060d4c69085fb0c7e4474009846108ce115421c84b50df6449c87f89a71f1e1bec25a90ff219a18fc88b883d135a2e1c4418b831001269e86689a718662dda4d3c379221e43f44c389a71a8144a64d6888321d9449e87b8353195a4474009869f222a119c85083d51066160c69085fb08c2115400d84b5099e01940e7863f0b0610e437d8719005a447e2d180d9223e44965b99123963a44862df8b3ea23f433462790e3186730cc8874c4f96be2dd45b6883d189e3ea287bc353195a447487b8012a23b063c0c38c8aa237256435951199bea3392877d0cf222e20f487789aca22f2c7c2df8b40a1ef43dc87cc6a3221143de0408cad0b06005c87b90a0995b0d4c00d90f9195a1a643609115002604e40c785ff1a42141c1005115861e0b2c889c26f0399444659e85b71509443e1bc8800a1c72ddc5b190e3221d440e54e8b5b16ba2b4c79c8cbd1a1943368669102a21f2a9c4b38b0aa1f30d4c87c510d944a2064579510b8b9e29c2884c2cf058e1d3a883caa716ea2b0c1c18aa716d62dd45d88adca20b19645c05103a1d62dda880cc09107a42a68548b30a1ff43945ba50fd92aa256c604898f107a20045ba50f98036011c10086990d82018c29490f921f7063c0c385fea1f3005c0098c43027a0b1c30087ed039943de2d1815782ae04f287ac94d15e532965a08b6b194a2c7a27fcb7716de19745b4435389fe0d4c04180171db604f40ab8e7498bb0bc462e50f18fde07343fc823089ff006c87884ff040112465c084910cf51b7634386dca1e332b438e8353218e43c2879c42107220cb2878c0830036005c874c5ff21b704f40318200995b006c02346eb891620ca374c65f0bfd0d4e042830f0dd63b6c2c183e10dd21a64360871f0e2207343f7835304611ba63758edb07aa20cc2c1830f003610e425a86fb0dd21c8c38b84cf00ca14a47c290db0bf618fc65681cf038200b43f78ed90fea35e487590e9219e43be4ac89630d6642f26bccb1f154e2dc45bb8b6316822dac56e8a8909ba34ac10580e706ea35e44aa4cad8b0617ec32b863f1f0a3b6c1ea8833061e32b2874c9ad1079439e4ac896321be42f2656c717219e1c8c21c86fb10120cb46f990eb107a26b44ac8963217a437c58e8b3f16de32b45b450dfa19e377a85ecb5d166e2d6c58a84dd1955377e3598d2b157a077455046e98dd63b6c1ea8833087212d437d90df217a155c32b8f851bbe1ba438c8b8d21c91ba63758edb07aa20cc85e85571f0a1bec86f86571bbe43ac31f830f087243a4229848d107a26b444186e9039e439c4fe8ed721db36d44004c0d96da2d7c6068b72a1d7203440a8b6e8dd3160c392869f0dd143a64198870a1cf2db45af8b73167a2d5440a8fa9189e311a85ec6eb0b06006c85e85faa1cb2db45af8b6716e63ce46278d2aa1c72f046a04e7f9cfe2db2870cb5d0f1e2d6a86fc01b21b642f627f84ce8dd7006c375871d008d1bae86390bd0f7a1baa85ed0c7003610cc85e45bb967e16ec5ab50dda19a20ea86dc65f21794366105865c94670eb4196402f96c228cc5338b69154a2b6c56082ef005d435e5bb8b3f0c8a2d5a861d0c3166d43565a886451671434e34f8bdea1a3205432e50cf9a462d743438b5aa19b20344078b708dd30c3c3f786010dd20f840e650cb967a19145aa50c9907a313c35750c78cae2e02862c2190399430e3228b4ea1831ff43f750bf8dd21fba2e4c5c9217e29dc2de8b24a17f16c42db8a7c8b932cd42e48b208dd71b0434c830f00360804294852f0bfe15841f082eb0dd6073285ec5fb2177160c02350b98a5e080285bc13302c60faa107c20f067942d603385071b2942ce181874f0ede35dc81ecc15207942c60c5818507d942be1658474a15b061405780fca1571bf47ea8c07100142a62da8b409f6b16247da50a783ea0e9419a50a584121e4e3c986dca103004c84050a385d21c6412b50a18b063b6c84fcd210c01353603384211a99427638f8e8aa13712d47fb50998fd60cc25f1c1e917c5425e0f883349b8f1a4c38a86f0824304846e350958d3e1a744c6509381e20efa848c18906120fb40bb829904f123fe1fc8f9b11fe) (ReplayFast.packedGroup 6 0x242c030815920aa20cc3a789850f1a204c3d0847308ee25f40058a4118ba23ec4d58bc689a710bc23286b922120d4c7d0818f1b2600542694fa1885e119435c83531f6a134a5fcc58b17f200425c5c18700f6162c2fe44d39c423e84100446588ca0d4c21784d3223a160c5c58011228e3b6a5c5c353085e134c88e858317fa180409e806300c23e7482d49fb8b06451c2fe4465885e0b3c5c5846489a710cc87d846509a644ec2fd8d930abe3e8c032905689a710cc4fd80150c02134c3f48fa180ca416a232c2cf1b5e415a217c35308ca1b042178fa121d244a426490a1027645764bb871d228701fc4c085bf1fe944a6232871d225144de65e8f38a2530d4c23286c1085e3e8487491291f1244dc37551298eda44042c486eaa2031db48b285fa9f43021416382c122563484792860100fa0f5409984c722853e2600885571e4b162c7d04ee79e4a0072375c98108bf3b9c4cb4237836a08da217c42f0dd643a48aa845e9c672dd48ae8800999f0c1c667400b86020e44005832c8b9f3ce457682f107f238cc7cd44918e5a0f1a22fc4650e3a117a244cb6f15b62da46868aa488cf0bc447f445f88be43a42488477010a34841a9912b085e1194360843908ce1f9c2fd860102ae12242e7446788be124423283530872119c7c485cf8c7e44c437d871f0e22173a6ddcb2d163616cc59e45cf8b9e36ec894883c9f130d4c232845f0922119c8748477010a0b2c1678f8908be43a42488477010a34841a9912b085e119436084390df6122c8b58365226244028b5c33502ae18027c4c6b9229a1be2233d0e908ee44ac233484595da3e2454745cf95ea2b7417b91068923117c21790e906a610e437d845b0b9e1f943fa87fb108a12442fd45cf88ca1c742e74845a2362e0432b801500223fd42da89968b9f119421785cf06a6116c38f8711045a21142c4858b22d300747928980908b388422d90e9108a0c34300813d00c6080489bd0c70029211622d8b890cae44da2e7c42f06a621143f685890b1626044cb803d00760d7c2e7839b12a535c66568d70892334842a88490a27316d45864e218a521294100484588ca0d4c233c6b90169117e21790e908ca0d4c8aa845f21d21ae4710884508cd2f9e5668be7152d447e21083329c4316242c5913b132e1c747fa85b51d11119e87480b50cbe44e2217d0e908ca1b0435c835308ce0d8423980852256348488f88330c0205640ab813d00320c343f7834b22c638842178200a2cf36dc400511fa1d2119c239835322560b0416384650d82447c26484cb00fa168c06980d10862450e1538066a23f43a42338473010a34841a9912b06c2207423286c108721bec88f87f50ff60d2c300811b02ae458c6928a09228636ea89eccad15f1447e232871d223e18fc874846708e60b2c1678085103a119435c84390df644f48a686f91a4a36ec41e89ad110620048a1c71f1b6d44f62338353227a1192679c63f215232b45718af919e62a5289ec6b921d211cc8958d0306c1440631f911b100244044c3511fa1d2119c23980851a420d4c89585faa2372dd45b68b1b167a2d9c79c84dd08d732f4655446788ca1ae41a984670b06212423587f90169119e232871d220a119a87fcae521df170c53850e98106348487d4a09a26234946dd88011312261c44188fb181220ec23688c5219227245048a47051a2bca864c2f107e20f226ddcb2d15e22db459e8b67157e0bc42b886871b763ce2692cb31168216d45ba448d929a2bd2236cb051e722c0a233c35308ce11ac2c4858b225601ec236446b8bfa17ec0c38d21010a11b2233c4650d720d4c23587f9016a16242c5916521d102d63f785fd0bf602d48b2446586a610e437d848d0b0644748a190a102760f541ef883322ca17ec232845508b2119c436884b945a12a43744467a19a18fc25a90c917111196246858322860d4c850813b22ca17ec31f83d510660f7c09983e1223a10e425a86fb08ca119c23a8f17215e0b0403e84a3098a12a403382a7109639940e790cd0df61c8c0fe8ed91af2433c41e9103223626b2425c1cf0c7e1bec692863f0df61c644254d25a19a43bc87f484b839e447c0fe44678b0617ec233913d0cb2212c00a87ef0d4a27fc38b8d2488cb18fc21c84b508c2119486691672193195c84080152191459e2c18b890fea1fbc2548a2ca2cb3484252807ea2c70c04198514f8b06453a462c8c5157545865af8b6d16e62c6c59e8b6720671d64819515f963639cc542515d95ba0db4561515b96822c7c2df8b74a193403c4a5897b0d021d648644c6f89ba31ba8acc5d1169d45562c191550b45455e0ab8e0aa2ab055c850515396322d4c2e98a82a2a32bac5808b63153a2d3c53f9119a2322de28a7d1470bfd453625184d0a2972dbc8a4c78f16d1451e0ab85a2a28b0eac1975143891a42840c381571ce918b6604883d0c5a205458c85b9167544be2e28b349a231fd4688448d86a6123489791430866011c2c484a90c020f7c3745143886643ec8a190c72281450e219876d0bf6162489d8997130216d47fa5141802a011a897c48d086643ec1a9843908aa119c230912b0c0217ec09d83d507be01f4419912e97272e4c56c8367160d2e4e5c18b92a27f23bc441880119322b62897c4a9096a269e31f86fb0dd221c433b8803134e1c6487f90fd995a))))) (q (q (q (ReplayFast.packedGroup 6 0x477628686570bf547565a88c67162544463f687e506c636c48ea803ca11744446acd08b1ab1475e1e683c90566098a8abc12d00cd36a64098da89def455c330808300163cc43f28ef70bfa14a469087a1235d455e8eb8b890cb2455c64551db88062b7a087c3b9021d476626e905297cf2b945668afb08762f9a8ebc00b170219648eb87e51e61475e5c086591c4217ea8eac7ed0fca088c1b1427780c204c403e8276a3a7413c0f051d185ee2b625dfcbbf1001473e054803aa39b160c5c051cb8c222d428e4c3a5066146ce8e3850723721d3c13391b2a38f1d341648752a38b2bb451b8ad4a38707940e651c1826e01ea8d4c1f1065927ee4fd90a12352168a8dfc5591a4146f614c833289270cc41998493143546ee56f84411589139685d84e49b530fe41e647838b4646c428691b92366099c14b80112102402482c886f128226044a690f31f1e26346d487829763111c5d851b98d4631843a744e59f4213928dbc6a304d61d4a272c4e520ae14a402391b5a362168a8d7c12d026e46bc033509386c60d6c849803a89cb32ec2724ca996162bec57f910d19512f065e08e94a367019c13b80d100f946c62fd91a90c0132ee5fe87250f3e32ea8d7ce4900f546b60ab8332a04719645c44ccb9996408a272d0bb09c946ae59d8b5322da311a8d4c18902ad469659f85c3150d13968ca8b8909ca46940234841997a21028d3ca790b7e29d28d2c6571a42196c8ab860097072e0c5c98aa89e132bcc2238ada93af04644eb8f090229468e2d6893aa3432d8c5b88b7719a62e7c68b519f95e62da45b78adb0f1e2ea28cecad315ae369c573519b8bfe19ec0be914ea3332bac21f8b00a32b2ff426785350bf54646579843f161145b6577843f160944a60ee8ac0a107004409e44e58c3e139203bcaf316e62a9456d8b0906ee10ec03b49fb8bf627ec0418d20a0331a940e58013038e1ebc3e782d0909b10ec5804361a10620a468b8d3086a7406455b400ba2521c741a99129232a1624254800b109a3444835859f22da374400d872310ae466423a841306c2338c0fe884b87520cba1b0c00b109a41ac1a99129232a16242548d1122da374425288570c3e466423a82e7003600641b0884b2321466639182c10dd2338c1b051978cae15828cad129001614d48b951938fea1fba671c30319c545ce38e84cea25344a4360835322e6129400585351712189403386732323162430183e107aa32128b6c4a9094a16243a99109173a0f84301818f22d9463656485d115a1461e569836d157145de1848e78a2eb09b43a951078ac2005282bc71f099d3e8e59d864516a537460c78dd09c9f393c59b4d1595ba2b0c177910699c70c3c0fe48498ea61d3c286878d178e4202317cb3f15822b6c6be8a8689a70c0c26943d187c2180a1b0c3dd07a20a9a1a9c00b1f461ae41b0910906a6461a311cae915c216e4572435380360d4c6c9818f0029123e68a8ae488ef187c27343538b120d4a213c37717610d4e00c850f06a50d867d1871d10923e8c8ba84c90036415c0c7800b0d8214d48c683610c5e188c333808508e609f4213848f054d0d8640e801908721bec38f836119c619cc8bb4361831e0d8423b918f90de199a671c605060245ec671518d8e223e8a8c5c62500cd21264249056a313294457d51878e3a45ce005911d22e5415e00591750032162482b517f965645fc59840df86660cb41ca80dea2fb16cc58d4ce3a23645f406f8395065a460c6719185965e2c742d98b3ea307266460491152303309c656917f9e722ca28bed16306660d944008989130e266c6048ce316de2da479c8b76a2f705940b3833288ef020c23b51798726458a8bbd131129a2bbc5768af1151e2bd45558ae10f1e0e0c41d8c0b98163a128bac00b1f4645cc30f871d171145ce273800aa1e70c0487951718c462e02888d111165945be1ca9162a2db157c00a515d87f20fcc556407795e62b6c5b48b7300ee2a92841caeb14a22c027d1c00b109a187c8418fa3031e44a4333808510d611ca8a0c421065d10be898894d15de2bac5798759085d44a6005884d223b187c5c44477810a11da841c8491f4721342c1800b1f46006482bc4a506a53e8e0058fa18a6a133a1a9c3530c05374604181871a42180a426c00b08cb14d426a442fa19e20944cf899912b2302466986af21c220ea20fcb2f167e16d45b9435382b6061c09e400b86a610bc005841f0d721b048848465099244744268f8922b9213663e8c8b04da0f543a787c18f820a9a232c465031e002c217841f0d7244247c483531c423e8c2af80151f411196217800b1c421192269cc150665107e00584d30b062134419841d083e0f546e88066909b2134269800b20ae450421783530df644747c4863f0b0610e45fe8fa30c021e342af908307c20054807880d0ea625dc33e869b201221044d6896318ce3fd2426c00b20ae10bc4269128a283002c21782cf22532ff47d150fb901a3c4c63950e99682170c544505789a6160c5fe85faa0ab0dcc40044d3801610bc1a9843321f63c9423284d31f46157c8a04fa38e9a1d443f483e10c01134e1678b9d00f911962fd85ff0fd20f843a9400b88ca134c2648353223a10bc35c91090d82132c0058d9300223e864bb871d17f300448a1400b8b06442421c8c8b0bf62fe408d813d0a1a) (ReplayFast.packedGroup 6 0x45a405a800d100e002c5fe91950cbe28b400684b5016a024c20d8583100e45a47c7800b0b46465431f8bfd0cbe3e1439190cd01a60c0c37d8c0b185a35e480c81cb03820f9427483ef2206454c8898aa516d2436456d510395a62c042209102a0330c0c374465f8b061a442d180d31f1e0c0c3f8865f0fde40644bb89830ba6254a80ccf85203145a6434800c900f0c0c35c86c109961fbc4038f828bef1e3467f44e78996134a006c0930b063e3c00689fc849f41dc033400d8126160c2d180d31f1e02d420d800b09ce093c5fe91950d22003432b87cf0bed093e2c185a309ce034c7c78bfd0e4a01148ca86910cae45a418181e7002609bc10b82df07ca0ca412744e781a6036c2c183030df61b042658f83182a019c1b283e504da09a44c0898512f64404407863f0cb225f467f878f0e222542049c4e70125301e3438c068127024c02345f786061a7c009822504de0b441f686e50bee1fba889cd2b173e326a871cb5f153a2c0487091f09f6f004c11181089cb32ce454b8afb167640b45664ca5a1c62dd2219c1390cb617fa19ccb290b6a2ce2049c71d0d8238dc049426788822632084d1130025024e5c080b50606002c219841b1e4a1b0410080631f6e14bc38f86b91452024c32b865b22d2004c13783ed039a17dc11190c0812743341758f251d3e1bec2fd85ff0cf615bc09c80930f7a465c652810923d639648ad91f3170e47d41338687131e261c44f89651812328c19c8f38994b15bc8b7915b23e632946138b871312263c4c38965181247d46518f39067225fc24451f5962e16fc59c51f395b22c1c220911aa3e30e2467f4fb790ba2e0274fc30308223a7c7db51ef8f4242d28f5cc2716d910ce18185290866305436083e519be134c09d86f704da09a48b24c0b981603da05ac0b523d6436c8f74a31810a28c28f7d1730a6a2ff48cf51cba396123c8d584710f1e43528dac7e7100e46d4150832ea39724244d689b312b2258c44388450caa34ac8e551ed84520d6a8f5d0db008d472e5698447220546d63f3880706613b3e7678b40a34f160c8d890a11a42020c0ab519f8b0646d28aacb5b153e2c0c4e38abaa25f0c041cb91630fde07044e750db8e3a02d26fdcdfb161e44bc5905075a3962da2817cca316d93bde8178a509ccf28944144d5994a231dc6764d2f944a20a48ae8af515563bac56f4c23984633ca68ccae30b6a2b92679c80107121392652c80109ca35641bb838922de2b1a05ac0b5171128261058d2e929320a48ae8aab19262b7a23bd15d23b62aaa05ac477016922760798e2e89cb2a5c2da8a94816b02d45c4449395de2b84576898f0f1e1a1c4b28c6715c902d643280b484cf415489e40b59dee139437d82670e221c7c24980b50b062272484c489197a467a44ed15b113a2bc45b68b1b15462d9c56c8b3d09ba1e3c343844705ee34641b48375157e3e3c542489da2b639bc7c790ed1312263c4c38883133625946048845091222745b28ad51576111c2e7489d85623ce42238b868f07039c6f342b195de2a845d88ad6816b2e2437d826722621394388871f1dee124c3c182b11c4202d443791310f060ac4876898f12ca21146da8cf31b1217fc08d8a0885632bc45b68aa316ce2cb456c8b3d05ee343434385711ccd02d637d8ef704ce44c427287110e3e124c3c182b110de080471091310d821ae437d8a1b19e602d42ff858b21b51e0e57a8b7116d62a9c56e878305ee082c3438ca5113919565778b6f16a62c145508ce51505124e158826722aa124a228d07516e900de3c786871956328c41c8037056e152c0bd88911292242432a845118ce2a4c0028aae980f1e3c6038c669cdf469c7398e6ea3d32b8421f8af6a3cb05342434493971213941008e211dee1c4438f82b104ce1b0437d849310de47928f3caf11546446c0028abe9dcf004477351e5a22a388489886fb20ea36dc40089871812479431f8cff22db20f48b5d16b22d947962ff90db0b1617ea249c49302ae17fc88a886f23c936c66d88e2f06b1479689891ad99e641d28b5c78f20b1124e1808492816b45ac1b28801130e3024238863f0bfe02d48d64ff388423fca05ac7e7060a02d2888ccff06fe44f272cc58b222102be057803a85633bdc13380831a4239641584e579cae2bd283acaf120ea446a652c96519490ac60418d21040214bc15891b390de2e22841c7e50d210ac6438865b056217fa83ac43f160d4166576843f160539662c18690981706346054e2d88822b7a654d0cb16e9302e0c285fe8f07396459842679dee139435c87110e3e479426582671952302c2c181711c5a1e0c3a74e2d8f4a41d4522801320124164840854d17622602605cca909ca1ae48f28ef70e3e302a133c4e50d7247942c1817109963bdc38f86c11952420c43890f31c5a1d3c8dc82670cce322a841c86f181538b63c687a520ea004c82c9081201e1534520898110260bc41c183f9000a38b44d6883a9817160c0b88c0b2372168c8d98bf980222fe44bb426784ee366c133908298171e343d29075200e004c82c90810a9a3a244bb8ced0712302a654c4e523ca132c8d78b88891f32a46768af3091e2ba28d7c65b19161ef48d751e589ca1ae47108a28a287450c4bb51e381ae3a720b8c50d02e12ec617b83771761478618083930659477e03380db1d39)) (q (ReplayFast.packedGroup 6 0x2f3439b480386060f943e084b50df6200c2628c27130632b45978b21161a40cc5944983962a16fc59b48038606019c1328297002a195c4388ff30e4909263e087cf0f7a002c25a86fb1006302c00a824900ce13146928843a19a18fc8c79161184e210c4c18b91107244444d68ac112b234aa5c8c8c50f1e2da42018b0293072ae487091109087210c88890e112bb444c8a4484395722b048898abc8493099412482a690071c943e0c6c1098e302c033801504ca321227fcca509fe19665c8837306ee2a4227fd0cd100620044c489871336302479184ff161231cc56d44ff900226244ab919d088216fc57d4225a17e0b420e5d0e321e243345c18801100633fc4c3865f0f1e30240e0cb0518e62b5a084c5890d2205c48e38014801b04240e086590212218400640b58d721fba023d0cd09fd003611280b5001a070408480471c461804099917300ca21ac21b4047844a04240e080b5001a002c4198047220244a41879076808f215c8668e230d2218fc1e084b50df61c743918717008e1f0418783e504de072c0098d110cae00bc2d180bb10862a7c55d8b5b21be2b540ee895d05de0da460b484390862ae45618aaf157a2acc4629028908743346f990e7108626b46a58aa09087433c87389ad107243843c781dd16322b5c59d84dd17dd1f0638b87230e3a3c9437d86a512f625f44a889411a2243644c646598bf614a48b94225844a04240e080b50e3a2ff43e04225801602d44b781091066215c084871d016a2ff4792894b0e46250438b8951096a00344b881dd1d2a2554604898500fe01f401d803d0382465431f869122e60194031800b17561f8c3f5836310d60892084c0b50cb20704084884320ae14a43e0c60107b61ef43a846618fd617e468241098cc21f0431f86590212070405a800d001612d437d896f1086415c03180650a2e14a47928691106626044b8803d007601f44a88977130a252c03f8cbb0cfe20044c4898f130e255c4cd896518122eb4357876517561f8c3f58363131a260c811897c93070bbc33f8039003e00c44068d0914aa3c046398897132a222c6b6886f13052eae8f790b521021e347dd496f861e3522421c1090e4a198638f86c10d721f0432c81c1016a003400586fb0cc23abc421830f04ea354c0e64843a04618fc42185f907ce0fa4188827300f6450a421cf250d221d34602898112e225f44c2878d1a9d198635c87c10cb2070405a800d00161bec33088430a5217e471080931c8218fc4b785f786220c241eb898112fa26146da874f101a17da4b7c8430bf20fb413688499a3a019a421c60107b61d4a330c1c10d7205c405a87a10cc221243a791b900fa3bd44218c6481270c3c04948498cc20c4409d8f151f111f060e085fb0a52415c424800d0cb202d40e088bf04da17f409c85fb0a1a042400584b50df625bc1f28c5b19c61f024b7c76d1756104c150896f0d4636b46cc801292df26044b8894b12a225048b381dd1781212638f80b50cb2070445f826d0d721d3c36087c10cb202d40e085fb0a1a17f409c88bf04da1ae43a7900b0d820034803827f0eda042437d8bab0826265c4ca8981130a459c4c48987133630244a8807d007200c400689710d721d3c3c686a70e4e1e844be8849088620347758bd3107205ec292876712de225c79d801c8cb33edc32c4217842e0b4232eca9f0f1e2a8232cc1c1016a197471186910cb20c3c005915307ca09bc6058012a2a7454c82b8065001a02d40e0865d1c4618040999169a36610da871cb6316e2444c5bb465d8cba07048ca4ddfa2ce26244ab90cf21c6377c40386b2a1bf2da486f8b5aa2a719740848724a1e32db45b9911316bd197632e8fb790ca2e2232ec1090d721b0432c871f21e202d40e0830f0fde003400586fb0cba388c348830f0ffa302c7db465da19a0c3c0d583c10bf644a42778d2104fe09a44cb853d07ca080c2099169222e454c32e91cd967616fc58c465d8cba47d28b4ca2f14c62db45ba8b0716ce446c34384450886328c3c7807512c2236444c82610e75454e6db8801131e220c4b2911722a62af45308a2b16ca27b459d8b6f16322c1426e828d106e1b828a9cdb71002263c4b28ca323e943c605a81c1061e1fbc421830f0bf644a46908269010a43c2894c5fb0bfa14a40998066a1f72b5c2208b048cb304240e080b5001a002c37d91010c7e388c792898112e225444bd8cbb0cb225f43c7881519fd19664c0865913fd32ee01d803d06ca0db41ac898c821304243888cbaa17704e41f64cbb8e3232ea803c1c1016a22fc20e88329a9f20342a6c38319fd089631f8f8914824204522900f0a9a43ec803410983821c4405a919517fa1a4437d800d0e323c9411284cf00ca00b418781091817195c5c449d38eb2201a112c4b5130225c44a5897b12821a040ee838318c61aca084c69f02120894009499784d207320e0c583008e1c740e0424984920b420e0c1c12175201e8948aa488673354219465f9606110456a4433962e2bdc63d8ac883831c44360858b0b0607048e68433132e274c4bb4433816a160c71082010a5e019403182eb001a002c219886f086d10ce21987ed0fd2354c08487bd232d13a644c8736838321948e6409384ea0fb2006c0b500160c0c049800d0a6a167c8358c151a9e134a006c00d0e2e024c2c185a301a6) (q (ReplayFast.packedGroup 6 0x446c8c19167105209ec4c38c0908cb11445618c93161511465c88d06883b2d9c6558b6c801b002c38b800c805f162400a81390c050036421802f08ca0032017c7110017003429a802f0016135213ecb0708062afa112c2250459002e0068535005e19cc017800d22e2002a0eccd891cad043e014810e81c31e3c7d9400b8016436c252827d01c21624301800d02b600bc29a885d0c7904f654b8b3916762b3410586dc81c3002c86d84a50b1209f4006802f0d821bec38f81d90c06056c29a863d0c0a21bc20f84511a32308c89e40df8fda17cc765400b805e09f4006853500161c7438f80df1c420804798801b09461fe47bc87ad045e056c09c801500ce1ebc16e8d7a81bf1b04017827d001a14d4710820100321624251860302b604e403380df027a10743e687bd0df2321206fc6c1182a0c0c06f80e08d7325844b2899b131e459c7198abf1dd62c1a33bca9504162b2a13dcb71157a3bac582413d805e1ae4710800d0a6a09f410085890c06056c03391750e3e1b0437d841f027a09ec3c687d10cee2d9c2da8b288cef19dc4b2898f22ce45f459647d1967a303459046778cee335489c8b1a8cef30cc5b6442f8dba1b8426e8b1884f74334017800d0a6a09f42c4860302b618f403381390946181400586fb04f610bc00a826505a20a9c10183ef1052267c4b1888322ce2d9c8178b74885f15a48cb427b8fa20b74883413d8a6a21bc31e402f84fa002c421802f0fe23cc2017c84304fa003429a871d22e6006439180291f3a2ff430f862920d6167c31585830c0a002c25a86fb0c06269c866802f203604f40be811110d609ec8e58c2d085e45ac4a4402f80520f046888139215a21ac0d48111039600bc6bc41cb89a60c0c14b81ca805f440c72c802f21ce19dc4cf86451a2e2d4a4d3c8430e3a2ff400685351f3a28a24aec67f18cd252687a848d144a252463b848e909b2cfc58e8c6716d11eb63d687cd0ac11f3e3ac8b0087b30f640e046f984ca441a173c2e71ee20a9a339c71d09a917be14c8752892f3dc41f4427d8ce6215c00686730e3a14d426a861f0c5241ac2cf862b22e6006c00c872300523e7438b85f10bda18fc00584b50df628c42f7884d04fa125c8da912f144221ac67581110f9d125e24b81fd129a0b9c15390f507de1be2426c63f0c0a0f046888ecb0606468443586768bdf0034339871d0a6a3e742f78a28844b0b14112467390862e04339800c9087447400648419d8e267a023c30f04d20fb2006c00d0b12129402385fa89ff433c27f48038fea3a9a3e0c3030fdd13fe4ac89630d5e42f2023c00d094a13fc023858900321f023e7d13104f6472c616849784f644c424b90e7135a08a23e0c71d233e13540318b7c8df32bbc8898aea89ff011c43084ff1bf6003425285890952011c688885702121c5c391871d096a1bec43586f916ee35e47c791268df30f0438b87230e3a18fc37d90190cef440c875802f21ce26b441c81c11722257227fc869008d125e5b78b1d16d22cfc8c8878f10823352227ca9716723434566434f95f22bec2d98af6868f20e43c781c0808f00342528589008e17ea05accf32279011e00684a50b12006402380b50c021a4489940b5a04602d2170c84d15d502d6005800d008e162425284a90212180400c8d83016a018c4fd84d484f72bd45bb90e307e62c2a05ac4c90036006425285890c02360c030827b02aa1a447a886fb0e221c7c6058015016a44c48d69114845345b441c40b58e3e1c4417084970f7a0b44117834f068e02d2023c00d094a16243008133008e0f6c882822887b720cc2628e3c845300342528589008e1a4411484c5218e219433343d99002261c604881519fe20f43c7865e8453003425285890c0204cc0238e3d1065011e8118046844b0afc15341cb982a0f92070c7fd0169011e00684a5095204242c486910c0218fc00584b50df61ef43e780470e221c6407083ef07b20f6c0e58c15082213144388ca50cae00541688229134e13fc26341cb894a162430087cf0f7a04cc0e5806522d1072e25285890c020f6c1ec869109523dc44388657044a0052070c0470e321c443e787bd026618fc25484a30b12006c00c800b096a1bec0e5830307ca038403284c503f609e416286f90ff60cb474f915b06ca269c22784c795b21104583444fa2b643344008989130e255c604824903822b9c3ac912284932c046398ad281c3038403341cba19a18fc2548589096a072c28b84c51a4a45dc12489f1145e298c55f8b7316da2d7c58d8b2d15462b640ee82ef0d020da47d48c4f17da25542278409081630244458d5510710926014824910de19dc1dc8f9121150926876898912ae36fc613868115ce274c35941cb803607f403382a701c309946058014808f1f3c3de81330c7e002c25a86fb04920fbc1ec83db01c243c40e58c15098a302c00a8c2705a2260c1019113008d072e37d84b507de438c3e787bd0016072c7b884c51816210a0e5d0e321e2433431f88711bbe072c32b801506af087416840e18f9e1ef42c4801b0032132438f84c7016a302c60a801501c20b44117834f06ae36848454249801612d437d87c104920c0c1f2880316ea334c4ad898f100242a41b284c5065a0a5c033480386060f9412d87c1219e433425a86fb10062dcc5b68b6716be34ac3ac878f12aa) (ReplayFast.packedGroup 6 0x44c415886fb08ca27c45178a6316ce2db458d8af10f1e1a1c88d8b3d19aa25844b2899b113226bc41c8f3b0c7e432c1e18af114c628bc4f88e671ab618143ab85250ec2373c30c8b2d0b0630642d385fb01a6042a1e1c3fb07fa0f0c71d8dce88cb0ac4232448d95422a4c3c78cd5152d0ac635f800a806f1bec00e871f0bb200dc53489f916d62dd457a848d16ee2dc45538ac305e20fe43358383177e20044c4899b11c625fc6158f9b1c3216541fb85251d1d00de89885d90562299c5b48b7315e62dbc5528ac121ea24243c783830cd60cdc01b88008563479c15885cf955e16fc5594037931e261c4b28c09006d0ac615888010706124e54985bf152d0ac61588337226217644c4898f130e220c4cd88e311f625946048493129a30ac7cd866b0a4a173c3e88a3b15421e3c01bcced006d1f461fc82f1000a38641c18f39178e20f461b8bfb07ee29845158e26856343b44c4898f130e220c4cd8965181221141588abd15762aa46868a8a85630ac42e7ca9f0fa22d92158c2b10f1e173c5d4800515191fe64b08cd516791f5e2b88b3c8fa300142e746eb87d61d0c79286010fda16242c183eb04ea1baa00ec7c700391efe1849084898f131c5ba47afa0d6322a3d6c2ef155e476454546dd90ba2e2231ec46308c2004a316c4391d9500767db801c8bef302431690d51e723e8a2f6c3111f55153663c883a89ab02e43fe80f121150d6683585a6816b41ac05a41778c0a13bc2fd410f82761db476583e70c0641ac33981670a5618f205ac67317010076006871f003a1a542fa86b9016a4204087865b1711043e34a85f50d72420408786950bea1ae4840813902ee024c26a41778872118c68a40b5803a1a5435c85f50e3e003405a81770df204e40c7818d012608b42a6830319be1b2c76583588a9b063c26ac6cb04cf26dc26a81f882ef02d400e86950d721c7c00686fb04ce0c0c36581f703de08b42a6818f031a05dc1acc419182a0c9c85a850706b21efc29d87fd0bda1fba2a6c6950d7217d400a8bf884cf1a5435c85f513d618fc5db874f0ea61e342fc8267031e3ba404985f707d9099e31f8013201e0044520880d0a9a250205ac01d0d2a1ae42fa871f001a1bec13386f9016a043e18186cb03ee07bc36e40b58d2a17d435c86f90d9604e434a81cf136e2edc3a987ad0a0e07e403387af061e024c85b8c7d2162118c22b8181021e02d23d7c9b70f5a07e4033830f02ce0faa3d6c2a103da0fac18889808df300447444267803a1a5400682670d9607dc0f783030d2a1ae42fa86c10dbb1b742c4858b00f51b7609c8c65117e180c3fe850708c63de2133c01d0d2a1ae42fa871f001a1bec13346c18026005477342678d2a1b2c2288433131e25944db8bb70e9e1d4c3c685f308721b0413381390fda0fb22f9c9871812263c4b2883b178e1f5c42642678a0e26dc36081390be617f41338f590c791b064db9009002600447fa81f9128225dc26e82a10dc20f9410583091ef51ae63d28eee8cef44246ab46738c42462a2fac50d0f461d322f9c13909aa35d200ed15b003a18fc866800d0df611945b38b1b16da2cf43c78cfd19a9142630f84898b061682232cd7108a3160c1128b8c886713944008cad07062ac200ec01d171110be31384d287b32c5c2e88b50877f3b2c8354269912e236c16d426799160fa4132c2a120d5007600e8583001a089630f85a08217418c36581f703de1bdc2818980803b00745bd801d16fd0386284801481bf2a6c5a98d0d15a10076437801c806f00dc79c40b596ce2cb45518b1b157e2b64542836905de082c467401d81be1db438f800d0df60074070830322b61bec38f800d044a02d44c38c09021610e48c04225a0c61fbc365858903de2602085c6fb0e3e02d44c78965001a042c112835b06c60e5407b817f1789042e08591f5184e1e3c79c89ad12c6328c09e85b50ced042e08587ef0d9616240f782671329042e34b86991ed211044ca40e1a19a1bec132843902160c248ad80e123e509968668264821743348ad8dbb0df6459c4c7896501c2042c112c20323ea328c613410b86b60d8c1df810b178903868b38987181236dc4418225131e259424483d90cbe20dc09e842f18fe10cc01a8a6116322b5c5828abd103e319a00ec76d0fc61f943f386cb0bf617f409980e103ee07bc0338503132a25f44c0801d12a225dc4bd8c0719e5038686689b701c20f9421c8265a23636dc40089871106302488a822588da20ec46282251e72297c51389e9051a2da2112ca61145627b41468b6e81c30a8421b40df90de107c37d800d0e3e1884312806701c2181411287d101be099417583090b1212bc3f74225982a0c0c0fb8f8306661b2c1b286970d32473c11282690872446c4008987181245fc2da8b4116722cec3c790dc84d30c0c66f83630276456c22f91f281bf038430290cd0fa209a44cf89ad105209ec1f782650612037c21c846484cb09a44cf827b219a20a44d6915b0d722e4422884330cbd037e06f86051d960f9409d85f502720a5c1328697096509a644185f322ce2d9c26e8b1a84cb0f941348265044a25ec4a8807f12ee2504849868709ba291435c90528be7258c4419167083a2dd226ac2a107d1038630287e30fce1b2c0fb89b705420f9421c84d516d22dbc5b98b7701c2459a26ac439219a)))) (q (q (ReplayFast.packedGroup 6 0x26b44ac827192821222112c83d10de47a20bdc9591282089201bc725042e09c45c48b170cfe1bec0bd8037100226244ab82b19282142201bcaaf06fe00dc57b830908a63dc44be42718b0617d483582710ede210a138d06b13d62e0403383e106b21bac00542179ae236ea0bdc56b13a5007e00e86fb0bb2007c5af8b1b042e2db40bd827116590a9e3bb8b9f1d6109c65b3878f16e62c6c22f87f882f72d9c5b6878f16be2dcc3ac8a63145e12f42e2902521ca34ac637854b02f62554450895f056e328a10bc01f16e6203400e8b5f16ce19fc31f8725106e160c1588abf07a22bc417882a720d61ebc7da85fb0236141c2868067025a04c437c89810f4a0b7c138821707b210e43ab88fe854f18fc3b882a719510f4655f8b73101a298c51789f10c7e1bec522877105ca0f445c1853b15b2104c1778b07098e2e4c146913f0fc216b459e42b1906e160c31f801d056241ac7da85fb232a141c51442b18e4a18fc41b88bf0ee20a9c00682b092a3184c3b18d12917f17d45224837803e36ea3e4cfd5056e20ea2fac771136914ee13685ed03ca260200fc01d1306448c6b8801f0b060074867863f0a76002c7ab894117fa1d5c3e4801b12b6268468986052202466c5c4453ba23a1222112c583044a0ac21fdc76507f6356a22fc99b12ae160c2c7863f0eb205dc7b2878f0f2a297c513903f162d007e3e3801f001a18fc22f858320d61ebc2fd85070dee3bf2232ceb111150f6635185f507b2004a22fc01f16fe003431f853b0ce6019c22f858b08c9117e31f86731f6a003429d806708be1ef435185f52372067c5e243d98f4a46e200fc63f003e35c41538b8885cf2ba46158ab6854f160c032861f18323ed48d7914683cb079413582a684331a8428789b880732b845288af6803f1f1c31f801d003e2c5401c9159148a01942c18b830c3e46bc3b691dd16f6252a01cc01d003e2c9a018c5071f09007e3928d71003e0f6431f8a45136a09b403280310d4607941878e4923860b9c10c40318c7e29141368b8313fe17b42098870803f160c2c7863f17061bec2ec866b0c3e30648ee876d117e04e413f89b516f62544018801f12e225dc01c898510de26541bf8cf9101a19fc5e9837f19261d8c4008e8f131e25ec4b2883702f6110c36d8c670a9622825c8c43907d92e0e350850f0bea1ae40174b81860640f403342198f1a080c10c8b8321552dee35186b9002514ee2b5853a936b105c172826d03e20a9a375c303182a1baa497c387136906564978194883b2d9c5b6878f101a298c4f88545107232f420e43d18612160c1e8810f16f61e8c3d286f902722df676587ae96f72ac44c086a121190f4623184610df214343d183d10ea12ac6351830f1b59043e188810e9213110c48444e18f32138436d456588c6118437c4195974215940ca8670935326a45cf89be8e4b00743924a45a0d631f2520c26b221d28a61ac806694431bdc2d149fd8116023424249fb9da620ca4f9ca4f13df16d452949eb982a0c0c4bec3e707ca04cc4be48ad90323afa156c8ad178e0ab415b823c93a71dbc006853a937f1d942028d5a93771a844dd420984121e6c7ea49a78a4a1aba4bec26d00cd14ee3b785070c4214ea4bdc993110e26244cd84071f9a20a24a9c99b12ae1d8c83685211a2525262058fc692831bec25a8cc70015242e14b8fec92133f2479a44bf897e1d8c35748cf82162a022b6c5471df1151640a8839135622644cd89ad12b2335c7d48d2b193615b4290828f02a615147008ef8909b255c4cd8d00908b0bbc49d4843801a16823e8c1dd1f5105de44c899b1a2e05dc2b645f387120e2c53544e595da1e3c57744d581a63bf2219cc110d2e473a1aac96d135d00767db801c86a303c401d42b1821627f213bca5314322282085c5831729033e3d7906b137d00de557836d1591007600e82b1006e1a543b580cf16ea042c36581f703de416c283806706b242a2085cb7715ea1c7c3b5869505622b0c17883f90d962dd45538ac307061bec0e789f2819f00dc3b58695003a0ac408586cb03ee07bc82d85070a1e019c1ac82771302162c1838131019e13543f742778562042c01b876b0d2a1b2c0fb801d03de416c283806706b21c7c37d84331a3213940f7869503ee1dac82d85070a1e0c0413b836507120e341a8858b0d2a1dac82d850700ce033c09883011a0602e41aa80f1108629d21a8c9951a9a254a13bc695060207dc3b581ef20b6141c033850f221a20044c38c090fa217cc41e878d0c7e1d3c7a78277225601f42fe8d03019e059c05c8351065d1f4618086950ed6416c28380670a1e17d421c843f0fa204c4067858b0172340c4218351228247a2421c6950ed6416c28380670bea143c3e880cf02620c04681884301720d44197842310e11f4603d87d090870c0428380670a1e35d43e88131019e02e41a8832f0b7e108c57d47d1932a01f41c88db08867416c28784330ffa1f444218bb11282162c6784843983e33c44a843598b060d623e8cf7519e226321acc0db06b1119609885fc8867242c2c583072181042e00e871f0562042c58d8af1129a2cf42d985091659042e00e80370ed61c7c15886fb0786124c219869502161192228c3f905e20f1a219c451086511962f980050b9d0f0e57085bf15c9042e3c689ee806f456c8928037003a) (ReplayFast.packedGroup 6 0xc460a483f9072203441f4dad8f4a09cc859483f961220fc56d41fb921607ec15085ec936b26d40334da98d2a0c0c0f784889b4301840fb8be49b331c841d68e8a9b2f1b2c00686c69b1f3b2c13c4d898fea0c241ad483f96ee435c41f4d838e3a177240fc2ef06ce207c5f64cb58fea0c2465a402f8a1e00ba6bdc50f0ea935e63fa830906ba40441b14d7586ba0d8c1d0822c9aaf20f441c84390f1a2ac25f6c80d05de11041b38bec9a9f1a847e04d4d90c22da26a5c81310322dda60cc81905ee36f22eec6950bb92ec660c8bb09a93405c53c481f903e3bb26a1c9ab16f125de0088015002625da692c37d14dd347653b8dba911b1e5c4464d15902e3e5a67ec66b00b532c60c78cfc92bb1bfc4ae420f8ff632c2075c33f01d603a41074d0d902e40aa484c80d1211207e01a881e9a0b02347b34d019eca350a3d6c7dd0f590d866c78360800b20d40024c2b903230aa00eca1f003909a6046826899fb02048484bcf8e862f3a52ac6fd14a90a9e40782a693d71a544f542098e0208220e5c065039533ce2cf91a69717063c5c54cf18d0e42925ecc80f17b133ae843811299cb0bc47fe48378c5620da158c0610561338e3fd91ec99a70bc46d44c5d90263172663c7f71e3d32c634f8cb099771a8c6cb41d987820762606c479181929c634c8a708adb146c2b64b93862a2e4a656c7ff1cdd2e663fd8b98994b0c1474b4c9f810a414264ec51b1df132362cf8f86990b1a4c7354c7f906a443263ec4a51ea519a6152866898f3022c046848698df1dcc72e4c4f8c8a0892619c09d23ad30ae21f8ced1c364322613cab3156e23ae2de8a6c915722ac4758d7c984707d48f04c1f8afa327a60cc6951a051b5e0f78f7e868b1b5c1a24c178f1e25fc4d58d06846707d41d68f7f04b2095416f823298231e0436240c3887e030a606cbef06e229b2605ce210d89301e8e38f4f0ea530163fa880a81870fcc17880c297f30bdc1b88c9c97df0d9c1b58a7297db1f8414640c386fa030c091c12305192f16150806697870ed44054bab969e2d6454d8aff16a640b45684b278e0e2a720abc15710c2002a4c2c2eb0ac1188e1658232853f0a7414f8332891f4424239415780161c743918029091e215c3118aed153e2dac4c2858302ae43544a68bb115aa275c8e2844705ee2a044d6837511de30d24c2c623162e2ca42d98b388c47002c42b8623163e26140ab8576930b002c42b91150c47188c58e898502ae2eaa4c2c00b10d2370c311c48f0016215c39180290e3a2c9c2c181571786188c57590c3129a45445d889d68c47160c391871d0c4600a44a68bb113ae2f144c28a9315ee2c4c00f911914e92f1659a8a9715f62b3453c8ce511d628224c2c98514d616f454d498589ba19fc2e0898493af03641d789d6978721ac0054bc18ba629e25d8c7f509792c9e0058a7790d237ea4c2ca73130a29ba467c5b30b8229da25ec3970cca0c0489787ef1e5e1a848e7448f80161c8c38e86fb219e2c9c43587c710d200342478aed153e2d6c5a88b6b16ca2c5c5b48b030eb20fcc6468fb922262aec4d284bd110e2ca467288ce891f002c4358b270e3a433c37d848f15e62ddc58e914b161233b44d6896318ce2cfa247c7c7001a002c434886b164e1c743918dfb0b061684302848f154e2c7c57a8b631b0e2d645858f3f1586042c707448fa2620d844cc8c0923561e3c2474bab96ae16e459f4ba3933e356a0abc5830c3e30645e281570b452e0e5a0878f16752e064628ac296ff2c643c78b1e96f743845b14b2790ae002a538c78903da1b2a514c1f522f127fe582837315ad269e29089a693d718ac83587751c720a5c3a749e38a1a26e24e9cbc9053210d208bc1810316045a4ddc3a5228126d62838bc2932f3fdc41244679026119a4b8c97116cd26165048ba320a5043e2c5810e82af05f40ab497d90ba2e32228c81308a125c65048ad8928316fc58a49158706278a47fc0eb1da90efe2f883be86771b7c19d889e815302a407b48d1a2ba3ca245fc5830bfa055c2d3400b8dba002a084c6a10a1e04221acc06106b122862c489ba807300e458e4895966a2cfc5728e9115f5210e57f8a5115d120de06b8e748ff346c477e47d7922a3ce2392ceb521411be616281c304651bae4b18ca28beb141c72045c58ef220ca2a2c8d120d514ee1b68c98891309d40e6446b94e229cc5288a8688bf0284064400b8016456a018c76f00611076187899687b3137c44a43d1861e0faa163c2c707cd0b9e8508efc856f005475e42b19aee1e946d7427191a606ca112c8151a95085e3eb87e080173edc005417b87e20dfc23f401f961e1914589401d94b22282005c01d0df6176400f800b02f62d7c20e8b7282f7002c00f801d0df61764866912302f6438467e90bc82f747d486682170b7e05ea0a6c14d1fcd05ee59d89d914a605ea10bc9d114962c640bdc78f10721514235400b80162e2201bc30b1fd1002e01b801f16ce00745af867f042e002c578817b135a2564158417b96f2381201bc01d1306085c2c18037044a0adc4d689ab12b2266c2e8827116ae2d4433f894102f63fdc17342718c3e47d433f8270856f2e24112801f006e16fc5728b7910de2bea112cb890017085c00e85830c3e12240058bfd1da235da01bc217003e2c7401b8b89101a2c5c33f861f044a)) (q (ReplayFast.packedGroup 6 0x2ccc2de8a7a915b1c5c852437186062f7c869869d132903962518ee4807f1c5c3f98e1f0d361994777803e803b2b4417b8aff06e222b47678ef71ab2267c2a788ef01ca359c00e4ecf9086209468b875716a61a6c3cf8f4d0de240443a74e5787d60f940c38f169a8f351c8288b209b33395c0ec91ba9b0f361c5bb492f959e110457e45c990d242ac0f78e370efe1dac3be87570e2e1b5c1d7839706ca1a4c5f283050fe621ac42b87bb219a401c101917b0d2636642e480db1d9e168c19984d31b460fbc23889ad135626cc477899b110e3d9c6ad892ea15742ac53b4d47a0a2351a855d0ab0d261c5c6d08c8509921614859ca0b00cd42b6584860b15f142ae43487170d261fcc01e89df1bf524be5438aa5161224bc57950a58fe621a440583af212329f4846cb35211717045894fa19f42169264bc2ef192d421e67291db1e0d404e765901307cd41c64068d131052147c0a39070a10b2b2453785d315a1392e5858ac315ba3f2c5bb4c9787e2392c64b5081858e11d269ecd3d237620ea83bcab715fe2b442208c98a0db46a403345458b0e1512833c1f700cd35760dd8de29697136426d877a965f0d342d046079aba2d2c5ab8607165d418e43984011115048e20181229dcf1c6c77350579c5e144a82ac18d0ccd414e3f587ed0965199e36e8666a0a315cc2b88b32a087108484b8066a07f006407e477792ae3ea40eb877713361a0468b8c9b134e0c5c205893b111e15fc7474ecfa07e410c767503f8fc61f9c6cc903f1d9d410e6c2903f805240f606d83af20ce0462819c095057a0b041f2502f86060cbc7c180db0546019a6c0cac31d2e2a2447789111b0131de2388c771a5d3c4620184411dd60a3478889a4976b0df42208bb5205b23bc1464fb388823ecc82a502b84c21ce2814c371150922f60fb86c6828705b40a188bca04b1d7c3b0888e871b2a441c68a72a04707bc36344ab895613426f4cde9018d408609c8ddea0371e043ea50198d261c443774cc78436331a80bc3ab04a1405609381af079940460e1822aa01f049c1e6500d8d3e273a805c29704f13e5e1808f96a01308846e34f9781e63e5a729c3f31ca5401e3499042a00334847164ffd97ca07cc0334b8f86e62e3a7fbcf7f162e1c245ad472987e21ca27b3cf6715d13fce89a8b249fdb41cc40045558aaa180a168cf25233d088e11182d09bdb28fc6f68a3a86af0b7c1ab4fe9a2ae1eba170c2e115713f86334900c970b2e4c5c28abe8aab15542558dde964f203c3408b271e4a0c4409d825b09de0f9c39c83ef12da268464d4fd586060efa6becb6f0d022d82170cad305c235f27e6c69d0d3e01f27e3ce9114893f067a791bc9c7307dc71c4fbb8d2a30427dbcb3512ba2d3a7d5cc1f12753e8e7bf87030e0a1a543b58ec915253e5e1ca835c9f130b940f882589f0f1a640f686c69eff1bf43818b149ef70b9412c82a30fa92a865b28b3b163247645504f7996c22b046598aa49eeb04dc6ef4b9b9ed62e6c03d4f6b8d3a1a7c03d4f699b6e2efa35fc6bf00193c7e78f86f29ecf2b446968afe8dbb215c36e4ba58d3a2e9400a4f538d2613247078f530fdd1ee63fb869d0f713d4e188803c9ea32db45af875916e53cfe384870b15253cd657d85bd14e53cc685085a09e530c0c2698417052e0faa78fc69d09a13c560d48f909dfb0c2c8694e1b86f629aa067c583019d35862018e1a83b7100c0ed82ef06ce35824bbc6051a2d06a60d4815d02c2168a2a2c0cd0b49042e2c18f8f01b20ebc2a283af0216003440548ab95e62c245ab8adb150e2b044558b3e8d772ff435d8750856f25dc2dc82b68d772ff435d87549df345545764ef58d760032777c30717bd1ece3d98f6a9c77134471d4ee784420e8423d8c869da71fcc38d89429d8f1ecc3aa47b98f72138c3774ebf88ea363a75ec08100f60c446c74eaf97ba004a66dc80d19b620e2754c7571c6d3a9e584844115b53a7e2ad855f0ddd363e6c783ec85870b0c15f86f09afb2cdc5698d7d14fd3a5e5a08ac315ba35f45444e9184da1dc43a74d7f80c635fa744c5590aaa083a266ce3b188613343784355902a1cd41aa8d06807b00f401f86f4974b138c5d24e6f86062f7a735c30f21a5038604280830b1203842fd4e6795720bbc5694e3b8dea402c3774e2f8ab21554377455d8de2157437a4d25981a34926e1cdc31c5d2dfe5bf8b169c5f38bc71d4dc38742370a629c6870e6d17b616385ed061e01f2593c31118a522264448b15164e2d6a72ec80d107a31dc6ad4da78fce1f8c1398d448f9f369c87d84410f9d39664068fe09c93039c5394e3d8036381a3bac69504da1dd43a94e3b86121fd41d08cb518860d72719c04504b138b660886c50a5a019a2a6c80d0a99389e0b784809c370bbc1b38db0805f0204041802e9b0b0ed46c24a2b93da28ac5308bb884af27945118a5d1771087616f821d04ad386665f84709c1f1a6480042c7858e0faa06fcb5115361c1c06f4e0585be095a700c30f1d510d1e1a3865f1079040620181009be70cfc6f38e2c84671c841194ddf8c0640842fe4dc38612118480a4dbfa26e32aa6dec36706de2a2a64cc367193136ee5818a91160a082c8684db5854a10da660ccc1107536c66b088289b5f143489d86009b5b0bec43d403186061a8c13a8dad21661e8c009813907d6) (q (ReplayFast.packedGroup 6 0x2ab2731cb3921a22cea5a6c5d3166917365a08579169916de2db85cc9bdf1f942d140b9817201ea5a3ceb91ed503d67318ab8807703d401d49c395ae2c145a98c81168d24a61d6832e8adb2aa456989c31519151e2a3826111b224a403a864f0ad936966f78da49cf313243654def90de36da1ffc78d1cb1003e00783ff20c60c8a6c0c69b1cf133a655986450dba2b0a643c18f0ccd22f614e80948f131a4c67445ed860a0c1c03d45538f1222f2188c6950ed637ba0e4c5ed058e072412ac31100f507664358b0b03b22654561886907e239bc5ac8d81161503c61108719190e34d40c5847b20fa3c1434f86f301e2154c0228f7b03fe09527e6c39f211d3e9e00d869f1bc5250e39187f512853e9634a8e0118ca381c18884c900f53df67a98e069c7b157437a8de3229a38f27b3c7a30f4a00427adc18102fe0d8a03fc08300fd3c9618183ea9e3b1fa43a785590ea53bbe3a787550a5a1442767c5350b493a662308f1c9d17035c0b385a2822b0ebc06c811488e7020c04284729ce30fac1f2818708e939be1da805e9caf190c66c4e338c5629da712cccf0b4639c4068c0d100f51db67da876d00f5387e3fa8301072e3cbc040818b045a200a60dc58918350f4613a83d09beb1e6c224883a9b8b18247128d5099df2dcc5ba8b071ab22bc2656ccad22bd333e8308f5a93ef05fc33d49bb8d8e1b140fb84cb00cd1ece06d86350b451e2e7b289e48843115c1f2432588ae0042171c58b0b1201ea01ec03d05c614dc29c8421074a0c9410d81e70e320ba4128442181a6161c2d3432580f600f417185370a7216142d042e3874a36ac210906c807b0e943f587e7060a0c1c38c803d05c6219c4dd84c90a6e1e2c82180d9064a1eca4ddc7190fda0e9417489bb0a72169c06c83251c6526ee433871905c633bc3c583a52086019c06c84b3808a3e22171c9bb064a0c143f380db01b2034c34d83a5007a1ecc25982e28f6714dc171c067008a0b8a259c7e70d361ecc3f6852d13ee12cc376804504a926ee34d87191b8a26ec3f387b31efa333a4ddc3a5065e26ec33485370b4d37163f287ed0b0e16148e481e70079333e4dd879f13ed04b6096860096431fec11087190d192aae3d587a90021233e5548aab19962064667889e8d1b1a6c34645cd94f22c3c2e68b208b6f233c2db4d6796e6336c5ba4d53930e30244c4891b1f4d333e6048bad146e16b46f34c258b7e2bda5dac01901b92d160dd822a95333e3c2d2853502ce18ea502c1d70006003c18d814f1b891fe636e8b0a806b41ac3fc4033806600d47f28a04857720e415d883c8def2bf454c89c7168901fe042847480fb16842d185370ded01ee03f807d00f60042256cde3095a1bd22dbca750b6e2c325d1c64316f12cbe38587d08dc3185c3af8d128a9731643cc854b0dc12c9e2f4851f104929ee1bf828c83a71c640e94981907637d478646c185de2ed215bc44106ce0bbc091401381ae068c0884011802600540088ff50d82260443482b6945b16fc5974995875a35ba4c6ceef16ad252e1da8fde915b0c047454895869a168a27ac4f50f221cd2421cc25100117be33481670d4214d425285ef00cd1f3e2c284c90b4e19a436544d58dba29a2237c6450dba2b72217c81710710dc67d28c6683f714d431d403f9d8a2e8a00ec869003a00fc42b8b58807f007401f8857168100fe00e8d6f075e16f442b8a888073018431d401d9ade0eb41cb883514ee203445688690b921c5c3f9886b003a00e401f8aff169e2b44767899918121904639403f8e2e1fcc43585c9115a35bc1cb83ad14ee007401c83af10d200fc0fd8bdd0d3e006c18188350fe639bc6d18de303860dc404184d10dde1e3472b83ef19b50dc60e1830308ea354c1f68419027d00fe2c3803f0d3639ba01fcd6706e229cc53d8a6f007e2a0a1b8c3710ba62b221b8cd6706e2174c588437186e232046e943719356266c68b85d3163107ee38b87f310d617244568d6f072e0eb453b801d007207ec01e85850e2e21ac2e488ad1ade0eb41cb8a77003a00e40fd8e6e86c316f454141fb8d3a3a6484a846f1296265401fc7591fa100e6181880d0b0639bc869869d007e00e44d5899b10520fbc0fd8e991a2e252a0fdc1fb199d00fe2c18e6f0d3a0c0c869898d145a034c0fd842e8073160c737869b0606434c4068821007210e422087cf21f62c041b8810f1faa2c9a01cc69d0b0620f441d863f0f1a465479280d303f610bc26a401d9ade0eb41cb8a77101a0ebc1b288ad10d2172438b87f310d600e42ec8583003a210c45685c90e2e1fcc435882506c21d5c70f869b0f3e3e2c01f4843906a36644068999134a30244438c4714f220d46cc8821112900765a7884315d229f44cf801d11de3d9a01ccd6f072e21ac1d78365115a21a441a8d99101a20843208471135626cc4cd888708d600e42e088949ecf2bfc5688a7d17f22ba2792c69f1ed63f3403f906e915b1c5c3f98c551159303e59a8b3f0c122cca456c7170fe6303c4564bdf8fd216242c5803d0436378a516c58306062f7c84a84d517fa3c92456c85710c235bc1d788ad145a3bbe54385bd167d28b63028a77115a18245164d6794fe16f459b4a2d915a35bc1d787170fe621a46b385830b46168477780d301ca00fc516910119e5039634e80e49ddf160c18290d29acf) (ReplayFast.packedGroup 6 0x3a2431e80112162021a398c6090af23714398901e962b433c5ad8b7b162a3b845b149e79d062b421b8c48d15a603fc7888fe515920dc41d983b5075e2b1c54689e720df1c344204371891a2b245698ad70d0235bc56a86ff10ae21a456e8ad1159a1e3c1b8448d9e223f943fa83a310d635bc405885710d2433c37d872300520614821906f091a2c0c5828aff16161e3c1b88afaa0df1fd41d1880b0df62e0455b8abb15860dc4559448d8fea0e8c40586fb1e223f945d3899f12c6123485e8b62891b3c445d3899f12c61fd41d1880b0df6210454f848d154d410e58a8a9315ee210455742b98dbe0ae436d4e27888a389a795c3951dad3a9679588288a970bbc0ee8269127615bc2a54cab8ec2089479c8ea5195535ae3078d6a802706340094ff5827602e27f2d02d10423fd48218fe4a0db1c6411086f298872aac62186f29bbf29dc2c18ddea0c70114851472b8e56178a821c869205a410c2dc8ff4a0a3253472b5043a0862d3a826c7610eb2095a821c75916a540b659d8759166d3fd658c87591629116e22d845d00213f962df8f509dc32d3c1b88b36830b036481e88691dc1006600c8185002d0066057818500313c6e3f285a09b9b1f8c6e64c5998b21e6478d4fd588f60d6a7bac71500153dae1b682ef1e01357e177836d0816357c4214f698e320ba43ea886f012d29ee2208a7a9ebb193c222883c9e3f100c79041d9808a0762784d0610b512d1e4dd81f703de2d1a75ec66500f53a9e25285a09d3306ec0fc4cc3908e1f7466148ad915a28a436b8e878d2e01ea72bcae510d2395c5744e8187423f7a72fc26514ed395e2dc8ae0908321045d3485590aa1b742a248559cae215457a4e5790ca31fa729c54f055e225a725c0bb01711b867e486e1111624246aa883a9c4b1e6c6fa4bb992a629545dc4d3b888a34ea6fac4431075207636e881c842723241094d538b463e4c0664d4b844e34e609f87ee8e4b008c3924d259026394a3cec3670f39338618a8ce099cf20546a9483f906a20fa666c0d32125325e18a8f68806b160c01a4c7786ce325a61ec7ff0009039600d80e4968f04fc5a34be380362f8a5f7c8191be913d634384f497bf04d475e4bb585c644025cbc305172d2e962c48ba48b0f1b74854430d99ce0952185c3091d3104fe2c2830c81a70c2c09f407b81a601ea097c12f00f504a6094807a826b04d403d40cd819a01ea065c0cb00f504ee09d807a816f02dc03d40ad815a01ea186c58700f502ae055807a827f0c3403d40b3816601ea04cc09900f5006600c813e81f3006407c4017802e04fa07bc01701ed03f600b80fc976709546324b9b82be05541e84aa99d4e2dda087c10f155102c605880f896b3035c0884b478c6a389250bca1714e62a441ba8ac693bf277c500807a94df192c5668a2588822bea317cf090c5d04c6098807a8a8b352c5128af2860f024c83f8be084ab0c3c12a417f8fc61fac1af81c71e5d045606c83af005240f466e811502fe151407e89d7060e132c76b8bc50661151608a83af19ba05fc2a280fc91ff03648b748cf8c12395a2a5c2ef0cfe0da43808ccc84d31c0410588cb11da25844d5823d1e0208242a582688f3b40b47ae43438cfe3ccc68a89ad05f20bec4778963068623fc625458b86de0bbc2c547258bca178c0a2849b176510b665f8846812310b4048407180de01c43ce458b83ba11ba266cc3d063511be146840312d50ec60c784cc86a70364770431396a2397c5ac42d180be1e3c168886916a10b4602f878f05a22ce2170c5bd15010b4636e805f0b722dfa132c3ad0b06042c06c8f8f0fce4514132833084f7278452c8a1f166a475455b877712c1092e74086b683ff2aac37941d98e360e840ff413797de29bc554837d158d043e5568441158503d6568846f1599017e53b80f500be1eac3d4813680bf03d43c68a770e361fcc02f83a107622654737858310c23c440ec898d0f522aac12586f5021e378a125c6dd0b06092c31f818905a209ec3028f3085a32664604883f15122d042de8b5884f72094414827b1b0e335c896424b8436092c06ec5830b16180c8b280dc849704e418941d981ea29dc4ca8e6f0b06382c284861f1d6a46fc3004137932a39bc00881370b06382c284861f1d6a427a07ac71b01ea021410f8f1f209903d653b871b0fe6017c1d083b106ca21844ca8e6f0b061b747888725131a03d43f5869d1ed604dc23a81d917fa133c31382d083b316842d2860501763ad48098d2f1996267c4cc89a511ca23bc60488871c960b848d583530eb2421a09bcf6b0d3e1fac43086dd00be0ec41d08e6f131a26542c18f11026e162c31f818f168e363c67985a10c0a31dc0ec8af481eb0d942c186f10dde086c12580f501061344087d14d176903d636e8583002242bc74f8e2f09c601ec69c810f0eae3d5c665914f0b4a181405d8d2f210e266456180f5119e2aca392ce0b0a12187c392431397be020c2c58f6b06262e6a0ffce8708520a740ff458b8b1600640418f7499c32e9c2018d2519c13dae34e869f00f52e5e1d68b969e231b7443090cc85970b2c1184f0585de3b9e1bd8f109d730ec402f4e1b8fda1fa47734a6d9d7229cc70d8a6c9d733ae41c0837d15213ae6556838715151ede3058dea8f6b1ed43db8010981b04ac1f64be38d322f8a5f7cc0d17de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120c47d82f1114622a4458887f1d620a1c7518b63079a112c2ef8126817b238c17883f90642266c409882902a23e6c29280231a3600cc241893b03720e1405e8a2f16be3b8c23241b990260bc449d899b1f363f9439388e307f20c8441481510a4a008c68d86dd0066120c47d831509aa2d7c5118b631ec60e0c8c382871d46369459083cd16b60274345868910fa002445b88a911b206e4602cf21019113564cd881307f220a40a88f9b0a4a008c24188fb05e23ac4755887f112622dc45488d91866475c30584d480e71fa43f287ed027e07a403990c497e319ac7474acf8d2a365a26ac99b102625241fc88291f3623ec1788595017e24ec093817309a906e6224844b0372403a26ac45118ba13540dc49f19336204c1fc88290c1e3e6c292848311f60bc456789f085070a0c22849f1836224ea347c4831336204c1fc8f9b1052183c34790249397266c1fc881310521814715468f8a4a120c47d881307f20bc43478acf12751a3e409868f0ec2272a3bdca2f13e21dea4bfc97f16cd2e2e38f82e9073209624f7c0bb13dd272e47d8e0d0e5e272a567c5df0afe06bc66949ef8ade168a4e5c121079906c6148904f03610ec674f83b080e7096c0e18cf7078d00ce86c8869006601cc37bc86b15fd01ce53b8033090623ec4cd881307f220841788d6d1f3620a43ab85250c0a1bdc35389cb039e00941488d270622224c461805b046a21ac0f18b8b035e01cc85049cb9336204c1fc88290c0a0f045018a770066238c1788321017639d44e546f780661bdc4358b008def266c1fc83c1140600cc37b89cb90d62bf237bc99b1f363f9440983f91052181453b88e305e2160c73e899b1f361d5c40983f9105218140848a770b063ac439385251ada0f045018033090623ec178802503ae1aac449887f11b222dc8eb811b0bfa18fc37b89cb0fea3acc04c812700de112c13184508def111c60c8451014e1bda4e5c86b158d1bde14184d580de049a019ca77087e23ec4cd8bd309aa1a9c7f2803305e2160c6928c5d02363bac30286010d4e272a019c99b1dd62f4c3ab88fb087e114412d84d50d4e3f944e3860518ba11e437b80330fc61f943a787530f4631f42d046f78d4e238c40982f1062a0f0437b90f11df100ce434872313363bac41a88210c82303c7408b79135a23bc26a899b1dd623ec21f8c5d02922f4c292845105e23a8c24188e310260fe4405836517f62fc47b08033111606bc7d549c78d362eea4a3c86916851356873899b17a60bc447d843f1d463bac292848318ba052447184d517f6224c4b9876717e2114439788c3035e078c11a8059128e186e4cd8eeb11f610fc62e814917a6149440982f100b624ec33585df0c3513561b2837b09aa407454e87f51a1d13564cd8eeb17a61d5c873836706ca181417888e307f20f043918869180a2b2c5698ad1101637043f290ed159d120e26a90fb149227bc52790eb14c6023404588e31336204c1fc8bd3087e1d5c241890d1812271c51d8c47017631dc4a18a42988f294c6238f3314b2382c52b49c7887e01b40358069009a022c024804b07f2271c1bd8a5d17e2073c1888e3714561f5c70950fba1d643d64358a62a1e319fc2ef893aa1db168c679c0bb0642073c6cb86cd0d2a33ca715c8e31c5543ae52585bf14a527be2c789ef14ee298a873c58f14ed06c635581b0913f227c64950e58c1e210a67cccf9104912ce39182650965438e1d088ad14ed43861cf8f46a1bf1c3c58f50dd87e6210a86dc13b07d5436636e8576a1a715dc5ba4bb585c62ed47118600a1971c640054f9f8d2a3e7c6cb50c78d22199c2fd489f8c0a16a217ec68505fa227a860c5a30b4a17bc267412d85c6059c0b1812d0a1e02e244ec7fb19c622741ae50bf8c3e04e432d8c8aa15f03342d250ab80361a8c8474cab8ebe32aa854c0d323253e7e0f481f300ce04c43d745f585c604ec30085f51301297e2208f32925f20e4497883a841308243cd84431f3d12fe3b18a5f097d29be305864b1ded24be537892ea14b09543f750a383da019a1edc5850b46168406b877907b515de58f88690aed0cbe06c832ea13f03342d150878fea34441848a01027e09d48478f1d210d42560c38016a1270c0c4ef827517920f42847c74f0ea6156428850879afe41f61f28463207b1184008442d906a0cdc55d8ab3156a043c545842d1e653e5606580b886d72cd45688b43156e0dac53e4e878766202a6f8c445032642221b5c57906d60bbc7cc4b8b95fa18245844353875e40f41a94a5f973e344a330c7f50612353c3304a279606289c52f89e915aa197c2c546618b061fd46888eb30eda04ec18586011db600445c586609bab1c4c6ea4bbb8f3e1d3a4c0c981058e17f430085570021260609c8bba8b23165c2c88df085ab0dec16a84430f2e2602734cf5d112e35547344e079d6a404a617c5c314e50cbe31c81f7185e169419784c90bd918e6198863906691fe632287f8986703240018c3294e329dc3f98f948f9f381c36486c503761eec53246398fd61f3c2f6442b8c6e10ac31c47878d323a1a31cc6390c6e1e1c0fb8a7106661fac73c85ec94e318dc0fb86390f0e167c3658a711d0d0d0e380820b04120d0a14dc29b07d13b86307888e9d1345344b44dfd9bfa38f26e2c71b1891021e34d83091a223d3409f8f8504ea) (ReplayFast.packedGroup 6 0x69466e42a394920a8c531838908be29743b58e37039e10ac241c70f149510ae215880088bf023452482a314c60e24044870b08be259c4c788850486080c34684830fee29a2151c41b14ce007411fc2a3047e38d452e423f947e08d4353823f0fe6298c385838309aa2ffc6f6423f8836299c22f868d040608fc2c38a49080615f22c3c45f0d1a080c11f8885131e135487a457d910a244c1bd8c7889ab0e0c723423f83ba0234044823f0e1a292a151c69b046a26dc26a802d05462eea2a9c76b138d135611a89b708be177436189c688572ffc72a441b89aa297434d845f0ee62184531857d0aa6106c21589f28aa731bc2a987730d8a301c2948e210c6e27ea2bec23508be135452e869b0ee631bc4db8bba89ab2184531870b10a6219c5348a4909070e2422f808d0112022c400898f132622144438243090a080c220868d0ff6290a232cddd14b1117e875871714c5112652985c30b6a1122228c0d9149d112652780d914710fde2e585bf069a293a1e6c0a1070639321c7c07b0b450e162bb915a864341ac2c3428788ae42ea132c26d07d507ee0fd860f0c1a224a0fdc829104a101c3b1889283cb25544cc86b1104e073c1f78a3283730ed406c8ed71f1e09942d28e8b03f506c6435886104ca20dc06684311aee019c17281e4835f143c12a410590421fcc3498f531baa360c3648757219a073c67040a798a21e048f140a18dba0014019915a80e712d42d440059336204c002823500e625240534005820a266c40983f9000a20a4471831519fa36dc02d80a1037101ce082899b10260fe4019800510523e6c3ab807311f6238c17883c1046a029c30a814907ee183c1e48cd306fe2bf40d78af9141a2bfc8658afb06420e148cc40a7933600147cd881307f220a429280730522009424188fb05e221fc0d888b712760e3c225843f141a0a1c053800320290e3e4cd881307f220a403988fb08a231740d785df014d04164cd8033000a3e6c40983f9105214940398291004a120c47d82f1145e2c1c21f845118ba06bc0a4889310fe222c4b98945020a24ec2ef8e17014e08d430d410585221aac3978766800b00cc1418a2f00e6009424188fb1336204c1fc8f9b10520a4429283cd000a11440d78105046a07747b1872f00e600944cd8f9b10260fe441485250522120c44586dd05e20c54347893b129a385c5f8410593363e6c40983f9105214940398291004a120c4478033145e0bc40d889f1014e24ea002c073004a266c7cd881307f220a429282910906041414183cd10fe23dc454803301fe11e447182f1088e00140d8838f063a24ec2ca845e879b00cc30a886f16a90a0e4378b8c814f01cc4cd8f9b0522204c1fc88290a4a120c012889311b2223c460887f116e23ec17881e31936475c053812700de05cc141438599e6382a190c291004a23ec4cd881319361aac8eb893b11b215f42bd800883730fdc40982f1090601cc012899b07f220a47cd8525036224ec2b782910cd6238c18e85951d1e0a1c4e58a14814301cc4cd8f9b0522204c1fc88290a4a009424188fb11c60bc448a8c3d0706317418e83f71ec606e42ca80a0850f01cc4cd8f9b0522204c1fc88290a4a009424189f11dc104160198cac817b04fc74e40a18bbe3a3a039c8e305e20fe419080231a36120c47d899b10263e6c414852502a202f435380a100e621fc7b188b7115204141c2893b0e5e0f1c1e68173013a301409341058906266c40983f910523e6c29288e305e20c8401180bd0d4e05440398f6301421b7401988fb16ea0a1c56c893b088e0412143c2f100660284241899b10260fe44148f9b0a4a238c1908023017a1a9c0a880731ec625fc3678d1b06ca11245838287150a0e045518e3f20c5112636e803316ea28bc241899b10260fe44148f9b0a4a238c1788321004602f4353815100e63d8c44580a11a3623ec21f837b08a2317460b8aa304be02745b38e3f0e3e21cc3fd86930932378a143c0ff066e1b740198b751336204c1fc88291f36149447182f10642008c0a8848300e621e447a80bd0d4e3d8c0508d1b071e06e64cd8f9b006623ec40982f112760014082c72f08a101ce47182f107f20c844cd88131052166447182f107f20c8440988fb13363e6c14383cd013a046c7518173014202f441481510eae02ec68d836510420c541e08105070632541b6838512763694064867d114622c409385d9140601cc568886f158d01ce0398af910de181a039c71f00e61b1c36281e90992034c05c835114fa21bc539410591c60bc41fc8321102623ec4cd8f9b050e0f3404e8ea31052054468d86dd00662dd45968447087e041406488a511ea00141c7410593363e6c3ab80bd00661d845b6869505e223ec75186dd16ea10fc583844715b2112447183f90642204c14383cd013a046c0b980a10176346c1b2848301fe0e040228aa317161c7c590807303d21b1410e8b67099224ec345868901a61dec05c853d00760042050c8e305e20fe4190899b102620a40a886051f3602ec68d8033090623ec2ca80a1020a0a1c75183cd02e6177c09388b5114e03241c28e771691041605085950ade054430285250176008c43f88a901920e142d18b2c817b238c17883f90642266c409882902a2008c68d80bd0b2a02840dc8105019106e64cd881307f220a47cd85250dba)) (q (ReplayFast.packedGroup 6 0x21a44f344658fce1f947cf81f303d241542fc806701a202e222fc71d18a226ea228c70718cd1126024833113b22acc54b8afb167e3c14566442b80920cc45578b1d13a22a4c57b8f0515911096024833115722b4c73389e516022a747738b6088473cfc7088a9c88373e1429590aa87ef309457d4285a3a22bc2052c7550aae3bba051c049066223ec17b8ba9146e111c6f38ef11e02153c0768075014a028c46c893b1a7e0f3c1428e6c825303440948168874b10e4683433186622862086c1f5074a0ba438f86d704b209441fb90a723c2188c022810d18bd0fde1d2871f03ea0ba412c86d708462f9434b9099019601121bbcbc904ea274a198c377066228ba1bbc869143e16e450843318b7e2842151c2f91b59095e24d891d124e130c3ac84fa84870b8c09880b8847f33a455b412b84ea09b409a812b0a0a019a11dc081010641f473841fd9cae022c4d689ab11de00cc317408b975203d441c40498092294c04585bd14b1022e875886914c501268758a63009221a452c404994a628e41fb8a5321d6298c0248a6910b229642dc8a4a809343ac531804914760ed40fe872310d621a44058a490fca1f9c3fa81b9148628fc0fe8a67080620340458367088208ec46b8ea4847707f4533840306ce31e46208fca83fb43ac22441bf8fd212b20d2c60514a106163c385a6820f04bc033408f8fca3a7406b8cce811b0d6c870836280d701b40354089902a20f2036cff903ce04fa035c0d91ff207c474e4069861241a2026c705100101262ca80490b31012e014886306a50126355823508f2023c51f804906ca0e1c51c8a4b005206140df4049811e28fc0d28235009231e44fe83ef07e610e4523804b1486110442b8a6880970c0c6538803037608b404282c520f901260478a3f00d201ac025806d009201340d28e13011a0224488890d119a302408386fb0e02297442b8a6903fa3f5c0e78a43041608ea0fec06900d6012c0368049009a0694709831114563f5c63d8a42820f23344578a3f00d201ac025806d009201340d28e13011a02240458e550486073c101820b14860c041cb8bf50662038c05d81071472036452581bf949e16cc529408f80d201ac025806d009201340d28e13046a0c541bd840318f22444466808f04ae1c046f6408f811e2984201837b18f22444466806900d6012c0368049009a06947098311039e39543838a4a811f100c1bd8c791222248c466806900d6012c0368049009a06947098089011e203c2be8757209a292c3838e55039e349c25a84ed09ba294a0d2c06d00d601a402680490096069451582a305da0ddc11f8a3f03fa29240df8a631e22218453384030afa31e422f8911039e25aa0dfc23f147e07f45248377009601b4026806b009201a40d28a2b037e106c2ee8e3714ce1d5c407840309a9106e11f8a3f03fa29241bb82a305da073c20d8a670806296c63c441b90ca11920dfc23f147e0a8c025806d009a01ac0248069034a28ac11a81be83fb08fc51f82a3009601b4026806b009201a40d28a2b046a21ac531841b037f095c3448a670bba06fc0fe441b90d6298c2418711047e28fc4358a6306ee0a8c3f387ed0fd608d420d877d14ce0f342158a47039e45dc12a80e512d1106e4358a6306ee38dc0e7842a847f109420d82a30602290c1818a4706ee02340458483047e292421d8c39090908fe21283a7047e219c533423f890610940d282a3060620741bb82ed009601b4026806b009201a4515842b1002073c4c489571336161c71b8257209a08fc34086af193624ec1f7859308a20cd22c3c8011312266c036806b00d20134024804b0eae33e441383ef066a036406a8a4f18a2095c3408590884b109451c8e7314950dde15183770b0e298a1bbc38306ee28fc1808a4285470a8c2cad0eb14c50a8e0d2804b009a01a4035806d00920a8c515886114ce41344308a67034a3c44435801d149215f451f42a38b2a298c434859514c61b0c15181cf10ae172451f86930d161a3a361c5c9147e0dec355c86b14911a3e52c885714d2069478887f30d260234044823b040629943c685c9147e2184533886b1492100c63c890f121a266c6048d691dd51a2e52c8a6910c2299c465899b14e221ac52b8a490c371824775459594961c3c1518693039e10ac1c18377147e290c0f787fb1a0604fc4f943f78b62293a151c04b00da0134035804900d2069451582a3147e1654531861b14ce1a241fb8a5c8d130e0c0ee870b165e311472a43f79c6e16545318a4b0bae28e42e585d107ee293c0538a588c370a8c51f859514c617761c1804b00da0134035804900d2387412b81dd0e1610aa2cac5950b332184533459585461c5c0d28f11147e012c036804d00d601240348a2b08be15f4524886914b2294c3f98e870b7a28e22c3c3651add15f6201837b09ab3cb463c445f80da01ac034804d00921d5c82686930e261b1a224c86114c50a8e1518a63084b218400e8a668837298c1d78d6e85470a8c1b2844906610a8e22482a2847f012c036804d00d601240348a2b101e08fc12b42a3890606941518a6706660fbc2128a49187231e2151c04b00da0134035804900d228ac40788011312266c19983ef1936209c7548a5c847f3f943858cf8834b106c5338235047e0a8c00e8a6308ca298c52580290b96175c5278a39074e) (q (ReplayFast.packedGroup 6 0x16c62dc8af6818f207c3f88861006a417c25685771ffe26ac4cd80c7068a16c43048c931b9116c61a287f110c200d482f84ad0aee1f944ee8ab51926235c15b4345903a218443487f50fce1f940dc8114818f12b43f88577103e3ffc4d5899b10d2218401a905f0c82181c77b903b1052324c2028407100a21a43f8886110d600d482f89ab1336181c41483ef1cae351c48d89ad1266207407f86410fea1f9c2f285e30236147c1f382c708ea05ac1a28125116a22dc45381fd018e009c61f434590d200d443086071a8e26ac40f87f120be12b43f982fb01d224ec2d883451651207640e8869103e13fc53e481d903a207a41bc5bd169d207e4348b350da6218459f87f1006a417c4358afb10d2303c3208577095a31cc4d5899b19262acc3f387e514ee3b6406c8a988da729e42e98b0e868b15e43f8803510d219042bb8345126e26ac36985ae868b15e43f8803510c2417c4348641095a15dc3f3899b123620a42f283ef02363bec1f389ad087223bc49c834484d709ac033481d90d216f484548058b622c8a3fcc299050d1e9627d8b0e868b0d142d7479d92be2eb466146c1927e267c4d685e50bc628dc36045f986ce0a3447785f886630a5c0d342a393b22cfc15b8ab283f70cc41514049809207ea3bdc0490ef51e060248f628efb0cc40248a7a8eef0124655405d8662012402e434380920d0a3b9c331009239a22a5c3310a951da602483311ca509a619882688e5f0cc40248c6c8e4b01241988bb88e1f0cc402487248b170124198858a8e170cc4024879c88df0124198846e8dc30cc402486e08a8f0cc402485468df30124502400f80920cc400746e9866201245a546c38662012476f42b78662012415b41238662012409146c1809241c2355c04906621dda347c04906621b020a1c3310092050a345c049204903ae02480ea8d130cc460f462f80921da2311c04906622fb22fcc3310092207a061c3310092030a2eec049120906561988049032917261988049121116660248331191d0486198804902410a360248331051916561988ee28b270cc40248d54823b0124198811c8b230cc40248d0c8b0f01241988e028aff0cc40248db88afb0cc42bf457586623412015c331009200aa2a7c0491da913b6198857489ab0cc40248ea0898701241988dce88cb012474740ed866201240764009866200221d4c33110ed0a66198887a852f0cc44394295866201245d042878662012444d427b80920cc444b42518662012444042438662012444840758662012403a41fd809221fa0f5c04911250166024805883cb012444741b1809221e20d3c049111505c60248331111900d6434803480f32bfc3fc8afa806b00d40b88781006a1f8c03c871d0d8901e60d38171006a1f8c6cb81f3005207b40fb807914ee1fd43f387e50992167c0d880b9100a07946c680dd01f507963fa87e501de21ac78a41b194ee00d426481710fc6365c0f981ed03ee1fc409d9050834f05c401a87e31b2e07b403c8a770fca3c6c85084c90156168a0b8c079006a29dc3f2906b1e3642842658a2080f300d453b87e70fca1f8c3b58acf00f241ac0848171218e141c03381a701b607bc121813120aa1eba0d3ca77006a1f943b587e300f241ac0b890c70a0e0424567846500ce1fc40fc9051148a04cc643809280f300d43b58acf0fe21f9c0f981f7052e07b41508bb721b6414201ac7f314ee1fc43fa87e70fca1f8c0f280350f46069c03c87710362431c8ba8753236e395c60386f905320a540f58029129a275c1998c8d114201ea0f5c723100a09420d8c1e5006a3d9c3c688610fe215dc3fa87f30fce1f943a481b102720a1c1f683eb0872063c1f785fd0c0a39645b48b3f21ae2d8458e883f039b32f44ae41b183ca00d43a48bfd0a1e01e403287a50f1a218453b84ad0fe215dc3fa87e51cae111c5d489ab133616842d28605039a253443581b11a5e22aa0e6c7f314ee1fd43f387e300f607ac0e68231075a12ca03cc1e5006a3d9c3c688610fe629dc25687f10aee1fd43f3906b2106141c5fe87491bde019c7f4835901ae42dc31f8e570a8a07f451b8ab3155e2aec27689ac806b079453b87e50fc601e413d906b0752431c2fd874d006a130c6c943a98fc6079413d90b514ee1f945fe8a0a84f71f9c3f287e30ee226e43a78097052a1ba43ea407994ee1f9c3f287e31f8e3a4403c90b5026626040b18dee83cb21843f98a770b1e12b43f885770fce3c4486781e509aa2d5c5a88b13169e0c4c5a984dd0dfe25746df827b12c2110442683a915fd079643087f3095a1fc42bb87e516722cec59b8b3f1706079431f81771356341c4358a2483cb1fcc59c8b37161e1bfc4308b3f205a1fc45c18b3b219e3c4425685770fea1f9c3f28e63044a082c4d58c09152e266c44c817710d6079464d8c5314620fbc23b825b1ce113564308dcb00920cc43f885770c8a1fcc8678f1114ee12b43fa87e70fca3f9426a86fb111208d44358347135a26ac4ac899b09fe397c1da88d1104a356c72b86050c2a184c1f7912d0b4212d45fe86b5218e073c012828f010a222c73886f904a20b9413c81ab23a6307c42244ff8b7213ee2de8a7489db258c2e0895d14fd13567f287f10aee19143f98f1114ee1fd43f2886b068e26b44d584ff133612d44cb44c380363d5a256c7f50907) (ReplayFast.packedGroup 6 0x1c5c38e85a502fe123405441058dba031c03c8577101a29dc018810101c2160c6888fc5020a06661b28397047e100c10986450dba15dc406801f113e1a4c451862d0b8a066453c4105818e202a070ca770b063444184864500161b742bb80c70c7e1c8c1d0888b1b8601140828f47196a34d41ae81c708720f541f0813b0bee1fd4070899912ee430a082c5830c061ebc2a88f7a8203031c03c86dd0aee203453b80310b0603d408090d50e2e007411f82ef061a222c082805e861b08fc38b857700f2031c109830d1ea61b22186c36705de100c220880d21863f942c580231e0d040636e857700f203d422080c7101a29dc01886450b06002c31f878f1e7226ac0bb90c30e3a383c080887306061f0407d86970f0e3fd2080c0f500f2031c11f81011e26202c1da82128063160c005863f148a3d9c70080650ee209b410c876d061a1d44018813b0c0a143411f8ecb1926004421c899f061623bc07a8c991ac2038c72548a38b061b74063863f21aa25343eb8e5708720c243f78e0f11431a5c09d8b7c8c5b1b742bb801f0b06084c063863f166a253472b83090fde383c349869721aa1dfc09d84dd0f5e18b46df489fa1863f94837410181ea01e422089ad11de039c2e28ce9020229e244dcb510b8a2ce2109ca9b0b8a2a5a004c009042519165a98b3b0b8b191486c434596263edc5a841af8b0618a42e281331da206bc1a24073817601ca1c1c38303ba304c72348978fd2168a1afc39f06a20d7a449c13f0b4522460f588de911f100c1918ec1063602ec35987d9096a227a1bbc6a306ed09a60ee82ef06d20c6c4ce88e30eca09a2440c94711022c42446c7231115076670d8efd03b1222e0638bc2910316e4599487fa0a6095243ec0850102199a2c6c58d0cc9044614388c7042103be0d080ef022121ee3498d5d0d8d21e63b481a690ef031c18182751a7121ce1d7832e90cf036431b88311039214e09f85a6908b09ec496403980ca00e240fc3011e5520761d590968fc7080c696432f81b21f8c197480581b2320c1ca87e3994a04fa2aec085010238ea0e2c0850fde07142ae47cf91d62aca073ca7d166a2b4407390768dcb1fb403645d38ff604fc11381be8a7f03641d581f50c7114663f286e5027d060e2658182832b362c28c853f0ba606c40ca477f8efe2c4a3c2cb0f0e0e2ce23bfc70716a11c866408cbf1dd91b9610d8fa6853b018480d829d17c91b2634980c70f9d1afe3fd86f08d231c7c1c988ac8b3b419c879455582861202296c7e90b3a04fa289c0d30fdd0efe3828a9282d3035c0b443bd8d461d4a14dc6970d32032a13cc7fb2011076e18485130021060e3bf86cc822f27e44f4878f13d900d660a82c6805f054c232400b8b06020409c90bf022e006c017800b0606363c0c7860309621fbc0638b88801700bc08b801b0272160c00586290d22322c5da850304f239043c28832801700bc14d81170036002c85f81390102160c36e83bf006a076c31f818f030606346588d8f0fd60bb42aa89ab13360ef4089d0cd0c0a04b44c6852d0b3e044408983b50051155636e8577006a43340e08347107e0b4411587171839076e09c802f077e1b7401a829b217e002c08b801b0106160c64586030aaa181469084b11a2234e4176852d0dba4334096899918123f942bb85830b4a02ec35f80f500f20a8c63a81db156d1afe36e8577006a0d1c02f87171dc914b62bb8b6f21ae2b044c68aa916122b6c5b0808906ce26b42d288e501760c7c4a58806805f045c2c1802f0a1e1a84348906b04da45d41528ee88a27118c6c743bfa17e2e221decbb50b410a6e85f886b171104b67f28824822f04e40968c8b0c5242fc12a87af1d96115c36e8871027204b464586290f5e1b7412a8ecb08ae045c136823b082e0fbc85f8463031610e43028583006a15dc70080b9017603344c6880d10522664604883d01ea01e41518d6118ea2ada096c11704aa160c0c7818d077e04b434841178b0609540419021031e0efc09c8f3081bb2dcc64d8b5e801704e4041858301ba002c08b825505363b2c1f687e320d61ebc348818d025a144c5ef852d037a365a096c13907ce3b2c2838093025a019a08bc1170ed62edc084826d20d5045e26486970036037400581390102363c181811704f21eba08bcc111eea045a13cc01b0102160c83582790d22169c77485031c82058c7b8843681bb04e40408583006a383c06e906b0f5e1a440c782670b4e0a6c281850f00ce09e40b18ee88537383c5d98bde84cf160c2648bb32141037601a81390b06037426482551766374476540dd8b0600d4707813901ba3b2c3f5830318221c8408bc2670d960a9414d40dd8b06063c38e86c88017160c00585a50272063c3d7818b0b061afc6e884c90ed609547c380b8801704e42318457031e322c3d783bd0b06167c364800b01ba3dd401483b9022d03762c181390f5e322c2cf86c90c5633147f180dd17661b944f546c9810630447dd869720410ef63138f2903ee3e0c1de859f0f0e3dd436447f58d2e1a6486d47f385c604ec300403180623054136813b1e491fc63b0875f034d12b636e8ca8868b160c4c040c790c2031c4348b571b96207a063c81f10d621a401a84ad0fe215dc3f980c713c22d0c5a88aff0af211043fa83450bf22ada3fac8691fe6031e43580c7103e)))) (q (q (ReplayFast.packedGroup 6 0xfbc760832300e61aca0abc37b1c8e2624471895703ba18144f484030eca0c6c760832305e60bd435980bb02a21b0c25a85a91651049e1bd8b5b0c0a11e44f480c710d221845a88b6920ea182430986151652220436e858316d6289c0ab819511c2238c47288f9121e267c5d38eb10eae3f940fe81090cc23acc45b8aed20b202648648e45024d06565ad886116d221a45a88609110241d45948583080607741bd86051c520c8a08bc60516b607741bd8235062a11e408b8ec5133e075447388e312b626247a49167032907560ee837b06363b043ec8cb3108206566a68b66822f2d6c1f7840316d221845b38cb317a2433a080c6990fd626dc0fc87f50071028e06a829b17c9011e4c38bad181226245268205014500ce25585771dd6267c47288691042203441c8c73062a00cc4a68e57008e29b42018881022e04041894117907a10e453680e705da0c24259856c820315dc77589a5110e268c4a7899f12b2203441c878d107a111415d840321ce045c2a5827b11b6000c02980550282065c7f38671090e158c08084eb05a6065438e9004832b2dec7f290cf03ba1ad2001c80d02ee22944598eeb1346253c4cc8917133e239441e84450576100c2a0800305e6049418e831b0bce03240ea81948a973fec3ca8b648a833bac4cc8917101a20f422282bb080605dc14388b30afa179411f854a81cf381c2d185410b49011e18a8a6d0aee203443488210956100c2b787ed0b0604fc440894d1cae039c41e88391eba355c21c83130c123bac4cc89170bc63bec2f28549023605dc02388b3086e08fc0a0854b9b620bd409240e7862a21a4410894d1cae160c44087e90aee12ac4d689ab11de258c4cd8eeb17a6303c304875716a2039c54d908717d60c4c3438451162500ce2bb880d10d212ac18a80c71d02152c3f487ed14ee34e42c18da3110200cc72b85c5135a26ac477899b0c36039a2e2cd57068d152e43480c71fbe3a041b2803110d212ac2bb8a77062a152c4d689ab11ca23bc4cd8eeb0c0a168c07380bb1f963a0a2a5c869095615dc4068c732109150629a863b02b62f2a019c577101a0c5406383c1129a00cc74089ab08e112ae57b886915fe10d62dc8afa820b0c240058583018e38047b38661140238cc082906a84d321a4581857700b6395c4068a9121ce2be418a84ab09662c041348409086912ce063871d1f4912ae2bb8869006236ea21ac3690cfe152a214c27512de35fc85543a191ca0a320c9c193088a1f5a1acc403101a267c4d68eeb104e0c1430787f084cf031c30f85090b06099c7c98e0f02750cfe22082b713de17e2186c4410e150c167ae88e904f50b462208aca859738bc25540cb8d3e1a74065900c858b026c19f423184e62e42117c22f04620b2c1668ab08517009c011859a8087010c7bb828a816f0c24063883d107210e43c688c515621dac6c1869518ca1d3c5ce80b704e602cc6bc42599812245c41e88390576178c2f281730a921cba11fc09d028a0492116c12711660a5210ec1010ce1084e43080f4833304d41f341779eba0aec14a4157818e3c4463f905d0612198400585831a9e38cc8358f671d6604166bb826d02761d44185850d002104062a0884481eb21a46fb40e1858a4042067c1bb045902fe34b84a50d89025e1828fbe811739ac06386930e263df203cc7eb114100c6435800c8033056400c400d801a215c320401f817e0314198400d80f2031c36e8577101a003472b801f01ea00c43918097003a08fc01988ed13563fc404582030f1a1a346e382d10c89025e36e80310e46007c07a800d1cae15dc03c888b012e08fc01988ed121e039c2e28d48812f00c43918a771116160c00f800d1cae01e4063863f075a12cc022906b0466025c3328fb50f5e46548e088be812f1b742bb86451fca0b4481c4031801a395c00f80f505ee1b7403c85770426253400e8a7721aa2824476899b11f6160c21f863f1a49007e36e8577001a395c018801f0c8a025c36e894d015329dc2c180c71761007e018821300f21b742bb800d1cae10fc1f980c70c7e02a40ab90d51f8a1a1c3c78f39135a26ac4b1899b0142326c11f90c3072e0c0436b801f1e5e387c3838451208e36fc1038cf113b22cd404c86490dd102a601886dd0aee003472b80979fa6016c11f40319bf60e8441086dd0e4601e42bb800d1cae10fc1f980c70c7e160c4458045043a00c475980a90fd61a543509195012e08fc7c4835900f610d441640978e46222c0228e570dba15dc40683150066033c4d5877105ca20ec12c878d1e9e3dec04b87508153031c7598e570dba15dc31f87ef21520c0460d850f047e046c6c8878d185500c6391888b008a160c36e85770c8a02a407090d51e7226ac4cd80a1193600c2070c3a10e4610a43e28dc48153191436e857701524354349805e81531c8c36e85770c7e1e3c79c89ab014205dc018c23f21c6430a006c6dd0aee203403c80c70c7e29dc00585830062191408083091a2200343de8aab1f8a02a40708cb50742370c0e3835d0ab210e430185fb0bee04ec30289990d2e345c86140e18c7e031c03c86dd0aee203453b8031001a04043de8fc50152002c55585831a2206640bf40a994ee160c0058f47208e180c2ac8dde801b29dc2c181011a22031c03c86dd0aee2034018800b01c2041440487c7001a) (ReplayFast.packedGroup 6 0x1d2c7928c150a5614a42d34079818e160c70080790b060c746d7850d0c4e41ac3018f7104da12241f587eb13c501e600586dd0872000c03f84751e2e01e464588690016199a03cc6dd0aee031c2c18e01035e03d440686050c3e41ac10c81c907de20a44cc8c0901cd000e53b8003020a000c53b830910c203041cb839d074601e470381011d9641ac1734101800621841848a77018e160c3f780c1073a0e8c1cb80791c0e3d1c1b181c7027612a42d2407981820e5c001886101ea01e41d18f1114ee160c36e8577001610e4230801102023ad4705803102fe168a080c86101ea3c4436e85771db6181430f8031023d01e6001830914ee031c2c187ef04ce040434b86990276363c43e80788203000c36e886101ea29dc1338309018e160c3f78693128603041cb86970d3204ec7888577001610e423083490bee004405c89991db6167c068860518a220a469383ef0201039e018883c818329dc0018309018e160c3f780e71a1e0302073c0c70a123bd440540c18006218407a80311e220c2453b80c70b061fbc36e85770016030434f869d0276039c21c846100223b6c0bfc605023f3a6c09640e78612338c6c740c19286000c43080f5061229dc06385830fde002c0bf80c1087236240e386a5091a411a060c00310c203d436e894311122c547f28f11061229dc06385830fde19f42bb85f712aa2664357909b025902de0b38436815f36d4214400390ae000a01dc13f213d00ce5a98b51166a1a1c8ea40038006084a00cc6a3061d000e435803310d2000c53b833700320dc47f2812b007626b44d58963133635441898344807700342bb812b102e20e41898b7f0b722f0200cc033000621a44108a770612031c50080190076421c35180b71afe039c5fe852f0cc60bac06083e507ce09cc05780c71ae9030623184610181039e05b8a770032208401d90870d461fa406383091402000c43490af0b42039c298852b08c6118433182eb01833d9c2b08010816f29dc00c88210076421c3f48869141e29dc0638309140200cc267403b803221a42bb812b102e1d5c6bb83a91332302453b80c7061228042bb800d1aae20f469c812f08721d041f64019806629dc1cb803b00321dbc60a902e807729dc06383091402000c43487e90d463af425e89290cc60bac60a80b70076370c7b385010ace158205bc309185a0f5405c401994ee0c240638d390fde21dc78e863d003230b2019c82114ee0c2406380330ed61a548438d3903de0c42019c869000604ac063871d1f8a00cc1898b5316a21a1c2bb8a7d16262bfc4f08817018e31547408a6d156e2a6c20182d50efe064c1ac88e512c641941038644806715dc0958609018e1c747e2881718aa00cc4d5899b010f1f3c64984aa80671c740638c550aee04ac321860914ee3f140018817006602da001c11f10d629dc18480c70e2e000c346869b1a95000e0958577102e21a40438fd30752266448b8c09133e23944ac8a77018e1c5c7e281d914da163c19b83c1001a10bc0018ab713c22d3c54d8aff14fa2cd45a9840303ba39842bc8f330f2a1a043cb84870d6a03040bb857f0c1a126c2c34003922e302453688170c12000c57d857904b1000e3e78609080619b4243872f153a2cdc5ae857900051cbe0ee872394d616f454b43a99aa2209c55b840315fd07461848d80823f29dc3898fd71da6174c045408794ee1d5c0438fe480072044775840306f6266466d8c09122e1e5400185e50bc6121c0bb811f09ee07441d441db810602040ed470b9ae6019a35ec0c71fbd19de47481768cdb008c01283228aeb395c57844f189ee13c419845598cee1d4c3a78e710ab241f223ec37f1de50f2e3518fea858b027c1624281887e15d423e88b303620a041e54117887e045c3368b7889cf1e1c35e84e68dbf1a7c66346d78d2e39e2361c2f5053119d60ee82ac8ce311347de466f92de024c0c48159002d198677885988c8b1ba436d432b982a132c36581ef0656214a316c395065d18a637486de817b025c05e461b85be1d5c2fac6750fa90066184907d00320fb211bc4030e160bbc11b45f387360c2444e45c780ca018c830867b0a4e333c7c2813e89130b3c22ac18f0abe0042192c2ef1de104ae588888109122d22083c27304da04ac0088501193e041a18ec45506490c663b181b0855304fc614838e847319fc62c8724845b1ac418c882682eb0fc41788911121e239447d831d078e432415a8175013a0514116416d87e20bc41bf89ad135626cc472888311f6221c64a831d10020f1c8648481051211fc11c814b055205b446e44898b7e2cca187c30f091117164cf899911de302441e8e968a2b38bc28a456d831a27da1c7c13f071d03be06680ee8ac7002c084825502760fb476d8273002106be31481af04aa17d22a5c70319a915062f689de89d719fc62582b902210a6e306829a835f18a40d7882f021112ce05d85a8890f205c6498c4d080613346f583230fbe0bcc2f285e319b605142a48540871b0c046c042d38be60e3214dc811127e267c59341d597ee15f20cac3890e0a082c4008baf1f85055e20391e4824f0a6c84c41179366221c337407380e6049c5b34073846a0c5423c907300e6238c4c4916680e708d483981170eae2d6c0ee837b0c0a391c0ab898916d2255c0398b290b8e21945a840739066)) (q (ReplayFast.packedGroup 6 0x4ac2b780630f1a03d44088031002e01f442d85771aee3e1427780a50bd5005e01c8079027e25bc04981591aee00e403c813f0126160c7c2896f02b2005c0418c7d0076018c06385a9065202da043c03900f204fc049858312de056400b817d007619bc430867b10da01f460a85330a4e3e1203ec09312de0564057407980c6031c700808700f204d47b34079810e00e40638a010d420f8c03e8753094a01e47ac8d1e80f3021c0638a0107c61a8403e8753094a14142778e0100f2046c43485a10256018c3c686050c7621442bb8641102e179c052c9b1107101f60638a011aee021c1f1803900f9021e063806300720294043873f07d20a9433485a1098a2122043c0c70072018c0528a01015a02c42d284c5010e019a05cc5a30b4a131431d40b1818e380401c8063014a01e409580ad14020c0c17686a10932000c05d8fe310d2034407a80310172038c136874900ce145c262887f0b422f5430287a109ae1e3406380b10aee120c2bc80f510221ffc41f89ad1356336466d89390fc2246c149912d0b5e17943428c7101d2051c19840e38d420fa43a98be91d4d01e603c8bb6817300e406880630f4202e2068c3db106218dc13683e8817315dc00180c714020c0c031848305462bec058c7bd1d0d02b6063803900c602943508e01000602b40b280d702ba158c05888690171030677683411c922bea056c0c70072018c05280ad094a1d247ac85a6815b031c700803900c60294350875300f201842d186050c6e41840b080ad01731e8433181911ecd02b60638a010606018c00180e301f21e8407a80310f1a031c05680b78f7a202a056c57707660ed441f842b089226b447785b920ed029612a8cc92149021e3f58255094a45d203ec0611eb201f2031c063010e09543f58039156209b409f80a501571d345ce850521650296430808704aa02ac2518039156204fc2d0808704aa02ac25180630fd6031c01c8ab100f209b409f9061014902ae0318273015a00443a1875710d6021c1f183d704aa0c0c17687eb018e00e4558807904da04fc0018dd720a61314033886101ea02ac302816520c2058401880b70162064442b8662816f04fc24180c7111a08ac0148e6516b20464444818d06ca213c2bb903b04d210b2055c0ab033a05a2055c0c7016221a42d1885702ba02aa056c0b70eae21ac043825500c609b401c8ab1027e000c24180c7015a128c2ad85a7109e181431b90610aee03d4018903b095502b605b80630e86031c01c8ab100f209b409f8e9d015902de0318743010e09540638039156201e409f87eb1b2a059461d8869015b215c3e586630ac102962d08a0f0a7214ac3a64087818e00e4558806300f209cc09f8a011a72319434d874b010e0f9c052838f0b42168c7ce852f239e0bac4308d7f10b61254080856103220042052c039010e0f9c558813f00c609b40b380670a6a16940318273014a00440638039156201e41368637010e0f9c830813f14023af48e7901310b61254055c6630321029606380391562018c03c826d0c6e021c1f3816700ce418469c874b0d3604fc50080030106029475e901310b6198c06040a5827e03ec05c408780c6031c01c8ab1027e2804136812f0156019c76780c700722ac469c8a010156225a03cc27304da002c522906b0022155c76d87f307c6353a031c0391562031c03180790fd635ec12a4079940204ec1f6406380722ac4063806300f2280405583ec80f301e401c8ab1027e1fac12a8ea70ea901e603180391eb2021c6bb8ab118b61d3c60a8e411ee21fac35080ab2025018e03c8063010f14e4295875080c700e403c8f5900c501e601c8ab11125018e0338e910072019c3f58a07112e21a431d403990d6000c01c83e1018e0f7c5008063027e04ec055812f030e039c6bb875100f2144463e852b0b4d018e063803907be28041f08e010d46160c84a8063211e1eec0638e01010e11642c1886320be15dc01c909507be0c740ad8b9b025615bc3518a0107c2046c5f080a509de154433d86410bd6246c4d58d56810f00e41f080c71c02160c1ef8a010d46061c00180e71dde01e642b807e8073031c03c80ad0072380413a83d1010e42ac78e831d10c235fa043c03907a2021c20a8d76810f00e41e88bd70eae0fbc21c808710ae03d40188e5d0aed021e01c807904ea1a8c00d800310b201fc3dd8eee807709d4334841a80732184063803914020f74350803b0eaa1eec3a9403b807204fc03c8505094a21a4507403990c2215c0688003018e04fc852867d015a01e421c80f510d200e40958577102e00c41b585c50c12021a01cc255027e000c066803b017200e40c580b721010346082848b01a1041618e80c714021a8428583dd0f461d52068c00308b201e44318457063a04fc0638255176642941f5869b04da1d2c3a380d1017203ec43684cf141d03ee09f80fb1d9e00ea068c0d100ce0304080c86d0cc503062b38984815b031c1818a010182104442583d1015a3af2060c0790256218407a8811018e10e400180c10fd215bc09f887707a2305420c90930f1a41fc073818108d215dc41d89ad1356258c48d8d7708363e1419584ef0a4e19ec01885e30c1200741a240c1818e0c0c50080031c021f0467a8ebd0172062c06080e7020209b41e9882c82033c943a88f811829039e3da8f168183) (q (ReplayFast.packedGroup 6 0x3b2c1f582cf054a1d4c3f484550c05010e36e85450a1e162460d86010066005600a82188067000c5b9867320d643e200ac55f0d4209b48ba82a507d23ba41678014806309cc2308356803b39cc001c86b10c203d442b8577006622344a1801d00c621a40018e5700621f3c0368db2807702846a1403390d2215c00e800320a10076031804b003a0ebc43480c706a6202c06c810b005209345cb807d00760cd409f85ed1d1602e200ec01d018e3f3a00ec85710c203d4434801d0062010c78880030aee00cc1148087060226b44d589b312c6221c32a8fd70df61c7442690bc806721a401880031cae204c019404390c203d442b80430116021c35e408b81ea21a4018801d0aee000c72b88130086018c01980a90256022c5d18f34811703d4031812b0c12000c72b89ab133629446e9846a806715dc0018d99142e00ca043c5770006395c409801d10d20d941d683971b3200c4019ce190065010e4348003018e0ebc021808706a6202c06c887310a200a41268b97066a04fc50d90c0810f018c025d0e71bf1010e021887314ed010e025804280fb03645cb8867027e3e3a025c0c7075e3f7a021c577075e00744348003018e021c05486410086012c03e84bd0b1a1de43f48f191c3e123c401404390d2000c72b80f50086181c8738ef715f1021e08a8a7680fb018406a809080f31fac065406380c621a4846406d814226aa031c86914fa439c59280630086000c72b88571299018e434888d14f9010e434802906a500e684884ff0da500ce0018e5709060bdc61a8de71c862f9a001c86b000612aa00bcaff0b622bea006c1bd2015000e53b80330d4e005c78880030072218407a8fe510d2003459a8043152e1c044208ab3161e04545e04043801a2c3c006888d14f221a45a6400d90d2005c01980390006120c006888d00861bfc26e88570aee11046df836116a5010e006888d10d213fc589400d90d200cc01c8479001a218407a80170d4e3f94788800310562c4c821811509fd003636e803909ba00cc37f8869002e003469186a708f23c4400184830aee2eac2208c751b7e26b44b18aa0807701b40dc403990d2005c0068b650066218407a87591672000c24180c711362d4442b857708823f4472e85bd0256100c540810b157500ce3ff807d0426000c241844108f2005c7888079135a26ac4d988e511de258c4cd8887007229dc019803b05de324c1b38bfb046e181419f403b802e3f940018483088200340638abb156621a455b87cf1b0a2a2c6de87ad108d00ce001801700723f940068a7710e601141198869008611e40018079135a258c006803914ee005c7f2886901be21cc01982e1167100ce4b1800d10d2000c00b80df10e620d401d85b9170600ca021c7a5162500ee4b187070e46037a01cc479007201e2019c00d0006005c181887300c6010c119813d006616f427d803b19aa2a0203cc00d0006005c788834710d200c201dcb5d10e62a0a01cca771356266c6ad84051a26054c1f78605002e3c445d38899135a258c0018483088200e401d406381b61e1c22f405f8f0a2a5a01dc835001a005c78883c117022aec55e8ab313821a1c6298355155e147426e81a704e2262a01cc3031db200e47c9838f0d32025c06d845e80732cdc53f8869106d0036006801d00721d5c01d8a770e26031c0018dd509921a4c43d8e3d0aba08aa01dc039002e3f941094039807200ec00e800d14ee160c045403b94ee00e4389800d003a000c43586c9099204ac43080f510ae00a43498869018e38f42ae820301c208ac5a2887b17ca1eec6f084d1010601fc07e803b16b205540af83e8807700c400b8f1100760ea201cc0390256000c53b800d003a21a4435800b0b06120c42b857710c203d438b8017018e06a402f869d01ca40fc53880310b420bb43028113084a40ec215899f15222c14556870d12b21f4202fc003001a21ac53b800b018e005c38b88570b0639ac02f8011027628c46ef405f810a07143f5869d02763afa01cc86b0006007401c8717001a031c1db4039802e3c4400e886101ea00e441289991812176438b8869001a000c24180c71d0e215c2bb89c3084a017c57f8aad0c86233c17787310891017e2208c8113c22adc2c58a9a8073176443080f50e2e21a400e800d0006120c0638a130c12278455b8a9b05de07741b480391d0e215c57f8577088211ba01cc5d910d2218407a8a13003a182455b800d15360774001848305de005c7888ce10ded0076430801d01e900364ca8eb910d21c6c53b8017018e00342c1800b00be3d4c3498f6d14e22e9412a400d9cde00e46138003090639bc43080f5002e3c440958fe50752018c10189991812267c006871b018e1ffc17780790af21f8433e86f10f1a20fc03ec85721a501e600b8f110006120c43080f502563f941778b35181e2bec727901f1fa2215c2e64063802e3c4407a812b1fca0ea400688570077267c4778003026e005c78884830aee171406082ef021d00e60958a771cde000c241871b002e031c3498c8510ae14542bb80390406424409b87a50f9e0bbc390843480731a4c8038de30f761b9a00bc8691bf6000c01c80630f1a01e42b78583025604fc4b7809302b2046c043801710c621443bc85771b463e1440b892f09de3aec4d54017810e00e403c813f0126160c4b781590236) (ReplayFast.packedGroup 6 0x26ac48d85e50236337a1eec2bb04990dae32583d706d63c9a1edc64b08063bac1eb836b86d626621eac605076e0264021875705d618cc09a80df01a20f54043862d02260f4c1ebc64b19b50f563c683c700060f4e42e90d2878f1fec3c4914d20310c16182830700cd0eee2d980ca87731144068425d9c4238b2129c44d04f506160c280ca83c702742cd41ad81a206162d980d48133035404c811d819616cc068409980861d5c1da81ad01321a4c3888b471c6d02660d683b7076a010c3ab809905da057408e81f703de41847c9838e823b0de40858c15082e106431884cb1b3614b40c2409981ea02dc34381ad0eae010c07283b5076e219406f875f0ec2002c07c80d518e20ee42ba83f308760eec38f853f03ea0e5c0c1839d0182011404581e301320474101825305ca019c0a080d10fe21a247cc411d88761a1c69688ed11e223ec4b283c9078e1cb412e86e309b6136408e43bb81ca10ec05b80fd0682047c383820b11da2ef447d8490877302dc07c80d501ca0de407e83410e0e082c42e80b701ca03d4869811500062ef20f1c43b0356083412f807b078e18e447e836511de34b20d6c0f500860ed41db886501be03e4063811302c206b436e90d2835b039417787610d4e31c43ab8441061a0adc237828d039e06b44778e37016e1f5c423814b03c6230434543b790de010a1dac04310ca04d21d9c169065214ac82b43af8e2a1a4c3d5821f05be1bcc3ea81870d890eb638f839c87530b9480d43a38e0e03521cec6991a510e5e34b84c90d890de638f83788717172479c437983ea31a427386cc86e304ec095436f872236ac7a2859c86db13bc198436b922e1caa1b4c081001a084a08ec2990239073607a80b7000607346274367816e000c4ae80d4821f031c1b2810f020a03c407e4361810e0d7e3168d7086af138c80c40798d3e1a74180839506a234d403c43538d0e0aac3c943498d0e1e4460143458ae63b747904341971e03941b780fc80f31a4c03c433b8ff61a7c1138fd481571a84055404990220122000c2f3000100561e5801480c301843ba43358bb21442095c60102550cc62fd812a865317f4095413b827604aa098c13102550c96313812a864318ac0954133826604aa09cc13902550c4e281812a8623196c095430f8cae04aa183c62502550c16310812a85d7187c09542e78a1a04aa171c50f02550b86283812a85970b8c09542a58b0604aa151c821001635b2142c821001620a213ec8210016324a139c80f0d5502ae2c280aa84e311042fc400180021be2134c6931c79099e4af833a84b30db41924177902e05da12bc01b10f5093640a87728477205c33b4237902e0c12119c37d1be108ae7bc80de8453204c86e42198e3e3ff200fc023003d034e069835e842f148c12b4213884208ea103c8171eb907660328f288393116c2f941bf8fca06fa0e3c30920f907163fd9036837b206c27a41b98df63e8a0d7c69b1d8d06a636e8384833b27fc07a41999c2a037a0c8cd9d21a5061e25190b88303369407e417f955603c20bec5ff025505a6301812a81e31c6411087fb20da371c62484af0fd603c20b3cac101be0dfc5844165903220f2002ca37000a26aa001c0031cfd05860018b8482bf000c25640dd800603720aec0030509056e001877a82ab000c704413d800633ba09bc0031acd04d60018f50825f000c2b2411f800625c208cc003042d045600184c68227000c13e410f80062e4a03bc00300ed042e0018f5e8213000c6664107800638fa082c0031bb504060018e7a81fb000c55140fb80062d5207cc003160d03d60018b6c81d3000c1dd40e780060ee2072c00315b1038e001887081bf000c5b940d580062c6a068c0031679032e0018b2c818f000c55f40c180062a1205cc0030ff902de0018b66816b000c5af40b1827e01ec7d0838e815f000c5b98af316c21ca455240ad85961bba054c579203d02967dc8d5115d1025e00191f516cd02460018b8715b1022e001837915b240a45834087800632b203ec0030ba901b60018b7316da2d7c13e911280c7000c5b98b6d17b22d7a025c697094e1b2a021c0031711002e00586dd219900ce12a8198802b1d3c083874c8017000c005812b10224492005c6dd0a8a002c09c801504aa04ec13a86a300661d546a283cb179e143418e863d08e900ce36e8545001604e47b340158dba151400581390266143c2c480150bf63d9c35082191369005636e8545001604cc2f88d770211002e36e85450016143c2c480430c02203486983211836143c00a400b80061b742a2825500160fac1e8826d05c602d44c0400b8dba002c40683848017000c00586dd0a8a09545b9807d161200cc1c5837f06e62a1c5608adb00c601b41718f9480671b7403e800b0a8a012c20b8c150832141c1bb803280fb002c36e854508263dc42838be1006700cc3f9406d80061b742a2800b00c62dcc1a891a480c72f84049850d0c79012e00586dd0a8a0954025800316e643dc70585ba8097000c5608b7307de1f6405d816320262efc6da83d30e9e1a6c34a8f7f16d1002e36e854504aa012c28687450e921cf41f691090022002c00186dd083e203488a404b8dba151402586030bfe0b8c13a83bd0cd20f42025c0030dba151412a804b0f1a18fc18387f30c0a19cc24483e707de2e346b3404b84da))))) (q (q (q (ReplayFast.packedGroup 6 0xa941cb839d02510586021886f02c102a605480d0835f004463081ae835b255c4cd822c82bf057c72e418f97c60b2a08dc86f01f502fe173874c81670c14165809985ce0c3c1984095826604aa006c7570086025408d800d076a02640d680cb07a6034405b80d50c7e03d43438003044a26b44b1845119aa03f437d839d072e04d204cc11b01ea1d5c0218099076e025400683b510ca037c3af8761001602dc07c885d21a6000c05f80fd037615d418480b3031e032a059c57501a2035426e87071b7e02cc21c80870b42168c7c984cb01ae093c066418f81fa434c06880df0ebe1d8400580b70d0e31c40e1818e838f1a6481141c392ca258c4d78f3b071506ee06880b70d0e33b40cfc9ad12c6063a05fd0d30eae034406f80f901aa13740cf85750e3e034406f839d0376044c0e18397017e032c0c38330838703440948187026a032a0ddc71f073a3b243488c230d2e032c1f781870251067e38f8ced135a26ac4b180a11316031c1018ec9145231ac1ce8432831f114406a41878c160f5a09ad09f010d04a609d8328816715d43438c710db636fc4b0896512c6110c2228899135e3cec7aa838b052a0cc419480cb11aa13bc0ac873b04c206ac09d8313178a1b5a025cf8f010d007e2e080c0801b010c432813501ea1d5c021886501be1d7c3b0811b013221748698003076e00340cf804a801b1d5c1db80430132217407a886501be1d7c3b0811b21a6000c3f480b70d0e03e4059800d0d8e1c7c06a80fd003e0a94067c0d11eaa32f4228401f81aa14f463880cb030e0e2a006c757008602641db811b01ea219406f87610ebe02cc042885d21a6000c40a856f016e03e4006801f027e0b2c065860b01a20f6c09e83d70c963d5406383ef13563c9448d8cd0803f073c42e90d3102a1a1c07c8c71035607a40f780fd018e044c08282d5003e032c15280d501a20d644b18450803f14f43438c71071623944b183230db6007c26f80d08167217443280df21a6000c07a88150fd202dc37d86c5094e033c059839d031d033e3f486fb0d8e021442e90d30fda1f9405b80f90252033c0dd80d1048e31a409f82cb06ba031c06584391e1d04a63f486fb0d8e217486987ed0fca03e41b18439107626ac4cd8129031f0e8c07e41298fd231a40f480c7027e0b2c78f80ca80971d5c021809910ba434c3f687e50fd2046c05b80f50252012a0c6c2c1059e17d2094c63f0022063c0c6835d06c6080c86886fb0d8e091c067404b8236010c04c885d21a6000c07a88150fda1f9405b8687012a0edc07c8c710eae219406f87610ebe067c0088201038e1bec3e6871f01aa03f409485750386031c16a804b21620fb41b1813904061bac1ac41c38fda1f943f48f970426012e006804b0446070c5ef42238fda1f947ad867a8427084c19585b6838f037c42e90d30fda1f943f480f50d0e1b1c00681c70aea0da485882a107c20f8a0e3c1c701f1080642e90d301f204bc100419f90ca037c42e90d3016e1a1c07c819f08c208062ba81c7825203520cfc86501be21748698815016e1a1c07c8c7101aa04a42ba80d109ba071c37d819f0db5071e43287ed0fca1fa4363820105920b3419381c684031fa436284a710ca0afc2b587d3040204fc1378222857f1fa436387ed0fca1f5414e82df057a0afc819832787da0d6c1938ecc833f25944b189af1eaa3cec152838b019504a63f4812919d9061e4b183dc825326b44d580a112c6031c63483b901f9046e3ab836b026a0f7c094806503da046c09f8789094e080208dc36b026a1d5c04c811b0d2610443c4411b86d604d41ef86930e221d5c0218099076e0fa404180df0ff640643d390d3030e032c0cf811b0621067e3ab804301320edc04a836b026a1c441ef869307d204a46d081f301be0f54040800d01061e246908187019603f40638105039e071c19887b70ae9061e34987fb072e144a094c3df0eae010c04c83b706d604d4349871107d20f5404a8789030e32142e980670822067c6578128830f1d5c1b58135008602641db86930e220f7c1f483c70f4e1e241f590d30ff6025420987ed082a1bb47ad8187076219ea20ac0cb0eae010c04c83b706d604d4349871107be0fa404180df195e046c16544138eae02641b581350d261c441ef87890ff610445cc86f519063a62208c7fb0946144a1f5c757008602641db836b026a0f7c3e183c682530e5c09443c78d261c441f48083078d0fa65558f43038a00442b488bd0fa90f7e1b58ea90269046e08d80d087ab0dac09a875707aa38da0c3c7fb030e1bb42b6836287ab0dac09a8099076e1d5c15083d507be1e221eac75701320edc1b5813501a20a841ea80cb01be020c040800d07c6320c0f786dd0596434c08dc60b02350f8e0418431086e0c240978c0c87c30c9c1ae43df8e221a4c3fd8aab1e8640640e2914d09c63ab21eac7110d261fec1cb85d30a250dae4328042812b010c04a86331a390256021836b0ad20edc04c8757026a0f5404287a90d261c4413c87d5053a02521eac04301320edc36e813521a6000c1ea43dd99aa03421eac0df21a60f5468e438b933e26b41c543d58c0a03e417580d11eaa26ac4cd8eeb010e18b4063411b81ea206c06583b701f2026408d80de86d70f5468e411b8ae231c43258ef70aea04bc1ed80c706d60fbc20387f107ba) (ReplayFast.packedGroup 6 0x42e78b0f13a22bdc04385790c96100c0a590311cba2b8421c844101220e7c65c414b9fca1aa459086230121009620d80010b9e26244418283171a0dac4cd80250e12274457b814508062c8479140258cd6238c4cd895707aa163c012827302962c845828fe517a5052e0a285bf07b5051657b877d159104264c385790c96339c2c840018002260a003c99f1106108c400400186d6002c2e783d5000e2ddc553819103ba00046598cf906661f74302809f896a12cc1c1400186d62ddc5538e471312266c4ab88e303ba000400cc88f16150006005836b16ee2a9c723898912ae1f445b8869b0f3e1d5c3a684ef133638c475889f91ad607ac46f898f110a07742c7847904822c7c0058e471312255c4cd8e311d6235ac0fe88b703ca246c47183cd03ba3cdc020836900020e0c18d857d10463bfa003c5cf07aa027c00c8423000d00b6103824d0b26110c5e340078d9e163c249800b19f2183c400898912ae3d94306899b1d62079448f81eb11be23240d381b1174e261c5d68c09131e221448d88e303ba32cc00382ad0fb616547b58c57052a02743268f0319fd00661b5809f0b9e0f542c789f503322a94403822b10020ccc3ed87dd1afa1a043428683131212d41c1895711c6246c761814f005a0064584847d03ca247c8908d0080330dac05d81991002261c604898911f62a9423c8019021100b6005836b0a42146c20a401986d6002c0cc8801130e2eb4604898f110a2a9436783d504fe0fd47f7802d15e6080c00c813f1e122d5c32181d115b63dac650859082130dac005814f13ea07ac0d388d9120e0a5c207809d187a0f3c41d82b504c5027e2e783d50b1e085404f842300161d8c3b286cf100226244c389931106255c4cd88e31236028460488871ad600940f581b1034e237c45d88b10212100c146827d040e110c30482950c9a33fc2a481451fce066c73081250bd615e454b41458016077465b831b047e1f7c2f5410980161d943b188011312266c6b581e5123e07ac46f88c9130e2eb4604898f110a238c4ab8a91000e0964102409f86d6002c10a85cf07aa163c4fa8199154a201c5848801015e26244c789871322264c1e0895711c6246c4428c09129e221c1038145021209bc04f81970826190c10e410986d62c247d781091551051600580550a46149428f86b31f1a1f6c34286831dfe17a445a809d053104261b587fb16122a940cc875704fe1d747d78f41005a2dbc21c820300321a6c3cf89db1f16042204fc36b001620044c38c09040e264c44389891236238c4ab89f5047a09bc2008f61196e0c6c359809f028a052c3ef82f3063a12042f2849b088619343fc426f86d6002c10389f50c5e069c2c98df5049908f61b589f5082609ba10ac5cf0d9e0f542c784790846200410a8989131e261c4ab88e3110a30245d6802508360f74249820580161d944008989133635ac3b181eb11be0b6c0f2891f119206c43ac8987175a30244c7888511c6255c0ee8007047a34dc7b5820510460a542be864d0b210856005833708f2173c36783d50b1e20044c4898f130e255c4cd88e3110a3024012841b1ad61d943b181eb03ca232446f891f0926001e0ee82ad05b608f410a800700021a146cf84c10d65106e1b59122882b39442f1441382a2054c191426f84de18720fdc00b0e6e1cd40d984f703f63bb2208c0cd0b51087615d85d104390e660a986b1134e0a3c23242e98016389a11cc00b047105fe1cc82e9008a08840bf845d1f9900ce3cf80328817185c25f40c58016102c30c80c51b61102620481df007d0fae005879b0f910f8e0058eab14aa266c75889530142246c3258d6b1e66069c392857f052e127c81a43e18016102c4218151177d08b60998d7704590f7e1b59184874b0dac07290d301be31c408a858b01f103c61cf822102fe03c47e6878d07490f7600582590cea2a321edcafb0efa2b32174c2e90e323222005c36b00150f566b88d1c87a7409c06a43c795d62b8c43a8ae0804f192c5874025804e008c0128f8d1381083608a8d06809b0e2402641d5902e30245d683b91a7a30dc1038e251be60cf4143820d0db21b5436881d504cd0ee66048bad040e19821dac13906220ca21d8c37315b90e8e27b815a873b066c7ed439b890a3f64240438b86e634b2185c30b002109de188801080bb19ac13b805d16f22152094c2cb02510dfe46981a686d30bcc3614009855600221aecdff17c10d6e40a857f0f2a1cd21acc2e1025608b611681391ecd086e38c821b0de50c9e2d38bfd0255058e1bf83f682b30a940b18159064e169a1a0cb0b15122b7457a8bf916810cce63186b6864f04ac7118328863b1f643ef85e8862716a42d184a71ead0b7e5008ebd06650b5607d85b901a90aa61548066859f0dcc8c642cd8682196407c42c98006257405b42c19b0e2e9c5bb42bf854a3084198426f83fa251207bc01b04aa114c3fd822706b60d8c1cd80f684c31ce439b879509f1093e1708752848f23ec706860d0b02177c0f2829904be0f3a116c133042632ec09d42239ed21d32109c2e30d421d32100c69f19f506be05f82e120b604ac1988189035d07a6173831c83771a4c0dd818f18160cc2059c2e700c23e1405940339e9a1a6c1e5874d05ce0b8c170831d00223dc401940bf8d361ec405f41c38e9a3a4417080668377)) (q (ReplayFast.packedGroup 6 0x4b217ec00b05f90f260058cf88737002c7784385801631621c1c00b1ff50826005820886e30dac480435980163892125c00b04950d1e00584cc8667002c69d431f80161c3a18ec00b10810c6e00586e0827b0dac09e413786d604da18cc00b10850aee00582ba85cf0dac85642db86d6404a133c00b04cd0b660058d3c8583002c62942bf80160d1a15cc00b19810ad60058d568233002c08c424980160922156c00b12f5070600581c085330dac86b429786d6452a03bc36b00ed0a3e00591d685130dac8c8428186d6286a13fc00b0b3109ee0058efe84ef002c80f426f801615fa131c00b1f9109660058f00849b002c79d424180163ada11fc00b174d08f60058d08846b002c61b423180161f82115c00b127508760058a34842b002c238421180163592102c00b18e907f6005883883d3002c41d41d1801617920e1c00b0bc506ce00585e88337002c1e4419986d62dba0cbc00b1079038e1b580e283230dac56d40df86d6037a0bdc36b161105e61b58a8682ef0dac5b4417586d62dda0b7c36b163905b61b5843682af0dac5b04151801620920a6c00b0e6d052e00587348287002c413412986d62bca081c00b044a43444d581b309d103b63b2831880e70a94175833080e3033444b40538016266c13e8bd30a4a261c4c98c09110e3cec69d8e25052a09ec49e88b90ece014c7ed85c303350006000898280af0a94116803103d204aa018c019045a3dc424b83e704da095403382e3064204aa00cc3250ede0d62000cb8d0dba0dac005841b003219ac00083d50b1e21bc03886fd0cfe20044c489571336238c600809f00ae2b0c58580a105822e9c13e8af50ec6181403982a5045a11941da83291abe3d9c1878add00620042039c00b0dfa20044c4899b174e1d8c33f8957013e08d46b5804903ca23240398b40817f3d9c018407380161bf4400898f12ca262433f85791d5624ec177836909be34cc15c821080af002c37e8801130e30244c482350cd6163c02b82a505d601cc55680a104e62b7c58283b5045a0ca4095863f061e0b8c41e801104aa08c2039c00b0dfa20044c38c09131e25941f5898912a619fc4ab899b013e264c443807302de11144bd8891073501ce00586fd0cfe31641f5823900ea101c46f814d1085015e00586fd1002261c604898f12ca19fc62c83eb1312254c4ab899b013e24d40198aad00ae2bea038c86f083600045b580730016000455d8b03080627a433583d50b1e266c0508c9b1d622f4c7758aed16ca1d5c3b1860500e20a9423283b5045a0d640a081511ece0ca40e18067056e0c3c3f58ecb207a2b52038c00115762c0c4f483d50b1e2ce4005899b1d622f4c3b18d6b03fa22a445b804912f207940d888e308063d8464d80a11236192c2bc893b05ea0da403886ad0646170c06440718016200467f898700e23024092817709e617aa04fc00b0eca209c14786b08137002c37e8801130e30244c789651312026c1fe90e48137002c4cd83fb0dfa19fc62c89530e4a130c79e407393123fdc40040198b9e106c000907307aa3fb44c489571336238c0398aa703ba21bc00c40738836173c0008fed1312266c83989571802264c4438987126a30244c7896507aa21bc039800b0cfe31641f5809b0016266c7588a97152234ec775872504f63c2c0ab409b91c6266c4ab81dd1d2a223c25a809b15f501ce5818a9f00e63baa04dc05705d60a942d04057801619fc2bc893b05ea0f8a019c00b1002261c6048237034e101c87240238016069c27888d32055000636e8000800f0dac59f40018352260c00382830002015c5c6871907aa0a942e782eb00460ed4555800f01361a6c0198d77012a0b9c0568dff0022310c6d3409b9fca002c048808705de03fc1fb8403174e342c783899f1332026c4778c0900161104639883b186e05e42d580ec801f0a9417583b51556003a011c66b0e320f542e78477013e2c843cf8d99004618fc188830f1cba186c008409f80163f94413899f133226944418c09110e20043848ae115ee47a458c8ce508ce33b48448c370f2e040c0a1405780ae027a057d04b1b1d027e1b58df680af0dac2e780010506001c11a805707aa0a9417583b515562c7438488011312261c6048bad06d6002c58486cf167e003c04f8d3b15b62aa434082590b31015e1b5800b161227d4579919105e20fc40b68ced16f230dc0ba817b05d21204157876911b60b64029805705123a4c140409f86d6002c5848b3f017e003e38c87fb1e8641b4100869d1bfe0dc2003c36b00160a0c00085cf07aa003c5b08b01013e001c5d3409f86d6038c1b58b611fca1d5c54e82eb0066108c1e68aea801f0004141800f1719008e17582be801f19ac2e783d50b1e003c01184230016200467c898912ae266c7b28bd31d62209c5488e31005d008e00583d505d619ac152858f0eae3f943b287630d361e7c019821308ee027c66584231086325c1f0802308c9027e3fd8512801f0dac1ea82eb0b9e06645528807001e08ac19987dd013d003e1b58b090b9e02bc1ea82eb0eae00cc00740bf95b62aa41778c73234614ea019c79f017e084c7a683cb04ee04a2007c36b100e0664400898912ae2c7479b8b0911c627d41ea8d7d16de1acc3ad84b50b5202ec18f82f5001d00963ab80331fc900064c183850506009440087090836) (q (ReplayFast.packedGroup 6 0x1f9c163413b86520cc409990008273087c70240eb8e221a4c2b4830f01d60ca46428133053a019a091c7110d2602cc0918081062204e407683b502d20c1c12e40ed831e03b2091c0b30e222aac06980850022048c0708307060a3144097c2dd0cf21f52091c7e51d5e0b2a070caab0d261c4400881c501a621bc07580f1026602540568dff0fce1bcc62180e107d903c6388869318a217d40c682c305ba0af43f3816d07c902163888693010a15a418780ed01d60a7418240ed8d261f9416581bf044e37f2075c69306520cc4099825c81a72aac388818f01a6004410f83af03fe31446ff83070129034e3888569061e034c1d4830481a71c440dd832902663142064c04300a600040438d710167321415282eb014e168c71b8d5301ae428a049c3090d2a1dac11680b30d7204bc0088ecb01260c1416583b48157266c44c8151029618141b6405380a634740298d7080fb2b7c576804d151d014e0218001076e014c06f80c721a602dc06a80f9022601f405d80d101ea003400184dd0d0e050c4cf8999134a23944b18c09110e262c22882e903d2093415581b50882044203ec0df01f2031c63882eb054a15d4178843f1c52048a029d117076e010c000807d015602244c78965017603240298abb15662abc462854b157903260bb816f000e0a5c2a5819880a702ec05582eb054a014c04340bf8e0a1c0c5494053811219ac35380a71aa61a64707808f1f0e07b437d841d0406263c4b2898907ee025c6518053167502ee17582a5076a01b434a876b1ece02e410990a481570bac055407d876e010c000866b0d4e02ec04485cf083601f4393898901422b7c576805315c902ee175800101570a94054c087011b029c1d68d528113200402fc05f012e16fc1df407d9312263c050896515da2b8457284e50a962bba031c7f1034e18340a8401b8ff604e40ed801b0765003e2a989b71c690026190832500cd0006000885d00f9000603180090df60004869807d018e02d406f83d501a6044c044800f0155022663880df016a434c07c813b0aea039408a82ef01760a3400681550462342c72e85ad01a1003e0008c7101be02d406380d301f2044c09d857500fa2c84007800d01a208fc32589991cba302421c81fd0f1a0232031c0090002022201fc60501510026069800101be044c07c90d300fa19ac06380b518e20f542c7813b0aea018c367803f01ca04541d282ef061a0adc14680fd08de2564477871903ae0b1405d800d01ea055435782730c46243c24e8008817731c406f82b701760c34101869b0f3e1a3474887e51d3900fe031800118e2037c05a80c721a6034c07c8113027615d403e83d5061200fc07e831d0eae003434d879f0e9a3a4400a8bfd20c216a405d82db196e10e41d0403f80020f5403e80d318e2037c05a80c721a603e4089813b0aea018c068866b0b1e2c8400680f502aa08fc01f8273133e26844cc81d7121e26ac472896d122e0ba407880c120ca003c32585791e663d5415d879507460d6a007c00f07a9018e00080d301f2434c06380b501be31c405b867f01a2018c072811505de09c4146857b11de258c27080ea80c7000486980d318e2037c05a80c701f2044c09d806301a202dc33f857500fa0f542c7806d0c9615e40a080bf01fa077418e820913521d8c0b5860f01da079411d88a7135a26cc47289630462221c65b84e105ea03241198294828315d486980df0c0a418414281370ee209b44cf89990f1a1e643cd87510462302448b84ef05ea09bc0cb40bf810e0f5403e800118e2037c05a80c701f2044c09d857500c601b405b867f01aa01c43ab8d77047e10240a083b9133d01c61cf830907aa01c423180f30342373467582db031200543e1867a80e33d9c05f83cb002201c43a6817117fa3762038c6a100e105c6748870a82d70a141a3899f13320bcc17a88e51ede245c18f832281bb1a8419a406d854a0bac0b54063800202dc06f811301f201f433580c7016a31c41ea858f001a03d4001806d081200fc1398bdb00c6075c487896113560d4c06e416b876a08b404c830a82770bc4050843f121e26ac0b28f0d03d211bc1748769055e07740ef8f0a81ef25841b340d390de01f2057c64f02c901f6000807c811b0c243fd86fb1892088483682010d3a02341b180d3015d03762a38224815703f438680d4811302d405b86ff01a9015e05a80c701be0f5406886cf004a00c407a82a702aa31c406e89510546069c02b89ad135625647d481d7062e1a24115405781be02d44a880c707aa03443678025006203d41538c710546069c4928d5101ba0fbc0aa808903fa074421c817101ca05ac0bf83090f7e03dc07e83e502761f4412d849912aa2f3413040318e4e015c4cc8c09032e0ad421c813f006218242bc8172804b037c3ab800d004a1a6c3cf86090af23a4400a874d09de070c48d89191356268c0cb828508720fbc1f380ab04a9001686980c701be00144a6817f01c9015e6898d510c0a015a0e8c21102e207f40f4864704a505ce48b859102e607421dcc95909761ac435781e503ae12dc2be83690461002e00583b8835b002c0d642478016091a130c00b04c102a600580a886d7002c6b5434580160d120b3c36b02cd01b61b5806c80c70dac03140478016011a1bbc36b06ed0f3600586c081bb0dac06e412d8016) (ReplayFast.packedGroup 6 0xa946d5859d064a0dba007c001074e0cba002c283000a05dc094817502ae05ec37e8801130e30245bc8ced001e18fc14c878d052e0f7c02dc001054a0bac03982e305c2477c2d187711d7a28f403d4005a22e0a0c0028b5b16022bac4f291991fee014e40082291312261c4c98061133630244438fb91e7200ee7d780138a4a1e02002c283000a27a45768b0320b22ce47fb83f3100208a401d8989130e018408b899b18120fec7dc8f330ec61192002c2830cfe1bf44008989131e261c4c989571336259460488871802027c52a838500b6346404d801300ba001411c805300c22be202dc00105061bf44008987181219fc4c78965070a29544c489571336027c6008993110e016c04d8013054a0174002823907fa0c643028f8f185e018621f82ac80bb2bec59a83f3087e0ba402e405b80020a0c37e8801130e302433f898f12ca29544c489571336027c600895315ca2b7c199803304720a9420383190c0a3e3c877402f805e050a02bc86f1bf5014e30c83fd050900ee1f98801045226244c38993055a185c4cd8c09110e0fec5bc8ced05d221e423f4037800207c40f39061055100c618a80008053183430781a70242234c14740258c7e02aa00dc44b015d00461da809900210016329844b02c90006000816100521b3c00281670036031c07c810f020a0df43c6879f0f4e2aac07e8107018200348698fcd08c640e42ba400590de00a4367800102c200145c6816701f2044c08780c706f60df43cf87a7155603f408380c1001a434c7e6843902bd001642f8b8d000200a40b0817f0302031c1c080c10ff60d940028711004a15d418481c918620cec3d4835706a100965c68001005205840bf80c700b6434a002cb8d21a60004014816102fe06040638381018203ec06f87fb0d9e0d941ea80b5020207740028575039201a461880d10f52089c1a880250d3a138c01886ef01ea1bec7d48b9f00ad00a636e80870036034486980c701be010c00083b7020a03e408980fd005203541dd803701260a94175808c806f1c7c3b58695072e0eb4363813f019a07cc74e40298036031c06880b721a631c406f80430cd60f5405a858f01aa1bfc01480f5059209cc4b04029803602dc068800102c2010c06383b7020a03f41ea80d509ba02d437f867f01be044c07c90d3066e00a42ba806d0af2192c0a0823d00e21d5c5e981ad1cba267c4b08443088a09040888c4a805319fc21f82f1014200ec68a89610c7e194c32882eb00e613ac5fe82e30356104200dc5cf0086000443781628027266c6488d630471000636e800107a9003e1448f33000d000600d83b70002003c02180370052039c04380530342004a029cc850e221a4c5558f91034631440338f87053a04fc33c8d52806f00040078c850e221a4c0218519043218d4054401b8002003c00ac043076e021c38885d30ff61a4c05383971c6e095c1a883e9019a0684675401381021c440148013168a06fc13480a7011e0e5c7c380ee80271c443498be500261c443498e3700a64112007c00f0086000400d803701be031c86980b7076e03e408980930d2a1dac068864b0af20054065860b030e3c7c3c689990e9a245c27781c2802b31c407c80df018e434c068857904e20394325876b012a021c231808306121a5406f8113034203cc67580d705b6062400a85c70f1a019c09b80610c0a3e4c19a40958d2a1dac35c80951ece004483083cb0e9a04fc2858134812702dc63880df01ea00340018687047e26844cc896d18120b040de814b040e089479c82b309ee176c14383690bc102263438989130e266c44c8c091a26052c2ed8224806f003c0218001076e106c2e78d71222e025c1fb866b010e03fc01b80ad011100de1fb84030cd603fc05688010e062c3c32580b3012602341cf803681671814318863507ae086434a8b7e806f1f9409f83ad006e1d5c21c8e5c815b100c4c489871326266c4718c09110e0dac13e823f0cda081c1ac82370c1a22e41ce81a6812b1a547b38e9081272744564844108060514441833f061a200430286d11cb1021601982950a46147c459827b0b35006e007801b01be031c8698575014226ac1db80f9087e3ccc06840538c6a2f92022caed0e062b82013c80107920c644c7898707fa25946048bef0eed006e00780430b9e445c20d83c30142025c4c489ab100221bc1fb8b790e06009a007c0430002014c34987110192037c63880c721a602144378123001e034407c80c106221a3c0728093008a006a042c0530192037c0638575014223b486980850182010c04a80d10f0603943fd8001010626ac1788c710e221a4c43780f9087e33b4237878d039e3a2437740958192037c0638575014226ac48783f905e2434c63880430cd6025430282eb019621bc07c813d018a10fc1748f0d16f2030c84487691f6102560298aab0192037c06380a111da434c00087110d26010c04280c1015a03940e28095002102b63c180d0812b037c06380a111da000438886930ad20c3c068878301ca1fec35f8279015a1bbc113817d09c604c414e81f917c9021606480d500a6000402180b30239003e09187111556011400782eb060e0c140698c51010a04bc00840458e221f9416582a517ba03b2007c045155621bc388869301d6004407081c501d204e4007813b01e204cc04a8159015a)))) (q (q (ReplayFast.packedGroup 6 0xb2c095801105c200d200bc001045a09d41e886a3182a1dbc12740058dba00141418037005a366401d80170cb2022c01e871921fa000403580d90dca3e3c3f385ed1d3a1694302881d09460fbc1ff8a1c802f00dc1418016806f00141418365005a00dc00083010e3208848018f7308e611ec0c58c4300f24122016c005050600b46cc8017008243f40024041800200f401d808b0cb201ac372853f01b217b47c78e9d1fee1694302881d096a0fbc2f78e59033a444c5bd403d82f60dcc0c84017800a0b3c00b403b87622c2a016c283000a00b401bc2d3001641ec2da834f07122a52005c001103e23fc3168371001500ce0358d70805b35c45c68001060201ac043402180020a9406c863903ee00242d14005800a106a00dc711004e32141528067064200ca002c97d1ae200040368283003600143888027190a019c06d803b0042267c4cc888318122004043853f100a00b46cc8f33069a00da010c0010042050c1f780bc80770004002801b190a1c4401380670eae38dc0f7813f006f00043d98b8c8067012c000402da1be2a9a00dc02d084600cc01684230506006c7f288010792262430289571336050c698803b1f722bdc01b8b008077006c1418fe5084620044c4899b028634c44ab83c90c0a2b84575803795ce12d4516402d805a35c2019c283003620040198988805b0004002802d0dbe1c643d387f70a3202c43dc8a1d010e45345ca402d805a35c2019cfe512ae266c0a18d3100660fcc57b8b0115f21a0443a403395d61a041e3402d80020a0c00d8fe5000a00b437d8423006600ec28c8fb9133e2e3404388ef0f6603641d5806b006e3a748b182ed05ca3664048833d0406405a016c06d0506006c7f28801079226244c3860f12ae266c604878b028634c40168fb907ed00b657a8adf005a1014031403b95ee1c24580403395c21c24575401b9ae21b7488b82830dba00cc01e84231002261c39380050d9e0f0c00d80411b3200ea00dc801130e302400d898913360f240849188808318140058086807b000436e8727000a2c8438c81a90a32366401d899907ee021c1e181a51f1d00ee00286cf18122eb47998ae500822b32019cd71000200cc01e84231002261c5d68c09000a1e7c36e82a500762e34175805b1f1e18fc10a8340807b00146b880010f3e0a9401e8d770ee2036c19085a71eae1aec2518e5b03a500f6000879f0d361d343a782131bfe17b410d81d300f6087c7e08e5a806700146b880010f3e00f40198d7701b60c84189403380021a6c019874f0426242c2f6911f01b609ac03d403d80021e7c34d803d0445010617b84470736096413f403b871a0002019c2a50d36019419281ae804f00043498da0804302946a88afe8017000406c881f1f1e16a414084a7099d001e84e8000800b1b7400583df0002002c0ba828302520014010819100ee150c29f829702f20b644d688ef0f06001a010c3610001002e0008071050600140058b6b15ea2c2c1f9802115ba366417b8427154e150c5b88687068a2cc429f90e880432c2c0108b310c1608a437d870501122a9a010c00107e627e43538691154e1c1402682291312263c4c9860d0c1e266c4428965110e3ee43168a89163e010404080210f0206c41a983490529008616b82910489002e0388283000a009c6cc802115da2c0c56a83f305ee00cc594860b1e420d146ac899911f2002c399821c8067000458b85bf0bae2a0429f8a9f008e3a12010c283004e36640388005004200cc02283f3007601844008073133224347908fb914a227545658b2b22fe3ebc30782f71356091c60b403b800200cc1f986a70e4e150c01d804d151a2a5417b8f2103aa2662022c001000a0a0c03880271b3200840198ac500a2150c2728aef008a3eca019c00115be2b1c57c82f70ae6109c60b8a910a862c12010c0010506009c6cc8071000a013c019802100c2200437d807313323ee452887570c0a0e5c0e3838e80430004353854300be2004029898f138a27444de8885004100ce000804f000a01a4019853f21fd01a60008027158a272402782831b3201c4002854300fa2a3c02f8ae1130e109c0ca879d18121f743ef82f905f6099c3cd82070dd1013e0008283004e36640028adf158e0bdc2138a910a7e3a34539402780e20a0c002802715da0ce40008b030d222a7c02f8f4b1671009e0388283000a013c034802701060184400804d0df6022432e8a950c163562044c00103ea28a405185b681070004002828300e2013c034802715c601440fa8a290e3e028c885402795be273458282e7004e1c0c57b40698002013c03880050d22020c0198061017e2002030c43f1312261c4c98061133630244438fb914a223a479c801b17de3ebc2928a2a806701c414189c909ca2bbc03e8a8f131e022438289650ec21d7c6788032807710fc1f98989132601844cd88871e423ee452889d500750146038828313922b8c03e8a8f0c1615cc4c4898711061c1418c83c912623024202840711d2081c1ac803304860a6c29188b703c60492027c001000a1c9c03886a7037220044c48987133630244748083040e0d641288975078601a47dc804f00a21d9a041c28307ed020621e8fac80e730245d682d91e7211b436884e507162b5a038cd7100db00041528b8d05d6012a034c43f00a5017600083910602) (q (ReplayFast.packedGroup 6 0x25b4604814d0706097c1e284d509da09da003c0051a3a0014025805b01a2434c004864b0af200ac1e083b701f202dc05a867f0b1e001c07a800d0006019c1128de50c1e18344d689ab12b2258c4cd8899059226fc024814d0296016446188d9036e13dc490810309821c0401886b4800f001406890d3016a19fc00880fd000e067c7aa40078022001c3c68087002f0104023801720c218c401e806d1d2209b4030807d00ed005e023805f0b5204fc13a86ba800f001402580b521a603f4068804101f6182401c8007002e01443c683ef07ad005e00280fd008202d4023800700a2013401d8376800f001402d80f921a60d9400380e5022a081465e834280230104021806b010d002600280b700560024008800d01a202d406590d300060f4a008c0111bf50026025800500b600ac06883c1076e03e405b80b50cfe434c2c780090182005c07e80190e0226a4104838701ea0034001807900c618fc112802f135a064c4ac839900cd018e02580050006003407a82a5016e19fc05580f6805f089408189ad11b2258c5f98074802f0014025805b0b1e03440158041076e03e405b80b50cfe434c03f866b002203d40068003002e0454106854d06aa26ac28e899b137e00ba00bc0050096005c06a86ff12ba018c4b0407f800a434c01580d10072002600280b5006a011c07d800901aa08b40e64079800a012c02d80b7016a19fc86980f5001a000c03c8445032619242a681530206184c1bf4079800a012c8698003001a03d405b80b50cfe01e40968067133e2684323895912da0a54695814b124e327203cc04b00b6185430981eb0362236414a8647020501de3a8807f01b900ae0438005009601dc07e80430cd615d41db80f9016a434c07f807901a2002c0658a6f0096016c00280d10ae202dc380867f21a6102c07c82090aea01a4393802b027a3bdc52887990ca6267c4d0899904a2046417e892b05fe153c0ad84fd09721282015c0050096016c05b87010cfe434c20580d1041226a430c81b10056194c32882948057016c0258005016e1c0433f90d3081626a430c81a7124a03442b880690e4e2de44d689ab0b2e25644b181191d2a138417f802b09fa0f6203cc04b000a03e405b80fd041210fc1f980e5059a047c47988ed11de1e6447d89110aaa34fa03bc0051a3a00141db80f90aea01a4021808700e7011c041806b00be3a7403c85a50bde0222034c0050096434c00680032071019e002804b21a603d40018cd680b70014638404b800a037a016c04b0102314403b4001805a1c7c000818318a2012c02d40658022038a02ac2a500ba02e404f80950102019c2d34011802200f4020822d04ca0042022c0410d361fec04c835d041d00960128224803301041528019045a014c03983e712160154022834b013900160028086806f011c0348065006e016a034c09120c2024a033c3250642016c01b8066801301a400482a5064d01c62318070813f010415287ee80030de4000409d85be000204dc541000102664ef8000812f150c000409589ce0002049c32b0001024605e8000811f18b4000408d8a7e0002045ce390001022640e8000810b0434000406b80d60002041c6e5000102063c3800080fb207c000407b91fe000203cc5ed000101de4dd800080e73c9400040719f2e0002036cfe1000101a60ec800080c7213400040618396000202fcf8f0001016e269800080ab042c0004053982a0002028ced70001013e3328000809b273c000404b81b60002023c0d9000101161968000806300c40f040418606000201ec417000100ee20c8000806f07dc000402d83ea000200bc3930001001e1ca8000800b25f420d911700020014181802d000e005c01b805e802f00140168017006f2e346b8803380021a4c3888da101b2321460a80bc802f000401b8005060600b400386a7050600ec32c8801131e261c4b28c09002e02e401991cd057e192c227403380020c0c34a822f1b52277a00bc2830cb220044c38bad1812263c4b2801715f2275454a8b0d15962ca401982070ce2082c83c88470fba0bec31440178b96005a01dc00106be00b201bcb8d006a35c2019c2d115f1001e00083ab03ea049c0034017806220044c38c091312246c4cd893111060a0c07f8005078215cc305828b20823c841498017040e098c019823506361e0414d85230a3e166c13d809d1bd100ce40089891336098c4c38c09040e410479082930ae6182c498828b123600141e084430cbe23a40424017806226244cd90411e420a4c2b9860b12620a2c4c38c091236220c00283c1158e2c0c00b83cd0ce223a402a864f052a240c2064011860a0042016c41b1ae20004141802d084600cc32c8801130e30244c4899b12ae2e3400280d900763e3c2d48037027e12d45fe84a71eae3e146a0403b80020c0c3029061025a105c7f0829f04da29047388559016212c41584037800200d406c8283000a3e3c2d48895027e12d45fe84a71eae192c7c2824903823f94573403580020bac1528f8e80672e340168d7100020e5421180050606036447f881f139e073c48582a107de305483085a9112a12d45fe8537077a3f941258940802f00c4149800507822be45818ac70bba15cc33888e9079a053c0a3864f0b3606cc10b829480230004181822d002e0042016cb8d0002001418180328023) (ReplayFast.packedGroup 4 0x16a400684b504950026002804b00b6000c01a83b721a603e405a857507e610fc00480e502ba03443258d1514be3bdc81886810d061a144d5876511f600a2004c3b70015001e002804b0106000c01a807300d6017c006815505da00fa001c3b701c5000636e80051a3a00140078009000e434c05b800101fa004407a80030d0e033c06a4011800a003c00386950ed6035406880110b8200dc0604011800a0b52007c00501a206140028575000e434c05b8013001e03e421f8ced135a26ac4b1899b11f601a400880d0802700142ba8009000e434c001809701fa003c07c843f01a23ccc4d6808711de023c08f400f800a001c068800501aa003c00f400987aa0014025800901a2001c86980b7054a000407e8013003203d4006868701aa11444b08965135e009200cc007001201540324013800a001c004805521a6000c05d80e2801300140048d1c80230014025805b07e61a9c393809701fa035422887dd14a23ee4751819b0292004a004c00901c600d40434009800a006405b801101ea434c001800d0aea002408d4019800a434c0088003000e021407e8575016e0174072815d088e082c15c800506ca0dd401080c08023015c003876b0d2a017415280b9009e026c26482e30116416a004c00500b6012c34380cb0c223f742a689a11332))) (q (ReplayFast.packedGroup 2 0x3e405a90d3000e03f4001803500120f0400580e5022a0b340688a5f135a26ac477899b113241e44df804911b2003c07a800d02aa04b468a860f0c1a0bec0f281a7004607ec0378592801f00240018035076e00043cf801680170014025804700021fec03e807b00e203541f78053039e2aac3868631008a) (q (ReplayFast.packedGroup 1 0x35401690d3000e039452f89ad11de0074060808d1d3a00cc16681bf0fc615d2004c00300360002003c003002a0002001c0870dba0014025805b076e) (ReplayFast.packedGroup 0 0x51a3a010c42e80050006000438880270086034400483b701f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455142 : (runProg 6 (evenMask 217) (s2455142,get4 s2455142 0) p2455142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  intro h44 h56 h58 h59 h100 h107 h120 h122 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455142 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z3946,Z897,Z897⟩,Z1493,(R Z2327 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3328,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4026,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1610 u64 64),(R u57 Z2493 57)⟩,⟨⟨Z528,Z3598,Z528,Z528⟩,⟨(R u121 Z1246 121),Z4095,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1881,Z2651⟩,⟨⟨(R u71 Z720 71),Z3837,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1389,(R u57 Z2083 57),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3158,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z933,Z3964,Z933,Z933⟩,Z1518,Z2357⟩,⟨⟨(R u1 Z377 1),Z3390,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1100 70),Z4043,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1661,(R u121 Z2531 121)⟩,⟨⟨Z590,Z3641,Z590,Z590⟩,⟨(R Z1294 u58 58),(R Z4113 u107 107),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1923 6),Z2688⟩,⟨⟨Z772,Z3877,Z772,Z772⟩,Z1410,(R (R Z2164 u108 108) u122 122),(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z161,(R Z3237 u59 59),Z161,Z161⟩,⟨Z975,Z3984,Z975,Z975⟩,Z1541,Z2383⟩,⟨⟨Z433,Z3491,Z433,Z433⟩,⟨(R u71 Z1144 71),Z4061,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1715,Z2583⟩,⟨⟨Z633,Z3739,Z633,Z633⟩,⟨(R Z1346 u59 59),(R Z4131 u107 107),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1967 7),Z2733⟩,⟨⟨(R u65 Z828 65),Z3907,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1428,(R u44 Z2232 44),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 (R u120 Z3301 120) 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z4005,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1571,Z2424⟩,⟨⟨Z472,Z3563,Z472,Z472⟩,⟨(R u120 Z1198 120),(R Z4078 u100 100),(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1763,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3786,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1373,Z4151,Z1373,Z1373⟩,Z2005,Z2762⟩,⟨⟨Z866,Z3923,Z866,Z866⟩,Z1468,Z2287,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3096 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z3951,Z905,Z905⟩,Z1499,Z2332⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3341,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4031,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1614,(R u57 Z2502 57)⟩,⟨⟨Z554,Z3610,Z554,Z554⟩,⟨(R u121 Z1255 121),Z4100,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1889,Z2661⟩,⟨⟨(R u71 Z727 71),Z3859,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1393,(R u121 Z2107 121),Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3181 u58 58) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z942,Z3968,Z942,Z942⟩,Z1523,Z2361⟩,⟨⟨(R u65 Z396 65),Z3417,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z4048,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1676 65),Z2542⟩,⟨⟨Z607,Z3668,Z607,Z607⟩,⟨Z1307,Z4117,Z1307,Z1307⟩,(R u70 Z1938 70),Z2701⟩,⟨⟨Z789,Z3881,Z789,Z789⟩,Z1414,(R (R Z2169 u108 108) u122 122),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 Z3247 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z981,Z3989,Z981,Z981⟩,Z1549,Z2392⟩,⟨⟨Z443,Z3505,Z443,Z443⟩,⟨(R u71 Z1152 71),(R Z4065 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1727,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3754,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1354,Z4137,Z1354,Z1354⟩,(R u7 Z1974 7),Z2742⟩,⟨⟨(R u65 Z835 65),Z3911,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1451,(R u44 Z2236 44),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 (R u120 Z3307 120) 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1035,Z4013,Z1035,Z1035⟩,Z1576,(R Z2434 u107 107)⟩,⟨⟨Z490,Z3570,Z490,Z490⟩,⟨(R u120 Z1207 120),Z4082,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R (R Z1797 u100 100) u107 107),Z2629⟩,⟨⟨Z682,Z3801,Z682,Z682⟩,⟨Z1377,Z4156,Z1377,Z1377⟩,(R u120 Z2045 120),(R Z2777 u56 56)⟩,⟨⟨Z875,Z3927,Z875,Z875⟩,(R Z1478 u125 125),Z2301,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3111 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,(R Z3955 u100 100),Z919,Z919⟩,Z1508,Z2341⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3376,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),Z4035,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u128 Z1623 128),Z2511⟩,⟨⟨(R Z575 u108 108),Z3616,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1261 121),(R Z4104 u100 100),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1900 u69 69),(R u120 Z2674 120)⟩,⟨⟨Z735,Z3863,Z735,Z735⟩,Z1402,(R u44 Z2118 44),Z2818⟩⟩,⟨⟨⟨Z88,(R u128 Z3200 128),Z88,Z88⟩,⟨Z949,Z3974,Z949,Z949⟩,Z1529,Z2366⟩,⟨⟨(R u65 Z408 65),Z3441,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1122 7),Z4052,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1685 65),(R Z2563 u58 58)⟩,⟨⟨Z613,Z3708,Z613,Z613⟩,⟨(R Z1319 u122 122),Z4122,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1946 70),Z2712⟩,⟨⟨(R u1 Z802 1),Z3885,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1419,(R u44 Z2224 44),Z2844⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u128 Z3291 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z999,Z3994,Z999,Z999⟩,Z1555,Z2399⟩,⟨⟨Z454,Z3515,Z454,Z454⟩,⟨Z1158,Z4069,Z1158,Z1158⟩,(R Z1743 u100 100),Z2601⟩,⟨⟨(R u6 Z651 6),Z3763,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1358,Z4141,Z1358,Z1358⟩,(R u71 Z1988 71),(R Z2750 u125 125)⟩,⟨⟨Z847,(R Z3915 u100 100),Z847,Z847⟩,Z1455,(R u44 Z2240 44),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 Z3313 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,Z4018,Z1043,Z1043⟩,Z1583,(R Z2459 u64 64)⟩,⟨⟨Z503,Z3577,Z503,Z503⟩,⟨(R u57 Z1223 57),Z4087,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1860,Z2642⟩,⟨⟨(R u7 Z695 7),Z3811,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1381,Z4161,Z1381,Z1381⟩,(R u57 Z2067 57),(R u120 Z2783 120)⟩,⟨⟨Z882,Z3933,Z882,Z882⟩,Z1482,Z2306,(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3118 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R Z3959 u107 107),Z926,Z926⟩,Z1513,Z2348⟩,⟨⟨Z368,Z3384,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4039,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1640,(R u121 Z2523 121)⟩,⟨⟨(R Z579 u108 108),Z3623,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1280,(R Z4108 u100 100),Z1280,Z1280⟩,(R u6 Z1909 6),(R u120 Z2680 120)⟩,⟨⟨Z758,Z3873,Z758,Z758⟩,Z1406,(R u44 Z2130 44),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3232 u59 59) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z964,Z3979,Z964,Z964⟩,Z1534,Z2374⟩,⟨⟨Z417,Z3469,Z417,Z417⟩,⟨(R u7 Z1129 7),Z4056,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1701,Z2570⟩,⟨⟨Z622,Z3719,Z622,Z622⟩,⟨Z1333,(R Z4126 u107 107),Z1333,Z1333⟩,(R u70 Z1951 70),Z2725⟩,⟨⟨(R u1 Z811 1),Z3901,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1423,(R u44 Z2228 44),Z2849⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 Z3296 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z3999,Z1003,Z1003⟩,Z1564,Z2411⟩,⟨⟨Z463,Z3524,Z463,Z463⟩,⟨(R Z1186 u56 56),Z4074,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1749,Z2613⟩,⟨⟨(R u70 Z667 70),Z3778,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1369,Z4146,Z1369,Z1369⟩,(R u71 Z2000 71),Z2758⟩,⟨⟨Z856,(R Z3919 u107 107),Z856,Z856⟩,Z1460,Z2276,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3320,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),(R Z4022 u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1587,(R u128 Z2475 128)⟩,⟨⟨(R Z524 u107 107),Z3589,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u57 Z1231 57),Z4091,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1874 u5 5),Z2646⟩,⟨⟨(R u7 Z704 7),Z3824,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1385,(R u57 Z2076 57),Z2787⟩,⟨⟨Z892,Z3937,Z892,Z892⟩,Z1488,Z2317,(R u121 Z3038 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3083 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z3948,Z898,Z898⟩,Z1494,(R Z2328 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3333,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4027,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1611 u64 64),(R u57 Z2496 57)⟩,⟨⟨(R u44 Z540 44),Z3599,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u121 Z1249 121),Z4096,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1883,Z2655⟩,⟨⟨(R u71 Z721 71),Z3839,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1390,(R u121 Z2096 121),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3178,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,Z3965,Z935,Z935⟩,Z1519,Z2358⟩,⟨⟨(R u1 Z379 1),Z3412,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1102 70),Z4045,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1670 65),(R u121 Z2532 121)⟩,⟨⟨Z599,Z3654,Z599,Z599⟩,⟨(R Z1295 u58 58),Z4114,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1924 6),(R u120 Z2691 120)⟩,⟨⟨Z778,Z3878,Z778,Z778⟩,Z1411,(R (R Z2166 u108 108) u122 122),(R u120 Z2835 120)⟩⟩,⟨⟨⟨Z188,(R u128 Z3243 128),Z188,Z188⟩,⟨Z976,Z3985,Z976,Z976⟩,Z1543,Z2385⟩,⟨⟨Z437,Z3495,Z437,Z437⟩,⟨(R u71 Z1146 71),Z4062,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1716,Z2586⟩,⟨⟨(R u6 Z635 6),Z3742,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1347 u59 59),Z4132,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1968 7),Z2736⟩,⟨⟨(R u65 Z830 65),Z3908,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1430,(R u44 Z2233 44),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3303 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z4009,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1572,(R Z2429 u107 107)⟩,⟨⟨Z474,Z3564,Z474,Z474⟩,⟨Z1200,Z4079,Z1200,Z1200⟩,Z1784,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3787,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1374,Z4152,Z1374,Z1374⟩,Z2011,Z2770⟩,⟨⟨Z868,Z3924,Z868,Z868⟩,Z1471,Z2297,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3102 u108 108) u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z3952,Z907,Z907⟩,Z1500,Z2335⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3372,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4032,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u128 Z1617 128),(R u57 Z2503 57)⟩,⟨⟨Z559,Z3613,Z559,Z559⟩,⟨(R u121 Z1257 121),Z4101,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1890,Z2662⟩,⟨⟨(R u71 Z729 71),Z3860,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1394,(R u121 Z2109 121),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3183 u58 58),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z945,Z3969,Z945,Z945⟩,Z1525,Z2362⟩,⟨⟨(R u65 Z399 65),Z3418,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4049,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1679 65),Z2548⟩,⟨⟨Z609,Z3670,Z609,Z609⟩,⟨Z1312,Z4118,Z1312,Z1312⟩,(R u70 Z1940 70),Z2703⟩,⟨⟨Z792,Z3882,Z792,Z792⟩,Z1415,(R u44 Z2177 44),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3256,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z982,(R Z3991 u100 100),Z982,Z982⟩,Z1550,Z2394⟩,⟨⟨Z450,Z3509,Z450,Z450⟩,⟨(R u71 Z1153 71),Z4066,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1736,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3756,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1355,Z4138,Z1355,Z1355⟩,(R u7 Z1976 7),Z2745⟩,⟨⟨(R u65 Z837 65),Z3912,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1452,(R u44 Z2237 44),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 (R u120 Z3308 120) 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1037,Z4015,Z1037,Z1037⟩,Z1579,Z2435⟩,⟨⟨Z493,Z3572,Z493,Z493⟩,⟨Z1210,Z4083,Z1210,Z1210⟩,(R u44 Z1810 44),Z2630⟩,⟨⟨Z686,Z3803,Z686,Z686⟩,⟨Z1378,Z4157,Z1378,Z1378⟩,(R u120 Z2051 120),(R u120 Z2780 120)⟩,⟨⟨Z876,Z3928,Z876,Z876⟩,(R Z1479 u125 125),Z2302,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3112 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,(R Z3956 u100 100),Z921,Z921⟩,Z1509,Z2343⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3378,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),(R Z4036 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u128 Z1626 128),(R u121 Z2516 121)⟩,⟨⟨(R Z576 u108 108),Z3617,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1263,(R Z4105 u100 100),Z1263,Z1263⟩,(R Z1901 u69 69),Z2675⟩,⟨⟨Z745,Z3864,Z745,Z745⟩,Z1403,Z2122,Z2819⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,Z3975,Z950,Z950⟩,Z1530,Z2367⟩,⟨⟨(R u65 Z409 65),Z3443,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1124 7),(R Z4053 u107 107),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1687,(R Z2565 u58 58)⟩,⟨⟨Z616,Z3710,Z616,Z616⟩,⟨(R Z1320 u122 122),(R Z4123 u107 107),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1947 70),Z2713⟩,⟨⟨(R u1 Z804 1),Z3886,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1420,(R u44 Z2225 44),Z2845⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 (R u120 Z3292 120) 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,(R Z3995 u107 107),Z1000,Z1000⟩,Z1561,Z2401⟩,⟨⟨Z457,Z3517,Z457,Z457⟩,⟨Z1163,Z4070,Z1163,Z1163⟩,Z1744,Z2606⟩,⟨⟨(R u6 Z653 6),Z3771,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1366,Z4142,Z1366,Z1366⟩,(R u71 Z1991 71),(R Z2751 u125 125)⟩,⟨⟨Z849,(R Z3916 u100 100),Z849,Z849⟩,Z1456,(R u44 Z2241 44),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3317,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1045,Z4019,Z1045,Z1045⟩,Z1584,(R u128 Z2464 128)⟩,⟨⟨Z506,Z3579,Z506,Z506⟩,⟨(R u57 Z1225 57),Z4088,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1863,Z2643⟩,⟨⟨(R u7 Z700 7),Z3816,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1382,Z4165,Z1382,Z1382⟩,(R u57 Z2070 57),Z2784⟩,⟨⟨Z884,Z3934,Z884,Z884⟩,Z1485,Z2309,(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3122 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,(R Z3960 u107 107),Z928,Z928⟩,Z1514,Z2351⟩,⟨⟨(R u1 Z370 1),Z3385,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z4040,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1647 1),(R u121 Z2525 121)⟩,⟨⟨Z580,Z3627,Z580,Z580⟩,⟨(R Z1291 u58 58),(R Z4110 u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1912 6),Z2682⟩,⟨⟨Z761,Z3874,Z761,Z761⟩,Z1407,(R Z2142 u58 58),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3233 u59 59) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z972,Z3981,Z972,Z972⟩,Z1535,Z2379⟩,⟨⟨Z421,Z3470,Z421,Z421⟩,⟨(R u7 Z1130 7),Z4057,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1705,Z2573⟩,⟨⟨Z625,Z3733,Z625,Z625⟩,⟨Z1336,(R Z4127 u107 107),Z1336,Z1336⟩,Z1952,Z2726⟩,⟨⟨(R u65 Z821 65),Z3904,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1424,(R u44 Z2229 44),(R u128 (R u120 Z2887 120) 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 Z3297 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z4000,Z1004,Z1004⟩,Z1565,Z2412⟩,⟨⟨Z466,Z3545,Z466,Z466⟩,⟨(R Z1187 u56 56),Z4075,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1752,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3780,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1370,Z4147,Z1370,Z1370⟩,(R u71 Z2002 71),Z2759⟩,⟨⟨Z858,(R Z3920 u107 107),Z858,Z858⟩,Z1462,Z2278,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3321,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1055 u69 69),Z4023,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1589,(R Z2483 u108 108)⟩,⟨⟨(R Z525 u107 107),Z3591,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u57 Z1232 57),(R Z4092 u107 107),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1875 u5 5),Z2647⟩,⟨⟨(R u7 Z706 7),Z3830,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1386,(R u57 Z2078 57),Z2788⟩,⟨⟨Z894,Z3938,Z894,Z894⟩,Z1490,(R Z2323 u125 125),(R u121 Z3040 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3085 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z900,Z3949,Z900,Z900⟩,Z1496,Z2329⟩,⟨⟨(R u71 Z313 71),Z3335,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z4029,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1612 u64 64),(R u57 Z2497 57)⟩,⟨⟨(R u44 Z543 44),Z3602,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u121 Z1251 121),Z4097,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1884,Z2656⟩,⟨⟨(R u71 Z723 71),Z3854,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1391,(R u121 Z2098 121),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3179 u58 58) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,Z3966,Z937,Z937⟩,Z1520,Z2359⟩,⟨⟨(R u1 Z383 1),Z3413,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1103 70),Z4046,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1673 65),Z2537⟩,⟨⟨(R Z601 u5 5),Z3661,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1303,Z4115,Z1303,Z1303⟩,(R u6 Z1925 6),(R Z2697 u100 100)⟩,⟨⟨Z784,Z3879,Z784,Z784⟩,Z1412,(R (R Z2167 u108 108) u122 122),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u128 Z3244 128),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z977,Z3986,Z977,Z977⟩,Z1544,Z2388⟩,⟨⟨Z440,Z3498,Z440,Z440⟩,⟨(R u71 Z1148 71),Z4063,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1724,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3746,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1348 u59 59),Z4133,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1971 7),Z2738⟩,⟨⟨(R u65 Z832 65),Z3909,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1439,(R u44 Z2234 44),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 (R u120 Z3304 120) 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z4010,Z1032,Z1032⟩,Z1573,(R Z2431 u107 107)⟩,⟨⟨Z480,Z3566,Z480,Z480⟩,⟨(R u120 Z1202 120),(R Z4080 u107 107),(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R (R Z1794 u100 100) u107 107),Z2625⟩,⟨⟨(R u70 Z677 70),Z3789,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1375,Z4153,Z1375,Z1375⟩,(R Z2034 u56 56),Z2771⟩,⟨⟨Z872,Z3925,Z872,Z872⟩,(R Z1476 u125 125),Z2299,(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3106 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z3953,Z913,Z913⟩,Z1502,Z2337⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3373,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z4033,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u128 Z1620 128),(R u57 Z2505 57)⟩,⟨⟨Z564,Z3614,Z564,Z564⟩,⟨(R u121 Z1258 121),(R Z4102 u100 100),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1892,Z2663⟩,⟨⟨(R u71 Z730 71),Z3861,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1395,(R Z2112 u107 107),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z3970,Z947,Z947⟩,Z1526,Z2363⟩,⟨⟨(R u65 Z403 65),Z3425,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1118 7),Z4050,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1681 65),Z2554⟩,⟨⟨Z610,Z3689,Z610,Z610⟩,⟨(R Z1317 u122 122),Z4120,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1941 70),Z2704⟩,⟨⟨(R u1 Z795 1),Z3883,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1416,Z2183,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3257,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z993,(R Z3992 u100 100),Z993,Z993⟩,Z1552,Z2396⟩,⟨⟨Z451,Z3510,Z451,Z451⟩,⟨(R u71 Z1155 71),(R Z4067 u107 107),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1741 u100 100),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3757,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1356,Z4139,Z1356,Z1356⟩,(R u7 Z1977 7),(R Z2747 u125 125)⟩,⟨⟨Z840,Z3913,Z840,Z840⟩,Z1453,(R u44 Z2238 44),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z3309 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1039,Z4016,Z1039,Z1039⟩,Z1581,(R u44 Z2436 44)⟩,⟨⟨Z496,Z3574,Z496,Z496⟩,⟨Z1216,Z4084,Z1216,Z1216⟩,Z1822,Z2639⟩,⟨⟨(R u7 Z688 7),Z3806,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1379,Z4159,Z1379,Z1379⟩,(R Z2059 u100 100),(R u120 Z2781 120)⟩,⟨⟨Z878,Z3929,Z878,Z878⟩,(R Z1480 u125 125),Z2303,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3116 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z3957,Z924,Z924⟩,Z1510,Z2345⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3380,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4037,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u128 Z1629 128),(R u121 Z2519 121)⟩,⟨⟨(R Z577 u108 108),Z3619,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1269,(R Z4106 u100 100),Z1269,Z1269⟩,(R Z1902 u69 69),Z2677⟩,⟨⟨Z749,Z3866,Z749,Z749⟩,Z1404,Z2124,Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3211,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3976,Z951,Z951⟩,Z1531,Z2368⟩,⟨⟨(R u65 Z411 65),Z3445,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1126 7),Z4054,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1693,(R Z2566 u58 58)⟩,⟨⟨Z618,Z3716,Z618,Z618⟩,⟨(R Z1321 u122 122),(R Z4124 u107 107),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1949 70),Z2721⟩,⟨⟨(R u1 Z806 1),Z3896,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1421,(R u44 Z2226 44),Z2846⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z3293 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,(R Z3996 u107 107),Z1001,Z1001⟩,Z1562,Z2404⟩,⟨⟨Z459,Z3519,Z459,Z459⟩,⟨Z1168,Z4071,Z1168,Z1168⟩,(R Z1745 u100 100),Z2607⟩,⟨⟨(R u70 Z661 70),Z3775,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1367,Z4144,Z1367,Z1367⟩,(R u71 Z1997 71),(R Z2752 u125 125)⟩,⟨⟨Z850,Z3917,Z850,Z850⟩,Z1457,(R u44 Z2242 44),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3318,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,(R Z4020 u100 100),Z1048,Z1048⟩,Z1585,(R u128 Z2469 128)⟩,⟨⟨Z512,Z3582,Z512,Z512⟩,⟨(R u57 Z1226 57),Z4089,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1866,Z2644⟩,⟨⟨(R u7 Z701 7),Z3817,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1383,Z4166,Z1383,Z1383⟩,(R u57 Z2072 57),Z2785⟩,⟨⟨Z886,Z3935,Z886,Z886⟩,Z1486,Z2311,(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3123 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z3962,Z929,Z929⟩,Z1516,Z2355⟩,⟨⟨(R u1 Z373 1),Z3386,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4041,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1649 1),(R u121 Z2528 121)⟩,⟨⟨Z583,Z3633,Z583,Z583⟩,⟨(R Z1292 u58 58),(R Z4111 u100 100),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1914 6),(R u120 Z2684 120)⟩,⟨⟨Z766,Z3875,Z766,Z766⟩,Z1408,Z2148,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3234 u59 59) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,Z3982,Z973,Z973⟩,Z1537,Z2381⟩,⟨⟨Z424,Z3472,Z424,Z424⟩,⟨(R u71 Z1139 71),Z4058,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1707,Z2577⟩,⟨⟨(R Z627 u69 69),Z3735,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1344 u59 59),(R Z4129 u107 107),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1958,Z2729⟩,⟨⟨(R u65 Z824 65),Z3905,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1426,(R u44 Z2230 44),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u128 (R u120 Z3298 120) 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1019,Z4001,Z1019,Z1019⟩,Z1566,Z2416⟩,⟨⟨Z468,Z3548,Z468,Z468⟩,⟨(R u120 Z1193 120),Z4076,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1754,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3783,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1371,Z4148,Z1371,Z1371⟩,(R u71 Z2003 71),Z2760⟩,⟨⟨Z860,Z3921,Z860,Z860⟩,Z1465,Z2280,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3323,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),Z4024,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1601,Z2488⟩,⟨⟨(R Z526 u107 107),Z3593,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u57 Z1234 57),Z4093,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1876 u5 5),Z2649⟩,⟨⟨(R u71 Z714 71),Z3833,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1387,(R u57 Z2080 57),(R u120 Z2790 120)⟩,⟨⟨Z895,Z3941,Z895,Z895⟩,Z1491,(R Z2325 u125 125),(R Z3050 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3087,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z3950,Z902,Z902⟩,Z1497,Z2330⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3339,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z4030,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1613 u64 64),(R u57 Z2499 57)⟩,⟨⟨Z548,Z3603,Z548,Z548⟩,⟨(R u121 Z1252 121),Z4099,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1886,Z2657⟩,⟨⟨(R u71 Z726 71),Z3858,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1392,(R u121 Z2100 121),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3180 u58 58) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z939,Z3967,Z939,Z939⟩,Z1522,Z2360⟩,⟨⟨(R u1 Z386 1),Z3415,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,Z4047,Z1105,Z1105⟩,(R u65 Z1675 65),Z2541⟩,⟨⟨(R Z602 u5 5),Z3663,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1306,Z4116,Z1306,Z1306⟩,(R u70 Z1935 70),Z2700⟩,⟨⟨Z786,Z3880,Z786,Z786⟩,Z1413,(R Z2168 u122 122),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u128 Z3245 128),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z979,Z3987,Z979,Z979⟩,Z1547,Z2390⟩,⟨⟨Z442,Z3501,Z442,Z442⟩,⟨(R u71 Z1150 71),Z4064,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1725,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3749,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1350,Z4135,Z1350,Z1350⟩,(R u7 Z1973 7),Z2739⟩,⟨⟨(R u65 Z834 65),Z3910,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1450,(R u44 Z2235 44),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 (R u120 Z3305 120) 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1034,Z4011,Z1034,Z1034⟩,Z1575,(R Z2433 u107 107)⟩,⟨⟨Z484,Z3568,Z484,Z484⟩,⟨(R u120 Z1204 120),Z4081,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R (R Z1796 u100 100) u107 107),Z2626⟩,⟨⟨(R u70 Z679 70),Z3792,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1376,Z4155,Z1376,Z1376⟩,(R u120 Z2040 120),(R Z2776 u56 56)⟩,⟨⟨Z873,Z3926,Z873,Z873⟩,(R Z1477 u125 125),Z2300,(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3110 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z3954,Z916,Z916⟩,Z1505,Z2339⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3375,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z4034,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u128 Z1622 128),(R u57 Z2506 57)⟩,⟨⟨Z574,Z3615,Z574,Z574⟩,⟨(R u121 Z1260 121),(R (R Z4103 u100 100) u107 107),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1895,Z2667⟩,⟨⟨(R u71 Z732 71),Z3862,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1400,Z2117,Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3199 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z948,Z3973,Z948,Z948⟩,Z1528,Z2365⟩,⟨⟨(R u65 Z405 65),Z3434,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),(R Z4051 u100 100),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1682 65),(R Z2562 u58 58)⟩,⟨⟨Z612,Z3690,Z612,Z612⟩,⟨(R Z1318 u122 122),Z4121,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1944 70),Z2707⟩,⟨⟨(R u1 Z798 1),Z3884,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1417,(R Z2196 u59 59),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3263 u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z998,Z3993,Z998,Z998⟩,Z1553,Z2398⟩,⟨⟨Z453,Z3512,Z453,Z453⟩,⟨(R u71 Z1156 71),Z4068,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1742 u100 100),Z2594⟩,⟨⟨(R u6 Z650 6),Z3762,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1357,Z4140,Z1357,Z1357⟩,(R u7 Z1978 7),(R Z2748 u125 125)⟩,⟨⟨Z845,Z3914,Z845,Z845⟩,Z1454,(R u44 Z2239 44),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 (R u120 Z3310 120) 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z4017,Z1041,Z1041⟩,Z1582,(R u44 Z2448 44)⟩,⟨⟨Z501,Z3575,Z501,Z501⟩,⟨(R u57 Z1220 57),Z4085,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1852,Z2641⟩,⟨⟨(R u7 Z694 7),Z3810,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1380,Z4160,Z1380,Z1380⟩,Z2064,(R u120 Z2782 120)⟩,⟨⟨Z880,Z3930,Z880,Z880⟩,Z1481,Z2304,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3117 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z3958,Z925,Z925⟩,Z1512,Z2346⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3382,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),(R Z4038 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1634,(R u121 Z2522 121)⟩,⟨⟨(R Z578 u108 108),Z3620,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1274,(R Z4107 u100 100),Z1274,Z1274⟩,Z1905,(R u120 Z2678 120)⟩,⟨⟨Z755,Z3868,Z755,Z755⟩,Z1405,(R u44 Z2128 44),Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3231,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z3978,Z952,Z952⟩,Z1533,Z2372⟩,⟨⟨(R u65 Z412 65),Z3446,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1127 7),Z4055,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1696,(R Z2567 u58 58)⟩,⟨⟨Z619,Z3718,Z619,Z619⟩,⟨Z1322,(R Z4125 u107 107),Z1322,Z1322⟩,(R u70 Z1950 70),Z2722⟩,⟨⟨(R u1 Z809 1),Z3897,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1422,(R u44 Z2227 44),Z2847⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 (R u120 Z3295 120) 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z3997,Z1002,Z1002⟩,Z1563,Z2410⟩,⟨⟨Z460,Z3522,Z460,Z460⟩,⟨Z1174,Z4072,Z1174,Z1174⟩,Z1746,Z2610⟩,⟨⟨(R u70 Z664 70),Z3776,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1368,Z4145,Z1368,Z1368⟩,(R u71 Z1999 71),Z2753⟩,⟨⟨Z854,Z3918,Z854,Z854⟩,Z1459,(R u44 Z2243 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3319,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z4021,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1586,(R u128 Z2471 128)⟩,⟨⟨(R Z522 u107 107),Z3585,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1229 57),(R Z4090 u100 100),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1869,Z2645⟩,⟨⟨(R u7 Z703 7),Z3823,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1384,Z4167,Z1384,Z1384⟩,(R u57 Z2074 57),Z2786⟩,⟨⟨Z889,Z3936,Z889,Z889⟩,Z1487,Z2315,(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3124 57),Z35,Z35⟩,⟨Z931,Z3963,Z931,Z931⟩,Z1517,Z2356⟩,⟨⟨(R u1 Z376 1),Z3388,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4042,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1653 1),(R u121 Z2529 121)⟩,⟨⟨Z587,Z3635,Z587,Z587⟩,⟨(R Z1293 u58 58),(R Z4112 u100 100),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1915 6),(R u120 Z2686 120)⟩,⟨⟨Z769,Z3876,Z769,Z769⟩,Z1409,Z2161,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z974,Z3983,Z974,Z974⟩,Z1538,Z2382⟩,⟨⟨Z431,Z3488,Z431,Z431⟩,⟨(R u71 Z1142 71),Z4060,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1710,Z2579⟩,⟨⟨(R Z628 u69 69),Z3737,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1345 u59 59),(R Z4130 u107 107),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1962 7),Z2730⟩,⟨⟨(R u65 Z826 65),Z3906,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1427,(R u44 Z2231 44),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u128 (R u120 Z3299 120) 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1022,Z4003,Z1022,Z1022⟩,Z1569,Z2422⟩,⟨⟨Z469,Z3550,Z469,Z469⟩,⟨(R u120 Z1196 120),Z4077,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1760,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3784,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1372,Z4150,Z1372,Z1372⟩,(R u71 Z2004 71),Z2761⟩,⟨⟨Z863,Z3922,Z863,Z863⟩,Z1466,Z2283,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3325,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4025,Z1057,Z1057⟩,(R Z1609 u64 64),(R u57 Z2490 57)⟩,⟨⟨Z527,Z3596,Z527,Z527⟩,⟨(R u57 Z1235 57),Z4094,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1880,Z2650⟩,⟨⟨(R u71 Z717 71),Z3835,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1388,(R u57 Z2081 57),(R u120 Z2791 120)⟩,⟨⟨Z896,Z3944,Z896,Z896⟩,Z1492,(R Z2326 u125 125),Z3052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455142 ok2455142)
