import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2473640 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9298226494919463764140) (lf 286725) (lf 286725)) (node (lf 8265006124671624773776) (lf 1106040) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911211163) (lf 132505178579145)) (node (node (lf 253969) (lf 17181941948) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 12080300084) (lf 97318121824421) (lf 97318121824421)) (lf 105565935583406) (lf 14899962010)) (node (node (lf 117110136348821) (lf 3309861) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 128658162139236) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 1153045214564909264)) (node (node (lf 981886983952621714) (lf 1106053) (lf 981886983952621714) (lf 981886983952621714)) (lf 33538661720085) (lf 129207314768067) (lf 132506789388489))) (node (node (node (lf 1597603) (lf 16040943823) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 14228267092) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 6107586579)) (node (node (lf 1433759) (lf 141304157438144) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 131953878499386) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389105) (lf 68725987057693)) (node (node (lf 86871620378758) (lf 3195197) (lf 86871620378758) (lf 86871620378758)) (lf 11745452199) (lf 47833655337027) (lf 59930162520133)) (node (node (lf 12684894365) (lf 14227767301) (lf 12684894365) (lf 12684894365)) (lf 4228276247) (lf 3984911095072614334532) (lf 495454789460115498))) (node (node (node (lf 1122439) (lf 132507192107217) (lf 1122439) (lf 1122439)) (node (lf 125906229436579) (lf 16912621692) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472891) (lf 118761551593620)) (node (node (lf 3422724115) (lf 3178765) (lf 3422724115) (lf 3422724115)) (node (lf 129205167038635) (lf 123158724870216) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545776) (lf 6376087639)) (node (node (lf 119309428007063) (lf 3244363) (lf 119309428007063) (lf 119309428007063)) (lf 91882494582086001678942224) (lf 468414498119122952) (lf 129757943210180)) (node (node (lf 10805829783) (lf 16912449541) (lf 10805829783) (lf 10805829783)) (lf 8120639529) (lf 6375989319) (lf 59930565189677))) (node (node (node (lf 237573) (lf 9445818463007429755056) (lf 237573) (lf 237573)) (node (lf 11745435815) (lf 102265856147496) (lf 11745435815) (lf 11745435815)) (lf 9298023808193998979228) (lf 119311240331416)) (node (node (lf 29139004497941) (lf 3162391) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094042157) (lf 15301640278) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 53332689952801)) (node (node (lf 50031738707987) (lf 3228003) (lf 50031738707987) (lf 50031738707987)) (lf 434227) (lf 8560262142083443753096) (lf 62129454227529)) (node (node (lf 53330676293661) (lf 13422878792) (lf 53330676293661) (lf 53330676293661)) (lf 105565532881064) (lf 62127843434569) (lf 139104127639781)))) (node (node (node (node (lf 286739) (lf 62129856929871) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 10201735192) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 8855378520966094717072)) (node (node (lf 385031) (lf 7449862207) (lf 385031) (lf 385031)) (node (lf 97318121824393) (lf 128654940913716) (lf 97318121824393) (lf 97318121824393)) (lf 1581121) (lf 53332555817037)) (node (node (lf 1237015) (lf 3309863) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 131957099724906) (lf 7449485359) (lf 7449485359)) (lf 125907840311491) (lf 9445746397715736690848)) (node (node (lf 4093878299) (lf 10200743941) (lf 4093878299) (lf 4093878299)) (lf 270245118056103956) (lf 1053962173398212802) (lf 1080992018976014504))) (node (node (node (lf 172037) (lf 62129856946281) (lf 172037) (lf 172037)) (node (lf 29140078370853) (lf 14630920282) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311917) (lf 51132995624981)) (node (node (lf 1187857) (lf 3195139) (lf 1187857) (lf 1187857)) (node (lf 58827026571307) (lf 116561118134336) (lf 58827026571307) (lf 58827026571307)) (lf 141300197744817) (lf 105181121531399715726983196)) (node (node (lf 13745439023113) (lf 3350935) (lf 13745439023113) (lf 13745439023113)) (lf 16040452263) (lf 12027664488512300269574) (lf 59930430971941)) (node (node (lf 2214846491) (lf 14630469637) (lf 2214846491) (lf 2214846491)) (lf 30789681332246) (lf 14027432133) (lf 131407411765419))) (node (node (node (lf 1122313) (lf 141303419347177) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 105563317338136) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021037) (lf 47834326425623)) (node (node (lf 5570224147) (lf 3293453) (lf 5570224147) (lf 5570224147)) (node (lf 129205167022243) (lf 13422755912) (lf 129205167022243) (lf 129205167022243)) (lf 9445602263833815416992) (lf 6376054863)) (node (node (lf 119309428007061) (lf 3211601) (lf 119309428007061) (lf 119309428007061)) (lf 132503030849709) (lf 119310502125765) (lf 129757741613220)) (node (node (lf 12819095707) (lf 1187975) (lf 12819095707) (lf 12819095707)) (lf 66524816023605) (lf 14027448519) (lf 62129722662989))) (node (node (node (lf 630829) (lf 6577340466) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 11274993704) (lf 26940786663461) (lf 26940786663461)) (lf 4362592303) (lf 52233044189211)) (node (node (lf 83417800140907063963435012) (lf 3162395) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315365933) (lf 16912449622) (lf 7315365933) (lf 7315365933)) (lf 46734143692867) (lf 436900847076114464)) (node (node (lf 87421711769747) (lf 3342701) (lf 87421711769747) (lf 87421711769747)) (lf 483379) (lf 12175256455500821782594) (lf 57731139051561)) (node (node (lf 87046201075363972919820304) (lf 1106006) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1531963) (lf 62128917192781) (lf 139104127639725)))) (node (node (node (node (lf 1204357) (lf 7449960527) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 12080783412) (lf 3422871587) (lf 3422871587)) (lf 35738222026805) (lf 5839167571)) (node (node (lf 647215) (lf 7382745150) (lf 647215) (lf 647215)) (node (lf 128104984289445) (lf 105565599039546) (lf 128104984289445) (lf 128104984289445)) (lf 35738222010401) (lf 68725718605909)) (node (node (lf 47830836387863) (lf 3260715) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 138554572243056) (lf 4228243495) (lf 4228243495)) (lf 125908377215173) (lf 6778806307)) (node (node (lf 6241394717) (lf 12080021509) (lf 6241394717) (lf 6241394717)) (lf 101716973625493) (lf 6241755211) (lf 61030211084331))) (node (node (node (lf 1220741) (lf 62129856716849) (lf 1220741) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 15302008932) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95507501207548606221221916) (lf 50583239802900)) (node (node (lf 663569) (lf 3260675) (lf 663569) (lf 663569)) (node (lf 58827831861283) (lf 125357211287616) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728441) (lf 1826911)) (node (node (lf 144128933447761928) (lf 3260741) (lf 144128933447761928) (lf 144128933447761928)) (lf 35737416622121) (lf 13893165251) (lf 486445941139456036)) (node (node (lf 2080595991) (lf 15301640197) (lf 2080595991) (lf 2080595991)) (lf 4362543157) (lf 1695823) (lf 130857655943338))) (node (node (node (lf 79791760605864921497911300) (lf 141303419347121) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113556504708) (lf 119856968712216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472885) (lf 47834259308566)) (node (node (lf 10403094675) (lf 3244303) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 123159530176596) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5570601027) (lf 123710025195679)) (node (node (lf 7969822190145161576596) (lf 3195229) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106114751766697) (lf 119311039013061) (lf 15637995687)) (node (node (lf 14966841503) (lf 11275395112) (lf 14966841503) (lf 14966841503)) (lf 35737953443865) (lf 14966972619) (lf 68726792429645))) (node (node (node (lf 1679505) (lf 8389492796) (lf 1679505) (lf 1679505)) (node (lf 57727112241161) (lf 128654135607336) (lf 57727112241161) (lf 57727112241161)) (lf 4362592287) (lf 423388948615282762)) (node (node (lf 99516071190675) (lf 3178785) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218155) (lf 131956025983066) (lf 15906218155) (lf 15906218155)) (lf 55531042021443) (lf 141302345490649)) (node (node (lf 120407060603027) (lf 3309935) (lf 120407060603027) (lf 120407060603027)) (lf 3959840787) (lf 120410416455883) (lf 66527500509225)) (node (node (lf 123705863954585) (lf 15033491552) (lf 123705863954585) (lf 123705863954585)) (lf 279256166205636650) (lf 101553901350691461298487312) (lf 139104396091597)))) (node (node (node (node (lf 1335431) (lf 132507192090831) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 12886089792) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 6107619411)) (node (node (lf 1695889) (lf 141304224555201) (lf 1695889) (lf 1695889)) (node (lf 128104984289417) (lf 119859250413626) (lf 128104984289417) (lf 128104984289417)) (lf 292768064666468384) (lf 53332555767885)) (node (node (lf 84023517438318590189256710) (lf 3211569) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702699) (lf 8412670170696942895236) (lf 1876069)) (node (node (lf 10805813403) (lf 12885426181) (lf 10805813403) (lf 10805813403)) (lf 101167217803412) (lf 7315529805) (lf 495455339820105802))) (node (node (node (lf 73735) (lf 508967238280806448) (lf 73735) (lf 73735)) (node (lf 99517145063587) (lf 16107315312) (lf 99517145063587) (lf 99517145063587)) (lf 95509714816837451367415836) (lf 119311307415701)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 138551351017536) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695665) (lf 6510338135)) (node (node (lf 252219172996677640) (lf 3227975) (lf 252219172996677640) (lf 252219172996677640)) (lf 62125695672361) (lf 40136939708425) (lf 130307766132933)) (node (node (lf 6375596055) (lf 16107044869) (lf 6375596055) (lf 6375596055)) (lf 4362543145) (lf 7449747535) (lf 62129722712141))) (node (node (node (lf 7379454313395251101828) (lf 9445818464107210014896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154452519) (lf 131951596797976) (lf 3154452519) (lf 3154452519)) (lf 139100905971869) (lf 119311307448473)) (node (node (lf 29138736029715) (lf 3178773) (lf 29138736029715) (lf 29138736029715)) (node (lf 3020251173) (lf 14228062292) (lf 3020251173) (lf 3020251173)) (lf 6644359235) (lf 122610177917086)) (node (node (lf 1269787) (lf 3277151) (lf 1269787) (lf 1269787)) (lf 7084346957107568115856) (lf 7969930299079227113608) (lf 1630375)) (node (node (lf 53328528793625) (lf 12483354682) (lf 53328528793625) (lf 53328528793625)) (lf 106115288703145) (lf 16040845519) (lf 132507057873125))) (node (node (node (lf 1417373) (lf 68726725247036) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325284) (lf 102266661453876) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 516143) (lf 423388398255423514)) (node (node (lf 117110136283283) (lf 3293473) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992677) (lf 128657893703776) (lf 12684992677) (lf 12684992677)) (lf 55531042086981) (lf 141302345441489)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 29140480991253) (lf 129207314784459) (lf 15638241449)) (node (node (lf 123708011454621) (lf 15704580202) (lf 123708011454621) (lf 123708011454621)) (lf 279255615845777434) (lf 123709085573321) (lf 9298240007368016167116))))) (node (node (node (node (node (lf 548869) (lf 9298240007367613317292) (lf 548869) (lf 548869)) (node (lf 8265006124671624741008) (lf 16912449543) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 855787295844155546) (lf 132506252353741)) (node (node (lf 385041) (lf 140754468831420) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 119858847760436) (lf 101716168335525) (lf 101716168335525)) (lf 105565935583390) (lf 14698496154)) (node (node (lf 6641530511650192507012) (lf 3162407) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719403) (lf 131956697071716) (lf 3288719403) (lf 3288719403)) (lf 117111478853827) (lf 1013431976446263456)) (node (node (lf 1286173) (lf 1187845) (lf 1286173) (lf 1286173)) (lf 270246767524986916) (lf 981897982156300482) (lf 132506789388457))) (node (node (node (lf 873787397950718084) (lf 16040943791) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 704529) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977645) (lf 102157552558725185994768402)) (node (node (lf 1695903) (lf 141303352131776) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 12483231802) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389089) (lf 68725718556749)) (node (node (lf 86871553228934) (lf 3244349) (lf 86871553228934) (lf 86871553228934)) (lf 12819226795) (lf 47834058006599) (lf 59930162520101)) (node (node (lf 12684861589) (lf 14228168788) (lf 12684861589) (lf 12684861589)) (lf 4228177943) (lf 14027432139) (lf 131407546245323))) (node (node (node (lf 1237127) (lf 141303419363561) (lf 1237127) (lf 1237127)) (node (lf 99517413531813) (lf 92369177608216) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 14295793812)) (node (node (lf 5570207763) (lf 3195149) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 125357748158536) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545760) (lf 52232909938719)) (node (node (lf 101715631349909) (lf 3293515) (lf 101715631349909) (lf 101715631349909)) (lf 91882494649641645491191824) (lf 468418346611163144) (lf 129757943210148)) (node (node (lf 12819112095) (lf 16912523388) (lf 12819112095) (lf 12819112095)) (lf 8120639513) (lf 7449731143) (lf 68726792478797))) (node (node (node (lf 630789) (lf 811091) (lf 630789) (lf 630789)) (node (lf 11745419427) (lf 105564391079976) (lf 11745419427) (lf 11745419427)) (lf 1564735) (lf 123159866572952)) (node (node (lf 46731190542357) (lf 3211543) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315267629) (lf 15704342614) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 53332555735073)) (node (node (lf 10404224882845128286226) (lf 3309923) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3959857203) (lf 1663051) (lf 62129454227497)) (node (node (lf 53330676293657) (lf 14227767303) (lf 53330676293657) (lf 53330676293657)) (lf 105565532881048) (lf 62128917192783) (lf 130307900350669)))) (node (node (node (node (lf 548883) (lf 62129856929839) (lf 548883) (lf 548883)) (node (lf 3422855203) (lf 11274616849) (lf 3422855203) (lf 3422855203)) (lf 103366643761306) (lf 8855446076609906966672)) (node (node (lf 647175) (lf 901214) (lf 647175) (lf 647175)) (node (lf 128104984289447) (lf 131953475846196) (lf 128104984289447) (lf 128104984289447)) (lf 35738356260913) (lf 68725987057755)) (node (node (lf 1677910035) (lf 3162411) (lf 1677910035) (lf 1677910035)) (node (lf 3154468903) (lf 15704457322) (lf 3154468903) (lf 3154468903)) (lf 125908377182403) (lf 1153045214162190496)) (node (node (lf 6241361947) (lf 10201636888) (lf 6241361947) (lf 6241361947)) (lf 270246767524872212) (lf 1679437) (lf 1925227))) (node (node (node (lf 303109) (lf 62129856946257) (lf 303109) (lf 303109)) (node (lf 55528357437477) (lf 15033171985) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311901) (lf 46734814781461)) (node (node (lf 139273) (lf 3219847) (lf 139273) (lf 139273)) (node (lf 32438613270563) (lf 12885606464) (lf 32438613270563) (lf 32438613270563)) (lf 141300197744801) (lf 105181121531399715726917660)) (node (node (lf 18143619768329) (lf 3178821) (lf 18143619768329) (lf 18143619768329)) (lf 16040583343) (lf 113812943986883) (lf 57731139018789)) (node (node (lf 2214846487) (lf 14630821978) (lf 2214846487) (lf 2214846487)) (lf 34088618868758) (lf 15906513101) (lf 130857723322570))) (node (node (node (lf 40134926082057) (lf 132507057856721) (lf 40134926082057) (lf 40134926082057)) (node (lf 6641602578041397330052) (lf 109961363914776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021021) (lf 52232641372183)) (node (node (lf 5570256915) (lf 3326221) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 138551887888456) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 6376054815)) (node (node (lf 119309428072601) (lf 3342673) (lf 119309428072601) (lf 119309428072601)) (lf 106114751783081) (lf 110514274869385) (lf 1958121)) (node (node (lf 14966579355) (lf 10200743943) (lf 14966579355) (lf 14966579355)) (lf 31339638497305) (lf 14966989007) (lf 62129722662957))) (node (node (node (lf 9887797121271134814212) (lf 2072701) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 119858042454056) (lf 22542605918217) (lf 22542605918217)) (lf 4362592287) (lf 51133398278219)) (node (node (lf 83418980732527781374738436) (lf 3195163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686315) (lf 123159932829786) (lf 11879686315) (lf 11879686315)) (lf 55530236715075) (lf 53332622835744)) (node (node (lf 102815008792731) (lf 3162479) (lf 102815008792731) (lf 102815008792731)) (lf 417827) (lf 12175328513094859710530) (lf 66528037642313)) (node (node (lf 106113677910173) (lf 14630469639) (lf 106113677910173) (lf 106113677910173)) (lf 34638710399019) (lf 62128917192777) (lf 139104396091621)))) (node (node (node (node (lf 1335429) (lf 7449960495) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 12482723857) (lf 6644097059) (lf 6644097059)) (lf 35738222026797) (lf 6107603027)) (node (node (lf 9961593105864873607174) (lf 7382745150) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168319113) (lf 109963645616186) (lf 101716168319113) (lf 101716168319113)) (lf 35738221944865) (lf 51133398294557)) (node (node (lf 5838675991) (lf 3309867) (lf 5838675991) (lf 5838675991)) (node (lf 7449468967) (lf 16912449656) (lf 7449468967) (lf 7449468967)) (lf 125908377247941) (lf 7181459523)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 103915996881045) (lf 7315497035) (lf 59930565173323))) (node (node (node (lf 1351813) (lf 508967238281003088) (lf 1351813) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 15704342545) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 95509714830349899919687724) (lf 46734747664404)) (node (node (lf 1187977) (lf 3293443) (lf 1187977) (lf 1187977)) (node (lf 10994520702001000833058) (lf 128655746220096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557105825) (lf 53332690034775)) (node (node (lf 252219172996694036) (lf 3342661) (lf 252219172996694036) (lf 252219172996694036)) (lf 62125695688745) (lf 927851487757353094) (lf 468429893160960036)) (node (node (lf 4228112411) (lf 15301910628) (lf 4228112411) (lf 4228112411)) (lf 3825639465) (lf 5436465227) (lf 1941613))) (node (node (node (lf 110512261243017) (lf 132507057660081) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412526040113757855876) (lf 123155503644696) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472877) (lf 51682885550102)) (node (node (lf 10403111059) (lf 3260687) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 125358553464916) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644342851) (lf 123160269373646)) (node (node (lf 7969822186296669536392) (lf 3244381) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132503030833321) (lf 128107132035269) (lf 1958087)) (node (node (lf 8191210140627843104918) (lf 12080021511) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524816023593) (lf 16040714443) (lf 68726792429613))) (node (node (node (lf 1286277) (lf 8389361724) (lf 1286277) (lf 1286277)) (node (lf 26940786647049) (lf 131952670539816) (lf 26940786647049) (lf 26940786647049)) (lf 516155) (lf 423388948615282714)) (node (node (lf 117108257235091) (lf 3211553) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686309) (lf 14630715482) (lf 11879686309) (lf 11879686309)) (lf 46734412161093) (lf 123710025179297)) (node (node (lf 120409073885339) (lf 3342703) (lf 120409073885339) (lf 120409073885339)) (lf 1482805) (lf 129206509478091) (lf 13282160193960214593576)) (node (node (lf 123708011454623) (lf 15301640199) (lf 123708011454623) (lf 123708011454623)) (lf 279256166205636634) (lf 114912858317001) (lf 139104396091565)))) (node (node (node (node (lf 1597575) (lf 132507192090799) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 13422362641) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 5839151171)) (node (node (lf 1302663) (lf 141303419248833) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 123157785346106) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292768064398032928) (lf 68725987057749)) (node (node (lf 87421443301523) (lf 3244337) (lf 87421443301523) (lf 87421443301523)) (lf 11879702695) (lf 8412670172895966150788) (lf 59930430972003)) (node (node (lf 10537361557) (lf 12885991488) (lf 10537361557) (lf 10537361557)) (lf 103366241058964) (lf 6241755205) (lf 495455339820105770))) (node (node (node (lf 188423) (lf 508967238012370992) (lf 188423) (lf 188423)) (node (lf 125905424130211) (lf 983057) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187765) (lf 14497259716)) (node (node (lf 1204243) (lf 3178761) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 116561655005256) (lf 129204361732267) (lf 129204361732267)) (lf 141300197695649) (lf 53332690001951)) (node (node (lf 119307280507029) (lf 3342663) (lf 119307280507029) (lf 119307280507029)) (lf 62126769446957) (lf 44535120437257) (lf 130307766132901)) (node (node (lf 6375858207) (lf 16107217008) (lf 6375858207) (lf 6375858207)) (lf 4362543129) (lf 5302214727) (lf 62129722712109))) (node (node (node (lf 237585) (lf 8892402629997261095088) (lf 237585) (lf 237585)) (node (lf 10846892702916925472774) (lf 10201530392) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 7084401006900703232156) (lf 123709622395033)) (node (node (lf 46730922074131) (lf 3195157) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009387) (lf 138552693194836) (lf 4094009387) (lf 4094009387)) (lf 5570650179) (lf 1843297)) (node (node (lf 17044376608787) (lf 3318163) (lf 17044376608787) (lf 17044376608787)) (lf 8855234388183685070992) (lf 8560226109437932765320) (lf 130857454583974)) (node (node (lf 53330676293663) (lf 12885426183) (lf 53330676293663) (lf 53330676293663)) (lf 106115288703129) (lf 8781650092566125297862) (lf 139104396091627))) (node (node (node (lf 1679517) (lf 141304224653501) (lf 1679517) (lf 1679517)) (node (lf 3837174991453258285064) (lf 105565196386356) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 516127) (lf 122610245001371)) (node (node (lf 99516339658901) (lf 3178789) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 131956428636256) (lf 15906218149) (lf 15906218149)) (lf 97926090784102505085681668) (lf 123709622460577)) (node (node (lf 120409073868947) (lf 57349) (lf 120409073868947) (lf 120409073868947)) (lf 33538930286629) (lf 120410416439491) (lf 16175145161)) (node (node (lf 123708011454617) (lf 16107044871) (lf 123708011454617) (lf 123708011454617)) (lf 105016045559979) (lf 132505178595529) (lf 9298240007368016167084))))) (node (node (node (node (node (lf 155655) (lf 1957999) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 16912539772) (lf 1335331) (lf 1335331)) (lf 104466222637226) (lf 132506252353737)) (node (node (lf 647185) (lf 16980476092) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 123157382692916) (lf 92919941079177) (lf 92919941079177)) (lf 105565935485086) (lf 122060489179290)) (node (node (lf 7822122132367603810436) (lf 3211559) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719399) (lf 15301804132) (lf 3288719399) (lf 3288719399)) (lf 125907571876035) (lf 1153045214564909216)) (node (node (lf 2214830107) (lf 1089553) (lf 2214830107) (lf 2214830107)) (lf 270246767524986900) (lf 1053955576194228418) (lf 128108474212521))) (node (node (node (lf 1089541) (lf 1080995317913600174) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 1187926) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977629) (lf 1744981)) (node (node (lf 1695919) (lf 3162371) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 138550948364346) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744825) (lf 68725718556701)) (node (node (lf 1253401) (lf 3277117) (lf 1253401) (lf 1253401)) (lf 16040452267) (lf 47834057990211) (lf 55531981545509)) (node (node (lf 846764701413228692) (lf 704517) (lf 846764701413228692) (lf 846764701413228692)) (lf 34088618967078) (lf 13758980293) (lf 131407546245291))) (node (node (node (lf 1368199) (lf 141303419363537) (lf 1368199) (lf 1368199)) (node (lf 125905692598437) (lf 98966247473176) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665309) (lf 118761551593620)) (node (node (lf 1812127763) (lf 3244301) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 128656283091016) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595480224) (lf 6376087631)) (node (node (lf 119307817394325) (lf 3342667) (lf 119307817394325) (lf 119307817394325)) (lf 91882494649641645356941328) (lf 468418346611146760) (lf 1062977070777794724)) (node (node (lf 14966595743) (lf 1187847) (lf 14966595743) (lf 14966595743)) (lf 35737953542185) (lf 7449862223) (lf 68726792478765))) (node (node (node (lf 368669) (lf 811059) (lf 368669) (lf 368669)) (node (lf 783718705347707014) (lf 109962437656616) (lf 783718705347707014) (lf 783718705347707014)) (lf 4362592315) (lf 1794139)) (node (node (lf 46732801155093) (lf 3227927) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 16107044950) (lf 4094009381) (lf 4094009381)) (lf 111063963566275) (lf 53332622934096)) (node (node (lf 10404368998033204142098) (lf 3178857) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3557187619) (lf 58829979623499) (lf 66527500738633)) (node (node (lf 87045020344130017658339344) (lf 14228185172) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 101716906541208) (lf 53331750395977) (lf 130307900350637)))) (node (node (node (node (lf 548899) (lf 7584211023) (lf 548899) (lf 548899)) (node (lf 6644080675) (lf 11275477032) (lf 6644080675) (lf 6644080675)) (lf 104466155389082) (lf 8855446076609906933904)) (node (node (lf 385055) (lf 901182) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 12080578612) (lf 101716705222821) (lf 101716705222821)) (lf 35738356260897) (lf 53332555816989)) (node (node (lf 47830433718291) (lf 3195179) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243499) (lf 138554169589866) (lf 4228243499) (lf 4228243499)) (lf 117111747322053) (lf 7181475939)) (node (node (lf 2214830101) (lf 11274616837) (lf 2214830101) (lf 2214830101)) (lf 103916265447589) (lf 5436448843) (lf 61030211084387))) (node (node (node (lf 565253) (lf 62129856946225) (lf 565253) (lf 565253)) (node (lf 55528894308389) (lf 15033573472) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810925) (lf 51132995510293)) (node (node (lf 270353) (lf 3227907) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 119859653066816) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171377) (lf 105181121517887267174711324)) (node (node (lf 18143619751945) (lf 3195205) (lf 18143619751945) (lf 18143619751945)) (lf 8781505959783715651750) (lf 13490512067) (lf 59930162274341)) (node (node (lf 4228128799) (lf 15033171973) (lf 4228128799) (lf 4228128799)) (lf 34088216215574) (lf 15906480325) (lf 130857723322538))) (node (node (node (lf 79790579942186610048679940) (lf 132507057856689) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412490009117514285188) (lf 116558433779736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138605) (lf 51682885648454)) (node (node (lf 3025491222364862709779) (lf 3162383) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1053937981860438178) (lf 14227783764) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 105784551419033653416149022)) (node (node (lf 6789122479188201341064) (lf 3227987) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030849705) (lf 119311039013063) (lf 1908935)) (node (node (lf 12819095703) (lf 10201653272) (lf 12819095703) (lf 12819095703)) (lf 66524279119913) (lf 16040730831) (lf 68727060930637))) (node (node (node (lf 1286289) (lf 68726792364093) (lf 1286289) (lf 1286289)) (node (lf 26940786663433) (lf 123156577386536) (lf 26940786663433) (lf 26940786663433)) (lf 532543) (lf 51133398278171)) (node (node (lf 83418980840616371454885892) (lf 3244315) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11611234469) (lf 125358956118106) (lf 11611234469) (lf 11611234469)) (lf 46734412128323) (lf 53332488618016)) (node (node (lf 120407194837147) (lf 3211631) (lf 120407194837147) (lf 120407194837147)) (lf 417811) (lf 12175328519692063694914) (lf 66528037642281)) (node (node (lf 123705863954589) (lf 14630838362) (lf 123705863954589) (lf 123705863954589)) (lf 33539064487963) (lf 101553310987325458780586000) (lf 132507057823949)))) (node (node (node (node (lf 1597573) (lf 13503521126143666798638) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 12483436602) (lf 6644129827) (lf 6644129827)) (lf 35738222026781) (lf 5704933443)) (node (node (lf 1302673) (lf 141304224686305) (lf 1302673) (lf 1302673)) (node (lf 128105521160357) (lf 116560715481146) (lf 128105521160357) (lf 128105521160357)) (lf 292768064666533936) (lf 68725718605901)) (node (node (lf 5838659603) (lf 3326251) (lf 5838659603) (lf 5838659603)) (lf 7449600047) (lf 7822338331541218279556) (lf 7181459491)) (node (node (lf 6241361941) (lf 12482723845) (lf 6241361941) (lf 6241361941)) (lf 103366442524836) (lf 5436448837) (lf 59930565173291))) (node (node (node (lf 1613957) (lf 508967238281003056) (lf 1613957) (lf 1613957)) (node (lf 88255274414894044026257412) (lf 15704662122) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 95509714830349899919687708) (lf 414377900465750036)) (node (node (lf 1319057) (lf 3318163) (lf 1319057) (lf 1319057)) (node (lf 10994736874783114616866) (lf 131954281152576) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728433) (lf 6510338139)) (node (node (lf 252215324504653832) (lf 3162439) (lf 252215324504653832) (lf 252215324504653832)) (lf 62126769446959) (lf 1646665) (lf 486444291670442020)) (node (node (lf 6375596059) (lf 15704342533) (lf 6375596059) (lf 6375596059)) (lf 3825639449) (lf 5436465223) (lf 62129722712165))) (node (node (node (lf 6198790635083801870468) (lf 141303419314353) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1368103) (lf 125354526933016) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 123709622493385)) (node (node (lf 84672462880915) (lf 3293455) (lf 84672462880915) (lf 84672462880915)) (node (lf 1417261) (lf 128657088397396) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 123160269373598)) (node (node (lf 7969822190145161576584) (lf 3277149) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132504104607917) (lf 128107668906181) (lf 1958055)) (node (node (lf 1318945) (lf 12080701492) (lf 1318945) (lf 1318945)) (lf 66524816023577) (lf 14966972615) (lf 110016382146554406048989228))) (node (node (node (lf 1417349) (lf 68726725247036) (lf 1417349) (lf 1417349)) (node (lf 57727649128485) (lf 11275272232) (lf 57727649128485) (lf 57727649128485)) (lf 4228341807) (lf 423388948615217178)) (node (node (lf 99516339626131) (lf 3244321) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685025453) (lf 138553095848026) (lf 12685025453) (lf 12685025453)) (lf 55530505183301) (lf 141302345490641)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 33538661834789) (lf 120410282221763) (lf 16175145189)) (node (node (lf 106113677893785) (lf 15301927012) (lf 106113677893785) (lf 106113677893785)) (lf 279256166205571098) (lf 123709085573325) (lf 139104127590605)))) (node (node (node (node (lf 1335443) (lf 16175194319) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 13422960712) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 5839151123)) (node (node (lf 1433735) (lf 141304157569248) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 125356808634426) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 292766964886405152) (lf 53332555767837)) (node (node (lf 711652314142883974) (lf 3309873) (lf 711652314142883974) (lf 711652314142883974)) (lf 12819243183) (lf 8412670172896167501956) (lf 57731139264581)) (node (node (lf 12684861595) (lf 13422362629) (lf 12684861595) (lf 12684861595)) (lf 846777897163456660) (lf 7315497029) (lf 495455339819909162))) (node (node (node (lf 319495) (lf 508966138500743216) (lf 319495) (lf 319495)) (node (lf 99517413499043) (lf 1187960) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187757) (lf 118761551593620)) (node (node (lf 1543675923) (lf 3211529) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 13422477384) (lf 102815948431523) (lf 102815948431523)) (lf 141300197630113) (lf 6510338127)) (node (node (lf 119307817394327) (lf 3162443) (lf 119307817394327) (lf 119307817394327)) (lf 62126769446953) (lf 468418346611163204) (lf 128108474179749)) (node (node (lf 3468267126628559306774) (lf 983045) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 8120705081) (lf 6375989323) (lf 68726792478821))) (node (node (node (lf 368657) (lf 9445818464107209818288) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 138548666662936) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401632412) (lf 123159866671304)) (node (node (lf 29139004465171) (lf 3227925) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315234859) (lf 14630469718) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 53332690051153)) (node (node (lf 50031738724379) (lf 3342687) (lf 50031738724379) (lf 50031738724379)) (lf 8855301943827497320592) (lf 8560262138234951729288) (lf 1908841)) (node (node (lf 35736342732825) (lf 12886007872) (lf 35736342732825) (lf 35736342732825)) (lf 101716973658265) (lf 1712209) (lf 132507057873101))) (node (node (node (lf 1679533) (lf 17181941996) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750325256) (lf 109963242962996) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691405487) (lf 14899962058)) (node (node (lf 117108525703317) (lf 3195173) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906349229) (lf 15033368672) (lf 15906349229) (lf 15906349229)) (lf 97926681079912863791333380) (lf 141302345441441)) (node (node (lf 837756402579759250) (lf 1105925) (lf 837756402579759250) (lf 837756402579759250)) (lf 33538930286613) (lf 129206509461699) (lf 16175145129)) (node (node (lf 7084274890716363292816) (lf 16107233392) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105016045559963) (lf 132506252353743) (lf 8855504637150434525356))))) (node (node (node (node (node (lf 286727) (lf 7584211051) (lf 286727) (lf 286727)) (node (lf 2617548835) (lf 10200743953) (lf 2617548835) (lf 2617548835)) (lf 104466222637210) (lf 8265082710607389065360)) (node (node (lf 253959) (lf 140754468831420) (lf 253959) (lf 253959)) (node (lf 101716705222823) (lf 125356405981236) (lf 101716705222823) (lf 101716705222823)) (lf 105015844126878) (lf 53332555817045)) (node (node (lf 7822230220957683957892) (lf 3227943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228259887) (lf 138553766936676) (lf 4228259887) (lf 4228259887)) (lf 117111747289283) (lf 1153045214564843680)) (node (node (lf 1946378261) (lf 1187973) (lf 1946378261) (lf 1946378261)) (lf 252230719546621972) (lf 1053962173398221003) (lf 132506789159081))) (node (node (node (lf 73733) (lf 1974385) (lf 73733) (lf 73733)) (node (lf 55528894275619) (lf 14630469649) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311925) (lf 51132995625029)) (node (node (lf 927837191354318982) (lf 3187075) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 109964048269376) (lf 1400875) (lf 1400875)) (lf 106115691323553) (lf 105180088500219139439820828)) (node (node (lf 18143619768341) (lf 3309885) (lf 18143619768341) (lf 18143619768341)) (lf 12819226791) (lf 12027628456416746422278) (lf 59930430971973)) (node (node (lf 1302559) (lf 1089622) (lf 1302559) (lf 1302559)) (lf 34088618967062) (lf 15906480331) (lf 130307900137643))) (node (node (node (lf 1630343) (lf 132507191877809) (lf 1630343) (lf 1630343)) (node (lf 125906229469349) (lf 102264782405656) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021045) (lf 52232641470487)) (node (node (lf 3422740499) (lf 3260685) (lf 3422740499) (lf 3422740499)) (node (lf 129205167055019) (lf 131954818023496) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933327044768) (lf 6376087583)) (node (node (lf 119307280490633) (lf 3178833) (lf 119307280490633) (lf 119307280490633)) (lf 106114751783085) (lf 114912455614661) (lf 127558718357668)) (node (node (lf 10671579287) (lf 1105937) (lf 10671579287) (lf 10671579287)) (lf 35737953542169) (lf 14027448523) (lf 68727060930661))) (node (node (node (lf 630813) (lf 679987) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (lf 4362592315) (lf 52233044189259)) (node (node (lf 46732801187861) (lf 3277079) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234853) (lf 983126) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 53332622934048)) (node (node (lf 10404369013426501156891) (lf 3309933) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3557187603) (lf 58829979607107) (lf 66527500738601)) (node (node (lf 87046200935750735069642768) (lf 704519) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105565532782744) (lf 62127843418185) (lf 139104127639757)))) (node (node (node (node (lf 9518817198302440767492) (lf 7584210991) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2886000675) (lf 12080021521) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 8855446076609772716176)) (node (node (lf 647199) (lf 770110) (lf 647199) (lf 647199)) (node (lf 97318121808009) (lf 138550545711156) (lf 97318121808009) (lf 97318121808009)) (lf 35738356162593) (lf 51133398294605)) (node (node (lf 2080579607) (lf 3244331) (lf 2080579607) (lf 2080579607)) (node (lf 7449468971) (lf 16107110512) (lf 7449468971) (lf 7449468971)) (lf 125907840344261) (lf 6778806339)) (node (node (lf 4093911069) (lf 11275378728) (lf 4093911069) (lf 4093911069)) (lf 103916265447573) (lf 5167996997) (lf 61030211084363))) (node (node (node (lf 1122437) (lf 62129856913457) (lf 1122437) (lf 1122437)) (node (lf 55528894341157) (lf 15301640209) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 50583239802948)) (node (node (lf 401425) (lf 3252619) (lf 401425) (lf 401425)) (node (lf 58827831894059) (lf 123158187999296) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171361) (lf 105181121531399715324264476)) (node (node (lf 31338296188949) (lf 3227973) (lf 31338296188949) (lf 31338296188949)) (lf 1450033) (lf 13893181639) (lf 486445941139456068)) (node (node (lf 6375612447) (lf 15033475168) (lf 6375612447) (lf 6375612447)) (lf 1515577) (lf 1062963875027697860) (lf 129758144315562))) (node (node (node (lf 79791760533807327459983364) (lf 141303419347153) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526037914533249156) (lf 10201251864) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557138589) (lf 51682885648406)) (node (node (lf 10134659219) (lf 3211535) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430763) (lf 119860995244116) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033730115) (lf 123710025195727)) (node (node (lf 7969714099905612644488) (lf 3178845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132504104607919) (lf 114912455614601) (lf 1908903)) (node (node (lf 14966579351) (lf 11274616839) (lf 14966579351) (lf 14966579351)) (lf 66524279119897) (lf 13893198023) (lf 68727060930605))) (node (node (node (lf 1417361) (lf 8389492828) (lf 1417361) (lf 1417361)) (node (lf 57727649128487) (lf 125355600674856) (lf 57727649128487) (lf 57727649128487)) (lf 4362592303) (lf 52232909905947)) (node (node (lf 86321931657363) (lf 3277083) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 128657491050586) (lf 12684992683) (lf 12684992683)) (lf 55530505150531) (lf 123710025179345)) (node (node (lf 102814874558611) (lf 3285391) (lf 102814874558611) (lf 102814874558611)) (lf 3959840803) (lf 113813212455107) (lf 62129453998121)) (node (node (lf 106113677910169) (lf 15033171975) (lf 106113677910169) (lf 106113677910169)) (lf 34638576115739) (lf 101553901283135817486237712) (lf 132507057823917)))) (node (node (node (node (lf 1204359) (lf 16175194347) (lf 1204359) (lf 1204359)) (node (lf 3615787041520735256611) (lf 12885426193) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311931) (lf 5704933395)) (node (node (lf 1433745) (lf 141304224686273) (lf 1433745) (lf 1433745)) (node (lf 128105521225897) (lf 12482953274) (lf 128105521225897) (lf 128105521225897)) (lf 292768064666533920) (lf 68725718605853)) (node (node (lf 5838725143) (lf 3178801) (lf 5838725143) (lf 5838725143)) (lf 4058562945784431853606) (lf 8412634141899923931268) (lf 13060772240729089523746)) (node (node (lf 6241624093) (lf 12483338298) (lf 6241624093) (lf 6241624093)) (lf 103366442524820) (lf 6241787981) (lf 61030076801067))) (node (node (node (lf 1105927) (lf 4169459615997977296944) (lf 1105927) (lf 1105927)) (node (lf 95119098552483) (lf 16107044881) (lf 95119098552483) (lf 95119098552483)) (lf 95509714830349899919622172) (lf 50583239688212)) (node (node (lf 1450129) (lf 3326211) (lf 1450129) (lf 1450129)) (node (lf 10994736881380184383522) (lf 12885884992) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 141300197728417) (lf 53332690001999)) (node (node (lf 252219172996694024) (lf 3211591) (lf 252219172996694024) (lf 252219172996694024)) (lf 35737416605737) (lf 44535120453701) (lf 486445941139210276)) (node (node (lf 4228112407) (lf 15704563818) (lf 4228112407) (lf 4228112407)) (lf 8120639541) (lf 6376005711) (lf 68727060930667))) (node (node (node (lf 7379382255801213173892) (lf 9445818464107210014928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2751782947) (lf 128653061865496) (lf 2751782947) (lf 2751782947)) (lf 139100905971885) (lf 123709622493337)) (node (node (lf 1220629) (lf 3326223) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 131955623329876) (lf 3288703019) (lf 3288703019)) (lf 5570617411) (lf 123160269275294)) (node (node (lf 7969822190145161560200) (lf 3342685) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 132504104607913) (lf 8560262142083443769540) (lf 16040648871)) (node (node (lf 35736342749209) (lf 12482723847) (lf 35736342749209) (lf 35736342749209)) (lf 66524279021593) (lf 16040714439) (lf 110016824881924623630434348))) (node (node (node (lf 1679493) (lf 68726725247036) (lf 1679493) (lf 1679493)) (node (lf 2066251531580122365960) (lf 138549740404776) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 4228341791) (lf 414381199000682522)) (node (node (lf 117108525670547) (lf 3277089) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 125359358771296) (lf 15906250925) (lf 15906250925)) (lf 55531042054213) (lf 141302345490593)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 33538661834773) (lf 129206375243971) (lf 15638241481)) (node (node (lf 123705863938201) (lf 15704342535) (lf 123705863938201) (lf 123705863938201)) (lf 270248416591036442) (lf 132505178595533) (lf 139104127590573)))) (node (node (node (node (lf 1597587) (lf 16175194287) (lf 1597587) (lf 1597587)) (node (lf 93469629776035) (lf 14227767313) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860077) (lf 6107586627)) (node (node (lf 1695879) (lf 141304157569216) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 128655343566906) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421857) (lf 68725987057741)) (node (node (lf 83573018345606) (lf 3178813) (lf 83573018345606) (lf 83573018345606)) (lf 16040468655) (lf 1630279) (lf 57731139264549)) (node (node (lf 10805813397) (lf 13422862408) (lf 10805813397) (lf 10805813397)) (lf 4228325399) (lf 7315628109) (lf 486447590205374506))) (node (node (node (lf 581639) (lf 141303419363565) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 16912449553) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187741) (lf 14497259668)) (node (node (lf 1812111379) (lf 3227913) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 119860189937736) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 6510338079)) (node (node (lf 119307280507017) (lf 3195211) (lf 119307280507017) (lf 119307280507017)) (lf 91880723694654925561987088) (lf 360328107062231048) (lf 130307497435301)) (node (node (lf 10805829787) (lf 1089656) (lf 10805829787) (lf 10805829787)) (lf 3825541145) (lf 7449731147) (lf 59930565189709))) (node (node (node (lf 630801) (lf 9445818464106941382832) (lf 630801) (lf 630801)) (node (lf 11342766243) (lf 98967321215016) (lf 11342766243) (lf 11342766243)) (lf 9298010295745849426076) (lf 123159866671256)) (node (node (lf 46732801122323) (lf 3277077) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703013) (lf 15033172054) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 53332690051105)) (node (node (lf 50031738740763) (lf 3195235) (lf 50031738740763) (lf 50031738740763)) (lf 8855301943827363070096) (lf 8560262142083443769480) (lf 66528037642341)) (node (node (lf 53328528777241) (lf 13422362631) (lf 53328528777241) (lf 53328528777241)) (lf 106115288604825) (lf 53331750412361) (lf 132507057873069))) (node (node (node (lf 918828892453732484) (lf 140754468831420) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174995301750308872) (lf 116560312827956) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691405471) (lf 122060489179290)) (node (node (lf 117110136316053) (lf 3227941) (lf 117110136316053) (lf 117110136316053)) (node (lf 8707709976289488486564) (lf 138553498501216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926681115943859833552900) (lf 141302345375905)) (node (node (lf 981871590655615122) (lf 1089543) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638464533) (lf 129207314800843) (lf 15638012073)) (node (node (lf 8264866511433774596240) (lf 983047) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399583387) (lf 123709085556937) (lf 9298240007368015970476))))))
set_option maxRecDepth 524288 in
private def p2473640 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3464383a519160f7c2368a1896b322ac2788b58991b07845a6cb4d0125322e2318a2d016e02d405982a5029a1dfc06b8a1d0cba17ac07f883d14220e14207848b097e2862643c267044227144c1836906c20e846438a1514220b9416f83dd181a125450c4b3b944a28b459d8c838d72193a59dc0b7016a219c1d483ad075e0ef41db84631432284425f840f08a221c452048b58e561cb4133870d138a260c641877f143a319c27a84eb1442195c5048a250786044c45a83a910ce0d843288c870a6e0b7c41e48b5822627144c180a9040e22d432885370a7220f44198135026e0b7c184818d04b601ac59d8902916b27144c188670c3a0e9c00783111166096c45a89089907139c11080b9016e02cc14f82a504aa320a45cc22109ce02e405b80b30efa0a7c1528255117228b4641cc8309ee287432d855b1412289428f86111913044c32848b9946a1cb438680b9016e322445c880510be225c50c89159836289245cc79b0f32222c4468b2f05b2082418682b3099e163c35e86b5122a15a445c8944991328d4396870d0e32260c05c80b7015201c40378a41100221bc43886a110b6166c172880500d61e6c4468b2f1192082418682b3116a244a643c20b06d20db411888fb114e2294485800f099e1e64642cc650f3d320e51083af138a260c32a8657143a282451284eb02260ea4433820b06da0d84328800f142214e445283d9026a04dc4538a1903ba23640764c8182260ea263fc5eb106531f61b083a698f71e843cd85930ad131e60708384979703945e54c778822125a63aca1107b22862639c3c906c610441c14c618a3e31843974c71918201aa637c6b10e0d31b63db886e98d71844634c0e50c61319e3b28c5896432c844614c65861e0aca631c46308093186273855a9687229c5a14c5f88c6103c2624c5d884e21ca62dc0e50709316627b872e98af024c40a88d512b625c2156c2ad056219cc338815d02c2159c2b28b3e927b25dc49e4c5589c2169428d4c45912e3112629c38707120ebc20784c897e3180c5f8445388aa114a628c5ab0b521d02626cc4d189f1fd443e4c4d978a21f2625c1f90e09312640f885e988721f43fa87f71885311e3a389b2988b21f43f987f1188701fc22a888098830f2c61fc04b027130f632d8708987711441cb4c39869e121a61bc6b1111d2dfe40f8b7e986b03fc32b815098671ac460c4c3186ae1302617c7b30e8130b635986e6985714443224c2984aa0e92613c47317b930964da87bd1361308e184849a984311b44464c1f934230765e689a498371ae460cc46d111d305e19e827e982b091c3c18742924325e44904c138fb6220a608c2470f061f643a14beb8b6e2faa607c3d917a92eee1ec8bba980300b4013876b1801303621d839498170f641ab84be9813257446bc0931172235a603c41d07e530162f586ea9807219c3194c018bd615125ffc5eb0d621baa5fec44711092fee220888097f31fb403f4bf78fb2216a5fac7b310e12fce288874097e31fb44304be98fe22fa25f7cbcd13412f0e015802917850c9e19380a697db1af43758beb8b72222a5f4c7f300fd2f9e207840697cb143431d48e992ee23a25f1c1d109092f8644785c511192f7e0498165119e23ae4bc88ea97bb1ae44474bdb88a222025ecc64d0b86222a5ebc80d11152f561ab84c697a7111c2034bd18a26190c5e7c3930e912f360168029179718443194bc9882e21ca5e3c5070c752f163fb807e973700b40148b9a97870d8c1c34bc1805600a45dfc361070d2ef635a888e97770d5c2644bb987b20e525dbc41107e1114e229807e976b00ac01483869767144431d4bb187b2091c14e4baf848e0e525d6c50500452eae3e389b097531a2c4394ba792ea241a5d2c5110ac12e8e3f0887e974300ac013827e927325d449c4b9f8fd62e7644a887c9737184c3194b9982262692488c96f12212e5e1b1841d07052e561b083b3070d2e4e27b873297231f343e7806a971f144c31c839b089e113403f4b8d8c2621a25c5c20d119a233c45388ab11f622a4119870f001d0c0e18182b2971324f44bb892a970f1d1c3a185ad0fde01fa5c2c7470e8616b428a4b8385921ec25c0c70d0f6a1e6a5bfc81d014d2df640b87b096f718cc39980d704420e6a5bbcb7709c6173c3a68533014e1614300831d0b4e216a5bcc70d0f7a1e625bbc5d30656029a5bac17302f605e45ba8023057a0b0c03f8571014d2dd60b981790aea15ec03f82b9014d2dce2d382f100fd2dc62d3887c96df294c0728a8496472c8c0074b6d81ae18c25b5c16b080d2da6110874896cf035c1c34b65880e07443404b6382f61a025b0c47f080d2d7e08983a696bb13dc3174b5b900a1eaa5acc8a9001d2d5e007822f16792d562258b3296a71eb43d882fd0b4e01fa5a8c327043d2d3e0b98b32969b233c5a5c06b169322ac4614b4784c20cb25a2c8a701be2d0e452800e968316043d74b3f801e2cf603588a5167725dc4604b398ebe1cc259bc8cd12ee251a59ac2f108092cce3f487e700fd2cc621d8406965f11cc4464b2d8f8e2cae2138870965313dc5604b278a562c962bd84e49647024c4548979119d2c864558b1f919e024a58ec4e10f552c6e07f839896332c5c58c83c1077a091c5314b19875e0e5458bc3b7077a29ea58ac03101a2066c0be809500fd) (ReplayFast.packedGroup 6 0x19026a9c2f508b535464bb88cc9a9f13842c24d4d8062068c5f44d4b806200d43214d498ef634924b5c97712d5351e1b183829a8b13dc29e4d43900a240a6a0c7bd10dd34fe19e883c9a7b139c3974bf7817202dc40b8bf69a77192c2a14b95845a2e5269cc0b9016e1ecc42e8861102e1dd451a87bd146133fe2318cfe9a6f0e6c5084d358e8228c2699cc5f111934c623184c4823b118c05b80b508e611b450a8a19088212fc0a0811c9a5f039431b4d2d87be12fa695c4bf08c6223208ec09513920474694c0d3080d33ee67d838699b7201466d4d27829e2822692c0b9016e1ecc3de885b102e28d2691c04b04f53486402888c9a3f1864359864c974b02e40598ba49a3b1ad46714d1b8d8232fa68cccbf1471345e2f5853c9a2b1ddc5f94d138f022fca688c6b51115343e1238d0d8ef21d1a685c467111932b651a87b51959342638687309a0f1de43a04d0591a2024a681c7750e81340630c86b30c9d323e00f817b191d2c661d784bf163133fe08483a699fb1f1c3974cfb845a283267cc619198d33de20e887299eb1f1c4374cf381fe055a678c7b310dd33be1b0838299db1ecc43f4ceb87ce0e62246c48d0dcd33a61f080ff07cd339e3d9872e99cb03941c34ce38bd61b92670c22d0705337e2628cdd88c6223a66dc8070f5628d266cc18d0dcd335e20883f299ab05545044cd381ae32c2668c1e30dcd333e2078872999b08b41c54ccb8c22193a664c0d701ca0e5c5084cc78226193a662c33d1069330e402885a998318443174cbf900e222a65ec70d0f6a1cc265dc4f70c6532e63b28b92996f139c3194cb5871632ce2078884996318443184cad8e1a056c3984cab83b21baa64dc06b0ad224f44604c9586d2324e30888689923161433e4c8f8b0a1a12643c0b701661d743b382a51419240e35c888a914f044c50448a5822621d61b483a6871f17ac41e415b946a1c340ad8a0d045a284451e876710ea2294453838f120628642288a410f7a32843974903946a056c50688a5114e240c24483e69207103c1168a110e1a321c1ed8a19081e0ebc1108903088e219c50a8465074a09a424a48a782b6283443a822d142208844538a09190703fc1cd48a782b628341168a1104420e6c512815b141a229443a80d70226229a5bdc4f50e5d2cf627585210a812c6e30d8b42914f0ebc09a804b04d6287432a8a2d0752219c64148a582b628341168a1104420e5443a8a25147a056c5068a35081e22944538a410f7a21da453c221045a284458d8a0907ae229c5168655143a012c1cc80d7022604d259dc465074d229e1108c9a914b103c110815b141a08b45088a2510ea2c6c5048a3d0ece28d438688a7088e285459d88a511521cbc51c87b3173a326c51648a5845a2844110859b0732035c07f88a514112cee30e8caa914f321c51a48a587ae08b45088225045627144c180a908a2325450c8a2d0caa287402584eb0272003c0ee8b3c90eb28f4512815b141a1d9c1168a11044a08ac1108a3500da261c5108611193221d451688a5191e0e641ca84f701ae103c50e86310cb6282408283d7017632b4520845119262862452ca3502b628341158225045a28445128a3d0ece288464c88750e1a184411089c5130602a404c807100da261c6568a411206282459d8cb107362dec08284f1003e02ec068800f0b0a229445388c100d61a4c3418a2896773264648863109e22cea658ca350442056c506822b044a08b45088a3d0ece28943868a210c22326443a83af195a29042238a1510d20dc42288a19081e240c5048a2d192622a43978a39195f1ecc5ce4c93844a08ac4e28983015213c4316800f114a229c460806b03ba324a656ca2d14423264308870d138a260c054806d130e1ef43978c6709e2287432d8a09167618c4352806b1182229c452800f017604141cd840f18e921d63868a210c22088436d865f195a18bc318872d01ae0e641cd8903081e21d45204cad8e1a18444e2898301521a6c34e8a4100d6230445388a51206323c1ca84f1088e003c50a8cab86e221a2481c14912060e6a654ca2d194f1a6c4374ca5912a221a651c897110d32862738642993f1ecc4424c9d8c2a185c59f4c9b991632562078451192a286264cc70d0f7e325e27c872e992b0f5c0f18c93893a09cc09c4c918e1a1cbc31b862f0f7e185459d4c8f8c2218cc645c0d70731321e5208c758f7a21c259dc9c5130602a406d80e3167d240e2238a1506d221a245ac113026d056e0ad8a3c901311b41d2415b844228d405b80b3012e01bc0ad8809053e095412f82cd054a28d438c8809115228e41d780b9016e025c04a807100de22ac45a8a19090a11b41d2888d06d2201450a885b10be200445cc87b080922d61ef8a09115f044c51248ab875e0eac1d4846d06c231d2454c70d0f6a1d7c39748098e1a1d743be872f0f6a28e20adca351172056c51c472b83ba038409941bd92f222a20adc8b5145a1cac3968267044227144c180b7016602a45128b3b04aa081c14f829b0efe287433184f509d617ac1ef883d1066286416f83091012096c4818905120e229c45588af118222a4468806b001e024c0f0811502b61aec23581bc967728943968221016e02d40598b3b0212044c5048c87075e0edc152814d14221dfc07f865c990f2894110872d0e562cec0898a090212)) (q (ReplayFast.packedGroup 6 0x287c23c847b1c1237744454e098d721b2404988d3119a25bc4bb88f71176014409a813701c207a26e3ca211346371a703c1f9098906f60de800e9b8b37142624e0581b20332701c7ad0582216c16386010bf601fc5b580a69c0309546eec77f1bed36ee19f8b4980d62d2448c492f92ea24ba6d3c3071a530c141d24c61858e1012483ca211346241c3c28d9114fe0d846308a4d076a369c1a88d29081e10fc1c1807f044236de28787469a532b346308a4d0226241c6c88a7f076a0d8469487851b4e0d4456c83a904aa0d2c51089a30986101c20281d5033236dc03f82a10a1e08ec3a087e30599369e4838d9114fe318452683b5159a1e1469484c1098e103c0ea8ddd1b6e2b62630c9071b2229fc1b087851a5228844d1805315b20edc5c5834b06a2318403f850f0e821d1c3f1822104760b341c1840f0809318621f81f509852e2e2608dbb0549241e3bf8d2915a62b345c58a4d02262b641e18da706ae2b5c700832f04ce287c4f18835107a20142ee85b9101e23443298c610a3e0a243ad48d18d96222404983ab074e23441b58975120e096a6dec867198d36b64bc892c9b4f1304263840f0876075453f8db706c20e0c6d683a897172b4c6948acd0a6a099c50f89a113c6268c0298dbd065e0d5c56b8e010efe367c56886b9106a20f4406880f0bba17a46308117022a024c4678979125a360c11082a1181a1d6453f855b045e139c5c5872e98c3193c329886318c1367e0298d9f1b4d38063d987c71bff37ec56d4dbd9a522b6402984c1081e10ec53f8361076e36f26fdc441110536b61108dac9b9f1ed456a4d9f8cb607ec0ab8d9f098536f61c182211b331dfc1524d29959a14d44d18d2915b236641978357097a12d456b84071b7a1e146c88a7f06c20edc6fe8df1149a044c1d383a904aa37ec44c8adb1b9e37de40288891bed37f6068819b020d36f66cc84b5080a0d5c56b84bd06a20cbc5668ad91a52122450f89e313462b4c6de839714fe0d841db8df1149a044c1d383a90622095423d877f1be60a840248db7026a03846fd86db113207a456d88f10f8e25dc41a88cd101a024a6fdcad11bae37e635c88051bef194c6fac51f0eb537ce10d82509be3014c0a64dbd9b3212d4202840706a20d2c4f28a21134603440cd810700fe303411c82cd1b7a14046f6c5771b6314b42724d99959a2b646948a211346366456987851b2229fc1b083b71bda293408983a904aa0a8c6d88db71bdf075425f4ded8f0a014c15282a3044208ec12283870706035c207814d080a07d419082cd1bd701fc3f18d8a9b332b3456c8deb149a044c1e1877f1bda2b5c44d8ad10cbe375c4028d989bdb1dfc56c8a21104e37b444c8adb0f8e21c420784bf03aa1bf437f8db70abe1d641514ded9b82110444e4deb959a34a451089a300a6369c56886b90efe0a9415182190eaa09846f58ad71b2e075425b81f50dd610142ee82ed059a216c3ee807e9bd728844d18827197e227456a8441097e07d46f4cb331109373e41a883b0f9a373a6f3c21d0809379616684049b7b36f40114de38d1621ba6eec3611b720a926ecc113149936de0248053149a044c1e181369a5327946ec8db70f0a279451089a31bba2b6c694840f087e10f403f8ddf8a1e2fd43a04dd993ca36dc56989e5159a1dfc6ec89e51bba2b6c4d188270f8e22746ef8121038237866d184be9bbf014c32d81fb02ae12fc6cfc0cf1b3d37762208d29897e34a40e081229bb70bb42024dd995ae226c6eb88051b2e070425b8d29024536de25a8d291b6e048a6ebc90315a1375612a83a89ba71bdc25f4dd190fe2b6a6e4ca211346103c220843f087a0e0c6e48ada9b9f287c4f1889d0db6222c4468beb0bda06ec23c8b369b9b143c3a24dcb8bfe1c0a6e4c07f0442143c43887b30e89371e2078441087e10f456d807f0c0221c43d988609b8b36ac2034b37966e024a6e1c2c9080937062038dab097d36fe358888a9b7b03442034dbb881e36e611083829b6f071c2034db58a0a1d026d8c40f096a36c26d9c7c7106a21c4197840f098136c61c18221053936be5ba867c9b5b095414d4dab837e06640ff4da983aa1baa6d3c05303f6196c0aa4da5854e2e025d6c23b1759368e20788709b431f1c4384d9f887610fc0834d9d8c322b3a6cdc89b0c0a217a6ccc6b90ca6147c6cb81d5026e1bac02485dd0abd365e51089a3098e12fc44b840f087e10f456d887100fe1ecc300885a9b2b1f743d54d9394fe36461238c0c9b1f15cc2be807f004610fc6c6c16f080d362e28787409b131034202819d16a5361e1d783b714fe10ec25f4bf98f6620f23fdc7b30f591fbe3f78bf88ff31fe403e87fa9b0b0cfc0498d51122d24d64bb89349b071cc439b870f09f536063b18cc49aff0da46bec47307e535ee03d80790ff935e644084838d0219f417e819d16e201fa240c483014212026bbc8c712de23dc4608977119a223c445831508f6024c5f685c303ca35d608986529ae71a84439818f0dcd35c623d8d6f8d96223a6b6ca6d15f62a6c19e84670929175e29985c90bae216a6b5c325059935a614a82930ac1359e35b86eb1acb16d43264d6380f601f422d4d6187320e540d181049abf2a7c20b8ab2970b2e1401a87469abb0da46adc4650749356627b8abe9aaf08ec3a14327808a0c9a6aac031006a) (ReplayFast.packedGroup 6 0x10ec0fd8a7f00ae0d841db877d171514e656c8537120e2aec50f89a113c6374453f8539125a0cbc41d88350bc21ecc6ff8b91876e0d84446847908f6024c4678979118636bc5c84db3832a21ca496c53915b2374453f83b706c223445688537120e279451089a30982131c22081fb15b6015c6d98b8b0ef22b4a29cc8d115a214dc51089a3100e2b5429c8adb0882130c44181f9166514e64688ad11ba229fc705835106960cbc406880f15b20edc1b08537120e2aec1338a1f1342278c29c882b0f8e1f345668d710126233c466897912ee230c49688bb1c66013427f4539900e2b5440289e51442268c41e8871081e130c0ea81f903e607ec03f80a7149a15cc29c87ab0fc62b4a705cad9076e14dc4838dd5159937464688ad115b214dc4838abb04ce2794510843b1b2213042618ad3065e0d2c0ea81f303f6029c5268e3b0a7220d46d987b31ba114e62d88a1f13c6203c41585391599234656c8537120e2aec50f89a113c628844d18e0b15ae0d5c26084c7081e10ec220843f087a075453f8adb00fe0d841db8129070621c42c582e7169e38b44468bed11a135466a880929c172b644838abb0a6e287c4d089e30bd638ec53f8361076e382c419883b065e369c26084c70882075456d86eb0d7a3872705c907157617ac71d8a7f0a6e287c4d089e3100a203c406880715aa382c197883d0f6637fc70ecb4f1c5a3872705c4c703aa382a71dc53713ca28844d1843b0982130c197834b06a220ec41e8b31100a201c3d981bf03322b54053807f1c7315cc3d54e3785e20b3271ac361149a122450f89a10bd620cc41d87b305c6369c19f891912f2230c6ff8e339c362e426eac36113ca28844d184c1098e103c0fd8383149a015c11081131baa0a6a6bbc5790f5514de56c89071576122450f89a113c614dc56b8357112e226c56d8ad11c6a0ebc1ef83d9149a29fc7168e2f1c522b3435c8d769c5f38b41b08b4f04ce287c4d089e31c6e223444584790d7a024c4678979118623f47178e3310e610b403585990b3a1bb42a2812b025a0ea41c38207046538de1b08b4f15ae04a471b86bd0b72170c372854310da04b41c24e3786c2389c7168a1f1342278c04988cf11aa25e44ad88c312e238cc439842d00d61f0c40a4e3595b214dc56b889715b6241c55d889b15a20d5c2448a1f1342278c56689030d7235cc6bb8e3514fe0d841db81291c5207547198ccf999e12fa71ac53715ae225c56d89071576226c5688acd17ba11e450f89e30d7235cc2448d7712062d3c4d0843b181636440ea8ad317da1bac71780930bca21c446a806b12b60b944b887310e1a2052719c69f10da01ac718c2e7070504a67168361076e389c4028b4f04ce287c4d089e317da024c46788cd12f225dc461892d117638a43d98e2f15a61e0c42d85dd0dd61bb4444869f10da13fc1d383850252013227fc5430a8a133427f4e2f8fa21f4c0354e2d8d4238ae21788729c5321c4437842f085a1a7c0354e27862a0c4c1d24b4f88f62d2635f888e8a6f2b644838abb0912099c50f89a113c614dc1d783df07b212c45268a7f06c22b3408983a7075211e423d8255169e1b6c44c8adb1c36375c4458b490d9238765908b909baf11ec23c811304ce287c4f1880d012637dc469877912de2b4c47b87c703d214e25a7c8271442268c568889d1bae1ae44038cc715aa18645678885169e101a460c88d08f211ec5a487cf1c362e4446088c312ee25e4466891901260cfc2f0883a9c370384217838491a311e45a6453795b2241c55d848904ce287c4d089e3159a14dc468889915b635c4446888b08f21b2404988cf119a25e44bb88c3122e386c3e38b9115a6364453f8def86c20edc6d7c42f1c4621ca468c82715a222742f586b9088220ec375832f1bdd14de56c890715762b346d78a1f1342278c51089a3100a203c406880715aa387436d889915b635c404988cf12f2230c4a888d1065e0d4429b87b30f8e2e443d58ad30306364403f8a7f0b4a0d841db842f1c4b36e43a24537943e2684438883d10de065c2f386a700d61b0430c82e5085a193453f85371b221cdc56948d1943e20344f1880f15b2241c6b88093119e25e446189a111a207ec25f8d87081e10ec438887314fe2e441b08e23832a0e12468c26713ca287c4f18a211346293402b811307860a8c46882551c43331c43383a89c3b241c55d8acd104e2b4444e85eb0d72110470e4e159c2a029a70fc21b080936be6d78adb11322b444838abb0bd6110456686b91c3b1bac0ea84bf065e327c41e4e159c2a101a705c9e51442268c37586b10d6a2b3c33e868116ea36226d7c82713ca28844d1886b113a2b343bc8ad30f8e21c42078407080a382c44586b10d8236ba705cad90f8e241c55d887110de065c2078d710db612241338a1f1342278c407880d0126233c469897912de230c47b81e90a7229340fd84bf065e0a4441e8c0d0bce29fc216806a969321c44198e0b085e10b42f38b48919301ac4ad88c89c3721c441a82e1067d386636086190c9914e608983c3026e2344329864f0a72385e431872e9c2b05d40114e138f661d22708c7b710e1383e3458ace9c1b21642d5885e9c1720d4438842d067d377608483a89b5f36bc5674907920e0f7c52683d914fe0d8413384890a6a0ebc5668113074e0ea412a89e31342))) (q (q (ReplayFast.packedGroup 6 0x8ec71b4d8d96ea2eb46c64deb95b204a456b875f15a6363c3b983df07b229346e08a7e975b1f943d287e310422eb42044ddf95b2363c3b98d91097e29fc0fd8dc5949a370629a848904ce287c4d089e3159a044c44586cb1c12365e23c888c9b1b2dd46cb87469ad305cc3404b9180a6055a5bac7410e863634287824500fd14e63b981290eba28844d1853916ea2aec56c876b0eca2b5c569835710b21fbc21f84c503f223025bac773143e26844f18b75081e10ec2208a7f15b635a41ab8ad715b22b3444586c9172221c26b4cb7508822b6c21e8a21134610fc03f840f0a7204a43ae8e0d15ae2b643af8ddf15a52dd629c81290eba279451089a316ea0d5c1a5835115ae101c2028ad90ebe2b4c70082cd04be08ec3ad87470a5e143c5d6c0a702d601fa5bac5390ee604a43ae8a211346130426283df15b237146cd81f915ae1d7c5698b7500fe143c6288acd0e821d1c2d38d690de6222c33e8b8a8a7304a429c835715ae2eb455d8db78ed62b626cbc50f0ffd2eb656c853906ae2b5c094875f15a6268c4f2875d096a0d441a58a21080e10146cb88991c5e0b345d6823b1b6d365e5668ad713ca28844d18ad1113a1ae470e8cbf15a936363a087430a0a08ec6c680228a731dcc0948ad90a722aec3b58d9395ae226c4604d8f875e0edc6c9453982521d7451089a30a72110421f84b1096e10f403f8d9715b22b6c207875d15ae1d7c5698dd71c222b5229cc539120f226c467453995b214e40948ad70ebe2b4c4d189e50eba1dcc5108407080a233c44c890716ea2b345d6888b00f6143c35886c10e822b3c5b9867c975b01fc3ff816f0e822eb43a14b75880a0bc44b24907880a101c16482c70582382c3ad82831bae1d1c03f850502de008a467c7731183241c568453995b204a456b875f15a612fc4d189e50eba1dcc5108407080a066446788990dee1bf437f853916ea0bc43ff850f0aae230429682c3159a008c0bd888b17171b045674b75880a101c4b2807f0a1e16bc2ab85cf16ea14b42c44965848a1d0a29cc40505920b1c1608e0b0a72363c2ed48cf82521d742028a21171637044b2805304c2097c152824505991dce094875d13ca28844d188050ee6233c1ab835115ae2b643b5875f15762b4c4038ad51c0210fc6f54e019b120b241a8834b1c16101c70a875b0fc60a1c03f8dd18332130a467c1290ee620143ae88cf087e28844d1843d00fe383456b88291c01233e094877309820f7c1ec8a7f06c229341d7875d159a044c1d483a7119b09546fb4773900a04a43ae8a211346374456b835715b21dcc207843b087e12c425b843d14fe361c03f8361119a2aec3b28ad30fde216c2d48e24919b20146cb47739ba22b5c44b8adb15b2226c5688357100a04a43ae8a1f1342278c51087730a6a1d945698e03075e0f6453f8361169e389c4618e3515a9230e71688110126233c4bc88c3119a38a271ac7d90f56216c2e385a30c0d380e0948dd115ae2b643b9876515a6226c568889715b60d5c50f89a113c612fc6c881d514fe0d841db8e2d169e2fb47138093119e23544bc895b118625c47148815119b1f143e1806a8ee72aec6e88ad711362b4444b8adb06ae2014094875d13ca28847018ad5102620443b988cd10b625946f382611c6e10124b2c2a300a63702466c3570bf638d23b9c267143e26844f183d914fe2d3c04988cf119a25e44bb88c312ca38a43de87729c6b12fc29c82610eb6153c1514e039ba22b5c44b8adb11362b441ab880502521d744f28a211346380c3d988d110de1a2c5678e3382e6101a6e8c80502521d744f28a21134637441a58351096a201c56a8ad90ed61d7c55d8ad31c5f38543f1807f080e10140b782c90f4e008c705850509c938763f08e15880a1d0c16482810eb6382e297852d1c29374609488291ba2380620784411bff21c456d4dd78fc61eac2d287409ba304a45668ad90ed62aec6eb83af07be0f645268a7f02260d846e84dd78252201c56a8b8b15b21d7c569876b15762b3425f8d9103f629fc5268361076e044c6e8c3a91c020e9a5c5c82702522b6444e875f15a624b63f08884918314bc29cc0a7037e101a29bc1cb080d12be30c8acc825304a44608ad70a7214dc51089a311161ac44838ad1125a10fc257843d00fe2d1e3018706925b230456b83570252241c568853713ca28844d184c503f207cc5a389e514422dfa483c903159904a629b892d100a230456b835715b2241c55d853907be29341ec8a7f075e14dc51089a30252103c21f843d10e201fc3d98e2f10ba180c5684129900a230456b83570a720f6453f853715b2241c55d89e51442268c26281d502522b440fc81f3168f1df442f8e0d10b217f403f80a705e22d1a468c7dd0fbe01fa460c907157614e41ef8a4d07b229fc1d785370912099c50f89a113c628844d188d111822b6c2208e3515a2374456a8b8b03f21314441832f0f6620d26e8ca1f13c632fc44681bb19da0d8441a88331b4e178404988cd12ee245c19f82e105be0e0a5c5cb3310fd2c86160840491830d8446048d18a6e2344496cbfb15b5234656c8907157614e41ef8a4d07b229fc1b083af0912287c4d089e31c3623445668113074e0ea412a8dd691a320344078e1d169e2c8471445398a6e2b6448389e51442268c4688ad10a722b5c1ab84c1098e) (ReplayFast.packedGroup 6 0x1ae456e4e6386d20e92730cafd0d162bca72fc5cb0baa157a72ec4170929396e5318763156939661648d889caf17a42f18b4c9cab15442aa885a9ca7258c63a89789ca3040422783969c9f382454b4e4d87860f045214e4b87ae012c13f4e49838a07fa723c7ef00fe144c3a44e45864a0ca410f4e439c122a8a720c2c911a21eb271fc8d10f5538f62ea85d109c938ee0e781209c6b38245234e1d9c123872717c1cb02f938a604c80950dad38963de872e9c3b30645484e1592f2258c705c70d0e5d37566ea8b090f7a2c0a704c473111d380e05086d68dab00cc01883988da71b5405186d29c03027c04d86d69bfb073c0914df38ec61db45824059816601626f5c2570751377e1dc83bb148537563db87c7160137264df8a3d00fd371e07e863e9b83044c52849dd93ba21bc438841d150a1a2c5414d9386b60bdc656c2eb0f59313627085071409192632483a8940b1eac4f4880294031d244f2c21b13c927f61168b9693f30e641cb82f9049927764ee886e93eb0d8c1e28ce093e311941dc849493db160427249e98f560bc43d849e585da092a4f0cb1d0a26160c3d549dd95361a2c54c49d986c2364a4eac899189927463af8cac804726ec01149cd934e27524e4c9a313a1271e4cd89cc9387270c4e44987935e271a4bec9bf12f925e64db897892ef267c4bb4975932625d24b7c98b12dd258e4d9896292c3263c4b0495f932e257a4adc9ab12b5029e4c380a692a3261c4a8494d930a2532020c02f008100de4bf80369253009449449818066370202cc02f00b10156017805480af00bc02b404f8156013a026c0ab009901460558050809f00e4027404d80720132028c03900a1029e4c080a68037006c05340198032029a00bc017014d008e4fe802293ab27a401149d193ca008a4e6c9dd004527265028022938f27c4011497d9402008a4bcc9f9004525de4f0802292eb2754011496f939a008a4b1c9f5004525864e8802292bf2764011495b93da008a4a8c9c9004525364e38022813b0274011409b8136008a023c047004501160228022808301040114037806e008a494c97d0045027e04f80228087010c011406b925201aa007c929001d024e4ad80929167256c459494392b6250a47cc95b11f1231e4b788c6916f25bc45b48b192de22c2498c96f1261234e4ba88d28c4725d431148ad92ea22b247fc97511fd23964ba88e491bb25d446e48bf92ea22fa38bc9790e2d24fe4bc8950921b25e449f490b92f2243247ec97911f9236e4bc88da91c325dc48548d592ee238238bc95f0e2d234e4b087169197258c38b4623929a188a049c8d50125231e469809280d7232c03548c5918a01aa45bc8c700d5003e45b800e916722cc00748b19162003a456c8ad001d2e3e01a8b8e96ef011c5bb45d7808e175a395c3c70e5537161db8bc0823300ec08c4343815e0d0a1a0c0af06810d16057834483cb02b40f241e9815a07a20f3c0ad03cd03ae01480ea81db00a4076433f815e0cfa11ac02b046908c60158230846700ac119425b807a096a294c03f0a51149e01f852689fb00b427e44fb805a13ea2f6c0b10bd9013e013804e809b009c02645f1816217c22f7c0b10bdd0146013805081d300a40744dc185da37ca6c8c3d91b212fde3ba8bf68c1b02e43064533808e14ca28cc0350a31016602080588c1f02e430746078172181a305c0b90c15182605c8608820700c4081410580620412083c031020d0d6e05b835a86b302dc1ac435f816e0d7a0fec0b503f9080e05a820280ab010402a40578082015a181c2d7060507fe05a81fe8243010c090411f8086047a132c04504c9048e02181228a2b00d428a435d816e0d72129c03304a5080605a82008a3700d428d4517806a145a28ec0350a3909460198250849b00cc126424f8066093a125c033049536ae05a8daa9b6f00c46fe4d4f8b4a353a62ac03518a9367e11c82430599364e432836b04621cc26c7c7e30e852ec60f183c7092d2dfe44b8bfa82532ec41ab812913ca288423e847f014e118c5bf877d159a364c42f85fd1b1d364e56681291762118c44d8d8f97ba2b426c6c05302a9361e403888c991f118c5ee4bb195ae04a44f28a2108fa11fc0538463159a223c44686b10d82201c5678ad50afe19f25d6c7070e0207ec3304b7583ea1322483c5d90b96217a467c8590b9a2182460c57f10421eaa3b9c0ef034914e61da8b5e825304a44608abb0a720d5c6db8ad68a73230455d85390ee604a43ae89e514421d5456c8acd0ed61d9456b8ad3103a205c5bf8d8f176229fc44586b10d721b045688acf11362fc40f98dd502f2323c1ef811f03a5230629c877302521d7451089a3119e10fc21e807f120e0d5c56b875315b21d7c4608ad30bfe143c2ad828f0e8d241e467890702521d7456c8b7515a61d7c6e38ad696eb233c21e8a21134610fc03f853902521d742878b750ea61d1c62882930ab52dd63b988c1119e10ec53f8ad9076e268c483877316e9233e46783d914fe0f7c52683af0ee63702467c129120e2b643b989a309820d5c56b875f15a6363c6c88a7f119e2dd66cf8dc4920f241c0948773096a2b6425b8d8716ea2b4c21d8a7f06c21d746e44b7595b21d7c6c94907920e2b640948ad70ebe2b4c29c875d13ca28844d188cf113237ac6ef834b06a22dd46c68405175a)) (q (ReplayFast.packedGroup 6 0x1d8c6844f218b8a184436588690e221c3c79d4d7995f6201c57c462b9cea35e43158a771e423d1452e4f519dc231a47a7c6150c2e06f27a2c0e5079628fc50183630cca0e1c2398f3e9e6f08741654f2194ee0ecc3328a77162628fc5018f211572119c796cf3f18e53c864e08a3f0912280c0928e6f08e61792737ceb91e1a088c79f8f2d08ee11d44448e6e8c5735e43158e749cf710445d8462b8c5639ec776ce6b14e939ee1d9862b86c6199479084891cf63d143158bb51e1a3ae46a38387081e037c0728f371e823d0c2f2847708ea0fac73786bd0d7222246a88c711dda2b845d189b71e5728946214e6f9e56079473745e586c60e1c07280df1d723c345da888d111e1afc35e8f4f1e4e354458f88bb11e2245c63888eb1dc207940b286ed07f217942f4820f009e0d0c13b4f4f86120c3c189827707f209e40b2877111da3d3645f804e9e6f0d8c5da87671e963cdc01c803d04f53d2e05580af04fd0aae15583f68c573d143154f4989ee1da43178863172518ae1b1862b070d3b96184831304f118ae7878a3b13fe26f43158ee49e8f0c3c5a64f4589120d8c332802b045a088c1148f0d1e823d0c7968f3f111211dc23a8e6f1e5607940728f2717d620443728699193a2324434863309a6232a7a1c97f138a310c4f94f3f911e1af435f888d1e1a088c01583631e7e08a4111822d00560d8c34c8ee1193a232458f886910260c3c46584d307e20e043194f41930a02a46218a2e9e7f3cd479d86150c5e3cf626988689e7722c445688ef1a0a059479d4f0f937e28f46218b049cf70d8c5058a0d131a263c4e78c4314de3c3c1c38e7b0c57218c31587351e231ecc43e4f0f941a263c6218a6f139e26345058f11044e3c3c7964f3b861e0fe279ccd51163e31c477084f90c6d3cb6786888b111a1afc35e84751e4f35446828b1f18e23b842768f3511593c867938f2d0d723c845554f3786c608b43b38edd1cf53cd630b80df0c6113b630a84ed0c5d3c867938f2d0d721ac42338411111a21f477c8a251e413cce1b1838501be27fc51d8e81874e389c74081189e6318bc797c4e70e913cb61b1888f08ee11d42338a1713b626647868eb91cde3cac0f280e51e2e0e12795c8f111e635447708f2997d61b92793c3630cca282c4e78a6308ce1044446888f0d7e1af4786838507e60fc406f8bde9e4b1d244d94f2389ee1cda790c4831e3f26cc3f087eb136e201c4dd4f1d9606201c5804f1b9566201c55a4f198e1a2b8a78bc40f11013c5627b86369e270afc3d64f0f931e28346228a73100e3c3a788c419131e28341b1822f05b229bc1f88c4308ce298a787ce8514e13c361b1841b1e0f039c1c24d799cea35e47834f0b838a1312784c01b002e0112783ce091e0b1ae45744f03809609f2776cf010e263bb2780c79b0b261e8277fc7d91d393bee3f287489deb012c2a24e9d8eea1d0a6bccd791d393bce3e485e910653a8e38688131d453a7653389a314423bcc35884829d330d8c23384111de935e66a58e991af20f341e28a3d156e3a746218c451cb72c14587822d1be632f26bcce99110221f417e840f1a960fa472d86b11af21a0433e807101322c5477c864314621f846a74e5b9d322204207887d1a960fa444784671cb63be477d8c431dfb1f843f58d199a3228d277dcd4b14623a146228b01197e2c0a77cc22d1a8d37263d984e70b5a1cdc3b38dc89cb7220443e82fd0f66352c50c845b090606740d186830c8617442738d4f0fc21f6c5588e5b1def08b439b4e2f88aa114c5b885ad0d0638bc3214e999a96283424186b1111e119c5318e85188a3a645384bdf861e2f7a77ac38507e612545d88497017e061419880eb11ba3412241c881090621f2779c9a314423bcc5698c431d622aa2779c9a3144208b44fa8aa9188a2b5c3b18cbd1d0a2b52778c5d11a9d38be0688e2e9ddf20146df4eed8e2a06f458f8eeb88ea3ba6409888c9dcf201c5974ee5845a39ea771c32f10753b8634e869916953b7e1e68eb986c63ae276ec3871db7218c3158732993b088c1148c9c9db3185430b8b429daf1a6475f4ed59d6229ea769cec510d23b4631088ac9d9f035c31f47d78fae01ac4b44ecd899a14a2765c5eb1d93201c4194ec78ee22b0a762c7130c3e21a2761c1e50dd93b063448ebf8bca1b9213acc7304ea125275ec7470e820bec1254eaf94ea3abc5874ebb867a125275cc41904520e0a75bcb090bd62b12156c2ad07e13ad63f0887c9d671a1c3184eb188ce223a757c33d078a1252756c473074d3aae4038d109d531c4c15a4ea781fa1912752c33310753a8e3988b1f0f7e2d2a750c47708ea2d3274fc61910d13a764df8a3d1d0a2c2a74dc40f070505860b08b3e9d3332fc5394e9791ba231274ac59f18e13a4e2f585429d23031433c4e8f816202b43754e8d8e1a21a2745ca290036005c00c895a9d130d8c4344e739ce6058a743c7111cf93a1643e888108aa2cca2ddc5bb09fa24ac741c9350a4d3a064728d049cff079445b88f69cfb00fc2dd8527001e24ea73dc36310d20e1c6a3870f0e22039c06f8419168631c473cc6991cef13e43174e759cd23822739c8eb163d39c646d80e89cdf1b9c5f68699169939b673683d30792297a736ca63079a29ea735c3c1076e297a4fac41113e939a67328aeb1ccf1b0456f4e658d6a) (q (ReplayFast.packedGroup 6 0xb6c1878ee1163d39ee36e86bd0d7e1ac41b18f2d079639ec56d89a1143e278c56c8edf1d321a04554815918f2225c56b876d1fc622341fc8805100e203c1538ad5163e242c5a587ad056a166c3f08223042a1ccc5694fe391123f444198fe18b3e2d2a73dc3cb0dbe039473d80ab027139ee1e586bd0d7e199479f8b13137a27fc7f1888d1cf62adc44b8b0f101e3f8458f4fe39e7e27fc4de83cb0d7a3f447f0ceb91dc13cb635c8f2d15993cce58f890b05693cb635c866514461ae435e86bf1e5a2c4c4de89ff08e60ecc5978f330822106455b8ee1112e2c7c4078b0e855718ac70483630d7e1af435c82ab141626344e78a7514ce39ac2398b2f1e6a3a047318e2701ca31a458f8387040e3d3a155c6bd0d7e19941b18fe107960aac56d8a1f13c62b6476f8473165e3a645548c79074e398c71388970216095c58f8ad711d6242c40381651fb30ad41fc42ab8cca39bc79f8b1308e60aac5974f3f8d7a1afc7ec84751e7d3f8635c86bd0d7e0d8c7f08adb143e278c56c83cd08e62cbc74c8aa91d020e9c71388970012002c05e80c9163e2b5c1c38869100e08b438b4fe19cde1ae43328ae71e5b0d8c23985e5007600f41d645e5879a2f0c79685e49fbf088c1c34fdd8fc21d227edc2b5041e09ea63cc363083631e2155ce7b156e225c587880f0d6219947378f3f137a27fc35f86bd163e0aac7ed4fd79fae0fc27edc9ff079603947378b1f137a0d8c1c382231ea13cfe07283cb0d7a1afc1b18fd901123cfc1c342ab86c6106463486811e9e05641554fd981ca0f2c1b18edf17860e1c1118f57007600e409a4fd7854e1eb2737c0b1015a1bb22f2c3cd1cde17927eac3cd1e193b0e72b8ec29fa7107c43882dd07e13a964078ea49fa311dc23a8b1e8bbf177c29185429f9f2fac2e185429d5b0da4756462b8c563f365428fcb9f8638227e4c88f08ea11dc439886f0dca39d420f859916993f1e1f883f506e205927e2c65917653f0e35c8a809f83168c3034fbf882e3ef60f184969f7313cc2a24fb59422005c00d801912e93d7e73a8d511f0e23c42cc8ec28c573d7c3158fb91f6a0f343158f5f1f79383e34d8e0e9f7b398467b4fb59ebe18ac7da8fb994da3ebc5354fb59ebe18ac7da89dd93ba3ee27ddce69111d3ee65758fb7883a0d8c67b8f9987e619a444749dd883a351c1118363070a3ae477c8aeb08ea11dc51589ad13de0fa44ee8cf70b3e1a5c5a588c9163e244c4b386c51f323df47628bd70fa93ed67af862b1f663ebc7c7c9a9144e3e3a7d9cfaf1eeb289c4f589a91ee93ec67948acf1f5f1a2c67b41b1836203140b24fad809604da7d5c1b7035a04da7b8c1b31ee13e6605f80c307ee21a41868f849ebf3d7c332862b1f3229b423983b3145626b47d34fa991d605927d3c363083a33dc438859f1d723e940c583f29f4b1a9c45b89549f47107451589ad06c633dc4388e231f43167c35389571d7201aa7cccf5f0c5611cc7cc8f9f9f36223a7cec01912c13e6e35c8a689e8f107467b88710d3e0d8c6a383f1111a0b9c7a34f9987663dfa7cbc0bf01d53e5600c897c9eff19947bf8f8f1f2737144de4e979d2e03aa7c8ca1f1342199456c83cd1f1f0d8c20e8cf71c5a0fcc447869f0d7e3dc275fc69f1d7d3e3605e861d0c9d3e1e5a58f87163d3e2e17a818308bd3e264798b1f03ca177c3754f878d7a39d45f5869f1cfe1baa7c2c79505693e0e0148027173204d27b6cf7f1ed93e0631f8ad89eff0d8c20e8a3b143e3be451780ab01620e1406b864309ce144450d87710a893db61b18bb51eda33dc34f841d10e238b423a84770cca0d8c7bf803b000e00e475c8f71026e23241fb86df1226222c3c882b49eff19947baccf70d3e38b423a847706c610746a38eb91ee2088c5a588c907ee2c7c48986bd056a230c4454f6d9eea0d8c35c8f7f176a3db27bfc03f0076194a7b6ccf70d3e38b47b64f7d9a8e3ae47bdc223167d3db635c846708ea11dc7b68f799d722d2a7bbc61d018a193a7baccf70d3e38b4233847508ee26944f38eb916962c7c35e8f6c9ee7142c31d4f7186c63ae41c288b7017e23bc0b24f6d91e63db458f4f6f8d7a3db65f581e50dd53dae0f28d669ebf18ac7af8f291ecd3da66a88cf70d461a9475c8c709ecf0d8c20e887107e222343d98791054e20143d68af89ecb1e5c15a4f6381ce0e227afcf5f0c552f663648bd89ec3170c3264f5f9ebe3ca45364f5f88ea11dc3328f2913de26b45158afd1ebb0f341b1841d19ee21c476f8d471e1a0e142cf822301be18a463888c5115a21a447488e10e2605947aac2b507ed3ca634d8cf69ceb1af479444ed9aa213b458f462b87d239d4315899314222a3c7aa8a7f09061ac476a8e2f90fa220471784829eab3d545464f5b8e1a2a227acca89100e2a2a7aaca8514be3d545ee8a809eab2a3c508899308ee11d42338a7b18862a1c3b38f549eaf354458f8ee11eae3d3c3184f5781c6036c276cc7109da06f27aaca111326310c5438a0f13a6199443e8c451d0a1ecc5458a890e1a201c4548c990f3232fc27885bd0ad23d4e4868b1e96b33d14434873306de2d627a2c7110e1e06f26b6c6b9199518ae3158d6d15fd3cee658859b0c6535b65368f3b155e0f142088ef915ee0fa443e87eb1ad93cee51689af18862bdc1168c4510fa3a1457d87b315f2) (ReplayFast.packedGroup 6 0x3dd65f585c10a8534ee63c804b1d721b2c364903f111a203c4638b1f11ee3dd40f485e71a7604da81fc8891d42179c4198fdb8b3a3bd27a6d0211c123f6c44f8275078b0f341e28ab684eb410c239827520a62aaa13ac473111a1b0436486cb208640fc23986b10a6a0d8c1f48805100e203c824904706c62ed4757827520a6285c4ed8aa91e7734147a68f3aa093412c827503fa08611cc82483cb0d620d8c5da8be1111a2014403880f209a1b1c360905120a6285c4ed8ab1163e40fc7ba505388223aea828cff115c541361e5836307d24134827904720a23e440728411070e08b45585051955227d4569504f955a27d4576504d87960d8c1f4904b208e41347c8840f082224b4559504d9fe22b52825cff115dd41263b68eaea08f19546f4504386c61b6c58789fb146e2ad41e684670822410c1c283f307e22f844468497031a06d41878ffca0872c3c1e68ab508223be45818363070a3e4406b8ad7185719546154fdb91322c4c588876d1fb311cc5f0888d100e203c8218ae914ba196c76f83cd138228fc50186b10a6a0d8c36586c11a0a2c7c57a88bf1216013c79d8adb17661a045838159045a3f6c1fc4f3b963e242c4758edf079a0d8c3088f0d17be21a45a58f3b06c60e0406f827b02ca084c7ec504395d20f3463c876d138228fc50183630db61b2c36088d7163e255c7ba903f160e410c2cd8bcb0d5141160728632a08731ac56d90418caa2eca13ac3cd0eda09d2757cab708223aba13acb0f04ea2ad281fc22d0f920e1c39880d91e8940f613685448ff71fec41e503b901e223281cd02b206a31c481bc69f0f9a21ba81ac6a12067108443950318f9e40be19c883ca05b35cc75f8c70a057107c814c7cf10e1409e184831304f940961738870a0471f144384f2d86d20e9c7408617017a03147968630a0430aac7e64ff18fc21ddc7f887aca03f18ec80ec4e10b4a145a80dcdad169608ac6c150198d02405e2f28642a02b22fc4624f2f84423cba809c71510d1404658e8514a01f139c806c6130c5d402e3898868a01314847fa500781ae190a7f1c0bd023132866508fe2a00b08845b350038cb21902800c70f125e13ea7ffc59b1ded3ff676681e69f0b08547c24ffb8cd20fca7fcc5ed10713dc64648913083a0d8c7b84ff7867e20f27c8c3cb18b53dc65cb8f711f213fd630d864c9f670ce43e788349f6300a401583889f5f0a9c402880f056a244c46487ad14653e8e0588e569f230fdc11182b49f1f3a3c78286ea9eff18443264f799e9e21a226cc4d90a4d3dd61e58c791ef13db605f83f89ecf103c1c24f478b9e161279fcf3f0cf927763ec8740855727741558a7507662bf47a38f2915b13d1e57e8a751efe3ebc57949dd85563d1c4f789ad145629b41e689dd0cca3db45688f6708ee11d47ae4f6d8c4a0f343328fa29e8f0edc1558f6d139e26345058473111e2f8435f8e2d1e8d3db61558f291eea3db47d78f91159d3db67d88f291ed93dd61558fb30d6a3dfc7ba8f8e9eff18947b68f7e9f6718944478f6d1f653fce3a489e50f5d3fc64f287429fdf1a740738cb09fdb238415a4feb8eea1fac3a14fe996161c345824275882209d2754c5eb19c6064437542ab85562bf47048e690d621a040ac8a6d079a28ac4d689ef06c62b7c36586c91dbe11cc5978e27074e0e941fc8b1f022a191c12b890b037a3aa44344fe78bce1ee44194fe58a22198a7f1c3cd1df21d9c77b8fd5881e327a7e7c6730b2219e27cdc56b0cf10aae1558e089e7f072c3414f0583ca3b3646388f69d871bac2cb86e69cf71dc40258fce8c5724b457645e58336034408142ab8d722b9c78286b914d239ec155862b1dbe11cc44685e51cd13a8e0258e988bcb0f3c63c8bc30d721ac41b1868102b20fe41f9840f08222214511830f0d6219f43408d4b0d721af435f89e7144a2c7c2f2890b15ca201c57182b50b022ccc102817113993a662a18ecd0a893a4e01f80391d26277a6f4cd4b0c7618fc340867d01ae066c068817d09c216941c280a3012a103c6f485849cf71ae41558ae91cf618ac73486b91f36288c35c89e7079a388c5e18edf0d621a040ac86b90d7a1afc31283631d3211cc44683f307f2103c1878885163e236c48585e515ca201c15a8009044603ac1c34e2386c6388a73dc62b1cd21ae45748e6f0d621a040ac86b914d21ae44f383cd17863b7c35c86bd0d7e18941b18e9908e622341f983f9081e106c1878885118e23dc7618ae50bcb225c3f587db15622acc11687671d450aae1558aff15fa38243158e6914da0f345688a2b135a27bc1b186651faa3b7c2f28473111a2f845ef840f08222abc44b8afb0eda201c57c892d15ee08b41c380df0c5218b443487370e221c3c2cf8b3e97bf0d8c1c283f307e2037c0da8bde8bcb19945368ad1145626b44f783631faa3b7c79a85e5155e225c57d8473111a2f844078e7b0d962b7a73dc4ed163e231c475895902ca1b341fc8611042a21a22f2cf351dbe3f541b18467082231cc4468be107e20fcc111830f036a13b2155c62b0556382435a86bf0d7a26a44f58a2714d62bd45678af31e7e3b7c7ea85e508ea119c7e888c7155a3b8447b889703ca2bc472b86ec855718ac1558e7b1c11388e20d8e229cf70d8c3588e7b14ce1a040ac89cf131a282c35e86bf08e62234796c3f907e6))))) (q (q (q (ReplayFast.packedGroup 6 0x151450d50758d8a222a839c7671a1141c657686c115c141be1168386a0db180c385506b8c2619ca834c6c115d1419e1aa885ca0cb07ec2615063904e2052830c89511013d7681082150cd229cc2398f5ca0bf3fec1f84f5d9eba223c4e7898d141610741b18cf720561a8c3528b4b07e632845f081b5163d3fee10482d905693d764c68a0b0db63d744474fb18a4e19427d7c75f14dd3e9e10682329ebb10741b18cf710e240ac7ae83f30f9a062c7d245a18bce1682334c215204219a47044f698d822b9a334c3b308e619a47aec41d06c63fec67b46699eba19a451d89ff137a1b6c7d3841d06c60fcc6508be1036a3da27b8c7c710653d562f388328cd310741b183cd0eda33dc438902b1f620e0c6508e230f661f343db82230cd20fc47d7888c8cd3388c1b1841d1f6222246768c711ee223843348f549ebb10741b186db161e27ec4dc8a37079a3be476f8cf710e2388c2cf88c912ce1f547ae8fa187e21e444464f5d99ee1074438859f079a388c23b84751d421b147ae8fa0a0b70f3478686c90d822f7c4464f4d8d2a1a5c7504f438c22299a7a0c5c70c113cce17e845a9e1f3f6458f4eb981ca32ea6f4cee715c509d63b1827496b3042c5ac4c0998121b32514c4e30b9e14ca441c7050e16172c3044275845a32f210ac363042a29dc50589cf14ea29cc13a8a6308ce10444478ca1111a2f84402880714e2220c53787e11fad220e208836318e60fc41f98227045e06d47994275842a29dc810889914e61b6c13a888314d126ae4a385ec9107273c4c7898d141a282c53b836307d21b2c36486c114d6310c7178a6f14ce18444348ca1163e24fc7a280df1e6a18cc27c87251d721aaa13aca7304ea408238bc4e7078b035c31942759132263c5068e85197e29c210ad02104ea08541e28de91355085613a8717204212244418a29042a2c4a514d02107d238245148ac90ede2b9c51e89bf0d621b045798f0f1c5e2eb42ee8e851616201c69dc7b5106528a65148f2b1a76201c4468ae1079a3be41f58b809a773cac69d4f21807200f44f9822d04f534ee1e68f4c99db02c4057883a994311d481d4bc58fea2f12514cd3b19423b9c5144ca1879a1db482c86c106c62ed4018897f136608b477c8ca1070e106c4d1847301be3c844464a29879a1db469d86b10d82416c1f48a291e823d0c5808ced15a941667a5822d145d3d0e358905b1d0933b677c84f7081e33b477b4f419c5e3a145774a298d820f341b183e913be286c55f8ac31c5e08b455d838701ca28a269dc6b120b60f341b18bb50eda122436d87191e8241644038f43188621f44cf87b3106634ec2ee898b03f61c1a82ec1fb0cae1c1282dc0b501721c1a82cc9d5136e310a828c1ab03d141360cf870aa09732fc585504989e614f24eac9d50fc200cc01a8748a08f32fc5714fd99e8a21a2322c031006a19144d14b45816a02e43854883961e2c444418e089263144c30442758e2e408449883c504ea26ae588904b157109d61e28275078a4124825888b197e20145598ff1209a2ac2498c71706c640841f48e0920b224c45898ae7147a26fc35886c115e638bc7878ad9045a2d1432d89aa968b08b438281fb1357296c1e58ce4926340843b68fd9079a3b7c1b18bb50eda14d4810893113563c347959047045a41547a583871696039476d88bd10d2013c387871104f600f45a25047936628c47428ee716013cae4d38f2a93570f348268ae120822b32498c3cd06c62ed43b686b10a6a1b6c36089ab0c2221a4498822d20aa1c3c3888f4b168a3cee01f803b0ca124c61e683630c2221a478686c112623d047a18a2988e6361c36086c90d960f341b18bb50eda11cc446880f1e7524c630880e518d618cc269859b09fa1aac498895493570f341b183e920b626ac8268ad2935719548238701135628a42ff9050a0b7410451089a3188541665878b111107220c572505784fe3abe13d83050685220e1e689bb147228dc4dc89fb06c60fa43608eaf15e238bc6218ad7160608b43b38ef9081e220c43487b30e1e1c4477b84f916893d8e2f6806b12953ae61b1841b1ec52d161b18eb91e1a0e1c5a28c70a0ab13e43e48ef693ab2e8c22a89d4a0a71ed4397505188a622027a6cf4d209b3c5c77c4f4d960226cc5188e849d5f26ec51c86110c322b5c7178af08e2f40847a68717113e37a61e28e09209a3abc75c847320a62f844468aa71492201c4078ab31bd22aaa827c4f3207f1a3c3174de993b6285c1b18bb50d620fa436586c1163e2ab46f48aa90c223c345ef8b4b081e13cc49686331562037c7904de98cae37a2757d04d078a40fc55b84671d5d40fe1b186db0eda3ae45da8c79207e414c50b89db154e34ec555503f8eda119c50b89db154e012c7ba903ea09b0f141b18b0f13f626e451b8ab508ce104475c8c73070a0fcc1f88be1111a088c0da80bf030e0c3c04988c7163e06f448988ef056a3b140b2504b88ce414a824ceb115691c5e244889916262c4410acacb1c1241245748a5d03f61ac41e68eb916221db456589c1147e280c1b186cb0d921b0457a8473111a201c4078b0d118e2c7c477904b15b6184478688691696179c279862f0a7a18cc2cf852101be3bdc38b8165042a0fe2825c6570cfa1c0c2bf85790c1141261e6876d138228fc50186db1a762ba2821c8f703d1) (ReplayFast.packedGroup 6 0x1d461db836100ea00bc00980330f061d443ec829f0f66095443883a5081e118c2028321059943fe1b083b721e2386c4c2897f004a43e46aa89a30d46316c5a5886d20b6203487f50f9885a40a2878c47b021e0e9a871c4f50b2e14f282dc76b130a25fc012888b111a20cc0dd84790bc2179c5a64f2d9e523cb43bf8035005e005400980110aba147c4e6905b21c6194283ec3df20f9438e0848113222e262a82dc0350062005400980110c2218f44e44f2d876e0d8400a80130022196c32a896f134e268c62d86a30d4a10b48844f29a1e226ba466c8cd0751384e1458e1306ae3cb44d7889b1e513cb670983b706c226144bf802510e621bc7168b4f1cea10b43d9875113661f4487c4e13806a005400980110066008c67a89b31c2621ba794c03500663ca44d987830e8d3ca600a8013002221bc3d987bd12f2205c3be88588ea300d401987830e890a2e1338215002a004c00889c308820a2c4b7875113762e8e44b88808ea300440098015138611041f48489006a00c45d189af0ea2190c4e44bff8d6a223c339846302b2101a3a8c3b706c2261401280e518b60e1c172875117fe1a7434c84bc97ff2d3c1728e7517fe22ec48f8d0d03be10da686c6ed027217ac0284bff930a25fc0128ed91aa2081c10484791b4e389c18b4ba38022004c00a910513851d460728985004a31a431981970b3612f621b830b916e2492145c015002600441ef8f2900460c2c4d7821508820edc1b0807500e600c401780331a1a05340ea81ef0ea20cbc253834b097a101c20282cd014e2e8c0bf857f13661d7c14582a10efe20844cf87ab0bd62fe2145c32f006a00bc00a801300220a2c41087ab0f6620f42ee85eb12ee14bc2ad4751802a004c0088f29004626bc10a844100ea01cc017807700660a6c1528255074a118c203840502fe0c8416680a70afe1dfc4108751133e183c5ff85da9e531df48714c31912e30c2686c21508820edc1b0801102120e9c2318407038e048a185c215088200c40178011113207ec261814d08fe048a10ac997061608544c58015002600444be89c3224a25d41db8d0d1e5226bc0fd88990026004400a912512ea0edc2398369006200bc1d38109029a0f7c4b089a708e626144bf8e091e2e416a794c473130a25fc0128bdd223622345f08f2c9a1b11cc32289af17ba269a322c011002a004c4e486570c89085600a8013002243bc0088013002a270c4be83c3224a25d42398369006603941d2821522423fac4d94215802a004c008897d12ea00d40198f29042a34344d95121870e09540178033045a263c1ab8f798efa0a7a794c0e5078611cc1b4898512fe00941c38e09111a2f841d383a5040e06e4713810b163e3d147bc48a588e62292185c997061626fc7948993224211cc1b4898512fe22347048be1074e0e9471381b90126244c89951378d4621ba899c36908e63f4c018801500260044019839907360f64207896110e20fc412b8fa105693ca636d8f29226544d66aa89c8a26710742398369130a25fc012887119ee3f4c4468e0917c23e64711859f17be3e9283ec031005e41f2794c3b7137d0c2e4cb8015002600444d7830b1e5225d2185c99708e60da44c2897f00620094019839907360ebc2078873206a3f4c1f88b4f17c20e9434f8c7106163542898c4cf0ad144be2518704a25b045c3274f29802a004c0088f2921dd44ae45b89250861311e3ae803500661d7c623512982f21a02893c441080944960188033224711441cd5121875e0edc36a8992a23f10ec202511d8efe25da88dc4771691446640686c91121445e018802f03f6196c0a751158936063c24a4c979e8a325a889c5950b2e3302888d10f092e06440c68cb0a21f065c0c98cb0a21b0cd47138834a2171b245eb5109930a00943088113198e0e9c843908f0ca1441e130834b0659441644c8880a20710744384f25806a00cc79251018f4e102287fce27163d43f61178423070543ee1738b4ca1f32d2c87bcb1f21eb11e4713888ca1e70b1c3d650f1802a004c008869b21df352c4e450ed8e4221ba875c86921d31c9431950e79dee08b4872c62d070d34263b38d088e4321a4390862e9a1308b468450e3805e00cc86d50e18ece08b439850df83a2072c20450dd839a053286dc3570549436638787111685435e19e89f0a1ab1f6c3d550d38f8e008a868c0e7219f13e42788b3e9e4b1ecc3e38f24a19b184466350cb8ba21a0a864c1c5040121e63e9842910f1431e1178d08a18b1f943f1807ea18703fc1cb50c180f601e440050bf881e0e6a85ec45708b201fa85dc5ad10f942e643e8449089616b403f50b788c6101a85ac6050abd42ce35b8d74a163101c177840ca15f06fc38150ad8616083c15950ab880e102c1918e36a153091c3a150a7867a1db441d50a58ec6382a80dc5ed20362522851c42b03ba1272850c3a7210e11ac6a84f6390e221bc21584290b2e3d8a84fc731213b21941c1509b838a07f284cc58f09f5425e5168019002e261a5abc22716ad425621690938fa621c2848c71106ca21a2847c03f1696422a846c3db1819422e2e0908983762c7a843c3a706220ea2290c61b0a421942842c0d906ce0e12841c78500a61572840c73b0e7a16ba83fc0190036010a83ec1fb02ad3be61e68ef8a0f7139c31d50798a26340a83bc0b10156)) (q (ReplayFast.packedGroup 6 0x264c1cc8f25014e26144bf802518e22d2c6a888f312320d04133826d07ce04940f385df134d44ee00a8013002225f43b280a713361b547029139092e26144bf802509ee18dc317818d10ce185c30a8edb118a0e9410388aca27301cc4c98031006642fa794c6ed0b6e17ba792c01500260044792801500260044053899b1c0a1b540398993006200cc89283990736265c2078369074e125419e898f07ba3ca289ac4e9167d44ce27b8c6721f7218c3194d5580e6264c01880330736103c0088013002a43ec1b4895f224a270c4398073132600c4019839b081e0044009801500e6264c87d836912be44944e18d5513461a8c35280a7133611b436a898512fe0094438888d17c2223c24b8495061206bc1718b4c9e4b3c944e15125806200cc890c4470735445e4b7910982260eaa792c073132600c4019839b081e3c9443850fb9c0a43ec36ac07313260ebc36a50ff8d2221ca87dc3a7021201cc4c980a7133600c4017801500260044019839b081e125c0ea814f1e533ca44b750ef8c261a443184073934e01cc4d780a71836266a873c423070641f616f84949fab037c0664fb9884a3dee0f084969ebf2f847404f2d91fe08ca039c011002a004c03989cc9e2f084c03b4ecd8656121264bc69118b931de12c83a4988f109c24a499f86c20ec42358117074d09be1148f7a838310947834075865e095401780330eba09bc14f898e80e73cb44c580730cb6267c7af89a30c221b6c1b080a713360ec44c2897f08da0e9c888811700ea26dc0e08497092a079c6d38ecc8383029c4cd83b10022004c00a846d22220d841d3811703823c5c4e149b78d92148c32640758022004c00a8f5f1346029c4cd83b108da44441b083a7022e070403a89c28383029c4cd846d06c20ec44c2897f004a109c4468b2b18ba0e0c5f08e270d4643ea03ac373014e0d844cd83b108da3d7c4d18015002600444be83a7021200c4796898b005e01cc37e814d07c2099c08b865b133e1b6c44a8023188e446403a8335221a3f5424a4075a22226144bf8025163e354445d88f1009a079c24b84231696444c7dc407386e6029c796898b03820f841338f5f13461844796898b06c2029c4cd83b1130a25fc018802f002201d4039814f0212048c83e90870752193c32881a7081e17041c18d05040e01de5d3825a80e7029c4cd8015002600440ea807700e6257a03bc3b108ca31da039c1d5014e266c1d88073081e439a039cf2d131607c40ea8f5f13460d84053899b076201cc0178015002600440198e05092e0e9c1d291110936108c08a811704aa0cbc6d3829f0eba01dc203840502fe220444a86f70cfa221401187a71b0e26da03bce05014e26144bf8073002a004c0128077002212140528323081605fc44088950dee19f444280230b0a1ecc88c892d163e26cc64b8b4a80eb029c4cd83b11e5a262c1b9807500e600c40178015002600444e18461084e41f40a781d521cf11b424b507d86c2029c4cd83b1002a004c00881090246071c1d381cd08ca101c4af505b8e1e22b27afcf2d1316195c6aa41c1806200bc008815302ae07040914f2d8022005400980a713360ec41b0846d074e3ca608989cc9e3f223c5f08c089c0b029c236899a9a9718643598cc6972b039483749bf8d724332053c0a7137d08560728b94814f08540188033014e264c21d839a8517201c5c040a7842a005400980110516258405389b31a9638144e14e1390223542702c3b706c226144bf8035002a004c012801100661d443a387770eea1d244cf80230f6643e44378871085e416c4068e27163e2d2c35190ee9a970054009801112c2029c4d98441006a0054009801100661d243a387b30fd63c7c3ae802310661ddc4cf85eb220a26ba053c3e9002a004c00880a7138611046a5894f128e247c4788011002600544e1822d0ece0edc1b08489070e0e0c0c9843700d20b84174827f21c23bdc863870f12f21d4470289af1c26392c27b853b03ca1bb437586b50d59384e49588bb009e039427d4e05802a004c00886db1132304c011883d17d614ec2f64d4b8022004c00a822d076e0d844bf8025070e0e0c6a590e10e221c3c5a180df21dd37f644585bf0cf1352e0c98011002600544e18489130a00943d982e9086e249c46487c9194626ea053c22d0ece0edc1b083e9091226140129095070e0e0c2178645169631c4462891911d224bc3a880a701ca03640b18d4b10c6438439987c709a213ec7258da706851d4623d83a70372223a322c7d11dee166c43740a7845a1d9c05386448e4302fc0b14645876e42540128361070610bc4c2886f0fa2231446e8387091225fc32289af0e4203ac05e90871ebd191632287219db61c82322c6451315029e4c583b7045a0d843b38383085e103c1c39095091226144bf8031005e00540098025002221b487090e71dee1c34388870f1392166c4bc8b43169602f41d3908708c63e1c58f8405080e26bc2d882c703f6195c05381c7029d0a2e1458e130ea23ca26a5c36112fe009443490910e1e2d0c0858e048ea3352c1458e13042a1d447968015002600444d1869112b6198410a8031005e00441ef81fb029a048c6fe91288ea33cb44cf83b706c20054009801120fa25bc70d90ff13760d5c3a889b3212a44d44c2897f004a1a8c072838709ee31c41138ed90c65) (q (ReplayFast.packedGroup 6 0x447424e418022390272cc0111cb10276008809c9c0300447004e3f802238fa04dc0110135010e0088042813f004404f404580220112023c011008d1fbe00887ee9b1300446c448d1802223426b0c0111ac12fa60088be89887004462144538022114a622c01118892dce0088b72970f00445c3407f802201fa5a9c01116a52cce0088b3296ab00445aa4f5181ca078c74a89af02723d4445e8050a2af16b428b51558a2e190a8a9c6c11115454632c814ea29b16942c1514b833a05f2181c0112282008c04d809d2296257c2438303229a453c8a88ee712f145463d68805165d453e17682caa29b11448a68394860745342288395002245344be914108a202744a885e105f60e5c1818963048e2f141ad819f097d452e8a0802308a222142f0914b100e25e28a6c01117b622644c38451013a12948a6895f080a22142f08e36a283225c5ed511d849a0e52844c3b719dd3b4e2db90888607008c4bc88070f6600dc4a689290e1a1d7c65f888d037620cc5f587310e5e1e645c0883504121654267830d11ae024c58f8d05128a244c0de856906060dc476945e180221ecc3f087e912a22ccc3ed8023223a271c610846d00221f844be87db004612244028951166611643f387e9008a011c3ad89cd00ea17848a0895b12ee38743bf86b1049a1a0458a839aa23b25f44b1875f12a23de44c3911d12be453661389cca23b116488e83d9049a0e6c0cd8881094a2f4a88ec01108b2258c0228041072e3034728819b044209344e4888117a61cdc25484f7223a0a8a7bcc0111ef1452e008809d1c6e318c44645e18046271c2f089630fc225e48a4c8071841178600880230ed614d44e38045008e00dc4a687190bc2257c2338d0b1942223c5f08075100a1ac4365895b01261d6c48487890d02099c0ac8369077a398c8a3c3f9228b083c12d45e18022271c3d98951006e253449483e9228220cc41a85e70bc20cd419d914301262c7c4898b4b03062ccc4bc870d17021cc41048302a2871b2c2388890a28300444e3809b013a25444038979166612142368bd300ea05cc4ad513f8d721b925abc4f909e22d5a89ec011008a011c3ae913b902e1d6a89cc6050ef6156a2e0c6510b82193a88bc1110c9e06bc0994f7991323a12792c22b044a2cfa74ac22706ca0e1a702c11302653556072898499d7208c87949bb8d823ac24d9c04b1dea44942a0484190821c1a4c2c769130926be211822f0715269e09b826d0935268e215899b8d2e21ca4cbc6c7111d264e21780e10715263e734888a9317130c25f885511391ade30c86b6930b08b48378865172525fe275870f0e651b8e29d883c8dab17742ad46b78d82193a276c5fd10ad08464338c68814f11c45a640758d82223a039c69b198100d634d8872806718443284031835a06bc447402f89d218ca012c1f30e05004e1888012802b0844103838280270c1424a4011802226cc79289bb006a00cc3ba87468023005400980111e4a26ec70286d500e6264c053899b005e00cc89c8495065e1b8c4bb89a7004a1e1c4c782a504aa0f7488b4025814e266c36a8e05002a004c0088d552272125c3718977134e33ac24a807505c626144bf802512c200c419889a3132e13b44c5865b135e076c74a8d05118a1adc2cc859f0dc93a5600a8013002225f436a80a71336381489c849700ea125417186e312ee33ac4d38961066200c44d1899709da18443b3807312fe009445f88dd009e03a4319872d09e209ec12b88ac89db184470286d5014e266c4c2897f004a044c0eb8cc7075619442e082571aa23a542764ceb9c0a005400980110daa0db41d381151399265e00a801300221b5470280a7133644444e6454d86da185c4344075802a004400986e312ee1b54053899b1c0a355489c8495065e3c944dd899704aa01d44c7896104d21cc4386877b12f2205c438875b138615343ed885a806335540398993014e00c4019865919d5263e01780330f0e0a7a371c6d5014e266c7028015002600444be9139092a3c943b286e3132e0c144c7913b09ea1cdc103826904b60d0448dcba71235263e89c86e3132e095436a80a71336381424a832f1e4a26ec0178033066e3de44c7513b8daa029c4cd8e05002a004c008897d227212543718997060a1d9424b8f25130a009489d81911696246489e8341134609a47914997802a004c00886d51c0a01cc4c98e6312be21c489f46e3802a004c008897d0eca029c4cd86d51c0a44e424b849500e626144bf802505c6265c0c8859f118a31c447f86e307560e940d5886506da0dac45684eb0e6608c413983310a8a15042da8d508dc726144cb859f004a1b54053899b1c0a0054009801112fa44e424a82e3092e06445a5894912321d947928305227a0d044d1826d09ee15142a086e3224b16d42f849978daa029c4cd8e05002a004c008897d227212541718765092e01cc4c980310066450489d84f50b321f442a289c304da44944c78399132e0f741b4896f02560e9a89dc015002600444be913922821d94053899b0daa381424b8495227644f44e45141802a004c00886d51c0a01cc4c98e6312be21cc89fd125138544f64c28025227e2d2c48c8031006601cc4c983991e4a3554053899b060a0d0413383e70cae44f40ed89aea27f3554053899b03c207744d78657131544f6018803300e6) (ReplayFast.packedGroup 6 0x2d405c91cd0d621c0c44c8a19147206bc51086570d02056445c87e1125a103c610880511121eb415383ff07ea285245cc67d0d02025c037809900e228d46a78585100e190c010888d23522c541668463117106be8e68899143228e40d78f2ea3ab28d44468d0b08c6285420282a70f3a474e2b1867c9e5f452451a41af8cca286436d89c50152025c04a80990fc224b420783bd08da125424b8335067a06bc5068c210b8a235c4ae87790d9a42a48e78f2f1f6947464e280a9092a125c88883351ff9473e36486cb138a02a4444880f092e44447fe51cd9132472e60c8a189e5f03946018f2f071547263b68cc4a38f1eb451a51c5963e081c0de51c385922542601c3cf18b6039460151c18c263aca8dfc2e3092946f63d9882d110a103c24a51bb817202cc288855aa3731ef43984db3885e36cc1c551b58ce21e3c44551af8d2221ba7efc69b18d931663b08c5899f705ec3414cd59bce09925d2c7771749229e1b28fde8ab3229c67d877514721de45068cd50212156450e89c5016a02cc05489830226045c08a8a0902aa053c06b91b5235e40245eb91b7164546d61e091b4a36f11e44078890a36b025c04a809906d6095c4048a1907b63f7c7da501188f2203c1998259062d33ee66a8109016a02cc04b8095013228c48d7888f2022219c1cf81131832282450c8155029e0f6c1ef80d719f63ed28d6c0d70c79404651891af0ab2287466a888f11160c540db89c5015226dc7eccb1f138a260c65ac11507423f62453c559143a335404c88a7146246bc65a8a2111162014808853309be18ea808d1af021202d4059809700e21d6c31d8517022630640108a09143209941ef8154996b042405a80b30c2213dc8db48a78ab2287466a89c50152025c4c18cb5148246bc447888b08c606dc4028315114e1ecc438886f081e065c8088a210c221a8c4db864d163e147c5a5875b085a107c2148a11142a28646f38d9104c940467b991af013214cc3ad863f022638245048a1501e6379c4a848a7a35e02e405b809910b628e465f8a3520221d043a1850b0a661d6c10c89510c7e03cc453501180e240443a04d2789ce1d0265accb50fc21fac51a8a39235e32fa65accd5021246b404b809501321d043a184e7044246d47da8d27144218fc06b8cb49a4f02d405986110c66035c0728d26a36b1d0c3a084e7021202d40598241236a288430891b78c66035c0a788a6a36b142c4a880f90c7d46b605a80b3235930be2738c2f10dd335666a91af0c9e194c445888f236a339e6fb82550c91335666a8ce70c762882673c61119cd335666a8ce7a35e193a66ad1af19aa1844510850b0e721dd451c87790ab228744458cbf100a28d43d6863f141a035c6738a0923630f5c025813499cf025c04a809901fe03cc7da8f5d12a20b2450a4cd58eba156450e8071146246bc44588050a42194c3278ccb10c61874510888f062a3354506877d1472201c51a863b09ce145c6738b1c99ab18ec50e852314622714054898309ce1ccc11281bd1ae22c7a2acc9c5017202cc4c18535236228c48d791b70eba1dfc3bd8a0d14723354329864f1116147c431861d0c3620342ac852709ce24dc3998225037933568d891b70efe283405a80b3021246e41d783d719a946e6084877b14721dfc506875d235e28c44e280b9016a02cc0548097012a260c04c81131412053c06b8117022a46e42738ff50ab2147c326861111162884407880d01fe2c7c7da8e95037946e606b8097012a02648dc8633144203fc7da822d234146e64e280a91306218c30d888b0e66203c4068225164546de8d891af146202e405980710abe158428f84df0a3646d4326865310ce042444791b71aea28228dbc0b50166025c04a8099029e055406b80ff1f6a0e1c116846d141a0f7c50c51af817202d48d751b5816a02cc04a83af078628248d9c15502ae033c09151b1817202cc3bb8ba50abe288428f8611017202d432691af8d621ae43818a2ca35b0ebc0aa83c3141146ae0db8d04a35301bc03888850d022c5422385e4a34f19f474551a581fe18fa8d1c25f053d46863998865070d467e1ab8858a2d71de48b5519d88aa2cca8cdc447080946663da87988c93219c3245197803e04128cac2c90f5d46361cc8395034646328c9c3952323110c222807ea31f0e641ca87430e8e068c2d6918d85fa01fa8c5c3150d7235b430881b70c9a170c62b51898d72222c32685c30a4d461e34586b50ce92d463d182fb16a2362281dc2c7080a0cac3d64499860e40ea097c4950932063409781e6a30b21bc43987cd084231c28c1c43f02e606928c0c32b090e028c4124c598f6a3162768c61f1da145fe0cc817ea2fb0dbc4344e738cf219c40d9818b1ce545ee440887d08962fa28bccb3308b222028bbc6430e7e0e6a8bac6050caa1c025bdc7d116f545ce44b835710c145c6439916f8dbe125a8b6c88d17c200c41848b1e9ab72ae46ad8aa4a2d71df440151698c0a226c3855167805a00ac39b51658a9a0dac456516380d625a43ea51618e464272865d0cb0d01457e50480190036005c4b7515d86c20ec41d2515b8bd21a6489f515983c21a7437350b986762d327fac4cd1fe9004600890b8a17b004485e507f802241fa5e2c0111789431600890c4890700442414f0980223c22717c0111c5d391e0088e469d0b)))) (q (q (ReplayFast.packedGroup 6 0x34e451c91e523d147ae0db864ea3d31dac5ec89c50152260c6b891c3163e2d2c87c87cf205628444388a15081e0b84172883d1e4628c46c88397141a035c319853b078209fa8f2c9c50152025c04a898301320f6c7da8d71238643e45a64d39825e29048e78a19056e476432d8625017202dc05a889b175a1ac44478463098a34e46d151e3944a473c50c812f1482478c36486cb23ca28e444d91e7817202dc05a886f10e61ecc207885d18de13128f2ca2523c204bc52089c50152260c437887305d2443c63891c31aa1478e0978a41144a47844e280a91306478c51c910b10de21cc445888f0c9e0ba4887880f036e2d328f1d1cf143204bc520889b18bf02dc05a887318be223a8f0c12f14821a8c437812f14821a8c2ce8cc11449473e0978a41056e476432d8a25143a18448ef91db239d477e21591dd8d4a21ca8e7c2b7144a18440978a41147a2f648e781250db62714054898323ba477c45b8b4b1aa223dc79781e7111a0c241de849aa3bf10a443887d30f8a1f3c5188a3517ee28e28eec2b7147a473c0978a41024a1b6c054898311e231c40f383bd085221c4171849ca3b71a8c279862ea3b328f48ebc5591449473e23891cf111d474605a80b300da055c0aa80cf020d473e3658a24a39b0ef41d550b9866a42e2808c67110de158c3d987aa9a4b43b427e4c6f88c6348215bca25056e184450480b9016a31bc66342b7856e28f24d3c3bb06c2254a15bca09078604bc5208d250d461a9451286111412189405c80b50226331c32885c10d621c0c3308535056e21b48088429134e11a41d583131119269e05489c5130631c4850836b119224245a5908f163e0eac0eb89a704b5404608985c10db627140548a19113628e488b901105c2470c68288d7118e22fc4a588f70bda07a441e81370eda01428e1c80f1b2d40464e280a9130601ac5a5894b163e17b4407849910710ade0898651198e04bc52080a9130621c48088a1911360adc51c908716be1f3c84750118152260c8e182e316962714054846d22da125a15bc369142a0d84508836b022617040978a41138a02a44c1889b14721f1c3db87cf222e28c44648b4b1b22244c58f8a0d056e40428e1c46d092940a62149028a35303941c5515585c220f288bc1110d96193a7ecc7cf10e20b8441a4f618b8a3d82797c9c5015211bc2388b1e9a6b09041cd4d25944a18440978a410c4a3cbc51c8a3d0ab21984317886f09ce1ecc3bd8d251a69305e3b7804b07a2305a797ca250c2204bc52086250c5e21bc27387b30f8e28c43a08f2f0a6a28f433085589e5f28c469bc77714392c563e391ae93a3222c65f8805146a1eb44a0c581238522e620b88708e5704141cd45a1885212522b6c5b70b8a20ca097c12f144906be4038d0a825f02d405c856d147a22548e686b10e0628e444c8097012a01bc04c80710d823a2c0d78a3113a204bc51086570d02195433e85810a2e22e432187a70bca2c54242919a825f15b451e8895239a025404b80990d823a2c0d78a390d921b2c44c8a190db61684442812f081e342c50a84471f6a0f24395812508da4742395c56d1132286451e8099012e025444a91cd0d823a2c0d785a1110a02d405c86b10e0628c451c812f1a1628542238fb50792103c31289c50152260c5048661210a0394601853507161cac5ab45a18ada28f444c8a19016a02e444a91cd0d621c0c36d8a390d961b2404a809701321b0474581af14621ecc43d85a10cb628241ea875f12821cc4432895388da2d7a4a0c56d147a226450c80b5017222548e686b10e061b6c51c86cb0d92025404b80990d823a2c0d78a310f6621ec2d0865b14120f54308886b04422504319863109f213c439289528e573cbc3954953938a260c236911116be1aac8b289529283035c0728d368b43189451e875f143a198427b8c672266049439b80d7044216841d789411a6d3bf62c0867c92832714054898301be0e047a291d108de2c7a2d0c75f0e6e088406b8125016a02cc04b809501320e740a68fb507920e0408e91d08adb02e405a8b450e0e1ac443e8a3d0ada0ebc1e18a090cb6195c5128a1d14421ecc05a80b3199604240a680d722663bf4518456d8b4215b451245a190fa02e405a87070d623bf22b6c0b9016a1c1c44086b10ada2844228844714323ac450a456d947a28c405c80b50e0e026404a86d91102103c332887d0f661ac45a286db1fb2288432b8655141228743b2909f210a40243d9886b138a02a44c1815b044e08bc3c587db037a22b451c894117ae15b42d0838510ce222c88b86a9901e2c7a2d0c953144202a44c180d701c2190c46286a909ce16827ecca3d0c2202e405a87070d622d143278881081e21f43d98f2f09ee1d9439b8cdb02b61f6c51c4f2f8c2227140548983143a196c504810d01ca31ac319838b1d2a13c45ab822d037a064445e80510271336e308864f138a02a4445888f101e20340db8fd8825f221440788890b8a02d405c86b10e0628c43af889914321b6c4e280a9081e336c092865b0cae289450e8a210d96473c27b86111aa20f4c31988bb11e2013409788310a89336e05a80b90e0628c43af89d119b616044e280a9130628241ea91bd092a125c19d833d22da077447e8b4b1172288427c872f18061cdc3888230917302d405c870300e219548d49154835f) (ReplayFast.packedGroup 6 0xa6c12a83a50752118c08484bf029a103c4a04ccf86c202dc05a80b321120e1c20780d7097e33fc0a64cc9825e28b48ec8a250d7228f432c8a1d201218940928099012e02540ad8fb5122a28644e280a913060f7c506822d06c242241c381931f1a03ac46c88db1686095c1d2847908f63e2262fc15b147a245450c871900de1d743b38a0d07be47bc6434b59883e424a0adcb59147a245450c8719017202dc059806f00e2317c400815b0eba1d9c3af8a0d14720f64151875510b5056e5ac8a41146a1ef43868cc914421cc4397815b20f5317e6678a3d16b229040978a2d1eae28e43af87c718be201441986dd11153d5e40b8c5f825e28b448a8a19012a025c04c8b591482333c3458e8b1eae317c714ce290cf9317e5ac8a410f6621c420787a72412118c62f518785ca2d327abc7ab0f5a3d5c8ff888f1c12118c5988a14999f245450c8b59148204bc516886f10e635043d987c70fa21f4c2078a351472479c73a8ccf075e12948e29187142947160978a2d169e27140548983206a2cbc1b48c711c4e3542667c915143204bc51680b7016a12fc2319206999304bc5168b5914821a6c67a8a39122a2864664843b199e21bc6a087b3146a461e2028b311eae450640b87aa9eaf05640978a2d012e025404c8563230e47e47454ccf825e28b404b80950132118c446888f100a1ac435a8e8b0d0210044378d410f66471a664cb59148204bc5168a1522361a6c48a8a19016e02d404b8095165e382424386bd19920ebc6674cc988e60da40978a2d0d362714054898310de40d47e98e270fa22d325acc91514321144442812f145a480c51080b5122a286422880b7199212fc1ec8a0d098a225c51c920b14122714054806d13062d648a0822b044a0e6c08280d1080e2854597911b194220347ab5141947a245450c80b708a202d466484c5112e28e43af87b30e6e2d649058a090736035c8e24b59922a28643d98a3d025e28b49018a21016a114405b8cc9097e0ebc262889714721d7c1ec920b14121c644e280a900de260c110824d0e62086c4318865080a2d3c50a8b2f08e6328440683a716b22c7a664d20b141228f49018a21122a2864228920d0f662f6c8a084a514720e54664875f04421cc443191c50c65483648a8a1908a22212905c9151432114405b80b507b612fc2319209825e28b4903cbdd1449480e48a8a1908a2480c902c3db2185480e50489151432114464f91411472480c2739007238b04bc5168a3d0ebe27140548983144a1ae40898ff50786331c8db8d75111604cc431861d0c9220340ec91c50e61480e0978a2d147a282448a8a19228228e43af8451193e1cbc4318a250d72331a29cc3610a71480600f8102972b0d845ca51ff825e28b404b809501321ac435a8e8b23f21a028fec59f0b321bb28fdc2e1068147be8f78250a3f316048f451f78f7a1c3463a8731081e08841ca51f58d1635028f9c7cb18e147c64038d80a3df02dc05982a504320a8a8f6c2a50546086412851e9812a01b48f4801d059205f28f4c09700de25440bd82caa3cb1ad460c51d78fb621f248ac12f122a28b215bc80f107504be51e82b7144204bc50e865523ad47563d98b6893a3064424b494181ae0e1407f8a10825f28f451289d123aa04bc5208941142a119c20b82b714421b6c05489830ab2195c24b8871141207745e48075092a167c1718fa4a3ab0adc51080b501660ebc1ea83c9141228448e7c65719e5250651e894114493cbe2138b4586c20e124a0cb45025e2744244889f104e29048e782b714421b6c4e280a9012e025404c85590cae1bc450483d5111622348a186c90d82118c2378f2f1aa23a2c49f89170cfa2d8c8ea894110e6167c3538065214606540c88c3f068125060548983081e10ac214840516961f0c4a08a34a3ab2d143788b630cfa04bc520888d08c621c420791d5128210128f1c0b9016e1ecc3de885b0eea28c28e7ca25147a0adc51089d1138a02a42ac865714120f542368d7102262f848e783ab06262c7a8f0d007070927464e88a24a3971a5c34a8b4a989b142c62649d1968a286444d8a39147a0adc51089c50152156432b8a0913a21b2436591cb111a203c58f91cf938a260c08983c30a420e9c1b5836d0379472e15b8a21012a025c04c8b45143227443608e8b0d961b2451e85590cae2824378889b147204bc520876b0db627140548463111211cc50a867d0d02044c1e191c30a422c7c49f91cb146a31b43db8fe710e2065c35351cb82f6271404b8095130602642c08951040a0b240de8405081e10ec8428fb493a30adc5108b45143228f42ac865714121bc404b80950132274467c8e8a93a32d1444d8a39025e290465f8a35111e1a0433e89d10f66368c8e549d1997e28d44458805012e0254037806d0f5a2744165801d02f927460bd89d0a397118c3d38c5f880a11cc50a4b45825e290405c80b7016a1c1c3588b451472317c50c888b111e2014231885d098a34e63d98da298bf02e405a8c330e0d2d1605c80b50e0e1ac48e5812f148202e405a87071a720adc5108b45144a1ac432b8a09111e118c33286db016e02a44c18c5f098e13141d7840f10e21f343e78fa5032a06447024d39812a026405c80b50db21c1a15bc2b70c22289215bc2b723b228f4512812f1482473c50c865b143a2f648f091e30d4a)) (q (ReplayFast.packedGroup 6 0x1c440291e297ef22bc51c806d17ee28c24e2c6b50d161b92457c12f145a01bc50885eb138a290403887cd0f9e22bc35449c580da28c4228892d242901be51e8373138a484c714806f147138a6520806d146202e405b88970eea2182037ca41242604bc04b806f242a471440287ad110a110450a82cb1c52408290ac12f145a482e9058a34a42704bc51687b3240647fc51c8a350bd61dac76451ab81b20e1a4e2c12f145a28f403889c50152260c71691ab147217ac3e687cf0ed62f5c3548c710d7e354415bc499056d46ae0978a2d235601c43d9806d146202e405b877510b546ae40291aa9d5f3abc51251a78d621ad48d3521180960f4413f4eaf825e28b40368a311d5e1d04906d203147247fc9048a34a40f27942024eaf947a04bc512853500da28c43bc87751472481c39d920d146a156432e86631d5e2794907c74b0f5948360978a2d24172894904c6b9197d481e0368a310ef228343ba8a390e921ecc8ff8a35025e47bc51651ff80da28c43d987e123fd040e00e8102a00b4014321520380da28c43d987eb23ff01c452046a9825e28b45eb89c50152260c6b986eb11162d2c01886a897af1af45eb51f9803e05f28f7c76f1d9532a60848d6c80e301c46548a20a3cf03941da8384a3b3118c5f351c781fe46ee1ee8398a347368c1cd4e2980da28c43bc80b7016608ec8d14df9825e28b4457c6b9144901c64578a1500e201b451888712206103c20b8a1114322e961238bb8915f04bc457807100da28c43bc80b7016a02cc04b809501322e945128a3d0ab2198c0918df9054a0534110824701ae3ed41db8bbe9bf3025c04a809907be0f746fc8870974b04bc04a80990dae21bc0978a2d012e025404c868b16c63a2a457c07100da28c43bc812f145a2e948dd86590a3e289450486b91ae901c60368a31025e28b404b8095013201c450688af0eba28f43b8876d143a28e48dd8bf70a5a1614437868b1c523a2a8aec46d22b93e2617282e104f137e650c84271f6922be506812f145a21ac4e280b7016a02a44c1886f169e21c434f86a1081e22bc51c889d1eae470c58f8b4b067210a441e8a190dba337a457c12f145a103c350869f147a28341e08b4f00da28c44e280a913061dd45fb8a35238a204c4088f89163e28245a582e505c209e445782551bf228928e2c12f145a46ae4818a249f1304bc516886b00da28c44e280b9016e02a44c188051026230c42f885b1422228407f8f8907b61cfc1ce518b81ae04e28a3cf2321ef09cc2a2443984360932185c30b0871424e05e80eaa0b7088431b80d707393e260978a2d0d362884757c0ff0c85372616487ac9b0b04541d44d499b46132269ec6590c7d3436232887499b70f7432c80ff1721333e24b849d060e0d02654c12f195132f670b862e990f0d841d44c5f821e04da4a0c42910e122ae38882070e61056e3af8cbc80db1c6405b80b3012e025404c8a3d02b63ed4036875d0ece317c5068a0907860d844558383081e22bc1d383a908c611cc12a8a15053e260420248ab80da317c5048a3d0ece28343ae80b701660884643829f04aa22bc455406d8132025c04a815b1f6a28f448a80a91306250450483cf199e2834116806d10c6219c870873307060e1c67282e90b3a134420780e100d6232464f8933123a290427d87c700963abc725406d8132025c04a815b1f6a333c506822d147a04bc51689c50152260c0368a411c5a42543229091118a336c432836721c222b43e3897f1472352450e4cdb930602a451e8099012e02540ad8fb5025e28b44a08a09079e01b452090951c5a333c5068645118a424411689c5070e21a406c905a80db28f404c8097012a056c7da812f199e0aac50a8a0d045a250450483cf122a2864037806d0882336c1c38ce501ae28844428dc90c85336e48a8a19147a026404b809502b63ed40978ccf055628542208a0d10ca327c8704ccf825e28b451e8ccf19b625045048099012e02540ad8fb5079e31e488d836304ce271405484731c122cbc1d38e630d6a389c58f8d0511d62e9c0d8914699b704bc51686bd1c11333e4a08a09025e28b450a8ccf0d7a222c2e18d751449333e51e8099012e02540ad8fb5025e28b44a08a09199e290484a8e2d0152260c68687d116960f3c4e280a919b534360978a2d1c5a0f3c4e280a9130621bc34f8b4b19b70d8487890f6999f099c04c8097012a056c7da8a3d128228241e7812f145a245450c80b7016a11041b090f1199e336c26288971472343406b80e501b2288464f8f571a7a20d46c28e57845e0b841c14d3d8132025c04a815b1f6a0d8451e894114120f3c87889c50152260c7138b1f0c863d1469e4d0d8132025c04a815b1f6a0d8451e894114120f3c878812f145a24544e280a913060e1c1c2822f193e3d5c6c28835107a389c72b8d05031e065c45f8d0c9b0b27140548da71b093d5e2f1880d1065336e48a8a19094a2202667c099012e02547da844106c202dc05a84bf08c62d7c512494192822894510812f145a1ae46658bdd074218440978a2d0d7227140548bdd111621a43868cdb2315250604c8097012a056c7da8a3d076e2502664c12f145a1ae44e280a91306219c1b3836517ba222c5ec864f115a0c548d549419992026404b809502b63ed451e8915143202dc05a80b306c2333c110822d141a) (q (ReplayFast.packedGroup 6 0x1b45e250c580da43124eac06d13a9120e03684829c5f01b47174e4780da391a742c06d1d0939060368e409cb301b472c4e3f80da38fa00cc06d0031005e0368016803701b400d47ef80da1fba6c4c06d1b11234603688d09a9b01b46a64be980da2fa2621c06d1885114e0368452988b01b46224b8f80da2e3a5b9c06d16e52dde0368b76970f01b45c3405580da015202bc06d00ad01fe036807e96a701b45a94b3380da2cca5aac06d16a948ae174912aa4531dec40e852f0eb5489e03a8af4a44b01b4038801700360064023875aa3731c348dc522385f209427cac06d00363e52910c06d048e42a43a385ad2319487e2368ab49fdb0ef47f6519180da464290ec2fd05f60e7290dc0fb07b60e5a90ccd6d0d72184434d890310de18bc31886e71ae6223c439859d024e0c541748f86a42f1ae4308869b120638b43738c691cea223c0188315130548562328feca42701b459987ac908320fc4204f9d80da006c7ce453783a214da906c63f0c86195428b520b88da2242901c2210e6147fe3d787ab064a0b2a8f4c06d0032005c00d895ea3c70c8c165517980da45e443e457d804215f416651d180da15e403f816d0d014716382884f0e05469e0cf81fca3331edc544516583a245926a2c7651a8945960e48680a29f05cc20550c785821eb262cc78718b1429644d919ea13310a419d8494a117179c27a853ca0ff31c44628d5111fe27648864fed882e0da45e488b92056398c1f983f10b3e062c3db8c710026083c7f6507980a6197a390c6770ce206d439050558f0e218280dc1d10e0d3f062e38fc0a00b11cc1b483ac9f7f046c04d4f85a04229e27aec2eb06b13cde12f82a09e4b1a6c6a04f098baa0252782c88f111619c418a85bf18ad38963868e249da70da453c4e87953a08b45304e7d95421f1c54e4e4b877611947df4d178ec213dc68b4ddd80da005c83f4d619c1e2b443488aea9a5f171c2d1860a9a33315433e4cff80da006400d8017138532a62ae855f0b52146a64ec7b30f56375262dc0530549316602982a296af0ca4038c06d00e12906707886e8cd3099c3344a3d8f6a429251cc3cf18b50aae1b982aa92a70eec4a94a358f82431a518c06d033601fa516c0b120352896432916494431d8463f4a1d8f8e20d250cc02b1e4928560158b56941b0dcc7ae4a09805632724c1c0ad1e0925463869198922b1fb483c48af8ec641522acc4d51cf9137626e8e86864f1dc472542118e1a3162097c0b11da5047601f908a816f133c84c40b585ba3e12059c3211e6d026610d914e812f01b400c80170036271a04ac06d064d01c600c8f0880df2b6c6b68ae880db01bc50e806d14621ddc50a8a4100e2026404b80950ab23ed40368a31025e28b41d88361144a3464059920d0e8502ce04c8097012a15647da806d1462088439f88ae81531444802874680e328f40378a1d00da28c40978a2d122a28343c28071144225449068a2480e3026404b80950ab23ed41db812f145a28640368a3100de287448a8a0d0f0a01c45208099012e02542ac8fb5016e02cc054898304221a1c34c869d1d1602d411082a50e861d1c1ef91ff09ce353c5048c0305ca2324493867d086e02e63588e08816b026404b80950ab23ed41b0806d146201bc50e8785017228e431280b5070e0e0c67280d7081e282449683df23a228d46f88807023a2232108c06d146201bc50e87850132025c04a85591f6a02dc059821104420a943a383df09ce34bc50442118132025c04a85591f6a0d840378a1d016e02d410883870706282406b840f07be37c467f84be80e304bc516806d146201bc50e87850132025c04a85591f6a02dc05a80b300e21a6c3d98ca906c2358450483df054a0a8c1108255070e035c6ee8df09ac3026404b80950ab23ed40368a3101ca339431b8d378442139c3a24ca98132025c04a8559076e3ed248acd37122a285452042118132025c04a85591f6a08446724a159ac228924a8c06f143a01b45f98a30922b34dc1338a19017228e448a8a150ab204bc81040b9817202dc901889710c1245650c812f145a1104905806d125a28c238bc5110c8515660368a3100de28743bb8a3d122a28640378a1d00da28c40978a250ab234642888505144232a432f861112a20f6c12087169a3304bc5168a250d7201b45188741240647fc68c4ca9947a28845128915143204bc51680b50166156432f83db01e232a40a64eaf88e6398a714c0d7072d37e60f18e049a6f01b4518806f1a6d358603887b300de28740368a310e8235842888a208e2f01b451887470e2e0e626b0c06d146204bc51680710d361ecc6938cc0999300741208d60991b109c5fbc3b119dd1aa606b863680df28945fb812f145a01bc3549203017202dc4508d4310b92fde0978a2d00de286435492031d5e025c04a809917ee22142238a151d62342c35886b5100a3a2c33e86811a9e13848f487ac97ef01b451886a9012e025404c8fb50eea01b451886a924061d0c1108a2500de28643548a3d079204bc51692030d72402466488af99660e0a354c8af00de04bc35488a310f91aa651c8a4100e21f3c3e6812f145a17ac6fc86a89423076c64648afa42628f2037ca3d242601bc50888af14722fdc2288ca297ef22bc51c812f145a3abc04b8095013229045fb8a351a9e38a48d3888a9c53) (ReplayFast.packedGroup 6 0x493c9028dab0989346668c93698cfa4b840518d4ea6cf2b4c57092bd19814d9611692b8a6c711945585361a67621cc6a08d5ea6bf1b3c2ed535d86460c7417f52dba5b62b929adcab30f6e2ad29acc8a915a94d5e95a8cc125614d561db8a86a6a70b043d74f199e322b829a8c1cd1bb94d3e4818a96a69b2f24554534b85de0e6a9a4cadb0c222ba29a3ca970226291a9a2d24f25191c2625184a50e114d0e54a8a0d14fd4d065738a8d0a72296a99fc41d082e29ea99ec0d50135377e7368ddf156d4cee54e8bc91561472e19591caa673493c1cb4e158036006400b8e14a66f4bbc4379052a09b413431f520f9fc20b049075335925a112422583fb00fe4cce2d287aea59319f43bb932c98df46441cd43fda5924ccc1fe8fe1058231bc3d65333a2ca0ff49768486a5974cb49658514a5c319f4340901d25ca4b82973c3c314a94b2e03e91fe87fb0ff496592e6a6632d8c98c867ca4db2a8c585926d16254cbe3c883f0a6474b743089322a5eb21cc34d8ad51c222b5a973d2e7090e029497a52eb95464bac53a512f894a44ba996c5a509c21452936cb0f24da2a32995caa514ee19a45475329a49e0e6a993caa3151a0d8c1f95325952e283454053238f6e2b8a990c0f501a94c7e7c18988a63b2a7c3db8aa0a6374b5454b8cc7148d4b9e0518d4f25cd335e1b18cd697872f0c4ca52cba50a05ec96593199a9e138404f53179d0e29e298aca8f15d214e452e5313900e357a988d2e525094c3e37786f110b94c3620792fca617137c2994d098f7a3422984c3dd072d4c1e2d48606a60b005c011530392c622a40114e1592f2258c3de8e14a6032c5c1d88ab6a5ff2a7c54e8aa311522a82972c0d125c94a869508b12a5fb375443849f593ea29da97dc5a910b94bde03d807d08b90ff61fe916500324bb497b52f99562109c54352f787fa4bd66a792caa5e70cf455852ef9baa4bbc58352f18586087a977cb0d0f6a2c42976c32b06461eb2975c66915194ba644d885ca5cf07440e4867ea5cb066c0be52e38472087a970c5550c7d301e1b18c06a5bf1edc41a52dd95ae184457252db95ae2a2c5e58a5887fb0ff496cc0a50146121a96bc45311094b5654b861115294af695e8ad287fb0ff43ba92c907fa008433e85710ef6145a969c35911422172968c48d242d4b0657486b915fd4afe95f8ae0a1972b9435c8afaa0a72c445869053160d0ff61fe873d2582432a950d2a1161d4b063a78401043d4a865858ad91fbe2bf21fec02121964b2c2b8867b0b8e145c2aa83fd0e021c0c25592a087fb432c20083fd259600842b8851702e601fc2bf888509ce4b02963cae517ba2bea960c77f258e4b045888b13161a2c1c5478a770f6a3422967cae70d722bf2960cdd508c61d74447874f043e088496092b0a59b2c245398b03161e342454552cb8cfa4b263588cdca58f08f495b52c5961a056c58352c3910a21f422088a2a5831cdc95fc6b915ed4af634d8af6a5770e541cd83dd02094ae63868732a56f1d3c10f52b595a62b5456b88a915b14ace13a8a66a5632b9c5708ae511522b8a957d23911094ab61b083a4a5572a145478a8b15123f7c53f52a9a54a2c4a953c69b155d4a8e9518a8ca54b2c4458688a9160d4a8e5458a8911522a1a950c68107fa221444f529f889601fa94ec551253716a428a527b813a026c04f886b104e209429a8805111a222c23186b10cfa1ea42bc86090e02227c340863f033649ec0be84b708094a661708fa4a52f165c7d25295813e0274166897900fa201c2c28dbf0cf94a4e3e8929185d22d328a7c7ad0fba23448c8914e81a7071c0698122a51f01ec03e845ea51b091c1ec839ca0db226c836528b8b521c2a944c7c70e614a1e1ab877d05454a168658d4f0d054a0e86586831a9e190a940c85d10ae0c64175878306b149fe280855b0b461392929c07f249e494a93ec2391e6d49ee381863b0b52182261ec605187949e63bc823b170949de121839c82c305740b0527587a63aea939cc550ab549c6536876d15f549be4748162a4db10747084ccf923a333a935c6f10c7549a61a5829aa3970c7442e506190fa472c830526791fe2312932c40f072d498e00d801700322732892c541224a1512930c07f0a2618ea691c3d71a45497e179835a8b931724299525d8cae18fa92dc2410731496602c865d02a5474636891d0a4af206c92ac34d10b5384e4098e12a093444c824525381f60e5a246c6b90d3621cc2468bdca4a31a4433b524f889e113403f4fe18d0219f40b9857900fd311e2138c47092e2cac62e82e322da06447f0524d88922c82925c3c3077a292284dc70b21361c02167c2ef059d49263b68832967f0fe41fa836f06e2108420f8b3ea48f08ec3a3524584720e528e5c7f121793d3665091cb1e9a490e40690749e9b11dc8158f4d1aa246128e5cca12056223c5f086c71aa22c7c8e591849fdb11947f65241858a006291fcbc5110948f620581c902fd48ee21f843d00fd48e62259237889201fa91ac88110fa112c5e25233872a33a41cd517b912a45ea918ca6907a62aaa917c88d17c2315a8dfc2e9237d41f6172907ca45b0ee41b5825710114676583876714ed01b6036919c96a301b45a8518d80da46328c9c06d232545ee036917aa31f01b48c74f7980da3de2008c06d002142f603690bc978b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dd415d887d0eee4c4445192d70b4a4fae3a587aaa6232214207887d11324c4428990bd25974f749f592cb14c14fae5068a7b14be119c93a5311a65a1eac4028b2f14c22a84965ca9108da49d215dc0b90eea0aea964ca9308ce2a9a94cc657234946660c8849c89772c345718af900e62b5215dd2cb057612ec05c4c91873212b41cd44bba5921de48cc873d0eba12ec6488f41a7262c2a648c6250cca3d049dc93dd264a48246484f418a264c4499444bb8eee144c8cc873d0eba3d045518a0d151a12ec3678d4f27324ca27a0c6db0c4a199464893eb09753246769932b1cd64ee49ee8807278a33b494c44bb8a262e3c927867d1e8232442e3870309760e52964d2c927d71ac48b8ce0922e22a7a97bc0d7073546663bb873d0ef246627a0cf410e0146668cc851325ee4db29f3caa316162c3c0d78ab6a5ef4f6c97b51998a2a16a49b6889f27b64f9c99593b927ba46643db93e995222cac53c53e78e021c1c330814502960e628d3d1a70e094f9652c87b714ad4bde97b8f419e8219f29eecaa1141a2a2a94cc7b71c2231b440388351066065c2cb9298a7732a7c5068a88a3334cfc506887123322a2a9cdcaa515361a6c54a52cb85764b2a9c9cafd161e4e469048ae6a6db38748659391100e3e2a9a7c6d127ca19fa965c0a31a9e3cfa8b8ccbf15410aee05c877505753e2e9ce8d0b269e2a6a15dc0b90e7a3e2c3bb877911824b2c289860922e24e4c15d874b0dae1eb49cf936d0d010aee460860922e21d2c3d6939f26da1a043588e0923d24ee415d939b0de6069403f536da78201fc15d936ca72702e439e8f8b0ef223041fe87772596144c304917127ce22743a580a127264f729f3c6d10d021d2c9c95171a4664cac975917127b64bda8b8ce6d20422a6c53c8a911c3a109c2369170a7cb06fc383498b93160a5c26253e181fa497297bc89f25ee195c38042bb85760d1e1a382fea7bb364c26281c50d014ea654d86b9152d4dee1e48c46a5ef227c340870703324ea27c5c0b907fa139c3ae840f25ee12243bb877911823e2c9658513249e408499592eb132a275c5098a9314c22a6c53c8aa10bd64224438822910e638b477a8b4f2386167c7c34f8b9182103c27386650db64b2c3128513249e3b4c99592eb1cd64f149bd86810d624f8431f86f30de2195c83b83e527ba3e2c26353e385ea117a9bdc40f10e621c42cf8ed30db619940ac907727ba06541c2937b14f14b2e9968f3f25954f860d1845f05de1eb49efc80511154f7643888730b3e3e943e782e721122a2a97bd2f70e961eb4177807f033a1a049edc6b11c39435e86b8ab6a7b349741f353d78afe1b3c33e53d595522ae4557807315554f4e1f881b302c94f465718cc714ad4f3e41d82e310654f365688adf150a2f2c52953cb87ee0fcc18682b4a793109c54853c79f2a00648f48cff012e008c494894d1fd94f165da89909ba306746e853c387c205329e0c07902e2027416553979d1e28aa9c4ca1f13422b5c554921515294de656f869b15994b2e99692cb266e00629b4c4c125e713141ef8daaa15f499c1184d198c6606543174553a5e629ba05cc0b9271234640518f3f1a9e15e480e888508a615542a9887d11461b4485786809a3302e49cb88851a324da4970887d0de218fc9cc8579217a1b3c20793792772005c00c91e91f6a3e547ce8ef912c54e5e68c851b18aa01ec03e8683272e05f29dfcae7276e2b62067c0cf00854ef62328aa8a6d3346446093690dae4b829ddc3e713f14ede8668a5aa6b34d645694d199a321ac49c484e71c124bfa700c3d9073102e670080b90da24ddc34085550aa642ba9cdd3370af24e7c3d682bb27354cde3d583250f5d02e699b8e01276e1b3c9c4936926f21e242aa850d277202e48f453b990464e7c3d682bb273618fa9dbc67d25c231529dacb2f1539380699b93791c014ece7048aa0a7632a2c9d7c3b707094eb65748adb151e2f2c52e5395846e087a8a8d15102a60f7c100417782ee026a9c2c7c722054de63bf88c1203a145c9bb87ab0d0601ec41181cb26d9380699b93890f1215549b4850d09ce1d749bc93850c7e03e4080874b1c023c4c03f5385a656408454e93171cfa1cda9bcd33727121e242aa93690a1a18fc3a59394a6d3230428d8c5500fa1ebc79f924123fd414e9779052a66f4e249c284e7266e4da43589378a757090c1ca53a9913e1c1c0df81fca6f34aa43ae9379111d4e3e8818a84a66f1dfc28c5053a66e414c39792bca70b4e243c48555270a4e3c9b453a78ba6353a9c2c4e70eba315433e86b127094e962368a90a74707cc8b453a1883a0fda9cfd2410f594e4e0b68177272601fa9c4d3890ef645029cecaab12062aba9cdc07f059603dc04e53998cfa4e343415141a03a45029cbc01d23fd4e5634092e1146203449c9cf1301353b4e1b08ed2a7232b8c57c937317b94e3e942863f271b072c9725389a71234643588c451c394e1e3589386a717207c1a792e8a713346435884e7270f1d749c2c88f26f24e0e2398aa4a6f311cc9bc53818c8e21a29bfcb051c4a2c2a9bec5550aa61c029bcd37915394dee1b484731afe2cbc75687511fa62f842108e2700762d329bcce25153d4d8e9b18a9ca6ef407433e5375954a119c55c5373953e119c5595371845a2a3a9b7c34f10b94db600b817ca6d7) (ReplayFast.packedGroup 6 0x300c52b88a914a90a5e0b9807e82af11b45594145a0a601fa05cc14501720ff40ab874b1cb1055e0a280b919d623041fe81570d624f7c2d2867b080e1034177807f087e068c14b81cf26790a5e35882919832025a0abc145241e02e20a2c0b9028a1d740ab82910ef61df480e8517250a33ec03e8253052e485c44283ff256d485e0ab80b905221dec9bb901d1e7e1d740a2877d19f60a5c28b807d04a6145436785b10d62162c273888f1d962a2451989f7136a2c341af847b08f210bc8a0c42d16993b2e44590771c2a11ec28c4e15a572382c3de8e528a33204c4d889f3150e2bdc4618b0686bf2c2c5808a8914e208b4844429789ce25d2148c15701720ff4273875d0a324a140bc817b06be45043bf93770d620a4496192ef25522274447846d1c2a0cbc765930d052e1302765caa7243e2abc7658ab29c2b38545628b09071e2be270accbf1c162c0a14bc29725e63852148c25f0d9e006428a82c305224faa8a0d28502e61e24286807f057a101417c874f13150d7e273835e8a33055c05c814509ce1d7428d851918aa01f43bf8cfb1e7e19f4129835f0a2a1b3c9618dda8a2b4bc4131801882af02e439e877502ae4a14289817902f605cc03f874f13161452829c4491109262e15e821e8a2b027c99886b120a5055e3bb877900b202e43ba873d028a139c28a932d00f6162c67d86831e7e19f408386b10e9e262c43e888525861bc444c86f707fe0f840ab821f12de272486689cc9317048c3a786b10eba199482985b1013e1b3c10f92ab25420a9c4c5925907c212ec65f848913f62c4456b8ae5242e2bea829c74f25e2008c65f897892eb25d44b1896126ca25e2729d37114ed376e829936699d3201c5884c9b91362eb24c5ce4d275a41dc98f898b15aa2a245718bcb14ad262e96d88071c2231b43db8197106a1e6c3ce82e10e26326a4bed3c915ad0c6e2138e10829746446ed8c6e828b02e45fe814507fa052c2aa86391316407428b937719f601f42d4831b12fa33a404e89c3059a10142078e5299d33cfc5fe86630e961b5c05289f919d208e48dd4ce9a5a61e224fcc43b240925f679f88c10dad0c6e0a2814b0aaa02e431c898b26ee1ac428b85a900fa407479f8cfb17fa0ff4273875d25321b3c4be877d22820c6c12689f9073610ec1f3431b8d9e1ac400c831b27160b0c1108405081e223c5ad8b0725722c325adc871147b11b44e3cab10f7a2aca4bec789147a25f44b180231152222c5ad897893171cf42898c6e829702e45fe814507fa139c3ae863f234a035c08080f90296271c674898b22821df43ae8e259c4a4dfc5894e259c4a29dc5748acb24f62972712d25b1c4a4a5652a8ac314de49ec570525b958a2b8c52b927b14e1262e0a2863f0202052c8d283fd01722ff44e3875d01f233a49bb8e490d62407479f868309ce262c04f86d693171e2411c825f232a087c44e83ff1316223c2368e15a43e2adc55888a9156533a6273850d232201fc2028407057a0b0415c81791386027c70a49c782021cf428987750ef2464c8c8807f19d22274202840705d64daa0a5c1450c7e03e408080d7234a02e41fe814b138e1dec3be901d0a2e4ddc79f85a924b625f44bb896f12c2273493dc1132361496e36793fd003221541a7909a938f0ff405c814517fa18fc0a580f909ce271c80e878926ee3cfc3678a3d12fa25dc4b189c3004649ec45487ab12f128f611c825f25e1271e31f814b01f20404273850d232201fc20282c1057a0d7e4bc930312f9052e07c81010a26464403f840505820af494a8775004505161fe80b926321d745fe8cfb147a155494e85190a2a1cf403d807d0e561dd43bc865d0cc20d7c9fd93ff2802227c0a289610046270c4e38979067a201c96f4145828a1c1c36793fc828b05140a5925aa8031ebc1ff867f0d624f7a9ffc39b02920e5218dc6cf0de20c6a9a7c69b15a928f69a7851901720ff498c8cfb17fa139c3bd8a3d27fe4654977875d2802414e829870d097550065838ad3194e2bda9ffc9c912c6008c4e1898726fb1a6c67a4e4584421cda51ed34f0a32146c03e807b01722ff41fe931919f64fec7228a3d087610149be809d05994df621d840519f6086c3954a3d8efe1dec273835f113e4df436793fd12c225e44b18a3d00454ff600c826305864fae3a5832c9c8b02e41fe931927d50c6e00c92f11c8a0c6c42e5367a6ce2c1a9fdc1790da219fa9a7c73d01720ff498c8cfb17fa1ddc28a807b0b521cac9a784e726321ddc28a8cfb0e7a01ec395867d0d6230649ea534f8e7a3a7444f80b919f61c049a786cf0e9e4bc461989c6a5e34bc400c53dfa7be1eaa395c43b211a1caa98cc5a518aa464439e8405080e31bc0bd8a3105820af498c53f9a3de2c02701c0a51c054fde1b493eea7eb4e6431f53f3a7324a146a793f181464b929f7c3bf16bd4fb69bc8ae8a7932c4434d8afaa78f21cc965d33f279229e286bc87310de357c3db8d7d95422f2455a42bb81364f1a05cc0b9057621f444290d70eea1de46be88a325ae11442d293dd27da4ee26bec0b90ef21dd486b82bb10fa22143bb840f11324fbc2899285217a056476992cb1afa2a8a9f7d32d27b619f29f6c67d26231ac465f50d781720aec44287750ef24c445518a75161e435c7bc84512041435e5518885081e435a988c0b90ef2)) (q (ReplayFast.packedGroup 6 0x1cc4a3ec2e510e13b5676a8a78a8f72dec43191daa8f30de4319547786ae0f6444d924f098150b6301942ca8eb201468554598fbe5162a39c443275551c6544841d153d51be20f8870a24b22f44a4804d224951b60cd946ba03a190aa34c86f22064e6aa33c1f700fd519684a8c70a8c7226c5dd5461809a1512a2fc3df03f61322a2ec89b03e62eea9a6d34d152946562bc9194a8b7272434d8986a8b3110c1a982c128af090c17f5455a17a2202a29c0e30265029e23780a6995701ac5a5894b163e17bc6555451833e18fa803d0070715513e027827ea89b48eca1d544b8a1a16baa24c0ad015e126aa23c0171f394a7ea1d924d253d511685e8884a8873544a20c6eb287f251c2f74c61a4763182819c6a5206550f68c8943b880e10140b9942ea8733b944468307062209e2a16c7dd017250b2a1bc7d3128150d635e86bf163e2d2c350842b10e550ce2cf872ea8631014a17c2c100fd50b63ee85a093a310ac4e88872a85722548eb45a18af216ba19bc3370b4150a62ce886ea3bb10bc8ee530d8d3e4c32a13c0310dd5509632a863a88730bb421c40a7a3be029aa11c6a5221e21caa10c4f90fa21cba830c89520c1507e2de9130987b226c0fd8c3c83fb06fc0cc81fca83b0d84434541b8c76190c32c85e4a83324cc27d51d3a3a62de2a0bc60300fd50561e983d51485504e07c8642a8232a546858aa8a81f2cbc550540d8ac61e62a05c6a50d4631c2a04c0fb0739475688191d5172d501e1db8a7ca80b0edc53f54038202190a9fec41d06c60fc29fdc3cd07ae29129fcc6cb11254fae0ee8b4ca7bf0f0453053c98e7202e29e1c7a708152cd621e8b34a77f1ac4825d04b161d4eb655d869b1581481e12582f9240d4e1e8c88406a6ff1a0433e81730aea01fa593cb27013d4dde05c8748a6e310f46f3898aa6df15c42d7525387b6494a7cac0171f2943ce40d90f2a6d711f40835369885a408a9b3c42d10e54d9631d864301fe198a9acc2490e914d3e203840b06460b3299ec36119c94c6617c8460a61b1f444375303a57e4a7297dcab7084e2a3296dc05927854b4e56885eb15754ae626284c103f60f9295ac35524760bfa91bca6f15864fe457b514ba4761022829ca9b17922aba712c5d91049377e36786d1003533ee9a78af8990332047058a889903382c77b8a70849f101418c84c0820f0d3c26240b98172138433e80b909c2007c083824f0d063cfc8a5888494432b6437bc61115cd0ff62cf8870868f3204526424f89ce02e408384e120a64e1c358877522e1041e1278ddf020e4b0a0a2c7b5100e2882083c24f07fa02e42709053028a1a0c0b983470a02377c44283ff081e139c6e98bfd003e041c79f86cf00361ac43c4826117fa21f437886f70e960cb414c8cfa9bbf02e40a2850109c21a0c0b9824f068e374c5fe905309ce1d743be888522f605cc22090c9081e016400f81070d621974069835f029e377c7128b0515922b6453a8a8d1aaa296a712c88f253a4ae46ed8e25228311b453d4e25845a300c5214ddb94fe08b45334dd3910a141c91b4145817213843418173028a093a1a3c50902890c960898c86849f02e427090530d063cfc358824f10aa1d742738173068e0c946ed801b07fa374c1ff923b0a021e24130834b27d5374e3ae84e702e60d1c1928ddb00360c0435892b507fa496403f858b0a021e241a58e2522820f646e95141a5524bbc958887111162f34308910f17b235c47ac90771e764502192c173068e139c95492ef1b4605cc283807f068e140c3c483fd064a3b2e3588854864b0d4471286cf00360c9414a8dd39ba61302712c89d26d10d1e273873d0a16142403f86b110aa0d1c5adc43d06492156447920f197e487a1a3c6b100361b3c25d8cbf15ae25f46608ae4864b0ae41a3424f817213848298f3f0d061ac41fe83250eea093c20792db09c21a0c207877d0ef61dd442a884302e61ac4273875d16b601f4230889b06be3b2c61b4b5b89c21a0c1ff8f3f2476228436792d30035093e3be877b0eea21540b983e90d62008400f83fd09ce1d741278373080a389403e858b0a0e09343958b5aa54311b455b4b5b96b64a74907870d1c161ccc3e087bd005628fc5748adb221e0c2a94ecc1915613896273807f0a3a0bb463780d701fe3892127c827049e01f428392a1014a4a72979c22d23714a7602c86b10dae226c37886f707c246cc70acc190a332aac55490cd1491093e010824f0d62139c03f82d505fe0ae400d85b10d9e30dc83b888b062a146470a89b5161a2b1457c881512d640b228cc88b16022b846b88518864b02e427090530d0605cc79f86b107fa1dd494e8325081e4b6e21d8b5aa56f0ef41e08a6296b7223c5ad921798322ae2192c405242e0c6419252178042485c166529d8efa1dec05c84e10d063cfc829877502e60ff43ae929d256e006c40f92db00fa16a49b78460a5b702e42708f3f0eba1a0c0b990530eea1dec3be83fd253a4adc00d881f07fe01fc17a92d38e9e0cb295bc40f0d62139c367888f1d960d7a94ec021049e4a7403f85a92542207c42e92ab86321012950c0211bc94a7690b8349064a0bfa90bc01b242e0bac20252598572101290bc5cb0bb22172907cc1915650c9615c832525f601fa829cf3f11824cdc00d4ddb8d9e376a67dc0d32546053c9df92db26b2) (q (ReplayFast.packedGroup 6 0x57361168a64868f0d1c56655cb85821f7c3d655c1a3725702ae4cac7100e2b123abc75710b5571e1958824ab8b201c4a84b258a622c92ae1cabd15822b1c9048ac4ab833c8c56255bf86c22a1aadec80715a956ee5698ae1257e3dfaadcc50f247156dea2695b580fa3f82593cb270a0a027a253c5fd0d9e217c2538706ab67381c3f755b1858e3622ad7cadb160e2b2c5478a771aaa2972ad6c2fb04a156ae55c846d26290b0e5b182c305724dfc04e55a9881e5252ad3d5a10e82169c03f51e786c2479aad2c7e51fc1568e0188496ab431d1c17d8740ab3f01ec03c880286530ca43d8559d936a27dc5198b4cab3726c44f98a2f169956665478361151e2974acbc3b519c95256a4a840aab2b218442b831f06b1564e3de8a88ab2321cc43894d30f7a4af2ac7c34d054556360728138ab170e9c75693a4ab132bdc57d8ac104222be2ac3c3b10772297aa8bd517151531f61d88c7cab0b1214202451d8b5a1472a5fd4bf10f9367e6cf8438a32b0db4456514f859256148a78819003205e420591952321561640d82c7229d560e3f68d8aab0301ec03c87feaaff01e41248b86aafb464403f8173269d55ee8c89193072e092407d807eaaf31d2405c8742aaef3fd429350b1a1620b32abac469066a126aab9c8bb18e2013c114827eaae3045464341df8d3a077c373556daada1baaab7c1db0dd555b6448848f107555ae447888b08c6201472c556986c2324a617c69b185e01caab3c3d9244155963c29220aac71fb49295561998e294aaafc6b12abb541c447555b8e2243644568c7111da104caacc1b11afd555e60c8aaeaaab03c407d8961178a36d2953c8b9254e21baaa9c89b069e1f6440d885892ef005c00d801912ed182e2d5860aaaa30d441228c5aaa9f196c0f88704aa9b143c03f554b8b8a16dc41c554981ce1a74318554781ce18c2aa2cb132a762c12461c813118546168159184a2a3014c8a851f18f6a47c299ac7e12669348e3b88d22a4a31b6c155521b889e486a83fc61324a13f561b38fd4989f22648828c4f08a53f268b3907e9ea33a3c7e443c7878e3d425efc5c517bd32ae7478caa945b459c5164f6381623d8a90cc48d2431454632c9150a2db02bc8b64d83a2ce360a4ecd16713b153c64ca94f0849f11f41274b5185922d42334c3730cd1434e00d90d2a56b01f495a414b80fa052a991c625264549e60109278a5131d7c944508b8ec2422a7eac6171fa9522e1a8948aa78305cc9e053a186c64e82453c3cd114d507e2c7941ea6030dcc98055438baa14ca2bec0a50af944c62c7913093ab22644ea517f837e45fa8a6c4e12299316e1ef8c5aaa8302b4057849caa7f1f843a14db99b721d0aa9ec0bf279554ee3f087412a4f549c3a146d58a3e1b52a9cd2dd15ca29648658cc6aa6f169c3fe553584921d0aa99c5cf0abd54c643088cf0c0d37666ec8accaa5f2cbc54b4b1b8c3a2c6aa96c241231d548e2369522aa5708841ce5529a65a1d028ddc24723752e161208b84aa4f4cb4a92d33701321eba101c1a50386080aa91c3b1188d35561e58d54aa431194a9053bd955229349de8acd2a430da41dd8b5eaa3f05646bf551d8c2243b2082c0d103360412a8dc86716db2db41cb5519952e2a6c60d8a90aa2f2a1c3da8a88aa2b2a1c52f8d8114f5544e56a8ae31ada2be2982c01926095446380950f8b8e168c30454d7802e535aa86d2bf1c114fde23993f6aa1708640224f439e8629a2a84cc2714d1541e2398a94aa0b180c927550387662a3250ac0e71429540608a83a6a9ff190ca018bc5179f2f3c44254fd95c62d7c52b54fb877a2acaa7ccaa919262aaaa7bc19d00fd53ce15394f2a867166ca1952e385de0b2a12ec25d25c553d647981e6a9e705641fc54f1942644aaa77ca9d082e2ac2a76c7c7117111765a982ef08b953ae4d88a2f16062a747f68ab0a9d3070c0e68154a9cf4cec43788731cfa1f1c20b8ab4a1a7005c00c90d312c5539608b94a2a6730f6499c54e387b20e5aa70c351097d537e55088b91569537631d864301fa198aa6dcfb5083a47a2a6cc5710cf9535e00c801b12c553561b091e0a9a733ec5864df995622bdc5708df914a9534655888b915393c969b0939b257a33ec3de88b915523c9455754cf83f21c1aa65c3df098d4fa69f4933fa67e21c2970d2e129953e7600b91e91f6a3e744b194cd883a3be2a65c68125ca190aa64c0fb2611531e5558bc9152d285606f8a14a98b06ac0f34e2f97f638baa61d3990c85530643381c0a97f2d5444054bd921a04baa5dcd2f0c1617343d554b98cb218eaa5bd209150152d6163840aa96711b4a5154b196662212a57c65b07ba03ec0fb8b90a95b221498480fb166552ae231919aa95327a47f054a786f21ccaa52d3ab00fd45562f69154a4d30974934495780d6255c35554a3876e31f2a50c2c9043d527e34f886e9a9b353443e549d818603aaa4dc897110e13240fa8be8a93319648d251958fba4652424c88110922212a4bc31910b93c2e0e88f0aa92b0c8c20354938a1a5092a48c2fb23194a0e44091d710fa2fa46a6819d2505425e00d9096a91f48ec23e84c49dbb3b74434548d803a0412a45c3d904860a6aa30c4f720ed22f645e9460a913056466b548788220f2424a5485952e0d8c540548395360d8c5425481957a1ae4560547f8fa6) (ReplayFast.packedGroup 6 0x2c9ca8983a1111d46de3588ed71c4b45c465f844115aa2a2456283b706c22c9e35887771c062b8c71286110c9a147c3ad82550a6e0e9436b84631bce101c0bd8b269daf310c2448ed708a245c44428bc50fee1fd40b9957d24a62cc42528cc89daf14d48b88cbf236e2b544fb8af915123adcaf28ed7076e0d84375869d29fe4a14961880d0f66260cace883d05c228e2a7fc1ad03560e9a054c6b12d523d5c0548ecaa50b17ac41991710f664b0a054c6b129fe592c65f8a89076e0d8405491711d6e4b0c3758bc503aa05cc8c1928501fa198c31d564b9af2222aa7fc45129fe22147789285178a1cfc1cd8173273102a63bb80a89eaf1ac482586b12d5a592c7ab56b996122c0c56b8ae52d675a0c545564b9d961ac444c8bfb22e13dae88783849c5f22647174f579d965ae47ab8b0316121c34358888f25ba2b9432783a110d13d5e35896b309121ac49cb9171197e110456a8af916022b8ca8991b70c22331c08a811727a23d5c54483db0a6e30ec36b80d70b6218cc31884f70d3a592a7abc61122b626d47f78f570f962d2cace88f31ed53d5e4fb89b51eae2c7cace8f45045e2ce2b5ec3691d195ae676596b916065af43b28ac70ece29cc3588e032d7f45c444792c308c6506c1ec8c0d1b3e466aa0dd41b166a1ff2b5ec9fb146e2c243588ae52d771c3433291711c12222c6b892c31022204c3d98b1f0e62382c485890d22621e7c10482d905655ae635896b92d671d7cb5956b98d623b2c7c7c48922e232fc9618af916022b8c3d98f571ae232fc5718a3313ee26d48db8b1f1f1e18ec273872f10c63d1408a864e9f1f28cc8db89f71a0a24e45718f8f0cc64f4452b85350c36149c6ba4f8f95f227dc09286592b863adc7c754e588f65392ab2c3dd2ac95ade3bc95faad6b1de491056b3997e2c02b58cf1d27695abeb348ad8ad5b5aa458856ab98322ad2b54ccbf16195a9e1dd8a5a995b1f7c6568858a60b006c98256a582ca4f2ab51c59d0b3e33027fec779215106a60d481851ff95a862ee8d3ead3f291c8f38a78ad3b10ec395967d08095a6e3e187c5118925e600d8017003225e2b4cca6307ae2922199c3331aa135962b68d65106544de3e69136ad2f035c2078d349ec73d8c69f569583ce126ab49c33d04b23ff424d5691955622e454b54cb83de532ab47c7810c0d05f6340867d002e05f42c2568d95b62b5c67a8ad2ad172a8454e8aa5273633d2b44c16504120fdaa05d02b2816461210ec21d04c91b86370883aad0f0edc5405685876e2a2ab41c70d2ad15a064628c71115a59c408a9086acff05941fb567d85da0b32b3dc24707ba0e52b3cc33b0f7620d2b3bcced179a20d44199113217159d61109578ace71eec19c8834ace335445a181150b8159be01f803b0066279a8f4d263002e006c00c91e929ae3ed4308964912f159b63b5876d14c958d611080d722413ebe6f98b0f2c6a2c0a6f9cdf31f5e29d2b35d5f5161e57de5818765158d57d6afb95f5159159a656484f716092ca65688b2915ed41e662a8d2f24e641e42ab55f78ebe57dab33d22114e559961b490ecacc70ef455856619a9e569ab2fc2e50e6159765c3824500fd1aee35d912cacb723f411852739a5e49cab2cd1110827512485c8b4b08261252b2bc4131695513e19e944eaca71a6c3088d7319623dfc6658f3b0dca1b9c2da9652a6ef1f849bb953eacab22e454a56538356049c4c1565195aa2b4c63a8adaac9f331c52d564d84ea2ac2b25c6110c9e045408b8cc71e763dfc58f8d0511b624e407485271fea18cab00c5eb0a460e3cb0086eaabdb57b454d56498e1a3a22b23c40f17ed57863bf95e0ac8b2be457b8a8504ea29b2b21cac718ce2c0a969d2d315ad3cce4408f3310f9590655e821115c15626ac48ad0ac7f2b446588adeac7b0d5442c561590a25852b1dc2612c73014c14f5637941e416450556358ece29cab19ca770f8e29caae9d5d3150d0c965748a5d151e0f3c192563187c60a7258bd301162e2a32923c785248d58be1db83c3148958b6122829cac571ddcad04d8d87be36320bec07b0aea026c0be54b9a9724062b14c2410e91589e0f183bb1c09589671d80d483b307647d14b89816e2e2489856238b3616543725621961a1c3458355d3a6c6574ab0fca8b0ebe2a1ab0eca8915163844547561b84ce48caa0dc50d0b4e506c341534b81324d2a77dc2491df5586658d8868ac2f354481c4f8f9d523e3ab0ac3190f59584e121829eac231c1c32b81fcac1f01fcb06c7ef10b60bcc5c3560b86a6090c1524cc38bba330ab04c23f0e85581e9279204ac0b2f1403f888505f21d0a1ffc3ff16e62212b01cdbb071d58060ed90b8abff03fc1ce55fd8f6622e2afdc3dd24414f8e26193e3098d3cce6bd8f32abf32c1c54790e114ed57de3b58ac2abeb1d8458255f396221d7c58342ff86a212fc14182feabe339b41c255ef962229dc6628ab8a58b4b1458854d1a5de57bc97e8d5f16f25342af7cb11161a254458355ed9aba2aba9c7d38f15352c96592801aabd707bc69655e996162c143de8b12abcf1d943b38a64abcb2be46718ac4abc714b42ab55e184c21d6aaefcc6f08860bb420555dda03a1ec2aedc7b30e824bbaaecc8230f61575e2368ab8a16342c420655d5950e574e570853914a9574611e8a30ab7b56f456b55cf89ee)))) (q (q (ReplayFast.packedGroup 6 0x39ec6a852938db6005c00c801b129a24a401b89c928b6223c5a784791ae6329c4398e7525255b362d48706ad97195c7b94d5b9ab65b261b48aa4ad8f038c31856c5a4be12fab61c867079e0e12b60c10122ed5afe63890a108d20d841b583ab04b242ba6a1c767237134961ec947292d3184c87f886f0c5e0ba40c9859d18e222dc03588df126625a4b5f8d2501d20ddc6a18d8b10d1349600580c11a495afe309862f0b3a13dc27487d51a8603a406080bf10d21e4c83f4d438c5e167479a8d4316855aee00580bf20fe41acb5bc5bd0ad5595e15783f0882b1054b2b56ad955e294ca908a9aa6ff5ab455c49cd939a2b7a4b7ca5d0d1629449bf8b6312dd2736574868b15ba4dfc5b189ccad5b4b0460c56a984da0eaa6decdbd12a55a4656f861115a13b36205840503923b32b25c463080a4e926cecd9d05022b329d2c473274957967319347075556165768af50f7a2bbaaaacdc115b95536877950b8c6652f656584f7160d526e6ec83aaa83711b45564d9d850236729f9c6191b814fae55c869115514efeb488ae8a68b02941ac4403888a100a990c169264108060d081bf04014a1643788730b2606249155273a472101a912cb2f274a22328dbca85236e2aba8f9d21f156a31f454551b788da31f28b2c7c923e53eee124807e9ac3358457a8aff0d0e2b6a6c5d0d90e261f526a1d09106ca404c3ea4c5b8a9214ca4c3c495092e0cc49f5432981660ca23abc1cf0dad17ceaa8954c84a30a8c150835104a10bfe039926282a714b4282855a823701fc5e28d8a808b014c1ef915106ae4a1c62d807103de011417d82ed05f20bfc264889b08c645947dd404580a6010c1ab83df250e316c12f804503de01fc128811b2a1614b4282855b02a6532c26481cd034605320a9c84f1dad046e1ef80ef236d011603d807d0c02094428787ef0eae156a021c3df00a6046c2f9877f22a249f4942807f00860d5c9438c5b02a601c40f7814d01e20114296950a82a7180483c881d0b5a216a021c77f02a603c402141538be64a1403f83df00a61dfc93e915102a6196c91290791a8614b44c352258efe140404f89869a8717cc942807f07be014c3bf927d22a2054c32d907924e6261e4c3809b139a350c912527382a6014c3bf86590cb6343c9398db0a50b1dfc94252bb8aee1eaa93bc45107be0d5ca4d4c2d95b62ba457a8687185949a667a8ae499531f1c6f145f382360f7c07d81f51be101161ef80532c1601fc1ef805306ae180462c855b0a0201120a9d2690be6046c6c681ef00a60f7c0a980ff0efe5adc8a8801b195149a608d8d8d00a60f7c0a980f10be607bc934852d008d17ce93b80530efe14bc2af85f300fe4a16121835118b549a611c9269003114ae29586d6a4ef0f7c07d922183ea2e428d5d48b00fd0a06309861115b904ee11c84512575046e09d83df00a61dfc8a8811b1bba14bc14080f10245046e3bf83df00a649f409d811b039a07bc04d8b910a5a03ec2af855d0b52493ca70807ea2a309841a582a2a0f314bc2f9855a99b74d142878d0e82771dfc09d46d58d0e1acc36a413b8276010a4c7c0a501420d2c1518095097d0a061ef80531722157c2ae81f50b5204f6927927700fd010e1ef839700a604f415184b31722196c0a68cdb06960d5c1cc8239267248841408ddd023646ac02142818a5e49cc3ad88050bb219f44c7413d87be0e6411c839708764ce461d8053050204f45c8865b04c21d543ac927f250a46dc2438071098e17cc44e855b0b5a395209ec3df26720e6414081fb03de0e5c25b813d089e454461d9221087609843aa875900e2383483c85f30bb61ac444784732d1504f6029813d04c21d6403885f30abd4a9600f8122a50b0f7c02980432a1637c425982a2a36f046c0f78df0a35714b493f4f8f879e0d9c8d54f57a372089c51a870d1a8231d4a198375085e21a44628ed11f493b5e3bb87408dab330468f86e509ce1b52712c3972326040448dc2fb00fd0c16103830505be096c48d833e98d7220441f888492a31a4463545b3912a45d2241c48316222c3440395f3160e58849778a030cca254469d85b3254a1e6c65f888d22620c34a5e448381523b5c5818b0909061a0433e8e251c5e27ec51b8ae521965aec3b3876514e62b1cb5f9171058611f4961919b28353b5e05484830d0219f47128e2f1dae2be47ab86b915c53d5e24186810cfa38947178b010ebe3e3a76bc0a909061a0433e8e250cfa158c40389511c5e38ce95f8cbe9c4b228c76b901d0c76195c7128ac714b22c2451b89fb13722ad490f8ae5022622345f08d7112a61484409836d06d62c8a712d01d0c76195c925864301ae158c7128ab302ae295c5718e052216075c7194ed78caa509431f8d4f0b4a4fcc0cd80a3014a48e41ff95849c672b8c51989f7136a2b1480e863b0cae295ca7e811306da0dac4468521101e2c8a712c807111a25442368ab0815302a49df4b2784aa1d6a054c0a91d963d5c58886b1189e45c444784412586118c7198bc481533d5c76586b10152313cb5440a98d625aa40548f571d963b5c3b6875d1c4a46dc22886b1250a45c465f8b26a50b11441d783c32a5a48845219555072d46de228966d1a1e36449468ef12731389676b876b0d62389276bc6b11dae46dc22886b122e232fc6c88ac514e20f04593cad50d62) (ReplayFast.packedGroup 6 0x2d7c9314251984e498a020cfb506c2005c00c801b00823774038915f04a20f7c2078383070a088406b829b09660532128c0190036005c7af89c322be0f7c7da90d312b62cdc020807122fe30c489e8b2f12be101420393c1230e0b3403f892d166609443bf80b90c1a168289ec019002e006c8af83df22fe30c401190d312b6201489e880708e625e44af8d8929624f04203517f88c644f659b913d212d3d7e59b90971ebe118c89ecbdd24c53d7e59b90971f6a006c00c8017129a00dc1b08751227a257ca6d917f165e11cc6138385017e3d7a89ed15f07be006c00c8017008201c4202913d059a461e1a882ed053545fe00d8019002e257ca6d8d7ea27b006400d80171f6a434c4ad8b37080a0b0436b8fe0a1a72cdc84b84890036006400b8041006e377433286b5177a222c231831506c21d44704895f21a6457c1ef913d13861104203917f02fe066c0a6513d8d6a1a2c71691399cea260c37350d39a96498a59bcb3724c53fde30287870abd38be1ab87871b352cde00c801b002e2cdc4e18f791c5e011c038877f0eb631144124b379c5e14d436d80190036005c023804100e23fdc3bf875b100a222c35886cb0d922cdc41283571136181489c917510c216b428d4b378036006400b89631f2a011c4a6803700e244f489d802321a633d441988350b2e17b424c8b369fef38bc7fb87850032006c00b804700e241044e4933d06ae20943ad4ff79c5e006400d8017008e01c4b6d921912b62014446888b165e118c35895b712bd38be36d8f950032006c00b804700e225dcb6d895b1c5e33fc8f486b10d961b247fb87790eb62014ab3888d165e3ed4231895f2b6e3f527fbcf950032006c00b8047129a0104494803700e2258c3b28ff70efa0d5c943913b267a0f644bc8f571f693fde24482671f2a434c438801b0032005c4b1802319ea065c3b2894d006e470c58f8d51127e245c8c386a700d2179c7fb5187a1a621c400d8019002e258c0118cf5032e18448ed9186a2771df489d51879f2a006c00c801712c61d944a68929006e008c86991c310e2461c79151e9802e006400d895b008e2534494803700e2222c44796cf100a0c5423189790eb61d743be87790046258c8698e091ae2442c67a887112be2c7c0cb944d127e162c3538b4b05ca3c8a717c01b0032005c18188991ef238bc5fd8c4f23d22722b67c0190036005c0238cbf2d9e1df498256db8d82186400c801b002e011c4a68929006e01c45ec807511161adc0db8805062a1d6c58f8779196a258a99ec01b0032005c020807105460a7c1d783d907be08847da933d22bd5b6630996d789ee1a4431756d59a4e18bab69c6c118315b4607e81f7029d4a2e945863aad9f01c4445945b900a1d6a4f0c0190036005c02380710eb64f2439c89e0a4331ddc3ad513d8036006400b875f227a4c128ecc0790582484a816d097002e006c00c804700e2498c36b875b05ff0edca72875d0d720d8400b80190036253449480371116389c17f85350ef61dfc0119447101a08b458f83871b5a3e347a288691dba4384399861b0f9213ea17fc3b71836025c1b086b91116389ca7280170032006c01b897705fe1df4011880d0bd63aa47f086eb1d16352c4c142ff8e32006c00c8017288e1e2411682ff2112270c2078c13912e304a465c8630036005c00c83b724c6201402380710eb65394816895f06c2389c1b9894d006e535c3ba87790eee008ca238977101a201c58f809312f2236c48690c70496232c84b85eb0d72306c75486eb198e260a465c97929ae218c00d80170032257c1db894d006e476474580750d821adc2368cc72012045404b88cb1ce63de410688a70ad633fc6d991db01d547667f0957926ee1ac43d990c519fe223c438817323b1431e3f290c6a05b0d847138805002e006c00c804700e21d6c4a68929006e38242398ead0b8a191c7318115163e024c434890904263d1412d94d70eea19a27ead2631faa1b244454fd5a4c653944bc836120160edc00b80190036253449480371faa0ea41d2811508f22c7c0de871510d2191c4454fd5a4c653944bc836120160edc00b8019003625344948037205a218c38a8d97163e06f408a94a31d5a118c4af90b102b203347ea80d701b227248af888b0d72497484b502da01621a430c902d163e11e484386471125402e30d900aa05b24344348c7b0c3a083c0de4961a4c6240c40286b9169e005c00c801b129a24a401b804700e21d6c90c89c9240a457c6638113078635d4433861b0c3a0ea42e18b1f11ae06f449d82570a4e2584816877929ad40b63b280190036005c4b0896f205a5b3c4a68929006e2d3ca2d869f0d422c7c0498b4b12e21f4c43882e505c20e3c8dc8814a05b203c81656cf97ae40b2a2dc0190036005c4b0896f19ea40b6816930492df1d9436d80170032006c4a68929006e2724a2d84f728f6329c439862f0c6e0ba420788670c2a185c06b81931db631c4110838116863ed4103839d075e0f64404809685ff25dc00d8019002e25bc4e484f705fd25be4bb86db24c61b5c4b7502d8db6005c00d8019008e01c493186d7120620143ad877b0efa25dca23896f92062f7418a86b910d6005c00c801b129a24a401b8e0918362d3c4af8097205a0b5484a87d304563ed4438886f13f20b84193896ea05b3afc6b9902d1f0e)) (q (ReplayFast.packedGroup 6 0x18ca4b0c7930ce1257e01d803d190d256e4458315111d25361ef8bd492531e145f948cb905a127219bc0a509090aee27b8a4a853716b431d42918c7618fc2d68a30812f111c04b417d820218fa04bd23d233501c62238880808f1ad4758403795861ed4562401b9b9e2b4a00bc2bb288e3e5400c801b002e25344948037052233fc04b848907a611b4623888f02fa3ed435892630d82256c0238979090a270a023cf95052233fc00b80710032006c04b846d111e308440292630d96011c3ad875d0576511c1e989d1066e253449480371b0e384c9828c710eea1dec4b189770e1a2dea04bc29b012e232c7ea8f949197025c4bc829b052233fc15d94470032006c00b804700e22014403875b260a1d743ba92f312c5209621688708e571a8c25ec7c310dd0bfe89b8b4a812f12f444586b1111a118c17f80970036006400b926322a656dc4ad44bd8576511c7ca829b079a0a4467f80190036005c023894d125200dc03888050eb61d7493194e506c2389c25e872b0c8a42541168db3070e2d2c63888c51f1a2c7c46e90d90b863b746ba80ea8e570aec14d8373100a006400d801705fe3e5425e888f08c636244f2836124c6025ca6b88cb192621a44e4861913c2256c3a487e3289912f67ca82bb288e0f341b08e2724c6539400d8019002e2534494803711121714a518b1f022a191c4348f4511950a6e17f80970576006400d8017008e01c47da84bd111a223c40286b10eb6498c35c8075212e256c41289791fc256d414d80792b96431ca1e87ad0f120bec606872b0caa44ba412c29119fe12f4447888d100a498c36580190036005c02380710eb61d7417f83e90576511c4a680371b0e384c982891f0eea258c63a8d412372065c1158430897b025c17f8fb50876006c1488cff0032005c23184bd100a222c358874b080a498c8a9895b053625e441282cd2afe474c4b144bd8032006c00b804700e21d6c7da846308f2025c17f843b1f2a0a4467f82bb12c22cc42029263212e12f44b782cd1c6e05cc03e82eb05da02e4abc969d0b0a509431d8789261e19f225ec0190036005c02380710eb63ed415d82c1097a3a2c0bf86b700f6044c929915e897b0b047f0943d02e619eca1687ab218a16b43c48439284a1caa17fc01b0032005c4af847302fb006c00b801912be3e541488cff0576511c023894d125200dc038888d17c2223c40286b10eb6498c35c86c10d96425c4ad82ff1f6a05f43c583c106d2389c5af8d51245e457ca05929913910bfe00d80170032257c7ca829119fe0aec1b98a0d0eea3e72148c01b0032005c4ba8291165e257a148c291012e0bfc4bc8975111a222c23186b11ef249347f08e6886070e1c1c1819305d212f217fc975002e006c00c8291012e2234445847312be110418194d7189e0bfa181c2bb288e3e5400b801b00320c0c7da870d21c209d43d98ca3260925d6148809712ea25e44038c45260925d640282bb1f2a005c00d80190522025c1818fb524c60d847bc90210dae257c8ec8fe1205a3a2c30c88cb10d10a4600c801b002e122423689750522535c3f08c21100a1eb4242926300ea256c9bb8b37253e0262148cc210032006c00b8ff3139237944bb8f9512ea01c423682bb288e0f4c2448047129a00dc402875b090a1dec931802300ea4444406895b166e0a4494f86b90d96257c75795212d253fce38c8975002e01c400c801b08da12240238c21100a498c3ad8075090a256c59b8291253e1ac49704de58a6a37947afc8051841379615d871912ea005c0388019003611b424480470eb612143c492630fb601d43d687ab12b615e4424929f25c525d600b80710032006c23682bb008e25e46108805100e1d6c982875d0eea1dec4b1897724c601d45ee895b212e2254830928312ea13dc4e44ddd8fb21eb26bbc655216930c63f08ff286bb0bdc1ae496f8032005c7da90b102fe01e42228de48577010404b846d057518364a7859f18e21a9c17391a88b4318643608e730c9a13542b542bb92de25e43068cff1f2a010404b80190036005c4a68929006e223c358937b1f6a1684931848500ea0aec4ad89c3ab6a50f24b7c96f1b0e1684982496f808211b404b460d8082121404b846d0036006400b85a1004618343bf877912ee25bc4e18d8712f1270e7ca801b0032005c3ae8485012e11b41de894d125200dc931910b00ea256c4e1880f166e0a4494f86b10d96257c9708b1f1d5a272432590492cb12cde3f38d769387025c00d8019002e342c445895f0d6247647f0496f890a1d2c306c0970032006c00b804700e21d6c40288251a16222c931895f0d621b049268fe112b5168600c801b002e011c038877d096734843ad425185d60a7a020c5a10036006400b804104a2257c6c88963087612cc59b9097060633fc1ec888f2526118c72881ff0986302c44e45a1966e0bfe17f909684a32cdc128909689672cdc84b801700360064259825112bd12ce020804312ee005c00d8019060633fc59b90971f2a36444fc896f12c501067ca8fb5076e010214dc2c11fc101067da804105362cdc84b888b05ff1ae4931429b8032006c00b804700e2201414d8979100e4c143be875a85372cdc84b83610036005c00c825112be0a6c2318805166e425c7ca80190036005c02380710eb636243bc92630dae0b0417f89628537) (q (ReplayFast.packedGroup 6 0x256c47a93b1070e0b9466c8437123e249c6a888f91edd33660c781970dcd23d64ad8f8d11ea065466c48f581d6236446e8d5111ea3dba718c6db21962b1c5878489024a28dc4fd89b91ae635c44ad8e091d7e3e1c55089f915160edc1b0842d1c6221c2b88c09d1ff95c3e80e8c4d22ae1eaab86c15f16995c2e1dc8c46ae13042435b5707811a023c40a570583c21baaa99d01d1a9e171c0299532ae073e743ad4145957a2b8456f8ae3028a2b92b80c07b1af65112b7fc1a305f20e4c22d56fd901e4f3ab7dcaf715f21ed457d56ed95165bb45434eb99d72290ab7cc45311015bde56e8bdd15d55bd6535861314cd35364408d4d0c7d328e6518a80ade72ab42338a989f3f3e7c53656f181aa026ab4fd69f15293d6e7ad8a86addf147c59356ed94fa084453f49438b7a0acc489894301261b1ca0f56eb83f6226c26455838f02560ab74ca710f7a29bab73c50b0e915b960fd865b0e150aee15d8a4cadc729cc53081af14e14b265638ac52592361aa04c3dd2811076637381d90dc95b8622896df9132221ab6eccb307e14fe622c93f8970b00845c256db8a1201fab67c35910b54b4e41392d310655a7644a9595110e180c85e56598a0a14b432f855cac7303d41cd563181ea026ab0bc7f72a6957de6289594a537151c94d55b78bb21b5a7ddcfbb072956d626184c9063a0d6aacbc5d5039e005aa85d14d0ba61eb2076c137027202f407654e39032206c00b54dba3a23cfaa6bc9af070e3a541c58367084a433aa67c71104b50bfe84c91df05fd529603a8ae4866f028c19b44ef837a13bc5a5548b8f5a174c3d7545d8f5a1ec42d38582a88f074400b542d8bca101aa12c46324e5504e2058405039212129fccd7b10fd4fce6ce8cc6a78303dc04d539986c2565a9cac6bf2c2d2d8e77e8b63013544d630990ef0c5e476c07180db22694cf6164840aa61f481407f924f0c83143432053059c122a6a971c89b299d491e288924684a308dc1289394a5c314b42818556865b005c131924110460cb270bc7430e820924700c51300fd37fe4038a56996b0bec1264bf5996a2bb209dc5e1081e02740218097027643145fa4d59a2ce26c25fac7b31bfe35645fa966b160e52f470b93049ab31ecc6ff966b01ae2fd45658b071e4608847004bb990e22bd22f0c3d929c603c497092e329c6035c04e8043012e04ec862851d0f66138c5dc87530f62178479f9399058e2c922f0c2210bc236749878d5902514c860e791b2a61f36742f08d59143e278c4d08ad7159e3d3454a4d598c6643bc6ac52e3a9c603c404e8043012e04ec862851d07b24b8c1ca4d599ab22bb2982d50b15b54b8e17d82391006026c2d384e4a5c30e5411c809aa527097c10f527788fe10128e9c8211046005a8afd1e30646367e23f80168bc32c4c5658b0715b657cc791413b80f601e422780fb251a200a04bc5e124ee025c8698b32812f0f64228839717b622641ec85e108a2027407d80f102762f14435839505f654dc8af90ab012e02a433e4097812e05fc0508d9ea2bf4e6473491708bc32f6c8e9877f00ae1de444c889708a202741ec874f072e1d341ca948b020a08e48af86830d02169c62a95371c06174471d807f13da17828e9c899112e114404e83d9072e559c1ca810505f608e48af86830d02169ca9b8e030ba238ec03f85810bc3005c99085e0a2bf39a4447846317a611cc98d501b8786296265ac75f15e102761ec809f0b5a169c2d59413013a11441ca90c30472026c6d884e500ae14c43a69151002e4d9444c81f32036130a326c807161d027604f85ad2826343c2d383d90f660274207843b196a097c11c83990c9a436e3be8357053932d604e843b081e027c2d68d0f0b4e0f6404d8db122be03fc1c98057196a1df486d4cb58f6619369cc8871138228fc5018b11160e2bd45749383223232d204ec09f0b5a169c1ec8397072a03e411c809b09ca1d34326409b81360272326c09f0b5a343c1ec90c30b4e36c431d8397072a139402b91510a62005c8e981a70a3e088406b84890f66099c33186db0eb23cfc151832f0c9a296c579928395ce47a608986b68c9b47a4941864d13ce288c5708ae9157a293c5728add19ea1cdc1e191c3107a1a5c5f5853b1aa204e447881e88c9b193441a915315e119364448df727e61932941c88d17c248f4407883d01624a0c570807515d94a0e398886310ca1c4493189e7149e024c1e1890904b60e92931c0751b82194291ec9b9146e2c0c57889fb196a2b928f4d5f52bed474ea2e8662813f0f64728924f2949027604f809d002d46a64f38a23134a2ba454b8ae51e9a2b728c3c6c11c1145fe437922715d1457e99c913d8b5a190a869c07b217a532285ac2552275425e40b87dd10b640b62d187aa9fef05b43414ff38fba180c42b4fe1a47611fc2624fd583f6196c6c64fb595b21a445794f9d903e207400b4f958e0e1c1430286609d2f1b0457a4de59fa24fe458f4dcf9132114c2614cb59ae2186436080750d6e256c65a8b1e9aab1d9c58f88d7169625cc3e8881510de33fe2cb8d3e9947293c5348abd159a35545704bd595a61d7c56b4b37ac7258c2175c2eb06b527861b48a969393040403f49c39c12191c75649798cb6014c7fb4265843209924bbc1f10e0525d611380091d2a0e0c0c98e9692df06f47a78963899a) (ReplayFast.packedGroup 6 0x384c44655018f96108c117909d167135be2388d6ea9cb203ca61c46f1119079601881e4a8d31afc01886e6a7eb064c31b496992d243ba9f4c36701be0e1a76ec86310ce3b729ebc90904b513be7a287310e5e089c27753c9a18a385a993c1b503764c9a9dfc09d21514e3e1b488ad037a34147e89656a713195c953c63f1ee603ca8f1caff0bd62c426c5c3b92d25261e01d955a87a30f444c34bdf9e1a2f7a07ac86b01e9000e0018d8a9e4b21ac79251d186e657c269dc75f1a750c7e1b0950082ff0c7cb0a40f9902e38fa04dc0f9013505be0b7809a82d305a404d417582ea026a077c0ef013503ce079809a81e303c404d417b82f6026a068c0d1013502ee05d809a803f007c0bf4181803e060208fc01f023d007600e817ea2d729dc6918acaa09f293452890ff14b940665358ff78d22299a7f2ca5d14ee46c45654fcb8c26413a77ec6130d1e16543174e4f8d8638d608b8cca9bbf566456d41a18342066499e4d3d81ae43ba441c1f911052d3657f8ab903c6297258cc241043d153e2368aaa86531324a7284c281eb03d49cd40f788c6130a07ac8b9254e2aa200cc0f70032569407a817195464b3c70440f581ea0064ad290c50f6605c454d8871194e103cb608a9482e303d43f087d90fca1f8c0b883c307820ef42a78a7322d60ca22a7c0f50fb2006423987b310e232847048be1081e153c58c8b4d272a00ec01e9004969b2abc52985e114d92c6650b8a070bc2282a2a7c999131217844c641718f661f843ec801910de21c420780f5218a0da42398e09165e1d447568be11c4e00ecb60897d0a9e26b4515817115a1153e65389a1143e4e5207bc7e10032569458c40f58fc20064ad28b192b4a00643d9938f0a9e56943ec8019218a060c3d980f5024a03f469e80f704ce2d348818fca969b26545098aa1154629e45498a970ed61ae4481887119c6203c213842d0d3e580a07bd021264a4fa455089d715261ae44818489180a20344078031130503d6ad287d9003243140c187b301ea40849ee89951426275c53c8871085a21bc5a78bd723861a7c5a640f58fca153c00c95a50fc61f848b580f50476097c3a3821f0a221e9c33193f481eb56942a780f50032431404d80f70c863f9431f4d2d8d3631a22a7c7e100321ecc2a78a8f150a329c53f454f80321f84ad2854f16332a949608e088a9f1f8400c87b32b4a51a2194c3af2cce0f4c1eb8ab524a62962162c597106505c66a8940a824705c404d40d5aa5a58c41cb40198fb21f94ad290c50fc6035419482c50afe1e9c3d18b190032098c010801d043e048c120823b0e764d0c3ad93250c22147c29997150ca21ac43408a310332044c696865b0e06153c0a74d2da68e28345224b19858a1f948e842c581aa0b149eb8f3f00310b1616295d88653035486293d706523fdc3b9d71300310ca63f293d7218a4f8482080d5004247443d387a30032098c19494032032550c3ad873b043d0ca639f821e81ab569486280d527c203d404d817101ee589434040f58b02142ca6140d58fca569486280d501363bf42c08ddf0d621a0c1948823033a066407a89ed27921d6a07ad5a50fca1604aec91e30fc21f643f1851f01ea390c18c87b316321d3492993bf1efe4e2456d474d9c124c6a07ac4df2b4a1f942c095d923c61d3418c8ebd1c123874696931a81ab1f949eb90c502e21a0434187a30fc21f64ad287e30f665c648b5873b0d6205c43b980f52c7259c406a4773a6564d0c727861110e2331c2078e3503ee1dcab8cc1710d021b4400b86b12e3203d406a812103ee0694b38c40f0da21ac44389670ae335c543ad82611d7a4d0c99284e70c22332c08483c501a95c5628f9714ae2f2ba47bf8adaae2b393c7bf955cae274904aec55e384424222ad2d5a5218a05cc34186b12bc559c657481090242332c92e8adaacb3525400b56538eda299aaf1c7a719ba1032abec61117b148f628295e2890707ec32d870280470d845458451220a0d845458451072a088461d80d710ca2bec2418ad720e61a1c57888850f660bec01187311606090449687f52afa0da45504023961e008c5818767012e29ca011c75d161e09041238bc514e603ec07a877100aa008cb2c8ac689072bec1b08a8b08a230ec08094b11612594c3ae848315e21ad44458811247a2f1470b4483a96221ac5878885178a120ab29c3611516114461d8101072a088443288850f662f143988b02a0e7219c3184f6f8d6a41aa6b3c86310de189c39748f98db6432a47ac451012e21fa292c8f50cb22b5c6b6811525ba1aec7b781092ca614d436d8489024a28dc4fd89b9219638247bf8aa120e62a2c1b095490b6a1a1c34c8af111f20f7c02988912886359c29281d503ca053447888f301ae59c46d686331d2a13f2a21ca3713f6260ca21489188f2389c44848f995162a8422092dd15ae28dc4fd89b914e63a0c06b88f9110a1ecca588bc525993a0e1c386331fea09ba2dacf7f19821b9c3728ff503ca16d474188f0a0e71104587804307b642345398c3b044203eca588bfd16121ecc5e290731605594e36d88f50cb22c4456b8489219638c2a72c31d24bd3dbe58783c1076e29cc0218a8a9c63256cb2948f58db619746138e310db6432c3128b0f09122a844fc8a8b076e0d84a7288f491f307d48c148f5961e2a2c0928a3713f6))))) (q (q (q (ReplayFast.packedGroup 6 0x39d4ba940b981161224baa8dd50f6621ac7ce84ed0172561426d948f17ce005c2d8973905860794ac99735087617ecb94922910b65d2c2548cd497cf37547ce87b3011613b4646886b017256141a7885b0bba271226dc7b31baa022c27684da81731ecc6ea808b09da02e433ad48f09b75ce46138c8c81731ecc6ea808b09da3e7405c847d002e5ce40f297350bf65d34b9440b98f66375404584ed091202e41afd5932e720b0e1db8c8d2eaa5cfc4818dc51ae235cc4ad895f1d1e5d0c46185c3160235d43e98f8681731ecc6ea808b09da3e7421d84052e7202e405281e52e6a48a42fd8ebf19a902e600b86d70585022e6ea87b31f5a022c05c84db0d620d7c7ce801720ce5cfcb9c435f8cea28cc26d886b0eba37543bd877d2dd25cc404583c520e25d5441381a7271611cca47878f2b260d7c2178c568ceb136c435875d1baa1dec3be96e92e62022c1e290712eaa1ef433a81a717ce315eba186c92e712f9e6f795930f1e523c239836908423e823c7c179166119d626d86b11baa3eb404587b301723e74ba0801689b721ac3ae8dd50ef61df4b7497311f5a022c1e287b3017241c4baa888b111e382423d948f09b61f143de88112b36060c6f7959308762cc420281790872005c592817b26e201fc2fb936e89b721ac3ae8dd50efa5ba4b98877b1f5a223c23d888b078a209c4fb8a3309b6005c2d88c5689b7022c6ea877d1c12523c838817916622f9c1af408baeae3eb49af8017034e21acac28dd50efa5ba4b98877b2e6a5d54413895b11163824a4784db2e8602140458beb0b8639ec408972f136a2c043e98d45118a5cdc4fc959306be0d844ba886d1da23c1226dc05b0d2e21cc0c486750ce6136c2df878f0ad627dc7a957579f5a4d7c00b81a710d65614838875d1baa1df4b7497310ef65cd4baa86b50d8a323444d81f3078a5d0c6f786972b2621cc207818f0326130c1ed8c3f2e5d0f1687a847906d22234a47881307895d4ebaa8b4f2ea54d7e2d8886b2b0a5d549af895b111e11ecba1869710e6062433986192e714d7e43595850d825ce2838c463111e5d5c3de90711baa3eb49af847f002e5d5c7ce8463111e1ef435887b301725d0695f90678bfa419c2e79740aeaf1d746ea877d2dd221acb98877b26be118cbab888d104e28cc1e2938aaeaf35c4b9c43c596025cd487a825928720c24433836104fa08843969593009610ecb9783db13f20e741e29736a6bf118c6ea877d2dd221acb988fad104e523c9af89f714665d5c7318259245d5d5e0d38486a6bf523cbaa836908c6121c0d38fa117c243d4210935e9f5b21ac6ea877d2e625d5441383011f5a118c23e8be1291e0da43a8974300b610847d0938a9f5b3eb4b9c548f953e1ef454e538b93ee48ba7d6c86b1baa1df4b98834f06021decb9a96e92eaa1ecc0f28d712716180c7d697430d92375444d834f1c12222c73d88112e5e2a7c0fd948e9f5b37540f2889b030637bc03f9593089a5cb426283db03aa5cbc0898facaeab1f443e18b00aea7256cba157519f3a02543ad574f81d6229aba6c4a910b55d2e6ea83570f664ba4646868b0d6a35cc4ad86e700625d0aba3c86b0f66375427695e90c0a5cd430185dd11362c043e18a2f1362467c42c96e900b20d543b8807f03065a6c49797472e6e13fc025972f0cae5b44ba4c1cf20b95d1e58087c303065ce46ea86052e6a21acb9880590c0607cc0d3889b0c225d24b9790dd2b2626dc1b090f52e8543761ed924f01f6437426144ed91363e742769746ae935ce43088b010f861f1451789b113e65764638957d225a5d0c7098d96ae8f3e7400b834f10b1404e1b59012ae8b08e486d573d9f3a216a75fc35710b50796b9f8c8d1ae63afc0f28e752e893236b9e8af683cb21acb9f886d2b22167c9cb888b0a6a1a84ba28beb10222fb429189b51602194c3e98765116e177c29e88f70256139c39681e526ca3234ac9574592b6223c23d9743a6be2c043e9959ca6bf1f143de959aa0cf226c2fe935f0d9e419c2b89732ae7f1ae4b9f5741913616bc8339733a5c601fab98d7332e625ba2b9fd2bf2e7b1ef457c573b8cb645a2896c6cb22595ce657187bd15c15cde56a87bd15a55cd656287bd15855cce53b9731878257a2ac9d593150d5cbe52b87bd14a95cb644d924f098613040fc972b86aa01fab94c77b0bf6215ab93c6b51c113e6e31d85472615284637286e70b3228427bbc6190b423ddc0058f9a81bb0374066572598e245941178736917b01a42cf859709de3bdc45e572389ee1d94431873318ce08b411782271db222ec638859f0b3218dc2a280e5009907a601881e8ae4329e45518ed3275d5c7e1db83610ea15c763be8357233e216c44d8fc0ae3711b49bd57198d8e11c4447571583f6226c4a6571395460ef45488aa3076e0f0c9ef8a790086291a872c72521c94346658862f1e6a4342b49c5ed1079086610c824aaadf1afcab74d1d8d0e3472b38ca97268e1adab33c2271dba42427b5c0e71ed5595e2e283091aa11d863b087cb04563c8ab1cc5770175023e30986730ce25aec0b1808f0ad501061ab86050f0e38bc4308be925c607e42ec8f0b098a0cac020562597e21facb0ac453110d580e5c3844f281157c63b28e0aabb31a94b635599906a20e43b585eca8531a8ca148cc0aab7477c3958c71014e) (ReplayFast.packedGroup 6 0x2c12487c41d10e60654881859f005216ec1b19095212222dc46488ef11be244c7d693cb0d22586223ac0b5083a351c1db8b0e816b16ec20e8363220621cc70890f90b3e02d431284750d2e243c6a3838900522d2c45b88c911be244c7d683cf13fe2b9c8858fd100e9243e23a841d104e384487c88732206167c2dd8697005623244898f9b0cda24041b188690cd2244223ac0b50c4a107443991030b3e43e42dd8373125211d4015890f04ce0f348108e231e7b1b6c7d2490f925211d488187c7083a21cc87c8e11121d24a61f48373104e440c3d987c7083a21cc05a86250b3e43e470885bb06c626f45798b0525d624a43bc87431e7a08847c08389032a22dc4648fa511be244c36d8fad024a198a05ac5bb274226f44138ad92816238447491dd1f6a1074439910306c619a49e980b507114e867da882722061f1c87c841d1c2221cc23a8669121f4f4c0c593a11f360824796890ea7a700ac88187c7083a21cc2cf90f91c2216ec1b188b71192499c4778901122621a41198f9b019608249e95619a3ba1074439910306c618a406f886902ca06ccb0c4475883a21cc881859f21f238442dd83631a8e0e241e78029032a22dc46488ef11be244c7d680b58c52037c434961908ea11dc05a967eac334ff4603961901693ed620e882710e6440c2cf90f91c2216ec1b1866521fe1a5c7da89a113c622dc46488c511be244c3348bb51a8e0e241e78fac976b107443986972206167c2dd83632cea2ed2b4dcffb27f93e6e20e836307e64e841868ffa976b499c4344b9795ae1f1c56941618b76107488188730d2e0584b4d458fa20618943e2841d18ea21cc2cf86db0b760d8c5da8b97070a388c8f08fa501ae5a6c2738ec50c7e23fc32b8161000e00e44e5858f046505862cf85bb083a0d8c0b0967510d1058638a87c502c11bbe3778f9a964727fc4de8b22aeaf1a4456957558f06467ab86c9bd13fe16ec9fe8c07055e0574b8641619d8a1e540b056758cda3b4410493a082c305841fb526785ce499c4885619811a05929d7cc5d08ce301c0c58b2b0b3e0d8c15588690db619b435351d5846624443e389fb2c322b922ddca3b083a0d8c2dd80d7275d3e9e3e3883c996f1df48cf45bb80be016c041808500ba020465b959b0b76287c881863f0c86139c1db8b971f221ca4515865520ed3e467478f7d8d72288a79ec0d72cea0e2265bd1030f660edc2dd8a1f172e475411084e70a221d0c3ae90768b7733dc51d85bb0c22288a2ddc5bb14160d8c20e869122061ecc4348c2b01be0e241108723145e1de465b874498570d8c43491030106020402d8c2b11da243c0b280b5274130ae1b1886900ba107447f8911076e351a488c7231f4d16ee34891030106020402d841d06c60f34239838527fa301c06f862902ca21a447789110169163e1e5841d06c60e1406b8f91210a27f463c826706e63df44f189f30b7627bc01f858f1856277a2ddc6db2041163e3b8854089a3134479e44dd89a619c47bf858f09ba16eaba9cceb002d4cc69988ef10d055d366b48bc4ae97089c399517d8e2245f2a27c9010465249e116876d079a249c73d82e121b255ca493c8c9118a249c45f944f086d50062bc87e728015d1e0c7819302715d0e5358a830cd22a62ba0c2f9034601fab9fca59156a5484572573995de1a4456a5737872258c48628742ae6b17fc287856097172e2c566550baa7e1f844f287412a161ebab97c23f00fd5ba631f863b01fa2ccc6e955a381e618faac9c1f31fc1561e3d687af0ba6160aac2c0a501421b62a9ec63b09ce382a088c111021a2c8a985c0a52615523e6fa8650a71717543ad476f8ede0ce43e7838ea6df2bc44038aeea6bf10748f353519af22cba937c8170f5945de2788732a26b58c4b78507b96ca525434086830ba2005a5b2c17916c940962169025213941c6228832907293ba62378ee8a0cf5c646a88e1320e9415671b84089f5b03ac004953c979f2f3c7a9cbc5020211648bb4bcf9f5a3d4c5e74fad8c863d4e28994449d7f2ff4b608bc49cf71f2c59c4e6f9502450403a4dd594f6561c52f8a81148a044c6e2880514f64504507899113a6254c91683ab10ca219c1b6825506262f646b88651163e354428f81bd0eb61334290875d14fa1dec3bb8a8b150e0cf4397911522c937168a0888c991b091414f4c5796220a2c5864c258d2e23125f3c32b26a12d260f98016947b1a4489a49c794a20394567478f969e230a359d07b0e5d19d6348896889b711c45a443ed88e2568a063c6b30d1621cc17486190c9e33643738e6f10d219cc0d580c718e20fb493741e591360d5c302905481731a5c715408b90d657a404589c7077a28f44e8808b147a5d545f080b90102020cba140b9811628f44e383bd237e5d5404589c7017230945a588f3147a22341de81e5011a0c4c18491cd0936079c089973883cb022c4e38a3d17c25d54ba18d6f2e7102e604589c718365ce2045c08b03ca3232045c08b017207cc6ea889b100a2cbc445948f0d620f16383835f83e6226c42386031fc1022e05c81a7011621ac6ea88270f660794646889b233e215c42c96e92e621814ba3860306aa5cd43de876500fe27dc51983c5245e118c239948f24762daa0f2c6db017221ac0f295850cea122423f878f06bd0b0e23f8179080d079635a868b1ae6)) (q (ReplayFast.packedGroup 6 0xb9c01585bb06c622dc93388ef10d2059423b846713b6309406580092d11059620e887305ba4ff460382090cda032a0b0c00522061074439859f05ba0b9c01580b50b760d8c4ff8ab708ce4ff460382090316232445b8c7112ce25540b088690cda3b640658267275d058617387230f2a1f52061c6571441001605a800513fe030c16e802b0b761074881887305ce167c0b2847327fa08240d98267045a458c3ca82dd0056440c20e88730b3e0b9c2dd8c7106c60dcc0b0886920423b6479e41b3a2061074439859f05ba0b9c01585bb118a27fc1b19267176a032c4344165816a2c3c20e886b06c60dcc1f481830d42062c7118afd07e60ebc44d81fb08c64f8a002c41d10e600141db8e22800b440c20e88730b3e0b74173802b0b760d8c45b88c5119223bc47f891306fe0aac133926710d2001461280cb001208241f883f708ee0592065c2dd22060b9c20e88730b3e16ec01588c91226231447f88b711de0d8c1198c752796032c0b2808d03665a6a002c005010e001c4f78233175231d4b52437f85ba00ac881841d10e6167c17385bb116e23bc638837f01860d8c1b986db113607ec23a92670b1e21a4735894d08c64ff46038209019619b47d28165010e3b621bfc41d05ba02d41b1837313f619a461283cb15f6187c8ee858f06fe4ec230fc0b506e6440c20e88730b3e0b74173802b0b760d8c7d2819527610f2e05a866907d20dcc9ee9103083a21cc2cf82dd05ce00ac2dd83631c5a231463888ff0796089c8ea43cb8f66088458187790e85030e16e802b016a16ec20e836301862c3c4fd8a590cd2440c4398c25079e28e470d908505ce167c45b88c510323e92061c41d0796187c1558267018624a45d489ef184924a620e886b10e6358431282ab04ce440c2cf82dd05ce00ac2dd836314a22bac1e78e1b210a22dc4628819903223bc47f8c751251030e1e582ab22061ecc16e82210efa1d0c06149298466446cb4440c38cca187c20e83cb10e6440c16e808b0f16030c95e872d12521a6c6018a529253107452683cf210a2062061c3cb2206022c3c586650c3e0aac133841d10e6167c16e82e7005616ec1b18625076e0e1471188b71192499c46f891310d23eb40618819a2061074439859f05ba0b9c01580b50b760d8c1e78e1b116e23247d2916311de244c11393cb2236059230fc3cb22061074439859f05ba00ac2dd83631cc22bf43328e2d0c3e499c43482dd0056440c20e88730b3e0b9c2dd88b711de0dcc1f48d7f019605949938e088c3f0dcc13390208797377452d861f07962294573461f9bba296c1da8ddd14b610741b1838501ca421470d89ff1252206436d82dd005616ec6bf847327fa082416c861f10ee3a844628fa511fe22b433682330e1e21a2750c41d06c616ec16e88191252377452d8e1b210a0e140728ad91afe11cc9fe820905b2187c43b80d70b161a5475088ed21e20592750c9ff005623fc456823309961c64906461f94ea0d5c4ff889b04421ecc8cf81e500ae0a7c5ab81a70c3e1f443a18b048c3f00ac45b88c524ce23bc45688690c3e05926eec6db083a21cc23a83b713fb388c2c7c3630b760b74015841d10e6440c2cf926710d20b9c46489130db60e143148fa5184a19b400389e30b1e4f2a23ac2dd22060b9c20e88730b3e00ac05a85bb06c6533423983cd180e0e1471191631f0218a423a49298db60b7401580b50b7610741b18929220621cc2cf82e713fa533423983cd1c463e848b149fd93fa1df45214c2585ba440c173841d10e6167c01585bb176a30924fec41d06c628e46ee492992521df453a492985ba08b43ba8b049033226c2fe88190db627f44ff85b101460b7401580b50b76107488188730f66167c173892915e61a5c750970d1616458ca71822d10ba0d5c53a49fd8b620b7401580b50b76107488188730b3e0b9c49489fd0c4a37744e58a5102c21a5c8b188c5045a2ed26eec2dd22060b9c20e88730b3e00ac2dd8363079e386c7d284731f3127f616e910305ce1074439859f005616ec4358363209e0f3c51c8e1b13c62b3c7508f9892531ecc3ba88c1011520662fe889b0db60b7411089fd22061ecc42b88190bb2022c494957905ba440c173841d10e6167c01585bb10d60d8c82783cf147211cc70d8fb71f4927f652d89fd26be2b624feca5b0bfa028c44d82dd04420ed46ee8929160a27f453a83571f3a217a6eeca5b0d621b3c5798cf915cd24a62fe889b1252233c3a283550a265cca494d2e30fdd243e40b8ddc908305340a8865b00b10e260fd838888eb19b47d243898bfa233c42f890710810b762dd80b5083a21cc881859f06c60e24014890f0e32065423a916305ba24a27c0d10306c624a643484730f2a4ff223ac36308e63f4a16ec90f06c610741c48873032a440c2cf87b308ea035c6a385bb0c52030c49482dd1fa60fdc0d9866d02ca23b447488dd129e03ac3538125079e0f2c36d8ad914ea1df47c08bf30cc524a60618629032a167c01488b711be3e6a487c363083a0e2443981950052351c4878629018624a47cdc3b501d524a620e88732206167c2dd836311b2237c47488b705ba3f4c1fb84770cda0592487c363083a0e2443981952206167c0148d470b7621a448783cf01b227fc58290d928c9243e1b1910301161e2c20e83891a8e0dcc4878911a6aa) (q (ReplayFast.packedGroup 6 0xf7c0fd84bf29c20d2c6078a1f1b6e304c513918316ca01fc00b86cf29b1304e4b38a2f0d2241fc30991af18da18bc2b187b31466139c3d5874b0e81303e32b925d180f03f49304bf988da285c1298a0b176a0f7c8324bb5827602ac0568a07026e044c5114a2191322fea4fec6b91d1d04ee09d83bd142d259e3af8bf8827704ec1db8a0e827704ec1e18a06827704ec515837f142611cc5ee8a2286ff094c505804314360214041808100be016c02e8d9113f2566c1bf8a1e8277094c50583b707860ef45078a07142e07ec09d835711365c5439188cb88c6493c3018837986e1c1a09dc2531416010c50d8a370ed60214041808100be016c02e8837100e28cc7bc813b147e3ff45fc959a906f094c505804314361dac67647d591360d5c4468463181e5cb426081f3081e538c438808b07331e0c5f8437f8eca518213bc5030c75094e02e808500be020c02d808104a656741bf822104ee566c3868a3b073228dc3da8b3887330e6451f827714760dfc110805d00be0204041808500b6566c3b38f4b07a6311450b439980ba017c0408083010a016c13b959b14761d9c1bf822104a646e4ace427794760f0413b8a1b0ee20dfc1108f4a84ef0dfc11080af01560e643ea8a3b14460f0413b8255243220147ce888b165e454c3588a132252289a3eaca3b146e1ddc1e088ca87330174042805f0106016c04082532b3a02bc0588399146e28ec3b6880710750e66511852d0a5e147c12995830b0a0e647bf8a1f20824e5a1ccc6b10d8219f4513437f80ba021402f808300b60204129959d0732283c51d87d5147e3424517805d010a017c041805b0102094cace8a3b0732283c3ea8a3f106e28dc3ba8b871d3a1d1c3d989670ee2286c2888a1f0b76284c438886f081e1a441bf8a2692cf139c3d9805d010a017c041805b0102094cace8a3b0732283c1e687d5147e20dc51b80af015609f412a8967143614449148a1f0b76284c4378b2b10e2285c2078691144e0b0c0b992f12661259e05580b10a8920de05780b10eda28823eac399141e28ec1e6805d010a017c041805b0102094cace80af01621f543ae8967146e41643bb907709ce1d243d98807106d1f563ea8a3712cf0f3402e808500be020c02d80811fd6566c11687671e951f561e6876d119641621ccca3b00ba017c0408083010a016c5da959b04a61f5451f83992b3a31d4207839501ae0ebc4b389fc976b1f5451f839901ae0174042805f0106016c04082532b3a02ac0568bb5231e0ebc4658a37170e04e407d8a06976b02bc058875d0eea28dc510c7b71079259e05580ad075e0f6c60947d58faa0e6406b80ab015a04e45038967072a0f6c4fecba9142d259e20784512a82285a3eac3af07a60e542288a168ec71d243a184e70eba1ddc83b43998732281c1eb8763147e448c1cd8a17081e55023b1c25300ba021402f808300b60204ace839b081e21c470887b30ec6022a1ccc399142e0f4c85f954087330f6c1cc47639d3a28da129c0af0156259c3b18a3f04a628845da8a3b14460f047a58221180e09f412a875b0a3e02ac05885431c32286c513852f0a5a30a44fe8c25143e1f547bf86b9145530a69948c910736375c2bc9097081e32744384c25815602b406b80f1182704e450347d5843e0afc3ea4c07815e02c44028817107628da601c3db03f633ca5fcc0af01623e9a5daca3b1442259c12980ab015a1db43b38771146e28bc50d87d92b0654d49298a23140e0f5c45a48cb815e02c43b688cb04422fe43a14a21942e2ed451d4253941e300c51b805d00be0204041808500b6094cacd822d1441094e6018a3704a6259c05780b10e8628ec3d9876d1079300e1298c031dfe28ba601ca0f04ce1c6451d8767079a58da129ca0f04ce08844f28c0704a60bec6014c0784ce27945078967180e304c4ee8a369827283c1108a20980f088439f8c03a4de28dc510ca3b079a232e3b68f4a8ec71d8c51789670fc2232c5fe953f0fc21d04a9285a52889232e13389670ec628bc3f087412a7e283ca8589e50f5a1ebc40b85a50cd2284c99a929e8ec728ec1e08a21146e1d8c38c8267015e02c441e8ced2c6e1ecc4654a2192ce099c51d8a21112e285c5dac3d3175302bc056846d0935288640b87db0f5a1eac42c8857195a0c642d1835908a6304a4b3c05d00be0204041808500b6259cacd875d04ce02bc0588a3b14460f045108a1b0ef628dc676883d2c6e1ecc3e38a3f11972214056840f08a2232c50b4a218782017402f80810106021402d959b04ce02ac05896370a8a139c27b8a1f0c8627f605680d701fe381450349678eba1dd43bb8a3b14360f0451b80af015602c47a585450442139c5fc8748929b223444581bb1252253458f8a2722a6288a4a6c9eb22a6279a494c6c90d8a2b7240cc499067d1d563aa821e866720d46b283328fab536c92047959e521b9a391c3db2dd519b6163847d0809187e32b863a8b1f0f6460640198032345223ac4750d2e1a54464447590e621bc21587d111910fde1a8807e87972f9403f437f82e641ea0d9c67d0af2027a0b2d3e10fdd000e01588c912ce31c41118ed901be21a4001826e82c3118c61440cb8caa45a2002c0cb02c21074002887306e6494473682ab08ea27f2065c41d000a21cc13380cb2602388a065c00522061074439859f05ba) (ReplayFast.packedGroup 6 0x27bc4f385410a86194432984e70bce219c30c86b113d6091432b89cb05ba274c32180d7236204d44e783af1a1e06cc4f991f713ed0b760208a1f140627fc50d8039010e00ec4bd90f9079e386c4fe8136848b18ec4f1413193f6286c4ed89df048a28ac4f7889b13fe27cc3b289e3007200ec01f89e70a86150432985dd09ce1ac4321905d0e0e035c4e581d5026109164ef8039007e1dd474e874109ce09147ce8a3f05ba177429f42dd93c61dd43a0850b1d3a245450d89db05ba215c42d8a3306ae12e403f80d5049509164ef89e30eea1d042858e9d122a286c4ed82dd147e09144e989d71c2d09161108a1b13b6278c51f8a17139e091403f89d783d628ea16ec9e31d3a088448a8a1f1406286c4ed924f2476274c16e89d6947f088411d8241139e285c4e94a3ba78228de0b481a4942f285c4ff4a3393fe08843ba957f048a274c4e78a17879a285a517c897122a585250fca1f13de28ae4b389e6944f1dac63f4a1f943e286c62789da943f27fc50f8a270782273a513c9ff144e0edc4e94a2793c6286c4ed8451013a221250fca1f12be274a511c9f313fe1d9c7904a1f807200ec50f89cb1446035c09a4a239436276c01e803b07520eac1b484631876448c4eb912707b210e250fca1b13b6114490289e2943727fc01e803b08da473250bc9ff007a00e43b8827a94270d5c3be962493c759bc4f14a0f848e580a505d583140f55fc92949fd916e410a45ac9ff0ed622d24b3c03b007e1ae432948b58a6a3a4a3b1c37d10e51ca6020868b1bc621cc338867305d2164c0c49162896b0dac8ca44a78082332c08a957d111e256c1d08f0e86ff048cb784253952a2a9487f8a9882773f0c54240b185920b040ba816b0aee01fa056c0a1282502ae3ed889710fe205c3ed87ab112e2dc4229408583de3efc6c640839d2e2ba2040c4b505460a9412f922280bf2604ad687ac80bb1f1c57b405b8d4639da013c041004e405402840419476309402e805f0102020c042805b0156566c056875f146e1d9450d82531416010451f8967142e02be1ab889b1c5e07944028f9d0f6607cc609404180ba017c0408083010a016c055959b015a1d7c51b917b00ba017c0408083010a016c055959b015a1d7c51b889504a6282c3b28a1b0082285c253825502763162056c4a704a6282c12a813b015a28dc4b38a1706ae02c40578463074a0eac1b08a0f0876288c4fe811314561c8c50340af84a6282c0568a37094e095409d80af0efa097c1308967142e0d5c0588729074a22341b088052162283c21d8c0b02720dfc6d547298e5202c209cc89b098a217c0f98a268163129c12a813b17f102be0568a37102e094c505877d094e095409d8a2312ce3abc4fe8a17142628ac1ab889b1fe648eca2f8762815b017402f80810106021402d80ab2b3602bc058883d0f6a1f1c5198a3f12ce285c7bc8c2481572d5c51b80ab14361dac1298a0b02721de469390768157094c50581391ffa283c09d80ab015a345450f8a2f04a6282c09c8ffd141e0d8425382550276288c4fe8a2b07520424614413996ae28dc25382550276094c5058139141e0d84615876b14360ea40848a2313fa22d45158a0718533f546144c2b8f662d5c51b80af016220f209cc7b31856285c5ab8a3704a6282c05780b1107a04e43b58a070086286a09ccb57146e04ec1298a0b015e02ac05680b1107a1dac50d813901ae336a615c4a704aa04ec6158c599aba284a615c2531416091c09d80ab015a1de468795fb0b5a281c8c58c6e96af2d5c614c967142d2d5e612825314161e0c44d835717e22ea451f84a704aa04ec5ab87b30fde07e4438840f28c6131450784632559304e699887096af226c1298a0b06ae129c12a813b233e233c4308b5706be2fe67578a1297531fac2298ca4945f56345034a278bfa005a4b3c13b175123063218513217a0e6a2ddc357182512ce02983df03f63f54ba491b28083079402087f108a5129e2538a13096616ec50d4763916a281a2ddca23184e28ac2398075015a02bc09d849b142e223c1298a0b015602c44e18ead022a192c2a1875d0eca28bcab38c4f141e30ac51f44b3894e284c23984b317f2285a259c4a71426094c505877f08e6288c5978c27100a28ac7178a371b0e28cc7bc8a3f12ce28bc2dd9567141d129e1298a0b0ec6118c5fc8a1708fa11fc00b84a714361dfc29784b2894f118c5fc8a1708fa11fc00b82531416288c03a8a27118228dc2538c24918302bc058876b107a361c3d988c11465129e3be8f9d1136129a609c3df18b11d8e394813b015e02b45118c13146e126c03a8d87142e289c519944d0af21d8c69087aa9827288c3948c132452094c505877f027602bc05688b50936281c0228a169827304c612cf911455304e50d8253141602bc05580b117f2285c5108a3f1826281cb8a8a3712ce1dac41e8a2f0a8a1ecc2738d06982722d45114bf9827651225dac40716cb05bc03f48b5827602ac05688b48ec701ec04280830102017c02d805d218a1f9c3ee959b147e259c51b4729815a02c43948a2b1efa1baa394c46d142e04ec1298a0b010a020c040805f00b601745108a3f16ca103c21d8871141e1ecc1b0838304421d8cacd87c70e521cb451b81e520ed2d962368a1717f2226c51b82531416288451f8967145e36442038159176a)))) (q (q (ReplayFast.packedGroup 6 0x35444958c93227e18445e68cc10d72134c88984a709f9155e5668ad115b635c435c8252810f0d6c043444d9276149a1adc451243652c2043c007007e11441ed808715c62b544da951315f2184408b86b9187603ec91f84a71601021e0208007008600f40418c45007e114409284890a6a0d6c04388850f660e8c23c847b089a201c2ab8ad114da2b7c938957d066620cc4a385970bd9155e4038cbf24121b743fd8832889b2b9457d90cb15ae55f434c869d28850e8e6c392c686b70104003866510c6219cb4892dd0ea243d49048bd7100e361c7738acd11ae118c96a8615128a10141538c7a810f00fc62283db010e18c4b1f808995ae48245664083807e020c01c8089104e04942448ba3000e36747348d61111e256c23d835b15ea2ba456d8aff20d62f648e08c2d030e260a1adc041000e094c5688aeb135a19d2129c00712b635cc89c4089881e10ec2288d6110e62ba49c19226810700fc0218083089a48141ed825301120bcc6064083807e010c0418253011210ec1ad847d2555022673483db01121144129908d187603ec4428bc5111e10e4a5542539cd2001c0208e09111e222c4ad930515422a6454b8a9508f6203440388d722b625147bb4089913a382444784630982103c21d82528107196407f864124a500fe01e804303f6196c044803f074601f42ff85571136120c358958506b64a641ed80830876337425f47fb94d21db457241b380822f340d94557807e0e8c2ff96e48747196c9279205011207ec36d803d008614d48b4924f07b6020cabd83a3159a2b745728ae9162a2b821d1c007008236746b883a3179a55f42ab8a6b15ea2bc45768bf52852508c8e187c71aa2251c638866d8bda40ba2abc007179a35c436086b7094e04245838d3d02a10e8e56d8ad717162b3c5698d1b1116223c67a9739100a118c6c484bf058e0baa041d1a904fa04240a880d70106541c03a8ace81072f34abe8083153243bc5524083800e01046b883691c1243d436080831aa2502c578427d9d5a1adc54c40898cb607ec1d18dcb249e441461e92990db600f4021853504fa022400b85f90e0515064f0875089732ba46588ada8113493c0d382c3000e010425c8aa5152e26545308a951542470cabe94290eda235c58f894b0bda508c04444b98082001c33283db06d23ab487a84731d5e155c597427d8cb607ec1d18dcb249e441401e83db014246cc02481fb0cb6372c61e92990db6010c29a8041000e0f6c92784b9060219941b9827d0a820da47568eaf08e62cbc3a8855782122f8478f8151118e024c4e180fb11de244c434807f04260b547b2854387e20fe40c481b08a830104003830109122a9454b8a61152a2a846b8957d28521db446b894b0bda15044468d87100a2a7c2a184bf25da1ecc4378871107a065c19c94f08a870cbc18c87fa8a83118c4448ee3097d09f6704827d111d0e8e35886cf0da2005c01d83a301523de47048aa5087619b21d1c3db0d9e1b4400b803b0cb607ec8d980490d624a6401e80431c12222c447880504fa103c927843b10e239f48b887771bad09f623184b9097e2a5c5308a9515420cbc665876d074609f229fca670eda2b5a25cc47d080a091618c84be8367443c9154089a0622d2a01fc65b007d00f61e0803c810f035c61d403f83f6010c1ed889922d241c201ec04307b600f401f8a6f010e29dc1ca921b04423114a588a7302b629c2043c087007e00e404441318d6e0e7c03a4089808629bc5338125011204c467a886f14e6022c8a78f432cca2982098c007008229bc4358a67131a14d435286a30d3629b40fd865b22d229a47a18a732c6637cc438957d225a470c46b8b1f129645545a540898082001c533898d14d6406467a8674810f00f41ed839701e2035c021803f14de00f401c8a6707b60e541108439049a32d41798087168229c40ad8a730e4631145368a772e62329a043ca6b14ce021c8778a6d2dc229da043ca6714d65bd4759403f807a0f6c1ca83970482092407892530a0a1ddc2968c510aae051c2ad403d807200f4927804308a229dc207850f10e21ecc76b403d8086114453b840f14ce29bc43888732c661a6c536803b83f65cea01cc659261d001e4ff8a1b13b6001c01c824507820f0c4e78043139500e64f3803912ce27ba01cc00713c619545d9803f139e27fc01e803913e61d9c13e832f007627cc0038a1f1406286c4ed808b0f8e27ec3bd88171b3500ee01f89cf1446274c00389e3007652644e5403b807e273c4f98039007a27fc3b3827b04561b6c4f38041143e280c4f18625007200ec4bd8f3b026e04d44318619031a21bca198fa4807f001c4f186551436276c01c803b007e257c4e9804307b2272c0be89e70ca604dc09a86b103aa035c6e5813c800f27fc0988a1b13b6278c0d989d3013a273c1e0804113fe277c0988a1b13b6278c0d989d3013a273c3b880870f66287c5018089007a00e4003803b12f609ec13e82df0686246447e8235075221945bd8b4b10de065c43842dd83ea12fa043c087048b274c0d9c9ff076e257a043c9df116a27bc0988a1b13b6278c04e89cf00b2021c4e586571805021e02089ff0ed622d450d803d0072021c01d897b007e0f5c8d88d2304fa150c09b82df0bce06344fe413193be27fc50f8a031436276c4f18039007600fc09888b50ed6) (ReplayFast.packedGroup 6 0x25ec4d54f99adfe1d227c8c0fd0349334657b8cd114a93e1e0ed8c2897b722645ed4f81a4ea29ba7beca7d22062a4a7bbc7ed0e893d96114842d21113d5e11b835105393d4611c858e9e9f4644a4a4f4d8eba584c2ab4f4b8b363cfa7a2c2e51e7f065c4f14f3d96160edc5444f3b8f7e0c0a326c64d16153a6e5898c75160935a601080a1059a3cfc32190df0aea48e40d1923b08c10a5e1db838281530fa422384491ad202a41258779246a21ec91c94010e824cc4284817a81532a8c2238a8d1ad208ec53a8aa310d60a5cabc9377178a1fac0544d69a46a21ecabc429786c20dcc1338e6b04423a6c1b98aa304ce22144f292350fea1fdc43d8297049502a60548d68852f08fc14b840a9e730b0c4344f2990de40d4793c7c50f86259a735ce6b2a0629d2191c017012a0c8c58c4f21848242324b4c9a512d22b3278fc2bf00fd3c3e23180749e0b0454770c8ad13913b666a58a449da35ab456f4ec7916223ba759c69118d1336e33986711c12336a750c9cf12cd3a5e27b8b930e5e0b9c6524e9392f6259a747caab134a2ba46158a80896b0a6c03f44a782260efc1d54007800e12d2199c007094d01060038041066511d602084748007001c0208002964701045914e838082499a740c04122c539fe0208e7e924f010400389269cef001c02097229ce7001c020971a917b001c02088bc9cc3010494b4675800e010433a4111800e01040884e2980825c92711c00700823c7a508c00700822842709c0070082419a6f5c041000e43423c7c00700821e3a6f2c00700824e3a277c041000e13ba6eec041000e595a6ddc041000e5c2a4b4c007008225a26c5c00700823a0a6aac0070082556a4a1c0070082250a20ac04108293546020916492eb01044ba41d9800e076217fc04105fd34ce02080071bc9349e0038041272909be020800704dd348e020800729ad345600380411aa928f6003804114793416020800726f5168602080070b4133ce00380412d7d33b60038041219d1836020860c87a3001c02083d099b701049424cab8082001c7ab430380820c0a0d4c007008206a2652c041215d327600380412d01104e0038412992301040038d8a98e30104003960098b3001cb3b4c518082502a58dc0071635261e0208986988f01046dd47d780821f5a616c0412ae530ae02080072a4530a600380412171285602080071429255e0208956984b010489543c7800e01041e34c09800e32aa601c041000e3022053c0070082029a5fcc041000e50d25efc041000e48ba59fc041000e2cfa5d1c041000e311a5c5c00721b12d8e00380411c252d5e0208fec969701040038f4c9687010490a4b41808248aa58fc041000e3f2251fc00700823c12185c041061528ce00392d09457001c0208e72944b001c7684a23800e289250fc0412309286e003916c9433001c0208a18825f001c0974a178082001c850411d80820472504c0412071280e020908e93ff001c7a749fd800e3b624fdc0411dc127de0038f4493e701040038bde93df001c0208f2693db01040038f3893d7001c0208fd093cf001c0208a0893c701047d249df800e01047c34983800e260a4edc0071f45275e0038f5093a7001c0208e809167001c459400f800e003a458c007116106f600381bc855b010400382ac915b001c45649cf800e2d0a4e5c00700822c7a4e4c007008234124bdc041000e354246bc0070082235a463c0070082231a049c0070082024a45bc041116d232602088c880d7010403548c5808223124b7c0411695259e0208c709187010400388c292bf538c71f48e5955e1ae455548b58ac619c2320c7ef1c2d171621d927681eb03d44374557abce3b1c537452b811621ba1d1c9c924190bae0e595b685870da455140c980f207fa062c041000e0da45978e0908e63ab487a87510b8a3a0404980c9018a244c4348d7f07f20b6c7b24087814a4b64b62408381e20e5a01fc31905d500f6a4c8041000e020c01f803d00860f6c09284890a6a021c161852b27da534c6b883a321ea402c2ab8ad115b6482435c89030d421a7c4088e13130651022abc041000e43d46b88c932afa18445e6871511ae341449d88e511590e8ea6993ed10ce2f641d08ad107462bfa1d0c8670d722f741d0864e87470104003836d06d6219c6b8812506e62f3435283a308f20e846a88b1f0ca22364074896e87470104003836d10ce04941b9888d0746204c709877b11b2282c07489670c6514ae24485570c820da445a840f087621cc55242c3891214d4161840f249e10ec2bc852b0aae21ccb6486408a574e6c1b484731c120fcc35881590cfd0b0e244895f159a2b442ab86b9184e223c9cd8463058655aca1d840716c605ec295850113d9257e29a88b51c524fb4abe8d71179a184429a863309ce166c4af836927360b0c4bd89670eee56943a0497b860211e44ad8017111a1ac42bf88052951259e020800706da0dac6828b1f096a25bc27895ba92bf0104003957d1ae22f3430890f5192613446a888d7163e24ac49d84fd1e8a239608a8fb08b6b06342da48b5aa36190600380410ea243d43208adf15fe26b4abe942910e621bca1192908c83010400390f50ea239d46a88d05163e24ac4728641134a29a45748ca7116a185c7a781191bd522d631790ed09a2167427e46418082001c87a87511cea)) (q (ReplayFast.packedGroup 6 0x161e70492ec84331ddc5f987ef122a006492385111a1e2ecc32c962b0e8e1c5c9e0852d1b620864ba8858703a252e210cd2d90afa3af2043c1a30e2d00663bb8bb30cb24104288874704422fcc3d9853500321fac48a87d9010e090410d82191d7b190c2f2974108152d9e35894b91cd1086681093a925d9021e3bb8bf300321fbc28894031d7900663bb8bb317e600645e285110c86040473587e10fea196402a8fb720821d1c11080871baa228c91a8ed316cd021e08083e513ca067cba085e50816021c2c2867f22e100663bb851100320864a0193c89f6f4104288877717e6054c6d885c70c1508663bb85110e8e09045f995810c86569c7db40198eee2ecc32c80550a2258ac3a38bf304323af44f280210032560483f40198eee41042888bf300324e843ad852f28b94e86410860b0ea6156a976caa314f22a9454f8a97148e2a6c4ca92eca72f09043a3874309ce1ecc319969710e13cde11d87791e6d4e5640b885aa71f18ec31f850d278201fa9bdc053053e58ec12f801726ef03cc0a74253a8d2094a9afd37100fd4d769df8fad2495467e1ab9097013d25861ab84c11776467c0e18f9c8acb1a2c338856512c146ae3868e9e92c31a2c6f18961018d401e3a48221200d0c8631c85130a16561c16082c9064201fa85fc871020242fa828c63f0c7603f4289960493af35cc372886f10e6275c2cc8b409e5b1fac7f5877504925a7278ad4152d313a0e74186950d2226844b74e8393522b3c351896e9a5b11aca7f849698832b3c35286a3135221a474188708e8b1a943518633070e0e14872820d085a3cb44624627959e4e645798acf01ca26a431984e70442189c27484f109a22afc576837510e21ecc3bb87448c4f039431886a50d460f3c87c88c5125e23fc4b788f312ce189c1c290850416273a313c0e5079e18c435286a31a5a18cc213837510d2439410684fd0466310482891b084df26a45678af301ca3c5457683cf10c6219c30a86172d86386c1c3842d0c4e2bc48d584f326ba09bc3c18a6aa6bb08844d484e709e61d14462806b0f661f64456894515de08243cd879f0b7e44c2313cacf01ca2bcc1e78867070e088470d86170c2a26a478a8aed226e46ac13784e70c4e29ac43787b30ef21d128d5cacf01ca36743195199ae3e25ea78ac4f71e2a18ca84cc5fd0c06226ca3b924f1776070c0fc809523553c5678a86a51ced288e053896712de22346ee88f32d2900be01783d3067a42643b68cff1742383c5118fb3214e33144b7886d11e612740d681e72332252409785b706223c0c2f6519987a60cf484c8a2311154266215919894471db41e98cff067a2e842388a2299ff1f3467f4a23862a20344bd902912cd00be1e9833d0eda383c24a9099222a126c4368cc51a7e165c2dc802f13423d8c4b788f300624d72017c3d30eda0cf424a886d198a34fc2dc8597084e126c88a90990d2226a47b1896f118a23cc46e935d03ae53fc433836d144603a4017535d867a1db40f3935506263c0a9acc96f29e94d5641585b910e24d164bd842912cd3c0e1eb8f02816b02d45a58a82a66b294454c83c3114a11cc1b490f11c454cc61de846d22de30621e2c1f307894c9e1aa8fe0a61f0d8484352f181262472976c3cf10e2240c6d9842d1026204440384bd18114b4691c892ca58f1594347867096eb0f7c5ba52ad86ae517a955c4bf10a2130a94fc4f72be14a5e44d878306ae56cc8cf44bd8d3e12f2948c8a514a94a1605e83a6a4cf1eb47ae885ca4b313dc3b48e0aa4a35bb454448b181d222c446f5241805a00a431a522fa2a2005a354c4e70d5148ae05f818702c5489e4f28408a44323ac4e55215a3ca2a9a5d7cbaf1a1e143c92751d5867627628ddd20122ad3ae675c8a64a36f05d420351a989f21a3c66051959f1a2e2a8c7d7192317256c4e5516da2da079a8c2cb6312cd460e5f5897b287d45b646388f6a2d303644fb51658bda01ac4a551639d52260c375432182de5bc210ec321043913862708740a2ab242c4e54ea181be039c750514f91664f5a89cc3bd156944ae1ed95fe9d0b3de462292c31d0a1f8459987e71ca2040404f84a5224210e48cd5129ac5e0e2a86cc0fd21b143b696790cb0ebe4afa86fc7e10e8241be289908e801f21941b283670e66003ca0c4e3d9c7a005a1e6c3cd20dd43661ef9220838f14bc2fd855e837f06fc0e38154a1a3003c4994e5f85420bcc15141c59cbe1d5c36b81c502a9433e6ee849a975b2b3c5798abf09ee29ac1e081fb07b626a456e8d9d1ae218cc19980d70d6221045d681090bfa180c13e924f2e5a4dac6cf50b9a5d217f43019593002d42be3508e92a14320344e54929925225ea0f8c9db1a7d053e0f88fbf029d423e229892c86531be437d8328a0ff040c321507b9bba259a83bc4532dbd28be3f58a2ea0e336b44e5467f8d6219fc7344ea39d46419e49c89c8a0cb01ac4994f0983a23c2282cc93d12cd413e3da8ab0a0872fa4442409788a2025c4425039813618fa818c413139540be6e38b32a0333efcb78501595c22aac53491f115c53fb69ae92589fa3306c5404fc994a62b7c08991b69f6f36c404d4fb581fe4c227d8c90d13953eb607f91ba9f4f5654a9893450c0d3dde2898f76991b0bdc6464fa580f258327d1c8dd11893e8603e92609f3704049ac807e9357) (q (ReplayFast.packedGroup 6 0x215cac18acf15ba55546ce81530fde1f64927827d272e03540b78e370942100a4b1c75d00322bc444d8af310be38346cd924f157e1c8c3b88057213229aa336cc671e890c860fc88d0803333f436d912909120dcc8c08321248e00642318a9908fa11fc00b8c35159e19b452881fb07b6223c358888d100a10ec8e189a91c461844a11826b0f9e21bc43882e105ca20f44b185dd15da1c0cabd93ff1bae15cc840466d805e460489b8be1238626a467e8e2312f6024c4e48b5f02261844a1189471212001c1b583ab04d6096c29087cf0cd930d68949181064200642318a990db627e45288c3519fb35c456e4c35805e2f848e189a91c4627245af811310ca219c00386510a42133455f808719fa2bb2190d129005e1b6c4d483e908e60da4756912517c21d4408483db03f630d475e8ace80332bcc894802f2302470c1b984890db62a649238b31223e0b0456e80d3221635c44bd891f128e253c00c886f10e2065c218806905c20b94353883d0c22258c2f68aed1b2229ac13f83270a76294431983db03f6035c420401995e644a456e910b238635c44bd89a90f661f1c3e787cd15da259c6c8818314d6508c567801913f249841908abf14a25554321928d81ae46c2923c82713522bbc9b787b71c2231b496f8833032e0b842cb8c24a40315b46015181904e2bcc5fa8af30eda1dac5358abf175f0f645d7512997b62bd2892ca9915e64cd483fc36921e93ede43589a915d635844eb449180fa12d4999863a805f35a4248802f159e2bcc1e18a40978f2f1c81c47d583f6195c8369606805f12446b48af3077a0f0c1e08aad14a229ac0fd802f15e2518c92786030fa900be57983c314a235a41de8aad007a2afc3b58fb7005e2bb27dbcaf3077a2ab46b483c114d63b6e3bc95669d7b328443cc97b18a11f5653583570922226c6b483af0faa1df442f47d5900a1f523cad12d12f500be3e3802f1e451aa64b7912489232bcc24883c114d512466b48af310d63edc5678d6109222bb412383bd155a21cc437840f0f664a343548748892335a457984910eca2afc57983bd07862ab40218a5089232bac7db8acf10d635846b489a91d7a21e443787c70fa221cc1d7840f0856124476d806b09ee252c3ca4ebd955a3edc5678af310d635846b483af10e6103c76d84f7157e010c75e4edb8c5e18dc06b952b1db53ede6b48af3077a0f0c5568a5113f22a647d4caeb184e2b727cbc0ff10e2103c9844ebd878629426b4cd691505383e1bd88709ad30edc5794d15800a2a625f9c3572dd5290694c8a50901711ac4e5407795e61d7c3e3807714823dc467a85971015290657983bd11560dac4044077901a01da405c9a915e61d7c3e3887108520ef467a8197101644344b789051482096c1d2848b08d620d49aa883c94832bcc3af87c71b0234fc2dc807690172bcc3af84890f8e26a4432836119ea21c439894331506065c207842904422fcc652961b148101de579875f13522d5c1de84890f8e3684215842910165394a0d8c1910de359403b88650e6250cc5fc8bf280ef0ef41d287511a2a01dc4e44d6591560dac1d2480b8f8e31b48dc8e0b0e1a202c2cd896711c224f4898879f04120aca66bc8ab04b52fce57982e50f8e1d7c4d4886504160db467a872f19da50cc79f4b25832630924acc41106c60fa457983c909125bcc6858eb117c2125c24a80311bba0c2446c88c712b22c94366838513e6335c0f081e31f2d2c965928af307922a641b18411070a1224b7986cb092a125c66b818d143602fc7d44b259d622a62501cc4710751c962ce862e870313c4392800710d100be3e38af30ebe359c11086251352476c43884f72266319c20782e50c5e346406b83810e221c3c5418ca514320e7401780db155a0f6c52849638d4a1894707828115e62b743af805b0f8e26a4791928910e22afc4b183b707860ef45418a51007a2ab24b1c71110ca1d7c38b89630b0e0b8441e88351c4e26aa4b1c8650e1e161c64e4745877a1d7c4648b1f120227642c347179ec235922c3c117074e06ec66545118c663464074426b97b250a4749413586c243d4434902523ba0ea41d38135149e50a43288a03199504d61b080e5273218c409a826b0e890a4e4b1852684330f7c077814c810f1ddc5f98019248e021c862821927821c5a10cc77717e6021c3ec85111b621e8c59240878032491c2888d0f0eee2ecc32c8747044258ac5f987b30e2e035c2f28293010e4f0408d8219080e103c4388b1322522a3a10cc7771766144400c8d0f0e2e491c04393c12b4e410432c85e50cfe3372043c2931766196428880191a1e58ac10c87170bca491c6d89201164a021c6b585d32b8e1022149c2930032144468792470eee2fccb1582190e2e2ecc32c85e520821d1c11087b30a6a460459293c10b0d2c9600c87770a221d1c2968fb7050a1d6a149c7771766196428880191a1e2fccb1587170bca41043a382210f6614d41498587ab4e046c33f8586852700643bb8bf30a22086438b924720821d1cac080872782067c4408fb711460a4c14784be843300642888d0f0eee2ecc32c90410e8e08845f987b30a6a1fac3f7808704322c947348d69080e161a6b4c19b0e2d2c963bb8bf30fd641045d980190fde144468792470cb21d1c110962b0f6614d4a5c87170d62380c9e08b251ad2) (ReplayFast.packedGroup 6 0x127e2568aef016a2bd400c8a83093e29ac627827515d9127e2be86db093d20de6278bf48afb00645418a9906c612b405a8af5113206c41fb88390afa103c2398836907302d4710457d95de2bcc576870d0f6a22a41c28b3909ce28548f08ace895b02d47bc8af4893f0ebc1ef9124816b006454189a9093e02d454c857d21f212b22bec02f030610bc439887123ba06543d987c7159e0e2c57682210e92431c70044ad893e06c400c8a83135202d454c8e59095a1be441c4573880e02c616382c10162005c2b9857d16c920e64d487cd12de470c4e5880d12991be6b8f8af2895b2bcc41380191506122436d886f0b46203440786f90b361a8c2cb8acf2e3e024c48e8839067e12b441e483995e61db43228aed010e2afc77a938914a11be65798019150626a48cc89668b472bcc4d4888b111a1be44b785a31292024424c95988df32bcc41386a30b2e2b3c41984ad8ed612b45fa449f95e6209c00c8a83091226a457787b726de43e47088c6d1b0e32fc21784ab061a168c3518597159e20cc3b58abf0caa127a2d1c1bb12ce25bc4bd8919025e552c924881889571e6c3ce87130b2216f482c8568893f2bbc3db8af3093e209c00c8a830db626a49b78c6d197e1ac438181fb095618947308d3b10662bb43b584ad810e2afa255ca51159e0a04313449f904e2bcc00c8a830912177424f8af5095a1be487c84ab15de4dbc3db8e1118da34ec4198839249210bc576876b10322afc48c8bb31d0512ae00c8a83093e2bd457989a9016a2a6487c8827036212ac438886f081e10bc49485a30ed62fd455f808715ba3a0c6ce910b225a27a68e189ca925350c4469c5ab2059168e2ee80191506127c57a81b1135202d454c84ad0df212ac419880f101a21c4217840f10de43e403c85a30b8e234c3d5426f84de189a469caf32e3e272c20382911d05168e5b595b1002d12b624f8af315ea177441380191506122487c84ad15de4dbc3db8d87197e20e492481bb060e20644948916895b127c57a8019135202d454c81b1095621c420784ad03f207cc2d185f50b565d4a2d1c07f13d20b042e38583003e1022256caf3093e2bd400c8a8310e2103c87c85dd104e06c426284c3065e3d1441c883d101e1db43b58a6b157e0f7c0438b6114a112ae41387b30f8e1eac57685c70b46453476b8608893f00645418af3076e06c436d88d3093e12ac220912489572bcc44c85dd104e44a426281f900fe221c3f487f715de4dbc69d8aec893f209c2ee8899093e310c7a2449f904e1774255834b08a612b424f48d3904e17742558899036207ec1ef83f7098616ac2d1844115321eac7738aee8957006444c81b12e8611046278f4525710fde44c84531b9e13040fc83f6893f2bcc44c85dd104e06c42fa85ff0b56168c00b8abf03e61dac3d584c726de3b8a0d8caf300322a0c1db8019150606c457a849f09562bc42fe8d9f1a2912ae24f85dd15e606c457a846300322a0c36d89a9104e02d454c888d1b0e223c5f08d9f26de203c2fc85c70bea0d843a894a3157e28141d289c91c46192c3b587190c8e21a429e821309a2234a24fc49f15e606c457a846300322a0c36d89a9094a12ac44d8af1016a2a6487c888d1b0e223c5f0936f101e0d843a894a3074a27244e58e23021209545d38dc1022a191c434821313ee234c12d84cb04ce21046f780d704d60e1c5678221294203ca24fcaf308c6006454186db111a223c358870706c21d44a518e2703f6370471141b18362127c882483780f6221c5998d8715dd127e44c8463093e20da0d8c46315e6006454190dd06c2367c54c9105081e114c3018af1070a35fc3a88ca117c2528c0c39221036144a62d588869b3f11f46cf5117989e2bb286ec8990bea5be27a2caed065e2bcc5788bf5107a1ecc3e3888715e938866278af499fb45ec57a4bad95ba2944aaa8e208cdb1c345798aed16f626a4577808b0a5631d433691b896c32b3c4d48add1b3a445ca11826a84fb2bcc3b88767157e021c576401980322bc444d827d078b20145978a9911161ac41e28f9c88070d5c1ec84c084fb33f400c8af1113644a40178af306e6122436d89a904fa100c5b0872314a244941f48f450bba181455f8057213229ac0258ef5175a1ecc85c936b03aa555409b4bad90de21c42cd8197184a0b945d64f45a25200bc13e801915e21b6c5b08723224a0fa4528889b0912217c97487b310de21c47a2877515d93d160cb837313523d1411082e5184a10c4a19891f10c62194388870f11d2273c0b3810b25ee03327a2c19715e626a439b859b0ef61df46128abf14d62eb6170832696c3103c92788710c061ecc9744403a25200bc00c8af111361b6c197835506ae29ac2018abf16c22b747a28a510faa2eb457687752ac6215a7a2caf3024a0c9c0899125044246c421d92f696c300645788357080601641a78355225200bc44d86db0bfa180c00b924f00fe07cc86e912502d62d8261ac7d112dd100e5799129005e09f400c8af10db600f489283e90c0a226c20189638ef6215a201caf3007a294456e801915e20d5c535835522520dcc24489a90f6621bc4388197080601fc46887ef0b162bbc5768c25045646e2201c60503f24b8c06586b127e509f600c8af1113644a40178af30eba258c1ab834f14d61dc43b38abf15da00f4302808700aa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x168c256846d13a230644d48d051506223440283fd0a7a21bc3d98429081e2f8437f8aed03861f444b388c5106e0e6c56e82211ae225fc4bd80071c4d20de080807f1c82180c04d8577163a16ba37fcaf1003216cc080891500fd16ce1cd8397048e4f6229ec019155a10a42078acf00be2afc36d8af3135221b479f8e610b16166c03f810107362b74110827d0e6e14f4576851f0c9647343ba8b2684fb2bcc3b2827d15da091c53543fd95e60064556846d077a1b6c4d4887307fa46fc43844ad95e60064556846d077a1b6c4d48a99095a0da420b8fd307f9168e00c8aad0b66105c2d18a988b6716cc16a8af300322ab423683bd0db626a41fec9d107fa278a2d1caf300322ab402f8abf0b462b3a2d9caf300322ab402f8abf159e12b443985a3881e109c54185a315da1d940e195cb05823b322d1c0790fde092460a9232895b00645568bc9153109de13b938e83872bb400c8aad0db650dc57689a915de022c2958c751e96382a02fcacf010e2bb400c8aad00be1dec3bf8af114d601dc2568af480bf2b3c02f85b315e21bfc00c8aad010e2bb403b8af508c619542d184811b0e2bbc4428ceb247212140e18dca8dff0064556808715da2bc403b8af508c62b7432a8d8715de2ccc0be902f150614e452845b3959e168c2d9883715e9017e5798019155a0ef4567808715da2b7436d89a900be29ac13e84ad15ea01dc5788605283635c4446943713a22f8440286ff0f661f443de885b116e2f7c19788f71dca409c24d81e7025633ca37fcaf314d600645568af5135239cc541943728362b3c13e86db22fe21c479f840f0b36391491944ad8caa168c2d98af100322ab419e8af304fa0ef42d1941b24ea126c20781d5110a1c0c3d996a080bf2bcc00c8aad077a021c576894d0c0a2bc403b8af52836017c08480d31a1a31f454c8bd31505017e00c8aad010e2bb44a6860515e201dc57a941b1b0e2bbc02f94bf0959017e5798019155a25343028af12836021c57683bd1b0e2bbc03b8af517ea17fc2fc85dd0b46195437f8993092a0cbc4e38e8b065a0984411866d00be2cda4e3c1d302b235fc54c923902d652c24c9c019155a103c44287b3107a124c5798019155a0ef456e863f205e035c7028a50929b2bcc00c8aad077a19542d1883715ea16cc3818af103aa506c6c3849715de103ca2894b0906f00645568add15e626a4a0d8e73111a2a0c402929914a255544a991cd10ce09546fa92628deb2b744d4828123be09aa336c2772071189eb7480f28b470064358941b111d13f642c86f510b512b600c8aad15322564541836915ba01dc57a952114a245e494c8aef1b3a3a321e2d06115e90c1e0f3849684df18143c0885e816b45ec54c895920c22a0a00cc0b51dde0f1457880b5100a006454189a90b462bd425687cf0f9a09bc715896f111a02d440284fc84df0c1c2d18af5095a09bc00c83c515e21f1c57687b715de19b43e687cf0db626a431386250cae278c7b981831f4250bcac346278b462bd425680b5078a2bc440287cd0f9e26a456786a512de470c4a644fd88f22532137caf300322a0c1e28af1005e1f1c576866d0f9a1f3c36d89a914a209bc207923b10e613f45678a3910ce189a27ec6250a26278c3a48221132509be5798019150602d41e28af10f6e2bbc3e38aed0cda28543e687cf1352294441b8acf138e189c13791dd0c2a5b0c035886d126613f431b4837803220da50ac8211b3d20de6e18a15106e142cac382c1176928562898837a85a190a336cd151505168e183857d913221f2183c7b3095a2bd41e28af115e602d44028019150612242be81f916662f145778aed17ea09d465f8d87146a20d42b681bb060e4bc440c457d8f6612b457a8899078a2bc457980b5100a1c1c2ee8837106515ce2318d86895b0f1457880b5100a006454184890db621bc87c8871085e168a1e2c0b511360f1224fc89b168e41da1ccc357073106c61b090f4816b006454181b1016a2bc424f8af5095a15f43368aef0fb200142b98a988cdb19b40d880b515e212b42be9297093e2bd444d801915061dd4276885710b2180c1aa807f000a2a640b592271d3924a68968b631396222c446830d095519b624f8af5036202d4578889b095a15f43f781f9098a2134429834f0f160064541800515321c1c20285371c6e005c6f3938a8afb127c57a86db15da15f44948abf142a19b45774a1580322a0c24f8af503622bb40028a99095a28542b9c4051b8615cc3d54a1580322a0c0d880b515e2127c57a857d12522afc256909511361b6c4d487b311a221c443781f9098a0d5c535822d0c8a3c8c79f49298afa02d4578849f15ea00bc44d801915061b6c4d486051c5e29ac1168645212a258c3d9909f0e623bdc437886521ca3cfa41cc0b10f5515f605a8af115e61d943b38abf1c5e29aa256c49f15ea02d45788019150612b4301923b1a2912b620784ad0f66127c5dc44ad881e02d4578849f15ea00bc44d801915061b6c4d4885710ba1d741ab8a6b10e6001454c923b10e2162c3ba8aed045a42548b0838b1b661ccc31689e2893f445c24f80b515e2226c0d88af300322a0c44387b30fb62fa457781f90e1a13141ab90e114d5127e05a8af111362bcc00c8a83081e11042298a990c061fc442e83571df229aa05ac0b515ea288424f80191ad1) (ReplayFast.packedGroup 6 0x12f46b086a1081e08848958c252aaa0da480583a9040e08d2158c00315ba2bac15883a180062b745758b7f0741085e0018add15d6085c1d0cc271531085e10b8af500062b745758b7f05634824578421780062b7457589a9005e12f410b8d9115320da4805823520265c446ce4235a06a20dc4b383691636177a10bc217157e08d40438d9c846b2bcc10b8abf007a29440018add1cd2331a10bca6b000600bc56e8aeb046a085c15883a100062bac56e802f097a26a480585df15321bfc5288e65198d1bfe21d886b00060f6c4fc8397159e358466945df8d7640d441b8c9c8563000c57584bd15ba26a44338d9d0c36187458d81bd056227e454c9035106e259a158c003005e2b745758a512aaa2d7c02590870bbe3eac4e5421786d6095c38a8217075221a41588958846b29ac0178add06e608844c3823504ae08341d488690dfe2566aaa8d9d13f22a6211ac9930e3226a44ac8235163623ea4c9c7c528f9261e5798369153210ec846839b14a2555494649598442000c575802f097a26a4805894d0f661edc74e8af0929b1aec43788710d420b9464e48378f8a51ba3a2cb63165d1cb63ae8af3007a2afc3b8876514d6283c57646f580065bda140cadd00062bac647828115ea000c37a8a990dff000c7d446f59cb20b24a5f8817224e228a140c00315d61e2c4d4827d153239646e1956b169e201440b840f0d7a2234578887110e611e43e687cf215d09f61b48473005e000c57589a91c121afc35e90f51a4e2f7a0b3d095045a259c7c78b8b2511043e1e48065084a0704073838b10ce0d941b386330c6213dc2748191139e127447d833d046504361e4950100bf13dc73b90450c6618bc06f88bd12ad00660eb810f0265000e37f8a8304fa2bd400c8aed021a162c85e86f50006361c4968aee80331bfc541827d15ea04342c590bd00d22bcc02f8add0502006455680030ebe1f2427c8cc10c66165c06b8d3f10663264397873714d63d8457788650e22088411894b1073a23eca0483af1b82285a086caf300322ab41de88370f662bcc02f8add00322ab400188270e5a2fd4576827d0dfe2a0c37a86db135244440b38a6b0e8a0434398822120fa255c6458cb0821b2bcc02f8add00322ab400188270e5a2fd414088370f661c5c37a911115da1b6c4d488650e221c3ca728d6f118e27244e58c2911de23dc4568413021a126a0b3caf300be2b7400c8aad0006209c3968bf5050220dc3d987170dea444457686db13520cf46628d3f0936253443287110e1e203c6b788c71392272c47788f7115a104c086c1e701b604340b380cc929b1cc4633907d22c91d16579805f15ba00645568003104e1cb45fa8281106e1ecc38b86f522222bb437f8a831352099c1ee8a5116be1d14432907d1cf520de41b8019155a017c56e80030dea444413e8af50dfe2a0c4d48bfd153244646508d6f206120de00c8aad077a2bca396caf300322ab41de827d15ea1bd402f8add00322ab400189a92232361c8888aef1ade30a424a840f12591bfe00c8aad15e60f2402f86f500062b74888827d15ea256454c86db18fa14e41b0811521ce1bfc2c58837298a23cc3968d8725a22bba41bcaf300322ab40018959153209f457a86ff0b1648e402f8add07921bd41b090e718fa04544cf91112aea44646c389cb15de24b4396c82715e626a45768bf50f9213ba37fc05f15e60064556800315ba0f2437a836121ce14e44cf91110db626a44b788f303ce126c88c8c288deb0064a0d46299a32039c3968d228c2b26ac41e45a3a94e18ca1e2ccb1135e18cc2cd84f112ce22b41b381c080072bc40018a83078a09f600c8aad08da2bcc1de805f0c4a1b6c4d491df111a30645f0827d08522b746b894290dea288c29ec313221109f624b8871092a21cc8df8e831435070e30a88ac800700645568af112b22a6467e8019155a109c1b08af3077a017c3128c5d10e21a943518f2f17ee18a41738003188106165e89190816b1dc42cc8fda80ef012c076405f80322ab457989a9077a11b405a81c315da01dc57a8d8715de09f4541805f166652c45fe9445081e2a642c58497092a35fc1b48be10ea20614614405f95e6006455683bd016a070c576805f157e26a40c18add0a7a2a6470e83691d5a270c325811510d2422c38789868a7b006455680b503862bb403b8af5159e09f4541810115ba2bcc2368d8715de01eca2287b300be12b48908a510442254c4328b3884fb00645568af308da02d41de81c315da361c5778acf00ee2bd402f86db13522564a808c7d153209f4a589555095b01ec32b80fd0c7a5ba428b43fd98fa0d8424b83851a5a049c05e81e709de23ca13ecc7d06c2103c91c8497070a34b42c58127031a4d620e1caf3016a0064556846d077a2b3c4d481c3150625641b08a991a0a361c57a8aef0fc224b420792390706144c5b441c3816a209c00c8aad08da2b3c0e183fd081e22349b7827d218a04042d9427d80be2afc579876b159e00645568ffd14d648cc19e8221242229020e1caf3016a0064556846d077a2b3c36d8af52532361c57787e117fa449205ac019155a2bc40e180b515e9070e5788019155a11b457983bd00be2afc56789a90b462744682888d18322a0c40283fd0a7a21bc3d981c30eca09f474e8aec838700645568af3159e017c55f83bd15e2)) (q (ReplayFast.packedGroup 6 0x57e45894e83a9d62c121e5c655079539ee3c1965c9cef184c9634c3f8ee23c0a1ddc3d7187d00661dd80189cd300a47504e658ee23bd2722d277015904465cc81108be71e142f940458efe0112676c02d19d932960158ca49c7301f4aef4e378cb243620e3c77b038d0ec61d88f2e9c572074b944e258eee48f26e5c6551b9538863c29550827b0f6409e41538eee054a700c6572da102c616480b09beb44e458747fb8ff62b9a6e7c7e52a692f565ea8ad89b83587c5464d9dad0e2b9a6b4d5f316253586a7d8b0a9a77501c5644d2da80a2b62693d3df1545348e9388afc9a2b46745894c01980226f2689c4df253533f6282908299e7338c60286a10d3e43e44ad803113bd19f633e800286ff0dfc00146858d0a000a677c85b10ae0d3c4504cd980fe58c499493390499331614f83df00ad322e57e8b1315b21a6c57392cf17922a8c6458003006a331403d857901f1334e26d895b12f5331624492fb19ba50f2645c6110d361e2c41384db147d318e547868b150927d655289f5160d310e45c8de31535310674f8aaa97ef1c3c3888c9c97eb492cb538ab697a3593c5734bb981162a625dac5ff0ab52ece06b81a4907320e43d64bad91ae25ca5bfc62f0c62038c6764b6b888e3afa5b4c10b03790c16134830496cb1af46934037806e2b1a5b0c1e11f0d2d1e88a849b17c25c648b643f582be0fd21d9c3b306c2321c878930f15eb095c770478f8f1e240a579c21b2cf90ace8aa82b295e3001c4624aef94c659345594aed9556352c5244aeb9486352c5344add9db22a02567caa90d0e2aba55fc7a51d99176608a89f68b9b17642e687028bb7176c00b4aada322389254ccde310e22a142138aae9507088c0de4a6b9c7201fa528c02900560e2a054c6b500061ac4054974d1109108e61483b1093a55d42118e928c4f189c31f4a4184423f72511d03b2825285e1e490fc942b08b487083cd0706064c6a848c18c862304289873f2889283e3ec87ad1a261eac7e0928093b725ec4ed8d731d86259a4edcbf911ab47f4a4f46178c2e236437a80e903263dea37ac0c12509185e46a897b1fc60c4c1d544938c6241cc30b89d28007000ca0d86f485af119c50d849311d625bc16b8fc6938f2f841b480c50012274a4d4c46722de3ac237fc76d04fd17a643190e88bbf231467688dd0a2116d615a85428743588c27d4207910a103c8f0402f86ce22b2001c003141e000c57583a115ea081c541802f1c5a26a457784bd26d225bc5a782818c561af44e5402f840e2a0c1d08af5000617a40028a9909122bac4d4878b1c5a1bfc57889c70b6a21c4207842d119225bc4b8802f11a21be41408b7d058e28544e589df17be16c45f6812508c6177c00b81d502d6047c0e9428180062bac1d08af50f16081c54186ff138e26a471685b510e210b446489710df2283c14046f98d7e5c1c4454281805e1e9c1038a8307422bd40028a990dfe16d4438840f0f16318c5ef402f87422bd401782071506001454c85b510e2103c14086ff15e2205c3c587ab0f5a02c437c836121ea42dc5ef45b580060e844ed8d610502081c5418af5000a2a6437f8af1102e572c3d987ab142e42545768775010e3f042da4a17840e2a0c1d08af5000600bc2f4800515321bfc57888170f661eac4ed82810f5a1be40588ceb10da2bac4e38e2d0f1626a4462896f1d022e9c50a89cb17be16c45f684631d16075467781d3045a089c084825b190d28560018a0f9cd2256a4edc9c7040e2a0c1d08af5000600bc5758e2d135251a443788731cea0ba44b781b11395271e1d08af500062bac34f886f0b3239a437246ff800639a40018aeb169e000c1d08af512b6081c54190f915d638b44d486ff13b625bc34f86e48dff000c5758bd7231518ae461888a8bd3000c36943a18742081c5418af3076e0d8437f889115ba000c5758d711c122a64220886b091226a45788cbf15de18ac312892d15da2fd42f4888529621ecc0c1898713b61bac419880d1396260c277861d198d261e034822f0d5a0e1c59c9195129d17a61db8361112235c4671913f0dce17a42f189cb12f636b44c389db1aa208bc6c1498799b206341c2462b8dfe32fc5778add1ae2382454c844113522b3c6ce83330c5525664ed8e7f0dd500fe26184bf112e00fa396d1450a851bfe0018e688bbf370c203840502ea0b1c74545b58e86216c1ab824a85631eac7e0885a84fb196413b423588760e6c1cb83d90499081e1038aef046a2bc440b82b115ea0dcc244800304fa2a6421d8e690dea3edcab5846313f2447c59880b11b5638fc3d58c0b00f65b040808cb518dd08d61588489000616d46b082348b6b081c5778281104e0ac457a802f00062bac8e18bd7169e09f446b8a99127627e45288add1cd21bd4aaa8903198e2eb46ba8463100a186c12a8527223e2cc46fb853501624d943d587392e1d0ac604b820715de0d6c1588acf00062bac56e95551ad90ac61038aef08a252c403d8885125a0a040808cb5265108d6567800315d62b746ce8e69196235c46638ce30b6a1b9a10bc0bd0379081e103918115e22bcc10b8b7f15321cb4528955507863ab210bc20723022bc4396955500062bd4017875d15ba2bac7348bdd120637dc12a8bac840f000c56e878b06e6122457589a9042e2bb41588af5005e14ac63a91b91326) (q (ReplayFast.packedGroup 6 0x43a40af8a8d15462cec0028b12967732bc283415f8a0e2cecaf490611f0d05761f983f102be05743c882af12ce224c362897a96771ecc59d8e9d27cd3cb60ac868096772a8c55b8465161643a45858aa30586091c12485071e5a492455b8b13082e0ee41208b3b01e23434084951f2de1492658987b31a062adc1dc8a7508ca26f4265850900fe2b9c0c18f271a1a04544e7825707492cee1238a5b156e0ee4551846505860e9c0898ae68df7141c3d9923d0df62adc924924b122a1dd474e8ffd231609041dc809b0b664974573919114b6044c55182c31675492e3d985070df649245ce916b1625492637d92479616489e58792a11b0d1bee91e85070df62ea67a28c4f16251bee3d9923d0df6340a423d24716251bee91e85070f66144c5d48b13108e492474e865714b62b9c31c85130e7a1bec1aa807f03f2069439e811309da1adc0b646fb9136233c43086fb098a13246cf83af1e1722945514847a47a141c91387b32496142c3ba8e9d09da07cc050889b0e0a1c2c785884706ae1724931c2650eb5492e283923d0a262ea45899249a476493c923d211154548f628387b32479489e28387b3244e48f6af48b9d1f0d489e8208506a4433a7c57351fd872e0e6c12383e69c8f4e4457e45078a0e2c2c7238ad915ce4b3c308919f90d21e344455039a1d22c2a10cc1f5043133161ab8cc521b5207e3bc881f04c20d343ad885b1a261d02517c7831aad141e2838b050f6640e45178b131e8a467c5518b13122a47f404f9211800a2a328fec775122a2a8c57390211c2e55fc7289253075e229452d519f945e2c4c7a290390a0e2c1457e87b3161626f45738e1f1b221e3c5464e1f810e24543ba918b24763a7470f847f08fa3e7413297030b92175c25488569c3f1dd474e8e1f2316481c203816f1c2d4676153911e85670c34159518b8a161d02517d0390f6628bc8c0c441110928be81c8b0b0a0e2c145178b0f222f3b9c55149658ef2259281cd1171626141c58287b3207248d4451917f922a4aba8b7c915288943f62c590fd1e01445e28387b31e8a2c1488b916b951a2adc4de8c2aa22f21ac45080871ffa3a7448a8775222d456662e8ab6999f2324667515582f65bc28a6c17b000545162239139872e0e54894c1052115391e7239125a2122ada88bc2491f4d442657e910598362b9a87ec2a724721012874cd87161d4396950888c99a72f646694e4785861ecc1b08a8d087622141b08a8d0a0e2c1472383db08761ecc79080832af614243a08b130eea3d1286cccbf161d391e86c8507160a0b0c1b08a8d08760db41b5848915fa2c2c4de87b317fa2c4c7a290e521fa43a43508f27139e132c723840700061a042e88d9e9c8f05cc0bd82411c8e0af495a50fd8d621a043ba81731c2d43a61b08afd137a275a872c48905860d8454687b317fa2c4c57e868b137a437635a89d6a1b32b64864ca5b21632b9c96790cca15f158c33e5087911a204c843508b88165254579508789b6420e5f089caa0e702845798e44a0b3204435e888a8a0f1c642838b0b1f0e57a43e087bf15fa26f43d98ae7259e413c55b8d6f22b24614445504f912e21f27edc897196d141e38c8f872bd2311438c95e915b23e1c3d98fdb0a0e40e655b8aa32063119c816cafd20232f745734fe58cfa4e340014e559de2353c9f8868097633bc42d2901d274e1a04a228e55033a354a283c885081e1c645fe923908962ec452d8be51fca190c80e85070cfa000c864954302f205ec06992db0efa097cb814fe581ae2a3458b8b4497cb19645f24bb1956e4a845d84fe3a162380c3404bb1951a2ec457e41db83c2076c7494fdba5422ef457e4fc787e20fe420a815f13950fd63c883f516c53ede55a904f15653e867d08ae49f5359b45398771158d3e8657187b715d13e1e5858b0f0f6a2c12167c2cf043d3dee57187b515c13d2e00d8ad69db33b6452e4f4596161edc5874f2f882e21b455a8cf515613c0e02986d515012d862f58c0516c25c140ed897b1aa20e3a77ec42912dd3be6348861320212d862f586eb1d822d8277ac115037938c6b1797151cd5159630c856487730ef41dc8a749b1716dc8898efd1805166641a8599107508de4bc852f00a61814970835326f60bec11b885b01e6053c7ce4d4d83ee1c0a5fbc6571a9922f63088d8a9033218c5fb406380c622f21a2c819068925d61b289749bf32fd46fc49618efa258263bc6b91c6130b643290e49417184caa648398ef24d7236cc77714151b4e6e488388ccb199436c401d8cca007200fc665003d060633281808b0719942c145898cca1622341c6650da5000e34180028d031a04001417782ee000a0bdc17b0005048e09180028af715ec001467b8cf6000a0b6c16d000505ce0b9800282f305e400145758aea000a368c6d100051b3e36780028aff15fc00145718ae2000a2c0c581000515e62bc800297ef21945fb48bd8b3622f2047c691011d1836528860c97432e846164975800225d20d8c3b7036125861ec8960896711e463b44b18cb212ca040c4b1010113be8b384ee9dcb1a44b5d4ee390d65642377d3b1161d043e3c3919e80c30184087438991360e222e5c5cb0ddd220e03d88829db345ac58943c987925402761cfe51625353644a8d4c98b7137c62d4ebfac862c3a192c32516253a869628b129d17) (ReplayFast.packedGroup 6 0x5cd462787fe876b120c7358b17075e2a341da90110fd61fbc5898a5b207207d41ab87b31bc1404654683b514b6120c3d98e6b162e0ebc80893a1113a4f2c0f781f5002e43141a58b1310e249b420784c19b3e13029e5d0112742227457e8b13161e2a3424187b31cd62c5c1d793cb0696005c9e984c327b211cc551843f247643142d38f3d197e378c358867ca7b32bf46c3888f16161ac435a931121894f4e3d98d9f279f440c55153cb95fa132426382fd08c6367c447845f0d621ad49dfc19d0d014e868088b13151a0ed452d84830f6639ac58b83af03f64e8400b834b000a21c4551840f08fa12fa9d0d01116261ecc6d18b1709062a345879011162640e49d090c51e7a3b9c551924b275f346c57353a1962e2a342419011162640e43d9816b951a0ed452d8b1703f60014551816b24963e445ba531182da1a0281ccd9f0df540463f0901108c640e2808c7e11e7a2c5c32687f5161e39ac1d783f715fa02a6773888b01522a8a2f9c5ab0c1115ce1a882fd28bd120e2b9901109061b6c3d98b17075e17cc86287e116262274437868b0afe4b1c00192d91ba117ce8088573161e3cf465f84830ae61b6c9674573a022120c3d98b17075e58bc1db96850ae607d42f98d3b1a921f847ac8a269a9317ac3b586db151e227441e832f1a9117ce2b983b72c5e120c3d98b171cd638dc69685f30fc2329c54745f389064044b4283b7296e3cf22b9d0112d0a0edcb1784830f6639ac58b90c51eb21de45138d3b00a638842f9907900fd120e8088e6b162e0ebc9d0962f076e5a1454281fb0906195c9f090c51e7a49841a882fd0ae612fa241cb1727420edc5428c4f151e1ecc69684831e7a46bc9c645f58ed621c489b93bf1069120e69693a1076e2c5c7358a85189e2a3cb1781fb20225a144c8826709121e2c403958126224ebc03f858b0bea120c69d876b18da1a9470892df277f470c1708c46a75f201c7358b17075e0d4417e8d2aa7432bf49d79011218a193458b8a8d076a296c0fd8e6b075e4efc03e8351274222329dfd0c51e7a4044587807f0b4e4c445878ae71a3619f29d7cafd162e404403d8079189e1ffc57393af073e1adc9c64b75a35e34b222ac45516e94ebe9d78ae6a76315fc33e53af80ea4e32808ce6b162e0d5c3c187ef0fda40449d78a8d15fa0ed41c48a5aa75f39ac58b83572c5e0edc1c48a84a02339ac58b8357202258bc1db8b1703ea0ebc54093a797ba309c2318a79247612fa808c3af151a0ed452d81f520224e862318473097e48ec55153978f563cf29c8c0170f063e7440f8cef122a181a9c7c1730d014e362bf938b8d9e19f29b7c657087a10fc930535d885e21c29acc4630bd61d94244933919c630140ea8191035a12fc197883d10761f2c3e4880f12b14ce635f86bd111220ec9e78499266b4bc41a2533382e63e42993c6b526431a2c12951cb97ba367224fc89b08a611542208be90c064b648e59447093d4bde052832b0a661d6a0aac15526421c12976c45502354ba62bf87aaa2b745cc3c3835722b6216a8b9c81d0089456e2fd8044810b196c0fd805304be14b404291b2987b226438545bbac5e39ac58b8e31187a25e478485ba9cff225c1ab91730fe22fa42298b748d7758bc58b8489024a5a146968e7f0c223d8440786bb22b54b1e0b98002a2b73dfc665861113920edc08a88dd127255dc2884e7fa2b61ae43b585eb1d5230145f7910b199606ac73f96fd13054b160298505043217ca833c61922a6256c89691891ec2419a838c6250a6a201c4468cbf03764afc38687b50e5e57145c0856d016e0c3483852b99146220295acd9f080d4a6e0bd8680863b0c7419584fc9477462c51d528d92b6384a59dc1f31f391bee0028aa28733226c1cc45078eea13b200fc01f01a1057e28387b302be1bec59d923d189e2c4c7a28775250a13b2944d32d2b4d4a160bc86d10d0149de2fe86cf0e0d49c600b924b82f2101a924c3e50985489e546889b1cd60ed43c1835714b6233c6cf971488cb1c4c2324b3b96762c5c9508b0b02be141c9138b1322f643a2913ca8d156e26f45d14b3b96761ecc0af86fb17fa2c4c7a295e92322340c2d28509000605ec1208e9c9fc31dd4b814b3b8f66141c0af86fb17fa2c4c7a295e916763f842028e4508160cdc191817302f601fc2ba86030a1216ba7f0cb3b0f66057c37d8bfd16263d14af48e9d1a06086c8458f1182e62fc6b6d817a96771ecc0af8bfd16263d14af482491d391bee5858b3b244e057c37d8b1322f6141a59dc15f0df62c4c28387b315e71104b6f4793a6d6005a37dcb0b0df6057c1f48ad90c26022c7a2869115e626f479388e90eea2cec28387b309da069c57386c10ce619c40b187930a992ea623c897a95e7060c7a285071676226c045815f0f661dd427681f315e64c9c03f4af39676141c7a2808b0f66057c3ba84ed08fe07cc050889b1d3a340c57996cd0396103259dc6fb15b22c2c4de8ab721ca2cec8ef8f269677204c70943f98f06226c1ab81f317e23f820c4c4632e29057e7888b132bd22cec0af82c31546141c58587b30eea13b40d389bd175211cc1fc83f103121d147934f8782da1a127a3c3b514b5138e2718f469e23057c2838b3b11363c42657c6b10d012ea63c88b2e9677057c2838ba91f0d119638a8e6882bf2a8c5858ab708ca)))) (q (q (ReplayFast.packedGroup 6 0xfde029878723da0bec15243b5ac5e3d1c546437fad5e1cba1bdc117022a2c8a036c37f15ce2c3c8e1910b1ae22c5c1bf84891cd6099c09f8911151a01b4573837b2cd60d8458787b3075e25ec4e58917076a0eb4398883d045e0d121d6c12504ce27245d389cb15ce26f42448fe913ee533c59987e7022a060c4c1848307ee118c1d6448395fa4b3c37543b5962e0dfc09f806d2cd62b245468b0f137a24443d98e6b0bd6179c57e81fb113215cc24186571a5a5abc3978fe91666060c791822f12dd0dee58787b3162635c48e18e0f161e442cb3587b306f61cda1cfc5e710790dee5898ac90f6613d484a897b137a4d744b3433f901e0cfa066c86f162501ce5468361244101b6735813f162e0ebc036865b00e63de4441407383f630f43fc406d86fe2a3409f8911019a01b479e8fe9283a1ecc37b8ad90cb254f2036c0cd162e39ac09f891106fe01cc5468b3300da38dc696837b15fa14d41b089bd0f66184c35a868715ce3cd465e84dd10d10dee0fa80ef02e1033658b8e6b027e24441bf8073075e1d74066837a86fb07d4077437b9cd604fc546836112222c5c1d788691fd21c74599806d03ea38dc696863301ae37c406981a4819b2b9c02986110c322b6471b86590c762ccc0e295330cf901ce57e80530a6a2a341b089bd0f662c4c3bf8ae7073e01cc6538869212a21c49868e2d0c3601ac1bd893309f61cd2039cae715fa0d844de83af10c61c3c388871d1bc601cc84a8871261a38b456c88c506fa196445681c50d0204540ac80cc873f2c4c29a8a8d137a1ecc84a8871194e4c34716806b06f624cc6c1437f824a04fc48887b3162e122473583af076e5a144c8837f076a2a3c5408883150a04ec67a888f0d421a7c1cf847908f62564327887105ca218c59c488380a607ec32d8fd5236653a40e7877f0e0a1c0c04085ff29c2200a1dac37f027e0edc7359685162e0ed479e8883150a07ec32d8c3d913215cc3fe85ab1879220e1db94b6876b0dfc73583b7162e2ccc03681f51c6e34b47bc8a85076a182c0778a788c17309c6ce43b58efe3c0a077c173267a0694077858100050dfe1d78b171cd6099c1db8991027e049448883b5150a5a1469d837f0f66289c7ac806d26b2472a1dac37f1a7604fc1db8dc11cd65a1458b81fb113215cc24183b51ef23d62241c899187a220c2d5807e876b39ac1db8991027e24443d98267162e122432b8d2d150213dc3088cc10e6e3464419883505be165c24c8c4686ff34ec1db89911cd604fc6e0968512221ecc1338b1709122a3c0e48a8506fe0ed432b8cf51a5a1a942fa43b5875e2c5c735813f2d0a0edc547848904ce1ecc4888dc1132234ec0e48a8503f60dfc445888d165e1ac42318a790e0616ac401923b29c10dfe69d96851cd60edc4078a8f132204fc6e089110f66099c58b848910de21c40cb8219107a1ecc73583b72d0a2a3c09f8871081e21bc4068805162e122413389111b8226440e48a8503f61fe4acf85dd06fe0b5481582e500fe29e479185a70b5a34b43d88b830cae0b1c31e870301e614dc71e437f8b2e065c5478991091222dc612895508e62d2c67e86a684330b84623834516f613d448c87112cb61cda0e4c5eb144e20f44078cf50d421a7c62382e110e104fe3d98e6b162e0ebc1da962f076e04fc3ec90c50fc25a140fa81c901fa38dc69d8d4924ba2a120e4ce6b076a0edc1bf813f0fb25a1440687e1151e2c5cb1790c503ea1f8c4c884830f660ebc69681c91b1a086469d8d49150a2a0443891af1ae2103c75e84c314f21bc49c742198ef2014c32d91511e6e182c00b81531f7e08626c6c483076a04fc3ec87e1076e0dfcb42880d162e118c6cf8a7919fb2a3c4c8888f15022e463658ebc83930edc7358b172c5e07d4b4283af019e34ec30481c91a92118c542888f0d623532067c0531722363479b80cf0a5a33f20e4c3b7151e39ac58b962f03ea5a141d78d3b0c1235245428871235e103c6a684bf0da20d2c00b413f86fe39ac1da83b72c5e120c3d98b17075e3d643f587ef151e04fc6968de1039238c48088fcd14f12dde09d888e839307d4022878308c6367c0e4975116ee14cc5408075254a3f940a841c9839207448d786809bc30ebc58b8e6b09060ed4b1783b706fe3d6409f80450fd60d5c6f096eb0cb9378669c8a8e86ff0ed4b178de11a5a0dfc7e28d3a86ff378469683b5076e58bc7358b17075e4f2c09fc7ef27421fac54787ef01fa1e0c1ab87b31bc6190c31f873f0a16436c152825f027e0dfa9e5c5351cd60ed41db93cb1bc234b4b1784830f662c5c1d7968527a6289c54253d383f6195c9e987f50c1230f29e9c65703f656043bc926106a20bf4b1695a1097e097c2858095039a03cc0a853cb9bc234b41da83b72c5e1ecc7358b170fb24314b428e371a76289c9d0d3e1150937861da83b7132239acb1784830f66099c58b8489075e37843ec87e3218a1f84b42818303ea2a3c2fa8d3b00a61e14540888d08c60e7c23986b714f248ec4c792709bc3223473593a11a761e146f053a1876a0edc1d78b172c5e118c2398a7920225a1423c839f0f6612243b58a271502222c0198a85023a313c490961d106a443c1708430a0231fbc0fa843f255537861da8e6b2c5e120c58b80451b3a0ed458b8e6b2c5e388402983b71e7a5a149048a850cb6) (ReplayFast.packedGroup 6 0x2a8c2e68f6911151b9611d86bb84be52822e6c1fb271a367c25f843d29c112fe0fd84350af248ec077807e886b4cdc00b86d10cf90a260368b0f151a0ed458b8afd051210d435f86bd13d201b45468b1315fa2c3c4de85cd0d421a7c25f45cd80da2a345898afd161e26f443787cd0f9e38b44b7455d99d637243d5857f0b0215e46cf8017247646da21acb0f15922bf42f58b13137a38b4374869f086a12fe87c896e886b2c3c1a58afc8867203c850434ba3862d3c850888a85132bf45898e2d15fa2c3c092848905121afc35e91c313050a2657e8b0f024a1224042d1c3169e222c406898280db0ed40928b1709120edc2198a8f010a34ec1448a85150204ec036968519c6301444786a108f211ec885898280db0a2404283b7086a29e4219806d081e39ac00483b5162e0ebc1ab834b1b3e57ac7ce801727220984883898121b50d2e735877d162e0d5c1db828902762a14036840f00120ebc40e885b0bba0d2c6d484be86970edc1448a81191e2a1214cc82125d10a266ce83af162e39ac1da806d081e2fcc2ae8d2d03f60edc21a8a79010a17d425f834b0262492c00b8657014617348d9829905121d6c28f8a290baa386433e45f588c6367c540888f0d621b04446867d0afe3d622aec3b5162e07ec0428d3b076e10d47358433151e01b4004826709125a146ce913714f2103c4c8910f036630942fa91af05aa20147ac80ef09bb13743d54085876e10d453c8e6b08662a3c036840f00120ed458b83af00a61dfc8ad96850d762a140fd865b1faa033c31191b301a624440e784090f8e2604150825f010a3efc2ae850316ea1a0235dcb171cd60ed4004915b076e1dfc029843514f21b6c7e186bb1a5a38dc32c884b11151aee1db8fc3162e10cc547899109121a6c4eb462380a6196ca7491b2819f07ec32d80ce8c1731dc540443588e610d4036840f075e0ed458b8e6b06ae5bac1db8b76886b0da41db84730012223470488051eb21ac454080750d0253cc3d6443380da103c1db8009162e1224b6f8a850c465a143058a8510d610cc49291c3169e2f5c46344338866019421a4623962e002482745bb8f56572c26ec57900fd01b637b86e509ba01b473583b700120ed458b86bb1a7616ecb42880f101a188a2ddc5bb12220edc37b8e6b162e0ed4004806d09ba1b9435d88051fb65c745478c75272d1aee54280531c6e19645408c2714f21aec425c8051eb21eb43d582c11a5e01fc2d28560896346cc0e781cd1b9601fc258808129c11bde73583b7162e002426e88050dca4294b428f591ef22a3c2dd8da112211b96735877d0b76244426e83b71cd60ed458b96851eb2203c406877f1a76188c7bc8da1151d188e0928489150a17ac540813b1ae2458a2ddce6b0ef201b426e83b7132239ac00483b5024a2c5c24483af2316355c07985bb2d0a3d6440790df010e259454787411a7649742898a8500fe060c0fa8d490f9a1f3c5a789de8b770ed40368009231639ac6ab80f309ba20141db8b17075e0d5c42c885b1136177454286430a262a0409d8da9274d137603683b700120ed473584dd0eba188c37289111b821d942dd8d3a8dcb195c8c58d572b45188e311888a8d77071c0224623876e04ea2b9d18b1aae4a6a26ec06d076a137432b8b1703f60edc00483af165e29e45798a8f1116223435884630e0638c42ee968510763dc4197891126de12fa26ec3b700122c5c5978a7909ba460454744dd876e39ac5428b2f14f226440048267162e1224435887110e622344458b4f18c61a8423c86b10d7a1b744bd93391e4e1a045458f3d08ab05e4a7186d2861f32fc79e406d80da0c3c1db8a81150a04ec35d888a861f0edc1878a8f00da5a140048b17113241dc443807b08823b4c53c84731dce2cbc1f88f3d100a0a9c909430f9a5a21cc35286a3076e01b4b42899110e2470c3e7896f1b3a04feabe8d71139501b66968e6b076e00241da8b17075e0d5c03696eb150a413c01a8a8e80db0edc58b806d150a04fc547844114f211cc44786b10d6a3cb46bf413f9a5a0edc0368035150902564458cc30dc901b669683b713220ed458b8e31113607ec231849f151e21c487f88730b3e1a9493b8d9f1da629e44478d7f07e23f4c4468be1036a0c3c7494009876a39ac58b83af0f6601b41ab8455012a0edc5478009150a368cb754009812a39ac1db8b17076a01b422a8a8f132204fc48883af06ae0fdc69d87650f6604941338489264e21bc438930d194e1a84696848709ce13ac26e88d11e7a46e41728ca5184a23140049013184e188a26ec0fd0c85121e39787370e220b946524095812a137222fc47908f6277a061cafd137a1e3c57340958dee2c5c73583b500da115458983af027e0d5c44d81fb2e2a5bac2b988831a5a0254061848708be367c317869124ed121e1da83af162e39ac0368a8d06ae1154b758b13087e1bea04ac3572dd6226cb8a81fb07ee41b48e2870b247607442fe884b090e025414e922300424bda441c1fb0cae41b438ed3e100fd1bde1d78e6b076a04fc0368b1706ae0fdc27396af09ba226c0fd86570ae641b4753807e8a47148c32944dd95ce2c5c73583b500da2a3457e8455162626f426e81f511a21e3c79e44dd962e0ed403683af259e137466e92aa89bb2c5c73583b500da115469c8b1288ab0d5c5f4889708a9)) (q (ReplayFast.packedGroup 6 0x504cb2580a5060216144e484cb1cd6361c73fc00729f939ae52c800712a538fe36088549b532b8c8a48ae496d72ef403a8ade8fe736a4442888111462fa40808d8d0fe62daa71ed3a5177936a64408da9114523064608bcf15622a9c5598881110a1c343b287b30e5e139c5559365112a2ad442a95c51a3638c635890ae9a9303fc6a44e0f8d6a1b9a6e5d0bd088e1fd42898f990c8536966d2919a9b7f2f1c03f48c19b7e4a646e58dbf118219543368de108ae11641e54de1a96204041cd839704720f9a460cdcb22f236fc95088c11bc20404a588447217a2b9c03a8df18af23f926f0cae700ea18fc32186f1203a19f26dfcdbf1b96228c8bc4dcb96162adc23690e91b7f41848924b6b81fe469432191570042434c12693fe918323045b58101178a511444285131f3136a63f5916e9b43111c6cecbfd11022fa44514d8d8cc618fa6a4c50d200534ee55a815b156134be4408b71088e3f92696c5750135330e5fa9299075e330c67ed3a5111e33de96783bd11c9330e22390c2997b0ee495b8ab6991f4a64a4c88a326ca21f42d6945482d70024228816b1109148e3648522991b07ec32b906c98eb06ec8f54c3d83ba30a22d2cc070bca000c34085a524d5301e31f86430de2169433e480b9a0e144c96b446988d2202a5bbcaf915ee22a457d4b758ffa1a7603f863f03462212144cc45161e0a2434e8b231c8e2c2a591c07d00f652c4599844110951a7603d8b23161652c4220869c964731149c98289913207ec14449e9a90a0fcc54b419b977a27a40cd8453111e2f74358867d0af21e8a0cdc19b111d2bce2818db09427000c5b984088ba32214a5887e702e64b1c2e88d9f24e5066e5de86b10d7219f4340819b0aaa1e8e8658d8715c51556a58892d28d9066e44286810cfa284ca5887e90afe16043d1816d0336048c14880170c8615242aa82630eb5284e2b18087257e432cae28ae2940722dc4aa4305860a0e924f4c8a3186e260643e888105fa19f43408b7129ed25660af8b0b15922c1492c8ad8834317f47208b83034217443834911804239045c1807b0b05233e0808ffd0ef2343c289850b00fe026c12f8c8c908b329c57e4763a3822bfa311c79f0f3620442b4457da48a026a24fd5251fca0e721dac5790f5d05ae1d7809d218629d41df8a5a81871b4c598408188760a64039cceb1b3e49c2036c8050aba1932004ce6b162e020400483b522b6030c402806d00e64b3c44540c380da01cc04080091cd62c5c0b58f3d151a3f6c0618b1282d701cc0368b17010202ac58992cf15fa2b9c54689bd00120ed409284891cd605ac3c18911261a35cc84a845f17b90feeb8e87aa80e701b458b8081075e39ac1da8bf303f601ccb8a849f16262a341fd923b0df50fee44d928f24ee367a039c06d162e39ac1da800901020fec0398b13112e02ac1ab8fe90f065d546818e7f119e45cc509930687f72c5c03683b5024a12242be8aa30c461d8c040806d00120ed47358b17075e2fccb8a922707f6367ca458fe88ec72b9c360932115f9188e03680728afb01b490844b1a12a25ba175c5810f5506fe5a789ca82d70d5c42d80ab16260d5c5468fc102d601ec2fb86fb06ae367c71f94e3108a532a0b5cfc12a6221143d5408180da0bac1da8e6b162e0ebc0b5864d037e2b9c0408ad9061e240c57e430f8cb238dc3bf805303f612c47ea408180da0ed473582eb0afa06fc573877f02d6057c79e8b13161e014c58b83af1a36329c1878afd0d6207ec32d86230e0a49b48d98081249506fe036816b1e7a2c3c1da8e6b05d62c5c1d78cbf019e4b3a0b5c06d0afa2c4c58783b51cd60bac0298b17075e06fc0fd865b1faa46cc0e681cf2a9e1c0c2ff876312221f1c3bf808129c205ac03f476385d60ed47358b17075e033a0dfc06d0afa2c4c58783b51cd60bac0298009162e0ebc57e87630cb23f1448887c70efe45440e2886f0d160a6434081bf002d1d8e0368afd15ce15f45898a8d1a5a184434d87630c6115f658b806d076a0024175857d259e01b458b83b505d600242be92c31c85220e6138aa28afb2264b6f96e50bfe114a175c06d02620bac57e8b17001215f2425c2990af247fc001867d03961dca175c13100da2c3c0048b170db64b0c425888508a6445c58585790f56000c175867c909701b436d813100124b0c34ed72715451a662bf8d9e8c3f1a7434c8437116e2492144c657251504c60368a8d00120ed47358b170512187c402864d0dee24445898b0f0f8e2b9c098855d279d1bde3bc87ab0e8224c4996461f851201b45878a8d00120ed47358b17075e1bdc441875d2cd6212c4468b1308c611cc23c847b154636fc30f49318cae18fc4b28c068c3f07ec4de89810ae61a4434b8ad912de272c32b861f0b6224c438145738ae654a433e48838dee0a240368b13161e2a3444190f9076a2c5c0fd806d162626f40048e6b075e470c445888d165e1ac42318aa3130225642ee812f0e0625bc32b86a51a5925662318981137a099c2448959140526060fd858b0d4648ec56c94e1181d256634b88330b9a057a441c06d16262c3c54689110f8e20cc58987c7159226f42f3884b10e210bc4b7812fa386222c097888c909743e458946f7851201b454683b5162e002473583af0dee01b45898b0f18da3cf214ec23b04be0a7237bcb1319ee) (q (ReplayFast.packedGroup 6 0x68c0ce81a98c86407400140158f4a0b1c2ed40118022195c00a81a9112a181438581f717d22e720d4c0150022195c0098009208213ac0d483f31da6497406b80fd1ece52c21f9cbe5205e4aba0d4c011002a410427581250026002436d8a7b15164504540911924ba2f9406b80fd2962103c91c84972e423b4ca7281a907e513ae008865709d60054008865724ba2f9431d923916ea140c44282fb05e21fcc07944919eb2371200ac01517ee0042224d01d0f5d00560088657002a12442248013125a358c3f096cb0cae497434e80f3057e1eb440292248923004c00480150022195c0928491274a387444686b1095a01d436389c7152d12b680f867c892312b4a5892390cae189c1648490802b004432b8015089213ae72a8c06889318ec82885130e724aba00ac0110cae395431d901d1d9619f2008c0150caa004444a8605209a426a008c01300220ff655b8ae7151a04461b0895314b5004600a90410026004408880150caa002436d84491da64e9475395d3244a4f1457680750ebe2a045558a97079246f42088c7907f9112631f85e509d6068c224810304ed13aea58933d00f209da008c111002a1954009863f0bca000c340857f0d621b4400b8e1d00225252088c0150caa004c72a863b0c7e17947784015822250ac44a917b002a2adc0e58c33130100569d280131da600249e2888f17c21ac44c0807515da1b1c5408aab15c62a5c0d894a322ba3b1420889c902160054456411182224a840099340822313ac0888555125a103c3f080130a9e3b4c9d2922500ea20147eb8a968a9f002498f854e8aab004c27581110db61554207966b00124c7c2a793a52ba63a9c03a86f115022aac03480670f920ff22a7c40f24722d542c586f1243e490c2a7858b07d21e2c30c91530d8244b44028315086655ac48685a12c721eaa378caed00ea52945f0884915551556b35801300124c7c275811110d652c4440888503061ecc37893a503061b6c31285550de2487c31f86fd034a05642a7861922a61b04896867308663f3c49f86ae8de357545768075294a223c4468a8115561b1c21983c92946042c277455581ae179499e93c1099642dc00495d515da01d4a52888f111a2a0436384331d2a2da4a5144eb9caa04421aecd7b23750446009811106ba24b43f080111c3a489435888050d021eb40ce82ef08b50d76009835d0022387435886810cfa1794a35435d82222204a58835d1c3a1ac434085550cf90d769638173203a49ac3404111802604441ae840f00224e942d28bc510fa1f9c0ac89e9274a3a9c6c384ea8b4b068c0ce8ef10c850d76088801300ae0f8c44088850b4a2f143fb87e70bca05cc1488643274a1bc428587390e7e19f42c280a506ba0a947538d8727711f9e3408ef124d50446009811100224e947538d8709d62b8a008d2390b4a2dc4008901700050446b358013110222143d987e7274a3a9c9648d8702222b8a3f3c5a50ffa0b543d983e92cd61f9c53d8ab115562a9c55a8ab31e361c3459c82272e3e442c08887f185662e023f3cda90fce29f4525811329651f9eb3585a50ffa0bc43d9964b02230444275ca8914ae044c0ab94a282235754705870d111a2f846c384eb0e62204c7ac91f314b2089c08841cba506296a0c0c4671535004e0c090bd1986111c9d2801322f2228c5b587e70af219f400181cb29c61eaa009c181088e4e946618b6b030242f400980ff1b96111c6478c6b0c861fc45d88d2fa7b619f2661d29900250fbe1f7867898d7301c6f8863e987b119c5504849892a212424b4aed80ea293a424c1d718790b3e5768aae852b2c0c5508b09052a2b92009c2cf22f2212445188270f160604223840f198631ac9d28bbd1c3a57b455786c700262f7a635c849059e45e44518181217a11644afc5790cfa000c0e5895e909306041678849285642f42c58459088e330c9d28ea7263e22345f08075100a203c5558a9713c22d4c1538fc6909342f422385791fca2122167c181088e4e942078cc3059e3b4470e8bdd11ca3ef45274c07957e18fa167d061030242f422393a5198606bc4248abf1fca34bcb7f86f10aea1a0404d95e525ca095405082ce9093190c60390ba8507291c6a58a96816f02dc3cf4181850652640c04549a2a6222c35a8ade850706046f08f0318d6212431f86430a920e6c1cb83e705061d6a781cf0325713bc60018ef10d013c0e32a863e9bc304046f08e7fa0864ae272ace3f1c8b36a45554de1830204041e581810caa19b411e9233110a08f41789292957f3f9472a863a8fe73914a0980a50a2916364338676852b1864b5e4269873608f41cd8243277506063f9892d110a45e43ed88a3253252c408087b300f2060c03d8cc306e6378431f8643241a1bf4378901d09be069433e829502b2139cb3593a51d4e060405082cb2bba20149da883510661cdc6b295e505be1cbc1348ca510c616342cb8676852b2ab463793bb05060a5455f875a9cd72a6c6bc8d0a96e73ac478d888a835f06bc5598aab1a362ad20d7cb7315c62b940d78a9696e71b0403a8eb126e6346c55048c18af64e2a3f9c7f31182330c44290611ea65c0494c966b0f6635646d488550d921b2c3588e3f0cfa1a0480e8b730b4e190c73593a525ca028c2c284cb1d4e361ca728e7f13913a9eb9f8aa09cd736a442a86c90d96) (ReplayFast.packedGroup 6 0x2b9496e89b72222330451588650b0e2232515cb032cd62b1c4dc8cb91d7e50cc83e87d68b0f161c4f4ce270b552126432836106d650cc74b45ab975a2052030c6db002201842d58ac516122a7c56a937316162f8455994e5111a1dac44789b51ac23ab41b487511396192c4f489c709e61054424464ba222192c824841293d32f84a728e231396184c7e58d19082526be4fb886890f73c8c6338ffb10ca3db44fb47f18d265b1a2d5c0610b56171e403922489d713ac09f45ab80224b745728ab5187a223c36586c9111a204c4e584eb954226e46fa83692b16404c8058ef485f305cc91f401b80362b4c53f870d021b2ce41178227074d040e56b8b0916061c3417c4061a48e01842d5876b154e452456240619caa004408686db0b56171c0818a8915662b145718d6f29ca442c46388f7156635bc03089b502ae483ca5185390c96531482484228207391400885ab17de040c91a8d8708c61884442840f021a171c8858611197e361c0dd800922820d840d89013201613ac1c24621978a21ec22445c7ab7a308455445ab802204345848ae515ae4b74abe837889d7272c06f81bc86f32ad46b789b9151647cc1b081b1202604548058ee0855713ac5fe410d82063954008844717fa1fdc5e28173269e422c93c8d35072a03ec1f3410387d21b6c008886b0206043201bd66b0e6232e401b410d8556494458b85c7021a05245cd861305f2219478c870d23521b04abe8ab3231e285c0e0896e85f30be4434803719720de465d410dacd6494458b85ab10ca1c349e28ab3158a2c2456a80610219171e155966b24a226c45588b0115862b845818ad31e3a3f9c6b7957d29ca0184b3c8e928b570be47db80371e9632e427b802b05ce4ac49ab86110b3e18a44ab42f9acd61cc4117822705f20e9c5628c6715a90e9e65f8d87100e15b40dd87f085f33afc56b42ab960a2c2c5648b0f04222b620a4cad515ae346c5664143a91a04148554103888e22143d980112cd60dcc079810310c6219478c870d15662b140ab8b0915aa32ec6b083a7221a444409f8b5f022a39c2081c0112cd603cc22388850f661cc41108e55072a44840818ecb2e02111c44280110292050c38185ab0c12171c33e4149a32e523494d410382921982079cab116024524581401180222adc4d7810280271f84310401185f200444d78aaf1c7a0be44d78a910022004c53d8b1705560d8c07989e90fd61e0c442840f1b7127a6079801111463ad44c086b116e526be00880f3246a27a4451402f86ca00ba1a0d0e706811886442840f2472144c80342f9802203cc3108feb044226bc4f482f918e6284671e8a9a93d303cc3f5917e935f03cc31087eb122a004c0088a85255e29e42338bbd05f31dd43f5918b1fd6245404388852c0a0be42d2819d24de205c340954301661d6a310c01101e6228c75a92350c42119c0cd8e6a8c432a6c54f8aa1100e344444586b11301173e2e785828a9f2b9457089a51e322b8c958886902b63b141d08621044e43421f9c0d70799040e5518011206103ce0098011020603cc29a83f30a9e2dac2a48147062a26bc5488aab06c611dc68f86191ec221a44e4893909b126be18a88891d622a5c68f86191ec2210e005906687e7040c1f947f38b022bca1f9c01100263874358813b11ca4ea434084672911081e386941c8207040c0088b6b040e0fca3f3c3151112186470c86fd98ea2f644e489392312002e00584d51455081e0088b6b0a920c5444483e901e614d422d861918ea2f640498971040e1e2ca5f90631145081e103920e88b7306455542078c32419c005820687e715244449556840f159c5154103802203cc1038cdd07e6004c22d9239089614345f286430bca040c7f1445b9cfe11260b9840687e752fc45187db110a1bc491c420780261ac434081731cfe48e42868b66840340747f241a395ee1d9456040f983622f7a079c0f901e600440c0d3a516d5051e0c08aae81f303e407981a30022004c8eb87db110a103c1f9845b1aa60bbc17c84490c8618ec06b8663028e05245a98843054a408498b8a79162e0e2a07cc01101e6301c33181a301f2190c80e8d2e81f3004c0088b17180e18e407e8be91c3a04ec9d48363040d03ce0d1801104021f6c442923908961bc45b5854908c6201495d80f301f2190a079ce5901e6198c31d80f9a03a03e2378c57908aa000a100c011224a0804378864309ce00440098b1716d615244448e6f241e4a7438687e70eca1ccc70587b3110a103c37e8379183231023f3d21515811bc60088013162e08045b585491112035c37880fd1cfe103c37e46f181ae004400982010cc618ec2738b17263e2dac2a48889062a39bc6fc82cf1f92483c4d7928d242a3b0440895f112ce1a345084201802600440d1862717d239fc378863f0c86198c80e8ef11ba619f4100817902f6550cadb80d325b61ebe3be87a48de300443138e7f081e004c06b86f1203a19f43588b170df91bc606b8b170de21bf23d2c25f0eb51bf64478b4522811bc6a6a813a8cdf198c2f28ef10c75189e0b98ef129b9068e3138011114619bc440887d1666068c0ce8643203a19fc70e466f80263cca313c011114652fc72a8011114652fc76589808bb7179420545558d822aac54b8f190822119c744866f13d1153e54086c11da913ae0b98bc487e7))))) (q (q (q (ReplayFast.packedGroup 6 0x442a98aef17d31d7c5b8cab11e3a342c54e4aef86e6171c4da8ab315aa2c045718a9f26e61844447957d22fa1b2c65089cb1ac223f4888841300d213e48898b710e6d16de9b18d868b2b201c44588a9106616dc2ca85ed128e57140d7893d283d154e10d8b0916061c345508ae50022325456b401b9f5e4b3400d8ab716162c148f88a74803739b400d855315662c045448a7119020f24870822d115e13c443287111cd20e1a2a9c8072a2a20d4577833b0aa61eeeb3383a6866b1c3459c421b80c21b6c008821b021a0cd43dccf7b15c90cd610d886b00221b6c030810d2a2e2c5c7a58fb70a6a0cd45f4815f16023c743dd87b9228655f4a72959b139625ec88781c101ce23f44a3838b06ca17b4853823297d32f3430887b50f961f243148bb5aafa53946b7959c866b2f343088b0916061f043df90911bd618a4134c96712ae1b04946410d87d2491c1348ae315ca2b8478c8a810ebe0432134ca3104d22aa45598ab114f618447468d3b0ebe0d9411783a684d328c429a80f30ebe2ed400d8611106a20cc8a18335222609a200dc01b15a92ed65f795bd1eb22c5c277c75f07921844407880d2cce35bc21989c912f60f1407380df09dd28c65848ad72d662c0a4f8d15315c909a638b89aa84372ff4923821b1e362acc55a8ab104d2118c6d2421b88da086a134cf1b1119086e3d980610a6a1b6c008821b04d23ebc80a8bef197a115c30887171b0e03cc8888a711b022ec469f880f222625ec280c94717d109a66bd8447002214040a1912104d2422c11c807f2a6e36a471f817b0b5a36c2280c77f07ba4c24029839524fa422c17d80f1146214b42808bb488af56f4610421b802226e45848ad716062b9496e870d04363ebc539888f0e620f4c365822b1932223488891848437004456b870d13720dcc1338df519262ec41b5836d17b222344098b63139623ec0de84f10e6a41f4118406180c2115c10d8ab700224a8457387e1161e2da4a9d877914ea0cf45518885081e27c25b4c07516d1115e10d92a108ad2e4e43494791725115e10d8ae700ea115a22cc3af20f9115e10d801100c22c3c56c966b2cd22c145738cc31546115c546866908b21f243e5801115b22b9c5468611137a1b6c435863301ce255c31744598e5e2b9c6618ab7221634ca22bcae719862a8c55b8db908b2115ca3a84dc9b7300445878ad92cd659a45828ae7198622143d98db9154632848858cbd0e5e1c44387837b1d5936e6133910b156e1cbc699c70f0e222a8c6b794e513920dec5d394cf2009330e03a824a90f71de4a9d464b8bce167c41e444b8af2511216fc3bd1ab9092e6e991d91986137436886cf089605ccb2c421b80c2192c55382df04364e94030864b154e0b7c5b4824b22a62aaa125c0110496086e3f08011111a223c40286b10f561eb49968fdd05da086c6dc807515550b7e0088aa9156a266436d886b156221ec16f8a9108ee372c5558ca109ee1dac308910b1982454c6998d1912f624fc3558d511ea9372e23b8ab500222aa44cc888908662aac10bc6112012332c65d917d042d0b7e558887b00222aa455a84f70ed6266423c847b1be2222c6e58be50c261b1468c897b12ce354441a82df1e4537c623d8011155226644448aab1bc31844199487b9556004455484f7156a1dac4cc878b0c22442c03a8cbb1a322234447912d101e10cc358897b1216330c6a8887b1521092e3f08463100a39643d586d323b24cb45e98fdd0e821de4125464b88da192a6e9c823104320845158c8e9b971ac46614dc589ee18448858d1912f6354462c4a2b8da2005a325ca2b00c20044325888d0fc220143d687ab265a3f74176892d081e086c93a888f0d6236e403a8d0714d136e63f082eb09ba048c340464b8c9622326b1cc5918521f2c6a9d1651075330e64791d91689323e411882118f3005c0bc8680988300c424d4c078db6388a5fbc61317ca105420984970d2606343184be99aa22d525f2c61309f240fa5aac5ed185220f2325c01100c228ac5aa966b0c952e7627b8b5d0a8a34642f386aa96e334fc118464b8022203436d8b71175a10cc5ce89b1153a2b0c57083691d620ef4325958a975b0ef42a0cbb10a812e76407880d086627245d38b9d15262af41b49521077a357464991111922533a5b8c805175a2b8403a91d9168a1374358844b1b7a2dc452a4bad900a2eb4b8c81a723b22d1426e86cf089605cca5a801697631b2c71a4bad901e203440286db08662e7455e807523b230dc5a24b9d877a25ec5ba84f712f6269471186131f963464614896f1c52354424a8761090d2dd65f78611222232ec6a886f513ee319a26ecb3309b92d5656983bd13422014566807516aa2a541b48ead138635bc434811513ee10ca5aad1d9168a1ac436886cf1b7a005c52682c719d6484c5aa8b7183ee03ba5a2c67d0af2160491c807f253605cc99e4a2b80c200445a28aa1187a28ac3f08d0b100a1eac9968fdd044231cc5459445294a15e2515cb45187a2a8400880610f1621ac56b8be11a16223c6fa8ead145606e42d54b45a43e2d140304b67859246da5a2c0111bea2d14446880516cd2da63f0938d110a10d42bc923896cf1f843d5932d125a2ff47ee840f2bc62a2a5a2c78b10d62d12515cb03158e0c24713911510ca219c5158b5c968b2b1c56b8b0309ee) (ReplayFast.packedGroup 6 0x4412584ef98362b3226ec06121965aaa125c01b00c2228c75a806115f600445688aaf00362bdc277888d028e2234231924d11161ac423894e50ebe26b456f85491b8a55f41258183191e1372277c06115f62bdc0088aaf2aae1d7c1de846d101e203456889ad2d222b7c89684ef027e25ec5ba401b8036491a443c88711512256ade94108037018400d936c910f44c4ae2487f95123aac542482f8ebe0f24a7284db17ae599c3dcc9cb13de27fcaa446938f762be2314c44710fd006e03088a3246a18a403088a300221a4c5fe8887081e48e42c58717162e04340818a5100365bec3dc86111fde20bc58483c9176920be35c87c119a6259a349c62900c200443d98d7b0d26006a38bcaf716062c049048ae0821b3c6c9ce41039eb204ec445401b87d2006c13384910012086c7c980f31b521844081810d146239e47f783c90ebe1c5c6b88b1e82071844ac4966b2b86040c73c8fef1a2e1ae4638469380c23682314c0610022022656a808915a117fe43494790e6917661b1841120be31ca2aac6130d26551a20ac6132e322f948be8be1111a1c344098b6310d227244e58371115a105427884951a32382c17189668aa713dc4d94527952a26ec56644e1ae32067687a8bde80c30674a15806088af3b4c004922517c2115c55485871555115e769800908ae2eb44f44457952a2edc53f44138efa499a0cec061173e06721f7cad50e1a2b4a177c707055707f4340419d833a0aac0308e1d05de1ac444a898085df155473742aba2f6018210dcaa915662ac4555968314f5067683080608237444c8b240618436018408d800917ea559465e411b82362c3c57392a10556361c585807504361f8455b8061110a0bbc85e92eb0f0a58140ce83b998661a02177c5ff0a1e154a155d2a104362da4923411b8556086c08d87e100c2489470e88050d621eac3d682ef0eee54fc6eb84e1013202942c142ef8fc21eb43d588850af20bbc9df807e8557046c10d87e100c23b5c28792d08237086c030811b1e362acc55a8aab1a3648946c3923508c618841f7411b8436018436d82ab035e489400893a508ae13ac403880d101e0ee43bb89b515c62a7cb0b861117620da408d843310d2060c475890b082634346ae854300d2084c15a44eb96122b9496e8aa106d243d427542ab9caa0aaa1bcc59b12ad0aae030821b0eee0aac1bc86db00220ee461044f99b0e118c31043ef910a56e476b43b9ab7a201c406880f1eb22b8c0ab956906c22ec44e48ba7038214e48ae8c9109a90aae223961705562ff45e9934f292a1fd45f18337004216143424379843601843bb801116122b5c57292dd243e55f444694a518320de440282ab17fa1ac422396170d0a4d3c20587f509c61e9410e921885bf126c8fd84968497358c3e48c588437092c16f8ab71546342c16f8ae70496086c4028ab71546119c030807507de4c045468b5517ea52bc1dc43ef961e203c406801115b2184458282c3154645f4434958b0e1e0dea16fc24b244a092c030801107de2b4c57086111606203c4068a9d26c62ac429a86db1ade3ac4219897b11ae23c449d82df105e0ef41b48c9309b219448888953298a126a16fc09312122ac44d882df077a444420942df8c222ac4b518d8b1a7e0da416f886909ab084c12d43ef900a092c10d80610a6a00443148aa9156a2aac5488611101a203c896843311ae24ec1f784f9162e4adc5fa94af16a90fbe5558aa90c221b0403a8e1909b2149ca7c84d507dd13e6555899906d23ab42ec94f889df10cc47e86c9101e25ec44491111aa213bc27c4629849600443148ae5159a0ef454b8467101e20344d28bad08662fdc603462984361e2c6b786290ebe37d45508c3d20fe2f7a314c01117de35bc10d89f3101a203c219897b15de0dcc58b8b450c2218a42774b45968a2a52577c3bd15dd13e64bd89471aa213e25aacb3309ba01f4a224aef843627cc5b88d6f00c214d436d880f101a25ec4a3843311fa00445f793a51c3a44448de84f996aa13e46c587370e5e1c445774b719ade10cc0088a95077a2fbc5a2c369138634342ec886893e735bc3c58aa1187a2f7c18982de889b16646a9424b889a2b9c10d824b0c6b4a8403a444d843611345588aab00222aa4308899904961b042cad12d1bc1154e2bc85ae889b30842a983e90436018429a880d101e165431a89f315c2184412586c11efe5c6403a88d700161132314c6291aa127ce3af880f101a092c30997190866024c48496d3134a2a0458b909113e629a411693e913ee45dc0de49f384ce096c8ae463580222b34b69824a8b2b086c2ca86352da62b8231ac55313e6086c2ca80610a6a1b6c5fe87b31666060c407880d2e3225ec3af86131ab2140427c868f0e6e58d431a49f38436165400885b7ada62b322a9c21b00222b9496e855322a6092a2cac44717fa52c43f48173168a525429b86cf002d154e5728f611ade1e2c12585ab08de529210dc21b00c21b6c008855327ce16545f496b88b2b2dc429a8cc30b6e2acc7db85948b6f16dc56a8ae315122a7c9b98b170822223c36089f31a1516de66185350b6d330e58492dd151659245504aef907a34fc19d82308b6f1ed42ca455384364f9c10d8aef0aa61ee40088f4b1f6e2fbcabe94e51ade25ec66185b71601330e3da8d5126e635848884aef8436)) (q (ReplayFast.packedGroup 6 0x3aba577c4f719762b3e71480df171528c6008848910d6037c9f4838505ca10da510cad514fe04a4959438190d2272c4bd89c913ee38a41c093e8942f2b54a838d8694232e2c4b349f195ca1b0456b89f100ea3dfc66583150b8606dc2d549f3997e38c4ae249af94fe1844540420780223de410348d99ef20042257c613095d191e650875108e638245978ead1c4610cc08a8647135d081e4f982070a6a228c46c8011113200445088bfb2d61284600489bb14223b4c50b92d5138637a250bc8691d1a3c647ad8ad513f7442c4fd4a1197f600424fdc36117621d7c64991c32cce1c3c4e48939115a136408a803293e7228c46c801116064b7454583611d1a3de4584420780223de410349ef822a1ada4d9ca7f15021b041994981945219f2103c8d91146494410389bb130226cc0a4861306c221a478c8d1b18ea1b041998b00930327bc8b886b1002222644c049ef944200424f4ccbf1b0e1ac4231867d166a54da103cb0316124b741034295852a59c477391710d822b8a4d9c88f0d822b34b208ae2927728349dc8a9d1d0e056a473cfaf1606382c58448d991b2238e627801091b321f4008889917f63de44518ed311b2238c473918715c5239e7698ee711c72a7454f91ab152d23667698b03161246ac57248a397b60042440c8a9100e4ed243ec01111322fec7bc887d189e220417e953708a63f9489e46e183023cd4763411991c6272c08c930e82c7058c33c45ff90d2168e1b38ced0b45116673485e9070d112e1f39138888f3cd4309862f09e242447638180828f39d42d540618d0e011e30986b50fb5006e2368b6a8023112c00d814700c200443708459088e2adc0238afc888f11cc22383bd177a2aba223c78b104e111c35a8aaf06d217fa370c78b104e1b84223c4472aae184c34387dba8d228fa370c0090f16209c35a8aaf150a0d842ffc46d09c1116622580611422006c22c81468bdf1ad473345e3921e207c04c444b88964a84447844b0bc5115e4ff89ca88970044225801b028e1f6c3c58827102e1eb415385ef274a115a2f7c14700361f6c40b87ab0af20bac22a8ceb1b9248e42038be3253513be3a88e2288b31f6c5fe444b8036051c3ed8817089643520a3c14700c244921e2d105156d078e47581818c26078a0a3c3c500c206041e280610022111c309801b028e1fac03080111fd6340c1108bfd09ce18bc3438acf110a591c542444795a2479455443c5878a018457c815717ba2b8a1e2c3c5028e111c9d2886500361fac03092251c3a1e5cb6e93a8888f006c3f5806117fa2c5c1e387eb1fd60884659909c878f29ec7e88a84878b0f1400d814700c23fac11083c7088e1164555956914f5116658b8c1909b61ae435e813b08da15341b0939913a62232223c3c700361fac7fe806108b2111c472445997fa3872223cc1d0d7229a4236922d210e27fc4348bfd13c10f1e00d87eb00c20044557846d2aae22345f08813078e2a14ab4971f18050f1eb48886906d22ff454d43c580222aa4030837789de2b420a3c377028e16521bbc1470bc50dbe1858cce84971c343e0824a83c718c4915906a828f078c558814700c22abc0088aa913322d3c6f0845a849708ac39841e39832051e0a386b500c2399a0edc9ff10d1051e0a386b915c63c6435c89a500222b34570806111ca1afc35e801b03c62c5c09d824b03b6342c44693a908c611bc4e4897b21fa259c50b87c110ce00bc27885fe83b7239458b813b0d72269435f86bd104e204c4448b63118e272c48b88e703b61d943b383c705be1b7c79a811918f9078e35c8ae100c223941b781e318410dbe0308cf683c71af435f881316c6245c46c89cb11120dcc35c89a500222b3403088e50036209c0ed876705be07840f186df0a9a03a424941db928e326418389fb12ce26cc0ed85ef092e13dc9fa43078f8241f4398414780c22be40308adf15ee1c340088ad1060e051ca418c92828f0184183814715362bdc446806115be1b2c364801115a22abc4098b63012627244848cf72222253c0308adf0e1a004456889ad0036209c4358c9306e20dbc456845909e242f4660858b0d550c1e0308adf0d961b24008969115ee1c345688aaf135a21ac1838377162e2a146498365111a118c23790fd118e27244bd8955005e0f1427880e70d5633021bbc061088e2234231840702e63672183c06115be1b2c36480112d221c345688aaf135a204c5b188890126272447889090dc22c5c5428c9306ca0f1488880e506ee0c1a370c44700c2004400d882710d611640c18d9c88b3245c4788adf2d221c345688aaf135a11643b38cf719260b7c1b581e704b6044c8e64459929e1c344348c9912ce1aac3e0951b08b21cc22f1c061259d006e030801b259e006c2cacc19156d092ea6095488037006c03088a31d6a092a26ec7e10f5a1eac4f2932d1fb9108e04286e68497092c030801115522ac44cc88e5155618442ca424b8dc2092c49d84dd00c2108c95f920a8847006c03088a30ebe45e458b84230d7a178cab644239de6307490586bf1f8611b4211402b805a00a401591a1132126ee7c989908dc31374125893b0dc2306c57046e1983a203c406824b0dc21f2c3e4882b2ade10cc4d9c1db105f27ec37646e180c2092c00d88a30ebe459c1de9179183220bc7e144239f72108c61486e09277) (q (ReplayFast.packedGroup 6 0x10e488f948b1b3d09f6103801503b60e0413e861b8c362ccc961461b802211041be45ef86c2599c4ff954910d228c44fb427d8ebe00ac1f481252486078c8e18b4f02de299c1998a7e82df1ad4ab5801108820494244888516661fa40c181f51f2205bc13e8983099630148338abc87031d7c1f481250022122443589ad14da0d6c5428361045a0ccc4068beb10661f24181435b86b60042199d1c30ebe0044244886b06c25c7c11683cd12f642240c9891f086e0b846a8806904fe20f477b853b1741076e0088441002a076ca56800883b70a6c3af83e9002a00440ed81e302523a14015833283c71ad40f1433380220f7c1338441024a081c14d819b0d6a4d64442956b166638dc0fa8f9102de2af4265906683b700442208015295a081c8e18a8506c25c7c56f910b13960a6c4d6810b93de27dc74f4023ae3e0d848e1875f0d8a2f942aa86130701005600a8207023e00541038023012f543454e4023812e3934103801506664c7c01185d1165e3abc756836908e6309c88d89c7086637640858a6913ee095c0ed41e38d0e2d3c0f1834a8667025c7268207002a470c011819b17ae2d3c23989cb132a298452393a9152e35d466386490c361874199402394a62a6c4528ade802b025c7268207002a008c5848a592a7229cc1038afb169e26e40cd847911f22b944458d75198e204410ac6490c36187457a4023802a081c2f78023002a0044103821507fe2b5457c8a57137e2b8a3dac6130d0e2ffa1ffcd87100e118c8ce8b80842b025c1038023002a0fa47d780110c4a040c10a819b08c62cc488f8439224604043da86b10d6a0ffc33e47b59c9a32fc4da8a5715c64f446ba861b0c3a19241a5833384ae06f210acaf92df60cd41258225074d040e5368a71197e201cae288a90f6a2f5c35a8a271711008e00a83e9012e3934008848910d60f9408189b916062c245398a8b259a008c1168f3a8207025c1038faf002a59141f48e4d0022040c51089bb03b21afc35e82151e3a2c0452a8a8714de2234072967308f2229c3dc42159f5e08547ac951715124a8c52f8f5b23861e6459c879b049608944a142158f7629c410a8a568207025c10380152c8a00442208e4d0336040c4dd83330bdf38cc5804333866622144f987b314e2295c57190e10d72218c663433388f611e435a887f2486344465f834b06c225ec6ff8a71079a45a450a4015840e00542f7829a802b005414d41818c222d3c1994015812e081c00a878b07d255ac447846313da06044488ad693db0044598924d020a08d2448ce4d2486256c447931f03022afc5698a7f14ce29346ed834b08f60d847c7897b13ee285200ac2070536005452c8afb0e5b352c5724015840e004474280971f5e189422088850f66005429a81df06962bac6d68add08ae29546a58ae088af08b477b96231b05077e5298cf915bd074e7578ead06d211cc396409796e2081c04b89bb03a6077c8b88b750d721afc35e869308ae37a42e84693942e2b5a0efc1d3012e081c00489bb00220fa4094869303be1ae435f86bd08ae040c57192bf21da1eea22bc00916062c245458a590e1a0d84072886903623a5422b47bb8f6a28d43dd41df937600240ec8b0316122a2c52c83611122039451c90f119ca077c44582e5102227b20ecc9bb00120044244886b197e295c5448361112228e467281df05ca187c0ec469395ee2bec57c96fb150a1d7c51a869283a7025c10380091376099c5cf8ed303a6135ca9c85d119422cbc88d8bd713922e9c3a6813b257e43b435c8889159a5794b33825a974b0b9430f4abf95a2184c55f4b9f8f16025c103801107d204a40c0829a96df4ec463c41818c262afc34386b528d2011c0c0888b11d610ca55fc00915ee294c5428b6f06c243ac6724145a2e21ae40a248cd953a2a546338a928ba34ea498d44d795ee2bec3238a9a8537004422085d08403081c8b88b7505364ea204bc4d7012e08041038b71001226ec7698409119a4afc9d4829b0c8d23365b880091da6222c447877f0a9d183e3408e3b2de1153e7049347119a2a5a26bc097040e074a1aed1710d6a2dd204bc011012e08041038011001226ec1ae854f2586040c26b8ae514b2432c0898c871aea222c12a851f0efe516a26bc7b313d22be45808a5715c61d7c1b087510226321c35c8d75198e222c21988ab09ae18740de454f840e0fa429a86250a922dac0818d7911121f9c1b0854e86bb0044220835d0ba317449c794b086bb081c100854916d62014231801108823964a589127080e02c4579816e840308041ae440995f62a8414dc47303350a0e4fb872e8403081c3318015033e074e2a48b6b11124c147048282833f18ec100863e823f432c9d94015840e198c0088441157e15245b58683100a118c8ec8885052218ec31f94b10536455c204901d033e183c26f811f03a6005255fc01108821744256435d96e2081c331863f06ba0a5455f435da58618ec1ae863e96eb4d4454d4b71812e00425b4d3fb1dd928865108ad291eb004444c88f4840f0044627820696ab00442288ba48d1f27244e588ad12de1a3c79a40cf87be033a188c311187d2d165448ee714f1224e3b68a6088330edc360847306c2404c80585551cee224c72789ef193a204420c8de4963f45c43608acf95c63b9c54b4669959e18ca26ac66909aa) (ReplayFast.packedGroup 6 0x1dac513883d01ae0e1440782e1188e187c27986368403042c0098015040e078e57c8b752586066e27c923482170054009829b1da60024064803f040e042c8108a79033624b4008840f08a60e0c2878a4083370a6c26e874b2a75042e008819b053621ea064c03f002a3f1400980150192081c10092c30c4e2f12064c011066a24b422985130af230c2009c2070026032457d8ad702162c2434386130d6a2a2c4dc8e0906c251a48098ec50dc1042e10380c915f6004c56b86870f16011a064c3330026081c085902101921ad465f81e315a9032606483338026042c00a84d7002a1f84103810b20420d6a085c10b002600fc00a801106f2122409286b50666014c3c281490daa411a1bcc0c90217005401f80110216066e71087850701042e1038013002a21ec3f092c28027042c54583b706c2081c00a8afb00262c2435a89b91116223c409881108f63b144e48ae513de186480988ac8217042c064803f024a00540088489010e1ad40cd8d108217042c00a820700221f842a488050f5a27948378fdc8217042c35a8015066a021c01f812500221224199c88b0337203c40695c9180a338c44781ad0322260a085c015066a03261038d790a9100fe064803f040e54e2064c03f040e005457d80110812066c2208463019222142248bc481931cb452c4013866a2f3c545801327b900fe00a8207007e042c19980c906f20e9c8b886b922e2174423987a2874f00442288071228a12942038173178a4b0a1bccaf916ea361c03884630c424b0a199c01102160766228892d0029042e103803f0666393498f8015002212244359021074e042c1bc81d90d7e1af435c87a31f862a5c7958ae3149e29a456687fb08c611e444480e523ce4e64b3988a70c42272c110861f13fe3cc20ecccbf03b22b521bcc3a7040e00fc435837882170e9c103803f066621fc0858ad10aaa393498f8af914a635e45368ad11a460d8487891c301ca59cc9218ec5114e1a3a1d3c03f0666081c8108015074e24b414d840f2d3d0e9e00a87e1007e0ccc1039021074e135e35a888b100a3fc426e43a7840e0d6e9618a9a807f00545e78015010e00fc1038663019219bc31f40c98a9235e44038dff1a962b8a01fc333002a004486f82070eee198c810835b0336118c01f829b18d6423a01fc6630fc20f940088549100a1eb43d589e51fba5b9c28984530b061a7401f80a301910d6e5298adf1536044c35b829a866700545aa8267002a1c641038011091221ac4dd835b074e0de419986b50d721afc35e8fc315c6293c56687a308f23b9c40380e523ce4e644bd88d705ca23ec4a2861f046618dc38a8209283e1e821bcc9bb14a635e45428adf279a2b442a480e523ce4e64658910f05ca0de21d3c35b040e005404386630402005404382070022202c3fb8bc50fea0a44313942516d50d6e1038015066a1f84008877912ca0d6c14d953b07034bb4496435b802215244028dd7211d0cd63f0880b00210be6008844105f21a02199c01122e238240ec8128828b138c963410b8d6a344470481d92b7900de1f58d86802b081c01b811f002a00dc54e82072a19005601b8015040e0044085803d06660cd40a29588866b0ccc01b8200866700541ad810a84fb271c597416f95360da44d6816e82171d7c01b820700123b4c015816f021645c435a8201168a0ccc49d410b8216081c00a8125006e0024769875f005605bc435827d20424c5c9a18a6114f2422476e93e91cf255244348aef124d09f6103803700123b4c3af802b02de042c13e833384ce1d7c0158bd723861d444bd89cb1392247c4758ba703a629e42f78a9484fb1ad45de8e0903c6541a085c75f0012081c01580371da60054092816f17ae042c8108a61066629e2085c207033611cc00883df04ce081c09280090336042c3af802b1646114c9ac94b11c6e2a4a085c0090ebe00ac76986b5069611cc0858a9682df4c1456f86c109ad00de00a8011006e2c0c0b78b090e1a09f401e908d13f22b1c1108cb915ad09f601b8b0302de2c24386801108820054545836104fa2b5c6498ae484fb09f464f92cc84fb2c241038afb160600441ef88850f6609f427385ad2be21ff4563835105f6014c6cc427d802218ec0edc52515c905be01b8b03002a00440b7803d07b63a148468ac715ae30ec11084f701ae43ec65c416f806e0a6c3c5820702b72a2c57285490c3235c45ec81b10b5500de0b78037040e1c5a01bc16f002a04941038011006e076c01e83db211a27e461d822101ae056c5628ad504fa32e20edc3e900220024b2281db1442078c1c041db8ebe002401583e90c4a040c0ed89f315122f5c19941db801221fc9218332806f05bc00a801107be076c01e908d13f230ec110812901ae056c562803704fb218c65d41db82de0054004820707d2076c008875f0056110413e833502520e063af802b17ae470c5a7897b11ae272c48f89450bde221c544433580220f7c1338441024a081c0cd888513e6118c9ac8d7b14262b1432c8b35052109f60ed875f00560f7c13381250d6a34445de8cbf26b21f9c57141db8ebe2be46bc96fb150a28d45c0833504120e9a0b7c1db040e005430d820715ee0fa40b781e315a505be1038af715c21524407880d1ae205ba0edc01503b609f41c0800884fb076c00a827d0703004490d908d1666)))) (q (q (ReplayFast.packedGroup 6 0x2a3c5448a87132255f4054912d14fa00ec53d94371aa90c863b28aba8403004456d808b15a60fbc8708a672ca2440c2138a9502522aa20ecc67d0b024a6a054c011150e2a3c0458f5b18cd004e0048013160a2a3456c8a5b15ce269c55b80a9102e2e5453a8e2f2d5e2f2a0cfc43f033d02a67f4820080270044009881703b202a45698a4d15b62b3408989a706c22aa444d8005152a14e435b81290aba118c1f28a670fba23446e883cd247607e45d940a98022076400480a913620d6c58340a980220764009881700120c844dd91dd212a0d7407280a906c24e6474785e919250d76527942917622064ab440a99136002484a91dd1376205c8778335015232dc3d9913310de2af435195692e3e206219ac89b102e1dec3028d9b1fe632b41a7807f03f24b8c93b8a2a864300445748a5d2692044c19095d729450c860088a5d01ca0d8400883cd197629dc7178aca83b3004c0048991150e29fc5228a81135e044c3288bb11996147c4d986b1114a29e40ec8dd514f6450489d82552399076640b889b0aba0c847ca4013802207640098ad315aa0fbc5268adb159a1ef48708a6722062a544d381290435004e19a808b001221c44dd842d085e14ac351896700260d6e52a8ae10c22044c09a40138026295cb418a4e8027039474a89fd0c6630b40094335802258849a4941c83b300445478991150e3d6c5448a7f148a2a044d781d90116044ca1495d9091221c4649865106d20db41b58c2518ce0b6c199c5590f3d0be6462897f11590a6e6828a9083b3004458b931f151e29ec5438a8914fe2a040cdd437015735bcabe8d5481530044ad7855723ba2da498f82891d72425402d8ca3045a259c8968bd9287225ea009c8692bb20d941b38cec802300440098c4f0026228c19940719b3e005c0f984c2803f08b4386824b0e66351c1c384f508363e8ca4e40138022311400992cf015201c4008801f188a004c7428e42803f02a40388bcf015201c40088451015607640098b0f110a2c2c9028a5b13d2007c53a8aa302d74fdc57340ab85f22c2c57e86b503b24362038c01101521144055892d05f22c2c0388aa303b23b9c587407185f202ac56c8afd015201c40b5829b02b20cd40cd83a6866b1a1c7b7429b802211445e9908b094a3032055c2f9259e0be472180ab053602a417c801108a22b643da8afc81570be47f48b0b02be2c1405481d9161e445c00f8faf002211443988221211a0e541cd810517a612949fc81430c5102a617c801f00220ccc05480ab0fc20d6c97540a986660be457e8b0b03b22c3c32680a886670be45468361003e29d40048011160a0ccc0558b0f25d62b9c14d861909665074387871106690d6e8c08010866b2b9c885837b0d6d05ae00888970fd605aa199c2f9151a007c0ec8b0b1cb629d217cc1d900250a267a1822d1db9081e408888a835b1ad4445881112b61a1c30991c120d619c4a349013017e159c770416b9bf6004200fc1d9003e004c008816b1616313c009939282d7004c0b58ad9003e1c645738b0f002221ac4ea87e115fa4b3c3bc8d071aae35b4866810914b64b1456495451a3a0a6a0b5c01f00260cd458588e32725007e00982071e82007c3bf8013040e2bf400881ad02d60f7c02982890cb238dc599807f2976397c3ac855e82d72b9c0088a5b02260be414d816b1d5a2a8a17cc6b715cd06b61038013259e2bf45738ad90c220be400980110d0e3824551844117fd007e0098207259e412c009820715fa2b9c008801f06660a245b8845300120be40098b71151a0d84573861910d2004c5878ae72cd62bf456485eb16e22a341b0835b221600441ef8b0500ea120c0d683ad11090d6e23c880f1a5220ea199c01315fa2c3c5648ae715b2347417cc29b1105007e103801315ce296c08982f915fa340400f42f980262bf45738d6d15b10a861bf8b04840f004c47a8011151a226457388d91fd2080443e861917f63ce2100cae703c70d846498ad883b3311400841c390be57842fd8016833f367c262410b8caa158201fc50b0245007e14d8663033d00562f583610ebe289c41e8e271cae311a009c015007e004c103810b033645c4865819b22e20ccc00f419b80220f6cabd87f52585007e0f1801107b611441ae8f21211a55ec8458c3b20e601ec00f410b8022076400940c995a2184c5b640138192004c01f8125002a081c004810b15f62a2c56b81b103862bec5a7812500221224961819b178a39d40c189830dce1ac417c41c3969e2a84a078473184e271a0cdca8b06c22bec4dc80090022122443583e908824b0c5e281f502e6069406b86ef174a0e1a085c20705424084085819b275245c20cdc011088208040648207054240840858009002600fc00a848910d64b0c5e2819b030607d40b989b5151229c456a81a506c2035c1c28387114e08a430f84371e6a18c40e189228543042c10082a122e20cce35c8ace8543004c01f8011002a0ccc029878507be042c0048207088248d49618bc503ea05cc4c781a501ae066c5448bbf04420a9415084a91bce4152199c10b0192004c01f8015040e004419991710d620f7c3bc86810cfa36dc99695a703ea1974069815086670044064812908820fa4004820713760804133810b002600fc00a848910d64b0c3d98bc50336060c0fa817315122b1475b81a506c2) (ReplayFast.packedGroup 6 0x2b6454689bd226e1f1c43791dd1ace0d9c6168668804700440228adb15a629fc0098ad71342008c5688cf50d3e1a8484a8bd712de06c40df40458026008c0228a8700222c1c95e8af71606477487c913717ae51a48e1959a808b0024098801300460474022805b2cd504c601183ac823b00445478a8526fa2a2a011c02315a629fc0098ad717aa0edc0088adb14fe2cb455487c713421b6c67a8005195642544388a95085e04a45338ddb0c8a4384a1c89e312de259c43188650e1e2e2c92189cb127a02f61e6856b017e1b1c33c4023804602f4543801115622c1c4d88e72817b004c01180bd023a04c43af8ab5137239ca098cb17008904760088023017a2c5c00989c11ad22c4455c966707925394aeb836122ba5c7c5f081c112f6024c4b38909115e096a05ec011151e004c545802314f6264467a86a30d4a50dca72896f027e2a02011c023017a004458380130401017e30891c30709008e008811d002604c408e80bd0db60044009966b0056011456594bd16224d240118d191726017c0348aee823b004405e8013001204745838201960647740088b07136243e489b91c312de04fc570411b8c2255f408d8ea50709047602d80bc804700445cd855517ca184c6b48b110046490c0d8971f06c23824223897b10d230b4714405b802614d408e8045212a1d7c02d956915c904760088c1d162227ec57440bd8022004c2448a8f13222a1c6e08a8b0f8e080453e84f719ea1a8c35296ed18ce44cc79188710e221c3c172848712de259c6128a1911c2328405f80bd056a2a046658033023a2cfa100c0110a6a2a1c547801315161f1c6e089910db633d435186a51ace2a040c0d1c310e22ec4abe838512f60b844a39692806b4bec56c801115fa00d4589401383022b6400982011519086e1d3915a84032c14008836116262bf434d951d15cd06060c08a7f076e00440c08a7f15b62b4c0098ad104362aec4d0882704021e2c144801115b629fc84a8e2d13424c344b7896d1232001454a8765091204a45338ddb0813415ca1c804b0df2277a0c0c0090301011684a805b0056011202dc86500b50eb60088aff169e27049608de115d10dee0028a9484370024008818115b6004c5688ad314fe268429a88270512004456d8a7f1c5a4c344d0909512de246446288bf12ce001454a84890252299c6ed876720ae013c7c78b8b0e66086c1b084d0830300440098827075a06044d88b07257a4774439852b10de10b43c58e8128522b820c0c01308120eb40c08c1d06f5102600983ad0812060400290950882016e431871100b511060088c9310d24fb454b861310de14ac3d9841b902e15720c0c40900264f140088aff25820604574405b8e1e016c22c440980260d841d643f7994e29b21d6c011151e2a141d683cf891a2a021d6c0110c162a3a1d3c35707be0fda1c4c42f1e0d0d9eb338869212a47742d1421b80d6259c49989cf09f65d2a0f1c17311a21152031c3cf23ba476c634904510d213a41b28367005e273c462842d0c1a21c2022d667212a4774a10896713fa17fa009c011008a2b9c5468b13137a004c031800906c2078c53a821b06b74a845d18ab6843700443be8a8d16260d5cb8a83892071078e00896af15922b643088b0516261da44c281e30e221c3c10d805b1cd1086e3e98ef683c700445648b050ed22b643088b1316ba338443682a080c7018c0228a8d0026086c0f18a74843718141ad41e380222c4c4de803b254236ec55b4063808a2b9c5468fe903c501160228ad300262b340088a7f15b600240028a9506fe0494031821b15750dfe0088adb134204a4144ce731551086e008876515b629fc84a89a114ce376c3228db3287225d44b38b1b136e1e52031c01115b62684739803b1551011610d800900c6011457094292ad22ec4abe9423204a06c4acd404586fe018c10d8009008a205c00989bb23ba42541bc889b05124ab469c8cb68513477484a85570512599c02d81b1070a29a455e822d130a25fc7344385a25a09aa1bfc063043601140098125104e0dfc4d880a9066a0e067398ab086b7196c3bd881706b50dfe0928827137602a419a837ba12a47741bcc27b06bb39cc555427b8c22039ea14957d225a25bc0d889ca80c7004410d8009002604945748b0726920d8413d8acb297a1d94660909110d218cc38780e701be018c734822f213a0ba439b427b808a086c00488170026049429a877b0cb6181413d835b80a625e42b0852d18aa365428d427b80220d8458389c11a2a29dc729886927d22e2c4fb88bb009e09ec12c813e84372a1c02280130022209c4c88125151e19d454089af284644b402d835d04ce00246f086b1043629f43b284f706b61f4c243887086bb297c00480110ece2a3c02d8a81225a508c4138991024a19d46f086b1043629f427b835b0fa608ac39b435b918a206446e854d0a21086e40b878b104e196c30283351a9a450446885bb111a2f7c7698e26815326ec33a404586b6022c0548013024a209c02289b116022b84308942910e210b421786752afa25bc4b389290a5501161ad80a9002601141ae808b10e2103c213821b07be2fca1aec08b0aae5704ae78c80808b022c009835d12f214bc0228871084e086a1aec08b10e2109c01d8ab31a12298a1adc01101522ba4b1095688153004c54089af0022)) (q (ReplayFast.packedGroup 6 0x6feb8c81be84f3378c53640bf8c4a21bc3459167165632ac05f8a6d076e298a05fc86f0d2e459c34a909512ce25bc11690e12872218c5c5971f177e272c05f86c51bf903060088049016e345453b8e531d161cdc43284e7079a035c0604187a0d219c2060c6430025012605b80490182061c3b38a63131a30aa0c3c02b1ce6298c0d882788183004402480b7002618944e08d1514ee394c55c89f507d2061c1b28441018207841c58e0e86cb004455c95d7237d061e033859d0b3e164c39991a110c61c4438787210cee23b405f88ac81830044b8c89c1018e11042129161199a0e0c39980c1030e063443383650b1a125c33984cf08de1b14770444180225c644e087d712ce06fe5b194c31c25031e00889c1071606fa024c0b700261224024802b018e1ef43e987d1017206c44b782792e3e272c1db8a6d0d1639d21dbca73026229940228a6884f31f4c05c87d1119224741a188c512de1ef4116827921125c7c12b886d139628943628a3e818f004401584891ca60d84b8f80c720422bfc18186b50f7e16742cf8a3f10c61cca063c011177e42240c982e914ee2c442448131003e2b2c3df804515d101260088d151f5e1d9c2ab871b0fa226340988a69018e29b200fc011162218943eb88c9118a1c3448e873320ae139c024810b159625fc025802f0606007c434410b8ef61814085438b832a065c1c541bf94061aba05bc011002618945478991150e06fc13380b7104e1f1c438830100b612242368c1909224b2c44686b1100a19f43408b6f0af216040b9817b0da62d4403f405b860233d43e38871032e470c3af83c903921a7c5a7845100b60b946d68d82860333d43e38871032e470c3af92430d2a0c044b784512e32016a180ccf50d2a470c3e3875f05ca0b848dc8b39106a218c432870f0ea2016c4e4890d13ee2e9c2b594cf074a0ea44448e90816f06fc1338a8700262a2c22380b722820c043b28a7d076e0f1c008877d151e189436d86050caa4b84220886e846f1954302877d00a608dc2b0850d0e3911060088a7b13222a3c4e89437267e306444689e314f21ac4402858b253619f434087af02e6390427143b780222a3c3d9808b078e205c3d5857905321df4302939524ae0d4c00b807f0da24c42180c01114f62a2c5438991151e2744a1b8c19111a2f843588805060221bc6b2933f14f21a040b984412866329439840b780222a2c3be8267150e2a3c1ab84590eca0edc4378011151629f410d8a4509122a3c00980cb150a1a7c3508871169e02dc3c58a81027635d4481895b0953170c2d540b7950e2644009862515123d6c2548b631256259c17282db016e1cd2254cb2f0f360b6c6124459802212245458a8713222a3c1db886f10e2065c22c8a850d3e2d3c22882d505ca2d648dc873114f22a244328817212e43d42ae807f17be05cc963846309071e9c8a5445980222a3c438840f10de2a2c54389910026189436d889b040221947ad870d0ea243d440b909717be32b403f84631c0d111e5458e6f002206fc3be8267150e2a3c0098357088e11643b28a7d10de004463180cb81962cec7174459802212244c88a8f10de318c34a8697113621c422882d505ca2d648dc8a791512205c22ad09710be01fc229c5fd033f07e40cf445192de3094482836908e63abc87a84499aca096a223c011037e0d5c244877d150e264454787b301161f449ca88170bba42945428c630d6a21cc70486e9031f063c5a041bf80222a1c4c88a8f0026189452f8767037e1f1c67a83a710e2065c22394371a7e306436e8e60888f00445478cf514be1f1c438819713220e9c8e1876707921b6c34f8bd7169e40844e48c25125e0b943b78d828793065c3e3820110ca1c34388875100b623ac4858921127e1a9c03482b5086211cc2a18eac837f00445438a5f0ece264454780130c4a2a2c0df83c914f64504a1b8c19111a2f844e886b1100a0c04437887125961a040b984411f860802220cf5b11a21b4a180c08b0f7a1f444b3896b102a0c0487a8b6f1da50f2600881bf15162a1c52f876713222a3c24483b710de21c42078197079240845428a790d3e2d3c61282e5049650e45448bdf102e118c2ae88d102e6440496343c980222a3c5438871081e1d9c4378a8b1322004c31286db113608044328f5b0e1a1d4487a881717be118c2398a790aba492c468938d002e07e49b543b780222a2c5438a8f0f66022c3de88170aba29e4769819d88e61d440ce41bf9cde00445458a8714be1d9c4c88a8f002612241db886f10e2318c34a8697026229f40df8a80876f00442448a8713222a3c009808b0f7a1f441e48873076e40845428b410d6a35ca1dbca8b102e1ecc44d8023076d0f260088a8b18c604c41dbca7d008a2a02076c04b01d90e9e67a87c710e2065c9218b4b19521a541b38c2512ce5394b8c897a86cf1d7c17283390e6e20f437f853b14590a260228b6322a508060cb873128660b944f141bf808a01d41258473184904c63bd865500764e8c02a8f9d038e366c1a7801681db25bc46288f311ba07a407640458c3201d48a9912d136e0c542d540238c0a258a009c0090026008c0228ad9151a2c145878011162626f48ee9095226e259c573861106c221a45c5871f27d104761b087512386016e4e5843317d63dc2022c01100462c145898013161e) (q (ReplayFast.packedGroup 6 0x284c17891d302f604e62c087b0824f02fc0098441019618940938765157a0d844ce889b06ae1df436d909510de21c47be840f1e7e4ab42c88a4b16be118c0ad84c524962b140fc88d109d9049e06583570efa1b6c312886f22ce42544388cab081e080479f886310ca166c39b8221198a09541308127036203aa093cae3074a205c231813881d7459c8968bd9139655c414140bf8022004c58880cb017e1ecc0d8971f00222b2c3b283610efa27041338ae901d609544558cc504b60884482890912fe0e1c0de80930d923e32075c011064a06241d2401f8022004c02480b70c4a007c5838b0314de0fcc8108a9d08120d0c3b8801115ee2c1c4d88ae1257e240c438842d085e21bc4ad869f09d2259c45b8b1b0c3a237c45380eb18122fb42e181270ca50d0e0088b071606102457b84890c4a21bc34f86a110e210b44d888b711be232448e896715ee2b8495f895b068613a458d861d0446229c0759057025a2fb41938c0889d344b45ec959a88131ecc20d808a87e700445378b071362189436d889b02622b0c0028a9d005621bc438840f085a10bc79f8e610b36399452a81fb20ba49dc9b58a2a80571ecc05a808a803f00442448049016e004c312801f00563ebc58889b927ba29cc57d822d25e642542718e2d28722c244b388c9118a25ac48e892f0df2415c4bd86bd111620142ae87b309d2360a1c0d5cd1b0500ae00f90210912012405b80130c4a0e0484a83f310de21c40cb84570eca00ac2718f3f12ce2324268896b123a29a411692f3081113a602589de89c74c343228a6c89a31d94438886f032e425479f8967118a1ae4804802f09a21cc48ca838689a3089c58d894c88af21c44378197212a115c3b3898d14d229b41d0930d12ce24d41ba873510c61c3c8c44375844e1c7c1ba8b1b10d1115e438886f032e4254015845714d208b432290651b05115e438886f032e42541d087371dee1cbc113837514da218c387930d225a32721d0c1970b363cfc46286b9125e3fd41d043f3a12a12243d9808b0f7a1f4440b855d15362a5c98b93a914c22f0c6b9890312b61d9c464891d12e2415c37c881513be2fb40968bbe8703004400f9021009202dc7298ae92582222c4ad82e31d16218c386912d17b216aa171c011100a2a944e084890f66157458687bf06c20c0a05dc011111620147298a771a2a004c31280bb1d16115c431870f125624d48c440bb80222a944e084890f661574b108b0d0e661efc7fa800f0605007e02480b7003e004400980490db602dc3128faf162226e49ee8a73045a32ac84a8645161202d43d9886f0716278a05ac55d19d6208200fc0130c4a04c42ab801f000a02ec4379095000a00ac44d86db016a21c42078f3f0b1613d43228c8114c2205cae5807f03f249dc077936b07ca01c205dc0130f66022c40b87ab0aba407453086431da60fca05ad095000a32ac5328ac5152608b432288171b6615744f18cf0803f00440158131091229dc7298acb12fe02ec05a8a5d1db20c9c7c7801f11563bdc84f88ad09ea0b8446240b58022226c0fd905d24ee1ac436890891c12005c207936b1549007e19382e3016a007a05dd08903262efa024c0bb0092030657086c12539012602480bb16060e040088af70d6a2c1c4d88ae10aca03021c0cae10022226c58384410d8221c420792ad19f22952187c01307be0c3a0adc70d11360d5c5bc879f100a0a9c7069107247604e205dc0110702012405b815b09a21df405d88a115322ee43d9881710ae177426b44dd9f821eaa26bc54916d622244e2955689a326e455a8455a43e2e8a1d8cab30eca32aa05dc005002611543b280bb133a058a05dd09501720ec4595886f13322aac34a80bb0c32454c03a8c7523090ec63de80bb00520ec44cc44558db600140098625005632ac05d835d82c601141ae41639ce62a9a05dc77d212a02e4302865525c202ec5958447155502ee04587d1119222dc4b888ef01761b041ae40bb9116256c70e845b2ad65c1c40a8619017616fc0b1415b870202dc024845509a22bec8fa815a89a31154268876506ae1df42a48b6b111212440ef821b158113461ab877d08aa004c312802b0a922dac44484911956111c56f44919bc61a2c3d9809488ab425422a875d0eca12441b08ae523561162248c0b900260d5c44d844110de21c434a840f019626747be896f12ce06c4b8f89cb0b621b146cf888b098a20145b181f9214a234456244558db600140098625005632ac22a8459888e2b9222ac77d06ae226c2238ae3152e205cae58454888f1864360915317b244b44ad85aa88831df43d9808b102e42921c0c381084b00441dbcae90022575c03a43818022012405b81b106c2004c1db8aff0d6a38245748bbd0d6a186468f83810df90ede1b080111622032c5658ae9070346ac022435f8c321b048da8a3e817f00441ab877d1136429443088051f3a0d7c5978aa48093004405b801300922c1c05f838125f221c21c0c01116062c1c4d8886f0d161a5434b8af710e204c42168ac312ce2b8413cc619051231d403a40c180222b843608619160e2bdc34587da817f004458389b100260e040088b0701161e2c4d880bf15ee1ad4394861915c102fe0088b0701161e2c5818131158601145704049816e004c02480c1017e3ebc3b3855704f204c41b2cb2b14c5) (ReplayFast.packedGroup 6 0x3a8a13fc01115fe14d45748049977a1ad430c88431a3d003e00f80b704fe02e487c833f06820124133801f104e003cb35827f067e02dc87c80b9165a1f1c8b3896f12320d1441a971f0865012613f801f104e003cb3580b70026012400f827f067e02dc87c80b906832b8430c86c112b613a219fc7cd017b1a544374049a1f202e492186db0c4a1f1c67a804922ce1a546558967019629a449e9167045a4384a1c897f10c621945c580bd12f509fe008801f001e2b2c58380b715d200444e080cb8d82402430c915300ea424463a86b71dea10ca007c6db003e02dc00986250a6a032c02480c10026189405b801f0db614d40658049001e0c3c0c3ca5523d22b82024c75f0091032e00883b70022003c1878a5d23d22ba2063c0111a362ba2007c5350db6007c05b80130c4a37cc007804914de26c487c80b9248614d436d80c710de1a544b789490bda20cc21986c7111e06dc35b8ae0818f26c43e6896712de25242f68ea52331012687c80b924862cb43e38cf522ce1a54464896f118a24744a4892f0bda360c7b8883d045a0cfa007c011003e37cc9218535016e27045838a771ca6003ca72833d2e32272413f897b139622fc0278f8f13ee0d8450a400f80222c1c00f8df3016e29dc7298827141a004c32a8625001e00a67458ef710ca139c8d683cc801f00444e085350db61f243e58303018e2194433800f0e66133c0c3401f8092007c0148b032606004458392f9016e032c4384029803e02dc014834100222bec5888ab5084e4cc462e434180222c4405b801f156a109c024800510e24bf4550822f8f6602fe942802b85325d4a014c0110052007c02480b7002618943be80bf005622841a0822f102e08dc3d989bb02c60a8c9868b2b09a22aaa11bc4dd10ad08be0098625011608bc11b429b9376001414d43418c4a14d40029519046e0d043d988d110e24b1c0b9840f27850d063f988171c5616ec3698dc90d024f043ab96f085472abc2368ba2846f4254045852b10e22cac217899915562abc55983a1261a1c34705873506ea259a015c77d016e0d049428f9d046e0a8c01588d1258e15fc51480172ea256c2151c6db0026189404588711376109c1d88162846f004c9428f9d0efa08dc32a860505561b3c00b8261069a578462483e30546152c9354341802602dc9658341274a3b4c61b867d203a47821a1c08b10e10d0611b86550c0a4e9461b82ab85561c0a07cc01126fd02fe05b801f00222ae457480bf1ade575c38680f885c70044ad5428180222ae4552937506c610446858eb1290e0fb41848ddd122e0d0205fc011157202fc57440298022007c02480b700522c1c5818ab11656004458382811142086a140c011160e032e04587b30056001454e40298022007c02480b7002618940148faf162226e45398ab5045a109c59588730fa61f441c5909d070650e44f188c50e6600bc5fc8ff515c900a6008801f0026012405b862500522284065821b08ae08be595886f13322aac557869f09a1086e3d9808b102e1eb43d5817f0ef63f04a4b926682ff1eb4656885906320d62065c011003e01249bf80298db602dc0098625019600a40ad876706c9056e4379167165642544388a630c8a3cfa014c0130db618943d9808b0fa61f4401592cb1da621cc8e88daf0052278a075c8170f5a1dec302802310b605fc7ae40cb8022004c05b8d1514ee394c55c8ae913ea032c745909f0e6e2194b10840f09ce0f3401580d711a218f40b981a50de61a02065c011157202dc4fa87b30056588405fd5d706c230649c094a28057205c14c82eb19d63724515929a803f012405b801f0056004458180bf15ee2c1c4d8848915c24afca86890302b621c46b8878f1ae610b44378bdd036216ac34f845f0b8642ca05fc0110026032c583844111361b6cadf83570efa26c43128ae110e2440c207842d153a517c4378a552baa3cfc08984630b160ea492584c504aa13b40fc891b198900ae00f8049016e00ac05f80eb15f626e424490cb15ca240c6b99095261a223c4ad89671ae2117c4bd85c31ae903ae01584891376001484a815b10e210bc075930d12ce25bc5a781b113be25ec14086bd17c2222c23185c321662a5c571818988361f7446892c702e6120a075c02b000a056c438840f10de42544dd80130c4a2b7c79f81b12e3e16442cd818903462b04655820121c62be4431851f216a03aa0c4c36115361df4009821b14a62d7c089846303120ea457c8255102e106c4688dc30fe61d6c0b993c1253656c4acb96f082b70d5c3be87b30116102484b8299272a2a6c54b93a91da6181c4818bdd0436153a05fc0110092007c05b802b1622004405b836106ae1df457f8ae9258238245528d710362222c40280bf024e086c5659009045e1d940ad422f88361f74468923b06f9056e00889c12c422c34398886920b2089c30e8ee0824f00445748a5d064a5bbc6ba40bf8022222c4028aa513821ecc171841b10b602541178b0d0bba167c5b186eb0322259a015c011024e26e405f80130db618945728005212a2a84015886f10e20d8487a971f1e7e162c2c8859b02b659ac1878a5916be118c0c48b09016a2cd440141898e1a2de439a879f1022089c159415b8022425436d89b9000a2a84015886f10e23cfc2c5840f19562c245ef80b508c6567c401924b1b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c3a314c0111d8518860088dde8c3f00445a6461b8022575a2ffc01127d517be0088a0a8bb70044a5e45d980224d222e1c011139916fe00896208b7b0044b46432580220c922d1c0112d15164e0088ea08b230044af7458d802235a22c1c01129a115ae00895da8acf0044ac045658022534a22ec01108b9158e00893188a9f0044960453b802225f2292c0112551144600893ec89f300449cd44e980224bba271c01127a91376008938289a3004498a44bb802212ea25ac01126e91246008932a891f004468a406f802201ba241c0111ab5118600890c088bf0044626445780222812224c0110ffd110600889c08837004444f43f380222c321e6c01111390ede00888a08763004458943a180222ae21c5c011151d0e060088a5c86fb004456d437580222c421b3c01115fd0d960088aca86970044230434180222002187c01110050bde0088b06858300443fc427f802229da13ac011154908b6358940d0cf90716008884683131f4c61a41678cfa2dbc2bc8c6082b7078c0c481038d32000a05dc7dd0de102d635a8490805f10844cd402991364ab4646923a803f58f403f401586c22efc0c98382801f007c05b8013001e00540148267005e02d405d89b115ee040c95f8ae1120620a46b9886f21f21a7c08ec96f0695040e57b89b1000a43e47168a9d17ae047456185eb056e040c4378b2b071e1a7c62340bb802602dc00f800f002a00a41338625165a1d7c3e38cf51ab243e4438842f017643e43e3875f165a099c0ad40bba61a02ea05ac8270c4a1c5c008882725de099c596875f19ea02d434f86a11ab243e405dc8c912de24741a2883d0dba0d2a017c029001e007c41380bb02ce00bc3ae95f5045a071454e422d8022004c3f98655250a02fc8e9959f292612d49068a0505fa0b0417b82fb0bb615fc9bd41c5802a001405b402f82ce26c405d8013001e1b6c0148267002a007c05b8625000a43e454e928500561ecc4378b2b10e210bc73095bf005e20ca0b3c00f0db600a41338015003e02dc0098625165a1d7c3e38cf51ab243e4438842f02b739847b8883d101e20341a29199122d02ee00880130c4a02dc00f800f002a00a436d80b5104e3c745708b0125de32fc6c3910b0d621b2cb5883e90cfa158c3cc879d0e2a43e415940b58022209c9778267165a1d7c67a8d5921f24bf41008f3f10ca165c7b8802f907a203c40683450ea24bc2014c015001e007c41380b7002637cc50690f9005202d405d8a6f15ee2a747168bd7023a2b0c2f58ea5020621bc34f802f2b35040e3d987cd0205047657b87f3257e256c447956b08c605ec203840f10e621c434f87b30207566c0d3802a817700a405b801f002a37cc87c800f0026189459687c719ea138c8b388711e7e10bc462896f125e02ec1c081c9144e059c21986bf19e502ee00986250a6a115a05ac011005202dc00f80151be643e400788270026189497796450a563564716869f118a01ac4978945016a2c048389236816b2f5c71690f90206221c11694391b065674017c5eb0d7e509a014c0150026003c00f80b70c4a1b6c01480110db643e44138a0d016a26c454e928523a600ac3d98b2b10de21c45588f3f0b1600ba05ac0110db637cc87c8827141a1f1c67a916702b621c479f858b0b2e19144198a61100a02d4017ca05100615fc6cf8b34805300446f990f9104e004c31292ef25fa14ac6ac842f1e7e39842cd883319023c7200ac0110026003c00f8827016e18945838d690196005457f802904ce02ec56591e315d200445eb89c10d722f74754913f180a256c8048031012625ec4e4891d1aa200bc41e8987091e0d1205dc01115fe1dfc3f98ae925822f7444588052bae049c9c1865900a60f7cab581c5253500a6008801f160e005457f800f104e35a400980b70c4a29dc0148acb23c63a94574801117ae270435c8ea9227e301401888c712f625546a88fff0d5900a60088ae90022003c5838535002a408457f80b70d7202ec90b4015803e003c05b80150052089c885811c844f0044574411d8022099c58380cb0f16209c6b48227157253946b780931212244c08e928500561ecc66b915c844f004413386db160e032c4138d6913820d848e187510c8e024c4e5897b154a242445d80b50f66335c6438113022a01344fb8b39044e2cf40de40cb80222c1c4138b0d2552315cae28cbf1b0e0c342de941f03763ec2014c011002a099c009800f003e2c1c4138d69016e18945658ae9221600a43c580cb157253946b780931212244c08e92850056575c3d9844922b904760088ab9154a4dd42ec40cb8022004c32a830f262a4e0c23180b5166a567c25a402980222c1c4138b0d25522e24ae240158022004c00786db003e2c1c4138d69138202dc3128a771ca64cac13a9285161a00ac3d98e8b1dee427c00a886310ca2ba432b8655079a2f6452e8acb0326036427a8367142100560088a77160e00a4009400f803e02dc0078015019626c457b868b0d6a338c5708549101e20345a5804881971d7c67a833f0d161a5c4d690f912de047200ac011001e007c41380b713822c1c6b48aff1a22490c35a880f0196099c13f8acb19c630145b0868d0d1200c44bd8d51002909fe008853515d2309c02440cb80222bfc35a89c1104e408453b827f1596338c8f18c0516c21a3401889830196) (ReplayFast.packedGroup 6 0xf3c1b285d906c60fcc22086db063e09fc8058e891e1a3b7c38a89b70bc6255c279863301be3ab475781bd022e09644e545e3996233042798464863f09d400982b107e6089c220889b0e32099c95684dd081e0c7c1b1900b2026351c1f888b305b2513a1e7c03b078f0e0426e853886b7004c1bf809187022294113408d86b6004c158800506f630748ee8a9f25aa2a5c395936912ce0e1404680910d110d6e009837f010e0ac40028bc315262a7c54b8ed320160d6c5308a47268e036629191b101b20eca1bfc89b0eea41740b286d109d90d6e54b8d71010e2a4c1588a9f122a226c3ba83571cf601bc0c181f9148e4d1c29c83a90a4609543448df71e4e304a158c775121e1f64aa980991d3902d6a1488710f8a55f40538d04812b1f64a9389dc80df05945179388806b01bc1d882b1006a02d40378afd00260254387835a812b01bc1588ad9016a2bf41d880130eea0d5c1ad87d901290d6e1ad83b0856301bc57e80b507621a2c546801322b22bf41d882b10e1e0d6a158c08715fa0ec41ab82b106b7057c6f140b580de2bf454683b1016a2b6434d915900de0ec457e80b515b2004c1ad870f0df10d6e1d88afd15b2004c2f186f8816b01bc54689bd07620d6c009806f016a40843878711154502d60098087122a2a341d883571cf60ac40028627154501be05a806f06ce2a144d682a2816b02d4037837f077347941d0437f816a209c34594690c56378c62e835f15010de663b8aaa81cf205c0bf40b580de03e400980b50e1e01bc4dd83c7019a1b9a05ac0b500de03e40738a7f079e29ea073c0e71c5a0dfc4dd869b26ce0de2073d3c70d3a1a6c1bd40b58026245473d826700de209c05a838b07420a040b983b8816b004c48a8e7b010e01bc05a86e10c4d02d634e80052a3101be03780e701690b760d8971f16c641d44bd40bd9e4e02f44b340e7935a0d9c542882701ce1bec56840e7935a2a140098827010e2b041b081b12e3e2b7c022861917b227bc80590131dc102d603789ad06ce2a1400980b515a2477416e870f01cd0b761b38ad123ba26b42f180e795f24da456f969101cd02d60378013016a40843878711153502d60098087122a0d9c54283571cf60ac40028627153501be41380b5088201bc16e837d0c171a1c0d6804685bb02d403786b500261dd448a8bbd1116118c40282dd204209d491d82271a3e147c3ad821d08090b7623189150eea0d5c73d84dd2476049c1ef82dc80df02d41c584410026182c1be871d0e1e0fcc113854f0bb201bcabe895b225a27241b09013022a402c456471d86fa11042f183f303620d8411385d900de402c09f86fda0263bd2305c0b50026182c810870f0e2209d2305c013010e24541ab8e7b0562089c613862704e902d600980b50e1e1bf4244860b09121c6c4dd80cc8e372b5463b8ae28dfb02d4009870f0dfa1c446f187b31c3d18ae34586b5264e222c4ad94691cea3e0c2d5862b13ad1c460438e1f0c4e1fba37ec013016a1c3c8108f85132a1bf2387c90f13ca3bfa05ac70f00260d5c2448775016a178c3888129137631dc57180cd15011c4624487110c17182c53f471197861bf22f1c8170fb215742f18efe8e1f0d5c00989151cf6060c00980870eea02d4158862713761bf453c8a8922362cbc41b84bd23091bf600280cd153d0ac63ba881705611bee348861318d219d237cc15f194d025635a869b01290dee1bd837c8de31ac437546ef8a121392375c1e30d0a15fc95a46e9952a09d463b8a96819b38b406646e1876e1b82373ca8902ae341455946e1941e201440d888b0d621ad45b740cda6d212f4066469d94f62a141c58a79259626a49e3447ba71e1fba14dd3a505350ac63ec82b0882705cc778402997322622009c413001e2a3400989bd06b60ec2009c11d001e2c14009889b0dba1a7455184530052072c23d46dd94ea04c43b48ac88827104c00786afa2d60ec2356d5cb14d51a7600786ac88f7003c08e8a8d06ae1df434e8aa3250a3e742768e0d10be0d042fe82f11b3e441c00b4413801e047436d8a8d160a0ec44de80130c4a104c0078ae7023a2a3423d86af0d8a0ec45828b0f0f8e20944de80110d2a1a5c4b786d5a2a635c421946c5a50a4e348e980171b3e56c2357c00f07622c14546847b161e4e14551447b801e1abc23d4453902e226c1ab877d196e217c22988d08d5f209c3c5844715cd11ee00783b1151a056c37d441399562c2a08ec11d001e449211bc81719d61eac11b8fc1082504760078a8d0026047423d966b0d3a2a8c7a092cf15fa1b14447888b2ad6118c35746c587622c1458787c70d160042357c8051b1201b43f987a7229911ee00792cf11160ec457e8ae70d5a2a8c54686af0d322c2c4de8d71118504760078a8d160a1b14967811d15f90e96407843319ae11ec1d2411d87622c3c84a89bd261a38b408e46c5801e4b3c57e86ad15460ec4582930d151a2b9c3578699161628d44de8e2d019b03344b346af87621ecc0af8409102e1a2c30c88b50f551ab6546869d800a0ec234ccde302b51a3e6b8897a8d1b203499a468996c6365c4bd40cd969e230c445888d0d7a2ea2008c011019919e600887628cef0044b8b467380223e82338c01119dd19be0088c8a8cd30044acf465980223a6a25cc0110971194e0088c568c8b0044674463d8022)) (q (ReplayFast.packedGroup 6 0x1f341cf409597820c5c0058489024a003c0028bc1012a2a8406681db16121b9495340358016003c2448087006a04a45e0811915f62b7c129831da38604fa08cc00f1782122404380350252025463b869b04a62f5ca348f3502310c5e8e1971f05cd0bb60058afb14e638b41b08f65169e43d44ef869f11aa39d44c142e7a1f238b416ecbd7139640dc4b742b1a4860cfc74942ada1f2094c89b82a98866023214bd5b1046509de32a8276850339844194259887a370c94d4253a1f244dc8ee896e84674a149c68016833f0f7c0fd85cd218a10fc07741638d9611dc44741179192231448082331f1e22b2054c42d10e20b9c14b4095801614ec8658252811b25bc623812f107501be289857911a616ba005c009001500d600286e91535007e3458ad080271fbc6e6807e8017004c00f808d0502004c03783e9003e023441384250016049441380a9063a29fa009c06f07d2007c04688270026002e257816313761b045ec8447225a01d44ad86b71c32002c37e89ca802701bc046801f006a004c04a870f022e2b640af91af0761045e257811708820e2c113837d04fe0fcc1b086c100760d945c687130e2a155473b8e4f13de26dc45e8465037a272c713825908f2369c1548316822f049441389bb015229fc56a80b9a6d202e416e80bc80df007c046882700de04940cf93a5022d0a061d88a8d06c62ada08bc117015901be76984af02c61b04223806f233e46bc1cc419f802600d4158808d003e049476984af104e067c1d889bd151a2a8c56c8ae71616107423986910d820ab20cfc4af022e11041c58275044e0df420c83f2822f02a408b8a7e82cb01d45734163895e089c5408a4f1d662b32056c075044d01be1bd8a7e803f004c3ba808d006a209c48a8087003e067c03783e102ca058c0c18b8700fe158c14082ed01590a067ce8087122a1dd43f78b8700fe462cb0482f31f4a175c2fe9751240d0596043805902c901be00f8013010e24540468035104e39ec0c1806f02c70ff44dd8e6f05c6058c1ae9369017a06fc13c8aaa82cb059448a87750cae46cc0fb87ef00fe58249c4419f803e4e94046888f0d82089c54b80051501007e0098915006a226c0cf81f30502007c1fc847f2476492200fc013006a02340cf8281078e0f941cc801f100a0e0a00fc1f30142028c44d89150eea007c1e787b310e2103c26484c310a6074497143cf810e1dd48c58e9d0a66498a00fc7ef003d0f1e0098035033e0a040d389151cf6060c1cc89bb1da6004c01a82b1113602341c18805196e1ecc438840f28e24a5c5b18463017a2bb45af8837152d0e0e8a9952e8503245432b81651b8e39ea0b2c657010e1dd402c8165181e462cb049376833f00d444d8013122a0e0c0cf83c72476387c3f781f926d60a0400b885325c61ac42ea8fe1043a337420243c7833e004c01a838307ca00d4009889b0eea0e6427687b30fde21c40fc840f098630e4264439989ba13420cfc013010e00d40468f9d113624543ba83571cf632dc42f81f90bfa005c332819f04c247147699703198a316c28f82210c86035c6298e1915010e0e7ce889b0eea303c0b2963c86ff03943198d3719c90d8e64b8ad8869716742148e80863b2aa44d08e72863309e405e428187ca132208bc005132a1bec54a4111844e12d403a408d806a004c0468a8d0502037c08b8ae702222ada140c08d038905163ba89810eb502360098035011a4a1408b814500ae3e7406f87750502005c18e83e3063e1c3c1a4831902e61694a4a43498d0219f40b99660863f0984ac742818eea17f436783630d0224540b9960e828b18147ce8775028a01540a995830e1e3e9403f8173258e0c7c3404145810e3e741408017103e57843ec87ef0fda0512140d2290d9e230412f929a822f4a1408b828106fe0c767ce8775002e0d6c06f8363063205cc9638a290eb65d4410e840c86331dd43f784fd063a0d2418c834b08090dfe3ba86cf06c71a0433e817325110d6e3ba835b002e098440f97030fde28a4963435b8d9e1dd423d857285033e7408b80df0eea181432d8e250502560c7d2870f00fe3534963831f8d9e1612140c65b0c0a1dd44bc80530a5e158400b8261103e0d3439f8b3681bf4a1444d87751f3a0a040fc80de8503226c3ba8f9d016a037e3f7885710b2180cb9540b5913610fc93b8792812b226c1cc923b2559023601a86db00261c64413808d13220e2c53c80b514f64b2c23380950c4a21c44e893c7237e167c4f1409588ce2a041c5899114fe50a443889d1012a46fc74040b5950229e400982b1151202d44528a44812b0e2c41b8a81132229fc4d78094816b2a041c5899100260dfc53f89af106e0256a11912d1dd609aa046c0350026209c046809508820e841138275096a0a042088eb11a1635bc1b19487092e0cc46ee8a1b17be23c405a83812016351c8428a82816b1b6c092811703ce07041be4095806a023436d80132596025405a88710f6600149e38bc3152e2a445498a471a0a3a746b7846f044236cc1c1860d10ce26dc4bd40b5a596004c04380052d3d02563ba80df022e001404a80b4822f245432b81650c7e3a749c480fd2e5d037e30280870cb6037c3ec829901d6207c00b86d112ed037e00280b5932a2a5454b8a91016a2a7a046c08d044e0f1c0468013044e0ac413a835b06fa) (q (ReplayFast.packedGroup 6 0xd1c29c8e1b0eda09540f48df7026e09b4226404180164c7c0078a4f14d21fec56683612e3e470c6f7812f04a603949cc91370eee272c04289e706fe1ecc2b64025a63e03f4526861128520e148968967101e256c24c82b700821ac496f85dd0f66295c012802a81fb442c02581db01fa25bc09340a981522aea031ca4314ca299c7a18063179650a48ee886509a6339410681168277132c94d40e180164c9409d80e081b302e4028800f001600d424480871f524c7c07086c501b243e4097910b036e5c7c8e18def139625bc3e6886f0b2e20ccae481db1bfd06de0058fa9055104be87c931f149e2af4534836121e2470c6f781b681b3002c5728a5914e62b1c58483610226402c06c40e1a63e002c50693dd264a29845238a9321f2442c02580fd03b6049c4b7842f01c221cc0c883ba824f10cc4e5888d09320c4207ec6cb024d02e6007800b006a03f405c899115162a04360888b169620147ac8a792ad63be49c48a7e817303f409980fd001626e405c8ae481fb00d40fd8051001e002c097899115162a0452f876d2216470c6b8897b01fa26bc53f942318a20e1453c87cf1f6621c44028f59081e096207ec00b025e2a2c540910b001e35c48e189cb121623ac01a86570c7e4e2407e820524c20b5411f82c50bea4dc2162c00b15163b4c53c84731dce16d475642b3810e26bc53f94292846046c156c7cf030104be01a81fb00a2003c0058a0d05660b1487c8bc106c25c7c8e18def055a04bc005932526864b541c242ad801637bc8e1971f178243e402c8a0d006a07ec00786570c7e18ec9c480d701fa139c2898bbf00fe088418e928526e20ab48d9431d80163ea49928a611526442c4e5896f0f9a179c87b883c858b0acc01a81fb00a2003c00586db010e43e45e083612e3e470c162812f825e442c4e5825314ce1db46d7896f0b161f3491d886f0b2e20cc40295bd04b3157407790c4825f002c8e1971f006a1b6c3fd8acd1c46094c2318433025e272c44588330b621ac43d98673097e4d4c2c08258858b002c09d9324856700d40fd8051001e002c9ee8167010e195c02c9389250a46cc607823f26e20ab628a86cf225d059e1b0800b15ca26e496e8ad7071255a45d8902521ea09aa09dc00b27ba283453090f90eda26540078535010e4d0c054d1dd0235014609d80a9150229148f4800b15162a04522910b1322003c3bc8267006a1b6c24491c31ae2044c45280931392235c53c8909128a014453e8521000e2d7c1d4846304aa096c6fb8213041e222c63d86b102ce2a22028c00b1516470c8858d7112f623c445d81130a6a021c0288a7f026e508c0f440a98276002c05481b1826604d657291e914b102a6007877904ce00d424480a9026a06c4362971f06c243e400289bb00160aa43b58a4b157a2b14ae481130a72386c88587b7197e31b42558c87041e0aca154d1c32e3e43e44dd8def055a0aa43e685e710661a3441e42a992de0aa2156d1c300162b14ae487b718da0b1404641b1a1f200144dd8ed31526291c54b934721ea1d4429c876b2216386c64380931396095448e896f1bee0d142cc4135806a003c05482670db6122429a8087137643e409a812904a644dc8ee88f3004e07a4ac6831d149d04d60028a95268e4b5409a40a9801e1de41338035001626e45728a59000a2a841b081132e3e14e40d88e1b0152321c12a8df711161b244e4809313962e9c489896f04b642b41098f010d8a2c2209dc00b027626445458a812216470c6b888d7128a0ab419f8b4b1a3601d44f785a0855b002c09d8a8b001e00d40678a7d1502470c8858d71118e23bc4e48ba70ed626441338489053a074c4d78a7f14f2476ca11819f1eb20ab21a8c6e5271108ee4b78432827708ec0078035019e099c244829d000a26ec09d812921f2094c8ee913705521dac18e8abc85535c7c8e182a882772a4c3b5813a853b0f7c3bc9389053a0d44607423b801626e4572823b017302e4223423b8016003c0028aa103622b944dc8035033e2c249b4823b15ae4b741aed423070908ee32b93890c7624c412f823b1316144c224413386c236bc87c8bc102650c5e3e7833910e20b9419342ed8062317a156d1c31fb202320dbc04b036e25bc0edc7cd0bce21bc2cd8e64836f10cc4e58f75111504ee54a971f238637bc156408fad6e023a099d1c32e3e0ac2093cfab111d021647981e91116223c09981b7086500d6004800f006a002c1ba83670716110424482270a9e35c45eb91c311162724402893902320d9460290091d5202140928113198e049c30e8779076609fa08cc2270a6a021c1be867709b255a204acde310de1a4456840358012002c244800f006a26445428a8b02762a046b9895b18ee29fc0438a7d0ed6301401882dd0f9e21c4170838e806b002c0078489006a4c7c04a8afb14a62b7c1b091c32e3e442c70d88c7139623dc12981e915a2381404380cd81ae363204ad31f062e002c98f8a5921962b941b090f52e3e03346ba84a9111500d6005800f0912049401a8bc1012a2bec5368d2315be43e41b091c32e3e37bc88588c71396237c129896f15a21f34043886f1582166c2cb864b0a8a09cc13683872126321a04acbc1062e0bb201ac1250016122413380351782025457d8ac115be43e41b091c32e3e1dac8858daf0126272c48e896f068a) (ReplayFast.packedGroup 6 0x3c4c04d4119882e2f2405b811913522d6445c80750fa2278a08eca9715224b5454a91df1ade09aa08cc46713a1045e1b489c310d1045620f887681fb2a5c96a835d1529039600286550cd9038656f8ad12d220d7205cc47306d2382487a8be101710376a83836909dd033e00490ff164a43ba05cc751180502de20b8bc913a21a8c5ac8eb11a160fb483d849480db1ecc04594e310b9019e95e933a80c7001412182391b7d00d60c58d7e804b002457b80118d164372004c373000b001400886ae800b0024002400fa3be002ea728384800b00140058011016e2a2c53d838b132253940078a5f067a2a046b7910b118e23dc012808714fa450402089d117ba5a52012c0051502002c545801114f653941c5899114fe26bc8ef90290709003e00580051516004453d80b7071626448a08e6f111a223c5a18f590d6229e437281d8800b0014007837d00222c5c005822706ea0e841b09569133e0704885846d12a6306c8ae8c91133e442ca72915d1e2e2722007c00500222c5c0078087044e002c00883a108da306420d82e300ea1ac42a7867d0cae5442002c063006a00142138011162e0094595831b17820fb4a7287b30dce0b9c05f82a280c7004414d4035800a004458b800b13721152012c005084e004458b88730d2e43e452883ed002b539415840058016004458b800f156a00143b58aa7010e2aa48ee8999155643e413d40058016004455a8b170266004458b800b000a2a4455a8999002a2aa412990f906c236bc5558a330c2244b455783850866126496f8835045e2aca00ac011162e002c55a813300222c5c007800b000a2a4455a90f906c236bc4cc841b23865c7c1738aaf250a2aac885801513963c6c4b7802b04661f34862887102e656a200ac00b0022222c8a986b1208219f4340950f2c221c02008c0090016005458783b100c62b9c360801115b2346c58580b911150046031801515ce454c0368011010e016400a806315ce1b0430c8035004a002c402864d00ce2f449c48dc9267a43140698e008173201477c406d806a018c0088025002a2a34573806d22a6002c1d888050c9a072c37b87b306a201ce8d78ad880db0ec404380cf15b2254452d4063802a02e456c806d14ea2b9c0058b0f151a01cc36586c906c212cc0314073802a002c039904a817300540128011001601cc01a8b0b161e2a340438361197e1ac4340867d02e6543c05c85e50c86144c285923b00fe4a6c15e823f1316058420240b983f6195c381406d802a2b9c008800b00e600d45858b0f151a02e40368ad880c726f403183b080db32fc36586c9137a01b41d840b98ef2005404380b90d6219f41a48a290ba615ec3d2929a8173002c82540738022009401a80d9247602e49c680728173036491d80b92189004606e80150762002c5878a8d160a1f1c57380110d2e1a544de83b109621b5206ec0150762002c5878025151a2c149c28aa30d8a27cc58540d98fc615e49c68434817305cc054d4950465021621e8b2080db470c031c253139500d600a81c4804b005457e83b1004a2b6434d800b161e2a3424492cf216247742114025802a2bf45738903002a2bf4031800b161e04740438ac915ce482458592cf25d6201403380250cc6338c1d8868b00da00d43f282912679019e21f923b16a643142898a0080c7005457e8ae712060054546800b023a4b3c1d88afd000a2a8c043877915922c3c402864d0dca375c91d80250cc6338c01ac64d07621a2c31f8f7300da4f048624025802a2a3400583b1000a2a8c5878ce30c9a0ec4345806d218a07d49994015801200940058375071600d436d8489001e018c13f8a0d044e442cb8f91c31396243400a837d0bb2019c04280751a3602e2033c2272ad2442cb8f91c3139224e41b284d91912019a042c76d06c23dac490808500d25a8c88984f3086e20f42a28273211102163b68f6b127e11044b786ab067208a466083030dc61bfa033c76d044e0d847b5910b2e3e470c4e48939139624844bd84410a6a046403380692d46362c21b8833107a4224444830480cf2e8419c896e802b002c012837500c609fc113910b07165c7c8e189cb121a236c4e48a0d001e1104312808706ca005436091e900ea346c4f790090b4222b4033974e802b0094007808706ca002c1ba806304fe089c885838b2e3e470c4e583610eda124422080350d8a0fcc322888b20163f9cb3986b112de1a0400a8159044606f430e811501b9018e007802500160dd41c58441006a099c1b0822700c60df46498bb12afa470c4e58093121a242426a8275010a0fcc05480cf033e0d9403a80b993de3f2c2d040a98c420c94106825a810b0d848058715037a096cab84063804a089c01a800b06ea018c8f480751a360e0426e835107e5018e005802506ea089c043836522160e2c01a971f2386024c48489cb121a1de4133829d07020e6419284d102261b1412a825b1bee14841f98213041e31ea012c0090049014623b8996804b02e4028800f001600d436d802513222a2c5408a4514be1db402082b314f9010618b804b01fa5d1c4398191032a0eea012c0250172002c0d84025806a1b6c02880b901c2003c38c800b0912036498f816721f201040428fa90cc2018c0548def0049021688590f9263e14d43bb83612e3e470c4e5897b04a623c45268a671bb2)))) (q (q (ReplayFast.packedGroup 6 0xbd414d8029814204d4b388b4b00523ab217ac00505360bd43bb8ed70e86373c2878505048201fc09196310c1d0bd614d82f501424c7c244820d1f5e0d741b9c6db05f60d8e05c816306c2442c75e88a514990d864528a5886bb0284179420d858a00141ec924f072a083411c83598486336217dc0a10a6a2a8454a8e7d152e2a7496a942928461d7c0c042b3a63e0acc2d142f5800a0a6c24480a1010e1fcc162809f1f5e0bcc32a83a30cda0afc11e87550f590bce08f931f05e221bc438819705e62a6c52393a9152e2a749868cc710c608a2179d31f05650bc673e87c72a190b1603e884a853700f4002423f96962b5a0f2cb4b1cf9028600281e501421ecc179823f10de21c420782f107ce0c140cfc74d0d62067c1cb423f81421ecc17981e504a6001414d860503ca0bcc17880a10cb608fc3d982f50fde38940fb80fb10e2103c0d28d35024508fe3d98253000a234407d81f70fb21ecc2408d4d0da21b3c3858851065a32d48d140a185e20bcc0f2829b01d602841f382fb047e340c27384af060a05a211fc08b058a08fc9b042fb800a079417980a105e20f9c02a829b01d618143bd82f52b060d440a9952d1c3a01fc0918cae81430a6c0f282f101d60bcc3bd80a105f60d46abf80048143001414d865b03ca0bc407582f30c0a1dec17d95831a063a74712807f048202841a441698c5e4d32050c00503ee03c438180a106b2216c7ce8fbf02d205441c681a48143029405086648693048c77842fb85ea0c149b042f5811621c46af82af10dd0bc617981e505361dec17a87b305f60d1c438840f1abe21bc1788005274a343caf2830504aa223c91486b123fa353c0828684868f0014302865b2aca0f74029960b0ac216b41a042fb800a0bd417981e5274a0a6c413878b11a252bc91295e506262f7c6b8854115990bd600282f303ca3ff417a808b10e2357c9b082f185e217fc348965485e3079417982ae829f0014302877b0cb60f74029897924fa071c29682f101e2053a17ac2f303ca0a6c302877b104e1e2c70e86b105ea111c18294c685eb4e541a9881705321eac1788579262201fa179c00503ca0a6c043834706920bcc23082f500aa0f9c085850d29220d0217ac00505ea0bec17e8c8285eb00146a4807e85e70a6c0f283470c0a1dec1178055021635dc28682f30ea6216a179c00505e60014302877b0caa4b8404383a285570014302877b0caa05f407292990c760f2c11e83e705561434919918d0da20bd4b9e42f385ea0bcc9194349800a19540be88d101d50d1e14d81e5244a2014128c0050c0a1dec32a92e1010e039412f87af292618ec1d1854b04a10bc67ce9255002d018e00286050ef6195494c82ab02fa039436880630796097c7ce821f06a60bc427e43458c0a1dec32a92e1065f0394002808704be08e4a49821f057e0e8a192c6d11f0d0abe4388197183e0c9445c841f15562aa40b1861104d6256c40982af09550c965488a95152e066c54e43058bfe1a4429341ed8caa18148ba909b0e1607b433241e5800a0a6c01e81310c0a1dec0f28baf2afe560c02a807f02a60c143d9886f25c61ac413786912ab909be002877b2afe560c03f81f9113604c418892771f3a005c1a7826e860b00143bd957f2b0601fc92780d503f213b474e8241072228da0f2c005053600f409881e5263e1224045852b10e2065c20782e700aa0c1420f831b034e0c44348869515aa259c18ecb6307050c6e3bd8f9d09da366c230834f06aa01fc00b85ad20f10c4644d81f30da23e52182c009152a2a5c54f8a61153a50a46a1830384563092173c0051c5e2ceca3141e5913604c440b833500461ecc468886f03f21a44aaf8f9482630014098809d03c90b160028a9f14c22a743b391f6856f310c6f18aae853700143bd829b274a0adc60f80f52a321ecc1718ffd1a0655fcac182c509ce01fc27184bb03062f8420b8f2707da1a22171c0f50f6654649d283b71e4a205c42c832f1c3a397447242b7800a0a6ca8c8087274a5264768931f17ba0a8a154d519076e3874472821b11710a6e002877b056e00f498f829b053a0aa45d782c5114a0da456f937915c62cbc8788b631e510b163bd8817121e3bfc3ec89dd043a026490c85470ce10af65298ca714990ade002877b010e00f498f829b05670a74154c8a505472b7c57089e116b2446c986903508e643d44b79082853b294c6138a4e8537291c9d48a971116331c6ba88050a3e2c9c3244291801243fc348886f05d2184c54891df0c6222dc03588df128a3b94074427d8d221f3c437427b8c265b52139c9b90cea2b5a136c99515422a5489b80ce80bb017457d425b800a1e0cafd41158d22184c8098a3d0f8a045212ccb9b0ce9094e12991af1529094e437823f917217fa117d299000908a60048a9d28fe3092111c1fd0e0d084e60a8004841b00142c0849e840b384475e8ad4838b00fc0e087ef038a076e00285130a161cf409741c5800a1d243218f9b0136180c2ba9080807f00140fc844f020206943218d35007d07063208004836f16bc69686428363107c4b387451d01067e0828680832b01f4862857923fd062e239827c82cf00149278fba82c30e540024159800a55fc03f401180120042099c69121fe46bc30982e90e4a033a097c09b2651049e002867d0b0215e41d1920d0fbe) (ReplayFast.packedGroup 6 0x41c74182671ab2537c20d8e1d00b61ac4a7684ad27621a04a8c81098cae17cc111400f804200a408381990212307c05b8a9115422a5454b8a9d25aa50dc00740b7805259ac60f94e7016e537c43888b9205632840cb8ab115522aac6b38384816f3cbc05b8b0326c63e0455840b78f8e2b5c55a8c3d016d06660108029020e539c3c582671d06042460f82b30db605b4091ce7d03310426002829908360b1430481092532387435882ee821300147c59365100a117c28b4107804200a4b35878b020e1ecc6ac819d033e042409186db02d9067e0028021005259ac08387b310de12240ce8871081e481417986db0c4a35640cf841f1e7e162c0cb8e610f121e2c0508833100a115c51483730eb5067e014966b05e906760028021005259ac08387b31ab21e2c133809d02121b6c0b68199801221bc43881972cd62a845498a95153a44dc0b7c4f7090d041e010878b020e307c08486db041a048c0b6c0b902c602848858ebd15a6049e1b48646824700a460f8aa115262a5473e8a97153a23345308541226e508c3b088188213307c2d182a3184e05ba083c00909120084014966b020e042440293b5281e33d43e38f711fb221c42cb8197165e53c2083c005012f0b1404f4021800a025c0148107024e06640ce87b310e21204207802107ce067a010c00511a24e340fb80fb034a048c0108cb50735048e468816d002e205c299812304c60cb4426875a833b025c083881705321eb421c80d10d02025c9ed40d1800a0bac3d585790f5a067403f845d057e03441cd419d85d605b49cf812283330edc10d80f4824f025c083881705524f6c0934107800a025c014877d020e0b8c70e86b102ee1ecc4688871081e1a04a6481990cc247120bbc81705321eac1758a290f5e44ec130801702ee1a02083c005102e041c46887df0202190c8ab95dd09be02cc89d4107800a205c3d587ad05d628a43d7913b013609849a580b2812f1e2c0148107012e23440ce80290cc2209c3a686b1040a226c6254205814217420ced21b0009025e0028029020e067440b87ab0f5a0bac2bc8439249e025c1cd8105195e1d320cec00500520f643be8357212e493c08c88d10fbe067402b928724fa02cc5be858119b10676a6480048233205c1fd4107800a205c05181090fba23443ef924f0202486c6c6938d0c86226c90681f92bba0084165915f020d042600282c50f5a0bac21c932902023c7c04d40a3800a205c04e83fa81430da40ce4097800a493c1ed839d01e203ec78f40298052021c05080a3012e435c1828029010e02840518097183e435c44a86a502322dcc084867310da4c8c5ec86cb040a13aa084c029010e02840518109183e025c86b88950d4a04649b686db0a6a21c4a6f88b906e21db4531411b800a1ecc2b587430a1e14141248241024601fa084c005012e00a405080a31ffa4e943d988711abe361ca6f40978052021c0518097095e0c1443787b31dae139c0b44097800a00a43bb8dcf010e028405193a5012e307c08487b3218a537c0c181191172298c3b6811a8213001401487771dae1d0c2878505048201fcb18812303065bc408c810910e90466014808701420e245504097800a028c01493a5010e02847fe95650f6643140c18c1f01ea537c36d8be10712470c05c816310f24ef2014c0a1014600a4045809729ce4bf418282af1abd025e00280a1014600a4a4c92fd244a4c4c75340298146028401494e7060a00a405080a3183e025c74187c70231025e01480a10146307c07a86db05f60da445c8ab50c8e2ac2014c005012e52640144097800a028405187f3012e3a0ca4c83e71d4e1f1c70e88710d62103c33e868124660e5c2bc95d101a1025e00287f30142028ca4c8ea7065e546404b82f11171046e051886f10e2065c07a86db0a6a0e2445c841f14c62aac08d8aa88713028c5488a95152e4b54814800a8233028455080a101462c0c55a8ae5187a0462033c067056703d410fc7c70a75028e05080a30f66087c1598087183e0e2443742b3800a087c05187b3014200f4159886f263e0e26348823e8567001401e821f01461ecc050809d1f5e35641bf8134843f001405187b30142087c15982c1175e00f4438886f032e0e22159c005043e028c3d982b3175e43143f287e30306494c437838987121b6c98f80a107161fec1c6816306c21db48858ebd14cd0e364498aa087174c7c43780a10a6a0d8c5508a95152e4b543518180871313e49bc88a505390ace002821f014200f4159421f800a028c3d980a109121894043809d0cd20b0401e80970db603941e582bf047a087c1b9c2551f5e21c46ac886f1d5e0bd60048aa1153a047e8e183c88147028414d82f5023e4c7c051823f0c261a44295862f09ce3b5a11fc23f1529028e002811f05ea0a6c1b987771dae1d0c28785050492090403f963102465bc471d81210146353c342437381420ace98f837305650dc620f819706e20e1e4038cbf1b0e0fac255437195aa2b8c08d8a7085172c0c56b92dd1612239c746917d06e233b201bc52b25fa168c95e853b19f600dc145411f800a0bd4043808b0536028424480970caa05f4072863b0796047c27392ff11ce220452b88a515c5047e00283d90efe097c7ab409785e6047c3af809686ff2d2cb38437b952a39f48d7435d80222a6c5a58afa85eb)) (q (ReplayFast.packedGroup 6 0x21c40cb840f0c4a122415982a305de0904b148d352256144c080931f16ea45c403f82f18d7e1a7c36f86bd05aa00de4628967184a23744bd8b2f102600da177c00503b64d92171c7b305662dd48b886b90ce50a8e00287430e82462c12482410a260a8a159c005058a493c15982cb03b634d43a781011e3e2c62165c0051f36190a159c0050e86462c6e782410547026c9298d8c852b2aec3b88a668517001404c87ef03f2226c22781c500b20a941889277002e0d3c2628463186e3e5213dc7b304f503de0048a9503662a5a04cc7750e824cb414540518012001404c800b038a00a40228489052a0a8c04a886f10e2378c44d86970d221a542078ad51576268454a8a6700a2107c07680bd149a2d8c1ed81fb01ee2232151c0290016011414a87750132209c24487b30e82139c1518507034e0574257862f06be2b320aec59f0d2221b456a89a1152a541c3e2836902b90a8e007900d003d0a5600580290132071402c829510de21c420782a311360a9433083110a0e1fbc0fc87050e161ac44298cde8547002c01484f91d5e2cbc7048255100a1ac40a24295813200a400580450eea12243d9874109ce4cb41458295054621cc2108c1f09762cbc79384731d5a0da43c888e90a850a8e3d987750e824cb41458cfb10da11cc5978369265d0a564ca8a95153e13e439587c504c50a2e3ba874106a2226c28386d103e60c94b66807e84c700244398b250c6d071600287752acd049e12a851f1fc10266002802900162454927877506a201fcb608005122a493c3ba835100fe040469a92530132141c0fc8a3a813300143ba8351122a01fc0808d8c80ef001448a924f0eea0d4403f81011a6a07141cb863f07b6198a022c77506a2205c4878eff13ba02cc04c930b0eb500de0048ac514ae01dc538400b8016022c01480452cd64bf443781971ab200dc6af828929be4b244038cbf0c4a160c7ec8c7f1066199c73040378016022c022886f024e00dc0b6c691047d00de022800b024e00a4b3580370db64bf42448199083e022c6ac886f032e098c14583710d265ac4108816c84c7099c597816f801259ac0458f1d2b7a5724a3d816e824f0014022800b25fa103c0939205008a002c14a41278c4a011400580292cd64bf42448199083e022c6ac886f05461b6c79f858b0552098c09396b08553027c00242a3800a0114014800b26ca139c9588b770d7245c2033d66b01162c045848ac503922be2022c00b005201140338289811621c46af8289082e2a9c558929f15510a2654e870d1199019e022800b011600a4144806710e10a261448045104e002c045802910de1a5c6ac88711abe0a8c45c841f154e0c6455542a3952206fc21480bc85130114005808b005221c46af852b00ce3564a778229800a18943868e0b0402139c36d936480cf019c20b820d954e1d945584045808a1224413800b011600a415185570a5635640cc88710842107c10686910d2a014455d8acd0512259a106c0450052002c1518557091206640458871083e10842078d590a560164413820d0db6028405c8163054a08a4395819e854b001444d83db0e4607ec1a7835524ee130c00b81cd0da2053464d80fb282d08360458871083e10846ac92bd275a15943868c6704190a8e022800b01160a8c04a800511361df41ec80291b460aa2151c0050efa0f64022800b011600a4438840f0a560a8c157889b17e60c44201805705490abe95e876527590a8e002877d07b2099c02284890016022c014819910e2103c210841f0546226c154cbf328c6100c02b81f3054b4b6491742a38012022c4388d5910de159495e93ad1c1613d42284045805201142ab82a30912209c005808b10de1a5c34a8d59033221c420f896700a20c7405042a3904e0114131c0290aae002c0458d590c4a12244388199081e0a8c114c00b011621bc050826304524a42151d20500090116002800b011621c420792050089098e20f800b011635640cb80a104524ed405c8b4f1022204c34f959a8453107c0cb870d041b0804a19911b033f1d144b34199811635642958871032e2a7c54e870d286608a2022c0050052015c1ec877d06ae4a1c15282550442002c01480451d5e019e5498765153901167578a9f23722a72005c02900ce0834005966b29ce1a443c58045040a2d2c0cc819f14c1066610680290f16002c022826703310116563804515c908fe4d0823e841b019c106800a828f2dac2a48021062a18ac34584db028d0836413878b274a01d40508a9683cb2a4c54a96d91539067612b82b480cf0794033800b0f1606741bd41e580ce002c3c58109000a00a4b35820503ca21c4207920506fd08165d58d58833f00244ca83a71539067660f8b4b13e106660cc8b4b08e601d44d24199801226541808a9c821302845504067904e002c3c5802900ce12bc2238107157a5b5c5704107957601145664067800a209c244800b0f16019c3ea80b7814259c2033c00b0f1600a4315802195be0114560401f8c562b42007c691003d002e01480212cd6041ca73800f0f66537c6ac8871032e019c08480b715222a5454b8a9d25aa50dc0054109800a106c9128e1d100a1ac431e84ad27621a04084936480cf00a4010966b020e539c00787b31ab2537c1338e830332019c09186db024d06660048625004200a4b35800f0f66) (q (ReplayFast.packedGroup 6 0x4894178886d20a62d3c5ee8433159a269417f8aaa80f300d4000807904a600a40058035008a01e400087b31a06139c0ae84af02d101e60058029006a0114000807910e2357c60f92251c3a201440986b1028a09547578a910852047206ec00101e901e60058029006a00043d98d03265a34ba01bc3b72bee3e9a01ac001006a00dc03c81ae81a300147fe8d0f1f5a159c2d6805700fe233c17e91fc80f3001401a800100161e2c03c82b710e2103c06880ff1a6a4e22068c0010f1601e401b800b016e537c01a931f16960afa05bc0050ef2091c85f93c880f300dc01a8001274a04244478075111a1f3c8e186c7105a01e405b8b4b082e266205bc001132a2a4488a82b080f31254555405180022d2c5488a6129ca0cf48519719056100de00280350002002c3ba8351122a01fc0808037000a0adc438840f0b6500de002800b122a1dd41a8807f0202060c01a8029104e00043d98ffd274a00dc92e85b3016e4c7cb38840f07061f141fa80bc806f0edc7d3403580a200dc01a800129be21c42e38d5e80a300dc01a8051000a002c01a8037000200a43d98ffd21ae21b498e8b7325924a649f2931f0ce6058c36480790f6e03160208a7080f304bc5848ab514e61f1461e83d080a300049b64037800a000400593a5006e1ecc86281010c861cfc8d14037800a002c00080291ffa0b1414c82cb0a16223470e8533100a1ac43d6821d0eb61cf40688680806b001400580290eea0d44022891500fe0404321850b0692090469a8d391d3900060288037006a1ecc437816d006e03f408a8079000226845e68f83018901e601b8079006a1ecc43780fd10e2037408a841f032e1b6c0c58ad52386067206ec0fd022a00d43d98871083e21bc0cb803700a2037208ac0350f6600dc028848900522a845498a9f10e21dac636819702cd03f601a80790db600dc028800b0fca1f8c60f808301ee0d8c15f40f7a4a60012041cedb000900d601b8051091200a401a823f0d22184c87f886f24820ba413680830f161edc08a827281071a4430992411696042201ac005005201440058ffd1f5200dc244803510e221bc0cb808302ce107c06e80f71dce26d207bc00500a200dc014800b1ffa3ea401a886f10e2065c041848902ce107c06e80790db632840ce8a1681bb26e45848ad7281e3ab48b886a3102206e4344896681070014014805100163ff47d4803510e2020c20f803700f2307c3c5810910de065c36d80b9194203740ca89671576299ca838e610b36192c81e8e6281070014028802900163ff47d4878b021200d4438840f057e03f41ed8fd902c2201412082eb010500d602880790db600dc01a931d22e22cbc1b480b91ae2045c36495bd1c4e2fbc3c68ebd0b5500d602880370f1604243e687cf006a21b407b8421183e01440848a1f01bb00dc03c86db194203740cec0b9032b18441c240dd9942541c06e91190d1d03de01b848901ed00d6028878b021201e436d803710e6307c07e8ca10172058c885897b006a259a07ec037183e470c07e418b832e0e1a0b3c00915422a5454f872b100e3f64a784115958e2c2408a8ad680f30144014803709120b8c03c87b310e221bc27c93ad0a76107c3b58ca102ce38245978eaf1d5a11cc1b4856d037227242198ba711d6242c0e9819d0a85059e4038cbf1b0e4b4c63f856d08ee26b475e4079800a1224028803700520b8c0058ffd1f52059c43784f90a7632847738e091d5a15942b681b900f225ec15e931f14120c120b3c051006e002c38c8167263e062c5ba9171025e4c7497a911b206a1af459781b11d7a56f20c5c051006e059c98f848905c61e2c08482f10f9a1f3c2e88ca1084238245b2896f15a204fc05c41678912014401b82e30016049403c8b75263a309c88d818a80f300141ed8ffd079a0bc4207816700f207d4ada4167800a0a641ed8ffd02ce01f40ca85792b6a07bc3b942f190e613e4597847306d220147eb42e3847e2e6c1ae403f958e29cc52c927b15c900de0288037045e00fc1718b1f02690b8e01b822f00a24c7c01f878b06fe11620edc0052c521d043a486430c76026c7cd8391072615dc171403f800a0144014800b2e223ea40ed87b310de21c40cb8037007e431494c931f0db6189415f841f1cc20bea15fc029263e2a845498a61148e010454b41db800a00dc94c800b00520144b888fa9263e00fc36d86251c2e0bcc15f81db05e258a443788710a26065c03f82d51cc20bd417dc2fb106637fc182c8a501710bee1b080b885eb2a847648a9e85e70014321863f0e7a2e3a178c005001600dc01f805125321b6c15f931d165e3ab405c81131bfe0d820edc0050136076cb738f731f360e441c9857505c70ca484042bf800a385c16282cb00fe076c15f874f163104be3e687c3161100de01b8051091204bc09282a386ba4c9c4d6412f80a2122498f835c806f0014014805100165c447d4862509120b8c4378871081e065c151812f0e721cec321912b020243145ba91710d7e1a7c36f86bd006e107c1708aa1071e2a4a01bc009263e00da097c00500120a8c028802900165c44171886f10e2065c2078625091204bc1208d350e8e44ac08085ad263e4f242248b7505e245c2097c00505de16b4285873f025d0bbe9b2800485670014b6090c48547001400480510052002cb8882e310de) (ReplayFast.packedGroup 6 0x5fc973809720361f1c3af8cf510e2108420f91671696278c2c5809e812f02e4000406798a232846b8910b12f500d6041800504ce1224000814f006a019c0bb809d03320194057809683331224133814f02ee00d40178067024a0a8c0594177805e59ac01a85a3183e11cc7048be12196520495f8cf50f8e07249bc8b9115a1019e0178b7500ce5ac20a7c005005e1224000803d02fe0194973814f01a21a6c63b9268829f0014000803d00ca05fc0178489015e02cc8b8800127520f0c14e40b3800a027404b40af87864c9a033c02f261a59ac27481991ab240d45ac911b033e019a017c00500020ebc05792b72d6a001400080af274a02cc95b8bf5028a08bc08883c3075e00bc44786b1051205dc3d988d110e203ec9324111800a1df4a57814f11a20d1a059c00119fa02be0028001075e02bc726803d01661f540fd81110eea0d44a9681d1103a3e740f986030fda340c64d8509039e03c442041f3800a07ecb96807f17ce03ec42041d18eea226c0e886030fda215a0e8c0050eea281a088c005000202bc726803d01661f540fd889b00b2067409283af005e0442059c0af0002349c05083c12a1102be0028001075e1df41ab80b31136034c0bf80af00ae426442f88611f3a03d404e81f30cc241b2069c00511360d5c3be80430faa5c545f9924f0c0638347ce81d1193502ce0e28001075e05b4059803501a6019433181e501a21a6c0f5c52b10de1ecc08c41e5800a2f1c15440d3838a02cc01a835703ca07ac06988051f3a223423195eb02a3103c77140d3838a02cc0f28001075e19740f58035011607d410785a704a607bc10b815101a6073c11f425383ea071405981e500020ebc32e81eb041e169c1ab877d1c1a095c952821704a5095e00281f5038a02cc0f28001075e19740f580350116083c2d383570efa38340b680f104a6034c04a800284a700140a884b72611083e0fa83570efa216c0c580b32e3a00041d7816d03ca19740f5807d05a201ec0e280350116083c0f7821702a2034c3ab823f812a1a1210bc035011602547f2420f8efa005c13091072e06118c2e491f90cfe223a0fac005038a02cc00083af03d605b43be924f03ea4eac1a041f5800a493c1ab885b0c0e029496c82d3181607d4a2b807e83d700141ab877d0232425c468924f299107960e280b3006a028c0f2403589ba00d20f2c08b000a368c90241d3800a16a49b240b3800a071400083af007a05fc03281af0cbe074c40b80b283a70004032817f01a206de34d852a816700141ab877d212e493c05981b70a5a1d6c1428394836f0d5c3be909702da0714002924f06b20e52059c00506ae1df484b924f038a4a1c18f960b038e02cc00b807f03d62eec0db852d0f5a146c4278560836f157c427926e836344d400241af800a05b40e2809d021e022c04f80050c0214346f181b6833b0f0413f418b903a17dc42d417f87860e020b6c00504be5d12083c5091a0500a6b848028805f209c0f28c1f005e19d45668abb15a6041c13c8b59017905a633a816780222b420aec27f07ae0e020a6ccfd000105161de83a0825f0e841e9827e823b298c536848d14cd045e3d587ad02fe15e42bf968f25010456a7188d110b900e601c800482230424b7588cb098d042600287d5069e03f41529505193503f63678a2a81eb0014927947728c64b641958b4881a30f0c52640b98786291a050c3c114d901961e18a5280a31e046da4029800a1f540fd837d029a035c2f7400b800a3ff404e80d08003000413a800b06ea13740568227221632840b18d871d5e3ab4463809311de244c1b48543041e0ad416d80652ab1002e00080f50002002c014804507e609d426e8051074238243588d0b0906201412a814480a30da422081c500ee09fc1be8be1165e43d43a88eaf1d5a231c4e5825711de27fc2a1879710d100a6000800b010e0df4413827508820da41138bb11926382436480a121ea3ab480587151e09002e413800104ea110417b8051074212d400583650eca00a41be80b9082a028205cc00104ea01441d082f700520df407e86db104e0da405080b90e1a324a014c00104ea01441d080fd0222001436d800104ea4a64014400b8002014425a80ad00020bdc41382750016176408440fd8a9e3ac2005c00100a209d400580dd80c60aaa028c00105ee209c13a805106fa037407e861302130da474680a081fb0bdc41380fd0db602e4050870d022d03f61be836506ce0bdc22082270a9e2f7410b957d13d50376000805104ea037407ac4dd015903761be8091066a16fc64a822681230df403cc3ad05ed011e30986b50d0e46d40234051800a000413a84dd006a1f5404840358a9e223a014c3050701002e2a78e0880030014005803500f200a411f869110de00043d98ffd1afa1f3486b878b21fe0ba430992411696014414840298052002c01a80790002106c07a94df01ba21bc43886db032e03f46af88952592201c6c38cbf0ed64b7c7ec81bb0ada122c24c8c031332065207ece1d0d6219f400285792a1e4cb438387011df6519c33040f5800a002c01a807900021ecc7fe80f521ae04bc98e886d112a40cc9ad84672dc612541f6849724ea26e416b40f5806a01e4000878b01ea1b6c08492250f9e307c407811d16ae02e45549423032903d63c587b3006a01e400093a50212))))) (q (q (q (ReplayFast.packedGroup 6 0xfa443880af0a5610ac21492bd0aca0ef42368d650e1a46e4a198ca4807b000401e809f800a078c04f403d8002078c01e80b8819300141ee80012186103c8c880bb0685031e002878707ba014cb05802929320edc000807b063e49f41668151282501ee002800103c6027c00081e300f602e62059495080e2f8c2428685039a1ea42c087a7036216ea04fc2c9267a46443ee83b4811b0014014949906ee2aa203dc00500024644300800103c61f742bc88571dde1a1201ec0050002103c8c880bb1dc500a600283db000210ec014839701ae59ecabd8f2101e227e404f837d007a02341ba867903f601ec06383f2813f00141ed8001087600a41cb80d72cf655ec79080f113f200f4046809f03f643bc0a4807b800a01ec000843b072a431481d92bb24be2014695409f800a00f40468001087627e41ed8489024a003c99380c8811b00141ed8001087600a41cb8f2101e202340fd92851182367c00b8245223d023600283db000210ec01483971e4203c4abd85752cf601f428484e5079a56d412781ef0a62005a01ec00500520f6c000957b08760e5c79080f10a121fb46814029800a00044fc8029011a027c220827f05ee0dd41be80b90c2600f41b285db1f9634643b091c312de04fc11340b9800a00044fc8029011a027c1be82f704fe3ebc1ed843b017200f41b285db01de416c7a440ef86ca0dd41be87610db6110407789570bb23462077c7c90bce451c32540b9800a000404f89f90121027e0028029011a00044fc8489024a00f405c8273029e00244d08a6715a6027c1d340b9800a000405c886f029a14aa05cc005001202340008123005227e424486db023e02e458191371f5e058c1f486a501de4bf478e8fd9184903be0048005091200044fc8029011a048c36d811f0d4a02e4581913714de3ebc0b181fb07b610ec1f480ef02d221c461282d51f6601fc4028579170644720b4c005029b1ecc04040b9800a00a40468faf0002048c01e89f909121b6c08f8163017205320b1c205137102e60048faf28f613dc244800107d202e4352816301164bf40b495c082c70024a3d84f7091200041f481630f8e21c479181698606121a0b1c005001251ec244800107d229cc04087b310e20c0c791414d8db63ebc4ce8ac719ea1f1c89b86a51ace060455e411f9f5e2684569809f15ae33d43e388710012047a091c005005202347d7800113f2122409283e9007a02bc091814d02de058c0b4416f801200041f489b115ee4af45818ca70bd621cc89b818f0dd905a600280091f5e122400083e928f602043d988711ab2329c4378f23032e30941158a6c829b2b1c56193ad19e9048e004800107d226845338ad315762b442de8ad70ede1f1c98686a1184a21c2046c005000227e40948043029a0d942ed802906ea0bdc220966b04ce0f6c21d84890a4a048c3098fcb0bde346406b839d04423c8c4bf87cb1aa2470c4b7808d126a04fc406882b0a5235120b1c69100020fa404a827319ea1f343e789b1019d05360028029008600044fc8129091204940a68273029f1a44309800107d233d431789b1158613cc13e80ce829b00140048029008659ac00089f90252099c24483e9029a022c29592fd1ab21a943518c2502de0b947ec95c11605053601480010247001421d85e1010102e6439886f05d200041f487d109ee098a03cc0050c26000421d8bfe8053001400089f907b610ec03c80b905ee0a6c02c81230e46089c014810882470eb41be40b9800a000403c882713f20f6c21d8125053601642ab80b903f6226c39184c308c6307c084867500ea2b3205cc827091200041f480af006a05a45cd89a0815f0024045852b1dc6356495e93ad032e33ec386947f16f6309203cc005000227e41ed843b024a010c5f9812900f200040948267015e0abc0f540af904e02bc12c8034815f0024771808b0a56329c95e86a50d462ca42434035800a000421d81e31662118c378888e805f18bc01686748003000401a802f256d025e55a83d314e500be000803517ea001400083af2d6a025c0008035028a4e94017812504ce034444780b919ee1b6c1de80ae81a337d43af96628173000401a8145274a00bc6fa8e83111e1f1c102856d077a5c4c555804d1551025e00280352532053201cca6707ae293201ac039006a00bc0008d27033a025c04f902b206644dc6508c1f12de0f04050c13f14d1027e1e08a66812f0f04539404d82c63af201cc0350002393401a8001033a00041d78035005e00e402c80971a4e028488d804d206a328481582dd1802267204bc00503f6473a026c8f91c1100d6244802f0002099c01a86db013e01340bf80d1012e406c04192e701721f1c67a875f0a6a21c435286a3083e35646508c4712de20d441e8949101a17b205cc009203603440bf966b25ce1f1c67a88710d4a1a8c24383c305750136002809f006a1b6c1338489005e049402180832cd602bc13a84dd05ee0df41ba83650bb2089c447957d0d821b2c59791c30866272449f88bf009a2e72057c02f0246002460f966b015e40ac6508b4b017244dc819896f08e6382409f8e23157a2b840da84f70f8e121c6bf40b980122d2c650902b2cd616f455d8ad30f8e21c421082191cc220f2057d66b158e2c0c56b84f728f62d6481986a8813f001401a86db005e00043128839045e) (ReplayFast.packedGroup 6 0x12195cc1100090ca60048616864b59ec00243238012177a190cfb5000906160c28004863b2f1c0024319aaca001218ad0990009043e0878004861719b40024235846a0012182c96100090c0e2d9800485fb5ad400242fb8faa001217ac00919b50bce7a8800485e33d3400242e38646001216bd11f00090b4e9dd800485a334d400241b3801206ca06ac0d500090b2e3918004858b1b6400242bf8b1e001215dc5c500090ade6e78004856b5cdc00242b1a7920012157d6310009026e04d800481e303c4002417d82fa0012151cb850009027604e8004853b3ff4002429b9a4a0012021c043000904f609e800485332ab4002429180123292144ce3900090a16afd800484fb00246124279a3ee001213ad4590009052e0a5800484db27e4002426998de001212dd2330009096693e800484af493c002425399920012124d21d0009091e0048b40848b00241854243a3220012120d0c3000908fe8c98004847b42a400242399ca2001211bcd91000908c66878004844b3034002421b9816001210cc44f00090406080800481ff03fc00240fb81f6001210bcb310009083e0048430840b00241184201873600120fac397000903a600480e883df110c00241eb888a00120e6c43b000907261c98004836b0e44002419f849200120cec23d0009066e12180048333091c002417784720012097c3d90009045e1ee800480930f6c00240319f2e0012017c029005e10940028049006200041178775008e04ba024c02f00521094000803104b600a402481170eea0d4401b412f86a22e14027c1171a0603247888ef0805f00040188029104e0494097802f009e001407f8915232216ca017c00500621dd4abf812f005e096c01480370f66006e00d886e825f001401780010062096c01487752afe045c74e8d03006e0904117932d01923bc49638bf0822f00143ec87ef088a05cc07d8d352155031e2368aa881534e1c002409f800a1f648798dcf2d9d00be017803100523f144138125009f307c33a80ae805f00bc0008031008f0324023402f806200a4000802f009300141db9565008e1f6404f81e300a2045c078901929c5011e00287812b0655fc8c8807f02e603ec69a934e806300c4027802905ee011c24780490c3610940048029025e09fc1d0922d06fa11040928227222202a425c8cc10dea13c445840a98db6110400080c907e632641258268809f08bc024c0c700630664014804702ee4adc02486db104e04940008031009e21cc437852b081e1ecc40b86d3080e118c03a8968809f00a409286910d2e17fc34a89a115a650dcb8c88b712ce11b460c88f7111a079c8674031800202a42ab8029256e1b6c41380010192022c4388d59032e03bc351804f156229bc561929d160210a42368c21118a01ac4b7896717c2204c49c894b16c617c409f803103723a64b54849a809f00242ab8029256e0004064808b0db621c407786a3032e356409281511ace047cae09437044a177c027913308da1bd20ccc005253201220bbc049008e06640cd802902ee1a442db85fe83370014024865b234906660248047005202e429a804f02ef21bc29587b301d5013e0148c1f0db6209c00080c9011621c4027814f02ee063e3b38a6314e2066c534404f832e022c01480ef0d46013c0bbcab115c22c040b7c4290155013e01492b7024a0544a1b88c500d622fc4b9804f08da048c4468be114e2409c40a415182462aca054c0a910e5053e533876715a502a6295840f03c602a2024c151009200a41db8001003621bc0a7852a803700a4345801b155d054602380490aae00a41db8151256e00f410d81698a563b8c67d8123257905460028001008e01242ab8029076e4d9480e821b0cfa000c438886f0d62078c03dcd59253a08a4907404980f600a429a800107d22dac2a484d711120c545f595570092116a03dc029076e011c05c92b704361dec438807b10de4af467d81230ece0fdc533412380121c34437819700020fa48b38e0b286651fc03588c9184a2514489846d18323084a0f8d651909047608e8a6882230de455740b9a9320012023c0050052049413380b9008e11041d082f702464a641be861302220d942ed876516ba34643199719028a186c03a888d17c21bd442489d282230444091c04706ce02e401483b8808f02e40238827024a09640029299005202be2db8aa8811b06fc05e4047811a02e44138123015e068c0a48047194d02be04680b9024600a41db826700020254057814f8f6608da091c00507ba00a400091c7218651cc3418239081e0004439868b0b861b04aab408d817200be41380052932003c092808d0c2600ba05cc0050052000405c844107420bdc06386db253203241be83f30b7e04441b285db0eca326439787c10bb2089c5ae8d1904d1031e01480f8817302e406380050002032404592990052048c1068871085610a460f852b02921a8c4b3814d0eca4a745808ae10d9618444db8688829b2af45628d712afa1a220a4c32115a5048e00280010192022c94c86db04ce00a44388d590a5603bc08f8ab116022b0c5708d6f085218444db8d54823f00243518871032e121c6b395c109e218b42f482e515e221a2077cd5915a60fbc10040c9800a078c00182330af23d3a063c1110173099c01480c7019200f405782af0a5502be004808b0002)) (q (ReplayFast.packedGroup 6 0x6c0a282f706ea0e8409280010c36539460c80cb111a2f844028053044e153c6b78c1b045e2724463837d11fe2e9c47b911119ae079c40491d50935014e3d9835905d637243698fbf01e25bc200dc02f024a014c00d875d01d20174053828504e621bc3b68ff6814f0174074801b00a600bc8d78bd48037014c00d86db0052049402e80e9095e03fc05391af17de2aa41de886f067e1a5c438840f085222dc4b788f7017e2b4c19280fb14cd02fe029802900ba03a405391af15520ef4437869717de03fc19f8871085222dc47b88c5174e23fc4b78967095e006c36d8125017e03ee8e4833d1a7e16e4234849b03ce06ac361864e817f21c421483bd13b221a48868b8b299e3612053c05d00a646bc56640a18012299a02fc18506050176029805d0d8203a460c805e80bb01743e387b300a6006c36d8029024a2b8414e92b7155629a4a72833d08da2d1a02fc05d0f9a014c014800107d217fc5558aa9036621ca02ec05301d203fa029c01b005200bc000822f00a601743ae8faf1f521fec60f805f0f6621c420780fb218a02843b68a6314ce05bc53840a1805e014c02e8faf0002006c3ae8fa900be00a411787b310de21c420780fb218a065c60f87fb156a2b5c90f8b090852223404bc8130329017e3a087430a1e067c12180fb00fd0176000801b005200bc02992b700be21bc1178871081e03ec02e86db183e02fc89b8197012e045ca72842912de02848e4833d101a029c219411787d2298c13e82d51f6601fc06c8f1a81f705cc07d81f7034902fe0cb8aa914ce33fc21489e280bf00a400d822f00a64adc02e80bf0f9e307c08b942300bd045e3d9805d005e00a400d86db00022aac339846d29ca00ac0d38e22817f1f3c3e68c1f15522b3423694e5221635bc4e88e9280bb025c38c801b045e00bc0148053183e4adc55a8ad7243e2b9402e9429237e477c6b88be11aaa3a0204bc0bf012e006c117802f0052307c5cb87c70f9e2ac457091df03e102fe00d822f005e00a40298c1f256e049455a8ad714e6487c57292dd16060174a14912d237e477c91688190a9a0c8a04bc09700ba014c00d822f017e2fbc30888712afa443c89b912d035202fc0148611225a44dc438910f2afa006c36d800107d22ac4531827d0ec20ce47d9883d101e26aa05fc02915c22aac4d2923114d233d419e86a30d4a50dc8e48d3f29ca20349aa80a7814e310204bc05d00a6006c11786db00522aa44d08a6715a621bc438943719fe3cfa02ec053003608bc36d8029005e049455a8ad714e6025c4dc8ae510de50a443886a5085255f40ca88b7014e35bc198805c80a700a40178001022e0bf40c4875d2cd6014c12c80bf0ebe03cc94e81558d62076205fc02f0002045c17e81892cd6014c014841b0036196c11780d1017e21bc0aa81d517aa1a944388c1f156a487c5728429093622341848194817f1ecc05f84e88313045c17e8267003608bc0c4824104d6087c5f7861110e255f48879137225a06a410f8611005244b489b8871221e55f400d86db00020fa4558827d068e470c17084f70c29087e0148ae1155626941de846d10de274435182ff10e250dc4468905068e231410f83a484d709040c4811705fa099c00d822f0db600a455489a1159a2b4c06383bd10de35944389437111a35bc79f84330b3623f410287368483062408b82fd04ce006c1178029005e2ad456b89b9243e37d45728b031762223c4e8942910e21b2421488c5068e35544468587043f13c40034189822e0bf400d822f005200bc5cb81890f8e1f3c4d88ab115c20ef423689d103e353940ca4189800200bc08b82fd06b2069c00d822f172e1b6c0148125156a26e490f8df515ca4b7458189d10fa6062413588f303ce308c44641a9a9ca4d1207fc02f024a09ca074c22f0035017647b9694802b5c6400a401b8036017404a801b00ba12bc0078029005e04941398c1f10e61edc3e687cf01d202ba02ec05d01fe21ba0a0c11705f903fe0a0805d0052006c43982e9183e470c070946905ba03fc2158aa8828300bc014801b156a2b5c57d848d15c9017602e802f0052006c29d81410eba1db4142811c8283050400d805d26f200bc29d802910e22fbc2078197064a470c08e81f103522aba0a0c01b00024de4017853b0f66167c3db87cf19f600ac0d38bef2386442c4bd80e10d42259a02ec05d10de0174017802900364af429d937910e22fbc8e1814111ca1ae40d4c42901c105060148d7117de223c6f080c680bb00bc000801b00ba0d640d38031003600bc2de80ff805204442468e75065100c610f92bc803700c400d8029005e00c45b5854909ae20ac90f403181fe000401886430282144c39f8268828303fc31f8643030a142c12082d102824552018c029005e00c400080b901fe06a40bc835910e2103c196864308724074a098e030cf900c60178001022e0bf4190840f048600c443984e900ba1a2c1ac857902f2000a0f8c029194e1ae45ee8aa912b611c421481f086b31ecc01584e881d30494318819300d623144a288dd1dca03a2194c125077a11b444683290925002600483a686030024180435580120dba02dc00900b503b600480ec800b0ffc002434f889600121a3c009090d020604080048187030c00243438afa00121a0c8cf00090cbe8fe800484bb0974002432d9906) (q (ReplayFast.packedGroup 6 0x10e47668a230f6215e414c405d8002006c074808116de19a435885372b6e39244478d931a61016e000801b00b64a1411991d302420b1c12e81390136455202dc01b0002028c133801d00f618940b18871081e016c981805d0a6a0bbc331863d095a14dc8e9405d90e210a4437819700360174986943314a62b7c432895280bb189446283472002017202dc01b17ea2ac402d8ab481470274040407b8f660d640408ceb02f200a65b7800317c615e4054401d803a00a4045807b10e23564295819701461a542ff869108522b540df8966814700a4045807b10e214ac0cb8d59003a209c00083e901f605a436d80ef0d46028c214896f12ce2524470893d025602ac00d81a1034a382c898941f040d04ae014808b003601ec6ac852b10e205a436d80ef0d46065c00083e9003a03ec0518f15011621c4214852b0d46065c6ac812b01572c040558ae0825714d4438842912de24dc6b381230036295c5388ae3032a55f42378331111a126c813812b025a0a4c01941a5803600041f495c103421c343cf8b79041231920d0ca5714e2154c5624169803a006c07d8f150052022c03d816881f700a4045807b10e214ac0cb8d5904ce003436d80ef034203ec08f809788522c04570809718410686014801b00f614ac045887104ce003436d80ef0d46065c00e853517ea03ec214810f804e022c438852b032e35643518429118a23fc4b3801b08da2f840878a5516020bb4344410f8036048c4ec94fc801b065c0458d590aca4af48dc870d05ca50cc4b38291127a0034104862280f700a4045801d104e00041f4807b10de35644388197021e1a540d080a394c62ac40518ab2821f00a4045801d003601ec438840f10de0f9c0fa80d7021e0aac014808b003a006c03d8871081e0f9c0fa80d701f637e413c80fe80f700a4045801d104e01ec4388d590a561a5c34a8145034310a40c5c967037e111c5714145803629248f48aaa80f71df4014808b003a00040a28063250a21c47ce886f00f61ac433e868114521ebc3ad814782f609844608016828b099c014808b003a21c407d81418116356407f930310de382c386859b00b903fe57c8c1b15c503ee00e801b17ea00a40458151156100a6014878b003a00f401680ae807b0004064803c8053000440b95cb003a006c01483e70282006c1f380010f563724169824d013615dc11f40bb902e195407281c7122100d6000801b0ef6039c1f3814080530074012878b104e006c1338bf5018200a41a28447263e2aac55e943708da11d44e884e1120221941b5836d16f6081417c402980362fd41678147022e135c5b597190a6a4c342379182804b000401480ba803b00041f48489003a0094045852b10e235640cb803501f602fc34a8ad315aa028c53340fb80360074012803500aa022c438852b032e3564244800107d203ec36d928501de1a8c13e82e105ca0c6cae08a5514de0c9c56140fb803a009401a801b011621c42958565257a393409140358036022c438852b032e356400081cd09120fa4097812902da1a8c13e82d501f64d3a012c01d104e00043c58025019200b42238acc804b1e2c00e8489028a00d2010c217038e367a00ec001039a12241f48021011600bc012813110e235642958197030a1a5413e82d501fe035c10081f5046a10e444d81cd211641cc16b8f9d003a11f42508461217103fe045801b10e200041f48d590a56065c34a827d05ca03fc8dc8186830b00040e6810f01ae08043218439203a0b5c33e847d01f9043e00d8d59021d0096010802f0116122400083e910e235642958197004a0084017801b00aa00040e6818508c6367c23e81890cc630dc25641898ef648a40e385fb0a5e09942ad863904010616000802f003614ac0458d5910e2073410b82d70872087410080d70186043e07f8229252903fe00d925a818705e43bd92292e061454296817a804b378c34a80ff004a2be4051c24b04f900be00081cd00361df41548357013a062c1828d9f113600bc203402180020734413878b102e03a4ae580a301861ecc3ee88d105320404100823502b609946e189111bc648a425281a10041030eae580c31b92367c11a81010d59028e08780a282df00b45cb4167832e09f20a2c02d1342059a0a0c7dd053102ee05d81e30486102c21c825a824b073415d847f16cd045e00d8e6703bd03fe0088a6c811f022c29580a72ead00b6309869100020fa405f88730c5e10ac214802d21de21bc2ce806b116e25144778721099e023a07dc10503e902fe34880bf10dd03a623e82c705ad02fe309869100020fa4439862f05d200b42ce80ce814f1a5c34a873128fe0a44105820910d21864335879f15c501764378871032e189400d947f068e1cc435988c50522198c497800d0a6a13ea029c29b046900be6d5821a8053000400d80c904ea02ec0f18243055201fc20381010405006e017801b06ea00a42c6876d00b900a6029801b005201760a0827e805300a400d83a1005e0dd419e8145024a089c30d8be1014d014e00d8029028a00bc1ba83a1024a014c13f833d00ba164469f85b9044e029e1d0861b29ca35bc60d911522da126a02ec01b00a609fc014802f028a0bdc1ba87c90f96186c014801b074200bc1ba833d088200041f49275222a0912029c02900360e8402996d3044d014e1338029005e) (ReplayFast.packedGroup 6 0x19f208fc243080e10140b9942e821f25ec4e58f2710de21c43518efc8033006c0eb846b0032125c20780ef81ae0cba071d0ff081e34f4197407d80fa067c11f40cb83321e0c1098f770fde0246080826880f70edc7af8a0e80e3006c98f800107d20186348861321fe19d4437900d2bb201762ce82468013184c3f84005800a0bdc00083e900120e8403083f31dd201741ba85930c8a149432995c5197e59e4038405d800a0bdc02e837d00c20fcc64c8441104e01ec13f824b0122032c4b3409181220014004806107e62d8c30d888c8197006c002805d06fa0e0400483a107aa089c30d91108123001400483a11ade089a03dc00500120e8402e837d00360e0403083f31dd20bdc64c85bf07aa110400083e904ce186c5f0888f060e01ec4bd891712ce077416f407b8882075c0dc945306a90186002805d06fa006c1c0800907420bdc220806106ea539404886db01965c64309924317ca25ec4e5807b0a6a1fc428040cb800a006c1c082f700ba0df400483a107aa018404886db06ea539422080ab04fe0cf411385d92afa35bc4bd894f0196354469f91130d562d7428040cb83ba443c24e40ab8002186c05f8155111d0246002805d06fa006c1c08009074201841ba83d508820d9c30f861b29ca2f5c26d89cb111a126c19d8831105d01860028061000203243c58827088e089a030c82700021e2c002805d06fa006c1c0800907420f541b3861f00c2136c0f1809108c6101c12181eb12bd02464468c2317bd002600282f700020fa404883f300120dd42c985250ca6571465f8d87061a0b64038c2091285002604880710156226c36d80050b7e0fcc00d805d06fa0bdc004817f04fe153464c824b00360e041be8441044e17648098b7f12ae06440718e0481230004002801b070201c401686c480f7001402e837d0c26006c1c082f70882176c2f78d1901b635441414071800a024402ec00500e20dd402e807b07e6186c6c3407b800a01c41ba82f700360e0402e83a10882000430d822712a6044c1b5836d111a01d46b8886510ce1944219807b037a1334397408f8036000494291a70c7d0176002808f00b902160428dc304ed0176002807106ea000402e86c5019501760028071000207341ba83cd0196028c02e407180e202ae002808f803600b41c04071800a01c41f9801b07021104113808f074235bc055827f01f2186c1558c21022648b44a98be106ca204c1b685211dc102ae00d8005070201c4113808f07420f541f9844104ce186c07c8c210226254c1d5806310260dac1b683650a42453a047c00500360e040388227005e057413f811309120fcc6b8808f0db604c41b286290143012c29181370d12063447881e8811f0014113801b070235c422083670a9e4164663895b042a35d2038c01b000a0e0400e802da3d2089a00ec00102b60092006d2850635002600081cd00361df4182812f06ae11840a1824f00e204f440e8e0c800b006c004802d003a4bf4207800d00020d3c000802d00120074244808f15a62b540028ad6811f0074016852b25fa065c0b1800107d21a8c13e82e1024604aa01cd49501fa1a02018c41b044500b6006801d003600240b1878b006200b401c8ad301422b5a018c00d0036002400e808f07ce00c4438886f081e000400d81410002006c3408b6f0cfa0414675857904920c3a018c01d001200043d9835919d605e40188873081e14dc053d33d03b1023e000800d003a0734055400d8012099c090852b001a023c34883ee801b002400e812125fa14ac05380f30116099c00686db01de14ac0b1808b023e14d435192fd032e006c5fa8123021e0542090c0a70036007400481630f1604b40b78135028a21c44d18120825b000405f80090036029c096887110de103c0ec81418d6214dc28c91d3028208cc16394950cf61ec20a0d3791b7a0af2096c001017e007400487b306b233ac0188873081e14dc0ec4031846600c205fc1770d75029e00e800902c600041f48489025202fc02d808b25fa14ac0cb869b0d4609f417082e5014e04ae5808f1d25be2c0a091d2fd05ca14ac351869b032e022c0b180a79ace51fc79191b91e320604584405b8002006c07480810f6621bc34d8b6f04665a44358956126f1002631281230012048c02d801d1caa016c04582670246007400d800107d21224154858b10e2058c29581350d2e09f47ec8f1d1bfe029c8f48f188247016c045801d003604ac97e840f02c6048c1f3825b01e607d413c822101ae2c2452b8ab315c629c460b962722163d8a091c05b003a006c0958e4d25fa022c43782c1024600040c2865501ca05f41e5819d16b64dc411280fd225d048e0b192fd01161c5c244886f0246065c00d800107d22be4571869f0d7209f49e8886328fd04ae02d801d0582000413380a9083603cc00d808b17ea4bf442a81510d62050433e868103fa1c1c38286552a1d02a60e6812f05e60aa4029831d068618e42ba85af09ca2bcc33e85cb03a5016e312805b0152002600e801b02c604d40c3801b1c9a002418040a980b600043c5801d003602a407d886f0d2e058c4388135028a0486214801481f7073409782f305520274029831d068618e42bb92bb0ea61392054c01d003611643e3818680b7000400e807b00b621c420780a901571b141e6805c8153000400d83e704b6)))) (q (q (ReplayFast.packedGroup 6 0x6c98f800500021e2c06486910cea403487f91af0012167439382e91d010016002801b0002002c2208381002a05fc0258375238600b41d0861b003222346c38be1100a0fcc4e490c7044e03e421289530156036400383e7048601fc2658253055e07d2016c01b00160e040168001039a012c005837500360e0400a837d000a089c08990cd0066153c28f86c507e6361c2318217020a05cc168814b00fe05ec2ba86ee8097002c00a800500961094002800b002a006c1c0837d0096186c1d08001044e03e408991cd00664a14093404b80360e04016803186fa006c1c08011044e153c86640158016006c1c08441000a021c1b2817f002a0e84020861b06ea470c5f080191392089c08989530a42001a00ac00b003605fc002808706ca0e042208001046e09fc025803f06ea470c176801507e6191465f96731fce3dd44bd89670062044c113403186ca0e0413f804b026e06343144015800208dc043801b0702089c8f481130d8a0334314401181be0002005c0050036002c1d782fd1c99002e02f80310016004400d931f002a01d2008c00b002200c402f801b000a4c7c38c882700e2268c050812315a901c60388aa880170044018805f0036001498f80870082002c03e80159346006c98f801501422c2203ec01b00020fa45598a4914c62a9c03e8ab4814306fc05e8f2712810046018805f00364c7c2448011014201d6076833f00020fa403a8e1118da201c0cb80e081db01c456b4075803600041f48b0914ae2b5419f8074814300442448031104e01c4058407d867e3844636831702cd004600280870c4a020c244803100be006c98f8011007e04d419f807d1a3638446368807149e29a455e81971fb203b203ec01b14ae0284571403f8002020c0e68775122a0d4403f81010402387c39f8642806300fc002805f00364c7c018807d0206215436d80891b5235bc36480ff1dd204348148d871aaa031a086c01b263e487c56b89d1021d03fe5848ad502ae470c17f813e80fb001400d931f104e1dd403e86db0112027c77480c51ade03fc8ef957d021d03fe00d8a4d018e37644a98c21239a219c077c80504aa523a062c01b149e00642368e22813f006c52b8ae302ae044c00c888d239a0c4c5ef408980364c7c5548ab314922aacabe942317621a2479388f110e207a420780ef1c0901f600d931f01ce03fc774807d15be555c56886cb0d92477c087407d9dd2006c002931f0002136c82c84bd139625ec03e834f081e21c443986a11e4d01f63ba8199053a2e1c3d981831dfa21c2018c01b010e010442a86b1006201ee42a810d2196452407f4041803600043ba80cb122a0d441f3824300fe04040fa403f8002001404181cd0912017c00d931f07d200fc03d807d0db6022404f9137018a508c0208e11100e03867ec827c8083508c308913700364c7c52b8a71238601041568194818b19cc5718cbf1b0e470c0dd9200813f00041f495bd159a2b547ec910b1ae238446368689032e247c107408980364c7c002800116122b945398ad725ba29643958d712afa508c86690130d12259c35888f1132607a4a1c8e051392035c06d82d1027622b203ec05f00364c7c0449539238601f46bc8fd901c101f67ef871a80f700fc002801b00f609bc145407b800a1dd41a8803f0002020c0e6848900be006c98f807b15be2be45298a6d15a25a446b881132afa50a4a1186510d123c9c4b3851f11e221c40f48f891c0a095406b875b1fc20b446b582ba80f700143ba801b0e3601ec63b86b912062f745268dd9198e339c6ba407b897a006c002931f00020fa45668511194e1ecc3e28d0309ce098a01fc0050106122402f801b263e1894043807700f61b6c01f807d013e02847088c6d0f6e201c0cb8fd90501028653880411589027e02f801b263e4f9452b8dff149621bc4388fe71fb23cfa03ec01b149e19cc5718a69157a21bc43888071fce0c5c79f403f80362c245728a73158e00fc52c81131ae2028203dc01b2b8601ec03e8adf14a60104536407d803601f490480c514ad01f63398ae323de29a203dc01b0cc63b3c01f4075a1fe46bc004824680bf00143c5800100ea01bc02f807b13e2243c3ba832b102e08744ee809f1a261d6a03dc00107d20cfc00a8aa9155643fc0d991ae802b006c98f89a30029017e002807500de006c98f81451346017c09a8015a052005202fc0010eea1f6403d82b10202017a037c01b0002033c03780b707ce01f408180d9048601fc0b980388207006c98f953901ce539481480e117ae136c4ed81e105b9039e0888aa8816f0a74014c7e3218a090c0b99495005101be000801b016e0f9c03e806f03d60404197406fa18a0ac403f874b00dd02de05b87b30539033e3ba832b0fb203241db80e680eb0014000801b263e0fa4244812b020604d419f8075019e02c600d8acd23d2293203ac103000a0004244801b263e004408b812b026a490c19f80830e32189404380b108c62bb4446888f00ea203c3638a69157a235c025831701da24cc27f8697105621ba058c1cd0566073420282170162370c04181db0f56142c0ba91d28207000400280810fc6431408f8173020504ae041890f0eea1f6440b821d13ba02043d5875b1bae2c742e740cfa1fe46bc17480ce82471a4487f91af06964032018c6810cfa543c01841218aea) (ReplayFast.packedGroup 6 0x4400386db263e0074000834f0112103c04f91df10e23ba43e2819501890046009800d001e0054002875d06a2007401b87b30fb201e4437400f802a006400d80131c9a209c006800107d2122498f800f00c2004200cc01d00260a54002400f8002003409581cd09120074002875d002a0a8c1a8800f269e05cc0bd87ef020e056200ac01500320034ac1800104860074009801b069d0056002875d001a0d44ac1807f03061224010801d095e00041f48c1f01621a44317801521fd003e00d80131c9a209c00e800d012a003c3d9801f201e340a010c0050eba00341a8958300fe007400d801300aa000400881730cbe008200cc00d002600040958018803b003400980050eba006c00080871f522454004824303ea00fc1f3400d802600142ab8535003a022c019814f001a21c42958197183e02440c78096801b004c0028033029e006c00e808b0aae3ebc02a8001194e14ac348800d007a0012019c013000a155c7d7801b00aa1d74000803307ce00d432a860502164b842868243047e07d4080809b033a0f2a01ac03500260074002852b0d1600f657b876714d900d60098033003a022c00285571f5e0aac438840f04b610e4981964b0ece3e7a019c013000a37cc2ab8faf003601540008489039a04c47268075006600d40bc803d014a062201ec0011b3e145421c82d6806b00147d78001039a155c00d8055042e52540c48d9e806700041858033046a190c144850302f500ce00080050eba040431c809b1b6214b493f857b00fe367c10b82d702f20ae400b401d802600146f98faf003600740a780331e2a001c08e80e70ece4af495f8cd08067004c002801d029e006c7d78df309123934003807500b5007600980051f5e155c6f9801b00aa000400e8e4d017601d424483b70069004e00d8001002608dc0cc829d046216b4121826901ae0094082802d21de02ba013c2430a0a009c2b38142804f00040cc829d046216b413482fd000a1d7437282b4804b00040cc829d046216b4134801b010e015c1a040138026001400d80250116009c5ea8033007a21c4295819701e64c7c3af8b09156a10a4774819515c900f606880048067009c012812f00bd009e0128013000a006c013803301e61d7c09a4033804e106c002966b10aa01ec3588655011d009e002966b0eba00040e6829b05e604bc15f82a90472014c1e5809b079a14b4579927f0ade0a3c2604025802600140128bd5004e00cc8d78691201a1c9c06040338036000405f81551c29009e00083e90912016c8778691173643fc437900d03260172012c013000a59ac00d8025004e04d43af80c0804f000405f82a900a614346f6809a804b000405f8013000a59ac00d87f302f6026cb788e3b03b1004e01280050eba06645c38001053a1fb413480cb003604140f5832b06a2004c93c934e802700040128237053a1ecc43781990fda09a419580cb04ce01e403e91af00250096012804b004e00cc045852b10e21a442ff8697085226840468ad48067009c0258025104e006c5fa80af000e00ca013c04b00360094002803d0116009c106814900e20f5429588710d461a94214931f12ce00140a6846d0eca2234580809315c1009e01e808b0096006c01282670a6a2fd42958871032e4c7c03c86db00fa1a8c048842900d6259c013895d003611b460c888d17c2028417686cd0a7a25ea050ca57149e024e6b78b628123006c5fa852b0d464c7c0458871032e00041f48ab114922aac559827d0226184438682db202619442a6833280fb006c5fa8a4d15522b5456680c71dd235bc4a9949b17c2024c1b593d680f3006c5fa931f10e2159415e937901ce306c6b7811308522b44b4885c11aa900f602580250079012e01280010252012c03286910a561a44002800108a601e40d14065825e017c00d812f0002015c943816d039a078c08c86eb042e102c468851d0f4e38ec78484e50361012e00080250252073424482e70096209c00d800100ea1ed403240758c56045a025c001039a0b9c29a80250812012c437405f8002073400d822500a344a40fa404b80360004204812909120fa434d86a30d4a4af452989ad10e209f416d805b0aca2b7cb48870d0f3e044c80986510a9a1562012c02500a2012c02f852a80e3001400d8a550eca292a025c051004a012c2954051804a00bc413800500361a5c34a8051041a017c0458bf510e210a498f818a80bf00bc41380050f16111c06087651579014601780050eba006c000804b0066195430280e504a24b840bb825f103a16244c581ed107e512c048807e8067006c019404b805e006c1a2803396d611b41674025805e0094295802f003600040128bf501161894002803300ae0834438840f032e10a4016931f02f205cc02586db13c6162c03f835305e2097c0a3404b800200bc012802d02f23e74002875d00360edc33184ad1c061b5c2ea890728261e941a982cc806700bc002875d0002018c1db8871081e00b40bc8f9d006618fc0fa82010c861544146885e806700040808033033605dc03f817b0aea2bca019c00102f23e74002875d02c2030c3ac8287038500b6a4a840717c61a0200cc0050eba006c00082b70fb2560c028824300fe0f9c06a4013803600040828039039200143ae800103de07ac009401580ba21ba005c1f90169002608081c0800f)) (q (ReplayFast.packedGroup 6 0x50dc89b8d71047500463f9801e801f2b64406800b000a001c026400d8016001400087b30f8e0a74582400b8012000458740098002004455b8ae72da600040028009001a0044005877506a2003c151801302be0054027928506b6368c1a7401580020014009815f0022006c55b4013801e004400a800a801f0014000800b0eea0d44006800900222adcac1807f002600840af88711172103c5518173001e4a149a7833705c50086006801100161f6419580ea80270014000800b001a004455b804706322a8c45c87b301d6057a008c00100122b64573800b0eea0044360801305464edc006889b001607143ba8351009207ec0e8881d1f3a07cc3f686031a061c1c28481cf01e22102009c00115ce0044360800915b2002c16293b6802300040048ad915ce1844006889b00160714008805901321fbc10c81f9054a3e5452d86b1198d0046006800b058a09ba006c001000a002456c8afd00161dd46178ae6801700040068ab70026002a006c0050002002456c800b0d220044000800b15ce1b040048ad90c262f4401d8001000a2bf40068de30015003600280010912002456c800b0d221ecc91e8817001a226c0118011ad5e4032006c001000a001c0048ad900161a443098afd0d6a0bd2005c001000a00440058ab700122b9c950800d102e03245518021054e57f43d64021800a000455b8aa3082e0b0c1f8400d8002001456c8ab7160a2c2c00686a30d4a50dc003896700022adc04990e4803722e45514011800a000457e800900162adc33781b715b1002e000800900162b9c0088a5b0042015c00d8a75004a03244ac402580020efc785401b913600243be8357062a006c42f4021800200440048ad915ce184400583351fd2008402a831b250a3ce2010c00b00220024717801b86223e72008c0050002002c44d8b05001201240698a7500762b2402c876902120b2c10c82570c06326c368806d022a3fa4150400b8002002456c90c9000200140048ad915fa1a6c0248ae71962035c00581cd03e9002e0008882801300045738009002218d2004c00b122a1dd41a8807f0012190c285801b06921694168401b8022002c0438015819e0112008c0010016021c3ba891506a201dc07b81ca8017000400592a102ca0014000800b003600540088b0501922c2c06e8ac900ae008453a83e70ed209e2010c0dd250a3e74010801f02ee1ebc28a8a290baa19f200fc0012542007c0bd802c80431df44608017069a098418f829f2e0606d426f8642803f090c44786b102424a6a005c0010022296c94180050002006c00a8b050d8a102400c8fe90dba007c90192850016226c11285150d9e49dc33e84a30ae24d7a00fd2850016073401c889b02f623046cf8017080a4dac15c807f02421bcc18e401d800a00040038b0b160a14ac11486588037000457e83c500022bf40088a5b15ce352c000800509122bf400a83e9160a102434c8b0b1fd2006453a801b15921da49868001000a001c582886f0cb21a84b2f827c803700040028007002a006457e84090d322c2c24483e9160a4c3443786590d4209f416a801b00fe0404209864280371dec0088055039a143430090790ab6367c3ac8407080a10e40614019813a02a200ac0010032000400a8aa30022296c00d8ab72a422b9a00dc77d06ae027444d90a510c2180c07a40158002005400cca75154600440b58a5a802b00140008afd1546004452d80151c962ada00ac001000a2bf4097816d035e198c0f24011845e0042009d6d315cd00460009125000209b4551847305f640b2007c243080e05cc082814b00fd00362958004800f00044de400587620006000801b000a1d74003800d06ea16343b6876b04fe0d9411e8199046200942d6802704d1003600d800f000e00341c083a1000a1d74113861b00820042007c007001a186c056800f000e0034002848f05ee1d941b2861b0742006c1c0875d00c6089c008c5d90226223407791cc801f003400380f8801b00143ae800f06a2001c000823704fe1dc41b2958300fe0034220808700360df409583f3035a0d9c0fc889b1f2a003c002875d06a2001c000823704fe1dc41b2958300fe073400d8055001a1104043837d02560fcc0d683670c0a054c06a889b03f24dac29b86652452241c2508cd4801f00340038001039a209c2208005091e0bdc017876506fa0d94173860b06cd0036003800d007e00c2006c001039a001c002848f05ee00bc032837d05ce0eb2003c0050eba003400880070d2209ec43740078036004c0078f15001a001c98f8011003a00143ae80010ff655f40378c2f0c2244b404480ff069e35542079022801f006c0098e4d0912004400083e9263e04cc00380130002073400880050ff6003c36280152852006c009800d1c9a21c4244800107d20044a11931f04fa0b8416d8611000a1d7461780071f5214d4abe912d00321db45388689100e251c7fc4019803600340098e4d00221844896957d284600143ae8c2f263e12240038fa90a6a29645398b090226433480986890ca223c40f48e05026e036c1388559094e22243ce40158002001400980071f5200343ae87b30236422c3a14011800e0074009853f0009003e0038013000a1fec00d800d003a1d746919539185e594a003c00f002a006400d800d01c60054009801b1c9a0064006800f104e) (q (ReplayFast.packedGroup 5 0x122465f86cb002a219425988c712aa249400780050016384463681970d4e01a410740158012000c000800d0016003c326822d197d004e000800b222e003a008c0010006002432690e5000600040048005001a00447f48b050912004c56c801514ea3ebca108731045600040078003001200140038b051a824bf4352827c802b0004007800b00222a8c0098ad9160a00541088ac8802b000c09781cd0086014415f401380120004006800300222a8c7f482c1160a00647d787310442004c00e9285039a080408081610caa0f2c0728fed0a2a4dc407e85f90e11004e000800b1c8e003a008c00b1dce003e0018001161500360018005001200047a240038002003455b8ae72da60034007800300520004001800f001a2adc0158ceb02f2004406c80fd0486029a008c0012211003600380050002122457380110d8218640068ad90d220bd2006c00100222b9c006800e80230004007800301021b143f192cf19ba047a001c001000a002c582800300222c5456c40118002000c57386c10b2a00040078ae70006003613691e914b5000e000800b001e003453a80030d8a005455b40038002002c004800500062c1457e937d15b22b9c48188050c7a0bba001c00b000a00040088ad900062c5458240118002000c57386350002000c0078ae700222bf478781cd01090046000800b000a32a458240038002002c007800d14ea000c0088ab70026005600a8463197a3aec207801701fa504c16481d8802f208c0048ceb058e525409c87b102f615e45a8830e802b0024000800b000a003453a833d1f5e2c1414b88051439004e00280010016000c56c8b050f8e2112008c0010016001456c800f160a1f1c36288448007002c000800f001a29d43f980b915ce296c1df8003156e004495083e718363aec1648afd081e3b343d694930531000e004800f001a1b140e680e9010204941e6866923a6005c0ff8d930afe13143d884010005003e000800f15b22a8c5738005000e019c005400f80022a8c161800f00020034573847314ea08bc9f78a5a801f00040b8400d80020014006800f0ef20a740cc8d8f0106431400980b704d204040394013800200140078083156e2a8c20b800d10e1003e0008005001a003c0398001001e004c57380fb0c69004e0008aa3001e11cc0b2400f801600040028b05001e005456c937d15fa1b14950888d00022b9c000800b000a2c149be8afd0d8a004c55b40158002003c05192a11a4200040078ae701462adc05f8c1b15fa007c11982c70271003e0008aa3002a2cbc0008ae7001600040074015800a002c0008aa3160a02cca768ab680270014003800b23be) (ReplayFast.packedGroup 2 0x10016003c9d780090006000432690e50012000c0008005000e003c005800d00222b640098ae707d212243268e1118da44dc0cb827d05b61e743cd87130016470c8858d711f6215a2008c0090006003c00580010026004411b8a7515ce1934481826d14b60efc885862507d2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473640 : (runProg 6 (evenMask 217) (s2473640,get4 s2473640 0) p2473640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h51 h58 h61 h63 h64 h110 h115 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u115 Z3027 115) 121) 123)
  have u127 := (R u123 (R u121 (R u115 Z3036 115) 121) 123)
  have u107 := (R u123 (R u121 (R u115 Z3039 115) 121) 123)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2473640 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2804,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z789,(R Z3974 u124 124),Z789,Z789⟩,Z1468,Z2049⟩,⟨⟨(R u7 Z285 7),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,(R Z4053 u107 107),Z978,Z978⟩,(R (R Z1582 u91 91) u127 127),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z466,Z3495,Z466,Z466⟩,⟨Z1110,Z4148,Z1110,Z1110⟩,Z1720,(R Z2482 u110 110)⟩,⟨⟨(R Z632 u69 69),Z3898,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1286,Z1895,Z2685⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u115 Z2844 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z845,Z3994,Z845,Z845⟩,Z1491,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z311 71),(R (R Z3313 u124 124) u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4086,Z1001,Z1001⟩,Z1618,Z2345⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3599,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u71 Z1148 71),Z1748,Z2547⟩,⟨⟨(R u70 Z673 70),Z3917,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1334 27),(R Z1926 u166 166),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2888,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z880,Z4012,Z880,Z880⟩,Z1511,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u1 Z376 1),Z3372,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1039,Z4105,Z1039,Z1039⟩,Z1635,(R u63 Z2394 63)⟩,⟨⟨Z563,Z3665,Z563,Z563⟩,Z1186,(R (R Z1823 u44 44) u164 164),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3935,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u27 Z1384 27),(R u7 Z1976 7),Z2760⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2911,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u115 Z931 115),Z4034,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1533,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨Z433,Z3422,Z433,Z433⟩,⟨(R u6 Z1071 6),(R Z4125 u107 107),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),Z2444⟩,⟨⟨Z599,Z3769,Z599,Z599⟩,(R u57 (R u27 Z1220 27) 57),Z1851,Z2659⟩,⟨⟨Z755,Z3956,Z755,Z755⟩,(R (R Z1423 u91 91) u124 124),Z2017,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2809,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z798 1),Z3980,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),Z2060⟩,⟨⟨(R u7 Z293 7),(R u63 Z3231 63),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z983,Z4058,Z983,Z983⟩,Z1587,Z2331⟩,⟨⟨Z474,Z3505,Z474,Z474⟩,⟨(R u7 Z1120 7),Z4158,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1725,Z2486⟩,⟨⟨(R u6 Z641 6),Z3903,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1294 u58 58) u154 154),(R Z1904 u69 69),(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2860,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z856,Z3998,Z856,Z856⟩,Z1496,Z2124⟩,⟨⟨Z315,Z3319,Z315,Z315⟩,⟨Z1008,Z4091,Z1008,Z1008⟩,Z1622,Z2352⟩,⟨⟨Z529,Z3613,Z529,Z529⟩,(R u71 Z1155 71),(R Z1772 u51 51),Z2554⟩,⟨⟨(R u7 Z688 7),Z3921,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u70 Z1944 70),Z2742⟩⟩,⟨⟨⟨Z141,Z2896,Z141,Z141⟩,⟨Z889,Z4019,Z889,Z889⟩,Z1516,Z2185⟩,⟨⟨(R u1 Z383 1),Z3378,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1048,(R Z4110 u124 124),Z1048,Z1048⟩,Z1639,(R u63 Z2399 63)⟩,⟨⟨Z569,Z3690,Z569,Z569⟩,Z1193,Z1827,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3942,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1388,(R u71 Z1991 71),Z2765⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,(R Z4038 u107 107),Z952,Z952⟩,(R u27 Z1539 27),Z2280⟩,⟨⟨Z442,Z3441,Z442,Z442⟩,⟨(R u6 Z1077 6),(R Z4130 u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1695,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z607,Z3817,Z607,Z607⟩,(R u57 (R u27 Z1229 27) 57),(R Z1874 u5 5),Z2663⟩,⟨⟨Z763,(R Z3960 u107 107),Z763,Z763⟩,Z1428,Z2025,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z2820 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z806 1),Z3984,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1482,(R u57 Z2067 57)⟩,⟨⟨(R u7 Z297 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z990,Z4077,Z990,Z990⟩,Z1599,Z2335⟩,⟨⟨Z481,Z3522,Z481,Z481⟩,⟨(R u7 Z1127 7),Z4163,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1733,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z648 6),Z3907,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1309,(R u6 Z1914 6),Z2704⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2869,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z866,Z4002,Z866,Z866⟩,Z1502,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3323,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1022,Z4095,Z1022,Z1022⟩,Z1626,Z2382⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3637,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,Z1168,(R u115 Z1784 115),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z697 7),Z3925,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1376 27),Z1958,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z164,Z2900,Z164,Z164⟩,⟨Z896,Z4023,Z896,Z896⟩,Z1520,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z399 65),Z3385,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),Z4115,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1649 1),Z2412⟩,⟨⟨Z576,Z3743,Z576,Z576⟩,Z1200,Z1836,(R u115 Z2630 115)⟩,⟨⟨(R u71 Z732 71),Z3946,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1392,(R u71 Z1999 71),Z2770⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z961,Z4043,Z961,Z961⟩,(R u63 Z1544 63),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z450,Z3469,Z450,Z450⟩,⟨(R u70 Z1093 70),Z4136,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1701,Z2467⟩,⟨⟨Z613,Z3824,Z613,Z613⟩,(R u57 Z1235 57),Z1880,Z2667⟩,⟨⟨Z772,Z3964,Z772,Z772⟩,(R (R Z1450 u61 61) u157 157),Z2035,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z821 65),Z3990,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z303 71),Z3306,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z996,Z4081,Z996,Z996⟩,(R (R Z1611 u64 64) u160 160),Z2340⟩,⟨⟨Z496,Z3546,Z496,Z496⟩,(R u71 Z1139 71),Z1743,Z2541⟩,⟨⟨(R u70 Z661 70),Z3913,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1921 6),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2883 u64 64) u184 184),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z873,Z4008,Z873,Z873⟩,Z1506,Z2158⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3328,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,Z4100,Z1032,Z1032⟩,Z1631,(R u63 Z2388 63)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3645,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1176,Z1803,Z2579⟩,⟨⟨(R u7 Z704 7),Z3931,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u27 Z1380 27),(R u7 Z1968 7),Z2756⟩⟩,⟨⟨⟨Z190,Z2907,Z190,Z190⟩,⟨(R u27 Z903 27),Z4028,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1526,Z2264⟩,⟨⟨Z424,Z3412,Z424,Z424⟩,⟨(R u6 Z1063 6),(R Z4120 u124 124),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1656 1),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z580,Z3754,Z580,Z580⟩,Z1210,Z1847,(R u123 (R u115 Z2640 115) 123)⟩,⟨⟨Z746,Z3952,Z746,Z746⟩,Z1412,(R u71 Z2004 71),Z2780⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u148 148),Z4049,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u63 (R u27 Z1552 27) 63),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z457,Z3473,Z457,Z457⟩,⟨(R u70 Z1100 70),Z4142,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1710,Z2478⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,Z1277,Z1886,(R u115 Z2677 115)⟩,⟨⟨Z781,Z3970,Z781,Z781⟩,(R (R Z1454 u61 61) u157 157),Z2042,Z2800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2805,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z790,Z3975,Z790,Z790⟩,(R Z1475 u89 89),Z2051⟩,⟨⟨(R u7 Z286 7),(R (R Z3208 u110 110) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z4054,Z979,Z979⟩,(R (R Z1583 u91 91) u127 127),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z468,Z3498,Z468,Z468⟩,⟨(R u7 Z1113 7),Z4149,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1721,(R Z2483 u110 110)⟩,⟨⟨Z633,Z3900,Z633,Z633⟩,(R (R Z1291 u58 58) u154 154),(R Z1900 u69 69),Z2686⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u115 Z2845 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z847,(R Z3995 u107 107),Z847,Z847⟩,Z1492,Z2086⟩,⟨⟨(R u71 Z312 71),(R (R Z3315 u124 124) u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,(R Z4087 u124 124),Z1002,Z1002⟩,Z1619,Z2346⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3601,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u71 Z1150 71),Z1751,Z2548⟩,⟨⟨(R u70 Z676 70),Z3918,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1339 27),(R u70 Z1935 70),Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2890,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,Z4015,Z882,Z882⟩,Z1512,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨(R u1 Z377 1),Z3373,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z4106,Z1041,Z1041⟩,Z1636,Z2395⟩,⟨⟨Z565,Z3668,Z565,Z565⟩,Z1187,(R (R Z1824 u44 44) u164 164),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3936,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1385 27),(R u7 Z1977 7),Z2761⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u57 Z2926 57),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u115 Z937 115),Z4035,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1534,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨Z434,Z3424,Z434,Z434⟩,⟨(R u6 Z1073 6),(R Z4127 u107 107),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),Z2450⟩,⟨⟨(R Z601 u5 5),Z3773,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1223 57),Z1852,Z2660⟩,⟨⟨Z758,Z3957,Z758,Z758⟩,(R (R Z1424 u91 91) u124 124),Z2019,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2810,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z800 1),Z3981,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1479 u89 89) u125 125),Z2061⟩,⟨⟨(R u7 Z294 7),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z984,Z4059,Z984,Z984⟩,Z1589,Z2332⟩,⟨⟨(R u27 Z477 27),Z3517,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1122 7),(R Z4159 u124 124),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1727,(R Z2487 u110 110)⟩,⟨⟨(R u6 Z642 6),Z3904,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1295 u58 58) u154 154),Z1905,Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2862,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z858,Z3999,Z858,Z858⟩,Z1497,Z2126⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3320,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1009,(R Z4092 u107 107),Z1009,Z1009⟩,Z1623,Z2353⟩,⟨⟨Z532,Z3632,Z532,Z532⟩,(R u71 Z1156 71),Z1773,Z2557⟩,⟨⟨(R u7 Z691 7),Z3922,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u70 Z1947 70),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z161,Z2897,Z161,Z161⟩,⟨Z892,Z4020,Z892,Z892⟩,Z1517,Z2188⟩,⟨⟨(R u1 Z386 1),Z3380,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z4111,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,(R u63 Z2401 63)⟩,⟨⟨Z572,Z3696,Z572,Z572⟩,Z1194,Z1829,(R u123 (R u115 Z2625 115) 123)⟩,⟨⟨(R u71 Z727 71),Z3943,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1389,(R u71 Z1993 71),Z2766⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3158,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z4039,Z954,Z954⟩,(R u27 Z1540 27),Z2281⟩,⟨⟨Z443,Z3443,Z443,Z443⟩,⟨(R u70 Z1086 70),Z4132,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1696,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z609,Z3818,Z609,Z609⟩,(R u57 (R u27 Z1231 27) 57),(R Z1875 u5 5),Z2664⟩,⟨⟨Z768,Z3961,Z768,Z768⟩,Z1430,Z2028,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z2821 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z808 1),Z3987,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1483,(R u57 Z2070 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z991,Z4078,Z991,Z991⟩,Z1601,Z2336⟩,⟨⟨(R u27 Z484 27),Z3524,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1129 7),(R Z4165 u124 124),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1736,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1312,(R u6 Z1915 6),Z2706⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2880 u64 64) u184 184),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z868,Z4005,Z868,Z868⟩,Z1503,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3325,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1025 u5 5),Z4097,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1627,Z2383⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3641,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1170,(R Z1794 u107 107),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z700 7),Z3926,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u27 Z1377 27),(R u7 Z1962 7),Z2753⟩⟩,⟨⟨⟨Z187,Z2901,Z187,Z187⟩,⟨Z897,Z4024,Z897,Z897⟩,Z1522,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),Z3386,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z4116,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1650 1),(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z577,Z3745,Z577,Z577⟩,Z1202,Z1837,(R u123 (R u115 Z2637 115) 123)⟩,⟨⟨Z735,Z3947,Z735,Z735⟩,Z1393,(R u71 Z2000 71),Z2771⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z963,Z4044,Z963,Z963⟩,(R u63 (R u27 Z1547 27) 63),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z451,Z3470,Z451,Z451⟩,⟨(R u70 Z1095 70),(R Z4137 u124 124),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1704,Z2468⟩,⟨⟨Z616,Z3825,Z616,Z616⟩,Z1269,Z1881,(R Z2670 u51 51)⟩,⟨⟨Z775,Z3965,Z775,Z775⟩,(R (R Z1451 u61 61) u157 157),Z2038,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2836,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z824 65),Z3991,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z308 71),Z3310,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z4082,Z998,Z998⟩,(R (R Z1612 u64 64) u160 160),Z2341⟩,⟨⟨Z501,Z3547,Z501,Z501⟩,(R u71 Z1142 71),Z1744,Z2542⟩,⟨⟨(R u70 Z664 70),Z3914,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1923 6),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2884 u64 64) u184 184),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z875,(R Z4009 u124 124),Z875,Z875⟩,Z1508,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨Z368,Z3351,Z368,Z368⟩,⟨Z1034,Z4102,Z1034,Z1034⟩,Z1632,Z2389⟩,⟨⟨Z557,Z3651,Z557,Z557⟩,Z1178,Z1812,Z2580⟩,⟨⟨(R u7 Z706 7),Z3932,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1381 27),(R u7 Z1971 7),Z2757⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2908,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z921 u51 51),(R Z4029 u124 124),(R Z921 u51 51),(R Z921 u51 51)⟩,Z1528,Z2267⟩,⟨⟨Z425,Z3413,Z425,Z425⟩,⟨(R u6 Z1065 6),Z4121,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1658 1),Z2435⟩,⟨⟨Z581,Z3756,Z581,Z581⟩,Z1212,Z1848,(R u115 (R Z2643 u113 113) 115)⟩,⟨⟨Z749,Z3953,Z749,Z749⟩,Z1413,Z2005,Z2781⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3199,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u148 148),Z4050,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u63 (R u27 Z1553 27) 63),Z2317⟩,⟨⟨Z459,Z3488,Z459,Z459⟩,⟨(R u70 Z1102 70),Z4143,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1715,Z2479⟩,⟨⟨Z625,Z3895,Z625,Z625⟩,Z1280,Z1889,(R u115 Z2679 115)⟩,⟨⟨Z784,Z3971,Z784,Z784⟩,Z1456,Z2043,Z2801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2806,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z792,Z3976,Z792,Z792⟩,(R (R Z1476 u89 89) u125 125),Z2054⟩,⟨⟨(R u7 Z287 7),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,Z4055,Z980,Z980⟩,(R (R Z1585 u91 91) u127 127),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z469,Z3500,Z469,Z469⟩,⟨(R u7 Z1116 7),(R Z4150 u124 124),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1722,(R Z2484 u110 110)⟩,⟨⟨(R u6 Z635 6),Z3901,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1292 u58 58) u154 154),(R Z1901 u69 69),Z2689⟩⟩,⟨⟨⟨Z35,(R Z2856 u127 127),Z35,Z35⟩,⟨Z849,(R Z3996 u107 107),Z849,Z849⟩,Z1493,Z2117⟩,⟨⟨(R u71 Z313 71),Z3317,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4088,Z1003,Z1003⟩,Z1620,Z2348⟩,⟨⟨Z527,Z3602,Z527,Z527⟩,(R u71 Z1152 71),Z1757,Z2551⟩,⟨⟨(R Z682 u110 110),(R Z3919 u107 107),(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u70 Z1938 70),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2893,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z884,Z4016,Z884,Z884⟩,Z1513,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3375,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z4108,Z1043,Z1043⟩,Z1637,(R u63 Z2396 63)⟩,⟨⟨Z566,Z3670,Z566,Z566⟩,Z1189,(R (R Z1825 u44 44) u164 164),(R Z2590 u113 113)⟩,⟨⟨(R u71 Z721 71),Z3940,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1386,(R u7 Z1978 7),Z2762⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2927 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z945 u91 91),Z4036,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u27 Z1535 27),Z2276⟩,⟨⟨Z437,Z3425,Z437,Z437⟩,⟨(R u6 Z1074 6),(R Z4128 u107 107),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1687 u105 105) u113 113),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z602 u5 5),Z3793,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1225 57),Z1860,Z2661⟩,⟨⟨Z760,Z3958,Z760,Z760⟩,(R (R Z1425 u91 91) u124 124),Z2022,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u63 Z2814 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z802 1),Z3982,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1480 u89 89) u125 125),Z2062⟩,⟨⟨(R u7 Z295 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,(R Z4060 u124 124),Z988,Z988⟩,Z1590,Z2333⟩,⟨⟨Z478,Z3519,Z478,Z478⟩,⟨(R u7 Z1124 7),Z4160,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1730,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z644 6),Z3905,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1306,(R u6 Z1909 6),Z2701⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2863,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z860,Z4000,Z860,Z860⟩,Z1499,Z2135⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3321,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,Z4093,Z1013,Z1013⟩,Z1624,Z2354⟩,⟨⟨Z538,Z3633,Z538,Z538⟩,Z1158,(R u115 Z1775 115),Z2560⟩,⟨⟨(R u7 Z694 7),Z3923,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u70 Z1950 70),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z162,Z2898,Z162,Z162⟩,⟨Z894,Z4021,Z894,Z894⟩,Z1518,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R Z391 u137 137),Z3382,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1053 u69 69),(R Z4113 u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),Z2404⟩,⟨⟨Z574,Z3701,Z574,Z574⟩,Z1196,Z1830,(R u123 (R u115 Z2628 115) 123)⟩,⟨⟨(R u71 Z729 71),Z3944,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1390,(R u71 Z1994 71),Z2767⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3178,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z957,Z4040,Z957,Z957⟩,(R u63 (R u27 Z1541 27) 63),Z2283⟩,⟨⟨Z446,Z3445,Z446,Z446⟩,⟨(R u70 Z1089 70),Z4133,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1698,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z610,Z3820,Z610,Z610⟩,(R u57 (R u27 Z1232 27) 57),(R Z1878 u5 5),Z2665⟩,⟨⟨Z769,Z3962,Z769,Z769⟩,Z1434,Z2033,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2829 u51 51),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z811 1),Z3988,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1484,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z301 71),Z3304,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z992,Z4079,Z992,Z992⟩,(R (R Z1609 u64 64) u160 160),Z2337⟩,⟨⟨(R u27 Z490 27),Z3525,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u7 Z1130 7),Z1741,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z651 6),Z3911,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1918 6),Z2707⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2881 u64 64) u184 184),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z870,Z4006,Z870,Z870⟩,Z1504,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3326,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1027 u5 5),Z4098,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1628,(R u63 Z2385 63)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3642,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1172,Z1799,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z701 7),Z3929,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u27 Z1378 27),(R u7 Z1965 7),Z2754⟩⟩,⟨⟨⟨Z188,Z2903,Z188,Z188⟩,⟨Z898,Z4025,Z898,Z898⟩,Z1523,Z2260⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3388,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1057,Z4118,Z1057,Z1057⟩,(R u1 Z1653 1),(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z578,Z3746,Z578,Z578⟩,Z1204,Z1839,(R u123 (R u115 Z2638 115) 123)⟩,⟨⟨Z739,Z3948,Z739,Z739⟩,Z1394,(R u71 Z2002 71),Z2776⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z964,(R Z4045 u124 124),Z964,Z964⟩,(R u63 Z1549 63),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z453,Z3471,Z453,Z453⟩,⟨(R u70 Z1097 70),Z4138,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1705,Z2469⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,Z1274,Z1883,(R u115 Z2674 115)⟩,⟨⟨Z777,Z3966,Z777,Z777⟩,(R (R Z1452 u61 61) u157 157),Z2039,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u115 Z2838 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z830 65),Z3992,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z309 71),(R (R Z3311 u124 124) u127 127),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z4083,Z999,Z999⟩,(R (R Z1613 u64 64) u160 160),Z2342⟩,⟨⟨(R Z521 u91 91),Z3550,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u71 Z1144 71),Z1745,Z2544⟩,⟨⟨(R u70 Z667 70),Z3915,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1321 u122 122),(R u6 Z1924 6),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2885 u64 64) u184 184),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z876,(R Z4010 u124 124),Z876,Z876⟩,Z1509,(R (R Z2165 u105 105) u110 110)⟩,⟨⟨(R u1 Z370 1),Z3352,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,(R Z4103 u107 107),Z1035,Z1035⟩,Z1633,(R u63 Z2390 63)⟩,⟨⟨Z560,Z3661,Z560,Z560⟩,Z1181,(R (R Z1820 u44 44) u164 164),Z2583⟩,⟨⟨(R Z709 u143 143),(R Z3933 u124 124),(R Z709 u143 143),(R Z709 u143 143)⟩,(R u27 Z1382 27),(R u7 Z1973 7),Z2758⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2909,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z4030,Z925,Z925⟩,Z1531,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨Z427,Z3415,Z427,Z427⟩,⟨(R u6 Z1067 6),(R Z4123 u107 107),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),Z2437⟩,⟨⟨Z590,Z3757,Z590,Z590⟩,Z1213,Z1849,Z2647⟩,⟨⟨Z751,Z3954,Z751,Z751⟩,Z1415,Z2011,Z2782⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u148 148),Z4051,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1562,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z460,Z3489,Z460,Z460⟩,⟨(R u70 Z1103 70),(R Z4144 u124 124),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1716,Z2480⟩,⟨⟨(R Z627 u69 69),Z3896,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1281,Z1890,(R u115 Z2680 115)⟩,⟨⟨Z786,Z3972,Z786,Z786⟩,Z1457,Z2045,Z2802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u63 Z2808 63),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z795 1),Z3979,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1477 u89 89) u125 125),Z2059⟩,⟨⟨(R u7 Z292 7),(R (R Z3210 u110 110) u122 122),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z982,Z4056,Z982,Z982⟩,(R (R Z1586 u91 91) u127 127),Z2330⟩,⟨⟨Z472,Z3501,Z472,Z472⟩,⟨(R u7 Z1118 7),Z4151,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1724,(R Z2485 u110 110)⟩,⟨⟨(R u6 Z638 6),Z3902,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1293 u58 58) u154 154),(R Z1902 u69 69),Z2692⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2859,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z854,Z3997,Z854,Z854⟩,Z1494,Z2122⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3318,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z4090,Z1004,Z1004⟩,Z1621,Z2351⟩,⟨⟨Z528,Z3603,Z528,Z528⟩,(R u71 Z1153 71),(R Z1769 u51 51),Z2553⟩,⟨⟨Z686,(R Z3920 u107 107),Z686,Z686⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u70 Z1941 70),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2895,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z886,Z4018,Z886,Z886⟩,Z1514,Z2183⟩,⟨⟨(R u1 Z382 1),Z3376,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1045,Z4109,Z1045,Z1045⟩,Z1638,(R u63 Z2398 63)⟩,⟨⟨Z568,Z3689,Z568,Z568⟩,Z1191,Z1826,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3941,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1387,(R u71 Z1988 71),Z2764⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2928 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z4037,Z951,Z951⟩,(R u63 Z1538 63),Z2278⟩,⟨⟨Z440,Z3427,Z440,Z440⟩,⟨(R u6 Z1076 6),(R (R Z4129 u107 107) u124 124),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z604 u5 5),Z3816,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u57 Z1226 57),Z1869,Z2662⟩,⟨⟨Z761,(R Z3959 u107 107),Z761,Z761⟩,(R (R Z1426 u91 91) u124 124),Z2023,Z2787⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 Z2815 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z804 1),Z3983,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,Z2063⟩,⟨⟨(R u7 Z296 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z989,Z4061,Z989,Z989⟩,Z1595,Z2334⟩,⟨⟨(R u27 Z480 27),Z3521,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1126 7),(R Z4162 u124 124),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1731,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z647 6),Z3906,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1307,(R u6 Z1912 6),Z2703⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2866,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z863,Z4001,Z863,Z863⟩,Z1500,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3322,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1019,Z4094,Z1019,Z1019⟩,Z1625,Z2355⟩,⟨⟨Z539,Z3635,Z539,Z539⟩,Z1163,(R u115 Z1778 115),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z695 7),Z3924,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1375,(R Z1952 u110 110),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z163,Z2899,Z163,Z163⟩,⟨Z895,(R Z4022 u107 107),Z895,Z895⟩,Z1519,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z396 65),Z3384,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1054 u69 69),Z4114,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1647 1),Z2410⟩,⟨⟨Z575,Z3742,Z575,Z575⟩,Z1198,Z1832,(R u123 (R u115 Z2629 115) 123)⟩,⟨⟨(R u71 Z730 71),Z3945,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1391,(R u71 Z1997 71),Z2768⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z958,Z4041,Z958,Z958⟩,(R u63 Z1543 63),Z2289⟩,⟨⟨Z448,Z3446,Z448,Z448⟩,⟨(R u70 Z1091 70),Z4135,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1699,Z2466⟩,⟨⟨Z612,Z3823,Z612,Z612⟩,(R u57 Z1234 57),Z1879,Z2666⟩,⟨⟨Z771,Z3963,Z771,Z771⟩,Z1440,Z2034,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u115 Z2833 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z814 u145 145),Z3989,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1485,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z302 71),Z3305,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z995,(R Z4080 u107 107),Z995,Z995⟩,(R (R Z1610 u64 64) u160 160),Z2339⟩,⟨⟨(R u27 Z493 27),Z3545,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1132 u151 151),Z1742,(R Z2511 u51 51)⟩,⟨⟨(R u6 Z653 6),Z3912,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1920 6),Z2713⟩⟩,⟨⟨⟨Z88,(R Z2882 u184 184),Z88,Z88⟩,⟨Z872,Z4007,Z872,Z872⟩,Z1505,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3327,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1029 u5 5),(R Z4099 u124 124),(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1629,Z2387⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3644,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1174,Z1800,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z703 7),Z3930,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u27 Z1379 27),(R u7 Z1967 7),Z2755⟩⟩,⟨⟨⟨Z189,Z2906,Z189,Z189⟩,⟨(R u27 Z900 27),Z4027,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1525,Z2262⟩,⟨⟨Z421,Z3390,Z421,Z421⟩,⟨(R u6 Z1060 6),Z4119,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1655 1),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z579,Z3749,Z579,Z579⟩,Z1207,Z1846,(R u115 Z2639 115)⟩,⟨⟨Z745,Z3951,Z745,Z745⟩,Z1395,(R u71 Z2003 71),Z2777⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z972 u148 148),Z4046,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u63 Z1550 63),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z454,Z3472,Z454,Z454⟩,⟨(R u70 Z1099 70),Z4140,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1707,Z2471⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,Z1275,Z1884,(R u115 Z2676 115)⟩,⟨⟨Z778,Z3969,Z778,Z778⟩,(R (R Z1453 u61 61) u157 157),Z2040,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u115 Z2839 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3993,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1490,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z310 71),(R (R Z3312 u124 124) u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z4085,Z1000,Z1000⟩,Z1616,Z2343⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3598,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u71 Z1146 71),Z1746,Z2545⟩,⟨⟨(R u70 Z670 70),Z3916,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1328 27),(R u6 Z1925 6),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2887,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z878,Z4011,Z878,Z878⟩,Z1510,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨(R u1 Z373 1),Z3353,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z4104,Z1037,Z1037⟩,Z1634,(R u63 Z2392 63)⟩,⟨⟨Z562,Z3663,Z562,Z562⟩,Z1184,(R (R Z1821 u44 44) u164 164),Z2586⟩,⟨⟨(R u71 Z714 71),(R Z3934 u124 124),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u27 Z1383 27),(R u7 Z1974 7),Z2759⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2910,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u115 Z928 115),Z4032,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1532,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨Z431,Z3417,Z431,Z431⟩,⟨(R u6 Z1069 6),(R Z4124 u107 107),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),Z2439⟩,⟨⟨Z596,Z3767,Z596,Z596⟩,Z1215,Z1850,Z2658⟩,⟨⟨Z752,Z3955,Z752,Z752⟩,Z1418,Z2016,Z2783⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3206 u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u148 148),Z4052,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1563,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z463,Z3491,Z463,Z463⟩,⟨Z1105,Z4145,Z1105,Z1105⟩,Z1718,Z2481⟩,⟨⟨(R Z628 u69 69),Z3897,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1283,Z1892,(R u115 Z2683 115)⟩,⟨⟨Z787,(R Z3973 u124 124),Z787,Z787⟩,Z1462,Z2048,Z2803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473640 ok2473640)
