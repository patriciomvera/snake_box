import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2458539 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227907) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 15436144742) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138605) (lf 68725718605909)) (node (node (lf 1302673) (lf 3178801) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 125355600674856) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744817) (lf 1153045214564843680)) (node (node (lf 711652314142883974) (lf 3539291) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959857203) (lf 15435874390) (lf 3959857203) (lf 3959857203)) (lf 127557309087880) (lf 136904835899561)) (node (node (lf 4228112411) (lf 3539327) (lf 4228112411) (lf 4228112411)) (lf 101717107974297) (lf 5704933395) (lf 679987))) (node (node (node (lf 1597603) (lf 3260685) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 12215001142) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244511) (lf 139103053766869)) (node (node (lf 1450129) (lf 3211577) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 136351522422836) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 7047258149)) (node (node (lf 828750302635278484) (lf 3359079) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11363464596172608667668) (lf 138553498501216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1679437) (lf 130857655943338)) (node (node (lf 8191210140627843104918) (lf 12483338298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184537) (lf 51132995510293) (lf 2089179))) (node (node (node (lf 1122439) (lf 3227927) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 15436226662) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117051) (lf 69825498701911)) (node (node (lf 1220629) (lf 3440961) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 116560715481146) (lf 7449485359) (lf 7449485359)) (lf 13758931139) (lf 13208337187768711561254)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091751) (lf 139654889193596) (lf 105015777091751) (lf 105015777091751)) (lf 6376005711) (lf 69826438291535)) (node (node (lf 123705863938201) (lf 15704563818) (lf 123705863938201) (lf 123705863938201)) (lf 11584834534455804051482) (lf 12617996332616565440534) (lf 210015244501054))) (node (node (node (lf 1286277) (lf 3227941) (lf 1286277) (lf 1286277)) (node (lf 89464347790445215167578120) (lf 119856968712216) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1581121) (lf 1144036915530023070)) (node (node (lf 117110136316053) (lf 3211601) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 128655746220096) (lf 16040583343) (lf 16040583343)) (lf 12027736546106338197510) (lf 1621353597059760168)) (node (node (lf 10537361557) (lf 3539321) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 16040714439) (lf 17248936169)) (node (node (lf 11208532131) (lf 12214919222) (lf 11208532131) (lf 11208532131)) (lf 35738221977629) (lf 52232909905947) (lf 141304358772929)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 16644104312) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472861) (lf 68725987057749)) (node (node (lf 1433735) (lf 3195187) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 138549740404776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557105825) (lf 6778806339)) (node (node (lf 1677910037) (lf 3318163) (lf 1677910037) (lf 1677910037)) (node (lf 3691405347) (lf 17046683734) (lf 3691405347) (lf 3691405347)) (lf 58829174300739) (lf 1908905)) (node (node (lf 6375858207) (lf 139269) (lf 6375858207) (lf 6375858207)) (lf 136902151184567) (lf 6107586627) (lf 206716307046456))) (node (node (node (lf 172037) (lf 3211535) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 12886089792) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956087) (lf 123709890928797)) (node (node (lf 1812111379) (lf 3440955) (lf 1812111379) (lf 1812111379)) (node (lf 499757) (lf 105565330604086) (lf 499757) (lf 499757)) (lf 5570650179) (lf 15571132580)) (node (node (lf 1269787) (lf 3506535) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 136354743648356) (lf 103915996881045) (lf 103915996881045)) (lf 663629) (lf 8389484621)) (node (node (lf 53330676293663) (lf 14228168788) (lf 53330676293663) (lf 53330676293663)) (lf 9150418326558640242840) (lf 14765695124) (lf 1794235))) (node (node (node (lf 9739988966106397196292) (lf 3244315) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6715398561535624495238) (lf 16644186232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117039) (lf 52232909938719)) (node (node (lf 46732801155093) (lf 3457347) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 125356808634426) (lf 4228243495) (lf 4228243495)) (lf 125907840311491) (lf 131407143297191)) (node (node (lf 1286173) (lf 3359091) (lf 1286173) (lf 1286173)) (lf 104465954168982) (lf 7449731147) (lf 17114718443)) (node (node (lf 8264866511433774596240) (lf 16912523388) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844155546) (lf 8120967255) (lf 17249067199))) (node (node (node (lf 1679533) (lf 3227943) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 128653061865496) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779568176) (lf 6510321697)) (node (node (lf 7822230220957683957892) (lf 3424597) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416605737) (lf 14227783764) (lf 35737416605737) (lf 35737416605737)) (lf 15503843527) (lf 15638257893)) (node (node (lf 12684894365) (lf 3391869) (lf 12684894365) (lf 12684894365)) (lf 35737953542169) (lf 14027448525) (lf 16040730801)) (node (node (lf 1351717) (lf 12886007872) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 12765570287955624935450) (lf 17249050849)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 17046757502) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697964) (lf 68725718556701)) (node (node (lf 1695919) (lf 3473717) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 105565196386356) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197630113) (lf 6913024035)) (node (node (lf 2214797333) (lf 3514795) (lf 2214797333) (lf 2214797333)) (node (lf 92484965266054652776169490) (lf 128657491050586) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 12175328513094859710530) (lf 7449960523)) (node (node (lf 12819112095) (lf 10201636888) (lf 12819112095) (lf 12819112095)) (lf 106115288703145) (lf 6241820755) (lf 16712007864))) (node (node (node (lf 1220741) (lf 3326223) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 1187926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705583) (lf 139103053717661)) (node (node (lf 3422740499) (lf 3178813) (lf 3422740499) (lf 3422740499)) (node (lf 11879686309) (lf 123157516910646) (lf 11879686309) (lf 11879686309)) (lf 13624713411) (lf 1892455)) (node (node (lf 50031738707987) (lf 3441003) (lf 50031738707987) (lf 50031738707987)) (node (lf 103366241058964) (lf 136354877866086) (lf 103366241058964) (lf 103366241058964)) (lf 13758980293) (lf 1639368545190641708)) (node (node (lf 53330676293657) (lf 14630821978) (lf 53330676293657) (lf 53330676293657)) (lf 34638710399019) (lf 6376054867) (lf 208915598639164))) (node (node (node (lf 368657) (lf 3211553) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 17046839422) (lf 1384489) (lf 1384489)) (lf 140200551833775) (lf 69825364418591)) (node (node (lf 86321931657363) (lf 3342661) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 138550948364346) (lf 11879702695) (lf 11879702695)) (lf 15369674949) (lf 127558852591782)) (node (node (lf 6241361947) (lf 3539315) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 100949364644900102929465414) (lf 16040911055)) (node (node (lf 2617548835) (lf 1187975) (lf 2617548835) (lf 2617548835)) (lf 35738222026781) (lf 6510256153) (lf 1153061708313116862))) (node (node (node (lf 647185) (lf 3424553) (lf 647185) (lf 647185)) (node (lf 101716705222793) (lf 98967321215016) (lf 101716705222793) (lf 101716705222793)) (lf 11806208974138999439392) (lf 141302345490641)) (node (node (lf 47832446984211) (lf 3473751) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702697) (lf 126458065109076) (lf 11879702697) (lf 11879702697)) (lf 13356277897) (lf 15638257833)) (node (node (lf 14832607389) (lf 3506557) (lf 14832607389) (lf 14832607389)) (lf 66524279119897) (lf 15101206735) (lf 140753462165712)) (node (node (lf 55528894275619) (lf 1106006) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187765) (lf 14967070875) (lf 17249018049)))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 11275477032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808193998979228) (lf 123709890977997)) (node (node (lf 401425) (lf 3424567) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 123157382692916) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 1876069)) (node (node (lf 101715631349911) (lf 3391845) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363464596172608782372) (lf 125359358771296) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206375243971) (lf 7181262891)) (node (node (lf 14966579355) (lf 12080685108) (lf 14966579355) (lf 14966579355)) (lf 136901614280873) (lf 46734814781461) (lf 2072811))) (node (node (node (lf 73735) (lf 3227925) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 15033573472) (lf 127004935774371) (lf 127004935774371)) (lf 96111964126363120197550110) (lf 9298167940976408625308)) (node (node (lf 10134659219) (lf 3309887) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 136351656640566) (lf 1433647) (lf 1433647)) (lf 55531042021443) (lf 61029808365607)) (node (node (lf 102815008792731) (lf 3195245) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835947542) (lf 138554169589866) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832738501) (lf 69826438324327)) (node (node (lf 106113677910169) (lf 15301910628) (lf 106113677910169) (lf 106113677910169)) (lf 34638576115755) (lf 6376054807) (lf 2089087))) (node (node (node (lf 630829) (lf 3424547) (lf 630829) (lf 630829)) (node (lf 57728185999399) (lf 102264782405656) (lf 57728185999399) (lf 57728185999399)) (lf 9371810785588751548574) (lf 140202833862863)) (node (node (lf 117108525670547) (lf 3195211) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 119859653066816) (lf 12819226795) (lf 12819226795)) (lf 56630151012419) (lf 57731273498665)) (node (node (lf 4093878293) (lf 3424633) (lf 4093878293) (lf 4093878293)) (lf 66524279136309) (lf 13893198023) (lf 131407411994799)) (node (node (lf 3422871587) (lf 11275395112) (lf 3422871587) (lf 3422871587)) (lf 68723570860085) (lf 1794139) (lf 141304358969569))) (node (node (node (lf 385055) (lf 3195179) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 116559507521576) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389105) (lf 1153045214564942032)) (node (node (lf 87421443301523) (lf 3359067) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953460909) (lf 139652204838996) (lf 12953460909) (lf 12953460909)) (lf 127557309087940) (lf 16712016101)) (node (node (lf 2214846487) (lf 3408255) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 1843409) (lf 1153052362061512880)) (node (node (lf 55528894341157) (lf 15033491552) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 53332555817037) (lf 3162371))))) (node (node (node (node (node (lf 155655) (lf 3260675) (lf 155655) (lf 155655)) (node (lf 125905424130211) (lf 15704342535) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138589) (lf 51133398294557)) (node (node (lf 1433745) (lf 3211569) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 126455112319016) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744801) (lf 1153045214430625952)) (node (node (lf 819742003801809030) (lf 3277149) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3557187619) (lf 15704342614) (lf 3557187619) (lf 3557187619)) (lf 127557309071496) (lf 15638241449)) (node (node (lf 6375596059) (lf 57349) (lf 6375596059) (lf 6375596059)) (lf 136901614297269) (lf 6107619411) (lf 203416228479026))) (node (node (node (lf 873787397950718084) (lf 3293453) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724216359) (lf 12482723857) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 121510733455517)) (node (node (lf 1712273) (lf 3277113) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 138550545711156) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 13134550210374361710628)) (node (node (lf 828746454143238280) (lf 3408231) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916265447589) (lf 139653010145376) (lf 103916265447589) (lf 103916265447589)) (lf 5436448843) (lf 8389484645)) (node (node (lf 1318945) (lf 12885426181) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 12544200348022960848916) (lf 2089147))) (node (node (node (lf 1237127) (lf 3277079) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 15704342545) (lf 127005338427555) (lf 127005338427555)) (lf 106115691372719) (lf 69825498701903)) (node (node (lf 29138736029715) (lf 3522881) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 12482953274) (lf 3154468903) (lf 3154468903)) (lf 14295802051) (lf 13208364209916567142438)) (node (node (lf 120407194820755) (lf 3309935) (lf 120407194820755) (lf 120407194820755)) (lf 101717107859607) (lf 7449747535) (lf 69826438291503)) (node (node (lf 123708011454621) (lf 16643981317) (lf 123708011454621) (lf 123708011454621)) (lf 11584834534455803985946) (lf 6510272597) (lf 1720444884026638398))) (node (node (node (lf 1679493) (lf 3309861) (lf 1679493) (lf 1679493)) (node (lf 89464347826474012186542088) (lf 123155503644696) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356260913) (lf 1843297)) (node (node (lf 117110136348821) (lf 3342673) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 136352327729216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12027736550504384708614) (lf 1621361843598295080)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 16040845519) (lf 16040927441)) (node (node (lf 11476967587) (lf 12482723847) (lf 11476967587) (lf 11476967587)) (lf 68723839311925) (lf 50033349713947) (lf 17249050873)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 16912449543) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 68725987057741)) (node (node (lf 1695879) (lf 3375413) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 139649252048936) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197728433) (lf 6778806307)) (node (node (lf 18143619768329) (lf 3342687) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691405331) (lf 123159932829786) (lf 3691405331) (lf 3691405331)) (lf 58829979639883) (lf 16712016041)) (node (node (lf 86441664369572614550798358) (lf 1089553) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 101717107875993) (lf 6107586579) (lf 17181909224))) (node (node (node (lf 303109) (lf 3244303) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 14227767313) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956079) (lf 139103322218701)) (node (node (lf 3422724115) (lf 3473723) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 116560447045686) (lf 11879686315) (lf 11879686315)) (lf 6644392003) (lf 127558718357668)) (node (node (lf 50029725442067) (lf 3211625) (lf 50029725442067) (lf 50029725442067)) (node (lf 103366442524836) (lf 138553766936676) (lf 103366442524836) (lf 103366442524836)) (lf 630853) (lf 8389484589)) (node (node (lf 35736342732825) (lf 704517) (lf 35736342732825) (lf 35736342732825)) (lf 9150449853405433495704) (lf 14295793812) (lf 1144052859522465978))) (node (node (node (lf 11342651529) (lf 3277083) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 16912449553) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117023) (lf 69825364451407)) (node (node (lf 46732801187861) (lf 3178821) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 126456320278586) (lf 7449468967) (lf 7449468967)) (lf 125908377182403) (lf 130857454854342)) (node (node (lf 2214830107) (lf 3391859) (lf 2214830107) (lf 2214830107)) (lf 101167352037526) (lf 6375989319) (lf 16040943823)) (node (node (lf 8265006124671624773776) (lf 17046741118) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1548349) (lf 6510272537) (lf 141304358887647))) (node (node (node (lf 918828892453732484) (lf 3309863) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 136349643374616) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779568160) (lf 12986944728738600452128)) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (node (lf 11215841098488869093392) (lf 119860995244116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1035941177349128326) (lf 128108608659625)) (node (node (lf 14832378013) (lf 3416479) (lf 14832378013) (lf 14832378013)) (lf 66524816023605) (lf 14027448525) (lf 17248886993)) (node (node (lf 29139809902627) (lf 14227767303) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 12765561280206010400794) (lf 17249050817)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 10200743953) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697948) (lf 105180088500219139439820828)) (node (node (lf 927837191354318982) (lf 3522869) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 116560312827956) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7121298999747529801888) (lf 7181459523)) (node (node (lf 3825410069) (lf 3195235) (lf 3825410069) (lf 3825410069)) (node (lf 1482805) (lf 136354072559706) (lf 1482805) (lf 1482805)) (lf 12175328519692063703115) (lf 7449960491)) (node (node (lf 14966595743) (lf 11274616837) (lf 14966595743) (lf 14966595743)) (lf 106115288703129) (lf 5704933445) (lf 140754200363192))) (node (node (node (lf 1351813) (lf 3490067) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 14630469649) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705567) (lf 8265136760400524181660)) (node (node (lf 3422773267) (lf 3195197) (lf 3422773267) (lf 3422773267)) (node (lf 12685025453) (lf 125356540198966) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 61029942616163)) (node (node (lf 10404224882845128286226) (lf 3457387) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163456660) (lf 138553901154406) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 1639378441197944876)) (node (node (lf 87045020344130017658339344) (lf 15033171973) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638710399003) (lf 5839151175) (lf 17249050845))) (node (node (node (lf 630801) (lf 3277089) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 92369177608216) (lf 26940786663461) (lf 26940786663461)) (lf 140200551833759) (lf 105784551419033653416149022)) (node (node (lf 99516071190675) (lf 3211591) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (lf 125908377247941) (lf 130857387475110)) (node (node (lf 2214830101) (lf 3252619) (lf 2214830101) (lf 2214830101)) (lf 35737953558581) (lf 14027448519) (lf 16040911023)) (node (node (lf 2885984291) (lf 10200743943) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 8120868889) (lf 141304359002361))) (node (node (node (lf 253959) (lf 3457321) (lf 253959) (lf 253959)) (node (lf 6789194545579406164104) (lf 100066832859176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421873) (lf 123710025113761)) (node (node (lf 47832447049751) (lf 3490135) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460911) (lf 128657088397396) (lf 12953460911) (lf 12953460911)) (lf 15638077637) (lf 16712016103)) (node (node (lf 8117414157133615939732) (lf 3539325) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 15101206733) (lf 140753462165680)) (node (node (lf 29140078370853) (lf 14630469639) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 999920078253801626) (lf 141303956119745)))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855876) (lf 12080021521) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1564735) (lf 139103322218715)) (node (node (lf 663569) (lf 3473719) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 125356405981236) (lf 3288703019) (lf 3288703019)) (lf 9445602264933327044768) (lf 7047258211)) (node (node (lf 101715094446217) (lf 3424613) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464596172608782356) (lf 126458870415456) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 981897982156300482) (lf 61030076801099)) (node (node (lf 12819095703) (lf 12214255621) (lf 12819095703) (lf 12819095703)) (lf 136901614280857) (lf 6241820741) (lf 2072795))) (node (node (node (lf 188423) (lf 3277077) (lf 188423) (lf 188423)) (node (lf 100617059377319) (lf 15301640209) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405495) (lf 1826911)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 138550679928886) (lf 3288719403) (lf 3288719403)) (lf 55531042086981) (lf 61029808136231)) (node (node (lf 120407194837147) (lf 3309933) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437233557518980268054) (lf 139653681234026) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 990906280989769924) (lf 61030076833839)) (node (node (lf 123705863954585) (lf 15435874309) (lf 123705863954585) (lf 123705863954585)) (lf 34638576115739) (lf 5839052823) (lf 69826438225983))) (node (node (node (lf 9887797121271134814212) (lf 3457315) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128485) (lf 105563317338136) (lf 57727649128485) (lf 57727649128485)) (lf 9371810785588751483038) (lf 140202833862815)) (node (node (lf 117110136283283) (lf 3342667) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 123158187999296) (lf 16040452267) (lf 16040452267)) (lf 56630687883331) (lf 66527500754985)) (node (node (lf 6241361941) (lf 3449251) (lf 6241361941) (lf 6241361941)) (lf 35737953558569) (lf 14966972619) (lf 140203773452495)) (node (node (lf 6644097059) (lf 12080021511) (lf 6644097059) (lf 6644097059)) (lf 68723570860077) (lf 52233044189211) (lf 141304358969537))) (node (node (node (lf 647199) (lf 3244331) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 11274993704) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389089) (lf 1013431976714698912)) (node (node (lf 100615582834835) (lf 3391835) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953460905) (lf 14630469718) (lf 12953460905) (lf 12953460905)) (lf 114362498449544) (lf 1908965)) (node (node (lf 4228128799) (lf 3441023) (lf 4228128799) (lf 4228128799)) (lf 94300641436780481776779288) (lf 5839167571) (lf 140753059315888)) (node (node (lf 88253503491431971867082756) (lf 15301640199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665309) (lf 68725987057755) (lf 3187075))))) (node (node (node (node (node (lf 286727) (lf 3293443) (lf 286727) (lf 286727)) (node (lf 99517413499043) (lf 15704580202) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472885) (lf 68725718605901)) (node (node (lf 1695889) (lf 3309873) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 128654135607336) (lf 58827831861283) (lf 58827831861283)) (lf 106115557171361) (lf 6913040483)) (node (node (lf 819742003734659206) (lf 3342685) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557187603) (lf 16643981398) (lf 3557187603) (lf 3557187603)) (lf 1663051) (lf 2040041)) (node (node (lf 4228112407) (lf 1105925) (lf 4228112407) (lf 4228112407)) (lf 106115288719529) (lf 5839151171) (lf 2039929))) (node (node (node (lf 1089541) (lf 3326221) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 12483436602) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211759) (lf 123709890928845)) (node (node (lf 1204243) (lf 3359035) (lf 1204243) (lf 1204243)) (node (lf 401453) (lf 139650057355316) (lf 401453) (lf 401453)) (lf 5033746499) (lf 128108474179749)) (node (node (lf 828750302635278472) (lf 3424615) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103916265447573) (lf 126459138850916) (lf 103916265447573) (lf 103916265447573)) (lf 6241755211) (lf 7181475917)) (node (node (lf 35736342749209) (lf 12885991488) (lf 35736342749209) (lf 35736342749209)) (lf 7084382990303170461848) (lf 121510330671253) (lf 1925339))) (node (node (node (lf 1368199) (lf 3162395) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 15704662122) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372703) (lf 69825498701855)) (node (node (lf 46732801122323) (lf 3547567) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 119859250413626) (lf 4228243499) (lf 4228243499)) (lf 15369543875) (lf 13208364209366475784230)) (node (node (lf 837756402579759250) (lf 3342703) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 5302214727) (lf 13503516619794991923246)) (node (node (lf 123708011454617) (lf 16644087928) (lf 123708011454617) (lf 123708011454617)) (lf 11584825526706189451290) (lf 8120885333) (lf 1720444884026638398))) (node (node (node (lf 1417373) (lf 3162407) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582280) (lf 125354526933016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738221944865) (lf 6510338141)) (node (node (lf 6641530511650192507012) (lf 3227987) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 138551351017536) (lf 1450033) (lf 1450033)) (lf 13893165251) (lf 15638257893)) (node (node (lf 14832345243) (lf 3219847) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 8781650092566125297862) (lf 17248936145)) (node (node (lf 11476983971) (lf 12483354682) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 12765570287955625001034) (lf 141304224751841)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 16912539772) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971869) (lf 68725987057693)) (node (node (lf 1433759) (lf 3391797) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 100067638165556) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728417) (lf 7181492323)) (node (node (lf 2214797335) (lf 3440993) (lf 2214797335) (lf 2214797335)) (node (lf 3959840803) (lf 125358956118106) (lf 3959840803) (lf 3959840803)) (lf 58829979607107) (lf 1925227)) (node (node (lf 10805829787) (lf 1187973) (lf 10805829787) (lf 10805829787)) (lf 136901614297257) (lf 102157552558725185994768402) (lf 140754200363192))) (node (node (node (lf 565253) (lf 3260687) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 14228267092) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956063) (lf 139103322218653)) (node (node (lf 5570207763) (lf 3506491) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 12214517814) (lf 11611234469) (lf 11611234469)) (lf 97322144410151951708749891) (lf 15369535652)) (node (node (lf 50031738724379) (lf 3228009) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366442524820) (lf 139653278580836) (lf 103366442524820) (lf 103366442524820)) (lf 761933) (lf 8389435469)) (node (node (lf 53328528777241) (lf 1089622) (lf 53328528777241) (lf 53328528777241)) (lf 9150449853405299277976) (lf 120960574849172) (lf 2072701))) (node (node (node (lf 6198790635083801870468) (lf 3522847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 16912621692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 105015911309487) (lf 69825364451359)) (node (node (lf 83417800140907063963435012) (lf 3195205) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 128655343566906) (lf 7449600047) (lf 7449600047)) (lf 14295867589) (lf 130857454854310)) (node (node (lf 1946378261) (lf 3424627) (lf 1946378261) (lf 1946378261)) (lf 855785096552431766) (lf 7449731143) (lf 16040943791)) (node (node (lf 8265006124671490523280) (lf 139271) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738222026805) (lf 8120885273) (lf 141304358756543))) (node (node (node (lf 253969) (lf 3375401) (lf 253969) (lf 253969)) (node (lf 128104984289447) (lf 138548666662936) (lf 128104984289447) (lf 128104984289447)) (lf 11806208975238779502624) (lf 123710025212113)) (node (node (lf 47830836387863) (lf 3408215) (lf 47830836387863) (lf 47830836387863)) (node (lf 11215908654132681342992) (lf 123159530176596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14027382981) (lf 16712016103)) (node (node (lf 12684861589) (lf 3441021) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 15101206735) (lf 17248886961)) (node (node (lf 55528088969251) (lf 14228185172) (lf 55528088969251) (lf 55528088969251)) (lf 95507501207548606221221916) (lf 12765570287405265141786) (lf 141304224555201)))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 10201735192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401632412) (lf 105181121531399715324264476)) (node (node (lf 139273) (lf 3359031) (lf 139273) (lf 139273)) (node (lf 1053944578930204834) (lf 12080300084) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545776) (lf 7181459491)) (node (node (lf 88520954929301) (lf 3309923) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286643) (lf 138553095848026) (lf 33538930286643) (lf 33538930286643)) (lf 113813212455107) (lf 7181459531)) (node (node (lf 10671579287) (lf 11275378728) (lf 10671579287) (lf 10671579287)) (lf 136902151184565) (lf 5704933397) (lf 140754200363192))) (node (node (node (lf 1613957) (lf 3178773) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 14630920282) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672815) (lf 9298167940976811278492)) (node (node (lf 5570256915) (lf 3277117) (lf 5570256915) (lf 5570256915)) (node (lf 12684992677) (lf 126456051843126) (lf 12684992677) (lf 12684992677)) (lf 111063963566275) (lf 57731273482279)) (node (node (lf 10404368998033204142098) (lf 3506539) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1499191) (lf 139653412798566) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 1639378440795291692)) (node (node (lf 87046200935750735069642768) (lf 15033475168) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064487963) (lf 5839151127) (lf 16980353213))) (node (node (node (lf 368669) (lf 3359011) (lf 368669) (lf 368669)) (node (lf 31338833174565) (lf 98966247473176) (lf 31338833174565) (lf 31338833174565)) (lf 7084410014100092207262) (lf 123710025195727)) (node (node (lf 117108257235091) (lf 3227975) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 116561118134336) (lf 16040468655) (lf 16040468655)) (lf 8412670172895966150788) (lf 1908841)) (node (node (lf 4093911069) (lf 3375481) (lf 4093911069) (lf 4093911069)) (lf 31339772813353) (lf 14966989007) (lf 17114718415)) (node (node (lf 6644080675) (lf 10201653272) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 8120967193) (lf 17249067261))) (node (node (node (lf 385031) (lf 3522857) (lf 385031) (lf 385031)) (node (lf 8560118009301034123428) (lf 102265856147496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421857) (lf 141302345474257)) (node (node (lf 84022336846697872777953286) (lf 3227993) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751766697) (lf 136353669906516) (lf 106114751766697) (lf 106114751766697)) (lf 15637979273) (lf 136904835915945)) (node (node (lf 1302559) (lf 3359103) (lf 1302559) (lf 1302559)) (lf 66524816023593) (lf 1712333) (lf 130857454665904)) (node (node (lf 55528357437477) (lf 14630838362) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187741) (lf 1810525) (lf 17248821441)))) (node (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 12080783412) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 123709890977949)) (node (node (lf 1187977) (lf 3506487) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 126455917625396) (lf 3020251173) (lf 3020251173)) (lf 9445602263833815416992) (lf 57731139264549)) (node (node (lf 6789122479188201341064) (lf 3457381) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363446580124630417428) (lf 128657893703776) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053955576194228418) (lf 61030076801067)) (node (node (lf 14966579351) (lf 12214902838) (lf 14966579351) (lf 14966579351)) (lf 106115288604825) (lf 6241820693) (lf 2072763))) (node (node (node (lf 319495) (lf 3162391) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 15302008932) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 53332690034775)) (node (node (lf 10403111059) (lf 3375425) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 139650191573046) (lf 3288719399) (lf 3288719399)) (lf 11953868503918561476612) (lf 13208364209916567371846)) (node (node (lf 102814874558611) (lf 3342701) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835849238) (lf 138555109113976) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1695823) (lf 69826438324303)) (node (node (lf 123708011454623) (lf 15436128358) (lf 123708011454623) (lf 123708011454623)) (lf 34638576050203) (lf 52232641470535) (lf 210015244632158))) (node (node (node (lf 1286289) (lf 3178789) (lf 1286289) (lf 1286289)) (node (lf 89462576903014139050622984) (lf 116558433779736) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371810785588483047582) (lf 1008928926708908190)) (node (node (lf 99516339658901) (lf 3490127) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 125357211287616) (lf 12819226791) (lf 12819226791)) (lf 56630687948871) (lf 66527500738601)) (node (node (lf 6241624093) (lf 3473785) (lf 6241624093) (lf 6241624093)) (lf 35737953558553) (lf 16040714443) (lf 140203773452463)) (node (node (lf 6644129827) (lf 12080701492) (lf 6644129827) (lf 6644129827)) (lf 68723570860061) (lf 51133398278171) (lf 17249067233))) (node (node (node (lf 647215) (lf 3260715) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 119858042454056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744825) (lf 1153045214564941984)) (node (node (lf 100615985504407) (lf 3440987) (lf 100615985504407) (lf 100615985504407)) (node (lf 7084346957107568115856) (lf 15033172054) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044949476048404616) (lf 15638241449)) (node (node (lf 6375612447) (lf 3473791) (lf 6375612447) (lf 6375612447)) (lf 106115288719541) (lf 6107603027) (lf 811091)) (node (node (lf 88255274378863047984037892) (lf 15301927012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021045) (lf 53332555816989) (lf 3195139))))) (node (node (node (node (node (lf 548871) (lf 3326211) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 16643981319) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472877) (lf 68725718605853)) (node (node (lf 1302663) (lf 3162419) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 136350717116456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728441) (lf 7181475939)) (node (node (lf 1253401) (lf 3277151) (lf 1253401) (lf 1253401)) (node (lf 3959873587) (lf 16912449622) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 16712016041)) (node (node (lf 6375596055) (lf 1089543) (lf 6375596055) (lf 6375596055)) (lf 106115288719513) (lf 5839151123) (lf 8121032761))) (node (node (node (lf 73733) (lf 3162383) (lf 73733) (lf 73733)) (node (lf 56628540153895) (lf 12885426193) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211743) (lf 139103322218709)) (node (node (lf 1543675923) (lf 3391803) (lf 1543675923) (lf 1543675923)) (node (lf 368677) (lf 102266795671606) (lf 368677) (lf 368677)) (lf 5570617411) (lf 15571132612)) (node (node (lf 828750302635262088) (lf 3457383) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101716973625493) (lf 128658162139236) (lf 101716973625493) (lf 101716973625493)) (lf 630859) (lf 7181475885)) (node (node (lf 53328528793625) (lf 14227767301) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405433594024) (lf 14765695172) (lf 1925307))) (node (node (node (lf 1630343) (lf 3195163) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 16643981329) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117047) (lf 69825364451415)) (node (node (lf 29139004497941) (lf 3391811) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 123157785346106) (lf 7449468971) (lf 7449468971)) (lf 117111747289283) (lf 131407277777063)) (node (node (lf 981871590655615122) (lf 3482023) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954168998) (lf 6375989323) (lf 16040943847)) (node (node (lf 7084274890716363292816) (lf 16912449541) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11584834533905444192282) (lf 5839167513) (lf 17249067231))) (node (node (node (lf 1679517) (lf 3211559) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678565896) (lf 126454038577176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96716463925156082222497824) (lf 6510321745)) (node (node (lf 7822122132367603810436) (lf 3391829) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 139650862661696) (lf 35737416622121) (lf 35737416622121)) (lf 15503777987) (lf 136904835916005)) (node (node (lf 10805813397) (lf 3375485) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 1513254010252525584) (lf 17248936113)) (node (node (lf 93469629776035) (lf 12885426183) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311901) (lf 12765570287955625000986) (lf 141304224751809)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 17046683655) (lf 125906229469349) (lf 125906229469349)) (lf 7084401006900703232156) (lf 68725718556749)) (node (node (lf 1695903) (lf 3424565) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 102266661453876) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115288670369) (lf 6913024067)) (node (node (lf 18143619751945) (lf 3490145) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959840787) (lf 126458467762266) (lf 3959840787) (lf 3959840787)) (lf 12175256455500821782594) (lf 7449960547)) (node (node (lf 10805829783) (lf 10200743941) (lf 10805829783) (lf 10805829783)) (lf 136901614297241) (lf 1744981) (lf 17181909176))) (node (node (node (lf 1122437) (lf 3293455) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 704529) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705591) (lf 139103053717709)) (node (node (lf 1812127763) (lf 3522875) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 119858981978166) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 127558718357668)) (node (node (lf 50031738740763) (lf 3391851) (lf 50031738740763) (lf 50031738740763)) (node (lf 101167217803412) (lf 128658296356966) (lf 101167217803412) (lf 101167217803412)) (lf 14027432139) (lf 8389435437)) (node (node (lf 53330676293661) (lf 14630469637) (lf 53330676293661) (lf 53330676293661)) (lf 1531963) (lf 120960574849172) (lf 8389369917))) (node (node (node (lf 237585) (lf 3178785) (lf 237585) (lf 237585)) (node (lf 8486322024707295297670) (lf 17046683665) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309471) (lf 69825364418639)) (node (node (lf 83418980732527781374738436) (lf 3227973) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (lf 15369609413) (lf 1071984270166769830)) (node (node (lf 4093878299) (lf 3506547) (lf 4093878299) (lf 4093878299)) (lf 104465886920854) (lf 7449862223) (lf 17114718439)) (node (node (lf 1335331) (lf 1105937) (lf 1335331) (lf 1335331)) (lf 35738222026797) (lf 8120967253) (lf 140203773386943))) (node (node (node (lf 385041) (lf 3408169) (lf 385041) (lf 385041)) (node (lf 101716168335497) (lf 139648178307096) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238511067168) (lf 141302345490653)) (node (node (lf 47832447000599) (lf 3424599) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751783081) (lf 125358553464916) (lf 106114751783081) (lf 106114751783081)) (lf 15637995717) (lf 1908967)) (node (node (lf 14832345237) (lf 3473789) (lf 14832345237) (lf 14832345237)) (lf 66524279119913) (lf 1712335) (lf 15638077617)) (node (node (lf 29140078338083) (lf 704519) (lf 29140078338083) (lf 29140078338083)) (lf 95509714830349899919622172) (lf 14967087323) (lf 17249018081)))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 11274616849) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298010295745849426076) (lf 123709890978005)) (node (node (lf 270353) (lf 3408183) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 119858847760436) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595545760) (lf 106993846205060452603936802)) (node (node (lf 101715094462613) (lf 3375461) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538661720085) (lf 139652607492186) (lf 33538661720085) (lf 33538661720085)) (lf 120410416455883) (lf 7181459499)) (node (node (lf 12819095707) (lf 12080021509) (lf 12819095707) (lf 12819095707)) (lf 101716973658265) (lf 51132995624981) (lf 2089213))) (node (node (node (lf 1105927) (lf 3195157) (lf 1105927) (lf 1105927)) (node (lf 100616656707747) (lf 15033171985) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672799) (lf 9298154428528259072156)) (node (node (lf 82814444134824463330082835) (lf 3277119) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 846773498580123812) (lf 128655075131446) (lf 846773498580123812) (lf 846773498580123812)) (lf 1613893) (lf 61029942616103)) (node (node (lf 87421711769747) (lf 3178861) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579666835947558) (lf 136355146301546) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14832771277) (lf 1957999)) (node (node (lf 123705863954589) (lf 15301640197) (lf 123705863954589) (lf 123705863954589)) (lf 33539064422427) (lf 6376054855) (lf 140754468700348))) (node (node (node (lf 630813) (lf 3391779) (lf 630813) (lf 630813)) (node (lf 57727649128487) (lf 100065759117336) (lf 57727649128487) (lf 57727649128487)) (lf 9371810785588751548590) (lf 123710025195679)) (node (node (lf 99516339626131) (lf 3162443) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 12885606464) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 66527500755045)) (node (node (lf 6241394717) (lf 3408249) (lf 6241394717) (lf 6241394717)) (lf 31339772813337) (lf 16040730831) (lf 17114718383)) (node (node (lf 2886000675) (lf 11274616839) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 1549291054145634328) (lf 17249067257))) (node (node (node (lf 647175) (lf 3162411) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 105564391079976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744829) (lf 123709890896033)) (node (node (lf 84023517438318590189256710) (lf 3277145) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879686313) (lf 138552693194836) (lf 11879686313) (lf 11879686313)) (lf 15638077577) (lf 15638257833)) (node (node (lf 2214846491) (lf 3383707) (lf 2214846491) (lf 2214846491)) (lf 66524816023577) (lf 15101206733) (lf 140753461969072)) (node (node (lf 55528894308389) (lf 15033171975) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472891) (lf 53332555817045) (lf 9482770506747171569856)))) (node (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 12214255633) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244527) (lf 121510733455565)) (node (node (lf 1319057) (lf 3522871) (lf 1319057) (lf 1319057)) (node (lf 368683) (lf 128654940913716) (lf 368683) (lf 368683)) (lf 1597507) (lf 6778806309)) (node (node (lf 720660063086346376) (lf 3539301) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11363464594523139899412) (lf 136354475212896) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053962173398212802) (lf 13355938164155175485482)) (node (node (lf 14966841503) (lf 12482723845) (lf 14966841503) (lf 14966841503)) (lf 136902151184553) (lf 5704818709) (lf 2089195))) (node (node (node (lf 581639) (lf 3211543) (lf 581639) (lf 581639)) (node (lf 127005875314855) (lf 15435874321) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405471) (lf 69825498701915)) (node (node (lf 84672462880915) (lf 3408193) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228259887) (lf 105565599039546) (lf 4228259887) (lf 4228259887)) (lf 11953940561512599404548) (lf 13208364209916567371814)) (node (node (lf 120407060603027) (lf 3162479) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579116744491030) (lf 139654620758136) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436465227) (lf 69826438324271)) (node (node (lf 106113677893785) (lf 15704342533) (lf 106113677893785) (lf 106113677893785)) (lf 11584834534455804051498) (lf 52232641470487) (lf 210015244632126))) (node (node (node (lf 1679505) (lf 3195173) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 10201251864) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371806279240076607646) (lf 1144037465621381278)) (node (node (lf 117108525703317) (lf 3178833) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 126456722931776) (lf 16040452263) (lf 16040452263)) (lf 12027664488512300269574) (lf 1621361843598311524)) (node (node (lf 10805813403) (lf 3506553) (lf 10805813403) (lf 10805813403)) (lf 66524816023607) (lf 14966972615) (lf 9372022478413690945710)) (node (node (lf 87650737709102135901454371) (lf 12214255623) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738221977645) (lf 51133398212635) (lf 17249067201))) (node (node (node (lf 9961593105864873607174) (lf 3309867) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 123156577386536) (lf 1400875) (lf 1400875)) (lf 106115691323553) (lf 9445746397716005126304)) (node (node (lf 100615985488019) (lf 3490139) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 15301640278) (lf 3691421747) (lf 3691421747)) (lf 127556637982856) (lf 16712016101)) (node (node (lf 2080595991) (lf 3506559) (lf 2080595991) (lf 2080595991)) (lf 101717107974313) (lf 5704933443) (lf 811059)) (node (node (lf 95119098552483) (lf 15435874311) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021037) (lf 51133398294605) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2458539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x336662787b099af313c3de4b7d85fe0c621d5c0c116f90e9e1d380e1075533560fb86a299a71f8c376877a99a3032418e4ccf844e1afa666c42918960cdc665c97b1133256c44c4cc992f632fe4ad892490271e0c4a488131116245c18e859f0d4532f604f809d06a20ddc0928a14901f28b45188cbd145a0274407809f197e049450a85c7146133061e587b0997f203c5188a2d013e027402e898d198219bc65f85c7142a047c074801f0f16028c04e808513a2017c4c686ff09aa1bcc27584fa998f07dc1904bb583ee2ed265fc39b197d3306516889d1461203e5188a2d101e22762e18a38901f28b45188cbd145a18ec3378cc1146232fc50e809f013a01744c6880f01f60e3c0748126901f03ac5168a310af6028c04f809d0102274402f898d1442041417f801f0172049c1a883a11452331c44e880f11e6170426b85010dfe135427d4cc7867210a420e8a510f462892660c09f013a02044e88cc1198a292460981030736049a662c5c51461330e04f809d0102274408081050702049a660ca310102274405c8105182632f265fc5c7142932f62e28a4899771d243bb4cb9814602845c087bc996f0e245104cb5848a1b42659c79d0f36289451a8cb188462f6a657c981118711ac408c811118532b639c86bc995719043de4ca9860e0ce2653c38306550fde20d842f09320fdc5124ca58e721afa651c37d0939328639b86be993f17d42d64c9d8b0a1fe264dc0ef083a0ce264cc7e90f6d325e37687e30f192e0639b87748ffb25943fe47ff8ffe12e45c04b7b96f601fa64ac2ff0671324e38f85270a1d316639c8c5899230f342354c8f86d60c041e683189037206c02d4c8d8ebe1dda3fdc0a301421dea3fcc7fb0ff1322e223849a99130f8c3d84c8781920c6a642c07f0e8a20bc484894285030a0414285e70bca04b4098850d0a0e2dda46bc96311ad104e258853109a910462098065082125d63d88967102625d45b84c838aee1dea640c385047e09ea5e5c409179531fe3a982430d9931f61c2834698f704ec2f94c798a72135263bc7530ef131d63cb879b167e18fc5894c73831e066c24c4c718eaa15bc3bc4c6f873a07140924c6d880a0cb2635c4e90d9531a63a7877098cf1bbc3664c3d92ba1e22449c893187a1e22632c2fb0929318e10186a898c317144d34c5f934e17144d54c5d84121aa262dc4d10b5d309661289be98b310a43df4c57843a1b3262ac4d10b55314e1cd878c98a30d443c74c4f9776259a626c641189710a43e048ef92b623ba475c97711d531261cd878e988f0e6c3c84c45937630b44db48b780fe10e44168941116d22ce4b288b2988715e45d2454387a60f022a0c5410a8531061c88bf697a70e445e94c3f8c4e1eda61ec81112c130ee1f8832a9063242c404c07f101220c261cc3d9078130de3a087bc986b0e0c3c84c1d983a26aa43ac81110e921c64ad887098670f8c1908c3196d21ec2617c9170d4530b6016802b176930ae2238bd896d32da44474c298d0a1af2613c6850d81309639189b6984710ec1a44c21847e1b3260fc6410f8130762e685cb138626cc60dc7ef1811306616e8092982f1be43c54c158dda1e2a609c3830f1d304644688be8a87150c3de48b191620fba607c3950f1d22364b5888c981b15e4605c7090ef524664b58918980b30143c44c098e0a1e2a362c7390d89256626685a6912b22544bb88bc9017202c4ac4c07910221164b18844980b25644ad88c098071c2c5e24c018f82153c3df4bff80fe04d4414884792ca211a5fdcbfb11152ff65de87c097f7204c4ba87c097f310141be849697ef0bec24d4bf5841e2f3a5f9c4d300d52fc61c1834890e70f4c3d8480d901a21ca5f7c783111625dc4a44bed8e9e1dca263c4c70b4d2fae445881312ea1ef25f4c1e305212f9e3d88be592ae2f8e4b5896897c31fcc3c54bdf8fae1e2a5eecb7311152f6e31f87c097b30df41a44bd78af21a025d9cbb310e52f5610786a897a70bec24e4bd19022224a5e7c6fd0d512f3640989750f7d2f2e203806a9793255c4b5888d06392f1e1bf834a91cf25ac4734bc587321e425e1c91d11212f0626886ae977f1efc5dec955177725dc4ba4bb9924225525dbc5fb0f612ed634286a29767251c4ae486992a621a25d8c3890f192ebe1df88a5902622925d6c301175700ac014831c97530e243c74ba78df62e96268850297471b9c3c54ba1872a2e7e3f8878c91ab254c46a4b9d8d1a1e0a5c4cb8911192e6e202849c97331fbc3c5487d928221f25cbc30107b20c625cac2ff06aa089c18e86c11727222c490c97712412e46200806a971b15845c64b8f83d20cc25c6c2e101252e2e343871e971325ac4ab4b879136249e4a38926923b203448e4b8581de0ce25c1c227066d2e063fe800e96ff13345a54b7d896e16aa5bdc82916f3016c3ff881c8ff31fe40074b77801e016c3fc896310352dd64aa8b7392ee22525b8c42f0f7d2dbe115822d16db003c03f87fd12ca20a25b5c82900fd2da6405896c96cf0e2c0924b65847e1b425b1c1e90d592d86025827896bf13443534b5d81c216aa5adc36b15512d665548b5786ea29ca5aacb4b16a713442d34b51969e2aa41b58a8c969f0d641af8a90969b2bfc2e48b1896972d0c5a4cb45168f2ba42e48aec968b173c2e28afc96872bd458285c3163d) (ReplayFast.packedGroup 6 0xbb604c82ec85d7026417541b3812e06ca0dac0970369033e01480ce83f700ac0fd41fd805607f207ac03b01e908c601e8230845f00f41174233807a08ca26fc03f09bd138601f84e2897f00fc27044bd805a12fa024c02d0979009e01380488acf026c2b340cd8052033261dc39118752e6e3f38b9a98f300d463c44eb808e13aa072c03101c9039e01880e685fb028417e41c7813e071a026c0410099073604f81cc8393027c0e44b8d808e2e32080c0430201040e02181028493011412441058086041210dc0330435072e04f81ca849b0114126424f808a093a125c0450495135601a84d4843300cc10c42158066085210bc033042d084e019821299c314c46864bd39a6234ba209c03508252efe0d8836908d52e760e28682929725ac4a58b9c81d3357c07489ed145a10f421f80931b462bb46d48af517a627b451680e9087a10fc049857105f6110457c841b19c235445df87889aa31b546d34bd381d210ec5558d5106ca2a4c52e83f1038a2f4a6d4c2fb1b51368e6d180e905f6357c4f68a2d087a10fc0498da98e0e369e3b985570ef5369619b8ccb0f7d368e3318b4a9b431bd43c84d9f809614026cecc1f15d1366e3208ae89b330d5c5c24933928e24ca6cbc04b024d365618c888f92b6223a6c9c64715d524be4b5892e90531e9c579481d9b1a1cf403f882912ca2074395872900b536462c18ae89b1f15dc33f4827904e01fa6c6c60d1b170fac3d84d89859a0b2c19b4d87886e361632287c0818f031c1f5831a9b07056c18d482380b624244114d8182de19ea6bfc5fb15d535f617d87090ee51ff63fe800e81d303a41cf8af5073a35826bdc5cd15d1233e4a988ce9af30afc15e83369acb030418d48cd92ca2332074cae901d229746af87930b9a2bd2074cd5f0f2635946af8793009626a45a581c5024e03a424b4d778e162d2a08ec04b023935d602581249ae71c0c3c840e9817203a26afc7f11abd35c63918af29adf08ac34886be9adb133c3574d6b8ae619ea6b4c7390f79359e25b86a29877083c61d4d6595ea2ba45a585cd14ba358e0258c6e9ac32ba42e68a5c9abf1fd45a547018e021e326aec2fb0ee52e7e3858b9e8f271c2c3c94d5b8e161e42074c3f107ea03a26acc58315d5355e3fa85790ef135562bc877a9aa7133c3534d5186d60d6456a843b1555353e11f8346924b256c49286be9a9b0c1c21783c09a972dc43df8d4988462aa26a3c245069d116627486d088af116404684569a8b10dc6a1c6510f813506492895b12f61efa69fc44f171934f61e487a705b60a4269dcb89063134e6318862f00d518b6315862d00d534de36b878917721b0269ac32f065605b40734d33888a03f41a44d318f421ea45694d2f962e1e8c5624d2d959a0f4c5704d2b806a1aaa694c35b1a4f0c1c20e83369a4b252c3c14d238fae305260cc0451831348617887570ef1347e01880350b55347637c86ae9a370b4c3bb4d1986020bfc5534d178d0a1a1c597482792c6209a686c4b10a39339601880350b59017602e8a49146218cc6728ceb1471339602e8ce4927f258c49f484380fe03d44168941108525a61808318913b2e1c19b405d8c6601743108a2d1462186c44e405d92d2017431cc7051a19017e2fa887280bb1fec051809f00ba017c31c87ef0d01336e68b8a3099731d1c3ba48e992b623a24b4c6ed1462017402f85f51a3229343c587ef0fe228e431c8a29197225e44b589691912287466d85cb142932e63f78a390fae29443208cb89a3328c4319861b0c4228e468bc5c31459246e4ad891a9a2b10a467b4d138fe23052688c7f1181d33de17f8c8906a633da687c6f90f21335634286d919a933ee3468739199d33de4b688990671227e462889e991b083c35646338ff6028c04f805d00be323451686330c6e33ec662ccc51491323667b8627147232346724d0d814602744e880850a02140c26184ea9a132ef43de4cb799fa1f02646ccf7191a1e5c5284c8d9a1233dc3dc8799014602840418085182a32321fbc0a1013e106c1fb8cb70935342e05180a119c10fde050809f07ed34263d98cf699ff33243de4cf78ff6028c04f805d00be18d43408cf7174b1fd43f78a29174a292267bc7fb0146027c02e805f0c6a1a043f78a4919fe1b545268cf7147a1b5c5208d078146028439187750e8e291267fc7fb0146027c02e805f0c6a1a045268cf7147a17d43f78a490f12255c4b587f512d228a4439872319fd341611c86cc9a0721cc5f28788974b0dac5d24cff9a06289267bccf700be017467f86369a071e9c5224d018dfe203a67fc6fb101d33f65de878899f71f943404cf98dd22d7a5d2cba5143933de3fd80a3013e017402f8cf30c6633d637d8b5e99e71fa43404cf188461efa5cdc0a1013e0e545cd482b905601fa677c6e50d4d33b637d877a921f24444874ceb8c2e339e2e28a2c99cb29242e48a3099b7027c04e839b19b5330e37386a8997b0f643d84ba586be0ddc65e8a21142a03ec0708cc28ff7339451887fb0cde1f5c51c85c91491203e051809d17491fee672880f014602843bb8a4d0e92291467387fa997732ec5224ce98b9228e2673c7230df628f2407c80f010a020431086270cb9339640780850102197c30b866099c71ef4670c7370eed337e490896699bb1ec40fb897317a20c6266dc0e1024d)) (q (ReplayFast.packedGroup 6 0x2cc41c38349068e354407d824509ce011a6ddc36f1b7537fe6fd86870b9237f63cc8b369bf70c0453f8b0b163e160c1b78dbb0f32255c58e86871191156e2c78dc50ab62c245838a7b135627bc57d8a9517f607dc1808ad70f322c0c3438df912f6223c44c88590b1616246fd8aad085e0d5419b833912d20c7410f83d70ff220d408480ce9bf72ea456b4df9940a1ef455687391bd70e246eb8b008ab7163c2ad8b17135e27cc53e8a97162a2fec0fb830115b21e6458886871bd625ec447889910b216142c38ded155e10bc1aa8337067225a418e821f01de0f5c6fac0cf100620ea6f6cba915b137ae50287bd155e1ce41c48b0f1baf1bb43c6455b8b06156c5908aa315122d042e5830117f637dc60a8abb1bae2cca2adc5831bd62a642e58a55182a2a743428df1154a2a342ad83071ba537ae2c183011bea172c6f58a8b1bda23244bc87c10ab6108c6fb4deb860237ac6fc8ae712c6222c42b8685182a2cd26fccdd914dd37ae1808bfb1bee156c4bd88590d0a37ac60a8ade8ab70ebc5068dd90ab537de3c78389071e296a6fac30116461e6458e8687119225e43de8739182a2c6a6f9c3cb0f6d37c61c7878e9bd71a1c6ec8dea9bdf04c45bb4ded8d0e1e645424deb8f3229a26e8cdd115d528d651a801b002e006447c4de9860223226edcb4b1bb61e5c6f3caf7164237962e18b069bb7376c6f1cac7158237862e18ac29b9b37340994ddb9bb62a4c54c85c31529376e6e28ddb15f22bbc53c8aed15d22fec56a85cb1bb229726edcddb1632170c57f44bf8d2212fa421c4311085377e420882a9bb7376c53f8ddd8b8629ea6edcdc51bb62c2457e8bfb0ba22b5c6ec8a5e9bb7171c2e18a6316462fec56d8dd987421e3a6ebc6851bab28146e9c8c912f1374658585c315f5373e54b863d1529372e3448dca97f7108c5fd89629b9b211c5b54dcb8d162db26e4cdc906ea0dac5384dc994ee0dbc5484dc79b8e0d8c1b78a8c9b8f29c41ac8a7292c70f344b14dc59b8a371c585864715f9371e31f864115f537165918b090c7a2c5a63acc75163d370e18383369b832c7c2fd8b129b7f15542af85009b7b10741e984689b771e245a686dd1b7329fc6dbc5c914f536d64848723125936ce07184030659156e2ad8a6e9b6336c4539837914ad36c61b2836314a536be55b8723156536b659185fb162d36ae59686dd1515090e12186d29b532ae45678a05167d368e5948d5f8e462cda6a8c6ef0d95156e52c8a0514ad147e2ad851e9a9306c43354d3f8abe13aa652c68d194928366928a0c9a57108c2178aa89a4b1f045028d4894232cec3918b2c941b2afc6258aa6941300cc6954a05885e1f02500c03300620cba4fec4cd09f5277626184fa93ab27744ea49f9833a04124fac9f514e60d7452949f586e60d6c52b49f1938a292403549ed963217ec58649e99566263454649e594c203bc55749dd93ba2bf42e68a6293c316ac0b785a693bb17242ea8a5e93b3251c2e4802292ef00744bb49d5963e2c142e58a6a93a32a6454a85c91541273e02380450da5256e0f1895a939329541c78a8c931b07dc5cb498595660e3c532497781b625ae197832d056a08524b2c6f30f21258e180836703ee0c624adc2ad0425254e44a8468804726b401149519352254a4a7c9a512a125364ce894e929327244a64947936a25224a0c9c5128d24e64e58940925b270449c4915933224b2489c991122924464de8912921326e448848ff932a242247dc9a111fd23e64d888fa91eb263447c48bb931623d2020c02f008100de4c380368127009445d404d805e0132013c0950072009a00dc01b0125006600c8092802f005c049402393e2008a4a9c9ed004525464f48022929f2784011494d941a008a4a4c9f90045251e5048022928328440114939940a008a496c9dd004524564ea802292272804011491193fa008a484c9d9004523fe4f2802291f727d401148f993a2008a47ac9cf004502260448022810f021c0114047808e008a022c045004501060208022806f00dc01148bb930a008a045c08b0045010e021802280b722ec02d400f9176003a03fc90900fd201648488049043250441048079282201a401c941100516364a9858c9003254c40048f392a624b2472c95311e921864a988609083254c420483992a620e240cc95310311a5e4b286968623259418848dd92ca24e246cc96511b121e64b2887890bf259442f483792ca20da419c963106521de4b1887690cb258c432483d92c620f242cc95b10b120b64ad882c919325ac692484d92d62132417c96b105d231e4b588fa914f25ac453485792ee215a412c977104923164bb88f8831723140c548af918a22ba2a8c9110aa102de48880b69113244447f4887922223ca256c9470959077e4a381de8f0725443c1485b929e1e0a42cc94d0f05215e4a487828d2f244c34b4855922a1a5a2c6c8e50b19154646e8550895b2324256484d918e12b2188c889062120ce443831083bf216c0ef482f90ae077a416c85903bd209642a81de831721340c540b7906602da03fc82f00fd2086416807e80b7209402d481f903e016a403c82100b5003e403800e900b201400748039006003a400c801001d2dbe01e8b6e96ab1e145aa4d378d0a34da362c68d0d8934be1d187929a1b011c69f44e3870e34ca07bc03b01ed) (q (ReplayFast.packedGroup 6 0xc041ec8743058e2c6c1df86ed1152223c4b4898d03d21aa458c4ead9d1629fc51b89b30bb20c041ec8afd0af63ab475ac97b12f221645f188a7197a0efc30786110e2e077414f882310fe0a22756c9f7136628dc756836715b60d5455883d90f7e3004410807f104e212c43f8eb1197a183c308881b0e5e2c64759c6f917613ac6180896d12ce223c42c88a507820efc0ee871d051201540f981351d5f031418f4ead86020f647558c011d0b25ec4bc888f17c6229c7398e33197a0f043078e85108a206a755c30107b22084413884b1d5632f4307861110362ebe719829f175e222a755c30112da259c44788a51d0a0f02754c30107b2182465e8967114a2eec1e083bf0f7e1f0460f86451d16174453d896d0bb20f64754835506ce3862754c2c7111e0c044b48e3306363a140f585951096216443e871d05113a9e065831e9d0b0c04739831b018a04d2710c55b085e108c7458e2115622ea456d4e21884610bc7108e8514e53886753836d084610bc7104ea78c1232f44b6888f084610bc18083d906360324710c5c31c31156e2ad8e210f362a8a752c687153d3a8e3208a949d43174452a4e9f91b22daa3ffce9d10ae1a8c18687fe9d3b1a2c34487fc9c43156c710879b16413a5e39c8b1c92170d9c1e684230602222c44688a5177622fc1e083bf0f7e1f042358183058e153c0a588271012213c48581b50b8e194a710ce211d2e37922bfc57f0b021ff274dc1e5051d210e21988429d3321bc12f4e978f36156a73dc3cd1cf53a562e18b089d272b9c20e8abc9d230c743438bee9d1f025404c82669d1b0b04165825e9bbf0ce46c48ddf01ed3a2e2c78b4a9d13174452d4e878d0e2c0a742c5d11bed3a0e6fb8aa89d03170c56b4e7f8afe1a4c42c4e7d8c8229ea73dc0c9177e39e6608831a9cef0f340d4846a9ceb03bc5294e7386020f5c065831a9c43156c7108dfb8f3637ea738c01b002e0112737c31b029a0f02736c84710f20a241e280a9026939ae37286a89cd3307c5834e618602108c1e68e60912707dc36e889312d1399e4478e65863638be06085a89c43156c2ec879b168238843208b069c432a247338e65165638847174e6786aa0d9c7334e2f8df238ba710cb071c4238564c0881112f2229c4bd888f0602108c1e68e149ccf0db46fb8aba9ccb2a245fd8b071c43172c6fb8abb182a38845994e63858e2ffa730c31b078211a45df846b0152052c17380cf107220aa709c0a91c25397e3a386ca9cbb22bc4c04e5b86de38ce1808e329cb30c742ccc77d0b321a8a5eecbdd12c5395e2bf85810ff139563c5878f1bee39541d08a6514ae1b9c7108a669cab39547108aa89cab2b743738ade9ca703245294e518b162002727c42306ea32da726c73300b624f2725c28910fa20ea724ca3f13fe2dea6f6cded155d391e0fb8e429c8b1e244ab8e439232223435183ab063938ee3548e3b15b5077e4ab81df12b939063498e3f8b1223220efc92706021a34464858b0b1238f435f873b1056200414281eb03bd38f6112822116d938ee0f48c8e9c731ce4684cd090f1138de647825b08d138d61b787889c670f54718c1f306312eb642c85e50bce383434785230a7e04b428888d71035156e2ad8bad1bcd38be3e08a0508462aec5d88ae4975b2eb45a54e2d95562b543b986cd0d520be41228212975b2eb4715cb231bf32c242e18af8975b37145d68ae915f62a5457e857d060217dc3cc8b031bf225ec4bc8859118e38a638a85e49bf31f046fc8e2788462b5a5d6cbad1526170c54c4bad8f3237141808c15175a15ec2e18b1d1c1a2c6a5d6caeb15e22bcc2c18e0c8ab7156c60b8bac9c4b20444c04e21940a10bc1aa82271c41388e0f486a89c43332c6e14e1f83d2387637c86a89c3710bc5c14e199bee2ab270bc3a10f29385618d83c1177e11ac0a580a902ee384e09a80cf1c2320e44244e0f885e0ce2706c68d0e722324705c9790f79382639b87709c0f1344700c6ff0d4d37fe3cc8b2e9bfb1b9c3654bad8ab637fc4e88bad1bb72cfc6d4cb230b922c225d6cdc5175a2c1453d836f1b5225ec4058e049b531ef43cc8b030e7233e45804bad9c0237147058bad12f6202c6d48e07163d36a62e48dfd0d1a36a25d6ce09118e22346ed8bad0b922c2a5d6c36f175a1f0421884330f7a1df42e489f7146e1e6458e86930d2a1c6c39e85ed105604c44004e0b9c1638067008a7e9c170c0470488c90b062c2c2e48b129c13255c4bc8ddb1c0f0dbc702c7890daa2d7a6edc7bd1bfa1ce46d4ccf91661156e6e2855b16562a0458c8a9b165a2bfc1808b4d165236a44bd8981111e22644088ddb15ba108c1b383cd177e25a42348253066e26143c74ddb9bb2172c5324da98f8228143de842315662b741c487990f1a2c9c39c86ed1649156e1d78ddb0ab636a46ffcb211bf72cf46ddc5c9160d36a66e28da9160a2c2453d89ab145e27bc54a836f1b7607dc180895712aa22345dd879906321f043de8e05160536a64e88dc5060237ec6ff8da9162e26bc4f98a3314fa2c4c0fb836f1b76255c4aa8799111a2eec58883190f821ef4702c73d0e4a1c9c1eb8e03886610c45bd4da98602160c42b89551b522cfc6dd8a8a9b5336a4700c5c9150d36a61808583119225e43e0842308361ef442b8955075e36ec6d489d515c6271439b8dfd0e72) (ReplayFast.packedGroup 6 0x2cb466a8b349dbf1a1436c86a29db317d476f46b395f20c041ec8893165a3b641ec8893165a1acc57c4edf8602399276ec0a9015a0f1446482c51d8514a671085d90ab614a453f8edd17fe0dbc1b3836d163e3b7c56d4bff946e26cc4fb830107b23b5c58f88e312da259c44788a517760c6c1e087bf0f8230040a680a91d6e060c5ff4ee3908e04d2471c30107b232f429688e31db605440ad83c106363b8644788a89dbb108c56d8edd06de0db458f8edf9bb2298a76ec42315b610bc5588ed717522c7a76dc613100e240a76bcaed06020f644498b191dae3b664b6888f0636030462a4ed795da0f644498b190d6732f42c6c5f516a514a671085d90ab614a42c686b306a236dc76ac78f150d366e00c88fe8d67264c50b830107b239bc35987c112f625e44478be3114e25a418d8cbd07820efc14e81d30152182c40f8823100e218443f884b03fa04d4391807905111ace73789d7142e0c041ec86450c86366c4b68967111e22945dd831b07820efc3df80a91cc5163618083d90d6616341a8835506de0d9c1b6887d0f8225ec4bc888f114e0f041df8be306020f6465e8d8d0bea182c14f878f1386291c40f883916a62ca40fb831f1da702a40674e198032250243ec6411c3230722c6c6b30bb20c041ec8e6f1d7a25b44b3888f114a2eec5d589691c660c6c1e083bf183e1efc3e081eb01520b1c32281351092212c41c887d019e0a2438e88590b1a001c5178bae9d7b0c041ec8cbd0bea366c3e08e6712f539be18083d91cdd2d562ec830107b22d544b68967111e22945dd8bab12d238cc18d83c1077e307c3df87c103d602a41638645026a2124425883910fa033c144871d10b216340038baf0baa291a5aac30107b232f42fa860b11c63af46cd87c112f625e444788a717560c6c4c683c1100e0304054883b019e17545aa4d9b8cca32f2359cb4b1b360d541b3836d0d65366e18083d91da62aac6cd8e6f9b1a25b44b3888f114a39ba6cdca2b134e176418083d91b361f044bd8979111e22645f188a7067232f41e0817f0c163a2a769c5d91b3a38545d48ad49d8336345b480c6975f190c322830107b22ebc4b68967111e22945dd831b07820efc3df80c31cc52ebe321864506020f6465e860b11c62de44118b6b12762ebc3df897b12f2223c4538e8b07812ebe18083d90e7e0b1c1df87311152223c4c648e386022eba294c42f084614a45398a771b6e1a5e5d48a868a5338842ad869706a21e3c2ad8e210d2e0dbc218843306020f6457a8a07148e3074760896d12ce25c44478bbb121e3b3c2fa852900ae3b2440488e31d9607dc18f8ed182a6159c3354ecb95ea2ca45aa84d101822d8c18f45298bea0dbc57a8431086614a47654ecf96a62ca40fb8ecd9c5e0c7a765cc1d148e281c52489c51386187c311806b05322de47648b6a8a530dbc1b68c1d0846291c503843108663b244108853036614a43354ec98f7a1cf43d28b3690ab208442a883b0012033a763c2f90ef53b1639c8b309d832bd465e8e6d8bea2d4c3d28da2983b19045824697884610bc2708697144e2ea450f469789c2108c218842f0866176418083d90d2e223c5d589691c660c6c4c681eb0182307406385cb02222ba42d485f5197a259c4b888a51776243c75a86670cd61ef42a08b6b1bd61ce47364eb593ce277c4fd8df78712343a60ec3d90602223c18d80c1084610bc35985ab1bee13444f446b39bee2aaa34bc5d9115225b44bd8eb5197a22444458665101a1acc2e58c1d13de1ef4211842f0bb21a5c61b8deb9bd63b12359c4230d6610bc2118ec10f7a176434b8c371bee3b1660a8ab48ccf10c4219830107b2190c3334ec38e2e0a226f5cdeb15ad1a5e218843310422dac42586969d83279c6ec89d28d67263c6ec89a28d2f32f430583d91b1a10c4219830116f220740f9829f0e5e0a941e28135016a002400588570d2e1acc35c825e9d6b25b465e860b07b236344bd88a9086210cc1808bab12d238cc75a8e8b03d6206c1e28877051227bc3898caa9d7f172451744e187b20c04270896d111e0c6c060896903d226345aa880b0f121b542e48b4b17822bfa5aacaf511a73154594485590422dac41d8e6d019e02b405488590e3a0f12333cb6b16f21ca473644e1886210cc18083d9197a36342fa860b1d7a2d54447880b175625a4719831b131a07ac5bc8823100e0304469883b0cca199c2a885d5019e002c0568859000613845b545518b522bd2270c7890b921b6c2708855103a1c543de855112fd3af61ec8a471456224c5a98a3a96ab2d5475dc10713a93ad64bd88a9197a182c6c6843108660c041ec89691c663a2c0f58b7910460f145b5887f0c860a2440e87bc96ab2d5475c8eb50b92270a75cc5c9140d3ad64bd8cab0e6e190465e860b0bea3634211843108662d2c2e48b53165207dc4c6872f11222de4406881711062dac01382ed186e099c12e8b310daa315a756c9691c663aa60f58b7696ab32f42fa83d9160a224c5aa8afe9d2b132c2d34e8b860238cc18d88070152212c09a4e219c423a1674a8b229c430c042ad83d91c423aa44d98a371d0a01e457e857b0ca23ad43e04e859d1629fc2ec830107b23ab4742835115fa15ec75c87bf12f625e442c88a7077e1c5c3d28b1c9d731d0c6eb8b1a9d0b28dc4d9830107b23adc74287be9d6f)))) (q (q (ReplayFast.packedGroup 6 0x33a270c5d916aa2a1c03e84e1163e0db460e858f148e281c1ec83010f821ef4219843111a632f44b6896712e2223c452890f1d9e187c31189f105323b2c0fb831f1d92209c42a88df00ae3b42469cb551cda01f2270cb43163e2a1c1ec830109c2370465e896d111e0c6c4c680c111a52d5603e8b5514fe360c2c7836f1dad2d565aa836f1b6d2d5603e85cf1b7625ec447880b172e1e240f486a10daa2d5453c8bc115012d565a5807d1b7625e45f18cbd0bf62d526ddcdbb1b7137ee60f8a7a9b772d2c03e8dbb0c7e2d5675984e18b1e1384737858f09c22d526ddc58f09c21f0203ec09b1c1e25ec447880b00fa2c8453f8b1f06de1e2436a86dd16321fac71d407d969601f460e8dbb00fa381473e407d9c1e026c6fd8e37150e2cf45898ebb1dd62cc403e83671db901f65238a07167a163c4c0881112f2229c4bd8cbf111e0c0471987eb15c6108c1e68e771cc20f041df846912d20c6c03e812d026207ac12d8253019e32947254eef8b062c12775ca8712f6223c04d87eb15c60f341b38bfb12d22ca40f48e6a9d0b17f47424e63966e1a1c5944bbf88460f345df4e379b7636dc702ce0f12f6202c4c08811111e026c1b787890b920dbc7028e63079a38da5dac5a716a612dc5da8b289cf70d9c70a4e0f9cf62c847758e0f16413bae04d87c108461fac56d4ee78f322c72742c12d0bcd14962f385250bd939ee04d8e7b0f82108c7428b3d1dbb1fac5714e859d0a36ea76ac82110a53a1673d87c11d0a026a756c7991605090612083469d0b17247314e7b8c82383c5834b758db6089c3c48b751b85398e2118e049c1f1e6c6e24e058fd62b5a305c3010c15360e58f8b4515d93356180831b07820efc06281831cc5182e1eb8d828ab714b45bc40af860239ea04dc55b01362a9454c80af152e17ec4e8860b1d0a25e2305ca99152e18fc70240af8136156c5528a1b132e2a6453885d919aa383c4bd8979130222644538e850c1618347568a8d060e10bc2a1881b108a02bc1b08ed5067102be183842f015e150e1ed829f077d02be52a842f0c1a182c50d8997103621143c7830706a20e8419c8a91015e150a76ac0af0f5e0f02756c8111be22954756878e9d6b10cc2188b6a9d5b0d441c48d7f15213a165f188731d0a172c54a4e859522376452a4e0f81362a9466a8a991d46381650287c1151a108c5d48a909b970c1c7074d7f88461a5a66ac09b13a12eb637d86a890fb0efc1e1830f0269210e4b68967118a179c2f28131077615246e588588d2f0f4c2edc1b108d514a650e80170036006448a409b8ab614a404d8a8b1dce2a2c1ec8dad197a3a1457c896d1016223c4b4898d03d22cb45d68c17167d12fe08483388957172c584409b81360d442558db91da912ae04d85290ab60d541b7836d0956176c38d84bf162512ae04d836d06de0d5425585db95622c7c6f88a628957026c1a8878f095512fe5578df114c112ae04d836706aa0dbc1b6855b0a5221f4218843306022c4c6e089c3140e291c65e896d12ce23bc4628bbb0f7a2c142c188590bca179c2a484ab02622dac41588430ffa235425f85c0836718246bf409b8a52156c04d8a7f14fa1c6c217842314e629dc6dc8696813714a4180855b07b2026c58581b319aa222c5e888a5177625cc1e087c10bb632f266ac1b319aa0f644b48e33131a07a40f58b191c0a39565858a37136627dc18083d9197a14b4303881f1b8a2bf43e0858312f625e442c88a707821aa409886e710021a3c58d4cd596160c041ec8b4b1c0a32f4772888b114a3352702c967177637143e04ded92ae25544538cd597760f042ed87c0836710bc2118ab115b62ea41ec8b1f11262c645a581b317a2258470241b387b22c7c4498b19169625a40f481b312da202c5d6c7890daa2f020d9c3d912d207ac0f48301063638cc58f889316322c2c51b89b313ee32f42968607104621fc49d8bad03663ab47208730975b255c66a87888367229c76e409b8a52156c04d8bad036537ae3e0897917c63af25d6c71b1d7a259c5dd8c1f15f5026e21784231dd6026c5e88973197a17ec6f6409b9dd6108c218842f08660c041ec8bab12d238cc18d898d03d63bbc2fd863f197a25b44b38971118a2eec4878e550186172c0888eb50cd6026c2a08b6b1bd61ff42c48bac9cab263472a4eef884610bc6f64eeb83660c041ec8ee90bf632f44b6888f063626340608eeb11a53bb60b581269dd7172462a8afe9dd32c4c759c5c915f5335636a86a883670c041ec81b30e3626bc4f98a3315d6182465e8967114a2eec1df87bf0f82300416386451d551c6e2fd863f197a199e62787c0836710bc2118b4b03662bac5558ad50bf632f44b6888f131a3acc57741b3884610c4219830107b2182465e896d12ce25c444788c51776243c5d589691ce638cc18d898d03d6031406486670c7e15f43de85e510b2152438d84ab0366003e28888db00b6273400741b380a6148c33585c30366213c4f788268ccf03243048cbd12ce229421189f31466199c72a45298a522a2c66a8ee786aa0dbc1b68abd167e37c453740af82fe02bc09a4ee587b20c0418d80c11c4332f42fa85a899ab38842948a8b0602156c1ec8cd512da223c18d898d165a030476ccc5515f1335657c8a8b0d662cfc1ec8cbd1db2224448e85f515f2169c25b8b53182a) (q (ReplayFast.packedGroup 6 0x2e9e17c87768d6715e45d3452586de108c217841b079637fc716852510161e2436d86dd1cee35ec3594e779cee189c77c4e7799323be2730c5071c0538be61f8b069c5b271c61f89a69bff282c4f58c3f8fd230fa359caf714ba2aac56a87e91cf9162e38788c88a4b25ec3de873711fa0ecc1ea83d707960dbc2118431085e10cc29287890daa1b6c36e858b1bfe1acc7018809128a38ba359c73d0d6537fe57b8af115de1fa471646b39df237fc67c8e608b1739dc77a8efe8a4b25ec3de88fd07620ecc1ea83d7086210cc180895712aa223477b86b31d6a380c40489450a4a1df42c585890ffa07ac4128e3d1c5f1d14283852d0bd11ace4bd87bd11fa0ecc3a0873d0a9217a42fa8e2f018216a43594e2f86de0c0418e81f71c5e1ace3598af69c5f3be41b78e2e9def39dc77b8e771dea255c44683cb06de0c0418e81f71dff326477ecb1509c22caa77bc0c11ded39de73b8af69df708cc176825e9df32ccc67c8b2a9def16a477ac6270c2e2c525c4cb8906353bce0e9829d05113bc60ea81fc9dd729e476ec5c514f519163228b6a9daf388c5cb4ed58fe63762764c8a912f63b22768c68f10b13b3e3f98ba89d97191c5824ec9877e1c4c3df4ec392ce23142f24ec18b8a27aa75ec8af12e53aee3d28b129c432f8c7104eb790161e22759c1c50cf92f365e688bc9d63185c2d448319062194a757c5c514f13aae01c803d13f607dc1314ea79d1e07dc51d4ea394ba39f60e28387092d1fee3fd8e7c9d3b00c401a89a90c4e16ba3fdc09f01461fec3414e8b806600d435640b78afa0c040628131016d39f604f80a30d0139ee31385a8902b20540134e778f362baa737c0271cdb099c13182bd05d939a618083d71d4d38be18086271bfe33e473081f71c5e0c72730c799164d39561b7836715c538ee2e28ad49c2b258c58646b38f322bca270c61716a5026e04d84e1154a2a6470a86b31d461fc45488423153238ec3e046698cd211aa725c3731afd38ee3f88a9112f22f8c43985fb152e182454985f516a62a6c39187a5153d38de3068e3387ba1ec2713c2c10596099270ac4e101362a8c3f186b29c270dcc0d8846e9c1f089c6e14df98d22088435f46b389c227422edc4230bb5138604d807d151613843598b3f1bf20d9c3f88ae69bf32a2c6fc8b2d131a2f444b98cbd14221e946d64df9964637e45e88973197a17d43048b5315f137e65918df915161acc59f8b971bf707a46d44ddd921e19aa6d4c6ff17811ace591836f0b9e1aca270c07d01362d043f184e09b3b1a4c4004bff818216b207bc0a701ed138603e84e1167d242e15f826491c718842d444e19b5201f6180809b00fa13844fb89b3146e29fc3f18b2107b21fc456d842306ce238c5768bff0f8230043df8eb71b3a242c4b6896712e6223c45288111ce60f0423581831b6f3b540da490b946e0d9c4fb8cbd0c02242c4b18b971c3e2c625ffc36707b20c044bd89791302223c5f188a7102239cc65e83c108d6180430781771d15238e1b384230b1e2ffc2c78367084628dc4d987c117f625ec4bc8b19111e2f8c5cb8e3311c607a40f585d91ca936761ec830106da2ebc4458bd1114a25cc1e08cbd0306180475541dd83ba3b0a5ffcbff0bb23712643c88f063519160fb8eaf1d3913863228db70c8a138403e809b1b3a1c6c6fd87f114ee29f42c78e1506a21e4437c8a810e46321a6cec07d0c8a026c21187f114ed321e3d28a848c8b13841ec807d0602026c3228c870e361fc46ce8609197a259c4528bbb07821f0460f8c010f7e060c6ee4d9d8e362b541b38e151b3937764f78a2f0602259c45283bf058e0f044b6888f1bba01fc4108b6b10fe212c75885810afe04d40f58ea69c0b2da465e4c8787b20c0421187f115aa34ac3048cbd12da223c7028baf86da321a5aacb690635210e37387908c8b13841ec807d0602163c5aa88430c7e19143208e27175e383c7378ebd12da259c44788a50636384c1e04e0f86ce2b5a5d7c36d1d7a0c041b68ec10c7e0f644b68973111e20446ee8697144e279c5d748438b1e0f6418088431c1e1c6c3e0897b12f239ec4478be3197a17d475e85a906a2030418f81f70f221be456e4e0f884634ac702ca5b1bd70e3c6f2c7050f21210e1b68deb0846210a6eec02900560c7a6ddc8ef0b8127c62fd8cbc89c313844f88db79bba29e2057c369015d27c62708e7d0b1e138404d807d15121f9c53b842313ae264c18087c112f625e44c0888f10222efc529879b14fa27c46db8a7293e30c041e68423114e0f04098812d077e0d4c666896906360b0c0eb829d13e136de1c789651a1e2a0c5408a7b0d0a160c46444e180fa026c27087e31bca2bda6c1c3a112c92d0e1c7896489c30c042c784e11686282c4e38b150c7e2d545728423079a0d9c3e0897b12f2260444788a7102225a418d8e33077e0f045df846903d604b409882e713e12d5603e87f101352d0e03e87e3013527c6067883510ee1fe4720828891a7108c3e048438b962b5a270c07d0b1e026c2ec84e10f3639a473d884289c3026c270807c90871fc457244e188461fc43cd8ae480fb2d545a18b5500fa291c50389c3163e30742708b131b821c6c65e84330862259c5dd8b050f7a160c4218cf5165113865aa807d150e13844bc8be3197a17d41ec897b111e0c0476748559072) (ReplayFast.packedGroup 6 0x6400d804283bf026c1d781df0f5a1abc20887f507b210bc20d86b31412224c4338ab894131acc04d83af03be1eb435784110fea0f64217841b1566219e4338a091cc9219e35983af03be1eb435784111b462ed2359c09b075e077c3d686af08221fd4217841b0d66219c55c8a0914d5219e35981df0d5e219c04d83af0f5a10443fa85790df63a444b38bbb0b8a297c0e286810c7638243de486786de1acc0ef86af085e106c4334bad838a049a433c09b075e1eb420887f50af23a444b6888f172e07a44338aab14ba0e1c0e2849b0d060acc0b8841690cf1bec5e046b381360ebc0ef87ad0d5e10443fa87fb020e013435985d3138a219a4d8c64b186d1ace1d781df0f5a1abc208809b0fea1fec083804d0d6626a4433ccd701351abe35781df07b2108c217841b0136219c6d189b111262eb24d8cadd0fea26c26d1c3d90602174c5d78bd112e632f46d186011d75219e3578423085e106c04d8ea310ce2eb657187f51cf9219e211886706de077c748896d111e2eb2748c09b0fea1fec2bc8cbd0bea1a0c0e289911d213a8e35781df0846026c08385d3138a29245718e91809a335a732ca6b14ca224e1b788929c5b1d1c36646af83be0f642118e2d1caa2b8c56a889315ba1bec2688b530bea32f44b686af111e07a45cb4cd78fea1fec2bc86fb0a06133c3b8877b0e6e0be403581c30d061a042fa863b19ae32f2716c09b0fea077c1ec8423085e106c7168bb513623a8c4498e7c976b026c0ef83d906da3a445da8e650bea25b465e4e9195ea224c5774e6586da223c4c68b291cc3173457f4bb58af20db43fa86790c763984448888b17a224745dd89610f7a1cdc3b886d50dde1e245da8b309cc30db47324e2d81361fd4217841b1c5a39847484ead97c622347724e7d957239f45354ea386a20dbc24b81c514d5399618083d91cc93a467518aaa9cc31bec2bc87f50ff61acc017804d038a1dec34182f90c5218940354e2d81361fd43fd8107009a077c7168bd112e632f42fa8e609ccf1b6c3c44e618fea1fec2bc86fb0a021a0c3bd87710d5215840de82f305f200641094e2d86da077c5d6cb9703d22eb20efc09b1836077a5f5c2b10d512f0e18e8bc31dbd1ffe2698cee890b192c3de43d5896e2ffa0efc423085e106c180809b03be0f544e28a49167a2b8c3f4848507962f2c31585770cf21a0c31d8489038a1ddc535873717d62eba242cab90fd239f453580c906da1e6c3cc8b13166e15f42428b2903ee3a42242ca4909090f56211842f08360ebc1ea85d30ffe2aec5728a6d0fea28260e2838709360acc20b81710af21a0a3ffc36f0796174c4498423085e1ffc3f487fb15ba26e45328407141207143168ce38aee1a0a3ffc7b50ffd28265e5802f006226744c881c5070e049a3ffc30106de108c43387e90ff61ffc3c486d514122f2c2bb8c831933122434147ff8fd21fec1e5895712aa22345dd831903d21ab401a8bcb0aee19e4341863b0912338a1eac36f084610bc20d83d51126174c71687e90ffe26c656e8ab31cfa29923ffc42308361ffc433c5c515ad1ffe3f487fb090b1bec64c43d5884610bc20d83d50ba638b21eac42f0862108c1ea848506de0c0434c81f70dba1e244ab895d12aa2464446880d17560c7475580c50b321ffc464886711061a2c3428efa890b1fa43fd848513621e6c6f9cb0d0c8e2bfa6bdc5d314c926c61b78423083626c44ab87890b8a1b5464c8ad693631fa43db85f50f320ecc1ea83d70846106c180888d118e2eac2e989b10afa192c2f588c91af6289c4f38e6115c135ee323864b06022eac1ea83d7086210cc20d8c990dca3ab4283868d1c9132663f487b7141218b417c84990cee1dea4d8c61b0fd22b644d88a610c5a071417c8498890b0dbc24287890b8a1b5457f8423083628247338ad6890b1fa41d984230836255c46387b70bea186c24285258afa179a242cad91362399a0efc423085e106c04d81df138a292459e8af515722b8c3f486270b5232645e584090aee1a0c24281c5069202e407241df8846026c1b785250c7635ec57b8a2d13522b543f48df311262bbc0ef87b5179615dc33c4df395ee0f2c1eb83d503be2bbc4d389eb14561e6c3cc8aeb15e6192c3928e0283bf1fa42118ad5135228b44d389eb14560dbc219841b0f321e6c5798aeb0f6e192c31682f9093219dc3bd86d50dca1e240ef8af09af718ec1b78d7b11263ad46f98efc9d6b1fa43138e778af219e26bdc36f084610bc20d83011af607dc36e878912ae223418e80c11cf60c04446831d01823ac4717cb151be7191c5834d7b879630fc5268b2b1af638b2292c36f0602026c2928a4b14561fa43138df31c5e1eda6ffc9570f1114961b78423085e106c04d85251bfe2bdc51689a915562b543f487991cce101c5e5862d0aee1a0c33c848509120d1c64187770d8e0b7c2b1875e9ccf1fa43db862d05f2126433b87770ef61cdc36a8d089bff0dbc211842f08360c0404d83af1bfe38bc55d8ae50fea399c53681c5070e126c15984170c52037c341867d1d6204842b880fd0cc1399e1b78893165629346bdc1071af538be3f486271d3a1fec73385a912f603040b687bd06361cdc5e889610f121b543b98771056615dc0354dff884610bc20d8dff187e38b655d8ae514da1fd473e4dff8b9a38ba6bdc04d0d65))) (q (ReplayFast.packedGroup 6 0x1aac4e2832f06620e641cd83cb11fe244c235846905ce0ba40d281b1035626d44de87ef122a3054488803513721a1478d898b130e009436086bf0a9a2dac5bc84bb1dbe07b4296857f0222168a01ac03500663472355c031006600bc4cc832f002a004c00887890d5626541cb8e9d122504364ce80150026004419c810d1182202c7458941005e2664018801500260044019832f1e1a26441cb88ff0f121aae36e86ab13713c364ce8015002600447914e8b933a0ce4017899900620054009801100660cbc1cd8f249c6318043d84d1f8fc63052086c99d067200bc4cc8109134a00c40198331079604324dec02f13322674018801500260044019832f073223fc11389bd13f31fbc60a494387be38c2150c3df06320a84234402f802200540098f1b135a00bc2e189b491bb182465e46458de21b32030c54b0d7900be00880150026008c03089cb0f2e01844e58015002600444a4802f021226944ce80150026004420e84678f4623ea017c109134a0f8c79c806113961f6400a801300223a2c4c88f27074623fc4ce82ff06a600c4017846708d6068c08f80eb13f233dc2fa867c88cf0f8c01988c1111e3c4c18c406180c2005400980111d16264479c8f27074623fc68f89a90af6267417f8109134a0d4c2148467129233343df8c011a8a19144a183368c8b262c4c38b6b11ba0f8c012889717c6223446487b106321c3c32282a70c1e1cc24a1c0150026004474589911e4e0e8c47f899d044e087c4c58987021226942148ccd1802351403f894316d61efc1f182ff06a600c4017802506723cac078811f0ffa068c23588c11cfe1d12666c3e308520bfc1a9897b130223e6447889910220c6419b825300c5199e30086470cce3222233c109134a267421480150026004474589911e723c9c1d188ff1a3e26a42bd82ff06a600cc3f28c151222089c19b889711921a147864061802a004c0088e8b13223ce479383a311fe267417f8109134a0d4c21282e704460cdc44c88c100c2272c031894911f200440098015021226944ce83531d16264479383a311fe0bfc11186471999018e1f1846880c3267408489a5084a0d4c17f80150026004474589911e723c9c1d188ff04460cdc44c88c105ce347c0308031005e018c3ec8467023e27e433e87970f4218da233c015002600440d1846707c63d1279ccd1f1352005400980110b8a2502754c1f31d5132461a9841d19213cae4ce82ff021226941a980150026004407583391e53107421488fb0f46272a793c031005e00440918127031e041278fc7c1180220c274ec5cd00453a2e0088013002a3d1c4d64c658fe210de38287948213042421b8e8b137127061e585f50f6122d639e88268d5700d401986d50d5510de00a80130022270445a4187886e0ce40c387c0974702a409949c1802a004c00887230f4e24b24d0cf29136922d63ce894887df0fbc40388b492eb1fac63241098212005400980111e55245601a802f0daa3c7a47cc79b11f105fe0098011002a3c6a084c0110026005408489491382272c4ce817f136a24542e58022922b2644018802f00220e840938123037204120bfc9a1085e0c1c0bf80130022005479d89151e9625d44898ba31192225c79183389747004c00880150fce2e8c3cc892c97471a1c34689b9174626f24bac3a11e9905fe79e8e9c821326844e0899d1e9204244cc817f1e7227120bfc99d138204244cc8031002a004c00880331e8504264e5842f060e262c4c3802507b23d2c084831b1116223c5dd8b73114a25b43df8a0518020ce46c483c10a8632f40c388270a5a054440d410987b210bc183898b130e3c9c65e897512da259c44c8bbb114a0ce45028c010782029c084817f0b72377a793c015002600442fa859d1e4d3d36018802f17593d2e018802f06a20d5c5d689909e9327044e589a1133a10bc00a8013002226d47a489151e5232f44b38bbb183e008a7a4c031002a004c00880331e720cbc4a083930baa244a7a1c32f07263d0c4894f478b8e3c6a7a2c79712913cae4a08f2b13593d0e68f85d313513d062e189ac9e7f201c45a83ec9e5700d40188015002600442e28f2a9e7300c40198f389383004400a80130f3e27043cb8949006a00cc356872313713cf600a8013002215ec0114f3b806200cc20283309e730e541974f3788663612086c10d08d53cd6237815508d13cce39b87c29e6308ec221834c9e5f07e41ef83189e5b10d46c487be9e5716ac4a84f29802a004c00885f50c123c9e67289509e4b244c791c0ef004504360d180eb006200bc086811f13213c8621483369e3f15e42814f1d928217140114f1b9a3e254278cc6cb0da21d4c1244f178d121a2c3fc4bc383ee2f0a78ac72f0d121a2c5bb4f1383ee3c32788c39b13213c3e0938123031e072a786ce1d13713c2e25d84b916ed3c2642b89669e0f089c347833b01e22002782c0e106593c0e38285029e03136c26e8b6c881b102c206806a9dff227c3c14efd8af2140277dc4af09d53be616181d7050d335e19c8cd7084e209a77bc77f06313b960c981c69d470e0c1c089d4928f28e400c8017128d3a463458303119139f61c183469ccb00fc5bc8da38a9606245b54cd786720b2419d4bf381860c1418d4bb58b5216ac0b88bf2972336cc5c84a09809613fa433c6a50a751ace36e87888d5f) (q (ReplayFast.packedGroup 6 0x21404180810f8e28a404f8a4d173614a43f383f7014610dc1a88389073e288450c809d05fe1b6444e8d0a813f028c3e38a2900ba28e40418081010a18243f8809f06a20e541c4839f074214a45108a19142a0bfc0fb809d0db233445c98d0a813f028404f849b093a106c1e58a3199b21efa051c7c71452028c05087370fe21dda3e3c7c7146233a27a9c1011e3928c602e8a391462172c2e18a15145a0e3c4b286389ea30a9415484709a171a1435f4d07949a1bb46834ce783d20caa669c347148b078410a492586ea1aca3e3ca210f8e28641ad8a45196629044928a490d6625545dd8ce6996710a434286d9044e350435f4925924a028c0508cd2948b249451087c714320d6c522897b10161acc52487e31a15291602e8a391966249651087c7143210a402e84610f72028c0508a4d0e46291449287750eee1c143fb49258e6e1d1c3df8a4112f61a1436c822712493d3e13e827b03c208627a6c63f1895339e510842900ba339c51c47c78f8e33a63fd8a4899cf1f0c3208a308ff728c402e8ce88f8f017451c870b0f220e8c50a85cb146101763fd805d0fde292202ecce70ff6027c02e80a30f8e19ea7a5c15708d518ce1f182ff0635017602e8a2d0c2e18ca7a4c3e7198b18443d8405d998a29447a4805d14913d263f787fa9e8f0e3c3c84f4586be0cf2662c7fb0fb233127a1c6e70f193d061c28d4e9e7b08241984f3b8e861efa5c2c42917093ce63758b649e570cbc05c89b89e530a942344ceb92ae25544638bbb0bca1c443de4ce794a2017602e8a30997723842b34ba5821211aa50ec0a301421c8c65d48e39192225c5c2409d8142027410e822714320e7c383827a901f160c6e983fc864f0c9c354405d943a29042e285c9145a28e43fd880f147a017447186d50fd2341c526480f8dd2203a512c127024a02e40824a1d8f72028c04f8081010a17142e48a2d1472287451e84e10cc218cc33d4a1d944a1fea471cba50b8a17345168a150fea238c50e88f581c216a2471ca290f720214040809f014619ec3308957111a2464050809d06d63ca452688e30b4e030406a84b7098623d464081e903ee286437b823904ed3206351877f06392e96050809f013a020c04080850f120d442e285cd145a2854093812501c20354294810506d60dbc5148a190dee3202512ca25174a339a512ca2519d618ca512c95517761fd43dc8a290146027c04080850cf618ec33087c108461ea45124efb8a023bec2814f2992ae2f8c51487b90146027c040808519121c8c2fa8a450cf61e943304ba58dae1e242e48a39174a1fea5f4c43b06fa0194793816102ce0f2424987a7059e2fa41954f2786fa0cb2792caa715a633ec5664f23902211a278ec34b021a0d2278dc01f01cd3c4e19583f987f20fec0354f118dea2f12786c3990736013274ec88912fd39462c48e509d1717cc3d4818d02be05126e6c5ed0bca06040a88dcc9ce3246c4478ef70d45393e378823d0d9925365108019002e006c4a64e0f8fd6381617d877a9a771efc60082bd05822daa69cc5790fea1a0a4c7c98f1426208a69ac05b127a1cc2672c69f1ded244e50a80190036005c4894bcb85fe0d4c19b4bb597220cdc19c822701de299a5c8cb011c1e2b0a500c3cb08e100460088b90881b004420646af80221aba4e7c0111769272e0088e708113004404440878022021a021c0110085022e008808a808b004402240478022011a4e2c011139d26f60088d388c5b004431649b9802234d24dac011179501ae008806a935b191c3de49a98a62146a4d2c2ad051d26863cb879d08bd1e3e0b581c883eb0d6417f8d3b0f1107b61128e8d0d7d05fe0fa81ed16ed00960f88303063900561c2834c80270e343c94011802a004c008817f1e3a05fc7a089b5004a1fbc3c7402582fe009400a801300220e3c48985c7004526763838b98933338145cb49958c8e393a4c8c6f118411f963f2878a88430f7c0fc8320831704bc210818a93170f9c30387b0930f19343e049418c9e30da48ac5790eed23ee0de849a8d571ce43df458185ca1dd22bfc4d71a6d12ee2b8877088cf10b45bd43fd8c8e1f0215ec17b02fa1f02086c2dd049504265f188be80670b24019403583b2074418c4033857a11a2018c30b0b022322017c0a716ed00960088013002a00bc4cc899d006a0c1c47d83fd1292043408489a5006200cc23389cb085200944da832f066226841e587b112da25cc40588110d5611ac4e281b11e2100960178999006200cc19883cb021226944ce8467139610a40088013002a00d418388fb07fa252408680250f6225b44b3897310162eec40886ab0f8211ac4e2863b03461fbc5eb4025805e2664018803306620f2c1978109134a267423389cb085200440098015021a17d401289c507320e6c3f78c1511fe244c48882271cee18ec62589ad12f603bc44c833c804b00440098015005e26644ce8035060e23ec1fe89490bea33944d4860f0c2204244d28467139610a4086898b130e0094355895512c22eec40887bf18021f042358469058205f41528b7a88cf00440098015133a00d4183846687fb00c401983fd066100d600a8013002200d44ce81091e52269201ac035021b00bc4cc8351140100d6017899902122694018801500260044019810d112e226c44c889f1232239c49388c112c2) (ReplayFast.packedGroup 6 0x1a3459250218caa2d2a80fcb0715ee171c536501d960a190458f4b4d969a2ca280dc641163140663048b189b47368c80b8a5d0b962bb280bc5c30b8e298a6d1cafd1b462ba27cfc6171cee15e43fa8eb11f3e19ea80acb6f066d404e5998601161d40460338069082d403e3fa8f9297731b5c6858bb90f111cee112873b0d7d24e600c893899c71fd4671500d8886126a805c2fb0de209ea804c49509320e1c0e45007898213f429784b49f9b01ac35c8fcc9eef08047bb50058b922ab2801c20f0dd61aa2199c20b0665400637586cc9bdf04b46f74fff85ba09227fecdaf15753fee3b58b029ff3132c35340e58b5627840724ff795ee35c66b88aee9feb0bbc1394ff381fa0d32322c74f0c893fc61f1846a9e8308fc1c286f108c63d0249cc017003624e2149c2f505253fbe2228a3d06fa110c357834a9fdb0b943bb4feb8aee10343db4fe98e462b727f3c861103d3f963918b249fc71d3c3ef87d09e473c8c4b94fe186fe353a011c01b002e00640114fdf8eaa39227eec40303913efe1e986971f7e22fa7abc37f1ead3f6e03584d30b4d3f663918a889faf1b3412389c49fab3e8c2d44fd397ca21ca433c32f065a25ac43386b89fa31d34118c2f10ee907460e882c3053a08c245ac73f11693f3e3788e0e9f9b03741964fcb847e0d2a432c5c515fd1ae6201840100d5156e06f806a84a70f8c019846906320a841298231846221940fe402f88521ae4347802e854b0f8c460896d12f6018c2358c89054a34ec0ab855a982311a460883189f931c2c1c687909f8f3f1c52d835f14ad3f1e1bb836515513f16534837715c13b963418ee50cf13f0e3828bde805f0f8c1a982ff0f7e25ec4bc8981111e22645f18811066e0ce464482a1063600d40ad852d005d3f060dd845301fa068267fc73919fe32927dfcbe3176d3ef6100832a8ed71c8c57f43f58cf61dac33e43f387ea0fcc0354fbb8dd227127dcc50716f50e9e19583a706613ede3918b029f6b29ec1ba8ad6990b1efc6008c849e530aa47944fb386b60c2410f8f209f631e144e84faf86a20cbc6e34fad9f5a2a0436d8b249f5b1b5c36e8a829e1b2cac36e8a8880bb01747864f1380ba3c4a206c05d0819273e02e89ce8033017400c401780ba005a00dc05d003526f602e89bc9a1b0174686462d80ba18b24dac05d1369013602e804c971b01745c6406b80ba01aa7d5c2a91e7d3ea637784588c470174311861f00d53e9e0b48f049f4b01741cb87e701c216ac0e0832f0b5214e4105806a80230e0407080109f0b1e5c3cd8b169e030ad410c4e1980ba006c70c4d9b8b8a2c221fcc05d07f1004602e8f05065e00445e8c2b502e2105248fc83710a122c602e801b1b3521d602e8d530819118e02e834b0da23c0436642a39f0a1a5a0f6c355044e1b6434281f70d46245c48f892116e621d45e88d0b0d820cdc19d81ed04be0c6418e854d030a0a8c2318159104e22c27d1c05d0c4a18a40354b9f873e2e7a259c5590966146a7d0c6f50d9902f60ca80bc9f3f059c0e34f9d8dd21b327cdc2d30ee93e6639c8a9e9c9f1c247274f978fea35727cac2e51e692196432885c9f2707143404f9190ee206a5d1c5eb0bca060c5d14f8f889611242944f8d85f212727c5c05d174e18b27c4c05d0ee61dc417c85770c5a26d43db4f8783761a02138c05d04e201327c2c10910e53e0e4bc8b709f0303e40434f7f837a19f27bec09b151d3dee15582fc98fb08ec63e4f79816604ca7bbc23904f13dd612386cc9ee710bc7b8c8c91edf25e43e24f6d8abe28f27b1cf630b453dae32887c1030a17027b4cc4f11a53d9e39c8cb29ecb2eec46287c10f7a1794166854919093d8e2e380cc9e070174382857918ca19e41d0839f009a3c0c28084af18f13d863918a9e9ebf2a3c1838a8c9ebb2b240fb8a7493d327a453940bd817a05127adca91151a29545478f5986ba107434b46af80ba005c35741b383662bb43008b0a9eaf08ec1a34bef97de258a7aac05d0032006c00b89489e6313ac795c4ff0a0214d426a4f0183362e3274dc04b04f9393e025827a9c930b7c4e54e3d8ba2295a6d1c5d114bd272e02e89ca83bf0c4c0ef407d862601f25c2c35d1709077e12881de82ff00ac0bf4d99807e3c0203ec7b900f9341e01e8e3c9a0326ec724494386ce250a656c68d195933a63a98e4e99b700fc6d14ca9870a3cc20eec29f03b931ae16b8e9a934b078c4d24c1989fe154c281491180ba006400b801b12212e6e02e8019002e006c4a749c598d6017400b801b00322712524c19d069d28f602e8c18939700644e54a39871e343a3fdc37d088e0d1a040c42f1b8501760408a3d00ba28e43fd8a491a02336a4dcc01d041226e25c9c3e316fb0d4c5be4a51803a0392526c9b91e56007478e4a418df22e82516c0c906ae0c6a321c643186d28a60708397065d28861c8832a943b10a45e547c78fe2385a051c7db1bb102060408a51143a1f1c0514a1d99d202043eb8a509433078c10a4a15842a0cc244ec41d19511f9e1cb80e11b2d1f1e0408a1d14a118e62358471057e0baa21bc01d03c226e21fbc2ff0675028e3cb8a4c8143111c63e409f8e9e319a04ec7430f7e0b246854081810233a2042c2ff1b31020e00f80e48103020451686390f8e28a460a87e71a0d02060408a411a0e020468f8a408103))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4455d8b33167a2dd4544445f959221cc56e42d985c2346a086c70505b213cc27a87a1021a14e431086170906169437787090fee41ac35c8f5308be023c3af903506593d4e29c904d0d723c9a3fbc45b0336064408f89d48907043416c861709e61e84311862109ea1c14170808d0fee115c5d39035090628944ea47f785a60b8422187f70eed2856048845e85b31e6c0868c7909e61e8416c819f142a006c3829020942b0b4c1708091033e197c337877685b3043420984ef09e631e416c87050f4217d43698021003e106c36a86ef0e12285439b875f011e116c22f903114221efc4bd880b0f122d2c1a8900f1ea5285601085650036066c20d90311422285422290590e4640f65798cc18b8a2c0a50aca110836115c78e83510f12255c4aa8be317761ec43df8d2d0e4640b216cc70505b21b4e57b8b070b8a2cf216cc10d0a720b8427782dd0da60b4c16c84b709e61e8420d86d50e121ddc50a90310bea41a481e87f703d2187403582b7198225b44b3880b17761e247ae87bf06ea40b43918a84821b1e94086508b87f20cc2844c5cd14dd421e1af8788999333243555085806a094a841cb3915762ccc67d8a889e4b2b2c7928a74a103008c2e2895097232ab45c88a7aa0ff008c2e18950a0fb37243c4507b959e2a8418083c0821b1bec086507981ae02fa83bc5cd14b141d618083cd078141ce3468dd30d5541c657c906f9612171459f506d81362b4a7aecae10d562b7a086c7a90219303e39c87c4821b1e6c08641459eba2a3a086d06d0f42303c08687f5028a117c17082d309e61dda7cccf991539090e55e835915490516086906d181e090c221906f0caa0512837d06d209e04326dac37d12d504363d08c0f021a117c6da8c0f08be024432f410da0da1e840868ba920a3409c4ea870911ea41444e84ba98fe22ea2836c705021a303c3d0845b1b6a106c22b863b05ba090c36a847b06a216a41a580b909860222824cfe5165d303e0478c0e9b6b024467085f3021a023482485a896b72ce45a7c7391665219e1cb832c821b1ea408645f1842e0ada23ec47d15720d4c571447d969e2d6a23dd0270f8225ec40587892061051600d80171b6a3d52086c14509e613bc209824308f61c142f8819720921e8422d845f0dde1c24086847d0aca1d8433c904d06fa219a23ec6af0ebe40d41a5447b828a104c2f987050f42067c22d845f09e6408451e86af1fde0d2c826847d08f5412605d9048a0d7409c04d9051151d11ee23d8682a0d31e6c3d09026828b1c1427782dd05c21b4c16984f3083605148309063209b1e84384904ca0c31b5425b87a10f361c24673505d95ee40ee2e28b0699cf40c46e490270f12255c4aa8919111a2eec3df902d20762f1e5688aa315ca258c54441458f42051422b8a1585a60b8427990631695051627782dd05c21b4c3cd87a105a602342098243083612dc36a844320d2019c0348415028a17cc82e837f19ce41820a2c145017a02ec5e38a14a0d31e6c3d0841309aa007c27987090eee1fdc82e8e8b0cf541763d0879b2062409c31d87c112f6202c829905b0d4a41562e28af6a0a7219457746a58e46416c2e28af2882b019c034841484871ea4121429395ba0f8c54d42438526303c00c82d9147a090c35281e6981f067c0cb90550be5090e3d28705181e023416e82d903ce00741498ce120a6090c3d084b70daa16a43cd81e90c76345c20d903120ba1f044bd891b197e1a8c5648b25164e2bfc65685cd0b66299442c80e106022a6a82ec41b20ba2cb2829d0530be5090e17084ef0485303e3d48c0ea0cf2c142e38a6aa0cb3f1c3c4505995022c945938ab30d56415e6648cfaa07b40c468b90590d46245c48e8bbb1242257481e87c120b6415c2db8af3195a2bc282dca7b124a2b5a81eca8b124a2b9a607c293181e1a9481e90558f4a3382607c29309de008425b84d508264154033903d00d200740a285f30f4a1e8400c82e108361e6c82d845720ca1c2c10d8c0f0fe6197a832c019048607a436a90619a2e40c48309058a0c71fd43bb50618c761a8c48b8bbb0f82417e6cd8af8a0b70b84121863b03d2106c36a844320b6086c3858d170f36416482ed05d0d45416e3cd81e904021c1482d505d8f36245c5dd87c1204d416e68b863b0daa41643518917123a2eec4ae87c115162b9c4928b3ea0b32bbc57f90578b8a40c281ed03d20ab067c0cb85f2a07b006451e82d903cd0a4e3d4903d0f4213d426884cd0f4a023c048845f0526116a829d0490b51414603e8ad10ab72b243918acc8527024404785a92096156c32a82930e0a41322adc5a920961c148284293803a08dc1c2834b052607fc2ad8100a0a31c24826904f8fea39da826c79b2062026c56185c9158d412e82180e3040a01aa824c16102890a4e0f3829304e530e61808c38a08f1a3435f504595e61a3457850438d7241061be832aa07b1bec81e503f96822ce467f8b32a07b1c1481e5019a0322bba81ec7a9011e104c00e802109aa019c0a290210be540ee68b90398d461c8c54f81f7150940de6e38788a06b11f423c8776a0670e4c7825031966e40be594872316793b167628b36a05b2c9c39c8b24a0572c1c814c5c91641409e5088b409f7b0e647de41ed85fe07b2812cb41160e1904590501ba0362bfa811cb1b0c822c0268bcd17164e) (ReplayFast.packedGroup 6 0x171455540118f361c140088b4b0daa4334008810d0bea41a43848fd309e6441a7e9c7a90f4a3f4c8185107a01e346a882cae307c62a82695cd2b1d2543363d484c52199334e2718cd29fa73f4c36947638ec61a02881cb3f159e430c5714fd3a18a3f4c71d46778cee1262880ca9f19122b8286fc5c515e100463d484c3002143667458b18a1af37c46d150698bde0436382810ca07f406c745c72316391a9686c8b1c8acb0bcc24c44f58f7a1ce4879410da1be0434880447b8e46406a086d0df003e12c40868e8b07e9093639190ac821b1e6c86f910121be1ea43d087a5098a18ec00f810d0daa195432b801b09ea13cc26186ef0e12159483490d7206211ec85c824d06a225ec1a3880b043a1a9481f45658cae195431d87f505e634e43bb81c51c9204041a78564a203130c5a550b9a1721ef287fca9303ee29e287ecab908522b8a87dcadd18962aca7b0cf61154543e60fb8a8696b32d6487bc35f06c629da87ac723203115562aa85630eed43ce5708c4b156d43c62e28af8a1df3d8454d50ed95061ce4542509f8eae1f7c84f4b7f96fe01aa875c5d314dd43a655b842915c1439e6e48d08a1cb0dbc61ec6a3123a30f2851d0a31511438e3fa8678a1c32b7c2148ab4a1bf1ea4008505995662b742149058a1bb0fc48194daf9b5e10a486dcadd0e462b8286cc60915e5434659e8a8916662b9439c90d0a1af2ca45408add205a43427b3cb0114f62b5c5818f671559435657890d38b8a2c02868c3751a11433e1238346a0d31e9483440118e0a0042866c6ff00210cfe665833ea1972c84864cb070b9629b2863cb2515062b7c4b18a9c9ed33da443950c390e6313c6784fd39fa6430a862d0bf1581430e3c483751dd534a61138d288fef1ec43fb8a8f19122afa84ec7f7213a2a3a860c0fd0d5d42fe2e28ac280231bec00850bd81de372a725cacd16722c745708a851c9629a208bc347022e0d3a85dc15708e142e63e090a70e7242ca71dce3b15ad42de04d8ac69d273a4c56950b58fea3dfa859cacb08462b7a858c429157d407680e8b3ea11f19cc24c448f891e33c48478ac6a15f2a941b58ae6a1570dfc19550a58566105a72ece5d16e135860c081349a37346c7c98d6085130f141e082c5051142761f18abea1371d243e84b9195862ab456b841d172107ee7f381faa127424c5555099860e2ae25c4cb890f1102e605c8042a127107456a5065a00a418654a90518b9a2952802c35906e2295a7afc1ff04e53c968028ab09d6f07fc0f34d198286021a4bbc20b065511ee23d90308edb157467040118f4a00423b0cabf08522a9a277c1bd1a7113561ec83c4891f2b9c56b8cab15b5120e68c8f5e882b2c0c58e90a7183d00463cd8010852b10bc55540118f42043436a80110c760a5484e865709ea13cc3778709082a40c4126d0270eda13bc1268351144a0714241876120a51056818909d0cae1954813863b082a133424787f51a72070c0358eb7174d123e23d83511b9225dc47a81010691105684e86570caa409c31d84d500d2123c20a8b4f838a34e220ac069082a11ec1a88dc9068e2914195448f969e1fd469c848f0eee3ade39b8e490f7a0d1c4bd83511d6d123e24782f319a71abc1a44b4f88f60d446e48cd3149911ee23d8789214e3ebc4aa8bbb0e462d3c3de4ce78ea60bcc831476da06213bc6d888f51b8d0a563d080110e120a523b0cdaf0e460d8c5424565a04e0936818824d1b621e2214ac5ef13aa41ac47a8b4a849b25545dd824d052a1f02277c47b052a2b442178aba852b36bc217855a802300443d082950a7231e484e870920d61ae4849429580221e8414a87f5082713cc33c4295a0a22d2a126cad116662ce455d873916e100463d0810d0022427425b86d520d23c9427784f30dde1c2433d867909061d843b6824d1f3e339c85387231f5d093626a841300d217cc7458565031a007400b824d052a0b8a792c6d5096e41a427986ef0e1219ec68b90311e4a3e7c6738dc9214e1e244ab89191f5e1a8c39190ab02893ebe564842315b93e7e2d480db11ea3a2c84d8f9e9e4b1c2437786d520d2135420980670be602f40c6834f0692071c10e835107021e24830895d214e249c6528a831596077c54e40118f4212dc36a906900221bbc3849031090641ac79290650bea3ebc63c506591ea4262792cdb120ca25744aa892717762dcc7928a0d1a56408c5c88c1f0d562c72008c7090f4241a408686ef20d6429429c8c7900222752856cad12157108c57250a5a14a23d44ea50a98e7233c2853cacd08462b82852c4d50826019c2f980bd069e0d2410e835121322cac5998b3d16721ce45dc50a383ee2a8a850c62118f1427e1798776a13b185c63c4faf8b4a3eba241cad1167a2a2455d8ae506c610742414faf9a2e34b44b6891b10162d3439186a3166e2a140f48faf0d65426e0478ce0a133426439190531651426659b8af30b9e2c72696c45f0f621c8c6964f5b9eb62a62086c7a90219425e57985d314d14256559835915353a1e7438afea12740cc4ea509183361aba847ccab158542365678cbd1541419e5458aa5175e29ba826c61d00d540d65798af90d562bc250ac08f1429408656180ef14b1043637d810c9f27174c2e28a5e9ea71f847c94d1ba0ce2bd25bac381065d04363d2810c8fef0f641e98a908907)) (q (ReplayFast.packedGroup 6 0x26c8b78da2a30f0e6c68751858706343a8c1c3a31a1d1a5e8498aab15aa29741ae8aed15d22b545558a5d0d2e460644a8c9a9e071fcc78147d98fb21e2a70bc7f31c2d45fe1e9830122e1326e183835d193545f6561917b8b8e29627f2c79f1fc945e63f7915b0f15226e342889711362264464892712f616142c38fd9184e35145b7517786a60d5c52d5175860e3bfc694517390b20a928b8c3690192321e64382a481cf1e9474540bb81760584073516f87461e428b6c5370ef502be56e8ac915362cb45778b1914ca108c057516b86aa0db452b495392a62f2a5f7c30117dd45a65688af716822c845368ae5154642b4057516795f22c242e38a6ea2cb092c73e516384121ab28b0c2b105660cc28a1c0172285457e665833ca2bb0784022515b8e0a046214ac29515813e667cc8aa4a2b340b4596515795e61ce457c4fe5965e3f94599515585620ad424c515386aa2a828a8c8a9078114762ae851ca157082c855514f838219ea66fccdf1a1545360c8819b0249452e17a849282331e8408c5147a28e2cc28a4c75708921f428a3cd29157145161b7898ca287006400d89088d4b1a9459c4455811e02443aa84550fa1450669690190e461a9289fc39d0935301e09a8c0705d544f64398ac2a27705e40da4caf995e1aaa89cca670b9a2c02705cde91c1544de42c857b160909ce15a82b304e544d654991338b8a2a527facadf06d62a7211ac2351fe944c61b58a54a25f059c0b4832c993f02b40674a11993e322208cc79b02322d0437d87a5142144b626d884ca257106c7b851298602215a883c4070f6d251e00d89469cb324644468e59119125d620d8423085e2b8c4ba8ab8a2030f341b58468a1d32b0c1808a94a1cf2b1c1808a9892eb26d41c28974a1a3055c31c41198e120462866ca8f11a62a42841c1f1051131863978c60a0730e740e2849c9abf05bc03548e182f619aa08cc79b023106a647081a88233046437d8b29167a1e946af503792da0a9412ac42b04a93f663a084dd0d79159e227844d1c3106a65b58567035219aa7cfc097013211ba458c017116133162ba853a98c338dc70148df91be159a616ca2b1433171451742bf9d1a1efc15f82c904bd27064e0867e91ab18341f387b082331e9408c48b9844a1d0c68545bd8ba629b226fc9611022255c5f183e71e961ec2253c03f007a1b02233c5d314a910e62e28aee849b0fac66241198232093481e801116ba29a488385d516390ee61568a1884ab3d24233424d8df6093459287230f362cca126c1190df61b54630824d0f363f62126cd17049a1e6c68b83b906f21ce43de8cff12f6095448d87230d4629b425b8b5d20b90ee61bc872314da417488a9024849b1e6c12643118f3a288a126c78912aa2eec355895d124e32b44ab8919185a1ce45dc8221044e08946848313049a118477c81890a9624bc1138225007a01fc41588b911aa10e425383b9119109362ec8ef90312152c497803d19b620ac46a84a7119209343928310894f152c2de84a709bd0ee618783b91a0e12945c54ef98e46292a126c3af04990c4646c88790621318637d8a810e72046436a905318c20de4532801116b93186684863b203615e430b867b1f3e169a5ffc7f50a1f07145eb44a1831a057c0e341198f360462188c3110016143c38f87271df1076677c871e82331bec36a811908c207645058a4b16662cac59c8a8916b62a8c1b787891a122ee44ae8955044a089c4938bbb094232b20ecc11908c21bec36a81d9164e2a7c542836f0f12255c446898d0f522b322d0c6171ced07667f281d9066a345c3918739147627ec5408a9b06de1e24684895d12aa249c5dd8cad0e761286355854b0312077c45b447ba07a1c8c82941d99fca40dc4ae89271a2e1ce43918a81199e2aca08cc6fb1a2e1b542ec90cd20fa255c4ae8919125e249c08c8a4b16662cac59c90ad15ca43445ad8ca5195a428c1d7842b0e4e152c66d86a30e4a21e446c84a11df2143c5c541198daa1bec83e8957111a2f8c48c8dc91a2e076408c8b2715c22a7c542910120720f8c0fb85f5096e2ffc19041198daa1bec841907d12aa2eec4ae892712ae2f8c866841b1fca1ce465290e7043a18ec3d48d2d091e17d408c41d98daa1bec6e4907d12ae24645f1888d0b423f9439c90e708f61bec36a907d12ae2f8c6e48919111a16848668d170cc607622d0cd17164e2b8454f8a8515e6440481c83e303ee168419041d99fca41f44ae892712ae176439c8ca5195a439c164854b031220c463085bd119207643918a3b15360c146cc5083a0fa257449390cd20b243a43919082a24f3fbc1a4512586ea0ddc529512395961ce45665121958233c456a511f81f6010a418ca2f13de20c288ec5c51581446e34786bc96c722345b18b96a2330f6418083be9e0f1a44783511786de0de452a490b844a242a88ac61711e943f687e8b3ea2271d543bb456b8ad61dda888c44f089a0062887c22719f60bfc5c38f20a21b19e4246867aa2170e4c7e64e19802e3862826c6192099159621e8564a213209c44082eca20f185c2d3482583d60c0c1108824a19b372483e895510162eec86643f5974e01aa08cc347069e0eb408c83f4a19b3d743df8f9920d21aac51f89ff13760a9459950699486280c4df82a51671106615a84189fa73334626410d955a) (q (ReplayFast.packedGroup 6 0x19743d0865e85df0e7406e81bf837e365a127c4e509f503ee38480fa822b15f42bd8afa81f74a241ce804b01f6023c07e81b923221f9c08a80211e61045607d839d0372365c025928901ba023c77d80fd236e082c03585730fce300c5a540fba5120e7402581151b2e0ccc0e281bf1806093c35784e50aa64a1c281801d01f646dc1058b7e849f0ccc944839d00960bbc74d827b040208ec2754115a5120e7402580d301ba045494280b9049e13fc27286af020a0bbc8ec424f8172130435c806b05ea093a944c39d00961bdc1a292890d5e13a4199850101a6155c6108104a5131bdc1ce804b1eee03e40cd81b9010e365c27380dd0a0213fc29a86b9229601aa1a2c23d05de09ea127d28904f6124c1a2824ea513024404682ef04f628f42494333873a012c6cb850109fe06fc29a86b9066601aa275c24f01220234275528780864a160829283840208dc13c44eb89d6007c082411d81f206e408e500789ce401a709cd4f047e118a20fc2e7083e384a940c81f1ca23b6a93fc5570ac61a0293ec4d113c149ee9008774a4f315f458b5275a4ea49de6d08de2a4eb0e8c8b352738b9629ba627ca0d189e1fda47cc3e30852322415288f912e52e161b48429170a288644c82a482f7083c510417982f605e419c435d86ba29aa938cbd5143549be09a82889b6f400c56e414b82ee052c6db526d8e521cac40f492d8036005c00c892ca4d729dc1bc8a5aa4d31c5c1df52678ae21d543b8526598ae0cda89fc1b9227d498e4478b7c9c23384406652618dca1b2a92fc2390c89463e8c78b1aa4bb04d40e983c4a1371f7c84d41e583ca092292dce9b03c2093a92cc1350789495e1568290a00308fc800522981fa48a292acacd083a2ada929c5c513dd49465788ad515562bbc36b9086a373012c8dc4b5786be2d5a1e7c3cf16f1493e37391f0a49b18243fb469795821a5c57b524b879a224a924d20d1b452dbe2c3878106be2dbc80a42e385ca0b8a923cfad0f110ade17b82b6a48b15bc3b852438096047a920d23b0d9d48fe11e923d809609da91dc4ed0ee948e61c5804b23b548de4ab907c9d4f286c7538a16a46b012c77d5233965630a4599523188fa2d44550522f873a35d25e4cbc90f1112d659c86871655123627384b4890f121c2468a24859f0b3c4d2522d993a23226b0cd61078948ae3c083c0a4530e041a44b6f884e2dba913c5cd14d9489617b820b04f9488e67085a6a14b125c852849aa443081c354426985ea124c13482b6978f22345f18d2d178e2caa90fc2f70ee948761f18b88a437139c27c52198fae375a2f8c2970be12d761cd8b5d00221e4290bcac32303172c52c4f59a3023d62909c48312da25cc447881124263d6a90ac339112a3fc2863d0c71595484e1f18318a42308fc1c6920f88c6353a906c39b12c9482e17e8774a413091c36752079132325263fcc7f0031336666c87bca40b2b942148abaa407157c2b186caa4030b5416886cca3ff0b5c16d86cca3fb385c3f985010f2601328fdc6c90ee947e68f88a3d171a1b32022c045008e1b428fbcd5300d547d65168a62a3e72a6c17f8ab2a3e31b4472486caa3df15742ac86caa3db1fbc6974de38f52378a8d5c7f30f26385c8d54dd385fe374a171c27f05c547ae1688772a21f14a44588b9b003624444a6910f125947a64458b7c945b0bfc51651e7857a11aa8f2c2f30ee5455e8ab8af0a3c71c8c8f0c9bf1406290c5bd51df936e27ec51d8b7aa3bb093c13d51db85e2476611d827aa3af332c506518f958e463c56d50f58ef61dc416a82fc8d4b1ec487a86a4a3ab29a43918a6489eb13d48e9d0e10f8142c619c8dcb2161474656a8a5d06ba2aaa380c38d0e0133266648cac992b0d4c64a51cf895e1a9a226c44d089e272c1a551cd808601141a54b5596aa1ec28e5c3a11a1d472606980f9017d471e1fc8f13065a084406e806aa38b1ab400886a8a3771ea48dd51c394722af288dc4db223535ce1c68d72805f0bfc1a9802f22e5470617f8858a37f204423751bd8e1645ba8b9c2ff08520d4c8b951bb9bc62d2a6eac3071ba946e61078c5d236f09f413c82d1049d46d68d38da2a3670e646b951b19eb2297a8d7c3831bc946b63fa82f30e9a1dca6aac2f31aa91e4e1cf8792805f00bc790517b9e8e45ea8d5c04d1df546a64bc88d2a34f0e846324df586a62df418d81f11be9469617a820d1d35468e267806a9b3f15e46cf51a19036207c3fc8861018a0c6c18f836703f945c61f19170903b1cfc40e519f8cc601f243ac6fb10e92fa61fd8be8a02b0ce407980f1202933562a78cd4891f1ee4247402f807a00ba69dc0991a75254e1a9895283bf1ee40ef510981324422887c367221d3e2e3fa8f8aa31b1b5c04e48b98db222e239dc68d0e753e263fa8f88904b1a4441244d5860213527e0c65b1f8134ae1d78d2aa29311848c651078fd6441a63ec7df229131b62218c7c88fb0c4c23e49a986fa31b2258c4b113513a6e1ce8e9aa33b025c04c8470a3370bac236519981520a228cbc2110d5146562e58a54a32745f45604d7f863644a4445410990e604246bf519198ba083c13e827905de093a8c7cab11a5229fa8bcc7f30f2932762c38c9c9bc745e46f1517f884645fa8c6d17706ba29528c5c2b10ef546264a589789bc7456c6f18c471b45378e6f187a122b6) (ReplayFast.packedGroup 6 0x3864489804700822e6c357839b074614a44588045128e190438284ff096e13444848bfb1fa623fc00d8019002e22ec01b894903da347c4884045929a23fc3578e1912260e6c29482ff074622c41a88b9b0852005c00c801b008a22ec04980370fde3054488910f044e0cdc44c82a50f322522357cb9b129a386448988ff12a2011400d8019002e01043578965024a048c0708fbd02ce25240e591ed0f32443a70cc0170032006c47f8023008e01042e58e189f7b254400d8019002e22ec0208093006e1abc09180e1018214a4798c42906a60bfc248495191fe006400d8017008e01044a880230b8638664a38b8f8e0a3bf24ecc0df0382047a48ec57313f923fe70c80190036005c8408e191e6223fc70c801b0032005c4ec80190036005c0238041123a13ee2bc84fa923b247448985cd00452476488891d096e011400c801b002e010435785f50c4e16943848f55023e048c45881c506a22e6c37d89090f122f9c4ab83cb07c624642948b8f1dbd247625b801b0032005c47a85290df61c2448488b106de07dc76f891d12ba402a47fce190032006c00b8047008214042bc89d8808b006400d8017008e010436a8045122223fc7de8e1891ff006400d8017008e010436a9079008a244448486d911fe14042bc8947004646f42e58912a0f3006400d8017008e1b5402085010af2251c27f84d120fd011636a801b002e0064022500b8f121b5400c801b002e011c0208fbd8dae450c27f850109a215e44a885cf128d3cc600c801b002e011c02089d90af21bbc2804dfd8b0a1a4c46445358a6a14e433f4d6b8c4a35aa07cc0d501f2047a66bcaf90c122d02212cefb011e36fc33c868102d6071a0fdc81b19ae109417f8309067a088c0fd4be797ce1e22697ca330f42293a084c6410c7a2af43d08aae81cf27e437680e702122f7c591410981ce04246918b088213039c4b2839b0dda172c5ef8a6e81cf25941cd832502061bb45d080e7021234bc6fe410987360d4431f864115ae2bec52f81091e331ea45614d2f81ce25941c1839b1a5e295c749c5cb155934be3dc89650706039c1cd83510dda2e843918f1912f6226474987470d9a087479887611a5d3cc64b2839b1e613ede03286349e631e9c7494f19941a1e9c8794e939606172c53443cf87a20f3a5c0c2e5170233c2745c7110bc939e67d486ae9b5b2b6c5588a6319362b1a192c6ed186a0c926accdad16812f1657e8b070bf62bea192c6ed178a1bb45ef85f51a620c944b2839b01ce43240738965073617ec6bb85f51a62039c4b2839b0dda2e844fc832502061e943d48dfd0ec2409c7db86411ab137f653285cb15fd35de57d85cb14c1039e376810301cd35663e089810e4620447254c97895e3c62192c6ed1742325c3f18d5908160c9420690f50a6a16b26acc7e30f6d352e3438ae09a6327e4924451b9132499208ac51b022a2ba23b0ce931a561d82697cdc320420cf2654cb0d162a31de3918b1093cb279457d46978aee43d228ecaaf08522b62081c103041239aa081c6ed020614748e78dfc8a3b34bc081451b822a356222ccae50c022b5216ecd2b1b85040e37681030f150a8e9008c7682c7461c6d141038fde1f5c3f186ed008a46cc8cb8ba1020602340b18067026e352c8e480eb0336067407f82490d9a1cdc3a3851d05222d7c6bb86970f5632a44b28c7b06a217d473c82a3091e25ec44c8dcb1bc1058e376919723ed040e3768045232e058c16e810323ed0b7636684590ea6005a0b1d2610ea2493a081c6ed008a035c03387d70fc646cc364816307060e6c1248103012247fc05f813d027e146c39087aa82c71b2406b86ed065a058c05f9187138a040c16e90ce85472d045738d31164629bc74982a29cf32ac45548abd1576295c0848aa69aef0fec1e44d4b826e41e2697c6ed0d4e1d4c5ea84af0da230d41244ca98f161fbc68f8b210f220e6c6978ca9163134be35384d11b45039e3c587ef1a3e1e441ca8adb186a2f7c1cd835116422c646548ab114c62bf40778b2308521b3410e833d113225ec6258dc51632039c5904ca98e8e3a2a5c6c2ff1719028611d80a0992347fc0f24c878f62149c0a78faa98df312c214920712f52efe558863f155d2e361e68e791921272e24189ca96ff352c3b087be939725dc8588a8d14ae2aa45df8aa692ef2a6456d8ab1085232523c6c97700d51c2e108806a8cbf041c8b3465d8fe230222fbc1b3162a2c842fb8af689d73a44181873109831a54464449187c6321a243c6f50f190d1626685ae86671bd490842ef833a0cca134c44517190476025839d068a0bec8058e9b139606e408e82ad056a4534134411d809603ec17d839d20163a6c11c82ef00d6086408e915d098a33ba08ec39d01a20472177c0690aea086426791fb09f908d61ce804b24b609ea07dc0fb073a012c0918c6f05de03842438235092208d424380fb245e06e4025839d0246038437b9003068a006c79544919aee3bec27f8535244a01aa11ac0fb00960e7409180e118de35dc07d922f00960e7409180d305de121c0dc8235008e139c00d8ca91df646dc105857500d5121e24382ef00961bdc27485010ad201ac10582f51d35121e04880fb245e06e41ce804b09821c2c7e48d2f090e12447de91dc898303ec025839d024603846378b4a846b080411a80188667)))) (q (q (ReplayFast.packedGroup 6 0x31ec03545ef8dea02bc0e6878b0f3636841cf8767071a3f6c865873706a23c442f7848f8f42169c2d484f101821ea413b81e91eb6123c8134f5b890625ec4c0888f10220c747ad44158dea2e620e6c0af1b420e341cf86f51fb610548a080170d9a1b2c11c826b09ce021c0a181cd0c2e195c88141cda476068604381430f42169c2d589e1017207343d485ef08ae06828a0c4e90d9e09bc7d0c56f0a01105611e8fa0815f02bc1d19276815f2e7c3cd925f0f1e378c3d087a913f202bc8b4914112ce2eec3918414a4bf3c446f1478f8f4249d224ec49d092a06443c7517782da0ad4194840e91f30bfc1b388f88e3710bc38d4e8995aa3a2456d5149a29245dc548524d95ca2b549268ada9f73142c7dc485b8602216a92dc79714dd493e31589b49a6734cc00b5249961e15f4578522f94fa15f453c47e38e0a1f8a14ac29515f1483e047808d0ebd47ee56c8423158947de4458968a3d70ff454a51dd817e021a752cea5153503fe2258498808703fc02151d9a4f22be2607c42f181d1f8e3f1878a9e470b7c8f5445f95ba2b247d7845f07a63c8a8e7c1c50fea1272526c6fb1aa51da62238347239e44bc3e88fe30eaa392412581bd03c2126c8218a4d0ed2189433f51cf98fa4034339909ea39b0bcc224849a9f1b2f8c46387b10bce0f2c09483c889171dd42458770950b2a143918a809b7336e45388dc906a2371c1b887f514a607148068b4f1dd63e8c17c849b088a005c2b885550d01101e31684071f194036179900ca39307143f58393080a127417c862d22b946de1e3910f0bd5464644489349b9f2a546e786410f422a92776c0dd1dd93a7674e85e489931324035516785620bf28b2c0dd22c93fae3f4862d1fd643d28b2c38106591cd649e873481af035c043515d880a0112897c659225d02ee05d832ca2871c2c195512f8cb6005a887c8891159440e2d38ce10be543de2af90f3833a005a858c23f0de2483a7f9c38b1fe5420641384b1910218e2167c7710ee615c425882cf0e411d3634181930cf11d2e3a5874d002d41fe210831d004a0c8418283e11e1541e60c8818f069d402e1838eff1b85374e6e98c4a9fd3067c00b445b811e024422d44ab94de12ac5914fdb8746368206cc0d9010d3f4e59a8ae7157a2a2c6948ad29f7b0e0c78e808d0336459275bd12f039138fe3a184310f7d38665588a05158d38563d284b30e4136de3478e3e9aa3112c2248016812707fc0498eb69a97139c26184f89a57440c59e4d1f9f463f6a674c18f0cf531a667c8d1a81c7038c31485a897f7480c8f84a25833a28925cdc43f002d25467f78fe08f1b0e446d986b90f19225644a8dda8a5f1d1c03487750a5e254244ac579167e2e6c44a86f1197122563fa889492a31e9c4a88720912b1d1c37886cd05ca253c55e8ae706be087444a4bf78976005a5cdc6f10e8e2e1e2bc8770912b2b9c55e87990f4e2d045698dbd112a0b725c2c6f11ab92d461f9843f093125466358e2c929f08fc3788e2c8d6b2bd43008b128c6b1d4c3a880168b7f13a46a845b5967a336459f45b18b4e16a426680e300d503e607c8ad68a372b7c36d8a7681f318d4554851b15b21e843d48ae7157e0c1c07c85b50b62475c858458b97762dcc50285bf1b9503e6554851b15b21ea455f83070f421d843d28ae115ce03e4839858b1191146e07c8aa90b06146c57387a30f3e2afc57083071192252c2c5c68715be2b7467c8e3a8a37160c07c88c71552289c4f389a30c8e146c1d787a715c21ad44bd83fd1a8a26b4166873d1056162c184830b100214346e646b58c6a2aa440585cd0b8a1e2452d8ad50daa172456d8b5f15ba1acc3438a7711923e9417f8a908a37191c3dc85830c6a2aa455f8a0d1baa25ec44c880b05ba17143c486b515aa1b5456f851b19f21d1c6a58adc81f318d44ab85c515aa25e43c486d50b9a172452d8adb16be2b7435986d714ee2b7c6748d9f0096139c2748017037603e44a7925f04722b9c366873716fe26b43d48ad8929b012c02349498df6465c87a424983c209224a3c6ef18d118d631a8b511f8e38ec55490f71452082c4a6463595b2251c5738aa921ee2d4431a8ae50f3a1d843ce8abf060e1e645708949101e2b5a31acaa91f8e2d4487b87ad06a238ec7d28634929b188c47a49479f8e2d4455490f70f2e251c57249498d1a1a1c6db8ade8c6b3c1407088f50b5614e40b88634928f1e7c5708947145238ea4a3c20f1fd124e667d8b870d5d244e57387a115b1146e55f8ae70efe28346958aa90a3625ea488c03b007a0fdc4ef42cd8f7a0b343e0490b873a2fda484c70316bd23fe1ca91788ceb1bfc68784d1182e0174281867516a522ee229801691632b6470a8a7c81170e0c1964089a4e62c8a043c08b0112021c00b48158b062b5a1dcc3b906550fbe18e831902b20aa41f746af86c6089c040454b986e1d042a586c281e325545b9822706c6257449386db0d7e1dfc19d8337030a1a3c3618df9101a03bc0788d990ff2205448545298a4e17aa0f6c36b0549024e1558276808f15e43848500808b1fb43db404185f61c246ab403785f61fd4606402385fe2e1200dc2ff0033215c4b38c88802f006c00c801711fe38644898023071e4732011c8ff006e008c7e18938806f386448991a711fd008e00b8019003623fc4a88023129a) (q (ReplayFast.packedGroup 6 0x40c467f8777185608741a384731e0a415267fc5630a1e40aa615c56f1672322c3b88119166632a43238cfe85df0d446098e711d8e40c42238c2b09c60d1c17780910eaa344c81542ef9c923d543e891cd213e19cc1774ec78fe237c2738c3511d8e2a247388ae49d8f0d445428ec71ce22b72763ca8506a21c8c5708e7186ea37866f290309827304c54291d506e6436c6f08ffd182647545428379175240c2609cde11ffa2a24536836d06e60de45518ae520621fc46094de19bc22a241b08a6c9bc32a141b091d49b071fd435c8497092a070c17c806a9a2744bc3e84c8b8dde4912627c7e1191503fe0de80fe986f403c605d09f225d302617b8c0a80c330dc3a0806096f7118c1a34b7786b20bfc0c34b61885207b247fcbbd07f9226e326842d0f811f960e287f512151d96763862c8b670f8c71845a19d8e3e8a192c38922f1051671186d080470514011899f1446278c37687e315a21f9455f832502060e545478bdf0b422b4c52c9289230623e453a43258fc62b44011832501ce2a3a192c7e5004616cc52c928915922afc3f18ad1028a1d9419245b3804627e42d0cac70b42174456045a18b6616823f2cd13004516ce0118b4300463f6c53a85b3151e0514553848306aa360c55f87e315a21d9484e8ac90b7737ec36845b3804648342d0c02313f2485a213c427034a11ba0cdc19b003905160a289f900450c967ed8a74828b16845538ac70fc62b442fd8ac50f422b4c0a28ac100460c9454786ed0bea267c51189e30f1616a43f880c11e622afa2d0c0230dda2b0c5638791071e46020a2cde100460514906917c828b008c3768ac70046051455f83ab8fe630520a2c7e515a22b0c8bd8601158a1e845698461151e008c4cf8a2313c62a9c3b0848306a628842f79171043a07a452c86cd0e6e1efc6668a7507462d82011c023028a378c5628ac10fc649cc5688601075628e47e191a715a6461c62743ab94b2051494543958df22e620a2ce0700473f0c0a28aa715861f8c5688ad3133e288c4f183ab158e1fbc1ca8707173e47b43ca8abf14b20e640118a8e872b2b2453a814515860e544bd83ab158e1fbc8c9814515862b4c5648acb0b661d8450683fd0b4116ce3f787050f2a0d442bc8aa7044e1b64561899f1446469c8fe88ff2042135c547848311360fda1cacacb154e089c36c8685197e309c2db85bb0b66457c42c8c65072a120a1d5c145154e2b0c5648acb15a619041d58a750db2089c5bb8cbf184e172c2dd8a59234e457a5bbcad3028a2b0c320897b0cba28321d5cac3237a46020a2c65d250e2b0c5698acb18121fbc56386410fc62b4456486d90e5e051456291af16ed0516565919315a62b0c60487ef158e1f8c568814522b630d20a2cabf15921cbc36c8251133e288c4f18a8f028a42741b3872d16f6223c73883ab06412dee320896d12f636344a08d43059a2dea943cfc914e92dde1288ad1158e17ec55f8ac91446278c5478145213a1fdc1b386d112da259c3968781060a0c0c4478e71118a2ddc190515f95962a9c1138ad3157e1d84506835b22bd485e90b8ac6a3274a1c8c9528b9582171c561528795864a1c944cdeb154d4a1e5658ac91582378c5628fc315a6191c8d38abf0afa1a146e98a8f0736170c3828ac70fde1e5272cc1f11cb23a42942c1c5070e126a93cc7091a4149de37d8770a4eb08fc1a7454f8a9e0b0441352738e0a2b0c5ef864715a53f7617d87df088e30ac9398c41031e3f72939c447070a125292fcf490e52206c12a88b50f7d1686562863b0b4112c60ab84b0a4771d0c90a521b8e5a46345bd4d43885a350a90ac42b0f7d484e18280c5063939663be87811cb13af675e9118891b13142465205808604dc8ee51f98b523a5406a4b7780522dda66ace7319a928861a98a2096df16145b74f0785fe485264bc77f1e0d2e362c78da292eb0d4c5c649398f0a077a16ec33505b9051e0108c9682831f8c4ba40db8db624e2043c0db010d04f609e8086826f04dc04341018282021a068c0d1010d035606a808681a7034c04340a5814a021a00fc01f028d007600e8100820b007408251e988a628f28b4ca7d0c0229e28a4c45915b145062e98a66a213068c33d4c5b81be18a462d4b6780962d9a881d205168103960728a8ca0272b642be8ad49f7f10747df49f593ea296c53b836115513d6e10481e69e232bdc5758ac114ba2b547df8aec9d2f404c5784e478836125a09fc13f010d36ee62e80d706593686262921a9b2b03845ba4cdd9b7625ea63dc2ff0d0a0d5436c8e468a971b64113886f112e248c4bc825f030e22e42a591088ecb0d6c3b24a2194422f2a3b6c35b05fe1db25bbc5e70bca05342518b76986316e43e049cb80f201ec3a2476d83ee17ba3b3c2ff03ee215c8f4476587c60bfc66e46d198620c622f7c2a507c63652247c19f23f110560708f0e84df2c6c74b8b22839b1fc46ae41a194c60d5c55841438c6a1b3a084d14914ae2a341b48aa881cb2a442148aa4817f2ac40848aac815f073437a878b1b421d94057826f0d921402057c6f5015e07343c5879b0f4236841cf84150eca352c3b38635071a3f6c865873706a23c4436885ef0f52039404381a1028613c424782770bea16940f487f7017e25b44b9921301d6226440889cb15cd039600e80e50eda133427880930c46) (ReplayFast.packedGroup 6 0xd7c6d7807509be421c36a857912a647547fd85c51ae205e439b877505ca3cd446088bd11322eec62583fd0b7232a464a911521dd05e61f387bf146226040ab88c280eb12a40a18daf21b61eb47fe807512f626044058811210e1b540bc895300f2113486c8579184a12a486d87ad02863ff41af8f9f07123ca45bc885123aa06d42378ff105ca0b9c8778775150a0e5c6cf86c91c9d05e636581750c6a01ec03984a921b6050c6d787ad1ffa0d7c03a898110223e7c4bd880b210e1b544bc88c71132113486c85790eea0b94213846f1b7a11a40be814b02f2156c3d787810bce26163d48ca88d97309425490db028636bc3d68ffd06be01d44c088111f3e0e247948b791106214440d897b101625e44638899089a436460980771ff617142e6864f1ae247540da846f08d63fc417587af21de1acc7d99115164e32746548fb90bc916fe175846e80eb12a40a18daf0712300403a806d00de304a03ac4a9028636bc86d8c01071201d46098d431ff501d625481431b5e1efc86d87ad1ffa113486c8c2500ea0b2c51090ef1ff617142e683fd1ae2475488a8ca88953114c3778e4908f5117e32d8c4888a74364226c5c91ff51046027860717ce053c2f485e709521524388851114063a7a1c4c72d0e522c9a1a0c6f1047e1b3a0a1c14305571d442df41439bea3fec4c286ef0286139c36591f10e9e0aac7f7834121b2026c011844f06920e3c2e591d486832e3c8bc804c85571eb47fd90310b9243643778ffb0af2352c63241438dde0aac0a186352412005a0a1c985028601348ea8ffb0f5a0d048778389207e2e3c011808521b10e263778df51ff61eb422783490f521e8c3658ca9204e1cdc32385cd20622e3c1c490d921b617ec1f18cd886831eb47f790310286091e4a991d482871bbc65a89850286034c1c0896a828737d40a186ef196a3fec3d6898504de2a141a08349069e0e1c1c78247082240c400b8efd0af206ec27c8501023611344ab85c50d6635c426691dd033204dc340867b00d61f742fa85f1204e0b9422f444d8f5a2f1c2fa867b033247721a0c9850dde1eb42218f9b0682114c83543418c6a28f43674143828611341a441438dde32d40a1834f048e005c08091dd0236035479541438682113c0a142ab9bea3fec3d6898504de2a14377902122be15e48bc903122f60e041c390ef1f36351c1a780a5048e1b2400b87710eea1f7417282fd204e0aac1598dfd02020f226fed0db07c637f43918893159937f686d83e3164e27ec4db8a3b15923ebc22f8729054a0c04031888f182222fc3058dfd1d513e6e3d69179206215e44c286ef1f36113c8be4f9b8c6a3e6c00b517d8836436c87783e30f5a09bc54281bb033e114c33d90270bea1fdc5f38a3112ce1b744528b2715921c4c88c517b8f5a457c8bc90310af237d44c2826f150a1bbc1a4834b08861b241228a3d23d21dd424781bb089e409c172867b024217d4069845f213a1b745f351798fde0e3c6eb515f9ff62d0c86c87ad0b9240c2810cffb23aa457c810517193f240c28afd1d51ff61eb44fc903f8b9a40c26facffb0f5a1bbc6fa84e909ce40fc8ea85cd206227e482a511398f219e282ad0211ff540fe07e8c7f223d3bf62e490d89beb26146fa80fd009a47547fd86ef1dfa40862e590d89beb1bbc31a86ca930b3fec3d690b1071a40c41c585cd23a9254e2e68ffa85df1f7c88941cd8ee6369c3af40858e0a2f7c04283130cc6026a042c7ad039a409c0428ffa839b07345cf90da839b1f5c38383d906020ebc7fd87ad0f4232a45db8967118a25b42fd85830c7a21642f28d170e2a1d3c3228773132208741728ffd24aa254a042c70707b20c0433187ad05de07342fd86090c1a32a40578d171f923ff42178dd5140a161c2c2897b111e226404291d5130a1f1c39190db140626fc6fa41cd8e0e0f6466c8f690e6e073486d5019982a1f5c04d4fef870625927aac3ab1bc22e7c02687f10e0a15e45c791ab0ac21dc2702c6d51c0a3eb26f0c7851bd646f454287ad20622c947fe8de1044e0e841cd90ef1d8e3f0c8134ec795ba1eb47fe8a3b136e27ec6d78a209bc31eb46f04e718136008a4c2c7ad0f42409c51d89b713f647542fa90190b4e16a447a8011018243bc3e38add1e6226143c84e49897606f43fa85790ef61a0c260c2f91f4512ee3fa863509761302624c44b1fc5130631a91e5002d0c2618484c0985718d43ba4c13948a2c9c39791e0948b1cac39191de85df190481f426f86a2304c73882ef150a312481883631ffa09bc2718635148a433c2df8016948b09bc60982ef150a312481883631ffa39c461584e30c6a3fbc5228c8a8ad71ae4239856a948b39c46248c2b18260d443fa84771e0a2d2a137c2ef1ff60d446098e7105de30ac6249031150a0d8c7fe85c50b9235c46ca8f0501c20f2c20086b9148a13341a385af0836111c2fa8fa3204e09bc5184cff899a16aa632c5c51ae13146391872f1486486c5974c49985639c460987f1189130ae1778e71150a43bc1b790310fe23142177ce7106a22a241778aa306de319481842ef951239c460982ef1ffa0d8c8d3903085df39c46098ec720620bbc3fa902a85df0d446098e711d8e40c4177912701fa3d5480681c52055110e2218445002d0bbe1778c131ce23b1c8188f0d160e15bc81383511d8e))) (q (ReplayFast.packedGroup 6 0x415438285790ef61e540f6c271084907664a991d508f61eb403a86bf21b607644e089611022255c5f1826f02f2409c22690d90af21f740f690ef07c632242fa86790d0644bc0d187571fda11c20f6c1ed0bea23d20f6c0e10f5a05e4813844d21b21f742bc807503b227044ae8927101a3eb41378a85074a345c5f383cb06621f3c0f48ffd199e089c39b8fed04bd076622987090f5a05e481385790fba34846048771225e1d5421380171ae21eb40bc90270fba15e42e98681037647520d5c397082905e635f90db0f0a0e9403a8d170f5a05e44ab895d12aa2f8c4938bbb03561b5408c870900c232a4542889b131612a20d5c1d921b215e40bc8961102225545dd895d124e1afc86d83a500ea345c3d681ab150a09bc7d681ed00c212a421682bd0f7e11bc1c4c7370b0107b63d6817912ae2f8c35f90db07ce1ec43038ca903da108c3d4855a8357076486c86bf21b606ac1bb87e723a907b60ec90d902f225545dd86bf21b60e943d686ab09be3f143f3826e83b30e9435f90db02f225545dd923b12ae2f8c1c4864303b2235460941d9885a36120d5c3a50d7e436c0bc8955177648ec4ae892712ae24bc03a8d17184a0e240d586d7164e28ec816872b0d5635a4678842d03da206c6098e6510ee151c0ec86c483db1afc86d83a503561b5c593817912aa2eec4ab8be30d563ebc3d683e70f62181c4c241ab84a20e9435f90db02f225545dd923b12c220444ae892700ea345c1c484a700c212c421681ed1826475402a804f07ce06ac84044b1874a1afc86d817912aa2eec91d8961102230941c48f9f09be3ca45bc8c1311060af42df41ed93fa09440f690ef02f225545dd86bf21b6257449380751a2e0e94030923b071236bc2168247182643641f3860d17cd07b60bc895517761afc86d895d124e01d468b83a500c2129c91d89611022255c5f1880b184a0e241f18c89233a07b42168c13104e015425849fd82f225545dd880b0d7e436c1d287ad07160e5c7fe8daf21de316483449c184de491a0bcc17908f51f9e35f90db0f5a0d441af836b1ffa43bc123c04b250615e46cf8503095e034c88f812282f31f9c1d286d70f0a2d343c383a50dae01d47d686d5048e15e43318b270b1e1afc0258503098613344e0829302f20e2c4fe80df01aa01ac11b82f71c9d05e635f829321de2c9c3958075205a28ec4fd90db074a345c61283890f5a3ff46d78ec722e628c40bc822b250127f66cf85790f721afc86d83a500ea365c0d181c1195e01ac6d7921f247215843af49c181c20e5c9128fd48fcf1afc86d87ad0f120d44137837706d61c248ea90ef0fce012c0708fa7244a3c3c7d188f485971b0416586bc918710b48f347cf87023c12365cba50f611afe3d680ff0cba40c22a5d1a7171902163d680ff206201d431d86bf204e02146f18ca90c7e3c0c86c40858f5a1afc81380ff206211841d286cb21b23d5476787230e5e3ff45cf8a03150a09bc04282ff03ee31ec2a546cb8f5a1afc81386411ff51afe3d680ff05df3f0c81842e781aa048a07fc45301fe15e460580750fea15e470287ad006e09bc3c4895517760b9c02680ff0c761e1481387bd0e6e418c3b88ba705e6046465482ef1ae23e8c34184ef0386005c035855f13f903fe3d686bf05ce47543fa80750af2381401b826f0f12255c5f180ff05f21f3a07fcc7d0fea050c00b81bd138203fa35fc7f50f0a11841d280751a2e1eb48138037150a09bc7d6878912ae25744aa8be3124e2eec25380610af2230c17c8ba70ef61cdc08c8d090f7e1afc6678ca90d960894254804f0c0e38cc45b48c385ce47543fa87cf884e174c6b846cb8f0a062432687bf19521cdc08c87708aaf1cac6b486ab1cca32b2254c0751a2e0e942538c250712304c628873b164d109e7d18e768823181c6c543a580ea4122173c7f50a1e0b9c0bec17d225d0b9e03a87f5038a0e9431d82e71ae21eb4813841104de342439b85790d062e9c7d144118f5a409c03a87f5038a0e9431d82fb1216155481c841b0886067c3e08ffd002e25ec16c880b0aee1e2435c835921dd0e9636a8fad1c0a242c6ae855705c21f3c3af42ef8afa18041c487ad177623143de87c1059a14942f28737030215240208c1304de1042173c5c51ff505f62bc909e828715c417740af87220bec2238c6d189e344c1a381bd1fbd021668890ee80eb1eb403a903102863ff4042902705ce1fc43f790db21b202bc65485fb1e9a25e45f18c8902f902be3d6807520621bb417387f10286109c3c880af01ce0e92213c7ad00ea40c417387ef21b2021481381430fe2436c7fe86ed1fb61e44542839b21de33346268ffa85cf1eb403a8c15206105f607390ee810b1eb403a90310dda1e843eb8ca902fa43643d18023010a43bc90c8c5323aa0d443d6807520621bb40a18ffd010a43bc5d08fbf21b505f63d6917100eb1eb40a18ffd0952436c03a90270f46156c20e84a921b611343d68075204e1d3c3d1855b02863ff4183835f02fa230444c880b210e1b54932417da1b643643ee87ad0f4232a40be87a30ab60d7c61283891f3e3ca45bc885105ce1b543c4895712aa2f8c5b98d2d0f5e2274235913b01de3fea173c7dd0ee60b946de87a30ab505f61af84df07ce181c84387b10daa25cc3b988111f2901d622690d90952436c3d681431ffa) (q (ReplayFast.packedGroup 6 0x445d843ab97c601d438683d90f6214b46c68bb7064a09ac051872f074226bc56c8823100e1fc443f883b075607dc5cf8a7c8757163c453888d07b20c044b4831f103a0d5c1b68aaf002629f21d0c7a500e90e7e03c8134864b22345f183d9064a378c1cf83ab090e13dc46e87f1163237dc7a18ab1074247d227bc32517c61a641d583d90f5a13da243c3ab073e0c945f183d90f5a121c34c84f78f4a1a92243c3d91bc6223457786e70d5207a44b483510fe23d0a1d5c39f064a0eac6f1439f864a09ac5f187ad06260ebc92689f91bc50c961358be30f5a0c948a48cbc864b2f8c2cc8325111a0f642438ed50e020d441cf8b9703d21c6c66184f68e370f64180831b172e0c4c4c68e5321fd1c0619287f31bad13de5f18e3115dd121e3f9888d090e1bb470b448795d60f641808a61074a2ebc18d8a7d06a2121a192c26b111a2f8c1ec8301064a13dc5758b0d15b216643f9871b14c227045d78aaf0e0229f238dc6f91c2d16663d6852f8bee32f227bc32504d6223427b8ad515de1be46fb8aab0e362bb470b8a5d06ae262227bcbe307b238c2192c32513762bc44ff8b0f24921c8c396872f0146229c44683d9060237a474886890d3e37bc1448e691f210c9613583d906021a144649013064a2bac27b8b9f245d13de446891903ee1b642cc831e864b2f8c65e87f10afa229c44683d90f5a0c0418983af0bee17741e08b9f083643fc8b484f712d20db452e426b864a1a6403a87a504d50b463c885a906a23592135cbe31912229c211911904fe0c9434c807504d630e423082d10d3222341808313075e22c46ac90c685a31c1c5cc870717c632243dc87ad1b8a2f147e488d312f622641928be31912229c2118c3902a214b488c83010a86028c44683d90f220d445d58b9719ca244440d81d3245909ae23086ed0e8e38b472f8e1500d214bc16882fd04d62592192cbe31912229c2118c3902a214b41808543014622341ec87ad064a2eac5cb831b104607a449d87310e1a01d473588630b1e165c6f190731d2d218e5f18301114e108c2a18c890a5a028c61c8151111a0c945d5882312761cc45cb91190e2e218c0e981fd04a2016c482884397c63224453842318720544296830100fa232433185dd0c250c961a88367064a343c540432586a2356a051cbe31086291c0518a4f1a5e12c44f88a368147028c51383251456210c5238099012e22341ec842308da22f45dd89cd142e350406089751f92287a6a0ca2f183e0ff451b8eb1146527364b183671476262670f8b968147210c523888d0fe2028c5cb8b9f142e07dc60b8a3a8147028c5278989173e01f24c4c7f11d9e287c6ec83571425028e0518b9f14260db450b4843911a0f641808d410182014c027806f00e20144036884323be0c7c0f889cd1312229c5f187b10e46076434f88c90f4a28cc2ee8e5110f60a226acc6850bba23226a0c3251c4228aa5b1c0c1063e07a48e24843864a28ac4218325145628662688b6290870dbc4848a16864b2f8c65e858f111a18243008a37146628645238de3108603245098325072a28ea192c88d23da285c4c6896306aa289c50f86f30649210e2c78de300e201bc0368053012e013c02883d906020c6c18f83511a82284c42191df03ee285c37a83331c2e287c4ba8a269a83163c6f1836d1382285c1998a1e9a5b1a7c7784825850a209268ec60717cd344617987f5038a0b6424d4cd780d2019431b4caf9746168a632cfa318ca2be264ec7a100ba1e3c3d08c9d0c2e01745848b230fc62d0455e85d9173e2b9c65783a314de3d645e94caf8f42356c02e4c9d8f423f2402e4c9580ba2a2c1b78b3e98cb01748374c538dca0462628c6f10231313e1eb828898931a2c1868856988f35643d88b40984b433c8608348982703542d545578e52155a605c2b502da01aa5c7c42907f9197e45c8743085635022bac6010c8e3da20a2c573099e140a044cd9315d1017604486ff028a2a945c784d11a1e49f402e85031a3a15d438541458fc62d040448e070cbe29bc8e182ff028902263f19027183602243d3906c811310545848c1b01112f1e72f87751eea1f9c5d6c2fd00d238525d2c20700d52e3e60d8e2a922703844894a85844e0d540fb8c7b1d3127f62bb89fc947b08741a349fd8c4a3b9227bce170742071424d849720220acc035817102da1a0c27b8bac8b7718042c6c64719b1062e048808d0cc105161ca91a70dfe2f7c573818b0dfe2f7c1f1835316461f8c37f858d19ae05122c6c58d07c60d4c2dd49cf89ae17020c5d187154903b6076818a93830f64516498b87d20a9c77b42738886005c8a5823b04e5261644d8827116a12124a9c5cd14b5244e1978211139e0cb246ac63d0c82244a40ec0cf001246623f3d1ff1ef61dd23ecc09b0f52008a049c23901251afe303881e8ab70b8484845478b06238a258c7050fb112a60de801688f701d459544538f3e01d2226d16b14aa0d8454644259eea344a1d2ca6101922baa177cebd197909c64b6897b1b0e207203ac7ad03b240c413891d5074a1eb40ec903105de409c03a827123aa37843918a4314061afc86d8c2508521094877876d237a2a12212c7ad03b240c413891d5082b1c1462343a58e0a3d1c7fe42ef8f5a076417742718f5a076481882710fde4152138c7ad03b240c408386bf00ea) (ReplayFast.packedGroup 6 0x56c0898d35015a25a41a8842306ce41cc54390b11661166608383350212004459f8be307b21ec4296888d06020c7c014815b0146044c5bc88a101861a6469a80ad12d20dec2a8c011114e0c0446481df0a871c5c88c4113911a0c041ec831f17c61ec42ce811283bb0c4c1b78db906b21542089c88d06020f6418f88a717c60a7c1e280a90252150c0c0841b0e56030c3d8815b018225a43d6831302260dbc647835906e236e40678835108a04d42ec8bb703ba15465588aa90fca40120eec1dd14ba2b542fb852f85f6080e3fa928483bb1bf41d786a90d4e080c26591dd223e010c5318a6914b61d2c3fa82ce8227004457a8cf5018502b6446830107b20c7c5f187b102b617d406089690022028c4538597015a077414f8543078a06042ee8135109220e408941dd815a165c0ad85f50a5a030401488071076044e06783710aa1030e446830107b20c7c5f187b102b600a44b480c30b2e02b40ee8113019d0d562ee8eba83bb2f8c1ec87b10a5a042405188a7060220d441d8845100e1cbc14f8543165a0f1421985dd0269030e446830107b20c7c5f187b102b614b401489690022028c46481dd06e2030c5038f151651077618088c917c601d4386888d07b20c7c3d8815b0a5a00a44b481090022028c453831306aa2ca44fd8b2d1a6a0dbc84a829f0a8636e44a783c5164a02a4348868f10062014425883b10fe0774275ce31019d0d565f183d90f62056c29680290146229c180872f1d22201c411884b107621fc40e82890c020d521cfc6631db50d565f1824d07b21ec445383010b2e0314464813503020d520eec4310866077492c4355a23230e41cf81dc85872f8c1ec87b10c0e14b405188a706020b0c1aa44879de644621aac013119107562e28afa82fb028c5f183d90f62181c243926c821304243d080a3111a2f8c1ec83010f6214b40ea817d0e1a1cac03a83550a5e2eac5cb831b0c1649b402d893d0b3213ac35289f31c6227aa352c301090e2bac2cb80c51b3a2322275c72b0a5a001427584870b2e2baa2ccc10903aa05f4386807506aa3ab4297c7dd06260d441b78db905f61bf40a187730eae005c22588fa890f14b405188a707b20c0414e82c311910d565f181d502fa1c3403a83d90f6217d408487a10022223418086a50fba0d441aa8ab906ae29ac0e28eb3084b473489743558fba111c21287a106a907563d08011060216640ea879f166e1cac24386b50a5e1d3c1aa46b58f4200440ea879f00ea2cdc44683010d4b2e5c0f48e6b06a914be3d08e55150e26441aa44878022028c45383011572107488c8c39050a121a0eac5990a5e2f8c1ec87b10a5a04243ee80a3114e2234180836b191e23245d5831b0c16262c67281d5103e34d4386894b0d261c5c03a83bf078a106c20e80a9100227fc4ef84258e9e1b9421245998a5e2f8c1ec87b10a5a1e8405183011346279c56c88c9053a1e7c570429d8d2a1cac14e452f8f4214bc40a8ad88a5f2f8c1ec87b10a5a042433187a10022028c453888d060214bc35a836b191e2eac18d860b054e165c76d881f13d60b0a297c58f0212198c3d080110a5e2f8c1ec87b10a5a028c453888d06020dac6478bab0c160a9c76d881f0b0627bc161452f9dde2c4a27bc68515fd0d561aa8b12891f281c4e18b6c890f281c4e18b131c821ca46f7444d8dca01d20bec4530212004444683d902fa07a44b4879f0fba2cdc2268371038a29a2226c313166e0dbc1ac83711b722adc5348447121505f608487dd02fa112c2248017225e050c2b8847f0d0105f608487dd02fa31f484d87d10eaa24b435487dd037a1d8a0bec17d02110eae37e8d5c86ab2c14598858312950c961c3844718fa1f443aa8cd285a3252c59841098f4200445f183d90f62370408489ed0f5a17dc1898a1906de24246dc429d914e390438b829c8587177472881d309a90a766f783c482131a642294011802204242294013854e3f9c69640118022004c5f183d90f5a01744ce8c4684d700440098be307b209ac58b8e3115f109ae0088be30f5a12c4297401180261e8402e878f00261e8402e80110dea327444683d906020b42008c013193a22341ec83011bc6169c00882d08343480c2474109911a1be43c883511dad004e0d0826b053a004c1ca8adc8027068419289f904d60a7456f87ef111a0f6418086851192004c53b898d06da0d5474140138fde0c4c8f6801302122b5c18d858301823ac456c429d83420c944fc87ef0146229c44683d906020c4c7678b9f1bb20eac5cb831b03d20304758829d131a0e54586844d13f627a46a6842f05864462226cdb71c3a2c92161c88d1d9e2e7c3f78dd907560c6c054814d03d603040f48bab1d52200443d87291de60b0c1638337113225ec3e28e1d1d6237ca14ec88d07b20c041d5831b172e2eac05188a714e6294c4eb8a8314fa353421780c31b6e446414e81d31bde1fe442e872d03f90eae189844d14e60d5c52941a184d622341ec83ab15b61fc42438b1909ee25a42cc8a7f0e0e004c3e381a08b330db41aa8a631be22ac227bc1f7173e29fa243c26b07562b6c3f88c1687570eac37c8e2317c60f643d885f5064a22341808ecc87572f8c1ec87b10bea14b46c68bb7064a09ac05188a7111a0c0403a870d07562b7458689b70fe234d41538543063e10bc0608ab30b5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26404a825d06ce0dbc1b68a27148e469c509421b8dde38b210bc6ef04a2256c27582170436078403487471c2a1b3a2a1c7a7144514c625586a689d709444ad84d599de12ce37784ab8e8e1e9439085310966397a253ca1b06de121e3c48bb31d1d0e7e4ae880d04ca0dee10e8e2c86ab170c51542c39d7e28da14eca2f040717142e68a2b01c2284a0eec9f3135a27ba0e9cb4116b648ca0bec05d20e1030e009836f1bfd02d604385a8815b0e4c8e7407980d63e8c4ac405d80f2267402e4079895646f402e401387b20c044468011021201cc59f8013151632548a2831b165a030403c8e731db101e603c888d07b20c0408480730026004459f8a8b228a2cb405681eb1cb60c4c04d8a0f0056028c46380b50186207c72888c9053a34d2061c5d90fea325418d80c1062618142938c5515f2476483385e50c76143a05ac88d021201cc0098011167e2a2c8a28b2d015a07a48e28b1680f30044189810900e62cfc009809b0cc622341ec8301192a0c6c0568a8b03d6396c8a28a0f0056028c5f18ae70f6214b40ad88071a6a240c0be82c30c261a4c8d04013821200440398b3f0626094405a8013006e42bc2a14013816a09440848073015a00ac05188a717c60f641808b23176e1ec4153852d100e004c42588c903ba01e400481d31ac102d6084807300222cfc453888d17c60f6418083130f6238dc0a8860b16460f041b890af0486106c2978a6e80e72f8c039825106aa09341014073816a2f8c1ec80730f622234189919f1b9201f4061859886ab02d45f183d900e61ec405688a7111a0c041d78251040618340a8860b0c0e0f0426a836b15b2074c56a89e715b62b5c1aa84eb1f5d080e5f1807307b21ec429680ad054e00ac05188a70602201c009884b11920774219842313ce129c03c800924b907765f183d90f6202b445391191872074c2ee8078816b2f8c008807307b21ec429680ad054e00ac05188a70602281c5718423223230e40e981511046201c40d893b120602d446485dd1cae01e41288842818f3e7403a40b5854e1a7c38b873080e700440398a07018e02b401580a3114e2f8c1ec87b1054e14b405a81dd2232074c101825103ee34d438b82c3815a00ac5f183d90f6214b415380a310360424180831302fa232404d8e57073d080e5f183d90f6214b405682a70056028c40f8011140e0c0400982c300f223220eec0ad00562f8c1ec87b10a5a0a9c05180c700e602d440388a3107600440838461111a0c0421781df00260dec18d88c90b2e327a05ac011114e22341ec87ad06020c4c1d781490c1a05443058b1f07820d443fa81c508364292039c0c708c202b40f48011114e22345f183d906020c4c3d880730c1a181c0a8860b01860f046dc841b05f607741018b0b18a23a6a039cbe307b21ec429680ad054e00ac05188a70602201c40f88231096218443f855100fa094400988c900e6129c03c800903a60efc1e28433026901e60568be3054e0f643d8852d014600ac411887f103e2184403884b114e0c040fe8723051202d409a80790302121a039c00300e600144fb81fd176e1c8c9374551815a00ac5f183d90f6214b415380a3100e212c40d80c7114e0c0418986630fea071406180130a8623246dc890b0836446461c81d3016a177476d813500e6395a275cb631d610d56153802b114e1c8c34f8289119221fc2c385851009031e5f183d9018e0d5403e825109d615445db89f7094d154653085d5161513ae063801100fa02b40f48c510d520e821aacbe300221eb406383d90f6214b405682a7005607a408480a3114e0c046e08b1f09d623746c68af5104621fc2a8801311922f04594903103e21c8c1aa82888aa30c4c128809a818f02b400880c70aa21a940f481f70d1d1a962a88011006e2a1a347c6a916511546331888d17c60f643d880c30aa2166630585428aa30c4c01b8db88a870c0405180ad00562f8c1ec87b10a5a004c46482a70cc6223418d85971db6129c75689ea818702b45f182a707b21ec4296802b0146229c4468301228a24e41b78c390636182c69a85510b2e030a063c663015a00ac051888d17c60f6418086d50a861ec429682a7018e451449c836f0c161e2469a880b1d91031e00880c713a6294c2538c5114c1129e0568be3054e0f643d8852d0056028c16186be818f02b45f182a707b21ec4296802b0146223418083710ba6031c2538edb103e01dc1614543815a00ac00880a3114e0f641808a0709d62c4c2a18a870dfa1bc45948b3103f207c46db868511921cb47288def10f61c8c1444543802202b40fb86fb165113ae6298c5121f22ca2253c0ad17c60a9c1ec87b10a5a1b540158011014622341808371018e1e2476d895d1bda249c21981df1c0610c400984a713ae1bc468042d18ee2158c33c41138ae2158c3b840c38bba3b6a056c88d06020f6418f802912d2028c4538be30f6214b40ad80c30d3202b408988071a6a212c41d82d106e2232438b83bf078a060405484eb02690b460518be307b21ec4296888d06020c7c01480c30d32056c0898d35015a042400888a7167e0b4455c88c9085e150a168c301002202b40518be307b21ec4296888d063e00a4061869902b6044c69a82d10d1e166453580c919f22bd2347c10900222cfc0518be307b21ec4296888d06020c7c01480c30d32) (ReplayFast.packedGroup 6 0x129c52787dd1a421e8c8978a2300be19e2253c6d71476058450f801f142e10a43df86b7179649c2045c161143e025404c809708de36f40458a22853b0bec14e4311803e285c139c31104e50d5639b80408623007c50b82fb0baa284c14ec39d1c9d09ce01b8a3682c30a745138273143602541aa8961102246740b083cd0622292a1aac01f142e28bc2e68a13071602543c486d506aa384c51f43558daa007c50b8a2f0b9a284c02585c514560b0c36b8c4314750a76517829d003e285c75f85cd0b8a28dc5098a2b18b61c0c8d28d1e853b3afc51b829d003e285c2978354853b0144029806d00de01c402791df1d7e28dc1398a1b012a10ec2218a23094e340436b86851bfe15c40098de914960a7432a8a2f0b0628ca14ec7f5201e19e414e8a12894f007c7a08a16890f1e64521427384e60d562438a1284e7007c50b8a2f0b92171451b8fa51455025604a82c284071d444a840858fea0bec4aa8bbb0f7e1ef420d8c411b0606f43a58085024f1bf464140a18fc2111c0508d12812b007c50b8095144e0ddc1b58a13143628bc2e28203145628a41058fd4812b28bc1a8801f142e17342e28a13145603ec02581c51ac6286c093835901be287c07e809506aa129c7d182730ada093a253c01f142e012c6b181c5024e037c04a85a686ab025405c823706aa01ac6b58573123a140c37b8d3e86ab0bd47af4095899a130c03580b905ea08dc7af401f803e291c04a836f06c60dd41bc8a1b143e289c5098a2f0b8a17241018a2b146e092e2a887ce8147101c69c4095812a129c5094095945e092c00f8a4700da01bc0288071009e014c0518d010db61e244aa8bbb012a1f0431d809701322584408846f144e19045ff8a36812b01b4037805100e2013c02980a31a02026404a801f148e1b6c125835514961e244ae880d04ca166435d8227143e08744b0881112aa23ac20d87bb09d6289c51783870b8a0d3451580eb0b82160c2e48a33146e15e430b87f517391666036806f00a201c402780530146340404c8095003e291c36d824b06aa292c3c4895d101a09941138a1f043a2584408895517761efc684863b145e172451b84a7142613ac5ff8a2689d7106c0b08a1b07020d1a253c01f090e291a1aac24b00da01bc0288071009e014c0518d010f3a1e6451191e10e72129c5138cf1177a0d52253c24b00a201c4029806f009e01b42538a1b0f32478400f8a47014634043ce8a2301b6287c39c879b14661b6c1be84eb03d23a3c4368bbb1242329410e834708361f143238a2e89d7101482044a780da01bc0288071009e014c0518d01003e291c36d825106260d544ae880d1d4e007c2a18a46890f17345174355803e291c036806f00a201c402780530146399c680425d8f2e292a125c25d0496292a130c37d0ed20984192425d803e291c527806d00de0144038804f00a6028c68086db04ba1e241a8836306ea0de450f8a2714261f7c75f8325146e098689781c520190976527806d00de0144038804f00a6028c680801f148e1b6c04c809512ba20341aa8a1b04ba0d8c1ba8379143e289c50987fb043a28bc13085c503d23654515425d86aa286c4b0881112ba2034527806d00de0144038804f00a6028c680801f148e1b6c04c809504ca08741138a1f0ff6289c8ce83d304b90d56527806d00de0144038804f00a6028c680801f148e1b6c061825d8f46288a125c797149d007e00f84ea82c30f8c8ce401f803e1974513401f803e0d446f2401f86aa286c051825104ba46747cf83cb07a6106c511801f143e022e21487a3149d007e653808b1cfa2fc40f0824b1f7a02e416b83c90f52058400f425d86aa286c036806f00a201c402780530146340404c8095118221c424386d50db228ec70e8c3503d2287c113825c890f21c450d806d00de0144038804f00a6028c6808099012a099411391af143d0d56036806f00a201c4027805301463404128831306ce0f8c8ce88c110e20d548ef86d91d4d0d561f18367233a22fc5f187ad014632242fa8c1b16a6378c2fb42178986169a051c05100a601b40378071009e0d548ef8599148e1b7410b81e90146129a14ec5d50ba628dc3138a2a8147028c52583550b32291c10b81e900a2014c036806f00e2013c8ef86dd090e0d8c1ba8a1f144e0a744d440a380a2014c036806f00e2013c1aa91df0146478a2ccc0a300a2014c036806f00e2013c1aa91df00a201c4029806f009e01b48f0872309d5165e2fd8c88873f45541094355945e0e7c52389f9146e33e41aa439f99f230b210bc39f148e085c50d836f00a201c4029806f009e01b473591df03ee1b74243439f873e13ae3f18a4a873f0144038805300de013c03680a323c201c4037806d00a6013c6618a44842f085c523839f01ce292a1cfc2170fc6291a10bc21706a20a741974217853a085c36a86dd0d5228ea10bc0a3042e292c19883cb080a289c602919c842f0144038805300de013c03691e10e4613aa051c6ef0146085c5d08a470586291c1cf8a2f04061734509858587263c142a8c6b90c4a0d121cfcc2d148d085e10b8a47073e28ec2a1ccf518590e7e04c8a27042e291c1ba80950dba1bbc1cf8924842f27e40518a37241a284c2e58a2e8147085c05184eb9cd628ea10dc36f0d65028e50d87991496086c10e84eb10de028c2a144eb83ee)) (q (ReplayFast.packedGroup 6 0x9744eb80d912ba20340078a07007a00e44fd86dd04ca0b940288a0b0076279c0078a07000627fc07f86ef0e8e355a06cc0d913ae0c444fb825d807600dc4f340d981b21b540078a0700a61b7416140d9801e1e24503409981b204dc0b94051800627fc0288cf900a5014601d89e700a60c444fb86270fda1edc4da805113ae000c04c89fe80a327ec0078a070dba014c3ce89e30f32280c343825d13b60dbc18081f700a2390c437425d80a60c444fb8627007645744f3405193f6003c50386dd1d5500ee028800f140e000c4ff803b113e2584492825d13f500ee0078a0704e6277c1af803d00763d1444e842913c61e8c507405193ae01440078a07059e274a028c05300a2276c1888fa513ed0c464f78097801e3ae2028c097141e09cc4ef8429001e281c1af8911113225ec5b989ef0b920ff4028833d13e5025e0078a0704e6277c1af800313fe1d3c188823d13de17244fb87970f461f7468985791416278c20d80968623000c32289fe84e727bc0078a0704e6275c1ba800313fe014c2e689d319f2014c0078a07007a00e44fd86b30dba25744068eab04c6276c0f48d94859f17344f74273800627fc11f86f704e613a416789d30716118c61242cf93de003c2e68a0684e7000c4ff86f716c907b617c862c83bb138c08cc6351fad01de52691972215014e4f5800f24a6281a01fc7e104c1003e00788eb13de00ec01f8053141e1e844f98583094e1702029c00313fe25941a8805313ee003c4758b730de627bc01e803b007e19042e085cb0f02274c19d8f4713bd003e00189ff0de6003c4f38be1001e279c4f789f7000627fc37987c70621003e4b389ef000627fc01e803b001e277c02989f70b96274c90689db05fe0d4c19d889912f6305403b8c4d141d01de3d087d313e6165c5054053800627e44ff4051803e10a44f7888b117a259c01d898318de322417f835307c6014432381571e5214b418d859d1db5003e00189ff0de627bc7a389d31836172c4fb4003800627ba002c57924ed000e0018a0f000a1f5c19f8005940e00140294007978208344de400380a6000c50380058dae27ec67a8ec0800700fc01e827313e6160c01d86470b8223c449386c511da231c5f18077000e00140018983023227dc3f18a0b0bf617942f381dd0f621cbc396814f001d077613989f30b0600ec01f86470b8223c4493811913ee1f8c505803d0d8a23b44638be3130612c208cc03f04e627cc2c1803b0c8e1704477897b03ba00fc01e827313e6160c01d86470b8223c449386c51406014c08c86b10e6e1fbc16789fb0db2275c2bc91ed0f261e540f68778859f1fbc7008e1d0f4e0b3a029c27313e6160c08c803d0076260c01f8053140e121c50584a70b8223b44788be3118e249c61386c10d861a3439b84b113ee1fbc5c344b1803e17ec3d885e50bce0aa4293814f1a69129e323863d00ba12c44fb448780a61f8c503433f82321e2a029c27313e6160c08c803b007e494c4f585c913ee0cfc49488870b82191c507848700a61e5c505405383b21d242bc8052890f04645af433f823200f401f8c2705872d7c4fd427384e6281c16185c913ed0cf63cd8a0a858709cc5038ec10f42283c16187390f4a280a161c61704e6281c3d08a0f007a00fc270857913f61b5c6148d37124e25f43de85cd0c76274c80788f513ce0dac4ed427382322e643d08a0f023227dc13988ef12f60b0c188c5cb13a50b0e7a389df0f8e31344f342738f42283c4fb8641023200ec01f85c10f02172c4e98f4713be469c507803d0076279c6258429067d046608c8705140d046636a86b1007a00ec01f8785023227cc2c182730b9217344fb89d30df627ec6138929124e221c4ae85c10c7615e4384900f20f909ce3588785023227cc2c186d5007a00ec01f85c50b9217344f589f713a61bec4fd8c271252249c443895d0b8218ec7d289d70af2403c49289e684bb27bc2e28cf913d5058625188cd11b2144439184bc82131bbc1514097821222fc4ab878922021b541728778812b08fc7f0837f08c501c66e78a9880df215c617406d8fc62c4a02fcb0b0b962bea027ce931561007e0368a2f00be013c5238b99009e291c00f8707142d01b6509804f148e007c8de8a1680bf172c51b405186a63c1a027c2c3003e285c0278037144d013e13985790daa013c0288a4f00a71f743b8405180be08740b08a1f012a025c21488c1117a22645dd833d189616e4517404f80a2014c036806f00e2013c2a191df04e61b5c51f87370e9e0972139c543012a1e244aa8b7304e60c443ce81d914950c46028805300da01bc038804f0a86477c8f0805f043a058450f80951446020452787971df109ce04a878912aa2dcc02f821d02c2287c3d3879f1446020452740998aee3f3a04bc161143e025404c8097085211ba02fc05f058509761888a4e846318d4118801680bf007c50b805f147e1bdc716809f149e09743fa87e9144e292c18887371f3a076212ec01f142e017c51f809f149e097439b831104e6289a188c161143e02542148bcd1f3d097600f8a1700be28fc2bc86f70ee1022e0dd868280bf0c44161801f142e1c245138161143e02542bc805f1496022c52784291f3e22f45dd8c59090d022e513801f142e1c242bc825d00bf025400f8a170116230445f88bd1132202c5f18bbb0f12) (q (ReplayFast.packedGroup 6 0x1b740fb8bc884c716ac0608aad05fe0d6467a8aff020e1b5438486ef14f62c0427b822703ee31ec5428b9510de225c4918d7904c62e0c1fb8ccf004e06142a687f0927706340ca812482471e145a589d5024605c44e88cf514f62bf449d87970f3a2c248cf8ac292772bfc36e8b0711f7030c561872311f524b61f183211dee030435184b7142105c647a8ea3122603847828b7512d616ac0b88205099a01aa47dc7a7160515fe3ce8ac289ff1e9c56141238e1213fc3c28b4b13aa048c11d44ff8f0a27545a580df071e05ac2d4423b80960e2c13d8017047609e403584cd0a0614dc2d341238f0a2754025838b1696453407e92751fe604940918b0116be087411b81b901c22bfc06a8ad713a2130c1b5857f09fd0b9e07e8b6684f7012c1c588fb00d630642618279046e447c173427984f20ac413d48fb899a15a428145cb8dae2bfa1c7c38b1b2d091e384824680db1e5c58a405f80be01b458a405f871e017c586879f18ed01b63c2806c871f0e3c60d8b0a871f197402e878500da2c5447d8a97071e2b6402f8b0d0b9629f44d78aaf0a3a1db21c7cde5071e35da47dcde5073635da2e5c5cb237a29823f8c8190a85172e57d85cb133a2c2a1d2cbbb1899017e60b805f0fe22b6202fcc1700be1f5c02e405f88c226bc3f18b15074a29f402f86f9127623ec0818a97125a3d1c557492d999a206c3df821d0e6e3e7247dcb0f12b21be402f83a514fa1f8c58a88fb1e8e24b454b4959982e1fbc6e8493b9e8e147202fcc170fde017c530492d88c226bc557851d044e206a1d2c7e3162a11844d791bd14c246cc54b83691ae62abc28e82ff100217bc6fd83a49253150c434822e924306ec7c0811e9223182c3e2490b8a9e121a022c9b50089242682b8c0e91a31bbc5c3405b80b62342482c19f1ed923ee1cd8912800f1c0c00348f9844e22ea478c0910eaa482a46ec0691f6d2356142871a919b465454a453f94c62bf455880ef12ed148e31784cd198906a66a485230a7e122c0d448bb9e9a332c79043438686477245bcbeb0ee91c2e385904288a3114445d48b5829611aa458d0cd15491cd602d87349147083c1bf8d6d1e2522867308a64913f097442b48878e561ca42434871963e2c1480e863d0f422c4a352c5ed0bd21aec2fe84a686c7371c5439153157103c63bf895516e60d8c07886a51b12150a436c5970a8513de27b8b008ffb23f44b6897b0bce179450287fc90c70d4c1528899005d21762c28486908714bc243483b834611ba247c9ab160e200454a401f803e123a415c01f1a69000e001801f16c1155e00f8556904f000c00f8f1e9047000c00f898484e3000c00f82709043007c0018fb88a9f007c001854e903f000c00f88b6903b007c001921a8edb007c001876c9037000c00f8a208bdf007c00185ee902b000c00f88f89013000c00f925e879f007c1e74807803e000c7544805803e000c83f40f18006007c07841fb8006007c0fd48038006007c78548018006007c79844918006007c24847fd803e321a1f7c01f07dd052e001801f02951fee00f8b6e8ff3007c93647f3803e40523e9c01f1c991eee00f800322e500be001801f005d1e56001801f22fd1e4e00f800318c11e3e00f8f3e8ed3000c00f90368353000c00f81a884ab000c00f82548ec7007c0018c848e37000c00f8dee854b007c00182a48e03000c78b46f38006007c45a46e7803e3eaa361c003003e3d9235fc003003e373235dc0031ca11ad60018d3a82ff000c00f817e8d4b000c64b469f803e336a347c01f1b31184e00f800319a9182e00f80031c05175600f8eda8b63000c00f8dde8b33000c3fe4597800620022c2c0030ff11546001801f16d5150e001801f105514be00f8003104d1446001801f1011143e001801f104101fe001801f00fd13ae00f88068963007c411405b803e016a253c01f103d122e00f8b78890f007c40d4463803e341a140c003003e0a02212cadb11aa2b5a19fc5630cc10cf600f800313562a5453d8ad7160e23e4556427396522bd459886850afa09ca19dc7210a663852188cb571a050b3e2aa867883370d2c0cd834685873e8c2d84273959e2b8c54391751571097684c8ace84971c2427c40ff967e2b3c5988b2915721a146ea40d99e3602e2051c7df239900ee72387c0801f00ec007878516960e4c02940518f0a1acc5a6403b8076014420090331691014601d87851696038467f910a80771fd48e480ff0ae62e7431285f5038a1a0403480d900760e4c051805107961eac526824b0daa2f9c82e424b8c7603ec24587370e8e3eb46848c6481470e4c05191c901fe15cc0e286810c762e74312803b07e2125c21f80170ac6322c3b886d50f4e092c2e28af915e238e4579424b96122c0471c8b0281ff1ae481980d9038a34e466b910a81b32ffc1c986550cae005c051c5791a2100ee01d83631e4a00ec1b1810d012f03842c240538fc20714212850e80a307143fa900f1a22125c8978a15007b067c330403b81f6003c77540398fda028a007c0e1206633fc35c400380720d4401d89e7001e281c00189ff13de17242e689f713a6071401e89db06de0d644eb89df0dee365c11f8463022d00f60078a0713de17344e985c913ee00e401d89e700a6038407d89d706c6092c4ef403993de00e404b89f68073014c00189ff19f2) (ReplayFast.packedGroup 6 0x463c1d18dac813f112c89f409392ae25546db8b730fe501be06f81be80a31e140b889d1000e024c2e489b3168a2d2c037849f098633d458c85ab018207dc36e836f00a206444ab877f06060c1448c86a30b0a14ac465804880df027c2fa878502e2024c2e48b4b00de439c67a879d000e1e140b889d10126172458c81f70dba0dbc4d989d5020e40ac5f3805107d60fa41f1872d12ba12c4245880d110a205c737406f813e001c3c2817113a2024c2e48b4b0396048c58e806f20561c8c0ec406f8c422c2c2c185ab096e134458c86dd03ee1a1c03741238f32001c3c2817113a2024c2e48b4b20560dbc67a8b1904c626340914263911a255c35941cb8f0a05c44e88007012617245a580c104c5027e3c289d51696072c06a878516960304003817113a2024c2e4809f15620bfc131c19103b333d458c419186de1fc204fc78502e22744003836f012617244ea8251013e2c6c36d878912ae03040ec87a11616160c13190e7158e252c5c483d903222c72131c7a303b31e140b889d1000e0dbc04985c913aa094404f8b1b0db61e244aa8bbb12ba249c6ed809b158e098c20d8117043a32940ec42638d5607663d38b1c813f091408b8fa9013e444485b41cb8f0a001c12880930b9227545a585af09a22c640e586850d0e2c6c58e87470dde12ac0ec81dd1cbe13b43f341d9800e094404985c916362c740b881d90136048a0ecc6ef1922027a0e5c0070f0a05c44e880930b922d2c2d784d1163207dc36e84b721c906fe1ce81be83231e648154007812617243c28b4b14fe001c0c885a683571cdc61441918f0a27545a58191099a01ac06f80930b9229fc00385a883231e145a580930b9229fc0038b5313aa05c44e88191205616a42d384c301aa07fc0ec87a50f4e1e7c1468ac71bb637140f38013046e25e470c41918f361e140038b4b012617245a98b1902e22c2c0c88adb0f321e5c3ce8b1d1bb6439c56386870846203a0c8d107000f024c2e48785169627540c8839d07162ac40d581cb0c422c2c2c18007163205c44e882ff15b6098c42b8955210e1b5436b8b1b05ee1f546ed8dc51ba5072e04985c915b617d43c2817113a240ac46e87a11912376c4b384291a2a2eec61841ab8f0a05c44e880930b9227540c8838b15620bfc1ce8adb06a217d45a58623137a2c2c815858307c632245f386d112da1b5442c869d16be2c620c8c78513aa012c5a581ab032201ac26685370e12140a0c8c1910f0a275402587090396260c08e41cb812617240c8878513aa1c248d2829d05ea072c81588dd0f4a43620e5c7970f321fac79181cc83231e145a589d50356012c0b889d10126172456d836b1e1e03042d28279062204940e5819112761c2418b8a09041a0ab40ff82b516320f2460990e7158e139c1e68b1b0dae2e22188c78513aa012c5a581ab1e1e169413c80c10126172456d85f506220c5e38482f704f90c46075878502e227441b580930b9227540f4831120560c5c18e879d21cd0c5e3cd8b0b0b06222c47587090f2e28246e289ce86230dac61942798f0a05c44e880930b922b6c1b585f5169626f4035902b0a6e0f8c5f386d50a0506ae06f816b1b2d05c604985c90f0a27545a5817114fe0636025839701f606ac47a41718f0a2d2c4ea825102e21e145a589d511ea1e144ea8b4b01c216ac2fa80930b921e144ea800f15b609445ac8b4b01c212dc26884cd16321b740c6902b081a0cc40f48c3d04c71a1c773418d96321b74128831121b2048e3d38ac681271e144ea8b4b0246024c4e888f5001e03842d585f515ae12dc26884cd15fe0634583827914f6416c131895703d22f8c845913c84f3012c1cb81ab9dda06aa131caff155a2b5c1af86dd00a2255c48c8be30d4621cc27f8e86831b2bfc07085ab096e1034198886703d229ec82d86dd12ae246413186a281272ab417f835919ea2bfc0498a7b0dba07dc0c68b071c8a098e3cc8e86831b33d40498a7b15fe1b7447d418589622212049c263030a030404941858e1212dc556835919ea2bfc083818d160213dc36b878912ae246435181e9012616a418b85f5030a087491e82f7137a2f9c583418586b21b5c3c4895516e6257449382ff0d822ee419b83f71b1215340c280f71082150a0c6c5a90bea130c2668aad031a01ac4de816b160e365c921839d01d62b5c68a8b090afe19120c6c6f70096130c5568cf50626256413c839d15ae0bdc13b81e9055a07fc78092410e6e1d3c31a8b091f0210a408f87bf032206344bd83c9111e323c5614959898615fe11e82390dee012c4c180171f02047c0c691dc81272ab44b48b0105fe0d64384804b098613344ac806b0afe16a404980d48aff133455682ff06b2256403582f712d22c0457e8cf50e12130c4ba90a115f625dc56b857f0636222c5dd8f4d16121f563ea8bec8aff0f342bf498389d23e824bbc11d0ade383a4bac5f505fe2c1c46e8b5507b23c624acc0df0b5217d4318816b160e365c5aa83e312b125a617f835919ea1c242668aff0dae25a403580df0b5218c40b58b071b2e48744acc39d15ad098e55682ff06b233d457f85ab0182256402585a713c2098c50485030a6e01ac4b486d71602139c0498c1292d30bdc025835905fe1e245c4895712aa22345b9831d03d23a6c13b8ad7043a0f8c50e8b070f2e2c224acca7b0fe3)))) (q (q (ReplayFast.packedGroup 6 0x17c589836b00da18f458587dd225e2bec32086458f121b54322857905e2042453e86db161d01b603681a30c7a2c2c3ee8bd680db0f3402f8b1306d601b43c486d50f2e2c5400988bf08e20b9457d864580be2c4c2e48b0b0b9a1f74530857918e21de43ab912f1f0e005a320c6410c8a19a233ac88105d519a602f8b1306d62b1418083cd12ae223418d8961102225545dd88a708c22c5c8fd865108d211ac83a81530d6a02a47714645958a01b64ab801300d91906562895700262c544aa8bbb11a63e1231ec05f1dd1188e33180508c431a442cb46098dae2c322ffc05f16261e241b58377152e29847d285368a53171457543a38f722f4a148c29107910e6e31a8fba852347fc1484277833a33a211cc04b04ee48fc11c801701aa2482165c685184e0b2c49443318c0a14a2027cc1b0662013c52b43318e0a1e443c583310fde1e841d1839b0f52026c55343f799122da41fb43318fc62aec8de8a73155e266c3e387910f162f7c554835107361fbc55e8a8d15622efc2fd833112da259c4478bbb118a0fdc70f81f715650fde1f186d113320c843c083030bce179466c814d0a920fda2e8cbdd228d170e39b8ecb1ee115fe73586e504223faa2a6caf50afa252a02dd12524d50006005800100b514a647e85288a97017c58985418ba62baa298c5310e8e1f9a29fc3e7217514de0ea8aea8a3f260440886688743147c1d08b308a3f094418984611f5a147c44692368a3f09447d68b2506261184863851f06ce1acc4ab888d123207dc2fa89bb07c61cbc18c8ef706420c0c18286a30182056c40184b70b5e2bc21d0cc1b0fc62c6c59985fb0742017a28fc79d166509863d38b2e815f02bc13044e185f22d42041c5790fd2189c3418eb50f32441c2d481c3010601ac28f8522828715e484f912f084e1a0417c81bd0286005a268c5070bfe179224fc37d0aee15c42218d82889715e47c58d38884b0bec81c43ab8af21fa434181a30eee1edc1728a0083df1fd41d541a984c620dc4238c8912e2243c4b388c512da223c3e0842d059a0f8c1fb8009060604cc18d83190bd2033c0f781a887ef32244b388c50f8210b416683e304c6150c42386bb0bce0c445aa830502650fa6214881a874b226c4d8852e86f710a455540a7814e0ce2135c0690d2d084e0dd80fd0249006e60d801a83cb1e542e389aa836700b401485a28037006c0d99187171906ce03a879f03c9006e5c6801b06f6469c56b401b874a084c13581e50f42017c2be81b30c12170c5568a9509ee006a1d2c37b152a084c55682ff04d62c045c681e50f42017c2be81b30c12472c56b8c8912da2164346879f16050dee2e181b280b7016c25e426b9a460792109c1e50fae163c86b41e584d62ea413591af036609ac0f285d11bd629520f2c21304d606cc304805d06f6079402f863f1ed2008c64485d112ce1e9c5dd87051e8e299c6b48a68842706cc304805d06f6079402f863f1ed2008c18b86ed04d606cc304805d03ca017c31f83352422084c39b8cd907c617444e4896484271bb413592611f3a091435384ed116e084c73541e584d6163c6f187a91a62008c0f2809a86f7163c1358deb1d11060631f8bbb118a1f0416686430bce060440f43338e8e01d2188c0a9029a04ca09ac135108e1542135c1b300ba18242c783111bc6017c31f854b04d63da4740426b84d6008a17ac1cb0cd509ae18b865d036609ac2c78da300ba1eb4304918705e90cc65468c8915510c5e3d380748623197413581b300ba1eb42c786091a620bd62e1833c855b397c03a426b8a960ab48de826a855b46f40d98c031d41040e6f18103119909ae02e81b30c123a0464485d11c7a259c1d28a5e836706cc7e18b228367163c1358de303661c144d98b8d234e3d1c6f291bd15b62ac41cd8a7f102a2a62135cafd0e0a09ac02f9017241a469c54c8adb17be0174333842916862ac2135c58f00221e843d4805d1a62008c54c826b12f246d4146c8d315b509e63ce819084c7226c166855083cb0ccc6f141bf837e06d20c8c19118362c820c8c1912191072e2a081ca83b31c0435141cb8a5e237a0dfc50f10a5012602486a2832346f46f58705160e1e441cd8fc316822aec0c8878b0f8e0d443f7809b15a22a24572910315460bfc59081bf0f522c520dfc8f9101e22ec599837b096906461ca8de719f21bfc5cc81911472432a0c8cb331f862d0455d8191237a461c8e58d0f15122a8c5728351044e306c17f8b2111762c5467a91ba8323197455d8b0714da03bc7e18b4115ca432c80f867509c22a8c7178c6e82e30b5c0f240bf80d61ae40b7832c802302fc0088171148201d20b8c0bf00ea00440b88dc50fb6305a0b8c011173e1e843ec40bf8f3e1e946e2407d90f21542008c17100221f5c6e24071818a032c42e40118f4206fc383807d017e1ea4011805d084a45bc0e580710022225c45f853f032246c20e5cc03037f1ea4011807d017e0c1c3d0842500ba108c3d681cb06b6026c0738de320462d741138d291b4a226446087a50e72392a03ec07d0f4a06fa03ec4250f4201743d48023084601f481186ab12f2004c3918071230a406a03ecfc90f4201743d480231fde01f403841cb94fe064453d41bf963a0644581417182e21e2a0c8c6410c7a01743d0805e82e305c437c845282e33714376915a8247) (q (ReplayFast.packedGroup 6 0x31c31d808315b2017c589912f146a2c5c22e855f0ca62c3415d82e114fa0dd45fe86b285c3020c56c8b170c762ff42ff42bb80be2c4c36e86d714fa0d0458740c78ac60b840638b170eae44ba063c2bb14fa020c56c805f16260dd439b863b018e3422164c2e518190aee0418ad905762b140368a9717ea1cdc02f8b130c76020c56c82bb0f7a25ec4058cbf11322b140368a97161a0b245578fe106fe2c3c36b8a3d1a150b2602f8b13161a020c56c806d152e0cd41af8dcb210e03ac36b8b0f0c6a27940c983971ae90aee04187370c760aec557851d0f8625ec405844d059211043a38b0e85930b2415d8aaf0c761cdc0418ad90a3a1f0c4bd880b089a1b544c08811111e158c19f879d162a32a402f8b130d620d7c4d7869908ea2f5454b447587c6206c17f9084889b017c5898083210e2b6219fc7b90ebe0b5460642bb80be2c4c3dc87370c7606e468482bb089a483c19f444d847e292431a42bb88820aec587444180be2c4c042c6d701090b263e58b170e6e18ec02f8b130f7a25ec40587e9162a06e43c48653161a1b5c16442e185c23fa221ec5871191050e1c38c248107017c589803714fa020c063c6dd010b194c58640838286020c58a85790fea021454b844112ae004c56280c7087a3e8c17c877b0df60c5a063c05f1626021454b803714fa0dbc2bc80c70e6e2ffc61b863b1a122c5a220c05f1626021454b80371c6a29f20a1c5790fea2e74063843d028634e473b81bd067d10f62a58a608107017c58980850af21fd421e8b9d14c2020c2a0443d80be2c4c313853686671fd46c7804485930ccc587412785f6049a124c2ff1e5907be0c482c91061031e0428a9700be2c4c1248b15089a07bc53e80c7162211e458786db08e9031e22681ef14fa017c5898479161e1b6c2208479161e031c21e844d03de29f41248b150fea021454b846100be2c4c4ab895d12aa004c4938bbb158a11fc58b87d11a26427c339856488ff1b6c39d868d00c233ec3558d690312207a23cc44d0fea1b945c3444d84922c5403a8085152e092458a8b0d089a11d6220895700260e6a101c2031589113602f8b130dba010453e44418372017c3c48b12887b15e41e58249162a06e43fa805f16261dc43bb86d509122f9c2fa86828493031c220843d049211063fa89b50c5615dc64c8776887b15dc3fa8f89008a1dbc33b42498fea09221cdc7a71589080e3d38b10818f031c2bc906283c310f45cd40c78af2031c169912f15f62c5c31d82fb14fa106c0428a9700be2c4c0f08203161909267c587b684072ff410d41e1962e1f045de8668818f11fc2408680810b1fd40dc805f1626021458b80af155e078453e80c7161e1b6c113878912ba25544938b73040609248978afb0eae0bcc27d80ad04d3173453042498fa2426c39b90471621080e20d84411b862b12063c1e10fea021458b80af04d21e7c3a7820305e6344c23c8473065609240634203810a2c5c22f82030f3e1d3c3fa8269089a1de2101c7f50ae215dc00b86b918fa1124179908e83c31fd40428b1705f609a45fa80750e92078427d85711aa2184a0f0c085162e0bec3a49062810b09a40dc805f162611d4557849f04061e240f082fb010a418a0f0c47503c22aba101c49f06fa1fd402f8b130daa080c53e86db0dba2c3c5868a4d05460e6c1a6c4451b05080e02f8b1305f60d341018b0f17ea182231ec05f16261b6c36e8b0f19f22c32309c2fb07221252042c391010913ee35c857720c5124e396848a88eb017c5898335001e184c530434d8daa355a134cb15080a017c8e48c3f1a35078636081e104b5063e1be844309263adc0c7912683c30df46d9834d1e0a3c9c195804d03c2412c03580870562130c24f906309f609a46c141e18c4a0df426381e103350d361a6863d14c10d362008fa30d720d160708344837306e412d81d515d61be456c835100be2c4c04b8a6106ca0de45578a7d003b1e34312849f012e1fd46718679037a1bfc23a84c7046e00741a644c7898e02d237fc2fb092a155422146f980be2c4c1ba837714fa3e9453040858e6e0212376c68500c220720dcc05f16262a5c1b5836f06b20dc453e8a610d822abc56c806f80de06e4173423b80de06e411d42e78e1208ea0dcc1b905cd1b0657581d580be0754589469785f6473a334c05f162629f42e68a610cd20d441b78a97122614a2334c05f162617143c48aeb0db633e4587465395f6017c58985c519ea2baa320c3970e0646e231ec05f1626184e2e68afa8577158c11f875921e60d3a12dc05f00a22c4a036c3cd06020ebc02f8b1306d611840368b1723f605dc67888d3180204d42358469057a153c16088350a1e241c12d89570c82223445386530636184c83a81af03623b4a12dc05f162601b458b83af08c247ec0bb8cf1079a0dac4698c01026a11a4160846b057a1e2431e825b104e224c36d85c5161a2c3c67c8aea826b0f3418088c1117e223c453831b077e41d416381830152053409a425b80be2c4c0368b17075e11848fd81771802234c67883cd06d60af431e825b117e11a42a782c1109e220441382eb0b9a01540da425b879a0c0444688a706360efc83a8111058e052a0bbc3cd06020dac4bd89791302223c40588a71022323c18d8789077e41d423582a108d2096c0a982bb02ee02a4603406d875e) (ReplayFast.packedGroup 6 0x441d6449d80222a1a240c011163d11e600889c288df0044571446580222cda1d4c011075111760088ab888af004459e444d80222c12220c01115e910f60088aa0886f0044535443580222cc220cc011165110560088b4a830717942f581831ef10fde55185fb15310eae008818d13a90e8e79485be87373eb483e439980222cf45688b2b24962a22139c01104e50e563849234871b04b4243435d80223f1c55c835d15c5024e4ab86b105fe024c27b88c8850f004481842718ae613f20d4c0111a350646288894482d7004436941238eae005a073c04b0e120e2c3d08579225e084c34086790a0605ac29c82e70c6d022600889c3159e2cdc098812d053501761838eff1139008e24e87b680231974008401b8e360e0a008c7e303223f0c02e80e7237a3f2400d8123183602240118011119a09c46924103802646a2073cc1b1f860e5400dc4150035013e3d0803c8037013c8c2804f0626048c3f18e070206006a027c04f0351006e0c8828700364742027d1af01ce1054601879903223f0c60d801100ba02243b089f523ae013a1c1c6a50bf217a2146c79b00790a1e0c8801b1836022401190931e21039e3f180e70321048e60d87e303220044091897b1f86306c044828d0045048e3f18c1b0322006c576828715b6048c53f8373111e02240118de5020e2bf444c8dad07062a645cb81e912c636a458c428d851a0172091c1231ab509c6009897882471f8c0c8839b18362bf40448023071a0e64138812287370e6c37a8bde8737306c57e8287020e0224011805d0fc60644008828d12f625e444c80131b5a3fbc54c4395811239c2143c7e3050d0d2e3cb82ba850f306c531834b050e2c6c90680892032008a1a5cc1b237a298a143cc1b14c606443588089050e225c6f5918e850f306c53180890046004c20a8a9884f304bc1e1404f8112008c0278307176a372c73a8b9084e32a64009889683c725ec1388caa82c71ea401e40898cba1f8c0c8801b0112058c56a411583c6495a044c0890d321e9c0d4407d80fa0a1a044c78501121e8c15d408984f21184044804f08520e544bd8899022a058e3d38e0700e904563d3807500360224027834b0f52269c5788115005e2a4c60d8162872b1ee41a580890f4e1efc27a9159072a00420d4c7e303510d9e67c807486971e740c887a700ea33e41a5801b04f10d2e13c87a30f5a0d2c56a87a9007a0224027805d06ce2bb42fb8f4d12f22f8c6988c8915250d9e3d3839500e90d2e4fc91b4868320fc07b417182e23ffc1e44263891e2b5a0f5c5330e4106a603a8190811309e418b8e07011104ae4ad8419079102263d387a3075e1ea47e4879d1836064400d805d011204545798a79134e00f42fb8aed035204ac8d78a928353006c56a8df700e904ae64483e306ce259c66c8bbb118a1cf40d485e70bca0fdc131812b0a1a07ac2cc433f860204bc42c915085c700a4015832085c3008c56742bb80ba2cfa14dc50d0a0e2172134c36b1e5d096e1a584371e39080e2458cba83f71a3c182843c83af14ac3e941d5845e075c0068c92814f02ac05341b988461ad4232884709160a6c43e418b870210348b2914282f3108c28f866511a5042e21a8f3a810b1bcc5b8408386fa0d1a01ec25b03aa00f2036c9a51cd5017e39685d4807b2bac01e8cf5161900f601e8aeb1d6a2c540dc805f1626020c0368b0f15b2198c4d786d70f1202140858be70e5e1cb42fa85d51cee137c3ee8b170f4e47ea085c083007a2bac75a8b15010a2b641e9839a810b1a6403a406d95d600f467c806d1d6a02144a78ca8810b00f45758eb5162a1bbc2bc808300da33e40638b17010a1d1c5e3408580be05e4589406d8dde01b4041803d15d63ad458a8cf9018e0c5c22b406d80be2c4c0418ad9155e0d7c5758cf9161a2bec3588663135e01b453e863d010a2c54359895d12aa25842bc880d17762dcc40880c7162e14746a287bf0e5e137c60087370e5a1c8c3ba84eb0ec60b944298e8d1c4e11bc0da810b03f5031e2bc87dd128d021601e8eb480db15e401e806d1d6a2c52036c06d162e1f743a78d211a2501b60418aaf0a3a01b402f808316262b6457d89af0b9a16e45308fa5152e481c001406d81062b6467c8b0d00be2c4c1af8afb135e0b842e68a611f4a2a5c17f86a10bdd00f60418ad900be2c4c57d8269162e031c3298b0d007a17142e6892515d6298453e8fa5152e01b456287a702f100f60418ad90c7609a458b80c7010a2c3c32986ef0af2017c0c5803d12aa2eec6258aaf03aa2bac6a582030abe43dc00b8d47069e0d2493a81990686085e06a80870759080e377805f1626397c0bc408581062b641348b170c7602144aa8bbb11a635a410140b5842e02d2042c1b900be2c4c0428788818f2c540418ad900be2c4c1348b1715f6031c31d85c515d61e7477a8ac511a601b44c08a9710221be41d5426980be2c4c0418ad904d22abc1af87dd225e2bec01e80c70f2e2c541d1864512c220444aa8b7312ae229c20e82ba84d344bc57d803d01062b6402f8b130f2e1e8c58a8ac500da2a5c7ab8a7d0a52020c56c806d152e0f4c0dc805f16262bec31e8be70bea23d413442d38ee619c43ba42bb860e0f4c6938dbd077e0874171403d85760b4c063803d0f9a245201ec2bb012200f2170c05f196e2c4a15dc19f0836))) (q (ReplayFast.packedGroup 6 0xebc240863f08ca1c9c392868708f21f0c4c0881101121c7c00d8283050a17f41c184b1076e221414088f5086e176c0d883732335022646388a70aa60aec2378423090218fc23287270d0e11e438c85dd1d0a02242ef83c7061e0c3414d408989020aec31f846f0846229c2ee88c7075e179c0448f70883f11bc232855305761a6414387270e4a1a1c24084790f3a13dc14682e1084611b43db85f5137a173c45388c7125e148c3e189811022006c38c85dd1baa179c742845d025e022441083bf079a10f485587cf093a107c21b45dd8f02178c1e3401b8e3e179414285890035148e39e873f0e2217a4282c12f025a210a236c2bb08de1e74170828d09ee12041e587b5050210342e184230e4e1c9423c88a70bba121c13c846d0f8509e638982790de511b64c088110e4e11e439284230bba12c4442892f0d0e23d429184370a0a176c0d8871f06e611b414182ea8bbb231c4538e85025a48aa140c2bb08de0b8421187270e4a1a1c2408479087a0c0414085cf114e0efc83a87130bba3dc22e7c2bb08de0b842e184808503108c14085c392f232c2140c301114e231c1df907505020a142c4871a8aa71a643cb82868617163c20a408985c20c3404442db918e0b6c28685e485b7231c4648525061a1c6a15bc7970f3e011c16d82b706161d6c04885c300a10c2e023879f0f2e0b6c15b830b00ea154a2e1c7dd1a25154e58380c720510c2e02382db0aa61d741854553808e0b6c2a9430b8616005a2a9c30b002e11263748f74861748a42fb42b7850e1d3c37f92610dca3dd412286a7232e12bc15b8017149a01ac06b9204856f157c2a98fe3056d0b6e22887c90e090ade80186e5232e23c2084d2290351011e02385cf018e2a62023c79f008e2a6c3cb8f60808f2a74084843d0f3e1e8c2248797008e0c2c2e142978dfa0bdc9108773052e083415b429785b60a5a185c1091546427421e8a91151e1e7c54f868d009e18041ad8d0309061b6c53885d301ce29520c1c8c70612252c185829b0305173e311843c895317145494449953210f42e785c28213141c0848449087a138c83044498fc20424223873b087a005c54a82f3250a414219bc38505f631b4254849a8213042401b8a70821310f4224845f066e1f8436d8a9d0af204248978fe288bf41943f28362889310f42249065066e1b547c787e124cd1126224912f1f1e15b47a94337951a00dc3cd895712aa2dcc19b87a309050cde027879f153e29c43f0833708362a542c188c912963a9454e86e50e9e117c7f18bfb1a260a8c276c4ed0d4d0cde027879f066e2e0c10e8a9d0dfe3a94464858315291e6e3c4843c8e77111c3ef843d01221d546898050871f31b4271801700a207143f0927f01410d6e2be8f091c6108e65ab845d06b6127210cc3011afd07fe1228b7a820b2b5c23786a500a2173467c857914b62534025818d0a0613340ff8fa300d607044ec80df071e19ec0ce90f7020a0bc410c873a83ff2534274804b0af2352c17b823903fe1dd406a89210c69084e02886531b92084c548837114b61c24025894d0af23bec2b084e51a7e487c352827b1f46453a3c9c1c10c3a19ea330c27b0c2e453a298c6170b4d060e3c08182834b1b9429840ed834a03b203bc6e900ed06367d2818c8bb3176433047918bb21eaa31bc5d90c6d00f668c803c827f04fc01e461f8c3e00f209dc13b0079195e32b803c8cab195401e461d8c3a00f230dc61b0079186630c803c8c2f185c01e45178a2e00f23c5c7a500790d66214886284930d641244649805a20121c8c72d0f2500761c8801c81db192407641dd8dde07722b5c06713f911de23b856a8f0f0e1c6994785a4a211023bfcc5f08f113462be84d080e300a4038476f8df6228a0b0c52b02c1091e1c082468eb302bc7ee46f78056201a203c7ed080d047637b811c8e9300b4401473b8dee48fa39cd05b0899050e22181428c671bbc4c143258fbe0c921a9c3530c6502be3ee80ae8e0f0df489347058ea2322a380c6e91b410eae1d584148dff1d3c7ce46f99142106237ad13908690436086845c8da70a9c69645f98f3e17e2360d02b08ad1a9671d846e8cef425420c424384860aea339cf0d08ad19c66d582ba81f303e423746699b721272109ca9106e2296c0288dc90ca60d440afc04b0426057a332c6351321057e11f804b02bd17ce2f9803c82bf1bdc7e591db1cf1011e7d8815f15220ddc52a8dc90ca6011c0738f98808f2a545488ff51b92194c023803c8b8733d4549404786ee29540238aa501cf1c2491c87dd01cd011e54f89ad12f632fc02585c309ae011a2e1c7871959057e54885c306ee29546e4850722b6012c6cf85791df6140c32a85590ac2487c82685f30cf6057c03584cf00e9170e551845706d62b92039ca0500e625e2008c0110b8519760088ec48ba300442e842178022085a2a6c0110a99194e008923086c700441b14645802221c231ec011205d184e008889e84bb004412e401f8022007a07fc01101fd18260088e628bff004469545f9802222522dac0110b6917de0088c688acf00442b345bf8022451a2c3c011226d152e00890fc8a830044882453980222d3223ec01108f914de008907a8a53004484643a780220e9a28fc0111ca9077e00881de8a3b004460e45078022274227dc01113a913de0088c74875b) (q (ReplayFast.packedGroup 6 0x10f44478a2c83cf006c00881d105c211743cb82bb085e05b422087f5051a15f412e85210a5a14ac02289b50c5a0a5c24e836116e225ec4748899097e168a0e8c79705761cdc32e86e51f1104fe3898b7081af15f439a8603025a035c45488fd078e1c642f540d78afa39fc42c86950e2e1c5438d91b680bb22a44bd80d680230044329843d08ba0b84237841d02da1104232805d050e115c34c8013117e25e4077804f0afa004c44b872b0d320f3422e841d08f22f2c10e86ff086a16fc346822b2252086444580cb03ce2e4a077c45708de117423c82bb054a1aac447847480bb0a34170846f002210f41e6865308ba107412e816d0882119423c857d00ba03bc21a868d0a9a184c19f821910b2402c491888b019622a4116822b16fa0efc0f482a70e2604fc39286a100e2121c35e84d90a5d04fe5e7841881df0174128816d088215f4170846f002210f41e6865308ba107412e846508f21ac43cb82bb01de37a48948859201625e444588a916fa0efc15381d10e4a035a077c2e108de004421e83cd08ba107412e84650c121c5c73583bf03d2498c454405d82da11042be82e108de004421e83cd08ba107412e8465093a017407784351cd607a45be888b114a49a489440ef8d1a45d202ec49d088215f4170846f079a117420c86090ecd004622e82e108de107412e816d0882006c232847900ba0a1c20c86090fd21e5c14687250e4e0aec2be8859119222a44bd889701ae0f2c3db862d01de08e413982dd043a15f40088c6681df0bdc60640d787820efc097812d0e260a0c24387c50c9614ba02ec2e102da1104232805d1cd6035c5fa849c80bb083c24e82e102da1104232805d01af1174237841d086a16fc3469175113215f44bd804f0d560aea02ec46f041e08e4104821108ba0b8420e816d0882006c331846508f215fc22b872b0e520f4c14280c7149a0aec035814901ae122c428844d0af6017407580ef227647743658601027d017644e805d11321c3c4bd8b7083fb12dc67741e783fa21843fc41c78c8e11320c9c56b081905b600d8cf5050e106475a87e90c4e30fc3ce85790b4e1a0c2d4816d05c21334261819300f201142068c0b038e302415782b308de10f406a849d03ce1dec3bb86c70ba10b1652691971f990a1637281470d4d08f63758753047a0bc436784ed0ee908a622e849d06a20d841b18437149a471a0eacbf50879073e3468ca51ade3f6411481d480fb0b1403e41c984aa1aaa00dc415003633d420c40898daa1b940444141918a3a2a044ccfb0869006e185801a806b0db421b40238af6113200dc5530d320a1c232844101121fac3ce82e1039200d43db89bd05f2006c12e8301087a40cc1be802280371a640448441050e1fac2328553039200d43db89bd05f217d43ce82e1051a13dc15d87270e4a1a1c2408479028210f4819802306fa117421781cf0f8a25ec4bc88a7118e24bc00d88590e3217720e7c2f90fd61cdc377877282831a6414380890fd611942a981c9006a1edc2fa84410f3a0b8414684f705761c9c392847907060f5c24381410e7a1c4c29186f30c16240409788af078d05063f587b70c5e1e74170828d09ee119415d8687039e05042e141cf88f21e7417083d7094e0c4c3f587b7137a0be42fa828d09ee119415d8687050a073c45588a7126625e438f850b12210a16146828507621aec7b841cf85c211940e7850b171624d4499888912fa17a41d987c4839f11e4253848705c2119434c860b078e04c4097852f057217c40e786bb05362e2c8c885e487071fac3db89bd05f218bc2fa879d05c20a3427b82bb0e4e1c94343848108f20e741de849d03ee0f1418c8891111624cc45288c50036142c38c8382878b0d4424a841b03990ef615d8479028207321cec73d0e26148c8878382806b11043ce82e1051a13dc3f582bb0e4e1c94240847907961ed4202843d06020e7439b873d0e260e0c4568889006a2e1424e4383878a0efc096860a806b07dc38887130e7e1cf418087270e4a1a1c29185fd0916121c305855104f204bc4548383111e0ef4416825900690e7614082bb0e4e1c9423c839c877b246c44786a307aa0c7a1cec3010d0e073442d8859086210cc1ce41c98d320a1c22080890f3a0b8414684f708ca154c15d87270e4a1a1c24084790cba07241e58405087a0c040e6843108660a0442d8859073b22244988e8510421c7c1de85ec839b1f147b889790b12229c1e088d5077d072615d865d086a1e7417084f70fd61a6423287b70c6226f417c81c9011e02349078c73039a2e9c36a84f30e1216ac24e890908ba1e1c3838a510be107263f587b7137a0be431884350f3a0b8414684f70d0e107c0488da70daa0e7423e81c90932328c20d843d0602170e1408f7088fb40cc1c3843d089a1254180858322550e763ce82e109ee11744d089090932125424e839d0391107e3f587b7137a0be4318879d05c20a3427b8687089a160c20f845d08db09747b9441f88864022044c699050e022414643b78d76129a044c699050e110404483738f3a0b82140c583089906c621e847d0a3e264424e40898902154c15d846f0b86154c15d846f0846120423287270e4a11e404488c7114e18fc39e873f0e261c4429185fd0916154409785ed0f020f1a044c41f0d320a1c3d9892f118e154c15d846f0846) (ReplayFast.packedGroup 6 0x54237816502db013c30d818b0575059623284350d1a1104226857b0c760054237847902920aec2ec865d241e1dc437d828708321c94393879d05c2108c16d8f6e8293006c3cb912f050e1d5c00240cd819a29340c180cd01ae006c0b682bb0022013c034845102921d5c00b806b02ca3f040d4406980d2019431b416d8306033406b8457089a11042fa801508de004400d8465016604e40b68873028105b6008801508de119422b80b30f7215ec4b3816305c217fc387865d225205b20c5c4571ed205060b182e0816715ec23c86471ed20b842b3818b087a05041e583e7110e21140f08979118e3e342f385e50e2a2324059813302ea171c00b843705ae0e0408b832c83c30b3441141418c8e16340a087b08317191c1f18c890b1a05060a0896681af1a64220844d0af617d400a846f0022006c23284790f5a1e5c30d862d0c561e7415d829905c2191c211818b087a0f3418080d703aa134438b8901115e0efa0c5c18b035103360c18441089a15ec2fa801508de006c2328479050e106430487970c361c9439382bb0c8e07543ce82e108460b6c180830f061a25e43e287130e7e1cf429188fd120223a445780cd078609e41c640cd8af60f441e784a70e92154441c85a301da03320eac85911fa17943888f7108460dca0c1c0a7003505b621e82111cd505263ee87d08273186430e806a824f14042b08efa810b104c2ae853a802b0214220801b002a029e31380a6802b006c00a904e814f33d414340858b1e0054042801a802b006c0088015050e18243cb80a7086e1e74170828d08321fd42268583024e110c19b85d9093a06f40ce8bf9069210f41a88301225207dc445831919a20f2c61f8440824f10dc3ce82e10fea15c42aa856305f63e2c24e915d0f6e10f41e5912903ee0db48fb40a7838a00e61c38038808b1fd42bc86fb149a1dec0f68044802b1bec008801b0fea044c00a80a71aaa005a053c7f50cb6483c00240158fea12ec0d081bd033a2f646a38015073e1aa200ac23f0029008e3fa812680230044011816281131fd432b8f7e80ef15c432a867e806310f43fa845d06c60d5c37e82fb086e369c0f087e480470044011879d08ad008e0b684410afa00441d7845d0036119423c80750e56180401182bb03aa127405387f50292221c42280890062070c0de84bb086a089c0c189230d8a135c2bc877b09f20be48d1403188ca11740b68011075e11042be80750e56180401182bb03aa12740a48479110e211404480a70036079c25d817500ee231c22686470bce17940998715006101de43780a70036119422e816d00220ebc220857d00ea1cac30080230576075424e814908f2221c422808903ce12ec0ba86b10ff223cc40c87f50e4615e411486df0ef60b9409c8437004e01dc5ff8265087a18ec11182ff104207f42f241398fea15e43bd82f90976041c526843f07e601ac24b813907520c9c79e829083cf119422e83af0afa180415d849d01121fd413883f30aca001493f875e811311e43728089086a060c49141498046029c00d81d500ea05240f3821900d608b437d82718aee1fd43bd877105e6483c00b85630ac214d427c422d8aee1fd40de81c5009a1bec26780050ef609c41798561002d08663fa82f9041f15e467641e78292006c05387f500ea004437284bb037a079c270806a83cf293403a40a783aa008c15d816d0882180423280750afa00441d7847908de152c11c80a70cba1c4467784b703ce221c7a483e712da1b2c47481530b45079e39f86f31046193474e40a78a9611bc15d86010e5615f422e847903ce28c43df843507ce25ec4bc8cef110e23a444c88c7061212dc42285a3014e0a6c5d141d583aa11320f3c2bb0e56117423c846f0a9628c43df83e712f2221c422818283ab01d401182bb02da1104232845d0036191c0f3820f086a1a340ea86470afa11e417f83590b8e3dc4237843708361f92107c2bb0c8e1104300857d08ba400c21e82ff0b8e10dc0fe85e50e2a3dc420d87e50a9507f622086010e521cac2be88fd11d239fc42c869500e207f20f3c023057605b4220860100ea15f4232845d0cba1c3c38890030bca10f48e088fc80471e8c008c16d00360044011812f8af2427c897808597fe06a2011c2bb025e115c143801104ba0b840b6845d0036119401181e70dca12ec04286930d2a1c3c38b86e5085e083c5b841fd888207f42d1420f888211e44bd897911d2229c1e383bf029e1ebc3538887096e161409fc0a90b4502160ba84790f062164457897b027e10bc1e383bf029e021444341e780460b8422e82bb085e119412e90730869008e0b68023088107461ab8436825f0974170816d0882117423281d10832182414681e70afa04ba0f3c42f069504be42c897b0f0622bc393872508f2079c1e383bf029e04bc2438797010a0aea0f3c13f069507463d6801100360974170816d0882117423284790d321e5c14682bb0afa10bc0e881e7086e071410780d70a4214b42958045080e0d4410c8717027f21644bd813e843310bc2be84791cba0f1c098812f16e225ec4bc88e9113239fc46383090b460ce42cc84d10b720d02107c29905520a7c31683bf0666229c31d8f6e83cf0b8422e801100361e5c15d842f0f5a0a3434c825d02da1104232847903ce035c14c82a9053e18b41df915d1152))))) (q (q (q (ReplayFast.packedGroup 6 0x11e432e818b1ad225e45f18f490ff20004479849d0dc632b426b894d0351000622684350df615e434c846f066a11e409d800b09ae171c000400b85c209446b4897b08de25e45f18f49111e15ec70687290e561a6419a847909f21404267804d020e000426d8165087a150428f830300e20c1437b8320800335a44bc8be31e92221c41e897b11de15ec70685c1000202c421680f4801300f4232801b0022005403e805d010a11bc19a81150fba0aec32e80cd19ea110422b82bb093a04ec170844d0e521cac34c84350d1a11e42bc86fb0016135c26d84dd09f2042425b84c511d2161c0b486ab12f22f8c7a487f9107200242cb8305014a317421e40098af6002418181630c023d8a0b4c2bb08ae11e4215842d0a5e05b4443400b88f210d422b872b0e52113415d818b0af61a343628225044205a40848587000210b4005818282d30aec23c84570e561ca40c586c5044215ec32781691c1a02c40c180008317249c65f897d128204220c1c2bb085a10ac2bd84570d1a11e40b68887106614bc2c283e31282193c284897919b2166c426416d85760b8422b861107ce16340b1400b8af61ca4395800b016202ac0b481090a5e23a44658887097a18442d141699282193c66e40018e521cac3558cc912f625e44c088e9197e2f8c40886c51e92095c12c8221110e018c23488330f5e02ac00085a28277113421a868d08f20f4c2118cf112f625e44c08cbf17c6204467a84410b0e3d24187830d110e161488d84db0d8a095c12c8468819b0aec22b846f19ea1104066813b05c10336226876f0a82033209dc6fd19e225e40098bd50879045600d807d1ced03362dd8162817b33d422040b397ea15e44a4408588ca10d4346846f0f2e1fa43db879d05760b8432e828d084633d4220857d089a191c7b8830110ea10f202ec01b0022005403e803d050e0174042843d0ae21e5c15d865d0fd21edc1e5846508321c9c39284350d1a11bc23c879d051a0b842118301039a026631d8678810b15c404887e90f6e1e5c3ce840d0816116c04c826b05fa15540428776813315c41bf8347059e15c413682d080bb00f400d8015050e1fa403e87b700ba1e5c3af80658af21ddc3b882b30e120bf202ec01b050e01f43f48579011a1e5c33c85d9051900f600a805d050e060c04c86e50562006c008818b011a0454066807d007a1b946778579018e02f43ba403d80ba0a1c0c18099040e0834372919700ca006c00880150316023c22b807d24c21d3c15d8cef19c200f422080b302d2195a059c01b0022005403e805d050e1b940c1818b013201948cb820d040e49843a7846f08ae023c6778ce1007a0aec24e843d0a3e07a423280b305c21e442118b970be6222c09488a520e900f60478ff9008604ec01e91dd0be6085c3c88567069100f601e81010f2104ee32b8199034204ac3c840998306006c008801500ba0a1c372818b011a0454066807d03261d3c677813b0ffe01ac05e81b7196a026209dc01b0022005402e82870dca060c0c5808f08de115c066808d022a064c3a78cef19c20aec03e8465017a32d405987910cae17cc09d84c9007902ce220808f02c61804059844c817b023c67086c9017a113c0b683c8817b1e4432b85f3027602f40cb834e81333fe404c41938dca062c046899105fa15e43ba418b8c6a26447ba80170ae2459c3ba418380ba39ac143416d832a0d3a0b4c1690899033602e82871cd6006c008801500ba0a1c03e80cc82d318040c140cd99de029c0478ce1091a0ad467780a70dca15e45268c0b00d605a49028209196a318c0ff84f1075a09dc08f40a78dca046202ec07d002a006c3f487b7014e110406681930036029c220828d002a01f43f487b70f3a11342c18797057611bc1708423079633d421e830108ca11e420c86090e4a1c9c02e40cd8036029c220828d002a01f43f487b70f3a11342c18797057611bc170842308ca0f2c23c8e7b01c2037c8bb843d081e39ac180829908321824392805d90b20172053c0a70afa0a32053c07d00361fa43db8015014e0ffc15a840b05660b84735843d083218240668c0d093903365f7846e814f006c2bc807d00361fa400880a70eee1dec31a86c720f219fc0cf8a48814f006c00a87e900fa1edc05380cd05e21d3400b40cd803600543f486ef21e9029e04885710ea21ddc3b882b30de20bf203ec01b014e01f43f48705003601f430d8627088218b423280cd057617d400a846f086a19740e3868d053211e41b9857d08461f144bc88c709a20b6a03ec01b014e15c400a8011050e01f404887510dca40043ba88b705f901f623284350d1a033415d865d08ae1ca43958015050e006c05385710a7a17d4237801108f233d422085ff0212058c2fa85ff08821bec29e809100d215f442c807d0ede0bf43ba85610a0213e402684cf02cb0e048e3407d88ae0aec23790c3087a15046448305060616d4518896f0c9a10ac499807d003e143438f410992da25ec0e440cd8036029c3ee87970eaa001414340a78036029c06640d78dca462c73540cd819a004400d816501ae1e5c897874f08920a1a06bc4650036004400a846f019a18ec0b68441089a15ec2fa82bb0bb2067c0c180d70c1207543ce82e10602042421e418388ca110400a846f002202cc22b416d8bea05b20b2c01b019a19b4337863b0bea) (q (ReplayFast.packedGroup 6 0x1c3dc86870426084414a8a5d0a8e2ba2109c467152500e609d820700ca06a40e28213007229ca109c13b00ca06a40e2821300722aca109c79d027601940d481c5042600e455b4213827606a4103814b0016084a0a5c13b00ca0714109814b00722aaa0a5c14b0421084e03281c500722a32108c57d03ee1b743438812841b396c3e9420780ca00dc09d41fd80ca101461f413b80a204ea0f6c1bd088a126a0f3ca5d06e22a4a08dd1170cd103e62be8d90813336dc31088c880e307e41ef8b7c80cb1e5c032402d95aa2bc4555809901b6079a015c02d005200ac640899680cb019420a879900e20002045d0b315962a743b187bf05824402038c79900e2019482f407180ca1a94038828d01161e7407c81ed0afa171408d90e91602462458141ed80e21fa405940f980e2022c3ce87e900ca2b045789157084644844bd8981101620440428a7917ea2a4c1649100810b0dd4733407180e2019435240718f3a0a340388065010a03e468b857d023625ec42c814b8b8a43a207ccaef15e22a4c8ab86d7032e33f489040858f3a0a34038808500ca03e408d897b101617140fe812d848e06a208dd0b90c8e2c0c56190a9160103e65778af122ae1b5c890897b101624943c48a7906ee091c52e409995822a4c8ab842302ee4482038c08500ca03e4352828d0f3a198c04c812d1b92046c7d7842300e22a3a096c663029604b408d414b86a2057c0cd411b8afa171454a8e8721d22b0c1e68de90ba6216445f8979115244042358cf1180241d4160814a813301945608423013103e604280650d4a035c146879d00ca03e4432828d00ca1e7406b80f9023604b621190be823701943ce828d01ae03e42e2857d13562c0c7438ac303fa255c4aa88c711921c9c5dd8c490e4a0c3c678889b18021cfc3798543090e165c09686030a1a064a07ccaef15822ba453c86dd1329035e378809480e333043438edd0dba07dc35989570e4e1c9448c888d1cb21a8c25c80710c91027e1a8819b1b923f2c07e866481332bbc57483fd12f6202c49280f914f102163cc80850001024e39b8004810b1e64042809900ca024c82f4099800e2fd40c14093812602143ce87610fd201942bc86fb000a1dec39b920f05ca0b545bf80171302158c40886a5107633ca049c085011701943f481a90af2001406b86350c5a022a042c06520be15e43f48065010a001c71d809f023625540498bbb0c361e7404c90b88127001c4aa8bbb09ea0654323864b13562ba45568b010afa10a4049411b83da1e1204fc065010a1e743b0848302360a3404f81fd0b8a203c579868715dd07f639c8afe8237019407cc6ef0af21fa407c86350ee1027e4ab8955114e2eec04f8a0c81f31bbc2bc81a9009625340dd850309ce31e43414085851a1e743b0808501f23eb40c190590f1223fc7b340f98f3a1d8404280f900ca046c3df897b10161e140f6835f021907b63c481478b8a172c869411b8e1215e43f48e08810b0aac2bc87e90dde0a8c00b8065010a06a40dd86830c5a1ed43bd82b122c20cac08d8503028e31e2042c2ab0af21fa437782a3002e06a40258397037648943168084813f2eec04f819483d33ed435283751d5d079e5fa8a7883c7192c2a285e483c30d7c69341d58cae005a0e8c663104d06460c8874480cb1e6403241cd88460f3418083191822222c1728bbb1e661dd20e4d1d3166906de18086bb0e3621ec62784a68357135c0d5416780a20002032c00100a21e5c0b3828d0fd2189c75a85790d0606ec2ec8c3f0122158c03241678fd2189c0b3409f8c8e2b5c5618e87079a108c89485e1013d068654a86471161066e1098377226106660f48d66832f0dac109411f81d606ec08f419581ca47aa0b3c5791dca1a0c0b385a883271e042f5418b898e01aa0c1c23916b211ba0b6c051075608e42374141969e1304942411d848a066a07ac797167502f63c083bb0bcd02c622e846d05c1027e87483c1158500f6275890280631c2413a40078ca60d8c01e80f5000e10f4018804f0486027c32280b10fd6115c0398140813f0d8c01b86528063001c018811d08ad00c61b18653000e03d405e82e10062006c21a868d0f4e1192018c0070ca60d8c07a8031003610d2018c007017a0b84329809f006205a667a8414813f1ac4003843d007a0bfc226858310b225ec4b680bd0ca60d8c07a809f04860bec23c83510cee012c3848037046a09f47a78481057207a414c81e31b1a1cb43218168817b001c226865306c603d401e843d013e090c3238072813f0bec3ef809f0e1202f20b4c4b1094e122c43f85510516361c4bd897910b21aec115882e8293004c7c1413b8f32000208ec799023904963cf800082471aec7688596823b001c000411585c204263d3800080fb1e9c170401b823a023c03e400780360d8c1288006816302c46be40f5807a41940e8843c819b012c381856d1b2e36fc6c040bd8fbe0bec6ae8da7024502160928a250cf900f601e808481630a7438482fb05be08d43a8811c810b014422e407d8e120bec048856f185608d201ec45d003741941b1865308be2ffc4a689050539004630b8b5280170c4c1b7866880131e8c568400180ba02f4004800105750026004801b0fba0522000c44d0036004400a807d007a017404284570b1e002431d84650e521cac34c843508de) (ReplayFast.packedGroup 6 0x12c42458487110a2144422800d07c60a94644889b085617ec2a8864b1a1215240648639036a2fcc09985ed0b0629ea064c1f7198e0c6418887810bd90036397872d0f12255c5f18411094e233c258888510d625545b98bbb12ba203448c8a77001a09240aa40ab8072012403280190b1e271c3398a8921462b943c4839912ae25544af83af123222344638bbb121e226c0a980ab02b600f40d780c90c7e07f20a9c0570a5614b429386a319021df43458689174617ac42480a90b2d02ae01c87270f4e2ce201ec0390f1225545dd889b12c220444ab88c7111a24644e3803d02b60f846728cc706321a8c055814d02a61e04181819308d6179c251842b0c9621b20adc0391136271c3e984870de64854411403d8072271c064803c8093012400c41558e5e1e244ab8be308221cb4258888505da129c467886b09161c8c4aa8b7317762574406891903ee003412f81f516ee087c3d785510d76192c361404981ca0142006c1f7057e0bb412f8233001a1a2c02440e58fea1bbc0a585790b4103260ad815d064100f601e861480cb05540648065032a00e454d80c900ca03945528aa300ea1a6c54a880f0f4e120a0cacaa50f1225545dd819480cb00e403286f1154601d43a38f970a0d01960328155807200ec5514065953629c435989551776032455281950072118454d8a710d66257c487895517761b740648a8d154a265c55180750e5a066c5f3806501362a64373863f1b0e05540fec2cd05e9066e01c85f502960fda064c03915362a8c06486dd14e2253c03a40c980722a8c064878912aa01d40cd878a83cf15e437787e683372eec55287a7034103267a080c91efa00e418b8aa282971bbc5a784ef009a18d43198d5702530bcc00b40c980721fd455180750e8e234204cc57d0131006e7a0801a80a700e481d40198032105201dc78b00e9006601c8019000e032420c814b086a1a14220843d08ae11e42bc819b007611bc2a0851f06d2127421b870901ce012c4a68587072a0aec28188a912da14f46df84e50ab20d6c31e872f191231e42f984650c1e04a43d382550a6d00ee0cd801906a20324220843d0832052c01b849d06da00ec029843680770aec3fa8351086a1a140fb86d906da10dc5ff81c50c7611342c3857b12f6215c48b888b0d46167c18f83cb0075076617081ab80721e9c14340198296032420c84350d0a11040cd81ab0db2127401b8039087a115c237854100320c6c5aa888b0b22215a00cc59d0b2a00620d5c039033615e4064814b083210d43428441087a115c0ec84b70b26167c2cd88c910ae248c4b3888b19120c7423781f7093a01040d5824a83b300e40cd814b0192106421a8685088210f422b81d9093a00dc2a0835b0f160a1a0ecc68503ee3b7c5e189170b2a215a0cdc0c9087a0c0408a413b86da00dc24e40cb87d618440658b5481930324577814b15e22a4c09d80390dae2bdc3c4895700262b04391882882d73a448c68be30e5e1cb400988c70c8e10441fe8487103a1afc2c284a51ed504ee549816b03cd0326064879f00ea046a064c865226603240b5814b023604ec36b90d282d7065c0058bff129a0a7448287e48277366c2bc878912ae25744aa880b1232249c5dd8c450e5e076486986850e5a01843b485c50d4a29ec3fa81c5008249fc1ca411b807205aa064d1330296046c003813b03363eb436b8a67166a26ec55a80c9100200dc56f419b827643ac0fe878912ae25744aa891917c6249c5dd8b73188a1cbc1268b770ba61bb4533411ba1d604ec08d86d72281046e19a81fd033600dc08d41fd8f12255c4ae8955101624645f18e59124e2eec622872f049a07642e98a6714a61a14030872d231a263c3b4886b14b608bc65080408297052c092803902960aec220843d0832115c22681fd00021d1c10380410d4a152c333878a840f00e422e82bb08ae11e424e80650d4a152c3b641fd8072052c220844d0dde15ec15d845703521ac40fe870d0e8e1e2c7ba86010c8e27140ba84e30a8238c4361896683fb00040a5c0c7007207f45498af715f22bbc4d386ef02961d1c103894f00822aac3528c5707d1081e01c8af7152629e436e80c30f4e2b020fec0390b8a44cc0fe82070e8e05ac57f8b091356076453d894f00820434352826305fe0f8c001859d0b2a1b4442c869d17cd076636e81f70436255c48c8be3111a3964397824d0e5a484c243874903b1084656b80031559081e01c85c5207a1dac0b541fd832e001c06d800a82bf0e2c0af414b80723fda09dc0390b7903d601c847a81b71fd417d838503da1992032c747008b1fd44684039807204ec0228064807304ec01c81fd027600e403291c9035100e601c813b00ca189c88387ed0f6e102403c40398f320004146820720a63bac01c80db01ea40f417f82070016084410940f5840e036c0058213029603d2109c79715f1052e2e9925b0f3a052a06dc797154900e6032813b0fda081c3dc803914f215e42e98a53038a2d3c10b924f0c5a3e2c17c927f0ebe0b6424c40398072084c5938aef01b61e7456440db8276036c59282171af5084e3ce813b00ca00e410981c5066a120c10c8af3159a15f42178bff0896085c31d87371a2e3dc210cc335090604ec1098007226a084456080db15e2085e03287ed169e15e437787648427425c3ce83350906))) (q (ReplayFast.packedGroup 6 0x1cb439789611022043c15e842d09be06141d1410f8dae1a14030809d0dda01fc1f3888521a22f9a07ac6d70f1225545dd895d124e1a14030809d12ae1cb439788eb02962a440a98ad68193009c012801b001a006454e8b35019222fc4ab87890daa03d430b857915be1bd41ca86550cc219ec87081a31fe103d60068027004a03244ab87890daa25e400d80190af22cd458086f50c8e012c1ca81c904f636fc314914e8193003454e80130e46098456540418dae1e244aa8bbb12ba249c02083dd1a39010639786d70d0a0184396881d0c16261a013c0370035009601c800d16661a1436b8b411546006c12880190f1225744aa892717760274013804100722b9438686d70f12255c44689191546271c0128b070d0a1b5c3c48955177625744938061013a350c064402580721a1436b89c7060607c4012826906321a8c0ac81d681931b5c3c4895516e6257449389570d0a07ec69b82cb05fe1fec46440418072094459986d70d0a1e244aa8bbb16822574493809d004e00e459986d70f1225545dd80c90c2e0104277874a819300e458383551359009e01c8b3316821e244aa8bbb12ba249c4ab89c716b62ce40e98d090f7e062434f88d9160e01842a18869125e26b40e781fa8037043c00d800d1f5a0064923895712322f8c44680f5151607dc064924712ae24645458fad00262b4c622895d101a11840b18b0903ee2f8c396872f0822122c40b88831cda173401340f5803603d4087800d248e255c5f18fad123231144b0881112aa23ac5dd895d124e006409a815b0d0a018404e815517c61cbc53d8a771a86322440e852f0cea14fa0aac88d17c624640fb8edf125a12dc0aa8ad682b72b7c54183a11911055e3fa874b0ee21dcc2b88128826b3eb49238957123231144aa88eb17762574493880d002604d4342806102ae29d453d815302c5055e92389571f5a257440689551776246462281350d0a249c030801309fe255c48c81f71dbe12dc7d68c4512aa23ac5dd895d124e055629881538d0a160c464830502d504d623080130b1e2a0c56581f7057e05540b1410f81ea043c09a414b8f1225545dd83a5090e0f9c68e41358f4e2a3a087c3af0036003454e8fad154a1e244ab872f12c220444aa8bbb0e5a2f8c4cb86630032163c54a810f15221fdc84e81a108463d2c2ea410f8f1225545388b730d5e2a345dd90510fea2ffc0a0863b08361f0207ac075003500f65ff8b4f02823e8c22182f90aa9006e01c800d1682428c5448aa31f5a198c00c858f248e255c4ae895512c22464446880d124e2eec408801b00721c345998a8921463b7c295868500c2027455186630b1e00f457280f51a862c1a07ac511127a1ccc1ef82e91ea21084067810f04cd00f601c8aa315122ccc8518edf0a561c3401e8ad1138e11841f782ff157610ec01c8b0705fe2aec3fa8141244d00f601c89c701ea083200dc0391666246476f852b0d0a2d04030809d138e2d6c0e98b391a121efc6678df90e4e062449c881f03f600f4418400980720022006c01b08a6003200dc00d018e006a004c95522520022082c583160d03d61eb889280cb00e4583401b807240aa006c039001a006c01d8b408037003401d801a80b3185c33d84a10be61e2c8f7922280ab00e4360401b80ca003400d80f504a2058c01c8ae5138e2b448568301079a05dc67888d3180204d488088c308d60b042a7888105d6015402c82a11dc206e207ac01b001a00ec01c8ae500ca058c1cc401b8036035601b80508187058c564401b80a2003400c861702950036032800d00362cb4061805115ba2bfc2c1864701aa1e2437c8039165626dc12886b10dc224ac0af885f156647cc21487bb0da617ba06ac955177603d44a790fa8187003400d8051007201c4595401b8072003400d8b410bf201d200dc0510af2006c03280d50f121b54061800d020a0f8c00c858f00ea1c8c397872d0d42253c65c82e502a6259c45e888b082211c417183190642129c182811110a9054e3588bbb16e6226c0a983fd0ec6092455641538f4e1d8206ac01b001a01944ab89551016030c4468075129e035401489a306a6266a06acbbb00ea253c06a8647042103563d38a0c8187006c006805100e31bc403a87471f2d006e01c800d00ca006c360803915ca01c434d8b070b06191c6e98abb02be489a038c03915ca1ac43c4895712aa22345dd889b00e2030c06a8b06818714b406140d592aa160c3238ceb0d8501c601c872700e22ce44a78aba818700e44b0881112aa2eec572825102b60f840ab846b0c72440c2158881129e208c59c401b806e00e400d90ca801b019400680c31659033e02a81f305d2250c1908471060a06d448f80ce818700e459589b70d62006403a870d01861b5457f85830c8e0144072857915ba0a4c0a980d50a5a149c7618c8882a72b7454081f3039a02aa06ac6470b0620ac39884110c0e24dc4b3858d127e272c36140c380722cac03a8a81018602ae3d38ac8801b01940068671015503264968ae6815700e45a08a8b0e462cec06180498f4e2b4a015c5c91645003603280190b1e01240558075001a1b5436e869b0e8e29dc4c98a7b0b061eec53986cd1cbe091427385cd00a2294c0f380d509560cec2d7400d8e5a1cbc358878912ae25544b0880b12322f8c44688c700262eec40884110056) (q (ReplayFast.packedGroup 6 0xb82077c46f08460ff422640df801206d421e84350576198c37d8cf5088206fc0ab8000816f002467a811b001233d489a800919ea417c0da800919ea1bec2bc803303f233d437d87f503522ffc08985d881031e245f3895d12aa0f744938bbb1c7e155a031c01312f238fc0318542804f041c2e9802680c7239442083d9060203dc2eb80b706b61a440914027802622fc1808ad5134e297421180268067058c06f843d001203d40da803302220b8400988bf05761b942bc8cf9089a110404085f50b8e10dc0f9846f02d6108c1c48062810333e42208657057604440fd843703ca42d4237403381be10f400480f5036a18d408882e1002625e445f889707b20aec37286b10d3211347eb845d085e42f46e58081086e03cc0f9846f16fe03bc6008033032107ee2bc8111002625e445f82bb03e611bc21188d31fe218ec88440df82c6037a0f8c94d09d208f400b40238fea008c1f9842481bf03d40da800903e22c242e685c514de037c57c41f181ea00240f88cf9226907c607a81b5001207c403281fb03fb173408241fb81be046a0f8c1b501ea07c40fd800881bf1ffc30b85a91cd647e406f8ba483f71b942bc8cf903f3431400988bf12f21a942118b81220107c60f881f9023507ce2bc87f517fe2d3c32b81390c6a2e9a0f8c1f903e207cc0fcccf9001101b637284d5235a01b20fbc7890b8a1b6c53d41f58af20e5207ac16301e9045653c8af30db6045207ac15502fa05540da866301ea10f421a844105c206fc3c58014837f04440098979117e0f64180847908de032c3ca842319e2230c2358c010e8606fa07ac155036a00242bc86fb03ea07dc029c05301e907de89a909d218a004c45f89790d4a108c678838908d107d60fa811a83bf1fd437d857902ae083c0de865705f2077a0fac1f1226a07ce00990c483e31fd42bc897903522ffc5a7863b02721ef439b8ba683bf04e433f41d9957e2b2c0428a7483af1e2c23241d384922ddc37984850a5d073e26a895b1cd5073623f8a52837303d40098ac0836b10540aaccf5001104563c4895d12aa249c5dd847e804b03c40aa8d690281002600480250f3e0172050c7dd088e0cdc3aa80a0804b06d400482bb087a10640888479004a11bc2a08114804b00940048111003201c407241b5804a00240da8419086a1b64000843d0576127403e811108f20f640dc803708dd04560dc8114839315e4384804b072a09ec6df914e836b002420c81b5087a04442378479057615040dc82e10f4e002400041b98602004c21188bf12f21f0403187bf0bde230c2a782c103ee07e433a41b78af213bc5a78e77009a17642af89dd037106d6004800100120aec0048025087a06d43c58419022211e4038849d036e01f20dac009083210d4386844d02221cbc396878b0f4e06d20dcc7f51cee15e469c84ef169e34fc0e1874b009a24741fa41b58b06191c342843d022211e417081b50602382c303880f0e82182a0dbc1f7002626640ef886f12f2181c3e087bf180200343268e8d0aa106d621e811108f20b842948301133225b44b381f110b222942c481b6804b002409280250012044421e81b512f2004c0ec41b58c8a11bc15d88d3022901ee397872d1b1a122a012c0250012191421e8019035e106421a800100fa1b6424e86d50576044403d845d047613ea012c0090c8a0aec2408419004a06be08a82bb087a0444039809b1e821172012c435021204443918024834f1c8c232407b8026225c0a486b7010101a603d81a7040619aa024c90d12f6190c1668048807300e403440ef807203ba073c03901cd068601c8790833700e486541958072098a095c0390255064e01c848e831300e419e4185807209ba0c0c03917a105de01c910282d700e42ff415d807211620adc0390969055601c902482a700e45ad414d807242b20a0c039167104d601c8aba822300e422b410f80722b92082c03914d903d601c8af681e300e459940eb80722c82064c0391681030e01c8416815700e4595409d80722a2203fc03915a101263e0820311c21542012c0390d0a10f422b847905c2004c491897900c2027479b807f0aa221fc1ec83010e5e00346c6860d12ce2d5436888a5029a420a006c72f0925002601c80091656114c01c8009165601d40048aff004a0144596800d00320124476895712f20e6c37c8579129a012c1ca84d7011e1e2c323858321f6170417380eb13b1012601c800916562a6c00980aa804f12440888ff0804b014400680270f12255c004802515fe160c596864700a2003459289b700321e2468489550e822eec1fe80371502012455991f31a8a03c4464404988361fd40a086f8804b0144004800d15360094013c0371f59009601c8b2b0f12255c00980c2803717ec0c0400980a2006c3cf8075004e006c00c800d004a002401c87dd160e173453685790e12012c93c81270ef244bc17b8426801300e402781050d0a1b5c023800920f9009e00d879f00ea00dc01c801b001a011c851802712ae491a013c03915121e7c59c8461004a1a1444687270e4a491c01c8b39138e013c4aa80090f020c641f783d7104a0eda012c0391fc9006e01c80250036003401380c90dae1e244ab8919188a03d455280130092409a07ac6d70f12255c12880f5021e2a440098163157d043e36b878912aa2eec4ae8927013a) (ReplayFast.packedGroup 6 0x8c564802b00a2009c00e8fac804f000c5968aff00a2191c4db87891a12009c39b902d0fea127c5d38fa3036d00ae001802300a2185c47a86f8804700ac580802321bd01ce0c686f480471bd40118050805701cc58490f100e62c2401580031612025c844407380f601ca03ec6111c6501ee36b878912ae24646228041007501ce5618051223a000c037c09720ed00d6217830717762dcc01a8a048093000c57885d3008f003c53340359e5a300401a403d80062b042e9800f14b100d60c3883080670f4c3c48d0312aa258426f860f1776204439788d319e2230c4858468805f000c24f87f506fa07b403a874b0eed00a6001820b04023e8c0c5402792c220444aa8bbb12ae2f8c01383d310e6108c234846b0c0e1814794848b0d69009e00180270082007456e40278006007456f401b82a2353200cc3130005004e3028607090e1c6c43b8288802310cc4c3400b8b9a0192003c01100a1001632884330f81000e00180050016004c001800b000e027c002400b80160014001800701b619a400c9117006a10f200cc003000e001400580db0052039400c400b800a000c0058051002706c43a3800080170144092805105760014240851d035d001600180130f3e011c00281970001001600d8013008e000c00380a1000a19a400580348037004c3cf81668027004c00d8027087a000c21b8369027611ba013c01b087a004c0018007004e147c24e808b0036044420c81a7003610d4226843d004e106423782bb00fa1a142118301101e1e2a013c003000e0d4400980270036000437d8b4f19ea07140ab81df01fa00e40908a4d1abd006e017801b20c100be0098003000e00bc6e4808b000600bc6e48013000e00640fa870904f618a40e4402f80362a540138cf50951009e00c80030026001c011c7f50079006e0098003001600dc0cb401389f605a402884350832191422682bb087a0444009846f02060b8400ac7a7034d004e20c801909020aec21e84790222000c003806f01360b842308685066a058c2fd858300361cb439789671b1a01ec3d88049062a2162004cbe31c6e3cdc376400380120494001400980a200240638002801300240098cf50235004e0aa81a900061e8c02885790046055400187dd0026011c3cf804f002a0e5432c84548047055402880130006011c3cf804f00121e8c0458015a13a1a9400a895703b20c0481e90d50d1a02141ad8a78802b2f8c718808e8027000c0928051000605540974005864a0e1c0e280a3225d000e009817d002a00bc00980330006044421e846f088211342a58666800700540178013000a00cc0da805303521ac4004869900061804352810d0b8a10a40c98a95031233dc06081f10096047a001c0f915262ba456a89a71556000c17f864707d21eec214888f1896076c7128252802b004c0be8013035201cc0178033002600140da80090046073c00a811b038a1fd407c810d207a34e45ff85f50c7603142e289ab152a0bfc04980cb112e25e401340c581f22a4c57482ff012625e44d6873711a1024e4638e29119101ce0178013006606a408380930ec205f40398111087a11bc2208667089901ce029848300e6191c326864b0d4a04344d58ac3152a2ba40ca82a50292031444c85b0812700240da800500da00bc009817d17fe18ec00a811b00e7043404985c5158601cc54a4093952601cc560402f802606a4049802f000a00240da86e5019a15e41558701023203f42278d47069e3094080834301a204ac35440cd98423ce41c58d0d1a9d024e00980930351030e0a680b787fa0192049c033005e06d4002815f001215e40d281a0811f06e4549402f836a00240028029002606a2014c7f5038a0e1c8068029011e050a014c6e50c6a2fda009c00919f200160028109002500160028033036a002467a913519ea417c67a811b19ea435467a86a50cc600bc01485b317ca07da014cae90b9a00a2017ccf501f2024c2d9896d0352171444c808b135600bc556409399ea03e44d38359155606a4045c6fb0af207d44a6804b071615840a2921f00d607040664063829615442958527108e32ba014cad5134e29e41f186db010a2f9c4ab895512c218144468bbb102248ec44d80cf0295009e0e9888680072b544d380031555001600480f5036a00240098033004e06d400487f5000a1e9c907402799ea435437d815719ea1fd423083af004e00dc0fb895d12aa249c5dd8093135a2c0c23f8a7a804f11841d780e90229004e0198027022210f415d82e1002625e40778027057602dc01981b5037a1fd41708111087a004c44b8301086a023c0048cf5088211342e38437169e2ffc0fa8039033a067c24e8e1b08ba0e1c090849702de030a013c00901ea009c0048cf500a5009e06f80f3006606d484e80271522108c00485790df633d454986011c62430c4b9873710221604234402781be03cc05b8175006606d40098979213a198c0048cf5004e018c014864711a61a92031c01312f222fc180909d15e22b7c859808b0c020d6c678871d05dd00a60098979060238fc4d8850f11ee175c3008e3116aa25b44b8802900c503ce00480f301eb33d482f40f381e6055489a40f3816e06d400480df19ea046c1ec8301037a1fd42bc84ef0d0217d40d4863b033a2d5403980c1021a0e1c09040df82aa431205bc0b701be)))) (q (q (ReplayFast.packedGroup 6 0x21644529268810b000c0e080d30cf6021417e87750c6a3e0409b8121064605ca042c091011a1762040c7930cae195431a927b002d01f62bc86ef0e8e32e472f81e724022eb203bc003000a400c03b807480f7000c2bc86ef072e012c4a68f770c66139c11880d3124101de0338051000a06a400186ef0af232e417b8fd1072e012c7bb8503051e12ca039c0031f460d140354067800a0144021805f00ce01bc1b34059800615e4377861701c6009c47a8079040a01641d38657056630aa037c0030af21bbc65c82c305660ac41d34067800a014467c804f00e9018600185790dde3e9402c80e30cae01e431a82f705a5013e00185790dde352c3a38d05009d017e0218051000a011c0d48003000a01442bc86ef070204640ff81bb01fa048406984e70e020ab2023c061008e017c0268633034215e4377861700b2009c32b8c7e80c3035c001405f800615e43778d4b1c5a0914027c027010e3e8c8b08cb8808f000c67c86ef02be011a021c003000a0144021800f0352012601b80e480870144002804300060df40538a4d0699011e070838103fe25aa021c0750077000c377837d03fe397c155811909ce010c383403380060774377837d03fe33e404a904105560854158818e805723d400140118006038462a40058022002c00880f100660274028802b021e00143cf81410d1a01fc027803b026a45d42c180648077002408d40338022002c0018bf500a2001400183970fba15e4384894d009649e428184af244a44bc213911280570044015800b000600b604b811a8057004402a401d80060e046ca87cf01c208240c08f1d0b5a132c88f4011803a004400280510fba02cc001401b8036000a00ec01d002233d40d4401d8006004400dc01b001d004622980048013000c0708d950f9e0ad47ea4005800a011a003c6fd005900160038033000a002459a8ad315ce33d457c86011a061b5436d802d15150026002800919ea4352004c00700660014004803b003a00ac0088789010a1b5401690ed14f21804861402d97aa000a015c003000a00cc0038009007600745fa802c803b000c55f89a315c2057404086db17ea29da008c42312ae25544b0802b17c62eec408887313621aac0088e3f1e5214b48f040098006001c01980050d321c345fa803b003a00b4004808503ee29e2004c42307a6255c4b0802b17c620447188873134e0022016c0070066267c56081d914ea18042be895712aa202c36d8be711ce2eec1f283e71362226c91d814b0a1e0cc4295884b027e04ca00ecabf13462b5453b815d0afa1b6c5f3878907b60f744ab8955101620ac5dd83311362004471f8131076a02642a14007800e417c00390d5000600cc0248761000e00143c5801d0db6017c4aa903d00c22fd40fb802c80c3000c5608a750ba6190452c405f97762dcc5bf86ab1eba1adc89181e1156d012600390d5003a1b6c02880071dd604b4001401d8f161e244aa8bbb12ba249c02886630066001434c8049003a42e42db8cac809300cc00286990f1225744aa8927177642e400e868d194a1aac03081ee803b429c5668ae1137e0072003c0070009002e0058104808f00ec08d4041899e323400140338006001401d803300a200f6001849f06fa2fd437d801b009a00f403384031b76360c262844309ca13f201ec0030df6354c385403b99ea001201ac0030fea0df424f8db30e16134c31291630b5a14ec04385150d5a110c1948497092a06f40944033801e06a2011c0030fea0df403381c30c3a360c03b84428037000c1be86fb0589001600d800501e201fc06480ab021e1b5c3c48955177633c4061878b02a500160028b0921e20014596801b166a1b5c3c4895712322b4c5738d0312aa2dcc2fa8003166a1b5c3428b090b9a29bc0c680e11fa616bc0cc8b74800b000c00d8005164a2b745648aff136e3ebc00e8fad0b8a1be429c8fa515dd00763c48d0312aa25840158bbb10221aac004cf290a5a20aa002c01b000a26ec5658adf21662c040048fad21be01cc001400987a61e24681803312aa00ac0bc8bbb0e5e0ff402f400580361b5c3c4895712ba25544b0891917c6249c5dd8811188a1cbc8c6801d218a01040048023000a1bb403e802b15a90076001801b0dae1e244aa8bbb12ba249c8c6895712321cbc62289611022007402080090046001437683dd17ce17d447a89530057108c26f402395ae2bf41e984231186074200ec00300361b5c3c4895517762574493895712321cbc6228ac3157e350c37683e717ce17d447a90768037006c078807f019202ac03286850dae007409a83070f12255c4aa858b1191007600d811b0006006c05580f10dae1a1403280c900fe1e244ab8955118e2eec02880230b06191c1fe89ad1192054c00e80bd0fea17d40db40238006006c02880650c2e23d40fe401b8006008c00d8aff0b9a003c532401b8046006c59a8b0915a62af434286d7060e1e244ab88c90b0600ea00dc023006a012400d803500461b5c3c4895712323114020803c803700d40118049006a008c34286d70f12255c4ae895512322f8c4538927177631143978061082a198c01e802b000a20741ee807d0f62006c55540358006008c01a8b010b9a011a01ac0030076014436b878912ae2464622804100de2b0a015c0351559009e05a80028047008c57f84390006) (q (ReplayFast.packedGroup 6 0xa016c37d000500ae070800280530cac0014025865a000a00ec3f10005006e1bf800280230e4c001400f8036003c008805280330dec56a400f8036004482f8003000a006c0288579003200a400e801117ea1a6400780248033000c00e86fb17ea02043808a4d07f201ac06e8f3d027a05c47d480191f3a156c8ee401980060fe469e8f9c801f003c5ac81070a3600ac01885c5003207dc5804019803218042be8005075e255c4aa880b11ce2f8c4638bbb036638c47a4889b055200b2018c51b0852438436d8a72805729e436d8af0804b000c014805100362fd40078005003a2d6400886990f12255c4aa8be317761dfc0158e31004a043435282a90852226c03e8c01101240f2015cad515562e3c574402580321e244aa8bbb12ae231c5f188e71016003c0838005075e15f430081b31c620aa4012889b1e9200ac016cc01101220ac198852b0a4e168c5d180a91c2100ae3c4895717c63d244aa8bbb113638c4154857d0c02239c0d988c7000a0ebc21590e11362018a012c01912ae2f8c71882a90afa180447381b312aa2eec463880b000a0ebc5548adf00621ff408589b100ae19342a888b307d900760018a4d02c9006e00b811b001e005c055801b005a02743598955177603240028163003a00ac0bb80b6803b00140b1800f002e02ac00d802d013a1acc4aa8bbb019203ac5ed8177003a1e9c012403b8006185c47a403180320aa400283af15aa2b7c554878f0afa042c4d887fd02b2053c32685a30bd605842a8402b800636543e782b507f601ca014c1630009008e03e8074803b000c3778119089e48a200dc00300a23e9400d905f00063e9438485790096140c4a684af18f2000c384804b0af2140c4a684af00f6091c7d2800f00b21a9469f810d024e1e2433d84290eea25840d182e5237d006e001807b1f4a051c014400f8036005c001800507e200ec0074017862e00160028023002e016c0038055002e008c002810f06ee041200bc031000a008c0f48019000a008c0188b590056005c15b801c8063000c5fa802b8046001401881e9000600c40028023005500c60028023007e0154018403f80a2039c00b402995e21b5c57740238006005c0028023005236c405780508053000c00780030046005c01f80508047008c0208017000a1e7c014804e80ab114c00b4041802e01043ac800280830e3c00b402b96b236543e78181005500d653c837914b9009e001862519f215cc48e80271d2a34fc104910d208100a607d80028047000c0bd80410d71005e00280170052008c5ac835d00b23e94001402380060014014816d002f000c0148005004600a400b800506a2014402a803500ce01c202ac0030fea0bec37887e50d2e1ae42bb877322da18d40cf90e2809f01d401ac13506ca0412014c017000a0d4401490b100b6014401a80030dca31742bc81190e0206ec07e80d3024100d6002802906a2005c858805100b6000c1a886ef023207fc0dd80fd0242034c2738e5f030900a601481a903ba005a014c017000a01447a0803500ee061200bc005002e00a40278055000a0166086835f0d490156001835d1f4a2d62027c00302da0012018c10f06be04d2014c017000a0144014805b001207a2014c00300a2005c0028029021e0ddc1238104805300a40d48003048e0142014c00300a2005c0028fa517ea015401486d714ca0ddc56e40298006001400b80511f4a0154001800506a22fd47d286f9010a013c01487090af201e42fa832b05ee0f2c01887750f62087439b8cde80ab299c1bb8ade8087000c05a80e3046e08040218078809f000c04280b500f200a411b804385ee00c2016c10f06ea027200bc017000a00b40828379013a00dc00b819b005b005c001802d00a9005e001800501aa008c00280d5002e01340288351035200be001849f005e3e8c31284011b06410c7938443040a16941278086805f000c3fa8e77004e008469f891d0d72412c79340178006005c028809701aa417c5a7801b038a1fd45eb863b000a00bc0018097007217d43fa8351038a061401e85330086125c222874b07721c82021c003079611cc66c87370e4231ac041403d8006025c01c80be802f000c06a8005002e008e0078db0802f00141a88051007a01640178003009e008c3fa82f305f2010c09c806b0cfa022424480170a2e02ec2f940598006185c01385a70b521334825404f8006127c3fa81c5201a010c33f861902721ae417c80ac808719540ea40338006110c3c387070482447a002c043000a00cc06380548077000c032811b0b9a1f3c0824033808600cc0028cf9023500ce02180530076010c0648033029a01fc0028055008e04d41838065101e056c027806e8077010c08d80430066001402a804700c20162019c04300a6000c0218005009200cc02f803b034100ce001803300bf003c0cd403380061bbc1be81dd00be00cc08e804d1b6a1ae48038086810b000c071805080ef000c1be8db30e8e1fd404b849f023a339c5d38db5051e01ac04385190e41019e801800280bf000c4a8878d0a2e13342b4861f0a75010e0028051018e019c0d4800500a2010c03b807d0dde017c03a8081a32e000a02fc00300a20014021807700fa019c02f87610af21bbc03a8a4d1cd61c040358209010203e404285f50d4a043481e90c507a60c1c439896d12ce) (ReplayFast.packedGroup 5 0x16fc659889711321d0445388c1116a3532006c01b03520014005800f0036110400182bb004211bc170842307a610d420c8685089a15ec02c825d0c2603fc2c389670ca2193c454897b1e920efc5bf800d058e154200dc00b000a000c010846f05c20aec00e844d0b06191c7b480ff0bea006c0214021800a0424002800b001e009c00b843508321a1415d82e1005e1104300857d089a191c00c81a90042097405885870e821d0c47e872f0e5a141429240218af21fd45ce80390042138c3a540218fea00b40e2900d007a07ac14789a518d6008401980530052017c08b402f800a0b840138017086a106434282bb00de10dc226858300621274017845d04ba10bc1b088e2805f01bc026802d005d00c601b80278006105402a84fa8007105400282bb002e120431f8003004e0a0407f4027800a002c24e82e10576120431f85fb086a10643428027086e018422683cb0b062edc4b6896710b22eec46280bd183d009e002800b001e106436c82e10c7e17ec34280310f7a3364397872d12f625e41ee8cbf118e129c45c8df90d7a1aec0f180268063001400582e10c7e17ec3a08743004f0014005800f08321cbc396802712f225fc5f1890f1c6e01a403b40278016003c396872f1e6e1f040e583910c1625c40d68ddc803b00143c58000803300140004017800a10640eb87230015003e002847880170444002c00b000a003c2fb8016800b003c0d48cf5002e001405586d701e1001600287a300f2003c00c8027003a019c6d8803500b50076013801900f2003c00e805b000e01e200ec351001e012c002801d006200946d880411e3602e40384027803201e40078027000e016a013c01906a201e40078005006200fc0268db100d6009c028401980f2003c2fb8018806b001400e800f005a0104032804b01b2308a00cc00f1f2600d43c48955177625744938957125e01e4007800500e601fc5788af9134e2b545749157208a2bcc00c923b194a32b44a08b471a8626b488d86fb00c6087426b85790a22013453c84fd11b6118c2628c93014a09fc02b401995f2006481a407f99ea01e201ac78900f200142308031006a01cc2e9807e806b01e4002803108c201cc67a803480ff25545dd895d124e003c00283af14de299c0e68a6880f3005c005c00f001500d60078005075e00d457c811515e101de006855080e71e9c002400f801e1e8c00240038756000a038c25b000501be04b800280d71c2c00140659e4e000a031c76f000501863e7800280bf11dc0014059848e000a02bcf5b0005015686e800280a70cbc001404fa216000a025c9b9000501065f48002807f36cc00140319876))) (q (ReplayFast.packedGroup 4 0x49400280010f4e0014005800f002200ec00682bb08de106417083d30846002422e825d089a191c4078b8f1ed21a1c344868b12f21cbc453801280130024008c00503560014005800d090211bc17083d3002225e45f18075176e1e2a008c005057611bc17084230902307c226400d801a1e7c00c400d800a002c006845d00aa0b840378481002200ac15d80170bf618fc502897917c61ec41e58024801b0774001c005024a001400087a7000a002c00e82bb05c200342208601000611bc0e38f688007000c00686fb149a020402781a8801b33d4001c00502120014005800f004211bc21a84190d0a0aec1708423001a127436c872f0cbe000c21b844d003a191c1fe8f6912f626043968607197e03b42458fd90aa1000e002800b001a1274001866305c2008423784190576041c00d844d001211042ba800b001e0014226857b086a1a1415d872d08de197c17080190e1a009c0b58f6910e61d04328896d12de259c28885871892236c187868f003e144c25c84ac804f0014005800f086a0aec396844d0cbe1cbc308848b004e19443278550804f003c0058005086a1b6434282bb0e5a1cbc308848711ae11342bd80190e1a234c4bd89790b36246c65f85871dbe3f64187817f0a2644b200dc00b000a11bc21a849d0cbe108c1e9845d0306) (q (ReplayFast.packedGroup 2 0x1743a380450019003e03d8022801b1054004c00319f20014092800b000a002400a841880130014005800f0576002421b84190b1e0b840068663002211bc1e98423002611742268c9b112e22645f188a712f61cbc4398d4d07fa1cb40a885d48027004400680470005004600680490005003627d8009800a) (ReplayFast.packedGroup 1 0xa0004006800b0012000c003807c80170014000800d0012000c3d3806c8013002c00480030352003400780050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458539 : (runProg 6 (evenMask 217) (s2458539,get4 s2458539 0) p2458539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h100 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458539 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,Z3968,Z873,Z873⟩,Z1518,Z2335⟩,⟨⟨(R u71 Z301 71),Z3545,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z4041,Z1013,Z1013⟩,Z1622,(R Z2486 u108 108)⟩,⟨⟨(R Z522 u107 107),Z3741,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1223 57),(R Z4126 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R u100 Z1850 100) u108 108),Z2688⟩,⟨⟨(R u7 Z700 7),Z3886,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1404,(R u57 Z2074 57),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z3986,Z902,Z902⟩,Z1537,Z2361⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3582,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z4060,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),(R u54 Z2554 54)⟩,⟨⟨(R Z576 u108 108),Z3784,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1295 u58 58),Z4145,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1905,(R (R Z2749 u113 113) u118 118)⟩,⟨⟨Z735,Z3912,Z735,Z735⟩,Z1420,Z2135,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3425,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z4004,Z935,Z935⟩,Z1564,Z2388⟩,⟨⟨Z421,Z3616,Z421,Z421⟩,⟨(R u7 Z1120 7),Z4079,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1720 100),(R Z2618 u59 59)⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,⟨Z1353,Z4167,Z1353,Z1353⟩,(R u7 Z1967 7),Z2823⟩,⟨⟨Z778,Z3930,Z778,Z778⟩,(R Z1451 u61 61),(R Z2196 u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3491,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z974,Z4023,Z974,Z974⟩,Z1587,(R Z2434 u107 107)⟩,⟨⟨Z463,Z3690,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4097,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1769 u36 36),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R u70 Z664 70),Z3864,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,(R u71 Z2003 71),(R u120 Z2890 120)⟩,⟨⟨(R u65 Z821 65),Z3950,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1493,Z2289,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3328,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z3974,Z880,Z880⟩,Z1523,Z2341⟩,⟨⟨(R u71 Z309 71),Z3555,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z4046,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1627,(R u57 Z2496 57)⟩,⟨⟨(R u44 Z531 44),Z3756,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1231 57),(R Z4131 u107 107),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1864,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u7 Z706 7),Z3899,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1408,(R u57 Z2081 57),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3384,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z3990,Z911,Z911⟩,Z1541,Z2368⟩,⟨⟨(R u1 Z373 1),Z3593,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4064,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u1 Z1658 1),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z580,Z3791,Z580,Z580⟩,⟨Z1312,Z4150,Z1312,Z1312⟩,(R u54 (R u6 Z1921 6) 54),(R u54 Z2761 54)⟩,⟨⟨Z749,Z3918,Z749,Z749⟩,Z1425,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3445,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z945,Z4010,Z945,Z945⟩,Z1569,Z2395⟩,⟨⟨Z437,Z3627,Z437,Z437⟩,⟨(R u7 Z1127 7),Z4083,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1725,Z2639⟩,⟨⟨Z633,Z3833,Z633,Z633⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1974 7),(R u120 Z2834 120)⟩,⟨⟨Z787,Z3936,Z787,Z787⟩,(R Z1475 u89 89),(R u44 Z2229 44),(R u125 Z3241 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3501,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z4027,Z979,Z979⟩,(R Z1609 u64 64),(R u44 Z2448 44)⟩,⟨⟨Z472,Z3710,Z472,Z472⟩,⟨Z1174,(R Z4113 u107 107),Z1174,Z1174⟩,(R u100 Z1778 100),(R u100 Z2676 100)⟩,⟨⟨(R u70 Z673 70),Z3874,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1387,(R u100 Z2038 100),(R u120 Z2895 120)⟩,⟨⟨Z845,Z3954,Z845,Z845⟩,Z1499,(R Z2300 u61 61),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z3978,Z889,Z889⟩,Z1529,Z2348⟩,⟨⟨(R u71 Z313 71),Z3568,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z4050,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1633,(R u57 Z2503 57)⟩,⟨⟨(R u44 Z540 44),Z3763,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1237,Z4135,Z1237,Z1237⟩,(R Z1875 u5 5),(R u54 Z2703 54)⟩,⟨⟨(R u71 Z720 71),Z3904,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1412,(R u44 Z2118 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3390,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,(R Z3996 u107 107),Z921,Z921⟩,Z1549,Z2374⟩,⟨⟨(R u1 Z382 1),Z3598,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1095 70),Z4069,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1673 65),Z2594⟩,⟨⟨Z599,Z3805,Z599,Z599⟩,⟨(R (R Z1320 u89 89) u122 122),Z4155,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1938 70),(R (R u54 Z2776 54) u56 56)⟩,⟨⟨Z758,Z3922,Z758,Z758⟩,Z1430,(R u44 Z2171 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3470,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z4014,Z951,Z951⟩,Z1578,Z2401⟩,⟨⟨Z448,Z3641,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4088,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1733 100),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3841,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,Z1979,(R u120 Z2838 120)⟩,⟨⟨(R u1 Z795 1),Z3942,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1484,(R u44 Z2236 44),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3510,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z994,Z4032,Z994,Z994⟩,(R Z1613 u64 64),Z2469⟩,⟨⟨Z490,Z3721,Z490,Z490⟩,⟨(R u120 Z1196 120),Z4117,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u100 Z1829 100),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z679 70),Z3878,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1391,(R u120 Z2045 120),(R u120 (R Z2906 u118 118) 120)⟩,⟨⟨Z854,(R Z3960 u107 107),Z854,Z854⟩,Z1508,(R u125 Z2318 125),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z3982,Z896,Z896⟩,Z1533,Z2357⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3575,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4055,Z1057,Z1057⟩,Z1637,Z2541⟩,⟨⟨Z559,Z3776,Z559,Z559⟩,⟨(R Z1291 u58 58),Z4140,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1884,(R u54 Z2710 54)⟩,⟨⟨(R u71 Z727 71),Z3908,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1416,Z2126,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3415,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z4000,Z928,Z928⟩,Z1555,Z2381⟩,⟨⟨(R u65 Z396 65),Z3611,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4074,Z1110,Z1110⟩,Z1701,Z2607⟩,⟨⟨Z609,Z3811,Z609,Z609⟩,⟨(R Z1345 u59 59),Z4160,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1949 70),Z2817⟩,⟨⟨Z771,Z3926,Z771,Z771⟩,Z1439,(R u44 Z2177 44),Z3211⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3481,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z960,Z4018,Z960,Z960⟩,Z1583,Z2416⟩,⟨⟨Z454,Z3663,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4093,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1758,Z2651⟩,⟨⟨(R u6 Z650 6),Z3860,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1379,(R u71 Z1997 71),Z2845⟩,⟨⟨(R u1 Z806 1),Z3946,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1488,Z2276,Z3296⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3519,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z4037,Z1001,Z1001⟩,Z1618,(R Z2482 u108 108)⟩,⟨⟨Z501,Z3733,Z501,Z501⟩,⟨(R u120 Z1204 120),Z4122,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R (R u100 Z1846 100) u108 108),(R u120 Z2684 120)⟩,⟨⟨(R u7 Z691 7),Z3882,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,(R u120 (R u100 Z2054 100) 120),(R u120 Z2910 120)⟩,⟨⟨Z863,Z3964,Z863,Z863⟩,Z1512,Z2331,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z875,Z3969,Z875,Z875⟩,Z1519,Z2336⟩,⟨⟨(R u71 Z302 71),Z3546,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z4042,Z1019,Z1019⟩,Z1623,(R Z2487 u108 108)⟩,⟨⟨(R Z525 u107 107),Z3746,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u57 Z1225 57),(R Z4127 u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R u100 Z1851 100) u108 108),(R u100 Z2689 100)⟩,⟨⟨(R u7 Z701 7),Z3895,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1405,(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3378,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z903,Z3987,Z903,Z903⟩,Z1538,Z2362⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3585,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z4061,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),(R Z2565 u58 58)⟩,⟨⟨(R Z577 u108 108),Z3786,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1306,Z4146,Z1306,Z1306⟩,(R u6 Z1909 6),(R u54 Z2758 54)⟩,⟨⟨Z739,Z3913,Z739,Z739⟩,Z1421,(R Z2142 u58 58),(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3427,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z4005,Z937,Z937⟩,Z1565,Z2390⟩,⟨⟨Z424,Z3619,Z424,Z424⟩,⟨(R u7 Z1122 7),(R Z4080 u107 107),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1721 100),(R Z2619 u59 59)⟩,⟨⟨Z619,Z3824,Z619,Z619⟩,Z1356,(R u7 Z1968 7),Z2824⟩,⟨⟨Z781,Z3933,Z781,Z781⟩,(R Z1452 u61 61),(R u44 Z2224 44),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3495,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z975,Z4024,Z975,Z975⟩,Z1589,Z2435⟩,⟨⟨Z466,Z3696,Z466,Z466⟩,⟨Z1158,Z4099,Z1158,Z1158⟩,(R Z1770 u36 36),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R u70 Z667 70),Z3866,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,(R u71 Z2004 71),(R u120 Z2891 120)⟩,⟨⟨(R u65 Z824 65),Z3951,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1494,Z2294,(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3333,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z3975,Z882,Z882⟩,Z1525,Z2343⟩,⟨⟨(R u71 Z310 71),Z3563,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1028 u5 5),Z4047,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1628,(R u57 Z2497 57)⟩,⟨⟨Z532,Z3757,Z532,Z532⟩,⟨(R u57 Z1232 57),Z4132,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1866,(R u100 Z2693 100)⟩,⟨⟨Z709,Z3901,Z709,Z709⟩,Z1409,(R u57 Z2083 57),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3385,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z3993,Z913,Z913⟩,Z1543,Z2369⟩,⟨⟨(R u1 Z376 1),Z3594,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z4066,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1659 1),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z587,Z3794,Z587,Z587⟩,⟨(R (R Z1317 u89 89) u122 122),Z4151,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2762 54)⟩,⟨⟨Z751,(R Z3919 u107 107),Z751,Z751⟩,Z1426,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3446,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z947,Z4011,Z947,Z947⟩,Z1570,Z2396⟩,⟨⟨Z440,Z3632,Z440,Z440⟩,⟨(R u7 Z1129 7),Z4084,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1727,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z635 6),Z3835,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1976 7),(R u120 Z2835 120)⟩,⟨⟨Z789,Z3938,Z789,Z789⟩,Z1481,(R u44 Z2230 44),Z3245⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3505,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z4029,Z982,Z982⟩,(R Z1610 u64 64),(R Z2459 u64 64)⟩,⟨⟨Z474,Z3716,Z474,Z474⟩,⟨(R Z1186 u56 56),Z4114,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R Z1798 u107 107),Z2677⟩,⟨⟨(R u70 Z674 70),Z3875,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1388,(R u120 Z2040 120),(R u120 Z2902 120)⟩,⟨⟨Z847,Z3957,Z847,Z847⟩,Z1500,(R Z2301 u61 61),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z3979,Z892,Z892⟩,Z1530,Z2351⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3570,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1054 u69 69),Z4052,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1634,(R u57 Z2505 57)⟩,⟨⟨(R u44 Z543 44),Z3767,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1269,Z4137,Z1269,Z1269⟩,(R Z1876 u5 5),(R u54 Z2704 54)⟩,⟨⟨(R u71 Z721 71),Z3905,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1413,(R u44 Z2119 44),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3408,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z924,Z3997,Z924,Z924⟩,Z1550,Z2377⟩,⟨⟨(R u1 Z385 1),Z3599,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1097 70),Z4070,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),Z2595⟩,⟨⟨(R Z601 u5 5),Z3806,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1321 u122 122),Z4156,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨Z760,Z3923,Z760,Z760⟩,Z1431,(R u44 Z2172 44),(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3472,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,Z4015,Z952,Z952⟩,Z1579,Z2404⟩,⟨⟨Z450,Z3644,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4089,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1736,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3854,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1376,(R u71 Z1991 71),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z798 1),Z3943,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,(R u44 Z2239 44),Z3291⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3512,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z998,Z4033,Z998,Z998⟩,Z1615,Z2470⟩,⟨⟨Z493,Z3722,Z493,Z493⟩,⟨(R u120 Z1198 120),Z4118,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u100 Z1837 100),(R u100 Z2681 100)⟩,⟨⟨Z682,Z3879,Z682,Z682⟩,Z1392,(R u100 Z2048 100),(R u120 (R Z2907 u118 118) 120)⟩,⟨⟨Z856,Z3961,Z856,Z856⟩,Z1509,(R Z2324 u105 105),Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z3983,Z897,Z897⟩,Z1534,Z2358⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3577,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z4056,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1638,(R u54 Z2542 54)⟩,⟨⟨Z567,Z3778,Z567,Z567⟩,⟨(R Z1292 u58 58),Z4141,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1900 u69 69),Z2712⟩,⟨⟨(R u71 Z729 71),Z3909,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1417,(R u44 Z2128 44),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3417,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z929,Z4001,Z929,Z929⟩,Z1561,Z2382⟩,⟨⟨(R u65 Z399 65),Z3613,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z4075,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1710,Z2613⟩,⟨⟨Z610,Z3816,Z610,Z610⟩,⟨(R Z1346 u59 59),Z4161,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z1952 u118 118),Z2819⟩,⟨⟨Z772,Z3927,Z772,Z772⟩,Z1440,(R u44 Z2179 44),Z3231⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3483,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z964,Z4019,Z964,Z964⟩,Z1584,Z2418⟩,⟨⟨Z457,Z3670,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4094,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1760,Z2656⟩,⟨⟨(R u6 Z651 6),Z3861,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1380,(R u71 Z1999 71),Z2849⟩,⟨⟨(R u1 Z808 1),Z3947,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1490,Z2280,Z3297⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3521,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,(R Z4038 u107 107),Z1002,Z1002⟩,Z1619,(R Z2483 u108 108)⟩,⟨⟨Z503,Z3735,Z503,Z503⟩,⟨(R u120 Z1207 120),(R Z4123 u107 107),(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R (R u100 Z1847 100) u108 108),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u7 Z694 7),Z3883,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1400,(R u57 Z2067 57),(R u120 (R Z2911 u118 118) 120)⟩,⟨⟨Z866,Z3965,Z866,Z866⟩,Z1513,Z2332,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3325,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z876,Z3970,Z876,Z876⟩,Z1520,Z2337⟩,⟨⟨(R u71 Z303 71),Z3550,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z4043,Z1022,Z1022⟩,Z1625,(R u57 Z2490 57)⟩,⟨⟨(R Z526 u107 107),Z3749,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u57 Z1226 57),(R Z4129 u107 107),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1852,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u7 Z703 7),Z3896,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1406,(R u57 Z2078 57),Z3052⟩⟩,⟨⟨⟨Z35,Z3380,Z35,Z35⟩,⟨Z905,Z3988,Z905,Z905⟩,Z1539,Z2366⟩,⟨⟨Z368,Z3589,Z368,Z368⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4062,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u1 Z1653 1),Z2583⟩,⟨⟨(R Z578 u108 108),Z3787,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1307,Z4147,Z1307,Z1307⟩,(R u6 Z1914 6),(R u54 Z2759 54)⟩,⟨⟨Z745,Z3914,Z745,Z745⟩,Z1422,Z2161,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3441,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z939,Z4006,Z939,Z939⟩,Z1566,Z2392⟩,⟨⟨Z431,Z3620,Z431,Z431⟩,⟨(R u7 Z1124 7),Z4081,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1722 100),(R Z2620 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3825,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,(R u7 Z1971 7),(R Z2829 u56 56)⟩,⟨⟨Z784,Z3934,Z784,Z784⟩,(R Z1453 u61 61),(R u44 Z2226 44),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3498,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z976,Z4025,Z976,Z976⟩,Z1601,(R u44 Z2436 44)⟩,⟨⟨Z468,Z3701,Z468,Z468⟩,⟨Z1163,Z4100,Z1163,Z1163⟩,(R u100 Z1773 100),(R u120 Z2674 120)⟩,⟨⟨(R u70 Z668 70),Z3868,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,Z2005,(R u120 Z2893 120)⟩,⟨⟨(R u65 Z830 65),Z3952,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,(R Z2297 u61 61),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3335,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z3976,Z884,Z884⟩,Z1526,Z2345⟩,⟨⟨(R u71 Z311 71),Z3564,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z4048,Z1037,Z1037⟩,Z1629,(R u57 Z2499 57)⟩,⟨⟨(R u44 Z534 44),Z3760,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1234 57),Z4133,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1869,Z2700⟩,⟨⟨(R u71 Z714 71),Z3902,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1410,Z2086,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3386,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z3994,Z916,Z916⟩,Z1544,Z2371⟩,⟨⟨(R u1 Z377 1),Z3595,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),(R Z4067 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1661,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z590,Z3795,Z590,Z590⟩,⟨(R (R Z1318 u89 89) u122 122),Z4152,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u54 (R u6 Z1925 6) 54),(R u54 Z2770 54)⟩,⟨⟨Z752,(R Z3920 u107 107),Z752,Z752⟩,Z1427,(R (R Z2168 u105 105) u122 122),Z3158⟩⟩,⟨⟨⟨Z188,Z3467,Z188,Z188⟩,⟨Z948,Z4012,Z948,Z948⟩,Z1571,Z2398⟩,⟨⟨Z442,Z3633,Z442,Z442⟩,⟨(R u7 Z1130 7),Z4085,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1730 100),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3837,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1373 u123 123),(R u7 Z1977 7),(R u120 Z2836 120)⟩,⟨⟨Z791,Z3939,Z791,Z791⟩,Z1482,(R u44 Z2233 44),Z3247⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3508,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z984,Z4030,Z984,Z984⟩,(R Z1611 u64 64),Z2463⟩,⟨⟨Z481,Z3718,Z481,Z481⟩,⟨(R Z1187 u56 56),Z4115,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u100 Z1826 100),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z676 70),Z3876,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,(R u100 Z2042 100),(R u120 Z2903 120)⟩,⟨⟨Z849,Z3958,Z849,Z849⟩,Z1502,(R Z2302 u61 61),Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z3980,Z894,Z894⟩,Z1531,Z2355⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3572,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1055 u69 69),(R Z4053 u107 107),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1635,(R u57 Z2506 57)⟩,⟨⟨Z554,Z3773,Z554,Z554⟩,⟨Z1270,Z4138,Z1270,Z1270⟩,Z1879,(R u54 Z2706 54)⟩,⟨⟨(R u71 Z723 71),Z3906,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1414,(R u44 Z2121 44),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3412,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3998,Z925,Z925⟩,Z1552,Z2379⟩,⟨⟨(R u1 Z386 1),Z3602,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1100 70),Z4071,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1687 u105 105) u113 113),Z2598⟩,⟨⟨(R Z602 u5 5),Z3808,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1322,Z4157,Z1322,Z1322⟩,(R u70 Z1944 70),(R (R u54 Z2779 54) u56 56)⟩,⟨⟨Z761,Z3924,Z761,Z761⟩,Z1434,(R u44 Z2174 44),(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3477,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z953,Z4016,Z953,Z953⟩,Z1581,Z2410⟩,⟨⟨Z451,Z3645,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4091,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1744,Z2647⟩,⟨⟨(R u6 Z647 6),Z3858,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1377,(R u71 Z1993 71),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z802 1),Z3944,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,(R u44 Z2242 44),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3515,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z999,Z4034,Z999,Z999⟩,Z1616,Z2475⟩,⟨⟨Z495,Z3727,Z495,Z495⟩,⟨Z1200,Z4120,Z1200,Z1200⟩,(R u100 Z1841 100),Z2682⟩,⟨⟨Z686,Z3880,Z686,Z686⟩,Z1393,(R u120 (R u100 Z2049 100) 120),(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨Z858,Z3962,Z858,Z858⟩,Z1510,Z2329,(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3984,Z898,Z898⟩,Z1535,Z2359⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3578,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z4057,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1639,Z2545⟩,⟨⟨Z574,Z3780,Z574,Z574⟩,⟨(R Z1293 u58 58),Z4142,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1901 u69 69),Z2713⟩,⟨⟨(R u71 Z730 71),Z3910,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1418,(R u44 Z2130 44),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3422,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z4002,Z931,Z931⟩,Z1562,Z2383⟩,⟨⟨(R u65 Z405 65),Z3614,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z4076,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1715 u36 36),(R Z2615 u59 59)⟩,⟨⟨Z612,Z3817,Z612,Z612⟩,⟨(R Z1347 u59 59),Z4165,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1958,Z2820⟩,⟨⟨Z775,Z3928,Z775,Z775⟩,Z1442,Z2181,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3488,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z972,Z4021,Z972,Z972⟩,Z1585,(R Z2430 u107 107)⟩,⟨⟨Z459,Z3686,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4095,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1763,Z2662⟩,⟨⟨(R u6 Z653 6),Z3862,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1381,(R u71 Z2000 71),Z2850⟩,⟨⟨(R u1 Z811 1),Z3948,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1491,Z2283,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3522,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z4039,Z1003,Z1003⟩,Z1620,(R Z2484 u108 108)⟩,⟨⟨Z506,Z3737,Z506,Z506⟩,⟨Z1210,(R Z4124 u107 107),Z1210,Z1210⟩,(R u100 Z1848 100),(R u120 Z2686 120)⟩,⟨⟨(R u7 Z695 7),Z3884,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1402,(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨Z868,Z3966,Z868,Z868⟩,Z1514,Z2333,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3327,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z878,Z3973,Z878,Z878⟩,Z1522,Z2339⟩,⟨⟨(R u71 Z308 71),Z3553,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z4045,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1626,(R u57 Z2493 57)⟩,⟨⟨Z527,Z3754,Z527,Z527⟩,⟨(R u57 Z1229 57),(R Z4130 u107 107),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,(R u120 Z2691 120)⟩,⟨⟨(R u7 Z704 7),Z3897,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1407,(R u57 Z2080 57),(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3382,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z907,Z3989,Z907,Z907⟩,Z1540,Z2367⟩,⟨⟨(R u1 Z370 1),Z3591,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4063,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u1 Z1655 1),(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨(R Z579 u108 108),Z3789,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1309,Z4148,Z1309,Z1309⟩,(R u54 (R u6 Z1915 6) 54),(R u54 Z2760 54)⟩,⟨⟨Z746,Z3917,Z746,Z746⟩,Z1423,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3443,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,Z4009,Z942,Z942⟩,Z1567,Z2394⟩,⟨⟨Z433,Z3623,Z433,Z433⟩,⟨(R u7 Z1126 7),Z4082,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1724,Z2627⟩,⟨⟨(R Z628 u69 69),Z3830,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1973 7),(R u120 Z2833 120)⟩,⟨⟨Z786,Z3935,Z786,Z786⟩,(R Z1454 u61 61),(R u44 Z2227 44),(R u125 Z3240 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3500,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z977,Z4026,Z977,Z977⟩,Z1608,(R u44 Z2446 44)⟩,⟨⟨Z469,Z3708,Z469,Z469⟩,⟨Z1168,Z4101,Z1168,Z1168⟩,(R u100 Z1775 100),Z2675⟩,⟨⟨(R u70 Z670 70),Z3873,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1386,(R (R Z2034 u36 36) u56 56),(R u120 Z2894 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3953,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1497,(R Z2299 u61 61),Z3303⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3337,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z3977,Z886,Z886⟩,Z1528,Z2346⟩,⟨⟨(R u71 Z312 71),Z3566,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z4049,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1630,(R u57 Z2502 57)⟩,⟨⟨Z538,Z3762,Z538,Z538⟩,⟨(R u57 Z1235 57),Z4134,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1874 u5 5),(R u54 Z2701 54)⟩,⟨⟨(R u71 Z717 71),Z3903,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1411,Z2117,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3388,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,(R Z3995 u107 107),Z919,Z919⟩,Z1547,Z2372⟩,⟨⟨(R u1 Z379 1),Z3596,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z4068,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z596,Z3803,Z596,Z596⟩,⟨(R (R Z1319 u89 89) u122 122),Z4153,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1935 70),(R u54 Z2771 54)⟩,⟨⟨Z755,Z3921,Z755,Z755⟩,Z1428,(R (R Z2169 u108 108) u122 122),(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3469,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z950,Z4013,Z950,Z950⟩,Z1572,Z2399⟩,⟨⟨Z443,Z3635,Z443,Z443⟩,⟨(R u71 Z1139 71),Z4087,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1731 100),(R Z2643 u113 113)⟩,⟨⟨(R u6 Z641 6),Z3840,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1978 7),(R u120 Z2837 120)⟩,⟨⟨Z792,Z3941,Z792,Z792⟩,Z1483,(R u44 Z2235 44),Z3257⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3509,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z985,Z4031,Z985,Z985⟩,(R Z1612 u64 64),Z2464⟩,⟨⟨Z484,Z3719,Z484,Z484⟩,⟨Z1194,Z4116,Z1194,Z1194⟩,(R u100 Z1828 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u70 Z677 70),Z3877,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1390,(R u120 (R u100 Z2043 100) 120),(R u120 Z2904 120)⟩,⟨⟨Z850,(R Z3959 u107 107),Z850,Z850⟩,Z1505,(R u125 Z2305 125),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z3981,Z895,Z895⟩,Z1532,Z2356⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3574,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),Z4054,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1636,Z2511⟩,⟨⟨Z556,Z3775,Z556,Z556⟩,⟨Z1286,Z4139,Z1286,Z1286⟩,Z1880,(R u54 Z2707 54)⟩,⟨⟨(R u71 Z726 71),Z3907,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1415,Z2124,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨Z88,Z3413,Z88,Z88⟩,⟨Z926,Z3999,Z926,Z926⟩,Z1553,Z2380⟩,⟨⟨Z391,Z3610,Z391,Z391⟩,⟨(R Z1105 u118 118),Z4072,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1693,Z2601⟩,⟨⟨Z607,Z3810,Z607,Z607⟩,⟨(R Z1344 u59 59),Z4159,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1946 70),Z2806⟩,⟨⟨Z769,Z3925,Z769,Z769⟩,Z1436,(R u44 Z2175 44),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3479,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z958,Z4017,Z958,Z958⟩,Z1582,Z2412⟩,⟨⟨Z453,Z3661,Z453,Z453⟩,⟨(R u71 Z1148 71),(R Z4092 u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,Z2649⟩,⟨⟨(R u6 Z648 6),Z3859,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1378,(R u71 Z1994 71),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z804 1),Z3945,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1487,(R u44 (R Z2245 u36 36) 44),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3517,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,Z4035,Z1000,Z1000⟩,Z1617,Z2476⟩,⟨⟨Z496,Z3729,Z496,Z496⟩,⟨(R u120 Z1202 120),Z4121,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u100 Z1844 100),(R u100 Z2683 100)⟩,⟨⟨(R u7 Z688 7),Z3881,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1394,(R u120 Z2051 120),(R u120 (R Z2909 u118 118) 120)⟩,⟨⟨Z860,Z3963,Z860,Z860⟩,Z1511,Z2330,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z900,Z3985,Z900,Z900⟩,Z1536,Z2360⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3579,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4058,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1640,(R u54 Z2548 54)⟩,⟨⟨(R Z575 u108 108),Z3783,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1294 u58 58),Z4144,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1904 u69 69),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3911,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1419,(R u44 Z2132 44),(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3424,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z933,Z4003,Z933,Z933⟩,Z1563,Z2385⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3615,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1118 7),Z4077,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1716 u36 36),(R Z2616 u59 59)⟩,⟨⟨Z613,Z3818,Z613,Z613⟩,⟨(R Z1348 u59 59),Z4166,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1962 7),Z2821⟩,⟨⟨Z777,Z3929,Z777,Z777⟩,(R Z1450 u61 61),Z2183,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3489,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,(R Z4022 u107 107),Z973,Z973⟩,Z1586,(R Z2433 u107 107)⟩,⟨⟨Z460,Z3689,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4096,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1768 u36 36),(R (R Z2668 u36 36) u56 56)⟩,⟨⟨(R u70 Z661 70),Z3863,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1382,(R u71 Z2002 71),Z2858⟩,⟨⟨Z814,Z3949,Z814,Z814⟩,Z1492,Z2285,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3524,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z4040,Z1004,Z1004⟩,Z1621,Z2485⟩,⟨⟨Z512,Z3739,Z512,Z512⟩,⟨(R u57 Z1220 57),(R Z4125 u107 107),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R u100 Z1849 100) u108 108),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z697 7),Z3885,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1403,(R u57 Z2072 57),(R u57 Z2927 57)⟩,⟨⟨Z872,Z3967,Z872,Z872⟩,Z1516,Z2334,Z3320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458539 ok2458539)
