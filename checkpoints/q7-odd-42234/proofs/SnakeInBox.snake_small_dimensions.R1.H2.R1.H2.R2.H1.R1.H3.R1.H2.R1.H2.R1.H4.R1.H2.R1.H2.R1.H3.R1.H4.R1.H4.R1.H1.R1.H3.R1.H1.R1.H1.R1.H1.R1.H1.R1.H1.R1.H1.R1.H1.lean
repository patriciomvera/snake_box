import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17248886961) (lf 286739) (lf 286739)) (node (lf 92919941079177) (lf 3309929) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933327044768) (lf 68725987057749)) (node (node (lf 810733705035423890) (lf 1720444884026638398) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11745452199) (lf 139649252048936) (lf 11745452199) (lf 11745452199)) (lf 1035941177416278210) (lf 1013431976446263456)) (node (node (lf 981871590655615122) (lf 3293461) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339638497305) (lf 125358553464916) (lf 31339638497305) (lf 31339638497305)) (lf 14027432133) (lf 135805189808295)) (node (node (lf 2885984291) (lf 3547567) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 1761367) (lf 59930565189677))) (node (node (node (lf 1417373) (lf 16510632114) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 3539315) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1017924579749298371) (lf 69825498701855)) (node (node (lf 117658348617879) (lf 141304359002305) (lf 117658348617879) (lf 117658348617879)) (node (lf 12953460911) (lf 1572928) (lf 12953460911) (lf 12953460911)) (lf 110514274869385) (lf 15504023779)) (node (node (lf 10805813397) (lf 3211553) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184537) (lf 126458467762266) (lf 136902151184537) (lf 136902151184537)) (lf 14027448519) (lf 57731139051561)) (node (node (lf 8338730055520019054755) (lf 3244363) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1564735) (lf 1108007568553853078) (lf 15906676909))) (node (node (node (lf 1812127763) (lf 141303956299961) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 3473791) (lf 3020251173) (lf 3020251173)) (lf 125907571876035) (lf 140202833862863)) (node (node (lf 101715094462601) (lf 17248821441) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (lf 1663051) (lf 13134568226422340206628)) (node (node (lf 12819112095) (lf 3309867) (lf 12819112095) (lf 12819112095)) (node (lf 103916399648939) (lf 128658296356966) (lf 103916399648939) (lf 103916399648939)) (lf 14027448525) (lf 15638241449)) (node (node (lf 125905692598437) (lf 3408215) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 136903762026649) (lf 17114718443))) (node (node (node (lf 29139004497941) (lf 208915598770236) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 138548666662936) (lf 15906349229) (lf 15906349229)) (lf 47834058006599) (lf 53332690051105)) (node (node (lf 50031738724379) (lf 3227913) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996995749) (lf 136352327729216) (lf 103915996995749) (lf 103915996995749)) (lf 129207314768067) (lf 61029942616163)) (node (node (lf 10625612834976808796184) (lf 3359035) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723839311931) (lf 1744981) (lf 13355938164705535475754)) (node (node (lf 95668787273890) (lf 3473761) (lf 95668787273890) (lf 95668787273890)) (lf 106115691421857) (lf 12765561280206010400794) (lf 17248936173)))) (node (node (node (node (lf 1597587) (lf 1153052362330144944) (lf 1597587) (lf 1597587)) (node (lf 101716705222793) (lf 3457387) (lf 101716705222793) (lf 101716705222793)) (lf 6644342851) (lf 68725718556749)) (node (node (lf 954862087519273109) (lf 140204310388959) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040452263) (lf 109963242962996) (lf 16040452263) (lf 16040452263)) (lf 1646665) (lf 1153045214162190496)) (node (node (lf 1946378261) (lf 3277079) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023593) (lf 138552693194836) (lf 66524816023593) (lf 66524816023593)) (lf 1695823) (lf 9076843046387410583718)) (node (node (lf 3422904355) (lf 3342661) (lf 3422904355) (lf 3422904355)) (lf 139100906021021) (lf 1540282755446259734) (lf 68726792429613))) (node (node (node (lf 385055) (lf 17114783975) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 3219847) (lf 129204227498147) (lf 129204227498147)) (lf 46734412128323) (lf 69825364451407)) (node (node (lf 18143619751945) (lf 17249067233) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953460905) (lf 1785946) (lf 12953460905) (lf 12953460905)) (lf 119310502125705) (lf 15772475619)) (node (node (lf 1302559) (lf 3227941) (lf 1302559) (lf 1302559)) (node (lf 1116998273120764056) (lf 139652607492186) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 14966972619) (lf 15638257893)) (node (node (lf 55528894275619) (lf 3178833) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956079) (lf 119311441764505) (lf 139104127590573))) (node (node (node (lf 5570256915) (lf 141303956185305) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 98966247473176) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 101715094446217) (lf 3195139) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661834789) (lf 128655343566906) (lf 33538661834789) (lf 33538661834789)) (lf 58829979607107) (lf 128108474425541)) (node (node (lf 14966579355) (lf 3211569) (lf 14966579355) (lf 14966579355)) (node (lf 105015911276699) (lf 136355146301546) (lf 105015911276699) (lf 105015911276699)) (lf 15101206733) (lf 16712016073)) (node (node (lf 1026915284316102818) (lf 3539287) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1144019871287591070) (lf 136903761928345) (lf 16040911055))) (node (node (node (lf 10182836931263069331474) (lf 17181941996) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4228259887) (lf 102265856147496) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 1585320401457348640)) (node (node (lf 10404368998033204142098) (lf 3260685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447573) (lf 117661166649416) (lf 103916265447573) (lf 103916265447573)) (lf 5436448843) (lf 61029808365607)) (node (node (lf 123705863954585) (lf 3522875) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860077) (lf 1531274456545771588) (lf 131407546245291)) (node (node (lf 1384489) (lf 3375461) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 122060489179290) (lf 16040927441)))) (node (node (node (node (lf 145140366901257) (lf 1153051262549885104) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560118005452542083208) (lf 3285391) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644392003) (lf 53332690034775)) (node (node (lf 1252017190694215698) (lf 1153061708850118878) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 26941189365801) (lf 123157382692916) (lf 26941189365801) (lf 26941189365801)) (lf 57729796874249) (lf 6778806339)) (node (node (lf 4093911069) (lf 3424537) (lf 4093911069) (lf 4093911069)) (node (lf 106115288703145) (lf 125358687682646) (lf 106115288703145) (lf 106115288703145)) (lf 7449747535) (lf 66527500755045)) (node (node (lf 11476967587) (lf 3375433) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 119311441649815) (lf 15906726093))) (node (node (node (lf 1695903) (lf 2039929) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 3441021) (lf 129205167055019) (lf 129205167055019)) (lf 55530505183301) (lf 105784551419033653416149022)) (node (node (lf 10330428900450345598996) (lf 141304224751841) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3557187619) (lf 1917034) (lf 3557187619) (lf 3557187619)) (lf 128107668906181) (lf 15772442787)) (node (node (lf 6375612447) (lf 3408169) (lf 6375612447) (lf 6375612447)) (node (lf 34638710399003) (lf 136354475212896) (lf 34638710399003) (lf 34638710399003)) (lf 16040845519) (lf 16712016103)) (node (node (lf 55528894341157) (lf 3342673) (lf 55528894341157) (lf 55528894341157)) (lf 11732417495893935505438) (lf 136903762043081) (lf 61030076833871))) (node (node (node (lf 10403111059) (lf 1153058410315186392) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 109961363914776) (lf 11611234469) (lf 11611234469)) (lf 954875284611965122) (lf 140202699579551)) (node (node (lf 119309428072601) (lf 3326211) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363464596172608782372) (lf 109964048269376) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 8191210140627843104918) (lf 3375413) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855787295844221098) (lf 139654620758136) (lf 855787295844221098) (lf 855787295844221098)) (lf 6107603027) (lf 9150634525732254580904)) (node (node (lf 1368103) (lf 3490139) (lf 1368103) (lf 1368103)) (lf 35738356228129) (lf 9150562459341049888920) (lf 140203773485287))) (node (node (node (lf 117108257235091) (lf 140754468831420) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 117659019165736) (lf 7449468971) (lf 7449468971)) (lf 127007083520195) (lf 123710025179345)) (node (node (lf 102814874558611) (lf 3211535) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571348) (lf 126457259802696) (lf 846777897163571348) (lf 846777897163571348)) (lf 6241787981) (lf 13208364209916567142438)) (node (node (lf 123708011454621) (lf 3309887) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311917) (lf 1531274456545656852) (lf 1071986469458690250)) (node (node (lf 26940786647049) (lf 3506533) (lf 26940786647049) (lf 26940786647049)) (lf 106115557105825) (lf 53332555817037) (lf 16040730801)))) (node (node (node (node (lf 13423149193) (lf 203416228479026) (lf 13423149193) (lf 13423149193)) (node (lf 58827831877675) (lf 3391859) (lf 58827831877675) (lf 58827831877675)) (lf 15235326147) (lf 53332690001999)) (node (node (lf 118208171548823) (lf 1148553160883421374) (lf 118208171548823) (lf 118208171548823)) (node (lf 1369129474381430828) (lf 136351522422836) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 12101532530700077006856) (lf 6913024035)) (node (node (lf 6241624093) (lf 3195163) (lf 6241624093) (lf 6241624093)) (node (lf 136901614280873) (lf 138552827412566) (lf 136901614280873) (lf 136901614280873)) (lf 6375989319) (lf 66527500754985)) (node (node (lf 12013854883) (lf 3490121) (lf 12013854883) (lf 12013854883)) (lf 7084401006900703232156) (lf 999917878962077846) (lf 139104127639757))) (node (node (node (lf 1543675923) (lf 8121024568) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064430763) (lf 3359103) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11953940561512800755778) (lf 123710025195679)) (node (node (lf 88520954929301) (lf 141304224555201) (lf 88520954929301) (lf 88520954929301)) (node (lf 11289668610479358230546) (lf 105565599039546) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 8560226109437932765320) (lf 59930162520101)) (node (node (lf 4228112407) (lf 3162411) (lf 4228112407) (lf 4228112407)) (node (lf 11584834534455804051482) (lf 128658162139236) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 53331750395977) (lf 136904835915945)) (node (node (lf 99517413499043) (lf 3473749) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117051) (lf 136904298930389) (lf 69826438291535))) (node (node (node (lf 1220629) (lf 1153058409375531192) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 123155503644696) (lf 12685025453) (lf 12685025453)) (lf 1026937276964864197) (lf 9371954918371161129118)) (node (node (lf 7969822186296669536392) (lf 3482023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464596172608667668) (lf 123158187999296) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314784459) (lf 1044961022799544484)) (node (node (lf 35736342732825) (lf 3506485) (lf 35736342732825) (lf 35736342732825)) (lf 855786745484361882) (lf 5839151171) (lf 59930565173291)) (node (node (lf 96218610196643) (lf 3342687) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779502624) (lf 52233044189211) (lf 140203773452495))) (node (node (node (lf 99516339658901) (lf 210015244632126) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 126455112319016) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 123710025113761)) (node (node (lf 120407194820755) (lf 3326223) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 139651399532616) (lf 1515577) (lf 1515577)) (lf 7315628109) (lf 135805324288167)) (node (node (lf 1008911880453079196) (lf 3440961) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 95507501207548606221221916) (lf 14497259668) (lf 1071985919098699946)) (node (node (lf 89464347826477860678582280) (lf 3424615) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7121298999747529801888) (lf 51133398294557) (lf 17248919761))))) (node (node (node (node (node (lf 548883) (lf 15638077617) (lf 548883) (lf 548883)) (node (lf 101716705222823) (lf 3359083) (lf 101716705222823) (lf 101716705222823)) (lf 9445602263833815416992) (lf 53332555767837)) (node (node (lf 954848893111279762) (lf 141304358953183) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819226795) (lf 1474612) (lf 12819226795) (lf 12819226795)) (lf 1035945575462789314) (lf 1153045214564909216)) (node (node (lf 981886983952629915) (lf 3162391) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279119913) (lf 126458065109076) (lf 66524279119913) (lf 66524279119913)) (lf 15906513101) (lf 9076870068535266394310)) (node (node (lf 6644080675) (lf 3391811) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 1540282755446358086) (lf 68726792478797))) (node (node (node (lf 1679517) (lf 17114800375) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 3252619) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 52232909938767)) (node (node (lf 117658348609682) (lf 17249067257) (lf 117658348609682) (lf 117658348609682)) (node (lf 106114751766697) (lf 1638472) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013063) (lf 15772459235)) (node (node (lf 12684894365) (lf 3277089) (lf 12684894365) (lf 12684894365)) (node (lf 136901614182553) (lf 128657491050586) (lf 136901614182553) (lf 136901614182553)) (lf 14966989007) (lf 66527500509225)) (node (node (lf 1351717) (lf 3260747) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 123709622509781) (lf 16980484301))) (node (node (node (lf 3422740499) (lf 136905775456473) (lf 3422740499) (lf 3422740499)) (node (lf 7315234859) (lf 3506559) (lf 7315234859) (lf 7315234859)) (lf 117111747289283) (lf 140202833862815)) (node (node (lf 119309428007063) (lf 9482770506747171569856) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550824083) (lf 123157785346106) (lf 12550824083) (lf 12550824083)) (lf 58829040083011) (lf 13134550210374361710628)) (node (node (lf 14966595743) (lf 3457325) (lf 14966595743) (lf 14966595743)) (node (lf 103916399648923) (lf 136354877866086) (lf 103916399648923) (lf 103916399648923)) (lf 14027448521) (lf 136904835899593)) (node (node (lf 125906229469349) (lf 3424599) (lf 125906229469349) (lf 125906229469349)) (lf 864796144299262110) (lf 136904298930377) (lf 16040943823))) (node (node (node (lf 46731190542357) (lf 208915598639164) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 139648178307096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151028807) (lf 53332689952801)) (node (node (lf 50031738740763) (lf 3178765) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996995733) (lf 138551351017536) (lf 103915996995733) (lf 103915996995733)) (lf 981897982156300482) (lf 57731273482311)) (node (node (lf 10625756950164884652056) (lf 3391803) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 33539064504365) (lf 51132995624981) (lf 13355929156955920744490)) (node (node (lf 126455112851618) (lf 3490145) (lf 126455112851618) (lf 126455112851618)) (lf 141300197744829) (lf 122610245001371) (lf 16040960209)))) (node (node (node (node (lf 1597603) (lf 1071986469257216176) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 3539307) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033746499) (lf 68725718556701)) (node (node (lf 1237015) (lf 140204310388927) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 116560312827956) (lf 16040583343) (lf 16040583343)) (lf 44535120453701) (lf 1859683)) (node (node (lf 4093878299) (lf 3326231) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023577) (lf 139652204838996) (lf 66524816023577) (lf 66524816023577)) (lf 5436465227) (lf 9076870068535266164902)) (node (node (lf 6644129827) (lf 3162439) (lf 6644129827) (lf 6644129827)) (lf 106115557138605) (lf 12617996332616565440534) (lf 13429720636300764741676))) (node (node (node (lf 647199) (lf 17114783959) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 3375485) (lf 129205167038635) (lf 129205167038635)) (lf 55530505150531) (lf 69825364451359)) (node (node (lf 31338296188949) (lf 17249067201) (lf 31338296188949) (lf 31338296188949)) (node (lf 864788446912544936) (lf 1835104) (lf 864788446912544936) (lf 864788446912544936)) (lf 119311039013061) (lf 15504007363)) (node (node (lf 2214846491) (lf 3309861) (lf 2214846491) (lf 2214846491)) (node (lf 1116994424494424216) (lf 125359358771296) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 16040714443) (lf 136904835916005)) (node (node (lf 29140078370853) (lf 3211601) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956063) (lf 123709622509769) (lf 9298226494919463764140))) (node (node (node (lf 10134659219) (lf 141303956185273) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 1245208) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 140202699612367)) (node (node (lf 119307280490633) (lf 3219847) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661834773) (lf 136351925076026) (lf 33538661834773) (lf 33538661834773)) (lf 12175256455500821782594) (lf 130307497681093)) (node (node (lf 12819095703) (lf 3309873) (lf 12819095703) (lf 12819095703)) (node (lf 105015911211163) (lf 138554169589866) (lf 105015911211163) (lf 105015911211163)) (lf 15101206729) (lf 16712016041)) (node (node (lf 1026919682362613922) (lf 3359067) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1144019321196232862) (lf 9150593986187843240136) (lf 16040911023))) (node (node (node (lf 10182981046451145187346) (lf 140754468831420) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449485359) (lf 105564391079976) (lf 7449485359) (lf 7449485359)) (lf 12027736546106405347394) (lf 12986944728738600452128)) (node (node (lf 87421711769747) (lf 3293453) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973625493) (lf 119860189937736) (lf 101716973625493) (lf 101716973625493)) (lf 5167996997) (lf 13208364209916567371846)) (node (node (lf 123708011454623) (lf 3277117) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860061) (lf 1531274456545771540) (lf 130307900137643)) (node (node (lf 26940786663461) (lf 3391845) (lf 26940786663461) (lf 26940786663461)) (lf 106115691323553) (lf 14698496154) (lf 16040927409)))) (node (node (node (node (lf 110512261243017) (lf 811091) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 3309935) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97322144410151951708749891) (lf 53332690034767)) (node (node (lf 1252047977422446610) (lf 1153061708850118846) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 35737416622121) (lf 125356405981236) (lf 35737416622121) (lf 35737416622121)) (lf 12101532530700077023300) (lf 6778806307)) (node (node (lf 6241394717) (lf 3490073) (lf 6241394717) (lf 6241394717)) (node (lf 106115288703129) (lf 126458199326806) (lf 106115288703129) (lf 106115288703129)) (lf 5302214727) (lf 57731273498697)) (node (node (lf 12013838499) (lf 3408201) (lf 12013838499) (lf 12013838499)) (lf 139101174472861) (lf 135804250415255) (lf 15906726061))) (node (node (node (lf 1695919) (lf 991336) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 3473789) (lf 129205167022243) (lf 129205167022243)) (lf 55531042054213) (lf 123710025195735)) (node (node (lf 10330428896601853558792) (lf 141304224751809) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187603) (lf 2031736) (lf 3557187603) (lf 3557187603)) (lf 119310502109321) (lf 8634112179769926238370)) (node (node (lf 2080595991) (lf 3424553) (lf 2080595991) (lf 2080595991)) (node (lf 33539064487963) (lf 138553498501216) (lf 33539064487963) (lf 33539064487963)) (lf 8781650092566125297862) (lf 15638257865)) (node (node (lf 10773348923201055662114) (lf 3375445) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 11732696719620923834398) (lf 119311441666201) (lf 61030076833839))) (node (node (node (lf 12013723795) (lf 1153058410315186360) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 116558433779736) (lf 12684992683) (lf 12684992683)) (lf 1026932878649893058) (lf 9371954918371161194702)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608782356) (lf 116561118134336) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 1318945) (lf 3391797) (lf 1318945) (lf 1318945)) (node (lf 855787295844221082) (lf 139654889193596) (lf 855787295844221082) (lf 855787295844221082)) (lf 5704933443) (lf 1925227)) (node (node (lf 56627600613411) (lf 3277149) (lf 56627600613411) (lf 56627600613411)) (lf 35738222010401) (lf 9150593986187843141784) (lf 131407411994799))) (node (node (node (lf 99516339626131) (lf 2089087) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 119858042454056) (lf 4228243495) (lf 4228243495)) (lf 118211393167559) (lf 141302345490649)) (node (node (lf 120407060603027) (lf 3244303) (lf 120407060603027) (lf 120407060603027)) (node (lf 828761849185206420) (lf 128656283091016) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315529805) (lf 13208364209366475784230)) (node (node (lf 123708011454617) (lf 3350935) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311901) (lf 119311307415701) (lf 1071986469458690218)) (node (node (lf 57727649128485) (lf 3539301) (lf 57727649128485) (lf 57727649128485)) (lf 141300197728433) (lf 68725987057755) (lf 17248919785)))) (node (node (node (node (lf 368669) (lf 2023651) (lf 368669) (lf 368669)) (node (lf 58827831894059) (lf 3424627) (lf 58827831894059) (lf 58827831894059)) (lf 13624729795) (lf 69825498701911)) (node (node (lf 118208171532435) (lf 141304359002361) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702701) (lf 138550545711156) (lf 11879702701) (lf 11879702701)) (lf 114912455614661) (lf 7181459523)) (node (node (lf 10805813403) (lf 3244315) (lf 10805813403) (lf 10805813403)) (node (lf 136901614280857) (lf 139652339056726) (lf 136901614280857) (lf 136901614280857)) (lf 7449731143) (lf 57731273269289)) (node (node (lf 15235080355) (lf 3539273) (lf 15235080355) (lf 15235080355)) (lf 9298023808194401632412) (lf 1108007568621101206) (lf 139104127639725))) (node (node (node (lf 1812111379) (lf 8121024568) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 3383707) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11953940565911115702338) (lf 123710025162959)) (node (node (lf 101715094462613) (lf 17249018081) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550840499) (lf 109963645616186) (lf 12550840499) (lf 12550840499)) (lf 8560262138234951729288) (lf 59930430971973)) (node (node (lf 6375858207) (lf 3195179) (lf 6375858207) (lf 6375858207)) (node (lf 11584834534455803985946) (lf 136354743648356) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1513254010252525640) (lf 128108608430249)) (node (node (lf 125905692565667) (lf 3490133) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117039) (lf 123709622493337) (lf 69826438291503))) (node (node (node (lf 29138736029715) (lf 2072701) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 125354526933016) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 9371954918370892693662)) (node (node (lf 7969822190145161576584) (lf 3514795) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447603) (lf 125357211287616) (lf 103916265447603) (lf 103916265447603)) (lf 120410416439491) (lf 1062975421309026468)) (node (node (lf 53328528777241) (lf 3522869) (lf 53328528777241) (lf 53328528777241)) (lf 1548349) (lf 5839151123) (lf 61030076801099)) (node (node (lf 127004935774371) (lf 3375457) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238511067168) (lf 51133398278171) (lf 140203773452463))) (node (node (node (lf 117108525703317) (lf 210015244501054) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 128654135607336) (lf 11879702695) (lf 11879702695)) (lf 127008023044291) (lf 141302345490593)) (node (node (lf 120409073901723) (lf 3178773) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953542185) (lf 117661971955796) (lf 35737953542185) (lf 35737953542185)) (lf 14027432139) (lf 128108608413863)) (node (node (lf 1008911880453079192) (lf 3473729) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115557187765) (lf 118761551593620) (lf 1941613)) (node (node (lf 89464347826477860678565896) (lf 3457383) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602264933595545776) (lf 68725718605901) (lf 17248919729))))) (node (node (node (node (node (lf 141841429446674) (lf 17248690353) (lf 141841429446674) (lf 141841429446674)) (node (lf 101716168335497) (lf 3391851) (lf 101716168335497) (lf 101716168335497)) (lf 4765294659) (lf 68725987057741)) (node (node (lf 954862087250813074) (lf 141304358953151) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16040452267) (lf 102266661453876) (lf 16040452267) (lf 16040452267)) (lf 1035945575865450695) (lf 1153045214564843680)) (node (node (lf 1286173) (lf 3211543) (lf 1286173) (lf 1286173)) (node (lf 66524279119897) (lf 128657088397396) (lf 66524279119897) (lf 66524279119897)) (lf 15906480325) (lf 9076870068535266394278)) (node (node (lf 2886000675) (lf 3178821) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 1540282755446358038) (lf 68726792478765))) (node (node (node (lf 1679533) (lf 16712130791) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 3449251) (lf 129204361732267) (lf 129204361732267)) (lf 46734143692867) (lf 69825364451415)) (node (node (lf 1253401) (lf 141304358969569) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 1736788) (lf 11879686313) (lf 11879686313)) (lf 114912455614601) (lf 15369789635)) (node (node (lf 12684861589) (lf 3293473) (lf 12684861589) (lf 12684861589)) (node (lf 864792845361676440) (lf 136354072559706) (lf 864792845361676440) (lf 864792845361676440)) (lf 16040730831) (lf 13282196222757368004680)) (node (node (lf 29139809902627) (lf 3293515) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244511) (lf 119311441764553) (lf 16980484269))) (node (node (node (lf 5570224147) (lf 136905775456441) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 3539327) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 122610245099727)) (node (node (lf 88520954912905) (lf 3162371) (lf 88520954912905) (lf 88520954912905)) (node (lf 837768498751226002) (lf 125356808634426) (lf 837768498751226002) (lf 837768498751226002)) (lf 58829979623499) (lf 13134568224772871192612)) (node (node (lf 10671579287) (lf 3522861) (lf 10671579287) (lf 10671579287)) (node (lf 103916399583387) (lf 138553901154406) (lf 103916399583387) (lf 103916399583387)) (lf 15101206735) (lf 136904835899561)) (node (node (lf 125906229502117) (lf 3473751) (lf 125906229502117) (lf 125906229502117)) (lf 1144019871287689390) (lf 123709622395033) (lf 16040943791))) (node (node (node (lf 46732801155093) (lf 1711436585126035516) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 98967321215016) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 53332555735073)) (node (node (lf 50031738707987) (lf 3195149) (lf 50031738707987) (lf 50031738707987)) (node (lf 99517816152213) (lf 139650862661696) (lf 99517816152213) (lf 99517816152213)) (lf 1053955576194228418) (lf 61029942616135)) (node (node (lf 106113677910173) (lf 3440955) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 46734814781461) (lf 13355938164155175485482)) (node (node (lf 126455515512999) (lf 3514795) (lf 126455515512999) (lf 126455515512999)) (lf 106115691389105) (lf 14899962058) (lf 16040960177)))) (node (node (node (node (lf 13020446866) (lf 1153052362329948336) (lf 13020446866) (lf 13020446866)) (node (lf 8560118009301034123428) (lf 3309933) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570617411) (lf 105180088500219139439820828)) (node (node (lf 47830433718291) (lf 140204310257855) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 57729796874311) (lf 6913040483)) (node (node (lf 6241361947) (lf 3375385) (lf 6241361947) (lf 6241361947)) (node (lf 66524279021593) (lf 119861129461846) (lf 66524279021593) (lf 66524279021593)) (lf 5436465223) (lf 9076870067985174806694)) (node (node (lf 87650737709102135901454371) (lf 3227975) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138589) (lf 122610110881991) (lf 15906726117))) (node (node (node (lf 148439304618014) (lf 16577781975) (lf 148439304618014) (lf 148439304618014)) (node (lf 102816082649251) (lf 3391869) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 69825364418639)) (node (node (lf 84626873552489231146975240) (lf 141304358772929) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1466419) (lf 1867876) (lf 1466419) (lf 1466419)) (lf 128107132035269) (lf 15504007331)) (node (node (lf 2214846487) (lf 3309863) (lf 2214846487) (lf 2214846487)) (node (lf 1116998273120665752) (lf 126458870415456) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 14966972615) (lf 128108608659657)) (node (node (lf 55528357437477) (lf 3244369) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 136904298930391) (lf 1957999))) (node (node (node (lf 10403094675) (lf 141303956054201) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 102264782405656) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125908377215173) (lf 140202699612319)) (node (node (lf 119309428007061) (lf 3227907) (lf 119309428007061) (lf 119309428007061)) (node (lf 29140480991253) (lf 138550948364346) (lf 29140480991253) (lf 29140480991253)) (lf 12175328513094859710530) (lf 125909316706469)) (node (node (lf 14966579351) (lf 3227955) (lf 14966579351) (lf 14966579351)) (node (lf 102816351084699) (lf 139653681234026) (lf 102816351084699) (lf 102816351084699)) (lf 1008921229322191048) (lf 15638012073)) (node (node (lf 1026919682631049378) (lf 3391835) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1581121) (lf 8265118743802991411352) (lf 17114718415))) (node (node (node (lf 86321931657363) (lf 17181941948) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 109962437656616) (lf 3154468903) (lf 3154468903)) (lf 113812943986883) (lf 1585320401457250336)) (node (node (lf 102815008792731) (lf 3326221) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 123158724870216) (lf 103915996881045) (lf 103915996881045)) (lf 7315497035) (lf 13208364209916567371814)) (node (node (lf 106113677893785) (lf 3162431) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977645) (lf 1531270608053633044) (lf 131407411765419)) (node (node (lf 31338833174565) (lf 3424613) (lf 31338833174565) (lf 31338833174565)) (lf 106115557171377) (lf 122060489179290) (lf 17248936145)))) (node (node (node (node (lf 11275534473) (lf 811059) (lf 11275534473) (lf 11275534473)) (node (lf 8560118009301034107016) (lf 3482023) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 69825498701915)) (node (node (lf 87421443301523) (lf 1153061708849987774) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 126455917625396) (lf 35737416605737) (lf 35737416605737)) (lf 12101532526851584983048) (lf 7181492323)) (node (node (lf 4093878293) (lf 3522841) (lf 4093878293) (lf 4093878293)) (node (lf 136902151184565) (lf 128657222615126) (lf 136902151184565) (lf 136902151184565)) (lf 6375989323) (lf 57731273498665)) (node (node (lf 15235063971) (lf 3424585) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 122609976533143) (lf 139104127639781))) (node (node (node (lf 13825851550) (lf 8121024568) (lf 13825851550) (lf 13825851550)) (node (lf 837765199746654370) (lf 3506557) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 123710025195727)) (node (node (lf 10330428900450345598984) (lf 17249050849) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840803) (lf 2064508) (lf 3959840803) (lf 3959840803)) (lf 128106595131529) (lf 1876069)) (node (node (lf 4228112411) (lf 3457321) (lf 4228112411) (lf 4228112411)) (node (lf 34638576115739) (lf 139653010145376) (lf 34638576115739) (lf 34638576115739)) (lf 1712209) (lf 15638257833)) (node (node (lf 99517145063587) (lf 3391829) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405487) (lf 136903762043033) (lf 69826438324303))) (node (node (node (lf 12013756563) (lf 1153058410315055288) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 117657945423896) (lf 15906218155) (lf 15906218155)) (lf 1026937276696404162) (lf 8265145767599913156766)) (node (node (lf 7969714099905612644488) (lf 3416479) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363446580124630417428) (lf 117660629778496) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410282221763) (lf 1062977070778040516)) (node (node (lf 53328528793625) (lf 3424565) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844155546) (lf 5704933395) (lf 61030211084363)) (node (node (lf 56628003282983) (lf 3342685) (lf 56628003282983) (lf 56628003282983)) (lf 11806208975238779568176) (lf 9150593986187708924056) (lf 140203773485263))) (node (node (node (lf 117108525670547) (lf 69826438225983) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 123156577386536) (lf 7449468967) (lf 7449468967)) (lf 127007486189767) (lf 123710025179297)) (node (node (lf 120409073885339) (lf 3260687) (lf 120409073885339) (lf 120409073885339)) (node (lf 846776247694688404) (lf 136352864600136) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241755205) (lf 131407277777063)) (node (node (lf 864779649745649816) (lf 3375425) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723570810925) (lf 14497259716) (lf 1071986469458493610)) (node (node (lf 89464347826477860678582308) (lf 3359079) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197728417) (lf 53332555816989) (lf 15906709713)))) (node (node (node (node (lf 630813) (lf 2023603) (lf 630813) (lf 630813)) (node (lf 58827831861283) (lf 3473779) (lf 58827831861283) (lf 58827831861283)) (lf 15235342531) (lf 53332690001951)) (node (node (lf 86871620378770) (lf 17249067261) (lf 86871620378770) (lf 86871620378770)) (node (lf 106114751783081) (lf 139650057355316) (lf 106114751783081) (lf 106114751783081)) (lf 119310502125765) (lf 7181459491)) (node (node (lf 10537361557) (lf 3277083) (lf 10537361557) (lf 10537361557)) (node (lf 106115288604825) (lf 123159932829786) (lf 106115288604825) (lf 106115288604825)) (lf 7449862223) (lf 66527500738633)) (node (node (lf 12013887651) (lf 3162443) (lf 12013887651) (lf 12013887651)) (lf 9298010295745849426076) (lf 1108004270018969750) (lf 16980484325))) (node (node (node (lf 3422724115) (lf 141303956300009) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 3408255) (lf 1417261) (lf 1417261)) (lf 112713432342723) (lf 140202833862871)) (node (node (lf 119307280507029) (lf 17249018049) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170915) (lf 116560715481146) (lf 12148170915) (lf 12148170915)) (lf 8560262142083443769480) (lf 59930162274341)) (node (node (lf 10805829787) (lf 3244331) (lf 10805829787) (lf 10805829787)) (node (lf 11584825526706189451290) (lf 138553766936676) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1513262256791076940) (lf 16712016101)) (node (node (lf 125906229436579) (lf 3539285) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117023) (lf 136903762026697) (lf 13503516619794991923246))) (node (node (node (lf 46730922074131) (lf 68726792364093) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 126454038577176) (lf 12684992677) (lf 12684992677)) (lf 47833655337027) (lf 9371950412022486253726)) (node (node (lf 7969822190145161560200) (lf 3547567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101716973740197) (lf 126456722931776) (lf 101716973740197) (lf 101716973740197)) (lf 129206509461699) (lf 1062977070777794724)) (node (node (lf 53330676293661) (lf 3227961) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026805) (lf 6107586627) (lf 61030076801067)) (node (node (lf 127005338443943) (lf 3408225) (lf 127005338443943) (lf 127005338443943)) (lf 11806208974138999439392) (lf 12765570287955625001034) (lf 9372022478413690945710))) (node (node (node (lf 117110136316053) (lf 1720444884026638398) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 136350717116456) (lf 12819243183) (lf 12819243183)) (lf 127008023109831) (lf 123709622460577)) (node (node (lf 120409073868947) (lf 3227925) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953542169) (lf 119860995244116) (lf 35737953542169) (lf 35737953542169)) (lf 13758980293) (lf 135805726941351)) (node (node (lf 1335331) (lf 3506497) (lf 1335331) (lf 1335331)) (lf 106115557187757) (lf 14295793812) (lf 68726792478821)) (node (node (lf 97318121824421) (lf 3506535) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545760) (lf 68725718605853) (lf 15906513073))))) (node (node (node (node (node (lf 1335443) (lf 1153052362330144976) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 3441003) (lf 101716705222821) (lf 101716705222821)) (lf 5033730115) (lf 68725987057693)) (node (node (lf 954862087519248530) (lf 141304358756543) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226791) (lf 105565196386356) (lf 12819226791) (lf 12819226791)) (lf 1035945575865442498) (lf 9445746397715736690848)) (node (node (lf 2214830107) (lf 3227927) (lf 2214830107) (lf 2214830107)) (node (lf 35737953443865) (lf 136353669906516) (lf 35737953443865) (lf 35737953443865)) (lf 1062963875027697860) (lf 8781695141208057757862)) (node (node (lf 3422871587) (lf 3227973) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 1540278906820018198) (lf 68726792429645))) (node (node (node (lf 13691617436) (lf 16712130775) (lf 13691617436) (lf 13691617436)) (node (lf 102815948431523) (lf 3187075) (lf 102815948431523) (lf 102815948431523)) (lf 55530236715075) (lf 52232909938719)) (node (node (lf 18143619768341) (lf 141304358969537) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460909) (lf 1753174) (lf 12953460909) (lf 12953460909)) (lf 128107668906183) (lf 15369789603)) (node (node (lf 846764701413228692) (lf 3424547) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1116998273120764072) (lf 138553095848026) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 13893198023) (lf 13282196222757367775272)) (node (node (lf 55528088969251) (lf 3342667) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956091) (lf 136903762043093) (lf 139104127590605))) (node (node (node (lf 3422773267) (lf 136905775325369) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 92369177608216) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 140202699612375)) (node (node (lf 119307817394325) (lf 3187075) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 126456320278586) (lf 1482805) (lf 1482805)) (lf 58829979639883) (lf 13134568226422339960868)) (node (node (lf 12819095707) (lf 3178801) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276715) (lf 139653412798566) (lf 105015911276715) (lf 105015911276715)) (lf 14027432137) (lf 128108474212521)) (node (node (lf 810742502202319010) (lf 3490135) (lf 810742502202319010) (lf 810742502202319010)) (lf 1144019871287689374) (lf 136904298930329) (lf 17114718439))) (node (node (node (lf 46732801187861) (lf 1711436585126035516) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 1376296) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 1585320401457348688)) (node (node (lf 10404224882845128286226) (lf 3244301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447589) (lf 116561655005256) (lf 103916265447589) (lf 103916265447589)) (lf 1679437) (lf 61029808365639)) (node (node (lf 106113677910169) (lf 3506491) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860085) (lf 51132995510293) (lf 131407546245323)) (node (node (lf 126455515504802) (lf 3195235) (lf 126455515504802) (lf 126455515504802)) (lf 106115691389089) (lf 14899962010) (lf 17248936169)))) (node (node (node (node (lf 40134926082057) (lf 1153052362061512880) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 3342701) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644359235) (lf 1826911)) (node (node (lf 47830836387863) (lf 140203773386943) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 119858847760436) (lf 1450033) (lf 1450033)) (lf 57729796874309) (lf 7181475939)) (node (node (lf 2214830101) (lf 3408153) (lf 2214830101) (lf 2214830101)) (node (lf 11511308769138242289688) (lf 123159664394326) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 6376005711) (lf 1908841)) (node (node (lf 11208532131) (lf 3342663) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 122610110881943) (lf 16980484331))) (node (node (node (lf 1433759) (lf 1144050661371723990) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 3416479) (lf 129204361715875) (lf 129204361715875)) (lf 46734412161093) (lf 69825364418591)) (node (node (lf 10330320810210796666888) (lf 17249050873) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959857203) (lf 1884262) (lf 3959857203) (lf 3959857203)) (lf 114912455598217) (lf 15772442819)) (node (node (lf 4228128799) (lf 3375401) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 128657893703776) (lf 1531963) (lf 1531963)) (lf 16040714439) (lf 128108608659625)) (node (node (lf 55528894308389) (lf 3260753) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 123709622509721) (lf 69826438324327))) (node (node (node (lf 12013707411) (lf 136904835801273) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 105563317338136) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 140202699579599)) (node (node (lf 101715631349897) (lf 3293443) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538930286613) (lf 139650460008506) (lf 33538930286613) (lf 33538930286613)) (lf 12175328519692063703115) (lf 130307766132901)) (node (node (lf 14966841503) (lf 3309875) (lf 14966841503) (lf 14966841503)) (node (lf 7010609527555859234970) (lf 138555109113976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 5839167571) (lf 136904835670185)) (node (node (lf 1026919682631073957) (lf 3440987) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356260921) (lf 9150593986187843240088) (lf 17114718383))) (node (node (node (lf 99516071190675) (lf 16980476092) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 116559507521576) (lf 4228243499) (lf 4228243499)) (lf 118210990497987) (lf 1585320401323032608)) (node (node (lf 120407194837147) (lf 3162383) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571364) (lf 125357748158536) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436448837) (lf 13208337187768711561254)) (node (node (lf 123705863938201) (lf 3277119) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311925) (lf 12544200348022960848916) (lf 129207851638955)) (node (node (lf 22542605918217) (lf 3457381) (lf 22542605918217) (lf 22542605918217)) (lf 141300197728441) (lf 53332555817045) (lf 17248936113)))) (node (node (node (node (lf 13423018121) (lf 679987) (lf 13423018121) (lf 13423018121)) (node (lf 1400875) (lf 3359091) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 53332690034719)) (node (node (lf 118207768879251) (lf 1153061708313116862) (lf 118207768879251) (lf 118207768879251)) (node (lf 1369121227842879528) (lf 128654940913716) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 12101532530700077023240) (lf 6913024067)) (node (node (lf 6241361941) (lf 3162395) (lf 6241361941) (lf 6241361941)) (node (lf 101716973658265) (lf 136353804124246) (lf 101716973658265) (lf 101716973658265)) (lf 7449731147) (lf 66527500755017)) (node (node (lf 11476983971) (lf 3457353) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 1108007568621101254) (lf 130307900350669))) (node (node (node (lf 1204243) (lf 991288) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 3539325) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11953868503918762827842) (lf 140202833862875)) (node (node (lf 10330428900450345582600) (lf 17249050817) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840787) (lf 2080894) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443769540) (lf 59930162520133)) (node (node (lf 6375596059) (lf 3522857) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455804051498) (lf 126459138850916) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 53331750412361) (lf 136904835915977)) (node (node (lf 125905424130211) (lf 3424597) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405471) (lf 123709622493385) (lf 69826438324271))) (node (node (node (lf 801725406134829203) (lf 1121531562716496056) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686309) (lf 119856968712216) (lf 11879686309) (lf 11879686309)) (lf 1026937276964839618) (lf 9371954918371161194654)) (node (node (lf 7969822190145161576596) (lf 3449251) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464594523139899412) (lf 119859653066816) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206375243971) (lf 1062977070778040484)) (node (node (lf 53330676293663) (lf 3473717) (lf 53330676293663) (lf 53330676293663)) (lf 846779546229620890) (lf 6107619411) (lf 59930565173323)) (node (node (lf 1324114368627269666) (lf 3318163) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 11806208975238779568160) (lf 1794139) (lf 140203773485231))) (node (node (node (lf 117110136283283) (lf 210015244632158) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 125355600674856) (lf 7449600047) (lf 7449600047)) (lf 127008023060679) (lf 141302345490641)) (node (node (lf 102815008776339) (lf 3293455) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163456660) (lf 138551887888456) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497029) (lf 135805324288199)) (node (node (lf 1008894837821505688) (lf 3408193) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723570810909) (lf 118761551593620) (lf 1062978719843958954)) (node (node (lf 89464347826474012186542088) (lf 3408231) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115288670369) (lf 68725718605909) (lf 15906709681)))) (node (node (node (node (lf 147339658756124) (lf 1859763) (lf 147339658756124) (lf 147339658756124)) (node (lf 10994520702001000833058) (lf 3506547) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235375299) (lf 69825498701903)) (node (node (lf 117657945956498) (lf 141304359002337) (lf 117657945956498) (lf 117657945956498)) (node (lf 11879702697) (lf 1523770) (lf 11879702697) (lf 11879702697)) (lf 128106595147973) (lf 106993846205060452603936802)) (node (node (lf 12684861595) (lf 3178785) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184553) (lf 125358956118106) (lf 136902151184553) (lf 136902151184553)) (lf 14027448523) (lf 66527500738601)) (node (node (lf 15235113123) (lf 3195211) (lf 15235113123) (lf 15235113123)) (lf 9298023808193998979228) (lf 9076798002144061472918) (lf 15906676941))) (node (node (node (lf 5570207763) (lf 141303956299993) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 3441023) (lf 3288703019) (lf 3288703019)) (lf 117111478853827) (lf 123710025162911)) (node (node (lf 119307817394327) (lf 141303956119745) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 117660227125306) (lf 12148170899) (lf 12148170899)) (lf 8560262142083443753096) (lf 13134568226422340206660)) (node (node (lf 10805829783) (lf 3260715) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559963) (lf 139653278580836) (lf 105016045559963) (lf 105016045559963)) (lf 114912858317001) (lf 15638241481)) (node (node (lf 99517413531813) (lf 3359063) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 119311307448473) (lf 16040943847))) (node (node (node (lf 46732801122323) (lf 208915598770268) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 128653061865496) (lf 15906218149) (lf 15906218149)) (lf 56629748359235) (lf 1843297)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (node (lf 101716973740181) (lf 128655746220096) (lf 101716973740181) (lf 101716973740181)) (lf 129207314800843) (lf 1892455)) (node (node (lf 53330676293657) (lf 3277113) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026797) (lf 6107586579) (lf 13355938164705535475786)) (node (node (lf 127005338427555) (lf 3440993) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421881) (lf 12765570287955625000986) (lf 16040960233))) (node (node (node (lf 117110136348821) (lf 1720444884026638398) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 138549740404776) (lf 16040468655) (lf 16040468655)) (lf 963883583378350274) (lf 1153045214564909264)) (node (node (lf 837756402579759250) (lf 3277077) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524816023605) (lf 123159530176596) (lf 66524816023605) (lf 66524816023605)) (lf 15906480331) (lf 131407143297191)) (node (node (lf 2617548835) (lf 3522881) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 118761551593620) (lf 59930565189709)) (node (node (lf 101716168335525) (lf 3178857) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595480224) (lf 53332555767885) (lf 17248886993))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1baa6a6c61b10ed352e0af800f060e02da46bc8d713d9352638888329a8f1c3c4194d458f5e1bb26a1c71f1065350621886be9a7f109c22e84949a7b15644624d3b8c1e179269cc77d10c134de39888af10a534d6457886897430d6c17748c994522322465c8cb085a2e825c3cb87005934ce3b2876109da132a698c06105a531760328c5c9a5f0bfc157835d05a1238e471801e9a5b0c1441b4d2b8a9e34a6032856a9a4f10cc35f48c798521afa462c8c71189349623285829a4728d446d856a9a430dbc4314d1f80ca0b4a68ec43314271afc61385688f7b00b43de88f713ae284a68dc219043a177c2ee80e101ca13242628b7c9a33306c360499d944e267268bc41709fa115a682c8b71a09326e2a48c9a87230e4c1c84d158a06140436a4d138f96077c3824cdb88fa336a688c7031a1f1c243e581e09a1b342c57685ad15d1342e2d885c3161d34263e5880e9a072be43908b3e8f5321a43d387a91a05341e35086d89a0b21a43d287a31a07009c1c9886c9a030c0400780b699ff2c6c2d38b0a99fb33ec578872114f133ee389871514d933e6295851f101d33de3e68543101d33d618e817301b533ce2e2868699e311d43814cef8c7619fa5eac7cb17a933b6399870499d7110436c4ce985fe20da673c29f101d33964088ce384fe201a670c2a30429337e0da8cdd83b208424cbca15132d336e3e4870299b31dec36a4cd7863621524dfc31b10a5237e46f89bf0b05335642f8cd3982a28aa668c7c11791333e518885e999b186c6488ccb980e160a4e1ca25138533265d58582998f28ec4df4cc597ea27a24b7c02d076223d4508896e9987070c3a086d6996f0e5c1ca8cb6998311943754cbf8d46208265ec0fd00ad32ee0e187410d461e3436b4cb99206289c48f4c7f8a1e31fa61bc311186d32de3d18026996b0aec1bd82ee91f30c4415483f891a700b446988f899670d9c19c49f593ea28ec4c849b5936a28bc4ee4cb1882a1202657c7b910ed32b6307887a99570e144374ca981fa0d62653c79f004d24de46e8936926728944994ca5982a27a2651cc9910c532866148bf2993f1e7464ec44d0da9326e3cf881098ef1e8c63b4c9991ae255264bc8d7136d325634686ea99271a343774c918c3621ea647c9eb126132363278c8b8fb22242644c4770e05321e60a89da985f224c6178894973b0a1c01a4a39973a28e2642c73110a1320e4a98976990319b463fc51110ed31f618a885492a728bc4a94c7b8e2e20e263cc99313d728bc4f54c778f4a009a489c9e5122531d64138be298e71d244284917944e245a638c74f183931be0a783c898db21ec28e887898d718f444a4c6985760d4a633c02d01d223c448cca29123131962c1851b10ed318e154840098c30bb436d4c5f889e009a62ec54f0ad924d61b0886291b3236449a4c5b903231664a88a3b142d315e32284df0bd931563d48026987b20ac61e4c538e72314618f8852989f1f1c4494a2d945e28b246ac8d5145a218a626c8270b5a22fc4284c4b982a2542624c5a710ad311e2d388549877209c2d68c3a988b0c544294c438b622142620c3b916e930fe30a887a987b168c61dc63d0b3530e632485a0986f0aa42014c3591ba256a619c2a9042530c62d68bfa985f1944616c7cf006930ae46f8a3910f10e461c8802691b7236c4dd4c298ada309e4f78a151371309616a8c23937630864f28958983f28bc4da4c1d8632215a60dcbb112ad30661888c178386083260aca3b1471304e32385a0982317cc4314c0f8b722142606c33712c3237c4b04c0b88ee2ff2604c72b10a1266646d8998980f270c5128a3e980b0c5445e8852980711dc384498d91e6288c4c64c018d2a20625ffc5570c4611a42c14bfd8b4a16725fdc8bb10a12fe648e893f942224fa5fbc2af06ce0b425faca3b13e92fce21986c297e31a343604bef904622942e3885497db113c2b98beb85ea2fa61c68be78716009a5f2c55110312f8e2d3859a97c32674513898497bf1b6436b85050f42009a5eec6d90dae14142284bdb8a5e2f2a5ecc7db0a5e00d25ebc2330ef12f563e4803497a71efc3bc4bd1904a20825e7c68f0efa1d7a5e6c68f0efa2dcc3af8a2b140728ec5014bcb851600d25e4c823114622425e3c4ff04aa009a5e2cbbf11312f0e3e78ba6978313fc4344bbf87820efc01a4bbd913a2eee3e6889093f728544fd4b6b96d600125dcc0590ad52ede41583c10ca222625dac89d11252ece07e85e6976323644f74baf886615a25d6ca590b922bb25d5cb9d137d2ea63c78770974f19345d2c64b00692e8e41486a910412e864648004973f23544da856a973b237c4d94b9b87121e621c3c389070e009a5ccc2c1172f0b0c0064b958ee61de41308b9389fe009a5c8c78f10dd2e3e3e08772971b22744344b8b89b2009a5c4c7d500692e1e4788b85803e2e0e46588e4918b23140024b818d5e13843bb4b7f80ce2df6002801f118a289c471479b8f3623ba5bdc99d0f37289c4d447998f361e640134b7989be2dde32585e496eb0aec1bd835296e70dbc4304b7188ee165a5b7c43315d92db626d842096d700b44648a2911e12da6478802c91af235c5184b678832105c3b84b6583b61c225b1c07d0af52d862268b5f83861b625aec2ff15412d6e5508b598612299a5abcaa105fe2a0a5aac11d004d) (q (ReplayFast.packedGroup 6 0x2bf2721c8c10a96203a720c44b0da938fe1ac8351023e2e52653c7a1194d262e513898a9c7b21e471dc3a7154138e64368be38bce1794130811f1782009a1e3c14b029e2f8a1e2c3c7005e0f126ebca3113be181c6eb88629c6f18bc43d4e3588fe1484297880a9c671864336850d0b05385e01180250731382617982ef024a020a6e0cac906c22b7a68ec5030a9930be3468d1c977b1d2c6a9495b904e2ef4451895b185d284e2a88a1292b7228c5f28827177a256c6e087cf04fa36bc31e8e171c1220345418e3198ee38be1cb886c9c5b286440c4e2b8916199a6e0c827177a370401a4e298e7a2ab2713c8531c470c645414e0f88662a8a6e0c8a3104e1944448814b17c633445de8bbf1c4e388c5f28dc10b3616842da845b0902107441082ad10d21dec3ce87df10a60c645568e0519fa383c5528aa3149610cc00786bf18f331e424a4e0f99fa383a713c827177a228c323889511221f3c01a8e25828e179a711c827177a228c3e38dc9190a1cc444986510b1a2e74385495b904e2ef4451895b1c43343470fc7cf1c3b0efc4494bbd8c9e2ef270dc29f0f9e203a70cc28703c13846328864f0069256e4518be512b621b26facad715a631645684df3957a2aec5608c598aa22eba5f2c8270b6231ca4ddc73d0db9256e41388a31c221f343e789bb0b022e34130879d0f461f7c429885105f216d42d6895b0c8e179c4f7c11f004d26ee1578df492b720c442d8df30f821f1c1ad895b13762cdc58f8a5b1672019434a8be518b20b4a4ddc7c706b610cc4f78b21165a29742a885ef00ca26ec2b44e119146209c6d788930c7a193c3288df71c2221442d883c304fa385e404880f0f461532708c8a3104e224c6d7864f0ca237dc323870f0e621cf43a4874b1c120d6c1e1827d101a1dec3c78df91c1a384470ac2af153d38465568e051c1e3844709c2fb1541384660d8b031ada2bc2707ce0514da29cc7058a6e9c1b169c2bc4e0b88662f9435f8bb1143938263fa88689bef0eec01a4df5953e343601a8bbf0ca222524f7c89d171a1f7c42982f910a21dec3e387c11c0a0d6c4ad871308661afc4f78a1512ae0b4c0328a4a92b72e341ad87cf1a1a294463b8065023e0b4c6fb895b15d626042a885ef137a15aa6f9c7c70f9a1f3c6f98df5154a2e346fc8e090fbe380442885a7154d306e0d78c1b1af938267008b17006a15e42be85a50ca232c444a8e0782961682700c82310562c5a6e0cdc10b4137f6004800b1b7d37d63e387c11bea38143e787cd0f5a37f45828b03006a2e34094877b18ee04141c4811f157a0abc6fb8afd0aae38026fec7c70f8237f4702c68d0d1e2d02701c11f0bd537f65c68df91bfa15f2647cc8f03ed380640c8a1d143228545178a0913821d7c3b08bff098a08647034dfd8f5a1f1c3e087cd171a37f46fc87e50f461f7c3bd8df30846341463b83891c0a380470185789c0f086c5c348ef944e23ba701c423058e381c50e8a1513de1afc36287150346382457a84531046380a704c5bd0b7e12cc53e83290429381e70485bd1c0e2b2a704cabb1c0f0abc40c4e05858e2d0c41188510b7a114c701c009001610646df4c1b98360b426fecdf90f461dec2ab857d084631dc6ff8579023e17ac6fe8b211c0311943898dfa9bff105c2724dfd964a16f45754dfb8dd6331435f4df9824a31da6facdf30f9e1f043e38b3b166e2ce458088230d2a2e343ef8c7710a20e2408f85a70b7a16e45628b1115de2cac15784651bea35942ab8b1f1bef2e9c2f34d65903235942c14df58c1e18442f38b1e9be722744518b4e9be300b404888f5142224226f7c2af05a137b62b48c270d8537ae44d8823112137a641188a310a1379e3be885e9bcb325c2b449b7944a26da6f1c34d104137863e8889093db28944f64911944a24426e9cdd31481377e45388549bbb22f46424ddb917a31f26ecc76f0bd935ee34687151af5265651289949b9716946e54dd7822219a26eac07705e1374e4fd86ea9ba31dbc1ac4dcf80aa03fa6e6c7ad0ee5372e4168b709b9322746d4c7c71b51371e2328dc58b061bac6e1c9fb138937062408009001610746dfc2c5104132164128c849b7b076c3824dbb8f5a21e26dcc2bb197d36de41585969b6b0afc4104c9d8e7e3272610c6a103861cbc36c49bb937630841694db3884615a26d8c3a710f136be41588909b5b1a3c36048f391e600b26d5c7290da936a641488909b4f0e841fc4da5990e19a24f1c9e513c5368e6cd86689b431dec36b4d9f86ce218a6cec7171065366e66389da988f209c6234d9980fa03726cbccd310c5365642f8d9399a621da6c8c6691b1f218c6c6ca2d13b9362e34a86ea9b13037c2ef4d878742224a6c0c0591b01361603b82f49b070c9c03e832c9b03108c2bd4d7f9ace20826bec1af17e135ee0d786c29af316d466b498d931a00b26bbc4770e6e16c425e4d758b62215a6b9c15f0cd135c603282d49adf28fc4fcca2513f135b60d782d118362fca6b5ca4311b615a26b4c6a90ee1237e22d88de9acf001c00486b29acb27045178a189ac7153c2328bab8866160c5d585689ac30c2c41b4d5f86b6218a664ccc91aa1357639188389ab7153c2b44d59832a20826abc7ad1121355638e88329aa70c644294d518a9e15aa609c82b182525fe52283d711bb23744bf4d4f8f5e) (ReplayFast.packedGroup 6 0x3cb615789eb12a6271c3468b2d104a3cdc17c88530e1e1cdc57684331e593cde6f7835b10d932e62a882af0bde3cdc4e089dd0b06161433386690a1a04b479d82fb060232e42ef89cf136e3cc44a14cb9825a038407281611972024279dc50d035e154479d86910d263cc44d989bd130230d42ef85dd1bde038407284e91e413cc634986910d1a15a46a8843300be3cc279dc1af0aa20abc4a189451032273c46d8c350bbe17746a88a151bde0384274806506c63ce60b088d112453cde2f78551055e307c4a98983138e15a46a88a150bbe177434686910d261a3c219843500ce019402f80e31e66160c66389db0cce19a42858f3582c213344d189229e67144c798c46b000a263a797c2af183e271c79585690d1a0be42198b1315d2209439b88529e5b1b1c3bd88689e570abc60f8953138e0b546f786910d26019c02f8363118a238c794c5ff086a15a2793c4cd1e4b23344d04f239e162aca78dca591e36295a777cb511dde20ca790c36316f93c7e46280e31e3b247c0b04f1b8aa217bc333866918fe23a44918161020e043c2ef856b1e3326dc4e74f17874e2854625887a9e2b24645b44f138606350c5494f118aae1612787cf0f06120bfc5324f0f94d60c0c5434f0d94ce0c0c5414f0b94ce2a0c784c303106d28561ae8a149e0b3c147838b1d0c4a2c3a783c6150c362c32782cb35163618445944f03844a1dd2780cb310be62c9277fc5230a5a12f277ec00d083a167277dc2331c7d3be625584b110153bde03f838d05e10c36533830d14953bd620b85ea9de72ac43be8aac9de32cd42f98b289ddf2cfc38f8a809ddb050c0bb4eeb850a0a240d04ee983be1c32773c2331d221dca772ce910ee13b8e01985291dc31de44f282349dbf1ccc3814edd829a028276dc52d090d351634a8d449db32a7c76bce3b10f53b467688ed5969a1df459f4ed3829203fa768cb4d1d962cfa767ce051d9b1df435f4ecb8d1e1afa764c02f0cb53b1e3588657857a2082329c6570062194a762c7e70fe61dc2761c6af10413b060a680a29d7f1aac3814e2d857a20840ca82ee98370bc417b82bd039128ee5338307149528be5568a23150527364e6885f10c20d9c54885f3151d28a612787729443001c15f8a20944f008c07f4a258db6275e0c889d6944706bc5fb4a2180ee287e17982f104ba072250ec4e109b2114c2ba49cd939a217a50dc5bd142f1cdc42b4a15855e0bec0d782d09423138421049e78e86215a4f2c77104aa1de24ebc251038d27465b386a3089e138c3b849cd958617cc56049cb835a2fc24b9c7151835007e4b9801e800b25cc002490b92e6242a016c9d70059233e4eb88ce934b275c4d2492593ae2492480c9d7120123a650888e891a3284446849af942226ba4d1ca1113450ae651182b8919b288c466495d94462572494ca231251241e511890691fb288c47e48e19446238234fca290d3d267e514899e927728a449d496d944e25b249cca271271240e5138902928728944a1418d944a06324e3ca2f1c59104e5178412930728bc4e64963945e258a493ca3b124d260651d89ca849b26041264969930225a248ac9811229253e4f289d0929b27944e348ed942a23b240cca211031251650f88189287286c40c4927942e206247bca1d10311a7e4f3869e8827260c20942b9929a0ae247ac94f057109364a2824c91db250c126418d924e0632016c8f7005923a647a802c803f23b400f48e791ce007a468c8e9003d00164688004919f233c00248cd919a00125ebc6b117ad382e3478e0a9adb1c846b64dfb8d1a37ea617c713185d3af641b8b309aff01546bf47978d461e5a739c3231ce5313e4148c4e98a31d146284e65864639926bec7151af9344e3568d1297a71aa45e94d758e8635d2737c2511cdd0f1e41383c69d770c5465a4e5586223952605c82d181537fe27e8dfe9d731d1442b4eb7836a06fc11b4eb582be0bf41eb4eb3804a0e7a758c01301b53abe26f85e49d5b005c1098eab842a3aa60c781e698031a1433f81730ba128665178a1918013a9e0b684029d4b14c4291880e9d4720242928810990f321c3364a09942a2822750c4770b5612da74fc01301b9336e4168cda98a720946294c89905a322274ec2d112ab28944aa4a05945e281274dc11b07f93a2e414889291e3208c44948e59d1a1ed401688f11452239474587850f06007a74cc22305191e5e3cb877109fa1b5274bc14906a53a562ab8afa9d27016c0584e918f221e4c01348ef91de00b2747c255046d31ae4158c6a9b1711946c54e8d8c0e0ddc4314e8b90c2217c1bb83750c0a007a744c62110f53a1e030837705a53a1608b82d291d7007c4eb88ea9d0718942ab85829d0317cc57e4e7f8cfa2042281c8090a06203a73ec28f042939ee41188529cf3050c2004e77945a2702464c8c900092e0e00f8b831291261e51189869ceb01641694e738e9e172442c4e71809a04740434e6f83220732736c01301a539ae0cc819706a139a640f86a30d4e08dc1a84e678f5a116c3814e658026172406d4e638be6217a730c5c910ad397e3d788768f3714ec3cd802c9cbb08cc1a84e5b88de167272cc74f10ad35d64138d749caf209c42b4e55838632d2729c37b07f9394632388989c9f04f408d81769c9b05ac725c0fb02a139263a588529c8f1d144294e458aae))) (q (ReplayFast.packedGroup 6 0xd8c7c8c1ab05a13e3e09685a71f1b209c7c5c73d10a13e262af855d01c62daa7c3ca4b06422a827c2c99d11c53e0e4da85689f03278c3334f7f8f2a21a27bec8070a6a124a7bdca4f1eea2b4a7bcc3211db13dde0f0800b031e2f727bac0650bde15aa096c12d1eba2ad27b9cc911d6a3dc646e8a449edf1e747b6c73d0dad3dae19088589ed328fc51e8a4512aa258c46e8f6785a60ce475a83d7020e00ec0958f6581d201ac47e891a9ec71a543d789c71ec328f443b4f5f8a5e11fa7aec79d10d13d6e56e8f4116813d66350872b104a1c0a7abc79d0dad3d1e6828ae09e87155c5544f2d9e122aca482c6a10da904b65568653065e04b44828f2d15362d3c7848a7e9e5b3cb458b8a711e122a32796cf2d14ca350c54c4f2d9e0a3d1c7a18f2d14e63c245924f55875e0eb45c34f2d9e5a2d447a5cf0915013cb65338561035e0abc2ab89c7147a21ec1d38945129e2534493895113b63cb46b24f439e0a1a3c7a58b5119d23d0a7a5c68f1e9629f453d8f411ea73c3c41b4f4b9e2e3d2c7848ae09e971a3c7848f499e822d22796cf2d0b093d1e53a8f459e122cc2482cf05120a2a9a777c0a70cd124164828aa89d7b1cc44294df3904a3af2482c905155523b60d6835f052a08644764905920a2a0a4d0c0e516f924162ab82af120a2a0453f89a1138e28f443d83a71a0a29aa4d0c2af0ac21a3434886930d1e29e453d88251e8229ac1d3835d192228fc51e8a4512aa258c46e83391d6a03840728a47118a170447d885500d60be41694905855e155c0d78eef1be624145a98c91147e26844a14905855e155c4828f4493431a3c34986910d1a155c51f8a3d13da270c4c189a09be70abc2ab8df31e8b271c51e8f2190f62ada6f9c5f10bea06bc2ab868d0d221a4c4828b53168a324478b8825147e2b8c79b8955138629842c28301011a3c846f749058d1e37cc3498691035e0abc2ab8c91147e28f44aa89c312c61614436835b05ae37bc19c80390602038c464890501213cde2e08f3e9ddf06bc15785570ac23bbc4938945138e35944ed8951129a253c51e8a150b0a2adc796c139075a21dc28d88e911de23fc4918f2d0bbe19a40708f369e5b0abc2fa85f111c60d8c16b8def00720c040354eef956a1a3c7968953142a3bbc7a1cb4d1e822b92777ceef1c753cde1988161060237ba796ca3d0d1e2adc793c32f1db23bbe7a08ab09d7b1cdc4284df3969a32e63c78868935f0e44435412d9e6e0e8475e812d14d22b145428acd135e3c2456549af9bd632e455e8ac10aa226bc70a89c6935f37ac65c8ac115862afc3088abd0aa217bc4e089dd0b06161433386691c2a143455e8ac10aa22b0c2f78927128a26cc4a78df30ad2177c24484351e9224744d7853a99731a343478ac70fa22b22096c12d154e2aac3088aa8930b254450a412d99722c0459e8b2b15262c4458f85ef055e153c0968c1f1306271c2b585690bba104402f84eb130a160c66389db0cce142c7774f13887200144c449858bde15a4275856b00be10442898eee825b153c15785ef138227742c185850cce19a40968f13124e26cc2b5856900ca017c202848b09de10e44c2890301213c4e2f786670a1a103c4c589b31302177c2ee80e509d23bbe77786990d2a3c9a777cdc9166d262e207850d0ad615a402f848b09de262a65ccaa5154e2aa45558a831972299a75ecf051e863cb4777887b147e28f452189b71386278c75e8f4b1e8e3d4c2ab85830b0a3d145378f13160d3d164c185ef0ad617742b48669021e00e420584eb08663d127a9cb171e2629c27a3cb3b1e2629da7a2cf471e8a29947a7c2af138d3d2e5398b251e273c4c41b4ebd94ea2cc47898ebc9e873c145618abd159e2b145428ac1157e17bc43d8f4b0aa228fc60f8983138637cc6ad8d510bbe1774244842d00ce017c7a74f2d9e0a3cb45858b0114de2bf457d8a8b161221ec78b8557055e28fc56989430d1e3cbe7a08b049343177c2ee80e5119a26847a185829e5b3c147968b11163629c45868a8d161e21ec0d785510bde3cbc51e4f3f86422152796caa90a9e3cb45958a93167e17bc157887b147e28f452189b71386250c4c189e30ad235442c1840f0bba199c275848b00be3cfa796c54f1e5a2a745328a9110f617bc51f8a3d148626dc4e1898313c615a46a885830b0a17743348433086a10b408780391e8d3cb6796887b166a32e45404f2d855e153c51f8a3d136e270c4a189830b063cb42f785dd0a263cc2796cb3314ea06bc7964f379e463cdc7a8c82311293cde7828f3715862af45678ac5150a2b0455f85ef0aa23d2c60f89831be615a46a885df0bba1224216806700be3d3c4a68cc71486276c43d88770cd204bc28b82771e2b3c540734f4f8b0616147a28133138e039c1588f4d919a246a7a5cabd15862b042a885ef1382277451e85830b0a199c334887b10ee1434096827711a623a44d8891d1e92177c4e789b71be615a424484350a753d260968041020e039a476c78111d93cde79b8a829e8f27ac2898f45138e0ad44668f331342239c38a84cd0f02272a7a2c68d0d263cca79bcf3715493d0e2898f33099a1c8421884ed0d8d3d06434886d07261e6279bcf3715593cfe289898b887226144c588c50d3211aa79ec3ad1be13cde5548f3714cd3cee4e38a3c9e6f3c145538cb91555) (q (ReplayFast.packedGroup 6 0x26f2612c10917c709c463349bd90da2f8c4344901855e175c4808b010f522b4c1d3835d05f63da443d491580763d92480cf171a0a2b4a435c32f03d721b443482611c7207ac3ca87a7004e159608f81250bd615f41b1c5291bfd02ce64880b3067107ae436886904c238e40f58125004e2f042f5804d1da507ae13085790afa16f42828453004e105c7014005800a2a0a096c7bf0e0500160028aaa816725a4522400583d604b40028a81165202cc7848b5081672c2c2f7855115020abc4138363167e1314531830100ca09346948565034626cc4de860f124e24543458f8d0b622be400780b301161cf436c8bdd082a16822b2c5ef0aa20abc1268d29034a06ac4d98c1f1302249c4ee85df0bba199c07080e5082213a45be4363904e0abc0d7836314c616d4428885506422b9450a8951124e1a346ae400583d604b45338565000917c61578f928acb3c245334005800a2ad2148c5b510a900160028f990521131641385b51f150a465548ab310ee21ec1d383ad075e0abc1978827154a15442f78291098a3c7c2da8a5b1e363dfc4ef89dd14be250c4c1875b0bb913162f78551055e0c040328d29136626f44c08c350bbe0cc41694291904e06bc14885b50b620d8c78d8a5113be10cc4db856886c70c04126429190aa0be41268f79149509360328c251a51001652189e3147a260c51f89b7055e15945838b250aa217bc30a89431a52177c2ee80e101ca038c0028b3b049a3dfc5a4424d882228f44c18a451a361a7426284c70eae232446288e316d20d8c0d58291049900162088f170d1e1a4c46480051242269c0b0866b09d2142c2664565947e17c430a8afd0aca2c7c39e882712aa24444db82af10a2214c2da85b105f2295c575806505aa0b4c68081a503560d943308d290ae2327c21788e28acb28fc4aa82af142a15922f8c5f115fa21ac58f89011efe2c8a480c8271486278c51f8955136e0abc7c585b50b62295c575830100ca0b5416981a3034a06ac1b2890111c6327c7b1856d1642108c3958d06993f154c2aa88c4920317fc7cd486b855e3c5c2b2cad70aca1a3c7a08b228acb06bc4138a3f13da28f44e385650b622bac3908bf28acb25544f6885110aa1c3c17c86c30aca0b522f8c827147e26dc4358c9f0be224042a885ef1a523c7c2da8a5f1efe296a78fcf8710a924f61908a4a92032c047bf8b048be3291446e8a3d1306258c51f8955055e0e9c1ae82fb1d6a0ce46f782d3066e0f5407080e5034a06ac1498221128224f448088eb00d617c42a885dd128610444664c9f993e28fc4db8a3d055e3e2452189e313062a942a885ef1286177c69486690d3a03840728f1e993f209c52288dd147a260c4b182af074e0d7475a8337193e16d452985510bde346a64fce2910a121ae4138a3f136e3c5c64f886b05f20c0442a85b50b62294c52885510bde2eba435c1af104e28fc4aa8a3d055e37bc1ad8f2b138e21ac2a8870f0e4221442d88ae69e5728fc4db8a3d10263d2c2da8f7b1e563cba7a5c68d147a3d2c4098f2a9e973214581486b947e27b443586c0993f28f4157868f138e15445524c4780ca291a0f5caab03d62a0a2afc55f119907ae55b81eb025a0abc6238a67193e0c0c7a38b3d163e2ce430a8f4115b60e9c1ae887b147e29144aa88dd05a23e8c41a4f4786063e3a793c0590af121ae3bd886a993f2ab47cc8f17193e1c3c7a58fab1e8d327e64f8f5b169e3c9c5a24f5b9e2e3e5478b8f5b1e4f169c6424c9f956a3c5c7ca868d035e0abc2d3882710aa0be464f8a3d1e4d311e5338ab703d604b46238ab49e973eac5a74c47855e3d2c623860f0c2a2c7c592868f035e169c4138fab0b2e2154387845b05f2327c4fb8d4f190a2c82623cf4b188e1c3c7d58b3b1e2e3d1a7d5c5a7104e2142623cf4b155a3c5c0d7868f188e255c5d886c308463d1c7d3c5a70ae9311e62382af05aa01647068f46988f0be46238f469f2f1d245774f8f8e3e20d27a5cf4b0b4a3e5c387871f0e322cdc6e58c0b1e16053435586ad0cb2003477f809700293d2e7cb871f0e462bba6aec731168d327e4f589530d86360416a41eb825a3e3c0f5860f1e9629d45988a91060635746e58c9e9abb2cc41818d5d15d93d2e0f58f4b1f3318545544f4b9f1e2d447a58a9c9f131a6c2ae89c69e9307540e98b6a83d707ac7ae8b52935f0d7416941eb9f1e07ac5998a7516622a4418189af193f2cb438c8834935f1a8439488350e46327c57641eb9f1e04b455a8a83135e3e6451f8a3d148629144aa89f912c6278c46e8fa714fa2c947a48ae1074e0d740f582fb07aa07cc6f74f49855e3d247b18fab1f122bd27d5c44d0b4a15d27c4c55d0abe1a543d782af0e36351437581d503a6118c4668f89118a23cc1d7833906ca0d8c4718fa98be23e6a7d3c8371a0a3c3a0f5c35d074e29f47bf82fb16920f546f781eb1a893e964198ab29f3714e43334f9990f621dc1d387af1a0a3dfc56f49af9f3626bc1d3887b147e29144aa88dd1f321a84674835d14fa0bec3ce8def03461b5a7ccc35d168629e47cc82ff1a5e3e8e0f983d4935f3e6c4d78fa29e17372c6058c890a62053432c49af9e162b84350879d0daa113c4d74fa396863c2453c4fa18db21b547cfc25f038d3e7668a854c9f371c3c3948f99968629e47cbc30310693e567a48ae09f27) (ReplayFast.packedGroup 6 0x25542f883a7075a0ebc008861f1f1a31fc3028f390cd900461b389551bde069451182af05a617c449988e9005a23cc5b488ff124624b44a58a0111c22e1478d806b02c2181401f866f128614e434a82990022075a330c36712aa37bc0d282af05a617c41d383ad075e367c74688610c0a247c4718b8511a224e449088ff02c201ac01f88ef1286187c204833d12ce25a44f18a45190110263ac82208767175c4b28a31147e3f2c4ab895112b2236448983b31b3e18141b388611d1a175c20488770f5a0d9c430877b075a0ebc2eb88e50cc214246578aa515622abc3548731190a1dc440385bd0d3f13642a64661875a0ebc4748b69123a1a7a204c3ad075e0abc30f861b0cc223a45b4891d12122e14121833d01d2340474943b38bae3f2c4ab88d912a228c46cf860506ce21847468a3f12ca0e9c1d683af08123f341d988770d3f367c302836710c23a341d683af055e2e1447281ab04861e24122833d01d201240008003124e1a7c37086e903e93f361d683af055e0d9c307861f1f9a2da27e5ca311f953f4622686dc9f9f1ed411047258f5e0a640ebc72503ae07e27e6cb850486346c19e4fcb947e25946cf86051d1a0eb41d782af06ce37bc2f8891f034a2e14475833d16d2250430f822111ca21da7e4c44d0ae93f166f785f1034a2df2719c55b008216124b8c4470ae924fe62d8a22923f0abc2f882d311a200ec48e80e8876728fc4ef892107662da2204ca3f13be247448b88e9123e187c1d9cc7f02c219b209dc5d7055e00141b3893f166a2a043008d9f146228ac51a89b7138625844f18fc506060bec1808b5115ca298c1488b1b0a9e356c6a88f4512861024033813b06720cdc0c588cd123603a430e812b0cd104ee1d9813b124b04bc33443b39aa2019c6ad84091e8a153c15783b304de0cf4074891b122e241c466891f01221a4c0b08587131619ba1d9c3b312e2249401681611c653f163008d9f146225544db82af06ce20dc6f7886b0be20b4c5118b510346069402f8065167e298c2628b1b0a9e356c4a1842308121a2c36c88c50e86238c2178af8927f001449f8fc515553f1e15783670f6e1eec1388b2f165a0cdc354873112ca25a44aa8a371bde288c43081a31b422caa00dc2af146228ac4aa894312c20ce419b818b0eba088400d81ab01d2017c16b4fc1855e0d9c47488ef123a3f046cf88610c12182c4718c0d8be2090c60689509f830abc5188a2b12aa25847e083389f8b18046cf8a2b182a21ec30f862110f20d9c1578961066e09c419c8a3112aa26dc2eb8f4511d22da448e80e900ce0b5c2b581811f3d3f0e03382d69f830abc43582d300be03a27a2c55500be15aa49fc0051e8a24fc5554fbf93f623da632c62d18c93ef628d8582999718b46658cae927f299c71d8429060218046cf8367149628ac60a8a3513c63e3451889c312aa26dc1578fbd035e0b5c02f8fb90c36153c49f85849f7b3ee430d854f0cce160c4c589269f77292c71d8fb985222a9a7a2ca671e8a10a47dbc30315653ed633488770cce054c28883fd080223bc12c891f073a04140b044298c02367c51a89e3145630545188955136e0eb41d782af06ce37bc43585f105a6069402f84291f1b187c7c6442991de10a45b44005800a2a0a7d9c8250e193dbe3478a969eaf018c05b4e038e663222214c8e3085223224ecc6930d2223222b2c61b1eb500160028565166627647018afe93b32cd453a82af0bae341456c83a706ba0bec7d98295142a0b4c6f78b2b00ca068c52c84c5161e153c4ec8879147e250c3458f6e93b31cf47ab86318d421a8c59687af165d0a5617d835d074e0abc4a8895912a6258460a88db12ee0ce419b887910f60f5c1ea813704e21474083829511de2da4469891f11c624644ec816301d218c4032855b1aa213d42b64fb394ea341456c8b3105f63e3c7ae8b2a8acb159455a4f9f8aa615544644d018082024a24cc9591226236c4ab89971762019400784331f3e340433284989f631a8c36b4faf8d423d6423d8bdc9e7b065c11a493f875e3cf22b2c565000a24fc55b4fad86ba320a7bdc5c91ef53e8e2a78b1a9f3f10cc390856910262fca7cac26b04ea07d2214c553085215a27c9c83715653e3663f8666927f299c49f82fb1f1734145504f878672346e06f85e6927f299c682893f1a363b5a7bcc73d15b524fe682893f075e3de249fc5d7148a237451e8963147e24fc5504f7f886615c27bdc74310a1310e4138c4285230c8441382909ef3291446e8f4b15413da62e48df29ecb16c425f493f92aa21ac15783a706ba0f546f782d306720cdc1498295034a017c074891b123a24fc1108f6511993d9e39e88529ecb154c34d89429907019475a8c8305a508a635882290ee53d6e2a785849e970d740ab83d69e5f153c4a1486b855e0d9403382d28acb0014435856515693cae169810906713c7e36c86d5031e3e7a78dc9191276088419e803b01d12406350878d12013c2600784989c731a84480c7290dad1596197890115022c2c5a8830310da21a44de82611f1e2cfc3d487950aca0e62480c9011c070cbc682886d10d209841cc89bd023e04942f5857d0a521e3c6ff46c7835e1b1a435c00510d62ad26aeca4511ba28f44b18a3f12aa0abc1d3835d1ecd21ae197886b03d62c2a435c86b120329bc4808d1b8c1e)))) (q (q (ReplayFast.packedGroup 6 0xb4a015c5c913cd006e5338fcb06ce34c41578005005623844998aa50c02367c5158961182a0ce443d8c6d10f204dc1578a2b12c20cdc13883391462255401688e916d2250448e801b0aaa3e7c07481a51f85245664c8d9e91c322f471d47258602347a374cc9905a500ae7e58367055e15847ea8d5d0c2a188471d86e91c2623840158a31145625544b082d3122a0ce2374c2af06021c9430a86e89abb158471d893310f635745504dd38f72118c6e98cae9fc315642c14fdf9b3e36343334fdd8be6367a7edc825155d320617e8c809fb316d472b4fd78a9e160a50bc5c9142d2dc62d88b709fab34c445e80049437209450d4fd39302276a7e7c68d12853f361d3887a9f972ad469888af00093f1676985ea9f77383474385e69e373c6c2f24fb98f1a1b527dbc9d70eed3ed65a4868f16753e6e1d38f3986ba3ad26aec2fb1ab93cd635888209e57003c24a4f1d8292015a78dc1490bd505860b0892391d2248a77ac66d09e219a2749c4c10ee13a1e08e804d01010d9615783649d0b1cb46444be3855e0b4c19c833700be04dc5f1436586ca3a12740c4f9170934c67968a669a030abc1b28d3099030abc7d64c679222277a606c2170ee528061b4886104860cda230c53708c2125a4e6c789139525661d38410800b0014541490990f60eb41d7886310be199c7c6836909e62e1a214c4fb0a9910461b0801182be0f5a002cab714ce00440028411155624cc5544411955610a418082fb06060be400880050822242455485f31b3e28d44f18a2b182a0eb41d783a110b60cbc7da8e3a88230eb41d783a1065e216c3708d9f146228ac51a8981182a278c554861510ee10447da8ad2882318544db83af055e15444a185dd0bbe145c3ad841101c215a4334866709de3cd2370c6011d0110a653384291555039658e82af06ce0cbc4e68d9f0ef613e42fe88e71c1a3c14587887b0aae28fc51e894312c61a2c19c86d701ca1cac46686971659131631886d688530044002895911c224cc41b8b250852254461a8c15146e1b8443d442992662384214856114462c7c2628a570dd221ec51e8a2d005513164998a011456305464884c5161928064998561005525664ac8c35146e367c4b3c5f3155125661d383ad075e0abc1b38def0be20b4c0d28aa90be618546cf8a2b146a260460a89e312b2367c51a89e3145630547c6866911de043c78e49598e4a016c30a8f8d0cce2da45c288c909d215742ee4429855e0d9c214893315fa18046cf8a2b12c2305419b887910f631b413886211f8124ce2f986151b3e334c43d442988522a92020c133008203a2008c011156d24b609c812f0169248634687150d8500460088aaa91cb0abc1b38837166210345188a2b12aa258460a82d3067221e443d8c6d021200ec7e3813718cd198648c80e8881b0abc1b38d9f10c213e4330813b021a045c19c81d785a625544b2413b8c1a23444e94011827600140088a67055e0d9c55288e505f20c0c180890910f628fc51e89551386258c19c8337145a085c06f85d7055e0d9c6cf8e8d10c218141218ab303ae21542bc85751036207441288271dea292c02c80710bce17ac16b800d0a52068c32d81a1005e07920ebc40d03ad242630d8ab303ae21544138aa691cb2384472402b80562386157836711c123962eb82af06ce23945188a2b12aa258460a82d3067221ec01d862101d2246c47e86e900d523962eb802b855e0d9c6cf88610c0a1984370887b147e28f4521891112aa258c4f182d306722e14468803b123e26ac47f802b026604ac035866d016a003c29d440d91c62344473891711fe38cc03580e905ae04cc0d285890b0a103446648e19d1a28c4515895512c23caa392ce8d19323a1a374c61f0c420abc1b386e1146228ac4aa8961182a0b4c19c833710f2016c5f146e18c3e188415783671b3e21843028661170a23ac5b48a0d0dc221e451f8a3d12aa258c48f83388dc30abc1b387b704e20cdc3c5896512aa288a330c2af181900460088a668a7328d44f18668876718147cd41ab8b12160c0228090802304ec0028011076606ac55241ed8e922a8a0d5c3a706020be41d683af07420abc1b3885b065e38ec52585c11e6e3ee442c881b104a186c55781ed146228ac51a8955182a278c6578fb516d218143038b850af206ac02c82d683db1c3c30d8301149617041d683af055e0d9c6cf8e8d10c218143bd85750af2016429c8877147e25544fc82d7035607b45c286f108d22da229cc7ad11ca2ac43b88b670e7a1d2426c845289871ebc5a143b3800a04ec7db8010815314dc33640119f26175c1d9801106ce0abc4aa82d300b63a1c6f781a5144617c44998831075a0ebc3308a33145628d45048961182a278c26188770152247c471833d12723f3c47740a990ee0e9c1d683af055e0d9c3028f8d0cd2199c0168b69015214e4496894b14021c9478d44c3875a0ebc15783670c3e21d44798b69119a2e1478d84c30f061a6c3af466186ce0abc4aa82d300b63a1c02c8a230be237bc1d683af1b3e2184302891f11c623ac7e288ef141a187c330833d12d2291443b88e50f1519864aa8e870c0a238c49c81a50812250c2ac8aa51c1a2a9a008c95506ce0abc16988310bae198451a89e30022181c08786690c363eea0ebc5a70b822952008c661146a278c5158c1512c2) (q (ReplayFast.packedGroup 6 0x32135c87918da42b41358b689dc30afc354881d057a003415d8ee108361c0c38690f58e6a0782879c54b11821a22828c01f141e1e2a7f0c6b9204d26d682885e680cf019c0ae89b51aa1268e26689a3123905760ae86030cd110162028fe0a1e3141422950ef8c4a21da876c5bf010143ae27e84e2a1d3047c07f50e78d2a250a872c2510469438e09083fea1c31aa4414870ca1bf0bc417a831903914376416870c9f2b186c3334bf1913e21a2433c36f10cd07d60ba8684835b1a340d689cb1f2a07d24e5cbf1139643720facf4916d207d41228b849f2b07547ca86ec917322e47a041ad835a43760d38b7ca19f1d2486750db8b8637ca86cc54f1853019461450d78e96216286ac74b17f5245648a8bf6a1a71aa43e99070a1a31f444494fe58fc61a12614c721086630a47f250cf8b862142866c4652197155c3088582a19319242cd50c78e2a11942198f2aa18b0d74157897280c30ddc03082d88c5b18b465750c382d6100285fc557217d3f960d78fe5102a2fca860c7af10f11a4621386910d8542fe3128584a17b180484488171a5142ee2dc88a510a942e61d58b86a16f189443d50b58aae18442c250b38c02356a858c5e50a621dc2857c7d50c962262856c12f026221ea3f3c8990fce2252855c065213942a65168976830f09cc854417f830e05fc16850a984ce0f52853c66f0a1e14ea852c42516f9428e2fb8862a14322bc642509f9056208284ec5510bee15aa7c8c8bb19090db61b68f90a13718046cf50998e6a1c1228cc5190dd5425e1188778a12b0a2c1e4509384620efc1ac509186de0f52847c5350cfd423609f80a2a1171ce442b508986de019430082d312aa28c469050878c3202a2842c74b0649420e42a88510e8a0c9216ac06505a9420645e874910b13f960d787211fc941fe3748860a0fb0784382507b8f6a23ba83cc61510f6177c1d080df06a5308e23a84b887bf0bcc1ef82f48997101c265496b8aa2308a492c61d12490de6468896b06f141de32685e4984701946114f4b874a3d2a83ac3af1d1113c627784f11ab5043e83a83d70226043c6a85075823204546a850738c6e2252838c2310ee51ade51686b710bd41be3df8e028d6f307c4e386b70ad141b60a7814906a941ae1548214a0d316b4833c8bf18f91266348869311890b560d7849905a93f962198bf305aa204c7f2506586462152831c68510921a02830c0dd01b204fc0bc505f82be34ac82ec9b50cd1416e01983c2a0b31bbc82bc08f1e91355e0338435085a2df2378cd570de141564938a2aa0a7054c33450518a5217aa827c0d3209b050c0bc504b8c363b62824c78906e2219a823c5a30af136b60d88daca08b01f41785043804600843d54dc39b861bba4fac9f5092d41063a484be96d7119c2348b6a872b0e541cb8026a07f14140134f758aa23dd281ec0f50bd540ee5188860a073152c25e5037882a121a81ac54b0d1140ce3d68808a06320741a9835904a60e7a817c35304a60d62136c26d030a087a816c1c30dad40ae1b782fb035e40a2802d0050d7d40a64f689550d82409e40a82d0a04b15e47438a1d0bd5408e0a18174886f13ac21b4c5598aa1afa810c693203f0ac44a1412d8d5204b280ec3750f12218280dc6930562271a611c3670bee0b4c611856aa0330c4c65a5017914e0a42635c8ad18d540560a2809ca0271aac808c6ad0019403e02d82b305a540361b782fd12aa27b416c82d100c2016c40a82b10d821b0c3c38789084e2df25f3cef717cd1b3e36786d10a0d3b8640f8ee08c5318a4657500b8f7e1c12804c59d0a5a32c2803c2a1006940162118574a007113c6d550018a921a227ffc2a707fd3ff62a885de9ff70a9c4064ff9916a21b2120c181048208827fbc18303653fd6086813a9b43068c6d04ff3945626042ee4ff192d228da7f7c8db12893fb60b986829fd70bf468f4fe98a9e29ba604c82518113f9e20d852708fd3f96611856c9fc718fc31d803498ab2ec447b47a78f4e31527eac42f09253f2e00f89b09d0b1a84742430386060bec5704fc795ba372c56a4fc38dd6204c2c14fc1904a1cc442b4e13860e25626aec60706d6218a698c9df1bae0ecc4714c99938626dc7ad80a71aa1248e1248860923f0da443048e58f0a21821edc30702be0f6a470c69903a61bb22f8c4170bb313f422941d783ae2a0a262ce870af900461d3801088bb3634337440d8a72367a14ac5510ad107ce06f833c83e31a6c46641d7800a2ada0b1c45d1fc103960ae81170cd1006e02c857c800b0abc0028d31003629d44578b3306ce22f456c83a705f6039457f81d710f631b443c8fc70bb207c45188a2b146e25544b088dd10d60ce41eb81371246058a0f8c3a703ae21e417d83671b3e21842fb877b052a28545fb8b2b03461cf426241d785f60d9c1578a3f147a29144aa8a2d12c623744358d9f06720f5c2fb86090256247a072c2fb074e0d9c157856101ca183c47285d71e0a209c2d3859703ae116c6cf8a31146e25544ca88dd142a0b4c5fb83d5165601640f981f10af6108c226849515d903962b082fb074e0d9c157887b1e2e28fc51e8b2b12aa28b41698bf70be2103402c81a3034a175c07245d986ce0abc180872512a230d44b08a370672367c09b85f71f8110260c5840883af0abc2ec8e0d067201640eb427192aa) (ReplayFast.packedGroup 6 0x3d41ab523788e6165a91ac7af152d475e3a691d6a467230489252318e9a2042917c3bd1bed026e04d800ca45b1dec29a8806a457180430d8d630a9e28fc51e8a43136e270c51689e31ab635442c1885f10c63e5421a811508d21e247e54d8d901e202429a877b1b1a199a914c2090029489e1918e9ea44b147c2145223812a0032910c16b0069487e0eb8a84a43b093c155521b8cf205c4748880c951f153c2a88a8d0c8e2a3a90ccdb119a6457290bc1db042148562d68596a3fb10cc8fe4d939b26379a909c52d173948460c482208b1718bc43d81390b15483e23287af1bf548368ae920b99a63f32904cc15130221ec43b85dd04ee145c3de4ecd8d1e3b32903c4df240b138423f52038a96170c33f5201886647fe23291fd8e2637ea8fdc54f185d47e63088666a3ef153c8fad05510bd47ce56281af14d128be5178a66a3e30bec53351ef82960f0a8f6c05101fd47ae54a8b2d15ba42f452e51e98dc22bfc2fb8b1c932b26542494b7f8aa606a45bf51e7845a0d428f2cd170bc941760af905d1a51478e092839ea3c3193c3ea8890a3bf1f5c44951dd890e476e25d84bd0a02115a8ecc0130429475e0098212a3ab0a2401a51419542400c525513fa00629524c5c81313153cc62a78f3087630dbc1d850c58e264312825c71322810b5618082d49f5f0f348254005858e001277ec72b1f5d3b3e3a98ece9b5b1e046d6470b90363bf2383c70b0e0d0ec61bb83b0a18b1a3489f42d58e420b52002c873000925ae157896a9f5f3a147d7508985f64312801c2fd21110db617d836c9e671e7c801440b88163cca771c5311dc5353e34a8d4e939b1c544e64c8d90563232882c7cb2209285e4128a169dd31ab4774511f8d62447a85dc823217543863e890e0886f101c21b517990462ada204c24308113cf61408f3ca273149c8bc46cb8d9644e2872c19121c94056028901499e333c401a51d3858220828e8c8630cd2092c85690fea39f18542f98666a39b307c6ad51cb9bfe17924dfc9bf0b9947260c78708a38f275c1a851c5800e02028e1c73d180947061b3907ea37f111c2be51bd862e0bca5b2c47f16c946ee1b38860a37306640f051b7833220828dac18f03c146ce395882510ad46c645e8f6aa35f208c4538f36a2831a348a051ad832207228d5c5bf0af146a602c82f6a34f08cc3b951a586de40ac81d51a3862e16fc03e8e9ea343057c1b7829787ae0f741348296a33f1f04455919d8772224a8cdc9830bb933b641487c719d94666160835084e721e41399184a32f013c4104c7d9e6e31f40405195801202028c9c291013946462a78926a31f365c43c518d8c02217a6c6cd8d10bd462e2e08fc0a313186c2a786010b0639dc42f5187848a092c1ee40a98c3e02a28c2c68d0dd942f617e90bca3071df43478d390d820d6c0d182eea303063c0e4517f86123e3a8bec827104145ee10a8213031e07328bcc41b090145de2ab86251a4945d600380fea2e721ec09c858486e70dcc8b8c60b10c545be304842f0ad145b63958852a2d71adc21c516988ca15644c85167811e18bc2c24fbd8a3a3ef2632ccc7182a31928b2c1bd05e9458e51f8876a2c328fc51e89b7145a33642b4515f992e42728aec36110c1456e04182f4a2b313842f2415582aa19a28abc41d0901227e44f886ca2ab03f41ab51538efa1b028a8c8fd00d102260668088a29f01c42e94fcb9f9614ea8a6c9fb148235328a5c54f1b8d452685483d6a28f106422b514581fa17aa8a1cd6f10f14506300913f88661afc89ecbb11466217a89dc41908a544e620c90f0a26f3b7402b4cd98846336442f51358ef6202a385c81b0e1544ce06d80dd0096028a898c53b0cd944be03e8578a25b12f481b84bea257106c3b8512985762a84893c361153d449615488089a331c840d78d191429434641490d08bb32d9c2ec5123948a23741ea51218012020a88fc2330eed445e17982ef024a445a88ec2bb05de446e1c08383004d446615e86a705e60bbc36b86d9024a141488bc261004d445630d88770b06146c235511190361dca82cd0590bca179c26f80fb006a08c41a8828b0ee5416682c82312222178c26f83532227053c01a51118ee217ac298910f81f600d282cc3570bc61dda7e1c739183915665fa8cc71f86160c2c487b9102615642ad90589f872fd46638fc2a21b0c6418d80149d430dfc07a81268b57173400a84b88abf0c5449e8d2b150515762ae855e8b3f152c399882d08ee16ac750910f221a444422b8d170a0a444c88a80350c7e1a0409f859ea22b1f2431d8532a2271f2c385827b1015444639984770b5644344168c0b1b96053431d80351a2600340258578a21f1ccc23b85ab0a96443425e882d0d423a1466d87090f9600d431f859f0132026c00a81db001944364168ebf0b2e1f2c7f148e9930617747fe887b0a2e04d401d810904ee23a44798b69123a23344ec80e7056a271a885c86d10d20e2463b4e2f9c5e1e62884c9ed12aa409c36151078a9616dc33f51058e6a440e0ee87049a831e1c6a05101955e3f6c75e496d917a25b41fe8165004d25b645e82a707f50ec61b38375076225b447150ff8766199c334853702222e1a87ec3bd112943ee1dd8892a1f3229c6295069904e41a2505c6a50d4e003210cc68f0f0208643b1833b12d2282a87bc2bd057e))) (q (ReplayFast.packedGroup 6 0x1ccc6ac5357a46e4d1a9aac31320894d1e5a48b3b169e2c5c5989153194a324291bc30d10713a0637d89b5067e21bc25a80f50696002c1d084230e1e1794268852709be14ac28f8453004e12c4399874d246e19fc4608e8103724d549a35237804e002c22982c1084648dc6acc86f05820e849ab82a7105e356413153579186203412b935126a64d5c9aad35526a54d5e88e82f910754d4e5a48b3b16862d3c8608ca51d9d48de70280330062001c1d092370b3215e440d809d03ca01f40d0934703464d145a48b3b16861b0c65290c0a68b3c3441a44c39c0a4d4c41984c31691360e59c87af166d12d64da80f50062002c3258b7709a2149c28f8453096212d43a68db71b064cee454867e9b07009c1dc81790af2360c8998e870372447237dc00b0df64cd63a4873d08a91bee9a286a70e521bec99a864526754d56787883aa6770b049975335a68a002c39f845109fa1ca43a086d10d4e0b04019933b0bd11bee39f864b0f9a4cd437d53458016108c38784571a2e115401187330e9a4d129a9c879147e27b4361883316754d1688f85eb0bca0cfc30786450c964d129a8c83316a14d161608007074221bc9a8882f1ab24d129a8cab5268e4d3e43d8a3f13da20cc5a48ecf16754d36155934b918620329a4c83316854d1e5a88a81167e3d1c54e5345806600c417a808320320f2294ec31925394d0e18c82eea6832d4c58c861b16654cc69988b10a67f2cb430d8b12a67b1ab45e8533b86964ce60f281a09c0b381459c8695166d4cde99b8b1a8df30b0441085eb0df20d2c0d05337966a42cc58553358da21a9c1608033001620842f285e7105a13441a5845103421d1c0f25333962e186c59853318c362caa997c82f10414cb63008b2aa65717a419f886e8df71b4435382c10016114427e85010bd214cc1a584830df60682994cb7310be2b4c993c60115b1322e4148c8aa64b12ac991c50108a14c86416859ca63f03d40928356a63b192401a531b804e1364772531985761dcc3c88e912473446c91c5317850e0f2298ac14500a2028a989cb450bee2c82988c4650a9e124c4cc8944a61f008c012839ca61b0b0c1ac530b83860c4417b4c7b860a31ea3d9c1d50f661bb2800c8c120014c26154873504252dfe5f98f450ae22dfc2b45307936a4c166ff85eaa60743dc17a5301901a201c13c824f0e820aaa97fc81b1dca3a442ec52fd9ab615a42a88b0ca5f710f425c84fb084136960138be91b49485e0da921699e7152c67952f98e82445a97bc2b7124d4bd62cb8aa6a5e71f4444c52f1a1ee2082977c05901b94bb640f82f2a5a71a840ed92d2a5d71a84381870d0e5e0782974c5a9225d4b9e0df82f6a5cb025c2d049a18d421cbc38240e181c2268295cc47725714b8e96a8702a5c3227465b52df88663792948c6a125214b761b391bb1fe20ce296dc8e3122e039a5dac7cf176948de2d29236a4fb1cec93e52d9853a082a93ec7d924f942663e39098a5af13843b852d588f60032969c72f0e114b463568bd50e194b3e13e880c979714c40a78bca9eaf05647ab52cd901e201c12d82aaa59724a447352c98f8e22ac44b52c788fa00d2962c03901254b0e2f98d90a53f0d84208929f12ed4b0600a84bca57f1f5444c52bd804e113c2ba52bb945a398a95cc73b0e0d4ade290847ea56b16ec2bc52b38032172c06c524b8c72492a958c7c5255f0a7c40552ad8332064c10750918a9e359283dc7b720f53f562788fd4a07f0ef44494da580f20bc21c2c38519560bc403c8c76879f180481f8863106e186c1e783d31b4a324281fc6010c3628ac51a8c1513c620dc64883d10cd117862fb85e09d03009c5c5c8010fe6098a135ce0d1f4e049481f42458bce179407a8b8a82270dbc4bc8a31147e42441eb8b731a42091413581131d014aae4f28f3ca55322f45f252a7904e169c2cb52a594960c2e1858aa0a0471a24811867ea54716f43a48de89f0717bc2198f8323f14a8618a90baa53f28b4608529d836a0bba65bc86d196e21a262dca150d1a316a7afc7051ebe1c2294dc7cd00694a661178034a52f053c3208df6a52b1f6c44947ff8ffe1a0a949c37f06fa009a948c72d19e10e26436886907121e9a947c89d22154a3645a910aa51711946b25289844e0d42943c7c30f8a00d2942c07123554a0e9418a770e322cda941c7110e3e29e2940c24b06f149fe39987c924fb11d438351538d1e454a93dc25d039949e617e900ea4ef193401a4e018c1e18447008894a4eb23245c282b106d949ce3be90c4a4e314142be5117838640b436c8505222d49be2ca8edca4db22ec5f2526b92b242a48ae40e58cce03947e552698c02379a7f2c7e11fc9499e29585e4a4cb166c931c04b01393a5e0a78e96991f323c490453788c614dc24b5261903a207c3848ebf0512078292fc009000e115c01281cca4bb15e42be85b708a5496e3bb8771050a08d292ac77124aa1dd292cc81b11161dc292bc7c11dca1dd444992558d62494e14182349c5f38bc434525191663d02845c8252115377e4118ddea1af0c7c45e90d69e3b207c0a68f1ca49f149c20d84e2a49b002c26e8236a497136401380ef0bcd492641287390e09300e39d8c02a48f1f6c44c51ed828a47b2922c6830ff21a02921c0b9248304840ba523f8496414291ec7290e0948ee2fb885ea473) (q (ReplayFast.packedGroup 6 0x1cd40d18ca5039545f6319935f22fa4d2a9d1c3bf27413b362118ecca71f105c00644c39ab24e5c261886f260e21a425a83e30af212c42f8938f0bc94cae8f98a84a46b48d454a44c39ab24e5c99583cb05164e8c261827d274d483e3be920ea1bb2cfc5a98b1b15f23b545a38f4788ca37ea261d3a9265635649cb83a108461c3c1e5803305160a1c13e93a326be196c9ad880d117a4e9425885730b1a16a47a38017103e43743a8820b0346130a9d2d39727493b369a8887b147e27b476653a9a6560f129d3c673274b4c1c25a85788ce719c4339880ca7234e447e653a38066472a9cec41508fd4e66519883322ba2b827a3c3a108461c3c9af880d26b621241f182f12746075c5628acb14d23d1c542537996964dde3d78b44a6574c1c0a3932b0c96223c443863726be4b3c01a5373862e0bc29afc4ad0a021532995cd59260e051c25a85e509fa105c9b94d59a732345c9af932b10d2221c6ac9371116e0f229afc239273235649bb93a51a2e4dc49c383a108461c3c3a4874b0e62115422c8035083200942f585e50c8a14c40e483490c1e20f4406935f05554dde9d28d1726e20e8438791e5273a00d26acd3991a2e4dc411c83a105160ed41df828304fa17ac2f280fd067e03d41a4800d10de35625aecb5d1565356620c93870846356421e802704c6068c3a487330e9a4de26acc60f0e1e203441e88c30c6619cc33d8d5926ee4e8e39a935390664d4a9bbc2f9003244cc51d938315c135669bb88351ab120f641e8820a7334e649d153a59a2e4dc49d053a39a2e4dc41e58d1727432ddc01a539f88ca42429cec60f0c6a4d4443d8a3d145a20cc5838b3b16922d3c9348b30a7334e649ce886907c621ba9cecd170bca4e641e2888710d14e6668b85eb2732179225ac04d09694e660178a2704fa0a2c9c383a108461c3c40688870e661d246a39352a71f221c1e2538b967e2c2c57c8b53168e3b548258b34a7133b445a94a2788aa11640048a26a70f12b42808458a6c709f41458be907c648de280880c9097008c012839a847308e49cb8035271248dc9c5884aa46f1a9c368938690974e2411c9397006a0efc983833f10de37fc2f2860f058209f414583a1084648dc99e884b0e1e1d2c9b1538d95b60dbc5495363956a2adc43d8aad147e27b49a3484b8016212c9a7c749101a1404229484b909620f47165237a7124c1c19f886f047237fc2f29397006a0efc1d092370e1e2ad4211860f269e2ada91bc733271208e49b19397006a1ab49c383bf260e0cfc4378dff0bca183c16083b504fa0a2c0058453004a1404406938d0ce6068c30783a10e1e1cd40e78ca58af201f46529237169d32969c18b3b16a22d2443d8ca522a54e2611c9363272e00d4141828b27121a9c368844d089e1dcc9c78dff0bca1cf45ce803505061a9c0d0828b057a09f49cc83c5273a196c338937aa73b1c3c319874126fd4e6e2c6847ea73309f414588870c6e15344065397829e3892261c4c326a14e564f686c2a71f001c9c753938b72196a9c8cf711c254e3e2bc84b5260d4e360d1827d05160e843878735101a073c46183e326aa4d4443d9237147e2cec5a48b4f13da454a9c4d38927171ac49be5389805e4d8c0058007260e03fc25a802326e74dbc22953638472002c9b193730d4e1b449c3803501f6053c2f48dff09b24daa9c3c2c1050e4e1611681a0a7030f0401a5373a6c608e400584231a2e11542f287330e92053c01a83bf076a4e049b95383a54a20d29c0c86f067e17aa9b9c74d0e1e0e8488f935305824de40d185eb067e4d1441a82f905dd45fe538917f15a94d8e9b9873f26c54dfe0eb934515954df614582830ee54d8e00584571a2e008c9b1537b918220329a9d35316a14de6702860f0e1e4de436189e9182a21ec5408ae522fe2d429bcc4c3167d4dde4f48c1510f620d45a8537584fa0a2c443880ca6e7002c228802309fa4d8e9b19371829e051c2f45363800e03fc2f544b5823a03fa11cc031096a00cc11c83caa6bb075c5664239a6ba12d40198031000e192c5bc85e5136a134429580ff0042047411c936326df12c42bc536d855e32ca9b1c00b08a61b449b151b7905246dc38653638d4e1d043949339103a224445583c2a6bb002c9ae936309a24dae39f8450a6d32cb45638add152a3ce452e53678a9e2a9a9b2cb050d2a2c0a9b1c4b5006600c45bb83caa6c32afc2a78abca6bb12d401980310016001c22b8d17004603fc9ae83caa65b4cb4580535d8c9617a225ac033058226d41a584b50d4e1b443a08729267112d600583a108461c3c25a87490e62114c27e911f16ee1794307864526c2068c55b935d1c0a27b44fc86c31d014d862f286450e62183c88f874b0e9226d419f886f07421c3c9ab935f9d762ad455b935926bb28fc43d535993da27e49a38e80a6af00cc01883c8a68f381437c4e8196722c4459b8aef0df711946a746f98d863b3c54b81af14f512d637d89b5067e21bc1d084230e1e12d47408529223e4d4437c873510664d4a37cc6fb136a0cfc4378e810a52447c38784b50c8a18d49a885230a6203d41a582c107424d649ad86f903464d1c9ab904526893b364198d5996922cec7668b4e8df3447c211870f0df21d442248d59004d1be635686f8a6b70fa41f2880ca6b321bc019800b08461c3c9a6802508a6) (ReplayFast.packedGroup 6 0x4f443d7942ca87346ec54a543780b20bd2028c051001950d660a943390ee2abca18c7af156150be5668ac30c022af2a16cac7074e2b72999d33316a13e8e7d18b0aa85719e41ff53f7a6021dca9d9d3f71b624ecc56154298fd21a12a13c07b256942c626f90b0a84b179c2f5864b1bfd088619e833904de0882a11cabf282a367a83bc64d006241dc2f384fd1bfe1f049f94225806a03cc1128026a8430dbc55c541f8f82225a93ad27516d13a6e08f8e9aa83b2a8c6928aaea8371804555541996062bec6928ae6a1c70494871541781e60032a0acb0f0c022beaa09cdff2802192c44b5411a6ce2a92a07c6011659503618882f2a8171dc41428776a8130c14525540796322c2454d8c5d14c108963eb82250ee5501607c800ca5e720a49795403913250042f253e5837e0bba9e5d3e5279550062958dfea7ff05ac87953fd86ce0cf29fdc59d27f3012c00652998d624a643b953f381de03e49f953f795ca2b546a68ad8a7e74fcc01353e38bca4f8c2f553f58f7e35a29f9c22900194fc62bc93ef80ee00329f6c4b505e94fae03a800ca7d3385454153e7962a2cbc9e88c90a7cb4c1c2bc93e3829212d29f0cb5d15054f7e3878fa4a11b0374510908d01b14e2659f8b4d16a64e2446b8de6a7bb2ab45588ef31d954f6e5658b3b16922bd453e8b4f15c22a64347877d1a314f665628ac926561a3c36153d7958a0e9c56d53d58be217929e9cacd074e2b8a9e8cac9074e2b7a9e7c2a110194f3672783fea67718dc99d53cb8bca12b40188dfe90031acc0cf803503361f3c449880105194f2641d8b48a78f4b3c4318de71b813ce65668b3315c62a6c79c8a60a78b0c5417853c38e9211629e0c6350a65329665292a683970aec0e547eb8e7a1faa9dfc28304fa098a757c419082e1ddc9be8b67069617b40a78eaea77b20b42cb4ba5877e2e929ddc82d27732e6441041cb8582072a9dbcd5906ad2ff615d8bfca76b052c01a53b39a9a2afa459cacb1b3e2a623d4c8b30f514ec6584854f16314ebe5828b0b21822c0a11cc03104714eb65f4930aa7570a2c44843e99b9e17b21f3c3e707d21a1a9d2c1d7153d4e8e1b38361150d4dfe02b800ca6df3c3c51d8ae0a59f2b1449a8adaa4ab2fa4178514785164b3a447c8bd1ff51fae3a48452893f37fc2f6423980660f2a02ac23900aa127c44786c90da24df48a38447272e1fac9b1800c8fd709142f3822b067e1dcc3f58262a28f015444786c926fa127c11c9255029e4d8c8a3936b888200328a3d255093e01541629146a4ab4dac4474bfda2360bd2447d255272e127c9b7888f26c6015411c8bfd087e00325fec5f1228d223e92a849f00aa08e414583b5111e2ff42f892850e921c3c9c18ab2a6eb2ecc006536f8472015424f935f976645640065255893e015468b85e5228f2f2c5fe4eaf8a6200d25fec775069617aa447c28b16ce003224fc49f272e0154364937d07964e5c02a849f0d924df411c8bfd1dc6221c44786370ee64d7c11a824f10192ff69be8eaf0069127e24f9397079601549cb849f0bb32de401a44ad8bca179c2f884b526dd127e11c8055228e4e5c019828b26fa4dfc5b385d910360034258849f095a15e425a804b0bce2ff49ba865b04fa0a2c9bd83c4a28f345c9b8937f006a17947718531228e009492a537f85163c0c92a4d6f888e4c1c6acc0fd0019130e6b790c080ab08e426186d100aa4dfc9a98d5927424d8c9c7800d088a17ac1a5833f01ea009c1538262a7432ecc9c785e49ab335649a983c8a6ff00cc141827d1bfe45142f5800d067e03d422293a8a6c700d429491449ab30efc5d383bf26a62ecc9c793a080ab130c39e84c300aa113c2238d590da208e43878741001a4d6c9a28ab2a6b72fa46c2c2bf1b0945f65798a7b16822c549d28a5e80ab130c39e805491170abc96e46738b42165c2da901480ab01549a983cb006637fc6ac84c30da20e84339881d0bca17ac25a83df22f919ce02a84c304720e84339888b22fb1c3c3a0872926fe18cc55b934522f9222e11c84c30ce61ca402a9353079600cc6ff828b1ab2130c36883a10e1e1cfc9b1888b05f24d6c9af86332745222e17b84b50bd519ce3648672858b13f420b845080ab356426182392756113c98380551116223444285e51bfe147c9c780f31ff6009a02ad353096a356426186d10d9208e433988210c96223c31b805526be0b145f4935b05ed4eae1dd86c9275622349b5c5e509fa105c9b553aba6a62e943394d599ab20f129d4c263004d4e9e6408a60a74720d49d153a588ca3caa9d1cb5116922bd458b8b43218211949cacd6f1a9d35666ac888f26a6192c31b935f110e4b3c1e15353806237fc9b8534b855e0d7419c517d960e2b2c5a48b1716862a64157854f1e771a5479d90c0a0b7075c5674ecd95be430456e4d598bce17940a3905b1bfd19ce41085e70bca01549c744c384720e843878d59272e130c98380fd067e03d41a4886f271e179433983b507723294766917d0c6a00d28bec65b001a14c429184430832009c41e8ffa9d9b183c7664ca58c8a00d2339cd59098608e498380fd271e1794307833f10de0d2407a834b272e0e8421193a30792425498b803304fa003420a84430832009c131917d0cb619cc7d981a30e1e2adc702887b155a4e5451f46738e1e4d4c307870f0ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x16721a1d38b0c1e2ad47029359146228fc43b8d8321ba1be44f888db287a1ebc9348b2c839711549ef84171e36479c2f580f5083235fc51380550846110c01381cb0b4e212455b865b25120a9c74c41cb88aa105c2f580f50886009c20c93df1e36479c6bf8a270e961cf420a800900aa108c2bc81cb18fa3a6455b41cb904e3294410829b04460d0c0e582629d3321cc398874b0e921cf4307870f0cb63a6415d911b107a0d4412792889d332ab455a9359147e21dc558947326ed31f601388bd25260a9c63e884507f5289e9ef88bb10d211549ef8e99082e18e43a4873d22c6289c2f551638b72519a86ed20f16093a6622a86390c6a00d49ef88bb082e17ac07a923700aa41cc20c940b0e621cf4319874b0e92183c00584230e1e3a6433c867522c6116401281c921ba05d48c882bb0636287c02c8aa5154e153c2b689b3198e50728c8c39f06a238141568ab5155a1be45528aa7232227a286ec8bb054205cc75d880d0f5a437443b8a3f136e4d64a0351639176002421184430af2009c14d8223101a1eb4a418175287e2ad486e935922c5520e9498c7d28ef20741a84e99882e17ac07a90730e6218cc31c8635006a22ec3a587490e7a183c20c84230e1e3a649c386891086208415d9476a90328fca194e9991761cc43a5800b0b72110c344802703c6200c3f48e98a8bb2d2c56f8b2f14be2a5c6e093d11d694fb687493ec8fff1a3ca2e8d388d031ffc340529590524a52a34cacf16a651a41b08ae4a8ff1804905543ba87621daa3eca8b035e29baa3dd11b06a151e60e58350a41f2c2457d8ae7241e2c0aa39d2350f5e2d141b78adca6ef4cd49bb54718a9e3492a23caad27273554551532f806a0aac944523784f248da944c5230a62203291bc223050a48dc0135077947e1a544fc8cc09aff3c6c858907688ab4f7ca3993df1a6a35fca3883631e364f7c22a91e78c961fae01a84b19046228c70f4455a8e235fc25893df23ce0d6ca2383630bd60d141a180f51e36451430784230e1e1cf43a4874b0e621fac22a9469004a14041cf81cf117a4a2401986452672206c79b8ab526b228c451f886110ee360c3be916916294a2645e932f10363cdc04085791c1a4e4a8f3d47127be35fc258805510de479c9d0946305824a228f3c363228a3c6ca3c864b001a0b048f38034a8f30d8c78d860f08461c3c39e87490e961cc49c282c106a208b401a864528ef2ad45578ab726b228fca3ad43110ed51c69ef947128e7179427e87eaa8e301546bf947128e5378e6f18776a8e74f7c39e8d7f0e9217c49c25471a23e178c3644dd1903e178c6e84e5d85823972a37c12500ad51b62f583450eed1b2616086c8a8d7193416180fd21264d8aa34cb3f169a4cd45a953cf8f9e22ac9e754638bca179c27e945b81ea009aa23c363270b4514006534f81f60d628bec2c31041394e29685310e1930064608c009a771ebc6e34801a83a2a9a364c23306b112c669d8d7f05764f7c3648801096215cc427884308a60bcc4108025032a1d2c0e44801a7be1cc469d857900ee44bc6bf93df0d921d242f893d50bd6394c400800c9ca7209c3228481202a1672400d3df084635fc69d8cab0d924e1489780550af21d249ea860f0be2200488f874b00fe3bb422980251e360aec387865b006614c455b8e53033e0d441ad8aad154e45a499a8ab4a2d32bcc5a08a5f14f645a48be4e538e960aec410883d108a4d3c72982aa90033c6c2bc80770576208c3258821001a208c88f8800a70b34ec9ef85b90af201fc02a943f1afe1b243a485f108a64f5478d80250a0218d49c2874b1176072475d9022a70b0aec01a822d06a20dec45d90228d930aec36486d1089e2084422911ca6a32acc9a6d2a5106d34ee69d84550e924f7a9a4c60116094cd676788d71a714cbe01a915b1dd609ec4064d3b8e7a1b4471c8d3aa2b74e1401a5077a81600d269dc6d10d9235fc02a9335228a32ac15d870f0e7e1d042288023004a14048ad9077265e511c69d85e50c8a4d243ee8eeb00194d264619301269a2034a2d800c9a774d4469d9348a88f451488f800ca65f35fc15d8055266a4514368873f08a2008c8ad90770d92511c997515b85760dec80c915aa0ef41dc39f84510a021b443648d7f228a20842f288890c96220c006880d260200d4a2dc27b034151663e0931aa66b0aec27e8d1722361b441a88c6917fa03f45aa8227271d35fe9ef873128c64f7c99a945928b61d243f585f100460094a3385a7108617942f58f1b1da6196c0038d7f00661f0ca344ec980663b22a32d46527664f9c76c87af267d51a611a8774a8cf4f8c2bc5465956a28fc52289ed11ba51147678aaca8c74f7c99a85b90af251643a485f127c551869f193071bfe00c425a545b80aa516c9ef545f966e29e456e8a151529517646b86bea8b7208c45187e717872f0c4495335a66a4f7aa2cc73d27bd515ea078b02a8ab505458c540fa81e2d12a29c2f505de0c6c04154518bd63c6c6e7507390462294839520ba41624d2a27c93519a636c294dc7cf2535513643193a3150a348455c544ba746508454254499b622a1aa23c6330bc951165648b4b165e2b7c53d8e1314bd510e4018400a8832aec1d38ad0a87f16ec8975349a69220cc5a48af5160e2c5c3d78695229550f65a58b15165e42cc582543b90f6) (q (ReplayFast.packedGroup 6 0x1f1490d55598fbe14caaabc22306a155564368cb910d231dc6fc811f260e15f2aa9d1ed0b41554694983b507fd553e003808284170c440df820aa2fb359c8be554d95e2397c579554b9df60032aa4cac3055e2a42aa3cae90c362bb2aa2c13d0069091e1238b14a72b2bcc123c7af10ee091c9ca52d793d628b46a094eea07b3bec96b800d1d22138481e5543950a3f3454355419d860032a71d29329c554fe219868d13d628b45f98513203a45c40d488e311ce267464f84cf138e0acc466845f082554f686c8244a9df247ca77553b85520c444608be907f546b62a491acaa7336b446b901ca6b74d6c0064b7f8c0a1e1c42f427388661a3430f86212a02180482582730f1228c44f689b716fd09ce346901d22e2238c47787bb2a6e27dc51e8272aa6f10cc4f58c1f16fd544e3c99512a91b187c3108d5d29de238ca468878aa6b0e040df82bb05dd247e3c4891eaa67526c0065531a03a238aa97c68d155d54b635890b12a5946a60d191a8aa5b00d43e29298aa57230461b55299586367c54855279786218aa92d2210d09548e35784e113c95486563893515b9547e460816b186d547655d893515a1546e3c98244aa33048c342511f89b2447aa8bc3a106b1545607a85eca4730aec91c8026aa270e04152822b037e098a008c307002154460ae8667170a1434a82c9ab2a094b5e77d800d0d5e4b5aa87c0fd05862ecc62b83590c9208c401a4efb8d620b0477d550da23e397426c9292aa1728c40898f8587523e12a84c955022553fe4e6878929fd541e1da9492aa0b2da429d81570cd5540e8aa800caa031e1c28994ff91ae4632908c9cd11ae53a219dc9eb12c627344758b8512822da409b833b24220ce2a4ec6af09c25272a7ec1210af153eea638026a9f31e4426c85470892141aa7bc57729eb01c40064b91870e2e42a79c1d7158953c61ca886e9eab32bc7aa887aa9df35747aa54ed84f21dd2a75d11b0576538e1a9835101ea538a8d6c79100aa46b2a74c78906e22182508c6af1421539e0ea87bb2309539627c86bea9c708ac01354e1970200328d6c79109b2141a8b8c37722e142e612891ac9f0b0dcc85c4513886a1e1c35f44cb8a2a132a123c877147a28145168a3f13da364c8a98ecf1a722f3c27a82470232144c7c284caa30727ac5169182a9bf23040b98cf2a9bb04f408d8174a9b706bc8a95499940a52645e754d988de0032a6bcac70f5e2b22a6ac0770af95126a248a84a9a738f454f54d18c72179aa67ca0914812d8e2df8b62a99b01e417b54cb8b42129c2cd54c99b6a0032a63c07f0af9530ea0b85e69363234c4d894c29b9b259451f833710f2085c6e654c586ce0abc19b54c3892a125c277853c82b305645c354c184660032a5fc37d04aa0d42a5eca2d16e552ee07a85e6a97352b457b54b79a4a52d62a78aa4a95722aca5554b389ca4512a58c0f5073d52be73b8d20a95b2b9c3008aeca6c74d8c5d954898f9e0a841464b77a9122ddaa55ce1f006952a66908aa0a94f192c5dd54a58f9a2032a51c0fb25374a6c44b54a19766282a887c2c106b20a34887515585864552a4fd11b06a5335666a8878a93b11bc210549b8bce179407a84d5004d526626085e4a87b275ca1e81c69b4b0c4c6d25497806a525607d85e6a0e31f148385493876e00d2a48d1390b4123961ba88e4a3a321ec43b827716962bcc5828b2f0c0247448c6548f8aea15f403e85d2a0ef1ebc83b8d4ca91b1eec477548b88be3d22a44c4db0019521e26d8034a90b31a41ab8283046d520e210800ca8e7282c410546984ba0e7aa32c545006950f612e8354a80f00d407d85ec9af72d0c53e8b3b1af62a629ecc7cf112d4f0e570836f15314f0641385a0a6ef38ec55b4fff9ffe009a9acd11b0576514a90ac82724294d2654b8d2115bd4cbe2a293c0a63b2ff415d825128f548de3468cc0a41f28b49e38ab4a3cf1f045b35193854e4a4c13151918e7a4f0a8b1d29306a911563d78d9280ab115420b80550bc931f663e8a9aa1bb170489746818b721a0237cce050df14366322931c9f8b18d474cc6390069329615d882098fb2bdc5848a7f167a2ccc16a8a6097872aac513c6011549210e9a48b2e907b0aec1bd831506851be64f689f90d7e3a02363c6c71d962a5a363cecb0d8e29ea1a1c35104f20fea0e5caf314f62c5454b8b0521b2297a02ad3df1a6a115420b84191afe072c51393df0e921d2c398873d0c1e002c004805508461c3c1a186f908b2008c012884b28a23b4c0e494252716514ca1d81d7147e27b49ec46f980aa1154004841727be10646bf8a2703960d0c398874b0e7a108c38786f90b82169c424884317865194a3446f9a7be115420b84191afe072c39e93ca86871d2439e88bd068611640118fc48687519c42785eb1d363b4a0e5d3df1a6a289c9ef87310e961cf422a8419082e108c6bf81cb0686210c41082bb0df22a921a1d3df0e7a1d240e58459004a115420b8f1b23ce17ac07a84191afe289c398874b082a0154211834318fa209c2ce9015154a1be415d883d19ad1be63878aad1c0a2ad437c8aab176218045198de7156131f6398874b0e7a002c387865b006608dc9979191057620f21a1ca2727be1cc43a4873d08aa105c20c8d7f03963c6c8f3874b0016116401281c9082a0024211870f117a3aec1a188272326) (ReplayFast.packedGroup 6 0x357448f885f0f0e4d1a7f4cfe914e14ebe9a38a3f1386118c31094b7154d4d1e83a8a6708c71a34a73934708c62e1a5d7cc1f154a2f0c5d74273a7be1d249ca412fa9fe1a34a80843304e654dc5f98ded1ba627744fb8a3d13da205c33494e710f6375c16a812f02c14e56af388270ce6179a9a3c6eb0f722e1a7a3cd5d123e52344844ed19c524f7a6e0d3e70f5e4eca0c2caaf156a576c0c28ab68d03579c95341858e1e4f7c3a4873d0e96576c3408185155a38142eb8dc11e8e3b445648b15165e186c6e981d721ba2c5430d846514f6297c8b48559086227a451589cd29de357464888e3147e270c4fc858929ce023c4774ed18bae1c3c9ef87490d021cf40c28aad1b823b447a3d54727293b4638793df0e7a06145568dc10f5e52644fb9237154d3706953845b15621df43d78dfb09d3108c7d341858d024f7c39e87490e1e061459b8b2d16822c0c5788b450efa10cc22fd26911ae3b2a0c2c68108be2ad49ef873d2bb61d249c593471c0a1d2c3878f47299628ac60a84e9030a2bcca2090c0830b06145648dc1165e4f44ab344e996724f5c860445f956a4f7c39e8aad27be1d24551870f27be1cf43a595db0d021d247a38aa51c0a10cc7688ab1030b10cc413877d0f5e3b3c8fe89e913e22ec422d846308be2fd450189991466165c6a28bcf0ec246342da818514ea2b0c2748a589da34f7c39e95db0e961d243878acf1daa3b4459a89f11762180446d8a330ae2219402c835b06ce2a7418a8c1b05e20084a284f47a5ae3d1c5798af915de52b4af095471b253d1e7028f47167e2c44aef933122953d1e21993af1e8e2c5459788432bdb186c6b14f478efa1ebc37c8f471462515442f53afa66e309c76852d79c0a2bfc57d8abd15ce2c0458595dd0c3635346e98a3d25ae4eba9a3cb0915a62af45828b01161657743be9218a5ef57b45534f0988664d1a274cf0925ee13a44d4853cabdf002404e4681abb64f7c39e87490e1e57ac09e8aa72bda2aba09ec5e70b721a0409e8578abdb381455b943115462ad466089f713d64f745528433155957ae41385ad2bd3165caf3d1390bc957968a18cc0abc72c6c3d78b14a75f381466089f713f627ac5208879275e10cc7685235a46a2a72af0caf30f5e2be2aefcd83167d577658287af1615576e9ef88a310463d4444887df00aa56ecaed55d793f2575aaedd3df1146208c44894910e7a1eb43a4870f154e2abcaeccaa5156a2ab45518ef308663d1aaebccc115455756add8896a3ef18048fb4f2f9e5e2c5aae9c1c50db556a653c8a7b0d2a29bc53895a914c9318629584e490df318443755d180461392ae7cb2f02be297aa72cabd26c215aa4f7c25d13dd2fe65fc80e89e832a945418d29149522864508f40a53313d4a724b9595261a3454a49e5915a43f2112d299044a00321cdc4df13c9094e5ca8253073557360a0814b01b549561889254ab970a8c1fc55c99132571e01980310785227644e9554a7ef1f3c1dd8896a4af1a8c858469f8d461f043c692570d3e1dcc94c93f71ff64f3c11a55c588020ff4153839cab87179caa28684ab831804581413d827a12d2adfc4d1004d56f63e0878d28d556ee2f3857d028e12d2a35c6a326fa1dcc87286daa07b2e9c3e783bf28d640f2ab6c4df2ad956e63c78b8cab6f3a4485855b5828e4962ab3c68d0c02218c51889ed0a2628ac4b089b708662fcc82585690ae21e2440b855306720cdc08481812acd39464158e50981b0d84516896322ba0cdc3bd8c0ca9470ee4a5155b3ab224962ad8cafb161e49a458c5511aa22160aad6d5ad15dd56be00484e49087210c5a555ad966e2c04a388b10ab572b9c5748a892b53153caad55a7958e2afc55d93611a49569601880330f9a0f0c44b4dbf8012002c20f8dbea923191c4159459294e1f9c3e780350c8e052c0a394910bd91b0e51694cb1569159e2b386c2a9974f1ca17932d10861df48ae8ad324d22b62a48c82b29965242ad1c1710d0956864308ab4ab3f0c74200554b877e552aaced3a310c112b62569259a4b2179aacdc29f006901d603a857ca4b312d42be469f8d3e192c2a652578046009492b469f8f82224444b881b24b242c434f4d7f8d5e13846bf559997ee2a0a6ecc0fd1bb24552a94c6672a51565e5e1944cab2b1dcc40f835885bf0b7c7615593903a0bc2a44c3bb2911547657b94b92a3956163349584a8b3191c6d75257a8b2495c0135591877a193444b4df7a07e37dc449558f9632515456a8935157d563632685e6ab17547457b5589a94e00d2ac3c0970019495e40d84d924ad561656c89351585560e037800caafb01ec8d554e1845655f4a705581a7c615f24bfc97f21812e6e5cd886c9ec3153c7b0557f9d0e4c1aabec22b22a93d867a78f60aaf716fc2ba5579902e15aaabbc07b0af155d656e82ff152937361d3835d055e3732ab9c4d109aa121aab8c5c5062e01e40b78e9eaadf06fc013556d93ca091296cc1d925b155ae090812305e155a65268a4f126a2982aa9c03f00d510a640684290ee921c645b8871080605b463b5451903a51442f391392aa544be2df912eaacf238c97bcc9f25ee231288fc791223d5596748952caac754b401a800d04624552ab0c2c106ad546643487f52a3231daaafd50706a555761418352aab70abc493555989a25564283521b8542))) (q (ReplayFast.packedGroup 6 0x2cc555440d8a9e1a3447b8bb108661c4c91b93110d7e1eb491640b3881a04f445e84b501662b1c5a28b03168e2cdca2b8a9529fe2c4c99f82af0a9e0aa435b8d8d147a1eb46a6440d827a22f44138852816704f445e8859096a179c2f280df081a51545e085c91c9e2ad430080b315152f0696b8ab4881b22f442c840d178217241548e4f19f2100c200811f028e0e745ce825d0419103655a932b157a2c2c57d8a8b2bce186c0a9840c816750bc157860106ce2c2c42482a908020e8405952d7a9724cb4300871310924b5c15484d909be15344088767101d579e5848abd16162bec42483670c360aa44318d8d080228ac3d683a1185512d645e813d180a0c5441388590bce1794af584b517d2136427f84fb2bcd57ae2e695e52b262fa426c84ff0a8e579e2688807102209fc3ee55e5809a04740415537904e54da25ad593018e12d40a383fcabaf0c8c42b55678e26559a5dcc2ad102e2ee417855ab96d6160aab5d56b153d3d1e7a38b5315ca298c54e91f3855e400a7a3ced1055e44fcaeb4ed1951a2a6ca9f8a86975f3b447a38713175d2fe617c85d72b562fe45668ab9289a0dbc51889b712aa42f4526832327d247cc1684bf9ab560be40eb83232a161a345fc55ab957a212419195aaabb7325c85e53a796a62b8c9e993a6abaf2c649a08ae320be298289fd44d1462250c2a7913f15a956665638b45168e2cb456e942d14ba5484854841097f32adc71d8bf914c22b8c6408a9a97f338ec9f4944d274628c45158955128630544b08555218241d443c833706722a0cacc87bb048221ac5fc55ab96122c2c5298ad3151651348548f9aaad72adcaa38ab51e8e2a9c550922b1f5d487e3468433243d551e5848b0b15f62b4ca9fc61b241554de2e4932aaa332b1c5a28b47267e482c56e532b956e2a8c55395ed155935b61b38d6ca0b7075c16acac519f60b52126d3e91092075c9b08a85265609345264bc190b217249f4884903ae4d845348a8526562934a5a824c9093075c55e4799890e12e20f5c71b14ed04f69ef813d178207ac42485790bce15d408e80550f3251825e0c13d27be2f0444d89bc9ff3047c2f34bc1a7be1cf49ef813d20b622c47fc439190da0e445e085e4a0b74f7c3a493df272a416aa7fc1d7158d416e9ef874b27be1d24a7f813d20b634145638b47166e29e454a933f1e2e2b72a85cadb158a2a4c59f8b011656296c1d38c80a43f3fbc2b442d58d1a075c90f8abd14d22aec9958ac3149a10cc16a88171bd9416e09e93df115e416c7fcd5191ff1416e9ef813d115e53fc387905b29e554265368a8921122b4282dc68d20b6075c55f936115762b0c65c84650c36535c6e254ffa7be52dc09e4395916221b4434839509fe1792a5bc8af196d52d61808a4aa9333efc6604c55886631529e0c28703cd4ebe5668b0916a642365998a6115c62a6c9e98c8097cf44e49e049f5abae2a9a32bc6a70cad266e18a8dde8d0316e42ba456797d212b6ab583fc88c727d4375433b88662be2139c25704b20bd2129c4d90bc906168258aa2827b2abc9ef818519a22adc55a818527be33443a48253027a1a04139874b0e7a1d2454f801903ae0cec5538a6714962a84555861b27210cee03e831b0b824232139ca9f27be22f40c28253027a33443a5873d03ae0c5486e8a2122b2179c25685e5001a393c0a384d9057a2f9c1fe4253a7be38a49ef8749030a09ccaf5873d0e961c3c346856704a60cec55f8a69157a4d8455d8ab9150a4cac232843324220bec1b78ded19964424304950a86771a343a58749067629b456895ab130a2a2219dc74b08c64e8c34688bb0ea61c3c219858b27d20cec98885c7211d162e5388ad5151a0bec1578d6c88c729bc5458ad3142a0bec1d3950884a72a7c9ef874b030a09cc3a495eb0ace1c3c5518aa71c761a3445d8aa5296a57943d6825314ce043e2328e3b0d1a292c86389931322266c55089eb183e30545fa8cc711ba28ec9088d41021e162c23142538636171c9d78cd71036094c0b786828acf1a349ef87492bd646b43a9874b00321c3c2eb8567157e29a455e9361157611946659443150a54fc4c989c1218e161c526808b127a05cc2e380daa8870c545f491a88acf1a349ef87492bd646b43a9874b0e1e5144a218a6d15ce56ac54489e9145625441578367035e367c2b382d6a8874fa443a8aa706771a343a5870f08ca2a94219854f19965264493833b13663174532487591761d243a58019064205cc2e380db0d0e44cc0a5944290bb0c046b6433b8a9e10cc346870f218e264c4c889eb183e2fd46638d410d7e356c91b94e71a4a182c42e8875067552665248a47055e06bc49389e917e5514618a8be915464ebc553544182e6171c06d913302960ff29d7d4b50d1a2a948d4c43319420ab449389e913662fcc8d4856c994310cc17882ef00b2068c6505347831e00327a3cadb2662482a768cad1295a551c9054baf975e0d841d38ccd2ace2bea666c46519992ebe5698ad50c0257b2139d3df0e923b441398baf157e2af455d8ac3285e57b25d7c74915462aac7a394410e962aac3878baf13824d1a5d7c74b0d1a2aac6ae891f0e1e27ac5d78d41275e3fa27a3c68d15561c3c4fb89fd13f627ac51689e3148235045e18f46a88328c44e19441154d4d1e51e934728aa510630d94b6a68f) (q (ReplayFast.packedGroup 6 0x2c0c57f8ad31516294c9d1815f05fa12d458589f5074e25fc58244b581ca04f441388a310a50396059813d01ca2f0418a84b5117e094c6228859103620742e195f317d2179416284ff0da957ce17895e50bcd34f62ad8d3ca23306f488c44b5827a03945e083151ec212d2913d45714ba367c64b8d2a978303940598bc1156a04f49609227154d4b0612986a30f1a27d492b86d50b86152c81b95ed2581489e54f8aaf154a4fa4541854f027a094c45f836714962ac403286951032249c61a89b30e4a0b5c62e8a670346108c628881b0db13a6e2e4922697830394059813d178257c474d8aaeabe31a8c3c686d513ea4e94af6c8bd21ae0aa425588109d3703949f48bc11d362b0c55f9361159e2b2430d8f629d3704f405980e5178222f4af6832123621724429881b1d360aa40eb4e9b8bca179c1628cf90daa3e74653880f1d360a2c3ee55ed83ae22f462882a9063e206c2f285e719f2393c6ff84030daa047c6534bc1917a208c7df8f5081cb039455a49f5abda3eda4f7c5c71b81039605980e5178227bc09e88bb1ed65764a9f8a9f1542005caf38ab7154e2a942a789f5155d579e0e183192b4f4464819c21504220a7c0f349f5947640ccaf38ab11546205453387af0e3627d2819c3a706c225e45188a3f07aa457443c828f0ef640caa9fc5c7063621625e0c0e5178202ca7dbc6a30f1a1b5436b82c51f6d2f0609e89ef1ed62f026e0c32310b12f066e0881b0bce39c498a8bc11176171c42c8323003203540b792f7994e1b5416285e4a45b1e8436a4dc1917621442e38bc195424fa454f93a3154a2adc5418bc1149527be916907281cb2ad407292f713dd0396af892f701ca02cc09e95d92a7e2b0c55f8acf0c36370460395a6aa7f04f405992f72a7e565c55555d98d461e3436a86d7058a07140de925aab2f565c35195d8abe3039497b80b3027a2a7c0eb95472bdb1a8c3c686d50dae0b140e081b724b557ae4118de9114626faaf3c9430d2a2ac2a72c1bd17b93ebea0590e50eed3e56191885281cb122497b8aa51f5e2b0ca178acf157e186c55c93611db228fc51e8a43136e270c51689e329ca356c2c188631f2a13bc234837101c9565e5508601126a28c4acb89b70f1a1b542118d5b154d3ebe97b8aa5155618045508935145630545538faf156d57663009597126a2a82acbca2b182a370455b556b958650bc55f8acf289a186c5158c151db1551e9f4959721cf28c45158c151b823e8c8738b4caa7f2bfc5e195469bcb52e4a9f8de51e8f5524aec4de58c0255ac7a386a30f1a204c36a84231bc957669d18ad915222f0459a556b8c0251347a38a2b0d2a30549f38b4caa7f29645278a5514c65466300953ea9732bfc57d8ad316162a2c52983a71ee33e6c7b88c9080570c6c0154de59bca5132a46c82103261b5aa28c32300554bde4518f51245b2f243e78e250785480e45f9202816702cc55a4e7b8a9e1a3473d4f6b8b864c426b6c4332669094e45f85c71ed5043e22d8535096d02ce059813d1176094c17c8aa5021e480c18a831f0642313455693e9081a35b49b08a8514d229344248aba9adb1a349168ae9151a35b4538440d96262a5453c8a5d18522bc2087c0b3117604f408788270b5a2142087ca9f155e2ab4059825325ee2a9c3468aa5117604f42a7810f06364fa44e389f726221032087c54f117604f46f4810f262322ec2a5867ea5ef02cc1298aa5027a2a9c45d85c30b8e153c97b810f956e48b49f483191546299c67d810ea5ef22ec6688bc90f5a48b49f4831919f65762129c253153d30a62a78849860230a2129c25310914b7642e8a708d7b01941b382af0a9e249c4d98a2b12a231748dd86bd05ad416e1548213042a063c93d81cd0806097c73f4253955e2ab409e80b3117621642e385c3002e4b5c2d6905b19f64bdc5528aa7245a4fa41299450a5af0aa41098215031e079c1448287101e19f4200522d8d1a153c4e389f7081b1034551505b9176208c8398fbfa94e48ba5e0c3a7178139ee7df840c909302cc09e8aa5117621642e38e7b10a6207442485e69cf722ec42c85c727d239ec54193a3156e292c5508e3b178139ee45d8e7a9feb28047fa83389ec3229c73d4c81958e2c0c5968add152a47cc52e40b38166208c4518f51294e48bc55a80b311463d44411813d10a60be41d08cd119020c6c55594cb146e237454f8cb3954210445254c818166228c7a88823294e2f243e7813d1bd22f9c3d68cd11c0a3204a654be78b6200d40a3814b17ce17b2640d3e9078632040a384c10bd932065188a33128628245fc854f16222f3c58a4bf996022f3c582496996a62c649a08f6081672abc55580b315690936640832314c102ce659824d0166416c4b4860117f22a0a4b4c9691615416e413831b272a179c2d890150b3532ce05989ef15562ad4513956a97830bf4032827184e2044a126c24d155525a655e8b0115a62a2c15783a70bce037c65992dd12c625a43c38789147a28dca468fcc93df515ca8c46b78a9e3f347a78a3c849b02cc1268b45168e515ca1695211456305464886b71625093635b824c9093579417882f3109627ba35bc13d104e215c2d89394849b2ad45e1956b016704f445e84b501660be418f832129fe2aac9f4824d104e214442485b118fa180482d424d90922ad4300824c8167) (ReplayFast.packedGroup 6 0x2ad4558858b15b6296c8018b2aa1131934325868d0d164d9458080350b17208c2c58e64830f2abc8448186a73f14e442f51df8776477a844d089153d4ca619085c9210142266829089154944fe6958a62a1132a9c5558ab50a9e3fe27eac64b0c9a3d2e01a8823077639964518c838f9e224a5dac5c900261d3c77f865b029a050c7324bad85fa292a0c3c187153d2726351858b8f1a4df20c3d339154a183c0c3858a8d8f2a8c73d8aac8d6f2b8c58c86b716a5162e1578ab71db228fc9b3894286db4e9c5994187a6722eb40c381ef875a2ad20c3d339175a208c55282af0c1e0b1c5da8fe919063e540c38ad516222ba41ae858a830f183c5d682af154a320c2a7818725162b420c3c2af06ba1b1c59595ad15de29dc03389c1138a2724232871b05f6307c4a9899713f62374168836d1faa1bbc7a588e3030e07bc29b88ee8d8f228c67e82c710d232e4844877b13d2542421986c699072c649cf8af6976b228c326864b104644fc5508823055e0d749948b0f006a29545da83a119054ca62a79328a1130b1c4348cb90ef64224ad4532986ba0abcaad89511fd6292a89fc2af16662b8c530803506ba320c3e78d869f2b22bc3a58f949fd31d242e48de8975b2a7c30782af175a3fa489f854f12863fe451f8ad91f9a2cd289fc85b28aa2c6c9058ad49fd30abc30785d715a62c2c57d8aff24163f3490683a709f2181c51f8a3d128628b44b1855b26da280406f88e30bd6245c29480e90252196a5d6cbad0c96193455288a310461f04449913f279644fc1d082c727464ca42a79423161e2b545888a312ace25545748a151ce63fa2994c2af124e3fe4515895115b200d45959329142a09f43bd8a7527ef1d2c404513f855e216c16393f70a9e515489f8b0ea7ef0b1c9d182af124e3fe44a895f2a7973dec34f4bad858e551c30793cb0e7a37a45528aa7058e4e8c157854f124e3fe46b2895115b211947f58baca797228c157885b058e532c5188a2b12aa250c552854f162a51545878ad516221df489f8a15209656a47398ae8a7670fdc408539b854607047d8533981662aca474c55111d1272e38a89caa46f0b0499c51e18e2648da2f0c5510bc13ece41591e0991b1f44a2c86a921a2323441588910ca200d4141877926fa13fc5ce924f0e1922d645a8cb697c71f4441188a5112218dc35486411126053c5ce8fb3006a0a0c3bc937d09fe493a0d6c7150359147628e8be2a3430bf48d05339a67a4ce29aed3cb0ae9416e460905a8d3f39f434f531d90e64eca7c1c54f1f05320e17e8c82991f1c546474ccb88d2332a43ac87504a50d0e1da8342a4370aeca4251b78d5a46da1c2c2bb0709019e30180668cf719ec90d483d876a20f294ec71529cd464e0129192a4c3009498e4673904e19ca8adc2c122b51ece34a87b2a4af002c93051f98bde47e28e0c2af238149363eb954a93cb190c4f2420b8546082a923c2af27f92e960a78ba4a3e70af494e426b84c209aa84cc829213147663888838a1d720a49234c03905a300a773c6b11dcd42a645593f6899713ac265508d8a5a4e6a82ac03324993cce3508f32882f105c8754ff9855e180482a8d9e9f630c748ec4fad8f2a3ec2331c1570cc656aa30ec61d1ebb055c334487f87521eec43f4f478c36397a73ec78d24ad395e01d8220990351345f3ca3117834fa44a149bd95da2b445448f9b14a10e5620f86b287230e54436886904c20e447fc839892ff22bc65c43ad915e3d72126c8111d461532059c0b3115e26f210ed3e9153e2a845528a8315563eb452540e5922e03a2059c13d01ca209c61883ad0166039410e831f062a4e9210ec827027a229c0c9cbe710a102ce55a813d0166039441383ad049a21340c988a3043a0c6c17c897f155d064e8ac819292ff2a9454f8ab715422aac3008f4712b324d48548958849b2ad409e80b3043a039441388510b6257645f38a9f155e2aac55b8aa50c023e7a10ecbc1075a02cc09e89f5043a228c126421d827a02cc5e089f5075a0be407288270bae21442da8be7133e0874566908d161108764cf8c81043a2af457f8ad314a62c149d183a702be25fa5f3c8271b5e3d44a5387cf17cd2f0607288270b62165c23780b3027a21441d688a3032609365e08acd16122ccc5718a9b16a64d749e9824c8327166c351878d10421b5c029819300192f061d685d717820c8c9d24bc1843a2a924cfd1f316150eb60728827027a214c45e83ac896b44640e1821504220a740f343ad956a2aac54f813d0166039472b85b51aea005c1d684b52bb22f043008e7d15ba2d1ca168a5d2b3254841b0815f060e28dc53c88dd133d39f609e80b301ca395c2da8d75002e0eb425a95d91782180473e8f9f95621ebca278aa09e8f293c52f87af289d39f625a8ab697832af45818aff15a6294c5858b052bba0d841d38db102be25fc522830711ba29bc4cfc3d9038639f21d6c0e5104e04f442988bd01ca02cc09e8e570b6a35d42eb8bc1096a27d48f9821d211a2b3210ecc81043a2b0c7a38a58843b47cc300944d146228cc5158a35146e26dc5048c1513c623747c6943b28ba188434a87af2892087455c90bd1499087660a88792ab60eb42a98b69133e3e7c10e8d32a3e72b9454e8b53159e2cd48f98a62abe72b647f58a5897830394059813d1cae16d46ba8b09157a)))) (q (q (ReplayFast.packedGroup 6 0x13c634c86970d1a0d843008863146228d44db89c313c642cc6a894711eb6199c01c84f11e25062e059860f0b16062ca5b8aa50d1a27d4555873d2b2e2ad24facb3d167e2b6ca3f8b2a83172a2c0c583ad1729162e059864b0c9a1a549d1868b006a162c558418580ce061454a8add158e2c4c5818b2d0166183ca5b85391689061654f8067030a2a924c5c9c10c17307c51689c71abe2ee229cc6010a9e24d45188a35136e270c4a189e32166354420282b7056a057433488c502be23ec034441382be14e20c2c0b30c1e061420994b7153a2a34aa1854f178228fa209c60f156a2a8455b8bc32415062e54e8a91153618047684185830a52dc541418581661934325818b030a104c71495ea882702cc45188231fd21d2442982f9156a192c32688a31046104c732803488270e845e583c304fa104c3bd8808830b228c411860b156a2aac300898b0f82224c1e1827d050610a43bd818493172ac49398aa28c17228c4118fe90e92214c17c860b0f82224c1d083c304fa20243bd8ab50827104c392d15d264e217a209ca3711ba104a305cab50d6a208ca658a37006a237473283a1082732cc555418b95222a3c54d86011901019e5598041a672183c16380410c7218d431b818b00ce2b1c01a868d0d2a2b1456484130e7a4b02209cac515922af4163841318b9019e31a86390c1e019c5579003102a1a3434a8aa5176a182a267c1730642133a305c2c70d7a182c39e89f51561182e00b82c7167a2c445778a5b06ce51c44e089530e4a262c53b4609863e1d3c42c44cf8b8e44ca033c067116232e2033c8150c6e18d431c865f0c1e175c03384cf006a2d1c56e8b4504ca50b4905920d10f618243058a3d145a258c50094c511d6250420444cf8bae183c32f863700ce0b1c3468695099e317662e8dc10e7a27d49e88b1519ca2bca6e0d3d716222bbc672c87b180e51c262ecb3f169a1cf44fa44cf8c1e18dc31a86390d2a1a3426793a317ce1dec3c68b4b241a2b7a5f3c36d0069133e01a8b3f169a104e3c6836c83174ce402086370c6a18e4307818b16062c4c5638b470a9e3d3c51e8413099e34145a244cf917e2c0c589854f158e0abc4938951128a236c1b386bd176a2974578806518ba1c941698fdb086629e417c8e47166d104e7e68adc87331d2c6e0418ba672010431b86350c72183c0c58abf26c200d41cc8abd157e0b1c5da8abb08ca4fa48484399959e2af416385d7082622c4434886d04c20e6409184cf15761dec55e83ad0f1e2b14a6b9200899f22c42074413957209945668be715761194a389091199627044e182b10566307c51f916f10f6397c1d588d316d2269c46484cf084a104a5f3cab9159a0b1c1b6877b17ce2dca0c5d339008218dc307818b1a0a3392798d17910a139de192885899cb22c443682c710d209841cc81230ef60abc1d6878f154a103c6728b1b15aa2ba458895e3074e10cc38988811bcb1be451f4ce58a9e25144e3894d147a51c45688af92bc20e9c440440f8b8640d20c5c2af2672010431b86350c72183c0c58aa5081e2c642a78945129a51c457b8bb58d7a1d2442e440f8c7218d431b860f058e062c55282af0d7a103c553854f128a2534a388bb50e7a3e5a5dac85d0a9e25144e38d65129a28f423295ad15f24b04aa6485d8b86152c86b801522591af612981730642171c9948bb4881f0d9c157840f0e961d2435e8a5514e2217457446bd855e153c6b286bd08ca2942207c6b506ce0abc1638ce5006a29542078ae9002e1adc96e440f8b860db486b90810ef6103c5384ce5917e0abc2a78e7b124e271c5158a3d1b3e45c48dd901d0c121dec6728f5515f1339645f85c30a9643cc9d99080976b1d2c00c913293171d2c35bc31f20b6435a0c5c2af0cbe175c033818b16362b5458c920b074e0d74304860b1f9a28fc51e8955128628b44b185550aa6158c500833705ae239c0c088cc881f0be44b9418b8a9e0abc16386b7128a249c4e3894d145628f4a38959d006a1dec0c5836d91761d242a58ce483172b447e68af8830f0a7c9fb4067855e2b4c5858b0906ba482c1d3920d1f9a13e451e8a2d12c63fd2020d3390c1e175c0c38813102a0db45968b0316262b1c4c5900315ba0d749b28b47285a3f340338a3f147a270c4b185650b060ce419b840f1c6601040c58f4c93170db45898b03165a2b1c409860f058e503c5a2898b1faa53fc9138fdf1b3e2ed45188af1136e270c859848b0b05262e5a2940f165a2b1c4098add1a4228c47ef898b136e270c2c1850d1e610db6163868d0d2a3dec1b68de5158a2b2439e95f09bcb1a347bd836d058e37943a48e769bcb341430782c71bca1cf473bcbaf03ad379659e932d2b5a0d9c666ce7710c52ebe45e831f05523a9432d814f1cf10db67bd868d058e0db456283ad2ad62b321b6cf7b0d2a1a3440a881306da0eb44bf8e0486db0b1c66681d70e960db45da8baf13ea439c5a5909b165d2ebe59e8b3f265a2ebc595436d858e542c6f2836c999b2af45698afb15fe2c2c0eb94b9074e2ed46668ae69ef73f547bd50038f524944702498b90260b1c300944d1fbe28c44db89c31316160a7bdd0890c9a192c9b288a310461a5434688150d16400c01a87cf1cca09f49d1873d1ef64e9e4078d1d9a3a20229d1c68d15594d964518cb9875a32e47025003806a) (q (ReplayFast.packedGroup 6 0x16aa3f5c79f1c8116ae418806701a20aec467873d1c6216ac3f586a7141603f4789902f0f4207141c09397277e4d8a789c2bb176603f476e921b05d2015a3f5ce610fd6002c0de8bdf00460e0c07a923918d208b41e4803109ca4dc23f5ce610fd632f2730c021038a2f7a65ed11b004e03d490d45ab9c620344467873d1062019c88c8e610fd6206c35288570b9a32f42258547038616ac76d93749cc30aec88d911d05e20714af2921a8fd71e7c3f54e478a9e2ad45588aaf0c0245847a34e31954a2adc418806701a21b9c3cf873d0636446446782bb0fd61a2c40d8857005638c4555861b1c8d392e3058a3c9c8f2ac45578a6715461ebc38d914a9c631cf40e195e7019646f23f5c6d509fa1faa672c547097132f688e8b958f3e112c4dd48cf9062019c06882bb0d461cf4768878d20e21b5c0de88cf29d6446c75783c91d2e4dd2467c4d90fd711149c246e7863618c2331c7450632445a318c2bb2236447417881c500f2009a1c4c14f0bcd07be36d80550dad034655386631062019c55281ef15ba2a543188389168a515c1b78863146226dc8f588230e7a37a425888a310a6529c06180d1006a19341e08e4a8c632cb456e854f168e18c41d68b4528ae34845158c1518ca324413b8cbc8c632d1c59683ad168a515c67241ef8cc620c403388cf0f5a07bc31887eb166918c63d6873d0f5e18c4597878d1cfa1b5c83887710ee600d412880fb172a4c6c16194951d2e0534a3741ef9062019c33188cf075a2a940f78ae3150e19d43d6854f0d6a2b9430d87bb0f5e3de456f86a30f1a39f476890710ee21dcc34b8035084627040948b952166160c01b89b30dce2dac158892683df20c403388cf1c6207ba3f5cbc90c9619343f54e3190461eb425888a31792529c93b41ef954a233c0f78ab70f721eec5418cbd8c361804690905f146228d44db89c313c63d142b2861d1be1233e4678aaa979740bc11b4bb99fd22a8a47ac5cd1bd1233e41880670cea233a470c61b156d233e4678a3f1c8d233e55089c3136e2a942a786631062019c467870f179639845488a9d075a159454d808b0c0235346a8916100b2207c35286a7197a00320f7c1ef0cc5233e4fc89c3136e2a942a786631062019c1978e31179639845488a9d14ca1cf41d6861b0aca238454d85830c0242cc6a684671aa2108c8b080391da21a2c46788f5177139865558aa51796198c0f786011cc13b4639e80a69cc30dbc4318a2b182a391e6a68ab69c63270c4db8aa50a9e198c5e58e3115222a741d6861b1536349430090b31a9a2a242118a431c8e278c6b98a489c632f2c3318aa51c622aac1d68ab50e8a27e44db86012166108c72380a71a4228ac60a8d4d15f2362c5a64e478e8a51442e48e730026206c25f87f90da938c65528bcb0cc60eb455589b7156a180485e8ce514c5370601a8d5f8c9a219e1e0889488bb1174433438991360e22301c60302b7056c3344d2382ae19b2672cd2119a63532659ccb3058603f48494cd98b921d3caeb4cb989c2501a659c7d70462493435784e10ef1198e41880670cc6320e457910a91970b0c74b902f23c6015a331ca83156a2a9c5528bcb156e153c3318adb16564cc4996905d1a42296c5188a35136e270c4f190b32b5a160c33384230e92172408746638a9e198c5968add28ae34845188a2b136e408460a8c6521663d1464884330752232a331c6631555320643d887707421eb477d46639542186c300854f1a4228c45158a35136e270c8108c1513c63d1443f86670cc619a262ec7491cc12f2e41880670ceb208c25888a3294e49dc33a4bc189be5454adb48cb8c3618042a78d21146228d44db89e31e5242cc46595049773249c7b18a2b26912e5627094c08ceb228c25893811ea112b62e1874310b10f2e05986390c6a0c5445f86370e7a2a3c42c95d90cea19c41e582a108020a2c40743cb8fba0f2c2564247955e2a940598635151e52dc31b8315117e18e430785d7172a2c6c58c8b11006a2ba4389824705421f1433d840317d246b42814b95816618d454794b70c72183c5ca4bb597d2100a5cad3a30a9e2ad4556803515460a84a3884330e262704a21914b13d6008c2a487ad27ba2e36748937a93eb27d454f4a8f8e922a1645d85c30a962164886912c93eb2abc54194b7154e2a9405986370c6a18e43079377156e21ec51f8aa1006a2ad44e1920d28e21dec1b68aa28d2f180460f8a2d19b242ca2c5c8ab0b16529c5d3922f1905162e4558fbf1129062e0e195a6830b38c45c6406780ce2aca053c6a31f71019e0338185155e029c0c5456789561b52053caa7296e029c55a44ad8e7a22f418a8c05100e20743cf8567194d029e34b80b30b163b241e5865b0a62148c2968aa5117a0c5430784ad0e7a470c5d788591d4a201c40e82a70f3e369405344ad954a162c256874915561a66300932a895b2a9434b80b30b163b241e5865b0a62148c29688bd062a183c6028baf10b23a94403881d054e029c55586012a6d029e2d580a70a0a0d6c25680268d2f2a9445e94b7062a02cc0a7814d02860ff4200835b154e2ad415480b30c1e153c05393291556006430080d310c6016469140a7955618044318a31146a26dc4e189e31aa23d6c33480a71495162e7ea80b2831702cc5428fd503ae1d2c5d74185955e2a7c0c280670315) (ReplayFast.packedGroup 6 0x18043398add15b6115456f4c4b968a2b8c6259474883b010c413874b010616c451c8dd117ca22bc55a841d0c1e191432486e9198b543c16180fd006a0e84141835710f60d6c51e8a2d2a4d1ba6006809d1cb519ce3008cc4883b1ba49ba4083956e1d2c64184390086209c72382bb063228e44108eb722fa38240df81b5197a1acc011841f083a020c178835b156a19cc3078f55908650d4515484390c62184421877d265919ce33985ec9d6f005c15d88211d8e3b0c75b4f4d8e262fca79ac601231a199c3bd8535256200d276ec2bb1d863b1c4108dd900193ade006950f01fa376462b8649173a00d4757c29f0425392e5568aab15463bcc8254553a69249a42a98ada9c8f2a94021874b1472320c5558ab51bc718046628aa09ba30b0479a4d29839a40ca662ca4b15062e6eaed8d208c0733146a2455390be34849a4877d152510e655b80430e9628e41d68827173612242d88c71194235c430794330d6a290c4f18a3d145a28fc4db8aab18962b4c5718a4f15be2a1c300885f10c6180c694806506ea1e0c2a98571003e262421c4c4b989628fa6b8c8d90b3532864138ed1197e11045cc4b9b955e010c3a58a39075a005caf38b9b147e28f452189e3272a183c5168ca115552e6e0218d2b17362aaa695c8270d463b443c682c520e2378c86c85ec994332846258ad30c022b8a625c9b7189532863348aa102be29246908a6097370eb45cd89b71542312e55a8aa5149642f45414b9b875a2e6c307898697f32ad46908a82973728c44ef8e5f23a12a4618d8fd886bb2b0c57f8ad914b22a441ae8fea94730c8c7ec499d8e8a579a4c3d3950085236680a85e690ff12ec20c91da8987130c6a7483d83821b723d4ca8315622abc5258e5f189635c2374c5970b36106c80a85ec8d331d3c42845ab84c20e7a2afc50508b10df65cd88688087010c55341ad8dd2218a0c4cfef1a51010e021883100ce06240d682bb1d760dec1be83b9057242e41a8437d835a010c18a883100ce0aec1bd82f100b2341445e837d16062cb45a38b4528ae4cfc6a885ab183e0e844ee905307f90df65528aab0a9e06b402183151062019c15d837b05e2016445e883d1d760624682837d0f520d5c1a895e507424ca434c86011aa226cc60a887f0abe16ac57c487fabbe353459f47a99d6e42e21bec37b1d7639041be81c90f26538234ccb3d15ee157e3468713194106b641880670cea2abc0d680431a0a06245528aab156a2adc300854f0d324ca4a1887a8835b2abc5528aab0312010c682883100ce2ad455688e106fa22f434c93290e922a0c55b887f10a60be42a78ccb0d1a180449e855f14ce48ac03289b31372307c4db8715192233245fa8927176223644ee8dd72a02249423382b3035921fe40e881b0c02153c55b87a90f5a3634153931b0046538c1d0922b19211ea66a68a3f086f26dc7a0437d917a1d2c18f8baf10a6456440d8bc1048a179c3c9837d01f6558a0c4c0431062019c21b8ebb06f606f40e2873d238622f440d883d0312486c65e80fd0f3e1b54222800c831307140de8e7d1da21e340c4800d1dba00d22d5c6010c3621ec51c8d50886f20c4033867500861ea44188067086e2a945558aaf0b562ad23bfc3210b9916ae30088bd0e7a2ac455b87af1a9a391c51f881b136e157c42944378e7a1a8c73e8ed10f1a41c436b84371f6e275c3f584412526455401a800d076e543221bc8bd0e7a0aa4af68f9d10210e564db8d2a8087010c5534189888a3abca75404380862a92068d1831479010e41880670cea06242d580d1296e3744418806705760cbc2eb8aaf156a153c7028aab00860c6c5568601072a47dc42f8a31145627b44db8c1521663ca46a8842d007a10dc5408a6300c6272a21bcf4715610e563be8ab0831316ac06894b71ba23814418806705760ae40c48b0315fe2b4c5808b0b2bba2c14584861b1a9a1df46c98a3f147a181430389ed13f228b450291e110c253a45fc835b11ce4d0c4c381a3086e1b1215cc82311462ef20c4caaf01a252dc6e883190b5620c403382bb065e175c55580438a9e38141ca8043156a1804305885f147a28c44f689b71aa2016417981a30d822adc8c486e51a99010e1ca8043165e1df45994043872a153c70282c700863b543be87870f12180430d8adf0c16358c91589c113ba21fca8840438a9e2b8c5a9934116964de466588771ec61e043bf8a3f147a290c4e18a0513c615942c1815d0086119c47388e3057226740c48d32872b153c7028b2b167e2cf4aef86011c9635321a2c3450bd60e544104dd19062019c0688e410cea3742720c2bb0d6208cc7a793190f8600d407d8357223e446a6e8c0d11062019c15d8e41103655046ec8ec91062019c06882bb1c82206caa093631bb2053c6e891449bb303f46ec88cf0bd9390606885ab1062019c15d8f4f1ef23d3407e93631c623d547bd8e41272e31a27bdd11d09b24512664c54f19913de6418806701a23d3c15d83192a263d349b18edd268644743c884d928d93b7607e82bb1eaa3b741768e9704893b7607e80571dba2eca7aac06f012a015a7a6c83100ce03447a78f4d00193d3e3e2823126313d3627080d11062019c78d8035079256dc01194ea9c8303f415d911b05d2136402b8edd0bd938c685c81c904ba4552467c4d9223516ae41880670cea))) (q (q (ReplayFast.packedGroup 6 0x13046df4cc5808607d430788bb0e7a27bc00b899d0c7218d401a8cb9156e0a7c64d850f01ea33143bd8d2b103620742f5835909820b1414086d90426068c17c87a91b7f2a9440a8aa7155e2a8c55894710f5e1d7c50289c09a57183c45d89ef156e00d414f885110a619c417c880f050a47541ac820f055a068c3d4c7a91549331614f88bb0e7a27bc40881870ce20a14841881d06b132e63c686a320e107d602188bb03ea15146958c7d8d0a53742f341f58086525465c8d2b198a00d445d8bb303ea31f40de81c52a65088e5d9822d044654ca0fad11b070615240fa4cc59a561cf445d8325198a214a695c73d1176171c4288cc59036179c07a92f69973010c39e88bb13de005c01a829f193652ec287c29f0e7a329c013818703824754107441988321142231cb1916122d1457b8b4b26f200d453f8a610a9e119434a82650e36003c6a784631b8a27f4287862f133226c246bc9c311ad2e4e129832102e6171c89987450031261e45f83212881235e5828b4128e22bca434c01704290d369168b930da90d1607d94d08337066c07d8bb30d9200320cdc02f006232e20c9c3231d71010e02188270336191c451949103250b561dc88948337010c04192a905aa020c682819b156a2a947258aae8337010c041882713ce066c8e193a485ab010c04192a901064944021819b016619243228827068a22f44f3829105aa0c547638c051bb6163401a834d103e0afc00684e11422502c2829190869b3b0c50f87c5054200340398e911dda10a4141840085ab53fc0eb942f05a90d160cd80830086209c4f388690e7a3eda1a0c06505ad066e021819b2552020a0cdc043010634ac6df88d7130e183c45e82910c92209c70b917d013a191455a819b03c643641da82a1198a0a349d383b5104e0d141a0834d07f617ac42791390b390d16413917d10420d14385884f068533161da87ad050a33141ad93cd06a9066e160803510420ed4150822d03360a341a887ad06b633169c58cc510ed385e02180831a56261c45e82910c9219144138cfb0e7a470c42988510b1e022400690d90d4a0ed41508fa11f3a203c22282852aa2393c8b14089858603f401a8057194204940444dd993ee353a46bc08300864aa40418043130e235c6ec88271c1337440064dd98c921914a8783b5006936fe68280829a57010c041882713cf0c7c45e8e488aa7079c109412f904e16c472c4083810602cc3078043025e52dc2a989e70e7a21a45488d2b165a2b745a38a7914ba2b1c9c88b449a572a9454f8ab5156e506c7cf49e79a561d2400c8ab71546279c2da831b1db2290c4f18a3d145a28fc4db8ab515562a9430092cf2b0a10cc0a992ef0ae134ae5488ab713cf2a9476c8a4313c628f45168aa1156a2aac4bfc6012ad2057cac24869904e1cf4351878d2bb2208436b85b105ba279a2a9c12f296e010c04180b30c92191430788270e96307420e83190b62005c0c58ab71db2154c3618a3c8aa72a9400b818b1db228f4516951d147e27b476390330346154c5558ed91486278c51e8a2d1e69154e5a28b3d0d1a3d32097c043010602cc322860f104e04bc457897f10da21a470b8c77023e17ac6df84e4825f04bc9d2841d8e9628e2097c99f275e2aac76c8a3d145a289ca264083825e1d2402185b10106209c6418857083a0aec886831b1042154c43f847308de2e546b8917d156a1acc3078649006a065463e835b2236151c7b284231eaa2d1c5408b4d167e1c5499a4cc599a6210a63ec2bb28a603d46504b95857620846e8800d01fa3764324926f006a015c32bc2e91941154e18d82bb0b62209c32b86a51ae20034322864901fa00d4650911b05ce2e5220ec12f008616c4413874910ae320c0418325083a31f455a8aab156e33143079433147a28b455286010aa533162d888270e92215c8f2859b0b2e0304239846f1eca151c27285e498fb320c3a485b1104e31f43228649198a33ec00686a508823e8267dc6a723a5331616180fd012e00d402b806d194e3284a3491451bfe26ea650d55d06ad31f62cd8597012e11bc625ca0b23a6003220ec043025e16c4413874910ae020c1928c831942374420e860f0c8a192446b800d156e331455a48d78d5e138486c87c5212d23561ad88d4883b47942cd949d2b0d04be55b8c83025e107446b4b9b9022201c13f82aa91af2ad44c3860f2866290c4f18aa115562a9430088cf8cd210e60af8a4a825f010c09788270576320c6958dd11d863b743228649156a2a945518aaf15562ab4006803520964a1c118877b22aa233c3ba441d8086020c0978827190616d418d88570e1e1cf420e8ab5154a2ab455184331c962cb45a0926911ae3b3a20ec2bb1ba23b0cac18a1e825f2adc5508aa51556320c0978ab50c02261c3079433147a28b45fc437d94161b52097c083083a2a940218d2b06fa2aac21c8aa1147604ba22ac601173510e65848a6118fa2a6c59e8a7f15ee205c424441d86fa010c6958083156a261c32286491556107417c812f154910762da88271ba2215c42a80350fe608c48388b8122ae003404b859c825f180420e8add15a229ac56d8a8719f606bc097441d8c022ab45518a6715062fe467e8433035e0dbc8848a3086fb22bc1be4083956e107421c8043104e1d2c04185b1183a28e45f288af1ae22aac3078c4b154a) (ReplayFast.packedGroup 6 0x3f145d9809f1c9a00d4231877b0fee410c5e3823d25260d441fd82ad05820be40069487265e116c5528ab71c0a2a8c2418b11166e577c65c4483881a072c3d791fc847b009411e44638a8a22ec447805529361a1424181712ab2009a22cc8750c72133a20cd1ad29c6207c7e28bc1033600d20fac043010a4a3445d82531f8a2ecc0fa809f1c9a00d42a2880f100e0a9c3d5823da936134467141f59f8a066c01a85452a36201a0f5c8bb0e961adc4f78016810b010c45d873d04a6005c0e780850a924a4c0fa880903d60a9c4eb9199038d07d62a49293194e1ff40b880f521c6049a0f5c73d1376106436b4085900e1e7c653929302e203d409386850d120ff4a68808524c618d404441cf91760c7c96b90d6830f010c94688bb03ea061c28781cf057608f43e28285051609fc702835106b6446c2a48c7d0c1e07ac38788d683d722eca9f8811156e1dec0f58a8a847b010c45d81f5030e073c2878265251a11641d0827d0506118c3878d2b0df215243fa911b247208f49df81a3156a2adc7028aad15462a945f989e913e22ec460a88db146621ec5538ecd18da153c317837322de2e1a37cc043251a143c0e781f5030e22ec22c828304fa118c695870f228e1dec6b6860f156e2ab45518aa508661be4a404d6d857635b4650867f0d0a171ca6e4d6da2360cfc27f85e895172d4c9bc8a8a9a573d3c72091ad0d5e446ca8144638a06202488d923922aa00846df445980661214021846306b6446c2a48d2b0c1e11643878e171c0a235e72388d716162be459f8d6d1699235e5568aa3154a10cc5539433266a235c51f4e4796322c245a28b5315ee4de48a544598086118c88d8549057622eca9f845888c70aec634835101ea03f485c945288b32adc0198485005e010c45d865f1a56203c403860f04f239241a8835b08c607ae5518aa508b233f40f58b3688b32ab42198aa7266a45a20e7c50f00864a340fa81cf0f5a1f1455a8aa308b22a923d0ccfd155911665568aa7155e3bcc90041cf8a1e061c021928d03ea22ec723860f1cb20e8413e828705062ad455b8e7110f628fc51e89ed145a073c3d09146839f1c3c01984850ef621841ad938d22aa073c5518f091549073e8d68459039d39c6021928d156a183c00c88bb101e202433c86710ef639dc428881d1ce2455475bc35b1cb721ec66988609cb3391c307850f006612140c3801900864a340fa88bb1cb219e42a486711cb600cc73b8851103a39ac7388009296539c676080d51ce2021c0928ca09cd7207440d82311c7d3966723860f0a1e00cc242818700864a340fa88bb1cb2396e3878e17156a2adc5518aa52866392c51f4e17846246b472491912b2a03f470b4e59901e201c13c829b1c92410c3d585ab09fe14141a89155103e0b04a414e498f223a4422c80f5261a385a723c50f030e010c94681f51176391c3878e5907422ad455b8e490f4314d43d04e49956e0e848a3877b2a362a8c5528e4b1c922a8272cce470e1e143c0198485030e010c94681f5176634ac40193871c2e2ad455b8aa3154a392c5188223051a078c735835b1de62182725c9ed13f23c247404e478a1e061c021928d03ea2adc69585351c8e0e843d0caa1150647c43d04e49947e28c45b9923510f1073e017803314221e4c00681cf0d62456a723c0431a56152494688bb0446179c07a80270536202414685ab1cd6078a70bcefb142200326dfc25f26b1143e287804328ca010c7e28d2b917631f663e85c70cfd2f1e7478bc7001600d4671c483265d32e62a7949898532c645848b3d15ee2a6c53f8c2914c12a2e58c8b09168a2cf49008af68f530aac127825906a11b1e018819b0fb9061e02188bb0e9627bc00b86c70c6a18e401a829f030e0c6442c82130ce20a24407418780864a3445d874b13de1b1c31a8639006a0a7c00b81f50f520a7c31c86350e964a3445d818710a219c4407881123aa32e410782c1132b097c0e64187853e1d2c40e8cb9030e140c671881d20620d6411890428d8f010c45d874b13de005c4ca829f0d8e0c64109821503b206fc5d995328d8f265414f802f008622ec3a589ef002e07d494686c70f530e8484a9317101e084c29a87a88d8f265402188bb0e9607d494685e701ea34ac74885ab04460d4415685e509821b1c5818ad3160a57745454d2b853e010c45d874b13de005c0c387ad0f8a32e415685e5098234ac5698b0515172c245808bcd151534ae45d86c7954e1b1c5574ce381ea009c2d59556997300bc019828523aa0d641a8820f01ea51a24cac04311761d2c4f7850f006a151463e47a985f22adc3d0caa7156a2a945508aaf15462ab4541811308ca10cc38989948a1f0d1402141f5808622ec39e81f50c6a18e42878cb9006a1ea4671909504fa0a0c64d88090f4248e2671cd2b01ea57946539261004e15246718c9a9a570aec6348359223609e464d47a98c721cf445d83251cee214c33887a9212a331613e880e9973143c02181f50c7218d439e88bb0b8e54fc4288fb7103600d43d4909504fa326c4048ca701ea17ac16284e5133b002c7d047a9903a206c94687a901ea2f7ca3491c68f53207440d8359045a17ac1628fa08a1f010c0fa86390c6a22ec39e89ef002e267401a8cb9053e326c28780f50c1e2adc6629095262e061c109820f0ef60be40d187a90bd6)) (q (ReplayFast.packedGroup 6 0x2f24449864d0785013e6cb88232546387c3e78e6504fa4e9c39e804f0b824d72027cd2b1b2e555495188231c3e1f3c732827d274e1d2c39e8ab5074200bc20f88211542359c3bd90431b9e360c0278081149636fc89488609b7f28ec51b88dd153e10445554d67a74e203402a854d0afa13ec9f1441faaaa1cf46b38dbf1c8e15d42be93e3109e107c00684e5109638b2723cd670afa4f8c040841f2ba1385ea2f8ac69b7f1b2c02a4d978d0218dc8e546998b7a1a626c1d4250af9322e3258c8a9adb0eec94a4d2b9a56229c41194a71e9534ae453864d077a3d4267ec2bf17a11f4e3e9910299c711fc2064b71904a2dc21c8c8b1072133160cd841b081932e63e9877898fb010c412808918fa228c6af4ca981f6563263ec0890086209445184b12b112f6e005803508fe1f6c7744baf8636285a22cc6ad058200d45df87db08b12a2e3ed800d08e23afa2c7c3bf21d5091e3ec84790e05022602186b715161aac35686a9011203ec0a78bee8113010c3988a8b0d5a1adc4128247175e22f44f38c0510a62144190901317b619142c7808897b7196c76485cd03c249fa5d7c2471906010c3988a8b0d521ab4355881f0d6e209480980fd17ce00cc3e58ec919422f6c63e8707173a2eba63ec5950b1a015c174885697b71fd4a5940c18d42209423b85b110fe167442b80c10029091e02187310d6e22ec1238bdb1f89091e02188250d6e1cc433b88bb0c6a091c63e8035030e09e46844c7d8086404c5454c29a99e1d925f3c3c9140d2ebe140818695171adc545863900861cc44658649175e053c07d802f104a2f9c3df86c920f92f9e02188cb151600bc35b86390c9203ec0a78731175e2f9c41291d317df00bc00682c3140d2f9e45e8731104a002c0f0870908e232143bfc77f10a52a2e02188250d6e1cc45b68a8b1727344c01a4a8b9196010c39888bd104a1adc5b6840d17ce196c23d86c715162e4c0064be796da3a645edc7cb0542342428186792aa12f2e6cb887691971adc3078043104a1cc46418b6d11960b0468980350c7203ec0a78e9706b21b2422c835b03221eb455b8877147a28b455a884310c21dec71c4bc1947e2a3e4e18aa72822160a465c0430906320c35b8a8f01f6232c0068bc1178f106c78d4bc180861adc5478c83104a1cc424186390c1e1c0c3d68ab710ee1be651e8a2d0df12a3e412873116da1b1c547800d006a2e4e4c38186951f20943988b6d001200d454787cb13ea22ec33b880e96db14b42988702951f196c96a840c919705340a788ca9517196c963840c940f2f2c1ac41938b8e064a4fac27f04f61c1233bc6710cee21424c3c281050a1c1246bc9ed0d8a0b344a1488f961644fc58d485d848a1ff611587930ee51fde37f880a8feb008c759476197862ad237ccaa1156a2f0c5fc46c7881a2e745ed87048d7b1d7ca6788788d6f2ecc0218731104a404c35b87c90e0611e400682c117a11ade0218731104a1adc68994968d6f2ecc0218731104a17942f380fb081a180e20d800c8a1f11e45b6448385762f42231c47124ad116638281df032e4d3c01a441996022c4459f93311fad103638491d50e05066e29585270e0502ce382852f0e11010e021819b0c6e02cc4119073114a529c5df43cb86362fba1a4c5ed01fa0d24a39425991761d2c4f7419b8086010441386330b5a49b4af440858582443c1a8835904b252c2020c043106202140cd804101662a0c31a8a8e8337010c042819b26521d2442e86352405066e02180850b8622ec3a4854b0796066c542863526210f2e123863904130504343419b8336010c04285c30e9222ec428881d10b24a342a5840d1ed618d431c912d07961d241048035101e204414290430b560d42206c8bb1ed618d431c8be7194e03d4207812306a5066e02180850e9222ec2a5819b1ed618e4123d095198a0f220cdc043010a170c3a488bb10b2152c0cd8f6b0c6a44b412383cb9cee033c20742478e92082401a87c5101d08f634a8760839f1354283419b8c72066a0c3c2c3195102160218831010a01044fa8a830796091a042c043030e021415d8ebb06f60c54178823d081a005caf2835721721d2c0e7440d84a6261c3a58018847b22ec18a823d076e0dec75d8b93037a0714af2921b0bd60b14768423d86f62dd41fe81732bc902160c38043251a22ec04283b7076a10340f58019156a116401a8fc5154a08f43e1951b08c607d211ec7a1156e08f435b8ab0881b010c45d873d006a18d493381f58a8a18d440781cb87d61a12042c043251a061c0fa802f0d7a02140f58c29154a072c3d687c50f4208f67028aa3155a103478489e917ea330455341cb830e07d4042804303d600cc01786bd251a2a946148485054222ec287870f1c2e10643bd8ab7047a0fec17c81cb0d6e180c24181d1042e0a3235bcd830f5e103211ec77b06b608f2301caa30d6e2ab420686031e1108f655b823d20751ade5a08b1524022ce220cc2a126f61524949955102e219e401382230831143e15088bb0a06203c94995510cfa19e4428822328ed0216150804311761cf40428c9b050a4a4caa8835102e220746538e7f10a1120e702823d140e3bcc3b04419a8f2464a0fac04303ea3f143639267006908f65568cfd1c962a8a0e5c1cb167107d6021928d030e22ec04281eb003207d4387841908b2) (ReplayFast.packedGroup 6 0x13c9ef90a91eca3de43e694012a8a570c92c85490fe203bc1de802707fe0e2c7aa4f79915a1794aea889703ea37fa7b5c5bb1fd93d9645694a29e9f013c55982231e9e50fc9a64f4f9eca222411185e50bce22a47a785451bfe57543e795450d0616ec2624f659112088c2f380fb0bca22a47a785490a8a1394a438f63877e4f627a7c8a90bce4cec34285bb29b93d3644b87cd292d088e1118d83809e2aca67cc2a5037e08521f5ceed155d0f9641988372aea1c5c56882ff1511088e44480ff0bca179c89c8d83009e4f7c11188890bce17947a78f4d11564c547b194611bfe504c67c857907ca0aa41f585d30032034a7b1c8890bce013ca4795b51eab22ac44e85e7112e1f34aa292590afa15d40778e87019a57127a6cf4f009e4f7c11188890bce17947a694610be250046ff84fd0062147c2bc85d31a563d5440d881d1cc20cfc01382ab01e6202c36993ec9eab571ca01445988b22a6a6d0d59d1b422fda7a7c04f27be22242f385e501ea03ec7a78f4d11560ee494d4f4f8be24e84a318ca71e971a9c0dd86d69ddb1c4438b8aee8447222485480ff1112179489c85e70446360e41595e90b4216a480a4223809e4f7c44e88890bca00cc6ff802f0bce523c92c87cf00660efc07a8223113220741a885ab073e1fd414d8eec9113013c559804f27be18dc326864b1112312e62580349113013c9ef88890c8e18dc6c18f4b28c24c1c223844f0c9a192c01a86370c9615347a78ca70da603cc0068f55023e0af417a4f55906e0be478781d9053e08327a7c7cf100e202c441829b004e03cc505948d00193d2e2be857527c6174c03d807114160d326c1c889113a013c323863701fe3d2c2118ab51b062cdc6ce8aee9b07360c6a48b409b07352456e8af1158e0d8438e93349113013c4448ab286fb15f42ba85d300f601c4653837c98971f3c45582a1274d222602793df18963d3c4448883103a206c31b864b1f3a201c65380f51eaa360a7a7c64b0c6e03fc02793df1896220c44493a70c9a566c7b14c4b8c9a192ca558f4f06c645147b2844718953d9607f804f27be34ac15d8821174e44ec36587cf0a02202c14f8f638f4220ca7aac0f5024a32845d34f4f8c6e191c7a6c04f1e97523c695cb57106d2366152821504be202a3f3c2c1006a08b45df8350867f0c5c88b40ff81fe191c414833f0d421f1c3948e5119b63ae4363433f867e03fc3e38e510c8e17942f895ba867f03fc3e386471052163c5db803508fa16842cb85a911b1071e07c85e681ff071c07f8637067d03fe0e380ff067f4bcc8ac8b7908fe43847128b9c81ff071c3e886a9067e20a4027864b0c9a2e9c76791050fce03fc69547e78fa21aa43f384e108fe43845ce828121a21fcc3b947e78d5232e4762828321a1071e3e387e7038e0cfc414889111563ae473fc829113239fc7a586ab0d8d3d2e4148899078639fc143847f0e0d3ae64148eb89dd31f1c44c4b65a0262d940064b8b85460fe40ff82628fcf071c19f88290f8e1f9c44887f300aa56ea0e3cb8b0e52071a5edcbd915592e2e326864b0f8e2e2c01a8ecf009e18dc738882917b60cfc07f847f0e0e09ec774845321e2140440540ff803200243558cc51d7e4f8c2f584150aee03fc98a948f064e174c08d80d29d9f22ac6b64b8b9d9e2e2c8788054971720a4325864d17b63b3c006804f0c6e0cfc5c5935c9d9f013c31b889d0e6a193419f882900123b3ca478d470b164f6a767c055260e410c07f4e7190521f6c0ee8705174b39c438341c79052192c3268bdb0d42071c2238d2a9717453c2be4459959a4d2c571433f905211643e38ba50b1e1f9c44883c1067d143e355850f00690cfe2f285e7176603d419f834b290e00d4006852709a24b44013934717152e9631b84590e6a1ca40278ba5189e1fcc02a948f1d9d3cd68a7857488b320a422c8b970be24f54325864d17264e743e38ebf27092e5e350844719f62e5c4104459905211642c787c711320f0401a85e517663c22123c8290d56091a784c82903361ab45bb44599052013c325864d0c6e11640e38ee900693bb62a6880a9dd3523c2be85750ba601c400686ab220a3b3a76ecb4916761df45a74ecf95662ab49a28bd98e3a1c7c53641c78c6e19343258829009e1a8491686d9081a523c0e38ba717b23b360ee89a0809f4a8c0274e1da60e15d26afc5e509ca179c01191ec9a57192c3268ce2809f013c69588231abe228c39887c71c3a37a2726c1dd0e0d38766458891112619341e182871c9a1b1a6afc04f1046228ca5387c71abe387401a4eb99c4a2262759c41b1d7d3a6623f87029cff1f64ae44e718d5611fa72cc82311463af2726c7070d564232725c7c71791391e72391329a331a3c68c4e498c961f5426f956d0bda1abc6ac4e47a9fa05e2716c8e3035234f2027c8a3009d373e2f885ea98e316f46384dc18b820c926dfc5f11b821dd233aca11083f5354006404f809e208ca5392a30f8233443268637083e1d2cacd93a6883f19d40278cd10c6e1934951869f10461f0444983a1294e5554695841f050609f4214877b1d223704a6385750b822a8455a8aaf155a36fc8ae8a9e9b7f28c46df89ed148e35f45244dc18be21b2c3bc404f9046529c0274d978b8241926b3c3192a69013e02788231b82013c01a864d1ea24d4cadd441f9046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x282c006911b1f3a1e7c22281ce865b0efc1408279269a305c255430987d620ca111c04f154905e63238177009e05e41f2806682f305dc323860f009e2a949478d2b16622c5c5a18af5169e4f0ca388601199905de326864b1052088c350910502f205dc19641798c8e088c39488290d42192c326840d220a4e7433a88211a0e0b740bc9350844720a402786470c1e088c970830927be344c5458665155a2a9416386c316922cc458b8ae1169e2b2c34785388d870b1c41487cf0f2e1b0c22d8edf0d162ad4419871f14ea29ac8bf853914d11e5e07f845b0d872a9c7eb86c3138119963e783bf01fa061c63482792236151c40584ff22890c2611192e1009e192c323866506122cec53b8aef08bf1c8c419430986121e5c57a8a7d0e42117a184cb0715a629bc184883688bf2cc457a8b4f1dba10cc22f8b488f2f2f6441942238cea4f7c111832d9ea62aca111c8291a260a7c0ee8797065a0ca411147978f9e39bc0e6828d04be221c40446758c8e192c332832702f24dbc7c941798032191c02785cb0c9a192c89981790236048401192b30bd656bc76044ab8032172c89981790236048409192b309560d4a332c7351ce112ae0298ec082ef1a84396840d08e24bc207fc73b1c9903ce5968aff15da51c4587404f81fe013c31b88a9220d01c641486a919e1013e0388b7901e6013c3e08665006903ce6c180ff009e01c48ac90a9005e05dc9a64085805e00cc41492f30d521b1a027c04f27be01c40428ba7115603fca7c87c105420eec44e880f21c615f42558578810b2e9c0388085009e03fc9ef94f90f8244bc079889d00fe531c2bc84ab1c362acc14dc30d106d03ce04280ff225e013c323807127be53e43e088831d8e19d421f800d057e01dc2bc829b01e644da14dce91004e0a6c77c46759d8e32cc32380ff0afa535433a93e315161e5a44ece91004e0a6c40447998ff6131613c8772845b2ab46a48aae82ef4a14abe95650019021602789e080e3227407f804f27be01c41168085089a1124625408580e208b445580ff010a2d8c0bb94c7009e4f7c2f285e71c9e1e6426295bb0f8e2f145f48ffe978b151c27f9573102212e415480148f3303fc5b188ab21520ee41bd80fb11f24b2444b83ff290e00543e687f10f3108b604280ff225e08b2042c071009e03fc9ef889d010a11342248bc51897179445594011bfe150c67b8807054e1eaa5e2c22d01fe02145e2946123552f1603880ff010a113402793df0bca2ecc6ff85271e12150c9a885bf097a004c5598b570fcf4a0c41a44c5915656ca0bbc0ff105616946b84085898a01c607f864b0c9a021401a87cf00e20d8c0bb8449260e4514a3380f3004e0a6c5e28ef8865b0774009820e82ef01c41b180ff0892192c3268085006a1f3c02793df260e05dc079802705360cb4455880f0956519a196c08501fe013c942935080e30214a6a864b0c9a021401a87cf0012013c0bb807111560a849ef850309ca5602038c04f01fe0214038935082ef002444e80ff01fa451416183bf06a613942a384ff279e1fd2042cba702ee0214325864d01fe112421f800d1112518415e8363089a22740279307225e3b4c874946727da410c17884ab036a4f3c19641778c9a192c01a8085298e193407f8b6302ee15f43f388ab05420eec20082e907fd1f9e04280ff16c608b60279350844b1c445574085974e1f3c112836301fe1124226889d009e021445582a107764f7c4078893101212ac40e87ab297e519a042c04f26a2089498380ff087e00341b185bf28ce03fc2df87cf0c9a192c323889d009e0efc3f380f5045a16ac1cf904d010a015414d81d910160c9c2579132844b2e9c07f804f044a15f44f088ab05420eec8714c0d8e222ab25e2c26104be3612262c4c501fd2846a048a8293c334ac559497b863a3ac2262d57b098922ce40d88949113446c3f3479788363b6a27ac4f509de199a2bbcb4b0d1e2cf2122c471084101c603885bf0aed08962ba90ed0af9088e39d820c81ff03fc111804f0f824f7c33282450d461e3473e80a70f2e479c11285e68ccb45642f285e709b203bc74893f2848b091407f93d524b1091611180ff0f82091433287fd10362f1234fc77b205919963ea84df17ae3922262c4c50bcd0e2e69e89c681ff03fc02786370c9a192c9ef8c4a86071dec3ba40ff809e088c32586370f8203fc9ef8f4f174e2d0c332903d159622745a786470c9a183c181948f08460e2c6bf952d001a0df4351869f110636d21bec5f108a61dd4280888886074f7c5a1866515ea2c5c2328acb1662121454c830306f9199657a871b0e2629f459d829f0d461e347ce880a8607108c5658a99055e2b841b08b4315ea4f7c1c58d7f0cca255c4bd89e1146622cc18184930cda264c4f58a110d4636841e88c0c9423108c2298d7b0a024ac2332cbb1132e124c29a880b256209e46bd86a30ee50e2e3bd878d27322cec5d8868d0d7d0df61578af5162e1194508837d16761a343898d6507161dec332939917623502332c77b1d224e640828bb10d8206c4716430395c214d4332880b25620a3c53e830307b93d3e111804f27be3d3c7aa88331dda1c5c38c86a30f1a40b45364f5581fe2aba7a7c0ff07c93cd67768832871754b41c5800c911309e4405438b9e6a15f2111c2231e9e22b444485e50bce) (q (ReplayFast.packedGroup 6 0x2acc033863702ae0b041a4813d155e42a43e7889704fa203c2a5861d1e690d2641487db11210b060ab80670c6e3d8a111c6a125e1055e4548066828b059cacf406782ae019c0278e4b0085030e20d847e80cf019c5594085945a258ca65845880cf055c0338145010a499c6d788ab044502160338085028a030c4158157069233ec26d85d881fb1a843948702810b0514033882b010a1f5426f8c57215e2f5c07a80fd069600347488b80810b051403380850772030e3e68e50810b019c0ab882b1106165c6098145006202148be809d017a030c5bb82c1104206541798d2a910705140ab870d8a4e1792042c04f00ce055c8f281450062021423e87d90a1e46dc2ecc15726e9088e93395c71ca105160338157010a20ac01a81451c4a088a0ecc1db213105160338157010a20ac01a81d9187205142f341d982ae019c042882b006a389444a8e510bb222ac0ec87e1027a1c342378d5f0b3616cc9a6470d845a455c65886d48bb3055c04280351c4a1c320ecc085195200d2033cab303b22de403341d980ce07640ab922f0f2d076603388830d4607640ab85d9027a221c8ac883705f22d5c88c94c8910f2abc0ab813d0d46207441b8833269a2d5c38c833f14cd220e2ec822c8f2f22aca0f45d983b2019c042815710524bcc3e886a9006a22441de915923de05042ec812d0e0a11fc5508d2b106e4d3417c8b5903b6560c73645d98d521f4439987350fe611fc3b990e1048f065c0f042238f8222620ecc06702ae0214a4a85d880cf013c0ab824703b2220c38f806683b32a9c3cb8157110604f40ec8247010a088c55a822d1562153c4198aaf0d2a1c645558a67153e221c7fc8a8291133aa47d8488785520c4460c911903cd220e12383b9010a055c4558f4c8f2f055c123871f90521f1c4558890848f091c559470d90523ba2371cb2d1a922caa29cc6ad143d091e02781d9048e4f7c29c8ab1154e2a941168aaf156a2a8434a854f17862a7c49a8ce914622a0c4db8943106e4d346a882ad05f22d6419f805903864bb229cc24727be055c1168aa119d22a0c15d94a1106e4d3419f8b58878703d4adf4247810a055c41482470f8e226475c83c2848f20cc12386e31a55091e04287c71052055c44c83c10e1e00d41238aad0e3e299c29c93748dc71a844148ca483b334140ec458b84a208da0ecc58b009e076494780668c8f070c18b82ee8c3311a430c8fd68a731ab40ed80b2869b2bfc5b78b2a810b055c027808500861f6c5e44085956614e43eb834d02ae2a9c72889c91b5e08b435480850fe64df229cc64702ae42a429c813d155e187411644f1945a2a7c55a84f115411b0e1b08f868a73055c1a68647154e1f3c7288287006620ac29c8d5f182611dca2386658d4248f2323c34d077e1f3c7288aa6869b2acc3238157069a04f433290a9155e187635a8833106e4d3438b871905f22d5c30e8b59154619d6009818a8c3b20dc17c861d15a11996323822c8c9b3524556434d8c8e055c65983bf0f9e4f7c44c881b045a00cc2f385e501ea37fc1a6464b97be070401346478b0200bc0ab90eb0b1e1f6c1dd828704fa2acc4198837269a1c3c17c8e7f23ae2d6a2c5c1571b9114e6355870d073b106c2f243718e561a842064157974e055c1b88823073a3992255c6a90e721f4a1cec04f00861aa441187d70c9a192c323828705061b1c87087790e6e48121b8c1571966191c02784ab00ce0e7445083bb0fae0dc2255cecf073b013c323839d0956183c0ab8cb300ce2a945538aa1153e2abc2c58833106e1b8c17f85388b173f5c4e08a2d156a13c65e18934895756e40ab439d9566055c41486a9220a05de5ad883682af013c0ab81770086229c6b6417782ae0eec3258647009e05dc1ce80670f9e22ac15093df0b16140c404881d252652fca2d955e873b055c1dd8d050f9e0dc645582a127be140c404817905f220da0bcc3fb08024a4c5f4826102460e720bbcecf02af192c02787cf02ae010c4118e6511461cc4143827d190a1c1c9d384a31a11055e3238aa702ee191c027815700ce05e49ef860f06e212ac1638aa5106e20cc17c8aaf1a921c6430e853915562ad434a84f11591187656d8a6b053e070c10a8013269914e65558ab50a722a7a255c04f02ee191c0ab8d2b00cd0f96300944c86e305dc323804f02ae019c0ecd2e11a55061e55c955b150d055e0bc84890c8e05dc9ef804f04ca183c94781d916922cc458b8ae116862c1c5a786950c02153c0ab8a99030e2cec9348a31146a26dc4e189e31e523f5c333861d08d21e6a0abc60116862c5c6908a31146a270c79789e302ae3f5a196cd49162107661df81790c8e05dc9ef864d1a560aec3328187106e20cc17c9283053e4d34051801323ae33e410a828103b232f41a8802305da413a0c3c6650c9a192c50587eb1cc2222465e415788ce11a415982b116d6231430e8157135217fc898417982ee013c323818700ce0cb4027860f0c8e05dc0bc92e1030e019c1b882c710660f94557871715e62b4455d8af707d71a5429c43e5965a1c5c576437196063674573418782f24b840bb864704ca183c111818716622c5c5708b4315ea2d3c30094711382270c51689df10c618741b890fe865b2c4c6ce8ae8830f05e415d83bf009e191c0bb93df0c9a192c184883705f24464196818706a2) (ReplayFast.packedGroup 6 0x12e429a83a1272e2adc782887b147e28f452189b7145a278c14e8b09017a2cca14ed1e92a5101b6009809505520c749848fb103b60a740b38027039a01b49a38471088212e41d181450806052c09280d287471fe4396406d863a01b41d1429d804600942a381cd0896329c3fb84b8812b0c7400980950cb60a7439d8a87242e11cc01382a926123ec4196803502ce034c03784bb08e24d1a196c54714161f24441429d865a0a721c7c81f08410cb61c7831d055221c214ec31d053a016419682bf0e9a0aa48eb83f105e10cb63a6831d053a0164009832d036a0f6c61943e1887a00d4236853e87b700341f085c90b8a025418e829d00b239b40b383db065a07f41fa81530cb61bf400987d50b7e16cc2a982891d9212ec2a3880b08361dec2f28ab31e0a1f6c8f4885f146a278c33486e287eb0f842d985c50aa600cc14482870a4a22621f8c29d00b20cb40fe8095063a39b432d86fd07ea164c2a9432d812a0c7473682f707e23ec214ec3e10b6616fc2e285c9063a004c14e845b094e128c3ea82a9065a22ac70d8552865b166458b832d162516662cc8b07169e2cc49998601199116662cc8b011a922c0a2ccc8330dc6153c2cc89c1183e15aca2b86010e222cf22ccc4191fae352430d8b46853b196c32a829d0066166232dc095063a01e40b68e6c8cab00bc2ccc74d0552154e18e80131112084a14ec31d0026154c03780350dfa0a743a6821323aa151c44345538e9a004c18e865b09770c740098cf9004e004c2a384b9087a00321f0c095063a004c06c83e112f601bc0b385530caa196c2cc87010976195404a897b02ce004c18e873b150e00d225dc74d225a12ec2808cf9004d1c063a6809512f6004c18e80d900de0f842a9865502ce196c2cc800d08e244b481981bf0a8e009a2ccd4d90b31195604a8013063a0364037874d063a004c154854304263ec425e818f08da00322a9c0130aa61d3477f4553812a25ec0b38013063a03640378cf50a4a196ca6c8013063a02544bd81670cb633d406c806f07c2154c32a465b836a4b6401a465580260c7404a958301b1154e292800b0e164c842ce882727be40cc97d956e8a4b1954027865a896b0b944104473837e0a8c3a68fb087c30c7403c816d1d3d082e1058026812b1d3404a40bd81721e0c2b540b98aa2153c5864095812a02f418e8013017200c404c8167096a468c1f0800b23b90f8605e831d0172059c74f80950026052c81982ed11f102e604a80bd063a004c05c870107c200d423980a3000e079c61943e1817a1c0404a831d00260a747d88213036a0f8404b94d88173025405e831d002601f403780790172154c9fc8525097611bc0514553801606d488c8cdd006a028c23991da8a4b4fe421e8be9004e0a8c2a94095817a0c74009873b242e2a1c04a803508ea1c0425e84bb00fa01bc9fc8525088221fc64480a2812b1cec18e8013242e02f404a814b02ce003474f847100f212f425d8501090f2fa4ae58026817b0c7400984870e76485c05e80310ec62fa44d48a28817b004c18e84870e762a1c05e85b30b7e00d4545873b150e00d423a889d0146002422b854309712a2e243873b002626a45054a8783ba0a741094a29812a00342388ce48ec702f4243873b07b60c740099217017e0bdc3b18035012a052c006901307f211c40fe8708941711d429fc53f097126a605e84870e760c740099217087a141400683a305522f5477c489da75a112c61048878972220e282880a8fb72d1459e8d49169d1f563a384b4890f02fc18e801305521d348eb8fb1031e154c5f4831d00261d342a38487036a12e428282a91016084c14481e68f0747a42f78b268aa7154c3b1c033005e0a741098b9d07f11c0618e80131d3e12f425d816d0a021bf65f492e7004d121e18e8013090e025c239846f0132003466f8034890f0c7400982a904263ec40c783e183ce00cc017848687b70c740098c33063a207417981b524aa206c00981fd07c23a7c1ed81dd0dfa1c0497d800d074600d429f84b90a0a3be21edc31d103a0bcc0da83db005e079a1f0c31d103a0bcc0fe81b52b264954009817302ce0f841fa8e730ec603642d9878303ce00cc144882f009e195444b4783863a207492a82f303fa564c1fa86fd0a051d8e00980bf0ec6077438080350a7e12f23b1c1e70b270a242814487890e002405143db863a004c74d80d31d3e164c2e2882f03ce013c019865521510e8e04a81671cd90dde14983a307b50b264f59153035236b4516868f1bce34e494c82c906ee271c473855d02751cb6350872d0da918de59f8fa31616019c463461d8a4a14c434345d9862a3bda26dc5bd1f9109e6155827904fa0d4222cc8251a6d0d2676c8cd328990cee54f91bb150504f610f876280cf2c2c19d8b3e809f013c09e804300ce18dc72542c18f2628a4404425b838a1b5a0fac8291bc1055e397902c827b2acc12d80670c6e055c1608c8b027a0d243e681f5112d0d2612d80670c6e055cad282c18582055c1a480670c6e00d455083bd02d6564441b82f908021fc4ae1434982ae0b041a480670c6e0f3455784592a8a20cc9a6871719e62a8a22cc0670c6e179a1a4c15706910f0e95291d886971e0c3c288e684b70b040ab80670c6e4f7c65480350a8a1f34407880704b617941e185e68693019c31b8da88583))) (q (ReplayFast.packedGroup 6 0x256455f48c7918e0bae22d812d05d5231e552887f156a18043ff88898c3632446038fd68fff019c5728acf266e325c49a4057916a015a16ec6251fad015e41287311176354c02b800b0d56344420d82dd0f7e1c140f089870ef11ade7d1804f01710b760088731104a22ec42885b90b86354c60282dd18fa0baa16ec011050e0b72175c0fd0ffd0b7600888bb0e6220946188d5310a2170c2dc80b9156a0b746028aa5155a299c55188710ffe1c8421988c706b644a4a1b42dd80ae209439888bb0d56240c4294287955a1a3c55840fd9542449c55a40578e62209445d88510b86354c6188c0501fa015c14386ad23910a1e4128731002222ec6a98c05186221442e180fd00ae0a1c3e3885305d60b7417390b9034604b42dc81c91a220094139825f0d16318440888b50cee179405c863711122a944ba8ac5157629a45668721086637b42fb8ac08c6f0d5c1a8814721290f561d0835110fd0a1e38187070d5a07848c0827b04be202207ec47f256e00cc35b40578e62209445d88510b72170c6a98c312a7e0044602812d01463444345881f116a03f463e80b912f60a1c3d687c90f960f545038be70742052c006805700b22a940bd872d1366305443c8af915022cfc3fb87210c6d05ee3c1817a87ab5794a6e83d51fca052432e42878e0e078413d82870502140ca3d497b8e621f1c25881e10e0d03f645a88250e6222ec6a980a31a22207c345812d10a216e42e18c3100223014444835b05ea016407e897595420d8455a40fd958a2aec55e8a69159a2b249b0877d01f9222600888250e6222ec6a988510b8616e409687fe817326a405c8afa8fff2a945568ab114ce2a8c55a88710e4210cc3ff487fa6ee2a7a438cef315691fde76a8b528f072c7c593877d16451cb684e856d0bd32bdc2198b3c82f72c344d48b1f15fa29cc591817b15d50f5617a8bfd07020d3e2a48b9a82f71a3c07ec4330e42231a051c2bd2679004639888250d42028c00581bd1c7205ec07e87e110a200442e185b917b90046412817b01fa1f1c39880a322321a8400581bd1c721f8439688510f3a1e343d6879f07aa1dec18d82bd0db2198c6028aab069e2adc00895e5156a1e0c30785e91e0d1e0e43b8a3d145a4634552401185ea2ff41ad8aa529a628f45228a2d11ba4634008472d9f562f945ee434f8ae62adc17a8bfd29a60d6c51e8a45145a23741a7417b88b61cb445d817a8e5b1a8439880a3037a1b6415e8663104a344c0058c0510a212745ee8fab256e11fc35bc7c9259905ee05181bd1c721e743bd873122320c6c17c86a117be0af44128d1300163014451884d0fc219940cb817b1dfa01fc706417b82f60e7603f8578869f2184008417b8d4220945ee9291156e2aac0bd88cb01da3c141a783a1178221ea0bdc87115422ad49358a4a81471fdc1ce847b0fee0e7420a8c21104a25d435087310daa1f8433281e1005e329c68388af1146116c4bd88bb180a028c7e082f906360b9c1758ec902f61e0c35b872d10fe2ad2396c72d12e921fe55286010fa91e0e55b812701be2224553439d8d421cc441280fd0f0621fa051c9751176209439887f712fa25ec2e6884d114622bc00486a1180a308436a887f0032329c3cf87e108b601e4373866503c200bc76480a301a6054c1ce83f51e0a2a3c4ef8a3f0cd23b6459a49a9817239124bec44108e2308443f497b8fee1a843988e611e66111ca7d49758fee1a8439888251aa6214c43f84151a0e240e16e8bd0913b29545878d7315a9222655486250aae160c4e089830bbe2a942fb8ab4910f2b8c2fb8ad2910727d4684487f8d42343c07e401194c229fc5718011159921c655f8abd23122b323fbc6a10fb733f400647d595562a8455b8ab51496256454f434f87060d3a3c1cbbd0fc240b23b1c82510a21cb645d8aaa8e171d2c60e4701863247cc9f782f08dc718f433f465ba382508483f40b1a05e478c1a940818102183c7dd80a99f322aaa049c65b146d02062d38f270dc5012e2d385790b4e024c30792a718ea012c2ba8081082a008c229409389762ad40498955146212ec2d3882710ae0c7c38585a7104e215c18f81e915062ab4550901d16e634845258aab0f0e181c5c191a08127169c4138857063e2a8425d85a7104e215c17c831f00b21c2c55b8a8303d2160438082d305b22ab415981b11546292c555815f1d6a0a5c1d583a9128e240c47780930152319c058470b95062adc4be89e312ea30544bb8a2d155a21ec55a8aa314962aac5508bf9203a0eac1d4815f1d1a18140548b868e030dbc55a46e3a7d21b8c4bc895515062a844d78a9e8dc73b6451f89550dc64f4c79c46e3a7d22a0c169836f06ce2ae232dc8dd0cab2aac5418a4b15423e6c54f45938b4e15d42c985988beb4f9401345998b4e209c8048c748b27169c29f8031029a32c4953453fa4c615e225dc74b115e3eaa251c1c5004d11ce45e8c7282b717d40ad43f5a3d22c9c59985ef16110fc624c869b0f150f6e80d82b10f161a744e3427186de09c21ebc8250e72214a1eac19b09c90e8e1ea83d70526056214ec14d0a49021e469898f0a9e3d6c2c18df1000611aa036c013063a2a1c04a82a926123ec401a816700da008412f825104ba07045c584032b9a052c1db83bd116e23042df85b301a60164043925f053a1bfc25188d8853b) (q (ReplayFast.packedGroup 6 0x396422c80a307d210e42098b1109e20aec63e92fd017a10cc02c8ae905e22ebc1ad8d8f113913c656a920b157d104e3988825180a004402b81851f82396422c80a307d210e454885b1082615c42788059147a28b4431835b05e20aec15e82bf278e4b54096441388260aec63e86cb08662b6c52d85e9163d1b2e5688a5115d617a60af909d0cd201644ee88d505e1104e2f4843315a22944209951c8bd32b6c52d8413259d13c62b485511db231f4554443996662b8c5a98b19152216c453085e902be19a44ef89db136e30542b48fcd0aa22b3463e8b2687d3004422c80a30e62209472c818500ae30142c083e9175e10e45998ae316122d4c59e93b115ee17a46ad89b31372307c60a8cc713022ec44ee8fcd1fae199c566845b091a31f40968b270aee2d2c43b85dd0eaa1afa21cc3e9175e1604008845901461cc44128e59030a015c60284391616019c35b87ff1ab631f44d989b71652260451885dd10be13043bd93f50fed10e602b818501460fa455580a50dbe10e45188a2b146a26dc4e18c1513c63e346a68c9104ee2a944928fd7216638ac04344398e6220946028011030a028c22c83e9175e10e49e3812d08b613c4ac592cf24162b4c7eb84330c0747344e044f18b022b1455d8abd26c22eaa21cc731104a061400880a310c60d6c1f482bb05e2016403c806f202612d421c88c6896b04b43df8ee70c063b9221cc8251aa233244d9845b182a12d21f4c05715561cc44128c05154200440c28e5908b2028c2c0941109e2292a051c05715563f042d38e590146238455340a388b2396455a8ab70e62209460281852316028c1f4866908722a821f4c18500221cc44128c0513ba276c5168c151db22ab415d8de710c62ac41ad8ec30e01028e7e085a723161cc44128e59030a015c0088c051442028c55b8aab15522a9c782855715420fa44e1858308b612d452189e3119d12d643b87ad20261c0a1f4c9df119d028e7e08731104a116472c818500ae004460284b507d21eb43df80a30d562f4415d887f156e21e49078a3c8a032c446f38b188147288405143e994420fa4051c0a300190fa62d3882500161aac75f8705082a11e4a6385010a4a2f4415d83e88a0300bc0f044b5802228847e085a714361cc441284b51d6640440cd8e98896b004450d85f109823f048c58731104a116472c8057180a1eb43df8501003612d2280ca1b05c112d655b85a7263a28fc51e8a451222281446e9445096a2f3c5958adb14b629dc7098ac4896b298453f8b3315c6352c57b441f9de22d4a139cb0f163217cc586418580ae1cc441281850632307422c82730b4e1d82171c12d08f61f6a139c1850572209418c845900ae00443988c0515562a845538ab7156a186c5e185f318e22aa41708a9f241a1dec139887085c30aec5e8901329aa17c48a242739afe1f6a0c2c057296e061455a827315550b6e5e492cd0782148c2924273809e259a0c2c18504e61cc441285790aea028c03b800d0d561402139c731104a301402b8185296e09cc16d8ab515562adc5508d850b4e17045538a671496404c30d939109062a7a16dc1850b4e16f4398882500220b6c00586ab1a22105425a857c85b70b6c35681c9004a114c20f42db9ebe46040c7825704be38d46884273830a16f42d380110e622094139884d05b60bb4170825d143e14e48c0800b1ebd0b6e0c2801104e6213451090130e6220940c28273109a004451082db05c6208216dc2f325da0af42be8d11082a0032139c1850b7a015c0088731104a301442982e905b625d413990f10d96002c280c4151a2109ce280802504e609324bac57d030914065cd8501049a44ec4fa82aa830b015c3b1804f114606141fa4763a96e05ea175c9b70ad2383c556417b8e6205ec548801500ae00444128c050b9a1d8c1fa8ab505d62b945858a631652057c2a888df126a217c56787f712071aa424148df961628c451a89b713c615a433780670a6a35da175c731104a301455087311522292c02b83f50022057c55280a91552154433489dd145a260c42f85dd0ef60bac43847638e622094602805702f62a4463e876311bd1f6e41286a91d8e1f6a46fcaa114761f523b1c5cd144e2ad21a6caff069a15a2175c6a90f7e3a4a0bdc05715562a9c3988825180a00441758c7d00ae3c14641876315420fd405c88df154a2ab455a8a4b15522ebc0bd8aa3192235342198f8304ee0eac28890b311de26dc6988a3129d1237e398882500222d4c5858a8114c62ebc681806721664e244d988df025905ee52189e3147a28b451f89c3136e015c1fa801101721cc4412831b175e00642c285830cd2022c22d8153025a034c02c817b0e5a2c24463cb011bce2c123b1c2eb18fa0044641805707ea1cc44128c0501723c142e68aa109e32a9c0af866913b630544ee8a2d13be26dc5568aa5156e2ad46328f2920923e1464842eba96e1cc44128c0500ae50441758baf154a17342788a63149a293c52a951914c1173602b8aaa89e321fc2e68ab7192213c451e45cd9632505458d8ad5157e28ec4ac42eb80ae00443988825180a173418d845905d62cd45a98b0b0c021ffa175c763155621fc30d8c91147e270c17585828ec72c64588941515f62ba496f958e8b9b015c0088731104a30142e690a10ec63f0417c88c71632505452a8b1b15aa) (ReplayFast.packedGroup 6 0x3d82481c92d076123a655b90ef154d238655b8aa101fa21fc89194d291bf0c5445f885891ab3fac55048cf95ae29cc50a8b1e918f571c4498531112921f62cd85b122ad21d62198a50902b209c2cd48058aea15e42828b548fff209c45391df1f6600d41de86511ea11fde30a8fcc89eb13d42b447db801e26c2376c81505620acc4668f4911e61eec37647b18a961d3425e478385521d347214701855e316a365c74919b2209428045e9884a23341a545e18b7a11ca2e6c5c30e9240e22cac74b10ad14062e080131ce60c8c7238031005e44b44028eab23ad05ee9d3817b259913ce04c809717260032278c82d0e064b9480944b5910627d43e58d1c895b20b42ca814d0819120e474887688b3209c6bc44398632019a209c8250d42343c7ac4411904e21d21f8c81d293d0fa68968eff0cfd0b2e41388250b861d0c2a588bb150a12b40198315221a4b3429784bc80d3131c3d8875e807b22fc2e18608800728b460f85512146217c2b4824b022a13dc47188d1003e23fc4c48a0f0822000c03482cb07d20fc44e34003800600f48b54411983e15442b484f7130610cc212878b07d201a401e803b138e1d5c2f043e9983e15a427b8f4507b623121bcc61b0c222adc1afc04f15510b8e7c08a4285b7053406d4279a29a33020c2d0292075028e2dc857880df015c555806f0146183c7258ab682f7153401282aa814701bc0c280110e62209460280a302f609e45728b3f02be19a44ee8a2d126a379c5678903169909e6051817b00ce0c6c0c2805700221cc44128c05009e228c16d8279161a2c7c6468de7164509e63988825180a004402b818500ce0c6c051817b05b61f1c45183191cc61dec40488070a6a199c4ee898304f215441718cd10d5243445b689f522250b8e42d88c71f56140458a427990c60d6c2ee85df0982037c6b493c705760d5c127827885b7228c0278a31146a26dc4f18669113a057c5f28fab1bea2b6a0bdc06f00ce0c6c0c280110e62298c52d8a5502f6013c4518a3114ae2f947d589b714a2316452940a380de019c18d8319030a1cc44128c050146298c02788a30f8e295c2ab817b146228d44e189e30b06199c22d85350e0e4b3413d880e82f7019c18d806f14c61cc40088a5b10b606144128c051bce55a452f82bb1745028e3988825180a2a842c0806f00ce0c640c280570e622094602815f0cd227745168935156e2a7c45187c709620b6c449406f90b6019c18c818500221cc44128c0510e605ec03785cd01460b8c55640a386360c6417c86df0c1e185430d8dcb1f8e2c3452a8959157e0aec241933d0d521aac00680a307023c4a171c5cd00ce0c6c0c28731104a30145508a4b02be19a44ee89db145a30546f3887b10ee3b6455883a10f5a0aec3548efb05c33b0ca64406f80ae2aac3988825180a00440c280670632216c439817b00de0b8418d805705c50d361ad8bca85c7240c5258aa101523bcc0af939e814738c46c2406f80ce0c6c17c80570e6220946028aab014601bc54f40a3830a00443988825180a217c9e3877b025a1aa43df912b0fb501be51b88dd149621cc43f84111541019e0c2805700221cc44128c051f82396422c80a300de019c55582e31e0a0fa454885b1002e2a941a6861514ae2b5c1bc8ac0869b2b945948a63159e15440af88df12690b8e72c8ab708b20b8c55a421986be0862171c067069a0b8c3988825180a061405180111f822a442d88017154a4f1c5188a2b13da26dc60a841315b62b4456f84331efe1a3c3be8ecb00b21b1439094d3034629ac3d692ed05e6485c21c441380ce104c54f42e38e6220941714439857e4b8a209c7310022015c0c28fc1014601bc555861f0c420d3454885b1154a175c49a83a706c228c451589b7182a25841bc8a5b14a210cc2b485711b62205c2aa83d98672309419b43798022028c3988185126a28dc46e8a3513c628ac60a8a31136e27b41b083a71cb2015c7e08aab152216c400b8aa502be19bc1ec8535051e1d8c5568aa3042a10cc0d185691b62204c3d691350d890d3655380571cb201bc4708aaa80cf01bc05184591cb23f040c2805700220aec63e8f050b0216c4481806716660d3457f406786f20fa442f8a3113da26dc209861519fe019c14a441395fa2bac58f8b231efe10cc34780590d8a068c17943e996a6185459343798fee18543c1406f802211640518731104a061402b8c0507d201bc57f8ad316122bec5488a5302be19a44ee8a2d126a231c4818abc80df0fa4008845901461cc44128fc11cb2061402b8c05087201bc56c8b351a160d349058ac2869b015c0088b2b0146061463e8903163a2cbc2a88de7192e0d32037c731104a30140088057030a3f0472c845901460fa421c806f15ca2c6c54885b114c6019c0af866913be27744db8a2d0ad224d42a88acf18fa2ca2037c731104a30140088057030a3f0472c845901460fa421c82c7082626cc60f89b7182a27745188dd70cd2199c42f886309e6092c037958f152225fc484837880df1cc44128c050022015c0c28fc11cb2116405183e9087226dc518886304960d6c4d98981182a0aec63e82f100de2a444818783096a15442ee84c71bce1d5456d8f8510f912d6ae78ade80df26dc5188c1f13ba2c4444e95b100f201bc58a90130969104e3988825180a004402b81851f82)))) (q (q (ReplayFast.packedGroup 6 0x21447ca8cb727d20d6c1d68b570b7223544a88287124d23569f488d515492d5e69a8c77115e21b41c9910b06ba21fc42982f91f2a214465b8b570b7a08725abcd3518ee22bc436839322160d7443f885305f23e5465b8b5704392d8e32a8ab696af34d4457886d221632dc6fc87a3075a2d2a46dce0516ad0d764578f95196e442c69a8c7710da048c6fc83930f461e3c1d688db06ba4a8c5a54b57955e2aac5538aa308ca0de46b24b4b8afa43c489d8dfc91b7236c7f28bc891b721f433b8e1a86bb21cc4ad86b7009e22bc46383ad16662cd43e38e0506ba2a9246aca4b11aa2a0a1aed3e9103230d41ae88db0bde2aa25a1c9a5156d2cf67b78a92966b224c0a78890966700d429287cf17912cae0a78892934b208c4138f0511022ac43d78fda91b74fa44a288db1e8114565898625164109ee144827b1011132e2d8873708ee2dc429884ac843f208c453919c805b145410f8941134a00b431584ca964f05cc46084028fd71cfc3f54b1f85420eec20043f390160fcc403487590ea294a4f7c31729990b8e1718fcc916322c44f74b1988b62c62111c47b04452c6e00586a729c92c663d68f58962b1d146a94afb8d4236aa44fc89f072e1e9c5f8407380e6003257bc49b264521f6320887c95e714c42924ac7882a104a51cc823114a2142505c6a30f1a3db24cec739147121f632180348fcb0c8c8c5449f893e15d23efc00b0d5a3d7a3bfc5b911763cc23b4c6a30daa1b5c7d789d7082e14ac3b946f581661c247af939d133912ce0058007268e1bd436b44a9a4963c6a215c72b0efe30221e1cff310bd0ca64128ebc864f23242158b84828f1e3c0a38ab485870aec1ab41478f822adc3e087bf0f1e3a443c687670f8a1f0c01a887d0282053c0a387e50fc21f7c3b487ad0ef60e845058ac7078a2b041ab81e7103a0aec16185ed132a0034193885310f2335451e8a2d024e3f9443083f51e024e3403d83c2864f2074193885106520c94066812686530c8c1078017095212cc1c74327864e0ca410780c9024d2b1e0a087e50fc21eb41d083b708062b1c9f48a9f15e61dec57b91bb15252bde17c877b23b22bdc18f91bb15312bde3bd8af70ef646ec5324af7950625ce1b38972958f1eb43bd83a119aa05040a78147024e4dc47f2807f07e9282e0a081470fca1f843d6877b07422cdc50583b708060be45798ac7186e0c5453c8f8f16852b1e563877b28712bce6158a2a94170e841e28add06ae0aec43c8a95297a28f243ec7ad0ef60d6c1d095a11456305443c8ab68fa70aec43e87d30d522f4243ec827057600cc1188ca106a20a2c80a887d05ea0bc46e888211416072412f86af0b4e00947818c7d09c52bbe3b9877909fe138a505c03305763744410859d0392097c3578b95004a138c781487d85763284413804d1d8638223e9c2bb0fa60bbc17890b906a20d5c0a38a0b00691f4e3e9882705762bcc85c823305ea2084357800d27f201341a98aef006a053c43e85f495df209c0188aef07912bce413835106ae2bb40a39015006a2bbe3278fb3109a166a505c827009a0474af281010b4e191493247d385763aec1bd831521720bc41a887d306ae0ed401a804d023a282c08042e985d215e22b7c82708fa2db495342cd93da26dc4a18bf3059a15ba576c35706a2051c1e449a38a16268a575c6151b292b9e2dc92bd0af225c49f540f39db22ada05ec9c3136e02e407980bd28312b7e8af923a958b154484e856922de018c02e90a4958308ccab04abf8be63fcc7314ab99182568a25bc471087e12da256d321095a4ef20e2c6d70daa071462f425f84be0722547cb6d08190a8e39782a295171aa427f924f157d2a1e40e82ee8fa70edc1a846f7a4a60a0ca4945d58b42166c23b85d48beb053c70342a38d42445a03bc2a3057e1414a6a831100ee0b960ed81b50e6a0aa4106407780ee0a8c15f850509fe0c4400686ab048a2a3c03e82ed002e1cd4835407785460afc28284ff06220bc41778077036a0034355842105ca1bdc41042e585460afc2828311208a13fc35582450aea0bc403b82ef036a108496a8017150e11e401a831100ce547c2e942bf86223bdc5f485f485470c4415e82bf0e6a00341518d050fa6111c28290430dfa01f41728ab88fa71cd415f82bd103e003418882a90fa613fc122857d00fa0b9443447d39a0a1cd41518c210552410c40e82bf057a207c006831117d21bf4013807d19f2005c23882450e0633143f08403028205e2151ca8b05ca0af440e807f00fa01dc3548311001a2ae43e980270546085400b8471048a2afe3b387029573141421f8027002e33823e9c81d0d521f4c27f8ee10842091437f801704212a2e3548735151e20743e9927115152a3e9389254951749543df8ee089f71efc3548791101613ec3b84a8581de17aa53fc5f725f929de3c88549100d29ae737820e94c71d2c2e08eac9453171c7c84a27960e17dc5924a218d0a1a0c2a585d09417137c32285e493eb1aa43e488ab105207d48cf85291ca64aac5e949af88ea3b7a4d4c6a9201526264568d6c930f03fc01a497f80fe009a4bec8a90c7a225a3d8c5c500261ec24bdd0b7180e42fa19fc31700261d1c0e1833f2232062c68382bf26d51d5e2f98813145a260c42f87570bb925d640e885484ef21dc13b887a92cf0c74631492d8e8a) (q (ReplayFast.packedGroup 6 0x3e65558379154d024e042809301f21f2c3e4847881f3024c0428739104a2a043e48bd501fe132c07c81870e1103e607c81c6840728ac60a8877156d071e0ed8203038e17b49c78574840703ec4cf40ff81261ce4412885121161fb407f82050dfe12f207fc739010a024c41288510fda12dc3f78bd50e1203fc41081c7001a15d425092ac81ff02140498bd501f3052470e4093810a422c18f8a810e7220943f2809301fe196c01a84790e0a1c0c0ed820308e2003407c849b0c72127a24dc00d009e010455a86f90936202c3bd90430b563a3c8aa833b146e23745b146f9801a465c2bd465b88ea1c1c10285778a8612f223cc479006903fe04980850e72422c18f8a810fca013c01981dd01fe4ae492490130aee3b2414f8bb3078a15d414684a114d515de05186811d0e4c12049c739010a132c049803303ba2e9492444cb95021f9439c804f009618cc7dd4093810a1ce4412908b063e01045408ab50126404c2ba85f1228a519a23cd0130d5a207c07c81c7029e0e4450394610ae9024e17c87050e06076c10180930062061e9ce8574812700d45b68479001a38d45d9877b21e24fa42bd80590cb62a0a044c0a32afe1a02042c04301260c8c50b8093008615dc04287390066077492487070d56267423f40858df2061c04980430e7220940278089008200d4265843927d202143078b6d0c8a1a2c55b8ed9147e28f44a18a2d29964ec2042c04f0112010c0498187099610e4020899d1a360212265c32309951be604983230086132c0278043104a024c46b81870e7202240208439156e267c30786f91db1021655b887f1556021451e8c91154d267e01881c7202637f45b24577830e024c0218825009e022402087ad04b210e45ea857711af16d404c90c88aef2adca698a3d145a532c2bb44cb8b8e422a138c4cb1911024e021882513ce024a0c3c043104a279a049c04f0112010c54e81870e7220940208c31133e4ebc04994ca830f2a7402780890082061c541887f156e2ad455293e915422eb413880651de6196a138ca5f14a2296c52a811304e21a3c3be84330a9e235a0c3c041153a25a4021804f0112061c2e18f9088ab1c14101880e830f542c9d794cb146228ac60a93e70d1e1df4526818729722af20c3c187161e2b5422a8a8c830f30544db854f1286061caa490bd0c36550a526ca53149a29645248a55055e47da4b4c04f156d15de2bb8b09159a25a454d4a9d8872010a540c8251f8529d623d8ebe87af0c8c1eb4a7186ae328411b4a698e7a37a24d2c63d1b5d26168f4915f1a41256ea5a8a669033206454f8c35145d23de45d88ae91b716b441388db064a22ec42a48db8e96209c61848d59eae17e45cf890e91631204290867e915f21448428854913b193c3e68dae90db03b41ac46e98f9a48ba237c00b0012209c2d8846f0b2e16740a686e8908f0e8470043e595c62b4c1f28ad88e0343440fa814f118e14921d6c1d714d10d762328dc31a490106a5b8c8300821cc455783ad06ba01043a58a67153e2a0c3808f8a872715841c947a5a43e2a2234ccf190bb90d7634c835d0aa22aa21aecaa50d3234143d286fb0b8222bc413845910aa0d743078c75017615e23d2c0410e921cc434c8f430f47164c55346fb9e862a9a1d6c3ad15590d761d68aad0df6256c020874b19060d7237dc3ad155a2a9c0208731155e320c02086990e962a845418a67153e2aa42ab870086bb0d7454f469980821cc4457955500850e4e5568a8314ce2a94525884915450d765508a8314ce3c5c55b421d93c62272041c031005e1f72020c21d115e32dc02088531a6a31dc436839310a2020c2e4832481071a64457804110a2214c10e8d3518ee21b41c98cb722161e3c3bd83ad01060c942e385b50d6e0d7454e8b3f169a2b3c5728af91a322a021aed3e9075a22bc4638b33166a1f1c46d4083915e01044298851043a34d463b886d072632dc04185b50649020e37d88af008221b465b821d1a6a1e3c1d6869910e6214463b811f0726442c3d1877b0f4a171ca7993e9108e020c1ae892715122aec536898515a1020e04180b8908f2cf4347800515910d764e38a3d06ba2a943908c548f4b22bc020885310da32dc10e8d3518ee0e4c19246fb90e622bc69a8c7710da0e4c885887e8d3308744578cb70082214c69a8c7710da0e4c6e0885086bb29d46488a70850f29ec53686fb14e1010610e8d3518ee22bc43681231bf20e4c65b910b0f1e1dec1d68823104a209c43f80412aaa15e42de85b90afa1e8455b84231bca2692020d3e9104a3814411887f104e010455380b91286206447b8a3f186a2ec470b8ab7134a103c3d08aa3155a1b0473d947c843b34d43c788af221608744118cb727d20eb43d2886d1bf20a1c4128e05104e010405c8943147e31dc1c9887f06ba22c45a1435d9a6a1e3c457910b043a208c65b93e9075a1e944368df9050e20947028827008202e440c8c3518ee0e4c1ad88d4850f20942bc85bd0afa211c2e0801721e2002c694421d915e34d44368df9196e442c3d183ad043a1a645a5421d915e442c65b8d3518ee21b41c98f9510a60be41ae887f050e08721c8cf1d2025020e04185eb0bce14a427286ab1bf90a1e14388af10a2442c2d685b901720e4431c80430c6a19dc5ea8ce700690a1e69a8c77115e21b41c9910b0f1e) (ReplayFast.packedGroup 6 0x61c07c85f303a206346c9409395422ab41488a4b1de60be436283191506024c5518713155e2b3c03a8aab1552057c2f98e6308ba28c451a84911222278c05a86690116183c63a80f881270a4455686c506322a0c5508ef3254616f455b8b73145630540498be5190a50cc307910701f1024e779831915062a845b98a3711ba28ac60a848906de292c55888bb10822aac75a80931e8e397c553860f1ae202a2049c3a9075607a45588aad10622abc393809313fe2aa483d88ef098e2f32362c32514ce1c540378aae85233bcc2e08aad15621a3c148932915422f1c36582f906460c6c5338a8306de2dcc0d78a3113da25543628d8105b11b2e994874923163f6455786cb0e2a299a5e3c74926522a849518ab7178e22ec5558bd118ba3f6440e86cb154e299c8d28a8323063f6c51e8f4697a30c8c18d8bd0978f17041cc88591706299c18d8aaf0e2a2f1a148caad1de62a8c148832106460c6c5508a6715061c848d2429195462ab4558868f1de6462c557871305222a845f788a311762adc55587af04f22a9c20e8bd897df2ac4556868f1546462c557871305222a842e08ef307322f6686e8bd194ce2f1e8d28a82852322f48d78a6b05222adc5558aa7178b1ebc13c46ef8e92152c2e1881110b248a41f446eb87563a2213ac6ef04ea1baa5e0d14910c51fc645184b1113a1fc25d9c023176315248114bafa54e10544584bab80aa1a02025c74b039e10740254ba788ca353c26189fd13f60eac316c999148218b43ed4ba592aa270c16888171a492e8e41385a71bb52e7e41188bd096221f416a403d807a07aa5cacfcb0cd92e4e46082a90a9648c25c5d3cf0f9e152c3a8880896d715145b54b838b8232125bec8a916f3387c43e889096ef03ec5ba470d8a5a1c325b8cbd5173a1c1a5b7c5570be652bc2c14b6b915652923eec8091d461f725b2c04115692d8e6038d4c800717dc0014097905a4c842cb8099012e2a3a279c47b08fa20b42794b578b8a43ca317c62f22e52d364608be907fa0fec0b882a7004d2d2e43e8896968722ac3e383b91d152cf641487c70e5238e4455866504f646d228cccaf0f72146259ac9a905823cf2586c7350552449440588c1244918ae31583ab10f52c260b988c112cd2be61b790a2930b01944c24aeb8d2e2772572cec727dd2b3e2dc8f90959b16f46f94ac98c42348a138c73704e12af62e38cd6957722fc86d47b38f6626c254ec73d17f52a6e35293ee951b17cc540c6111b4643324d8c4650aae264c4e0858717fe023c4d84a6b8b72435c9948f3700320b6a022c9c313f2160c2c48c93008a415a526ca3129d2186c51f8d31142623ba385c61b146228fc746862d142609dc5c340818b4e209c020841d0e16279c3a581c71862020250bc60f18e90f4e2e08856859f1d3470d4115822a0f4c167928094270eac71b4003983e000c84e49d990fa2252193c9d90d821afc0d48326933f1aac35693f89137226c013499da3763fc4a62499582d61a12470c0772059226e7a594f481d703ac9bf448b891615a2435c89b11e10d76346835c87470c1c1d1451d90d61472280d3290a01196e42d865a91ab018c46a479990b6532a365c2590d950df63e2837c80d31a5403440718fa201c213fc27f0f311d8e07b8bee820310e43b140f18fa235a2006c0f1001903ae075800c81ef03dc006405380a60032026c04d001900de01b800c80130024080409f8012027a003c00702010276003809c9197294c52b90a314c1221e4438ad690cf17bc7ae4479862211e2426ca8d161a213452a4123973232fa08dc12302362b02426c06515bd1fc64118d0c8fdf219c01a47e594762a823ebc8a510463d4444987d710f91f7eae392be8dff189455346f9a6262c0a32dc65b285d1b1e1d083fc8cb745743928ad28b571dec270876b17320d641ab83a11d6d133e2a78c6482334b4c975411182220464334441180ee055a16dc827064205cc26782db082115be2f98aea899700bc57644b79aae0b62256c5df0bba04242038b7c8763186c30090b31366307c4db8c1513ba28c443d82770766218c49283b0894320948b64097812e404a24fcca305a1044e089836f1d39126e465856f277611ec2564479871a0fe2221c14f0d8d0a3e2f784330e42284a109c5750af24c1c2248b54840f1d2c04285b911762164042832306320222102c74b063e435c45e82a90b7a298c01993a68407023c5c341cf904e169c38541cd9cbe353c307845b254d01d621c807481ff207c6ea901280eb20944f380850fca024c2de80170b72169c39c8825008203fc3ef8203109a073400b820f053e1f7c1528237002e083c15281cf004e01d43828f5f0e122f1c5ea4075a02644ec03a41cf802e083c14f81cf09fe49c474385ea839f1fd4147804f039e207c3558aed040a1eb438392b7100d08160e388e0839f1c147af87f10886073a0e6c207132a0734012824c84071ce4412818681ff024c04287e503a216e42de85a70082013c07f818d838e2ad455b88711562292c5558a83155a2a8c5538aa101f21a3c3db87b502be2dcc1b78a31146a28dc72d89551386278c46e83ab24f2058c1d9866907ba41ec479860711c623340d8823f056206320e3ca4b15060bf45504187842608443ef82a5039903fe020804f0b72169c55a887115062a8407c820316e5))) (q (q (ReplayFast.packedGroup 6 0x292c0348e5905f21cc4020803900ce2a7c43985ad0b721adc2e185c7114a208c0278aa515462a0c09e8849155900e60348067007216b42dc85c30b8e2294250808d2b8e0c94350872b0f8e42647ac81ff273a341a046c6a10e56208c1dd8c53031901a62d68aa700ce2a7c43985ad0b721adc2e185c7114a05640348993138227dc020941d0c1e208c0278aa515462aa45258aaf08ca189c3118587011a07dc533871b001e12542128f490de107de0f48b150e8a31440e3813c80d305642d68067153e00e443985b90d6e170c2e38aa51546292c557806915621e34351937d10fa3342034c04f1552286403493e9113e2ad20accaad0b5a16e42e1804f00822abc0ac8c1f15462a945548ab5086629fa0acc04110e61adc02789c1283a183c6688ab115461c4c5548aa502b22ad2033c03907820efc01a88a5104621f45dd40398072019a0efca9516422c0c4b58a5c83ab52d454141a994ca29cc537896b148d069e37a818d006600bc0ef8ce306e210547d0418d9eee1bd20c3cb23160a297c54b8a7b060225aa0acc5f7012504be2fb8ac4812710cc3be92fd184e3b2a034c5f7183e28b450c82b5158a0da43c2886480cf1f5c558806900ce2aba034c0930b5a16e42e185c7114a197c03440ad94ae019457e40698d2a010454f88730d6e208c0278069025e02b417c884f027b2ad45258aa9154a299c4b58e26825f4fa415c8a66815b1b7c4118945129a507430788970f5a214c387874b293229b2034c0411046013c0568041156a2a8c5258aa9154a1c6c2fb8069183e4bf42198e2910a502b634a8a9f10e61adc02782f9015a0c549f4892713662a9455a8a83127a42ac55440ad956a2a841b08aa314962aa4552871b001e01a42fb88d5183e28b450c92fd10ca0adc15a85e8812716b45534039914a12c401c4067914a4a5401cc87d1ea100b61488ef3155a2ac40168039159e16e455790d7002a299c38a8093156e1ebc0338aa30a961734820845b084637ea049c5b921ae299c5678aaf25422e7c04990ba80cf292c01c85b921ae299c0078acf155e1c5445e83cd0f5e019c553882717462154541857505f206bca6d842313d227cc6478a03126e30d40ea823d03f6288c11f826d053224ec4a44067959e2abc3d791ff08461a0201cc8bd14962aac01c88250e62314c1948acd188a3eac53382f915462a0c55380f9001e1c840d794db13d227c44f98c151226278c49b8c3503ee07ec5118267153e2d0c55b818519220ecc4814039917a2abc01c87130e2a2a8c53385bd0c1100e65578aab117a1a3c01c8a670e96435c18f82051f5616f47b087ad154e2a8c13c8ab680732abc55580391546019c4e080ad025e2ada056c8bd009e208c55490cd154e169c3f88ba310aa024e54f93e915060be44b9406795562abc01c80ad154500e695185bd21022adc18a8a83025e27aca6d402d955a2ac4347829114963bcc550809300720be4033832514ce00b4555815f00de2abc0ac8aa3254616f455b813d025d0566555800f015a243c4ee80b5011604bc55b804f155217cc5468669142e2a9a097ca3d13ee07347a38aa6815b2aac34789eb145a069c35f8d4110be398c55380f9084e181c55489cb009e156c69d8ab6805b299c00a802c80d3003c0c3402d959e2abc2dc88bb05f22a843478a4b10b600b43a48aa3001e04bc0c681a7121e27dc51e81cd156e013c3f88c3d0c7a2aa454f95a501fa022c9538baf22ba120499a857b146657bc2188059141223b409480ad00d205620d3c9eb09d21afa0c6caa103aa0a4c0fc813d126104be0078aaf0cbe2a843478aa7025e2adc0278aa9027a061e4fb87b2827b27ac802412f88ca130c1d48ba6805b2b3c55785b911761a3c7d58de9154e2adc3d79211243204bc4fb89fb13d6281452091530d7e1d7c11e8e5f2182069c137802c825f1ebc6a78d8b08b61734551406780720be40498aa10522292c5588aad0ac23bcc0f4874b06322a0c0338aab11762b3c10385b90efe3eac5578aa91bd21ebc1648a3d11d1019e1b7868f02be54e45b98a31146628dc4f689552052282446e86bf24f206a475a829707ba251c4a482691272231419384071a0204f201cc09315422ab4558868f0522292c77980390e96019c55780d11556061c2d385bd025e2a9a0c3c8571bd220744138ab7154e3d1c51e8a2d23062dcc54140d1917616e442c40679de60a44556809300721d2c550885b104a2b3c7e08e5900ce286c03a8aab0b4e2adc541801715523c140c3836f0be607440c68bca80732a845258a3b14ce469401c8067150500e65578ab101a22a8c0078aa1234a2a0c22e8aa7104e169c42a88a311762adc555926b02be2a7c15d9183121e264c4fb8a3d016a02dc29b8d451a9e1bac01c948a88bb2abc5518ab10d1e11940978aab117616e485d8975156e460c6ec412f95462abc5508ab102be2a345548bc512d103465508749254616f450d8ab710ae216455791a5103a209c45d87af15062a9c55580d11a99024e5568093025e299c39087151546286c557412f81261c3c5508aad15623bcc22e92a30b7a286c0978ab710b22abc55388bb0f5e2aac07c92191a9a364c54f8a3d0be628b45548b730426359c541445d81261c3c5588aad0522216c55180170e263f6c8808aaf10ae228c45d806700ea169c55b8aab1552) (ReplayFast.packedGroup 6 0x28b442d82c7065e0f94569804312a60d9c15788bb065228a417c8d1f149d14065ee800b158d0eb61b382af05a62fdc1638a23188e51f21c5c8bf065109ce1398aa885fb0fd46cf4273954a28b41b390a281cb258c51682af16e60e9c690877b298a4db410b82fd0d6a3bcc306832701ca2c0c021868d0c2e2bf2072c2af145a34845b9877b12c60e9ca62821705fa1ad4779860d12a628549b6810d09f2280443982c7065e09cc2eb80e50276197c1d640e5874e258c5168b7305fa1ad47798273055e1b0c307936d01be34844da85eb0bae1deca628217064e043427c8a01079a254c1b382c7065e1d2c1c580811f9a291446e85010b721704292936902521a344e388e300920392280c8570af20be473a438b8e96183c35a83a7079a0d9c15782c71036209c3b98dcd1f9a1eb494389f9148a18e446e838b0af2287402c85010c450e2e19785bd0b8226f455391e126d109ce1578a2d1a422dcc3bd8963074e531410b82fd0d6a3bcc193936d079a254c1b3838b04e6206c3b987770f86105c2ba857d0b820164311cbad05a50e2e35a8953055e0b1c19788cf0c46385a139c32f0e96020413988bb181d09ce3a58a2d1a4221cc42d8f0504e60bf45168d2112c60e9c9b6810d16e613e4a6282af1402254c1b386bf05f22fdc7f088e303020e2a35fcfcd148a23741e682c7065e0f4c32a460d879a254c5168367055e158484d8feb2146183402183278d520c9a306c953145a0d9c42d88cf163a096446542fd945a34844b183a726da04345b984f90ef60abc500895306ce216c17e8bf705a623ac0d18a0d0f161d4c7798e390c1a15842b180431e761be2306ca2d16e60abc4b183a71402348427c936d021a254c17e88eb141a1e2c5fb94c50eb224ac0c081b303d2007c4ea8603945a34844b183a726da04345b984f9055e00144e3865f0bb6183217ed1f1145a34845b9877b0d7e0bf4157895306ce0cbc3a58a4b04b22a945568aab0b823f7455486030af11afe17e885b0ac247c452582590ec11a4e86b874b063e0aa42e085bd10d1189e6438d4c8c471a3430bc5db138d182639a91248c07016416b81a303de1b7435194608bd31ae47fb45d59b7e53da210c42126fd17369d083630bd5170e41685d48ab71a8c2ad81ee8b333c6c29285e48b1f185c43345878d260ad4493441f883e218c5a94583824a2a14270937e8ab706dc0e094c3004d14f62e4810e8a23144443b4537a53a1eec1d491428a271e1c89e85128a5f170c46f452d8e86131e3c684c68a57334c91d44c78d461b5c26386d48a231bfc55444e9a1ca00cc20b44c793ae112c22082ca821f356c2118667021e3f5a25bc743188503ae04d80ea88c706bc17d836f1a42469424f8a310f120acc1588955096e4422174c46321ed0a6617487d284cf44bc021417f84ce1e1c3c488e711d6252c14c836f201e05fc46644c3a19a000c4e040bb9f4e383405d85988963040402140b582be0c1c05a43e9a36600446ee832484eb11944ab895313f609d44d8436d8e3631e449042cb8ee61ddc29584e2819f3a5c01a40c98e9222ec2a583e9019200942828b9a81930fa406482cb0b861d2445d88590a96103c33f80cf02d205bc77f85cd006a10541b68ca708ad0fa645d854b0b861d2442c82cb2082033c34440c98596170c3a488bb10b2152c1f4857b019241021f4c8bb0e923eac56782cb0b8621642a583e90b9a032495a4497806600bc32e43e9a06e00cc29792cc8597152c45d87490b8600542e684bf082a2ecc1658457159e3eac1f442cb91761d242e18a9d059639da24ac8bf18a11246019802f0a4a163a240c6031fad11764128deb088621aa1f3c52d1bd50f7618a8f60879717dc4c590be877f284c6039166872f16e4833437595ae17cc571423f847e39041d08cad26bd0dc62d68827242a167431f95ee86d31cac482435597c21332193c7bf0ee50b26039937e852f0dd44919026852720a44568d6d13b109be74380b084d30824179425580d6000472b423fa9d6390426c87910bd635fc6ac4209a37e43da103c2070f4e01fc1cb857d0da6111c98142078412081c437823d8d4e2a6a104c57d040f113ca7841f98c223bbc85a41f7905636bc44983bf1c21063643e87ee82b3446c3e9413d84aa0d52033c5fd11cd00e6033803910462a72033c0670072229451c813d1ea20a2c3e687e9041200d209ec0670f9e21f2034c28b2769019e452882300d2019a046d5ef0901019e09e8067114a208c01c8855063228e438783cb155a299c0208ab5011a2a940168aad114a00e40338041156a013c55383cb149604f4551882310aa0c64533800f0df628e43878b79153e197c5f18aaf11221a34232860f1aca160c6e282b7056a27044e289eb132e350469f8497119214444d5853c811b2a9c5258aa3009e2aa421985f71ab6024c4dc8ab1132e2f8c8638aae80d318f4448406780d22abc09e803914721c3c0468aad009e056402080670fae2a8c5548ab5156221c40168e0b1549056601c8a390e962ab409e88a5104600e442a82f9011a01a45bc832502b2013c41188a516f22aa401c88550aa2155c553863d187636dcad280bb196215ec55241598d1a010440c8ab4827b00e43a48a38811b208c4528b7927d101a601c8f9080cf0eec1de803510fa00e42a283e71bbd00e603480570b8e)) (q (ReplayFast.packedGroup 6 0x247447f81df060a271c3ac8337067a04d401d830101d1090e1ba8f2c80d7254c157836705ae28b44318117237637bc056837512c6090c500833d026a00ec03585f7068203a448d895d07b62d441d3825287b7254c1578367145a218c4b18a0100d618041d08def1a5e0d2e163834b1e1901ae4a982af06ce0b5c4b18a2d2376090c19e803b140204d41d08863022e37bc16381df1a5e0c14786806b11f6245c0748c1106972aac5508b092811094e796830e807f254c157836705ae28b44318117237637bc1ba89630ac600fc129824314020cf409a85db01d2246c47e834a84a700fc2b1811709f2234447f834a80b7254c157836705ae28b443181171bde0dd402d8563007e094c1a5c06b060a2aca129ca2d06ce218c8dd84f9015a258c15788fb11fe245c468901d0486280459f833d075e176c074405b92a60abc1b382d7145a218c08b91bb09f237bc1ba89c704a60c1402d8b3b093254c2129c2af145a46ec779875312a60d9c16b825315590c06851806a84a728b41b38863022e46ec27c8963055e407480d88d111d6247447f894104aa08842fb8252852f1a8c0f74253945a45c41b388632376258c157856300be271c0748135298a4db4129840883e328b41b388630bfa46ec27c8963055e110c0f84241848253120f8c3ad138d038645691df01c1060e45688290fa20932070c8ad049a27945c440ad8602013c4a98a2d06ce0abc8dd88630ef613e40c180ad0ea61e1477981df07ca2fdc16983650696007c507829707b60abc0708afd0ac6017c0f889c687b71e1427c83db01c2158c57e4297860228b48dd877b030602b43a98ef303be0a5c1f2c8a9058e0be478682a90e822dac40487cf006a0ef48614297945a46ec2b0878506ce218c27c865f12a62fdc1b2813b0696038627c896306ce0abc0708443138d060e0ef841f07ca28b41b38863237613e44b18953055e0bfc69789c705a60d9414b8fe10306239c828869b0eb20cf401d88cc883f0dd420f8ae081c31a743c280e087cb28b41b38863060222a4027896310b60abc1f2888715ae155c2ed8ad5067218f42d18c3d07421b8c341897d0a8a04fc61643e5945a0d9c43191bb09f20c0432f804f06ea258c4a982af07ca289c17f8d2f05a60d9412485630a610f9618088a90ac20f9431e85a3187a1a0c09f9243208d0f96180865f009e0dd41f28a2d06ce218c8dd84f912c6254c17f8d2f06ca0924298c13b0886239a1f2cb250aae2c5a149caaf0d1a2c420e5c8a9112e072c917424d91264a5c44841df86ea2aca056c24d15620c04454804f10e60dd44c1896312a60d9c15782c70f820f9426085e9052631ac3cb8b4b0a62183c32093cf05420be420b867117160b4c2ba831d0d6e02b40ef89c70bba1a342fb8b008bd30e841dd94c510fa085c88888908a631f044548797169619ec58f424d860222a4163824d0a622ac22bfc6a3171d093618088a9049a0ef41dd803510fa072e5b585450395100620a8532849b0c04454824d2152225c3e68035080222cc36b4401915205aca14424d860222a4439895306ce0abc31e864110fa1f3c9e782a10ce219e4200880905f21c3c16980590bd21b6c2bf868b049917a6027837512c60d9c157841707ca4f22298c6a30f821dcc4eb85018e824492250c529082e1b6a226c74105521b747518811089e11342a640e192c63e243ac80e08887176c2ae8181248d0c06180835e883f2d7441b43e58eea1dc410b881b1b0e0cda070c0e106790e2e411803915b61f043ff838a86eb0dd40728a2d23763bcc4b1803d0ef60bf21d6c249259617a21c5c38b11210bf6411803911464a8c66887c111260e840a794c5042e1dd46df85291f4e2cca01ec37d007a28b41b382fd1652428c58542fd86fa28b442d803905f90e2e44983a1029e531429282170a521dd2072c0e506fb013c1bac03d156d03960728aa883e72db422140e586ce00f407281f300720c0618085f315550c065168d9e849b1adc4e341f3945a307c42d8b29083e16e42d685c7161617dc44740e5807a254c516836710b60abc072873d1e62215c17c91bb10c62fdc169877b0346016436b86a10af2010c45d83f481cb45e401ec0e5154207cc01e88bb0b72254c1b382af21ae29ac4ad82d300b2028a0f9caab007a03944b18a2d06ce216c1578e8d2376218c3bd84f906021ad412681a3049226ec50588eb125600140f4869303660dd40c081f3260d09361808a2d06ce46ec3bd803d12a60abc6f782d700b2136c163857d0af2113c2e081c70e7a22f412682a900090c065568a2d06ce30445548a2d23763bcc1b3877b007a254c157832f1afe0c0416b80590afa38342bc80550b7a114c2f8837d27aa008c01285990bd63c6c2989175046a36fa180c03d01ca068c0d7827395421a4c5334253805203a201eca2d007a094c84d8aaa84a700f41f2827300862094516836710b60cbc8dd877b04a61ad442186a90f7e22f43988b350ee5094e516836723761dec021895316021cac35086d7034637bc17c88bd094100f61f282730086209416388bf071600f45808abb18a61cac3508c4d034d00f61c583e504e6010c4a982c70d6a1cc4129803d14a60eb41808a6e87170f94139804312a60e2c1b382af05f20c7c1908bf705a60eb40d1806514b61cac3508d07157614021f2c27301ca) (ReplayFast.packedGroup 6 0xb6e0dd8aa30e92209c4128043154a2aa42fb80b9103645844138aa710462adc55486251fb6206c8778e5f0f5a2ac4768878d08461dc46ad84c10d31023e0dd8aa30e92209c4118ab7104a010c5538aa90c4a2a942fb881d1036023c550920b153e0b6c55687eb0cc61b9c0648a4b15562bac6b942db9fb61a340478aa1104e208c55b8825008606ec5518aa5155217dc05c8aa702b628f4915860b15560c64064415b999618942fb90ef10f6397c13b862b11a6269c0ad8cc91fae12044e08227885a120a0adc68d0c4a17dc37284670a2613341e185dd0f12253c51a8f84811f06ec5518749104e208c55b882500862a9c5548625154a17dc05c8fdb079a4ca4297831514962aac6658227155a1a34915860b079621ec13b89dd011e056c334896f193228c44844227917a1d2418a8823156e207440d87eb1cc245845f4802710f64f1409086c68377209c5538823156e20940218aa90c4a2a942fb80b91fb611946b19471037612044e089c3085e28b44c18a3f0bbe0424312886310be397c91f41bb88ca3322058caa70a2235341a28aaa809b299c4138aa71fb6216c3d68823156e209426d8aa30e36013455580f91a9a09e451f881313862002026c81d103616e4340857912e2113c058804d16aa089c0dd8eeb246d052630e865d0d05036e2e380191176209c02080390f5a020c0b4845d01b62114341882f0b8e006416d8169156e20743078639029e05340a480d5016221fc4408a3f12aa27e45538aa3089a1e343b4444d9c2e478455640db82d222ec2e380db089a216222ec1691176171c18d953f01b611363f4814d0d0d112e32d885e88872d6441d441f901a451c1554409808650fc34085b91766114a1fac8f106b20fbe0a48af2851f2aa45568aab14ce0a3c55140f3982a03ca1f3c6ab0d5a026a1f2c8ab163d0f6e87b83da875b22ac44e83ac87b7560c17841178b7e045c9aa42e987b602544198d430e1e1c6455682e9155d0f6e04a8a66822f43dc03e8116875f05cc5ab43ada15200d2174c6a105d21fac7308da486cb2e8485143438e76025e23b85b3012d0d064498daf26fa384219ec82b0f823ecc6fb433990560dec15d82d506863842106c7c31df507c636c86dd103e1a9c3528ca700e60bd2062c1c306220aa43a09119042a083419b930b03e24f0400b80c511f10cde188874103860aa410a911917d20e343cf8bdf0dba1a94976844b2b06005a198c35b03e10c3e45d86a30f1a3b444038545082e1dc2180c5f31cc6218c2ee85df049613b4085905085af177c198887a855f505c9bf4297968a1be4a90425b846608ac07b80ed09ae009a12ac3f501723d02129c51118fa534a121c24306463962124c6d9082a2f72121c7390d521f441248ab5009e2aa4129803921f220942558243009e1bec07c8aa1155617cc0af866913ba28b44c185dd0982398c3bd80f084a700e439c87d121f21aa4412870308b612ac1218249009e293c52a8a5914ae2984308843916de2922124c8250e060f9c22e42439c22392a120c829031908863a6854b1c3621f43c187cd2a4906364548b7d1c3e1f340c641e78552079a0f8c74703860bbc40f8ceb21ed079e18e91d683bf0d4c0d9c00d004d06063a08c9a82773eb43ca86d51f5e13f4a784117887e15ea086d40529a103a6351825a815b43dc15f40678d5241ba01fd0a70cd100a636b81b703822b9a002d427194d00060568ab7000200a4516836700ce218c4a982c71e1e001412181f0800328b41b3837500ce218c4a981e900022d741b24001945a46ec1b3886309f200fc1248963055e23441d6891d000100a6516837500ce46ec1b3886309f200fc1248963055e2b841d394c526da060408688eb11a2238c50689d301d2271c2ed8c9f005207a430140e984921ae43ac878a80cf00fc51691bb06ce218c27c824903be019c07488d112be23fc1ba80a5079a254c1578f2d075a0c3c16989c70ac6554a074c37512c6254c1b3885b055e0b1c19781050c0e04341b28b3106720be4460817307425712033c3cd12c6254c5168367055e218c0338607021a0d9419c83a10695019e51691bb06ce218c27c803f0492258c15788d1123a045c00281e9075a00064e38067005200040c08337067a0ebc0744029807e28b48dd824906ce218c27c88eb1282239c49488d1123a258c15781b31a72088402480e9005204d41204117807e28b48dd836710c613e412488e303be258c15782c70cbe23040b98243075a045c4e38f0d12ce0e84a62936d0302176c64f813a83bf094c0ef800503d2079c0338d2d14ad079e129837503be00141548a2d06ce218c8dd877b007e068c9ef82550dba0c0416b8297089a3f44223844f0dae38e400b86a7041e085498383ef03ce505c14093a884ab077c516836704a6218c12a82d7060318046968a5885af34b45294255945a46ec779875303be0d9c43184f9007e09244b18953055e1584a0482d306ca234447588ff128234b412a42978f1a0a5a129c3751566254c516836710c6090ca0481f186ca045e157803f145a0d9c43191bb09f20eb44e382490cbe254c16985630276019e01f8a2d237609241b3886309f207c4033406b81a6035c2e2801880b705cc2a28ea3101e3a947f2403f92a60abc1b382d71bde258c51691bb10c613e408b805b0d6a00fc03588d120a2))))) (q (q (q (ReplayFast.packedGroup 6 0x13542708027046e049483640cf99f6048c3b140b1888e048c983408f800a03ec04784471732048c9a9902e811f001467d80fb011240bc40f82bb245a1d14a1e86db04c204f2044c0fb071101367868ab2805306f480c401f93c6043a002cb65104e2a9c7ed808f000a2aac07c8029009a2aa437d85f3003e130420b85dd139e270c8668aa30b7a15d200fc0051556013455485f3104e1bec0148fdb003e2ab4346808f005a208c55b80f9154e206c0448a9f016208ac11880350252033c77280270f5a139c6a68bcb147e28f44a18a2d1306398c2ef8789008e042c96d40cf8052023c00f802d01122a7c0588231006a08cc11580051556013455485f3103a03b4067886306b60d4c37b8aa106de2a0c03f90de819f0014555804d155217cc41386fb10462adc0478aa71fb620745188a2b138630544c090cd20f22a8c09285bd0af102c640e881b0eee1de4748814710da4a1a044c0051556013455485f3003e023c0168823156e209c07c8825103a206c9058aa10162075c04485d91d221dda058c20521ae0c7c15487c50b7a298a044c823156e207440d81d72172176418a8ee505de1eb41a6404d805200144138599011e007c026802d250e20743b6939701124d3c54f4089811e007c068802d009a1db42708827154e2ab43d68fdb000a2aac4118ab71a9a28fc4fc91e1154653e452189e3147a28b43e2868d01f2209440e881b0002247c6ae8a8327de01fc1338027149606e40d081d103ca1bcc0f4846904e6057c77a8b94809b022400f808f005a208c002882510361dcc3b884d909c2013401382290456034454f8ab727de53d454181d706ea08144bb8654809b023c00f802d103602243b884e10ee600a47ed8aad0d1a208c55b8005104e2a9c08280b1153e01343c3878911c6033c0be81911a7a034403f8a8327d2075c4a181e91b9a09ca068c57d0af216f42f840cf804208d4a0b8ec90bcd02c640e881b10ba08cc14e93eb055d0226014801f011e00b44118ab7000a209c07c877b1d2216643b3804d153e03d42d5404d90462adc002882701f2023c412881d241a2a8410285d903ad00a6047801f005a206c3e18029216256dc1cd84df0f2217ac2f28b5501ea20142be8ee30b7a002c8784029811e007c01687c30a123f6c556868d10462adc0028aab104e03e4553881b15521bec2f980291dca1dc4082877b10be47d45158c151302324413b85df066a011c09a8f14805300145558aa90be6209c37d808f003e00b43e18509155a208c55b80f9154e207440d84c109ba134c2ee83c31306253c3c38a3d146a324443183a129de0d6c54f87fd041a077a00fc827000a03e4555808f10462adc5538fdb1036136c551801f15621e3401490b10f862aa437d877122ee17cc260919b138100a600f8ab10f1a3b4404784db15461cf40028aab104e2a9c7ed8823156e207440d8f9d009a00a433181bb01d201fc2ec8b9b107e15e2026caa913a245dc3d68b628053023c00f8ab11da2111c227878d1416208c0028827103a206c2cc802903ae275c54f877320b24a1c9499397009900a640e855b038206dc14e85e3004e4fac9bf401f800a2aac4138aa7011e136c5518fdb08ca208c55b80f9103a206c34a87af1e8e09e451f8a3d14861c6c4e189f9145a28144f18a67219a058c37983b30cc62aa4541837d1d1a2394475801f1282269c13687651a6613042848598800b023c4118ab7104e2a9c7ed881d0b7222ec06880290162136c653878d000a2a8c558808908ca15e434a8aa90df604940908625248a1a246b284970a8a033c9f440b18052034445d808f0b72208c413881d005a3a443c985750af201ec0928121248a1a2420785450fc643c4812865d1b7e002c24b8e97046900a645d8827104a00a41a286ee8053036c0688a831176023c4138aa71fb6208c55b881b1546119405886d50dae00a4211844f088e275c533871b021a2ac43d78d8b13ee27f40728999153e3df440d86d5089e111c08686d7117616e44118827104a2074041817f257a15e498f8121029105fe4118825103a097412b863706a20ed43ee410d90360b2c3b99287021a3d2c25440b19546036c45d808f103600b40bf80b114ee0b0401340b19fb62ab4389808f005a209c553846501a22a0c4118ab70f5a4a1c64a89f713f6000452080b1153d05fe2dc8823104e207440d8023004215d42bc84530be2049408e8121001635fc5b3925b06a605240a7868281b70344541865f011e209c5538fdb10462adc387874b0e7a1d245d58aad005a2a8c55486fb00c2036ca1382da81b7209406d928680c31894232868d14ce06bc4ad8a4b001e09d41b6835d1aca15640308431084e0acc4f4892f139605fc0fd40d1811e16e44118ab7104e2a9c7ed881b073a06ec556802d0d1a3a44068870f0e922eac5518aa90df618946e387ad05b74bfc34040d1811e16e41ce881b037600b47488aad117650fc525865f10462adc4138aa71fb6209406888df06322a843778bb10d8a299c55180270a6e119416087ad250e325409489fd13f618b20ddc73d194e0712047c82710462adc412804303762a8c5538aa90c4a2a942fb80b91fb6023c54182db155a1a3466583cb155648ac7fc887b04ee056c4b7862f1b3624921e5caa500862aa445d83451496019456f877b0ddd0d1612c93290191) (q (ReplayFast.packedGroup 6 0x28ac02c89811b12049a015c567100d007e1138aab04aa017c3a48ab70ac2010c55486150c0200ac1578a83003e087476c887710f650cc15d87ad07423b443c686a301d238fc77c8231055508763008a3d1486278c550866902be000a00fc5610e922adc0218aa90c2a0b6c521801f04390b6e0028ed91b7250ca015c749156e15840218aa90c2a180400285c900562a9c00f8306844f2aac12a805f0e922adc2b08043155218542d88227048e0b6c54882fd060f131ca1942fd8c0228f451682dda9522a0a16dc2271aea0be442d85b1048e2aac55b856100be010c554861504aa1804002832514962a843ea8d730576276c60a8cbf286509c660a898120f1089e555825500be089c1388aab04aa017c11385b1000a376c3f28ab70ac2010c554861510b618045258aa10faa057c6b98d9113ba0d6c51687d3011d09c655592a91bc5089e3a4932915222abc55686011506299c550871508c502e61b78aa080bf017c954822700be1cdc12a8aab156e1584300800502024ca40eb8a9f18fa02e4138812d0597023c15ec437146109c622d847508e209c43bd8ef321a626a43df81e10d52065c5774271a3122132113c05f0e6e09545558ab70ac2180400286a1048e040495480f9040a2a7c63e80b922c221dc3d680c18e061c1424e8f1e80bf1cdc12a8aab156e1584300800500be1a8408080c101f22a9c1a4854f0d2e31f48b089c1155221dc73382dc81831a8439b8005096e11dc74284130e121f84259405f8e6e09542b0805f018209c202fc73709122aac07c86df156e1584300800502022a9c55683490a9e31f4554822705ba116c0968ef3011e2afc5418adf1462017c810840a84ab0bf415e8aab156e15841658c7d1552185416d82c70e9e216c30082a9117a4ca46c687ad10ee28fc4db825485fb0b6c0028cd9055d0af655582db0b62435c20e82bc85970b6c1658aab156e158454f803d147a0bf418386151552010c03a86a904e10c1e2d88ab721ae3b6217ecaab05b6426c51889b70ac200f44ee89c1058e1d3c30080f928223d0429e8aa685b7158416d804302022a0a16dc00513ce2a0c5558ab715520014165874f0ac2040460e85b115422abc2a88aad154e48ac0ad42cb95562adc2b08601000a51444f382af05960b6c554861514962a0c0af83190662364216dc04300222a0a165c00513ce2a8215ecaa1058e19ca157c2c71bc62aaa14ec04f0a5909160028243048909d600288bd1ecd09ce45d90ce844f27044e18c1f147e356c113856a803f28fc00f8a4284db03dc1a94269947a260c51f89b70bf215ac08485de84cf18ac13b8b6884c331fc3cd425d93be276c4e18c151d062c648774247800a11ca122c04f0d521f44382870308ea11c457782298502091a0bdc0390f8e392c06a817a842f228c39887c7190a085c5e4889d0ca216345b842179146313a108c02f0782281a106c2bd22c9081645e800518a2075a0fdc1d703d300144f3413d800a04f205ac00f06ee07a405a413d912a22441e087cd027907ce44a86e9112105161de814483df372c41684770c922a3a0f4c90711e5079623a857683bf39ac5a5411d862a229c01c800518820b5419c83ef043d002617d81af144624548d289510dc21dec4b082fc800f0aec17882ef21720b0c26595e5023a001c004958283a3256430f86210c0a181c5c341bb86de186c5d2870a803f26dc4e1801e836f1d2c0db41b9917616e4002874b10a106de002832307a5058e1b7815f1b22181c3028a31145628d44aa89c3182a278c807816304ee1bac8439274834307d40f990d082d30e3c5cc40d5806600bc29240b782d2488c06a40b582be0c1c05a92c5016d067e18f892c819b101c2758355019905fe0a7921282fb578c589417b91462f240bd85232599052615d8bd72236437a0a3d06d0cb102ce0198821237202ca0a1c325189104f60028525006a4eac7a841218d56091203ec07d062e070c134410f800a16e454e410d8d461dc2072c07f17d5034603f823d2ba6009a066c4eb0875032e35286a72b05022601780fb0112002c06580cd05760e2450340cd8196022400580fb019a17342ba40cda92a03342e08f1b019602240188dff0afa03440109194819b03344f040dba7c220da067c81d103e11c476f40cd81f6179c06583b716ee022400580fb02863c6c2e684d50afa15d4068929322c600841279195019a0fe2065c08909c23c6a047cef310bd022607d85e701122e640a7814d01b63c6a044cb9901f652540a783590ec6067c0448005104102265cc8031292a053c78d84e5004603ec1ac87630322067c0cb8217260e1924027857d0aea208404487ad019647142df847f105e023c38340cb96ee01f49a84089809e03ec983857d1e3613040a7860f0112033c0658b7700fa4d32065c04f01f64c1c2ba857d0c923c6c260860f0112471406685bf019620bc072808f0421039602680cf17b620d2067cb5116923ed46148876811f1cd4791408981f600c4044808f1732033c1ac881b0bce3c6c0a680db09ca1d8c27f819103dd036e07d8353205e13643648583004d023e047878d1afd023e22386a50016023c04480fb005e281c15d80db01a2179a06dd3df24590346005802f046e3c6c2be906d09aa0e1c0929293073d023e07d802f000a33ec04785e71e36053c058857d019e) (ReplayFast.packedGroup 6 0x93c929811d083d00de001801d0572228c00285810fe2116402f87ff19a21f047d98e11112609f414180370851017e00e80030572001c027805f00cb3814779828e80bf000c00e82b91146116400291c30fca1fc454f804f15522aac300883110b62a8452580fd02be4a7c4238d90806f1dec3f28a9f0006013c5548aab0c02216c5508a6714962a8c07e872502be4a7c6c88a31146e0e94309891111ba02d200eca83006e000c02f819f003a405c4ad804f15521fc454f896b1495017e00e8003013e00dc00e8003155645042da8a68806f00dc00e80070006013c554855115561804032805f013f1fc470a40659146013c55480050d1638143ff8cd10f82183c70881f70682224c141944b0ef61de443284c11fe5017e00188a3009e2aa42a88aab0c0206244a1892712ca28c44d98d210fe22a7c1b388650ef63bcc02f8c590715017e77987ff149e3fa45684037803a001c001804f155215445558601152a2a4c45187f117ca4fa43d2401d954e00740038aae803b2aac00e80a50006013c55484c31772000a00eca831496001c07c8003009e2aa42a88aab0c0200140328f75136626dc5fa8cc7130228c455785dd0bbe348426080df1542229c00e895b12d62a7c10f83b905aa1eb406a8af302522a9c66486191c66299c2338f49006e2ab438a9184806f001467d804f15521544664941d08b60a745038763088205a200ec003009e2aa45258aab1eea18044db8a311a422a840cf8aad0006013c5548a4b15563dd430089b714623484550831f114e15440038aaf000a1a340c48e15055207cc10f83b91cf22bca003c003009e2aa42b0800700de017c398806f013e00dc00385610006013c5548551003a091472c8b4305f22a7c9f481870352030452d8a490d1e24fa060c96b15050076398801d000e000c2b088f4813f0044350872b006e00740018561000a027c4538c0908561f1c060409f806e001c00183251cb100de00385610006013c5548037033e004402fcaa11506261452540378872000c12180070ac2013c554855115561804165401d842e000a003c00311460f5c7b480030e6237a419485b5064205ea001c5611556000c5548c7d153e010c55b8601000a04040eb89e706925134a258e3b01f228c4515918f083a25544b081c70a3a2a0a001c01d1486278c51f89b7147a15440038aab0c0215a439e8601156e28b442f86150aa2260c2ee84ed10c6092c2ef810b0ef61ad421188e3060226ec36a89170eae06543528943006e0ccc0738155000500765558ab70c2a1544003860100be00742b484231da250ca00ecaab003a001c02f8ab70c2a15442b08601000a1cac35088770f5a3d64382845b0492063c04f877b1b660da204fcab70c2a09dc43b887b0aa218047318abf231228c451585171302177c09a809f16d100ee01d810901cd027e3d686df156e18542a88561000a2a8c5538a750ad2482401b842502021d6c464901f1505017e55b86150aa218044d989b7130228c442f88630057092c2ef810b0bba13b443d887704ee04d428b8b86800f00745558ab70c0200ac55485510c2a001c5518aad155e027c34690c50e2626cc4db8dd71ba61e1c3c48c1513022e1443d82770bbe04d45b44007955600ac5548007003a180402f8a31136e027e5518c591559017e45e8731000a217c047877b03d21efc4d4880704f648940f081970ee900ae2b08c7d153e001c25881fa800f00745518aad1556180455b801d00be2aa40158a3513c628ac4b08a31136e158463e887f153e001c2198f8d29a641d42b48571102e1554550836107b1017e0038ab70c02154430a8aad154631644d98c1f136e26044ee8a310bbe19a442f88630256092c13b90fe800f180451e8a2d0056001c554402b8ac2218c0218c7d0202512a003c5610c022adc51e8a2d011e1d4c431885f0496260c51f89b70aa218542ee85df09da042c8288c5915a20dbc9058a89153e04042b08601156e28f451686150bae218c1ad8a4313c628fc4db8c5915a22bc41b78d7324562a245288ae9083a001a00fca3d145a218c51f832f066654847e792ce803b2aac55b86010ac2017c0218aa90c2a089c00f802b003a3b5c9058ad515ba48ac56d401d803e2aac02f8ab70ac2010c55486150aa212243008a9f013e28c45158a35182a26044f1887710f609dc55685dd0bbe2abc28b81350d1a2da44a18919008e039c00e810704c219aa04fc02b00be15840218aa9214603a404f40078636001a074c00501722a0c18d8c5c813f158402f804315522aac55b90a306b6007c300808f00561854157821d150621ec64082bb07420f541a9822b2bca437a015c01f0ac2017c02182270ca62aac12a8749156e2aa430a8601000a0f3460288bd2652075c54f802b10ee21ec3d683a11b1a0a9c15080e910be428c3bd835b100e027c2a3854307ee25b401a40e98ac2154415e409f90be023c3bd8e5d100e151c2a18027006a03b40a88353013e014a015c6150aa2180451f8a3d04d226dc516856b155a217c8518b7f01d1007e1138aab00be1d2455b856100862aa430a85510c02001400f83cd048e301445e820504ea2a7c0158a3f147a09a44db8a2d25fa15ac42f90a309ee03a69408065000500ae30a85510c0221dc43d87ad0742363415382a107ee0fb473487eb004e00ac3bd8e6315be))) (q (ReplayFast.packedGroup 6 0xf44288065012614d404f880d05560084811403d8006001c00e8057117600145de8abd0ac2010c554805d0ef6007c2a885f7005600f435780a5010a00cc3e280b51012138ca76402b803e158400e800300ae010c554800511762af45de800700561ac4779805c8057007c345801d000a376c2b0800300ae010c55485f7062a00e42a8860b147a22ec40f8bbd156e287c02c8adf0ef6018c02f8a3103920d9200fc561003a000c02b8043155217dc2a8800511762af45de800710b600e455b801f188a0c546ed906900ba1dec7798063139e28c451f90a306b6017c60d805900561cb40e489b305de3aec1568a9f124e0b5c312829280bf00941538b4d00be0e846dd937a805757941ad88bb00722adc560954f153e05c416b84030c1e200c831401f803e00ac052c0030072007402b85ad0ac2010c55485f70aa2001445d8abd177a001c55b885b007a01743bd8085016a029405cca9f15421bfc90540b5804a0d3a052c2bb0aa200145de8561156e446c57690b904562ff4155805910121cb43d689b3182a094a015c01f000e007400188bb000a2ef402b87a1157a00ac29a85490a8a00d40948065014a27b405a80b902b238145568d27154502e60018561003a015c0218aa9117600ac2a4801f0a8a00d409480050a6a019405289ed016a48ec51589b7157a2ef40038a9f154615445568a4b14ce2abc2c389cd025d02d600e8003000a22ec55e8bbd1de6056477980a5000a000c00e88bb157a015c05c8a2b016902e64db856100862aa42a88007153e2a8c55685870f1204bc52540b5803a000c02b856100862aa400288bb157a2ef442d90a306b61f4c07e40a5803a000c02b80390ac2010c55485f7000a22ec55e8bbd10b62adc5188a3f2476428c047835b04961f4c54f887f052e4b3ca69836b18da1e1c3dd8b8680cb00740018057007215840218aa9000a22ec55e8bbd000e2adc02e806300ca28fc13b82530f761452015c01f013e00740018057117600142b08043155217dc2a88abd177a001c046803d00ba1dec015409f803a000c02b803911760014428856100862adc3d687e9011a094c0318a3e811b023431f8687027e2052046ccef0069007e00e80031176001402b856100862aa42fb8039156e00bc00f87ad250e023c5158c1510ee43bc3078aa70b5a30c43f4867e803f158400e800300ae010c554800511762af45de8007003e0c546ed82a100be20343bd805c80bf19f42a48bb4803f00bc019801d0006015c00288bb157a001c02f85ad003e183c90a808d0b35007e0018039003a2adc002801f194a3b6200fc56100862aa42fb8551003a001451e89830bbe329400f8a9e80bf017c049c007000a000c00e88bb157a158402b80430072125c1328aa9177a01740328085211d01960018039003a015c00388bb000a2ef43d0856100862aa42fb8ab700c628c451f90a304a6092c556878700ca10cc97e89b9132e2a8424983730c56146c5c34085800600e400e8057000e22ec0028bbd0f4215840218aa9156e213c0318a31147e428c1ad8aad0aa20194a9791a880cb15445788ad102b62ba2031caa90bee154400382ea80bf158400e800300ae010c55485f70aa2001445d8abd177a001c01e805d0ef61314404405d8bee15442b0923b15be28c44f689b70ad22ab443a842d086a10cc02e806314da272c578403d8f423bcc5518aad185e024c5a0402b8ee64874406401d8006001400e88bf00be00ac00e8007000607ac01e8aa90aa20e4a01ec00700561584001801d03d622fc002804318fa3e443988329153e16b417c803d00ca3bcc19d406594622554517403d8d521efc4d4812d05823cf49038bd2803b001c2b08003000a00f445d8065115e16b400e8aa900861aa439883290f7e04b419284550cee456495b4065800622ec541802b000e15842e38a290732010c3d08aaf155a2aa434685510bee02e44318aa3146210cc166403d9506000c01e85c700563bcc00388bb14520e643d08aad15424694533403d805615840018005007a00745548043010a0c9439888bb10a500f646d8002806f001447b402b8006001401585ad153900ae01b8aa90bee15440038561000600e455b8065007a2a9c312941d1382270c5168983147e428c015885e80cb000c00284950326007202fc5c71e7d00de00180070ac2010c01b872b000a30c401ec6a10e5600140d340378006001424a856118fa2a7c021800700722adc45d8329007a1eb401b8e3c807b1a84395800513423d640ff8248806f28f401e8a82803b2a0c52585f715422be45188395154d001e001800504e5000e00e80070006001445182b9006e3fa43a48be5002a0f7403282bb027a387c02f8e97029e446c1c0889307ea151c5cd87c1046e14140058edb0971019600e8003114600dc5f280f90e920f74163800715562a7c0328cd10f82228c00288c716562cca032cab1155e2a9c1f58aa080bf00144518e1f027a1d245998af30a864b3201bc003114600742b08005006e017c534873d137d017e0038003003a0ae40278065006e03e4001801d0572228c003804f155618042b0800510b633443e08893029e2ccc294805f0ef61e4c7488791013e3b1c771814900b202f4667409f903e1ac4357825f00e60f7c0a495c680bf33442918529000a228c3e0889305721dc43ba92890d62) (q (ReplayFast.packedGroup 6 0x277c4ee89c3145a507463882dc803f00144f38041156a197c02e8009000a007c07c85a7011a00ac7118594811b017432f801f01f2169c02ac74b1bd10086004800500a9007e00f8021154d01566388a83007b027c015402180ba00245258aa102be010455a8d9106de073c541401f8012292c550815f00822ad455785810df63644334804f01fa0dbc4ed8ab71506305411f9474801300240108a83003e22f45504021a1ba017200fc0210e96008439e91f114ce0b1c010870f001201742e08005155a01040d78ab5234a1dec3c4878710e2228c45d87310e922adc5558aaf003e2a8a010c05d0b82001401e8856801301742e0800510a207b45b2805d0b820014428873d014a2abc0108aab00ba170400288510e1e335c5418d9714ce3cdc5508aad0522015455b804f001233445548a9f0c1e0234553846516dd0156556805d0b820014428870f19ae2a0c79b8aa11b2e299c8d287870f121dec0528489052206bc55780211556215417c8873003f06ec0eb8aa7153e374400f8aa900aa02c45c094f6803f1c3c2f9801e814b2e0c02e402180ba17040028cd715063cdc55088510e62008202ecaa500062d9201ec0050b82214401e88bb0b8255dc2bc857500822ad402e8971194e113c44d405d809e0c8c18d8aad0522029402e93a4807b010455a8003154a06dc53385c1155200148d883d310a237a455082f9063622ec55b8a83155602a42f982dd146228ac4aa8c15130202d401e81af155900f60d281a300822ad45508a0b156250cc3508e3917be1dec082836f241a2f2c3da803c816b0dbc24f891505b2205c15885df0bba2f2c0848517007902965518041156a000c55285c123622a8400283d306362a0c1b7885111762aac6f48ab705f206dc53381af0e4206143c48787014a2aa405485f305ba127c5188a2b102e0ac415989552212260425682d8814b010455a8003154a17046f48ab7000a0f4c17c91b115420c6c541836f10a22a8c0db8a670e4206bc0c287870f121dec35a802d11762aac0528aaf0376075c5538a9f11ae374494380b117021752058c231045654f2052c9a904520c9a04fc00325462a9204ecaaf018a1932049c6a919490236415889d1c4102162a28549118254ec5f48c37028205c45ce820a81073a4494388071ff6129c01384d30a6501960e191170db243dc220801720d5018e06592ec804300845b2405f903a093202ec08900f63a44a7c952d250e009ca9194f480af01e40658bde80a30c74753404387f21fec1fe403d9a4228ac4c0887b075609dc1b7826711e624642ae85df007606b415980e6805700ac0018aa5008600f42c980f8807b00ac01e8a9f00062a841b78aa5058e00145558a4b02be36442f985790aea2aa474380b11b9d010e0158ab71542010c07c803d153e0dbc163885b0af215d421f8b9904de0e845558a4b1ee62a9a021c85b00562adc550836f058e02040288ab710b600143a7808108de2e6402183a126ae0f1c02b82131ae2183c72d877b1de607047e840578cb214fc2cd405188de2e6400284db1ba2010c9e09357078e00d4943829f046201443a7800524f609ac107880b094a12bc9fd857a80a34edc650814700a2166a021c26f0af100f655b832f06ea28f476c402b954200865578043019200742dc80051176215416380370176008200fc36f1a422a8c5568a67035e007a010c01d007a0b1c2dc803700ae2aa400288bb10aa0be4021802b01921e8401c8ab706de2ab45338aa3154e1bec3469211234a14dc0d786251ba61e1c00f8d210bfa238c4778021075628fc08989ed20420acc34888c480af16e400288bb10a22eaca138e90808706e400e403d803a16e400290d5007a00e455b802b1de62dcc5158c15146227e44f6801d01921e840218d7d14f60734143404396720734740403d80563bcc5b98a31166e00f453c902b01921e8201ec01d0b720b1c12c80368057043c00e40218c5618a4477401f85f61a345188a2b13da25544fc8c150d220b4428c862b0dd900760018aa4801b066c06140078d5a1aacac18538800700742b0800300722adc002805700862aa42a885f7003e2a748e1873d0b5a001c8b082530f5a0c3ca1986252bc61452003c01d000622ec00f873d000a214c2b080071636470c54e8abd177a015c01c881f0d461a94010802b007a0174006865726fd0036af2800d194e02d42518bfc80bb00d41e48be70f5200346538ea2807b00bc04192cd0a924c9488d8aed01ee07c4128921a8057000c01c801d00ae001400f8a9d0b5a470c2b08043155217dc05c8ab68043007c351881f000600e400e8057000a2a742d688bb0e7a15840038b1b2386010c55485f7157a2adc0459315014200bc0a58a07153e21fc550897b02fa513a00fc0050006007445d8abd00ae001c00f803d0b5a00ac010809d006218fc8ab9214805716742cd863b22ad008600e800300ae00e445d803d0b5a00ac00f881f0ac2010c5548005157a001c55b901500420174019802f22ae498caf7859705ea1acc307835b214628ac60a80f310f608c4a8b405d8b5a22ec046854500b9008645d85ad000a2af480a8057177a078c42a8c31103e00e417390b903920d5c0108257078a408c3f48545051a01768ab803506e2026a01ec007000a000c00e88bb157a00ac2b0805700862aa45de805d0ef6) (ReplayFast.packedGroup 6 0x3e00480031566003c00d8aa30ba6007c351802b9aaa2ab200fca67003a007c5564021a13e20ac44c8773068e1dcc3b8946b033a44e422380530b41007e415804f0f821d04053878d0682111c4e888ab0246193c3ef401d80063554559401b80362abc0048a67003e1d3400e401f80062acc351864c803b292c0018ab31a5a35245418b611559006e525800914ce000c55988290fa21aa400d873b0e061c1423881db1a5a2a0c87b82e08037003c52580030ba632340018ab311560c2c41b400f8012299c0018ab30b6e2a8c00d8717155e1cd4454800e803716dc0018ab300124e0c00b8aa31496299c0018ab303062abc0708717103a31ec41c8a8305f23bdc3e082a9010a2e32004c0031566002455686a30f1a327422f8aa2802320a4332400f8d5220a40d040098006350c55940059f4a000e0048a4b003e299c0018aaf00ba0044556868d0e2a006c55b804f00722aa45558041156a17cc00285a70b7a2a9c07c86fb15461194866835d001e35944e089c503a600b44f58983132e1d4c6a085dd0bbe34fc23084cd008e3c92002c041156a004400d8ab70072013c0018aaf155a1a3402e8005003a229c4cd92a3005a0cf4551919f154e03e437d93e92515007600d8ab7009e2aa401c8aab00822ad42f9801100062abc00f805d0012292c0028aa1013e057c55188a3005a2a04457885519a22a9c14c860f01fa364200dcb65002201740018009000a00b400d85b9117621548678021006e007405182df08110076002801b00062abc00888bb219e0024525805d004200742c98aa7003e299c5568aa10a6e484455486fb0bf617f466583bf170d0086002801b00062abc00888bb219e2a8c02e85b90cbe00b4556801f14ce1c540048397150640945548593154e1bec030401d800a006c0018aaf0022216c45d90cf154601742dc885505f200b45568873003e299c38a868d0012292c5508037242200743578ca5153e21fc905944f01fa24d45e087b9146228dc09889ed11ba35041d1401d8036000c008800900ba16e401b80051176433c2048aa9003a183c31288b125e9007600f8a6700062abc0088aad154214dc00d800900ba16e401b80051176433c55188550cbe00b438a868d1496374c9058a9f05322a9c37d8465077e15644c887da8037004402e8003155e00b4556801f14ce002452580051556006c55185bd0e92178442b8aa10fca0c949088537003a2a7c15d8ec3000a2b942bc401d83a24e4200dcaab002201740018aaf155a007c5338009149612243d1800f0e2a1a34232837904f215646e987bb13d224344c889cd1a7e3cac0228423147e34c464888ef215a04e400d80ae802301740018aaf003e299c0048a4b00222adc26d8aa30e360074553846500422aac07c855913223cac2118ed120ee2ac2010c10f00b9007602e80030012136c2c9401180ba00449518aa28023010455a80391556013c55485f30d6a01742b08003155e007c53380091496003c38d873d11463eac55386fb01f2119486689c1138a260c4cb85dd08c23cac066871b08ca43344e08a2d0d2a37143aa8e6280070074008801f001200140208731156a000c03781431549007645e801100821cc455a8fab003900460108009154e2aac07c802b005e007c00280410e622ad40378003154a012c55b81d7153e022455486fb0be600f41f486a109b6004412e86f50f5a19a478f81e1031e2f2c0a9857317be0d6c0768126807b010455a85f3003e01bc0258ab700062a9401581290dbe00b43a9803d241228ac16e404b8056007c0048005114639643e3903f064900ae00f8009000a01043988bd5156a000c5528acf002200b435489a9025a08a4037803d064a312450d80f9154e2a8c0068303005500f60028731135208a409686a91bba17842d3800d17a500460208ab500062a94398801f0012001400883e90d42136c7ac86650b4e3c7c059939c8057010400f8a67001207545418ab500062a945678aab14962a841928b731cb2058c55b401f8012292c002801f00562aac01e80f9154e010421c89e7156a2a0c550800306de057c5528d910be62aa4027804b01122f5402a807509b63d645cb8ecd0e1a143c23f40558e72001425586a9025a4ee420a850e80972adc5508a9f10fe3dc201ec01f007a085c55b403d90e600ac555801f0e7200245258005008210e44f38ab515062a84001836f02be2a942d38081007a1a8424d8aa901524b0a01ec041156a000c552802b003e012c033802c8057007c010cb6500062b3c552401f80ba007c0dc8aaa803f00144f3805d0012001400f8c710b7a2a0c020803d1569007e0208021154e2abc55184650012005c525865f01f22a8400f805d000a2ad42f986050c0e2aa40278ab70e9600ac18c818b155a00b434687131d8e374c13c90330f76068c52689ed13861b042c48789040500ae5518aaf156a013c55b800914962a840af8a83038e0dbc7b9887f00562ab402a897914621c2c8c38b7280ab001467d89551386507440b82d105a6068c02c8a0b1ade15f2015c36f1ee60eac1d4868d0e26374c5b48a4d170a06c4806402180ba002425d80210b25007e02e800900822ad40f4801f0b4e023454180550055023600f81cf00b9008602e85a700422ad200fc009149607a4550815f003e010455a865f00ba001407c8aa70cd2)))) (q (q (ReplayFast.packedGroup 6 0x505c55440ef81de2aa207ac0f5155103ee07d8aa88213135455441078c922aa2080c639155103f631a8aa881ef18cc55440f389be2aa2078c645155103b62688aa881d3138455440e789b22aa200fc311003d00ce01984b481c3216c4214071a1ee01c2016c74d0059036e0f78f0a80b7230402d40d5905a088a066c7410c95032e17f834a81931ccc196406d8e7601b2063c311090d012e189804a81871ccc0f240c18d42104205fc6a3027502f63e489ae81731d1c9cd40b386221bf2022c317008900463e38010816320b453a40af800a2ada053c6a102ad029620a8af681431794554409f8bda2aa204ec80b100e0a840064093956a2f0c42f4083813a4d32038c02700e62fac92a81c88007000c9f0404d80060132037c0030b85017e0018a2080bb000c600404f8006172a012c00315c1008600185ce801b000c461400b8006174a004c0030ba100160028009045a02ea004c0210f82013c41480090102434c0058bb7258e02cc02e400b80421f0400480810d52434c0788829001600347f380b28017008400490d30f82020407886a91052002c1e695b9009e26bc3998edf00e211c45df924f173202d417087f4801b00343814009804203c43e086a90ee620a402780091e7a0a040cb8025249e43d409640098006008407886a9105256e4004800b000a013c67690e1213226a420d85270e1e11fc4198b4f16762b2c7808a7d126a28c44aa8a15153243dc84f402180160f34004804f0f26017c037882900421fcc54589a91e7a2f4a037c003000a08b45594065a2ba398c561405d8d52017202fc0bb000a08b405d800b10520f34001809301b5017604f8cdb0069002e001800b1565008641480a480172a84002822d00de22ac00487c110521c7c4fa903f0a49002605d800511520024627822c8013002c0048241155d002600587c111520024ae38aaf009e1aa40fa814f10fa2e7414190e11972106c577400b80062acc0028c0d0f8200144548009001600844d286df0a962a8441d8443001e008e3a680130b8a44b2010c0031e6a2aca007c003254a2aca005c00300121f0445489a5000a00c432085452b4a224440e867f0d0a002c00781750ba24904011857d24ba17c4200400f8f8222a43208891103a206c00495a502de02fc0638ee71d223b9405884dd26fd002e01885c5014205d4a6e924102364dfc26e846d0a65002645487c1049a00241de888d245e002c2a2867f1572020a005c003001e0024029922f0a8a1f04454824d111a00143a8800b100d003e004922f0a8a1f04454824d111a0aa45b5800b95723a42004c003000a22a445c87c1049a206c02f8053134a1e5c5a5867b0c82190c15083e507fe002c3bc87711dca08bc3bd8aaf071a438c08f800f00420cac110855f001215e2010c3af256a157a007c00305f2013c2be800f06560ebc3d08839162e2bd45a78b07144e47ec59d400f91520c7411080a1090a1082005c8a90f822d2c3cb867b07ca0be4320800500a6013c00787910ed62abc27194890016078c11080bb1dda20e2007c2f9054222a4404870f107202ea002c7c1009e1a8c3c680b90ee20014454800f0a0200843cb8b4b0a52190c9e7841700aa2892010c7c1000a22a4007824d0f1a22340e5400f800a22a435187c10f1a1dc405c804f2602151420b800f139200d41e095bc801f000c00287c10f1a02e43518771009e02bc05e870f0e822acc5ad8838800b001406080b904621f043c686a30ee2003c1e0803509ba147c98088852771003e00180050182003c05c87c10f1a0204351877100ba008406180a70db61cfc3a08019287a31a4173838305da418403285ca8187001406080b90f821e3404086a30ee2017405d804f082e13f429492bf07e234aa060c0b90f821e3404086a30ee2017402783b9115614046208797287a1282002c6a30f821e343b8804f017202f43878004817b1e3435186d709d2029a010c7c10d4620ac05c80bd113200841a3909e804320ac3e080bd113227243c686a30ee202e487286d70db6240439f8021058902f63c687c10d4620ac1a080bb0ee2013c708864f04fe105c05e873f014d02f69128d47101502ee0018ab281731e342bf40b5973209b2059d0f521c102c63b9805d0ee102be45481df031902a62df8fc8800f207c00340a5991a1c02051c1910b15027e354823121a62a2c65c408d8c52099a044c2a504c5019677d82bb1c7e1e34032877100ba31a2040c6b1234d01ee35681d880eb0584337406f905622ac0378e110f9e43ea037c8ab105643f41d64065a236113c36d82ed0af90186154818080bb08c4115825b006a134c82a81b280ab23042a28549006a2fa485483bb054250aa029c829115a26244f2824d0fb200d2025c1730b7640046cc8be92a56045c00c404785522c9a022c1c300c60cfa020c3170e8e19d201ec31100c900e63bd8ca71cc60cec03d816d1d422aa201bc6a111c201f4952402d85521efc27d82bf019e02b200fc2a907f630dc892814117a9006e0018d9d1565003e00193508013000c559800914ce003c2dd85bf0b522aac55180f900362ad44508aa11aaa33a4556807d1505006e02786fb154e2a8c3a98aa900062acc00d89df1386432c400845b10521cd4096401b8be63ea4333801b1462270c865848d1065006e2f98e6310c6092c0888d5520a1) (q (ReplayFast.packedGroup 6 0xa04bc0bb000602a40658d2b0d461e3c71780bf012e3b12054c0a90175032e001878f01262e4400140a99a5602a411640b58f1e32aa054c0030f1e1efc3548ba9012f039ca78408d8bfe13d2001c003017500962f78615187e02343158919004a277433483d1106d00962a88c1f004901062a88c3f0bde35aa001caa1012e000c41b934d00822abc6ce8aa2812f000c695879d014e05da043d0f72b060bca001c0bb00062ada012c9830ad600ec7fe4003845a2a845568097015200940018d55269a04a455140038dbe00ac6b08d55106e20cc9a682f900060bfc5588aa728221a3c1c2887f153e3b644448a3f148626dc4e1894313c63ca415b82b502ba102c04386bd0f021aec47391510ad9021e2b287b50f6e021c564813304323f2a012c0250459025e0158aa4804b02d441b8025001e1cd404b9446816b028407c40a981422aaa052cb110e222c4a050c0bb116a000204ec0f70141024e0738113009b013407d9286805702ec015800081171c4459f408182260d8c0884075987e42dc587402b817600ac41b406d82124fba030c10326fd00ae007912f040e00aa012c11916b60092000c001106d016e073877680a30824178404d81ea0134773810e809b03a4357877080931ab46de401d88fa007201cd0d30d5202043b880f301d2039ca838035252602d200ec52309e1006e3b887fd01ce009a000c003079a013417c80bb15062844182801d05521d040008ab706be00144558ab1028a006c3bd879d194e1e7c0bc810507420ee41dd8a9f006a14243e6880f0a6a00e402d8aaa80732ad42f98e63146a267444589e30436038c03a401b91560aa48928ea318590006026801d0e82000c154806d00c2197c01c80010f5a202c0248aaf0d42006c7ce404980c2197c0368039009a00743a08003055200043d6880b244a1ebc0868ab0803700e4026801d0e82000c15480010f5a202c29085230a8200c4030865f00da489429a8aa3017602a455a8a1115060be435080cb0e0e2a9c57d8e39019a108c100816d076244cc55285730142034c8e7808b0285000601c806d154602ec03080a9156a013400e874100060aa45418a1105f2006c02483a110f228f4521800113c6367454f8aaf2a0e0edc5ea880b161a14d429191cf0141006e05d8a110006059c0a9803900da2a8c030865f015221cc00e804d0036014401a874117aa029404e8f330a99006e01c80610cbe013400e874100060aa400d8aaf0f92032c4058aa701f214d4313401b80da006c55140498cbe02ec55a874105522a0c1fc809301f2012402880cb8d42336a049c35b0cbe02ec43b8bcb147a2f0c0008d9d153e2abc79992928093197c05d860f01f2185402480519b3a2aba024c7410d4220b48828035013205442cd85a101f603bc2d4847b261e009c228883c8073018405d80a9156a013400e874100da2a8c50880030ef6329c0b68039145630546ce8aaf0d42024c5538cdb105a441401a8099009221e42b783a1024604e2024c01d017602a455a806d154601840018a111b3a2abc350804d0e82024c5538cdb0f1a2ac4653816d020a1dec15482f900a20fe41d095070091024e00180bb142200740548061007228ac60a8ca702da013415482f91a9a32440288da680731dec32f8ab50072024a024c7b70f6a2a0c9f48a9f06760d9c499899d111628ac72d875d026e249c5b480490cc1014617c8003009a02ec508806d003a1d0443980a900c2197c653879f0f5a01443c68ab10f5e2abc35087b70f6a05b4082877b156a2a0c18283cd06b60f8c092811f06fe218454f8a31145628d44e18c1513c620cc83a816111e6241c0658cdb105a045c76684f3006a035c2c68150819701b455180bb00c2197c5418305154e03e4336848d03550146154817900a24e9c1bf823880c302ec0548ab5009a007400182a91506284417c8aab019605cc4608b2700c20e8494993e9153e000451e887b10f2183c3d686831ed614042d7877b0f1a504419d899d156228c43ae89428237009c07a811080572a8c01580ba8173039c05040a99a0a000a00ecaad00da0074551406d8176284408d804d00262a0c00182f905521d340f38215031e052405c8ca70da605b4054804300a24f043fc8c2300d902a605d8a11023601340a480a915060be400180b90f3a1dec0498a311386329c0b68aa5024a3a7c73685b301164d9c55380f90b0902e605480b902aa1d340f38013055208540c78aab0a02202c45b85350a86151c55a876100da009c9e0816d07f204941bf8e9f153e16cc07c8fde8293000c02680bb1422055417c874d00260aa4556814922f505560f3874d05520a242a987c900d90526009874d11b2150c0368aaf1a9202ea0a3c16717a9046e05d8a11009a000c08d94df0f6205fc0f341439b3642d20a0c55721de09dc31791151f7a263209ec8cd135904ee0878110827303bc0a8413582d62f52030c8c100c104c62ee8fd30cd104be4168d10814b1cbc35087cb03ba0a7c383880b014a1b52095c6a5088e1b52020c00300820462051c2c31942028a094c733012d048e08380f100690246286855708d6263c48580911c66177a08ec2850475046e5088b09009904665ac80ba800f1a84003401f8e6a007a01bc72f006d045e76681188207175c08141138bd62aa2088c5e71551043e6ac8aa88217) (ReplayFast.packedGroup 6 0x5ac0049000802b00cc06681110f0600541ad87ad17aa2184016805e808f02fc46082a90e6a02540258b09008e2fa42a4850317aa053c02e4021808200cc0109446807b335408d8832805b334c4744021817e0104019802b106e0be424482e9156e02a4555802d004200f43df806c807b20dc55580a9154a18045568ef3011e28c451a89b713c62a7c5588a4b0d1e00f48fb8aa680db02fc154873509f62fa4036807108e204b43838201150d01c605f82a90e6a13ec5f486a901aa00cc0388edf13521294100880b05ee01cc7484071817e2fa40388a8680db02fc154873509f62fa43548033261203bc67c80c31e7a00d40138165186e01b4238877308ae1fe425f406d897a1fe41934051859202fa016c0bf01aa0aa4019873500ee00b4779805117d20afc05680ff003e207423880cf087e1fb438484b9023a0804044897f05ed014605f85470892202c3d6856f00d900ae05f88370056010417c808b0e524464028408b817e20dc015806f861a019e174806197b620ca015c0bf008220dc17c87350552022c01588c10b3e005c04280ef101e3f8c4ca8bd4805701040198aad00564e4a018c7c90a82202a015c0bf011602a40208033155a2adc1548735105a11dc033802b1de62a94018881f21ee44146448cdb081a1eb42fa806100de04fc23c88f9018e0d6c21e80e1024228cc260810914122f3c2b78b2e80c3183c0798122806302fc41b8aa508ee02a401982f901aa0aa439a882d00c200c4072814b013604fc1f384791806031c89092fb04025032018c0bf055200c405e927f24c64bb492a820101910186037860f00ce11dc39a8ef300c203940838adf01e601643d683911c0503965ea898680c3019c77980310f92150c07880b110162b7c06d805900c1022e0458040813320b404c84f32b0e2f5475f40d585ca02fa045c033010302fc04a9446808302fc41b82f9007e2d6c007887f156e02a4020808b01aa08b43a08cbb0386018c8168b5f17be2ac402b82f7021a1dec08f835b055a396c040803b0c4a3cec58940d5817e50fc007408b817e20dc0548ab7001e2d6c17c80f91db220cc51e870f145a032c045844b0386018c34f40cb817e20dc0078b5b00fa03068979446808302fc41b80a9001e2d6c17c80410b5e08b43a081c300c640b402b82f717be1dec1ad816f0232396a020c22d017e20dc055800f16b60be43a08cbb0386018c5af805717be0bdc2118aab023e02040208aa4815720dc07b800e811702ac5188a2b13863054045931d01822cb45818b13079e2b72060c7110dca1062055c1030e22041204bc0bf17d254eca95823905164882041c0c5061100fe05f8837007e0c34174807f81ce20ca01fc03f010602fa01fc0bf018a0ba4184403d902e0adc15a95791e5215a4055842d027a00fa017c0bf0e5e00f2008c0bf0e520044019802f167a2c6c0de8199194e1e7c072402f817e00cc39486a1105222ac01740518d42014202ac3a11e41014606a812e806702fc39486a1014e00f40e1833713de329a017c01103c200bc01980551105002e05f8f3317d21ca4089802700fe083406086a1012e15f40288579088e0c4c87b810b00164dfc2c8812e80a7014c0654125817e01dc069411ba65a1c74a5640eb817e3a4441687bf0d521cd48828cdb009202c4770803500e603aa07ac5f701e90466307924480e306fc0384113817e1a847304101817e152c2e28045062e004c67c84bf0a0a035a05bc0bf0a961ccc2e2831700261ec490b80c308e20404ac180b682032f54957803480bf23040b5810100bd044605f8783026a54aa00ac0bf002a01dc5c9406580ca398c56c410f817e44647318c110ef60d6c09583da816b22a42a585c5059e02d2086d2f9017d034617480be812f02fc04b810d194e043c2be823d01a1043e05f844f088e1b449ad40d1817e1b6c2be80d127de152408486ce812f02fc0b8838d00fe049c2be820d012d043605f8ca7038a04ac40f86a7047a4fc42be86cd17d901b6283806d0af9039e0738af10e4629e2082d32d259d040e59695c12a41022e0458b4681ef4ba405f40b981ee02e408d40fb9cc6217c2fb8afe81eb17cc57f40f38a5621da077c1dd1d5d008e2a5802281cf1c6438b8a6c81c7013404f80e901e62e64aaf40018002212a06dc00120850036000800c81af00043d540938f22024a069c7c71156182201cc77b00723bca015c5a501b600ac60540cd8e6a1dec77987bf2465005639985b7075e4ffc00a8bd50186401c72140cb8e6a20a43e388ab05524e9c4078523112100e63df8038809b03d4748804c816b21f433f40a9956a0006682800081430c4c0b6807901b9025e223810a812315442f782708077154474a402b933e15e2000c0bb000234aa012c5ef0ad215ac30890cb216a47e40fc840509160242000d2e10001000e2a886150bde000c1d387f705c620cc0208a3d09de123c4c185dd080e142c2668b7b0a75000e2f786150aa2000c51f8a3d148626dc4c189e3011a15ac2b485dd1ffa163c3338407134600ea001c5ef0c2a15443158c3f04ee21dc01283d10f7a145c09840018176000405d8003005632ec0bb402b812e000c3c780a1005602fc05480bb156e2a94550855115562ab46a486150bde1fdc5578a3d0f7e1aa44c180b4817f000405d40b59d261772054ca9f016a))) (q (q (ReplayFast.packedGroup 5 0x33e4003912f00020aec1978011001e08b41a180ef242e08dc576835b01c228c451580f9138630545538aab10f609dc2a784cf0c5e0f3c4b7400f817e00040268015017e000402682bb001e0b0c6508c6918de0f2404f814b0eda1dbc074876b00a2006a00ac23315821ac488d879100b5004605f912f1549003e05f80012236024c0004007817e001c18980010c620aec1bd82f10052560c22286470f3e034457d807e800f020400a4001906e001c0078837000e2d6c05f801100fa20dc17c81c300c600041af8741198602a45ef8b5f0ef627bc211835b154a17dc4328a31136e0a52008c007106e2d6ca2380bf000e02a4000835f000a02d4779912f00ca28c45158a35136e270c4c089e3045a1b7c1a1800106be00ec05480f501f2177c5538f1102662aac0128aa4801b2c0c3888b00800f20dc003830d017e001c1748001001a004403f401581a20182006c0bf00ce001e05f8015001a001c062400d817e2ab4000835f0152003455285f7000a22ac154808f106628c43878711136e2abc84e80d30f8e016406d85030165005605f80950002014c041400d817e20dc00680370189003600081250459002e07e80ed013d001e350802e800302fc41b82f90082001c5ad800f10fe2adc05487350002002c15180a71842070c40e90f70ef6329c20a805705ee05bc08b835b1cb6183c7f2400b906e001c020800116b6003ca238009817e1cd4ab880b71d220402000c0bf106e001c0548ab710fe2d6c020800d0012000407c80cb288e3b640538a3d0ef628b42254001817e002441b8b5b0e6a02a400782f9105a02ac00082a3014e30840e1911921ee1dec20a805705ee02642d0835b0c1e396a000c0010f5a1efc779803c800302fc41687350162012487b9583001600049b9400b8e6a002c4078807054a03ac06b400b803a1532004c0bf106e2d6c39a80a9001e0be41a1912f008a004c07c80ef242e33e476c8235147a28b422587990ef60c9a003c0bf008220dc17c802b00120c341748007009605cc00587290226446400a87c917aa005c2a4879f15f60174222814d2b0601aa00bc0bf02e62d34013806900f201aa00ac729118200542a4879f100d005605f87292232044c5a68da51c322074332400b817e20dc004806e800f02fc0048837061a0ba400c8ab70152010417c800700562aac005804f014220cc3878bdb02264464653802715f63454222958307b603740a383f2801702fc41b82f900c21ca4089911900163ccc0878be9004e28ac1ed816d182a04ac02183a100e9002605f802b008220dc17c87350552008446080470152005400b8085101e20445ea809700ee) (ReplayFast.packedGroup 4 0x1e00080090006002c39a80190552006c018801d2a0e23040038352801b0004004804d01c600443078054800f393c00940038002001c0058003001a05da00fc0a3017d007600f80be803701dc05f4019857e02fa00bce55017d005665a80be802723e405f401196ea02fa007c2f1017d002e15d80be80130dec05f4005862202fa001c0030002001412080070012000c0008005048202d41844005815202fc0038001000600141af887305763bcc116800b0922003c07a86b701f620cca23883714561c3c17c8b5b01f2260403d80130bbe33e406f8a710422446c01a83e124fa03240fe8086801f030405f400b845a04a4a234003817e000415d80030016003605f83170386018c086400b800e05da004cb5b0fcd000e00381770152511c00180090459000ea23800b156e001c2448833002215445568711044a0d0c555861500063bcc95d8abf1562270451e84c902822a9a001c753106e000c550400b8152511c05f80010576003ca1f831700261d3400485c50a9655c43d88cf9097e009c20a8d17002a02740118edb001604ec98a81b501b20bbc02c835b017e3bcc3a680130b8a152c25f8423001250fc419800d014a153c2b68c9710c1005605f874d062e004c67c9571004e002405c804d0016008a007d447156e02fc3a683170026)) (q (ReplayFast.packedGroup 2 0x2c08880050bee00340478a2b156e0244555400d8bee1544000800b065e02bc41b8aab012218544d98a2b13b619a4046909d2146045442f4005800200240088111000a001c01c8bc310be28ac60a800d00020024001800b002a003caf2801e800f004c0038010802f005c009c00326990046001803f2699) (ReplayFast.packedGroup 1 0x17602a40008003053500060008017000200440028b43002500160099447000200440038aa50012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h61 h64 h91 h105 h110 h122 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u120 := (R (R (R Z4073 u27 27) u56 56) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2903 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,Z3799,Z980,Z980⟩,Z1638,Z2341⟩,⟨⟨(R Z468 u66 66),(R (R Z3237 u59 59) u61 61),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1148 71),Z4047,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1795 u67 67),(R Z2483 u110 110)⟩,⟨⟨(R Z628 u69 69),Z3418,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1389,Z4116,Z1389,Z1389⟩,(R u70 Z1944 70),Z2640⟩,⟨⟨(R u1 Z798 1),Z3620,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2170,Z2760⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z3841,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1687 u105 105),Z2392⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3294,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u120 Z1198 120),(R (R Z4064 u27 27) u91 91),(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1829,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z670 70),Z3470,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1420,Z4134,Z1420,Z1420⟩,(R u71 Z1991 71),Z2663⟩,⟨⟨Z840,Z3665,Z840,Z840⟩,Z1534,(R Z2222 u105 105),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3085,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z3884,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1722,Z2416⟩,⟨⟨Z561,(R u120 Z3310 120),Z561,Z561⟩,⟨(R u121 Z1260 121),Z4081,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1852,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3524,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1459,Z4153,Z1459,Z1459⟩,(R u120 Z2040 120),(R u120 Z2686 120)⟩,⟨⟨Z884,Z3718,Z884,Z884⟩,Z1576,Z2265,(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z433,(R (R (R Z3180 u58 58) u61 61) u64 64),Z433,Z433⟩,⟨(R u70 Z1103 70),Z4030,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1751,Z2439⟩,⟨⟨Z590,Z3353,Z590,Z590⟩,⟨Z1300,Z4099,Z1300,Z1300⟩,Z1895,Z2595⟩,⟨⟨(R Z760 u8 8),Z3589,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1485,Z2117,(R Z2722 u61 61)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3761,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1616,(R Z2301 u61 61),(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2907 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z994,Z3806,Z994,Z994⟩,(R u1 Z1650 1),Z2346⟩,⟨⟨(R Z473 u66 66),Z3254,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1155 71),Z4051,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1799,(R Z2487 u110 110)⟩,⟨⟨(R u6 Z638 6),Z3427,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1393,Z4121,Z1393,Z1393⟩,Z1958,Z2644⟩,⟨⟨(R u1 Z809 1),Z3641,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1517,(R (R Z2195 u44 44) u59 59),Z2771⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z3036 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z3868,Z1037,Z1037⟩,Z1698,Z2396⟩,⟨⟨Z538,(R u120 Z3298 120),Z538,Z538⟩,⟨(R u120 Z1207 120),(R (R Z4068 u27 27) u91 91),(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1834,(R u121 Z2525 121)⟩,⟨⟨Z686,Z3491,Z686,Z686⟩,⟨(R Z1424 u91 91),Z4139,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u71 Z1999 71),(R u120 Z2674 120)⟩,⟨⟨Z854,Z3689,Z854,Z854⟩,Z1543,Z2253,Z2797⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3095,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z4016,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,Z2421⟩,⟨⟨Z567,Z3319,Z567,Z567⟩,⟨Z1274,Z4085,Z1274,Z1274⟩,Z1869,Z2570⟩,⟨⟨(R u71 Z727 71),Z3546,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1466,Z4159,Z1466,Z1466⟩,(R u120 Z2051 120),(R u120 Z2690 120)⟩,⟨⟨(R Z894 u66 66),Z3724,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1585 u91 91),Z2269,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1118 7),Z4034,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3376,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1307,Z4103,Z1307,Z1307⟩,(R u6 Z1909 6),Z2607⟩,⟨⟨Z772,Z3596,Z772,Z772⟩,Z1490,(R (R Z2138 u44 44) u58 58),Z2730⟩,⟨⟨Z951,Z3775,Z951,Z951⟩,Z1620,(R (R Z2326 u110 110) u125 125),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u120 Z2911 120),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1001,Z3823,Z1001,Z1001⟩,(R u1 Z1659 1),Z2383⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R Z3258 u125 125),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1164,Z4055,Z1164,Z1164⟩,Z1818,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z647 6),Z3434,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1412,Z4125,Z1412,Z1412⟩,(R u7 Z1968 7),Z2649⟩,⟨⟨(R u65 Z824 65),Z3652,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,Z2205,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3052,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z3876,Z1045,Z1045⟩,Z1705,Z2404⟩,⟨⟨(R Z550 u44 44),Z3302,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1225 57),(R (R Z4072 u27 27) u91 91),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1839,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z695 7),Z3509,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1431,Z4144,Z1431,Z1431⟩,(R u71 Z2004 71),(R u120 Z2678 120)⟩,⟨⟨Z863,Z3696,Z863,Z863⟩,(R Z1555 u27 27),Z2257,Z2818⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z3099 u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4020,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1741 u66 66),Z2427⟩,⟨⟨Z572,Z3327,Z572,Z572⟩,⟨(R Z1291 u58 58),Z4090,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1880,Z2583⟩,⟨⟨Z735,Z3563,Z735,Z735⟩,⟨(R Z1476 u125 125),Z4166,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u57 Z2070 57),Z2697⟩,⟨⟨Z898,Z3739,Z898,Z898⟩,Z1593,Z2273,Z2843⟩⟩,⟨⟨⟨Z451,(R (R Z3210 u110 110) u122 122),Z451,Z451⟩,⟨(R u7 Z1126 7),Z4038,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1775,Z2466⟩,⟨⟨Z612,Z3384,Z612,Z612⟩,⟨(R Z1318 u122 122),Z4107,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1920 6),(R Z2619 u59 59)⟩,⟨⟨Z781,Z3611,Z781,Z781⟩,Z1496,(R (R Z2143 u44 44) u58 58),(R Z2747 u125 125)⟩,⟨⟨Z963,Z3782,Z963,Z963⟩,Z1627,Z2331,(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1013,Z3835,Z1013,Z1013⟩,(R u65 Z1676 65),Z2387⟩,⟨⟨Z507,(R Z3263 u125 125),Z507,Z507⟩,⟨(R (R Z1187 u8 8) u56 56),Z4060,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,(R Z1825 u44 44),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z653 6),Z3443,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1416,Z4130,Z1416,Z1416⟩,(R u7 Z1976 7),Z2656⟩,⟨⟨(R u65 Z832 65),Z3658,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1528,(R Z2218 u105 105),Z2787⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1054 u69 69),Z3880,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1716 u2 2),Z2412⟩,⟨⟨Z554,Z3306,Z554,Z554⟩,⟨(R Z1237 u27 27),Z4077,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1848,Z2548⟩,⟨⟨(R u7 Z703 7),Z3517,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1451 u61 61),Z4148,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2022,Z2682⟩,⟨⟨Z876,Z3712,Z876,Z876⟩,Z1564,Z2261,Z2823⟩⟩,⟨⟨⟨Z421,(R Z3104 u122 122),Z421,Z421⟩,⟨(R u70 Z1097 70),Z4024,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1745 u66 66),Z2432⟩,⟨⟨Z577,Z3335,Z577,Z577⟩,⟨(R Z1295 u58 58),Z4094,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1886,(R Z2591 u122 122)⟩,⟨⟨Z751,Z3569,Z751,Z751⟩,(R Z1480 u125 125),(R u57 Z2078 57),Z2707⟩,⟨⟨Z925,Z3757,Z925,Z925⟩,(R Z1611 u64 64),Z2280,Z2849⟩⟩,⟨⟨⟨Z459,(R (R (R Z3233 u59 59) u61 61) u64 64),Z459,Z459⟩,⟨(R u71 Z1139 71),Z4042,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2470⟩,⟨⟨Z619,Z3390,Z619,Z619⟩,⟨Z1375,Z4112,Z1375,Z1375⟩,(R u6 Z1925 6),Z2629⟩,⟨⟨(R Z789 u72 72),Z3616,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1502,(R (R (R Z2166 u105 105) u110 110) u122 122),(R Z2752 u125 125)⟩,⟨⟨Z976,Z3787,Z976,Z976⟩,Z1634,Z2336,(R u120 Z2899 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2904 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,Z3801,Z982,Z982⟩,Z1639,Z2342⟩,⟨⟨(R Z469 u66 66),Z3243,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1150 71),(R (R Z4048 u27 27) u91 91),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1796 u67 67),(R Z2484 u110 110)⟩,⟨⟨(R Z630 u69 69),Z3422,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1390,Z4117,Z1390,Z1390⟩,(R u70 Z1947 70),Z2641⟩,⟨⟨(R u1 Z802 1),Z3623,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,(R (R Z2191 u44 44) u59 59),Z2761⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z3026 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z3854,Z1032,Z1032⟩,Z1693,Z2393⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u120 Z3295 120),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1200,(R (R Z4065 u27 27) u91 91),Z1200,Z1200⟩,Z1830,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z673 70),Z3472,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1421,Z4135,Z1421,Z1421⟩,(R u71 Z1993 71),Z2667⟩,⟨⟨Z845,Z3666,Z845,Z845⟩,Z1536,Z2250,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3086,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1067 6),Z3885,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1724,Z2418⟩,⟨⟨Z563,Z3313,Z563,Z563⟩,⟨(R u121 Z1261 121),Z4082,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1858,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3531,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1460,Z4155,Z1460,Z1460⟩,(R u120 Z2043 120),Z2687⟩,⟨⟨Z886,Z3719,Z886,Z886⟩,(R Z1581 u91 91),Z2266,(R u120 Z2835 120)⟩⟩,⟨⟨⟨Z434,(R (R (R Z3181 u58 58) u61 61) u64 64),Z434,Z434⟩,⟨Z1105,Z4031,Z1105,Z1105⟩,Z1752,Z2444⟩,⟨⟨Z596,Z3372,Z596,Z596⟩,⟨Z1301,Z4100,Z1301,Z1301⟩,(R Z1900 u69 69),Z2597⟩,⟨⟨(R Z761 u8 8),Z3591,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1486,Z2124,(R Z2725 u61 61)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3762,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1617,Z2317,(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2908 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z998,Z3809,Z998,Z998⟩,(R u1 Z1653 1),Z2348⟩,⟨⟨Z474,Z3255,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4052,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1800,Z2488⟩,⟨⟨(R u6 Z641 6),Z3430,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1394,Z4122,Z1394,Z1394⟩,(R u7 Z1962 7),Z2645⟩,⟨⟨(R u1 Z811 1),Z3642,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1518,(R Z2196 u59 59),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z3037 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,Z3873,Z1039,Z1039⟩,Z1699,Z2398⟩,⟨⟨Z539,(R u120 Z3299 120),Z539,Z539⟩,⟨(R Z1210 u72 72),(R (R Z4069 u27 27) u91 91),(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1836,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z688 7),Z3495,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1425 u91 91),Z4140,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u71 Z2000 71),Z2675⟩,⟨⟨Z856,Z3690,Z856,Z856⟩,Z1544,Z2254,Z2804⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3096,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),(R (R Z4017 u27 27) u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,Z2422⟩,⟨⟨Z568,Z3320,Z568,Z568⟩,⟨Z1275,Z4087,Z1275,Z1275⟩,(R Z1874 u5 5),Z2573⟩,⟨⟨(R u71 Z729 71),Z3550,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1468,Z4160,Z1468,Z1468⟩,(R u120 Z2054 120),(R u120 Z2691 120)⟩,⟨⟨(R Z895 u66 66),Z3733,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1586 u91 91),Z2270,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z3206 u122 122) u125 125),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1120 7),Z4035,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1769 u3 3),(R Z2459 u64 64)⟩,⟨⟨Z607,Z3378,Z607,Z607⟩,⟨Z1309,Z4104,Z1309,Z1309⟩,(R u6 Z1912 6),(R Z2615 u59 59)⟩,⟨⟨Z775,Z3602,Z775,Z775⟩,Z1491,(R (R Z2140 u44 44) u58 58),Z2736⟩,⟨⟨Z952,Z3776,Z952,Z952⟩,Z1621,(R (R (R Z2327 u105 105) u110 110) u125 125),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u57 Z2926 57),Z187,Z187⟩,⟨Z1002,Z3824,Z1002,Z1002⟩,Z1661,Z2384⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R Z3259 u125 125),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1168,Z4056,Z1168,Z1168⟩,(R Z1820 u44 44),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z648 6),Z3437,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1413,Z4126,Z1413,Z1413⟩,(R u7 Z1971 7),Z2650⟩,⟨⟨(R u65 Z826 65),Z3653,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1523,Z2206,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z3877,Z1048,Z1048⟩,Z1707,Z2409⟩,⟨⟨(R Z551 u44 44),Z3303,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1226 57),(R (R Z4074 u27 27) u91 91),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1840,Z2537⟩,⟨⟨(R u7 Z697 7),Z3510,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1434,Z4145,Z1434,Z1434⟩,Z2005,(R u120 Z2679 120)⟩,⟨⟨(R Z868 u2 2),Z3707,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1559 u27 27),Z2258,Z2819⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z3100 u122 122),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z4021,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1742 u66 66),Z2429⟩,⟨⟨Z574,Z3328,Z574,Z574⟩,⟨(R Z1292 u58 58),Z4091,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1881,Z2586⟩,⟨⟨Z739,Z3564,Z739,Z739⟩,⟨(R Z1477 u125 125),Z4167,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u57 Z2072 57),Z2700⟩,⟨⟨Z902,Z3746,Z902,Z902⟩,Z1599,Z2274,Z2845⟩⟩,⟨⟨⟨Z453,Z3211,Z453,Z453⟩,⟨(R u7 Z1127 7),Z4039,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1777,Z2467⟩,⟨⟨Z613,Z3385,Z613,Z613⟩,⟨(R Z1319 u122 122),Z4108,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1921 6),(R Z2620 u59 59)⟩,⟨⟨Z784,Z3613,Z784,Z784⟩,Z1497,Z2158,(R Z2748 u125 125)⟩,⟨⟨Z964,Z3783,Z964,Z964⟩,Z1628,Z2332,(R u120 Z2896 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R u121 Z2936 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1019,Z3837,Z1019,Z1019⟩,(R u65 Z1679 65),Z2388⟩,⟨⟨Z513,Z3291,Z513,Z513⟩,⟨(R u120 Z1193 120),Z4061,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1826,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z661 70),Z3445,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1417,Z4131,Z1417,Z1417⟩,(R u7 Z1977 7),Z2657⟩,⟨⟨(R u65 Z834 65),Z3660,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1531,(R Z2219 u105 105),Z2788⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z3881,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1718 u2 2),Z2413⟩,⟨⟨Z556,(R u120 Z3307 120),Z556,Z556⟩,⟨(R u121 Z1249 121),Z4078,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1849,Z2553⟩,⟨⟨(R u7 Z706 7),Z3519,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1452 u61 61),Z4150,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2034 u8 8) u56 56),Z2683⟩,⟨⟨Z878,Z3713,Z878,Z878⟩,Z1569,Z2262,Z2824⟩⟩,⟨⟨⟨Z424,Z3158,Z424,Z424⟩,⟨(R u70 Z1099 70),Z4025,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,Z2433⟩,⟨⟨Z578,Z3337,Z578,Z578⟩,⟨Z1296,Z4095,Z1296,Z1296⟩,Z1889,(R Z2592 u122 122)⟩,⟨⟨Z752,Z3570,Z752,Z752⟩,Z1481,(R u57 Z2080 57),Z2712⟩,⟨⟨Z928,Z3758,Z928,Z928⟩,(R Z1612 u64 64),Z2283,Z2850⟩⟩,⟨⟨⟨Z460,(R (R (R Z3234 u59 59) u61 61) u64 64),Z460,Z460⟩,⟨(R u71 Z1142 71),Z4043,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1786,Z2471⟩,⟨⟨Z622,Z3412,Z622,Z622⟩,⟨Z1386,Z4113,Z1386,Z1386⟩,(R u70 Z1935 70),Z2630⟩,⟨⟨(R Z790 u72 72),Z3617,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1508,(R (R Z2167 u105 105) u122 122),Z2753⟩,⟨⟨Z977,Z3789,Z977,Z977⟩,Z1635,Z2337,(R u120 Z2900 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u120 Z2905 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z985,Z3803,Z985,Z985⟩,(R u1 Z1644 1),Z2343⟩,⟨⟨(R Z471 u66 66),Z3244,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1152 71),Z4049,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1797 u67 67),(R Z2485 u110 110)⟩,⟨⟨Z633,Z3424,Z633,Z633⟩,⟨Z1391,Z4118,Z1391,Z1391⟩,(R u70 Z1950 70),Z2642⟩,⟨⟨(R u1 Z804 1),Z3632,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,(R (R Z2193 u44 44) u59 59),Z2762⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z3027 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z3861,Z1034,Z1034⟩,Z1695,Z2394⟩,⟨⟨Z527,Z3296,Z527,Z527⟩,⟨(R u120 Z1202 120),(R (R Z4066 u27 27) u91 91),(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1832,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z676 70),Z3473,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1422 u91 91),Z4137,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u71 Z1994 71),(R Z2668 u56 56)⟩,⟨⟨Z847,Z3668,Z847,Z847⟩,Z1537,Z2251,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3087,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z3886,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,Z2419⟩,⟨⟨Z564,Z3317,Z564,Z564⟩,⟨(R Z1263 u91 91),Z4083,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1860,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3534,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1462,Z4156,Z1462,Z1462⟩,(R u120 Z2045 120),Z2688⟩,⟨⟨Z889,Z3721,Z889,Z889⟩,(R Z1582 u91 91),Z2267,(R u120 Z2836 120)⟩⟩,⟨⟨⟨Z437,(R (R Z3183 u58 58) u61 61),Z437,Z437⟩,⟨Z1110,Z4032,Z1110,Z1110⟩,Z1754,Z2450⟩,⟨⟨Z599,Z3373,Z599,Z599⟩,⟨Z1303,Z4101,Z1303,Z1303⟩,(R Z1901 u69 69),Z2600⟩,⟨⟨Z768,Z3593,Z768,Z768⟩,Z1487,Z2126,(R Z2726 u61 61)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3763,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1618,(R (R (R Z2323 u105 105) u110 110) u125 125),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u120 Z2909 120),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z999,Z3816,Z999,Z999⟩,(R u1 Z1655 1),Z2351⟩,⟨⟨Z478,Z3256,Z478,Z478⟩,⟨Z1158,Z4053,Z1158,Z1158⟩,Z1805,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z642 6),Z3432,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1395,Z4123,Z1395,Z1395⟩,(R u7 Z1965 7),Z2646⟩,⟨⟨Z814,Z3645,Z814,Z814⟩,Z1519,Z2201,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z3039 121),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1041,Z3874,Z1041,Z1041⟩,Z1701,Z2399⟩,⟨⟨Z548,Z3300,Z548,Z548⟩,⟨Z1216,(R (R Z4070 u27 27) u91 91),Z1216,Z1216⟩,Z1837,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z691 7),Z3505,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1426 u91 91),Z4141,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u71 Z2002 71),Z2676⟩,⟨⟨Z858,Z3691,Z858,Z858⟩,Z1549,Z2255,Z2806⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3097,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,Z4018,Z1079,Z1079⟩,Z1733,Z2424⟩,⟨⟨Z569,Z3321,Z569,Z569⟩,⟨Z1277,Z4088,Z1277,Z1277⟩,(R Z1875 u5 5),Z2577⟩,⟨⟨(R u71 Z730 71),Z3557,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1471,Z4161,Z1471,Z1471⟩,(R Z2059 u72 72),(R u120 Z2692 120)⟩,⟨⟨(R Z896 u66 66),Z3735,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1587,Z2271,(R u120 Z2840 120)⟩⟩,⟨⟨⟨Z448,(R (R (R Z3207 u110 110) u122 122) u125 125),Z448,Z448⟩,⟨(R u7 Z1122 7),Z4036,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1773,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z609,Z3380,Z609,Z609⟩,⟨Z1312,Z4105,Z1312,Z1312⟩,(R u6 Z1915 6),(R Z2616 u59 59)⟩,⟨⟨Z777,Z3606,Z777,Z777⟩,Z1492,(R (R Z2141 u44 44) u58 58),Z2742⟩,⟨⟨Z953,Z3778,Z953,Z953⟩,Z1624,(R (R Z2328 u105 105) u125 125),(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z2927 57),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1003,Z3830,Z1003,Z1003⟩,(R u65 Z1670 65),Z2385⟩,⟨⟨Z501,(R Z3260 u125 125),Z501,Z501⟩,⟨Z1174,Z4057,Z1174,Z1174⟩,(R Z1823 u44 44),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z650 6),Z3439,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1414,Z4127,Z1414,Z1414⟩,(R u7 Z1973 7),Z2651⟩,⟨⟨(R u65 Z828 65),Z3654,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,Z2214,Z2784⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1051 u69 69),Z3878,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,Z2410⟩,⟨⟨(R Z552 u44 44),(R u120 Z3304 120),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1234 57),(R (R Z4075 u27 27) u91 91),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1841,Z2541⟩,⟨⟨(R u7 Z700 7),Z3512,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1440,Z4146,Z1440,Z1440⟩,Z2011,(R u120 Z2680 120)⟩,⟨⟨Z873,Z3708,Z873,Z873⟩,Z1562,Z2259,Z2820⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z3101 u122 122),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z4022,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1743 u66 66),Z2430⟩,⟨⟨Z575,Z3331,Z575,Z575⟩,⟨(R Z1293 u58 58),Z4092,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1883,(R Z2588 u122 122)⟩,⟨⟨Z746,Z3566,Z746,Z746⟩,(R Z1478 u125 125),(R u57 Z2074 57),Z2703⟩,⟨⟨Z905,Z3749,Z905,Z905⟩,(R Z1609 u64 64),Z2275,Z2846⟩⟩,⟨⟨⟨Z454,Z3231,Z454,Z454⟩,⟨(R u7 Z1129 7),Z4040,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1778,Z2468⟩,⟨⟨Z616,Z3386,Z616,Z616⟩,⟨(R Z1320 u122 122),Z4110,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1923 6),Z2627⟩,⟨⟨(R Z786 u72 72),Z3614,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1499,(R (R (R Z2164 u105 105) u110 110) u122 122),(R Z2750 u125 125)⟩,⟨⟨Z973,Z3784,Z973,Z973⟩,Z1629,Z2333,(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R u121 Z2938 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1022,Z3839,Z1022,Z1022⟩,(R u65 Z1682 65),Z2389⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u120 Z3292 120),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1194,Z4062,Z1194,Z1194⟩,Z1827,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z664 70),Z3446,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1418,Z4132,Z1418,Z1418⟩,(R u7 Z1978 7),Z2661⟩,⟨⟨(R u65 Z835 65),Z3661,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1532,(R Z2220 u105 105),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3083,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z3882,Z1057,Z1057⟩,Z1720,Z2414⟩,⟨⟨Z557,(R u120 Z3308 120),Z557,Z557⟩,⟨(R u121 Z1251 121),Z4079,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1850,Z2560⟩,⟨⟨(R u71 Z714 71),Z3521,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1453 u61 61),Z4151,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2035 u8 8) u56 56),(R u120 Z2684 120)⟩,⟨⟨Z880,Z3715,Z880,Z880⟩,Z1570,Z2263,(R Z2829 u56 56)⟩⟩,⟨⟨⟨Z425,Z3178,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4026,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1748,Z2434⟩,⟨⟨Z579,Z3339,Z579,Z579⟩,⟨Z1297,Z4096,Z1297,Z1297⟩,Z1890,(R Z2593 u122 122)⟩,⟨⟨Z755,Z3583,Z755,Z755⟩,Z1482,(R u57 Z2081 57),Z2713⟩,⟨⟨Z931,Z3759,Z931,Z931⟩,(R Z1613 u64 64),(R Z2297 u61 61),Z2858⟩⟩,⟨⟨⟨Z463,(R (R Z3235 u61 61) u64 64),Z463,Z463⟩,⟨(R u71 Z1144 71),Z4045,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1789,Z2479⟩,⟨⟨Z625,Z3415,Z625,Z625⟩,⟨Z1387,Z4114,Z1387,Z1387⟩,(R u70 Z1938 70),Z2638⟩,⟨⟨Z792,Z3618,Z792,Z792⟩,Z1509,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2758⟩,⟨⟨Z978,Z3791,Z978,Z978⟩,Z1636,Z2339,(R u120 Z2901 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2906 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,Z3805,Z988,Z988⟩,(R u1 Z1647 1),Z2345⟩,⟨⟨(R Z472 u66 66),Z3247,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1153 71),Z4050,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1798 u67 67),Z2486⟩,⟨⟨(R u6 Z635 6),Z3425,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1392,Z4120,Z1392,Z1392⟩,(R Z1952 u110 110),Z2643⟩,⟨⟨(R u1 Z806 1),Z3635,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,(R (R Z2194 u44 44) u59 59),Z2770⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 Z3028 121),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1035,Z3866,Z1035,Z1035⟩,Z1696,Z2395⟩,⟨⟨Z528,Z3297,Z528,Z528⟩,⟨(R u120 Z1204 120),(R (R Z4067 u27 27) u91 91),(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1833,(R u121 Z2523 121)⟩,⟨⟨(R Z682 u110 110),Z3481,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R Z1423 u91 91),Z4138,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u71 Z1997 71),(R Z2672 u56 56)⟩,⟨⟨Z849,Z3670,Z849,Z849⟩,Z1538,Z2252,Z2796⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3088,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z4015,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2420⟩,⟨⟨Z566,Z3318,Z566,Z566⟩,⟨Z1269,Z4084,Z1269,Z1269⟩,Z1866,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3545,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1465,Z4157,Z1465,Z1465⟩,(R u120 Z2049 120),Z2689⟩,⟨⟨(R Z892 u66 66),Z3722,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1583 u91 91),Z2268,(R u120 Z2837 120)⟩⟩,⟨⟨⟨Z440,(R (R Z3184 u58 58) u64 64),Z440,Z440⟩,⟨(R u7 Z1116 7),(R (R Z4033 u27 27) u91 91),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3375,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1306,Z4102,Z1306,Z1306⟩,Z1905,Z2606⟩,⟨⟨Z771,Z3595,Z771,Z771⟩,Z1488,Z2135,Z2729⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3767,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1619,(R (R (R Z2325 u105 105) u110 110) u125 125),(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u120 Z2910 120),Z161,Z161⟩,⟨Z1000,Z3817,Z1000,Z1000⟩,(R u1 Z1656 1),Z2382⟩,⟨⟨Z481,Z3257,Z481,Z481⟩,⟨Z1163,Z4054,Z1163,Z1163⟩,Z1811,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z644 6),Z3433,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1400 u27 27),Z4124,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u7 Z1967 7),Z2647⟩,⟨⟨(R u65 Z821 65),Z3651,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,Z2203,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3050 u91 91),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z3875,Z1043,Z1043⟩,Z1704,Z2401⟩,⟨⟨(R Z549 u44 44),(R u120 Z3301 120),(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1223 57),(R (R Z4071 u27 27) u91 91),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1838,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z694 7),Z3508,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1428,Z4142,Z1428,Z1428⟩,(R u71 Z2003 71),Z2677⟩,⟨⟨Z860,Z3692,Z860,Z860⟩,Z1550,Z2256,Z2817⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3098,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4019,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,Z2425⟩,⟨⟨Z570,Z3325,Z570,Z570⟩,⟨Z1281,Z4089,Z1281,Z1281⟩,(R Z1876 u5 5),Z2580⟩,⟨⟨(R u71 Z732 71),Z3560,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1475,Z4165,Z1475,Z1475⟩,(R u57 Z2067 57),Z2693⟩,⟨⟨(R Z897 u66 66),Z3737,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1588,Z2272,(R u120 Z2841 120)⟩⟩,⟨⟨⟨Z450,(R (R (R Z3209 u110 110) u122 122) u125 125),Z450,Z450⟩,⟨(R u7 Z1124 7),Z4037,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1774,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z610,Z3382,Z610,Z610⟩,⟨(R Z1317 u122 122),Z4106,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1918 6),(R Z2618 u59 59)⟩,⟨⟨Z778,Z3610,Z778,Z778⟩,Z1494,(R Z2142 u58 58),Z2745⟩,⟨⟨Z954,Z3780,Z954,Z954⟩,Z1626,Z2330,(R u120 Z2894 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u57 Z2928 57),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1004,Z3833,Z1004,Z1004⟩,(R u65 Z1673 65),Z2386⟩,⟨⟨Z504,(R Z3261 u125 125),Z504,Z504⟩,⟨(R (R Z1186 u8 8) u56 56),Z4058,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,(R Z1824 u44 44),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z651 6),Z3441,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1415,Z4129,Z1415,Z1415⟩,(R u7 Z1974 7),Z2655⟩,⟨⟨(R u65 Z830 65),Z3656,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,(R Z2217 u105 105),Z2785⟩⟩,⟨⟨⟨Z368,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),Z368,Z368⟩,⟨(R Z1053 u69 69),Z3879,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1715 u2 2),Z2411⟩,⟨⟨(R Z553 u44 44),(R u120 Z3305 120),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1235 57),(R (R Z4076 u27 27) u91 91),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1846,Z2547⟩,⟨⟨(R u7 Z701 7),Z3515,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1450 u61 61),Z4147,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2016,Z2681⟩,⟨⟨Z875,Z3710,Z875,Z875⟩,Z1563,Z2260,Z2821⟩⟩,⟨⟨⟨(R Z417 u105 105),(R Z3102 u122 122),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1095 70),Z4023,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1744 u66 66),Z2431⟩,⟨⟨Z576,Z3333,Z576,Z576⟩,⟨(R Z1294 u58 58),Z4093,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1884,(R Z2589 u122 122)⟩,⟨⟨Z749,Z3568,Z749,Z749⟩,(R Z1479 u125 125),(R u57 Z2076 57),Z2706⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3756,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1610 u64 64),Z2276,Z2847⟩⟩,⟨⟨⟨Z457,(R (R (R Z3232 u59 59) u61 61) u64 64),Z457,Z457⟩,⟨(R u7 Z1130 7),Z4041,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1780,Z2469⟩,⟨⟨Z618,Z3388,Z618,Z618⟩,⟨(R Z1321 u122 122),Z4111,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1924 6),Z2628⟩,⟨⟨(R Z787 u72 72),Z3615,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1500,(R (R Z2165 u105 105) u110 110),(R Z2751 u125 125)⟩,⟨⟨Z975,Z3786,Z975,Z975⟩,Z1630,Z2335,(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u121 Z2943 121),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1025 u5 5),Z3840,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1685 65),Z2390⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3293,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u120 Z1196 120),(R (R Z4063 u27 27) u91 91),(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1828,Z2511⟩,⟨⟨(R u70 Z667 70),Z3469,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1419,Z4133,Z1419,Z1419⟩,(R u71 Z1988 71),Z2662⟩,⟨⟨(R u65 Z837 65),Z3663,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1533,Z2221,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3084,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z3883,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1721,Z2415⟩,⟨⟨Z560,Z3309,Z560,Z560⟩,⟨(R u121 Z1252 121),Z4080,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1851,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3522,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1457,Z4152,Z1457,Z1457⟩,Z2038,(R u120 Z2685 120)⟩,⟨⟨Z882,Z3716,Z882,Z882⟩,Z1575,Z2264,(R u120 Z2833 120)⟩⟩,⟨⟨⟨Z431,(R (R (R Z3179 u58 58) u61 61) u64 64),Z431,Z431⟩,⟨(R u70 Z1102 70),Z4027,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1749,Z2435⟩,⟨⟨Z580,Z3341,Z580,Z580⟩,⟨Z1298,Z4097,Z1298,Z1298⟩,Z1892,Z2594⟩,⟨⟨Z758,Z3585,Z758,Z758⟩,Z1483,(R u57 Z2083 57),(R Z2721 u61 61)⟩,⟨⟨Z937,Z3760,Z937,Z937⟩,Z1614,(R Z2299 u61 61),(R u120 Z2886 120)⟩⟩,⟨⟨⟨Z466,(R (R Z3236 u59 59) u64 64),Z466,Z466⟩,⟨(R u71 Z1146 71),Z4046,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1794 u67 67),(R Z2482 u110 110)⟩,⟨⟨(R Z627 u69 69),Z3417,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1388,Z4115,Z1388,Z1388⟩,(R u70 Z1941 70),Z2639⟩,⟨⟨(R u1 Z795 1),Z3619,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,(R (R Z2169 u110 110) u122 122),Z2759⟩,⟨⟨Z979,Z3793,Z979,Z979⟩,Z1637,Z2340,(R u120 Z2902 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
