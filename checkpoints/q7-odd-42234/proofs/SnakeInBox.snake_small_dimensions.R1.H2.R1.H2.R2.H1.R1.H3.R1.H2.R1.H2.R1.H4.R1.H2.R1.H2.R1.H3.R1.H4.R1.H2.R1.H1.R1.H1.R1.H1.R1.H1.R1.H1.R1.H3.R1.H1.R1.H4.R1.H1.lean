import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2457713 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139652204838996) (lf 286739) (lf 286739)) (lf 16040468655) (lf 14027448519) (lf 2023651)) (node (lf 88520954912905) (lf 136901614280857) (lf 12765570287955625001034) (lf 140204310257855)) (node (lf 106113677910169) (lf 9298023808194401632412) (lf 140202699612367) (lf 3359031)) (node (lf 95668787273890) (lf 8338874188302428700867) (lf 13208364209916567142438) (lf 3473791))) (node (node (node (lf 1433759) (lf 136354743648356) (lf 1433759) (lf 1433759)) (lf 105564995961004) (lf 6107603027) (lf 141303956300009)) (node (lf 120409073901723) (lf 105016045559979) (lf 9224371956933029609626) (lf 1157564759124410560)) (node (lf 3422871587) (lf 140200686117051) (lf 141302345474209) (lf 3391829)) (node (lf 128105521160357) (lf 6912794691) (lf 66527500754985) (lf 102265856147496))) (node (node (lf 1220629) (lf 12550824099) (lf 51132995624981) (lf 68726792364093)) (node (lf 10805813397) (lf 33539064504365) (lf 123709890977997) (lf 3178765)) (node (lf 55528357437477) (lf 1441187618913386528) (lf 811075) (lf 3424615)) (node (lf 102266259726498) (lf 127557309071496) (lf 1630363545496010794) (lf 125356405981236))) (node (node (lf 954862087519248530) (lf 846777897163571364) (lf 5570617367) (lf 1153060609606779068)) (node (lf 10805829783) (lf 139101174472891) (lf 9298167940976408625308) (lf 3277083)) (node (lf 1026919682362613922) (lf 7121298999747529801888) (lf 128108474425541) (lf 3424633)) (node (lf 15906250925) (lf 14027432139) (lf 8523735143) (lf 116561118134336)))) (node (node (node (node (lf 1597603) (lf 1785946) (lf 1597603) (lf 1597603)) (lf 12819226791) (lf 14966972619) (lf 2056403)) (node (lf 720660063086346376) (lf 136901614182553) (lf 122610379350227) (lf 9445881521099733975230)) (node (lf 123705863938201) (lf 69823350956091) (lf 1144037465621479582) (lf 3359035)) (node (lf 1384489) (lf 13758931139) (lf 135805324288167) (lf 102264782405656))) (node (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (lf 434227) (lf 680003) (lf 140754200477928)) (node (lf 981886983818403986) (lf 105015911276715) (lf 53332555817045) (lf 3162371)) (node (lf 12013838499) (lf 140200551866527) (lf 1153045214564941984) (lf 3391835)) (node (lf 8560118005452542083208) (lf 15503843527) (lf 16712016103) (lf 123156577386536))) (node (node (lf 46732801187861) (lf 33538661834789) (lf 121510330785941) (lf 1711436585126035516)) (node (lf 14832345237) (lf 68723570860061) (lf 139103053766869) (lf 3293453)) (node (lf 10773348923201055662114) (lf 106115691389105) (lf 15369789603) (lf 3457387)) (node (lf 3288703013) (lf 6107537483) (lf 7315693613) (lf 138550545711156))) (node (node (lf 1677910035) (lf 846777897163456660) (lf 696345) (lf 210015244632158)) (node (lf 12819095707) (lf 139100906021037) (lf 8523620447) (lf 3309861)) (node (lf 2751782947) (lf 9445602264933327044768) (lf 128108474179749) (lf 3187075)) (node (lf 8707709976289488486564) (lf 14027432133) (lf 69826438291503) (lf 126456722931776)))) (node (node (node (node (lf 11275534473) (lf 125359358771296) (lf 11275534473) (lf 11275534473)) (lf 1450033) (lf 16040845519) (lf 1728691)) (node (lf 1269787) (lf 1116998273120665752) (lf 121510733439131) (lf 141304359002305)) (node (lf 1008894837821505688) (lf 69823350956063) (lf 6510338141) (lf 3178813)) (node (lf 10920940888539839889416) (lf 125907840311491) (lf 9076870068535266394278) (lf 123155503644696))) (node (node (node (lf 10134659219) (lf 2064508) (lf 10134659219) (lf 10134659219)) (lf 483379) (lf 14698586323) (lf 140754200363192)) (node (lf 6241394717) (lf 9224227824150620029098) (lf 68725718605853) (lf 3227907)) (node (lf 15235080355) (lf 1144019871287591070) (lf 1859683) (lf 3514795)) (node (lf 3959791659) (lf 15637995717) (lf 136904835899561) (lf 136350717116456))) (node (node (lf 117108525670547) (lf 1387137825643986964) (lf 120960574963860) (lf 139105067180253)) (node (lf 6375612447) (lf 68723839311917) (lf 123709890928845) (lf 3260687)) (node (lf 99517413499043) (lf 141300197744817) (lf 1876069) (lf 3391859)) (node (lf 7315234853) (lf 120410416455883) (lf 68726792429613) (lf 119859250413626))) (node (node (lf 253975) (lf 170427658059798) (lf 8120967253) (lf 1720444884026638398)) (node (lf 14966841503) (lf 139101174472885) (lf 69825364451359) (lf 3522857)) (node (lf 6912548903) (lf 13356277955) (lf 1044961022799544484) (lf 3416479)) (node (lf 7449485359) (lf 15906480325) (lf 139654017630382) (lf 139650862661696)))) (node (node (node (node (lf 1679533) (lf 138553498501216) (lf 1679533) (lf 1679533)) (lf 106114751783085) (lf 15101206733) (lf 17114783975)) (node (lf 10404368998033204142098) (lf 11584834534455804051482) (lf 122610245001371) (lf 141304224751841)) (node (lf 2617548835) (lf 8523341855) (lf 141302345490641) (lf 3440961)) (node (lf 128104984289447) (lf 15369674949) (lf 9076870067985174806694) (lf 136349643374616))) (node (node (node (lf 12013723795) (lf 139654889193596) (lf 12013723795) (lf 12013723795)) (lf 3959840787) (lf 14698569875) (lf 17114816731)) (node (lf 10805813403) (lf 9224227823600260169882) (lf 68725718556749) (lf 3482023)) (node (lf 1351717) (lf 35738221944865) (lf 6778806307) (lf 3457381)) (node (lf 102816082649251) (lf 127557309087940) (lf 7449976875) (lf 105565196386356))) (node (node (lf 117110136316053) (lf 99517816152213) (lf 680007) (lf 141304224522429)) (node (lf 4228112407) (lf 95509714830349899919622172) (lf 139103322218653) (lf 3277077)) (node (lf 125906229469349) (lf 106115557105825) (lf 13134550210374361710628) (lf 3539315)) (node (lf 12684992683) (lf 119860593516738) (lf 138554371768492) (lf 1523770))) (node (node (lf 10604437650) (lf 106115288703129) (lf 1794139) (lf 141304358887615)) (node (lf 53330676293661) (lf 139100905971869) (lf 140202833862875) (lf 3391797)) (node (lf 96218610196643) (lf 13624729795) (lf 61029808365607) (lf 3359103)) (node (lf 7449600047) (lf 6375989319) (lf 811059) (lf 126458065109076))))) (node (node (node (node (node (lf 141841429446674) (lf 123159932829786) (lf 141841429446674) (lf 141841429446674)) (lf 11745452199) (lf 14966989007) (lf 2023635)) (node (lf 101715631349909) (lf 106115288604825) (lf 12765570287955625000986) (lf 140203773386943)) (node (lf 123705863954585) (lf 9298023808193998979228) (lf 140202699612319) (lf 3408183)) (node (lf 126455112851618) (lf 1613893) (lf 13208364209366475784230) (lf 3539327))) (node (node (node (lf 1695903) (lf 138553766936676) (lf 1695903) (lf 1695903)) (lf 105564995961000) (lf 5704933443) (lf 141303956299961)) (node (lf 120409073868947) (lf 105016045559963) (lf 9224362949183415074970) (lf 1157564759124213952)) (node (lf 6644097059) (lf 140200686117039) (lf 141302345375905) (lf 3424597)) (node (lf 128105521225897) (lf 6912860231) (lf 66527500738601) (lf 105564391079976))) (node (node (lf 29138736029715) (lf 12550824083) (lf 46734814781461) (lf 208915598770268)) (node (lf 12684894365) (lf 33539064504349) (lf 139103322218715) (lf 3195149)) (node (lf 55528894308389) (lf 106115691421881) (lf 811043) (lf 3457383)) (node (lf 3288703019) (lf 1663051) (lf 1941613) (lf 126455917625396))) (node (node (lf 954862087519273109) (lf 846777897163571348) (lf 1540282755110715414) (lf 1139548160517701820)) (node (lf 12819112095) (lf 103916399665325) (lf 1826911) (lf 3277089)) (node (lf 1026919682631049378) (lf 9445602264933595545776) (lf 130307497681061) (lf 3449251)) (node (lf 12684992677) (lf 13758980293) (lf 8523735119) (lf 119859653066816)))) (node (node (node (node (lf 13020446866) (lf 136354072559706) (lf 13020446866) (lf 13020446866)) (lf 16040452263) (lf 16040714443) (lf 2056371)) (node (lf 828746454143238280) (lf 864792845361676440) (lf 138003676373211) (lf 9408965512754617893054)) (node (lf 123708011454621) (lf 4362592303) (lf 1144037465621381278) (lf 3391803)) (node (lf 26940786663461) (lf 14295802051) (lf 128108608413863) (lf 105563317338136))) (node (node (node (lf 1812111379) (lf 138553901154406) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 679955) (lf 1153058410315186360)) (node (lf 2214830107) (lf 105015911276699) (lf 68725987057755) (lf 3187075)) (node (lf 15235063971) (lf 864796144299262110) (lf 9445746397716005126304) (lf 3440987)) (node (lf 8560118009301034123400) (lf 127007486173379) (lf 136904835915945) (lf 125355600674856))) (node (node (lf 10182981046451145187346) (lf 33538661834773) (lf 117112149942421) (lf 1711436585126035516)) (node (lf 14832607389) (lf 35738221977645) (lf 121510733455517) (lf 3162383)) (node (lf 95119098552483) (lf 106115691389089) (lf 15504007363) (lf 3285391)) (node (lf 4094042157) (lf 5302214723) (lf 8389501005) (lf 139650057355316))) (node (node (lf 2080579607) (lf 3422871575) (lf 991329) (lf 210015244632126)) (node (lf 14966579355) (lf 139100906021021) (lf 69825498701903) (lf 3162407)) (node (lf 56627600613411) (lf 9445602263833815416992) (lf 130307497435301) (lf 3219847)) (node (lf 3288719403) (lf 14832771277) (lf 140203773452495) (lf 1572928)))) (node (node (node (node (lf 147339658756124) (lf 126458870415456) (lf 147339658756124) (lf 147339658756124)) (lf 35737416622121) (lf 8781650092566125297862) (lf 1126035161941164210)) (node (lf 50031738724379) (lf 1531963) (lf 121510733373595) (lf 141304358969569)) (node (lf 1008911880453079196) (lf 8523341883) (lf 6510321697) (lf 3244351)) (node (lf 10920940892388331929608) (lf 125908377182403) (lf 8781695141208057757862) (lf 125354526933016))) (node (node (node (lf 10403094675) (lf 2080894) (lf 10403094675) (lf 10403094675)) (lf 417827) (lf 14295916739) (lf 17114833147)) (node (lf 4093878293) (lf 9224227824150620029082) (lf 68725987057749) (lf 3260675)) (node (lf 12013887651) (lf 1144019321196232862) (lf 6913040483) (lf 3375461)) (node (lf 3959775267) (lf 13356277897) (lf 15638241449) (lf 138549740404776))) (node (node (lf 117110136283283) (lf 11363464594523139899412) (lf 117112082825364) (lf 139105067180221)) (node (lf 2080595991) (lf 68723839311901) (lf 139103322218709) (lf 3490067)) (node (lf 125905692565667) (lf 141300197744801) (lf 59930162520101) (lf 3424627)) (node (lf 7315365933) (lf 120410282221763) (lf 139104127590605) (lf 123157785346106))) (node (node (lf 87421443301523) (lf 170428463366166) (lf 6510256153) (lf 141304358953199)) (node (lf 8191210140627843104918) (lf 139101174472877) (lf 8523604047) (lf 3178801)) (node (lf 6912532515) (lf 13624713411) (lf 1062975421309026468) (lf 3441021)) (node (lf 7449468971) (lf 15906611405) (lf 131407076245678) (lf 119860995244116)))) (node (node (node (node (lf 13691617436) (lf 139653010145376) (lf 13691617436) (lf 13691617436)) (lf 106114751783081) (lf 123159329751244) (lf 139654621749478)) (node (lf 120407194837147) (lf 11584834534455803985946) (lf 9224371956933029675210) (lf 141304224751809)) (node (lf 2885984291) (lf 96114251527134608856825886) (lf 123710025113761) (lf 3522881)) (node (lf 101716168335497) (lf 125908377247941) (lf 1908841) (lf 138548666662936))) (node (node (lf 12013756563) (lf 12550840499) (lf 981901281160872082) (lf 17114816699)) (node (lf 10537361557) (lf 1548349) (lf 68725718556701) (lf 3547567)) (node (lf 29139809902627) (lf 1441187619047702576) (lf 843875) (lf 3539301)) (node (lf 95669055742114) (lf 114362498449544) (lf 7315677227) (lf 116560312827956))) (node (node (lf 117110136348821) (lf 103916265447589) (lf 679959) (lf 139104127525053)) (node (lf 6375596055) (lf 106115557187765) (lf 139103053717709) (lf 3162395)) (node (lf 125906229502117) (lf 141300197728433) (lf 13134568224772871192612) (lf 3252619)) (node (lf 15906218155) (lf 1679437) (lf 130307430383788) (lf 136351925076026))) (node (node (lf 1253401) (lf 136902151184565) (lf 52233044189211) (lf 141304358756543)) (node (lf 53330676293657) (lf 7084401006900703232156) (lf 123710025195679) (lf 3424565)) (node (lf 127004935774371) (lf 14161600707) (lf 13208364209916567371846) (lf 3383707)) (node (lf 11879702699) (lf 7449731143) (lf 679987) (lf 1736788))))) (node (node (node (node (node (lf 1335443) (lf 125358956118106) (lf 1335443) (lf 1335443)) (lf 12819226795) (lf 16040730831) (lf 2023603)) (node (lf 101715094446217) (lf 136902151184553) (lf 12765561280206010400794) (lf 9445881521099734106334)) (node (lf 123708011454623) (lf 1564735) (lf 1144037465621479630) (lf 3424567)) (node (lf 126455515512999) (lf 55531042021443) (lf 135805726957799) (lf 92369177608216))) (node (node (node (lf 1695919) (lf 139653278580836) (lf 1695919) (lf 1695919)) (lf 105564995944616) (lf 5704933395) (lf 136905775456441)) (node (lf 837756402579759250) (lf 103916399648923) (lf 9224371956382669815962) (lf 1157564758855778496)) (node (lf 11208532131) (lf 140200686117023) (lf 1153045214564942032) (lf 3424599)) (node (lf 6789194545579406164104) (lf 13893165251) (lf 136904835916005) (lf 116559507521576))) (node (node (lf 46732801122323) (lf 837768498751226002) (lf 6241820693) (lf 208915598770236)) (node (lf 14832378013) (lf 68723570860085) (lf 123709890977949) (lf 3244301)) (node (lf 55528894341157) (lf 106115691421857) (lf 15504023779) (lf 3391851)) (node (lf 3020251173) (lf 50033081294923) (lf 8389501029) (lf 1474612))) (node (node (lf 1237015) (lf 828761849185206420) (lf 794709) (lf 1153060608667254972)) (node (lf 14966595743) (lf 103916399665309) (lf 6510338139) (lf 3178789)) (node (lf 1026919682631073957) (lf 9445602264933595545760) (lf 130307766132933) (lf 3473785)) (node (lf 15906218149) (lf 14832738507) (lf 8523735087) (lf 123158187999296)))) (node (node (node (node (lf 17716936713) (lf 138553095848026) (lf 17716936713) (lf 17716936713)) (lf 16040583343) (lf 14966972615) (lf 1859795)) (node (lf 828750302635278472) (lf 1116998273120764072) (lf 122610379350171) (lf 141304359002361)) (node (lf 123708011454617) (lf 4362592287) (lf 1144036915530023070) (lf 3440955)) (node (lf 57727649128485) (lf 15369543875) (lf 135805189808295) (lf 116558433779736))) (node (node (node (lf 1812127763) (lf 139653412798566) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 6107586627) (lf 140754200477880)) (node (lf 1946378261) (lf 105015911211163) (lf 68725718605909) (lf 3195139)) (node (lf 11476983971) (lf 1144019871287689390) (lf 1153045214564843680) (lf 3277149)) (node (lf 8560118009301034107016) (lf 126457663250626) (lf 15638257833) (lf 126455112319016))) (node (node (lf 99516071190675) (lf 1387141674136125476) (lf 121510330671253) (lf 1711436585126035516)) (node (lf 2214846491) (lf 35738221977629) (lf 139103053766861) (lf 3211535)) (node (lf 99517145063587) (lf 141300197744825) (lf 15504007331) (lf 3482023)) (node (lf 7315267629) (lf 6107521091) (lf 8389500973) (lf 105565599039546))) (node (node (lf 204823) (lf 170428463464486) (lf 794649) (lf 210015244501054)) (node (lf 12819095703) (lf 106115557138605) (lf 69825498701855) (lf 3408169)) (node (lf 3154452519) (lf 1597507) (lf 1062977070778040516) (lf 3375485)) (node (lf 3288719399) (lf 15906513101) (lf 140203773452463) (lf 136352327729216)))) (node (node (node (node (lf 1417373) (lf 1835104) (lf 1417373) (lf 1417373)) (lf 1369121227842879528) (lf 14027448525) (lf 17114800375)) (node (lf 50031738707987) (lf 33539064487979) (lf 122610245066907) (lf 141304358969537)) (node (lf 1008911880453062808) (lf 69823216705583) (lf 123710025212113) (lf 3375425)) (node (lf 97318121824421) (lf 14295867589) (lf 9076843046387410583718) (lf 126454038577176))) (node (node (node (lf 12013707411) (lf 138555109113976) (lf 12013707411) (lf 12013707411)) (lf 417811) (lf 14295916691) (lf 16980599003)) (node (lf 6241361941) (lf 9224227824150619963546) (lf 68725987057741) (lf 3416479)) (node (lf 15235113123) (lf 1581121) (lf 827491) (lf 3391845)) (node (lf 102816082665643) (lf 15638077637) (lf 16712016041) (lf 139649252048936))) (node (node (lf 99516339658901) (lf 1387141674136010772) (lf 990909030104334484) (lf 141304224653533)) (node (lf 4228112411) (lf 68723570810925) (lf 123709890928797) (lf 3178773)) (node (lf 125906229436579) (lf 106115557171361) (lf 13134568226422340206660) (lf 3473779)) (node (lf 11879686315) (lf 120410416439491) (lf 139104127590573) (lf 125356808634426))) (node (node (lf 10201784466) (lf 1396149972701069334) (lf 8120868889) (lf 141304358953151)) (node (lf 1318945) (lf 139101174472861) (lf 8523603999) (lf 3260721)) (node (lf 6912598055) (lf 14161584323) (lf 1062977070777794724) (lf 3473789)) (node (lf 4228243495) (lf 8707854109071898132676) (lf 139654017433774) (lf 123159530176596)))) (node (node (node (node (lf 647215) (lf 126459138850916) (lf 647215) (lf 647215)) (lf 106114751766697) (lf 1728595) (lf 2039929)) (node (lf 120409073885339) (lf 11584825526706189451290) (lf 8191345281055680184474) (lf 141304224555201)) (node (lf 6644080675) (lf 106115691405487) (lf 141302345490593) (lf 3547567)) (node (lf 128104984289445) (lf 1026937276964839618) (lf 66527500755045) (lf 139648178307096))) (node (node (lf 14161240211) (lf 12148170915) (lf 1744981) (lf 16846119099)) (node (lf 12684861595) (lf 35738222026805) (lf 105180088500219139439820828) (lf 3383707)) (node (lf 55528894275619) (lf 1441187619047702560) (lf 6913024067) (lf 3359079)) (node (lf 102266259734699) (lf 127556637982856) (lf 1630363545496207434) (lf 119858847760436))) (node (node (lf 810733705035423890) (lf 103916265447573) (lf 778263) (lf 1153060609606910172)) (node (lf 6375858207) (lf 106115557187757) (lf 139103053717661) (lf 3195163)) (node (lf 810742502202319010) (lf 141300197728417) (lf 13134568226422339960868) (lf 3375481)) (node (lf 11879686309) (lf 6241755205) (lf 138554371571884) (lf 138550948364346))) (node (node (lf 18143619768341) (lf 101716973658265) (lf 51133398278171) (lf 140204578824415)) (node (lf 10625756950164884652056) (lf 9298023808194401697964) (lf 140202833862863) (lf 3473717)) (node (lf 127005338443943) (lf 15235342531) (lf 13208364209916567371814) (lf 3408255)) (node (lf 11879702695) (lf 7449862223) (lf 203416228479026) (lf 136353669906516))))) (node (node (node (node (node (lf 1597587) (lf 126458467762266) (lf 1597587) (lf 1597587)) (lf 16040452267) (lf 13893198023) (lf 2056419)) (node (lf 101715631349897) (lf 136902151184537) (lf 12765570287405265141786) (lf 9445881521099734106302)) (node (lf 106113677893785) (lf 4362592315) (lf 1008928926708908190) (lf 3473719)) (node (lf 126455515504802) (lf 55531042086981) (lf 131407277777063) (lf 98966247473176))) (node (node (node (lf 13825851550) (lf 1884262) (lf 13825851550) (lf 13825851550)) (lf 1466419) (lf 745555) (lf 141303956185273)) (node (lf 981871590655615122) (lf 103916399583387) (lf 1810525) (lf 1157563659344150720)) (node (lf 11476967587) (lf 140200551866543) (lf 1013431976714698912) (lf 3359067)) (node (lf 8560081976655523119240) (lf 15503777987) (lf 15638257893) (lf 119858042454056))) (node (node (lf 46732801155093) (lf 1482805) (lf 12544200348022960848916) (lf 208915598639164)) (node (lf 12684861589) (lf 68723570860077) (lf 121510733455565) (lf 3260685)) (node (lf 10773132750418941878306) (lf 141300197744829) (lf 15369789635) (lf 3441003)) (node (lf 7315234859) (lf 50032947060803) (lf 7315693645) (lf 136351522422836))) (node (node (lf 1677910035) (lf 846776247694688404) (lf 991317) (lf 2089087)) (node (lf 10671579287) (lf 139100906021045) (lf 69825498701915) (lf 3227941)) (node (lf 1368103) (lf 9445602264933595480224) (lf 130307766132901) (lf 3539321)) (node (lf 15906349229) (lf 15906480331) (lf 69826438291535) (lf 125357211287616)))) (node (node (node (node (lf 11342651529) (lf 139652607492186) (lf 11342651529) (lf 11342651529)) (lf 8781505959783715651750) (lf 16040714439) (lf 1859763)) (node (lf 828750302635262088) (lf 1116994424494424216) (lf 121510733439179) (lf 141304359002337)) (node (lf 864779649745649816) (lf 8523358271) (lf 1843297) (lf 3522875)) (node (lf 10920940892388331929636) (lf 117111747289283) (lf 9076870068535266394310) (lf 119856968712216))) (node (node (node (lf 82814444134824463330082835) (lf 2031736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187603) (lf 6107586579) (lf 136905708339384)) (node (lf 6241361947) (lf 7010609527555859234970) (lf 68725718605901) (lf 3219847)) (node (lf 12013854883) (lf 1144019871287689374) (lf 1153045214430625952) (lf 3318163)) (node (lf 1400875) (lf 14027382981) (lf 16712016101) (lf 1376296))) (node (node (lf 117108257235091) (lf 1387141674136125460) (lf 120960574963908) (lf 141304224768237)) (node (lf 4228128799) (lf 68723839311925) (lf 139103053766813) (lf 3244303)) (node (lf 125905424130211) (lf 106115691323553) (lf 1035953273856082082) (lf 3359091)) (node (lf 4094009381) (lf 12175256455500821782594) (lf 68726792429645) (lf 116560715481146))) (node (node (lf 188435) (lf 170428463464470) (lf 991257) (lf 1720444884026638398)) (node (lf 14966579351) (lf 106115557138589) (lf 8523604059) (lf 3457321)) (node (lf 56628003282983) (lf 6644392003) (lf 1062977070778040484) (lf 3391869)) (node (lf 4228259887) (lf 14832738501) (lf 139654017630414) (lf 138551351017536)))) (node (node (node (node (lf 1679517) (lf 136354475212896) (lf 1679517) (lf 1679517)) (lf 1369129474381430828) (lf 15101206735) (lf 16712130791)) (node (lf 10404224882845128286226) (lf 11584834534455804051498) (lf 138003676356811) (lf 141304358772929)) (node (lf 1335331) (lf 69823216705567) (lf 141302345490653) (lf 3408193)) (node (lf 128104447402149) (lf 15369609413) (lf 9076870068535266164902) (lf 1245208))) (node (node (node (lf 10403111059) (lf 139654620758136) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 14698569923) (lf 16980598971)) (node (lf 6241624093) (lf 9224218816401005428890) (lf 68725987057693) (lf 3449251)) (node (lf 8338730055520019054755) (lf 35738356260913) (lf 6778806339) (lf 3424613)) (node (lf 102815948431523) (lf 15637979273) (lf 1117020816129425576) (lf 102266661453876))) (node (node (lf 117108525703317) (lf 101716973740181) (lf 120960574849172) (lf 141304224653501)) (node (lf 6375596059) (lf 68723570810909) (lf 139103322218701) (lf 3227925)) (node (lf 99517413531813) (lf 141300197728441) (lf 13134568226422340206628) (lf 3506547)) (node (lf 11611234469) (lf 113263389532354) (lf 138554371768524) (lf 126456320278586))) (node (node (lf 10604445847) (lf 106115288703145) (lf 8120967193) (lf 141304358887647)) (node (lf 53330676293663) (lf 139100905971885) (lf 123710025195727) (lf 3375413)) (node (lf 10847144907794660253730) (lf 15235326147) (lf 1892455) (lf 3539325)) (node (lf 7449468967) (lf 1695823) (lf 811091) (lf 125358553464916)))) (node (node (node (node (lf 148439304618014) (lf 1867876) (lf 148439304618014) (lf 148439304618014)) (lf 97318457409704) (lf 696403) (lf 25233924200)) (node (lf 120407194820755) (lf 105016045559987) (lf 9224371956933029675162) (lf 141303956119745)) (node (lf 2886000675) (lf 106115691405471) (lf 141302345474257) (lf 3162443)) (node (lf 101716168319113) (lf 1630279) (lf 57731273498665) (lf 98967321215016))) (node (node (lf 7748434236364146507923) (lf 12148170899) (lf 51132995625029) (lf 2072701)) (node (lf 14832345243) (lf 68723839311931) (lf 123709890978005) (lf 3178761)) (node (lf 29140078370853) (lf 1441187619047604256) (lf 6913024035) (lf 3408231)) (node (lf 102266125508770) (lf 127557309087880) (lf 1630363545496207402) (lf 123157382692916))) (node (node (lf 954848893111279762) (lf 101716973625493) (lf 581655) (lf 1153060609606910140)) (node (lf 10805829787) (lf 106115557187741) (lf 8265136760400524181660) (lf 3244315)) (node (lf 1026915284316102818) (lf 141300197695649) (lf 130307766132963) (lf 3408249)) (node (lf 12685025453) (lf 7315628109) (lf 1957999) (lf 139650460008506))) (node (node (lf 1677910037) (lf 136901614280873) (lf 52232909905947) (lf 140204310388927)) (node (lf 123705863954589) (lf 9298023808194401697948) (lf 140202833862815) (lf 3522869)) (node (lf 127005338427555) (lf 14161633475) (lf 13208337187768711561254) (lf 3441023)) (node (lf 12819243183) (lf 14027448523) (lf 2056439) (lf 138552693194836))))))
set_option maxRecDepth 524288 in
private def p2457713 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27ce01081ba93e30b8432f49ef8b6a18c24f6c5b5107527ae093816293d304bc09682b093cf12ac32149e591fe19123b7c7710ede19124f1c0e100f127860eb82b093bf05cc29f857c93bb106429349db85760d8a4ecc0df017204424ebc00f122d275621387f28bb30e5c2b645d78bae00642ec496f807a25ba4e9c23106260a624e8c017002a176a4e7c4310992198449589cd8936079c05e886b0035272e2a2832f87521652196c32f00420cb2466c4f50cd91d0646687409393221c12649c789ba136c00d49c589ae136400d49c3802e006417d48918b3a187c448857e9383099413080c700bd26fe118830704d91d463a885fc937b053c2b74899828622644b6437f893e12841bf83d68d971da43654899913209324ddc37307ad26e62618988936f08ac126495b811a256c04749b58e0e09b24d9c68d0c2a26424d8c22910b926be12f85708e471d8c3914847908e155a39bc7630e6d26b634a862c92d714cc2cf896a935714ec2f0892e93531dcc382826e934f00ec05249a5860a19aa4d1c9930cd926861228612911717f4334888b0ea5267e4b18668933b16a4317499b861e24c24ccc6ef132f1dcc3b0c7630ec2187a4cac66b1327225430f49918c661a124c7c3090cd5263629a85568d9f1b3c00f498b8716114a4c4c4c91075261e0dd82b4930b001c051895093070b1432349818c8e050c3bb88a1049925fe11d82b292fb09040dd497b91fe191a4bcc64312ef23fc3344975845209324b8c04112e125ce18285df0d0d25c61c1845292df2574309496d828621fa4b5c1430ab125a62e1855492cf0c3c47b826d12cb1dfc382c7630e09258e3bf89618ec61d024afc5a90c5124de49b826d0ea21dc4381474f8eba08a435ec6bd0e9e17f24aec005000e153a4adc03100f1256621c80a492af177c342486590ca155a4aac635098619823bcc6bd0ef223da4a9c5db0cc525461eb84a491530c24454494f8c66197238dc54f0c251aee35d871a929b17842bd494b860e2526118885c928f18ec3434945908e24e24a1c4e90cd1211e4238736928317842be493f84da062c19d493d88521aa249dc5c50c9524e62e28644926f08c42fe493584da233438246c38d86007a499c06d04e124c6114826e925f05c42be46c184560af412646ab8d82004a354c6ab0d5124b62e2864287930b3c32341b3808e093a0d8c1b10366120c2408093012a0f341e488568e3f1da438f42ff86e60f8c1ce42fd85fe005417e492b8862127a494c6bd0ef2213244fc2f5113d249e1f683e90ad9249649284d70ba61972492c8bd0cba197c26c889e92471a14344832510f124861f7839c923b24642e985d51239247e2a28570923b216400d891b85ea198248cc65d0cbe0bcc42cc4cf10b1245e141810d01192456178826292270ea42c749118c1a114a478c7650c3d1bfe37f88f10c3d243e187889690c7079400d473590c61cd2486c75f0c3d218e431861e9217003c04649098732115a483c31311a92416187866a920714c40b3859092030a0431648ff91261db247ec5af0c5d23ee35e877911a923e627488f7861e19b2392c7630e4923d60f1826491e70afc14c48f18d761d9a477c23b05b60982476c2c5053123ae05182b891d30bc433046f18d761bc244bc8970c3d239e2f3866891cb224c39948e38b6a18ba470c8dd0c8d237e1cc856c91bb211c37d48db8a6615ea46cc5330afd235e29d857c91ab13a433648d38bd61a12388c209004d0b6638882d891a309ec31646f98ee21be2467c7710e692336445866a8b0717842c14715872a113a380c7010ef61c5235bc6b70ec11b6e3b486da8ed7178c33546cd803e026436686dd8ed61b72464c8c90ded232e2f0866891931af43bc866c918f0b9c15948c58736006a377c2bf0c8d1ae635c86ee918717f437b877b0e9d23062d78628917f0e3c22748bd8baa006a45dc5ab11730a1431548b78ebe22d63b8876e91671a7c31448b1909e1bda457c635093d22b62da889a915716d431448a989ce19b2453c5df0b21228e21888a2914b16d431548a3897e127a450c6bb0dfd227e179801a913b1a6c31647218ee21c8244dc27f0c5d226639c86fc912f1d7435e8779111122563ae88938ef61de2448c73d0eb9223e2558646911b0a5c384c6bd0e11222e3b1877e91131784335488790c61be2442c6330d220bc432f488384560b14126473d8ef61cf2440c3ef003521fe299855690fb1854349862c90f70bb400d486b87ca21aa03ec2290ef21dfc35e86b70dee1c54382824f067a01f41374879881e21c243bc5ed081e009a43ac6170c2521ce29a85c50b7921c6106802690df0f9c0ed801a90db06e415c486b87ce1972434c611054a127a433c5490c25219639a88638ee21d7a383c7070e871d343a1417582e605d4356c6ad0005218615980f1093d217e051849e8e731ae439c485d80da09ba42dc17104d919ce32f86730c251ad635a86f9049d2156001814510a92166266801a8d871b34357c0130d5e1b0a354c6a90005215e001885580261aa43b486c090a709b4428c75d109f1dec380484d862619aa425c2cf0c890e061d283d507011ab600f86ad0ed61b32424c6cd003d211e35b8772908b01642294843907621061cc844e907f20bc40f859d104d20f62358810907720ec233846b0fe920ee3fe8465102d) (q (ReplayFast.packedGroup 6 0x1042284aa1800611e4550883909d21ecc50e822b0efe1c1453787ef062629dc137882b0c2e2984036879a94df1e0c35d877d0e161dfc37d822b06120af45374aa195421fea551c1f30d99273631a86610cba273424f4aa18526273a54fc0bd018e128c22a8a9d881226ea54bca970531273e31a84c90cc219740f38431139e2a64063801b10d6128c54dc03314512a6621884c908a12a5e3698782858308ac16048b191621d62212c423084a1aa2221c559088609423e8c7830d761dfc38286fb04561f420d8c421095206c254ac0470f092a4e5438727085f10bc3584a918612268a547c18b14812a3618b866c9517050c4b8c8cf0df215644b88250951324a43ae4a878a822a1621687269507264c33446c1936e04e42b7418d8d82063419d4a818ae215b40f2815c85830b0409f824c8e3f1c7c3554a7f8cd229362f088268007000c41d8a4d14fb206c232880094e706c414b4a4d949a290c115895f14e6107c232888b102529ce3f987f9084e222a2e3c22b05260a1c3f18a2306260af43bf87830df61c1435d85c68007000c52188c914e61ecc41c895f14f729dc4154a798d761e0a53bca1d062605c44b28a4094eb05c45204a73873216bc31486010c0615c42b689250ba6218a538c2870c6129be127829914160cf4055802b019a026402586d70dbd29b60b88582911714ec2f0888a94d71b540254a698b4a295630b862894a3206451ec46b106924fe41b846b10352326417880588d62052282c54511bd000e52180030f5620443e08825100a08ac213883d104228743bf87830df61c1436386bb0a0a1f9c3e8c309057a171e49f89b68a0b14ec40e861714c20c5623687928007141414988c900061f44521822b0a6a294440787a71016050c2d18a3d0ebe1d7446786f91126155c126866d0cd2178c2e385c905860c5c18a86c294a308ac21386bd0eba294451e883694a308ac2138a548007290c21e8a51101e1e9c3de8143045614d450e877f0df61c14363842908560c4c136826f136e09440b4806d0586012c00186d894a3109c528895f0f8614cc3e58a6794ce2872528c42714a220ca4afc61712bd299e3bf82310d8d299604a885694931b5c00948c994920c144648a5b10760c145328a5794ae1fda532c61514ca1e943fa87f30f7611b4213822b0f1a18b429a82870d7a1f8437b875894cb185420f84650f521efc11586290a6a16a439388130e06216a531c53b1039293e11887269193296c41d8a43119220043fb87f30f7619b42138a4e9193290c4644a61850e18b252fc5350d8d232652b841f08ca1ea446487be949f293c3be4a499076292430a86890c6629763ff8465103129265248a5b8fa611943e74a59948a025a524ca49149b1eec525c4650f7d29261158a43149620043fb87f3084e29345244a4b9496295e23288109497292c52b84650f51295e2108a43119308ac23484650f22206c46487e5050e18b430b88130a66295650e8a538e4e1df2528ca49149f08ac526c5350e4d292e232880294931df450e4a478a761c9a464c30911921d62522c6dd10911d6615e87589487290c27484ef1005290e40d84e5101d2906118826c947f100c20683be947b187c41e85a308d61ea251dc05b05de098a51cc81b0956203a51bc0e5022128d61cd85729467081c1058136946305fc2cc4a2f81de01da516c40d0759250629d8940944728745114a27944e28ae2e28824945303ac0524a2794422092512c5350b8a1552511c8f70f99288629a8554943f171440f4a1d862619b2284c0210a15141628480230a09286e1ca83ba94330e2c1dd487f913221fa50bc0ef00f128562a5858e930b08f4309812b04c12266235846f0f211d4e3a988990c85249622980c9089d231e11f84350c25226632282c50f7e12ac3de4763800a08fc3b1487f902e11b43cc47d18f7e11ac3e3477b91ba19123b8c7270afe118623082708eab049c3aa47698286220a3b1c0530eb7099413181e302bd1d4e3a986428eb308ac0a1824c8eaf0c1c19d475583ae05723a9c7d309561f420a0c14110fd1d462cf88988e971a7449247318c7a2612394c637118d007e3a5801e8d671d2c35940038e96000a37ac74b0de91ac63ad86b08dcf1d6c37346d78eb61b5a375c7690dd51b1e3b186c68e4f1dc43a8471d8ee21ca2385c7710e151c3e3bd87268da71c74387402f8e6200ba2fec7590bf91b463ab85fc8d8f1d4c2fe46c58eaa17f2017c6d3005d007e368801e80271b1400946b38d8e004a001c6b300051ac635880029427166c2d087af02b20e642b8860d0a8e1524005805308aa183c13380cb0aea079c1f9801a8ce718cc339496f807625ba4c2c4391309210e30e8842912314cc44845838a76160a508c6370cc127be14489ee941f0a2445249cb8b4e272a45cc5b11171242e144890a918f08ec463496d8b3e25b2434c60b10d127ae0eb89ea93e31a6c4f84a0d84f623ba4ddc3e31375282e07d833c9413032c2708a0780320c0a502c28513dd27c631b89f0932b16ac317474d860a26523a4c74d0e91280e007808e9177185c45d4a01850a18c237dc7630df51d163b8874493ff18544a3476f8ede1d7a365c6cb003d27f60ed81ba93f712dc16b864683f307e40fb826c8e5f02d412746c980261cbc36449f98c220aca4fbc4ab0fe527d63fc85e11001) (ReplayFast.packedGroup 6 0x23543bf8a6f0e0a1fbc397879b050e09b40b8882b0ea7185c4ce472f8456217237ec3130006232434d8479087a235453787ea8dc728a425146db8576093a25bc4b709351b6620f888a8c830c242f2c2bd1415063615e818c8bc7178441544b781d6128a00fc01f0dc50f2e4dd84a2878f02ec019805c858716840b8861f10a229020b6c4511256126c035c0bb006602941b983e300460f5a033c22b05861cba021c3df0d5d000e00180430f961e7c3df80670f7a12ac03583c70efe1df4382880a80d7292c3dd879f05261f1c1e3877f0efa1adc45a86d90ea5019e02180030f961efc3cf84790f1e1bf43bf877d0e0a258445a870b0e8a202c25a84b704620c4c0e386af0d561b6c40b826f148201ac03385e502d205b414c86a9109219042a085e3079616f240bc2310626205c0e3c2c70c8a071c14b48178f0e0c4c25b84b50d561b6c40b862d0c62185c2cd89ab0f85205e118828704de1ee42f288f2901722d4377880b06262522405c7b90f0e298414386170c6208c418987c302e209d422d87270b5e14cc3e041418ba205023c7c0430006292c3dd86fd0efe1df435b88b51016129c3e384310f3e187c2d1878e90171f1c3cf86430db3170c36c861e8dfb010c37e87ca85370a5c14d823901311e3e42087c08dfb241c3df46d98b36168c2d087c10a0a1f0a275c5a102e2214c30f43c78f7a1efc2738a1c80ff0afc5054043800613ac02187b5058a28e44c1876d0e1208ac37e880f0532024c04a8ab70e1e1dcc38286fb136e0b04127813b14860f1c03f826e878f012c36a86d90d521acc21383c709011bf63da8ab7100228e44c187730df6206c11582c5049e1da4020882508d620dc37e846d0f391bf655f8603060e29843f845c7896627da021c4eb0006010c3d487a708f70c4c37e404389d608ac00182c50086200c18985c70dee228438488930eee0a64336847b1305171e18985c7058a26dc1608769027204ec408880b100608ac16282930ea6260c2e183df0962004c521866d084e1dfc3be86c70e1614c414c856f012a1694358853d1025171e401822b058a205c37f88111076202c4c1878f0dee1c242e3480b8eda224c521866c8f1f0b14115824f008226dc09c82930ea6260c2e184a70f1e187c2cd84510c1a15ba3c7c75f0eba1c2c2e3c893053211ec33644ed8732247a021c4eb00060c4c37e846b10161bf455184ed04560b1414985c70f1e010c336877f0efa22d4385875315360a5c20e85bb0d8d171e47d86fd15462a6c56086030b8e18b24b5c0c5011d13b611582c506261bf43f984b313061db43848893052e19ac336876b03e613b455a46fd8956139c4c186cd91fe19b22f2c0d3005a0262275cab309d6200421887b50456000c16285e50ee61bec1278769104a010455f88008bcb20043da84310bca20dc16289830d9a1bf439c8801094e113c1c1884112be20944b5882c8d9b129c1158aa48bcb200411582c50dfe209456182c50dfe209455c880089d72acc23c800309d61ea4189822b058a22343b9876d0df61c24449824f053219ac336876b015a00ac2f280d70d99223611582c5130619141ef888d158a02bc05a8299049e1bec3864ac5897a1acc3964ac38ee61bec1278041157d2ae64c184a7108113ae001831309d608ac1628aa309d219b43bf877d0df622d438589b713060a5c0e2811b096a2aa600986e71272052254dc22b058a260c25384e9153619b2551c22b058a2a8a275c22b058a13ac551c9fb0ee61db437d8709155113ae23c822b058a13a4336877f0efa1bec38288b50e1609bc4c1829901a612d455c404389d613b411582c515821dcc3b686fb0e12224c1278299052e19ac0218aa2958313ac276822b058a260c32284b5111a1abc42485e50cd61dfc3be86fb0e162ae414c488d84562232524ca4900952afe1cc8452957b26dc160813b10ad2aee1c9844e957308ac160824f0d6600ac370809895672acc55bc46510352ace001831315662adc11582c509ea19b43bf877d0df622d4127844513052ade3d48479157208ac16285e5156e19aa55cc7a908f208ac1628ab50ed62ade3bf877d0df622d43858a9f0582260c14c84b9147a1b6c3554ab584560b1400f86cb0dc22ad44c18645097212ec355888d8582071c44686f6956b08ac3b9876d0df61c2451e82988b730a5c2dc866a956712cc4c188fb91f61db251ec22b153e093c022809880070a4c0018a3d0f92292c4e787ba85eb18d4264865d0cc210c417a89cc9563185c2cc4aaf8c6a198432f85d510b128f651e88148fa31fbc18487d111a928f62328a3c955b1af4399855683ef07c40fb818e95572a3c36f49198c6a2462511c89314452a8631a84cf12352a3e21186b08deb0cec54789b68847108c10ac5410d8d0076184801d0cd907ae15e80f7067900763bf86fb153e1e0c35d877d0e1608ac18482bd03d60cec14c824f003a00ac04c86e10dea085254fc22b05862916024824e83d71e0c35d877d0e161dfc37d822b06120af414c8297049e0cec015809903d6291251ec00315422a7c51e4aa9849e02b414c4a9f8ff61ebc31a84c90cc20aec1498a9f105e1bfc48e881e8dff050c2d186ff136d2a7e31a84c90cc219740f3843105f62a7c4e64aa78286157254dcaa70efd0bd617a889f10d60fc42518a9b08a92a9e37d8aa5849e))) (q (ReplayFast.packedGroup 6 0x7b60f6833a805300a442b4af185ce099a165c4ad0c8d0726165824d03920cea577c4b313052bb61fc857a95d708341984ae9859e0c3c114877f0f061bec38286bb049a09b40c58ae68d9b12b427786cd07912b9e167833a948b0b345224a7382e229ca572c69f0c610c660c0859881b70c6413780db0cd92b8e2e78aa715c30f743214adf8056025a56ec53510c92b6e218845495b3139c3368483060a02441594a6f80da011c5374ad784ca0d0e1a1826695ab18543434ad3869614a2568c28710f92b3e30186090d092ade0108ab6959b1a3c4c84acb8c1618141908697159313e43444ac78d3a1982561c045049d2b06187826c90cb168c0a188650c3d278e4f1808a8ef71dec1274abd8d3e234255cc4ef11ed0386047808b01c2044a3c7c3bd0f1e0f0255bc0230be52ad619086950d112ace35e876c955710242514aa581ca044a4c6c6050c5905160a2898c95470a04356c05904c50e8e1bd840107590e861d083a30d592a6e17b82f90035220632f865d05ee0be44404a9385d20bac4e3801b07e21972548c9cf0992198432e82e905d60fc400d447388e62002547c4690f3929ee1b883ac94ef1c9c3814a738e7e15f2537c26f0d6b1ad43814a4b8fe20c1c3ef4a418bfe181415982b903b20c0a51ec2b303b20ae251cc97f056e08144fe4a0b82b215ba384c5310c1a1c242aa49a9861e08a44d4884a917b134c32e866103ce22f400d83ed0a4a14bc1aa89f781ca043a45ec0c3018e22f237fc6ff0aa9215609e8854933b0b542e88644923b1abc48e48ef84f223ba4a4c5eb0d1524761fc80dd1091246e228845301962312446c5670ad20fd2443c5a30c3d1c261c1844e8b73166c5414423831a1eba0f9c887049d047608e8148831b06340f986fc842b1a7c29241f392360c4c10a82c50456108c3b9876d0df61c244498883049e0a5c14c866b0ed604ec02280d703e62a3c3674423858a260c32284b9097608ac23f86fb0846093c0228abc88ff1c343bf85b8842b1fec162822b0a1e22343b9876d0df61c244498883049e0a5c14c866b0ed604ec020802b01ae07cc36786b111ba202423f8214911b13bc446491b858a08ac28783130cda1dfc3be88b50e16260c32281c7052e0a6405783df00261bec162822b1106093c09d802b0b761ac45498423158906360c687ae9223043429448bd8d32134c22b84510a5e180c1da86288deb107c3d2418d831a1bf437a88bd10621a6427182930e96130c31a85290cba198406188f383ce0bea45ec8bd1061237621884bf08a122f634f822b05260c4c45e881f028614d446e8617104e17844798a530cd5237634f822b052618b4143879711ba1bdc47986bc91bb08ac12889b70082011c15d89110ff522f634f891d0e9713bc40446f58e961bd43f5474b831a22f437e444388861c9a26cc74b09b2246a45ec69f12be29dc413418d831a1eba37fc7390d8906460a181908a0b174c45e418d8dfa141437f882f0fd60c24548866d0efe1e0c37d818c8a0b23744a485049223134c48846bf8d96003635f800c923b18d448e4949905e20c414984ef10120bd448345058a0a1bf2488c6610c121142282c82f10620c4c336877f0d6e187c2cd85a10b46209c40f846f0f2e1414483c4670ff5141626983990a0a23ee22b85d30baa015c00d48f3883e109c3fd82f51011237637e88f311ba1bfe41787eb057a1bfc40f84ef08ce202410987fa831b1aec0c64213897e084a479c8f30cda1dfc3c186fb0d6e1aec418869d105e187c0c6c18d0fd523ce18487eb11bb1a7441848a98592191a429c26f00da1e1a163c2c70c891bf637e87c482d714fc0b5857c90a3169c28242138862210207bc6af01ee084c42447d18b5e0e6448885708dfb000c41946d5883e20022a0c5410d6107be03786b0832707bc0c940fd88621324420401f803e03f2001c003102906c637d824e803b22d438140038006007418984e90cda1df445a81b088f716bc2b741eb91ba260a0e2c8dd049d06c64c1811f89661fea00ec4e90006007423d8808803b10c400182c5045628743bf877d0df622d412789830082129c22840039192000c37e87b3023e1e94274869b0f460af4184822b0cda1df4385871d052e00740d887a6803b1e8c23c822b057a0c24336877d0e160a5c3c186bb0efe1bec4db81eb038a007208fc4e9087a1bf400188c90f661a6c3d183090cda1dfc3be87830df61aec32087d10f4e08ac15e83090e160a6404a8093052e259c127811f0da9205e21387268fa308ac15e83090efa1c2c14c8091086218d4264879f8946127c54e844e8dfb232400186fd0f3e1ffc40b87d08deb0c2415e866d0efe1e0c37d87050d761bd240bc4e908e61e6c53d880b850e1d4a3cfc69b0f3e08ac3fd88090fd6202c273842109520c2415e877d0e161c74539479f88f21e7c3bf877d0f061c2c35d86fb04561fec3f58309057a07ac12789b7053200ac09d8aab14791e7e3f5872f8612235237ec6fd106210f446480030d361e7c397877f0efa1e0c37d86bb0e1608ac40487eb06120af419e824f136e0a6407c802b02761b5602586d5150e1aa2397c0030e5e2322405c80911521faa3dec3090cd91e7e00188c90d361cbc3c186bb0c821faa3c7c40108351cbe397866d09ce2022397c69b06121faa37ec8c9087a08ac23c83130dfa) (q (ReplayFast.packedGroup 6 0x29960ab82688127024c5324bff8a8a169c5dc492588a6249402e4bfd894e113a566c4fd15992f462f58bd097f70b3c19e4871882203c443846e78dce004a583c0c3021d08860d581a903ba08824ecc01b0736113a4bec1dd043d21ee5df84508dd70554132465184ca098c3ad888d039915e61f986510d3615e41b38363018a0a1c00d81db056a0ac44ec80df0486130c053457987e619440f0801b017e2c1c15981fb12f90bbe02a826283db009400d82230bae07a20e6c2ef10f5062e11482cf0e321bec12780410e2e22d435d83c9094e17f420e844108a21fda0bbc2cf03da0cec12681c9031605dc375814880530c3c2bc853d0051010e16787190ee61dfc573833d10960f240e6876b0162010a5fcc43717ef10e40054b3789a618cc59b49f78a5e27dc29240b58cbe197426d8a9a80530b3c114866b0efe1df43c186fb0e0a22d435d826d04de0f2442581c9049e046405a83df00512fd631b8612933f053c2b849418bc2267c4a04bf3829a0982461c7590a66230a5f8c1550ae50a563bf877d0e8a1b1c14a85be97df00441dd4bed89a6253a5f5c61102a20bdc1334be78bda1a1a51acbe705ee0be451a4be78c2218241338be7089214143314be9856e03a40534be78c22016c1334be585620adc19480a697c70b7c16e801a97c3198c5efc2eb17bb0ba400d4a358c1a006c2828a3496af1af45ab4bdb8c12180c30685eb0d1610342cc49498c12180c27e894882d308cc0b48ac097b3029c00d80e905d22f5e0db82b097ab013c2284bd397a61eac2d0881c97a716742d187ac95f70adc15880e915f5074e0e9824c97a30ea42c94bcf8a6616742aa4bcd8996131c00d4bcb8c2210cc21a8265029a002a599c53516652f260f18162978f151c2a4800a978b2a6c32f81e504cd2f0e2808bc18a06009a589c9c70bb9282e0ac8a0b0ae20fc4589473d90660c3c3f5473b8c02180c5dc46f181960c0219bc1e703ca09a216cc5a9077107de05f8b96839705c42cf853302861564399873b0e7a213c37888a1169e15fc136827103ee063c126825107f603640e5833701661b2c16c4bbf89a2135400d4bbd8cde258c5a74bbb8192098a5dcc399108215b42b8892507e6218a4cac617132926b630a89ac976f185c2d58590976b090c5d9c24100152ec62f6868a972f039c5cb4adf8182043a375c6eb0dc9051e0b88173028d1216086852c81af121424080d715bd09d6189823104e92ebe32188ff11ed2eb60d785be975705ec0d44ba992ee24b25d3ca5f0ee52e9627b8026974723fc3de4ba188d21e1a5cfc2310f6d2ace5598642973b1f540a187a09737129424d80bf01492e6600a84e0972f00dc0524b958f721e1c3db8803860e01fa2bdc5330af6167c3d745c78b8e1fd4256880297270f941eb4b9183720ac25c7cb8d094a126c05f83eb09c12e361ff83e108352e2e17f84a5093602fc1f784e0971308342f94b8791861d625c2c3ad17070ef41df83e9073917c600781ac8b93082c013418d83120632211c6670845000e1238002828b17240a245978176006a2c9c5970b2517be2f780250be10636333818c8847091c21140038cce000a4a6c53b129905062cf8140946315345184b1f8c6e2c7a5c0c61510652dfe20685a90b1d244e489802696fb11943ff4a1185c228424dbc6f9136d2dee2d089aa938300140aa89c096f30b3c4ba4b778482184a5bac00500b92dce162877a96e3016413e826496df0b143224b6d8c3218ec3094b6b8b4e1642453c167114d2da630a869514c1238e14488e296cf1ce43ba892c96cb049c0af4b6385ce198a5b0c05904cd1dbe3b7861e96bf09f402c8a02914b09fc45248e98c661a444744b5d8716113a5adc22904e12d662f0884c83eb17a433581f5169d2d5e37b824c96ab2984468805c96a7001c02e4b5192f619aa12ac6f904a92d3e299857c969b059409b4b4b824a057a3a0c30f0a66167c0b887410af92c7631e8b1c9693139c47b4b4781620cf2018c08f011a00c40304b458b4a18aa35ac047059e08a435a8b3a968710e4051863d093d2d060aa8266967f0afc3224b3d80be099a59dc30f10b90dd61ba861296730df41d64b378d1e198259ac0a3056d2cce2e2855696630b3c1274b2f86ee0e72596c0a309452cae19882b09653109c5298af2964f10c430945978c02165a592c05908a12c8e0bd81a696430efc53d83c0963f0b9c58ec23b056111862fd8460963726ac3ef4b1384ca09840638b12963308ec1308b1785c60b9400d4b15847a152413282610ade15c406383f11627079c00d41d98bfe181415982b90196076400d4b1184fe0a04008442f87e6032c00d442d885a10ba587c23b0d59296624d849d0c7a037c05c80a4890f121c24080d5015e2962424c3250d111dae335876b019e07c44244b0d874e002a555c431155624aa585c22904d90e8e1e083a307792c26063805c960f032c05f82b4960b13bc3344b0383be0882580c0bd01492bfe29d86c695fb03041b34111818a044257dc0bf014d272611489c90c3d2be6131826704fe057a4a7c68f129d2156167864c870f0e1c1c2885483ef05bc0fb857c845b04f4116825083d707ac4414af78d3218a257ac2bd04561d42278c4f10cd92bce277866c81a31a6c31540cf819e0344336485788160f5a0f6c1f503d9046609081190499) (ReplayFast.packedGroup 6 0x18f400283050b36314c5b1806118aa04dc09c8165034201e404587fb106619bc30f879988d21e62337ca630ebe1d7446788930ab221943374c558c7a183433182a30945314e27183050b36314651589a31065313e2d48c4d8ff6119c4174c47848218f4182859b0542127424d80a1055a183430180270e22083418e8327026e28c409c89ed0b6a20cc5318c4718971eac40e88891893258c4d54c478ab21ccc4498c459112209a4f6c83b0dc71a84292409b8012001404d86070c1a15841ce82ff002e1b8c24d409b8316166c4f685690b4e16cc2d789bb0135310e1a7866c837b13ac3c2409b860a06f404d84e301e2009c3888205026e089c11e8bbd187e19b43bf86b70c3e1ec43ed8c41831a1f1a61fc7b5105a13ac41b4bbd89f220ea04dc49d0136009c3888205026e1844305849a93db062c1d8800907060e7417f8c39002e06f400c8005004e0294106849d13da2ef425186031462142c61f85b502ca2af41964c3f987e198c32e869d0b6e05344e14c3f82720c1461f4bbd89c6009c10683050b3617fc31a8a31177a009c5188139187f166c61eca63145630f427185590e66224c3368467100128ae5158836987b1fdc41284671455304e399873911261d94336861f106d27b600280a5093a009c106867b0d0213e45188c1313da0592609c14d182616da61dc2310dfd06f60de8c3981e203a424ec49d0c1212820dec0270e2206f41028c378c1604da0dec005004e1c4405282050946184409b418b831606f461ac023004a0cca619c6fd0fb12aae05d80a4837b06f4218818b0046001431c8aab1863029405d845091db08ac4764aa7943e2dbc3d08aa70fa930a630c8599025e184a0dec18b004a008c61485490ad206f41ff840908f630c419943538a4a0d4c2934c319076149434b832a985f022c04680c100c130b620f87fa985714ec3fc41bd8316008c01281bd0665304620f87ce837b30a42b485490316009401180050c721404612849b014a184400a85a70b6606f46084c29831600940118009000a0e7417f8017014a30941994c278aaa190c0f6c1ed0fed309631c85010941308e4108a251069308613c86ac945720844148835111223945124a178cd621962f0881c893320e441b87b5104a28ac43287ca8317090431e80250932285c5558431055a21d40c585490ad20d262d88c10831718f41208499142e10c443a818b060a166c1a484e3177b16d45de494182e225025f9c27f17e5307e13f8260869318f41208499142e10c443a8aab05460274156818b004a008c00283050b36126c1e8801b076e16d4228834902560544309805d0c420cc4488834f17793076411882b0f661f240e5c22903952ef641988270f5e207c2f081711779306e41c84e910310d3e41984e910290d26012802303d2088c1a4834f141a256c02e48758a9a21d250bc4990b5e285a53ec8331282209a50bc499031600241c1859b073a0bfc00b801907d20edc1d885a90b6a285c60c4a638a6a298a50bc4f709c618f41828a17027205945b18831143e29f4336877f0e6e25842ae8c1a942f0014478802500460cc450b8a0d050e01840454c1b903a26ac3d54c11830a04da24cc4990732204424c818b07620ed42d38c19182220ea60cc5ef0825162e09b85b3030912660c5863d0b162aac60c849907fe306c608c5250a4e0d4c6084c1b8316162c31e8aab0546198c60ac3050706166c4188a1f106620542748c148b1316243094add8f5e207c4178add0f89306631e858b15560a8c331843103160e0c24d8831060a138c2cd8a1f1829305e41e8820982b20cc40f85350cda23942aa458b9022162a438c6630cba0b84352458b831600241ce83e90b1620ec292852706a61a82408c4f710750cfe30d861283db12cc408418b8a02162c0c585af0a02162c0c586150642090431e833f155610c415682a3013a126c30983d1025616d40f6433f801214042c5818b0c2a090431e8025073a0bfc00c83e90936128419f85a90b6a1834156867910e2061409b816518272404478c8f10f1a11b43fa48f188ca11a43c8458b8c7a0a841e88be0854318f425082a30cc5062e0c58399031615a42a48501048218f401282a10e1216cc0c28137055a128424f840b159d0a862b485490a020c841208025060a166c35383b50b4e16cc1cb8527030a03d409b82a1036e006c060810904ce162c478883510561ecc56fc22909d523c6417861f0ece1aec5fd87e108ea1e2a2c5c78708de1f1a0ccc58b026d062e280863d03160a8c2508aab05fd062e280863d03161c242db83b50332234e292883a83331404120863d155610c41ca82ad013a126c00d840b02961a140f48601033204da384c61911a5062e280863d0012166c33c818b067f126c218839d07d20ec4209418b8cea0c843538501048218f4011830507a20ffc17f8aab0862237415686130a4e2b7c2cb8059025603d40f48211105e1f144188a1f0a6223c439c87090fce062c19f4c1187a20904004863d181e127c15682a3013a198c35086210b5e16d4309812b03d9303e31e8431073a16bc5f086a090e321c429286790bdd303656f852682eb05d41364c0b84120cc2604c0e7006e01e242fc43910bd301e0ac827704d12bc611d8af0980b10c455583ca975705345d5423984721af2601c23d047e002a600c60f04c9)))) (q (q (ReplayFast.packedGroup 6 0x1a0428084f90e22009c2cc832314c619bc3e087dd10461ffc20f8c3a98a322d4321883088b302fc07480a4842b2c5c133409b8f5e1fac57487c48077026c10a8569007631b422c8c51165a31ca628c63d10be314463cc63d10be304c24d4c6d8c7a009410281ff17f226ec55584a300160a8c04e839118d92cb60138409155718f421c8b2c823304640bb403b842a0e6410a85af0075294e41589ab0f65047e08f864693471f1421187d891a7187c62043538eba224c33688328077234c01d8215060a166c1a984e31556169c2d98c771346294a555c09b042a00ec469835308b20ccc01289bb17f215a41da8397039a142c555826104d2182c24c84a296371f5c58d87a098ef1f7c1188c3e98831f6c41b8c410f610d4e41d83b506a52b4e1a68ad294af1f7441c87b3031a1f22469c03b042a026c1cc83230c7215845fc8a570c2a1a0433a849b13760ffc4694a578c72116452b8c6f8a02009a01dc03b065931b60f4801a807708542b0809b0c7231bc1c98431180a31b434086130076002a636c63918d931be10a85af177a31ba63ac46f0f1131ce1c6800a94a71ff43ed88290f8e08ac20f853b14a62222638c8890fd131be04d863917f231b624f849b01d226ec632c0250655295e309849f093600ec6094215842a295c31e809b180a31860518c5a98270dcc0054a57842a116452b8635180a126454c4a57842a1164218830514ae31841998c1318da319434f8451093230142ff862d076a2aaa632c4e318c931b622c8c6b866631a6012850a973b2e743db4c6794c628ac49f8c430efe1cdc4188a1f0aaa20f2553c431154d19c63e4882b0f3617844d889650ce131961c18c638b361882630ca57065931763ec8b730f89316e1c5800a88b3008c22c4c13842a10c4012802113762a9e24e849908a1295e10a8639180a03a424c82a18862114210ac2ff187208546098a5705422a9c33d8c5b0d360cc262dc21505fe295c31e8c1318b60b843314c5b85422a9c33d8c39174a1a92553c63d0cb9295e609821501360c1452b8c5d154e316a62fc5ab0c2e0c62553c4e30706166c5534c5d94ae0c141c1859b18b6138c3104c5b8c7a0bfc42f849b18a310dc0054a578c7a0bfc61c8a569827085431e82ff01360c141938bf90946126c15186631825308e382893098270e0c2cd8c4d0b523172310cc13060219b43bf86b70c3e308a1a1c6210c25085604d821506860bfc61c833305fe295e013850117f2126a1a1c215068618e40748332868718e410a82ff093a03c41994215842a0d0c52b8919068e198a52bc21505fe026c5fc849b0686295c1964c3d88ce20da52bc67b0cb90d0e17f821501362fe4251849b09c60c141c1859b14ae31441a18aa78b52316a1a1c021076e138c0ff8209004a0ed418283830b36142c55583430b6e30f409c81a4868700842d683831062287c24c8209041a0ec4182859b06861664302875b106619b43bf877d0e6e1adc45a861f154e1f1a555c34d18bd12660198aaa86870ed417f83050706166c298860f0a962cbc00580190066057c24c83430ca1126624c866d0efe1cdc35b85550c3e2082628c2ff17f2128c24d832d14af2fe42cd832309f21a0441d85a91062298c1c18a1f12de1f041bb800a8f83184c11387eb14ae155437f873918221dd459f4215841208341d883050c0e17fc31c86350b321f0410a8c5098bf0d2c29742158706166c10a8c5d89c6316e2da8864842b0ed41c1859b0b6a219410a834e98b3287c32247c18c6a181c1d88209041a17fc2cc863903fe0ed418283830b3616dc1db8c511456316409c81a5069a0d2c30f852f0eba1f044498c4298b30c1461e83531075314631c832c8f8318e440084711035156623387fe8603289c41c41a194b2149a0c5c01700320c0204dc18b08b2009c0d0809b0a9215a4627409b8342062c04d8459004e0c9c31e8c050546198c21889bb0936138c04e8241063a07fc10283050706156443a8c5114c6166c4188a1f106619b43bf877d0e6e22d42aa86450fce0b3c3e04c5784520b3c3a84c51872a006c618c15103d126163138621130915660d0863d0136301415186630862062c4dd849b09c611640138327060a0e0c2cd8c510342062c04d8459004e0c9c31e8c050546198c21889bb0936138c182859b0a9a313c09c8833106219b44c98821106e19b44728b328343062c04d8459004e0e640d0445981e203a462a41a198ae081410480210136062c00283830b3626ec62c8c3118b604e40d085b51066138c53183050cda1dfc39b85591895068604d80210412081462d8005031626ec6188c5918ae10c41c181a10b3610c422886350272138c531830514563174336877f0e6e25842ac87d5103a253423784590f261b1c02c822b0f81317618288251826156262dc431000a068461bc607186d30c62188c31093931661068021013610c400283b1146217fc0d04c578c72008404d8431000a06866188c048137062c04d81a10a9215a46278027014203c462ac9bb0939313e1208209188f06e409b4b4d864e0ca401341a18136090431e818b00120c141c1859b073a0bfc00b801907d20edc1d88c4701e2009c38881b9064e313c0d085b518a62d8c62a8b4c98a7138c432ca631066312c336877f0e6e1554337ca1f106106860788027064e06e438884e30482) (q (ReplayFast.packedGroup 6 0x1a04390472389ee104a390c8330cde285c628873f14a51a064f882e90662197c223828d068519fe31e830510b2006c04e8c53094906f621b863d037a185425282ab0c250cce01885af00760fbc01880370c7a0a4c25383830b360e74218844d09922f342da85a90cde0ccc60e86430b0b298c636433384762c5c07a826302a2189438d428d84760a32018c031071a0cca223c20503fe07a2199c031071600ec19980370c7a00c421b829100760fbc1da837706e20dcc25383050706166c33784471716131400d867f0b0a285c41845858b3619fc21b863d094a0aac15182ad0d020c7401384130b0a184a340c82f066207fc0f481390cde207c2ae87390eea190c2ac467f886e18f425282ab064e009c209867f0c2519d62aa87390eea24b4418444798c606f61938c6e806300c41cc803b006206f425f84c918290cae3e58229187d0a7e198829181e22682146c24102c106f60188399007600c425f80370642132c1948113179a132422684310c7a129c1c1859b076e06f4148824b0b6e0a340b0824116d90a460eb81e30476055c13182b70522302404441bd837a0a362988680837b166c0de824b8b5a0856531883c837b0c8419385b704460a7c5b640f584760852018c03b006e0fbc1c1859b124215842b483b7076a169c2d980f50cea130c26284a7060a0cac41788310c3e0a343af875d0e4222d444987c50c8e1c8c419866d09c60d2c0de810d006106f6125844708ea17ec0de424b8496011c0dec1bd0f290cae261823b162e2c64640826706961a84195829097f703b40134675860a20bc30f875d112620542388722851b20bc30f875f0eba22d444987c5079231c441940f5807624842d983b507620edc2b48561006e166c193832104460ca431e83ef107613e426284c300360a7c07a8439091e01e433a828d185e043c296867908262d3233acb1703d20aa60db800a81eb0c841828c770c2619d429680f5106220bc30f87670d761f145fd87ea853f0aa414f81e898ef0c8411d8b171632184c13382910cea0cae041852c806f00dc1c6832a91a7131400d432b806e0e64195435398ee1f62195c32b007600dc2b4856108f6169c2d98bbd09c60c142cd8c8106a6234a640c48b0912300c19f4c7f883e1ffa195c037071a0caa391c723100131de4c187c495af2b5c0e6805f04f20982391c8890ff10d3606480cb04cd0cae01b8399006e15a42b0803b0b3611ec1da85a70b660cac19983ef060a0cb463f80c909c20d2c63b81cd04c200d4391434b86960d342964c7f865a0c1463f8c77934631da63fcad718fe1c8e11e800a868b1f3c40084230f750cae23d832b0667130c41d432b88f6129c1c1883b098a0ccc020832b083a10e402f84850e4620c41a287db057e1fb2242c69709090d1630f875f0e423202195c6391342126425289bb0816009419586970a5a1a14086834b068a181413080628e4730ec32387730e46320622387fa86670fbc41d84c50036129c1828831190a184441783330576099c2338c80990b18e44d08831190a0cac34b852d0ffb04343cccc870f321ff2643c46f08ce1e32642c305040a07fc0f482bb0667191c19987729907304c2524c818f8a0b143e74c7f847e2b5a635c2c5057e1ee253ac7dd105620d416187b28f831f5437787e686671c1435b861f0fb61ec453a8828806f00ec3e084bf006e0ccc0788c6a91a307341314333806e00ec3e08bcd0992113425f83ef094e0c141c1859b06660e2c2da85a911a20cb413d81cd0ec631f663e826891a31bf43ea87dd0b8a285a199c8d100761f04218803709922f3422684bf060a0e0c2cd838b18ce1f642d686fd065a0ccc07680e91342182c56b803f18fb054400548d18f820e2c01d87c1097e00944dd802107de0ec421884cb006e2f3426484a7070631f42da832d18fe23442ff8625094a02943b18c3291a323446194c7f865a07fc1028347069a07a461981510ec6002a63ec209041a0cb43408a6312de16b430287d90dfa0734610887e8d03166c41e403780761f0426484a7006e03c434186810a020ec4388896f0706166c4188c7b8cde190c636c77318d31cdc2aa881e965f0224145496f8a62166453140378f8210c431c89a10076132426584bf07060ec401b8b2f18d218542d4832b0d2a1a1420584a512de0292634c639094e166c41e853114c617ac2d68318907b19bc417883d0aaa1ce43ba864308d62062628c66f18a10c6630c8c2906312cbe01389a1804603a44dd84a4806f00ec3e083b70c72132422684cb097e10c40128021041a0c8c4dd8113094a029401b808913421a144b785a90d4d268630a887e8f8300ec1f782ff12422cbc003843708b21f0431a84a5134203c419984c301e231a24d0c635086e0024003867b0d02197c54d89a08f8300ec1f78b2f12420ec417f83830f8231ec253859b18da318e271830518c531ee1c1803b07de0bfc1d88921165e1f04253859b18f631f4636c5a918d931f621b800708b212943e084a7187617fc00483050b3619bc3218a170ee61db42d6873711260c0433585df063131ee01d8921086e0fbc1d882ff000e116425285ff07062cbc3e084a70b360834104859918db20c43378305142f298c50b4c3b8ffe119c41a4a178c861dcc3b6873711260c042aa8a168f83001c22c84370b3618e425280f10d06) (ReplayFast.packedGroup 6 0x16d4651827b039a1d8c494844d18fa2f32494c651037e0e540e681a104f610c4228805b00d6006c305826103ae0774618485d8c0a189464081e304c519463778497034216d44198ca30706166c526894312c61dfc39b8961163628943284497834216a40d086ef0b6a125c14a47c190ba25c43814497837e0e540d088dd0062016c00d849704f6073434f8abd06c618140ee8260892f06840df88dd0862328c1998b250b6a0ed437783830b3620cc3378a6300d6293424b87c109c619a43bf873712c22c6c2aa8650837f06fc0d085b50dde0a564d18832837f068465185a90b6a1bbc2cd81bf070620cc3378a6312c6293414a864318d207b42aa89290e6519461898c4a852b1dcc3b68961191d06fe0d08ca30b5216d41ce801707620bfc1da89210dde00c42cd81bf0b6a09ec34f8abd14ea180c30285ff187e128c3288005145106fe1c1892105fe0e744198019002e062c11282950c1217bc4b181bf09c6314c472835e837f24840df8526852b2df40af8127024a001431082950bde13dc655c20f004d329e4b28b0a99031814312826480d710c461f806b180930360118498892f26ec24b802307fe30325becc9d193e099c21c8c3e8ddf06845be85a90ddd2df631c81a10d1a273c32e865f124221640f1856108f51bbe01881a115922df465185b50dde26b45b4827b1902129c6538ca9903211b43cd4ca78fb2207c3d787c5028607aa377c1a116fa1bbc418416d886205b2377c5b50fb2320425388270f5e1fac4df801d0ddd1d6e095875a990310c46404b7d806206841c1859b19462df2652c7fb18f7119440a4b7d994a2b24531881518f62df2652cac9194332843fd4ca38b5e0682650c8310966205264fc26704c20a0402f4c9d8c22128c25b89a69593185431c86931591326e4df87a497472e8c3774c9988ce1f3a64bc4670fc126fe0b889be992b191c63587b707921f32649c7d90dde1faa515c9970c8d258e5298963145532462718a82991f224c4268b1a991b29345414c8b949a2a0c4174c8988461f12642c6030bfe12da634c7dd0fa612cc3e74c678fae0c243f440e781de039c24e4c6389f6319c24e494398c6263c4a187d298cf037c2954c3d843207a261bc399107530a631c849f094614044dd40d581aa026260ac94f142d2f0e31c868b12de12820d0c1a1073231325dec2cf0f992e961da852696b301b43c84afd8c2228cc5fc4aa7818e2bf2518c7050e19287618387ea834306842188c4c942f10c441d4747804e28c400541f383e6187a340c3070fc106860d0867f13422db4626462189f60a521afca1d0fb1092e0a5813683430e0c0d0843112420e741da82ff002e092a14ac4a10a4e037c052424b887210c4304859b182a138c41d84f9154d06861c1859b0342092c31082950cde0e0c2cd835f0b5a298c34084e3106629343348c690efd1a062d68a63076a19bc1c1859b0f820f0c4198a4d0d021d843a385bc927f055c130435f852a0e0c2d6835e91cb239450b46a784360d8a310c2950b5a0e0c2cd8833120e1a021afc59b18ce24fc18cc3130fb10a561c1859b052a092e253833304950a566408bbc83430e0c18c81a1052a05b4199862082db05b46028b6708a10a560d083b5076216dc1c1859b0c0e17fc1af86a7066623745ac859912de0a543e04b598706166c14a83b50f8229d429389bb0d42042c012810d00ba00140c046a798660d7e0d08395076a16dc353833311ba016c029801b06be161c4b787c109ee17d4103800b02a230da4b7c40b13750d7e30583b50762002c4b78151092e29d429386a106be0d7413046a7870618862cd882f127e0d3c31041a18706166c49082ff03422e9424d41a183422f0a14ac4e316b220ca0d0c6a70bbe182c17f89210cde20ec0d084e310621fec61e86690efa22d462c841f08ce1f6c4108535052906861da8a75093a149c0d086a106be001401986508d4f1a9c5e1cc411697119c1a246a7873a006430385ff0b6e0ec42cc8b4b0c160bfc49083b50706166c41d86a712de00cc24e8ba589c62a9e3fd8c3d08ce2a9a4b7c5ff001628c40d0883d89f62e92353c26504ce062c1ab83550a5d0c661d883b70b6e00c41c1859b0c7218645de8c81094e132c2268bcd066620f42988613063217b42f58bc3137612945cb89a701be321218cc619107a14c43098c290d0e25bc18c800b0d4e080c0fe823f007205840f4835d190b022443f4c818c7205b460284510a0612625dec63912420bfc5de849a98ef0c3c3e64c3180b6014c0e6801b1862002a636c2c50539318e3f889430fc930fe24d8b6709452e7e1148b9e982b128405280df0a4e20ea5cac27901192db631a8c0515322d9e0758498934318d44d04b598c422a9e3ed8821106a171450e88e514411886310861f154e1d7c4678a16928b25145124aa786261f7250bc313142d278e047876313c50c06412883916ce0c0253ac3b50a4928ae3ee8b591055285e51287d49343126c0b682fe837f0e7417f8019093a296420980df000a009c0c181bf041d1f0624e852701be2a9a390c7d506121f9a340c7db062628aa33fc4c912410cce25f892085231f743f7830714e906f618387e6807724b43e04037972a1efa018c333071a00dc31e8333086e0a441bb8373006200ec1f783830b6a16a42cd8437037a19fc31e84a7060a))) (q (ReplayFast.packedGroup 6 0xd0c0cc81e30b6a059230dc5610c2516660d18135057616a427183830b3616bc2c5c58b149a19a43be88b518b220c209ac1a301ce05b431e80310cc604d463c874f04822f5a09ac63d153a2aac25b81350a02002c1208b91004d04d631e8a9d0946027425b84e30706166c2c4824113d20ac40db81b9026a006c013840d082213dc55885af0cde0e5441887751942190a2c5c825128a20e20dfc82b144a20720d1c1bf0b16186c0b6859901ce18f4018859b0ede2a7425184b7013a2044331816d0c7a039c01881a1037e162c2cc861b0ede2a74251809d0b3612dc40882e900360e5415383b70bde16dc438800509ee009c0bc8c09041e068c61787989023138c120863d070620c43ba8c5905760ac40db81b90036009c1ca88108eeb1dcc3b68737112629fc513476f848218f42cd874f036e0ac415d82e90ede20ba30dc16d01ce30a404e80a10b3209042c581bf0c7a00c42cd861b0a0213e401381b905621dd417487fd80360e5441d4775848218f461480a10c36140401381b905620aec1c1876f106a2514410476f8cde1dbc418461b848218f41c1874f036e0ac415d82e90ee916162c28c588b1705b431e80e70ac216641208613037e162c30d474f8c7a126c24f83e3013a006a2c5c16d0c7a039c2cc81bf0b16126c27c8c368b1730a404e8561048215a41f189bb003600940db858a8b3305b40738c790b132a74555800a892b028c005435d81420ae20dfc0e702da18f401881bf180a028c005854d048218f4602809d072a006c0db82b103c616240cb41bf8b4e039c0b6863d03420e7417f80190b5a2aac25b849b02ca002c408819d848215344a4817f004d065e0db813681cf06fc218839d0342065c1db801705fe10e40b6863d033a27c432e86270d320d740738c2f11e10d760308598839720943da81cb0f95067621881970b521d3c0df839d003206842da8165002e0ec417f83b508721844301816d0c7a00c4005849506ba18b43fe82b3014206723fec303050e23c21aec431032e06fc3a78495106210e42d4800b0cde06841ce80190b6a059400b8061076e0ec417f83b50c2205b431e80310c4e1a8c1ae80a10566127415d84e310661914526897686bb10c40ce835d011d12563a78439037e10c40cb85a9001617bc1ce8019034216d40b2801707620bfc1da861102da18f40188c250e460674013830303721a7c15c849514e91d3e0cb8431037e16d41db839d0032005c2d4860302da06840188bc315920594218843900c21844301860d0016066431386950b33044c047c08f11e106fe2d78196833b1844306863d056627a424a8c191291066631e868913fe140451985f2832f06640df85b702da18f42cc843107620bfc1da8439034200c4005874f10e217bc61287230552009c4f5819d032e083a3a7cc150b33066421881bf07620bfc1da8439034205b4018859b0b6e166400585ef107630943918027055206e40bc819d041d16663018431073a006400b838317862fdc53184310c06107431e8599055214043448747106a208441d87c70d2e251416787ec8e8f187c3a787c48b3310c4308863d13d620ec15884f906061a5c2924199886206fc1ce801907620bfc1da816d0c7a06842d681650b32198c3fe8871184a10e4306800b0e8e13dc0cc47fd88620e7400c81a10b5a059417f843902da00c4436800a8b3306fc218839d003206842d6816507620bfc1da816d0062235c21c86110c1a002c2cc8747086220ec21884f70a4e14943fe86a091af06fc21882ff02da00c4494883a8b0f0c3c3f441bf8b4e06fa0ccc5870c22183431e84a108260a9c0cc45878c22183431e8587082204dc15384a090db1844301860d0c7a2f0c43689e917b62522436c6110c06183431e8afd057204dc24a85870d150aa6308860d16f906fe218883b0872002c1cb86110ad215840b6863d0062166c0df82a909ee13ec24a886d004d0aa61da861102da18f401885270a4a303c1ae810b055106fe30886030c7a13e434585df12de128404e801b036e04dc0b3882f0c3e1d943a188d7104d06860b6863d006208ec0d081bf07de11345e68b1713c203d2328c23b05b63082154cbd7003506fe018816d034210c4228805300b608ec31e8395162e006c15482b0834305b411d863d006206841f78921162e15a4158897f04ce028c0df41a182da00c40d08aab0c7a2d8c1c1859b0ca20e7400b8c4d0b52002c62382bb0eeb298c337881f0aaa1ce43ba89391061311e11d82b1024e327a5e1c0a10a062f0a2ccc54d0c7a008c01080a1190a17d415c812d0b3130c624a82b8984b028427d849c96fb25240bc8026967b119c3fc4b1b88ce1fda57ec2a703722f0c6128bc09293311c01347478c061d1c57e80269253186431e84f9129212845d8875b8142009a33fc23b05b623bc59e465182da00c40d08aab0ad208ec31e8397162e03d4158897f037f0aa42cb41a1847618f41f182ff162e15a4158897f01ea028c2cb81b7182505b60d08ca3037e18d433f865d0cc61a6c32889c302da0e72328c1bf0c6a328c33f81a10cc60be454d83e3193a197434c86270dde16d43288343187e1d6c60046518b5216d4419859b083a298c1a7835f0efe25843638231163506fe0d085a9037d14260128508892f182c64e41bf892e1bbc0d085b5186619440df83950342) (q (ReplayFast.packedGroup 6 0x47c2538529102915a6018841507a215a45e6888c8ddf1d5452685ef03ba078c0a986a1105d1b660c18caa8d431d341588611048619d60c1820f0ce7009c1c0c3810015166601885728b130b744f481968ad310541e883f50ac220ea030c75500c205722b0c4c111a512de25f844e892728f45e642178d961bcc10b448987aa009a242c0a30565104e00c8b98837f187c3ae86b7112606fa1b9c4a507ca2c5c1a1c97f056e08140dd41bf98e21f1444480431055068641587b3106a2b7c3e4416d90521ec43f687c715d22222047c1e3060501860f182b48063057c2d48061137200c40af808f068618e430c868b12de17ac3448bb100c2129c0df837302da0e2c2cd882f107630ec34b81a086e7104c490843106e5104e21b8373804e0284252434380c226e40af8061094e0dcc31e816d0b4e0e2c1a143b1932e190a1b9c15f011e01840df83b102da10dc1b984a5017e2e5c00380a501be0e2c1da8b8b076e16b4296882f0d422d2c5ca879887630ec40af806107de06fc0188bcd089a122433785ad15b90ec60df8061094e0d0e1c1859b187620bc33786430ee61cdc5108b1a837f169c0afc15f037e01842618ca482bf01840af84a70706166c3378a630cea207a0afc15f071a328a147c3131495068664c8999192d057e2d7803100c2068442c81b50c7a023c1ce849302bd06d631e8611092228f20afc343071a068431e808f094a028c5d983b50762018442c82e90c7a158404783ef006219cc1588413036a057a0d0c343037e023c03083ef0062166c1da838d0b66068425384b710762f8c31e84c500362b2c34b848505620a3c0ea8362896f30ec4178c970c3e1d7c45a83c90f890d0e2d78342891f2c5c11d8c9e868718f42b4808f00c20fbc018834310b2133c26182e9155e1a9443683b1076a17bc247815f871a18f4398815e868718f4047806107de00c41a1801b013a032c15986110482090c64143438c7a023c030803107620ed42f78343091f104c247849307390d0e0188061071a068400a81bf0c7a15a404783ef094e166c3988c3b068621b40afc0270142057c0054343905e265c180c647054b1f1410ac2cf0fd507060b887a4837f0c040e08215011e01841f784b7060218e401886150d16177c07384c9179a113421884a70706166c1498489071616d415280a30cde2ecc1a1854f036e0ac415d8a63183a19343b9873712c228940df430180c212dc25f84c9094e0e0c2cd830118a21df41a78a7e896f16bc10a448981ea08ec0eb8588842b018425f84c9094e0e0c2cd839904290e76252815f147a090c60942598f5e209c0b88a7c83972f8c15a408f811e00c42cc8ac9096e32920e0c38b0ddd023e2cc8061091a122c24483ef00620e0c4328859099e130c26487d50a1200241bb839d076e16d42d481cb03821b6455282231866220454d8627068607a412c808e8db31a6c48c41cb8c7e138c1498a3d0e52089c41381cb0db21fea3eac061091a122c01887d490cb0e742cc806109c6129c1c1859b0b520c0453f8c510ef91f56152816c8c371d74449835f1065166625b8c4c873b0e341ce44b787160e76030803102da0fbc24681d90916122425b839d176a186a25bc48d09162f34152c15f147a090c005415f848206dc15c406180c2001c004843706e60ddc2cc82a502be126c24e8c790c1618e41c587d5071a16d42d485ef18660d3c25b802111ad12de05284991602005457c42a58c6a198c32e84a3096e0d0c1528b0082bf01841b98599086e001c018815f10ca18e45648c29187e28a405c83b70716302404488f091cb3284649486582be138c03085990706166c1c685b50b5220cc432896311ca29fa499c4110be9057e0af806107163292494c23b0c25235e1bb83710012317c41983830b3629fc3bf877d0e6e258445a8a53071a19bc5318c2690231fec2c5c4690f2d0e4611d82db04f6068a0afc061086e0dcc31e84b709ee009c01885991592128c04e815f15920e0c2cd838d09c60e441a48832872319bc3bf87371442207a0afc4e30706166c34f839102be16ac142821b13b6162a0afc81102bd068e15881fb06c5057e1c88009000e068c11d82db0cfe0ac40eb815e83470e44271800902c216a41c883830b36162c1c482bb03450e462b4839110db2f8c0d1c1a30035204634f8007071e114440881b5003521a65538b548ea308a43a8481197c62d5430282b08fab29645d247758c322f9a3b7c9330f1906f60de87d48ec31eec0a187a48e9f198c1c78bdc8263187c3ae8893150604c4336459980c20e2c6264589962e0ac22c2c2dd03450d2639e866c834706d461e41998ec21dfc53f8832826b0c3c3f641318bc2161a073c6150d1101860d180e702da18f414981a10706166c09a82bb00c2126c24f8c790e9e21a44dd82a70b520ba40f18025026219bc2da8585183904c62b0834880c304d40d180e702da18f40d08a9d1556128c25b809d02621974313869905d2006c03c839500c20edc04588f0826305b409a863d01ce2a7425182a7054a027425b81a3034200c42c485a90b32185428080270c3606640988a630cde0aec14983830b361dd41ce80190b6a0c0c34a876f13fd1dd6531866f05760e0c2cd85b5072a006c0ef820f0edf30742ef8c590ee61cdc4b08555037f06fc49787aa833318f430a861b0b52) (ReplayFast.packedGroup 6 0x1dc2052c023000e0f5405284a4921f078c05e801a91df130c3478acf13991b8e477829887bb0f7437148ef9932119c34048498d2e2122446c8b519420d4a3b8c88d0b3616cc3ec861f104e1dc43d748d386460c94013488d911a166c469861e91af148c4ad48d3904e207c3af853311a5023607180ed0119234e44c87d891a309dc4684899985a293a446c8310bae00c433784310b36187c3af88b517fa190a1b0c21d06c1222600b83f30f01220623487fe90cb18e4194800b0ddf10e437747718a761dc23b7c3e5094907063fc81c10edd21661f8844e8ee31d7442787650e861d7c0b882310ee120de25385c30062113a249c48d092516e614183688b6f31ac32243cf802a0f3a23bc60504c50a8602b82a088d701141c3406180c220ca0d2ca1105e9057e26484310c6a198432e82e715360fc41f38c3f15b50186030881f105e16e40d2815f08ee18d42db846b086219d622884970e9116de2cd85b902be11dc31a8865190e1a7446e84b7142201aa24bc3c7180911de26484c308d711dc235878c88ef11d4238879088d711dc23a87f482bf20bc03085b70b72125c42c846b00c216dc2dc84970a66216431a88370ff610c42648bd508a2113c02b8395071601ac33a800b0e660904449888902be006c18281be90b30a0c00784c30d3a043429484fb12b5125e440882e834b20bc2dc80610b6e220417888d311320bc446982770c6a003c0d2866313a22164477826104d208fc24b823d00b2002c5c682ff06f20eea42cc157111a006a0d2c27705e221640ab821d034a098411e81870412080c1b1865503d1234e34e8954911b0fc42cc48818b36219243fc3d107a60eb2438c41b07752196413890f0fd5217e19b8bcc8b7316e4419446b88d6204a2dcc5b900c2207a422c46f0f2516e64138831105e166c646882f0b36187c2cd85b8906f11c440a47ed898210642924425886213242274239884a08e435441978482065a3eac20505651ec611586bc8f03126c4ac84a08eb704345f7425584aa1d7a3a6cbe3063a0d9a221c8cf0df2110a0d2c27702ae06923a4c431089d1ca63e9822b0f7d12d625a85cf0c851c7e171815704760982163c5d1058d1bce141810d06d51bbe12186f282df05bc2f48b4e8dc70f7c2aa46a18036042c39442d38ece1aec3af88b505a62d1c323467f916a233c2e78ae1179d12de21884b68ceb166c1c1896902bd19ce0eb8b648b731d7c3b2875d119e22d43a18893166628944968939129a07d444481cf07ba02dc48e44f381be02e40874061906620bc030859b0c7a13ca030c0611065159e0298ada80c320bc0308566899f21343ec4135804613ec1bf4061826a018428282eb099e02742cd85b9105d17063a487808b73187c3ae8893149a2a0c62284e3060a27e44574135906604d441745999076157c43f4135826a159e2cd84f38fb213cc30f455f88622112279ca4d15110f3e218805b0fa90cfe162822b052d064e0b78192865710c425f8b2485bb0f6c00d416d8aca057a09ac13500c2159c2b2855f0b3616cc0b682dd105d05b611d832b0bba005c1f383f3155605b433f432b85b608ec00c801503b606fc36c8ad7063e0c742188185032e19ca16ec23b05ba17741f983ed02da20cc5268c9113d90b7611d82e303b60ac418288330c3e2254622416d88620cfa09ac0610aca157c2cd81350b6605b20dfc2dd0343076c158416d8bde170c419859902da17741ed83e707e60684377849a834320c423c8611105e293430f8a830ebe068445a87450c8a0aec05b84f3056206bc3e282d50b8216fc1b7871f079d05b600c82dd03c2076c36c82b10396184412080a10ce904d603085650abe16cc2cd8833149a04d42ee83f307da20bc54184e30dc60d3c541413583c2076c0f385ef106605b42cc8a4d026a0ad415880a104821a820d0c75f0eca22d43a1864314a504d609a883682db0cac0d081bf02d915a61eb8aaa890b1c14585413185d22162030c833105e01842b4859b026221c442c82e9149a1d343078485178d04c6261865d0d3a16e427181308b73217c5e340618b661d6c4148569006215cc2dc85ef0b361d543d8887110b2078c0a98aaf0db201823d8c7b10b721f1c261865d0d3a1c1c3f6475b8b6615a401885730b7229342f7859b0eaa21940a9812510b2197443886630d3a0bac112801b0c3e10643ae83f511260f444d2875a90cb15cc2dc87550bde05740f18663155e1b6426180618d4a002c3aa815d03c61b6421b838100c20c7c18e80268e0f05c44d582290e0e2b023adc2410572083c3ad46d984862cd22dccb6302b62162030c15d03ba1d5403080a10db115a6419856910ca220441784e3149a16e2440c82f047629342cd860d0c3e1d74449866b060a1bcc5e348658ad200c42b9815517f208ec19f47d5979a11521b9c23b01460dcc42f45698b6615a23d2c437093e126c04e83d3003515a62cd85990ad218343078bc70de6138c64546f38146217c51e82b3094a2f342b080cb07ca13822b4c59b0ad21bbe27182588ad3166c2cc80310ad202842b9875500c2090415c4599949a1d3441745698b32166c01886ef02ba09043aa82b1057202f4047801b0f3220bc15d815d024a1d542f78569004e083c1ad83590de51e662188bcd089d1bce37988308e53158429446f38b36187c3af88b50c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x24f21bcc1551629070620f834f0462222a0c5c06100fe007413d88330123185434a862a803b01fc00e80610f8202440c5883300c21a7c5008c888317018434f837881231f3c2348788803b20c400e8b9f01220f3c3eb409187ca1fec20f8833149a024200ec07f0316018430a86950c5622e45cf87c5003a047e16287d8803b0a1c2c587f50382007408f43e58ff2119440943cf8fa630443ef84e9111501fe3ec87eb00fe1ad46168827106629344c7877f04622bfa0d9c2810c610246048884c820b0a24318407f94ba01fc4134091948e1df203fc18b00c206cc082807f115e01840c581b3020a01fc47882810c5e180430186050bfe282c1e7809108ca1f9440d87a9057e274c51889be879f0f9424f407f8f9e1fd43f08801061223543bf870500fe0a0431786010c0a282c64d407f80fe1f3a082c1b3020a1f4c63487df192a13a4511876c820b06cc03086fd020a0a2431786030bfe0f3c5cf8c6b088a191464a84b3083e1f9440d83070a761b1c23f44458ee61db444985e10daa2bfa1e7c7f5079e129c42b4105888a0414232872918d61f943df86f1103504163c8878b0f3a12cc08244458fea1f8440087bb0f1a0c243208a7911a9103e14088fc8367296c31c8615031601843fd88fd111a103c58881b305121f145cf8c6b0e921c0c45a86f9192a1114127488d8c722e3c30689270836101438b440f877e0f0453d840f0e2f247434546d38a8e15b20d9c1b3083a2e7c4728aff0ee506ce63586390da61c345cf88e5111a1dcc38b86fb036600da386c3070f151b4e3698b9f18d60a6404888b08da71c3436987050eee325425987e512961e42458cb9f093e129c64a8773083e2bfa340c28911f901fe34087f50fc21e3403f88498e02252a0c5c18b10611dc665286b580c20dc20c5c81f0fb232940c587710d691f0634f8a708d6b1a7c03086b50c6220b413d828513451dc62998ca503161a7c030863104f60a145cf86b5185a1f042fe88a10ed21eba35ac69f0c62185431c8ac910920c8c1a58417004d062e40f87d9104e062c65280610d6a1dc4007833305120bfc31743338a3e0ccc1e042ff8bfe180c24d849f05fe302445847718a661dc2458c00f1216148c1e046b5831601843188289050212820c5c18b104d0dc630a86930c51062e2998ca50ff601840c586b50d26188c1b8889b0ee11ad629987fb00c21ad413f87708d6b0dc41bcc6150c51062e65287fb00c218c434983710c5e018430186050bfe062c24f84a50a3e0bfc1dc8379080e0eb21b8c8330fd61e5c35a87c486670efc1b883328de30c2445843e5894a104c1f286f11776138248cc4690f15243e1188a77137d23e61158b7291df1b1c02148b1808e06c60d8804290d708c439387031675062e267826304ca062c4874857893e024425988010fc21a0411888f9057e2a5a41dc27b0c61133e01980bb00bd0f3e3ff88010fc204162748ba280c3041431a806108621324052c45100d6113a030c0610b5e01842da810500c2133c31a868d014a0f3a250c7af0fb2209c40f87c50fd622c43a440a5899e041431a80610d1a039c4d9861512462a845c4840b080a1284316828700220eec4908437014914ae003843910ae1292250c6350d1a039c32e89d1107502f605e80c306fe12841ff852a8f03255426186351542227c43583ed18c61e02267c061099e209a444c6350d32130c4aa865d15360f9c1f68c631111133e2da84ce907730e43c0483783ca0cdc41b8260820b04144134837806a017a082c0610b5e04123e0c7b719121f2a082c831103e041403085b5107623bc61985330c7210c42cd87d90f5e1f140a1822b106e1a545b480e70f2e0c143e04837828610c43f58af5106e07aa477c4b7114b175c018483b820a229440f80610b6a18e42cd85330c2a1f64477883b0d2a255a477c5330fb230b43d787c50fd608ac5c348a580c216d40828294910308240c3464991021e6a22cca8f1001041603085af00c216d408243cf8c2a2292082c1050862018426786150c72175c01883cf096e157c22784530022129c26380530d42192415d845900162614452c0e70d0a217648e8b8888b318e4052841b07762ce41bc8613094a11644d38ab70d15192633788310c921dcc38287490fb11a8613d89ac899f166c4198a4d099d041603085af0209133e3d78c49099d077611e89c0820b32942eb8031020a018430a863915921a4c3428ab7171221e420288a512022fba082c0610b6a1f645318ca500c21dc434f827b157a1fb430186050bfe1a840e6801510ba09840ee836306d630d4086810500be12640038950915f11943e9483b8f5e226453947718f5e22643f58703137d1b8e02c828113c517862f089428b3304e45994471886213244e6446b8ba6133432e41f7893607dc252406180c220ba024c04908d50f562ea81530ae5018603083d508621dc4238883a87ab1dc4030847107aa16643714843904e1d263f589bf0f5d1b8e23888428b3301843b8898908e318e434784c311de2adc2cc8603087225543448b0108e22e222ccc4c30d1e27321eaca1707a911c6205849c87ab1dc423883d513421662238c77100c2166c1ea89a1139a22bc34880910e9211c43ec8919057a325a238c4710c3e1d7c3858b9f0dc524760118c649233119c3dd44718fa611c43e743d59312) (q (ReplayFast.packedGroup 6 0x28c2598063007d0bfe27d80e307c10aa640087f10f961e7416787ba829f31143be88b506010416010802517f2053c154408d801e0a240468331004a0412110c66f149a20c4335877d116a0a9432240ff81fe20420dac7fb0f2e1cf43dd87c481ff03fc0108025194a06d41c681058b6a003c082828911ae2c820dac0ff004a06d431e8ca50d32130c09886610cba27bc27182bb05d22f7c2e185ef017a089420c83f11462083c0c18009075a0ee42cd8941105a20943e587510f6903fe65282ff05d603fc2da838c81ff329417f82eb036a18f42f780ff004e13dc20b84d9026a002c120822105660ac427981b70ac2149a110c66f14c60aec5838527094e088436a883912921f2a110ca4d04421cf45a842218fde0c3c50b4135882e0e94244872281ff0bac31e802309f6028426c807501e603fc52086290a42148c24e81351376088217fc1b5194a0e0417f838d906220cc39e83338136311217fcca50b6a003c0828289066618bc41e82fe870320f409842eb8c7a1a64261866105d62f7c20c89f6836b32942d7846b036a0e0400888b1071a0094590851f0a322d0c1ce438d870206d4652846b0b5e06145148950870306d4652846b0b5e18f41c0802100ee05e421c8243014600fc03185c482f32f1c0108025071a002c0bc814f0e510e362878479071a15b44ff85c30ac21e942ee84e307b611641a486710efa22d43228643016e15c43f082d1158915c648c884b17410e0665281b508d616bc31e8a29004e13dc26c8bc7070226f40a78969137215c44f48397032e006a4dec9bd070126e64b489b8870331cc1c04a2988d616bc31e84fb0142136403a80f301fe290431485210a4604d46128397044321fc1dc41b5994a11ac2d7863d044206d4012839d000e090c05185c5147a0ae418180170ac20f5c518439d8c7a2f1c514824103720ac415c839d013a26e42b748eb848623aa514cc73150106d62d7846b036a06144a8446b898611aa4a8c02709ee136431e8bc71472293c514838d072e15ac4a8800a945315c454087551451293e2b6856f071a1d545da82b0947328e42b8856d12d2023a51cc38d072e2ed4005839d0ade25460cb85dc873b18f43aa8951011d06d627d80a1020613641f08bc70ac206d41ce89fe844316bc31e8ca5001e04141448699044200844ad851d09b201e461742218442061c0a789e9160606b2518c63d03720a9c5fc84a2945309041584a27847618f44bf82b1013a028c3398c9e93cb27943364a2580da1e2a0ecc6030c7a076424f4a238042009431e82070b920ae415881a7013a023a50bc7ff0f921eec3cd46718fde0c3c338421984321d32353c2850d4d11ae31e869908d61982500c9ff0ada0f9c00d448f82b6123a067c0cf067927fe2b881e50ad92416526890487c3028431e83e1184927e611481c487c3149c1f0813482631a64261895502622f7c1f6852493e30c8434449ed801e0f940d589eb024a2f2415845798d3615e24f1c09d0b891f562a48b768b8b1f5415b41ed8c8e19142e281ec93c30efc1de83e90835210e42187d893b712945c9849e9283250440f8a4d139b209c4e1c7410f5d2706114878680c7031c03149418fd225043d149bf83c605924bdc97b069126e60f38302838b071432349b18ce60ac24d3c3210d2a15e62bc8a10934b13a453f49a1850e23f24c4c159183d253631e894c930b08d435848658a0621924b4c01712d125de2b7857107e2123c4b4c0150bb90dce11d863d06e6028c517834304ba00fa4b1cb170c7a006c04e834292b30a044ac45b18b6209fc505495984762c5c58c826302b6015400d429f853e15d24abca3d0375254604e82b8805308a401488ee929b140c194868888d711ac5ef41318c7a1974098865e91df08a418788ee917b22f43b948ff91fe24e24a4c229156525162d7863092871f64413853b003a138c4a289430ff5251600e84f91065250e20f8a66927b05641bc81fd835a06a40fe8186924716bc45c48e58b760cfa014c029158123563bf88bd84521b1a45ccb810c5122c61458630911b0044590488b801e16d451f850b01de039448548898d1a230242bc3ed0835204e3558ac30d51029621880a48feb199c62140a9800a02a23e9c69911791eee1148a6e8f1b13243c645798af227c23d2c63d0f49136631e86ee82eb1a7426c407184de01c403781748f53199c1a44621984a18821cec63d073902a65ec80a88eb7146c3ad474f8c6e1d3a0d1c31d03450d0e11d83428b1309042c4478d96da109232dc63b17c915e632d85788f0300645e247718b3a07d2249c23b14710636123818c8917122c2494391863a0e421c0cbf9070105be2cf816e80d71134035472984822522265c63515210a8626582a08de308ac63646eb965a2d0a36cc23d17e51ad621a8bd48c8315145b5462b87e62c4a2f2c6191761178631b8a92851f0a4c14743d58a920f52235c63508d512ce31e86d888ff08f437544458c6e2d8a217c1e7085d0f9614185f0817b0f9c2ed401d803a02f434c8ca48367101c1df40bd803a06cc31a84c31112255432e81e70f02270c05e82fa83671dc403088f1036627bc61941c18f7e062e23687868123179438089b080ff0de40ac81ad0352086c0c3401d80c201fc00e827b15ca018403f801d04f602443fd818b0fb2070441343cf8856) (ReplayFast.packedGroup 6 0x3fe00580ff03de179401340ff8bd60eac2c74087803a16a4031801d0d262952031c63d003a018c098854b0a9a021c05080f104d503461078a090ad1021e00e85a9010e03fc00e81310a9a152c30780630c7a185c28585090016103420880a30dd6164c1528181050a22ec0688347082604b2043c01d0b52021c07fc01d0b52018c0a980ff081a142a07fc01d026215342a5860f00c618f407f80250016028c19882a481ff03fc38881d90b2503fe0d780270b26002c10180fe835f24cc10380ff0015054e00e861700c604c40d7815309ee15342a5860f0c7a18a431786990016009c0518aab0b8a2a741eb83c11622083a135c021055104c6031826b01e200740988021004617d430b8241053d09ae00e85a900c618f400e861705b2009c0f7816504d61844618426b803a18f40da801d0c2e018c13582d9881a10442c7429f8b5205fa098c01d0b520a7c0988063003a185c0c18509003a18f40988063004e028407883a705532ed4152c95705710a7e00e86170262018c27d826b83de05a4013816501fe2c320d7c5190c51059610182070b21054e28b86288263007430b806308222dfa096c1bb0965018e652801d00c615142a6854b0c1a04b40fd800a825b00740058b43124206ba031c01d194a018c2d480878d3e295400e4063803a16a4135806304820024002801d194a054c0128023026218f430b832f02f604940968331057227a4248808702ca26e42b740878c2e0ea420b862f1706149c043801084d7007431e81b500c506be20b81ae80c7018c112c5a90039018e00e863d02a62fe40128617065e018c25280a300160eac2c784050302185c110c3bf033618ba0a9cca5003a054c0cfc69f12bd054e00e85a90442090431e801d0c2e054c0cf819d004202842fa82b7025a16420cfc241024a049c2c881d90561054e00e8617194a08840c1862f000a04c431e8153033e2c5c172825b1622130420c819d0c4226ec1e0419f8cde0aec30b8241033e26fc0ce80210bea05fc2c8830502ce20c432287c5090a1dca0cfc24102f62edc2fa8201146607640cf8a2282a732940048005026200740b289b90ade15b40a9808f075e15840618526844300742d4801d0c2e2fe40c18b0d03f718f405181fb16850866504837f041f005c50340cb882613840dd80cb096508160db82b683f71dbc39841ef82d21c4443c859083b308342fa41158b7a1704335407580ea045407941b5848221d20d7c3a905b1068e34d8a108343152c2a6800a830716542c7820b0be905fe31e859102fe04b41ae802682f32d0c00541698b2a17242c741658b4a15144bb81550015018e20584070b1d00760318ca509f2007456483290c721854349868510f22ad409886290c5a16bc5a684170a4a14b42eb84c50062043c04383ba826b19bc531864d108e207a082c28110f9027625280a305562f1c309408d880e0ee2031cca512863294031869f140a18f4046823b141a0b6c13d839112fa25141b582630ce6043426782b6811b3294031869f011a0c7c18e802709ee105c296810d1021023665280630d3e281431e8579011a175c04e84f709f6009c0828605026a0594018862503462f8c26083f50a5e21fc3ad41658d3e28143e0888c826b18f420c851b17c608644f1801a813b018c652869f0af202342eb85ef0c7a13643f68be3020a180430281d90562028404e89eb003616242c2800b026a009a082c063194a1a7c3168287102103fe31e88ea811b3294031869f140a18f42d787c10c520044302808d09ee13ec59084190a362f8c1b382b103f6009a046c69f0b5e18a43028601140a18f43f68be303b20ac404e8755003606fc23d4063811a018c419881f149a27343f5406380c60414652846b02d225a407f8b170bba123c0ed84b281ff3294031808d020a05a42e1846b106620c42d783050c7a0f6c2608419072e0f9c17f83b915560cc41cf80ff004a180c1d6849b06da138c0b241698b5e08ec31e81790c0218342a48bc7081e23f4051837305c6056c2e2829e82cb31143bf877d0e0a1c944b088b513ca190c05b816914da1bd4231858304d6291a082c08d00c6041451382bb05ce20c462c876d112620cc48287ea820b0234031863d194a16bc23585ef106204143008179030610641cb83c100220594419418384762c5c0d085dc82f315bc2b6815502b60e5c4b14165820a180c30085af0c7a32944ac8281002e00641ed84c108320e5c1bc8225140215b41dc81830936170c1cf8a2d09c60db441e820f035e2934334877d116a191432180b70e8a1dfc392870502ca05a63fc87e90f5a107c168816908c607bc00941658a7616fa082c5af047618f420788fd01fe001421c80a3147a0dca07fcca508d608ec31e8bc70c262fe40aa8976811b32943fd80ff011a162a07fc063194a03fc41985b504fe18c434c823b115a18042d885d70cde18f439e8c450efa22d462c86430576129c60f897f0db2055c051800b12c60e2420c83d307e903fe2da827f0c621a644184063994a03fc1828063020a02340b282211065059631e86990986198432e838105d22f7c15183e702ca128c3068c4f17f1053e47787c4820b32941758649054a06d2031c0ff060a3294235806310620ccc4194063994a11ac2d780ff060a023432482a9029e129c17f833100ee081408281790486))) (q (ReplayFast.packedGroup 6 0xd425f84f91146084c01c849b0bae03ec4dd80310046105c20385250a4e0efc34b80b9021e020446e40fb896e00d2073c5a70a8a27fa06fcab701d21a2a06ac831023e1f1201ac0351191032e2158726818314d441140a588621c52051c3cf0e4d027606a829c81230a9c4378662811b09f4505407793a223ca02ec5e10cc100fe2b2803080731a3c2384037859e07ca01ac077006a017430a86390072032c01c803508622ffc30a85a90c521a3433780770d261d4c02e8639013a0e2c03589db01ce00dc04f8027018217b42f287110b260ecc044808c806f10c42d4875317fe19bc04e806b08a22f34253838b13b6039c4dd85d7025a2e6c2a68875026604a409780df047a165417e83b303d2022410880370fca11b43c54037902a02441a987770d7600dc05282cf068203ec3868788807300d42188bff0c2a16a4314868d0cde01dc349875300ba18e428085030cee02741c580390016153443a812f0b2100e621885a90ea62ffc337809d00d6114424680c108a2129c1c18bff0cde16a43a980390a62183c01f8065145e06bc471883106a61dcc39b87050fd62e7c1378307037a2e742ad4039804e184c0b48591118e00e41d9817d165d0276218844f08a6129c263804108360f045888085013a02443f740778c2a00d42d486290d261d4c2188639036a03fc0988153004617ac1d48bd1122628540c0860f02f2002c471819b014601dc1de844d007d054e21881fb025b316c218844f098e002c20d83a7077103fe31c8431006a06d430a85a90c521404281867b004e03fc12180a309161e7a073c1f707ae276c00b8b96819717ac38b408d9062032c3f5406194f6278201ac0350d1a20c403080350d2610c431c812d0b5e0e645dc80e70a022f1c05184a5171a0232096c05d0fd600d434686930c2a19bc089812b11c6209c40f87c518ae1eba089c797018711b440a40c182260304062845080c3030c09680610c2a18bc144805d025612840968061006a1a4c02e8615086218e4420839901ce2ee42638453004624745e384990a561a2a096c0350d26017430a8501018604ac47184a10b5e039a095c431164a0164140885f0502157c018862e81cf10c442083991772131c59c841b0771030e30a805d006a1a4c34680c30fd6032c048c7dd060e0242061c8ad0185032e3cb88150fb2212440140c390621fac3cb88150fb2210c3808802814b2b9c01b40918fba1fbc40c879b01221f2204ec09d0f9a23e43dc409d813a2e7c3b987770df61aec5988036813b16dc42a87b6806b017430a84310c7200d401180250a02039c3428879080a102c24d84a5179a029404e82ab05460ab430980c301a2283c1e380ca81a309fc38f40c388e2175c11181e9025605842a7890100222862052c0350a02185406140358c2a18e401a85f317821a1201ac035086218e425f84b709f226ec24d403580ba18542188639025a1a1c19389cf006a24040658b9f0f8a01040358831089e129c0e28c6b177900d602e8615086218e401a86130c5218b406585b504ae0a2a01ac327006a273c02e86150c722f1c2eb86290c5a032c2da80a50516097412f8447179900d630a84310c72034401a412d8c2a18e42ef820d040e1a24096815302bf132c21241538196013c3168085008224043148a0f0862054c3098227118219bc2eb88310062113c25384c7091a106c1dd839f145a002412282b50576207c32687730df62584127857b0f85054e59c8bc70bae00c43cc83bb0032106a065c62908622a6422980cb114904b630a84310c72054c0af812d0c262304314862d0bae00c4492825708a504b631c815302be18544558b39086200445e385d713c200c41dd812d089d057e21884c902be19842658b0908a9054e30a863900ba054c46388ab051618b2065c4310c5205b4229405d8d2a017406586390a021c22065c6390d2a01740bf80cb004d05fe191877481870184314405d8186017434a81538c2a0346460895c8187032c34a8615086218e40618501156a05fa061c05d040603440658b690d2a185431c80270646030c343801104022ce44f0886902a5080e34a89a705e9034625f84f915922b4c43e405d81961a5430a84310c72184c068800504820174013850102ff1a142058b9a80bb185434a80d10c7210c43098241139e08f40028b6906461a1c100817f154e0172068c4310c2a1a540688639006b184c12189cf006a05fe31481538862114c0b688a481870a1434a861506461a9c10d868906d2030c51b40d18862002c5b4838b0d422492065c6950c72140c19280e6810f185c19783a9082e088203ac01d0c2e18f403180870046140c19480a1129a2ad4564868d0dde032c12082b304320b940d780748197028419485030042008c31e8865054a10dc11d849f0432104c4c34087810e018c31e801d0c2e1a541908ab50eea31ba043c01d0b52018c0658501010e18f400e861702fe054c00382430146009c2e283270eea1a3406888f1035f0a043a9417f8a9a09040138b4d0bda05fa0a9c0630196140400e8617004e03fe2f6800b074e2852065c08700c618f400e8131019616a407f40cb803a18f40318131000a10e40518b43004e12942f583d11366032a098c3270bc903fe00e80ff0a9a018c30b80270bd6244a07fc0630c7a007430b80ff0a96002a096c3eb0835) (q (ReplayFast.packedGroup 6 0x2341bc893d123e08fc63941d789a619820ddc5af02120e640f988c116220f0428f884108ae18344d741a58f2e27bc3d741a184f62272099c3070d320d04089405f80be0c1c346806306a62d0c5558a9d0acd0186236879680bf0d0411d82e70266111403081a1034a098c4e8805e834b068403080750266111411d82e704fe06944e88c9e834b19cc4e8831e8343068409984450baa0b9c11d806100ea0c1c1a08637099e0d0c00481dd0c4610ec43341a186820b9c11d8989002204cc22283070c6e098c57886270c4605542b585630016184c1bd83bc80c304cc22280610a0a016c578856b08ad01860308133088a176c183834107e20fb421281bb00220c7419240d1889e11441f8859680c304cc22283070d1a1a6c34c834104760b9c31b8019002a076c06881a5163e0adc18f80110c4e188c0508431084a0cc45fa802503420182099c3070d1a1a6c34c834104760b9c31b865506a62bec09989c709ba034426d81d7036e004413082670552002c311844906662fd4011837d10e104ce099812703ae002c1a380c9069a098c2a386270c460dd42b643478016017c00d826315f20fbc31386d2860f0b9c31b8661060e0d1c01a83538992018a183c2e70c6e197c33083f3060e08ec002834d0036124c0198780869b00540648af8868f0b9c31b865f0cc20fcc183823b15f6076c4e3801b026603240938af8868308ec173863705022c3c130826300ea0154026831f03ae006c1a0865f07e619821a0c23b05ce0a04131804d04c22c3c03a8055063e049c0eb86370d361a344f983338476029c2e2833112fd0c7e11d82e70c6e0c7a192c23b05ce18dc13082630ec619cc02d831f97d22c7a0ddc23b05ce18dc13f86d9127e098c029805b0926029c01080e903762c7a18ec62707810c1e11d82e70c6e197c33085050baa02fc1a6815506850c0617b865e8327239c2f383f90b0105ae1148a46801b1d7442781710eca1d0c2d0857d0bf209c413680d90a7a16040b586b900da01bc1d086a9001a064a0eac1d5034d0bfe11588c285fb1a4c4af419d8452067217ac30f045206c2084c1f311f9022602b810901110bae59b84d303ce253a174c41914350af62698450856b1f0434f883b078d0abe2698840855b0ad430582ae855713444ee42a987de099c1a6844d09bd0316292852d018a043a153c69f14090a96219839308aa10bc2b942a38c7627c214fc3f1113d00fe01f84b6851f185c456426b8daa00d4122416d861e05b212fc2b7056203a4575425d94960a3c63b4249861e1f8a122c41f13a9090e3f784ad0fc10906471840f00b20a0422b862f076e1b8a112c8f9177a1dea111c63709a60172110c8f7061e308c3bf421b8f7e266c3f242198e7a24c43e2420584820812108c93f0035083e2e3880d103212a43ff42038c6e197c32e82e9138906c616781b083531ab4592842f0169061e55180590cb22a6c0b1c39508ad041e0d581a9043a058a080c01b0a0a1762039c073001e0a0c045891700b2329203fc507006a142a03cc107140501ce141807316be01645e5810108a62c9403c83ef042101ce03985b5189901ce0398283001e061c011810100fe2d7c10180091709080e14181870202280c02a8b5f00e6003c0118b2103fa055c00d84191949061e0398283001e0884501820f0406043408388ad030e009c2008079078200140fe81570ff9061e10180730506003c10d83e5035605340c340738506003c2d6821900e6009c1d482030443013403c40738b5a0a0c0078bab00e603b4080800b14060e9c02a83bf077a0fa40e68361003508660be821b0355084611f88d084070a0c0078a03077e0ef408383e9039a299400d4187830e00940108202841f0a0c23b800f041e06ac1ac8a02841f0a0c501800f050618144688265029a0434080808b001e083c0be858d004e10541df420f830e00944f08203875a07ee0038078828b233c599813d028a22d429a892d12720f7412482d70e4e004c2168ac483ef19741f6852e83e716bc39d41c58d32197c32e84d7153506f60de8995003906f614281bd00c6292c3f8827f0f962004144879d0fbe0af43dd41bd84fe1f2c5c0880105121e7402382850fe2203c0de881b15ee20e416784ad13f106f6239879c834b08ec1318b1900b6218a0cec30f16760666382804282ef1f6c47c87c681e719dc33c80f281fb2cdc4a780c70a09033631a806a812320c421880cd0c6a11c4264892b0936024407e8804812300d435284c90c6a00d425b8a9913760f8c1c5806b017600cc011802517be2ecc0488b2a825f059c2c940cd905e20c440280cd120e03f634e84c30349033641780cd106203f448340cd905e033441f84e3006a0662066cc4d019a1e3441840cd886218f406684bf09ee13ec417883108de23742278797180a1ad41c5839517be165c33181e5033a002a066c63d086200d43528831099201742274035806a04bc1b88176806b05dc01a82248157056c2b7401f819a02ac00f41818b96173400941798e4e240c1364177905e00d4483416d8a6a1f9a0b0c1010b71054e0bb8b0a82670d3464f41318a9a05ec19740fb905e03ec40f412f806a3292096c7d90a6a1ec203bc66100ee1972094c36701060d8a08fcbd30c3d03fe114877a81f7168c3d740b99046236c41540398b66267a01ac4310c72) (ReplayFast.packedGroup 6 0x14cc34688330e7a2ca402f88088137018c41381f30b5e1a040808af70f5e1cf4419834f02e2329c336406392be202c03188310d32205423287fb02d2084440f88510732195447d406382a620cc0f5880b02d2091c03187050c2e238c39e809b0432117433641eb80fe257c0a9863f10161a8c3f58833035e1f1439e81ea80c71fec3f587730f8a212c16782cb1012287c0a988330c2e018c34089a2842b1b34418869918f507ae04d81eb15e62022108c15312be1fec10888310d320d3c40a87eb00fe1ebc0a1883300f608a439e8215059a017c4048b49165208843bf85370a7201bc37d86a914d6094210ac14312ea1de437b42118fd601fc4af81531066091c31f86a303d62024277809b11ed07ae0a9883311ba077e02082f482a7054c4af41bd8452050c5ab41b58452050c55641b38fd622f442541a78b521f020d1c6171689054e01a86950d1a1a4c3f58153101220c440a84ab194a01fc3d781a30ee61bec0d787c5059e27e44ba80410272050c3e8881e83470f2432387c505760a04587419b859e08a44c041538d1a20c434a87eb0fb200d44048693102a12ac30b857702d208ac1e487730eee1bec38286bb0336207c34087af03d6287409d8152833700d4404868d10621a543f58693102a12ac3ec816907921dcc37d875900fe1eba0b4c1af0f89052e470824c81ff03c40f740e188622f342278451180a0e542cb408f80b20382023c5b500be011c337808f051209fc14287c5045203fc46e84b7097e01041e38c05106218f411240ff80be023c13f87c505121e5c142866f195201b40cd87ea811f18bc023809f01fe017c0478111006a205433785ff0c621a8c0a584a702d2190a0a5c431089e11441ca8c050716165c01983c700160874007814b0359066e4d4819a811f18c4047803500be011c07f86a3115a1b64218860508ee084402984c7117e002a07fc08f008e237425b84bf0c6218bc30285ff00d6301401980ff127e1b644b1838f001503fe02384b7097e301460488dd08620f1c07f849b0a3a242a0bec73d042a279207fc9bb07fe003c0d9408f80be20c402f85d7008e05f425b803111ba010415d866f01fe17fc035808f072a2c5a047c04702fa017c2eb84b70062237425f866f0576010407f85ff180a0ad406383c7011e0c0c14481df0be103fe44d80ff0f8905f615d8035013e017c40a817d0221066e01a883282fb19bc32281698eda224c4d288328223017c418409f808e01fc2d5861700be00d414789950c520a1404f86070d46029646e84b7097e125a04fc5ab0c2e18a402f8035132a0a14351809f008e16ac30b8995050a0a3c03f8431006a237425b84bf00820f1c4b784a3093a18f4271893309f605a45cf817d04020ecc0d3883302721ea43bf86fb04a21f1204fc047132a0a1402f85ab0c2e18a421880350346044401380a50b22163c0bd83a70016027c0cd84bf09f60cba0cdc0350c52017c35141118752164c0cd83bf082e1a8a052c607051e01fc08880a48347011c2d586170c522654142828f00fe017c01a802502fa2edc30386a3022310c446e84b7097e0f1c1e540a580be00d42d586170c52265414286a2808f0074023807f85121d4a023c07f003a16ac01a806300be02940de866f0f2e044402387fa822303043ee8c7f10d61fba023cb9f0f8a011c11240a5814a1a7c47840a59176007203fc28f0039017e03f805f0986029447840cd86d60d8c0718110814b01fc26180a480ff017c00e8617006a018c31a807f019a1a64534862d12020a1c03b40cd80fe029602f801d0c2e00d403181af11c60d1437e88ae80ff017c478801d00e31a644af405f80be10940668a9880bf13240d187eb00be0dec1ba881f0a6a00d4419805f0f8a18d41b98699099210c41a78071036a29fc4138a4d0efe1df439b8745014a2f7c33185c312da16f43d783c31116126a038c035106618d41b98699069e1324218844f180a028454c8057009e0e0c02f87c506ea207c0d1800b18f20db41bb838f0e9e142403f8bdf0b8627f41fb87a90e7a06fc3bf82290c0a1cdc3828a2100e2166c16c882686eb1324218863506fa113c54c805706e90df602f87c506e61a6401a83790f2d0dee26484310c6a19d21bcc833069e01b41104375873614145f0437382be01d21b4c7eb0f8a1ebc1148a4702e21c1c29d87030e7e20cc42d857d0c661a344b94185841206121b3c7d30c590d7626b889e86b310b4009412f873e04ba1a9c68701e2264205fc3f3085e02fa1a6c10d0a5d048629f8727024215fa080c6151111015602a896a815716bc20786010c0a02ac08082f905dd0d1e2a4815c868727144a740ab8baa02aa198c4fd06610cce319817485df0a04177421f86ca0dac0ff821e820316bc080433189fe009a197cc55089d0c9627784ad175d0c7611889368567235447b41bf856e0ac40748330817f0acc0df80bf0035014618e845115760144005424b8a7a2a1201cc4350866002c3068399007107560a581d504950c7e2378796863b2efc4ec43078ade15b40ad88c480b7016c26a845085cf10d4219800b02aa13b2154c9210a2a0eea0b4c2d902d1099e2c8832f0be9084613b8a3b039a084211fc3f108a908d611982350d620f34243422d80b20af20eecbcd164902ce09e8001045a09340598a48811b09f400785b302b2)))) (q (q (ReplayFast.packedGroup 6 0x7c43d187e30fd205c42138533063907c640487af104e109c299890e827b1a4c30a82fd03d6063c0f88633027a2b341a98027064612820f8c1f105fa07fe0c783710b36207c01a87c5101219bc53184270d7a1ccc2ab81430f5d07f63f587af05fe209a0f8c6150d262e7c0f5c63b128e1a14193833081072f7c22b808303ed077e31e8c04811f09f404741dd896228aa067c311019d074e01884b6837b2efc48841a98c06113a0d2c8e70bce2bb2028c56f060e056c0aa805082bb0a143a94125824a05720cdc39910ae106c46f857500320d1a0ccc69f032b07cc46041938d261854319836683231a6426986030bfe113c330829f0cb9063e30a86931155061e1fe81f10d9505be51a815500a505a633f87710d85054e18888cc829f0cc4344414b8bfe181c3b9876d0e0a224c42688a704e9050634b834c827f1144053804e827b1a343198ad481d7199c4bd40df81d6037a028c05300a104d621881dc81fb134c07e40a788662aea029c433014d002e029800a809f013c005404d809a002a01ec03d0015029e21a800a806700cc0054007800e029a002c005014d04ae12187e2822f187c2d087ae820f00e442040f980ae135448440db803e044a06ac01f0f2d014626a805080f70dac03d8364816b007c40840b38bee190c21f85548157143c272804b069d026e31988e907e6197a03dc1ff12f9018e319805911d209e405a8337138d012e01a8808803f007c04d880900c6007415082870212207c05987c5104e14cc218843d00f608a405588b50df21c9c06b87af034a0a9c2da88e30d36205430285ff106227ec214842b133a036c02584b50025012e00787c500f61b5c358804b022e094c08381fd110203540ca89ec81b704e409e83e50d62087416e801281af08a4299859f151502ae00f809b1012018c00e80b30f8a08a405540b388620a1c0ee812b00b20bb423b40ab803e0a1c031809b10120074084881f006a20cc413807b0156011c3d740ab8efa1cfc38186ed02e2167c055816f0326036c35f409b803e0a1c19a8063104e01ec04d8229135a20cc05981a5128a18c440f859b0a66050c21385fd0e4e06d445081d301f102ce00f82870d3e02cc40f8109194902ce00f869b10621a7c40a84ab01360a1c03d8063104e26b44198229066a14cc06b87af0b3e050c0a582d505ae03e446788b50df21c9c2218ae301660d6207cc59f02e21bb4381873f0efa063c06d816f0326085a06bc063104e14cc2a8801f0d3620c434f881509560a1c04d89ad1066139c11482470b6a238c30285ff084e2ca439386c714ce0c143be872b0fb227b41ad8ad8815705c42cf81908137007c143809b0b5e04243e08ca48137007c14389ad106613bc03188270f8a01cc3d78171103e167c53e401f803e16d400789ef05121fac03180d71012026c340893d021218543e287fb10661cf410a409b81ae202400f809b0fd602ac4718615106613bc07bca1f175d035e00f89ef013618fc3f58063006a007441980f70d4502ae00f89ef013618fc3f58063015620cc35180d71012007407bc32b11ba077c3e240d78136007c4f780ab1066129c0318827103e14cc3f584ad0ff6238c3018427164a053a055c0350d2620242558814803f026c3f58063104e1ebc05580350c2a202406b881f0a66007c25384ad0ff609043e282cf084e06f200fc7af00c6209c06b881f0b3e026c3f580f706160c3418280ab006a202400f863b0c2a05c4149819b0f8a0a0411d81350ff6108407c82cb057626c413040f98a660c1401a88090ee61db44b086c70e1e2d3c46c85df07f61a2c36784e30469035e3f580f706160c3404d80ab006a202430a87af003e0a4c03188270b5e103c1b887c5102a0b3c11484ab13f20f240a580410ee61db409c813f02761f4437d870f0ff6108452280450d8e14f440986b10dbe1b3c1e280d681ef026c05587af00c6209c0b887eb0c7e03dc3e282cf04522c2c38188b50df225d412781390286010440f85af0fa20dc465083c881ef026c05580351012185400f87af0fd6018c4138281081e08ec082862f103e20542cd84ab01ee2c5c58c826305de03e207bc23b006a005c1ed80f70576098c13080f9809a19cc32d40f78a6605c432387730eee1cdc4b086bb028224bc46c833d06760fec07c80f6826b0a04317859b0476103c31f86ad00b20aec1328139026902ae3d78063104e05c43f5801f013620cc39e80ab0b5e04043e28281081e25640848601072e1fec00e856d1012170c192410183322c2a055c8330f5e018c41387eb103e29343a0401f80c6007c41980ab102a04141b885af094102ae03188430e0622d400f8833006a202404d87eb0fb20afc447401f81361fac3ec82bf00c601ec421801f12ca1cba00fc7d90fd60c243d78827108608c40b889350e061c142f385e90e161c6414c801f0679026e41887eb00c6209c04d87c506821f64055868d0d3220cc40a834f08ca1ef43fd877f030e1c1430288e30e9102ae03188270156207c29983410fb20a044f78901131a210c30185ff0e0606a444c409b8fd6018c413807b01361fec6168465102a1a6411481a502e2291c11487030e7e2b0413889231172117c40f859b11b1026e04d881f048e1fac031882700f604044f781a502be167c404842706d21c1c5c041018452018c413809b103e) (q (ReplayFast.packedGroup 6 0x2dc40ab887a808b20e42f180b880030004486403d80362efc38a4003977e006c1ca81a880030b1411588b50df206040cf8139000600043da8769049e2094020803d153e0644400403d848e060400180010dfa143c37c82c50456093c0cf87b502760b0445a8b6f0c8e0f7c359872d012612f402281a28003062403380ff00ce06240c08003033e1c2c45a82c50456206c4478b6f0c8e07441ef86b30dc200f4095800102360272033c6f9116a0b140338646807b067c385833f023604aa001c6f9116a0b143238067116a2dbc162864707be067c0e8870b04561acc370811d0006062401e812b0002046c14b829d062e0262095c19f116a2dbc0e882c50c8e0f7c554411d8a1e047207fc22b033e22d4162864716de0f7c07f872703a2143c37c824f088200f4562411d833e22d45b781d1058a191c1ef870b0df208ac18988ed049e019c0958441034d00f60cf88b516de0744162864707be047401e41a3897211040d18012834f11f4562412b916a2dbc385822b0e4e0c4c472411d916a0b1432384b116de0f7c385822b023a03fc393410b8c321a5c085812b0bd6234a0c0c03510121be44418093916a0b145b786470962024c0c041a38a821c9a049c3df0e160b141158093023a1c9a049c5430b9a024a095c6870d0a0c8c19840938e162a1c2dd8092823b11f4216811b0de1024e049829c81ff0744373811c81470b6407f407780ee028c09588b5058a066462c419f858a26da03bc8b5058a316431f866700ee04ae45a819f02562bbc40a412b833e04ac45a82c5034615440f641a3916a0b145b785c3003a1be43fb85a50a8a1b020cfc0a30256067c00e40a381461faa095c0a3116a18fc0d1812b1305068e45a8201038e1be4162869f1012069c0d18285041229a41014209858a08ac1278883048e1da454a87608347071c404869f058a068c10188b5058a1fec256893a840722d416587f6838f071c40442018c7e083c4c141c78456071c3fc8245148d071e45a82c50595028e45a884b07920f7c385830911da02bc11581c70df20cfc36486e90d56199c12382931106046c05181890529028e051811d8aa604720c8c39908a6115c30684a7032215ca0ffc56d13fe17720fec2370d7907c631a84c90cc507160f180c70035030e06181c4833b19a40ce866a838b2ea440f41b58f2e252c3f5419d89de09220cdc419072e0f020cac01f11e1064e140801d026a016447a86ac8093016402441918b86192a0c7c2b104be06fc104859082bf057c00e40c5804a0084286407783e6065406289a10d45017626986990bfe06440d4805d00ed056e26986990bfe06a40eb81c507e22a6a062c19502121a8c13d828500220312097c14f018704bc41880d5149a185c0ad8af70185052e23480d4825f035409784690ff504be0ad8a4d0c2e04bc3f588b301b504be333833502b61cf452680d50bbe01b40a58809084e13bc579877f0e0a1c94139812f08c5052e333863f066a293430b815b0c521a8c31781930f8a237412b814b012b063c04a414b8cce18fc19a8a4d0c2e056c31486a311ba12dc0c987c50fb201ac15f814b127206ec40f4193833a03520c7c54b0a9a002a041c6990c5a134c31b822303ae020c1b340cd938e10bc0f080cc82ff18ec494415b8b5229340a7c833002e036a0a1c46d01a904f609e85c5093e128c2048026827b0284430407b85e201ec130410b8c321a5c0bf814e820b091c00f80750c7a029401a87eb06f20352024c04902b6246c22982630726300a024c265009209a2062c3990b5e0f041de84010335025631e80750c2e2c9a034c4ef0f51012630782a51805005e00b85af06e100f62588012800f001c5da4017807a063c00b813d018a0cc42f681f1103d00f634986150c5a005c09e80c50662081c2f6867d0d0613f427f8035009200f40828b1104760ac415c8b1705ca2c1c00384190a5e0eb4154403d807a1f12024c03d002e04f40628331040e082c33e86830f8a1a4c30a862d06e2041411d82b105c6096c1728bbf042227da01ec3710b3604f406283310bda298c2ef881f006a00f40a18049083a17ec12289710e7e0892024c18f002e04f406283310bda207c02481fd0fb1012601e869306e2166c09e80c5066217b4531881f036a170c101866e807b063c3d7402f85760b1415887d8802f1a4c5028615157a04f406283310bda298c33e881f006a0dc4568859b002e18fc4d38193042a1f645cf86bd0ff61bdc3e28a9f005e170c32f82f3068500be36287390da21bfc2ab804902860e1c3d38785012a01a40174017827a031419885ed0d26185431683710b362b445028abd040e080433e868309fe177c01a86670cde175c00b8b9f03fd005e0088a63007a18441138bb5051a08d400b810b0e9908d60038b5310da0ab420c838905760d5429783bb08a6129c1cf826b0d8a1af43a1876d0c9602e201ec2b105720b7c0038005007a1c6a112c427125e201a062c13d0d2618540628abd054618b44af8b9f044a1a2431981fe844b0d2c20b8b88818b1a4c1128235169a0ca420b801f018908d6349895f027a2174112c81f0d261854344863b12be063c0f84217841a2fea10ac035048a064c213880c827b04f434986150c5a09fc1b88abd03d6207c2d481f0842314541da8457089e095c306813700a507c601a87d9143a) (ReplayFast.packedGroup 6 0xaaa050c5a70732247c07381250a8a237c082896903fe2dd449383c10102232419882aa80fb112402080390732039c2d3891f05ce049432089cb0c12151446f85c3014607bc10680e300fa0f042938011003a17d41948a51100a05da03ec0e301d2085c02087550b86249c20d81c50a520adc0798b9f065a2b1c62e8a568017014c005402f802200ba02bc75301ae257a026c04d180100c63c186bb0a260cf200ec50500ae028200cc7eb0032287c425876d1126005c48288328033005c00c80030d020b3c41987970e7a01f46224019803a005c41984230fb2029c00c8030814f000c25f84b70c7a10c40ef80a70faa125200cc0171066007416788090032129c27780ea803320cc18782f50032010420e8450803b052c00e87f902961f8400b8833061e091400c40ad83de059415640ab8d3e000c530402b805602b404b4071879a03fa00fc01f1062005c41980ab00e20c142bc831880e301c400b800315ee16d405581a1104e166c41987af0f8a26ac0b882291369031e27788328157005c0388699000618b457b85b50b5e040c4048833051604cc3ec8a63084e13bc53340a9803e0a2a048c23d168101e60558814806b00d4351406b80ae01e201fc6530cae134c06381e7003607dc1f6852501ca0fc4227843300a600fc0358b0711d22dd2035c52501ca031c00d814100b2020417d82e903d621dc516404f8176013c4028b3709a607c433186650c1218dc34e831f0fb208b441987eb0f8a202440f83090a6a08ac594404f8176201459b84d301e21a7402784b7089e1074419881f063e01643f587c5101214d427782b2809f0e2c1f8844b100a03c4327869d01762cdc30e89d1063e176c116804f03c20794048806b0fb202a42cd87c5107e20cc211800f164502a630f875d112620cc03488088123013c31f861d040a2ed404880a881e3170c05d8805166e134c30e89550cc2181c30485ff0c6e113c1c183f10bb6078418f810901e20ed420b83af030620fc531861f0ebe1d744678893106615543908c4482130c7c402852f0a4a039427180c5004e020451f859b0c36187a078c34d122204a420180f08177201405d80c7055e1414306816f089615b42cd810782121f1205dc80509a602ec08886090cc611bc2828057020e1e12088c2af100902ee40280bb055e183422585730a0a015c18f40bb900a03f426982af0c121844029816f0cc611bc093850500ae02ec3c3879d056e06343c44109814201043068609089215cc33181390576095430f408f8c1a114203cc28300f101ce0a2890c80ab003c13e80730126015404740df93fe15b41e089270bb900be2d780e0800f18cc01a802f03960ac406f8006820b18642f6864081ef061c35540e187320ef41e0840116720e8c5dc40498502012202ec399021221042d783a308ae00e402e400b80161142024c059009211fc02940d78d360a2a068c79100da086a050c45708a6271c1ea80528127016413e8bcb16490176042801080b718345f88052809b151c2a4804c808711bc3ca4033816e2b12017c6910642024a001c0db000602d200cc0430e0a00a2001c0190c2a20cc30b8603005e07cc019874b0fd60d24187877d116a000c3e280a10452129c228804103620172001c0d1005e185441980190e960d243bf87050fd60c3c301860100b6035c2288b250f2e01b44a582730fb2059c001838b001605440cb40d7805e18540198833003207cc3a587eb094e20c430a80f7106503460178615006620cc00c81f30e961fac0d484a701ee20c2050c30f0f8a08a41e4805d9056208c4068533165100fe3018bbf10b2006a019c1f302b60172018c5870fd21eb44038ae915e500be0f9802f050a1ebc017827b0c2e1f14143879700da209c114860302e209c438180d7103d00be30b8615106600643a5869f0c62166c15382588033185c00e86150bfe18143018601005e04ac46e84b7180a01ac050801901a2079c0f281db056200c401f80a7056a00cc6058136806312dc0238185032e318200cc617003a17fc01784b70256301446e81d3056a17fc30b801d005e237425b806b025604143e28617003a17fc07080190c06113c2288c05071601ac0198b17036e054409a402f82221854419861700be00740f9881509d229fc3be88b50efe1bec2eb866f008e04bc2ff80e10032181430181570f8a30cc0be89790c8a08a45f184a7089e114409e8031071601041e38033050e06dc318802f06a207a409c825082af185c302819300c104d630a85ff0c0a18040df8c4f163904ae25f801c82371684413407b85e201ec10f812b0c160c02060c90700b209e408e8915026a07341ca845300a611fc22b84d1094e107415d811b02be1d7c45a80c10462055a0afc61d110e305a060c8b50e4e191c060415785760b6c32387dc829b12b43fd413b943e190a09ac11d184104ae1b581e1043d03c6078850c823b300c30880591315046e039827900b21944610891504ca1e8415d81e3039a1ecc1188135072a1e9c2298457084e014c25381550c8e2e9c3d541038d32057a045c05916be019c007827d0206300c0fd808a81ff08cc4c240bf8b3615b441f40b986b606ac0d6817b1791027645687c48133003c141810d13ae256c07780ed037a08740b0409385c217fc3028a11017e197a033c06716e20534029406780b2))) (q (ReplayFast.packedGroup 6 0x1074301861100ba014c034877f0efa1c1435b861f0b36004c001822902f604c40078267000a05b43934005804209bc0bc806503b2081c0448005057100f626982bd0e2a2f7c027400b863e0092004c00b1536136c0358008807328743ec40098012044a011c05d00c61142004c00b1536136c17c82f7072a00f420c803900ba27dc004865707ea01d42048023021e0aaa02bc7350ab9002e02b80590016020a02bc0a50226002e26980570016114422b860917d60e544a9406380a201740368063089d0296027802481431fac27787bd0fb1027e0da87d880d701640b1404980d616b4007810d0092275a026c69d013e0d74026834c813f1a743798665043a2712024c95b01de03b4155801b013201241b04097821a175c34e809d0bb60fb404b409d843a079c379409b8c66042a04bc69d138a14ba04ac05f00ba2102043cb7b0f5d0216157860902e9020e40280248103009418f807f8b66004400780e080fb07f411c407180a201b2030c0510cbe1974030889e80db01b45b3807080c72a744dd8c0d00c501e64cb8938808f1db45b7403f807e2fb201ac4d3008d005600a803480ab022c02a402f8d2200ba03bc47909bd001623c800480eb11e41ec407189462022036c49b1011018e24f880880c31334404405f897e202202ec4311011014631a8808807f00fc59b404986ae02e2023c655019900d60f38836805f0bc404d402d8d22018a00ec27d0039005e42280168033010c00c401f8ab2007a001c00301f500ae00180be8053000c60b402780060a42012c003105d007e00188348033000c414401780062082009c83f0007050c00180171029000e00c8003002609ec142829480070064001862d0d3e205200cc143102a02d40128003115a009400b8833003e004c3ec8029003201fc12e8b9f008e009a014c025002e20cc00f80130fb2000c340825d173e084c013c80915e61dfc3be870500ee214a012c0130fb2005c41980270ea61fac1848c45003e00943f580130fb2207c15f88fe804f009c140802500261f6400f87eb057e005c419825d036a1c0c38288b50e161c643bf8b3f00761d5c19e815315e60f7c0588084804f005c41980131345006600c801e804b007c0dd8011003300643e2401381b6009c0098247016a009431e80a4804b202421380250026005c41982290052298c363877f0e9629fa014c025003e004c00c81990169009e009801f004a02ac00c401380261fac01387c500062af2013c0130fd61f1405a88150ca20182009c335004a000c00980db004e007a009c12f0052004c06d8017138620ca014c025104d004e0a78013003e06540098831003e00a402f86671486202414984270056129c016802500ba2072016c0131062017c404801f061e1fd43be842702d600a609987c480270c3c016877f0f061bec38286bb00261f141148ae916162de40e4807d02e600a404081488027004c05a8a1f004a000c02488ad005d004e1878013005b009462240138efa22d40a5830f0cce00943218645016e0b44016807513ea1fcc6158115095e0f3459480ff002500b63be88b50c86129c012805d103d009e00c809c804b036c2d48027004a000c31788b30151009e05a8133047620c40138035005a202404a88dc806b170c50f85450b4a0142016c003004e2af43f58133106202d401380171066000c55e81bb005a030c25884af0f521df445a86450e8a1dfc382812f05a2035440f8013167601c4439402d804e005c0634027902a06bc0304025800622b40ae895f016a00440168017106602d40978035033a1df43a288b5010620c403f8a1f0276191425382bb004a14c4303860f011e0f1c5d682b6804b00b400b8833016a04bc01a819d0efa22d40418831143e191415d85ab00060094304861100a6063c0bd81b904cd00960168017106602d40978035033a1df445a80831062287c32282bb0276129c3bf87250e0a202403f85ab000611441e3842709de009401180210306099c1cf816708c6031403689c0804b16ac0018027004a02b2013c5ab010e009a01ac0b5014e027a016c083006a01fc04b81c100fe020c4188809143e02ec05081670ee61c9403c85ab000608a421386c70a6216541cf802d08c502864188809143e02ec3b981c10e0a2d6c016c02d16b1025e00880b4810702d403f80030106257c008868d106604bc02f819d0efe1c14068818b005b08a44048315084e297a015c22911ee088415989670efe1df409186fb0e3a120c240802d01a60dbc35886df0056028404b40c59582289413840bb93ce19143df82cf0fc902364ef808c8147205c3af40a1859a093a046c3a1045e032a042c3090ed60ce436e86af03860a6a018c309006214443de40078c6e0b8434883211422197c4e384db09ba076c0034081879e1b92005c05316ba002a03ec2cf020208a408c405782de0aba026c419113d00e602988bf001500760ac804d011900462d3854517720e6407385a70a8a237c008862b08ad004630180390732169c48f82e70eaa1844304854511be020400e85d300ae00441e3878f00fa0ae407e80bb1881020601c85a70732180c2a2808101be004404288fd1191020605080170101028601c85a705ce014c05080818c0600e41cc80e70b4e247c17381250c82272c21880530a8a237c2fa896903fe03145ba819b0102) (q (ReplayFast.packedGroup 6 0x19141c182bb0056003401640018b86003c0048007000a1fac483801f0c3e1d744498ab91066186400d8545004e014c00080170736008a007c8050022241a004c90700120074002801f001e0ec4253800d08ae0e6c010400f803e004c004801d000a006400784a7023e115c3af8383116a191415d802b005b04e402b881e8027201400280190052241a004c00900250076483800b0035002600e80088003016c000402b96c2000200ec01d000100a60338000804f05fc000402381ea0002010cb170001007e02c8000803308ec000401782aa0002008c00100be01745924005800a0052006c00100b2024400f4005800a00344838001063e047402a8003103e187c008875f0576233c2cc8b60801f000c1d84005800a00fc002800f000220140028007023a00040338026800b005c6438001000a007400c88270fb200e416187ae800b005c002804b0026006430f875f116a053401d4019800e204400bc00100320e640408017104e1f643f58a13022e26643af84a7116a210459f85c300b5006600b80130c3e1d7c45a875d109e027c000803b094e024c42140178002030418f40118c3e22dc62c400b80020e6402c8abf08ae014c02d842f01210016419882700020044002825d0016225c509801d102100464198001000a1f6400b80110c3e030400c8a131021005e0028805012a0004060881080231d74449831315e5002608d87ae800f03040004005800a001c01e802d006a00bc022859d0c3e1d744498036800f0014003882d0fbe0184412400780020014003881d0e42225c5e98467002e00a404587f6800f001400387d70fd2319c0048bd3167a000402a801880130afc30f899900821d7c3ae8009006222d444982c7167e2bcc2e78ac4800f0014299859d0c3e1d7c3b2875d119e22d43a188930056008c64c804d000e018c3f0800986120b4a002c009001e0024017803d0b3a00d430f875d112600140238b04800b0004004802f007a167430f875d000a017402f8b25007d001601a889300090026000800908de0142004c009002220b43ef85330b3a08c430f875f0eba233c45a8727109e00ac0108173079e1b940a38b32802300cc59e80330a66167430f875f0eca1d7446788b50e161d0c449802b034a012402681690592004432340338002008c237804e804700cc01187d88067000402e880500be2c94021880500ba017c287859d0c3e1d7c33f803300022c9463a4063897622a2030c7f10b3a0afc03c405181821e4a027c0c10f29012600087cf08ea03043c44041857e187c4cc875f0eba1d9c16984b9116a224c35d82c70f7a263c06780f7067500ce50f859d0c3e1d7c4678533116a00ac3ae83b10c8a2f3c1648033070a1aac059807c806f011c4c74011815e274a004c2470003009448380090022009448380150012209c00085a101021eba000c7c50452000416780090c3e00dc4e4875f008204e445a819080031fac0008024803f014c09f40018002007c006c011120d000600a88270f8a012408b875d109e1d943a1800105261ebc2d0875f066a013c419804b045205c4275824b16b6003422f806f08b603640fc81210d621c4c18d404f904e012408b87650e86021a026c4f515190126004804900fe241a024c0811021000641387d90f5e1684000403f88de00fa002c03d1196001460d4047800a178a013c005004d011600287ee807f00143cd403d800a20aa01ac005107100be0028822805b00143ee4009903e0024402402188c22242004c0210012007c3e2802d0096109c299859d0e8d00b6002850f087a00b44154021803e002401087c5087a143c016c01300e500ae2e88645039e155a011c59d0c3e1d7444987650e861d7c01182c903b9008e45a82c70b3a14cc0d28169062613c2010c005003e20ac299859d10721f2430f87650eba1d0c44981f5000a20ac41c861f0eba224c3b287430ebe178c0228a830cd60374046401f903e201400a801f0f8a012c50f84270a6a008431d810b036500863ec812d008d007e419800510621f1400f87eb059e31643b9876d0e0a224c3d4845d0431007e00f881f100a0014004850f0f8a10f400180731061007e402831f00120a0c024401b943e00560028830801f001400f40078a6606940b44005804a00140078691000e23a400a880509a6008a00ac005001e001c017888511d21a440258277004200ac03b801b013a0052015c005001e001c474888505e2032460389d08043001444288e9005a00d2003c00f000e00141998804800f241c00780050056001c5cf8a6300260084025402b801e001404d88048043028c30f400f900a20cc0078907010a0012007c021001d008e4088279021a01ea007c9070006001434e84d3001e28444c98022804300ac0028021102100ae002869d01320c7a011c4ef06bd008604b804c801f001434e84d31422014402e806102ea075c0f380bd113e01c411f400b90661fac3ec8827149a263c44a81168013241c0124005804a241c0128805000a134c4a782eb007e115c1cc83950bb5001601288330016001400482af00220e6407c85050c1a00ac08340058016002426987c5000a2e7c12e802301421dfc37d87050d6e187c2cd800304da09bc007816700ca0224010816308a2023c00d861103aa014a010c0410db6013a002c0090f8a002c31b803d0c1a) (ReplayFast.packedGroup 1 0x12831f002a241c0008805000a0064014800b000500064838001000a006400f861f07621d7c25388b508ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457713 : (runProg 6 (evenMask 217) (s2457713,get4 s2457713 0) p2457713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h43 h44 h53 h56 h58 h59 h61 h64 h91 h100 h107 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2457713 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4122,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1146 71),(R u71 Z1991 71),(R u121 Z2936 121)⟩,⟨Z564,Z1417,(R Z2297 u61 61),Z3256⟩,⟨Z771,Z1531,Z2422,Z3572⟩,⟨(R (R Z945 u67 67) u91 91),Z1687,(R Z2619 u59 59),Z3884⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4150,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1213 u72 72) u120 120),(R u57 Z2070 57),Z3083⟩,⟨Z622,Z1456,Z2326,(R Z3312 u120 120)⟩,⟨(R u1 Z806 1),Z1564,Z2477,Z3708⟩,⟨Z992,(R u43 Z1760 43),Z2656,Z4034⟩⟩,⟨⟨Z421,(R u121 Z1260 121),Z2124,Z3178⟩,⟨(R u70 Z670 70),Z1486,Z2357,Z3372⟩,⟨Z858,(R (R Z1613 u28 28) u64 64),(R u57 (R u53 Z2505 53) 57),Z3787⟩,⟨(R (R Z1056 u69 69) u117 117),(R (R u100 Z1851 100) u108 108),(R (R u53 Z2724 53) u61 61),Z4056⟩⟩,⟨⟨(R Z472 u66 66),(R Z1317 u122 122),(R u43 Z2185 43),(R Z3207 u122 122)⟩,⟨(R u71 Z717 71),Z1511,Z2381,Z3446⟩,⟨(R Z895 u66 66),Z1634,Z2570,Z3860⟩,⟨(R u70 Z1099 70),(R u70 Z1935 70),(R u53 Z2817 53),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4136 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1153 71),(R u71 Z1999 71),(R u121 Z2940 121)⟩,⟨(R Z575 u108 108),Z1421,Z2303,Z3260⟩,⟨Z778,Z1538,(R Z2431 u107 107),Z3589⟩,⟨Z951,(R u100 Z1720 100),Z2629,Z4018⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4155,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 (R u27 Z1220 27) 57),(R u57 (R u43 Z2078 43) 57),(R (R Z3099 u108 108) u122 122)⟩,⟨(R Z631 u69 69),Z1465,Z2330,Z3317⟩,⟨(R u65 Z826 65),Z1576,(R Z2484 u108 108),Z3735⟩,⟨Z1001,(R u100 Z1778 100),(R u100 Z2681 100),Z4040⟩⟩,⟨⟨Z440,Z1274,Z2150,(R (R Z3182 u61 61) u64 64)⟩,⟨(R u70 Z677 70),Z1491,Z2361,Z3378⟩,⟨(R Z868 u2 2),Z1618,(R u121 Z2523 121),Z3806⟩,⟨(R u6 Z1069 6),(R u53 Z1860 53),(R u53 Z2760 53),Z4061⟩⟩,⟨⟨(R u43 Z478 43),(R Z1321 u122 122),(R u44 (R u43 Z2227 43) 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z726 71),Z1516,(R u43 Z2388 43),Z3495⟩,⟨(R u27 Z900 27),Z1638,Z2583,Z3866⟩,⟨Z1105,(R u70 Z1944 70),Z2824,Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4140,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1163,(R u71 Z2004 71),(R u121 Z2944 121)⟩,⟨Z580,(R Z1426 u91 91),Z2309,Z3294⟩,⟨(R Z787 u72 72),Z1544,(R u44 Z2436 44),Z3598⟩,⟨(R Z975 u28 28),Z1725,Z2642,Z4024⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4163 u56 56) u120 120),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u27 Z1229 27) 57),(R u121 Z2096 121),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u6 Z648 6),Z1476,Z2339,Z3321⟩,⟨(R u65 Z834 65),(R Z1585 u91 91),Z2488,Z3763⟩,⟨(R u53 Z1013 53),(R u100 Z1828 100),Z2688,Z4045⟩⟩,⟨⟨Z454,(R (R Z1293 u28 28) u58 58),(R (R Z2166 u108 108) u122 122),Z3192⟩,⟨(R u7 Z695 7),Z1496,Z2366,Z3386⟩,⟨Z876,Z1622,Z2541,Z3835⟩,⟨(R u6 Z1076 6),Z1880,Z2771,Z4081⟩⟩,⟨⟨(R u43 (R u27 Z493 27) 43),(R (R (R u27 Z1346 27) u28 28) u59 59),(R u44 Z2235 44),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u71 Z732 71),Z1520,Z2398,Z3515⟩,⟨(R u27 Z907 27),(R u65 Z1670 65),(R Z2591 u122 122),Z3875⟩,⟨(R u7 Z1120 7),(R u70 Z1950 70),(R (R Z2854 u117 117) u120 120),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4145,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1191,(R u100 Z2048 100),(R u121 Z3036 121)⟩,⟨(R Z602 u5 5),(R Z1451 u61 61),Z2317,Z3302⟩,⟨(R u1 Z795 1),(R u27 Z1553 27),Z2469,Z3616⟩,⟨Z984,(R u100 Z1733 100),Z2646,Z4029⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4167,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1235 57),(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨(R u70 Z661 70),Z1480,Z2346,Z3335⟩,⟨Z845,Z1601,(R u57 Z2497 57),Z3780⟩,⟨Z1041,(R (R u100 Z1846 100) u108 108),(R u53 Z2704 53),Z4050⟩⟩,⟨⟨Z463,Z1303,(R u44 (R u43 Z2172 43) 44),Z3200⟩,⟨(R u7 Z703 7),Z1505,Z2371,Z3417⟩,⟨Z886,Z1627,(R Z2565 u58 58),Z3841⟩,⟨(R u70 Z1091 70),(R (R Z1904 u69 69) u117 117),(R (R Z2801 u117 117) u120 120),(R (R Z4086 u56 56) u120 120)⟩⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z1413,Z2276,Z3246⟩,⟨Z755,Z1526,Z2411,Z3564⟩,⟨Z925,(R u65 Z1679 65),Z2607,Z3880⟩,⟨(R u7 Z1130 7),(R u7 Z1976 7),(R u57 Z2927 57),Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4132,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1148 71),(R u71 Z1993 71),(R u121 Z2937 121)⟩,⟨Z565,Z1418,(R Z2299 u61 61),Z3257⟩,⟨Z772,Z1533,Z2424,Z3574⟩,⟨(R (R Z948 u67 67) u91 91),Z1693,(R Z2620 u59 59),Z3886⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4151,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1214 u72 72) u120 120),(R u57 Z2072 57),Z3085⟩,⟨Z625,Z1457,Z2327,(R Z3314 u120 120)⟩,⟨(R u1 Z808 1),Z1569,Z2481,Z3710⟩,⟨Z995,(R u43 Z1763 43),Z2662,Z4035⟩⟩,⟨⟨Z424,(R u121 Z1261 121),Z2126,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z673 70),Z1487,Z2358,Z3373⟩,⟨Z860,Z1614,(R u57 (R u53 Z2506 53) 57),Z3789⟩,⟨(R u6 Z1060 6),Z1852,Z2753,Z4057⟩⟩,⟨⟨(R Z473 u66 66),(R Z1318 u122 122),(R (R u43 Z2196 43) u59 59),(R Z3209 u122 122)⟩,⟨(R u71 Z720 71),Z1512,Z2382,Z3472⟩,⟨(R Z896 u66 66),Z1635,Z2574,Z3861⟩,⟨(R u70 Z1100 70),(R u70 Z1938 70),(R u53 Z2820 53),Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4137,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1155 71),(R u71 Z2000 71),(R u121 Z2941 121)⟩,⟨(R Z577 u108 108),(R Z1422 u91 91),Z2305,Z3263⟩,⟨Z781,(R u27 Z1539 27),(R Z2433 u107 107),Z3591⟩,⟨Z952,(R u100 Z1721 100),Z2630,Z4019⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4156,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1223 57),(R u57 (R u43 Z2080 43) 57),(R Z3100 u122 122)⟩,⟨(R u6 Z635 6),Z1466,Z2332,Z3318⟩,⟨(R u65 Z828 65),(R Z1581 u91 91),Z2485,Z3737⟩,⟨Z1002,Z1784,Z2682,Z4041⟩⟩,⟨⟨(R Z443 u2 2),Z1275,Z2152,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u70 Z679 70),Z1492,Z2362,Z3382⟩,⟨Z872,Z1619,(R u121 Z2528 121),Z3823⟩,⟨(R u6 Z1071 6),(R u53 Z1864 53),(R u53 Z2761 53),Z4062⟩⟩,⟨⟨(R u27 Z480 27),(R u27 Z1336 27),(R u44 (R u43 Z2229 43) 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z727 71),Z1517,Z2390,Z3498⟩,⟨Z902,Z1639,Z2586,Z3868⟩,⟨(R u7 Z1113 7),(R u70 Z1946 70),Z2849,(R (R Z4098 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4141,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1168,Z2005,(R (R u121 Z2945 121) u122 122)⟩,⟨Z590,Z1428,Z2311,Z3296⟩,⟨(R Z789 u72 72),(R u27 Z1547 27),(R u44 Z2448 44),Z3609⟩,⟨(R Z976 u28 28),Z1727,Z2643,Z4025⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4164 u56 56) u120 120),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 (R u27 Z1231 27) 57),(R u121 Z2098 121),(R u121 Z3132 121)⟩,⟨(R u6 Z650 6),Z1477,Z2341,Z3323⟩,⟨(R u65 Z835 65),(R Z1586 u91 91),(R u57 Z2490 57),Z3775⟩,⟨(R u53 Z1022 53),(R u100 Z1829 100),(R u100 Z2689 100),Z4046⟩⟩,⟨⟨Z457,(R Z1294 u58 58),(R (R Z2167 u108 108) u122 122),Z3193⟩,⟨(R u7 Z697 7),Z1497,Z2367,Z3408⟩,⟨Z878,Z1623,Z2548,Z3837⟩,⟨(R u6 Z1077 6),Z1883,Z2796,Z4082⟩⟩,⟨⟨Z501,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u44 Z2236 44),Z3242⟩,⟨Z735,Z1522,(R u43 Z2399 43),Z3545⟩,⟨(R u27 Z913 27),(R u65 Z1673 65),(R Z2592 u122 122),Z3876⟩,⟨(R u7 Z1126 7),(R u70 Z1951 70),(R (R Z2855 u117 117) u120 120),Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4146,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1194,(R (R Z2061 u72 72) u120 120),(R (R Z3050 u91 91) u107 107)⟩,⟨Z610,(R Z1452 u61 61),Z2323,Z3303⟩,⟨(R u1 Z798 1),Z1558,Z2470,Z3619⟩,⟨Z985,Z1736,Z2647,Z4030⟩⟩,⟨⟨(R u65 Z411 65),(R u121 Z1249 121),(R Z2112 u107 107),(R u121 Z3144 121)⟩,⟨(R u70 Z664 70),Z1481,Z2348,Z3339⟩,⟨Z847,(R (R Z1609 u28 28) u64 64),(R u57 (R u53 Z2499 53) 57),Z3783⟩,⟨(R (R Z1053 u69 69) u117 117),(R (R u100 Z1847 100) u108 108),(R u53 Z2707 53),Z4052⟩⟩,⟨⟨Z466,Z1306,(R u44 (R u43 Z2174 43) 44),Z3204⟩,⟨(R u7 Z704 7),Z1508,Z2372,Z3441⟩,⟨Z889,Z1628,(R Z2566 u58 58),Z3854⟩,⟨(R u70 Z1093 70),Z1905,(R (R Z2802 u117 117) u120 120),Z4087⟩⟩,⟨⟨Z527,Z1414,Z2280,Z3247⟩,⟨Z758,Z1528,Z2412,Z3566⟩,⟨Z928,(R u65 Z1681 65),(R Z2615 u59 59),Z3881⟩,⟨(R u71 Z1139 71),(R u7 Z1977 7),(R u57 Z2928 57),(R (R Z4119 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4133,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1150 71),(R u71 Z1994 71),(R u121 Z2938 121)⟩,⟨Z567,Z1419,(R Z2301 u61 61),Z3258⟩,⟨Z775,Z1534,(R Z2429 u107 107),Z3575⟩,⟨(R (R Z949 u67 67) u91 91),Z1701,Z2625,Z4015⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4152,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1215 u72 72) u120 120),(R u57 Z2074 57),Z3087⟩,⟨(R Z627 u69 69),Z1460,Z2328,(R Z3315 u120 120)⟩,⟨(R u65 Z821 65),Z1570,(R Z2482 u108 108),Z3719⟩,⟨Z998,(R u100 Z1773 100),Z2675,Z4037⟩⟩,⟨⟨Z431,(R Z1263 u91 91),(R u44 Z2130 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z674 70),Z1488,Z2359,Z3375⟩,⟨Z863,Z1616,(R u121 Z2516 121),Z3803⟩,⟨(R u6 Z1063 6),Z1854,(R u53 Z2758 53),(R (R Z4059 u56 56) u120 120)⟩⟩,⟨⟨Z474,(R Z1319 u122 122),(R u44 (R u43 Z2224 43) 44),(R Z3210 u122 122)⟩,⟨(R u71 Z721 71),Z1513,(R u43 Z2383 43),Z3488⟩,⟨(R Z897 u66 66),Z1636,Z2579,Z3862⟩,⟨(R u70 Z1102 70),(R u70 Z1940 70),(R u53 Z2821 53),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4138,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u71 Z1156 71),(R u71 Z2002 71),(R u121 Z2942 121)⟩,⟨(R Z578 u108 108),(R Z1423 u91 91),Z2306,Z3291⟩,⟨Z784,(R u27 Z1540 27),(R Z2434 u107 107),Z3593⟩,⟨Z964,(R u100 Z1722 100),Z2640,Z4021⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4157,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1225 57),(R u57 Z2081 57),(R (R Z3101 u108 108) u122 122)⟩,⟨(R u6 Z638 6),Z1468,Z2335,Z3319⟩,⟨(R u65 Z830 65),(R Z1582 u91 91),(R Z2486 u108 108),Z3746⟩,⟨Z1003,(R (R Z1798 u67 67) u107 107),(R u100 Z2683 100),Z4042⟩⟩,⟨⟨Z450,(R (R Z1291 u28 28) u58 58),Z2161,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u7 Z688 7),Z1493,Z2363,Z3384⟩,⟨Z873,Z1620,(R u121 Z2529 121),Z3830⟩,⟨(R u6 Z1073 6),(R u53 Z1869 53),(R u53 Z2762 53),Z4077⟩⟩,⟨⟨(R u43 (R u27 Z484 27) 43),(R (R (R u27 Z1344 27) u28 28) u59 59),(R u44 (R u43 Z2230 43) 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z729 71),Z1518,Z2392,Z3509⟩,⟨(R u27 Z903 27),Z1640,(R Z2588 u122 122),Z3873⟩,⟨(R u7 Z1116 7),(R u70 Z1947 70),Z2850,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4143 u56 56) u120 120),(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1186 u8 8) u56 56),(R u100 Z2038 100),(R u121 Z3026 121)⟩,⟨Z599,Z1433,Z2315,Z3297⟩,⟨(R Z791 u72 72),Z1549,Z2463,Z3614⟩,⟨Z978,(R u100 Z1730 100),Z2644,Z4026⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4165,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 (R u27 Z1232 27) 57),(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨(R u6 Z651 6),Z1478,Z2343,Z3331⟩,⟨(R u65 Z837 65),Z1587,(R u57 (R u53 Z2493 53) 57),Z3776⟩,⟨Z1032,(R u100 Z1837 100),(R u100 Z2693 100),Z4047⟩⟩,⟨⟨Z459,(R (R Z1295 u28 28) u58 58),(R Z2168 u122 122),Z3198⟩,⟨(R u7 Z700 7),Z1499,Z2368,Z3412⟩,⟨Z880,Z1625,(R Z2562 u58 58),Z3839⟩,⟨(R u70 Z1086 70),Z1889,Z2797,Z4083⟩⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),(R (R u27 Z1348 27) u59 59),(R u44 Z2239 44),Z3244⟩,⟨Z739,Z1523,(R u43 Z2401 43),Z3548⟩,⟨(R u27 Z916 27),(R u65 Z1675 65),(R Z2593 u122 122),Z3877⟩,⟨(R u7 Z1127 7),Z1952,(R (R Z2856 u117 117) u120 120),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z4147,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1200,Z2064,Z3052⟩,⟨Z616,(R Z1453 u61 61),Z2324,Z3306⟩,⟨(R u1 Z802 1),Z1562,Z2471,Z3620⟩,⟨Z990,(R Z1744 u66 66),Z2649,Z4031⟩⟩,⟨⟨(R u65 Z412 65),(R u121 Z1251 121),Z2117,(R u121 Z3150 121)⟩,⟨(R u70 Z667 70),Z1482,Z2351,Z3341⟩,⟨Z854,(R (R Z1610 u28 28) u64 64),(R u57 Z2502 57),Z3784⟩,⟨(R (R Z1054 u69 69) u117 117),(R (R u100 Z1849 100) u108 108),(R (R u53 Z2721 53) u61 61),Z4054⟩⟩,⟨⟨(R Z468 u66 66),Z1307,(R u44 (R u43 Z2177 43) 44),(R Z3205 u122 122)⟩,⟨(R u7 Z706 7),Z1509,Z2374,Z3443⟩,⟨(R Z892 u66 66),Z1629,(R Z2567 u58 58),Z3858⟩,⟨(R u70 Z1095 70),(R u6 Z1923 6),(R (R Z2803 u117 117) u120 120),Z4088⟩⟩,⟨⟨Z528,Z1415,Z2283,Z3251⟩,⟨(R Z761 u8 8),Z1529,Z2416,Z3568⟩,⟨Z931,(R u65 Z1682 65),(R Z2616 u59 59),Z3882⟩,⟨(R u71 Z1142 71),(R u7 Z1978 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4134,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1152 71),(R u71 Z1997 71),(R u121 Z2939 121)⟩,⟨Z570,Z1420,(R Z2302 u61 61),Z3259⟩,⟨Z777,(R u27 Z1535 27),(R Z2430 u107 107),Z3577⟩,⟨(R (R Z950 u67 67) u91 91),Z1710,Z2627,Z4016⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4154 u56 56) u120 120),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1216,(R u57 (R u43 Z2076 43) 57),Z3096⟩,⟨(R Z628 u69 69),Z1462,Z2329,(R Z3316 u120 120)⟩,⟨(R u65 Z824 65),Z1575,(R Z2483 u108 108),Z3733⟩,⟨Z1000,(R u100 Z1775 100),(R u100 Z2676 100),Z4039⟩⟩,⟨⟨Z437,Z1269,(R Z2142 u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z676 70),Z1490,Z2360,Z3376⟩,⟨(R Z866 u2 2),Z1617,(R u121 Z2522 121),Z3805⟩,⟨(R u6 Z1067 6),Z1857,(R u53 Z2759 53),Z4060⟩⟩,⟨⟨(R u27 Z477 27),(R Z1320 u122 122),(R u44 (R u43 Z2226 43) 44),Z3211⟩,⟨(R u71 Z723 71),Z1514,Z2385,Z3491⟩,⟨Z898,Z1637,Z2580,Z3864⟩,⟨(R u70 Z1103 70),(R u70 Z1941 70),Z2823,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4139,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1158,(R u71 Z2003 71),(R u121 Z2943 121)⟩,⟨(R Z579 u108 108),(R Z1425 u91 91),Z2307,Z3293⟩,⟨(R Z786 u72 72),(R u27 Z1541 27),Z2435,Z3596⟩,⟨(R Z973 u28 28),Z1724,Z2641,Z4023⟩⟩,⟨⟨⟨Z391,(R (R Z4162 u56 56) u120 120),Z391,Z391⟩,(R u57 Z1226 57),(R u57 Z2083 57),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u6 Z642 6),Z1475,Z2337,Z3320⟩,⟨(R u65 Z832 65),(R Z1583 u91 91),(R Z2487 u108 108),Z3756⟩,⟨Z1004,(R u100 Z1826 100),(R u100 Z2687 100),(R (R Z4044 u56 56) u120 120)⟩⟩,⟨⟨Z451,(R (R Z1292 u28 28) u58 58),(R (R Z2164 u108 108) u122 122),Z3186⟩,⟨(R u7 Z694 7),Z1494,Z2365,Z3385⟩,⟨Z875,Z1621,(R Z2537 u117 117),Z3833⟩,⟨(R u6 Z1074 6),(R Z1874 u5 5),Z2770,Z4079⟩⟩,⟨⟨(R u43 (R u27 Z490 27) 43),(R (R (R u27 Z1345 27) u28 28) u59 59),(R u44 (R u43 Z2233 43) 44),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z730 71),Z1519,(R u43 Z2394 43),Z3512⟩,⟨Z905,(R u1 Z1659 1),(R Z2589 u122 122),Z3874⟩,⟨(R u7 Z1118 7),(R u70 Z1949 70),(R (R Z2853 u117 117) u120 120),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4144,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1187 u8 8) u56 56),(R u100 Z2042 100),(R u121 Z3027 121)⟩,⟨(R Z601 u5 5),(R Z1450 u61 61),Z2316,Z3300⟩,⟨Z792,Z1550,Z2464,Z3615⟩,⟨Z981,(R u100 Z1731 100),Z2645,(R (R Z4028 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4166,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1234 57),(R u121 Z2107 121),(R u121 Z3138 121)⟩,⟨(R u6 Z653 6),Z1479,Z2345,Z3333⟩,⟨Z840,Z1589,(R u57 Z2496 57),Z3778⟩,⟨Z1035,(R u100 Z1841 100),(R Z2695 u120 120),Z4049⟩⟩,⟨⟨Z460,Z1298,(R (R Z2169 u108 108) u122 122),Z3199⟩,⟨(R u7 Z701 7),Z1500,Z2369,Z3415⟩,⟨Z882,Z1626,(R Z2563 u58 58),Z3840⟩,⟨(R u70 Z1089 70),(R (R Z1901 u69 69) u117 117),(R (R Z2800 u117 117) u120 120),Z4084⟩⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z1412,(R u44 Z2242 44),Z3245⟩,⟨Z749,Z1525,Z2410,Z3563⟩,⟨(R Z921 u3 3),(R u65 Z1676 65),Z2594,Z3879⟩,⟨(R u7 Z1129 7),Z1958,(R u57 Z2926 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4149 u56 56) u120 120),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1212 u72 72) u120 120),(R u57 (R u43 Z2067 43) 57),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨Z619,Z1455,Z2325,Z3309⟩,⟨(R u1 Z804 1),Z1563,Z2475,Z3661⟩,⟨Z991,Z1746,Z2651,Z4032⟩⟩,⟨⟨Z417,(R u121 Z1252 121),Z2122,Z3158⟩,⟨(R u70 Z668 70),Z1485,Z2356,Z3351⟩,⟨Z856,(R (R Z1612 u28 28) u64 64),(R u57 Z2503 57),Z3786⟩,⟨(R (R Z1055 u69 69) u117 117),(R (R u100 Z1850 100) u108 108),(R (R u53 Z2722 53) u61 61),Z4055⟩⟩,⟨⟨(R Z469 u66 66),Z1309,(R u44 (R u43 Z2179 43) 44),(R Z3206 u122 122)⟩,⟨(R u71 Z714 71),Z1510,Z2377,Z3445⟩,⟨(R Z894 u66 66),Z1632,Z2568,Z3859⟩,⟨(R u70 Z1097 70),(R u6 Z1925 6),Z2806,Z4089⟩⟩,⟨⟨(R u44 Z531 44),Z1416,Z2289,Z3255⟩,⟨Z769,Z1530,Z2418,Z3570⟩,⟨Z937,(R u65 Z1684 65),(R Z2618 u59 59),Z3883⟩,⟨(R u71 Z1144 71),(R u71 Z1988 71),(R u121 Z2935 121),Z4121⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457713 ok2457713)
