import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 1053937981860438178) (lf 116560715481146) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118210990497987) (lf 69825364418591)) (node (node (lf 810733705035423890) (lf 3457321) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11289668610479358230546) (lf 136354475212896) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 7315529805) (lf 59930162274341)) (node (node (lf 10805813403) (lf 3375445) (lf 10805813403) (lf 10805813403)) (lf 35738222026781) (lf 51132995510293) (lf 13355992209000642732106)) (node (node (lf 55528088969251) (lf 3187075) (lf 55528088969251) (lf 55528088969251)) (lf 1581121) (lf 122610379350219) (lf 17249018089))) (node (node (node (lf 1417373) (lf 3227913) (lf 1417373) (lf 1417373)) (node (lf 11611234469) (lf 125357211287616) (lf 11611234469) (lf 11611234469)) (lf 44535120453641) (lf 140202699612319)) (node (node (lf 14429642899) (lf 3375413) (lf 14429642899) (lf 14429642899)) (node (lf 12752044182) (lf 139653681234026) (lf 12752044182) (lf 12752044182)) (lf 5436465227) (lf 1062977070777794724)) (node (node (lf 2080595991) (lf 3178845) (lf 2080595991) (lf 2080595991)) (lf 106115557187765) (lf 52232641470535) (lf 68726792478765)) (node (node (lf 1368103) (lf 3539327) (lf 1368103) (lf 1368103)) (lf 9445602264933595480224) (lf 51133398294557) (lf 1711436586065690716))) (node (node (node (lf 5570207763) (lf 3195157) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 139651399532616) (lf 7449468971) (lf 7449468971)) (lf 128106595131529) (lf 1585320401323032608)) (node (node (lf 14563877013) (lf 3408193) (lf 14563877013) (lf 14563877013)) (lf 16711590041) (lf 16040714443) (lf 1071984270166769830)) (node (node (lf 1318945) (lf 3457381) (lf 1318945) (lf 1318945)) (lf 7084401006900703232156) (lf 136903762043093) (lf 1957999)) (node (node (lf 26940786663433) (lf 139648178307096) (lf 26940786663433) (lf 26940786663433)) (lf 46734412128323) (lf 123709890977949) (lf 69827243663423))) (node (node (node (lf 46732801122323) (lf 3195163) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622121) (lf 1753174) (lf 35737416622121) (lf 35737416622121)) (lf 120410416455883) (lf 9445746397716005126304)) (node (node (lf 837756402579759250) (lf 3342663) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124558541550665754) (lf 123159329751240) (lf 136904835915977)) (node (node (lf 1008911880453079192) (lf 3309935) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115691405487) (lf 136904298930329) (lf 1144045712696983758)) (node (node (lf 128104984289417) (lf 102266661453876) (lf 128104984289417) (lf 128104984289417)) (lf 954875284611965122) (lf 1826911) (lf 141304359002361)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 3288703019) (lf 125356808634426) (lf 3288703019) (lf 3288703019)) (lf 127008023060679) (lf 123710025195727)) (node (node (lf 47830433718291) (lf 3195179) (lf 47830433718291) (lf 47830433718291)) (node (lf 29140480991253) (lf 128658162139236) (lf 29140480991253) (lf 29140480991253)) (lf 14027432139) (lf 1603340847750348836)) (node (node (lf 10805813397) (lf 3490133) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 1531274456545656852) (lf 131407546245323)) (node (node (lf 55528357437477) (lf 3391869) (lf 55528357437477) (lf 55528357437477)) (lf 1441187619047702560) (lf 122060556427466) (lf 8523849851))) (node (node (node (lf 385055) (lf 3260685) (lf 385055) (lf 385055)) (node (lf 15906250925) (lf 136352327729216) (lf 15906250925) (lf 15906250925)) (lf 12101424440460528091144) (lf 8265145767599913156766)) (node (node (lf 18143619768341) (lf 3506485) (lf 18143619768341) (lf 18143619768341)) (node (lf 2039989) (lf 138555109113976) (lf 2039989) (lf 2039989)) (lf 5302214727) (lf 1612349146718330918)) (node (node (lf 6375596055) (lf 3162463) (lf 6375596055) (lf 6375596055)) (lf 103916399665325) (lf 1540278906820018198) (lf 13429788191944845393964)) (node (node (lf 1324114368627269666) (lf 105563317338136) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 5033746499) (lf 68725987057749) (lf 1711436585126035516))) (node (node (node (lf 3422773267) (lf 3326229) (lf 3422773267) (lf 3422773267)) (node (lf 11879702699) (lf 125358553464916) (lf 11879702699) (lf 11879702699)) (lf 8560226109437932765320) (lf 123710025179345)) (node (node (lf 50031738724379) (lf 3522881) (lf 50031738724379) (lf 50031738724379)) (lf 16711491737) (lf 8781650092566125297862) (lf 57731273498665)) (node (node (lf 35736342732825) (lf 3408231) (lf 35736342732825) (lf 35736342732825)) (lf 9298010295745849426076) (lf 123709622509721) (lf 69826438324303)) (node (node (lf 57727112224777) (lf 109962437656616) (lf 57727112224777) (lf 57727112224777)) (lf 55531042054213) (lf 139103053766861) (lf 1720444884832075838))) (node (node (node (lf 46732801187861) (lf 3178785) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 123159932829786) (lf 97318524526761) (lf 97318524526761)) (lf 120410416439491) (lf 1925349)) (node (node (lf 981886983952621714) (lf 3457353) (lf 981886983952621714) (lf 981886983952621714)) (lf 105016045559979) (lf 5704933443) (lf 136904835899561)) (node (node (lf 2885984291) (lf 3424627) (lf 2885984291) (lf 2885984291)) (lf 12953575583) (lf 9150593986187708924056) (lf 1144045712428351662)) (node (node (lf 58827831861283) (lf 117659824472116) (lf 58827831861283) (lf 58827831861283)) (lf 1026937276964864197) (lf 53332690034719) (lf 141304358969537)))) (node (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703013) (lf 136351925076026) (lf 3288703013) (lf 3288703013)) (lf 963883583378350274) (lf 140202833862871)) (node (node (lf 87421443301523) (lf 3457325) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363464594523139899412) (lf 139653278580836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432133) (lf 15638241445)) (node (node (lf 14832345237) (lf 3424599) (lf 14832345237) (lf 14832345237)) (lf 35738221977629) (lf 121510330671253) (lf 16040943819)) (node (node (lf 99517413499043) (lf 3506557) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744829) (lf 122060489179290) (lf 8523833451))) (node (node (node (lf 1433759) (lf 3211535) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 119860189937736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455614661) (lf 9371950412022486253726)) (node (node (lf 1261021641035644936) (lf 3440955) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1384601) (lf 7449731143) (lf 16040927463)) (node (node (lf 14966595743) (lf 3375457) (lf 14966595743) (lf 14966595743)) (lf 139100906021021) (lf 122609976533143) (lf 139104127639725)) (node (node (lf 127005338443943) (lf 119856968712216) (lf 127005338443943) (lf 127005338443943)) (lf 13624713411) (lf 68725718556749) (lf 139104127525053))) (node (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 136353669906516) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 141302345474265)) (node (node (lf 10404368998033204142098) (lf 3490115) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638710399019) (lf 53331750395977) (lf 66527500738633)) (node (node (lf 10625612834976808796184) (lf 3359083) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 35738356244511) (lf 123709622493385) (lf 13503516619794991923246)) (node (node (lf 10920940892388331929608) (lf 123156577386536) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 117111478853827) (lf 123709890928797) (lf 141304358887615))) (node (node (node (lf 99516071190675) (lf 3227941) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318457409704) (lf 1785946) (lf 97318457409704) (lf 97318457409704)) (lf 1053955576194228418) (lf 1892547)) (node (node (lf 6241361947) (lf 3244363) (lf 6241361947) (lf 6241361947)) (lf 104466222637226) (lf 5839151123) (lf 1117020816129425576)) (node (node (lf 11208532131) (lf 3252619) (lf 11208532131) (lf 11208532131)) (lf 12819325103) (lf 51133398278171) (lf 203417839091762)) (node (node (lf 102816082665643) (lf 126455917625396) (lf 102816082665643) (lf 102816082665643)) (lf 56629748359235) (lf 69825498701903) (lf 141304224555201)))) (node (node (node (node (lf 11275534473) (lf 3547567) (lf 11275534473) (lf 11275534473)) (node (lf 7315234853) (lf 116561118134336) (lf 7315234853) (lf 7315234853)) (lf 1646665) (lf 122610245099727)) (node (node (lf 118208171548823) (lf 3260721) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366241058964) (lf 138553901154406) (lf 103366241058964) (lf 103366241058964)) (lf 15906480325) (lf 130307766132933)) (node (node (lf 2214846491) (lf 3359067) (lf 2214846491) (lf 2214846491)) (lf 68723570810925) (lf 118761551593620) (lf 68726792478821)) (node (node (lf 125906229502117) (lf 3408255) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744801) (lf 68725987057755) (lf 8255266875))) (node (node (node (lf 1204243) (lf 3326223) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 128656283091016) (lf 4228259887) (lf 4228259887)) (lf 128107668906183) (lf 12986944728738600452128)) (node (node (lf 10268893321) (lf 3277119) (lf 10268893321) (lf 10268893321)) (lf 12953493657) (lf 14966989007) (lf 128108608413863)) (node (node (lf 12819095703) (lf 3514795) (lf 12819095703) (lf 12819095703)) (lf 139101174472877) (lf 999917878962077846) (lf 1135037413930598572)) (node (node (lf 15503581351) (lf 128653061865496) (lf 15503581351) (lf 15503581351)) (lf 1663171) (lf 105181121517887267174711324) (lf 139104060407996))) (node (node (node (lf 15944596496403) (lf 3424537) (lf 15944596496403) (lf 15944596496403)) (node (lf 16040583343) (lf 123159664394326) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 141302345441441)) (node (node (lf 102815008776339) (lf 3342661) (lf 102815008776339) (lf 102815008776339)) (lf 34638576115739) (lf 123709085573321) (lf 13282196222757368004680)) (node (node (lf 123708011454621) (lf 3309933) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705583) (lf 119311307448473) (lf 140203773485263)) (node (node (lf 11342749833) (lf 1376296) (lf 11342749833) (lf 11342749833)) (lf 117111747322053) (lf 139103053717661) (lf 140754603065534))) (node (node (node (lf 117110136283283) (lf 3309863) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 125359358771296) (lf 3557187619) (lf 3557187619)) (lf 6241755211) (lf 1053968771944300706)) (node (node (lf 4093878293) (lf 3211601) (lf 4093878293) (lf 4093878293)) (lf 104466155389082) (lf 1744981) (lf 1117020815994978472)) (node (node (lf 1368227) (lf 3449251) (lf 1368227) (lf 1368227)) (lf 140200551866527) (lf 104576584825608357357961242) (lf 3080313)) (node (node (lf 102816082649251) (lf 138550545711156) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 52232909938719) (lf 1157564759124213952))))) (node (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 1053944578930204834) (lf 117660227125306) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007083520195) (lf 105784551419033653416149022)) (node (node (lf 954848893111279762) (lf 3506473) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (lf 6241755205) (lf 1603340847951945796)) (node (node (lf 10537361557) (lf 3391829) (lf 10537361557) (lf 10537361557)) (lf 68723839311931) (lf 1531274456545771588) (lf 13355992209000642732074)) (node (node (lf 29140078338083) (lf 3219847) (lf 29140078338083) (lf 29140078338083)) (lf 35738356260897) (lf 122610379350171) (lf 17249018073))) (node (node (node (lf 1679517) (lf 3178765) (lf 1679517) (lf 1679517)) (node (lf 12684992683) (lf 126456722931776) (lf 12684992683) (lf 12684992683)) (lf 44535120437257) (lf 140202699579599)) (node (node (lf 14429708439) (lf 3391797) (lf 14429708439) (lf 14429708439)) (node (lf 1581237) (lf 2031736) (lf 1581237) (lf 1581237)) (lf 5436465223) (lf 1892455)) (node (node (lf 4228112411) (lf 3195229) (lf 4228112411) (lf 4228112411)) (lf 106115557187757) (lf 47834326425623) (lf 68726792429645)) (node (node (lf 56627600613411) (lf 92369177608216) (lf 56627600613411) (lf 56627600613411)) (lf 4765294659) (lf 68725718605901) (lf 1711436586065690684))) (node (node (node (lf 1812127763) (lf 3227925) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 117661971955796) (lf 4228243495) (lf 4228243495)) (lf 128107668971721) (lf 123710025212121)) (node (node (lf 7969714099905612644488) (lf 3440961) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953395353) (lf 14966972615) (lf 1908841)) (node (node (lf 35736342749209) (lf 3506533) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401697964) (lf 119311441764505) (lf 69826438324327)) (node (node (lf 57727649128487) (lf 98967321215016) (lf 57727649128487) (lf 57727649128487)) (lf 55531042021443) (lf 121510733455565) (lf 69827243532351))) (node (node (node (lf 29139004497941) (lf 3244315) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605737) (lf 136353804124246) (lf 35737416605737) (lf 35737416605737)) (lf 129206509478091) (lf 9445746397715736690848)) (node (node (lf 981871590655615122) (lf 3375433) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550600218) (lf 123159329734856) (lf 136904835915945)) (node (node (lf 1008911880453062808) (lf 3482023) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115691405471) (lf 136903761928345) (lf 1144045712696983726)) (node (node (lf 1400875) (lf 105565196386356) (lf 1400875) (lf 1400875)) (lf 1026932878649893058) (lf 53332690034775) (lf 141304359002337)))) (node (node (node (node (lf 1597587) (lf 3260675) (lf 1597587) (lf 1597587)) (node (lf 3020251173) (lf 126456320278586) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 140202833862875)) (node (node (lf 47830836387863) (lf 3244331) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387141674136125476) (lf 1867876) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 13758980293) (lf 13134568226422339960868)) (node (node (lf 12684894365) (lf 3539285) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 121510599237829) (lf 15906726091)) (node (node (lf 55528894308389) (lf 3416479) (lf 55528894308389) (lf 55528894308389)) (lf 1441187619047604256) (lf 122060556427418) (lf 8389615723))) (node (node (node (lf 647199) (lf 3293453) (lf 647199) (lf 647199)) (node (lf 12684992677) (lf 138551351017536) (lf 12684992677) (lf 12684992677)) (lf 12101532526851584983048) (lf 9371954918371161194654)) (node (node (lf 13745439023113) (lf 3522869) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581225) (lf 139654620758136) (lf 1581225) (lf 1581225)) (lf 6375989323) (lf 1612345848116068390)) (node (node (lf 6375858207) (lf 3277151) (lf 6375858207) (lf 6375858207)) (lf 103916399665309) (lf 1540282755446259734) (lf 13429788191944442740780)) (node (node (lf 96218610196643) (lf 109961363914776) (lf 96218610196643) (lf 96218610196643)) (lf 5570617411) (lf 53332555767837) (lf 141304224653533))) (node (node (node (lf 5570256915) (lf 3162391) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 126458065109076) (lf 12819243183) (lf 12819243183)) (lf 8560262138234951729288) (lf 141302345490649)) (node (node (lf 50031738740763) (lf 3547567) (lf 50031738740763) (lf 50031738740763)) (lf 1116998272785121432) (lf 1712209) (lf 66527500755017)) (node (node (lf 53328528777241) (lf 3424615) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808193998979228) (lf 136903762043081) (lf 69826438324271)) (node (node (lf 10920688686960707141640) (lf 116559507521576) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55531042086981) (lf 139103053766813) (lf 1720444884831944766))) (node (node (node (lf 10182836931263069331474) (lf 3211553) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 106114751783085) (lf 125358956118106) (lf 106114751783085) (lf 106114751783085)) (lf 129207314800843) (lf 1876163)) (node (node (lf 1286173) (lf 3490121) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 5704933395) (lf 128108474212521)) (node (node (lf 2886000675) (lf 3473779) (lf 2886000675) (lf 2886000675)) (lf 17114341567) (lf 1794139) (lf 1007699)) (node (node (lf 10994520702001000833058) (lf 119858847760436) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 53332690001999) (lf 141304358772929)))) (node (node (node (node (lf 145140366901257) (lf 3449251) (lf 145140366901257) (lf 145140366901257)) (node (lf 4094042157) (lf 138550948364346) (lf 4094042157) (lf 4094042157)) (lf 1035941177416278210) (lf 123710025162911)) (node (node (lf 10268893331) (lf 3178801) (lf 10268893331) (lf 10268893331)) (node (lf 1387141674136010772) (lf 128658296356966) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14832771277) (lf 15906676933)) (node (node (lf 14832607389) (lf 3473751) (lf 14832607389) (lf 14832607389)) (lf 68723839311925) (lf 120960776315076) (lf 15772246187)) (node (node (lf 125906229436579) (lf 3539325) (lf 125906229436579) (lf 125906229436579)) (lf 12953575585) (lf 1810525) (lf 8523833435))) (node (node (node (lf 1695903) (lf 3244303) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 123158724870216) (lf 1433647) (lf 1433647)) (lf 119310502125765) (lf 1843297)) (node (node (lf 1261025489527685128) (lf 3522875) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 2039977) (lf 7449862223) (lf 15638257863)) (node (node (lf 10671579287) (lf 3408225) (lf 10671579287) (lf 10671579287)) (lf 106115557138605) (lf 122060287959238) (lf 139104127590605)) (node (node (lf 15503532199) (lf 123155503644696) (lf 15503532199) (lf 15503532199)) (lf 1614019) (lf 68725718556701) (lf 140754468831452))) (node (node (node (lf 10403111059) (lf 3326231) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 138552693194836) (lf 16040452267) (lf 16040452267)) (lf 58829040083011) (lf 141302345474257)) (node (node (lf 102814874558611) (lf 3178821) (lf 102814874558611) (lf 102814874558611)) (lf 34638710399003) (lf 1513254010252525640) (lf 66527500738601)) (node (node (lf 10625756950164884652056) (lf 3391851) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 69823350956091) (lf 136904298930389) (lf 13503584176538449985582)) (node (node (lf 10920940892388331913224) (lf 125355600674856) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 117111747289283) (lf 139103322218701) (lf 141304358756543))) (node (node (node (lf 117108257235091) (lf 3162407) (lf 117108257235091) (lf 117108257235091)) (node (lf 105564995961000) (lf 136354072559706) (lf 105564995961000) (lf 105564995961000)) (lf 1679437) (lf 1892515)) (node (node (lf 2214830101) (lf 3293515) (lf 2214830101) (lf 2214830101)) (lf 104466222637210) (lf 6107586627) (lf 1049465172316979368)) (node (node (lf 11476967587) (lf 3375481) (lf 11476967587) (lf 11476967587)) (lf 12819325087) (lf 52232909905947) (lf 2039929)) (node (node (lf 129204361732267) (lf 128654940913716) (lf 129204361732267) (lf 129204361732267)) (lf 47834058006599) (lf 69825498701855) (lf 141303956119745)))) (node (node (node (node (lf 368669) (lf 3383707) (lf 368669) (lf 368669)) (node (lf 7315365933) (lf 117660629778496) (lf 7315365933) (lf 7315365933)) (lf 44535120453701) (lf 140202699612375)) (node (node (lf 14429659287) (lf 3309873) (lf 14429659287) (lf 14429659287)) (node (lf 1564839) (lf 1917034) (lf 1564839) (lf 1564839)) (lf 15906611405) (lf 130307766132901)) (node (node (lf 2214846487) (lf 3391835) (lf 2214846487) (lf 2214846487)) (lf 68723570810909) (lf 120960574849172) (lf 59930565189709)) (node (node (lf 810742502202319010) (lf 3441023) (lf 810742502202319010) (lf 810742502202319010)) (lf 12953559201) (lf 53332555816989) (lf 8255135803))) (node (node (node (lf 1543675923) (lf 3358995) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 1638472) (lf 7449485359) (lf 7449485359)) (lf 128106595147913) (lf 1585320401457348640)) (node (node (lf 14563877015) (lf 3309887) (lf 14563877015) (lf 14563877015)) (lf 16711688373) (lf 16040730831) (lf 16040911015)) (node (node (lf 14966579351) (lf 3375461) (lf 14966579351) (lf 14966579351)) (lf 139101174472861) (lf 122060220711062) (lf 1067481769849749676)) (node (node (lf 1035923583082487970) (lf 1245208) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1613893) (lf 123709890978005) (lf 1153060608667254972))) (node (node (node (lf 29138736029715) (lf 3490073) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 125358687682646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 9445746397716005191888)) (node (node (lf 120407194820755) (lf 3162439) (lf 120407194820755) (lf 120407194820755)) (lf 32439015923739) (lf 123709085556937) (lf 13282196222757233557544)) (node (node (lf 864779649745649816) (lf 3342701) (lf 864779649745649816) (lf 864779649745649816)) (lf 69823216705567) (lf 136903762026649) (lf 140203773485231)) (node (node (lf 15637749925) (lf 136350717116456) (lf 15637749925) (lf 15637749925)) (lf 125907840344261) (lf 8265136760400524181660) (lf 140754602934462))) (node (node (node (lf 117108525703317) (lf 3375401) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 126458870415456) (lf 3557187603) (lf 3557187603)) (lf 7315497035) (lf 1876069)) (node (node (lf 6241361941) (lf 3342673) (lf 6241361941) (lf 6241361941)) (lf 1548349) (lf 51132995625029) (lf 1925227)) (node (node (lf 1400995) (lf 3473785) (lf 1400995) (lf 1400995)) (lf 17114325167) (lf 104576584825608357357895706) (lf 25233924200)) (node (node (lf 129205167055019) (lf 139650057355316) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 69825364451407) (lf 1157564758855778496))))) (node (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 1053944579064422562) (lf 119859250413626) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393167559) (lf 105785658228184424664121374)) (node (node (lf 954862087519273109) (lf 3522857) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 33538661834789) (lf 139653010145376) (lf 33538661834789) (lf 33538661834789)) (lf 7315497029) (lf 1603340847951945764)) (node (node (lf 12684861595) (lf 3424597) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 1531274456545771540) (lf 13355992207901063725098)) (node (node (lf 55528894275619) (lf 3277179) (lf 55528894275619) (lf 55528894275619)) (lf 35738221944865) (lf 121510733373595) (lf 16712016089))) (node (node (node (lf 1679533) (lf 3195149) (lf 1679533) (lf 1679533)) (node (lf 15906218155) (lf 128655746220096) (lf 15906218155) (lf 15906218155)) (lf 57729796874249) (lf 140202699579551)) (node (node (lf 963857191877664914) (lf 3424565) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1482921) (lf 2064508) (lf 1482921) (lf 1482921)) (lf 6376005711) (lf 61029808136231)) (node (node (lf 6375596059) (lf 3277149) (lf 6375596059) (lf 6375596059)) (lf 106115557187741) (lf 1540282755446358086) (lf 68726792429613)) (node (node (lf 56628003282983) (lf 98966247473176) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 68725718605853) (lf 1711436586065559612))) (node (node (node (lf 3422740499) (lf 3277077) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 119860995244116) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769540) (lf 141302345490653)) (node (node (lf 1269787) (lf 3473729) (lf 1269787) (lf 1269787)) (lf 16711688361) (lf 16040714439) (lf 66527500755045)) (node (node (lf 53328528793625) (lf 3539301) (lf 53328528793625) (lf 53328528793625)) (lf 9298023808194401697948) (lf 123709622509769) (lf 61030076833871)) (node (node (lf 26940786647049) (lf 102265856147496) (lf 26940786647049) (lf 26940786647049)) (lf 46734412161093) (lf 139103053766869) (lf 69826438225983))) (node (node (node (lf 46731190542357) (lf 3277083) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369121227842879528) (lf 138552827412566) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 120410282221763) (lf 9445746396616225063072)) (node (node (lf 981886983952629915) (lf 3408201) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178115550791936065562) (lf 5839167571) (lf 128108608430249)) (node (node (lf 1335331) (lf 3359091) (lf 1335331) (lf 1335331)) (lf 140200686117051) (lf 9150593986187843240088) (lf 1076488969238724782)) (node (node (lf 58827831877675) (lf 109963242962996) (lf 58827831877675) (lf 58827831877675)) (lf 1026937276696404162) (lf 53332690034767) (lf 141304359002305)))) (node (node (node (node (lf 1597603) (lf 3326211) (lf 1597603) (lf 1597603)) (node (lf 4094009387) (lf 128655343566906) (lf 4094009387) (lf 4094009387)) (lf 127008023044291) (lf 123710025195679)) (node (node (lf 1252017190694215698) (lf 3309867) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1387141674136125460) (lf 136354743648356) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 14832738507) (lf 15906709733)) (node (node (lf 14832378013) (lf 3359063) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 121510599237781) (lf 15906726059)) (node (node (lf 55528894341157) (lf 3441021) (lf 55528894341157) (lf 55528894341157)) (lf 1441187618913386528) (lf 999920078253801626) (lf 8389615707))) (node (node (node (lf 647215) (lf 3326221) (lf 647215) (lf 647215)) (node (lf 15906218149) (lf 139650862661696) (lf 15906218149) (lf 15906218149)) (lf 12101532530700077023240) (lf 9371954918371161129118)) (node (node (lf 18143619751945) (lf 3359035) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581209) (lf 139654889193596) (lf 1581209) (lf 1581209)) (lf 7449731147) (lf 13208364209916567142438)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (lf 139100906021045) (lf 122610110881991) (lf 139104127639781)) (node (node (lf 11342766243) (lf 116558433779736) (lf 11342766243) (lf 11342766243)) (lf 11880072519325024026691) (lf 68725987057741) (lf 141304224653501))) (node (node (node (lf 82814444134824463330082835) (lf 3211543) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040468655) (lf 128657088397396) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769480) (lf 123710025179297)) (node (node (lf 50031738707987) (lf 3391811) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 53331750412365) (lf 66527500754985)) (node (node (lf 53330676293661) (lf 3457383) (lf 53330676293661) (lf 53330676293661)) (lf 1564735) (lf 119311441666201) (lf 69826438291535)) (node (node (lf 10920940892388331929636) (lf 117659019165736) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 11953868503918762827842) (lf 123709890928845) (lf 1720444884026638398))) (node (node (node (lf 10182981046451145187346) (lf 3277089) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 106114751783081) (lf 126458467762266) (lf 106114751783081) (lf 106114751783081)) (lf 129207314768067) (lf 1876131)) (node (node (lf 2214830107) (lf 3162443) (lf 2214830107) (lf 2214830107)) (lf 103916399583387) (lf 6107619411) (lf 136904835670185)) (node (node (lf 3422871587) (lf 3506547) (lf 3422871587) (lf 3422871587)) (lf 140200686117039) (lf 52233044189259) (lf 1007667)) (node (node (lf 10994736874783114616866) (lf 123157382692916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 43435608825923) (lf 69825498701911) (lf 141304224751841)))) (node (node (node (node (lf 145140367032329) (lf 3482023) (lf 145140367032329) (lf 145140367032329)) (node (lf 7315267629) (lf 139650460008506) (lf 7315267629) (lf 7315267629)) (lf 1035945575462789314) (lf 140202833862863)) (node (node (lf 118207768879251) (lf 3211569) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058197) (lf 1884262) (lf 12685058197) (lf 12685058197)) (lf 15906513101) (lf 15906676901)) (node (node (lf 8117414157133615939732) (lf 3490135) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311917) (lf 990910679573102740) (lf 1071986469458493610)) (node (node (lf 125905692598437) (lf 3359103) (lf 125905692598437) (lf 125905692598437)) (lf 17248559295) (lf 53332555817045) (lf 8523833403))) (node (node (node (lf 1695919) (lf 3260687) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 125357748158536) (lf 3288719403) (lf 3288719403)) (lf 128106595147973) (lf 53332690051105)) (node (node (lf 1261025489527668744) (lf 3277117) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 2039961) (lf 14027448523) (lf 15638257831)) (node (node (lf 12819095707) (lf 3440993) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 122060287959190) (lf 139104127590573)) (node (node (lf 11745419427) (lf 125354526933016) (lf 11745419427) (lf 11745419427)) (lf 13624729795) (lf 105180088500219139439820828) (lf 140754468831420))) (node (node (node (lf 84672462880915) (lf 3375385) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226791) (lf 139652204838996) (lf 12819226791) (lf 12819226791)) (lf 58829979623499) (lf 141302345474209)) (node (node (lf 120407060603027) (lf 3227973) (lf 120407060603027) (lf 120407060603027)) (lf 33539064487963) (lf 1513262256791076940) (lf 57731139051561)) (node (node (lf 10625756967207516225564) (lf 3457387) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 69823350956079) (lf 123709622493337) (lf 13503584176538181550126)) (node (node (lf 92919941079177) (lf 126455112319016) (lf 92919941079177) (lf 92919941079177)) (lf 125907840311491) (lf 139103322218653) (lf 140203773386943))) (node (node (node (lf 99516339626131) (lf 3211559) (lf 99516339626131) (lf 99516339626131)) (node (lf 105564995944616) (lf 138553095848026) (lf 105564995944616) (lf 105564995944616)) (lf 5436448843) (lf 1925315)) (node (node (lf 4093911069) (lf 3342667) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 6107586579) (lf 9150634525732254580904)) (node (node (lf 1351843) (lf 3408249) (lf 1351843) (lf 1351843)) (lf 17114325179) (lf 104576584825608357357961290) (lf 25233924200)) (node (node (lf 102815948431523) (lf 1474612) (lf 102815948431523) (lf 102815948431523)) (lf 56630151028807) (lf 52232909938767) (lf 1157564759124410592)))) (node (node (node (node (lf 630813) (lf 3178761) (lf 630813) (lf 630813)) (node (lf 90673421238059478307651620) (lf 119859653066816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 40136939708425) (lf 122610245099679)) (node (node (lf 10671546515) (lf 3277107) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 136355146301546) (lf 1564823) (lf 1564823)) (lf 8707854109071898132676) (lf 128108474179749)) (node (node (lf 4228128799) (lf 3440987) (lf 4228128799) (lf 4228128799)) (lf 95507501207548606221221916) (lf 990910679573102740) (lf 59930565189677)) (node (node (lf 1026915284316102818) (lf 3473791) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 17248559293) (lf 51133398294605) (lf 114248139091603012690067514))) (node (node (node (lf 1812111379) (lf 3522835) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 136352864600136) (lf 3154468903) (lf 3154468903)) (lf 128107132035269) (lf 12986944728738600452128)) (node (node (lf 10805780629) (lf 3350935) (lf 10805780629) (lf 10805780629)) (lf 12148088985) (lf 13893198023) (lf 15503777959)) (node (node (lf 14966841503) (lf 3391845) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 123709622509781) (lf 1135037413930401964)) (node (node (lf 1384489) (lf 136349643374616) (lf 1384489) (lf 1384489)) (lf 46734143692867) (lf 123709890977997) (lf 2089087))) (node (node (node (lf 46730922074131) (lf 3522841) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 126458199326806) (lf 1450033) (lf 1450033)) (lf 12175328513094859710530) (lf 8302034753247350751392)) (node (node (lf 120409073901723) (lf 3211591) (lf 120409073901723) (lf 120409073901723)) (lf 94902964506261946789871642) (lf 114912791199944) (lf 136904835916005)) (node (node (lf 1008894837821505688) (lf 3244399) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 11732417495893935505438) (lf 136904298930377) (lf 140203773452495)) (node (node (lf 11879653513) (lf 138549740404776) (lf 11879653513) (lf 11879653513)) (lf 125908377215173) (lf 9298167940976811278492) (lf 1153061708313116862))) (node (node (node (lf 117110136316053) (lf 3408169) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840803) (lf 128657893703776) (lf 3959840803) (lf 3959840803)) (lf 5436448837) (lf 59930430971941)) (node (node (lf 6241624093) (lf 3162451) (lf 6241624093) (lf 6241624093)) (lf 35738222026805) (lf 51132995624981) (lf 61030211084363)) (node (node (lf 1351717) (lf 3506553) (lf 1351717) (lf 1351717)) (lf 17114325151) (lf 104576584816600607743361050) (lf 25233924200)) (node (node (lf 129205167022243) (lf 105565599039546) (lf 129205167022243) (lf 129205167022243)) (lf 12027664488512367419458) (lf 69825364451359) (lf 1157563659344150720))))) (node (node (node (node (node (lf 141841429446674) (lf 3227907) (lf 141841429446674) (lf 141841429446674)) (node (lf 1417261) (lf 123157785346106) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 123710025195735)) (node (node (lf 1237015) (lf 3162411) (lf 1237015) (lf 1237015)) (node (lf 33538661834773) (lf 126459138850916) (lf 33538661834773) (lf 33538661834773)) (lf 7315628109) (lf 1603338648727093284)) (node (node (lf 14832345243) (lf 3473749) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 1531270608053633044) (lf 13355992209000575352874)) (node (node (lf 29140078370853) (lf 3375485) (lf 29140078370853) (lf 29140078370853)) (lf 1441187619047702576) (lf 122610245001371) (lf 140754200363224))) (node (node (node (lf 13691617436) (lf 3244301) (lf 13691617436) (lf 13691617436)) (node (lf 12685025453) (lf 1572928) (lf 12685025453) (lf 12685025453)) (lf 12101532530700077023300) (lf 9371954918371161194702)) (node (node (lf 1253401) (lf 3473717) (lf 1253401) (lf 1253401)) (node (lf 1482905) (lf 2080894) (lf 1482905) (lf 1482905)) (lf 7449747535) (lf 1612349146718330950)) (node (node (lf 4228112407) (lf 3342685) (lf 4228112407) (lf 4228112407)) (lf 139101174472891) (lf 1540282755446358038) (lf 13429720636300764741676)) (node (node (lf 1324083581899038754) (lf 102264782405656) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 5570601027) (lf 53332555767885) (lf 14020088513050138345532))) (node (node (node (lf 5570224147) (lf 3293461) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 123159530176596) (lf 7449600047) (lf 7449600047)) (lf 7969930299079227113608) (lf 123710025212065)) (node (node (lf 50029725442067) (lf 3506497) (lf 50029725442067) (lf 50029725442067)) (lf 16711688345) (lf 16040845519) (lf 57731273498697)) (node (node (lf 53330676293663) (lf 3359079) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808194401632412) (lf 136904298930391) (lf 61030076833839)) (node (node (lf 57727649128485) (lf 105564391079976) (lf 57727649128485) (lf 57727649128485)) (lf 55530505183301) (lf 121510733455517) (lf 1720444884832075870))) (node (node (node (lf 46732801155093) (lf 3490077) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369129474381430828) (lf 139652339056726) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 129207314784459) (lf 1892581)) (node (node (lf 981886983818403986) (lf 3424585) (lf 981886983818403986) (lf 981886983818403986)) (lf 94905178124557991190806554) (lf 6107603027) (lf 136904835899593)) (node (node (lf 2617548835) (lf 3391859) (lf 2617548835) (lf 2617548835)) (lf 12953575599) (lf 9150593986187843141784) (lf 1144045712696787118)) (node (node (lf 58827831894059) (lf 116560312827956) (lf 58827831894059) (lf 58827831894059)) (lf 1026937276964839618) (lf 69825498701915) (lf 141304358969569)))) (node (node (node (node (lf 13020446866) (lf 3350935) (lf 13020446866) (lf 13020446866)) (node (lf 7315234859) (lf 1523770) (lf 7315234859) (lf 7315234859)) (lf 127008023109831) (lf 123710025162959)) (node (node (lf 1252047977422446610) (lf 3391789) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1387137825643986964) (lf 138553766936676) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15906480331) (lf 15638241477)) (node (node (lf 12684861589) (lf 3408215) (lf 12684861589) (lf 12684861589)) (lf 35738221977645) (lf 119311307415701) (lf 130307900137643)) (node (node (lf 10773348923201055662114) (lf 3473789) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115691421857) (lf 120960977551514) (lf 8389615675))) (node (node (node (lf 148439304618014) (lf 3162383) (lf 148439304618014) (lf 148439304618014)) (node (lf 15906349229) (lf 116561655005256) (lf 15906349229) (lf 15906349229)) (lf 12101532530700077006856) (lf 9371954918370892693662)) (node (node (lf 1261025489527685140) (lf 3391803) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 2040001) (lf 6375989319) (lf 1612349146650951718)) (node (node (lf 12819112095) (lf 3342687) (lf 12819112095) (lf 12819112095)) (lf 139100906021037) (lf 122610110881943) (lf 139104127639757)) (node (node (lf 11745435815) (lf 117657945423896) (lf 11745435815) (lf 11745435815)) (lf 13356277955) (lf 68725987057693) (lf 141304224522429))) (node (node (node (lf 10134659219) (lf 3227927) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 1736788) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443753096) (lf 141302345490641)) (node (node (lf 10404224882845128286226) (lf 3457347) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638710399027) (lf 53331750412361) (lf 57731273269289)) (node (node (lf 53330676293657) (lf 3309929) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244527) (lf 136903762043033) (lf 69826438291503)) (node (node (lf 10920940888539839889416) (lf 119858042454056) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 11953940561512800755778) (lf 139103322218709) (lf 141304358887647))) (node (node (node (lf 10182981059645553156114) (lf 3178789) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 106114751766697) (lf 128657491050586) (lf 106114751766697) (lf 106114751766697)) (lf 981897982156300482) (lf 1925351)) (node (node (lf 1946378261) (lf 3195211) (lf 1946378261) (lf 1946378261)) (lf 105015911211163) (lf 5839151171) (lf 1117020816129425608)) (node (node (lf 3422904355) (lf 3539315) (lf 3422904355) (lf 3422904355)) (lf 140200686117023) (lf 52233044189211) (lf 679987)) (node (node (lf 96218878664867) (lf 125356405981236) (lf 96218878664867) (lf 96218878664867)) (lf 47833655337027) (lf 53332690001951) (lf 141304224751809)))) (node (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009381) (lf 109964048269376) (lf 4094009381) (lf 4094009381)) (lf 1035945575865442498) (lf 140202833862815)) (node (node (lf 10671562903) (lf 3244337) (lf 10671562903) (lf 10671562903)) (node (lf 103915996881045) (lf 136354877866086) (lf 103915996881045) (lf 103915996881045)) (lf 14832738501) (lf 15369543845)) (node (node (lf 1302559) (lf 3539287) (lf 1302559) (lf 1302559)) (lf 68723839311901) (lf 120960776315028) (lf 1941613)) (node (node (lf 125906229469349) (lf 3383707) (lf 125906229469349) (lf 125906229469349)) (lf 141300197744817) (lf 53332555817037) (lf 8255266907))) (node (node (node (lf 13825851550) (lf 3293455) (lf 13825851550) (lf 13825851550)) (node (lf 3288719399) (lf 126457259802696) (lf 3288719399) (lf 3288719399)) (lf 128107132035271) (lf 1585320401457348688)) (node (node (lf 10268893333) (lf 3309885) (lf 10268893333) (lf 10268893333)) (lf 12953493673) (lf 14027448519) (lf 131407277777095)) (node (node (lf 14966579355) (lf 3490145) (lf 14966579355) (lf 14966579355)) (lf 139101174472885) (lf 118761685827734) (lf 1135037413930598604)) (node (node (lf 15503515811) (lf 126454038577176) (lf 15503515811) (lf 15503515811)) (lf 1630403) (lf 105181121531399715726917660) (lf 140754468700348))) (node (node (node (lf 1220629) (lf 3408153) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 119861129461846) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 141302345441489)) (node (node (lf 120409073885339) (lf 3293509) (lf 120409073885339) (lf 120409073885339)) (lf 34638576115755) (lf 114912858317001) (lf 66527500509225)) (node (node (lf 123705863938201) (lf 3195245) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956063) (lf 136903762026697) (lf 140203773485287)) (node (node (lf 15637749927) (lf 128654135607336) (lf 15637749927) (lf 15637749927)) (lf 125908377182403) (lf 139103053717709) (lf 140754603065566))) (node (node (node (lf 117108525670547) (lf 3227943) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 139652607492186) (lf 3959857203) (lf 3959857203)) (lf 5167996997) (lf 1925283)) (node (node (lf 6241394717) (lf 3178833) (lf 6241394717) (lf 6241394717)) (lf 103366643761306) (lf 102157552558725185994768402) (lf 1117020816129196200)) (node (node (lf 11476983971) (lf 3424633) (lf 11476983971) (lf 11476983971)) (lf 140200551866543) (lf 104575551798932480008470554) (lf 25233924200)) (node (node (lf 129205167038635) (lf 136351522422836) (lf 129205167038635) (lf 129205167038635)) (lf 56630687899719) (lf 69825364451415) (lf 1157564759124410560)))) (node (node (node (node (lf 147339658756124) (lf 3211529) (lf 147339658756124) (lf 147339658756124)) (node (lf 11879686315) (lf 123158187999296) (lf 11879686315) (lf 11879686315)) (lf 57729796874311) (lf 140202699612367)) (node (node (lf 118208171532435) (lf 3309875) (lf 118208171532435) (lf 118208171532435)) (node (lf 1368215) (lf 138554169589866) (lf 1368215) (lf 1368215)) (lf 1695823) (lf 130307497435301)) (node (node (lf 6375612447) (lf 3490139) (lf 6375612447) (lf 6375612447)) (lf 95509714830349899919622172) (lf 1761367) (lf 68726792478797)) (node (node (lf 1026919682362613922) (lf 3506559) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 17248559265) (lf 68725718605909) (lf 2072701))) (node (node (node (lf 3422724115) (lf 3178773) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 138551887888456) (lf 4228243499) (lf 4228243499)) (lf 128107668906181) (lf 1585320401457250336)) (node (node (lf 10268876937) (lf 3375425) (lf 10268876937) (lf 10268876937)) (lf 16711590057) (lf 14966972619) (lf 131407143297191)) (node (node (lf 8191210140627843104918) (lf 3424613) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971869) (lf 119311441764553) (lf 1135037413527748780)) (node (node (lf 26940786663461) (lf 138548666662936) (lf 26940786663461) (lf 26940786663461)) (lf 55530236715075) (lf 139103322218715) (lf 69827243663455))) (node (node (node (lf 46731190509587) (lf 3162395) (lf 46731190509587) (lf 46731190509587)) (node (lf 26941189365801) (lf 128657222615126) (lf 26941189365801) (lf 26941189365801)) (lf 12175328519692063703115) (lf 9445746397716005191840)) (node (node (lf 120409073868947) (lf 3227975) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550665770) (lf 123159329751244) (lf 128108608659657)) (node (node (lf 1008911880453079196) (lf 3285391) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 12953575611) (lf 123709622395033) (lf 140203773452463)) (node (node (lf 15637815465) (lf 139649252048936) (lf 15637815465) (lf 15637815465)) (lf 125908377247941) (lf 9298167940976408625308) (lf 140203706269886))) (node (node (node (lf 117110136348821) (lf 3424553) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840787) (lf 1835104) (lf 3959840787) (lf 3959840787)) (lf 6241787981) (lf 57731139018789)) (node (node (lf 85837127663781805736280084) (lf 3277139) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026797) (lf 46734814781461) (lf 61030211084331)) (node (node (lf 29139809902627) (lf 3539321) (lf 29139809902627) (lf 29139809902627)) (lf 9371810785588751483038) (lf 104576584825607806998102042) (lf 141303956185305)) (node (node (lf 837765199746654370) (lf 109963645616186) (lf 837765199746654370) (lf 837765199746654370)) (lf 12027736546106405347394) (lf 69825364418639) (lf 3162371))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ec5d1877c99131f945f14937927224da643c00b01be3102589cb130e0532163b5852699071e3c18487a491031e3c4404c818d961dd263fc3750fb131f65e787a498f70c4c63cc63b0f4a2dcc4994c77818a15e2639c05718e531d603c829897c3026c5f04c7387761462638c18b0d0931be0c5868698db1c5c3414b2d965a00ba635c4090dc2152c2264c69829e18ea633c067051d31964cd894b92f2252a631c18b05162d4458f4c6180ce30343bd4c5f8012002c33c4c5d921e262c4b34aeb89ca0fdc1e4852515d6140a62dc3b70766112262cc14f0ef218ec5d1cba312ed205e14788a9102e24246244c5783160a4a62acbcb12e5314e36b877a98a30a740614c4f89ca140a626c3eb08912f7e3688bdf163d312e17d87b8989313942824c47828a18fa622cbdf0d092ade3b88ab70ef5310e2df87b6988311c42c84c3f86a62dba61ec811052523264d08389103320644644c3b8e861a9a61cc5ed0f8d2ae655c893e986f1b143ba4c358d861dd2619c7430d5130c61e38682985f0efc1f7842a985b1e2c615c7190f4530a627484eb15a1309e38d83cb0d0521d600388751007260c4014aed829e0e32402c80507862bb2612c14d15b72b6c0174c238bc218ea43bc21704220e32404c02f1066202443b81a698431c1c381847b08b5307e031828c9707019c5c14c1d8e8206843544c1b84ee0bf41454c1983660a82411c823003d305e1898c0b0f492aee55d8976982b1394609c0670a09304636883c90d0520065ad86828fff20043ff4c0f87ee1492606c97d16ba1412605c98d1027204c4bb877898130c4c3d24c0780ce0a32602cabb127d300e1e48c018d0625042814bff805e1d4441b892d12c12ff60f281e90af215d45fdc0c9019a2fe622c845515a123b64c088ec868b0ec424583e686870d14010834296bf0cec5af4bf597ea2fde2e987330f652fd65bc8bf482b305642ea865e97eb1ecc3da85d516bd0f8624b83e097e7125c1f34be997d22a2a5f8cbed0e661cd4574802717df0cec3db4bed8f661ed419c8ae897d7004405a4be994761b544ec4be797ce28dc36a89d497cf1b1c36489c897cb16442c4853b00a6172c0704ae98b962ba25f1c36b0fb52f862a1853697bf2c0c3ba4bdd92ea1dd25edc99b17b32e5c3ba48e992c623a25a7cb4f0ee92f5e30784050a712f562f1863a97a7173c1ee851c97a32d4c4ba4bcf932a261a5e6cb2f0a4924464bc89109797265c4864bc9964224ea45cc02f06ba20d44af88b8973b0fdc353484b9096260443444a5894a2e72494c981125120e6497880f805e203c41c4bc786120b825e2c4ed0bc615e25e1c0df0b21240e481898b12652f061d78412977f1d343e34bbd865a1ee25ddc0df05f1221640c888490ff25e443f4bb9932a24ea5dbc6cd0ef92ed61af82f297672ae44524bb1957224125d7c37505e52eb62f687ca9757188c5d4c75d0fad2e9e4ca8930974b095401b4ba3902624d25d0c8a311812e7e2f8863f173b129c3e348a39316228a5cdc6070a6924f64c5893c90b724e442d46af8e861aba5ccc3d90a252e5e409897690bf260442f4b9592ee25e44614b938f9612cc3e44b918c221f6a5c7c02f01a220c4430c98310c12e361ce82f297172d343e54b898a4a12c43e34b87865a0bca5c2c3df004d2e0e272850691030c0c3d24815902a22025c0c7711142265c4b24b7f8c3211ac2c84b7d864e0bca5bdc3d30a252de639a802696ef1e945bac97516e7262c4c44b71932a22825b7c5e70f952db629e8b6b8c2214d25b4c61d0a752d9e19687b496cb20441454b638b76162a455c81911552046451881116c325d43bc4b5f8672009a5aec81712112d6e28389419282258c4834b59851e2d5e4848b55927222a25a9c98b12052d4657b88a6969f1f245a6c973132b265c4ca4b4b8d4e2d265908972968f186c29d4b458b321e925a1c3f50d4d206e4ca881b168325cc3bc4b3f92e221da59ec2df115b206c4564b3b8fca1eca59cc40916552cde36e878691d7205c4754b358e5a1ed2599c5570f0d2cc61fd852509661a9a597c91112f2266a596c83311bf25c446f45f589da17d41fd8524965714fc29b4b29903625cc3bd4b278ef62c0658088a2964b1f9419b87b4964709dc184828a9643265c4a34b1f87921a1a58ec0790a2d0cd614c8333866a0ccc0134b0b891a2c2a58dc5410a692c662628b10962f1d7c2628036962b1c643804b13930e25464cb89509623096401b4b0f891e08940134b0d83f20be2585c48f0f652c260f882f4960f0de4582c377006d2c0e49e8b01931625d24a6c96312992afe55f800695ff0de431287de95fb044c1794afb85e604f42c54af981be162a57bc81512812bd63b58af38792140a575caeb12192bc63108aef8c3e00da576c803000d2bae40d8900959f001c0c68ace95d317240134ae786622b2a572c33115c70cbc0134ae188ce009a56fc75b15bb1d6401b4adb90622b6600f8ad7900a20923ffc7ff000d2b5633a8ad38cee003a568c007159f007c3ff898110452b36417898111ed2b2e398872f004d2b262358ac78c3e1622562c32105e52b0e18987a2958310242994abf805e200c4c18830957b20c40174abb8f422ae6409898c956f25944cb8972956b026c29b46bd8d7a0a82559c07d0a312ac65518a8b0d8a2a52557c103004d) (ReplayFast.packedGroup 6 0x265449b8c490af215d429387cb0c6e01a403084a09a8334bc69f8d3d1a820e04156877912ea25cc4be8b5311a22f2c4ca89370f961f1c1ad83591a9209dc6aa89cd139e13b46a54d5591462d4c6aa8a451a8e290a6aacd5500ce0a3c0c58a7914b629ac2ca8c489aab26cc6a789b09a5f2aac50a8a671a5e29dc4fd84ed0eea1e6c13b8d4a9aa722744cd4d5190d205426a7c4e70b2a18dc31d84a5105221b40a880ed01e615e4282890512392dc61a9892316e21f2a250c121019e12841238d4d90c22af26a5c96712e935264f389ed13d627a42ca84e70a4a141431d85790a4e12c4079803d01522af4420806a9a8f13b44b34d4589da149a6a1c63b173e169c56d4d418ef225d44b988a311a226543e583531432271c4f18a1f1442286c50e84e504ee062c145859505a615e2491c2fd124534fe3ca8793140934f669e8d3f14d217dc52c4d3f8bce17b452b4d3d950a299c2f18a769a7707cc38a4d398c4634de31280369a6b12e4261844c9a67003c1db85369a6300440e94d2f95221b4c4ef4d2d82620572695c78f0f162832694c6d31745138625c84e0997f130c20b4bf594fa26e46908a24932f265c550871915212df609b80e0932f1a0c548498b8e321a0a4c2ca9b0e322a2a4c1c4c70ed218ae018862e8c4f18ac019862693031e3c3c48a1492f304ec052497187b2111a4b7c3d1088d25b6070858e92d7281c4fe8c69134d25a628c81110a2525963c6878f1409258e01180e0923f05cc48f495f856a26924abc18b164524e615a89b4925b11b4233858107c6144a491c27703160a2a48fc2210335246e0c4868492331b2465f49158fe22fd245ec35f16f9007e45e801e800f22f40034853917a214a424c8bd109100be496802e91e724b44794847925a211a414c95f105120364af880c9017257c405489992be2262403c971100d21c64b88870909f25c4427484392e2210a410c971104123fe4c1895691fb260c49148ef930623ba444c983111121064c1884090cf260443348879302221a439c98110e522764bc889c907b262c41e4835931620d2468c98b123522be4c588ae9123265c448482d932e20b2465c99712310136465804c9167232c459485d9196217241dc939107503fe49c80fe919f24e448f48cd927224521d6c963075908764b1821c8f3b26143ce477192de1dc244fc96d0ee122764b48770912325943b8488f92d61dc227bc8ff09ed219e47e84f6875b233c1d6483d919a0eb241dc8d107590a0644e8280906f227c140421d9122087241ac88f043903fe43380fe809b20f4026482d90760132017c837005d20a641a802e803f20b400f4827904e007a406c829003d001e40680069017202c0034807900e001a693c6c30d9a27640cb86cb14760f74335866d001e01e428d829902261a84117849b004d2ff63cc8bfc98c71b546314c038d8e300a5c6c375171931c63648c7082b31fc40ac4d258f122b0a691c7890f912c563c58b14997b122c65e4d21829e0e2268fc1130bbe3476012834a9a3711ac2c449679316259a68cc46b099125564b189549a2f26243bc41d583aa1122615cc0b185534562a28532914b25e44524d0589da2f324a9c9310c7520c64c58952904b1e246848749005e20c44c188251a0a1c8438f801e931326244ba4d13826e0bca688c4ed1485343e0fb82f09a1b03ec3d2482f905e00ba685c225040134262d78d0786361e92682c7a30f420c6c18c85ad003d340e2f987ca9a03018c18d828c99ff03ec146482b803e24b44154cfd8bee13b42924cfb8b32291267cc3eb0a6533de3c487a29007200c00348d7925a235a56bc01f15ae22521d5c3ab07f923564b888d499eb05dc1784cf38f1a16643d04cf185f626264c589890f4533be11082f08e731ce43ba4ced8e861f1a566c4d3159a00ba64ec5e7193933ae0fe82f0990b186c3ef4977825a04040ae490d89da291239cc973132e24344bb8979133632143e347378e6e009439c48db9302236a0dbc1b7054133a601180210e75339e2e287b719cb162c2c4822f19c70414585802699c31b2c1fb877518aa14aa654c98d126a16bc65487a499bf18043e54cdd816202bc0a789d1002228ca5b2c76d16c9336e2ec85d7004d33662e985d5004d335e2f38c5883b3076c0ec844e99ab17ac31f84a30a49334e0118025068133463628b498eee2d243554ccf941a0c0c5124c0189ce30024b3c9670ee1333620d863699970dec3ec4cc9940227fc5028cc789ce2bca662c5410a2d32fe0c58cbf18e1330e312837d0fb53306082858e905f26044174cbf96a20a2a65ec3b108e12f263538bc90d0531763b88c5d0a4932ee3ef87d706ca1ff265cc277051532de28189410d0d32d63f087d699671e2c38c87a098731e2461c4cb18f121e82482c979120924fe4bc893e995f245449c899f0f8d21664bc8858994f329c4ce4cad8e261642637c6c918dd239e4bc88e6995714fc5604ca981ea18ea653c94d0d4d329600580531881328e3c887c899431c4c17c4c9f829e190264ec7931929326e1fb8c998a4a1a9c594c94d1225251e5948946992f2f6c3e54c9597b61f1a649cc650f8d32463ba8b5597a2140a484c90916aa0a32647c3530f91323617e8277051920ce419802e95772aec3ba4b4b96961dd2645c02f106a257c428808c974f2e9c31d4ba3829e)) (q (ReplayFast.packedGroup 6 0x257a6c4cd3d1ada36245318a67139a27a4369877903162dc413b897512e6286c49e88a3132a0b6414587cb0f8e297c183830506b60d643a48d8b8d0a2af438d8ad89b1327d469e8d6d04ee36246c58a77139e29cc0c58b710da61de450e897512e60b6449e88a3132a29bc342828b1b1f1f2c3e387490e361c741838d8d86b60d6456d4d8b84ee13b444889731b161de45554d8b84ee13b444889731b161de44ed4d8b831609dc276896713321f2c44f88cf119a22444508d8b18b9257e4ba8973114623445e589950a4a149c4af87ca9b17257c2934d8984ee35b45348a811b0f13b46a54d419a7a35045304d85815218ea6a0cd4114e1360e15782b5135135066a08a7e843b062417f826303ca08726a0cd4113e935d60668ad09a8327646b68d751a8136066a98bac9a8309dc276889112ce22844cc87cb1a8135de16c89b89aeb062c13b84ed1ada224444f896718ba228446688cf1332149c4af8d4192460abc516495f824e0d643e384b1105e33244af85789993166c2cb8823060a32e24b5c7ff107d257e1698cb8902f155c250c6e10f0d0b666b385d90bae2b2c5af87b484bf0b641a684a104be281c50089c5141227845028a03142616540c584e70bc6205c50886d30ef23244630897512f625cc4be83c907960f0c49e8b53102a2f2c49b85050a4a18dc034806109461a144a98b650436209c41088df100e004c1ff81a3039d254e4688d770af1205e5038a01140a139c2ca881716a6141403382b5134d205e5028a071406178c50085951266322415a896a84bf097c40b8d411992257c6ba879b139e29cc0c589529aeb35046ba8a5709ca36126bac4e71b06178c6c08a6292bf270c4af4cc994f2296c2f18a6a92bf350413b895f14ae29642738d7492bf09dc2728cc90bc6257c4e74cc984ee33244e8425f84be270e3cd8a7092a72d9417e895284bf097c4e18a49151a27bc52d8d7b84ee357e2728d4a9387270c5228a4313ce29442768d809387270c5318a5713d2139c6c049c389ca360c6af89c313ee27ac369877512ea25cc4be8b53179624dc2928d7b0a4d357e2728d5f1b0b36045394d5f84ee13946af8d4b13b5360e54089ed1b0309dc6a5cd4b0ef1097e12f8a8a9afb0f3c00388d884bf097c4e58a451486279c276827711222284491836b1431097e12f8a5713d2296427382771aeb16546ba8891120135d62828067056a26ba12fc4e504be273c4f5827712bf2244450892312a70dac50e425f89ca35f42ca8d81138627e412f8b5311a2259c28285030af215d413e827f07920f2c1e180c90ffe35d441f8c890a4a01ac4f18bcb029e254a12fc59509ca243c49985250a4e18dc31d84a30236257c480890716ba232c2bc8575019203341d48475113e09f416a82db1006201c55e88f1104e117412f81890439257e28280a912bd36062ca84e504ee357c44f8b5d09ca14140338d7f856a268a6bec4e513a227b413b8cc98ee222ac491836b143d12862508cc89af723442ca85050aea140c31d80f300760ea423b83c91aea355c4e14cc99a7a281c5008a15141227845028a030b2a34fc3e58cc909ce266c5a988d11222313c6248579078601a40308d76894334f46b684a114aa291452189e70f9613b46be44a19ada34f42508a6714ae27a43e584e71af912866b684e5094229dc6bd89ea9afb355c4cc44a189ca12844f78a911af709dc6a987ca8943139425089fb138627b43e58595133626644cf89051222234449b85031892149429385750c760f241e583c301e600ec6ba44a189421f2c5428d5f13bd128613b84e51aa50b6625087db1a7a0b645038a01142a28244f08a051406165469f84e719922d4c4688503189215e42ba83c300d201846bb88cd1796267c49887cb0f8e18ec08e84ad048e35e66a680ce9aef149c0908967019e09e46b8c80710c533265008a07140a139c69f8595121e24cc4cc85250a4e18dc31d87cb0f8e128c08d8247101e20a447d88651ab615e448e89051992140c20c83cb09a5356e08d804301da033a10ec71d04390b666b68d3d1ab627ec4f389c313da27bc4f589e90b2a139c6b88b5311a2140c2bc857507920f2c1e180c9019a35d429288cd133e1f2c16c89669aeb24f4254896704fa201c6ae88f1104e1b2422e8d738e3a246a6b8c9991adf1f2c1a982af13c535b63ca879b14ed356e69e8d5b14aa29244e58b711ad70abc50c4d678f661edc19d8aca9ab709dc69e8d5b1522296c53584ed12ce359a6b4c35906a6353a6b3c9990f960d4c1578a209ab709dc69e8a7109ce356c4ef896713321f2c1a982af138d356e69e8d5b1abe2a145b88d65855e287a6b0c7170f65357e27385951abe243c49985270c6e18ec08d8d609ac715e444e891c9097046c06480cd02a2212c0464d618316139c13b889d113e1dc448e8b5d115615e42ba8c49124632e4064847500ce0c140a8880d10d9357e2738d569abb12a41ff800711c1356e5338b71055e286a6acc7170b261eca6abc27712cd35562d38d498796140a250c7db094135064f68d2f93d6178c4f44817948e29142f18a42894334f46978d3f0942294454089db151a29cc53189f714222dc451482770b2a062c15689bd00ce205a250cd2f1a7e34f46a08a071402271450489e1140a280c369859509ce1dd464e897512e625f45a988d11796) (q (ReplayFast.packedGroup 6 0xd4c1ac835b17fa353a066caa51ada03346df8cc89b3f023c0584d7f82fe061c6144cc994e235b43e58353199229445148bfd1aef0ab44de4cc99ada1f2c1a98a4f1b062ff62ca84e704ee019c60989011216232c455857905a60a325acc06716b2304a066c99b04ee03345288bfd14e503366df80cd14e124e627484eb0ffd211e36a8b1e819b266c4828cc91272033452784e70b2a304c6c140cd934220644cc88af1336229413b835305fa34841708cb9051a0b7c1c380c9019a05fc0c3826103da22344238bfd00d924e649c899b04ee35ac5fec4e7113924e64d0881913322344457899b1296229413b835305fa348416f83871972071c0df8c331272153c4d684e70b2a2ff249cc7871b3e24e2579c4e70b2a2bca664c18b133622944cc827719720bec4b38cc909ce1b0c36a87870a9628ba664c99b127e372434243a794fe0e9c4fa4a6b9b7a259c433c4f5100d21261a98c96874f2a9c424825f1ada09dc1d388671afe33245478a6b1512179c16c8a2106a60bf43e5899b134222945cb8819051636bc3bb4cc98da61ddc4ba88a3124633242f38a7514de0b6450e4cc9831609dc369877712ea228c491897d126e216c4b9899512f620543e5834d06b60d646bb8a75145633246394d93831631c45df8d318d0e2af42428ad8999309dc14582fb0a8614fc4df8a3f1a6209741d08141173e18fc31d8abd105e13446644d778316228c14582fb051e1b4c28f8dcb0a8614fc6c98dcf1aee0044698805b04ba0e840a08b9f016620cc427808e9b9f28946e6c7b50f6e17645654dcb91460a3c02b893d0a320eec3458dc98e2e1ed26e3c4851b1f1ca400f895a9aff2a2c6bf85e714ea29cc53782d9143a0d4c49182fd1146230469082b5136135fe5528d6d16e23622433c3a7154e21246b689dd13a6273c4eb85e705b2271c1a982fd0f96266c4d08b97103234846bf89db0eee1b1433789d4874f2764553884904be35b41d38a75151e179c43386c30da613dc554486796e228ac43382af1551219e0c5877712ea25cc49e88a3132a1a146c78cb8874f36fc1d344f78a821e1a1d3c3a7151635b45b88d9515450e9e13b84f90a3e35b427b85e714d6062c369877712ea24f445189670d0a1a1c145828f00821c6c38e83a7060e219c41144f79ada13dc29f8dc70d861b4c3668a8719562ce409d86710ce618b40078d35012a00626e3c53f04ee1ddc4ba8a8b1b8b062c63944f789ee1b4c518c6d7146913de13b84f90a3e1ddc4ba8973127a228c4ca87cb0f8e0d6c1ac87491b8a29ac518818b10522244343828f00820efc27b4dc58eee25d445188d1127a2a2c13b818b0d0a0a2c38b86fd05f60b4c3dd85930af531ce49e88a30d0e31cc1474849909229fa6e1c5431b83026c29a484990922a9c6dfc5e714e136f627989669b7706940d18abe90932124553496b8a86144a424c96b10922a926dcc5d719b62d7c39a87b49b6f208c6d9c5971b6536d636689d89b67134431b4db1983636be0e38386909321246d6c99b172e36ae3bc8aa29b4f1de454b48499ada199c4244da19b421f2a6c9cd93142d247648e85169b43266c5cb8d918eea2a8a6c0c3051adf061c1454cc98b362b640c38cc89ad3074c0e88167035125ae12f8aa512d62a9c6b2ca711a83179c53f4a6d99b61eca4b5c96b13e927ae27a84f301962afa4b5caa704ee15043c386dd1ada21244cd899f114a24dc4f585930cd229fc5388277114a252c36184f90c76367c44e84f509e62a6c6198d9505fa053c0a6828d197201b40b3896a93d715043c38cc5123b144c02b8699051a0bec3dd48498f961f1c1a98d4084bf097c6c08d6d109224745558a6714aa35ec4fd491d909234f46b6891d1486298c52b89e914b2139c2ca877912ea25cc4be8b5311a2265449b85050af21f2c03380cb1ad124764fa8d6d1a7a2124334827713d613b448e8a7d1b22199c53d49eb84ee291453784e51b22199c536491d84ee35b427689eb0f9635bc1ad835906a61a8c6c88d6513ae2a746d085950d9a24726d0c779153935be3338a9493d713b46a9491d92fa318449b8d4e9093212455348cd916224745fe82de9093298433d8d3d1ada368433488cd13e6279c4f689eb09ca16546b7899b1332267c482891111a224dc28285030a4a149c2ba85790c6e18ec01d83a308aa032420d80a9079e01ac42488d89acb29145258a4d09da3642466c2771a7a35b453884ed119a354c3e583531ac9233613b86691a7a35b42768da71b22233451c82af0f0e28942b1835305fa2eb46cd8bf49b53044c2ed48cd89da0fdc46685249b4f34f46b6866709da09dc6a987cb06a60abc5114da193ea29c453f84ed0dce367c4668da30a49233648788cd16a6267c3e583531b42293c6d2c0670b2a14126d1c3f7147536864668bcb133e24c43e5835b06b2353c5274d9f8dba2a526c0c25f1b022a926cecbad1a42366e40c89a09b032a9c6c089f49b33098456d4d8194fe34f45308d6d1b0229c26cbc28d05c234841c480ed007a0464068806d1086218a6c8c74312ce26643e34d8189da09dc6c883531b0136561578a269b270b6451c4d9189da09dc4b389990f8e199c6a0cd411b132a6c16c8a269a831d0c54a495f89da29c212fca8b0c4e0b3412f8d3d1ada35046c48a75150627e45548a6513ba2ab427687790316) (ReplayFast.packedGroup 6 0x5446a14e0784ee1de44ba88a3051e019c0308d811bce25f449b8973132a25ec40a88af0f921f2c2f985f11c0e13fc4178abd103a21a4449882310c2372c0a880d10c820b9c268816b0026099c0e54e078476090412281cb05ce073406886d710c620840094e01847609140e64dfd84ee15ac0c5817f030e37f43bc897512e625f44518995126e379c6a68df50f8a0d6c1ac84ff094a380431b44ff8ef225d45a984fe9beb1de44b989950f9617c42f987c912ea228c6f388af02fe09dc6fa82771c03169c6bfcd7f12cd37d66fb8df509d2259a6fac80b100e219441980d11be937f65f88a8c9beb09041734d4d8ef225d44518de712e626545a987c70f9217cc2f8835909ff20bc4198abd1046372c1e08df7100d02c604a856b016235346fa85e10be617c42f684ff1452286c3bc89751bf61f147028dfd1c013816451893d04ee062c3698daf1aad38063bc89751146379c45782770f6a1ecc17d859305c20b7c6fb8b8e9bf71de44ba88a31b02379c4be893716a609dc3e48359105e20cc55e88691046372c1e08df7100e05fc14780671352054404d86410a6a13442a68a169bef13ac0308cc8878313a41e085029b572e5c45844ff85fa025427f8dab197113fe2b58095016237d42f985f10bda0d4c6a687c90bc209dc1a982fd174237dc455897f0ef213fc4de4df784ee0d4c17e8ba10ad6379c146806109fe26f43bc8975115e37da27fc4ff1b5722ac4bf8daa89ff0bf41a982770ad6379c146806109fe22c46fbc2e1171e0b7a27fc8e7172e1de4531809b0a7614d41f5854d147a22746bf84ff09a210a40e484269beb15ac6a68df69bd321a4435882f1b96376e25286369a9b266c5cb8d4d0ef228a26a6c99b114a379c13b89a110322664457835305fa37b417082df19720a340b48df4816309dc2b589db138e0d4c17e8de90ef21f243e589750be617c445188af1bce0a3417082df00c22e3a04ac2af13b202c46a682771bf617842f687c51bb622c446180950f6e0bec1708dff818a162a04ac2cd0b92172c51382fd012937ee4ec8d4d1bb6266c6fb468b87921a2a6edc8a519720bf45134d4d8316376c6a6818b1bee17846fd8dfd95161cd45748ce49bf70b343da8cd3144e1ed43d985cb05f61f142f685e1059a37ec45188c1012b348404a4dfb8f6a1ecc2e582fb04ee0b341468067012b26ec04a8a609bef37fc3e54d4d8316376c6a6835b1c0135362b58df6816327646fd85e10be617c42f68d4d1bfa0abc0584e0380ce2d661e4850881631f241a9835904ee286c4148abd1b06214467280670b262ba41478b59040e22a42758b5d10b6023c28480af0162052c0088ad9142e0f2c2a58a210dce1e1a6fec99b114a32e417e8a271bb6266c4528cb905f61ed438b893f04ee37f41474d4d9bf617c42f985e113b2062c0bf81871a9a0abc3e4835306b209dc5108833157a372c6728ae90e6a1ed417d8d8300ce0a344548b5d182613a427588069a9b27640c58dfb0be217cc6ed8d4c97df172c5f74dff86a6289a6a6c99b114a379c2b58d4d144d37ee4ec82770f8e266c4d0893f114a20646ff835b1bda37ec65c828f05f6019c3da8717144e37f45f882c7136937f60338dfd0d0937ee1ad87c71bf638064d088191bda289a6ffc9d9055e15ac3e38df7933626644578df7144d37f633d86c917d226ec54a8563094137ee0c58dda9bf3152c2274df7914a379c13b835305fa32e414682e102fe37d603080d11be7218c6f8c8071bd713a444e4ba180ce34845d0828c812b153c29a8533013202540708591097a0ed456984709bd3268440c8999115e266c45282fd06a615ac65c8ded1bd637a26f7c4e50a4d37b617e8147071137ae1828277031a082c4e982df17e20d4c4e34de9933622946f389a110322664457827706a60bf46a6838705c20a340168899807a0344432889904c9379e13b83071bab01a41464d4d934220644cc88af1336229413b835305fa0b8416f828d070e00f406882351a99339e06682cd19ce1e543cc89df155a295455085c519821edc3d98aab05f61cb45938a9099cf03346ea8ce71549379614680ef05c1378e0db8de1881a003a6efc70308f61c1a6eec861111207b4172803d01a137664448abc9ba700442174ce7859a339c4ef8a55155617143db87b319ca0bec1178b2715222fc43968dd30681339e6738a4e9a63062c638874f1a61362e3a58d8a99cf27642e287b31bb237742f08ce69bbb27642e287b705f61f2c1a98a2715462c9c6edcbf115152c9e0c586d3164e32e26ecc5c50f6e0bec2b5899b1b2e22944098a2919722fc40c58a8c9b9f0cec5af8b0b0932163c6e7851a9bab03346ea8aa49b2f268440c8999115e266c452827706a60bf46cb45b98c7618fc23f801f124e16e26eacdd5149d2e3e1208b8e99cb1edc67287b29baf2b2c3da4dd5859a33062e287b70f6608bc6738cc10e5a1ccc0138dd3820a043c2c7851b1ba312fc65e4cc18b8a1edc3d9822f19ce330408780271616163c6e7c05116f9330611785c50a2e146c2ab849907c6009c1d88cc0819b03344fa4d4991ee134a664cc0d0ef10e9e1ac874b0f91097e2ce8d48819b29fc55383a704be35b44ec80cd1b7e33226e5c5ab0b4e2b626c0c2771b013326527877912e625f44ca8937199229c26d7c28f1a9f13fc3434cc98f96)))) (q (q (ReplayFast.packedGroup 6 0x26444528b971196265449b8cb91b020a340bf87791aee3406680805b0bce376c31b8abd15b2200c23a84f30ae935de6bb8a28902329cc60588111026391a1e0c27706120f047278a450b52320c4c388ad132a0b7c3e487cb172609042f98e329c9f16642f38c83179e1f2a1e0c3c1149d04860908aa69c77049c08e80b29bcb1b243434121824229fa6eec2770612320c3d18487167a360c07880fb05c2369e14688a51161360e2da880d124935ae408828c8353121c13b83090b6a2484493885f003e36041078da7114104866c180950352276416689810241210e1b380368243048413b83091bc904862b58277061204844c68987114a22b44ca828d05c21f2c01e85f301a2218c4218ddd00d904862b582770612320c3d185ad167a35ac3e5899b1332267c42c88a5115e24dc14682e115b2203401e8e3b11f221140158121023201b431f80b30022134a6f2cd09131a261c45288ad1bc934066848bb31a0137762f885f304ee0c246b5898d130e22944568995051a0b8416f87c900b62e3a6b5c5f10be609dc1848c830f4616b459e8ad910562af44ac8d6b0f92266c4cc88a5115e38ec1704d6b84ee0c243a5824105be1c9c45888a512ad2cf613b8b3c835306a44ec46d9932224dc31d40478a561494023808c8353360c1668095130206a2229c03b09e2149a1f6c4cf0c7d06a672583ec815b0c2413b88a5051a016c6808cb902fe255c6c0887f0ee60d641ad8d6b131e261c4c88955115a265449b84530f8e02b471d882305ca221c36c882e815b1f1c1a9835906b609dc18485ad1bb618ec31b802f157a02b426888791136253c0d48ddc88a70d641ad8277061217c43e28833157a201c56c8ddd08a61c7c3804d6b861209dc452828d00b6340402b8353190616b47218593113a13bc6b58cc514c139362a0855b135d392e1a98d949c9306841504da785ca034402588908853263472343ed885226344528991126e261c4ca88ad131e25545cb891111ce21fc1f64a3d87ba1a8236cc74903d90fb613b83530ef228a41f68d011aed0fb63bc8a51061232e40bf895704ee0a346c0856b0db2164c2d683ec8db30d4c1ac835b04ee0c246ed8829005e20cc55e886d10f2226c4a78ad91bba1c7c51e863b0c6e1f1c0a880ad09a206a63a182670db206a40e84a3d8bc217b43e28a631b8626f402d880708a61c02214cc831a12164c2d68da7114a239c4888b9707db09dc6c0880d108a0c24146805715b2255c1ac835b0ef229445468abd0be2145c28d83bb07ba28f42678e4900b6004472183ed08513926528806d137a010401d85430a4e298a6d3c56b1c8e22ac4bf899b11620c243d18c830b5a164c684835906b61de472487c7104a2a746d387250cd22a326d3c99b06b20d6c56c8abd177e19bc6d34e4986b20d6c13b83090bc217c455e8ad9041e37fc1724e47933622c464185ad1a120d641ad8277061232e46c08e3b02fe2b6441582e5157a22342f881ed104a1f1a720c35306b20d6c7204e4587ba144a721ccb91b0205fc568404389e2010c2934e418ef225d44518d8115b22af42f8886a9c7f0f5c2894e3b84ee3604146880d007a2194068486b933624d44358e3b157938f64088d809c7712940a8863e9b07360c5534e31823a18ea6c1c095059a26046c18e3114fd38e613b8e37913a263271ac85f104538ce13b8309105220bc4328e3319061e8c2d885b310462cf66c0820f167a2282719c277131a261c45288ad1c5e0b82718c5a91906261c4ca87cb0be217cc3e4830904ee22b416f824105c2263445289050ad638a44148abd10ca034403482910a0a05a47064e2f84ee379c146806101a138a627580610a09360e1668095130238a46c18a7e9c5b25344474b898bfe2e22715c4b10a492f362ff8bcd177d360e18485a919062634452835304ee0a340338d829c5338a44e889db0b52302c6414e2987822a043bc8e2784ee0c244ba897316e6228c641828d09fa22421e0c5a91906264449b8987132a2634452890506b20d6c13b83091972379c6c0828d02fe01841e08ddb8be2376a1e0c82f07822af204ac09513e9373e2e287b30f6e373c6724e258f6e1ecc6698e23845e1cea710c0650169387e3db87b50e6a2ba270ec14f1349386e1e4842a9c3320bc55e8dcb1c3238346644e1980ca01741e0c8230782200a402c8910d0e09f44024e178bda37ba04ac09514fd38563a18a7c9c270bf41a9879504ee228445488a3115a26545ae88c105c20b7c3e487cb07120e1c0928241096603b4131882f157a203c434882310c224bc0a980d10c06019c2788c491c23120c2834095812a2a92707cdcb1826383627484eb1005382e4538af7108d38264178abd1066201c4118dcb078135362a78dc099cf37d460d40cd8ef225d44518d811bce25f449b8973132a1e540bf8df51a9a0d6c1ac87c51a85025667380cd012a1e545534e058346004c0e74dfd97de2b2c5f64095812a2a9a5d0c2fd174137a62728a668397026c0e54ddf8c3200da0e5c54d081214da058c40f006d025604a82770ad602c41c089d91bfa2a8c3bc897512f625cc4be88a3106220544ca89371bce360465c828f00c2019c7028e0706b60d641688d430be21f1427f882f157a001440e88691126208c6e581511bbe1904268801304ce072c6dd8bf1151219bc5434d439bd2) (q (ReplayFast.packedGroup 6 0x37d26fdc5571c8937d63f78a269b5b0d4c6d64dd3998a35dc2c54db1897a11c26d6ca270fde2a92169c2d30b11033606680950f3e1fd26cbc8031a0111e62cd84789b270d4c6c3c2fd1a413546261862c99ff0bf46d840cd9b5a033267dc7951b2d03360668a7e93d700445f580b300b6023a436c66d001d11e60648578885f15e423c857e819b2a8c04a80cd0fe910a6008842a85cf1d2467f40cd819a2762169c1370b1d033606682e7085e0b4c214415182a21d46414886c88531e543e5835306b20d6c3bc897512fa2e5c4518937085239043a8882910da054423fc63f08fe18ea3a8cd510f8d0b4e3ca87cb06b21de471e897512f625f445188d111d224dc60f875114e233ec6808ad90b2e18dc23a85750af60b4c4f5817f197133ee31387c7093e2efc316813b171e28ec59c8a94971f1b5c0088cfa8ea31e543e5877912fa24dc4ba88a3183e25ec474893d1c7a0d641ad87c7171e35446808ad90ea228ec36b84d11ba6120c31b47518b8a14fc72287509aa32efc6a3c749153634c63378a94971f17143bc897d126e25cc5e5897511461e543e587c704ee29845c784b10e922e7c29580a9051a0a3c17d818b153635fc5454b8f8b8a1de44ba88a3183e25ec4748e3d014e340456c8b8f1476159c36b84d10a260eec6e94b8f8b8a1de44ba88a3183e20c449e8e3d014e0d641ad879504ee1d441ee851b00ae35dc146858f05f60b4422887b91afe1c5c3828a9a885f1e5417380cd04ee10bc6988b8f1b0e29c2698c7950f961f1c3bc8e3d12ea25ec4be88a311d224dc60f8a711a6228ec36b801119f636cc6c64d318ef225d44518c1f1c7a34c4530853f195614cc29a84010142003c49e87950f960d641ad8a950d9a364c3368a8a9a631de44ba879510d709dc6a3442f84ee0b342e2858b10d61de44ba88a31aa21e543e580a71aee146c3bc897d126e25d44518c1f12e62f2c4bd88e9127a38f41ac835b0f8e09dc217856714c20f743a884b1173e14ac054828f03162a2a3a8c02f12c237d4545818b1a62362c3a84df58da62a2a6bbc10300a20202217c7950a7e28ec36b8011085e33ec6c6486b8f2a1f2c1a9835906b61f1c13b82cd13761de471e897512f625f45cb88a311d224dc6a8855914761b5c2148e4110d635dc26888690c6e20bc24184b1084d10a63ca87cb06a60d641ad8277060e0c14214828c9aef2b640a884d10c7d0b9e1738aa297fb09dc17e8d2105c222bc46042e7954a27645fe877912ea25ec47485e7019a1e5471e8d770f9229c44518c1f115e17843ca8277059a17146a8858b018a0b9c2f085c50b1617b453082410a7e28ec2f885f30bc22af42178ad89aef38f43bc8975114625ec47485e714e2307c2f08277059a35442f68a610a7e17842e2858b0be228ec6c6842f814e1b5c00884d1085a10bc1f583bb0a76146c0508103010135462e285130a2e162c2c480570206014407083b109160a3401982fb08e2350e56587b897fb2ff4066430584ee0c1267fc18b0da6362a5fec5ed0bc22e3e4dd8dc314c103360668a7e94e709dc14682e105be01840928b8e819b03346df89d91aee293c3ca87cb17fa381c53985ab0b4e33fa106c307051903366a880cd13b208346a18a4e9aff1cb43dc4d438b56169c5518cff80ce1e5413b877912ea228c6bf828e841b08345274305860e33fa106c5ab15461e543e5835306b20d6c71e8d42819b164c3ca82770bc217cc2f880cd13b6272c2c580c51bea268c3bc806712ea228c457828d060a372c680820d0f9137d62f885f30f2a37ec3e4820d19cf204c458420d85ce0b8410682411b962af2066cdf5019922fe2438ad8819b293c31a85e10b2603343ca8277137a162c0628ce7055a28a417e82e1115a22fc1c44ce786a60ab451440cd8be215ac71e8dcb1a021de44ba88a30f2a339c0664d519aa238644ec8a4f1c0f1e543e5835906b62a8c3ca87791c0e25f449b8dda9c3327646facdf5149d307e13b8307183d37d62b58e191bea2a8a5d0c277174137d6033879504ee1de44ba88a31bea0a3a70cc3590be217cc5518e0780ce09dc3bc8e3d12ea2d4c451828f02fe38626a8cd5113b137ee1a982ad138d35466a88d77949e2a8c3ca87cb06a60d641ad8e3d1c66350e3bc897d126e350a6a8ca4f012a35446bb83810ff535de2b58aa3019b1e540668e069aa30d4c6bb8dfb1aa135de5cb87791aed37ee2f68e33137a37ec5314e338ef22c046f34dfb855a37ea6a8c9351aa20d4c71e8d769aa317b46a88a609bf71f141a985f10be617843ca8dfb145135461a983590be217cc2f08d01105e2b6443481510c8213444dd809b0a6a153451d420f86161e8c10782de9a030d6c1ac8abc899f133c1f9842c99f71294258842c939f0d4c1e04095812a27d24d8c2df05c609fc06848118ab239121e0c3031a41025604a8aa6824316a467d40ad9c6e320a04ac121012a0b344c080ad13a2273c2cc8e4f19060d4c4c689c7172e1de415789da815b29fc09082cd012a26040568e4f14e102b61a98811015a22ac4c98c830b320abc50e40ad878220441a9835906b609dc1848cb91b020a340bf80ad0b32179c64189871322232c4ca89371a02320c4c88937130e2654214cddb0c7620bc0798d50815b13e421482b5015a26c2408c35306b20d6c13b830910221664641898d130e) (ReplayFast.packedGroup 6 0xa341708057107229c42b9889c8adf293c1848795190637742fb856f14c12176059885d122d2476184879504ee18cc72587cb133626645b988af19061e8c10782e101e2121c41388a5061209dc591828d02fe00f44038a6b1bd6360a0d4c1551cc22474184879504ee18cc5518b270ef238f44ba897316e6228c457899519061e8c18284871056256439381a9171f0b7c37f87c8835325d45b98c830f2a0c243d1848711460c14457835b1b1a17ec71381a8923b0554184879515462c9c3bc8e3d12ea25cc5b988a3132a320c3d187cb0f8e0c142438d8d10561d244ac87269167320c424c8b3132505560aa89d889731fb42e7851d0cca197c25c84910f0e10f426e415582aa398442482af154a09dc3198a2705fa24742b085530a8e26ec5278a61180e17dc709491d944e0bf41a987ed0bc21e5413b82cd171e29c448e88a1115a0b842b98890923b1fb43c382fd04ee248c545891d19ff293c6038bfd856a26ea5c7c5bf0cbe1ecc3db810b045e0d025bcccc50a3217345b8c43512570ebc1f148398b76145a301c8390c0521260aa8e611256212455249eb8baa1eda48ec5cf123921263f6879504ee289c1a982fd16e21f2c545899b134222944a5881919720a341c381c7037e27ac2b08553109127ae3c386dd152a30cc71b492b855e05560aa89d8900b359c2ea880482b3184c307803682ab056474081591cf20554730475195ee223a173c73316f1055613b8aa3154a28ec36b877712ea24f445181551a9629841738a8b03160a3c3a885490a7a21265fe89ba8ea309dc0c5828f00ae0e9c4238a4e874f173c28b42e79a96298451d86d70eee25d44518d8112e626545a987950c6634045f88a9b14e217ec2fe82e70a9214f44dd8a4f183e0e9c49542e78bc238420aacaa314761b5c3bb897d10b625cc4ca897b11d225d445183810f2a09dc31987cb0f8e0d6c1ac82e7055a26ec60f8b8f105e20cc434884f02aa27aa173c7951d0505667308159154a1d445518795144e0d4c42487cb133626844528cfe82b339e4730815905cd22562df8ce4900b359c6eb833919b1099e2e787b682b317843ca8aa3154a352c530854502b2099c4ba87770da6245454542678702106413b893d114636046c48a4f1cf62a2c0c586d3051e1ddc0338d4f00c225ec4b98805102a207c44a801303a6073c11b82669cf71514708c159122936262e78e7f1cb632ac54583bb18de2a526a5c79504ee0b3473d8d4a85cf39e41738e609a8f007c47d4d01966a0cec48a42e78f2a2a8c55282e710361f2a173c2e7055a26ea173cb6111461e5449e8b531d0a2984173881b0f8d0b9e60f8d8106b60e0413b8d471a0236341738a4f00ce0a3c0bf8e0d1c223322173ce7f1b120b9c5454d478e9a351a743c66f15353a163ca82771d070b344b38e7b89ca13b45278dcf14e139e67308e7b1cf23a067418e80925720a455e892b0c06139c56c83c50b3a140a741c79504ee2a8c5138a3b06a60bf436b877712ea25cc45188af132a306c14682e105be2e4c3e4817f024a00f4077824110522af440188651b7a0342740c7951546289c51d86d7109139ee7308e7b1cf21d443fb4e7f8a8a2f4e2e78e448ea31e5413b86331546289c1a982fd17a639fc3bb897512e625fc45188af132a206414682e105be2e4c3e4838901e6049412087509cff2a8c51383531cfd2f4e5518a2705fa2c9c54582771d021ddc4ba88a3051a301c02b8a4f0aa22f4a740caa31cff1de44ba897f114633fe40c8cfe9cfb15442dd8e44958315145604e7b8f2a39ec3e5899b134222945cb8819154a1fc4551877719ff33fc5134e7b86a6289c73cc7f1154939de2d7830d0f49074611d824503a1312e2c98c4a9ceb053c1c54e7383461aa2738c5131cdf0ec424583e29cc339844fa4e6d9aee146a735c3531a411b6636c8c829cd3155c7284e67829e01b2732c3ef1c9d398e0a680fb0c75398604a8aa69cbf0f7472d4e5d80ae146a72dc53f0a25396633386f69caf150c28b4da78b8a145a416c12710591d463a88152812b025453f456f84ee164c2b78cc505c2015c6d34e55914a0a325d9cbb31905386670c89ba9ca72ecc1464bfd80ce293a066c5a9149d02565fe879f012a03343fc4ca78e9a0fd46538bbe9ca30f7428c4e4f89de1492726c5991905391e5e588e2819b0abc0664e418cce2a2a71bc669153537ce36e8a8a987f1c8c3928ad897fb2764066809517fa30fc5524cfb89ca149261fc7ef19f61e5413b8a4f14e230fc2738d5299f715ac67d8e37133626644d088af103237ca717c2fb05c137ce452879504ee293c513835305fa37b41468cb905c200f40bf8df31c5d38de3ca8a2713760d4c3e58bad0bc238666a68a609b7f1eac2c44cfb949e289c1a98ba097fb2ff455284f9019a02543f78dbf19f6266c4cc89a1114a2064457879504ee29c4513835305fa0e241468cb905c2053401e817f00da20fc6de87fe99f7025467d80cc987f1e545388c3f144d37d61a987ca9b7f025406687ef19f6268440c8d93144d36b625b84de99f737d43ca8dbf0f952ff65528dad012a03343f78bfd0ad613e43ca8e1919f6289a719cb7d0b1d38662e287cb175a1784726858b0a2e0ad46bb4bfd812a03343f78a270b8a15ac27c879519f62ff43e58e07818a17842c54dad812a36b40664df586a6))) (q (ReplayFast.packedGroup 6 0x1dd458186869f67050c1c44fb181be0bda7d7c7190d0934364518b7306360a4c5b28d0c9f5b15d437e87c69f5701cc2b34fa99a8e134a7d3c94d133a30e27d2c5e11f47139464d4fa187660f9a7cfc0df0b1d30162d483c918061a0c3b58c049f3b015c05a4f9b87660f8a7ccc93d121d3e5e1d98f629aa713b46a98f1a8503202c1404f9589a618fa7c9c5ed18b13e4603e85169f1f1134745844e9f1b0cb4178432b86520cac0134f8b8bda1f1c29284b107fd3a965908bcb1f121494295874d09de13c47524f8996421a9a15fc2bf058200627c3c01908913e1630e80db0b153e0e2a085129f03126c089802690cf13cc4334acd8f26179c3ba897512e625f464e8c9111a2265449b83cb07922e3c3e58ddb0c6e048c1238acc9eff0cbc3da4d798afe15d409180f11af13df643280ce9ef72b2c19f87b698631c8c6184f798c4a3dde1b787da9eeb1f947b9c75f06da1f627b8c7c91726047411d8abc9edf007c4ad87268c9b19342c5490380d23db44818c489edb05342d5863a9ed7043c0404f698fb625e41504f67887e0f827b2c3c91001393e1d18e4e9c1f019c0a78f491e7a02d4707881f00293a867508c489ec712641f14f618f2617dc3e34f5f8ab202027aec10501c13d6e11081fe9eb30a6415f819c9eaf0a940ce4f558c020d5c3e64f538bda18da7a8c7e30f652b3e1e583c3159d20ee59883f908be20ea7a6cf4f1e9a3d447a94f4d8d0a246c7a64f539b762af40e6821515b13d460d28e010d5120163f888049e9f06247a6c18115a13d2e272850703163d241e1828f052609ec7618685100e086c4134f49830a09e41474f478aba12825e8cbd10a0d2d6e0338b5a97672ecc5914f458eae1f627a1c13301492d6e1e48b5b108d3d063f68f3f8aba1e1a79ec30f031a0a4a79dc3f71e7313b42f185249e6f021c1504f3585fa09dc48c4f338bfa1f2a798c0a305413cbe18d806305253cb62ff8bbe9be30dac6f84f2589da3c92795c74319453ca61b887de9e4f0fac6684f258bee149a791c14f015d3c8625284d49e3f16a478f4d618b26358278fcee70ede304a78ec35715b53c6e3c985f70f953c6627685e30a4d3c5e2d48c4e9e2b1d6430f87de823b047408f87ca9e270a8415680a49e23056c3314cf18d520bc467889489e1f095c0dd4f0d8f1e1e8a785c78b0f4908de12182369e1305b40b3828a846f08dc1c343bd877a2b42783c32d05313c163c589669e07167c3c687a49e03139c2cf85049adf0c3c6b74eff86ee0bc277ec30f05163bee1088386809b01840264ef9862205344094ef78a86146277ac5a91d713bce0fd82f89de312bc3534eef83f60ddc17c4eed86260e1a775c20105ed37561888dd4972b2e541c443f38bfe0fcc2924ee98f962e4c3014ee78626019c2d4828d115222945ae898d0a0a1dac6044ee590b6231a484c067121230526b0cd610d05382e0338e0a908f062c4234ee39ca61e8a770c5930f493b7e3a4882e9dbb00f40674edb849e080276cc7790ee33154294467f913e1dc44b38b5d115625d4283828f0cfe1dea76bc5c50a3522d618f880d116912b6256845b874a116a76ac7e90fb138c62f78e30863b203445a831c9da714ec29f84129da30c9c1784ecf86420bc2766c24d04e137b61a88dec9d971e541ad8d029d93139c2824ec78fc61f5a762cec3071203dc0798c489d8703f407c8c489d83153429a426d84da096a75fc60b0fb53af63f887b69d770634187828a991f1e546474eb78da63ada75cc78918113ade0c58c449d6b04f409b82f49d67053c409c3891026230a705c18b1c160a3a758c3f700221b0c03384e5114e228445488e917962d7442d842d181e14145f584cb0bc2164c0a08eaf8cc21dfc32e4ead8b622b426d6c44b1b5a113a755c14f182a3aa6481863a9d4f0d943f487da9d4b1aac0458dba9d4717843ed4ea19c5206340c28e9f80d23a761e58e9b87862b42326c4bf0b1d058e0b1815b0c9a04bc3ed4e998a7a145a74bc18d0d093a5659486aa9d270fe41fd8abe9d230cf419f80269d1f0cbc1988cdb004e12643d94e8d998217143db87b3065e0cc424c80269b4b139c6d24e8b875e105a744c10705ed3a1611282f69d070bcc11182f89d0304b432e423d847a05ac0f54e7f85e60bdc1288d0a9cf7062c49f86848973173c3d987b7045e12e401384950cb619941cd81318262056a25cc10b021e12e273cc37505e11d463a886829c9709e444e4acf830a2b3a721c3190e4a1e8a71ec27912cd389e56c8dea9c270a345ab85049c23188c3ae87de9be31fac5c84deb895e04ac55e4ddd80b609ec1464b858a2e14640898b849b131b4c3bb4d6787b2396a6a7c5fb177d352e29b84c317812d465a88de49a0317ec3e34b8f89ce15e259ec04f010105560aa89d892af019c6b5491d96020a32105c169041607b22b7c4e50a4e06a662a877882ab0554730856f035122b60788d828adf2474725856f0aa622b4527456f8ade22b6184879504ee255c4c68987114a22b44ca8b23051a0b7c17087c9172605fc0308125048237c4419495786121e5413b8c830f4616c42d98b3d10562b644ac8b8f0e4e255c45088ad132a0b7c17087c9172604941208abc971f1e5413b8b8f114a37ac14680611c852e3e3ca88b113362e3a2b7ca4f06121e5413b86330ade26344c388a5115a) (q (ReplayFast.packedGroup 6 0x1afe42187df0d7e41da88bd0650fb5445604d85490a722e443eb837d1631217e42f80cea2272cec3db833b05cd444612782a0a0d314fc834510f91360992886c1af0541442e1be8036a21314644b48080a20f192c3228512a20b1b9485451038c2a3b1a880c8430c4a440204ec37d013a0a82854c75d2151437605190dca203210c3118036a1ff41dc8704f3186fa3cc287ec313071143ee20790f986e20dcc01b50f7829e2a1287ac6650c1e1372879cd2d074143c659c90ef81424382876c7730df143ae263813d162138860a48e209087028429d436986d2210a874c62501461afc29d5055a0aa0bc2873c1b921cb02c429d408f8076023a861c7fd0fb537fe2c98dfe87830c0c1e090c31181438e01383df0a25438633990df8ce2003a86ec75d0ebe00da86dc7fd0fad436669c853aa1af0dd43ef50d589ca317276fc74b1dbd1dc627287710ee9434e2cf857ca1a300d4019802701c611ac139873704612b862738595199122fe2c5858901ae2b8210ac3130f12230c4c6899b1dda0e246928c09042a3dc407b88bea19f0ad41598018a19b15042994d0f865e343a7dbc5cf1f6d04c633281310cb528163cc87971409432e1738699021e1472864c7b50f66175c74850c786f641ca649c743192630ca862c7ef05b1430e5b98964974f2e9c3e550c18b9e3d4285fc75f0fb142f61b88036864b0c941918026a1772b943dc50b98f6e1ecc19882e6a16f115456d50b5865e336a589cc2d0e322c4a7dcc21b1f713bee10b8efaa167038c0138135065e42c60fa82f0968b1f643ed8253098e00da4b2c56b12ca2d127ffc0731ffd42be85789d30d9a2a1a857c6c50da62752856c21b063942ae362818d0d0a086c14550a9880e1b02853c6c50d0542962e385c3004d428e5b686110a7a028405187df0a66131401b908504a60be408280e2a1433a443da909f845a0a6284ec621006d35be4018ad904f235ba84dc7d92133406c15050978932126c28d50958cbe198c24984dca127044c1a350918b5232ca2b1c6e1089211142b18018a11f0d343ef508d8fb21f5c5d5813d20c5422e26090898b222d1c2c49087820e40fa842c37705e2094c3ef4d13827a344a5b5c54716d5420e28b851b0aa20f8a840c5cd0ba2009a83cc5c30b1d29de83c8aad0f1a29da83cc7890f2629d27abcaa50f122a9a4e1cb2920f21cb43d88acb0e62041c08889c305ee0a640fe8f56a0ff1e4c538507d94b6178c5d150798f6a0cb44e1cb2920f2270a83dd07b0e292136046806b1082213283dc67704a207fa4e1c9c3141d41e62e485cb1ef73a446eb4b299ef61eca295cb290a5541de05082a0a0eb002c05250738ebe1f7a566c6c50b2a139c566503f826640fa838c10902b541ae09e906aa0df167c658506d8da20f24213506b826a162a834c4050a65419e3a189f2a0cb0df4831c37b006d3b762be8575024a3b72830c1e30461417e4c68905189d417609c8054a0b716a42f68aeb09ca1e244cd8999133e24144888b73126e313c624852519621e947a983cb01f20fec3928fa883bb077400c505989ba196a82bc0db036e003a82ac1e30e05414e2a3853297930f245e4505184560bc20b7c16f03d9413e3048036a09b3f1c825cbcf1be92f263638bc8980713946015049891a11c2823c5e30c6d4116504818b1389410e2c88589020e0382820c0210bbd40fe02980e0a03b1f6c80e87d6a07b1b1c51d503b9e3e26ea81cc6a714d31b244ec41218242291c2cf8a68980b29fc5278c05147540de81a85910b12041c24985dea06b12d424484dea0670d142c88589020e125c2ef4ea9829e3aa46094f2380ce3c8a818c10f069540be15982f902ee06ea816c37b204d40ae31190298eb21f5a813c75b0fb1409612c8764a0472e0449150218896113424883e6a03f2064690501d82722c6280dc257006d40660518534a02f3b9c4d74e97818a0be2602c6c7180905563de8154812b0a0c04a47638e3a3a5a3b0c761006a1d8a4a9c4ed12a505561418154841f1e3c10740958f7a02526fac7951be939de3c78e7688f31e6c23c491b8d92246a6aec3a91ab9084e3c782129a9f1e4c6a750158a7a0e9a7f3c4bd1fcd3e5e3498f969eb705cc7ad5013889612dc2274f4380a63d0a808c3270f6d403e1dd86a0a01b015c5f54c25828e3092805c7ef0f65402665e8588a00f0024040500580160382771c78f06123b8a801c5f1177d084e18487a2839b085c10981cca00305cc0ce4fff8ab2145a45dc07d053109961c4838d047209920b3c1670d0921d643a81a686bb22ec1ae4ffd8e9e348c12186a89ff7121445a4ff982fa31127fbc93d0d053fd600580809fe731f43e44ff18b5232c27f7c3cb19213fb610a821b07193fae24384810c813fa6109826487db17c41f64013903e004a0b8c17103393f9e1da84129fcb03dc1c44fe389da17dc6074fe1801203827efc7cb1fbb049c2934fdb89ca32427ecc3171faf16cc3d24fd58b620f142814fd38c2219727e8cf71071124be407892f0c093f3e03382929f9b0f3c403803f0a0d3f2e04586010a4d38ae2598e2a97132f2c4ca8b889f93064c14c4bb197623c027e3c78f06061e8a7e2c46d0b113f0e3bc8b8b8f2a0d4c5c54fc190d2054a7dfc1450c753ef61db84129f770edc20b4fb9842a0e1a7dbc7e30f6d075e0eb82a09f6b) (ReplayFast.packedGroup 6 0x1ee48b282fb233628445558a2913ee37d413b8e551335466e553877712ea25cc45189950f961db43ca828d13c1076e03c824b04a20d9c82281db059543461a290d1231e00dc2c484c71f424666012907aa31f096469d907a98cb3194795518b806e12fc7cf518795f20e642c4515d866631d28adc3b1154d43b65088aab02aa27da822c07900ee0d0c1188026a013464c29b4da18606289a1f4c27705fa0b821d8c9f502aa283a12ac68f04aa25b489780df231d0e661d8800e84ab0fa4835834d0d8609543dc912f0f660bec8bc81050722369c070843f0efe002c73783e30b12334c2f087d30c96465c1bf80350c5e150c15283990f96266c4d08b9710321df45148a811a4226f21ccd0ed155509561f4896d1b4209541cc85e11a560d341dd86c3055e456a54bd04513c10e6654b900920d6457465e84b5073114b629e852c952f0d9c695906b069a0eec361918723320abc8c58a96a33314b421f85410ddd461e2c48e6f0dca0a8c8bb515da3361632833d06713e1456e8ad87cb133624fc5cb915ca01310fc73785888a5b14d429980370142102c00742559b420fa4835896d069a0dfc12c82552012178429691870aa646628c3cd2b230e2a928d1c517234301e4007518787761b0c8c3912f22f220e4152843f0df114b601a862f0a5a4674377919f85661bca8cec43507a22cac8c9c0a1001d14b62f08d2b07761b0c8c985e11a560eec3618aa5233210fc2969129054a461a8cdd1790a2d466628b9179225d402601a9008a303014c0525063953e1d0c54c4da1a25e04d46d0861f20c536861f4912f026a45e42c4848b076246021f4c34507d245f46d05195833e08c28c8c58f2017037c0074da19b4225b480583b307ca1b8433c500ba32a2ee41a290d1069a0eec3618589232200da6d0c37107d30d1486883e9233246541bf85890bc2402c8cb8da0a32b0d148689194a3330d14868834d07761b0c695919906fe00dc2c482af232146661a29195958e00da8c8c5e10c12456c3e5899b13322e5c5b9877514a22a3454e8aa921222a021c7c38f0cc90fa61a2858f232200c41f491950dc2317c7ae87b8a32b0d148c88589232a465c2f08da1869a1b0c6d05197a32e1e543c88a0ca32f28543cc8aa09b43368455351958fa61eca8c8c96d06ce46428bcc05122f146461a2858906f600c42f08035069a0eec36191911a56464e55282a9230d464669583450b1e0fa421f85890bc246241a683bb0d861fdc55291910c5e1994080815b054e461a8c8c43f068a163c719853700a6463e1d9800e9a5734ac5098799153d46364c287a2a317456c5ed917a92c7265c55643e987ca0fa40058962a31310f424883e8868f008c01283469c6710d41d783e492db38cc4b6906b2179461e4c28aa70f96266c4cc893f16e61a0c3d18a21062627ba719c96d20d600dc3368e32a30b14b420851838f46282418489ee9c6719dc0188e33001a002489780e122f2008c8c0d17307c538ce3368e32a28f0de401b4e339c6625b41a29147027a42f28bfc985154945f63dc82eb0b1d451e2c680dd21792ee68a38bb89c670034004868f07ce0d140118e330b1145ee8a887ca97732ee455651759f6a2a2a54bca971555434609e81350b1925b6868896d22ea10fc01980090c9a145c8bcc10301c145d63369174a2ef3984507517580664344006800907c6008c070864ca2e710fc28b517184ee2f1a4b6c66d12d90e6632d83990cb92f465e887749743293c5078a2713ea29fc5d089baa2df293c8b6c4e514c145ae52789f522d32e0c4dd516786d6436a8b2cb5f0f71458e50184e5140145068a08a4892db43440198345001200341f3802312d945865448a5b150e28d41fb8c3aa2bf1a1c4c589f30316275a8aec775153a2a344c58aa897731e243c88a9e952f2a745468a9715523cac5dc898aa2b72aac55687751606265a8acca890e862a1a5fac97312fe265440c87cb0f222fd28abc299054e020a8aacaad14ca17b4541515394f617b452e5151954e29842f68a7ea29f298464ccaa7152a2a6c6d18743193145262928da39b462a52649c7911925451e3c4878b154143463368375001a19348a484610b0e12d41f1843f228e196c32e839921a1451e1ba864d05d6452425e8587001a11841f1843f0a6611ac3dc834d07761b0c5528985154e298453f85ed228d45365528985229727645458aa31d6e27d28a4c64d05d61ee41ba83bb0cee1624552834d0bc21b0c4c29147954e2a2c7ab87cb17721a0a8a2c7b90f660c9c3fd51438b5229fa8a0c5a914f144fe3c58a9aa1a31184004858b05de0bac06b87b90fee1b9c376817521a144f61988026913f04e409982f8884f0fdc272842711d6227a1a4c023004a0d224f5c18b039d251e36289470d5124563f889eb122944ee33385370a6a44e62618fbc828b051431d8129016544de0d291358e8e1aa2899c491092e1992898c3a1055a0572897c64d197a163a6b5c51b00ae35aa896c5c51c3e1ecc39682e7020a043c326858f197a146a895c27f11211d5e3ab87dea2531b0433386f89aeb03246ba5127868a1122892cd391955448e04982caa2430df430b87dea23f04dc17c8d130446080235fc6bf211b188c84687d31a6e44760dc90fea23700dc1bd909aa11b423488cc6bf0ebe34e235fd0e110861afc1bd837d0161))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc33b800f247a0f6428b920900ee1c44389802704d248e291ec3452302163a915c66f04d9481e8ce8eeb0b120e3c1a2519d82be48ac903919d0276075a91aca27238737d4507519d84da19bc377843f086a481c91a923b0d8646744c1862f006a11ac38a86771eb607fc11191c30a2248228e1caa3154a145c14c859323854676136866f0dde481c91a866f087e10d491d8677233948ee5f983e7068a008c012858f05a640fc5be80090a6e260c31792378e2a00d40ff523584da48ac33786ef02be10fc9038435087a34648f492350c4248dc8528581006e34ee3ad8d3aa46f09b4915866f0dde10fc21a843d1a3247a4903862102be48d41ec8517246e009c0af80370eb607ce13481f3247306bc12d523780ee2b4a91ac62117e60d14910858ea40f09b4915866f0dde40cc21f86c3240e164c15291d2a40f481c28b52338f4a48c63c78a0ea45f00dc916c0db001d48ae136866f0de1486e8bf921aa443460401b521d941a084c4f95183a2fe34ac3ba8975127a2dcc5528683230546060d782a1056246028dfc7df244e1622136cd2b02be1b0c8df922104da44bc914843f07c61bbc8fbc02323ed377e303853284db09b436183e707ca4624011843f1bbe0aac3fb82b10261377e5278aa51a56450c8da426d9a561b0c9108d2b2456377c90e860b087e2bc41f186ef0ebe06c401287d90ce61ff4101826ca45745fc1dd86c317e60d142c4860b24372a8c8da877512ea24f45528683228146fe0af86f9087e486c8df92299bbe44bc8fd8516a44f130465e5225a2a23252911c223053147de81f91f6a443164c8da521f9a5646d290ecddf225e145c3109178a4371bc45f983e7068a008c2c4858f16fa014c8fb521986120b9290bc537242b013c007521381b62b4a891c2a12246003a908c027241f01dc007520d8a6e482e0508ad2a41316248fd858ea40f162c902c05115a5480e8bc8298a4030d1401b87150b1e093c8ffd03f054147f68978da723f704dc8bc51f987f214928fbc6b505412a860dc82a092c72a445508aad12c62ae465951f5887e10f432d51f38b12377c1a251ed8a7a2e6a8f3ca0906a628828e5ce6f07c6125c2c451a9a07e075a8b5ca1306a628aa868ca0d06a628927c9c5c517e53bae2dd8bf29bbf16241c780331979320e10186b504b531468e087a51966333a555ca9514761da65ce8a6086ff2a543a18a9a82bf0ecc0af41db8c1213220afc68f1556076c24b815f06fe2dc41f383e3214a10f40fb8c510cee1da45e1c46b21f11da638a82590ed2131c5e1800e98a30ddc1bc8d19006d2aae34781db092e057c641837f0b260eec3618b7107ce0f8c2dd85c50dc20dd45dc917f069a346c4cc83711bbe45ec8688aac8497094412582308b8f45ac530444186e23baa0afc3b30d1e076c8f391a9092e1444641837f0d862dc41f1844106be17142dd85c70b260d341b983711bbe057c8f68c5115562a8c3ba8973132a45ec53f878914ca28ac7c989be95572a145558a2d155a27ec8e589c0a35f04f48d751f1977246d28f7c677238d377e1b98ddf0a6547b685291eb86560954110819120160bda68cc61f0eb234627fbd17f154a1ddc3c589751fee2a228f4c61b0a65479e0ed91e58d1e2fca8f1c1f5001d46a61ba837e9ecf2a8c8b791a886ff1a3c1bf4c838a163d9a424c78f239221246414b7796ee1dd28f0c759221545ce005846d22e52fc63f78bf0a3bf27ec8eecc071381476e2e08026a3b3294c2728a64a3af320c4fa51d58222044c14c51d3a38a2a8a8e7ca0122c632421c9c393072a198a8e6ca0114aa05544f351c5954a470e3ba897516e646b64fa8c83141d46ae3f28bf0a3533244527437f876646b40ed837f235619dc2888583239e003a8c7c13d15dd0dfe8d681db092e2dc48d2843d235214441e891c5239a470c8c78259055e0dfa8c7cd190cee463c1b4837ea387470c12c837f0cde474615586f0a38719dc8e1918fa31e003c2c291cf853a01528e6c677027204d48e351c583b646b48d2843d092e2dc48e2484990920b7a8e5c3131d654726184830313c5471e02a800ea38b0df41bd8add2387346401b51c19412220451051bf9a56164c36191b4a34b125c73791a507c546f681f8590a35b076c8d685c50b260eec3618aa522fe34ac3d091bb931a24fc8dcc683151546de62f80e0a36b2a8c8d9cbdd1a3745fc68d51b18982317c8b951af806604d465e8590a35b076c8d5c4971f4132de2728cb6a3530d145f991a5801645ce4b68590a1a31e844c68987127e26544b1868322b21f2268dcb730f422a924b6c107026a03820edc68f03b50956195829883b7434483581db22e646948c5825512da469c7378d1aa34b0dc40ed517383b609544b690eb9f8a2be400750d183b609541a285891a3743ac68d47698dc21da268dc71505de163a0edc68f03b52cae68d803683b7076c12a90d120d60e3c8d2800b006e1934263917922e62caa8d2c96d04aa434483591a5234f0f4400751a59cde163c070919b80463e6a8cccac9006d2cae737919907c50e3e2c4858b1cde45e48b941db92da0954868906b006a0944125918f076639bc233800f087e10d421e8fff0a2e45e403c804f00ee162c59580270bc20dec31781db0dda067c118838f02621fb4822438f8fe60e3a0edc51700f2015c1a686c303b6) (q (ReplayFast.packedGroup 6 0x266c55c8aa68d6313946074435836a096a136c15d04da057c5f9843515f216248c3868f23960d1421f851713123daa21ac4350d62265a719ca9b0f222a9a4cbc15d17e6265c6e8858f01ae3e7c21a826d02be38cc339868f02f242c41f38025055e0d2a858d0b1087e145c9288f6aa1630f8c3798025058a0d2a5f9c99702ba057c5f99187216249ba5f9ce3302f60bc24cbc15d132e057433b919102be32840ae4435886a05740af8bf31fef19dc8c88ca18b0e32825f9c43502ba265e57c8ad2835706ac12d498982f2494221ac15d02be2fcc3479189086a26246e8858f01ae1bbc36182d3132e1bc49039144932f17841dd8bb9154a265c8c682fb05e207d40fc8027006e0f64304921a932f26344c3893f132a265c55cc37f0f8d262693781f505e20bec1978aa307761b0c4c4443582ba480406e868f17e6057c37886ef087e10d48f491bf0c3e4882554ca9d15522ae45464989a2fe2a943bb8ff7131149be2c4858b0916035c01351e38f2232528c4c15d230e38ce6e8919099df0cbc3dc4bf38cde057489780df24e11bd61898a268d3b009c19190b0858307f417c426d82ba057c13682c1092e14448528399865633bc12a42c18552057413682c1087e143c1cc8e6f1f3e49c415286f487331a741ef8254858309b428b807f02be05741cc866700f20b0415286f8873309b428b807900fe05740af83990dde0b061ec82c087330f7c160c32b004e478c178426d82ba057c136849717e60f8419582f301be0e62136c15d02be09b47cf8bbd07761b0c34783e707ca46247198023004a49bc37686e124e6003c33b82c105f645fc545868315ee263c93b8aa485830bc40b982c0a4ef30b43d4927594fe16a452652739f3e2ef475f9237001e19dc5dc876103b600dc0fc82f105f60c84553827506fe2a5412d81a10d522a944a48b73231949be937815d02be09b47cf92718ce6003a55cc98b157230b290dcbb9243549be347926b854a1bc291bc0dd0c1a163283ccf9f15a53e4e06e80369dd7182c2c443998d3a0f6c195825505e20bcc8f18aae84db122c1a2832b0d3a0bc4179825501be2abc0fa839882bb09b4347815d1f261ac63c087b282bb1a3c13686b102ba1b8473783e3092e1e14934462b806a18aa0aeceeb04da1ac4347815d20f239bc1f18023004a125c9348541130716242c782d313062df43178009246e317a934d2090a2d41e613686ed02ba3bac8bb82a904d93bae13686b10aa620e43478eeb20f2499e7379208a0f3057413686ed22b609b43588553107201e43478eeb15a63b32358c6b104da1a3c1f286ed20f11ac6136868f07ca1bb41f38025068a2fcc15d83470d6205d40ce51e59b46298283cc15d22b53b36904912f197a3ac60199178996f3ac41848c068d63482414c415d84da057c65b815d0dba1b8473783e307ca125c90485170d623b3265bc26d0fc233048f287b282bb057c136815d0d1e41e41578cb6a0f339bc1f191cb0046125c83c86210c3e48245be80370a2e317c3ad8ecd8efe1f6265bc26d0d1e1bb415483bb141e2a545a8ca8b13b2289c4fa818b16a2248a1a4c677234105760af826d1d7e0eec361868f17e60f9c1f283451c66008c012843f0dda47a465b87e905761f6c3ec83490c423b341d082c702b932de933926924d6282454b8a01196e280a935ca4f24d62a3c4ee8a6513f249b60c58cb6a4d71e3c92f898d120a313c5305269868e0094904829902ea3d62933cebf24cb293c8a1d14315490b0614c82c101053afe3f38ebea4c72dcc92c504ba0962202930c9810f4a472450a89e11d7227f2696c2ad1a5a2f8a92fc7a52392278460489fca4bb47a464284c50825496e4ba8b73154a49665078881144d495e6fa8a26a4ab323c4f152538c0e1622928c0b7054127fe4ff8353142d493e2aa8f90a49b1f2c86887432485492e29a92498986104a923c053001d49165098a070b522802921ca0b06a6288a6f4cde914a9490603d8516a47f09ac118523d8c9a00da91dca070bda280a91cc353141d48ae30692130b15486623586090b1148062c5858f0c3e32f28dbc2e505c208fc0f6519d8f1e486262acc551bdd09b6347826c9d03019c5e84c8397a203ec648426d84da3e4c641803305a632f42338e6f0f722d7c21f843d0f6646743fd860d1d02162a8cec26d1f26320c16983451cde10fc6d38033197a119c3dc8e910c4219bc2c586f1056235da48ec91d0eed320e1368f9302be320c8db922b0f660e3c3258839233a4804378522b990646dc1368f9302be0d1433785890b1e1bc4903c6090c0e48828dbcc8304da057c8ce86ef0de210fc21a91b71b4e480633b91f7a42a075a8dbcf9307ce0d1401185892476187c01b875b240146763378c8384da3e4c0af91f31906182465e858f236e0f9c8ce8023004a1bc43d987b90fe20a941a051b7a3fa192c3d9519da3ee0f9a641c26d1f2647cc64186ef087e47f41f38345004646dc2c74c8384da3e4c641919d24521ecc21f87fb05561be28cecc8304da3e4c1f286e50f661ee43fd833722ed320e1368f9323e6057c30f861b197a482464187b91b4e2cec21f856707c61be415e8cd299070f9c1f28037004a1b947ba875f04ea19cc641426da33a3bac136860d2396162c21f843d1d0109b6136919d1dd6057c90386090c0e48ac37786f1006e) (ReplayFast.packedGroup 6 0x1ce454593410fee1ce455186ef0d86293c954929f02824d145308f570eea25ec4a6930f12ea25fc40c8973132a2a945b992f51ffa4c8451389f525de43f29a2c6c30e721bbc95487f70a8a196c9a1c4370a654aa62c98aa30eea25d45b98f5725514d0639c926aa67f269c4d48881137d01b6020806ca67b44bc96c4f918ab23e4299dc823225724e489587fea6730944179533784ee224299ac27712114cce0f882f0a6630c941b083a09b5f24f44518daf12cd4cbe004808299db1e44676532d85122f42995c0c507d14ca617e8386a64f280c13b89e8a64b281c13b89eca64703dc13253218e4a311410b8cf6a63f27846fa89e2a21f1e24189910e894f12c4253906ca21f30241ab8d83005e03dc887531d8d52090c3e44c298a12140c0348c28a6371c941858cf6a0bb4a9482e80368c7b18dc56c84a311f218f298cc0dd1d064aba98bc0df254a2dfc17c93158c3a07ec01b53138f12263410a931186aa4bba623c01f15b223ec623530f8e9a0fec3534c47957a134c623530d89a618da31ecabd09a6051c31e530ba14a22fa97cc32506be4be294dcc3718b225d44b9897d192a16bc2d68b73132a24dc3a6874f26024a6a984c97512f625cc5b992f5129a26549808ffd25fd44f697c8d0f22794c1e74887b89a9320bc6a4863ea60b035c95952f985e60bc406b92f8a6072dcc97a92ee88fb25f449b8975127a053c7f5864108fa429a980c725062a33da97fc7890be217cc55e8ad90b5e0c5c3d252fd8e9e1aa297dc4870d054be60fb8026a5ef1c5c3424fe592fe20644ba8b73062e3f943d252f596e624f439190a7090632c2979cae9117d4bc6233849c9faf0c6c7eb529b803e2b6447d8abd09a6047431f4c6d8aa24a6a4b1c6c3077631b44b1500184424002977cfd91e394bb62d98ec30f494bae1e587230d051486255845a87571d0c3c88777128e25d44bd8973129a265461d8f2b095e0d54095802f106621e446f81a7075605b44b343ab895e14841d552e9825a4b9e080815a86bb30ec2578c330eee25d44b9893d114626543b18c271e5604ac1218e27005e379c1ae52e58a3615646bb52e391b20f32970c18b1f5d4a9e4188b7319664a9c58a52df810e02ca96ec0a10802003a96dca9518662a6a580cb0118354b6603c851aa5af1dd496ac97525a720c43808a9aa4ab49544f052cf8c1a162a964c95513391ce6553873915452ace2ac8ab28e731ce496486c3259e1dd2968c093001d4b3e3348973132a0dfc64782a3144d4b3629d84390a694b2633492c8a59709dc4fa47398e72283a964c7390762283c1bf86c30eee25cc4ca8c8f258f0aac51352c5a55e429473652c392ea2dcc552821313e94ab603f92ac885b203c47d842ca5830c2413b82de885b10ac216847d09a94afe0a48adaa57b16ec92752bb8d32258a95ccaa7256f0dfc3e447398d1a1ce295ac9f51586289a959c32517694abe852858aa31711c47cf517d81ae0d2a83cd18b15f13b6e9498ac68e7319a439c498988ce41e239ccaa715460dfc4c486c30e724514574832f0eea25cc4ca92af25651ce676d89890b7e1ee4198832f004e1ce48be906b08c242f239cc37f0d8609b457c85e10c0e075c0438c950e721e4452f4edb9312057436186f71db64514574832f1c3e1fec1af92b3a51e09b276dc66d0cd60dfc2df87b3177a1ee43f88331065e1df4013897309b6265424e92b10bc2161c3e6834d1db54ac657c826ca55f0d346518a9a86c70d8c1b080369db70be476d91229f270be412d8f92931319a44c48aa6a55b429428d4b4f8b16162406b802708ca003a4c4c6c3169e26245514b4f95460dfc5dc826d254a0d345a74989977217844c452ab96e64aa637a8aa4a54f164c2288588a54b037c57c8e8305e6164485291db022612342ef52a38cd6003a950d0a51ebf146c7af8512a53f1984221865ea3b716f48ed5051a0a2066a94ecfe70a754a6e2dd8512a533144c28d807d0acd4a3600480df15f201e494685c3252f066412a5295908609b2949c469001d4a462348036a51f037c1795041804a4102946c591091a0cac220c44105e547c67f383e78b22037c136c66b10d9057e01b80dd0b2105760ae826d02be4a3485291f112c60f9c2c880df076649c2946c26d092e4a324b1c26d092e258c946c68f1f414a2e2f68a42a5133a448ab52878eca1f7a942c7eb17c54a0e5c8865123d147c62c28e828deb1e9437a89f492c747c41f3896302be1e043ed496392c605761d9815c92c747c41f3826d092e1a3c5b890cd0b7617142c9815f07761b0c9418bb912c6346c4cc915115714a0e33a9282a3e309b42dd85c5214a0f9c24b815f23e21a3c37783d102ba3a0c06f800f03ea0bc419290c2a3e309b42e2859302be1b0c34786ef07a205748f89283a14a19dc8058e82a50327645528a8b141e49fe4fa818b176549f619282f4a4db27645278a8b24da27d2295cb9d07ee14aa93dc7ef17d949e6111825a96130cbc58452779cf626321f3c3b304da057c0ae849724e61a3c1f352738b063a0c852526f83ea0be2136c3b304d9481e90389f8a49b186430e8036a47f131c3b3521b8c12183401b5207947e294c4ee8a8f1c1626fa8c4ca9f144a29f44dc8ccf21a234828c3cf5d240542c692687c697e71e4454d4ae38f720f4c5714997864607c491f498997b2))) (q (ReplayFast.packedGroup 6 0x1b0c68a8aa4a35345fc68ac77512ea19565b98a0f1f8e289a21dc4051a29076e378814103b61f7c2608591158e041c8d441db8fa2459a061c14108d64aa40ed86550e7e2b2406187eb2081030e0a081db25521bbc36187fd09b2346421c843b080a030a32ac49b0b11030e01987fd08d62b242c8859323b6170432a903f22f208bc11680c305324ab20edd2a908d605043ac803500661bbc36187150cee3d6c0ff82231592164401085932082194c81f91790fd6076c3288655259a0a6421d80c3255b1dd44ba8b5316e64cfc8d68a5314ca30544fc52a982821d6456485bb2537459c3ef52758f161e82922c379254a003a915c58b0cc248960968036a40712342c84de7983636046f68de702fe13fa8fac6912406162a8d2c78f258145962c5851b026a45e2879c66d04090ae619082b921e512b649e8b73106212b21c7d1a5071d45063cc9336931709f499d44ad8f1632cc4c58c2d0e323ebc24182fb01fa085c178882303c623b438184ad0e093c367868a34a21f002c2384f0d950e29243588a5a9d6b3a8460d4e0794423f1c5044d978c3604e409a89830b2131466958c51248a450493a87191f8e28648488a1e995b0bf4539c2771ad5260e966929c924f472478648c9871e22de2c591790a3520ee06f8cad1f611ce601092ac82830504553470f90761ffa284c061159d10de2e287b70f660cb47488499091e482428d41418e722a2c0a08aa287572324795435d8ede3752183cacb0b9609be57387b682af1a14567868282832a5436187390de21bbc20c81412682055c1378437037a0c1c1d5835c863f145c18f851286bb1b0c4fa841906ba29cc897843f088735dc28b43ab8d861ce437781412682055c378841904de10dc18389f5037a10641d5835d0fe2154441c8c6d20223b3218fcd77225d0c1e22187390dde1bc40a0934102ae09bc38b8acb13ea1b0c20c84370ef225d44bd8973188a24f44a68995179606144b190a7060e146c72d8d77021e4544530858b0c9a163c727930f0c5e1c3c75a8a0f0f2a355c8bd84f11b2d0c1e38b89bb188a06343bc897511462b2c075879f149e0c1c1e58acf059a2b9c4158ddd0f6e22dc3fd8381063d110e39c86ef02824d041378717159603ac4fa86330f3e1b0c2b5877712ea24f45a989630d0a429c636818d149e0f2c567801f124e38a221bc1bd0b8a2ba4398844313e21de44ba897d16a6228c42d843684df4d0439c86f1037a1bbc361815d04de142454a898313ea29ce1bf841915360d743c88e5b2449260e20c8c6d13ea0d761bf835c8a1309bc39c934102821bbc20c86f10d86171454a844386fe06f44fa835d87560e045278a9b0ef21e444bd8c95129a0d7221bc9b70b26171457485bf1496081c53d806718c23d242848e0d12720f2c40f8823002a052c05a426f82ba050439c86ef04de10dc2218023004a119c88791451305110e36187390dde05049a0815d04de45948fa877512ea25cc45789950f72381c4fa443784de05740a087390dde19d4539916525e210dc221920c860f27d44dd8a7f149e283c3bc80670f2a09dc4ba867f1b5e24745a984e909d606140c68307100e2b3c41385a70a1129ce39c86ef028209bc0ab8a7323eb1fec3d94a738cea181c2a2922b0b164b9c9a1865c84df050457485c90b8a164c0ab93410e721bc43618a7316be09bc3ba897516a627d45278e2913ea26ec527877900ce31844ba876b0ede2d4c4518daf0a1205f45678231183e07dc5074a73828216fc2e293410d861fec5398fd18b922b943da41578e721bc416181569aaf1e546ab41579546055c39c86ef08321bc40de86c3075522fe2ac85128abf1dbc2824157954622fc8fa934102821ce437786c313ea1ddc4ba8973127a22bc4ca896302ae1fec3d98acb15ce043c28d8a7282af157c70387ad15962b9c0ab8a0f0cbe178492b4e07944e0bec8878ae5141e1e541a9827724ae381c17048bfa3ea050445f87fb0f6d29ce51389f51fa20bf450748bfa3ea4d040a0879f0d8615ac54a8a2713ea1ddc4ba8973127a2d4c45188af132a350c07587b90e2e1a14853818d117e283c3ca835305fa09dc647925717260b8453985e1018a2d8c52748bf82ae008407586330ad6035c45f81150c0e015c03d8a61149e0f2c78e8c48a3eb4d040a086c30b8a2ba48fa82fb065e3f4651389f5149e283c3ba879506a609dc4ba897312fe36bc4b38995103206147068fd1265147d60a085bf0ff6172c6eb510f89b64bc21d5c37f152a289c54d8791075632520a0c141154d0d9e1b391809e3b007c493c9270b6d05060a0873923a1050639c8aa30dde05048878a8b152a2a943618789144e29fc8fa89f50eee25d44bd8973172e4c245b992f5129a265410a8bbf260234247fe8f1ca3eb1b0c3ba878908321b0c4ba9309127a4a6c4b18ab31375443e0a0873915462a5454586c3149e2a943c48a2714fe1dd44ba8973261226545df92a882831fdc39c8aa30dde1bc40a091f50bc24bbc54a8a8b09f218cc0de86c30ad62a943c48a2713ea1ddc64a897512fe2e5c3a6874f16e64bd440c82152602443a977c5510b764af441c851300fe10f409851f58b7647d463641418e722a8c36181410bc2181c54a8a8b149e29843ba897512f625cc4a68995261e3d5c954cb730f8e1f2c513874f154a4c849814141952a) (q (ReplayFast.packedGroup 6 0x171467243478fae0d1c3ed44398e6617243d94347a11640920f6c589210e16420f0cfc5245a162a061c0c31545050603485088187030c0a083471d6a07843489341087233942c585890fa2130480d81ed0d3604148ff41ed868e1a449a0814101863ad40f081ed0dee4aec8d491ab0d861df44b9897d10b630d475a92cd010e260e04d91bc8873030c2e48ae9068e1a449a081411d6a078421c8199067a19ac14c8bd922f2164221cc6c303da050406183471d6a078495d8691268246a437b85c90b9647cc8458c4108724a520f6c14101860d1c75a81e125761a449a091a903da33942c585890fa2130491086eb028216247f3898323d202ec2b441ed8282030c1a38eb503c21a448d5867b0b92172c3358bd90b220a940f64bd9898211c20f6c1bd0d86031481f81ed069a075a34dc7b905ce1a6c5ec469181861a440a083471d6a078474d858925761b0c70e906123521a343dc803708c23a448f9c77d186a25ca879c02308e12f66081829890df29f40a789b883db1dd45ec8975141e22c446188a313ea289c13b82fd18360fa49948efb05ba1e640b48235031e07b4443886e8d23030c0a08eb503c247cc5748735235641843eb82730f5e1a4487951f395d21cd40ca87d70fbe1ebc8f94e9b82823a6c8fa8589244a260a8fac1411d36172c8fa86f7259a40fc2c89225a0c20284948886ca3eb1f5c3d787ab15d232140ca91f38496077c87951a98b8a22da75ac5bf0fc633926e4c799153530d65078339986a2a6a0f0c6f1068e030c0a086c303c23ad43f291a919ca1f946e7859315d23d9c19c82b7141e37243ba897516a624f44b98c3513e62a245268a5f1d421a1275ac34703c24d0437886ef1d6a162c2c484c1204a1d94152918123e61b0c72d92cd013647d275ac6f10dde0d1c06186c30b2617149128f67054a1dd44ba88a316a625cc5078c35151227cc5268a251d6a297a912c5c50d864b3404d82a523eb021c8e7c77512fa216c8deca7f149e289c4fa8f231375466675989ba83c349ac1a380c3028207842c58e1d18be3d74070911799d21ee20f0c0c3028207843d587d683c3030c0a081e10fca2fb20f0c14103c241861bd87de83c305040f08ef99c3a00da74dcd97190938761be87de83c3030c2e581e1087700cc005846901c216420f0c6c3068e1bc406185c5141e05043eb87af006605742e58ae90dde317c33c80e102f605d42c88231206a12f412e81e1088e1dd44ba897312fe2d4c45188af103210ea61ac9f522de450221dc7df069a38743cc8c350a9a10ea70ec9f32652289261aca2726520e2c70e89ec868f0d1c33486f0868f19a41a34709820a162a1a3c0c302821bbc1a387e30b7e4a7c76387590eb648942c687091ea10d1e1a38c350e2216226fed2e50a2530d60a083470eb2445c1a380c302821f442e58711237a075a4f0c0a3006d0d1e0618141068e262e3f28dfc8f3b120c97d4347854a0d1a21dc5930fae1f7c3d7834d13150d1e0a080c30dde30d44bf881912ea10ec4b983470d861f5c3ef879d13c22b2483249e1869a22bc4518b530b262ba43d587af040e27844c5c98b1432278c6bd8a1a9317081c74d89ef13da279c4f484e5189e3b146af8d550786262a74dc27718360bf4994817d05be097483049e196a628245038a0113c227f48e791631aaa38a471e8ef91d3510ee0a080c3068e0a943ef837d06f625d437d879f0f7a15ac21d91990fbe0d343eb87ab20ca25d4457876d08d6164438a80c503c60b746ffca2705fa27d23cec67524164b3221dc8a316a624f43b6876b1412282c5038a0113c227f43ce8d552156375440643478b8a162c4648fc52425030e552814108764bbc06193031bfe4a141a35123854e02921a3d3411a5630d4335897516e649649848593098247d41a384709bff10ec06192ef26424c0c0a086c3250a4d043be897516e646b42c985890982409480d866b0cda448a21dc14125de4a140a080c325de4c0c99086f71a5637fc21d87df069a283c3619121186a1a444ba897b16e622bc4a682a724b2164c2c591f5018a461c17d82e105c600e43d1827d15361bfc0f38a9514c2289c4dd86a71026050c749443b88764b349a1cca504d937fe3618a0f0fbe1df41a6897513ea2f1e13b8b73115e46b46ff8bc6a6434c84552533b89821d92990d30326764c849a0c03300621d92990c2a502824bbc94280c326064cec1368a0f1a561b0c5ec9321131a0d3498481d70982329299dcaa502821f5c3ef834d25de05043f593031a561b0c50782a526432f644fa91c9116226343d28dff22e13dde3f58f76a117131484552efa6064bbc0619321204a1d9412b826d266f0a84652c053194a1644246858aa6434c0c97780c30d861dd44ba8aa516e613040198d2b26131a442c8858922f2164c3d282fb053246b2981c66901854bbe94d8140a58310148f451d18b2646b2879c66921e608c28d4d1a90fb525b63ed82592215030e0a080c30fb61f5c12c910b0eb213042c8858918be25b28d4c2591b2e2c64845803681872a940a091d10fd61b0c54a91a90282030c36192c10eea25ec4a6875b0e821b0c35481a10cea00dc04ec09d15a54b060a080c320ca1f7a956c7a51b42283a8e8d1d10ff9310696691e9207e1004620436f86de1f7a954c36d03b70dbc01b40c38282076c3f580c322fe) (ReplayFast.packedGroup 6 0xaa40f487e101860ad4644878706ce241c4854927851a4504450489585fa45044508c0683d30aa464c81e91a8e2c420f4c2af055207a21b3c7d7068e1f6c815875b179107a664c8e39154a07a43c1906683d3225464c836701861e1c2a7856b0cd207a244acc990fae22541a341e9924e27bc0f48a01148e28644d68a4d23920d4c0a783aa9c7332641b3854b0a6a14cc20286692685249e4938a5490eb28ec36789d883d327bc0f48a0710ea26ca0f4c9271a5616a4930898d131e261c4c88993120a25544ca89371032376c85891890be61d0c92a81e913fa3c7c4d341e9932a328c8a0835909d22af44778e0d03d23082493ca2d13f62ab450a8a85124e2702716c66906fd326615782a9141e32644fa8e19954e0acc0aa4c9999321f9c06187871d7e15841be87d723c2409425d84c1120e1984973858c939f0d4c4e74c99954a0aa464c4875a64a472450f89ed10ea2a121b3c3671549351e2a3853520a61f9c80e436786ce38646a383670a8e030c3c34d47855e351c54549cf860609dc4e74e198fce2f1a6a3c2a90566408a672c067137522b652e89f113aa26dc51b84e516b521d61a989ce8fe7083c45682e086cf2f1c8ff8aa50552030c81990370fe60d9c527887514fd1fce16487f290eb21d42a58cb7a19e113a1b3ca7f1516293c1b382c920450d9e2d4836713fa278c50d89a923924cd21b3c9f50b520c4c919898d120a3c7c4d3878f04ee0d9a4f7ca0b149629ec51189f1124e26da43ac875141228844f78927136921d62d48875131a46b243ac5a9120a27d481d8874993329fc9188a4f19324b2c5074c998b52497c4c6916d11392f262a58037026a04e494e8590978f0aa4588c2b322b5273e0338e55042925b66ab899892c701440818082924f09dc7734875942e380c4d44367a4be263444e84e5202e286a096c6cf13a5030e061812d06ce33042e2877f0a2e162c289810302ba2b2c7664367825a030c1b3887512171f846724875818621d43738367162204b43f088492356164c15a88c890eb0d9c061812d0fc23394061812d0fc21f6c1be8cb510ea46c48124909a5de2a52483c5931193283c4fa8dff04ee242244ad1e10fb521d612c8adc8e13002c5ec859086cf030c096836710ea1fb42df8c430f661c24173487581860d9c37388750f0a419a43ac6e70d8619a464c48499c3e10e4748443d9b36364a1b3d225018604b497d86ed149e2a2c4fa83670fda22521b3ca0f154e1e5413b8a3b0792030c09686c314fe10f428f90671c321dfc0338ce50b262d64483890b15ee20643418d9306cd10f65309151071f368c86a43678e2e49ec51342d3a5e24c1a096ca95154a030c09692bb05a60d9c8ff86e7244a19a46958a0f1622030c4fa830904ee1b0c5308a3b071e1dfc28985190b26015c729925e871f1f6c3eb834d0e822f1c4a48b9c85a7030c09686e706ce2c4491286e9071e0ad41698aa4871f2a940618367244a04b43738b1113ea283c8b79265235a1e3c71c4367a44a030c09686e922b50b4e4fa8a0f14c2293c4ec8a3b196e26ea120ce2d173904b61208bc901860d9c91282d30dda04b48bb42d381860d9c74d8241954a2a2c91280c304821bb41b3812d22ee155c50789d913ea47fc0c58a271e6a0b4c5d9412d8b7631b421e8eaf16c604b4464424184822a92169c5930e2e0574289424185a62984545922513ea368c51d8a0f01860d9c37981bd0d8609045ce8949127a2dcc4b191ad0b26162c289851b0ab635da120d1ff061209dc3c786c30e821f5c3ef877f069a0df41c785130a32164c02b925f1092263412088a51296227414886ab09de13c40c2887485a72a94061836705a6283c4c082af124d0b4e2dd926b119239bc1694927954e289c1a98a7f22f60ad44d089bb1032273a3f9c92715150d9e1b380c3244a1b0c8ff8bc90fe61f9c3eb8d470dda417c5098a8f13ba27e4515896d1e6a1d648bf505f9516408e507916f13b227d4513878f1e4309dc8114d47954a1d045078a6122de28ec4fa878f173a09dc7164bc981862c44966854b0a661e0480e4b119622030a3f9c7f3154a2a2c3768927941e2764932927e8fe72a945458a61149e283c3c7905e884f2a9c5278a3b06fe2f221b3c0c325f61bb491286c306ce45fc1578aa5141e249c4c68987127e265421390871521109e3418a4f079228ea1b3d2fb253e030c37692250d864c0c8fa863306ce2a94507898114c22a9c527916f151628ec4fa83c904ee355c3a892e5084e266439284810b66351c79043678fe648b42c5921909ba48ac0188366a6073f142c48fe70cee210c00752fba44a456a977ca61149e2a2c6018a3a980b45fc5528c0515154a7e06182b3253d4b964c08a0f24c226344fa827722de2272956c49b0e7d47d68fa8aa692132984527890913754a7e2c99225250149ae2dd85530a25365e25a848909b93266530916f22a23262588d0670efe1f6c1a387d71b2e40ac58851e18eb64782916c4670b7a162282fca3b24ca0f2482f92ac8d371fa43ed869b0fad489615480c2a3ff1fa45f151f595161ef45308a4f228628ec8a88aea996f09dc65b4c6384ee318a833d0670a693a6e58d8e9b2199421e54491e71e55419e2998e9b9fce07b270eca670e86297a620d06713f530d651c874314811cce39687b28d371d6c3ac81da8d23)))) (q (q (ReplayFast.packedGroup 6 0x293c3b987330b4e0c4c2d487a50eda3b9c5fe45a785222a921e7c1c91336004c1e789fb1a8e19a44f943cf949e07242d3899b131a0ad42e38aad079e27022e3cc391549169e0e4899b0ee61ccc55391511a8e1f3431c8a9a879f16a4773876d181107260e48a2685930fe435341c993ea0b244428a7f0026293c36d86cf056a244448288a510b219ec4dd85c7237a4544033814f182a022472785a7079e02d446981c90ffe09e463346db94fe0ad4488890509ca19ec3b989bb0b8e454460a8c0f1c9e169c36d83cf11ae253a442c9f514fe0ad452784e51222241416482b312962164009867b1376171c8de915113b230540448c0f1c9e39cc2d38d7c859327d415a87730e66004c5278a7f05220b2455244398c420de43ed42c9920a40ea148c7e11c3e055e21c8ae4802727d45458013144d052e0a5863a80272984527815705221dcc3998a9522a20acc4ec818b0d92004c3588f99163d004e53f915112062a9c54a879f0592230c49a899b1a8e2a6c31c917b0f9a1db40098fb91b1e12042438f528d4b053c23f8c4680271b240c584e518e2246449d8943128a0c3c5e58b5d110a22ac2928d5518ce1a9456c801313d518e61a68d0f227a19d4574898885931b24272893f120a22946aa86391e95055e54589f505221dcc39987e105de0c1c38b8a2714fe29845278157126a1f8454a8a9b0592164c3db82fb056627640c58c71128a22ac1498639856a3392164c4e518060acc4ec8c711276250c4a28b2117962d7445591b11c521b244ec84e524da0f2c1e18b31226e35bc55e88f9028e17bc269863882af1f8427289052362229442c893f152a31c44ec8f1f0b261edc17d81570d8e383c164415798e227640ab8ddd05913c7e60a82c9859226ea177cfd10f650a464fa87730e660b34177829115490bbe1778aa49ddf0de45d642ef85de2a2a72acad501be3bba177ca4f0ee60bbc3994e319cf627526acc0310c42057c92242ef94fe289c177898d21222a6c1638d3b960e2eb401b8bf183f62eec56a4bad8062188406e92a50582003c0afc46d02bd0bbe4828f1f17f90b1e30f8f1508d61d64563859120824ab41778714852329fc5538a4f15162a5453085a90f120a4482d8bad1c62049c163893495d740bc150429189ca1e241488bcd20b62eb461c82471171295615082b303750a462f685a909ca1e24604898d130e264448289111c96265449b8e291c160a420a0c14105151fce3c7879515591cce1c78aa28b03160457487ab1a750e6e33a8fbb20410e3e05682c4858f244470b42c5855227d2148c5251c723a4a056c0ad1545083e2df87ed0e65042e06a8114815b2a545078e55015a182c30485e1041e16fc3f687b30f6e042c5f88b5f092a293c1488aeb14c10a462ae839b0cc9042e3f685bf0f661edc11782fb04ee0a0c66983410216293c14884dd0cca1584530838f0f2a29048f791dc85231fb438b855d058a45bc14842c58e2e1e548cb8a2d0e5a2a4479a89df0dda1e1a148c55d149e09dc448893b11420acc15a82770f0e1b9c52a8c7123c2271a107ce55015a2a9430585e1041e293c16382c505210e3e13b838e85231e3c1848277050605546f48b8123bd083e13b86330ad61fcc6ac8a67143629943ca904b06a60bf42d885b31bea266c4cc88a5113a2dcc45784eb09d213f410782df0522209c0b4880694ab301c4da47f384ee286452a8a5305fa1e548258353209a37d4243899916e622bc3f940ad952a0abc05651f5951631c44ec502786da409a6b0c3a116be3e04247858f18be3d72056c0ad141d2bae545903d15d502b672a8a4f0bc202b45308d5989ca2a9c4b69256815b0ad40564aeb951628ec1e486b115d6358448740ad815a293c55287e11ab2387c17d8d590fc209dc14189bb1192301c2c988a10f661cb419c4d59944e1f841598283151627644648d591e69358649e8d60a3df22845e586b0a3c30bf413b8c071246268a056ca0f149e45bc0568a7ea393125426f51bb86a20fa28d8c0690b5614128cec0690a0920963a58824a3131ef48bb517b8f7a45ea1e0c2cd0781039e00480e69aa71e4c6a944b98fda12e2696c5c51a59432e09e90caa30b1b1c5ce50d38cea47ba5fbc4e721a5013613d804c922b1fc448a8bf716bd3d363648f4c9b171d246c551818f124c428b9cbe9237523363cb88cca16748a4289505d81be4172073d0b301cd12e62a984b8979b0fec5e64dfd8b8a37f288fc031230134b68fe8520873f0e7c69650cb8062447a850c02521413ff63628ffc920716ac4814399804a0e62766c5111d991ec63d890ca96271e2c5894b6f8f262dba869c78d21a5411e2ca9046a113186c84450a386ea428a771c2771dc50136275804c9eef185c7bb517184ee46726efc53d1bbd45b68b98fc4a22b1e3c8b850d58c224452843c1b9016114862e2851288ef11dc290505f8986461222dc47708b53e061178f80815b09dc2d4878f0159408e41184ff0ffe17bc8fc501786a2051c4094eaf80d216ac6244e5583d22a8a71cc5ef0e1f051c31d450980c213946aa90ab030a142400f882311ea1c3a705c3550e9e1f326a3c5ed19d93266029826c97930ee433c49ef935a1ee40828340935b123c39d490b8a9614d496e8532920f2a9c5078a2706a62e820f4c1e9178d0d9e54589f5137628ec70589d883d3) (q (ReplayFast.packedGroup 6 0x2fc619687b68ca71c0c54d41578552055a0e4c4650939055e0ab834d002607241b98371056a33c4329801303920ad4678855d0566055c1b88373069a1b9c3348bb9154e006495b899b120a27d401b84d9089e0eec527916914c1194e01b860917860b1e553917f06fe324c552415782ae004c0e482b3058e00c415a801919e22fc45dc8aa706fe194c62f80a48ca72fc48bf80350026157415081a1049e3eec3e686c30ca534ce06f8ad299e315743f685bf0f6e0cc457284db0261194e5528cf115290b1e15982b51a660b1c01b8609254a029432982a09a67486c148465382f206ea0abc0130392157437382b5056600643c38157006a3e3c329864f2561055e0098157058e09b482792a499cb136432e4c439776003a5f3d1db08e2310a0abc5bf02ad04b65f3812d1469310e176858e825b04b45434bcf8f121f2c5e78cf696270a8447ccf4305f122b63c48ff28f0b2be40fc81f1169d0a7e136866b01be0a7c7cf41c98ee607241c746db84d64cc20e4c2af00261b6c30481c90b06476c87c8e828393072436d85e111f22a9c4568bb922fe2a941548784915b23e436d85e1154e0dfc0e480130fda1edc15a832d056621d451d8a61149e3e8c4568a8691f3004c36d86090cea43e47fb4785957226645b988f883930aa400986db0c12055c15a866916262ee42f08aa715722a94513899916e627d46928717039219ac3c2826d1f3e11c4244802302612c4e15480130db6055c3348bb90bc22a9c55c8aa5144e26645b989f51a4a1c5c3c081c980261b6c15986090cda19ac0e4847123210726012819b03921a8214fc4711d060a7a0abc7ed02ae1eda36dc2af0db523e647c8a268db73394009829118862a9c8bf8bb90db60d341548b128db733946218c5f00260a44699800f02f605e417c86db054134ce8bf83b90b12164c4844ce5802632961488bc299271e243e4899916e64ad25e1c6750cee003c06f92a517861642621cc43069a004c9588593052219a45dc82a92572319e95589989887004c1488bada54a09b2589c37f0f9226645b98a27154a23e669289f48db70ad47a142c1823a0e220afc15f01ba4a94160800e82bf00c4019815e858f03741b98e8323b64b3a14fc02306950a463f685bf18860bbc808833115ca125458586610cb648dc2b0815a8027004c14f861b03d20a442a591e90a6a1014200901d0fc240dc163803706ee4a94007866d20660ad415980190f0237e2148c013053e186c0f48ea705210b1e0198aff06f22eb49a0429180260a7c30d81e918ce0a4486b88f90e820acc15486db19260b1c2608a8b13ea16245138d1f15360c4c73c81e31625324e30d83750fb63ef43c191e898cf186c632c7e1180b0dd43ed429180260a7c30d81e90cda0a4430d8375254a4a8a51fca0f061227d24f5c49b0e790a7e157829e91534ce417b46db94a626fc90389f9151e277451f876f16b5153e226844b0922137a14fc29f056a0aa44834307926e22a214fc013060e0a7c36d854b180a004c36d854f060e19ac336800f01be028402a82a913d60444042494f8b2241242c546db860e0a7c5dc87f90ec2004c4a78a7f149e30141598c650bc22a9c8bf837f0db5319629985351216101405190f9006e07e40da82f118ca096a602cc051529253e3c386e7107719ac336919322750a7e183894f0026317c14f854b154e2a542a782b317d2293c63385e10a5e2a6c64981a110760a82633cbe900260dfc54a8c5f1516289c63380870a760fac1db86a7001e25340bc899d05422a6c1a68f2a98cf29fc51d89bb13b2053c00880b310ae24f458f818b058930e696f853a98071a9c54a429f856a253c183876100260acc61c924d06e2300c2988aa70026186400c829f0f9a1e0417791c9088e12647d04c039a6605e415047cd88960ecc810429f86fe004c92683710c3217843798fbd0f0e14dc601829f15361e443e389991062319c3dc832f04ea096c0bd87cc98cf1c5c3d69054987314cc1db800f02f205ec61c840521f23e4c1788c65844e09d261cc5350de6240c3c387af053a0bc260acc651875300e57485830f5e07c417b4bc98f721274572494f929e19b433582a9060e004c2a7854b001e27ac2e485cb15d20f8457282e71c3e3ec43bf82210d4127ae06f8af91f3e1864297847100aa008c04249898b962ba41f082e7032a1a824a7c66d0cd60aa41838013001e037c4a786190c3a00dc06f82b501420dc402a82f3021e02124a7c5330a6a329425e859090eb21d454a430780260c1c3cf86750cee003c98b80df16fe43e2481c5331fce1622183c013060e2a9241dc61921f10c1e1838ad501be240c5bf82f7262a20ea183c30705dd240e3d78ae508ce3e7a47cc54f1a9a026c30c8fbd0a6d235e72987a480270abc0094885869a078c7c647cd85da2f242c746db8f8e26645b98ff115491b3e52784e522910246038809100a918e66ac80368b8f3bbc01b45a78cea003a1eac32b004e035c22041c989160f5424b919080270aa45308a9514fe289c3b98733002607242d38741149e171c55289f50b52435c2f08eab17f9171e52781c90b8e2a9c3a6874f13ea17b42d48eb91d5626344c88905122224dc7148e171c72322a2e3c7730e66004c0e48aa50b4f0a447168aa68393289c0e48a7e879f3a0c10041c993ea004c1e781c9131a) (ReplayFast.packedGroup 6 0x49a401b87831625374e33891ca9a9b39bc12c86730ce21ea67cd85c3232110e615482b3056a096421c8d4d0f062ccc589909d04b22c4c3d44d4d84b219cc0cf85210a26146488485c31aee013c6a6861f0c4200dc6acc37b1541353600582af129e00d410282730e6e411221cc2a9056a09641ba8d590f062ccc21c8d4c9ab31484289910924e64a926a6c03716270dec85f4a69840a4652496c29f20851ea65998443a2161f6a14fd29124e1096612c87e1053e186c6a6854116360284051844320d2242c1599065006e19b433b8c850552094c8bf8d591ba6442473c8aa50b260eec17d8a8b0f52263449f915f14d22a52221c29f0c3643342a08e9b06ea0edc92e429f84b21f843f3829f0aae0acc589892d0c720aa43c090cf088638e470f8ac89c733a2c2a74443a19e09643c082b50fce0a7c58982b3125a0aa433b819f0aae4424221844b001632fa68ec51900e6169a589c5570dce0f7486790131a3924b614f82b30aae09643f082b5055224b41e88b131d9a387c28b4b1386ea19e40bd8179162538c67a182a0925b317c14f85570552442214fc2590fc22a944968669053d24b614f82590fc218e41598783055238c44968e1f24d138c612c87e1055219dc159819f0f060ad431c84432396387c7e2444388860abc12c87e10c720d0c28c8d770b221c4438587130fbe08c41bd82729c3f164c9404919a396142c7e2463986ea395433b8f150c710a7e15482af04b224643f0829f1a560ad43c18a2713ea0c4c1598e1f07763b3428b8593235a2634473887514c228ec6d189bb0852276270fc5130a32164c02b88d71c2f09dc507429f84b21f84157837504da037c9528baf0c3e49cc99e829e9bf314646bec07304d9275e3548a9492330abc12c8a270fc20aa44fa82b3062645fc5458d7d152a30b456189d70eda24626bec875131a39ec4ec4d6f8c3e11ac2c88675201535669a08c5f2086489c8844443a55e42942214d1f98be410a68ec5571bf60f742e18fbb09be111212cc259205a34743ed8f1521393476816837d231e2b743eb4c938c3e2c1a459ce6f1f2e1c5212cc2590c3e1f6c1ba82590c3e1a443eb84c10b12164406285930fb60d341548a0f154a27d4459911484b309643b2909d0fad321e28d920901020ee48794be79f2e057212ccccb056a0962295ce8d0a410bd67b582f484b300c43a08259203614ac3ed861b1ed12d162e284370f6e3a347b5851a960b480428d452b8566317c58287db0c36178484d808710ea2a5451d852b14c12cce30f8ba8960b1b9c5994aef8fda1e1a21dc5910b12041c21d42bf83d20afc310837901ba10e47538ebf0fc20bcc1548c928d6b0de461a42bf83d2004c57782bf06ea19cc582800b01be2f9c5dd82f30c3e2d1401b87e11caa0aa435a4aef83d2004c3f483651d4e42fc5774c4386ee42fa5f3c01303d22e9400480df15f200dc2c8875d08d6118465a8c86974b0ddc8394b05a1be004a15fc1e900261f9c3058ebf17522c120f4c01303d219cc33782bf01ba04f461a4a3783721b0235ac68b1a3e462a177c6670812152c3e685370172006215fc2af002607a415f86b521c20bbc30c90bd20ed0bbe00982bf174a43840f4862b20f2004c33786e10cce438406f867303d218ac1e7834d0b261b8c51b8ae9065e3ec4685878105dd2e96009866f0ce207a430490e101be00dc45480df006e0aa45d283710d162eec7418be6974b1fb42df8ae50ac72c2c7cf42bf802619cc33881e9057e158c261800f006e18bc06f85311152015414a810f056a02122b1c0130cde19cc33881e90ac600d4263800f0d82037c14d83ce857f004c33786730ce207a43038609057e10442b1cc43174a158c3604c43988600dc360800f18fb093c5dd4c43a47e094c62142bf802607a432183e70c1219bc33986710aba1e1c3f6800f006e037c7cf88a91ba211c422782bf0d1530d601883ce8c9f1e2463e87c68c9329848b78524879f0f3c17c46438c92193c3c343e78c8619143c341e9802619bc339867103d20a463b3800e83d30f9c14880130cde199c3398671001e037c9528af90b22164c26084bd186a1b0c37186e1055207a44fa4cf193ea3296527916f16b72a2c4dd89d916b628ea0f4ca8b149e45fc5dc8aa50f42263449f868303d20f240c589c883d3293c5458faf03d110c6218865c8ecf037c3b38af89927347c2c5468b804634721f3c0130d1600d433886730cde003c06f8af90b2212341f38c87a082177c10081131f610f9e34580130ce619c400780df0b2212f42608af9091a19bc01a83e715ca3ec468582ef0f0230d614d86c09787062c4ec4a37a2fe2ee45538aa515161e844c39173132a28ec3e583c9251629fa481c1f505ed1d9e9018c868d1743e41f3456384b21d9a213c7910e024b246514407880e158a1f3c0130ce219cc00780df254a2be47418ae883d31a2c51c4157a54a4382009c01302ae182c0f483751d7d0e3e26083e6858f30d451b4157855e0aa400981570c0e07a41489053071e109c202840117861d8462f800f02f605e4481834d058d240e7c982f105f2089c8be442782ae004c30381e90522414c1f5838f0a8e240c2c98c9322fe2ee44fa82b310ea2a2c55287a1131a109c7184c938026055c3038ca503d10e3e303866d1216181c8f8905282af1dcc1c782af02ad))) (q (ReplayFast.packedGroup 6 0xcd43488d7d053e088c2c4858b0d2e0cd434e8b17916e4d0478f469d86ca2be406b80dd2522003c01b84610d390cd6111858904b22c5c19a8d7da44e4a6a19ac29f044636ac58b82590b12114419a8ab11afa4a6a6d5cb1704b21a5c11185890b16037401b84c125352c5e12c82230b1603142c4829f162e36ac19a8ecd244e122c6d385670fbe0d347cb93071b9e0ac443a4dcf8eea283c4ba88af144e27d46e483e89b5739bc6e74b178446096434b858b0b12035c06e8b491b560bac3dc8f9725323b5c58b85209b570bc45728461006d2d261768b0f0f711a5e1118589006a00c465e869706da2d2464287db04a622dc6c8c39d1cf135f63a08d909693088c2c48035197a096494c858b0a36144c58bc0c11aed2aa689f918c8d231f94348469784b21a5c3fe82230b1200d465e8031116e0ddc3ed4697806a088c2c48cbd0062162c14f82591dae148445b810300a20ddc3c28f8d0102150c1368ab10eea25ec4a68a9521ae1d048f286a6866b2c5c28d4333986e2c0c8534227806e07e458382f08447096414f8aa90446164c85285c30b8a19ac1138aa515461a5c19a866d06660664436cc75001d1a5e1358aa2866b46b44c68b970eea0aac43a426ba4b61de2113c61f0446188420180368447186c12c8aa91f263a2c766912f018a0f7c1eb829f04462a8c310861f10da035401b80270d2e1a4c113836d066a09ac5a48231073a1f643a08d2d952a298451d8da30d962d2a5a4ca0f03c62a5451d8aa513ea1b2c3ba8dab22e1089e3058aa90446096474583d7225e21b4310861f0ffa014c88d422384b22a8c12c861b0c162aa47c98d2d0ace35f41eb886d04b2186c3058aa91f2634b42b38d7d225e0f7c89687cf0fa6188430f829f01aa00dc17380270f72088c113825b03422a545308a3b1b461b2c5a44d7d9afa146a7c9caa91d1637441eb8f9f10d93a2e554851b0c3609643058b178a2635f42b34aa9853e09645588aa9162e164c2e2921e962f2aa4310829f04b23a2c1dd912f1f0a2ac458b4f8598be3d7488b8b7c9d172aa412c829f1562186c30592991d1645fc55187752586283a745caa90c16186c12c8c931b9f4a645518cad941e27d46568a2699271f946e74aa984b20a7c5588aa90b2617148da913f15492aa612c829f19262ac45788e8b07760ecc33c81f905e20bec7c2917f154a2aa43ba8975127a2dcc341918d0f162a227c2c29f19262bc474583b30cf207e417881791f3600947cb912f0c36188430f8e8f16761f3c7c9922104e93a2e12c860b0c36146c28980c10acd378674787b6962f45fc551877512ea24b649e91b8853f19bc333829e9087186c01a840f108624b2582ca8f13f23adc4ee429f853e186c582875d0ebe3a2c2e18037162e04d409c8709129e2da40068de0962f2c5c14f8b050ebe186c3ae80371f0a437429d4f85881a253c7a990569d172c5c14f861b0b1239bc45b8f8521c12c1658b829f160a186c7458671239646a47d04b17853e186c6a64b058c3647b45b18ddf0266103c2068b171ea62c1c642429f8cde199c582829f1f5616ec5b185891cde3fdc45b4fab9f56170c5828ff30eba1d7c01b90210ce22f62810c5911fef036c8704ff39f5617145828fa09d1700cc7454ff18fbe0dec0d98037097a1b027d5c259160a0a7c2c484511cde4a647d591650fbe1d046c88be9053e2c1412c85891cde4a647d591651fa31f6c7d8c2ab0ff93eae2c48e6f0b161a443f291a913de00cc0128fa38ce211c27d0c25925351a6634c815c9f331d7c8398e078fae0db43fe4ccfa2fe34ac5b98831154a46346678b151c0d3da63f186909e3f45943ef4d91a2fe34ac96a8d909ca704d401b4dd3882228da5f3c75f0362394c3604b0595e2187c3388411160a1d7c51b4b0584b21b0c58285930b8a0a7c695866723692c16339860b053e0964338866717ce42cc0078fab0a351ea650983e914550a7e337829e8ecf01e4753440386ee49ca14fc403174a1d9c2dd8b630b122be406e829e8ecf096420186710f52171465d875d0ece49c23d4c40315f249c2201c40317ce188430f803704b219cc3058377217e1ea4338800f01be2c147d585128f5342942e185c50b0607c493e87fc8807100c3338dd30806374433986710cce1ea2201c4031a9b2e9486b83750eba4c6401b4cb7a54e25d2222c6d10da62722201c60b0c42187c12c8403006e1d7c58981b90ffa1b046a685208807100c33982590c16146c2898567087301cc86f440386ca42942e1858324fa07c4578425984b219bc12c84390dc21114201875d21520a6c3ef4403888a10e412c85570dc21e1c3f38cb707a2253c20180db218e00da201c5570dc219cc2014445887209642ab86e10f0e1f8422287e70c3e155c3708667196e3b3428b859305660aa49404cb78aae144c2e184df196d111621c855704b21b843c387e70ce63c7c7b484451f1f1d7486b44458ece100e8d385130b86003c26f840308893da678f82590ce610e42ab86e10f0e1f4c86f80df24e644bc2894f5383da11c44a78023207d3c7e33782589d1b1e040ae8e8d0e6d3bbe0d886c09d5705341c44ea784aa0ca411082f69d37053c4da4e8b8fbe04d473dc671129d394e33884109c3f29fc63489ba9a9b19c482f443984b219bc12c866704b210e47378d4d1ba6187c3108f9b0b86) (q (ReplayFast.packedGroup 6 0x1f543a0861f0a364b644bc82b92412114481a8b7d199e0adc1ea42b98572145220ac259053e1d7c11187cf0faa1d0420a8403083213e42b59273086d105614f82530ebe088c3e784030faa1d0420c825909f215ac20a8bbb086d105612c829f0ebe2ac411187cf080610541dd84a997ba45fc4964415853e1d7c11187cf08061d0420c825909f215ac20a8437956234ec3ba918312ea25ec241894d152a1a9c1d183cd11a623b421b84a908b510de4188b731a5645fc380921d1549105614f825304461f5417ac5130a3615646bb82f48807171421b87b30f6e1054711429f8c42187c01b840304b20a7c2e2891986f61f6415187fc88070a7c2e2861f0b26188412c8037080634ec695917f16261ff415589189a772ac4649cd2b236524663bc897516e61e84582429f8c42187c01b86210c3e088c12c8919053e4b6403c83d9225e03540298027192632fe9838e91213d0a7e11189191f22188430f861b04b225e414f8c9386f60a8c28a429f853e18841118c9307a244bc00786731f09324e1118919086e1f4c7c8829f0c3625e428d9209054206d41dc800e96fb0ed465f4919853e088c12c89191ffe2df41dd8ecd225e145c21f84331926460c51b8ab09927186c12c8c9306f6447c1654b7d84b2002c004861f0a3648240278471091e2df433c8c8706da2a82643c7fd16252df66498cd30f71246614f86210446096448c83bb07a244bc0078b7d1eba33a433987b91562460a48cc61f04460a7c2898559190d0f563788f86864b008c1ec8f5e853f188430f80370c42187c1bb8325053e0cac11382f103e20f5214fc25904460a7c1bb856b07b24b648708ab10eea25d454d8aa5095a2a2a28ac7fd21350c9648c85151a76317c111861f0c420c94113800f07a24c147af4d3b8a2a088c1ec80250046317c950491984b20a7c1bb88b78ffa1f6228ac29f06ee09643ec86710ffa19cc00780df073a22a214fc51506ee088c5de87b915ca0cbc19883d925420a7c76b800917764854888451586ee186c111873719d214547c88f8d170e3d0c888451586ee188430f8223053e10542388ae51f3e089c007441587b2123c6fe858e853f002c1e892a11bfa2c22111cdab053e19a4111429f84460a7c2dd85151f8a2d8c9098515053e16ec45b8415044522de14f82230a2a16ec5648f691a7510ee33b803508d610ec007871500f23d6c91144159f8a472c45b4323826a1f7a14fc51504463e84191829f0cee10546b782230a2a19dc20a8259006e40ac78a83950ff910562e281e11f250a7e14f82590446145419189191f42105401b8d6f8a2a088c12c929b0cee19d468cc00f0e2233be06d8590923317143348fc523964a621b7c6771add0a7e14f832319de0dbc54a86550eea25d45b98aa504460a7c28a90670a8619a448c91d115bb39b42c5436f86de3c7c51d874115b92da652c918514f12b7632a877512f625343b4436f8646105456e85151f420dbc01b44158a2a088c14f8ac908d610ec2e1841509c6346256ec32319de1454111829f04b21ff47d5875915ba3f9c3ed916d0272104c5b44fe794760a7c28a832304463eac54a86550eea25ec4a6897516e62b743a08fe7141e1e3c92f85931f8a162c06d800f0cda2a2c8c28a609fcf0c8c6778aa495bb3e841118add1f570c8c67782590a2a4a6a677c515044617147c9867703c10c8e7d0851504464c2c6778fab06ca0c8c0af8ceb1ade00da7d5c2230a2a4c2c6778fa11f561d642e34fab84b2088c28a930b19de1ff41ba87dc99df17143988cee9f431454111875b1f420964348929a9f43096428a82231caa1d6c01890db1f2717148d48fc50cd2472a28ac2590a2a2a8a6efc7e505b1145678f86550c42187c01b8a3b0bc2186c6ef8f1f06da14545304f1f853e2a526efc259154609646ef860b0446187c31087fd205a00da745ce55006d377e11185c51bbe44b43d987b715960414087858f1cde3b5a6efc29f0bc2186c3e98dde9c9301cc5694ddf94762a5453086cb0a2b1dd44bd894d07ee33840438e490d5509ae72a8af08447088c14f826b0b7616247f38ddf044609ac94285148cab1b2c51d451584b22a8c111826b1ed218cc14f84f90ad6145432a4d7d9afa2a4a32aca9b147634ac5528a950d961dd44ba897b24b619544a6871f0e42289c5308d83173a3f943a0908e8a2b0a7c111826b0a2a16ec2c48e8b0652435c842933a9d17088c1358515257a2d8c7a180d701ba16ec2c4802708c2435c1ba90988a2b0964111826b0b762d8c2c480dd21ae0dd426092272036488415082cb016e155428a426b84d636ae12c8aa2987317142c4858b01ae2d2486b83751f1a489c6bb8ed68d3b0fac2108c38866b1ff4602426b9b560cd42e1826b0b8a1a74695829f214a164c5528e8b0f4226345cb8775054a21d2745d17f03324574136426b8d3a0cd42e2859304d5373e0cc900e9b570cd42e2869d0b26339e5078aa51816475a34ec259053e088c19a90a50d3a17141b292a50646164c5528e7903ea003c3358ab122fe1dd44ba8b7319cd35f652f8a39230a2a2234ec259066a17143fe83750d39339e89f87a08f531dd44ba8b73153649d4552469d84461f6a34bcce70f510cd634b829f044616247f3858b04b20cd429d8053026600dc76d84c12536435c3368e6f23510cd6111858904b2) (ReplayFast.packedGroup 6 0x1e4085863901860784148829f0066036c2c5809100aa142c04f8e39054a006214fc03716561d6421d90a48523088c08083d9035e0754070825902160a7a0f0c2910e7d042e00485c503c2042a12cc1af044604041ec80e104b2187c31081d5006e1d6c0858918852308bc1168c74821701e411185c51bbe4c1c7488fff02c2042c56541af857206bc0ea80e104b20a4494d87590e2233bc01b429184b20ae40d7829101c10ae60d781d5001203842e281e1165609ae3ad906084bb1b4c4ec41af81c2187c3108037044604041ee83bb04b206bc3378ab1154609ac12e41af84b22a8c12c80e1020219bc11183dd15620eec0d7825d95161dd44ba893d0d0e2f0c4fa41af844604041ee825901c2075430f8621006e1d6c3378ab10c3617147ff837b1bbe48840d7858f0e261c2c12d87b904ba0bec3ba897f103226ec53f8aed144d0756070810104460f44569410181c2088c12c810103aa42942e185c50cde0ae455982f5001601e428c853f064619a41c882a5072e1d6421d439789be105c1ea43919f02427a191ce5506de417217acad501c10ae6070866903aa038415c82590cde17142c98ab123a50ae6070810103aa0ae42e2836f0b8d0ae607085c5053f0964148c75b253507b670387de83ab04040708fc503da0404113822282030384334829104b2040430f81d50b86137c30d80e104462bc43378fbb04d60f52148c0e10446156433b8d1c84d73ec481641d595e2038433480e10c3607740ea851b24122df481a846d0446144c2ac825907aa2b4c02781f386f644320f6d2d915a5077633780e083ab188430f8e8b01c10406310861f0c36038411182590b8a148476b855904d64824233866f02021ce45659306820319a45be903507aa377c388870b0f721ecc08783410fa607cc01b40e18446096407085bb0c1615445b18e7d1ed2162439b81d5197a057401984d9097a196c32e844d0fd604040ad92bd002e45320eac0e118da088a070c2591546096411181d507ba0a7c0ee80e105220f640f683bb156212a2148c22307ba0f6417a81ed9d9a171415c41d581c2077414f825903aa0a4494d82f503da317c9a085c320860ee45ec42f584b24a6c7cc875d0ce21aec4a78f531ca60a82148c667018619b458b90a503321a843358f8110d907b60ee829f162d075607081dd053e17142c591a904aa171496c90e081c30964551822303aa0f740ee829f04b203840f6929b18be4d04913904283db038411181d507a2077414f82591f324a6c3ae8037129e3d4c8d7905681c3088c0ea83dd03ba0a7c2e2858b0d22162465e89ef006600840708c5f03aa0a7c2e28589244e088c0ee8ecd1b4e10fc219858b018a0f7412c86c1237e0d340d98779141e25d44578dc922961c5c4fa87b904ee38ba0eac25915460a7c11181d5044e170c0ee86670cda19ac00782590b8a164c94d8bd90e1207b4062829105423f4478742919a560d341b58291181646b2148c69713f1075612c81d51545081625e83b5129d07560ee825903aa2ac414885c50b2647120eac29f05ea164481a822304b20a442e28f9903ba1cdc2e190a50ce6081486f800b0e1211c43eb87df097a1ff48a683970722441437281d504610bd612c82910b8a0a7c7cc90e101b600dc3ae929a8523088c14f822684ab4d041914227917e2b720eec29f03ba0bd4946826c83bb0bd414f822303ba0f441ec822704aa429428891ea84ab088c1ec83d104b21e142c4422785ea088c14f85c51f2230e20eec2f504462acc21b8737044e42942e1841503ba0a4406f876683bb0ca43d481f5032200dc178823104aa0d9413981dd0a1a077c809429185ea089c85283290f52105412c8437053e0a441118ab3006e003c1db8cbb09761f5615283d48f530ddc9994227886e096414f82f50b12162c06e8227004a0ca428a92910f0b2f6465d45158f0a3bfa113c58b01ba162428d92d904b22abc2308b4f160e089c19090c2886f0a7c17a8223156630e2148c2590ce619c421b8cbb0eba0a4221bc5c525b2003a17ac29f04460bd41ee84370b8a0dd45d642f584b20bd455144378b162be406b8f5e882b0de406e8e8285eb096420a8ab105ea17148bf85930f51105614f8d4c85eb0a7c2c4822315f2162c06b8f5f244e435a14fc2591546088c14f83dd0bc20bd42c990a50b86171420a8ab3033210dc136915d18ea3e0435086c30eea25d45b99259267e2a0c5d18a2a886f160c852832911522bc220ac2f50b8a164c67382f506ea49ca17ac223053e0f7417a8325a5b209b217ac29f04460f7420a82f513ea283c5398a3f15490bd614f822307ba146c72285591aee2bc420a86210c3e0ddc17a8325009e2e3484d432587ba146c72285591aee0c9495942f584b21ff411183dd06ee0bd412987d8882b0a7c11183dd235632b4310861f006e088c14f912d0fa60f7417a91ab0a36015c7228559049e100e53f89bb144e1de40a7897d10b63cdc05742f597760bd214fc259053e2a8a15cd307197e1cea14fc6210c3e00dc12c8223053e1f3c20187d50c42187c3af8ab1082a0ae41e883d91ba210dc2c7859324e6324a21bcc5f001e05d48c3832b044d0ae612c829f0ebe2ac411187cf08061f543ba89750572164c9398d2b1a350ae620a861b04b2088c14f87cf08061d7c558877512ea188439c8ab3049a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a415c8e550c3601e41018733070208cc2f08a7f04b202a43ba8669156102a62d4897512e625f40a88b53179624dc3c78c4919f637bc31d8a0b08a60fec08d80a9191509660d4807513162a920a8c5a912ea25cc4be8b9716a62f2c49b8ca9189233ec6f786370c76128c0a84075835201d43fe902c80eb06a472a861b00f2080c399861f0bc20ae433486750cee3eec5588775001e25d44bd8973007224f45a98815129a2f2c03a8a1f143627f45118a2119f637bc35883fb07f2021c50b81f3138e1bc412c841513c509662728d551d5e0adc7a640758c3629840d480790c36080c15c8669156219dc33a800f1caa1ccc3ba897b129a25cc5e5897d10b60dec8168581073e178430f86211bde021c0f986f1141e0964153856502c200641cd84e105220b4c56587ad01aa01d408a4415854e159400c87cc873f19a430d85e100f233ec52e8a590d56068415080870126014c4d7858f1e460d1481a870b05a627a215bc77512e62f2c6f7897516a63abc67d83fb0d6213944be893712f6205445182330236022c23f89a90562271c6c08ad92046207c0bf8e0484b31dd44bf881912e62f2c1198def010e027c53f8a9507f609644fa8dff04ee37b44ab8c8a84b300e42d342038cde06a603c81a90406004c3f48f7284072a8c30d8a61040601e40d483810466178415c825914fe2a6c9328aa5152a1e2c1cf86cd13b22d842728b5316e63c146248f0b050e0adc4fa439f89ca1dd44ba897b12e625f45cb8b53129a2f2c49b8ca918922cc46f781510c7509660d4820304b246ac3f2836d0c42332c1268bed17de0e7c6b042598fca0db419382590f6d080e30d8a6115460ae420a82030ef206a43af85e112ea25cc5b98bcb19f60fac0e48a371eea34ac36f917f082e450c3d0441785462c12101c2b903523dd403c861b0c3e178410184170ee9105655184150ef1105e3618be70cce2fa220ac2b900f206a47ba875f0c360db42f08973179633ec1f586730406105486f8c7d0d8110562f08973179633ec1f581c90dbe45fc8a58ac501be4382101c97d126e25cc5e5897516a629fc55285a904063c5a0a8c11b015205421f2c6c50959073653d86cb146506c65288a4d1492294c3c58c2a8353187c30d80790352004c15f81cd07ca06c41548a9b1516283c3cc8a2722de27d413b841513b2248c4528b13131a1f846288aa4836306c45f443e58352073403c82bf0026187c30d8a4f22de289c5458a0f07ca0aa454d8799151627d413b841513b2062c49188a716262bdc3f0917f0d091056530875f0bc207241f58c5c87cb28ec0d889d9055237fc63189f4839b01e4333801283631b8c5f341a99546186c53081b10352073454a83978d9a0bd20e6ca9b0c3606c40d480790466188430f85e1149e29fc8b78a27152a1dd44ba897b12e625f44bf8815129a2f2c49b88191662149c6078f6d010e0dec1cb82a103e60a9c50781a113b226ec0a786a503ca07347f6826310ee20d21cbc37721360a843fe824f1f190c8e3ba897317961b3a0d8caa3035206c472086d305eb0a944ec42b980f2293a0d8c0790c361dd44b98bcb0bc2293c5308def010e35620d4caa30c3606a40d8841900f2178415c8a4f22de298454d89f50ef225cc5e591411bde283c043837704da31f415042b995620812111c509123908163ba897d126e25cc5e5897b129a25d44518b53127a08cc5278a7f22de298454d8a2713ea2a2c54a86491d5e355459887630c7a311c10289bb056227620d4caa3035201e430d89f522de2a6c5078779228225ca0d4c66715460ddc3af80790c36178411186c30ce6437c5dd824f0d820fac0d48648844701e43af81b10832186c11985e10eea25d44b9897d127a2d4c4518bcb126e293c53f916f14c22a6c51389f5151619246aa91b10ec60fac31e820503922762102c18b1e9614047da41c98dca3bba0d8c0790c3607240d88733053e47ca0d8c0790c36187c2f081b10b26199c55182050d862f9c5f442058eea3d9c4b9897d179624dc53f82039476333432441e19476304454541b1990e07240f081b10fa6199c71241e18c36187c3af86711ba506c6333861f0ce61d7c0e486f903c206c487086710f72334c238858f01aa0d04134927883c31be40d8875f03c2096c112820283c3077c37c41c98c42187c30d85e100f20ddc0e4901b149e2a8c1508a610ef2021c62a41c986ee01e430d861f0bc21f643fe825903c2088c0e4800b01be2eec7cf84712402123c62f86a1123e2a8c102829f8caa2a520e4c3770fb21ff40e4825995d2160c58441c98c36088c1bb87d90ffa138403c85e104da2a8c558877512ea25cc49e8bcb1e1a293c12c8ae50f5a0a445e481c90b0e2c34007429187660f9212cc7b90e2e304451d422383c20ddc30f861b21c2002c5dd8411049e1b020f0c377116e0ddc36184e100f2186c30f85e103c2057485d849d0392161c20882f9049e088c37b8aa3040b1dd44b98bcb149e07cc0438204844744a4551877512fa216c15082b1010e46f2102cdef14c107861bb87d90f5a4a3c0f0868d19d1078617390e10ddd0776857877683ab06cc85441af840a1642085c2011cf104061bb926e81c30dec21a409f86f606d415040919aee2eba03cc0790c16088c5b1855105ea014441c407981c2088c08083dd07b206bc12c81dd03aa) (q (ReplayFast.packedGroup 6 0x20c8458c85069a347c25e84b5068a2d1c299809b0ad20f541528ba0810701d46448139028201ac558807901520dd486b84c1098a16245a3910115d2172c043809b01060e648e743fb80f215a48334141815200dc1be806b190a01d40a080a9006e028c5a383fb080210d21fdc0a900d60fec01b80a31f7a2d1a21ac6771a3110ce04c8ec087f701d4054815f028301d4054806b006e02ec642876502731afc03540bb827204d40d78b4680d701ac551409d96a6228c0a0850280d701ac03a80bb013a1d648b38f14844703440b482e4817701ac334806b0176027403c83fb1562293c530898b141e289c3ba897516a625cc5e5897b129a228c49e897d00ea02a41cd898b0df615ac53f8a95151627d46ff82771d5e088c60d439b8eb211ac3eb803307362b242c887150f5e45e47ad829887f719bc035409d80d619a404e43399446282c4f88b010ef1027603580750152057c558877512f6253419c83fb0cea105c3a086a90342027220bc0a9006d0fee03a80a902be2a5219cc07501523be20afd10b0ead02ee03580a900ea02ec1ba8f1502be00da05dc06b015201d405d40b98eb202e43eb40bb86ea3c54687913d006e2ba423380dd0b1902e62358ac725e61eac0fb871480d72a8c05d806b0ef201e4507897305460ce2035c0bb017201d41b587df268201ac95283fb03421d041368ab10eea25ec4a689d687f70dac78942b9a2fe2ac455d40b9817601ac054807505722f8c94d875d017234ac53f87790cce0fec4ba40b9806e0e7405c40bb954602ec3bc4397940e287c60d89ec81770e5c05d807500d625d420b92630b2610d494d441780f22dcc62880a900ea19ac336922f129d0e5e0358aa4866b1f7c1be8ff1158d08466058880817701ac03a8334817303741bc82f2812f084438e8c4480d701d46448aa31536289c530806b152a01e403a84a914fe025c50780bb01720e5c1a680c300f2293c20b843704da2b1c2c5846101aa0b9c983441780f2293c507849f15160bd43ba8975127a309c272879912ce09f413f897f103225ec4a68b53043a3b1400f88fb082e44dc704441792e62f2c2f784170d62134a05cc07500d61f7c05c843b156102ee19c8b40817301d43ef8a0f006601e4035877512f625cc4a683390876317c21f409780ea01ac2548033152a01e405490d706ea1d0426284bb08661de44bd897d129a216c04b837500f22e743548a3b03420a8404391bd056202e405d844d088e1a6437844a980ea02a4885928688b71d9486b443f8fbe3074148443b909201e421a8ae90b9617243d7819925120a640288708886f21242c98ae90f56373c7ed443589821622219c32d1f1a2e1c06b80df0522455c0bb82d78442080204bcab1015201d4943838f0fbd01ae03a8c8900ea01e4054856b012e293c53f8a611546283c5138a9b22de1e6421a82830cce0a9454589d91b121b4c6af897512f625fc219827f04fa24f45a9821d10320b5c3ae87df069a3b14411880d0ffe21141e18c910d062f442c9871700d61ee417d8eb285af36244bf881912fa24dc4b98bcb12f608744ba883116a61b4c2198a610f32357c88587df0e8200dc08b82a71376053c66a82d71d8a366473a42d78f320d3c16b8abd0e0e23bc56c845b190510d63cc8d7b13e910ce6aa8941184d105e4be893712e62f2c2f78def023618fa201c27d2255025e03a80790152435c1ba875d006e03745c382f9079e05dc0db8097149e2a8c4fa89bb00ce100a20ac75d006d0d1e5458a3b07921b445ef8bd102fa0ade02b8f0684bb0f245e84205954609745454203954607b654586d1147502a603c81ed0152004a0f6caa303da1d6c15b41ed80ea00d41018205068e298469580311f3207b43a09025203641dc8218451082a19ac8bf8ab125ad105601a8f53013e003a1fdcaa50b52346a1a3c07504d60d1a1cdc70b1b7d0d1e1018031006a01d41cd80a9068e1f94830837b203641dc8219035197a0fec3ba826d15610fee1bd80350062418480d907704da25f442d897b129a2a54830874100f22ac435383eb168e14cc043809b237a1f542b4439b840a2982101c20306ee081403a8a61190a1f6c1298d910ff90b4e5588a8b196e1dd2101c37700ea0814018803500f2080c16990d720360a84043877912fa216c4c18a60840b2a8c03a826b00ea081428f839e840b01d410280a91caa0ddc95282b904da2ac453f8a9b0eea25d45b98aa521222a2a102c205073646ac513439b8152147c03c83fb0e6601d41028ab10eea289c507898b07350fee03a8205144e0b4e1bb87e50fb5081628f80a900f201d4102873305a619a41cfca0f0ef20e6e018803500f225cc19c906106f6406c191d33705210b4e03a826b00f2147c05482050e662ac43ba8973006200d403a8a0f0672418462f901b06f60a4689182a0840b08145514203865a080a102c37700ea08147948253177609b2102c2b906ee39541c0851f015201e41198031006a2ac43ba897512f624f45a9894d056e1d0480d82531f1a2eec10282910d4e0fac15082f9014a488405d80b90de2153c6d1429195262a1c6138290856f01d48304291952629ec54389f10bde17ac3b18eaf15b5081628f83230832081212cd035224d080e28a87a915d106a617f8ad88153431c03acaf1035201d403c866f002501d630d8a6100ea) (ReplayFast.packedGroup 6 0x259a2efc18514d50e5e1cb82dc8ba7248424388230b6a08647e745c789da17dc6bc8525075211722d3c14904c90e5e57383968b231f246cd8eec8b0f3c942fb8cae8b0b3edc2e7822f1ea1160e26d89708b0315445e944cf91ce24442678e65157d145609d8b1d014914262ca85e71d5113860328504895b1dbc14644a98cb6198c22dc10d02b5111e0268a7088871e34001803d17ee2e3c21fc4ab08b910ee7d38b9c886f154c41c4435804217720d4c3010351105e4378a24882b287c66e89b2882337a4026814188220504521441182822432205c9af14b231a450d44078c26151c29a44038c22196a1fdce8320620bca1fac5cf1bc10f9657282f287c3266c4a58c02873f15046a58b1a809f1464884804f00162c6c924853687371b443ba43978f6e1cc466c438f8aa62bba1b7c17d05250d161f883f5157d052e2cd814a86870e8c1fe4339824229d4541859514a50cd62ca8ea886471fb416ec7b50f660cbc66c42d39f02432215cc3870712098495f42918276057a0d7d1510c7501c6038800e82bf18a4026862e82af126c2ed414189ce139452b413994e229fc78c8a6081b709841a78e7480b709ec02d828e818724f47d781850ec62dcc6598c2d0f3a0a1418d8967104e219c6c140bb8f66125433240b98976131c33140ad807e03e456840798fda1ed43d9806b8ba63a4202acb6b203a414a026c07900aa182c02680130fce3afc03a8b3322150136551804d00aa182c0359029009a01ac81680ba80d7013402a87eb0fc601ac1b78a0f154a289c60588810b262b22035c07900aa1f8c3f5804d0c1618e4056826b00d629845078aa5149e2a54513910b06061f7c3a080370ef225ec4b9897f129a2f2c40c866915621aa411b80b880d70154305826b015a278403540b980aa44843a0837d022e139431987bd0ad62cc4354892f03423cdc6f740ad8eae0dec0af406b80aa182c5cd8b470a8a19447e28412809b2a8c02a860b250a02e402a860b00d6013405687d70186164c06acc0b24b1030e2608eeb00a90136026806b017701543058442817301ac02a860b180902a638f8721104d01ae05c804d015201ac02a860b0176095401b908b190a030c3289253097a0a745a340c380aa182c9609066817701ac02a860b027200dc05d813301b6378c5a340a98172013403580dd006e015430580a881732a6c53080550fd6289c05680b9009a015403c8a4f141e0c0c8b7879f1a5618cc3de856b0ef2345c4ba897322fe1c7c3908b7317963f6441189290186127c0d78667152a3c141fc840281870154305910b0fbe199c3b240b99536298402a87eb144e050402a8a9500f218cc05687eb0172127c52784e50f1600cc026860b0f7a15ac3bc8d5f12ea25cc5a98b7310622f2c7ec80d520f23b6c0b280c30b620dd486b83e50e82055c39088271046235449481af07ee0fe47e641af8c923b64094860482af345c32982fb03c639e206ac5930b7a03548ed40c38f161e7c06182b8828302e402a860b1f1d03563c5879f0ef233244ba805716e61e847858a2722fe0c4c94b89f481871de44ba8b730f16305c6648f0b13ea015c17d8fc881730154026860b08b6013405680370f3e0154305837902ad02b655280550c163ad2054c37521ae1304262928324a5013602a860b009a0dec3ed40758ebe1f5a026c04d154501ae02a860b0b1606bc3288532809b0dec02680550c16418412b90770e8241cc3f18aa5153609b4169404d80f201ac0268075015202b44fb40a980aa182c1cf407580aa182c830825706f600c401a8322809b0154305906104ae094c1bd806b0fc61fac01892a51cf20a8417c829105f6021c06280d70696081c5518aa514c201e452784e50ef23b644ba897f13ea2a5402683f915362dcc3c58f051e163f5c13c8eac80d7015430590c680ab01ac03c80130cde01e403580130cce01e403a806b00aa00cc0098ff71cf5015603c806b057e004c05480b900aa04e401b40b980d601e400980a900ea024e5d4803680ab02e40358079002602a403a80550dc200dc0ea9033206e101a02ac07900d6004c05480b900ea19c481b82bf01861fa43e8834d028219cc06a9041212600dc264800f08c216142ef81111eb201540498ba081ab1cdc03c82bf0b16162401b800f08c20354013833505520d0c16e433580f2004c371833485bb09cc534414180f201ac15f80b9002601d433887e9082206bc25e917920861624004904121263d6415a82b319e1030e0358079002602a403a84150fbd02e603a806b0fc21f6c1be807900d6004c03a87e11752105a035c06b1545020e8748f3080d701ac03a8141010602e4845929a817301e4041814100d601d41ba90d70fb6384426084c509761ff42c48591168e14cc06b809b0bbe15a424b80b905560f52041c07500d6050404180b90cda00cc05480c317ca440494940c380ea01ac0a08083017246ac09c80c321161f5c24f807907d6101425e840b07f616244c487ab07c221d435082a70eea05f44ba897b12fe293c19c88a3129a20645a586ab072e09144fa8a27141e379c4ec41398066210a05cc38f21ad020e0a0806b00ea02a4041875908d640ac5bf8ac91e2a02e44c59089018a1eac1a6839b081e1c5455881e30eea25d44578a0f144e27d413b82fd05b9020e03c814100d601d401981391912))) (q (ReplayFast.packedGroup 6 0x10b689b842c9663464c1cf48d387ba472426f86a1004a234a595c66d0cd64682472cd2521fa3fb41aa8ada85a737341698b28885b0fdc27688e5121e14a42fa808b08592bc693b8ac295d306145748e3c925f2bc44974b1d8ed612ce3ce8fee888712cc11d882e8057139c3c685790aea110c067802b08b92c5e368839b16072c0c3414a3f8ef225d45b985b1147e12146584b139dbe1f22584c74f16112c4697a8ffd15b52c361ab8cde96130d543e44b018be6047431d4af98be63efa578c04d232d0a3e13d8061051d2ba63b5876f1b5d29a63f186978d2e29a2573c06f0fb52b76338867324291b6e840851289bb137425b860f0a65191e2e690810c8a191c36d4ad58a923702569c41b0a052b263f087d880a70134029465b8f22196a1dec7bd0779095609b825486b31e541ac420f81b230d2071c04d2145034e1078076801f034c00740d981b2003a039c073001d0146028800e807300e4007400b8016038a074c00b01d1002600480e284db002407440a580120292050c0a104d92b1e5d88f028a7310142a68538958b17ac54d40b98fc602e47634ab39b6a1dda387c6110ff9197e2ca870e878b139c2ce83c5192104262e88e990212197a557c0350062057c1354a758fd640b44904a7394763f8c5304a6f856a18963128a2694db29ac34bd02d06fa1a5a535c7e714d31f6c3ec875b00dd26062cf8a4e9093212452747f38fe626045094a578a6a14ec2a28412947f13945aa877886df1ee435082fb06dd28de2a28bd6943b178455c44fb8ed61e8427d8682940b147c31985e3088e45424fcc6d3156d27c63ca8a0e82a325cc0a889950d4903d607a80fd0c7527be552878d088e3d5a4f0c5ad19611fbe2738a4e8eff0d344ca8654800f001c97147359b9a0cbc5738a6c8c7b19bc4c245218cd201da21dc3bb1bc90f862ca83c90daa30021a0cda5149d0c7e53d82979c2a2a1206fcced01be30ea115caa706fe28ec21d8a9483d3013455340df8bc20fac8664077855201dc02681e9162102060118ce9260d01de02689c90b8a037c18f85211dae156c904845104561ee438b808105ce1cd403f8077258a17848708aa706fe2ae496989988103171406f831f1dae482411587b9091e14842ad82a91aee0a5c040422b863e14842ad80df1dae33043bf87ef0f5a08ac35082a90b8a48246bb808119a60a5e326910e8457043c115829706810c7e06f8cc11d9a1e0c6d340df8ac61fb4154804d13922a9c31e8a8b056a0c7c2a0855701be29848a890e1152a0dfc6d18ab9207a0f8231ec5c513c2156c2898da700f618f24f0c2a90ac61fb418f854101be09b218fc5c5063d037e2e2800901bd02060408f6b222d27264e4804d1c6518f61ef82e7217518be5128791145918ae4f9879113f5037e02680df15f21934315862f20d60f3a2b1c04d0c7a0afc29587b70ab62b942b18b4480eb1f6c5d48075228d275e85c8cdb0e6a3dfa029c375180a1f6426393410eca426c1298e7905f20cc402980e28dbf1fb4348412182422ec4604445b8dbe15e205cc0b90976116a097c12f2129043684a810d02b5275670b8a711376283c6ff8da516ae301a4e4ca710f2e2a6a4c5ca19182626a240fc595103d197e87a865e9313179c67647cd8fc21f324c1c457216d25e61fb8e95181d25c64e489cd181e27524abcda5135d253e3ec813d0fad25064f489cd1e6a286a497ca05141a1e6c53748f3895607ac44688f3005e17f423b492da2662dc2086d0950046043482c41db83b61f6a494c8b50fb124865f18f771241055e3db81570f691f5619f87d49243185401b4919a05640b46618036921b27a469785ed009a27ea03cc7ed00f222dc19f82e691ab1ecc6d487b491a719b40cd48bf91a60cf419f82e7117d234e3f188b6917f33647a8472b92b61caa2edc04d0fc6176a45bc7b50f6e1cd466c406f8c2a01ba45ac4c702bd22063f3878680df185c01b403b816602d401d806e90ef3cf41478f49052609ec1888e9c90df100455a486d8fda1eca424c59f14e1210e1898fce90730cac14a8517092e1462331c3711de501ae594806b0cc520d62fb8a70903f28ec6638a8a8fd319a454547d599d21ed23e6cbab160e2eac3ed90bf1a6d1e666d289f4877b2ee455c405d89ce3c042818fd500ca01741de41fd83fa0bda1acc74f06b21f223c2d08121c51d9e03f85d10a2d1d5e116819c8e7f28cc2f38a408e73167c52b4733988a2a2a0f6c1ed0ee91c4e24c851a8c4b29c453089f5137629fc55285e3029e16643c68c7a84e3188c3128409039200da10fc21f04e11c4683d87de8807100c5b686110ba2028c78847098aa2391232dc973132a25d44688fac88b7116c32d46f98aaa0e9a377ca2d009a28720eac37b06fa075401b46df9196261a367c5f71a091a963e382470f951a6627682408d2f00dc30a90288d230b7417385d506621eda346c54715dd198e3db85d51bad05860b081148cab41fc3e5465190ea453a324c5130a2e1264557463d8b8a07a231cc54108121b84655854f9a6a153a0c9c32d0f6a1edc59a82e70e6a041c8ea8193088118a6813902b1ef200da310c5e71be90c66390831919ed187e147828b01f2086c45a461b8eda2d943428fb5051e03e410d8ffa8c170044216460584f209ec4038dbb25fa20ca2f7c7e31ea201ac3da45eb8f2e) (q (ReplayFast.packedGroup 6 0xc4c1418055154e1e7c15a80571aee0fec1a68215114a0a4c0cd8593115a13441bf86670925066e513805706260154553879f05060ad46bb83fb069a0854452829312961344249866d0cce37ec159819b152a0dfc51d88750ed11346334849395160f060c5822a835f289c18983c1114a06bc249822b856627620d7ca7f0f3e01343fc89ef144e2ff415a81af09a2151a0d7cbfd14fe053c15f804d05061e7c4f782b51aee08ac2c98c09132224dc0d78519076634cc2b041af94fe15040d745618a161e1c3478e8c84570a0c15a8d77057e013466285170a3629842ab83b3201619b4339867705662fa41154547857e151c2c5864d0b1e331428d829121a632f22a3c3130b2642946048e8313260d3480f44d186260a0c3cf8d7707f60d341b983711a4200dc460864d16e63b82249c2bf05060ad493585bb086e015c6bb8293225e062c3f443c1857e01345538a2717fa0a0c15a879f118626344cd8215069a0d5c1e08437085735dc1fd43c1944e0c4c3cf89ef0f4a2b0c2438aa714fe053c2d788e520062a54333863c83b30764026806397fa283c13b8a2703b2015453f8ee7149e053c18982830f3e27bc15a8a710c4a25942cc83c1056626344c889931766235c1a789d92502150447389371032061c02b806315da39a428c81c5038e28ec1dd8c9f08561b642688e2683b33864507419b8a821e7c2a3854103360f7489d419b8a8214d428989690ac20f9c2ee80250936124c350913b03b2066a2b0c5410dba1b9c02745478a8e14644b48ff52429151e1eb9192899b178c2f686ee89530f743738557089e112c25b88d28943101c1c9ccdb067a0e4a203c40705ce01fc19f851b0d3e0a62203cb2b0a360f7c983439399b60664595829886fb178c6c28f1886ef17942cb84cd0c6d09463eb87d906ee34e2086ca710f322ff205dc2b50a8e0aa405d810d0c8a17342e88b1b219a2cf44958518821b3e0c08683af1d320ad415483e30046401c90a839f080e02c405d8f631cde27d42038e9900ae1fb484382a106e22c641288aa5141e1c544c28ee2821b0ad41548e991f06151c8cd812e80f301e450740bb8176414c309854705520ad4157810d0b9a1744097830b9f361462097cff5200e485a086c2b50a8e3e0c74c90710cca44cc26e40bb8a8e13dc15482b501720abc1598bd10de641c420786b9212a00dc29882a106e202ec4968f828177164c2e792808173151c5bc40799dc627d202ac2b500a901762d2882680ab0abc3f38a6d00f2184402a805d11021b9c3f38bd120a6043425b84a880f31f9c02e8055166e2a54530805500ba22043738a3b017201e450740b99536272402a805d11021ba437387e7166e013431980bb00aa01345388aa5117e4b2c05c40bb858a09dc53884ed1e0a0c2a05cc05d11021b0c3f380930e821a6202ac055017601743f380b90ebe1d745f3806f006e00cc09740b980ba22048cf8055858a01e402680550726050414187e717b20abc05d80b900de1d6c4e4875f1516283c1be85cf1c490e4e5ec82af017602e4037875b13922a2c03c842d141d02e605d805d0fce02e434d84a10fb60e4c26c9024817302ec2b0805d0fce12843d38a6d00ba40949a082b501711e9e02e87e70ac21e9c583837909b20ad425447a78fce01745ec84a100aa2a2c0268a6d141e2724154837c8ac31f9c3ed437d8ac20df202ac7e70c2201522b0c9f512be10b65138f2113b10df652e8a5f14ca1c644a042418fb21f5c1bb806e81771f9c3eb8ccb00dd024e881894f199600da03cc7e706ea30143ec8b91056a185c03c407595ca147405e80ba80bb01d402e87e706f60df4037809280eb151c53082b300ba0dec03787e70fae1d0453689c906d601d450787bd0a8e154c208855d0ac201341548875085a2a5412089ab142e28e44f28277112909069658240885b292c5178a4513ce09dc34c430b90ea2a5453889bb14762a6c21689d880eb0dd402ec5470ac21f9c535805d00ea1f643ed934100f301bc30a825311f2426a02eca0f0fce01745f28a9480bb157451d804d14e2154c5278a6b17da151c3f386a300ba2a2c3638079154a45fc2cf890880f32b243ed87411f4901765358a9b17da157451d8561137601345388553149e27243de854708221f9c18585eb00ba09dc552807913e90c2e51d86a3121e252460785e10fba0acc3a08875173901762cf8b5316e617ac13e805d06161c843d34bed8a8e29825f3c7e717cb42fc57340758fce01d4621806e97b315743768880885b00444a4842c8bf313b42fc808b0a4d10ce69c9069086600da5ebc3571a052f4e307906897a3184c80c4bc38d56091435342c186ae0b025ddc541056a0aa40274bb982ba49aa42fc14f17d503d62f1859912ea25cc4be8b73179624dc3d2821b11a213b429380f50c76259c2bc811b008a208c16a885e975b1c846768f2b1c4e30ea5d5c5a51a0d2e862768ab6973719c48c94b8d8ef22d347b04b7f8c023f7a099cb7f026600225bfd2470266002a5bec1910531120631b863b09023092416c9950f961a944178123105901060208e6696e3125c1f14b6b977e1d347784b658eea2dd47eb45498a922ad25abc74d16852d562fe83570f952d3e1898f02968f31242818e291d3d2d163f68f468243019c0904b418ce619c48d04b35a10e0a82599c55b1fe9) (ReplayFast.packedGroup 6 0x1cc28b429b826a0022131c5cf10d9094679f86e7141e01546b68a71151627d43f7842c83d314ac00941afa1f20bc205fc3dd017e3bda09ec08b01122afa09cc0350062057c5d240ff996a2b241bd813d006e0a6c26186c08157019c7b24059815601643a089c917fa2a9c026805514e229fc07f8aa50b320aa44fa82af144e053c6048991126e018c61190d681ff0aa43f0878715920d3465a894f00aa29fc0268a7117fa0ad44fa813914c2057c261836b06ea0a6c5138a0f0d822a540c3855701fe28ea0c3ca4f0b2a232209cc9f5159232d43f0805514fe013415a82511a7213dc1b689d5149d02ae0cd8aa500ee29c45fe805913920abc51381af071e29fc0a785e7015604e41a68ba6827302ac0cd8aa517fa01dc538805906fe0abc51381af071e29fc15489f503b2283c2f3814f1392061c31d8935126624444688138830f19c42a086732326083c59a85368273298409c84ed010e15e40db80c515420f3a055cbfd03362a9403b8a7100b20dfc1578a27035e0e3c53f82a913ea179c0a78a9b0e921d2c35189c90b26166c2cb81e90a8e2d5447b8823005e0c3c43c82b313b2098c0c38aed1186231c43f88a5122224dc1498057198a298467e8f250c7e02ac269841f1ad107a61bf81e90566276415a8019133e24dc4cd891110b224fc02c819b154a06bc1c78a7f00ee29c42cb859b0b260aa44fa85e717fa0abc513814f0c7e132c15d8a610c7233148068a3a85770ad400c819b154a01dc5388a9b0e921d2c5fe837f00b213b467e8fcb07d620bc333844d10462a2c5f4876283d3267c49b899b12220aa44fa819b154a01dc5388059035e0e3c53f85e717fa0abc513814f15361d2c4e485410aae18fc5308139147613b467e8fcb0112107c2108e4b099d076621e8620835f0abc51382a913ea066c552807714e2293c2738bfd00b206bc346850914fd06be4fa819b154a01dc5388a4f09ce2ff41bf8a610bee06bc19a8a7e835f0ad45a287ed05660ec43488ca483370abc0cd8a4f17fa0aa44fa8067144e273c1898a0f057e2b1c538419b9b2a0b141c0879f056a0a0c0cd85410aa618940d781d883370e0402c837f0f7a1e7c3c387f90626199c0cd41d3961a2cbc7e540ad8ce6468202ccd9503a607a402c83c1015a2a6c5fe8a7f029e0dfc3708a3b00b201dc53885e70dc6276400887490e96074c0f484f913920f8453083f5011620bc41f868f1106205443f885b126e231415d814b1b662bb401d830f10451a3e0568a9b0e961d245fe805900ee29c41bf86e313b21b8451d8011029e0fd4045802f10f202242f381d30d461b0c4e48d690576133c72582c4857724d44cd82ba87eb217479243e1815a0dfc0e981e90a8219cc33886b3201101d62a987ed0b9e0fd413380750971074e54d80ad00b201dc53884e7149e13b43b7837f0dc228ec36e8a8b0dc61b0c4e4874b17fa276453080110176150453f82a913ea062c639887d126626640e98d950577179c1318547029636da0f4c2c5015a0dfc37186dd0dc2293c15a8b5a82bb207c53f40ad954e0acc05640c794762a5434d8a70815b01643a08ac906ea283c65a87e1199634e41b5834d00aa01dc05680c7055237cc4fa8bfd14762a545388a7f144e298407fcf3b122e20646c340c78dce2a2a056c0590e8219ec65a87e119962b241ba8a0f1a720dac1a685e100ee0aa47128593153627644fa8a71144e29846ff892304ee13b445288cc80b301640f4868f0dba2a2c54d8aa50dc61b0c4ec80ad25c20b12056c0ad14c21a3c36e8059154a1cdc0ae917f12862bdc475898f018e32c42c98f8324c9031e02c80ad14c21a3c37189d90d3228ec5fe80110dba2a2c39b86c31772181c8298a4f07d6386a056c059015a283c2e182be815b2ff434c8a3b0a3e1a3c37189d90022016402686dd15162a948bf87370d86272416683b1015a2ee48a8904d0576289a056c51f149e45bc1e488010d061d444a18af704fa2d74475898f1faa30bc67b931b015901661578aa5144e1a3c36e83e100aa2a2c36186990dc62a6c8bf89c917fa28ec4ec8a71154e0044578874b0e921ae44c68987132224fc4ca8faf0d0630c45aa8547030206241df88331046201c18b85a50292031c02c80fe8d7301545538bfd19624c0483785a50b46203456c8823108a2af42a381431336216401d43e18d1e1b748bf86e30d322ff45528a3b13b22a2c5388a2714fe053c00883e119e61664527898d1322216449b80b30c76021c2f08a051636298234dca6109da25e2347c37f154e1d043478741154a0dfc553869b009a018e03182c48d370dd43c087d88d331b841bf8aa7154a1bb44ec86e7151645fc361874113921a3c5138af105891a3e1b58ed48b87170c03b8aa5055e06bc16245c38cee1a3c32686750b8a42942e1900b154a07dc97c82f7035e0ca44fa468f809a2f1a344c2a90761193633a867721d6402c331858f0c9a00dc8358ca0872f1fb41cb440f881e43bc29d46658cca22a491e466581ba2bea309c6cd0bd62f722e6c41903d916463f58f7315cd158613083550e9616422a3cb55105e3b7c680419b855e0a0c02a8aa707822a940cd8a71035e0acc1d843c1856a12e20cdc56b15362a2c2a982af130a30b44c6893f07820eec28c80571dc6066c50743c187821a22268cd7909271164401419b944e)))) (q (q (ReplayFast.packedGroup 6 0x4c53884e70bce27d44dd9189181236945138901176a232c63b403d807a03bc06740d38de619bc71240ab9fea3d8a03ac2c500ea283c6ca8aa500aa2a9c0f480d314e20e3c17e82770f2a02aa0f4cd9500ea283c17e8277154a07a415a8a8b147612e45278cff114e2bdc423822a8157293c67f84e7170101d655282a903d228ec03a80ab13e901d603a8a4e81572a940f486df04c60ad454587ed0ac629c427383230e2e02ac4dd426385662fa2128c4ed14c107964a888910e021c0c13e845908aa079456841e9856a2a942ae8aef0dda27642ae8aa5055e0aa457786ed0dce1fb45a281e915162a5451389f5072e283c1288f350e2e098a1cbc2a913ea15741578a27168a2a5402a8bfd072e2a6c57786e71516016436181e911a629c455382cd064601d438b8a4f18e2139c033893b128a2c844a8889111564b6c73987010e0609ec79e823d08b21676403888a872f157415782a915de1bb43f68b4503d20e5c25c8250839f0f2c2ce8c4e816b2d543528abc8117053c36385ed00223a94498887b10aa238c23f836d016a30bc044808b1cc636ec7a781ce8c873b7c41146398c7232ac63586e10c850db6008836c8d6f1d7c27b8d390d6e4332332c10502650186030806915a1023e00880db109e023a1e3ca3316d229ea16cc2a3218a2a8c862868d1bbe23e4156890905b20c9c1e3877512e626544be89370cca164c66d8207147629fc4dd8a951aca29c44758db315f2353c0a5874f15b5199634688f912120b64193877513ea25f449b8973132a25d449e83c71bbe43148a28d431afe1c5c0758a710f2628ec53f8a951aca2a2c6d98bbf06661a141dd83bf030a063428d8823104e015c3ff886704f620b21e3c5c51a86035c33242d993ea431434688f9055a242416c8aa31a7e1dd44ba897312fa24f44518995126e28ec53f89bb152a35945078a7116de400c0a58db304ee363485587e885b3242486288f90d1a171416c8d7f1a861ee40758717154627c450789f50eea25d449e8973132a228c13b8a3b14fe2a545458ecb20060d6419990ab105e0f1c41142d9873a0b62484cddf154d23e68628669040523ae5518a7f14e23274553400784f209ec003868681cf175c66d85c515ca039c48148e786a6354a427c84f106514ae18982930516015c343876d077614aa472c3151fda345a46bc7b519d2055a469caa7139229dc1cb8d3e919b433c1fa48c9923e4142462c0350062057a436c13102b63f4c3fb47b18886208a047c14f06da023c05a458d83ce07944c144b7910629fa225c5e10b1a34f21fac3dd0896113c25b8fba871f173c2a987ed071e22dc3d8886c817f0acc1fa84a9017e00621ebc8c507ae2eea462cbbb0cda2cc234cc6eb0bb21a62184c6eb1cbe0c2434cc2e70d31188e3119068886b009421a48c186ea38c45d748ad8f56490456548958f7208c466d4883940a298219bc3371d79092e12593329103283c6c989ba817f02fc254487f82ca4682201c53d080521f672c86a0832f065c3758a3c90e3277c31089c490bb314c4ec485996761ed42eb8b5e906b4c7c4fd481f829e2e543be48018fbe0a8415286bb03751fe602c8aa28fbb1f7401b47f381fa360a3f3c0310fbb0dcc1e747a798161e023ccd0af15751e064c287a08ed319a4897471f8e421c7c41147518afe15ec433859b104d1cde1888eaa8ddf20d453044cd943e133450d46e9898e18c2222c4451462274a124c6cd1529087e124821e8dc736d454a46d993b2362454541518f1205422c8c36b0b211b063078ad48d6714fc7284699947a065466d41e98026154c3f681e889fb24344f644b1806606ba184c53f07ba25a2182c3930a360f7c7488298844700045b04213844a1922105c975186d068e3c887ca831f179c55c412387a2144a068c7750b2a139c60640a994e233f4530409580022f7202ece7303461aac25883fc8097012c2d285a31055012e3d287a1062e1c8c4154029804e42045cc400181522a9c0008b730f1e0c243d288a309fa0252000cb730f1e0c243d288a3037a0c145b982130f1e0c243d284870d6608644578277101a21944b3804b06b6017401480010445012e5b9878f06121e9435988af234a44540b4857100531acc5b9821304321e3c18487a5090e20ac446882710e2203443288af04ee063c61691b7009603440148123041513f6182878f04ee1acc5b983090f4a084c2438967043218cc451828d09fa360c02ec6b316e6084c10c878f06121e94243869900b91ace18488a319711a665b9878f06121e9445786b281532dcc184804d0152177a105c20b2349177e5388f03149d02a64518b730d321b043c783090f4a0c1410984871646086400f895b104e18cc27c8d83144e02a42ef87268d831a643f589210d822a6c34c87eb20591b064518b23009a29c4054cb730f1e0c2410987a50b4a02a4457878f0d6709dc35989668d730f7428d46b38ae2219c0b491708d33013434c45df91461e3c13b85df18351a6e25f87148d332dcc53f8e4d14e114ae2958c088d1f16945bb468d8fe20b6232fc3d11fea1462312c30316ed14ae2c9851c8a1301fc17344d38bd2197a267c27d112109be13787b2898701cc28c443d8e3e2eb2216ca77057e1fca20fc90502190fd63738f4087c30afc1d843c18a2e144c03d8acb15c50db60a780b28577) (q (ReplayFast.packedGroup 6 0xa6c69e82b3021a016403a801914fe29842ca8f611336267c4828911126e313c1dd826285371b8415982ee848b199c1548a7109ce0acc15a841e80ef01644e480770f721c5c12281e30ca5091614d82f0818f0ecc2898b330a35022e03b879f00ea02a469e89c9154e022c55c899911a2189c3b082a90b261ebc2ec85d701ce19e41db83b9018e22a43ee84c909c6155c0e9c2b50cbd031e53880c504a215e2045c0770116336c2ec80e7065e1ed433c822505ee12c4005408b80ee1e7c03a80a9055e0b5415a862714e20aa43d98de119d20ddc04540a98fc2014a045caa70f261e7c03a856b151635944fa8a2714762ff453f8a95194e147453080a9018e13b464d808b121e091471e81d3101114761f58da3219a29821bbc557102e0b3c28e42d58d861e1c159855717d10b3e8038ff50cf1087613f897b043a25fc40c897511a21e6c18082cf05aa2fe431a838b04c20dda31ac57f0c6a15f21bbc97511a224f43aa837681b725ec10e897f103225d4468893d12e6053c06d838906020ddc433889105aa09fc3aac80708b215fc2be85e90bca1e7456d437792fa24dc4ba883112ba209c1bb871b08aa1d5438047c390e2271a091ccdb02450c463b683110e6e0a343e18e6287db363c3948737029a25641ab835507da00ba42ac76b236235546088bdf0432363a423c47f0c76208c07d831105191bbe8008e788d3f0cb4748872f125d0c1628d830507be1a7c98345af8626305c3bc8d170b5e16b44b98b970e42265410a8ad917ae0d5437745dd9d2609ec2ee41678d8a09e47a4818502ce42ac7318dc71f6920b636290ab0336063413d87c51f6a200c1d186a6904b06f416547ed80ce02323f4c66f0ce619c4107919321ce0a823edcca908fe208a3c4d2ff070b3fac4f0420986a63dc41c2886115b208244d8469d829e316432085e10d390c961c983df06491dfe33592468ed31ee43afc2f103ee336a39cc27b100d1bbe37785f115791bbe4ba897316e6265441287c68ddb3dd469c41db8fca3dd45d481da8dd31f946dc87e522251b7e12188b88673164c28983388dab39e486b81fb1a71039e2ec80e68d6b04140044681826e1ad22b0cc8300d21a0443b450183423cc204ec76d114637545a9893d0ed62c742b0850118923a8404e8c45061e363a280c5011e7a3c722b0cc910d0e063478e448398923cf428384830786208c403827b1ba9048e091856082ab1bac0aa46cf80e6468416546c78246468a34dcf09101119961538b8712c63c1a32ac1af0c9b199417c460597161dda2eec4f112cd1746366913716d63cac676812b117109065bd91a2846b2dac588406f80de1ff207cc0f90639071e33282f082331f8c534824100a61f6c3af806e81e70bf413b899b133226844528b97115e206460d828d0eee0b7c1f483891dfa0e1c0e380f3046a046444c45a98ef225cc3c48b89147e2b6a2b1ca5314a2305c50c42278bc234f485282268213008c29e81088ac3144c28b83d9242115764be89370756376c45c45538d962e720f2c79712ce09fc0f244978d562f0c404445b9c7e145c3368072886f24a45f1442988aa15d21f8c86100790f9e39c8a42817302e403a436f8a36015c1b743ab92fa24dc4b989951601066e3628fb91df631120cad0030e922a4a096c42b0a2e04b428c4155832a28f2096c4970bba041c57e40df944e02e654a842d0336015455382b302aa283c33a879f01be02e45308553050619dc1f3812d0bc210dc1f88a3b0756145c1fb8a7107f60d343678654825b0154216855301be2a9c1598155141e066c05c86750cee0f9c530845b16c604b451d8a710dde0fdc15a83f11376276428983bb19fa391c21443e7954e298480586ef07cd116e141879f16c6198c37783f10a2e01cc90783fb06e600dc0ad8ce4886f19dc33a8055154e0c4c2a982830f3e17841f3866307e2145c289864d241e0fec1ec834d06e6009c5e780370dd207dc38b869a87e3164c84085bb1d723a0c3bf898687cf1e24062900b00a229c428b84ed0b26116c75c40b980aa2a9c0aa8a0f0aa60a0c05d8bd30cee2f444858675006e0ad490686631aee3a6405c83e6875716ec93584370c9a499a0cdc2b3152a015455380df130a34944c6893f23e9037e159842d152a01545538155141e157433480df14e20c4c2a98789056a26ec4ec8a9b0ac20fc41d5894b03350eae0a1835707550fc61898789131a266c75c87a30972169438f419b914a24440cd8dfb14e5066e4ec8cc51c8a015c51d8875051a30ec5ab83f10c09037e02a8aa703360554507855d14e20c4c2a982830b26174475c864f131a261c2f085f71296265415a8a6115362c6c06f8b3d1ca221d22aec5530b7649ac3b48e3f0cda402a25ccb551a9e20ba216ca4f021b0aa408643e19e3629821cbc3c90daa1a0a086c10d00aa2a9c27c82b307c20e5a20fcb5b13e90e5e53889f5055e2ff40338a2717622d3a067c5f7132a232c5c480b50af22184067438f80aa456a191c45d1db90a6e14d82f684c718dc20584cb189a33ea115c083006d04866ba8280821b0ad46ca82a9021a0134538878d09f227d409089ba83d3107c4cd410d855229fc55384f9056607a44c6890507c204320f4c2b304560ad40f4422b94fe1e7c27c842d0b52199c337878083d329fc55385a90f3e13e421687a505f6) (ReplayFast.packedGroup 6 0x15450780bf13ea09dc1b340bf8552013c0a0810d154a0154507852114e2139c2ca806397fa27d46ff806704ee384a027c04f0552015454a82b322b6016402a804d211a446465a80631549013e1598059055202fc20c86a300aa034c55391cd0a820ad4027839f010e0aa40a08055141e289c5fe89f513b2364c772836c81a702fc20c86a300b20aa415a813b149d02fe52782b3055202fc35180d300aa2a940a0810b22ee013453885992501034e02c82a90216015450782b3056a0064254813b1cc102fe02c82a901a602fc51d40d38566044c02c82b30d46150415480550fc20ad448c8e250bb20b3c28c83bb055201545a88a0e80b30ad402c82a902820154069804d030e29c2069c2a902160154483405985660ad402c408b9aea05ca02cca27055227d40a08a61140a022c02c89d88117050402a8a0f154e495c6cd888080b32984154801901a60154507804d14e201643cd84ed01163c8454540d382260aa4085804d01a607ac40b40d381fe1b740a082a900aa06dc3f080d30b26298450281e881ff0134154810b01fe07ae3f08a6e81ff0aa402a866f036e03fc3ae90651d46199c712859303d3289c15489f500aa283c0a08a8b17fa27640a78923060e18ea0e9ce9b144106de0268a71154a042c25b81410b320154507878f144e0c0c63c814f17f905ce3a885970af5055e381858d0e0105060858a7e80b3042c53f8a9514c228ec0268a711e76244c4a684ed00aa283c3cd887513b227d47908a8b0cd201645ce413b8a82013c1cf8087144e042c02a8a0f14fe27645fe8a3b13ea0db442b8001154a1f8427b83d70de504b64e989b506da28d2085c2b30215044e55380550d11042e1548055071d02ee0b982d6815337640f5408b8aae1b9c1fa40859ec2298203bca190b2a287a02ac0850b860acc02a407580420414085405580ea0dd40428077015201543f08ac918ca336c39a84c70d020cbc3d4803680ab02a403b8075055e015421a80bb0552022a05dc3751cf22ebc08381330542093c0dd866f040102a603b8075055e015404280e7086a19dc33982a901162ebc12a81070011022e089834a80ef022c33b808500ea022c33a807706ea0abc02a81410cde19a4154842b025a331428d8557155e3e6c0dd868b1181022e0458075010a01dc1ba82af00aa0aa415a842b025a331428d8783076630143ec820f1169022e03a83750ce6022c150809f19ea2bac08282550011022e03a807706ea0abc04282a9056a10ac0458cc50149022e9a0813b21ad01de1ba8055010a1f845648c6505aa1cd435b875d116a0a440db90ca80eb02140548aa5055201dc045866f0ce201d40a081d31aee02ec73f87b8817702ec0548aa50552022c159807514e219bc02c8aa702ae29840e980571ec2266c45282fb151627d462b89d883a7021428b851b0f0637820a0c55b057501d60548aa5010a022c337805902ae298403a8a7f19b6081c2c98aa714e20b340a041578152021403b808b0ce219bc03a854123262c6c29b90cb1aa105062f384ed0f263d844cf88cf0aea15e449b85870c7618dc0768d5b08ea38d2063cf970a35022e04281410a8202a455280770176022c3c187348117021415486790116031c198911682830acc0548aa500ea01dc05d8157010a0abc1548a71154e1e4c0cf82b503a619d40a082ef19b6145c28980571aee483c90a86631a86295417d834d05d245ec459899b0e8222944a583c713ea2a2c62b89c7139a36744d141d3810a0aa433c83b3009e022c2894157810a0abc15482b30aae067c09180210282074c33c4141865e1cc40fb8231049609ca05dc0a9154a02141548667017602fc2ab86e7119902ee042866707ae0acc05486670cd201d45388d3d14c213b432840778cda19cc0548075154e29c453f85e7055e289c0bc80a9154a2a9c538879301be01dc0a080ba80ef2664418867700ed050619882eb02660a8206fc677157102ee33b80a9154a01d45388aa70f262ae453f8999134220c440c807705f605ec17c834d1a422ff203bc08501ce1ee4674807681530abc05440b98cea482a054c0a914e22a9c3c98d65144e29fc2cc82b51376053c31d893316e6302416240a98152390415780df058902a633d8a71154e1e4c3b98d95017202a453082a913ea18f45618987132a3d8433787f88153365415780a88173365433d8085055e0ad405d82b3003218e4054c0b9058902161318085057e05043cf8075055e0aa45388a4f144e2ff44fa8a7f11060cd2042c0850cd207a2042c79f00ea0aa415f8a71010a0a6c0ab89c90151055e042854b05360afc33b86751216464c906840502ae00c41b980d915d5055e3cf8075006e18b43f0902c810b07a40ab808483d31e7c03a82a9057e29c44e48245015302a45538a7f0bce07a455c4245857e0912042c2a905661e7c03a82b5057e19bc17786770cea1e0c8c987b511aa0cc45858085238e0bac17682a11e1e1c520abc79f00ea0afc38b83970f563e0446b81570e1a3a221cbc39704de19bc3c182ee872f0afc1cb82458f9a091455343978f3e01d44e482b3057e29c416a8aa714fe179c55c899b127e2a2c52789d9072e28ea122c245149d0dde2ca8a7e85df19dc33a91932496483216ac7e104de02a2131c42d154907a60f48a4e848b0434157807514e213e412282b50dc2))) (q (ReplayFast.packedGroup 6 0x2f2c42d89371536298453f8a8b144e12dc4dd84ed1e721c7438d814f0296203431f8cd5108a3ea4210803a88eb02341528a4f0f7a10442238377149e08143ba897d126e25cc5e5897516a614141538a6114fe0df44dd422b8cde199c8bf408da11a38443ef90730455010e25184ed07fe237447088ef10a6023402185790aee1e5c23a845c85b720c4468876f0eda1c1416d857c84c30984645456b8c460c1c29f8677160e2b9409187310ed108de11b91348ad31d145a14567862a2b622b2c277124d0976368825c8ac719cc3b0405d8d920172025c78d009505462f6815088074354201455b804a32fa2abc7e510b104661ba81188a9715ac31845478ad618b2004c56b001109b62b5826c801715ac00540e98ad603a2237c56b08dd03962b580e48a83163c538452d8b1629c2293d00b14e111a62348a708a43172c53840d781ae29c206ec0dd14e114762e28a7088cb119453845158b9229c227bc61d14e1138e3068a7089bb182453844b98c0e29c2254c5c114e111b62df8a7088d716f453844678b7629c2230c46b14e110de30c8a70886b1184538442d88da29c220fc46714e10fee3cf89ef1a110e763cf89ef0f490d963cf89ef181105de5da839d06ca0aac15082f902ee093c0dd88bd1e8a01321fac7930b8d00ae2cf802a81eb1e3407a40c38f16030a0abc79702ad0176002805c87cf1e2c2d740b58f2602d21ebc7910a8d0f5649790b0873f1e4c25c42cb93de0b2a1cbc36b086d0e3e26e84e283c30784090436d8f1e1892014c55100510c161c9830486cf1e4c5aa434b804a3a9a19cc1590a59075637281d4866b15442c143078bae359a049c7e3012507360e6824485df1a7c4f742ed938627ba175c58914e10ba63ae9064808f1b2c64083f712e62f2c7c480470e9a1d3c42742d78f2a1f2a009c01310490b5600986ce8597004c2b1420580260812162c01310f90afe009886c8407004c10142bb80260f5215ac01322950ace0099298855f004c7b342a9802643b214dc013228909ce00982ca84c7004c3fb424b8026276a122c013150108c60098a28841f004c3fd4201802615920fcc0130fe907c600987fc83d7004c2b341e98026298a0edc0130ad1075e0098a5083a7004c4fb41c7802626f20dbc0130ded06c60098a8c835b004c378418780262ac20afc66f1f7904ee5eb86a5105d04ce6a284ed008a010c6b1406f87f201bc164409fa342027a089ca7903a6190204fd1a316e2146203ac5170a3614fc7b1406f97861d4a026c08306ea0134037803100ea0a8404f824f03720bc417c8679020a002a03ac06f006a020c1ba804d13de1954127825303f2435c2f08075232643fc04d852f0c220ecc090833902261e9c04189bf1506316451582ab22fe2c12089c9ef05460a940ee897516e61e0454789dd145626fc6948a8280eb004c5518013010601bc026803506ea195412990d7118a45fc03a864b0c8a1784127808713de044c153851511820bec0994113802601bc041804d006a0dd432a825321ae23148bf80750fd6192c32285e1010e27bc089911f05e60fec17d8517026706c468b856f14c901d6018803506ea013463f909b04a61952037c04d06ea01bc03a817b030d044e0098083229901d61e78133038d01be0418375009a0a8403781b3035a0f3c12a867900ea002a037c01306ea0a84041817903761aec8bf806f0546452a041c375036e0a840418cf51cf2093c0f58013036e0dd4150808319ea39e41278d0b01762ebc55289ef03660a940eb82ab04aa1a840378aa3006e1d0426384c50a7604ec1ee81da81070dd40db82a1010605dc12782ed079d020e3338013009a0dd417c8255022604140058051010608bc39e849913d60bec552851b03d1020e1ba82f9020a0bec0db82a1154a020c0f981b3054a0aac12a834b00de00dc3a084c7098a14ec0af815503b7004c6968aa282bf01340ed408380260dd417c810505f606dc1508aa5009a020c0f8866704aa044c005901b2136014486b815f0c8a192c28b81e883b7076c09041f186ea01340198035022607ae33381ba81070dd417c82a1009a020c08981eb006a38440dd408384aa020c57f41eb80260dd4150901b2136435c1ce870e836f0dd402681b70c9a0bc20dbc013009a0dd4336813304a631fc64c82f3073a0bec86b85e103e2021c55287bd13de1ff4322864b0c2206dc15283fb15462e14208877912ea25cc5b98bcb0f4a149c1f341b7802601340db92d11c7e07a655181db8ef225d45b985de836f004c0188087009a29c44f790750596468c551877912ea25cc5b98bcb0f4a35141f34133879e08040108132830f227c0894141975e258c7e4413b8ef225d45b9804d10921bd2090c0131545044e17886b505f101be00987d900de1f7a086c5030a0a019474e410b809a29c446885750af22dcc0858781215e259c0248a2513722a7c5d18fb714f90126024845908aa0482085c01314222fec54e40ff8bc22a9c858899b172e077206cc51905320ecc0ba919281a7018c8e3900b01b200dc1b882a1221a06e412781af01a63b4c29a40d3802600dc316853d1d32191c41c82ca80c705e402cd0f9054101561c987b6809f1bb40ed4013855e013c27c814100b20aa40098a710b2a139c02a8063141d02fe3eb8ccb1a71016602c804f09f20a6c15982b50552) (q (ReplayFast.packedGroup 6 0x1784175852d026a45e428d848b16be3e5c3dc43958a3a0e54808449d8cd201e2230c6750a4e0bda203c02707b7035c29643bd88c20dee26e82ea8613107c17541f381ae15020cbc4ed0f263d843528b7f1f1638ac596415588ce1c2203cc0790d3219b435c866b241e0b9c3dc82fb0dd60f74350817d080e015c0908c3d13e901e633381f3032e0c2403c870902422a9c4f7877912e6265425b8ab880f30ef472880570cda19ac028837b21020554112822f0e2e0bdc0cb807915490dee33381f3032e0c2409083dd06f50ef60cb83090cce07cc1ee855102420dee1bd81550ef22a9c4b98995044e0ef21bdc59302421c5c3bc8aa712ea25cc5b98995196245541de419787ba065c595851b072227aa184c4470cce07cc128812113ea111c0268a9b1c2e17ac5b041f386121acc595853f07ba19b433592171cb6164c0288405242a14d42f081f306f62a9c954910d1a710dee4f7837f0f8e26645b98aa50c9e46b417d836305e507ce29f866d0d6619ac90a85350bc20c2459583dd1cb6164c4f781f306fe319c3e341f38a7e19b4359866b242a14d455381f31a71078e3c883db09b61274228846506f6078c383866d12aa13844ce8a1c86f70dec17c44ab88da0baa0e1c5931d9211b2016c02d095e12ac61d86af0e0e08f40b5830306a6069c0e1838689ef19b490b44e18a4e14b226bc16d19f21aba262c4cf225512a635283d688d711ac2548026898745e429644c18016014225dc4eb09d20bac2288707047a05ac2ce44a389ba1972246c46d17790ed61da8db089031784296446f8a7e2f8420084c28873464c0f990d8884315346e0441d97c249246e1441b869a0bc211fd0b90f6a145457240a9847e02a213ac52104e9105629391c6881f013433390d706124a542628fbc827726545c4813a881b007c395437b8cda149a1b4c45105d50b46335852684d71e44651874b04d509d628a802684d72f5c5c98abc84c300c405d84b084b30cb47c68b8712c60a641529000800b2af447787910e0e308400283a918761abc364880884af1e445eb8b1284a713dc21b803684571ed43d9851516bd08762d584e083e30da489841db826e0392056c5430a7635dc20680ac83830bac8fd8540837f374465e8eb10a5905763398438828b15645cc412d879e231429640e18fd219cc88e8671086e149c3ee40bf956a026c35e408b93ea1c5c8bf8b25144e17bc032808b030e111c15389bb096e29fc09083810ef62e8c4b9897d0b2a1082032c08b0e2e27d4223806504660dec15382a5017e17bc06d812101c21d0412b825305460a847c68a27010e24bc53f8a9b13762a545458a0f13b2053c61b89470e3a25d44be897f1062216c40c80b303820e2c1c6835105a20c044c1870681c31c5c05f80db024217bc153837b054a00640d68233030e111c3ef87d90bc21f94513812d0542021c29785310a9e28ec3be897512f625f45a9894d10b624dc54d815d152a15a40a283b31f3619e4012817b04ea03820a2c5130a32164c66d8057040e120420a412d8bc20a9c0da867907720ecc0908a27030e1c5c3be897d126e04b43dc85931c3d04b651387171d221ebc24e8113099618fc53f40db86f600c401a84470eb619dc33a91930542093c7c6871508de008c24680e50f720a548e340bfa2fe24641358611017d019604589f500ca2a94032917f1a7204b453a8187088e051486b9121141e036c0908a27149e167c1b641459a7201948bf812d0eb22b7c79880a3054a06ec0068a56825b246405fc2a303e1019669c81870e2e111c64481d5144e048405f87410eca127c26284bb098205142f7806520d214cc29d8a3b010e04b466d93070f72127417d83bb054a21744bd897f129a20645458a951f6a044c4ec86a9037e0e32096ca3b0242289c0c38717004a0cf498382a50b26143442e829912ea25ec4be817d127a253442d8937152a1a9c0ed812d14f1076e08986870836107432080b3136501965278121144e061c3ba897512fa25fc5a989371032057420c8a8b02263fb454d89bb14fe1c6c2ca864115c201947d4415d82ba293a0a2c4c5013614ea05fc1211a72111c3ef809320ca02fc04d8dc30a72293c0f6897516a6057205fcd390e2e075415280be822726ec0a78a7e817f1f7c832849f21ae24bc6448093069a02fc0908a27030e147c38b8447035a00640a29069080a293c3ba825909ce25f44bf84c9156e24dc40c84cb09ae3ee498385930bb6044c6488cc901d600848ea803f033a059474e41459476061c38b885d12fe20644be893710b6283c4ec89bb14fe0044047881f189605120eacd39088e24640ea86750cee0d248c991c7100214ec09a906506ea1f4425e80e500421c420eac1d515be3cc41528677037507565348d390fbe419433b8675232614ec29a8405054e076a06dc677067102364ec86d71475022e33786a3088e1ef4115808d069a0dac8328375093e1d74881892f0242103c54d8a6114fe289c25b8a0f09da199c545871d0e36022c51d81d5040a27643ba8ab712e625fc13f827d043a2f2c40c80db202e3c641308386811713b41cd86d112ea25cc55b88d11796133c13f84791cca2fe4045440fa0ca4234207408d845611d4046812088eb1f8c5f2408d84561c5c4fa866f0cce11d42ab84f9011a0a941028447054e1df44b9897d0843) (ReplayFast.packedGroup 6 0x3fc29a415f83ea240c2588008811f173c18380270a7e023c07640b1809202c402a815f0bae144428681db854a00640c841bf950a28b454889c113be162c69441bb94b2162c20541919b5a2d040d6415f81620f9203ac075154d02c602481210b9e154405880ed0b020a94102844e81db07040df8512816301242e785510d8e01fc014808f83ea240c25881af25d2002426c84a280930a9c024408d8eda1dbc2be4049811a01241778cdb0e6219dc1c985cf03aa19d40f5809e811b012416982ef0b9e083a019c1db01ca14ec019815e80930a9c17783930092080c0908283011a022c14c817d0e65023609082ef0726080c2e7859300ae143404682a514fe289c3be897d10b626ec5d18cdd0bc2021c29a408d82420bbc1c980490406173c3be897312ea336c103851d0b260a0c1528b4114fe2a6c3cb808d141e298427685e3099e042a046ccdb01ce23043d481ba80930a9c17783930bae3e6c17785cf02420e4c66d82a5088a1df44b98995040e176428e85930092146414c81eb02fa064428f808f069609840468576811f25fc40c897d10b625cc4ca8975127a111405887c301da290451689c1142a2e8c2f485e5011d03b6497897d126e25cc4ca8975127a2dbc2f38ddb0756479c4ff90d10d4a1f1c6d9863b1b1630940a589a8816324bc53e8a85143e26cc53c89d1140e15bc1b38c4506a6323c2428b9305720c046c5408d853206441a5839904c219c4923834d06e202c429d85e1011a2dbc2c6408d94fa068c542404985de173c1c98cdb054a081c28e85930092023428685d90a3a039c8d083b70a6614dc865829d00160bca046c2ef0a3a173c0468aa680930484222877d12fa24dc4b98bcb12f625344ba88d105062d041e385890b16102c31d84ed1e32105c4b8811b0f2e27e409985750af2115402480ed101a133c7be458d945a2e8c4e0458b8bc6179c53343c7863e0f1a2c4ca3514b63cec54342ef85de161e6bf87b91a8601fc14c82a50cee1d5a177c12105de12847db87b904060a9c3be897d10b629fc7cb851b00ae0a9451389bb1476217c4ec45839b463ce22bdc20316061df22bbc00b0cf10f562f383d48adf3ed453c408d824202343be8973132a14e65138a7f0a13188450744db8cba1784247caa70917283c5ed925688d312441c7444f8efa25cc4ca8305154d0236152808c860b122c51342ef8f6e1ee41828f9705dd0c163db820f154e289c22781210f720c14101877d12e62654234848b94c217dc8e144698f720c1404084691ec6146c8d0867308e30dfc0424469801a39fc00580311a1612c2227c1210f720c14101877d12e626544bd894d01021edc22784691ec6146c88381c1234214b42478fe1006611c2234c3b905d6150409b9004889f1ee418280810f6e113c7b1851b220e46841758b0f1f1a19cc1a6837f194635f2227c7b9060a02043db800d1cfe0dec0d78b49044a0bac325864886f711a41bd43058a120c12202cb6f1e36296202ac20f00a9075633780db81b60752069c53f0cea0d249069193080a034c8e381db0a6910ce15382a5003214fc31186bf09be06b46d68c5b0a222df433c4325864a3a420bcc8c11cf20dd467a824f1a15026618386230a7e1cec83285170d8e0894114809902f21f3c12d8d38880319d41a4829881b314fc06c8b3887db188c3d48b071a724494943419d8ce6067206ccb4101b10f9610787b6872b07ac28b43638f6e2c2c19681c08677083c5f842ef8a2614f41074271846228841cd8a1684d304ac7ee41ab826a35dc2a0852d0916441a09ac5170a36192c24582ea820728e451283ed14f904063d990b50f69031e05b81870efa25d449e8a8b088e1a0c38b917f218217bc52789f509ce3a044dd40b7830e29fc51d8a8b152a26ec58b8fb5088e1df44b98bcb1e76298454d8a8b0e3a053c4bd894d0ad21c6c3cb897f103225f449b885b0116062c0c280b70b36052c34e85e9092d02de413882b10ce226c448828504c902b639d80ac81330c1c3f1862309be14fc04c82a5016d02660908cab035a14fc29a853307d6061c18387e30c46137c3f28099050601f400c829d089e01943ef83bb0e821ddc4ba897b127a253434186a7150d026629f85350a66100490a802100ae111c4fa8b3d0206026421980090202283a05bc021026a031c29a80b7167904d6200865f002e25ba081c277040a37fc48e40c78f9e34e41348271018e07bc33c40c79a721f4c3e781ab04e219e2056c02719b6145c08787b880eb2dbc28e82ef00ea2d7c193833b13e21f2c3e485e105d614b4245841f207e144c28d837f015a12da03ac0750f9627c41ca8b6f0a3a1ee41b180c71a861cbc06b83e4818f068c54d407596de14743dc85e10bda0bac2968075097e12dc09a82e70206031a09ac51d0a5a0bac1778ce91cde2c3c289851b0a8604d46bb8f8d13e240fc05692b6897f14746a18d7f02060ed6737851a80eb14743dc852d05d60ed46a18d7f085a035c08189f100ea45ea1dac48f076a12fc95b8cab096d12fe3c88a5f0a7e14ca1cacb6f0a3a14b43e581a313e2035c1ca4363869a2dbc177851d0bc21f2c0d189f1064e0d8c25f81f3072b350c54d42ef8a3a1ef410787b70f660bec1ca85e10f961db417789f11bc209bc6b5862a872b1ecc3db822f05d6338c29641358a3a0d341ca89f10f96))))) (q (q (q (ReplayFast.packedGroup 6 0x206c18240a5874e00cc6bb85cf0a5a178403dc81b246900c62e785510a260f441ec83a70b022b94052822100f601cc0f980ad0062057c26c84dd017a1972052c51307b2076c6bb81f2801b04840068669014a00343338aa70163206c4978135256d029600685cf014a155422d40a5801a199c2e78033014a02c43968d7f065e2b9419883df0f0a04fc28d40b1903611c455340a593ae173c0528d7f0f7202c4042c0d705cd003600685550b9e1be42898e6f010a09040e040858b9e00342aa86f901d2057404283c11c9102161018aa706fe2f6c04240e98b9e00342aa85131cde1be4104854109c6137401b837100622b941e98073036a494202ac76d123a18aa018c7b9042606ba006c1630066173c0068cd300623e6c28d40318066058c0068cd3021e3fd41f1815a801b04f40b1805504061dd44b989950b9e37346a18023004206ac02b851b0a2e420c32c800d022a03a401881ff11661d0455389f11ec21f2450d8353140506ae09e816300aa080c019877512e6265455381ab0bee48d20d5d32713d2286c0dd8a0282b72a9c01985cf02c6056c09e805504061dd44b98bcb132a3c6c67e866f13fe0fdc921415ba64e27a450d8a0305fa35aa02ac5cf0066056c0d58cd315961ecc7cd851b220e01520d5c10f020a146c737854082b7173c6e681ab1cde12fc0ad41ab83820bac325851682c700cc09e816304061dd44b9866f154e29845e58da319f904fe39a85cf0cb2195c32587b906622b946bb850f167a198c5e48463006e0dcc09f41638e6a173c05281631a8504f610180330eea25cc5e5899512ea06ac09e81d4835708e40d582418406113a0d5c5cf0066389432581ab016108e610180330eea25cc5e5899512ea173c11c87b9014a04f64fa8aa714c21e4c2fb8f611e4a33f427686a5147638ac1f78e3d027a26ea11ccce90b9e00cc11c80a50f5a2b946f084950a3635dc80387e720e219842a58035079e08ee1a6807e847308e401284990a3635dc80384408473009c11282f7035e12c46bb908300160dea114c79b141d088639a8145115a42ea104ce7105d507ce57280ad1d0a1ee20f7c51703b735dc0ed810f065e401c09141db9a8607f4010812283ab173c28983a7037f35dc04741bb85fa2472055cce9015506ae17581759aee0ed20b1c1f301ae39bc0add1070a59031e047851a816314b40479106814b173c57281ab16163a3c736854080ab35dc2964033854e00ca024ca8506a6281a019c0491d22175c192812100aa111c052830700661afc51380c70776056a052ca2700920154052811302420124748832500aa111c052816303221df40588a7f12fa25fc40c893712e62f2c20c847305f60e34530823909da09a42f1817483230a9410240b18242012417d8055014a02c20b1c04900aa029474885d7064a04840f58241151619dc141808b0af60eec15940a59d22175c19f87e30bde126424a84030262058c33086150c2e446c83a80a5242a146a0baccd51a9101560248e9100aa0f642eb815b852a146a019c33f065a19dc33a8349232600cc8e3409792e625fc4ca8819070e0e2420b815b06ce2dbc3e587c9136629e4519844302921b4404b882281db25d44b9897f115e265440c8387071203b40add0f7138103b63e587c91726047411d8603029e053410489a680ab01540248e91064a0cb40908aa70406083c3be8973132a14e42eb8363212e432202ac049067e0cf401480ed00aa01241968135944e042e91c8aa681ff4b6c55340ed80923a442eb832504060cfc19681210a7a144c5e8849102b6136a02ac049064a080c090877d12e6265402a807f87c22a9a02ace910bae0cb402a807f038224bc23291a10ce64ae2058d19914fd01fe74885d7065a107c0e0805480fb03b428b40558bae146c09a849921910126153805505a6012403e85cf19b6175c1c987ab054a19bc00c807f03aa06b4200822101fe02c415d850b089902c67dd84bd016103fe26f903501631d6438a4099937612dc5d1407f824201f42e7839300aa19bc66d82a503ba25f449b8973132a25d446882d30f5619dc2ec851d0b26012406981bb037e13b43c985f701b215d43a084510e2a0884200407d8b0e015602481210942015403e8559057a22ec0be8519077608148ba405580aa3edc250844700920484141807f01160a640be82a5040a02642c98cdb0bae10cc62289b5144241f453c4099894201fc15282990f7205d43ab407f80aa1284024807f0bae14442868fb703b501fe02a84a100921edc3dc80990f7212841528a8b144e1c5c090805509423edc0bc8b41030e1df44ba893d0d060eec6228a7f035a00644b98bcb088e012420c828300fe1cec24a844918b60fac8d08f3902ca27340c480b080ff061c3be8a7f035a25f449b8973179625d420c8283040e01fc43f80b1830e24f4341844709f202c4530892f088e13b42f1810a8163165c2cd801f11b20f3453083a31e7101fe00c8c5b099626ec0a788830c7d015615380b119b6012402a807f041e428206ccf610f8e179c52c40b18092015403f83e4811f15046e8852c80ff173c2a8851680ab01fc024805501620c1c152808f0a22006429f8190811f0f9403fc07f009202c418380270a7e04842e785810d8e2a9c2b1808f0f26057c5e882a517a600dc0da81ef01b21ee4114825b053a) (q (ReplayFast.packedGroup 6 0x2dbc1a680210ebe02940f74021860e2b9429f803305e205ec091802100e619e4437865e80e72e6c59c406380621e4c019800d001610643bc897512e6265420280d9012e018c12387c50ef225f449b8973179626544ba88d111461e4c1668073017e286c52f8a5b1c3a0d9c254874914ba2af441986710ce600e4060876f10ce3aec0c2884707060a2a060c8d11c7a134205fc2470f8a2f2c4ca88d10f2613b467e8269171202f641988df01523e2c055ce3d0bb902a600183a91af101ce12387c513d227cc6a387490f2613b40cb800300e5025e3c9899501b2091c3e28bcb11a2287c52c89ed06ce13b467e8e3d171220cc46f80970cde177453d4097848e0b3453e831f052e19cc1ff8671007201ce22c8d788063002c00680330a3a018c05280310a7e396c0df851680630034005851d014a018c27c879f00621de44ba897312fa25fc4518995126e20640398035012e0d343e581a317ea18bc1888417061e16e2052c14515ca0f9204bc0630a3a00cc04b8ae506620f640a2851b1aee401c09640978a3a0f9203dc0d705e501ce01989f4806b003453f40318a3a00cc1f2832f15ca0f64113400b954e002c0188035006600345078231048a074c0ec8e6100ab0ac40e340358062002c019800d006a01544fe827112e6265492b4055806600340058031006a01543bc8973132a142201ac7930bce4c9450f8a0713da012401a82fd0eee25d445782e10ae6355a018c00b006200cc00684f90f3e147403d85e100e6025c0e3823103a606c45078245029e0bf46c988c3118e229449b8c1f197206342dc4097806600c4005877912e6265428e807b0bc248d2039c51d1cae25ac73781c080ab287c50380350c09002e0058aa68077165c23e400b80160034031403594f21b44519400b8242206c01880350a86002c02a87930f960d346e18ab5017e44e201ac00b0066003402a879300621de44b9897d132a24dc3e5834d14fe02a401a8d77026e151c24f807300762a2a039c793142e28e44d584a918b2053c47b85971f2900ee019877912fa216c3c98973132a1f2c352897f103224dc4ba893d059a13e43688db3007602943c980330ef225cc4ca87cb069a145c04b852f054206cc139403585f205ec86583cf006a151a01dcdb30f2627cc4f189a50952052c0a7883f104600ec31f8fed00e502a60188033001a015400587930ef225cc4ca87c70f960d3453f897d0d4a24dc16687e91882065416391590da236cc0478097014b164c66d863b0aba081c61240978f2600343bc8973132a1f1c8ac87cb069a25fc40c897d126e25d4468893d0f3e146c1dd83b31f6a1a0c33c8185031a040c37e817b1d2e05ca047cd77011e0be40bd83ce8017003402a80310bc2179c39f8a790da21ddc4b98995012e336c2ec80e714fa029418f867919460edc1a6853b1d06028c00540a58fd219c41b883732326439204bc5e10062370c00680550bce29e439f86d1006627b453e877712ea24f43b188311146287c2fe85fb0bc21e4c16680311366029428d83bb0d063ed438b871b030a1ee417d8ddd012e1f141aa80a9157a124c38340a58eee25cc4ca897b129a25d44518a7d13da29e450f879300ae3d240528a7b18662c240098808814b1fa456e90fb0a75023e6bb803506e222a488e8fbd06622cf429d4055954e00340318055024101ce21284230d05018e107873480ab00cc00680310a3a01ec2f084f90f3e018c3b6862f0c5629fc3c88a3915121b441cd897512fa25fc451893710323aec18885b9082e395c02b83e505f60152031c00d0a3a018c28d820f1bc1018e00680310a3a018c4b583e515ca0f4c03986730839018e019851d00f617843bc8973132a1f2c1a68253086e35dc04785410a2614bc886806307720b5203dc2090a5a0bac2a181748093012450f4031954e00c403d851d017a048203dc031001a083c0528dcd0f662b2c08781050a3639bc225812100f62a9a052c0331c4900c6006820f154e04040908779006225cc28e8cdb1f0226542028225083500c6006820f1bc2146c01880c10a2500c601980a50a3a00c405285d719b600340f5820f00662b940808225061635dc17b40a5801a07ac10780330a2e144c05287b28063090401840a581562b2c0878dcc801b00cc2e7800d1f6e04642c28f5114d2334c013873b021e1a4c28d403184622a9c0e981e9141e09dc473402393d217dc41a400d801a14f4011809b0062160489d4031801a008c04d85cf0a7a144c55a83af17a21b0401b901500e606d49288371056200cc01882a9014a2a9a018c15d1781008e00690150b9e14f42898bd120e2008c2c08e3f08d219743078667082613da011c00d202a14f45e890710066173c289802300620f4407485e102422a9c05291930ce6061c24540e9886214ca052cb390a6a061c2f0848a806300cc00690150a7a2f4483880230b9e144c234865d0bc20484101848e804740546bb85cf0a7a144c5e8803108d20ecc7cd865d004605648038b3d025e0dc43318b350cf100362e7800d0aa200cc1d38031014a283c1548231154e074c0f482770f2a0bf41a982b103a6015c6bb828d1142265478d84810f950296019800d0062173c2a8851307a20e9c55380a500e619dc00685cf0aa20e9c2c0803300622a9c052807d060a266c5cb815d030e1dda052c0a5017b) (ReplayFast.packedGroup 6 0x1c0a020ca3b000e293c54d8791144e147c319879f097211b4175852d01ae037402089f50ef225ec4b9894d132a018c17387b915ca10d43338037053e2a5495b8ab904662d5c095860280c728ec527877912ea228c5a9893d15361e441018a8b07921d8c5748c27185200ec1ae8f1c808328ec24680630e2e080c54585cd07922c0a006c121154e0034036877512f62534020837f155501d61ed82e680db199c14f4063810a1232020c667001900d666c81c303320ada006c633000e1e7c10181210eea25d44bd8b53129a00d4196800d149e2a9c8b0804102fa3c1c02b81c3177a020402ac2a7001501065ef8a3a806b2a9c5f9812113ea2a2c01a8a4f09ce00ee1018ab714762f7c144825c806b27d4101877512ea228c49e8033144e28ec5278bdf0792086453082af09ca121c2b08f1c80670784527400d8406001c3ba897512e62d4c4ca800d19b211b452781c300ae08ec1cc400d800e0a9c040832d0f72002c783855b054a0672005d32f12c639fa003c121144e001c33480070082002c01a803313ea111c03c86671536283c54a89d904ee0bf455986cd123a25d402b85eb0d660942005c0070cd200cc0068041006a015453f892f13ea111c27c8a95141e2a6c51d86cb190209dc17e891d12ea25ec4bf8dbd12ce002c451894d103213d41a8834f183615a455e802f1082200c44d803b030605fc1324035800e19a40368035000e010403180790cce10644eb844700ea164c66d87af040e0fb454a8a610ef225f449b8973179625d446885e309da008c2fa863715363ea43cb842880eb001c1ee80330f72391428d83310ab201ce8038ff505a901b6003804100c6275c3d587ad1cbe39142ac817880c7001c3348a3b000e00cc02089f500aa00d4036877912ea228c03989731796018c53080e70b2601d4285883a80eb01d462c89bb0a8637e203ac5e106ea103c46482c480e71ee457283df0a360dbc0db866b0cda0dd48fb406d9476275c3d687ab0ef225cc5e5806314c21a4c28d896b0121018e2238f3b15290156333800680830104513405184f21ce2020c00d000e2a9c10789d7141e0d4c53f881b00e900c63cd80cb2375001e09080071515002e17e82770f36228c4578dbd12ce306c14683e905be13d42b980c90ae205a462c880b108a01b2003ca27006200cc006800b088e061c3bb897514fe001c3cd8040800f001c507404193ea0bf45938277088e13e445189671d76306c14684f509e60614433880b108a00ec3bc889705fa25fc40c82648077053402040318cde002c35f8a6100661de44b98007001627d4223802189da283c8a08a9a800f04840058007004215ac1838ae50a7e0fb405640219516289c0108007006210741db8be0806328ec0058375000e00840198a95006219dc05c8675054209cc0d08f27087100c6010800b152a26ec006811314fe00cc101877712fa24dc42d897b129a001c05b83bb0062178462c863f0b26108c7ce851a80630dd486b808f0e82146c35385930d39008600586bf000f04840038a60802f06147da4007801a00cc3bc89731796002c22384ed004214941f589f5007629fc4be893712ea228c20c8a8b144e008c003876d0f2e3aec54d87350cde061c54a85f5006226ec2ac8221115a3714639859319b61ebc4ec817d0c6e07dc00b84cb112a077c22640079516111c78c808709da149449e8419059a13e471e8051030e2a541fc8ab704f6254c3ff85971046063400340519c7a234420c81390cde01441028375183101463518447156e09ec6ae867306ea15fc06283ce80770484006800b040600ec2238a7f0f2e29843bb89731796111c79c8a9b0cde368a01dca2715160034005820314fe00ec530877712e62f2c2c18446807700cc006800b04061ddc4ba89731796008453f897d126e23444fa8447027219bc1ba86730ce200e41e780c500a229842768f3900462f1471e842f0afe164c1d4851b0ffe0eec411818d1f69008e0a6859b17a9008600684b680172a9c010800d0066008c11881d30362283c122879506a6002c2f387cb1336268445288191246364c02a400b801600ec29f80330046074c1188021141e0d4c3ca851d0a2e015c03185e10f96266c4528c8c80ab015412540638a3a396c1e8853f0a2e01f4902852c807700cc01181d30462008450782fd06a61e54006824503d239846ce80548047289c40d8033001a002c01080230076018c03980970f261f2c6fa8bd723ce43c41ea8a0b1a9e1b1433b877712ea25ec49e88a3129a02942c98c59134e0ac423787c3152e10ea052c6770a7e396c28b83d100ae0b549068f49037a0fac24b4097903620d2039cfc3140d018e3c985e10bce32ac9928a1f14f2281c4f6804914f61b143bb8975115e259c2b983e8807700844f8803b0016008c010881b04a6178428e8e5b07a214fc28b807d0f960d3490686770a62443416a403b8016008c28e853f0a2e00cc2968dc11aed008e019800d0042002c20c877912ea25cc4ca8bcb00761e4c011840501b2012403189fd10d6286a031c2470f8a1e4c4688df506ce280c79c84ed1c5602f201dc033001a1de44ba802112e62654457851d246a48ec3ca85e109fa133491d852d06a64caa010c021154d00c64be8937029e00ec0a58fa90c7d0086090881b006200d40058063060e2b9429f800d0066))) (q (ReplayFast.packedGroup 6 0x2af4477883309ca24f471e89670bba01441e1883d0d0602ae23d845e80c7018c513409d890a121c627406d82da069a031c03b0df618cc003879f149e2a2c530916f00c627d43bc897512e626540368f611eaa19bc0c38a95013a2d2c58480aa80db2a2c03680ad8cde061a036ca610ef225d437d86330f3e01b43c9809c80db29843bc8973179638ac4ca897511462d4c71e8b0d0cde2a543a785dd105e20a441989670ee22144241827b0fd9018e530803b00c62e340364063800e45bc5458a4f007601b43c9819100c501b6196846d091a350c39880d700da22a468984dd006d018e530877512e62f2c715899512ea23445a9893d0df62c343378a950e9e2af447780630e2e2b2c34182a501d60f2c4ec891b15b1018e53082cd177a12342c985f700fe073c09983f48077003401d8063024202b455340bf881207240ac8ac0815b151405681870ce210243399008815b289c50780ad1036323a05bc2a7137502b65ed837f141e495c2f08ac080c700ec31980070f3e018c55380ad0462075c3fc81e903a6283c64784e512d902b652789f5144e298405f80b680c72a9c09080c914c2001c5278a27007618cc3cf8a9b1516042c38e871b03222a6c5458a0f09ca24bc3ba8c97156e25cc30085ff04fa09fc4ca8c8f015a018a065c3c3157d032601d892f000e289c54d8a4f151629848b78a0f021606443ba8c97156e25d44b986010bfe09f413f893d132a1a0c64780ad87861d2c55f403b954e00340568007007601540648a27149e27d409081870eee25cc4ca897b129a25d41bf8a9b15162a5406080ff0f22328c5748b09037a2dac1ab88088193001c00680ad00760154166837f030e04845138a9b149e2a2c4fa8a950f2232543bb897512e624f44188ae9132a0ccc3b187030e022c2447940c1914624f41028a9b151627643c8871d03162ba414786871d3a01a443b4055881215143398671201100ee196800d015a151402a8717177a123416e80c10c8a00ec29983b70cf1015654d80ad001a001c02a81870ec20dfc54a8035069a0dc41b98427182a056401b845107d613642644055801a02b4060819100a903065de82dd0c8a2b0202acce900aa2a2c7fc812080ab0cb40038054815b298455380ad0f3e001c31980b913ea293c51380bf82421de44ba8b5312e6265445184e515362a2c3c8871d0e3638f45a380bf1d861584034867d052502fe3c888231e3a17dc25440bd8786014205cc121154e298405bca271536293c54582b513ea1e440de87791abe25d44bf827b05622d4c451881913762e0c03383c310ee3cf40288285159e225c2d3405580aa3c1a056c0b7177a12342c98121154e289c00382a50172001c54d8a6122de02b42fb865b0ef102de0908aa7144e001c15280b701730d347c690010cc902de38b80ad800e2a6c5278a8b14c21e44152820513b21dd464b8c4512ea25cc4bf8601031224f45a989951032309c6518ec50c8500360908aa7001a289a04bc4e3006d02463198603238501ee273825e80f318048e1406d88da12ac20f842d15ca009c27080d703f9003600686690f3e001c319800d0df601ec507810b0f2a28ec52781ed12e626545c98c8f12fe20641018c97151601b428f809100f20d9c08f846d00820e2420f8dff0e164c1a048c3591a6101b651d8a4f03da25fc40c897516a624f4036407b800e0034048834d06ae0d54687877912ea25ec4b9893d16a623a44ca8bcb012e19a451d8a4f0c661e7c1018a8b079201ec05680b70ed61e4c57a8b1d17be078464182191e3902de64a84a5095e41b2056c51f149e2a2c1e48633101e23ec05684b90c06325456a876b014902b65278a8b079218cc27383c509aa41b41f58549014b293c4dd82591d0227d203dca4f0f3e29848b783f31fb63d846418829124a16dc2398ae500f6009a04bc34d1a1e3364527879f0f8a19dc3348a3b0df6080c54583c9094e00bc5ff8959214e1ac45ef821914c21ca41e284b90cea1382048c007001a19a451d8a4f0df61e7c10181ed151625d44b9897f079224f45a989951032024451d8a8b12f623a4253897f103225cc4ca897516a624f410186fb0c661e7c04b851f011e01e43a78d30812f28ec036ca8b0792080c37d879f14c23b140368fda81231f243b58af5190601b2047c367010b12e423680410a5a107c06b8ae51a8501e61e4877912fe20644b9899512ea24f40178bff12b2429c0cd8729163a0f14774406d9516080c51d8bdf03c21e7477d8d8e801b2a6c006806d00f1020623687b880db04840368a2702162a9c090892f0eea01f64b989950cce4ada03cc203001a24bc31980070f3e04845538a271476283c527810b1516173464b83c912ea25cc7da893d115e26540be8033184e323c38e86ff0e96018c03c84e707ae320c41140798a3e1784497863308da3ba42968117024a45e41f482e313ea0bec14c4063949e0484182916f055e320c78e400d801a0482020c4b9095500ee3dc8cd90baa057a01ac2a704b100360068007154e293c02084e7006a27d401d806d154e293c27389f50076289c51d877912e626541b3897b129a25d454d87910cce2a5496d85eb18762c240b6827b068900ee5278a9b0f2200ec5454035800e293c02084e715361e441a3806d0eea25d44b98b531062265401a8bbd0e2e199c1bf92b7110a) (q (ReplayFast.packedGroup 6 0x4c32005ca7d19da29ea002cc270029000e09080050cd2289c02080050df6000c55380070f3e009c0198a7f030e1ddc4ba893d12fe20644be893712e626544bd894d1146293c5458a9513ea251c005851f00be32547b68e0b02ce1db458e90ab1056363c43c8eb7034d017e5a588a316a624f42f8805f0eda2c7442a831121562b646c788dd0686429a02fcb4b11462d4c49e8ae90f922c246f58e0d105a46c46aa8e268017293c3bb8973132a25ec4a684b714c2382c987800a8067009c0018aa7008227d40038a4f000a29fc0c3877712ea25fc40c8973132a083c5458a95159a00cc92b8a0f04de148428a8ae51bad00ce3a7874d0be61efc3e28ae90e6e066c27f400b959a1ddc4be893712e62f2c4ca897511462d4c49e84b714c245bc6078f6d1aaa00cc3b690ab1f52002a019cbd70191009e0208187000a000c1078aa7000e009c5278b290b260bb43ba897312fa265449b8ddb00650106337800480671dd44ba88d116520bb4019859317ae18842f380d1171e0fc405a40339652148428a8f7a8017309431f400582421de45138973132a00140018aa700160dfc1078c8f0066009a01dc793031d00ce54d8a95141e262403a4027800629fa002c00b030e1dd45138003154e002c003837f12e62654647818712ea24f44bf881912f6253441888a314fe293c54d8a8b01fe283c54a879119da328c1218acd16d62f5c1a68abd000a00d4444816b13ea20b411e400b8cce002c0018007154e293c513892f14fe2a6c545810b141e009c38d871d0ef225d44b98b53115e2654647825704d61bfc41181a91b960b7c17180ef0abd009e5538027125e29fc54d810b141e1de44b9899517ae1f2c3e482570bc2224c3a58a8b14fe25d44be897f127a216c40c8033081214cc29d854d010e26ec0898e6b071601e4059830105fe1b4c0e28d8a804f206c55384b72469002e333805f0006083c553800700162d9c527804114fe27d4013859315161de44be885b12ea228c5a98a27018206f415889bb1c06383a013c0030536002e02f8003000e1c5c6748041065a00ec24d8027072219cc005867100e1010615a8a4f0ef22a2c4fa8a2712fa216c4ba88a316a624f40de8a7f03c230440e5804080bf0b34001820f154e0164036879309ce017c85c81930b2601f202fc05900da139c0018aa70f260b34107805f0b26018c5b3807d8ef227d440d8df7199225cc2028a2700d20d5c0678a6080c7017c674849b00c501b6001820f00da01d685c823f0a420b9a036c003041e017c290851515ca1ed4031c05f0b26016400387170172009c1168ae5000e0a6402b916f1991017e02c8003041e001c02f8bbd0f762b942398a8b0ef225cc5138aa713ea25d45a980b914fe29842728eaf153617b43c8871d0276208a02fc0070e2e00ec05c40419c1e26ea01dc003067500563b188228027139c2d0919c801b0374271852c8007048401d8669001a000c01d8667154e289c5078a9506fe323c5a68ab2801b000c01d8007054a19a43338aa7144e293c08589f506fe24bc3e48999144e283c07984e71aad000e01d8669002a00ec02f800d0cce000c4ec8a950d9a2acc4bd894d01fe068402080128007005401d805f001a1514031866708322a9c14182cd000e1e4c1bf851f1536293c4ec8a9509ce1b345598c9512ea25ec2f085fb0bfa17ac4a684d7226e30ec017880f106e238400183fc802b00ec02f800d0a8a018c3338419000e0a945538a2715362a544fa881b149e139c3c981bd0a3e33b458483d706ce353c2f08829103a2b54428801513761de4033897512fa17ac42d827b1b3d018e25c80a10a69017e0908aa7007619a4513805f13e200ec085807d0ef1017e01d8a9b14c21e443bc8973132a017c2fb86671571017e54d879100760034236866706fe2ae495b85e1069a01d404081e315c901660038a4e807700ec090405582561b7a020c09b146e016201dca8b144e2a9c006803b00c602b43bb805512e627c408589951726283c4f880070a8a147c37d86330eee25cc4ca8df50bc22b0454a805f06ce010429a842d2415017e3bb8973132a1f243a7897f103225d45a9893d149e1e7c7748abd09ce23fc267896704fe200c1e190a71f7201ec394405580c600ec0068007010a1e4c02a877700be25cc2fd8995192a1f2c5df8741069a2a540e580bf006a09ca02ac055030d017e02f8007149e00ec031808509ce1e4c545851f001a10643bb8c9512ea25ec4b985e10bfa24f44a689950f920d341aa8035106627d459f88df15822a5435386a912ce0d0c637806c80bf001c031803b001a1064056877712e6265404780e7152a1d3c55e8833105e21a446f877712e62654047897b129a25d45a98a4f010a139c545851f0c6601ec05589d900ba029464185a10786332402f8806814b1ddc4bf881912ea24f454580a515b2029c48d81531fd902ae410877712fa216c527808509ce06f4158801513763884052ca8b0eee25fc40c8975127a293c2598ad903360d343e08035014a2adc05e89f480f30e2c7f4838880c72a9c090806300f2289c40d8c8f141d01e65458a2700c600ec073818714c21dd44b98995000e293c3ba897512e627c437d8079246a17dc2ff84e5141e2a54267874f157a259c477827f1d26200c1e1883d01560cca073c66f0075018e03181208193) (ReplayFast.packedGroup 6 0x5dc4b9802114c1003e4518e5d0519001655380030546003c0028031004e008c1d84031800a29fc3bc8973132a003c33486670075008e00188bd0046035c173829b04ea07d416840138f260362007c003055a000c151800513762a2c53f800307021e7c4fa877912ea25cc4be893d16a6228c4688995126e009c10289d9076239840c588bd00b6186c0628d77001e2a6c15a87631f6a1c6c1dd861f0ede09e40188a4f0026146c5308593178a1472009c51b002600ec28e40318ef225d45a9821d0079004e00188bd018a0d7c28d80e10b26179c0a58bf90119003e009800f0681009e15580028047000c1af8ed08027000c193835f117a33ac33a8526801f000c45e835f064e33ac6878cdb0cde350c28d82d907a2003a004ca4f15362a5450789f513b2139c13b8612800b000c48a8004800f0aac4ec4005804e2a9c5458023000e293c54d87910062061c1bf8a95002627d461b800912ea25ec3b784e709d224f4451883115d2253423684b9184e1d8c49c80ff00c2001410684ba80632a6c52786330f3e004c4fa800909ce12e456a8ac11376080c51d80670ef625d449e8b531146309c3b18b59095a03f478e4023954e009c5458031000e008c00980098006293c4fa8a9b0012164c15682ab1376081463040319516004c003846d149e45bc4fa8009004e2a6a004c0030fe2002413b82ab141e081436c89d9064e25d40c587bb127a4bda013c8050005008e2738d1080131e444fc89d90cfe019c16189ba800f000c48a80030fe2173c80880070a7a004c155800880270a8c0014009840a2a2c50789f504ee276436c8dc512e9001e004800700061a343f885cf202224bc5078a6113ea09dc276889112e60aac36c40098006173c19b400780061fc42e790110d1a08ac48a8267045e26b45af81c10e25000e0908a27000e19a4001877912ea111c02c84e7158a002471b80068013000c00489f50046111c009877912ea25ec4a6897d126e0164570828709a62d4c2ca8da504f209ec13b897f1032017c2f08a95141e26ec44190d708421d0414f8a3b169608dc1a24023944e29fc001800913ea001c33d84470f3e1f8c34888b7012629a411482fb0e82283c13b805909ce2a6c8a0888f113a159448088a112aa22c40348067051600c44dd815721aa0864530809d0819004e51380030d7e111c3bc897516a60164273897d126e25cc5e588d10d4600d453f80710005001e0908a27151601640118009000e000c4fa84470f3e1de44ba8b5300f6004c273897d126e228c0c38a7f0b2a2b842698df70a062b3c60d8043004e3aec6c78c44804f2d4c27385950a060f0c03d801311a21db4028802710c623c42f2832280872d4c00987970079001e0118003088e001c351805700b2010c5108a790ef225d44b9897d16a623445e5893709a6005435f8a5a8087016400380030012008c02b86a313ea111c3bc897512e625f45a988d1179624dc0318a1f00ee262c5798a170396010a031c77912ea2d4c4be893712e62f2c46886a3088e29fc26980150d7e298202bc7bd0d7e1042011c121000601c40c3877b000600244fa8a690232283c13b892f088e001c4ba87ef12cd002609080090cd21de40018009004601ac03188bf088e25d45a9805909ce29fc2ca850500ae19b433580a1238e0954072833f020e0a6434a87b880471de44be893712e62f2c4ba88d116a601b400380030f7a1044004806b125e22fc22380750b2a141401189fd099a286c0408dee8047001c00184470f7a1044036807512ea2d4c2ca850512fa24dc14184d314c225f449b89731796178c78c802306fa114c42640758006002445f8a7e80db018c0038a4b00da2edc15289ca80db000c00488bf000e291c2238a430bc601ac50080631496286452687bd082224bc4ba897b12e625f44688967129a2f2c49b847904fe09f479c82a507f2272c3ff86cd226e3a4c0a3901708fe01d2035c003000e0cb41ba82a71cf22ebc0a086650176093c3bf82a080c7199c0044043899a286c6a2863b0236005201ac4d314c200562ca85030a0a178c79c8f19208e0df47278ad30085002601a800900060054223806b00b2139c031897516a6141402b806d123219bc06d87ad0f561cc45658299054e0a940b887571e6209b40b0406d80da01ac00a80090cde061c03e40818c762e3c1be884a80fb289c153809880eb0bfc411406d801229fa035c059000600241bb8446802b00240018007006a2a2c54d8a4f00c6289c497844709ce25d44b38b5300f625f449b883112e60a0c0458a0f099e09fc53f859509a60b6c22c8457098a200c47b8abd03ce1c0c3a38015152a1afc44140358006001c1ba80348013000c3f1806b000617bc38b87e3000e1f54004892f141e024c0368a8a80e3024c174847480db1d04527806312ea25cc2238b5309ce133c54d81e512ce006c2d0827f021a02da031c1910ee900262f787e3088e0cb43db8cd9044a0e447c682f706f20024260402796a638a45a984e70a060f0c71e8d71004d017602e818117bd017e468879709ce15d4013845900a2218a013c4e716a6009a020ca1f1436351c511403d927a00143b18b5315d224e44b3827b1d3a141c1448fb4806713ac274897b129a25d449e88231e9e236c49c8b1f00b9009e4688505007a2e3a00ac97d126e25d45a9859515e6)))) (q (q (ReplayFast.packedGroup 6 0x15a418982370d3504be4fe8a0707ce19a450640559e5633b402a8c3281530d7c1568bb505e225dc10f83a0800b001405440ed800a1312026c00501d900b6002802c8007000c02640838006020a096c0050fb5049e00285d0824b000c1654123800610aa067c005019d047e00288e4823b00143cc411b800a1e0208cc003057d045e00284ce822b001455d410f800a4bb2086c0051dd1042e0028b6a820f00148014105800a2dfa081c00517ad04060028b0881ff00145d040f3800a2c32077c005156d03a60028b7681cf000c8ec40e5800a305a071c0051fc903860028c2081bf001455c40dd8006455206dc00324c90366001906281af001464a40d1800a46da064c00522f50316001916a8187001476e40c1800a357a05fc0051af102f60028fd8817700145c440b9800a3dc205bc0051e5902ce0028d16815b001456140ab800a2f32052c005112102660028966812700145cf408f800a1f1a046c0050f91022e0018262810f00143e54085800607e2040c003145501f60018a5280f7000c54c407980062ab203bc00314c901d600282e280e30014172406d80062a3a02dc0050f4101460028700809f00143d1401b8006284a003c0071515005e23382ea800300145b983651a4a121c00088d1114625cc4bf8b97132a2f2c40c82151e5a2c345848abd105e23bc47e88ff10d21c9c00d8fed043216d40a9805b07e9001e0308a9500062a9436280170eee25d400389f5088e008427c805114fe001422386c50eee25d45b9897b129a16640278cf3235a1e9407a82fb14c21b543a08adf0a021aa2028cb73130a33cc0618a7c800f018454a8005000601840c380170eee25d44b9899512f625344fa8a7f154e2dac0038a2717ae2a940028b731c860fec58840078006005c03089f5154a001455381870eee25cc4ca897b129a00ec5b5897516e629fc97a8e4307f6014c00281870eee25cc4ca85f30f9625f449b885b055a26ec6238e3b0022001a027c0050e4616b455d4017800a01840108017088e27d454a86c500e21ddc4ba893d16e6228c01e8bab009e390c513804b158621e4391882700a201b40718a6080a30c4c362818b1bca14ac145855100a20efc51d407180c22a54105803d002e1fac34b800313ea00040268a0e802f018400b81bd007a2a54553806b258d01b600286c50eee25ec4a6897509da38f44b3805107f233445e181a680d70014362877712e626544bd894d007625d497a893d16e6015c4bf881900d204741ab8fe515ae01e2034c0050d8a2dac01d8053005e0c5c44d932316ed015e00287250f46085c3424027800a1b143bb8973132a25ec4a6897500460c343474023800a2dcc98d86c516d64bd45888d8d1e65005e5538005007a27d403081dd12ea2dcc72190af12e626544bd894d114618cc01084f9152a00ec97a89d90316005c5138eb900ce015a00bc02100c242bc01e89f503ba25d449e8a9513b2062c6f283bb12e626544bd894d002e298429e802308ce144a011c005004214f44ec893d031637941dd8eb70e2e00045078b731c8642bc5d58053022e17f406f819f0672265c36d4017800a062c97a8b731c8613e46868027002e008a033c0050eee25cc4ca839f10460c5c3474063800a1dbc13f8b7f1d26203c55e8cfd11ea200c22f83ac80c319bc0018005154a27d40308a27062645fc68b406185562a2c00189f5040a2a944ec877712ea24f49708e8680af015c6c1405f94c200145e5899509da17dc7b08b8916fe1a945ff405986ce0f5c76f83551a45015e07d80fd052500860108120808700141604021949e2a2c02189f5007a00841028a2706260ac400289bb00ce345c33e8c3c80a7001411a404f8002283a021ca8b13ea00f401082ab040900f60018aa4804300140108778807700143a7931c806b30ec6198f2b04863a4a013c0050d8a1dd44bd894d12e626545b5897516e6390c011876f0062009c5884031800a180464b812719c1005e27784f1002d009e002831b16ee03ec48e4017803e208c46c87ff079a005a011c0050d8a1dd44bd894d12e626547fe8b6b12ea2dcc7218bcb11462adc71e8b7f04f63a4c5888529092e322c0c58f2e804325d457480050eea25d45b98e43127a2d94975882312722adc13d8e9d265a3ed200ac0050ef225cc5e5899516fe16a2007c4b915a9002625c8ac0800b27bc001c12100060a8c002800f002a002400189150fca0dac1cb87d90cd24d02004c005004e0054001800f0dd21f94223862900a6002200ac0050006003c48a86e913ea1f9422387bd009e10441cb8117055a29fc351877912ea25cc4be8b5311a22f2c49b8a4f002a255a007c005000627d43f287bd004e00840118053125e00c46f88a0f04ee003c20889670069003e00289f50046000c3f2802100a600c45078277004e155c13385cf05f62d7c24c800f006b25d436c40318046000c00287e50042014c01384470012000c3f2836b0fb24d0464482ad098e1d94126855719d207c45af8f8109320b3c28d4023804e00840d68003000a32243f2836b0fb21d044fa8205088e1ef453a89191bbe104415686d9003208044bd894d0062008c81c83eb0a9e3292011ca791492008c4da403194f6292c4db80238b2a3182010c003000a32243f2836b0fb2131c4fa8027088e16447ba804f1e8a00dc14881370db2) (q (ReplayFast.packedGroup 6 0x1ffa01fc77716ea2aa201dc03d001e111c53f85990062035201aca0f06da289a019c06514c1009e2cf82108047164c08a400f954e00c40588669001d006e9748660802f0d447d9400f801e00c4011807b003601e4036807701021b143bb897512f625cc49e8995179637d464780c50bc2037406c801700fa039c01980c0802f00042338017085a107c1a4908280472a9c0188023150e1de48f38a09144225d44b9897f00862dcc4ca881923823f1c7958fb9090e3dba011c0310046282c511924306061de440980b312e625fc0218c3f132a206405c8386804700c400786c50eee25d44bd897312fe24f45b9894d132a206402b8ffd021600ec01f8027027a00d40a280530046010c50c403f940627f48b18a01017a03cc2d4403b800200c4362877712e626544bd894d02163ff44ba893d16e6015c4bf881912fa216c97a88af001e283c013813d00761c6401a8145157a014c444830d01d2164c07d80f101ee00fc9278043135202bc04480490ede148c068807102d61aaa024cbcb115e026408b816f1d2601d435387c50a49010e1a980e2807f287c02480e2806b286c52c830300860242019c1170d8a2534987827f020a12cc1ac80350196018a016c0010aa21b1a011c5b3061a0e72010c0071e0603e4780400f807a2a2c55380310046003c5058a232486292c0c383030eee0db44ba897312fe038c2d88b73132a206498d8df5191e010c3d88386801f00c401086330a3e1b143bb897b12e625fc4a6899510323ff4085800f004e289c91a8da10269003e00380310d8a1ddc4bd894d12e626540858ffd12ea24f45b9805712fa216c97a80210c66008c28f8a0113fa00b40339181017a003c043810d104e20ac01989a7028604a446f8099015e017401f883680771b143bb8975127a2dcc02b8973022a013c853830d0fe60f0c41184fb01d9008e01e8aa70042008c5078a95004e2a2a011c53d08ce145c25c8bd10985008601e802503ba42bc4ba897b12e625f45cb894d132a24dc01b802100760c0c0118021004a42bc0ee8975172e25ec4a68973132a25f449b803700760db45b98fc7090e0c0c28f804d06a62a9a01dcb73141628545038a09134e00ec97a9301020e040c0a78047a5fe20bc09640218062008201bc2a7000100c6151800080471ddc074897512f625cc2cc85a5129a265453d8a85004629e2016ca0b142a01ac5044025854a0002010ca23144227f45168a1f0d8a30dc4ba897b12e62dcc4a68995263604f2003c283000304840308121007a00044fa80070282011a000c121154e00f400089f5004200c43198037152a289c527916f14c20c4c0558779147e0394059897512e625fc5cb85b31146265440c931301e6040408f8219105e210c7e040218ef200dc51383130002293c54a80210cf600c4319897512f625cc4bf8b73114620c44a68995103202f45a78365015a0404021800f0b6226ec71688430ba6023c10c8873110e20bc0168f6e800300f44fa84f9006218cc012800100e6001c33d8a9514c2276455981330d9a1d0c8f185f7026d000601280070cf613e40188633093a0a7c3bb807312ea25ec4a68a9514c2000451d87430aa501ce01b8a26804b00dc0038031011614f4053809b00e60a7c08487770f0a25d40128b73071e020a053c0310a7a00dc003808b093a0a7c08487770f0a25d40128b73071e0ac4041c1310b26051a018c121154e1de401e897516e627d409389f501062a9c01e803114fe298401b80070ef225cc4ca80c9069a17b4513923501ca048c2c986b90729020e0418aa7007a27d40928778810700f40188aa7014e39844fa8037000e01cc14f8083025e035c6a080a080e700dc72f86b3022201ca053c9f5006e00c4003849d0ef225fc40c8973132a25ec4a6897511460a7c0de8aa70106035c05386690255029e01b877912fa25fc40c893712e626544ba8b73152a289c0898101023e1e22041ce2d000d00c6553813f007a03344fa80a7154e00c43bc897516e6001c01b8083028f0d94513413f85622a9c04d803d13ea27641248777024b25d45b981268137001c0928543013644ea092c543000e0f746fc40cd93ea00dc3bc8a7f019a0492093c03714fe049c5134031853e2a5425b8a3b00622982093cef5149d025625c846b0612101a01bc0370241020e2c98810805710fc0154037806e01863338060806f020c01e400d801a0ef401b4083952a27d41558ab312e626544bd894d13b2001c04a813f059a0e040418127154d020e53a8082828b18041ad82d6827f00f4003813f088e29fc2cc877912ea2dcc8d681418cd2000a09fc2ab000e39845538381152a2764559897b12e625344ca8127824e38da04aca95141e27643668094808f088c50740318062011a09ecb731cee3b2c02940ff8d9603fa062c0c51e3601da09dcc0b073901464ba897316e620c44ca8cb100a215b467640118c1600440d281d10d5904e65b9883100b601442c98368826f0c4c4ba897b12e625fc5b988a3129a265440c80ad06ca0c6405b810101e6121c0178d83113603ec07b828d04ca09e413d86cd0069015650b8055144904d60218602826700044ba40558d96042c02a412581ca04940a88a1a814319b433580a105aa105207ac97516e603d4679404180822892095ca7b063e002c0e68a7d1466287c65186a90256) (ReplayFast.packedGroup 5 0x2c5454d400d8042016454940018df600340008005803e293a000c00d006e26ec37d80250062289c0ee897512e623440008a61154e2f2c2fc84ed132a003c166807f1e4a17dc67e80bb06aa022405a8005017e23bc22e801d0b46033a000c025006207744ba897f103225f449b8973132a2dcc5cb800d0002014a006c02b14c200a4527800d144e2a9c54a877512ea2d4c5b9810f12e626540808a8b26020042006c029005629843ba8381004e003c03080490b260032014caa7152a00ac530877512e626540078031144e03cc4ba8b9716e625f449b897f1032014c233800d03f608cc05b882f15164bd4980802910460c5c09d40298c6613e44bf881912fa216c4b9899512f625344ba8b73006e26ec00792f52602360c03480eb0292038c07d834d17d60bc451d803b005100ae007877512ea25cc4be897f172e2dcc4ca8937103200ac036805280570094007803500aa00ac04a4055801e00d404280a880a7289c01b89bb14fe2a9c0a78103023e024c02381011529011e1c28046805707dc035402186ce014a000c53d00aa00dc33b80010cea019a00fc4e70b3e003c1668775004203a46488975062e0c545a98b7311a23c0402d8485003e203447a886501860e940154049949e1dd44ba8b7316a6043c2728973132a25ec4a6800f059a016c0748aa7013a012407980bb00e100863ba897516e6167c010805a80c30d840fd80608043139c2cf800f059a1dd40748c9112ea086c242802080e32a2c54a8725162101b604a81f7007601ae33b84608003034c000406588020002003c00700c9019e04f800080c72d0400040619d9e000202ec007050101563b38000809b001c18e4049800e42b2021c32b000100ee1948000806b0c840004033801e0b3402a8a22805b12e4175402196a62dcc0104027954e29fc5308a4f02a200f200bc4dd012d003e007803c802b1d2c046401189ca0052007c00f0cce00040188011130a064468a40118cde003e01e80310022003c2238a0f144e009c5274011800200ec153800f006200b414f877712fe20644b98bcb12f6253447488150c66111c54a8a0f144e26ec51d80350606164c00b803314c20fdc2fa801105e900ce000853d16da028c289876708d20462016c001005a00ec0188a95141e289c693836d0b261c22016c02d0062001c0c3877712f625344ba8b73127a25cc0078447152a283c513804314763f1c13e80ff006500b601d8031030e1ddc4ba8b7324b2164c0168165001e24f44bd894d12e6010e003844724b216942d1818717961ef45458a95141e289c02b83031f8e30b40258823104e01944b0886714c202942fa827f00de))) (q (ReplayFast.packedGroup 4 0xcc0038009002229f418f8a7b12e626544bd894d020210f402840118b32335a004c9b7137226244d94005847a0382000c0010079000e1aa80148003003c00280010cde000a002c0050eea25d45b980110236260400080050eea25d45b9801102362aa417d8009001e00c42c9803701b600647a1801b002e06e41b882a080370bac0068489096a3e8a00cc8a9002e14b2004c593006e036c00484b9005a365c2968031001b022c00d400580620064012800d0022261400086a3001e0b343bb8115007e25d44b985a50b4624f4002831510462a9c4ca805900bd00660068011130a000408a85930b3229fc0318e98801b004400789850002008c00640118cde0002002c9c714420014512400d8ce6018c3388527018d001e2d2831701d100166b9804c8003000400780030002111c37d8005001e0004012877512ea2dcc003804f05f61bbc0324007951600940008031000e00dc3ba897512e62f2c4bd894d102a2dcc37d800f088e1ef400c82cd0e4627643928a95144e012c4b08a6106ea13b42fa80f50cea03bc0378a7f001a017402280391db233ac1f58da3066a010a006ce73030238043a94001804a003c1668001130a2a2c01f811d03ba03f44ba897b12e624f45b98831129a265402b86830f3a013441188ed154e0dfc06f800d08ee) (q (ReplayFast.packedGroup 3 0xc45138a95000638dc0004007954e293c0188777000219a44b98995152a037c2f08009000219a4007853f0a7a001c01280a080130004334877712f6253429983eb18762a6a001c77712e62654001897516e602f44bd894d1e56042c1ab882f157a1c7c08a80b30b62159a002c77712e626540208009000a454a004c0370082004c0048011063d00163bb8973132a005c4be800f12fe206449b897b129a25d44188b73172e0b34080801514b2002c53e831f01e602dc2f08c33059204e4017880f0e42223447a8004802f00dc4db89b9135e351c4d940158202041c0a78103023e011a003c77712e626544bd894d006e) (ReplayFast.packedGroup 2 0x9080010cce000a000c025040a0002001c001004a1b8a000c003000205040074003807a00043338003154e001c0048a61149e1ddc4b98995000200dc06f837f0bc23d84018800508ce055429682eb1b2e0032004c6690001001e0038003954e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  intro h44 h56 h58 h59 h64 h89 h91 h92 h105 h120 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u28 := (R u92 Z1375 92)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1053 u69 69),Z4079,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1774,Z2401⟩,⟨⟨(R Z468 u66 66),Z3512,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R Z1237 u27 27),Z4144,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1921 6),Z2560⟩,⟨⟨(R u70 Z661 70),Z3707,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1484,Z2135,(R Z2721 u49 49)⟩,⟨⟨Z849,Z3866,Z849,Z849⟩,Z1587,Z2304,(R u92 Z3096 92)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3353,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1089 70),Z4095,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1806,Z2424⟩,⟨⟨(R u91 Z516 91),Z3563,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4161,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,(R u7 Z1962 7),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3742,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1508,Z2181,Z2762⟩,⟨⟨Z898,Z3886,Z898,Z898⟩,Z1637,Z2336,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3413,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z4112,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1841,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u92 Z569 92),Z3615,(R u92 Z569 92),(R u92 Z569 92)⟩,(R u92 Z1417 92),(R u71 Z2000 71),(R Z2645 u123 123)⟩,⟨⟨Z739,Z3780,Z739,Z739⟩,Z1528,Z2252,Z2806⟩,⟨⟨Z957,Z4031,Z957,Z957⟩,Z1698,Z2359,Z3226⟩⟩,⟨⟨⟨Z431,Z3443,Z431,Z431⟩,⟨Z1168,(R (R Z4128 u56 56) u120 120),Z1168,Z1168⟩,Z1880,Z2485⟩,⟨⟨(R Z627 u69 69),Z3651,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1451,(R (R Z2062 u72 72) u120 120),Z2681⟩,⟨⟨(R Z790 u72 72),Z3824,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1562,Z2268,(R Z2853 u120 120)⟩,⟨⟨Z996,Z4049,Z996,Z996⟩,(R Z1741 u66 66),Z2382,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1060 6),Z4083,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1780,Z2410⟩,⟨⟨Z478,Z3519,Z478,Z478⟩,⟨Z1277,Z4148,Z1277,Z1277⟩,(R u70 Z1935 70),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u70 Z670 70),Z3713,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,(R (R Z2143 u44 44) u58 58),Z2729⟩,⟨⟨Z858,Z3874,Z858,Z858⟩,(R (R Z1610 u28 28) u64 64),(R (R Z2323 u105 105) u125 125),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3376,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1099 70),Z4099,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1821 u44 44),Z2430⟩,⟨⟨Z528,Z3569,Z528,Z528⟩,⟨(R u92 (R u91 Z1405 91) 92),Z4165,(R u92 (R u91 Z1405 91) 92),(R u92 (R u91 Z1405 91) 92)⟩,(R u7 Z1971 7),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u7 Z704 7),Z3750,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1512,(R (R Z2194 u44 44) u59 59),(R Z2777 u56 56)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4019,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u1 Z1653 1),Z2341,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3420,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1139 71),Z4116,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1848,Z2466⟩,⟨⟨Z590,Z3619,Z590,Z590⟩,(R u92 Z1421 92),Z2005,Z2651⟩,⟨⟨Z751,Z3786,Z751,Z751⟩,Z1532,Z2256,Z2820⟩,⟨⟨Z967,Z4036,Z967,Z967⟩,Z1707,Z2363,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨Z440,Z3469,Z440,Z440⟩,⟨Z1190,Z4132,Z1190,Z1190⟩,Z1889,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨(R Z632 u69 69),Z3656,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1456,(R u57 Z2072 57),Z2688⟩,⟨⟨(R u1 Z798 1),Z3837,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u91 Z1566 91),Z2275,(R Z2857 u120 120)⟩,⟨⟨Z1022,Z4053,Z1022,Z1022⟩,(R Z1745 u66 66),Z2386,Z3297⟩⟩⟩,⟨⟨⟨⟨Z161,Z3331,Z161,Z161⟩,⟨(R u6 Z1069 6),Z4087,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1794 u67 67),Z2414⟩,⟨⟨Z501,Z3531,Z501,Z501⟩,⟨(R Z1294 u58 58),Z4152,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1944 70),(R u113 Z2571 113)⟩,⟨⟨(R u70 Z677 70),Z3719,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1493,Z2161,(R u113 Z2738 113)⟩,⟨⟨Z876,Z3878,Z876,Z876⟩,Z1617,(R (R Z2328 u105 105) u125 125),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3384,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4104,Z1105,Z1105⟩,Z1826,Z2434⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3593,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u92 (R u91 Z1409 91) 92),(R u7 Z1977 7),(R u113 Z2621 113)⟩,⟨⟨(R u71 Z721 71),Z3758,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1517,Z2214,Z2788⟩,⟨⟨Z931,Z4023,Z931,Z931⟩,(R u65 Z1673 65),Z2346,Z3204⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1150 71),Z4120,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,Z2473⟩,⟨⟨(R Z602 u5 5),Z3629,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1430,Z2022,Z2661⟩,⟨⟨(R Z760 u8 8),Z3801,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1537,Z2260,(R Z2829 u56 56)⟩,⟨⟨(R Z976 u28 28),Z4040,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1721,Z2368,Z3246⟩⟩,⟨⟨⟨Z450,Z3491,Z450,Z450⟩,⟨(R (R Z1212 u72 72) u120 120),(R (R Z4136 u56 56) u120 120),(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,(R Z1901 u69 69),(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R u6 Z642 6),Z3665,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2080 57),(R Z2695 u120 120)⟩,⟨⟨(R u65 Z821 65),Z3854,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1571 91),Z2283,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨Z1032,Z4057,Z1032,Z1032⟩,Z1749,Z2390,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3339,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1076 6),Z4091,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1799,Z2419⟩,⟨⟨Z507,Z3548,Z507,Z507⟩,⟨(R (R Z1320 u89 89) u122 122),Z4156,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1950 70),Z2579⟩,⟨⟨(R u7 Z688 7),Z3733,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1499,(R (R Z2167 u105 105) u122 122),Z2758⟩,⟨⟨Z889,Z3882,Z889,Z889⟩,Z1623,Z2332,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z368,Z3390,Z368,Z368⟩,⟨(R u7 Z1118 7),Z4108,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1833,(R Z2457 u44 44)⟩,⟨⟨(R u92 Z561 92),Z3610,(R u92 Z561 92),(R u92 Z561 92)⟩,(R u92 Z1413 92),(R u71 Z1993 71),Z2630⟩,⟨⟨(R u71 Z729 71),Z3763,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1522,(R Z2221 u123 123),(R Z2801 u120 120)⟩,⟨⟨(R u91 Z942 91),Z4027,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u113 (R u65 Z1685 65) 113),Z2354,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z422,Z3434,Z422,Z422⟩,⟨(R u71 Z1156 71),Z4124,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,Z2480⟩,⟨⟨Z618,Z3641,Z618,Z618⟩,Z1440,Z2042,(R Z2668 u56 56)⟩,⟨⟨Z781,Z3816,Z781,Z781⟩,Z1549,Z2264,Z2846⟩,⟨⟨(R u92 Z991 92),(R (R Z4044 u56 56) u120 120),(R u92 Z991 92),(R u92 Z991 92)⟩,Z1730,Z2374,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z457,Z3505,Z457,Z457⟩,⟨(R u57 Z1225 57),Z4140,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1914 6),(R u113 Z2537 113)⟩,⟨⟨(R u6 Z650 6),Z3690,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1480 u89 89) u125 125),Z2117,(R Z2699 u120 120)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3861,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1576,Z2299,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z1041,Z4061,Z1041,Z1041⟩,Z1760,Z2395,(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1055 u69 69),Z4080,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1775,Z2404⟩,⟨⟨(R Z469 u66 66),Z3514,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1269,Z4145,Z1269,Z1269⟩,(R u6 Z1923 6),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u70 Z664 70),Z3708,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1485,(R (R Z2138 u44 44) u58 58),(R Z2722 u49 49)⟩,⟨⟨Z850,Z3868,Z850,Z850⟩,Z1590,Z2306,(R u92 Z3097 92)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3372,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1091 70),Z4096,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1812,Z2425⟩,⟨⟨(R u91 Z519 91),Z3564,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u92 (R u91 Z1402 91) 92),(R (R Z4162 u56 56) u120 120),(R u92 (R u91 Z1402 91) 92),(R u92 (R u91 Z1402 91) 92)⟩,(R u7 Z1965 7),Z2594⟩,⟨⟨(R u7 Z700 7),Z3743,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1509,Z2185,Z2770⟩,⟨⟨Z902,Z4015,Z902,Z902⟩,(R u1 Z1644 1),Z2337,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3415,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z4113,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1842,Z2462⟩,⟨⟨Z575,Z3616,Z575,Z575⟩,(R u92 Z1418 92),(R u71 Z2002 71),Z2647⟩,⟨⟨Z745,Z3782,Z745,Z745⟩,Z1529,Z2253,Z2817⟩,⟨⟨Z958,Z4032,Z958,Z958⟩,Z1701,Z2360,Z3227⟩⟩,⟨⟨⟨Z433,Z3445,Z433,Z433⟩,⟨Z1174,Z4129,Z1174,Z1174⟩,Z1881,Z2486⟩,⟨⟨(R Z628 u69 69),Z3652,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1452,(R (R Z2063 u72 72) u120 120),Z2682⟩,⟨⟨(R Z791 u72 72),Z3830,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1563,Z2269,(R Z2854 u120 120)⟩,⟨⟨Z1004,Z4050,Z1004,Z1004⟩,(R Z1742 u66 66),Z2383,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1063 6),Z4084,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,Z2411⟩,⟨⟨Z481,Z3521,Z481,Z481⟩,⟨(R (R Z1291 u28 28) u58 58),(R (R Z4149 u56 56) u120 120),(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u70 Z1938 70),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z673 70),Z3715,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,Z2154,(R u113 Z2732 113)⟩,⟨⟨Z860,Z3875,Z860,Z860⟩,(R (R Z1612 u28 28) u64 64),(R (R Z2325 u105 105) u125 125),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3378,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1100 70),Z4100,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1823 u44 44),Z2431⟩,⟨⟨Z529,Z3570,Z529,Z529⟩,⟨(R u92 (R u91 Z1406 91) 92),Z4166,(R u92 (R u91 Z1406 91) 92),(R u92 (R u91 Z1406 91) 92)⟩,(R u7 Z1973 7),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u7 Z706 7),Z3754,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1513,(R (R Z2195 u44 44) u59 59),(R Z2779 u56 56)⟩,⟨⟨Z925,Z4020,Z925,Z925⟩,(R u1 Z1655 1),Z2342,Z3198⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3422,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1144 71),Z4117,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1849,Z2467⟩,⟨⟨Z596,Z3620,Z596,Z596⟩,(R u92 Z1427 92),Z2011,Z2655⟩,⟨⟨Z752,Z3787,Z752,Z752⟩,Z1533,Z2257,Z2821⟩,⟨⟨(R Z972 u28 28),Z4037,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1710,Z2365,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3470,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1191,Z4133,Z1191,Z1191⟩,Z1892,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨Z633,Z3658,Z633,Z633⟩,Z1457,(R u57 Z2074 57),Z2689⟩,⟨⟨(R u1 Z804 1),Z3839,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1567 91),Z2276,(R u57 Z2924 57)⟩,⟨⟨(R Z1025 u5 5),Z4054,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,Z2387,Z3300⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3333,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1071 6),Z4088,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1795 u67 67),Z2415⟩,⟨⟨(R u91 Z503 91),Z3545,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R (R Z1295 u28 28) u58 58),Z4153,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u70 Z1946 70),(R u113 Z2573 113)⟩,⟨⟨(R u70 Z679 70),Z3721,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1494,(R (R Z2164 u105 105) u122 122),(R u113 Z2745 113)⟩,⟨⟨Z880,Z3879,Z880,Z880⟩,(R u92 Z1619 92),Z2329,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3385,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4105,Z1110,Z1110⟩,Z1827,Z2435⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3596,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u92 (R u91 Z1410 91) 92),(R u7 Z1978 7),(R u113 Z2623 113)⟩,⟨⟨(R u71 Z723 71),Z3759,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1518,(R (R Z2217 u105 105) u123 123),Z2796⟩,⟨⟨(R u91 Z933 91),Z4024,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u113 (R u65 Z1676 65) 113),Z2348,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3430,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4121,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1858,Z2475⟩,⟨⟨Z612,Z3632,Z612,Z612⟩,Z1431,(R (R Z2034 u8 8) u56 56),Z2662⟩,⟨⟨(R Z761 u8 8),Z3803,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1538,Z2261,(R Z2830 u56 56)⟩,⟨⟨(R Z977 u28 28),Z4041,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1724,Z2369,Z3247⟩⟩,⟨⟨⟨Z451,Z3498,Z451,Z451⟩,⟨(R (R Z1214 u72 72) u120 120),Z4137,(R (R Z1214 u72 72) u120 120),(R (R Z1214 u72 72) u120 120)⟩,Z1905,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨(R u6 Z644 6),Z3668,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2081 57),(R Z2696 u120 120)⟩,⟨⟨(R u65 Z824 65),Z3858,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1572 91),Z2289,Z3052⟩,⟨⟨Z1034,Z4058,Z1034,Z1034⟩,Z1751,Z2392,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3341,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1077 6),Z4092,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1800,Z2420⟩,⟨⟨(R u91 Z510 91),Z3550,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u92 (R u91 Z1353 91) 92),(R (R Z4158 u56 56) u120 120),(R u92 (R u91 Z1353 91) 92),(R u92 (R u91 Z1353 91) 92)⟩,(R u70 Z1951 70),Z2580⟩,⟨⟨(R u7 Z691 7),Z3735,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1500,(R (R Z2168 u105 105) u122 122),Z2759⟩,⟨⟨(R Z892 u66 66),Z3883,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u92 Z1625 92),Z2333,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3401,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1120 7),(R (R Z4109 u56 56) u120 120),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1835,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u92 Z563 92),Z3611,(R u92 Z563 92),(R u92 Z563 92)⟩,(R u92 Z1414 92),(R u71 Z1994 71),(R u113 Z2633 113)⟩,⟨⟨(R u71 Z730 71),Z3775,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1523,(R (R Z2222 u105 105) u123 123),(R Z2802 u120 120)⟩,⟨⟨(R Z947 u67 67),(R (R Z4028 u56 56) u120 120),(R Z947 u67 67),(R Z947 u67 67)⟩,Z1693,Z2356,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z424,Z3437,Z424,Z424⟩,⟨Z1158,Z4125,Z1158,Z1158⟩,(R Z1874 u5 5),Z2482⟩,⟨⟨Z619,Z3642,Z619,Z619⟩,Z1445,Z2048,(R Z2673 u56 56)⟩,⟨⟨(R Z786 u72 72),Z3817,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1550,Z2265,Z2847⟩,⟨⟨(R u92 Z992 92),Z4045,(R u92 Z992 92),(R u92 Z992 92)⟩,Z1731,Z2377,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z460,Z3508,Z460,Z460⟩,⟨(R u57 Z1226 57),Z4141,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1915 6),Z2541⟩,⟨⟨(R u6 Z651 6),Z3696,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1481,Z2122,Z2700⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3862,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R u91 Z1578 91),Z2300,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z1045,Z4062,Z1045,Z1045⟩,Z1763,Z2396,(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3320,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1056 u69 69),Z4081,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1777,Z2406⟩,⟨⟨(R Z473 u66 66),Z3515,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1274,Z4146,Z1274,Z1274⟩,(R u6 Z1924 6),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u70 Z667 70),Z3710,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,(R (R Z2140 u44 44) u58 58),(R Z2725 u49 49)⟩,⟨⟨Z854,Z3870,Z854,Z854⟩,Z1601,Z2311,(R u92 Z3098 92)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3373,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1093 70),Z4097,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1818,Z2427⟩,⟨⟨(R Z522 u67 67),Z3566,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u92 (R u91 Z1403 91) 92),(R (R Z4163 u56 56) u120 120),(R u92 (R u91 Z1403 91) 92),(R u92 (R u91 Z1403 91) 92)⟩,(R u7 Z1967 7),Z2613⟩,⟨⟨(R u7 Z701 7),Z3746,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1510,(R (R Z2191 u44 44) u59 59),Z2771⟩,⟨⟨Z905,Z4016,Z905,Z905⟩,(R u1 Z1647 1),Z2339,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3417,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1129 7),Z4114,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1846,Z2464⟩,⟨⟨Z580,Z3617,Z580,Z580⟩,(R u92 Z1419 92),(R u71 Z2003 71),Z2649⟩,⟨⟨Z746,Z3783,Z746,Z746⟩,Z1530,Z2254,Z2818⟩,⟨⟨Z963,Z4034,Z963,Z963⟩,Z1704,Z2361,Z3231⟩⟩,⟨⟨⟨Z434,Z3446,Z434,Z434⟩,⟨(R (R Z1186 u8 8) u56 56),Z4130,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,Z1883,Z2487⟩,⟨⟨(R Z630 u69 69),Z3653,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1453,(R u57 Z2067 57),Z2683⟩,⟨⟨Z792,Z3833,Z792,Z792⟩,Z1564,Z2272,(R Z2855 u120 120)⟩,⟨⟨Z1013,Z4051,Z1013,Z1013⟩,(R Z1743 u66 66),Z2384,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3327,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1065 6),Z4085,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1786,Z2412⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3524,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R (R Z1292 u28 28) u58 58),Z4150,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u70 Z1940 70),(R u113 Z2568 113)⟩,⟨⟨(R u70 Z674 70),Z3716,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,Z2156,(R u113 Z2733 113)⟩,⟨⟨Z863,Z3876,Z863,Z863⟩,(R (R Z1613 u28 28) u64 64),(R Z2326 u125 125),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3380,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1102 70),Z4101,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1824 u44 44),Z2432⟩,⟨⟨Z538,Z3589,Z538,Z538⟩,⟨(R u92 (R u91 Z1407 91) 92),Z4167,(R u92 (R u91 Z1407 91) 92),(R u92 (R u91 Z1407 91) 92)⟩,(R u7 Z1974 7),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1514,Z2201,Z2784⟩,⟨⟨(R u91 Z926 91),Z4021,(R u91 Z926 91),(R u91 Z926 91)⟩,(R Z1661 u49 49),Z2343,Z3199⟩⟩,⟨⟨⟨Z391,Z3424,Z391,Z391⟩,⟨(R u71 Z1146 71),Z4118,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1850,Z2468⟩,⟨⟨Z599,Z3623,Z599,Z599⟩,Z1428,Z2013,Z2656⟩,⟨⟨Z755,Z3789,Z755,Z755⟩,Z1534,Z2258,Z2823⟩,⟨⟨(R Z973 u28 28),Z4038,(R Z973 u28 28),(R Z973 u28 28)⟩,(R Z1715 u2 2),Z2366,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3472,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1194,Z4134,Z1194,Z1194⟩,Z1895,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨(R u6 Z635 6),Z3661,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1462,(R u57 Z2076 57),Z2693⟩,⟨⟨(R u1 Z806 1),Z3840,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1569,Z2278,(R u57 Z2925 57)⟩,⟨⟨(R Z1027 u5 5),Z4055,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1747,Z2388,Z3302⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3335,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1073 6),Z4089,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1796 u67 67),Z2416⟩,⟨⟨Z504,Z3546,Z504,Z504⟩,⟨(R u92 Z1307 92),(R (R Z4154 u56 56) u120 120),(R u92 Z1307 92),(R u92 Z1307 92)⟩,(R u70 Z1947 70),(R u113 Z2574 113)⟩,⟨⟨Z682,Z3722,Z682,Z682⟩,Z1496,(R Z2165 u105 105),(R Z2750 u125 125)⟩,⟨⟨Z884,Z3880,Z884,Z884⟩,(R u92 Z1620 92),Z2330,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3386,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),Z4106,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1828,Z2439⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3602,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u92 (R u91 Z1411 91) 92),(R u71 Z1988 71),(R u113 Z2624 113)⟩,⟨⟨(R u71 Z726 71),Z3760,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1519,(R (R Z2219 u105 105) u123 123),Z2797⟩,⟨⟨(R u91 Z935 91),Z4025,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1679 65),Z2351,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3432,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1153 71),Z4122,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1860,Z2477⟩,⟨⟨Z613,Z3635,Z613,Z613⟩,Z1434,(R (R Z2035 u8 8) u56 56),Z2663⟩,⟨⟨(R Z763 u8 8),Z3806,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1543,Z2262,(R Z2831 u56 56)⟩,⟨⟨Z980,Z4042,Z980,Z980⟩,Z1725,Z2371,Z3257⟩⟩,⟨⟨⟨Z453,Z3500,Z453,Z453⟩,⟨(R (R Z1215 u72 72) u120 120),Z4138,(R (R Z1215 u72 72) u120 120),(R (R Z1215 u72 72) u120 120)⟩,(R u6 Z1909 6),(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R u6 Z647 6),Z3670,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1478 u125 125),(R u57 Z2083 57),Z2697⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3859,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R u91 Z1573 91),Z2297,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z1035,(R (R Z4059 u56 56) u120 120),Z1035,Z1035⟩,Z1752,Z2393,(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3351,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1079,Z4093,Z1079,Z1079⟩,Z1803,Z2421⟩,⟨⟨(R u91 Z512 91),Z3559,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u92 (R u91 Z1354 91) 92),Z4159,(R u92 (R u91 Z1354 91) 92),(R u92 (R u91 Z1354 91) 92)⟩,Z1952,Z2583⟩,⟨⟨(R u7 Z694 7),Z3737,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1502,(R Z2169 u122 122),Z2760⟩,⟨⟨(R Z894 u66 66),Z3884,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u92 Z1626 92),Z2334,Z3129⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3410,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),Z4110,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1837,(R Z2459 u64 64)⟩,⟨⟨(R u92 Z565 92),Z3613,(R u92 Z565 92),(R u92 Z565 92)⟩,(R u92 Z1415 92),(R u71 Z1997 71),(R u113 Z2636 113)⟩,⟨⟨(R u71 Z732 71),Z3776,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1525,Z2250,(R Z2803 u120 120)⟩,⟨⟨Z951,Z4029,Z951,Z951⟩,Z1695,Z2357,Z3211⟩⟩,⟨⟨⟨Z425,Z3439,Z425,Z425⟩,⟨Z1163,Z4126,Z1163,Z1163⟩,(R Z1875 u5 5),Z2483⟩,⟨⟨Z622,Z3644,Z622,Z622⟩,Z1449,(R (R Z2060 u72 72) u120 120),Z2675⟩,⟨⟨(R Z787 u72 72),Z3821,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1555 u27 27),Z2266,Z2849⟩,⟨⟨(R u92 Z994 92),Z4046,(R u92 Z994 92),(R u92 Z994 92)⟩,Z1733,Z2379,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z463,Z3509,Z463,Z463⟩,⟨(R u57 Z1234 57),Z4142,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1918 6),Z2554⟩,⟨⟨(R u6 Z653 6),Z3697,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1482,Z2124,Z2703⟩,⟨⟨Z845,Z3863,Z845,Z845⟩,(R u91 Z1579 91),Z2301,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z1048,Z4077,Z1048,Z1048⟩,(R Z1768 u3 3),Z2398,(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3321,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1057,Z4082,Z1057,Z1057⟩,Z1778,Z2409⟩,⟨⟨Z474,Z3517,Z474,Z474⟩,⟨Z1275,Z4147,Z1275,Z1275⟩,(R u6 Z1925 6),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u70 Z668 70),Z3712,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,(R (R Z2141 u44 44) u58 58),(R Z2726 u49 49)⟩,⟨⟨Z856,Z3873,Z856,Z856⟩,(R (R Z1609 u28 28) u64 64),Z2317,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3375,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1097 70),(R (R Z4098 u56 56) u120 120),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1820 u44 44),Z2429⟩,⟨⟨Z527,Z3568,Z527,Z527⟩,⟨(R u92 (R u91 Z1404 91) 92),(R (R Z4164 u56 56) u120 120),(R u92 (R u91 Z1404 91) 92),(R u92 (R u91 Z1404 91) 92)⟩,(R u7 Z1968 7),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u7 Z703 7),Z3749,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1511,(R (R Z2193 u44 44) u59 59),(R Z2776 u56 56)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4018,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u1 Z1649 1),Z2340,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3418,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1130 7),Z4115,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1847,Z2465⟩,⟨⟨Z587,Z3618,Z587,Z587⟩,(R u92 Z1420 92),(R u71 Z2004 71),Z2650⟩,⟨⟨Z749,Z3784,Z749,Z749⟩,Z1531,Z2255,Z2819⟩,⟨⟨Z964,Z4035,Z964,Z964⟩,Z1705,Z2362,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z437,Z3456,Z437,Z437⟩,⟨(R (R Z1187 u8 8) u56 56),Z4131,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,Z1886,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨(R Z631 u69 69),Z3654,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1454,(R u57 Z2070 57),Z2687⟩,⟨⟨(R u1 Z795 1),Z3835,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u91 Z1565 91),Z2274,(R Z2856 u120 120)⟩,⟨⟨Z1019,Z4052,Z1019,Z1019⟩,(R Z1744 u66 66),Z2385,Z3296⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3328,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z1067 6),(R (R Z4086 u56 56) u120 120),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1789,Z2413⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3528,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R (R Z1293 u28 28) u58 58),Z4151,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u70 Z1941 70),(R u113 Z2570 113)⟩,⟨⟨(R u70 Z676 70),Z3718,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1492,Z2158,Z2736⟩,⟨⟨(R Z868 u2 2),Z3877,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1616,(R (R Z2327 u105 105) u125 125),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3382,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1103 70),Z4102,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1825 u44 44),Z2433⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3591,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u92 (R u91 Z1408 91) 92),(R u7 Z1976 7),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 Z720 71),Z3757,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1516,Z2203,Z2787⟩,⟨⟨(R u91 Z929 91),Z4022,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1670 65),Z2345,Z3200⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3425,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1148 71),(R (R Z4119 u56 56) u120 120),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1851,Z2469⟩,⟨⟨(R Z601 u5 5),Z3627,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1429,Z2016,Z2657⟩,⟨⟨Z758,Z3799,Z758,Z758⟩,Z1536,Z2259,Z2824⟩,⟨⟨(R Z975 u28 28),Z4039,(R Z975 u28 28),(R Z975 u28 28)⟩,(R Z1716 u2 2),Z2367,Z3245⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3488,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨Z1200,Z4135,Z1200,Z1200⟩,(R Z1900 u69 69),(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨(R u6 Z638 6),Z3663,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1468,(R u57 Z2078 57),(R Z2694 u120 120)⟩,⟨⟨(R u1 Z809 1),Z3841,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1570,Z2280,(R u57 Z2928 57)⟩,⟨⟨Z1031,Z4056,Z1031,Z1031⟩,Z1748,Z2389,Z3303⟩⟩⟩,⟨⟨⟨⟨Z187,Z3337,Z187,Z187⟩,⟨(R u6 Z1074 6),Z4090,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1798 u67 67),Z2418⟩,⟨⟨(R u91 Z506 91),Z3547,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1312,Z4155,Z1312,Z1312⟩,(R u70 Z1949 70),(R u113 Z2577 113)⟩,⟨⟨Z686,Z3724,Z686,Z686⟩,Z1497,(R (R Z2166 u105 105) u122 122),Z2753⟩,⟨⟨Z886,Z3881,Z886,Z886⟩,Z1622,Z2331,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3388,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1116 7),Z4107,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1831,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u92 Z556 92),Z3603,(R u92 Z556 92),(R u92 Z556 92)⟩,(R u92 Z1412 92),(R u71 Z1991 71),Z2626⟩,⟨⟨(R u71 Z727 71),Z3762,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1520,(R (R Z2220 u105 105) u123 123),(R Z2800 u120 120)⟩,⟨⟨(R u91 Z939 91),Z4026,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u113 (R u65 Z1682 65) 113),Z2353,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z421,Z3433,Z421,Z421⟩,⟨(R u71 Z1155 71),Z4123,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,Z2478⟩,⟨⟨Z616,Z3639,Z616,Z616⟩,Z1439,Z2038,Z2667⟩,⟨⟨Z778,Z3811,Z778,Z778⟩,Z1544,Z2263,Z2843⟩,⟨⟨(R u92 Z986 92),Z4043,(R u92 Z986 92),(R u92 Z986 92)⟩,Z1727,Z2372,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z454,Z3501,Z454,Z454⟩,⟨(R u57 Z1223 57),Z4139,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1912 6),(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R u6 Z648 6),Z3689,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1479 u89 89) u125 125),Z2086,(R Z2698 u120 120)⟩,⟨⟨(R u65 Z830 65),Z3860,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1575,Z2298,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z1039,Z4060,Z1039,Z1039⟩,Z1754,Z2394,(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3352,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1086 70),Z4094,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1805,Z2422⟩,⟨⟨Z513,Z3560,Z513,Z513⟩,⟨(R u92 (R u91 Z1356 91) 92),Z4160,(R u92 (R u91 Z1356 91) 92),(R u92 (R u91 Z1356 91) 92)⟩,Z1958,Z2586⟩,⟨⟨(R u7 Z695 7),Z3739,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1505,Z2170,Z2761⟩,⟨⟨(R Z895 u66 66),Z3885,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u92 Z1632 92),Z2335,Z3158⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3412,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1124 7),Z4111,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1839,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u92 Z567 92),Z3614,(R u92 Z567 92),(R u92 Z567 92)⟩,(R u92 Z1416 92),(R u71 Z1999 71),Z2639⟩,⟨⟨Z735,Z3778,Z735,Z735⟩,Z1526,Z2251,(R Z2805 u120 120)⟩,⟨⟨Z952,Z4030,Z952,Z952⟩,Z1696,Z2358,Z3225⟩⟩,⟨⟨⟨Z428,Z3441,Z428,Z428⟩,⟨Z1164,Z4127,Z1164,Z1164⟩,(R Z1876 u5 5),Z2484⟩,⟨⟨Z625,Z3645,Z625,Z625⟩,Z1450,(R (R Z2061 u72 72) u120 120),Z2676⟩,⟨⟨(R Z789 u72 72),Z3823,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u91 Z1561 91),Z2267,Z2850⟩,⟨⟨(R u92 Z995 92),Z4047,(R u92 Z995 92),(R u92 Z995 92)⟩,Z1736,Z2381,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z466,Z3510,Z466,Z466⟩,⟨(R u57 Z1235 57),(R (R Z4143 u56 56) u120 120),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1920 6),Z2557⟩,⟨⟨Z656,Z3703,Z656,Z656⟩,Z1483,Z2126,Z2704⟩,⟨⟨Z847,Z3864,Z847,Z847⟩,Z1584,Z2302,Z3095⟩,⟨⟨(R Z1051 u69 69),Z4078,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1769 u3 3),Z2399,Z3317⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
