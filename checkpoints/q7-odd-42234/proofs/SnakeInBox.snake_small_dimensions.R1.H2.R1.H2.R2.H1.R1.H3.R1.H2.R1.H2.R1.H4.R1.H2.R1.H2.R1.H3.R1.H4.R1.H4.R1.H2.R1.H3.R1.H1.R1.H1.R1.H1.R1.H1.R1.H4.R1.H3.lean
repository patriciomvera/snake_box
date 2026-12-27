import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2466374 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 17114587327) (lf 548871) (lf 548871)) (node (lf 31339370061861) (lf 16643981319) (lf 31339370061861) (lf 31339370061861)) (lf 140200551866527) (lf 123710025195679)) (node (node (lf 1187977) (lf 3359011) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 123156577386536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377247941) (lf 1071984270166769830)) (node (node (lf 828750302635262088) (lf 3490133) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11363464594523139899412) (lf 14631370824) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480331) (lf 130307900350669)) (node (node (lf 123708011454617) (lf 10200743941) (lf 123708011454617) (lf 123708011454617)) (lf 104466222637210) (lf 5839151175) (lf 141303419314385))) (node (node (node (lf 172037) (lf 141303956250817) (lf 172037) (lf 172037)) (node (lf 101716705222793) (lf 12886089792) (lf 101716705222793) (lf 101716705222793)) (lf 106115691421857) (lf 6510338129)) (node (node (lf 29139004497941) (lf 3211569) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 125356405981236) (lf 11745452199) (lf 11745452199)) (lf 127007083520195) (lf 136905372803273)) (node (node (lf 981886983818403986) (lf 3539301) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855785096552431766) (lf 136353669906516) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449862223) (lf 9298240007367613317292)) (node (node (lf 93469629776035) (lf 14362386518) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311901) (lf 5839069209) (lf 1666398938913718322))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218878664867) (lf 16107315312) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595480224) (lf 6778806307)) (node (node (lf 7822230220957683957892) (lf 3309885) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91882494649641645491191824) (lf 15704965226) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128106595131529) (lf 131407546245323)) (node (node (lf 1302559) (lf 3441009) (lf 1302559) (lf 1302559)) (node (lf 106115288719529) (lf 16107913328) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192777) (lf 140203907735787)) (node (node (lf 99517413531813) (lf 16912523388) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138589) (lf 122610245001371) (lf 141303956185273))) (node (node (node (lf 918828892453732484) (lf 3162383) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703019) (lf 123155503644696) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 130307497435301)) (node (node (lf 7896026205551422750854) (lf 3211591) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959857203) (lf 138550948364346) (lf 3959857203) (lf 3959857203)) (lf 129206509461699) (lf 59930565189677)) (node (node (lf 14966841503) (lf 3219847) (lf 14966841503) (lf 14966841503)) (node (lf 7084382990303170461848) (lf 139653278580836) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5839167571) (lf 9372022478413690945710)) (node (node (lf 127004935774371) (lf 14227767303) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705583) (lf 16980287693) (lf 16980484285)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358969569) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920724719606218145800) (lf 17046683655) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9371810785588751548590) (lf 140202833862815)) (node (node (lf 1204243) (lf 3227943) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 131952670539816) (lf 4228259887) (lf 4228259887)) (lf 8412670172895966150788) (lf 128108608659625)) (node (node (lf 87421711769747) (lf 3277151) (lf 87421711769747) (lf 87421711769747)) (node (lf 103366442524820) (lf 128656283091016) (lf 103366442524820) (lf 103366442524820)) (lf 1679557) (lf 139104396091621)) (node (node (lf 1335331) (lf 12080021509) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 122609976533143) (lf 9445818464107210014928))) (node (node (node (lf 1220741) (lf 9482770506747171700928) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123428) (lf 14362001425) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744825) (lf 15101321425)) (node (node (lf 86321931657363) (lf 3162419) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (lf 8486430125394151096454) (lf 9150666052579048063176)) (node (node (lf 2214830101) (lf 3457383) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023605) (lf 123159664394326) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 69826572574823)) (node (node (lf 55528894275619) (lf 15033475168) (lf 55528894275619) (lf 55528894275619)) (lf 95509714830349899919622172) (lf 6510256153) (lf 2039991))) (node (node (node (lf 237585) (lf 3547567) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 16912621692) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 7181459523)) (node (node (lf 100615582834835) (lf 3309887) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 17047142526) (lf 132503030849709) (lf 132503030849709)) (lf 1044945627757707400) (lf 130857723322570)) (node (node (lf 4228112411) (lf 3391859) (lf 4228112411) (lf 4228112411)) (node (lf 136901614297257) (lf 125359358771296) (lf 136901614297257) (lf 136901614297257)) (lf 123709085573325) (lf 132507192058063)) (node (node (lf 6641602578041397330052) (lf 10201653272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971885) (lf 16980386011) (lf 8389615675))) (node (node (node (lf 1695889) (lf 3293455) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 131951596797976) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 129757741613220)) (node (node (lf 101715094462613) (lf 3195211) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 117660629778496) (lf 3959840787) (lf 3959840787)) (lf 1053955576194228418) (lf 62129722662989)) (node (node (lf 53330676293663) (lf 3441021) (lf 53330676293663) (lf 53330676293663)) (node (lf 1531963) (lf 138553901154406) (lf 1531963) (lf 1531963)) (lf 5839151123) (lf 13577312605488510795824)) (node (node (lf 100617059360931) (lf 1785863) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405487) (lf 1135026967093543068) (lf 69826438225983)))) (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 11274616849) (lf 128104447402149) (lf 128104447402149)) (lf 9371806279240076607646) (lf 140202699612367)) (node (node (lf 10134659219) (lf 3457321) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 12215287860) (lf 7449468971) (lf 7449468971)) (lf 56630151028807) (lf 136904835915977)) (node (node (lf 120407060603027) (lf 3490145) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 139651399532616) (lf 105015777091735) (lf 105015777091735)) (lf 5436465227) (lf 139104396091565)) (node (node (lf 3422871587) (lf 12482723845) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 6510272597) (lf 9445818464106941382832))) (node (node (node (lf 319495) (lf 3162371) (lf 319495) (lf 319495)) (node (lf 8560118009301034107016) (lf 15033171985) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557105825) (lf 141302345490593)) (node (node (lf 117108525670547) (lf 3424565) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622121) (lf 12886392896) (lf 35737416622121) (lf 35737416622121)) (lf 1646665) (lf 9150666052579047833768)) (node (node (lf 12684861595) (lf 3457387) (lf 12684861595) (lf 12684861595)) (node (lf 35737953443865) (lf 131955757547606) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 69826438324327)) (node (node (lf 55528894341157) (lf 15436128358) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187741) (lf 8120967241) (lf 1892567))) (node (node (node (lf 630813) (lf 3227913) (lf 630813) (lf 630813)) (node (lf 129205167055019) (lf 98966247473176) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 59930162274341)) (node (node (lf 118209782161559) (lf 3440961) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751766697) (lf 117660227125306) (lf 106114751766697) (lf 106114751766697)) (lf 58829040083011) (lf 130857655943338)) (node (node (lf 10805829783) (lf 3375481) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184565) (lf 136354475212896) (lf 136902151184565) (lf 136902151184565)) (lf 123709085556937) (lf 131407411994831)) (node (node (lf 1368103) (lf 1490951) (lf 1368103) (lf 1368103)) (lf 9298023808194401632412) (lf 14698586269) (lf 2072701))) (node (node (node (lf 1433759) (lf 3227925) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 98967321215016) (lf 12684992683) (lf 12684992683)) (lf 117111478853827) (lf 1612349146651181094)) (node (node (lf 101715631349909) (lf 3178833) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339638579237) (lf 126456722931776) (lf 31339638579237) (lf 31339638579237)) (lf 5167996997) (lf 68726792429645)) (node (node (lf 87046200935750735069642768) (lf 3359103) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 94905178124558541550665770) (lf 138554169589866) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5704933397) (lf 132507192074449)) (node (node (lf 8486285992611741450374) (lf 15301640199) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372703) (lf 69825498701903) (lf 1720444884026638398)))) (node (node (node (node (lf 1597587) (lf 141304224686305) (lf 1597587) (lf 1597587)) (node (lf 101716705222821) (lf 1490961) (lf 101716705222821) (lf 101716705222821)) (lf 11806208975238779568160) (lf 9371954918371161129118)) (node (node (lf 1220629) (lf 3260715) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 116560312827956) (lf 11879702699) (lf 11879702699)) (lf 98530627489893313900199942) (lf 132506789388457)) (node (node (lf 120409073901723) (lf 3391845) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 125358553464916) (lf 105015642742935) (lf 105015642742935)) (lf 5302214727) (lf 9298240007368016167084)) (node (node (lf 87650737709102135901454371) (lf 13422862408) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738221977645) (lf 6510272585) (lf 1007667))) (node (node (node (lf 1368199) (lf 3227907) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 15435874321) (lf 58827831861283) (lf 58827831861283)) (lf 141300197630113) (lf 1153045214564843680)) (node (node (lf 117110136316053) (lf 3391803) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446957) (lf 1786038) (lf 62126769446957) (lf 62126769446957)) (lf 128106595147973) (lf 61030076801067)) (node (node (lf 1319069) (lf 3342701) (lf 1319069) (lf 1319069)) (node (lf 106115288719541) (lf 15034171488) (lf 106115288719541) (lf 106115288719541)) (lf 1712209) (lf 69826438324271)) (node (node (lf 125905424130211) (lf 16107217008) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021045) (lf 12691900407449786056728) (lf 2039929))) (node (node (node (lf 1679505) (lf 3244301) (lf 1679505) (lf 1679505)) (node (lf 1053944579064430763) (lf 109961363914776) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 1603340847750348836)) (node (node (lf 6715326495144419672198) (lf 3457347) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7084346957107568115856) (lf 126456320278586) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129206509478091) (lf 62129722712141)) (node (node (lf 12819095707) (lf 3473785) (lf 12819095707) (lf 12819095707)) (node (lf 106115288604825) (lf 128658162139236) (lf 106115288604825) (lf 106115288604825)) (lf 8265082710607389065360) (lf 9372026984762366017742)) (node (node (lf 10846892702916925472774) (lf 12885426183) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 35738356244511) (lf 16980386005) (lf 1711436586065690684))) (node (node (node (lf 139273) (lf 3244315) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 109962437656616) (lf 15906250925) (lf 15906250925)) (lf 125908377182403) (lf 16040927463)) (node (node (lf 720660063086346376) (lf 3227987) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33538930286629) (lf 138551351017536) (lf 33538930286629) (lf 33538930286629)) (lf 7315497029) (lf 139104396091627)) (node (node (lf 123708011454623) (lf 3473791) (lf 123708011454623) (lf 123708011454623)) (node (lf 105016045559979) (lf 139654083887216) (lf 105016045559979) (lf 105016045559979)) (lf 14295802005) (lf 132507057856689)) (node (node (lf 1384489) (lf 15704342535) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 12913153249393488019486) (lf 141304358887615))))) (node (node (node (node (node (lf 286739) (lf 140203773386943) (lf 286739) (lf 286739)) (node (lf 10920724719606218145828) (lf 16644104312) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200551833775) (lf 123710025162959)) (node (node (lf 1319057) (lf 3227941) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 125355600674856) (lf 1433647) (lf 1433647)) (lf 7822338331541218279556) (lf 132506789404901)) (node (node (lf 1269787) (lf 3424599) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608667668) (lf 123158724870216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432133) (lf 130307900350637)) (node (node (lf 7084274890716363292816) (lf 10201636888) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844155546) (lf 6376054855) (lf 141303419314353))) (node (node (node (lf 303109) (lf 141303956119745) (lf 303109) (lf 303109)) (node (lf 128105521225897) (lf 13422960712) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744829) (lf 6510338081)) (node (node (lf 46732801155093) (lf 3244337) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 126455917625396) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 136905372803241)) (node (node (lf 1286173) (lf 3359079) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 1957999)) (node (node (lf 1351717) (lf 1785861) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 8120885273) (lf 2089209))) (node (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102816082665643) (lf 16643981329) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 7181492323)) (node (node (lf 7822230220957885309060) (lf 3162431) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91882494649641645356941328) (lf 16107618416) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1044949476249747652) (lf 131407546245291)) (node (node (lf 2214846491) (lf 3457393) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719513) (lf 16644784248) (lf 106115288719513) (lf 106115288719513)) (lf 101553310987325458780586000) (lf 132507192090831)) (node (node (lf 125905692598437) (lf 17046683653) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472885) (lf 122060489179290) (lf 140754200363192))) (node (node (node (lf 647215) (lf 3211535) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 125354526933016) (lf 3020251173) (lf 3020251173)) (lf 55530505150531) (lf 129757943210180)) (node (node (lf 1253401) (lf 3227975) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 139650460008506) (lf 3557187619) (lf 3557187619)) (lf 129207314800843) (lf 68726792478797)) (node (node (lf 8191210140627843104918) (lf 3375485) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9150449853405433594024) (lf 128658296356966) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 5704933443) (lf 1974385)) (node (node (lf 100617059377319) (lf 14228185172) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 16980287645) (lf 140754468831420)))) (node (node (node (node (lf 1204357) (lf 141304358969537) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218129416) (lf 17046757502) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9371810785588751548574) (lf 122610245099727)) (node (node (lf 1812111379) (lf 3309863) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 136350717116456) (lf 7449485359) (lf 7449485359)) (lf 8412670172896167501956) (lf 136905372803303)) (node (node (lf 102815008792731) (lf 3318163) (lf 102815008792731) (lf 102815008792731)) (node (lf 101167217803412) (lf 131954818023496) (lf 101167217803412) (lf 101167217803412)) (lf 15906480325) (lf 132507057823949)) (node (node (lf 2617548835) (lf 12080685108) (lf 2617548835) (lf 2617548835)) (lf 35738222026805) (lf 14967038103) (lf 9445818464107210014896))) (node (node (node (lf 1351813) (lf 9482770506747171569856) (lf 1351813) (lf 1351813)) (node (lf 8560081976655523119240) (lf 14362484822) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744817) (lf 17248821471)) (node (node (lf 99516071190675) (lf 3195187) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 138550545711156) (lf 16040583343) (lf 16040583343)) (lf 8486466154191170060422) (lf 9150666052579048063144)) (node (node (lf 4093878293) (lf 3359083) (lf 4093878293) (lf 4093878293)) (node (lf 31339638497305) (lf 125358687682646) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 62129856897071)) (node (node (lf 29140078370853) (lf 15301640197) (lf 29140078370853) (lf 29140078370853)) (lf 95509714816837451367415836) (lf 8120868937) (lf 2089191))) (node (node (node (lf 368657) (lf 3383707) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 17046683665) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 7181459491)) (node (node (lf 118207768879251) (lf 3350935) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783081) (lf 105565599039546) (lf 106114751783081) (lf 106114751783081)) (lf 1044949476249747592) (lf 130857723322538)) (node (node (lf 6375596059) (lf 3424627) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297241) (lf 126458870415456) (lf 136901614297241) (lf 136901614297241)) (lf 123709085573321) (lf 132507192058031)) (node (node (lf 8412490009117514285188) (lf 11274616839) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971869) (lf 15101288605) (lf 8523833451))) (node (node (node (lf 1302663) (lf 3326223) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 136349643374616) (lf 7315365933) (lf 7315365933)) (lf 97926090784102505085681668) (lf 1062977070777794724)) (node (node (lf 88520954929289) (lf 3244363) (lf 88520954929289) (lf 88520954929289)) (node (lf 11289668610479358230546) (lf 14631305280) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 1053962173398221003) (lf 62129722662957)) (node (node (lf 53330676293661) (lf 3473789) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638710399027) (lf 139653412798566) (lf 34638710399027) (lf 34638710399027)) (lf 12470386349580669698066) (lf 1657386792661942320)) (node (node (lf 127005875298467) (lf 1785991) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405471) (lf 1135030265628426396) (lf 1720444884832075870)))) (node (node (node (node (lf 1335431) (lf 141304224751857) (lf 1335431) (lf 1335431)) (node (lf 101716168335497) (lf 11275477032) (lf 101716168335497) (lf 101716168335497)) (lf 1581121) (lf 140202699612319)) (node (node (lf 10403094675) (lf 3522857) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (lf 56630687899719) (lf 128108608430249)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819308727) (lf 117661971955796) (lf 12819308727) (lf 12819308727)) (lf 5436465223) (lf 139104127590605)) (node (node (lf 6644097059) (lf 12483338298) (lf 6644097059) (lf 6644097059)) (lf 68723570860085) (lf 5839167561) (lf 9445818463007429755056))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 15033573472) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 17248821457)) (node (node (lf 117110136283283) (lf 3473717) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695688745) (lf 13423263816) (lf 62125695688745) (lf 62125695688745)) (lf 5436416071) (lf 1925227)) (node (node (lf 1286299) (lf 3178861) (lf 1286299) (lf 1286299)) (node (lf 66524816023593) (lf 136353804124246) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 61030076833871)) (node (node (lf 88255274378863047984037892) (lf 15704342533) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472891) (lf 6510157849) (lf 1892535))) (node (node (node (lf 630829) (lf 3260681) (lf 630829) (lf 630829)) (node (lf 129205167022243) (lf 12215058456) (lf 129205167022243) (lf 129205167022243)) (lf 5570617411) (lf 1603340847750594628)) (node (node (lf 100615985488019) (lf 3522881) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030833321) (lf 14631256122) (lf 132503030833321) (lf 132503030833321)) (lf 1486230763086635074) (lf 1941613)) (node (node (lf 12819112095) (lf 3408249) (lf 12819112095) (lf 12819112095)) (node (lf 101716973658265) (lf 138553498501216) (lf 101716973658265) (lf 101716973658265)) (lf 132505178579145) (lf 131407411994799)) (node (node (lf 56627600613411) (lf 1491079) (lf 56627600613411) (lf 56627600613411)) (lf 9298010295745849426076) (lf 16980336845) (lf 208915598884972))) (node (node (node (lf 1695903) (lf 3277077) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 12215189544) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 1612345298024710182)) (node (node (lf 101715094446217) (lf 3211601) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638579221) (lf 128655746220096) (lf 31339638579221) (lf 31339638579221)) (lf 7315497035) (lf 68726792429613)) (node (node (lf 123705863954589) (lf 3383707) (lf 123705863954589) (lf 123705863954589)) (node (lf 94905178124558541550665754) (lf 139653681234026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 46734814781461) (lf 132507192074417)) (node (node (lf 8486322021408760414342) (lf 15301927012) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200686117047) (lf 69825498701855) (lf 14093884496544365527102)))) (node (node (node (node (lf 1597603) (lf 141304224686273) (lf 1597603) (lf 1597603)) (node (lf 97318121808009) (lf 1491089) (lf 97318121808009) (lf 97318121808009)) (lf 11806208975238511067168) (lf 9371954918370892693662)) (node (node (lf 29138736029715) (lf 3309867) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 117659824472116) (lf 11879702695) (lf 11879702695)) (lf 98531217785703672605851654) (lf 136904835899593)) (node (node (lf 120409073868947) (lf 3424613) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292327) (lf 126458065109076) (lf 12819292327) (lf 12819292327)) (lf 6375989323) (lf 8855504637150434525356)) (node (node (lf 11208532131) (lf 14227767301) (lf 11208532131) (lf 11208532131)) (lf 35738221977629) (lf 8120967255) (lf 811091))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 10994520702001000833058) (lf 15436226662) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7121298999747529801888) (lf 6913040483)) (node (node (lf 117110136348821) (lf 3440955) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446953) (lf 15033876576) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035271) (lf 109412288176133265261609034)) (node (node (lf 12684861589) (lf 3285391) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974313) (lf 15302606948) (lf 101717107974313) (lf 101717107974313)) (lf 62128917192783) (lf 69826438291535)) (node (node (lf 99517413499043) (lf 16643981317) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021037) (lf 14967070923) (lf 25233924152))) (node (node (node (lf 1417373) (lf 3260685) (lf 1417373) (lf 1417373)) (node (lf 1053944578930204834) (lf 116558433779736) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 130307766132933)) (node (node (lf 7895918115861830975622) (lf 3178821) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855234388183685070992) (lf 128655343566906) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206375243971) (lf 62129722712109)) (node (node (lf 14966579355) (lf 3506553) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184553) (lf 131956697071716) (lf 136902151184553) (lf 136902151184553)) (lf 8855378520966094717072) (lf 9372026984762366017710)) (node (node (lf 10847144907794593103878) (lf 12886007872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 69823350956091) (lf 15101239453) (lf 208915598770236))) (node (node (node (lf 270353) (lf 3277083) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 116559507521576) (lf 12684992677) (lf 12684992677)) (lf 117111747322053) (lf 15638257831)) (node (node (lf 828750302635278484) (lf 3277139) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11363464596172608782372) (lf 139650862661696) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027432139) (lf 132507057873101)) (node (node (lf 106113677893785) (lf 3506559) (lf 106113677893785) (lf 106113677893785)) (node (lf 105016045559963) (lf 138555109113976) (lf 105016045559963) (lf 105016045559963)) (lf 14295793812) (lf 141303419347153)) (node (node (lf 26940786663461) (lf 15704580202) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309471) (lf 123710025195735) (lf 141304358756543))))) (node (node (node (node (node (lf 548883) (lf 1153061708313116862) (lf 548883) (lf 548883)) (node (lf 10920688686960707141640) (lf 16912449543) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 140200551833759) (lf 123710025162911)) (node (node (lf 1450129) (lf 3162407) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 126455112319016) (lf 3288719403) (lf 3288719403)) (lf 8412634141899923931268) (lf 136904835916005)) (node (node (lf 32437673631771) (lf 3178841) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447589) (lf 125357748158536) (lf 103916265447589) (lf 103916265447589)) (lf 1712333) (lf 139104127639757)) (node (node (lf 8264866511433774596240) (lf 11274616837) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103366643761306) (lf 52232641470535) (lf 132506789224625))) (node (node (node (lf 565253) (lf 141303419248833) (lf 565253) (lf 565253)) (node (lf 128104984289417) (lf 14227767313) (lf 128104984289417) (lf 128104984289417)) (lf 106115691389105) (lf 53332689952801)) (node (node (lf 46732801187861) (lf 3260721) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 128654940913716) (lf 16040452267) (lf 16040452267)) (lf 127007486189767) (lf 132506789159081)) (node (node (lf 2214830107) (lf 3408231) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 139652204838996) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 62129856929895)) (node (node (lf 29139809902627) (lf 1785989) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 6510256201) (lf 2040039))) (node (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361732267) (lf 16644186232) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 6913024067)) (node (node (lf 10256524826167014998022) (lf 3211583) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97318524526761) (lf 16644489336) (lf 97318524526761) (lf 97318524526761)) (lf 936859236700815496) (lf 130307900137643)) (node (node (lf 4228128799) (lf 3482023) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184567) (lf 16913219708) (lf 136902151184567) (lf 136902151184567)) (lf 101553901283135817486237712) (lf 132507192090799)) (node (node (lf 125906229469349) (lf 17046741118) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472877) (lf 15101288661) (lf 8523849851))) (node (node (node (lf 9961593105864873607174) (lf 3244303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 126454038577176) (lf 4094042157) (lf 4094042157)) (lf 55531042021443) (lf 129757943210148)) (node (node (lf 88520954929301) (lf 3342663) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187603) (lf 109964048269376) (lf 3557187603) (lf 3557187603)) (lf 129207314768067) (lf 68726792478765)) (node (node (lf 1318945) (lf 3391869) (lf 1318945) (lf 1318945)) (node (lf 9150418326558640242840) (lf 131956831289446) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 5704933395) (lf 1657386792662171728)) (node (node (lf 127005338443943) (lf 14362001415) (lf 127005338443943) (lf 127005338443943)) (lf 11732417495893935505438) (lf 1008926177527169180) (lf 2089087)))) (node (node (node (node (lf 1335429) (lf 141304358904033) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 10200743953) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751483038) (lf 140202699612375)) (node (node (lf 5570207763) (lf 3408169) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 138549740404776) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 132506789404873)) (node (node (lf 120407194837147) (lf 3342687) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366241058964) (lf 136352864600136) (lf 103366241058964) (lf 103366241058964)) (lf 1941709) (lf 132507057823917)) (node (node (lf 2885984291) (lf 1490949) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 14430036119) (lf 8892402629997261095088))) (node (node (node (lf 1613957) (lf 9482770504547611443392) (lf 1613957) (lf 1613957)) (node (lf 8560118005452542083208) (lf 1785873) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744801) (lf 15101321377)) (node (node (lf 117108257235091) (lf 3375413) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 139650057355316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489772093574) (lf 8855486620552901755048)) (node (node (lf 10805813403) (lf 3391851) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119913) (lf 126458199326806) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 69826572574799)) (node (node (lf 55528357437477) (lf 15301910628) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187765) (lf 5704851481) (lf 2089175))) (node (node (node (lf 630801) (lf 3178761) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 17046839422) (lf 102816082649251) (lf 102816082649251)) (lf 5570601027) (lf 106993846205060452603936802)) (node (node (lf 100615985504407) (lf 3375425) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030849705) (lf 109963645616186) (lf 132503030849705) (lf 132503030849705)) (lf 1044949476249731208) (lf 1071986469458493610)) (node (node (lf 6375858207) (lf 3473779) (lf 6375858207) (lf 6375858207)) (node (lf 106115288703145) (lf 128657893703776) (lf 106115288703145) (lf 106115288703145)) (lf 132505178595529) (lf 140203907735759)) (node (node (lf 8412526037914533249156) (lf 11275395112) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697964) (lf 14698586317) (lf 8523833403))) (node (node (node (lf 1433735) (lf 3178773) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 138548666662936) (lf 11879686315) (lf 11879686315)) (lf 97926681079912863791333380) (lf 1892455)) (node (node (lf 101715631349911) (lf 3293515) (lf 101715631349911) (lf 101715631349911)) (node (lf 1482805) (lf 123158187999296) (lf 1482805) (lf 1482805)) (lf 1679437) (lf 68727060930637)) (node (node (lf 53330676293657) (lf 3506557) (lf 53330676293657) (lf 53330676293657)) (node (lf 34638710399019) (lf 131957099724906) (lf 34638710399019) (lf 34638710399019)) (lf 1744981) (lf 1657386792527724592)) (node (node (lf 127005875364007) (lf 15033171975) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117051) (lf 1826911) (lf 1720444884832075838)))) (node (node (node (node (lf 1597575) (lf 141304224751841) (lf 1597575) (lf 1597575)) (node (lf 128105521160359) (lf 12080021521) (lf 128105521160359) (lf 128105521160359)) (lf 35738356228145) (lf 140202699579599)) (node (node (lf 10403111059) (lf 3162411) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 105565196386356) (lf 7449468967) (lf 7449468967)) (lf 56630687883331) (lf 136905372803301)) (node (node (lf 102815008776339) (lf 3195235) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416639143) (lf 14631469140) (lf 12416639143) (lf 12416639143)) (lf 6376005711) (lf 139104127590573)) (node (node (lf 3422904355) (lf 12885426181) (lf 3422904355) (lf 3422904355)) (lf 68723570860077) (lf 8120885333) (lf 1007715))) (node (node (node (lf 1122439) (lf 3195139) (lf 1122439) (lf 1122439)) (node (lf 32438613270563) (lf 15301640209) (lf 32438613270563) (lf 32438613270563)) (lf 141300197728417) (lf 15101206689)) (node (node (lf 99516339658901) (lf 3522869) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416605737) (lf 14228570196) (lf 35737416605737) (lf 35737416605737)) (lf 5436416069) (lf 61030211084387)) (node (node (lf 10805813397) (lf 3195245) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023577) (lf 138552827412566) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 61030076833839)) (node (node (lf 95119098552483) (lf 15704563818) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665325) (lf 8120967193) (lf 1761463))) (node (node (node (lf 9887797121271134814212) (lf 3178765) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 102264782405656) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 1603340847750594596)) (node (node (lf 118208171532435) (lf 3547567) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607917) (lf 123157785346106) (lf 132504104607917) (lf 132504104607917)) (lf 1486246156383649867) (lf 62129722712165)) (node (node (lf 14966595743) (lf 3424633) (lf 14966595743) (lf 14966595743)) (node (lf 136901614280873) (lf 139653010145376) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353741) (lf 140203773485263)) (node (node (lf 56628003282983) (lf 12482723847) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808193998979228) (lf 16980336797) (lf 1711436586065690684))) (node (node (node (lf 1695919) (lf 3277079) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 102265856147496) (lf 11879686309) (lf 11879686309)) (lf 117111747289283) (lf 1612349146650951718)) (node (node (lf 101715631349897) (lf 3244369) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538661834773) (lf 131954281152576) (lf 33538661834773) (lf 33538661834773)) (lf 5436448837) (lf 110016824881924623630434348)) (node (node (lf 106113677910169) (lf 3408255) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124558541550600218) (lf 136355548954736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 5704818709) (lf 132507191877809)) (node (node (lf 8486322024707362447494) (lf 15435874311) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200686117039) (lf 69825364418639) (lf 17249067231)))) (node (node (node (node (lf 873787397950718084) (lf 141304224555201) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289445) (lf 12482723857) (lf 128104984289445) (lf 128104984289445)) (lf 11806208974138999439392) (lf 9371950412022486253726)) (node (node (lf 46731190509587) (lf 3326251) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819243183) (lf 14631206964) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 136904835899561)) (node (node (lf 837756402579759250) (lf 3457381) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292311) (lf 128657088397396) (lf 12819292311) (lf 12819292311)) (lf 6375989319) (lf 9298240007368015970476)) (node (node (lf 11476967587) (lf 14228168788) (lf 11476967587) (lf 11476967587)) (lf 68723839311925) (lf 6510272537) (lf 811059))) (node (node (node (lf 1122313) (lf 3293443) (lf 1122313) (lf 1122313)) (node (lf 10994736874783114616866) (lf 15704342545) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545776) (lf 7181475939)) (node (node (lf 6641530511650192507012) (lf 3522875) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91880723694654925561987088) (lf 15302312036) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107132035269) (lf 109412288176133265261609002)) (node (node (lf 1286293) (lf 3375473) (lf 1286293) (lf 1286293)) (node (lf 101717107974297) (lf 15436824678) (lf 101717107974297) (lf 101717107974297)) (lf 62127843418185) (lf 69826438291503)) (node (node (lf 125905692565667) (lf 16644087928) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021021) (lf 14967070875) (lf 17249018089))) (node (node (node (lf 1679517) (lf 3293453) (lf 1679517) (lf 1679517)) (node (lf 1053944579064422562) (lf 117657945423896) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 130307766132901)) (node (node (lf 7896026202252887867526) (lf 3195205) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8855301943827497320592) (lf 131953878499386) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314784459) (lf 68726792478821)) (node (node (lf 12819095703) (lf 3539321) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184537) (lf 136354743648356) (lf 136902151184537) (lf 136902151184537)) (lf 8855446076609906966672) (lf 8855513644349823500462)) (node (node (lf 96218610196643) (lf 13422362631) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956079) (lf 16980385997) (lf 17249050861))) (node (node (node (lf 401425) (lf 3178785) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 117659019165736) (lf 15906218149) (lf 15906218149)) (lf 125907840344261) (lf 131407143297191)) (node (node (lf 828746454143238280) (lf 3424597) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11363464596172608782356) (lf 116561655005256) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 13758980293) (lf 132507057873069)) (node (node (lf 123705863938201) (lf 3539327) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015911211163) (lf 139654620758136) (lf 105015911211163) (lf 105015911211163)) (lf 1761367) (lf 141303419347121)) (node (node (lf 31338833174565) (lf 16107044871) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866551) (lf 123710025195727) (lf 17114718431))))) (node (node (node (node (node (lf 548899) (lf 141304359002353) (lf 548899) (lf 548899)) (node (lf 10920724715757726105608) (lf 16912539772) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 7084410014100092207262) (lf 140202833862863)) (node (node (lf 1712273) (lf 3211559) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 128654135607336) (lf 3288719399) (lf 3288719399)) (lf 8412670170696942895236) (lf 128108608659657)) (node (node (lf 1270031589472165906) (lf 3211615) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103366442524836) (lf 126457259802696) (lf 103366442524836) (lf 103366442524836)) (lf 15906513101) (lf 139104127639725)) (node (node (lf 8265006124671624773776) (lf 11275378728) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 104466155389082) (lf 12617996332616565440534) (lf 141303419117745))) (node (node (node (lf 1122437) (lf 9482770506747171700960) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 14228267092) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389089) (lf 1585320401457250336)) (node (node (lf 83418980732527781374738436) (lf 3309873) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (lf 118211393151171) (lf 136904835670185)) (node (node (lf 1946378261) (lf 3424615) (lf 1946378261) (lf 1946378261)) (node (lf 35737953542169) (lf 14631485526) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 69826572574827)) (node (node (lf 55528088969251) (lf 15033171973) (lf 55528088969251) (lf 55528088969251)) (lf 95507501207548606221221916) (lf 8120967253) (lf 2040023))) (node (node (node (lf 7379454313395251101828) (lf 3514795) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102815948431523) (lf 16912449553) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 6913024035)) (node (node (lf 87421443301523) (lf 3277119) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783085) (lf 16912924796) (lf 106114751783085) (lf 106114751783085)) (lf 8560226109437932765320) (lf 131407411765419)) (node (node (lf 6375612447) (lf 3359091) (lf 6375612447) (lf 6375612447)) (node (lf 101717107875993) (lf 17047437438) (lf 101717107875993) (lf 101717107875993)) (lf 114912858317001) (lf 140203907735783)) (node (node (lf 125906229502117) (lf 1187975) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472861) (lf 15101288653) (lf 8389615723))) (node (node (node (lf 1302673) (lf 3260687) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 128653061865496) (lf 7315267629) (lf 7315267629)) (lf 55531042054213) (lf 127558718357668)) (node (node (lf 84122774184073) (lf 3162443) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959840803) (lf 116561118134336) (lf 3959840803) (lf 3959840803)) (lf 981897982156300482) (lf 68727060930661)) (node (node (lf 35736342749209) (lf 3416479) (lf 35736342749209) (lf 35736342749209)) (node (lf 9150449853405433495704) (lf 136354877866086) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 5839151171) (lf 1657386792662171696)) (node (node (lf 127005875314855) (lf 14362402902) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405495) (lf 1135030266031079580) (lf 69827243532351)))) (node (node (node (node (lf 1597573) (lf 141304358904001) (lf 1597573) (lf 1597573)) (node (lf 101716168335525) (lf 10201735192) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588483047582) (lf 122610245099679)) (node (node (lf 5570256915) (lf 3424553) (lf 5570256915) (lf 5570256915)) (node (lf 4228243499) (lf 139649252048936) (lf 4228243499) (lf 4228243499)) (lf 56629748359235) (lf 132506789404841)) (node (node (lf 102814874558611) (lf 3408225) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163456660) (lf 138551887888456) (lf 846777897163456660) (lf 846777897163456660)) (lf 1695823) (lf 139104396091597)) (node (node (lf 2886000675) (lf 1491077) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 122060220711062) (lf 9445818464107209818288))) (node (node (node (lf 73735) (lf 9482761497348356702400) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 1786001) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728441) (lf 123710025113761)) (node (node (lf 99516339626131) (lf 3391797) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 12483739706) (lf 1450033) (lf 1450033)) (lf 8486466157489704943750) (lf 9150634525732254580904)) (node (node (lf 10537361557) (lf 3441003) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119897) (lf 128657222615126) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 69826572574767)) (node (node (lf 55528894308389) (lf 15435874309) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187757) (lf 8120868889) (lf 2089143))) (node (node (node (lf 368669) (lf 3211529) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 92369177608216) (lf 129204361715875) (lf 129204361715875)) (lf 6644342851) (lf 1876069)) (node (node (lf 118208171548823) (lf 3408193) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607919) (lf 116560715481146) (lf 132504104607919) (lf 132504104607919)) (lf 1663051) (lf 129758144315562)) (node (node (lf 10805829787) (lf 3252619) (lf 10805829787) (lf 10805829787)) (node (lf 106115288703129) (lf 131956428636256) (lf 106115288703129) (lf 106115288703129)) (lf 132506252353743) (lf 140203907735727)) (node (node (lf 8412526040113556504708) (lf 12080701492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401697948) (lf 16980336853) (lf 8255266875))) (node (node (node (lf 1695879) (lf 3195157) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 139648178307096) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 1612349146651181126)) (node (node (lf 101715094462601) (lf 3342667) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538930286643) (lf 125357211287616) (lf 33538930286643) (lf 33538930286643)) (lf 5436448843) (lf 68727060930605)) (node (node (lf 87045020344130017658339344) (lf 3539325) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638576115755) (lf 136355146301546) (lf 34638576115755) (lf 34638576115755)) (lf 5704933445) (lf 141303419363561)) (node (node (lf 6715398561535624495238) (lf 15033491552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691372719) (lf 69825498701911) (lf 1720444884831944766)))) (node (node (node (node (lf 1335443) (lf 141304224751809) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 12080783412) (lf 128104447402121) (lf 128104447402121)) (lf 11806208975238779568176) (lf 8265145767599913156766)) (node (node (lf 84672462880915) (lf 3195179) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449600047) (lf 109963242962996) (lf 7449600047) (lf 7449600047)) (lf 56630687948871) (lf 132506789388489)) (node (node (lf 120407194820755) (lf 3375461) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639127) (lf 123159530176596) (lf 12416639127) (lf 12416639127)) (lf 7449747535) (lf 9298240007368016167116)) (node (node (lf 6644129827) (lf 12885991488) (lf 6644129827) (lf 6644129827)) (lf 68723570860061) (lf 5839167513) (lf 1007699))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 15302008932) (lf 58827831877675) (lf 58827831877675)) (lf 106115288670369) (lf 17248821409)) (node (node (lf 117108525703317) (lf 3359035) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672361) (lf 14362787926) (lf 62125695672361) (lf 62125695672361)) (lf 114912455614661) (lf 61030211084331)) (node (node (lf 12684894365) (lf 3309933) (lf 12684894365) (lf 12684894365)) (node (lf 66524279021593) (lf 139652339056726) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 69826438324303)) (node (node (lf 99517145063587) (lf 16107044869) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 8120770585) (lf 1144050660230742198))) (node (node (node (lf 1286289) (lf 3195149) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 105563317338136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97322144410151951708749891) (lf 1603336999258325028)) (node (node (lf 118209782145171) (lf 3424579) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607913) (lf 125356808634426) (lf 132504104607913) (lf 132504104607913)) (lf 113813212455107) (lf 68727060930667)) (node (node (lf 10671579287) (lf 3449251) (lf 10671579287) (lf 10671579287)) (node (lf 136901614280857) (lf 126459138850916) (lf 136901614280857) (lf 136901614280857)) (lf 132506252353737) (lf 140203773485231)) (node (node (lf 56628003266595) (lf 12483354682) (lf 56628003266595) (lf 56628003266595)) (lf 1564735) (lf 15101239501) (lf 208915598884924))) (node (node (node (lf 927837191354318982) (lf 3195163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 105564391079976) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 13208364209366475784230)) (node (node (lf 6789122479188201341064) (lf 3342673) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 29140480991253) (lf 136352327729216) (lf 29140480991253) (lf 29140480991253)) (lf 7315529805) (lf 132507057873125)) (node (node (lf 123705863954585) (lf 3441023) (lf 123705863954585) (lf 123705863954585)) (node (lf 94905178115550791936065562) (lf 138554572243056) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1531270608053633044) (lf 141303419347177)) (node (node (lf 8486322024707295297670) (lf 15436144742) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117023) (lf 69825364418591) (lf 17249067199)))) (node (node (node (node (lf 73733) (lf 141303956250849) (lf 73733) (lf 73733)) (node (lf 128105521160357) (lf 12885426193) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421881) (lf 1843297)) (node (node (lf 46732801122323) (lf 3178801) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (lf 118210990497987) (lf 128108474212521)) (node (node (lf 981871590655615122) (lf 3506533) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12282290327) (lf 131955623329876) (lf 12282290327) (lf 12282290327)) (lf 7449731143) (lf 9298226494919463764140)) (node (node (lf 11476983971) (lf 14362001413) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 8120885321) (lf 679987))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736881380318609451) (lf 16107044881) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933595545760) (lf 6778806339)) (node (node (lf 7822122132367603810436) (lf 3277117) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494582086001678942224) (lf 15436529766) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 114912455598217) (lf 109412288176132714901618730)) (node (node (lf 1548445) (lf 3408241) (lf 1548445) (lf 1548445)) (node (lf 136901614297269) (lf 15705260138) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192781) (lf 132507192090855)) (node (node (lf 125906229436579) (lf 16912449541) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138605) (lf 14698504347) (lf 16712016057))) (node (node (node (lf 1679533) (lf 3326221) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 14630977560) (lf 1417261) (lf 1417261)) (lf 111063963566275) (lf 128108474179749)) (node (node (lf 7896026205551489900678) (lf 3342661) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827497287824) (lf 136351925076026) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 120410416439491) (lf 59930565189709)) (node (node (lf 14966579351) (lf 3187075) (lf 14966579351) (lf 14966579351)) (node (lf 136901614182553) (lf 138553766936676) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609772716176) (lf 9372026984762097385646)) (node (node (lf 100616656707747) (lf 13422878792) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956063) (lf 16980385949) (lf 17249050813))) (node (node (node (lf 663569) (lf 3277089) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 14631108648) (lf 15906349229) (lf 15906349229)) (lf 125908377215173) (lf 15503777959)) (node (node (lf 828750302635278472) (lf 3473749) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11363446580124630417428) (lf 117661166649416) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1679563) (lf 139104127639781)) (node (node (lf 123708011454621) (lf 1187973) (lf 123708011454621) (lf 123708011454621)) (node (lf 104466222637226) (lf 139654889193596) (lf 104466222637226) (lf 104466222637226)) (lf 6376054867) (lf 132507057660081)) (node (node (lf 31339370061863) (lf 16107233392) (lf 31339370061863) (lf 31339370061863)) (lf 140200551866543) (lf 140202833862875) (lf 17114718399))))))
set_option maxRecDepth 524288 in
private def p2466374 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37c1ab810099e316545154cef9456019c4e3809101c21ea4676c595148933ae15d876699d31c8c3374ce78e4e1faa672cbd70ca9338e31e865499c313a42e148d3900e1f8a424c84911a5212e4b8884b122e195266fc7310cdd33762f787ea99b71f645d0cba112353366398867099af0ce42224cd58e4619c2669c5671061334631e86df08d2194a667c7c70dba1f525e2c63d17771b54329483592c220d241bc83708ca2f1244ecbbb00c920fe44e84d3107e23ba666c6bf0d7a13cc2694ccb8f8e1b745d54cc981420bf25d1c32905c20e2c17d485590aa01524aacba312a9331e233865290670b94418c833106133162fd8a2e99870fcc2214cc1873a1f5a65fc0a305f932f63298ba31235239e4af88e6879f116c27e8488879b0f3c02d83cc9977206c65d85e1123932ee3f185e30e1d312e2aa8c4a9973079c117491d878e247265bc5070a06198a65ac5dd184a1f8c2ef891c9967143403085df0e3d32c62848482995f14242444cad994e32ae38a8bce9953329c3888bce994f1f8c1e28bce994b05440ae844099471d342a6879099430d640c080fe993f0f0c1844c9d92b21eea64dc0b901f532663c9829f0f11325e2ca899a992b09f403048af83ba08b2420c8af1082324e4a987ba99231c8c6274c8f93661b744d54c8d84f60182645c9170e52212c4b887f299131f4c643cc1112c5321660b83029207255c4814c838f522632640cbf3122d31fe03283e510ce24ec4634c7d8c8631ee249866e98f3071434c86f70cc9145e28a851698ef15e41864c75869a30ba60dc34d183531ce1d6830690d7019441f886a9077219c41d89090bf131c608d85c298df26bc63289aa98db1c2c03048939092224a635c73b0fd5223e4ab888e98d3304448b4c6798c21f5a632c02500463022631c47f0cc5312e38587928e1f1c3c6254c61974222c262fc72918bb18ec3374c5b8c7619ca62cc63b0e5219c262bc5ef0fdd2236626888c98ab0a9c03b4c53891a19ba28bc5170fd5240648087ba98a3259c4574c4f98861faa626c9671231312e3888060982b1eec3948c1498931ca43f646778e6219da421c84312a9311e62187ee988b1fb4621c971109631064a887ba987f25544ab88d0987b210c4aa87ba98771fbc29087ec90ef258443b4c398dce2fb2618cc31115930de1d98380986b304c3f74c338e5a1faa618c84b12e21fba617c2d7088530b61dc8380985712040304891871a1f5a422c845112130a63d088ad12e6251a613c60b09c6170a612c71500c1308e4a98c2192ce259260fc84112ca1f5a60ec1c5060d306e16b8444983313942e148b5909222d248ec3c500c124064a98967115e0bfa423c847120123fe48e894511fd305e5e088b2982b1fb4609c951182325cc4b84c0f97e62542606c95512ae2502605c4910cdd302631d86569113253c44448b7909622da603c2e1180b008c01082fe98071a5c5ffc47f0999218e0328bff10c5300637f87e297ff20dc43b810697fb181431c4bfb90ca238e4a788e297ab2f544574bf987861f8a5fbc87b113324ec44c4bf585c20e4c17d4bf392e6248a5f8c50900c12fbe233865697db18ec32a4beb877e0182142c28504752fa6473895f11b52f9e33386650a161c340304bdf8a662f7a5f2c2530da12f8e31e86dd0d752f864b1892b92e624aa5efc2ab00ed2f7631e86be97b71c945a54bd984860e0a5dfc7ad17012ef65de8b4d0f8e2d4c59c85cf0f962efc5aa4bd792322f564b3895297a71eec5a84929928a24a25d3cba700112f361be85c2977f1eb45ea4bbd97a62d4c5de8bbf049628cc4d48b3909ba2f325eac7a317012f4e5de8bbf04a2094c1258a3313de26a43e28b551672139427184dd003a01dc030811b08022f2e09f83809783211448e4bbd977e092c51989a917962ef45aa87c516a62ce40898bc0977b2f2c5df824b146627bc4d48b390232044c5de806117a314343644bcb9796170c59c4bcb977e09441258b39146627bc4d48bcb16aa1f145a98bcf8ba62f362ea80609797184c3088076979320dc04f8bc5906a00225e0c5d300c12efe4f78a3317822d545e28bbd0da22efc59c84e300ee2f1e1ff8386978b2f045aa8bbf08020e1a5e0cbbf146626a43e28b53178a0e143e28b53077a2f025e2c6cf0e0a0ef41c24bbf946627bc4d48bbf02622ce408c8bc3177a2d543e28bc116a61c143674bc38d961b4413f850100c12efe5df89a913de28cc1bf815917861b2c3688501178a007459c811309c6018403b827d054e06825e2c4e516712f0e0ac8a3313de26a415580770eaa14bc5aa86cf0f8a2d4c59c81130e092f0651989a90f8a2d4c59c83bb09ba01825dfc11b16712ef63ab875500ed2eee431885780aa20dc42b4bb98e4a19c25dbc833013e20c64188008976b13943674bb3814a2ec600480551062257c42a4baf84e60dfa382c7070e0a01825d6c3ad07012eae1ce87d49753127426f845e974f019441a896110c52e96431806497471f4c5d0c84312d12e7e22d86c8973b0d1c07f4b9b817215ea5c6cb8d17152e661948ab0971b2e340e28b9795622e561998a7297272e4459485b115fd2e462cd859f16052e3e559859f156d2e36191830717172ac41948a9097132cac2cd8b4897032e045c18b8796262e162cd8b169707169c2ca8b2897032c84599859116a1) (q (ReplayFast.packedGroup 6 0xf9c55a4dc389c61b226e0c78b0a521e4a6cdcd9b15f936fe27187510d9136f602084ca9b77138c29b4db999121fb2498c945126136de02081009163255c458492d92ce24b26dac12d087d36ce12182ac9b6311f4335496592ca254a6d7c15b070136b637d86fd00c136ae38287e29b53092c1bf486190c201926d3c27304ad369628486689b4716c457e4da18be61fba6cfc0a1074a0bf26cec3a50fad20ee41d806490bb0154485885c9b37167c5894d998dae1f526cbcafd0b622c5a6cac35b0f85141e3c585070f21359e6b387649b27321c6954d9182fe11026c7c7c50fa920d641a80089b1b0e241bf48dd92c223721d9c3b30fc5362e0c08b809b131a9c3e14d878d4e2e026c2c093025e03026c1c19d039d360602080f69aff067c1bf4d7d901625c64b887669af7010407f4d79808213326bbc729163525964b389650fa935d6137837e886710cc55a4d738e621faa6b7c25306fd35ae239866292871e9c5894923829e04b40c244338f522c843da8b13123610cc3d487b516422c4c5c085a314b6010465044338f522c843da8b13123210cc48dc59f15f9246658985a314b510ce21983410f521ed44ce80c900822e040c0843f1ade0402219c7a90f6a10cc58f8825170110ce18f8919163235ac18f87a916421ed45898341133a2e042cf85a315fa296c34f80c903020104117810108660304097838092331ebc59287b316360d043d487b50c761ca45908b131702167c2d1881d15fa296c59180410f8a1b9c48c8c5f091a160c3f5897712f2255c4a2891b1286194c3b284610a72131248cc9251246259c4b98919127a19543b381a3055e089a6b8c6e71ad1345e68b89229adf0eb41d880c09adb20942ab87909ad70d0460ec3ad183935a63b38d678faa3596610893e9ac711f43314c6d870e0dfc0988bc28e331c3463647178e2e017c38c4d618caa196431f846a90971b5431e884b19cd357e3f6840b87b62ac2204c40b00e210226aec5f70fdd356e5408b4f16aa2b546acc2bb07b6105a6abcbd505f535562f185e100c1354e2ee85df00c135462a087250dae1d926a7c7bb181e19ca6a3cadb071a2bca4a4c9490f4134fe0dc866498ab00e462a4d37805200b42bd4d3593d601da692c2e1155d2ffe0d78bff19f933c65018076998b1e8c3d68b32990318ec31e8b6290c3257c4304bff982e0bea526c45b09d128de3378c810ca5015e02b8a451a2a28bc51b8cc5146528de02b8a450b36345243ac5c91701031603280c510ce24ec43a4a2385c20bea47fc8ff0cad01660d18bec80af28bc02b85cf144e34542e48cf080af01645208a2f1a2a1e9402b85c5146615f469a86a11a7d284e3e386dd0fa5202e3e28cdc80d31f143e940598f4a28ec6a78d1500ae28bc2e28a331a6a34543d28a3b1492015c2be8bff1a7e1a9c51b8a130c761b9c02c806908c2194c48c891b12ce255c49f89690ece1f4c50d82bb0f8a28844058a4c80b31e9451d863b0cde24944b3896500b101a60438081091a124c69240599a2a292402b8a2f0b8a28cc03480590fa61b9c69b8a3680d329243e28a2280b301643e986e7146e1a6c69a40598fa61b4c3738d4680af292403380870106015c02c8a270bd601a431c4d4f8e52288e3d18a4c80d334543d28a3b0afa021c04089c700d2202440f8a4d14821f146a78a231aa228dc31d86e71a921f4c2468969098a255c230891b0ca5354634d84cd099611cc2574d4f8b26345247ec95711f935363e28d3a9a97255c48d4d498f8a1b9c62f8d190fa5345668a8a2a9a8f198c51b4d45803202546704d438f961fb2663c63b0dce331a6a0c7230d9534ee4b38d3a9a7f021c04089c700d2132c2668471095d34f667d87ea97ff1a6c5ff4d3b92ca1f4a69cc945128534de23f8d358b32288a699c3db0fd934c62498c5c9a5f1b546714d2d8d2e1e4a432c86500c9244e391878e9223244c4884d2b8f8e34a636b87d29a4f006408d8ce09a4b13145114d238b9e2e025f0cbe10d7933162e28595144d019e0338cc50f462912405c80b010a020c1f98345088534863e48d1f87261f5a68ec3290f75331668a8a2b198a019a3fec5bb0ffa1b22448c7c911212ffe043808117fd331651785ff0b3628ca033cd15198a01a4033861b0b8a187268dc7bb0dce255268ccbf312c525c64b88d1792e624f268ac7b51435344e64387d69a231f4c687cc870fd534364aa87ba9a171f5c684cc3d12d1224e449820a921f30844874d078e4a190c3374ce9891a33a2680c0991a013416059830c9a070d8c05c83669a0311842bd4cfd835e2fb2676c1af0cad33166628ced19fa28ca673c7cb19cd33f667e8a2699ff1b4c3294bfb97f6019267ec5a70f4e2912662ccc519d933ee4bb892792ae249a5f7c1af05f6305c5f74cf981a233ce1a180fe99df034407f4ced944e28ac6768a27010233bc0418cf301fe283c2cb8a2a99ef0e243eb4cf399de28ac51380870106020403489c700ae25fc6798597141e03e4060801919f21e9425784cb19ed33e65138a2b010e020403489c700b225fc67c84890b26288c34884af098933e634d8cf78b26288a67ac1af181133ce1ab8cf299e316445194cef944e28ac6768a2719de28ac6788cf38b2e283a678c0830102015c4bf8a1b01920d2c060810099df020c0408067138e33bc6788a450f52) (ReplayFast.packedGroup 6 0x267c5158a2913ca2a6c1968e35035e30c4170895312a22ba46268c51182238c417d87ef0fd62cbc1c8838f07c60f8431e87371c7319545d286df10ad38ce54e8e191c520b847198b47134627a451689a514fe28bc5a181af18620cb471a8aeb12a625447188c4d18a2304459f865505f61fbc3f587370dbe1b841c88e3787c60f8444e4e35865a1eea719cb391c3238a431e8e33134a29fc5178b3f1c6230c45754e338b362df25fdc7a9156d147e3d48ab8893700cc1f087eb0a3e2fec24d4e318bc61784717c705123a1f8a69aca2f1a6938b658c8b490b222caa715c2e1117938a63e68b469c4b389458a40c587c20312713c8bd12e9389659c8591164d30c61ed8c31138d388e7118333065229c2711ca77065a2a52710c9771086387e3dd8e1d94e60cb454849c78716271a70dc7cd15a538665a38b390bde2c9a70bc2450d99385629385310995384e1298c6c9c232a042cd8a7c9c1f14fc29d889c9c1b02ec1e083089c1729cc19b8a529c132b0436e8abc9c0f2a042d88a789c0b05540c24e03854a0aa40d04e0184a636b43654dff9b5a1b22296c0750a5a1b444c982549bfb1f243e38ada9bf71f1c59f4cd98c8633626fccaaf08161fba6f8cdf11bef2dcc36e8b609beb2b0c6738ac09be71c9435d4df196e637ac5b04def990237b636e86529bd718f43294cb5996a2db436e8b5a9bd314d43af8de780e2186a6f2c06f00d6186a6f1c76f0eee1b226f0c7c90f8a2b8a6efc15f01b537766ee8ddf0b6216dc5304ddf960616d452c4ddd96a229ac2d98b0c93d727dc4f54ddb82be03825edcbdb1699020604080469b0729cc1988a52996b1b5c3738b58986f26f4522806094172d242da8a62940f2af44eb8a9093ef27dc59485a314c1280e09e857a939f019c2e689ce93ff1f2456949fb84da1b2a4fbc59b0b6a29724f9c94b0b3625824e6c017139927be3e48d210fa61b9c55049eb96a22ccc2ce8a6a93cf2a7c54d859b1551278e36489930e41277e36589db8cd2261e0ce898693af06bc5fa49d3957a0d2c53149cf8b7617444c98060939b02cc4e4c30b061209ec0e549c785c20c940d782fa938b139422f49938d9209cc368498b82da0cc420e498784de07224bfc1ad17d925ce40e8cb4803b26e400e4961934225824afc99d12bd255e4cb8956929f263c4a7494d938225324a5c9a9129525264de8948928f27144a34945936a251249dc999127524d64c58934922b260c48a490b9362242a47dc9ad11f523e64c388f891db264c47648e9934a23a24b3c3e7186d232e4bf88ca806b009c01a40858056360a03bc2990109011e01380468087009c0214045804e011200fc079005e007a00ac01500ed004e00980768023004403b401d93fe00724b0c9e70039257e4f1801c92af276c00e494f93a600724a6ca070039252e4f7801c9293280c00e4947941600724a2c9fb003924ee4ef801c926b273c00e491593920072485c9f7003923ee4f9801c91f3273400e48ed93ae0072474c9eb0039232e4e3801c80db01b400e406b80d6007201dc03b003900e601c801c806b00d400e406f80de007201bc03700390156465805480cb242c03240099216002246cc90b11d9216e49d885a907b24ec41e48a592762292429c93b10a521a64a788689073253c41c4883929e220a438c94f10e121464a788508c9b258432642eb92c20baa46bc961126923564b088e8912f258444b486f92c221ba42fc95f10bd230e4af88c2912b257c44a488592be22123d0c9570f41219e4ab8866917b259c4a448b992ce22e2454c973115106664b981989157235445e4457928a115a3d0c94b0f4122a64a387a0910325343d0464d922a19322b5c8fb0ad521a647c856a88af236422b486791ae115a175c8ab05d5217e45482ea833322040cc406590d2019242dc86700c9015642f805490b3216402a483d90b60152004c83d001120e641c8008946f18ec51b4ca9903632a26a7c63b1a9d37663928c7c8cef190c33b4dd786be36222a1c35f1af50b0603e82c0857f01f415f42c380fa0b0a0b7c07b02dd05c603d8170814f008405342bd80fa0af20d9c0230365076601881d883b700c40ed44998066126224dc033093511b6012846c88d70094235403f80fe150a00fc01f007d151603f85449bab1f145d54dd38f8a1fb25f1c7c717c5360e1378d828767205c1d94cb186a231ca042c0851ba530761a68c1c995f00b4658455f805a32ba257c03b095d12ae01d84aa895b00ec25644a9807612a2243c02d090d011e01a80468abb021c2af4559810e15622adc0870ab90b7e043855a817b00a405e40bf805202fa060c02901810b6e04282da85b3021416c4285810a0b7a0c1c0830305010e01a8042808b00d4022426184c20a120c2c08303092f7e01d8bde81b300dc06c40db806e036a06fc03701bd037601b80dc83eb00e40fa41ef807207ba070c03701c1120e0168482818700a406142dd810a0b720c3c083030d07ce01c81f283ef00e40fb41f1807207c2244c02d091112160168484891700b424541cf8056073a0e5c02b0395073601581cc839300ac0e449238106248a6c2c0291b09293627e8a4c879f00b41e74dd384da0b726e8c16d064e10626e7c13f0bd6017c1ea4dcd8f622e026e5c4e30d9d37262a384c49b8f208435187c29b8b166457e44338866))) (q (ReplayFast.packedGroup 6 0x2aa42c887a71535356e5538729154532ae65587e297b7169c54f4837935222a432b82e7106d26a6320863f106921f632081da909728ac4258b5310fa173c58b487d96aa1f345408a3113da0da476b8aed07b60e2c19289a910fa271c5118b4903462f6c3f6897d1092393c6ad4bdb9cf6199437f87090f4a2f6c5a749ad8e622d3243ec32507160f6c3e682e1115a314445b8c11119e0dcc1b887ed0fde10640a582910a420494430886b10fa24340b885970bf126a65408b551dae2bb41928b51188615b45c08b550f9a2a0476b8aed07b61fb4391838b064a2d447438b49146626a41b4857d135a1f8c5e782770b562c0c61e88d11ab61a5c3c54ed78f9a28cc4d482e1195a2d240d78ed7194e38bc3698b4d0c7a195448b88a90ac21e9c5944ed7946626a46568b49035e1f341708b51065a3a1c1c487bb12a625644a88c51108a304417f80a314c23b5c3f68a33135232a47178ed9969e1c9c5a64ed78ada0f5c55d8343087a0abc10181d1064203445c045638ac6159441a4ed5855e110a062c3e301893b4e3d38ebd8b222cd2425cebd10953b462b08b369d9f16443d38b369d9b15b47634e69803e39a2017c02f0062081a03cc07900fa082a765c56d1d932b14763c7b517013b163d88b6685170a2c14a82029d87113c45e4ec1937a29146568b5c9d7f210c45d49ad9a2a26b275eceb51d7715b45c085a71cc13ae643c887b1072226474e823c9d6f169c5454eb58b223abe3d38bfa8c47188c20c49ad935a32ac4d685d50e1e3aba759c72915e12fde0838bf704793ac63d38b30936b0da43d48df8935b26b437f8709136a1c9c4dc4eaf8e0a3ab65ad872716b13aae31e8b2e9d531ea45584ea78f52263a752c7a908153a8e3d38ae89d431d9c3b282b31c1d3a7e3d489d09d3b158c32487a09d3709243654e99871605a420c4e938ac21e82741c7a914e539f6170839112b7029417e484b9456212c3e68e8316fd212e5158e7d1096256c5bf4e8f82aa1102737c015002200e24adc95b0bde2922723c2fd024e0dca722c7b5166929267368b34938316d453644f38d7a13cc35f495b96462a345bd8e6f16be2c8c546832d0f7625446088ac70fde0f841f187eb12a6314473c895b122222e47228a47140a0b844e08a4905f60bf40d28e471d1e2dc474b8ba518d61cb45b48e9316ed3a5e43b8897047a0ddc04581069d1f2c8c2e88e8e9c8f1fbc1f083e30fd6291c5028123024e04a474783770c4e08f428b8897174929263f783e107c60e241c88e4693831c8c52489c11d2e2dc44c386d10d96137438185d100c13a5e3988e7e9c8f1fac7238c6b0e5a1cdc5b48b7716e23a4e37b8e8c9c8f2c8c4df8a47140a2e9442b84ed1d26391a74ac5b1161d3a4e52489c10ba215e40308e8f16e23a4638186689c8f13b457c8b230e4629244e085d100c23a3c5b887030d9609b41228249132629242df84e309ca391c4a64e8f94922704673873116ee2da438c8e8d8d061992737cb7b065a1eec563895305c239bc73fc7b316d139161968a47140a0f6c72287ed0fde14842f987bb12a6257462888b9109239fa425ce830b9e212c5904e8b8c7a1b7c35e4a21835e18ec67e873d144138e631e87391c713a260b786269c8f00446528096909729ec19689e1144a2674513884b0be617c43dd895312ba2f3c6268c511172212473f8ae7078a32b43f18b190da61c1c0d78e469cff0b841ed838b1cfd3a1e0d7884114453a160d786589cfb28ac73e8e529c8b25f44248975117225dc45882e107b60e2c7224e7d9cfa3a0e2e78b249cfb173c73e8a7a9d03022c09388638522218a73fc2fd06e6105c6e884190116049415880a710e2219273ec84b128717bc4a14e4799c62c72425c99d144e0b844258b19195a2b9c1ed838b064a391c3f74e438116390a425c99d144e06bc6188ae719522c7c4258b1d1c5f174c2ea8e2e9cf71a1434a8b4b0e522d3a73cc32d1cb30b8472c4e7785fe15ce3cd85730cad11b6227846c9ceb158c2b288309ce7034407d4e7187b60ccc6234a218cae2e9427c8856932f265c5108af30fc6178c3824e6f835e18ec68049398dea015449c4e6d8f6a2b1a735ca3913ea2272734c2c1041534066268c510cae340417f4a2b9456399e3da8ab89ccb16c45804e6383aa074c5d34e618f6a2b1269bc7bb0f6a387265dcd371975397e333866304fa072272eca8b1c962dd272dc2bb082d39661c78e5783560bea712c20b0412062c0ed4dc585761daa515ce25145637145a24e538f522b1a6e2cb81168e2c9c6e28e53153939563d48a909ca7394c70c8e2905c21e9458a85610b222d3471f8b4a9ca71bfc3f186630a1204fc2f24dc58d36325664a8b170b262c0a64ac5911b8928ae7128a2b192a2d12728c84912f9325664a8b389c9f1c24726c6950cc932565fd8599134a28bc580847f0d36199c3318a030e263252725c2bb064a105a724c35d0f85391e4bb897512fa22c445c88491c8b0bf41b98dd10832049404581431c87041c053887110f139062498b009c7f190c39888bd1c7725d43f54a2b968a2a745158b469c6311fc5884a2b9c3238a471d8b3314fa0cb46218a2b13421fbc3f583db156e2ba47188b2f0e621ecc5964e3d9c6a2d4271dcb390b362d0a719c7b316cd389659d8e250a3e2d1470c8e291c662ccc4d08b3714fa) (q (ReplayFast.packedGroup 6 0x2baa744c3db0fdd393e292855a9c7b000c2e78e52871f0b841c78f0297a71ca43d98af080072f4c56280031d9a2c82001cbd300062d0a36cc6f70cc5000e36c8ee117a62a2c36c80010fa220ac71e8b5106561ae42b68ac50646290c50088270ec6104c1c987cd05c21fbc3f583e307c234844b4896312da22c445b89110b9a17443da8c371666097c2cc8b0d1dd206bc1808e4f10c2000c4788051025215143134e4f85aa1fac39187ef07ae29144de85170e6e189c5b781651b5a10ec13886ca9c7b2d4471e8ebb164138f65a88e3d15152f4e36c8e8915020cb47278bd29d133a241968efa9d1339ec36c4e3d8ada1f347778e470ada1f347778f0c8db31b644bb88431d1238f45404f41930e1b3a797c9870cc93a2636c8e891d9225dc4218e351e5d3a267a08e8916853d1e5b7863d16b937461ed838b1ba13a267a08a7f1d121b627a0c6d912ee210c2e78a8d1e6b38d45bd4e8992ee210c71a46d99e6a3a245a98f410db23cec70c46d98b9e2d4a29ec53d0db21d927a0c7cd1e820002744c7cd00023d1c3f787eb07b63a245bd8ac515ee206c5ba8e338e5238ca744cf4d158e166c7224e0f9c1e3a220b7c16f1ea3216c43f4f4d8f9a3d1c3f783db1e6a00042e78f511e993d4e3da8ab29ea31f343f587290b362c9c3d88f4f8f6a2afa7a6caeb10362d027a5c12f012602f27a4cab110362b0a7a3c5ef1e6a29242e78e671c313d165588f438f6a2ba279acf351e7f3cfc5a84f418fde1fac1ed8aed10362d3c3948abb0f662d2a79fcb171e7b2e0c79dc7b515753ce644b823c9e6b3b1c79a4f378b4e2ad279acab51e67169c5624f31834a0bfa664c2e107223322797c5a714f53cb658f87290f662c6a792c3e307c22e92000c0011caa3c92795c6f312fd3ca61ed8f1a9e4f1eec7908e1c9e4b0004791ca911e431ed44f34f1f8f6a2a4278ec4fb0ab13c6e1c68f1982da106250bca170022005400989349e27166c59b400180022ce4000851f1e253c5e09c81009e2b2af43d98b569e272d0c55c859b0f6a2c9a788cc870fdd3c2e58d8729163d212e2d38b4280030004547884b065a3b9a75ac8b512de3482425ceb500022a3c5aa884b11323b9e5be8e318f522b220a4c1491dcd226659282e107263a1c5b08d2112d222c417e80990b6238c42bd40019096000444c8a8090c7218c55d489995762264196886291332aec73d88638f522d42276c84105f9000675a884b06d23784276800110c622647724efb9df63872780c01311f122662f78a7d11321e9c54548999e163872431cee51c8e272c50882e1072617cc2f88d2112d2258c45888b718220bf41b983710fda022c431400186d23784000832d10d23b9243cc013129121a62f78eaf0d733c04562400185c20e4c7238f0d1a4225a44b188b1116e30445118e5905fa0dcc1b88c570fda1fbc0d2808b052217cc083887910f621c444c80a7047a1ae43d0886900023c14787c7a71451391e17083931c8d3c3617083931a4225a44b188b1116e30445118e5905fa0dcc1b88c570fda1fbc0d2808b052217cc083887910f621c444c80a7047a1ae43d0886900023c142da8a429c8f36744b48963116222dc723494392863b926cfcd9d18c2367a782c5f10be60b841c98d2112d2258c45888b718220bf41b983710fda026c43144ed89da29cc78287a915153c2e2f78eea9e0b29cc77dc59b1dd71ed453e44ed9d6a0da44258de11df60c8c27687a90f861e943d38abf156e34842f7859912c62acc60886a10fd635863948ac289db212c1b48de11d6a3bec19683db07c20f8c1708393164226ec4de8a451402290c5628f011a4225a44b5896312da352c4588d39116e304448887eb0b9a17443da84ed00c22ccc0288599161a3c1443588df11ee3ba40d783010252189c2a286e71ac13ba65908b5d1dd611fc04c830103463a445b7872716ea1a5c33344ed865a2b1459083e107c613b47808a43140229144de89bb0b9a1744030825f10ae3c145d244ed89da014c1968b21158a0cac78087eb11620f6c5218a01148a26f41f083e307ae0b842e880610f6a2ccc2cc8b0d1e0a216c001887f060205bc0d7862709ee3c2a001c85b1dd221cc00180a69e170cb457b832316ba3bac04c830104023c2c313876d02ca2dd416a84429e17290c5008a45137a26ec29c8e0f16ea1c6434b8f0985aa1e4a783c73116cd3c166358e329e0706ac1804f018bde3bfe3da8b329dfb1ea450c4efb9dde3bc41c982e111620bf404c8ef30af61ea45038eaf08fe16645594ef98bde3aba77bc7a90f4a2afa268c3e107c60b841c985f10fd221945d2883910ae3a5c26886e30c921aea77ac4dd0ab13bce3d48ab49de325a46904eef87260b84690896911620bf404c89d710860f6c3dd8eea9ddb11fc3354eeb96422b1457b8b5d0af611fc0408b0d1bba16641a18b3301a203f2774c85b174a21cc74b80a7011a022c3d086b906ed3b9e1708e5905fa20f4045887b020d15ae00180070ad53b9677087ee9dc70b844b4896311621e8445b837306e2065c35c823d009e06ac083809f06013b8651589749dbf02941804eb785c239f417e809f020d3ad64258eb71d6a3b763d48aba9db724a44404eb79db63adc5404edb9d762d4476bc32d1cf71eec727c95314573084690484b9456212c5558e4f0b9e2a62727ca9f17b6) (ReplayFast.packedGroup 6 0x21f45348181068610fc5e9c3c51aa521f62ec85af163d0a460bc844082971f34170838f10fa33bc4148a2301172f4c0a582911402290c57b83db01150a463dd895d10920a447968ae50b3e3d12740c7b515610a461ed82910815052e51187cd05c22dd44fe8a3f15ea0f6c1c587bb12a6254462888b918220bf41b9837118761fb40a58e8097a7288c3e683691e5e3ce457b87bb12a230443f58bd31bf13ce63e683db1e5a39443f74f2f8f9a2dd4791ce7115e933be40e8cee9e1f16dc53681811e1e2cd467c8ac69e1f167c5874cef961e2dec0408ac70b6e29b40c083431e1e33bc59a4f0f961e167c5bd487d871e21f47878829119a288c0948e5d916a31444ae88cf1cb9288e196832515ed04a609488cd0f9a288c79187230e4e1ca4797895d10923cb457887b115d1288e46687cd14463c8e3f6897712fa210c4248e5d8f763972511c129119a1c8c39387291446173c7918f2f8f762bdc5b78b67138e250c5ae4f2392ba212472e8f2d1e3316545734a239e323c8a466c3db08162bdc148cf4307b616541488aea811739741c588d1119e233445888b918223964511837301160dc2796c38b1cb53ca6597894316593c8e57589c716753c6e58e894316353c6659f894316790a462e78ae682531f34170861f16ea27f451f8af5065a0f6c1c58f190f76254c4a8895d18a222e4608884905fa0dcc1b88c3b0fda1064094814b052205ba78ccb75065a2bd41c582e10f76254c62881db0bb22c7a787c81d16f639165638e45168a3c362ca85c5164521f63e6887d0fde25dc4be884310923cd440e8e351cbb2bdc1c58e5c90fb0f6c43e897710863cd440e8af71cff388c3dd487d87b60f841f184b10f9a0b843f587231cfe2be457b8e2315ea265450f89d919ce1ca439687bb15e62bc4792886512a625644a1885111123134628884515de39e40d78e87072238dc78186e9003e195443e82069cff1f343f5881d16ee2b1c3948e7e9e0b168c3d88b349e0706bc37482ff0caa026c4d44ee386623ca2767cc2111213a8e7218e999b3e2154741c6ed0fa5367e1cb87d6871f0e3c72a8d9e9c870e54707c6ef0fa9367e1c78f2282db0cc40b6841a997f169c54c4bf78c8e074c33849438dfe1a1c79786ca921f116c27e848489a30f6c78c438f80022a3c1c784d11dcd2266487862689a32d5419685a711310e3e0008b5516fe13441c78ecf164913460008b5516fa1344447c5a716491da66d2876890f714fc27c87648ed319a4332876f0d2e2e7c24145658b622c42268c00116fe0e3e2e78b46846b16d45aa416f9ea205c20a4c8b105f9000e42e889b07260b840a440018006000476e408b98761fb40d2814b05222e943938f388003000c741808b00060004721816f0f9a0e4c11a85f30be217bc1c78d2112c630443f68e9f1e1e11b61708963116e0dc4148837312d222c4769806510b62e9444d887b1dc615942b18107034a3b7a1c7c7cd128508d63e68ee4840b1994334869b0905080675a81da82df05bc75241db865632fa0b7c82102de3bcc77e8e9f136a0b841c98d2112d222c44b188b712d624c469c87e903b6080410286ef056e18843b4420585c234844b188b70f9a0e4c1f180a50be23c9443b809f020e0ddc4b488b11da625ac49884d1032e15c43d0420186020804310876b1369076e17083931da61f345fa82fd1cb239f40d2809f09a106ae63082fc82df367c74f8d2112da244475187cd12c630443f588b712d222c444783db07c20f8c1c982e108da013c02981ab071e2fdc04f85a51c1e3c94435886502de21dc47b88511112189c083801f0a8a0ddc39482b7046a076c1024e0f8e5a1cec56187b316c92fde7968ab488db34844b689111d461f344b18c110fd60b841c9896911623b4c7798bf700a2029418081a5035e16942368e0f1e4911b647e88dd0ac61e84236857697ef1f343f582e1072622c476983db07c20f8c7078bf71369391e7928e971d3a20d2707c73b1ded367e1f083e307261f34170832b1b3e34844b48963116222dc6088bf505fa39643f581a5014628944f08b1f19ce1cb474b8f2482932fd40a48e0e9c87022c1c980030f9a0b842b68e991e0617cc2f78ea51e0a3c347238d2112d2258c45888b705fa390c1b94f0d864a3d12782cd210f9a0b841958d9f12de212478d8a1f13b23c12781c7cd1d4a3b9277cc47f0af53a660018ef91d313bbe100876a9dd30adc37787669da7008401183009d9b1bb43b24eb98f6a279275bc7b514513ac63da8ac29d5301f43b54ea380fe01ec313449b8f9a1fbc1f1849b018a161a74cc0030002022c77087cd0fd620844da8e198e523bda707c377034a08f24dac7a91585022e0458e830005022e00180011c32022c7698b228117205c40989b512ee25d44be88b91092022c7668ea897ef216c43f8e0e811722c43e682e1163e27f44db8af507b60e2c1928e99082e0bf4511837306e23964158808b034a3ae475b49b58f9a0b8475889b50be617bc75183db07160c9415d87ed082e1cbc39388d1119e22c445c8e5905fa288c1b983710116049c0d28bf6936b1f344da4ebb95ce16945724eb18f9a2bd41ed8c571d6138f62a0876a9c3338f45a280030002204c70c897d10922d0475d8ecd87b6392e1c58e4a9c33000c3e68ecd07b61fbc3d38e189d9b00040018ebb902e)))) (q (q (ReplayFast.packedGroup 6 0x2a2c53980478f6a29f453f85c5011500be2cf8a7c800700bc1c78047136a000c3e68a2b12ea38643f6400388da26d42c3861f000634844b4896b1a72258c45b8c111d3e3bf40cb86ef0dda0b841c988b11da61fa475785f500a221da0cbc7e90f9a1d9428b805187c60f84435890d10ca0b841c988b11da63c9447e87cd0bf215843d0819709ea01442bb8e9d0c96192604f883880a3014c02840038fd20f841c987cd05c2320c74f8efd1a4225a44b58963116234e445b8c111cfa2fd417e8e59034a027c32480030ec919261f083e30f9a145c72345879de6171428f449b8f9a22ec4bb858688db26d469087cd12c6304470c87ea808f00bc1c7804709363b5c5628a4314020e4c3e68b430f6a2ccc2fb85f51a42258c60887ed08da193224dc6491a4225a4458849b1dae34844b188b712d634e44b48ac50fd2290c50089bb07261f341708b430f6a2ccc2fa864d0ac222a435b87650dda1bbc43bce371dde2eda35bc5611402290c7928b4311fa0f841f189bb0f9a0b8430f85cb0b8e30dc12f819709ea01442bb8e9d0c962f220cbc3e107c62184083c8f10b2600fa028c87705c2014427a8577013e3a5c083819706ed19362e28b208c933ad476b839317ea06946908963116e0b8417e80991cb20f6c57b8ac507c20f8c5218a0113761f345a185c51642076c73e809f14d6060468a8b330bea158479288a91d2e192441a458786e21adc3f6449b96ea33e458f85951d622cc2023c02f008e288c7978c05018b39ec57b4047805e34bc02380c5065a11567308b32818b3b8406240038dda000a062c7cd0fd61ca473d8ec51665011e1c7802f1a5e1f34712832d065629ac0c08ee51d6a3894196832b14d6290c5008a45064639745908ee10ac21f3417087eb19ce1ca4396864d0132027c08080c5008e12c4690896912061e842c384550935193679283930f9a0b8418081a5035e34844b488fd0f4215dc227864c9cbb389419685c5168539163d986b09c4b1f3475a8e251dca3b8472240038dae000a722ce731cba3912739ca0113c316544f04e5d9cf6290a722c7cd0fd61cb467383e107c62fd40d28e5905c20e4c17e8f251456254c3dd8b211cfa3a5c69088ab915625ba712c5c51c4938ce3dd8b429c4b39ec5a14d2f9dae2dd268ac3431ce533e62e28b40992712e422c8484980b0c9479c402f805e0e3c6028e52987f06bc6974c058b92147a600c7eb19ce1ca45b14bd386e23afc3dd402f805e2a341c785c914fd20de478803e8723177c5e9414b978a04a66348ce68117165453d402f805e052c511812914461f34170808a829700bc040814b071e20dc1c88b7b1e1e2c3a1c8c38f072230024eecbc11101250e69c87648723250c1c849b1965626663da8abc87230cb43dd8959108a26644cb89530f9a17641c885d9187d0e461708c51180a31344ee8b0515fa06bc4d882ff0ae60e4445e49998bb2266461fc5c91475266668a8999195a2c02612c07f1d5128ee2d58b1493b31f341f089b98e5e1fb2389c7131849250e2cf8942932f01e40d78a34932b06041a1843e92872c042e7891b8b2a2bf2466c59f16010f1e2d58b0480570f1c37f802b005a19a2041c5951235019e0338082906f2ddc2e48b40872318fc3208a3a810f060467c402f82960e3c0178a23010e04a65bb8af91e6a0f6c61f8f2c810f288c0438129119a3972043ca23010e2dd479c8af6810f288c3e680871e721eec4ca8a1f13b2254c4a88c4d18a2304473c87ef0fd6339c39187290e5a2bcc578894315de3a1c1c48391132e38dc4d88ae6810f1f34791402f82960e3c0178837010e30045bd4087871e391419687bb12a6314473c82e1180a25644228c4d09621f341c789b91cfa021c64981af136201e417f8857014615cc42788bd003e18fc3208207006228ea649c5c916752f4e5e98daa810f0e3c2f68e251926020e04180870c7138962e489a49927177c4b949b9865a1eec4a98c4d137206bc74383890bb2289c4ce85df1b5634bc58e49b99372176458c49b99372289c4ce8cad162926e62e785df134a28bc4b948378f9a2dd45bb832d19260cb44db89fd082612c41708c4d18a239e42ec8b1f13722d6c0d782ff0f76028c2b9809f12b2254441b884519df213c4508cc9803e29061058207050e0b024dcc5df137229044b94c478c8622f243ec595163d00be258814b0f9a0e3c43e802f140a291c5bd8f35065a25644a8884518221fbc3f583d707c60f8456387290e5a21945b4885111123c14536801f03020d0c76a8e24805f0e3c623802f180317245a14bb785c20e4476f4a3b85c2396473e82ff176e21524d8c4690dd23a12017c7cd05c20cb43dd895312b225446268c51108a304460287ef0fd6339c1eb87230e521cb42ec8cc90b2a26c478a81af00f20bfc2b9809f005e1f3441b8f2493633ca43d889b114762d8c1e3cc01078e25ca664c32d14b63c6c55a818116320d0c7438389087d311e1c78c4706561f341708cc90fd625dc45885d91642028c17f81af1d822d0a664ce331589311e19587cd05c21eec4a9895912a23134628884518221fbc3f58ce70e461ca439685d9188e168c66485af1631332678d8f2903b61ec41c48c0116c5311e1958cc905c2301472c81af00f20bfc05189e11e4a3c0c71b487d8f9a2dd45bb832d188e26e452083d71586) (q (ReplayFast.packedGroup 6 0x2c6364dad801636b2659c00b19651c3e005870e995b002c6564973801625ca48ec00b123932a60058ca8979f002c5e74be780162f9a030c00b00c12f0e0058bc28e0b002c3824fab827e04cc1c14fa989fa139a7d3c27705b93e8e098811c9f3b09bc12a48cb9196205c4a4881d129623a42e785a712bd3e6e137830c9197002c1e18fa311963e6c6d58f9d0fc61c4c286871b1f4b09f41834fa38672253a7d0c13508813e7e09c81849f3b002c4658ca911d1355e6ab87ba932b14544ca4f9b8baa23a25d8c309061a0d540e54391827a0c22101c00b072106b62fb83df0fe1069e31d81ad034e0a2c10141a797da25fc0d342039cc62e94101826710ad0a2e0ea828b0ce10e4640e8390835b06b40d3c1a717613e660d482e305fd3ad61a0832097eb3ad45fa4f978faa1e5432a40db82ae036a7cac39903620c0a7c9c38b05c22ffa7c8c5f518d53e3e472801c9edb07c41548f6c9f1b10fc21d8783104d3e2e3988d429f130abc3c64ea78a9e1e224dec3df1139051e29a86c8828b05140a387ee8017002c75389bc9f0f0aec1ce8d689f0b0cfc1854f8386863e060c0843a9eff1f243ea4f7d85ca22f24c7c7c70fad002e4c787b500153dee0a68c7e9ef31c943b34f7786760c2a7bac293050e105a623c7c7188d395e1cc8e569ee7166c4a44f7184a20e1a7b7c51d0cdd3db615086ca9ed70aac2074bc784a22f1a7b4c39d082d3d9e12b838492b70e6c4ad4f658e4e350a7b1c15101c13cbe79787ee9ec3208435087c29ebf06ac3ea4f4d8da61f4a707c6f10fa526861d18e0e917f0ea441e88be883f16d448a43a78616107c186402d8896134a014ccf70701002e00589a0801f1eb44f9400d907a22fc1d3400b805a00a4007800d001616547a64ea38f923a8a7aec35d01ed3d6e3dd88a912a13d661d6837e9eaf1f341f18da08e5b1cb42f887ea9eab078c1f783209ea306044f94f4d8af6257a79cc2510d953cd64f989489e5f30ec41d4d338f9a34ca794c7c519813c8e0c084429e3706bc672cce50f75056e0b0815b07053c5642d89090b2a17e231fc63f0c8220c245dc1af11753c3e03984a89e0b1f143948d689e07040407e8151030d393e2648e4f09993bc62348eef88ca2ec2772c8a912c53b7e0aa818699c706c46714ed58e061c040304ed381720c22762c6a109993b0624a8497174d3afe1e483cb00c12fc63f183c907962fc2646c7e30cca04fc6464eaf8b4229ba754c59714dd211e42385769d4b11642574e9d92d2352c3294e978b8a2d1a743c7230f1539f65aa8591164939e61c0838704e20f52739c38104e20e1a72ec39d0fb530363b28c0d0f753966146818f0475369e1c083850546369a723c1c50cc938961ce8325035e345a70cc63d0e4e194c6a4cceb1a5f313449f4d179a9622c468ac65519f31e7417d4c83867e0cf44f54c2b89e211aa4eec9dd0ca530163e48bbd977a2b52519ca33002600444a54c038c820b8c3d04beb87461bcc3ea4bc98c820b8c45e48e59a921f143738beb11c92ee60198bc891cb1f143948c050fd6147460180330fda2ee40a6863b0dce30943b2886110d623c44728c2b197930de4b587d29857147422484f5093217bc01f4c058f8a1b9c6444c038e521b9c60184b30ec9300e3e286e717d734ec49f4bc990ae289a5dcc7290dce0a4c1448c591a2e1d9a522c34f18e528be0ab80d8944f14744cac14d1749240e2bd813f18551ade7068bea8a3f1a7c131c041099108063218bb8818b004c00a803680cf000c1c783690a3e1f4406283cd104a0e4c1eb806704c621dc1008ac484c7019c001838f06d2147c3e880c5079a20941c983d7157a080610086b712050806513806780060e3c1b4851f0fa203141e6882507ae019c5178ac50d6e29aa033c51f07260b841008003071e147c062899506d21f441e6882500ce038c0218b2104c62c3456287b51339265628f832b1cf503161ed83d700060e3c0628a2f15ee20944ca4a2f9dae147a062c0c50a3e0e4c1708200936b16b4586490394d6298c43bc32d1d0d031628f83db10ee288c062487780060e3c412851f07260f6c1eb8903144e21dc4da8e871329289e28f8ef1065622c442189d70f762d72481c003071e209428f83d7120626d473d8995958a265453549b586460cb421f818114d5240e28f832b120639ec4de49038a3e3ad448149a58b6e2d0a4cec5b70b422cca481c38f0006209403380e300860cac28f83d717ea068c481899d0b8a176c2eb806105aa10f41b287b506562c042d08e7b1665267659089838b6e2bf2481c82500ce1a5c13186650e32172c58a451f80060e3c0138e530a3e3a9245dc2ff182e302228fc81f00ce1ea44c78ca90a3d161e1e281978b9228bc4d28d52804f0f6c001838f032e009c5bd8af7148a26f46548b42804f0f6c1eb83690b0e16bc0138ac715f229b441286b783020d0c2218277027e0f4a013c81900ce16bc1ed85dd0b922bac48e80270052263c4c18181068604022c3c3db07ae16bc35b858690ef2bbc55e899514c51ade40c80670b5e0f6c1eb85c910322bac4d28a5f1aa60604325c2d50881065e001838f00a22c8c1ed81968b0f2b1c57c8a6d104a2652236c2d50f1d098e2ab8c02832f289c4ce8ae719522c52028c5d90b8a2d12001c38f000601420c6c18d04c608f2028ca730f52) (ReplayFast.packedGroup 6 0x195c09584f910b142f60d88bed04d60bea85dc6f90d9942e602b85d10b9a018285bc30b036e00da85ac1371da53d6e17083291eb542ce19e90b18172428a082c859020a21927f1c63d1fc542be13e830c90f3015c00a887899e3015c308861319e142b641a885705c6395a723c057038a391c333850b1f7142ae85390a98b2a2cda853c7b515910b7e31c850505bd429676787ba9f7b015c7de50a380ae3b4c18586b7214309ec47ac13f07a1075e13f827d061d027647888f311ea218442b81d7013a20e284fc0570e0a1b2a84ec05707762f3a780c057002a3c0284dc13320a13cce7998aba9b5f05846d7509180ae175c2ed80609aa71fc467d900899cb2d1c662c7c516892ec65bb87c516f1212e02b9093198a1b4c37f87e10e0a1c1c099813d109642441c2830d0646094c0d18bb116762d0c3ca8ce49097212c8498ad2998b015c42590930fc60f241dc8d551aa6386c5678ad5198a2b8a12ac6cf0d920a9412a4cc58b4e164466250958b522952714c0570026004400a88ec9097015c8499095079235546a98b15167238a442550998ffe1b22714d0930f4638a284bc2a304a9425602b90931b56177c59c85e3162a38a42d387a31685424e02b85d30baa3afc6d5509180ae0ee41c88daa9c5f015c40b8e2ea11f015c23f86630cce280c286827d00c1371e1ad8dc689c3006c2708256a11b015c26e85cb00c141460ab9050a11704d40c1508982260e12843c24b0d9542163988aa4a1071a9481050818ade195a83fc1810c713b3e7678952a0fb1a943c9507b85921e3a83cc2d5088941de02b878b05aa354a806c15d012d088680680570442010a78ec5231e3941d6063806a9a231f146885073871e2a4a3a9c7530eae1d145518aad11ca2a9a838c26d05b141be02b862f02fe36b43c7506d9a66321c7f8506b83c208b2687c7c71a1e284a834c53118a9419e13d837ea0cb1cc451b50639fe241866438e889bdb18f46f6505f80ae1a842ab8f6106ba0d6c0218ec5099611642af505d89fe13a2772cee50fa5416e56b81af14e9281e5038a72a0b3057420350578b8604cc08e505580b617aa829cadd0dce2b5a828c0950239031602b80110189413e31d8652a09b032c0608100a097148c27d855aa0930f3c2e181330a1217aa76dcedb1a0d411e09d83d4a08b015c009801500222532821c4af208313242658503091140fe0208230a04301041174fcf855239ba7c9c5a914b939be02b8e6e804f0bb401348c3873a230a033c2ed00cd386636a8e1880071f94001400185da00026f7c6b31bdd338e3708ce28eb7015c09780608eb31d6403a875a804f1f9401348c3874a230a033c1f900cd30c63e68c309d8300cc760400385da000a3b4c6f70ed100063f280009c7f1f2c71f4e638062398a26bc4d71f9d3c6e1968f1a9cd726bc7354d5f8f9a357a744c7cd1d113d561928f929caf0c9472b4d9f8f92367a721c7c91c8514b629a852c99bf190c66f49958f92408203fc07f1329289e0198a2698570d047aa444b889630aa81ec7a31c613ffe2958ffe9f3b06747ce4a2f812a28ba81dc4c90a4a133281cc0570026004400a890aa06f015c0098011002a255a06dc09501b540d6056809698ab015c62a4e6f802639ba75ecebd164540ce0d184610cd540c604d82fe9ffb26e47fe502f930e0dfa816c5ef19cd40ae00b80bca0531f241c98f5ea04f17c463550258172408e1a9830aa0430e4c3ea501f838a0d34183501d833a072a629cc5309893e5e1ce81af1c4a25a47cb8c9d9782327280dc017018140661a980b91b6d405e3d690158f4627aa809c73d1ba60a4c8045011989a194a807cd130fd940367628ea50995402e628830284cb099415f50098c7619c2803c6dd0c7a333c32a838903460c1a802c3330f75400e6a68952a00308c4117819b039d3ffe22e84a89ffb1cbc3b54ffb83ee089a7fcc3a10fad3fde23085769feb040407f809101813fce0df830c9fe31f241c687d49fdf02fc1864fed8a2a14843b24feb9826350a7f4c267082d3f9e5eb86569fcb046c1c24fe38dba19527f0c5fb1a6932f63738cbc9fbf354449f8fdd984234aa7edccfb0fd93f666bf81ee9e630b8c7984fd7820203fc04880e09fab1b4c3c64fd389963a942664fd1911607627e7c70108ee1b24299845e9f9b0f9c7e5812f17593f2e19c83089f930e345574fc785ae1e2a7e2c3b906fd3f0e09e8caf003202fa7e0c2530d9d3ee6185830702763ee27dfc3071f7b0ed41db80609f770c2c18386650cce04ec2858fb984fe01827dbc25106fe0aac36549b9851226e27dac381070e04fc13880609f670d541ab80429f63143409f80609f5f177c6a9870f1f5b0eec3f14cf99a9622c467c865691870e4c1d183e51186215250dca1b0026004400a894e8c471f5c4b788490c452fc601280230cb126064c08a0d10b9283e3dd8bd7178924565078013002a004448a400b80162fc235bc00b0d6d3afe0058ebe818b002c062471380161c4a76ac00b1da936ae0058daa991b002c64649038016240a655c00b195538be0058e2e994f002c6534e6f801639ba700c00b1c01384e0058e1280db002c0364de5801637926ffc00b1bfd273e00589ce80d7002c0354037801600da037c00b00dd00e600580388077002c01d4d558016355238cc00b0e31354e0058d5298db))) (q (ReplayFast.packedGroup 6 0x466c5bf51df904a1e3a8eec5ed0cae245c60887ef225b44b45924c6998d22df28edcb1916562d848ecc59518d1475e48b8bc1182225643f787bb16f947562028403002500060008ae114ea2b5c8ca8adaa3a7470c8e8c38f15c62b5c56c88e515b9473e8d680bb037601828e6c12f0239472e34e91c9871e2b348e3cad1238b166456a51c3871e2b828e0cb93161a2ccc2cc8b50a37f30447c54bc596be2ddc5e28b70a37b2a8c54d8aa51bb22a5a8ddc1a10f5e07d28dcc0fd01fe04d406051b78c8619c28dacb1f0ac22cc28d9cb1d0c862c6a8d8c38f235f2b3456885a114a946b686e91ab86720c1a8d4cad10ac22b3a8d3c9c116a5468e6a5892723464696640919ea3472d645958b57160a46862498cdea33f195c6f78aa5035e2a1a8cecb11166e16645aa4ded96de2d746f68b7aa3371f143e58b70a33310a4212878ea32f0d3c76951958dba3c6a8c9cb711f162da2634cb6f16ba2d9c5bd8f8b18d237ba8c8cbd71be1463e8c68dd29e0f3c1c5b7518d96b21cc45ab518b96fa46268988b24a30f2cd48c2c59b16a5460e8b287eca2ff45fc5bf518185b220ac3c7431b83420c6c3db517f96fa2a3c5b08df71e362ab28bec07500e60c1c18680bf148a0cf4207517ba2d245ba866c355219945be8b78b0ea2d3320465a916520ca34bc60089771a96249c3298b5916562d5c6ec8b049a5f2d545888b7316d637c46978d50a0cb32d45bc8b6516da2d6c598916920c945de8b8917722f32dfc59a85ef16a545de5649175a2e623948abd157165545ce5a585ef165945c65bc8b310bde2d3a757ceaf166d45be59a859916a545b65bc8b65219e2db28b5cb0f166a1684536516996ca124c5854eaf9d5e2c428b3c7cb219d40b65bb8b7f166a2dc45af8b530daa194c634902c990332045ac864316ad39f673e8b36a2cb1f143e38b72a2c70b44358515996f22cc45a785ef22b1458659985ef16a1457e5b68a8916b62dd4553915d8c7a3c6a8adcb8916b93c4e5aa8f1316f919ee0dd867aa2b32de45b68b5b176218f43f78c690ca5455e2f78b48a2ab182c2fe8b80a2a70c1c1868353017d45462c88b4e8cf719ec0d0514f96ee2dfc5b8814b16bd453658c8b25163a052c58f514b96922d345078b50a2932cac5988bc5165d3e4e7c9914914b6167458b51498b22165c5304f9396523e4c589416d82da2124490514795362aa48a2c59f152d450e5598ac315822afc6a88abaa2832b9c2d78a56a27f2ddc57c8b7116be0ca450743bd877a018289ec05b027204f400a8011006a031407c89150b5e16d44af909112952f4626e8bd09f1f3e3c47d513b80c213746ff50899f7a422289cc15d02ae0e1a89bc157012a038289ac6d50c7a2772899c82520fd303e8048c0f0f7544c62d38b54a25f1a5c631512d8b4e16545aa85fb166d44ae0e2834d061d44a636b87c70e4a190c33786bd125a24924b9c5df12e51cd60ea87350ce143ce4128181069e43cc2228c1b059e0b548948639222a15540408061027a0402894c6050c0643d2879c34f0302209486e83bf0aaa18e402b86050c0643d4167844321e61e3a87ac01321e93b6e3218edaa24f0b2c892c3ef0885448e16b868f045d44861e487110fc5447e3a18745018944763c78789053209b434c82d8a23711bc263911989f6117a86fc06121ba437a835c1b720d534261948d08a22f142486e51158aae18e2889c6991c8d44465cd80b90a12355475f910f83820c3a886c0cf0189442e5cd8ab49cb70ccc72d51098d0e423a6a4cc3f0daa3522883c393132a22ac1b9510586860c82881c3931b3102f62bd8a03017944061658226a1ff139436450fd8b5e16ac52c50f7873a1062879d0f321ed43ee1f38380a1f30a743c750f782c214d415590f5802200544a350f38a6a05841558012a1e31c643c650ef8e8e203c40250ed857635a2875c0150022004c4b042dd845e08b413a82dca1d309d416d50e7838e3ee433450e58946163a871c359030203ea870c50d102e43842208139175e0182870c50d04f201840998380a1bf02d418449b18b2a26c23c1c7830eee0a0286ec3c1077e018286dc7c521b325a46604da9877636a286bc33b1f71435652983351561434e3e78ad2982f305c4eb425984e2096238dc3c3060e1f8c13e850d0e3543460dc8666a19f1cc469e8cd882db0aec0b650cd836e0c1a127c24f00252f4e1ed8bd283d707ac0ef86b0a1970ec41d78060a1930ef41dd80609f5f0c1c681830c903320647d750c78c7a333c36e8be0a18b29f41998ae89fd309ac7f450c3823e01840ac83bb048e0dfa860c323061638727d8c7430e8a004202bc0571f613ece02b8fb29f6b015c7da4fb980ae3ee27dfc0571f7d3ebe02b8fae9f77015c7dd420380ae080a005c05700151ade02b86b69d7f015c75f471380ae1c4a76ac0571da936ae02b8daa8057015c0154c8d80ae3232481c057120532ae02b8caa994f015c6534e0180ae3802709c0571c2537fe02b8dfe8027015c009401180ae004200ac0570029355602b8d548e33015c38c4c6d80ae31b26d6c0571b5932ce02b8cb28e1f015c3874cbb80ae32ea656c057195925ce02b8972923b015c48e4ca980ae32a25e7c057179d2f9e02b8be68087015c021404580ae01125efc05717bd018602b80609787015c5e1470580ae1c1285fc2fb05fe) (q (ReplayFast.packedGroup 6 0x10b47eb89eaa59f0a7415583d707de20ac3c787b324a14b3696487b50b1e29340ae92cb80ea1042964c58f20a2170a816c80120594b1e67892ab802a48de00992aaa05b40b4916c01908b64b02816c9b1241642e42e785790ba217142848461090a130425e902d245a1e8c3d6922f246e4aec95f87ab19014afe8fb8c8b1712194c5e0896b0fa6461a95cd1f725714aee407874d08d948de8f08406a45b482c52680112581482e0398159149a170a8f0c40507e647760c3926113d540b64d887ad098215e42e885c500ea01c41fa8a4d030e170c08e809501f24052645cb5d16f632f45ba49b18a1211841e7921d0abe122c00c84c1256e322c2e485c302c220044d887a71777186c03a87a9082126c640081610bda17542e48bcf003226c400a840d082214d4305891d10362eec3f18339061210b405f831d01fd206e16a881a936305842e48bcf00ea0aac14e861b205a17b48a6816100ea186c3d88c81053a0a8c91a83d723ba102448e8281034647843f789771a96195c4d88b5ca3bb058403a9232a05b206c3da84089917142424584c10abe48741e783d708c248bc95d92c502c2322c00a91550bfa182c3508691205a47dc8c74c8b8bda48bc1eb8f110d421a9c348920b190247745bb922d19162da28eed1f7245e4afa70cca851c322d5a788c5ed07ae3c445af8b7116fe2dec8a7863d0d1a1a945b48a8d219e37b40fe91dc9e230a74155807502c217b41eb92c70c3618ac3c791f7229a1f4c7889236a58f0a7415585ed07ae17ec3d885eb027a04e48c78c691bda32d419186a50f1e040441583ef1c154b161e7855f25870064960d2b70b854afe1eb918f9902463a95ecb23166a16545bd518f8fa625a44b18d4b182237c4329918ea577006495b88010b854ae66268c210fa648b295bc13302b2047295ac6790ebd4ace7de830ca563168c53752af84961ffc36552ad8d421a443af52a580224a92955c01113e548a65ae8b7d16f648a45b352a9a55225dc56491e90fdd4aa66a5865715794a9e15586c8a54b01bc4a4859f0b6243ac2fd8a32a54711dc1898fbea50f4a1c4b0520795be2dbc5bd8b75240e2aa2950c5fd2381440e3939102a53f437468246b786721adc183449b9f162b6417083930936265294ed29915914a6e5b98b7f16222de45b58fdf16a94a665488003155d441e1709106a52f387c9405295a45e254c4a88c2118221fbc5718b7f155a49a44ca520fa45e483c34f92530fde25e469c929324db2dbc9368b7aa527450c9135291961a2ccc2d08a6aa51f2c44946c5b116a94a2e87592898b2a257a943c59f12754a168eb8d9aa4e349c459244fd89fa116c241528395b21ca456e528195be2df40018aa8a207254c4a88c2118221fb45718b7316f2440c556527fa1ba0c3293ecadf15520b841b9527b95c22dfc0018aaaa4f32b440018a9aa4ef2c8c93acb350b262c3a939cb090b262cba938cb1124df164c59b526d961a2d445b38fdf16e949ae5be8b6f161a2ccc5b38f8b092633ec66f526996e61b5c5bc52678bfe2e02932cae915ca2bc46ec8af4a4c70b841c583729c4f2c8456f8b6f16662d9c55482e10ac2190c7138f8aa4c303e41888100a4bf0e3c5714c07980e264292ecaf31f162bc292dc5ed08c2186c6f285350a4e11c423a80610f4a1ef4236917aa4b311c48e05257949a116c0375255966e2c442cf8b7c9a5f2dfc6978b78a4a72d5458885b116f9416e82d8a92a4a332046348f1323ce25dc6a5922d196a194c5c4524f95b62b5c5688ad515ba17bc0a5524586460ce41c79244a10b4214551524d86722722925c5b1169148169028e88a4932dc4923c73116d1491656d8ad715be283c56e524386a60c22920c4bd0a06156291fc3cd050148f60e68280a47316945944b9997322b128ebc595226b16ac57f4deda3b6475c6f887ef12ee210c3dd8dec977748d41eb914d17761a4c91c4bbb87ae48d45dd838f0f361e7456d8ad7226a2b7291dc5a715a940b65af8b710c7a40b240dc81b0f1d48e66408bbba46e1fbc4bb8d4b229216545ae8b6f17762dd291bcb370b2a2df291ad2350f9a1f2c56d523595c61f3c5b952338f6a186a8e6c093239948c63d48408a45f37f457087cf16e148b65af8b7117762dda915cba11fe148a64728b74a44f2c8c2d38b52a44b2c8c911c5951669488658485ab163937c66f88b7ea43f2b845558af9138e2a3290ec4bd0a06122a90dc5a7169148664d88b18a42f165458e521580ba017c1e844878972116424351ff8cbe47fa909caef073a2a82908c1bb0501483e56487ef182647aa906c59f1669482e6b883ef159148262da8a6ea40f1b5c4ca52059ca23b8a901cb112403167c59b51f7996a47dc5af51ff854e47f612681a0a3f70ffc2008012a3f317b48ed8c8115922af43f789771a96194c65a91f796e21b545bb51f59666165c53551f3a1aa1eea8c8cb7f232247ba8f0cb6116e62df431e91dc9c332d945b18e1915e1476e8b291e0a3b331a464091db0cae245c5e08c1117e625648f787ef23e247642c18b1d19be2c6a8f8ca7d200a2ba28f7ca8f200a2bea8f6c15d0b1e2e028f5c38f1c3e2b7a8f4cde10f9a2b828f3c7ef0fda45c43949172a3cb0aac15186caa3c717fc3068b809ae3478c5478b7f16c22dac5718b7315f62de415d8725071a35c28f1cde123c3) (ReplayFast.packedGroup 6 0x2c928ead26b237a475493b92cb9a424b165538d2b15494b0e940920323aa49e40018a99256b164c54b52ad8e4e2c7a953c30d060e0cf405f529f96422ccc930c593161948c61a78306a3ab2b3c566859315a13f7e9358fdf017e0cf418391bd19ee49da8dec963182249c491091d722073e2c58d4fdf86160c3419187bb12a625446108c1119ee2dc45b48f8b16fd149609e813f06191086188865f0a1210842e2847f0ba215e42e791bd0a4a440c3428fdf081249341d384a9259a472a7efc47f0cbe475434e8685071e2b6c5708ad515b22b747ef8acca3ab1adc91851038b8a174423f9103247e493425491d4a49b01cc965523f8f6a4702881c5cf0b8a48bc2bc865f07ae1a243d98409074e0e3c8f58adb15c22b748818ae28a4b46f421085cf0af20c442e2865f07ae1a643418695188a14941d384088a4b0f5c2e285cf188a142435b8524988b48bc1c78adb15b22b7c53a8ae315261cc41968c448a4b17142e7847f0ba214948ead2cd2381149625480730a4a49428dec4210f5a1e8c188919988fe17148e04d659a562b6a6a8cb6f16f62d445868b6716ea481c6b28d50a25746f45534cf396e22c3c59a8b691bb22dda216d0dd22551086188865f0a1232bc10284c1097212f434f8697084210b42e485d5259a2e02216c509085a1024679813d0bd6109c94e908ba1ba0c1a213c427085218e2679c409074e4a72216c509085a04f42f58061079a46b406080c30122060467943cd905218e40a9908b081a0a9c151829d05020f3405581a100d910b63da85091702172c030842d06260c741d380fd250221d483fcacf164a000c54c48758b5e165452e442d905218e40a98183081a0c6c151829d247d108628482050f5a21d428482050f5a2e042e5842d0f5e1082816c81120fd108690591cd0b86293403a8407102218e40c0842708420c1c06147fba57a1f5c4b4896f11fa21242bb8b1f164229ec72d8ae6885b14243d68b810b9601843d7920b158e10b420388110c7206043fd89b1a3ea2c823fdcab70b46165452d442da45e0a8c14e83f505020e241e6842d06460c2a216c7d7083f49144b4431b867a0c2a188c42d063605842dd92a706222e7c202c53500290c46216831b0b764a9c0b084052172372c2e785790ba217142de902d0a12121426084bd083e1fec30d8411081a37946df85350d9a025c7ce826d06220c6494f822723a51fee40189ce883f05846e586a1083e10446f28097019227aa20fc1610ff6200c308846d083e101a202c55f003614b400a431ba05a10b42848c932586130425e92c50b8a17442bc90b908e2101418d9199249a26c4039807102ba05649568e9b23a949362e292d71361466692687a923314936039807125be4ad474d5199a3320aac2068dcb1e6a00446df84e30d56170c1a0905101fa27aa6e5c2491b96004a8ccd2d507de477218dd0b90b9e1714350868d0d4a0c6c3db4423820227aa18dc4230e8a1d0c18d83f11c52004c926838e863749440a992df24c2092418d81bb071e2b5452a85b515bd108e6dd8e9b25be49441f7846d233238a42118309071d4b7e0ae815923a9101621692c3258a11c485c85cf0af2171425e84c1205a1424649846125be10141fb83f525d61a44973875500264b92975d2d50eaa004c8f052d59b763a6c8f0c0111e69101685c85cf0ba2171420287a323c122ae4558370a3c342e42e291e105564b52974c393071a2a528f0ce9b213247942df840720b2475604b806a880b101420191e10d224b9c3aa91d525c94b9e6dd8e9b25cb41140088e292072007447d92e38f9218ec65e52df885a4b0c25e84c1205a14246498741173e12242e285d10af242e46dd92df25c3203c23652df8f46107c8f292d5880e416496a52dd9c46360c57b52d995ae22445775245908647463dd8ac4883f101420191d5030e0044519887924c2107a816c7ad085a40b40b085bb254e1ed4208502d885a142464987b50b1e05744d8d1e5082110b64d885c5205a47440b0842d17761e9c216d1d102c217b481689b10b9e48bc85c85790b8a0f5c23092a9248a186c03a85270a6a27ac8e0840d08221304236842d24c14aa68fb914f0fa625a44b18d4b18221fbc6f85245a3a2058430589b10b8a49042e7902d0bda15e428483d708c249443d88ded06464aa4352924f24894aa623083d7205a26c42e791d10bda171428481610c161ec4640924124a242e424280150f6a0aac151846d08461e0c0d192a8a4a3103441590f9855643e28e8d02d1362173c2bc85c50a120f5c23091d125861a9c348924524620d44927d0dd06114916917838f15b62b5c57086dd231d47468e88509192626c42e8902d259a173c91785790b8a0f5c2308f1325864b64928924f0d260e3c96e90dd25be491418452dda416103296cc9b12586130481685091926174496684610b9e171478991d10af20f5c34686a5190231a400092d913ce4b7496fd20b08214b7628492dba1ba3f2a96cc40d25af057496ac15325a303e44f552c38a12243c9618484a3a301d452692c323a14b3e410846ca3a326c42e280752482293403885091926174481692cd2172173c230848509824b3c35086a70d221ea43df85c3023a27348e88ac6a59f0aac038922f1e264b3c20492d119021a34349924f071e4374969d19713d54b4695f846d2332))))) (q (q (q (ReplayFast.packedGroup 6 0x46408d806d081d3916976847f1c894bb63d986aaa58305942e785c5074e42e412f8579062214241eb92c10cbe1a0c95992ed07ce0ebc16a82810496476c5648ac51cd7387c4a989511842304456387ed0fde30ec3e987d7210a0e945608f8b1cd617cc5a54e6b9f161b8c39c8e6aa5db05942e792c10d0611fc2e283a710564b5c8e08f0f8f6a4abc787840ea5af01d492090f8a58305942e785c5074e42e42bc83110a120f5c2308c93090a1a3496083e907d60f9c1d782d525da4b5c96952ed958e4bb41258dcb24794bb66348e1f157a4b9e4a98c4d23494b5e85c83af2566465c13783850b7a4b36517858ea5831424242868d097a130464983a702ca173c2bc85d10b8a0c4441590f9255e1edc1fd91dca55f1ed4207815d02c2163a1d3c1650b8a0e9c919c47f23931eb48e0442396de2c345b38b7516662dec6958d191bb10e9e0b285c506220fb42e88401030e0ff485c85cf0af21424230848509821eb48e4827b04de0e9c1e6821f08450e9e35283a706120e141b3913701f147263d692b3239147b630887551b75472620083ed07fa0ffc1d383cd0d2643dc1258dcb0d961d548f04f73a1d63dcc51950f795222e6464092bf20222dbc3e38b7aa02347dc89f87bb0f8e254c8088b58879b1eac35543a78d4a0d8c211416586221424230855f195e197c26084b9097a1a1c34f869702ca0f342e58061074e3fd68f2824b1f0f1b2c367842d89c61d7a1d3c5c90b960f5c8ed83a71f0e2b145638e1f085a254c4a88c2118221f4c88192690fde17b421390f703023fd287bc5af14a53e1e1eb83e70f6a10a43fdc40916f510a671187bb12a625446108c112206165459b8ae915363ca459a43a78b92476c7de8fbf0ff60c34213831310520e9c1b343cd8a1210a41e647f780de1d7a1e6c7f723ca483c1e68f8709c62f343674f87a3ca1edc2c7880382ba03121e6c3fb07ce0a1418e83cd0bd6373c089813d0b860e1404b84e304a644f44a447f79d8e0f5c5628e1f12a2304455d85a7220514b656086d7158510b62048e1f12a625446108c11258a1f4c660925d24d110a628485251f7e17ac0058429105910365e783bb195505962af8caf0d2e1a7c34384bd0cbe0c4428487ad02ca2e042e592af00c10f365e7909d04960a020b2c509170217fc2e483fd07da0f5c1e687f70c72059456384091c3a387c4a9895d1842212496290f715e634ac57a440996de2a2c5b38b7515ee2aa43e386d70e4a3e1a1e6c3ed07fa3ef47df830d06ce1fdc1d3c0f10c710c4628483110cbe10348f2842d0a5a0f3434e869b040a17142bc87a908121e9c1d391c88a5b006c210852d02c200521e6c42d081a47941e685c523da05844e784110a6a48ca1e6c42d081a0c448f2865f0a1232bc25c84bd0d0e1a7c34b920f1006172c2e48061079a10440ae92958b1e1eda1e6c7b5079a494683f9281248b16545ddd279166d0f368d683cd1775483e2dd86c90a6a1d7a8f6c42d081a0c448f2880308fe15e491f924d082205740a991ed0d1212a42c791c0a3db020407c8ddca3c7202c5684fdf8f6a2b425ddc3130615200e65784b91d8e47b4208442d881a200c3d1842c91571f2497488ab1a41200e2dd88030d9110b620683110cbe14243d68421085a172c2e285c9195e130425e869f00c247945dd87af1fbe05740a983f706c603fc96e8ac7248a25a48ea8875159e348454c51d595be34845544fdfa3ca101c6e5902d2132138c8758011122a165c4af4bbb8f5e2eec20390dd084e0c1a5ddc1530fee18e2216c7ad06222efc23f91c08843006427292c0881b0c4432f850908420584216847308f24a5420686950d3a1e9c5dd85fd0b96005403082a3053a0a0496687a921ba10225ddc1611775311640b8cac83b72a3c55681db14dd103694a8311085a11e4239801b0842058432f850923c6483c6228bcf0b92186c03a840d04ba32b448e842b0501311691a801902c20f5c62286b123aa3f7c204841123820d3486e829d0c5618b42224c45a46a00640b083d70d3249447ef8c45252f17f4315862921f20052928c16108124934208861b05560a7431491de9fbf14947ef520fa52a0c4421081610cbe14249078bcf0f6a4a5a2d2cb21161a16945a8520f884217ec94a91e3062210b423c85ed07ae494462286990f6a483a928c311085a11e428484210bf617ac32f8524a3c74a54188842d08f211cc210865f0a121a0c34487b1258605843d98409249a104486e861b05460a741408f858b960182216c42102c20c4432f91e30b8a11fc2bc9295085a1e9c30d91cb1f0a4932216d1e3062211fc2e291c1252a4b5c8f185c50b9e48bc85c8579062211fc21081610bda197c28483d70c16490492886b10f6a1024208842d05a20a8c6a8828115920e243f7897518421f5c972cb0f25bf16c45a9525182c20f5c34c9251074e311296bd1e3062211fc2e292d58f62470294ac8010841478e21081610622197c2848461195e0814343869f0d2e478c94a8bcf0b923b1c94bc409082232b448e842b05460a0294ad2350bda0f5c3fd929520fe4a0494b8595225a1ed493c47fb8bda48b41eb87b7062646b4183830b071202643fd92d51646158459a52d599ee258c60887ef220642ac5be522d8bf614942f54421a45a1082966d07f24e249e42c98acd00062a5a881cb1d2206) (q (ReplayFast.packedGroup 6 0x10a420783af0b1607341a883088b170a1485c831102ca05b43d484052416116c22c87a30b8a10a420787a70b9e174400d801924b63ab2214c7bd25ad0a16188816d080a116c0b2850908c2122c350869100361e8c14283d70f5210a48ac442b8bfa14da214c3bb0f7a1f8a142c3d7179e0184089813f0b86162c8fc416d82ca0c442848225050a05b432f8685040a42e43d18ff482db0a142848165044a0c442308c93091212142e285d10af2173c85c84c1097a1a9c3488ff507ae0ffc1f6840123da061c6e59039002228cc0629045206e3c0400e88fb01f21b9c31d865302da2452142c50902ca08941eb82850cbe1a1434d82050b8a173c3d191db0f521e9c8b78ac923ce25e4212cd3922850a162848165044a118424484850b8a173c34887a305090e9e640896912d6352c498865316b22d6c5ab87c71be50a168ed8c8123ee0f5c95c8975050a1ed48f3918f16fd0a168ed918f158d089634a86a109090596188850902ca116c22c8405241610a432f8473044a2f3c2e483bb1956436400a82850aba0e9c416842b05020df462485c2874f464c3fc8536850b05941888405241610a432f8225179e0eec86c80150b9211cc22c845b18923ab2112c165085211e4239865f06221014905845908b614241d38f110b96018411291db050a1ffc94f87b7003203842e5806107ae1a240408c3521b2005420785fd0b860df4140917d084a46e46cd50d985460a741404c358b960f5c1bd8fbd0b86030470f85ed0c5a03e461a914a9b37387c8a5895118221fb4910887525591ffe2fd85c306fa0dec140829d0f62458c20742858a12116c22c920b08e611e478885cb00320f5c1fc87b30f6a4a8c00a875924d603042fe8313063a14dc31a80fb10ea366a112c5cb00320ffc1fe83ed232600542e1837d06f60a043d58285044a1ffc3d691530a6e03848a380c10c6a03e421191f312a625644218c21125233cc86c87c7163a16bc53350d9a1b21f4c5798f678dae2bd2788c01b07ae17ac02d8113027e170c2c585ed2326476c92985a50fde2e044bc87b11a724a4a1d3c4290cbe0c440b284052416116422d8509074e172c03092971d5b170c1be837b05021e1478843a788521424188816508b61164202920b08f20e9c239801b0bd6016c089813f0b86162c88183e9002a312630591c08b170fe47b343a787fe0e9c00a85270a9e170c09985ea88530c440b284050852162c2e2847125aa1aa2202c45b0d9e47945cf837d0b860584202458ba43a10a40b2845908b60c44905858b0b9237345df8759170231241f480150c1614da624cbcf0776172441687e28b170c440b2920b0a12122c260921d0852116422d83d708c247dc2c590490b96018495491db1d5a32048c792b916d22ddc5bf897518913ab695485c306f60df434987b30f623ab41f480150cf214da756d1db19160f5c564840f053a0a040d18eac99172d745b7863d19153ab68fb92af1d5a19645e0895912d647c4034859516454abe8ed91910fda25dc6a5865924314aa61ff80150ffe14da8ffd1f723b22c64595859516b947663298bc1189a25ac49f876716ee284c5b6458b8b16464e1ff8611002910a60b2845b062210a485c915502ca10a423885c5062211848e4919323b20f9c1eb85cf0b8a31a48f0cab323bb16c455d51d98852059423885c50b9e482c8e4923f2205464e21481650b8a11c496a510390564b5c207442982ca116c1888429179e440c8aac24b0d9d440e2148311179e1724284848b0d4a1a3490e816508b2116c2308ca907760e9c88192af1701440e1eb82a3053a0fe414081a3158a32048c48abd0cae245c5e08c1112b2440c92e90051b7f169c54044298a12122c346831102ca116c22c921d074e1a9400c84611b7e41242e185cb06fa01845da8428a29721d45924f118f060a0487c87731e1f14dc00a442986f60df421483e722664b343db4429a3b60f5c6348f0f0f6e476421481a3254d3c3e8c88c8107ae1ed49578abd053a0a040d18657122e2f04608895912d64974563900514262a1a6dfc31102ca116c22c921d074e142424584c108c205842c591e5173e1d0c00a458b82c2476c8aa8f1100290e9e1ff8401002a18443a6853682cb0c4428481650b8a15e42e790b9074e36fc72288272296197c23f86891fea47043da858b1e1e0fac1d782d105020df412381f723260d646ee5193888a089c7cf80eb206a00d22c5c3110a1201d48ff806d0236025c2c58d26a29705941d385091b7e39142bc831108c212142608693229642e41f385cf07ae3fd48acd1db23ee320456492b9231e25d48c9514b8b9e42e41eb914b25da3fd48ed91f718d22a448c7913ea29717142e883fb0f6a4772722c6990d4a12126dfc1650b8a4b046df847f25aa1ac26dfc3a7062239141f3816521720ebc1f583e92582173c2e283d708c21aac3d8914b1b7e372c8f0514ba3b647dc9548f13257e45649698f471d57387470f914b12a617bc62691489c8b4b041d381652172171418885091c8a3aac23f86b10f624bbc978840f2417058490552f180ea01c48ff861b1a4e01b2755c509062205942bc90b9074e17142e792c11c8a4bb41eb84610d561ec475592ef849619e43654eaba3b63c4c8fb8a9125524afc8ac8b99229617bc7558b2aa553476c95452ed9f7a4acc13781bb070a) (ReplayFast.packedGroup 6 0x1eec8f38323065203f46db8f1120a2054416885c3087a138c13d80c5044e078c3a9cabb0b362ada06ad2c90b1e1ed427192d701aa031412286cb055247ac03680cb0ea6469a8f5c1b503411d4e3a98a0a81ab01c406a875f23d51d4e0628185058a0914365875325c6254c3dd91f30646110a96bc1c1061a0c2c93f838904e20d4c8f986cb12a625443918c2118224b5c977cae11abe2dfa976c0f901fa0d640c352eb80020e9c267867b0d52412425e84b908c21eb42bc90b91f361ebc96692eb25c2461c7cd89eb22b6279c97189530f760c8c5cc81751b6d4b8e6268c2125a63484373904f15b14b860e0830b06a627aa96bc7db0fae1f2482952d395ba348455352cd8eae09143654f9b95be2d745bd8b6725c62dd233dc6930509133e1d3800108c21aac2af857921721eac35584cf0cf21b2c1388f9a899f49ec1c7928115ae29d482d8a9320a619641968c9c879b2e844ca43a7800247dc9178461079a19ec284855f0ba20df46f88c93090a1a4c64087f9257e4ae44ba87eb0bda4b243da84cf158e0e9c03452c183820c1a6f2cde51d594ab64728ac29e232bc47888af91f3f239457a467ba45e1184284837d090a1eb43498c81257d0f36917800108c20f342af857921720df433d838f24f62b5c56d8add0c7a32f233dc6ab0cf61ec49178c8b1e6a273419187b322b119ee33d81bb10ed3c062978a4c90ef09c418643cd879a0006202800102ca118443b8f010a12157c2bc90b906fa324c2428e4505aa1a3494990dd1f3e4ab43b78441194a10f40aa833925294ab694990dd25363a6c0358097232e4a5e06a89ea9f3f142486e855f21720b541be800102ca4a5c3b78441087a0d3c7cf52978a12157c85c85790d9609bc93f5293871e2b7c56b8a7520b62a4c56c832d25253ec61c98376849f093c3654f0190ee000423085090abe15e485c837d090a391425e868d1e0201c47d892ad0b7e1b1c94b92af00d6025c4e480d3018e0d9a957c1bb03420c2c18a81f4a55b4aa403581170b86057c04b52a984921b3a7d8c82b25453c0641592a30e8a3ec43a18013128e25344ab88f911da25244a58f0123d20e3419983db0c454a8e4fd878ea537043408b91eb00c1337657d8ae915da47a466e5297871e2b7c56b905b15b2388c949c7bb17af2f5c6044f018e8a3ec487a8f011c5221e481b91e91ce147b648786af0e7e1b2243bc0010e8214242af90b9090a12f497080010e82157c3d78ac7139e00042848c93090a12f48f681650f5a1d042af90b91d3639141be8579100a378c36585bf048a09bc138830d10ee01ac04b80c713d521de0088f011c5221e450b88fb25d221da8f5ce9b00d5464e8e6830ca297349454850a3965e2d346cd8c569ebb0d3c07f4001880a00026f6d12d16f900061be80009bcb48d46f687bb1b363c444a98951189a30446f792470fd50dee67d87f2862329742cf8a5880030c441bd816508c20a1434686a5000247e42af847b158a452c8f587bb1bbf02e419190a2800332042f684610abe11ec92d80010f6a377c8598f5c8003000456f8ead06720e3a000cc810002464a6efd25b0f6a3d744e68de51bbe0c840cd85790615464e91a83231bda1eec4a98951189a30443f5918d210a0ce48c98d9aa4b71ed478951f9958a452c70587baa3271cc46f78b68a2fb2d4453585a9164145ae5cc8a90a2c70e3c56f9103959a16c456a431186f60c44142868d0d4a0df464082852092440c8b18ac49ec704044e68f6301f9458e230857908f645641918e0b214638728acc7bb2297254c62690c1158d37c65b08b7316fe37c45d08a12a2070a14824847b0f6a3c4c7ae90dd067215e418450c1957a2b047048dea9ebb279c1c7800115bd0c461be83109e232b5c1ed8aee86230dec82482850d1a1a947888ac7190248d4230857902da25a44b18d4b108630446f88aaf062246346af4f11850a1a34640904908f61a941bd84610f6a3c4c756800113ce42cc4f54ebb95c20f6c57c4ead95be2bdc1ed8c689b372b6c1ed8af28fff06bc555437b86f610162e7855e86f70a1425e837d0f5e1eb4352816506f6203c20287ff0e9e3126167878e8fff184430992c6880b203c3d686a509824124402847b0e9e1d343b98a4d0ba215e42e19137080a10a40a7844301f20d92214c0110239101686e9197124611021bec5c50abd0dee3d58ac708c22e042bc922f190205b44b48d4b1086456c188cdef0cae2dbc0d190c10f750a16284848482db4b643eb8a131a8d05961eb8509062205940b6801908b61164202920b050a197c23984790d2a1a1434e87a90f461d64214805b06f6005420783b3075e17ac8ed85fd0b8614dc1be853905020abc3d387ff159130d65858b310b4229a23ffc7f90fda33ec3ff47f98ff21ca43938b628fff1fb44bc8d390ed62d945858b3118fa2db23fccb650e622db22c5d12b1a324b121bdc0810f520f5c1f490d907120dec7de83bb0b86373c8ed87a70f7e17b431680e101fe45ac3eb896318221fbc5644429810200641eb8bcf00c2476c089813d0272172c2e192b3253617b43f7897518422aec56392c519823aec1f480150c1603847ae8f92850b0c440b6840502ca0f5c23082850b8a173c238842923ee1e8c8ed87a5231e1e9c8b74429862205940b682850f5242e42bc85c5080a482c00d86a30f46))) (q (ReplayFast.packedGroup 6 0x2b12851c65f08fa3ef4959837f0702044c3ad92a7048e253a000d1c5080a0002832c591165900068e28001214641926a4c38f262a4c5c56b8a7515262b2c3938d48a1471a4414250658002419428482249bcf01d46f34ee39dc633748518df90e6245ca832d1c525ca0a12697cd2f22de41948ba9168a60701b4037806b1f1d4b9600086a725ca4d4c8e291d300024c0c2bc935ba1724d663df930504f60c229abc8e515ad3b8e563897712fa352c4248ee31bde2af29a9d1c506f94c9e0018aa092332a3c556891915f54c0e8e2855ea18325a46a590c0a38b000434d869d0d2a197c97293030af2171498287a717760e3c8e28acca63748bc8b78ac90ff233744ba8c211a8d4c163df830aa607000434d8caea5cb1e8c00052d596a62cd42ce8a6ca4772d5c5428af1138e2a8a91ccb0b169e166459845b38b662972916cae515d2168452b514395aa32965678c958b222b4248cc6e71ea903ae64a8aff24722c4a048c30d060e0d5c05f40018002197c07585cf195e12e4343869f0d2e246404892810b9214240058ca5105902462e485cf0122418691d907e812317242ea8bcf0b9e142400583c9105a2e0493f830706460d3c05f80910b1e182c30785bb00220e9c91a85ed263644b248cc0eb0b9e17245df46b99092392a075c00101d61a1c65785c509a31a1c96a40eb92321424000865f01d61a5c34c8caf0af2171426886b915bd408e66c8b6e8d732d445be8b7b071e49fc57b86b91fff418444844d18b8a4704268927f26091346268838f25de2b844a98c2126a91346186830b07120c8c3dd895312ba30844248dcb15c22dfc5a98ac715f242cc2688a6c9b9737843eb40eb9232142400080eb1b9632bc2e28e612381372e5b38b7d16ea1ca45bd8adf0cbe1a7c940822315ee32968d68ac4844722446438d3281d72464000865f02ca48b465786b10ba215e485c85c5104e470481182d104460e2413892e50d620b446f087d712d225ac4b188431a7230443dd8ddd0646110c0ba87b5159203ac2f6930881d703ac2c78fff0d9e450a075c0eb0196089c01b81dd1b96450a111c223087a0d640c28e0500e63294254858ea047408c977895312a23084608935515c22dfc5b48b7715f21ca469952ef8f7648c63da916aa0473ddc56491e9061a408c13891f310864c9c4b489770d9633dc39192eea45b142432f84b908fe1a7c9189353260648b486e93570b1e04f4048830701d202fa981d27b0f6a387c4a98c21155e34849818aaca6af142493f5353897a12e4284882926ae48b49a9858f027a02442f580bf01ca18e29abce230f76254c610927b26ab37843eb92e915c62a4c7948acaa6a712f425c8509245a163c3da8525061617ac1b380ed0c7148c69128b8d269e3b3c78c90dd24620dca9a8c34f06ed3b3e767934ca69f4cdc567534d8f760ccc99f52458b2a2ba25c6d24520fd24660008b8d12314d2e61091d4a6931f5c9748a9319822b2a856d2e9215a2a4a9a1d22f1a8e33ca5c6c0010b8a32bc3d684bd0d3e2e34979c7af15892e362e285ff268648943d79347171a1eec9798595156d30f64b48e231879351e3eb87d31a8e1b5c56e889115e94d0e2e285ff07121ebc9a19347a05a0dda9a1cac726861f5c9a2c96910861eec99f833315614d0e3e48aaea6830c8c07f533f811629f299ec7b31589368e3da8da2a6772b342cf8ad0a6731f347448eb30fd54cde2ca8ad0a66b000c6998a94a61f0e3c5574da39576169c6d14ee395b62dc45a68af3150e3b8c5334909a61e2df2463c7310c86337c66c87eb00660a4c28e814d10b6242446385f907ca31ec53c8067152d0c46188899d0b462bfa999cacd07b62b92998cb1b265f169c5a5532d80ce2aa2943c011250d4ca63f793291b354cae73780c506414ca6398930ca64f256469c9143158d4c9636b8766a6470c8c187532183023d7298fcb25263b16ac588531b8ff2313a98cc3291e333c64574531795ba000c553531595b6000c5525313812a00da987cadf261e49aa988cadf261f0f6c57b530d95b20f6c578530ba2c22df2768ced116494c266b087eaa4770e3c91d53078c1e4702952c011254a24ea8f1c3331885337666e8d3315c2478c56a5305871e440a981c0031521088e7c6822308814c061638280828f138c0a352ff955a0ca457d4eb39d662bd297ed0371c523a2487a52fb86760c1a97cc38f22064a024d8c4ed155924663d691c108fe2e02133c76b04ce1d921bbc9b106e721d448c423d86ee0dcc147823c9f631f247d852f7892619d297ad2cd00c142b61ce8aca9b6b42b45d24131826236d2979cacf1d9e2b9a7d0c13b1f414bae21e844106b2248a3feca4d1e0218444024001880a000233dc091006d00061be8000899f0c843db43a78d920a9436740d5865e294a000c3a70002133c33d80d50ffa4bac038920ea5d700041d384cf0cf603543fe92eb1bd2370c30d52eb80020e9c26780d50ffa4baa6b0cd61157d4bc68b587baa5d719ec3058f8f0abe42e42dd82450d9d4b8e0da82269f1f00447c752e1a3d2313a7c7d0452072004c7c790f49e230914788806ca5af004c4f947fd874e1ff406a4f1183ba068206ac001074e133c33d92eb2452209c354904908f612e4260816508c217442bc90b901aa4b8491491871bc2209c78989eb22b6279c971895312ea) (q (ReplayFast.packedGroup 6 0x17245e793bf0c22184c4039241002a1d3c83d4215a78e4f049df85bd0bda14240b28461193a17ac02d813d027204fc1528b810c1a4eec8ed8215229a47dc645914f1be21f4c4b18c110b4e3b643f54215a3b6006c32f847324a60e0412d82150d124be43d9830f1bea0c8c4bb8975108630843dd8b7b16de34a45ba4215a4a6476c3ac926d0d6244fc10a89751842351c91342a58a124f1c64e85eb027e04e409e805b27824efc00d85bd0bda05942308e270c1a183c152848b1be21a3435281cb1f6a305c94993231bc90a9664e8e270c1649049e0860d277e4eec28493c70bd604fc09c813d00b6006c2de85ed02ca197c23986990d060a9412d8315276237b2152c60d07061ed414c82a50f1e20ac21d8323158a476c2f6912d2442313c398939b960e16ac58d4e27a78e2e0464ed3c7278217b423085ff0bf6476c64e8e27229a322c6f88595165e2cc40a58b2a9c4f17ec2ff93c7193a4af428485cb00c218b431593bf27724f042f6816508e64a7c713934f27361a249618ecf1e320b1c86e8440a7374d3c93886b10ff24f0c7ff82c50646110c78c4c9d8a12172c030862d0c5218ac9df93b9278e4f040b2846105921e3c3918c9d1c4e17fc8ed85fb0c0217b495e8df10fd625d4610816d1b960e249da4e278a12172c9e48060993b4efc9dc862b0c5214242e5806105921e3c3a582a5278217fc8ed85fb0c5a4f1c2f681650cbe11cc34c82812736327495e8e2712c633da9cdc5090b9601849df93b9059218ac314878f054a197c140869908e61d2c39193c10bfe476c2fd85ed25c20ed49cd9254a78f17149df8471278e1ed48f08ac4a79316f40b28e72a78f4efc9e2c5c524b138967128968a7834efc2dd83a727724eec9e08b80a7874d3c3e68c4ea7834efc2dd83a727764ee492c53bf8b7a14240b28fb500014ef61238386a777182c3078014a77317f43008014a4cb499457953b7a5c2006c0e686ad08de491a9d9c7a90f4a2b248ed913f12ea308456393b323ee01a29d9c47301d54ea658f8b310b2e29a29c9c3ad06a24c0223bc01b0d0a11dc3d4875903e60184996c243055a4c4613b837ea6030dfc14c843ca5c3197c23b9247a1964c0403051f9859e11021bdd159245e0dec8d189772651466e56d937315ad464e3d380eaa2c72af48cd8ac7234625dc3f58ac1274e491a1bdcb71161e2da459a8ebb0e620dec63e4fa38b26165c52c410da1ba3e8c1868307021a0d3c05f4fa39f46464a6cdcd9b261a336449489591cfe4c426cbd3a91b2d389e608932924e132764128c9d0c02005416785fb0bda4ed422190dd064649c471392e124421cc49b14e2795be389c9968a8aa2b32b8c5bf9393071a2bea60bd3b51f1a305c34686a525260ce41a791f8982f3e3419193b30d1e456456f8b7b16de2d745458ac50dba0ce46f58c171551456619191590672458a9dac8250bfa11041678014a7671abc16b843b06460d048ac8ac4842b0b2c21d821505594ec691793b115be2dec7ff8af6a7634ca44bb8843061a39fa994d3290fd50c5634c8683059e110421d876f055a0c540f953af953206bc53d412996de2d745ba86d502514eb61ce8bee82532dbc5ae8b75025237aa9d5c3af2603090c98053a98b4e16ac58153a7a10a1cc45b4839d15e1491e9b99246a74b16ac55942118486084414053a385320dfa9d0c26d06fd4e7e121837e8a4f149c29a878ea73b1654592539ba7121fac5b78b0d16ce2ccc9ccc9770c864e5e4938c7aa31b0b2c8c6539596562c142cc8b48a6cb2c245978599169945b6597859714cd30068ed916d21da30049b28ac097af166449d48fb929224d447d890b11f239fc0d78bd6a31b07741564ced990239fc4a98c4d231a1f2c5ac8aa519da2a1a8c6ce7f12a631346409389231a421432b81af150a1cc4543539396c22dcc9b98b7ea33f39fc4a98c4d190246348cf93918ffe195a9c7cabd158e4dcc5604e3f8ac238fa89fc7f90fd531263a7880f189140465b78b7b26e62d724b2d1f7227e1eec8088964a71b16bc537538b965e167c5844e03a482380a0f5c247270e0dfc0e881eb075e4dfe562916b0f76254c4ac8843184224a49bf87f9157e46dc560537fa3b62dac5568b7316fe4dfc8db53899c46313a8f6c68d0d1e47b2950c32d189d327630592a092e3327432b472799ce1c9c4b85387848e06825f0c7c70dae2f846cc421184220ab23ffc7ff15194e165af8a8d155645745b8537fa70a2de49bf8afaa70b1c9c86d8af4a70706041bb5381925a1af29bfc39d1b314df61238060a6f7094c1c350a38002059485185090af242e46bacfbd1aea4aca9bcc3ad232d4dde57786dd15e54dd639186c8a14700040b285090abe32bc7de83810236428a9b9cdef1742333a7f7cb7b151a2da457c87311fdd46365ae8a8315de46347f74e03802647f4701829b0f1d48de4a4806d00de01ac98187ad246d4dc65b78af3200a2a1a9b7d013113946468c88b7ca6db2c6c9b5c59516594da658c859516554d9e4938200a6cb25dc4ba8927184233cc66c8d9916c9346668c8d98a1db476c5bf8b6b16f22a3c57d8b7324d21c9487651fda3fa004a9b1cb070b3e2cb27f7c333189d29161d68a451fdd44ee3a0913aa6c33f04037935f8d920e9c3af535d96f62c8c9a9c5ab161d4b965858b7522eb167c5985169971e) (ReplayFast.packedGroup 6 0x34a43c1468b8cbe3ef495992a71f7e02fc0749294888f07ac284869709fa04a424185c3026617ac030915523b6046422c801b0d32197c0b2868b0afa1ed40f9891b121e1c8c3b98ac711d61f5c1c48281088e2bc45b58f29154523ae4b488431cfe2b12223cbd7088e08cc12188eb0a1e00525ebc925125230844ac8e7f15922aa47948af691d72b1470f8953184224b4491864309e619bc35f84d311d6238c55a85ab0931248e5b98aa51e522bca487c5c30232243c4918db30029246e41282d52196110421e818106c91a2e0f5869709fa142409484830b8604cc03091550d32197c0b292bd0d162f5c3918c1712362d9c64ec5951635246e48d892912b239fc9308b20982f2ccc89a8b129237300463e891b1619300690b8b6e97af476c0f585090252170c09985eb00c2046422c8165121e248c00a8243055a0a040e883890fae25a449388431cfe2d9c8118b7c9247153c215490f8f0a0b24787468b8a1217ac030882505aa432c112d383088107ae0f587a3044912ae0e0830a844b07ac09484ab0f4e171411285cf0ba2118434580010032116c23885c3023a01cc9af8d2e8d1707ac09485090956324c3d385c5044a173c85c816508c2305c3ac8c8123b634bc7398df1257212f4238811b0b7e04644ba93030a6e44fc1238f8f22ee0dfc0f48277055912ae0f585c5044a173c85c85d1025214240b2865f0d3a1a6c23c855d000223ec3d4875923b639cc08d85bf02321e9c255916f0d1614dc0369247048647f41bf81d107122afc60087d722e225a49b38ac08d171d642558537002628cc5eb90ea844b07ac09485090d2a1e9c11280190d421a8c040890f0b8a173c85c85790ba2059423085c30d16476c4919051023a01cc038814f24821d8407c92cf22b21ea477149238f52248c6ba8ac9157a2adc56391a322c625a42f78a131699248e41082d52196110421e835d12451a2e0f586950d42243c09485c30a121e9c35182250b8a173c85c857902ca2e7c5da83a722aa1c8c3a1877304e209bc00a814f06f60c348e1925f1bc24d246438cdc83d717142e790b90a12059423081eb193a1eb467686a908e20004851868b1ce6046c91b824706fe432c3d790f699db07ac3d685c524b233b26f2cb35161e31ec5b44d498e9a20143c0853699db07ac0b287af0a1232743d685c5217215e42e88001090a3ed426084bd0236046489b8ced030e4b42676cc4925764aac43c4c9d83d61714919468ba17232748aa41eb8b8a173c85c81290a120594230868b03d6324c35486ab097a11c40008c170eb232048ed8e73257e046c2df81190b1e4c0c29b80c5048e07748f541eb8d1617142e790b90252059432f847f08f2000485188fb03d639cc08d8ca7238123ee34891548d1717142e790b90af21744094850902ca118447d868b19261ed4676845b08e2170c96491550d5e04646a48de503824aca6f2cdf1158a4bbc4a98c21158e01a46d186dd24962aca6d1cb090b622d326a4c2d321964bac1bf87810ede34a61218f0e99db23ec09485090d161ed42e790b902ca11840008fb5023616fc6539155048e0dfc1c4938e8d1723ec2e285cf217204a428481650cbe1a6423c80010f6a32742e1811b0232329c12381a10d1607d441580751c05329e01d80370b1d32762df8fb491f7171492c8c9d0b9e46642e290b90a12059423080012146391460b8c811be2476c739811b11f6091c1bf83892022467c73f915712a631348d29390982f42e41258c16993b171492c85c5217214240b2800121960e041bf811b048e3cd20e6d0cb049635bc0e6868a982f42e436786918b7e39ca345c2d521960a020a5c6950d42122a094c1290f4e052a12dd0cb0705052e09487a3029508565098af28297052c09485bd0a12059410a8bcf0b92173c6f3825b09161a9c348920f1ce60a94342c4770f7a002a23bcd4924bd0a9640b8ca684b708542e485cf02521a6c0754215829604a42f68509042a0a946f3825b0912122c348920f2765096e09487a504b50dee22087c10875096e15290b904b611c410a814b0bda11846f4837b22f5096e2de816504b50dee2dd8b9f0d9a092c00042a5842a052c09485bb0bda1424230837d0b8a4ee424583a70d2237c464091db227e4ae44ba4215829604a42dd85ed0a121a1434d82151bd21b2415293b309050a962de816508f242e412dce7300010856094869b0d3a1a140a585bb0bda14240b285c50b9617f4300862b0c5a120c030935f002a006c93891db0eb244fc4bb8975124e308410a9343058e1ea422081f304e20ab210ac69d08ed052e09487a30f4e04a434a85090d42122c2e285cf217215e4112801b0d461a2c2de85ed02ca11846f3814b1f6a09749ac837b039a0e3c16a828123860e248cd414b82521a5428486a10916171485c85790d4602041128bb5028e092c137861b02be055407c9305236104a69e082a50c1a08549df825b0b924f1c2308c170bda45340a5812916f9052e2f685a7225a2d245a7814b1699305e2398bd99b2e169218acb0b0b562c7a12dd3c104b605942de8215179e4efc15293bb062a1d8c9e3850917b2122c34686a51952398491a85ed225a1184676800b0f6a3d245398e71155d2f6610a93bf0b924f1c23985a5042a4efc23982a50b924f1c6d1431587762f62152c2150b924f1c5c0425b842a)))) (q (q (ReplayFast.packedGroup 6 0x85c1e78509091204a411285c302322f3c1dd921d1926059416f87e28edb2d9c5458b5d19ea2aa216fc76f1a520dfa112c2250f460b7c0f58509042e122c11286a70296122400d8019243a0f3c094816508c241242e185cb20a204740398071029e4d7c0f88639246a1f044118321158e43040b642df83d6142410b848b044a1a9c0a58489243a0f3c649812902ca118482485c30b96046403091550eb214dc00a824305be208c9c993b685bf1d648fb91db190237c495c87f91c32249449f867103a20ab415791d90ece2d6a112c1eb042e142424480190916130490e83cf0252118482485c30b9608943d682df20a204740a78639101a204495e8f9b269e3c64448896910861eec9a0837685bf059428481eb042e12240949049192608943d685cb00c20f3c2e18019243a118408c915505be1aac9a38c8100c21db47de87838382454a3b6c7af257a1dc4548916b0ed91dc664587c716dd1db678c839d12c90b7e6a4880d002a1d3c40242258a1207ac10b8489025241242e583cf0b86006424584c1243a324c230822520a204749648073029e18e416f8de326bd0b7e16f86ab105232841bb42df9be21a94412825d1d59089628481eb042e122409490490b9601841e785c3243a324c0b284610232455464091db044a0b7c91486ab23ee1d6495c92251be201a48c7853712a61fe44b480150f7647fc6a582c50422105432990cb15dd0b7e11281eb042e04a4824921d05be44cc1bb42df83d6142410b848b0d4a08941e78489025241242e5806122aa00640b2846123220b7c7de837f04de4a9c3db42dfa57a0b7c808876995ee0e7455442df9e3239fc4a98c4d184246947948aa0844b14240f58217079e122409490490b9601848aa91db1902170c08c848b243a324c0b284610f6a163c11292290d561d6495c853712a600543dd82c504220ed4865916a844b170c517801b0d4a07cc5628abd121e1dbc88a80e51aea2b1c9738e1e842f0b7c2e481eb044a47142399193042d0b7e10b87a30a1204a40f58225238a116c239821702961e9c00c85c3026604742f58073029e4d7c3b4882305bd1da691a87a915922b1c6a387f912d2258c4938c1124ca34cc557455d8f7a0b7a223c1330b85085e0f582170b922e0411291c508b6085c2ea812908b24b22205c40b15910dee3988fea842f08948e28473042e1eb41bd44238f5e2e3a1bdc7af22d10d963eb92bc84bb0dec95e4217844a471422d81290b860064099811d029e01c4039850900c241440f5847308b2006c32f8165088e1ac49af825d06ca495421192bd0ff24d3c1118f1905a20a0486e87b701823ad41a0821701ee0dda223c225238a116c09485c3003204cc08e814f03d614242f5847308b2197c0b28699088e1da45cf87710c7112f65be8adf04462bda223c5c3026604740a785090bd601841b28447104a0b5422187b706860dda223d2bd12120dee9a78ecf1e310d9609990510b1d08961bd87a3044a0dec2e481eb177d08961bd844703d604a42848165044a12f4239869f0f5a428c1b2855d0f0617aa2aec5cb11f601821b2c55d1702432c2e5806110221ebc816837f06ca162e136843c8abb4af42048f191cfe254c61092c519821f1c25c422586f6111c32f81eb025214240b284fd09061ac400c85c3026601842f591550f5a08947de9152844b157440890cb05a208922aed14708464c6421192bd1e321eec1ce89531842263c25ccc01165d0dee223865f03d604a4284816509721a7434d820509fa006422c87a90b8604cc08c806122aa1a2c1bd83bb0f7a32aa1bdc133003203043ac8061010217ac3d391370aba432c92380150a6e14e431a80f906f630d4157858b19da1dac3b687f924d133b649f8c211a562c24597859316391a2e7de80908abb1d6400d81f3003203042ae8537265a00522aec0810a7218d407c8c350aba162e5918fa3166915768ed858b0f0225a44b589271a7249941ce90ed0ff21d9436b8ac08973111c32f81eb025214240b2868b179e17542e483bb195620b4923855d097212f447d875919da11cc6938d090d3e11cc32f87b5194e3f649c3455d89fa120c2ae915508b21d642e1853702320052345c50902ca1a2c030878382263ed2345c4470252059434584b9097a23ec3ac878319db1a4429b478382ca111c345847311f6476c851869f00b607ac32f81290a12349c3c192bd19da491c684cd0902324ef40354d0990f2004c9454ced881230f43c04783a3b61a7c23987b5194e2b1c123837f0712432c47587d68d1707ac284805b0bd6111c094816509fa120c3589155003211643ac8e7323b61a2c08c8ced0f064a7c95e91471e3234243c0478382ca04a40f5850900b617ac27e8483088e1ac48aa87591ce60464676801908b21a2c30f857d0f6a1e0a676c45900b6142486592e105a2005429b8633182f18d422047838d624d743c187f915911e0e8ed87590f0225ac4b18d3918222b246fa8ac30f06005412182c5055a07449bf4783984a1fb40a6850f0a6e14e43b587650bf226e436b890d13f221aa3c0c7d70fa64b14491839d1ecd111e0f581290a12059434a86990d2e111c27e8483003611643d78fb51a9207cc0998119002a01843a782c91b65111e32f81eb0252142434b84fd0906006422c85c302660464030868b088e0eec65587810ede) (q (ReplayFast.packedGroup 6 0x25dc4ba8979124e30844968d3917522d9c5458b7516f62dbc0b28bf70dae190c39386bb0d7a1d94130851109de114441f4ba9800219a40df81c723b62ea25f0c0c906ed2ea62de90b917b212e467b92268ff706240008669025213060e286b1037e071c3fd811b09811fee26085bf21722f645c08409194d133e5a6859b165d102624f845e8313062434f8129099e10245ec926c899f062434f8c350813062400081c30cd10ade08d8e730702170c85c8bd9027e13fc2f5418982520624112c7f923b6089415087fa8313133c0948409039206244c387f923b60da41bf838921722ea45218b6715162dd45bd8b6f1b321b5c321896912c635a45f0892718220adc159823b02ca44fc3f68897144d2ea61c48bd90ff2476c5d48a8d158e2aac19687b522f2313a5d4cec71c3e307c4a94409930e1fe48ed827b17522dec20482a106fd2ea6112837e8b832ea403744cf800219a2182c3af1afe4e1a150c3e7158908961eb837b0fda0f9c710412980021a6434b8129148a300415090f5044a18049834225948a300487a8119044a19a40e381bf0b86137427280611f6a12a44a34225948a300487a8119060a4dec112430587f62b22150c1291802291434c80010542133c43c811902c2057c307937b03e217041c083050cd117060b082258cd2261c11281c8899f0a840948c010d2e1a6400085c10cd206fc0f88c8b02c2057c3078daf060b0c142674c8b9802291400a92a493b70d3c86f45c1980229144ed8bb50d961b3c39185c1191605841c34c8b8bda004c8228011142e1f1495088f8854304a46008a450d32000415088790232322c33481c7037e170c84690b909ba13947da85eb129212a60ae84a89917291460088790cd204644c386cf09ba261c6458061027e0e12645c27b070921e6008887885431a5c00082a10cd2071c61ad0b917b2365a254c13d012d0a860948c01148a1a5c34c800109520a825ebc013002a4a1a150c66912ca20a44c386cb0d9e1c8c34283d705411a164a88c1112b224a43f68dd30f2a3792150c4dd130e2f5c08c868505423eac2f54bd7930e004c5eb44a98d2e1a6400089db148a2ed436584a90b1e44e488f4c018e8a3ce25ecc5c71f092f5e83381c8948b138c3a186c88d0b0464112908c82531a1434b8b110252291492a4b9f87ce4412522cb7d0bf64a32342c1290bda476c34b8685171a29125c7c3e923f12e364b29284948b2d9c5868b6f16661cc4517cd3d18f925962e28b9290534cfc3dd91d7065a2a62342c12923b61a5c34c80010bf61a144638697025217ec5ec46858d0a3982094c1290d2e20a48e0491b8e62243e9cc880a9213005c08d80b309821734475c1c72565231e5cd8ddc90531ed4562869702521ed48f047c18b622aca2d2ce7321710a861c1827b217104a62e28128834b0a841904199834a0b8c0e98198825304a434b85a502521a5c6cb477189be0052348c05f20a91a163da86691c3e261c4a98c21158e1f5c3e9838904d60dfc1eb8e6a89a31494953437b9cfe25444218c1106f513062e184ff1f7a12e61c083850546095a253c8c71f15122e23680608907476c9358e230f7625444218c1124e20dee92e87ed210a0dec7c590db16d10dee86d8b7085bf09ec1ea41298b8e172c0308699000204a486582df0f6e19a41f381c7205d0b7e34c80010b8e432c2e580610f6a19a40de81c7130e246c1c283e9023616fc4a782df08bd04a600086990d2e171c2e5812900c10b7e253810c844b09ec1c141298cd206f40e3898704f60e141bf811b0b7e05646c283d702522da45b88b7b16fe0dec73f412987ae476c040812924d646f473f87d7124625446088225155a330457d4225a74e350a094c3d70f6a0d8c2078ac900da117c246858d01fa4b740948ac10e622afa0b2cb6719be2dba094cbd71592460c47589771246210c66f87bb16cd00060a587a502961eac000410d802a04642e140018002173c2e48dcd029500060a581290a12059408682250002006422d85c302660474030814f0f620b7c5da91ed04e209b49e2921d09164124349863924a220a49a8843a85bf142422d85c30266414400c811d0f62053c9e2923508c24874245904909821a343498639191620a45c68f5d06ed08960b2822521721a44112814b0a1204343d885c502ca42e42bc8d7508c20b7c3d9915523b637c48fb8c8b23821a4c8af8e1f1d56254c6a6914e85bf08940a587b10b8a1a348e04225821a14240a5812908c20f3c245868d0f62412495e85cb00c245543b884b91be247dc03489691a9645246f581eb8b2a2c62086c10d0b8a13440a5410d82961a0c34486870cbe04a428484fd090600642e1813303d61ec40864217956e08462ca8ab4821b4b0c94f810d04b907ae03080190f6645543d892bd253e084452281eb1c3d084678c934d03d7254c61092211a564b920a5c2110f46089410882a5025207ac284821709161224353814b079e170c2e485d500320b7c08e807326be1a1216fc12903d6142410b848b04221e9c11285c9054a0f3c2e185d5179e13041dd81190f521f8c0c391370f8203fc7c9421183d608942e48bbf03d6085c1e78509025208942e485d5192608449648b80842307ac10b83cf0a12122409482250b862f3c90e8c9302ca0eec8aa811905be1aac3ac8537002a0b1410842df83d6) (ReplayFast.packedGroup 6 0x44cc537402f804e1bdc112849b005e19a40e381bf04aa137427280612172255c4a48111015e025c56287b517c1255e24d802f004e1bdc33481c70d2e30d218bc0af027e025c18b8308905301ac4ab806d06724caa326c5b714a500be11291e9004e1bdc34c849b005e2dec5548adf1516019c32687ed269625d2342c2331a8100be11280270dee1a5c34c849b171a4cec342802f14f11a16414864d0d09067e0cf8f6c9053259441446858d0a019c54b859f15352e363da8b8c97530cb419b8a50971b47a470f895118222abc32689df8fda29cc0338a908c9b1c8c4ef44a78b261932013c697004e2df456487b52405009e34b802716f62c3c56387b52419009e0138225245e1a5c34c849b094e2e344dd8a0114862d9c5b78b0d15be1cc432187b524d62ccc63e89251252308449689791f22372c1b6c395072e0db42798e36971b1a5c4c8c7b51719129e56284a70f76382c486cab30b56442a253d22f12b225444948c11155e29cc55f8ac10e62190c66f8f8b13a228645598c7d0fd61cd424883e310d624342d885f88937196c0a54027844a1a6434b802709072df45718b7f151e3b5c556402789062da45bd8ae116e22a345558027065a310c7c5448389062d9c5b791d515162aa456f896300ce46fa241d22f0936254c2418d3a89371eec24d832d14f2381c2d585c514f5126e5498a97071e16ac2e28a988907120c209895312b225444218c21125230446e584a7150a2d8c5518ad900ce126a253d22f132228545498aa5071e187c25349918726264450e8a7515b60cb439884a70c861b8c39a8f8b189e17cc4614483987a4d52112c1290cba089476a87030a4a120c3da8942945f432c87d49438ba22f645c044838252089476a81230e06120c36989430d3e28bc4dd8a0114862d9c5ba8b7d16f62a2c3948bd900d234445a8896b0be634e47748ea0945f1b4c2e88bd91592387c4a98c2100d2489a4a1c6d3186a2d9c5ba8b7d16f62c343948bd900d22d444b5854112851e0698487798f8a2b1a112c4830252197411287790a1a1c747de8fbf04e60c4c1bf4779844a120c094865b158a28bc8ed805f21ce0ed4139832306fe0f5c56487bb182609863fc87ec844b120c094877904c21a7c11283e70f01089656482250f0328bc212c3af175d098624181291752120c0948a2f158a04a424191db0da6098456385c50fa610944b5426189061ac43bc843326a604a413c877909061b4c13086b108660ebc02d805f23b61fe42f587d312d2258c4218c110f761fb487e832307ae3e023bcc48302521de434f8781175328bc139827f17511e06241878084c309845564ba9a3b61ed41bf925507ae1fe493587ed12ee25d44938c2123ae25946798b1f1a562c723c0cac723b61e044b4884325e22b123bcc779145f143438e47798ef20894139827f06fd1de65be8b7f25fe130626087ba890704a432e86d30dee1a6434b870d0e161c643bb87790906432c85c8bd91d8e476c09c8445064647444a98c210fa62b1a241c525217223ec1eb8a2f0f6a120a517d1db15920dec56248fb82262f2a259c3fd07fe100450d440d8e9a1e3a094c001025212cc334821f081a25345e78ff511f5253634c876f130e1b2a3fdc5ab164912ce09480010cd2242c3fd8b7d02520004334821f0966261c56487b5166e20fc5e7827b19560dfc1f3882c907f17149ce47fb82520004334890b0ff604a40008669043e12cc35889870b922f3c13d81bd19563f94416883f129124d61fd83f900251fee09480010cd21fec485c1c3179d1fee09480010cd212cc35887fb0cd2087c4c387f9039209ec6558fe50b9220b441f894500de01ac03688f9129624d43e5832d189e17bc4a787b521d520fe4c381c904f63f942e0818907d60fa400a44b3896604a440c8b7d0d2e4a3a259c12910321a5c2598b6716de2c3439887cb158a1ed48b08a2f16651fee0de8bce896704a440c86970953173c6cb421f838e2f3a0c4c1c904f640ba094c00102520624259883f043e13bc4a387fb095120fe3fd883e89673f0412984b309ba138c36581bd00c21d7c08991e526f520fe27784a91291087e0c481290002087c33481c7037e1fec27784a926c201bc035806d17b242e426e913d0bd5087e0c48129043e1fee0a385bb26bd087e0c48129000220fc4ac821f12521e545d887c516d21ca433881d109de12a49b0894d09ba138c12987fb034120fe09487bb0312000427784a926c2138c334883f037a06e485c8bd91d8e387a41fc93500d601b4653832d17ae1a7c47c421f831204a40008951182219a427784a9043e25349b08b6916ee094c0de84dd0e5201843f683d71f55087e0008129031219a44a88c1112a6308427784a926c2087c26e84e304a61fee0de86cb00c21d7c8f28faa8953046c15b85c31fea479426e84e300c212a4008421f800213bc49a806f00da4d84485801d0ebe137439486cb0fda092c4c383d700c22f6410f813f027233047c6895689df139422f86c90a664d7a259cfc104a6068427186cb05521d7a0c4c18909662df456487b5225a171478944c196e62de47ee8952896706240948b7d16fe09845568001098219a2130cb7316d62de4392864324d23f74492893f12a619bc3b287bb09660cb4588869f151d06260c481290ff2476c1b480010cd207143fd85ed227e))) (q (q (ReplayFast.packedGroup 6 0x2dbc18b8adf033e2dd45b387f9246a2bdc1ed8d3312ee25d44bc897d124e22e469c884902ca3364082864d155104165218a0113760b84931838b1c960dc4545828d031e08dc34f81d9161a222429e849102090db6112802706da20dc4a6c3390786087c1834837833e0db4326c027061e18962e98ebe8aff2b3c6998ae689534d3478c436d804e0db434f857f195a2074254457f86da1a7c112819f0c4a25dc2bf46258f6a210c493912b1a3a49922bfc36d062e067c91a82610d3e4ccc11287b50b56167c4b28b1286db067c18b80270d6212c41b68cad103a0f2e2e7906086db1fe491a8e23061e4c5473f931727120e244ac895112ba34e44948c11109230941309335029a366c986829313aa29d456586430cde0aec6e2851d0ece107427b88610c4a20da112c22515890c3e65585c9105908961b6819f062e009c24d82250e26197438a83cb217232ac187881d1e662ad2187c7f9090625dc42187bb23e60c8c18744a7958629cc72d8ab086e7071c334436d804e067c18b836d0d3e0dca241cd5f155d0dce2e484a886db1fe491a8e1f155e254460889de862f009c09485d50e25067e013849b0e12067c112c21f0cd1067e01385c90e1204a465486990936067c9879235071e2b7c56c8adb15aa388c3988c4f0bde3f7a0cfc7090cd22534655802f84f62f3a013c02f004e1a7c5888b7d24021ed40cf4027833e00bc112802716fa0c5c24187b5166e0db419e92b086db1ed459b849b19da19a40e390b927390c5e5478b7f16f22dac5b98fdd0e4a24948db893f12a64c940ff87ba833f2b24017c02f062e1a7c586819f1666129c8e0419f8f6a067a198c4e509de170c0998ed4862f067c112802f15be2dec0138b751516000c554836d12fa212418b832306722bdc1c68d58862f0db44be8849033e00bc013822515be000c5548a8b062e2dd424d8ced09de19a40e381bf04aa252426e8061015e0444184809707120f040648af714d60aec1ed8331082d0db60cf8317005e009c1128adf00062aa43da8b6716ea1ca48f4849b1a661fac57b8cf326150c5e0cf802f16ce009c5ba8b7b044a47a45b783170d3e2c341b681c506760c1c1c48d191bb23bfa1b6cb0d16de2d9c5ba872915be290c50092071aa225a44b1861f124e30440b28dd9227e1fb44ec849107c620ea18bc027005e2dec0cf822523d22b7c5458b7516de1ed46c98b3316ea2dbc36b8b670c861ca45218a01137644fc3f689d91f2245842fb85c51642158418b892517ee059476082e91dc90c5e610892d06da36620cfcac5005f1934017869f132100be5f0802f0c9a08948f4802709360c5c3dd83230f6a322c2e2933f06e648942bf8ced0cd2067c0e381bf23ca425c12a842d0d95067e2778669033e06fc190887d819200da2bfc5c526da20a439487bb0afe2e344bb89790dae249c69c876703fe3362414c87d166115fe2e2936d04c244fc2bf882899172e045cd89ea8aff0f8c1f0861f0b8a2e3436b8c3513ca160c2bf912906de3b6a4f2ca2913ca20ea5c6d217165d20a659891710b2a171458f4317a3d225446088c8b0f6a0c5c5b48b77166a1ca43f58f0d22f10c5e3da89511822254c610849b062e1c8c41484ef0cd21b2c36481c7037e3e7426e8061171a01b499c80af25b52e363f48b8d23cd20a6369865d0e023fc48d68eb2862f2544608849b0fda34cc1eb90030da613bc33481c7037e095426e84e300c220a4088831699e70ce46768b8c9917254460889591252254c3fc8261227e0f841f18c8b137e291c5b48a8d16e21ed45fb864319be2cd42c28ec105d222f2645c951182244fc1f183e10ff2256469c8c8b184a400c36b8b630f6a254c6108e4307c60f844a88c110dae27e44d98b2f1f22218474c4c8b8ff225644948953147e26dc5448b6516da2fdc66f87b51662161476082e9188d2f86326822519161a7c5f04c8b844a2b84326802f23d2009c24d8a7519161eec19b87b514aa2b445cd8c938b2a2b3a645cad915ba1ca424d895312a2308460887b515a2202c56a8f4d171b19a40e38bd88c9b00bc11291e9004e126c326869f171a2abc64587bb0646382c53983331562324c676c65d0e023ee2649c6691926071c0df84e304a90c3e05a830e992719a49af81c709ba437a645d1e9171a2b1c6b08951182225644948d3912a630843f687eb14e62b0c55f83e11dd22fdc0348abf158628644c689d10da61bb42778669038e06fc12a894f09ba0224030812310b22ee441c8c3d8c8a19ba5c6cac7155e2e343dd8e0b173630f44ba8c210a5a01a261ed13f04c20f841f18ac113a228645618abf0a5a2ad461a85a71e2930d67f6851d1282249c66f4b8d8ff2254c4ac8951184224b469c8c11227e098456089d1131a28645618abf0a5a190c6cc8fed06d91936017849b0c99243656685ab159d1936559890d0c9900be1128027171a1a7c93d9299005e1a7c61a419f9eda067c0f48f86986b4c5c56c872914ea2a4c19687bb12a2304494c87b524f2202c56a85c50b2a41fa5c6c9911719307e369806898271ed45c64be1959a167c7ef4b8d956616c42d58ab50b8a2aea017c38f0b8a1ed49284027844a126c01386f7005e2df45c68669038e42e45e5d0ab16492ec63da90a8971b2dfc57186990dee126c55682e1072619a45be8a8f155a0cb40d18d5692af) (ReplayFast.packedGroup 6 0x337c4a98c4d18ca30843988c0f03a607543e58c4f05da0dac20986e10d73053428e892d03aa00c403288651192238c1f287370d7222f21b5c36b06da291a1b5c14d0a3a24b461080310f96289c432889711c61cdc45e836b00a70bac029823b1d151cde28e858508a61262370ca19148e0ce480346b985d20dbc731845117b90dae1b4836b199e3aea175c8d5112e0baa1bdc02715061cc43e5830f24320dec199833715de298c324d197173614f686e850b02950dee6278abd0f6a17148ab431783024452187c02719021d8c18787d1062e28f44fc89b316b22a945438f1b035e0cb43dd8953189a314432b85cf09f22c74232837b04be2f3a1bdc32d0dea24cc49b885d014a3cc441982fe851706bc19687bb12a6313432b846512b224a4422828b18a23c6c5fb837b0f3242f429e41a7835e0cb43dd8953189a195c2328f1b09f22564494884505162574424895118223144324873b034e0f7c7f486b90dea1e6449b895b10b9069e196886112661bd402790bd05ca069a35ccfe90dea24cc49b886110ba05141cd84188c9306bc19687bb12a6313432b846512b224a4422828b18a23c6c5fb837b0f32395c29ed0bf0c920bfa1bdc32d0f7625644948bf70cde19c44a88c1112a6313c3f6851d029a289c73185631ef90c5e013830f19020c5c5428aa316ae3c6c37085cf163632a45518a85065a1eec4a98c5116ae06bc91d8ad915e21eec4a88c1112a6314462689af13ea28e43e586b90e6e0dec3f783df1c7202941cd830286f71cdc39c853d0b2a0dea29ec5f30a791ae657887bb12a230443e58c4f1a8605341ee86b9103245ca35cc57d06f617c429ec5c916950dee4fa8a390d710c5e1878ca9061e009c2e78e7f12b224a466c895118223e2c14987310f964e2466f851d006221144a9892d18a231347118c812432319418b8a1514e22a5454c8a2717ee0f6c668889711aa158c45e82eb85d6001426986bb0d7e1b8472c43178526053428e803119c60c5c5088a7b10c201946688855111602947cc81d8862f338c149851d0f96265c0338f1b035e0c5a187c02723b60c3c209837b140a291c5b48b5f16e22a349248aab065a1eec6278c0f12b225440ea89291822221466f437b861e104c01386af0a7a0dec56087b5165e17142cd8b4c8a831eec4a88c1112b224a4627866f1ba6289c22488dd08d50b0642e8859114e2144160820b0b6a007a1bdcc810a820dec8ed8c810e62221c36e836d124a25d43da8cdf0fd6160c53e8f1b1535221e3988a3513e22a0c550832d0f76313c4ac89511252304466f8735110b3e2c28e814d00ce31fa29ed1db190214f451e89f916b22d8c5528a87163a0cb478d81af0f761b4c4ac884512520a2c2d38b4d0db6165459746db8afa20dc39186da906f20942ab86df88da2f6236dc7bb12a230444ac8929189e19bc6e9851d029a1ae62d3883a8c9b1cec510453d990214f42a0ca85154646545ab453d8e620dec8ed87b526d20db44ba87eb17020ddc2f685138aae44ca1ecc3e706fd0f2e0d78fe286f7387c4a9836d15790c3e8ed802719020dec73f895312b231344968929061e291c5b48b5f16e23aec57c8a8d1fde49245558cd919be1ffc1b483dd19c63c6c28e8317944e195c36f889711aa112472c84d317b90c3e73f89531842248c187802723b608dc73f895318420c5c39893890f6a17148ab836d9842284a187c0271cfe254c610892323b608dc1878e7f12a6308418b873127121ed45099156861f009c73f89531842248c8ed823706f6187c3da8e7f12a63084187831795462bc46658b56861f39fc4ac892912a630843988cd919be4e24149851d029a279464b87d3131e284c3718a3511862a8211bce7f12a6308455e8ac1044b284c563421f893e00ea100d0fd1306296a0c5c7b5244904a602f90e6820b435c90a92fa813b0ccc19a8a4e805f2b643988ada804f00bc013809d020a25345644105805e009c04e8cad103a2d545be831724be1a7c2b2409d805e2df4013849b15f6027437f81290cd22b8c0d1821f155a34745ea8ba2813b00bc5be80270936027434f8b11020a0714334871521721fea082c02f013a1a7c58881f916d62dcc321810516f22bec5be8a0913862ab497f8d1d12a625644ae8c51125221246838201091e0c5c571923517463d6c170838b031613b47ba808d033f20d444381d8813b0274082864c813b00bc57d810516f22a3c15d8b7d06661ac42588b6b16e6190c3928a091386292c0138aad1a3a25644ae8d39125221246e287671a0e080427b85130da61b6c094830f15c648d492f83891eb60b84796861f0b8a114c27683d9007e02745924105805e2df4013869716221724946402f804e126c0cf8317020a1bfc334802f16ce2dd4394890b15be2a2c1128203043e0e3a112cadf16ea2bdc1878d3307b608944be86b9155100be24d8027020a1bfc334890b0936009c08286ff0cd2067c18b802f043e080c1e5402f805e0c3a112c27b0dfe06fc75f84dd04a9041618b819f004e48d43fc822506da2d9c5ba8adf16de190c0828413195a20745a8823703f21a7c5868541106e25dc4ba8979124e24b469c816519b214f43b58267091e124414382bd113e221447381d909a608e435f4837995a207491a913f0f6a4c2a11bc36d004e0894082894d033e0c5c940410586da)) (q (ReplayFast.packedGroup 6 0x1eec4ac89290062254c6268c650b8e20643e28af90eb60ee45558723051520663dd8c4f0e460ee457c924512a230443f783d718d618ec4ac89290062171c258857d0f6a20646fc8a95135f3ef44cbc38111c30dfc089888480f3171c03c8736834f1eec4a88c111d12256449481d50c7600c44a98c4d18ca171c0d38b23159e1f144198f2b189e31ac3f7872307ae0f7c5d28857024636b40308e9b1ce6092c08d8bb512bd069e209863b0f762564494803112a6313463285c70d661d8c4708f2b034e1142470c7bb0b8e1d8c47087c5158e1ed491148e18826256449481d50c7600c44a98c4d18ca254460886b318d61fbc47081a78dbe069c55548e1984220cc268403391c200ca4c1cdbf14f523862e4898311c126466548ae692ff169c4bf49618b4e25824c1c5c912b525fe6548aec92cb1f345de496187ae0f6c56a8da9179d256e2d38f3e806700cc0c5494d86d6215a019c033126f4cfc499c7b514e52376379839f1b1d00ce01988dc92572bb455885ef1e85237646e88e1962e17bc2c28b1291bb169c79e489f95761ed459446db8f8a17c42f98ba50d733fe442b40338bda009c02486af006640143dd83370a7b074c5738e810b2a47c20e9c557104a0ee489986390e861d140bc89148067009c35786db0bda01244ac895d108a212401982ed0b8e14f40e986b88eb7209486e83b90ee61d0c3a29045158e05e466b41d583aa1cf480446df87ae3aec7de837f1ade0e0412581cb0eb60c3235cce6d244911464ae884912a6313422843ab8b5e29b20e9c1d3075514f62ab807906660cdc50f9133141901e603c81a3143214f48d68a1e8a7b01f403d853d0835074e4a9883312a230444ac892920261f1431d80310c3e1ae43f68c3b0e46165478a81450772074c1998f4483a70ee44a989591252257442481d30dbe2ba2443d0dd07ce3f341bf88858496018236fc3b91d01074e6268f2b0c7600c46328c2109623fe420d841910ae21541c688e103a639d445e885f0112001424c867303f6195436986df15a22f641258e9b176a258236fc7b5155e2f641258e9b176a253a29ec07d00f60f5c1ed841d143a0e2429e837e8757254c4198951182225644949013189a3cac632861f0c760eac3e2895118221fb43918c3b144a256449480310aae161458985f7174a215c0918dad0dbe22064a98c211ff116163da8ab4875728943e2863b12b224a40188953189a31943f4814d17ee19bc28e883b00ca15f47608585119222f417483ab07c920ce61086e18de201a21d5ca2512a631347958c6518422ee41d08364806718ec4ac89290062254c6268c65108a1acc3b1873700662aac591828b034e1c8c1dc8af8806718ec4ac892900620eac3704031806600c433943ab8f8a2544608861f0d721fb43918c3b0962165440c8a9b0772388c1d548198c76254c626836b1e5631944ac8929184206bc6ce865710ae215442c846511c2074c73a8f7d10710eae4a88c1112b224a480987c512a6210c31d83ab1d02436c78f46b98c76254460889591252404c3f4814d201219bc01886b88e6f285419689968dc3254460889591252404c3e28953189a308442185570c7612c454c93af144a0cb478d8e0f0cae1b4c2a0872321b61b7e57388250dbd1b6e01392188d73147478a453d84962f621dcc837061f1bf45ec4049804e3204187804916b20ee435c8a8726e21eec191833714ce2e6c29e8ed28d73254c62686491736299c2e285b5169919262308cff029513ce137901c89a7171c86e44d19ff226f2228cfe912fd0ee658e8ac10b2a1ed459743ab9842307c36d41d3800e074c24c867286d711a4378865280931f2c187802700922a145ab818b07560db45b4836b19521fbc8f18af08757254c80287bb15e20cdc55f8a650f6a19249b6437b8b924cba1b5cca907ae2afc98683b91f8a30b408d8bcf0b9e09bc268418b957e1ed49b685c522e5013628d802c80931f2c18780270d5e1cc41bd8049009a1fac4bb88431a1e2a346548a7706d629ca026c04d195229dc539818b06d71ed42e7934c83171cc44a88c111a6629d43da881914fa17bc54040538e621f2c3dd8c0f12a625644a889291822337c7c5851d07ba053403288651116238c0ec8737032222f2026ca8d009a1eec191804b124a337c2c18eeb14e501361b6895280931cc43e58c81096201241998337009a32a45588a5700a61fac867897703fa352c3da865715d211842ca8b9b15cd014e3da8ae90b2a17bc57385c515d901361918c8100a6013450c8a470096249466f87b50b0628a2029c3370e621f2c3f590cf12ee07f46a58fe30cae2b1c53684611736062a026c3330e621f2c64084b106d624944ba8cdf1f16013448b8bc11256014a1b5cc2114262b1c3da818b0b8a45e2029c51d0b06014c1478bdd09e6114424c84d311aa2382029c51d0066053403288651192238c1f2873709322204228836f0d7d013666c8cdf03fa160c7f18a4880973134610900680931cc43e582ed0f76303c627895312b225444ae8c4d108a24a4608884918ca337c1b587d11952014c025804900f6013403e8a19143e01e420e8d3303460e241d58a1d060e230440c833d146216d44c040539f16053428e892d03a6075401887310f96289c43286b9112e238c699873700a622f21b5c7bb12a230447c589591252) (ReplayFast.packedGroup 6 0x69c550832d0f7625446088049006617141c78ad716be173415a80790e46374c1eb81cc856b009c0278a83034e2a8419687bb12a630845af8f2915dd069e0278027006617140008b9b1415062e124921080fb1394204404f8066173c024803308a201f402480330b8a013c5428b690f8a069c1c78aa315b20cb43dd895312a2308460887ef07ae062a0d3cb4b00022e6c2da8a64809f012401985c5000201f401386af0b9a1d8c31d804f0826069c3cc91e90f9a1f144df8a47151a256c55587ff065a3c6c3dd8953189a314460490bd05fe0bec27c812b117d069e01387630d5e012401985cd00fa00042e2804f034e2a0415a838f14ea432c1de89771086387c1f38996877b1fbc1eb86b8856b2e6c2da8a4e834f009c3b186af009200cc2e6807d000217140d382b50f76387c1968f20856b0e3c3b185cd009e104c258895912a2211460887370fde0f5c35b86b920b62a4c8e1832d12b224a40ea863b0062254c6268c65108a30844198f2b077a3674071885d056a2162105c01f04151ae62e682c08d6f2b54160d0cb132d069e000804f1736069c3b787ba834f18ec4a98959189a24a46328031234e254460887ef07ae069c6358953189a20cc79582c111c20ef64ef889e85830f5c0d38a3115aa38dc55d812306721adc03089cd04de06ec5da894a809f013c5468a8114ee16d45278b9b1cfe29c442190da809f1b6c31d856d09620ef41c78e7f1c464e244a9895912a2257439d873d189a308442289291822212463287370062013c5768a9515f206bc6ce8e0f17d60b0215ac8a710a239a2027c7ef07ae3144626863b0d660f7c5d2886f11ae1ae45a98ae115561ffc78d8c09126e13e417289970dea0e2402782b51f2a262c05346b9984231344198f2b0d710ef636d8b9b0dbe40141de8aec8dbf18ec4a9895912a231346108929182231940188c6b0fde0f5c36f89af10663cac3ad8a1f137a2b2a3adce71113e2b5236dc6b30f321f144b289bf148e2a3457c86db15561ffc49b46db973627020c5d0b90fae092c6c6407d806617340c58049006601f4228c6fd217101f601985c500fa1f143ad41cd839a42e203ec001009200cc2e2807d150217bc53e84510f761dcc69b4451951a2a0422885f30be228444e5898512a625644a88c21106624a46089013174a019446486db14ea367c42b8a0304be018236dcc1108260da403c872307ca1fb2228ca111396261453b84510b6a39fc5cd8a4e88a3254c4ac8951184220cc4948c1111ba404c36d407d800200cc2e2807d12ee210c3dd832d0ee63c9a03ec001009200cc2e2807d200a1eec191832d12561144839877397361dbe645864d8f6a382a228d0cb00f21c8c3b787730fda0f5c21e407d800218ec0138049006617144a98959189a30844948c650062075403e841308a219343f4866f0eb63cac419884b146228642f78eb6909714740a68065119226f41f2464d8c762564494803112a63134632884518421fb4425838f23861cdc5498ad51e5636742f9864c9097256449481d50c7600c44a98c4d18ca2e6c85c825f0eb6212c51888e18b6a2832425cc3b184220cc3eb884b0be62e9442b8d9f113f16d452a484b95aa0e5c42b8ba50bee227a228d0cb00f21c8c2a087ec80f3432c03c407d92b224a40ea863b0062254c6268c651842000401985c500fa2be45768a1f1e5620cc2f885f3174a215c6ce8a9517360ef62da8a5680fb000401985c5077a01f43f483db19ba1ed4557407d86662574424884308a201ec03e838f2386436c549407d9736212a03dc07b00fa106a425c9591252075431d803112a6313463291a7184220cc44886db15a90ef6199895d109225644228049004e0ef403d807d0e6e106c7de854187ae265a1dec33312b224a40ea863b0062254c6268c651842009c3578049006617142b684b1077a0f5c3f489971f7a1d6c79588330a821b6c60481af153d1d6e7369178877b012401987ed0e460dee84390b883a73ef403cd0b90496258436640338092009c357803300f22a1458d837b1636074c2e3932e83a72da458d83bd15e24cbc58d81d326d90ef63e290051ce2254c4a888e115b101e60198027009201e41de8b190b92486a1dec5c9130617242e987d10d661d8c1de87990f9a1d6c512899b159e212c54c93af132224de31d8f1b066640144a98c4d18a20bec72b8c09073613e449c484b9d7e212c5e7876f0496258485d43bd8ba624dc1de899092c316fc1c243bda00a39c44a88acf18221fbc1eb83bc926f25fc8028951182225843f743bd932e36a41de4079804e01e490c48e1984230443f783d719ee265a03cc079126d074e2d785fb03a501e603c88e113a9277e3e2895312a23134610883318223cac6cf8c6b1c6e1fba4eac585170126f66cf8e3692b7221c56348e180f2256a40cc5a715d91d6e2d389648a7b46043c782990d9901e6019802700921abc2e3807906460ccc1968337103214f42fd86010bfa1d6a40ccae71532296c41290dd0302111416a8bd88eb74914412859506ee2adc54d90eb03020fbc86e843e8a7b14f44a88c110eb61f143f588190e460ee4573475b8b8e2be43ad8aaa90331fac39183b91d024912145cdad0915069e86e88e1175901e601387bb12ba21244ac884500921abc0198079034e0a2c5918ae70f8a32441dc428b8c76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x172c5ec8dad11af235c12587430e8a43d408c838491bb2dfc5b091651bee37c43e9846712d22c4442186a523dd235e12580671d363f944a348d582c23a3a151c2a30701232617088a8918f0b3c3a2906e913f06bc19682fb116622b45e09081115121be00a8a3290cf432c1f48440909731346288e77117920de1a681c1044d1dce44a8e588edf1f2c6b9476d87160ca420b475b95a20b8454d473795aa0b8454f44f995fe17bc581407980f22cba175c079161100a601486a505d6470427c8e608a43174429046f5932642e2175c5c505d51b7e6a586490ae511561f382c085d700a435282eb16422c342c984548db71614942423d835208f235ccce317422faa35bd00905261fb2019c6fd0065189e2e28b528ae717144634545876a4b021cac6f3072a363a2a0ca4500261d14127453d904a306a290c4e508be33a46ff44f985d6171401486a508d1134656a8d21153d11a691f91e0877b2a5c2d58a9886cb06d4124828085d700a43528c1325090a861ac81810889074e2728992834f13740cac13d00c1059615b900d0021040e02784dd0d9d019e2728a4518020432027d08900c100ce1da82d3049607041404029805200cc3888bce806700cc0138b5d16f6013c01980290ec61bf46d690b9004e1abc5b38b5d15162dec08181230f8a1b4c31d8a43140226ec2588b2117b22d4403481cd034e25a44b1896d10ae249c608891111e6075463580668207048c369863b148628044dd90b916422f645a885f10be601a40e681a712d2215c49381d5174900a601980290b9e2b142e48ec6805300cc0138b5d16f600a4027c1650206013a0b2cb6716de01e63988d0e809f2c840138b5d16f62dbc36e8a8b16ce013c57b807915be059455483cd19f905964dd8a0114862d9c5b78ac50dba1cc43e2863b0672012c492897502ca1cd45fb8f8b144e158c0a688d50f6a2ccc76082e913ba1e84234804d125e2f8a03ccb6715162dbc31d836906da2dbc5b38a43140224944ba81650e6a3e2c28e8f7a809f009c5ae8b7b16de1b745b3873120da2b7c0278cfd17423752027c027158a0da477f8b6716ba2dbc3988b7b00f21f1431d8a43140226ec2fa85f70ac2013c1ee8ba5112e074c11d8bf7032a311c49241d38dba1af4863892f0742352c4a6404f96ce2dbc3988b7b0f8a2d7431d8a43140231a47c5846912ee25d449387a1125a336439a8bf705d62e92014c0330052013c0e98adf0b8a0e3a0e9c1d30066013c2e690cb0542265a0e9c0270d5e00cc0148a8b16ba2aa4027810315ee30c45628adf0b8a1ed40e98de706ca186c1b5c16106d50d9641584e30e86153429386cd04da46020e9c1d3056e0d943a18745077321e41b5c1190b490d9670990ff1291074e1fd83f910f2138c3a18bcd0d99040e2e282b4809f00cc014802700021abc0e9804f071e2b7c1de84d1170201f44a4811b056e309c1c3860f04a20042033cba50a8a0514313404f8052009c357803316ce040c0e98b2115522dec3e28b5d0c762a2c0278b330ac2019c4bb8d4b1e560dac1dc40678fde0d940338ade87732aa45ae8b670c76290c50089bb12ee25d46a58c030f4230843b682e51b3a3bba1b2c5c7219615043f7404f904a155c2fd8837009e13e20e9c02700662a2c5ae8aa9035e2dec5b38af70ed2288c03c8ac50f6a2c845bd87c50c76290c50089bb166615841b287c50c76436c4588cf918061e84181846505ca2eca081cb2116f600045ae863b151617b41dc8b51071e4c2c0e685f10be62b7c03e804f03a6040c15b894909a33f046b784dd2195074e55481af148628044dd8af70ed2288c86d81d31a9622c42b98302877317b45458b5d0aae134441283b90e8613e63a2887902f218e2268cb2115522dec3e2863b148628044dd8af70ed2288c56287b5166617d42fb856103a60d961b58ba106c9074e0d787c50c76436c458892719f21e8418181d508ca0b940528db480930f74268402980662dec013800115161abc0148b9b0b8a29ac5a8804915be074c9028af709f227aa24bc73b092e19ba27cc5cd21ba01f42bd90b901660b540c5894883a717142f6930b00fa15ec85c80b3194e09240dd8e9b03421d143da81f4809317344d781d30e861d1443c83fb158900a6019802716ba2d9c3578b210052012476541a79e561bcc0d343bd948a040e1f483eb10f1013e3a1854d094636ea024c5c721ba20945ec83b905aa1d0c3a2887902f2335c562402996422dec57b804f00523ffc56f402995162dec57b80790f8a18ec258876300922d440e68103135e017c26e8553077a1c8c3a187450fd621e44ba8119184200a21dec82b0a79040e3e28a43140226ec1eb87ef12ee25d44bd8927184224440ea8ff900aa215c47b81030a1e2b141bac3fb07f221e2081cba50a8a05a431340498b8e0122027cb7b0f8a00042f6804f09ba171c985807d0b86040c1de8adf07b60e34448822312c61c8c45b86cd04660dd21decfc102362522027cb7b1642013c15ace6126150736378836b034f2e84034404f8092013a03ccf2b17422372027cadf071a1acc3e2863b148628044dd8dcb044625a44b185210e7a352c1b58ac50f6a2ccc2fb8561174a22a446a82e905ce135441a8ec108ca219a024cfbd17b2092c5da8fe5070a25242df8fc08067012401984510066173c013804f1506) (q (ReplayFast.packedGroup 6 0xd944a480cb01fa03fc6c28175184e00446158ac4851b14842e48d22833f14842e485cf170214842e485850b4e3cea047c7cd1c55014e4bd802900a62dd40478b6f0daa2d9c3fc80270d521aac020898b056a1dba029c029011e1fe44b2819f0a2a00a40cf8371004e1aac0fc86a9096225940478c8100a60104290828d10322bca146c1f900821fe42588053117234744a88c111a66174c14690c90daa2b6a45ccaa510331b54146419f8052009c35581f90d5212c44b2808f1902014c3fc861f10322bc45518b6306521f2c36a819e9033009c01486a906e21aac0fc84b112ca023c64080530ff2010429085c513961b545798aa51a3a254c4ac8951189a24a460889831a6615448648ada86e300a404787f912ca25ec1b8851595e22a8c5b183290f96313c7a7917286e300a401386ab0d5214844b2808f190225ec41687e30da607e4258805300820a362e7828d06e213d640c8ae686e326f468e428d97b62a620cfca0f0f763034627895309ea1454496803f0d7623c4473802c80a71fe451f89fd16ca2bd45538b6d0652014a047c9650a42009c01486ab03f225b45b38b7515ee26441c4909d0e5218ec5548a0113762b7c3e683db05c234cc4bb8975124e1e8445c8c5918be114c93e8371011e063c146819e93ab1754382498b92ee25e46a589271a72262a4e6c27b04ee089a4e5c02700521aa4355804112ca26f43dd92311382347478c49c1953226fe2ca8a9a937b1ca44a98959189a34e4494898b8eca14e44c1c63b0e521924629496d92ca148401380290d521aac2e78bcf0baa17244b68991077609dc4de8323068e1eec4a88c111306262a4dec9990082089c0e889bd12ee249c4218c590f762bc41948aa2937b260c4de8af11a662b624dec1d1181e3b1c8b54983930626665a785a7163d264601485210b9220b42ea8daa9317357c4c2cad50b4e2b3a383c70700ee0b1484f86cf0a5e1d7a4c1c7231d661ca46ad909f15b20ca411987cd07160b845e9496d805214842e4882d179e175413d8daa92cb25944b68a6b0a42173c2e4897f964216a45a849658a42259401380290d560d341e192c1179d25ee2e4852092cb14842e48521005220b484980270d5625b44bd87cb12ca16d4533497ba1261fe42e98bcf1d7e07043f192fb04e647cc4a88c1104c2120c1eb8fc480a71f2c0298c4e92db148401480270d560d4c2e98bcf1d7e4b024b0c55b098924be4978b1e907f070403045218a4220fc4abd25b159125365d88b24907f00a429080272452253441f8b36929b429c290c029004e48a4290894d1712009c4cc894d8a4200a40139229129a255c4ad88e5230a019a4adcb4b0b362cb246bc0b91736235c85c4957969e166c598494d80523ac43da8ac711ca2afa4a5c8e5169d24e65cd9117232d14862908027005248a42e292188a43009c0148521127248a24a3ca650b462cb249ccf4f0b8a4db2290c5c50a4124de0ee91008a4300a411a8937004e48a47368520926f1714014823511ca009c9148eb10a4124be2d78a689257094c0d048f38dda01a2470c5a7163123761948a508dbf1ed459645738e52088a290c59500cd04d609a8137061108d658f88e51645019e59888e5166900a62b9802916fa08d43528b1100ce4a32046c08d014d019e01482350d4a2c440338b7d0bf6480211ac02900ce2df411a8ae30dbe238446e918a846b009c0148a8f00ce2d845b5863b16fa1b7c11a892b125e2ab48bf832d1e3617343dd86d32196256400089290a423c4c305860f11e524be5aa9379241124ae03380291bd908d6014823500cd23862e2912c8dbf009c0148a8f16fe019c5b08b6b0c762df457d86df23de0ccc4b48953189a3144324823516aa44b42da8a6f17362ab41ce81af113f0bec447c799198108d62e28dec80cf019c654802916fa227c5aa892b0052227c447823515c6019c46ec029071e42e45aa8b7d0b6a29bc5cd80b9069e235e0eb814a913f1714447c029164a08d45718b7f1bc2009c5b08b6b0c762df446e8aad07260b8444f88e0846b08d40148067004e2d845b5863b16fa223c59285c521722d5446b917f12571a942b248d7875e1bf446b488f8052019c5be888f075e2f6489848e1951e1a9498e488f8052223c03342358052019c5be88dd26f229bc2e2823491bb019c0148b7d164a16542d78b3714de43cc898488f804e2df48988b6111c237c42338b110aae16bc4ab47fb8b9e223a033c0670ae700a45be85cf0b924622033c029004e2d845b58b7f0dbe25a42b983891b960e245be87fb217209ec13b83b5155a4bfc5be87bb12a631445bf8ccf16e642e437e806700be17143eb882b0f3213b417d8099035e2a3c35288dd0b86138c2ac878f0e461d1460790f502ca07449c3806a91bb16fc08d92a9128d1fee5be8b2516fe0e246678b73027e1f5c6d680670ff63ef427f8fc118e2251a3fdc799155a4bfc3dd895318a216ac17d8b11035e1a9454745738dbe25a4014802716fe2bec5be8573112224ac57146df804e00a45b08b6b0c762df442191ef0f761a9497f8b110dbe1fea2b9cb7f16fa45946fb8df111ba1f4c2308b2512d2210c8f787bb0d4a15cc97f492b91c22d5449586fd2172223a495c8e100ce24ac2a088f3128e138c638492b8232462485c891184960e12479c54121ea251c1288fe491c3) (ReplayFast.packedGroup 6 0x423d872104fa1efc7dc44a98b66287c12e86ad0b8a2e6c2bd80430b9a42e405987bf09520c1c7dc8271033e13bc36784c509c612ba254c27d037613bc9814129825242e2198ca1f04ba287434d849b01d61efc0948bd8822309743d4869d0d36020424d87bf066204a46768669037e095427184dd09520184038806d026a02bc0888fd701be025a254c75f09512e8613a82770619287650e8e5304b92c0e3d4825c943b2c0c50e825c952f1b9c4728b2516222a5c57d4b8991ca2b225b6cb31163e164c5854b0384ba1e8c12e85b3160529c65388ae296071ea49568ac8952f48ac6634a738b222b52538d35715b929867168067046a23948a84a4b98c20c0a524c5ef240928e605c83571ec516ce12e86a10f4e16cc3d48ab28b6728e42e291c704ba28e42e287a30d460e3c3d48a49149616cc5944a4b8b42294a524c0b926b5291e5828b19148b164c5954a3f94fa2ba454d832505c22fba51cc25d0d421e9c519c7a915662adc2c98ab4944f0cac5f74039833600e2510c5931599287e3d3825c89f331ec025892485d713e41754a1d8f522af250ac9691b1d036600c80d8942314ac4fa4a0f8b262c1a506cb090e622c42505cb1d0e622c92504c7a304b927f649389fc940b054c31c49fd98f62aca4fbc27504f611024fad09b0b8527960e1828093bf2f444f1481987ea0fdc43c425d903209724eace931665272e38a81bd0cd126f629784e8932307147bb44df80e6006426f811d0b85262e79b8aba8b532aec55a85a914a5260e3d78aae8ebb01cc038875c92ff172c76a497b8eaa370a04ac0950d5235124b6c6431be525962e890b91daa3a4413786ca92934b2c6b292d29287138c4c94819804e20643d787ad042d239e3da936c91c32f0c13883d091af054c0ae80fe91a74b643e987d720a61b9c1c68af491930d3492748b996ca27bc56c48198b8a009c3d687538f5e1d4a403c2d108751fee3e491068e571d3c1fa88048297052c12e46f588020adc03544238e1a42e2096c14f025a10a20a5c02702961eb434b84228d5313fc2e144d1a3ca12a63658f9d0cd1111e27184470951133e27186f4895336b4522437b8f4225a4448414b829609769798026844b1f3c464414b804e052c12e85ff044a1eb49428557268d09761bd8225804e1eb411285c522b508962e2825d004e1eb411289530f7627dc19188d70f5e387a112c0270b9e1eb48c38c211426089212ec0270f5a1a948e042258b8a097401387ad099d052e01387ad02964da425480270f5e134411283bb02961eb43549225268a284a354c02702961eb445c44a9804e052c3d6825d17190eee8908bce8297171401384a9044a1eb44fb8c8b0172052c28590b904fa4aca112c6a9004e1eb4254825d0e561a941dd8b8d0f5e08921ddc3bb004d1cae354881887772f3c38883bb11a51aa639586a5004e173c354472b8b8a1caa3bbc5bd0b49134601384d10eee1a9401388070d5309743d78236844b39fc4a98c210d5230841124777804e203439546a996be1f1c5778cc1154112a625485c9004e12a42e78bbe8a8310a400a8ce089530974013922f0a821eb435486a5061e05b44b4884309511aa601387fb0a8317140138bbf004e1eb48c380270f5a097439586a50eee1eec2a086a91cfd1dde12e922f12a630840b6472ba392009a354c9f70646052c28580b903ae1c7a2a0c9f723821a945cd8e7e89a31ddc000880d0b0911a61ac8442880f0ffc709806c86f72efc013430f8f5e2b1a145d2e91efd0976013825d0f5a1bf44a18dac84bb009c3a0825d06f60c3c12e8027101e239c3a085210a8217142e8828b11c215344e785210f5e20141fa84210d510c3e395802704ba0c3c3a089ce861f009c18788e70e821eb412e88050f5e479484c840720b2139494d85c521723a6c035903513ed0c3e013880d08d20c3c3528e7f12a630843958027101a201c3d787ad158e2adc2cd84d091e3024c2bd472b84ba1cac85c48e191c218442ac48e780ba017c89d48e18e82201484c8a451de922e6352928484bb09743528819804e1fee3d6928484bb009c357825d103232a43fd880f0e8214842a087ad0d96425c93388049033009c3a083ed0e561b2489d84dd0762265a12ec819179e22e401387ad04b922e640c8bcf061e20640138bd91b9e1d0452286c9096613fc4cb4819804e206402d8741213e09c44694819804e1abc3fdc6910e8220342ab92a28e57009c3a090868d5300444a7430f861e1144354472780b642e2354c001061e009c2e285858f5a322a290c3f70c262012187c027061e2efa28ac0cb006d0c3e013830f101a1d043d686cb17b209b43c78557250900a64948d390e5640241438766804f009c4bd8b5516fa1fec2904027804e14840148b5d0b922d242e788e080a7275402940298a42173c014851514d625ec4bf4515805214842e785c9056b145415a8a5a8a2b16bc2d38a60856b16d42d78b16833f412c2ad85290d9101f6549832f14a901661258fe480a7174c86487e28053148401380290d521aac020805306b217240cf8b6716ea01f45b782b500b10a365e787dd05a210f202cc6d50f9644fc867872712ee07441578d4b00b2089a03ec07d05190dc63e6808f1c7501f629089d5004e00a4354819f0d5614840298965000201f41ac80410b9e174c5e7891d05a2))) (q (ReplayFast.packedGroup 6 0xb2c0fb48d1838a4bea38dc56919a51a460df8fba85231424331421b8f52086c1488ab7156a044411085738b2e294a10dc7a904362b1a1a2c71b1295086e3d48aaf1562086c1dd86910f4615cc3d18111103e202412a8961235e04a691687a9068a3abc6f08ab7156a15840948abe868b07141aa8fba8253360c468834515821e74398812891a30f6c1c688d112d225dc20b8ff10fda0abc3698e8692c30d5c3e146918f521a443d18aaf156215ce55f8ac90ae62b0a348c3bb04361ea4348494b8dee198c33284fd1e811a4608887a310121a4455b472786be1f0a348c94b1b0a44dc4b086910e4e2b9a4b0c81f0f860d7c04080f902fa05dc38c811d0cc60064657494b8b862f6427e870d0cc51a468a58aaf25d22ad45648a910d22294a404c81f0aae1f0c31c818302fa2f645f3871904ea1e4a12ac6f70cc6199427e81c7037e095238dc6f70cc6199427e81c303720952313c4fd0cc50d163d0864315810a1658b8b1315ce2c9454c8a5b07b637447288c568437086c72940f5903e1f0c07a81828443208c724421b8f52086c1428823044204443e1835106b61e8c94e4285868a2d5c56b8aef0442086c142880916c20bac111428584422d5c08887c3157a1e8c1424345868a3bda2d6c38d05c21a421a2c7a906890cfe8da88e51da10a161a4833f05090d161108ac30f462e22110c21b0e360c8c7798221068a417c1a8835b06ba1e9c2d6914b1296189c7d18ad092973e8c59646278c763e8c57f8a9b0c4e29f2110c7a70f52086c38d8ef3064604441108ad915ae2b2c31d891906ae0d7c07a8a93229629d49d68acc92332b4447ac59714a9088655f8221157916b6595859714c5088610d871b1de6044431d822115d20e342d6835706be03d451f8afe8b5b044452e88f50b5a2bfa47ac7a3030508867798111044203d41bec593156503d640f8557222a03d476284cb08b20df2110c1110f463e8c0c1c81f0aae18e409c8bd9030601cc03882210f261e4437e87608e37086c40f871a91c3289c53e421b8f46086a393c59714ad086e10d87270f0f2d4c5a48b4b12962d52393c72716361e9c83247278f4e3af410d8a611cf908d611a8b188d230c9c05181498292436a312c5611d1217ae0478974825f09ec03040bf812604bc05f421b9dba1e9c7c9862510421c9c64a821b06ae0d7c1c7421b8c4a208434881112092086c1c780eb00823b14264854d0f0e12bc118801b039d086e34888f502220c24183813d0bd6143427f850513ea170c8e6807300e2053c7ce80ff0d9e1d843c6821b05b11c9e4708ace8c4b044431287c30f4e24648a189610e4e2aea4b0c35f1f251c9e1c783570e4d246619f8349071e450a470cb23164a2c4c57385ef1ffd1c9e3938591156d1c9e5918b2514f62c4c52d8a4915cd18963d4871b06a20d6c1ae862515751c6e08887c28c4f0e4c5f746258c4a0e3c84a4625871e2b3a1c8c3c10721044608885cf095916ce00c89bd0b85162e3128caa8abb1114926815318a913e60018b6089df13bc1c78a7315a113be3b1907e895b09740888b030b9212a63d3829088cf06d440b83510e350eee3d4829195762adc2c88ab4836b204c1dd411182222c0c55f4111941209743d3825d036a1a6c08882910b8a472a148c5b3022209740da869b0d3a41fc5dd92b514421a7434d800324e106d612e87a70b66044412e82910d4e06d42e287a323a50a4612e87a3036a0a445878b350b32189a148c5b3036a17149ca923911ca46720dac25d0f4606d20ebc1af064a2fd20dacb0304ba06d43538466836b075c12e85b302220a144118bd900b606d42af83cf000200642e182790521119e08885b304ba1e9c93b914b16da3784523863b11ca1b9c5928b111da2119c4ee4475948a2c12142c33124f629c4142891916c10cc698b8b78836b04442d9825d036a48bc8fb8b03229611d435387a724ee320477291b506623b4223ac1110b664a72142c8e5264d06d608885b304ba11d43538b030f4e0a141ad8475160612a42d9811104ba1a9c3d382850b9612b40da4285850a0bac2558a71152e2b0a255cb770e522dfa175cb5b0e522d8203bc085048a01dc7fd4285a4ee29c49aa896318222af46af8a9716f106d62e5825d0d4e1e9c5ec85b310460b4414284e30b7e15740bc81811f1e037c0618097260606d478842858b96171c5ec85c305d60a14148c27f052112a612e86a723250a4695b82910239126e5928ea9166d11d62d9811116062b2498b842d958e0cc64728abc85d7170c4f18117050a09e413f843d05561042142d35f0d9e4934138858a83af04442d991d2822309743d18110825327f455b411184ba0cc40eb85c50d362c0c2d987a7022204a41a8931a8253075c24d81290661075e504825d09520d5435383310b66075c2e287a719024e549b2916f050a1fe417584f900cd0a165bc8b11166e13bc27c41d784ba0d5435385b3085a0a1400084750e4215e40eb442d84ba1a9c3d383550b661c9c25684ab260606dc86685cd217243747dc8f11255210b447044ab816612ac85c44ad938a137c25644a984ba1e8c25447bd807601bc4b044a9866209742d98b0309521c5c00087270b8a2e6c2e690b9143a0d4486e87bd060e09d421e844502a6061250ecd710d5b2af49568ac689df1fe43928b72895316cc356825d0952) (q (ReplayFast.packedGroup 6 0x1ea455740038bfe17f430085ed0662000c58d8b2d141e088c5b540038bd61e5431d86431de640f41118345069649d41c980030d3a08849d4916d0e521fac4ba8c210faa1b4c313935e869718ec23a434585da0d7423a8695068a45b2111c82305da088c001834986b63622198c5c90bfe17b41988b6b15e23ffc5b443318bda17fc31282ed0c76190c198834924e249d47709338869311d434a834524e50cc62f685ff0c4a17f430083311c62000c31586a70f86375c1a48573156d0cc6321863b05da207c35087c306620d2c10c86d30dee2dc48318af28433207c35087c30aae1fdc3c98665002609d410c81c8869718ec5af8aef0b5a274a198d0f516c22dcc37b87f683b7048c07585ff03b60cc419fc5c916d10cc658d8b2d0ac22b641c98b6b0f9a0b8445489631b95076e09180eb0bfe17f430085ed03b62b448d48ae31c520cfc2e48acf15a2288419891a905da088c56e87290fd61ea44bb8d250f410cfe5718acf0b92288419882ed067e2b7439487eb12ee1e843d4914a867f2b2c570833105da207c3fb86a10da61f0c6ea89690f42452c1a588f483b703ac2e481da85171f0c3d4836083b7048c07581db1ca5088e1ae86a10d45076e17686010bfa17fc2f682231de6208c145833f06f6076c27c837116561a745dd43718ac2164c9388371161513e66eb869b09f1076e19f81db0d3a1a9c7d18b2a86f7208c1108d9503b71f241c982e105da000c7688c2903b50cfe3e482e1067e0dea145c2ed04463bcc1ae828b17f6164c38386950d422c12383cfa30d47155c6e384ad80863f4a1aec823044206041ae81550d4602047eb810101fe032406280c1059e0fbc7d0428b87260b8425690eb14ba0a2c57f8dc711c10a2e3fb8dc71ec21b4c1458a7c895b1f24170856106f5088e3128223166e2ba47ff8b3485170c8c5ff42238ac20b8417682230f9222a445e896312ea164c14592fd0da61c1c3fb84ad1c611fde40f86a10aae3262383cae51d122c42312cae7164a3ffc59140eb824603ac8a145eb988a38bc640454392ea3a22075c7a31f260bb4075838e82ab0d747b040eb81d601043538e150c36057c0aa8542895b17ac99c438b80220054009893a84472be459a862516fd048e03b84ad16ce1fdc0918223071618ec5ae864316de2ccc59082ed0e0e4a048fa8bd905a2070c0da92608e0f0ddc0c088110b962f6476a897b103227dc332438b8c762d743218b6f104a2ccc59082ed0b2e29ac18b83448447048c3fb807704462d744b9807715be0b845998b210ac22dec3e488a912c60e2a342c2d1038606d21c5c2ed23a90dee45489631a3d088e09187f700ee2b7c2e482e116662c842b08b7b0f920e4c454896304462dd437387d884472c8459988250b262c3418b837682471fdc2e4807716ce0dec3218b6f0c762d74323864515be2dec3e48af70fee2ccc5908561095a088c342838b024602947fc8ed512d223f4458857720662eda342c25f17b1134623e806087172dd45bd838b05c2280452189bb25e62df4394906d1a661bb44bb88b10365088e03b8b6706f6190c5b7863b16ba2dec56f8af70fee12b437b84d116fa0f6c11186850e0d204e2ab8dbc8367215442c88311106027c17e8301064a06ca268c6f7101a1d0440287890d9213442ab84fc86f701dc56f8b7b0f922bdc1708b33164215841bd47f780ee2e021b8c72906e11f8602092ec8e570c947cb470785da1caa090c01702410ece38383b28fbb0d4c88840498f8a01220b2c11b02c91ef63f28cdc8e6b00d43de472b85c222aa0b6cdfd02d9048686181208e230fa49804709802a3e3a383c7e121c11be631888c68d731f1c35c44478c22111a2eac3e92725174e02f8d748b53190c39a459d904a41da2aec2e12051101e3ab840689e30b4441b41998c8e0662277c711103513861708fb089530d048934477901e1caa026c4f100990c463dc831088b701d4270402d89e200b21b2c5791f8500ae40e802a86631f948f4421b88b63ea202bc27f00ad06d61ac903e833f0f7439e87f081df17bc3b74077843617243d380eb036a03bc3d1821b00ee424c7c98357179e1f7c3ee8309060e02ac13781bb176a1b2c03687f680ef1e8c10d81b501de04447c9807709de0cc203bc0770dfe242c332407786be1ea40208dd71c5e174c2ea8bcf0fbe1f743838365033e01dc26683cf0d9d06d610d81b5102a0a963d484a8851b071c33242858a56132a0dac21b0b921ea410d81110ba617540da8713191906d610d80ef0f4604440da8961051a0a1494e428d8e4e11da142cbcf054a09e413e85d3123a0d6c146855d045106d63d38f9281df086c0888813036a1c243d486f910261f8c5e78271176a172448c87a704ee3704257878b0e8a09ec20282851bae07d43e184c901de03cc36781a10b7e025c01a42858b9216a20dac21b0b921ea410d81b510261e8c088828512321e9c55d859d194924662e985d5179e1c3c3f18277093516766eb838e850b1e9c142449b8f2637042ac4285843606d48a587a3246a32a440981111232102c38481b510260e3c6548285190217545e7870f05a61f8c3c58dc1071209ec3918761055208a4191849b15362a7c2ce8a508937126c3f6897711621e8417e85610146297248cc919159d1c262e987091919086e3d3821a92971a440e28231045a) (ReplayFast.packedGroup 6 0x59633e878c8253138c3a88be481eb091c1c240dd8d52349a061c2a302c9014e3d1805281231a9c1af902080f3432c21f4077941a2c1a02cc52b0985014e3d38003854a1ee45198053000604a472a882306a201e403b4053854a28cc02980911ec20554350855706a21a8c2fe905f084e0162048c2a500a6208c5198349012232c41d683510baa43a403c8445061213cc0c080bf0709024615280531046172451987a901220fac1f480dd0e1217f42a586390302030a06ec3e907d6208c03c80dd0bfa286a06ec3e907d6109c2a58a1a81230a94029882314660ecc04880dd0bfa180438480f503061efc38885c72195060e4118349044212b207ac5510c5e432c16387f700c1037602982a514660ecc04880dd0e2e1d6415b85c721963ed41bf811902260214030830527564c0c145870881bf24ec53640dd854a0b0402940c3846a2b1c4bd8ac881230a940298a3300b3208c34d83490b8e432c7da8a1d06fe044c239898700c210941024053854a28cc029881f0d42155c3e187a9012201641bd89610bfa060a048c0910c02281202cc2a51466014c35080590d4220242fe860113fa0862048cf6b13a6103a02cc0f50b8e16f47da4053854a1ea406e80c30122014c51982a50b9201642c580df1f7a1c7449582731fc9037e2e382a480b31a6c2154053854a014c19f82dd0b8e3ef4390805b00b21a2a048c0df01860a941a580910b8e3ef21a5c0df01860a94519869b0b920d2c21584670aa211f426683710085119e7de8baf0e3910ae3328663037e071c23e84d286e30a942e3847486ab190c35e434b88ce26ba06fc0c3054a28cc3d4834b0d4e0d543e1881511c1030e06187a901bd030e3d480c307ae0a942e48ac715921f1419f826112ea30844918069258a33047b3433f92fe0b767fa8bd88517152c24e87710855030e3d480c301bf0a9406ec5c911c1030e1528a330d360b7406180430516037403a86331fa5037606182dd054a1724519869b01be1ea40fa80dd143617f415b863081bf0a942e487a9067d030e16e82a514661a6c3d4837100e2037c330811b012e030c151466180e201d4330806d03ba06e48fe466188e623d45ec437194660a943d482dd0b921a6c19f80dd143617f415b83710e4e06e42c586610cce35fc23e938700c11c9e69f83708cc3162c31343718b8211cc03740dd8b92180408c80dc867f0cfc3308a1a867f180419f42dd854a1724519869b05ba1c9c1b8811b118d0dc648c824d06fe0e1c1b881130c4e199248cce5f08e601b2393c69b0f5217244f881f5143617f415b86310b92119c50d89970bfa138c48c8057056e4d82330c4e30b9626f45ec46318e4e283c50e847308fa1984318806e943b40bc3334a0fa05e1992393c7270cce198c2c582de8e4f11cc23e806f06e21994318d3870e390dc64c3837105bd0b763d4869b054a0104393835f102a0b740388fd70c620adc07091b885bb0b740fb81b91afe3e9c1184a099b221c62160c5c7058127f63868bd881230e041bf8113023613cc04849f98f8a1fbc6438d8e93ef0944636468b84fa1a2a4f8c119118d27763e2900e90cf219c16c417384e6189c1c240dd856e03740b181731cf1274e14e879090cf09b498842c7858e219a4dec24b1daa1b3a029c81500a5140647a86630a0201824d9c7c51b7125ee49d859700cf019c596493b94ca29a44728a629257071c345491989ca2f6402b915486bb0d74578490b828a106247ac66704fa198a470cac90d5a2afa19fc33f02320adc9bd806a867f01c4039833e918f39cc5ec48ab96f21b9c5b0489d94162c6a441c9b313f228f444e4837935627c451a889c903707dc11742cd859a20660f1822e8fef044c151c2a307091f263c98789053e0b62383c6dd15491be638c86628deb132c26485030ab51b462b882fc8d3b41742e140c38276030a315cabf0ede2b02313c27f07a906ae0d587d68c4b02ac0638096868b095400991fb068908d611a8b1a8bff2f4403045eb8e16358a2c5c05d00b61c722b9c1bf125513e602d81c717cd134e7de8061022612e223ac357089d119e38084dd074e4d7c90784d70b86046c9b0444f9f7a3efc18481c7016a0182027c701009d10b67398256880f125461e43bb892a113c337437d8d2a1b621b8c113070d0d6e200834484ab095408d8bc6868b04649bd80710c261bd419fc4e5021909563ab8251080e139436840eb990e333a03cc69b0f8501de03b87a90bfe01e455f80eb06b5019e0338b2a846b08d459240798f522afc3d48ef300ee17f407585ff06a2208c30085ed04aa2cdc59a8b2b21d601e416786f909a6111212ac0770bfa09541be41298252088a12ac6a106f504a61a2833f025220542c541298f5204a403b85ed06e24ce44ba8c2115622244563412980ee17fc2fe881f0d2a25843d4837b04aa04a4563437b903e155c3e18fb31fa50dc603b85ff1c610d2e1aa869d1c8d0cfe1a58af1067e01dc2ff8b6b0bda3ffa1a5c5c906962fea1b0c7c90f9a2dfa1a5c0770bfe0d2c3d4835a86bb3e7c577435b958610b4564434b9de601dc2ff85fd0c0217b43d48ac91562286c56390630b261b4c3fb8ab2868b01dc2ff85ed152a2ab42e48fff15550cc61dd8b80850b1a7c72341dba0960a12091c231045a0a6c0fb40eb988a38bc2334003824603ac0ed80030447)))) (q (q (ReplayFast.packedGroup 6 0x12b407383450f5e173c1ad83cd0f561e8c3d6842086e32dd45ae8b7b0dce0dc2210c11108fe11841bd8041158a03ce70f8953189a308435580f30c762a4432b81af20b61ffc4f78a88868b1eb480a87ad095a039c23d85d100c21e8c23f85cf079a1eac2388461005a0d14088837b006a010400987af158a4b3470f86d312a6313461086ab209e456a1a2c255068a3dca1e6c7a3095a039c01684710c1a3cd4309861103fa004a1b8caa915be2d745bd8b67079a413a19fc057215d039e3d680e70f46322a073c7ad0f46039c182c2dd13d50ade1af835b0021039e07380bc81e72d6c56b89ef16bd039e18282b7005a1eac2e785cd217212b43d1857b067e044484780f30f5a039a079c07309c6415a073c1110ab63f4c26180e7008203cc24684af0036139421081f113260c843918ac51c3e25644ad915b1252317219fc02d095a0d7c1a2835b08950ade01687ab0b9a12b403a82550ab6044415b80190f5a0cfa15bc02d00ea01c412a80bd022212b42bd84c3015a0adc3d684ae867f12bc2614305860a1e8c30689ea860b173401684ad0af602b41b881fd8eae273a086c69f21a1035606a8a90805b171425687a3021a00b45b78b7515be1f3c0fe846108fe1eac5ae8c810b9e32f45bd402d8f4612b40fe847f021a00b423d85cf245e11843d6872712a61eec6ef89ea83fb12cc016c4ad005a11fc230810d0b9e1eac64087af23ee2b1c55e8e9d129100b60fe84ad005a42e40868305022223d2182c68711e900b608684ad09621e8c2b685cf23ee48bc1828b6f16ea2d745548b7b15be481c1c9896b12621eac5b3872512da0cfc288802c860b04340fe84ad0f560444182904b0b7e130c187c52b08ba1a72182c1fd0b8623c408681fd13ea170c3d187ab0b9e48bc2569057256e1d743d6814f0f5e2014182882f037a02f2182c70922b506f61ac8d7a821b07f4086830512121eac256847f217217341da8215061e06f4126844a8a5b06fc33443058f4614b45b78b5d16ea1b545a884ad096215b4182452d821a07f4256852d08e211ec85c857907664acc08d81bb194e27ca296c10d09671e8c2c2430f87fe4e7a086c7a30f5e2b140fe810d0f5612b423f90b90af60c3c0de811b015a170c825852b0986131434f8042861f0c3c29681fd01ba0434256847f061e173485c908f042a1a7c70f84b312a630843ed838906fe0934121844b802a1cd20dec075095a11fc2e088f5037a091c34f91ba861f173c187410d895a12c43d1856d021a2dbc5ba8b5116ba1b54182c5cf16f61eac5b3872506da24fc3b2853b005b1f1c31e8d2b197a25ac498802d17c5085620081191ce504363d187af021a0eea0edc1190f5a4aaa086c7a303fa173c10a871700021eac6408579095a11c423091f70b9a17445638305021a01cc3d6844b00821f8489b81db0b85112e8af8e1f12a6313461086531a562d62086c1fd01ba0432182c07500e20c1406e896900da1a2c3ed42158f4608541ddc7ad13d508562bd80ad0f560eec3d787a3095a07f42e7830f23ee42e408687ad089617048ad89e7048e1aa41f68b8b0f76254c6108e5d04291aa6402837f075e20ba225c5330a521aa2086c5cd03fa1eb408685c31f6a1a742008770821b16fc08c810d25ad0eee3d587af0ba217342e790b904860ffc64091f70e2e2b1c18289691b1a1f6a182cd4b10861eec55e8b8b0caa068c92341fd895a1e8c306830508fe322c3d1844b16de0eec56f87cf16ea0c142568aa905c242e42e78b7b240e0e4c4b488b1124e11fc884857b16ce026439281ab060223d434f91b703fa2a2a1ddc7a30776112e256830508fe18343d18c8b08961e8c2e784ad060a1834847869f0e221eec4f3832d1c211c464a98c2112920c3a1b8c6130c220dc400987348897184c308860d09a64aaa182c7a30e222dbc5ba8b5d0c7a112c1824753855e4c92182c71d0609112e23085cf16f61f1c65e43058f461c445ae8aa916de2d4430684ad096215b42e78b7b142625a44b589631a96249c69c844b15be1eac182444b8f460eee2698cf0860b0e4c5ae8b750daa18f45998a0113762d9c9b986550e4a21ec1dd846b060a236a016c44b17d200b2393d1f7189a30843e98bc48e3b1e8c3068c8a8e370dc496b47118c1a1d4a384d1f71c3a457c68d9384860b18f418282248d5722e45b446a98986131402086aa885f10bc21a8fd68d47017c85c42a59d3601d427182a500de1b340598f9d10ed1a860e38e90895b1714256468b871209321dcc7a3101e11dc1f688050e9a0ee2256c7ad095919f616981c10461198685c84f902d916ce08d80dd0b66170c291878d04da09dc7f2465b837a1992318c2d3046209f43c6424d802609348fd837e8bab0d4c723458b96be2aac78d8a8c8503045c34e420f85a210ec107828089db196c00044df98a230840b6921f16bd134e1ff8776899f284c56044ad8f46470223acb6f16ba1b745bd4467873a13b2216ca07155d10ae25084c2884f27d4274869d00ba41421d9d2b3076a09bc1c2437b9d4a1bd21b8c6110c2600521afc755099d0d2e008801500690cfe3e387251acd0c160d4871a85bb02b42bd42c180ae09f463b42b789ca415a152c5c30266137a145c5050ab509ce038821884431f1468987ea843310b41c342058f4a014a0c1c24b0dfa1b2a06ec11b01b9) (q (ReplayFast.packedGroup 6 0x16423f847108f6021486e80950b86174485c82d51946039c09692b7088103763d787a30776000401685d121721734256805908e215e406e87a3001e173c0a580ed1e021d3c3a685c313ea04b464d8323158e107c33040ed805a42e425680590af21e8c007814b01da153419f8ba10f1903b6000802d0ba242e42e684ad00b211c42bc80dd0f46003c0a5869d01da01c43d58117029e01ac80c81bb255e096418640ed88e2109c2bc85cd217217440c3854101f20cfc16484bf0f1903763d18fbd0f5e4acc1d98215061207040dd811b030e0d9c01a803701f101660168b9b202d00b600087a3095a003c0a585cf00b211fc238847b005a11dc4078085012a170c2e890b905aa328c214812d01ce482c035844321de11043d6825904f646ec1ac89ea812b203c7808a4d0a9a328c3c482d50e3d0216007880f08ee0ee41f688050ffa1d340ed85c2805b405c02c85d1010a15e4256847108fe00043d1800f0296173c3d587af005a010404a80730a9a03b450884ca812b1a7421380ed029e03e2042c4ad00b211ec3d1800f0002052c3d785d1217215e404a81110f5e003c2e787ad226e03840b985b280b300043d184ad001e052c2e7808501ba016440787af02da1d1c3a685d12172173416a854107ee1eb447a89eb1902452c91781750af6110c220809906460d641c480f303ae0adc56086dd230d075e5548b7b08ea3d7a0b6c00f101e12b429085d12172173416a8ca30a81039e140854080b3405c85c87a3095a003c0a588f50f5e12b42e685d101ba021400087a3001e052c2e7805900e61eac01682630082039a08ec30f0b85039e00790b90f46173c06e802d05a6452c04284ad02961eb4257801b0af607dc04c822f04562b1419181a3230e05b44b488b105fe279a02cc4ad001e150402c82dd20ad037604280010f4612b4007814b023a039c40783ed01ba20143a690b9075e08541268015069600ec264411d8f46003c256814b0846318a06ec00f095a037408d80590b85039e3d187af0b9e1eb44f3915b17322b148c387bb1846133a04ac11908023ed202cc54d00b102163d1800f000212b403a807108ee174407387af010a006404a869d239a04461dd80ed830e0442042c0e70ba201c400087a3095a003c0a590570a021e8c256800f029601c400080e720ae174408e830f0f5611dc2e7802d04c60eea016c02d0109039e00790b90592000423b874f0f4612b40a585cf0f560ffc3d782430f5a0ab40e888f513d62b145c582370082456c264848d01cd021623a82408003000404280b30f46003c25686110c2600443a7814b21720b2419f87f50f150216042800f0c22184c00080110e9e1e8c256814b0ba242e42de85790592075c40783f50f16015c220843d012e03b470241d78f4618344f585d11dbe003c2e780010c22184c00884d321720b2404284ad08fe11843a7860d0f46052c0eb8c810f5e1fd43c8878b097e1b4c7eb832306b62b120ebc255005a2a2c5548adf16ba2dec0eb8af684ab0b240f282550d0209f425b878c84ab0794020822a82971a340a5424195522b7c5ae8af716ce3d545454085800218343d183048003184c308860d0f464b1c25682a508f611c4042860d001e1e8c3a7806d0af2174485c82c90376090419f927f04aa00043c68edf1bb612fc96842a58e3a0212127c719225d021630986110c1a1e8c96384ad010a11c423f87a3001e173c306874f00da174485c85bd0af20b241208255054a48bc12787ab101e0fd48c6814b19021e2c3698ac5056f387c4aa858a849f3b7c12789ea854b0ffc9de4255880607a4156424f9bb603ec07c804106c5021630986110c1a1e8c042871b19e1021600784ad010a092634b908e810b003c3a787a30ba242e416487ab0296021440783f50f16015c21e84411c0a03c42bd4085895a003c3d587a30296183485c85cf09a602145548adf16ba11d457b8b671eaa2a2c56281fd13d502163d582c90e9e1ebc04289ea83fb0d1c02082cc82231f841b180fa810b2e2c8a5857b0132044401680410992123407381d10456021440082ac82232d7c90980f396b22a845af87c70355039e6a7895a805b137c4a98e7e801f171401684ad0f46039c23f847b01e6044400780b30b9e09540fe8249049e045c3129297012d093e0088755054a42e2124c4ad01ce11fc23d80f3001e00b42e7842103fb07f4390400f8f4612b407387ab01e611c4016824f001e01ac85c824903761eb48dd902513d5003e07380f3049e1e8c256802d08e20d7c43c8013001d093e01684ad08e211ec2e7835f08fe01c43ab806d049e0b04390411181e600b43088613079a02cc0088757022107f613f827d1a09044685c85bb067e385a079c7ad0f5e1e8c07381fd0f561184256847f0b9e00b41a2825506e2044415b875506f603cc02089ea856f0adc2e787a301ce0d144f584ad08f6174403084ad08f611fc016894313c600442df844b818e40d215bc7a3056e27aa210d2cd21710ade25680e708fe00b423d85cf0f461ebc03a855b0f560d1412a84211579095612a82b6884311841b889e712b618ec2258fd300821082225c0010c921b4c5e0896b158e2654557442d80823f4a210cac51c3a1eec4a98c51085a2b1a0fec02d0c220d1430981fd00210d6e3dd8953189a194c55e4345805a0d7c3d183bb005a) (ReplayFast.packedGroup 6 0x71c03040e588921262070c39d0291034634284d0818f0fc45ef403980820d6418782d7224606d47378175007209f4137827b11ae083a01cc041004e0b5c1ac9123036a0784063817500c2073c0688039094211cc26380e1022211140ae813b01ed03863bd824c81a30d640548256818f017402f8553039e11f438c8165098d02461ac804101da08ba013c0c706b2010407e8ca1069606f405c80ab02ea009c06880e501c20244091809101a2031c0de817500820d6407e80b90d26076c18780152081048e6c38fd309921bd4281867d00c10246063804106b203f40558027037a05d406880e501c202e46508d87018e06f4020835901fa02ac650834b0172024401380d102ea0394070803b094200546158fd30246252c0e080610aa60832070c58f093e329a068c027018e4394068834b00821a4c25284cb0a8e01840e082d10369034603a80c7037a05d41ac804101a21a9c3d48dd7085e10e4866881a81a3031c020835901fa02e46508b80804f0244063804106b203f405c8ca1004e385434f86a50d261a9c12e80d10c2a2e02068cb47168a2cf459d88e51681009e06381bd02ea01041ac80fd0156328407080e5043e01041ac80c7037a05d40728ca101c20d2c01380d081cb06dc49b801281a301041ac80c701fa02ac05c87b10f6a0344353825d11d103464a59040804f038400d801518561ec43d687a70c32009c091911b107d024606381bd02ea01041ac80fd015602e41a58ca107860b04465809101ca03443c1806081cb127c24e80e18c2e000430d409181c2031c020835901fa02ac05c834b0582232c0de8175093a0054165849f1942039462a8091170103960208359018e03f405580b906960b04465849f194206f40ba849d002a0b2c1e1802d102e2e02070c04106b2031c07e80ab01720d2c16088cb1942163c068806103820b446c381b481a311bc064c5050989031e1ac8041018e038434f86a704ba032449c80cb06960adc1e182c1006e127c64f830701ca070410e8061087611bc068831909890ade15b831d01a3032406780cb018e0384353825d0696047c068835900821eb41a282cb054e089c27881b700c200dc23784db08110d16062841109460eb41c2824b04a6018401b846f1b910c7615b80e10d4e031c064869f1272033c06586a506b2010438b835b006e0d140db921d090e0f3c49b80c50f5a08d491487590a6e180c18e435b869603240688939018e0384353825d0d3e010400d849f0632131423790dd00c2070427890d903ed0d2e1ac80b5063f05ec6db4319a43a117c27d852309d50ade06480cf01960d64020831f068a127c262911906b20c646db817b056d0c661ac80b501ca0c621a2c037036e24dc06284a3098a151c845431f8192033c06880cb018e0d64020831f01ca05ec1a280c5056e11bc01b81b7126d0d1603a90b7003611bc0fb84f100c10c7e064893901c21a7c24386a7018e1a941ac80411b6e02d418c846f0f5a08d4914831f063b169c3c340c986b203841a280c906b60d7c05a80e5063a1a9c352869f018e1ebc1a5431d87864a9c10e831d08750d7e1ad80e10d4e0d646c58db6868b0d141adc0b90af61424464434581c21a9c1ac8041068a362c7eb434581c21a9c34f86a5018e0d64020815d02ea057c6db80b50632017c1a284bb1702065c816834b846a48a42ca8066868b057418c86a7068a19ec23784c50aa22e021a2c15d06321a9c34f801b17020c7e2a8855f09890b060db83c322a5038606383590082038403980cf019a05d44a590190582006c82142c186b203840ba8db7016a033c06380cd008201cc7e9812303821414030420d97021e8c11a87870b22019a070c20d018e0d6402080b9015602d407282a50cf60b04264849d093e0314070830585962062152c01b036e1a444578013054a128c82042c18cf611bc86e806105a20c12063c35900821a4c18780c7018a129416080ab0f661ec407040c78d260d64020906b018e05740ba806b1b6e128405a84cb0992140c18cd0dd100e0182187c1e5059608ba182c2dd045e10ec18c81f685bb01d403882cb045e315421d42c186b201046db84cb099205ec28182b7a1ba443c030406780ce2cda152c03701c209660db81df045908361ac80410612083411784311b6d08361ac8db706b20c2c10681b706122324020818102ea10d407e804104b2079433f8e6f0a8e132a12cc31f03ee01d415485070dea1634257801901c1095e06381751b01095619782e5206109363438662848314a429a8638846f1a6c847422b81760d5c85a8100842b37e4643935484172b7c2ae8aa883b71a242ea41d7a25a00063d1800082e71bf44fd878a82df09e413f844082db152c6bc4143a74a2ad2092c143024a05ba0a7c1c317cd052e00a80110026251209bca77066e295a096c7af1569045e2cf8acc80031eb43d78ac5156e0004108411182ea11a2079c1190d3903c6386878c81db06d40cd81f681cf09bc12b40dd838a0d4c183409597ce070c03040858576082a007c43d0886432c86e827f026e0f4a000c5c52172003c00087410ba236b474d81d30f461734042806b25361eb422589ea810b0004042800f0f5e111c50d4085801e00042e685d11b5a4bd202cc77d05321b2a016c44101e210f2000c00f0b9e12b43d1814b000200b406e8477101e))) (q (q (ReplayFast.packedGroup 6 0x6fc0d041478f52030c55c4103888a0a7421f40c39daa030c22e87a5018725fc08180c30f6a051a102c3d7087d030e08180010dfe1bdc4bf804f00de1c0c38086d30186081456287d312c6304485c82b513b62b0c5648abb0906169c6bb4205820625fc3d881479702470423f8c8a81871bfc4bf80c282071c0c85c8147020607be3d2933c828f040c3dc897f1b99040e00086ff0dee25fc02787031daa1c0408190b913321ee415a93312312489c3dc882700de1b4c0f7820507ae051c1ac9060840b1ca46dc41ef8e5242b43ea8d6712c630443f5862109bd051e369817b001e10fc15783891e09040e38190b912fe014c76440af8d2202bc184406f86c23784570404f809e051c102404f92fe00040378ed50e021b4c081804f16fa01a43e28963182217b43f783d7027e265a027c1470206000437b804f00de17b476a87010da607bc22a839113f244c21c8c113072205841c482a30a4b00746138b8088ab3b5408983d707221bdc3808ed5009e01bc2f68103028e07bc36987db12d2210c5ed86f70e023b54027806f0bda0004081814703de1b4c6e691310f8a363c4b18c110fd61eec1948eb308aa3cca0f7c0010da62c7c59287c503de0f5c2928d8f12c630443f5872916361ecc55a452582260e461c4838083df000459287c5153227e43f7839d12ee2b9c42184550866387a0a3c7032171040e37f80c38e062d4c5bd85a721722c8a037ced5022601bc09f844680df3b540898c190e061bfc2ea806b00ae04f4061404f9daa044c381804f0d8a170c381804f0d863b5408987011f7a0a8c0008daf003a309c0378531183a221c1c8852503de0d4432e86810f6d013e027810280df00040a387011daa3ef44d7813d06120c4c03745d589c6170c099811b00c2135c035442b88e610aa200c50d087e10f409c827900c10d5e2009170853b0a74874422b81720d5c040822b17361e9c51c84811da604bc18545c181720c6a0a4c1491da516f663382fa8b7702e478145b3969626b45aa431d8b8a0812140cabb063a2ada05ec2810b86495c05e4281803201cc14045858b0a000403691da8b1b37ec5a245858f4616122c5cd550e2a3eb22c2c111168d0a9e15381f486bb0d7457c40df81be29ba2aec6ef073e3c122adc15d0b1d15065438a79234229f204bc09700d514ee1fb844081a72b8c1708aac806f034c01b4537a1a62cfa026c23b11362364026452b8302209422245238d2e17aa290c2cf07ea110a023c0471df62a02288ca870dba2a0a283c4790cd1109628680570849011e0238e1c85b710ec9d093a305b5140e0cb83c520f113ee167912486bf45541af852f043513c65b08001167513ae05a8f1689bf2bb45aa8d3315a902be057806a89a732dc3e444bf8c0e12fa096c12d1649134637b8e4c899f10fc222829d05b512fe304801c897b14c40af801c896f1d0c3a2801c80df01cc0374463906a118c42b44b389862c3a256c6cb0a5e1b3a24ec5090af5121e1fc8f7088d32c2c5878b0511ca2c1a207c38506fe0564207428b85163f4a22ec5d100a510961c0842502660182058c0b100d5112e6c2816488930c6c18489c903760f420c2c1350309111e129838487c31cf41f087ec88730fdc1fa801c821b11fc0864435897a2dea218ca690b462cc2188c311252110be2178a6b0842442458687b1133910be21091090f620c42214c6650cc6071c2408060856b0ad48be41cb84fa072a100c20114d626d4590442787d6007210ec21d0889108e03085e505a20a82210c7b106ed03de1a68e0d21ba03da20fd0cb07d61102208c74b0e920072205c81d123a10fa204c7c518422e94707885688072dec1108b7c880300045a043ff84da0b6a062c041018907be0cd81ee8197127c06543ed8d3e175214bc7eb052e1fba1e6c359185d0eee34f8c628773177c6d5406f80ea103a036c5cf040901ae037806d00d600721bdcb6b00022cf21b8c6e50746363a152c6e300d109ae17f82fb025609ac45f414b98d61cec28e8674818b155c35284ca80770b5c3528d6c806b1fb47288f68803b00443d48a1a802702dc0be80f8802321e401a80130022005401d801d018a329c3d885ed20721eb487a875f0e52005400980110f76313c4a887cd0f96304447688e902960a943f840c590f243ac0098015002216544af837b13e500d60098015002200d4062832306e240dc1948335129e285c48a87b501fa43ac05c928886e3004c00a801106e223e41dd80150026004401a80c521d627cc2d18ca112290dc61918013002a004401a80c5066e24544a780ff0f6a3d4201dc87900761ec41dc403b86e200ea1c5c557098900ee43c803b002a004c008838b0b6221bc5eb8fe1194d00ee43c8013002a004401d80350996155c4f983bb8f6a286a1dcc013002a004401d803517ae27cc2ab868d09950dee2e28d3486e3097469a435f80b6092c84f435b8e06421a152c3d718da092c2ff83d711f5032e0208353019e032c152803a86970d34723434580ae19a218ec5ef06332b24187c00115710b0668b8a14856f081455c425783b600040e7424d80b6179a10fcab11f922b1a107c40b155d08367048ac683b737dc5bf41cf96762d1436e8b3e836b01d416c41659ce6411c1c041499f7a11ec5cd412395762a445298ab11ba22aba088c7cb167d03de960806081db) (ReplayFast.packedGroup 6 0x14bc27343f986fe0fec1fc801c8a7701d4038861c895712ac5b445118e7e1b2a23ac69319710c961e182b182060c1a01ac32505620f7439c8034883b167c57243c98616071c4818308863b35541e48d55038e0c346aa81c70bc61c4c2bc8668863325a43eb42bf8556200a14dc58500622b0414d85c515710a6e55d87a5157e34ec18c89750f4e03bc55b4257863a2ae2106c97501dd00c63e880310d11076e7a5857a80631f44018825681971074157878e80f70d4c2dd40318f721bac3e8869b08ea0a6c65a82bf00a6155c065895d1092254460889591252254c3e2801326ee076c3758c810da61f4403d8511005a0834309803107be05146e9841b0e463e22106c0cb12a630843e280131ff24dda03dc2bf00a6004c9bb807b066a083433042bf83b6004c9bb87c50196254460884df12a6308436a90270a7607a61ef8da080f707e40ed87c501962544608895912521bac64086130c36076c00993770f8a032c4a88c1109be25744248c8f0daa32d43b1807b11023fa442b81e91142051415f461b81962544608801326ee256449487c50dd632040ed861309be1b541ef81e9036f0e8468540cb88ea0a6c65a87d10dde1a9433e861b0b4e014c2d78661041a1eea008c49f0946010406580fd01fe02ac0bb81b7115e0042106c4750536004c9bb8cb50fa20c8c194820d0d02096602082590aae204c2668459015621f407e467d80264ddc23a829b196a1f443dd8323005a0cd419486a50cc21a0480c8041017242d433e90911e0511d63e886a908ea16ac30d85b10dea014a29dcff903d10a5633982950cdd11de1ef890a87ef0cf476940138fa2004c3548474879b02b407e4155893e11c413140138fa2004c0aa87b50419004e00986c4839f209416b83f6802732d441287b90dd61b4c3e883cd0536155c00982d5039d004e0098661212216bc30d422b8dca1dbc7c58bb919bd00c63758c8103b600c464786d503d208ac2d48b5887ef155c83e43cd80261a2a0edc6eb0d55073e34d8792802732d441287d10302073c30d8013062e424489982d50b8a153c2c681db07ee1c1c1e643f78dd61ee465a86d30fa200b43578d0b0f161b0c1c482ab0881076e3e881cf0c3632d441280130b8a1634899854f21220b540c08477003a0fdc29d83cd071200b46854013830232d441287b90dd61b4c00984bf059e0fd41e686fe80271b4c65a86eb104a17b40e7861b0f721f440ed91650e1200b46278723002611b48484013904a15542ab854f0d5e02043c582d5059e018400e815f00251c263e886d3196a20940c082d7079a149c383c69d0419073e38387d1039e17ec2ca81548e0f32d441283170b560a6a37fcc490e9e155c357878a881b153c20646eb8fa21bac3d28474857f0afc20d46eb8fa21bac02987b102aa165430d86f58b8a073a377c02d0f75107e0bc88250eea155420f46eb8b361ec40aa46d58de21b8c5ac46058c06181400e46c58b36014a2a6c54d09951036407840c8c1f183c305801c8d871e2c6e087608d572d5c36e8b628d531ea4704469185aa424233fc82508223a9c33f468b8b6e198233fc411003a0b3c3c5405380a62d220f4c1e916b21bcc44141e98dca1b7441b40538dba2d32016c3230cfe1a2c01681e900a611d410687b502aa1a4476980b9077e43748488b910d4f11ec2bd469182aa165430d422b8dba1bcc51e85e516c5055659786dd1655014e0f4868b0cfe47dc0aa87a50f5208ac02941e9805a14440f486808c372c7436e8b1885372c2436e8b04805b2a340168aab03d30cb4344402d841a1a2c8fb87a908ea00b441287b5230d00b68fb83230cfe1a2c3d484750da61a4430d87b5005a033482284fb0302461a016c69d0f6a1ecc190802d00e207c40cd85c1244900b634e83211f9e41140f4829b139200b43c7855321b91a761f783f10039186e348867f0d161ed48fb87a908ea186c29a8317230d186e8fb854d0da6186c3c4869b84ba073a348cb0f010219fc34587a908ea1a4404392de8d231ea4587920d08e91a2e3488a8d0d162be2348c5110d221a2c57746918a221b74579868b86661a22029c053039d19fe33f85110cc20cdc344c4750f520832340c707154119fe1068a8d14da0cdc3d484748cc3299c36e8a628cbb209486e843f087a05fc324c2d500c1189625f88048c371a342a6878882af186c0ab80168c374c4c0ab811e8c332044661453b82f214ea30bd133189212fa30ac2d320f9184e635873b1edd1846349825c8c1b1a2412e4609874a342a303c181104a0f320b3c167083517fe44989208bdf17d461945eb9c4a2eaa10ac1a9042a2f222f3c1810686110a29bc5e70bd50f861f085368bd72b84037800113fd179e2f3898315c5179e2e48e1a89bf1cf426f45e590664dba1ccc6eb073206c468a45d587be3572298c72f09bf0f743f643e1800248d214fc2e5013e0bfa10ac7970f361e7c42541099352195432981a908c500de01b8109012d046e6f0821481671f341f04059853e0162001c001000501ae059806a821f043c0354109821201aa08ac11500d5035e06b806a815302a403540ad815a01aa055c0ab00d5030608d806a8127024c0354089811201aa00cc0190181047e00c811e802f005c08f44558dfe030c5a2439180822e7215bc7a9056d0d863f5933925050a7600d84ae8343)) (q (ReplayFast.packedGroup 6 0x63e10c8273029a0df444487cb0e520d543e9896912d6249c4218d3919b21eec3b3818f03fe0762139c7291365086632187cb0e5208644bc8f6513720a3c3e3932484331ca469c89290ece0a1c66c42138e5225644a88d39182226e43b3411d838a0cec3bd8fbe81e7298c2d18b2a817b000403881190b8a02f4079801b06d6084c10c816102ba0fec85c811d0b9e17341da91db07660e1405c826f00060c1c2c7832325aa1cbc56242138b9e000c1b5811900e2084c307811d0b9a156c7da421381e6006c08c807104260fec10c42138002476c10985c5017a45ac562872f230d084e079801b04260fac139421387d604642e690b90496096a07dc0310fa503e607d80f904260d8a079c0f306d7046485c824b000239cc1f5877500ae1b2c39183fb0b9e0e241eb8ac713ba2b22079c07306d603ca05ec119000602f42d24273823209ca05ec0bd0af6046485c815d09da482c23c804f0cb6025a05ec11907f60fac0b090b90fe215e447a825d0d0e02f4306808106c6235a05ec119217215e447a85d1205602f433c89648fe317341d981c71f7e340c2bc860d0ccd1f8640783f310091f6e37286e3046d1f3e979930a8f8f4e0449f47c39c3a2b1224ed3790172127485847098e122cb23dfc50906891ea622e82368f4f0d4411b4735a19610f2383c7350e0d021639a808484571cd411547778eee1cd479741098e6a1ddc08447a58eee1cd463f45e58e6a1ddc2f244638e6a1ddc23144098eee1cd420447a38eee1cd4778426b8e6a09aa092c7770e6a04920d9c7770e6a06ca006c73500191e6e39a8777107501263bb8735009118fe3bb863e8f2f1cd4461407f8eee01fa36ac7351d451aae39a8ec08ac71ddc2b146a78eee1cd479246958e6a1ddc71b40098eee0022268c777107111763bb883088a31ddc39a8ba486fb1ddc39a886486a31cd43bb886086931ddc39a886a856f1ddc39a885a80cb1ddc39a806485371cd441e42818e6a217202ac73500a909c639a885884af1cd442b42378e6a21520a7c7351cc5051e5428a8311ca2a22091c3d71365046e67d8d3080db0db44ba40038f52000c563806d1571000e3d48ab90f52051c55e82b700062b0c14d87a31c62095c55d87c50fa21e9c55b8ef7029e046c391880b12ee25d44938c211a622acc09186cf21721f5c125821f044620841a48f6106a20e3a091c7a9056e000c56181470536046c36387a7156e2af43918ef704ae2aec3d18e31101625dc4938d31156625d461087c50fa216fc3eb8389070a088c10f8a2b1ec20d44548411b829e1ea40a382b700062b0c14d87a31c62095c3d382810d961b2426e84e508ba018474d826f04e2092c1118123061a0e3c6e3811a8247088c718806b015a2a441c78a2b1b8e233c091414f8f52051c15b80031586114414d41478f52000c56182b71572051c2e886a6828f1ea415b8003158608dc560837d08f2051c26886950f46095c0a790b9071e261c32d827b0d56088a11bc7a904ae2aec3d38ab7056e08dc5598ef70f46246c71842578f52095a353c69508df1c642144003856e1ea43d18e310f4e2adc77b87d10ec61ab411b8ab30b322aec3d28ab90b8a000a1ffc19d0e4e19821dfcb5d1fc62dba192c6a50985081610287ee861f0a641ff43098172465c35390dc8563313c5a341bf837e2aec15891971e6d0ac615881bf13150ac61df90b9157106fe18b82b1104a0c3c55c82170b8e437419287b111c20d3c1838309038e06fc05589db08de127c27f845e85630d3c18b82b11586140c10b43178e56465a158c76305620d3c1928181004e0c5c86e85c715710c5e3cb8103099e10fc86c8161143617f436a42b18302009c1a78639062e154486e82b08a4320440c08521062d1e5e2228279099d140e2ab91330dd61812192c181004e0d3c40e850306491e0e46a86388eef1ddc4e8477b8e1636c23bbceb913d23a7c50087770b3627b23bbce9f140217144f044db84a6092c08a810b09b601823bac07100e60fe4207477182ea41d40de475f85ae0d64841475d8d3e423a3acc10f00c11d5e0c083410d3e01046db86850b760652142c33b05091d56286891313b9004e3e2882505ae254c4a88c2118221fb41eb8c750cba10f40bc8389096e363c009874f8d32312a0e0d025038242423a5c5d701ed1d1616881df25c51cd677e8a4314321ed45148595144a166c51685c514610f0e1e191aa8e5f00c4686472b8bae4372393c4ff0d9d1c962fa8b26857b26e415e472182f218d425b91de8e3f0d3c29541d7a172075a320c0c30c811c7616880608e373a5c592471780ae3702388c8250bcd1c362ca8b268a43148425f47098c762caa383ca0113762e9a37fc7af15711bd62cf8b268ddf113476146eb859e20940c0852b0886015c87c46d580be016c2f446c5867a02fa0a7d0b90ba2053a355c0c107091aa6000868b8d163b9a22ec7a508b91a6e71889568d171ee40008ac90d162c942e289568d1700045d840c9973615ec501804300d6018424f80c88c8319046314681873a342a320c68704b90b9e32082e711510ea6373872a810b217442c88c110a202141d4467d815a15ea330c01b09cd08ae371822a8c3b09ec09d806083ab075439e83dd1fb5186e6958b2e8b77154423e84cc8b0b02e41e441598cd211e4035401782b2005a273c6cb0d9e) (ReplayFast.packedGroup 6 0x1b4c02987b90292279c005859b0e3236b45a4915d1699005e3b180530f7205244f3800b0b36269c4f580e3172612c45c18b81002e03d48c3812b180a04cc38c8dad1692029c5a641338ba22ce2095c7b91702005c07a91870da605244f38053065a1e6468640f58bc61c3a00bc7b90292279c029832d0016166c4f58b811726005c3cc879d0e6e44bc5a481af0256178c07a867d0f7611847f3412b80a61ee40a489e70016166c5a481af0ec60cb44d389eb01c62e4c25891870243342c68687bb074a0e8c1ce86f112b20a0412b8845114e213c66440f58bc235542e790c9024203d200bc76300a61ee40a489e70016166c4d389eb01c62e4c2588b831702005c5a68209230e3014053912f1691029e31e83cb122e248445488b50ad2029a00bc7b90016166c5c0820900a61ee40a489e70016166c4f58b8317022e4c8c38017025609245a4412b81121d8c19689a701c612c442080a7835e0cb417f82fb02560e8c1ce80a710da21cc31f88a510a60a6c00f86f11482223432a4017865a44bc5a481af10820bec4eb838915aa111c6b78fc1026616fc00b403d865a00f20c3c359063d014e005859b00a62a02042c72318b9014e3dc800b0b3627ac02983471575014e3dc800b0b362e040c481c917261ee45c089eb030e002c2cd82d100a602141848041051601d40ef8090810b0b4402084751575014e0e487b913d62e4c02086a500a6021401c40538016166c0e48b930f7227ac3528685008209ac13e826f03461d7c0e88b81030e32ec8c3824d00a611c42bc83911575014e5a58b490082098c81d848d095e316c4928c4d17da2ed402941c98f7227ac5c980411702061c78185790392017c04c800b0b362bb4103826b1c9e0c263088b3884d71a941698230840f1ee40a489e70016166c5c081a3040e461c104c5cf1671081e1948c05073a292c66041c98f72002c2cd8b81031342e459c4187816e04e46db41498016166c3dc89eb17022e4c0a48a8100f701041a9802700f505263dc8b8113d62e4c0fc81890f7227ac5c08b9b0016166c3dc89eb172606fc0fc8b97170202e4230847f08f611c45a48149230e3afc2e78d55061a0cfc13781a312e218f42738b4c82932d240fc8c050f76346c6858d0d12a62d3c1c486d300a6313418681a309e630242888b4a8017002c55b411f80820d4c03dc4eb00f5024e14088a6810b12942a6403d835e2402005c7b9170227ac0718b930962061c0c489e7001609243b18a7d007a173c593403d965606bc196899f166a1eec4a98959189a30846288845007a1ecc59687091e563024680879905c60b946ce846319dd00f61ce889e80172cc40c38a7d01262ba419987b917262e044f5818913ce1eec4a98c511842002c4cf81c90af6280c0428b2b007a05242e78d55139602b408f86690346261c13d8ba3070a2b420e4cb31030e29f40498ae906661ee45c98b8113d606244f387bb12a63144626846108fe11c48a48b2b0752271c7428b3515a21b4c202835f1aa90626641858501723b4c18d89c90af604fc0dd847b00c1024e3dc8b8113d62e4c049830913cd024e0c48b2b0f72002c5988187170229f419687bb12a6313461f8b2f18a206bc1768413133e024c2308c090cae1964596879d0dd21b9c3d5838f04d5024e176857b1406026417f83030f321d6c1c48d1b07ce43ec6b78b350b9e047c04941898f7227ac1a1800b1662061c53e8b81172611fc2c2857b1406279c04c832d0f76254c6108c51007a05242e78d55139602b408f866912ce068c3ad82fe8293308423f8b351a562cbc320824d0cd20ffc0e4403d8e263b5430d8b348017061c53e87b9170227ac5c980cd00160d0c0ba83f101fe326c190803d13ce074419687bb12b221141048207055e068c0d7843b165611fc1a2400b830e29f43dc8b8113d62e4c5748333001611fc2bd8a03013202e44f38d1d12a630846288149166a223c23341498172355438989cb0cd2068c5d18ad107f60622005cae90f7227ac0668b31030e29f45c0899f17262cac042839913ce320c0a48c9b1da615ec09a844900ae1f7c0054399a00a254c6288c4d075230fc4e38b35165e2b441fd8da91aa902168028959108a254c6288c4d06661ee44f580e3172612c45c080990172279c1d481af138e0e6417f83030f3a0e6c04286e91e350e461a380fd1e061d1443e4187830e2c9a0f1c041068e077c00e81e30a8e018423d82c58a0a13320c3c7b913d62e4c02083471702174430882c503be061c00e8305819a0e420efc041068e0c14030903b08e2151c0ef887d0799151e1168275045d0c1623d854709990b160f1822f058a1a8c03041878f722e4c3088b8113d6174402083470c1a007418281868c1b2e4c3dc89eb068e01040008b371702174405e80cd02ea03f4574807b0b9e02644f3875b166a0ca407045a5868e36da12cc6a504b10ff6672858d07fa27dc312455b80be0b54125866124790ff63e88ce513fe0ff455c455986fa22240ec451982c241a2126c05f049913b683a809686e743649cf430b81720d4c0e2830a836b1f2424d81b50ab10dae02d80f104ea2f9a1b1c0b9067a0f22143c6990676391a076c0ed235909ce0ef89cc843302ec1b98060831f063c32187cb0e5230d43f5897712ea249c496866f0a3225b20c7c7cb1912339c0c78931186d))))) (q (q (q (ReplayFast.packedGroup 6 0x313c4a985ed14562b4c20f86388217004c54e817504062d041a08b450752108c0858b3f0dee0ff44a98a2b08162b4a085c341168a042c1fe42078aae1a5c3c4410b880a042c59e817504062d041d48423040e29fc1a08b45063620940098a9d0826254c4ac8951145624a46088ad302922d1c4028625189218bc5c741498b52190c3098f8b0ede05343d2410b82ea080c5a083a90846081c53f8341168a20940098a9d00062d0c341867f0f121e2c2aa82d500c23b5c569810b02923a32211c20316820d045a2831b018e004c54e8341168a05d41fe895314562b4c1d4840508170dfc6b7840b0d9110161018b4106822d141fe895318420c6c7a643a98712080c5a08341168a0c6c1c880031a162d0a1a0c17504062d042c3882504c60d04387877f1b210d06412859d0f0a305a101c20307522d140098a9d00062d0c13ac32d065e09d2101c203167e0ea45a280031686004c54e834114fe1eec4a98973189a30fc59d434186820ea45a281750bba0f32101c3a904062d121a0c34115710ea61d48405168d0ea61d4817500262a74408862507fa27dc4a98a2b15a510161d487d102ea004c66283fd12a60a9c6108ad31c26101436986c90d961f5c1c4840b8702094412584db003a136422d8758880b30843e88cc50fa50c261848a5e87fb0e4423143cd903a2474205843d02fe1c72135cb010f6a1bd20bac0031686004c54e826b02ea0cb41978b4504eb29fc52f881d0bb2177c0cb85dd078a108a135c26b168a004c23182a715a60f9c55c426b84ea09ac1318b4084d70f345a383d70b0e000c5a18c41103a09aa13ac3cd168e0f5c13a869d15710fce1f4842684eb20740018b430a9e15245a0891d04e90f361f98ab887732cf41ccc7b3157109d63dd895104d730447b283b9167d004e00982b8818f000c5a183910e5d004e0638b41104a0e6418d839100062d0c55c826b0f76254c4a88c21182209d416b801323be1e441e6868f07fa14f459e83d702fe3e2c6d68b3e84eb0e6413a8ab887fb0b5c1a6843c80270d3400943cd871243743ea85550da6477a1e1c6f104ad031e0638ab88753000c5a183910f76254c6108404818f11d41cc87d106be33945a3800316860e444d187bb11ca3054394895312a22cec6278c211822053455c80c715a612943da8724818f0e641d68c1d1f960adc063839b817e43ea1cccb4507360f0c1cc85d916290e6e5a28973103a080c5fc827d196509d606383fd1629031e06383cc830b0ce434e843b030a054403883210f6603f2063c3391c1a0e440018b4307361cac7698fcb060e297c02185d7239e03b4030806b03962cec13a83a9160211c468d8b4104d6477c1c580c70cb90ea600189a487231f440018b43064605d41c883a9162a12a457584af14fe0cdc24e8a5e895f05d41c883a9162a12a43a58aea8953000c5a18333066a29fc0e08a5e894b27641a886d487fb000c5a185950b5616bc5938b01081a297a009c72300250ea60018b431cce1c321c8c3cd1571079e31d86130bc905d60018b43153a0ca4196832f14fe297c1c881e715722bac1d4801702ea077c5a081e30d261a7c59e8b3b060b23943d78b4683c7005c0ba81e283bf1a940ef417582ea0c121d4c3a91671079e0018b4315721ed459388cd00062d0c1948aeb15720c8c1968a7f065e297c1c881e714562b4c1f387b3167a181c5a08c21189a0e6c3ab83fd16761b9c17cc65505f21f520f3c7b5073606044ba81e7094a14ec40884a883cf1ed4593818100062d0c0f38b3d0b3e2c043ab8513002e175c59d8b4100c223941688619168d079e3da8b2700062d0c0f388cd00821a4c00b85d70a8e0182252c5ed097e2d1c3f587ef07ae181c5a0872908eb1ecc59e439195721ed41c88b1488cf0b5c2954463800638ca224d091162910363da81be880b34ac59f43ff8f5a2d1a1fec63b0eba2cea1e6c00316860f2e3da800a8753000c7328b4286370c6c4ff43a38d2e19aa1cdc7d10f5e33921ccc003168616ac2d78b01037e297a1c8c0030e1a2d0a1afc0010dfd0d164b98b44867f0fbc220431f8e7e1e3209bc63b18b60a542ac409d813a04da18dc7d119ca37ec406874107f90c260018b4305f716bc58a42b98dfe2d1a15bc181067a0eb41f3843f104a0b6a153c95314562a72150c00316cd0a4603288a68517155c62484bf212218e416a8179081a00720efc1df03fa0072135c3390aaa153c34e865c80ef16ac03b426389de065a126c2d70541082621d877d087d081e412869905ae28247e341f5950a1dbc54341f383863bb2099c1330d99072615c855c82ef05dc06680fe831300742a786032265061e00c851482e307cc0fa82a70552384a0a4c9870705045608a8380824304840b8413389c60072095c63f0cad048615b887e807f00fc02a88f681fb066c0f840f58e160a42056c89708a1029e04f80a50f51014e056851501f9005e05b818680171ee45c0800b0b3608243dc8b811726002c2cd80a71692005c5a780530292279c19691870f76254c6108d2b169a190459c40a78016166c00b8b4f00a61ee40a489e7065a029c8c38c051a35029e005859b0f7208245c040178016166c3dc8b810412014c3dc814913ce002c2cd8b93170227ac00b912f169206bc3b1832d134e038c2589187180a048200bc7b91702005c5c984711406) (q (ReplayFast.packedGroup 6 0x2f41518381070a111c1258bd9217214940b0815d0b86069c04b40bd800202f43e2868a817b000406b806f017a0ed406040d7800201bc1d780c0817b02f4000806f158e121c07c80d7012e04ec0b2862706f20fec09940d78006000403780bd01f22dec43e80d714da168c59a40f997ca4dec2718934817b000c000806f0f3204a426e84e30d8e1b041c3838523ca0fcc15f83891f7a007405e815307f645ac09f816f05be03e404b80990ef200044d88ee681f30004037901b270e03e40e9c7c50d5103e60018b7b164616bc07c8a6c8253170c001800100de04a439185ed17b20a2c1c3838104a20e24307800b0805056e19a8a6e8253092c1c2827f0d9d030e000806f09ca30640608015802a074a060c00316f62f6485c9226802b14d4125915504fe0e0c0ad82ab0029013e000806f022616fc06180c1009e04a46ff89de8253000403780c3018216fc08c8129002a0aac1d3850d00ae265a094c003000201bc06180c1009e2dec08c84b716ee1c8c5af85bf02261e543a8853316d209744e284610a1201848aa827904fa1b4c3298917178231345f98959127e19c43dd876703a20c8c0ff82291519030e00185bf000201bc08c811316fe1e541298be50d9e1c8c25b86d30a1a015c0618b7700c2265c5af827d270e2f7c0e88c55025214a45b4825d18b224944938c4d1282194c3b28461096a12ca027c1190226139402789bd074e018426b801c83bf000c95e413980821a941a380010aae12fc0bb8639099a04e428481df0bd1031e5cd8509018e40943ee8fbd214108765158542833b173c00240e7833a039a081c21d020502b6056823a84370d7c77341fb8ee619da0f9c5d10009076e2e2800482eb0304002416f827e0f520b3c16907be1062011c02100460c0a0abc22315bd04467db86cf0d96103c29783f882171bdc365912f0d923c7488e40c78172490a02ec2e509a1015633886750c8a1262028c2930f4900ae29f8ecc800b000c5a1800507962ae2009c7b100150016733800316861c3400240078cea191c2ac400580062d0c55c826b15720e6458a8005000e2cf45a08b3b060a0142003c399167a000c5a1800516822c5400386d308921c543818b45167e063c15c4007a12211fc0098aeb00062d0c0038a7f066619a40098aeb00062d0c0d181c7153a176477c8d1d168a02644a9839d2015001e34f81f2800b0e6459e8b15000a2cec34b847f0db22cfc3218557098612342ec8b450722000c5a187bb12b224a43378cdf0e462d1c406802b040e09e48484005962a17645a2831b0722000c5a18d0b0026000c58a85d9168a0c6c5a18399167a18ec02e83910f76254c62684b115d6268c1c4838d07420e7c1ce8ad3153a343436986f1046e015446f80c70cae11ac002800710be1bba063c3f714be000c5a185d9168a004c1c887bb12ba21244a88c1112b224a44a9863b06362bac4d181a325f60c3453f80430176031c1c587af091a2d1c33982950c2607ec20483df02cd031e238847b043501760018b4307221eec4a98c210c9e03ea015c5570d2e1e42009c2b90026042c015816f168a2d0406386e716761b5c59f8175198a0e44153811103b61bb402e90cb07720e440158b4100062d0c0858723182a313c6858ab90056000c5a18013153a0e443dd8959125205340c0810b0e46268c1a187b505b61e5c59387570526390433a405d822205bc5a28cc5018e076c0c08013021600ac5a083910dae2cfc0ba82a700ba0ac413a895318421f5c1c48ab9068643ec16d8d8502ae438a158c05f2121086e44284e683b7004c085802b16820e4436b8b3f02ea0a9c52f810b00260ac41849091049645541c1852f0436076a158c0031686432c2eb82fa854f000c5a183d707e630543a88b3c84eb05bc1fe8b4482eb0e440018b4315a60a9c3dd416f903a04440cb83c50fc504460018b4300262a7436980c7168a044413a846282231b4c0638b4500562d04085872300262a74209895312b225440b78c4d1a7230440bf87050e262cfc0888b3b187e339c7b28ce30ece3fb40a6828905220af20b7c6d3018e2d144a88c11103a00ac5a085df032e1c140b78b3f07ae3d92063c7c50722031a015c02b056205d45a242b18bbe1c3a145c2ab02c214d400e417586360e4401586d3018f000c6868b428057031c5a2802b1602073c2ab882500262a740ba8953184228ac56982b106120a2c8488b4705aa0ebc03487930d2e156c01842b1818e2d1418d80031686004c54e802b1602073c53f832d0aae042c39185130c2e17b4158417580062d0c0098a9d00562c040e78e3514fd031e0018b4300562c04412810b0bb2065c58a83c505aa16bc2ca8a5f164e06042898175088100ae0018b430056031c5a285d91475031e0018b431676042c391861f07220c6c1a08b470f76313c4ac8951125230441a28b3d0e7e031a1a2cdd3029a18ec69890130c261e6a1a0c10b0e8e1d0459e8341167d00ae015834487530b5c3a7417585561812015c02b167e2094085872300062d0c0098a9d07220c6c1a08b3d0e8e1a0c33f8b4702f205d21a0c39100062d0c3dd864306360e44085872300062d0c30f895912a224a46088c7d236e19bc593849107fe313c6a18203829a0a4c3cd402b904a042c39180031686004c54e802b0e8212dc5a28b4719ca05e41c881758f76) (ReplayFast.packedGroup 6 0x2942bb859308c20e8c0e9408f83ae1f947ff815706ea39cc08c801d04860b241fc838907061c8c00181ed0559021e043859d02c9021e13584ef011e09ac412823b0da61a24043812f0d0619fc34e8179059a1102043c689011e09ac412823b0da604fc0e981630f5e021c16687930d8618d419f42cd85aa081a043c699010d098e2cb8152840f13ac282806082c7164c0d3413f8d1209ac41286d30aae1a5c1038793059e04fc1af8760827f1b4c282816281eb132c2998fd2810f15b4043408f84761ed404740cd839e011416686c2810f02040438200811f1b4c13583ef019a01cc07a823b0a7a3b9c0d3813f025e0a840018163011e161c3444163904a370416a84eb00c1023e2b0869703a631ec49284eb219643740ab808f02c104be135854f104a1b4c3a482630f121a0c34440f584ba0e4432185fb0541033612e86d3019a0e4432182a1027e1a0c74680f5025d0336066826b02ca1cac0b285fd02ae1b4c13581a706be3b9c0b085d921221a240b1827b1d1917f613585358bae432a0b1c003054209ac34481d7049e28ac0e9892518f5033613580cd02c213ac86e40cd84d603340ab813189d6432a066c2ed034e08ec34e83ef04d620941b485870b2e054c0c083430bce13ec16a801d07a60334098816287df09ac11d83ef0d12161c41281970c5a18a413182d50a6a1a7422043ef84d617f434b86010a2209ac11d83ef059e1c44188460184d6149428f801c8bfb1b4c13588250bfa149400e82cf0c521e4a2fec54f0a6a1e221d4c825075117ee341867e8a0313ac2828649104a37043c983f3182d13f627e85008bd309ac277868884db09b4164840e8bcb155c69645e38b26074a2efd0dd0aaa44ca2eec4ef04d51726135855d09de075a2e2c27b212116760ed826b843616742e4826a81e30b4c07845c3834e0e9c71f45bf82260182135c23b04ba09ac2ce81650542190c3e585c512ee170c3b7459d8b3a03e4431825d0da606740eb855d03de000c89781d30b7e174606081a68b7f243c150428f8702001486540ad851e02b223cc4790cc5162e3d882a0863b21a43b7426f80923e2a135c35f047609ac3da82fa84d716fc0b2826f0b3a03e4369912f0aba09ac0eb858b07760c7418445cb89024acc32f81c7036909be11d80a70b96167407c86d3033a00142e8826f047517460ab823b21660b840b045cb8476167407c85cb056a173e19c85cd9c1a001407645cb8b3a03e415a816105c2055c369826f87ce00140f990cb145e01841bf826f048e141c0ba45c98f620cc22cec5bf0b39171e19581528b8b1ed41b345bf8b7e08ea2e1c7b5074d16fe3da856d066116a62c881a68b3b193c344819d02c9046e12e82a10006046c077416b8f6a069a0b4c16b02d21e9a2c6c31106c64a122aec25d0dae08a22adc6430e66302a127c5db049d153634f866a8a93198c334869f130d150e06a860707710fd61dc881107ea0b2c29fc3231e46035229ec74d0fc101f6176832f00fa28ac536453b972a08ea27bc76709ee1daa161c3bf080a3d0c2be81db08c50af615e82c285b70f9c16d418f8dae063a295c05b137900162e680048a5316fc00241138226001208cc1190009149630080048a3f17f400245118bf60012282c5cb000913be2e4800489d7171c00244e389c60012273c60b00091396272800489bb137400244db8fa200046ce44d98fa200043eb44d78fa2000468d44b58fa2000466044b38a0a1d52008c353002104265f8810885b70d0c16d43e187c24ca2257c27f1f49129e253823a814f1ed419840958d320252010c021014d047634b811c84b30cf412c40d18d3e034201cc6930071009601287a28767017c1d944a9a44e075a200c057080110ae343842a893b1a7c34242c780be0b1a03dc07b066112468d381d681e703cc07c4487928e0a8223dc21704750a36381828c88eb24bc114446ba30e075a231cf1904e9116e4c2815680fb01f40ab4449992e0a2a21acda304b910be4868156885b488412e4427a6c60a82211d10302ad108697f8ee6883f381c14a4047808e0a52205c59505151026239851e801300247e8440580161ed41df44038c1e00120fec5c3000904e635281fd101a04e21ffc59515310ff63e687ee878b1e343c482cf03fd000e0018f06877f000c8b543b980061f0a1d3c0030f9d0e7e00187068733000c1df439180063d1a008c00300210e2e00184348707000c201431180060c421bcc00308410806001820086ef000c21742b580060ad2105c00304150dd6001837486cf000c4ea434580061da21a0c00324510c6e0018376861b000c7d7430980064a02182c00324a90bee00191c085bf000c51142bf8006279a15cc0031bb90ac600189ea854f000c1b3429580062a2a145c003137509d60018af684d7000c416425d80062dba11dc003158908a60018b748447000c41341ff800620aa0ebc00316f5074e0018b0c834f000c599416580062c820b0c0031551054e0018a6a8267000c3db412980061ac207cc00316b9035e00186ae81870cc4060c0031cc102f64cb8004812f07a414b835080f7000c4f5807b238101be352842c809f000c86a8ac4802b000c5bd8b6f16ba1da49b94001802a163400091da802b001400a81d3009d0056000806f012e306406187c51dce075c60c84e50029025e001800100de))) (q (ReplayFast.packedGroup 6 0x2994527863b1066404c4c090db1116295c0ec8cd500750ca60ce83aa853f3c7c4df412b800206bc71a8953189a3084628821517d63674707829f046e009409542f9a1b62bba176c7b10f6611ea16ec7b3002d0b2e08c82c59ce6081a000c19d000106e60dc82b4857b0af455242c382f20fc422141b9837e365a038c07103710af61978a66855b296c1978a98808f2ea402342a9806a3de412e429d8bfe1952148c40b133d06760ce84ef018613bc0ce827d84de09ee2d380a7156909be0538aba84d7314436888bc8117431423183330115099e11389c080a3053402842658836099420c403f89ee00fa0c8c19103b1096e3da8016807f00fc3b542438c3e1e6c3bb8e890a6d08c63da928480bb0b8c02e4085891a02120dec1bd023212da117c2c3066a2372113c3290585086e20e8ae880f7002c03d853b04e908460018d310541082634885e683ef074c0f2c59302c90786275820721ba0b5437e8721088906f6089817b1c0205d20bdc4e50d910356352849d049201840bd80d4827b36dc09e81bc83bb076c0b241bd808241340de41b9849645541f9852904b5066e16883af049627920cbc181032a0fcc10383af100d0656271852b040d061e03185f882bf226426d415d8b32074a0aac6c903061374030413b80821a94800827d046101360d4804c821b313461082f882071c640bd83b10411035602081bd01aa040400e810d02760b7206ac0cf037903463d882fa815304f46db40718a5614bc1ad4017802e2acc11d91dd0476005c55985ab00a7076c55a40198be617c43f387e90ed6099c4dc82910579005e11d80d50032005c0098abe802f005c11d805301aa006455d835f07720efc0388abd0d3e423c79b40718cda2aec11d864f11c224742d385e11569005e11d80d500322aec79b823b01aa02a43d88053077e005c0bd835f00e20674470407181aa0ee402083bf093a1a7c06882c500c1005e11d80d50032002c029835f00e2040c4708017047603541dc8041077e0c8c0de8101033a043680d81868207005c11d80d5077201041df83230d3e034416e80a9037a40ec88640a98476035400c800a80e308ec06a80190025005e11d80d500322aec1dc83bf002e3cda029c3bf077208ec06a832300321a943af804105ae08c40cd805280731d7c35282d7055202443a4803880a72aec020823b0016169c55a815500a500661dc804104760efc19181810436006408081030aa20f340388ac9102214fc21f82d10276432c1e94071847600642a5821b02060ee402083bf1942060419187e500e202a43d880cf157e0074165815c81531f94038823b04360ee41df8323020600642a883cd008206040808ca101520434470869f081208b40dc867a821b01040c081010d26151c0ca40a98772010419183bf03022adc11d80190aa2040425d854700c202dc108407187720efc191823b0436040c00c8551079a152c0208ca1030201c400e80cf0152089c14e81f681530ee402083bf194208ec00c854b0646060410d81030aa20f34038801d019e02a434981e109921dc4238847a81530ee402083bf194208ec00c854b0646060410d81030aa20f34038801d019e07dc470810d08f501c6020807103ca07747eb88e102be145200cc0d50436040c1dc8041077e32840c08323032e2b24054801900e20b2c0f281dd1fae110c55f8515103a1ab40afc49f081100660208ca1030200640af86051fad006602081810202006431c813d103a089c0fb88e1021a406a113c18100821ec40f084a10ee23f5a054c04101522afc3498547040d065e06a83bf07ea12fc81640a980820604080815d05a2065c356869f0b76132c11684cd00c206e422c80a882bb08bc221869f103a1ab2081c323077201041df8181020232840ae8fd70f622afc121801907720efc19185510a96007421c82cb1592315411782270d3e1874356881d0205006602084cb098a04f42bc869f0032157a121c3b900820c8c1df8181194205747eb87b1157e127c25185890a2a007462a8439059624dc564822f037212ec356881d0c71086e06a83b9077e150c28980c50a321d7a0b1c2ed065a011a097c1a7065e297204ccdc503b100d601a85c8811f4e5c0e9403584d613bc11d87b304d6097411d8087011e0d7c34482a11dce000c0b18637006a074c145825d010e09d4047850f06be3b9c0eb86e50dc60a840978927000608ec3da8c7d034d00d612e82a106be3b9c00181d70dc61b94043868904d6023c2a7850f04ea08ec30f828b049e1a5c0b2838b025e23f42758207013205841a2838313ba0f5c1ef844b006a0f743cd85a504c500d63e5850f00ea09d414586d3052a00d4433879b06a21e342b087db0a6602947fb84c28133071c3da86672566069c23080990ac215da0f6c33d089d058e32181d70dc61b94773854f0a1e01d413a828b0da60e2c09789270f6a069c63d81d30d2e370434b82070c2a219c1eb89dd09f20d1209fc3dd0f3504be4b4897704dd023e10d859d018217a42ee81d7034e05940438275047609ac12e84eb040e023c794898f112205841c48157038e0dd495983070d8a39ca047c23b010e09d412e81d7011e17d42fb87e50ac225a44b188fd025e055c1c586b50006089434184f902c104be2b0828b0da60dd47398119003a0a0c121835107f21f6c13d8fbd02c2) (q (ReplayFast.packedGroup 6 0x4ec1328279001a1a6c00087bb12a628ac31d8c4d184209a40a88c6f12a230444ac892918a204ec00a856d1066184c80981af09b6028c1388281053608dc2f988711112238c44d876f047e002c2be80e5007a15ac0ec8d4f08a616c424c403d8f3e00f40cc808c81cb000400a813b0f7605444a98c4d18de18ec61082691066254460889591252184c80981af09b6028c2f987ef001615f41eb827111c6222445e805d03ea07e40c88d4f091e03948278031051e09520fac001002a1fbc1eb825503ea0a3e14f828e83eb00c478d81f484ab1ed48a541af9e76002a0ccc1af0332302412a844d08b90a762f681fc801b000409d827902a21eec4a98c4d18de30841328413057e00346cf8a9301f61f5c1c48299853e0e0415183f3080609fe27181fc801b2a7c556863b0f76254c6268c2104d2254460889591252028c7ab800110660034685427982a204ec7a7800a84cb04ec116c33d001505161168aac812700043dd895118222564494812d12a620cc31d8c4d184209a44ae884904d605141ef888101260992135c001036f06dc051426980021bcc3ea82690ca900ee2ab803b19d20c92116c4b515f5036641284b70f121e2c2a780d8840b144c10490910d3a1bf416a852681eb1a342ab80f5212209fc13c8791082205e43c141f180023ff20f3c7891e3a1b220efd0db15d905ce36581730f160a6416c4059833a3a52012c73f0d961a342ab80250f1a016483841bd8f76254c0d1cc21027105b60ce80011a1a2d7a0a8c7b1001604ee0ed8014827300043e94115822a007207ac8250d1a155c784909081b30b3c00e40258aae1a343c44015833a005401280d906be0d02070c00108ed036601281ee80ab38f402a4025833a005401280d906be08d206cc0251632005458f82dd033a135c59140998c8e0262012c35f002a009406c40638002018c4dc803e81b306742ca80670f6a2382051c00103cd009616e80250b2a1ec459540258f62067400a81df09ae20a200ac025002a030a023c19d2445009613e8015808e059400a8017004a074c042c59302d500960ce8001002a005c02380f905da0a8431d816502c2075c012808504ea0b7c193829502a61ed409c836721b63b9a042c025002a0c8c023816502c203e41768085052a0cac051852102a5021600a8085002d028e0008ee7104a0c8c150863b035e0cac0a985130302140c2f681a706ce15844bb88a9122e22b432b857506020e2410240258aae005400b8323008e0bb40b0802504ea0b7c193829502a61a943da804101ea18c41034025808e058400a801702ca0bb4012808581b20ab2012c19d00020b840ab83e7104a0bbc17982f10f3e155c19180f9054218ec0eb82950656054c28981810dd6100421f82f72196118427f80251f8200d466d8398804b07c45cf84bd08be21f200ac35f008e059400a801f83a6164c2e84015833a000400f8557008e3b9c17680f9054218ec0b2816103ae0054230856f0aea22f4454892512c622b479482ff04ea06bc14a803b010a0c9200ac19d0002007c2ab82ed008e03e4150863b02ca05840eb802501460a543528041018a0364266848d068a0f3c22c801504d61224492850b26ea19ba06cc13b039d028e000863b035e302445d89170ae222a2012c19d003e011c77382ed01f20a840b2816103ae0c6c0a980a311760a5401280e104e900962ab8825039e00ec3698723146e123428883250b1e18e42af81510f6a036200fc2ed008e03e40ce800102c20b94171855709623b9c150863b02ca075c145861f03461184232845d109a241401282f501c6007c2dc857d037a09d42f582950d4a05b20dec23b05c2055c41283e70c0e179c14a82af035e0a72012c19d05c60b94145816508ca1174426805d114615d411d84b103ae1d8c36986f30ca200941d28303116622c442289691e5209d40e782951482007c07182ac834705843cf82a10c7605940de81a30ca6211c48f41a3833a05840b282a10c7606f411d879f03ae1b4c17a82f704ea0d140d18c850cad068e0ce8ee7054218ec0eb81a3035e0a543528041018a0d1c116848d03a219cc49390da85ef073c14a8577035e23fa17ac23b055b1ed418d41bd800206740eb82f705ea33e418c416d82da01ba09dc2d706b204ea052c001074a02940d5412d80021cf435b4047808e1b6c0238a99055a2c64096819d00022ad459187bb12a628ac567836d163a30847948d0d1a162b9c3698389037a43ea156ca9906660ab210ac0010c11011e1af8047042a0f1a14fc1131b5a06f210ac04716c20a7c0ce8b5f0b2a2cac2d78a6306661eec42185110a260be2023c047250a16ac7a9412b833a4d4a023c29f008e0ca419e90a700020ccc17687bb12a625644a88c4d184208544948c1118de2fac6ce812b067e20cc8098281111607646a7848d018a24ca19fc557150a1a9402080c5099a127c2af433d833a39b2194c29f008e0ccc1768329045d0cce11381630a2603143af85190c0d0ca685485570f76254c4218c4d18de04ac86d859508c629f4412818100760904037422f833a077a023c29f05da0c6c023801706520ccc9c64047a71a15f4194800106660c8c1178047104a073c01d86df0da61c8c31d810d12ea374c1eb8400866700043dd895312b225444218c4d184208544948c1118de2fac6ce812b0b5e) (ReplayFast.packedGroup 6 0x3b9c43182a1010e0e3c0ab808f04ea07fc11d87b5034e0254085874306ea025a047c055009a0584043838f02ae0a844318ee70182069c04d825d000603bc32189770162023a04dc6f7225e0572043c2a110c63b9c0eb808704ea07fc06081a7006f00dc04ac25d006a043407740378dee0eec01b8132810f0a844318ee70516075c04a83690182069c1d3810f04ba021c00180ef0c8625d46108371026e225404d410f821e04ca09bc4db054a05a204ac86302ae075c51589750542025418e825c812b1a6404a86d880ab015409b829783560a3e5568afb046f0e741d74137801604dc02a8237153e06bc5768a81200a210c0ef4237809a09243da87c083d32a9486d8af283870f5c04b405580aa002a0afcb4b169a052454040b182661a5c0af4055809a01545aa82490ac9015609b838f08260134058805503862d2c5a68a8103cf1eec4ac8951125230440a441c3809a104c058805504921eec4a88c1112b224a421a85b1083e052458340b195b229d43dd895912a224a4608814915b61bdc8978422806f1a6437b86d90cca079c69f84790902070c25b8061016200da0cfc1f300c104de0268137012b120404a419d83e61c6204ac1f3012904de09b804c82cf07cc0b3416986e208da0b3c00500c1057e63185230e32044c51741378d32280c37c410f8d321bdc36c8d3f08f2120404a810f145d01467c5876f00a23362072c96301c904366438e5c80f30f9c0c085d7068601e2026c01503b60d7c015c00d0056013204bc005053e3ed2046c72304fd00ae01581ff001a075c1a282751dce218c0b080f9051604341d381a7011a07bc150408d8c76025c4bb897512fa249c6108849092e02340b3845107ba1cf47ba8d52812f18ec1ef81e9052e025c1be83c71cba0b044b481a9124e04dc24a86ab00ba15a417b410d801a0302065c14512e9025e37886f30da607a41ef819f0502025c0b484510e4608dc046815f12de14e442480ca811b0b94370806d89b6095a015c00d005601360f783328057003402681a7074e3b9c43180f9002a07bc0eb856d054200ac046810d04ba01b4077410d80d2258c608825507ae0a3a046c035007a08ea015c16103ae055c01586dd01190136006804d0f620cca026c00d002a03e4026858a80030004086407d833a01f21e2c19d0789025e00080968803067424843f9800217ba0a4c0010291084e000821281f7000407d42e780020b9a1fac001182900b60ce802c87e300043bb43ef8002184a1efc001204d075600081d487ab067485041e9800207a21e9c00109bd0f460ce84aa879f00042ea43cd800214c21b0c00106c10f1e00085ea81bf067406f435d833a0d721c5c19d07150e0e0ce838287870674234414b8002052a1d7c0011a150a5e0008296843f067410f4067833a019a1d5c19d08d5003e0ce800e874b0004741435580020d52130c00104c10e8e0ce88e0846b067411a4399833a1e1a1b3c00106cd0e4600088d286db00046664105833a04121adc19d0f010d060ce9178867f06742544333833a0d02194c19d23ed0c960008c4e863306743de4303833a3aea180c19d24f50bfe0ce90b085f3000439642f780023b9217ac0011ff10bce00089b885e3000431142ed80022682175c0011f210b960008bea85b3000461d42bf80021e82151c0011bf10a6e0008516850300043f5427f80021fb213cc19d16e1099600087f284ab00043f74223833a088a0ffc19d03fd08fe0ce8ac683af06740eb423d833a2be2105c19d155507d60ce8a6c83b3067459141b7833a2dda0d8c19d16d106be0ce8b52835706745bf4199833a2c3a0c8c19d1669063600086be82df06741ea412d833a0f42093c0010d79042600086ba81cb00043ec40a1833a2a32032c19d15c101360ce80011dce218c0b081d70cda18ec032803504ba000c35c808d142625a44b589631a96249c4988c111bde19545f18355025a01343f5409b80021dbc8b389751cb24e02046c0010c760b84515839317fe24944ba82c10c2633640968f5703521562032cee710c615b4359802b00ab0a3c14f83f309ce09fa015c19d000218ec0b081d70516055c1708a2b072624944ba8613025a3d5c1be806508a221c444d802b00aa1f5410582c112d2258c0c687a1116e1384093808c80ab00041c982e10de6015426d8963035616f445b8127047900ae0ce800103ae05840ab8393051600ac02a87d504160b044b4809b0362352c08440558de60f0a015c00107260b8405081aa801b0d7c0068aa102a2039400a8b5716b62d84175802b03b62d22015c19d000230545af87bb12a230443f5814d12a630844d08959125234e44d590270b36136c015883704e226e414988e300a905b628d879a828b308425a40e5833a00345af80e5242606740008d0b16bd03960ce800d16be1eec550895314562b5c00a80e5007a2af2072c19d16be00c40b6403d800a0a7c517400d86be04ec0a8800d033a0f2c470400d82a2003401e8aa3033a00045b4868115e100f60ce800d027605443dd8953189a3084637803d028a2dfa01ec19d00021eec4a88c1112b224a44a98c21189a18ec01e8aab153e2a5413481e9036d00f611682150f76210c0ef8001033a1eec4a98c210c76313413489511822256449480a3145617cc0f487ef0ede2bcc56583d7053e0e04739816e801b)))) (q (q (ReplayFast.packedGroup 6 0x40406c80b71b5900f641282090a2600f41eb85ed0006099201bc03700de2a6c000804707fe093c8a240478276000201ec825040900de000806f003e0cbc0b18227005a2994537801f065e058c113802d14ba209416b8017064604ec02a83a9057a1cc401b807d124a25d463e8f8b14b20f5c00781ce806f0f9c39a402d904a0b5c00f80170c0e09340c0869d0a9e090402b91de800301bc158806f011e069c43182a11dce05840eb801f000200b416f827503fe0a5401b8330805b01bc17d800100de023c1d382a11dce05840eb801f002e0c8c016838f02ae0f9c081912f02ca00f412e80030b860bbc110403d8d2e011a016c75d06610006037808f05420bec07c8015074e069c4318ee702c2075c0008275068a08740ab802d04ba03ac077402d8196070c12a400181f218ec00a88631dce05840eb801f002e020c1c78157007a00b412e80010419023e037800a808f011c36c40838d4a078a039cc211b3e3d5c051406f84b6007e1af801e809b023c54c40418d2e155c03780c500820d1c29985bb0c6201840be80a880731b4c0de402382f220942ab8bfc803f008c0f7801e8047013400f80390046020c34181db015a149408c807303fa141427e40738232149403986830aae10ac282871909d6081c73983fb01aa0c7c27481fc815b1a0c20880ad003a1414103871905921e2c319878c815b1a0c2a780ac81ab09dc13640ad86d6081a041c08307d60b2a041c8250d06104428287190f121e2c2aa8648804700e40118083166e165438d4023803e00e401187b1014b076c4e040238072020c011802583b608ba011c0830072007c011804d215a0094188804d22120c6a012c0250137076c942402581c61a0c30f85572212026c37b8025063e0b4c103409ba69e28ac467897508c62e341ed876d083234cc39c82d9055e04943918fd50ff5020e3d8801e80471ec4011822f0322013488480758b3e0662011c7b1009a076c01180d52509008e0ed87b10219007e01c804d00ea007c1b4802303ae058477382a102ca020c13a809b034e08ec052825d006a000c3218e5d12d225ac4b18367126230441718355079e0bac13f80ad04660f5c12f837f070e044c0b740a5853e06541ba82c48137008c0eb8083068a09d41508ee702c2007c01c861f009a15f4087825d006a000c3218e5d034625ac46789751262038413f828102120f740b6408380ea008c0b2801f0072013404d81a70bc6059404d81a7026e098a023c47d08e6432c51783d902264df40ba4023803e01d401c804d00460a5c592809b2151008e03a8023153226fc78f802380ea00e402680a502aa008c9b680470106118c3dd895312b22544610892918220a4426d8e5d07a608ac5c6408395ce2c4c0a29005063629ec04185570d2e01bc06280410a6616ec28280f100c1008e7a7833d0f7600e400f80a502aa15f41b4861f0f6a254c61084db12ba21244a88c1112b224a44968c51108618ac558839d1cba0f4c070802307e21e6c0f487e90a36147432183710fb607ec0c641558072013400f80a5021d01be2ab806e828b05144a9410f8dee0a7c282820702aa092c39184b702220e1c1c483d707f6277411f40a5803e01d401c804d014a2c6c04d936a814b013401c801f022a0294087815d06d2104c3dd895912a224a4608854102924e2a0aec075003e00e4087831b026f209428981810a3e149410382c70039048653d81e71639045637b84eb00e2081a087c01f00ea00e4026809b812e026c10040a587521a6486585050e32140204dc511104a060489985550a9e081c86583f30c95007e03a801f164a42ac773401f80ea00e430f804d01360584150816502ae029404b801e80ab209434c82d705860152052c1d7145625d4467839305c209d405285ad07b634cc070841905b21cf4090409b80ea026c942809b00ea00e402685570d2e043c08a8047808e076208ac9c1215a01349a78a2b119e25d423183db1a66105c39182af0a0a43c2087c10f045d025641286f70129043e02680d513820436515934e81ab20942ab89750636144c2f68505040e0a0438c872308d9026e19e809b01aa2a548528a9281ab026c3dd8953108628ac86d8aca813701d401c804d012e0ef40268039012e01d4058804d0072025c04d841300ea03543dd895312b22544515892918222b6453a814915b5035601c804d01aa0b5c0268699007220947e386c30556181c1004097812e0356282871881373c7c02680390dee025c03a809b016304ac0ec409b809a00e437b80970f76254c515842e812f209404ac2cd0bc901d60ed803880ab1bdc06c403980aa07bc01c4055802600e602a80c30072025454f81af046e2bb201cc0552312104c01c838f009a025456a87bb12b225444948c1102be01d455d409580aa09ea048c149149d00e602a80c300aa462402a826f00aa00e42d384f5153208dc0ec408f83b228ac567403980aa00e419840758dee0f9c04b829f0e4628bc14084dd053900e6621808f00aa10cc2d380950b6606bc0268dd307ae0b5c34c8d97056a1ed41ac80910072040c03a83c50aa6035204ac04d0d321bdc04a4097853e4dec36586c902aa05ec12884e30762045204ac2d71b2e0ad43da809100723ce2047c08f153e06bc73d8ad4811f015465f845b1cf6021e2d381d880ab013402a81d702c2) (q (ReplayFast.packedGroup 6 0x7c0208016803f0d7c00481ef0012011c0b28037034e178c0048161000208a4773804702ca00dc01f81a705421ca4199802b0826007c12e823b009a008414a83f9050209fc02885f70f4a249c159894105510136004823b0eae0c6a00fc00902c200041148ee7008e059401b803f02ae00ac275823b2196007c12583d880430004004822905420a540b08ee7008e059401b803f02ae069c394802b0516075c4bb89751162249c6108bf7080e0bb426d83a5004209c402e82fd0b2e0e240a9818105b500fe0d382a10516075c1708a2b072625d402a89d907f212944b488b106ce0bf43228647013e0e7a003c009034e001c000833304521d740e9803f0b42054a01fc2a1034e3b9c099872903ae0f9c01f825d1bb214d44938f8312821d4a01fc03f2121001e773800104520a84394833302c2075c184815703f21d7451581d3124a25d42498c7b00aa27641fc8006808f076c015403f8e06066a015c02b06621ec401f402b805600fc88480d0807f00ac004886300023b9c11481d705421ca401f8309006e069c1d385991016074c4ba85911842059423f823b0083002477381d7070601a41c486d30a920f6201fc0090056218c01b81a70b32074c2c8875d02c900de00480c080332cc42cf8b0a80130064004928503b600da004c03f0012054400c910908f500fe3d98008806f0064005402985f21144479825680331ec400440158b5e0762004c009002a07d411f87b50b46064200ac35f00520da40008009036e082c00a81630f7625446088959125200340d8801908260f440d5832504fe053419e819107f2014401f823e80530004004801506021ebc11f4015801208fc00480290322005401b8018807f011c13c40378eae01d2014c33d0013002400c803f002e2a8c0b187b501060052004c0190012029412d803e801300fc1978163002e00641af800914de1ed400a87570609002601f80170012058c01b8019031e1ed400a80290b2a076c2194029825e0104597400986be00fc1968163006e005c0268ae301a6270c51589250f6a2cdc2ca859f164a01bc278863b0dce26544b4896b1a960afc0148c390b02159c2b481a90012316a026c35f007e0cb40b1803700320004394825b00e2023402685f70bea160c03e892512ea19d43378dd30526018a03ec163002e28ac03e8757022d013639482810b2a25d40268a2b0eba045a046c163002e04bc3ab8aff0b56076c58940718e5229c40338a2b124a25d414080b300aa0fe42c186750cde018e0c98558807f018c551803700320d7c5568071007d011e4a88c1107ae0da420980470f4a084c36980a880e30fd41eb818f154a003410384eb084a01c2031c08d06be04cc031837b007e0d7c0468b2d06d2003401b8019082600041f380950f7625644a88d3918220c941fc8dd30bee1e9414482830ece4c943698b63015306549af801d09ba046451740958e461fe4636808f8496081a037c75d1621018e1af8063011a01ba031c0370f76023401f801907ea0da430f841303b6018c03cc449133d018e10a89511822254c61082ed12b224a469c806d0e520a040a688c500f20f9414992f700c501be59b806f273902363da8abf006e006401f835f0f6a2b243dd8953184215f41b4861f08261ca41fa8325131a01e4036c2ed074a01b203cc14d118a241c0c383e4807f00dc000803f13120d7c5518aad15261eec6ad83f512a6254419283e31842304403c8a9b0bea129203ccf1f007f00dc00c80790f76254c5158ad90c3e104c1af803e8107109c3ab8486807f1eec4a9895912a230846288a2b1a7224a460882ed180e2b4457183f90e520fd419285f70f4a0bcc14986750926085401f40798f6a1eec4a98a2b155d011e1b4828313ee1e94046404186b2065a01bc001003200dc0ed8474806f00045538041006e006456181810f6a0b6c29a88288083011c00b8001154e0cbc5348019008204ea00ac01500df076c00c40558bee0f8c1fe40478002003402380550f5a2de2023cb311052167c023405580020064006805506b20604553806f212239ec02f805b05a21eec56e90cb087625441eb8c1104c23b540cd406f800201541ac8181027a0c5202aca6908ea16dc023c75d161501063ab8b0b0f6a45d200cc01908260f2c1af838f0d362aec0208abf07721eec39483f512b225441928d39182217c42f9862103e21e92020c001158500de56e8ed7151100661af83cb15760f2c01b869b002e00340fc84130002169c2d884330eba2c1c58587bb0e520fd44ac8951064a34e46088621003100de5488037047d00f61fa81b6806f2aec00b800d0b62262c3ae8e7b159900b62d881ae803f16fc517400f9752171c0b04001803e0b741af801f002e0c8c000803702c200b40a9832b064e0a5413a82d7104a011c02a83a90d3203344128719001e05fc34e8717088900b60378037034e0584000801f002e00b416f8295008e01040e981db03c900b60378037034e007c1918017000200f40168079010207dc412818109f6175c0bb8101003a02dc2a782410e32122a03cc001007a01bc01b81a7054205840eb824f02ca158403c81570726025412e80350c8608940724079826e000201ec001030200b4412806f006e069c773816103ae007c00b8323002a03e403c8157145624944ba803d03a6020406b821102ee) (ReplayFast.packedGroup 6 0x4d3a00fc1db003d01b60008009003e00f40df882501ea0de2028c7b1001100f63d98008803f004c004c35f0011007600080b91df1003688980008013003400e81b103560c0c01e801d00ca00740d5800d060608f4004823f000206ac0d88287014240144a88c111f1609e422a87b5225e163200ec01d00a22b2200ec01f157e0074006801f041e2ac41fa90a515b9007e006801f00e61ed459681db1939007e00e800d0f6a007c3dd895312a23084608807900da4cdc8528d9f15ea2ba41fa83a51c860fe434a406d9e1615fa00fc7b5001a00743dd895118220d840ed83570e520c6200ec01f1796007403a8abe803b01d4099806d0c3e15f403e806d001a01d410780090dee310c2be861f09060a8c16c87230e7a1b2c364879b09c6050400e8245040d01d600f88e70f6a01b400f800900ea01fc94240758f7625446088959125201b430f800d00fa01d41f080838b06337a03fc0010d2e0a34103407d801a1eec4ac8951125230441f080750c8633647c583ef040501d603a8ada80db007c13e402f8d961b240b9911d0d2e3c7200fc1db001a007c006807300da083c0ff80090f7625446088f8b04fe1c8c085802f00eb4294579407395b22bc49868b4b071a0bc47ff406d800200241b1806d00110196010823e801b003411f8009001a019402a833e80cb009411f400d801a019456440718002437480f405180a22532037d321000101b601182b880cb0034004802500aa4622031c001038a153202fc001085219a40e2812880ab141402f400d801a0154099405d88de000202ac00100120154282805c80bf000402ec4eb01d90156006800a804b173c000400d80021eec4a88c1112b224a469c89531842003402a80250f6a0d6c55f898d158602cc394818f07ea390c1d286d51b3e2b0412b869500fe143c1f78fed0ed6191432386d3055e11749af84e509ba022486e818b040d009602a80250012025c3da814280ab000401287b503710136000833900b60f0409a88d1099d011e1838000807f00042ed909100be071c38c927f0af20862012c009004a00e601181db05710036023800d0f6a00fa006c00d00110096000834f0b09008e000847f1df2001401c8218801b000400685db2122017c0768aae801b000456a85b512722952004c00d009a002403281ab047a1eec4a88c111d1200941a040098012013400fcae3214a2bea004c04d00460134004801f15b1002602687bb12a2304431d895912520fbc8098953189a30841348c6f12ba2124006805d00e6018c02a80090145018e5748b29071a0f6c070824280bb01343dd8951182218ec4ac892912a63134610826918de00345688acb079e09aa026c04d001a0174117404d801a04cc006804d165607ac02ec1db001a002a026c00d009a2cb40248c9c809b00340268b37273a0134028c1db0d35013600688e5009220a40008331037a00c419c882503c101260ed800a808f2b4400581db192500de000834d039e12bc103402395de429456b401fa14a2bc2006c7b5067a003455790a5156100363da8abd006e003401181bd00621b9c00f8b7880471ed400680230083000458d939b0b5e06fc5324023806e1ed400688e5158606f4018801f803e08040008825069e078200fc0010a2200c44128557004618e400f843703c100fe0008acf085e16bc0df8a54806f00043da800d0371007e3698031096e1e3a00bc5ab0785003e1cc85a7046900360ed87b5047e2abc56487bb12a631346378951182225644948abd157e30841ca8073157500261cb83ae800f000400280f68003002411d800100122a42000c001001208fa000c017000e003423187b1000100360038227001a000488487b1043500263d9800186be007c11d801f0f6a069c0078165007e3b9c000822905421ca400382750012187c01b896b12c634e460883cd035a09fc1fc841506a213dc083876a807f007c00781650f6a007c0d38ee7000208a4150872903ae001c1a2827502c20a2c01b896912c622c44938c11080e0f340d683f906fa01741b382fd0c8e027c2684037803e075c0038275054200041148ee70392069c39488e5068a058414582f5074a01b4138802912ee22c4493840700ba0d9c32381b280530f340d683f908a1007e00f8037003e08fc0148a90806f001c5584029873a001c1df83ae803f001c00f81ab08420a3a00fc00f003e00863da822e803f003c003801f04b6099a00fc00f0f6a1eec00f8953184212d40038462803f0004003898915462a545538d5b0f7607241fa83dd12a625644a88c211a7224a460883a505ea0124138829b07de052c4448098802f001c1138236801f076c004c00904761a6c00482a10f6a0004114872903ae001c1a283a7044100261e5823f00021a6c003840507962a4456187bb12a625444218c2118220bb44c6835b03be136c2f98029079a2ac2003c01f002e1ecc1af80090042007c01f800f052a00dc003831a807f00040048021003e005c0c0803f061204c416d403f801200fc0e98037034e008400381e4807f00840c08009000200fc00f80170eae0c2416d90cb09d6008201fc009000200ae1af83328043007c00b87b306be0024150886300020ccc0108165006e16a2010c001001208a4773872910c600dc0d383a70b32074c00481d702c23b9c0d3880b12ea28ac0ab8c2108fe))) (q (q (ReplayFast.packedGroup 6 0x20660e800080f731cc00040798672000203bc0bb000101be05c800080db0ed4000406b875a0002032c1c7000101660e2800080930cec000400d86be0032022c027006e00be5cb81bc801b0114017800d162201245644051800213ac14f806b040d01260ed8b250f6a49ba008c00101722e6c848848111d50036000802f00120044006802700921a0c27c8059040e014202cc0010dee1c641db8113016a3fcc6d34049805e012404d805880c72bf45898a0b236631ea02cc00b009300240178011001a009c3da8b970f762544608804503b6012413f872300b201dc44e40598306081a024c61f172e1eec4a88c1112b224a42be800907ae2afc0248ac10c562ac4559855b029a04fa024c29f058901160138011005e07fc6cb80010012003401380b9173606742e5400d80020d4c006402f802200bc00086970a0a148c27c8060805f00440138009000207fc1f680490dee011414f8073005e02ac27684b68093000434b852309f23ef40308113016a3fcc25c401b8002148c0f64011802201940ed801a8023004402480590035012603187b500924a12035cfbd1221018e00d801100c601660138b9700b1018e004803d0036004401387b50116016600487bb12a6308426c80fb07120a7c0478384803701646cb80010022016401381ff0172000400480490af607cc00284852566018400d81cb17421ec406b849a80b3002413e803d800202e42bd81f3000a11c403092b3037605d41d940118002004401e81c103b204ac0008259047d00f60d78059000206bc013811f010d004601e80970002002402f80310382009c00881bc80bf00040198206807b00f402f8d96808b000414f804480bf009c01b403d800200f4013811f1315011612984471f7a1bec393403d8002009c08f80a6804f0d7c01e8001069e0024013844f09d6000400483ad004e0374022404192a230444ac892900120da45888a79160e0524584402786be0004013800900be0adc9bc8ab500020024013803d056e06fc9bc804080bf000401e8027001201169bc8223037200041a783ad07ce10f418783d8804f0d7c000800926f210cc013803d00834a142d587b100bd00f601e8041010200040049379075a365c9428181104a01bc5c780cf031101060008009007a06fc3da82b7001500f6000800926f20d3c1d6802708ce365a016c001075a0a62004c35f0011005e0ac80008023004423d40098012005c016803d0116002400b802d0f6a2e5a01ec009002e00b401e8b96805b010402282010002002400b8041009e0a1401640458002002400b8041009e0c8c01681c513220a1446881050a0e02ec022806b04e604b2016c009002e0104027802d0f66015e046835d066a037a020c063008211ec3d8805680c7005c01b40578002010401683a306160fb40a140418f660004020805707da08c202bc041005a08d43da859500cd01060368017802e015c020831a80b729ec19b8a5a8083002400b80410c99005e0008057002e06fc0a14017802e016c27583ca80b70004076805b13b5005e02b8041005a002400b807906f2018a00bc00100ae01ec0df92850f62005a03dc7b3002f000402b802d046a01c403387b5081a005c56440718b2a08d202bc00100e20024191804100ae173470540718082002402b8e0b00f200b43d9806380f624ec19b814680af000400483231736142417f40418082001c1bc8001000e009c94287b10083029403180a30162015c0528063014601c498f802d00820c540c7842c80e300040e280710e023692031c057005a0e8a02fc3c31621015e00087b500be026446890dd250a11f402b806280bf000404c88d121ba0f04016875d00bd026604c802d0142037c05280a98b5e08d2052c0010e960262050c001004e1ed40e092848133002c3d8802d013202841d182b90147000434f834a8143026405082b880bf1204286805e814300041428099005a0e642da80de813300041e58099061606e204cc001005a009c34d83990b620f0a03dc0a1066e07d2016c009005a0264051807b08f6000402781c1172d01ee000807b0011028e00480a3172e013c0528011809e2e5c0a18001018a1a9400840a583820002051c98b000200240278b97023e478204cc02d00120f2c04c809d0f6a022c04fc00107ee17142e04099812a1ed418d809780021ed404a83cb04b24a1204ac1db079502360ad8afa807b0004004803d013901b6000803d87ee0f542e04037818e0002016c037001200b40fa8337014200f400a874b000100f601b8401005b00dc0368199007a00b2036c07d000206fc3da83aa806f01b403e803703b60c6a03ec00109d6081c86e82d50e3d00de000806d104a002419180370f6a382c56481bf0302020407f80cf03120b3c2228443071243741eb84b280f32a3c19b8a6e806f01b400483230a2201e40ed8037040101e600085df08cd01b6036800a80e71a5c6b5406d800200243da806d1c1606fc8f0406d8002001c0dc403d800216ac2db81d9062e07d2004c009007a08fa028c1ff09a606d200fc0010d42067a004c01f00120144942400986be002403680730f66083c03c87bb12ba212410f84a680f30004004807907da0dda03cc06d00e61eec4a98c21072101d621886e701e501ce0398009003e0de2039c001007a06fa036c00900da007c3d88463214a) (ReplayFast.packedGroup 6 0x304409383df04720dbc353856305ed006600380250023002411d40078012003400b81a7000e0a8407c8ee70032008c12e801101f625a449380828047002402880c2803f076c431401983b600247738007002e069c158800901f2076c037803d10c600dc0e9829f0235001e0048017003e0a5400c800701f20774006800f0012069c2b082a10c763b9c0e6827503aa055c00a86b307163ffc448873b0bee25a44b5896306920d9c17388ef05d21aac1cf84d508ca115a00fc0090476007c1568009003e059400c8017034e08ec00480b70bc5007e0ed80198012001c13a800d0012055c7738017074e3ffa00bc00901810056004800d1dce00d4001906c802300240068ee704ba000c6874007801208ec008800700fa0ab2009c079104a03ba008c1db000f002411d80a700123b9c1508007001203e403c808710c602943da81a7002209746d68005011e025c03084f305aa12b406e4011801a012c106400f80120a2a006c00903ad002e022807700b900261af800d001207d400a801300130044005800f001a005c027809d001203b419180590f7e022a00bc00d001202040178e0a8023002c007800d0012005c04080110f66382a00bc323001e0034004809d00b20014045401180120c8c006806b010201ec70583e70f6a43ec1ec801901b60694073400b801e002c00683768017005c008800b0981005e008801700162afc560818f1585004600b8011156a0024007800d004600140228365003d00b604680bc802f1ed400680950635002e006800b10ea002c3da80118b5e0034529400b80221eec4a88c1112b224a44a9892d001e00340048017005a002c58d8b2513362b9c589889d23662c7455a806307a6336466f82eb170e0f3c2038697019e074424685570692010c53d84c711de053c239836d011208cc05a400b805a04cc007802d0016093c072402d8f6a2ad4007800d0071005e00b8031005a04ca018c009162601445c2402d801e00440048021853e014400281ff02163ed41fd84b6802f0044006800f01c61bdc00487b5054e05c4056801704021a5c2918073018a02340578060802f1bdc89780b90572005c032909080231eec007800908260204008802d0b5e0082017c00900d600341cd80d0805b0024035829f005a43ec0994027804a04ca008c7bb0022003a00cc009005e01ac00680c700f20f9c87d80fd01b60c82008c0090102104c00c8011004216dc124804080432544608895912520034004836914de29940488a66803300340048019022a0ad200cc6f7001a44bc01f82b8801f003400781f5002a076c007822c8027076c116400f801a003c1bc81db0026003e1af800e80230034004836900b62c940908b1a801f0064018800f001a004404e81bc8023002400c8031001e00340088e0b03790066006801901be02a400c800d01be16d40ed83988033002414f8019040e01b44884019801a0ad4004800f0032001414f808d070a0e0427980990626011a00cc00f003200240088132803300b4004401180d60f6427980c6801f0d7c0068019004200c40078763004d003e007800d055a006400781f9001a013c8f98953189a31bc0084021801a008406f800f01510046008800d228216bc5378a6301262992008c00d14b62b9c5928b1900222c6a010c009001e003402f82b48033003c006831b0012003c2198021001a00646408031001e00343da8abd157e04e44b48d4b124e194c23082b500760802017c3e904a2034a010c009001e10cc006802d003316bc06f400f800e003c010800d0031008601080090092028c848800a804f015c0de4021800e003c00687b50033013c0de400f801a003c3b18075001e1d8c059400f86be003a008c3350125003e01881f9001a003c5b28b5b1156001c02b89b701262bd2007c0090066059a006c00f001a08fa007c00d0042002405d800501190036006800f0b2a004455b400f801a014c007400d8f6600440068019042d0036033800d005e02c2006c00d0032004410b40198012009c07584eb001d003603380270022003c006801d0252006436b938b018a424200cc011001a0062033c027002203640709284805f027c00740278022003c006835f03b601c403340118f6a026c013802f0012003c078801101c2050a04dc009004e003c07886d30f6a0d7c28884eb040e0234065806506e6026c20780e9048e163c3348459015503c63d8800d01671ed41af83a28163009c0174045800a07cc04d806500c1003e009800e806f02c40b3400f80161ed44c5800f004e003406c801d0f6a2e5c09481f3037a1b4c059400f806e00341af800e806f009c006800900de00dc3da857b008a14243698329011a026c3d684f302210006296800081df078400040ed91a20002075c1ed000103962c6800081c731e400040e187da000206ec18500010366185800081af1a8400040d581da0002069cf59000103467e58000819f047400040cd850a0002064c0c90001032e2278000815f02bc00040c7a3560002062c28d000102ee1fb800081730f2400040b784b2000205ac1a1000102ae0558000816710a400040b187660002056c5730001029649c80008097012c000403380660002051c545000102862e9800081374acc0004099861a000204bd1ad0001023e86e8000811b3ef4000408b9f7e0002043ce0d0001)) (q (ReplayFast.packedGroup 4 0x40e987b5034e166400f400186be0024003800b000a09d41508ee70e5200040668295057633ac49f893d18423044006800f000e002400282a10e520e9413a81c91e0a0e8412b802902d500060018009001a001c00082a11dce1ca400580050aba004400484eb032a0dd4016401180120e2a000c0a7000e0034004886305423b9c394800b000a09d40668295057600046be816a8003000c004800d003a11fc369855d0002035c06482b08017000c004802a800b0d7c00180090666001400b805502650016004823b000600241118333009a035400280a6800f000c00482288007002411d87b306be002400b81a70016059400885e30012003400380170026002c01180351dce000c198801b09d6048c0468381022602fc0508060801700240068013002e069c00382a1002a006412e80350c86002c0e98c7b03462492005c697001500660038013002e009c0108132802b00240038017004e006477340138012055c0098275004a00540038017066205940d3807f0bc500960048ee702ae004c13a80251a6625d46108891001900960048ee70026001c00cc7230006076c0ff810a8027002400c82a1002609747738003006a055c01288630476015400340138012006400b8331002608ea012c009001e0034321816500d226cc4b589631262) (ReplayFast.packedGroup 0 0x240f780090476002400081d3000602140b240038012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466374 : (runProg 6 (evenMask 217) (s2466374,get4 s2466374 0) p2466374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h64 h110 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466374 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R u123 Z3256 123),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z962,Z3973,Z962,Z962⟩,Z1576,Z2412⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3477,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z4040,Z1105,Z1105⟩,Z1736,(R Z2643 u113 113)⟩,⟨⟨(R Z579 u108 108),Z3713,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1294 u58 58),(R Z4104 u45 45),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1941 70),Z2785⟩,⟨⟨Z784,Z3903,Z784,Z784⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2172 44),Z2902⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3308,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z994,Z3990,Z994,Z994⟩,Z1616,(R u44 Z2440 44)⟩,⟨⟨Z433,Z3546,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4056,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1775,Z2690⟩,⟨⟨(R Z631 u69 69),Z3783,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1369 u89 89),Z4120,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u7 Z1978 7),Z2805⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3920,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1497,(R u44 Z2232 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z187,Z3331,Z187,Z187⟩,⟨Z1031,Z4008,Z1031,Z1031⟩,Z1637,(R u57 Z2497 57)⟩,⟨⟨Z472,Z3603,Z472,Z472⟩,⟨Z1187,(R Z4072 u27 27),Z1187,Z1187⟩,Z1841,Z2729⟩,⟨⟨Z686,Z3828,Z686,Z686⟩,⟨Z1406,(R Z4136 u45 45),Z1406,Z1406⟩,Z2028,Z2834⟩,⟨⟨Z882,Z3936,Z882,Z882⟩,Z1519,Z2317,Z3096⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3382,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1060 6),Z4024,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,Z2586⟩,⟨⟨Z526,Z3644,Z526,Z526⟩,⟨(R u57 Z1223 57),Z4088,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1890,Z2760⟩,⟨⟨(R u71 Z732 71),Z3868,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1422,Z4152,Z1422,Z1422⟩,(R u57 Z2067 57),Z2858⟩,⟨⟨Z928,Z3957,Z928,Z928⟩,Z1549,(R u110 Z2372 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3296,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z976 u52 52),Z3977,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1582,Z2418⟩,⟨⟨Z368,Z3501,Z368,Z368⟩,⟨(R u7 Z1118 7),Z4044,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1744,Z2677⟩,⟨⟨Z607,Z3754,Z607,Z607⟩,⟨(R (R Z1318 u89 89) u122 122),Z4108,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u110 (R u70 Z1949 70) 110),Z2790⟩,⟨⟨Z792,Z3907,Z792,Z792⟩,Z1481,Z2214,Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3312,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z999,Z3995,Z999,Z999⟩,Z1620,(R u110 Z2463 110)⟩,⟨⟨Z448,Z3553,Z448,Z448⟩,⟨(R u71 Z1155 71),Z4060,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1795,Z2694⟩,⟨⟨(R u6 Z644 6),Z3789,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1388,Z4124,Z1388,Z1388⟩,(R u71 Z1994 71),Z2811⟩,⟨⟨Z854,Z3924,Z854,Z854⟩,Z1505,(R u44 Z2236 44),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3339,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z4012,Z1037,Z1037⟩,(R u1 Z1644 1),(R u57 Z2505 57)⟩,⟨⟨Z503,Z3611,Z503,Z503⟩,⟨Z1193,(R Z4076 u27 27),Z1193,Z1193⟩,(R Z1849 u108 108),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3835,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1410,Z4140,Z1410,Z1410⟩,Z2039,Z2838⟩,⟨⟨Z892,Z3944,Z892,Z892⟩,Z1525,(R u110 Z2358 110),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3388,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z4028,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z556,Z3663,Z556,Z556⟩,⟨(R u57 Z1235 57),Z4092,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1901 u69 69),Z2765⟩,⟨⟨Z749,Z3876,Z749,Z749⟩,⟨Z1428,Z4156,Z1428,Z1428⟩,(R u57 Z2080 57),(R Z2883 u64 64)⟩,⟨⟨Z935,(R Z3961 u45 45),Z935,Z935⟩,Z1562,(R u110 Z2380 110),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3300,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,Z3981,Z981,Z981⟩,Z1586,Z2422⟩,⟨⟨(R u65 Z396 65),Z3512,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),(R Z4048 u27 27),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1752,Z2681⟩,⟨⟨Z613,Z3762,Z613,Z613⟩,⟨Z1354,Z4112,Z1354,Z1354⟩,(R u7 Z1962 7),Z2794⟩,⟨⟨(R u1 Z806 1),Z3911,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,(R u44 Z2224 44),Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3317,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1003,Z3999,Z1003,Z1003⟩,Z1627,Z2471⟩,⟨⟨Z454,Z3566,Z454,Z454⟩,⟨Z1168,(R Z4064 u27 27),Z1168,Z1168⟩,Z1799,Z2698⟩,⟨⟨(R u70 Z667 70),Z3806,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1392,Z4128,Z1392,Z1392⟩,(R u71 Z2002 71),Z2817⟩,⟨⟨Z863,Z3928,Z863,Z863⟩,Z1510,(R u44 Z2240 44),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3353,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1045,Z4016,Z1045,Z1045⟩,(R u1 Z1653 1),Z2560⟩,⟨⟨Z510,Z3616,Z510,Z510⟩,⟨Z1200,Z4080,Z1200,Z1200⟩,Z1858,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3858,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1414,Z4144,Z1414,Z1414⟩,Z2048,Z2844⟩,⟨⟨Z898,(R Z3949 u27 27),Z898,Z898⟩,Z1531,(R u110 Z2362 110),Z3158⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3415,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),Z4032,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1721,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z565,Z3689,Z565,Z565⟩,⟨Z1271,Z4096,Z1271,Z1271⟩,(R u6 Z1912 6),Z2770⟩,⟨⟨Z761,Z3880,Z761,Z761⟩,⟨Z1450,Z4160,Z1450,Z1450⟩,(R u44 Z2121 44),Z2891⟩,⟨⟨Z947,Z3965,Z947,Z947⟩,Z1566,Z2390,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3304,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,(R Z3985 u27 27),Z988,Z988⟩,(R Z1610 u64 64),Z2432⟩,⟨⟨Z421,Z3522,Z421,Z421⟩,⟨(R u71 Z1139 71),Z4052,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1768,Z2686⟩,⟨⟨Z622,Z3776,Z622,Z622⟩,⟨Z1365,Z4116,Z1365,Z1365⟩,(R u7 Z1971 7),Z2801⟩,⟨⟨Z814,Z3916,Z814,Z814⟩,Z1492,(R u44 Z2228 44),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3321,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1022,Z4003,Z1022,Z1022⟩,Z1633,(R Z2486 u108 108)⟩,⟨⟨Z463,Z3591,Z463,Z463⟩,⟨Z1178,(R (R Z4068 u27 27) u45 45),Z1178,Z1178⟩,Z1828,Z2713⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3817,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨Z1402,(R Z4132 u45 45),Z1402,Z1402⟩,Z2011,Z2821⟩,⟨⟨Z875,Z3932,Z875,Z875⟩,Z1514,(R u44 Z2248 44),Z3052⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3375,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1054 u69 69),Z4020,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z521,Z3627,Z521,Z521⟩,⟨Z1210,Z4084,Z1210,Z1210⟩,Z1881,Z2756⟩,⟨⟨(R u71 Z726 71),Z3862,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1418,Z4148,Z1418,Z1418⟩,Z2059,Z2853⟩,⟨⟨(R Z919 u27 27),Z3953,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1537,(R u110 Z2367 110),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3445,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),Z4036,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1727,(R u123 Z2625 123)⟩,⟨⟨(R Z575 u108 108),Z3701,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1280,Z4100,Z1280,Z1280⟩,(R u6 Z1924 6),Z2781⟩,⟨⟨Z775,Z3884,Z775,Z775⟩,⟨Z1456,Z4164,Z1456,Z1456⟩,(R u110 Z2161 110),Z2898⟩,⟨⟨Z951,Z3969,Z951,Z951⟩,Z1571,(R Z2404 u45 45),Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3257,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z973 u52 52),Z3974,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1578,Z2413⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3491,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z4041,Z1110,Z1110⟩,Z1741,Z2674⟩,⟨⟨Z580,Z3719,Z580,Z580⟩,⟨(R Z1295 u58 58),Z4105,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1944 70),Z2786⟩,⟨⟨Z786,Z3904,Z786,Z786⟩,(R Z1478 u125 125),(R u44 Z2175 44),Z2903⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3309,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z995,Z3992,Z995,Z995⟩,Z1617,(R u44 Z2442 44)⟩,⟨⟨Z437,Z3547,Z437,Z437⟩,⟨(R u71 Z1150 71),Z4057,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,Z2691⟩,⟨⟨Z633,Z3784,Z633,Z633⟩,⟨Z1375,Z4121,Z1375,Z1375⟩,(R u71 Z1988 71),Z2806⟩,⟨⟨Z845,(R Z3921 u45 45),Z845,Z845⟩,Z1499,(R u44 Z2233 44),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨Z188,Z3333,Z188,Z188⟩,⟨Z1032,Z4009,Z1032,Z1032⟩,Z1638,(R u57 Z2499 57)⟩,⟨⟨Z473,Z3606,Z473,Z473⟩,⟨Z1189,(R Z4073 u27 27),Z1189,Z1189⟩,(R Z1846 u108 108),Z2730⟩,⟨⟨(R u7 Z688 7),Z3829,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1407,(R Z4137 u45 45),Z1407,Z1407⟩,Z2033,Z2835⟩,⟨⟨Z884,Z3937,Z884,Z884⟩,Z1520,(R (R Z2328 u105 105) u125 125),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3384,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z4025,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1699,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z527,Z3645,Z527,Z527⟩,⟨(R u57 Z1225 57),Z4089,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1892,Z2761⟩,⟨⟨Z735,Z3873,Z735,Z735⟩,⟨Z1423,Z4153,Z1423,Z1423⟩,(R u57 Z2072 57),Z2859⟩,⟨⟨Z929,Z3958,Z929,Z929⟩,Z1550,(R u110 Z2374 110),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3297,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z977 u52 52),Z3978,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1583,Z2419⟩,⟨⟨(R u1 Z373 1),Z3505,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),Z4045,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1745,Z2678⟩,⟨⟨Z609,Z3756,Z609,Z609⟩,⟨(R (R Z1319 u89 89) u122 122),Z4109,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1950 70),Z2791⟩,⟨⟨(R u1 Z795 1),Z3908,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1482,(R u123 Z2215 123),Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3313,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1000,Z3996,Z1000,Z1000⟩,Z1622,(R u110 Z2464 110)⟩,⟨⟨Z450,Z3555,Z450,Z450⟩,⟨(R u71 Z1156 71),Z4061,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1796,Z2695⟩,⟨⟨(R u6 Z650 6),Z3801,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1389,Z4125,Z1389,Z1389⟩,(R u71 Z1997 71),Z2813⟩,⟨⟨Z856,Z3925,Z856,Z856⟩,Z1506,(R u44 Z2237 44),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3341,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,Z4013,Z1039,Z1039⟩,(R u1 Z1647 1),(R u57 Z2506 57)⟩,⟨⟨Z504,Z3613,Z504,Z504⟩,⟨Z1194,Z4077,Z1194,Z1194⟩,(R Z1850 u108 108),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3837,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1411,Z4141,Z1411,Z1411⟩,Z2042,Z2839⟩,⟨⟨Z894,Z3945,Z894,Z894⟩,Z1526,(R u110 Z2359 110),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3390,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),Z4029,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1715,(R Z2593 u122 122)⟩,⟨⟨Z558,Z3665,Z558,Z558⟩,⟨(R Z1237 u27 27),(R Z4093 u45 45),(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R Z1902 u69 69),Z2766⟩,⟨⟨Z755,Z3877,Z755,Z755⟩,⟨Z1429,Z4157,Z1429,Z1429⟩,(R Z2086 u45 45),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z939,(R Z3962 u45 45),Z939,Z939⟩,Z1563,(R u110 Z2381 110),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3301,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,Z3982,Z985,Z985⟩,Z1587,Z2424⟩,⟨⟨(R u65 Z399 65),Z3515,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z4049,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1754,Z2683⟩,⟨⟨Z616,Z3763,Z616,Z616⟩,⟨(R u123 Z1355 123),Z4113,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u7 Z1965 7),Z2796⟩,⟨⟨(R u1 Z808 1),Z3912,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1488,(R u44 Z2225 44),Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3318,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,Z4000,Z1004,Z1004⟩,Z1628,(R u110 Z2475 110)⟩,⟨⟨Z457,Z3568,Z457,Z457⟩,⟨Z1170,(R Z4065 u27 27),Z1170,Z1170⟩,(R u44 Z1804 44),Z2700⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3810,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨Z1393,Z4129,Z1393,Z1393⟩,(R u71 Z2003 71),Z2818⟩,⟨⟨Z868,Z3929,Z868,Z868⟩,Z1511,(R u44 Z2241 44),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3355,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1048,(R Z4017 u27 27),Z1048,Z1048⟩,(R u1 Z1655 1),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z512,Z3619,Z512,Z512⟩,⟨Z1202,(R Z4081 u45 45),Z1202,Z1202⟩,(R (R Z1874 u5 5) u45 45),Z2753⟩,⟨⟨(R u71 Z720 71),Z3859,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1415,Z4145,Z1415,Z1415⟩,Z2049,Z2845⟩,⟨⟨Z902,(R Z3950 u27 27),Z902,Z902⟩,Z1532,(R u110 Z2363 110),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3417,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),(R Z4033 u27 27),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z567,Z3690,Z567,Z567⟩,⟨Z1272,Z4097,Z1272,Z1272⟩,(R u6 Z1915 6),Z2771⟩,⟨⟨Z769,Z3881,Z769,Z769⟩,⟨Z1451,Z4161,Z1451,Z1451⟩,Z2126,Z2892⟩,⟨⟨Z948,Z3966,Z948,Z948⟩,Z1567,Z2392,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3305,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,(R Z3986 u27 27),Z989,Z989⟩,(R Z1612 u64 64),Z2433⟩,⟨⟨Z424,Z3524,Z424,Z424⟩,⟨(R u71 Z1142 71),Z4053,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1769,Z2687⟩,⟨⟨Z625,Z3778,Z625,Z625⟩,⟨(R u123 Z1366 123),Z4117,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u7 Z1973 7),Z2802⟩,⟨⟨(R u65 Z821 65),Z3917,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1493,(R u44 Z2229 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3324,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1025 u5 5),Z4004,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1634,(R u57 Z2490 57)⟩,⟨⟨Z466,Z3593,Z466,Z466⟩,⟨Z1181,(R Z4069 u27 27),Z1181,Z1181⟩,Z1831,Z2721⟩,⟨⟨(R u70 Z676 70),Z3823,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1403,(R Z4133 u45 45),Z1403,Z1403⟩,Z2019,Z2823⟩,⟨⟨Z876,Z3933,Z876,Z876⟩,Z1516,(R u110 Z2304 110),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3376,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1055 u69 69),Z4021,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),Z2579⟩,⟨⟨Z522,Z3632,Z522,Z522⟩,⟨Z1212,Z4085,Z1212,Z1212⟩,Z1884,Z2757⟩,⟨⟨(R u71 Z727 71),Z3863,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1419,Z4149,Z1419,Z1419⟩,Z2060,Z2854⟩,⟨⟨(R Z924 u27 27),Z3954,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1538,(R u110 Z2368 110),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3446,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z4037,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1730,(R u123 Z2629 123)⟩,⟨⟨(R Z576 u108 108),Z3703,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1291 u58 58),Z4101,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1935 70),Z2782⟩,⟨⟨Z777,Z3885,Z777,Z777⟩,⟨Z1457,Z4165,Z1457,Z1457⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2899⟩,⟨⟨Z952,Z3970,Z952,Z952⟩,Z1572,Z2409,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3261 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z974 u52 52),Z3975,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1579,Z2415⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3498,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1113 7),Z4042,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1742,Z2675⟩,⟨⟨Z583,Z3725,Z583,Z583⟩,⟨Z1306,Z4106,Z1306,Z1306⟩,(R u110 (R u70 Z1946 70) 110),Z2787⟩,⟨⟨Z787,Z3905,Z787,Z787⟩,(R (R Z1479 u89 89) u125 125),Z2181,Z2904⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3310,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z996,Z3993,Z996,Z996⟩,Z1618,Z2444⟩,⟨⟨Z440,Z3548,Z440,Z440⟩,⟨(R u71 Z1152 71),Z4058,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1778,Z2692⟩,⟨⟨(R u6 Z635 6),Z3786,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,Z4122,Z1386,Z1386⟩,(R u71 Z1991 71),Z2807⟩,⟨⟨Z847,(R Z3922 u45 45),Z847,Z847⟩,Z1500,(R u44 Z2234 44),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨Z189,Z3335,Z189,Z189⟩,⟨Z1034,Z4010,Z1034,Z1034⟩,Z1639,(R u57 Z2502 57)⟩,⟨⟨(R Z495 u27 27),Z3608,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1190,(R Z4074 u27 27),Z1190,Z1190⟩,(R Z1847 u108 108),Z2736⟩,⟨⟨(R u7 Z694 7),Z3830,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1408,(R Z4138 u45 45),Z1408,Z1408⟩,Z2034,Z2836⟩,⟨⟨Z886,Z3938,Z886,Z886⟩,Z1522,(R u110 Z2356 110),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3385,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),Z4026,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1701,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z554,Z3651,Z554,Z554⟩,⟨(R u57 Z1226 57),Z4090,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1895,Z2762⟩,⟨⟨Z739,Z3874,Z739,Z739⟩,⟨Z1425,Z4154,Z1425,Z1425⟩,(R u57 Z2074 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z931,Z3959,Z931,Z931⟩,(R Z1555 u27 27),(R u110 Z2377 110),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3298,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z978,Z3979,Z978,Z978⟩,Z1584,Z2420⟩,⟨⟨(R u1 Z377 1),Z3509,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1122 7),Z4046,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,Z2679⟩,⟨⟨Z610,Z3757,Z610,Z610⟩,⟨(R (R Z1320 u89 89) u122 122),Z4110,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u110 (R u70 Z1951 70) 110),Z2792⟩,⟨⟨(R u1 Z798 1),(R Z3909 u27 27),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,(R u123 Z2216 123),Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3315,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1001,(R Z3997 u45 45),Z1001,Z1001⟩,Z1623,(R u110 Z2465 110)⟩,⟨⟨Z451,Z3563,Z451,Z451⟩,⟨Z1158,Z4062,Z1158,Z1158⟩,Z1797,Z2696⟩,⟨⟨(R u70 Z661 70),Z3803,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1390,Z4126,Z1390,Z1390⟩,(R u71 Z1999 71),Z2814⟩,⟨⟨Z858,Z3926,Z858,Z858⟩,Z1508,(R u44 Z2238 44),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3351,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z4014,Z1041,Z1041⟩,(R u1 Z1649 1),Z2511⟩,⟨⟨Z506,Z3614,Z506,Z506⟩,⟨Z1196,Z4078,Z1196,Z1196⟩,(R Z1851 u108 108),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3839,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1412,Z4142,Z1412,Z1412⟩,Z2043,Z2840⟩,⟨⟨Z895,Z3946,Z895,Z895⟩,Z1529,(R u110 Z2360 110),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3412,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),Z4030,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1716,Z2594⟩,⟨⟨Z559,Z3668,Z559,Z559⟩,⟨Z1269,Z4094,Z1269,Z1269⟩,Z1905,Z2767⟩,⟨⟨Z758,Z3878,Z758,Z758⟩,⟨Z1430,Z4158,Z1430,Z1430⟩,Z2117,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z942,Z3963,Z942,Z942⟩,Z1564,Z2382,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3302,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,Z3983,Z986,Z986⟩,Z1592,Z2425⟩,⟨⟨(R u65 Z405 65),Z3517,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4050,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1760,Z2684⟩,⟨⟨Z618,Z3767,Z618,Z618⟩,⟨(R u123 Z1357 123),(R Z4114 u45 45),(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u7 Z1967 7),Z2797⟩,⟨⟨(R u1 Z809 1),Z3913,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1490,(R u44 Z2226 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3319,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1009,Z4001,Z1009,Z1009⟩,Z1629,(R u110 Z2476 110)⟩,⟨⟨Z459,Z3570,Z459,Z459⟩,⟨Z1174,(R Z4066 u27 27),Z1174,Z1174⟩,(R u44 Z1810 44),Z2701⟩,⟨⟨(R u70 Z670 70),Z3811,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1394,Z4130,Z1394,Z1394⟩,(R u71 Z2004 71),Z2819⟩,⟨⟨Z872,Z3930,Z872,Z872⟩,Z1512,(R u44 Z2242 44),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3372,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z4018,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z513,Z3620,Z513,Z513⟩,⟨Z1204,Z4082,Z1204,Z1204⟩,(R (R Z1876 u5 5) u45 45),Z2754⟩,⟨⟨(R u71 Z721 71),Z3860,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1416,Z4146,Z1416,Z1416⟩,Z2051,Z2846⟩,⟨⟨Z905,Z3951,Z905,Z905⟩,Z1533,(R u110 Z2365 110),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3427,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z4034,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1724,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z570,Z3691,Z570,Z570⟩,⟨Z1275,Z4098,Z1275,Z1275⟩,(R u6 Z1918 6),Z2777⟩,⟨⟨Z771,Z3882,Z771,Z771⟩,⟨Z1452,Z4162,Z1452,Z1452⟩,(R u44 Z2132 44),Z2895⟩,⟨⟨Z949,Z3967,Z949,Z949⟩,Z1569,Z2399,(R u123 Z3243 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3306,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z990,Z3987,Z990,Z990⟩,(R Z1613 u64 64),Z2434⟩,⟨⟨Z428,Z3525,Z428,Z428⟩,⟨(R u71 Z1144 71),(R Z4054 u45 45),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,Z2688⟩,⟨⟨(R Z627 u69 69),Z3780,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u123 Z1367 123),Z4118,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u7 Z1976 7),Z2803⟩,⟨⟨(R u65 Z824 65),Z3918,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1494,(R u44 Z2230 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z141,Z3325,Z141,Z141⟩,⟨(R Z1027 u5 5),Z4005,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1635,(R u57 Z2493 57)⟩,⟨⟨Z468,Z3596,Z468,Z468⟩,⟨Z1184,(R Z4070 u27 27),Z1184,Z1184⟩,Z1837,Z2722⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3826,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1404,(R Z4134 u45 45),Z1404,Z1404⟩,Z2023,Z2824⟩,⟨⟨Z878,Z3934,Z878,Z878⟩,Z1517,(R u110 Z2306 110),(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3378,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1056 u69 69),Z4022,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),Z2580⟩,⟨⟨Z524,Z3633,Z524,Z524⟩,⟨Z1213,Z4086,Z1213,Z1213⟩,Z1886,Z2758⟩,⟨⟨(R u71 Z729 71),Z3864,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1420,Z4150,Z1420,Z1420⟩,Z2061,Z2855⟩,⟨⟨Z925,Z3955,Z925,Z925⟩,Z1543,(R u110 Z2369 110),(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3469,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),Z4038,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1731,Z2639⟩,⟨⟨(R Z577 u108 108),Z3710,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1292 u58 58),Z4102,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1938 70),Z2783⟩,⟨⟨Z778,Z3886,Z778,Z778⟩,⟨Z1468,Z4166,Z1468,Z1468⟩,Z2170,Z2900⟩,⟨⟨Z953,Z3971,Z953,Z953⟩,Z1573,Z2410,(R u123 Z3254 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3292,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z975 u52 52),Z3976,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1581,Z2416⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3500,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),Z4043,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1743,Z2676⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3752,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4107,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1947 70),Z2788⟩,⟨⟨Z789,Z3906,Z789,Z789⟩,(R (R Z1480 u89 89) u125 125),(R Z2196 u59 59),Z2905⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3311,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z998,Z3994,Z998,Z998⟩,Z1619,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z443,Z3550,Z443,Z443⟩,⟨(R u71 Z1153 71),Z4059,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1783,Z2693⟩,⟨⟨(R u6 Z638 6),Z3787,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1387,(R Z4123 u45 45),Z1387,Z1387⟩,(R u71 Z1993 71),Z2808⟩,⟨⟨Z849,Z3923,Z849,Z849⟩,Z1502,(R u44 Z2235 44),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨Z190,Z3337,Z190,Z190⟩,⟨Z1035,Z4011,Z1035,Z1035⟩,Z1640,(R u57 Z2503 57)⟩,⟨⟨Z501,Z3610,Z501,Z501⟩,⟨Z1191,(R Z4075 u27 27),Z1191,Z1191⟩,Z1848,Z2742⟩,⟨⟨(R u7 Z695 7),Z3833,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1409,(R Z4139 u45 45),Z1409,Z1409⟩,Z2038,Z2837⟩,⟨⟨Z889,Z3942,Z889,Z889⟩,Z1523,(R u110 Z2357 110),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3386,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),Z4027,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1707,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z555,Z3661,Z555,Z555⟩,⟨(R u57 Z1234 57),Z4091,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1900 u69 69),Z2764⟩,⟨⟨Z745,Z3875,Z745,Z745⟩,⟨Z1426,Z4155,Z1426,Z1426⟩,(R u57 Z2078 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z933,Z3960,Z933,Z933⟩,Z1561,(R u110 Z2379 110),Z3227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3299,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z3980,Z979,Z979⟩,Z1585,Z2421⟩,⟨⟨(R u1 Z386 1),Z3510,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1124 7),Z4047,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1749,Z2680⟩,⟨⟨Z612,Z3759,Z612,Z612⟩,⟨(R Z1321 u122 122),Z4111,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1958,Z2793⟩,⟨⟨(R u1 Z804 1),(R Z3910 u27 27),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,(R (R Z2218 u105 105) u108 108),Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3316,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,(R Z3998 u45 45),Z1002,Z1002⟩,Z1626,Z2470⟩,⟨⟨Z453,Z3564,Z453,Z453⟩,⟨Z1163,(R Z4063 u27 27),Z1163,Z1163⟩,Z1798,Z2697⟩,⟨⟨(R u70 Z664 70),Z3805,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1391,Z4127,Z1391,Z1391⟩,(R u71 Z2000 71),Z2815⟩,⟨⟨Z860,Z3927,Z860,Z860⟩,Z1509,(R u44 Z2239 44),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3352,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,Z4015,Z1043,Z1043⟩,(R u1 Z1650 1),Z2541⟩,⟨⟨Z507,Z3615,Z507,Z507⟩,⟨Z1198,Z4079,Z1198,Z1198⟩,Z1852,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3854,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1413,Z4143,Z1413,Z1413⟩,Z2045,Z2841⟩,⟨⟨Z896,Z3948,Z896,Z896⟩,Z1530,(R u110 Z2361 110),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3413,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z4031,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z561,Z3670,Z561,Z561⟩,⟨Z1270,Z4095,Z1270,Z1270⟩,(R u6 Z1909 6),Z2768⟩,⟨⟨Z760,Z3879,Z760,Z760⟩,⟨Z1439,Z4159,Z1439,Z1439⟩,(R u44 Z2119 44),Z2890⟩,⟨⟨Z945,Z3964,Z945,Z945⟩,Z1565,Z2388,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3303,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z987,Z3984,Z987,Z987⟩,(R Z1609 u64 64),Z2430⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3519,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1130 7),Z4051,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1763,Z2685⟩,⟨⟨Z619,Z3775,Z619,Z619⟩,⟨(R u123 Z1358 123),Z4115,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u7 Z1968 7),Z2800⟩,⟨⟨(R u1 Z811 1),Z3914,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1491,(R u44 Z2227 44),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3320,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1013,Z4002,Z1013,Z1013⟩,Z1630,(R u110 Z2477 110)⟩,⟨⟨Z460,Z3589,Z460,Z460⟩,⟨Z1176,(R Z4067 u27 27),Z1176,Z1176⟩,Z1826,Z2704⟩,⟨⟨(R u70 Z673 70),Z3816,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1395,Z4131,Z1395,Z1395⟩,Z2005,Z2820⟩,⟨⟨Z873,Z3931,Z873,Z873⟩,Z1513,(R u44 Z2243 44),(R u123 Z3050 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3373,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z4019,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1661,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z516,Z3625,Z516,Z516⟩,⟨Z1207,Z4083,Z1207,Z1207⟩,Z1879,Z2755⟩,⟨⟨(R u71 Z723 71),Z3861,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1417,Z4147,Z1417,Z1417⟩,Z2054,Z2847⟩,⟨⟨Z911,Z3952,Z911,Z911⟩,Z1534,(R u110 Z2366 110),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3443,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z4035,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,(R Z2620 u59 59)⟩,⟨⟨Z574,Z3696,Z574,Z574⟩,⟨Z1277,Z4099,Z1277,Z1277⟩,(R u6 Z1921 6),Z2780⟩,⟨⟨Z772,Z3883,Z772,Z772⟩,⟨Z1453,Z4163,Z1453,Z1453⟩,(R (R Z2142 u46 46) u58 58),Z2896⟩,⟨⟨Z950,Z3968,Z950,Z950⟩,Z1570,Z2401,(R u123 Z3244 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3307,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z992,Z3989,Z992,Z992⟩,Z1614,Z2435⟩,⟨⟨Z431,Z3545,Z431,Z431⟩,⟨(R u71 Z1146 71),Z4055,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1774,Z2689⟩,⟨⟨(R Z628 u69 69),Z3782,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u123 Z1368 123),Z4119,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u7 Z1977 7),Z2804⟩,⟨⟨(R u65 Z830 65),Z3919,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,(R u44 Z2231 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z163,Z3328,Z163,Z163⟩,⟨(R Z1028 u5 5),Z4007,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1636,(R u57 Z2496 57)⟩,⟨⟨Z469,Z3602,Z469,Z469⟩,⟨Z1186,(R Z4071 u27 27),Z1186,Z1186⟩,Z1838,Z2726⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3827,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1405,(R Z4135 u45 45),Z1405,Z1405⟩,Z2025,Z2833⟩,⟨⟨Z880,Z3935,Z880,Z880⟩,Z1518,(R u110 Z2311 110),(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3380,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,(R Z4023 u45 45),Z1057,Z1057⟩,(R (R Z1687 u105 105) u113 113),Z2583⟩,⟨⟨Z525,Z3641,Z525,Z525⟩,⟨Z1214,Z4087,Z1214,Z1214⟩,Z1889,Z2759⟩,⟨⟨(R u71 Z730 71),Z3866,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1421,Z4151,Z1421,Z1421⟩,Z2063,Z2857⟩,⟨⟨Z926,Z3956,Z926,Z926⟩,Z1544,(R u110 Z2371 110),(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3472,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),(R Z4039 u45 45),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1733,(R u123 Z2640 123)⟩,⟨⟨(R Z578 u108 108),Z3712,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1293 u58 58),Z4103,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u110 (R u70 Z1940 70) 110),Z2784⟩,⟨⟨Z781,Z3902,Z781,Z781⟩,⟨(R (R Z1476 u89 89) u125 125),Z4167,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u44 Z2171 44),Z2901⟩,⟨⟨Z956,Z3972,Z956,Z956⟩,Z1575,Z2411,(R u123 Z3255 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466374 ok2466374)
