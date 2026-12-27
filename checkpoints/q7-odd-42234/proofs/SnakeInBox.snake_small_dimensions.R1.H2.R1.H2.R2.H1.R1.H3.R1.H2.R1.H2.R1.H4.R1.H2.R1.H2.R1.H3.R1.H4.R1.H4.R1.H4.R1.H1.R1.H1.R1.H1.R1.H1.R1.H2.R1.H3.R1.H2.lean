import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2176713 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3342701) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 13893165251) (lf 1071984270166769830)) (node (node (lf 1712273) (lf 10201735192) (lf 1712273) (lf 1712273)) (lf 8855301943827363070096) (lf 15906480325) (lf 15906726117)) (node (node (lf 50031738724379) (lf 15704342580) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184537) (lf 122610110881943) (lf 9445818464106941382832)) (node (node (lf 11476983971) (lf 131957099724906) (lf 11476983971) (lf 11476983971)) (lf 140200686117047) (lf 140202699612367) (lf 2089087))) (node (node (node (lf 1351813) (lf 14362386518) (lf 1351813) (lf 1351813)) (lf 1053944578930204834) (lf 15638143175) (lf 128108608659625)) (node (node (lf 10182728842672787832836) (lf 1187936) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4279896855820162596884) (lf 14966972615) (lf 62129856929839)) (node (node (lf 981886983952621714) (lf 117660227125306) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916399583387) (lf 16711885015) (lf 1859795)) (node (lf 1026913085091496068) (lf 35738222010417) (lf 6778806339) (lf 140203706269886))) (node (node (node (lf 9887797121271134814212) (lf 1187975) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719399) (lf 12175328513094859710530) (lf 16712016041)) (node (node (lf 118207768879251) (lf 102264782405656) (lf 118207768879251) (lf 118207768879251)) (lf 828762948696850582) (lf 6107586579) (lf 132507192058063)) (node (node (lf 3468267126628559306774) (lf 136352327729216) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 35738221977645) (lf 122610245066907) (lf 7986667575)) (node (lf 127004935774371) (lf 9445602264933595545776) (lf 4280131071041755430980) (lf 3227907))) (node (node (node (lf 1433745) (lf 14630838362) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 6241755211) (lf 1071986469458493610)) (node (node (lf 88520954929301) (lf 119858042454056) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023605) (lf 14832836757) (lf 508967238281003088)) (node (node (lf 53328528777241) (lf 139652607492186) (lf 53328528777241) (lf 53328528777241)) (lf 35738356211743) (lf 1810637) (lf 1153058409375531192)) (node (lf 3837174991453258285064) (lf 1613893) (lf 1044961022799544484) (lf 3227927)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 15503843527) (lf 66527500755045)) (node (node (lf 10134659219) (lf 1187892) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 5436465223) (lf 15906726061)) (node (node (lf 120407194837147) (lf 102266795671606) (lf 120407194837147) (lf 120407194837147)) (lf 1116998273120780440) (lf 999917878962176150) (lf 958563)) (node (node (lf 15235113123) (lf 139654083887216) (lf 15235113123) (lf 15235113123)) (lf 105015911309471) (lf 1144036915530088654) (lf 572024230804963390))) (node (node (node (lf 319495) (lf 1089632) (lf 319495) (lf 319495)) (lf 11879686315) (lf 15638143173) (lf 16712016103)) (node (node (lf 10537345173) (lf 15436226662) (lf 10537345173) (lf 10537345173)) (lf 34638441930791) (lf 1712209) (lf 69826572574799)) (node (node (lf 10537361557) (lf 126456320278586) (lf 10537361557) (lf 10537361557)) (lf 102816351084699) (lf 1777817) (lf 8121131109)) (node (lf 56627600613411) (lf 292766964886405152) (lf 15504023779) (lf 141304358969585))) (node (node (node (lf 1286277) (lf 11275395112) (lf 1286277) (lf 1286277)) (lf 11879702699) (lf 129206375243971) (lf 61030211084331)) (node (node (lf 100615985488019) (lf 10201333784) (lf 100615985488019) (lf 100615985488019)) (lf 35737953558581) (lf 1728659) (lf 140203773485287)) (node (node (lf 14966595743) (lf 125358687682646) (lf 14966595743) (lf 14966595743)) (lf 12953559227) (lf 999920078253867162) (lf 545000433883217976)) (node (lf 100617059360931) (lf 9445602263833815416992) (lf 4280131071041755185188) (lf 3178765))) (node (node (node (lf 1695879) (lf 15301927012) (lf 1695879) (lf 1695879)) (lf 62126769446953) (lf 7315529805) (lf 62129722712165)) (node (node (lf 119307817394327) (lf 128654135607336) (lf 119307817394327) (lf 119307817394327)) (lf 35737953443865) (lf 120960776290452) (lf 508967238012370992)) (node (node (lf 88521357631641) (lf 16107044960) (lf 88521357631641) (lf 88521357631641)) (lf 69823216705591) (lf 69825498701915) (lf 8255266907)) (node (lf 101716168335525) (lf 13758931139) (lf 4353927054535982596166) (lf 3309863)))) (node (node (node (node (lf 1597587) (lf 11274616837) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 127008023044291) (lf 66527500754985)) (node (node (lf 12013723795) (lf 12483436602) (lf 12013723795) (lf 12013723795)) (lf 12282388643) (lf 7449862223) (lf 16175177933)) (node (node (lf 102815008776339) (lf 12214599734) (lf 102815008776339) (lf 102815008776339)) (lf 4501284810151336230954) (lf 1777753) (lf 974947)) (node (lf 29140078370853) (lf 140200551833775) (lf 1144036915261587614) (lf 141304358887647))) (node (node (node (lf 1368199) (lf 15436128358) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 1044949476048404616) (lf 16175145189)) (node (node (lf 47830433718291) (lf 16107315312) (lf 47830433718291) (lf 47830433718291)) (lf 105015777091763) (lf 14027448525) (lf 69826438324303)) (node (node (lf 12684894365) (lf 139650460008506) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 4501428942933745877066) (lf 8121147495)) (node (lf 56628003266595) (lf 106115691389089) (lf 15772475619) (lf 17249018049))) (node (node (node (lf 1679517) (lf 12214919222) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 129207314800843) (lf 130307900334251)) (node (node (lf 6715326495144419672198) (lf 131951596797976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558569) (lf 14698569923) (lf 140203773485231)) (node (node (lf 12819095703) (lf 136353804124246) (lf 12819095703) (lf 12819095703)) (lf 12953559197) (lf 1810525) (lf 141303956185305)) (node (lf 6715398561535624495238) (lf 13356277955) (lf 130307497681093) (lf 3326221))) (node (node (node (lf 927837191354318982) (lf 15704580202) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766697) (lf 14027432139) (lf 62129722662989)) (node (node (lf 101715094446217) (lf 12214255668) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719529) (lf 1761367) (lf 141303419363561)) (node (node (lf 864779649745649808) (lf 128658162139236) (lf 864779649745649808) (lf 864779649745649808)) (lf 96114251527134608588390430) (lf 69825364451415) (lf 17248919741)) (node (lf 101716705222821) (lf 15369609413) (lf 4353927053985891008550) (lf 3195205)))) (node (node (node (node (lf 303109) (lf 12214902838) (lf 303109) (lf 303109)) (lf 129205167022243) (lf 14564253893) (lf 66528037642281)) (node (node (lf 7748434236364146507923) (lf 14362484822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 837769598262853778) (lf 16040730831) (lf 8855504637150434525356)) (node (node (lf 837756402579759250) (lf 131953610063926) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559979) (lf 66526963769369) (lf 1007699)) (node (lf 125905424130211) (lf 9371810785588751548574) (lf 436900846807679008) (lf 140754603065566))) (node (node (node (lf 6198790635083801870468) (lf 16107217008) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 1663051) (lf 15638241449)) (node (node (lf 47832447049751) (lf 17046839422) (lf 47832447049751) (lf 47832447049751)) (lf 100617327796375) (lf 1728595) (lf 140203907735787)) (node (node (lf 14832607389) (lf 125357211287616) (lf 14832607389) (lf 14832607389)) (lf 35738222026797) (lf 122610379350219) (lf 8523800663)) (node (lf 88859811084653856798556166) (lf 141300197744801) (lf 15772442787) (lf 3162371))) (node (node (node (lf 385041) (lf 12886007872) (lf 385041) (lf 385041)) (lf 16040452263) (lf 1053962173398221003) (lf 131407411765419)) (node (node (lf 48930482233365) (lf 100066832859176) (lf 48930482233365) (lf 48930482233365)) (lf 66524279136297) (lf 14832787653) (lf 9372026984762365821102)) (node (node (lf 1318945) (lf 126458467762266) (lf 1318945) (lf 1318945)) (lf 35738356244527) (lf 1810651) (lf 140754200363192)) (node (lf 8486322024707295297670) (lf 14161600707) (lf 128108474179749) (lf 3260687))) (node (node (node (lf 663569) (lf 16644104312) (lf 663569) (lf 663569)) (lf 7084346957107568115856) (lf 14027432133) (lf 132507057873125)) (node (node (lf 7969822186296669536392) (lf 14630469684) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297257) (lf 4353827965996922093590) (lf 9445818464107210014928)) (node (node (lf 11208532131) (lf 128658296356966) (lf 11208532131) (lf 11208532131)) (lf 106115691405471) (lf 69825364418639) (lf 17181802684)) (node (lf 8560081976655523119240) (lf 56630687883331) (lf 131407143297191) (lf 3195211))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 58827831877675) (lf 14430036163) (lf 1071983720075411622)) (node (node (lf 1204243) (lf 11274616849) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 15906611405) (lf 130307900350669)) (node (node (lf 50031738740763) (lf 16107044916) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 122609976631447) (lf 9445818463007429755056)) (node (node (lf 12013854883) (lf 136355146301546) (lf 12013854883) (lf 12013854883)) (lf 140200686117039) (lf 140202699612319) (lf 69826438225983))) (node (node (node (lf 1613957) (lf 14630469637) (lf 1613957) (lf 1613957)) (lf 1053944579064422562) (lf 15637995657) (lf 136905372803303)) (node (node (lf 86321931657363) (lf 15301640209) (lf 86321931657363) (lf 86321931657363)) (lf 4279914870218672078868) (lf 16040714439) (lf 69826572574823)) (node (node (lf 1286173) (lf 119859250413626) (lf 1286173) (lf 1286173)) (lf 105015911276715) (lf 14564384921) (lf 1859763)) (node (lf 1026915284114751620) (lf 292768064666533936) (lf 6778806307) (lf 17249067257))) (node (node (node (lf 1286289) (lf 10200743943) (lf 1286289) (lf 1286289)) (lf 7449485359) (lf 120410416455883) (lf 9150666052579048063144)) (node (node (lf 100615985504407) (lf 105563317338136) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552431766) (lf 1761491) (lf 132507192058031)) (node (node (lf 10805829787) (lf 139650862661696) (lf 10805829787) (lf 10805829787)) (lf 35738221977629) (lf 122610245001371) (lf 2039929)) (node (lf 100617059377319) (lf 9445602264933595545760) (lf 4280131071041755430948) (lf 3293443))) (node (node (node (lf 1695889) (lf 786439) (lf 1695889) (lf 1695889)) (lf 35737416605737) (lf 7315497035) (lf 1062978719843958954)) (node (node (lf 84122774184073) (lf 11275075624) (lf 84122774184073) (lf 84122774184073)) (lf 31339638497305) (lf 14564237461) (lf 508967238281003056)) (node (node (lf 53330676293661) (lf 15301640288) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956087) (lf 1810589) (lf 8523833451)) (node (lf 3837174995301750325256) (lf 1459208065340948484) (lf 1062975421309026468) (lf 3277089)))) (node (node (node (node (lf 1335431) (lf 1106053) (lf 1335431) (lf 1335431)) (lf 129204361732267) (lf 15503909063) (lf 57731273498665)) (node (node (lf 10403094675) (lf 12214255633) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 6376005711) (lf 16175177957)) (node (node (lf 102814874558611) (lf 105565330604086) (lf 102814874558611) (lf 102814874558611)) (lf 1116994424628641944) (lf 972895731106496662) (lf 958547)) (node (node (lf 8338730055520019054755) (lf 139654620758136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866551) (lf 1004422578034032798) (lf 572024230268092478))) (node (node (node (lf 581639) (lf 15301640197) (lf 581639) (lf 581639)) (lf 11611234469) (lf 15637979273) (lf 136904835915945)) (node (node (lf 702645114753925252) (lf 15704342545) (lf 702645114753925252) (lf 702645114753925252)) (lf 4353710855362368127014) (lf 62128917192783) (lf 69826572574767)) (node (node (lf 12684861595) (lf 128655343566906) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 16711884953) (lf 8121131061)) (node (lf 30239724216359) (lf 106115691421881) (lf 15772459235) (lf 141304358969537))) (node (node (node (lf 1417349) (lf 425991) (lf 1417349) (lf 1417349)) (lf 11879702695) (lf 129207314784459) (lf 131407546245323)) (node (node (lf 118208171532435) (lf 125354526933016) (lf 118208171532435) (lf 118208171532435)) (lf 31339772813353) (lf 14698602707) (lf 131407411994831)) (node (node (lf 10671579287) (lf 126458199326806) (lf 10671579287) (lf 10671579287)) (lf 12685107373) (lf 999920078253801626) (lf 4464643554372395663416)) (node (lf 127005338427555) (lf 1597507) (lf 130307766132963) (lf 3195149))) (node (node (node (lf 1433759) (lf 15435874311) (lf 1433759) (lf 1433759)) (lf 97318524526761) (lf 6241755205) (lf 62129722712109)) (node (node (lf 119307280507017) (lf 131952670539816) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023593) (lf 118761350267028) (lf 132507192107241)) (node (node (lf 106113677910169) (lf 16643981408) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705583) (lf 69825498701911) (lf 8255266875)) (node (lf 92919941079177) (lf 125907840311491) (lf 4353927054535982596134) (lf 3309887)))) (node (node (node (node (lf 1597603) (lf 11275378728) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 127008023109831) (lf 66528037642341)) (node (node (lf 14161207443) (lf 12885426193) (lf 14161207443) (lf 14161207443)) (lf 12282388627) (lf 14027448523) (lf 16175177901)) (node (node (lf 120407194820755) (lf 125356540198966) (lf 120407194820755) (lf 120407194820755)) (lf 4501284810151336230938) (lf 66526963769431) (lf 974931)) (node (lf 55528894308389) (lf 140200551833759) (lf 436900847076180048) (lf 141304358887615))) (node (node (node (lf 1630343) (lf 15704342533) (lf 1630343) (lf 1630343)) (lf 12685025453) (lf 1044953874094915720) (lf 132506789388457)) (node (node (lf 47830836387863) (lf 16643981329) (lf 47830836387863) (lf 47830836387863)) (lf 101717107957927) (lf 16174948559) (lf 69826438324271)) (node (node (lf 14832378013) (lf 117660629778496) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 4501428942933745877018) (lf 8121147479)) (node (lf 56628540137507) (lf 141300197744825) (lf 15504007363) (lf 17248952513))) (node (node (node (lf 1679533) (lf 12482723847) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 129207314768067) (lf 130307900137643)) (node (node (lf 7895918115861830975622) (lf 136349643374616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558553) (lf 14698569875) (lf 140203773452495)) (node (node (lf 14966579351) (lf 139652339056726) (lf 14966579351) (lf 14966579351)) (lf 864795044787617948) (lf 53332555817037) (lf 141303956185273)) (node (lf 8486285992611741450374) (lf 13624713411) (lf 125909316706469) (lf 3162383))) (node (node (node (lf 139273) (lf 16107044871) (lf 139273) (lf 139273)) (lf 132503030833321) (lf 13758980293) (lf 62129722662957)) (node (node (lf 6789122479188201341064) (lf 12482723892) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719513) (lf 48934106488855) (lf 141303419363537)) (node (node (lf 864779649745617040) (lf 131956697071716) (lf 864779649745617040) (lf 864779649745617040)) (lf 96114251522628260181950494) (lf 52232909938719) (lf 17248788669)) (node (lf 128105521225897) (lf 1876165) (lf 128108608643271) (lf 3342661)))) (node (node (node (node (lf 565253) (lf 12482723845) (lf 565253) (lf 565253)) (lf 837765199746654370) (lf 15637995717) (lf 132506789404901)) (node (node (lf 1220629) (lf 14630469649) (lf 1220629) (lf 1220629)) (lf 2213861519564692815892) (lf 13893198023) (lf 1957999)) (node (node (lf 981871590655615122) (lf 136351656640566) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559963) (lf 1777879) (lf 1007667)) (node (lf 125905692565667) (lf 9371810785588751483038) (lf 1859683) (lf 140754603065534))) (node (node (node (lf 237585) (lf 16643981317) (lf 237585) (lf 237585)) (lf 15906349229) (lf 58829979623499) (lf 16712081641)) (node (node (lf 84022336846697872777953286) (lf 92369177608216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015642742935) (lf 6107619411) (lf 132507192090831)) (node (node (lf 8117414157133615939732) (lf 126456722931776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026781) (lf 122610379350171) (lf 8523800631)) (node (lf 88859811120685952352403462) (lf 141300197728441) (lf 8634112179769926238370) (lf 3187075))) (node (node (node (lf 647185) (lf 14362001415) (lf 647185) (lf 647185)) (lf 16040583343) (lf 1053962173263995074) (lf 129207851638955)) (node (node (lf 3246879176145877778452) (lf 102265856147496) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 66524279136281) (lf 14832787605) (lf 9372026984762097385646)) (node (node (lf 35736342749209) (lf 128657491050586) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244511) (lf 14832853149) (lf 140754200232120)) (node (lf 1384489) (lf 15235342531) (lf 130307497435301) (lf 3293455))) (node (node (node (lf 1187977) (lf 17046683655) (lf 1187977) (lf 1187977)) (lf 8855234388183685070992) (lf 14832771277) (lf 16175177963)) (node (node (lf 7969822190145161576584) (lf 786484) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297241) (lf 4353854988144777674774) (lf 9445818464107210014896)) (node (node (lf 11476967587) (lf 131956831289446) (lf 11476967587) (lf 11476967587)) (lf 140200686117051) (lf 122610245099727) (lf 17181671612)) (node (lf 8560118005452542083208) (lf 56630687948871) (lf 1071984270166999238) (lf 3342673))))) (node (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (lf 58827831894059) (lf 15503777987) (lf 1908841)) (node (node (lf 1543675923) (lf 11275477032) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 8707854109071898132676) (lf 130307900350637)) (node (node (lf 50031738707987) (lf 16643981364) (lf 50031738707987) (lf 50031738707987)) (lf 864792845495894168) (lf 122609976533143) (lf 974965)) (node (node (lf 15235080355) (lf 139653681234026) (lf 15235080355) (lf 15235080355)) (lf 140200686117023) (lf 140202699579599) (lf 572024230805094494))) (node (node (node (lf 73735) (lf 14630821978) (lf 73735) (lf 73735)) (lf 1417261) (lf 14564335813) (lf 16175145191)) (node (node (lf 10268876947) (lf 15302008932) (lf 10268876947) (lf 10268876947)) (lf 4279914871868140847124) (lf 16040845519) (lf 62129856897103)) (node (node (lf 6241361941) (lf 12483035194) (lf 6241361941) (lf 6241361941)) (lf 105015911276699) (lf 136903762043033) (lf 1728691)) (node (lf 1026915284316102788) (lf 292768064666533920) (lf 7181492323) (lf 17249067249))) (node (node (node (lf 1417361) (lf 10201653272) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 129206509478091) (lf 1925227)) (node (node (lf 118208171548823) (lf 117657945423896) (lf 118208171548823) (lf 118208171548823)) (lf 855784546461073558) (lf 1794259) (lf 140203907735759)) (node (node (lf 10805829783) (lf 119861129461846) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 120410684874907) (lf 545000433883349080)) (node (lf 127005338443943) (lf 9445602264933595480224) (lf 3984965149814424109092) (lf 3326211))) (node (node (node (lf 1302663) (lf 1106016) (lf 1302663) (lf 1302663)) (lf 62125695672361) (lf 5436448837) (lf 1071985919098699946)) (node (node (lf 101715094462613) (lf 125355600674856) (lf 101715094462613) (lf 101715094462613)) (lf 66524279119913) (lf 14832672917) (lf 4169459615997977296944)) (node (node (lf 53330676293657) (lf 15435874400) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956079) (lf 1826911) (lf 8523833435)) (node (lf 3837174995301750308872) (lf 1614019) (lf 1062977070777794724) (lf 3211559)))) (node (node (node (node (lf 1597575) (lf 1187973) (lf 1597575) (lf 1597575)) (lf 102815948431523) (lf 118211393151171) (lf 66528037642343)) (node (node (lf 12013707411) (lf 12215001142) (lf 12013707411) (lf 12013707411)) (lf 3959873587) (lf 5302214727) (lf 132507057823949)) (node (node (lf 120407060603027) (lf 117659958689846) (lf 120407060603027) (lf 120407060603027)) (lf 1116998273120665752) (lf 999917878962077846) (lf 958515)) (node (lf 1351717) (lf 140200551866543) (lf 1144036915530088606) (lf 572022031244836926))) (node (node (node (lf 1122439) (lf 15301910628) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 1044953874766020804) (lf 15638257833)) (node (node (lf 1237015) (lf 15704662122) (lf 1237015) (lf 1237015)) (lf 4353710855362368126998) (lf 62128917192781) (lf 69826438324327)) (node (node (lf 14832345243) (lf 131953878499386) (lf 14832345243) (lf 14832345243)) (lf 855787295844221082) (lf 16711884953) (lf 7852564533)) (node (lf 56628003282983) (lf 106115691421857) (lf 15369789635) (lf 141304358904001))) (node (node (node (lf 1679493) (lf 1105972) (lf 1679493) (lf 1679493)) (lf 12819243183) (lf 120410416439491) (lf 131407546245291)) (node (node (lf 118209782145171) (lf 126454038577176) (lf 118209782145171) (lf 118209782145171)) (lf 31339772813337) (lf 14430134467) (lf 131407411994799)) (node (node (lf 12819095707) (lf 128657222615126) (lf 12819095707) (lf 12819095707)) (lf 12685107357) (lf 990912328639266970) (lf 545000433077911608)) (node (lf 127005875298467) (lf 4765294659) (lf 128108474425541) (lf 3244301))) (node (node (node (lf 1695903) (lf 15436144742) (lf 1695903) (lf 1695903)) (lf 106114751783081) (lf 7315497029) (lf 59930565189709)) (node (node (lf 88520954912905) (lf 136350717116456) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023577) (lf 120960373522580) (lf 141303419363565)) (node (node (lf 106113677893785) (lf 17046683744) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705567) (lf 69825498701855) (lf 8255135803)) (node (lf 101716168335497) (lf 15369543875) (lf 4353900032388126785574) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 425989) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361715875) (lf 8486466157489704943750) (lf 62129454227497)) (node (node (lf 12013756563) (lf 12886089792) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 14027448519) (lf 15906676941)) (node (node (lf 120409073901723) (lf 126456051843126) (lf 120409073901723) (lf 120409073901723)) (lf 4501284809600976371738) (lf 53332287348761) (lf 974899)) (node (lf 55528894341157) (lf 7084410014100092207262) (lf 436900847076180000) (lf 141304358756543))) (node (node (node (lf 1122313) (lf 15704563818) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 1044953874766020744) (lf 16712016101)) (node (node (lf 47832447000599) (lf 16644186232) (lf 47832447000599) (lf 47832447000599)) (lf 105015642841255) (lf 16174948557) (lf 69826438291535)) (node (node (lf 12684861589) (lf 119859653066816) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 4501428942933745811482) (lf 8121147447)) (node (lf 56628540203047) (lf 106115691323553) (lf 15504007331) (lf 141303956250817))) (node (node (node (lf 918828892453732484) (lf 12483354682) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452267) (lf 981897982156300482) (lf 131407411962059)) (node (node (lf 7896026205551422750854) (lf 139648178307096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023607) (lf 14832836819) (lf 140203773452463)) (node (node (lf 14966841503) (lf 14630518874) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 53332555816989) (lf 136904835801273)) (node (lf 8486322021408760414342) (lf 15235326147) (lf 130307766132933) (lf 3211535))) (node (node (node (lf 270353) (lf 16107233392) (lf 270353) (lf 270353)) (lf 132504104607917) (lf 14832738507) (lf 13429720636300764741676)) (node (node (lf 7969714099905612644488) (lf 12885426228) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184567) (lf 4353854988144777773126) (lf 141303419347153)) (node (node (lf 864779649611399312) (lf 136354743648356) (lf 864779649611399312) (lf 864779649611399312)) (lf 106115691405495) (lf 69825364451407) (lf 15906611389)) (node (lf 6789194545579406164104) (lf 15369609413) (lf 131407277777095) (lf 3211591)))) (node (node (node (node (lf 1122437) (lf 12483338298) (lf 1122437) (lf 1122437)) (lf 1053937981860438178) (lf 13356277897) (lf 136904835916005)) (node (node (lf 29138736029715) (lf 14630920282) (lf 29138736029715) (lf 29138736029715)) (lf 4279914871868140961828) (lf 14966972619) (lf 62129856929895)) (node (node (lf 981886983952629915) (lf 139650191573046) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916399648939) (lf 16711885015) (lf 811059)) (node (lf 125905692598437) (lf 9371810785588483047582) (lf 6913040483) (lf 140754602934462))) (node (node (node (lf 368657) (lf 16644087928) (lf 368657) (lf 368657)) (lf 8707709976289488486564) (lf 58829979639883) (lf 136905372803241)) (node (node (lf 87421443301523) (lf 10200973336) (lf 87421443301523) (lf 87421443301523)) (lf 855785096552530086) (lf 5839151123) (lf 132507192090799)) (node (node (lf 1302559) (lf 128655746220096) (lf 1302559) (lf 1302559)) (lf 33539064504365) (lf 121510733439179) (lf 7986798679)) (node (lf 96218610196643) (lf 141300197728433) (lf 1876069) (lf 3195139))) (node (node (node (lf 9961593105864873607174) (lf 14362402902) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 1053962173398212802) (lf 1071986469458690250)) (node (node (lf 3246879176145877778440) (lf 105564391079976) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 35737953542185) (lf 14161584277) (lf 9372022478413690945710)) (node (node (lf 53328528793625) (lf 131956025983066) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956091) (lf 14832853197) (lf 136904768684216)) (node (lf 3837174995301750325284) (lf 15235375299) (lf 1062977070778040516) (lf 3326223))) (node (node (node (lf 1319057) (lf 17046757502) (lf 1319057) (lf 1319057)) (lf 8855301943827497320592) (lf 15906513101) (lf 132507057873101)) (node (node (lf 7969822190145161560200) (lf 15301640244) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 4353854987594686316566) (lf 8892402629997261095088)) (node (node (lf 12013838499) (lf 136354877866086) (lf 12013838499) (lf 12013838499)) (lf 106115691372719) (lf 140202699612375) (lf 15839494332)) (node (lf 8560118009301034123400) (lf 12027664488512300269574) (lf 1071984270166999206) (lf 3318163))))) (node (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 58827831861283) (lf 14430101703) (lf 62129454243941)) (node (node (lf 3025491222364862709779) (lf 426001) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3959857203) (lf 1695823) (lf 15906726093)) (node (node (lf 102815008792731) (lf 17046683700) (lf 102815008792731) (lf 102815008792731)) (lf 1116998273120780456) (lf 999917878962176198) (lf 1007733)) (node (node (lf 12013887651) (lf 136355548954736) (lf 12013887651) (lf 12013887651)) (lf 105015911309487) (lf 140202699579551) (lf 572024230805094462))) (node (node (node (lf 188423) (lf 786437) (lf 188423) (lf 188423)) (lf 3984766962290204688420) (lf 14027366537) (lf 132506789404841)) (node (node (lf 10537312403) (lf 15435874321) (lf 10537312403) (lf 10537312403)) (lf 1499191) (lf 8781650092566125297862) (lf 62129856897071)) (node (node (lf 10805813403) (lf 125356808634426) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 2040025) (lf 15168323762)) (node (lf 1368103) (lf 292768064398032928) (lf 6913024035) (lf 17249067201))) (node (node (node (lf 1679505) (lf 11274616839) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 120410282221763) (lf 61030211084363)) (node (node (lf 118209782161559) (lf 119856968712216) (lf 118209782161559) (lf 118209782161559)) (lf 1515577) (lf 1728707) (lf 140203907735727)) (node (node (lf 12819112095) (lf 14362083414) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 999920078253867210) (lf 545000433883349048)) (node (lf 127005875314855) (lf 9445602264933327044768) (lf 4280113054993776934948) (lf 3350935))) (node (node (node (lf 1433735) (lf 15301640199) (lf 1433735) (lf 1433735)) (lf 62126769446957) (lf 6241787981) (lf 1941613)) (node (node (lf 119307280507029) (lf 126455112319016) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119897) (lf 120960776290500) (lf 508967238280806448)) (node (node (lf 87045020344130017658339344) (lf 15704342624) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823350956063) (lf 53332690034775) (lf 8523833403)) (node (lf 97318121824421) (lf 15369543875) (lf 1892455) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 10201636888) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 127007486173379) (lf 62129454243881)) (node (node (lf 10403111059) (lf 12482723857) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 7449731143) (lf 132507057823917)) (node (node (lf 120409073885339) (lf 119858981978166) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 999917328870719638) (lf 1007735)) (node (lf 55528894275619) (lf 140200551866527) (lf 1144036915530023070) (lf 4686022498755334094910))) (node (node (node (lf 1237127) (lf 15435874309) (lf 1237127) (lf 1237127)) (lf 15906218155) (lf 972891882010476680) (lf 136905372803301)) (node (node (lf 17044108140563) (lf 16107044881) (lf 17044108140563) (lf 17044108140563)) (lf 4353683833214512447510) (lf 12396716465226540220432) (lf 61030076833839)) (node (node (lf 10805813397) (lf 136351925076026) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 1794139) (lf 8523817079)) (node (lf 56628540153895) (lf 141300197744829) (lf 15369789603) (lf 17249018097))) (node (node (node (lf 1417373) (lf 12214255623) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 129206509461699) (lf 130307900334283)) (node (node (lf 118209782210711) (lf 128653061865496) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136309) (lf 14430134419) (lf 140203773485263)) (node (node (lf 14966579355) (lf 131955757547606) (lf 14966579355) (lf 14966579355)) (lf 12953559213) (lf 999919527894007962) (lf 544999333566283832)) (node (lf 127005875364007) (lf 5033746499) (lf 128108474425509) (lf 3293453))) (node (node (node (lf 1695919) (lf 15704342535) (lf 1695919) (lf 1695919)) (lf 132503030849705) (lf 7315628109) (lf 59930565189677)) (node (node (lf 119307817394325) (lf 139649252048936) (lf 119307817394325) (lf 119307817394325)) (lf 66524279021593) (lf 120960776175764) (lf 132507192107217)) (node (node (lf 725166411895472272) (lf 126459138850916) (lf 725166411895472272) (lf 725166411895472272)) (lf 69823216672815) (lf 52232909938767) (lf 17248919773)) (node (lf 128105521160359) (lf 1679557) (lf 4353927054535982366758) (lf 3178821)))) (node (node (node (node (lf 172037) (lf 1089588) (lf 172037) (lf 172037)) (lf 129205167055019) (lf 14027382981) (lf 66527500738601)) (node (node (lf 14161240211) (lf 14362001425) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 14966989007) (lf 15906676909)) (node (node (lf 120409073868947) (lf 128655075131446) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559987) (lf 66526426882073) (lf 1007715)) (node (lf 95119098552483) (lf 9371810785588751548590) (lf 436900847076114464) (lf 140203773386943))) (node (node (node (lf 11342651529) (lf 16107044869) (lf 11342651529) (lf 11342651529)) (lf 12684992677) (lf 1044953874766004360) (lf 136904835899561)) (node (node (lf 47832446984211) (lf 17046683665) (lf 47832446984211) (lf 47832446984211)) (lf 105015642841239) (lf 1080978823360118928) (lf 132507192090855)) (node (node (lf 14832345237) (lf 12885688384) (lf 14832345237) (lf 14832345237)) (lf 35738222026805) (lf 4501428942383386017818) (lf 8523800679)) (node (lf 88858040197222780681601030) (lf 141300197744817) (lf 15772442819) (lf 1157564758855909568))) (node (node (node (lf 253969) (lf 12885426183) (lf 253969) (lf 253969)) (lf 12819226791) (lf 1053955576194228418) (lf 131407411962027)) (node (node (lf 1253401) (lf 11274715176) (lf 1253401) (lf 1253401)) (lf 31339772715033) (lf 14564352149) (lf 8855513644349823500462)) (node (node (lf 8191210140627843104918) (lf 125358956118106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244535) (lf 14832853197) (lf 140754200363224)) (node (lf 8486322024707362447494) (lf 13624729795) (lf 130307766132901) (lf 3244303))) (node (node (node (lf 401425) (lf 16643981319) (lf 401425) (lf 401425)) (lf 132504104607913) (lf 15906480331) (lf 13429734148748914294828)) (node (node (lf 7969822190145161576596) (lf 14362001460) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107875993) (lf 4353854988144777773078) (lf 132507057660081)) (node (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 69825364451359) (lf 17181802716)) (node (lf 8560118009301034123428) (lf 1630279) (lf 127008828350631) (lf 3227975)))) (node (node (node (node (lf 1220741) (lf 12885991488) (lf 1220741) (lf 1220741)) (lf 1053944579064430763) (lf 14027382921) (lf 15638257893)) (node (node (lf 29139004497941) (lf 786449) (lf 29139004497941) (lf 29139004497941)) (lf 4279914871868140961812) (lf 16040714443) (lf 69826572574827)) (node (node (lf 981886983818403986) (lf 105565599039546) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399648923) (lf 14564384921) (lf 4501537042519412064306)) (node (lf 774711505958748292) (lf 1581121) (lf 7181475939) (lf 1153061708313116862))) (node (node (node (lf 630801) (lf 17046741118) (lf 630801) (lf 630801)) (lf 1433647) (lf 58829979607107) (lf 16175145129)) (node (node (lf 100615582834835) (lf 100065759117336) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552530070) (lf 6107586627) (lf 140203907735783)) (node (node (lf 4228112407) (lf 131954281152576) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 121510733373595) (lf 7986798647)) (node (lf 100616656707747) (lf 7121298999747529801888) (lf 57731139264549) (lf 3219847))) (node (node (node (lf 1302673) (lf 14630469639) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 1679437) (lf 1071986469458690218)) (node (node (lf 3246879176145877762056) (lf 117659019165736) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 35737953542169) (lf 14832836805) (lf 1974385)) (node (node (lf 53330676293663) (lf 136354072559706) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211759) (lf 14832853149) (lf 1153058409375531192)) (node (lf 3837138962656239321096) (lf 8338874188302428700867) (lf 1062977070778040484) (lf 3195157))) (node (node (node (lf 1450129) (lf 10200743953) (lf 1450129) (lf 1450129)) (lf 8855301943827497287824) (lf 14832738501) (lf 132507057873069)) (node (node (lf 1269787) (lf 15435874356) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 122610110881991) (lf 9445818464107209818288)) (node (node (lf 15235063971) (lf 139653412798566) (lf 15235063971) (lf 15235063971)) (lf 106115691372703) (lf 122610245099679) (lf 140753327849660)) (node (lf 8560118009301034107016) (lf 12027736546106338197510) (lf 1044962122311188646) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p2176713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5419489f313e21f544f28211114220a409689df8ac201523eac7d513ca27cc4ef854f12aa1d944b689ff140e1dbc3cc4a078faa27cc4ef854f12aa1d944b687070cba1de42d887a70f4a1e8c3d08965126e25a44b5838b12220b544d847d590ca22844f289f313be153c4aa876512da1c1c32687d50d721b241c7896912ca0cb41478779122223ec3d387a3126e25ac16489b093ff27fc3be864d0f4127fe19189f18efa1946328872693bf27cc4f28219042227c44aa876512da281c50589ff13be1e543bd49df93ca084410c89f112aa27cc3b2896d140e282c32e867b12d21a044b1870f065a1e6c14789de941719343c88778940f1c8c32887790f2a0cb24ffc65d0ede1e6c191872693e3228443288290a9a27c42af805493eb160c2c0807093e727cc4b689e506320c7410c8211114220a41a6834913f2015449b88fb13fe281c4b48a0912ca27d43d187270cae1e6a504c5b10e4d281e3d28a058d721e6a4fac9f512d527fe390865d0d7225a44ff8a038ac21dda500c5e30bba18dc0cf49ff905221944db89470f46268a4f9c9e50642086410888a110ca20a43b28955069a01544f8c55d0a9a27a626984d100292796450882913ca27a43908723066227c44f9896d0eca25541a6834b0a9a27ee2ae805493e727c44f289e90e460cc419988a110ca20a41c787d513f219824f8c9e513d21c8c19883331142219441489ef12da0e3c1c68071088a27c24f4c9e51142219441489e912da27cc3ea866513fe0cc41978295052e27ec00a49ff90ca22844f4896d13e61f5432f882913f127ce4f4896d13ca22844328829071e0cbc1998295052e00544f9866313f30d344e849f3914220a422489f1869a0d2c02a49e993ca228443288290eca25544f4845313de0cc414a8297002927be1a689f093d3198c4e8834d0abe0cc4392854c93cb2284432882913e604ac4f48115022e27944fb87d512da27c44e889ee93ef197c332823b08ee01524f4c9f30256228441489d113d127ce4508865105227cc08b808f052e025c085811112aa0cac3b2896d071a0dec4e88071126e27bc24d849d0a1e1de44a389d78f4a1e8c4eb49f39142219441489e513e6043c5008015052a0cac4fc89d10cbd27ce4fb896b105221944f2870f12aa1d944b689f3002a0a5419589f907160dec32f8911126e19ec34082d513fd27ce4f9811b025a27dc4b5882910ca2794501832b13f227ec3324a038e1e0a3c3be891111f619ec34082cf13ff25a44d3896293fb148c28549f392aa1d944b689f712d620a443289e50e1e1c1c4508107071e2744195865f051e1ae4364891111f625a44b282cf13e527de414886513fe0a541928015140225544fe8765029e27dc4b64a01914220a408789d113cd27fe414886513ca2284195814d13f2197c332847713f600544fe810f08a20154038823904ae062a4fec95502361d94096896d0f461dea4fdc8a110ca114c227895500e21d941c6896c93f3053445088651052096c03886cf093e25b44f7876512aa043c4e849e992aa1d944b689ef11422194414831b02560d241a5893700aa23ec2248475088a27a4088814f002a16e432f86b90d9225a44b289f512d627de3d1879c93eb1c3c38382e113e718343a349e992aa1d944b6870f1142219403886d10cbe16ac3bb89630f4a1e8c4b489e912d527c645088290eca25541a5844b00a927be45088651052198c33085b70b72005408b811112aa1d944b687d58da21b3c03847cb8faa1efe02087bf0f9527b634e85ea93d71c3c1a4893711f627a617089a68f731ee400049e78b6e114c33149e58b6e16e400a49e3800201043dc88070f91276e3b1896d0e1e043c08b81151142219441489db00e216042a3844d093e110c00a8055052a083434b86930656258c4b4838b06f6244449b89dd12d627863d1879893b71d8c4b6870f021e2284414838d13b611dc02a822f0d2e1a4c195896312d20a3c3bd89df92221e9c3d1893712d6277616a89a693b71d8c4b685470afa251c3bd89d98f4e1e943d1893713af25a44d1c9a312d527564d1894693a714443a249c1898a1c3c45088651052274c228849d089a110c4b385490ec61dac4b68925022e043c00a8055052a08341a5832b0ef61df41c587a50f461a5c488896912d6258c4e089a693a7131445088290a9a151c2c084a512da1d9c3b1892512ce043c4e8877d064219824e8c6890d0e01524e7c4510b02151a4e6c72b0539272e306874493931c8c4d649c78e760da43c349c58816141a4e1c44d07bd270616788fa937f01743de88090fa926f63ea805c93770b543a349b987aa0f4c32e474f85ee03ea3a6c74f0e0a1d324dbc4cd099e00524dac1c10bfd26ce063850a936318343988746935f102c4d6c1c70bfd269e39486130e8d268e43288290e66268c39089a7098e132400a89a50e8e184c30c896311c606644d5c60513530fcc2f049a39346269e17088fa93471ccc4d386050c26268c4b189a50e9226741f9876f0bb9269e3998747134b1cac47d49a38c1a184c4b285a912c5268647f860d1205267e170890a933b14444cdc3f309cd26664ca890b132f0b844784995859e0b5447a4993932625d44be8607130d264e4c9896f0c1a25ca4c9c6090c2625ea4c8c9490a26258a4c7c119000601524c6c01f011604a408c805f00a9) (ReplayFast.packedGroup 6 0xd5c1564b19810201fc333866916312cde4548b35944222c2599c7290b3e19a430985c08f7b20243de4b31881610c2597c16507511f2e3e5805c965b0a141564b1b80fe01f417082cf1636225204fc09f053d2cae19b83a496531cc43a54b2785c20a1c19b89cc9443020403f87a514412c9631685fa8f931f2402047dd859e1f723ddc5650ad21eea591c6fd11612c860fe81c711192c7e31682ef11092c7617687488f77151c44e47b98f761ee258dcb1711192c6638188b0962f0e041e34a55899629524fec0c713f92c563d98b1314761a445014b138ef61de42b18a6c962302440684b0f85e22c360e381fc94770d4451d4b0b88fa11e42ee4b098d862c1e0e585fc960b0bc415e4b0394221152580c7990f3a0e144e04ad188262b4257cc013082217ec2ff86c303a12bd657a86950d2e2be257fc831105a2bf62d485e095f72bd4349869115f327ec02a8af786a21dea57ac7770ef20d3c4fdc55f13f52bce1c186c70f3d2bc636284b30e012bbe1c0879c95db10242fd4aeb8e4213aa574c2eb0e99292628f8a4895cf0bac3a34ae58c4a17f2571c7650f112b8613b83c095bf0f9c2f04add8e560b8452c4adb8a261d2256cc1bf05812b5e39282be95ab1d9c3c44ad38c0a1d12568c6c10bf52b3e3958746959b18143a34acb8d361e12564c5110e992b1e0e682c0958b1cd43a34ac38e661d1a560c36914bd2afe11b8054957b14443a44abb8c2e1d1a55cc3630f0d2ade30c8746956b14b43ad4ab38a4a1d72558c36305552abe2ee876f09cd2ab631a875c95531cec5544aab86c6297a554c3630f112a9e2b0877c954b0d743c44aa38b561c9a550c2e714c52a7e3978744953b1cbc3a44a9b8c1a1d323eec7350e911f1e02e87c70fb92a66391865e952f0d543c440df82ca037a54ac7370f112a4e08b833295231a3402a4a8f8c221d1a546c72f0f112a2e39b8a898d461e12543c56b0f192a161f985dc94db1a445364a838d4617b62ce85e88b9316742f645c58b8a1c242e44a818c821d6252dc37514b529fe0e385fc94fb0a3c1c5832c94f7161453cc6d30f3129de20585fa94eb095c0384a738c461d5a538c3f70bd129be2b2878494db1a4c02a4a6b8d461e1a534c63b0ead17c635685f094cf0fbc2734a65851a0aaa531c72b0e91298614783490659297e2b587390f112976354878494b70a3c15f4a598e661d2252bc5710f1129562bd84510a9d294e34b805494a318ac17f8758949f1afc3cd4a4d8a3a1d72525c51d0eb52926261850a948f14843ab4a458ad21e22521c5650a1129062bf850e947f1cac15040198032005c14d4a3d84ee07f251dc34f00a928e63d8875a946f0a4c3f3c291002906ee02e81bb0fae20143f34a358f620a9617a875885370a6c38682a494671e9c3bb4a318f6228be17a875a945b102c5114a2b87e610da514c61d0ead289e2938756944b102c2ff47f78fae20143fb456f8e7a12ec2b783fb09e9288e261851b0a15288635f870094371cac3a54a158b3a170a508c4751435283e261851d0a1127d62f085df09021a3c02a49c1894627024f5c6d5094601c24edc2190cc9275639787869383096c03849a38b6a005232cc477045e01522a0c65912ce1da44aa8a0f0a82268c4e0865912ce1da44aa876312da283c2a0877b0f4a25a43d1896b0f4e275449b49a38cb2259c3b1896d1346283c2a0877b0f4a25a43d1896b0f4e24dc3b489550a92275626589d48a83268c2a08a0f0cb2259c3b1896d0ed22554450886510520d341a5805513b6152c2218a110f41276e32c8967134615043b1896d06361e824e0c9db0ef9268e32c89670ec625b4450876912aa150443289f5071a1e6c3d289690f461e9c49b857d1346251a2a0ca0f0cb2259c3b1896d0ed22554450882913821e443bd834d069601543bb84770a821c9418f854c8a8319644b3876312da2194450876912aa27044fa8a0f0f221e5c12a877b069a20a41a580550eee120447d8349126e0cd42be82590b060ccc08b854113d625ac50a891105921c6c3838a1f853e026c2764a1d835e17aa50ac2c5057a0bec06949eb8cb2259c3b1896d13821da44aa8865114227d450787910ef60d34414834b00aa1ddc34a89630d8e27ac4b449c1941e19644b3876312da1da44aa88a110ca27043c98a11093e152c18d877a9383283c32c89670ed225544e08a14943711dc3bb4a198e4a0c7c2a44a158cb2259c3b1896d0f3a1e9c49b87a312d61e944b48a0f0ed2255450a8a17898a152250ac65912ce23ec170876312da1da44aa87071142219408a80710daa26c44b24a1384120cba508c38f071a01c2507c65912ce1da42ac8954941b16d439349e98b5e1c9a4f2c6c50f4a1e624ebc6690b8126fe05c80b7136f06cc0da87d5937e000232cc9e912da27943ea865913ae251a32cc6590cb6085c10c88a110ca20a44db8a0d00e2126c227849d0a1e00540488726941b0e3c2c387a093df132439349e98faa279410b82190422228443288290eca27bc4aa845308a2112c4f4801500e2015408b82970abe282a4ecc09b0541275e4f287d50cb2085c450886513b20dec1c7893700e212744eb879893b327943ea865913b21e6a505c32d02aa1522503c1170a911f564f2821910ca20a43ea84c7099200524ffc0b5055927ce0d782aa93e302d427b47d593ca)) (q (ReplayFast.packedGroup 6 0x227429484df16992ff63458b5896ff020403f860516fd137e44084df1142144428d88990976159c399808100f613d41fb84310c0a1d143a6872905de229431c888497f712ec27b4bf98d5a1e125fbc68b0dfd2fd61b48788976b2d7c5da888d17e62252590c2ef164222125f9c7a715dd2fc625d856709ed2fbe44c8bed898627125f5c72508a6279c194854e97d30b3c4d84be7897627c25f2c6350ead2f8e3d5807f00fa0e0417a83c697c313143934ae78c0a1ccc5734bdb8a2e29623f3c7e700c6017c2ac858a83c3064c0f04bd580be2104072808901a12f4e040807b0c0a185c21b83f311492d7e16788888fcf1f9c5af4bd1951222a25e7cb710d4622b450488a8978f01f403d80c717130bec07d4b5f80c6017c2ac858e8fcf130c03e807b108220345af8b89178e22345e788810a3e031c07a80a50a1603ec17d88b50e6222a44d184110fce1c9a5e7cbc7111a2f3c45a873117c222a25e7c8b11142018c03087a30a3a1d6c44482c705ea0be444a888502ca2e741348bcf0f362f4c36b4bcf8f461d6c17a8bd111292f1e39a873f173e22d25c4cb5f11422f3c5ea88b50a362f6c5c4888d178e220428c82db0e912f1e28d808100fa01ec5e34b8980fa01ec58b8895163a2e2258bc07f00fa1e9c58b4be18a36130c040807b108220342058a2d085e03341f2801513462f76148872697b70b1c5ed8bdc97bf1a742d285e897bb2d7c4588bcf17aa22d4040807b0a3610dc1f989a711492f6e1638b5f179e2f5456688b497ab1e8c28e875717aa19044424bd58f4614743ab88a1173a2f5431a88a497ab22a43d187570c0a1d6c16388b11112064c5ea879b17b622541348bd7111a0e2c4488287066e0a725edc7a307561de43338bb697ab222445482c70f4622c403f807d00c601843cb86d717aa225417a83c5111a0cd45ecc28505392f560ed82c70f4609a45ea888105f622345ebc1af03b92f561cf8889058e035c0b2830517a70ea419a83370ef22244326828f06552f461638355074d2f3e5dd88b50f4614743ab8635114a2f36396888897970d5434d879a97771cac4444bb580fa01ec16382d505da223444080c7175f147c07d4b5f810201fc3d28b5f0e062eec5da8baf0c7622d4394863111492f260638a48975f22545d7860515cf18fc573888496bf2efc45a8b5f0e6222a45e0c62514412d7e3d28b770cce1a2c4528bbf116a2d7c39488a1010201f403d8bb5112a2f0458e8881178f03ec07e850509ca10ba58ec51916392d7e3948b3516bd2f06163868b114a2efc45a8729178228845e2c8a9178718243a34bc1858e22d43948acc977f1e945dec51d14d12eee3d28b770afa130c040807f00c2017c022804316b21c0c37f87970d7e22a439f8731111a22d428e862f0eb60bd41a9828f0e4e2e1408d8333031208725dccb850e4d2ede396819314292ed63d2808100fe01f45da8bab0dfe1e6c3ba835507020dec1e4888d11222edc31288a8976f0a34163863f13e622125dac7a5010201fc03e8797078e0f1416383350eea0d24381889111120a1c5da863f0c62229445a8885032627325dac2c70c7a18bc44288a503261cb414e4bb38326171a5d8c65706652ebe31d88b4975b2244446828f06592eae040807f0e021dbc37e4ba9810201fc3d78ba78c461c025b8c76316e12e96538842e97471a8c39b87630f092e8633385c08fef1fdc02e4b9f91522e76040807b081618a429084349737181431a8641114a22142ce8a1c97330a1438f4b9783260a725cac26907452e4e554888c9723064c2e24b8f8b3a1c7a5c6c0c705e603ea5c5c07d00f60b1c1738b8991022e1e06380fa970b003c00885ba970705942ca49a3908220342d989a2970301f403d82c705da03ec4404b7f8e021c0c35f868b1152182445242a183260a824f8c74113e1078e13481e296fb0fdc2174b7b80be010c5bcc09702352dde040807f0d7219ec37f4b6d84d21b8a58cc8ad16da2cd42cf8b6911622c642e14b75866a0a725b6cb35115a167c31d8b6c96e701fc03d82f916192dc634f878496df15642a34b698b3e2da25b6c8b116d319a42e14b6385ea223258cc7af16312d565aa852911012c8603f807b058e0b6c5904b5f915a167c2e18b378c0a184c3048b3696ab2d542888b5f16d222d45b187a70f4a225445882ed16d7184c3a64b6396aa2d8a5b4c7a316c52d9e0e6860296cb07342ff4b5f96aa2d7c5b1c4e10ef52d86302843096bf22e45aa85bd0a22011c0228b5f0d3213843be4b5f8f5e1ecc45a88950e521cbc58e4b5d88ae153a5adc35d14892d663d2877896af1e943bb4b558a4e22d419a809b166a2224173829a96a701fc03d86050c2e07fc4424b518b761c9a5a7c6ad0bd12cd659a8b4d8a4e22d25a5c28d05592d0603f807b05f207fa59fc7290e622d2a59ac51116822254394818d166a2cfc4548b4b8c121d1259fc729167e1d2c16382d505d62d2c4464b3f8e5201fc03d86050c2e2cfc4424b358e5e1cc445c88a9169a1d34302861316692d3639a888d0e6222a416382eb1697221403f807b038e07d25a4c35506d20f141a48890968f1ab42f54b41831a2d044428b45832622225a1c2ef0e992d0603f807b16821cc439a88a9111a071c17881f496831ca403f807b0e8a181459fc1ff058e1d2259ec6170e892cee0e6818a9673) (q (ReplayFast.packedGroup 6 0x325e1ae890a992b325439d874112a5325648687391239324e3998735121932464bf87391295323e0e682c4991b01440278698991713142ac877b1913285c2a3823b0256284402a4c878b52321620485fe873305440aa8a0e872f0e64035839696cb16d45b24c8391c625a44b6892504d20d741d14b79851e1c9c195833107122de2640c389138131fe387874893bf158c4ef4c7d87760ebc15e4c7b80a2014c1a94b638e622d8a63cc37f01860afa63bc73f18eb169438f4c7380461782638c5a50bd531be1468357055531b60cc85de98d71cfc4f94a75806229d2634c6c7071a1e6a633c26f0d8e1c02632c01f004613aa631c62f0bc93186119835298bf0a1c142890898bb130c28e84e898b711ec3bb4c598726161c3ce4c5790f201c262ac1510a1d314e25d871e98a316742cf8978900f064c2e147d3900e1f4a627c3d308ad3136293895e9897007c09a8a6c9893159c61f4c47803e008c2764c458e521d12621c287053931061c582c4987f1cf427a4c3d8e0e1e1261dc28513fd30e63d48756986f18ec5cf4c358c0a2e7a619c08100f62df2618c6070b81303e2938c0e985f14545c14c2d851e1c9a615c56b16e130a62b5869f0ec61ce43c24c2782ca0e92612c767138d308e2ce860b17652fb628d8bec98432cfc4544b8b8c12229428d8b8a982b2204063888c98171d8c3c34bef8cb60cca5e8c6a30d3e22a42d888ac976b017c0218bad812a0462569c69d0bd129c63408bea946f20344208a3694031b243cc47e78e621d1226fc55909bd1946047832c89bf280445288a10ca222d43948a711162184c26f88990e66144c3a244df8fce137c5698bed11512b4e3f384df113a280445288a10ca222d453888b115a622e45da8ae78e5226c2569c6130e521d94397856917a22fb444c8513153d29c626f87e714e22fbc32888b51142280445287290e66144c5698ae697571e9435f879895cf194445a88a1113a159c3998a711756288434d8c0b117129c626f8ae714e22e7e040807b1082018c21a843707ca1052538cae717561a6c32888b511521cc450088a50b3a182426f87e7098629c42834ae791522e7c32888b50e62280445287291142137c44e87e70ee61e943d988b9112a15a45d68ae711312eb644e8765182a1e225cfc651116a22a4450889d173e2eb445c4c1f85321c9a5d6c651116a1cc450088a50c121ca445087e70e8e1d145da851311312e7e39887650ad21e145c9c08100fe1a6c35686ff0cf622b25b1c6090e521d1a328c8a11402229426f87e7008a010c5cf865111721e743ad87570f320b1c5b1863d0dd622143bc833507560d4c444838b0e5a064c5ec888c96c71e643ce875b172622c41aa8bad0cce2d8a5d6c8a90eae229432088850c0a2edc4444b9b8e7e2e6a5c9c8b106aa011402386c90d322d8e3bc833507562eb444a4651914222742b48765173e280426f865111622e4c53988a90e6e1e125a4c07f00fa0d545a48b63078d2e4e040807f0d361bfc5d4867b11521ab44564651913a15a43b28651112a1d6c17a888d0e761e245a4c07f00fa2d225bdc4bb171d194644e85690eca194419a8b7b17252eb616383a5074605941348881060622125bdc75b058e0bec17c8881110a059454ac2690751194636f889d0ad21d9402280470ef21a6454a835506c60d745d6888d11222dec147865106552a565e78a9511512f3e3148756973f280445284df0fce1e8c3d788b911622f3c44c84c30a0e0fdc5cf8a838c0e1cdc5414bcf91421e8c45c87b1112a1ebc45887730e7222742b4876514be2aac3c2835d175a22344488b7b051e2f3a60ec56915c52e2e3028a2a96bf2d7c5c5888c98370d8c1564c198d361e1a60bc61d0bf9303e31a8a2a980f1a8c45845cf8b9e1c9a5d6c35506c60d745d64a01980e303c3b78a01116a137c44e87e7010201ec406884111420fcc21783f7182e226425d85670a2613d260bc3f30986100c28484eb011200542d789e902fa178a603ca01116a301c26f87e70e5e1cd439987311172223444c88a90f4216a42618509056e1c9a60ac35500be010c1b1835d111a2244147832d02362dec0478508981f280445a8c0709be22743f38bf71162303c515c08100f628aa5fbc08100fe2fda607cc0f0c3e22a2607c8a10f3222e4351873117471d946044a01980e22743f38c0f11622804456876917461874454869d1142305c3cc8c14982f1e8c60ac8b9181b1cdc6044ba3980e28044568c0f1162137c44e8045101a1d743ab87a30ede22e44508569181a13645d185a90bfa177c39381e90306067a5d1cba311513036040807b086d2806022880d00c6011c34085ab0cba115400983d31401301e6038c1509be020403d806100c6303434086d707e6187c21b4c1580c2018c2d585a90dad303660688a907e6304e30f85dc981b018c60380610bce303436b4c118e561d12606c045101a0fcc2ee85e30c72067c0318047002605ec22a8662980f1a6c44e8c070d721adc45c88a9181a2282607c68b010201fc3d7862f0e0530362b4873718171d943c24c078d161a6c44e808100fe22b43b48c070c361afc38188b90f5e22d4450872f181315a43c24c078d16020403f806100c61b743d286310e053016261850698070d743c34c018c4217725ffc2ad137e0aaa3ebc7d700b92d361aa878e89bf) (ReplayFast.packedGroup 6 0x363416c82e511e1363646b82cf11b1362e17287489b13361c64b4cc9866e33226c3c7670eca248a6c2c767192d35166a28d8512aa15c44a34d858ad215ac4a24d4592da254c2b38960992f325c6a24d83841619826c0c5850b0e00326bfc497094210d26becd5707b6142a6bdc8dd0c2a24fa651c219194535e63a487471322185c471851311bd057641d896b10ee22cc4c388d30b2a164c0b0815d1aef12b425587ca884b109421486fc9aeb02d427d4d559aaa23526b9cd7311b20bbc45f4d7385b60b6445d4d718e8a1cbc39a891c9adf053c08d4d6d92ee185c4774d6b829205ba6b4c25504b2062a6b3c1cb0c05359648d892f1a82262a6b1c2190cfa197a6b0c06f093a357e3328a610435357631285fa9ab7324c3a24d5980ca01a42c54d57806600bc2854d559182350445f4d53894210525a3c5a50e6e2d1a6a8cd45192e350439b89149a9f0d741b4890a992f1e246a08c969a9b350448c8d4b96e2245a6a4c14f0231351e5aa88a49a8b247c55489089a87167c2e04c73804231ca6a0c73b17e934fe25286db0b1b01ac2c845898b1a01b42c44d3d80d201942c84d3b898e16dc3934d3982a6034a69bc3ef085d34d61f2842e9a2b346c68a4d3382a60352698c5b30bf534be30a861912e934b605484e9027613240904d2b8006001414c4d2992c614644654d27918e02d44874d1b9a36251c28b88c89a4b004c0c384550cc9348e2db85b900293486275813709cd347e06682be9a3b08a432f4d1b8a2614644624d19909a144c42c4d178bfa10843014d1592d6254428a88d29a2723ec47b85131209344614c802f00620b0a687c0330062180a436c5ab10da197c2f1887582f621d2561c6191585343630388e69a17244c17d88ca9a13131427584e908fe14e42ad8a6100a9341e2938d018c521d72664c287172f0b745cb4cc586ae0b441d14af98a4e2ab2530c65d045e199243ec73f10e121e60b282e9075121d6115819e90e30a341ab82d113e521b64dc85ab07ea115432e48698a2a27c2432c5b315f117c639b85f0802b20e400a48599042216242ac81f10a9214640c8850909b20a44264849907a2122422c83f1089210641a88409013205c4044805901e2012401c83110051ff641687fc8ff3204c3fc47ed903a1fb23f0c8250fc121861ba8a6080e3203403847df901a1f7a016c01d005921760108cc8901709246804039803a00e2038c80b00e1003600680708017002c0384009801201c200ac8750029216642e801490ab216400a485190a20052426c8650029212643c8014908b21f400a484190e20052404c84d002920164228014900721b400a47fd90d200523fcc84900291fb642a80148fc3218400a47df90820052033c067002901960328014806700cc00a403180620052016c02d002901a60348014805f00bc00a40418fda0102000c7ed000101763fe805c8f871ff43e147cd90061f323e0c8050f811f6e40287e08fb320243fc47d190121f7a02ec7db00b91f363ec805c80831f4402047c58f9a0102000c7c500011f0e3e180008f831f0400049db8b72276a5ffc73f17fd2be60068af8937f009c4df49b7805226da5dcc09517712c060198b0095f71ecc57d46838b561a0a61bc527186d2b063b38ac08be316942f84ca18e5e1d1a3afc3030ebd323e3038ca0990300cc6404c878c3e321a63cc291191d2ede1818cc496ff0bcc63c4b1b8c162eda584c7a516fd2bce3d68af295bb16d458449eb858e2c6a1ffc51315b9059e01989ea814301d40b34017802e028205dc027017506e601481b8836f00a40db43fd80560ff21f1c02b07fd006e00d83e2895f01e42574cc984563322682c7b11995340603f8d00978f14945e34b778f4a2dda5b9c62b16e52c460178b10882b00cc20a44b7810212da055c01f015509ee03f827a84f301fc13c427f80fe09fa140c07f050105ce03e8172807300b401c417580fa05d20b7c07d02dd270601989c081a300bc06840d3805e034a0ebc03103ad074601881d081ab00bc06a427d80fe09f20d2c021034905c603e817083ab00c40ea41d9806207620e9c03103a5068e01081a2834300840d0419f8042067a657c07d195d313e2398c4e9a07145c4f84d01845209f267fc28f193d33f60b282df074933ee01b80fa99f311442a34cf78826180a67ac67b0ef133ce228865c99e3129424b870099df14643a64ced88a216c4365865c99d700dc07e4ce98ae21e12656c2ff1959339e329854c99cb14645504ce3824e0f0a670c3e707bd1a0e341865d08e6177266fc14f065919f633e867f00a93376108832a8fa71f4c02e4cdb845e087266cc4a90b3115b62b687888f9f01043fe87ce99af15c466ac4bb09e9334e25c84f499a315a45b84ccf8c6e1d723dec7bd00012a6654c832a999b026c14f47f190121fc2665c3490ef11d7e320852d0ebd33260bd81a2998f00dc0794cc5806e330e29680fa998314b43ae4cbf8ad22fe265ec219065532ee201850a997319043ae4cb787ce1772328c2970ca132d61f085c699670b3c4d34cb18afa1e82657c143024e05ba656c6370eb132ae320875e9953113c1ef4ca788020f9c2194ca587e21772651c333065604ac4fb4a918d02197a347c68f15212ee604b8bb89943167439b86a30bd5327e0e382bc993b1cbc5b84c9b8c2a2db264cc9c70f0e)))) (q (q (ReplayFast.packedGroup 6 0x24da56dc2c7050e25b456d893705ea24446a08369055a15940568a0e95b725b4187835d066e1e1c64186ad1b512096585813f1b3e36c441288fd102e222447c856915b624046d38aa5954a23d256dc8d70986167c56d89050c2e1d1c3a28d8d05de144445e80c70a1628b41fb8b4f11fd2f4e26087c095b715a46dc8a46904b36c4585813f1b3e2f4c65f882515862294416895712e215a46d38aa512712b0e1728aba913b207c44a893d0ef21dec2b189d0904b367c412895712ea15a46bc4825958615a4412889d1b5a256a561cd9f158633246f08cc915b6377e28e8bce958733246f085e7148e18ec5614cbf97a636c46cf88851026238447485691b4e2a9446e4bd39b622c2c09f8d9f17a6239444288e1197e181452388ed0c12239c28d8bed145a37940a985b30b6a163c6ef87f8997f15a465f88ed0a3a2fe44738a731b6d32fe65f88e71b862a7c28c88bb1be7031c5164dc39b1a1d1a5e9cdb1161604fc2618bd31b8615942b4895712be167c28e8a470a0e18141fb8b4f1bb72fb44ac4dc397a6370c3028a4712ea34bc6648dda9b872f4c6cf8dc3032633245b487850d5a146c6ed8bcf177a25ea6edc4c30a3631946ed4def914e21ac3e54ddb916a250458a898697a7146c6ed86050c2e18445e9896f17da28b46f281530b6616d42c787fd1bbf35fc06080389b632c2c6d8813e81bb059406e4db1920e23bc4bb8ddf131637bc6d84df190f2331446a82fb123937be261851d0eae18143ad82c703260a1c2cf85c707c227642754ddf91de35b46edc2e50e8d2c2e09f8ddb161615946ef88e312d623ec1728bf797da2fda6f6c4c30a3e37ae06385089bbf2c2c2b28ddb027e377c2b488e111f2257c1728bed151e25626efcb0b0aca376c09f898b11de241c1728bed1bd52c2e6ed813f1616262c477890705ca377c6f5ca8f12fd377e47785a91bbe37926f4c51f09cd378e0c68b269bbf0b945664bf7951e2592585c13f1b3e377c6f185e70f121e14561835d0d361ab43458bf70df21bec6f482751bd631cc5854de39bbe179c6cf8de29bd716ac41a8b149bd3207c6e4893c9bbf367c5528dde9bcb2fb45168a77094a054c2c74ddf9bca367c3c2869b1bbe16a453b4de78bc2177411c819e9bbf20c4454893b162a2b0a585c9df1616377a6f2cd9f0c3e378e3188ac29bc336244a04ddf94761dfa6eec0c7057d376e6e9813e9bb309a443c4dc98d0237244ef87769baf06bc5a34dd5923a21f44a14dd38a3a2f926e4c6970b561de411b822d0bc6197c33183ed093e2c0a561c7890f0a0d746e48b710d5a25ea09fc13f1586374631a8a269b9f09a416e83a29b9b0da41564dc995b61a8c4c0893f116220e46d34adb906222a449d8da712f12b0e09f8ac3120e235c4828d1315b6363c3a44adb95b6240c6e3c619153d2b6e40b888916292b0e561898b12da23bc4a982e515b52b0e6a28d9f1586226441087890f0a0d744998da7129a2dc4356894f1b8a252a561cd451b3e371c5618dc89b9714a42164dc9902622142cd878906ba23746d388e90b4a2dc447388eb0c361a2c5424ac39a8a2b0a670c4c719c1371e1438d9f1586314c4704ac39b3e1e241ae8dc705ca1d243a38ac30a261814308896907e6259434585a90bb9371e3c289411b122dc4356898712fa3716345861b167b16a4542413f9a8a367c09f88fd12ee2cf46e1c9751af320b445287891a821e141ae891312720bd46d3875912e22dc435689730c4625ba59ecd5511c904fe09f8b3d12a2237c6aa88f6967b35e446b89051a262cf26bccd9f1af236cc4708d5512bd370639182be9b670a1c6294dad9b4e332449a4d798b3e36b4442881311da23a46d38d8f1af136b66648dad1aaa25026d6c59f1aaa362641e88b51b4e260a6aac2e51af104fe6a28d9f027e20844a988df113223dc66489331b4e25346a0878516e22434356894f05ea1fdc4a5413f9b3e04fc4b0882511c2227447c8cc9126a369c4ad8d410f0a2dc448786ad12ba0bd44ac87f78c461d6209fc13f0a221fdc47d8515117a36f46aa89068fef144425d8d9f1b5a14543fb88ef0f1235541ae8dc08fef0a1c6cf8d890fee36cc38f4d89999237046aacd9f061e36246da8d549b831d6c17a82fb118536b64b688291142238c66489371b4e259c3c28b710d5a25a45398964827f12ec6cf813f1b5936fe2958dbd85f61d6a6d9c59f1b6a36ca09fcd9f027e241c52f8889102e0da41ae88f111ea0bd46d387591b7224026ddc0ad057d36e63c28b710d5a240c31188fe93c704144f1413f9b3e04fc477888510261e241ae88dd1b4e23a458a8db796e223aa09fcd9f027e0a1c25d871f0b3e297c6d84db58a5636626d9c8cf1102203c6d3413f850e12ec6cf813f0e3d0f8e41f88b9130a369c4a1413f8b3e16842ce84bb1b3e13d427b813f1b5e0f8c6d8c83f117226146d387f79992250a247c527179d0f8e015836b0f0a123c3fb83e29b5f01e403a85989b5b20a445088e311f6332414389371b4e259c6d5c59f0e3d36a631189649b4f36742b185611b4b27446d1ca3b0ef1368644e800d0012002c3f04d9f8ece1db44b04d9d8eee1dec1a889d09b370a440e94d9986021d6a6cbca1107be120423f87769b2b23e42b388f69b272534364894a9b230cd46214d8f9b1e0bac17088d69b1f237417288f49b1b) (q (ReplayFast.packedGroup 6 0x27e18787671aca1e1409f878906ba25043d989870d4625f45b889830b6222d441e88ed0d36035c6848d1712be027c261872705260a447388d0e813f0b8c04f8c4301ae34543b3878910ee22cc3c289870d52393c41d836b0f7e154c0ae4d178b6213142ac87270a8e0a4c14884531a1d34262d88d090b12130c39382930522394c6874d098b6213142ac872705260a4468784530cca29842a6821b1cc6073c68b8d08954b398c2a6486d8ece09143c2869b0f120d741aa8d41027e0c3c55288d911ba1ecc4758b710d4623a447385b119ca22ec1798e771bda397c46f85130e8a181430985fb11ca1024340886c9cef204c73b8adb0b1139de2d88813110a13142ac8a410e4e0a4c14887f91ceb358422985911ce7053c2a64e718822143c15c86029cbf13142ac8547142e1c9c229809505221fe2729cd610822163c0a98a22954b0b9455b8aa495b7147c56d4aa5827e09145528ce505ca1d9c3c4835d06aa35041878e531bb6397c2c484c30a3e319456d82f31c222a3c49d4e5f8ece35043c4835d1bb60c3c2628559188e362c288851309ce13a472f83e5015202942bd8d571a920a442a687270b72313a233c59908ce1652737c1cf0c052a961728767048a1e2409f8ce5154a39b61728ab69cd737ac46640a19aee1efc05085530b2d399e0e482bc9cc704a404580aa9cbf24cc3d9894e954b2a9472f42458ece0a1c09f830f0aca15ac12288ed12a2398c3c38e671c3625043d989870d462fb44be4e69825213b2733c56912be15ac4a885650546234c1658e658a3e3992731c5650ad2257c2b5895106d20a8c1718287061e146c7324ddb92161ecc48c42459cc614442b48565050e0c3c6ed88e1048a39926edc56505ca1d1c3088e671bb63512733c287061e399272fc35d1cbd39962628559188e139c2748a170a8e026c094808b02320f4c239829f00da017c19a845713a21df272fc3691ca6397c3d989331bda353a731cd8b048a1d22730cded1265397e72989191bda253a707c78906ba24dc3d98e0f12d1397630f8a769cb70d541b4835d122224dc1798ad7818e2b5c6f54e598d021df272bc0a11aee166219fc6810bc5027e143833f013d383e30c8ca09483132c06382bf058631e414981cf1a22383c2088a409cab132c6f54e5391861ecc4684e518942391a727c36d06d626f26e6c28d1b993936294899a810b205c0428d129c970fcc2f14e498c0a185c30888fd167a23fa723c8890012003400588089c8b144c4a94adb8986031c16182bf05220a4c56d8d109c8735143c44e4187e62bf271fc4c309d538f62ce860b0b8d38ee00680091c6f002c3fc42459b1a0b9c12288ba897b002c42442a3923638dc46942458aca15ac6f688de810b031c5248245057d005e1518017010a12f427b4e398d5a25f271bc5650ad637b44a84e358a3a14ac4624e3387e61792718c3f309d92a962898a5887c7132c2928dea84cb0994371413f861e04fc1f18907102e22243b384c50ab232242b28aa51b5b15643bb877b098a36b46444e2f92061a8c47f4e2d92021a7c4814e2b8ef61de434b89fa9c5316a42ef4e27835e23c26fbc62514ed0f8e09f830f07c625b441488a111c61d9c26285591b6232244b5856505ca37da712c9690d3e259a711c35d1c3538862d585de9c3f060410d4a43855a1e240568a429c3b250c70dc33719f92f962968be49c3333244bb4e1792860d5c48e4e15866e0a7a709c29105262112708c0c71c19383e2658e09039a143c2bd8de09c1b148c705c40b0a1538260e684131bc1381e039807703c90916148829308063442121c243048a0772702c5230a11380e351893a9c0325cc34f89709bff24f434f893e98870cf40c88c429bfb14b45e7462f8c5e1d62645c9d1169316e4107865e82bf0cdc0af83a487c704fc5a487670ed623bc4c285590ef61ddc1f183350d020b746fc8976969304fc5a48c8a9bf705241e24de1801a002401846858b561a142f14db78b52186c2ef4c8b861e322c41f88b911de262c262855905ca1dec3bb8c89066a08ec6fc897715ea1a046f08352895b19c425686e0991713142ac8c471b6e322c17282dd116a25046c48af515f625d44c381931a5e2da2645cdb70ab21dec3bb823b066a1314623830f1bee15946458a170a8e011c031898d1bf213b44528681189d37de6db85590ef60cd43bb84c5188e0c3c3c4835d1bee37e46fd8af50d021a2c4568b71116137ee2628559188e22946d38afb12e22dc44b94df98326310a6fbc5590ef61ddc11d84c512820d4c09a8abd09d136b61a88a3b142212042a68dad09d936de2ac84c5188e221464485650f120d7446e8da715f636dc4744b49969204fa6fac5270eb52d261878b49117236c2644c77b19121dda6d2cd9d0aba157c6d24d9993a21de25a4c287061e15643bd8db11b322d226f0c12b026a15342768db9893a313a5a4c5590ef61ddc11d830f008622641a98b4914bd36c62ac877b0eee08ec2628c47191636a409a8055142215346d6c08b1a9136a626285591b3f149c2744d99866a147462e875b01360b1c14f4d798d3e309265fc93710fa2442585c2930e4d2b6e2858509082210342c7806b03a52b0e30e8afc904b14946cc413f827e367c585882511c6258c47d8adb158625aa56dc8e3114220a428e875b148e2b6c4b38da71992) (ReplayFast.packedGroup 6 0x843028c73105a185c76a4edd8e562aea76dc155029e0cba634c07118d20e446954eaf871e0e4c6954ead9d5a3abc0b84ed98092007c00e8ec49daf0b845314ed590263b4e13b81fe94871cec52145a784d2169a768c04b003a00840fd81ff049609f2767c1af0e7e17aa766c3030eb53b2e3cd85870b0a0e0c0384cc584d23312764c1930c2a3a5a763c52709d53b1607e80f9028a05c2761c023003a01344c6c433131a10da760c7a31be90ad615a86029d7f1c9475ec52718c93aee24e854c9d73007c00e816b018603ca75bc9f110093ad629088589d670b4c758c74113fd3abe0a3879c9d5b05240b84eab8e7a13e21ecc3d9092a1052754c3f907f61f5255fc7790eee177c09c8abe9d4f0d2c1a689df00aa12043bb4ea59b6215643bd877706960d3424080549d47043c2a64ea187a2105274fc22f06613a76196822d06653a6e30a8d429d331cb45b44e978b861c7414e4e9587160caa2a0c5410eda2492749c8a1001600244264e918b460a2438f4e8f9602141a746c5850da61e82745c14b01a13a262d985b51081027604e828b053d3a1e01b843293db16944f645d98bae17642424d5f8e46357a742c3ef1ca53a0e005800d005d3a0635b85fc9cff007c01184ee8aeb15d43c24e7d811202aa73dcccd09d139e630988e49cef1a8c7324e7584c20e8a739c23b06a539c630a8b6983262da2733c78516e21a8c4bc420184020c420f0c025005207844334e6580f201dc3744a538d2a294a730ce070326228a72fcb71130539762d586810042008c2f14e5b8056009c27c49d78b3e275a5fbc5a91cb90f8e17282dd12810a0619b8b94827f0a4473340859be2241c3b388fb027e0c3c04287b111ea0d7470c85650ad215ac47c87870f5e240c46b88f709961ec447a8269120e1a6c34f86a3120223fc2d88bf70e4e114422985a7117a0f8c29283970a12024406288091c8e061c0c1825d0cbe08d41404e1995aa23d22d3c2e902ca0e9a0d4c5a7035217aa042cdf1120a235c70c88fd0c2e0c3c72887470e8a0b1c6c682ef010a22f2728cd8f0e8d38666f8890511ae04fc1878e19058e363c6c682ef0f6622f448180851be2235c30c8744810b344c0428ded018e0dfc1be8e51149138666f8890711ae04fc4828e190ede39243a34e1991f61d9c1f98e5311ee15ac52f878506ba23d43d9890316e21a8c48088ff1bf31a0459ec61f16792bae293863507e62bac2f04df1802e04fc6fc896d11de1ec44a18e190f62250c19b88ef0f5e262413488791be22ab446a4df9802e23bc4c582e5027e396c3d98943066e37e44bb868b0e8e18143088b3d12fd04960b181250b29396e00b88ef13160b9455b89889caf0fcc729c4c30a36139a4ecc18d13b1393e28f84e89c6b13142ac84e8990713142ac899a802f04fc00b815d19052ab62968aac9907238c18787b10f5e24dc19b82dd1905383e239854c9b9f130c2628d449aef0fcc2754d659bda225a6aac0791aed342630e875c82bb005c3b38287027e05743d888dd06ba34242b285690ad6238446f84cb1c3622ec29283e311b20b245214d1781f203ec09781709a131ec446e8ad586ba2b52680c2fb191714b46804b89818e14945c44bf78cba1dbc2a349c58a422712436c59b0e3d05760ae813f002e1ebc3d88bf710da311e1ae8c43866e373a436c13f002e1ec43d78bf710da1d9c1878935118615a43c28c970d460bec683893a97ef1d9c4ae8b5b127d21b609f886d002d263624a84b690db1ec44c6886d1a9d26363b387890ad2388c49a486d8f5e1ec43b3835d126a207c49f856916e21e1449e869b0d4624ec68385b10ea617f415981cd0e4e34ec264803082bb05743b38787002e1d9c187869b10da13142ac8c470f12297c2b28e350a8e285c27484e708e60f4c73180a9014a263408c804500da01946458c4e90db156409f80170f621d9c06b8e1b0f12297c2b28adb1265057600b815d027d1e0e293899a82bb0d741aa8767061e2fdc0ae85650ad61e0c3d887671186398464c415d90da13142958c650f0a1a6c3d887af192e225449f82fb16e21a8c49e815d12752fde1ae8767061e035c43685650ad61ec4499855915b731747318a169483126c22b486d8ab21e1434d84c5188e1ec464b87af127e2dc4351893d127616c468b872705260a4442a8d6108a615340a78e6318ba16423f1ce730a8d19e633c85dc8fa3178c43a86628f9b134c585436d87ee2f221b5c61b0b521a2c2ef40a19306167c4ba409f8942163a00bc287002e238c4b582e5013e159405088c906d635146f6851f1222396c2618509015a0ab21b5c8c90aca238c1728287061e39944718d8b0ab213144ce8d54814315944b582e501422fdc6a24245852206462dc87268143035c4b584c50ab2152473184e90a222a8204fc96b11c60b943b38e0f027d005e3b3813f061e09143c4878506aa0db41b5835d0d3621b4476883b107a22d443b88b31aca25043d9898716e21aa435189831c9e25f42d8809f11a60bcc0ae895f15b6254425d8c43002e1444050822513be064439284c9098e0af40e6884883231c9c273829305220f9442440a18f9a1f8c05040178ece1e243c286a91c9e1f441438a41067a064400b4c438aaa04042994a4186da0dac3e687e306ba395a0aec5b1098a15645208d170e4e0a4c1488e751a1d))) (q (ReplayFast.packedGroup 6 0x8c01086330bc9057640c804d107e1cec0038005000605744028ce510512b86011801f157b15641d8c4c509d9057640c82cf0e56013441f8007000a000c17e815d002a2bfc650415d82ba0d2400e8005004209dc76983ad03ea189c1bb81d8875b1ecc570415d9032013440e83ad0762203c0038005000621240028003000e2024167872b107e0da4146873b003e0074414815d05fa0ab40568abd01f10ec60038005000621241d8882894bb188457e43b1907e1cec00380050006339440443ad80060014003804d107e206440483b1059a0eb4406c85909ab14741dac4c318c90ec63d8880f0a5a0eaa1d6c81d06d20a3475843ab803e00740018301104a03f407c816b01a9013602687a70f362cc4001804d18ee34cc40c83ab14ba20f4002800710120b344078aeb0f4e3ba44098a51058e0074010838303b20ed40fa43ab903201345988c771042000c69987a70aca001c002880d10922d8425c879b1a323adc00f801d07561dec26a80f9076203d21d5c01f003a0eb41d580f2901b0014001800710120a1463b88210f4e1e6c1aa8eb1101931de3d38eca96c32064598804d000a000c00388090e561cd414287a717861c9c3cd859b06f60e0c1c2881d00e216142c088210fc21db46294b31809a13ca406cdb5101d13ce3d38798809b205c40c8007000a000c279880d16c2212439a838500da0134167872b18ee21642c3879d0f5a005425b874700460074302860d166220c263bc007000a000c40c84f3101a2d84424806b003a008463b860515fe20e435f880303b21844409827703f12bfe30280230042184c3068afe995b2bf44184c77800a001c0018b61109213c468c872b059e1cd43a54b61870a001c00280030f561e742b2858702a60524414882115d621a44024b298c2a3a62575c01f003a0c04079480d89e620341c28ebe901b001c00280030b06161c74744f3903213cc03786c704aa0e0c36886d516c220340038003000a200c00a881915d6212452e860d09721c2c5948c6495d7007c0108aea901b20d43d38cad0e421e747788ed7000e000c00288031786203463b883d1dda31946d8851d0b1531de0038005000631dc4044cad800e000c00288030f4e20d47788ed70d361cfc2d28023000e001400180210bc220243028c77107a32b47734c778e7e1cac63a4b61903213cc3688835000e000c00286d510061b1c026804b105a16ec34c8b611dde31dc69588489ddf13cc36a80070da201bc00285bb1ddd3bc65e18007000a000c3b58eed0fd93bbe77784c50986162a777cbc30e4d2d865e184b90e4d263e39f82d9156d13ce40c8071094a128c24c86d30d9e263c003800500062d8441a87a71dae13cc4044b61804600745b044f3800e000c00288030b4a1e7439f869b000e001400183551dde204c656884914ba1cac15685e90e9602b427985110a1a2162777c73f035e3ba41554eed86f63bae1a4832a9dd30b2c40b4ee7943a1fe2747c7e1097620824c7c0710d9e20d400286d3000e000c401849f0946129440c8049105a263c41e87ab18ee1e74747837b023131de3d5879d06f62074146876b18ee1cb440b498f80e212944c78ebe9a571e9c40c8007000a000c76b8d2b0ed6332c3f64ed7850a205a75fc7a70f39263e03886cf009a012c3698007000a20b441a80031006127c25184a510322034024837b0f2620744c7828d0ed634ac747c4b9101a001c00280030a9e1f8425d88591d1e143c28f80d09a571ca463b4c73858e07d2594c51116512f0e76b8bc298d3093c13d415f86b6057a5e1c007000a000c75f884918e62144404872b17861d34634874498e7001c00280031d7e212439a8d2b18e53b963d38b009dc30bf46b54edf863a086a695c007000a000c75f884914bb0b3c40b45798af22972634c0050006001c4048ebf10920b9440982e7101e3b8442a82c70e5e1cc4399883f1062216469581c7018e0b0a608c1c306fa0b0a5e1c007000a000c5e180151d7e212439186050c2631a25e1c007000a000c75f88491dbe2f0c60887b3103e3b5c77087489dc721441ae828f0fd93b86003800500063afc42482e1102d3b5e3928023003e3b5a757c2170cbd30465e18007000a000c75f88490e5e1e9441f4bc3800e00140018ebf109230445e18eaf0e5e1cd441f885105621e6a757cc11058e31ce3928023003e31ca5e1cc11058e001c00280031d7e21243928023003e2f0c41f872f18e73b5c7574c038ece300a5e1cc11058e3b7c003800500063afc42487230046008435f88030e6231cc2f18bc3105931ce0038003000a1afc4018ebf10921cc476f87230dd61bbc639882d0c121d2c011801d0a2210da76fc007000a000c75f88490e46008c0108729105a1a2c2f14ed78a2213aa76ac6b71bed3abe003800500063afc42487230e921d34394860518d331cc4164c11800a001c001880918d220fc75788551daa3afc424872f0e4a31942888c109d5f001c00280031d7e2124397872518ca144476b4c699dbe3abc6348edf1a56207c0018007000a3afc42488090d8a1e642c2882907fe208276fc01f0e4a000c003800518ca144475f884910121cac00e879b0f3a1afc36386c51052200c03887310292054c079880505ce2c7442a8ed5143534ae1bd83811a553b4e00e80211da53b56003800500063afc4248723003a) (q (ReplayFast.packedGroup 6 0xa643f688090ee615444268b1510aa1c9401780330562143c6ab8a490aca14445c188048563000c3f0876d109a0a0c42c8d59097631245d582b11006169439e871f07fe1cb4424862f0ff920863a682c710421d1439588089043000c3928723006200bc01987350e5e1cc43998851108a200c42c82c30c061e5c287404d8006013240fc4e509c210ba40bc22b0435036e00180da902717fc401480f859e2b121dac5b10d92180a121c2c70e99036e34d86a31a1e200a026c5111a321c946ab4049835a090c2f5401d85e20dd467f400785e20b0a002c0b501b5000e00e8511000e001400183b51a322084024804d107901262888007000a000c68c804910790136288804d1052145440782fb1db11d562d886cd1d5d007600e881684c71b243cd40238f4a1e6a010c26310f100760018007000a0084416872d003a20c440980230eaa149c3148ec28eab149c0ae46238296034a26ac14b023501c62b88b708047212452c8c62803f185c3a6401d9052000c0038005107e13143f0801f009a01c417d880509721354410873d0c46207c0b28567003e008c00e84f50b320fdc254842f0eaa10c241fcebd00e120763968cc889ab1354038c021105a001c002800300e1188e010882d003e0134003800500060bd4038cb3f1091012e06782c4803f007c4098021105a001c002800310121cb4038883f009634ac54e88488097007c038883f004220b40028003000e2024396804d103a20f431486410f62200c3ad87370a4214b40428d330fda012c52d4071809a2f0c1c08bf300e2054c15f4071809a2f0c1c08bf30f4e0af43cd825900e1051625d8c648097013402580050006034c15d806b028a074c1e3862304f534ce0268bc300060af4160837f01a531962b884f6903b204c302874c803f20a400380050006207c40e8c65107e007c40284d5104205942b585950aa2149c73f4c659d82207252bc76514ad20760038003000a21240038003000a2074631c8590986146c6324c498f4a1e7240ec021105a0014001800710121cb452c8813800e00140018c491092202440982e1103d204e0038005000631244248021105a204c59f880290270b1c003800500063124424880905ca204c63182e7101e00844168729009a2f0c64f8381103931261638007000a000c404801f100a0b7c42a8527009120d625d8c48809328c4026401f809a012400f801d1b7e14ac07e80f9028a1ec40b8481d907e01341ba881d0ece20a40028003000e202441a8df080e312940384d2b8f621d6252ac5650f3920d60268eb917860124003800500060d541c0837506fa20fc08c80710f12297c3c3856910b21f840638a55058220d40e386ad1005318e0268bc30e621cbc418883f0702327a570c547094a1972561c24d04f920e617986f7818e296a010c02300421bdc41e8ac310721a2c6314ac3800e000c00286f7107a2b0c4018e5d106a008c01086df0d3a34ac2f286671a661d643d8881f1da22b82699c021004634ac2f286671cba20d40038003000a1bdc41e8ac310061a7402682f905ea1fe440c881e9a571bdc31a883c96c309a43744aff8e6e0212575c25703a52b0e011802115852b863fc881984d2183c37146f7800e001400186f70ff220645b08023003e001c00280030e9a144471f8d1894bb1eb4570481985ca205a37bc007000a000c52e88030e62202439586f710aa2064575801515fe1d12575c04d05e218cc7694ae187021e6a40cc511076a001c00280031a311bde0028003000e20243958a5d10061cc402682e10e92144437b82f7100a145c40c46f7800a000c00388090e562974401873105c21d242888023003a00845708aeb0c6607fc37b843695c30014001800710121cac52e880305c226c400a4a5d8046008452e433f8b560cfa026c04d102d29ce2b28aa890330ed442c415d8f5e29ca026c15d1032013440f8d33107e0d8c570415d8a223adc410804d103e20643a082c9000e00140018eb502ba34aa570c8191d6e20843a0815d101e0a14026881f0592012400f801d055a02b407a815902e2051c0a18ae09a67206475b88210e820574407804d103e0b240038005000634cc288852b1d6934ce0018007000a3adc41088291a66212439585131dd134ce75b815d101e0134024801f003a000c3d18ead01ea035469981510f393ba6026881f10323adc410874105921d2275bc15d1d6e203a570c04d103e20641648bc3000e001400183a516560cd45704ee78eca15a45544ed78a3e38fa765c6270bf92ce614282c916713afe10b83329d6f147c1da4eb594c6212274cc25b07393a3e10b838d0665340e3a0828505920d8405c82ac96570b241ab8b2a995b1a7c6054ae1865a1fb2406c5bf0e8d05764148007000a000c0ae884910321cd467243ab8ace340a0aec003000e001440688291032001c00280030e82145405a8ae117e21f82026c003000a001c0ae883d0f62013441f88190046007c4148e8f0756201427584c3104214546564e8f9052001400180071d6a14446568d2b8a5a203a656c56b0e76001c0028003016a2b845fd87e08ec31ed431d876082bb057440b4b3183a2180a0aec819009a20fc0ae8b3098ef1ac43e94b618046008463b4b31800e001400187f916c220b40118021166231de302861119592d8630b8b31859e1cac39d874695d7) (ReplayFast.packedGroup 6 0xfdc56946dd8f7622d42d488a90e6216ac456859b010201fc03d86dd0e8a144421b84350ba20fdc2f4869b0d3a2c8a36ec5a9115216ac3dd88b5010201fc03080630c1a22c4584868b0db93c1608b83309dfb1c842744c218b623082738c4ed011615225e8c72305e20afa3ddc527010201fc03d806100be01140318efd11623c2c45287bb0b6216d431488ad086a391c0d185f70e5a07e473888848f77137c77e88b11e0a22a43d188b90f761cdc5e84f0b8e42137c3c14efd8f5e3c1236ec6dd0df92f465e88b710f0a22b43b38f0b11211eee390806100be018c02385651dfa226445085070a1215a43dd83db1b42115c2a485b9011e1f7a785c5b111521cdc2dc85b70fbe1c8c390806100be018c3c2878d0eca0d546d0811717de1532784c3630f191eee39087ba9e0f045c2a64f058eae18d4452806300c2017c3ab8a6909be1ddc3338045008e1a642d88e471152190458d8884986b024c06a4b0f986a2c3a781c07f00f6071c17b81fc9dff0a3c69d872709921f7a619c0fd01f6022406a4b0f986622a43998eff114a1ca47818605161d3c0e6198eff114a1ca4454873309e2020403d8435086e0f443a48f0180fe01f403d806100be018c1638b21110203ec07e808901aa1f7c0e68e4703fa0b944424eff986622a430f8a2a986730cc61ac513114130ce77e84f1186a1ccc59f8745114a1c2c61f83f318653bf62b588a0986b179c61a4efb8e522c3e278807f00fa01ec030805f00c61d1c3a282c70a2e220407e80fb014a391c06a82e105ca2254442862d161d3be621a8ea1086d3bde13b86fa9deb0d444104ef385f21d62778c9091262375c4954aeb85822bac15f4eef8e6e302a776c2190cc535c63098d709dd300e42184ee38e460cac6b7c333025635ba76fc4c30a3a139a76cc06f04a2095c33287a108ee15f422a4ed3890604e402a4bd3897e2f4a768c40b145a37dc3008d31018216d40184ec386961de2760c77b0eee0d345364ebd8c4e3aee0e285fc9d7310142ff4eb78b0e3ad61c2879c9d5f1e9c36a83830f353ab63d58a509d4f22340058009001a2142752cbed145a054c0684e838f6609dc3814e7f8bfa17ec20281cd006539762628ebb142d38fe0498d389c572204005800d00122012704c28505920aaa1ecc43707b210ca6f8c1350155378634e89009b93253c4908c43126536b646b88ff11e223d443e88f29b4f0114021838107160d4a6d2c2670f95000e0018ea49b47000c7534d9d80063a0a529c00314a536660018d989afb000c6d34abf80062afa644c0031911358e0018e2a9ab3000c6d24d578006382269ec0031bc134ce0018dac9a23000c6ce4d0f80063722674c0031ac5328e0018ca280cf000c0334c65800634f2032c00300c900be001802e98c7000c6884069800601a2018c00300612c560018d568067000c0194b138006343a57dc0031af9277e00189de8d1f000c347467d800619f257ac003162529b60018a6c9477000c58a49fb80062bd24fcc003147527de0018afa93eb000c4fd4659800619624e8c00313e901560018054907f000c4fb482180062742158c00313f1036e09c812d065d013600188210ffa00c40198723009a17fc40180db0a4e21242888b3e809b036c29388490c0a013206dc00310421ff415880db0e4a00cc01687df09d2139c1f0848118ca29b44e88015107e21043bd8c63086a33a4599884899d3000c032802f005a1ec43a9817101f602aa632c00301b61c9415884e7090220841f084e90ffa199c019802d026a20243bd8c63086a181439685c1172216743fc862d1005318e00180db00d21bd425b482185621c9441087831091208615880db0d1600544098725133614444104c2f8eca33a241fc23b0e4a1a6464683ef107b139c27688318a5202aa158c00301b61f7c3b78775162600544188003109a036c3b787df0eea2c4c00a8559005e00cc5118d590fc221642b385631b3221043b4806700d2149c5e788030dae1cf44f08e671089036e158801501b620c64248813009b0134410462f8a5203d206dc62f01b62162317c0030e4a20f206dc00301b6158c03287df0ac218bc0b88855109a01a415884b70ab21f842a8802f006600b42b3881f0a4e03d46178804905314542ca462f80061ec46d140db8562005439187770efa20a442a88310fc220fc3d18845109a036c3178c278eca15a43c5483f8efa1ddc414885505620054424883f0a22204c4104bc388e6115254ec22d1dbd2866119827c9027000c3918031006618143068812907f1c9450c84e89063000c032877d10621ddc41482b1002a1c8c41f87a30f222124687804d100618344104a19866a0a0c04d88090e560b8414f483f80061c9403280690f6e164441ec51d1aad20a600183af07760d2468842b180060194017803300d21f7c58a8855109a0ac43bb877d16ae1ebc19a8845109218bc41488310b22292440282ed184d20c63928549143220b609581189053000c3ef8b1510aa2114317872f109a30743f0462f86c63b8a158c003109a1f7c58a88550e4a0194017803300d215641588b1316b21ebc2c788490a1e21641ff88088563000c03485590fc21f7c4ef884d162a21543928065005e00cc1a587ed0eda0ac4422858f06ba143c52f88588563000c03485610ab2115439187df13be08b433188410696))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc4588b9d16e7173418e88b913de22c45f18b730c52225444285fd04d2185434d86c9115a2f1633486e296170c7445c8b0b05af0b4c16b82db112a221475688b49617069c5854bbd8e821cd47888898973b2b9445a4b9b863a2d7c45c4b0b863a22e458588b516bf149c5a9c62916831e8c3ab4b0b8b9a0c7445c89ef11622284572c51916d527be35f8ae4892302b405a8a2d11310c76031806100be391c24888b50e5e22843948ce511020c743a28747135f14442898b5f11310c7624888b5063a22542de80450c0a185c44282fd1e1e2d4a4d1c0110155124626f831d112a149c24888a9134622c435187b1145e22344d78a4718ba3b7c3ad8bd50836288a4d7c8a90a4e2e6c5cf49a38f6a2ef461b44918a4e0c7444a88a1010201ec5ce8d070c52226417a8301086a15ac39c888d11020fdc28a8d74863b268c18e849111322f1c26f804318ba02ac26185cd1615124639c84f1134626bc34d831d0f022d045b984910b9a18a44f78e7e968322a461b8c06934722d4394872f134622a430487ba934722d43978729135e1a6c18e89a30f752a1e45085191be622024d1c5cd0c0a185c4d149af863a22845438605135e22645a088b50e52185c3048513110a22a47818efa96830c7454389af11321ce4450856b0f022d045b98491178a1e125a0c31d150e18142de8045168126be30285bd008a26bc45a8f13168322a4305888505f22d04787cf0f03453c4e4d78f11973a22d24d7c6050b9a185c3048885135e22a2543ca870e5e1cdc39c88b511522e7444c4a87950e2e4a5d4c59d0bd52a1e543835d11220c741aa85bd051e173439388a100c2017c0318f1111322ea42658f129e230a3c3c088a10b9a018402f804500c615ac3c287650ec636844568f1104320ccc2a2866313b619ec36d8b73039a3c560d2818a9e2730246d04bc58b9a018402f80630eca1c9c2628da0950f22845438bc506392ea62e6806100be018c3b38ba8978b1734030805f00c61e1c6018ba98eca22446d084cb18592e4e45a87290f7722843a387450a22144c3dd488985d62aea248c06100be018c14788911c8e1cb4042431d911a1cec444888505a20c744ee88a909222e4a50ec6730f91277639d859d0c162872248c31d111a0d8c39d88a1173a2a1a18ec4df111a018402f88a10b9a018c7738da1063a1c5c2cf8aab155222b444c85650996151c2a4845309221c9a18ec9dd1152017c0308063114222347738da10d362f145d488b10d3e22b426f888d1112221439d80610f02017c2e680631c8e1cb4042819311223c5432f877d04320c747894f15910a2ea445886151e17199c2e14bc5911a1cec444888505a22e4e45a8abb8e522aea4eec88d0e761a6c444888505a21a8c4588b930f5e27724ffc69f1935277678588b4911322344ee88b1178a22d431e89ff11113c4e3938f1189a613443ef49ff8e760d8c4ff4f0f80fe01ec0ff817903f93c360ff81fd02f2068a5e2cbc50d362774458888d0e760b54785c729114217343a387490c12144c4548df711312f164ee88b11e1622d444682d50e521cec1b1806100be22842e6806313aa1e346058c030eca15942b588ad1122368426f867b1132132c2a3854908a6045c3ef82190cbe1adc5e24f0b93ba22c4446873b06c6137c60588ad0f5e2c8633d877693ff137c03f807b0e5a0b241428e0913fe069c44c81f913b231724ffc07f00f60b241428e0913fe069c440830303f92a1e543889893bb223439d8b2113ba22d2780c62b03b207d2590c4df111a0d8c2e6806100be010c03185270c82391c3ae82c9050a0c0c4408b211132130c62e80ab011a1c9a590c73b13fd2c7e58f8b209df729644404da580c6011c26284c9098e11544ed87de94b30bb452c4d9b84c23692639c2bf1b360b0a5d3c08100fe1afc5d34c158c3a1d625ddc4d10e4d2ed61788c9e940f134c5034b8194b21d14590860d1151124604a8bb5052a1f7a245c48b09221b825a2c4530a8d2c8e3098ca0935b18844d64b09831a0a6a4d1ca7f11091eee16a8b8105da305444c47018e521d2236ec3db082917363dd88b50b9a229439484df0e42018402f80630dba0f5458484e913461c042d885b911521f7c30480a51102391c587c2e70e8d288616281ef057d268e39084df161213a43dd88b50e621ccc4548899134602245164701915a2c242e687bb116a2294040807b14422264587843507ee102c45486090e0222c434e85ec8e032c24040807b086a102c45483f70b9a22943dd88b50c12166c040807f169e17a445c869b0f4a1c02587ca2111321c8426f8b0909d21b741ea86050836288c04489a30fbe05fc0c28bbb0c7e221436e83e10f7622d42e688a50e52166c5a285c694432c2436e83d507c21eec45a85cd114a1ca426f859b161e22e459b8a21164616ec0bf8185177630865d08b569777173445287bb116a01fc03d88b10c8631cc4d34b238b9a22943dd88b516122c3c45c8b371df528863dd88b516122c3c45c84f10b9a1b741ea88a5173e288478089a711612c262e686dd0f7622d445287290a2210a428d8529113222043998c450c1222a45908a5895a7394c20a46dd8b9a137c39084ed114a139c5aa87bb116a144461045cd8f7622d45dd87bb116a16a445487310b5622b42cd808100f61b7430285cd0e8a1444318842f1162) (q (ReplayFast.packedGroup 6 0x3672670c59d19c130c62ce8c309a3f240c6f088fe99c317a4305860711d5332620e841f0909330e2498471096d05ce0b88173025e00dc07c4c998eda1c7a63fc391187130ee2c286cf0f3130e6368879a986f096c36b4c3582a22702608c03703fd303e01b81fc980f096402f4be3819e142202fc04300bd2f6602185871b02002c0048ea7006200bc1624bbd8e5a2ef25d7c1db175d2f563348e9a979b1cdc5cf4b4f859a2d3a58fc737163d2f061498d1e977f010c0948054977b0b747644baf8f0202125d3c02b1d51005e3c08016973f1d8c5fc4b9d8a322e0a5cdc7671a992e5e1728edc97271c8c6924b8b905e37ba5c0c30f1b092dde3b38c9896d31cac63f4b558e5e1e12558c73b15612d3e3a08c3a96971cac4074b378e5a3a4259ac4a51ac12c7e2d28b4e95f71c8457d4b198d5a3bba58bc6c31d79295e39c8a5696171ce40a24aed8b6a359a54ec7671a8129d62dc8eec94570bc460848b1851e3a52454c5ad19c122961288e1e9143061c54e481782f6205a44cc08f1d1522562d88e88910b10cc24a84369103010c0058009001a200a3d4c7150e0a2e5a381c0430016002400688548c472bb40f744df811e188a0f7c043001200340058b1280ff23b40e3897c80c70bec17b88df0e6623b2030c04314e9017e0058d3c8087010c45281ef00fe018c030805f1c8e228426f83ff1131173617d8aac80ff010c452807f03dd02061a4877a80ff018c030805f1c8e010c452872b00fe221431c8a2b09be14a42e68511113222043d48733170222c203fc8a900c6018402f8e4705ca225402188a500fe22c430c8ac9145501fe040807f0f521ecc38148a980c6018402f8e4705ca1cac02188a50c62187c45888a90e622ada26fc4df0086395c4524ae982ca0012569c1a714c9173602188a50b9a2a12562c2c917b12ad60d78e08950f0a5439349eb89861c9a4d7c72b1c8d22e63958d8a916b0a3c1c582bc915b15ac27d4891818e0bcc639488d801e02aa3d4c0430d162292375c403085d18de1f684ec862f18dc18b431d98ba022450743178a560b5e181875c83df303c45a407d8306074203dc1830e4d011e3d58db480870b5c18e88b90f460b5c18e88b9008e2efc3d488a916ee010c2e68727179a07bc440807d00f6017c3758317110a182c58c8dbd186a03d2375c2d7063a22e40238bbf16ee137c3bb80430b9a1c9c02f806316aa1d5c26286eb1739011e031806100be22c472384df0ef60cd40238bcd062e22140c98615111a0b1c74b488d85ae07bc55a8880862f0b5c0f7875f1101011e26f86670eee0b5c18e87a3117101161eb8d5e80870c7445c82d703de22043d180431b6a2252021c2d709be0c7445c87a30ef61ddc333806300c2017c723888d0b7a01140218047073e0d4c14a8317034622444428b1b11521ea4131869891230b5c0f7888100fe01ec03083031e0207fa446c2d7179a07bc440831d117216f403f807b008a2f8c17d8291112a068c44682b903ea2244442488d85ae07bc440807d00f6330a16bc8b505ae1cd4446873311321cc44548a8713d6090c0f78881116a0b5c39a888d0e662264063807d00f62eba16bc06300c2017c72382d713d622d45e688a10e8a26bc4d347bb8a5213a216bc8b1063a22e416b87ad112a2f3445a89eb115a1eea540c2190cbd22b6540831d11720b5c3d6889513d622d439a87310e6622344548899150e189c4564a81863a22e416b87ad112a27ac45a81ef11022a0439a87310e66223445488991e062a1c4564a81863a22e416b87ad112a2e4c4f5c8b5063a2cdc45c42d7916a0c7445c8b3705ad22b6574888485af22d4031806100be391c16b888503260c7445c89eb09be2f343bb877b0cce0cd474b42d7863a22e4031806100be391c4f58bcd03de220416b82f711590b5e18e88b900c6018402f8e4713d60b5c5e688ad063a22e458b85bd09be17340228043008e1ddc3bd86991b4e0d4c1478eff146f06fc15e48ad958a2232380c35716950b5e16b88a9063a2f0445c42d78bce1c020f7c1ef11620b5c380c31d11721e9426f87770cce22a43808b350a4e22d4394860914291c06380831d11721e9426f87770cce22a42ce808100f630e421b8b9f116a0f845c587290b811c062de84df063a22e45bb87010f4a1ddc33388a90b3a020403d80630c0a18ec45a8729142a170459a83e115a610ba248c63b187107be16b88a90c0e0c7445c84df092222d43d187770cce0b5c454859d00c2017c0318e470e5a2c6c50a85c1110a063454088ad05f207ba456c07f00f619040fc41ef87c20b5c040807b00c2018c0ec81ef00261d5c29084150861124616b88a91142146459f42d780c2017c0318b9b116a1ca424888ad05ae2c7c0e388850c2e391c0c9859f063a22e4040807f16d2170c45886670d7e189437e4701898e0f945d342d7973622d4446831d11720b5c5de88a10a321c023efc285055d124626f80d70086124400884c707ca02ac2764491863a22e43648b0b0b9a018402f8063008e124450484c31b4a131426484550b161f7c33287990f42060458f87a7072912461418a37111a2ef416b8491055d2f1e2938b40974f139c6a384ec973b162c3cc47a98f522e9a448c06100be018c1478e47199222425b9c38116092c2e0d38b0b111a2c7e5b988b5163e22842e6831d1172) (ReplayFast.packedGroup 6 0x324c0e6894a96b71db43978b5a9677130c51d8933098a251426a89210eda2d5c4a9872f06ba29165228946901b0a1c1708b27101a1c7a4d5c9530e5e02122ebc4c309aa248426484c710b226ac47b819911be0b940c68f470336277c39087250bae36443be45d791ee066446f82e502f21d0c34585d7129e26c44a585fd0bfe2cec3978c9312a6059c1c98c79057a054c0618ee506192cee46f8e6d129d26ae7a384c3098a251426a89210eda12e447b82871356392c340894d1676252c3988c749677130c4d58e4b0d16253c34b8f4709aa132426388590e4a1c8459d818b0382073446f8d8d19262ada59dc1811676087a725c7210efa13642f14b3b9ad23a224d5c4c309aa248447b8f470992131c42c87250e423d24027813906a224cc1708f4b129e26ac72586810ee22cec78f894b1e9a062c10f82531e9e328665089529e9f1b543cd4f4d85c2070414088de967724841aa835d06ae254c486879b0f3a35a4252821f16761b5a725c7211c953d2e3458db716ae177c4a589530c661cdc00b4f498e42294c7254f4789863d1a26ac4c309aa3d1e39588f6868f0d1c1a280549e8b187c3114f438e42178c1fa84d91e831df479fc34d1e7b0d2c02a4f3b8ef61ddc799c34d14a52a463908a9093571c844d54ec188761f2a6b7cb1715ea32061a589de962f1e9476044d59e661d0c26184c9098e216426287250e4235bc3028f3d129613544868c930e92144479c85fd0bfe32042518f3b1292269c55d894f11be2c5c35b800b08ba3cfc0c5820d1e820cb4083805507de12d421b80371a293d061a68a6d13be1ddc02a8cc90de60fbc21b4f3f831a05ec19588f7066a0a144e64f3b9ade18142618f3d12961c8479c84c7190213546498f330992216439283f3167a17840bd819906560ccc46f812b156e1a3c4a74f3989863cf44a586050992131c42c872102f2070446f861713522522640c355098613546498d6f1e7a252c30284c5128a1c842fe85ff0d3627041c789530eca1e1a26ac4c31ade3cf44a586050992131c42c8721039a2d942fe8c811ade181426184c9098e216479e894b16ca1c840e685fd09463ccc3a184c50e4a31e479d89530e5e1d2479c817b06560ccc09584d49e73130c39287211ad23ce279ec6050986132426388590e42184430488df129206644d44f3b8c0a130c26484c710b21c943908c79039a2d942fe86bf02ce253c0a58613066625240bd89a89adf3ccc3a184c30992131c42c84c50e4a1d1c3a6872f0e62324c4a9894b071631e40e68d6f1e6e3ce669280c31a293cde39086d30f4212843014d6f8716084c7488d6f11613cce2618f331e6b243416788f69e670b1c26184c9098e216439288f705ca0b8446f8933037e0dd415e47e786ba295a04bc52909ce0fbc2748bbf012e0f94404899b11fa02a4479811f1a8204646a48c8900da151c62785b91042083c3be865f069e1a6c47a87e7120a283c3d188f7120e1ce460147e78d3614a43a187291e66241c35c86c90a1223fc4d08d130fcd3cce3978c029e63046c02a814d1e5f0d2c106832a812f025c796c0a50f753bd677a88e50c2225ba77ac6090c2e239a021c0431de93b4e0218ed29dd3010c7744ec180863b02772c0431dc9000e02180029b47010c6d14d9d80863672529c04314a536660218d989afb010c6be4abf80862afa644c0431911358e0218d629b63010c6d84d578086355a699c0431a6534460218d109a1f010c6874ce9808633a2651c0431945002e021800a8013010c004400d808600326c0c0431b011a3e021868e9903010c640467d808619f2625c04318952bd60218af494db010c5364a3b808628ea4fdc04313f52c060218b0093f3010c4fc49f7808627da0b3c04302cd1966021865893a3010c4e84039808600e24e0c043138101560218054907f010c41f482180862082158c04305612a3e3988a8e99971e9c6654f2b8c4a1b04794c4090c013c9e021805f0012003400580330c013c962ce86090b812e1e17b8b869e4719ec33049f5808627d2790c2ed0a2e1d3278fc72b05c226c278ec23703453c6e17b8ddc897b010c00684bc98af010c2c0858318ad3c660218f190b0e16140044f198086161c2c2800b1b02212278bc79b180e0b124efc04313bd3c4e4c48363127d306e386870518353c46382870714d53c3e0218629086210b429680389e070d543d04e3b80861e6c3cc8a7b02aa0e4471d4f018086208432f4e378086003471b4c3580860b042ff8c350bf9272e39889ca9dff02240684cdf82aa337a5d9c60b0b3a1cb45d94efb84b20742777c7190ad627c2776c5671739086e331865d04aa086a76ec0430016002400687ec9d7b197475e86609d930d5c16a8bfe9d7b16e4129821a9ab3010c3d88d589d5b010c1f9899b0bba1784690848304720152754c2ff14713a6e24d83d708a928963168a249d2f03341624e95833235a2748c6d50f4135060a58d409c3f055470f4e8b8c3617f2744c61f0bf9387e0a685489be7101c2834def8d5a2402607c63f181d378616d88f093771cd44dd4dbd87260e447234da78d8a1e626d2c3850706391a6c5cd431201361606580649aeb02f40324d6791e60a344784d6188ea115a6afc9270326236a6a6c1510729351e2a78547025a04626a0c08f023134f6021879d186a1e62692c0430012))) (q (ReplayFast.packedGroup 6 0x215428882e10e993e361c88f631ada1e5c261850e9f07071c39182930522382c30186d505220a4c39181c70c0635b47a8804c9eff071c15c873311ee3dfc39182930522202420886030daa35b47a84f7f85721ccc47b81c713d6012c2da85b3108a20241c88f631eea161c5724f7d801a10347a84f799c3623327bbc2930722070c74b4f73872603241624f298da63ca27b7c3931d97030c1614e138d7e3b2a705c411006535b60678f5495cb3dd42c28008908b012c1628e971eaa3d647c7802e80970e4c02542b98e5e1ccc4a984c30e5e241c398897f0e66254c6b6894305c23dbc70580c7019e033446a82b9039e07346ab805f108a141c572896c8573382c397873112fe1ccc4a980cd1eb2031c7b78d6d0e86102c51285070bfe180c18686251c260ae415e4e0b8e5e1cc44bf873312a6382c7b7c72f0e66254c7b785011eed3dbe39787311efd384e7bc8f7c935b16a44d64d6d8e5e1cc44bf873312a6384c7b781cf1ada3dcc568805f019e28b27b9c72f0e6225fc3128e129adb1cbc483873112fe3dbc0e388ef05ca07347ca873312a616cc2d488451ada03347b94f6f9c263e5439789070e6225fc39989531ede1c8c14885ff0c06181431386c10d8623bc7bd82e5019e3dce564850a9edf3e54397873112fe1ccc4a98f731f063e447bd837d0d863e347b782c49f231cbc3988f2b12fd3e0e2da86030d821b0c0054f73819e0dfc1624f7188260dfc1be8f709c271cbc398897f0e66254c7c18f7285731ccc39789530e6225fc70984110e46241c46a82e7057217fc7c886051f353e46397873112fe1ccc4a984110a02289401c8f9c9ee71cbc39989530e6225fc5168f950e5e1ccc4a9873112fe3e440678f99108a3dcc0e781c700be00e47c24f739eb23e447b980390a363e761f28d3519860f7a7ccc72f0e6225fc7ac873312a6033c7ca81cd16ca2894397873112fe3d643018f6d1f3226127cdcac90a0d3e6639788ef120e2624398897f0c3e3e5e59489769f2b1cbc39989530e62102c4bf4f91818e29241798f909f27071c5124f918822384c56388449f1f10443014f8d8526073c1be8e969f170dd41964f89945a03347ac4f87986a2ed27c2cbed0a36125c69a4f83819a28b27c0c66919352b96397873112fe16cc3998953094a37dc5fb898915ca25da7bfc97f0e6628b44a94f7d82aa129412d8f7b801200344224f79894a055412d800a9eef1cbc39989530e622fb44bf4f75819a133c2874f739eb228927b8c00b1ec53dbe7ac86029edb1b343658d249ed71b043618d249ed3161c067839300d631e42fc8f510a1e133c0324f5f85de3d7a7b3c45304353d961c987a09ec71044209800900653d860e685b500161b4c67b4f27801a002400588588be73c9c0f785f30e42143a7afc6190e993d766928391180e1e827adc1fd03f608c413e4f598b6a16cc0174f578c5a18027aac6d30daa34927a9c0630e4d3d466c084cd0a1d3d361c587a09e97060c0be81f8995f092c13d412d89061ec409683c5078204cc1808055045e32bc197412d890608d402a812d01b60cb4124829504f619ec10e4f4985fe0f041e182710266015263bc6b318ed3d1e1798a5a9e730e143cd4e6d838e0b02725cc5d1dbe04d424080549c8702a402a4de3898a364650b8547021e112c02a4d2d8e42199466eca6111493286289806298eb0bec17c803897f314746024b5b8696337259dc6410a4e0be43ae4b238e621cd448a4b05960a230c16a88be960b0bb416d890a948b2544469895f123625ac2b3886893571dac3b489228923149c248480d866a0cdc53e89288baf1c8426384c907e6216426ac1990bc103ae26184c9098e21640758369121a0d54392835d1266018c4a882f5057a07344a584c50f0235144a2876d09aa2fe44a644d5898603ac1ae893300c625441dbc7b11af9087e4a4881d11bd03ae3c084c3098a25143b68e4281b3085400540638986018c49989ab0bae25247a384c5128a1354490876d0992131c42c872509721c8447b828701b20b1c17382e5059e231446f890d16fe06fc58282c103160e044a9872f1b5625346be820f18fa0edc1dc89df03ea1df40758d2d1041036626184d511ee018c49989ab1676253c2eb89491e8e132426388590e4a1c8406c89530f4e35f44a689b112963abc10f818b03822ca446f421f843e0d3c117877881b32c8c4a740638986175c4a48b3b129e3d1c262894509aa24843b684c9098e23dc42c84b9101a0b84309833718ea0a1c3a1872519262c9c0c988df053e026c3a68511148a0d541d2815901b223140318cea948b0af40318d149357130c26a8921031a23dc4d58b27126526ae7a384c309aa248426484c710b229144ef834f0472065c3bc87a71355291626185d712922cec4a786131e8e13544908a4516b61dec3d38ca096b723dc0c68d90948b130c26a892111ee1324263885902f213144a2876d0e4a0b9416788df121a2c141c089530e5e0d545224b3b898623dc26185d712922cec33d8693147624cc7a384c5128a1354490876d0992131c42c8de31e722d6a6f1c92105c231d45adcde312421c9425c87210316087c6b482530046254c397880c9677130c51d89331e8e13144a284d51242132426388590e4a1c8459d89df128e23dc1708b5b12a62d64116823703163ce463ac7470e62) (q (ReplayFast.packedGroup 6 0x1cc608089e28573102c7ab42158b4e22fc0608e0c813b1cbc39a8023123a324c59186bf013a242c3d68a7b0f363ce41c18ea6813b1cbc39a8023123a324c399809d0b0e161415c806115c90276399872f0e6a008c48e8b230d7e027410a85b503a2095c3d042158e6a008c649872f123a2c8c35f8df6813b1cd40118b230e5e247404e87330e62324c35f86270382372410a89971c1617ea6e4c73300462c8c0e081c50c4e02743988c9300be3d8c56887211f35027639980230e6a02744898b2319261cbc48e861711b207146c942b98b0e0ae26c9cbed145a161c2c28d2497b3189476849978b6a16cc42847338e6a008c591872f123a1afc39987a98c4a1802399c0231926102c59147318e6a008c4cb42b98b0a017a10ac4cf01962b24284409d8046324c591872f0e6a247435f8bf680471ccc15c809d0f522f6447b88df042a1afc3988a5d1266364c01186bf07160e441c989211e4e12842fd861b103a25226c9c73317b223dc04e88df0f5216a44a481930c2e1cc415c82150d7e0b9438887050b86199c3d28b590f360cd41aa839107260e8c793825f092e1bfa398c2b90f522eac10ac73305722f6404e88df11ee1cc410a87a11e9a0d541c08dc8994316a47a242158e622f64399894f0f52027415c87431b26199c65089490cd225342d8865f0cba127473d858b1e4e114c0e783911d5e08540338293058a0af476ec0bf061939ee3d48bd90e66364c4a78ca1129219a44a685b10e62199c32e88f7013a237c0c9861905ca0ae41c981530f3631e43d3893304d207740d38603058a0f5c1498b1299431ea42d487310c3e17f40e68ca09cd71c4438288069c770a4c148804c9b271ccc04e8bd911be253c30c87a911ee0b9438887050e9a14440318dbd100e2522398cbd90e66253c15c87a90e62364c04e88df0c3223dc172874d0a22018c6de8b29129136f62d4861f1d5932863d485a90c3e32826c0c14f051e0ccc66f822d0439328604e83f31bcd2f663d4809d05721cd42f9480d91c618644b445f38be6161c2c2880d0f2a1e444228bd90e4607ba422c5870b0a32840e788450e460a447058602908b073c16288450a0a2bb2650c2930012073c74b480d8be616142c3880d019a0a4c00483911e2d20362f985850b0e20343cd8e3b07160e441c08dbd1efe3b747b081ef0e0616a440e87fc901b17cc2c285870daa1afc3cb8d8117b23d847238e37002a1c9440982e515922c522f9cca10be61e6435f880c9943003c7ba8ca107220e4c7b14ca19eea0a4c3d085f91d2d17ce2f987a11d2235b463c8e0b0a1e3d443928031058917ce1c883930f263d847b185f300d216cc7be82bb0c0517ce6ce85f2901b29ec577879d1efe363c1aa838b07220e4c6de8edd1ec2002438187f9050200523d4c731194225ec3d487331296027415c8743101a1e843ce86c70d8a1eb444080cf1bda0c34639480d8f5220326f9c29100c9328639888ff013a239c30c87a905ca1ccc4a5896519421d32677c51b1d5932862888519194239aa3d4c2b90e621ccc4a585850b0e22041c8896511fe027447382e515ca25ec30c87a90f4e1e6c60389cd19de23325b9ca330ef60d4452949cd818e0bcc16147a98e6223fc15c8733129616142c38881072224ec4e688cd018e2dcc04e88e705ca1ea25b9c335066e24a4147832b04a20b123d4c7150e0a0a7c3d4809b12de0fcc76b4ae58d8e008a4e6c73112ca24ec2b2809d0e86035c1868b9d05721cc4399894b0b0a161c4408391178204fc40189650a320274473855100c62734161825900463d7c4bd49cd91ce140427383ed1dea2d0a04ec2b90e621ccc38a870515ca23fc4a58063013a27342b285870b0a15f44b288810722070c7bb880305223c6c5b982bd058a233449d82c70a021c9c0c48ee312520cdc5ce85511cf5273604e87330e622b94031894b057237b44e6851b105e141c28480cf019a22047ae880305221c9c3d08f5502fe093c20e841b03f12736572880d8e621ccc4a58ded119a0ae41c0893b071624a41aa880d11fd20be28d8df2813b1cc45728733129623fc15c809d06aa0e2c1c883811252360449d8ded119a203670d8964813b1cc457282b90e66252c04e893b1ea60044031880d1b0228ac28083e51ea920363988ae50e66252c7b98120813b1cc457282b90e66252c7a98f7312ca0274090c51b180902763988ae500221ccc031894b11fe0ae42c3857d013a20347318121023630b42b183d509d9027639888cd0e621ccc4a5857d12b236042b281650a320b9c23385950b3215442aa84a9013a0ea43a682670c0a25ec3d28c66813b1cc4453882f0f920b9c1e5873300c61cc4435882f0e2a1c1414f809d139a026c3dc84ed031e0fb44b74f8383860b127bfc391072600327b9c73115ca1ccc201894a9eab13ac69080aa9ea7031c6f682f71b022dae0e182c295cb0ae43998f7f15ca2dac14982911e522162073c4ed01ce139a794c62d080a27225b5c73305723dfc57281c71f062dcc4998f530b6616a442c89491ee62dac1c88f270c5a3ca25b5c2b91ee60b843998743058a02fc7aa879b0f4a34545b5894e9ea71ccc7a94f838e66018c5064ae5838e3e0c0258ae50b6a3d841c886d518f2180c2828e9095cb071c7c1804b108a0e441c08f6315ca3e3430186010e4216cc7ac86050a16) (ReplayFast.packedGroup 6 0xba452d02b0ab20c6c6768f5f0852106c4528fdf0b212cce489891712362ccc48c50538cba09543315051859e0b9c45f504f924e3094489504d92522a7448a4995932a1d1a825c19703e941263688d82a08f065c0c550458c5e03e417e8170a05b151c22884e91ebe40bc80ec06b0db5044e08980649be70a4c6f94fdf8e5e16c467682630b061e441da865f04a207ba452c5b119da141c516857f1a4a3db432f8603041622926cecd9d1f6b070c15e82c505ee3f7a6a8d0170f09319680e8a1f204e13a2622c49f189d1bc6262863f205a189420d8429063615645ab8605164227dc3be86f107de38d4818902f026a0d4c2288565169208b4780872320761644632806b02a602940e982c51a2a31147da87071aa1410e4ba90418e5a241281fc91f06c6242281ec92f12362a744c5503b8a16022458a50398b72036432f50378b72083c3314d678212044c6b38054a06b27747534edd858a0af476e802ea067142c39380cd0b7200ba818c547204e1532817c5491ebe2efc0458d679692019262fcc5f1acd40b6262902b8ab240742149029943e38d4813c14f1f5540961fc84f49b3b00246ce805f0589408e2bd857f0a162f04692813f162926564ca899f11e14086493835d1271407e0048118a03b151c7af806d189d406e1ab8938a0331e1c80bd0170d461a7c4bc501792f61ab44c0501584a6093411e50138e8e404648982cf11f9403e1088662a01b1c9c14b829516293ff639185b91ff93e8e2be8fa2a0170c9c2a74fd59f9e260c476897d130e3f5448d50098d3a2db2803cf11120d401616c8a8e9e23240c78888fea007096c3cc49fb8f4e27ea7dacfc11f693ff604c80648637156418d4e0f838e180a5eac291052601a2412c7b1104926e64738bd512dd0c6e4dc84c50efa0d2c1a6831b1c1e01527d2c65d0cc21c84193854c99f3134c67c80089eef053403284d30a9126e67e489b90efa1ddc7af83af0f2a0e6a7afc4c51f4a15224dccf771ebe3f24262806f04b626e40338429083613a47d58089142e288c7fe8590a0031cac39488fc95cf25dc4bf8ae713113ffe48982db11953ff63ca87769ff7096c6c18ebc9ff30fc402a4ff78e7e3f527faca071fd2151a7f9c009093a3c1e2698f069de324a477888da9fe3008c7e1898a9fdf1b640f74fed925e262c5d788ec9c5b38b44834feb925e241414383129fbb008c3a34fb39efe3eca1cac06f07293d7e7af8fdc9fd3313c1e980689fcf1c540118313125d357e6af88f29fc313147f0854a9bdf37bc47f4fe5923a0b3c4834fe38d5a1e3a7f0cfab09d13f7e04780d29f4b3eac7d24fdd943e05347d584c51f493f6e2a681171fb32c546324b318c562cc27ebc00900293f560d789ec933f267c48d82c91281267e4ca899e9fa7134426980689fa33f443b3876312553f46498876b13093f060118fc113153f3e011897d0e6e262a7e6ccb3120d3eae0458faa9f831ce44a84fbf804639427bbcf771f92002c7e08fbf1ebf3d7c50f4fcb9f5e247439f897e9f7f3ddc7e48fbf00153f260aa814d142d3f1e13489389967008c4bb8989196624727e2c72d0b8d3f0e011873b12353efe7df8fc18b723ec27dfc06b098a003c50f8fab1f493ef61c6838f00153eee58287469f7325bc58c897097ab25ec5ea89789f6f23bc44489429f6b02146e1892e9f671e243c38f950d463e627d8c25b04a6197a7d7c7370e7624527d6c3930722002a7bbcf77085201b4262800f1cba13a47d5c12902312f762d78bdc9f531cac0424fa780461d127d2c42909d101ee03d86029ef32594494893b1ef223fa7cec0231f3a25427d1c4cb0a0d3e864fc877c9f3f10a420d85069f3b008c39e897c9eff3dfc6488952972f262c4778977172e241a71cce3913053e6e6c7874c988b262c4bb802318893dce7b989489f3325942b5894a9f2b26244a7856b12d13e464c4897b168e2602648c73719213e3662889710b4a25ba7bfc73d19213df60118b969ef725442b5896a9eef3d7c72e4991932225d2722c96d1c8a262a7bac77d0eee0d243db4f738ad6258a7b1c5b5150d3d867b087410e7e252a7b0c90d0e7a24527afc31b0ef9356e6ad891b11a62d3c4a84f5d8046246c3a089509eaf0d3402a4f5180c6266a7a2c9b705553ce60a8814b06653b8e0a5808f01a93b663188a84968b13445a241ad835a1abc2f54ed180163dea73dc26d06fa0f1a6e4c2770c4e07f2649c9f5069e157c4308375022a2c8e1e083c505e605ba50fc4c51cba313c2a647358e56287a04ec559098a358c3bb868114a604ac09a8e5d0a9a313c276402380461cd404e472f8d921e8204ecc930e5e2474591809d17da16142c38ea693c736343a64997960a1d323f5c5070a12104c1b8c0c51a49027639a80230e5e24746498b230daa02740e282b8842b01743f58370813b1cd401182150e5e247459186d50f361cd4011872f123a324c59186d5013a245c2d889970ede102c1da82511db219941e98e52932f16c436a865f04a2102c301409d8e5e1cd4011891d16461b54649809d17ee244a04ec7350046027446c43738fd60dca04ec7350046027448c8b2911e1085639787350046247459186d5013a2464649835504ae0e0c48589e311b2102c3018721132e085448849e384ae1cbc39a8023123a2c8c36a82b919251cce2d486210bf9)))) (q (q (ReplayFast.packedGroup 6 0x2ad6476894112fa3f3c48d9093156943be18d905f201715647294ca39636241235ac389070e12f422886bb201619822f4c5b9052a328a1fdc6b507f617a2876c37706f212f2875cad5125d43a61c483870979439e4fa8de2a1cb146443f50e380ea01dc1d34e37801238da244c4890bd1438633d844b096a157424250df896a12127abd0dd16b63d5a86ec32d0656043c1088054a1b727d46c84ba18c0a0f845d0831a9ca3202480089f71ca143161aa89d4a0e30ec42948e62a0d71fcc00d4fd5819a100c0194e519f9e18147284fa988963e82404c80913163f3c7ea86391f513f56404898b120e1cac7ea89f7218a294c08788610c7241aa7eac809128618c44c4898b12fe39c678f89069013175473886810b56178c4048fd50332067410d89f50896396402a813507613f562ea8e710d0216ac2f186311faa1a042d588750cc6112c2ac8fa09fab1a047ea823713ea41c2738ce710c6220247e885d51f9e156472990d6a0e31edc3bb4e718c7218c440485d51f9e18147388a530abe3f446a88565098a13b40948a169ce341c47e88fcf1aa215942ac877d06a20d3c2628e71107941c67e790711ca13f563db8d62901318e48628a53069a043c31886810c0a20244be89831faa0a3c19690d986aa2c62404cd631f9e202443087b6901320246e150d79ef6354286ac0bf005d41ce83988daa1a7143c2108508a1a30b9417788bc8bab175418d50cf868e3e2a866c7890f0a41e4351902c868b0d14117832a9cbf261c72f898aa1970d5480c4f8b851e3e2a849d093131543264fa8a169fe73fcc50350c790ea197a862c631218715647ba50c187120e1c0054e278ab21df2404c72b11fe235c7138808a17f3dec3c24f05852e3c1285ec45307be19742518c64a1630fdc85850bb87ee2f7a41ec4c513ea20f225ec009097942e622886bb0cb942de74e89f4a16b113400650b38b5a16bc01750b192fa2c7c4c150af89a2003408a854e984725f4476897518462412856cd4f1c2d42ae46f894b129a24340d78c70a153008c4be873f12353e46475897b123206bc7c850a7868e0cba18dc559063542963348b1aa1470f143a983be9dc327e41e28ee10781284e1a58a12a13b0a541068332a137129436c4d8b9efe35425c8cd8b1a862e44474501ba036249a79ec77d07d23cf284ac7891e5e2dc483c509392360d8c4a04fdb83a2424a18dc3e506351bfe24b84a50dfd3cbe49e8ae19552245a378c4d10fc62b84829800c86371314378877d06360d2c84d431b8efa0c6c26286f11b721534087909c9013241c47f8b4712010c6e84a877d10121314378831b21460d341a5877700aa1e8c3a884731fb52b36194866290131df418d86f1159a3cbc85184c50c0a2022851ca750a863ee2404d0a30e462fbc7838849101200c401782c5169621425f7c7230a862fba851d0a108e63cfa65ec295197942862a683210cc53ee614a8fb8a13f160c14b81171d1e3fca797d095159b1bc42628acd1b721534087909d0ef92b363788acd052a131418d8f2f213542761a583ef00a9426e2a3854908e6043c02a5099922e0d8c49e4acd8de213147fa8db91e0e2124011831b1012425c3958acca12f00bc01882c7059e0b0c4285095898a1bc483f8d90a12712842528602a0ff0d2c3be4fef852a019c03480651fdd41e67898918a05b24ec1b189149f7308641994dd58d3617b269fc91312720d8c7dc4c658cba414c36d46f186360f84378907f20f215643bb877d0ea21d4c3d787b118f6106c2628e3518ca19043149031026a40b424e80550aca34fc7e58dd51b5a380c848c92711b62ecc4944d3fa04634fc2c88b491be6054c5754cbf997e2492833c08520ce41a449388db165223ca2c6c06f0b19423e262903109d1423635189dca117073c15e508999da2baa843c91911b2310c48550858d4617ba841c4c52062287c627908180da3eaa6eac93112fe3754477507f8de21e8c6d8507d92e623ac49f881d120521c6475893f10e2246283dc93b06ae245283cc6350de132fe65f88e2a0ef21c448d507581863492839c98f121141c639588f311ea37bc6014fa992623ea4483506f9c761c9a803c35d200d41b63bb877d13f21eda701c76715aa380c3c2505d857a03941624b9b97364174495506b9312262c4bf88ef131e2472834c92d002e240a833c92b002e2402832c08f005d385e70b8930a0c724a41ae893aa0c30d8c48f505f9ef6262a82ecb711259416e05484e895c311445705059924a15ac4905057920e0b844a14e039c0624fa82ac12b175940be4f888cea0571c94162805f205600c254ac93b152a239a378c3f30de1338e0958ce294c7008c531502b8e4a07241624fdf925e3f1e476897d128221f448d46f1898a1bc27d1cfc711c92bb6146891a900707bc5768b128de31564378880300da1f8c627844b0efa27e43bb87b70ab2200c3f184291c6a026c0368c4f08961df419a842b08360c6c30285831fbe3e8c2a4902f1f3a050c0a58e630caa025c07d8727058e0a0c5678975132f1cb414f48a5836a02dc5d34803a0561564378831b0c0a229432184290efa0fbc71a87771ebe0cd47d0809b1f5604d43db83531cba15f43c8822d20723c043918ced1442317c4018975120a1cb44cf829e9007200c7968d15132d200e691885510063c7c4044ced8112) (q (ReplayFast.packedGroup 6 0xe5603683949bc70e443d04cb19bc632c2226c06d0022113408c854ea1b7131480590db0c861a042d585d50bc621d4331844b0ab2442672c8549046e44160958054a16f24a449688db123e09a485b50db8c7240040fa90db21f31e9c69950db898a436a876c6051fb9436e6b380230c0a15642a48b450a8e195432587270efa02544168df3132941c68388e509acf13142ac8549161e2d142a38109089620846b350bd80da01ac36b4cf38d9e33ca85cc6051f4d42de46d8bd712111a160ce86849b87008c6e142238d0a178c111823c9d930a347644147828e054407d50b18dae1e8283bc271077d413e01b8b7ca08325f48549076844716bc111501f852e39c2530c45114c1404e58d88eca01707d47d4c7a521dd3dee363879a9ebf19f485c4f05801600343fe4e718a7642da5aed01f001a2d7272ac3910f35378e2be815121a532ce17e83c6973f0e342f48066961f3d7c573c4c50a923eac27646f18b6e114c37848098afa1e6235ac0c1005d07d635a81f5131220244bb898b1f9e2c3c5cf8559120e2b9c659900b11a932ce26285290f76139c240908319661a64147837506892b9e0fa890710121ad42ac898b0636394429490f915cd2e7e0fa896d13163f3c4838b9f1042157c8828ce781521eea5cfcb0f0d6a0c6c85e4b0f83ea25fc35a89891ce2262a0fac80903ea2c3c8008974961f07d43949040856f40c41d841f590123f3c30281f512ea2c3c3028fcf101207d44b78975056e25c467384cb0a462e7c2b28deb2025339e7b98b9e856f07d44048fcf12ea181415b8b0f9a521d1215bc1f510123f3c35a864312ea25bc4b986a3006e23f415b8559161e20840b686890d0e378c5aa878d0ece0d544938f57021e1c9467390a69bc715947b984cb0a462e3486d904e961f202435a81f50ab223f415b896f12e61a8c4ba8b0f16aa1d9c7ba8926961f15947b984cb1f52151a15bc96f12e625d478f893883eb1ad415b8987161e260c3b181f512fa3f3c2ac8f051ef63952587c2b712fa1ad44c386a303ea3f3c85888210d12157c88480431bc624bc3b38b0f1e0b1314351851b09d2398c5378a169bc713142af8de3021e3c14876854d052a114c0265109930e1edc4a09109220720842af90d785621dea858c6b5063642c485ec4c50ab20ec47ba8fa1089640c2858c6b5056e261c4be8fcf0f6e25043bc911922112c3e7bd8ba4856f07d47e78605161e07d42ac82b7098a2cfc2888d1b89d2346c72850239cc613a268dce63143d0ade3028fcf03ea15648588b3f0e8e144468d82c720a2132c72983e508363e7c811850b056e40ca858c60513a61d12805c2e7134d2c3e47f8b0f11993e66265854921a6023c4164f67998612dc24c865c93a723ec28c88bc8def23cc17388c08a7b157479f877883eb202435a86431f9e00dc88682fd0dee25f44c386a30a7a260c72a856520be132c29181f51bd6246c58c8c2506aa24bc1a48f6713a6151a7b3c9f50ede09c41e04e558ec635420fac1f506361ad437b853d130625f44048643006e3f3c30284cb0a462e7c2b28547198642c421741f58d6a1bdc4c3853d13061d8c4be88090c86443417e8fcf0aba27d44fc827121ae19a401b86050a4628545cf818d0aca08f40fa8e55174309440c081d88a7b14a488686f7174214f4410816d10121ad432182fd006e445229ec8090d6a190c7bd897d130e1a8c7e7831b174a24bc7ba834913ea09c429e8f670b6e42f25d2c7670f092e8640486b50c86443417e80370a46446c40486b50a46132c321910d05fa00dc2ac911d1c4d274e6618ba48def202435a8643221a3f3c5d088ff13a63e6429186f69f3325e43b18f991aa11bde17e8605099615643a382cf122a13a472986f72105274e30289d30c0a402c8818744a0170bf401b911b0636402a88ec34913f20d44225854d2062350407c511b904205b488ac0a901f9444e08b806897433f3c30289d30b3a13142ac8ba109cd443635a910d10124454889823b191a01542408559098a14a427351098d46442288ccf3f222f15743bb51158ab244348898821026a1eee26287baa2271ad43db85590eed444611b823303e9443e2258f3ea21b156435a87b70ef52e96302859d0d462e845d2510b90421df25cbcb9712754426601892ea20f12dc217510599ca2352782c297022e3c14196825304220de44fa8ff294c329848734e719ce2250a881c9650a26252a880c9650a32233287fc4a90dc143f642e81f4a1f708640c54b9785c223fa35ac6b510123f3c31f8b96a1f30b9c46a50f7852a0cc2876c10f0a9a12748764dfb82aa37ea876d0ed065943d6129832ca1e7398c1d850f184120caa877c55915ea2c843bb8a6d189604ac875ca1f07611dfe349834f0efd3a4e0068e92a1c327d429c853b217f0d2c108900f0e460cc27d2c925050e23ea51bc291146d386670c88f28d6b18fc35a4f6784223c1464988489ca313142734ca3802616dc7b34c93832e083c11e4ab5889629d229ec7210a7a403a35ace510d6a199c476880912ea328c4be46b59ca225f435a89830d5a1d8c18d8fcf0ab2394c85f49f793ea09d464946b593ee39447e790ef128243ac728831b21c2241435a8ab5051e3d5c0aa8387097a114435d8f231f4a08444fa46b59ca20c6c8708905156a0a3c7ab86b5070e0e2439090b90979) (ReplayFast.packedGroup 6 0x247a826d04d229e2e04893514f970224b28a6c521228935862a78d610a91452e5948906a2932ca4473514796e225c28a2c2f91971450e4bd8f8111cd450616482d111ad44fe3be84851e7d44f66b38902965b0b24596513b9226245c3348918a27306742f24c0b86c6302a89bc237034944d629091038c821d5a56cc0c715b114f6881853ca267018416050e18606149465c4beb89960a5414b8b1508a62fac410876f1d452fae37890e117d54026098816e9e930dec3d5834901021574747cf4902592ab61808aac9ac715945e64d3f8c1e4022541cd3f12ed1a363468ca48fe7178c18d85de8ce73a7410e44ab851e0af21fdc5cd12390f366b184ab1e7d05860b0859480932c6c339867104d20b74303859d1f8a012454183fb079a006c3f787f30fa601041b383430745098613086e28a7b14f43bb4b9f973e0a5c08b8e8ea15f14b416bc64105ad340e22990ae973f1b4410b8b9f0b6e114c33248a58592340c70482ad114a13d2898c7890f0a0d5434d85e8977716dc5dd512f9d66234a33cc5ab0cf140be8178916a25b23747fb890aa25738644834b6b85ee2daa655c2ff195530e61c18c388ec30c042968760a25323544f8891ca24f1a8c7848908a24b1e8c5f25123923221f447551218f4636fa7b2cf6512793bce3208ef2a23f00440098298a17f11f425b50ad84e2067488e50678f02419a822c03720893ece3c08fb2823f003c08f4fef852e3fba7dbc5591f6d21161c888448eeb05543ba412d825a341284fc689217d3fde3078ff69ffb16dc7fe45d78c72175a60ec02318392eb636f8bac9c973b4c7254e9785263a5a84ac09d1a1d202636488090b62098c53d87990b0e07bc12986651f6211dc0308e9b0c053d1639e82ad017202dc7a24fe78e1e3f9a838c7812129411629490449e631ce45444bb9805a2ee26c5c7811b15047e798811e8af31ce42bc50298ab241c27f7c7231fdd3eee0118fba9f6b01ac7da4fb7a05238fa6c0c0231f6d2b3e0118ace94b3144c52c48458daa211203dc5b500f51dd60358d80825b1dd40964d718e5235c21fdc73907f5420e27290829eef05547bb4ffd8e423ff27c2c4071f0906b62d281ac8baf130c2eb4f098e763c22777c5151ddd2ade0118ab6963b008c58e4ce78ab6339a5cfc6d1173d2eb62f38baca0ab427c5034e4b8476392a796c4c91e592d9e2da8b66905f130c4174e898b523a2273dc2f11cf53a562d78e949e4b1ca47924dcd8e76373255dc02315752226011888899cb008c6724d57839e355a45cc023117133a62dc8ce89543008c550474b80461d2a3a4c0230e91269e01189a69ca30c3c856477f8f661dfa5aec5af16b938fe2ac8e50863f0c7c82a4c918f023242281c5031c7d2f0e1e98bc29da708ec769511d85fa3042710c6811c413d6e51b81bf07223d6a0d8c1b10bd5446e4e5893ea22f272c48151098ad63c22883c4770d31436e24d84349fab14842848fd50a0d434e17d8cc09c3b235470e89069faf3f5c47b45ef8c1e17ba658c94b129e237c3078cb0a15715ac5e64817a0a6205c331501d872a1e82759c357051a3aca560c2df053d1d4656089328447088c2628db10ab21d442748a1709ce04a418d882121053f5e49089471266386c462487190e224b27b2c93916522372782cb29125537ce4a488f711be2ca44a64d6791fa19a44804cf391fa235c64d88f493ff19a44ff4cb19ec242aa57fc8f315fe241a651c355169d322612b81d897ff25cc351897697c301b480e4bb9806601a48834bada02e1a744c24b0f80163f5a573c0091e0926560bc80308d0b004406845d59bde241a279c4c50ab23222255c695222d0c4e165890484470c4c31c8313201612ac2ea8bad132a23b4262900b062607d44fd8941095624bc2ea90411eca088c57344ab862617544ca892f12fa07d42d5868113f633cc2f18941095623b443a887d13ce197c48d86d1097a37cc5f044ab8b561a042f18685033227d465188490436134c225910886270c4c87c81f48627402c2558b0f062512ae2628995062607d436886cf097a25044be89752016190c4978987120a12ac7ce89510ab225044828337050e1b4436784bd027a1a6c459883b0c0a2d142a48e1f0226052c0bb84f31236267c1ab8e7521b62e9c2f64113968a044c2a44a21a0e21522279cdf3144112ae4ca892f21a6031406788d312d6246c1d0c3571c350c4e0fa84f3098a07d48058995125e18144c38d6712823c0c4b58975130619a44be869d0ed622cc43b883b0ab2152407f86e10dc612ac6588bb91f3a254448d8bdf051a0fe418983a117fd436e05b82ac9f330e0c1c284bc96bb1a5c0cd85e2932b131480590db132a17545ae8bada17a3e625aec9950ab22d745d6911a90e321c44bd511b933a113288cca530efa178c5eac23706a52eb65ae85590a9207d486d8995133a151c3028f651bc642d45d689e90e4e172c3be882d011e090c5754bad975a2f5488ac05108ad2d7631c89948b9f253475888ce889b18144f1422393ea1a5c2af855d13f63d946f1879916ba09fc3b9844d04462f542e74f998ab22b9a4cac4c52016436c4ca8b0fa17a15645874995a00226526a0c94b0d3a253a4cad00b21b607d43028559191215243d38bb900462652658c54921a632c46a08f9922192ee67b28bb9105a0464886cc8d0ef9))) (q (ReplayFast.packedGroup 6 0x26c28889050afa25444b58df114fa246c16689fb15d22502110c559044114e629c89f507e60e348ae8fb51a0610844544a619d26144c7934a138716464a183c3f3098a14a427580a50a72160c2be8b85071a45747da8ead115218e42118307233126762d48726853318e40cf4221898a20b41f983b1133614a4731854d0afa26742c18581170a27ec04e87950f222b0450981f308ae004400985ad0e4e0a641108ca114c207c40e1860d1f353286481893f236224b2110c8ff127646c449441f38d2a35220f8c4c507e60ec44cd85291cc61534391808d2232472469c804f08ae004c14c82210586097418681f303e21782509c61f15fa3a240bc8a12958320b404e879507e60ec4262899b0a52398c2c18581150e2b045308009235219ca560c82d013a1e541f98a9304a213141d8899b0a52160c3c88a87142627ec4ce8ca1052e02241628ac099431314416899d133614a41f983b11cc6160c04e8791150e284c4fd8df114fa2b0656089a10e562c12560c9990e992a4e5498df49427187c2d48e89230e3282416c55914260f845c2882d12ea24143968983130e19a42cf8ac11e0f264c2e04ac1970a20b450983e507de36e45608b8518ae1b544c1892f0ed6287c07f89051f6e43e420c84291282180419b8feb039e0d5c48d4ac18b06160478388491e7e084a509c559170a20b44ba89050e5a284c5c2892f050e3edc55e90f90a52026c4a088d3066e2b02509cb85105a25ac5c28c57071a24142be8951098a38fc6a98abd2052144429487a70136153450988d31282441c16f81650efa37c4549829701120944002c2c5000a246a416c82d0f22354a7dac53b13ea427480f4df5898a139c1d885291cc637d26a9c5590eee1dec8dd823b0d3120b62ac882c960f46f4583482d8b0616042be882d238d164e0c4872688d70f5c6a9446588d611942c9483d880a0f7a416c83d0afa2e144168f2d1a2a472c50f80950afa137c5c290f9239a0e4415f8fb5061947368008b04a39700442c084c5076240c422b84771a914436481861311f9352687c8c7b0ef920b641e85832396287c6a4882d2219472e2c091c9200220f45c284c509ce0ec428885292062440c22b83d70026307c8e04ee98c863ba260fce6f183d472602883ef106120f62c185810afa20f48e3ca610012002c57380151a32471639491c38c263e9a8e0c9931f4d46f62d985b500cd43ce4cc8fdc906313142738831076120f68de838d098a28cc3be90011e7e0d2c1a683ef107a43cc2738abd001e0a5c7968a930a2233b412882c5160946fe31681f6a37b32348de40df922222fc06f890aa37b0e342c1858121e646ec22b8f3f1e0e084c03351bb898a0fbc23b90290a9943ce00883e5107a40a4509507f8a223e9a2a7c6cf08a2276c2a74ff3898a43cc2a44f578ab21a2483f45df8f4e35f2190c7910f2a15642c184c5173e3fcc0c88a61009a1c9c7ab8bef0d0e19842a683210ef9066e2d7819b0bbd46e652980550efa08dc2ef51b78f4e13ca8dac60905c22b3a109c2950016084c7de832aa3670e445b54e738eee1dec6468e72a3630a1c19b82e10e69368e6d1877a960b2c143a451af9b1e1d228d6c271077e07a411e51ab8b02160c0f7440f8b66103c006501f871a407c03351a9852a01328d3d0011f4d46962d483ed150e1c9c14b89c2a347261c4b9890323433df44754b858a4e2d4c5c2519f805a00cc23c519d811a0a628cdc16307494076369901ca33304bc6194b858f462e128cbc33707453a867508478a32b137c1625193851e39c2889c2dd117529862c085830019153e26285810d9e1144530854f0b6e444a097c171025e04cc27450c98b563ab2811c4c5219227d481151918022004c14c8d3aa31f082c135825ca22b02942754b85970a36c629e8db0a2071314276903101560f7488a4b85970a14ac001c0031c7d2e165c28d329beb37c41974d33898a15643bd80031be213b25c2cd33170a1f346fa8f498a4e440a6fac3051be92e166e88b849a671eac7a48d32a31b25e459488fe9d771b3475d518b838e0be461a8c9ea3131b343324031806600c403389c30c0216c436c5187838a379a8c2c38d1d21460e23d84b6a3032844783517f80d6019414b867295bb2b74005517d894212942fd46738ce60cca8bdc25104aa17f28bcc2110cfe197a8bbce0112ed45d62fc86fca2e737cc4a751718602322a8b7c49f09362d9a8b6c20d066145ae4a18b9511dd45a68ad8061138217f24e1c031006617fa207c40f1385459e3d88a50a2cb1ec404050b580de01b426890b50a8d458e2ff85fb04b21b628b0c96911f645844b34e259c4a25b28b0c8e31652258a8afc6890ef933fe17c8cfea2b717fc60385fa9e67456c79985dca2bb16b42d7806695270a5c549515b8bc2379c43a8295065540ae11c81a29fa713447e9802f2055340e2f082390bb93386035806d1a0520ce39f8ce08f9720cc43788ab0f954566415886711461f2a096c7b1025a0202899c0c705f644cc6ee515784de45560e181fca2a71c8c1624a878b5e2a1a87ad0f5066145460d78ab0a29f2aa446c5061926e2aa4488502d819e34920c8c29503213cbe797902d0f113cbe5e68f2e88f310d42198479096d277646d892713ba2422156c2ad1b9a418270ec9311c2e38744b6512786062aca826d04d1702) (q (ReplayFast.packedGroup 6 0x18140028ff1173635443c483491eea16a41aa8a53021e0cbc196829522f6336a16dca93000a3fc44ec82db0e56159462b42db8aca00147f882db101e18345b88978901f2d547d342db8aca00147f8880f0c0a2ea46a584c505b61d225d4c4c50a2238fc8d28fb685b70b3c16d88bd0a5236f2407c0051fe2352c0028ff116e2203c48049d9952600144ec8ba90e56241a5d4cb55000a272c4bf4b558a22320a4ecc005123a2a4c7f289070e560a142d4861f07e617844ec8abc952715940028ff11cbe2a4c2b2800516aa26244c08bcd12f52d562b280051fe2308c8a38c23000a15947f88b71122e07cc4804a9383e22d54002898913021d8c2b28559000a3fc45cd87891eea0d542ac800523761a64117834515260f947f74b558aca00147f88b550c262ea25aac565184600147f88d4b000a3fc45aa82cf18af2dc44804b55800a3f74383872922ee2d52611c00512ee3f944d34c1f8e523f725d4d14712ed2e7e383907083e300143db81f08cff19fc68e86fa878b08d411d83c4961f00345874b858da2378a597c9b112512c4e1c5879c90830034004800b10812c1e308874a95d305ac6594ad387063dea560c6c71ca9296664d88da94433da40254a13822a35824fdc1c11c2527460628e04939f32fc4b2484d8d4e21320c0c18103a1267e6af90b683b344740bc81d893332464167890290b308ac10e426784ce19ac3714855821e294a426c1b5175120c61ac8c42905b071c399481986ae2b4a132c66b04c9201680d8912900716d40e08c8484131ea44c3820912e51ea66978e7911d91e562d48e8a8f2324944888357126d1dae4e8819d00a90ce619c87be8cab1dac6d5464f93e2234a2c1cd7b1271160640e88ea8afb244c478881d11b1153e59489388a7b146c274441b806e18ba1d4c5291d0d0e8601b81f884bb189480542239dea3f720fbc6bf0f5107be3478ed8800b3ea400241c98722072414882c482270bdc01b9156812f221c7308882800b07dc04b800f03de0fcc0028b85098a15642a491b7022641547968095011633e45048e350da2146c6f1853c8413185c47541f7800a160404b858300121b445cf81ef170a15642ef8f2d03ee082411183f3132640047dd4209970a15f400281ef012e16042c180090da207dc1f985591e5a177c5cf83e1098a0a4c3e6820912d62414497897511a6250439682df066e059461183910da236740e1854d0cb6097412f83a88413025c2c0858300122e142be800503de1b440fb83f3132615647968208864325cc4b188cb11ca3e8c43c8938861324944608b2f123d088e4b58905125e234c48d83a1128107de26285b11412023471a8419085217ea04bc0050642025c262854f0c9d025e5c281ef07e60c8420d899307de0f941f08005098a15642a491b70caa045408480650296088c02a88210b7209143be8233046e1c9c0c180971cc60c2427481f70a2236b484891a71f8d025e11184c50ab215241f989930a52025c284899f1d422b3c01b8fde8cab131419085590a8e15240f7841b07de0f941f98005170a04640278ce70256408c3be864b0a36264c68a8795234e24144ba8f030e5a356a08cc0551eae046220dc3e5000a13142ac872f0b621b244e78fc922d2106c4014321970a15f400281ef07ca19541f984c50bbe0c843c8879507e614f23cac5df048a21644268849100a21548008a588a7b34544c9853c8f23156400283e50caa160c2c0857d0a52339c410877706361e447509039005919562c185810b621b2440191ab1626106c58341ef8ab207ba327c06d08a2351a183c30903ed07be0f783068aaf267c4cc890489ab18e426a453b87223e0a235d0511bc222f20f7c5830b0215f40028b85098a156471f8abd0a2214a4190903108a607bc2ef846b0b56446409a8e5888d711ac66185df13263ba429d853da34e24bc4a0891b225e254229dc5df048a108439386550c9e1df43bb81351be20d4c3ca80090386463a210c08d009907be50485b10d92023402681ef100610845834321864214f20f8c09d1aa500165c281f10aae24bc4c1876b120a14ec00284c50ab215248db854701fe250462283371e063faa2abc53b07e640040f89083170a38d428891c10a76131400285590a8e313c62281f1210638d421484190a2246dc1f990010c0240740e391ae8a7700142ac83068a73187c2d48d0288af0bf467d4307898a2882110c38d21e107c600281f107e6156418341f1800a07c41104307898a1524503810f106108865c28975120a1cb44c189870cd2167c26285590a9240a42a383e11fea313c622849b00f63c1a104cd15234d07c62ac81f083e70b3c4d341f1800a2e142628547140e15240878831188a3fd4627849b00f6264c7a69001236e43ca002c221000a20b42ac83f30b0213141d8903103e200440f9845683e313141f983b120622e144cd852911a6260c497857d12a2261c62b85812392440c6f8845713f602743be801307ae25043ca87910cce307c759872712fa246c0f8869d038620644764005970a088462b838d105a0fcc262800513ea155c29d8a131ce2082414b90a70a720c1c7aa4005970a08844828c57071a25ac41683f3098a266c1d88a930a2214a404d825111a62b0414b8089170a15f44a889fb12820b7c0b28004958313144cd852907e60ec47318b8511a6) (ReplayFast.packedGroup 6 0x2c00686511e4e349402f8ed10f5e013487782c51b420d543b28a5e8ca31474409415d82ba29847158651161e1d843fc415d8012002c00685110ff229847158651161e00cc01688510606391c71b863b08660f841f987fd0ca22c3c3fc851117660574440485194c2214471546518dbe1fe4288800b001a0024019802d117219443a984788ca328f428887f9179e2204006800b001237443fe859d1e9238dc692803314463c9c3288e930b1614544f08e2b0d3636fc7678ea6947b14443fc8bcf11023d2471b800d001600246e887fd1a4a00cc5118f271da21a8c74985151c5636fc81a48b98dbe1fe4006800b00122be43fe8a3d117219043818e370f6235f47238b29108128f62888a3c917322e47158a618016003400480331a4a288c74985151e4d22e61cf88518a2200340058009005a349468b484983260772409c4c316291fe625e800b001a00240198d2514463462328c511001600340048033005a181432888810ff212f430488508ff3002c006800900663494511800b001a0024409865111021ff430587f91d263c9c85785151c55204e288800b001a00240198605005a204a328c6050a22002c0068009006600b402f8601117221243ab86510c0a28f600680090016467a45cc00900be002c692800d006614443028a6115f617fa428cae710270fcc21945cb9f4e1814163800d00160024016805f0b9622044e58611161e28f43fc45cb858e00340058009005a349402f85cb0ff2372400a88131c8e0b3c73688508b9722e472342998d162d5a055c3f3006601940348067005a3a4c05586311a8e1a2c21987210a4e146c2948a3b097a3c9c715870305322ee427642998aa215647768da0815701a4033806507e600cc01680ab0ac22d0a055c2990e420fcc0198069005a266c2768529015612dc21885cb177337c43be40ab80a202aa14cc3f317720144029869507e20a642f14bb980d2019403383f3006600b45a1c4b7177210c428885270a52181431c84bd1c562d0c71b4e1b809e08447804cf58f6633d270bc4eb08fe3172709c50502a6456a707cefb0bfd270e01c8436905b26b420881c70c4216a4642882d1d2e270c1488c791d2a40b2702c06309d1333e17c8cce9beb125c85a4de19136001445b4d838ad6159c48e8005121d34e648a891d1f961a8c5d14beb8ae23cc256dc93912ae3b9c489433986760ce2558ce9b0cb927667958d248ca31bcc21a463d898a3fa47ec80651fea3f8220ec3310656053474c431d9c2e394481f42b9921e0d8c49a42ad9a8a1e12065c73b0f0d02460d38ab0811b14747a487a30c821d7489382f9057202341f986411e923b7c4ef876f2271023628e86410eba0be48938f490f621e8c31e84c301223b7c2758e3f1eaa15844ef8e63001e0044044808d2076283c3938e9b0aca16ec84f82ad1c39024632091270a3a1d7417c8f49058e18f40488a23080e1e8c50780cb0b1e053c1cc83ef07ca1ec418e83979e7e34bc196431d941e159418e40cb8aca0fbc3d887a30a3a130c71a8aa50afe398c6dc80cb063b0ab44c4896d120e24c470b8d38855b3f2c826427d9bc22442065cbeb1e7e437487a839c81231474320875d05f2449c0488e350ab22b6c0a98efe81231904893851d0eba0be41f282c71e921ec431e84c30ca22fe420e8091009e158c62e831d1be233b477f806b04fa3d2c2b1877d0e4e16e4646409187de19445fc8e9b105e22641f287b10f460154156831d0196024400489d90ee643d41cb42ad913202b43d18fcb0f6214742618b15015613a43b9876f206e356c7e88d9d202e0ab24ecc82f015a1e8c7e587b10986003c18e80cb012200243b78e9d0e4e36742dd8d871b061a6c156cc5f1f960ab44ec890a8ca302b43d18fcb0f621474261856502a63bfc068858f09d201bc3b9839d0ca241346ce4de191e222fc6d5c90b1c4624226cec943120e247459c89309af70c6c71f4d618ec61d944ad4d5b852a45b24ecc78518062762552ce350ab22a9231ec63d0f5e291a6a9c0b50e8214545f842b99d4a28b45f68089019638d42c78d7f094a07b415c4d4b8a56132488a4a1d8ce228726a4c6671861351e3458ed89a73250c19b8e1b22d642bc46a4d2f852e46a268ec0ad055d29a63da8a6882c315540b04cfb9e4a3e9c1f085110a26018c2734a8992d225944aa8541151225b267cc5b119b718ac8c54cbf82a6162a652d0ad1ff1068e0fe81fb04e2068a5cdc5a914fe26b41bf89c0932b10141f3843087e301545298ca4817b00dc17e8c5704ee372488e805f02d602f411c822b046e46b42948146817b00dc13b82fd1b9244740e083f102d601540d180bd132a10141f3843117362ba41e48151026a03ca5cdc6f5173502f617e80a301790fc60288053096a068c1f8868f22ea10c21efc7230e4a0f7a0ecc2fd006e07640fe458b8b1600142c84cb382da33aa4f6c98712fa27b44c141f5800a07d2650c26d22a9315e0e2826d03f9308e20484b10861304e037806b04da07f403083be97530fdc2e440bd817a05ac6634b9b8b52304a2ebc5d721911bb657a86ed0ef92e4e3918e0e875712ec1d54a938a0e142c2c28587012200bc69286d1172527662ac89230ad22492407c0e30a190b6e7b98b7083e315940028ff11cbe0b6c0f88a93000a26244c08763123215942ac89031696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4e389878881330264032427d84fa24724e2c72d0e3d26ae34989de81931e6c0aa8798805f03240174891935624ac3b6895a8f5f2b6c4b1468d922e24f44b38ee712b519f61b48fe28be71ebc513447f88fe1dda125c25904961bea255c5210c52102c4e284a51779103e3ce8385001109d6318868c841b235c17388bb059e1cac6c78d8d058e008c255820d11b602143d6838104ea237c56085f3112109d61c084f117e62b9452e420d91c636346c78375058e235c17388bb051e377446f8513041a23840118ed11e8d083646b82e711761cac6c78d8d058e008c002808511b60a3c1ba820d017e0afa106c8e3000a23bc6c68d8f0046235c395808511b60dd416382e711760a3c6ee88df0ad6144c25589f718c63e2c195810f022a19f44fe88e918e6422c6348275041a002436190971fa6103c18d8df50df931ce00288ef179a239a33ec375051e0d1433e868f11ca31a459f88e698d3422c15e81cd0439318e0028d8f0046235c39580850692236a4fbc0051b1a363c01188d70e56021446d84ab0f6627da255c8e311ae0b9c45d872b1b1e3634163802318e612ac002808511b60a3c6ee88df06922184087811718d22d6c4fa8c6298d3001447788eb185223a2631c82113fb32f437890968957008c46b872b18e612ac0638ddd17823d1c392829118c6100c4fe44ab8046235c3958c69051e236c04280230e5631cc3d38bf30f3612942c5816b095531a647188e111be008c46b872b18e631a25bfc7a717e62dfc657ce970f3531a628980231b762fc2255c3c70786008c3958c73046631a465784ab0f3623ba255c0230e5631cc00b84ab11b531ce1c0837511de005c46d4a5d94ba1afc3628cbf18e5383e70785fa9da302b45f84c59987631fc62c80089b2b23dc6ca856b000a241a6a0ce2f0f0932c66a08cb09d9705542c54ebf90821e7275bc5af033d3ace2b28b9c9d4f10642ff4ea58f461e743cd90bd1d2f12942c54e958aca1e623c7cd450f1d3a4e2b48bcc9d1f0b1c1d14e8b8942054c004441f838e189c64f8e6d02a230d47b585b5038e189c3008f2b001209bc8ab91bf083e40ac37e4e7f85ee3b2a5e1c52721911af65e1849f0cbd1aee35d86bd00111b6620189b28947003c5b28e7f09461b62352c7b11ba1122630386a509121b822e5c06d0b9509ee31f827a9d0f18247ee4e818e4238f632f849f0cc533de3658cf69a4f197c332847708a9133e1f08e3c899b133c266806489f313d427c85671a4d39e61c38ebe9cbf02a409c84e89cab09a430a81dc9c8f14ac180875c9c6f0c0451c4d9d8c82149c3ae89071676247432085270eae1ec40468c9512a60c0c46a80b51b3a38dc71f8e3507de0f947318b4f06aa0e5a71bc96d12a6354c4b049c9939239b2426c73f10990e76198832b029a0e72715d1831df1387645e8d5311f137c68128f449b4329ec6d08dc9871e0e340044da194f61e747a78587001136461a387b11d1d029e05380648113283c7cf84eb01123d525a2cb45140e01926aec21921ed34961c283830011346626484c700ca1c8462ac3f309a905060cb8141208d2fae20283e508592ef62858e130a0d2ee646a869f119d2e567ed8008970f16a430f8b43a2fa456a587cb0f12ad2c5636586cd00110de61bc800895f7382c3018afb00c1134e4c589511616257a268c4d309a20192034cd2900d12c3e309895c95f7055462a40699ffe1d22033c69f130d0196032806900ce0022573c3e509d92afe084854c94d3071c31383a08d871b0c360800894c316bc8598afa947b10246ae43a18b623a02183c9570c2a238213dc3a1060d08a6114827a935f14643a448b980223d52440c17903a121464a18005126905ce01b8deb018e2e1c0a481729083161c2c28008856f27d415b4813804e00a43ef884e848f1e1412387888ffb18e454247f9923a243464a8c2e8fdb1ddc2ee847f88fe2afa3f0c8e905f2245a3e8c8d10ebe23aa3c6c39300111e2e49a88e1103a255a387c3950f3612943ce45cb80de0e72240c737023212043c444bd9dce254a240c7650d4625720aec5271c7d056e27384e909022efa08cc78d0e1e1e2a055c51d081618a45f68d7f08f101363d58c3918763adc00a400d8ad22b52005c6810b561f42004c00b001a002402680ab15cd00ce3108032809b391c0268703002a12f417087290231050611481f8809b005425e804d02ba172c00a84bd009a04660ae8748809b00544d784bc806716a42ff4015802a3a4a018c10302b60d6c2b980b3028100b63b28bea802b0134005800d001200cc0168015110218a40184015809a002c0068009006600b400a80318a4e11e200ac527001a002c00486350ffa190471b85e7006204642c5804d002a1e8c4f0879d0eb61b5c1aa82c70fc2158c6be8d990e060cd45ca47e180160024006804d002a1ddc3bd8d110cce0cd47238bbd0e0500c60058009001a013400a8ed10062220435187e0806318a401847e182323c9c76887390ad6162c3c2800d001600243b287630ece1f8442087ed098a15647ab8d908ec30e041614651826a1dea08cc00d0012002c328404d801a002c0048651001600340048033005a18ec2c58527092210cc1f7804d0fc2156431e84c50012285c2748129023101367498a3b0e061244768804d1dce3a9a02fc52714d101362488e930012) (q (ReplayFast.packedGroup 6 0x15a43b280bf129e02244f980c705f60a3c54b82be93e743344c448718986031c17d828f13662b1c2118ab28fa314b4240ce3f158a0fbc79f413f817e253c87080890a5a02444bd8dbf0eae246430289f310e102fe48184f1011214b4048848112e61cb43e882fb1b7e45143ae87a311d626247ca819320d20a3c05f8a77051e1e8c302897b1a7604fc3338a14817f003c05f8aea827f0a3c69180650e4e0864740865f0db6430409f4a77931202242e38d508fa313c42408973011202444bd80d7123229dc3af87d110e2182c4f9c9f315f72a0c1a582b113be1dda541c77b0ac6366253bc93f12320b2414284f1090225cc29687a3131241e452b895d1c6a2b1404d8335132d1206296809112f61734641912520f226247ca848085272cf41f9876f14a602a42774091920645c45418973127e29dc4c48089052614ac68482fb12320a144b48d09058e253c04885a9182e1a6c8844a839506340448c4ac7857e03ec07c8147015205c2541ca7712d224fc31e88eb13122a0c19a8ac51dce2572562c52b01aa156471a80a922152a0e0c9872d158929de3d18dfc94e716c4364826314022cd4064838d172a162c24e89da85270a4c292c6291c1a12ac060c0c11eb10a4e1498c8b060224642928a438f46377a292c4cb12ba1c8404489891e261d943148c1914ed0a4e17d80c705261c9456384cc85270bec2928deb1366104c4e0815505261c8c89949c19782290a149c5251366104c6f5815522662704148829315f5037617480dc9487382c2828c78943f05548b440898046261c04489890e6e1ce439d897b129e2464215c6290816288c26180cd085612aa044ca1f12f61cf44a784c30046261c39f89190a42451447580051486291c6df8dd1145e02244b98903127e16142c3800918fe023c40e892c9487008c3d18986943f008c4c3852700462d4c4c349b9989e124c01b90da912b23d41b18906909324446c1890c8c7b0c0c64544ab895629da2c6c4051c1d10ae2d985b500c905762088d3081ab03540ae40e5826a2f5206ac0d5210636a206ac5590be600148b280d5127e24f44a1893701ca30a449940e58ab2459406a893d0be624fc47a808d0a3a3b7c62e88dd109202a45e5854e81ab15648b284c5000a171c06a8901130a039429584e71c6a287c054811502e2163404688e905ba10ac48b9099050a290a215c0c70855163606a8967000a26142f985c7129a15ac6c58559098a039429584e7143e045471a80a501aa17cc0028f63112a01947fa8c2d07a216345a1909b16610a5e2b5859881ab0354072c5271091035606a85f301ca25cc00289891206156426285c70a56139c71a80a50c7a023447589b900ca3fd41ea8565052d26e629584e707c23d8c5d9897a8c7b03542f98005131213142e38f950c7a3d8c6c5463d800a17cc06a8989129e1ce47ca8559098a14ac2738e35014a45942e3806507aa30b483840e58ab21314072852b09ce38d40548bca81cb17cc26280050b8e212428e80e50c7921262ac84c51a3518f64c4851d1f2a2a1c03285ad052f30b4554891881cb1564007829681ab149c424855922ca13142f9800509ce38d41f08a1f021e045c08a8e6302e22f2c31e80d501ca10ac5db8a830e5a19a461889b888570bec3ae842b01f5039600288490ab213142738a1f022e045471a8e6322ca043c0b88bcb0c7a035407180e5165225bc541873717120b6a072ce350ab213142738a1f1cc6038c0728849022a45940878171179618f42e38a7317121d74648864111c630ac6f94a739866023455988d914e63e7a06ac69f11fa3e0406a88d68c7b156426284e7143e043c5e58115022e212434f80050b8e3d8c7fa863d0aca16cc1e88c2d168618ac5c888d71f0223f25c8d14f16522dc439d8912909315642628005120e149c2738a1f021e2f2c4bb8d9d165223ba2e3c527109200147e8855922ca13142f984e71c6a0f8450f810f022e045473181711796171c06ac08d176e451406a45c78b221c5c3838b91130225c447481930c2a171a5c8c7070ec623bc4c489770cd218545c84bcb87ea294c7a04a07927a1d8c4a1459192021d8c4834297898a001408b8297140e39742c685911c3e19ca001c55900061dec2958f3f230234ca424cbcb0f46123c5e588910be61e8c0478ca312f2245c44889011796020449e85f31b761e8c6eb897110923d24474484984d206bc30782c9109135863d18f48994722445e587690be61e8c047890f11f225646dd8d61226a1d7c4a28ea51946231a040c7a3010234141bd84831b213b0e19890f50439375e79d89df0d2e3b0a047c28f07162c4c3cd84a5217a1b5c78b825511620ccc1a6808f023535863b48ff711c12f2e6b089850ed225824f9c73f0be624fc48188eb1302450414281af1bae16944c489f30bd61e8c5e54ed184ae075a55cc73f0bce23d44838e2f15713b061b183a299b71c943908cda9beb0b7c14d42e385c6230c88988bc85c737d417182df11b937d647a82e911ad36ee4ae87691301369e2c28da69b431b3c368800898e73eb42098b6698d344d43d18d9c98c71e8c6d04bbd887a3b0259ac5b104c61b2450081550b161c3c59a84a116cd195614386548be718ec2f94ae592a612ec4b04adb91f223c452ec8f51dce23ea513c285059645424fec569153927de49a835d1245) (ReplayFast.packedGroup 6 0x1ac128825714e60cca707c9030b4e23ea705c3051a0e235c47888ff060a2be429388fd0eba1d6c31d8903211a1e8c4834b558f0222545aa89d4960b274c5824b558e0e1d9447c88f511122c145aa88fc95731e0455c4e099e9607040a04bc1934622345e04df1a02e04626ddc135065d2ae647f8ab911e132c6658894c9b6f207417c45818b0224fa6d4c93b103a239a6ccc917165224626c8c5712261360e04490689abf16c41478c2d0eaa042c53a821922de43040048f3918f135662d980cc9a030fdc2f64cd7963623c22b9c4bb0ae602cc27b49d1908220bc4e880088adb0d9c2b64cd38a4613340b94add8a3e3012568c0a501f12b1620183e507512ab61788523006e2b640898b8d099a05ac6f58d7f001129ce361815d022e16d45688adc94a31ce466b460396ce033415d85b30c0528a631381c70c010ad639182b4943b073c8a98e6e936b0bdc50e40c1936a142c28380c501822d0a4dac721136a133250ec0c7139239b41bfc4111c750df61be837f0011092e35f861b1b6e1eb43ca824b110127764ee814b001d2776832814b002117163e48a1d032a17124cfc72b1f4d24c661a82bc925718b40fa47478c4207d22bbc57706ce1e22184c02306121d1a18ecd251d7d0c2617c892f059e23ca17cc3091256247c18e88c1011a248449289dd12120be46ac430991b60c74495891f061217cc496848f0f462ab4498492b91e60c242f987b11afa24b4528892b11b6334c18e88c106121ec408d89230c3a0a945238925133e2422404c61d0a4e0fcc219843708121ed218ec3091a020c72149c48f0a560a4a18ecd33061218f446d852b11e617cc496831d12621e8c5148927165224ac4048a72863b249448f8909061218f446d85f3125a09a44798c17066a2b1418e4d599a0e0c226abc15101a534c66ab82c499b314ac4d14cd39652249a606c7b1091d2ab649288c102ca1b7c18481db007202ac49085150ad6352c4848cd9061223cc05589210e7224942b585270c5210d45f5843707ee0fcc493872d20ce16c4669906e94b305e40cf46f59e161df2303c629099612aa18ecee712450c26184831d0c0e0bd457c4607923e249418e8607061217342938dd107e618d44608039086e10cc0b284a9092a1ed437a8a850e4216bc36e8783172215442b285968f6b0fcc85f84b7150a17940298eb6863b24a430388db063a24b43078909061223cc3da8931144e247c5568ef08f6b1e8c6e88308863b124447983091252181c46d8909035e1cfc18e87b51ba10c76484891f063a3822303c607011a2482303cb3b0c0e0c0c46082ff123e242449289dd9a9624c40028d531245181e57c83098c0e1e8c7a48308933f354c49048539a7a2fe2184c6070922214c494892711b6182c2938309118227743ad8dbf058e267a4eec7a30c0d0c2630387a311b6214c48f82e901ae24b4134892914b22a0c19a830890a7249c46d8607092224b447985df1e09181e2f9860690370f847e24607926224a4493859d125a181c60689230ab2206c490808d1dbe0f844798d5f1f89206e49486a313ba046c48f8737124e206c44788531676236c4798d5f00912776492811b123e24a448489dd1a62023446089211a973bbc5554c0d924a24c43b28929125a1a8c6064a59923e24ac34e89270cd22962699c52d1c6d34c608d8c118a5603ac18180d5158a38fc71a882101ca0d4c18d8233182133ee3958ab6912333ec44846f78ece1bdc49247bb85da269a37bcd870ece1e047e88d310f761bda5b4c55920d91bde47986f716d11eee6c385590f023f443a187bb0ab2131405490311042112c8364d318ab21d0c2888519211e38d4460844b015220848364d23838e13241624d1d8892086a68dc38105e20f02684c2e1134d2e6e5cd8bb499f700147e847e985ee148c0b941b98fd206e2651c9130c262462648c7a30f35320e0858726914b1cfc4524c338e7e37c2617c72919f5201e3968806811f00140474a93800a2a4a615ce3b1db9306628a8598982f0b2476044898b3a12225eac5f31d492f2e7d78f2e978738ec819467d8ec619f215bc4c5056d01c639c8070954b13145524ad985222b62088c11122fd2f06266903a976f13447fa4a7194e234ba075c4c501d52ece6c89164972b1ce4617484d8c0e21325c8c4cd1fa92e161478e7889933ca471d411b9ab20352085c4c70235019608580648223044403240cd819a0192051c0a300c902960528064822f045c0324095812a019208dc4c900c9022e04580648127024c032408381060192008c0110235003e007811a81a3003c06840d3801e034a5a9c4070a461432584cb0912f52cd63408e80966326c4584cfdd0c2223aa563c06f00d6162c5c2474f806e1d3a093c131024e3572559c09111a12abe5358958955b18d429383f317862ab4261803907b1225644a88f0945f1eac5174a778ae224341b189328f9b1f3412280648c473aec3114a6192ca33944664a15978228dc032410d821a01924f9c77d0bca0cd4584462380121b2c31147d189060f0c1e08133046a015205fc4f10ace02fc7ca455b8e460b040c28aea827f347407c40eb8152156c27440bf800a2572048c52d1c6e240c05f894f21c20224296813f0f462624048892d20d203ac39689730c6a0fcc5578d4b14c1024609f89690f46262404887d112ba))) (q (ReplayFast.packedGroup 6 0x4c2dc849e915708dc09a8054907f1314393817d084238d241bc10d014e43aa35ec4d1022e15348878a0a85730ae43c2458d81121e12267cd45106d0ae63c38a770571062e2d58e210d0221d42ee86bd0cc502ce0c585f301660e762d586350d022a120c5c5f30315079614781e50efa139c89b834d0e42042c10c883f1d020e720f2c56313be0d2c14782111a7622ac5bc83311d0216e404584ea831723bc4bb8907031625fc2938aaf128602cc4c48269099e0b74305819312da39540f2881d034e06bc01a82f9123a2bec1478d3b0b1a158c4ef87730ede08445ad88ab16f20cc41aa83891d0216e483285a71bde23522c6c5270b1a0cd479f829b07de026c277458d851e34ec3be910b0d1206942c6872121f6042a2c6c245014e13a2267c1930e5a133c71f418b8be6062a159cd2f0e4d062e3148977120e1cb405985b11a0e2b840c587270566325404282f90322163469742b3a0de0acc75c418b816616c455789430c52241c4bb88ef0e4a042c0c581cd190a36dc10c8d5f056222aa0c5c10b0e4a02cc2d88ae1155e123c3148977120e1cb464a808505f2086412b87711e7e44dc53a865f07de062c66185f91e1d2b8631484c309552ac60d38e54955f017c1db80b2941b101469749e1898e13a427380a910423cf24c2c5b1201924b61168660919f0534007449f8cbe198c24f8454873b35a436d40218d36008455885fa84af0cac20e839d04ae17f2455c32b07120e1c0044837992a1e12414c3630195202615c8aae8d5300e43da43fb89ce0a961f08d4281670a9405983fb1b3a23ba1fdc97f130a051469989890c1e16944a18f8112ee3b3c1fd468d8c6a0fcc52680f11dad02ce4c489851b3a23bc01c89070f6a3e5a058c0b301621f52152c629130a0a946ce898911de1a348698039120e2ca440489768d1b26244778907165225dc683829306090a9606a87b1054a391c523875712a62b946a28511225116064ab88cb1aa6244a0ddc06f00d6162c8c241458b022f1c0dd8145004226146ce9177229623ba0ddc1bb0b021a6c74485758a4e36f41f9810b02f22bf20eec9490e5a23da0ddc14500422e742c08bc6828b16040108bc7131100860dd8ab3011203544678021123207742ba894f016a05122bac1bb01aa233c3c085811c4a15a401080890b8e291c3d8907083bb06ec5598091202e1e047128515129e02340aec039015500860dd80d5119e1e0404485c71c4a15a454b802103762acc3c0808901aa233c2c09017146a37fc712800d125a15a40b2869b02ba20a44a7415d851e057428e84c3141a03340888d310a1500860dd8ab30f02022406a88cf0b02405c51a8dff1c4a38b4006892d0ad2260435988af106e21cc2e385550aa615d43c487c906aa0d0467f802111d506ee34f80d513c21a3459d869f01aa27846ff90170f0238945708bb90d1a0a9c46788ab10de1aa435585e70b8e23a401c826905d202ac4a687390a2a38b440491770c2a064c25d8b3703ba15cc0dd4ae181aa233c3c085811c4a15a44f08dff0d3e171c66082fb15c12d561fb8a5093c31a7c2c087b1054a1e043ab85111a560c0406a88cf148e35144a684bb205d233e4ae869f12b516062c08629202d1606314858112f625e468f86412292306a2c0c9e10c52160406a8d1f1c162d543148e0d1c1e160434e891713c2253434d8c9106aa2d3c69988ce9c1b2d5434d89e10c521604648835501aa347c705869d122e0a141648c6b0c8223a24f0c6290b021a6c5aa8c9113c21e8c52e884105f20e0c707808d1c3e38348914e1f8c5202345aa869b1922278442083831c1e1e8c52e82f906aa25ec4738c431a3d383e49f893d0d3a24ea706c69d11d221f448b457d8afa242a705cab312ba25a44a78d53123137be295812f014a03d26d4c8f9117a354c478458196aa1e8c6df87a31de6160460dc6290c6a25bc4b8869d12e5160634d8c9107160be41c083550c52347c1718581130223a4140893c8b03160434e8da897df3ac44a34bad92ae2ca447c4b9d975a25fa5aac989175a18a44bf4b45851e2eec2628c2d048a2d1408b8b850a9a39740048f7717dd2c3635b865e9417282c87a85490a9a12740044a0b822a282a3e9c72509cd15de3168b0c8aeb15dc3e98c770ae92c1639588f490a3159c2b588508f6b0fcc31a8527086e10cc24a87b4933b34bc4ce4adb87da178a432ce0d0a4603145c3850687572194697425d8756235c705890504ba23fc30888f111ea45044e9874a94bb1e643cd838d10810eae46b8e0b120a097447f861111e21c2480083ab120e3b3c48288bd11ea1a6c52e8d1f0f4a1a2c5ab855111f63a545ce4a5d8d0216ac32f88750f2b0fcc19f43ab95b6097447f8e0b120a235c00281f5120e2d547178def0d3619ec1d590011c4216ac86343ab8c223eea12ec25d1c16241445e88f10f2a23ec1d588f68f2b382c48288d70f2a240c30c89d31f351e5612e8e0b120a23c447a914111ae1e5452e89068f2b2eac35f87a514f6293c2c380610f2a2aec47e4a738c323924345890284bb382c47888f5228223e412e88f1117a02d44828005120e23d460d8b0484bb23dc705890511ae23d447c8005120e2d5434d8895117a09742d88df71c1d097647b869b11f200147168005120a008c5fb8df70816097480087230b6a180404281d111e6) (q (ReplayFast.packedGroup 6 0x2aba2edcd9511f50dae30285dd13250ab63d98d7c80f318fc77b407592ba17cc4af407382d635d422b405b855a02ca02ccc2510921e1202bc3bd03fa07fc0e08f1c807f21043f5403d851e33e201dc03d10fe00ec4598073215e220a01ec03f112e01d403c803d113d00fe01d88b300e60234441403d8dce306201dc03d007e015c02c805b00760dac8ac85db0c12229c44f87291146225c205860500e6220c28d80c121ca1be22edc03d007e015c02c805b00760dac8ac87290f950dae1b588870e561d2403988830bb6229c288889a8f970dac7ee45db910e1cac2ed87f7115d176e2ed889f1172224c03988830c661f2c445836b1146225c03187d306ae223c543874900e6220c288851910fe0fcc5628aae91731ecc45c4b89821e285a511c51b07e6346469048b980e6220c319868b1d06316c4fc8778916f16d455748a38a261be244dcd191b7922065628ead07e616bc557483f9a32266a3f6c2770fd91fde1b589b08fdb0bf460747d386d6438a3e6c2bd1a860b123e5c7cb00e6220c44f87cd0a221464289887f112e0bdc26181728f9b1f4c44347cb910e1cac37c889f0f9a1f2a3e9c72b0df11f3671d87250a221f3444f85130db2225a3e6c51107ca22e23e5c0731106144c44b90e50eb3031c78d8a231bda12841be46f986d61d22373c5670ad637821b5c36b11260b84443447f8ec61e221d5cad919a50dae1d588af08fe0dac44582cf110d0dae1b58fa70bb71cac443447f913e01cc44185110a32144c43f8897110e130c167803711162e340638deb136605ac51584a100110eae44f888705ce21fc167888b08fe15945f983ab116d11fe6d78073110618fc03988830a262ab444b43ab8ad63592022c0451c750dae03988830c2618344518b9b114d0b66138904a852f09c40df904a80ef38ec1f287d280e701dc45988870e56015c02c803d00b600ec01f80731716184437c424b898614ac6f68b89029204ba04bc5651bd901de12588b7012e1a6c64883550be605143d180770a4e177c541875b11260cd4747409780ae016401e805b007600fc0398b8b0be6025c457424b80ae016401e805b007600fc0398b8b0be622bc3078e7683bf15a46a840978c1e3992039c1df116617cc04b81df1166221c0398723007a016c01f80590076015c3e581db00ea01e44578b290496228c0be861d1bce067c2ed8053009e03548dc82971136154445b867f113d0a5e3d1847e8497077c3e688b283bf092c44381db0e56077c45786191f7d077e4438cf503b601cc0be819f046e0a5c30d87231bce176c443872b00461c945ac88b7113e02140ef888f112e30b41d54297910e01cc0ed836a8497221c03981db05b222cc14b88af04960dae1b586e582fa0682125c297115e221c16c88b30e56008c039872303b6186c720817d1bce176c1f38d2f1c76223c1258017116d0a5e44382d911661cac14b8ab685b301cc391803d00b600fc02c803b00ae025c3e586e500be22bc0a287b100ee01e416c46e580be076c8b88039115e18543da88a285b30b64372457587ca139a16cc6670cd2228c30e87ec852f221c75288b305ba224c3d88ea511660b1c01e805b007e016401d8057012e1f2c3ac8c150fee456445781450cd22202039c03d007e015c02c805b007601cc8ac82971166185c7304297807a00fc02b805900b600ec0399159107e063414b8e070c2a17cc4574297858e341a0efc07500f2144c14b4073907e0b646e2861f0b52063403988b30aea17fa039c8af0c3e16a430c807700e617fc0d381de85b33714457809700ee01e459e866705b21b9c45942d99b8a22bc204883f031a186403b80731c0e077c16382d905d6069c445889306fa0af241fc887107e22cc67acce3115e0dae172803d00b600fc02c803b00ae0dac8ac81930c2e381a671c72b05d1220603b80790c0a1b9241fc5f30f9b22bc04b87cc8dcf051437347cd807a016c01f80590076015c3e586df028a01dc03c86e71cca199c33486051c52228a366c5a907e114b667189dc85d30b9455b409783b639e404b88a303171a0471085b1031621d417489e7107d0ba63408e210b62062c43a865f13ce1b341748179110213443e642e98b621a0475385dc812f39e467a88b3076e224c04b82c705d21d74296887e8cff15a42cb40978cfe22bc30a85bd03b6025a67ac67f115e185439486f99d4a3f7233fce7903b617cc45987290c2e19fc3d9889305d63f7233fc5b10d6e19ec32f865d0df61be433f824908e209e44fc8cf49cc3221c1728e609cf339e474a8ea585ca221a73cce791d2b18a44594e79807a00fc02b805900b600ec30f8abb22b139be67288d49b3b16c476a40b39b3a02ca724c4531a5d1f5643b883b0fa938de05384ec943f45f450f4e1f8e7a24ea3e6c5ab0f99383e2d88b0c9c1b001442f4dff850a31aa6f7c2ff1b6f149c65c4d6987ca268c2754d4385ee137a698c19d1c6534ae55b88ee973718845cd4bb789a22edc6dc854c99ff186c0fa4c1b97da28b40a980d0973713245cd4bc78fc6162c2a34bb9931647144c44baf9286262c4c4896d120e415c39589b10e923f744d383ff12fe1444302897700c616a47564b9d85c23f725bcd0d70eed2cde22586870aba428255fc4d1027204d455f845301312b968459075057d2b864708baf12452abe05284ea94ef) (ReplayFast.packedGroup 6 0x1f22311c03b137d181e01d89b68be3352c45e45ef926e214449945c9979a02ca13ec2f9023639442f988f104fa30448434517805a2462216ca7508ea29da1c9c2c107260af21d5c2c11aae0af21c9c39301a50bae576892e85ab18fc2164249977225da114c62d0b62188a062c16b018a03da013c7ad1b4e009a0f0c9dd0a1506ae3a1836b1fb905ce0d581b511cd03761248228803f1d0c3a587a911d6007c4b9403f8e861d2455d89908057237c55b894e804f2bcc004402582e621ac0138b3d10c6009c0f08877004605cc435802510be13146de80dd0a2200aa012c0270d1621cc340886f004a215c01f87a710f6078443b88630046334206ec1e110ee018c42d817310d616a430f8cee807f009c0128857005f1a544fc80298d2e277c3bd402790c6078443b80290756078443b802302e621ac175802f1086009c42582cf109e26d4015885a805f07842f78876805300a4433402783c221dc0b9886b0a26009a014c1e110ee009442b8a3b134e21ca012c0251095009e157885a804b078443b887f03c221dc01282e1109500960b9886b005e042c0e681e110ee018c390802710f60e7c0148025007e145c42189ef10e60374423861903c50376316803705ee3d6a01fc02f03c221dc25c80630046396a017c02f0b92216a017c02710f600bc0f0887710c600fc58e8842807f05cc435851f1bda211401f402f83c20b5443b402790c6078443b85c900c6216c0b9886b004e14647088842804f00bc4238025004e17c406e88428be3078443b85c900c6216c0b98e1110d517260f088770046218c289802a805f05cc435802f0c42172442189b510b6212c43181e107fe21da2e4c1e110ee0bb4425872b0f9500be43381e110ee1ca40b9886b038e18b426485c9005e102420285f10c0e210c17b8ae521aa16d461a460790b6078443b82ed17b517c62e4885b02e621ac26481e110ee39b442582f71086145c550402f82e621ac31681c703c221dc2ff8b650c0216c42d9869b10de1d8c01790c51a4500be0f0887702e621ac01790d50d86210c3dd88728b9305cc43584fb8c5a071c516840b09f6289227ec40b0c5a0bc47c989c909f72d946ac42ef881616a45fb861f0da617fc7b4915a85d705cc316886a855f18b42058523018107860f0885702e6303443541e183c2216c014802705de213c3a0884b050a0b24157402b804e00ac27d8bf10ad60baa177c17310d618a40f0885b004a009c59d90d3108e210c431851501b90bae706887a83c305cc4358ddf02e621ac0f0885f01aa16c430341e18f62215c3d1887b0be6218c0b9886b0eca15a43148a4d1552213c63a80aa82e713f442d85c902e6374c43382eb108e182c17782c703c2212a177c17309fa216c2e48a4a85d71fdc0b9c87702e60b56395884a82e721dc01185c909fa216c177887b02e61f4c42182d505d617c4409884a8be32bbc2ebcac110810bae17583ab8bae211a175c4fd10b6172417585f1109d0bae063863315dd0b563e9884310ee13f442d88570fbe0b1c16a82eb109e0eac42347df8fa6210c43b8b6310ce13f442d874911023f723e9c8770bde1f2e4d788628bdf0b9c425417390e605cc42185ef139505ce0b988471662175e172884a82e721cc30684fd10b6148c177887b1fba0b1c2eb884f018e1d64266850902e618ce51588408baf17c47ee42ef85de213c2eb85f1859e212a2ebc02905de213c01180270fbe212a177c5d709fa216c17780c70c661c942668759108e184458385f1058e0b045a984fd10b613340148b47093a129443789db1a591d6617b8ad88c670bbc27e885b0a4626cc20184071c7617c442382f71e360df40b945f18bae0bbc27e885b160e0b1c1758ddd06fa215a2ebc2ef09fa216c28885d700c62f241f9840317ba2aba2ebc023005200ac3e942ef9086175c42382ef0bde2c1a2ebc84309fa00a4015884b05ce2d8c55088670a2218e42eb88828bdf146443145c9909617bc43b85c910f617c430687a510e517c62f788770e5617c45ce88568be3172443d85ef10ee1cac27e885b10c63f7467285f1059e0b94421884f108e0e047a98e3a8be3218c2f788770e5613f442d8fdd19ca0b3c1728843109e1d6442345c98bde21dc39584fd10b600a4015863310ae221c16382e7059e0b94421884f108e2b6426685f110de1f2c43985c90c0a2ab22e4c5ef10ee008c014802b1f4e172428888670c7243223e5c0230f95223e5e487591117100c71d488790c617bc43b8b6310ce1cac27e885b19ca1d247ee8843110314443028611108e018c44048838be221ba43fc2e10046204a319c5ef10ee0b840118813073e1e042f787b710ee0b845b1886709fa018c43f8633110621bc551867907da38ea441c029005617c243fc5ef10ee1cac54788468bdf17bc3d1887a8bdf1cdc3fb8847005200ac2f988730d4617ba3fbc4fd011a216a38cce33033a277a27ec71910be12ec39e8027005613f42b388628fd70e0c1e247198e7a009c015800510f61c6443b88630a2622b23e9c8670c1217223e5c029005618348424719800a21ec431856b0f961cf4013802b09fa13ec38c85151086434c427811b10f62aa442b47cb8e7a00a401586050fa61f2c31a88768f97179c3a181f510be12ec013802b0f963aaa3e9c5c910cd1f2e28988628df31c84373c5af0b5a)))) (q (q (ReplayFast.packedGroup 6 0x8dc3d387b3075e067c5e8827890ff0fcc242487b890a1814542448d8406081c246478d876221bc3c6892e90df1214302886f0a4e374468c899b0ede1c6243bd01521e11f8e2ee872707da34ba18fc4c50ab203543f1854d15460c7c72c45f191e217c447b48738b160024801879c90df17cc242886f0d51016e3d1805a90df18142428cc10a5617cc1f987b501e21a3627784eb13be2d7408545838d1a1ed2242c605076210e482185f310de1f544b1887311ca149c3078b410eae1d744b780b30f62160c24280d71a1621dc4a484c30a4921de3838aaa890b17cc43986050a4e1d5c3d88583168202cc43787d511ca183c4b7875d12c61c1401c8aa5060a02ac4ab81dd001a0be42428b9490e71814437808d03ba149c8a290af1e922d0448988cb0f62213c059486f8c0a17cc396890311f6185446b8527228a42bc0468b411d5223c445e81dd0166352c47a485b87622544423c8d31aa625aa40ac5b310791a462b0869107de437a3ebc3b112820d744a8870714be25aa3c6c7050019188e4b585650ad22dbc4af460b8c161854686460b91d6182c4bd45fb9706250227bc8cd12b2354c48a439187221e32270c1bf222112361fa83ed00aa020c09188468763269480084390762144c210c0630a221cac1f9899b09d6277c5ae89d311ee13dc05243b1a0021cac3a184390762018c47b84e107e6146c72b8dbd09d6277c3b788ff16ba1fcc48084f7014a1084676848d12061ecc318871904ba0c34575448d8e56029467684210c1a123458287a7120e2d1c3a681a7058e0b0423544f7880622a2270c72b0762400447b84e114a6158c72b44e18ef21cac1d8900111ee018c27083f3200113863958a0313f223d43bb89df046e2d742f185ad091a146c275448d8aa2138467680a50a123acc45e43b18872400438583b10ace1c1427a83f711520f3c24684f70e5617ec3eb890710de188c2d488150d36197471648158e0a30f2311c72b102a02b4384870511fe2684717874d0bd60b1c0d3862310b623c2437ca3b0e5640041d885670bf61f5c437877d0c621c6446b8a731f3521be39583b10ace400421c887310de0fd486f486f8e561c1443748738e0a1584437cf3f22551f5e39588630fae240c435cb5916ae277c11b88678c6238ca431c7a714661de42b089f88faf2cf439588f50dbe1c2c38284f507ee219a2fdc43920021c2c1d885670e0a13d41fb88a909ee02b41e7848d0e56294c34a86810d16240443589f9069a23d447985fb10c61f5a435c72b20021a2c48186811202294c21c870b0762159c38284f507ee22a44358071120d21ae39585630ef61e9c47a886310cf26847cd8f2107e618e41d488bc90c7158c2d488630c0a29cc2ff88d70382029c1f548638e863e6c3a689ad0aad1f5e40a88ff13421f5c638874d11e2069c163885b9c760b022fdc69b1a3e16a42fd86050c423e6a42bc5ab0cb91fce1f985ab0ffa002a3a3c70b091a30fa34fc0a90275186e0a98b108bb31e14242c7810d362ffc70089db12de16c40858c2c87631cac21c83b10b26400426285590a9a151c2b287e30bb20fd42428abd1c7e125c731851f0b15176600289070ab2389c3828fa11e7e38622c9c72b11f10ec639588f90e8610e426285590a8e15348008a530d021a2c09481f1076217441f6906e89171d8c351873709161e12033c14500cd151631c871907d73464718421d8a8a0fac0098115098a156406a87e3142e111c3ba81f1043a152e79f86930ef915161f584c519c2114c2db87e313ea0844807823b1db5110e4c18901059e245a1f5c11507d6156450b43eb888634bc262815502a639c41f587e288871314697806d1426055408a83330b260442033c06713050fae08a832d1d3a112c7dc8abf00a90876009806b098a27d410e87e31db6111c79f43cd818e46cc78c42799316246c80b89c682ff0c3c1e6834b0fe605fc3b9819f0e8e216c26883cd0ee21dcc79f8b370bba2edc1f5811682ff24bc3f9817f033223b442b82790886151461644438fe605fc79f83cd0ee22ad44c1800513160664476834912820d343b9834b07e218140fa861b0bb2261c254869f16c109e63f9819902f60a541a483cd0ee21dcc1a58f3f000a0ccc8608387088609e42a584a5092e3dd42ec86fc90bf134408b854c90b700144c587210b5616a42d6817f130625f47e781170ec61ab4537854890af076c49783cd10b63cfc1a587710fe60fd40cf885702fe33fc2ee485b8ab2389c72c8a530d1607c45c447f3879a1dcc3b887f30b5616a42d685af03ea045c5db85e490af001486144d392d6254482f8567000a257a012c9511076234c68a802509a50c4e6c688ed0626246a428c4c51415213e49c8d4b12c5212e1a1919a908f1ee431947d58be625ca058c96f1272239451388fc807700ec3ea4025804a00ec05845c580761712421c03b004a2ef219cc03b0671204e01d8c328fef00ec45240498076009402447df804a00ec6cd47d78076009476442158076009410a4731804a00ec39847d3804a00ec63b47cf804a2f4a3e5c03b174d1f260128d548f8700943e14001804a00023dec0250f791f0601287c08f7300943dc47c7804a00ec4de47c5804a00ec3eb47bf804a00ec3e3405d804a00ec02e47bb80761f3a020c03b00811ea601d87c48e9700ec3df46338076) (q (ReplayFast.packedGroup 6 0x1f62ac84c51d4601f226cc4c50ab21534818812900fb05fc5298e26804b0ec403e80250c3e410a246c7250f4e0e045778b7f0a0631e2242c72d11e90e4e480872d12e1081e1c5919514f901f6314802480b71b2c3324025804a016c103807d020d0ade481872d0fa908fe12b819b0b02354c39688bc82cf239439688d6820f081411f81dd020e066c0b38db101a9041e0ee820503361e8c3d880b3020e1cb442788ca847f291c0468a4d02471ec4182407d804a048c29280250a561d5c02d820702460adc03e82278ede416c410407d804a016c10381231c8e14ac5a080b3040a07742b5823f0c7a01f421c8227056e1c14383865d0d360ae215bc52b168202cc10281dd0ad617cc7238705173d0a4e67986e30e5a3e8a132c77d047a277a11fc0b30be61c14383823e84af23e43968956847f16c483840bf817e253a03ec06f0e4e01f464242278ab22f1a103c02521a617cc59d80390156009402d90d302462cec1028a350be6021c21c8705040e240c47a88d70a4e2d0455280b311f2003417c8c2d0b6205146b38b6c840f1cb42938a3521a6081449c85f308721c143838b41154a02cc6a28957001a176417c4123804a1c1438387210216048c0e685270bfa2d0434d80b31b9e1e12102c9630e5a23ea091c0250a4e048a0cdc9130e5a23c20b3c5810e5a3872091c05b004a1d5c3d88b411b9e02cc26287af01661c14383872d112a1e22083c5f111e9027612b8219045e1a6202dc3f30872009418f85a90be61c1438385dd1a06178434a868113be051476f809d020e13b4455805b0ef5041e085819915f20a4c3528304813b17cc869809d19b61aa204ec5a91a06277c3c14025876210e482185a9020e0274012883d20dd009604e83b1208616a408385dd0d16261c34089831a06277c34a8a530bc200944a089050e4a042c26284c3033207340bd895f12a23a24476869b024613bc294830d126102761d890430b52041c2ee868b130e1a044c18d0313be1a5452985e1004a2504482891b013a1c9408584c5098606640bc817b12be254447685fd0d36048c2778529108d048e09183b11076021c5df88ab01520cc4469892f006220c41328842813b0ec482185a9020e10e4393883d0139041e1d883f3208500961d890430b5200942618cee813b177468185e114a6277c0be8e36804b0ec482185a9013a00941f6816720dd009608383b1013a410c51d85a90bba340c55e8a530d02277c4af8351130613b4277843f087a1dec08587a702ee14a4251823f0049041e1d8809d2086254451d89870b5210e408385dd1a06294c34a868113be2efc1a88983219e1dec15b87a712be01c44c541078b520fb426e906e813b410c2d4891b020e0fcc26985dd14a602a404e41079236410c26985a9020e059c68189df09de14a404e416792a225ac51d898707ea13644fc8e590ef6260c61487a71315041e48d90430b521c9c0b3810702fa26a20b3c3ed223e1774276876f1bad041e2d48727012a059c27683f513f2059c083877d14a605b409d41678ac6294c59e410789a60272057c4d309e902764a8870b11a634544f84087890a0fcc1d8886f090a066c345898714a6158c13c8087015e25f404e87710c0a17840cc817d02f205ec0b38f330662041c642916882cf0ec4242819b0d021a2c4378a530ac609e430285e102ce262c0338e5712a21a5c21c82b7172a257a0b3c3b110de021c242819911da05ec0bc817d031a066c345898714a6158c13c80af12fa02743b886811306048c33389051076181400287a712be25042fe85ff04d21e4c0b3832b027a24bc19b88311086080c11340af8c1e31544764087833602743b8848514a6158c1d8886f0d021a5c0858207000a257c043892f040a3b0c53e8d2f12360fb427680a91cae216a043c3b110de241404e82070f4e250419b848503361a044c1800512be10ec21e810b14a6158c13c868b130e048c333883b0c0a021c1ab835b06b2246c3ef884304061c9c1138e3b031a2b7a043c3b110de241404e82070f4e250419b870d0e0e0c441d8886f090a066c3408983040e00144af843b14a602bc1018086840f0ec4437898b076212140cd86810d16042c4378987130610e4382862316e1081608581290c6e0192057c9830ac60f2c21f883712bd021e242819b14a6048c1d8886f10761ea43408983040e0814187810b0ac61a5c21c870d0e1612343e082b709da257c04d80a910861cc404380af11a5027624283f3090a066c52985630ca212140cd8a530ac609e430285e1076221bc04e8f3b125e1a5438584ef09da1c9408584c30ef606640bc89f90a521f5c522830d0726262a13cc7210b5a16bc2e88e36833712140cd86050eee1de44ef82371c65066e43784850c0a0ec413c887b0b5225f40cd89870c1e1c64476419b876221bc0cd827912d615644af877314762d644a0878d1315066e302848504f2277c0cd810b076221bc3b987e30c0a277c0cd85511c6616a44be85ad0e46042c4b585d3033a08ac47683310c1e022c4c384eb0a3614a451d851109a617ec4694279876221bc48284850c0a09e43be83351e7e0d241fa89410bba179439085ad0b5e0634276809b014a37d44694279890a181421c82790b56205c7104279876221bc242887b0b5216b42d787210efa24bc302870710fe13b42f28ced01ca) (ReplayFast.packedGroup 6 0x1c1c0cd8ab90e5a02c20eec029035a021c2958707011a3b340ee87a30166081411f8a5e812b1cb44b74087805206b42f982b7005201f41db8645035a0094043870b012a0d541028213047e02cc3d18c910f3a2bec34d86d10aca0be4420835906b60774120872d117a23fc28a8747187e1f1c1e78f490fb2059c22082690ce21b8a120c025005206b403e8095040a08fc05983550f461e7464886d1108207741db821315f60be41ad83590aca1a6c32280870e1625bc46585150e8e30fc7a487c7079e3e8c3ec86e308c6110211fc1ad005201f41db821306aa17cc01287050e0e1e04100836303360a3c5ad89df168a095c2b4823f12de2ffc3c2423f8e0a1c1c3968d408427121449c420185f240841ae8484812b06b4012824100520804112807d076e06b42f98025010e10e4385820504262bec5418c7b04f202cc648879d14aa1b443678841001212dc65f81dd047e053c33380950eee1cb44ef88bd10d208b40cd86631b821b747fe8c75103d09e638287070f0d089634d86a3192202ca109c2250051080601487050e0e084c13c81ad005201f45418afb076e17cc043843906760e6c4108ed3026a080433283b18e42367a100c33505f21c343838200873724b475e433b8d3608fa13cc02900fa0edc0d685f3004a10e43858667012a1cb445e822515f62a0c3bb82051ff6277c116866104f21b3c3cb83910202066c0ee8d9510d109e65f0839a844b1c1438382138f4629ac059409588c600a403e81ad0be61c1438380950f4602cc5ff8786812b23f41db893911960b7c41586670c8a2bec3bb820505f2277c0b2833b044a1eec3ff867480fb06b401485f3004a035413c87a3012a084c3338777067a0adc1c9825703ba08142a882f90cd219ac2b3807c863f1d7c0488dbf0726059c0cd82939fee0902109c213005209e40d687a30be60514043823f856e3d241494213804a00a413c8095035a2f5406a8047070208fa04ac02904f21e8c0d685f3148e040442080951a66218c1c18e4b191a32446b5824f214502560d6802904f20c7c008c7a30202161c2c2884101aa17cc52e838d04aa0cf47258c8d04260cbc195801101290cf63bc8c810eed0c7e01485f3035a0adc04680d504ae0e4c13c87a3020215940a28025010e0be4739855113be0894149866900fb20ac03e896e84f300a40d680b301aa17cc01287050e0e095c0ef8204848325bc39688fe847f077411f8204835b00a42f9802508721c1c18f81ad016609046a28d8b063e351405987050e0e16ac3408acb0cb9099e76d858e848300a410ac08d0be61ed42c1803884072be463a87b4835b00a40d4c7a31ba104165ea87a30be621cc61b80c88203214c507407d8e161c1c080853280631e9c01740298762410c03e895f004a25f441d8439006224bc01481050ac6277c5298225020210ea082c3b1006224bc03e895f00520414081855b0f022414821802512fa20ec043870d0e0a1c1c0d48983087e10f40808203067a0a644c389ed0d3a19ac30382670dc60c44120821480630ec482181a9130600944be855b1bae1e944c38439010e1c145ef83f7115234bc0d683f3006227b40d3869d0f4e1c243938d1911da3b3c48d88b507160c34294905d09dd06b601884390762410c012897d0ab6375c3d28987010e1c140d4898317be0fdc4548d2f13da069c03e895f0e4216bc0d6877d1e7e0fd42768ced014a394c42d8c41123506b613c8a52806310e41d89043004a25f42ad8dd70f4a261c04387050352260c5ef83f7115227b40d3869d0f4e1c2401885af074a23b4767891b071630aa018c3b12086375c3b78773004a25f42ad87a5130e021c0d489830d3a1c241f983a50bc623b443a8ecf1162246a014c55b0762410c03e895f004a25f421c80290f4a261c01885510ede06b421dc7f3130506b61d880870e161c143838bdf0a660fdc2b2812109a500c61d8904300fa257c3858707006214cc72b84d283530ec48218681035900c61d8855b00521e9c3d28987208600944be808708721c14018877d1cb2199c529898304f22f7c1fb88a90762250482183f30bb2029c26a85d280630ec403e895f0ab625ac2aa84610f4a261c3d3892f208600944be883b010e10e43828771035a260c21f869d17be00c41fb83531152089411b863307e638cc5ae8639010623b40d487b8835b0ec482184390fe500c609a85550762250441d80870e0a0fcc72b83eb0bb213bc4a888ed0cd614a40d688d30062210a014c3b10ab6410c03e895f004a25f43858707212a260c0178029087614cc2a887770cce294c3458135130e17661d8894107d6174e69f88ec88770ec4482892f2086156c0178941066e1c1c52a83551fd500a60148778805f00bc43141b19c760b12080c43b087e021c384870502061cc408088430d5e06c22adc3b1004a25f44c5807d12be10e482185d30bb2156a2e9c3b1208601f44af802512fa1a042e945d98d361ab442b89828ba7260c749896a874b18e42b183a48b0318e472b8a23074b294c38c433b86760e922adc7050e0e30244b544dd8b0a20ba26cc4c31c9d07d62d690d50ab501f61d89043087213142ac85470aca15341d88005131600940fa897d0e0a1c1c26c84ed07ea01f449784dd0d021a2c6a844dd8ab200144c587051c4e3e8409589412372300c2d586ad1305))) (q (ReplayFast.packedGroup 6 0x12cc741426b8152158c7024265859e00ac4a482578c122b3a0b8c2cf0e560992071c90d050a0b3c01589490e56018c275809b02e2038c12b82658c7e18b44a789b11295095e01b83a9110a0f6c45b86dc81c7243414282cf0056252403184eb013605c401b84e71a42038c1d48437110a11ec02a84b704e62d2c304894b080a382455741718e560a8446f40e38c0a2d2c486402b8e56018c1f986e71d5a18e4318802a80eb1d0c0318d150a2201d4689817104ae0fcc6de863109d63ab401487230b5e03c40718aea84af237c7be8948849b0b9456741718e86253c03a88df19c6344a03ac7431a2a144417b8037049a18b431c894b129201d406180fb02d605c203ac257049a18e44a4863f0c5a252c30280750e86018c68a85110046344c148803705ee139c2b089df04ca0a5c5574265929e09ac132894d0d3a2f7c37083f7095234d2148c94f1e3e24ca132c68904c909ae4a786670cd22534132c5b71ece10bc2008e9b20a6002212bc24d0c7e253c31c894904ae1d0c68a803705ee14441f783e500aa09940528d13037e0b64684893284cb0bdc07c8ec5052e4352126c2570e86018c68a8511049a070a12bc7431a2a14440548049026638120e1c03705ee079400481c303fa01541f7843708f6139a126c7431a2a00dc17b8511028e030c69180fb129600a40b5894902e324cc8da8d1280eb1d0c68a803705ee1444075892b02e2079403a8009046b030c3a741e5806e0bdc0f28055110a0f940fe81bf21aa2b420fec1fb046207f20f2c3ef096210da0b8c1c303fa09ac12689f500ee0af203ac7431256144468a80eb006e0bdc03a8009194205c203ac5110e86345417b80371256062c002816b00e9062e6bf8cbf0b16052407d4075806e0bdc2ac84f31c6a38fc67387b707de0f945368055014a13843be404985ee33aa010c02112ae0a4447081e50316257403a893504d201244ad814517890126148807500921e8c0108afb11f21e2c17c422586aa089203ac0490bbe23e40c5895b00ea25720f2c02105220c1c4ae818b89220126024895481570bd452d83750a5a3e2a03ac02112ae0a4459488e0809302cc14888e10042255c3a180490e2e171c6c380750be60c1c47c819301562564846890f1636199c626881b03c902ae6c385f30b8e2bec1db87070522008418b823513be1dbc3b982110eaa10b413f81a104c901263a1807500920edc4ad829111c200845d6404980420a4449a818b121e0b4412b88f9009200e405582fb05d60c5e14785b11abe320c34481cd04323c5217dc6df05222384010895712b605147c042eb81662a2c4ac40ab8dbe0a44470802112ae15946e78d45185a2e4405585b912b242944ad4049926a02cc29582fb10e2251439c829111c200844ab81931046341c024895885a30a4447082dd11f1095e05989f705f20a44470893504d2465c47c418b8042095c14880b3054e238449a82d103161cec010895706c627fc4ad85b104d21b7c17589df0d120e8c19a8ae11c3608443aa841d04fe1b9413242eb852202cc15388e1126a0b440c5873b06c624d414888e1016600844ab89ff12b616c413486df0b4e0e8c46383350a561df48858687015213a4392810b0c52027457042358e8601d40108291060e243c47089570e2e361c11a88f9126a064c1348c17066a1bd211ac74304690a4e0c98ab085230bac7a4808d128a0a444aa829316760bfc4878d4b12690bae463830305271d0c6268cb884f30f5c13c40219ba200843d889348043374401082918f4602ca101cc75005107d62d785a903e9062e4ac87371011008610a85f3040625642d4861d03161a6c0a286830d0200820c5c20312b225140c583170c3a16a44aa88c71a96243c264918a8317080c4ac861d128a1ce43c08d450316171c3c2420391f217cc14888e1144e080c48742918e860a444878c4d199d0a463a180750d461e046a28f0884c7280450f826284f310346324241953a243a11ac95f00ea020468291650166120c5d9835506ea243c39d83b7195a256a0b7c3df1a5d0346037806b0b1500be3d387790ef609043d3802f01a23abc0b785df13061dec3bc848301421a6411a8dfb1d2e1e6c1c0837b05d61e9c757816f01a23a5c3cd83811eba00144af8951097609e2068ca7901a105be53d8f1901a33e643ce402f8bbe1e9c3bd877902de0e0c068802f1e323b9456e402f8f4e00bc3d3877b0ef2177c0b7898312fa16941bd800512be254425d838105d642a413cc76920861c7a068c7a70ef61de42ef816f0702246c002895f11a6034426989511a2a2f9a068c7a70ef21dec2ef824102de0e141c083831e323b94261850f162203443428b5082df24143d387d1090605bc4ba82418ac6294a0b7c97d0cce16f46468699046a0f14120816f05fa404a120d0bd1bf61e7a11fc4751d7a1e6a102c9f91cb107c63958e2d120e1d0c1f98539040a277c47c81f11fe508162d483f30c3e379c60d8b9511ed07762a88530835b37dc5f68a2d0c4a1b0470940958be6149c51887b1179e3d240cd82b707260a4c0b3408785220eaa03ece3b019a2baa014c3f3086610dc24a86dd07b23ab2012c1ad004a00a403e808703ba059c1db8213040a08fc3d18afb1b7e0be40cd8dad10fa025211fc0290be606b401280b3047e09044b78bff04f109063968f108163) (q (ReplayFast.packedGroup 6 0x130c1db803f125e23cc39580c5080626cc1848908818b35f4261851f044e031405480a500e204fa062c51f076e24bc3958d7d0986089c274856300e21ad47ee82c705ca031482288da81e3103465440ed81da0bf401b8131104204fc03880f10b6e029435a80f8827f442c74289f881e315840388f6701e23b5c07c83e50d6903c60528403103d03b61db85df098604fc6be8085032e395c2d586810fe60fcc6de856313be01c43b985e319861a345578279046221d4227842f1e0203c407686db1f620efa0cbd001208504fe7f88e111f9d04c60548130823f2fb4205857f168500fe1db860500b6082417e8529007d01be17884c9038e3e1a02dc5df076e16ac3408e210bba0fd41f689f916d2127c72c822b13bd00fe01b86051afa0edc4c98c5700ae00fc21b8beb086a0fbc204800900e605ac0e082d91c8633aa01fc03f082e10244c690bf154d00fe66185b108f2126402d8cdd0c0100ae87685dc80031d0c0158513000201240ed880d049a344a000c0490e86344c01585130a22345403780e312c6064c30b803f07961cac413811f0e3a00042e1846d1f89047e01585130e86344c024803f0a22345403780e312c6131c1f284eb0136064c1728a3e80031c74144828b1f8a0004835406f807e131c1f285111a4229b201fc06f13561d0c689804905ca1cac68a851101c600fa075c56113be156479f811f1ab5038e1f986f91db101c62b089df0ab2083c53b406f8e86345403780a50e86345405480491a2600ac28980711efa07bc4b1407185ca076c2d785b51dea2b3a037c7431a260124172872b0a2213bc1f9803e8093038c28887430056144c471806f1a2a01c409f83ef00aa02a477e8049107e258c4b383e10262344c49b82e10282167c39584e9021627ec4b286091841038e01585130a221d0c68a88e300de04fc1f7807100aa20fc4b180a90262344c49b82e1028203ac4aa85410e56065c0718910832f20fc4b182f700ee107c0b8ce8712c904fe01585130a221d0c471806f107e258c0388d15006e344c27780a900aa05c44b4813f1a1224da0b8c63f096a10da09fc0710e863454015851311c601bc28884ef015201540248967107e258c01b80231c7e28ec4b48613027e11f469b843707ee18b45ef8964827f1d0c51d802b0a26238c037804900461df451983491c8a38946a28ba512490126038802b0a2614443a188e300de345401b8023027e01242778e3f09ce02a41ec80552216208431f817106a6177c6a28a8882e3131c085821914ea3a042388159882a34da024c02b0a2614443a188e300e234541f7805501520124098c2fd1965012601585130e86345403883ef00aa339c4aa80a90a22238c037883f12c6344c49b82e1028219ec3be8b571e7e04c472289250092353c52b4141934e25a209fc74300e200ac289851111c601bc41f89631a261cac68a862d027e0fbc02a80a909d2042c11481c102d20e846758969058e184c7ee413f8b6218b401b84ef09ce10dc054810b00aa442c41081c108e229d43bb881706a60ef40fc407585ee435416040718056144c47185110e8601bc68a803700e213144958e3f1c6a0f94052807513722f1c6bf854680eb00140278053104216e41078b490eee2da47af8b0d0de63be2038c7431a2600ac2898071126e0b84288806f107e258c68a813f00ea259a09fc04f00a6442c4108335045a3cfc53b8fa502161cd427483e5014901d63a18d1305c200ac28989550a8212ec395859f00a6008c38f89a71f4a152c4b440718056144c4aa874300de013c3bf834f12d2442c4b3877b0f4e01c4722406f8056144c3a18d1500de0bf417b891113be15644aa854109760e944b18d13126e0b1c03a40e39c8a35145544075850a1cac011871f1376269c2cd859d0b3e16fc4b4896512ce2c9c35b9179124901be4ef81410a221d0c68a80751a2600ac289827101c604fc4b2806f0c7224ac4b18955097615040b88159122105c61a7802b0a2625544b482710e8605c40168e4482e31e9c68d415992ca16743958023173101be01b8e2b00de07940ec413f84e2014c01b80230c5a15dc0fe898d1222069c2728285059e04fa071c1410e86345401b85110c7e038c14b80bc81c700ac28981410e86345431f90ad12c600dc071818d0fda069c689872b004625942ce8609196a25944b18ba90751050628887431a2a01d401b8d130e5600ac289893705c23b1426d84e513be050431f80e3075206740cb8963155e101412b89648283014c876898c81eb3cfc53e40e38c7e09cc0ff4075815204cc675402b8e86345428880751a262434167802b01c6237c395803e81c7038c0a080f48287087411441418136050207ac90d059e00ac4a4872b01ea3a1c4a540f580c613a44ef862d006e2434167802b1292008c07a81fd05fa24cc0a1894f04e607e411c822b1c1e25340ac869b0d7e302c4a941598dfa105c300414383e6243207ac3e5059e00ac4a4806302e207140e0862d006e0a5c05e8009126635d407a8159028602646978b2b1241050648682cf005625240a08171934e253a0a0c90d04ca252c0b8803707ca0fbc031826b00aa09cc14884e9014a3d2c0e085b502810a461f7890d050a0b3c135805504ca252c4a3802b02e225243498559128a0a444998997066a2d6425e4297881212cc21a4291817a) (ReplayFast.packedGroup 6 0x554252800886130ddc1bc423592ae18244ac41e58042257c308861712b202bc4ab41c380023e9a037c529026208d418480370386079439084c7098611e40378414861314a431f8308846b05ac11a4255816e1f2a0e2c3610f8d0496147825504b22e1419581c50589037e09280de84bb09744aa431b961e02bc4ac425d84ba00844af8923066e0b84395839f0e9233947ee8511118e130c143802112be1cac14f809b1aee255c3c58609055e256212ec02112be0ffc4a241eb989227941c840d3852a43ea057c0af03d6267406941eb8c3e0fcc0f88dc515fa101412e81eb0065034e0f883f303da16a429c89df07d6034c264919c84c7398c455833084bb02bc1f9861f0b522a144ca883d092642fa0f8c61f0b520fcc57e8de702fa16a4069c727015f0fcc18d868d01a634641f985390c3e2bf452c85a90bfe0fdc26184b90a22149c7ae80af1b8a149c30f85a9150a34640698681062614a4288874903e21cac018825c815f02bc4a840d38c3e16a4542868b0e4a098c18d861f0b5234641f9853915fa296464384c302162a141b983930a4e0c341be82c501a601ac340848d09450e4e1f9868c86e70c6c1f985290d190c6e68c83f30a72187c57e8a591d1216a454284d706360fcc34786ef0152270a18dc4d71a320fcc30f85a9150a0cec34a803913190c06000874884fb0cdc14d42638c3e16a449883f30a72187c57e81c714b107b62d78c548337042c27384e907de029c02a40f195f615640788d2f0d79017602e8372824714a428888bf00e2246c55088f081bf1f242cc409d8b62098a038c09d123a037c03887a30a4e1d6c182809d123a048c48a85f30336244c06f88d90bbe44ec66b41058e1e041204ec1230be624644888781013a048c48a819b1226037c46c80710236149c71f88f1060a2c6c3ae86670635066e03880df0072050e2f987b48247037c0388d070246123a06fc19b00e222fc488808d121a145406f862b0dbe459c6db8f490a4e1e8c478891d04fa050c48783010b6208a40368b5508f207b42ff43019e921e8c48e80df00e222fc488808d22ce23c413e8143121e1d9464a86df109241c20a1c14301a909f66d5891c81e3156407887710de1066e2f9891881bf24446f7808d1b6e3d2432082c700e222fc4868515122a17cc3d1891d01be145c48740df8be6149c03880d5154a38d471f845101363a8401a80de80e323c40cd80710ea636dc0cd80710ea62be413e80718a5601c43ae427d83361d4c46c89130be624643d189110a56322c48a8b1b0cce34e46bd8020833714ac3af875711b223c431d8be51226366457d8be50ebe36d42be8908813b34e448740718a561d5c04e839300e102762ac827c80e323c418188d90a561d5c2f98b41123a244c6cc8919013a01c434d86a3122a16c42fe81810cbd01c629587570be623c418188d91682244c6cc809d121e01c43fc852b0eae1dcc19a830311b223c40c982c709b2026c14d40718a562d0448788f1060623642f989131b322464488877d00e2042c0cd8d390efa01c408585b10955066e2958b4111e20c04485830311b217cc4898d99123218540cd8269072a325437485b1010a12a439382f917d634ba04ec771033614ac5a083010606089c34387210e4a130c0858395192a02740428908872714ac5a0891d0be6246448883930d021a5c52989df122e02a462e8c2912190e4e295839284fb14ac26284e9000a035411386f1014a064413e43958be6246448887570eba2d043d88303123a242c47888d9188e0be41ca848100410e5669c891887272a141f986f881c714a4071427b995e2bba012c905072624bc143800512be1db42a889df046608dc1ca8a4f14aa25f450289830b4a09ec5608c491e3225447ce84bb19320094298439b920a0a1c3b681970e3d09ee52790a90aae246c4a0904111da206413d439593be08dc11682331356158c1c9800507660e541d086b907363c041ee8b0287670e441d5c6ff13c90e864c189ab0aae0e541d080091a9a05545d583ab0766219c0cb43b392fa16948548905125e0a1c0028c9912bd0eae002895f097212ec4a8851b0a110e8648d8355120a1b1c37d863f0c4a23b46ff897c8727320458b4385871e0e3400486c50cf6279424e866106321de2155cbab0d7e293c51484a1072107de20581f6836b06d41af82aa86ff33c4004437b8da221021adc4ed013627ca19dca5301521a32184c1e502260022183c7e90eb213320ebc51b1ea107560ea81d71da209642f442fd919e0cc217dc74109f10bae422884080971b4c36a8d6d0722002463c8f69099a012c1bf850e85a30e44150cc7308261334301850e852f387c49940ab9dce02ca001c003069202aa148c96f11ce46344bd40cb8d56032a13cc5b1185909ce5378dea84d7115433042518e7e2e3a0c0c2510301099e2ce8ece84cb05e40e9424d871617a2118c6d5148e21042fa8bf883df01ac1c78672817f02fc4b441c5825627720dcc965027e252a0cec7c3037104fe2b585670166001401040f98f3a1e643628d2481ef0e1457440f1898a1564885810f1d46392442840c5a0de3fc201fcd7d0986147c11385df076e00fc7ba834913be15842ac80710422031469780a50d6a0cac1dc80ed876603da062c51f09860f9420185b701e23b5c7b38267101e10ba01fc51f01da))))) (q (q (q (ReplayFast.packedGroup 6 0xc00a8325064e053469d803d022e022c6418065076e023c1d88125104215842e5826a807b0edc00a8327032213141928d3b0b720534001808f1a4e04942e5401586aa000c01e8021002a064410c84c301e20374740869b1f7a02cc64a87650f1d03c600a82b11ab9005601e8003076e03c469d85b7064606841cc808f0cca0f5c2278bf9002a163a0d0c03d00420d5400181251a8a02cc64a8ae282a302cc64a82b8802b0e3c1c6801481e300f41aa80f102160acc2d880210be6049420040f19a5e042c15980f10cb60cc457d8f3f0ee611cc76f40f181e204963d18afa81e303c408582b31a5e0edc00185cb213e277c092800902a23ff4053882122160c64330412584a643d4158866081e3042c15985b1076e000c047838f0be62f8204fc51d1c2d023e6d08e98807b13140c880f08007000c01e8559168900f606a800380060e2c147803d011e1e8c648838713be2bec25281ef0696088400a408f807a0a3c075403d80060e2c3d18c91070e023c57d82310da63a5c65f8c790ee9000e00181a5167600842f9803d028a02cc1ef828f024a320c00185b3034a00f4085851d019a283c2858775013d000e09281a5051e320c08580030be62cec29381a1046a013c10185bb1ad221c418b420386961a24108823d10ee09fa0d2c28f024a320c2d4821515f2149c31a8202824b17cc01080b30eca0a3c0d289e91b9e130c05783db04322cd40928a9087b717cc6c580b2834b17cc01080b30eca069401e8f63028a373c261858d0be60f6a0d2c5f3004202cc3b281a5011a3dfc6a28412834b103c14780eb000617cc059802101a645842b4841d127625bc21688e681a7034c89b915f034910b62f9897b028a3e044bc441d8be6008405987650e6e104a069c5b901a5104e8988d50881f00840598765051e07340c287271b9e130c7bf91310be602cc3b28d8a881b17cc30587d512de183c4724405894e0022092c1250db50e1e3d18b12824b0e1c092440181661d947d9408f8f462de404743df972a45ca001c7b100050bf617e832a87bb139c66c84ec862f03540478d451efe17cc2e387431aa20e12047c5f30f46023a01ec03d062d0f6e0a28743070a2e5459d8df287b30a144e243cf911a268c1e2c5bb190505fe2b28f3b078a0e142b4802102fe03546e78a71154505fe2b284d302fe132c3be88550a910f161d087a312810ee617c892e870b02cc4c542618e521d240008519055e235211ac9df0335079635082608043008447c40dd8b722a02010c02112be037449a82e10e5625541ff8ce51fba251446381e511c20abc2c0823486c3146c6bb430b8d6a292200dc46500350ba63be83350e6909762d68ada848703446f142418f4a35ba0f4cafb0ede07a20f9c77d03d32a640f3c21113bd055635c87a5070a1e6a06ec36112b20974121894504f625841ec81f30482055406e882d121e2a744918dc50c4205240aa806d0b5209ec1a48cdf1a5e104401991631c42079c0f483be81bb09740f98241029205540a7836112b2090c4a2827b0042257c47c872b0046021449183491db6218466f80dd0e4a34bc185841110c909061b0895904ba090c4a2827b0b1e104c5c341f386c2256412e8243128a09ec010895f11f2255c0f9895d0f6609042c782e904ee189c67842418f660d844ac825d0486251413d896107b205540a483b904ee37ec1e3834905e209021dcc02112be23e4174cf7d11c107ce010895f11f21cac0f982e911c107ce4ab802112be0d844ac825d0486251413d896107b223e41dc895b078a07cc48743b9804232744af427b9d5e2102121c25d06c22564010895f11f21cac4aa84f10a26162412183b884bb0d844ac802112be23e41e5896107b6251412e827b05ca23841b08959003a361c4aa8a5f06aa13245da427b86c20f3c4ac425d86c2256412e827a87b70d844ac825d0042257c47c872b07b61d2206ec3c3077e1ecc06e43d986c225642b283cb1a8a0f641edc36112b223e4010895f058e0b3c17282e7121e238446381c7018e2b644e684cd1ee2143a1e7c02112be23e439583ce87b300844af88f90e560d844ac8565079f09743a443cb8f4e3abc53c840e878b16c40e38cf706fa2ed40038e3b019e3db47c743b98fba243a1b0ca3b12ba00844af860d11f21cac1dc83c506c2243a1e2c02112be23e43958a3b17d225721dec7a7063b30ec61c831c877300844af83b38002272a1d0c7a716e50dde294819a804f1eb40138ad31081009e3d68eb5004d0d86010895f0e5625547ee8ce505ca231c44788e0863700844af806312aa0d8418d8a3b06ee24d218dc02112be130c000831a81d7158c075431b8042257c4ae8fa713960c6a1bbc3ff11f109ee487802112be0e84010895f059e23e212ec02112be2fb400042418482248a0f7c14f03dd090e010895f04860bac00083a104860bac163825d11c2071c0a983771269054e1c087a70ec2054c13d425d8042257c17288f88487090c5f9893484870974010895f230a0a3c7a686d3001228840008243116a0b1c1d0c3610e91090e010895f051e3d348c286d30012288400086bf12ba0e2c39781c7039a238433986190296090c15f419b821615d40cd439587c230c21c9c6391a610de6052830c86ef00844af82e111f10dce0c98e5486c300842c9895e84bb097447c425b84b6) (q (ReplayFast.packedGroup 6 0x2cc39d808d010a130c2f98a4d060a085429280b0811f008400283848113023c096804b013e0224040800305f223fc49d8337029a23340b282df16762a52096c089000602cc0969063029a000c7bc412d8856023a04fc089011e17cc048897b16760572044c09f0be61d0c39b8385034202243888705011e053401c87b5025a23d43d18c591ec904b604785210bce17cc00182f90986053401c87b5081a1e8c62c8e730ac635a471d83cf09d60f840d4812d11f906a62e0913d0cd2207447441a1a29a023a0a6c08f21a6092c2118bc8813f023c10a808f011a027c2f9800305f202cc3b38085056e0804535409f811e02342f3840d0986147415385f300061e8c6df8c590eb639cc2b18d691c760f3c27583e1013e17cc001907d05f1027e2f9814500060be404f87e111ca059c4eb412d92720cdc190409f813e23d447e8f811201027e04f8337103a0c82047cb3b011d03761098b7a811f03746df87a3034203746df812d0be6000c04782f8825b000c17c82970f4602142e6821281bb06842f9800305f200e4171812d11ea237449f8287029a1e8c06e821312722ca40c98b751139053601c80dd02a104b60d085f300060be409688ff029a02cc8038afe829b04b445e85f31206235c0d082690102169c43c8355066a1e8c5418bd4825b02040d4813f0072068400182f9050e05340028021025a1db425d80dd11ce23940b3873d171d05362f9800305f202cc7bf8e02825b00e40d085f300060be406e812d029a0204001801505f106a62f9808100060be447b88c51266237c00a894e82a3000c0a882f883432d7c00182f903e205460a888f7043e24ca0a8c00305f202cc3b38081027e1ce404282010f11053640e8972825b20744654125800a0082082c5070c36142a06dc73900060be4040813f1701020649b80db11c602042f9810501ae1aa2082c003020a0be2025c2eb00960b443d0410592c6207447d40db811a2cec00182f9126e020403882d3051a1e445f74081919242bc040408f81661d9c1ae8fb28103023c3d188c9010237f44b2408f91f6238c2f98ab3126e000c17c8c470165020646485e7000642bc89089ce807b1e8c6874015866e3762008c0030f460412001c03d01b6000c04780111ec200542e385f301aa02040968145016635145a6403d81b6000c01e808f002a24f449d85f3225a24fa06dc527000601c401e808f00223d8400a80d500423aa449985ef126e049418180db1185049600a803d00223aa4047893b127a17bc3ad87a30b9102ae0bd8858807b02ac3a1803d09220e1206dc51501b502ae0558743007a35841c240ab802a023c0558c510b7a000c0088f610b8e01c409280d5004245cc89e84bb07b1049604780ab0c1600540a2812518a2000c038814d1d9e23aa0a6c01501560494008800300e2326c46f85bd0b8e035401088d702ce12ec1428250824b02ac047801512f217cc0a291430e8604941c28005011e2594008894b0006149c16b84f6824b023c00881b9002a17cc2e38d8a8157023c3a1803d070a02ac0d4896e81571d0c01e838509221d0c01e80ab070903762938635005102ae0028011002a000c03887a31bae382c4b88ff71e922392008c5f301ba00540a2808d042a023c0018071081a0494008893b04ce2372008c215002a02348b080d50042000c03880ab042a00540084125842a0054046808f000601c44b8897311ca3fdc4b740dd8a3a023410a808f002a0354412834922ca04b468289df07323234261822f01ba35a417e83c481e3099c4b940dd8986000c6978b111975023e057808e81b702d45fd408f8be62d7c00a80d5011e05142e38003099e02ca047c015011e0354010408f98c6000c03880b30e7600540a2808f0b8e30248b0409f8a9e24f2047d167000600542e385f301aa02340a2848f0f46054201ec5f3002a171c0a28003105201c200ac003007a1a6c04f8015098a0c6c1db8125016632543b282b8802b00f400a808f1a5e0acc32b832b19020644078808f01ba0aca047c0f1002a34ec2db8329029a198c1e9808f01b639a2047c0f11a760ca42db814d0cc60f4c21c8191011e03fc1ee8021013e154409280b31a8a1d9429a414d81e234ec1948015029a036c410414d81e20f9427684e702523362078c03d002a03c432682b1065d03c600a803d03de34ec078814d1d8e0fa40d28054829b005401e81ef01e2268c295814c811f023c4f3414d95f627843b989df04220cba078c527002a00f407881ee813f00f400a84c30322027c0a6806503dd0536261851d01e1027e0a684c3032200f400a81a100aa027c0f081e703df34bc5d882b283cf068402a83e913be3b7a0f0c08b1a7616dc2248acc834b1c8c69783d3201d068600a84c30a3a05341a5819b84220cac19787231a5e403c4f383d703c10536261851d007a00543268e4b065e0534410416f880605ba0a6c04f01b6056a078c3e51a4100f600a85e9007a08440788527033503c60f3803c81bb022c1d8408f842e084410e90e713ea002424e8e5d10be0ca45dd403d802a17a401e808f1a76022c199408f811e00f400a85e902161c8c697866507a6139c29589a31cc636ea047c01501b603744108f3f153100f6047803d01bb120c23a8660807b005404780db0079023e00a85e90216367a01ecf01002a01543918b5a802b) (ReplayFast.packedGroup 6 0x2762046c08d222d09ae47a82ed117a363c183823084b7071c73682c30e4638ec2088f8f04b6143a0c5cd8f0462071c5cb88f505da22f42788001011a240c4e58133a0020246294809081e708c417082ed117a030c1638f6f05860b840118231071244aa046c8f5058e08c46c78b970a52062c82b88fb060e05146ca826b01e6065c04640f381e604ca135c30704d5062e31f8037060e062c0f54133979a2402079c67b006e18fc2d58e210cf209d40cc83e71e7e1dac86a877d014604cc079426b8bb6099e011912a83fb071c264857703fa2b0c64f426191ee42ac47d42538c4e071c3998a7f0e46107a128c0e307e614a468c8d210d1d092639185b5039e16cc124424b818e2daa124c0cd058901ae7ee806b0e91000e0018e38847f000c1bc423d80060e6a012c003004908ce00184428463000c2ab422d80060c4a0cbc003032d08260018208818b000c06242258006134a10fc0030c4500be001802e843b000c1e6421780062eba01dc00300750856001903c8427000c124420380060daa050c0030141080600189ec83f7000c8d141f1800643a20f7c0032151079e001909283c3000c7e141b980063fc20d8c0031f9d06a60018fc08343000c7f3417380062cca0b4c0031855059e0018fec82bb000c7ae415580063e720a8c0031ee901fe001807e829b000c1f1414780060a8a0a2c0031a25050e0018d14827f000c6c4413d80060c3209cc00311d904b6001896a8237000c41d411380062502083c0030f6d0406001898281f7000c48d40f18006261a06ec00312a1036e001890481ab000c46940b3800625f2058c00312e9027e0018642812b000c4c9408f92522d8c493408d8e922cfc17088fc81130fe441a408182e2258a038c40708060e440d8406d963a2302035c6092201001635c81550f4a19ec5908b59000a0d3c11f89f8800b1e94590867b02aa1ae4002813906a608cc11683ab1e0216dc5818f2280bf000c48d864f12a101363b28536808f000c5828940807b00dc0198307022600f402681bf008e345c07d8dc100da05a477c84b50ed5011e0618046809b00dc0fd82c31cfe0664023c703194e435201ec113006e051c3818d170966221415d843507a207ec0cc90d4805314a40144033838e13242d48930805725b41c28fdd1b021824130897e80331cac0548a530efa1394373802a802309ec1e54003803200cc01e8011008e02cc293800305f20edc0468215146202547d78084808f00443d88dde807b004460685270022017c00883b714623aa465840338a4e004402f87ab1956374401988f7129e237c4a48b29076e2532019c52700221eac3ab8605091e37446558a2f00e2017c0268145052200cc07888ea8067149c008805f0f5632ac6e8848f009a0a44019816711ca23a433483950a4e00443d58cab1ba22394517807100be011c247804d05221cfc0a284c30eae181469084eb1a022f02019c527002228bc038805f0f5632ac6e8848f009a0a447c681450eae1814767401980320044606801100be149c01982f500e20bfc008896912ca238c7fb83b712cd00ce51c80108033006400885271461006609f8011011e000c17c80710e8200640238032803301c4278801100060be43a1803d0072017c293811b076e1ec40a18a39091e0b1c035835506d20062035c02100e2000c17c828d09e2382c6d485cf1aa622ec59488ca807b37bc008403397ea02ca00ccbd507090046008808100d624cc05888c30a2a022403880b50e8217bc00182f90e862a741c2800517e20082008c0110032035c06a4019802201ac00182f9011201c41ab8fd680230224038803d0592000c17c8337003202043a1809f070a001401083570022317c09f8741169e12ec5328033016223340d986410fee14445a04033802218f43a1809f070a0044315800305f202240388357007a0b243a08a65034e001401084bb0102317c0478b410a220bec1fb80330bfe041c43640d580d62314058d0af0021027e044807100060be41ab809f00d6004400190af1fad027e04480da81230e9441f408f80060be43a1876d0ece023a01ec06b11ee022400880810e8600f41c28005215e36a201ec08900e201ac47b87410bb6000c70c401180d600440a8800305f20044059808900d601c40408751012200f40104091873a035201ec00305f2022400880b300d63254006808080232d7c00885f300d6000c17c8089000a382c47f893b20f6310c4734011811201c439f85e700060be400280210eda17cc0358c5f0f4600443878873027a03246d6869b007a450443e88df11ca20440ae8c6f016e06cc0b987cb106500f639f893301ba24e2008c00500d6022401e801080d7000c04480710be60be404f8101148604b41ab9141029a292c182809100d623fc14088e680d70224080809f1486000c6d6808900e21484261809f02020534525830513a201ac0978a43025a291c8a0800305f202c462f833702ba02b45248423199a18ba0aec73f167105363d1809e825b0224038810111ba23d416585f3127e24ec3078215127237fc11282668203027c3c08c688163023404f85211682027c26e8005011217cc00186290c6a1e8c5258101060a210418f86d123222a0c6488b031c963fea04fc08900e217cc00182f901661cec0468085013e18a431a80b0813f000c17c808900e2))) (q (ReplayFast.packedGroup 6 0xe1408983b906ba0c943be8335060a040427684e90256008407f81a1060a087c1dc835d08fd04ae6dc8c4506c210940958c6082070c943be8335060a3cfc081820b83d603520f8c5b50b6602920f5c52914cd078e2da900c8207044c1c2810306aa079c0e8c325060a0a44147812d0202037485580b3185a16d42d9811701a319cc06883608207036c67e812c809b044c0d78385025a15a4026810306ca04620b1c4c3185a142c06683d51a6a0b5401c4103809a040c1dc812d035e0e142b481010ec6058c2438785035206c40dc84c3185a07c42d985b5049204440044163809a058a0e4cbcd0165058e09681af070a15a408981010cde19b433481d10392058c0f183670f7e1fec09684af0b2d078e0968c27070907262b48113023607220e8c5690226046c2aa81c98e961f1c1b38118809b04b40d783850ad204043b1866f0cda191c0e481d10e2601320e8c647070a04b42b481130ec6046c1b387d30c66155429a41c98202191c0d783850d66000c3588103077204b42b481130ec619bc336811b01fe07241aa836703ce1f4c3e286330aaa14c4147811b097212ec3e78c2d01ba05dc1248672839304b41c285690f1206a40dc84c3037b3e246164103825a06bc1c28569022604043b1866d02360d7400681190e2a1ac4359864906220c5419c81030f8d06be2de80930cce1e9451d8af5004a2d5a060c3910da60bac1504093820203c433480b0810f021c04982c080670bac74687a11d22288400440278066009c06d803d035e43b406041818302074432f866500261a1c24e8386818300cc0d7802701b600f418081bd11fa00cc0d7802701b600f447a840b01b61d24444851104f6030446b41bd815e00ca0d7c0af032d060e01e8748806b154c01a408d824a1374148851b072208d43d086891082412410583870b6e197a019c0db11fe00cc47e8609032e3f74013808d01b505163d285d703d500ce01980c78d1621aa038c5dd0bc618e443a40358aaa1f7a019c02701b600f4106803300021d32019c033041a036c01388f5120605140c1803911ae00d401e88ff03c6069c0d788f1018e01c4285850d099a07244204183804e036c01e803704f61d32019c20d01b6009c01e8ac90065051610680db004e00f45644033824a083406d802707e600f401984f11fba1d3421084dd0522330c37583868067083406d802707e600cc0008f9a806718e44c6843708f620fa013c031030605141de80db06fe00cc0138903030609ec0a282c3041a370c098803711fe26c416382b90a22008c4808d1f1ace2f7c1fb82ef1a6a34dc1858055037a0b62177c02701b60dfc0198903030609ec0a282c3041a43fa161c2af015e0aee1048dc28307036c1bf80271206272c7d388ff015e0a0207ccc230011009e1bf80db004e23f407c87491fba2aec13d81450c12235c15788fe81f3009c3d6803301b60b1c235822d04ee00dc31f8af1223a3c346d282370781009e1bf80db0c62009c00080f903061d22019c03312060dfc06d82c300023e9c3a48605030600cc15d8902858700cc013890280670e0436f837f01b600cc17782811f4e0e747ee403381b6000406d86df06fe3e9c16186050c32083414082c70066235a177c0db07021b7c1bf82ef11fe08347d389b1073b09ec1638bc9018e222c15f437f8062065a161c0db0e9a00c4140418381b600f406882c70f5a060c235822d04ee03dc1bf41838f5a03441c0839d0b1632fc0a482c3057e0f1c0c18277149e074a1cec3810f5a1b143cd439b8b6a073449840598ece0162155c7a505550b862d982e0873314bc2c7400f8a5e003a1cac52f08b50e362978458870f14bc22a43798a5e117208ec52f02390dbe297858880431534010436b8a8e00821b0c5490041045e08b8020821b043401043538abe0082194c53f00410c9e2a1802082130424010410f821e008208ac11500410c962ac80208647111c01043218aba008218fc57f00410c6e2288020863315ec010431788a60082189c44b00410c362688020860f132c0104305898a0082181c6df01290bfe3048c2e81970dbc065405982ba016202bc3bb00ad0bf63928a9285f7078483842f9811e0ee212ac0b904a9047e08f8de4840f0a3c10342f5898e35a2176c38116fd01a603480b085c7078464b41b58e7e06d207cc7ad01f101d671d807485c31c8445b42d782162aba169ca6101650b4639f867c859718e465240bd8c5a02f2164c1e116ed075e27881d6826314a409842bb8f5a2bba15cc4c313a10ade76987d085671b0451e42a38c7242b214bc5b1231107f617b81fc852b130c1b042918ac23a12075c29501d50a3665180fa8503443406d427f9e6a037213dc9d301b509d680880b084d73f941c2425ba0ae0e12129cd29016108364d080da81e7083409c403d9b1e08c4163808d05c20b9c461803d127603cc0c541fd818e1d64266825a831700dc31681fc81e708c46c7808d05c200f449d81c705ce230c01182c714d2189c12989b50d7e1b0c2f79057140e2a5c73f403d811a0b8417388c30e56363c1188307000242e46c78231011a0b8417388c3060e0004395911b1b1e08c404682e105ce230c163830700022cfc49c8529007902366c78231058e23d417688bd04d6000447b85db031603cc01b813304ea02345cb4275899218b473681fd22ae) (q (ReplayFast.packedGroup 6 0x76207bc0f701f5026607d80ef133223c43958179122a0ecc1168231058e03f472989df20ee0d5407d80ef13320264135846b004608c401f8cad046503f616380fb08d608b401b852301fa08c4077817901fe09d448a8911007e139489d82fe81ff05e407f80fb08d608b401b8231058e18e41658c1303b2148c22b888506e1076607d80ef13322454478872b076505e605780fb08d608b415780f7800203bc4cc809901ed03fe07d80f988d608b4098823081ef35c413a40ef81f611ac1168251046208b407d846b058e18fc3f6803704ee07fc0bc8f1d205603ba05ec7ed0c7e09dc12c81d90d8202f2077c7ed006e09dc31f81ff02f21b7c1cf8ddb075a0f2403c8c8902d61b0a04cc0fb08d608b401b8231058e026413b863f0fda1eb407b8af103fe301c0bc8ef70d1640aa062cc5701f1026611880fb08d607b40b68999045a23c404c828d0a52177c11980c501d200044cf40e98f4e0ae4148826d07063b82062c0fb00460f2c48a8bdf07ee267c602800081331e9c0b68125006e0a8c31c83a10596294c02a83f1018a11ec21b843119961c8439185ad01de03a458080ff013107b607d8125004608b411882c70a52115c05681ed000209fc4248bfa83db0ae4148826d070627e41df417d821e0082053c029014e07b4072c2e501e5029e05780b3020209ec1c24029815e0fcc68c86390b0200a41d2814309ce0fac04d80a70ffa178434a8e63031a22ac072817d0202036c06a80dd044a08dc1d083850ec6362a11bc113046e049425d827d077229f44f88122846f041c3bd41ed8286298a0bec0e5015e1604014814314c603d2072c0af0b0200a41d280e5007a0e8402c88ff12020984483405982861cac02c40e5815e160401483a5020202cc06d80d501ba04b416f8113074242ac1c240a7874a0fac2c0802903da1c8c2d680a719da294c3bb877d01ca05f406d80d505be0b3408980fb075e2f420bec2c708d600f41d782be81cb0e940f683eb0b5a029c529877d066a18e41f985e5031a026c05785810052050c072829b01eb08343a640e5874a07b41f585ad014e294c68c863907e60d6c06d405980b20b4a055c10101e208945b84087973203ea02cc2e713962342014c639015e00dc014404d832e1c7a003c1c7000d010616680d4802b0f5c520400f8202199c02680b100820e140928243016616940be80f10d3a00c408983f3001e03ec02c85ad002a14a437c405987e602cc3fe82031d9e04e200ac12d01aa00542b083a51aa604e406e85a7052a0d541ab83b91cc60e5a00ac12d1cae0ad2007c3f3006204040078639072607b41d285450ffa01642f2877d06ee398c3918ced01ca14ec1c580ab0665003e1f98031027201f400a85290df21a3406d85e3013602a40a6818d010e38ec007872709b64462043c0310226004c0858727051e09f41dc4015824a037425d822501661da40968143187e0fdc00a801304ba22a40cf8237087207743be401581aa04e401881131c7603d404380db002a0ee207ace3b01aa04e4018811317ba08fc27680db027a158400a8aeb0772137c07a423f9c7608fc844407d87e6130c28d8bdd1a420b5c09e82f500f90b5e28d8bc908060b5a177c77d05b30394276421d843a37b20bec17d009a01041c2803101610a660aa820b98a603720bec041070a013405881478f4a0a640128bfc8067030401940c58b5e31b202cc5ad196d0106020804d016204043b18781025a199c02c83491bae1df43d9832501d6019c2b4810b018a06c46a840c5825a15a43c085a9185a06e43c24059809a02c433381010082051c10580b31b8a019c058876305820ee40968569016216a43be8777069e27e41fa85dd0bc618840cf8a59002605f406284c318fa0162062c781018a1e12160cdc501e216a41dc83050efa27e41fa84ed03420c8c8378d7901f5082e0a38041009a02c433382d9060a1df44fc83f509da082c182810101ae0b0216cc12d1d26040216ad0ab01b90b067318d6306c1051e02680b1020202bc0a380b283a306e40d482f3179237b47b889c0828f0c94749812c8083040409681130082090c0a341af898637a2020c0db022604b402680b10cce0b541dc804103a233f2020c2d50772013405882c1022604b40b2811b035e01020e8c781025a04041aa81e7015e02cc749832503a23d0216ac1131c4604b2160c113025a1e0436f81071bae388c1dc414781662c645e68363028d090e02680af016101061a08343008106be333845f08d211bc79f877d0cfe0c920ccc353035d05ee60183b8810f042c7a1801302f2066409e8086801f04941c582430e4e042c7a180eb02f205ec3be82c506660d34061800e848716a42d685af21aa0afc16282f703a6096412140418082200433b42b59aa6037213dc225179909261828e6309da0fb408b85af185906be1908054823b0c7c18c800881271de43bb832113f101362de809314760132081c37d164503fe0a7811c809b16f408081af070a024c3338113009a040c1dc835d01fe2c6405940ff870a044c1dc835d064a0c140808763025a03fc0d0812b09ce09ec1b082490543147c731427b870a159424e827b0d86162c004851f0a0213fc1718a1d039e28a415a813d058109ee1c2811307720d74096831f0493297c06e41a186d6409c010412b9b72313c840836081ff) (ReplayFast.packedGroup 6 0x15c43b28b952262019a0ecc1f11859055e3be834d1e7e398c2718e7d170a44fc22280090712055a0e8c0951fb9072e57d81eb044e3d020e2cf3f1a5e02f474f877c83431d9409a84e91c0a364408541359cc605fc09a834b111a08d20bfd10b1aba05e60278234829f398c0a7417380821d220b5ce3d070d04ae182812b09d1056e25b8cc30d9e19820a8cb950f0a15a44a3414f804236e41b0410d8ef604343be412b860a068409584e68277130c29e41378fce0ee2099cbd70165019657380648253142469e8506824313741108dc91082364c858410d94da041a07ec2a700810386000821281b30d7c0e240bd8d3202f205fc10117be02ca05ec05513be13a409a877c8147161c42084dd0a3641241bd9039046901d636387a513561bea029ca3b0ac2014c0188695070a05446fc8101017a0b02029ca3b01e215840cb8075024a0c141c281d100a604045b88225043e11cc0d7405380a6014488588210b620d2405140758ac2014405e8101027e442c41085df075e0eec1a4838503a2059c1dc807513fa03ea03ac1db0b62179c029807f146e347403a40bd947603c42b080bd098606bc0088473070a074410f8b70817b28ec07880dd044a02fc05e8197006230a41c240bd81b6036405e80b081b31584018869507ea03840a88166817f05740e882f305da0e045f981530f4e1c8c3928e3b0f3617e46cb40bd897603c45b88385005e0d2432a83b88087010c05940b98ad62a3200ac023183a0c1419280b9002a27e41a486f70f12297c2b2836b06c211cc18984e709da0a8405f4015983a02e4192878100461df400a8789023211fc05e87070dee03646f88981015e32348bb861301fa0c2418c81c281fb0c943be830501fa0c9c0868eeb1a5e045e1f28814821b008c3c48707045e41fc0ad40fd8042196419740d9864a1df4182910b0d0e043c0be849d062e0c241cb4015983a15942b583250efa0c141b0836b002a442c344831b062e192c084810f025204340ad80090dee13b429e841908523ecc0e58600802b11dc011801501b240645f680bf817e32b44a640d98ec604844a640bd983a0c94182877d06c21e040118789023211fc38386f7021e294c8859177202e26043098bed038502e619283050f02008c083877b066a02e42b287890e361bdc01e8da316f21cd42c840b98eee1dec11d836b06c22844882409988ea0e5203cc3130cc50126087804919d2045a024c3170b6e1972021c56905a1010611682310092010c02080bd0f6601e2024c231008602e44fc877d02660104116803704620b1c4ef8271009208ac07e862d22390126118822d0082010c43181b904d604c409982750172012404c82c701b205ac09b859b0b3a02847808b15016504de0248231045a0104021812d10c609ac19285690eca06e409981970132036c142820b01e20abc01f8e6681b304b419285690eca277c13880d881df04dc71e80ee826f1c8c2db8117066104ce11880b913f201241168041008604b416382a3005e01540dc816d0efa0d4c09b8ceb198e144429180ad17e2037205cc05300a208b4099862d0d9a01040248561045a04cc1578231044a18b405c87a7037209ac028803701e2015c8858b71046504ce2b0823101721e9c0dc826b009208b4020812d006e03c405981330aca15a41128523060e0dac6618473062610dc21782330c0a42ea099c0490ac208c405c80430f4e054410a40ff953a0ee207ecba121f902e62b080430eed028e05c8313043600841b5814f014503be108900f06120ca485340e18b52300205cc5b10d960382048cfa7007e0002024c0490c0a08c451d80b90ac6024205cc605008608c451d877d06a20242024c231147608b402081db02663e9c0248041045a02641678027120e010c11882af007e0a4447f82331f420c9474988fa812302641678041045a08c410682810b520a8c1f84043858e08c411680410122010c13b80b881b303bc3c440b9806e18fc786823903fd010604c846b0082036a051c00901b20a5a01dc0b9016e00ea021c0ff0462010c051829113f200ba051c043024a028c119876901fe0244050809901b60a140cb80f981ba057462940a38462177c021c1b904d603fc07880db012209d40cb8099046204b4051804301fa08cc0508b9919a212e43338529064a0fea051c0ff01f203c2021c7630ece1d9408083b91042010c0b68353014503e6116809106060abc11281b904d608c45b880f9020103fe4cc80fd046608b404c82cf004e241c011809104ea32b45b882a90bb60abc64788fe81fb08b411880f982622082051c10f1aba04ec18680a3062e008207bc7631af21e140bf83b88123026411680f701b60b3404880d481ef03e452940ef86aa0da41df83470771038618d865c818b1a6c7804099813205e448a4099813203ec0778999046203ec478872b13f20a441d9409981320f8407080fb08d608b406282af122a03bc4cc82310c1a148c01b8023007e0a4411984b716fa2f7a04cc0ef01f611ac0628231013205b407b80fc81c303ec235822d018a02642918037080e03fc21784970a1a038476b40ff81de03ec23580c5046202640b680f707c203f601f817281ef11ac291822d006e08c415186390596015421b847b03ad031611880fb08d602640b6816b045a00dc16380f7054618e41658055018a)))) (q (q (ReplayFast.packedGroup 6 0x6c261810b002612e41208027032e06ec02e86050412200c1bc807f0c0a1c840858241041207042ff880300123724075801309861c940e28c790f9a081c2818f39072e2864589885d0101017600d84c3005606ec092803502021da4050810b0972009c0cb805d028601fc1c581cd18f23cdc83a405d8036130c01581bb024a00d408087690142003c112824101e202c408580eb00261c9425c8027032e01742048dc906f2002403f81cd18f222d474580c302963ce47a68b13040e04f41cb885d101617d4040c771199207e203fc15d010d017602e8b650c5a020202ec0dd02ba03ec4038bfb0b8204e405a83e10c5a0ea406a40358036130c0f5401b8056006c148851b09ba00d479f8dc9032208d40278689033500d61488f3f09ba146c1208125017a0e340908d2f07ca05ba00dc02b0482009c0cb81eb022602c406e8035003614440a1805d02aa02cc04a808f0b3a2bec11381cb0ee6277c2b080eb042222c40ad80fb00fe07cc195869b034a3b3c2f6904f027101fe142811306aa37241c78c6b165a38f40978139015a16dc052841a80bb00ac0f5811301ba00d400d8143048203c40588027032e06ec02e808b00fe0574147838b0e4e062c2da85b302720a4c0b4407f824a04043b480a118a500d61208027032e0b1c02082df00ee22d4147838b0e4e03542f3873d030a14a40478b5b0469006e0f582250056090407880dd025a02c4089811b061e009c0928781032e01fc0aa80b3012a1674047808917f615bc056801b01f60a3c1c58ac7048a0b1415f81a703a60bdc2f580d50d4e05942b980350b29006e25d84f507f215bc5fd859d0236204c0da825501b2063c3f8801b1f890226092824101e2046c141828505120a2c07d838b048a2d6c4ef837701aa059404487b90fde006c0b084670b89023e05880b30b3a025409284bb01e2040405f876907f21c7c08080f11652003c08d828505120a2c3de87e5040207940db407f848203c40588113004e065c2f381bb00ba0404050808b011e0a3c616838b0b6a16cc3399065058a069c1b9807e811f04943b480f88117040414182850e4e03ec2da85b3071619cc8328d2301032ca409c405d810228345044035806a01741d340818376049404082790d9216c41da8b2503010206504872f1a5e045c2278dc880ef009c163804105ba01fc45a402b832e00ac04c819700ee0c14261810d026d01de04c807702260ee4096876706ba020404585690f120b8c08c81b10d36023a045c0810a3601dc089809907720d743b383250256022c2b2878905c604540d8408b864a394c1f2851b09d204ac1488bed06c206c47d5808b177e042460185b9041e0312040c077022602641dc81a903d901de04c803d03d601dc0408267019a24e43b280230f0a0b8c34d808f04ae24ea066c09903d601dc0408765007a008c0cb87890f0a0b8c56a90210d36023c7438928811f28b45f6840b1c223e240678b67164a0e6406680391f09020601e81970aca15a45f6808080ef07ac28d803d01320c9409580770dee1d9c6ce808e80ef053c0f58023013204742b283251ca60f9428d84e902561e241718355178601dc08a82450a0a3e0c11f414f83d60c9472983e50a3613a404c812b052200f45f683611f56398c0458bbf021237ac2dc820f1e021a6c16482f8822b282471d8317022d026604c84c3022a026426181a91b9e042c18287652262065c04c8dcf021a04040e481970132373c261810d02260c143b28aa901f6042c07580130e4207340a782b30c4a0de42fe86911e7e1bb20a7c1db01b90436261803d060102660cb8099005502ee01080ba8133058c096809905223cfc0868afb0042041c3b285691b3a19ec0d881118f121e141aa869b03e5043604c8163025a044c08080bb0ad21d8c5548bcd01f606f405940bb8a360c94086814e8133058c0d48225013200841b78afb020e19ec01087650f121e14898835503ce1a6c14781f316b63cfc1a6877306ee055c11a409982c604043b1822501ba06a40968113048e1e243c2856d15520d540f3869b0006019c35887c5051e30b42d985b50fb60344041811106de02ec2888143025e04340ec90d505c202643178427039d02ee5288b0b07ee02b405d8a29057e035c09e416383fe058c2b481eb05223cfc28d8765004630743c283550d3605c40f4810d034105c61488f3f0a3605c41478c2d0656062411a804f02ea16ec36c82f482eb3564516417185222f2c17d81ad145a2f642d98899072d058e0f581ff004605c42b282911e7e146c3b287890f0a41841aa828f185a0cac66f8189073208d4203849704222f240b18e2482e3258c0f5803d032e2fb40b8415787de12d40ba815709d907fe1928021021a07ac28d814f9ca6053c27441eb807a065c180410d8a5207ac2748f3f01520432068c021064a07fc79f834d07de07ac2768e63111a03420ffc325021a043c1964021864a2bec083867b0efa008479f402b84b600ac4bb41f1903a04e2022c245008a1c9a0f1c5070a1210440f186b4822b241c1c2894312da0ffc4a940499cc6268c1cb40218626008402481150d75060e0cb8182839f0a3c61685b50222435416281cf0bee10120f6c22515a904de0898385026e03720edc1a903b5062e17b818a838b181410482f7073504d627383e507de04d473181c483b7) (q (ReplayFast.packedGroup 6 0x16c408f4049832e05ca023d0d101e5011615788ca807b272c47f4035812a3e9a019cb71195a15941aa836b068a441a015c76503bd00864808cd111f5006601680b2802f16c431681c7099224c2004c10f1ab9001601180011435000e00280090226036c001814707e602bc00c8681212a16ac19f80710ffa063432f81391b421b443c9814d04ca008407d80170e4a0af416280c30279005e00181250012001408980db028e006434085ab07e601c432f8da1212a1ff4057833f0da209943c9818d0272053401080fb002e0ee43b6803501ba12ec11287f308720774177402181e21ff409c8269015e0fcc1018132803302bc05980f1001e04040148d3f0271000e00280030d0242542d58ed9020d000e0048005015e06c41c281130202000c0bd8009000a02bc0598385025a375c083868b1a8e038c433872300420b52009c27b02010026002803d0012009c3958013015e031c49d89b1127d004e00480270e5600f400283f3015e031c00986810b5606aa009c0050012031c0578013004e1cac01e80290056006414a809b00fa317c70a9073125100ae01480af0e562c2200cc009004e00f40064013801200f40028013048202bc34085ab07e6080c5678026802f0a3c79c82c4802700240138017002600ac0028009048200a46eb8027007a00cc2b185610ee6003401382950a3613746e48019009100ce00280af07e60024013803d0efa0ba44cd84ed069a0a142948123111a268c11f402b800a00246eb8027007a1dbc0eb800c804b0fcc294833a802f00140048241015e009c4b48f1f12c9004e1ff8062801300f401180050012011c47a89430026247c00b85810019004e004893711ea00146eb81070d16038c67288c28013008c00280130d160024395802507e63b6407188670e420bbc1d2808500da2492012c009000a004c345803d1db2038c4338723001a008614a82910b0221d4131401b80460542006c00114c50026011890711f60024479800d00120014009868b064a0c143be83f305b2219a004c00500261a2c47d89070012008c00d87650ad23b642d585d50f09006e00280130d16002447f8907060a00844808ed901761c8c86c80d08027002401e8023000a085c08390951bae00a4009872b002e2cbc6c14013912200f447d8903041a23fc55c890111e6235c1ae85a715362c7c45e836d000100260578005832e00ac0928027002600cc05883b90eda0a1c00280b30b3a002400d81450531006e0198005001200ac0138013077202c40928197004a006c01ac4c3048a146c046837b17c6368200dc0b30b3a006a012c033000a025400480b101661674015802700260ee40928197001e040458d81390036130c10e82910a3602f402782f51c7627ac2dd888d054a13aa00dc2870eda0a62004c033000a02cc015802700260ee409680b1024a065c02080fb03de009404a801b006a03748c88008806b02cc1dc81ef0b3a1db46d940258162167401383b9050e04940cb87a515ea00945ab8c4b02761db4105401b8202003c0898357016202cc19b811b012a03c434e815f0746212c24484ad0fbd001601580270066044c002804105ba0b7c09c80d50556062a002c02b002600cc1dc80b10226009c00d859b0e2202842d185a1000a1b24078803500962b1c02e8193188639541aa81a70e5e0ed4745804480bb1b2409c862d14fd00d61dc8027066e001407880690bce046c07d9191198a1c04637819d016e020c06e84c30069006e01580270066044c00983b9066e04b4058805d0f4a293c57a8355004a33f45ab80d51896136400d82ab03e10176019802b004e004c0cb80f100c20172022c0450e4a0b12030c11307720cdc078806900960182034c3591ce90186058828702260cdc14e8195103a04e414f822501e204b40af811b031603540a1816501bd0176019812d0056009c089801307720cdc09280fb06ae331467e80d502720abc1dc80dd02ba12ec11e4033805600cc01e8197060201740a281d080bb00ac0cb8027002600f402e8301006624e4493833712de008c4028913200a239438083a31fba01a4056825f0c0a025415c8a4900ea1e946338417035d002626181250522146c26e8061070e08d434480a3209214246c2800880c313740928291070e146c26185b90e4e061c17e866507ee375202ec1eb006600f401584c3032e1d247ee822300d6144430280950f4a2bd415c8e5f0d8e09bc53686fa80a301145c94035941216c43648125030e01ec780866500a2126c1c34033807a00ac0cb81eb098600cc02e80350e92065c161825280bb00ac3d28a4f0d7e29ec064806103ed00d60c1803d032e050428c89a705862342019c03305d6030471d87a1082235b4287401b8f4a293c5d5870f1d95004e01581250482006c39284c30216004c075805d043200d408d811301620374078822500ee0554059808101f601fc0438511028600dc0448821221629d47408f3f19860562044c0eb069a049c054869f1dc6106a043c17719aa213412a8bfa80ef009c2f386c900ee17a44ed8dc9071e126c11483b5052604e2040c219002609041c5824d11623ee46d086cf1e7e0ac40a5841507de29d416282bf198606fc09e809f1b9501fe07581d501a5017600d84c3005609040138197006a044c06e805d02aa023a02ec02b024a00d408087690142) (ReplayFast.packedGroup 6 0x3f46e683b8803f001458580dc803b00ec58540159476000a002c00314760012006c0030f66024c3498a6d03322bda002c003000a00c400284c30029001600e8001070a000c00281e109fa06c2002c001070a001c08087630006001427e888f21960192002c001032e001c050838502021d8c27880db01e203ec00680b3012a2e6400f83250009007e00781010166122c08d80bf098212fc1fe8b470fea06cc3de400d800203ec261800702020e14078800d16e235e42b28045077100362618001000e040400683250a3613a409a812a801b00041c2812d19a203c2003c007001a007c00184c3007e1e545ee8aa3033e38ec02789a30529007e00080fb037200341c2812d001615a407f8001070a04b4006800b0ad21d94001868100230d24088400d801a065c00380010006130c01f80390036059c0d885b120de104428d82911f0a12dc69a400d80020e1400381970372059c00080fb016204e40788003098600fc28d805d211a02ca003c001070a04b40788003006600fc03481b9009602cc351800517460c92002c003052227e400080b1032e03c4729877d07c23522000c007000200c40014001800a001c000800d00061e9c1c0879b217a2fcc74b84a50dae093c4318c8d02060a444fc4005800e009c01580e504120012000c007004e00ac072800306fe0044000801e8057001c006802980062fcc3d383810f3612940128029217a1b5c74b824b04da39ec8048d1a8053000c3d382f107022fcc3cd84a518b231fc6d08d11197e052415b82bf17a20f0c450866308ea27e2012c00305e22fcc00881c702a500160038003004e1e9c18e80048043000c3d3862d013900360038003001a0254020837f1fb9005600185df10c632343d3851b052204a434c884101d235ac3f5400d8082001c013800300220032003c015000e262448380e50e5634aa00ac01d004200540038977120e000c7be88ef111e0382010c007120e39bc4b6401b807a000a00acfcd000f006c00a8007060a0c94726400b864a000c0198e5913f20fd4189800a80371d9400a800700060084481872b006a03946c18063004a20e405790170035009600380e500c6005429480af004a0fcc7c886f90405008601180290042005401a802b0046000c042804701ca03cc4798dc710720002014c0070006005401582f3006a07d401186810f2a21d432f869b005100ae011804100560084023c015000e02bc01283f30a521be40d5402b806a00540038003007e016c000844c80531d943c2809702a100863958020803b00cc0144015802a011c0288007004600ac02486f700b2405c5378325060a0d8473184ed07da007471d85d10e4d0126192800304922182015c047000e008c02480af005501260238007119223ec39582e700522adc4714047800e000c34085ab00661e5443a804700f20c941024047800e1a042d580330f2a21d432f869b00461d9460480070066011c024405180a20052031c00300b61814567890280a300d46b9800700a2018c00080af014e03d2031c00700c60c940eb406380b2014401a8023004200ac395891111c6263c4b24059815e001a028c035000e000c02d860500a200044f14051800e16ac3408e5707e60a5414887f3064a158c03889a302d5012647d8cfb11c500d601a8029000d00d600380338b561a043fe401d80060dac3be847313f1001e0038973120646840018007006600744b98729111e000401a862d00dd0076003801591a225a46728902800f00cc0118003032e0054003804912e201444938085003a25bc44783b2803b0bcc0cb81c7003a18142648037038a068a028c02310720b6a024c007002a065c01980230c2601243b38085003a405c0e180230eb213348e1851104e501263098015032e00cc0018051009223cc07289a680a3184c00380030066005417981970046007480b805111221e144ea856520b20d542918ad680a3184c00a819700b200ca00ec02303fa00043a24007806600540cb802300a200744938085124e1d9c4b18003032e00fc0008949139625bc00383550171007600a81970066000c0358095003a0822028c19700c60052003c003176a071c00387251c7639fc7b680511726463c1e889df01cd01ae001883900022a7a031c6130122000a02cc003009320e40e14015802a094c4658aa111f900f64308e630091005600a8047134d00560cb89a700b200f4031803300ca0d5400a40598c26065c0e184fb006500f60008059007901a600184c300ca146c122837d046a101c02782f51785019600182f10a36285451b817905e9014639285b100a1018e46488fb05ce269a024c28f000621841ba8349197a2d6c08589df00ca442a019c06900c6244c01989270092008c0cb8041010a26c44b782af1ee62a72019c03300d3012402081fb12e61ca460f8095055e0c02019c06900c601240cb804100660aea022c51f03c500ce4b8876322ee035c022800312e20d240118325060a1df429484e707ca34bc01940459fba006c022809480d301240208197000600fc18040638082269a004c32500110186031800980060d24030910b00120c32031c00306920d4c190882100aa08441388c9301dd018600183490efa442c0be83170636194c69783091dd501762d889850e4e104408240498092094c02089a711a214644b4404b8c5a))) (q (ReplayFast.packedGroup 4 0x5400b401b80061ecc345833c803302c400bcb2901e100060018a3b0001004e0018a3b0026000c0188013000204b40788385002e040400c80dd19a20c9472b401980020e1400b80270201005e0008385002603c400380dd001637e400c40138002001409c82090162004c0cb80db0326005c00780a10b85005e2ef80028027000406d80b1000a04e4078801316520402009c197000200140b3800306920dd465e828f16b6006c2948234800b0014009815d035200940aa4013802a000c0008013002e00c41c24017802600140008033002e0402009c001003e004c0148384802f009c06e40138002005c05980050026001400080dd01e2005c05986a3044a00b40308ba50771007e00080b1002e02cc2ce800501ba03ec00f810100420e1409284bb0ed2036c142804c8043000400b80b3003e0404002827a803f0004001801f0bbe0e1200fc7810002005c059800501ba03c4112802d00c2085200bc001000a007c01483850156007c00182f1002d007e0028001044a04b406e8003003e0e14092802f097627e4029814300bd007e000801f020204b4002802101b9009e0968021985203c200fc62d000203ec096800300420e146be801f006e014c294813100ae2634410805507ca09c464980730451007e00280dd0286035405a801f0012) (q (ReplayFast.packedGroup 3 0x6a400a8209000e003c7354009800a00040118139002a03c400187a7165204fa000c0050006000409c80db00121e9c0188a3b003204fa004c001025a004c07d838500120034340800b0ad2004407f400d801200041c2812d002603ec001839f02020034078806716e203dc2b48324801b006c0068dc500860ee2004c001070a036c00980fb000a000c0cb80b1002e0ab46be80f1000e059c06e8225069200243b284bb0196007c00888210d121dbc00e8511028608d40bf80a902da32f477180ec803b16842d1801c802300243b280110005007606e87650af2007200fc0090eca2e6200bc00101b6001409c80b10202) (ReplayFast.packedGroup 0 0x10006001401880af03610016000802301b602c400281390012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176713 : (runProg 6 (evenMask 217) (s2176713,get4 s2176713 0) p2176713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h64 h90 h100 h106 h112 h122 h123 h125 h126 h181
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2176713 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3817,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1004,(R u100 Z1773 100),(R Z2645 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3980,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1215,(R u70 Z1950 70),(R u126 Z2784 126)⟩,⟨⟨Z590,(R Z4058 u90 90),Z590,Z590⟩,Z1420,Z2203,Z2910⟩,⟨⟨(R u65 Z830 65),Z4158,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1567,Z2422,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3920,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1055 u69 69),(R u100 Z1833 100),Z2677⟩,⟨⟨(R Z443 u42 42),(R Z4000 u112 112),(R Z443 u42 42),(R Z443 u42 42)⟩,(R Z1293 u154 154),(R u71 Z2002 71),Z2810⟩,⟨⟨(R Z632 u69 69),Z4080,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1462,(R u100 Z2257 100),(R u121 Z2942 121)⟩,⟨(R Z895 u90 90),Z1598,(R u57 Z2496 57),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3942,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1116 7),(R Z1875 u5 5),(R u100 Z2693 100)⟩,⟨⟨Z504,Z4018,Z504,Z504⟩,(R Z1372 u123 123),(R u57 Z2083 57),Z2838⟩,⟨⟨(R Z709 u143 143),Z4099,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1492,Z2315,(R u57 Z3015 57)⟩,⟨Z928,Z1635,(R Z2562 u178 178),Z3321⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3962,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1172,(R u6 Z1914 6),(R Z2750 u125 125)⟩,⟨⟨Z554,Z4039,Z554,Z554⟩,Z1388,(R u106 Z2156 106),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z752,Z4139,Z752,Z752⟩,Z1540,(R u126 (R u106 Z2372 106) 126),(R Z3104 u122 122)⟩,⟨(R Z975 u148 148),Z1693,(R Z2591 u122 122),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R u100 Z1778 100),Z2649⟩,⟨⟨(R u65 Z396 65),(R Z3984 u90 90),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1225 57),(R u7 Z1965 7),(R u126 Z2788 126)⟩,⟨⟨Z610,Z4063,Z610,Z610⟩,(R Z1424 u90 90),(R Z2219 u123 123),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z837 65),Z4164,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1572,(R Z2429 u112 112),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3924 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1086 70),(R u100 Z1839 100),(R u100 Z2681 100)⟩,⟨⟨(R u106 Z460 106),Z4004,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1327,Z2011,Z2814⟩,⟨⟨(R u70 Z664 70),Z4084,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1471,(R u106 (R u100 Z2264 100) 106),(R u57 Z2948 57)⟩,⟨Z902,(R (R Z1613 u64 64) u160 160),(R u121 Z2516 121),Z3295⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3946,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1139 71),Z1884,Z2704⟩,⟨⟨Z512,(R Z4024 u112 112),Z512,Z512⟩,Z1376,(R u121 (R u106 Z2100 106) 121),Z2843⟩,⟨⟨(R u71 Z721 71),Z4125,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u126 Z1511 126),(R Z2325 u125 125),(R (R Z3075 u64 64) u188 188)⟩,⟨Z935,Z1639,(R Z2567 u178 178),Z3372⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3966,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1181,(R u6 Z1921 6),Z2754⟩,⟨⟨Z560,Z4043,Z560,Z560⟩,Z1392,(R (R u106 Z2166 106) u122 122),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z766,(R Z4143 u112 112),Z766,Z766⟩,Z1547,Z2385,(R u57 Z3122 57)⟩,⟨Z979,(R u106 Z1724 106),(R Z2615 u179 179),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,Z1786,Z2656⟩,⟨⟨(R u65 Z408 65),Z3988,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1257 121),(R u7 Z1978 7),(R u126 Z2793 126)⟩,⟨⟨Z618,(R Z4069 u112 112),Z618,Z618⟩,(R Z1450 u157 157),Z2223,(R u57 Z2920 57)⟩,⟨Z856,Z1578,(R Z2433 u112 112),Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3928,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1095 70),(R u100 Z1848 100),(R u100 Z2685 100)⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,Z1349,(R u100 Z2038 100),Z2820⟩,⟨⟨(R u70 Z673 70),Z4089,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),(R Z2297 u173 173),(R u57 Z3001 57)⟩,⟨Z911,Z1619,(R u121 Z2525 121),(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3950,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),Z1892,Z2733⟩,⟨⟨Z521,Z4028,Z521,Z521⟩,Z1380,(R u121 Z2107 121),Z2847⟩,⟨⟨(R u71 Z729 71),Z4129,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u126 Z1523 126),Z2329,Z3095⟩,⟨Z945,(R u65 Z1670 65),Z2573,Z3380⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3970,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1200,(R u70 Z1935 70),Z2765⟩,⟨⟨Z567,(R Z4048 u90 90),Z567,Z567⟩,Z1406,Z2170,Z2890⟩,⟨⟨(R Z789 u112 112),Z4148,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1559,Z2394,(R u126 Z3199 126)⟩,⟨Z988,(R u100 Z1731 100),(R Z2620 u179 179),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3910,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1048,(R u100 Z1827 100),Z2665⟩,⟨⟨Z417,Z3996,Z417,Z417⟩,(R Z1263 u90 90),(R u71 Z1994 71),Z2802⟩,⟨⟨(R Z627 u69 69),Z4073,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1456,Z2242,(R u57 Z2924 57)⟩,⟨Z875,Z1583,(R (R Z2460 u64 64) u176 176),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z188,Z3932,Z188,Z188⟩,(R u70 Z1102 70),Z1852,(R u100 Z2689 100)⟩,⟨⟨Z493,Z4014,Z493,Z493⟩,Z1362,Z2064,Z2834⟩,⟨⟨(R u70 Z679 70),Z4095,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1483,Z2304,(R u57 Z3011 57)⟩,⟨Z921,Z1623,(R u121 Z2532 121),Z3317⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3954,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1155 71),(R Z1902 u69 69),Z2742⟩,⟨⟨Z540,Z4033,Z540,Z540⟩,Z1384,(R u106 Z2148 106),Z2856⟩,⟨⟨Z739,Z4134,Z739,Z739⟩,Z1536,(R u126 (R u106 Z2361 106) 126),(R (R Z3100 u122 122) u123 123)⟩,⟨Z950,(R u65 Z1681 65),Z2583,Z3386⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3974,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1210,(R u70 Z1944 70),Z2780⟩,⟨⟨Z577,(R Z4054 u90 90),Z577,Z577⟩,Z1410,(R Z2194 u171 171),Z2906⟩,⟨⟨(R u65 Z821 65),Z4153,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1563,Z2399,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨Z1000,Z1760,Z2639,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1013,(R u100 Z1774 100),(R Z2646 u123 123)⟩,⟨⟨Z368,Z3981,Z368,Z368⟩,Z1216,(R u70 Z1951 70),Z2785⟩,⟨⟨Z596,(R Z4059 u90 90),Z596,Z596⟩,Z1421,Z2209,Z2911⟩,⟨⟨(R u65 Z832 65),Z4159,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1569,Z2424,Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3921,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1056 u69 69),(R u100 Z1835 100),Z2678⟩,⟨⟨Z448,Z4001,Z448,Z448⟩,(R Z1294 u154 154),(R u71 Z2003 71),Z2811⟩,⟨⟨Z633,Z4081,Z633,Z633⟩,Z1465,(R u100 Z2258 100),(R u121 Z2943 121)⟩,⟨(R Z896 u90 90),(R (R Z1609 u64 64) u160 160),(R u57 Z2497 57),(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3943,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1120 7),Z1880,Z2695⟩,⟨⟨Z506,Z4019,Z506,Z506⟩,(R Z1373 u123 123),(R u121 (R u106 Z2093 106) 121),Z2839⟩,⟨⟨(R u71 Z714 71),Z4101,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1493,Z2317,Z3052⟩,⟨Z929,Z1636,(R Z2563 u178 178),Z3325⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3963 u112 112),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1174,(R u6 Z1915 6),(R Z2751 u125 125)⟩,⟨⟨Z555,(R Z4040 u112 112),Z555,Z555⟩,Z1389,(R u106 Z2158 106),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z755,(R Z4140 u112 112),Z755,Z755⟩,Z1541,(R u126 (R u106 Z2374 106) 126),(R u57 Z3116 57)⟩,⟨(R Z976 u148 148),(R (R Z1715 u36 36) u42 42),(R Z2592 u122 122),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3898,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1034,(R u100 Z1780 100),Z2651⟩,⟨⟨(R u65 Z399 65),Z3985,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1226 57),(R u7 Z1967 7),(R u126 Z2790 126)⟩,⟨⟨Z612,Z4064,Z612,Z612⟩,(R Z1425 u90 90),(R Z2220 u123 123),(R u57 Z2917 57)⟩,⟨⟨Z840,Z4166,Z840,Z840⟩,Z1573,(R Z2430 u112 112),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3925,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1089 70),(R u100 Z1841 100),Z2682⟩,⟨⟨(R Z468 u90 90),Z4005,(R Z468 u90 90),(R Z468 u90 90)⟩,(R Z1344 u155 155),Z2019,Z2815⟩,⟨⟨(R u70 Z667 70),Z4085,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),(R u106 Z2265 106),(R u57 Z2950 57)⟩,⟨Z903,Z1614,(R u121 Z2519 121),Z3297⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3947 u90 90),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1142 71),Z1886,Z2729⟩,⟨⟨Z513,Z4025,Z513,Z513⟩,Z1377,(R u121 Z2102 121),Z2844⟩,⟨⟨(R u71 Z723 71),Z4126,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u126 Z1516 126),(R Z2326 u125 125),(R Z3076 u188 188)⟩,⟨Z937,Z1640,Z2568,Z3373⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3967,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1190,(R u6 Z1923 6),Z2757⟩,⟨⟨Z562,Z4044,Z562,Z562⟩,Z1393,(R (R u106 Z2167 106) u122 122),Z2886⟩,⟨⟨Z771,(R Z4144 u112 112),Z771,Z771⟩,Z1549,Z2388,(R u57 Z3123 57)⟩,⟨Z980,Z1725,(R Z2616 u179 179),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3906,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,Z1789,Z2658⟩,⟨⟨(R u65 Z409 65),Z3989,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1258 121),(R u71 Z1988 71),(R u126 Z2794 126)⟩,⟨⟨Z619,Z4070,Z619,Z619⟩,(R Z1451 u157 157),Z2229,(R u57 Z2921 57)⟩,⟨Z860,Z1579,(R (R Z2456 u64 64) u176 176),Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3929,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1097 70),(R u100 Z1849 100),Z2686⟩,⟨⟨Z481,Z4009,Z481,Z481⟩,Z1350,(R u100 Z2043 100),Z2821⟩,⟨⟨(R u70 Z674 70),Z4092,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),(R Z2299 u173 173),(R u57 Z3002 57)⟩,⟨Z913,Z1620,(R u121 Z2528 121),(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3951,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),Z1895,Z2736⟩,⟨⟨Z522,Z4029,Z522,Z522⟩,Z1381,(R u121 Z2109 121),Z2849⟩,⟨⟨(R u71 Z730 71),Z4131,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1528 u90 90),Z2331,Z3096⟩,⟨Z947,(R u65 Z1673 65),Z2577,Z3382⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3971,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1202,(R u70 Z1938 70),Z2766⟩,⟨⟨Z574,(R Z4049 u90 90),Z574,Z574⟩,Z1407,Z2179,Z2893⟩,⟨⟨(R Z790 u112 112),Z4149,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1560,Z2395,(R u126 Z3200 126)⟩,⟨Z995,(R u106 (R u100 Z1733 100) 106),Z2623,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3911,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1051 u69 69),(R u100 Z1828 100),Z2674⟩,⟨⟨Z421,Z3997,Z421,Z421⟩,(R Z1290 u154 154),(R u71 Z1997 71),Z2806⟩,⟨⟨(R Z628 u69 69),Z4074,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1457,(R u106 (R u100 Z2251 100) 106),(R u57 Z2925 57)⟩,⟨Z878,Z1584,Z2488,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3933,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1103 70),Z1860,(R u100 Z2690 100)⟩,⟨⟨Z495,Z4015,Z495,Z495⟩,Z1365,(R u57 Z2076 57),Z2835⟩,⟨⟨Z682,Z4096,Z682,Z682⟩,Z1484,Z2306,(R u57 Z3012 57)⟩,⟨Z924,Z1626,Z2537,Z3318⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3959,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1156 71),(R Z1903 u69 69),Z2745⟩,⟨⟨(R Z550 u140 140),Z4034,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1385,(R u106 Z2150 106),Z2857⟩,⟨⟨Z745,Z4135,Z745,Z745⟩,Z1537,(R u106 Z2362 106),(R (R Z3101 u122 122) u123 123)⟩,⟨Z951,(R u65 Z1682 65),Z2586,Z3388⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3977,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1212,(R u70 Z1946 70),(R u126 Z2781 126)⟩,⟨⟨Z578,(R (R Z4055 u90 90) u112 112),Z578,Z578⟩,Z1411,(R Z2195 u171 171),Z2907⟩,⟨⟨(R u65 Z824 65),Z4154,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1564,Z2419,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨Z1001,Z1763,(R Z2641 u123 123),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R u100 Z1775 100),Z2647⟩,⟨⟨(R u1 Z370 1),Z3982,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1220 57),Z1952,Z2786⟩,⟨⟨Z599,(R Z4060 u90 90),Z599,Z599⟩,(R Z1422 u90 90),Z2214,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z834 65),Z4161,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1570,Z2425,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3922,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1057,(R u100 Z1836 100),(R u100 Z2679 100)⟩,⟨⟨(R u106 Z451 106),Z4002,(R u106 Z451 106),(R u106 Z451 106)⟩,(R Z1295 u154 154),(R u71 Z2004 71),Z2812⟩,⟨⟨(R u6 Z651 6),(R Z4082 u112 112),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1466,Z2259,(R u121 Z2944 121)⟩,⟨(R Z897 u90 90),(R (R Z1610 u64 64) u160 160),(R u57 Z2499 57),(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3944,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),Z1881,Z2700⟩,⟨⟨Z507,Z4022,Z507,Z507⟩,(R Z1374 u123 123),(R u121 (R u106 Z2096 106) 121),Z2840⟩,⟨⟨(R u71 Z717 71),Z4123,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1509,Z2320,(R (R Z3073 u64 64) u188 188)⟩,⟨Z931,Z1637,(R Z2564 u178 178),Z3327⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3964 u112 112),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1176,(R u6 Z1918 6),(R Z2752 u125 125)⟩,⟨⟨Z556,Z4041,Z556,Z556⟩,Z1390,(R u106 Z2161 106),(R Z2882 u184 184)⟩,⟨⟨Z758,(R Z4141 u112 112),Z758,Z758⟩,Z1543,Z2382,(R u57 Z3117 57)⟩,⟨(R Z977 u148 148),(R u106 (R u100 Z1721 100) 106),(R Z2593 u122 122),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3902,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1035,Z1783,Z2652⟩,⟨⟨(R u65 Z402 65),Z3986,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1229 57),(R u7 Z1971 7),Z2791⟩,⟨⟨Z613,Z4067,Z613,Z613⟩,(R Z1427 u90 90),(R Z2221 u123 123),(R u57 Z2918 57)⟩,⟨Z845,Z1575,(R Z2431 u112 112),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3926,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1091 70),(R u100 Z1846 100),(R u100 Z2683 100)⟩,⟨⟨Z474,Z4006,Z474,Z474⟩,(R Z1345 u155 155),Z2025,Z2817⟩,⟨⟨(R u70 Z668 70),Z4086,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1477 u125 125),(R u100 Z2269 100),(R u57 Z2955 57)⟩,⟨Z905,Z1616,(R u121 Z2522 121),Z3299⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3948 u90 90),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1144 71),Z1889,Z2730⟩,⟨⟨Z516,Z4026,Z516,Z516⟩,Z1378,(R u121 Z2104 121),Z2845⟩,⟨⟨(R u71 Z726 71),Z4127,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u126 Z1517 126),(R Z2327 u125 125),(R (R Z3077 u64 64) u188 188)⟩,⟨Z939,(R u1 Z1644 1),Z2570,Z3375⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3968,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1194,(R u6 Z1924 6),Z2759⟩,⟨⟨Z564,Z4045,Z564,Z564⟩,Z1394,(R (R u106 Z2168 106) u122 122),Z2887⟩,⟨⟨Z777,(R Z4146 u112 112),Z777,Z777⟩,Z1550,Z2392,(R u57 Z3124 57)⟩,⟨Z985,(R u106 Z1727 106),(R Z2618 u179 179),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3907 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1043,Z1798,Z2660⟩,⟨⟨(R u65 Z411 65),Z3990,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1260 121),(R u71 Z1991 71),(R u126 Z2796 126)⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,(R Z1454 u157 157),Z2230,(R u57 Z2922 57)⟩,⟨Z863,Z1581,(R (R Z2458 u64 64) u176 176),Z3247⟩⟩,⟨⟨⟨Z141,Z3930,Z141,Z141⟩,(R u70 Z1099 70),(R u100 Z1850 100),(R u100 Z2687 100)⟩,⟨⟨Z484,Z4010,Z484,Z484⟩,Z1359,(R u100 Z2049 100),Z2823⟩,⟨⟨(R u70 Z676 70),Z4093,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,(R Z2300 u173 173),(R u57 Z3003 57)⟩,⟨Z916,Z1621,(R u121 Z2529 121),Z3308⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3952,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1152 71),(R Z1900 u69 69),Z2738⟩,⟨⟨Z526,Z4031,Z526,Z526⟩,Z1382,(R u106 Z2144 106),Z2850⟩,⟨⟨(R u71 Z732 71),(R Z4132 u112 112),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,Z2333,Z3098⟩,⟨Z948,(R u65 Z1676 65),Z2579,Z3384⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3972,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1204,(R u70 Z1940 70),(R Z2778 u62 62)⟩,⟨⟨Z575,(R Z4050 u90 90),Z575,Z575⟩,Z1408,(R Z2191 u171 171),Z2899⟩,⟨⟨(R Z791 u112 112),Z4150,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1561,Z2396,(R u126 Z3204 126)⟩,⟨Z998,(R u106 Z1736 106),Z2626,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3912,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1053 u69 69),(R u100 Z1829 100),Z2675⟩,⟨⟨Z424,Z3998,Z424,Z424⟩,(R Z1291 u154 154),(R u71 Z1999 71),Z2807⟩,⟨⟨(R Z630 u69 69),Z4076,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1459,(R u106 Z2252 106),(R u57 Z2927 57)⟩,⟨Z884,Z1585,(R u57 Z2490 57),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3934,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1105,Z1866,Z2691⟩,⟨⟨Z501,(R Z4016 u90 90),Z501,Z501⟩,(R Z1370 u123 123),(R u57 Z2080 57),Z2836⟩,⟨⟨Z686,Z4097,Z686,Z686⟩,Z1486,Z2307,(R u57 Z3013 57)⟩,⟨Z925,Z1628,Z2541,Z3319⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3960,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1158,(R Z1904 u69 69),(R Z2747 u125 125)⟩,⟨⟨(R Z552 u140 140),Z4035,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1386,(R u106 Z2152 106),Z2858⟩,⟨⟨Z746,Z4136,Z746,Z746⟩,Z1538,(R u126 Z2363 126),(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z973 u148 148),(R u65 Z1685 65),(R Z2588 u122 122),Z3390⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3978,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1213,(R u70 Z1947 70),Z2782⟩,⟨⟨Z579,(R Z4056 u90 90),Z579,Z579⟩,Z1418,(R Z2196 u171 171),Z2908⟩,⟨⟨(R u65 Z826 65),Z4155,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1565,Z2420,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨Z1002,(R Z1768 u36 36),(R Z2642 u123 123),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,(R u100 Z1777 100),Z2648⟩,⟨⟨(R Z391 u137 137),(R Z3983 u90 90),(R Z391 u137 137),(R Z391 u137 137)⟩,(R u57 Z1223 57),Z1958,(R u126 Z2787 126)⟩,⟨⟨Z609,(R Z4062 u90 90),Z609,Z609⟩,(R Z1423 u90 90),(R Z2217 u123 123),(R u57 Z2915 57)⟩,⟨⟨(R u65 Z835 65),Z4162,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1571,Z2427,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3923 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1079 u150 150),(R u100 Z1838 100),Z2680⟩,⟨⟨(R u106 Z454 106),Z4003,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1322,Z2005,Z2813⟩,⟨⟨(R u70 Z661 70),Z4083,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,(R u106 (R u100 Z2263 100) 106),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z898,(R (R Z1612 u64 64) u160 160),(R u57 Z2503 57),(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3945,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),Z1883,Z2703⟩,⟨⟨Z510,Z4023,Z510,Z510⟩,Z1375,(R u121 (R u106 Z2098 106) 121),Z2841⟩,⟨⟨(R u71 Z720 71),(R Z4124 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,(R Z2323 u125 125),(R (R Z3074 u64 64) u188 188)⟩,⟨Z933,Z1638,(R Z2565 u178 178),Z3328⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3965,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1178,(R u6 Z1920 6),Z2753⟩,⟨⟨Z557,Z4042,Z557,Z557⟩,Z1391,(R (R u106 Z2164 106) u122 122),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z760,(R Z4142 u112 112),Z760,Z760⟩,Z1544,Z2383,(R u57 Z3118 57)⟩,⟨Z978,(R u100 Z1722 100),Z2594,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3904,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,Z1784,Z2654⟩,⟨⟨(R u65 Z405 65),Z3987,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1255 121),(R u7 Z1977 7),Z2792⟩,⟨⟨Z616,Z4068,Z616,Z616⟩,Z1428,(R Z2222 u123 123),(R u57 Z2919 57)⟩,⟨Z854,Z1576,(R Z2432 u112 112),(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3927,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1093 70),(R u100 Z1847 100),Z2684⟩,⟨⟨Z475,Z4007,Z475,Z475⟩,(R Z1346 u155 155),(R Z2034 u36 36),Z2819⟩,⟨⟨(R u70 Z670 70),Z4087,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),Z2276,(R u57 Z3000 57)⟩,⟨Z907,Z1617,(R u121 Z2523 121),(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3949,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),Z1890,Z2732⟩,⟨⟨Z519,Z4027,Z519,Z519⟩,Z1379,(R u121 Z2106 121),Z2846⟩,⟨⟨(R u71 Z727 71),Z4128,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u126 Z1522 126),(R Z2328 u125 125),(R (R Z3078 u64 64) u188 188)⟩,⟨Z942,(R u1 Z1653 1),Z2571,Z3378⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3969,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1196,(R u6 Z1925 6),Z2760⟩,⟨⟨Z566,Z4047,Z566,Z566⟩,Z1395,(R (R u106 Z2169 106) u122 122),Z2888⟩,⟨⟨(R Z787 u112 112),Z4147,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1552,Z2393,(R u126 Z3198 126)⟩,⟨Z986,(R u106 (R u100 Z1730 100) 106),(R Z2619 u179 179),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3908 u90 90),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1045,(R u100 Z1826 100),Z2662⟩,⟨⟨(R u65 Z412 65),Z3995,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1261 121),(R u71 Z1993 71),(R u126 Z2797 126)⟩,⟨⟨Z625,Z4072,Z625,Z625⟩,Z1455,Z2233,(R u57 Z2923 57)⟩,⟨Z872,Z1582,(R (R Z2459 u64 64) u176 176),Z3257⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3931,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1100 70),(R u100 Z1851 100),Z2688⟩,⟨⟨Z490,Z4013,Z490,Z490⟩,Z1360,(R Z2061 u112 112),Z2833⟩,⟨⟨(R u70 Z677 70),(R Z4094 u112 112),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1482,(R Z2302 u173 173),(R u57 Z3010 57)⟩,⟨Z919,Z1622,(R u121 Z2531 121),(R Z3315 u112 112)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3953,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1153 71),(R Z1901 u69 69),Z2739⟩,⟨⟨Z527,(R Z4032 u90 90),Z527,Z527⟩,Z1383,(R u106 Z2147 106),Z2855⟩,⟨⟨Z735,Z4133,Z735,Z735⟩,Z1535,(R u106 Z2360 106),(R (R Z3099 u122 122) u123 123)⟩,⟨Z949,(R u65 Z1679 65),Z2580,Z3385⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3973,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1207,(R u70 Z1941 70),(R Z2779 u62 62)⟩,⟨⟨Z576,(R Z4053 u90 90),Z576,Z576⟩,Z1409,(R Z2193 u171 171),Z2901⟩,⟨⟨Z792,Z4152,Z792,Z792⟩,Z1562,Z2398,(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨Z999,Z1746,Z2636,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3914,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1054 u69 69),(R u100 Z1832 100),(R u100 Z2676 100)⟩,⟨⟨Z433,(R Z3999 u112 112),Z433,Z433⟩,(R Z1292 u154 154),(R u71 Z2000 71),Z2808⟩,⟨⟨(R Z631 u69 69),Z4077,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1460,(R u106 Z2253 106),(R (R u57 Z2929 57) u185 185)⟩,⟨(R Z892 u90 90),Z1587,(R u57 Z2493 57),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3938,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1110,Z1869,(R u100 Z2692 100)⟩,⟨⟨Z503,Z4017,Z503,Z503⟩,(R Z1371 u123 123),(R u57 Z2081 57),Z2837⟩,⟨⟨(R u7 Z703 7),Z4098,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,Z2311,(R u57 Z3014 57)⟩,⟨Z926,Z1634,Z2545,Z3320⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3961,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,Z1905,(R Z2748 u125 125)⟩,⟨⟨(R Z553 u140 140),Z4038,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1387,(R u106 Z2154 106),Z2859⟩,⟨⟨Z749,Z4137,Z749,Z749⟩,Z1539,(R u126 Z2365 126),(R Z3103 u123 123)⟩,⟨(R Z974 u148 148),Z1687,(R Z2589 u122 122),Z3413⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3979,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1214,(R u70 Z1949 70),Z2783⟩,⟨⟨Z580,(R Z4057 u90 90),Z580,Z580⟩,Z1419,Z2201,Z2909⟩,⟨⟨(R u65 Z828 65),Z4157,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1566,Z2421,(R u126 (R Z3210 u122 122) 126)⟩,⟨Z1003,(R Z1769 u36 36),(R Z2644 u123 123),Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176713 ok2176713)
