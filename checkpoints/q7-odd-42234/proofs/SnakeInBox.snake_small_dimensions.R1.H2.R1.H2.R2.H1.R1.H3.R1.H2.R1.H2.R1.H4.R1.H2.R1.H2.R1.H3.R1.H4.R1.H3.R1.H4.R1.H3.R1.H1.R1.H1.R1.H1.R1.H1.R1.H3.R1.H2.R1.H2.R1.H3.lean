import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2466004 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 68726792364093) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 10201653272) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021045) (lf 5839052823)) (node (node (lf 1695903) (lf 3211543) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 139648178307096) (lf 7315267629) (lf 7315267629)) (lf 11806208975238779568160) (lf 14899871904)) (node (node (lf 100615985504407) (lf 3195205) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282405043) (lf 14630469718) (lf 12282405043) (lf 12282405043)) (lf 98530627489893313900199942) (lf 13355938164705535279146)) (node (node (lf 4228128799) (lf 3391859) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 6375989319) (lf 69826572574767))) (node (node (node (lf 1089541) (lf 1720444884026638398) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 14630838362) (lf 11879637157) (lf 11879637157)) (lf 1564735) (lf 1794139)) (node (node (lf 5570224147) (lf 3195173) (lf 5570224147) (lf 5570224147)) (node (lf 3288719403) (lf 109963377180726) (lf 3288719403) (lf 3288719403)) (lf 1597507) (lf 15369789635)) (node (node (lf 101715631349909) (lf 3211601) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538930286629) (lf 138553766936676) (lf 33538930286629) (lf 33538930286629)) (lf 1044949476249747592) (lf 62129722712165)) (node (node (lf 12819095703) (lf 3416479) (lf 12819095703) (lf 12819095703)) (lf 136902151184537) (lf 62127843434569) (lf 1144046262788374702))) (node (node (node (lf 1368199) (lf 3227907) (lf 1368199) (lf 1368199)) (node (lf 1044931881714614408) (lf 12080783412) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 69823216672799) (lf 122060489244874)) (node (node (lf 46731190509587) (lf 3244337) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452267) (lf 128655343566906) (lf 16040452267) (lf 16040452267)) (lf 1613893) (lf 130307766132933)) (node (node (lf 10404368998033204142098) (lf 3277149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638441930791) (lf 129206509461699) (lf 110016382146554406048989228)) (node (node (lf 12953329817) (lf 10201636888) (lf 12953329817) (lf 12953329817)) (lf 105015911276715) (lf 6107603027) (lf 132507057856721))) (node (node (node (lf 1679517) (lf 3260685) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 16912449553) (lf 129205167038635) (lf 129205167038635)) (lf 140200551866527) (lf 52232909938719)) (node (node (lf 6641530511650192507012) (lf 3277113) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607919) (lf 13422477384) (lf 132504104607919) (lf 132504104607919)) (lf 117111747322053) (lf 132506789388489)) (node (node (lf 2214830101) (lf 3457383) (lf 2214830101) (lf 2214830101)) (lf 9076653868811560468630) (lf 7315628109) (lf 139104127590605)) (node (node (lf 12013854883) (lf 14630821978) (lf 12013854883) (lf 12013854883)) (lf 68723570860077) (lf 51132995625029) (lf 1859763)))) (node (node (node (node (lf 548899) (lf 1711436585126035516) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 12214919222) (lf 125906229502117) (lf 125906229502117)) (lf 106115557138589) (lf 12617996332616565440534)) (node (node (lf 270353) (lf 3195163) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 109963242962996) (lf 11879686315) (lf 11879686315)) (lf 106115691421881) (lf 1704096)) (node (node (lf 819742003801809030) (lf 3211591) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12550856883) (lf 16643981398) (lf 12550856883) (lf 12550856883)) (lf 113263053914246) (lf 131407546245291)) (node (node (lf 6375596059) (lf 3539315) (lf 6375596059) (lf 6375596059)) (lf 136902151184567) (lf 14027448519) (lf 69826438324303))) (node (node (node (lf 565253) (lf 140204310388927) (lf 565253) (lf 565253)) (node (lf 15637880999) (lf 15704580202) (lf 15637880999) (lf 15637880999)) (lf 69823350956091) (lf 51133398278219)) (node (node (lf 10134659219) (lf 3162407) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 125356540198966) (lf 3154468903) (lf 3154468903)) (lf 5033746499) (lf 1053967672365564066)) (node (node (lf 828746454143238280) (lf 3391829) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11363464594523139899412) (lf 138554169589866) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 58829174300739) (lf 68726792478821)) (node (node (lf 1318945) (lf 3359103) (lf 1318945) (lf 1318945)) (lf 34638710399019) (lf 14027448525) (lf 1974385))) (node (node (node (lf 13490135177) (lf 3350935) (lf 13490135177) (lf 13490135177)) (node (lf 1400875) (lf 12885426193) (lf 1400875) (lf 1400875)) (lf 106115691405487) (lf 999919527894007962)) (node (node (lf 46732801187861) (lf 3391797) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 139650460008506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 46734412161093) (lf 1062977070778040484)) (node (node (lf 120407060603027) (lf 3277151) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579666835947542) (lf 1053955576194228418) (lf 132507057873101)) (node (node (lf 2885984291) (lf 12214902838) (lf 2885984291) (lf 2885984291)) (lf 855787295844221098) (lf 5839151171) (lf 8892402629997261095088))) (node (node (node (lf 385041) (lf 3211535) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 100065759117336) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588751548590) (lf 69825364418591)) (node (node (lf 7822230220957885309060) (lf 3522875) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174817457) (lf 131954818023496) (lf 16174817457) (lf 16174817457)) (lf 7822338331541218279556) (lf 15638241481)) (node (node (lf 6241361941) (lf 3441003) (lf 6241361941) (lf 6241361941)) (lf 66524279136309) (lf 15906480331) (lf 8855504637150434525356)) (node (node (lf 8338730055520019054755) (lf 15704563818) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311925) (lf 12544200348022960848916) (lf 16712130743)))) (node (node (node (node (lf 1597573) (lf 2072764) (lf 1597573) (lf 1597573)) (node (lf 3691307043) (lf 12886007872) (lf 3691307043) (lf 3691307043)) (lf 139100905971885) (lf 8120885321)) (node (node (lf 1450129) (lf 3490079) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 125356405981236) (lf 11879686309) (lf 11879686309)) (lf 106115691323553) (lf 6778806339)) (node (node (lf 1677910037) (lf 3162443) (lf 1677910037) (lf 1677910037)) (node (lf 12550824083) (lf 128657491050586) (lf 12550824083) (lf 12550824083)) (lf 5436416069) (lf 131407411765419)) (node (node (lf 86441664369572614550798358) (lf 3424633) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953526453) (lf 14966972619) (lf 140203907735787))) (node (node (node (lf 1613957) (lf 140204243271870) (lf 1613957) (lf 1613957)) (node (lf 15637815461) (lf 16644104312) (lf 15637815461) (lf 15637815461)) (lf 69823350956079) (lf 12765570287955625001034)) (node (node (lf 10403111059) (lf 3162411) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 138550679928886) (lf 7449468967) (lf 7449468967)) (lf 13356277955) (lf 1603340847750594628)) (node (node (lf 32437673631771) (lf 3424599) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447573) (lf 139654083887216) (lf 103916265447573) (lf 103916265447573)) (lf 12175328513094859710530) (lf 68726792478765)) (node (node (lf 106113677910173) (lf 3473791) (lf 106113677910173) (lf 106113677910173)) (lf 11584834534455804051482) (lf 16174948559) (lf 13577312605488510795824))) (node (node (node (lf 630801) (lf 3547567) (lf 630801) (lf 630801)) (node (lf 10994520702001000833058) (lf 704529) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691372703) (lf 68725718605901)) (node (node (lf 117108257235091) (lf 3522869) (lf 117108257235091) (lf 117108257235091)) (node (lf 11215908654132681342992) (lf 119859653066816) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 97926090784102505085681668) (lf 7449894951)) (node (node (lf 120409073901723) (lf 3375461) (lf 120409073901723) (lf 120409073901723)) (lf 135802505339063) (lf 5167996997) (lf 130307900350637)) (node (node (lf 3422871587) (lf 12885991488) (lf 3422871587) (lf 3422871587)) (lf 855786745484361882) (lf 14698586323) (lf 811091))) (node (node (node (lf 385055) (lf 3326223) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 116558433779736) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9371806279240076607646) (lf 14967070879)) (node (node (lf 30238650343447) (lf 3277119) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 14227783764) (lf 3959857203) (lf 3959857203)) (lf 8412670172896167501956) (lf 16712016073)) (node (node (lf 12684861595) (lf 3342701) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 1062963875027697860) (lf 1957999)) (node (node (lf 55528894341157) (lf 16644087928) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 14295908500) (lf 25233924152)))) (node (node (node (node (lf 1335443) (lf 69826438225983) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 14228185172) (lf 12282290339) (lf 12282290339)) (lf 9298023808194401697948) (lf 5704851481)) (node (node (lf 1812111379) (lf 3277089) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 138550545711156) (lf 15906218149) (lf 15906218149)) (lf 869299194305118368) (lf 811043)) (node (node (lf 101715094462613) (lf 3342667) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638579237) (lf 139652607492186) (lf 31339638579237) (lf 31339638579237)) (lf 128106595131529) (lf 1071986469458493610)) (node (node (lf 14966595743) (lf 3187075) (lf 14966595743) (lf 14966595743)) (lf 16711622837) (lf 16040845519) (lf 140203907735727))) (node (node (node (lf 319495) (lf 3162371) (lf 319495) (lf 319495)) (node (lf 15637881009) (lf 17046757502) (lf 15637881009) (lf 15637881009)) (lf 69823216705591) (lf 122610245066955)) (node (node (lf 7748434236364146507923) (lf 3309867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 116560715481146) (lf 12819243183) (lf 12819243183)) (lf 14161600707) (lf 1603340847750348836)) (node (node (lf 50029859659795) (lf 3359067) (lf 50029859659795) (lf 50029859659795)) (lf 828761849185206420) (lf 120410282221763) (lf 68727060930637)) (node (node (lf 12953329823) (lf 1089543) (lf 12953329823) (lf 12953329823)) (lf 105016045559963) (lf 16174948553) (lf 132507192107185))) (node (node (node (lf 630813) (lf 3293449) (lf 630813) (lf 630813)) (node (lf 102816082665643) (lf 15704342545) (lf 102816082665643) (lf 102816082665643)) (lf 105015911309487) (lf 12839352759550854397980)) (node (node (lf 99516339658901) (lf 3473719) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783085) (lf 136352327729216) (lf 106114751783085) (lf 106114751783085)) (lf 125907571876035) (lf 196819158614054)) (node (node (lf 1286173) (lf 3539301) (lf 1286173) (lf 1286173)) (lf 9076653869361651925158) (lf 6241787981) (lf 132507057823949)) (node (node (lf 11208532131) (lf 14228168788) (lf 11208532131) (lf 11208532131)) (lf 68723839311931) (lf 14698569875) (lf 2023651))) (node (node (node (lf 1302663) (lf 3178773) (lf 1302663) (lf 1302663)) (node (lf 4094009387) (lf 128653061865496) (lf 4094009387) (lf 4094009387)) (lf 35738222010417) (lf 140202699612319)) (node (node (lf 47832446984211) (lf 3440961) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405347) (lf 131955623329876) (lf 3691405347) (lf 3691405347)) (lf 5302198343) (lf 59930565173291)) (node (node (lf 846764701413228692) (lf 3441009) (lf 846764701413228692) (lf 846764701413228692)) (lf 11511308765289750364184) (lf 6376005711) (lf 8523751535)) (node (node (lf 12148056227) (lf 17046741118) (lf 12148056227) (lf 12148056227)) (lf 106115557187741) (lf 6376054867) (lf 16712122552))))) (node (node (node (node (node (lf 548869) (lf 208915598770268) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 12080021511) (lf 12148121765) (lf 12148121765)) (lf 139100906021037) (lf 52232641470535)) (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 100067638165556) (lf 4094009381) (lf 4094009381)) (lf 11806208975238779502624) (lf 1818784)) (node (node (lf 100615985488019) (lf 3227973) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550840499) (lf 15301640278) (lf 12550840499) (lf 12550840499)) (lf 113812943986883) (lf 13355929156955920744490)) (node (node (lf 6375612447) (lf 3424627) (lf 6375612447) (lf 6375612447)) (lf 136901614297269) (lf 7449862223) (lf 8523735147))) (node (node (node (lf 73733) (lf 1720444884026638398) (lf 73733) (lf 73733)) (node (lf 15637733541) (lf 15301640199) (lf 15637733541) (lf 15637733541)) (lf 35738356244535) (lf 52233044189267)) (node (node (lf 3422773267) (lf 3227941) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 116560447045686) (lf 3288719399) (lf 3288719399)) (lf 4765294659) (lf 15369789603)) (node (node (lf 6789122479188201341064) (lf 3244369) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608782372) (lf 139653278580836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1044949476249731208) (lf 68727060930667)) (node (node (lf 14966579351) (lf 3441021) (lf 14966579351) (lf 14966579351)) (lf 16711622809) (lf 62127843418185) (lf 1080995317913600174))) (node (node (node (lf 1630343) (lf 3260675) (lf 1630343) (lf 1630343)) (node (lf 1044936279761125512) (lf 12214255633) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 96111964126363120197550110) (lf 122060489244826)) (node (node (lf 46732801122323) (lf 3309873) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 131953878499386) (lf 12819226791) (lf 12819226791)) (lf 55530236715075) (lf 130307766132901)) (node (node (lf 102815008792731) (lf 3342685) (lf 102815008792731) (lf 102815008792731)) (lf 31339772698647) (lf 129207314800843) (lf 110016824881924623630434348)) (node (node (lf 7084274890716363292816) (lf 12080021509) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911276699) (lf 5704933443) (lf 132507057660081))) (node (node (node (lf 1679533) (lf 3293453) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 17046683665) (lf 102816082649251) (lf 102816082649251)) (lf 140200551833775) (lf 69825364451407)) (node (node (lf 7822122132367603810436) (lf 3359035) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460909) (lf 119860189937736) (lf 12953460909) (lf 12953460909)) (lf 125907840344261) (lf 16175145189)) (node (node (lf 4093911069) (lf 3506535) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 100344827939109294114947140) (lf 139104127590573)) (node (node (lf 15235080355) (lf 15301640197) (lf 15235080355) (lf 15235080355)) (lf 68723570860061) (lf 51132995624981) (lf 1728691)))) (node (node (node (node (lf 9518817198302440767492) (lf 1711436585126035516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 12482723847) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472885) (lf 5839167561)) (node (node (lf 401425) (lf 3244315) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 116560312827956) (lf 11611234469) (lf 11611234469)) (lf 106115691421873) (lf 1859683)) (node (node (lf 819742003734659206) (lf 3227975) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388643) (lf 16912449622) (lf 12282388643) (lf 12282388643)) (lf 1646665) (lf 130307900137643)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (lf 12416639129) (lf 14966989007) (lf 69826438324271))) (node (node (node (lf 1122437) (lf 140204310257855) (lf 1122437) (lf 1122437)) (node (lf 15637733513) (lf 16107044871) (lf 15637733513) (lf 15637733513)) (lf 35738356211759) (lf 51133398278171)) (node (node (lf 10403094675) (lf 3211559) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 128655075131446) (lf 4228243499) (lf 4228243499)) (lf 5570617411) (lf 1876069)) (node (node (lf 828750302635278472) (lf 3424597) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11363464596172608667668) (lf 139653681234026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979639883) (lf 59930565189709)) (node (node (lf 35736342749209) (lf 3383707) (lf 35736342749209) (lf 35736342749209)) (lf 33539064487979) (lf 132505178595533) (lf 62129856946225))) (node (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 13422362641) (lf 58827831877675) (lf 58827831877675)) (lf 106115691405471) (lf 51133398294605)) (node (node (lf 83418980732527781374738436) (lf 3424565) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 109964048269376) (lf 1450033) (lf 1450033)) (lf 55530505183301) (lf 1044961022799544484)) (node (node (lf 120409073885339) (lf 3318163) (lf 120409073885339) (lf 120409073885339)) (lf 11437233557518980268054) (lf 1053962173398212802) (lf 132507057873069)) (node (node (lf 3422855203) (lf 12482723845) (lf 3422855203) (lf 3422855203)) (lf 855787295844221082) (lf 5839151123) (lf 1085498367919390896))) (node (node (node (lf 647185) (lf 3244303) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 102264782405656) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371810785588751548574) (lf 12913148743045081579550)) (node (node (lf 1237015) (lf 3277117) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 136352864600136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8412634141899923931268) (lf 136905372803273)) (node (node (lf 6241624093) (lf 3457387) (lf 6241624093) (lf 6241624093)) (lf 35737953558553) (lf 14027432133) (lf 9298240007368015970476)) (node (node (lf 1351717) (lf 16107044869) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 117112149942421) (lf 17114783927)))) (node (node (node (node (lf 1204359) (lf 16980476092) (lf 1204359) (lf 1204359)) (node (lf 3691372583) (lf 13422362631) (lf 3691372583) (lf 3691372583)) (lf 139100905971869) (lf 5839069209)) (node (node (lf 1712273) (lf 3522847) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 128654940913716) (lf 12685025453) (lf 12685025453)) (lf 106115557171361) (lf 6778806307)) (node (node (lf 3825410069) (lf 3195211) (lf 3825410069) (lf 3825410069)) (node (lf 6863008549520194945170) (lf 131956025983066) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12101424440460528091144) (lf 129207851638955)) (node (node (lf 10805829787) (lf 3449251) (lf 10805829787) (lf 10805829787)) (lf 106115288703129) (lf 16040714443) (lf 132507192090831))) (node (node (node (lf 1105927) (lf 140204243140798) (lf 1105927) (lf 1105927)) (node (lf 15637880997) (lf 16912449543) (lf 15637880997) (lf 15637880997)) (lf 69823350956063) (lf 12765570287955625000986)) (node (node (lf 14161207443) (lf 3195179) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 139650191573046) (lf 7449600047) (lf 7449600047)) (lf 13624713411) (lf 1603340847750594596)) (node (node (lf 50029859676187) (lf 3473751) (lf 50029859676187) (lf 50029859676187)) (node (lf 103915996881045) (lf 138555109113976) (lf 103915996881045) (lf 103915996881045)) (lf 113813212455107) (lf 68727060930661)) (node (node (lf 10805829789) (lf 3506559) (lf 10805829789) (lf 10805829789)) (lf 11584825526706189451290) (lf 14027432137) (lf 1657386792661942320))) (node (node (node (lf 237573) (lf 3383707) (lf 237573) (lf 237573)) (node (lf 10994736874783114616866) (lf 14630469649) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200686117047) (lf 68725718605853)) (node (node (lf 99516339626131) (lf 3359031) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124826914795126800) (lf 125357211287616) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 97926681079912863791333380) (lf 6644359207)) (node (node (lf 120409073868947) (lf 3391845) (lf 120409073868947) (lf 120409073868947)) (lf 105015642742935) (lf 6241755211) (lf 139104127639757)) (node (node (lf 6644097059) (lf 13422362629) (lf 6644097059) (lf 6644097059)) (lf 1548349) (lf 14295916739) (lf 811059))) (node (node (node (lf 647199) (lf 3391763) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 10201251864) (lf 1417261) (lf 1417261)) (lf 1581121) (lf 17114587343)) (node (node (lf 47830836387863) (lf 3350935) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187619) (lf 119860995244116) (lf 3557187619) (lf 3557187619)) (lf 1630279) (lf 1117024664621449416)) (node (node (lf 10805813397) (lf 3285391) (lf 10805813397) (lf 10805813397)) (lf 66524816023605) (lf 1695823) (lf 7584211051)) (node (node (lf 10773132750418740527108) (lf 16912449541) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 95507501207548606221221916) (lf 117112082825364) (lf 136905775456441)))) (node (node (node (node (lf 1597587) (lf 210015244632158) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 704519) (lf 12282355879) (lf 12282355879)) (lf 9298023808194401632412) (lf 8120868889)) (node (node (lf 3422724115) (lf 3293473) (lf 3422724115) (lf 3422724115)) (node (lf 15906349229) (lf 139650057355316) (lf 15906349229) (lf 15906349229)) (lf 869299194305052832) (lf 7181459523)) (node (node (lf 88520954929289) (lf 3375437) (lf 88520954929289) (lf 88520954929289)) (node (lf 33538661834789) (lf 128658162139236) (lf 33538661834789) (lf 33538661834789)) (lf 1044949476249747652) (lf 1062978719843958954)) (node (node (lf 10671579287) (lf 3219847) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 8781650092566125297862) (lf 140203773485263))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 15637815433) (lf 10200743953) (lf 15637815433) (lf 15637815433)) (lf 69823216705583) (lf 122610245066907)) (node (node (lf 1220629) (lf 3326251) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 12482953274) (lf 16040468655) (lf 16040468655)) (lf 14161633475) (lf 128108474425541)) (node (node (lf 50031738740763) (lf 3391835) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 129206375243971) (lf 68727060930605)) (node (node (lf 106113677893785) (lf 139269) (lf 106113677893785) (lf 106113677893785)) (lf 103916399648939) (lf 8855378520966094717072) (lf 132507192074449))) (node (node (node (lf 630829) (lf 3178765) (lf 630829) (lf 630829)) (node (lf 129204361732267) (lf 16107044881) (lf 129204361732267) (lf 129204361732267)) (lf 105015911309471) (lf 1826911)) (node (node (lf 117108525703317) (lf 3522871) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849709) (lf 138551351017536) (lf 132503030849709) (lf 132503030849709)) (lf 117111747289283) (lf 196819963920422)) (node (node (lf 2214830107) (lf 3359079) (lf 2214830107) (lf 2214830107)) (lf 9076653869361651925142) (lf 7315529805) (lf 132507057823917)) (node (node (lf 11476967587) (lf 704517) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 1744981) (lf 2023635))) (node (node (node (lf 1433735) (lf 3195157) (lf 1433735) (lf 1433735)) (node (lf 7315234859) (lf 131951596797976) (lf 7315234859) (lf 7315234859)) (lf 35737953509409) (lf 1144036915530023070)) (node (node (lf 47832447049751) (lf 3522881) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405331) (lf 136353669906516) (lf 3691405331) (lf 3691405331)) (lf 5839069255) (lf 61030076801067)) (node (node (lf 1302559) (lf 3457393) (lf 1302559) (lf 1302559)) (lf 11511308769138242404376) (lf 7449747535) (lf 7584211023)) (node (node (lf 15369281699) (lf 139271) (lf 15369281699) (lf 15369281699)) (lf 139101174472891) (lf 5839151175) (lf 136905708339384))))) (node (node (node (node (node (lf 286727) (lf 208915598770236) (lf 286727) (lf 286727)) (node (lf 15369347237) (lf 12080701492) (lf 15369347237) (lf 15369347237)) (lf 139100906021021) (lf 52232641470487)) (node (node (lf 927837191354318982) (lf 3490073) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 102266661453876) (lf 7315234853) (lf 7315234853)) (lf 11806208975238511067168) (lf 14899871904)) (node (node (lf 711652314142883974) (lf 3342661) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170915) (lf 15704342614) (lf 12148170915) (lf 12148170915)) (lf 109964519030918) (lf 13355938164155175485482)) (node (node (lf 2080595991) (lf 3473779) (lf 2080595991) (lf 2080595991)) (lf 12953526455) (lf 100949364644900102929465414) (lf 7449960527))) (node (node (node (lf 172037) (lf 1720444884026638398) (lf 172037) (lf 172037)) (node (lf 11879637129) (lf 15301927012) (lf 11879637129) (lf 11879637129)) (lf 35738356244527) (lf 52233044189259)) (node (node (lf 5570256915) (lf 3309861) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 12214517814) (lf 4228259887) (lf 4228259887)) (lf 5033730115) (lf 15772442819)) (node (node (lf 720660063086346376) (lf 3342673) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11363464596172608782356) (lf 131957099724906) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1663051) (lf 62129722712141)) (node (node (lf 14966841503) (lf 3473789) (lf 14966841503) (lf 14966841503)) (lf 9150449853405433594008) (lf 12396576851988690042896) (lf 1144046262788145326))) (node (node (node (lf 9739988966106397196292) (lf 3293443) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432230536) (lf 12215001142) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 96114251527134608856825886) (lf 122060489179290)) (node (node (lf 29139004497941) (lf 3326257) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 136351925076026) (lf 16040452263) (lf 16040452263)) (lf 55530505150531) (lf 128108474179749)) (node (node (lf 120407194837147) (lf 3162463) (lf 120407194837147) (lf 120407194837147)) (lf 34638307680295) (lf 129207314768067) (lf 132507057873125)) (node (node (lf 1335331) (lf 12080685108) (lf 1335331) (lf 1335331)) (lf 105015911211163) (lf 5704933395) (lf 1085498367919587536))) (node (node (node (lf 918828892453732484) (lf 3326221) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 17046839422) (lf 129204361715875) (lf 129204361715875)) (lf 140200551833759) (lf 69825364451359)) (node (node (lf 7822230218758660702340) (lf 3391803) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686381) (lf 125357748158536) (lf 16174686381) (lf 16174686381)) (lf 125908377215173) (lf 136904835899593)) (node (node (lf 6241394717) (lf 3359083) (lf 6241394717) (lf 6241394717)) (lf 35737953558581) (lf 14027432139) (lf 9298240007368016167116)) (node (node (lf 12013887651) (lf 15301910628) (lf 12013887651) (lf 12013887651)) (lf 35738221977645) (lf 6241820741) (lf 135255098540210)))) (node (node (node (node (lf 1204357) (lf 2072812) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 12483354682) (lf 1368103) (lf 1368103)) (lf 139101174472877) (lf 8120885333)) (node (node (lf 663569) (lf 3277083) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 12080300084) (lf 12684992683) (lf 12684992683)) (lf 106115691421857) (lf 827491)) (node (node (lf 1253401) (lf 3424585) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 17046683734) (lf 12282388627) (lf 12282388627)) (lf 44535120453701) (lf 131407411962059)) (node (node (lf 6375596055) (lf 3375481) (lf 6375596055) (lf 6375596055)) (lf 16711622839) (lf 16040730831) (lf 8523735119))) (node (node (node (lf 1220741) (lf 140203773386943) (lf 1220741) (lf 1220741)) (node (lf 12416589989) (lf 16107233392) (lf 12416589989) (lf 12416589989)) (lf 35738356211743) (lf 52232909905995)) (node (node (lf 12013707411) (lf 3227943) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 131953610063926) (lf 7449468971) (lf 7449468971)) (lf 6644392003) (lf 59930162520101)) (node (node (lf 828750302635262088) (lf 3359063) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103915996995733) (lf 136355548954736) (lf 103915996995733) (lf 103915996995733)) (lf 58829979607107) (lf 59930565189677)) (node (node (lf 35736342732825) (lf 3408255) (lf 35736342732825) (lf 35736342732825)) (lf 32439015923739) (lf 14027448521) (lf 1657386792662171728))) (node (node (node (lf 237585) (lf 3449251) (lf 237585) (lf 237585)) (node (lf 58827831894059) (lf 14227767313) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117051) (lf 68725718605909)) (node (node (lf 86321931657363) (lf 3473717) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446959) (lf 116561118134336) (lf 62126769446959) (lf 62126769446959)) (lf 55531042054213) (lf 1062975421309026468)) (node (node (lf 102815008776339) (lf 3342687) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579666835849238) (lf 1679437) (lf 139104127639781)) (node (node (lf 6644080675) (lf 12483338298) (lf 6644080675) (lf 6644080675)) (lf 855787295844155546) (lf 6107586627) (lf 1085498367650955440))) (node (node (node (lf 253959) (lf 3260687) (lf 253959) (lf 253959)) (node (lf 1053937981860438178) (lf 105563317338136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9371810785588751483038) (lf 14967070927)) (node (node (lf 30238247673875) (lf 3162431) (lf 30238247673875) (lf 30238247673875)) (node (lf 1466419) (lf 138551887888456) (lf 1466419) (lf 1466419)) (lf 8412670170696942895236) (lf 16712081641)) (node (node (lf 10805813403) (lf 3195245) (lf 10805813403) (lf 10805813403)) (lf 66524816023607) (lf 15906513101) (lf 9298226494919463764140)) (node (node (lf 55528357404707) (lf 16107217008) (lf 55528357404707) (lf 55528357404707)) (lf 68723839311901) (lf 14295908548) (lf 139654621749430)))) (node (node (node (node (lf 1335431) (lf 16980476092) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 13422878792) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 7084401006900703232156) (lf 8120885273)) (node (node (lf 1204243) (lf 3178785) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 131953475846196) (lf 15906250925) (lf 15906250925)) (lf 7121298999747529801888) (lf 876643)) (node (node (lf 84626873552489231146975240) (lf 3244363) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1482805) (lf 136354072559706) (lf 1482805) (lf 1482805)) (lf 128106595147973) (lf 1071986469458690250)) (node (node (lf 10805829783) (lf 3473785) (lf 10805829783) (lf 10805829783)) (lf 136902151184565) (lf 14966972615) (lf 132507192090799))) (node (node (node (lf 73735) (lf 140203706269886) (lf 73735) (lf 73735)) (node (lf 15637717129) (lf 16912539772) (lf 15637717129) (lf 15637717129)) (lf 34638576148527) (lf 12765561280206010400794)) (node (node (lf 12013756563) (lf 3244331) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 105565599039546) (lf 11879702699) (lf 11879702699)) (lf 14161584323) (lf 1603336999258325028)) (node (node (lf 32437539397651) (lf 3490135) (lf 32437539397651) (lf 32437539397651)) (node (lf 846777897163571364) (lf 139654620758136) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410416455883) (lf 62129722662989)) (node (node (lf 106113677910169) (lf 3539327) (lf 106113677910169) (lf 106113677910169)) (lf 11584834533905444192282) (lf 132505178579145) (lf 1657386792527724592))) (node (node (node (lf 368645) (lf 3211529) (lf 368645) (lf 368645)) (node (lf 10994736881380318609451) (lf 14630920282) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200686117039) (lf 68725718556749)) (node (node (lf 117108525670547) (lf 3408183) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124835161333661712) (lf 128655746220096) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 112713432342723) (lf 196819964149830)) (node (node (lf 837756402579759250) (lf 3424613) (lf 837756402579759250) (lf 837756402579759250)) (lf 135802505322647) (lf 7315497035) (lf 139104127639725)) (node (node (lf 6644129827) (lf 13422862408) (lf 6644129827) (lf 6644129827)) (lf 35738222026805) (lf 14295916691) (lf 679987))) (node (node (node (lf 647215) (lf 3490067) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 119856968712216) (lf 3288703019) (lf 3288703019)) (lf 35738356260913) (lf 17114587295)) (node (node (lf 47832447000599) (lf 3375425) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 125358553464916) (lf 3557187603) (lf 3557187603)) (lf 4899528771) (lf 1925227)) (node (node (lf 12684894365) (lf 3375473) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 5436465227) (lf 69826572574827)) (node (node (lf 10773348923200854310916) (lf 16912523388) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115557187765) (lf 117112082825364) (lf 16712122600)))) (node (node (node (node (lf 1597603) (lf 210015244632126) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 1106006) (lf 100617059360931) (lf 100617059360931)) (lf 9298010295745849426076) (lf 8120770585)) (node (node (lf 5570207763) (lf 3391779) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 102266795671606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 869299194036617376) (lf 7181459491)) (node (node (lf 101715631349911) (lf 3457359) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538661834773) (lf 131956697071716) (lf 33538661834773) (lf 33538661834773)) (lf 936859236700815496) (lf 1071985919098699946)) (node (node (lf 12819095707) (lf 3375485) (lf 12819095707) (lf 12819095707)) (lf 12953526425) (lf 1712209) (lf 140203773485231))) (node (node (node (lf 1122439) (lf 3195139) (lf 1122439) (lf 1122439)) (node (lf 828759099600830600) (lf 10201735192) (lf 828759099600830600) (lf 828759099600830600)) (lf 69823216705567) (lf 122610245001371)) (node (node (lf 29138736029715) (lf 3178801) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 119859250413626) (lf 11745452199) (lf 11745452199)) (lf 15235375299) (lf 130307497681093)) (node (node (lf 50031738707987) (lf 3440987) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 129207314784459) (lf 68726792429645)) (node (node (lf 10805813401) (lf 1089553) (lf 10805813401) (lf 10805813401)) (lf 103916399648923) (lf 1728595) (lf 132507192074417))) (node (node (node (lf 9887797121271134814212) (lf 3195149) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102815948431523) (lf 16643981329) (lf 102815948431523) (lf 102815948431523)) (lf 140200551866551) (lf 52232909938767)) (node (node (lf 117110136316053) (lf 3178809) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460911) (lf 139650862661696) (lf 12953460911) (lf 12953460911)) (lf 125907840311491) (lf 1612349146315407398)) (node (node (lf 1946378261) (lf 3408231) (lf 1946378261) (lf 1946378261)) (lf 9076626847213796245654) (lf 6241755205) (lf 139104396091597)) (node (node (lf 15235063971) (lf 1089622) (lf 15235063971) (lf 15235063971)) (lf 33539064504349) (lf 5704933445) (lf 2023603))) (node (node (node (lf 1695879) (lf 3227925) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 136349643374616) (lf 3288703013) (lf 3288703013)) (lf 96716463925156082222497824) (lf 14966988961)) (node (node (lf 84023517438318590189256710) (lf 3547567) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840803) (lf 138552693194836) (lf 3959840803) (lf 3959840803)) (lf 5839052867) (lf 13355938164705535475786)) (node (node (lf 2214846491) (lf 3482023) (lf 2214846491) (lf 2214846491)) (lf 106115288719541) (lf 5302214727) (lf 7584210991)) (node (node (lf 99517413499043) (lf 1105937) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665325) (lf 6376054855) (lf 16712007864))))) (node (node (node (node (node (lf 286739) (lf 208915598639164) (lf 286739) (lf 286739)) (node (lf 15369412773) (lf 12214255623) (lf 15369412773) (lf 15369412773)) (lf 106115557138605) (lf 47834326425623)) (node (node (lf 139273) (lf 3162395) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 105565196386356) (lf 7315365933) (lf 7315365933)) (lf 11806208974138999439392) (lf 14899871904)) (node (node (lf 819738705199775878) (lf 3162439) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12148170899) (lf 16107044950) (lf 12148170899) (lf 12148170899)) (lf 113263121064070) (lf 131407546245323)) (node (node (lf 4228112411) (lf 3506547) (lf 4228112411) (lf 4228112411)) (lf 106115288719513) (lf 14027448523) (lf 7449960495))) (node (node (node (lf 303109) (lf 140204310388959) (lf 303109) (lf 303109)) (node (lf 15637815463) (lf 15704342535) (lf 15637815463) (lf 15637815463)) (lf 35738356244511) (lf 52233044189211)) (node (node (lf 82814444134824463330082835) (lf 3326245) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 119858981978166) (lf 7449485359) (lf 7449485359)) (lf 5570601027) (lf 15772442787)) (node (node (lf 828750302635278484) (lf 3375445) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11363446580124630417428) (lf 136355146301546) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 58829979623499) (lf 62129722712109)) (node (node (lf 8191210140627843104918) (lf 3539325) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 114912858317001) (lf 1144045712696787118))) (node (node (node (lf 9740205138888510980100) (lf 3326211) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936280432214152) (lf 12482723857) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 106115691405495) (lf 120410617757850)) (node (node (lf 46732801155093) (lf 3375413) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 138550948364346) (lf 16040583343) (lf 16040583343)) (lf 55531042021443) (lf 1062977070778040516)) (node (node (lf 102814874558611) (lf 3211615) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835947558) (lf 981897982156300482) (lf 139104396091627)) (node (node (lf 2617548835) (lf 12214255621) (lf 2617548835) (lf 2617548835)) (lf 102816351084699) (lf 6107619411) (lf 1085498367919587504))) (node (node (node (lf 253969) (lf 3162383) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 98966247473176) (lf 129205167055019) (lf 129205167055019)) (lf 7084410014100092207262) (lf 69825364418639)) (node (node (lf 7822230220957683957892) (lf 3440955) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 128656283091016) (lf 132504104607917) (lf 132504104607917)) (lf 125908377247941) (lf 16712016101)) (node (node (lf 4093878293) (lf 3391851) (lf 4093878293) (lf 4093878293)) (lf 31339772813337) (lf 13758980293) (lf 9298240007368016167084)) (node (node (lf 15235113123) (lf 15704342533) (lf 15235113123) (lf 15235113123)) (lf 35738221977629) (lf 6241820693) (lf 17114800375)))) (node (node (node (node (lf 1335429) (lf 16980476092) (lf 1335429) (lf 1335429)) (node (lf 3154436131) (lf 12885426183) (lf 3154436131) (lf 3154436131)) (lf 139101174472861) (lf 5839167513)) (node (node (lf 1319057) (lf 3293467) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 119858847760436) (lf 15906218155) (lf 15906218155)) (lf 106115691389089) (lf 7181475939)) (node (node (lf 18143619768341) (lf 3457353) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824099) (lf 125358956118106) (lf 12550824099) (lf 12550824099)) (lf 5436416071) (lf 131407411962027)) (node (node (lf 6375858207) (lf 3408249) (lf 6375858207) (lf 6375858207)) (lf 136901614297241) (lf 13893198023) (lf 8523735087))) (node (node (node (lf 1351813) (lf 140204243271902) (lf 1351813) (lf 1351813)) (node (lf 11879620745) (lf 16643981319) (lf 11879620745) (lf 11879620745)) (lf 69823350956087) (lf 50033349713947)) (node (node (lf 14161191059) (lf 3309863) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (lf 97322144410151951708749891) (lf 55531981545509)) (node (node (lf 1269787) (lf 3408215) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 138554572243056) (lf 99517816152213) (lf 99517816152213)) (lf 12175256455500821782594) (lf 68726792478797)) (node (node (lf 10625473221738958618640) (lf 3441023) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11584834534455804051498) (lf 132505178595529) (lf 1657386792662171696))) (node (node (node (lf 368657) (lf 3482023) (lf 368657) (lf 368657)) (node (lf 58827831861283) (lf 14228267092) (lf 58827831861283) (lf 58827831861283)) (lf 106115691372719) (lf 51133398294557)) (node (node (lf 99516071190675) (lf 3506485) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446957) (lf 12885606464) (lf 62126769446957) (lf 62126769446957)) (lf 55531042086981) (lf 1062977070777794724)) (node (node (lf 120407194820755) (lf 3514795) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579116744491030) (lf 5436448843) (lf 130307900350669)) (node (node (lf 2886000675) (lf 12885426181) (lf 2886000675) (lf 2886000675)) (lf 846779546229620890) (lf 6107586579) (lf 1085497268139327664))) (node (node (node (lf 647175) (lf 3293455) (lf 647175) (lf 647175)) (node (lf 1053944579064430763) (lf 109961363914776) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9371810785588483047582) (lf 17114587355)) (node (node (lf 47830433718291) (lf 3211583) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691421747) (lf 139651399532616) (lf 3691421747) (lf 3691421747)) (lf 8412670172895966150788) (lf 16175145161)) (node (node (lf 10537361557) (lf 3309933) (lf 10537361557) (lf 10537361557)) (lf 66524279136281) (lf 15906480325) (lf 9298240007367613317292)) (node (node (lf 55528894275619) (lf 16643981317) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810925) (lf 117112082825364) (lf 2039929)))) (node (node (node (node (lf 1597575) (lf 2089087) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 14227767303) (lf 11745419427) (lf 11745419427)) (lf 9298023808194401697964) (lf 8120868937)) (node (node (lf 1543675923) (lf 3211553) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 136351522422836) (lf 12684992677) (lf 12684992677)) (lf 869299194305118384) (lf 811075)) (node (node (lf 88520954929301) (lf 3293515) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286643) (lf 138553095848026) (lf 33538930286643) (lf 33538930286643)) (lf 128107132035269) (lf 1071986469458690218)) (node (node (lf 12819112095) (lf 3539321) (lf 12819112095) (lf 12819112095)) (lf 12416622745) (lf 16040714439) (lf 140203907735759))) (node (node (node (lf 188423) (lf 1148553160883421374) (lf 188423) (lf 188423)) (node (lf 12416589961) (lf 17046683655) (lf 12416589961) (lf 12416589961)) (lf 34638576148511) (lf 12765570287405265141786)) (node (node (lf 14161240211) (lf 3260715) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 109963645616186) (lf 11879702695) (lf 11879702695)) (lf 15235326147) (lf 13134568224772871192612)) (node (node (lf 50031738724379) (lf 3211609) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163571348) (lf 139654889193596) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206509478091) (lf 62129722662957)) (node (node (lf 10805829785) (lf 1105925) (lf 10805829785) (lf 10805829785)) (lf 105016045559979) (lf 16174948557) (lf 132507192107217))) (node (node (node (lf 368669) (lf 3227913) (lf 368669) (lf 368669)) (node (lf 96218878664867) (lf 15301640209) (lf 96218878664867) (lf 96218878664867)) (lf 140200686117023) (lf 68725718556701)) (node (node (lf 117110136283283) (lf 3424567) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 131954281152576) (lf 11879702701) (lf 11879702701)) (lf 117111478853827) (lf 196819964149798)) (node (node (lf 981871590655615122) (lf 3457381) (lf 981871590655615122) (lf 981871590655615122)) (lf 7010591510958326464662) (lf 5436448837) (lf 139104396091621)) (node (node (lf 87650737709102135901454371) (lf 14227767301) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738222026797) (lf 14698569923) (lf 203416228479026))) (node (node (node (lf 9961593105864873607174) (lf 3522835) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 125354526933016) (lf 3020251173) (lf 3020251173)) (lf 35738356228145) (lf 140202699612367)) (node (node (lf 30238650327059) (lf 3408193) (lf 30238650327059) (lf 30238650327059)) (node (lf 3959873587) (lf 128657088397396) (lf 3959873587) (lf 3959873587)) (lf 47834058006599) (lf 61030211084331)) (node (node (lf 12684861589) (lf 3408241) (lf 12684861589) (lf 12684861589)) (lf 66524816023577) (lf 5436465223) (lf 62129856929871)) (node (node (lf 11611185315) (lf 17046683653) (lf 11611185315) (lf 11611185315)) (lf 106115557187757) (lf 14295793812) (lf 136905708339384)))) (node (node (node (node (lf 873787397950718084) (lf 210015244501054) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 819750800901554310) (lf 14630469639) (lf 819750800901554310) (lf 819750800901554310)) (lf 9298023808193998979228) (lf 1549304248150851608)) (node (node (lf 1812127763) (lf 3178789) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (lf 869298094524989600) (lf 15772459235)) (node (node (lf 88520954912905) (lf 3178833) (lf 88520954912905) (lf 88520954912905)) (node (lf 29140480991253) (lf 136354743648356) (lf 29140480991253) (lf 29140480991253)) (lf 1044945627757707400) (lf 1941613)) (node (node (lf 14966579355) (lf 3391869) (lf 14966579355) (lf 14966579355)) (lf 16711688377) (lf 62127843434573) (lf 1144046262788374734))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 1044936280432230564) (lf 12080021521) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 69823216672815) (lf 120410684874907)) (node (node (lf 29139004465171) (lf 3211569) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 8338874188302428700867) (lf 125909316706469)) (node (node (lf 10404224882845128286226) (lf 3490139) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 120410416439491) (lf 68726792429613)) (node (node (lf 12953329821) (lf 10200743941) (lf 12953329821) (lf 12953329821)) (lf 103916399583387) (lf 5839167571) (lf 132507191877809))) (node (node (node (lf 1417373) (lf 3244301) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 16644186232) (lf 129204227498147) (lf 129204227498147)) (lf 140200551866543) (lf 69825364451415)) (node (node (lf 117110136348821) (lf 3211577) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686383) (lf 116561655005256) (lf 16174686383) (lf 16174686383)) (lf 125908377182403) (lf 136905372803301)) (node (node (lf 6241361947) (lf 3424615) (lf 6241361947) (lf 6241361947)) (lf 9076653869361651826838) (lf 7315497029) (lf 139104396091565)) (node (node (lf 11476983971) (lf 14630469637) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 5704933397) (lf 1859795))) (node (node (node (lf 1433759) (lf 3277077) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 138548666662936) (lf 4094042157) (lf 4094042157)) (lf 11806208975238779568176) (lf 1818832)) (node (node (lf 100615582834835) (lf 3391811) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959840787) (lf 139652204838996) (lf 3959840787) (lf 3959840787)) (lf 5839118407) (lf 13355938164705535475754)) (node (node (lf 2214846487) (lf 3359091) (lf 2214846487) (lf 2214846487)) (lf 12416639157) (lf 6375989323) (lf 69826572574799)) (node (node (lf 125905692565667) (lf 10200743943) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665309) (lf 6376054807) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p2466004 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x341617b8348969b2d344aa4d038f061b5a680c4cb0d6133fe2e4883a99fb1ca44044cfb81ea33e6211834899ef1c7c409472b8d1e1cac26786b099eb1ca44024cf38fce1f92678c2f70fad33be3478ced8e421ac2675c00b115620f64cd883c96e32dc403b4ce985de0d22673c7050dfe15542974ce58e522d62671c78319513386062832499bf0f542404cdd86e60bc41ea832299b707ac66cc71f177d216e42d805c969f2d3c4c84b6d899a1ac241dc83b16d9335e21083d309353356394880299a7114c24e4cd187d2201a667c0c7064933363588b4f12a9332e125824f0c6618c409b813d0a5a149c5b4482188522082488c99912211066259856709dd105e20c805f082d3326403899d10a626a45ae4c618b6e3182206c40f0819331e2b6856b0d8d33161c2835899833304661c76110193306601880c997f2e6c2a34cbd901a1d843b18cbc8ebf20343af875d197b019465dc40f10212596404899d10a625944bf86fd0c5a1f5a65cc453106532de1ce8cb5838204aa659c9950fe132c626c86ca995f1f3c15d87c4921f18344eb48c992fa243a425c84b119132b627285f69957279c39489e2995310bc40e484b9096329e4c787f0994b1de46444c5587361fe2427c9ef109e328c65287e9138e276c1a186e70de231544f14ca586c61fe2651c3630ff9327e4018c9b97c2267262ac9d30d1a13ec5eb8c970db1255e3bc8bee909f27bc64d89c318aa26fc01380250746327c3f489c705de0c9c466884f12ae1ff45eb86e713c532863c88ba0993f1fe462a83a3137d2fa65f4832a993b10bc40f4931932624c264dc9db18aa326c4df492d935624b264dc39b0ff21ff464c89d70c161bc44e94c9981ba2f0a64bcbc512a132564ab881d109e26c2478c077088621b44b988f0992716743424c918fb2323e1038c8d8dc61b22645c695191313ec36a4c878d3e1f92642c2070dc61a7c3a286c88af715e42bd4c83872230525f9c39117e525164cc894499030c0c1fa8334929b0e44174849490e32534424c077109221c263fc7e90ff131f61ef83b098f71f8438b4c7997ae278a63bc2ef064d31d61c187fa98e7196c40f4c5598aa276a638c15307a131be3ac806498db102c4084c6b8f1a206a634cbe112a1319e62f880698cb1c7c4024bd78052009c5eb4c6389ca1b1a630c7590f9d30f63ae8c3c97eb1fac2298bf498bf2d344654c5d8ef2316e34686d498b31a3436c4c578d1a1de436b4c11888e304262ac0f5138e18544f78c538fd20e343fc4c5185860212627c8f70901313636f87f498970e0c3fc4c49988a23da2bdc57b1035311e1ca87f8988b26844644c438cb63106615881a987f26844a94c3d8ebe0192442c94f11092f963f8877917c930ee5e7881c98731de440e4c379856207a61ac6eb0fe930ce3c186dc986313842f64c2f909a2642443c999110d30b640e8c2b9352214c4c687f0985326444c988f8984f23e4612c84d13221fc2611c6f117d930860d2846e983f207c2c1881c90d301dc0a088691113266c4444c1d8e662efa60dcbe3103d30663bf881a982f214c4d4881e982b0ba424e4c1388020f2a608c30906b5303e4d4885312ea1eba606c7970b621f2a605c2070dd21b22604c3d9100d301e3eb88c7135625fa602c4db0bd9300e3b1806498030e7c3fb4bff931e2ff64d0899e97f72f844634bf996ca231a5fbc84b12b92fd6180837d06b52fce174849e97e317443214bef90a626a440e48d190a22342206c40d00c924a64d0892897db0e643fd4beb8d6a2fa65c088cc97cf0e44103823e97cb20745f1c98d17c326ac4d44bdf978a26325eec7b317b726444c9897897b313e436a4bd78d1a1ad2456c98b11590e261c487f691c7214c4714bd5804e00941934bd387121fe25e8c74d101d2f3e4c989ae9217262c4854bcd8d2a1f5a5e5c4f30da92e4e5c988c897930c043f4838306b922de4468973116d2f1e17883df06452f164d5895a97871f6c2f84bc1899a1ad25dfc68d0d652ef63f387f89777101c0324bb98b821f5a5dbc2ef135226bc429884d118e23d446b83250902043c1a44bb5854209425d9c6cb0d9215bc3ad806497631b2c364856f09d12e8e2cb8ba2975f09a438e4bad8d1e1c8437f4bab8d1e1ca437e4ba98d1e1ca45ac86fd174f26745d2c9ab12c92e8e163808497431f9c4174b9f8ad20a3c0324b9d84c60f425cdc56910192e663f183bd0c852e5e3cb882e972b254c5c9c9a1131d2e4607d80f916a92e3e46c8b8d92fa25825c5c323171307ac3664b87879606943214b8582a6190a5c1c6b11703213c4ab4b7f81ea0d225bec84b11920c925bdc6e70d8d2d9e00581f116cd2de62028b6096ef1c5c38e829b0ad201925bac2c303d12dce10681eb03d12dc6434885d80ba20fe41f885c96df1dcc36b4b6d9072002a5b5c6a50a8a1c6a5b4c00b16cf017441c899910b52d964d588d296c722c44cc891e96c31d543a9806496bf150c33b864096bb10e440e4b5b8e662d661f4880496af140c29f84be96ab08441098b53801601dc41e899b10d12d464348076969f200c5a6c84d13452d2e3eb87f112fe26ac4c64b49896e12cc38a4b47871604aa5a2c1f906712d0e10386ca967b2cf459d4b4186e62a7a59ec20716792cfe550861115492cf61b1833516772ce454f837315052ce61b4836d150d) (ReplayFast.packedGroup 6 0x1f343e587f115be1b8c38f898f1322263457a89a1132626ac3468953135e234c358881f068e0d24261818d01da2d52738cddd1432293c4ad8449089602142d882e9089a2bfc2108e711cea30b26eec95b088e2a8c6ee836f151629c41fa81c117e539d652789d90ee21e0c3e58e5715ed39c61fc81bf093d37d61cf8df49c631d1c4074df78a861c526f7c1bb093d267e2cc858b0f9925ee3e3858d0f9d25564ad844d15fe2be43bc842112f62bec4aa8363185925564ad844d15fe2be43bc8421133e2bd43468e311b22264c4aa89910d661fc40f58ddd1bed267e4ad844d15fe111c5518421133e39c24bdc39f12f637bc56f497b873e37cc57a8e310d1a256c2268aff0ef2108440e89af1362264c4be895512be25ec3588c5d1ce714343d64e7197ca2be2737c0490a4139b61b38b7e92d725f44b54e6b8cb61a02734c0490259267e1b18369133d399e19188cb9326232a732c65f15e5259e4d089669cc705b424c4e618fce20c272fce17131d39760cf83ca9cb7171c5784e598b6e1a1272bc7490e96019272acb61101d394e13083c890cf219c03b4e51851e09b2727c3f1100d393615982b1068d37b606283f10649256e4ad8afb1bda39267248ade9c9705a4192486380ba252c4314e498c222bc2723c7e30795391639188049c870e7c3fe4e018f8e15b43e6499f9c062a2a4adc39f0ffa0e7c7208afd15e237b456f86e70dda2bd457c84fb1c862bfc62e895d12b626844d5899f12ea3802721c4fb0d1a390457e87330fce20c43b88c970daa256c4d589750a221eb2720c3fb102138fe1cf87f89bc7378c3d64e3d9a32326c6b64e3b8ef22be26f6cded073e0e746fc8afa9c7306fc24d4e378d1a2bd271ac7710ef22be4719c2e90dde37a241ec83d001520fe168805d107e22fa63dcc7b0791240e4c589029c570f4c1e44dfd81760c926f6caf11bda29c47168e2a9203266c4804ded9c5a01244ec8ded1bf938c638f873315fa38be1fd880e9c5b1bc43fe4e2b8c2a2bea714c72115ed37b60e0812d1bda1262713c0ab02de039a712c1db0415048e02481229c4713cc2904e2183c2077c1e44e1f809204aa70ec0f514e1386e02485229c33326c4024e179342267c4024ded815237b270ac771106d384e10886990dad38462d986809c1f1e0c40d4e0d84d20f22705c65b1035382618183c89c0f130435a4e0589b21b1a701c207190138063bc87330f5e201416583d3092d37fe35987af0dae07ac165820d047937f657d8af10c2a29c46fdc049196d37e6578861514e137de6408a8a9beb1bb43fb4df38dce1fda6f8c7331bc935466a8895a9bdf1bc43fd4ded87ea0fe40734deb8b8e2bca6f4c5b90f99379e2da87c89bcb1ebc6f1c8051bc32ff44bb4ddf89c61b1a637c3d1079205c45bb47678eb631ba3b2c76500c61d9a69dc0b71a7537761b98369159a111c55149079332241a6edc2f708720ec26eccb5d103a375e2148a9e9bab018402f876888d717444088bf108d3190414d8171173601921afc46b00fe11a21abc35f0fba0d5a6e9c4411ba319a440f4d539aa62d724b0c7d312c220726e7c6db1b9b30ec4af4dcb97260c8a6e4c06100c610526e3c1a508d937163f88bdf0db1370e19c833502ee038a6e0cac107b22b525d8cbb100621b2a6dfc2f71b7b108c1a34dbb8dda2fb26dcc9810fad36de0fd86c898a301046284db58f32117c4184db385be1e643e64db189121fe26d7c46510652ee617882ef15392e0e2668b83177136b63f38b089b57190c32284bb0a912fde27d87d717ee1b52433c99910cd2e0e5c189849b5312cc2a44c978daa325c3584da7805a05dc61e4da5805a00c42fa4da382ee17c26d0c2cf0f69367e17883229b3b11741b04d9b8fce1fd26ccc68d1acd24ae4c9892a9b2f264c4aa496192c226c26cac42f05de33441b28d9290a71ccc4298c5c921b264c4864d939346349c1a448db91fa236a6c8c9af1039335e66b881c9b1f1c4c1e84d8d816a05526c5c385093d362618087e496db1a343998b6c9b0f0c243f24d858ee21c5a6c1c68d0ef22f3e3eb881b179e260a6c0cc5d1a4a207a6bfc84d18b935f66a28c089af710841ac4d7992fa25ea6bbc3070fc935d63708c629ae710a440e4d7189f6316a6b7c34917220d1a435c86b00ed25864be89610da935b639188029ad72e9c37f4d69817617ca6b3c7330d6135960f586b29ac70f7c4034d6186e61fc26afc7e71abb1bb43fa485392b6214c4ce8802969f1fc43998b4e9ab735144034d59978a26726abc9a711a20c8a6aac7791036354e3d689a9935235464d589749a9f0c0c1e54d4d9936201a6a5c8031a93326c40d4d47969e1fc26a2cc251345350e3b986950da92ebe3538bae9a830bbc1914d3f884220c269ec0bb098217ca69dcd1f0fc934e6260851c9a6f1c3c1e84d358ee2206a426c95f109a26bc40d4d338f4a1c52698c71f0d6134be063832697ef2fdc4c04d2d885e3274695c3471a5326bc693c99311ad34964d78d239326257a690c3d5076133c667883471302268446a497f90a625fc3eb4d1f8032006c3544d1d898213cc28e4c4b8fd2312a68dc7710da934663ba881a9a2f17640aa4d158ee220ba689c38d06b934465ca86b29a1f1a3c3594d0d8d521f9247dc9b50902214642888fa9a1725443594d098f061b52683cb4d19e9)) (q (ReplayFast.packedGroup 6 0x11a6408880d08d2190a6d2c5911b5111ae408880d053617446d2846b1d9605dc0328b9b0c8e3b360558a189d9717442f84ec98eea2d72763c89d13693b163bc8b5c9d8713cc62e4ec18b86171441d4ebf8b9e21023a1c74300ba25c275ec69b1d77173447f4eb98f06310275bc74d10193ad62e785cd02762d4a759c91110b53ac6473893d19960eba757c3a10ff93ab63f487f487131fa41c44eab88720d225e7c6950f062f3a754c9ad10353a9e2e984df097d3a9634a8b1a9d471e0c58d4ea1887a10ec5b84a5f8fc20d6a4f8c9f114be3a3c5934e9f8d1e23fa74ec0cb108621fa5e9c7e917a53a6e3f4838f0ff13a6609e8b6894ab21f442f48f394aa005c009801511e53a5e269800b12093a5617888fe9d270e843fc4e918fce20ca741ce83027d3a3e4068811081e2d82441c88310d53a365028e8b91fe26b2744cb9b097e15bc4064e87931e3a1634688fe9d0722245a84e8185ee0d1a73fc25b0e3139f62c585950a4139ee21183d908fd39e61348c6e9cef037c20483369ceb2aac3948aa89ce3067c0ab4e358ece01946ebc4e70d9936e616082c503d1340e1348e570e2d30ee72b8714979b020c2c88a398e3a262c1354a358b2a164425f4a318b2a1422514c6951a0528365148a0c945b10a421c8a9e9453207c5028dd6942b2854512cb2b0e522c8a510ca05155a34645554a1d8ee61bf250cc19f02a928565958a091645284634687290d61283655a8c9d1539282634786b093a3274459287291639281621c881e940301fc3d249fd8d4e0c143f249f58ba61a943f249ed834604124f2c4e10a3927860d1810a93ab0c143f281dd0669274639187331635273653a80f5154d272618385d50fc927161448716937b12cc26d899a9373317c40249b7862600fc0208356935701840aa49a18c0e0d2a4cdc71513161dba4ccc5d10a8a14f427585ec93271b943fd498b8e2a0a3c38e498985de30ea00fc9ed003d261e4ee898a930b27644c4498393a2261a4bec9c9130925ce4fa898292db27c44be494f93f225ca4a5c9e912d924fe4ea894e927727144a54939938224fa49ac9e5127524764e6893891e7278449a4091937a247201ec02b007900ce4dc8032804300844794087805e2f32042c2b50121012e015804a8047021c0114047810e011a011c0350045011e01a8046802f005c0424015802a0212009c0130109007e516801e9317287400f49899432007a4c3ca11003d2616504801e930728d400f497d9462007a4b9ca39003d25b6514801e929f285400f494b940a007a49fca01003d24ee512801e9273283400f49359442007a48ec9fd003d01ee03d801e80f301e400f40438086007a020c041003d00f601e801e806700cc00f48f3936e007a03ec07d003d00fe01f801e80bb23cc02e400b91e6002a462c8f3118922ee47988ba914f23cc4534077929601da422c94b1089245e4a589169137252c44d485992962162447c94b111d21864b98860908f25cc423484392e6210a420c98b1081228e4c588a29107262c441487d931621f242bc98b10ad246e4cd896c9227266c48948b3933622ca450c99b114121ee4cd887a91db266447648b1933222c2454c999115121d64c9887491ff26846dc44af934212ba0ebc9a103ad029e4d080a691fb268449d48e593422392474c9ab1271064647e819090db23f4436489d91fa23a2437c94f10dd21964a788649127253c49f4891929e24d22c2c97d0b091f5e4c487d690ef261c3eb487593061f5a439c9850fad161648e85848ac7246c2b144af91fe12ba0ebc89d03ad0646449819090df22440c840a790e6029a436c877014d219643a80a680ef21bc03b486190da01da02ec86500b9217e42f805c908f218402e400b908e002a422c8450015210e421800a908321040054e278d1e2e0a5dbc367176d325e3468c96972300dc5c84b5580722d5269dc0b51a7520e601388389b8b1a346e24e258ee6322a619c6951865387e1d18e2c98031b9c6004c138746387a2d2c303182503f601b80fc85a7022c16942d581160b520d7c089035d032e01280ca85a3022c16841f3804e07ca0fac02703e9085601c82148a0300ec28044d38052134a268c02909a1011604685a48047008c02240478046011a5e6c28b1c4902460488bcc9c070e447014cb98fd632e2284c0430a11141602185048a0f010c28344ed806213b22ddc0930b75038601680e081cb00b407240e3805a038a073c02d01cd070e04781c2809700f40254bb584ea2ed25d1c0431745041601f8104821300fc0844107807e041a085c03f021513a601884e881d300b407442eb81220baa10fc041043d13be01884ee89d700c427544f1806213c2105c02f041537760168e269b53159c6d444198062106241cc68d0d2e1a6400581f51072266444f4c3b8fa60be40f986b2979b0a241754a4f8d3e1d3c364495f80c6107a4adc5430c81234e4ad844d12be234c22387ec9323169c28e495f873e257c4c0c6ed0ff9257e4ad844d15fe2be43bc8af1073e108440e89af1326257c7168adf0ffa13ec3738c5d15e9255637387fc92a7070434448d7934226045e648d392aa256c2238aa3089a2bfc50c8a4f0892112c0428573084216c46fa8afb1bba39c41ce839114e22a2c17788d31876235c1a480f515e1234e17782e9149a275c50b87711c6a) (ReplayFast.packedGroup 6 0x6b408a485787d2215442b885d118206b41698486a0732c343ed83a320722a02821c32520830f4c408503f8c1e2bfa81ec28f079d40ee1a48b7d96fa235281cc60f0bda2bfa81bc7dd07960f44146841ea06b0f2c14683d092b31fa455982ef0d1a1f6c1b1839f07462b7454083e912b21ac42609035064a232c4d18b5aa06b02ec06385f315fd25664ac88d1064a3c7e05d80c71e3d40ce3d6903197b61fc2817c1930d0140b615481cf04a140ae6a783cf057e3942814c2070d91364e21782ef1b262d62813c349200e10b44335025900a200c1f683eb0ab23e22811cd9711964086359901f8fa60c8a4ccc5d11d963cd44cc86469f6f2034408829b1f6e01942b6867f0d12124c80ec19903853ede0ba81771f6d406e22e83c8a03315442684fa59f4a1ac2809c2070ea21d3c19a833902ee0192807c69305e621d25b3c1ef16cd39ce1f789098e7e2012429c69305e623fa2bdc7330d1a1de480989090daa325c429895d1a4600a42ae8c3f17fa25e45df88051eaa1eb40b5828300ba15ec4928511008924263bc901310361a343998e730b02403c4bc89771b2e2ff435888030946406448485fd0a0140662ae89010bca134280ac38306b1404601d9010a01f1de4809881b0b0239cc01d881d201e063c34687331eaa1eb4433891f202a1ac45c089a51006405e2ac8044a02b16042ab8044a0271de43468733135e26b44d88d971a462ff46bc8bbf0d622f5c62b8803100a3d543d78283038e1574151816b10ba218c45f88a505a22d640f94e738ef21a343999013103626bc4d88d971af239cc358501389f629443bc87332026143c3d6501380761de4346873312f225dc4ba8d9717fa2f845df86b117ae200c402881d0506132c0b5900f20232174805500f8ef21ccc15782a518ae35443d7500d87263202805c5812013063c5a8500786920abc1a55005817a0bd41924bbb9cee2eea801c6e90092147a800cb2b16df1a545b74fff8d861b142b84a398fc228e27fec65b0cfd3fee00a8017007d3fe63318c6a9fef00b401885f69feb16c433f4ff18c3a3fc27f9caeb1fe3184c5844fef8c2a2b827f6c71f10193fae26085ec9fd3198c40d4fe78cbe2c0a7f2c5b70d113f8e0e0838702593f863ab880c9fbf17043194fdd8b6e19fa7edcb170cbe2c2a7ecc2e70f953f5e0e0849897272e4c1924fd5839209dc1294fa39f4626927e9c1cd03e92fbe5f7899c92af255c4ce4fd182be3c6a7e7cbd315493f3648f860b00893f2e39987ac9f932be47e3c60d160d3f1632886531d413f0e4ce88e90c613f063068a169f7f22744d34fbd8d2e21d27ddc13d026e032a7dcc1c10d05333e1b88cce9f6f17dc2f886890d061f6c2c5856b0fea145c2dd4fb58b0e16ea7d9c29b082921c6438866a9f633a2c40e4faf8d061a242c585ba9f5b18645664fab88522f927d4ccef18d234627d3c3a910393e965c088729f4735e43d64fa195ca185c57a4f55811a3d527cfcae70c2e2bda7cec43b1f371e0440e4c038ec2300a7ccc4cd19dd3e5e3068ade93d31844571402f805e27a465e4f9582e61a227c2c5db01263a3a017cf850d3e1d3401780310d99024e01680310bee2762047c08f01261a227c9cb0715d218445964f918d1e25fa7c7c77510393e363068af89f1716b43434f89808a01744924f878b3a1a22782c2f107ba3c127c2cbd1081e33027c1c615160d3e0630d8af89eff1fc47aecf5d13193df65858f7b8c222bb27bcc7b307a60b2c24a4f778ba23c2a7bac3e3100d3dce1f08f718e7620127b7c28510093db639888049ed717b47b4c4b31ecf159c2754edd8fb23b727b2cf350be93d8e12983ae9e6f1a6c42040fd812e03f2788cf37035d07560ea8f109ec3232c1924f5f8ace191a7aecbe11e5d3d6e36486cd0dca13a262fcc5f1ac53d6662f83249eaf13e436d4f5581161eca7a9c9310c113d4639e84d09e9f10a440f4f4d9432191a79ccf390c813d2e3a286c69e931a2c36b4f478bb20c343f24f459162094a7a1c5c716113d06593868f163d3cfe1858f3d8d4e1f9279dc5310c6d3ce60cf86469e6f218444c4f3582de02ac0704f3382de17d2798c77916253cb61788f2c90d30bc419283b1075e030c0c488689e5f1de440d4f2d87ba392a795c56110b9338617883dd19c13ca612487169e4f0f84402827b075d3c9621e843b16a13aae17b8eaa948329040098017002a24ea313c98f131a23945f083b10c4e207a791cc9b103d3c860c2809f02813c7e2f88afe9e3b0bc476848899112050278dc659108e250278cc1691e2f212c1924f15802a25b252aca5501953c4e3c18b269e231be41294f0f89ca1b3a786cecb15f53c2e27285ec9e13137c2f64f078df6094a782c0c906513c0e06181409e032e344394ecd901a20442e88ecd08d13bfe3478a929dfb1de454a4efb8d261a4441e4ef98b86171441e4ef78d3e1b2277ac5bf16193bce56e842315653bc63478d0b92fe342a777c3b11ddb04bc3214eeb985e239a441c3491c9a220c07e4ee98b7a25fa773c77915ad22de0a088b704a53b963478b049dc7170c34d88749dc331241924edf8d4e3b7612f87169db70bc41ee8ed981920c9276bc19909353b5600b80130081155637f85550e093b4e34f87510d993b36207840d173615bc3238ecd0be93b461928ecf817617c2434c2ad10d1))) (q (q (ReplayFast.packedGroup 6 0xa947cd514f9006201c39c83e310b5453635186cca29717642eb897c9d7f173475f5149860640e28a3c16d02ad3a0e31b8631030e057c7415145902220342028c3ca22b44545b051439b2e232c80f86b4a28316e433f4d018e7a3402476c3df07de110c476885aa27f115c4194a45948a0054009801712f944f640e8c1f03060a9c5a8513b8052009c35c5139a1aa0be4420513780ba25c43a051358d5a407a899c7f1172a33ba82cc5d120b22fc2059c0b313d928f651e8015002e004c49c513185de0d941a3512f8fc61f6c1ac835d0342041225cc5230972147a896c0af01c944ae3b98a92a25320cc4f68360a24f0ce40578dc2a24b0b3c5b8446b87a6121a006c00d08d5414e0069052977700345dd4115801a04527fdc00d1ff5300e0068c02a07f003481f4e55801a3952809c00d20253ede0068fb688d300342344ed5801a3b52766c00d1d9938d60068e349a0700346814e79801a39e203dc00d00f530ee0068c3a80f3003403c403f801a00fa4dbc00d136d01f6006807c808300340204043801a010a3b3c00d0ecd31be0068c6e9caf003472b4dc3801a370a61ec00d187932f60068cbc99830034660440d801a10323afc00d0ebd2e7e0068b9e976700345d94065801a01925bbc00d16ed2d860068b6096f300345bc51238d1a25fa890c56f09d5447e308893ea23b197c40d511b8ace151a88cc17102a9445e34a8874a1bf0a2c1354dcb86d20bbc6e587f0a01315e48044511801a13042ce8043007a144486f511588262042616c42f1859444e1cc83369d1f003474750a58cd210cc4114d9d899e131c5b3409383861a12015c00d008200fc17682ef05e225f448e87eb1b3900460f782f3064d003e1c28356801b0044007800d214a024c01550658c16261a049d065012544463088986a21f1fa46ae4c5f98be2f1a87bc7eb21ed44360cd8104a217066c0ab51098cbe3462883c7b70d094416332881ea2070fc4062832aa203199c63550ff8372127287ec783103943ee16587c8a1f3130c34886b4a1ef117441850f588662dc2879c65f103d43c634b8699108143be32085990e29060e0c08183103d43b615c82eaa1d70e1c08250e98b321e8a6a8c38f020931fe6a887b2805731fc01547f7871a1fda873c7e9071a37ca872c80521c72ff447b50e1870e070424a50df8a3a24fa86ec7730f5d397e72f87f0a1b722ac10a50d7855e435a86cc1d1038e0c8a86bc2a308fd435617d90d38b8a23fa868c09716d1433e339882ea19b12040d48682a197100419d50c981ea0d32863c64d100d43161f28323218709f423f50c184ee2da285fc26707a1364645181f493b3160436a49c19a4e3642018c2c708dd00ae0068011001e261c01889c113b20e8c01550bd84ce117c1e84f238c9a197c7918cd09fef0fa423f49d99fee2764008800f001a18344b64ed985de0d9421680fb0691337e1f38ed8805b0d942118cde805700b4015800d025204b40ca810aa177207c60f887093bb39c4419403193ba00c401685f70c1e276285cc6e70fe9202e399880aa16f1bac83350b58dd61ff2859c78910cd06362208349031a207a858c55d100542be04c813e9ee30fbc7b850ad888203c41a450ab8dc61b3a854c5d10be9429e4088972a14b25b483a8092a147195440150a1894a14ba84fc3a1177923ae3ed882e87e7211c47583f2a13b19e4320509b8cea20ca84ccb8d1965425e4bf898ca12b23fc4ae8e24a12711341fd83c8a1231eb428786d4a11f0fd41e4508d8efe199c4114163890a058c23f508b859a39343d7508985ba0b22843c66f1065421610d844f06ad420e0f883e50645420621f8e4d103941fe1338716a0fb10bc1a3507b8bc223fa83cc1c10939344668887f0a0ef19cc5cb50758c1a261a4a4c861129241ce306866aa0e33b04837c89f03e541b63488693107541ae1d187f8a0d31de46f250678af6007a4dcc9b9064941964ee8011001e00341d1860f1271418e37887f4a0c31134419505f8e66007a82ec4cf098e2da282dc97f133941662c88646a0ab1f743fc4d0f83e2343a81fc7510e9e019281cc0dd066d2996030805f0ed912e625c85890a1127e627e84ff16a50456208841300c9011e02383a31501011e02390390fd22acc5868363073e2b7407a82ef022a40fc591868d14ca27e42358b190b8e415c82a8ac8a0af108c823834888d711ac82ac81120a7203420184050ade019208ac60f15fe139408a40478746011c5919039161a2a048228aef09ca40fa828c14b0c8d413e1d190458c262a0278fc60f15012fae43a895993462012460c1bd0d11011e59b903909821fa455982ef0fb60d8c346839f07462b7454083e91e3e0c944668b81008e1ac242bc5b90a41011e59b88c106c61fa45869039073e2b7455983a3150203d417783e90fb62fac78f8325118e2d948038c4511ee07c453189f70e7a215c02381158c262bba023c50b008e0452460c73312b122162588508822b1fa45598363161a40e41cf8add07462a0407a82ef07d20c944638b65069210b480388cf110a1fcc5318a3713ee230408a81a9209e1c7c399873d16622174822857316a1413e4ac8b31209b16e4344504b934641266cb86b0a08f23fc46a4beb966e2b741f4868d09820bbc1b18beb06454116586860f15fe16e426b87cf0a1208dc29048c1818a) (ReplayFast.packedGroup 6 0x4636347918c84170a5c10552d986e2401296bc29906753c5604780171e294b56418922d06c14b4e3ef92d18ade17d28aec08f040e4572967c60d16194b361b687f0a5972cc42178ad6a5931f6c7854f4586da3d143f85161811e4582963d0e323454b1643d8896a587108c7a252c1811e2d8438b52bf811e101420183b900ca14f43224e5d834a397295ecd2523a147763bc91dd18ad4aee2178822a5731c6c38a82c104d54ade04780150026005c48e52b38e2a4acc38c52b588460db46b752b38d4e0afc1355115811e44544064e8f811e3a3a958c39f151a4ac47168a88a5630e7c5de8a9b13022a5427d877925621b54047839f177a2a6c4c08a9512ba30fc3fe87f90dce1f6c548857b15323a3c5498f99151617b440688110ade1032958c39f0d1a25545484981873e2602436c01d0a8209b209ac08f0a7a01940a286428183217441e80c1026a21b2957c1fb1b714ab6188830f1275493e0cd924ea55705cc0e152a98e462a4a953c14b079d4a961308716a5471bbc91752a1952e2a3430881c1151201248bc529f97c243ca94ecc9f21f94a6e1ec90c6a12f1fc43479096a53308440f9529787d60b3c23f508b90b6217c43388a31312422a94ac1c10d0d4a4e458885a9e8b265c428898d16ca263c4728bfd07b20bdc60491a31ee63a041d883af0ac2057c391885b21ae073c7a250af8c6a18c40c490aea5231bbc3e7528f80921472946c45708aa2902945c1a50d094a261d18e68a50f26b45ae4d1b8d1a346a942c43905ee0d3a941c5bb0cfd4a060dc8682a4ff200c64d8c9ca4fb15ec54a527b811e19f40df8e570f9549e610d8cc4a4ef028c09f527584921bfa939cd731936468a938c4cd192d49be21c926d91fe26b44124d499a923352935c095107516562ca8c50a4d3498454d52678cd2207c0c58608a4cb13ec931c783192d49863c18a92a4bf468c92ecc9b1e9d496e266925989f6325a92bca8505ee2a0a92ac36519f1494e82d8802a4a32b0c3998abea49f02c40aa524d8e662a446688ad2a4972a545458b6d1511492604780131ff5491e34686b0a25744ac54a52459e02350a921c21b06b149060bb841ea47f118c91d523d8f3620ba91dc79d106148e616387a2a46f1bc428d4b7d96fa2dfa91ac08f002a005c0098972a467142428f85210ad613ba918c049048d48be0248244a45b0b1476ac08f1da9466e3948733160a1e4458348ed87d223b2687c36b23351cb63968d0e8f43023c0b780648f3f1e7c04187a0a2731f4c89c48ed87e223b26cec0271b3927e601d89f89b270d946c949bd896e26f28b3c68f22cd2f362cc8bcc9a131a546845009811a4022805c03b201545fe3539164a10b0e148425019894a406280dc3092035011e3f3804683ab09ec0ea4ea78d423a9a35ec6bd22fd437e0ed90de8b13147c2c48522a457023c00a8013002e260a886c0b1221931460478c509dab005476a52299346201a913c7e9071e264a912c1eb09821b3a911c37d08a60d62910c4391d01487e00c82011b8548761f48d4186ca350290dc30f0fc9486605e8326897712ec2a352178fd60c2422e8358a42b0064070521390ba4022908c3df1371483e0638367064948365db8c9ca4170374904c3970671481e1ef8804a40b0f7c72f52038802204a900cbcb0a3947fe134871699672e0465951fd8baa042a8fdc21906b134162118d04a3f30e5c06e8e68a3ef120424382a505a547d62268830a3e70e643fc51f189ae17b28f7c2ef069547b61f58804a3d71a4c0e386b2a3d333ac10a51e788a633128f2c86723c71e3c40e82af23a124261f08908a3c330fc3584e6d85de39b28efc01b01c147766928822a3b7353440e51d9988a0caa8ebc281050e121a8eac27f05a5474e219881ea3a31a3436b5015860240528e7c7290d1e33d435983d303d60cd28e6c73710b5472e123824503b2082a8e4c74710192e2638f8b88a38f059424051c587d2470e1778324a38305a478d51bf8ca6194442e49bd89be26f28dec01902a946ee1f691b98cae201a8dbc38f0ff544961669124a36b1cec16787aea34b18c44018525234946ce2eb87e4a3630dac06383e905de2df48cd51af8f0246b621f881c970b17645c251ab84020cea8d4c431234f1e3c40e51a58e3e1c528d1c3d910094686071833aa33f15e42c187aca33b1dd46b9519b885e2dfa8ccc5450c81465e3d28716985b0db46164cf7880233da8cac28108fd464e38f87ab10260f4c23f422986c208a41ad51918e42325a8c7c153079d463639486b2a3171f843ec838506b533363998ccca31319344015187970226945ad5185896e13ba8c1c1530c8d460625b84eaa2ff12dc890517d91fe23545bf517b8b8e3a2c8795179825a04ac054810aa2ef1c7c3e4517581ba17c2442c521110a148a8b9c07722e322bc10a516f86fa0cda8b6c3d9153945ae17487c6a2d3103c5b04e09880238228b3c7210df926863ea89a09ecf2d247b3516584d21c6a8adc339066a05dc8ad516386060cd48b0c3fd07fe01928afc3050d46457619c83350d921b2c0bb856f22b70a6c0324b758d4e1c1c14c8b7518dd456622f82670f3a20dc8abc7d90e2d454e8a986410c86150c0a88a4522ab099c1e482c70e2d454e8a8826722a618f42a183cb034a29128a9c7150c8e16640a88a44a2a30f3c31e871a9f37)) (q (ReplayFast.packedGroup 6 0x1f8c3ef81e90586385400a52ff84d243f45824cbf8baa174c4c387e307920f2c1318269028605b45828015197e38562d88680997f196c7074b738126277458185d50ba6261c2e887e30fb632fc5b9930700ca38541e483cb04c6050c00a87970ce620da70ac9dd1606024c65f87e30ba217542e9898716e64c1c03292e9131e31144c6842108ba11345528acf1c2a07ac1008a8d228a35041f48b0a9c2b2d942ea85d3130e1f8c2de87df1c2a09a4582910b151a0bbc973c69512fd442e3f180df067538561e781e902de08349844b7393ba2c0c0498cbf25d226345b2898f188a17542e989870fc61f7c1e99161151a3854210845d076e11345528acf1a822dcc8984e1587a627745818093197e4ba44ca8b8d131e2ff42ea85d3130e17443f187db0fbe3854202817102ea2c2c1e8880503b61c7c36488310f761a2270ac9870ece019498281ff051a2c140f483d1041a39c434a8e150dad32fe2ea85d3130e17443f187db0fbe01840318e3503d607640ed820126022a341e98dcb154a11741b0910b07a1024e4ee8b0325d226345b2898f17fa17542e989870ba21f8c3ed87df197e4bfc58581fb25ce1c7c40283d3260e4c2c030874f0ada4c0413180930796055c73880810f4620da049c5d50ba6261c3f185d12602098c230844d002a2b3c3398b59151a0cec06e8092a61701943b5826903d20f241e7901b041a1084226816f154a2b3c984c33b22622a32983c05f04ba4c061e483cf08c2055a973c7e30ba217542e9898725d2263c5fe89dd16062c1c65f92ff161607ec3ef86cd09ce17ac9808acf260a2c143918e4516b20f4c973530584d21c5c8bf879b0a8d4c063f187db0b7a11347018a8d26024c0e1fc83f700c94c061e48e2104d233145828aa505de235a97fc9dd23362c0a97ec7df0d9a139c97dc81325f3101497bc40300c9466e408880d080a300a65fcb0713ba2c0c974898d17c2263c4b38bfd0baa174c4c385d116022c3465f8b051a321dd440e919b0492076c12e92f925ee2c2a97ccd6d0e46189438052f79bae101440852ef8a4e2dc26ebc7df00ca300c6eb519b88421f8c1e483d107a605c47228cc1161532fe58685d1160e4ba44c68be10baa174c3f187df228e261c13483c907a24be463749dda5d226345f089951af2263c4b383a70baa174c4c381c50ba22c045288a1b0fc61aac97789dd161a32fc583919b25ee2c148f28771103a10841e892f982e2055c500c08114014bde34787211a321dd437f86650cc61ebc1508b5111662ed28f2c7df175e1c5c5bc829b0ad21dba8cdcb07161a1f8c1e49147884230e265fc9dd161a174458092ef25d226345f08995171a263c5fe85d50fc61f7c8a28b0b197e0f4c1e783c9033a10848a3881f2127196c3414cbf94a2286c4ed8cf5100a201c582871f0e7e1cf4329871710b61dc440e881b031e198c8f249dda3362c2c8a2919b16164bbc2ea85d3130e17443ef8b0713ba1c7c3908b050e2e45fc3cd8cbe93bb4bbc3f1919b161617442ea87db21260f241e8840513b9452605d85f6a1272c1c97787e323362c2c8498acf25d2265c428898d16ca26546bc898f188a30fc8a485d50ba6261c5288a1b13b6108422e846108be2a9400a857310220f4c20284010806120423f8065151a0b3c2a682ef064a0d240b0817f2115466e97792e9131e2ff461f85d50ba6261c2e887e323362c1c399880507a60f3c1e4819d02ae05bc2268acf16b62a3419d81eb0d724bd626085f6a3371f8c97a87970f32466c00a880508c238aa97ac7e30fb61f7c97a8b050e2e1d245d785470b2223aa97accf507a60f3c1e4819d08be433c00a52efa5d2263c4b385d50ba6261c3ed824904c609a4582868f25de2c3497a8b0b0e521bfc3b88831105e11843398014a5eb17542e9898704d22c1412492e9131e259c8a28b07175a17542e9898704d22c1434792e9131a16f44bf92ef161a077c3f187db0ee24bd455282ef25e62a3297ac45d242e20dc1b0838b13d94bce2008810a5e31dcc58352ef8baa174c4c38269160a4ba44c789670f0617542e9898704d22c143478249175a1bfc5838729228a2c2a976c68f19ea1ca46b552e98fe245269748aa506d2452454652e986c617542e989870fc61f6c9748a8d06e62b3c10c92eb888e0d62974c3630baa174c4c387e30fb608641ae912f01ba4b7a8a4c36306da0dbc5678a7307ea4522973c33b1519465627d865f15c50a1e1439194a1870a0c86152e584ba0f228b4c0d10be1023e047916896eb023c5ba515b811e456a8b1c08f22c545160479144a2bf023c8af400d811e0032829c08f20a52eee0478bba822b023c08a4ffb811e3fea601c08f180500be047802ea07f023c81f4e55811e39527c2c08f1f09404e04790129f6f023c7db4469811e11a2766c08f1d9938d60478e349a07023c6814e79811e39e261dc08f1875005604780148027023c0094017811e005a3b3c08f0ecd31be0478c6e9caf023c72b4da7811e369a61ec08f187932f60478cbc9983023c660440d811e10323afc08f0ebd2e7e0478b9e9767023c5d9404b811e012a5d1c08f17450196047806496ef023c5bb4b61811e2d825bcc08f16f14b8e2e185c516a94b8630b861b15c229cc02481c1073a45e296fc7e30ba6175419c81f9007d4b76178837316954b6e42f813110d5) (ReplayFast.packedGroup 6 0x4525fac09316121f6c3fa86ed01262c241d18fb69777024c584839f16e71f6c3fc49dd84021b32049cbf51fd2265c428898d17c2263c5fe89dd161a2dcc5858093157617542e989870ba22c045288a1b13b64c04567909b177610e48944bbb8baa174c4c389db143629442e88b0101262aec5b98b0b13ba2c347f4898f17fa26345f0899710a24c04567909b03b208345b28cc1160e1f8c40f91bf1d02196c5468aa506fa0cd47ee8bbaa6030f642148c092346120423f86510ca60a1c42e913ca1373fa44c68b6517c2263c4ee8b0d01262aec3f187db0b7a426c9808aa505ee10e41a386d111fd4c067f4898d17c2330458389dd161a2dcc58585d11602024c55d85d50ba6261c3f187db198a10842278451103e005432d85b1237e2a341be9295225d46fe4c78bfd07be0bc43138d62a1372c3440e8b5d084233145524fe997ea1fc2775c9af135a259c43a83ab0dfd2fd69808aa51dd62b3c7f4844f0baa174c4c38451002a33045838bf5151a0dd453985b112a52fd69808aa51dd62b3c7f4844f0baa174c4c38451002a0d8c6608b070fc62fd48979039091a2eec2d586889fd34c0455283630baa174c4c387e30fb647ea660c9dd161a2dcc5858093157617445808a511436276c7e287f11dd633045674fc5931e26345fe8be11f3a426c7e2877f1fd13f1621e8f731f8a219c8a7509b931a2f847ce898f17fa3dcc40f8c1f0cca219c5a891bf229d33064ee8b0d16e62c2c2e88b0101262aec2ea85d3130e294450d89db0fc61f6c3ef836326022a945fa83590842114422780150ae6426c54683df05e24c141d78249198207a2982c8e5113a26b44d38f9d103e3dcc40386650ca2194c5b84cc183f6330284dc7e30baa44bc4ee8b0d16e62c2c2e9898701ba0ce41008cc18af62c0a5fad301154a17542e98219130d27762ea85d3130e1f8c3ed8cc113ba268c61787f106c64c04552845323f527766608bf521362c1c9808aa508a62772980c3630baa174c4c387e306d20dbc5468a7301ba2d1284dccc10baa174c646898697eb33042ea85d3130e2fd45838c8d8fb632343cc8797002a410622b909a97eb33040498abb0baa174c4c385bd17ea11542298457154a005417b8c8d0f3639c25faccc101262aec2ea85d3130e16f44ee8aa505ee2d2c3ed8c8d1066166433a80150f3a1a5458249dd99822dcc5858093157617542e989870fc61f6c4ee8805240e0f4c5468bf506fa20cc81c89ec93bb1c8c58287db191a20cc91f859913b93d162118f4499832b3c5b98b0b01262aec1ec8cc10e3e20144d18c2f0fe23bae2ea85d3130e0dcc54681f9208133065b98b0b01262aec2ea85d3130e2b3c6608b050fb616f47758b07260220cc41782c70f2e3bc400a53018ce619d400a87991062118c552836d05ee3852775cacf07b21f8c3ed87df1c8a268c46593010ce619d400a930510623bac6dc5305802a314415f8eeb03d14c06419882f058e3bc400a910b8b1a19fa778c1970d05330652889db0fb633043ce87910f3600545838675106610842328f45154933063ef88eb0e2e19cc33a8cbf84ca0052646c7db11d620c40d2867308aa00525b9cb73159e31b45b98acf1de24c145838cc11606024c55d85d50ba6261c3f187db0b7a1f7c54682f1191a0da45528219198a07a42298249161a32fc7c28b04997f1a3c3ba887312d62eb2646c0931576330458185bd22162a325b9cef101262aec2ea85d3130e1f8c3ef8cbf161a4c0454682f106e60f545b98c8d260f09240f4530181262aec65f8b0d1de24c1458390411f5543a63bc8d72997f3bc46608b0301262aec9808a8d197e41063f190e8997f174c2ea80931576330458193051de24c0454689870fc61f6c3ef87f1131e26344728b652082083455d9115197e3a04894c2191549410655d90410baa174c4c387df0fc607a412487db22520ebc17b8aa506fe0ce406e912ea25310842118aa506b20e048944ef181262aec0f59307151a3bc4567837310963372778c09315764c1c54682f103d6330458185bd101a3e1438f8ef116094c1e2ea85d303f2261a982c80d0eba4c14546811510214c166608b030ebe2b3c0498abb26030dcc2de910aa5d3239c1d7510b85e23a1e74387f0a1d30d8c1bb833901ba29ca775c1eb03f233745464cc18baa174c4c381fb198139c65828e158d2a2d2a660c81101262aec2088a8d0b7a33042078acf101a1d346ebcb050d2a4b7265fcabb084210a45868831106636e48744c8d88521fc477583ae96e70dcc10684290fe208644c68aa516ca44c2208cb730822104c6eb4b73a216300c40949dd8cea0052049c5d11602294450d89db0fbe4ba44c7898d17fa31145f089dd1606024c5b98b0d197e0f4c6468421076e207460f881f228a1dc43328b0b100a201c38f85610ca61c5c58287310f162dc2646d2e9131e31144c68be113ba2c0c0498b73197e0f4c5fe85d50ba6261c3f187df1c2a10140b88b0b07a220140ed871f191938564ee8b03012617442ea85d3130e1f8c70a83d102ae39c497fc1930d0538563ef92fe997f2c342ea85d3130e17443f187df197e38541e492ff83b6097471a4e1588424bfc1e7819d02ad32fe58685d50ba6261c3f18cbf0842207c32d914516164bfc1e7819d02da4c040f58201151a385400a845908922a9490e8acea603)))) (q (q (q (ReplayFast.packedGroup 6 0x1f7c40983b90c8d50268bf865b0842504c37793b7280a207c4d78d970c1a4e9aa02cb2316562b745988ab306da44ca7a6c01d003250143ef86bb09de10640308f4d0c8150169ce94090dd25012a0bc61b14d5503616382bf0e2d50169ce9409003a13042778419280e0184a028019002a055416386450e2a50343789416a8330f647225417901a07ac21094119d4a504ca08865b0d6a25445f0881f282b4b3c57f541398d22cd2a08caf516062c8c3068c68a81f25445c08be1132a207c3f88b34a81b00640aa940b8cde1912a04c01d09da13a435186c500c2159ca02d405280f06940ce8644a80b006400a8c5102aa0afc32387e303d1500e2328463002950069f385f0a7ff0c2c9f680df03fa01929f3c16f02a94e769f3939d0102006482c815502de3b2a9fec2f118f94fee5468a931c4a2a229f3d3e70b0e164433f53f99f8e2cb29fbc129025605cc07353f58d2a1b5a9f9caf90b7e2c1a9f8c69515ed4fbe55d861314d54f9e9ce866d27cd4fb698693eb86fa0cd29f4cabb0b7e2ae29f3c081003a0064322815500c205b427493e58a2e1a029f1c6770c894f8675293df9b2e348c35a93dd96362c0c57293db89f634229cec66d27394f661c99038a73b4e742e893d7a7961902634cb27163e2ccc87e8c6914214e76336939d27b2007437093d709d14f66336801d09de4f5e2b5867ea74719dc3cb93a2a7ab0e647f453d387320cd2931c9d116622c9458e8b07277e498a9d5d3ab16194f465988bf516494f3e57693cd96164f263098a7ea77f13ec57453aba08a2bba752c68d1d494e769ce830f01024efc35186c52756416427383c50772052c0f4806504324e2c171829ca75719b49d2939d003a13a49d5856722fe1e7a9dfd3bf20b24f2431e93cb8b0e19fa9e4d3bf0ba24f1e3368640a78b207c9e1cc690d614efe33693bea78308640f453bfa73a106400e917f0f3e4e8a9dec7ed0fc94eee19a833b072e038a9dccb2f166e2ca47d48b20a76f2bd457f8af71f522be29d3cb03160e33bc582539da74e1b9c33b93a70fce4e742e893b58c82164c417539d803a19dc27784190ad64e749d153a7861e4e9c35186c5276a416427383c50772052c0f48065044e0a729dad3a70cee1ba400e84e90ace15ac320939d11d54ece17784fb24894ec65468a97275f184454453ad959a186c53653ab803a13a42b3856b275314142cd53a78cee1bcc9d2c5170cfd4e7e9cf8a96a74719042e884ef09da15ac28a859aa7432cbc56d8b2916420dcc899539f95062a545498a91167244ca9ced33b0cfd4e6e1b1836906ba29129ccc7af0f5a201440185a302d64e5e13f8f1aa72b156478d5393829605dc1e7539196aa0d1a833d06712694e3e032853d18754a9e8b092a6a71b06840cd83d0a7170b0c2375389833602c4085538780c2018c20e5099a13247428ccc5d723314e1621a843716a14e0e103839106794e064b3895ca6ff0c141878a9b07be2b229bec7870dad4cf600a933ca6f715ac34452458d2a49129bcc2dd089e1272865c30321954dde2e890591b52191a9bac6e30f894c56032930d26294dce3068aa4a6e30dcc6a28b5aa6df01fc04087a2a6db16e4343536b94d21854552536985fe25fa9b3c7e106713a6609b8e98a6cb1c7c38b8e74a6c7119433a8836a6c301041b0535f87be481c9aecfbf07614d6e1858078a6b31e64418535787be39129aac04b04794d4e46191f6a6a3118c2328016a69f151438a534d818e26e29a5c3e909014cfe99d933ea693111c1e553478b761a229a2c40d10294d0e15c87caa6831494318533f834a1664163933d8026005c4a7533b8b3206941638014a6731144628830106fa113c924835ca66f228c42f53358ece1f22999c54525714cc60ba81c2a65f005c0098015130d4cb6122824305220baa995c30106fe490a994c06509ce17b2993c5bb0d014c965728aed19ea2b9a991c20106714c862318358a63f117441b41358ce204d298ec79505be1f2298dc39d0382049a98cc307060a253a98bc7190e2a079c13550b38f1642ca98ac0d9066d4c4e3068b02a623193431a530f8eca0a72986c409080e0192985c56f00c94c2606d8064a6034c0432153058ba22fc4980c641029614f4032509b885e1b4434b909a9e570fa447c89a3135e3fdc2408b5919a20a0489e81651e5543361f488f92199394e2018e528fef1bc43fb52e986fe0c048ad51bfa37e29b41b68a68a37f0ddc1b78a9ea03b1a2480e867ea25344bc868c2190081426e1f4836505de20744d789ad136a232c6938bfd10a20d1c1a48cd116b2431419290d902d21584868426f851a09ba7e7c1b708ca04040d34c3983f61b2a5ddc09316122eec21484391f9e2b3a5fac783109a28a25ddd09b103e196c5dd8bf518722c1a5fac09316121f6c3fa87c10cfd2eee2e88b0121361f7c2de8bf516162eec56783d901262c243ed9129103a1dc460f91bf160e1fd436f90fd16062c14346871710ea092497451bf8ee2294450d89db0eea4c145828f29075d44a604991bf1611426e2de85d117762b3c5fa8b0b135a426c1ec8093161217542e98987038a44a48dfc2f705e22a946258a8ca2532c043298651135a23945fe89af14a2286c4ed83b110ea3c9c09e885f0d2e210284dcbfd18112fd65fa809316e62c227f4c1f906693306408880d0eba) (ReplayFast.packedGroup 6 0x51fc6868c1728da1154a3f86bb292202d44158641279636a2a4ad30d067552462eb85d9288e2614373932f0c1a3c5205ac66f01690d464068350a30f2b1454b82f107610d46a3f918708da305ca2182b9057e3434362835109be139c03d85f128fb035c06a841724c30a740324351a8fe461c23680831b52305ca21835f1a1a1b1421094910fd20d44323812f27ce51d4a249261292a51f2a50d40b1599524668686e72921527e57e949d9616526e3058aeca9332b9c3058b04a92f2bbc3058b0ca9271c8c5825491a922196c8c38d0d0842524ca24947d103e26bc61787f1292b1ba49d8940b06e62b32a49d187182e343435d947f08da510c6c4835ea92351fc8c3846d010636a460b94430c81523e59a8b2715d62c24a46d0fd09f6522e6928d08a7a72cac3918b30a30f343435d8c17230e174433793d30fd602d28c3c66f230d52265788adf290f184c53854859576520e30a8a6aa9032b3c5658e2515ad51fe0408da9280d4986a24947d0fe2263c4c68c2f11ca2f8440e93df24c234844e58a0b148e3cac5634d2185e23482a3ecafb158a2c9c5848a9705e216fca3dc695289f3a2c87e5449a8222bfa9efd0fd15a9461e60b918727a6175c2ec944300f2119a9e9c6430c8206746d493c58106119a8c3cd0d0d76305c23287eb016a175c2ec94790c8a055403086e909d102d63f286430c8202d4a3c4d0d982e10849e985d1285a513c9bb81530772204ca3c86411a1a1124226865b09824f12686d3d30ba2513c60b937702a651e4320865b0772204c1e1814b078a50b421084c128f6343423782b900f6135c26d8065053a4f7c1019186a8271e0c41253df83d6196c9ef94129a1b1744320845f289220ac00b8d0ca8f7196c21084c108b211749e2c66d267a005c9e254799b5212cc03e5477961a2bbc3088b34a8eb0c0419c5473935e51c66cb8d230d624f72a35c5d128d5499658f8b2716662bac584872924c934a65948ab115322c2c53f87831cda34a4412546f95660da454d53c5a46a24d44a5868f0e524f12a36d40926ed51ae3229469a7ce17c2a33c0b1020951963c18b28a8bb2b94581861314ed515e5608abf158a44cc5615455872e0cdaa27d3d326ee0674a04d3e71d954f4e40693d328121064a038c17289e5154a2b945d28c2518e3368016a8c31bc4276545f8026007a6c3c7e91b0d517620c8b850c82175ca2dc97320ce253aa2bcc1728124f4c3769455a89e1064a0384c128ae515432d866d267a005c009894b126a3ea400f5457a8ae19b400b94598dde13b2a2bc41928ab2e1432085d7288e2614a29c96d28a31834997544f8832501ca248017002613b44c2932f0c1a1bc478a53d3a812106460b8421058e112422f82b908b2510c323864107720f0c40993d2a8672d04557836515b12d0659c8b40a7c3349c61787f119d22aba9e9d40109824f4c37786f119db196c67653d38cb61f2c676941d230e207c9e989af03d64f82a0ecb2b166250cc5868aef12a22f147124ceda76e5074676881f135e365c9d3860d1e815136a05944b959a0db4551540b8c1a185c5705409982e502420c9407281611c4236944b1356511c9e3544ba802106432387db0fc6175c2ec803f008250fc1ae540b883251244d5940aa89319dc32094478bae176403e49ab802e004c4d584eea8132034a044ceda822207c4d78d97274e183458f8b2719da2cb2a08cb0d0c1a2cd2a04c07f0832305ca2186472812190433794470de201fca04851905720b0ca008421098250fca0881eb04794f9e05593e6a88f1064a2186410cde01fc1af84190c8e502428c94010d1205b40e18155249e02ac1c58128a88b1ac47d28b8127d226948d154438bae176403d54418ff250fe2478688a87b2c845948ced165d50ee4e88804969b2d348d154398af62cb2a1bcafd286b18345855433942a2cdaa04c4ed09e2006c4d554018a2e15ac27853c38ad61f2a9ced31315e93d3603080630835145628a84b109d9305e9ce8f4d285a0054a0093c32812305a9e1c6a30d8a509a60bd401273a3d34a16801508be4ddc1dc88130ba236a4320865b061e112421084c1182e4f548c3cea50dda461c5908b3716522cbc40f87212785461e4e89187103e26bc4d68d9717fa1ac4402943195a60fa4548518796462a6c5988add230e285260bd4011e9a4ddc1dc88130ba24e746d486410cb6052ca16801508b2117c22482b9057e10842609413182e45d4a1886f309c201940fb829ca8631bbc26094130cb650a440f89af167e30bc59c87f0982f305ca188b36982f46fca10940f131a305c50a543198365082a00d39d1e9a50b4a008014a85f2bac584861314f950b60d2819d17e150ae0e09178a7bf3a94a14881f27be26baa14caef0c222c32a0dc9d128362c82a00d40128131a9ca06540180fe3d342e8801928024dda7a6d39d003a3d34a0486a30d8a507ca13801502a206943228da90a7a09a427487170dc21e92a13c30f0586509613181e8a83f117c2308014a8133d349ce801d098213bc20c84ed00c215ac28c867f0de25022a0dcb290e422cbaa04c1a5002a116422f844904c6314432d917f061e006421094092406039ca0d81e903d608cc377810b02524edca0e941f2842508e584860f14f950868df87f0a83f3a944c7898d187e2f8435a8ea310455076a028b34a837)) (q (ReplayFast.packedGroup 6 0x13b4a94d5210be1549e3388bf09dbf05140a78edf00c9549633893a4aa47019413580d500f5548632095150c8d3b7e76f8078aa3f4f9c19d52579772495aa84d50928b31744a2c551d86b60d6401f821d2491546e322902f02a9546621c8aa2aa2f4ddc7659515833e4f9aa84c6ef2a11544e0e0904caa135424a8784ecaa2329cc3088a6eaa1f19b46d486712812191a7fdc0131ff63b541b04b39967250cc541550d88722abaa85cac708722ac2a84c64129f21062a83c6450d02064ca355505957e10a456955039ed21902a80cac708522b6aa7fcac108522b52a7ec2e10f9553ee0098154a9f3190468680811b5153de2118ad2a9eb2ba4583861314f553c63bc94f0a9e72ba45838c8b164953c63c18b24a9df0e5419b54ed8cda166aa75cea5134626946cb896b0d622c6c50e8b1ca9d31b7c37584ea9c9350fc72453df931a2f849ef54e78c1a2c7aa72caa906d22a42a71c2610e35359e5918b311ace2cdaa70c6e30dde13aa772cee51605537e5858a99156239b453f4f5f86063d7aa6ec3c50c91536e0d09248a9b32aac3918aaca6874cfc9a154d7958a358c54b54d5832e1a1aa69c7e513fa0c1c03c54d18fd63622a67caf721fa2bfaa66ca951ada2a4aa65c33b066a0e0407154c995f6531e58494c58c162baaa61cab929832adc3058abaa97f182c5854bcd81022f32a5cc37f28e951fe55d80f514d54fee9fd8a94a8c72ca45768b0b1c4a2cba9f6c30127d9514e0f4807aa87f186c3068a72a847508c57d542d870251d29a1cd631f7e0eba99fc3df07b22a1a8c2cabf18122b4a85bd30d066d305e1639342979b020c238493985ee3e923decaf70c1a2c121afc687091e1fe205acc17016a0d7c49c86bb0d8a50345e684df0ba250b427284e7216e1ef4a58807d127e51f436f85bb0f4a1c5c13080651f2a17c23ded0b7281a2e149828bf100fa09841dc8717053a1ef43d250b78ba242dc416882b0e2e0f043f250b78ba24c145f8826107861c5c4148c86979b02d449c86bb281a0d7c60b8bcd034a52c485b86e509b241d285bcbcd034a0d7c05a89390d765034a589185182e4f2ca1f8599002e24fca31947c979b02d449c86bb281a1b141af8c1723322e145e68e7f216d461649c86bb06be02d48c2882d105650fc38b86390782321a8c2c35f08c202d449c86bb281a1b1460b9199170a2f3485bc98500fa14f47ad94529ebf458419d493986be51fc2e889391026100c20283b91ebe019249cd4bf28fe50b41af94b9230a52c405a8c1708424cfc28c84d7126a253c4b98987216e253c01f807d0cb6174478a881f135e30bc3f8861506c624e48ba812b148207041b9922aa67f50b4a58865b0ba210847b4943f0c8e1dc42cc933f078a005c38d893f0d1620944d78d2319124cbaa5fc66f29714616a3f85d106be02d460b82c708924614a1f8f690a2e45a42f880d5203952f658694bb8c2a2a02a5cd47f285a17441af80b5182e46645c28bf10c8201ec49a807d07723da440992352972253c2bd9141003d52e605a835f17e20f0c98282610ba21904a5c87d90e1a20baa5cc5d10e2e20a43f2547f86be02d460b8419280e460c5e69185287e20b42cc801709da01f483a86eb0f4950fe38a87190fbe0f143235185858e2d2403d4bcd8c8219143ef83c50e350d7e1af943f09be305c272942d016a1aeca068d0d179a004c49f918508da11c45e9947d802652da8c2d185287d518e36f87a4a87f02d41af86bb281a305ca1f81a5179a005c65a86e5034a004c00b9074a87f02d41af86bb281a305c8cc8cb50dca39fc83a92618bb2256c0094e7f833a01e42ec8642996b4f2c73f84e8935705b4340435f86be305c05a89ab285a174465a801328d2416265ac35f182e02d44d5942d24c211c423685d128c6146428b84d700fa00fc997943f17a63c5430a8cb51271518e7b4864702aa018402f91812571498660b80b513564616a168f678cde34362e894690c850d7e60b80b5135650b42e884c1058e50346868b491ece1a2c3ec87e10a7a01ec28c851722d217c49f38bf10cb619bc37885d10be202a406b80bb058610848c28813268a0f4c1af835d06c649845628b3515b22a5c7a782f128733d844d75261986e2e4e5648a9b0fe20bc45c9518581ae0ae416182c7084246141af87cb287e08f40f59261281f2c7c59a943916654986a0789af103e4982a07cd97185e1ad43f892b395520dbc53b5261964651bca0786b4a30b02a415c82bf0586113c1ae823328f926ae20c94071a1a26aca238641179a16648c28063256526ae20c89ab002e191c27787df1cff018c95c4d0d858e39fc95940b5982e343436280b524c251fca3184df09ca4ddc0a9893f0dce52de03e896d0c224cbaa31cd0d0dce518aa5acd2521f9518e60b8d0d0d8a02d4930947f296a52c4a319074a96b2e14a5985d720e952ce5c294790c81498604182bf0572510c6d491830c8e01ec1dc814b09ba4982a58c0130b22460e2ec9182a23f447c4c3507592da41d44c240b5a8fe51b405a5357958a2c9c5998b2d26ae2a5aa57cb3528de1fc205acd0d0dce02d2a49d3f30b7e524aa56ce4515f152ae178935ea9534cbca53c60d130952964c3911f12d902d605a8d0d08421ba4a4794a3a81639227cbc6111f2d5246a4b8afea797159c25984e886a31de456140b586a2) (ReplayFast.packedGroup 6 0x55f432d86450b36493ca86557d98820dccab9cacf2aa71834566550da9a61904323865b29f6310410d836306ad534e2ec909ca72f1c8c7228d6d0eea1ebc3d6816b0ab24e5aa5bc0b1007d4aa69548a949de73bcc564548f958a523c2148ad8a73307840408da90e1a4e642e88f38a1a3068c868547d885e2ad2a0ccac9166e2b749e991a2a813506456c5399810236a437484e90ad607929bfcac52a1a523a868c19b0c893bd677a8afe998b554c40d4cb59a322b0a0f0c70d0dc607824dbc67d0935101ea3e893e874b19c45f88edf03260c4e3dd868483cb19c4817864483c33d9c86884070e1a1b1435d80b52af232d427385d103c23314a048bf10fda1f949cc85d10fda1f9432d90ef03ca0c4ca9680150ee20aecac28065037e55f424a80bb01b60d8ca1782ed1882534c9bf8b3683cb27f449f807b296d078666285d1278e1fb43f289b727321744189957303ca0784a9682bb053a0e94ac4c0652b0f036c2f84cc58ba23312877c54321dd561612d82d90539560e1829074ab0332fca2950d19ece1c3436286bb016a55e465a90d10ba2139c9e38cc52a8a56041858219197e07a2ac0c03f0082003aabfca9b06e62b72868cf672af21c3435d80b5196a174427393c7198a16ec868557daac218f40bc806504b60b5c14e557ba4564adc7a7933ca1a317c434492ab0242034408b90d106ad55a6180837f06694a86149841c880f55a42038f670e1a1aecabc8cb509ce4a82a69cc411e2e2a6a950d30d0ba233143f687e525424e6605685f0a543534c5f8865b0ba24f1c2ed83d30c420c4ca968771254227bc52e8ac515d62ccc59a8b2d155e206c21c8cc9135a26c45fe88e51af23dcc9cc91870ac23f42950d25707a617c405d817701c20e7459f92a12adf0da478b4f959e5a3c6a65ad3cb09d232d438a871b2ac2018400c8f9501021e92a69c1711b1926de3ee8305060e534c4db5569882e3d342038f670e1a1aecabc84e90ba255a43ee8305060e534c03e89b6aad317449de49b780f655ca203d56f1ece1c3436286bb016a55e4203938709d217449e38cc52a8a55a43ee830b136d55161c280130436421416e80ff26a933169e386712a8a190a203d30d080e0c04a5c85672a421c6c95c87db03be3312abcc6e90e194f1e2a193c6aad3514c65f828d2ad1514e38b922d28a61e92875c7e30fb65474875909caadf105c7a6870d0d8a55bc27485d1297254840bb80dd0a8616ec80e556f882e1b1435d80b50a2e4e9434486710cda05d420d901d051a50b41c08717022e48b41ab556d8c86191c33b8da8a7cb0ebc0c38140874b012c1d2823ca13b1f8c3ed83611daa55b402042818f660a043d64f679ece19e484e85d10bb24f9428b8681036e508ea118df9a87e37e2a84c3b307620aac12953e589d24f2c030856b2a1142767b386790c8642742b3870d2ade064c04093e509ca4c9a9f2d3e5279555be33c8081016a20cc3ed909d0c86159c6d487911dbd3d9e7b3956eaa57004c0a4952b00c955de1f48ab4aaeb1e4441a55739e2a005495b92352456291400f802101223d12ab8cbd5138526de6c4830d070a26da731c1711cc555be05a866f2ade1f6c419556f8cde19049d293caaadb1f8c3ed821d06c155ae3f18db9288555a603d826aaa6b36a4a9a86771069557e99b81f2aa37546c551555986fe5472aaac2f7155d554617b88fe815302a401f551b88462b32386c80d0e19539e5548aab1f522ab2386d4e70e1a1f7c2e885d909de500420c806100c61c5438d92b91f2a5426338951a9f2b055465f85990c891c3638686712a06190c28b902e8e1b5424a739559016a1304aaf865b0cda1bcca0790670a32145c7ca87d90fc21a9c03d955109c217c48b4952101ae0354386871300ca0b5c164821b2aaa1fc4ab3d55d2acb2a34ab1c61514cd554632d84c109de106403086472a42493ca3395550fe250541b18129287e54de57a9523aa6e2bf27cad0670982558420c90672ac214f4a0785f12a461dc416282bb2aa21fc41b1823d1f2a01940fb807b015202b41ab93bcaa47558429e952d0e2e096ca9155618e2a0b0438d555f8c82343420c555d86d20dd4534555b957e2d7455455598cde540c32086430a2e106434081931a19555e4d68a04aaab263c4c69551187e2f846b395538ef22ab45028ac2aaa3263c4c68c3f17c2206c6b3554f83ee08f2833c01320cd359e591868d1acd419e91a801520ce4cf2aa6c25b00f6085c0f4554b955a2a541b483249b33004c6cc5549aa5a01ea6ccd235002a24d46cc801eaa8f07dc0f4554580fe1e9476f552b8f3a096c38b535b861a4d6aa73d5090982506ca9585d10bb213bca00841900c23a94a8d865b0cde539a7fdcffb28cf086c1ac83610716519aaa1c8372a6a1902a95c0b529f254aaaa0c203066954fe554857b155954f62bd8ad6aa770b7424b5539a8664e7aa95d52b09de500420c80610c82191c79c8a19249e34ec33694fb0fda421410d901d07160d5aa73d3b7282253c440d89af1b2e4e9c35894e6aa6f15ec57c552baa561064a87c66f0c8153e6a8794f8aa6b164c6d455338cda0052a95d4f926ee17c433c93e6aa4b2ad42178a9caa135424a9587df0ba213bc276841900c61c5438d92b90f26549465f553183724132a97c3df076554b63538cbf0e2d54aea7086ef0ace))) (q (q (ReplayFast.packedGroup 6 0x1fac12e81f720ca0f2410683d308060fdca0d939f2b3e4e84a75943a9da31b8c7685001960a18445734ed1801e145435d9559061e1f943628331016a3b44800881308064f443368671043a1fb2800c6bb061e1f94362900127a2369479c95bf0cda4682adfc2190fd94f4632086430ace052c0325001861e097483283c9041a08641e983f72b3e2ce4adf87f127a226544c68b8d17c23cbc80055bf96721fc44c78995131a30bc5fe8b8d17c256fca78881d27ea5716555842f15a956fe53189f7146e2a6c5958b372b7e4fd2a87d3f728453b4600785152ab20cc405a950f2ada052c35d830f0fca1fac362856700ca097483283c9041a1ba41e9840307ee4f2cacb959f16721fc44c78995188a2e349fd82ef1da1567e5938b2d2b3e2ccaaacc515001e0cc405a94b30cb636948c1896d1276252caac95bd807e01041b1836906ae25f2a2cd45900c9518628a800f260251662018812981f34643ba8c0ea2971304a59865b126a007c4a58fa9129d419612e81e88a2b174428a94610ba214542ec800f0dca4f2c8a5917f20c9452e3ef85150ba21b147ad856b0dca14149e586df001e0cc405a914b210e1e7c3f195af29da005413195bd07a135ae3918d6b1c89452e2ec87e30fb616f449d8041127e00fc4c3801f12960d8427d914b05de491228ac80d0a291fce11182c88a2b1fcca2c85d10fe6145420c94010bb21f7c00780b52b52516cace879f2b5e53b48338ced04c6085cae1c231059157062ec87e30fb616f44b6893b008200fc03d807d0056252c9cd8e14ab7f56fc59895b715b956fe3ba88191e562b5aaddd2cb15591fce36285d90ba21fccadd9065930a419449f55bd8c7619faaddc5d12796003cad784e90ad633b4336867eab73259c37f55b787d23912676c7e30fbe33b23f9c5d10bb241d43f1800f016a4e9433686710c762e7400a44ed84d20f42198c4ed06623b2c06b80df016a421c2e89175001e1fcc90195b71ed213aca818f390ad619b4adc86ed28b556e6181801504c60f241fa901cab6f0c0c27086eb22c20194972945a8fe70c0c35d86c509ce1f943f99162a7b30c0c1fa93d8ab6b31044a755b395a61ca456a55b189ce3d7aad6c7730e4640ca198c4ed001e480c05a85d10be256b406b91752b6256cc7b4804b2a063ce433694a5060607e400a8263042e0b7c1e48331047956ce2e885f10dde56c6ad680d701be174418186f309c2458403283c904c20974a2d866f296556b606b80df0ba20c0c36284e722c6458403283630792098412e896d129652cc32d95598cde3ae44a74f938fb61902676c015042e4682276cf9309da1bc467654e797fa50ea683cd071421087600a821d234133b67c984ed0dde33b2a3cd1e316e1403656c8c69085e2aba676c00f016a51e4ad78f9309de018490185152802460c18184c12b52516c8bf81f928361e7ca7690672b5a098c10b87d90fbe0f24164900d2ab219041e982cb289233b432d94f129ce4ee46f292caab5f05443388644ab5b468410b90669f271b9c7c955aba88609b2a12c9af277b348c51451a1a84a00527c9c00f060602d4a3c8f9323061b1437084e9234215ac35d867f0cda19c4a52801504c60f440f4863b043a4ef28d0c6e109d215acad4500d86060fd480691a0ab5319bc33f55a58f224e3a7c9c00f24061b1435d80b528f2460c18186e909d201842b593bb07a656947c9559da2fe01f4ad34f938cfe196c33694912b4e53c440d89af135a348c5fe94631f263914ace55a78e2a55843d255a5801e1ba427480610ad6018c05a947923061b1418193bb07a6380c90186bb0cde190432286810fb605441df81c3106e1c6c1cb92092ad6047c175823d041a56747c9959f16662bf4ad1c61715d956863088b06ab3f39144d18d2316dd56767cf8b26ab2f2cfc55754798606159c20c91610d8a0f246a78f5f02a61e84130825d28f143468688104aa531744a94558f8af62afa007d5971d96563c2e8800f2b373da4a90400f8de2003aaccc5172039565e007958f28c1565621c8d2b16b9564e2e8952126ee36a4ac8c08127cd34ceab090ef1a65563e373800eab1b1764a90558b95125616546861314cd560e3ce8014aafb2b2c567861314d955e619d83350736038aaa2c7e30c8e3ce46c650878fce421a92ed25d181154366048c9b1ae552b63868ab8a91f1834567546da67e55dc542546b860e25b29d8c7eb1065370640388031b821c8c5618c0915ad4e6694a9422801f2034007537f956e447e3088aba9fe33d3c773881a8e1b183455d400f8e1a1b8c007411986b204641b04fefaa223fc47f74fb5956e10a45654f6782ca121a65ac013223d288640f878329fd078676a924906ad003e9cc81e11ece1c3405a800f14412cf639187ae944351b459e86e909d215aca3b937f1f3e37e41ce81c122f21a0411d865b092a28841e989af135a348c5fe9463281652b2510ca21196a2b0259ec6e9167a139c2e8947726fe53c42f88fb50cb631048df80dd16713ed633f8fb528d52cf6a3b937f29e213a42b58f4d0cfe196c6208b39167a0c1cac150eb95de1874540459ba9e23102007cf672732078438686c5016a55e4a3685050f3e4f2c27480610ad6166c007924f29da55148758646801f15ac9e59085001e53b476a459b80c251dca7885050f3e3d34ab493b1291e) (ReplayFast.packedGroup 6 0x403426a90ef0de5499640984db25ed43be8a2811aa01b003c25985d70c8e052ca2c811a9f3f1374a2c411b8cde046a28ad16107910ef640f85151a3256ea08dc11b001e12cc25b81190cb613041de86f309ae4edca078ea528363e7c4d7939f28213e7e6cb86b126250ef600784b3096e046408d879f0bae191c0a58f39016a13743368065002e0b5c203825905920ef410d87ed22b1341e557842f15b133ce5698c9d15512d0610d82c8942b2b943088b028fe7185c550440784b21fcc14e411b801e12cc2eb86471e7212dc08c86e3029602d408d8303080e13540329161079209641448223002d101e181865b016a1304336801705be101c1e483d322c2550c50a856b09b61f2c3b8881b135a2ff49928f9f0c2e2bd46838afc8447162c2cc87ca8237003c25985d71e721b8c32d866d002e1bbc00784b3096e04642eb86470296007400d80b509820b7c111840707920f4c1059543142a046c5a093b90ad64c0a08dc2df04360b243b887bb18820d8c1ab823d21a2046c3444b41942a550c59c87f1188226343c18be10a2b2b5464e8aaa880f096416093c300c9088e16f84c1077a0c241e3947704460a74032856b0f961dc49328c4127722ce2111c22304660b2424b8771201a2ce462043bb8c1a2bfa198c9af0d2a08e66918c888233175c79c90ef2ac2005a007c1190a2a003c37386f12a05003e406800f080e14541dd8da50c8e0ef40a58f3902320cc405a8b4104721f9c33b801522b233cc0ee81e30de213ac031841f213e0b741cf9354a2b31aec3f24da38fce36d211cc119080e0eec1e9865b098208e43738d359d4a2854a78881b135e26b46cb8bfd287650f264bcb050c1e29e25a0cda5230613044a5807d12e62d044c38c971a692d063768b40880f0eec08c8515001e02d4409840729664f4418792e4880f421c20340e181c217c269ac07b0f46398264bc6df0dd624d449f8e610e522e6627d8771192d101e6d28f390dda101c5a0cda523061b9ca2d4407861e4e821ddc1190a2a003c05a840707762e143208643260251845cc8151077e0a5c748856729d2150c5a086a72b012d062b394e90a8601ec3d287170d76516a1ddc80d016a08e42038119210e02d400793a316823dfc5a080b5001e4e8c28a83310ace164431e8d8f08324c0c2f883bb02ee40dc3f24b41816a003c9d181190a2a0cc435d86e521de2d049e583bb0ace18f464393031b4640da203c1190a2a003c05a8e0d0472204c2038b85260201ec03e826118f6421c3d24407816a04648438239016a003c70684071a6a3dfe8c1945a9a6b18f41e5831128b5101e373811884731bb408cc1190a2a003c19880b5098208e48ac93a31a6a3dfc2038d8f23063ce44b6893b00f601f4ade87f1131e30fc4068d989eff34d405a800f023208e49d1865b06624ab46c791830cde3dfa956c1190a2a43bc69a80b5001e08e49d18331255934d605a800f023208e49d1865b0a2a0cc469a94e10ace460c323896d12760efcade87190ee21e44ada53a3a2fe18f42764d8f8fc218f46c74d358472196c08c8515001e0cc405a8e0d29c2018403185670ad6460c79c896d1276010401f807b00fa56f43f8898d17c234d43ec87e106c20f244be870f274619bc4a753a3993a260c9c7c2e90f9534d6ad2938f1a6a4cf2706c30f1c19456611c81190a2a0cc400780b50d761b1487786e322b2101e5a085670cde2d0431e84ed21de196c1dd83d104c2099c03281771efe101ca584f7f92da3dfc49d43bb86220eec8cbc07b232d45668ac92ad8cde196cad3863d07960c44956896d1eff007c4a795bd1efd456618782691c4207a2659cda300c92d0632383bf0e3513b618784ec880f068c05c4239823214540078331016a13045c286410c864c04a3085670a860544130823929c22d041e4830f255a25b403d95bd080d2d061308151170a2e641fb82971682514c353945a968305448ac8f151482567c5a084079966366211cc119001e14549808261170a02d435d86c50dd208e41e4830f294908e632085430c86054498082610e2e48b45c28b992a9a551c20341198232003c8a282389da3085c16442398a2a003c11c8da51e72556418780b527420464a70856b00c63b4437793a30662003c28a82391b4a191c0a5865b016a13041e9841f05d2550c50a93b98f961dc46208363093a07047f74a1596462cac6838b368473046476885150dde540a08cced12746003caac8515066202d408c8da51e72285440980b5001e0cc476895592746145408c8da51e72191c3cf830f077e08e43ec866d002a1fb410b95c3043908e60078515016a0cc47689559274604646d2864702961bcc79c8a150806019427083bf0a321e7c18780190cda00547fd821727120b2411c950e942b196c18784c127722854a1d83d327430f241319532942b268c4ce8d9717c228549cfd4f11035046618784c10c82190c9e88419029609741e483d308060a4c1fb940f02321f64aa38219273e54e49d04119a81e07dc3798519098200643f285f103c6038411e811906c64e849cf53a3aab23b4428a800f016a55b40a894eb0dde3da49d180150f32098c10b82df059153f63cc94fca9d7003c28a95591da20cc405a866f29d5567e3f58ffaaa872c9c5998d07163d4e86a0d8e5f274153ae18784c10c82550c9e885250fb2)) (q (ReplayFast.packedGroup 6 0x39cc42d54698d4e54cca348014a66700743529332aadb0384007865b2c860194ab685d92bf155b632d9199001e590c03286ef2ada59bc35395332a5a06cc34154698f2a54b2070c65b01c259b41d2c5d100c62fc48cc83a528d159de0fb825f053959be3dd867ea1df0e747d0c1c1093d038632d80e10f821d2c72b814b2bba577a070c65b2a3e03847d0930500c61744b3883a5170a4f1cb3789349f43547c07086ef1f41206629e917e81c359b42e885db0cb659c4377862117e24f1c5c2930102960544139966b2cde00cc010893b127e02444b980e113060dcc6a2881881c31744b3582e504c2003cb2183f721de08cc24f81c101c120663468b5906e6334439e87f11e3626548e38b8d1032063c21886d519121604438567588420f42b39d2a70a7a1c6ab38c6a50a8a54cc83f9472a54f0c0c9538064acdf1a9c83f8014ac8716dcb21566b87fa0b94b35566d8dde528ab35c26104060a7283ac30322c241d2b34cb270f0629744f78eb310363494a4054dd89e652029a7c5d129ba2e149a787930f2a3c540a88bf0a69f39e44b686a5269d537622d84591e2a150c3c994dd0e3139e6353830f1cf1599e8bf8e0d0a7a4c0ab32c9a31e5643d621890f4acc71e3427f86d4acc347441068358acbf116c22c8f14acbb57ec032565b8112022c24256598aee1b52b2bc115102559566358ea1103d3dd632b8f74a997395ca655653949a59463068a50ac9f4584181964d87960f240a59644ac971d240079642a3db1cfc8f656498ac21ac2b23c61b14fd59161308064ac871d24b1f51c7932e21444c78bfd07da471c40350b197fa30fc39e90b1248d590601d80390db158fe29e8570ac7b183457a51b987e246e2b1dc98f187e58e6a7c8d31898234c400750f5a37643d2b1bc25d08b2571ab1ac4cf0e7a1ac2b18c57f21413ace40d89ad12ce2ff44d78d971a9246345088cf517561574141816b0afa3acc850490b8f061fc484c898f132a26345c68be11a1243f467185810862063c03b886b115e242c10a963103a223fab19cc3f17fa473ab18c5810c0612ac280562f8ade003ab16c1932c5705b40e156298ba211a2b13c90509a158962dc9294aa73259caa68baa9dd726b47759538ac4728a45925621a5d23d34ab4561f8f062b02b0ecab91ae62b32b0dc2f71a4249540c2809f16a958665618b5d155950f66ec943cac2f02043388daaac2b25ac4d8561392ce49d2afbc6570caa216aa8fd51f0dd22bacaf595f716110ea65fe896707523912a8fd5eb2a3d404e103869f20261b32b08c0ff007d583e5288a1b10e158363068ab8ac174dcc55156098d2e1b52b03d19f0b0225e46918d08ac0b09fc8084b89988a2ff49038b89178d547e374951eac071fc4b0086170bda57fab00ca8906d22a82affca8b06d22a8aafec61b14cd57ee2e880df0be957e60a48642abef182cafad4f915f557ce47389af075e20746c2c2491b0957c61ef82f1075d57be30e8a6687c317448ba43a987c20f8c1d485551d4157b64898f24abd71b0400755e99512579e3088a8cabcb0f7c66455e38ef2208aaf0d303269141d61e7870b2306191c3f185d70ba20f3c1349074abbf4c0432287e30e160f3aaeec1750d09576e40f881b0ef256eaaecd4f11039575e34a86feabab26bc4d68d2317fa518cae9c40716b24fea9a4c3092691341e6838b34aba3349c89855cf8cee2e5aae6c6131479572e57684fb1615572622d84590029571e18783d10592054400a518f8622463aae1c5d70a8a12fc38a85972b4d56fe8bf826903d2150c38b82c50f49327e64f881cab7b081c36655b5aa9a1bf2ab6d40b130955662eb86430c82052c29c8064aa9b14943204b5796ae01f2a9ccbfd1c894c561c993149e2b004c78a4cb5802a005c65a507f8f2a41faa99c5430f261c527cfc4491f3d547ea7c94a2aa1f213464554f98ba217b27b6c3ef1ed953de2e894eb801e17b2a74c53f002d538642088b4a9973f6403254b194b2289c4f38f2b165152a614b841ea94b1a84351803ea903342459354738bae005c0a88648a8e31e6441a5461aa86516656c83e9152d514e5168ef2a87b2b045648ab519c62a72a00d161060655e29e8c01529514f0e9fa86db09f62b9a9dbc5b129d914567af8303051614529d1c72915a543be17393030539286618094ca816b0dcc620400f801e175c259880d0c8202d4877800f096612dc08c93b70966175c00d93a3280228629dccea528e14e8e9d184b30bae006c26c84dd010616ec50cc647143205b434453b78bae53e280ac7e920294e8e3368671002d34d618187e4880f520456a42d795f22c1c3078a7a82370c0c1fa8395274102d600785d709663ce43368017096e046405a811b210e191c0a590ef0cb6130416b86f10dce506c752949128e64e7a16bc4c109be136c03282d70f3e101c1e98d34a7430f2415a8496a6ab2c149928af6a5cb4b94992c60b25ef183c53752e595c2186453952ad95ca2bd430c8a76a1df1bb408dc00f0966175c08d8640a01b4464a8f44f1a9ee2afa08dc00f0966175c323811b003628640b6900d09e21bcc28b868889e31bbc007811b0bae12cc25b81190c8e006c50c900d00c253e4278500d803612cc2eb8647143205b403084d90dc619b49a34a219442206a7cfc2e10935046e00784b30bae191c0a5811b1f3e) (ReplayFast.packedGroup 6 0x27dc53192071ce620144018ac907a60fc478d844706124d242a683c9092a0a243d04d6795362cc45918b370e661a344fb8a630c4230fc6b39075183958ee070951f281e02d4a5e80e12a3e503c05a83e128294e5e3f8957f2b32505283dc0e1016a2cc4a8f8b23166e1ccc34689f714c618844c78c3f1ace307483d80b5166e547c59180e11662263c61f8c1d1ace1ccc3468a3713ee298c3108315272e11cc5fe880510060a0c0b5855d0bde3c6a9cbc315016a2cdca8f8b2301c22cc44c78c3f183a1a3439989f714c61bcc56e959915fe3bd4b1a921397fa20148dd88ff07d6217c0e588a303e541ee54d907583e22ff4402880307e20c6c2ae907b1e3517be5fe880510060a0c32b83f32cba216a05ac0b501c2547ca0786f30c4241d44f18a57163a2c843bc8b030bde206c62089ad13620d8c5fe8d790c1a185457a939714ee174458d83e1038201249e394e5025a04ac06d810124920b74227821b092a08f41e9820b052e201420e871f2ccd17be83a951f01c21bcca0780b516062c8458e87791446295c4f1865b2c762a44b3d8a7706ea1fc44c78995131a2ff46bc8be12c7a17443218f350bde003c38f880324262012b3dc1c10cb62c0c306851715e958ee83a951f01c2503c581963b0c2a29dab1dc3e12c7958de4d8924f8d0235e42ce87aca42705ac3d787ad103a09fc7cd8559242541d6070951f281e1a349278b2f0ef258dc83a9436ac6f038492780b52a3e503c379865b2cf658ec3f8963715320dd453f81c10a2f1a0428b94f8ad0b113ca33563787c229fc30a9678a253175c2ec9128a2e7207447f82af03a245ca927c68d016a0384a8f940f0de615ecb4296372c761fc49279075a0ea206a927c3630ba21dc4a78924f278e19c4b3c861514f60f840e08049025645e4924844f04360b741648087047958de2bd868d0cb658ec3f8924f2c6e59e42fe85f90c2a1b5453d895d07c22ff447f8a9505da0bc418b8961158650ec2109468ac6f1384a7c524f86c617443b894f1278e46645f886410a7a59e430a8a7b03820124096812b02de1e840cd92490152493c9c482e3042e58dab1dc68d2c755a16070857b2a3e3f24a07568386d233a2b40c61b14f54e9613481e898d31a9c0f440b581c2547ca0786f32d024e9432d959918d22c7456980b5152131a62ed862118d22cbc56d8a99016b1de405a4c698af6296c4f58a2b15ae2a541b987f11882263c4cb8c2f0f1a1e3c5fe90b110a23cac8f68c68ab3317441f08ecb0bda037cacc53a5a74a53e2874cb2f15b643a4563568181c2547ca07939d2cf7547c070967b281d59fe9dd9393067559eeb3d9522acfb16cc33f567b8c1a59e6583857b161559b66d3880cacd7027406540e181c21bbca3b53699d824da441d56698c3a2bbab2ec4c70bc223fc17f82fd107541961879064ac97001c17e81c9075e0ecc2138140895f13f425755fb861e0f3a76bc1a51dad57b615f83caaadb0bc44bf55178a4a1912a83c2e10f2a49ea68bc6411a2e1912a75c2590791532e40891c9101a30f46d3817126ee42a2a63cc3f1a6147668ec898ea9174c0c224849aa7c30cf410f8b3f8032038a070c0e1167e4f849a991452a2e53e268fcd1f06221f929a9d3e10ba21bbca8f91fb9ed61902828c2f11f6b21d42df8b08967f472407049d387aa0dcc23f426595760bc454640e1aa3e1884070826513a62c7cb348b3293a70994070951f0dde18847be89d31d4621349ee49d393a6184459f4eb382ca47da59fcb0513b6294459f49d393a6292c5738b3f8f06206c759948a942b0c2c8fd426584ca0384a8f8b1f0d1a4f847da8ac520ea206c40f8f4f140a1dc42108ad926a62aba132d51f0dde28549f08265135e365c346963884cb3ed40708265103e108440d87710dde184455d8f4f140a2b3c9a98b3e9f6b4f84a8f86ef0ba253e40078f6920a2395a132d3e101c209943468fb520eb41d44d74fb58dde2adc40d881f140a1dc42108fb526a62a8283acd972c7109969f090750dde1a3413294c72c761fc2a63ca8906e658045658309088e51a6981964c98d30fa463450758ba259ac83a874929d541d6b2792a700ca0f14afd9075001d4f86377966d29914d4e1c282e90dde099424e8497037e06e40e080652996012c14b85b1047a086c76a534f872e29f2634ccd108663c6c03b816526a50e961748391261a125a132c5b72c950386a8f86ef0c42038458f8aeb04ca2c9c1d28c6915f53b46af6852e98d31e0c5998aeb2ada25746458b08874b2c9c3c18b1f16661ca452e8a2f099a49c46348a1124b216040c7895110e22f141578a2884cb0384599951f163e1a3432d94c70ba2597454b934f158a0bc41d28bf123321904097853d0a8601940a281491e2a25b43ca82df04ca3b44a3484210e3e4d7a1d2c65b07494d3e54b8b3314ba28bc4f7865b260a1d2c172934f2ce2541c55783f705de2b6468394331e564f8443a860516115976a6385d10cb61bbca8f96790c82540c29e965cacf3196ca639679074b1d2c1d25679acd64c12a63c0e115f61bbca63566b8e9659aaa83c261231e59dc4b640e1acda03842e8951f0cb61bbca7c800f22423da43e0801d2966541ab37c3fd04060c0c19a556d8ba2196c3c1953881c303843e08ffc81c30384007865b2ada1744b21cbf10c8214f43d090a8abf3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b4c6b0898d17c235cc55f82350ea62d843aa8b79029606f4aef865b0cda19c495d90c307162aa211ac00f272e4bea029c05310d208d4a278d6e9f1342847c0c917118535be434942291f723ec87e40598d1a016228ccb79102101665df8d9d0d61014e02980e1165a1de411a8869016a547c37980590e3e2d84a118ecb29f23a3c79a80d50a32135c56c8bf112da482432d8d7310462b1421084ec80b302d402980e1165a08d4a8f86f3001e4e5c37a88131d1e0f4c97c82a915b1014e070951f0de602d411a88690a164ef47c094f12b1a1c7c83a80530fe235841ba8a6d2bfa508a029c68d131e26544c68f89187e35e45c68b6500ae01340298059177e491c3d787ad2c82317462b81ef054615dc02284a3123e249445489071076219c46282150a020bd4168836d085a35ba83ac68d0a1641ec83a95fd9d9653e47209592ab1b5634a27cecb29f23cd49bb4f8181c2547c37980b5046a21a49de871f16c20564a27850b1f023e243f88d6106ea29b47c294229f131de44c78995187e35e45c68bd7177e491c7aa87ad18ba07c42ab8f889f031a3453d83750fe2263c61f8d3129f23e02a27ca9514ce186c54594f91d1e1464543944f2be70ddc3f84f898aee3e22ac6d5fd15154ef6434800f29f2508a900c2ef22e545a6542837514d5452e15e81df043d3aa674a8ea890d3547c07086f3121621a259cc15300f9242e1ce8049038232dc341866d0ce245e49bc924890d303844858b2d10d22c9c3908ad929e2547c3798049046a02d49048d731c1e43f4562865b0842341c1c5830916720f24b3e92f8967309240428087175a08f44b4820d2779242ea8f80e10de6452c285823510d23a9448594f1009202d459c800f29f256343908ad5152635844c78995131a30fc5c68be1240235cc2d992f91581452eaf98b398e3e547c07086f30a1608d44348ea512160124ac6944f0ba23b2c8b494f90fe2138426b959306c62ce43b4914b05320a54b17c2190479242ea788a5b14562b5c54a8b2506e6242a434c235016a547c07086f310d22cb454b8ad92c7e58ba154c7790d1a2a5c51789ef158a10a41788d73135e26b44658d2310ea239462b8c5d0956461c1d780a5039e0aa442288af117208547ea8d40ac7f1de4024963f0e3e2d845bc81bd02ee2b14344812d0b3a0e2c6a98aaeac7f1de4346800f272e53e497c8afb158a0bc46b98fb5135d58be4348ad901c22cb43bc951f0de6012405a95f30e3e2d843aa962f158a35cc904c9af1362365c6918d79241158be0de814b2bbe05e43368671019a3c5413383cf0fc60c3c323854500f557ce40980b4ab330a5c149823c90d358bc05a88690e3e56645b04869aa3e0384379962f10d2012411a80b5001e4e5c97c94f90ef258fc20a81bd02ee04b40928363071603ac3f8898d17c22d946ec8ab5150a57cc54e563fa9ba1de43468293052e263c4ca898d187e35e45c68be116ca2f5c7aa8c5718ba083411e838b1bb22ad45428abb153a598c27e842f17225a0ab17c869046a02d4a8f80e10de62b5c54a868d06e61fc44c7898d185e30fc4728be11a6258bc5b08b79037a2b0c341865b1fe158be56b83d3272e4be45618d6708520bc47f883b10fbe196c77655f3885e5a0a434c235016a03844348e5510261c7caccd5452b1b547c07086f3009208d4a2794dcaa8b036c76554dda9023584ab95481951651d63068a8ca89f1de44c78995187e35e45c692098f5a1674900c68d0ef234c490050c3825645e4924830908b259326ffcdd9156a32a454e48698c42296c5158ad7152a0dcc3f8898f131a31144728be11caa05646ff8ac308520f541788d731fe2307c1d888690cb604bc5f88af89bff06f40a5817901b63f226b3c42907aa0bc4af94235816a31b40708621062a359c5968dff14fa50f4861837f060202d4593872115b21de4346823508022b146b989af135a365c4b38d310d661bf4a7c81eb0a4a51d4ac68dc2846b08d4ab450c3964e1c8456c87790d1a2abc683836b21fa26bc4d689b1136a365c69189671af2214435886b32902384c37e87ad0aae430c2bb81f32142245c452423581c2547c05a88131baa2cb459387210de608d4904543da22a02d26ffc0b518da547c07086f300920e5c6b38b2d0ef21a3405a8ad9222a2c9c390943d08022b146b989af1362365c6918d791bfd50f65968b270e4201241cb868d102637541f08afb161216fc9049569066a341c176944ea4131a340f582030d6601944a885b30ade2f14a6e851c9acf02d4636951f01c21bccacc80b52a3e03843799423072e0124b1d91151d4a359c08a962f022a16cc200963b00921474a1e85710e3e58fcb3e8a310bae5514a909208a87b14d429c85089acf142c409871f1ace080c985963e9acf53c4ab483351ace0c0caa2943d0a4a26b44b391670f7958fe0f582030d6601944a885b3178a14747618fc8ac770e5c06c81bd1cd14e5e2d9963ea0f753c452d8a2b15ae29ec59283771217242c6205075ad022be275cc20300c9359e52d8a2b15ae2ab4592836d12163ae24c5c98b260902d605a8b3701c22cc4a8f8b23281e1bcc310907b0fe20d8c9cb963b153652bc1ba836915020704024812d161a18346b3895d06c61ccc3468a3713ee41d44d18d97183a07bc18c88750bf6172c2e48c590daa20f43be90daa0eb) (ReplayFast.packedGroup 6 0x1c1c406500d91d611a2776c80d16c21c1c3228171102122de23f8481054205f445b4d6f8aba592263ec68d152126ae17888d6891f190c34193e7091a123c6b745ef85e223947768c7c8a23144437485ef2bd64d4c05a89ab26de40343ec87db0fba1facacb937f1efa49849cc500da6a617bc4d5936f0a2202d49cb87df0fc617649e88207201a55ac32285930f454f469b785d70fc61f7cae092af22161e8a9cbd3530bde02d44d586410b2648e441949ab8a221ba47be85110dd217bcaf59353016a26ac3ec87db0fba1fac9bf95972732081c36686410ad2456c1cb8feea4c3081c36686410ad2190c930939720194e66b01898f132a2e349fd83691711498610386cd0c82190c29a93e70ed60a6c19d4df7802e004c9e849ab905e02d2361c79b1bed04d609a86408bdf02d4288869f2bd61ba48cc963f0d8626ac2ec85ef0f3a32d403c81fb0d9a392681f8707028a19122f7c9ab0fb602d428895eb0dd24d4cb1f86c3106e59742f7874f0b763924769c1bd0d0126ae05a85112bd63b4c37493532c7e1b0c32086430a7a16ec4d580648d8757ac04080830f364f1c2a19399261e49843f18645106e1c7c361812f08424034a1b94ad29565202b1fd5eb29b954ae34a956ca9bb1744b218ed3840a3b4a9ccc7db16bd4c3e34f963ea42754b4a95807aa0270e44809505f840201e250ec695143917be81f965c8a234d4c3798517286e02d49a986f30a2e484c9cc85ef1f92508cb3e80490a22417c891c1b70d05417e3f88363245a45e40e081bd29ba5aac032879d05820aecacc8203261d14463b887eb2d4e20cc4d189a5058e4d44a0184651b2e35e4009905f1b3214443d645ef8ee2145c4c7898d17fa259cb5385ef2d5220cc3ed96af0f3a4a0489156af9d4a506cada87bcad530b1c22b91228bdf18842f75123a56e005c00a932f002629144c2893505ee16fc89156a78fd632e441982c726a21194b5353998a2e1e6c2c685970eca003cb4a5213816a4d4c3798517106a20bc3ee87eb27325abc3f8942306c659f402496a9242606f40e08c5100ca5374101959906695abe4c78bfd187e263431085ef16f2115400b92b7002a004c82f8d99148a261449a82f7100617848915399816a20bc3f5883526a61bcc28b8081010616b49cc8466ad5b0f5478b52b585ee4ad2b55ca45259a48aa0f0c1e102020c0411456a596ee0a3420d45ef97ae263c4ca8b8d0bdd2f5e4f18a57163a2afc5698f45155117be5fe8c3f0d1a2f5cb5296410bdd5aa6909812b22f2118c9245213832e068409545efa4265a7c3998c1d248e468c903855d149217bc566521397fa5a945618ab516b61a345fe8c3f1586291c9288c1d100a484c92356a7a56e48ac82f91a2a30b4614b52c803100e494439983d915ad3e067c082d0ad47495c46b505f8026005482f8934ad430e440fc833ca16f0e4485b569fa7e6554455645178a2e2fc2b4ecb81132a3582b4dc5d10c821c1ca7b45179a1a064c28b569985c61252b4bd3e31356345ab4ad28f28455a4e0308d16ad232bf43078b0aad1f1e6422a8834ad1b1fac2318832ad172e1403c55338d3e54cab44c6430d0a53ee0c9816d29f55a1e29a8064ad0329041ef92b6acf757aca7c50a997e242a40ce93e6acbb1a7ca06963f8e2e437c36655fd8ade17b24c5c54313154d4e05a866f26a556363f5846508c6573c78a555b87b22ff447291a3075e1c7c794551f88c63c52a24c61115c950f62108834a4271574141816b07e63c6c2f09212a77b005400b8934a76311749d853978036152298fc7eb263d2e5e5cb87eb240148fe56f8ae1151216fcab6520995e235c456f52018102020c3cb8467106945ce2318830a1a719bc861c1bf0d0941ee1ce849ca0eb117c73c807a9f271fac91f4d9da67e20126c5c5d10c864f9c2fa41198d4a151408c4d6f8fba0cda5bcc4570cf220d2485c461283e005c009898489472e346bc877d23a20a8c3d740e18186367205ad51f00a6038459a86f3016a242ca5e40b5aa3e014c591868d01c22cc459a8a3714c61bcc2858add016a2cac39087731ade2a6cabf8d611a2244cc84c9033132a26340f785571af22e345b287af1a860b342518b789adf2cac56e8b3116462cd4a2485d129f245d42608a8106ee44ca5bcc577008a247c454890710ce085476c8500816b014c56e951f16461a3459a8a3714c602d45bc871f16c20564a1e8a9b1ac2263c61f8d3129f22bfc02c82f521a52e4e56483d517252de600794f9282921c60bf81ae90d339047664235935e349c687405380a6547c07086f3016a2c7c58e87791446295c31082351d4a2c6c5bc8a7710d22a441ba87f11882263c4ca898d171a2f846848b6f21fa16040c782af10e2180c9008e1490d331b456983770fe226544c68b8d17c22dbc87e8ce3041a1084a828aa90b4a480c1bf814b10d12de63bc8a2314ae18844858ad316f22a446b08373131e26544c68c41171a2f846848b6f21fa338c2c0818f086245cc301887096f30f849ce486995a6383c87e8ce30cb61084a828aa9060638241ac8b9f1f2508d658e8779222a2a444348a7706ea1fc44ca898d1af22f8411a8ad316f21c7c5b08519011e1ebc0df955b0596362a5bcc00f272e4d1211acb1d0ef235cc55f823516c21d545bc814b1c16577a434cb1d222a2a443bc80491216)) (q (ReplayFast.packedGroup 6 0x2d9c58e8af515ca2c0c27d85bf248a2c6caa19087105e1e74778846696cf44a47d381310fce24e485490b71e021ccc5b38abb15722adc2668d1524b12d9e3468b6d267e1ccc92b89d7149a285c5458acd15462b7c5ad836526ba268ca229023242202640ae84c309962d9a780c7e71a2a3c0285bd0a91f4e04c43f3882f1d22115c22a9129216e164c2c690d31a2d44a67d381310fce24e48548cb9210e20bc378949f08ca118c8948b1d15ea2afc5728a91160613ec17885bf248a2c6c3cd93512806004c49a51298ee244a4780873316da44fa780c68d15862c1c9f98ae9152a35c41788f00a253356457c4b6d8e661a346ce89a3133a365c5b6923e9f4f3e9c09886f12a313e9e09886f1215244a4a4f958f28365074a7893bf16362c745728fa716054efeb3c857b2a462ba49df9270ac9326744045519927242a4a4f92572c925464346857b0e662bfc5778ef5099a3e92894d19902621bc485496a92252527cac79649169a5462a8bd51715c944a61c687e91d3644a4afa8643278e16ecb44807f2d095076a0e8b22ad670b0c10f56b1965e1de459b56af963a1de459156a986160c34a2d524ba4962a42b48d69114fd5a9e57f91fb9e3e2c3249cc9392cf624e409886f10ba247eab4dd4f10ee62caab3ec013265e28f4309893ea8bf0054a2f56618dca570e3ed8641261f19fc904c5870aca16ea7d3c6951c4a25745c68bfd12ce26c47228fa70dfd24e69048938a43f0c1490f5263873637ca904c6e7026135de34f86cd2b86082410092b90a864824a218d7700f548263d2930e927324e457e8b0b0262182c3788aec927304c4931893915ea48245815263acee04c249cc939215204c4378941d0af6548c57484cd24c5507657f8aef099a507249cc9392cc22bd2b3bc39917795986581813124131bc43058ae4927304c41cc8bbd127144fe55d925b156d37c61678df09ab31ccc55c8acd241235648d150b7a27e5aa400b80150026254400f893f16da261249cc1310de242a4ac789392c922d36399857b15fe2bbc5a68adc927342a4ac781310de242dc34696490e6615ec57f8ef515de2acc2668938ac932c1c57c96038c162ba285bc3990fd20c0474d912913fa1f94352945b2bea4fb485b820301a60192afac06100c614f409a8d169f473e8c401558faa722b22aa1c7e71d2220bc22a84570f364ef600993bc969b2d345b65539ab1e2b0aa8ccae515ea545e3058b02a90f182ca4354dd83b201029afc60b156d4d6e57e8acd15722bdc57a8aff1d9a1ca493950a98dda04c2828d51915713e26586878316093bb6573878315dd3a8e7518b229d9b2bdc3c18afe9723020403085351a2d229e27d872924e114463cd8d3081830bdc34685bf10e61f5c7d28b8d099e131c36a86d71c2613fc1098b9101822d42253d0a91069123e9b78b7882634d4c2888131091e2cb45628b27094e1ba45758b330e461dcc34a8b09191613ec4ae8bfd12ce1bf437f8525114e174432048a796662bec2df8e45075649122bac2050539129e05a93532472123e09895eb29ba144437494c8826314449a980b5091e04c4253936f0aea229c3ed8683106606fcb0145758a222c7c9a98b2d094e2c9c3908ac5026211cc24787710d1a02d43108cb91d9a2abc57d8b0905ee16fc4bf8875248a21cc7d2895112ea25a427f84a3099e2efc3d78a1d04fa3e22253c131091e144405a879b0f3a3c5474784a70fb644fa253c131016a1444247879b0f3a3c5422b817b0ee22c7c3469353158a2cb452e89ef16661ccc8cc86430c82053c0a2819b0a7a1c1c4b6857500ca07145848aaf05c60bdcb3b83d3100a268c4d28d2310ea128c36a85cb13f104c69a98511158a2cb405a862115b2129c91c8130894f123c77684a69757349c5bf45758fd64d6c11444a78a22123c37a8ad9163e1a349a98ac5165a2ccc39991a307b2268c4ce96431b2e238c60e86b1094e5a6c05a879d0f363c5423287eb163e348c3b88ac50aea0dfc18096608aeb2bec58f868d20a22a5a247c51126a602d42478575201a23ac453cb33163e2cb459387210ee654e44bb87af0596190c3208525175625a44b58d97134a30749ab8e4503d60e441e9833d27ce115c0c984948aeb14449a98b2d091e2b1405a862115b2403409844a585e21f5c439889d12d6348450e812f2a2d038606480e082632c7c59387210ee61a3452e8a2f13de2ccc8d183d91be2268c4d295431ad6590c1678d971af225ac1278c1d0f5a28742ab84a50aea428448c88a700ba212400581f3084e04c417a935ea07703e4061903a891f123c80680b4891f02d4475848e9a63115422b8f14891f144458f9353165a2ccc3998ac5016a2d7c321812f2a3e2abc17b935d15b234c454b882f106a2de42474d318a222c7c9a98b2d16661ccc562868d240e268c6cb8fb51a6257d29aec2f707b2468c211935caa3f1fac9b1951f106d129e51789ef155e0bdc21183b1075e21d40e48fd5094e0294a705643859a1df46f8563f84121b32ae0cb0516fe29e29cbc2072971144605a93530a224e5c91cd00d26de11a43ed85d9102220cc88c95c12471580e91c85931a2d57062c986449f133e2416852f196062c1c9789166a78b02049e2556b8fd6118c41b53d189fe350a9ccca412456337495b53978a2202d4341900d0f361e74a7d864524c3) (ReplayFast.packedGroup 6 0x2b6c5638a9907aa0bc457e85bf14662ac4a6e842306ca40ec59b90e9135e26d4465887510a2367c86288388bdf04c4756812315322c2c57e8d590262366c8a096c715b62ac41b28ac707aa16fcb6c96bb14fd048e098812318ea356409194dd267e04c42f78ab915764fa45648a9d2a362ad42178ac30ef220744d68bfd2376259c4d78d231416291c4e58dc1158219543918e4511ae1a5437f83eb05f60be4431885b117220ec81684fd186517be0988d590246537499f85ef159a2b3c54f8add1dce16fc17b8b5d135a235ca8d8ad48bdf04c46ac812329ba4cfca8d85eeaa5713f4552551b8d3e0e64b60915d0fba308aa4dc7d92d9517beb6e85ef29274e24a788d7324e626bc38f94d905ee21d43459028a7132acc595941905ee5b0a99fc131228249ac63a804b040e0e648af824704860b7c10f526b87361ff2091c1311d5a048a6ecc60f14cd28b678f8afe8bdf4fcc77a94932d3649ca091d6d529ba356492b85ef0246272c5238a0b27d22ad45648a85153a10bca9541238c424cfc0918ad7159a273c5248acf153e2a1c56e8ee70b7e28b46ec8cc9135e26b432b865517fa23947cacf71240e216c44388b12d09048e99f869f0262048c4ed8b0714a2286c5528a8d161a1de4211836524e63cac38f88cb1bbb1b240f58d4082471a7c92b81310c423e542df8123152a270c5018a3f15361de46b992732a1a26bc38f87390e76195c43a86c92332216c34b869903f649ac49d41238c423e542df933f24ae04c4307951b0fb6048c2148ddd0ef235cc4d688e51ddd37764f58a2b14b654ac55641238262495c3108f950b7e1a7c99f860f2a361f6cafa86f5008e2cc45598ef315020d9481d949b0e3e1b1c36481fb040a019495c8643037a4f2c6ee93890245526e1b2933f1b3a48449ae89a3133a269c064887511c6214434c949b075d546ea8d842922525a4e53489bf13fe28eca95c3651e56349c43a909b2261546e8948a809f2b4cfc4eb8a4d142e2bfc5458aa32a362be43bc8cc906ca3cac939856111961cec7ca45efa4ae53742f789cb148e282c9f48ab515922a1454e8ac1085e0d94b6745efa4ae5b54a6e85ef159a2b3c54f8add1dce2b542df96c916b917beb6a94dd0bde2c1c5868f892db62c122f7d52b2dba04c4b4985bf074617bc3fd552b952a2a6c89596db152517be3ed96df2d3654ac21485ef1ae554aea0c8b2b2a562672b6fc7db16622ab49658b2521fa17be2f789acadbb2bfc57c8af71d9a5b6e3919272ac571a14b158644adab35640988ead2da95b661788ccf118e232c4bf8695165653fca5856d5826253748a096d52daf495c5788abb13b6294450d8aa5159e2a34586933f08464fdcb5d8a72adab5b1cb5d96932a862b32b69c7db0c855a4eb4996cd1546271c5218a07153a2acc5418a692a4710a4a9156cdad120dac5335693a4ae5a4c55c8ac9150a2a748d88a6aad274cfcb6696d3138e290c5038ab315065a4c53456d3884616fcb688cfb11aa311446b8ccf15255b465338a81137e27fc51d8a792d9f445c79556cd93ae293450b8aff15162a8ca8d8a7101ea500ab60c69f2d815b2e3ee915cad93235c4d656c78d3e1d1436386c9279608140fd92b8ad8b4f2c36356c38d2a416ab60c20723322ec2b5fd56121be1c6aa4dd297116d35660988e431ab22bf458585bf16421a34563813129ba2cdca4d90e9135e26b443a8e9505ee2a64b5ecc751561526e58591412935500e17b8365280535666ac90cd8262390a6accd59219a2c0ab42cd2705ee376c43a83af1e4207541099284a19b04c43fe838d06c62b4c55f8aa905ee13c41d1839914ee2a445bf8d2721993566b4281311ab2366cac750c1a346267447183d908464d741d78099218135666ac81312d770e8c3fe552387b20bc49fb4cfb85ee0dac67d4d59ad763562854d3f30af63bd26acd68502623564b3c8d9b16193566854868d1ab25a1409883991b3616fc92b8875134636743998b3115ae29ec55691b115293566b42813115722bd457c9523159a1a343998aff07b21f9c41788050ee2268c4d28d591b2e348c6bc86b10daa1eb426084f30b3a146ab5dc7e92d7304c43fa56b795765ad63078a6aad532c0c3078a76ad0b42a4b4296a9074629cc8a0861915c15aa6b4283a322824c92b42c39f02623ab455c83a322821884b424dd38d1a235446c8d2711fe2e344d785c90b96598c62c8dd316a95a4e21493f6ad130d941b38a6cad0b275c5268af5159a29c4a8d8aa315be2bc434683d905ee0dac5bf88d5187e2ff44728d0118123f467938fd10761586e56795438c1e29b2a8cd05b16b553760988d9aa88b21d479554039e56349c92a53f786e2031c9dfcf611e5548fe2df91b79e9e44fe74a89aca25f0a5c0324dc3860217642eb912f29ba370a071c0ab02de038a63ac7e918e944a61d187faa16f1fa48db50a982621ff268bc3950ff9330e5488721152507964088cc3022904c609890a91022203414d81e5082a32ee0ba868283cb204465d840d173615b40f28d16a15304c4408880d022a15a42b681e52d253e9e3058b069e033a8440e4d15a492004c9fb45178c1e29fa098c1310dce145a5b3c69517ed24e63058a888a2f24e428b8b6712712db6211961a96cf1744a7c8d0d1ed23ce249cc1310de2527c85491291272495c7d381310fce))) (q (q (ReplayFast.packedGroup 6 0x182c5658aef1dda2082721c5bf11fe26b4305965c93830bc45668af113ae285c57f8af51d9a10a4412910f135e2a8c4658d2710ea0d945bf85c90b96388a4b6c2f1055219bc33686710cb60c544b6838913822c2c59b85bf11fe26b44c096b1104a2f4ca8549c1862a19c4336866f0cb625b41c489c12152390cabd8e1f2caa1b9c58156558b7e182ca4896df15d155ee85486e70de24c9458150a985e242a44bf88ff133a26b46b191b9240e39cc32a8733145627ac52d9655166127064c0896c87132bfc57889812a6e1b9c1c48eaf138125b617886211fa225b45288b0d13b6286c5678b0b24ba10a41ea86550cae3d3c4d789ad119621d45fe88e50b8a170c2f18f27075e0ca442f81c910814d0e02387fc9bbb2b746678a8092db16fc178831512da0f7c4bf88ff133a231c4d6860b1b3a55ec38f965d195e4d0c9e98b3115ba1ccc6678b231502489c372869f1bba2aca657c6eb0b7232bab71c2bb0f9d59765658f4f15dd560e5698ccf14ed1b0e16f86c29fa30bc45668a4d13ae2bfc57e83d524ba10a492f8f4f0ac226b45fe88e51fa154ce86f8716aa1b32f47478ea4a47726b47a7511988aa48ea69dc6471a76446274ec013002e3a729a1d13f1fe14cce0098017002a24fa91fca3d1f2629e2912c37114d13c861d18df29d3b00544c24e2386ca350419281ef1d393616552860b154125b656d8b0b247e2cda361c6ed0f8d0aa609182a91f72508a284c2e3040a48c2252c96b10e50aa6091850905521a3434a86c3163d0aa6284812315b22b141788b0915f616fc1548b1f1fc21294361ceb7164d12965968ac50dea1dcc91c8875166a26bc6b942a98a12048c56c8b0915f616fc36184a5164e0aa459a96d50f3a1e6c78a912328450aa65968ac507aa0c5415444a5965a2b1437a8721247212942148b348d87182c8a08aea8a13048c7118695164e1a3458f86990d2e1a2c5628b3315b22c2457d85bf0262182ca118aeb0a122cb44b686c302b2032432b91bb207e268c49588cb0bd24894782496d8d1a2c7c139873b059e3dcc4d28d7900921ed42ce86810a4606f427180648d872cb459983d505e228bc52e89ef0d862cd43bc92731ae61ce44d788cb2dc91b0e5938b3307aa0bc451789ef0c421b0c32a8cd1134626744658d2711c6361445a896d2a1249540978aaf1f9e3c842a186449e43547c3ce8f149b0b228cb71884092db222c45a8f212a111b0e5938b3307aa0bc45178a5d13de1884b72884710b6231c465888d116220ec5b288e31346542404a8805025e3c8438f92550d864664557896d2a3e3f3cac145098246388c34a8b270d1a2c7c34c86970d162ccc5628ad907aa0bc457d8a2f14ba27bc09887452cba142459a8d671196361432a86572dc93616214950d1b0a4d0a284c74502462b14098965d166a2bec52e89ef145e548c53e953304e64ccc28496c71cdf16e473756e590b6217c41d88a32dc7030c0fa8328acbb1d143c888350f8a1c54b2e85b92795388e0918ac516662b641ea82f116122bec2df8a5d13de04c4310897f0fae21cc4ce88c7113a2e346678a7d100a30248dd85610bce182c192832915d60d8c0f58285108e217c024888d1146090cb25820d03ea1ccc59686d90b72388aac6c7eb2b1a20cab70c4271a415b7e3bc8ea8ad371cdc0f88bbea183009c86053f787d24fda775c7231dd5453e7b9914e83c34cac0f05343862a4d0a9cdd24927352df61778b7c96eb0c3c5ba53118b824c429c8c7a92d3544ee1a480fb01f24e42845d13b2115430617b90c0a04b02348125403885e500a6ccc0171b310ef640b83bca13700e484d513d811644f20f0c39703c14d0e1789342a7373b549cd52d58fd64b524c4d13b13115b763768eaea0e3009c83853a188924e82a33c07f28cd419e00b9066a3cb09a48f252e18c1a4b825bac26916e940ae181902aad831a64b604e498ce2392208dc44902352d5ea238b568a2b018c28a4e7f834a39faa69c5d729a50876185821ca3430c3c8d056db8716049a908c2f1242149561779254a0eb1e7483a552f85e254ba9eac30527a94d8e3f593629f9f19d47e75379870a4de28f3c7eb23cd4abe35192aeadb317443234d038d4e340aa29c3a728a55b3623996ccadab19bc80656318aa258c2a19c31528653fbe3f78feea6470c1499147f78fd21fda436c08310d942862a890a0a23712cc88d56cf90ba216c5a896c1107548c61ce9230ad9702240458486ad931d3477b56c18efa083c36b56bd8efa435c36b56b78ef62d423c3c78704264fd2a99c7452a65457e04c9508824704c48af8122ad0b10a46b98ec71a41546e75288fea9bb5a7c4d6549b897a1aa29e4caf1159a29c467d8aa2a67f2c345648a8115ba3bd455982f7208e33ea98cc5690ed1457e23490e98fb61fd2866d6b7157140ee192956d118d387670e8af09f2b3564103824704860b7410f4dc1840e55a267fc5cb19fd362634f8d889ab308048af4cc9840e457436584d92631048e866812293832bfc5458aa315f241445388779138239b2619c60f14d12df6063836716f917be3bc8439103a26b44728bfd135e0f7c66486570caa3e52091cd590262048c5638b0b15b617bca6e8b3718665ac46b989af1a4e5af463accfb14fe0e6c5f6d49b17d930ce585914124d64f2457645ef82462c2c09885ef1d5a) (ReplayFast.packedGroup 6 0x445438f8dd5022a3a942b7856d058653c45a694531272209450d8acf16062c1c5828aa5135e0bdc6cb8d23179e303c5df8e13059e41c25a6c811022a2e6c88a81230ce21fa41c18e9b1b8634ea49cc5bf28a620944d6969f0c16514c41289af10ea0bdc5548aa11b0213cc947901c85873a94a488c4b1c3e4cfa154c1230cde19b4338865b05522c345678b0b16064cbc92f96790e3e1ca458287950d850aa6091866f104219b4338865b05521a2c3e9868d0d2a1a5c34c8ea515a62c845918a5713c6288c92e925f08523d3c32a86570e3e26b408c8bfd11ca3c9c42f805d108225c404a8741126a1ea418281f92b010aa641085bf024619bc33686710cb624e415487e9169a182c1618c2315d932be3d9873500890b0e7f889ad17fa0b0c5e4d53d15a50b0e3f4906707b2497ca1d871f2656046416182c7179254b4a2d80ff18464c925a6c7e9024619bc59b8b231662308c5a642a9855232bc7468ab10af62aa2657cadd166e2c8c55983d90e660bdc5f549399042048c337866d0ce2196c62589390b7e3a3454f8a451562497c305871f195e2a8249cd33f0dda49aa410c1230cde196c5668af115fe2bd4214882119822be47978d81135e13ec6938adf1c3e3bb2410c1230ce219b474e866f15fe2b3432d8afd26b654dc92f87950e3e1b0a28bc1230cde19b4338865b138628fc5458a8714822a6c14f842912721f4c34686950d3231f45498eb70a2e2a6454a8efd07b2497492f88210e76195432b89ad10b623944588f629273048c3378a9b151a196c49c8a8b0b7e3a34541860b1512489c6ec4939950e048c3378a9b08522a2c2df86710cda290432d8a9112722a64406871f2112209492d89af151221d43fb9256a1132a6c93491c91df924e6543925f0af61c7c54a8caf12713a3617b8e8c8a2320cc288882e9fa3081c37486cb1ab2457426c946a9e97081c6ac8de9848e090c15b821e9bbb1a7c7a549c18dbe1ff2255c3991be50aa659894dd2bb5014e1868104805f188418a82a90cb60e2457d8b0913de297456285bf05e219c4336866f1e2a2cd402984ab13821a3434a8b1f164e00bc59983df1bd22cb43bc85ef10362abc16e8385135e26b410d823f11962ff40f58ddd29ad37a617087450f2a1f1a4e0c66f166a014c1788b090b7e28bc52e865b0c423a547da897f12ba26b44b489a312a2270465e8b1f0ebe2cb43bc8c5d2cc6209427e8f25122627c48b3872b0a5d27063378b350ce219b478a85bf0cb62ccc4e096df165927061ef85bf1d2a182c57589ad12ba28bc52e89ef05c216e46f487cf0ee21e5438f8825164e202437f86550cae092cb318ea089570e24154866f158a2bec58485bf0cb612ac34686950d2e1a6458f8b271d6e2cd456c842907aa0bc45178a5d13de2ccc92f925d1e9e158432b89af135a232c5fe88e51e4e5b92255cb35236e2b621c4c2a90cb619c4336866f09561f4c1c48abb15724adc34686950d2e1a644e0860b1aab414455b49c1957e2b0475b8ac715922ae452389cb14162ad428b8ac30ef2206c4d789ad11962ff41f48b59237633447b885612dc9145e4e08d54871319bc336865b0a2e543434583150d1a1a541c48fd120a24224854949d07be1b9c75782d7192e1de440d89ad17fa201438f96c52b4d42a63469516a1135b74a8b86df2d8e325a828c39f1c593f463468b2329223e2637293428a2f19bc336865b062a145c408880d07a60a6c6e4841502ea41443e9868d0d2a3f447c49346a0a33f848e48ea49f133e2482690510e9a387c64b5051ad5e2b4c41089af1196387cac14fd1a7e21d3457a4f8996461d345954ed190c622e40ea45178c42196c3378fd10fa61a2c34686950a2e3554a4895170dce52747f889ad17fa26bc465831507be358c6ce871f0d9207ac6eec5e706513556a8b86df2d8e5262516c60b15cd145e310865b0cde3f443e987d1145a1bc418a87fd1c3e0e34a2985172dae2c2a28bc5170c1e5a4c5364a2d961a387c516422d8dd61ff42dc87cf045a1b225d5d09b20f927063a28cae92db1bb4b5d44ab855219bc33686710cb612ac55d93e915924adc4b693e913022b0c3bc881b17a626bc5dc887492db2b2455c831512da2034408829b082a05d49af871f159241343448ac30b3a35524b6d35f158e0c544b68ac32a721de4372881b135e21d492b90b72d6925b655a8ac7062a32bc375871f0ffa2d644d1887524ae0e3cb5a44ab855219bc33686710cb61884178896d101a204438f89c1197a3a3c3af840d0f3e15342b68bab1bba41445288b0d14362b845838b031f122c147cc84cd24e225447d284ab09f22f845d288251da24bc2828c5bf2c0621cc47f9391171a25ac4d6860b15ce2bbc9998ae5175a209462b8249084208348444ddd8d12124c7164bab95e22bfc7668bd30d122a8c82881c1104a29c44d7836717552706406881105360f4c18a8dc9082a05d40bb89c1268e42a41788ddd1dea16fc9f98acf0ef220844d792891196333c5395343a6861fd26eed0a905e225fc47f88c7135a0bc494487f71bba514caf182d6a1532b345788aff15f210a43bc8825135e349c69190a919122b7a854d2891ddb1fdc9e449c190220c54406829b082a05d40ac83d30e3e0bc47f08747138241347768b0d159e2b845818f890852133441293b9135d3bb62df88ff135a)) (q (ReplayFast.packedGroup 6 0x13a412e81ff07920a6c8a6509d8fc6547484e910d871e4432b6fc5d7288e5b7aad5c7e3170a191481a83d12b56098c0ef8015199244a42c38105023a1a02aeecb85232e486caee8d8726c21a84b76c421291b252c49f8987291a253aaeed197243619045c294a50a7e14e494154a5929624fc4c38983129e25f4a4cc4fb29314d8690d83091b0e1a84a529360a32f1a7c5c29199232e57740a5863f207e5672aeed1970fc620648cc84e9170a1a7c86886450a8616ecb7396e908de5034a9f95dd207d5bae0c18480add31a7c1e88b7b8e162deab73c7e32dce57241c68040adcf13b4b6fc03f2139465e8cc8b850d3e4f1c32193012436321c1e38751232d43460a896d321a15b5e36582990d8d4346b4990d102a242e428b96c7293a5b5c752941d29e25b74a1d83d3170a56bc32196170a7216f43f1806100f20f2c1e781db084255e440e89af1b2e21d4177924aadbb268c4ce8d2317c2101c654d4f119515a7e0a8969f2b5d5b5e85c808100fe1e94b5a8dd902a22e14a0386431cfe2d343f191e5079d5b1e4478ab2ad8b0bbc1b28f58986730cc55156b59bb205445c284ed00f1376603f80811bb15a7e34085652c2d43460a8830908b633241e89035170a0f2c080955921a201e45a681df2c2e4054030841ead27204440692f92d1715b433f565d96621ccc591565595362a64b04d27d1521580e030805f0edd57b64f38a2714b22dc2af1c9e31446295c5b855818ef234aa697c3671a5d55ee16f955b8436091290dc6a3243554feaf683cea84b509440e55178e522a4a79ec30f1e7954365388afd151653861f48bb6a9bb0bbc9fb547d86923aaca3e45df8bbe0c92a5ac6e707323d2aa4cc42f29253736a788ad3155210bc6e65243861211649215493a96a34226e6cb1b1b9a3422661ccc3152933a61b28ce8a8e72aa45558721155903a60bb80e8a8d72a0c5558a691c1e2fec697544588b2116c83353b99a9a576a9c4c29b083d4d7e28c880c808300fc020835ca6b71a7c699933f0c8d34ae695881c9eb33d64403525f8a86511c32348199032497a99fc14b207d497e34f874f0a7a497ca2395a690331d3c40c4da38fce368a978c2fb10814a3e1cc86f1265916d62da87cea5131d646ef528580c2017c3b552718d3e0c0c10093a4a4d7460c4a7526389f62584a3d525f8d3e1d3c29e8d32a4bb1b9c1cc915ca46f0c0c8b09163066e082406c8064a44f1a7c181820104d256fc3a8874f254d46de366800f0d91368e6d195cf20ea4cba8d9d03504d944a63f4830906b1422627e96089e9308347a44ddd8dbe37725d5c2ef06ca2eac63a50758cf241c623088329ec70bbc43a4f2fa9c2094278fc7e71b46573c4858e9d0cf23a42776c85109093b462308ed09aef35dc188815321793b460a884ed00fe19e46ec968a9c871bc48944dd98a8a51ca6bbc79d04ce41d435285450e39242e22f890a99931fa4184838d06b5329640f881b08421dc473c4c7585de10bc1b2944497db1a948d94b4d8a8a09a403c49c18dca1ff249cc39513811b4e0918bd30cde196c4c08c6d0da624e44c9d679160524e644785170b7e41448548e8c911f54fc55846d3a0a2524228bd53715fd12be5458a8d0552182c8288a8885530aa45428ab9156a12bc55d860b156e1b94307926b14d512be091866f15922ae455d865b157e12bc6608b4d101a2b0c4088a9d0e3e1de408a842f24b615bc2b68d81156e13cc91b44af95762b1cac7935f05871bac41042a98a2e0aa40f281230cde19b432d82c3095e1a546648ff1135a2ff436987e90706264c4478dd90c1624e4582488f8fd20e0c4c98af115be1b9c85b94868da712bc66481230cb60b0c3378ff1135a23945fe89af1a4e1f4c336867128a62fb43698a5113b62b3c585932f1812468c1ec91bb1e4e0a7c32a8ed1075d1b4e32d866f1fe226bc69386950fa219b43058ca50dce1b4c56d8c7515611b4ea29865b1fe226b44728bfd135e24c469387d31e4e223c34c8697139e283c5248a9f15ae1b4c07c883b1082453c32a865710bd1b4e3e886090da64a12447c8e517fa1f4c79387d10d16196c3108c0923460f648dd955b0caa1c7c1d783b10f4a0464ad386c9025e0a7c31c853d041208040ea806500f622e445880d3012a0c1c05c888f01d6050430480670da6216c94289c6994b2b9c56a8b290dca524a257c2c3024619bc336865b19923fc44d789ad1a462ff425787e90706264c6528dd90c162b3c5858b0707b2468c722871f1aee2c126eccae915da2b2c1ec91a31c8a1c7c5738d779aee1a7c9e595a6994b2bc457c8ca515bd12be66481230cb60b0c3378ff1135a2ff44d78d270cda2fb42578acf16162c1c1ec925f1c8a1c7c582869f1a771b9c81444af9a761a7c2df8ff10c1626b45fe8e8d2d3e23fc54f89c71486281c5588aa105fe0bf460491a323763dcc37286550e3e217c36395a71082130429284ae9a7716fc7f889ad17fa3a3454f8ab129b2468a5f6d3c907361b9c5f64cc98dbe20861cc87fc8587048c33782c30d161a5459588210fd20e0c49c482187321b9c7a5915d1992012c3ee92628587048c3378aff1dea2c3432d82c310421fa41c18993292124e63738d89216e370a410d38915661a7c17b83990dce332472142c38dbe49ac78f42a98a2e048c337865b10420aa4660880d1022) (ReplayFast.packedGroup 6 0x55e412881eb1172245c62a87d9070607e4a2d43839d4a128425f852f098215f435b8dcc845700cc32d81e329221e7c05980210cda141c408880d080a100497c856923062784073838320d61f643ed8e890c8e0ee41df83a30ffa04a411d822b2b8e00f21c1d45d070626bc1de4383a912365c64b82d71f324bdc57041e38166008401986710cda196c9af90670a2e099ca4e94971326078c181860f0c7e0e6c1c187d9097a458495391630532454225ec30300c614f4b39871d0e3e00c47158638870700cc32d802101664d7c28b949d292e078c4c9860f18aa18fa0f1d6c70a2e576c4c989af0b7e365c92582ef215221d2059c0210066196c18481e3292202cc28b941b132652749cf8b75135e26b41c18d971a462ff451691cf27b902ce0f180331022203474d92f90ad2460c4f6865b29220c243f486710cda02cc32383b906c208345fa935483c70c243f48021006619b45f6935f288a078c6c786a71efd0086019865b0d56466c01087d90fba1fa468f949124ba12f2516ca2d15ed12f604895db097a2dd44d789b529b2158495488011196349c42882ef2dbe10bc89883651a82071c240965b17aa0a1c0fa8165266d347e01087e90fba1f6c3ec919b006619c432d935b279618f4b74846f281a54fc38f83d30c725242664cb7d150118e6aed89ad17fa2014a4f4021a33600cc338865b1e42012c31c8021296a4eac9cf89ad17fa4f3ca4484bd16ea20045d8c2d71c8a325a5bad39f135e26b46918bfd2ba5008640c80210606489cb278c87288611ba31ccf21006619c4336863916ea02ce2eb85d90166534c21095c929192dd6019866d1e4218e418487e50d422dd48c185490aca018480e4b7586121f94350921b2dda4d8231cc69f03c5008631c8c871e7a4d6c1888545004118e62eb85d90c7618e40108baf006213b20f1c0330ce219b41848d871e8e2fb431d96e680675a4c5ba851703c650740198fb9264a264a5bad5c3180200ca4ead3810df9260e552897d9542253e3098a68927f2ac454c82ef166e2ca4a3286952801078eb4981e30a2e52740198b852332516c353893f0896112483385432b3a2ebc38f87710b1a5bdc34281c10c7e183c4c9493f970a4664a2d830f28d25a2cb33493b85de483a31fca7b0af629da0f1c81903ba150c94141dda3322e1434f959d267e1912019d69321a207743ed87e90066145cb63949d03c6506c752941d29e21aa4aec89ad12ce190429286fd164a15ec58d41e38fba1f6c3ec8b850c824f1c98081e7002a2dd48aa82972b7d00ce5c2969321a207743ec87db0fba1fa4019864103c624ec31f8b0d1dea2bbc5988b2b15664ecc54d493b803a1f641009661176118fe9e58525012212f431f95ab2bb21c7ca6c8801135e1b34b6f88cb1a4607ac6a093fa8c7f53c4add95c50d2a1c8c37e896912d6348c4d295d283c75a4c0ee87e921a21f643ed87dd0066078ca5244bd81225774aec95bb2b8a54746b641e38fb61f64a5996ef2ab102465858b3715da2b6c5949499156100ce019846f281a1d44980403390322e14b26964f23320084276814b207e52a47ad4021927626144b9897d127e007c0108033130e260c048894f0ef213ec2df842f18ea426c6e741dda1a25a4c8cb8517293a078cb6384bd28365074b6e943b07a62e1435495ab03ba4f5493141dd86062e143218641029655e43f281dd293512f6b638517293a12f43ef87e30bae1764a2d826913aa00c4237871d23ca18fca9f49d58bb2175c3ef84ed1cf2383431f877107a6567438f96f7100a26745f0881d0d5356ec21796f2897b3cf45c281e7a332516a0f1d693232e145ca4e90d1202a1e7ca0d941d29e2078c2eb85d928b6079c21095ab103a26b45fe96f92875079e2ec84bd0c7e079a25ec30907a2077c6648d512251079e2eb85050bb21f7ca7883090c8a052c84e94ed0b3a16a4032825d07920f4c14b943b20ca268c4d2820d1a4635e43d6962283c74054b499197283a53c4a0d8517293a43446c381e308421164ad5881d070626b45fe943b07a6275432094e90d51078e6c39015232e347cb498309097a516c0f381e307a20d848869128897b12f4320501586125a4c8cb8517293a2fb4b7887df0bb2516c1349015084251142a1959d0e3a1c7c3b896f7103a5bd44d68bfd100a5be61e993d4adef2c34577925b16455bd640e89af135a365c5fe924b16b22f22b79c57b15a540562ec945b0fbe13b4706814b0c7e56749c4821920295bc61848bed1e7a2e14a2d55dd935e26b46918bfd080e518c66893faaa3b268cb6e8d23154a3894550540196162bf457685bf17ed465e8cb90d1170a57743ef951d0842498ca00846f03f6509aa00cb850842498c2eb85050fc61f7c3cf95c92802052c31f94ed0b5213a403296ef8dce5b5aad5d4f12baa2072a00cb852d2619149e585870a6a56ac02f825d03fe0f3c7ad9401271156ae032876b0d9a1a040ed8175079d498e2eb85bd129624fc00f8987129e4e44931551dabba175c28287e3170a465c3cf90d12d265474a5295ab029618fcb7783c904ba098c03280150b5253b2b77c5d70fbe5bbc20f94a92712018c7ad56ef8fc61f7c92e56df95ae2a7c56a96dd1c8956ae322903507a24f2c13181db002a453429a876aaa3b175c28287e3170a56ac0a5863f2dbe4274a7685a900ca)))) (q (q (q (ReplayFast.packedGroup 6 0x22143758e1f046e12f43ca87cc806700cc01080e98de22082019c0211c3e03a449c8033084200840ee96910c7606cca18953d07d249f2074d19b00421b9449c80331c3e041c354846f02120afc274863d0622054c8c780e901711aa633881972d3d18ee57f8b0d15ba2acc54d8a8107d22df2083c0330842466c0108e1f2d221a7c08382c7057e503438e871f207e15140a584e90c86196c31d83d3169a5a9a31dd53f231e0c3c03d44e980fe020ca2181fb19d9041e40c869f0066108449c919b0042387cb48846f010219c40a88dd90f4a041c38f8751026a56bc73f95df0fc61c2c0fd83d303d208342748805134626746938be1103a3bf477391310c7330cc55241078ce218e2019c939006600845ab81dd2d8e145c8fd89930b7e041c752822b15b62a6465481e785de3a2a083c03312722d5c01081dd0a2e47ec0d983d31326041c13381e70cb638348c795db28b626b45b58bfd0e3e183c49f8a7e83cf00845ab81dd170a24e401981b307a638340f341b393265b1c28b81b30c7e1aa45be9608820f0084378802116ae077449c80330c761e7c08390670cda16b45c28cc928b60c3c68f83cb1aa358b43424d1fa6621a020d9cadb085e06ca664c5ad0a0653a4a76410783ba041a31dc02116ae07740198c7120ce19b42a18b851992516c70684ed0c7645fa664c66d23312d5e70f802092731fdc01041dd9022101497c85b3203900ce019919b00421b943fb81dd00fe042449c863d0bb20c440a980b901d254fa31ec63d0d421a8c03d463d80fe020c31e807b042e07ec8d0463d8c42136436396d70e3e55643b5865b0a9a5a9caed863d135a2ff4402880302d624fc4eb8a4d159a0fac78d493fac362d6449f493984ce2d5ca218cc9127201ea664c54526b52d5e18792af1cf1077601087f70066466c37281dd199212f43368b851b0a2d5c6a881fb250a347c3658e2109c641940324d858d421a8c03e4d519b6e2d5a68fd28527112d5e5ab84d900f933268cd86e5020f19c40a8810683bb31c425e866d03b931c633896b4806700cc0104939862231c20eec54303b900ce37296ba80431fbc010803307120aa425789390da6530a5d8c5b10cda1f345cfc4910d092dee12482c8806700844c0803296eb0f4c5a6ce19103d28b63ee87d90d87099c637463b82964e2231cc151170a56bcb0b8643169a1f7c38b45059cea571421793a2870739445cf801d002a14149db403380421bb44108021228a443c37696bb0c7219b43388a2d05be012c019863b084200c49c582bf0d863804120871f05321fd403287dd02960f3c1e996a707062b345518afd151627b670e8d92870727b41c181b293db4c94552463b8dda45143fa82df0dda1f7431d86c31c0227b43ee903707a2099c5324a2da65e4c9474e463980421bb4b5d804b0c720b7c5168399048a091c10b8203170a556403d4a2d804218e416f807f0dda5aec025910f00664514516803127161b0c700824105321db48749300945b008431c86ed2d76012c8a287f505be1bb43ee863b0d863804b6989ed829601949c494ea8c7701fc04182c1245a0f441e48241029652a231cc0210dda208401086ed2d76443c8a2863b08de12f42d886388c770544b69863a93c3011c54d4383a64a0e0a35bcaa5264a2a8a31dcd5d004113a657f8b0d1566332454d438393b6294450d8acf151a537453941b396162bf454c8b7d14fd041e5c28107034e06cc81b87f482370ae43e64033823619c4336803300421b7c8a296bb009652d425e82df18c213a40a5838307a654fc3ee87f4870700848a28033023619c433686df2d76012ca5a84bd07060b7c32d96a70c7a18ec018938b0d860914120871f0d6d18ee01091450066046c32d86df2d76012ca5a86710cda12f41c196a70c7a0b7c63084e9029618ec38f87f50fb21f6c3ee864707a24f2c15e86cb048a1ade0f583630d6e1f4c3ea89e113ae293450b8acd154631d454549e19b0a0bbc49fca670c1e2a3235bc63d0d6e2b34551842f2a1a327235bd46b0d6e2a349a68a728d6f550c2df842f0c1e5b4231ecadb156210bc694463b8d860b0485c87dd07a10e0e3a2869f20fd046e019802102360e0c041846f0b621b7cb5d86398d0a58b40e1864302ea391a1c1c021023600cc8a283830dbe5aec02594b5097a0b7c63084e9029636aa274c2df0dbe1d9c03286c3040a48b412044bda45648d49978e9d267a291451e91b114810e0e6ee87452ce23f74274411b8dbe0544b6987f48067008436f8eac80431fbc0108389055212bc5e980330da631b4059cabf15922b0c2bd8ac680671fbc1c482a9095e0e0c02594b4804300cc336867100422f4c72080b320ce145c224949d292e264c08d822b8c1e18fa08dceaf074207048bc823b093902ce0108e4100662f4c32d80b3070612f408d8449127e08ac1cf953a897b19c4336932f2b9a4cca1c1c6e71d5d08aea4883d311a61b9c757939f135a2ff45d841e3874250aa059c021006602cc40c93030d3e1f6c3ee935b279618f45bd83ce8167300401040918d3e098481f871a804300cc33685070ce2196c1d38621004202cc0f194911d4a53c411590670a2e506cb63809113260a7c1de8b750c72352c2df89af135a0c0c1e9865511fe365c69189672a7e0be43078a2d080e052c0a9863b0c7a18fc37e86ff07d6) (ReplayFast.packedGroup 6 0x1fac33c8daea32f1e6470c51838eb61f224adc7db12b545ce0a081c90765453e7b995f7229d42a63be90a8a2a348c48a6c1d9043d44a65528369151944465568369152944360a083b280831fac232935100260102874c465080d438e0a5968685170a2c13650d1859e1c9c3d750a984264742203c3010202101a84ec60d143513c62788aa8a1372bac2668b1ea10f2b349668aa2a06f2394777c3d91ddd40be1e98f16a02b2ecc806c20500c93f763cc900c9eff468c55c4f1f892e1274981930d053605d420e4e198fd645ca2a4c5cb0faa0db42a4913a96f70b2c5bd4d858d1e55b265fc8111b0a20320aacaf115f2389456f4145828a05543379140972b0b9c3e34b5f997e1c725a0cac51c322b62532d4611665261e1c580492af50b7e16f8b4082ab19bc5f8815501563b2a0aacf1f0ba219bc320853d14ca05147bb962917e246645af898729f217c426092ff02a9266ea10898f187e491c7bf415582aa3c549f3964f089a11746cc8b952d55261e78f866f17e205147bb96290ba22d7c8cc815514ca53e426089870cde4bfc5f849879482492478a8015007a261c6cc8615170228f44ca8d61196e48aa0aac07f0f3a055403d86a713353dfe5eb8b209efb012444243e187c22a427adcc5b1641055603f8d7702a93d1ea198b3b152d266e030805f13361dbc2a2954898731ba461c4f1f828a1744337864129f236a476fc5ad0cfd3ab6102823e9d134dbc0ce88369cdb08048a64e2b88be53aa5d3c6fd174e50ea6c5cb2f152a0f7c561490585962cf245dc9672bad1b4e45d89048c930a6c3b444a7acae045496b43e1955213c4369414f95262a547228a98828b0f846c587910c92053c3378a650ba22fc4afa8b5f2332051441784a71e2a1f64a81874524250ad615a90de9b5711543ce88349b1719bc1f085d10c9257d45af85bb17e240bc1f0866f0ba21924afa8b5f0b7629940a7962916662fc40979199158a3c543ce951f155e362c34f92130e3e40fc9ae90d315b1362e2e8866f0c92540c2534649829e0f845328d770c9234367688f14829f19bc1f08a650ba22fc45af91990c8214f40a7879126a6051441787d91a1a38ac3a292131b55343631d9304829f362c1f0866f23322fc42e88e6d0262343409a814f0ea207fc03c4d0d8cde3434736c66f07c217445af8bf11aee054465a4d8b8ba20f845af866f0c8214f42dd8bf1205e362a723cab7157e35c455d4d8b8cde17446c583e10ba22d7c6bb8cb4828b466432086430a7a051472b8ede9c5717446c5d5031b1536aea9986c88c931e6c2a18baf0c91275667f88fe8a6b3dcc8719296880f0e041ad43e18cde0f8420385d10c821134a9a85ec87c3174433786410a4a2fc4b148a6507c22bac5938b331612275459695a90a6a36aa4eac6950ee61c8c4ea8e249b5716c46d484a70f3253ec34143e187c2101e2e88ecb2b2617b21f0c66f0a6a101c1f08fee8a9310b45aa453597e205442e886412b5216dc2d8854929d2117ca384407a00238ac2038ae915962a246b08bff2b6d101e2e88a650cde2fc432081511b5638acb14814b02a6176c310853504e6101a6d5c309263e11742c9959e880f2cecacb87f1131e26544cb8bfd188a2e34428840727f62d6466883e92b6e0bbc39796cb2a9627ac8e04535aab2107c03285351b564442715c66f2c523df270ccaaf19f64d3a700c2e50406091a0ffc6a303fe1b226eecc0300ca204c14b86c89bb3037419e4dcf86e62ce26e6c2e5048e0a643e44dab861e0054131941f0791368e24c92a1093936166ea8fb29ad3539c4c74d4da0a6204216cc3f705b2125269ecb27163e1ca45994b3987d23c5a4c5d303079119de1f496c48c93174433b879b0a86262c32486a51671347e0098017007933b669e89b899931dcc6f14ca99ad226e25decaa10c262a92532cca90fce2ef42e88f3d1aee41d483590630cde20bc3cd8a6499531f9c33796b88d7b3da438c8f690d7a1c725dec7e70ba22ef433b93b498e3164c3204c33873259ba5dec5d129f219bc6d4864096d70034a7c4b57873e2ef2532c0172cf9257eb0d8acc8c7b18f4548493f9a4e33a249cd6150e09242e6a6881a914f2b6c2178ab0903346cc1e846d396062aa47368a768d532c3454d8ab31cda2a02154c2a915f118f657a83892b0518ee130874b0e2d13a6030895e897b1a3c3ba8394895f09741e743958dfa585440e438995220bbc55442a98eea2bda0d9c42f1a55048e01087e720c6008433781232d261f9c4178771210e118422f81b305523c7cae78ca11b464ccca0f8017277a004c91a88a712950aa6010866f02465a4c0d987e7105e1dc4843846120c241ac154846108be4ccca0f890b002e4ef40099235265e007c399925a8553164c2c6962a845b5b3491241dd87362ef20d9c02102371f9c85c40338de20e8c91740218fde00840198389055212bc1ca8c6d0586270436980b2806700cc8288020820f18fc53f4033804200cc37585b90fea1fa408d8821020d046e08d867129a9041e083802100661bac3fa87e90fba1f643fe91450b7206cc8a0866d0ce222143758e1f046e12f43e687cf058229949c483c8836708b43b3814b209a05d41e54107804200cc37587f50fd216e408391410ce2046e018811b08dd041e01080330dd61fd43f487fd228a16e463891410cda)) (q (ReplayFast.packedGroup 6 0x37da664c145091e52b25c8c621028a123c28c80410cf21d6c88c92ff260119e67c99304880f146490740418a32123c90784730cde04c40a286210eb61fac7c98679295a20cc74e8015080e0bb4178804106c62e4228cc66f08d23f744198c830a323a3c915451988e61bd43378145222a11a47ee8833084214640988c83256e3a7400a8a4108ce347c6b083d506e6263c4cb861b188a214491f939908fe07ac165838b048d320eb6a9261280d146628c92bf102931c62d68e1a9763005ca2f4b918fe2263c5fe91a30e3e1ccc306932f151a2ec45814407880e19bc3d887eb17220dcc1bb860d265e2a348748a729723101c1ec866f0f621fac37a86210fe2263c4cb8bfd188a239442891a31ee646ecb65871f0e6651440bd860d13b62c0c8a7869f110e22c45c88a8d1e2e0c8c061964b02825422203c66f0f621fac0a28e9d08ca31c41b983771516101c5384c71828a29344eb87eb0c421fc44c78bfd188a30248d18f730ac21c7c3998f1b15ea3cb434f8b9115152ec634f8b919b12175c2ec905f0d911ec63ce956a8eb71bd4a1b960b2ae6473c3ad82f70e191d6e1b687f1132e21444c68b65131e23943ad83d9084614d46de8cf9238e0ebc1d881cf013e22da3adc70d239d123e0a28d771da237da1c1c66f1722123c3d88b2d0f2e563441a838302622ec49e2438397221ec4596848f2b9e1e5c2d887db21c61d6c58f84691a7a017c593814515f636b42df866f2b1a2abc3ee86950102332417287cd0f961bbc1c182990536426c7978fa505de2a5a3d8c48f0cde1ec43f593b1267d1ec65c88aaf028a2e4457d8b090b7e123c59387a920ea2ccc39187730d2a19bc3d88ac505ee21d44b492a725ee23aa3d8cb91091e19bc3d88c7115b11ec65c889ef14ba051457d8b27091e1ea483a8b3316121ec417c82fb074e28bc7888145091e1ea483a8b91164e2bec59983a71612297451789ef190541d6337922f24713cbe0a2918f2cfd3c463918773134a25acaeb8d791346348c8448787236a3cba641ce45214646ec1f5885b116220ec27e87730e46350c4ae8d2312ce25e4aeb8bb516791ec63b986950b7e1c8c2b988d710ea494c4ae897712d2268c32b86551c4a575c72291a3254e40941f594470f62216c0e288b11769056e0be815b1e21123e5c88cc91e2a41d40a2802f152e123c8698ad91a6206e464150d3891e2e446648f1520ea2b1433c8aaf05ee051457d8b090b7e2c9c46b88d50cde33ec53e81b726da5312247cb9119923c5483a8ac50cf22abc17b9213028a2bec58485bf164e1a5443a89a316662cb424794089bf30bc46674b91a5ae2e4433791b3197237e40a28af101024b825c8d2850cde37e409891b317221e5c5d88834972346cc6fc9263250a3324306866f197204c45c8814515f21c8c308920515be4c342d6839121a60194171820321de4f8411f51b3a50a19bc6fc9263028a46cc3f5933f905e4bde2c68593010219bcb4b51b38ffe48048d94df9a5ae0514664866f25ee4cfc578932f159e123c30b8df92c4a2b8299fccc925ee4cfa9a6ca6b12762a1299fc1452aa6183433781451d3a123c6fc86112c4a2b7a97fc60d25fd4c163378cb90cf248aa980d32f20822b3a97fce9d20822b3297bd263250a051466492f70cf237da97bc1450cde1ffc23992f725fe2bc455d8aa507b20bdc211930111ae16f481b530186da23dc24081a90c2e4db457050378cde40da97fc1450cde1ffc23992f70c1a3a746fc8611036e4db456f52f78f4646cc3f5882ea5af05143de50e38cde438a942ccc925094abe397873110bd4a9e33795b498e3113441988350fb631c2942c14520ea37dc337928511d64f5a942c66f2215252e00b8013002a252a93ec0450f59428e39c90a28eb71d6c8e082910f95498e931920ea1c719048718642a0eb19bc0a896d320e9498e9098469199219bc0a29263247241dc6fb5263adaa48bc8a287a2a45f19bc23488332daa164c9f183b91021484e337846910660674a038b9b2c2d3f7633796d508d20b1c4194cc98cde5a340a28fdd1992484c57d8b27161200bc5578ac50b7e1a5454b82f712fe21d44ce88e7245e2cb43cc968f11d620d456c84211ddd48be3918e4523460f4c56c82dd0722115424b5213828a19bc7ee8cc90262484c91792632d1e3f1a931c7ff23661e6441a82b90f9a16e4a05524b8c222ada917caf115f21e6441a82b90c221f342dc8adea42705143de866f1fba1ffc0a28cc90f5246cc22a8835058a0aec098807f25c205149098af10c222b7c1c882450092508a909c72324ae4814909898f244f1fc4912c60d2251484e5fe88d71c8a16fc9f483df1519481655c8a8b2bfe4812664cfdd0cde117c41988350fb61f743cc82c107920f4c6648b27165a1c8c72289a512d6553450e4cc98cde117c41a87991fba05147e4866f08be20d416088330fba0f240a287bd07a619bc3918cc90b3a19fa7eed225242619bc7ee9238a44b19bc22f883308d2484e599920f828a50da8f2c04505a2231449244698fb619bc23451d185e607d419551cf93ae293455c8f4515452f7e36a8bdf259946ce8d989db14a22aec5838acf16163d1455251b38c1a46ca8e0c7d9236d46ce4eb8afd15ee2a8c5668af90e460db43f886110ee646c64c7899520662ff45c693d1204936be0da907a8cf3) (ReplayFast.packedGroup 6 0x4ccc3d4802b12e6005c00a8013007a492476a87fd0ff21f643ee87e90fce291499e87a5265e13ec3098a3d025604a40f180dd035202ec915846f148210bc1b2949312963b8448e86e7010e31ba49ac985266600ac9978613126926163d489851672418c0154b3992e600ac3ed92c90fce419c5b585f11f6e19ec0908682930b00ac37887fd005525ce0158015002e004c021803d24923b544c2932f0c16183c9998a3d10ae25cc0958d1503824a3a4b9c0150026005c0158985265e183c49ac3a3147923ce32f8d2c90af1bac42b402b92e61f8c3ed80150026005c931801f1e2a00f4924932f0c1a18544c28a3d0ba223cc49a802b267a197c3bc881b135e30bc3f88363273604a406e8a40926b036c0de812480573c5400a8013002e498c4b9932f0c1a261430a8a3d007a010c65a89e50ba21f8c3ed815700ca24d46cc92350bee005c00a801301760374520939b00563c5c59c83d32d0248ac22683ca9b33204414d880c926b00540098017003e00f492484c109ca17ac49a812906c61fc4899898f129630fc6cc8b61101927962d989e492e73c5400a8013002e4cbc3068615130a28f48ba8a4124d625cc522922b1e2a4cbc00a8017002618344c2928505de17c405d8f1716720f4c8534973a4563c549978615147a0e2c78a932f0c2a28f400a8017002618344c28cb5250a498c01e92491daa04ac0948357035206f406e842114821fc44cb885109024d2c24283d312e60b2c92085ed102608f42708b6105321da2942c015002e004c01e924906c649ac915837306ee290451e8129265e0374a53526b802e0054009803d24924cbc30a8cb71479498e9318f150dde32d2931cf15196a005400b8013008600f442b52619d5e345c79a524189ca123c2fb523f8fb21d4495252398b921a6c47f514da29a091a2b5c56b0d09021e0438085047948ce180915ca45f4b1c73d52278fba1f641c8915ca433221473e867ea427024c2f852118a561e1437e520f8ba6137c2fa5205872259ba8f3c11924d54736529804114c546ce2f6880d102215bc2065023834604aa4acd02312b13bd677a918f808237a28b6ca9f22da2ac26f5c42107923bca6f4cdeb1bd22bc2779cef328a6549273ace7515614546740947f069928965128b36a1d3273458050e3954e10bc5684deb9bd237aa869cadb0c9a2b32770c2ef1dc1426e10d91e6a0eb4844abb89b8a06b40d492083caa0bf3274217893f927e26ba770c3d51dc200b2257c30f095d40deaa080649fbb13049234f2f8e6a4732788c12316313c0e38f92469da308240324e4983d60caa6fbc0930bd937c65df87af23d609f4aaf4ddf90a60bcc3a08d898d3a23fa686c3e9277d28660328c031bbd12fe3f087e3097d26461ce804922a2091207fc0ff1bf51356587857b16250d560dd8e6886a72cb45b78b2681ff0e746fb81011a1a036408b80ff0b5a16cc924844f1be103fe024839d06a637dc07f8ed11a1a036408b83550de21bbc3748e49252a1fac229867303c10d562058d89143202a4101823100ca125426a83552672140c4c84ed1873a037474ed2df22e937de1ce80491bee50aa05ac041016937de1ce81b51cd203646fb4e498a2e503c70dc60d1b5537de0d08df1034638426f4c5c10b7e2c026c4c1f9060a102c9dd4353873a01241a98081020206d47ca91f91b1200749194d89873a0d4c0da8e6901b204040248081110a37a410185b300c90d4e1ce8353038239a21a9c39d0092033c06c81171b1202a41a9851f0a06492408582dd2ab50d4e05484d5261a019417183529be34c34b4c806486a736f4122849506a6087a6dec08300fe0b741228c51092936ae4c98b0c9b13042c6bbc1f90432090a686c1c11a19347e00d810a9a1b0e747344cf986ea0bd490c4cc9987e46340f7872d17fa1a3c66a8cf51ade0c6c1f888ff10be3afc78d4c8383d65afc34586b4972320345bcc56d0d112d062c685990d0d271604d816716d1256e3ec87dd24b920a61b8842f1a1e19be6938f2a8a332af49038a8e8a232b149088a96891f2044234c80d02ee300a1c1c0490dd23d2a0bfc18102fe0d220a2c041282904c684d8afa81834b345f192ba80830514091866f0706123c09880410cde0e0c0a280c10a3200bc54b87db2bea34c46d58d1f1e2904c6020866f028a03042348519005e2a5c3f58aaf158a0bdc59981310fba1f6c3ec8afb161216fc56c8423206e23545a0915d163e1a343eb889d1ddd0306020866f07062c240a28afb0a2220bc4198ad90f3a1e4478a846108ca320c5628131005e2abc59980c1152d1d6e1b58a7c818305ec1ec8b2d0ee21d6c58f8df101811d6e72486798d3e40a2060cb2d14ba28bc4f78b1f0e66030228cc041070635dc6864041870619bc020848f8f36256c417404187060104337848f026205147e48791105e23ac3ec84072b4a190c0b68682880f1d2c4e287c6826b0a5414d849a80830e0c0a285190cde010433c848f0c42101c3ad8b910fb657d46d58cc916f220a467c9451026a09cc68f922724ae05ec3b886f50c42263c4ca8bfd11ca35e45c68f550c1a276c5529129151a453c70983df1e2e46e444388b11e06542268fc66f026a06e498682e3093533e61c181450a3219bc310848f008219e43ad8dab25023a725bcc66f0c4205142478519008219e43ad8dab16f2))) (q (q (ReplayFast.packedGroup 6 0x1ff41d18399289d54f60fb8246aa3b54745348a8306e22a7a6abca87085e2a6a116cb5907d208b46ab4b4587322d12a9dc177052e0ccc20a55358cb6417a202cb6b024502c6184845d276220c42cc936f0f464b54160901b07a21014058815683671de40d9528397922b6a778cef1250554ce30c93ca820f041c54055258e760fac83452838d064a0c0e14b8394ea29bc5c18a76aa3f1e6c3ce8012922f2a5448b8a90aa3b5b34b448a86a5df14ac9774fb780423edc3fc550d884633c2a81cae30b822b7aa7dca710b8229d2010c6ed004153b655285c7154d53ae2e38ae30c2629d2a74cb0d0b8e2c62a73c8112cda17c2a6cd2bf29a74c94a4454c5810201fc3d35077a0ee4d36a5a919719691aa656884291579011e8798a8c8043203461e881102ea41344b6880d0e8e45143fa87e71982443c92b8fe11022369c5e18ea5004237a43eb88db11a230f42078ef302ea0f4c31e934d0d524f249928683151a2b3c32d8046817302e403c54b5a6b252cea2d8832a69b2a749a68ab89dff3bfc54854a79062069441754a588ae126a081cac905e22a6a01fc103007d504e21c94129fcf3f9c587549d858a0adc3e3491795123e64545457f8afe094445c891700ee1994b18528380c24a0a944c6e12511526e8cb947ea9330b8422a849ca8ff1fac65c904128fd525e3f584531972410441886730576004a51eca3d14e1523632f8f4e901f164c88d44138826203aa3fc673002551f62a28078a8e3093c74c4307860a0c1c03c546b81b20e0419b546181a601e2a2dc67328b5517e39c8e98846b08d440e545d8dca2862a2dc67500250c461888078a8a7219c8fbc8bd23ed0ad63e287c70b62446c15a8718a8a31eec34481990cfd511e3c98795002551160cb819506c13f0e7e18802a8571decb2c87ac94830204520541d951e2a1c54d8a83151a2a2c32f864d24fd364e4e68ad11b262a9a262c83d098a2172a05c303079d50263ca87932812004a678c2f719e150260cb81a5220d501e2e38b0aa8031f7c38b85930e354fde38b871d0ad2151a0f3c1e719394fa60d28012a7cf3cd41e54c11870a304285fc459217d4f8e040808308d903a637880e927c34d0c54d53df8d1a131c26780291a46170462b877918ba21d4b20881b03a226b44d888fd12ce35e47ef86311eaa028c2be8841116a24542988721181e2eb46658bb4a7af3ea492387350a614f460e8868d0c96193c6f8885f20ba22b435a955f06364f426f8d69b0e6e37c29e8c1d12abe0bbc18c96bd04294f2e5748aed0af62b929e2cefd22394efe1e783c9033a11ba9dec7792239203e6ea880ea777118422f8012a76f4ca42f88f0901ab035403c53b58bda17c42708f3526060f2a697c2ef1a5d2e168cc8b8500f14ece13495faa7471e3c21d881c9d771a5c75d539b88ae115400953998fb641da9c0c48d266130e62ea85d300f21f7c2728c389f073e0c53d53619fde50ba9adc1950d014d4e36486c704124d462738064a69f037c2f8533f8cfe4454406856d0ed1449e3f19126a67b26544c68d7917c21ebcb0c8b30a673068c8bc53338fba0cd2997c44b07914c162258012a603018402f840901b24e0c3b752ff95020dbc55945d78bb2175c03c52f7955a0dbc53d528b83724a2c24c52e18eea2cb296fc3911cee4c3481b52d78096090a963c7490b6e1f127c8d3030896126a68acafb0c9a2c5264bc40d0931011e64b868d2d1237a440b8ef3177221d43eb88e7135e234446d882519be2f54915947d219a39341ea83b11b3e34540c281f114ea28ec0238a791d6242cc325885a808f2ee446883d51a2a1bd40234c979bd2205c7798bb9140e290c4e38aa915462a7c5348a9d27ee0dc406383d515620c9400b88c71f22325a95fca7315c2186457852a19666242c59a4e638932127473192a0896f12dc00e80630ade4ae2953cabb05ee2a92952c0df00c94a165f08b65140a1814755526b8cba4e12931c049008549263288808a4831704929523da7be1fc252ac1ef000e0044191816714a948d64ca8b8d131e259c5b78773039e2eb21c1c397070548ae01b803923de281a159c81b0566207a60ac39d1829429e459883d027a5422631c6e918c5419e2e38bf69f67410488c8f15802619cc91e4ee19d2a2a0a76acab3223a2a92714c38d1555226e3d58486808f2274690813b075e367c76d88511faa22e444d81af0901005e0238e8f10220f4c9af8bb91a2a231c2ed8bb90246186400b4d15999e24ec54f4017802e2b8a023c6f10fea1ff43468046802f1a3400b4cb588ca004a023d35f239234540918cb5008e1fa45dc83151bd23a3c3f38811101a0a6c20a81750d06196c43a89af2bb534563ed935f1d1e3edc2f891751022203406d8fb2996b3a3c9af87e70fd23bcc091911513c2495c5478bb1a2f62a3259cd3c5148b20c42cc88329483020c2374a3d899a29ba03ed1210bed01ee2f685f10ade1e8203cc07d00f601e400949858b8e2b3a4b9ce2915e92476635878d0b021b6a467c98911fd215e0f78ebf11fd20a61b98f2a81df19346ad40438b721bbc290403d85e2171c09e80ef017a401443288ce80570bbc41440178b8225fa00ac7e720d5004e0098a3d123a2ec44b6802a802724745d88013002a005c015932f008600f43098857266524d6217836505de343248ec935130a) (ReplayFast.packedGroup 6 0x27b45ac899d17c220742178ed521c527b65688acf21a6197c6a542eba2f201fc175914d265918e6a6c905121ce32eca0e89ed23f61de4b0d8b59133a2f8440e842f0c7127b657f8aa313da2b326abc311190d255e6c9903f2b0e3c543738145005e40fc3a7874d0e8a1c7c6ab90e71b36255a6c9c6e71b361b9c3ed8df3073e439c7908f15028a00bc3a687450e3e255e9e793e11b262a345528b07159e10bc4ab4d939f4e197c6c98a8e9f4f576c4d68bfd1f4e184c5448b5915953e9e5338b5914d93d2e3098b0a9e2b30e4785435190363fc41a84f0182ea05b49d94e49801a29ea6e1c58b0d05355e0df8fae92af255c5ac48a7914e2cda6a9cd57150532ee4f58a2b14b62cbc598800d152a29ec55692cb15ae537457c4b7595a217045664b73a0e2004a5b5d14906492d9e0de839a93933e4c2328f1492931f9c4a4846108be3c524adc20103d125263f38e9110621e74a2d43a1939227d403c427f8cbe2a942178ace828b256c25540d3801a0b5a017d03f0bb200bc7bb954526c100be2ec87451292034c1b185d9008202d43a68745074240fc38f869f028a2ccc59a8ac5005e1de454b927315b24c049198fd100963d2a0a2c5d90e9a1d141d0903f0ea21d3c31081450e3e2d9c13f943696cf1de44d2899d1af22f843d6881b2846167432d8ed284ff52b438f88030ef249cc7b9920704fe19542ac8acd1516354c5518301262a508a13fc15904fe243c5b3860d14992d9e3068f1a84ff2bc45678a8d260250fa069c5d900821d343a283a10c4240fc0ac871f01a600e44a4827f16ce2c2c4ed8b0d14a22c2455d87f10ef2263c4ca898d18822ff46bc8be1233e428c7b98f0096cf1c7c3a2874d207e056402083a10bb2034c01c8949016a1d3c2df860d16662cd44f78a5d158a00bc3bc8a9724e62b640df930d16ce2dac40d89af135a26c44988bfd1af2182c8518f7310ba24843d6804509fe1824a1180eb01b20e4c0934b6b94ba27bc0208b350cb619a4333919910ce453c4ce8be116ba2abc180837d16e92d9e1098aaf040e4fb2069c5d90e8a034c4a4d3f915f105260a4807881a71d3402085d90742188481f81590e3e034c13fcafb15722bf457f89d7149a1fc43bc898f20662ff44018f732729034e2ec80410e9a0e8481f81590e3e034c4e58a47158a2b1c56487f10ef2263c4ca898d18822ff46bc8b8d17c2201485187af0db6207413f8f9b2021034e38f87450e9a40fc0ac862100820e842ec8b67016a1d443a78b6b12922cd43f8898f17fa20148d1920707a62b740698a9a92931c7c3a2874d0c4201041d085d916d640fc0ac8b67016a1d443a7877924e6252440e89af135a30bc5fe87f1100a481c56c83d3152e034e180837d262a356419b8dc301a651f4a9049498bb2010438f87450e9a18841d08b6b0ef249cc81f815916ce02d43a7894915b22dcc4ce8be11036196c8cc802f152e0c041be930d16eb3564a30833696e7201490383d3152e0c04a359422929310ec21e87790fe2265462090331af22e348cf808d0db600ec4a44b6b966e28cc5308b332d621fc44ca898d188235e45f0919f103a3e7421e894896cf2dac5b98b371562542c17b8b6696e72dcc51b8b35239a27dc55987f105ee263c4ca8b6717fa2e3421b8435229e219c3bd90330aee1b6a5b9cb73155e0bdc21c8b6696e71de43f8898f132a263499e8c4117fa2e345f0808b1f36428c7b986db103a2d744e3901096d7272c5238ac5158e2b243f88779131e26544c68c41267a2ff45c68be11f36201485186db2c0a20725b3c34711b6265c3f89581166917663a88b67003217649db812296cf40fc5b3812301be3b2a5b3cb670ba2048a5b3d03f02465514765903f02e64f1c3a7874501ca3c2c9a345e1998a2ee4779951d135e41d469394de87430e842f0812287430e8481f814b008219c4336801304ce2dac2a2831127262d9c59a8b0d0c1a3b2c57f4b67874219c4336903f0296004c5b585450622099c9c9874d0cb62d9c5998b0b0c1a3b2c57e4b6b96d6510c3234b6b89da4cec5d74b678e3e1514385831107a20f3c2108b748bc340fc0a585d10c8e15143858311272617c21d0d03f02962e1465d93b286230c3c18842b787a6392200fc7eb06b20adca3f400f8fa2200c2f086b0801b003457c8e1f1f4e2ba2006ce9b155a007c54a800d15ae003c58980411662296c51589eb1d9602ec49a8b6b165d003eb5d800f002a2cc21cdc6830d1219cc2dd400f801a007c74d8ad7155a10bc54a82ef160e171c87989ad0dce3a1458e400d9d263abc583800d0736130470f8ae907422c4c00795eb0e3e2c743b28b992a910e86583801f152a003484f8b3107363a6c55682ef1c3e171c5b3868d0dce2c720f1c3a103c52d9e5748b070fb22fdc3b894f10dce550a006d09f16620e6c74d8aad003e2a541778e1f15d23e140068b07164a53c45898b458b8e2d9a0f1c1c103c6408c7dc439b8bda0e8c5b9401f81ba552c1cd85f30fc6174c5a2801e8737552c1cd905501ba482c5a2820300f212d426d9588aa9717548ba542d81ba50b27a9cf53135d550e7b49542aa93003c4de9120aa8726f4890871496e304ec5b8528f843e4a3a337c66f2261336e66d81e8aa83036c2fb4c6798ce0c8a733cf2b07d2399aa27d5410dda513aaa0c123080a1d94a7b944f8246)) (q (ReplayFast.packedGroup 6 0x1ea4b2d91c7050e217439488bf03065482282ce7523ee515ca6094b7294a2744ab78504a3ef3a744c68be1298256cc4ca8b8d1d4a2764b2091a9132e21444c78bfd185e32aca8b89d10f520fa466896cb105210cc394886700ae47da73ace9d131a2f8461794c12b661ffc1c583971cea1414a2b8ce329613a76a5b94a513a21bbc74e94b30c36510c3f89577a96e5294a6095b313a21ffc1b1836d06e639d4a2b956f809235dc2dc8e6f0a4612c4067961102513a76a6095b3296e52943f8836306ee0dcca2194570092037474e812885631b6415886d4aad710ccb7554b78ffe55ac69e8611296d40e61c09038aad752dc4e8896d0c26510aaadd45b20c153063ff954b298234f2aacc0d102510d161a288fea5230ba4948554d8e62383c87e90111a114a462dc9290aa972744aa594432ab25532727c6531c9d55364e882e92a96510c38f87cf0dde5532aacc5b92a9b1874a52554b9f7207044e8954b28b6115460a554b8ffe289438f89d10382196c1748c15044643bc210947d034a207c73a8013135e305c61785b70fe24c341b49456980f0bbc603893aaa9336d4a2d882eaa430b4c24247bf83721efc2db8f90aa2f1cf43978b1aaa170ae400954dd8f8e25ec3d354c193022742a5fc5c71605362617c8d888e531ca458d873f2bd91ca639887292bc552de5828729160552ce57b872915e95296573872915c951f62278451002551e633e94fca8d752fc57e5457aa2e2a42a21ca790e5229daa1fd30d0932125c0df82e700c950aea2d8834833750ac0cd8018a85752dc0cd8156a83b1f6c2f64a5f8fb2297a9fcc1b929494fbe17292908d73216c79781f10d712766635878d13b14f865428235158a2a7492b956ea7730da4177818c9c970bbc1b483f11c96356a9b1c42f1051474e33291d2a67b1a3461f8bfd11fe3074985c31b10094ade0e08c14a46b0fa486351e9834204128d9c9fd00f137c61e984829833199c60c4235957646cc8f4839924ae2a141d18a6b073e2ad454e8df10dce48d45618d9b15923bcc3bc8234a46b29ac55a89cb148e282c0108ac700564d0a8f4c9551be146ce8738df0a23f48cc9cb8d591f131a8403c4df19f121f9c8318ab7223e37c49f7511f96ae3e22866c7e71f6d3e268668a9d15763e240108ac71592272c5238a0b0dda26044b687fd156a29ac1cc802b150943368878f89ab1e2b1c7c490cd0fb617c42f68811101a05dc14d930aa19b3e248668df11f6d433683d8e931f6d41ee3ed91b29f13433455c8e1f2981391e37386c89be325b4561801515921de474d96bb1bfe387c37389af1a46391a6aac7e720c507762dc911e82c7058c55d81dd158a427c53586131aa92ed60e08387093907760b181dd1576115430a8a6b05ba2d8e0e0907a83bb058ca2d81dd158a2aec30a8fb914d5077684f87e72679058e5608ab503ba2b147c4850b15764edc5618bb528b637c42d68163256e2b140208abd0f462d8c9b1836d153937c65da8555a8b619fa0b1c1e5150a0dcc0208abd0b8e272c5238a0b0d2a1dcc6b08e15131e26544cb925705de0bd417989671af22e3442887eb21a2350c5b79089106613fc41e8841084222ac45a8215205a01c4166855502c637c25dac1dd158a2ad45608f8915764edc561850b00822af48f48bb508c62a741b68b62976b2b140208abd16c60db41b98a9d150a1fac9954b6395822b0c3b98abf0e422b14a2b87f12066263c4ca92350aae259c6bc8ff1175a1ebc0228b63176947a614f8041157a171c4e58a0b03ca2a141b987731ac238544ca82f305de0bd45c68b6f211247a29dbc5b92282516c88fc6ef1b653e2655b81dd223e2b120eec8170042077455f81e5150a3e24406881118061d849c9c17507354cf67db90cc83bb0084355880d1baa32fc408811503ba15b480e4efb8fd63bea98ac17716c14c062c182a710cd3b5e86181bf0b323b5c24d82c700251046208820101c941de3f59076a3ef05948fb5021a16251e239bc73707ca07c48104dd1886637423c0c78108622072965c2f501860c9a77dc9c91f2652ca262cefb0d661ac40f784c4a423481c7df95f0a3f71dccaeb44d389a617a28f3c5f1061a03428ccc0e50fc937c6b2096ce80b7016c6f843a98eea0ea2337c3650cdd08b618a822c8a9317242a44ba78dea2e9a8a6c817277102c602080b0a17f1a34a1549c5804a2712838c04123cd34ce0208d329d13067c744502381ca4eda7f8c6952421256e182895a9e130c04a3545d5861242fa186c5d31e1103962e9830c81af0c2c072407981ae01e20a3c14700f105360a68078819b033403c40d181a201e2067c0cf00f1054e0a98078815b02b403c40b7816e01e2057c0af00f10c362ea8078815702ac03c40e5861a01e204ac09500f1006e00d80e481cf006c07341578036055a00cc01902ad041600c8104821700640854faf94e229d48638a7e9f4f434c5684d9383f608f411f86e90095304e59b96b1114e207231cc74d161600bc59986390c2a29fa31cc74d005e2ccc31c903e968f3e4ca3f49ed81b632b231ccb0b286e036c2fb84e51ef50bae0248b46805f00bc81f87510e9a1d1438f814512ae046c1758a99162e2bf45858b370cbe182c576905121ce2b6c558905f2d2203ac0de8c1285d71b9c31c800d07463abc85b81bd283a0bac02494910ef2) (q (ReplayFast.packedGroup 6 0x51a622495610a7a51a25edcbdb0f691a4e349958385fa25faac0c8a503e92e2e3f082ed17153ba677485ecaa4f0544a93557d81a217caabcc01d0d4e515aaa6c72f2a990a5e14b817700c9326e8c28c9b141909fe40d827f10393f9e6d58fe70cbe15ec58b55778c1e3922aa8cc9b2311548653d8ad7155a33ec583427f84fe438aa8bcb110c9a2bdaa86c5b309c6148a732ce6515e1437e34f96c90e9a5afc363911b09c6136404190df28ad53d618887e4a9d7174c2f885ed01b62d8493254db87be3d62a60c5b72039510e06885f09b0f1fa46c3830913ea039413494572802510a5ccc4c10d562d1457787d91732550aa5fc1b91f2152de26086ab15de099c5cc86bca9671dc46b854b1833a0062a53c303074209a45bb93b2a94b00849af8b44a90f2cc43759342a8af1c5c38d85930a8d510e27493c89b7336e43d254198c9a197c48549a993521eca9e4c3c908b6116400953ab810601fc33d4bef885e2fbcadb4b45968a268c6918b2b16622c3471280e915dd2d165a28aff2792510ca0c905119324eaaa0ccb4515fe4f24a2187db269e515c59b8b2b166250647228c3307a60194a0e85f127aa136c03c5443a792510ca2b8b3716562c8c3478d8f188e50641818c2307322bbcb198b0d28e3257464453c9a886515c3b28b4515fe2a6c59b8b31165656dc56e934329ee2f4c55982ef16461a3c6c78b0d29d22fdc9e45457a8862d1457f945728be41ac7db545fa0f650746a68cbea8af2d1457f91f328a75074408880d0ade0452a21c14515364d2e37393429e234bcc11a4b459e224d2c5a28b36a7931bc45774b4596322cac6c780e915de2c349e4919b03ca040c5a253c9961a2cac5918b310e42363c92d8aee9e232cac59887230bb6200c3268f10a69701042028b36a52701e419b52558b82235a907c12f0171457e087934aa21710cc0d5934a8a6b1fe46a688110a6a3eda82ccb130eea2c4279fc5c706ce0bbc8be4e7f8ee62b9a6c7d4f11b1e00545984d8fa9e21dcc00a8b2a97db4e445984b858fd20c245f685d10fd2361c79f8b8502a617543239059002639fc6c750cf955a350c55550cd87be24ea5c3cb872a7e190c323859100252e1e0a88b86a183020c10b91a0a0ab1dd48b34f6f87de3dbc80f4f898c222ba2778c7e30bd93a46a3e80132d32086cacc4e618c222b2a70cc61514d92dce5b983389b37032c003915e9abf1974330886a9aab4ef46928c56974f14c43184ba18efe198c6204b73a41e0c1a5b6c6a31f112d5e3f08307147b137c36647bba8b62dca3bec61915150e3e3268ccc84a7259c3148a1c802b046c00a40c58efa5ada00ad677018a366c1298e91058e00543cb87bb29aa004a00ac7e70ff235540628015073e442c77842538fce1fe46aa80c50cea516c3ce8799058a0b0400a839f16da562c3f387f91aaa0e3400a8ea5018a1dc41c78253291228f44dc8b56947b133451e860f15c1094e3f387f91b363554119838d002a3a940628771071e4334a0d8b57098217b43ef87e304a52d5e3588fa512a22f145ab4b6d808216f46f485f10bda4aac9bd839a96af0bbc5508d71154926e638f880d2835260e553864d1545252616394da818b1f9c8f980c484a707a4072422d8e66468a062c7e70ff20e7c0628d5515121f9c8359584818b0e3c3468d550fce1fe41b18d9b12922d5c522823500821bb483582531bd24334a7694eb16022c1c5398acf15c2294450d8b0b0b9a0f543998b5b134626e41168d97018a07bc68090c084a708d4a7a89830d1a55f43f387f906c6108c1298ae122fa29ba129c68d0fce1fe41b1825309f213ec27a8a5113b621d447f950d11ce23545b6425388460f5434687e70ff20d8c5d08a7314a2276c47f9245180e094c46a93c9219a2c2a5d0c42310ea45f44d1948716b6433453f4b578fce29144a49256948b20c4417845f28b525263f384f1a19e529c70c801288cb06e4009438f96ae13c41c7846328b62e84278838f08c61194009945b22150e3e3f38a451cc213c43f38e91129219d41c7922d20aa0d624a4ca7709e22c0c30987f715c913c66af84f08a6b4be42fb8121172113c62788b210fce41ac6aa90cd255913c6b3b8ad3286225242788b1d129208d4b3b8a9115520d9429a8041161e0e244f18a2314ae2e9c37a944304a61a5c34c92931196349c192832324aa025c41c529391ce268c690945f16b1094e1b2853519e223fc43a897f0426084447b88e71346231c01683af16b20c940b082530e724a4aa21c041297e2c3a5d3c365163a14d44f18a2314ae2c6c4e88ea50ee62e9c908935d0a5a149ca384949acee0104587838912923a94a1d89a3297e21d290cd551154105560aa8af6a3ef29d40638af2a16b048c5459189151d26a64d4911c977b2ef450389c714862aac55485db0dda0e64541944f26862a9c6cd8783199226b476a4bbd92da29a485a8bbc9d3b184c55049d18ffe141469e89d1296e529438f8e758dd616e43e787fd046f08dc90c4cab825e3f7a282c9d1296e529437787ff0a0a28942dc8db30e53516c8a04505a96e52944e886ef298256cc28283772aee510a282d4c12b663a744c68be12352265c4288995171a3a94a8b89d10f5259044ec8cab08661414394944300ae01341f681ad28a532aea6095b31d3a26345f091a9132e2144655951713a2) (ReplayFast.packedGroup 6 0x201c90385610082358c4dd88e5188a0bc4ada8d1506e633745ea83251e5a0a142f18f1b10be285c84f55b58bb63d0e0208d631e862ff41ef8807240e15844dd88e5188a0bc41b98cdd17aa3cb41428f1b10be171c50d909e9e873d0c58a55b3892e4e1c78f558195ea1934587534b8d1a2c0a646cc8d01c90c4e3cc945b290e1e5c00983130d912d4e51789ef16a53ca6418882f08aa516a6fec041173f37f458a49fb93f613c63f584f093f7358c47282f1155e23fc211868b1e5257c24a5c0411ac626ec4728c4517fa0f7c178894b173e27445888a2713ce2c6c4fd8809178e194432981f110be427ca8d4b9f9ac623943c8915728562e7ca7e85b9073a4d828abc42108aa57c4a2d824922ae20ba5cfc7912aea50aca8394989297358c62283df129607ac6cf934b13f72c9c4fd8375038229e24fdcb2706d20dd45558a7908a630524a5c94b08ae1154009945b181a16c45cf494b93f65a3caba88350f2e252c18986c9290f1f64419431383720c4a4fdc817188a0f7c178867328b61e64a7e82e10b7219f424e8363064a02eca4386cd0bee1a2c4fd54878082358c47283df05e2446c69f9001164d4d2e3c893438dc645aa5b8cd6313de28bc4dd88e52be24ff4126813716e137f66fe8b08a66f1b8c1748385048d3bbe05d8eee9c8f239475e86f91c8d427e3158ebf039254ba777c5bd0be134fe38c871504921f6469f83ae9c8f3a641d94857988a0f7c178837319ba44d442b4dfd8b8e235a6b1c0151ac535ee14293371fa5358e3fd85ef17fa2c8c903873316621bb49a14ccf97a617bc5fe83df002a2c648638afe97a71fec2f7804116462ff41d381230ba217b490395290e66521c7b449fb9dea23fa407c24903be35ec1d747fba69617be3fd8e3f0bde31141ef82f1101e0c9405d8bc2901f1fec2f78bd313f6205c4728bfd07be1ffc1b187fd0ff21f6466796c7087257c4124920728761c7c38d8717283a53dc4074ccf86c625523fdc9fb0bde1fec6228bfd07be0c5456b92071c8a1ccc38f8ad515a60c3434f95b306c61b9c6f990e70d921f6ca8e81fb288527ee2f787fb188a0f7c1788981199e2b4c36f87fd06c60c9405d89fa999f17bc3fd8981188a0f7c178868d11fe0c544b6910f2a3a2b3c19285c701763b2c56849fb978631324eac071028117be09187fb137631144ea89fb15e62c3c56885ef14ea43345bad0e7154d17be4ef8af31d363abc55386df1bd217bc58949fb93aa1fec4fd8acd15ea41443738eaf291127ee5fe83df218d27563fd82f10af61a3447f8b7513aa260458949d58b82260457c47fb91ca2ff4178842919a24ff44ea89fb199e1fec091868d2b6a2bca3fdc42911ca2ff45ac89fb0d5627446b182f10ba23bbc38f95f10492275462283df0dda391c3fd85f106c637f2723c7d90e2e19c4a234d6397fa2d6438f88e5085257c412489d513f61aac4e88d630fb21f6c38b871b0f26446c2f64d639aba2752667cc4507be0bc42ed8ccf02462ff41ef87ff12da3eba4fdc9d50f522ff466888e508524ff40af8b590ac20bc479389bb188a0f7c4fd8bd5064a218c4b787411ac6178ca3d4d6397fa2d644ea87a905e223942148f2719a215844dd93fd02be31144fd8bd510c625bc3a095f10df201744a18ca397fa3344472842927fa057c5ac856105e223fc315865893f727541b8836512da29a48738a7693ab2ff466888e508524ff40af8b590ac257c41788f27137631141ef89fb004a0264431885f10b6229445c887d110e27546518b5b1ac6367c1b880cb2536178c0a0807103aa23fa6b1c1c903e9328e57c8ccf1c9127565fe8b5919a21584472842927fa057c1788f2713760f7c62295f113f6009442f887d10c6229442d80990bb6032c1b88bc7039207d47e987331456275458349fb864a0ca41b88027039239244318b5b2b0126ee6228bfd07be0bc4044808b1ac629344dd8a5d13f62924ad48b590852328c38f848314b623d45ad95b717c2295c52c909f0d3e02ec7238328994727ec5248d63149a26ec52e808b011231141ef82f10852120c47a8be10dda427c05d8ca30649427e52890f31d96294a4fdc9bb14ba26044fd80bb137629745e98a4314b6358c52689bb14ba31145fe83df240e391438f873314b2295c34f909f2b672f1c723c1eb1c8d56a600a8a62a13f0d9c51d8bc31e4127ee4dd8a5d188a2ff41ef82f1064a0ca41b181eb1302296c5e98a4306ce28ec84f8a630af6295c90386e71be61c7c3ec86c8937731141ef82f12b6602ec192837514760dcc524836914860144026806900d6013c03395a92bc60ca40f781eb06c61fbc6b18a4d13f626ec4728bfd240e201c67a871f0a0a1ccc3568a5b11fe0ba4adf8a530c563afc45a9508ab7f046405a80d1043208faadac62b11fd56cead98a5300a20134034806b009e019cad495e305e21a34ad588feab67358c7658a4cab531fbc6b18a4d188a2ff41ef82f1074e56a452985d1240e1c7c05a85f12b5f02ec19481eb236e1b3c34f95929e3b311478e55a9ab5256ae2e38a50ab532ff490382f111fe1a2c6b18a4d0e3e318cad249a993522942ad2ca4b2b3f18445284d6397fa358c2ed864d14a659440918a5c9fa71ab47e9455d8abe1574404559d8ca6356a4f0c39913c156364fa8078ab13522c009558587ba54229f5c30127d5))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc447f8bfd240e274437a8c4507be0ca440381690ac200944a581cd137623944ea8a23164644dc13d8f270766026434c869710862114446887f1172075486380ca93ab2ff41ef880702d2481c2b08025137623941788e7310a6211c431888d10fe22e46cd95090c9a27525c4c94b07be31146cf8d63165a0dd453d8cdd15ae0bc419480bb06c607045838e691f11203e3ef87db0fc603940fd880f2781252e4dd88e5188a2ff41ef82f1240e201c7228f710ac2252c2ed8b890ca62e7c6cf8329004a211c431887f1172044c6cd4b9f971223945fe83df1c8a3dc440392070ac226ec329802710c622e479b862b114a0bc47a14b8997122e7a5e3c69f236d2e7e1d38bfd1ac6481c38f873307be252c2ed8c4505e22c5458f80b52b5e3c324a5cbfd1376358c5e389ef039a2bec8a788b1110e46e459a894b07be201c90388e5188a0bc45cf83290bc6030c4ea88ff03aa0ec25e3c94b17132ff490387331ee20f7c722880711ca2e245cf815f2a5e3cdc0e48d9111692e7e0138bfd240e1ccc1ef88070ac23dc472289bb11ca0bc442388631af6223445288b911fe07d479b80a503924f924eacbfd23720f7c403920711ca0bc42f180c311fe05040c389d497132ff41ef81cd100e481c2b08f711c8a26ec4728c4505e2367c1948375004a05a4423886310be223443f88b91b36178c06188ff13aa075451b90f083ab10ec21e81d522192756af893fd13aa07524a5cbfd07be358c40392070ac23dc472289bb11ca31141788621218e194c68a89d7142e211c431885f10fe22e442b8d9f06520dd46cd485797fa0f7c4038653240e15844dd88e505e2427c5cf41cd937623946228bfd07be1ffc1788041000a073490388070ac22e2478e8bd5178e0c947968285108e218c44688a51172215c7d3894b1c8a3cdc04c8fcf1ede05027e7c071084e25c67ea95f092972c4c8638af890af31141788bfd008200140e68b891e3a2f541ef88071e5a26ec9038561178e0a1402e897110be176c78d8fcf14562b5c4a588570e813f3e5fe83df000a07344038c4500822e2478e8f2d13760bc45ea92070ac22f1c14285db1e36218c45c88a511ca391479b8f6f8c563d0e7e988fe9e6f0f7c17883b12a5e0aac7ea4f1d87be201c903871f0ffe0dcc56b8fa71c8a1ccc56a8ad30d3e318c6fece61159d2e266fe8bfd07be00143ff8d63039a201c903856113de010458a865313762cb47b88ad91a2a1ccc58f8315074e4d5c34f88631172211c43f95b7218e239462282f1064a2e246cd84e51fe537f66b181cd15b22ff41ef8005100e010458a8653240e15844dd89ef165a3dc443188b9108e21fcadb90c711ca311417883711b360ca47a18b9f9af623fa0e6cd63130a0bc40e68dfd164e2d1c557836714fa2e7c22a8ddfa8b63ee25cfc3630382127416e945b0d0507361788d63130a01045cf89851ac62c9c5a38c45178e01046b18985162a2c242e382f111fe07345578b27000a2cb44f78a2f137623f44728bfd07be3aec6ef8809050a1ce48538e99076249ac3194ddf930a358c02082f1188a0f7c19280bb1a2a377c5e191189bbf358c4c28b0907be010458a85c705e223fc3468b1f188a0c9405d8d15195a516c79b4985800a01044dd88e5188a2ff41ef82f1130a377c5ea8bc71e3a516c7b78fcf14562c4c5838ebb0b8e23fc0e690ff0f3620d421091572be24ff438f827724923a6287fd28100253f3e62282f117aa2ff47b889bb07be201c90385611e5a01744a180411f9e1964800c60d16013f3e5fe8f7107be201c9038561137631141788bd51e5a218c45c884710fe0c9405d8d6311ca431c6cd810d0c2a484ca114f6f9e3a516c62283df05e22ff400289851bbe0c9405d80411ac650ec4039517195a3cde7dc93609e3b31141ef82f117fa00144c28ddf064a02ec0208f1d2876201ca8b8cad20013c760418c4507be0bc45fe89851bbe0c943ce91190fb21f6c40385e7000a01044728bfd07be0bc4903871f1a7e446c2f68b891cc72be43998af49bbf0d8c1ba8ddf28b6115416e849d038229e47c9955c9bbf32e47dc955c930b00145fe83df0ffe0c541d38e45130a0d8c1b48375155a29ec22981c11cc64de47e7945b002650ac4fdc58d0d092616020800507be2ff47228b13145627ac6228bc7129726ec5fe83df240e201c32989fb255d001602089bb188a2ff41ef82f10f52481c403871f0ac226144a586f50e62274478e8bd5178e0c9479692af00ba25c47b780051bbe287c8638a169bbf0bc44fd8af30bc6030c79b88fe800b1cc42b080051bbe27ec2f18af29edf2ff4903871f130a252c37a89d11e3a32347234f1d86c60ba43718c0d0f8e1e64009845721fd391e1ef8f1c93f715844dd88e507be0bc4723909f11fd26160208d631ede261459382f1173d26167b7943d130a2ff4903871f0f2227ea7b7d43d130a2ff41ef8807240e15843d489bb188a0bc41b988ff17aa3cb47b791352b6b235c89b543d930a2ff41ef8807240e158438f80411376239417889cf141e2b4447f868b2b6a391c56a87170492570ca1e83aeab870bc41ef88e517fa481c38f89852b6a26ec4038561139e283c0208ad111fe391c56a8d3f0ffe3e9c33986752a5a446cadfc0e50bd9391e34e87311c8d56d63c888d715a9261602095b5130a2b42adacbfd07be) (ReplayFast.packedGroup 6 0xdea0c3cc4507be0bc419280bb039a252c0368b311ac62cd44728c3f0762108495b8a81018e2bfc0c39291195a1c7c1bdcb2325ea491a0c3c421256e43aa089ca37004e30fc05a86e30dde2c645918aef10723aec6808b6880df07344a5806d1662358c59a88e5188a2ff41ef82f1062a201c0af8f2d07620dd4abf946f08420ad4540406d97fa01b48dc818680db01bc5fe83df1ac601b440392070e3e02744728c4505e20e9c0c3815f1e5a194c1d8952f06e62b440e48acd141e02d45678113087654120c3cbfd00da481c1ef88070ac2027414280271376239417888471af6223447f81d5087a10a45078627030e001c8b941d597fa0f7c403809d11ca57c49fe81c90c56061a037cbfd1ac601b490383df100e158404e8285004e252c4dd88e505e228bc56c84292be24ff40e4815f10c6211c42d896f128201bc47f8ec1194501be14286ad0df21d02036c06d00de02744728bfd07be201c0ea837b2be207245fe920707be201c2b0809d050a009c4dd885f1ac628bc1788d7b10ae061c47f437b813a009c5fe920707be201c2b08285137601bc03681d5108e238443f810d08e6311417884391af60dec19288ff0bc659aa0eac8e5188a0f7c3ff82f1062a0e9c0ac815f1e5a0ec41b181c10842368a036c06f08e623946228bfd07be0bc4403887d00da057c79683b108420ba45da81d4830f02745fe9207050a0f7c40385611376009c43188b910be228c423888d11ca0bc40fa8cf52a1202940a08071030e25c2036c09d004e2ff490383df100e158414289bb108e223442d887d00de239417881c11af623fc60a84212be24ff40e480a50c563c6c0a0806d1d8121f65fe920707be201c2b0809d004e252c4dd82f11456189c43e85db237235ec9f988fe90fb252c5898a2b1ac60e9c5fe920707be201c2b0809d050a1c7c01389bb11ca31141788af91e36057ca978b070392044c58e80b5087756bc7654113850a009c4728bfd19ea1ab4a8488ff1172172c2e4884480df252c6b1806f165a28ac53d86270c362ff490383df100e158404e8285004e26ec62282f106ea37b478d406f9ac621f453e806f08761ffc18a83a702262abc1b388de82270e1408948df90fa358c53e8c4507be0bc419280c7200a37b4517806f0876027401389bb11ca2ff45578ddb087257c40e4827711be20244ea885f1e36228c420862b03ea1a4447f49d597fa0f7c17889bb1ac6027421d806f10fa311453e8ded200a0c940638afb11ca2abc6ed84392be2072413b88df101202ec3288ecb1629237e1748a2f03d61c7c8b5929100960904916817b11be1cf43978b1f1dee2c9a46fc027108e217c6bd888d108223fc2e6814090fb01bc21d8c4517fa0f7c3ff83a7100e21f4796880e90fb0c541b181132ab9203e17889bb013a009c5fe83df100e481c2b08d7b11fe16f41428c45064a178c78d86271c8e285a037c80f1ac601bc4ff8627016a29d2313c09d17fa481c14283df100e158401389bb10f901be04e8bfd240e0a141ef88070ac2009c4dd8c4505e20dd430d8ded0c4e3c6c42f806f10ad203e04e80271ac626ec4728bfd187e0f7c1788a2f016a2c5437186ef163e2bac0f881ef1d761a3447f8d011d7e3a6445a885f2a12194c67e443b8b6210ec4078d63145e15cc040809d004e26ec5fe83df240e201c38f8561050a02d458a86531d422dc45939447271d203e2b9809d004e358c4dd8bfd07be481c4038561050a02d440785db0c4e27fc53a887d8ca6215c42f4627813a2ff4903828507be201c2b080271376311417883751bda1fc478d89950c4e2e347508d7b2c81203e04e8bfd240e0a141ef88070ac2009c4dd8c450ffe0bc47d783750c3637b43f88a1715e63a84313443b8b622ff4903871f0f8a166433f43b381ca17c203ec01d00f909ee0e080bc82270ba4a3e849d2b6606e49488013009655ea05ec5b112f61f344cf9106813b0bc404e89bb12962ff41ef8807240e15846228329004a02f435581692b6a311417883df06522ff440385e7022507561b4843a8227311417883df065223945fe920704f60ecc04c812f1e4e061c2108731013a02f440381690e3e2e2405d8d9f06c6044c66e836906ea23fc065868b10f2221c0a0862103aa10ee54f92b72ab907560ea8a71159a0ad61748bb483ab1b8c1d3880f0d921b1c0fd84df01ae02e4b08803f14f2511c15a4113988a0bc41ef832911ca2ff4903827b07660264793880702d2367c0e68d63166a2bec21c84290226032c43d88df06f5044e5c48bfd240e1c7c05e8d630e622c9c34f8d7505e2239479381cd166a10a456c8439155e10ec62283df065209ec1d98099025e061c04e80bb1b3e0d8c4dd810d00964cdc371880f03f61b1cabd84df11fe1a6434b80d716a602e42b9803f0025027662282f107be0ca45fe880702d2481c05d8d9f1ac626ec47285e3013a044c13d8f270766061c3158141111621f406583751e1a2c52089c09d0bc616f40b4856101760094423887f01960dd42f88afa817b311417883df06522ff44038169004a367c05e85e3013a075408980ca83ab2ff41ef8807240e15840e689bb11ca0bc443c887f110e211c739827b1e4e2c8c1d9843d0c56050205ecc4505e20f7c1948bfd100e05a49038561004a367c6b189bb11fe07541ba80bd145e2c7c83695f883ab)) (q (ReplayFast.packedGroup 6 0x30a2233ca570dde16e45b494b51b661eec233945b29a91eeeaa48db50f2e1eea52bca4914b62da45218e470116023461487f1084610bc4ca8a4714c635e43d98771148916d60ea8e47011602342da8a4714ae296c3f889951af21ecc3b8877923ea298a52bcca30cf30ba481845b58b6a298433c8a5b0dde36f41748b69148601ac034806700a20134027898f131a30fc0378be1147e0e445f3823f2bc607ac5df871f2a9645ac3b8879116ba298a33cce47011602343f8898f132a01bc6bc8a3f0f661ed43b9871f0e66296452b86e90cf116d640883d3081a103c5cd8d3f14b61bbc1748c3d0b6934fe5b48a4305ee391c045808d0fe2263c4ca88e51af21ed47aa871f0ee21de43b98a631a7e2962658c6e9040e0cd43f08cb1060d07566cd959f1496075453191cd1a2b291c52885c71a2a29240208b6914860bdc72387f1131e235c47f8a590d1a295c374922721be28fc4c28a609a2b2da45218e4708463eba0eacd9b148e2da45218439213e366c523959f149607545268d1514b60ba430d904483ab2da452184391a2a296c37782f70fba391c035806900ce0144026804f2592578c3468c290fe229244c7898d05d21d7c47f8be114c207545ae90fd147e1dc452c92df0e92379a838c049073a07046fd917903463ee26cdcd9b084241c484fca4918532da45218e47185141c66cd8b690fde11343f65045947640c61ce92a29b37391c04580891b3640c48118d1514b6411447c89af090a292440e904f8ee238ca822ce47184934567238d14a063292c5b48a431c8e408c30e8a3b20622924614d2cd1852596a818ce47256e2f9452d4d9b96d2290c723808b011a408c2178a49208a366c525861d206141165b48a43204610bc5248e4701160234526861b206328ec95b8a5b17bb1de45ee87f09b372da45219023085e2924723903114c21d7c6cd5031809e0144033806900d6013496495e316d2290c811842f14921f743ed837b25be15ec52d92b72769408e3ee8b691486391c035806900ce0144026804f239a294430a860d0c22171c51d8a4d14963d0c51f82ef25923a1caf15005a5f220427f9c3cb1faf051c0324fcf8fb617c406d932896e30e747eb4b6996e229247238a510c2a183451d8a4d07162da43ed80e5142a10847d7cc272cb52da6528860d149a2dc45248b69147e391c04580891b7a265c42896cb090a2e7c1e983d508422984523881306120f241e58f89851e01ea6dece470fe114260e083850dd237ec0248e690a120404a86806502ee36f400985ad1cfa4a525b8c38514a2185430686111476293452581c1009237ec73480db16e13dbe1bf86e9223d2da65b48ca3994628ea7a1cef722e93ce62db94991e6f516c3424f278dc6318278ec6e924653bde90581f901c9391e7238a4906ee0db41b98a3b148628fc5b4c30114a218345b48a4d241607e41d94e4794a20d8c30a860d0c2228ec5268a4b01fe01240e08dfb147e04b41b480db14862dc677b8b71009237ec0e0812d01b6391c2f64ef78152086477b80651c223c3651889e49def0b8caa74e4789c2135c03280a905c60864aa74ded81ae135c7784da386124baa6cdca5b1a2b1de467ed0311ea9328e30a8a5099031fac180922298671014529802114b6305600a8a6313531de4045808d13512f6e3098a50973f0fa4b654b99a1ca5b2a5c4cbdb0fe12dc62e9965296d318543068a4d01ba28ea5a2c6170c22024c52649e1903a206c0c789e1168a2d44529911d14a12d1650f911d143527863338663160127567cd82d093772cdca328f5a92e317d42608c8292df01e42f84941860245ba470c30725bd237ea2387ca90af150c42b907f002521f61c88c8090af1a9435381530fc21c4c29e9303079d203e40786530ca2218a407c80710060fb439e88628d5b0b8c032462b986201920c3caff282203a607481868c4f01941bdc4e12839061e0c39490856b0734364418795de061c3fc904f1619061e4f087fd0dce2c8c15a8b31161a1f6c0c3880d166e1ccc5cc85ec856b1bb41bd87f4830f2bbc0c38b0d29d2189c54d82b518962aca15ac2b50d1a1aac38f862b05ee2b24a528c330ede15bc2fb80dd208918ae4bf8fa512a21304359861303d62a0406e920b0fc617ca313c2b50d1a1c7c82787f90fd22acc1778fa508771304a0e42b596460ad40178b44856b1b9c21d4187830e2c8c37382b50bb22d1421dcc4d06f727843fe42b5839a2f1c8e08c4d168907360fd82052045061ea7c85d10d56513c7b493c72a523ce40098b0d296e1c7c8bf907082271bc41d1954500920344a9e8064813b561c3b3406f839a358c0368b35062a01bc04e957f101d02760e6894b00da2cc4174806f1ac62cd404e89bb11ca0bc418a818706ea51bc54082b528fa108413d95f127fa02d40e48277163204f40894187839a252c0368b311ac62cd404e81eb188a30fc1ef82f1064a02ec1bd8aef030e2a040638aff0c22484a0c3c1cd129601b4598818716461b8c1ef809d03d63114178832501760ba43134187839a01b41ef809d03d6358c4a58b31188a0bc41928187013202ec174806f137607c40f7811308762a04313c1c1073a4adc13d823f18a20684093443b85e2358c0e6809d00da252c5988c4507be0c9461f81eb166a59a41bdc0bb05d24a44377871f24622a040638aff195a) (ReplayFast.packedGroup 6 0x21a44068a3290d31c7c51187330a0a28ac3c885b90f8914ee47a86ab0a75215e47a803900763164511853b89ca14ec78541b3836628bc42b81b3145e281c5198041146e00e401d8a3f14561de436d909d12ba2e3450b8c3f132a26c47bb94f910d2288c2608a0f248e35846b9871f1406480c5054a3f836628bc5038a3329963f02503c1b3145e18445098fc10ba2010451b8a3f0f06289c9e38a07145606cc51788f50b72221430a804913fd28fe2e88a07145606cc5178041146e00e401d861114263ddc2dc8a2318b637145c689b11036185432d89ff252a45d450783731405281e0d98a2f008228dc2bd909d1446285c7bb88568367010451b88f5024617445238a2b036627fc2028a330af6288c7858a3e836723d401c9175216e3abc5018a07141e0d9417781b2948f048c76580bb0ba200843fe8a3306c61fd43f48a07148e45d47578a03141e48ac5fc91c4948f27fc51d8a3f8c26284a51dc1231d9616e4826817320a2407247ac039007623d45178a3f14461a3462c895d187e28ec51586eb1426182c50b8a472c72287a523c8f5145e00ec01c8a3f144631644b18891006e171c3048a438cbe00540744a3b807600e451f8a2318b2258c44888f5145e00dc51d4a3f91ea1b9c5174a3b802a28dc2bd8a33080a287c2e3865f0c1123d601c803700761fbc05a8a1f0b8e28ec501861513fe23d45118c5912c62e3444889950c12196c6b08fb9141d28ee308860d0c2a284c50b89ff135303748fc8f4300920e5c0db83070602347c09448f58c221ba450948578c22284a3a3c7df0d461a84abe453b8fb61f7c51186cb0a76039450b860d0fea28ba29dc1fb1445076617c92f083ab1f6c1bd85f10d12019406d92aa811b1e0ca4984a90729022e1348261029a050c29d8064811301fc04093c9277d01ae5898021162901a60338fa716b65602033d24d10050146091827e809f03a4b2a8c2327950136027804d00a2019c034806b011229740ec8a61011a294c8e681230e8e292c3788f7703aa022a3a3cbdb10ad0756044874714b902360448a5d002a298c0ea808d149a23d452d874793021ff452487f5221e0e643ed874691eb022460a8a5c83ab022452e86ed03a9023604688579476022452e88572b511d1e5218747147d215e42b808914ba25b40ea4857811229741d181d914c2019c034804f00d6013402891cd0ffa25b4373808a8e8f3b3c0ec8a6107d20d94b658c49238907660448c3314b907564d48a5a811b183c528408babc615ec52d408983aa0834723804f00a2019c034806b009a1fc44ca8b8d011a57b45148e470fe2263c4c68b650116296c04681d9132e21445318089149230a421081d51c8e5b2c1e98e2116d2452c10f83c90fba4d62044ca63009e0144033806900d6013404495e303aa0834723844d21321dc4811883083b3013c028806700d201ac02680892bc657b434781d5041a2da45218e47148e0bdc91088ff2b564732046ce47009e0144033806900d6013404495e30fe226345b281d5041a2da452190990ee2023452392211d02298c8e6842110623454ad2408d811a2924027805100ce01a4035804d0112578c72381d5041a42643b88b692296022c52d87f1131a2d9452181d908425acc1a38d0305de0fe451f940b02de5a820ecc08d1492022c52d874703b229823a3c3fb1c610766027805100ce01a4035804d0112578c72381d5041a42643b88b691cf2087c03f8083011a29248a5808b14b61fc44c78bfd03b20f4c98183f916ee1d243ef871910ae446c52985ed218e29320ecc04f00a2019c034806b009a0224af18e4703aa083484c877116d21a348a5808b14b61fc44c78bfd187e0f341e48c7b0fc21f8c17683110e3e1d243a5871d11fe12cc3d0800f0bea2932046c04f00a2019c034806b009a0224af18e4703aa083484c877116d2452c0458a5b0fe2265c428898d16ca290c6df96cb1852291c1e98421079231ec1818747147e2e7c530408b9c8e013c028806700d201ac02680892bc61fc44ca8b8d1af2022c04687b50e3e1c8452c804f00a2019c034806b009a0224af18a570ee207541068b6918ae298c8a587170fb21a9cb598830811307545b48e470112296c0ec88f514b21a7c3f889951af23d543b8914b0e2d23d60448a5b03aa0834045808d0ee631fc5b741d98e3e022452d8e47011602345c4408996d2290c723808b2ca229340ec8a4901121c7c3ab87590ece29845cc922f07d2291c51f820701be3d7a044c1d914921b8c0ea820d16d2290c723808b011223d45318b450842121447c8d271b7e44c45238a3f19221eea47ac1d914921b8c5b48a4300d601a40338051009a013c67e8be7147e23d48148be10d3e338caf64b45a93a516ca438ca3043d076637181d516d20ba46cd8a63168a30348b5949d245a115c10f81d90625366e3718d9b168b1d9c0df904d14965944526861d168a027451d4cd7931e26345fe8be119ae20126cdc2e903aa08345b48a431c8e45ac4bd87cf0ee248b43df8a4705ee565269fc757268933f60ea820d16d2290c5f3842f2ba223e2651c1d90d91267e2d8899f0cfd07560ea8a5097cf2da45218e4701160224217848483ab07543088a4a94af391c67e45b58e4240ca233c6ef0b7236cca2d8e330f2e004c0dc868483ab16d40ea8a4916d2290c2338a63085e))) (q (q (ReplayFast.packedGroup 6 0x3a6251dc04d006a3caa51bc03520d928ce01a804d216528be0268f449457013401a8fc4944f013401a92da944701349614a1f809a00d48454a1b809a4b8a50bc035009a3a0a509c0351d7d283e01a913891db01344764a0b806a44f2501c035201127fe0268035204d27e6026900a937b01344fc497d809a40424b1c0351df1253e01a8ec0929b00d40268f249217013401a8ea0911f013478d4883806a01344414845806a2112005c0350015210e01a8842907b00d441e486b809a00d47584867806a013475a4841806a210241dc0351075218e01a804d16a1218601a804d10d5217e026803510cd212601a804d1091217601a804d10c101de01a804d00ed211e026884690b70134431405d809a017241cc04d10bd1c1e026885c8bc3013442d45d9806a20e20b7c035009a332a08cc04d16a9044e09187e70fd21f743ed87d91d9653e408993772b26054408c807b05360a6414783c9289e59ec186926101564e2c0f44119824653e408993771d9653dca27816f0fb60c3499481ff0155044e0918ecb017653e4202826b0fce03a43ed87d9111e176408c965505de044c699890b1ed208d4828928306ca359c1ea8f608227176444787db278e048ca7c84050fce1f742b7876f0536044c3d28707058e5934a944113911e10142ec812329f215bc3b7829505361c7c3f381192caa3b2c05d80e90fd21f743ed87d92a8626f482881131e6a2fc45c3865b0bc1046609194f90fba1f6c9a78399023215bc75c915a82330e6409187db269e223c9e38ecb080a1f9c3ee87d929ee04646998d1700f214f40fc93d522c636e4b52490b8fb64f1c09195270026099c4478ecb080a1f9c3ee87d9023234cca06915528d21c5c29e9035052e36e405545d982461f642ec488f82461f6444785d98bb259ec15a488f824625b437687fd14760e644cc46bd9a4a35c2203cd230c2635c453b426b8fd209ac55884050fd22a943f380e9154e197c203826b156200845568779198a26bc69186bd154213ec6b890cf1d6e2aa235ec7e9154a1f9c0748aa70cbe53b4203826b15621af40f286e524ae437c5e78aaa8d7b1fa41358ab100422a943f380e9154e197c2038235198a26b4a768aa90d1a3b8402680350fd209ac5588021155a2a943f380e9154e2aa46aa865f080e08d466289b510a226c46bc89af1a46365ca768779138e4454a298c6d15562a8c54f8bcf1f524f7c17f93d0880f1fa41358ab1080e018402f8021101a4d7c8cd8768880f1fa41358ab126be00d43f4826b156239049798a830fce03a40108aad0ef22a944e3840515562a9ca76827f0d2a26bc43a8d2305ea0bcc7128aa10d7a101c8448cea8d7b1f64a2e86e500c63772203caad277a26c455494731aaa128c10a426b8fd2223c556890b154a1f6c203826b259202744be426b880e27fc3f4888f155a242c3f387dd0fb62ef472b874b0bda17c406d817702e61a0c344904d0b621edc89089990cf61af400e93ab1cba09aa203c7e9111e2ab473a8a0312161f6415a87e91542280c4478aad12161f645de894d129e4b1c2038064929f1fa4554890b111e2ab45de8aa509f627fc54187e701d21dc4a238c5b12ba2e3403789b1046a258c757894e929b1f9c3ee87db0fb2018402f85ed0be213ac7b4817702de05cc00e811916924ae41e5894d140f06943414a038fd2223c3768aac93ff1fa44478aad12161f6c9a787d913922ef472b8c9914d22a9473a8e9c93931b7c3b39352911f1ffc3f487e701d21f743ec87a9111e272492e8a829393242c3f487e701d21ffc3d4888f0ef21f743ed831513922a9c76594f92cf60c3427389ff103a206c32d864324c202ac3d0816f1de609740ff93891bd527fe3f487ff0fce03a43d4888f12162a949648aa113922a9ca7c84e71d9613ec3ee87db0fb226bc4d68d2317a6433c11a85d9178e0a5c8a949c992161fa43f380e9154a1ffc3d4888f25922a8427d87d90c424ef430989af135a29a469187fb1f9e433c11a80630ea20984186945692171f9c07487ff0fd22a943ee87d902462a8c553864d0cbe272455089ff111e2ab43bc925d12162a0c1f49051153d27fe3f48aa51546183c4b68a6893931fa4552860b1545258ea93827e929b2d0433d868292670d748f4835891eb4a942f848c98fd61e447c989c9285522463098e4890d3555456247cd8dde146a2c1cb35158a2c7c557868d1d190ed638e859127ed0cb61c88cb08143013401a88e505ee2d7450284391d5642040c68583110601dc050809f117223fc6ed83b504f23c1a11bc1c1060e1f741c987cd1e52049c5a0832d046d1f363ee90411a3d14ee0d2867a846f1f74820849f2a1612620d9cd99102245d42f6958720a6105201ac035143500ee103839105d21b8c6ac8247047e00ec9c1956919625acc025811f129900ee1c886e3040e0ba41238d59261a10243ac8bb30d9e1a849b384e3019e012a01cc1eb243900de3fe82370f9900d60d98a1f0b8e23d401c8035006e00ec29d8a2f1486182449988c9171a316436c86db14461a2c34a8771144e00bc36384c1002a28dc3bc8a2b0f8a16742dc85131425215e7a993bc826b115409a453b8366287c2e388f5006e00ec84e8a170c22185450989ff10ae25744b18c3f1122182432d865f146e14ec5118869248e130434185ed0bee047c25c48698e3e) (ReplayFast.packedGroup 6 0x2a3c1618b130af64974587403786ca28ec6938a568067078c0e6826b0fce03a4019842f006d00ce0f181cd006600de70f895e80671f9c07481e3039a044c13587e90fba1f641c480330586497401b823b01a619342bd8c9b24fe453438f941b07a65aa49ea915500924a3a01bcb210d1a27cc0748fdb161637a45978c132d6247746c0917b135e26b44d889b52d221bc402484f309fa13fc17d8d971a4623f46bc88510a3e283c5de8631098224549eb403387121f9c0e6811304d61fa4019803716165a440fe896d135e304a01bc0330712078c0e687e701d219341d187710ef2034c37585b9006d0e8e0748c9f23b61c7c1f48e752ca900ce1c481e3039a1f9c074803312da39d4b48871f005e193494e863c80671b943f380e904d61fa43ee87d919761de440e89ad17fa00cc1779257151a2a6485a90c70e3e4aa430783d30d92299c8aa81fb0746012410f932c80671f9c07487e919761de440e89b510a226b45fe89af1a4e232c37281131bd21f6443a88d71d761a6431e802f0d8e1b2427184d9040a07ec04a945700ca452c042815900665474a6f92972ae2428c3e1c83b0bc118f65948b051e462a4a1c4c7e701d2078c08981cd1bd209ac3f480210c4e18f43bc8389103a466c4e089af135a3adc70f925706c6349c46b95c08c7b55dc58343898c4e00843f380e903c6044c0e68de904d61fa43bc881d135e232c1c4935f1022495c1e988751c3e1a3431e43898ef220744da8851136235e44d78d231b2e26b46f48ea510ea43541778389151a270c6618d55248e197c5de93de8c4f00843f380e9022607346f4826b03ca4bcc88a82351b1e3a9417b926d10ea197c4d78b071d922c12266c4cd17821ac41428b8683c7189c0f181cd29a5189e0f181cd257d078e08981cd1bd209ac3f380e90fd225b4006877903c62bc45678ae1085e20744d78d970dbe36ac5818f990d1a2c1443a935f254d078e4b6800d0fce03a43bc8113039a37a413587dd0fb2189c4eb8acd15e62b7c217911d09f626bca4989611a4e2bdc0f18eb724ba527c52b8a8a8c4f25b400687e701d21de408981cd1bd209ac3f4860b15962b8c32f911d135a189c36fc6e72d75189e9e58ae50d1a079c90c8f11151109fe42f85e083c745ec3058e36839b078c4b686271042078c13f86df0ffa0d8c9648021022609ac3f380e90fd21f743ed87d900960ad401787670be207340bb81730d121a0c2d887c30cb619ec1208e5d041a08d477991511a5223543fd958a904309fc0f187db0fb24d3c4e4427f83c609fc247c6ed10410dae2cb888484ff078c3f3811304d603a43f487db0bda17c426080bb04fe0dac4c08ace86d7078c4b687e90fce03a4135811303c61f6c2f684c10be202ec13f836b0b8e3cd43138a8715a6547453682ef0d1a03d424787d68c4f26040f1448f84d60bbc3f380e90fba234446d832506923aac1e98421079608d21b5c1e302262604568427f80420d3413f8fdb0cbe277c49a8a8e869b276c5858935151909fe2178473004209fc1b5881f20be26bc4d68a8f138631f45488d971a4e2ff48f6804d114a123c4b6951d0699123e94c86b486d72c8458b8a990d1a171c177904719d109fe07a87ef109e10bc010881f135e07f449a896d14cd07f65908b1715321a342e38f6283c7044c13587e701d21fbc3ed81e304fe123c6d5823b250610bc0fe965505de417c1b2884f0be202ec5cc8cb083fb50740f187e7091e03a43f4811304fe08ecaed89af1a4e09ac941842f1b561f6c3ec934f0be245d408380f519f60dac1a682350c2608349e5862709ae01e40fe906499632c8458b8ca38d1a45ea426c7db2bfa0192247c27f0fb617c4a29880d10224c54a2f427f8fb609fc24785f084ff4b240f181130fce03a43f487dd0fb21b9c92e82b50e3e00bc6c795d504fd078e1cf81e2901f4c0c24b41e38ffa1f9c089907b01d21b9c0f1823b9b56197c7f38b1283c71f9c074905120f61ff437393cb1b56078c3bc889083c71f9c074905120f61ff437393cb1b5613ec08981d904d61fa43ee881b135e26b446589311a46101c5fe8c890db63d0c00681c103c61f4463e823b0c123dc424f80f906860f4c2ec901e83b33f6cb5895cb109a3d6a01ac03503b10136026880e96a701345a94c7f809a35ea63ac04d226d312601a804d26c530ce01a804d1abd30a60269394982b0134aa646b9809a1ae25fcc035009a42ea062c035009a03125f3c04d006a4bba262c04d006a13125edc04d006a4c02478c035009a23c25e9c04d006a4082337c035009a19ba5e3c04d006a399a2bfc035009a15fa02dc04d00b52ef601a804d27a12eae0268f2e94ab013452a49c5806a01344e24829809a00d44144b9f806a013482e4935806a013449a4b99806a01346864b89809a00d4664402b809a00d4015415b806a01340ad4b87809a557a2a4c04d0a912da6026914e96b701349574b55809a374a5a8c04d22752d1601a8cfe94c700d402696e494c300d47114a5d806a3a5a41fc04d107d1d0e026874294b700d4026940294b3013401a8c7494af00d40268baa94a700d4026912494a300d40269522949b00d49b440e1809a00d40704059809a00d402c43f3809a0fca525c04d006a4ad2524c035009a5992523c035009a43d21d4c04d006a0ea2521c04d006a4e1251fc035009a)) (q (ReplayFast.packedGroup 6 0x149c1f38a1e89930bbc75e85c119be23fc347869d14ee2b9407684c90f85245e5498c95122d158e0ec839f16aa379a264c64b0992168c2938562974b2e944bf86fd0dfe0bf46f5c52d0a4e092c3e14de79bc229b456589071f593786019906a9bb3210445a439f8066418a0ecc39f03b2304e0198c3483b30e7c3fb839f0066308c54c905103b22bf400a8123073217046ec8b2115620bbc3468e8b182505360a683ca97e3474c1598862858708641614925924a06ba1cfcaed28d607661cf81d914fe00cc61a8f4b15d9249642e88988ddb011402e8924873f005437683991bb22c843468b3700660e7c5f8850b0fee013c55888a705de45ec5854bf183b24f3a1cfc1d9073e38b49e746ed802a5ac459b8dd90dda4f2c76581d9002a2cdc0198c2320a21fdc79a8adb114e2ac45f894df0cb6349c4d792ba8ddb4f340eccdd916421a3400a96bb0dda5ac40198e4315da2cdc58581d91ae253e4a63895c9bb31b940198f21279d374e019967b0fe91b9637280330fe936f635084b30d8d0c1618291aa9b6b37844034db39166218a6d7c1710335366e06180c90f8535ee22b8dae9acf263c4c68ebb16ca2d4266dc7e30fbe35c427d877118b21c5c1068cda9abf2b5c1b68aac87270e4c6ec4d598b4620fa1aac0db06a934ce0bb829b00ca2e442b6867f033215bc2f685d301ca34cc9988c6d242934ce33f817700ca047c7864d2996462cac8998b309a3f197c6204d178bee02ec3ef86cd102607ac1e991d90fe134563e982f305ea1ad400596268e8f13943a38d749a1b1f7c2f84355873a0d523cac38b2c220d7210fc21f22961e5438b4cff885245ea2d3c85b1185162608082ea852301241c585a700ca162426b829104325844aac429184860a4412245a789c2169c2914cfd871639a2675c6ef2add333e1cc8b15199740045794cc9945a50aa623c7cb0b6216dca5f801296eb00cc6234b55806638fa1ccc033071a41ac53a438d802a03a40358b0f0066277c83187f915c60e7c1c6839915a22a9c54782ef1602343c27d8b54927f4af440e46df8e0e280a035c0330fde3324568801501d22dd419f842f0dbe332c035877909562074874893f151d332e0198ccb189a2c4a665c01501d233245688b1716ea1b7c53a842f00661de440e84ab29c22a3a664c033180133160198e9298df20dc3ec8c6e996b0c0c8474be790c222b410a4933a026139c96f4921849a092c5f34595834a16522bec57d0f362722185c30b126512e627284b91e15241e0198fb68afb2804236454f8e422b4a280c0e50be904ce3bc865f223a26bc4d889b31a463174254857d1af21de43d784a30f5a0b3c2a78045123e2484483885f0e0e140409981ab086603cc4374cb183f252e264dc3012071303e06e9175264603925e0c3af04921c6a5dec4df06212e663f18ef6970703741cb820716e51ff627387fc95bf00cc6264a0f8dc60dfc88f49dd9da24fb24e4c4631969270610c95989303037c5b6963f00c9257e3ef89dd01c9255606d8178918b1a9c38d41cd951e382455e400388f21a543bc81cd118a3464001896912ce348c4bb9090918b26bc4d88d231af2424223cc6950ef2581c40d89af135a348c4b386d50afa28720e6c779118a255468c800312d6259c4d289771006405c3d64003839a11e40c78861115a212448c88630ef22874aeb80031346348c6178a290fe20d040e7821480072014401816b04f2154c3128707000614ba4aac9ad13622ff44b38d79100628743d685530089231623c81cd0ef2247c492895510be231440d8c0f086626b45fe896705a2201413c95d688f3073434a8779103a327ca498be5072a26b44d885530afa2ff44b38d79100a575c3d787ad04f211e428791e492ab1a54483885f031e19a4a49808d0a01073634a877912aa26c47c78f9b0556073459e49558ef235e45c687af054628a249dc779132a26346bc8be1122b3e6c3d745879b1e161a410c6a10d46033a3fec7590d9d1fee0fc887c8fd329dc30a8b028fcf4584a9f46f185061bae0b5888e8c7b2c9c54983691555189e4e888028b0f4b84593451f966633d458f43a38ba2137c6ab93768713161c34042c384d231a2135c453106907f6434897e83c71cc439785e0839b56e44bb41138026314415f895a80a32a342e38a8e806700cc828803300a232f47478ea50042363c08981cd1bd209ac3f380e90fd220444068e4118da0f4c38f823524ae546c21c87d724da2574468865b1cca4fec7dc893b1705034e9928a7280a301440198113039a09ac3f380e901a6399457e8a8b11a608d4667955681a700cc82880330fce034c1cf8955130236aa069c0330fce03a4305860f14de3abc4b686e7279501463ec87dd24ba01443f3803320a203a44c08dab0c164f2a028c7e7039a00cc3ee87d924ba260428b4033822607346f4826b0fce03a43ee87d903c600cc4eb8acd085e014457e803715160b0c92e953680a31f9c07481cd022600cc579826b159a10bc73281e30c4e2a2c82f8e1f1c3900ce0f181cd022609ac3f380e90fd21fbc0198ad11602034c035877903fa2a3c1778e1f14ea343c69389af00a107f63f380e902261fbc069806b0ef207346f4826b0fd207949799115046a37fc17b951b1359034e3f380e902261fa48718ad113be078c0e68de904d61f743ec8b17006e) (ReplayFast.packedGroup 6 0xc940b0884308fe431466e88e513be0ebc69081c902fa026415088b70282222c44688a3108e21740fa859f0eee16d26f3c3731855210e58983a707322c541b98843160122661cc8d61162922260378ca690871fc442188991111378645e82d291130e6458a8373157a0bc41ea898f188a0c944cb8851131a2f84472847316321aa4334847f090234840b08a0b0132222244ccabd131e01bc58b865b131a2d941cc8b1506e611cc6f091c9154e2c4468286950c0a55b2421cabd131e01bc58b8399162a0dcc17883d5188a0c9466e899710a226345b28be113be3d3c58c91c920ee2c4455392391b7e34140168cfb038e03e40b08871108622626f0c7eb10662e5c4e44d958d3221026c3c3990fe22c526b1c39920022c526aec3990c1a2c52665c399162a1fc4966837306ee2a9c5478a750612332a6a5c04107322c544ef8a2f154e352c4c787f106e60ddc5478a750602332e7a18cca9a970f640208399162a205c5fe806f1c8a468c1168a8f16221c7c62a820706fe1a7c366939729a23c742f594a29a2718345794cbb8c2a29d264ac041157a11345808fb320c220c4588945b058232d45478c95154e0c2484d4c9580820e6458a861115c60bbc1b4860d1c2a2bcc2de8f0a98ab2c3c0208b22989b0c3c9d247bf87221efa625c71b0e2e28042c9922c9827068c9ad4bbd81ca17b42f884e101aa01924b7c0e512dd2e9647f82ff17490e8618383a097172ef45c54c018d1a31641588be6970b00cc00b8015080a1ffcb638c01095600345414a5980d2005a50fc30d0be217b406880db09ce1a8c6ee499997fa23f48d2486b90ea21aa4b6d25515f5255e109842b068d121e24383991cbe2c520bfc99710a226345b2842d02fe1202243c399162a2bcc32b865513be1c7c40087230e761ccca8b8839161e1a7c45187f1131e311424347ab8f5606040624487961e0e6458a86170bce2b8c3749029151e4744192418188fe06042434917a36a1b5c41c81c71b21241e30d8af291230fb47b347f7931e252c5158a8e8f7f081c919915d0d960c1c26c804b1f291df641093668dcf1f7479446878f7e1a1a35bc077118518b62dc94fd0e5111aeaa08c0287470a444c3801281b303644108bb2871b149c3258630856b0e746f7425386fa16dc2d8947d287d08ee17490ee80d716e434481a9037a30f43e58815059611aa015c2051e1d0036006801501d201ac01587ff21ce4a0a035d10f0057003454f82ef0c320054074831500661ffc2028ad725063c8415a951d15aa1c8c015806b1d960e8c05d907480572b547738ad70056197c567402b8e464e7c5e78d4b04a626b2006c01501d20e341f480330ffe101400687f71c865b1c31f842f176e20743bc89eb005636aa006c619080a0054074862d071a0fa43ff93cb13260034b6386b7073208ec373877d277a22423bec3090732171c27d831500661ffc4d789ad1262348c5fe8609100a184c075871f1c92344c6c387791e911b9e11a83511ac626b235bd4f91d9617445c2959a801b005407483150d6e2664311800d0af6278a35bc0e9085e1ffc4c987ef073208ec2e3905f109e00da316c38d00661ffc4e88b59133a2f846ae852ba89e0054074823b273d0e3630c838d056b1b9c4ab869f05690e3600a90e700663c8456f83e901d20e3453d8aad2b761ada1c6c01501d20fa430c8adf00663c848738df30efa1a54a7883152a3a1c8cadb8bef24e6268c4d2899d134e271c5348235119625ac5f0885125b2442c1d18a1d077a1e041c6852d0a5618b4312886324a60bcc41e477d9c52571453c86b7976e57621d1c03329f217441d1830d2436054a311c42f126a3bbc01b461980d22b3409186190c4519be217866e8c3301a400a80e90c3201a44eb842f1bd200da311c6b7002a03a4034812315e62b341f489d70ffe2bd428b868d12da29c48878aa314b210bc311920c8dcb474c7fc885e8d6f00540348123159a1ffc35b86ab0a2e443c00a80e919a2269c42889a31a4e01a44eb8aa314ae365433b842f06ca25b48af94fa8d6f01a457a801501d233444ce8be102462bcc0198c4d15f24ef4578462f989a2be230cd0e71545158e16795248993025c1a4422b84ce59d2034c22b006601a462a92e481a706dc080812a80d3034c887806881a708ac26480d3002a03a43ff95330c7d132674d806996aa00cc6ae84c901a61ffc2ed801501d232ec0918069133a2f8411d95da8993034c3ff8015097b5954202c0331ab908ae3728c130066390c00a87ff1b56005411580e8873f00a401285e882bb02640ae813e802f0764019839f1bc2158c25e80171f6e00540748235085213245449115080a2b9ca81869521fa26b4625921889933784264877d14cd132601991f2802f005c069c0332171005e2b184bd03b20e7c6f0803309923edc6f092ad046a00540748021002e363c20283991d4a0bc46b99685135e26b443a89670b8218bc82a8af6802f18646298de1002e034a30ccde1291113260ec839f1bc200847248ae9120e132225ec56308e607641cf8de1002a03a4010803325e64d7c4068405233614d46c7871f0732314c35b951d085e245c25e8e4915d2132630c8af8897b0bbc217881d135e232cab89355085e26bc6938ce905de26d442888cb218a26c46bc8d9717c226b42648af514e212f45db90ad0a56)))) (q (q (q (ReplayFast.packedGroup 6 0x3444260898d01c23ba4579453784662c5c22b86ad19ba2a3c1cc8b15163250ac418880d10220b743ed856f07a63c5c24e85ed038247da28cc2331d1e2c5a119c45719ba2a3c4ef85190a6e2c64245898f0fee2ff46228abd1cf219247b882328c9309bc0ac83f1100e20148dc81690e3e1ccc579832b161e03945c581eb0d3e321c366923f26a114de28c845707322c5466e8a8f28563ecc2458a2d131e261455e42338a32115c66e8a8f13be122c4c78995131a1fdc5fe8d7917c22d9455e8e790c921c7c3998b0f0d3e1c5438b82670cfa1b9c40383d301160f2c1888dbd0a822d2400986cd037208cc11884948117099c130808b002614dc4368fd68dcf277c39c85e1128a1c1c1cc8b15111e1b9c03a907305651b9e431877f13c119f6133826107322c540bd93b900262a9c29b886d1fae5782324cbfd100a200c3bc842587322c5413789df1036207421289150cf9109613786550849146632485188cfb1c1c50190328a332c44391845719ba2c64373848b131e2ff44b38e450a320f4c1e4824923f5192658887230732000c58a4387870e2c5c245864916320e1c58b8cdd13be1fdc55e89951af2167422b857b0ef22c3c3d687b30e3e1c8c1658b110d3e1c5438b856504c24c0c71c80648c930e6458a8387162e09bc2ce845719ba2a3ca15848b131e261455e8a45145a56b4588448b84de361a1c3c7a908ae0e1c65e88351d1e19f44068811172219221c3ccdd151e0e1c5538399162a0da422b8b19139a29d45dc8763091610323b1c399162a16743d48e1f093606fc03288150eaa1d8c58890590b6a2c3a5dcc7a90b3a0e1c1cc8b1519ba2a3c553836917b927361c38399162a33745478aa706d2115c0e0839d093a1ab424c82dd05c615b42b283fb157a4c5c58887f117c63b221c3c38714ea115c1c289cd0d5b103464b8497037e1ab24e6c399162a122e2d98486870f115c1cc8b15070e070464b85b31be5115e1cc8b1519ba2a3c22b836906ea2a9c53a947d0382370c4a94457884233745478399162a115c58c8e29162e122c7188b130b6216e4a3e849115c62a9c55e8bb900de23544d693b9210218445fc448b88ae2c642108399162a122c5f28b1289170e6458a8457163238a458b848b0842337454787cb0e3e1fc44c7898d17fa2f845b28519103a207c223865b154e1a14177818d2d0639340e089cd17f138c622b8b19129710844a54e2d87322c54030881516c22c446158f8e9c53115c58c842112961d7c5894e238c3a29d270fc56d1029252e1cc8be516291246224930488af113422b8455157a004c248894b0b521034408494b88aa516c342848d102112461cc8b1519ba2a3c58b8985131e361a245c399162a337454782b90916124470f844d08ae2af400985b11626204458b894b194d2f761658399162a2f74589449189220ae479b8e1f87322c541748b1308422f9458c49b78b6216dc009930d2d1e115417089b69c3b0ba41c8849699bb0e6458a8cdd1be72b8c6f7c6111601358e39e870699bb0e6458a80ff0ab3156453a4cd3988e06fc72b4c0585fa29325b4c0630fb621342f685671189121e30e8ae284df121c6b18af307322c541378aa706de29d426ac0dd1e861f8c2f8426f890e358c579884315a20d8c1808f4325be22dc3fd8cb103f2086419a84d512662db46c9895b05ba09ba26ac4870602358c579884315a24b7c45b821919022c6426a84871ac62bcc4218ad106c60e6458a889914ea0dbc553822386024b7c12988991fca19fc0dc8223091a22dc10c810506ad22de0728c0512dd088e18092df05d2125c19a947d03f2088c07295fc913307047f2930d17e5210e1cc8b1506da0ddc5538a7510170c047a1477d9f3a217c5b446a98d1a27645e94487890e2a3a2c4c1b50b11121e1cc8b15160227a41cc8b1506e62b441b48aa706c60dd453a8ccf090e01bc55e8447256e2c4c5fe8c3f0a1205f458787330a1b1acc1908804890f07044d6850d26f2121a286cb0103820e6458a861115c61424b1283551c222c3c58980650af60b8c6698b18890f196ca2d8b191036207c21092b71e6111d61748fa087071ba4103877d24660e0a216c399162a2c04306861115e63c5457141ed87322c541b689df0e66217435487f1170235e45c6868d0012084417c898f131a491c5df8e1318b22ff45b281ed068e10b4062890108ea202c2438d6f1086176c28684d088eb0fb423a87070aae1ed2421c73307322c5442e8d790f5a1dc43da8b81177e072c8f5868d10862a3c0f592470af62c6444c898f131a2ff45b2822d157a0c0c45b8aa706da0d2c1a38475090e482c87448b78fd60dfc98f924328b522661cc8b152be64b342f28a75154e50b4579485d932a26941168ccb1579210e399837303de34423bbc42d10c51aa61cc8b15259a263c61f836d169e1aa43468d6e8d53277c1cc8b15259a263c5fe873316b220141f5836d169e05ac61f8b87177d167e8f582f9068d156630a8b00884b0e6458a87f1131e2ff44ef8779100640cc2ac86ea82fb1a3478a8b0e828342242ec86d70daa071c4de883d1db2436a058c7eb1df602c204cc47307322c541d388431132263c4ca8c45171a337404c84270d52108c2128b19154e3bec5888b011a862dbc27f81c717cd02661ea8399162a0dcc44c899710a21204178898f188a) (ReplayFast.packedGroup 6 0x68e1cc8b15160227a41cc8b1502322b44553836d01822c6458981cd13be068c58b848b14462af42e987db1489174e08c8ad116262a9c0d18b1703da2c3c7858cce8347030458c8b010466073441887db034516d6408880d1a6617c20d1c11907322c54306861515e606cc53a40c19626196c08c8ad107322c543bc80c1154e068c1cc8b1516022c4c3bc861115c616d46898b1707322c5408c8ad10466073432d8f0b1bda17b458784c109ae3ea458885d3157a02646208843151d174e73c8e531779068e1cc8b151602196c589877902322b4411981cd0fbe1f6c3f18d5d15e603942e980c1154e068c10681df17ea0ed458841a386c20d640d1838b020916961c085a501c6432a324d4eb01a116d61cc8b1504de1fc4589865b1eb914ee17b83d91b7e39ec1d7820d16f50f6e18493c905db36bc1e84233834a08cc041867b07322c541ed8b130466118c22f8b01154e2af41768b0f0a7627a2176c11915a20bb46a58b168a770e6458a811915a22af404c8a8f05ee0db458081ed0fe22c5c4c7898d16ca33ec53a911513522c446f48e9e87b708cc1ed853b03ba2b8a29dc3991bde2c521edc233010614ea152c399186e2c52119c4210232516c6e3811915a22c6432d8c1b199507362cc82330ee204645688399162a277c1528b1928b6209c580879905821e745898b11039a2c5c13787230c2246c43f841cd96260e6458a869502322b4458082ed161e184457183db157a07340588373154e44cc2da8bdf098216742799695091320444068d330bed0f6e1cc8b150d2a277c04c8a8f26562a9c1b692cd17be16d44c6857709fa2d9452542ed82322b440f2919b05772a3c04c8abc854b0e6458a87710cb6206c4d78c2f0576046456882a5157a02645478817222a0f6a152c1190ee2196c1528aa721c6208c4d78c2f07322c5408c92cd15a10a961cc8b150ee2196c152881705da0e6458a877118850f6e660879e85db04645688399162a0dcc1bb8a8f14ea33042008f091caa1e7a15dcb1704de1fc2152cb1704de3102119c2c727d104661ed82a5046604642cc93ab0f490a961cc8b15160232ec119811928b60aec4168b62823333745478399162a0a9458c811906d232e4553411987b62c4c1cc8b15054a2c64119877119ba2a3c23989df0fe2263c4ca8b8d05da2c3c346909918b612245888b472a3e2c04553817b211213fc17781190a6f172c47f44898fe2263c61f969b132a2e346bc89670e4244cc37e87af217e128c7c090a0884b3a3c9b742ed87322c543f8898f160227a41528b1919ba2a3c65e8b1700de2c0464a8399162a4b2468942a587b62c4c1528489162e1094399873b0e722c3c176853704de0f6c5898399162a08cc3b88cdd151e11cc4ef8be50fe231046ad8995131a0fc46bc8be10e0e22fc3248aa7087e280c33ec9d50f6519261cc8b1519ba2a3c13787f1132a2e340c782330ee2277c19f88ed1602142415791950db5156603180610cfa1a0229bc2a509122c5c21282ed038233741ed8b130e662c3c3918b110d3e14dc39c873b13be15642ed888f0d020c340ac864900c619f62b2932922fe0392324d64528ad15662448b17084a08cc1ed8b130ee21cec57986570ab226345f0881d1036063c37342ed87322c5466e8a8f07b62c4c137872316221ccc587869f0a6e1ce439d89df14ea0bb41e993030c92241c2ed84e7111e1b340f5884b2205192613783991ab62c52176c399162a33741ed8b1304de1c8c5888733161e14dc4a58a75120e0e6458a8cdd151e212c34f8e0d01ca192417684df28ae0c441308ff285db1b342fa81eb01763cd419382ed07951926072806109ce17d48ef8f35015a0f2a2acc48909162c5a29bc26f16260e6458a89df157a1fdc3f84489901a0a961cc8b1519ba2a3c1528d8706ea3ee453a42a58e3e109458b83db162608cc3b88cdd151e11cc4c78995131a122461f8d7917c206fc5b08c0316222c3c68c8f8f0e5a1ebc8cf818f054a1adc4ea44898e3e0f6c58982330ee2493c4ca447188423e3a212c3db162608cc3b88cdd151e09bc1cc8b151a8e1fc44c78995131a2ff46bc8be11ee220141f8842487b708cc1ed87b70cfe08cc32d847116321e64a2d447184660f6c2388b1704de1dc41cc8c41162911c63db87b90eba30f42068ed688af0b1c0d2859900250f6e1ed929115c50f6e1cc8b1507b64adc71143db87b6115c58b881507f64d1411982c70a6e156428c84891e720694238455987b6115c58b848d102914de1ed8457162e08cca3e8599102a123428cce592689115e1cc8b15161e08cc3b8826f08ae2c643f88c41132a26345c68be1103a063c3468d7123c62764b07445784661e4422b43db87b61d7c58b448785d23c9a1edc3db08af2c441378399162a1fc41198771132a2e346458b0087bb063c157960e87b708cc3b88399162a33745478eb70f22511c58b8b19037209bc3f88c41131e196c037868715790e1e2dc86e10f8908ce1198b1308ae0e6458a92b71c66121c53a423384662c5c72083db070e33745478399162a0dd44a98a7487b70e6458a83db073a15621edccdd151e2af41788519162208cc58b87a908ae0e6458a89df0d5a153429b90590cfa2c3c32485b518820f4c1ed83dd0af2242c716467d846632f458b464996220e6458a8b0f0d1e1c8489987f11e2e)) (q (ReplayFast.packedGroup 6 0x39e4072803102132d242f6403181720c4401884b1004239e4adf403180621c2c05c83110fc23a9c25f84d703b21014aa140d5869a2b3a05cc033004239e4018826101ca27d48cc8c8701720f2c4b785ed057646040ec84e926f600cc24987f8817300cc0108e79233227d4057c0ab1a1900c60108e79006600c405789f501560f42057c0211cf203943f083110e3a12cc2f64031804239e41d94021a6be314c05c8021002a2902010c0b918a600841e28033078627d405780e502a602ac0a3819d0062466464383b92776042438c92d300ca0a6419d80d48213446c2fa40b9806600841e180af23321a2c4fa815300d6039464380ab077210846298b851f0a1134a778df501d259543a18daa815f00cc01083c313ea0f1479e86a70ba252c40309457015e3e1405c9409005e580a05cc0331e7a02bc2e8802129620f0c2488f010d4e27d41e28baf076a0e22057c021078a00cc79e85d1078627d435394b100c2515c0ce8c5300624fdc1da8a4119424d7c08d40218066208405780b91e7a1a9c13493b3021255e429d940d28021244a0f84e900421e92084c0b9276609a4353810907f24c0c2468b770ada4cec342411b8236580a084c0b9104209a4353801d18a6005452093f70062502450040b9806604244fa83c10d4a02e40728c5306be1c7438d8031281202040cb81a50bda135c26d932686bf00cc08489f509663bc2084c1d9002a04220ecc0330a69042605c803301ca355c05780d5897a076205cc03301aa36c405c40d5892200cc4fa86a50a820f0438e84570b1a0d7a05ccc53170a11344108f850896124407280af00660c446ab94f5079e1a2c13087130e1e035405c8cc502110356035842101aa034403283ff0b1600cca2043ff87fe59540838f3f1b550ffe0198c350b564ea2057c033060627d41ff83f529de4ecc05791b287ff4bcc019842118a6208c3ef80e527660f4c8b083ff294e1dc499d8031032e1184074881d135a2ff4413917f0aca1a02413cc6503b1208e019830313ea314c79e8d35236602e40d088230062209c1db9112904f502c38c92d322c100c6a8f803090471c4ca0591610ace17d2410cc53006601042e895271e7a208c2378821057e502c8b0853d2db1208e92f8490904300cc2e8935f03b2010432385451aae12f600684bc8fef077c1768e208f731a9c62647b7994a4e7a3cfc00d150d1dfe0068a8a8edf005428b4763804a009c195475d8ffe005a3aac0cb06511d0e177917a8de308d456246e781d22cd2343c52d0a4e1f0a324c649242519661b990828ba70b9414e455f87ce0c9229dc6a723fd14de4de82f50a6d14062af8742899308540e7800919cd026e04d84c8898b0c0408a8f09206d028660f82f70142001c441448b96da1afcad8445f90424e5a216c6a114790e6617a8840807300e43644337887e469a159c3f506060e4419b42a584d25002147ce0d09da067c137c171003108ce0f58cf70d6507b62d0877b0f59070e4c68be1132a2e340e141d58866583a035c399162a400403541cda2c2139c3668201066614020e1c779183213ec644817f8db605f634c8be682330e04607411780c2036c2fb94eb09d503064c68b6519d20bbc4cb8851131e311461f8481064a05fc0878097035e131444b4099860a0eca035c1cd15e603040358233162501ae1cc8b1502322b44553836d0fe226345b28117163205f4580806b157a026467d8a8f135229d2035c7710ee62c4403581c308c2117c00985ad105e01ac0e1846102322b443ed85b503aa2c5c91f81ed161d070e41b8e790fba31bc13082ba82fb05f41cc8b1502322b441b687f1132a2e344c68b65131e277c5ef86d7160213fc2a488ff05de2a3c4d48cba822f0e6458a8ad1154e0db48718be481832bcc11982a5161e1a3408b81c3101a030458b41c387322c545878b1302322b4419f806b03862c5c137873310ba15ec5c08d79171a128c58c90bf0ba62af498f87712a3e42640bd91eb17cd070e4068117961e2c4c08b81c30eaa0a6c1478b170af60aca0e1c117161e2c4c0358ded03862c5c3b7857b1c222c642e98abd263e1174a8f870903260f420e1c71f02322b443a98b6103860aee07291f11779070e1cc8b15038617dc65884c1151e5a7492341c38f4205dc06f93b30575045e03581190eca37546f68d990ed2213470884e10bda17dc0728219288a070c1c5811706b90ace58c85d320362af2152cf1515e500ae374802a846701ac8a040c187322c5413787f1131e2ff461f86ab13be2c44313918d19ea35bc378406b80d60464568823316322c0432d82a5091626345f08dd118d60acc06042d381ca47c44b742a584de438c15240c19092250c03b88c305a62a3c0e680c107322c54580837f19d632ea169c0c100d609bc08c8ad107322c543d48b0107d21834169842d161d0b4e3f88d5b131e265c5fe90b110a247b432c82d3112107361cc8df3162901ae58b811915a20e6458a82331632030458081cd0cb61834308861515e62b8c53a9145157a3d3c04c89b5151e2144421806a84672c041cc8b1513d203040ee945a8347265c428898d16ca263c47284230a75030611980c11632516c0d187eb0d0e4cac54746878d0e2c440d180c1163204645688b1301322af40588b172b6e2ffc245468781822c640d18f9328b5174e08c8d4b15a1) (ReplayFast.packedGroup 6 0x2c7a0d1cfdd0bd905764eb860d13b504263188635031249da002c00d0f22074c0ed942b000a2b64567861103ba2b2a002c791021223240e991c903b60574a158005158e068c5584005800a00343c881091192074c8e481db02ba50ac5578ac50347108c0ee8262800b00343c881091192074c0ed815d10621f740d18aa5000a263c30687f128422a8c7a18f46800b23243c881db02ba2a7408488310fb61f64a1581d300822ff40028c0923462a0c4c1936522ea4d3c12d94c100c9068ea15804100d60db496681a315762afc2e3868d03ba09ba147c6ef0f89076e3c881091192074c21081db277647249db826285171bbc7be42638dea0034020806b0452043440b826304da0a2c4f7886916122bac56c8ac516662c7c2e383d90d1a33c406a88ff12fe21d4109821101f603e447b895111ce34041d783b1026e0a3c44a85e1035e09d423e428f916220ec7ea90f8851708a4145826f0b7a171c77a8b0b157645d4444805085174d2c346944884df09bc3088ab72432329a137d2a7169509b6006959684c70034acb826306da37f2131c00d28663d1c020806b045227bc4348b0915d62b645628b33163e171c27d83d90d1a23fc4bf8875125e25744a888e718b234041d88343042204dc30484cd0cb62bec4759174846b00348df8aaf0eb62b62114c00d26c1076e3398ff483b30034a6441d383a64e6c2d887911e5220ac1748c0d2186395a0e9c00d0f2250acaba950729320e742339360821300343c8874526ea16c434f8715008216dc25d8547070e0424a5194c8833700346918c2f0fe20d4a0c9c19300fe020c22e8309008243dc96a82c107b5064ea2d93b0823b003453240b7801a2ccc59392ed163d00ae006811d061211743f583610056388480d82bd1ca2013c1ad822907161b3c0ce84e526c100ae184845d0fd604741b0802b03be0af41df881880570104184845d0fd6066c1e88e89032605c40ab80b7005604741ad87e503a60dfc9c441d388ba04748c5402b801a0c2422e83d102e21fac08e835b06fe0e2c608841f033a00ac9b0419d801a508a0cdc7eb0f75047622e83090082047417683c8823b0c24020845d023a066c16090f683372064136805f0335047622e830900820674131811c833b4e340c9411da8b64c7c184804108ba1fdc90b819d020204745a08012833b1fac3dd945b263e4dbc0824193879209bc1e84185898247820a6c3110299022e38b808b0e2905cea2d883682bb33243dd4147841a1ee20a2c3771501048e133845905bd046e3cc8012821f00344f78ac5164e04f409b868681d3003456e8ad715b24a0c5f28363237e2cec1c18b832941035617b9056815f0f4c0f593ea801b2d54006406980de48ea019c04100d50086197958c802f1bfc49086fc802b1a3482d822c801b005c0348021001a2a2c00b80690ffe005401984050956145a006c00d002d0086202811b0246008400a80af21ce3bcc5c280331e42547406a40af8236048c05740d5802e0084a3687ff002a03a411a8acf13b62a3453980d50bde296c0878c4e8247005c3ff8015006612ac6d5411b802e1ffc00a80e90066046c2558c232796184c26a8106823702bc00a80e9002e008411a803321ce3c845c28ef324ae54746e9806b21e626bc4d68d270bde2dfc53340af802e1ffc00a800d2ca900860108033002e38fc0064021802e00840578a870ffe00540748033091e12ac94140af96ea4ac2027c1db0515008652c875d004202bc35584050edd008620280af0d5611cc01080331b1e005400b8535001a14ac6d586bd009d02e66d98250815f1fbc05780150dcd02be00b8c53170a10bc05c89af119602bc08d8123028a0bbc1b28bd50c45051601089d115be4aa2091c0af004205144e8411b80422744034803315ee1c8c31740af98a62e1421780b9135a2ff44d78d2300d20084057811b02462bcc4eb8af715e24fc4401880522f6384c1ca865307d60bec343411b8042314c5c2842f017226b45fe8b59135e348c019811b1522308c9ee411b98a62e1421780b9135a00845fe8b59135e348c56f81451e2a4fea057c81700421fbc05785868173205c01095d9103a02be56f8ea2805f0bbc5304021815e00bc34f801700d200844698d3b0efd02be00b806926be0054010803311a6145c30c8dbb151501ee256884080630bbc1b28c9d20be079c69689af135a213c0e988cb11fa18cc318809f030a12b4420888b02ba157c09f4021804200c407284ed0ba238340b8801903260a3c341403180663cf4018807b015e53d203dc031006627d435283c700f61c6c2598f33006200cc4fa83c70d4a01ec38d84b3060606742f9407b806627d4181807b0be202ec0b991de80f701ec018c0330062008408d80b90e120f3414d85ed09b632ca05cc033004200c408d89f5028e07642f984db017201920ecc033004200c408d814713ea0c0c0cec0bb23be00cc4fa817380621dc4019801518a603a47498017060605cc4638be1103a00346a94173806614d400a830318a62e140b981d906ca06720ecc173002a00cc29a80170606314c5c291c5033b1014790965482e700cc749801706061e7a0a3c033004200c408d86a50be205dc0b983cd04ce1c4400a8b410026569c01994510fe9046e1888d3729e902e63f083110966538a03dc05f00f500c605c83110042))) (q (q (ReplayFast.packedGroup 6 0x71c61f89671af2128c5b2805522ce2eb47f881f30a5a227c45488b110be20ec10a82510276109c2e782fb013603dc053404184c610940a7851f008220dc83b8cbe908718440494837829e098c28f80b1008120c6549826315320104a368d4519e91e1634a90d726f9174e34a878517b109c637182e503fe1f1c13882050ba509c61608270905b19346be410991fa362446b82fb0d0e0422415cf0b275d209e4c78ba51319208637486ce884b109454645658c9a17044cc4425884a098c78a8564884b2a24af38262829f053c2128a8c8ff34adcab3414f829e098c3fc945b1f72559a0a7c821029d1ffe2e38a8c829f00cc5468a8313862a543ff814f0842113494692570ae6359a410ca8d08ce2a2430882628fff1fc41314135826a516a3fcc45505ba1fda212c2630c2a299c13cc1c126f251fa0a7c98f0f52053c21287f91519053e5468a8308e600cc3fc88350ee2053c940951e829f1ea454c8995171a35e44c7896717fa270c54992a9029e53343c395d7167a05ac13c8651107d10960198a8d0b8e20d4212951f1c825a8c54947f9a8b6098c16e87f9073a558a3fcd45b08aa098c24e81c12ac51fde1b190792acd09ae3cb826a8bdf0c541ba85ef00de29fa3fac5c120b6431a3f6c39d093e05dc093479585e240ea2adc7af0ab61eca05acacf0a3e2a1c1ba8a6d016a184456586ef0092498c2dc88850a0628c43008ed30521164e2e894e6816b2b3c7308a8706ea29b428f83630f2a02d4567804901a6004c3fc84c10b261394300459395ae2b4c2c987f515ba1fb4411866c8feb2b5c569859328b61fdc3b8879b0ffd164e2c988210fea208e62e8d2527792086019854327221ffe8c88ad48ff316b428e85230b2e140c2c78a310dd21fde3f687f589e22b723f7c99d240d1fb65698ad718ba2e344d893bd0c021e7e2e886408f2b147c543837514da0d8c02480d309e62b3c3ca879f0c0227942fd87ed0a3a400c2d680130436021c2f687190bee1f7caa393088fdb18042728ad30d1a130454387ed248e25445c089a52ada2ad46a68adb12fe0c5c40247ed95ae1c7c399880d0abd1fa60fd82c28f4b012428e90030b6616b404392f90de51e7e300801d09ae56fa3cacded0c010b564ea82d480ab015c02a401f86fa007a000c2f3000119ee660933e82131f5408446478f2a2032253c063094d022e29d808a80071c8c001409180be0242310c6210cf50066310801882af18840ab45478c42151a2a5c6210a9501ae323806a8c83190403546438c8601aa0a9c15300d505260a4806a8a7f14fc035414b829601aa0a8c15100d514e629c806a8ce319c4035466d8cda01aa2a1c54300d515162a2806a8a7b14f403545d78bae01aa2e8c5d100d5016e013891680ab015402d4037885e00da00fc301003d00060008a548f2b34cc40842238722088a2bec2c70af908de18082368f230184a60477f870a3a4239bc3730e6d1dbe843826e8ebb2f5c0e9475ba80a1b9a0aec15d07651d1e3719014871b17041c64743804a366a394c0d70f291c66072957c81134cbc0444713870233aa014c029173d1c460138b868e1f00a452e44c5889e49e2187c38109890b0e18782c28163451405841138d46044a385c37f1e390d961b291c48e13009c63f46f386124f2235ec07f218119161bf8d76896f159c25b42d988920b621c1c397070518f63f481d28c67357c1a1462fac160d32142c2851fa5188e351895a8c3344a415e4601aae60e222f7d1690de11636a1b82ec8b17580416f4583921e0eca2bbd4e503a51416aff826e88f751bc37343a3aafe1b9a122c1972701064630683b2816b147c05a80d7159e064426b9552816b147c543837514da2b3c10d804906c60e8cabf8ee7016a0d5c1ac87d90fb618345668f15010e17c42f680db09ae18acaa39610816b108415c8961048a02d4374806b19462b4a1d1c7eb26410646778957280a321148b840438c8a01aa020c041151a2a1c1bb8a670a3e010c934912b075a4eba020ca930abe01041d185832afd010e5468a870abe0ddc533851f00d601440218a9b03262a14a36819112ba2ff46ce90c7029e184438f850515161d1c544419186ee299c0218a9b03262a14549833f19162a240c883ad8dde261c394419195261a5454a814f2552378c36a93f51bca35ac4d189a70aee0a8c23b847b049e21d45f383ad0cc218040c84043952644744d786111a462a240248d0909e6010c2c1ca952552000a1d1ca8706ee299c28f8363151a4ebc54680b5009239bc2dc888501a619b42c786450d0205b41d185658c1a2a2a2afca9905da0dcc56d406d940a01b44d6400d801a3c4a29ac00d12d914ae006863c8a3f00347a34511801a147a0fec00d03f913a60068868899b00345a944bf801a160a25ec00d1e8112ee00692a086a700341a944b3801a1442098c00d026112b60068d3c895700347e84493801a5a52247c00d2cbd12360068fb4816b003405a447d801a34c222bc00d1a0d112e0069458880b0034a5743ff801a503a1edc00d230d0f1e006935687870034a1743c1801a535a1dcc00d28ed0ed600689f0876700344f74389801a2b621afc00d164d0d360068aae8687003459642ed801a2cca16fc00d15d50af60068b0884df003457d4263801a2a5a12dc00d14f9077600687ec83b7003437941d3801a) (ReplayFast.packedGroup 6 0xf14382852500d50b6e1af803302260c0c22b82db078a54fc6a78a411842261a1e2c303078a052c0a981510d4608041828b3f1c4209748d08335024201942d586dd8cda1a0216dc0330dce0d341d982da82270c0c01984570dce0d341d983c901120f3c520811302a60b6e250803528f50a2638f82410072480c17680ef095a0c0c019828905b60f2404483cf1482044c294c14b02a6019429c85b709ba15c216dc71f0482480c124803900660bb422b838906be1b9c04a826f069a0ecc16d42898e3e090401c920305da03bc01984ad0606115c1c4835f0dce0254137834d07660a24104829d04920b6e006869528f643f48ed82f905f626bc4d683ed1256259c0f185e90e0a244441d8529214100e638f803912b50a2614482db277d1b3e16f81098c160af201cc0390dce0034084469d8dc60ba40dc8c611f21042607789d10dc600e404a826f0c9a170412083a706be1c7c08482e925223184a6e93031f3e27340df900c82131b9c398834d07660e2422b91db103a0fb44d681e3110e042201cc24101de02544e8835f0e3e00e22a5c60b05bd00e63dd854b071200e464882628a970af4137844d256e0a5e307825a84830254137834d06be1c7c37884e904820a5c7f684ad05da152c01985c10d2a25fc46382e900763034131847d219a4adc12d454b8a961bc41a686e708720d7c274947a8a97025442e826e89f30d9c12d448b8cb6190a189c69d0e850a5e1208313084909c686c8a62848309c428f8263069a1bc41c48423012a09bc1af8fed095a0bb403789ad048200cc2e0806f11aa1cc435583d5069a108c1d991310d2a0844ab68795118e03242a5921c84e309c42568cc1084909c61a686f10712108c274809504de0d7c1d9871f040e09c434a86e3191e3304648890f0d9e1f7c3f086a105da13041ec829700662ce432685c110d607f443a865b124e239ca43882f0bd20ec44a48882852f0e241af869508461b9c43690fc84e303bc0f282ec848343f4373409584e210444c1871f012a122c274409586be1a54138871f069a260c14b8411101a0bb43978731071225b416f83b309161bc41ec84230dc62e0c10389070ffa243c12d804b046a1be404a84f9041a0904172806502b20af40f18b4522f913e621186951b7e235446c88e5171a0ec41d786f7049a1b7427c84f510d11be621181c50422093c03c83af16e6239c1b18d271b7d09c61af871f069a260c14b8411101a0bb4397873107121aac1d982630896147c17788350dce00cc01c86f1082e108c03788d50df248740f58dbf04221b8c13881f50ffa0194452815910b51be637883b3118e238c1d883af026e1be41278b5b142607f201cc033069a0bbc3dd82bd0fb2171c34a897f118e1b8c01c4835869a0bbc39886ab076610bc3378935178e071c47d81610a9707d44518b5a882303bc7f682ec856f17dc2f680bb0fbe1044366881304c6147c15b429793060a5c189c0ef197a0bb214bc9830e3e0c4c14b806100c616dc994867f0ae20c342e885910a950a5e38f8983062625b441a90ab052e17da41ac7990476096a3ccc2bd0c260b7a189c98309ce25b438f898513321b9c41a8c0d27f20c4c00986c50f321f1a41ac2e705c20194a2d81bf0d050c4e60693f908fa004c189849b28f220d24ccc8171332273611d86e305d24d0c02594dd058a09024ccc81709ce1b1435f82e926861d1ca6e82c71c7126164c1896d069a26142738d3f05da4c3413193030de201bc4d6835f0066174437385f12826196c33f8fb90b623cd44c3cda90085261638f89850dce261ca2d87992685261e16f8fb904b6184c15e498589ce34fc176930d04c64c0c378806f135a0d34502865f0579260e38f896092db1c7c78a8961901a12b24adc80d05d9252e1ea86f086c300fc1b049458bae19024a1c6e3121d0f3637187cf29ba1f1c16382c1079a0f240a587e1198e1d1a490c2e52305245e1e983d5122b3704131420f8d2a28a47099663041e1322487c6a31b6d02e615580b8920f1a8426f86c691db322415e448b8dc6122a475c3d307d2204c17648c9948e43f2245c207191e122c36748bf85de1bc40c9834c915310b403c48978a4a1902445c42d02a52216a05953f009d220e05d920e90db12344d748699082289a42ec5bf0579213e274926e909317c42e8884b109217b2425c6412a2a01aa424cda51b525644321483784c60d3428f91c29063284c41c47ff8b8e0af22a7c8fd0a9e14b4318454f91fa23fc7ef82fd147d029e53d8ad715f20f6405344d195ae153c56a4427884e2c1a21dc2290232528a213cb050e462c2a212c35f06861c840e9414f960a1c8458140f792e62be2077c35f0e460d0a053c37701dd0106020842504c603dc3f8898f18fa3bec053925711fe1ffc01940a7814e4d7c02040f78082053c07b40a7829e010405380f79df6147a053c9c3029e2a1c2128263152201040028a9515321ccc63e8d1100662d3c32686510ca61fc44c78bfd187e1ac440283eb2bce20e448184d100121c42020c263084a2a440a78a8700662a4c02080a701ee2a6441889d10fe2351c4c7864d187e2a2c3dd843b142103de01987ff04c6109402087f1131e2a4c01988d7029e2a1c05380f7228a2a1207bc3a720ee495a053ca9304c62a4463e89c3152a44ac66187f1213234444c78995131a)) (q (ReplayFast.packedGroup 6 0x1b32212cfbb065110761fb83f92651104628786da87f7103420783fb187a16dc5e68c1727d21462095c12b26721a0a096c12d0b160d34205c6110c3104b61a6956700920d3428f836303821044096840b0b661ab43fb849905c605dc981841c8823559c28f8363009232dc0e093392529102e1b180490a3e070465b81a122f10efeab3851f0ff2589493185950cf10cc62e88f0a86270af41ba8a72858b1ba402484b884d70bbc17882399562064c563422185da157c62041959872174416f8331223900e601c8410812b245c6fc40398072260c0ca809504de0884373919728b5088615e8f1505be196c162409584d61b9c15e871f012a203417685db06be1cbc39883890766088430582df1a1213cc931819c84432e3469189b122020c4a0cac35f0e3e00e404a822113062034176872f0e62065411c86f1077e102c37343bf871200346b989ad00de245211cc2bd06be1a540c986e7001a450416f82390c820efc2f6867f0b6236a20cac2bd101a065437881930dce003421284fb22820b7a212c2bd05da0e24212835e895b510c114444f82a6190a212c6f10d2a0ecc36a949312ba2e3469184310866259c4d89101223a0c4c43186410c8609bc459852502e21c1412881c502a614e4897842c882f45d4114440b8fd620cc2788797139109162149492832b20341d38417191e117c3419331048a06541bf8a5e851f16e414743878c26096a110c71f101a08842564361857a08e688e8d251911088638f803908160d7c373800d044216c420586e70d2a19fc32d859910360e1c15e89af04720b7a110c03908161b9c006809506be1c7c40682ed0e621cbc110836105be16e437096e3070d0d8634a838907660af46448b8d1a4626c488e91010ba20c4c137422188161b9c006835f0d2a004c3d3838705be0884210881d135e348c476422188161b8c3f187db0fbe537436486c7096a08840fd836088171f6c9cc934c878b4514378438d8b8210a441289ad11fa0e342a743bf85820b7a19dc381246d0c4e4d189af11910b161af800d2a1d09ae83b803883c7560c52641df934626746028874812b078c01c8fb904b6025422781de812b1c7c406833b06be0efc0dc8695058a09bc0f18fb9012a1bc401c82bd04d6004c65c82e10dce125c189837d04c509ae15e833b06be1a54162826f03c63ee404a86f1007209ac37383131c3a098a1dfc1e30d050dae1b5852086934a44025957b29b90cee1af8695058a09bc19d840b113212b41a3cf1504510cee131826f06761bc438f803903c60af465c86e7068e4d141894347901a4e1a19dc1e31f720252189c00d095a0bb478a806f28e20b7a162c5db057a078c0ce81c126da152a0f1c71f12c232f40f142c18c1609ba144d4c50c41078e37181e28483254c11441e380720d7c38f824128fa078c3b887830f8e1b9c170942a83c700e438f824128fa0d7c176869503c6004c1708bb50f9e16e412982df04c60254378806f12ba23b2120c5b10b321f120f1c675298a4d0a0efc1df1fea004a0efc1b90d0a16e43cc40958e3e38bc01c84ad012a4c0c0ef87d9251208a20efc19306121b8c17484c529b9044e17082c50f9503b617082c10f95025601c82e9088e0e1424b40398482044c0ef8e03069a098c01c81130482077c65e82ed06be03bc04a826f01da10840f1828904b61a5442e8c0685b719c494042898382082414480130ce209c434285b726050a260e082e11fca522a104c5b10db9078e01c80330dce0d340768441087e098c089824103be32f417680ef06be0ecc38f83d307e2078c42f8573041109c60a8867107961f8c321420984121a74009420980660b841e640ed8e3e090408981df007232f417680ef05120d3413182ef00661b9c006835f0e62025413783b3041209c41e983f1103a34ac0f189af1a4e3b8c1a4823b04b634bc07681c710750a26131834d06ce1b8c174825b12f6124495b427185de32f4176872f0e6200cc3738209064a09c442e82ef1f6109c634d8312841300cc37383a707662334463896b17c22d9441283470cb64b9c2de87d10b8a170c32085250e0a40b40e78dd883bf044c120871f1c5e12b2089c241022612b48a2842482270d34089826305de147c01c803308ae0e241af86e70482025413783b30e3e1aac0ef82ed228a23ac1a185871f1e1c9c3928d2b135e232c7718cdf04e1077e13182ef07120ecc398872f089628ec337893511963b8c86c80c914c5044e38f82410072480c01982ed08ae0e241af86e7012a09bc1a683b30226003487e89af135a348c5fe91bb03c6384c4a741138e3e090401c920305da03bc256830303be044c05d833b060a0824294888483bf0d7c38f82410072480c176873101de12b4019830308ae1b9c1d3809504de0d341d983d322c216dc0ef82db1cda15c4144800d0bae14e4a3d91db02a60be432b83d10c86078c610829f91620a7c12842db8066115c373835f0ace137416d81530c460834006942485b70c0c01983d100d6010c3ef85d718420804a1341dfa2c216dc01986e704920efc144856700d6010c3ef85d70ce219b410081df23410a261af8571001a149434a893921f9044e38f82410072480c17680ef095a00cc22b835f0dce0254137834d07660a2432b8b5b0226092416d8e6d001a175c34a947b21fa00d44d684a112ce) (q (ReplayFast.packedGroup 6 0x20e402e8e131d7624645098ba687ef023c1a1847b077e168c2d0812d04c60bb41d9866507ee10444ae8b8d17fa26c47b88e4f235e1b7c40e43f78682084c64f91db10c61cec1f88706877f1684047812d04c60bb4af286f10286147c0418363089214ac01c8d6d1c7a327c4d1843f0882348c712960e813f023c096826305da11ec0a1851f0686020c1b195e50de207041d984731f4600e439981d30892027c1df89ad13622ff46bc8f79100d0efe8d7881b0cca198c1df409f9f46579437887230e761ce417783b308e61084248881d23b615cc4d789ad13620fc46938d2311fa35e441c805d0f66246441f82a3069e5b0475d8a13108214c404f863485c70b8c1fb82610ae9112634f81c10816124422483f72d3111260e0840f0a7a4c0c0938064881f55848bf80130bae19c4320440b8a8645fc28c43bf9f461cec39c807710c6230c38382d107e236d43d9407580ea19aa1dac779068509c632d8640834b1c5431d853d00c9023e0d2808f021604b41b480410816162c78a9654845f378c4ce859d17c2382c34041a5877e1482085c0831019023e91285048107147c0a1808f06c6020c1748fa1045e4adc0e08fe50d061a2403281a50b621f043f68c51047e042c105424780921bbc8e58299048d050e096956709f2098a07dc0fb01f21332047c271011e020c0a183fe817f0ecc42f84cd017e1782047c27102560b7c041851f057a023c3b296031f6608bc426860b0a09023e0198271057a171c041812b05be04b413182ef0686147c0478f85076a12f484a408f8a3e00cc041812b04e20b7c096826305de15dc38f85051c4e0d7c047881082570d8c28f8049038204aa1b3c2ef11fe25fc4398fa512ee26b44a8896b0f5e34645ae86b30e5a1bfc82a8f9b03de15fa16ecc3f17fa1432138c083025a0da402096550287020c28f8143037707041178b790ed1050e747851e824f052c9d981790bae0334052c54500d5020e0a1850501063c542c540838286141405295670a3e0d8c041876703761fe450385a88107142c09680a506d2049c29595670106147c88881c104e21d849a3427180822a6c0018a98824f050c28280a52ace020c28f83630e8a1d3c81f81bb06aa036c2dd85a91826049a0a1c6190c1a029604186ab025a147c1b1826305de0d9c12d854f08f6050c17487570ece1d643a282ed037614a4295815904b60ecc38f827109221bc403783df240e52ac90889ad169a268c0c4824b049e093440e8c1f1196217c43186fb10f2227c43a81f512c602943aa427183760ba438f849507a620144ce8be1001a20720a1c40f05da153c1a1847b025a098c1b3825b01061c7c28f83630382050c00982dd04e226b42249147092911261b1851f0e3e098c207854f05da04b41b3825b0382020c0a1801305ba09c44d6834308f6159c2a7840f08f61c7c17683630a3e098c096836704b60704041814300260b7413889ad06860fe4981903f0ada170c295427197fa01bc40286f107a6112424a4143825a147c20782ed0a9e0d0c23d871f02860f4c402899d17c209c43a793030acf3b1437842718a9e103c23d871f05da050c1e98805133a2f8414d812d04c60d9c12d851f03820d0c295876b1a3215b473541438a3e04b4041826306ce096c2a7847b0686103c17685ab03821c7c1b19699028640fc032852b0ada170c4d68bfd078e09c48c4856704dd170e7358d188287147c09682630106153c23d8343081e0bb42d5871f028626b415e877916ba447413886f0828704b4131836704b6147c0e08bfd00de1bc40a1827112aa462428245ab89221bc403789ad1d89103e096826306ce096c041851f06c6300c3b0840f0b5643bc16e8013251606846fd85ba8b57147c3b083630d59153e28f808308fa04b4131836704b60d8c0e0849d05ba004ca2d9122810704b428f808300820da41b3825b0ce63ee2117c2e3053643ba041c47b0a9e0204096851f06c6020cab383692222070465e8a99045e16a481f80030a5516a606d85f123fa049a117c51f0106559c0e08505045e165602486e90b5a39f4340422f8c2e162a041c47b0a9e04b428f83630686098c177836704b607040418c03207e0bb429585870ace1414117859500ca16a434045958d2a1c7c03182e30a52327ca3d83950c9a16f444b4567a07e161c1a1871f032a4ca42b386c10bd906560ca82bc8acf070403182e31d5a14a42b3820d0cb62fd2112c65f044908be32d866d044b193471e40838a3e04b4131836704b607042a7834308f6020438f836300c2017c0418cbd0ed60bb415e9179059608bc112877920d21ebc1ef89750de22f843dc93bd0a310ad632f85c709f6215a041c12d04c60d9c12d851f0106103c15a408386c6147c096806104c60d9c12d81c108f614a40ac854f06860ecc38f847305da020c37482df0ef220744d789ad1362348c5fe8d791ee21ebc3d685a3107e084c36d84fb0579020e1b1851f025a0184131836704b6070423d852902b20ecc0418473057a264416f877909f620744d789ad1362348c5fe8d790db63dc43d787ad042635622b3c1c10ef258dc40e454f825a147c17486e30a9e098c1b3827b04b5153e28f82e904f6559a294c4210872125498186f082370ba48b5897b02351486205858a8a33175c26ec543098b19b432044b9a606107427380e503f6) (ReplayFast.packedGroup 6 0xd8c10c8da289a7365c61788750d660c643f844958dce024c30a881115020d0420643b796461a3c37385bd0fe2263c47f8c3f12ce2ff437a84b9062a040c1778ab305ea2c8c34783b703d63fb435943b781ca0864591872d0dce024c3f187db0fbe07a41248495076e28541c594ba897328945ac8b36892b1a3c2e886f501ca07144fb88130e3e1bfc381868702b230f45f6447d8dce2cac2208b230fe2263c61f847508f73c0c4094475988a0c5407285bd07a611d405d85f709c24be40818e8488eb0c543738f170656040c17781eb05862aca220c31516563a3c1d186e70e9a110457784e51a2d110642186e6835b06b452940cb8ba217c204dc09b019510ae2158776886f2b4c26886b0886b1da4212c0650be205dc40944118dea00e41d986fd1bd61bfa1fdc26f0b821bd401c83b310e621d4936896b127a10f437f80170c9e05ba1fbc34d109e1bc21c6c65b22810d3e2148825071a26b412588ba868307045c8433d8a861902168c23d047e1bbc02542a5860e3fa403c42a38fc21a9c352929285435afc425833c84631f8c7f480e4828714f438d412d840e2d5c499408f80d619040cf8d8c81071934920406d829608bc681815280bb023c28f805d06c6050c23a81c100da00cc95b83fb05da098c09693030de201bc4ae8bcd01064a4416f847b057a08c49a185771ae2003411784eb0c161a0c13786710bee54b40684231811e147c02e8363028611d40e0806d00664adc1fd82ed04c604b498186f100de26b4210847b0ee2424c412412da70e0824248406d8a3e0174047814306c601b417681c108ea4adc2068f3907f501b6047806d0de2147c0a1805d06c6070423a8fe5260501b604782bd0a3e050c041812d04c60174118847b0cbe01b2118c2e9181a11f495b422f8a8a1a9438a4213887e1e3c109893e825701bc943405d80ba04ac0a141b58a7a569a085c5c11d76134a04fc81512a616cc206407b8a86124202ec10b00b901c67d98dad0fb200cc226807b013e126424e945b0ee24c0c833856b0d1a074c11782310d99017602e808f05da0d0c04181430a3e0d8c038844d036a15dc39982a103823ecc24e84990fb20b2c1e9809f0ee23792150c08f05da0d0c0da85770e660b7c131852b097a0b744ae827d9c4a0af20dac05d00e2147c019808f05be0d0c096826305de020c0a18363036a14ac34a877304eb419c15e41b5889a1a7c03d81b50382516c24e849904624c0c2b586cc836b1a7c04f951f036a08be34f807b089a516c24c93030ad61b1a04fc07b089a50aa03dc2670f3a1c5a038c08f00e2074c17682630de201bc4ae805d00660b7c1a1812d05de0ecc041851f00f600e439c873b0e461a7c04f822f0ee21c5c124952f11ce227413a89a71c9e1c2443a8fb30b8e36b2117c6f100de25741ef803305de0ecc709822f114607d413a952f27fa54241558341086e22cc7ab886284eb1bc41ef803311ce227446589a70652431c05d826f17863eca117c3df116a20e4a848fbf1c9d027e09d8137027a1c1c41c80c51c26210434b84f50da901ee047834305be0bb413186f100de25dc1ef805d006604b417783b30286043490381ed134601ec90894ab013e0ab41508de4813f04f409d88cb07be218c430887b013e1a640e487f5084901ee04782630de20bb4903899d11c6268c1a1806f12ee0b7c0f6807103a625741ef805d006604b417783b30106147c2398341086a10dc1a9885f10c21a7c45e807b2a5e04f404f86990ffe07f204fca131f7a210203dc2490e2e1dc46f2827505a101c604782ed04c61bc4037897712ba017401982df06860ecc0968733240e268c4ce8d97215242fc3468bbf248e07f40f784c30b9e219c266843729550176047834308f61de404f81430a3e070423d808f05da0b7c1a1826307ee01741f78f710e7608ba02ec1430a3e070423d808f05da04b413182ef0766020c2398363082226bc4d689b11a4e01bc6bc86f100ba14143d687b300721ce4165883f0d3e1124171843f054619341a7826f01d60c3425c8fcf26361254a7a80d1054a124202ec08f05da098c23d8411135a01bc37889b11af2259c4d78d270286147c0e08083025a0d8c2ce85a10b4609f402e864d04de0c34340831100e200e434f82e309723f3c72e94f50c4203945a0853a80e3196c1d98847111a20e403788fd05de11cc3d7883f00e210fc151834f057a03ac2e380f922f64c6c09f80d10c6e071403d405d811e0ecc02e891905da04b413182ef0106050c28f847306c61124447852b00723b8c59e852f107e0a84380427d88e60fc432984f904f910460a1851f0382023c1768263010604b41b191af103620745ae865b08821bc4649865b084214341d9810d08e61414208450d8382153432a8651260609bcb4c8fcf061a174490d844e8a0b0fc43298de309f3112401c4411907e25f438387b310aa218c4bc80230cc6243428985e5111d0fde04783fe877f46bc40d8a03103909f64028de5133a2f848d7881d05aa110435b409f88f6023c17682df068604b413182ef0766147c239809f0b42168c1df85770e66200c64f89a3134a10fc2208d97119635e403b885f0f5e230c168805707de09f435c83290982452409843bf811e0d0c23d83bf0b461684176812d04c60bbc1d983f7103638f425d89af135a0fbc1f88d2311fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58654d93c5151904de1b980b4805f17440728093005e030432f87b681830edc595402f95362a4c8848a94805b2044406802d187a05d4826880d102200b46d38fe10452203429581b2805b00b44068d99102200cc01782bb0b6a191c2fb8d0d003a1f6c27284e120a62ce403287690a8e05d434186752a3e2d7a017c02d101a20440178b610ea64e4a017c02d101a08a40178c030ec22d9a017c1b301ca1f8c4068d990066104c3b48cbf1baa15b45c8867f036e19cca2d801927762e72016c0c1005a00bc2dc8689008f06f461e880c805f00b406082c5008e104c0178263069a0bbc15e83430dce074c220841304c61b9c1c4802d018217c42f6935f0176036c26b86f11caa18ac06883d5051a1a9c41b92c102c2231a023c413005e098c1a682ef057a0d0c3738457071200b4060835f1f1e26bc4658d2719d2011c27289ed18060ada023c35f1f1e26bc0e984bd10ea181c3028d80805f00b4060841300ba00bc54d8ab305de011c59185670fe21bd44c78137076311d423e8e5509825502023cf0b09ca27b46018d16805f0304209805d005e011c9af92571de604dc2e8853f012504de2f880bb01b640bc72a4047818200b4017810d082601745438a951aa62a343f8898f131a265c4728be110a2011c84685d10be230c405d80db1caa0f4c97c848127c2495c3c0815b076100be209805d005e1484615852e805f104c02e802f0a1a1742017c02d18624012016c0c1021a104c02e802d239245142c992571de600bc1d98389069a0b7c373826306be1bc409b8bbb29cd04de1ea90f30cbe26bc4d689b1136a417c69388e510a203e483e8d21075e120486b813702b6093c12581a90d0e1e2427b8f870b0900be01691451de60304a148fe10826451492b8593239200bc1de85f10bee141440643bda28a104c92b805d0176036c61e902f102905865f087711bfd00be77f8bb0805b00b415e8413005a098c1c480c108ae1b9c02e834d077a00bc37883d505de058434f84250fc6174407290f311e626b410688e5075e07ec983442588262f446e4874d0d3e0c341ea82ef00ba17c421280bb01a2097c38b8771287237fa0b0c2630de20f54177834303a60584220c5bd0ba2197c6c141618be217b405d8f69064a212c94f88c6805f0af41a68389082601740178bd10e9a162c97c85d109ce43cc5fd82b6805f53ac13182ef076604342ed81d3022e39545b083d325f2032c879865f22f626bc4da905f0d22232c42880f9005e0c940b08480877b0d0c1af8f8f135e348c27c40a19ed2460438d402d8182104c02e83bd0dea00b45e883d30142495c2e18a9b1e2e02ec22085f08b8703041de802d01423bcc20985c30ba2024c87989af185e17163088acb1ac22a222e1c41317a2495c1e9805d0be202ec78b95e881431d342c580e503f64bf2016c3bd01820434209805d0bb61fc44c6899716ca21440508a9b15ba2acc17785c31de62b2467483d5005a3c5c0b08871258a026a2e1c1171caa2d841e98f17017617c42fb8d0d01ca3da48b240a1882601743f8898d16ca2f844c783bd018204342d48ef3141a207432d85c321e6199455280a11575170e2e88f6b0c8116a608b94eb1caa2d8497c80cb0b52197c65285ab81ca510a2d4ce5525f2024c324826916d23cf2023cd53008d032e29e80cb22fe03421dec0c1077a0ee4209805d0b52162c290850d985614322d4c05d012618441368acb15d2168e2178be48b1717b450f84e70d824bea1dec41300ba1fc44c68be1077a159e54d8b2b0eb60edc7f543bd8a1a17442f68f690c82196c1de40c184520304257c5b9203a1a240ba8810818308a4209805d01820e241a684570dce0d0c15e826305de096c68788d51a4e31144d78f8f21e60d7c2e885f10176100c4a5832484bb4be41888435207a204a060c2291e2a097437a822908260174a10898d16ca030454d84af080617c41f0c5f7098211f2060c413284226342c5899710a22d945f0898f188a30fc12e822900ba168c92b8ef30a520f846ff95710ace43cc5468acf154a2aec39b919307aa338406045a3880617c490980e50cbe3292201cf350b4605dc20192150575168e72a93b300be0aea2c5cb6517c2097411484130ba217b42f884d71e6a01ac32185430cb619c4009858b141a12ba2c5c58b062254fa12ec41304ba50844c68be10a1a52f212ec5d10bda17c479a825c8b17174497c8b9b20a63d94035457781722eb22baca7314d65234540456bac462cc20d6c47f035a12022b3ca7321e62a020d6c1ab0359153e59890f3160d14fe61590f2895f2b7454084af156514862e88848895f2b2467d8b0c84bb01ac6d2864281130974257808900311436290850d159d14be2978ad5159e442456b452f8a5e2c14583919d157514be32f90f31e9e53fc8848ac2898b14fc262452b8a0a17da294d5211585148632f83bc8a1b2c145528b07085e3e3a282c4b52241104e88a81e5198220344088413022a15bc2b6901d01ba17da27cc27d05bd08f6537837715950216121823d0dde0212236c7db01ca2e64185c21906150ae645b80648343086450a835d047a068415c846c89eb21144574495801a35c2202c1c11fc90ede18a840515ba0e8c1db440596461a3c37a86e7062a03943ed85bd0bb627dc24a8a25166e134c4d1920717122b244c787f1080a) (ReplayFast.packedGroup 6 0x29cc119830f12a216cc2b78493178a3b0a15dd4f11d4a0d642108e09049218342008af715ea0aa45d69569057625a21acc60d1d4a100457a82a9299e55a44d782bb9b2e08ca132c91f04c90aa61548c2d15450ade0a58064852b1754009428f8ce2004a146c6ed0f6509965d5804514a61ed212fc69f0e9a102c40a840f0a7a4be212ec65b128908fe4b98af515161a3c09b87f11a22263c4ca898d03e207bc4b38d7917c206820fbc68f060610043f88d11131a07ac5f0833508e216920f4c1e905be0af401682c083d300b4a5141a19a323e3c3ba919f031e15da09dcb3f01c640aa099c5d7089d04860f596c8823f0bcc1cc4017876600e41af8773002d035e09d96e081970bc45098a3f116a561441c40c189e6346a050cac31b0a2c92044d0a9171e255a043c3e7175501f6429853680db14f4035802f80da0544a23402d882600b40179077102202c46cc880d1df63724032876902ee05d46568dc9073500be01780a1010e3f8403e40878b2645042dc8689037a06dc61e86210b320a3a03ec413005e47248a2859301120304072880d010e01f2060c02f014217c406d8c3d102a0f4c05d9145082657a409b80c104ca3c5a060c02f0142164c2e38413228a4724af485f101b630f440a83d3017618445738ae5156e1a3c3ca40a1805e12bc114408987121b9c13182bd0de212f41788cfe810f59b4408403dabde2a22017c02f1e2a021c07285d10b7a1f7c017841301121b9c1a18263057a074c32f803d01421bc41788d828143074c2098343005a37b406589af1b2e02844118d550d1a13cc10687b907161e940f58e06814326b44b389af1b2e074c1a1803906be12f42c38bad049208646b281e8807b022415e80870ba21b9c32f81d30826098c1a18389076603940e2825b06e2028437882f107aa10a47a7803d22f626bc4d689b50d1e1a4446588e510a2210419183af08fe22d41668fd4814302240e982bd0dce104c04380e50ba200bc06589af1b2e028420185f70982138497c847a81430af437380cb135a259c12d81d306860e241d9850b00720d7c09990548113104c04380e50ba21f6c2de802f005a024c050808901822a6c56e83a31646040c56487f107aa263c1db88ff188a11f4357901e818337b432f80c106a226bc6cb8c2f0fe20d8c05a804903422854069837303d64f8c2be952d19b22a42060c65f1bda14bc4d794f11b2e3104024838b016a06841b981eb1522330c5df40898142021c04980e50ba21f6c01680890fe226345f086150aea29b2050c087005e104c05080d715360e8c59187f1131e03041db83b081af024c20980e50ba21f6c016865f01ae329413489af1b2e30bc3f882c300920e2c05a81eb01a6490c1b9801315223364a0040d78cbe4e7ca788ea5135e31046cb8d2306c602d450a804906e61b54ae4811f09e616b469c40a1810e024c07285d10fb600b401784130112028454d80c1076e100c1f040a18fb602243f8898d17c2197c65287db0b3602261b1830a810f00b40178ded08263c2c2f885ed09ae022405086f107121b9c13182bd05e20f5421480d701b60344024838b0c56086404381f72a8e1f640d040d784c602ec12d8f3506e20c944638be121e6122c40f40a1882600b401780890bda135c2f880bb1bda109405080db01a218ac06b8e5516c21a9c12f953b189607a206bc02f0bda17c40168f0b0826022405d84c1084a148429789af1b2e30bc08f8ea50fe20dcc21b40a18be202ec20980d70576197c0508350823f2a445498cc31411035e2f884131e6a02ec321865b06a20aec050c9af185e1fc430a80b51ac2299a044c5ed09ae13842f88f0b1bda4be440980a126be036c068825d086a11040448299052a16b433686810242047cb1740a18bda135c27084031e6a0972017c02d0826176c01783b307121b9c13182bd01421f7c3f185d101ca197c06b86f105e20f542148f4f135e26b446588e504320f6c1d7813d049207a40f581fb03a645ec6cf8329146e0dc443c8fba81af00b406b823f0451035e2e882bd06860b7c0e984fb1045032e32f911d194a161a050c413005e098c3738389005a028437882f107aa10a406583c3061a17c450f85ed01ae034406d86bb04321b1499481e90492097c1d785211d8e14ba065c3890de210a4209826307aa0bc415e82290be217b406d8f69109643cc8bd89ad0d1612f44728b611781028605082bd06861b9c16f81d3045217c42f680db09821de492c84fb0e3e00e4411881324ca032c97c402f805a00bc14687df0fb61f8c0728229056e0e2c10c81fb06ba0d640f4810127c60afc00942b784520a34017802d047f03943f187db0fbe0e2c10c81fb06b24bf483290ed08d61b0411f428d805e00b4114830d0be2287c2f680d701a2036c36086c50d76086499481e9051a204a050c58b045100be20982290142174404985c5131e26544c68c3f171a2f8401783bd022f1844577402f812603942e887df005e09a415b81170b522ddc57794b31645028611484130be217b406d84c11ed211d442584f716c239546e48415051a028227bc4f7135e14bc1d18d2889ef365c61785c5274d11d66a685ec8883204c7c486f2884b2a6c56e83a317250ef632f8350857709945468313159e5ab455d42b784d2383421090f315de336c59141a788b6069a0d9cbe50a9d)) (q (ReplayFast.packedGroup 6 0xecc6608343057a1dcc9238d4302df2eb42f285fd02dd07de0189115198213c40f0968d1dbe1e8a0f0c7eb0ce6516c4e4932a83030604018802d2946067488a8cc109e24dbc0f2880d0fd6012418780630ada15bc33d81e106d5060688a8031102e00b431786011dea07941b692f302c60bdc0c0860d1dca2d2a0c0caf7212e2bd2014c4c7005220ec16783d7030209920f0c51d0ce62e8c0f041e9823e23fa0c8ca1b068904966718aa8812b06444ed404788ae2072018c031239200b4092826f0dce0e24018800d03d2025437881f70cb619fc34185b9008e53620f4c02d04de0e240f483c483ef17041af8695085200e41d9834f24da209432782fd05fe26b44b3841083d30d7c00680391982098c178869508520af424685bf11ce25a49368d210dfa196c09785250085049601891c9024a00b4a0a41e7988a177c47f4171898e00a44208a3f0c9e30cc7ef414f8e26528a09ecb031d464472094ca8d24d24472092c02d0c0202540188cc1005a04940ce94a30c1a498c5828abb09e60912092ca8b1d9a379cb0e41158cda1e9a066c1510ce2190a04ad1450061015600c84ec806301540f4802d006204541b1812502e21d3434f814f07121b9c1a1826f0de210a43bc881d135e232c09e82630dd2025448796c90d8e096c10284d900922864b0880cd0251053e01680550062053c08a4171805a05c41c486e704de0af41af85870de216fc6b989ad027a26ac1314171805a053e090813da72e11a46e04121826e520208ac03100aa07a4016814f07121b9c1a1826f057a16fc09286f1085205c43bc8d73135e26b44da88cb10a20454090826307aa0bc46cf8e952d0a431409e85d882431a7c38541158e9a1bc440a813b07a60454090826282e31b9c1c486f1085200b413782bd0b7e0d0c1af8f8f135a1a5474a8263070606720a7c02d029e5052090cd9f0dd204820a7c02d024a053ca478125005a053c7e381711f562aea0b8c125005a18340a7caf9159a3eac55c4125a3360152018c05503d200c402e8383046900c602a81e9005a053c1c486e7068609bc15e8457069a00c437884e903ce0d7c09290f322f626bc4da860f1196349c428825b1a0a03e41c1826307aa43142ec8d9e824b015434f874d0dce00b4137838903d220541e9813b022a098c5be86e9121e096cb648ddd0bae0124a9d817502e2049432180eb2a6904ee2d984e30275079e7c781f7135e098c6938cfb046500c6016826f0b7e0d3422b86e707120ecc02a83a7047e1d3412f920321e6197c13189af136a417c01881e70d321a5c17788cb10a203e4327864b218a1f0a11fc34d08ae00b413783430dce01540f4835f03ee098c30782338706096a0fbcf8f0b7e26bc1779116829f00b4a0a802d0c0200b40a78fc70c1a168c552414f95f2168c55140b5835e475a046c48523aa120202ac02d030e07a4016814f011a0e2413782bd0de216fc05a8d73135e07dc19f83431ae626c46bc89af1a46365c4d681d30766142c3468c5721120154b3188ff1d2a0bf417f883b108a227c48f88af03e608545df82cd195d07de0e984e90d1a21d205ac3b5011b053c04681e9005a02d4300802d273a00b47e481f7157610a46b98be5135e0d8c1b9837706da365c6918a8d14e62a9462d8c5700920c3c279820d0b661d4c24984c1083212dc64194b9010a231406741f7805a160c0fb89af1362365c6918c2f1af21fc43068373157238dc3b7819d15161b5c36a9089061e015427985fd0bf616cc6c1849305fa0bfc260883b20de1ad20fbc60d2c3907563ec86a50e5107462ad828c8343218c42f87071756133c923414fa6be023209dc53d0ae103de0e88214810f1fc44c78c45187e217c5f391eb010e436203ec60300f902d63bc802d1f91023607b81e9005a02340c380b5071209bc2c384bd057a098c3788d730b7e44fa05ad39d0a163f240a78ad509a202d409d414f8f7a3f24285872102760dcca40408d805a061c07b81e9005a3a94a78814f07660e2401c835f068609bc0e986f1085235cc04689af1362348c24684a306a60bdc17e82ff00a1053e0168601273a00b43de802d29e23f24752850b0e4204ec1bb814f034226bc4d88d971a4635e467787ad098216745e58492834353c46b9870c829f1c84a78802d2c3a2ae41548a71135e10a4024830f1b2e524c2d98d1d248d04ee3ba87f1188244cc819898f131a15e42ab804512ce2f8448f90550a5e2444b1840f783d200b409d81a101ee053c58340f7827600b40f481a10072183407b41a1874e142c75281a107660e241af86e7068609bc2c381d3057a098c23c85bf03ee26bc4d689b11b2e07546bc872b124649f20fbc35f0b7e0d0c2c3836708f20ecc88e90a50f02218c03b8861122622bc0ea895d06a62f9c264900f12d1075661f88ff1412131c08f41a1a82a53c40fb8acf160a2c1c5788b03151a11e409b8d6103422f94620893b0b8207520fbcf8d0c1a07da0d0c98f132a263461f896710a635e45f0872d034107de11f8af6827700b40fb80390dce161c0e982bd2406375409d9319046607ac0fc8bbf12a22f849cf911d04b908ce2008303046504ee2008303053204ec25341f7a40600b40fb94148467432c09dc335072e04ea0fbc1e9005a1804a78871f1d4a10041818fc905762c145818c2d154a07dc1b18377066a) (ReplayFast.packedGroup 6 0x1740dd81d30d1a09bc13182ed076616e412181e70712112c1b8825b0dde0eb40249263091a0a2c37388e7134615cc73e858f0fea14447398cd116b2010c1af86550e3e04bc0178a4707b5090e2dc80c1037609bc13182f106320c5c37881e707120dc412d86ef0092498c14585230a06163c26084ef0ade00b40e9868d05da047435a917f170214644d290c683cf091c0ce40c1837609bc13181d3018200cc002803906be0aec0f38e2705bd079e0168263000a0aec01c82ed04de00cc2e0868d08ce112c5f540c1837609bc367802d048616e40dd81d30d1a09bc13182ed03ce13042ee85e511fe25fc4ae899d19a20e2471980c10f99079e01682430b7206ec0e9868d04de098c176819d0dde012493182470a4613cc225841909621fd408e81e709de2574031856f0daa4c743b893170a76175c0364247848e4a42121c1bb03a616e412184c1033a1bbc1544243805a098c34682ed04861ac45c089a516b20e24167d5130339090e016826304de1a3416782ef069a0bb438f873f0e7a067494883890896090c5f486b4848700b42dc86e70d1a0bb41d981eb0dde0124931838b04860a2c279820d0ae61b646918a48859f00b417685e7063e0c748a1922885770bc445f42a998e20a2a123c2e9073a091a064c3f10cae03247ac423387de07c44ac41bba94608cc5458e3703762bd415493b715fd0aa60168afd13ae1fc44c78bfd188a42c473982a90faa0a642f08af1000318540008b4485531fc44c68be1132a2e344ec898f11fe0bbc17a87f1131e214c4ca8b8d131a2f848f18af1033a275ca898acd1ba226f4600424d90a6478c5fe8e73216201bc47e865f1c9e43cc2f08bd3142e20ec254926683772a2c12681ba85330fc478c8d5a8467528c11981f70066193414c416382c629aa14cc00513a201040ce824d1a8d09960a58e57005d08ce98982332945097601695a2846751d40ce824d046607da126d513026d08ce96785b90fe2263c4ca898d185e30fc5fe8b8d17c231e4739868d216227645248601038238cc5a0828a83ef00b42c641b1805a591a0c0d29105d238cc38f8e570ee2511c0d88cd682c70f7cab69648813f0fe412e4059805a2b4c59089d116b100c61af800d0d2a0fea016c26500b2060401681f70062014c37340318302058c04f802d03ee0cfc0e9868d057a00c42e3865f1c821bc4126823304c509361af803906861de41788e95248a0814936895d09fe093c126843d0531027e0c082bd04de074c1a1877902c600e404f429b92a6067214ccbe706a50a3607f819c83ef06040e9868d057a0ecc1a1802d069a058c01c835f0ee60a3437380330b8e08cc131805d05de07dc9228bf711fe21cc7d285db1c8213fc27e88d512d61bc45a891671486240480c41f783020d34119826305de017401985c706861dcc346826f03ee491443987d71f4a257427e8b8111a2133c709872d0e86410a146c18102c60d7c0e982bd051a06041a187730d1a00b401885c70cbe39041fb428d83020af40b1803903a60d0c1af877304de027e92d82df013e067211fc23f152509963af802c84bf06e4228849c84bb124424d4181805a32f40c0405388a61faca3f94972082426c8428bb500a5060612e816303010976016880d102210341a0856f091208a20a4c4df029109565508ec5156d08fe1ba8a78837729c41ba8a8a82a30cf432181510025027e016809f1d1e06ea119cc6d0059060601694a3030206720f2caad152a0bbc74241818376027a0b1ce8f005902c62e08e5a80b332f40164031805a39047c285d1101a32f4408829b2632103442592d0805b01647f08031006600b4119826f0b820d0c1c481e500b21aac0c08041016213c477d81630ee200e41af82f10d2a0814ab6848d0496093c12688c711ce25a406b8ff1002e218c78288a103e908ce0f280311df608cc0c08031008204dc40b802d02c6180477a82f1047e18346eb423f9c2a2bda0f2c0591d6e07941a6838904661bc42118031005a09bc0c0805d008200cc1af8695047d079602c8eb703c908ce8cd8058840b129437f41f7869a0bbc29a41d7807243741af416f842209540eb40899d76365447f4059806206040208033005a08141d9826f03a6170402c80b120ee13c477d86f106861dc401c835f097a0bc415e848d248a3e9449e896902dd01660188033005a081413785c103a60e241d9818100820d3402e82ef03ee1bd4002935f06861bc4044868d12fe21d421183d512a2231c47383251b3e0ebc66f80c31faa01644588baa83ef00c40c08041040a0d34177805d006600b413785c103a60e2401c835f097a14d4713897f10e6235416f8951118e25ac4ab8cdf04663fc4016826f07120ecc018818100820af40ce8ed903420d0c8a281f7048b16e4145423f87aa0d3417785c107660af406a87950bfe179c435423383e20f946a04205806206040208817005a08cc0588204846700c40c08041102e00b40f2935f040b180477a82050c1a2aec9a592dc840b38dc96e8ab883ef00c43398b9683cb06040188041026e205c0168ef50c5e0794177860d1ce1079657b8aa305de38520c0c1e50302074c1028031005a09bc40684f10e3e1dc415e925b03ee0b7a102d115006200cc016818104de170425e835f25e613a4439896b10ee224c29a895d03fa2544378803903a6))) (q (q (ReplayFast.packedGroup 6 0x20e4296862903d101ee0008a91005e00b45908b230fe2263c4ca806f171a2afc0368ea327ba0e34620406d8ba20994036807b00d501b6036826526060f2c052831082df0bbc346883910b6284c45c81ef02dd01b63a4806c824726846e2408d88ba1faca3390bc8003329c0c18001024600bc02080330bb630fc63c808d160e171c0f28efb005a30fc346941b0d6601045fe88ff063650ea0f2c1e50e664cf20c1c001005a01040c18033280e3a1a0c1c02d04d5048e00080050246060c4e88005008200cc653868d187e2ff45df930b11fe171c5678ce51609060e0008167805a2c2c30893b715d9048e000803d88ce08a40e0839d256e52649cd945b0b624a52008cd4516b10006016802f0bb6004401e96550fe2263c61f8c79011a2cc403b80011791023634687f1131e2ff47398c3f0e662d3c99e8c1d100a35bc0f7816b10621baa000c5db0fe2263c4c6892d17c226545c6808d0ba20002065c3111315000601687f1131e01bc0598c3f18f22e242bd8b25188a2ff46d5800107e2392c6ad88052d8e05a438f81eb1f06184416181c127960bacb0885450d4a131420740018fe2263c858868d17fa39cc4c6892d17c226545c68c450d52178441c800111fe499c27e811e811b00b434689d9187e31e41269678807b00b4008802f0bb600f434687f1131e30fc5fe8c4518f2091c0468a9b15ba01bc25c8b5919a22b2439e80cb0ba2099444780cd0c86392ca23866d1566048c00940cb8fe2263c5fe8b590e7a1a3461f82471c9e013441c88af01962c32094d4470245032e3f88995171a263c34685c710a623fc177811f09fa37141588214811b1fc44c68be1131e1ea42ed80cb0ba201dc543806f17122ad456a80cd04ca190c035865b0cda151440f8013062208aa03bc7f1131a2f844ca8b8d23c6263c858868d187e2ff4123899710a201dc0c18433238e169c04640778d1a27648f186a900ee0fb44618eb31ab5032e3f8898d17c226545c6868d13b2478c4c790b1187e2ff4123892d063a2a1c1268ace807b00f40948b0c80fb1734065403d80fa0ba4008802f0fe2263c0c08c3f18f200f42e8828300de059c9bf42838fe20604af4403d8d1a1fc44c78c3f17fa091c4c68be1132a2e344ec892d16ca083c01e8e4f049a2f4c0bd86652772511c40f842105050d063e58c470b6e099c9818c7a85070ba455d8aa5070a048c669849c807b083c3f88181150a021c01e42478e7e201414186b2841f1fc44c68be1132a2e344c7820f07c65672107cbfd12121a344ec90b117a6242c8824167819a0994a23864300d649ec336853d2b1104a630a86111502091c577408784761014981407d80222744752802f0bb6351c3f8898f132a263461f8bfd171a2f844968c79177e35bc40282830dd601f454d8b89165501f64ec8129049a2e245824011805a1a3459b8a9913e61fc44ca898d171a2f848f189d9041e01f456d8011165e5ac45f28c571882063c2178086802300b456d86f50fe2263c6228c3f153227cc3d4801116161a343f8898d17c226545c689d923c637441a04011805a1a344f982f303de004432c8323177e1ad40b3850086831fc44c68b65132a2e344c7868d0a6e371460082ef0a9223fa03ec02d0d1a1fc44c68be1166e26545c691e3041e263c4f98b0b06822cbcb588c5d17ca31040c7807c868300b45858f7b065738cca989446841f00b459b87f1131a2f844ca8b8d131e27cca328b291376310440e818f13f2244c58589d910c222b44b3911d041e14da18fd4470f8a1f1c2d880e0849b1a342e388ff05ea093218ec7f1131a2f8437285e107da5672187cb9500c90aa62e485cb107a45044a68c72847300b411c40a1958602843f74239931e263447f956d05de08e212ec7390ca2351a121c5450e3905360a6801283cf2004857416982d205ac19541bb884238e2073c16b0d6635bc141888e81c30b84009402f805a00bc07381d304c60d0c1ff80e1005a0bb413780330c9a074c34687331006268c6cb8c1d06321232070c343005a0bb413780330c9a1a343998263199a200c4d18d97183a03842598193005a0bb41a682ef0105068625e82bb12fd058e2e0808881cf00b401780e715162bd457e8af926e21ccc5668e370a2e00cc4698ab905e2481c4d180b110e9039e016802f01ce058c4f18b2115222c745699431026e356c3f886550c9a195c4c78995131a30bc62a8bfd171a2f8451d8c492352158c0c8ca470e0e276448e88ab0d3208520b1c02f01ce058c0198041026e1fc44c78bfd03ee193491a8b4f15ad058e0169655026e1fc44c78995131a30bc61f8b8d17c231e40b1819126e24a0c56e419197fa39cc56b8b3121621a344ec8a4882c700b4b2a81370fe2263c61f8c79131a2f844ca8b8d2d622cbc59b81912132207434691a913b210bc219808681cf4c4c01681a100661704020802f037601741ba8efb0326114c752941b01ce19340b181c126f2516ca1589fb0f45039e01681bb00ba068402087eb06c6114c50a837514fe09740e08dfb0092584424c8fe302ee039a0ddc02f034207dc019864d169e3f220d0c02d005e386a0c8c02d0fe2263c61f8c79131a2f844ca8b8d188a5ac45978b37213220747ad881b0d1a5a6c8f1818f0b0206840c88edb11e1046e0169434818335ec08d402f837609bc367802d0182) (ReplayFast.packedGroup 6 0x73ea40946d00da52b403788f7135a067430084291e9e35cc23f865b0ee20b2c7699334834b1b842dc814d037219c434241a180de52b20ccca291609060604e894323cd05d610a861103d105be981806504b21bca0b6c06d0ba205b204fc2e9090e4c0c1e68767037e082404f416d8dc63c54114816d061a4ca404e81ff095905b6ac38228829b1d1418f40d784d601bc55c40b784ca13b438b8715034a08bc133854307f20532036c00105da02dc225806d000a260c25e8263057600cc0e9802f01ae1bc43dd82bd0fb6171c6768fa481af0004176826300de25740e9806d000a12f44c180b708960e241af82bb00664edc16f85d3057a171c27d81a11f4a1e543eb8d0b056226742ae84c3113a07c40f780d7017d02de000806d000a260c176846705d202dc4d1880507a643bc11440b7800201b40028263097a0aec01987ff10e901f6916807c80db00041b9800100da0e24373826303a60bb41d9868d057a02dc1a6845705de00dc51d85c91a4e348cb318b5082b31a940c041298b721bbc024828b052239f476940b7800200bc1d982ed03a6098c373806d0712112c3d481590de202dc08ec6e7057a047432f830905da112c09482290b721bbc8a0901d0d1205b40ba81990796511c21087c50e3e2d32094c1cf0252004c0b785b11182395a0e7c30908b604040db96db0d06067c1fd416fa88e004c29d85b10d121f2c33f87c5037a089c2c881d5187504762e8816e816f0004176844b0712098c0e983b3005e176c01c835f001a0474119895917122ea405b81ef11ee25744d68785084905be066826509ba0a520acc2f100de10a447b89ad103e3fdc40e8bc72ad62f6c15381f11bc1041618480cd043608640098819098a054a03ec2e9070a51f45da82d106ae125c12f8105041501b623980010dce098c0e982ed076600bc2ed82bd00da00e41af8233171225dc4d6807d0686161c68c8c190f5e19a47cd885f117a0b5203ec02f0bb6000413183b303a60bb41af8b89135a25741af84951c1e0e3416f406d80021b9c1b986f500020af413181d305da00bc346807d039e1bc4036865f0b8e056432888031f86268c2a8904882b3000415e802f03a6098c37a807d039e1bc403682ed04660ecc04382e90426096c72b8159037e0fe40b7849f070a0d320e7c2ed04661a341d982f100de0f7c903895d135a25644d1899d2cc6478c0f78d9710ea238c15486b10b92172c16f84cb108222d4513950880fb00040e986f5057a0bb438f873f0e7a073c03e8213810e4a44114407d8b8e197c346826305da0ecc378807d05e23aa4329917b0f1a242a0e7c00103a60bb4131802f00da1bc4037895d135a478c346966307be0bc439e873f0e3e176c174929105be35c427d87710db208bc3e585b709d6073c8a48f58839f0bb413186f107be0bc41d9888f1e5a057c46388e312fe54bc1ed85c90b96073c21e84cc82df178410982ef0d1a10d40b788d512ba109a03ec26305da0ecc37883c105e2317c4d1899d03de21d4471807c886b1f5c43988ff11b62e34213c9ad215a276442f4189831218c2212c57f1c1d088651991ad10bd00b60168220883f00b49e7441b805a17ba20cc02d084d1056016855e816700b4059411d805a047205bc02d016d00ae016802a81d300b40744413805a580a207c02d2d61041e0168106881b00b44534405805a4a0a201c02d0975100601693ca87ff00b486943fb805a40d21fbc02d22d90fbe0168daa87cf00b46c543e5805a3c7a1f0c02d13350f5e0168f5a878f00b44c943c5805a5b1a1dec02d2ca90ede0168516876b00b4a5443b1805a58821ccc02d28c90dce01683fe86cf00b4a31435d805a0f1a1acc02d2a010d3e0168f4c868b00b44f9431b805a2ca2188c02d15610bb601682ec85d700b456d4283805a2a62138c02d14fd09ae0168afc849b00b4597422b805a2cda10ac02d15d907a60168b0a83cb00b420f41af805a106a0c1c02d0ed904f60168b20826b00b43b2407b805a2b1a033ce0f17ea26b481695b880231cfc6b14001805a00044f18b211522004458e87f1131e26544cb8bfd188a2e344288f7100ce00cc12e8e4f10721c1c03d8ad328622d643d58b030b8e422408f8b4b01971c24191407b805a019c0008b2115221fc44c7806f157e064c0008b030c222b94838863c80cf00b40008b211522004458e87f1131e01bc55f8bfd1ee226345f08c4513c600bc2ed8b232d5e000c40d8b1b0cb601ec56980670f022d6439c831d0ba21e7c44781510c8615140b4815303d61a9c35e407b805a2c7459196af16421fc44c68be11036196c0018b1b17ca10844c7806f157e2c0c9de85d100b31e7c0a885450a7a099c0654011805a00045488b2100b200144e8807b00222b4a03dc00100b200b40028b030c222b9431e862d03821014b1281350ed90166016800115222c840178b2300f6060c7518ea51636274402c89a5133a25ac5f086fd027a383c29285d104e1060e653802d0dea0004581807b15a62c8459187a9152202943f8418181a23432052cbfd19a22d642b0898d132e2f8442891011ba246a4431885f123622543a0805723ae18540d7407b805a00045908b231522278c03d81811d463a9458d813d014a26b20c0c02d00022c845818b230fe218440c08ae4814b27445fe89671c9e189c7b686fd0ca2)) (q (ReplayFast.packedGroup 6 0x96c1b8838905d201f40ea84870dc60d243b383e5037e02f4a3e407d820201a411482630062096c1b8838905d238cc377899f00620d8c02e82e904be01f2034c101057a1b9c13182ed0062017406d8389089601a40d282df0582047405c85d1030104763718745120e250c2d540698202098c01882bd0dce0ecc176805d005e074c2ed812905be01a41af849517122572034c101057a00c402e826301b600bc09482df09f6074c17683890dce0cfc034811d0de101a6346842905e201bc034917b12ba196c33486670f3e30047b48545038a1c62080c16d020255920b6c101151a00c402e816d034a4eba0b6c03102022a3402e802f02524eba080c03106ea04dc06d8a8100620dd409b80db14e60ba402e836302020754243823f0f0605b420d895d135a322c87e8a6f08420f94948416d888e203a080c03106ea04dc06d805d005e29dc2ed868d02da04041c68fee82db0dd44df827106c60ba412f841b17120b742238a790e3e511c1a04101935a3fbc827881a81b700c402e92b7038251f42d88688813b1a84425864301521644a3e918a80db08646c9403180da0bb404e844b0062001401c835f00820aec0198695057a171c5f5406d80da036c0f48611042a3c540fb40db81b6067406d94a3006201b408087bb0fb24a242dc828b0e8e19cc76941018b720404018809d051619cc900410181b601b40d294a281b701b478a8031013a010406d81010f761f6c6fe826d05de3b3c6e7410180da00c40208f1502d9036e0368f15006201040c9816c818300cc0f4831b0b8e1a5411c409d806201b404e82bd0182096c309846705bd030637180c0813b02740ce95132945030617492b704f64e6a04ec06d1e2a00c411482e90dc6323404e80c081af0f7c5f5409f86b243cc0f4409181ae2a2a043c767061d01fe76a911d16ba2aea018c09f00da00c403f82ed04c61b9c0438389089602e434f8745057a197c2e3809104de1934a0c92350ee2267438a88e9268102461d9838905da098c37382bd0b8e00dc1a687451e2a06c4114845b01020c240db81012db6036c1fd819f0ab20194048830d0a8d06c678a869f0e8a41fca2380130a761c540728541095902e61d982ed06be00e4006869516b226944ce896b17c2575c7f886fd23a6383c87e82ab0a5a1894430811f12c9021e018806d010e02e40ce40b5aaa2206a043c03100da3c54043407f813e01fc0d881752bd250a46fe8229021a1fc41f4898f131a265c5fe8c4517c221447278cd116b21d8c8e991a90dca194444a80b50bc106c603f809f00da3c54a408f15282a3c540fb8f150c023c5405881b1246a268c0ce860d1a4e06944ed8a57154906c678a80b113ae00dc551819d034b1b842dc824524c601241c585972a1a373403281bd0b29056e0d8826a80ff01b40ff807f0062021e0438228829b187410a407f80da3c540fb806d0062027c78a88d30c9a121c94882e91c664c0c38f87670ee206ec64f4031813e056c17682630dce1bc403789ad029a056c37882ed04c601bc49786e7006201fc04f806d0372082c16f82bd0cbe171c27d8609045203ac7f282e90fda0692105c08100da3c5413782bd0c1e091412d41ffa8523c54a0a415b82b6520403681e59e2a57a20adc06d02b6079444481f683cb3c544448174834b1d9c37187470d3e53720add4ad00da02de78a937e8063027c05b82ed04c61b9c378806f135a00c40a6c389085243cc15e4109821209ba018c06d013e098c0ad82ed07be0bc437386e11e2a09bc32681a5029a0d7c01c800d00621a544b241a18fe2351c6ad8995131a0f8c5c68be12746305205bc0b72bd205b40ba41878c2208520b6c88926fd056e11482410b6218847dc40c78c3a09c205bc06d1e2a52040ad806d1e2a027ca0a819d021a01b478a86e10b7202dc063807a816f01b40d094ad28da180447b80b708523fdc3a2944721f5056e0368f15059d031e1788f150dc216e4175835904d60f542e08c2713a6120416581a90d02196c5e7831b0e8a511c3e340b9890e4c0c11d40b7a95a01bc47b89ad0c021ef421489d3090235cc3c58c1f0596056c3b891772955027e036816d018e0e9c05b82ed0766098c373826f013e0e2415e85bf006e0d34184818706be00e4006869516b2268c4d2899d091a25ac5f082f32bae3744880881d01720924210827307920f440a581e4830f1a7c3a28265081641fc247801309da061a0e7c54b04de0af4a8982968237259c44b86fc816f05b4a0a816d290205b4036809f016e046c0e786010fe2263c4ca898d17fa2e345f0809523722d648d48c150f79073e578819d1f2e16e4370824524c6012433685972a1a3b4c4908064816f01b4063809f02da07dc3a2840b03fe1a7c83f82650fe2073c05b41ff95e206741228f96816f1d1420580130ce202da0e7c7f1034e30bc04a860118924dca0d3c5d5002619c40db8101034d02de1328c2f012a586c414842109da175c0a8409f80da031c04f869f0e8a09942058491016e13b4a2381878bae0332063c16d030e05b403681cf04c609bc37881a5018e1b3a0eac6e305d2097c0a641a585da01bc4d688f707be0bc41d98389019229442148d732ad6120460f878f1249031e17683df034a0af41af85bf0d2a1e54063951304b5073e0b694a302da01b42dc86e1059e073c08dc11b04d5) (ReplayFast.packedGroup 6 0x14c039ca8102522c32034c009000e017402c8051006201a42e380531592040c591868d0e66035a034c3ef04f20c4a02cc051000e002402e833f08e61de4034807312ba25dc4d6881b277a3fe43328313157614249d18ae110be22f404a850f00b10256140867c80e701bc20d850926fd01a640b805d067e00c40394051800e0dd402e803300d22a040288509077101460198069000e0174028837515022c34223800906c600c40178c550ba21a3439982dd12ee1844577835501222fb408287af1b460b2c1bd930321c102462e880a109ba490c1bd816e80d3001c02e805106ea00241b180030af601a404884470c22183446985d11e2a10741868ae7269238340a94091862601545824069806200cc0178a7707de2c6c2e881c101420b64921861100d20dec57240518066001c1ba800900ba0cfc0488ac9020627dc037895d161a18343088aff018a31543468733240e268c4d28d9710ea128c60e85fb0b92172c0f7805118b1024601980070012017419f803100061de40398095012219a433385fd013625744d686db0daa2074157817c81370174037841b0a12492a048c779103618344d6809100de3c54925409580ba00c41898abb160a0704284806f15c226b430b881b15e2196c2e8879f0d02137429e85ba80e71de4ac783ef00de25744d6881b274605b460c85fd00b31b6c0be86d4800f00c400380410fe226345f08161000e00240208a9b00062a4c08e8001151a1844544805500573c540ce40278a8a3a9a003c11d074e000435580090fe2263c4ca898d17fa311447e8b8d16ca3dc402c825d1c9e025401580250bc220e405c89110136171c844811f011238540398007004a20e408f884710fe216c452870711de0e9c355847303ea183406d832711a6025c308802715420b1453440c595de0b14540409b8fe2263c5fe8f7104ba393c6228025107211cc1d38095131a2d944ca8b8d161a2a941778e131d76284c70a8139160a547c0bd883910820bbc423887f10b6229438388ef110207d40788c77259603f4013c09b200e1112012c025004e31dc4e340b980b2047400480010d560e9c04a87710ee604e43f8898f17fa393c12e8f710e0e002430887710fe2263c08e8001018a1134522942b145a39fc30680b882732c34582844d19923eca015c0010d560e9c04a802b02ae2c32039c5c700e6198409c8f3a82af1fc44c78bfd1c9e3dc412e8001005627dc41c87070b8e26545c68c450d560314844811f0112001c06d8a810253142408b40c58ee24e44062869f0cc218442b28aef01733c5446940958fe2263c5fe8e4f04ba3dc44c68be1132a2e3447e8c4500061de45f293bd1742206c0c789db0e0e178442d883910c6221c48888a512765b041578a130dae07d43e9869706460c9c29881e680b300cc0048001023a016403acb0d077600cc2e88f0b077101663f8898f17fa3dc44c68be1132a35e462284730ef22f9402c82ef066e392c5ea80b90e72428c6a38c290f5901664c68be10ef2206c001898f17fa0e9c239805911a60254093860d00e901664c68be10ef2206c0c7865b084226545c685d100b23c2c5828ae727860abc0e140f185de03c2054cbe50ef231043f8898f17fa3dc44c68be1132a35e462290a3237204a41778bd5015104a64e38075024f3dc485191b90e0d01d60c788ef128e01d4221411d80020024018811d1386010454d8a850fe23bf45f28a2b131e2634620843d17fa2f8454686670efa2a2c2e8882a823b00043f8898f00de2aec3088ab70c1a3c5404840a98ef246bc05c40a1819a1374009402b968e00aa02ac39d0382112481f83f9024d00260188a95025201741ba8a7b023a2c74583800900662d1c2e389b903260282004c0310252017454a837514f604740178b070c222ba41aa81c119fa16246fd8049163a1a344f58b310012171c0ac9539088e02a447f8319062e0152054c5c70cbe03ac49789ad0c121edc27980a913ca055caf04055805e176c0188c3f17fa42c4a1d8d1509420154b0841598b8e197c34682f11d5245ec43a878d129a268c9038e4f002100260188b31152a04a41ba8a7b0382017408e802f160e18445748cfd01760d542c4804906d20d8c004844702b2196c70893032d3201a20acc12900ba111c0188a9506ea29ec08e802f160e18445748ded0ba2162458e868d0bb606040ac89af135a348c0cf41598ba24e7c3db881b09ba05643b886c30025067e0188b070d1a27ac54a8b8911fe2c942fd84dd18b6069c0098771145a3fea0c0c02f0ba237ec07580490382017401887d5030224bc4d68609273e13cc26e89e50efe01a20c0c319005e174461f8feb0d6900260188b3115d22c74346802f0bb62a5405983e705e201bc4ae89ad2cc6478c0b688611206060400481ef065223345c086b31ea21ad20c0c5d118022f9c279856b13ca13743bf806482db19a421e881e825300c40008129160e3f2430882c515d104a653d82d70c3a3c54574411d8a120406ad08ae881b7216c41c88a501b503c642d88390e0e229405e80db83ea33e442040bd8422384c1a580f1018902e6383883f077e1eca03ecbe5049901a615b95e0806300c402e806900660014020819300fa105409b838906be00e43788695057a171cab6899d16b101f6034803129360172034c03100ba0d8c080826300d2)))) (q (q (q (ReplayFast.packedGroup 6 0x17644d87ab02ca1c1a016c02d03ee00b40018121005a0cfc3f8807100fa263c5fe8f71132e21444c68be1132a2e346228c2f01160fa46688b590ec6158403491bb00ba2922045c0030c0101f60188fc880e300c400189c3150e2a5454587f10ac62f94218898f132a26345fe8b8d17c2428c8dd819080bb2764384901e805b00c4001805d082a093420780010fe22f94016899506b2196c5c6830903d2197c2e8833106ce1904321869f0c72137405085450296022c8aa8133076a36e202ec03100ba07941de406987d255ac3c0807080bb000c09b80010d56176c19f80311e2a1fc44c78995131a265c6178bfd188a2e345f0885100ba0fa46688b592ad61d8c2b08a3b086201a47b880718ef20c7444782990fa60bcc36b89d917cd01a64c78995171a2c1c05293db15d101760018dfc80b3000c018840d00f9006e00180311aa62f9454a4017800600c4add8a3b15ad000e00d805d0062000c1a1826305da01640348033168e064c077835f05761bc434a877300de0f7c4ae82bd0b8e3894ab687d710ea21dc10282df133a22744b4824b049e202450e810f0c9a194c9fe826f002e104427285f7031602ec432406980d202440ce4069800601a416f82bd01220b02034c0590036142402e4059805e006c02e800300620dcc22983630fd6285407282ed04c60aec019834303a61ccc34682bd0b8e3fac7d2401b8006006c01980310686098c03482bd0b8e01640c9834d05de01c41af88d712ba09f416f9071005501c600d805900d2026c0ce800304c6064c1a682ef089a07041ce8b7120e20fe416f903f00e1016600d8033000601a415e85c700620d0c13182ed0de201bc1ef895d00b203bc1af86950f2a55b471280bb133a0b7c404864d195a09ba02cc0030de2006c5a3809b04de000c13182f105da0f7c00d82bd00661934307825b0fea431c62f8059133a030c471869900060ecc34b883b113e20f41a682ed04c601bc4bb8031068641c42ec828505be09dc0f68a432be1026e001801b00d20af40188fb30fb63c2c16f861304b607047e78063073501a6001801b006600c41a1826305da00bc0e985db0d1a1ccc03486f103260d3415e82ef0b8e23fc68588731f4a25740f8896b01360d7c1a9827d0ee6081450e902d0da6406204dc03100060d0c00d826300d21bc40c9834d0d1a00cc15e85c705de0bb43998fa5098211347d987db0fba026c43a89a3100a0f4c9f385f481371f6c5b883d3195101a617687330d1a00cc17883df057a171c7d287d7098223445b5405581ca479a00dc03100061b9c1a1826307660bb41b98779012209bc15e85bf01721bc400d93bd044a197c32689ad06be02d420188fd0d3e1c7c39c873b07e218c404d85e10a4a0d3448895a705de15cc75d85308037000c048826f057a152c001826300620d0c373809104de0dcc176801b01de0d7c02a8695057a16fc1d982ed05de032446b848d24a62f3c4d689a30caa19a433382211ee2178202ac003069a14240ce401b8006098c01883430dce024413780b90de20dcc02a8069018a4c0c03281bf029605e49d9912d003602b4a9f80a0818b1d3c09d40b9857a0ecc17682f100de0f7c4d6816d1f3a30643be89a31196123419286970d32030c266409b85da1934373881b080626b41e988fd19564d2204ac65b0235024600182bd00e600c41b983431e2a0b7c1c382bd0dce1de404881dd012a0d7c0ca921b23cd025627d877900aa4ef415a89af01d60c34691931b01a21b6c0fd814681231de4176844701220d7c0ca8e25083a348c8708979120902462238309073a1a7c0348fcf013501ce373803106861de41b9826305da1bc478a806f02560b7c4ae89ad09f632240b68f9d183205fa034c75105c5016617894da80a710f4882400785de1fc414c898f131a2ff46228be116ca3dc401291af2772001a028c64d0b821fc45d0898f131a24a45fe8be116ca0e7c09391af2772218a003cba104ba09fa001c0030506001c13883750002056c78a814c801318540f4400780060024003819320e205d2003c007001200c4001824d05060d14207822b03d2014402e83110fe22f9462082ef132a063c21f86670cbe2e3443080552112384c420831b0b963852028c00303d20144003c00303d2061c0018031049a00bc141800103d2002402e8193081e08ac003813d073a0d141aa805312ba26b41eb85fd1035014e285868d00ba00bc2ed8031187e23fc18c86b313721cd40488d1509fa208a004c00300f607a4004805320e2061a029c1e900a314240c34009800607a40e0800100ba00249bc8dde801304f4346828305e200c4126840f0456001c6c18e950bfa257462e4007827a17ec2fc8d7e8007000c0208031077a001c546805d0c222a24284802a80070024003805d06ea0144029800303262c342e3805900e62c8a02cc68d0e66134c4d18805062e0c846854003800e0174029837500120d8c02c800314e618440158a6e8007000c22383090382142404a861115ce3e5c34f809b0fb601a204dca15233102560e08003160a528c0498c8700d31074b4c8fce80b30024003837500a2014c2bd877900ba111c018802f0c7e0f1c4f1911d0cbe171c30889af135a26c4200893117fa35e46fd80491ee2393c075860909e613fc4f281d126060b2c8704053800e0dd402e805900d2) (ReplayFast.packedGroup 6 0x4c338879e80ab1084a3e881f0cb60cf2028c0b315760004020c899290500be21c82f717c22d945029081183e00ba018c0011572530c30d80ff14d500be0c6960e805b0004129837d04be1c7c46f89d0801f1fc44c78c3f0d1a2ff4123898d1a8e201492383e30dd6131c2f0800f03c50096000820303f20ae2011c7330345006e4cb8851131a2f844c78bfd1456006c1ec8c09234610a423f84810ca6194414387071415006e000820f15a6088c58e401782be376a003c00107220a8c00387dd26664b7c29e96be800f00041c882a305d21f944fe8307043e1514b5f839305a1000e18a80018062000c00380330082005c28f800105da0ecc1c4844b06860d34177801b005e09bc35592350c9a1fd44d289a70cee319c34b86991af22144061883b107a227c34c81f5252e46d43bd842a8037001c020801700020d3417780310686000c1c482ed0a3e00cc15e85c70036074c01289a3134a232c693890d10ea35e490e836512ae3b6434586970d3207ac01682df09f6184c01181ed10c203ec45191ef03ea1b448da402385be07ac0e9834305da1c7c39c873b0d9a07d405f84c1114a168442c80230a2500b634584e50dd21b2a012c001000e010400b82ed00060e240188343069a0bbc01982bd0b8e006c22583b30a3e3dc45ac8cd11c9e1ce441c85e11146009416f84fb005a1a5c34c884101f207d46a088c716ca24b44ff865d0c1100b643a8bf711f20172012c001000e00cc176800307120104018801706860d3417782bd0b8e006c78a81d280371a34a8c4001800207dc000802d0035000600d8003002e147c0008007008200946b081e90182184431c869f18c60852012c051000e010400d83e90006005c28f80010d5600cc6b0825d1ab6263c4ca89970ca62ff46228d79171a21447b88b59004a20e402e805506461c2402d40558fa60bbc08f952b0da9014600380410062005c55682ef0036000c28f80011b9e02ec65681008037000c00b851f00021aac0038041006600c41758ad7139e2a7c3f882ef04ba263c14c892917fa3dc441c890300362b341ff81630c2e030c08540378ee61c8caeb87871c26094200dc0070082000c175803115ae005c28f87f1131e2ff47b8898d16ca26545c68c45153e0bbc14c80331d7609744e780010d562b3c3088acb01e20b145364017800e3bec0038033002e0af42e3804100620d7c15d81932d860d7200bc01b03ee006c00b802d8062001c01980411f92205c77a83e9000604dc6b0825d1ab6263c4ca89970c9a194c5fe8c45171a214457889d71ee22d6441c805d2112047c06588fe8037005c0018007008204dc00080330326006c03d81e91ac20f5417885c7131e030447f8c450d3e18e480f81eb0d9a13940c3401b800e064c00b801b000e01041f48003026e00040198d6104ba356c4c78995132e194c5fe8c4500de385c5c688511ee21d8c55d805d1072422408f8dcf017632b4925401b800e000c0208137032600c44448ac2802f000c0038041026e0bac3f8898f00de064c55a40078062000c00382ed0766098c1c4844b06861b9c1b98779002e147c1a6845705de00dc49a866f17de04ac40e91db178e178c106835f0de22edc0f5826f04b61ee402a4017800e0af400d826f002e1b9c01883430ef2000c1c4802d134a26746bc8be10f02429440e8c1908ee217c2ad8fcd0f65006e003826300060e2400b837104b61b9c01883430ef20dcc78a82bd05be01cc00d89af1a46322c1af87e900a9005e003801704de001c15e86e700620d0c3bc82ed0006112c1c48263076600b44d1899d1196348c5f090890f02429460c8861023e1234192869901862102016c00705da000c1c4803106861b9c2b182bd0ef215ec2258263076646ec8518127107200b44d788cb1a46422408f848d0d32298a016c781214a30644314017800e1b9c01883430ef20dcc15e80730036005c4d6401b8062206c88e8070802f176c001838904c60bb40188bfd188a2d64668871f01de1a7c00b8e4f02d2174420580a103d6033410e888b0ba9005e17680310686000c1c4826317fa2d6439c8cd1188a158c3bc844b0766223c38388390b8e4ef449b89af1a46422408f832501124b6404b82b50c3d001e0188003005a147c00086ab000e08ac54d8b3113ee2b745598d6107d20bbc4c78995132e356c6e5829917fa2e344288f7116b21ce402e88391c263642003c003005a147c00d8059000e005c0348acd0c1a0142034c017005a000c28f805900360fa4001851f0ef235842b18be500d231046ad898f132a10bc21886550cae2ff46228b8d138e20e44be8b5911461b54142901e80a3000c28f8031153e3b9c566812b00a202a2003c0170bb600b4001851f00b2006c003806987d2000c28f8d610ac62f946ad898f132a26344cb842f17fa2e345f08851138e01a439c8b58802f00b4001851f00b2006c01889eb184a005a003c02d0006147c02c801b000200c456b8a9f1dce310400380718cb60cc4987879e805b00b4a0a8003074600c459889f715ba2a6c11583e91ab635844cb8851131e2ff47b88b590e7201744c68b65132a2e346228b0d00e20a64448816905ea0b340a0407180062b7454d8031166235844ca8b8d074627dc11583e91ab6265c428898f17fa3dc45ac873900ba42240008839023e373c05d8cad022d)) (q (ReplayFast.packedGroup 6 0x2ae410393970dc60364a0b405f956a273c56a83ff0341014e0008a0f001d00c63f88429131e26344cb803117fa2f8442891a318123fe487e805327460a1c2b095ec80b70004642800e8037005c007805b003627dc5648add166228bc5598b0d00c20eea00dc05b002e017c77980e9001e1aac5f28ac313d6006a030c00106620464114405f80b6005c00786ab00be1fc44c7898d17fa2f840ae80610e1a009c7ba8ad7159e2f948518f731832242a030ce3b2c39017e000800f002e016c2e887f1131a2f841a8865b066204643cf86432412354202dc05b282a003c03487f1131a2f844ca8b8d002e003c355806100be28842fe8d0880d332140004061802e003c35587f1132a26345c68be11442017c34a8a2921fa27641ee405fa9fe2b0456a89e70035016e000800f0ba20cc420b40278852006a00bc0170456009c02d840f1882197c0f44009801209c202dc01703ee000400b800f1e2a226420f4027802e07dc0008017001e1744198821522ea031a00bc00f002e2b24013805b282a017459887f1131e259c5fe93d316562fb440188052bae287434a83ab0c522d2a02dc017282a000400b800f1e2a22648754027802e01d4007401780b6005c013805f0fe226340378be1087206ca02fc027002e016c007805f0fe205745158fc880bf00041be83011cee2774031805f29e210ec3158d1f0125017e273869f0e9e01c2013c01700b6003c02f81dd004e528c017c28d0001009e198802729e21fc44ca898d171a2f8401794f316ba09546458aaa80bf000400b800f06fa01cc034806100be10247848941243e1e84a3087f10bae26345f0807f0a8a212a03fc48b273d01f60008545054101a6000800f00b6005c03989dd0a9a01f43f8898f132a26345fe8d79171a057403f869f00d214f4043903f2b4d021e040866d237a010a03fcbe129e253cc0aa939f2bb23dcc7ba890b0c1a10648cf407d8b6603140398c2b273e196c94a819c80f70004103882080e70004198843a80e356f40004017802e01c4a518001002e0a34038c001001e1fc44c68be100e2077403f877100e6018420480df060a03942fa84df060e525435f87e480e7000403984e709be021c18386c5292a17ac8ac407380021d9c4af807316da17ca039c0010ece257c36685f5065e1f92038c00106020df41298e770ece2774273895f1cda17d42b88b6d00f214cc366947d0666126424b81b901c1005e007807103ba01cca518001004e01f43b380171cda080435184e71c6a4c34173829d04ae01ec2d882db002501ee7ec81150cfd005e00085d100fa01ec3b380170bea2db404440178002139c26f86c5002d022600085d10d9a17d44c080790b6e14e47ff407d800217440df840901be05e42fa8305029101ee000876726a6241c351896e804f00042e8869f13fa13741d08507004d01ce000800f1e2a0a32038c0010fe226345f0800f04a601c43b3867f0cb619b4338881b28fa004c3b882e1022603b4164407180020df403081bf287e0824a3e403b80760002037c9c714562ab2034c0630d3e40fc29e92b880bb00041c8820716e6037c81f812c80b7003c55d80b72c19005e18380792929003e0078017008301ec11582eb06b22f943f8824d131a2f847a78d73013e196c3b8839903ee00042e8879f0a8a14f447a85f10e9646cc76e8078802f005c58683bb002e000458686110c2a2bbc4d48a80802f003c00b8ad3157e278ca82801b97ca1fc46be898f131a265c0188bfd17c221448d190fd050e158463a4017801e1a343f8898f132a26344cb8c3f17fa2e345f0885118f2091c8f18017295a083c00d816d0d523dd40188acc802f000400787f1131a2f843468995171a478c4c78c3f17fa091c63c899710a2005c10785d1003605b435491751c3200c621491c680372b3c1ec84292ad62fe200bc001001e1fc44c68be10d1a26545c691e3131e30fc5fe824718f242c455d8ab5063a17448ba9482801f003c03d822b027a07a4346801706220bdc3f8898f131a4a1447f4017801e07dc000800f03d208ac3f8898d17c2005c88e8223081d005e000800f03d217448ba861504e1003e000801b001e2c8c55f8b03155210e45f28b1d0c2a226453b400f8006006c00789f7161a2b24559868d05ee1fc4306898f131a2bfc61f8bfd11ca23fc5b282470b7a172c2e385c9024608445a28841113e22d494c8bbf231a307438f89d10e7a2cc400385e107a6201c0af9508801f005c00787f1131e30fc63c820f0061005e007801b0d1a1fc44c78995131a30fc5fe88e5171a2f8463c824713b200c4017816d17a60f8c7ba8807002e2a8a007c001001e1fc44c78c3f18f2083c05980411575003e00085d122ea006c0ee868d0fe2263c4ca898d187e2ff447290b1171a2f8463c824713b2016c00789d113fa0144017816d17a60f8c403815f1bb629a430e8aa0805f00bc552405b800245d4a42405185a6000200dc051160658f40288abf00b62c8c4f1801b0fe1016e00080510ba245d431e4051800201443f8898f187e2ff402d8b310e663074057880480b70004586889929750166375880480ab00042e8853d109625c419c405180a215ec02a8fc90002094c14d405580021fc44c78c3f18f2083c858898d17c2003c4e8857b0ba245d402a8f83000227442e884dd06fa00b4a1f82e10a7a) (ReplayFast.packedGroup 6 0x528c00083011e8607dc000802f075a0c047a1803d006618047e494ad0096268c4d2899d1b2e348c4b58c79273a00041808f43295a00f430083d9005e0eb47e4803301620cfc00783630d260054399868d183a491cb2182ff03d6130403187bd16de287407b852d09e9018e000804901a607841808f430fd61ec400985ad092613cc28186d9041a1ca40428c6880974a6c044403d809600f40ce404b800203fca51803d800200f45c180ca807b012c007803d008202f403d92f725661a349b5806300061ccc0178033001e0dbc17b8a730b8e25fc6859253133a194c3288f7300a20714388403d807a00ba031c00f06de5442025c06300960672031c0010602012c00783631cee11b4000830125be018c038c62b0451012e13c802f805e0674000800f00e200bc11a8363014a081c9cb8f6f1b820ec421680df009601e44e081ae814b003c038802f014a027e05c840506ee041a017c001001e01c404f80c11de6029431980e906da0f145c183830fe600ba04fc0010156027c1c194a2813f027c055c80b0001027e052809b87de18341db407b8136003a038c0a5001e01c406680c329460004103836301fe1ba419692ff017a487c893809f0f7e4c34350869f26ce138c2d980ab29e201ec38f856900d63ff405a40c38002033403880a5001e030c1db80ff0c2e100457740cd80e2029400780410186032e78a8fee80e30004038828d294501c600080cb1b824c34007836300e1032e05280cb020e033430d83b6819b000400780a501960c041b1846d1cee4b7c031862b03b6012c32288b68197000418080ff01933d0ca5140c3878a0dbc083407180024e5c2368b6d09ce57f403840bd86220dbc13840a5801e029405e80c3001e031e317836d0c01030e00084d504690306175836d062102f605e819d000202f40a740bf94ee0ddc56940bd801e0d8c05b40b9828a2b72059c00108da0c047a180b2816f000423683011e8608a4059c08f05a618ac012821905ca0b42057c0010ba201442f685f109c24ffa056c66d051d0296052805b1fde02a617485b91c661bbc195899f051219fa052c05b014a00740ce40a780024c341d28bf3179a0b1c232401d8ba20072052c05b1fdd0076000929100a257f400e88e0813f2a8c1b78a70813729ac1b78a9c812f000418385450fc20ba451c82430e2a0afc3a483e481271b8470240918b5e1e4c3e4406f80de200a047d34f000100c63298030811700042e88416811308b457a408780020dfc23694d080fb0004183854500fa1024047407f9f061ccc31e40758002175c0fc912680e700042dc8383072e012470085230ade060a037c3ff0c9a3dfa007c00f0012003c0f48187001e007c0fb40179e860002007c06f002e003c0ce402fa39e2b3200dc0a71585003e0008383002e006c0078033005e1fc44c78bfd230a19341ff8ab915ea08b457c402f805e01be00b94a2805f005c017402381fe000200bc017045200045c18022802f008c00b800f006601bc3f880730002263c5fe84e51e1617dc2de895f01be1c7c81f8d4723462b5432989cf0ee61a54413407380460b14a42406f8002008c272801b002e2b0c56b87f1131e2ff478591a30e3e257a011c01b002e003c01987f1131e26544c68c3f17fa2e345b28c79230a1944329802300e61d7402085290e6620141fb80751ee601bc17b8707107202f43468a13169501d600d8a6b156e0f8430984c11bed01ce01180170452017e00080dd193645d42fb834f096a13aa011c01b002e1fc44c78bfd230a01440e2800f0066194c3288c3f003e3e0c02f806f0fe2263c61f86150126008c581406f94da08b453b406180020dfc185405f80062afc3468c1d048e1c4200fc9a90001005e007801f1e2a003c00b801f8452000411b8f42802f0004007801b003e1fc402f898f08e6005c07f8c3f00c2000407f898f187e185404980230c79018653b8a690d1a008c17b85bd1695005e00d800f006609743f8898f187e31e45fe8abf24a21a345a788050ca6005a02fc00101fe006c7c1401f80020df42298efb003e125c1e98d690fe100ae60580008037006c0b3800e8037006c114802b0037006c02f80011706528a02fc05f0036003c0028f15034a003c01980b10f7a180431792cd131e235c95382f72c19017e02d822900b600ae015801a80b72264000401b80be0674653805f001e001400d8ea513a200cc5fe805b016223fc95380612c19016e0008bfd13a200cc180838100b601866a391a307fd017e3f8800f000a274400d8041131e2ff49db937f2346014a02dc001157e58cc56040539c322b3a020c4d5000100c61f18808804f119c114401b80020ba41c8800f000a27443f8898f17fa20141e98bf3092e065c22a89b70aa9005e0018abf048e0fca007c0170082000400b800f003600c401389f715922b745988a2f1afa2acc3268aff023252f2013c0310036005c00786ab00a6016c2148be513d6009a02dc9cb15862f9412e856308620c72029cab5139e2b5c51587f08063000400d8017001e00c45648add07b2014c55982f7190a2cac34a87f515fe2e0c5408f152cd1014e56e8053105a2bfa029ca0f000100c600d800f00be014c034803080a7017c0298a9d00b6587c616405f8002005c0298ef3001e321491e40538036005c02d805300be00c4000800f00a6))) (q (q (ReplayFast.packedGroup 6 0x1e4038848280b3000401f80530bb60af400880a5000e0e240e9868d0dce007c1af8039001a01dc22b8047193e0e544d6855317fa47b402c4077800200fc03180b305be35c4074895c80d716e4047901c80ab00fc82591a2802301540ce8001007e014c02a826f0dce001c1c486f108520f640e9868d057a16fc03584e903fa12fc246899d0cd2199c47389af234646ec1d78dff00220ab4431406b800203fc2a5405580021b9c0208055057a171c32f84bf00c602cc11440558002001c1c486f1003a01042e8822900a2032c0ee806301650076000803f0dce00e40069272800f001c02d80a904510026000803f0dce0d7c0068d48800f0004003826f057a067400080230a95001e0048001057a016c37386f100aa0d34003835f001a01aca0989af080e007416f406b8cb64504114400780021b9c02a81dd0ba2032c03680070fc2025c03e8749014d015608f80af0481001e000806d0ba20d3437881d301f614f43a4806b000e015409783d312a2238c6ed405380020eca01fc00105d900f63508092803717442fa400f817e040c3b380fc8003003c000801b068d00b605285d701da09a410b802d019203449df402d8d3e1d3c0a1400981121744016811d0252054c26284908003000400d8008805b0294a9f80ad0c85008604a8e0e80030004007c01b0339000601680330002008400d800f007a3a940c982352842351c4c7898d187e2ff44b3863d0ca6194435982470006072c0e4897f0b8e18a43818b04807b00b400080210036003c01e863d003650844c78c3f046a2ff434680331a8e194c32886b3048e000c0e280e500ed00f60528063005e021c22e87eb011a1a941ad8173007e547a016c0010042006c016805300fe00f2029cea50bb6006c11a94211a8e263c4ca898d187e2ff45c68be118f220140b580531ade091c3598003038e072c4bf80e70b8e0664586405380a62c8a016c01b005a00f6083861507dd00b6000802100361ea404d802d00fe08d4a108d47131e26343288653187e2ff45f08c79100a00f41f58b23161a2acc41c868d0b8e228c467407f80c602da038c3d30161000600d806d001e022400080f9014a033403840778fe2263c0c285ec80a72b4c0928b1a8043006c01087a900fd00864e8801b004200147c1402180363e0c00d805306c6008411a802d06ee29cc30880b30479014e04f801b0fe2263c4c68c3f17c231e40108053005a52f401ec0770079014e3f88021005a263c61f8c79003652f40318077160618440598ae4805b006c029402193a2003c174811d020a048c010802d03b9027e4e8871f0036003c04d8b1d2cba02f404f89eb00ee2b5a05ec5d1014a022403680fb024604dc09681b522aa054426d8a348137007c007401b803607dc00780a5002d026605e812b013100f6581865f19e5006e09e801b001e029400b8141007a026c09d80c71a8d026e0a0809a807b003c0c981410079026e019803d801e029400b803d013504f609e8141822e049ca51413d807a003c05280171cc604f43999312827b00f47e4413b807a006c32686510ca60ffc4eb8af915462bd43b78e3706da263c4ca898d1a2230fc5fe8d79171a2d9412390bf0e0e000c215859e800308c400041399cda000209bc2a3000104b6152800080430084000412b839a0002094ce1d0001049e1c1800082470acc000409981320002090cb430001047e129800082330464000411d8ff6000208bcb830001045665a800082270cb4000410f8e160002085cc810001041643e800082072db40004101a94e000207fc7130001033e067800081fb4d4c00040fba5be000207cd2050001000e001871081ef4e5c00040f189560002076d271000103aeb1d800081d358cc00040e18a2a000206fd455000103767af800081b74cac00040d9a61a000206bd21f000103468b08000819b39dc00040cb93fa0002064ce030001030e6a7800081830df400040bf81be000205ec0dd000102e6180800081630cd400040ab80060de2052c303000102861fe800081130fd400040858402000203dc207000101e60fc800080db0e44000406386fe0002025c397000100f601e800f00964edca51404b800232643dd40458002117c944833a807b00f4000800f0606032201ec001001e0c0c7a1941500021bbc1cb80491c0258ec03285b90a4615bc93184b10e26003c1818f430036031c3008a310c5e0dac3f88681085e1f244cb81a905963bb200fc0010606099400f85d700d6028429e87e6803f0004132801e805f00040fc82c2803f09a49d986a722c21d240a1401b8046000400793d92945003e000800f06c600f400f82350036081c9cb8dc1076205dc0d7829300da067445480008037000c031800f007a007c0178033017e012c03c801b0e6601bca6c93ad134626944ce850b06ee365c6918d79137e29ac538868d2c6a307492390bf0b82131c34981df008901e600f82290002003c01e801f046a0d8c01787eb06160b4a031c01f007a003c175837704e1012e00f819d003e08a4000800f007a007c11a836308da023c2dc8791004a18ac97493ee803f000400f83831706018c025803d001e185ca50836d1541018e000801f070610ea025c03d2896003a00fc03d001e012c00f80412899007e007803d0096007c0634045913e247c0f980451b41012e00083011e86) (ReplayFast.packedGroup 6 0x1dcc00b82350fbe03940e280790006268c4d2819b12d6083498395d68007001c0008005007e014c1b98033057a171c0e98733001a0e24007834d00220d7c3b9868d19aa50ec329865107d620e400186b31a16254401a8bc5211100260028007000200fc02981d30e6600341c4800f069a142c1b98033057a171c346808f004a18ac1398009187e2ff447f8989009a2292004c0050002001c01f8053002602840e98733001a0e24008835f0ee604d4346895d12ee42fc0eb8fcb0596409414e8009134900460208229000a000400981d30d1a0dcc006801501ca01e43dc820d00321dc43cd86d7277625745fe80108033001407287db0fbe00cc73c853b08c2104c00c8100802b0104052808f0c5609840508e2b079e0f24a2d962d1f164eea009c005000200fc003805306e600cc0e98733001e0d3400683890de213a411683d908464d7400a89a3134a2674b218d971a4635e44718bbf217e0ebc0e48866801f000400982df0212004c00781190451004e0078013024e0672009cf15001f0014000800d03a60dcc3468033001e004c114819300bd004e000803f000e074c1378131071d00460008007007e074c399880507a63834028400f801e0674002800106e61fac007806100a1003e002803f0002001c029837300660af42e3800f00c6142c0e9868d0e6602e419f800d071204340c9801700921bc4037826f01a60f6402a8015134a26744d380132c86131c26782ff05fa35e447481e310a215cc0b888dd00ae02ac014400f8fd6118c06d400d800a00fc0038001001e006c077835f0d2a1dcc008801f001a0b7c010844d04fa0454b09895c8043000400382df0ee61a5401984e904e90036000835f0d2a00340194011800a006c007801f004201b400880a50112113408a93a103b62dc48a5804f25ad0046007806d0022008405280892742556a010c005000200fc003801f001e00cc15e85c703a6006c1af87730d2a03bc37884e903fa21d41028d0b133a25a4127824b006228742938002803f001c002803f0002003c01982bd0b8e006c1af87730d2a03bc0c9810b0de208341a9895d17fa259c46b803105fe0bf420840118046004200dc001001e0af400d82df0c1609bc02082288037008c7d98011833a1f741bd80fa801f0014000800f05be0044373837301921bc415e8005000200fc003805301de0d7c23c869509f63894a4983a912b900460028001001e0b7c1b9805d0211003e002800106e6003c008801b06be1a54006c005000200fc07780c91e2a13a4006401b800a00041b9869f000201b40784011800e00fc0028001001e1b9c1b9801106be3c54137822505790046002800106e61a7c087400f800a00043738373066209bc15e85bf001e0d7c008834d00360324378401b807e001c34a87791dd63b12008c001000a0dcc06083310192049c07b810f00ea035c071809c801f00140008373018a03640894007800a00041a140058002001c00293b703b10016000800700660af42e3800f071200141af86950082096c008834d046a03d406a86f10452001c3dd87db001e01aa008d077000d003e02d8027000d0036041826e800f000401f86e7000e003c008826f057a197c0348039001a02d2008c001001e001c373801106be003434a8f1506c20b7a008c0010022001c34f87451aea0b7c15e86130132096a007c0010dce0af4008800f04de16fc00d801f06be00e4006802f0042152a017c001007e014c34a838904de02941d386e7069a115c0238c9f28f626b432a865705f22ff44b388050dfe0f4c1f582490bc20a7c9df40218002001c3708011001e007c1af80390dce003434a8045004200bc2108459103a0e5405689ad0a4a046c02187df0bae052c0428bb2805f0344061814b01c6038403240218b721b843ac84e3007a04e428d8a310265006e0078001057a073c137400f80020af400386e70ba200bc01d835f00721a5400782df191225745c689b10041003e37084e5001e006a01dc01f002300043788011071200740348006805f00043738007001a1a7c3a28d750115004601d8006801325ac93a4007807e014c0008007071200bc0e982bd0dce016432f826f0c9a002430582df0b7200441d3868d0dde012ca0c911d016a0f4c1f583ed135e26b438f873d108e123447e931d111a3f7c09780a3018604fc0bd819d01fe11ba025c02f0ee2067401f8001057a1b9c02c865f03a600bc137864d0c160b7c37780070712002400880a5009603fc1229263009203ac1a68457010231c42588e571a0632748bc8091019e26d40d482cb01be21446f8402f800200fc02982bd0dce016432f8011074e001c1c481d30d1a00bc1af8039001a383c4d68bfd23da013445c8066805f00040e98001057a02941c486e7002e096c038911d135e349c6918d7105be014401780790f720d3411a8457041a4322038c03f00e247b43b8878d0f1e01dc039880280ef00fc02986530ca201cc383807680e3000415e865f133a2f84652807080ef000401f825b057a197c4318bf1086606ac07989b3169a21bc11483d3025e4ecc02840738e3e14ec038c0510451016602c819d0002001c1c4801100b2007c01c82bd03a609bc373800d24b60b7c37785b9014a012c07f824524c60124638807308ae011c040866d0b2e12c43e489b522f204cc16588510352)) (q (ReplayFast.packedGroup 3 0xe2403d80f10dd200ac09383630242293c38f825b098213640058033231e193440189a31256349c2f480bb0222037468286f08017001c01f800100061a7c004826f001e00341c486e708ae1de464f92730c9a1bc401681dd29e900260008003022e096c78a8798800700140298001007e001c007834d001a0e240e983730e661a340198013074e000c137864d0106333440182fb05f2131c26789a3134a2674422800b1a4635e44b584a311d222e448c90bf099a0024298877321a200da004c03f0c9a17040c493108007000400980a5002e000c00483c2800700fc0038001000a00340078013014a074c399801106be) (q (ReplayFast.packedGroup 2 0x2c077835f0d2a049c12d8235002200cc2e0864d0106200c17d82f9134626944d3892b12d621447f88a1d0a5a149c41e870f085617a494b89c5035900460028007007e00041af87730d2a03bc004826f001e00341c486e7003a011c37889af005e1f54246400b807e0004001869f001209bc007834d001a) (ReplayFast.packedGroup 1 0x400182df00120422001c005000200fc0038053001209bc00186ab001e0d3400683890a16))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466004 : (runProg 6 (evenMask 217) (s2466004,get4 s2466004 0) p2466004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h64 h84 h107 h110 h112 h115 h122 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466004 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3178,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z880,Z3944,Z880,Z880⟩,Z1514,(R u44 Z2179 44)⟩,⟨⟨(R u71 Z312 71),Z3424,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),Z4031,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1610 u64 64),(R u112 (R (R Z2483 u108 108) u110 110) 112)⟩,⟨⟨Z506,Z3633,Z506,Z506⟩,⟨(R u121 Z1246 121),(R Z4123 u107 107),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1768,(R Z2724 u61 61)⟩,⟨⟨(R u7 Z694 7),Z3835,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,(R u7 Z1976 7),Z2815⟩⟩,⟨⟨⟨Z35,(R (R Z3235 u61 61) u64 64),Z35,Z35⟩,⟨(R u84 Z978 84),Z3962,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1534,Z2276⟩,⟨⟨(R u1 Z383 1),Z3489,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1113 7),Z4065,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1640,(R u121 Z2522 121)⟩,⟨⟨Z565,Z3690,Z565,Z565⟩,⟨Z1280,Z4151,Z1280,Z1280⟩,(R Z1850 u108 108),Z2754⟩,⟨⟨(R u71 Z729 71),Z3875,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1420,Z2017,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3321,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1000 84),Z3984,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1553,(R (R Z2323 u110 110) u125 125)⟩,⟨⟨Z428,Z3547,Z428,Z428⟩,⟨(R u71 Z1152 71),Z4085,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1693,Z2579⟩,⟨⟨(R Z602 u5 5),Z3746,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1327,Z1890,Z2776⟩,⟨⟨(R u112 Z784 112),Z3904,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1465,(R u57 Z2070 57),Z2897⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3376,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4011,Z1039,Z1039⟩,Z1576,Z2395⟩,⟨⟨Z468,Z3585,Z468,Z468⟩,⟨Z1198,(R Z4103 u107 107),Z1198,Z1198⟩,Z1730,Z2685⟩,⟨⟨(R u6 Z644 6),Z3789,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1374,(R u6 Z1925 6),Z2796⟩,⟨⟨(R u65 Z832 65),Z3922,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1490,Z2122,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3183 u58 58) u61 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z3950,Z889,Z889⟩,Z1519,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3443,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z4051,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1614,(R (R u112 (R (R Z2487 u108 108) u110 110) 112) u128 128)⟩,⟨⟨(R Z525 u107 107),Z3644,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u121 Z1255 121),(R Z4129 u107 107),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R (R Z1798 u107 107) u115 115),Z2730⟩,⟨⟨(R u7 Z701 7),Z3841,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1408,(R u71 Z1991 71),Z2820⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3255,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z986 84),Z3970,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1538,Z2281⟩,⟨⟨(R u65 Z396 65),Z3498,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1122 7),Z4070,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1653 1),(R Z2537 u115 115)⟩,⟨⟨(R Z577 u108 108),Z3708,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1294 u58 58),Z4160,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1864,Z2758⟩,⟨⟨Z739,Z3880,Z739,Z739⟩,Z1430,(R u112 Z2039 112),Z2859⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3328,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1004,Z3989,Z1004,Z1004⟩,Z1562,(R Z2328 u125 125)⟩,⟨⟨Z440,Z3564,Z440,Z440⟩,⟨Z1158,Z4089,Z1158,Z1158⟩,Z1704,(R Z2589 u122 122)⟩,⟨⟨Z613,Z3754,Z613,Z613⟩,(R Z1345 u59 59),(R Z1901 u69 69),Z2782⟩,⟨⟨(R u1 Z798 1),Z3910,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1476 u125 125),(R u57 Z2078 57),Z2908⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3384,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z4017,Z1048,Z1048⟩,Z1582,Z2401⟩,⟨⟨Z473,Z3596,Z473,Z473⟩,⟨(R u84 Z1207 84),Z4109,(R u84 Z1207 84),(R u84 Z1207 84)⟩,Z1741,(R u84 Z2689 84)⟩,⟨⟨(R u6 Z651 6),Z3805,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1379,(R u70 Z1941 70),Z2802⟩,⟨⟨Z840,Z3930,Z840,Z840⟩,Z1494,(R Z2142 u58 58),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u51 Z913 51),Z3954,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1525,(R u44 Z2231 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3465,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z4056,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1621,(R u57 Z2496 57)⟩,⟨⟨(R u44 Z531 44),Z3661,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u121 Z1261 121),Z4135,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u44 Z1810 44),Z2742⟩,⟨⟨Z709,Z3860,Z709,Z709⟩,(R u84 Z1412 84),(R u71 Z1999 71),Z2834⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3259 u125 125) u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z990 84),Z3974,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1543,(R Z2297 u61 61)⟩,⟨⟨(R u65 Z405 65),Z3517,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4075,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1670 65),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z583,Z3719,Z583,Z583⟩,⟨Z1307,Z4164,Z1307,Z1307⟩,(R Z1875 u5 5),Z2762⟩,⟨⟨Z768,Z3884,Z768,Z768⟩,(R Z1451 u61 61),(R u112 Z2045 112),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3339,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1025 u5 5),(R Z3995 u107 107),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1566,Z2337⟩,⟨⟨Z451,Z3570,Z451,Z451⟩,⟨(R Z1184 u20 20),Z4093,(R Z1184 u20 20),(R Z1184 u20 20)⟩,Z1715,(R u51 Z2607 51)⟩,⟨⟨Z622,Z3775,Z622,Z622⟩,Z1355,(R u6 Z1912 6),Z2786⟩,⟨⟨(R u1 Z806 1),Z3914,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1480 u125 125),(R u121 Z2096 121),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3390,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1056 u69 69),Z4021,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1586,(R u112 Z2412 112)⟩,⟨⟨Z480,Z3610,Z480,Z480⟩,⟨(R u57 Z1223 57),(R Z4113 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1745,(R u84 Z2693 84)⟩,⟨⟨(R u70 Z667 70),Z3817,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,(R Z1952 u110 110),Z2806⟩,⟨⟨Z863,Z3934,Z863,Z863⟩,Z1500,(R (R (R Z2166 u108 108) u110 110) u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z926 84),Z3958,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1530,(R u44 Z2238 44)⟩,⟨⟨(R u1 Z373 1),Z3472,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z4061,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1636 u128 128),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z556,Z3670,Z556,Z556⟩,⟨Z1271,Z4139,Z1271,Z1271⟩,Z1841,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3866,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u84 Z1416 84),(R u71 Z2004 71),Z2841⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3317,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z995 84),Z3978,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1547,Z2313⟩,⟨⟨Z417,Z3524,Z417,Z417⟩,⟨(R u71 Z1144 71),Z4079,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1681 65),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z593,Z3733,Z593,Z593⟩,(R Z1319 u122 122),Z1883,Z2767⟩,⟨⟨(R u112 Z775 112),Z3897,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1457,(R u112 Z2054 112),Z2889⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3357,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1032,Z4005,Z1032,Z1032⟩,Z1571,(R Z2351 u48 48)⟩,⟨⟨Z459,Z3577,Z459,Z459⟩,⟨Z1191,Z4099,Z1191,Z1191⟩,Z1722,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z633,Z3783,Z633,Z633⟩,Z1370,(R u6 Z1920 6),Z2791⟩,⟨⟨(R u65 Z821 65),Z3918,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1485,(R u121 Z2109 121),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3412,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1065 6),Z4027,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1598,Z2424⟩,⟨⟨Z490,Z3616,Z490,Z490⟩,⟨(R u57 Z1231 57),Z4119,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u51 Z1752 51),Z2707⟩,⟨⟨(R Z682 u110 110),Z3828,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1399 u20 20),(R u7 Z1967 7),(R u51 Z2811 51)⟩,⟨⟨(R u84 Z873 84),Z3938,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1510,(R u44 Z2171 44),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z882 84),Z3947,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1516,Z2181⟩,⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z4048,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1611 u64 64),(R (R u112 (R (R Z2484 u108 108) u110 110) 112) u128 128)⟩,⟨⟨Z512,Z3635,Z512,Z512⟩,⟨(R u121 Z1249 121),(R Z4125 u107 107),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1773,(R Z2725 u61 61)⟩,⟨⟨(R u7 Z695 7),Z3837,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1405,(R u7 Z1978 7),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z981 84),Z3965,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1535,Z2277⟩,⟨⟨(R u1 Z385 1),Z3491,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1116 7),Z4066,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1644 1),(R u121 Z2523 121)⟩,⟨⟨Z574,Z3691,Z574,Z574⟩,⟨(R Z1291 u58 58),Z4152,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1851 u108 108),Z2755⟩,⟨⟨(R u71 Z730 71),Z3876,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u84 Z1421 84),Z2023,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3323,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),Z3985,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1555,(R (R Z2325 u110 110) u125 125)⟩,⟨⟨Z431,Z3550,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4086,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1696,Z2580⟩,⟨⟨Z609,Z3749,Z609,Z609⟩,Z1330,Z1892,Z2777⟩,⟨⟨Z786,Z3907,Z786,Z786⟩,Z1466,(R u57 Z2072 57),Z2901⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3378,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4013,Z1041,Z1041⟩,Z1578,Z2396⟩,⟨⟨Z469,Z3589,Z469,Z469⟩,⟨(R u84 Z1200 84),Z4104,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1731,(R u84 Z2686 84)⟩,⟨⟨(R u6 Z647 6),Z3791,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,Z1926,Z2797⟩,⟨⟨(R u65 Z834 65),Z3925,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1491,Z2124,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3184 u58 58) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z3951,Z896,Z896⟩,Z1520,(R u44 Z2225 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3445,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z4052,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1615,Z2488⟩,⟨⟨(R Z526 u107 107),Z3645,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u121 Z1257 121),(R Z4130 u107 107),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1799,Z2736⟩,⟨⟨(R u7 Z703 7),Z3854,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u84 Z1409 84),(R u71 Z1993 71),Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3256,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z987 84),Z3971,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1539,Z2283⟩,⟨⟨(R u65 Z399 65),Z3500,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z4072,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1655 1),Z2541⟩,⟨⟨(R Z578 u108 108),Z3710,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1295 u58 58),Z4161,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1866,Z2759⟩,⟨⟨Z745,Z3881,Z745,Z745⟩,Z1433,Z2040,Z2863⟩⟩,⟨⟨⟨Z189,Z3331,Z189,Z189⟩,⟨Z1013,Z3991,Z1013,Z1013⟩,Z1563,Z2334⟩,⟨⟨Z443,Z3566,Z443,Z443⟩,⟨Z1163,Z4090,Z1163,Z1163⟩,Z1705,(R Z2591 u122 122)⟩,⟨⟨Z616,Z3756,Z616,Z616⟩,(R Z1346 u59 59),(R Z1904 u69 69),Z2783⟩,⟨⟨(R u1 Z800 1),Z3911,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1477 u125 125),(R u57 Z2080 57),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3385,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z4018,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1583,(R Z2404 u48 48)⟩,⟨⟨Z474,Z3602,Z474,Z474⟩,⟨Z1213,Z4110,Z1213,Z1213⟩,Z1742,Z2690⟩,⟨⟨(R u6 Z653 6),Z3806,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1381,(R u70 Z1944 70),Z2803⟩,⟨⟨Z845,Z3931,Z845,Z845⟩,Z1496,Z2152,(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u51 Z916 51),Z3955,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1526,(R u44 Z2232 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3467,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z4058,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1625,(R u57 Z2497 57)⟩,⟨⟨(R u44 Z543 44),Z3663,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1263,Z4136,Z1263,Z1263⟩,(R Z1822 u52 52),Z2745⟩,⟨⟨(R u71 Z714 71),Z3861,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1413,(R u71 Z2000 71),Z2835⟩⟩,⟨⟨⟨Z88,(R (R Z3260 u125 125) u128 128),Z88,Z88⟩,⟨(R u84 Z992 84),Z3975,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1544,(R Z2299 u61 61)⟩,⟨⟨(R u65 Z409 65),Z3519,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1130 7),Z4076,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1673 65),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z584,Z3721,Z584,Z584⟩,⟨Z1312,Z4165,Z1312,Z1312⟩,Z1879,Z2764⟩,⟨⟨(R u112 Z769 112),Z3885,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1453 u61 61),(R u112 Z2048 112),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3341,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1027 u5 5),Z3997,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1567,Z2339⟩,⟨⟨Z453,Z3572,Z453,Z453⟩,⟨(R Z1186 u20 20),Z4095,(R Z1186 u20 20),(R Z1186 u20 20)⟩,Z1716,(R u51 Z2610 51)⟩,⟨⟨Z625,Z3776,Z625,Z625⟩,Z1365,(R u6 Z1914 6),Z2787⟩,⟨⟨(R u1 Z808 1),Z3915,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1481,(R u121 Z2098 121),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3403,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,(R Z4022 u107 107),Z1057,Z1057⟩,Z1587,(R u112 Z2416 112)⟩,⟨⟨Z481,Z3613,Z481,Z481⟩,⟨(R u57 Z1225 57),Z4114,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1746,(R Z2694 u115 115)⟩,⟨⟨(R u70 Z670 70),Z3823,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1388,Z1958,(R u51 Z2807 51)⟩,⟨⟨(R Z866 u20 20),Z3935,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1502,(R (R Z2167 u108 108) u122 122),Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z929 84),(R Z3959 u107 107),(R u84 Z929 84),(R u84 Z929 84)⟩,Z1531,(R u44 Z2239 44)⟩,⟨⟨(R u1 Z376 1),Z3473,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1103 70),Z4062,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1637 u128 128),(R u57 Z2505 57)⟩,⟨⟨Z558,Z3671,Z558,Z558⟩,⟨Z1274,Z4148,Z1274,Z1274⟩,(R Z1846 u108 108),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3868,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,Z2005,Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3318,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z996 84),Z3979,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1549,Z2315⟩,⟨⟨Z421,Z3525,Z421,Z421⟩,⟨(R u71 Z1146 71),(R Z4080 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1684 65),Z2570⟩,⟨⟨Z596,Z3735,Z596,Z596⟩,(R Z1320 u122 122),Z1884,Z2768⟩,⟨⟨Z777,Z3899,Z777,Z777⟩,Z1459,Z2060,Z2891⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3372,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1034,Z4007,Z1034,Z1034⟩,Z1572,Z2382⟩,⟨⟨Z460,Z3579,Z460,Z460⟩,⟨Z1193,Z4100,Z1193,Z1193⟩,Z1724,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z635 6),Z3784,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1371,(R u6 Z1921 6),Z2792⟩,⟨⟨(R u65 Z824 65),(R Z3919 u107 107),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,Z2117,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3413,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1067 6),Z4028,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1604,(R Z2434 u107 107)⟩,⟨⟨Z493,Z3619,Z493,Z493⟩,⟨(R u57 Z1232 57),Z4120,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u51 Z1754 51),Z2713⟩,⟨⟨Z686,Z3829,Z686,Z686⟩,(R Z1400 u20 20),(R u7 Z1968 7),(R u51 Z2812 51)⟩,⟨⟨(R u84 Z875 84),Z3939,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1511,(R u44 Z2172 44),(R (R Z3102 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z884 84),Z3948,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1517,Z2183⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3437,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z4049,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1612 u64 64),(R (R u112 (R Z2485 u110 110) 112) u128 128)⟩,⟨⟨(R Z522 u107 107),Z3641,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u121 Z1251 121),(R Z4127 u107 107),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R (R Z1796 u107 107) u115 115),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z697 7),Z3839,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u84 Z1406 84),Z1979,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z983 84),Z3966,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1536,Z2278⟩,⟨⟨(R u1 Z386 1),Z3495,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1118 7),(R Z4067 u107 107),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1647 1),(R u121 Z2531 121)⟩,⟨⟨(R Z575 u108 108),Z3696,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1292 u58 58),Z4158,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1852,Z2756⟩,⟨⟨(R u71 Z732 71),Z3877,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1424,(R Z2033 u48 48),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3325,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),Z3986,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1558,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z433,Z3551,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4087,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1699,Z2583⟩,⟨⟨Z610,Z3750,Z610,Z610⟩,Z1333,Z1895,Z2780⟩,⟨⟨Z792,Z3908,Z792,Z792⟩,Z1468,(R u57 Z2074 57),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3380,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z4014,Z1043,Z1043⟩,Z1579,Z2398⟩,⟨⟨Z471,Z3591,Z471,Z471⟩,⟨(R u84 Z1202 84),Z4106,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1733,Z2687⟩,⟨⟨(R u6 Z648 6),Z3801,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1376,(R u70 Z1935 70),Z2800⟩,⟨⟨(R u65 Z835 65),Z3926,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1492,(R u44 Z2128 44),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3952,Z898,Z898⟩,Z1522,(R u44 Z2226 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3446,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),(R Z4053 u107 107),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1616,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z527,Z3654,Z527,Z527⟩,⟨(R u121 Z1258 121),(R Z4131 u107 107),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1800,Z2738⟩,⟨⟨(R u7 Z704 7),Z3858,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u84 Z1410 84),(R u71 Z1994 71),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3257,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z988 84),Z3972,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1540,Z2287⟩,⟨⟨(R u65 Z402 65),Z3501,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1126 7),Z4073,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1659 1),Z2548⟩,⟨⟨(R Z579 u108 108),Z3716,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1301,Z4162,Z1301,Z1301⟩,Z1869,Z2760⟩,⟨⟨Z751,Z3882,Z751,Z751⟩,Z1445,(R u112 Z2042 112),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3333,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1019,Z3993,Z1019,Z1019⟩,Z1564,Z2335⟩,⟨⟨Z448,Z3568,Z448,Z448⟩,⟨Z1172,Z4091,Z1172,Z1172⟩,Z1707,(R Z2592 u122 122)⟩,⟨⟨Z618,Z3757,Z618,Z618⟩,(R Z1347 u59 59),Z1905,Z2784⟩,⟨⟨(R u1 Z802 1),Z3912,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1478 u125 125),(R u57 Z2081 57),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3386,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1053 u69 69),Z4019,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1584,(R u112 Z2410 112)⟩,⟨⟨Z477,Z3606,Z477,Z477⟩,⟨Z1216,Z4111,Z1216,Z1216⟩,Z1743,(R u84 Z2691 84)⟩,⟨⟨(R u70 Z661 70),Z3811,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1382,(R u70 Z1947 70),Z2804⟩,⟨⟨Z852,Z3932,Z852,Z852⟩,Z1497,(R (R (R Z2164 u108 108) u110 110) u122 122),(R (R Z3050 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3210 u110 110) u122 122) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z919 u20 20),Z3956,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1528,(R u44 Z2233 44)⟩,⟨⟨Z368,Z3469,Z368,Z368⟩,⟨(R u70 Z1099 70),Z4059,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1634,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z548,Z3665,Z548,Z548⟩,⟨Z1269,Z4137,Z1269,Z1269⟩,Z1828,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3862,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1414,(R u71 Z2002 71),Z2836⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3261 u125 125) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z993 84),Z3976,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1545,(R Z2301 u61 61)⟩,⟨⟨(R u65 Z411 65),Z3521,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1139 71),Z4077,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1675 65),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z586,Z3722,Z586,Z586⟩,⟨(R Z1317 u122 122),Z4166,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1880,Z2765⟩,⟨⟨Z771,Z3886,Z771,Z771⟩,(R Z1454 u61 61),Z2049,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3352,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1028 u5 5),Z3998,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1569,Z2346⟩,⟨⟨Z454,Z3574,Z454,Z454⟩,⟨(R Z1189 u20 20),Z4097,(R Z1189 u20 20),(R Z1189 u20 20)⟩,Z1720,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3778,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1367,(R u6 Z1915 6),Z2788⟩,⟨⟨(R u1 Z811 1),Z3916,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1482,(R u121 Z2100 121),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3408,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4023,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1589,(R u112 Z2418 112)⟩,⟨⟨Z484,Z3614,Z484,Z484⟩,⟨(R u57 Z1226 57),Z4116,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u51 Z1749 51),Z2700⟩,⟨⟨(R u70 Z673 70),Z3826,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,(R u7 Z1962 7),Z2808⟩,⟨⟨(R Z868 u20 20),Z3936,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1508,(R (R Z2168 u110 110) u122 122),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R Z3960 u107 107),Z935,Z935⟩,Z1532,(R u44 Z2243 44)⟩,⟨⟨(R u1 Z377 1),Z3479,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1105,Z4063,Z1105,Z1105⟩,(R Z1638 u128 128),(R u57 Z2506 57)⟩,⟨⟨Z559,Z3684,Z559,Z559⟩,⟨Z1275,Z4149,Z1275,Z1275⟩,(R Z1847 u108 108),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3873,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u84 Z1418 84),Z2011,Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3319,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z998 84),Z3980,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1550,Z2317⟩,⟨⟨Z424,Z3545,Z424,Z424⟩,⟨(R u71 Z1148 71),Z4081,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1685 65),Z2573⟩,⟨⟨Z599,Z3737,Z599,Z599⟩,(R Z1321 u122 122),Z1886,Z2770⟩,⟨⟨(R u112 Z778 112),Z3901,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1460,Z2064,Z2892⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3373,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1035,Z4009,Z1035,Z1035⟩,Z1573,Z2393⟩,⟨⟨Z463,Z3581,Z463,Z463⟩,⟨(R u84 Z1194 84),Z4101,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1725,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u6 Z638 6),Z3786,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1372,(R u6 Z1923 6),Z2793⟩,⟨⟨(R u65 Z828 65),(R Z3920 u107 107),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1487,(R u44 Z2119 44),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3415,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1069 6),Z4029,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1608,(R u112 Z2470 112)⟩,⟨⟨Z496,Z3620,Z496,Z496⟩,⟨(R u57 Z1234 57),Z4121,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u51 Z1760 51),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3830,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1402,(R u7 Z1971 7),(R u51 Z2813 51)⟩,⟨⟨Z876,Z3941,Z876,Z876⟩,Z1512,(R u44 Z2175 44),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z886 84),Z3949,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1518,Z2185⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3441,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z4050,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1613 u64 64),(R (R u112 (R Z2486 u108 108) 112) u128 128)⟩,⟨⟨(R Z524 u107 107),Z3642,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u121 Z1252 121),(R Z4128 u107 107),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R (R Z1797 u107 107) u115 115),Z2729⟩,⟨⟨(R u7 Z700 7),Z3840,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1407,(R u71 Z1988 71),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3254,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z984 84),Z3969,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1537,Z2280⟩,⟨⟨Z391,Z3496,Z391,Z391⟩,⟨(R u7 Z1120 7),Z4068,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1649 1),(R u121 Z2532 121)⟩,⟨⟨(R Z576 u108 108),Z3707,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1293 u58 58),Z4159,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1860,Z2757⟩,⟨⟨Z735,Z3879,Z735,Z735⟩,Z1428,Z2038,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3327,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1003 84),Z3987,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1561,(R (R Z2327 u110 110) u125 125)⟩,⟨⟨Z437,Z3563,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4088,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1701,(R Z2588 u122 122)⟩,⟨⟨Z612,Z3752,Z612,Z612⟩,(R Z1344 u59 59),(R Z1900 u69 69),Z2781⟩,⟨⟨(R u1 Z795 1),Z3909,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1471,(R u57 Z2076 57),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3382,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,Z4016,Z1045,Z1045⟩,Z1581,Z2399⟩,⟨⟨Z472,Z3593,Z472,Z472⟩,⟨Z1204,Z4108,Z1204,Z1204⟩,Z1736,(R u84 Z2688 84)⟩,⟨⟨(R u6 Z650 6),Z3803,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1378,(R u70 Z1938 70),Z2801⟩,⟨⟨(R u65 Z837 65),Z3929,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1493,(R u44 Z2130 44),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u51 Z911 51),Z3953,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1523,(R u44 Z2227 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3447,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),Z4054,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1619,(R u57 Z2493 57)⟩,⟨⟨Z528,Z3656,Z528,Z528⟩,⟨(R u121 Z1260 121),Z4133,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u44 Z1804 44),Z2739⟩,⟨⟨(R u7 Z706 7),Z3859,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1411,(R u71 Z1997 71),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3258 u125 125) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z989 84),Z3973,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1541,Z2294⟩,⟨⟨(R u65 Z403 65),Z3505,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1127 7),Z4074,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1661,Z2551⟩,⟨⟨Z580,Z3718,Z580,Z580⟩,⟨Z1303,Z4163,Z1303,Z1303⟩,(R Z1874 u5 5),Z2761⟩,⟨⟨(R Z761 u48 48),Z3883,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1450 u61 61),Z2043,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3335,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1022,Z3994,Z1022,Z1022⟩,Z1565,Z2336⟩,⟨⟨Z450,Z3569,Z450,Z450⟩,⟨Z1178,(R Z4092 u107 107),Z1178,Z1178⟩,Z1710,(R Z2593 u122 122)⟩,⟨⟨Z619,Z3763,Z619,Z619⟩,(R Z1348 u59 59),(R u6 Z1909 6),Z2785⟩,⟨⟨(R u1 Z804 1),Z3913,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1479 u125 125),(R u57 Z2083 57),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3388,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1054 u69 69),Z4020,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1585,(R u112 Z2411 112)⟩,⟨⟨Z478,Z3608,Z478,Z478⟩,⟨(R u57 Z1220 57),Z4112,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1744,(R u84 Z2692 84)⟩,⟨⟨(R u70 Z664 70),Z3816,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1385,(R u70 Z1950 70),Z2805⟩,⟨⟨Z854,Z3933,Z854,Z854⟩,Z1499,(R (R Z2165 u108 108) u110 110),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3211,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z925 84),Z3957,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1529,(R u44 Z2237 44)⟩,⟨⟨(R u1 Z370 1),Z3470,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z4060,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1635 u128 128),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z554,Z3668,Z554,Z554⟩,⟨Z1270,Z4138,Z1270,Z1270⟩,Z1837,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3864,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u84 Z1415 84),(R u71 Z2003 71),Z2840⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3263 u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z994 84),Z3977,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1546,(R Z2302 u61 61)⟩,⟨⟨(R u65 Z412 65),Z3522,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1142 71),Z4078,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1676 65),(R Z2566 u58 58)⟩,⟨⟨Z590,Z3726,Z590,Z590⟩,⟨(R Z1318 u122 122),Z4167,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1881,Z2766⟩,⟨⟨(R u112 Z772 112),Z3896,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1456,(R u112 Z2051 112),Z2888⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3353,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1031,Z4001,Z1031,Z1031⟩,Z1570,Z2348⟩,⟨⟨Z457,Z3575,Z457,Z457⟩,⟨(R u84 Z1190 84),Z4098,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1721,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3780,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1369,(R u6 Z1918 6),Z2790⟩,⟨⟨Z814,Z3917,Z814,Z814⟩,Z1483,(R u121 Z2107 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3410,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4025,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1592,Z2422⟩,⟨⟨Z486,Z3615,Z486,Z486⟩,⟨(R u57 Z1229 57),Z4118,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1751,Z2704⟩,⟨⟨(R u70 Z676 70),Z3827,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1394,(R u7 Z1965 7),Z2809⟩,⟨⟨(R u84 Z872 84),Z3937,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1509,(R (R (R Z2169 u108 108) u110 110) u122 122),(R (R Z3100 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z950 u115 115),Z3961,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1533,(R (R u44 Z2249 44) u48 48)⟩,⟨⟨(R u1 Z379 1),Z3488,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z4064,Z1110,Z1110⟩,(R Z1639 u128 128),(R u121 Z2519 121)⟩,⟨⟨Z564,Z3689,Z564,Z564⟩,⟨Z1277,Z4150,Z1277,Z1277⟩,(R Z1849 u108 108),Z2753⟩,⟨⟨(R u71 Z727 71),Z3874,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u84 Z1419 84),Z2014,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3320,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),Z3983,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1552,Z2320⟩,⟨⟨Z427,Z3546,Z427,Z427⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1687,Z2577⟩,⟨⟨(R Z601 u5 5),Z3739,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,Z1889,Z2771⟩,⟨⟨(R u112 Z781 112),Z3903,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1462,(R u57 Z2067 57),Z2895⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3375,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4010,Z1037,Z1037⟩,Z1575,Z2394⟩,⟨⟨Z466,Z3582,Z466,Z466⟩,⟨(R u84 Z1196 84),Z4102,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1727,Z2684⟩,⟨⟨(R u6 Z642 6),Z3787,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1373,(R u6 Z1924 6),Z2794⟩,⟨⟨(R u65 Z830 65),Z3921,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,(R u44 Z2121 44),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3417,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z4030,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1609 u64 64),(R (R u112 (R (R Z2482 u108 108) u110 110) 112) u128 128)⟩,⟨⟨Z503,Z3623,Z503,Z503⟩,⟨(R u57 Z1235 57),Z4122,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u51 Z1763 51),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z691 7),Z3833,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u84 Z1403 84),(R u7 Z1973 7),Z2814⟩,⟨⟨Z878,Z3943,Z878,Z878⟩,Z1513,(R u44 Z2177 44),Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466004 ok2466004)
