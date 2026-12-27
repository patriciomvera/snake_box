import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2441140 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 116558433779736) (lf 286739) (lf 286739)) (lf 12685025453) (lf 14832738507) (lf 62129856897071)) (node (node (lf 87421443301523) (lf 117661971955796) (lf 87421443301523) (lf 87421443301523)) (lf 103916265447589) (lf 122060220711062) (lf 8389615723)) (node (lf 14966595743) (lf 105015911276715) (lf 15369789603) (lf 3260685)) (node (lf 96218610196643) (lf 55531042021443) (lf 1925227) (lf 3162443))) (node (node (node (lf 1679533) (lf 126455112319016) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 7449862223) (lf 140203907735759)) (node (node (lf 2214797333) (lf 128658162139236) (lf 2214797333) (lf 2214797333)) (lf 101717107957927) (lf 122060556288154) (lf 140754468831452)) (node (lf 6644080675) (lf 68723570810909) (lf 128108474425509) (lf 3277083)) (node (lf 26940786663461) (lf 56630687948871) (lf 129207851638955) (lf 3539301))) (node (node (node (lf 12013707411) (lf 138550545711156) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 16174948557) (lf 1657386792662171696)) (node (node (lf 102815008776339) (lf 139654083887216) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 139103053717709) (lf 140754603065566)) (node (lf 29139809902627) (lf 69823216705583) (lf 131407277777123) (lf 3244331)) (node (lf 8560118009301034123400) (lf 14027382921) (lf 68727060930637) (lf 3457393))) (node (node (node (lf 117108525670547) (lf 125356808634426) (lf 117108525670547) (lf 117108525670547)) (lf 12148170915) (lf 14765695172) (lf 1007667)) (node (lf 14832378013) (lf 1116994424628740264) (lf 6376104017) (lf 3219847)) (node (lf 125905692598437) (lf 1144019321196232862) (lf 16175145191) (lf 3391803)) (node (lf 837765199746654370) (lf 129206375243971) (lf 132507057823917) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 128653061865496) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 15906513101) (lf 61030076833839)) (node (node (lf 118208171548823) (lf 131955623329876) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163571348) (lf 991319) (lf 8255266875)) (node (lf 12819095703) (lf 855787295844221098) (lf 15772442819) (lf 3211535)) (node (lf 127005338443943) (lf 14295802051) (lf 109412288176133265261609034) (lf 3227987))) (node (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 16040730831) (lf 131407411994799)) (node (node (lf 101715094446217) (lf 139653278580836) (lf 101715094446217) (lf 101715094446217)) (lf 105015642841239) (lf 6241820749) (lf 1153060608667254972)) (node (lf 87650737709102135901454371) (lf 139100906021045) (lf 1062977070778040516) (lf 3309861)) (node (lf 10920724715757726105608) (lf 15503777987) (lf 1062978719843958954) (lf 3457383))) (node (node (node (lf 801725406134829203) (lf 116560447045686) (lf 801725406134829203) (lf 801725406134829203)) (lf 131953275027624) (lf 5704933395) (lf 132507192074417)) (node (lf 837756402579759250) (lf 66524279021593) (lf 8523604055) (lf 140203706269886)) (node (lf 55528357437477) (lf 11732412989545260630046) (lf 131407143526567) (lf 3211569)) (node (lf 10994736874783114616866) (lf 15637979273) (lf 110016382146554406048989228) (lf 3424627))) (node (node (node (lf 117110136316053) (lf 136351925076026) (lf 117110136316053) (lf 117110136316053)) (lf 12282388627) (lf 120960574849172) (lf 1666398938913718322)) (node (lf 8117414157133615939732) (lf 1531963) (lf 6913040483) (lf 3350935)) (node (lf 1026915284316102818) (lf 5033730115) (lf 15638257833) (lf 3162431)) (node (lf 3020251173) (lf 15772246211) (lf 139104127590573) (lf 3539325)))) (node (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 8707854109071898132676) (lf 69826438291503)) (node (node (lf 118209782145171) (lf 125358687682646) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 8120868889) (lf 1711436586065690716)) (node (lf 1297054836638056472) (lf 855786745484361882) (lf 59930162520101) (lf 3326223)) (node (lf 127005875298467) (lf 125908377182403) (lf 131407546245347) (lf 3514795))) (node (node (node (lf 1204243) (lf 1474612) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 14966972615) (lf 140203773452463)) (node (node (lf 828750302635278472) (lf 138553901154406) (lf 828750302635278472) (lf 828750302635278472)) (lf 855785096552431766) (lf 8389369885) (lf 1720444884832075838)) (node (lf 15235063971) (lf 139100905971869) (lf 1062977070777794724) (lf 3326247)) (node (lf 101716168335497) (lf 118211393151171) (lf 68727060930667) (lf 3441003))) (node (node (node (lf 29139004497941) (lf 128655075131446) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 1744981) (lf 141303419314385)) (node (lf 4093878293) (lf 101717107875993) (lf 17114587351) (lf 141304224751857)) (node (lf 10773348923201055662114) (lf 140200551866551) (lf 1044962122311188646) (lf 3424565)) (node (lf 129204361732267) (lf 127557309087880) (lf 132507057873069) (lf 3408249))) (node (node (node (lf 954862087250813074) (lf 1753174) (lf 954862087250813074) (lf 954862087250813074)) (lf 1482805) (lf 6376054807) (lf 25233924152)) (node (lf 4228112411) (lf 94905178124558541550665770) (lf 7181492323) (lf 3547567)) (node (lf 1368103) (lf 13356277955) (lf 16712016101) (lf 3547567)) (node (lf 7315267629) (lf 6241755211) (lf 9298240007368015970476) (lf 3441023)))) (node (node (node (node (lf 368669) (lf 1376296) (lf 368669) (lf 368669)) (lf 4228243499) (lf 5302214727) (lf 132507192090799)) (node (node (lf 963870386017198226) (lf 136353804124246) (lf 963870386017198226) (lf 963870386017198226)) (lf 11437260579666835947542) (lf 14832722075) (lf 1711436585126035516)) (node (lf 1335331) (lf 68723570860085) (lf 1603336999258325028) (lf 3227927)) (node (lf 1035927981128999074) (lf 125908377247941) (lf 130307900137643) (lf 3375461))) (node (node (node (lf 5570224147) (lf 126455917625396) (lf 5570224147) (lf 5570224147)) (lf 62125695672361) (lf 1712209) (lf 9372026984762365821102)) (node (node (lf 10671595675) (lf 138554169589866) (lf 10671595675) (lf 10671595675)) (lf 31339772813337) (lf 16980353237) (lf 141304358887647)) (node (lf 12013887651) (lf 1135011022429847708) (lf 1612349146651181094) (lf 3457321)) (node (lf 6789194545579406164104) (lf 1035945575865442498) (lf 68726792478797) (lf 3285391))) (node (node (node (lf 86321931657363) (lf 139650191573046) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 46734814781461) (lf 8892402629997261095088)) (node (lf 12684861595) (lf 136901614280873) (lf 140202699579599) (lf 141304157634800)) (node (lf 99517413499043) (lf 140200551833759) (lf 136904835916005) (lf 3408183)) (node (lf 102816082649251) (lf 1486230763086635074) (lf 139104127639757) (lf 3187075))) (node (node (node (lf 47832447000599) (lf 1966192) (lf 47832447000599) (lf 47832447000599)) (lf 11363446580124630417428) (lf 122609976533143) (lf 17181909176)) (node (lf 6375858207) (lf 105016045559987) (lf 106993846205060452603936802) (lf 3227913)) (node (lf 56628540137507) (lf 15235342531) (lf 136905372803241) (lf 3342661)) (node (lf 11611234469) (lf 7315497029) (lf 62129856929895) (lf 98966247473176))))) (node (node (node (node (node (lf 548883) (lf 117657945423896) (lf 548883) (lf 548883)) (lf 15906250925) (lf 15906480331) (lf 69826572574799)) (node (node (lf 100615582834835) (lf 125358553464916) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447573) (lf 122060220711062) (lf 8389615675)) (node (lf 10671579287) (lf 105015911276699) (lf 15772475619) (lf 3293453)) (node (lf 100616656707747) (lf 55531042086981) (lf 67627415085163) (lf 3195211))) (node (node (node (lf 13691617436) (lf 128654135607336) (lf 13691617436) (lf 13691617436)) (lf 11879702699) (lf 14027448523) (lf 140203907735727)) (node (node (lf 84122774184073) (lf 131956697071716) (lf 84122774184073) (lf 84122774184073)) (lf 101717107957911) (lf 14765605018) (lf 140754468831420)) (node (lf 2886000675) (lf 11658900734477227884572) (lf 130307766132933) (lf 3277089)) (node (lf 31338833174565) (lf 1468220762757849154) (lf 1071986469458690250) (lf 3359079))) (node (node (node (lf 10403111059) (lf 139650057355316) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 131955422773452) (lf 1657386792661942320)) (node (node (lf 10671579283) (lf 138555109113976) (lf 10671579283) (lf 10671579283)) (lf 31339638497305) (lf 139103053717661) (lf 140754603065534)) (node (lf 55528088969251) (lf 69823216705567) (lf 128108608643239) (lf 3260715)) (node (lf 8560118009301034107016) (lf 15637995657) (lf 68727060930605) (lf 3482023))) (node (node (node (lf 117110136283283) (lf 126456320278586) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 120960574849172) (lf 811091)) (node (lf 12684861589) (lf 1116994424628740248) (lf 761937) (lf 3227907)) (node (lf 125906229469349) (lf 1144019320927797406) (lf 132506789404841) (lf 3440955)) (node (lf 1053937981860438178) (lf 15772262603) (lf 139104396091597) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (lf 8707709976289488486564) (lf 14832738501) (lf 69826438324303)) (node (node (lf 118209782161559) (lf 136353669906516) (lf 118209782161559) (lf 118209782161559)) (lf 828761849185206420) (lf 712729) (lf 2072701)) (node (lf 14966579351) (lf 855787295844221082) (lf 15772442787) (lf 3244303)) (node (lf 127005875314855) (lf 15369543875) (lf 109412288176133265261609002) (lf 3277139))) (node (node (node (lf 1695903) (lf 139649252048936) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 13893198023) (lf 140203773485263)) (node (node (lf 720660063086346376) (lf 128658296356966) (lf 720660063086346376) (lf 720660063086346376)) (lf 855785096552530086) (lf 8389369941) (lf 2089087)) (node (lf 11208532131) (lf 139100906021037) (lf 1062977070778040484) (lf 3211559)) (node (lf 10920724719606218129416) (lf 14430101703) (lf 1071985919098699946) (lf 3539303))) (node (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (lf 131953275011240) (lf 5839151171) (lf 141303419363537)) (node (lf 1286173) (lf 101717107974313) (lf 8523604047) (lf 141304359002361)) (node (lf 55528894308389) (lf 11732696719070832476190) (lf 131407143297191) (lf 3309873)) (node (lf 10994736881380318609451) (lf 127557309087940) (lf 132507057873125) (lf 3473779))) (node (node (node (lf 117110136348821) (lf 138550948364346) (lf 117110136348821) (lf 117110136348821)) (lf 12550824099) (lf 1761367) (lf 1859763)) (node (lf 1302559) (lf 34638710399019) (lf 7181475939) (lf 3416479)) (node (lf 1026919682362613922) (lf 5570601027) (lf 136905372803301) (lf 3277119)) (node (lf 4094009387) (lf 1053955576194228418) (lf 9298240007368016167116) (lf 3359103)))) (node (node (node (node (lf 17716936713) (lf 98967321215016) (lf 17716936713) (lf 17716936713)) (lf 4228259887) (lf 1695823) (lf 132507192090855)) (node (node (lf 118209782210711) (lf 126458199326806) (lf 118209782210711) (lf 118209782210711)) (lf 34638441930791) (lf 991257) (lf 1711436586065690684)) (node (lf 10805821596) (lf 1548349) (lf 59930162274341) (lf 3178773)) (node (lf 127005875364007) (lf 14295867589) (lf 131407546245323) (lf 3195235))) (node (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 16040714439) (lf 9372026984762366017742)) (node (node (lf 828750302635262088) (lf 139653412798566) (lf 828750302635262088) (lf 828750302635262088)) (lf 855784546461073558) (lf 68725718556749) (lf 1720444884831944766)) (node (lf 11476983971) (lf 851282596235411612) (lf 1892455) (lf 3375401)) (node (lf 128105521160357) (lf 127007486173379) (lf 68726792478821) (lf 3457387))) (node (node (node (lf 46732801155093) (lf 131953610063926) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 6241820755) (lf 141303419314353)) (node (lf 6241361941) (lf 136901614297257) (lf 14967038111) (lf 141304291885304)) (node (lf 95119098552483) (lf 140200551866543) (lf 1071984270166769830) (lf 3473717)) (node (lf 102815948431523) (lf 127557309071496) (lf 139104127639781) (lf 3424633))) (node (node (node (lf 954862087519248530) (lf 1867876) (lf 954862087519248530) (lf 954862087519248530)) (lf 33538661834789) (lf 52232641470535) (lf 141303956185273)) (node (lf 6375596059) (lf 94905178124558541550665754) (lf 6913024067) (lf 3383707)) (node (lf 56627600613411) (lf 13624713411) (lf 136904835899561) (lf 3178821)) (node (lf 4094009381) (lf 7315497035) (lf 9298226494919463764140) (lf 3473791)))) (node (node (node (node (lf 147339658756124) (lf 116559507521576) (lf 147339658756124) (lf 147339658756124)) (lf 7449468971) (lf 6375989323) (lf 140203907735783)) (node (node (lf 963870386419859607) (lf 138552827412566) (lf 963870386419859607) (lf 963870386419859607)) (lf 11437233557518980268054) (lf 14966939803) (lf 141304224653533)) (node (lf 2617548835) (lf 68723570860077) (lf 1603340847750348836) (lf 3162395)) (node (lf 1035927981531660455) (lf 1026937276964839618) (lf 131407411962059) (lf 3391845))) (node (node (node (lf 5570256915) (lf 128654940913716) (lf 5570256915) (lf 5570256915)) (lf 1369121227842879528) (lf 7583965263) (lf 9372026984762097385646)) (node (node (lf 102814874558611) (lf 139653681234026) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136309) (lf 14832803997) (lf 141304358887615)) (node (lf 15235113123) (lf 1135011022027194524) (lf 1612345298024710182) (lf 3522857)) (node (lf 8560118009301034123428) (lf 14027382981) (lf 68726792478765) (lf 3375473))) (node (node (node (lf 99516071190675) (lf 1523770) (lf 99516071190675) (lf 99516071190675)) (lf 3959840787) (lf 6241820741) (lf 9445818464107209818288)) (node (lf 14832345243) (lf 136901614280857) (lf 140202699579551) (lf 3162371)) (node (lf 125905692565667) (lf 860289795624386718) (lf 15638257893) (lf 3424567)) (node (lf 129204361715875) (lf 113813212455107) (lf 139104127639725) (lf 3219847))) (node (node (node (lf 47832446984211) (lf 2031736) (lf 47832446984211) (lf 47832446984211)) (lf 11363464594523139899412) (lf 14899929286) (lf 16712007864)) (node (lf 10805829787) (lf 105016045559963) (lf 15504023779) (lf 3178765)) (node (lf 56628540203047) (lf 15235375299) (lf 16175145129) (lf 3211591)) (node (lf 12684992683) (lf 7315628109) (lf 69826572574827) (lf 100065759117336))))) (node (node (node (node (node (lf 548899) (lf 125354526933016) (lf 548899) (lf 548899)) (lf 12684992677) (lf 14027432133) (lf 69826572574767)) (node (node (lf 118207768879251) (lf 126458065109076) (lf 118207768879251) (lf 118207768879251)) (lf 101716973625493) (lf 712789) (lf 8523833451)) (node (lf 12819095707) (lf 105015911211163) (lf 15504007363) (lf 3326221)) (node (lf 127004935774371) (lf 1459212463857246274) (lf 59930565173291) (lf 3244363))) (node (node (node (lf 385055) (lf 131952670539816) (lf 385055) (lf 385055)) (lf 11879702695) (lf 14027448519) (lf 140203773485287)) (node (node (lf 101715094462613) (lf 136354743648356) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091751) (lf 14899822746) (lf 140754468700348)) (node (lf 6644097059) (lf 103916399665325) (lf 130307766132901) (lf 3359011)) (node (lf 31339370061863) (lf 13893165251) (lf 1071986469458690218) (lf 3408231))) (node (node (node (lf 12013723795) (lf 102266795671606) (lf 12013723795) (lf 12013723795)) (lf 132503030833321) (lf 5839167571) (lf 141303419363565)) (node (node (lf 12550660251) (lf 139654620758136) (lf 12550660251) (lf 12550660251)) (lf 66524279119913) (lf 1135028616360984732) (lf 140754602934462)) (node (lf 55528894275619) (lf 69823216672815) (lf 131407277777095) (lf 3309867)) (node (lf 1400875) (lf 15638077637) (lf 68726792429645) (lf 3359091))) (node (node (node (lf 99516339658901) (lf 128655343566906) (lf 99516339658901) (lf 99516339658901)) (lf 12550856883) (lf 14765695124) (lf 811059)) (node (lf 14832345237) (lf 1116994424628641944) (lf 1585318752055590944) (lf 3260675)) (node (lf 125906229502117) (lf 1597507) (lf 16712016103) (lf 3522875)) (node (lf 1053944579064422562) (lf 13893198019) (lf 139104396091565) (lf 3473789)))) (node (node (node (node (lf 1597603) (lf 136349643374616) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 15906480325) (lf 69826438324271)) (node (node (lf 100615985488019) (lf 138552693194836) (lf 100615985488019) (lf 100615985488019)) (lf 846776247694688404) (lf 991317) (lf 68727732019261)) (node (lf 14966841503) (lf 855787295844155546) (lf 8634112179769926238370) (lf 3260687)) (node (lf 100617059360931) (lf 117111747289283) (lf 109412288167125515646877738) (lf 3318163))) (node (node (node (lf 1695919) (lf 100067638165556) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 14966972619) (lf 140203773485231)) (node (node (lf 828750302635278484) (lf 131956831289446) (lf 828750302635278484) (lf 828750302635278484)) (lf 855785096552530070) (lf 6241820701) (lf 69826438225983)) (node (lf 11476967587) (lf 139100906021021) (lf 1044961022799544484) (lf 3227943)) (node (lf 101716168335525) (lf 15503843527) (lf 1941613) (lf 3359083))) (node (node (node (lf 29138736029715) (lf 125356540198966) (lf 29138736029715) (lf 29138736029715)) (lf 1466419) (lf 5839151123) (lf 141303419363505)) (node (lf 1946378261) (lf 101717107974297) (lf 8523603999) (lf 141304359002353)) (node (lf 55528894341157) (lf 105015911309487) (lf 1071984270166999238) (lf 3375413)) (node (lf 96218878664867) (lf 114362498449544) (lf 139104396091627) (lf 3252619))) (node (node (node (lf 810733705035423890) (lf 139650460008506) (lf 810733705035423890) (lf 810733705035423890)) (lf 12550824083) (lf 5839151175) (lf 1851570)) (node (lf 2214846491) (lf 33539064487979) (lf 6778806339) (lf 3449251)) (node (lf 1026919682631049378) (lf 5033746499) (lf 16175145189) (lf 3309887)) (node (lf 7315234859) (lf 5436448843) (lf 9298240007368016167084) (lf 3383707)))) (node (node (node (node (lf 11342651529) (lf 100066832859176) (lf 11342651529) (lf 11342651529)) (lf 7449485359) (lf 5436465227) (lf 140203907735787)) (node (node (lf 819742003801809042) (lf 128657222615126) (lf 819742003801809042) (lf 819742003801809042)) (lf 34638307680295) (lf 14967087307) (lf 1711436586065559612)) (node (lf 10805821592) (lf 33539064504365) (lf 1603340847750594628) (lf 3227925)) (node (lf 819750800968704162) (lf 15369609413) (lf 131407546245291) (lf 3309923))) (node (node (node (lf 5570207763) (lf 117659824472116) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715651750) (lf 16040845519) (lf 9372026984762366017710)) (node (node (lf 1269787) (lf 131957099724906) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 68725718556701) (lf 1720444884026638398)) (node (lf 12013854883) (lf 1135011022429913260) (lf 61029808365607) (lf 3408169)) (node (lf 128104984289417) (lf 127008023044291) (lf 59930565189709) (lf 3309933))) (node (node (node (lf 46732801187861) (lf 136351656640566) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 5704933397) (lf 9445818464107210014928)) (node (lf 6241624093) (lf 136901614297241) (lf 17114587343) (lf 141304291885296)) (node (lf 99517145063587) (lf 140200551866527) (lf 1071983720075411622) (lf 3522869)) (node (lf 129204227498147) (lf 1663051) (lf 130307900350669) (lf 3449251))) (node (node (node (lf 954862087519273109) (lf 1884262) (lf 954862087519273109) (lf 954862087519273109)) (lf 11363464596172608782372) (lf 47834326425623) (lf 17181909224)) (node (lf 4228112407) (lf 94905178115550791936065562) (lf 6913024035) (lf 3178761)) (node (lf 56628003282983) (lf 15235326147) (lf 15638241449) (lf 3195205)) (node (lf 7315234853) (lf 6241787981) (lf 9298240007367613317292) (lf 3506559)))) (node (node (node (node (lf 1417373) (lf 117659019165736) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 6375989319) (lf 132507192058063)) (node (node (lf 963870386419851410) (lf 139652339056726) (lf 963870386419851410) (lf 963870386419851410)) (lf 11437260579666835849238) (lf 14899970250) (lf 141304224653501)) (node (lf 2885984291) (lf 68723570860061) (lf 130307766132963) (lf 3195163)) (node (lf 1035927981531652258) (lf 1630279) (lf 131407411962027) (lf 3424613))) (node (node (node (lf 10134659219) (lf 131953475846196) (lf 10134659219) (lf 10134659219)) (lf 1369155862660497452) (lf 7583965261) (lf 1974385)) (node (node (lf 10537361555) (lf 136355548954736) (lf 10537361555) (lf 10537361555)) (lf 31339772715033) (lf 16980353229) (lf 141304358756543)) (node (lf 8338730055520019054755) (lf 1564735) (lf 1612349146650951718) (lf 3162411)) (node (lf 8560081976655523119240) (lf 15637995717) (lf 68727060930661) (lf 3408241))) (node (node (node (lf 117108257235091) (lf 116560715481146) (lf 117108257235091) (lf 117108257235091)) (lf 12282405043) (lf 6241820693) (lf 9445818464106941382832)) (node (lf 10805813397) (lf 136901614182553) (lf 1144036915261587614) (lf 3187075)) (node (lf 125906229436579) (lf 1144019321196298414) (lf 128108608659625) (lf 3522871)) (node (lf 129205167055019) (lf 13893214411) (lf 139104396091621) (lf 3375485))) (node (node (node (lf 47832447049751) (lf 2064508) (lf 47832447049751) (lf 47832447049751)) (lf 101716973740181) (lf 14899929238) (lf 140754200363192)) (node (lf 10805829783) (lf 103916399648923) (lf 15772459235) (lf 3195149)) (node (lf 10846928735012546469922) (lf 1017924579749298371) (lf 16712016041) (lf 3227975)) (node (lf 15906218155) (lf 14027432139) (lf 69826572574823) (lf 102264782405656))))) (node (node (node (node (node (lf 141841429446674) (lf 126454038577176) (lf 141841429446674) (lf 141841429446674)) (lf 15906218149) (lf 14832771277) (lf 69826438324327)) (node (node (lf 100615985504407) (lf 128657088397396) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163571364) (lf 8120885333) (lf 8523833403)) (node (lf 14966579355) (lf 102816351084699) (lf 15504007331) (lf 3162383)) (node (lf 100617059377319) (lf 13758931139) (lf 61030076801067) (lf 3342667))) (node (node (node (lf 148439304618014) (lf 136350717116456) (lf 148439304618014) (lf 148439304618014)) (lf 12819243183) (lf 14966989007) (lf 131407411994831)) (node (node (lf 101715094462601) (lf 138553766936676) (lf 101715094462601) (lf 101715094462601)) (lf 105015777091735) (lf 1810525) (lf 139104060407996)) (node (lf 6644129827) (lf 103916399665309) (lf 128108474179749) (lf 3227941)) (node (lf 10920724719606218145828) (lf 14430036163) (lf 1071986469458493610) (lf 3424615))) (node (node (node (lf 12013756563) (lf 1490998) (lf 12013756563) (lf 12013756563)) (lf 97318457409704) (lf 5704933443) (lf 141303419363561)) (node (node (lf 12550627475) (lf 139654889193596) (lf 12550627475) (lf 12550627475)) (lf 66524279119897) (lf 1826911) (lf 1153061708313116862)) (node (lf 29140078370853) (lf 69823216672799) (lf 131407277777063) (lf 3178801)) (node (lf 10994520702001000833058) (lf 14027366537) (lf 68726792429613) (lf 3391859))) (node (node (node (lf 117108525703317) (lf 131953878499386) (lf 117108525703317) (lf 117108525703317)) (lf 12282388643) (lf 14295793812) (lf 679987)) (node (lf 14832607389) (lf 1116994424494424216) (lf 1859683) (lf 3293443)) (node (lf 810742502202319010) (lf 4765294659) (lf 136904835915945) (lf 3178813)) (node (lf 1417261) (lf 15772278987) (lf 139104127590605) (lf 3506557)))) (node (node (node (node (lf 13020446866) (lf 138548666662936) (lf 13020446866) (lf 13020446866)) (lf 3288719403) (lf 15906611405) (lf 69826438291535)) (node (node (lf 118208171532435) (lf 139652204838996) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163456660) (lf 696345) (lf 68726792364093)) (node (lf 8191210140627843104918) (lf 846779546229620890) (lf 1876069) (lf 3293455)) (node (lf 127005338427555) (lf 125907840311491) (lf 109412288176132714901618730) (lf 3490145))) (node (node (node (lf 13825851550) (lf 102266661453876) (lf 13825851550) (lf 13825851550)) (lf 12819226791) (lf 16040714443) (lf 140203773452495)) (node (node (lf 828746454143238280) (lf 136354877866086) (lf 828746454143238280) (lf 828746454143238280)) (lf 828762948696850582) (lf 8389369933) (lf 1720444884832075870)) (node (lf 12013838499) (lf 139100905971885) (lf 1062975421309026468) (lf 3309863)) (node (lf 101716705222823) (lf 15503909063) (lf 62129722712165) (lf 3391851))) (node (node (node (lf 46732801122323) (lf 126456051843126) (lf 46732801122323) (lf 46732801122323)) (lf 3691421747) (lf 12470386349580669698066) (lf 141303419347177)) (node (lf 6241361947) (lf 136901614297269) (lf 14967038159) (lf 141304358969585)) (node (lf 10773132750418941878306) (lf 105015911309471) (lf 1071984270166999206) (lf 3391797)) (node (lf 102816082665643) (lf 127556637982856) (lf 132507057873101) (lf 3375481))) (node (node (node (lf 954848893111279762) (lf 1736788) (lf 954848893111279762) (lf 954848893111279762)) (lf 6863008549520194945170) (lf 6376054855) (lf 2039929)) (node (lf 2080595991) (lf 34638576115755) (lf 6778806307) (lf 3482023)) (node (lf 1026919682631073957) (lf 5570617411) (lf 132506789388457) (lf 3350935)) (node (lf 4094042157) (lf 5167996997) (lf 8855504637150434525356) (lf 3408255)))) (node (node (node (node (lf 11275534473) (lf 102265856147496) (lf 11275534473) (lf 11275534473)) (lf 3154468903) (lf 6376005711) (lf 132507192090831)) (node (node (lf 963857191877664914) (lf 131955757547606) (lf 963857191877664914) (lf 963857191877664914)) (lf 11437260579666835947558) (lf 14967087259) (lf 14020088513050138345532)) (node (lf 10805805208) (lf 33539064504349) (lf 1603340847750594596) (lf 3277077)) (node (lf 1035923583082487970) (lf 15369674949) (lf 130307900334283) (lf 3342691))) (node (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (lf 62125695688745) (lf 8781650092566125297862) (lf 8855513644349823500462)) (node (node (lf 1270031589472165906) (lf 136355146301546) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 31339772813353) (lf 14832804045) (lf 14093884496544365527102)) (node (lf 15235080355) (lf 1135011022429913244) (lf 1612349146651181126) (lf 3424553)) (node (lf 128105521160329) (lf 127008023109831) (lf 59930565189677) (lf 3342701))) (node (node (node (lf 10182981046451145187346) (lf 138550679928886) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959873587) (lf 51132995624981) (lf 9445818464107210014896)) (node (lf 10537361557) (lf 101716973658265) (lf 17114587295) (lf 141304291852528)) (node (lf 125905424130211) (lf 140200551833775) (lf 132506789404901) (lf 3359031)) (node (lf 129205167038635) (lf 58829040083011) (lf 130307900350637) (lf 3473785))) (node (node (node (lf 1237015) (lf 1917034) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 52232641372183) (lf 140754200363192)) (node (lf 6375596055) (lf 94905178124557991190806554) (lf 7181459523) (lf 3211529)) (node (lf 56628540153895) (lf 13624729795) (lf 16712081641) (lf 3227973)) (node (lf 11879686315) (lf 6241755205) (lf 1957999) (lf 92369177608216)))) (node (node (node (node (lf 1679517) (lf 125355600674856) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 7449731143) (lf 132507192058031)) (node (node (lf 1253401) (lf 126459138850916) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 14899970202) (lf 141304224522429)) (node (lf 3422855203) (lf 68723570810925) (lf 128108474425541) (lf 3244315)) (node (lf 1384489) (lf 56630687883331) (lf 131407411765419) (lf 3457381))) (node (node (node (lf 10403094675) (lf 136351522422836) (lf 10403094675) (lf 10403094675)) (lf 97318524526761) (lf 16174948559) (lf 1657386792662171728)) (node (node (lf 12550643867) (lf 138554572243056) (lf 12550643867) (lf 12550643867)) (lf 66524279136297) (lf 16980353181) (lf 140203773386943)) (node (lf 1351717) (lf 69823216705591) (lf 13208364209366475784230) (lf 3195179)) (node (lf 8560118005452542083208) (lf 13356277897) (lf 62129722662989) (lf 3441009))) (node (node (node (lf 99516339626131) (lf 117660227125306) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 121510330671253) (lf 1007715)) (node (lf 12684894365) (lf 833265998702641304) (lf 778333) (lf 3195139)) (node (lf 99517413531813) (lf 1144019321196298398) (lf 136905372803303) (lf 3359035)) (node (lf 129205167022243) (lf 13758980291) (lf 132507057823949) (lf 3391869))) (node (node (node (lf 10256777031044749778962) (lf 2080894) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 99517816152213) (lf 14430027926) (lf 8523849851)) (node (lf 12819112095) (lf 103916399583387) (lf 15369789635) (lf 3244301)) (node (lf 10847144912193109418018) (lf 1613893) (lf 9150666052579048063144) (lf 3342663)) (node (lf 11879686309) (lf 13758980293) (lf 62129856897103) (lf 1245208))))))
set_option maxRecDepth 524288 in
private def p2441140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aa60718464954f1b643604aa584a209d2551c6cf0ce92a8634085b30d212a7e33f869094fb19fc53e479d8faa1e724a4c14b12912a762d084a4953704c42864a998cfe16f44de8a630d212a5e278860714711d763b8875c952b002c0218a1695271a143584a918b420c42547c04701912a3612e866c951709943364a898bee169253ec7e114f92a1e366861b0d812a16137866c950726f451986b2950328cc3574a7f84be275253ec7df0d211f063e187c094f7098c3364a7989f6058c2ae852c8f2316bc50d407d853201f414b470b8e16009a3c7c7910f1d29de34085b10d2129d600580c7142d29ce233837f0a2929c609c866c94df12e44654a6d8f5a162a535c3e911fa0c1c2524a698b7a1452533c65f0a75299634183190d291b7633885bd0db928262748a0894c7251c3ee47bb8fda1eea530c63b0b45297e4ee869494bb1a4452dc9dd0d5d2966369865a94af1b743384a558d2a266e4cd87e294a719ec33c85770da929462fc84f10a6d292e0258a4a949f018c1464a4d85c201a41724a4b86fe119a524ca2f0cd9291e0a5892e948b052c28c459d8b3a0c42521c6d1134528963428a24948316b428a4a3f8746254e4a98026947b0ebc2b283d09477014c13c4a3982ee14e251bc1770cd214e44bbc9770f8d28d63f8875b8faa1d6a519c7f10f4f1f543d34a31811602c2517c00900161432516c25d145713ec3364a29873a0f32513c1310cd928962fd86ae94470c4c3534a218f52145a50fc1910aa928760c88550943713ac28b4a1987d6127250bc3eb0949285636686a0942714343364a118c0e14da507c1a10c812386470879c941b181c29c4a0b8b5a1a9a504c1770a75281e34085b30d25255e14b89570eb528162758a038b5e1452482c0070e561b7e3ed86de91c7241401347d380a209da37dc6fb00351b7647187d28db71b7436d4a0180a609da4ffc51511c61e7219bc37307fe0e6a19ac337003a0cd24fec6a50d46130c4d249fb808a02524fcc61f13ef063c2a7474f876e1d3a4fac00d076a27ce2a689f18aa2187c0ca49ef88160e6a4f6c4fb0a59243625f890c93d70eb42a649e98ac2153a4f3c7d70ce1279603480ac8e9f18742a646eb8e9e1bac4f1c7d10ce11fae0b885548de71e642fe86f30fd61ada4f0c9dd0d21277e15a867a93bb25943ee49db85b619e24ecc9470f31275e2bc86d48ed71c343dc876a93ab13f4336456f82c615bc27e85cb0a551c4622f828c8dd3009c374871093a70c6417949d1818e12924e7c2cf0cf5273619486a69397031c188473b8bbe008a378c6f10e75272630786ae8e6f1f5439b49c792ca1e624e2c2d3138715f433d49c1872e14a24d2c5e3134926fe4708750937b17f44ddc4e90a6d26e6274853a936f13a42fe8538936b132435949b38c5e1b024d8c3af0a9926be117802e935b157c33a49ab873a14da3b3c2cf0cf10c8e3b3832292db25b433849a98fc21d3a4d3c99d0d5d1e6e3f0879a934b1794011495792ae1ac24d1c5770ce914fe303853e93430e4c23046ed8dda1f4a4cfc36304560c3a38dc7d90e3526763f586f30f9e19c24cdc6ed0fa619c24ccc57d12d5265e35984210d61265612f830a8e3b1f6c38e49938b7a24ba4c8c3e90945263e4b386b2931b1bcc3f586b293170ca418549898fae05ec29c49878732008a39cc25d059e0ab2377c6ef0e712616334874d0fda1f124c1c4cf13030f9c252497f8bd2008a4bec6f30fd61aba4bdc7d112f31f843ef49778dd61e924bac4d3090525ce2fb854e92e30fa4252496f84f21d56378875492db1f443f0874f04f125ae16c867a92d31e7c3a949678f9e25963f687ea92c7251c3e749618fa61f543df495f89a2120a4aec4e90a311cb63e6872c92b70bc43afc6f30ebd1b8601386e10e1125662ac86748dc31b8438e80b692af1f543f84955875e15424a9c70b0efb1f343be495184ba0b3c157494f875e11fa4a6c7210e871ee43a1494b84a20c6413a4949849e0adc0bb82790a761d344a3c7ed0f4525162058022925f13a428b4781880224ba3b9c7810fb21dca4a1c52d0a5610342f08022928310cc49c493f83be16aa49ec4eb0b5e162a49dc4eb0b6616223d6c7dd0fda1eb249cc233005d24de36786c0926b13ac2c74933880607f401149318806128a399c7a30fda1cca497c4030d4124b617e849e9257073c18649298a0e19b2493c5010cd91ea63cd87e10fa101f603e807b02f105ee3e187a882f305e40bd88e791ce001a492c57d0ce9248e18284a49243120c465491f808a19b248ec35509b61b2248dc30b1233043424f4917818e127a3cfc6ef0f3d245603c8298922705dc14b491188f6232a487c5030cd9243625e802292170cb447949098b4a16ac10489078806008a482c7091207006c480c6e10df923fe2fc85388db71b6c00348fd8a120fa42d448fb800e006c36d87d90df523e614b88f78f9e1d5e3f6875691eb1b2c36048f38bb6176401148f187ce23be26a849c91db0cfc35848eb875e11ea1d2c3a511d30f941be48e7804e1b7c3ed870891cb1c2401348e38d22238637687e291bf0dd41b985a291bb018c23348db80d2119a46cc8d1108e234c15f81631031235e46588d5872e1182469c2b5050e234642382bb1061233e24488909197232c466c48d09122202465c88b090a2262464c0d70045) (ReplayFast.packedGroup 6 0x9dc5f5c04b08c92f8e43e8be310dd1b8610d86e0959b1a9456686a097d300cc5dc4be385d212e43528be30d412f9e2168aac959f12e435286a104122b3c5f280e300461e04251803f16c52f9625c846497c7082423280e306652f86309854c895b12b42548902978709445e1466384f2198c22c851897bf17f44764bdd8cea2e9c5edcbd9177e211a5ecc8730ab221d25ebc4c700ee11f25eacba310e92f4e045894e97a32e5c40a867112ce2d625e7c23d0355292e0a5879b135214645258278979b022c23e4bcb82ea05cc4734bc9973619c25e3c52d0a52081c0b34bc581160ab25e1c315028e09d25e0cbb50d5d2efe5ac833f056e05dc51a8b92977b15ac2954bbb8ae219d25dcc0b700ae1c5438f4bb7867e0a625dac875176717f443c4bb189f615642a64baf87220df25d6c3430682238a5d5c2c50ce12ea62af8676974f19e416a87fe974b0b5433c4ba38aca19d25d0c7190e152e7e5ac8b9d8f121fba3c2c6e30f092e6e40c82c510612e663388b97972e0afc162882c972f204c15d8814972b1a1c5b54b9384ae0a5a5c8c1d10b4d2e3e213843107a12e36007837908fd1cee0ef873a9717122440e4b89887a10ec4714b87970e205416487fa970f0b0415f87f6970b21442d9884c970708b4118813c9703063c2aa4b7f914a281c45b4b7d83be2c542d24b7b962a168a5bcc02d085a2dde2d5878d03c12dd62b0854c96e71a0c340886496e3042c04d4b6f88620ee2506c4f114192dae5b5885a96db0cfc4234b6b96b2211a5b0cb6116d322ec2d988a896cf22ec46088b316cb17e42c44b63820e03225b0c8bb16b622a25afcaaf16bb16cc28a4b5b89d6145259fcb3f116a16cc4514b59867e1aca504c8a9105622cc504885896af10d431d8b55805213725a9c50b16a309843364b4f8c8e193c2d14b4d8d0619fc4364b4b8a1219b25a4c10b012d2d1e1c483cc8fb727d43ed4b45821602725a1c5050a992d06130866d02620a1a59fc5b10b7a228259ec0c909452cee4138869107e1f544524b398926201259bc84d0f8e20b259ac5091667142c0074b3188ce039423047c5896e1f12597c09105592cb60fb85a493eb122424988028fdb0dcc1c687c88f73002413187b88fc31a0c53286910b7a20da3edc899091620323ecc835091220fa3eac3190d0616f43e389bf0d251f3627487cb82ee11d63c4853b08ea0a6a3e4c5a30f1a17d23c5c12d0f151f1e0a5894a8f8b125425d878d00451ee6031879785160a2410281688f2b159433d479387d20df23c6c5a303fa16aa3c5c1f902cd05260a4892e8edf14144fa401b8ede006a398c76f0e61009e3c68026800f1e3400347018f721c02373c7b90dcd1b963dc86e48e0b1f3438246e38f9a1b8a393c7cd0e4d1c663e687188e2b1f3438a46f98f9a1be227cc7db09f11e0e3ed87828e7f1f6c39f47698fb21da239ec7d90e7919a63ea86688f131f843e347618fc21d823b8c7ed0f1104a63f681288ecb1dc43b246698f9219a23c4c7c50cd11c963e5866889f31e4c27c470f8f2e13e2386c79509f1113e3c5844e8e0b1e2422741298e4a04a2013c70f004d1c06386802680371c1400d46ff8dfe006a373c7010035001e37380068dcb1b9400346e38dc6001a49fc50b127d0d2e2fe834a93b313a44ec4a49808e292246bc66f11ad2b062748ac08a7f13c429f4adf85ba2b7a569c26715a52bce16e8af29317097c4c549f98a0e27e2476c68711d92cae33f86b092771a0449d4b298ae219ea57bc1f915ed2ab61ff8aac964f099456c4b2581ce1314591c02106752c861f3849c963f133c24e4b1d87ce168a58dc3e70a06189c2d14b0d87ce10da48ac3ab08f51f0e15c89148f671f0c3d947af802a02ca3a8c59909451c263ea87508dfb1f843d7460b8cfe2c3c30580270e121f6c37e8b0d0b7616e400d4b19872a14c23efc7df0fa12c5e083830a962b173c2e88022962723cc35147078e0e009a588c1fd03c52c3e25883210d292c36349869106420c7c257801a9617088410f829696131334359405180a20c8413b470380361e343814b078d022c162d8869296072894580c9dd14ed2bfe2b9867a95fb139c3364afb8cfe1a4a36fc6df000d240611d801b12021d2257cc01b070a1bfc3bbc7cd0eed1dd63ed877495ef04b40b64af5826a04cc1844af3802a02c2578c3130fbf1f843ef869295df07e4184476b8c4a1b222ffc5690cf50d2e2ff8601004e1dac1a54aed8c0e1aba575c1df06112ba61d3847e95cf097c1844ae58d5e2b8e263847a95c30e9c23d47bb89a21b223d1c7bb0f452b7e2be867c95bb124c40049098c821a4c4bc87bc8e770c4418480d9121117b62f0873a8bd717ac01085ec95b7145c28d84ed07092b660c582aa95af095c19f82f295ab23b44234ad383220aca568c01f003a17ba567c4b90d4a2b3624f849d041203643c08022959704241afc10d08f90d761af802906b928762838a1c9593130c2608022958f007c0108332958b0f0c23f4ac3821a0d82560c67112c614ea55fc28b050e038c0374abd8d9e268a3e3c7c70cd12aee36789ac9573188c1a986c2956f042423e4ab58ad614c2559c251049e21124b4c14b12d2291a558c00d15092abe27484eb115525de33489770a6d1c1e3ec870692d325a413a4aad86e60faa4ecc53713b21452555c0e31349)) (q (ReplayFast.packedGroup 6 0x9ea0a3c14704f5049626384c9179a2262050c12506820d0c1288319043e1c245528bc304ee05040258ba700a20284026886f08ca129c53287e50fba1f9c3d9875f0f1e07c42728b8907ad087e3b187e30fe2087c53287530e9a137c37786af0006180c1ebc9a310f107c61a0834304a20c6426586ad0e162394371890317fa0f5c2dc84f70b1105fe2c281c880070d041a1870111ca1c8453284af06321a4c587834106860944481860b028e07b42e381f105ea02dc01d800100061dc40bf84f8843f1f8c10f41258632094409287e30e1209dc02587c70dda19c433e46f7872e14c233ec88b114a14d61cb8466824b094418c8a65094e049438486ed04ee012c338844f88ca222a092c1250fe20c645328b0f06820d0c174809f095e129c349849309be1f6c44586af11aa17dc4528b3b16fe171c45e890311ca27244578503183d087e3f8876314ca12bc58783410686094418c8aa51786161c0a089030e060bd447287450996072430586ae824b04942358a65095e129c18c8693161e0d0417488cb091223544528b3b02961f1c2e3875312061bbc37b8749174104963f8876314ca12bc18c8693161e0d041a18251089e137c357860b024a0bd40f689030e0623943a287b50c0607242e48127130a1f1a092c6af06820cfc1a182510632161c3a9874d0dde1dc433e81470b8e07c409280b70002000c29a89c90e1e1cc410f4535804e1c340bfc535034d049638f87210e5a1c044e481a7024a05fa33ec9030e061b9c395874911ca1ed439089c90c0602dc11e85c90002052c10f458784a22f0c13b86e700661c8405b444f8fe21d8c53284af06321a4c58783410686094426f86af0c16161c17a81ed0e061b9c3a281c9000b0004002844e8b0f0d0419f8343007602dc38f87210e5a1c1438086e7000a27240a38bc303e205fc3a986ef034d115643f80ed05d22d346048454803309443f187dd0e1219a43af82f305e2049c2c381c90032051c05b804f04f512a65e181ed12b61d3222ac251063212ac53287e30fba1c243af896505e60bc435886b3136a086c26384cd099612a42478455103a1c04390847b184e0ebc15a88210cfa17f42bb882488ab1f8c18c8455056e30944238743979a21c222ac21b0e1209445528bc304ee309c0a084550e4219a43a1871d8b0e072202ac05504f512a626584cd098e12a42558a650fc61c24228831911961234247880d11ca1c7461382b717a9309e1288c0104ee013c05b4c0981da177419f8c2718122052613cc2705862e9a613c4ab14ca1f8c3848251063209dc0298ba7974e2db2612cba70ff503b60768830984720f42fe883898431a9435185e91219307e2b089b081db03b443e46df888e112436f4c1d89fa14aa60cc13303c12f5e3ac87ef05322f5c3594be3890a226a076cbe3183203b260dc48f10213066343887e982f015402786fb0dfe1b6c37c81731817004c0d440ed81da21fa5eec44511392f3e5e7848317b7133c0174bcf876e00ba5d0c013179d087e0bf81a6842b085410f81a681db03b42ee407f85322c2c5d0807e97ab2f3442a45dd891a21ea254c48d104d03b640c80ed056e0b0c25440ed90322f7407682510bba131c3568bd518161d8c5ed86a506260bcc05a849e97b712fc6084bd585d217dc35186a1097e0ccc10081fb17aa17dc43c85fb0bfa21dc43a85030b492f562bb86568bbb20640768bdb18161fc460884bf17aa17744394bd58d4a0c4c40c85ad04a225a45ea4c13890a21c2608c9a511e6303a605c79d0e122a941898c0b0d492f6e17486a306262a943a6896518122daa076c0ed029630442638c1317b617a44868acc97b72b3425f89a517b5304e0a5813f0bee0ba435186a1097e0ccc10088730e32304c295887909f617f443a4c138ad6195a608c2e916d61c6433b82d517b3123c3ff45dd8ba617745d9c877144a21e238cc87317b215ac5d940ed8e320d0c26680ec97b723cc45185fb11411c665ed84c70996132438c4bdb829621cc5ed85d30bba303e43b85fb10f12f6e0a58873027e0944608884717b62efc29584fb10e92f7640c8bdd181e304a60ac4eb1129303e3f8879d0e122a941898c0e97bb2f74609cad51813123c5d34bdd90322f7426484cb099a131c38cc7f10e1230043f787610f3a051c0a082510e320d0438588e5159a302c351831304ee013c5fe8c090dc51c663f8879d0e32302c56647198fe21c2460087ef0ec21d6c12886a3062609dc179804f00a602dc38f871900fe0a64254cba7108d03b60a0814b0fe21c245e18c0104a21fd43c787ef0ec21e744398c131816174c2ee86a510ee21e41898c0904ee0bcc02780ed0dc61bfc254843d09c9304e3f787610fe21d6c12886a318220c4c42382f301de0a62608c7f10e121a8c189827700a62e9a5eec8190d5e1fc4384825118220c4c55282770296014c5ee4c1190321abc3f8879d181f1a9460586a2981b190431f82371711302e2d684bf121a23cc2f4887710e613ac0a585169813111c27b8668980f23cc602c50b03aa1692601c0790fed3006128831700aa09da5ffc277019a0bca2c7c493101d0fce2c583f30b1d2ff638e873f03920bd45fdc033016d2fe627e85d70a5d2fde27d85570a5516fe2df843d0c7d044608884e497eb0b1443d4bf38ba62ab25f8c14b0a352fbe3f8870917db) (ReplayFast.packedGroup 6 0x30040888603095b1ffc16a867b0ae215944398875029613a42df89bd04f214641b38c168223239438084ad0e4604420c8c8790322131c26486870ffe21c45e6897715a90646343825103221aca511c26904ce003a505c48f10dd25de2fe873190e223ac43a41918d0e2db44378191098e132c26486ad0e6221c423e847b01220e741d383af001e21d408c82670dbe19b4273897683231abc51285f70bfa21dc43a85030aca153c2a6819107521f4e1eb800e862f17dc2fd854f0a0621da18ac4e713550a8628186730a9e0a843364147828e21f20d0c29910ad051e0a381250d0e094405086d109720c5c35887f10fe61e74384875b0f8221e43e987ff08ca11840258315108e0adc14b827904ee06841898a0b0c810c561bf82d50cf62e2418a827b06261a9c2d6852317e221ca3e9c25105d20b0c04f84b908ca11845d0804b179e09e413b84a302960c4c216887317e61a9a18bc4b901420494368868704a20ba42fb87d3062e2e9c3f887090ffe211c15b84650096019c13b8c1114452e9e25c86b3098e127424f846508c20ffc1b98bcf00ce017446480c90056003c6038aac862f21e418b85fd05aa1d0a3fbcb6309451f4e05081250da2027c43c83170bfa0b7c3a1c79510e90c5e3fb8878828f049405087430fe21fcc38487c10fa621f416182b506860cf412882e90da212e45b687ff10f211940258ba7028e0c5413d8313062e1a9c2d68c0c862b0ad40a58b2910e5051e1288315028d2e9e2fb85fb174d1f4e05081250e861fcc3e087f10e1221f41a182510da212e45b688790fa61ffc16a846508c219ec0258b8984ee09e4189814b0d4e148c43947d389722f0c128809f0fa61fdc60685ad0d4e0c4c5f647f7897217ec3fb4743867a1a1c1748bab1712131c26486ad0d0e1ffc3a18ad497132e2443e86af0bee1b445b5887905aa28945d3c5fd10ee2e9c43a4bab8d0e0ba404f8b89098e30b443e4b89971212e443e4b898d5e21f45b586d110f228943fbc5fd10ee21d4281866d04d2099c00783e91852128a375cb890939049605081250d161b4a2eec5cb0a51049637581250fee177444547f78fe21bb45d588f887af09a433641258dd61fc4384868704a20ba43fb84c707ae209c4618bb7024a0b0c5d043d78dd61fc43768bef0dd61fc43fb84c70e1209441748bd107ae2e825f7cbab10512f4661986ea8fef1bac3f886ed0fee20a45d588c28fef1bac43d868705d2124c61987f7091220745e884b908ca01740338461179a133c045847f06e22fba619c7f10dda2eaa618c267185f142c3364c2d897230ae24f8c29979e1192613c267124d1bae375887a974f140c25c87b5184e19b41348267174e003a613c503097219b424e826904ce30961f4800e8dd7028437586d29813122444d4bff820e01225fecbcf09451bae3758818974f2de41f484dd1713041c25147e7821611fa088cb8902211bae3f38ba70dd6124c3ff868716b2211c17484b90912118423288710712019c02e84cf17df003c5b18267094619b42858aac97d7064c2aa46eb8dd61f9a5eac18d05552f3e06b803f00d91bae162825105d21baa5d3cba710f504962648899098e049415b8ba113522f5a5dbc4c70972127c2648899067e049442a809f08fa2edc2324ba789262e9a5dbc09101ae01b25d3c4c9098e1f9c5d38829101e226c1628bcd11d6215c458833f11ef05dc33888f717252e9e263825105d22e9c1eb86eb8dd62e825d3c2c50ce2131c12882e90fa226a45d0c4b908c2119424f849d0096035c01f80c906e60ffc13b802b06260fac5bfc8f30d4d2cee42387430ffd268e2ad89b0930b174c353495b891a21223e9c251062e1f4a47cc48d10351f9e2ee886e8f6b022c15682b115a609a40c9800f179e0ed44ba474986361a4c0f682f08e630d0c1a088e48e57122c41a470f8b8e0522386c257176d1c1624987f88143028441846e1979a2e6233ec17711f219c2306c489113916e64bc8a648b0f1acc3f7897909f1137e07080b28143028443f44a984ee012c5328455894e1192076c6eb04ed028622a80ed05d22d3405084a909be0ad45cd8679104d0f5e5cb82c707ae1fda26fc251063213dc26f86b30fe21fbc38489790ec22a9413b8a6505e60bc40f4811d006612bc37f87030dce1c9c3a2872102a202dc50380250391137e27b82510632133426584df0fc61f74384875f12ca09dc17982f10d6200cc37044a984a20c641748b4d10de12a415a82b7058a0b0c2c386b30fe21fbc384876105e60bc44bc825106320ba45a68a65161e1a4c25384af03da19e437f871511aa22940a5827b0066015a2c3c679024b2154092880c895321bc128831909ee12a427cc2510632299425384df17de1aca27bc251063213da254c7e30fba1c243af896504ee0bcc3598033099a02dc38f87150952015a26fc4df14c913de58787e30fba1c243af8bfe89cb12a4028cb0f137e0142254c4cb099a094418c84a90fc61f74384875f12ca09dc17982f10d62013437044a989961334128831914ca1a4c25784a912061c0c47287b509ca1ac43f887ef0e121d842c382f289cb094418c860d0436181417885c90ec61c243e344a984a212a2050c0a110310f5e26384c9179a2072050c45505d203b45a680a1056a19e407682e9169a11545fa80a0843f13f429741f197d6))) (q (q (ReplayFast.packedGroup 6 0x1462648c563191f06242a7476986320c7c1a487690df5323627f8501001d322e475894f021602523dbc26104c6003a2e4c01b0f6e1722644c6710f5228123f5c33f11da0a5c2fb87ea9823304424f4c8781c601b2642c5f91075320e6408297053205dc03c88069903224c1fc885e98ff039c06d830c86970adc1a54af992f21e243488b0f06d612bc2558af898fb100c1f54c7b81b2032263cc1f903c131de144828d05b205a263ac443079931ce2818554829324bc0a48c72842b05d410a853898e7050c47d4c7181260ab2256c4ad129531be2818629186d31b631286c298d7040c04b4c698c0e2a4a633c4f309ea1b8a632c49d18c710d42d14c618c5613543644c5f8d92191c3624c5d845e065a62dc231032d3166341869284b3096422487888e331a0438c4c578956299262ac1dd0621314e393815098a3107429b4c4f83ba16aa626c23306c5312e0ee8353062131260f1830e988f17ec5494c4589521a4a621c1950aa903de1a3829901ee1aca620c5c517e20fdc34844f9863e13e261fc36907b130f63ae829a9877135c24e498982ee0afc4c48670946f17e42788a3696131a1c1a18b088c07180c26586ae98730d1458586b0986f07742d24c358f060f62619c613183d28860a58a210ce130b60868107061913b627684ef0db5299e0bb8a66982f2dbc1e640fd816602bc07e81128ee31dc43ee4c11885a128a606c10506b5301e08081129437053450d4bf38bae17540114bef85b62fb6034828897d3007c00e85f291cf15dc1e943a1873e0e844734be1865e0cc401149458d461a84197833112892f56195832d1592008c20686a097a32b3c25c86a50d420cac1968bc3881a008a5dfc0bf09452ede1b883b897571f8c3ce8514974f12144474ba1861607ec188434b849e13a452381770f32251c3ab853905360a5c07a834a92c318fc4b08670842f085c09181c697132654187822b16212dde0b1852a9677139c3dac7b50a292a663328274941f0b3c16687da936f0d44184490187de0e12392c7250a291dee1ac80968dd3140c5f044e1863e171c349445b89de094c3c4443d8cfe16f427485fd087a1abc22d853715321e9c3df846f89c218fa22dc5fd0cfe10f435784e90b7a107437487bf0f7a1e744bc85150d220d9c22d877b08de0e8a22dc3f70eea116c1c247a3859e0aaa374c67f0bfa10f4357841d0d621e8c07c84e90b7a18fc374877f120214543cf87e509c21a42480c41d06ce13241d1443d8bfa13a433f85bd0fe21fbc3f9879d0f4e25e43e0892f0a2a26dc21e86910d2619040f983f7042203544804a01920625fa3d1c5fd0b7a087410989b70f4619024dfc1030129268e28289878a0e003a4bfc41d01f223924bec46508ce039c4c34977802a0f3a47fc4f111fd1fd63358b768fd3184c2a747b586fe11823c8c03d00d907a608e81e90391048609081508ecb1d943f4478f82961e423a9c6af144a17f4455474d940a1d0e4e38a248e4b1e7c39247378c0a1ac2391c5e712fd1c6627887888e0313ec4d146df8abe19ea321c4b1063a1a52305c26717a9161e18d84f98b861a4a21ec9b70b7a283c49743f982ee2e4a10dc4f502e614e20bfc831000621fa0a3c4b908c1049e246888e824b10f41fc863e822302d417a40f389d222ca050c4b911a9015603384648033049c0bf40039032044418c81250d0e09440508003028e21bc2558a650fba1d7c4b282f30d66265c35880f304a21f743af82f104360bcc3f18709004e1c0447287450e42006422486df016e050402a44f78ae214aa256c9bf14c9051e18c868b04a21b544378b6d095629943f18709028e0b0c50044a9937e09da001c11106321a2c092868704a2028422886d50006131c26684c9095212b427284f709f21f8c3ee87090ebe09dc5f482f289cb0adc59d44ad8d0e094416184e489532db44388bcd08f611f43ff8c2b01220b0c25384bb14ca01b43f184670e120dc43e3894b001e21cc09f85010ad6250a001c3190d0e094400184a90d661fc43f7870912f2299425384f908ca0ad4025827b029619ec2b5887289532db40a3c7ff05aa01462bb867a80071a1c161858705860c643438251000601440a386ae80a31a1c12882c300a219ec18c82510abe1c6443a89690b8e183c2e28bac80070c6434382510ce6000c13b894b0f8e012c09f887308ca129c25d8a6512861f7427d84fd062f2594150c87515da21da001c6870e9a25f42fb8b6d06820d0c34387530e9a1d54377875f12ca1fa4305800310ee27241508874832308e42e18640828f1fc43f7870912f212a2088c819024a02840a3887d0da2282c0c888790fe21d6c128886f0ffe044426384c910e22f3423e8b6d108e01dc15b829882231fd43c787f30f821fc43d387090e6e1e743f7868704a2044418b82b5095a0ad432187950cf610ec43a857110e626dc2748a8302e61e2422284470dbe1dec1d144ad8bfa1d0a18bc7f10eb60c5c3f8870917861fcc3e087a70eb61cdc3ce868704a212b44238bbf053221d403b894f18250c5e3ff85fd10ea159418b867b02e20b545c9884682231ffc3438251067a0d0c1a08b6d05aa044439186430876239433d85710aca21cc43a89b709d205cc36f87888c8719ec2b885650c8621cc43a81a5136d1c8e3ff85fd10ea1ed4609411196da0d041a182511786) (ReplayFast.packedGroup 6 0x120a6fdc6290c4e00ba6fcc61d0c3e00ba32ac65d0caa080c1234df78e4e1bfa6fac3e91b2937ce36c86c49be300bc1ab8d2d0d9137be282800e9bdb01bc00e81689bd715a42a94de982ca32c42974de786a21b226f2c619048619626f1c135025e06f26f0c02d00460f9c6ef82490bd6082a6efc6530c9e082a5e1c46508c2038c5e14ddd893e127405f83e30045376e16a82d3002d0b063ff82c1108d376635186a109822f826ebc3571afd055e0ab852c9503181c5408a0c9bab055414345e38d4a1a842f18be085db1fc43f786fd0cd20bb42c541db83b600ba6e9c6310d8537463538dcf865a0cac0114dcd83a60c226e5c3051b19372615a828b172d371e30b8619005d371659a85a30b5208b46e1c617005d111e02e846482f3111c22481789b830eb42a94a3185a228c26dfc4bb096e008a6dec0e108c936ee1668db980d22fb2665c4eb199505b6102816c9b6f081c1464db589aa36ce26b802e9b632b242f84b7782c62ddc296840d196136be23c8b7097db2fb41458dad840a36ae07383389b530824103828e9b4f12ac5504da58aca0f2a6d1c42f1b4312944af849d1b3f036c6a64b17891a21523aac47d0de300f404a432386a60c2411686c8842b043458b40d1856e05dc274814b0a321e643d089470eae1bc43aa8ce70a760a5c14d8215034e09d413c841f01ea07bc06887070645367633585511686366e11881948d6b1ad45198ce69b3312dc2514d97917e19fc4604d8b9b16324a6cac5a90b4608b40f04d93891e1ff26c7c5a31b1e169a6c8c61516f6169c3618d8f8a16363611581e09b1712f425f8be11625324e64986a09b130e5c46a85290a5a2cc42078d87840e008a5ffc66b02162ffa6c2c5670a9d25562b489549b0702441594d8184d6003a6bfc6310d9135360818d4c9afb04fc1054d7b821a35d26bcc0bf061d35de303883a9aeb041424f4d7389e216226b8c6210d8135be120865a9adb023c0074d6b8212012214fc33f04ae0a7a569c0c315a6003a6b4c67f14b9359e314862d0c3220e4421843d1079296e3408a5b1541359637d873d038d2d762758b5c9ac720bc12b882c9ac310041f54d5f90ea21e4439886f10e213a425585bd1abb11146adc7710d2135664338861102e218c1a588449aaf21840a58816966f2cdc40a4d5582120d6a6a9c4a5093a036c0644d51803a13126a7c8670b7a21826a6c043019134be3628d2f0d81352e6a388849a9313a428a4d47891e201a642c83d190a20e26a2c1d90611350e6a084a5093a036c20384c49a83108c1fe84429a7f0cdc252849d01b6102c2624d3d811211f269dc187055534e6089811501ba00540574d3781c60cea69ac3570c5a1b0a699c2330c6d34c61e783d1080a0e6a697c109128134b6118802e9a57024c23e4b5f891e200a3f5c2570fd52cbe1388d288e93067c3a4400384e2000a1c7c509071d286e2c08b5e8b6f16dc50d463584d22cba319c633005a18d23b4c3210ed134a60cf817e8e931aac0bf43db8d061d22001c6ab00050e3e1ed838e94430b1451047ed86ea1fb25cac2e917292b563438ad4828713ac0a146438d06190a2c3c6830b0d139616184e496f310d45bc4a1189e22842684c6831a11324630f8c909703141c5c04b598d0e2d6256bc68715ad32de2858cb69a4f1894639490186d224024dbc265136d00660f68018975f13fc5d74c198452306263cc12d18f126fe02189be9a4b0f3c21283d293d727ac0174c6b808631aa691c05d009134865f1888c9a3f0cfc5c94d1d85b62ca268dc26b0cd9346602682789a2f1b2c33a4d1589922892689c26506a20aaa157c25d01160b341574cd1801201b255fc25d157e33440048cb89a231a0c18c8c449a1f15cc6834d0d80d20b5c1454d0b894e1182684c3190d25341e16e867a9a0b156c2a74d03826a0652680c1350cd930f661e87aa99ff04b40b449ab93560f3267ec069051933ee3cf89e699f30b5c03487ae869716f41a54cf78712118267ac24f053533ce3f1875b053513be25589fe823713bc08d8516920b24140be49e98c3627a2678c611165608746734cef8f3614523e1c24f0f8533b6005806c99d715e433d4ce989562a7a673c4e90a71339612e87a299c70b3c36f4ce18b9a1a8266fc0410cd9337612f866c8fdb0e443f64cdb896a1a5266cc2db0f29335e3028345165533563f886ae882f105c210863e99a70fa424e4cd1851600f455f4ccf86f20ee2666c0c7061d332e2d9851693ff16f44ff4cc986ea0e6a663c0c70945331615b896899872bd40ca4cc1816602c401e809c997f01a42324cbd87a22edc1e94c0b87720de4573c3770b450e3e2ea838f0b4610cc1be46f586522b9a0a1c5af0b1101ee3e787570cc20a6c03d8079052e03d432f87d702f61bbc29c8b0b07421c1c0a186f5181532ee422886d152e219265cc2af18ba0ab265bc1df0b5132c6145828701c632c265ac25f050e0c9e1928327004532ce130850105160a1c295852d01c61034658c209004532be1358cad84da003a655c3530c5a1b22654c1dd061208cc2d2421384261cda653c56712d5329634886950b820c7437d4ca385b20b6c00b4ca1817e03a264fc40f01ce008a64ec25f17d9326e1d7894f183e2d0c64cc085130d325e19586a2992b1a94350832d1349324e47983310d492a663ce87091532)) (q (ReplayFast.packedGroup 6 0xe4c2bd80231afa395a4c6c921131a263c463498d85823a5474687cf131a2d82757ce651271263e4c78e949273365c6bd8939005d3ab61538eab8daa19e2754c2bb19113a9e24988109d4b16c46844e9b967e3a6c4534939927239f62858e92927300a43fb80091cfa38823fbcd970fee24e428085271d1e3a8c01780c5021a128455681df0b4a156c2b6863a9d4709ac1178ea183b204f2747c3531cd30d5401749398fee365c006833d06fe0e6c19b8405196e0ef424e810d127200bc1a9834d170239a42be85771d1e3a7e2638e9d92422abc4a38e450d661fc43ce8515167e3a6e45c85af117d39a6086802f044e0d4c7478e689d2b0b043384e8f8d4e0bec2514e69996e131c19e8e611cd215ec2468e2c9cd324e47474e45903e227c450884d18d22cf65198a96928f20ac46388b31176230442c8b6102ee1e644a388fe9243391473447f7801a0024490851f07360cdc00f87f7093924866cb83bd1d2a149c2ad85750ae22cf45568e93005e0434749802f0212248274cc17f173221a2727cb4d0d0e21aa725c6b30d62392c2fe8e4e9d2708cc11585a4967b0cf459e849d098e043449c802f135e168c115813d049a098413384a301b21a9c74b8e931d321acc3f886ed1732209c3a488689d3320ac4628843058a20ac45988c50cfa216274bc4d111953a56006839b066e007c59e4e93969a39a673488c69d23131c28c879912ca1acc0934e619cc22312747ca590afd3a363cc879f12ca1f5c359867111893a2e3928e8984ae211a59ecb3d1d0f043408284a0967b002459e4e67800621ac40b88611cce2192742ce7f1d0705fc436886110c610f44334e8181ae032273fc17f10d538ce0bf886882ab055409e4d979c66365c0158009182239f606480d708c939ee4538e7b117d274e12889d29cf7281445c4d019a02155273cc0af01620374039453989e214e273bc8c3117e22e44148857116239d62fc8e7389e22622719ce330a4e140427b8e311cdd39c642f844510b939be4658e6d877a11ea719cd97005a00ac006800907360cdc00f80c91c660d82731c4ab110538ce26a84a09b2f09ac4938d970aee38ca72fcaaf1cb7146450d883b0296208a719cd970af638cc60882fb1cbe10b46cb8e5b099e398a735c8b7114a2d744614e698cfe1a1445c4e63996e0dfc7318e658a0e346a72fcd971c66304417d8e5b093a0f9c2b0857b1cc9395e5578de11cc22e6c72b88a71172397c4584e57955e19c43e887cf0f36259428c8e5d1cad399e2d98a209ccb0dfc48a8e638d4e0cf4232860d155e39847318b9b0fb2233c33887d10f3614640a588189cc701a43ed4e61916e229445788c318d2271c50d4e5f8a32271c6344b2b965639764508607113d396e60880bf0056135447783dd08560f242bd847b06a2008c0898465149a33045e78159196938ce6cb85771c7a38ca72cc1271189395e72286b09bc337844634e39848e29626f0c8c5105622a45b48a211085365e1358d971bc2304417d80bf060a15f41c98e390045375616c8dd49c73289c71c4e55914e22c441488571082034612780d08d6b05dc35a4e539c96394c46384c91135394e7268e4f087a394626488909c9f13244494e4d905622a4459884306962162725c8c10992225a6f0ce3d1bc1391e05988809c7f23044568a811169066e0cd813c9bc3365c6f0800d07360cdc20283bd0aca391c71f4e498d0a2a0268ac8bf118e226c45c88a70b5e14544e38d14955f2abc45084f1113d391e26784a305f61a9c440802d00560d8c36a8ba48ea71d4c5d3cba71139391633f86811175365e71e8d969c7f32dc31984369c7b140468d4d979bc2304418282fb1c7a10ac24d83dd017e008c23d842f07ce1a9c19e837f1c8a21ec43e8b3f1c7e230444b84c91b2d39162b485071c7204ac2aa4e39805a38e2721c8b5104a228c45e883d1c8313ac5104e3d9c66304417d86a7017e0c146f0802d06fe32dc24e84c7099e0e4c0118e2f067a131c59f8d971c7a21ec71fc60d119e10f443a4e3d967e131c19e85691c7204fc306867f0d661fc43ce851b1c77233c452460d8c1a231271cc2490415365e46088b51146365c27586b31c6f271c28a4e358dae1a82719c337093a38c626788ca9c5f22fc46388b90e9a229a716c883111e221c3a688889c57224444b8a0511293786135892709aa38b4715826b18220c1417d80bf093a19b41ee842f02621b042be8de091032204242848b100122065af88809c5b38b41ee8dd09c5b128417d86a69c571b6426a849d085e1b02714c4ab10dd389e12f8bce9c4b02fc071830e9c4716b43484b7b80460f8c5bd4d79864e35e2585c103008602724b1cce712a7258c338441f8ada2702197c1750c1214e207ac32f0bca1a8a03dc1770fae05ec673841f0f9e1d5c330807b05360a5c58583a301ea254a710cc11155a128a70fcc1109462ab42344e1d8f6e19b270dc66b0515386646d806908ca102c5648be102be0a3a6f5c3af1bd5326e2b08c9a9c2f02140244e1589f6156c6c44e13820e0994188821503f6078a6c1c269005e064c6c14e11863234243b282f29c1f0c645824e0d830e0aca705c3571c130d640174e0788ce2cc40364dc18c5e3702043c359010e0ac2702c3e90b45380e1da800e9c03253c04889a29bff089c32d4939886a043449c4dfd8122) (q (ReplayFast.packedGroup 6 0x3ac674d8b730d223ac43f14f2181560b7a78ec4e70aaa2aba78cc7d31e32002c1b98f0e9e331bcc78f87d31b7e12e422f84bb07920ef423d8f191e3a15dc2be85651e413c8e52480c89e430d6c08982491dd2288c336850d145e04dc09d8131012e082c4a883349e3b11ec78e48cf9d363a2c46785150f3e1f943488c089d773a6c75d4f1d9e3a0d6a78fc02b020a2ab42524f1d86b23c6e0898ee90fb53c663e986f3097212ec016802904662ab425280c90d8229242b285610db13a2e45288c313fe22f2379c7d308160cdc1de89ef1992002c6c786f31d16129278bc4dd005a0d82745ce8b021a0d841ae810d005a1374748c66d055211fa745c00d00161af426a8e0b0d46357e5f08a848de71f4c2058cc913de0f141de8337094e0cf41bf8b731abe3c5c08686f3005e38c426785770aca3ad474d8b2a8de7131c5b984a7067a2cfc2bb856510fe2abc74588bf14061bcc4584e8b9d362dcc7454b3f898e0cf459f88a71172231c4618e2f09d615842bd88b110522a0473581a31d212cfe113822f0466129c19e85551656296459f4f178fa63c5619b89ef00163c3e6c784a49d170cf4595caaf0d221f8c3ee879d12ca263428a8b2a9abf2dcc0058d8f094a043435e86bf09a213544d7802f1c1615541138aaf0cb63a6c6af886b114e223444d84451d153aee3cd89790d22280a6c7c0db020a03223fbc63b1e291f4e3e98ebb0a3e3a4c6c787f71e1e043477a838b001d3c562d2830113a93c0e193828c9d773aec6bd8d8f1e1e3c0c3fb83891dea003a789c4d5005d3c0e7878ebb1af6363c3e987f7005a0d4c1a68f03077a111c23286f108fe1372726ce4d11813c4648b800e9e1f1fdc3e98d8f1e1b245c669800e9d773aec6c74f0b886a00ba784c5770aca18ea783c5a7060a128a781c23311be003a6c7c7d31b1e147c74987f71e062de4782c10d005d3c0e3e98d8f0a3e3a4c6bacd751d0f2c840174d8f9d0e1fdc3e98d8f1af600bc7638c109e030e240074eff9d8e127a743c7f70fa6363c6bd802d046628dc46f83e3001e0ef42328e81007a127c23f8e8709b93b4e45288c51c6f230c71b88ae9d0f018c223822704561af43508ed302d615f43ed4d8f866e3a1c51b802f093a2de421a8cc90042363a51bc2331722363a3e9ca370fa6147c75f8e209dfb02bc4404efb9d7a3be65198c689def245c770849c9deb00bc2168cc69de7119401e847e9d4b21a445b88c3117a3a9441f4ef1918a3b6c3384a4f84c6293a777c8b910ae22c454b88289dd71a542558887160a2222708c2511c213ae643688c710863bb46844ea3851e3a042514cbb90c632ec40b4e0f9d7221aa640c8630bfa219a5cec7d10f9e25e44b286b110da22ec4608e0f108520764258c8110391f4e75187f706ba28dc28f8b9d07221f4a769c06300c20cd41058022973b28dc2b88b9c9d73000c4204b9d9dde131c7758ea306c208bc1198eb7146e147c19e8ef11da60ef42aa8eb9173a1acc3f886ed0ce215d45cd4ed39d461fdc1ae8a37077a0e2c7694ef19d4628dc28f8a8d06b93bbe7758ea306c200b4556849c9ddb22ec2d888c09d4728dc28f87f71d460e44710866d008e003a751ca370ae23a5c7514eeb80562ab47434b9d911621a445b8899115e20fc128844509e22e746344eb99d72223a774c0ab054e02ca773c17f10d93b9643b8c6910e93b8e016835a9d4728dc28f87f70cda127c24e80471dc128de51b87f71d463882770c373001d3b7e12e828a9dbb355c4174d779aee20e276dc8590576210a1d8c47d08f600bc04883b1001d3b66031800e9daf0b4c33c4ed5877a0e24769c47f1da302440074ecf88ca3a047104ecd8086025a765c86510c221a464488669d930b5c1444a37946e38840828ec79d021192762c6530af605ac19a820a9d87128c760c0c7001d310e2b38c429d7f0c0c3364ebd82ee23fa51bca371d770cdc3fb84a31d47031c1818ea29d1b234443d4e6b92423a344c686b30fe21bb43388e6a946f28dc19b8e8706c20cdc477802e9d6b229c45c84eb1a2939f663d86a6946f00a419b84a3146e127473e802d077a3ad275cc89d090e231275bceb70d0e1a144324eb790da1a2445d4eb589ba11fc6a680d90d4d39f635e86a0946f0cdc3fb849d1cfa28da740c03f1d013ace5cc88a4946f0cdc251849d146e00a4016835d066e127426e833709460ef423f804305523a8e00783750cd928de5b9835709a2232c2b2857d146d2dce5b9886b0d1222e251bcea310d622e444688b1117e215c414889b04ae111451b4ea39492357c1ba800e9abf19b41268d5e9cfb089c11983c50cb615dc35e86d29407229c45c8a03117d395e59f86929c6f10f445e4d97891a22326bec487113526365b088c69273101432d4339803e008419c47f79b2e35ec0178939131a39f43fb498d8a02149c75147f79272365c3fb8d7b005e0d4c71082fb0d4e2ab424e84c7017e09ac174834d044e08ac19e837f131a24a46be8aaf1242395c2bc8eb3114e231c45c88bf0d6616bc71b4eb3967e21fc35987f11d631e74757c51510e5395e4908e5510fe1acc72287f10f3a397a6bec39300460564105498f8ce62d024c6c9390fee388417d86a71b2e2ab424e84c7017e35ec017834d06a6089c115833d06fe3abc730898d197e263c74e83930046054c105498f86fe) (ReplayFast.packedGroup 6 0x3a4c46f8305094a043478541b38fa606cc0d0837106c20ec475f890d06563a2a75fcf2b11953a2e36b86a287630d840d08c150fa60f141ba837106e60dfc1d88b3e9c8b229445b84eb1d150ec61d88e3786a63c4a0d9c1a1071206ca3fbc84d057620da0d9c1a106ea0dcc1b087d30fee24340d9848183ae16a20d9c7f706c21f4c486857b0ac20f140d0837106e60dfc19581b31c6e12044654e37867a08ac113834d041604fc43d8aaf024e391428c87991b87259477247f786c206841b983750fee2cfe75f84a48fef0d840d0837306e20f140d987d306ea0dfc08683b11d26370c46f43b1821a24847188b3f005d06ce1a98355005e1354310843683431fdc1cb87d30fee06cc20583b10af6117c1b0837f077a0f242b484b91b7e12ec253833d1e363cd47ab89230a16139c3358f5903420d8c08480c51e71068619e84a71eae00a41198b91001e044c24c804900ee026c3d782b503423bc43388e3683431f443e7879b12ca1d5c5348e4b0cc219fc0d04a699152230453488c69eb336fc24082331722125423d4f5792423a6c595887c9e3712ec1a7834d141e3c6a71bce3711493d3e26488949c572e643e884c90f3638aa1d8c7f7072e0ec278fc363182b043478f43b18fa60d843fb81b3094e12e41d8833d06fe0ef42bf8f4f182a3d562818f31995e19b260ac9210c1a3cc446784c9182a22427a7c33d11d612042638c6f1e6324847984f3584be0c9c78181f902b23d426ffc51f0cd90ec63fb8397076119263cd8e5e87631f4c20583c507920ef40d987f71b7e12e422f84bb06c21b4c6ff83b109023cd41b18109018a043478f8f470cda19247a5c26b02d53d1e335850b1e7119260eb866d0b4a192417c4f35869e3c6a5edc02f1b8e0f9c2d34481941e0d8c084810d0901283e1a78bdb08f50ec66df825f064e0a2478181f902b20c3c062849706c60ec450741b38fee0e5c0d9454189a23cac4a086c083671f4c3fb836109760d54089835106a636fc25c845f0816129c1bf83bd07920f147958f4b040a07e47a38f4f0a8206cc79a45418a82346c0b54f4f83f2081412f815f1e9d3d1e2bd8f4704be3d3e144830f05ca2c2c0554f4b86a23cac1aa83531e063d2c7a385410ad23d3c7a9c02f161b13543158b0c9ea33b0418745418afe15046da8aa69e970d541a883531e8e3d2c2b48f4f03ae3cdc2d24f4f9d1a2abc4678f4d116e1a044614f4d9d3621f433886810fa233bc4504f4b86a6092417c866c9e8f15ec1708f349e57134423d4f0384be3c0a3fbc7d306c227bc28f85270ab615d42b683010fed248e74981d70b4a16a41f3863a8fef27bc7a38f2b1d263c3c3fb83e7124616a23fbce930fed3cae545833d1e563bee46288b7104e22bc45e8efb10a93cae5cc87cf12ca12347954f4990a216c44294f478816097c78c84c51e8b1b5c4a243019e8a232a17cc30105f2082a7a2c4d11cd93c3e24a85a3086a18ea748c2bf0cf920ce00583e91e1d0d861b0839710660d84293851f09ee0ef474b835d1d22232a7a0c4c50f6e3c62795c8871e56223a796ca65107a29dc41d4f2b98d2221278cc0e501ce0a32419c361072e20ca78aca7710c928de42f80790ff920ce1b085270a3e13dc73746f3827a003a248c85d111e000c41943f98922121c40143618de61f4c1fc8495146e04341b0810d1e253ab634189fe87f33c6437987d307920f1478a84bb08be12e46df838907f23cb41ae8f2b1e363d1460283611d2628dc0078ead1e813d1611983609e5b12e42bb8f2d06b93cd605987da9e5b3cb4795cc3102120414007876584d201221fcc7d30de63c541c4845f078a0f2478c83bd07f23cd4795857d0aca1d9411986bb06b6355433c80ff020a02ac16f84a516a6166c7a1ca7b001d1d966df84b90976129c19e8c050d8219cc7a18109020a003c02487b90cd609342d281c510fa20c46ac831914ca1a0c3b282f09e87044c1ad80b31d2628dc007809b1e8319ac24c80489e5712e436c86c104663caa79fca7b1e7b2d4c0074f3b863220c279cc049001d3cd61ac83571e6a3cde315802e9e6b2c340174f338d063cbe27489fe87f31f4c37983c507923c6420583bd094e0dfc30a88df0736117c25c8dbf161a185449b8e0b07f23cae1ad8d551e5523de5cd887a87f315ec2b08615067a08ac1138e930cb6139c335850b001e3b143dc82b507f21f8c47b8f2f0cc21a0c422886310d219f440b48f790d6215c45888c311ee20a2797c69506260a3409f88730a321e7c3eb8f1d8ce221ea1fcc75b0dda19c44348827115e0fe442a4f198de61f4c736810d092a133c78bca37005d1bce78c8f1d021a3c5c79787d31e321bcc25c83bd08fe3ccc756835c9e6715dc797cf1d098e3c643e986f309722dcc253833d06fe3cbc798ce9b1c5e1a443f187dd0f3a2594359898c9e5f3c7408687d30de60f1425c8f191e5b0d843698dff846637fa3b3c6d50ecd3c7678e8f191e3e0d82795c0ff1e5302ac3ed4f1d8fa61bcc1e283bd1e3211ec6df84b9094e0dfc78e85770afa15941ae8aaf044e08ac5b9833d0daa21fc3b38e4b066a3a0c3f8820b114e1e7409f85189e3b2dcc78e4f2799821f6a78ec227045e08cc369865b1e3a233a792c4811a9a129278cc7d30de612e42538f19021a1af435f84d5077a26bc1e2802f1e3a089c32d837f10fa))))) (q (q (q (ReplayFast.packedGroup 6 0x102c4f7845f1b7e15ec1e285611ce202342fb8ea70b363cfc7ac4ea783aa003c06184a5098e042c7ad82630091075628581d50b51023673886d3166e301432d800f03ee07fc10085a50cd63d1c146808d02fe21f477888689ce31b4c6e3865b03ee09042d38e6b87ce00ba47bc57b11ed38e67918464966f02e40618ec491ef358c05783c91d7e23dc59b85f70dd60cdc2cd8465149a38e42638f3f1eb538e624f80d7007e353407d80b11e7e01b259bc8f7015e15841e28d63166e0e4c7a58464966f00a41cd80211c7123de0578dc7015e15846b18ebf077a068447b839308ca3c8c1f38f570a161684735802f0332008c120823491ef21f45a6839b066e007c24e84a30b46131c05a8a8f1a9a139c285847f1d4e39645598b6b0fe21fbc47b8669166e39c275fcd63015e15841de81a11e120e4c2328a231e4e3d2c2fb8ebe9eb705fc434886b10da2e6c5a689a69d7f3afc0bf886910be21ac4368b9b169a13244d34f4b86fe3d2c7acc17f10d2218476e8863173619c43d4895c9eaf16940ed8f5703a200ba7abce6100453d2e03580631d8b3b140114f2788fe19b40488b329e47127461d84a29e130e6c19b801f004212742518107151e35346e385a718320aca6b1c0af1ac60ef41e28b0d0c2a27bc6df8f090342317a78dc61518be3c2626b8495172200ba778cb9717321f443cd89a90f8e218476e895d10c51f1e43988190f8e20c2767c49f119200fc762cc05001d358e0d080af0c2a1b0c6b1866b169e169419b813908ca01040074d63834202bc62f84d70af6358c1de8f2b079219b42858e6b180e3b141708f269d8b3a9c75fccbf0fb53a9e1cd833700420ce425181691d333a041464e6b803e0e6c2328e6180c2003a6b1ca23034202bc62f84d70c2a1b0c2bd88f10cda142c6b18e61072611940118e8109463b642d08ec49cc30cdc01785a7094608a46a682b29ac7007c1cd846500ce01ac03082e71cc12ace5598d629cc30aac007818d005d378619f8848815f02bc3e98e371b760e6c19b84a3003e2d8c2b08a4897db2fb46ddce2117ca30ee0838e8097db1f4c1cd8337003e128c6a6847f11952cfe01f8be48a8719b42a182b296572cac15a828f17352cae75b8ece8ca721a445288b7118621542d98b59138e2d6a095ce6b0ce23a7c3e8879b16b902be59584c70ca63adc0d0837f07920ef41e285610af62abc0958ea7015e36ec61d8ebf1d3219c465f8069056a2fb43dc8b3e9b7726342538de0815f0dfc2638ea7155e3adc4f7839b066e378400f84a318763afc5b18d4d0ce200fc15a80ae82572abc263837f1de221fc7848f0b0256288c7308dbb197d3c26784887a825721fc7858a231cc21ee40078b49056204ac145845f00d62d8c7104f0b899e134c31a802f0c16003a784ceb7056a3b3e33887d10f9e1e6c4b286af1cba3b3c43b4ef193de0e6c19b84a3003e00846a6810708fe137401684351c7137864628de1197e049a753cef11d4e2312778ceb718763afc5c386709d9f181c50d88b0901b2034247888a9d7f1f443e7879b12ca399c5ae86b29d670cfc42a4e9f90d60cfc42b4b5d970a0cfc5ae498d915222ec463898d11c22a82733c86b116222e442b860711d92d765ae8860970b2e144264b5d96ba21925c2c851170a2d6a730c7d902fe399c4344e37893a284c19b4b378ec226a459b8f3b15ad2cae329837f1a7e15842bd8aaf1c6e21f4736860d10f6399c73087d9197e01a425387b7165538de2b08aaf1a7e15ec1de865308f61834511887b1cce1f6471b8a129cc33adc5c38e950fae1f3c0bd89650eae32ec5b689b5103938de6dd87da987721a442a833f1cc127460a588408ca7194c50a87d3897227ba329c9d10af606842b08c5f09ae1354329887d06fe1f4c76784a706c219b43f1879d0dda30ec72f8eb2987729ec59fc261001d2cae55783610fc61e743768e3b1436146445b813f1b9219c2509c49d1dfe283e0158aac93a306842b08c5f09ae13544e886538a1a04ec01781370c461b0c329823493a3288c33647d393de0e6c19b8c3b0946007c79143b1891a221a1b0c87303672a8443b41a183660e2c0d042f985f217f42fd88aa85f322b430388b483430d840d983b1182a0dd41b981a10fa6102c1bf85770afa15940068b3f13a2129c19e8a8b05f2251c4908e9b155e2cac75d87a51ddd0be6545832b06c6089c17c866c93a30cf44868023017e039c25288df1d3d06ce0d08a0f03661f4c20581a10aee0d8417484a7067a0dfc1de839b097236fc1e2857d0aca075c50989230cd6142c4e883e7092a126423d830f06260c9c71b8e8b869e0d340174e379caa393433f8a5f1c9527462d382331e1210d44e8800e94270d4c1aa8f52836706840d98a0f8a3e149c27b41b38fa6102c0d0857706c20ba4253837f077a0e6c22f84b91b7e15f42b28e9b1426283c1a881b31caa0f5454d86910d0221da54dcaaf0fc61f943ce87b30a2a2284451889f0d022d92509c25f1e0605645094a0f92422abc74d82e9067a3aec3f78a9b069a283c7258b2b118d2a6e4908b2b1ca906ce1a9824903660be454d866c85f3097c7a541b385f219b428681d31d1e082c26a82fb094906860d0838b0365089e115822704152cfe71b8b3e989316c443c48df869a099462441b386c206841d8838903650ec61ba83730b52) (ReplayFast.packedGroup 6 0x3bee15580a505652c7e30388748a373d6c58f8301011a3d9c28d4ea38b6219026fdcd4d093d146e2ba8ef11bf6156c2ba83971cea2dcc2938e6d098e133c7be8b6b155a0ad43f78ea312f2146a759c8691d663bea73ac8c1118a22ec459882b1cea21627b3cb1f060202340d08f67072e156c7368f0b056a3df62638e5905f23de443d4f7b90ca28344314f6d90ce000c41e4f6b90ca000c41d4f679bf602327b1c86b095621727adcb1f1eb52f765ee888e9eb700ac55686ea963f02342b6808d0ab62c7a640c00319013bc60bf885a990323b44164c6587ce319233ec257057e19f258fc08d072e232c64083e7163d3206180808d072a3bc41cb857511963d8c7b385270a3e39b42638f6b1dce05fc6408f5a9ed71edc143828d05ca019402d8023005e074437941db83b61bca631c3e718c53d7612e82cb050d3bc6180808d077a0e5c2ba8f5d04ba3bc27b3c335011a147c70e4f6380563d9c269849e9ebb12442468e328de7169469686f29de33c9c4654ed5893e128c26a8aac9d9f0bc475fc0f1016d37ee1cb88ca9acf0bd41798219039133ee05c802298db1a0c75f4bed9ebe008a180c08d072e0c025c0c0bd001d146e5b983130aea3bac73b414f9bee053a057c02f1702003a046c0af0fa6023435086d7015e1f4c28d86eb066e2f94025802b155a0f8c353831307922f8426b849f1d9e03ec0818bcf0b3620c4058866d056a09345c1c0ed10f5146e28d80af0fa602345c183bd17da2f943508eff1d021b5c60884d10d72358c534800e97db1f4c19b849d1d2e3dc25c1c51b015e1f4c0d08b1b1eba3bfc1de8dfb18da1372586c2e50f2d146e05787d31c6e0ef45f641e18b4608b42d440f385760b1c3fd40af815e023428d8569077a33ec5868f7101e600ac01484d30216041c31d81e1001e2e0c3358d230fb52e0e7878a699de211920f0c3930a16301478780231eda1192079c08d015e146c2b483bd19f62c347b8837f01e62d5c26e802d07ce168c2d384e70cd6142c63c81e1001e07ec534845f1e4529a67698c09169a131c232828d094e125c024860d0fb638ec3ec808313fe3d8c43388530fde2d62079c08d015e146c2b48cfb161a03cc76941d583aa17f44298b5910cd07564318b59109d04f6746867081e715a4267802f077a3dc41c984c707920dfc07984651b7e125424b81d103aa2e442d4800f1daa17dc273866b0092021416086711ef21f443cd8a6881e7133c0178d671706007409e823f03a2169411880f3008211fc753806d014a054c0dc40f39ace3c9c26381d10b4a17dc1188f6b001e017416086710fa21e6c7bc88a901e629a27bcce4f134d04f6031815f005e003c13081d1027a003a5c1cd670046019c03580611705359e2858ea69707012c017800f1706099c378847e97073c9c559800f1ac62e0c09f82c11d2a1f444d482791082359c41b4f7193de0e6c19b801f0042128c3758d4d16c6002423f8b5709ba169c01681e0961b02bc1de8f2b19f6135c1e28b0d11963dc43358f7b1ef236fa7bdc0af19f60ef41e28b0d1e56232c7b8866b0726135c2328f6d00463de67af802e9ee302bc67d83bd078a2c3479588cb09ae3dc47bbcdbf1eeb12540178f738c5a2e427b8c0af0a360ef41e28b0d1e5633ec26b88cb072611947b680230fb6111c007850b03b6054c017813d830204f27b7c84d106e0aec13b4f6d80ce1f6a67dc08d0a3615a467d83bd08f63d5c306484b8912212a7b5c15302793da608980aa9ecf00a431d8b369ecb12741f384651dfe3b3c014863a9ec71e6c4bc8f6114ca16f46a488629ec3219c532883c9ebf18b40e885a49a9f030c0074d278b7a342267dc08d034237ca28dc0af011a06841bf857f077a146c636cc6d0ed5146e2bf85030a3637247a14c6d8a062c6c63684d70d72349c2d28229005d146e73f817f1c66218440b8edd105e353c28d82c519f537ee2818b1b08f6134c0178dfb0b4a15540e88c189ebb140c58d89ef07360cdc01085a90dd6076c6ca4ae595ca00ba7acc5151e9723846844ae5830e0aac15982d11d9904ae3648653093902be0468b7306fe04ac0578f4b094e26341de8569155e0be44678ebb0fde2b927a5ca131e953d5e43a887310fa2d7621e8878938f271c5ae4f4b87360cdc00f8569093a3d1e2518f0994922d8a057cb7306fe02bc25383bd1e5615a455788ce815f02bc18048f78a2a398a095cb73011a06841bf83bd11ee04ac50984a71e1205fc73f886110ca219c27589fe9e132dcc722898d0afe37247a3847b08fe003c2638091010a3c227a3cb73119e003c2738a7a9b9309844944a13942630ee7108c3b08c9194e2178aac8a8707ec146412b8afe0dfc4f7839b066e007c010849d09463c8c37584c716c6353454780090a8605a472c86531b9204aa784cb87025523de04683bd079215fc5b981a106fe3cac18080af094e12ec22f88cf09ce19b419986310c5e36d455684a51a9a2a3c07d8f2886671b6436140af9426388423284d71d01023605783bd011a1f4c50a8ce10d4e191c47b839317ca2f840718333180a3a9c0078ef180ba1f6a47bc7d307360cdc00f8021093a128c37588f69d8b023c3ed4ebf86320bd2753c47f1ce300f4007467d867e19f26b1c50b03b6169247bc5a30b4e2d8c021850b03c211fc01684dc811b358c057837f11ee)) (q (ReplayFast.packedGroup 6 0xf9c007850b03b52bae0d0808d1daa3b0c0d0808d1daa2a447cf47df811a068457587df1e212cce18385a88fbf06840468aeb1cb23b0a379c57707ff1f7c04681a10de63b547738ea116660ffc54c4ee7834202343ef86f31daa3b0c3ef81a1011a1bcc72c8ed5996e126c1804ea19d862a46335849b15212bae1358aea9cb3126c656830a95332ccc24d8301195a0c440eb81dd0046038c0078a991de93716293849b195e0c2a6bbccc70dd63712554caa900452cce25182ff0b510c0613583009533042c0244a5989ae09b40638c4b1de91bce3ef808d0342127424f8ddd07ce075c3798caf06111bce0eb80c5122e24b41028b330de51f7e3ef857b1d42023452c8be7094602fc7738ed51f56034435384c706fe0c4c195802307263964522883f116e209c4528a99115d29165578bc90fa21e6c6bb8685114220ec52288229aef2f243e8879b155e3e9c4398d770a32052c410860710453a863ef857b1d413e9645488bb1eca231a750cfab01a2023452c8be7094602fc3758ee71f4a09ac0d08fb506122bd43c581d302763a847d680229f6b0dfc7d9c31310e63ec445b8f65118529663ef8ed5011a3e9413581a1093a3ea41e2865303a60c24195820114b13ec65e487d10f362abc4398e5b13a214627d7c8b11cbe227a3efc08d03423b9c7d58fa51daa1f7c5f384a3017e1bac71a84c704d60dfc4908e2f16c2395c189830903a60764011802f1f5b0e4c7184b618fc61f743ce896516c23d3617c86ae8fbf09ac7d481d306120c4c19582011da615fc0a983c9155e0dfc336813703720ad43ef4ed59e9a02347d280d103423eb450a8ed5017e09ac6da862303b20c2419d8241046a04dc3364fad834204aa7a6c08d1daa02fc0628fa504d63eac77381a10afe0f241de8f2b0256135401781d906123d3419580230726232a7a6c26b1daa031409584d5005e07641848313030202fc557837f11960e4c0118153047e06e415a87df116e230c7b288a48fbf3a6c43e86711e9a1f7a7d5c08d0a3e346c7d24fa9893a127c1ff80bf00453e9e5cd89a69f4b023477b8fa197ce3b0a773c08d03423b9c58d8c6f1f4209ac0ef8fa3805e03141884fa19dce02342818f9f801e3e76136866c9dcf023471080c71cca003a758c431086a155266ac26b0a0e3a840c7802e97eb0cac3534a6d8d0216c45368b049533052c5fa86070d0a2a6466a49d193a220a2720c8a71052210472088b895df3b9c44443b18dfa162a180c1df0621034604681a104be0344180840b08be36fc1938aef1e050cc643985b310ed0c0604680d10342119403580630726097c193802306020c22068c08d0342034420589ef064e2654063833081a302340d080d1198e27341bf8eb10736007c1d885770aca003c65b8f9d06263e6e5578e9b10e614543cf87e51f3621f27cec25f061204b40374f9b940e1a647c7c4ab110d0ec604681a101a2331c1d8800f04be24a21d8ceb1011a27340d080d1198e097c1bf800f196e232c24e86eb099e00bc0ec8309062621cc1d8887d1ecb286c4708a0687630ec445b4cf199e2238a7a2c883090e2242750cea1005d3c2630a8b7a9d63023428f8cdc958f32dc00745278b46078431d43318a4e097c1ca83271e060c244ca88c90603074c00740d184be0ffc19b83270a4e0c244ca8f03018e23240e98ee0811b06841bf808d09ee3d14758868b0fa61a8435386730da20c04563839b17ca284c2be85651e46038c7b2842d00460cc4418817f10c2205c43180d110890cc67858b5709ba3014511810b19710c067588f450fa60234353833117c20ffc18086a10ce615f43368f231f1e386a758c08d0aca02342bb8eb096ab00b45aa4eb1811a15f427b8f451d0a13dc7a2837f1e12129c43e8f9b155e3ac27cdc87d06fe21fc7278f3f09ce21cc4ff88789f3310f44304f099e1211947c98f0907261194035802300c60ef427b8f651f322d4c7534f99801e2d5c6024f97800620da7b8ce7119713c260468f450aca15dc1cd801f077a0cdc4f784f7093a128c7b88f0889df22a446388b31182223c2748b4d09dd3e564098a3910593e4e7918f2f9c422ab40158e8094c307846328a6089ef023427b85651e5d13de04686cb159e1a8435189ef121a081428f84f69f1b226c245880e9f0f35644174f2f90fa02347c38f451e5d3d6672f88729e5f15dc797837f10b621d443c883110e613a42de8f589e5f21f41bf885b1f1a129c43a88790d063cbc4394f9184ba0b3c76f866d1f1f04c43cb4f8d942611947c5cb531db13e26316802e9f0f02341bf8f45077a15dc7958f859f0a225e44b8f3390ba2f8e242885e912f225c441888d110a3ccc444489797c61a0c242889111263cbc44b4f8590de12ac43e4f458ae2023228dc51b11093b9e25588be8a3712ac458406f851a0a1c16d806e8603128c3758a8e811b023428d8ee70aea15b41808f851e8a38ca7c2c4b91e8a3d0624684909dcf02342ad808d0ada21ec180851b011a149c1de83970aea232c7a0847b098e05fc773881710c6219c41785fd058a3de27c1cb4d1f013d062058f409f031a547bfcf3b10b5197e32f8683102e218c4c488449efb1f3c4b28e6795aa216a28dc08d0602146c350856d0dad146e046856d0a3528ce7778a331ccd3d9e03c870c8cfb2194411867d10a13d6e12e8bc5157d) (ReplayFast.packedGroup 6 0x2d6c664857d0aca00bc0f08897073721cc74d8aaf0a2a1e7c3f282e90616097c13281b31ca90796039812b1b7e068424b81e504ff0e2427b41e597420e246574073870e03840958497081606841cd890d097e12e43a98b55001600341ba83c90afa1594787807303ca301c1248ef1128a2f84339866d041609fc72348f7982621ba039c32b1742262c13286a300e62d143398efc87370e1c070812b098e102c0d08b5b16aa13bc1cd8cc9098a00342be8565003a2d5c78781e318fe23da3a9c12b092e06841b9808c870f15dc070caeb138e13441c380e109de0dfc1c58743898e1d0a32dc22d0cb505a6114875281c32bac0b481a10256125c070890d138e2cac32484ef16b615842bd887b1d6e131c0938aaf06fe291443982a10fe21e7437685190ce204fc15a86f31eb6211a324c32b125505a609580e1121a135426b86cd078a00bc3118d6e81c313bc57583870256131c253837f01c2232c2688921071638b42468e4481c304ac20584ef098a039c07080e5003a2bac1c38371001a002c24b84c7094e06841bf89c709a2134c4908b5b131a0f242b0857b02d224b425382e9132a0c2c23f8265012a395405982b50c9222dc45788a50c0e296a324cb99134e1f443248e5c96b70e2c1c34aeb870e0dd4095849503c22cac4e3c8cb09df0e241c3c12b034202342058387073632bc6ff4387892e36fc1b9c1db195a2e820edc26b03a60c42095c12b00160dcc1ba838703b612721c3c6a709461bac33682fd18f5076e575812b03b60dfc1c384ef09a20e2c1c485651f0913be1c38aeb098e04ac1b983750336076c1bf8a13071615f42b284ef138e1d9c74249c796e63a7451989c71e9923de1bf838b1d6a003447b8565032e33947414b2b899e134c0174947886a18e21c3c12b06e6128c05f86eb15d60dd40cd81db0342301c4a384d509a200bc1c4838b00160dfc1e483870aca008c7cd81cf06260c244db825f161601cc0558880928f04ac1b984a3017e2bac1ba819b03b606844a38389071615f41bf83870aca008c7cd81cf06260c241328b2a928f15f426383730dd600bc21a8389128e0dd41bf8b5a928f0dd42b9894696c312ac4244947951623de1ba8371001a0dfc62188f70ae2251a47bc92106fe3d343f887ef0f3a1e9c4bc8eef07163a6c55788f7153d2d6e263866d04be2d6c5d9887e96b73a6c3f88af58f3a21cc57a8b5b10752cae7ab894695eb2d6c5f8882295d715dc0edc12b06e6076c24e4a0398f63a620edc12b06e6002c0ed8a0309461bac73e4a0395d6280c0954aeb82560dcc1ba819b098e0dfc1c58aeb07121d0e716887f091a1d0a575c12b03b60dcc1ba819b0716128c0058b63003a1bac63d8f23098e00341bf85610af621fc0b4892d965621ea0edc1db02560dd41b984a3125a1a9a3a1c8b7114a22f42d7874283b704ac0ed8a0389a20ffa3a9c2250415076e095837306ea066c25180bf0dd6076c3a98389070e38c401783750342008c0e7856910fe280c12f8a9b864e0c22501ca8b14051d0e45b88a5117a1d0c5ad4a03898e280c46188b7111622f42d885fb095635a2501c4c717321f3c4b28bb28ea7076c095837306ea066c263837f0ea60e24716848d1da51d4e1c5812a83b71b4c0ed465b8452155228fc18704690ffe1c488ca83b704ac1b983750336128c05f86eb06e2068428f85630ea6097c0ed8327064a101432d83fe9273211c379c2bf10310ffe017824707fd076e1ba83090de6088c0ed46f3801a1bcc0f147538a3e04ac1b986eb094602fc1ba838b0ac606843a9892d85fa19b23a9c00d02d60dd41b8875300461014545892d0cb7187c32d82250aa924b6006802f032a3ac23a9c3750de609040ed820a8de700bc1ff81f7061209946818eb08a3f04ac1b984a30dd602fc0d0851f04be0e1c01183270612073c0fb83ff005d147e095837306ea066c1c5837f0af63ec443d43ff884e10d432d41db839e08b449c802283371bac63281e1005d04ae1ff808d05d203440d0837f03b61d4c18986f3122e127424f8ef71f5224b41ea8aad05fe24a419582050aee00b428f83371d3615f4232819b190e04dc77d8e55153604ac4908e568a3f147c2b9819a8de71d4c0ed83ff011a03440d08be7198e128c37580bf05fa0bfc379832b0d421b2c33986d10cda003c49481370c660aac50184cf005e08d42be824a94070cac011809d072601cc1e48efc8de702343a981db17ce128c17f82fd017e1bac66383ff05d203440d08fa112521bcc26a802f0fbe37fc336813714062bac1bf857d08ca321c77d8e550d0220ec45588a1104621441a588b494071f7c1748a0315d72c8c1cd4a03955e3a6c189837f0afa0e4c2328023190e080477d82351caa17dc72b87e30f3a1e9c28a896f9f5e2e1451c881e8fbf1b3c55c46f3811a1d4c0ed8be709460bf41898fa11252131c1bf86f31bfe24845578fa505f21abc3f887ef0f3a25e472b8a0283372a2c0cd475383b60ffc04680d103421a9c3a98ef71f5209ac6e6475397ce331c375875309aa003c1358d45005d1d4e5f384a3017e1bac263837f124215dc7d0826b15ea0c240e981d90276008c0178431086a133c2aa85711d362abc2be83931a2a2d843488e6315de396c3cc89650ea51e863d0824f056e25ba0edc08d0fbe2bac48b849d093e377449680c5040a))) (q (q (ReplayFast.packedGroup 6 0x2a3409e856d011a148c28e857510f6097c49085ad12ce17c4201840f1cee39d417c849d098e2ecc4d387ef15e223624b3c25f124200846f4832503fa0ad4184833d1cea19c44b3823785f21ac2107c40f093904f6046851d151602342b685ad05d204f4263887b12423a3433887cf12ca2ecc463820f108504f643d887d124204f413f84a7093a0f5474686710fa21bf411b82f910ee35cc43a413d8fc61bb409e887a94db36fc24f4a5b82ee0a724b7c3eb198d24ae05f833a91df3bd448b48cf919e23ba3c2c4d51ae10e6e1cd830a8c770c0c1f284a48737125c62f408d8ada02341cd8e3489df38d4486820506e510561358311046a0e1a1f6c26d1999087e4e681651219023604684fd0ada087c63183ed1d263c121f6cc630a4e0fa424a83e31532371210fc0730ada023410f84fd0476105456383ed07c60f9c0ef815b0b4a3774011863b1d2631fa20ac26d018e242448b84a512463a4c1f183e7004624ac01743ed80e6003c11dc3e906fa168c2198526811b15b41748921011a2314463820f1086097c11d84ff0a02148400783ed0fa219c415a812700c60a2a1f6c8b3117613c477688c112f21bf453b8b67094e0f54663423b85d22314107884300e614bc0b18a8b1ce9083e45d88b3118217e42788eed07da25e437e8a77160a13e45b3858b01aa0fc438187450e96085c47f817b0f4e1f5c3df86710c820b14107823a87db1f4433882c50aea20aa11bc8b3117613c477688c112f21bf453b823916cd0236490856d05f208dc52d84e709de131c7a687f10fde1fcc3d386fd0f8225bc45788bd118622dc646808d150216c401885890b1618fc20a83ed06da0f64091878492df24842638f4d0fe21bb4290825f05f2269c15a828b0aea13fc2808e71056a32e474a805b191913be12f82f909de25ba4f0c9e10d6113be290850109fe097c53682b5196a0084277800e94db0be433887cf12ca1ac419e89091919296e66e8236948b36fc23444ef84be031c2778916938f122444a4995874e0df211bc575046d2636738846692df22f446188b7191a242448b833d094e2c043584945893e127405f83df004524b645c8a51117d08e625383d5093908de2b682f9124208e411b84e70cd6140464680c712120c445d0830b098e07140f183131e9a08a43f886ed125a22f44618a6d116d24b64d38b99056a0aaa484c0c7122e2e8418584a51b7e039c20084c489ef13fc0074237847201cc11b80c50a5e1e2c095826b062108e627b887a846f24b4039856d128a059c13581190f160be449082e906120c4c4c3896f115e209c45e88c3116e2c142d884f10fc61f744848a6d0f4e259411c8237038e02347a686b10e7e25fa4b7c31312dd261e6df846092df24844b78a8b1ced25be5458b990fa225e477549458f1618cc0ff820502b621ec27b830904da09940cc8235005e0e961d2800e925b01cc29744f7867a13da095c78b0256059a495c10901ca01223a3c619186d185e1f386170b451c1e6fe8c8c82e72e846df41418e0e1d1c11e41298282094c0b98128919f0f94007489787ca00ba3a9c0211aa113de5e48dc30f9d13be2528401064e10de4ca830f0456078a1ffcc8d0cd90686102833a82570814186408d915e284445b407381a215940d080d100e604ac3b586c90ca618bc2a28d7f058602346d083fe870f031401742c3805e0314252412b82560b0c25c80731cdd0b0e03984ef058602341c48d3e858704ac03981a1086e36fc1c3849905850e1e21b80d100e604ac20584ef077a11ec0d08dbf08be0e1c253837f094a031c27b875306ea261a3a9ca8b090224844c68e9b1c8a15a45cc8e2b0fa229f471744f78ac2034221bc43709df156c068c07301a239b447b443780e634fa0b4c169032d0f165b6887e8737243419583738dae308213fc691189221da070c81b02ee2122068c0e104fe0344039812b081613bc1de847b01c2068436485f70d8a19cc62f84b91b7e117c25d84a706fe0ba41c383c9078a0e242be8373018e031408980b307363b3474d8d810cda14340e9830906260ab45578e550d321f8c3ce87a71cbe25ba1cdc0c519563d4a070c0e107120232070c0d100e604ac20584ef077a11ec1cd84b91b7e117c25381a106fe0ba41c380e10c662abc49082c3131a3aec1e283890afa031c24c80c50fde003c21b8f4d04d6074c0178e5306120634100823481c336fc07081d711f913be2b880d0873715dc06843879e06097c0fc8a9a81a304ac25c807303420e1c0688df2870f04ac25c8073094e06841bf80d1072e0ef41c4808d01c22abc490847b119d03461c4812b09720e5c6df807303420dfc04680d10af6038416180c7001e09ac0e98fb306110b0e25281db174209b477040e19b7e075c070866b0a163b045d040e19b7e16a424c837280e703840958497092a131c20581a106fe0e1c03984d1099e134c27785710afa1594664802f0a4e0e6c3368ef104ba21fc75b82c3155e0be4439887517661fc43ce87a70a2a339c2d7882302ee21421cdc39b0c9224321cdc4a7098a039c1cd42c3904a22b442981771c7d079641288bf1146219c41e880b02960b0c256407381c204ac205807303ca243425c86cb0d460cac27b800b001a0dd46af8ba51101079603984d709aa068407083870256125c24a840b094e0dfc0f284c501ce) (ReplayFast.packedGroup 6 0x19f45e48b9b1f4e1f443eb86110f3625e4377883110fa052c5878c4109c2004a37cc8db0b1d0bbe0d584730d5a0bbc43a46ad8b9e0f8c2208393096e1042177c1ab08e6131c17785d11b7e29b4464846485df236440c86ad05de19c2356c7d702f605d43e8879b12f201cc239887d0e1e0dcc26584cd11ca240c58788310cfb236c332c4930ffd1816193825f08c236fc0eb85a709320c3a2dac5cd07c6110425e84108b130f8c220841089df2f84353407b80f6299a259c32704be0e0e1858309017e0e0a177c2bf05920bba239c48d10dd0bbe263884705de1ffa229c5090f250fd66b1800e82eb05d43088ce687430fec28a438383ae008a1b9c9790f3617146a483f7153d0dbe1f1841086db0c8466d41ab835621da1a4c49310110cbe1bf8a4101a10cb60fc8cfe863b0e0c2e28514835706ac43a425b883630fa0d5c1ab00be0a6c40c86070d0a2abc12d82bf0592211c3ff831d0d5e2a043f8817103461e74157851910e20dfc24388db10dd0c7626382ef979a1324438425b8c0e1a143388963134e1f443eb87cf02f625945088c690c0e1a1407c841d0dfa05dc0ba80270e161db43be834905de096c3c442ef883a11cc1b783a284b7096c1778bcb06da24d214dc05f10e506ae43b88750c0e1a1414d805f1f4e131c0d584b9159a0bae327823d80e611820d5cbc90fae05ec50687cf12ca31a430386851f4e28443e886fd0f362abc0d58831103216dc10e841d0d0a2cbc510814b05d506ae5e487d702f628441ce86070d0a3e9c263847b1e89004e38186ff0e961be411e81ab0926004a139c5b30f3625e42db8e5b1996281c1398af8862b0e7457142ed8296332a14dc29b10f90bae4bf85190b6a1cfc3c18367042e0f6449a429b90ee017c4908bc90fae05ec3e888750c0e28447d3839d098e11ec2638e5104731bf44bc8aa1047224ea133c091074e003a050c0211bd1017e02f887e811b028414d405f9026017c04685d309fa14bc2b6826685370594486898484cf174c27740a1840a174c27e815d17c20f8c6ca408d90f6099c046825d0142147433640a18ada023402f837317c212f471a408d8aea023402f80a11e81099e2b6808d04ce15d475942678aea15b404682f91efa211c3798670838b219c4768852811b15b402f808d0e460cb41b9405f80be21fa0c8c4b509661bea09ec4a501b62fca02fc87b0aea0644133805f027a15b40e28a988437232c46d87da83ab0974297828b09fe14047b841c59c9e2a243e789650fae05ec3e882f9046e3d341a08343098e075445888291172071410d84f11422226c23983a104b61e220eac7cf12ca3d3426382f90fae05ec43c829b0b6222ac0e281d485371f444bc87d70f8211bc54f41d58b623d3a0e2ca8d062a1c1a0c8c575027a21ac02f82671c9e15b440b8a9910c6219c2fe87d10fae1f3c4bc86fd02f6259435886af1512218c2fe8f7b10ca05d427885b1142229dc2c4897f08ee0db41f88c3480bf099c09e8e4f0ada204c2ba829b00be19c45c388db03222c5c42441919026236c33882bf11f1017e72782eb0f9e259402f88b1117e2f7c42b405f8f9e25940c881d508421ab402f88530bfa213a02fc5f70f9e1d5c4b287d10ec225e412b83db00be16b45f985d7153e032c52281c50bfa18144108885057e12cc07b88e2838b209474888ac80bf095c3e787570fa21d8437684fd047614bc2d285a30ec605940ae81c507c60c4c17b800f004602d4131805f00920a2403b82b50e1906463e789650fae05ec3e087d112f223b435886af102a214c42783410322086c1768afb153e18fc20b831d07ea2eb2176c84f10a613f42d685c1047614bc0b2815d1b2a003c1f180310046032c37f8a010dc613cc29b429b90d6218c4338817108a29f42fe89890ce219943eb87cf02f625943ab829a85d70be4519832f05d619c45c388db0cfa1fbc4bc876915f62a7c38c8851109e2124278845305d91c6612b82bf1042208c40d84530e311da67a482bf104a16c4411467d85f223b44ad4477882e10743df87a714210bae17c87d10fae1f3c4bc86fd0f8225947a6823711da2144429884f1e9213c4582841705d50cbe431881710ca39cc4224267827a15b419785751cfe05fc72785751eda204c4318817105e17f41628f79098e205c41782c50ce21f444bc847709fa099a23bcf6d15662e5c5cc87d70f9e05ec4b287570536000c6118c808537218c40b88450bfa26240bb8cd701ee1abc279829b0a7a11dc20e8a3e84cf19b41338269001e334c11d84a71c450cbe09e856d0aea393c73f867d052205fc7b58f6d0b620be44318817105e13c4162867112c2269c3e887d7173a25e40bd80f9160a29dc19783f50ed12a2627e8a8c948b01ac52247638ec61fc417886b1038a2a221f9c31904a20bc2175c31b063a0bac1f98bac953319c415a825d151a13fc28085211ee2386a53ec817057e2112409c52301a119f65cc87d70f9e05ec4b28cbb0cfa20ec41c882d152e204a33ec67d165e208233ec67d0c0e23b459788148a4b208441c8b2f10c504f6046851d0a4a04f42ea8bf315322a2c53e4a99817e097c1938f190ea20c3a53ec08d027a175c2b6857510f616b45cc87cf12ca2a6453e887e95332e643e88979094e21fc54f887c94fb259c2638ddc92cf2f0446cc67f10f904f6046851d027a)) (q (ReplayFast.packedGroup 6 0x20c203dc57b00f505360638a9d07d901ee30280130efe01ec4868a1480f7004c302823700f61dfc03985890046202430a860080f7004c30a807b0a1629c42d2407b8026181411b8bc90fa226a43bf8b9b0c2a053406d80e500f61eec438887d090e1f1c42e407b894e20245e487d112f2003c5cd8615067a36342d2866b009201dc0848bdb06ae21f403d8f810d1a1bba0a6c6050efe08dc40480130536053446642378c0a1dfc0398013046e1b342da890d0d5108de302877f002608dc1b780bf00263a5c3c042378026185459282370f0a3a3c361423780261854497801f07c61df478485a70cd608dc1cd492f8026008c05f87810d7a12541c1866b169d1e060098c5f13023a3a3bfc0130c2a1de43bf86cd0f0a1b0436184d71e2e125450a477f80261de430a8c0502d60cd43bf87850d821b0c26b8227005d1dfe00987530ef20cd430a8c0502d6377c0e88db51aea317a3bcc0130c2a075c2d285a707ce3a3c5488c5e8c0b11cc3028b150e3312ec3874705803a2912377c7cf0eae1f444bc86950cc21a0c14c88448c0b11cc35686050e32008a302c01308e601cc35686150c0a118437786c10f0a1c12377c0130c2a301403986ef18c23c6a382c4d71ee91bbe00986bd10662374007438189a21b0203dc6710fae05ec3e889790f3621f443a88730d223524341885d102e21141c0807a86cf0d9c01146018c02185c26b8b37093d18065c08e97093d0dbe039861500460f8c1b78f070ca21b0a1d1c085001d0e167058c5e85371d4c00984c505360d9e1f18d90853719442bd80170ea601cc00986151e121314285850907c6169c11b8c5f0f76305a11bc6bd1b9612920a6c4d1001e021423e412582f61f043008ce704221902009c01310fd03ce25c86a50d420ca45f0840d08063c8c234401380260a6a02fc8f3097e242c352401390f6004c02f86ee8027290411b805f0f02004c3a880cb88ca11845e78e208027290411b805f12c61e042d688f301961c1400981250ce227d415a80f30ea211841c483bd1cda3c2c23f82a91e4d04962fe87d10fae1e6c3e0817b125e352431f8125137a053421d801b06ce1de43bf8385090a0e8a009c01300be29f24b1c05f00e6258c230875092c7017c520878189721d462468adc8e87127c23e804318f51bd60eb83ec887312f46e786a281bf1184465405f90f6004c21c805f01be1bd41048ad1004610344c384728deb004c36b8a4106921a8221cc01314821b5c3528349897211ca06fc0df10f507ee25e86a081bf29040fd83490dea1d0c2d688f301be038c232887500be004c2bf8015046e10e433888cd14623a3221cc01508711d0e00986d703f61a8452046f5802621e231ac3e31b9d0d260fd8a4100260d2221cc5fd0fa21f5c3cd87c102f618fc21c84e90bfa0cbc4d541fb846e290402f80130afe12e448685db0dea1d4419581fb040223f431a82b505a219c43e78965176a1d0a31ac01503722ed443a8171002a258c7468183001e232c04180b10c6a03fc69c47518026290436b84bf16251d0e56a848d10b91bd60098a410dae243425f8205162508de11b887a86931b5c3524337817e1d4418e42379482004c11b86d714de1a843528be1081a086a11bca4100261b5c6c582370972118423286a506523e4a11bca4100261b5c6c5805f0afe0cdc11b8685069108de6c58237159a1a843528ad106522f843c08f46846f362c17c84bd121a2f840af86a31eba07f474a87cf12ca08dc733833d0de90cde52080130dae362c02f857f05ae005456384bd121a12fc555815f06fe0ef419b8cb50e863c92563cd8b159a1a8435284d315a20ca45f081130f023c8c0594aab802a0b5c25e890d17c2057c143866b04c609843db83a5074e31d254dc25d179a0abc5e284cf09a626ba54cc78d0479206e063826d10352906520887e951336a46df48938912224a500ccbf00d2236c5008dbe950320546df4a7d8926202a533c393130d2906009805f1ead17062e084af153d28fe57087b69467222421e888c943700d402b4013802621fa500cda901a126e61ce89b893fb04746b24995962a185a4c4c1dd07d925fe135830e8cc7093c34284e902960adc54b86630f492586115830a92b7073c1844935897227f467086a1134a2aac06c8e1e92132c5430c8b908cc71e6c4d486630f1123e66dd846091c328bc7ce48518d0a2bb2427c90d092a125c42746a99b9e1aa2427c32b03ae1204335830e802715ec00945b78b6e2384270481b80ba385a2e2c4af0b8a2a7a10ecce7043a1ac212cc5d104b10bbe17784a4902b0c940af825f050d0c6e2e3831b15f51ea627086fa8c2f142c30b87a8901300342848df48f7f003c3d4c02f0c32358a3c9c50907d21e323bec3e3196d12d613689091ad600ba18ec25f1af2008a12cc325048a075c0af820a829316cc33f84e9152e1e943cd897904b2286c18e8aa1070212d40a4476d8a1238123b4c0c704da24244c183110ec7134c0ee802e8e77142c135873a8cfb09b44844013802621ea177ccb71d8108f66df8ddc8027017c0098872835714241f48994802706ac23980130972173411e4013835611cc31e82ef0cfa174458a88750e3213a40098bc90f520cba3a5c82f1442205a38ccdbf0e1f01ac232467d8cfa21d2377c493100d19f6239807305de18f4009c81911b2) (q (ReplayFast.packedGroup 6 0x1f4428d8d968cbf1d4451f86e08a372dcc4bc86fd0cbe129c577851b070a12742d887c88cbf197c570800e8eff010c54a84a50802127a243c7bf00c2040c3e58637046200a469987c716e60e04409801300f612dc22186cd090e0fac27f837718121dfc3f186ed0f0219c44fa82b508ce0f3405182b08f971efc1c08013005610cc2178da1090e232a32fc6910b5a14bc0ae8604890f204c24341038cbe0e043df80130c5a18ac4098103119504f666987530279040e27e81ab08fa19b40178103011e003c252812f0b2614ba32fc3810f7e004c316862b09fa204c3e68c0900260e0440984fd0f7e18ac31687cd0aea18ac316802f101213f42fb866d14461e0432f87d112f21f2c297812f001e01042334809827a175c5fc81f911f91f360d5847d0cda119c59887b7005e0224022806c8f9716b45f985930d2202e425384a0827b0fa4669813d10111f261ea87b88f8f15d41c047bf8026018455347b989e22d923bfc4a70efe36fa3c0c21b17311dfe34885ad0a5e0594302cf2d1e2a3d821c0c60500260e042f946518efe1b121c0c6510c0a004c1c085f70f721efc3c088b1114e13a43eb817b0a6e0e747958c088f7f1b141198e088f73245460443818ca21814009838118111e063388e95056a2804746477d87ce1f22328c01300c2181436286c10efe08cc3c08d33005e04141ac849f094a129c2c980730efa19423c0c62b085e129424e8a491b1d1dfe11985131282368c017477d8fa225e437c877990e61d2e34885bd10f11be6341885a8de7127c081847c82ab09840aa46cd896e12ec346c47d1e5635341d38a168ca319c410d87d90c9f0aec4254647802a28a2304c6831c21181636c80618ada01822dac6cd126916361aa867d001d160e2f085ed017e29b22bdc0fb005d034627880d08a83100425240e190ba03845c9884887e71a0c1f94475921a179464b4411881a1182175c26d02e50b961f38a98857f095c18c8cc484e71eec465406180c221ea068c7cf0eae1f5c0bd87d1057e05dc12b847480c3004c13985f3002609cc17580610a8227d410d8cbf00d203442068dbf040e3c0a030c27300c217cc00940618026018426b84d504e60bac55c802e80c315ec0098273126a0bac030858d0c423a3c62f427385d6004c17284d104e6232c12f80130d7a193c039846102e7125c0b9427380260b9426888cb00260b9435e84d10d9a193c039865105d6018455785b50fa21f5c3e7897902f61d5c2bd8b9b138e10443048aaf138e2e6c2c18aaf0d0209cc3ec441189a238ec2688c0904ca135c26a8a0715420c4c253830b136e126c05f84110046073c01742e58026191c175868d05ca181446546a9922a00ba172c57b0c8e379c327807311b60b943dc86a904351bbe2348797051605646df46a99bce247404a847c8d1b004c03082eb0d9a191c2bd858d9bce21dc5e487cf0eae1f5c0bd87d117360ba455786050b1a182644f881f114e224441b884d0d02093c3e5458d955e1a345e487cf0eae1f5c0bd87d11736160c253849d07aa2f243e886fd12f21e6c5578e5b10ea1a0450385b3199608e41fb80d50b1a07cc30489fc8d1b2f243e787570fae05ec3e88b9b10e625e455085839162210444d88571052093c51c8a210b061f32302c7bb122a3a3a1c2cf8f11710bae00982eb070a24d42f94601801600341bd8a84870b0bac00983850be7232c79584d11a5e11f21c2c2eb00261504604801305d61504030857b070a19c42da85f317910e1600982eb0a8201843e8897906c20e142538cbf13e917ce4fa82b501a210340348da90be515062688c5f0a82144e2688ab685d7004c17584d11196004c17584d10d9a193c03985b50fa225e42898c088b6b27d42bd88db1791144e030864f00e6342c1b0438596e62abc2bd8bc917361f4471d89a90f36396c1c2829b1e7616cc2898aa510750e16417827310c90bae03080130d9a0bac1c287d112f2365c1b3c3611cc63e3c6d3886e85d70bac03080130d9a129c1b383850fa225e41b08d96870b19c43a888cb0af612345e686f310910d9e03080130d9a129c1b383850fa225e41b0864f00e61be21c2c64f00e619c410d88db1e560b041d5838486cf004c366864f00e601841b387d112f216d42308d9706c23d8c731829b0b6620ec62b88868b6b25e4253846386c221f21b3c57b1791018600980610c9e18541c088cb00c22c541b380bf002618542e884bb047a23c425184d714b20fa4017836f86a61cec007436780c217342d686050af62f243e8897906ce0a6c43e436790c2218c274874a85373cec62c407b8b6a127a030c07b08c624d41b780130c0a01ec231829b0c02135c26a80730af600bc30b816b0336003c346806106cd1a3619a8615044e1b0a14dc01308c60a6a243c4a51d02119a231c0130d9a18141b7833500f601cc2bd848709aa135c30b816b0c02066c01786ad001e1a34011806180c2118a346c1d11bbd180626b84d51eed121e03d86ad06de01cc0098615090e334c24f8b370b6b3a0423444878026317c03d8dbf00261b34302836f066a15ec30a8c0502d6377c0e88bc90f9e1d5c5cd833d1066003c243802f06b2042423e858989122072243c07307ce12941cdc03f08cd0dbe03d80130ef236fc6ee8a59033623c426b87be85371854360419b8a120fa40cd42379296) (ReplayFast.packedGroup 6 0x10c2be81491de10666248817f17c5052643a80430afa010c04b80f5033207540a4847d069211ec1bb842b07d6007c25e8dfa83ab23dc12e8043059e19b4346847d069204c41bd86e08333010c04b80f503321bcc0a4c85b10fe21cc438884710322ed45b684c90d6903d636880f5121a178a092c573059e0754546409790ea010c2b880970f02010c3b3812508d611f423d81490d2e2acc2be8e6d122a0e9c23084670d9a39c44188dbf0096142c43e87cd1f0e3d7c2d68d1109ca2062092c87d10e61e0404b80430afa21e42de81251f0e1e2c41841258f02025c43c885b052216f42748683053621c43f187e50f3a1e9c09289931062094452381450cd2112c22680070e5e05f4236853a8ecf025c3c080430ece15f443e87a390e620c47c388790b7a1e2e14d87e30f3a291c40c476782921d2e47b8697808611f4048809308f60eac1d38d2f005e003c33983570c150f6615b87d486d30e8473f878b06d221fa1d0cf6d11810da621e8f9682930e840a44339845e067215fc40f0be907162de82be8293025c3c08e84812f010c2b88096814314045a84097808615f404b814908a2010c3c080a1067207142f580730e0a236c2308467002e129c25b806306d20c4c1ec800f131e16fe36286c107ca34ca1ecc0df08860f3466783770cda12946c78a8f0a361b221b4ce9b155e2dcc43e86970fc61f943d387c10f6621dc43c887313fe29443dc85f90b7e0da420c89010ee60f620e2cb53038a01cc1c983890bea082410386f9949e003a0e2cb5308c2119c2538063001e20cc22986c9073a17dc43e88730df226ec531874a814305243c08097014221fc43982f910fa10f40e2451d85f217e445d40a18f0202840398393071217d41048207149e3cf2050c7810086119c0318b53001e2d2c13e8eaa812f052402182cf04ba025c409857303aa02844c341d58a4214740ea409784ba010c16781490f021d9c19c866d0f8e17ac51780730e0a1ce42868137026225443d18edf06b201a404b473984ba19b406f837b1c160d2439c47c78afa1bca3a1c0db151d071645a882510a62cf40e24149808615c4021857d0292229c2748781117e23dc19c88c70bfa21ac0218829033211f474d847b00ee0e744dd87a50f561e6c3ae8517027e1a343a188568d1b0b3c346414991ee0ce40a488728673010c2be804308fa11ec51f834907560e9c697866d0ce61b842858339131d1b8673887968293010c2be8148874315f402141498f0223dc0cc847b073a0e840a4843d111e22ec5048a631b4d052645a88c1111220940a4885287431e040cc80430dc221fa0ccc04308f60e9c1d58a3f08fa39b43798b530cda0d241d081991ce2166c2d0835d046a092c0ffc1ff04020a323c5c86d1f32219a370c43d0dc222d23c0c57700851d0e0bb829e8de70b3c5a9825d1f2219b465c85091ce11b86303825d04721e943f78a0d18d205c419e87a28d1b2f3455f45f3827e332a243cde110b90e0625c8acc83f7179c0fd4349893a367c25241b599a6353c24f4043808621ea081c4ab1ab903660b2852e8087018402181b50a360d2408180d910260e04465849d085e121c24f451390de20c451d87fe855310bc1f541b58552040c02180d9036a235a154c1030086036453781b580261eec0da8513093e127423e82a907ca121a289c013036a1eec25e84bf08fa353425282a907ca1a32154c7bb04e602441548897124e003a1c0c4b900f50366030804301b2146c1c0849f093a10bc2438eff11950e0602180d90206004c25c84bd097e232c1c0868c890f11f46a6801f08f60e9c1f540d980c2010c081801301b238dc23088cb093e11f40da8d4d0e862b4435340d98206004c25c80d90d3617ca1f2c02b1dc5036608184bf097a12e4021801301b200b434688ca84e70d5c36440d9820612e400980d9005e232c0dac5130f75036608184bf0972004c01580df01b20d6c13940df8056002c1f280c90949036603080430afe040c00986c10d3e00ac03984bf121a288c3368a2f0a1a032409d8131094a082c6a0842b036a0f32021c10300c2010c2bf85d309fa204c297808d0f1616a41f180df130a127c10280d90045037e0818061008615fc00984fd0ba6121c409852f011a1e2c2d2862d097224340ad86e08087010c0818349093e12742cd85930cda01cc353804718f61bcc06f46e191960e8623e83a10cbf023c01743f7929a02da1a4c34902050e860d5800e836f123c3fd415f87ee0e820aac83709d220e2021c0130206018402181551b161e0436488f11c15010e009810300861f3c3ab865f0dc23a344658ab30f8d010e32f86710ea2232c5e680431d190556021815f093e334c478849d07c613bc47985970b3202e405e800f005e06040aa415f9b16004c48684bd0d361a7c0af8073180a1f2401584431816114c0078263050e06dc1e647c982be1b24113835a8087362c73681ab08fa1eec5a98d55001e098c021866d093e12942cb890d0d3e057c11347c788fa1eec03b833d0f7f0a6442346e18026040c32f86c90dc2232a3c0c90d0d3e057c7ae46e19cda06ac23e8091055230bc007465f8972127c77f8cd3093a02e41f188f3166d0ce619c83ea8a3700ac0148636890f18ac58e43818866368a081c4871196121c03081030f961f1c1c0881308fa1dfc646866d0cbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f142678e8a8deb1bd402f866b166a031c3e68983061e1d8c0a6484f8a12003a37ac6f500bf017c21c47cd8d3e373c1f18cc68deb19b42f4c26b04da003c1f485e911e61a6c5df45e98336213c53541fb83f6179e36a8bba83f707ec27e85d31b9e248c35345d993561202254c4a90d29175624e84a5017e131215fc0c7029a0afc252439585b233aa040c8d90d5d016e02d808100910e3e1898a5e866f0ca419b86f5001d05260a48884857f0f8c193423b8bea0afc49841e187d2298411d81e11e1e34fa19bc90d139a176419b431d803e00742f842ef803a05944a1421f8bbe0e5455a41fb89fa17541f181e10a4e2984787838f05dd075612f81d5065207ec4e989f5063a1a6c25e84bf121a087c0378cb5018e0fb4339898b039e3c7c298431d8652273439185e70bd202fc18e898b0f9a076448c836293eb274c194825f059e04942f18287043e1c8c05f87cc93a713f42e9821f138f14bc039852a924724340eb8481124626ae24c830c93270dbc6308935005d263e5d081e2930f099415545dd8ad617724c0c4d712c70d5436241fb8d9630840fd8dce929b28bc1eb443988721a824a5c35512690dbe1b7826d018e312a49ac0c50602163601484d7124e1632497c57d1a0d249e1f482c286df18b40ee836f0a1224261f485aa91f31d4c15f44758da211d464a48e784da08545d08d370091235e35986af067a17dc39d48cd9242223c5ee88c710b22da4255824f1ab5232e01480c5093e12942008b250ea6131418780e5096a232c1f5800d03c5232e1f481df001d05260a4888e916b1a0c34388c6910f2d74439486d8d0e095c5cf41c382c6178c0e142a39a820a8a0e1c1c3037e08940ce45dd89fa1772432c8191d7a211a42ec68309561a42429c44900a103a605e80e881eb15e407a44098812110a40ec5871039212e00a8f6890931aac725483d812637c2225c009089520d625c88f88fa704343e9483385ae386228ec63d0a391d9e35a87669043284c230481f9b9e357a40ec68319490cde19b8022896b031c25a4809997e20c2225c269089510de12f84368ff7141c68047d38052384a3e6c25f17111d2613887488b6f1a042db47cb88be3e4a3e4c00d1b391f1e1288d1080ab12ec02a47bf859a2a6a299c01d12110dbe316836e8a3b14cc28e412989ea04a23d1c25118d91e2e4198cd28f031a0c4e9477184c237523b3c20917851d7e2838a1e8e9713ec6824733881e36c21f7c50b16f9096e1f7825a8e5f09c474646e187de30fa366c6ab1c9d1ad61048c9e8d2f174c60e468d8066359a247c7711f01023627e85d3011a14aa029c0530022111433d82dd05b63bc2151c42b07a1099e23e826708f504f6247880a81eb1b4433a405380a6004468b405381ea23dc02980110546328c23e847b027a350c1a483d3147e0eac4ea8aac827b004402988f701ea010c09e86cf08fa01dc15182cf056a1a3209ec13d0d2d1a3642d887f16da211c7728669946a1c32151c0f5056a23dc02980110cea11f423d807707560e9c34686d5069219a427e866d049a0a8c022800f025e14ac2d685930d920cf443e86a390b60a6c3f1875b0f7d19a63bf8aad07d63234334468d802219d4367868c8d2f11f427e85cb0cda14ac022812f001d1a3607a844505ba3bc2334c4030a51178e0ae8cb28b7f102c29444e582fe12863fe848f10b912161e883d3176e10cc22cc3e50d91035e07480ff0229025e15c87fe80a721f404b805301ea328c0088d3f1a860f4a029c09701ea1214437801101ae34fc6a1845900a6123c4024053890a014c4374459812e03d42428bcd05ba1e8a029c2b507a6376c41884ab1b262acc2748f3b0d06299402987e30b7a19a4622845913fd121615a8863115a227c41c8d4b0faa0b7441040d790e621bc27480d705ba0b5443c8ab31f0e16f43418103820621c206bc4e901ae121441a40d78956123c3fe868304a2035a04bc09700222a8a1b4c8831276221a04bc09701ea21d443e844906d20b7443c8873087a08da224c2db088b2f644374053956620f4429880b1ec20c6415c8053095106a61288102829328cc441409790ea21f40a480f50352111443784ab012d111616782db093e0fde4df847c846f306c44741a990ea004433d84a7012e0524008867b08f61d4c6d58ca3147e0e9c4f788e7080e13140728f19144e31da0a4c88110de2f8c07a82db05ba05fa07ac0110cf5025e42d886f056a05fc169887309d2025c43f40d79f021f8c334844516bd025e727887d16da2acc7c18f3b0fc61f74384866912ca1d7c2248c6916121ac417882f3106208dc30881e918020fda021c6750023025c00884b908ca127c23080d700e623cc7c94011808615c4021857d012e010c0a487810d9613942df86c511ea08cc1ad810500221b2c47a86a10b261282008c043012e05243658679056a03d43c084e511ea194436283e50b7e17dc25e883308860ee43e983cd002220c443a8873108e20642748177029606a43998a3889cb1d2c0a44491949211b600582a9094903d60a4809700861b2c36288f501ea362c699842f093a12f42368be109223d742df4491812e010c0a486cb01ea362c47a86c51a6610bc24e846d13b616fc1678abe88db12f44868be1040e1a8a0a4c0430ae20522225c0911971075661081fb17c1049640981248293) (ReplayFast.packedGroup 6 0x131c038806f14860494778814d8af2341a092c23710fa1b345b587ef12f201d67148f8280df23dc02c807103c20534272405980e215dc47b84750cf601d402c825f19460b6c33681250dea0eac1d381d5124204bc470887d0a1a131c269802f026201bc189832708820f4c1bf831711763d94454406f84be01bc05f83fc83ab097c33681fb001e031c15f84d31b5e00bc024828307f9049616d825f09fa028427f812f001e133c26980c7005e0ff41938281043d016603a807111ee15dc33d847503aa0b7c092892100b221f443f8439098e0a843f7897906cd10e62bb867b08ea34fc23e847b014e0eac1d383d308820fac2ea405988ea15dc1c784cf09a6016471e800f09fe0e2c5e3405984da031c042802f009201642f683fd164a06846638aad15690ff64b0830e871f11f423d8085074e3234491412591ee01c42bb867b00ea075416f8475024a07ec1fe84c7099e134c21c800f04da031c042866d08fe0124273839d00960e3c459882b108621644a488a8871f21f4714838e887314241f48b2b0c32313a1c7c67f0ed200bc19e81dd0d660e3c1f643fd9a7e11f40d583a280eb23dc03885770cf611d41328a8b059e376c21c80750dea23841d583a7001e3a2c09d830911b22c9423c849d1a7e0fac1fe83d280eb099427f850100e910e613288f703f62d2c03ac267001e01d459544058b6620ea1d0c00f012a2ba218bc337062e1f7219bc69515f60e142d98e62865f21dc6d3887283f709ac61741e185a633aa0eac0710af2341c222412f88f611f40f083ab087104962ee89d5071632ba046c5ed0a5101c643f832f024a0234097801711ee01c402984d3099e131c778887910ea216c3438b6d10e610f4541887d073a11fc0a480950de227ec004866d0f2e28bc3398d8a811b21fc197812f002e049447b807100a6133c0fd88750ae219d436a808d09422db443b8149073a144a0a4c3d1079e1014221412f90fe23dc197812500e2014c263812f1de20b6c33d8879040a1fc43d3879d10ea0524432887682932d4c43989bd09d20752097c07100a6131c09282050fe21e9c19788f70ae234745dd83a10daa04bc0bf8f6b0a4a205c75e8844825f133c27e85d30d2e19b4293812f02ce12540a4432f925e1112125c70d10b508165ca885a83ab0e7423f8085001e0cbc229412580e223dc4e2814d1de209741678abf024a19b42258f91026237b20a6c08b05aa19ec562814c824b0b3c092867a829b1efc04582d5089639e20a4c205130904f60f1830c80e301c436a814d11ee04f41258e9b02920cdc43e81d5098e1f3443f41d588f611f41d583a703aa10e64df8379894a358424f41d590e6276c0ea433780e226aa125c0710bcd04f60a6807112421b5431988f71776052476b813d098e21fc74d82f910fa12ac52e413d84ca11ec23e82670756024c745802f03b20634184824b046901c60a6807111c2053403888f7066e0de421c84c709a6025423f839d046e207c3f887a7027a221444189bd111104f617c8aaf0d3e351c4de813c8d3f14dc44f443988fa07844df8095094a127c0158d6086f30cdc038814d0c6623dc1328a8b138a0de4595834d11b211e443f88f71656133c263801715161a7c37a8673087210241e6840d199123665c68763826e0aca37ac3cf06ea34c234fc34d130e05c443a8e4910ed0de6545826508f60de4007813702760eac74584150612092e100824a8cc709941a68d3a8a273be4508433790de053403888f7125e1d8c439851310fe131c3b183368a2711ec1d3800f0a2607541948b408a270b6c0eac87f108e21d441888190cc621da038c07110dd06de0b0853080e301c428084ff0cd607540a688f7001e031c37a84cf09a600bc0db807503f613fc280800f018e1bd426784d3005e19ac0428049165215c45dd80a90a26331c5568d4107a501d6063876301220d34024830b01c601d20dbc8f7029a01c427f8501001e031c37a84cf09a600bc26381d50ae62bfc33a82b505a60b742898cc718fa06da289c90d0d3e073c1f641b7998e2ab4298813f1836207c3f88513036e093c418481f903e21d2289c7090a25207e42888768deb11ec23e877f085612920fdc2df165101c647b814d00e20754545866d04d609b40fd84c7151621fc19bc847047721d440c887702ee39220fdc00f08f60dc41bb8bc7093a12f440f8c210ce62ca2038c8f703aa15cc336826d04d62a2c57f8675001e0b7403881e109a6045404a847f06e214a4391869d0d3632820f0c47b08fa0ddc4df84a4829b23dc0a6825f16a627543368b4b066e003c3b480c7057e260c2698e8b005e31340ee83ed064e0c941f1823b0b4d053643781fb05d223dc37a868b0956274c0f085090a16003c3b480c713063a2c72688d9029a2c9448b48d9818e260c26384d3131600bc189898883c307ec37a868b11ee23640f089239a36003a0f0c8f713a607ec37a868b05d207841d389230b5a11ec3b189f491b309b446c49fd840e05ba4face4d098e1f324e9c6f50d1626ae36a892491b31da406389831356134c46c802e9357031c4c1891711962c9447c8ca9005d262e345867f14be259a498c34f005d248e34581e10b5a23e466984c70f9a306a48cc209067523660ee8e9307da082411d47cd8d1633a43ee896512cd1bd647b86f510f91d8e1328bcd05aa)) (q (ReplayFast.packedGroup 6 0x14143358051022e00b421a800f018e18e425a8362822f06b44d781170aa506b60d6802f0aa6003c10ac229094106b64a3822d095505be014800f04da18e2096c67f14be1aba087c051098e014c0b7855f08ea12f4087826b13f200bc26980c5021a085418883010ed20c4c09685f7174e248404087ef12f2348419b86930b5a2fda087c05300a205bc2af84bd08ea33740d686130dd2043c5bd80bf062e18ec1d4800e862f0894293802e835b014c0b78cdd08ea014418b8029018a18ec00781ad06ee1bac3a98b2503c630b20d6c05300a205bc18b8029018a043426987d308ea157c66e84bd098e15342a886330bee065425183d517ce06b426280810fde25e437e887d065e0da218bc55f097a08942ec800f005e0c5c25045d98abe12f40058648897b10c421a854c82df014c73280530d2e3e740b780510d3e0314086800f0bb2159425e45d98bb2264225ec16f00a63e7425e800e8e9f17ec49e469f80a601447ce82810c911a5e02986778aca2012324c4dd1c06186231dc10b021a239a31cc98f0621149e31481dd0b5612846124317845208b42a7416f80a2014c0168eb1086210d42a685670cda2a2c6814133913a210c42c87c31021043e0eb85d10b490146029810f08ea014428385031346031c48b8099094a1d4c01683dd02dd02660638133122d0146029810f0abe149c4fc805100560262028c053021e157c293826b08ea014418b82248af32c9424f4541803e2c8a293c053021e157c293861d0bba153425283b31d81149e087847500a2014c2af822502120d3c0628cdd062e1294136800f06ee1f244ba85271101131642188bb115213ac46641ad8abe27b429481ad0c8a19da25fc75302df13140f180e707d9043e087816f00a6141c282800f018e1294215842f005a00ac02883630aca12d62a982a50cf505be68d816e876f10bc215875e82df01440878f9d0cda18ec007410f80a6043c28185790f9a031c099c54114e9043e0878053076e15642b38133096a09ac006805319ba0c5c66a816f00421d4c50c44b580a60edc2ac85670266043c135805319ba0c5c0178cd513fa31ba1dbc10f10090c5e66e88ca826704cc140c56500a504ce087805100a608940998807018a337414084a506ee32ba099c0c50265089630c89af1282153a099ccdd093e1294592840107d2131400780e504da0ff425a410f80a6192402880531cca043a08bc2330c71043e7ce810f0cda2a2c181849f094a12fc08b800f06ee1e5c119822f0aa9045e34b800e821f003c336869f060612fc252869706ee201a028c053076e157c23a867d00a2268c3a78e65044901461db84750cfa014c2af89a300a200ac01680998c3a27aa028c4750cfa014c2af822504d627e401780c517420c2c188813300a2039c24f40518676339402882db0132045c087422588ea19f4029855f062e003c34f863306ee0b0c252861f017e153c2628225081e101c32c469f893a127c062861906ee003a18bc67d062e2c5400780bf12e118ce23a875300a6157c2a8854d0c3e34b40f180c519ba2c9418645f1875a36922eac3b311d115e64d18052897b0ea440343b780a615e42ea869f076e19f447c8d3f134618cc58d8d1b0ea6003c701837d0802131463f865b03c50ede02985d50d3e12f41db847a897b12f42f8850314ea268a2f8c4bd0bb229d42f8469f922e268c2f8c66d04d617c22eac0530baa19ac2828507001e031c33e8917174224322eac633005a00ac2bc80530aca0eb44f584291016175433e869f001a27bc6d2469f9a7e0e922eac80b00a618cc016802b0aca174c2ee84bf0baa044c34f84a516162bcc440480b8c66014c2b285dd0939201636a86748c67014c319867d134618cc2bc8053100a23e42b2880b062f0c5c407cc6f005d20163198053100a1594405c80707523cc2403c5510a9a08c431c48058cfa014c18b8cd3001e1cec314802e8c67014c31986498a0a141c28186490f9b014c28385051e211efe6a08da48c6718cc0298a8b0cda32bc2b283a90f911e5e31c8c428ed3153c0c781331f4518ce02986330a0a141c2818f110c9312f453a800e8c67014c2b386330cda176465783a90c9215440c482c28bb312f46e7890d097e23cc0eb85d88c67014c2b3866d093a127c3198cae8d3f0b4c5934649921a0ddc24c854d0c9218e234bc8f314d518ce1bb80c50c331544696854c8be3380c23d45798af21b544ac80528bbb10bc215854c8bab12f46e78a8b1985174e2a784330aa115e6029855909f615e4486832307163cc22bcc49f017e1c8c2948e3d1ded0ffe25280c706060ffa296c42b0795149e00a82dd1cf11496135841506120c44100892a887310e4407451389e2162a272c3fd07da3602255c00f094309b44e54453856631ac188444b85be19e2224c1fd12320c3a220c323120e14a221ec67f13c110e6403880b087a20121c2c88710e90c8e29682070a510c5e02c80c50cfa0c040074059805200ac493405391ee016426880531e5611f41ce83ab074e34bc36586cf057e00bc1a9836f0f7619f42fb800f04d638f41918e9b062621cc43a89bb0f4a25e443e869904720e1215fc02b123a0d5449a851a850300ac465423789fe2a3210fc40f0be101c6121818703810166038885300b107860bb8818824b28d45b5406f889219ea02cc05900a6) (ReplayFast.packedGroup 6 0x182c1068dbf08ce2abc148827d00ba21cc0b5833510ea003c0b4887106ca0aac335824d06fa123c1ce844d0a6e14ec642811b148e24121bac26502e50da60088de71516344c09b8c5a82ab20bc0aa8ead106d092618280430d9603341a583350d9e119c7038bcf07ae12942cd85970b421b24105835704910d2e1a88992857f19ac1be4233819a0974167866d145e08cc09b800f06f60afc0c383750e0a36d439c8a8109390afe0cb823118ba32e45a486c884670b3c12e89510ef60aaa066c0430d96033443e41c583f607141a540cd819a010c36786cb046611ac268847b057e0e741b4812f122a0e3c1d3827d103600bc74d800f10e60d4c0ec826b0f760c242fb83130a820fac24e84a70d321f8c3d389bb0e610da61b781fb0697089c0174233819a010c36782330ae20e5c6c480f309aa323406384a51a8214b2119c0cd00861b3c365887910e208cc172c1fb1326089c747423390e616f443a84e9108e0ba443b88e10d0217e411988310696093c2db8819125e381c1bf83891eca27fc4ec8725001e0c84257839f089a046447d42338b7a097c4cc866d10ca1e943cd89791676129c550422789aa18ac1f382e5094a142476040dd822603746de41c580561632066c0430d9e1b2c1198011019a09f433d82dd106221f4113847d014a119c1cb81c4844f033411980110cf60b7402186cf0d9609f4418887d06d207167c3887910ea211c43981c510310336119801100861b3c36580cd08fa26fc1a4812f093e129c1c0822710f90e0627e8d88844f350433d82b510ea21e442d88730d0613a42de89ff06fe119c1e9804b1946017a066c0430d963e34119801100861b3c33d82b506d20334439899910ea21e442d84e90b7a20c414d82270f8d0da6119801100861b3c46a839701e6362425b846700560f9427e8c8d1d0211b43644337860a008428d84911aa6194c703430594da36fc61440cd8466004402186cf002e03342428d41093a12dc22183e518c10bee24587fe8467010c36786cb09a21354119827d10fa21e442d8847106224bc40c82b70faa21cc2b880f2850b0174233427d997e01a416d8a8905b6236c039867a8467134404f42278fc6012c3ce8a7281e723541cb8d89096e333c22183ca81df217c24587fc819b21d443c885b0ffe21dc4388819108e095c03c82bd10ca05dc61e4043924a010a04fc7ff091621c202fc85b0f8e20c2021c04300be34d404f86c518c236ca04fcd3506b2027c79b86c0813f0d64789405f8086027c02f899301de033436040ef8c563a3a066c4d51d1d027e021822701e62af4567883110fa2acc228833d177619e46ac8879056a0b7c04f88730b7a18243e386a3019a00cc0778bb881e708cc021822701e6328c33c423389a2194436042278d8a1b0c63084d71f1103ce0218b53159e2af41f286750022135c35f835b045603cc23084650fda3b62079cdbf096e12543e284430b4e19ac66783cd0d6a081c388404381e600ac01684d50f0a1b143608941085210bc24e84a51b7e010c1ff830305f60c14336822704662b7c5e7833684670b6440a4227870217ac124820b026205ac28689db002e2d1a021c0f309aa010a079c0f3157a18dc6d986c0822f0d6c35f8105094a18041bc40f3957a03cc361835306ae2b3c5b981170cf2276c19b82b5156620c402587cb10fa11842538f7f0951045e1ab81170cda19d433c83370afa09f416f411786a60d5c08b8acf191a17ac33a8679066e15f441082df05060a141138dbe822f0da43368041066d03ce2fb8233045a1b1426880f3022e2f440a34117866e017433c80a900960ad45d289db0cea045c336824d17763a6c2f5887d00e6118425384b7092e110c1e6839d16de0034137830d062621cc34c87e30e121e9c13b89bb1071045e6678c8d0bd6045a19bc67517ca119c1d9833681e70f7407984070cda2eec33a86790bd601cc703827d08cd101e11983dd01e61b142688925199e005c64685eb0292045e03983cd022e1182079c4b901e61a945e88c8708d10f761b48a7b07ae249422543b38cea204c2334369977628ba19bc5eb00e50cbe3148c8e862f189c3be422987d2354a09ec6290b55036e252849d01b6037a087c05300a2043c26b835513021dac3658e65018a0d5426b80290c72097c24f85790ea604f2087c0530aca014408784d509a2014c1978317001609b4063802f07fa0d4c1b78dd30d9608a466c8880865f141c135802f1d1e18c43b4431780a2043c26a8053005e0a06318800f07522d0a087c05100a6085418b8281021d0c5e0298051042a00240638917005e129431783e707ba23d425f421586a635fa087c10f005e014c28380510c5e27aa087c05100a637bc0874117880e110a087c00f021e08946bf802e821f18bc1d9854c80a3014c028810f0a0a141c2818117018a04340b74117842a045c23a80530abe043c28185070a0a19ac0288317099e268c017834d1b050c5e26e8b55001e10c42138435018e23bc2a986390ea6062c12388df0d6a196210ac11708ea014c2af810f0a06141c282866b00a2268c06381ad005a187c5aa83fd04520c5c2a989af04290c5e23c8049050619ea114c541164a25ba053c4fb075e1bd423f867b014e005a08bc0530aca045a0d6c3630c71045e0298051022e10c41d784dc822f014c08785030a0e))) (q (q (ReplayFast.packedGroup 6 0x128624a84971b7e129c250817306ea076c186866b11a2003c189867106fa1f443eb839d12f205ec34c85371161149e268804114d203ec3188aaf0d7208fc35f84d709aa1344230837f07122f9c710800f1c7209ac29387d10ce22f2457288d08a4f3a6c291c79b1d5d08fe25c86a10d4a149c10485ee81f7135c26a802f047e010429184b9092e129c26880fb16e61684131806300920ccc5b888db1b720dfc15a89e30bab3a6c2ea45a18a4612e407d8b73047e3a6c6df84a70b420dfc1c487cb001e09840ac828b056a19c43e885d58f3625e43488e7a8b4308fc2a3c04109a2086a11fc52309723a6c2f584d5096e110c24b8dbf094e135c26880410b420024005802f03ca2dcc2ed837f0f9601cc2ea837f16e61f6c71d87d9047e17642a3423f847e062400a81c1037a0ad409f8ecb095a21f22edc7db00ba16342ecc0830ec9168626b84d5005e148c25c8e9b0bd6135425b8443094e134402080fb16e616841bf838900e6003c2d185d5955e32f42dbc7db1c76005472189ff080d168e4d189f68b43129c3ed858d06670d5c1994597934614ea2c6cb731d3638ec3ec8547002a0f341e9839d0ad2224c2bc864f0ce115e63e887d712f205ec348892c8a8f3a6c5cb8e430dba390207dc04106a603ec361454389de2f846db44c5898a22c229dc3a906f914ae5b7852987960f3400a857e85d725e417545239042135c26a802f0082148c1a983328a47148c3538dcf0656299a291c5eb09ae1354291852707d6373c663844d001d149e1c981468a470e240a344c5915a20e44318d27113d036e602802d07ce036c00785a70fea018c63c8542897f334c24e849f07c602e458a8b36896b030c25244ab89fa0c8a113c62b07ce24fc113448f9a1229942d684a70b46334c24f83e3166d122e25c85db17e9121675f82f483ef169c0fb865888eb0c4c226446386a2118a177c4b916e636fc25383610d2a0bbc0b2850109fe0c4c37c4423818e026423684a5084619640fb820107d9118e1328de71742188c3108386880b26a44bc8ab310fa0da4175868f0809114e280815b0a550bfe17f89330d4d1016468887304ee1012226c26b005e0764747830888972f543524407914e2104510882887ff030c1bc43dd803e11f21ecc6250d82010407d431d89f617745568529063a11021dbc02b02a90ece2918072871f18c4553436992f2118a175c29b10b50a0645288c3104e21a442a83d9107d09a628285d5005d07961a982eb001d03ee25c86d881bb13ec1c88e3d1f3d011e27d8e3d0a520c8c3368733128a32b2022c5dd0a0e233a021c8b7114a16cc46140418086010426888ea8083010c2b280470a061894487854d0a9e0ea41d68135001e0104022846708ca0efc3e2876b135e03fc0f2405f8b7a21ca023c26900861e542b280dd008e18bc0798dc1054a1b22023c0dd008638542b286750d962af474d826916e61e5402f837f07121f2c1bc8465094e03ec023866d09ce0da443c40fb8aca1e5470a8e9b00be1f2c1c48379003e2ab41a58d530a0e24a409a80fb0aa20efc0f2c0ab013d03760218e150aca19d43658abd1d3609a43ca84d509ae1ae402f838901ba003c2838929026a153a06ec5650f2a385474d805f0f96119424b84a706fe03745b9828107ae27144e782d509ce07941b4c38f10f90a0623284a706fe385474d85650f2a0a04335804916e23364497887d0c0a2bd43f14281805e19b430c854f14f601141df81891e41017e15a846108ce12dc025844307a6328c02f887c84d3010c2b28abd0f2a39941348281042a0da4015862f075a37044f58de7168606543358f11001e24bc0d880c701360f3c22f804886d302641a5cf0108c212dc0078443066f0ea41e5428184d2010c73285650cea135426b86bd005e0a0413680c702e60ab67108460803f0d241f58379003e3532134c043121e07ec1b7826d044e003c6da892684cf19cc0398bd10bd508ce0c4855283f3097c781832503f20c3a0aac6c9020a0de425283771685046e01486c9020a0de4252800d0a0a0ddc62140f38c5e1162066c6cf175102ce30d89368123037466040879bae021c36483591aa600bc44b83b7001d021e6eb862f0a8e021c017404380861b2c36780cd016613445e6847d0122024c48a8267138a382c41e802f184e30c43dd8ce5045a2abc74d83371856381c4db887d094e0dfc18988730d321f8c3ce8e5a8167033402186cf0d962714079811b06961bcc05982b505aa19cc6ed823306fe092447884a703ca21f40aa885b10e61f5440c4249976e0522119c0cd0166376c021867305aa1b3c07989c502361bcc618816b1c0e09241e7800b16dd02ce02186cb0d9e033407989c502361bcc618834b0cf60da426b86bd0d7203740598233071201cc00783d709ce165c71c84a703ca21f41bf885b1d5a21ca119c4671c0e09a401e82ac816705a41c483c9001e0174059416988c2119c3e2805d109d03ce5948571072e376c69280f2823703344e280430d9e1b2c08d82d5059e05a41bf838904661f2c23284a703ca21f45b98aaf071f27fc439423386a22a2c132850d027604dc229411b80861b3c36585eb019a271433d807308c20da426a84d70d7a1254017837502d2046c43e4169819a25341198e0682373a6c33d89c50bd601cc23084a716e60d843f187a70f3a) (ReplayFast.packedGroup 6 0x28e0088443197a0f2c051801501520e741dc8ccf001a0fa43c581970f1a0ac42fb81c517321f5c4498e3b02f626ea0e2c2811179068e43088a706323dba0b4c1c5008d055e02384b901f70104079c62d154d0286008846707960f4c02e80a3045211f41dc408788c2021c048c04109a21f6a043c0471b6a18b43e2850b02d101f62ba815680f70d5c7064047810e011c048807b01420e5c1c9807d0346194c28d84911aa502861cb839300fa03cc12e80a10cd903ce0208397072601f41c7838901f603cc55640fb894a03ec06189a316a2003a07dc0f3005d01f63e584b9093e1274507822c80f7021c0238091028e01ec03e40a180822a9c1c7862f0a0a15241bc801f05660414017407b84620044050807b1b7e0594191853109fe1ad437c407b893e03ec03d4231847e13ec050853b1e8501f603e8461096e01040a38047010e1c1404881a30a3612446a980c9042a11ec10d41a380822a9a03ec041010e024403e4087808e0104043837f072e068c45b88bd114a13ac2d7823117563a920d1c087072e0dfc0238091008208c40d184a704722abc1358aa7129a146c3298d5284d72dcc2ea87d10ce23a6c21487f71756181211cc231010e0e24023809100820e3c11c8aa70c5e00bc1bc801f182a2b4a11cc091008208c41c78087047218bc0178c151be508e60208087072e08c40238091071e17ac03983b706b61b220d1c231010e02440d14231810e011c06fc7cb17c9021e23080470122021c00880df1a8212641e5821588560ddc1bc40df812212941cd804701221294020808708c212e46a98d8f0a361b64363408781220854252804108c212e425b80df010e11b455340df801a0fac154842b0ff5021e0488215094a350402384610976003c06f8505075219b41378467168e381c1a580a9010d08561cd84610122011c25c80411b1e37ca07dc51b020a1b22068c3c31559011e023809101a20e241c980fb034636fc22f8f3483470e4c1c48041093a0fac2178aa681f7011c06883930712024402084b9093a32fc1e183ea81a3011c12f84611b7e0c9406880fb008202440178915043503461a9895a80fb23ac10d4047812201f41cb8467008e0344063805d094a350421583cb079a15d400b4047812201f41cb8461008212e40238aa71a6637ca068c397191a346c1d24047872e156c023407d8122010422880d1116e22f445284eb0b5e01f446181a3115e17e411c87bd0c7e10ec10a84a7093a0f5449d87b10f3a1ed210ac68109d629dc4ff87e50f6604c449d41a38082230c45e8215154e17dc317802f018a127c25284a707aa29dc3d6893a80fb0104452883f116e22f42d784eb0972127c0a3849d122e268405f837f07123bdc556865305fe373c6c08413122a10ac6f3830911321fec42a872f067a22bc12785150bf21e644ec8757073e01f207dc355018a2e82068c0d109723a6c2538091008203ec1bf838903460d4421482a304d608c41e1c9150fb508c6020823086a30d446f942a38082024406884b901f617ac03981a3155e117c1c4837f1d3612ec253842904d60f0c0158915086600544258b0b05461292219ce4317321f443cd89790a2a29dc450426b805a00a413580990fc6003c23a8698885322e445f88a710823aa442b41a38082085455386530c5e0b0a07dc0fb0346238470341a38122010447587da81f70344048846701f6068c020809101a212e41e18aa7086610a429443c38082034425c8091046318dc55341a38122034407d805d097201041a981a3154e09941188efa8347034425384b7097200b42218dbf039e0d4c0148e9b034609ac3f186990d220c4c340844d06120c34244800f093222541d382be84d71bb446886708347210442b81a30576254a0d1caaf1d36101c4588647125903ee25c8041154e18bc07d86d9130103ee10a802e81a3024424e804108c2194c553849d08c2194c77b826b15fa379c1bf89a11b9e234435386710b5a148c3e840918082134407d83970436010406888b7012221a434488bd01f6134441f825111aa129c6df84b911863a9418c87e30e121e9c3ed83971c2a119c457804b00ba17e4254827b191a0c8c2ba85390346209a068c0fb072e1344020821b09a201043ed80910082128425c8495094e03ec1cb84d11c2a119c02e8c8d1b1215d406886710fb20b145c540d196e61f443eb897902f6181445c88b1125a03441ce8c27175e003a048c04109a21f6c250837501f6135c26a8091005d0dd61a8837481230e5c233805d092a135c268804106a632340ed8d89175e15d41e18a4d0121128646a80fa81a3226c458885710520344435423f8ab60c72116c4ef15a217bc547854281f7010443d84d709aa03ec017413192021dcc37040fb808203ec35c823f0d7e135c26a84d10c6208b4250837f07120e4c5f381310946129c1558b730baa1f4433882b50fb61edc6dc41319492003c130866d0262280c293c327089912862a3822c8557097c0b9422d808203ec3188aaf045a1ae411f8e9b0bd6135c26a8d2d0d7e17dc2688527094e12dc22182ab06fe0e24039824903b62dcc2db41db892e36fc0ed81e4855712542538aaf047e3a6c25087db1c761f64449858d0a5615e433882b5055619ac1be839d0a6e1e9443e85b910b515e65b987d10af21e6c4bc839d0a2e18141e6801513a1)) (q (ReplayFast.packedGroup 6 0x10400885b501460e5c26a84d7005e188c2688061197e129c6df849700b602b41208157009236e432c8077056a0eec53d8a2f00e205c471d80af116e21a446188551542095c67940af9812266c1b0407b8082134403d87da815b00446df8241072e188c1ab894d0326154c11a83bb03fa196203dc07b0976301c00885b50086002426a84d7005e002c0f28dbf0146117c25383970c46010403080af0a1a247c05640af815e021e043887a815f09040c480af0aa6081c05ec3bb0cb102be0c48015037901862b08060815b0e4c0118241072e02ac056884b07920efc1e382b505c22fac32c8aaf0b5a21ec20380af0ce101ee26a84d7008600bc051807b187502be17587d08147010c2688041045101ee00580110b6a031c663826d06a60c2c2a083ea808736d405183930712010c26b84d509a200440208623001e098429387cb015e12ec6df8241039a055c03d80730cb2301c5a283c71e5102be26a84d707260e2400785271875028e2a380428123059429840718c3615842a9405b86a60aaa021cdb500860e24020801109a2188c007805b097636fc22f8241039a01ec60380710fb501ee1ab818d0469016e02084d10fb6010c7108389001e2f9c02d8e3880e32d14036c0ad01560054170405b8022188c26b84d509a216d40208353089a02fc0ec89190676301c2928073048206340c0865905c20f1c66040439b6a0044021856d191a3622021c01108c2125402d804100c213446df84bb0b6a1354603804310f6016c12084a70c46021c036835700e2061c0238b4915ee07340fe807b037a003c32c866b07820df2036c06d0fb5021e5e483690fa101c6168801500e1020e42582e1015901b6233804b010600541e78b6f199e2ac202dc9a300b5010e00884611b7e090424a8497094e188c26885b500820d4c1ba81cf02e6076c5a2830d046a19ac126859706fa0c4c35a817100c20e7432c83c11c0e119c058804b056a024404388b7107e230c021806c8123228441b88a70d0212a2043cac11125020e20287d1179101b63408c4480b714ec4f4818f001d011e121851e8023011c0208087072e0e4c008809100da098c031808305ca028c05780bd0186016c7628048817b00bc743862b01b636fa057c0870726004403680470122020c07d40a3814617d2041c009097206d404140918022021c1c980470082134426a84d700da098c031802f0c5a020c1998091088e2dc4024849b017a008c5c880a38412081c52740919b7e12540ab8b908107018c25c84ef17c2111c08a80e911e501b6023808707123cf4008c08300da011c02080af0022245423e808f01e50046057808300da011c020815300222a9c1eb862b0b3612d4017401182a60104043808301220dfc1cb80af008e01b417281bf002204d42fb862b005e030c24f84a70492028c00a87da81472e643e887d70f3625e40bd80a30989054e023862d026b02bc0208083154d024602383d90ed6140c31288f11af60242057c08300da12e459f849e8143005465e4091935e08941de85548107134402087db0082021c1cb8091008e135403684d7005e18b41b7839306fe01542238023092e12543e28f7309ce19ac28185ad0d6a081c69181bf00ee020c55986d911a61b0c338833d0fa21f3c3cd87570a2a0a6442640918082134403684b914d101b6023809100da089c0cb406d8082021c1cb809101420e4c1c4837f008e02bc0d5894b001e00442858c31037200740df81a300da1f6c23d8aa70cda11941ce83bf0bee04d4253815302d22e620d1c047010e0e240d5800f186202bc4a580910142010469e81a2837f22f445288c30b7a08b20a9c15305c606fa0dcccfb14d9068e008839707260dfc02a8249004600540e28b990fa21f5c3cd897902f613140dc85f70346012c23284a70147028c2748f950a32052c76e89d10fc220920d1cb990fa226a45598203034620da101cb990fae05ec3e8879b172e2acc2748f950a3203b476e831913a106e62858c050b5a352441b8861091e229a0d5c0af0122011c02080f381e600ba057c041010e02441c480470972127c05780c50172003c4798c310d4e2acc1898c2909721194404804b0e5e2e0a057c0910972127c0438393008e02bc00e8055060902be011848b019102861c4804707b21dac281862511e235ec11283bd015d0246043804707120244050800f09ae1354285802f0c5a1f12050c041008e021c1bf8397071202840d5821b09ae1354268839300aa1194011804b0372092400780150a1600bc61881c51ebe2e645cb85ad0fa21e6c4bc84c51a9220dc43087c7114d06e6043839300aa008c020804706fe0e5c1c480a10356086c26b84d509a201cc1e4857f0b5a081c10181b9045b20fc43488a5118622bc7a58d48837338ec0078893005e06046a481b90f3e0ad44f3421b86de36d20d5c04109a2021c3ed84b9008e0e2426b84d500aa23cc35086b907e9028626b84d50c4a02bc6da800f077a168a043c08711ba02820abc6b51b6d02860438047014206ac79e40a1810e010410d4087810e11840ab80a1045a245432f847c845b01040508229850a1f6a050c0a11c0d05a63e887d712f205ec262853709d2028e45188610fc2229a050c08708c2055c02383d9097212dc6df804108ce05a40088381032e110c0518d3d0141065e01583e71aa5) (q (ReplayFast.packedGroup 6 0x43c02980451a7e350c038802b0142007c569837880e3010c36780110122043c74d807110dd02862b28336813b010c04d8045013901c65b9887710b621cc2758070813b1b241ac802b0022014c08d81548137026c021801100a6012402289b3005d026e04880430022014c02480450d9e00bc69f8d430be1024602280430d961b1404d81050122004402988f50c4a2a1c60a87bf0949026e008804300a6011436589b3009200ba048c0110086014c02288f50d96151433a408f818a0de2043c4fb0aae1532041c5870322207203dce090ed5016e05b82f480930114008804300a6043c6bf8631045624dc47a807b0092140c02d8e930b56156447c84030bea11f424f801d1a990126021804500f6004402980290c62043c6bf822f009200b41ee407b808a0044021805300f6159402d407b805a004402180530c6201146bf822f0052043c3a588f5126e3a6c5b983570aca08942738f3310de01c643e884704ae040a036c4a5042a11ea021c04310f5018618980ec808712340214055802a070a024c00b0a0a15541bb8d52808b010c2688c128087004443740418ad208ca008c0711b7e0044021861509762c546028793008a1ab40208061001e2cdc131806300920424364404180e236fc00880430c2a12ec58a8c050f260154022804100f60184007806d011e11f2036c6c901fe0d646aa87db00ba01b2030c04300820044030805500e218546df84bb162a00bc21f83e703ed01ee0088615044e3a3c3644071808623c402a80450022185425f802e80ab0114020801100c2010c35686150b6a00a41b7827300b601c425384bb1b7e2c5408980550f2614cc0e882410c2e19ac27e84990cb2003c364833d010601ec0318049013633e46dc82b510f619c43e787570b1101ee19a820b027e01ec0b5408388f611f41dd898c80f71f6c02e8d230f5e01dc15a807b0ce220fc43484ad118501ee55987d10f9e25e43ab829910ae20b4532884480e3011424f804306de00a4763405b805200b43b585030449011602180111b6a01146df84950a65015658a8bec808b0044022838909ae134402180410fb6111c02a8995001d0116008804308c236fc24a85331b69010e022804300820044030805b1b7e12dc03883970712117c79a807b04ba2a340ab81ff0106186c32986210a1a0d2470587628107004413986c90cb2305421f802e80f7010c02080830086011402d8dbf096e01c41c4845f1e6a010400885b500c201ec32986230c4212941a4857b13ca0ad443e82ef0fc61bb478e407b8086011402d8dbf096e01c41c4845f1e6a1164021804500b636fc25b80710712117c79a80410022018403d8c150d9101ee1c4801f06f2117c6df84bb02262a3c01780ab02ae09041e3865880e3016c6df84bb008a0104008806100e217b4048407180f601140218041002201840438a8d00e2186c3118621005e0d64362864b079634ac667407184ba004413986c906b200bc038894d00c6370407d82a50ddd01c60388d52810f010402288db01b501ee02288db00b636fc0218041018e004202dc041008a32fc021849d01a21182022c05b07120e5c02180110b6a010402287cb00f6194c3118621093a12941a4857b094e00bc04380a1182a003c04e80f31446060c159409d802a02aa03dc05b0082010c03d80f304e61b2460a811480f7016c04e84bb094e01143e58389072e010c02080110b6a1b2460a811300f60324774407b87ca007c03d409d80b6284c022c05b0086004402286530c461884161404580b60e4c0208011008601846f38045097636fc22f80af0146379c00885b5022e0d4c01789151616027413684490845045e6f3867d0f760272022c0431bce0ba402d839706fe010400885b500c2127448b8aad0856011421f89150fb60f4400a8e5510f6234433887d10f363d62050c3ff005d016e050805b0086004402080f3022e1b24310802f1a561f6a08bc0a101e6016c020804306b204561e1802e81f7062c6e040f38082036e0218082814311846df84bb0082004403080a10bda114c19180ad850a13da050c461094e016c0218041002201842da80ad179a036c01783590d921b1430d864b0142021a06dc43f07a6032600a8086815b118425380ad00b6010c020801100c216d40648621010e00541e9864b022e1b12064c461094e02b402d80430082004403085b5019200ac1db808712ee005406d810501d3085425240db802211846df80410b6a129c0568087048a2acc02d80610f760ee40068467033a012c0e081bd10f60ad409f8c0906c21f8c38482790fb10326008802f00e20a146a940ad808602b4020801100c2160c2308531138236fc25b815b09fe108c00740c788c6020a056c0430082004403080ad018a0d5405784a50d8a085432583ca815b010c008804100c2016c0568dbf08c6129c2da802f122a1f6471d872f10f63024338897b036502be1aa86c8815b127424f80c5005e01c621f852c80b701040088043005a00a431184610976016c139807100161dfc1bc8e81014701ec041c12f0fb501ee089808280e3016c23084b7097600a40168043008200440308d5307d60dec22080410022018431184610052010c02d8d530976032410a8273094e16d40438977012a257c3ed405b8022010c31183530d91010e02084d10fb6010c03d806304c6) (ReplayFast.packedGroup 6 0x64a051c46700962f3c068887310ee20c42d980da8137268c283866b00f600442ff82d310fa329c10d80c30016131c08681df0c721f2c23084a7013621fa024c04905ba028a028c1b3136101260a38053033201244758deb09a637e2024c01100a2029c4e280f5156601ec0b8887d06ce1f8c3ad8847009220c20ccc07b014e0044028821b10e621f443b84eb0b66282c40087fd0ff206a4401414780f6014c00886768017002c01583fe814f329c02940918cd609840fb407b80f6111403d80530022014466c892f0332290c03d80530aca23ac05380908227014477840df876a2d0a03dc07b0163037c0a3407b828e12e443b8a4310f2004443f80b110e213241bf8e21017e087c03d40b1897221dc521887900c620c401e846108ca20641108e210096019c0628113043e02c4439884702961e843c740b1811602c2110c4b9019502c616a867b079202c210dc0110435087e1cc87231ba1086e43b868510fd007e36289b3003e39a210ac30f07fa078a107c4391021082e26c8d70840f003400589c3074e0b4c23d847f02160e8204bc0971061080e0c2895483ef09741318e0302a901d603a887c83cb121c44741df97fe268a076c0ed108d06ce2b283af11d610d40d9415582aa1532032c06509bd059e280816683b713f42e58bbc827313941fe81391959076627e81fb13aa2f1c1368391001d075606e8bc6825f00ac09741d184be0c3a099c7e30fba1d6c4b286b70265041612f81d1121e04120e8c25f03ba0ff4184834d137e0744144802d04be19b423f850903a9074612f83fd007e2d2c0fd800e820b097c0ec828705120cb4184830f020a074401741d984be0b3c0ed832d03be0a343368509001e39c401f830b03b20d7c01741d9805607641b141db86120c3c0e08105137e00bc0ecc4d908f9074626786f30ea9073e36086c315723c120e6c327050604520e2c34d18a9070e1cb8b3083830c3c184810506c506fe16e85fe837312ec02941b783be25fa03ec39700f906d61d48389079506ce23f815d08f506ae70a81a38ea220320cec4bd0c31065e2ae84fb16ed02e605c84a283272bdc0de418b8316158c28187e883233c8c71384a2831f0b345e2418d8bee15440b88956820300545e6808b1462040469c418789b6136401741838d5e0884359412f805a0d8a04ec46108ca1034464406380c60272050c4ff0cd9027619486a5002212e402840638652018c16d8c9d021d018e194810f0972273403182d908220282031c6cb10fe043c0978871099212e44e686cb10fe0ca45f2814700c601ac206809d11e6028411d8182825f005c25c89cd0d9621fc368832908c21194206806b0292028447982cf108e04bc263823a82930ebc2b288eb171e05220c1c2cf108d06064e4860f083a14f20b5c67913ae19ea0b4c47b08fe134c26789bf005e27ec1fe4115822a119a0aec479021618620adc4bd0fce18620aacd9b0aa1054e4a78c1f011237e209ac39108d21ad4297411b89a611ea08ac40b08c9021e0438abb10fd03fe008887e810f1b7c04382db013d021e36f82cf00de26b433f8ca305b60ad42af8a3d11d60ebc4a78c8b087e192c2a9810b1de626bc15580870236216a043c115010e157c34883610b5a1ba4281861315ce03fa08dc6ab01ea19fc3ee897912ca26d474486ab01ea19fc4388bd7108d0456671855f12d6045208bcb6110ad0456253806f0abe11942308dc900c6003c081c50506e227ca037c55f00dd03fe2818f3e81f70cf418480f5878a216a076cb93146e0a72043c9ad010e05745fb855f0bc60b6c27d894304c219143808f190e1e2202043c55f139e03b42af838b075229e404340f3878a2e4a043c4fb13e2021a076c4fb1e85036e3e3885a81a32e8469b830a81930324263847d00ee03447c184a71855034606887e2819319fc064804b08ca129c04d40c98d9a2dac3f8870910fa2acc41882770632216a01ec57d0cf6341c169803d01920e5c06d40d18eb6034206dc57d124a1184564869b036d03260a3857d1a0e25ac33d82d3124a03d406d847f08fa0e7426383930d962f9406484d3179e2f9c076887f040a1fc43d380fb0d0e03ca07dc86710c226f443140f3878a21d44398a8310f103b62f48dcf133e0e0a06dc57d0cf60b4c4b58d0717ca12e4615810b0de10346125884681932f9425c8bfc807b322c4a7803d17c9031e35a8dd8815f004426e40138022004a055c2c704aa3462051c5ff00a5028612f8289196a01ac6c3409d99ba39946f7409b96d627747c1409180220242038c87b10fa11cc00886d7097201c441a4091899e0ebc403407b8e9a21ca038c44b028d012604b8296808b174459686568087206416487fe803f18c4360401180220114024804300a6043c00f876b0c4a01c45d8809b00f6355423e8090813700441d680528123010c038801100a6156400f86250a06153c02480911a06243a048c011008624bc44040718022010c0878049008a014c00f876b0c4a02440598071181a140c2b2854f093e1d4c47c8c190b4901c6281807b07ce2c6c1078316803f0114021801100a602cc048810f003e156427d831d0cda127425287430022010c0298091003e156418e84fb008a12742528753043e02e42df8022803f00440218053008a23ac021801100a62e8c04e86bb0122010c367809b0022))))) (q (q (q (ReplayFast.packedGroup 6 0x44345863d0d2a129c68483fb0b5a13e458387611352094413882e9154a09ec15a82c701a62e6c37387030dfe1c8438b8745020a115c0278789027e0cf400c8eb91db6066c5118ad918ce22ca00cc3410686006402d413f87e61e0411a8018824307a41f941118d060c6412882f30f4608640f440b583ea37dc0904031806203fa03ac2f105ea03c45fd4031847e1d844bc8683063209445878d090d2a16b41fd84a70062143c03a813f03ea2ad40ed87030e52000c0cf8151023a04447104075847e00c42b583191352277c552403190e625e468483310d060c6434a84a700ea26a412881f112f234242d6868306321a54253819b09c216041fd8b0f0ec209440a285110e061b9c3a287211ace02d424f84c70472211c6188031016e00941a181c907e508e619f886d07e600ec11c4241857219a45ac423f8d561a2c4d5800280eb1aac4bc868b04e20ba403a423983d208d601280b68467012c13d813f138e14c427e87ca8243144409042319b7e05cc1fb8ba0845b0e246768466842b3bdc5f384a2840b0974487400991d6253c08580088027156c00940b981ce038c05c83e91e7101ce36a80730ce907f676084a30c6a05920efc26508ce0f4c5e7843f01a20304498413580d204d20e9c05d08c907367458308815315c41cb867b0152119a0ddc5050a0e3b620b4c51d1165059e1328b4b151630c47868ec10182128c608802f1af62a420b2c16507fa127c251842d005d0596062891a82871a142fd814282b32f3c06840db9062056443d850109fe11842338b310096017401f804102ca036c2b8853081b719ac2d686b5081e1c8c011887d03fa0c3c06d416582b221ec27f850108ce0174020803f08c2129c598883109fa19ac09f85210cf60b7c0b08ac910fa0cec256821510b5056628084ff072e119c02e8664826b04d40b2897d08ce0a241c887b6826b0a2c09a828e828f132407f410580ae000434640fb872e15c41e983cf084a059a079c01110fe03cc42389cf138a15c42bb81df1ead03ce0298875002221fc14881470fe21d6c3d380fb10e209f44cc8193103205dc079885b04be19b427381590aee19ec0e68169073a14fc43b83810209056643a8bb51471051e008887f028e018c1024147802221fc029887d0cfe08cc11840fb80a603ec46d82fa81f71e741488875002221fc029837f01f6129c22f84b910fa132433f8397071221cc7ab87b704661fbc4bc869506260a3409f895c81f721d40298cbf0e321d6c148801110fe1ffc03c83930712008c23287b71db203ec0ac885b045a3d9c14f82871962064c0b8820100e606ea07dc25f052200441c9832701f602fc0a3830a81f7097c148832700462fbc3b881d30ffe20640c980fb00f2296a119c2a116d61acc46b833d09660f8c2e784b70946066c7604231978221fa116c2b505b63d9c3ff41358cd604d43db40ed8a0203b2114c8bf0e9e22e2105c1fd061906c63cd89790a2a1a441bf8d0a81370b5c04d419d8d9e1f7c10581b08267093c0a58133020d037e14a878881273b0479c401f8d9e007c21381ce811315841d78a1d129e024c6fc80df1da1021623f847b011202140ce42279392183c62842258aba004a110c2bb049e03da0c2c503030905ae2b2805082cf0e5c2048443138214c4010816681db13fc76c40c781da031c649414d85a605aa064ca43029a0e5402080c8843f09f402941f78d9a1a1c3558eb7097219bc2498be50ffa019c4798e348293266400b814883bf1bcc03d41c586e633c20dbc0111d6d04061688100831f14142838e70831b1a2c0c6416f94463c9a079c29101e5040e0068102812b02540b740c184ca071205dc25d031d003e05d800e812b0304007405d80ba003a01fc03f001d00c6018800e8013002404a41b5995e27520d9c573070106c60c38963005d06a62b88bc6834f15c41c041998e561fe20c9c7ff10320af4423418d9ec62174437413d8cb604f20c2c3d71862003a0a0c32f0281060645a8b4d10d505d60c08175021d060643d847302eb2fcc05f85d71b7e128c1f48599195e0c3c712897c828f00441fe81b71e3d0506017862713d501de03b8cf48267093c27482b71495041e0bb87350eb21e943f781a701ee05d40c0814081fb004452940ef81da0cac4858ac90d4103b635284c31625021604289a2818715941d7818d1361029e01e8804814736fc23084651c420e4c464409b80d203f204cc00b163d025e4288315142101266fc85528083025c423400b8092159c03d80110cea010400586d50c3e187404c400b8082159c33a807b002217fc36a864b001606c42a583d08017159c02480410cea01ec00886d50c9606d40d9864d1bf206fc6538551013619b4005800f1c0e0efc6f1409b8ace0124020867500f600442ff86d50c9606d46fc82d3037e21f42fb8ca70436131c0868107055a129c04d8e6502dd026e07a81331f05010602485ff05a60ad403d8ca70ace19d40df80110082026c04c80510a9e15340b88185035e0ea400780110cea01ec43e86d501460eec32c85ad17d2246458883ed014e0a6c07740a781ea1f8c3ad80ec8147003c66f846681370eb42a981b107a210fc36a4099813600ba020c0490ace19d42ff82d3056a329c0df807b002200b40c480411bd6361433589a310fa1b545aa824301320d740518235077e) (ReplayFast.packedGroup 6 0x340c2e940a9815203ea047c5050a7502063c188e480e301ac07680d90045016608589fa809f013c27886850bfa11dc35787f10fde1e9c37e853708321ee2027c6850bfa0164512804f0f661bf43f287bd08de1a42027c04f00e203e4385872d11ca1a142fe87b90a2602043f187e50f4e1bb43e08a0d0ce219041498123034a05f2040cafb0d2203540f583f1120501663f787f312f21f0402c869080e31a142fe86b1087a1fcc3e0805989c618fa027c4f10d0a17f402787f3188e084c10c80f11d45013e2fe87c102f619041088a0c8057099405c802e8053058c16580ad1969004e01480c50056003402c801304be18e408684a506f619b2009c0590056003406280130d1612e403d86eb093e08541ef807101e6373c2f286a680270164015800d002603140148011009e038c263810d0fa618e433580810fde25e404780999242129c02d887c8103004443f892110ee0a845d98081013206542af897281c700a40628059009e01b4009802b001a127c25280e9094e0dec545887d0022248402d87dd12ca033c008887f05422ecc005855f02a901b6595806c809f01640628029009e2cac074811a80b300ac02c83e90a121bac6df81d709020824616404f805600340628029009e099405cc34f0c71013e0088921002600ac00680c500523a3443d80b90c72043424f84a7009e302205cc011002600ac067887b1812248405c860d124202041508bb30bee19ac1d48b7481731fbc4bc805b094e33da047c21508c1016e198869080570314047849f097229b40088caf174200ac0eb805b06260cf4253887f159621f433f86950fba259404ac0cf0d65023e0158caf021a042c0b980b90dd500ae657802b011e04340b980c50559004e071801301ee025205cc0c506162e841f183010172008a07bc0f702ea041647e819b03ae36fa07bc39109fe00340718013018a00a431c825f01ee03cc53640f78646089407b40f3801a00a46df81e30dd611a461683df1b9e34da071c0c5005238f40798dbf14da1bac086810508d202541ef83e90046078c0718c2c812b38f40da8094820b0e440da8e2081e703140798391195e06d460a8ba081e738f406280f3174219ac12f83230ae603de095852f0412082a079c10d0ae203ca009c01308ce03140868a6d02120ecc60a839102ea32bc2298f3880270314086849f14da117c00980f380560c8c25584ff011d03c61d887bc81a703cc067c14710e102de0c68690816b15a42818140807314142838d6c806f054c1d7876f193211fa013c76104ae23b45ac833f0e1a30e407b842100fe009c01c80370e8a1e2456b82f703d61c7201dc7b700d200ea042c569075e0212028c4fb00a102b62ef8b18814f0e5c076846681071bdc0b08ac880eb1404056405b805200ac0e681c080af33dc511404f8662295a022c5a50cae0114111824680770e2423340359db21192019c503186500c62be80a6804b05941f48cae800f09c4008817f0066067c003876112f21a0c18c82511a121a540fa83fb0dce02d4390878900620094000811d090900ce4bc86428063001c3b083f3023a009600389791a1207d434183190d2a0fec38187450dfe1c9c37387210ec209440a88a071ace00ec05b802501e20482003c9a904a20c6413d804f0ec225e43418d090d2a0fec06980070a1e00d401886e70b921c843c4858500e900c64d48251063209ec4bc86830d2a11744d48251063209ec341876112f234240f682f500660f6c078869501a62a9401882c7177100c6018888b00b625e468485ad000e00c42dd88b7009b13f420f40359352094418c827b12f21a0c34a80d3094e34240258aa500621d8422b803500ae07b41ed82f501e202dc38f87150099015e01a845701a6129c1fd804b0dce1c5c026c057058e113a00cced11e71001e4d48251063209ec4bc86830d2a034c5528031000e115c01a801900ae0b1c43d401992f21a0c18c86951a120fec008876104a21c4c38b871b0dce13840f683db11520bd41a180b6800f26a4128831904f625e4341869501a634241fd8aa500621e2400382c7009a229427687a8800f1a0c128878912f23424198858113520c6413d869501a60fec02d8aa5009e0044018876104e2020c45288a90b921fdc0f683db1736062c17a889f006613d427986e5000e1c843a28018810725e434183190d2a034c68483fb0ec20944270845b0dce1c0c39087170e8a041409f8d6680b7013c18c89a904a209ec4bc86830d161a54253804b08ca2bba027c01104e234a4027805b12f234242de868306321a5427c8b070ec2033a027c2e904e225e401880111a1216b42de868306321a54253804f08a226a412888a51c660894119844e809f25e401881110022222c041873d0e361a0c1b688c506321a546848761135209443a4814504f6115c027813f0f120064179411192f2004468485bd0d0613e418c8b070d2a1d8402d81c9111e1d24067c145019e1e8c088811d18a61d020a2c9791a1216f434183190d2a0fec27c8b070ec209443738703016a1c8439487450f120544088803b0289072602d89791a1216f434183190d2a0fec27c8b070ec226a4128836d01061c0c38d873d0e52044409f8277058a05440008145823a3b3a09fc9790d060db418c86951a121d841288457009e1e2405b80f1027d016e4bc86830632)) (q (ReplayFast.packedGroup 6 0x21fa00bc00b00dd00360878017001a13fc1c8801d0152343c0d4401d802e0e442338b3109fe337467640179c7a005c7388534802f0074657800b001e01b479c8ed900ba00f400880a30bce005c2f08092803b38f401f8534802701ec43e400b80260094005810d021d004e04a855f0cf601b4087800b004a025400e8a4310fa157c00780130206118404c88730fc6206443b88310f3a0bb2009c06d0016009416f810f0026003c2af801d1cca00b40178df91d820de464d8b54805b00b4056866b0a0a3b040d64095801e01de008806380f619da012c063003f21f400880870ced002e2b38675003e043c00780110026002c36a80dd09f632443368269195d007e007807a803b157c30d80b30d9e1f7c0e7801f0caa033432e8431035e154a007c10f03f6003c760801c801f0414012801d16960c1c67b8c7f11e616b400780950bee21f425380cf1ad203fa00ec095004a030400e8595061a082435a8461071a2aa200ec1fb004a025406080af11f9003e04a802503f6007403b800f018101de1c48b30803b00740fd8095004a01dc0118115013a0294060ccaf0b3a3cc2052c1fb003a01dc0118115013a0f846cc409d807e2d2c28483e1166501de012801d03ae01dc04e8ba080ef009400e80a503ae07ec17e8076814b075c184809d91fa32ba00ec095004a16442ca85930ece19b466e8f31061a00744798b15013a02941d380f0814b0dc424b847a813b11842328371179e11fc23d80a501b63aaa00ec01d18fe027204ac0250e760254057c1dd03ae004c11e8dbf005e10b46088ec3060e2d2a04ac0250e7601dc3358909195d01de5a58ec106210096012830303f62d2c760402580da00440098363004a08ac0e8832707c63662012c1fb0026004419e806d025e0d8c6268095093e128c1f48f3103a6140c0fd8025002600440368077015d0256008887f03f6009443e867f00da129c6df87931e6204e428183130d6a1a545c887dd092a259435980cf08fa0e8c03bc07705be294a036c265021e004443f806d1696059c0c289d5097203047ab406d81ce376c16a82cf00f60994087866d0146007411680950a0213ec29a85711d82056406c834d00d9025608780a3003a039c16a82cf01fa33442338119012a15dc133411980f621f400880e7021e0b3c16a80a3003a03f4668821b04ca19b423284a700b61f943d9846706fe04ec09b8e6502320cc40f384e710fe004c174831102e60acc1848c6b08f60c4c1008915073a105401785f7041a04b426684cb11ca1cfc0e3858b11562764450409580f621f400880e7021e0b3c16a80a3003a03f4668821b08ca129c02d87dd12ca376c43f833d1d160a9c5c7847d012903f607382cf05aa043c051801d045a376c132866d00261434760856517420d34153802f1e72304422f8d2481cf01ec07e409781ce0cea03fc1b1012d013665485a90b4a070421781cc804f172c0264001932e095c013800100fd048e0348ec88243095437140938aea024a08ec05d1db20b9a08dccf70069044e27482270389015616b857500a904462ba8380814f0ebc241407d8a0201f2012c0ef0972009465781fc802f005c2b88b29072e03641e782df074e029c70e40fb832203ea012c4b9004a1a740cd40fb87d2140c669846916f20dc409e802e81b718b40c3409382c21bda03bc207195e15f433a86d5029a06cc0fd811b067204bc565802f1b8e090c0ee8f510afa05b43b381bd0cb20f041e38ea708cd01be138805110de21d40378abd0aee21fc07d8871012601dc49782070192036c253811108c2119461581fb1d4e398459583bb162a379203bc06f01f621c443a8093108e2af403b40db84e2014443785770126036c423824f0d162af452982b510fe19fc16f8207019232bc08981fb02360cf40978acb17ae00bc4bc81dd0d2a0c4c7a8411b82b208c42324113908e093c43f867f00a221bc13888770226016a06dc39701b63622089c87f0fba25e44b28bd710a20cf426382311855024e028886f157a21fc3458a5304e2053416a8ddb02fe216c04988770222044c4bc80968227099455e887f0cfe15dc138868b00b62a7c1cb85ad08ce2cc46928e3d0dee2f3c01581a107f9044625380ca81f71a2c0378abd14a603ec16a82fa81f701bc55e884700ee24bc17d40978f4a1fbc04b407790ea21fc001885b0cfe2064037863d00a221bc1388077022621cc07d831f0221044e2b581d880ef206443a8177056e21fc43b823b152e131c06787ab08fa1d7403b4111856e04ca037c0ff0d161aac2f38f5680a30044228805308a20144345869680a30144228806f022501460288451125e014c005850302d62202028c45100a2304a060c26502ce004c5a581b91b7e371c6188b1503ae3b042d380c11cd5024e1328577139e053400b81df1696059c618845f1da2024a028c57100a2014a086ce6509f615640ea402589722dfc05f8025177d042e4758109875e056a083c48910e1026e162810680cb005416b8cbf00ca026a083c14b12d903ee0a5824f056e09d44b489a90b8e041a07bc3450e6d03ce27d8a8a81e30afc65740ed983e23ac4a785610c3a0572074c77511c9038e5118ed1197103661cb83cf07a610946678d8881530b6c09a403d807a290c07d80a9002d020e2ba88d503861c8c04140b989821192056c02d0cda) (q (ReplayFast.packedGroup 6 0x1e24025809306ca034400c40338cce026c0198a1a809312dc2e7809c8067052c094895d01560dac36d401b8026171c34981f30a2d000e008887f015220c40198059000602cc00d88a1091222442b4809f129e042c0578b028037004c0378671095e1f443e784b112f2259427c860300361e1c03c88768007004c02c8033106202a400186710fa21f3c4bc896509f2016c040886100e6180c00986710f9e25943e8897900ce32bc04f81830d66235c19e8ec106160c4c52a8693095e16b447180eb0091027e26388eb1ca10206009805b106200cc02c86710fa225e427c80030b7a171434983210dfe1ddc33887d10f3625e42e280a908a2019c56d8f551aad016e01a8013106200cc02c86710fa225e427c863d0152114474d805b00e612bc37f8777010201f445040818ce21f443cd80a302962b6a02cc0330ce21f443e7879b0dfa25940318081006a027c02c4081806a00cc70786710fa21e6c37e87cf12ca018c05480671ea9018e01a88a70c7a22e473d80630286289462382190836096c07c80808167027c08340499636203a019c879015200cc0248106816312ec0504049806a00dc01740398ac603b447583af129e00e40248b2a806719c43e88979020e004c01980ed129e016c057c18f08a902b60098112815311cc01e40a7806a35f203dc07b11ed029600986110439024e05f8b150125004e01a801280bb140c02e85690211028659580a0814719c43e789650fa21bf4411868502863224301813080bb017405380b5137e25c46b640a196420e1c24f409f8ad2140c0854021937e39c401084368117022c03b8b2a811f05e406f408b855e022c0b889b90905020e5e68444806b00d401e40798dfa1e6c03c8a04806b00d423940798dc2050a030c3af18e5015e39e86fa8097094c0904035802221fc01e807900a200d425c882108ca012c02b866103ee1a1c2e6882f00c21a9a02bc08f020e01e40288035133a2cac26384b908c20e2423288210d662dac19e816f00ae020c61884791c1a002a047c1070972119401a8079093e3a0469e8bce8107243c511806787d2023a01ac03500f212e406589a108ca373c0338082806b12e407780350b9a1a9c6e7809d87c635da049c093018a371a03cc09d00f22f84260832907c63c8c05c409d813a01e625c801100f21a9c2e68035018d01e600884b908ca12e403c4095837603b203cc06b012a01e2041c083134a1a9a04ac0951399027619480b081332d2c7c5828c812b1a944d28034811f0e240474093817e1db41f78ec0802b044400a407d8f9e25943eb87c10fa21bf43cd84510bf61a145498a25098e03e44758e5109d616bc28a8143127a105c480821901d1005670a807d002a027a041c0350d4900562ba8e15002a036203fc169118101f603e85350aea362427f8e7108fa131c041839708c2129c00980ff05f21abc3f7897904fe21f2005ca2300163dc2015c265151638f403f83fd00562cac1d58706810f28b411b80e280ff0284760407b806e111203ccf231e5e118201bc561006d01260c4804880ef0abc11780ba806f2f4c01b404f8b62013a039c68b00262c3a037c68b00261b72036c1b70541007601d801c806f021401b4063802608a2012c02511ed00a62b68028804300840fc402f8b1e00ba02ec50704050166604802e805b2ce4016405180a22e6c41882c70ffe0404083405389fe1404768400b80160472028c00b1d19011e0058b0c8083002c488403f801606aa01ec00b10f500d600586d68063002c369402f8016230a016c00b114900960058101034500360068cbe803f002c160887a802f0dfc6774013802221f433f887e801f07741a68046801b236c20581231a1a20cc1938dac8017004c438800f0ffe005c4238079001a033c418800b10b6090407f400f925e003a009c011001a002c42d817f003e004c018401f80a6005c00680130016216c423887f02fe24bc020868701ea2acc061850300c5005e4e2800e80270044005885b001a05fc521887d00a221bc4e28017037e21fc0058a4310fa03240094017948621f4006806f1061004e006800b10b6033c0cc80131729003e008800f001b005c43a800d0436002c42d801100f621fc4cc8a53056a0b3c42380f504ae21dc30381e112ad003600b8053005e005c00f8999005a009400f8999032600b400b800b10b6290c06386cb10fe03d4343800d1091009643e8011019e002c42d8683004900b64cc801f002e002c42d81a7005e211c0c9801d005a290c55e887f030203d45a58b53006a3e2c6df84670ba207fc01f87f10eb600f443a403f8aee002c42d8b6b15aa131c2fb80bd08f500f612b8913103100be0d38999002e1bca016c01f005a00763db8a3f074e0072016cb5302362d2c7c58467097200b40ab801100e500b60058dab18ed009643f800b01ea064c012400d946a0032012c1250019007e00b821e803b016423f4017802e007c5218cd90291005e4388cd908d6220400b80110016336403b85031b9219b43db801d097219da00ec3e90dd603ea00bca43010e21f2009c0070fdd003e0058ef0801b002c42d884704ae320c3868c0310e1002e0078013002e003400580d3106100360068873021e003c006801d148621f4198819d10fe002c557821b004a01fc43b4025801621d200ec00f00260044006800b070a) (ReplayFast.packedGroup 5 0x447584c7133a2eca00ec01d11ee00041d7801d0a060144004887f10b619c43e887cf12f225943ab80b50fd602f202ac08500b9014602880090ce21f444bc80b510e602dc2de80aa80a3002400086710fa225e405a84a7008e21fc43b8003000232fc03e8a7c808f08140014039945a000a01bc00304ba3804336401d8006000428180671c390026004807b000100260838003000238540288095006e00740048039008d01460008089020d00060088000806b19c44bd80a2800301bc43f8035020e01b433887cf0eae000424680508003000c0008055088901162b6804480db000400a80350ce21f3c4b2806d098e020a00ac4fd0029014644281e501c100d60058000802b2a34001400b80060e5c46a8535004e01c425380748003041c235800b002a003c0258079014a19c43e887cf12ca1d5c04b8b090926000200ac85b10ea21cc00a887e804f12dc4d040158ce21f444bc831b0f9e25943eb817b011d002e33887d702f6000c3328875011621ca003c271000700f4418806f00a2000c00580270ce21f44003885b10f225e43e7875712ca0044079887f108e00d406280c88017004401e806f004e21fc028800b106221e433887d10f9e25e44b2809d015e01cc266809f19ae211a005c0a9088a014400180a9002a235429a80e519da33440054015804e014400a80028153041c43f8051179a131c0138bb50151032604e8073013f027c47285c1120502b62e1864103de0062013c0270079023e4bc8643161202b2013c0510022009a046c34f18e101d62d680c6804f009c03d808f1c2a009e01e8473007a21fc083808f0ce21f3c4b28027072e15b429a807516621e4423e84c7103d01d603a8b310119023e001803c8027004c0474035802603da017c035005d00060098000818f004c52b40b7802602da062c0130441030e0098226818300d410740bf806a3d5a05ec035022d02e60098512816b004c3bc40b380261ee2057c03512cd02ae01a8aee8153004c4d340a5806a3a7a051c0131cad027e0098602813b004c27c409b80261e2204bc0130d61020601a88b8806300d40184079806a215a037c03510f9016e01a888c80b300d445f404b806a231a019c035113500660098692801f00d4435400390e6004401a8003001e3d5c43f400f800621d4054887f106200d443e81070032114400740198ce21f444bc8072801f004c01a86710fa225e4274879b00360dcc38187450dfe1c543e7875712ca1f5c0bd80ad04421bec00380a5135213344d386b310a221dc42d88470bee0cf40e588d704ca006401988190126003c1858ba1012e028200cc013006a001c42d884704ca)))) (q (q (ReplayFast.packedGroup 4 0x8e02f833110f20004007803100760124049803900460c2c01a84bb01ad0156018803b0092024c01c802307fa02c2010c0310cd9000e010800280a30264001404d810e000a025c56f0005011e0cb8002808b372400140298052000a020c1d10005001e003814e807709640014039864e000a01ac06b000500ce14180028063097c00140258596000a00ec0030062097c27e80930e8e01140268b2b0b3e129200aca7f0005003e0008473000601a465f8467097612dc1c48f35004500060088000801b02fc43f400989260302000c00908e6000c000801f00ca24e2004c009020e000c000804300ee02ec5618bcc80130094001825d0cca0034001400180220074000800f001201640258033014a267470a805b188e020400a80a68067000401c800f803a002402c86710f9e1d5c4b287d10dfa1e6c025800f0002018c01a807916b223b468f870d0bee05c40308471006500d600e80090002016433887d10dfa012c3e789650f36011c031401d802200d4000801d1c2a23da01ac001003a13ec00480350ab60ebc4038701086a385402040358002007470a88f7002b000c2ad801514560154048401d8022017447b80030012014400e8067007621cc33880350fa20c4c43b879b0be633f2033ce950f9e259443f8c0f1ccd017643f801d0012) (ReplayFast.packedGroup 3 0x3ce4014804d006600aa005c0010b9613f43a3804b012600740508b2b094a100401c400990de002c001400780020054001c003000b003c0174003801e11140038005020e00040078045004200dc4a780270a0a00e40014007800200c44878005802211cc0048aaf066200140078043001e001c0164009801a003c004400d801e1114000800500620124049803900820cb4028400588e6041c008800d006a0012003c0c70ce2129c3e8801708c10016557846b004611440cf800f004a3a5400f87d1018e21cc4bc801901aa1e6c28b801b02be001c3738005023e026a012c00100620094046866316561aa201ac0550001)) (q (ReplayFast.packedGroup 2 0x5ec3e087d10dfa25e400082e911663bb445d88c100fe031c00c88ff017202cc05680d5042e0fc402b400d800e0024005c87510ee013c43c4009801e00241fc800908a2000c00581270ce2000c000800d0f9e25943eb817b0fa221d443b8ee5108e13c450680c3068e004a006c031151638f427f80531d82) (q (ReplayFast.packedGroup 1 0x14001800f000200c400382b50012011c0214009800e000c43f800f003e010c0008029002a002a003c003000e003c01f4007801a001c00486710fae) (ReplayFast.packedGroup 0 0x3d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441140 : (runProg 6 (evenMask 217) (s2441140,get4 s2441140 0) p2441140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h45 h52 h58 h59 h64 h96 h100 h105 h112 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u109 := (R (R (R Z4093 u32 32) u45 45) u96 96)
  have u48 := (R (R (R Z4094 u32 32) u96 96) u112 112)
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4021,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1097 70),(R u70 Z1940 70),Z2813⟩,⟨⟨Z501,Z4113,Z501,Z501⟩,Z1306,(R (R Z2221 u108 108) u123 123),(R u57 Z3110 57)⟩,⟨(R u71 Z721 71),Z1465,(R u121 Z2523 121),Z3376⟩,⟨Z925,Z1701,Z2700,Z3661⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4042,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),(R u7 Z1978 7),Z2840⟩,⟨⟨(R u44 Z540 44),Z4148,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1350,(R (R u109 Z2326 109) u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u1 Z802 1),Z1500,Z2571,Z3446⟩,⟨Z952,Z1763,Z2745,Z3783⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4061,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1193,(R u100 Z2049 100),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z618,Z4164,Z618,Z618⟩,Z1385,Z2372,(R (R Z3258 u123 123) u125 125)⟩,⟨Z847,Z1549,Z2621,Z3521⟩,⟨Z1002,(R u100 Z1832 100),Z2767,Z3829⟩⟩,⟨⟨⟨Z454,Z4083,Z454,Z454⟩,(R u121 Z1251 121),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u57 Z2925 57)⟩,⟨(R u70 Z674 70),(R Z1423 u96 96),(R u48 Z2437 48),Z3320⟩,⟨Z884,(R Z1584 u96 96),(R u100 Z2679 100),Z3591⟩,⟨(R Z1051 u69 69),Z1884,Z2792,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1103 70),(R u70 Z1947 70),Z2819⟩,⟨⟨Z507,Z4119,Z507,Z507⟩,(R Z1318 u122 122),(R u48 (R u44 Z2229 44) 48),(R u57 Z3123 57)⟩,⟨(R u71 Z729 71),(R Z1476 u125 125),(R u121 Z2531 121),Z3384⟩,⟨Z931,(R u100 Z1721 100),Z2721,Z3701⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4046,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),(R u71 Z1994 71),Z2845⟩,⟨⟨Z567,Z4152,Z567,Z567⟩,Z1360,(R u48 Z2340 48),(R Z3210 u122 122)⟩,⟨Z814,Z1514,(R Z2588 u122 122),Z3495⟩,⟨(R Z975 u52 52),(R u100 Z1775 100),(R Z2751 u125 125),Z3789⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4066,(R Z417 u105 105),(R Z417 u105 105)⟩,(R (R Z1214 u72 72) u96 96),(R u57 Z2074 57),Z2892⟩,⟨(R Z627 u69 69),Z1395,(R u48 Z2388 48),(R (R Z3263 u123 123) u125 125)⟩,⟨Z858,(R Z1555 u32 32),Z2633,Z3546⟩,⟨(R Z1027 u5 5),(R u100 Z1841 100),Z2776,Z3837⟩⟩,⟨⟨⟨Z463,Z4087,Z463,Z463⟩,(R u121 Z1258 121),(R (R Z2168 u105 105) u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z682,Z1428,(R u57 Z2490 57),Z3328⟩,⟨(R Z894 u66 66),(R u1 Z1647 1),(R u100 Z2683 100),Z3606⟩,⟨(R u6 Z1063 6),(R u109 Z1895 109),Z2797,Z3879⟩⟩⟩,⟨⟨⟨⟨Z141,Z4031,Z141,Z141⟩,(R u7 Z1116 7),Z1952,Z2824⟩,⟨⟨Z516,Z4125,Z516,Z516⟩,Z1322,(R u44 Z2239 44),(R (R Z3179 u58 58) u64 64)⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1480 u125 125),Z2548,Z3390⟩,⟨Z939,Z1727,Z2727,Z3763⟩⟩,⟨⟨⟨Z368,(R (R Z4050 u32 32) u96 96),Z368,Z368⟩,(R u71 Z1155 71),(R u71 Z2002 71),Z2850⟩,⟨⟨(R Z578 u108 108),Z4156,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1373 u123 123),(R u48 Z2345 48),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u65 Z828 65),Z1526,(R Z2593 u122 122),Z3506⟩,⟨Z985,Z1783,Z2755,Z3805⟩⟩,⟨⟨⟨Z433,Z4072,Z433,Z433⟩,(R u57 Z1223 57),Z2117,Z2902⟩,⟨(R u6 Z650 6),Z1409,(R u109 Z2420 109),Z3301⟩,⟨(R Z868 u2 2),Z1573,(R Z2644 u123 123),Z3566⟩,⟨Z1034,(R (R u100 Z1850 100) u108 108),Z2783,Z3859⟩⟩,⟨⟨⟨(R Z471 u66 66),(R (R Z4092 u32 32) u96 96),(R Z471 u66 66),(R Z471 u66 66)⟩,Z1269,(R u44 Z2177 44),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u7 Z700 7),Z1450,(R u57 Z2499 57),Z3339⟩,⟨Z898,(R u65 Z1670 65),(R u100 Z2687 100),Z3620⟩,⟨(R u6 Z1073 6),(R u6 Z1914 6),Z2803,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z4035 u32 32) u96 96),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1124 7),(R u7 Z1971 7),Z2836⟩,⟨⟨(R Z524 u67 67),Z4129,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1345 u59 59),(R u109 Z2311 109),(R (R Z3184 u58 58) u64 64)⟩,⟨Z792,Z1488,(R (R Z2565 u52 52) u58 58),Z3425⟩,⟨(R Z948 u67 67),Z1736,Z2736,Z3775⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4057,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1176,Z2011,Z2856⟩,⟨⟨(R u109 Z610 109),Z4160,(R u109 Z610 109),(R u109 Z610 109)⟩,Z1378,(R u109 Z2361 109),Z3245⟩,⟨(R u65 Z835 65),(R Z1531 u96 96),(R (R Z2616 u52 52) u59 59),Z3512⟩,⟨Z998,(R Z1798 u67 67),Z2761,Z3823⟩⟩,⟨⟨⟨Z448,Z4076,Z448,Z448⟩,(R u57 Z1232 57),Z2126,Z2908⟩,⟨(R u70 Z667 70),Z1416,Z2425,(R (R Z3316 u96 96) u112 112)⟩,⟨Z876,Z1579,Z2675,Z3574⟩,⟨Z1041,(R (R Z1874 u5 5) u45 45),Z2787,Z3866⟩⟩,⟨⟨⟨Z484,(R (R Z4098 u32 32) u96 96),Z484,Z484⟩,(R Z1293 u58 58),Z2214,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u7 Z706 7),Z1455,Z2511,Z3353⟩,⟨Z913,(R u65 Z1682 65),Z2691,Z3641⟩,⟨(R u70 Z1089 70),(R u6 Z1924 6),Z2807,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4022,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1099 70),(R u70 Z1941 70),Z2814⟩,⟨⟨Z503,Z4116,Z503,Z503⟩,Z1307,(R (R Z2222 u105 105) u123 123),(R u57 Z3112 57)⟩,⟨(R u71 Z723 71),Z1466,(R u121 Z2525 121),Z3378⟩,⟨Z926,Z1710,Z2702,Z3663⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4043,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1139 71),(R u71 Z1988 71),Z2841⟩,⟨⟨Z555,Z4149,Z555,Z555⟩,Z1351,(R (R u109 (R Z2327 u105 105) 109) u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u1 Z804 1),(R Z1505 u32 32),Z2579,Z3472⟩,⟨Z953,(R (R Z1768 u3 3) u36 36),(R Z2747 u125 125),Z3784⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4062,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1196,(R (R Z2061 u72 72) u112 112),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u109 Z619 109),Z4165,(R u109 Z619 109),(R u109 Z619 109)⟩,Z1389,Z2374,(R (R Z3259 u123 123) u125 125)⟩,⟨Z849,Z1550,Z2624,Z3522⟩,⟨Z1003,(R u100 Z1835 100),Z2768,Z3830⟩⟩,⟨⟨⟨Z457,Z4084,Z457,Z457⟩,(R u121 Z1252 121),(R (R Z2165 u105 105) u108 108),(R u57 Z2926 57)⟩,⟨(R u70 Z676 70),(R Z1424 u96 96),(R u48 (R u44 Z2446 44) 48),Z3321⟩,⟨Z886,(R Z1585 u96 96),Z2680,Z3593⟩,⟨(R Z1053 u69 69),(R u109 Z1886 109),Z2793,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,(R u70 Z1949 70),Z2820⟩,⟨⟨Z510,Z4120,Z510,Z510⟩,(R Z1319 u122 122),(R u48 (R u44 Z2230 44) 48),Z3158⟩,⟨(R u71 Z730 71),(R Z1477 u125 125),(R u121 Z2532 121),Z3385⟩,⟨Z933,(R u100 Z1722 100),Z2722,Z3703⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4047,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),(R u71 Z1997 71),Z2846⟩,⟨⟨(R Z575 u108 108),Z4153,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1370 u123 123),(R u48 Z2341 48),Z3211⟩,⟨(R u65 Z821 65),Z1516,(R Z2589 u122 122),Z3500⟩,⟨(R Z977 u52 52),(R u100 Z1777 100),(R Z2752 u125 125),Z3792⟩⟩,⟨⟨⟨Z421,Z4067,Z421,Z421⟩,(R (R Z1215 u72 72) u96 96),(R u57 Z2078 57),Z2893⟩,⟨Z633,Z1403,(R u48 Z2390 48),Z3291⟩,⟨Z860,(R Z1558 u32 32),Z2639,Z3550⟩,⟨(R Z1028 u5 5),(R (R u100 Z1846 100) u108 108),Z2780,Z3839⟩⟩,⟨⟨⟨Z466,Z4088,Z466,Z466⟩,(R u121 Z1260 121),Z2170,(R u121 Z2943 121)⟩,⟨Z686,Z1430,(R u57 Z2493 57),Z3331⟩,⟨(R Z895 u66 66),(R u1 Z1649 1),Z2684,Z3610⟩,⟨(R u6 Z1065 6),(R Z1901 u69 69),Z2800,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4032,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1118 7),Z1958,Z2833⟩,⟨⟨Z519,Z4126,Z519,Z519⟩,Z1327,(R u48 (R u44 Z2242 44) 48),(R (R Z3180 u58 58) u64 64)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1481,Z2560,Z3412⟩,⟨Z942,(R u100 Z1730 100),Z2729,Z3767⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4052,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),(R u71 Z2003 71),Z2853⟩,⟨⟨(R Z579 u108 108),Z4157,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1374 u123 123),Z2346,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u65 Z830 65),(R Z1528 u96 96),Z2594,Z3508⟩,⟨Z992,Z1784,Z2758,Z3806⟩⟩,⟨⟨⟨Z437,Z4073,Z437,Z437⟩,(R u57 Z1225 57),(R u44 Z2118 44),Z2903⟩,⟨(R u6 Z651 6),Z1410,(R u109 Z2421 109),(R (R Z3313 u96 96) u112 112)⟩,⟨Z872,Z1575,(R Z2645 u123 123),Z3568⟩,⟨Z1035,(R (R u100 Z1851 100) u108 108),Z2784,Z3860⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4095 u32 32) u96 96),(R Z472 u66 66),(R Z472 u66 66)⟩,Z1274,Z2181,Z3096⟩,⟨(R u7 Z701 7),Z1451,(R u57 Z2502 57),Z3341⟩,⟨Z902,(R u65 Z1673 65),Z2688,Z3632⟩,⟨(R u6 Z1074 6),(R u6 Z1915 6),Z2804,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4037,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1126 7),(R u7 Z1973 7),Z2837⟩,⟨⟨(R Z525 u67 67),Z4130,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1346 u59 59),(R u109 Z2317 109),Z3198⟩,⟨(R u1 Z795 1),Z1490,(R (R Z2567 u52 52) u58 58),Z3441⟩,⟨(R Z949 u67 67),(R Z1744 u66 66),Z2738,Z3776⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4058,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1184 u8 8) u32 32),(R u48 Z2019 48),Z2857⟩,⟨⟨Z612,Z4161,Z612,Z612⟩,Z1379,(R u109 Z2362 109),Z3246⟩,⟨(R u65 Z837 65),(R Z1533 u96 96),(R (R Z2618 u52 52) u59 59),Z3515⟩,⟨Z999,(R u100 Z1826 100),Z2762,Z3826⟩⟩,⟨⟨⟨Z450,(R (R Z4077 u32 32) u96 96),Z450,Z450⟩,(R u57 Z1235 57),(R u44 Z2128 44),Z2909⟩,⟨(R u70 Z668 70),Z1417,Z2427,Z3317⟩,⟨Z878,(R Z1581 u96 96),(R u100 Z2676 100),Z3575⟩,⟨Z1043,Z1879,Z2788,Z3868⟩⟩,⟨⟨⟨Z490,(R (R Z4099 u32 32) u96 96),Z490,Z490⟩,(R Z1294 u58 58),(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u71 Z714 71),Z1457,(R u121 Z2516 121),Z3372⟩,⟨Z916,(R u65 Z1685 65),(R u100 Z2692 100),Z3644⟩,⟨(R u70 Z1091 70),(R u6 Z1925 6),Z2808,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4025,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1100 70),(R u70 Z1944 70),Z2815⟩,⟨⟨Z504,Z4117,Z504,Z504⟩,Z1309,(R u48 (R u44 Z2224 44) 48),(R u57 Z3116 57)⟩,⟨(R u71 Z726 71),Z1468,(R u121 Z2528 121),Z3380⟩,⟨Z928,(R (R Z1715 u2 2) u36 36),Z2707,Z3665⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4044,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),(R u71 Z1991 71),Z2843⟩,⟨⟨Z556,Z4150,Z556,Z556⟩,Z1353,(R (R u109 (R Z2328 u105 105) 109) u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u1 Z808 1),Z1512,Z2580,Z3477⟩,⟨Z956,(R u100 Z1773 100),(R Z2748 u125 125),Z3786⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4063,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1202,(R u57 Z2067 57),Z2887⟩,⟨⟨(R u109 Z622 109),Z4166,(R u109 Z622 109),(R u109 Z622 109)⟩,Z1390,(R Z2381 u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨Z854,Z1552,Z2626,Z3524⟩,⟨Z1004,(R u100 Z1837 100),Z2770,Z3833⟩⟩,⟨⟨⟨Z459,Z4085,Z459,Z459⟩,(R u121 Z1255 121),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u57 Z2927 57)⟩,⟨(R u70 Z677 70),(R Z1426 u96 96),(R (R u48 Z2459 48) u64 64),Z3323⟩,⟨Z889,Z1640,(R u100 Z2681 100),Z3596⟩,⟨(R Z1056 u69 69),(R u109 Z1889 109),Z2794,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4029,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1110,(R u70 Z1950 70),Z2821⟩,⟨⟨Z512,Z4121,Z512,Z512⟩,(R Z1320 u122 122),(R u48 (R u44 Z2235 44) 48),Z3167⟩,⟨(R u71 Z732 71),(R Z1478 u125 125),Z2537,Z3386⟩,⟨Z935,Z1724,Z2725,Z3756⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4048,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),(R u71 Z1999 71),Z2847⟩,⟨⟨(R Z576 u108 108),Z4154,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1371 u123 123),(R u48 Z2342 48),Z3231⟩,⟨(R u65 Z824 65),Z1517,(R Z2591 u122 122),Z3501⟩,⟨Z979,(R u100 Z1778 100),Z2753,Z3801⟩⟩,⟨⟨⟨Z424,Z4070,Z424,Z424⟩,Z1216,(R u57 Z2080 57),Z2894⟩,⟨(R u6 Z638 6),Z1404,(R u48 Z2392 48),Z3292⟩,⟨Z863,Z1571,(R Z2641 u123 123),Z3563⟩,⟨Z1031,(R (R u100 Z1847 100) u108 108),Z2781,Z3854⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4089,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1261 121),(R u44 Z2172 44),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u7 Z688 7),Z1433,(R u57 Z2496 57),Z3333⟩,⟨(R Z896 u66 66),(R u1 Z1653 1),(R u100 Z2685 100),Z3611⟩,⟨(R u6 Z1067 6),(R u6 Z1909 6),Z2801,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4033,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1120 7),(R u7 Z1962 7),Z2834⟩,⟨⟨(R Z521 u67 67),Z4127,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1333,(R u109 Z2304 109),(R (R Z3181 u58 58) u64 64)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1486,(R (R Z2562 u52 52) u58 58),Z3415⟩,⟨(R Z945 u67 67),(R u100 Z1731 100),Z2730,Z3773⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4053,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1158,(R u71 Z2004 71),Z2854⟩,⟨⟨Z580,Z4158,Z580,Z580⟩,Z1375,Z2348,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z832 65),(R Z1529 u96 96),Z2607,Z3509⟩,⟨Z996,Z1786,Z2759,Z3816⟩⟩,⟨⟨⟨Z440,Z4074,Z440,Z440⟩,(R u57 Z1226 57),(R u44 Z2121 44),Z2906⟩,⟨(R u6 Z653 6),Z1411,(R u109 Z2422 109),(R (R Z3314 u96 96) u112 112)⟩,⟨Z873,Z1576,(R Z2646 u123 123),Z3570⟩,⟨Z1037,Z1852,Z2785,Z3861⟩⟩,⟨⟨⟨(R Z473 u66 66),(R (R Z4096 u32 32) u96 96),(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1291 u58 58),Z2185,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u7 Z703 7),Z1453,(R u57 Z2503 57),Z3351⟩,⟨Z905,(R u65 Z1676 65),(R u100 Z2689 100),Z3633⟩,⟨(R u6 Z1076 6),(R u6 Z1920 6),Z2805,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4038,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),(R u7 Z1976 7),Z2838⟩,⟨⟨(R Z526 u67 67),Z4131,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1347 u59 59),(R (R u109 (R Z2323 u105 105) 109) u125 125),Z3199⟩,⟨(R u1 Z798 1),Z1491,Z2568,Z3443⟩,⟨(R Z950 u67 67),Z1746,Z2739,Z3778⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4059,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1187 u8 8) u32 32),(R u48 Z2025 48),Z2859⟩,⟨⟨(R u109 Z613 109),Z4162,(R u109 Z613 109),(R u109 Z613 109)⟩,Z1383,(R u109 Z2363 109),Z3247⟩,⟨Z840,Z1534,(R (R Z2619 u52 52) u59 59),Z3517⟩,⟨Z1000,(R u100 Z1828 100),Z2764,Z3827⟩⟩,⟨⟨⟨Z451,Z4079,Z451,Z451⟩,(R u121 Z1246 121),(R u44 Z2130 44),Z2910⟩,⟨(R u70 Z670 70),Z1421,(R Z2433 u112 112),Z3318⟩,⟨Z880,(R Z1582 u96 96),Z2677,Z3579⟩,⟨Z1045,(R u109 Z1880 109),Z2790,Z3873⟩⟩,⟨⟨⟨Z493,(R (R Z4100 u32 32) u96 96),Z493,Z493⟩,Z1298,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩,⟨(R u71 Z717 71),Z1460,(R u121 Z2519 121),Z3373⟩,⟨(R Z919 u3 3),(R Z1687 u105 105),(R u100 Z2693 100),Z3645⟩,⟨(R u70 Z1093 70),(R u70 Z1935 70),Z2811,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4026,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1102 70),(R u70 Z1946 70),Z2817⟩,⟨⟨Z506,Z4118,Z506,Z506⟩,(R Z1317 u122 122),(R u44 Z2226 44),(R u57 Z3118 57)⟩,⟨(R u71 Z727 71),Z1471,(R u121 Z2529 121),Z3382⟩,⟨Z929,(R u100 Z1720 100),Z2713,Z3670⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4045,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1144 71),(R u71 Z1993 71),Z2844⟩,⟨⟨Z561,Z4151,Z561,Z561⟩,Z1354,Z2329,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u1 Z811 1),Z1513,Z2583,Z3491⟩,⟨(R Z973 u52 52),(R u100 Z1774 100),(R Z2750 u125 125),Z3787⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z4064 u32 32) u96 96),(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1210 u72 72) u96 96),(R u57 Z2072 57),Z2890⟩,⟨⟨(R u109 Z625 109),Z4167,(R u109 Z625 109),(R u109 Z625 109)⟩,Z1391,Z2382,(R Z3261 u125 125)⟩,⟨Z856,Z1553,Z2627,Z3545⟩,⟨(R Z1025 u5 5),(R u100 Z1838 100),Z2771,Z3835⟩⟩,⟨⟨⟨Z460,Z4086,Z460,Z460⟩,(R u121 Z1257 121),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u57 Z2928 57)⟩,⟨(R u70 Z679 70),(R Z1427 u96 96),Z2488,Z3325⟩,⟨(R Z892 u66 66),(R u1 Z1644 1),Z2682,Z3598⟩,⟨Z1057,(R u109 Z1892 109),Z2796,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4030,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1113 7),(R u70 Z1951 70),Z2823⟩,⟨⟨Z513,Z4122,Z513,Z513⟩,(R Z1321 u122 122),(R u48 (R u44 Z2236 44) 48),Z3178⟩,⟨Z735,(R Z1479 u125 125),Z2541,Z3388⟩,⟨Z937,Z1725,Z2726,Z3762⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4049,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1153 71),(R u71 Z2000 71),Z2849⟩,⟨⟨(R Z577 u108 108),Z4155,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1372 u123 123),(R u48 Z2343 48),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u65 Z826 65),Z1525,(R Z2592 u122 122),Z3505⟩,⟨Z982,(R u100 Z1780 100),Z2754,Z3803⟩⟩,⟨⟨⟨Z431,Z4071,Z431,Z431⟩,(R u57 Z1220 57),(R Z2086 u45 45),Z2896⟩,⟨(R u6 Z642 6),Z1405,(R u109 Z2419 109),Z3295⟩,⟨(R Z866 u2 2),Z1572,(R Z2642 u123 123),Z3564⟩,⟨Z1032,(R (R u100 Z1849 100) u108 108),Z2782,Z3858⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4091 u32 32) u96 96),(R Z469 u66 66),(R Z469 u66 66)⟩,Z1263,(R u44 Z2175 44),Z3052⟩,⟨(R u7 Z697 7),Z1439,(R u57 Z2497 57),Z3335⟩,⟨(R Z897 u66 66),(R u1 Z1655 1),Z2686,Z3613⟩,⟨(R u6 Z1071 6),(R u6 Z1912 6),Z2802,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4034,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1122 7),(R u7 Z1967 7),Z2835⟩,⟨⟨(R Z522 u67 67),Z4128,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1344 u59 59),(R u109 Z2306 109),(R Z3182 u64 64)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1487,(R (R Z2563 u52 52) u58 58),Z3417⟩,⟨(R Z947 u67 67),(R u100 Z1733 100),Z2732,Z3774⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4056,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1170,Z2005,Z2855⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4159,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1377,(R u109 Z2360 109),(R Z3237 u59 59)⟩,⟨(R u65 Z834 65),(R Z1530 u96 96),(R (R Z2615 u52 52) u59 59),Z3510⟩,⟨Z997,Z1789,Z2760,Z3817⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4075,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1229 57),Z2124,Z2907⟩,⟨(R u70 Z664 70),Z1415,(R u109 Z2424 109),(R (R Z3315 u96 96) u112 112)⟩,⟨Z875,Z1578,Z2674,Z3572⟩,⟨Z1039,Z1858,Z2786,Z3862⟩⟩,⟨⟨⟨Z474,(R (R Z4097 u32 32) u96 96),Z474,Z474⟩,(R Z1292 u58 58),Z2188,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u7 Z704 7),Z1454,(R u57 Z2505 57),Z3352⟩,⟨Z907,(R u65 Z1679 65),(R u100 Z2690 100),Z3635⟩,⟨(R u70 Z1086 70),(R u6 Z1923 6),Z2806,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4041,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),(R u7 Z1977 7),Z2839⟩,⟨⟨Z527,Z4147,Z527,Z527⟩,(R Z1348 u59 59),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3200⟩,⟨(R u1 Z800 1),Z1499,Z2570,Z3445⟩,⟨Z951,Z1760,Z2742,Z3780⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4060,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1190,(R u100 Z2043 100),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u109 Z616 109),Z4163,(R u109 Z616 109),(R u109 Z616 109)⟩,Z1384,(R u109 Z2365 109),Z3257⟩,⟨Z845,Z1547,(R Z2620 u59 59),Z3519⟩,⟨Z1001,(R u100 Z1829 100),Z2765,Z3828⟩⟩,⟨⟨⟨Z453,Z4080,Z453,Z453⟩,(R u121 Z1249 121),Z2161,(R u57 Z2923 57)⟩,⟨(R u70 Z673 70),(R Z1422 u96 96),(R u48 (R u44 Z2436 44) 48),Z3319⟩,⟨Z882,(R Z1583 u96 96),Z2678,Z3589⟩,⟨Z1048,(R u109 Z1883 109),Z2791,Z3874⟩⟩,⟨⟨⟨(R Z496 u3 3),(R (R Z4101 u32 32) u96 96),(R Z496 u3 3),(R Z496 u3 3)⟩,Z1303,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u57 Z3106 57)⟩,⟨(R u71 Z720 71),Z1462,(R u121 Z2522 121),Z3375⟩,⟨(R Z924 u3 3),Z1693,Z2695,Z3651⟩,⟨(R u70 Z1095 70),(R u70 Z1938 70),Z2812,(R (R Z4019 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441140 ok2441140)
