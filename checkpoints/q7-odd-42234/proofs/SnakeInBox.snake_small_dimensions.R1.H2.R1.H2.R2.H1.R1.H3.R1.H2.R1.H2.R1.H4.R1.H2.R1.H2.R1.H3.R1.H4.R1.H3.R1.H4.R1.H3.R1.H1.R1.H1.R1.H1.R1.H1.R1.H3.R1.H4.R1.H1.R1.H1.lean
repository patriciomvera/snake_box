import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (lf 15906349229) (lf 43435608825923) (lf 68726792478821)) (node (node (lf 1253527) (lf 125356808634426) (lf 1253527) (lf 1253527)) (lf 29140480991253) (lf 14832738501) (lf 1657386792661942320)) (node (lf 10805829783) (lf 11584825526706189451290) (lf 1794139) (lf 141304224751809)) (node (lf 96218610196643) (lf 12953575583) (lf 15772442819) (lf 3522869))) (node (node (node (lf 1417373) (lf 3359103) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 110514274869385) (lf 132507057873101)) (node (node (lf 828750302635262088) (lf 116561655005256) (lf 828750302635262088) (lf 828750302635262088)) (lf 12416606359) (lf 16040730831) (lf 811059)) (node (lf 105563922088088) (lf 68723839311931) (lf 120960977551514) (lf 3350935)) (node (lf 97318121808009) (lf 11806208975238511067168) (lf 130307766132901) (lf 3342661))) (node (node (node (lf 10134659219) (lf 136349643374616) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 12175256455500821782594) (lf 8855504637150434525356)) (node (node (lf 837756402579759250) (lf 125358956118106) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 131955422773452) (lf 208915598639164)) (node (lf 15235113123) (lf 139101174472891) (lf 139103053717709) (lf 3293455)) (node (lf 102816082665643) (lf 5570601027) (lf 128108474212521) (lf 3490139))) (node (node (node (lf 117108257235091) (lf 102266661453876) (lf 117108257235091) (lf 117108257235091)) (lf 3557187619) (lf 5167996997) (lf 8523735087)) (node (node (lf 14832345243) (lf 138554169589866) (lf 14832345243) (lf 14832345243)) (lf 106115288703145) (lf 14765695172) (lf 210015244501054)) (node (lf 125905692565667) (lf 9298023808194401632412) (lf 17114587343) (lf 3211559)) (node (lf 7315234859) (lf 112713432342723) (lf 131407546245323) (lf 3391851)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 13490512067) (lf 68726792478765)) (node (node (lf 1302679) (lf 138550948364346) (lf 1302679) (lf 1302679)) (lf 11363464594523139899412) (lf 1695823) (lf 141303419363537)) (node (lf 12819095707) (lf 103916399648923) (lf 52232909905947) (lf 1157564759124410560)) (node (lf 95668787273890) (lf 12819325103) (lf 59930162520101) (lf 3440955))) (node (node (node (lf 385055) (lf 3473791) (lf 385055) (lf 385055)) (lf 16040583343) (lf 128107132035269) (lf 130307900350637)) (node (node (lf 50031738740763) (lf 136352864600136) (lf 50031738740763) (lf 50031738740763)) (lf 12013854871) (lf 14966972615) (lf 1851570)) (node (lf 2886000675) (lf 68723570860077) (lf 68725718605909) (lf 3547567)) (node (lf 6789194545579406164104) (lf 141300197744801) (lf 1062977070778040484) (lf 3342663))) (node (node (node (lf 12013723795) (lf 102265856147496) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 120410282221763) (lf 69826572574827)) (node (node (lf 981886983952621714) (lf 1917034) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279021593) (lf 6107586627) (lf 141304224653501)) (node (lf 55528088969251) (lf 139100906021037) (lf 1135028616763703452) (lf 3227925)) (node (lf 129205167038635) (lf 13624713411) (lf 136904835670185) (lf 3342687))) (node (node (node (lf 99516339658901) (lf 1474612) (lf 99516339658901) (lf 99516339658901)) (lf 1482931) (lf 6241787981) (lf 140203907735759)) (node (node (lf 12684861589) (lf 139654083887216) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 120960574849172) (lf 141304358756543)) (node (lf 125906229469349) (lf 35738356244511) (lf 827491) (lf 3162411)) (node (lf 4094009381) (lf 125907840311491) (lf 131407411765419) (lf 3309933)))) (node (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (lf 7449468971) (lf 1646665) (lf 68727060930637)) (node (node (lf 88520954929301) (lf 119859653066816) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447573) (lf 7449747535) (lf 141303419314385)) (node (lf 14966841503) (lf 105015911211163) (lf 12765561280206010400794) (lf 3162371)) (node (lf 31339370061863) (lf 140200551866527) (lf 1603340847750348836) (lf 3309887))) (node (node (node (lf 1695903) (lf 102264782405656) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 8560226109437932765320) (lf 132507057823949)) (node (node (lf 120407194837147) (lf 1736788) (lf 120407194837147) (lf 120407194837147)) (lf 104465954029718) (lf 1712209) (lf 17181909224)) (node (lf 11208532131) (lf 68723839311925) (lf 68725718556749) (lf 3244301)) (node (lf 8560118009301034107016) (lf 9445602264933595545776) (lf 196819964149830) (lf 3244363))) (node (node (node (lf 29138736029715) (lf 119858042454056) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 129207314800843) (lf 69826572574799)) (node (node (lf 4093911069) (lf 2080894) (lf 4093911069) (lf 4093911069)) (lf 12416622745) (lf 51132995624981) (lf 140754468831420)) (node (lf 55528894308389) (lf 139101174472885) (lf 69825364451407) (lf 3244315)) (node (lf 129205167022243) (lf 15235375299) (lf 1117020815994978472) (lf 3424613))) (node (node (node (lf 810733705035423890) (lf 136351522422836) (lf 810733705035423890) (lf 810733705035423890)) (lf 1532083) (lf 7315628109) (lf 1144046262788374734)) (node (lf 1302559) (lf 136902151184537) (lf 1818774) (lf 140203706269886)) (node (lf 1026919682362613922) (lf 69823216705583) (lf 876643) (lf 3211569)) (node (lf 11611234469) (lf 125908377215173) (lf 1071986469458493610) (lf 3408241)))) (node (node (node (node (lf 13423149193) (lf 3441021) (lf 13423149193) (lf 13423149193)) (lf 11879702695) (lf 5436416069) (lf 110016382146554406048989228)) (node (node (lf 720660063086346376) (lf 131954281152576) (lf 720660063086346376) (lf 720660063086346376)) (lf 828761849185206420) (lf 100949364644900102929465414) (lf 8892402629997261095088)) (node (lf 106113677910169) (lf 846779546229620890) (lf 122610245001371) (lf 3227907)) (node (lf 97318121824421) (lf 1581121) (lf 130307497681093) (lf 3440961))) (node (node (node (lf 1812111379) (lf 1245208) (lf 1812111379) (lf 1812111379)) (lf 11215908654132681343016) (lf 1663051) (lf 139104127590605)) (node (node (lf 102815008776339) (lf 136353669906516) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542169) (lf 114912858317001) (lf 140754200363192)) (node (lf 11476983971) (lf 68723570810909) (lf 139103053766869) (lf 3162383)) (node (lf 10994520702001000833058) (lf 9445602263833815416992) (lf 132506789388489) (lf 3391829))) (node (node (node (lf 46732801187861) (lf 131952670539816) (lf 46732801187861) (lf 46732801187861)) (lf 1080969475564880040) (lf 1053962173398221003) (lf 7449960495)) (node (node (lf 85837127663781805736280084) (lf 138553766936676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711688377) (lf 5704818709) (lf 2089087)) (node (lf 95119098552483) (lf 139100905971869) (lf 17114587355) (lf 3359011)) (node (lf 1417261) (lf 55530505183301) (lf 59930565173291) (lf 3408231))) (node (node (node (lf 954862087519273109) (lf 109963645616186) (lf 954862087519273109) (lf 954862087519273109)) (lf 12550824083) (lf 15906480331) (lf 1144046262788145326)) (node (lf 4228112411) (lf 33539064487963) (lf 8120868937) (lf 141304358969585)) (node (lf 2751782947) (lf 106115691405487) (lf 7181459491) (lf 3375413)) (node (lf 12685025453) (lf 1026937276696404162) (lf 62129722712165) (lf 3359091))))) (node (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (lf 8707709976289488486564) (lf 4899528771) (lf 59930565189709)) (node (node (lf 10671546515) (lf 128655343566906) (lf 10671546515) (lf 10671546515)) (lf 11363464596172608782372) (lf 15906480325) (lf 1657386792527724592)) (node (lf 12819112095) (lf 105016045559987) (lf 52233044189259) (lf 141304224686273)) (node (lf 11342766243) (lf 17114341567) (lf 15772442787) (lf 3211577))) (node (node (node (lf 1679517) (lf 3383707) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 128107132035271) (lf 132507057873069)) (node (node (lf 1269787) (lf 119860189937736) (lf 1269787) (lf 1269787)) (lf 12819308695) (lf 13893198023) (lf 679987)) (node (lf 2617548835) (lf 33539064504365) (lf 122060489179290) (lf 3416479)) (node (lf 128104447385737) (lf 11806208974138999439392) (lf 128108474179749) (lf 3162439))) (node (node (node (lf 10403094675) (lf 138548666662936) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 12175328513094859710530) (lf 9298240007367613317292)) (node (node (lf 981871590655615122) (lf 131956025983066) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953443865) (lf 6107603027) (lf 1711436585126035516)) (node (lf 8338730055520019054755) (lf 103916399665325) (lf 139103053717661) (lf 3326223)) (node (lf 129204361732267) (lf 5033746499) (lf 136905372803273) (lf 3277149))) (node (node (node (lf 99516339626131) (lf 105565196386356) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 6241755211) (lf 140203907735787)) (node (node (lf 10805813397) (lf 139653681234026) (lf 10805813397) (lf 10805813397)) (lf 106115288703129) (lf 120960574849172) (lf 1720444884026638398)) (node (lf 125906229436579) (lf 9298010295745849426076) (lf 17114587295) (lf 3227943)) (node (lf 3288703013) (lf 117111478853827) (lf 130307900334251) (lf 3441003)))) (node (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 13893181639) (lf 68727060930661)) (node (node (lf 1253401) (lf 139650460008506) (lf 1253401) (lf 1253401)) (lf 11363464596172608667668) (lf 5436465227) (lf 141303419347177)) (node (lf 14966579355) (lf 103916399583387) (lf 12765570287955625001034) (lf 1157564759124345024)) (node (lf 1384489) (lf 12819325087) (lf 1603340847750594628) (lf 3522875))) (node (node (node (lf 647215) (lf 3539327) (lf 647215) (lf 647215)) (lf 8781505959783715651750) (lf 128106595131529) (lf 139104127639757)) (node (node (lf 50031738707987) (lf 138551887888456) (lf 50031738707987) (lf 50031738707987)) (lf 104465954128038) (lf 16040714439) (lf 2039929)) (node (lf 3422871587) (lf 68723570860061) (lf 51133398294557) (lf 3383707)) (node (lf 8560118009301034123428) (lf 141300197728441) (lf 1044961022799544484) (lf 3424585))) (node (node (node (lf 12013756563) (lf 105564391079976) (lf 12013756563) (lf 12013756563)) (lf 106114751766697) (lf 129207314784459) (lf 8523751535)) (node (node (lf 1286173) (lf 1966192) (lf 1286173) (lf 1286173)) (lf 11511308769138242289688) (lf 6107586579) (lf 141304224522429)) (node (lf 55528894275619) (lf 139100906021021) (lf 1135028616763637916) (lf 3277077)) (node (lf 102816082649251) (lf 15235326147) (lf 1117024664621449416) (lf 3514795))) (node (node (node (lf 117108525703317) (lf 125356405981236) (lf 117108525703317) (lf 117108525703317)) (lf 12550840499) (lf 7315529805) (lf 140203907735727)) (node (node (lf 14832345237) (lf 138555109113976) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 120960574849172) (lf 140754603065566)) (node (lf 125906229502117) (lf 69823350956091) (lf 7181475939) (lf 3195179)) (node (lf 7315234853) (lf 125908377182403) (lf 129207851638955) (lf 3342701)))) (node (node (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 44535120453701) (lf 68727060930605)) (node (node (lf 84122774184073) (lf 1572928) (lf 84122774184073) (lf 84122774184073)) (lf 103915996881045) (lf 5302214727) (lf 141303419314353)) (node (lf 35736342749213) (lf 855787295844221098) (lf 122610379350219) (lf 3187075)) (node (lf 31339370061861) (lf 17114325167) (lf 130307766132963) (lf 3350935))) (node (node (node (lf 1695919) (lf 105563317338136) (lf 1695919) (lf 1695919)) (lf 62125695672361) (lf 1044945627757707400) (lf 132507057823917)) (node (node (lf 102814874558611) (lf 125358553464916) (lf 102814874558611) (lf 102814874558611)) (lf 104465551376534) (lf 62127843434569) (lf 140754200363192)) (node (lf 11476967587) (lf 68723839311917) (lf 68725718556701) (lf 3260685)) (node (lf 1400875) (lf 9445602264933595545760) (lf 196819964149798) (lf 3457359))) (node (node (node (lf 46732801122323) (lf 1376296) (lf 46732801122323) (lf 46732801122323)) (lf 864788446912544936) (lf 129207314768067) (lf 69826572574767)) (node (node (lf 6241394717) (lf 128658162139236) (lf 6241394717) (lf 6241394717)) (lf 16711622837) (lf 46734814781461) (lf 140754468700348)) (node (lf 55528894341157) (lf 139101174472877) (lf 69825364451359) (lf 3277083)) (node (lf 837765199746654370) (lf 1017924579749298371) (lf 1117024664621220008) (lf 3457381))) (node (node (node (lf 954848893111279762) (lf 138550545711156) (lf 954848893111279762) (lf 954848893111279762)) (lf 1466531) (lf 14027432139) (lf 1144046262788374702)) (node (lf 2214846491) (lf 136901614182553) (lf 1622166) (lf 141304359002361)) (node (lf 1026919682631049378) (lf 69823216705567) (lf 811075) (lf 3309873)) (node (lf 12684992683) (lf 125908377247941) (lf 1062978719843958954) (lf 3441009)))) (node (node (node (node (lf 368669) (lf 3473789) (lf 368669) (lf 368669)) (lf 12819243183) (lf 12101424440460528091144) (lf 110016824881924623630434348)) (node (node (lf 828750302635278484) (lf 136352327729216) (lf 828750302635278484) (lf 828750302635278484)) (lf 846776247694688404) (lf 14027448523) (lf 9445818464107209818288)) (node (lf 106113677893785) (lf 855786745484361882) (lf 122060556427466) (lf 3260675)) (node (lf 128104447402149) (lf 35738222010417) (lf 130307497681061) (lf 3522881))) (node (node (node (lf 5570207763) (lf 125354526933016) (lf 5570207763) (lf 5570207763)) (lf 11216124826914795126824) (lf 58829979623499) (lf 139104127590573)) (node (node (lf 120407194820755) (lf 138552693194836) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023605) (lf 132505178595529) (lf 2072701)) (node (lf 12013854883) (lf 106115557187765) (lf 121510733455517) (lf 3211535)) (node (lf 10994736874783114616866) (lf 1597507) (lf 132506789388457) (lf 3424597))) (node (node (node (lf 10182981046451145187346) (lf 136350717116456) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1080969475564863656) (lf 1053962173398212802) (lf 69826438324303)) (node (node (lf 10805813403) (lf 139653278580836) (lf 10805813403) (lf 10805813403)) (lf 12416524441) (lf 51132995510293) (lf 69826438225983)) (node (lf 99517145063587) (lf 7084401006900703232156) (lf 14967070879) (lf 3457315)) (node (lf 3288703019) (lf 55531042054213) (lf 13355938164705535475786) (lf 3424615))) (node (node (node (lf 10268893331) (lf 116560715481146) (lf 10268893331) (lf 10268893331)) (lf 1482805) (lf 14027432133) (lf 1974385)) (node (lf 6375596059) (lf 34638576115755) (lf 5704851481) (lf 141304358969537)) (node (lf 3154452519) (lf 106115691405471) (lf 15772459235) (lf 3391797)) (node (lf 15906250925) (lf 1026937276964839618) (lf 68727060930667) (lf 3391859))))) (node (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (lf 3288719403) (lf 5302198343) (lf 59930565189677)) (node (node (lf 10671546515) (lf 131953878499386) (lf 10671546515) (lf 10671546515)) (lf 11363464596172608782356) (lf 15906611405) (lf 141303419363561)) (node (lf 14966595743) (lf 105016045559979) (lf 52233044189211) (lf 141303956250817)) (node (lf 11745435815) (lf 140200686117039) (lf 1053967672365564066) (lf 3359035))) (node (node (node (lf 1679533) (lf 3408255) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 114912455614601) (lf 139104127639781)) (node (node (lf 50029859676187) (lf 1638472) (lf 50029859676187) (lf 50029859676187)) (lf 12416508055) (lf 14966972619) (lf 203416228479026)) (node (lf 2885984291) (lf 33539064504349) (lf 1810525) (lf 3449251)) (node (lf 128105521225897) (lf 141300197744829) (lf 130307497435301) (lf 3211591))) (node (node (node (lf 12013707411) (lf 139648178307096) (lf 12013707411) (lf 12013707411)) (lf 106114751783081) (lf 113813212455107) (lf 1957999)) (node (node (lf 981886983952629915) (lf 136354072559706) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524816023593) (lf 5704933443) (lf 1711436585126035516)) (node (lf 1351717) (lf 103916399665309) (lf 1135028616763703500) (lf 3178773)) (node (lf 102815948431523) (lf 5570617411) (lf 136905372803241) (lf 3342685))) (node (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 7315497035) (lf 132507192090831)) (node (node (lf 12684894365) (lf 136355548954736) (lf 12684894365) (lf 12684894365)) (lf 136902151184565) (lf 14765695124) (lf 141304358887647)) (node (lf 99517413531813) (lf 9298023808193998979228) (lf 1144036915530023070) (lf 3309863)) (node (lf 4094042157) (lf 125907571876035) (lf 130307900137643) (lf 3457387)))) (node (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 13893165251) (lf 62129722662989)) (node (node (lf 2214797333) (lf 109964048269376) (lf 2214797333) (lf 2214797333)) (lf 99517816152213) (lf 5436465223) (lf 141303419347153)) (node (lf 12819095703) (lf 105015911276715) (lf 12765570287955625000986) (lf 1157564758855909568)) (node (lf 26940786663461) (lf 17114325179) (lf 1603340847750594596) (lf 3162431))) (node (node (node (lf 148439304618014) (lf 92369177608216) (lf 148439304618014) (lf 148439304618014)) (lf 1450033) (lf 1044949476249747652) (lf 139104127639725)) (node (node (lf 10404224882845128286226) (lf 139651399532616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954128022) (lf 16040845519) (lf 25233924152)) (node (lf 6644129827) (lf 35738221977645) (lf 68725718605901) (lf 3178765)) (node (lf 8560118005452542083208) (lf 141300197728433) (lf 1062975421309026468) (lf 3162443))) (node (node (node (lf 801725406134829203) (lf 109962437656616) (lf 801725406134829203) (lf 801725406134829203)) (lf 132503030833321) (lf 120410416439491) (lf 7584211023)) (node (node (lf 1946378261) (lf 2031736) (lf 1946378261) (lf 1946378261)) (lf 12953526453) (lf 1744981) (lf 139104127525053)) (node (lf 29140078370853) (lf 106115557138605) (lf 1135028616360984732) (lf 3162395)) (node (lf 129204361715875) (lf 13624729795) (lf 1117024664621449384) (lf 3375461))) (node (node (node (lf 117110136316053) (lf 128654940913716) (lf 117110136316053) (lf 117110136316053)) (lf 12148170915) (lf 6241755205) (lf 140203773485263)) (node (node (lf 14832607389) (lf 139654620758136) (lf 14832607389) (lf 14832607389)) (lf 106115288604825) (lf 14966907031) (lf 140754603065534)) (node (lf 810742502202319010) (lf 69823350956079) (lf 6778806339) (lf 3244331)) (node (lf 7315365933) (lf 117111747322053) (lf 1071986469458690250) (lf 3285391)))) (node (node (node (node (lf 11275534473) (lf 3391869) (lf 11275534473) (lf 11275534473)) (lf 7449468967) (lf 4899528773) (lf 68726792429645)) (node (node (lf 101715094462613) (lf 125357211287616) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571364) (lf 6375989319) (lf 9445818464107210014928)) (node (lf 35736342749209) (lf 855787295844221082) (lf 122610379350171) (lf 3195139)) (node (lf 10920724719606218145828) (lf 17114325151) (lf 128108474425541) (lf 3375425))) (node (node (node (lf 13825851550) (lf 116558433779736) (lf 13825851550) (lf 13825851550)) (lf 62126769446957) (lf 1044949476249747592) (lf 139104396091597)) (node (node (lf 120407060603027) (lf 128657088397396) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 62127843418185) (lf 17181909176)) (node (lf 12013838499) (lf 68723839311901) (lf 12839352759550854397980) (lf 3293453)) (node (lf 58827831877675) (lf 9445602264933595480224) (lf 196819158614054) (lf 3178833))) (node (node (node (lf 29139004497941) (lf 125355600674856) (lf 29139004497941) (lf 29139004497941)) (lf 1080961229026328744) (lf 981897982156300482) (lf 8523735147)) (node (node (lf 6241361941) (lf 131956697071716) (lf 6241361941) (lf 6241361941)) (lf 12953526441) (lf 6241820741) (lf 139104060407996)) (node (lf 10773132750418941878306) (lf 139101174472861) (lf 1576312102422429726) (lf 3522845)) (node (lf 1053937981860438178) (lf 1613893) (lf 1925227) (lf 3539301))) (node (node (node (lf 954862087250813074) (lf 139650057355316) (lf 954862087250813074) (lf 954862087250813074)) (lf 1466515) (lf 13758980293) (lf 1080995317913600174)) (node (lf 4228128799) (lf 9150449853405299277976) (lf 14899789974) (lf 141304359002353)) (node (lf 1026919682631073957) (lf 11732417495893935505438) (lf 811043) (lf 3326257)) (node (lf 15906218155) (lf 954875284611965122) (lf 1071985919098699946) (lf 3457393)))) (node (node (node (node (lf 630829) (lf 3506557) (lf 630829) (lf 630829)) (lf 16040468655) (lf 114912455614661) (lf 132507057873125)) (node (node (lf 828746454143238280) (lf 138551351017536) (lf 828746454143238280) (lf 828746454143238280)) (lf 846777897163456660) (lf 14027448519) (lf 9445818463007429755056)) (node (lf 88521290514584) (lf 1548349) (lf 122060556427418) (lf 3293443)) (node (lf 128105521160359) (lf 11806208975238779568176) (lf 125909316706469) (lf 3547567))) (node (node (node (lf 3422773267) (lf 128653061865496) (lf 3422773267) (lf 3422773267)) (lf 11216124835161333678124) (lf 50033081278531) (lf 9298240007368016167116)) (node (node (lf 120409073901723) (lf 139652204838996) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 132505178579145) (lf 208915598770268)) (node (lf 15235080355) (lf 106115557187757) (lf 139103053766861) (lf 3244303)) (node (lf 10994736881380318609451) (lf 4765294659) (lf 136904835899593) (lf 3391835))) (node (node (node (lf 86321931657363) (lf 138549740404776) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 1679437) (lf 69826438324271)) (node (node (lf 10537361557) (lf 131957099724906) (lf 10537361557) (lf 10537361557)) (lf 16711622825) (lf 12544200348022960848916) (lf 210015244632158)) (node (lf 125905424130211) (lf 9298023808194401697964) (lf 140202699612367) (lf 3227941)) (node (lf 3020251173) (lf 55531042086981) (lf 13355938164705535475754) (lf 3457383))) (node (node (node (lf 10671562903) (lf 119859250413626) (lf 10671562903) (lf 10671562903)) (lf 31339638579237) (lf 14832771277) (lf 1657386792662171728)) (node (lf 6375858207) (lf 11584834534455804051498) (lf 8120868889) (lf 141304358904001)) (node (lf 3154436131) (lf 140200686117051) (lf 15369789635) (lf 3424565)) (node (lf 12684992677) (lf 1026937276964864197) (lf 62129722712141) (lf 3424627))))) (node (node (node (node (node (lf 141841429446674) (lf 3424633) (lf 141841429446674) (lf 141841429446674)) (lf 3288719399) (lf 1468216364308684866) (lf 68726792478797)) (node (node (lf 1237139) (lf 136351925076026) (lf 1237139) (lf 1237139)) (lf 11363446580124630417428) (lf 8707854109071898132676) (lf 132507192074417)) (node (lf 10671579287) (lf 105016045559963) (lf 51133398278171) (lf 1157564759124410608)) (node (lf 11745419427) (lf 140200686117023) (lf 1876069) (lf 3391803))) (node (node (node (lf 13691617436) (lf 3441023) (lf 13691617436) (lf 13691617436)) (lf 16040452263) (lf 128106595147913) (lf 130307900350669)) (node (node (lf 50031738724379) (lf 128656283091016) (lf 50031738724379) (lf 50031738724379)) (lf 12819259543) (lf 16040714443) (lf 1859763)) (node (lf 6644080675) (lf 68723570860085) (lf 51133398294605) (lf 3482023)) (node (lf 128104984289417) (lf 141300197744825) (lf 1062977070778040516) (lf 3227975))) (node (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 120410416455883) (lf 7584211051)) (node (node (lf 981886983818403986) (lf 1867876) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023577) (lf 5704933395) (lf 141304224653533)) (node (lf 29139809902627) (lf 139100906021045) (lf 995415378645057692) (lf 3195157)) (node (lf 129204227498147) (lf 13356277955) (lf 132506789159081) (lf 3318163))) (node (node (node (lf 117110136283283) (lf 119858847760436) (lf 117110136283283) (lf 117110136283283)) (lf 11289668610479358230546) (lf 5436448837) (lf 132507192090799)) (node (node (lf 14832378013) (lf 138554572243056) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 14295793812) (lf 141304358887615)) (node (lf 125905692598437) (lf 1564735) (lf 1859683) (lf 3457321)) (node (lf 7315267629) (lf 117111747289283) (lf 131407411962059) (lf 3178861)))) (node (node (node (node (lf 13020446866) (lf 3187075) (lf 13020446866) (lf 13020446866)) (lf 4228243499) (lf 113263121064130) (lf 62129722662957)) (node (node (lf 3825410069) (lf 116561118134336) (lf 3825410069) (lf 3825410069)) (lf 103916265447589) (lf 6376005711) (lf 141303419347121)) (node (lf 14966579351) (lf 105015911276699) (lf 12765570287955624935450) (lf 1157563659344281792)) (node (lf 31338833174565) (lf 140200551866543) (lf 1603336999258325028) (lf 3277119))) (node (node (node (lf 1433759) (lf 98966247473176) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 936859236700815496) (lf 139104396091621)) (node (node (lf 10404368998033204142098) (lf 119860995244116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167016493206) (lf 8781650092566125297862) (lf 141303956185273)) (node (lf 87650737709102135901454371) (lf 35738221977629) (lf 68725718605853) (lf 3195149)) (node (lf 8560118009301034123400) (lf 7121298999747529801888) (lf 1062977070777794724) (lf 3195211))) (node (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 129206509461699) (lf 7584210991)) (node (node (lf 6241361947) (lf 2064508) (lf 6241361947) (lf 6241361947)) (lf 12416622761) (lf 51132995625029) (lf 140754468831452)) (node (lf 55528357437477) (lf 106115557138589) (lf 1826911) (lf 3195163)) (node (lf 129205167055019) (lf 15235342531) (lf 1080992018976014504) (lf 3391845))) (node (node (node (lf 117110136348821) (lf 131953475846196) (lf 117110136348821) (lf 117110136348821)) (lf 12148170899) (lf 7315497029) (lf 140203773485231)) (node (node (lf 8117414157133615939732) (lf 139654889193596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 1818822) (lf 140754602934462)) (node (lf 1026915284316102818) (lf 69823350956063) (lf 6778806307) (lf 3309867)) (node (lf 11879686315) (lf 125907840344261) (lf 1071986469458690218) (lf 3375473)))) (node (node (node (node (lf 13423018121) (lf 3416479) (lf 13423018121) (lf 13423018121)) (lf 11879702699) (lf 5436416071) (lf 68726792429613)) (node (node (lf 101715094446217) (lf 128655746220096) (lf 101715094446217) (lf 101715094446217)) (lf 846777897163571348) (lf 7449862223) (lf 9445818464107210014896)) (node (lf 1297054836638056472) (lf 855787295844155546) (lf 121510733373595) (lf 3219847)) (node (lf 10920724719606218145800) (lf 9371810785588751483038) (lf 128108474425509) (lf 3408193))) (node (node (node (lf 1204243) (lf 119856968712216) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 1044949476249731208) (lf 139104396091565)) (node (node (lf 120409073885339) (lf 131955623329876) (lf 120409073885339) (lf 120409073885339)) (lf 35737953542185) (lf 1513254010252525640) (lf 16712007864)) (node (lf 15235063971) (lf 68723570810925) (lf 121510733455565) (lf 3326221)) (node (lf 58827831861283) (lf 9445602264933327044768) (lf 136905372803301) (lf 3342673))) (node (node (node (lf 46732801155093) (lf 128654135607336) (lf 46732801155093) (lf 46732801155093)) (lf 1080969475564880044) (lf 1053955576194228418) (lf 7449960527)) (node (node (lf 6241624093) (lf 136354743648356) (lf 6241624093) (lf 6241624093)) (lf 12953526425) (lf 6241820693) (lf 1153060608667254972)) (node (lf 10773348923201055662114) (lf 139100905971885) (lf 14967070927) (lf 3277089)) (node (lf 1053944578930204834) (lf 55531042021443) (lf 61030211084331) (lf 3359079))) (node (node (node (lf 954862087519248530) (lf 105565599039546) (lf 954862087519248530) (lf 954862087519248530)) (lf 12550824099) (lf 14832738507) (lf 9372026984762365821102)) (node (lf 6375612447) (lf 1531963) (lf 14899789974) (lf 141304359002305)) (node (lf 1368103) (lf 12953575611) (lf 7181459523) (lf 3195187)) (node (lf 11879686309) (lf 1026932878649893058) (lf 1941613) (lf 3482023)))) (node (node (node (node (lf 147339658756124) (lf 3539325) (lf 147339658756124) (lf 147339658756124)) (lf 11745452199) (lf 128106595147973) (lf 139104396091627)) (node (node (lf 828750302635278472) (lf 139650862661696) (lf 828750302635278472) (lf 828750302635278472)) (lf 12416606375) (lf 14966989007) (lf 811091)) (node (lf 105563922088092) (lf 35738222026805) (lf 999920078253801626) (lf 3326211)) (node (lf 128104447402121) (lf 11806208975238779568160) (lf 130307766132933) (lf 3195205))) (node (node (node (lf 5570256915) (lf 131951596797976) (lf 5570256915) (lf 5570256915)) (lf 97318524526761) (lf 58829979607107) (lf 9298240007368016167084)) (node (node (lf 120409073868947) (lf 1785946) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 114912791199944) (lf 208915598770236)) (node (lf 12013887651) (lf 106115557187741) (lf 139103053766813) (lf 3260687)) (node (lf 96218878664867) (lf 5033730115) (lf 136904835899561) (lf 3440987))) (node (node (node (lf 99516071190675) (lf 139649252048936) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 5436448843) (lf 8523735119)) (node (node (lf 12684861595) (lf 136355146301546) (lf 12684861595) (lf 12684861595)) (lf 16711622809) (lf 121510330671253) (lf 210015244632126)) (node (lf 99517413499043) (lf 9298023808194401697948) (lf 140202699612319) (lf 3309861)) (node (lf 4094009387) (lf 11953868503918762827842) (lf 13355938164155175485482) (lf 3359083))) (node (node (node (lf 10671562903) (lf 1523770) (lf 10671562903) (lf 10671562903)) (lf 33538661834789) (lf 15906513101) (lf 1657386792662171696)) (node (lf 10805829787) (lf 11584834534455804051482) (lf 8120770585) (lf 141304224751857)) (node (lf 1324083581899038754) (lf 12953575599) (lf 15369789603) (lf 3473717)) (node (lf 15906218149) (lf 1630279) (lf 62129722712109) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x203c39c4925924a1ffa562c98105052b0e1e4845693f316c44fc858a958303a44de4abf8de21bac1be870e957b097c1414abb828a255255cc6f30dd52ade37c86b0956b17dc35e4683846e1a0a3ddc8090f751f4640487d095671bec35a4ab18e0a270a2f5c5eb0a452abe2db86b68e57182c39589d28f5720243d54aad8016011c51e4aab8bd60c6a554c04b01812a9e13486a8944715a43058a22954b09c43544aa385da0eba550c3ff09dd25a635286dd12d21ff254fc72513a52a7653b876695370d9c15547f58fee1fd254cc26b0d512a5e2dc89d8952b0dac36f4a938bf228fa39ec73d00592a463178a3a951f1bdc5054a8d8bf61af2545c13f0d5125164a285dc95130c9c3604a8785761ab2542c5c50d611cae3eb872b10261af2403c6ad0c16201a541ca770d8125664ac88129503208c3f74a7f84d60c5253ec9fb0d8129ee4fd86dc94f3201c3564a779362206253ac08105be027a539c4df085d29c632385710b61252e2c1894a94df09c41894a6d809e299a535c067053529a61ff88f494cf0f542734a6594961aa2531c15112a929861c186ec94bf09c418a4a5d8c961b72392c7db0e4a296e41386dc94b317dc2c54a5780ae0a1a52ac82714a720243ed4a5181020b5c04f4a4f8102027a526c31f05fd1fe639587f90d49292e004800b0b0910c61e783cb086129261ff842e948f05043544a45846e19fa521c6490db92906499858c947f15ac2c64a3d88ae148a51dc6f50da128e637a86ce946f1614354479b90560e7c394c7290f3528d632a85b0946723f45154a31831a19fa47ec8fd0fa128be1698269052928b632a85b29457180435f4a298ad6289e2fc858a8e2b204438a472f8e5e00b2512c055050923fe15d825f063e0a0a396c72d003d201e47f880694470f6c2c5471384c61c4638987109443180435e4a1f86621b0221fc057050910ee2c588ff0fa106d60da81b70a1a142c05380ab087e10ec48b46e386d61b8a3d6c80f0f590d7e1e4847507f50d761af802106b926563818a1d131a18d44ca4a1d8da61b442a189bc931b0d544c64a1b85aa0aaa50cc93f08a9285e24083f4942b12041fd4a11941e18e431d8a109427283c31b86351423248401383550da5283e36786d106a62482506c101021a0ed2490c53f1241282e1c186ee94130d4414b4a0790161ab2502c183055d1dee20584f48e471dec3918a03900a1ab2500c2eb0d6927fe15a86b493fb1af44fdc97d102527e64ac87cc8f1f00b41ba873f0fda1e3a4fbc1690b7616a24fac57b0d5127ce0b485bb0af618742d44491891e12424f8c245075d1d0e135833b05291c8601687210e8527be19382fe93db1a9c2f749eb817e148a4f4c2d30d6d279e1e3840e93cb02fc18d49e38c62009a4f0c3510da5277e32f86dc93bb25f43e649db822208941cb49d987e2169a4dec6351379275e1c1899093ab23f43be49d38c9627462b485b0939f15a42da49cd8ad2192c2d949a386ee268a4e5c271071a0c524e4c2250069271e2db86b0938b0b4c35a449189221b724e1c2e50d69262e4c586ac9383205c3bd49bf90421b723e7c8170f9d26f631b802692ff1ab4325897e937725a436f49b990421b824dbc5c30d6126d61f684e093671c94403474d901e1d32410c8210e56200c35649b18e4a201c35649af8dc2125c36f473b805a02bc39d874f90221d3a4d6c27106820c524d5c60b12a9269e4d387789353114c29049a78e56208437049a5868e0c524d1c27105592686410872b0fde19fa4cfc3f3004d267613482d305591d9e19086c08e4f1c9c3b3499b8aae1144291499987ce13824cbc63b004d26562a086ce902b205c40a499386fa24324c8c269059a0ab24c7c4530a451e063948780931b0d4c013498b900a205c3bd8286931309a416782ae930f1c0435a47b9902e1ee24c2c2e90d6d260e2c789818fa61dfa4bfc6df100625f6411882092f7201c40487f292f3156427b4977880a16c24bac5690b1d1d8e400876292e70b64359497185fa1e16395878492df1bdc367496d85b21ad24b5c6250da125a6404882692cf0b9438286b28f4f20043d349658ae21a924b1c3ff0b61258613482d3055d257e37b895d86a21b424adc25f064e0a0a4acc8230fad255e1ed858e92ab15a42c6495381da152c23b84850be50d361a6802692a3130c352493f88ee24fa102c2050371253e2d585a9090618cc013494d8956250a4a5c1d10be925262b585f90bb9251e2b586010bb5251640987df90461f7a4a1c229006925062b585de927f11e4367493d8612147249dc1c1062d24e62bf86a8926f19a449ac6f50dd524ce3e78817100924c641c805710d11f763fb87dc925f05142d6492d8722158c378492b809e0a1a494c0ed0629249e05f851c924b162c3e9c7270fa5248e2d685a70b7e05b248ac00702a62452490c53d004d247e1a58912923b17bc2fa820108f2009a397c73b0e2f007c38b872e9237191c2d947118e22001a48cc58108a617ca48bc007122b007c388880f0e59244e316862b004d2446228890f8aba146a486c26b06760c52485c60b12130cc435f49078d5a2332482c3db1149240e003802d0e2a204439d49018e7600b247fc6bd11fb1c9440c48fb8d4a1ab43fc8823100523e61e583c90bd923de16d809e91eb020427948f380ce139a478c06d09cd) (q (ReplayFast.packedGroup 6 0x53612f814c89a70a1c34f84d30b1d2e6615682b104e609d400784f309e210342b2802f031129b626284c70e21269e5cc88cf10a622fc463886902a2097c4d388cd057e1ab440289c10f82224c5c388c90ad629b24d3c25f10a6234417b86b5056a2ea44648b8711260dac3e0831f134e1de44e0878512fa1e5c17f82fd0dbe2b8c28481b30c8a187c3fc85670bdd2ea615a825f10a605442b58a6d104a2ea44688bc786d62f1632a86de9787132c38c49b986d60b144dc4bc186d626e25dacb770d5929b63e789c10b1e29b41434b9997322ed446888cf10a622fc466886917460afc2a88553177f23243568805025e202a5dec08109e12eee2bb81b789921dda097c7dd04be15c43bb84cb09922ee42d986590e7a1c640db8147025d2ee60bd817912052ed65da88d0976f0c7c1424bb59732233c42988cd10d22e8c15f88c90caa26fa5d9c63b0da12ec62d585a703fe05b25d7c6ad175b0afc4294bab81020ab20a6c323029a0a0a5ccc8cf0d6216dc35a8b990a9e13bc1ff88d111962e8c32588c90ae216c43ee88290dbe0dac5d4c2d911252e8e3128ba3174b2b843674b9990d21ac42db86b511a22e945cf8b98974f08dc3404ba5856a0bdc16c8893063e2b8a5d1c63b0af61b440fe81f30b5a17bc2f983eb094e28623d6c7ad0e592e6637086dd06d619545cc4ba18af618942f686cf0da224fc0768546973f1ca44154b9d92d223225cdc237056e0e724b4c5710caa25a25ccc64b11ba2e1c44c4b97971a23325cac57111a52e4e32a88d297230dcc1b8872e971f1a9c1564b8d857e1ab25c5c2df0d692e260558916970f2dfc2a18541170b244c4c686d09707097c3bb4b8185e21ad25bfc6cf0da60d544894b7d84e606225bccb7910092dee38c87b096f315a43bb49a786d6269c3e04b7796ee0b1415d884696ef212c15f88628f830c7c3e04b75838617c25b9c4e7078e13ca5b8c5610ac600d25b7c49f095210d25b6c00f079e13ca31fc1d10c7d2dae037834f052d2da60e88b270bdd2d9e59385ec96cb00cc2528b638bea1ebc0e94a2d8ae228b25adcb5b16c3238c30088da96bf191c2ed4b5d821603025adc8e316ae236a5acc5690c02162a5abc56b0b152b4e56988dd0c0223525aac4ad0aca2d4e017867896a3160c13686a8969f1a1434585ec969b16043544b4b919a2d2645284ff10712d1e1f6842e968b0f8c2174b438c8e23225a0c26d0d5204dc14a4b3f852e0a74136816e95a717ec30588d293ab030429049ad801a04fc22a85f49013202443f48239022152c270481787d6003a408c4e701d613823f6c5370fd9203e04382ac90131afc19388688ffb0f241f387fc8f97002413787ca90030c9c30587f70fff275435f47fd8bda1ebc321479d82661e723fbc15112b51fb6289853b0f5e009a3e5c0670f8f0a6414b81fd02dd1f0612f82b702a20a0a3dec27304ea003a3d9c45307a51ebe2f681f50be91e760f8816c8f27053c4aa478d86ee26b200fc793003d001e3c980068eeb1e4c3ba402d8f8e00b238ec7c70e391cce3f687328e3f1fb438f471b8fda1c6a38cc8010e311d76400875c8e9320043a442679022099a3c5c8110f5d1dae408876a8e8f20443a34787901e1e323b4c80f0ed11a9640486a48eef205c569475b902e1ef23acc8170f0d1cde411873681b31e7406c47558f3a1e2a3a0c7cb0f8112663fb8498825f1fdc09746a58ffa1a9239fc7ff0d4912663d9849884cf1ddc133412f8eb604ba39bc759025d03663aa80d8805b1d0401647338e7e00b200fc737003d1cc6398801e8e3f1ccc00f40078e3e001a38ec71d000d1c6e38d80068e331c6400349258ad624924fcc56913f129960258a6494271c0c50949a584d62692588c5bd0d6d2bee3808b10840b0b8457d41db83b60812561c47515852cf6076854d167700941b24b3988a2146a4b2c5570a351ace38286b28ff7205c3fd8964966f11442f64b358d2e128434e4b33882619f23f2c7f70fc92cc600980a0965f1794290477d90121df23f0c8170fc12cb606d83b296570fbc2d74b2982160c52593c6210c46009a592c9130da12c8e0e483128e731ce40164b2183ea075258fc3390d812c7602a833905092c6e06a82848e6b007c3e38734963317ec35f491d923a19f258bc9fb15192c562df86b68e2b1c5400349ed93da0c4a589c04f05091e7e408879e96230d043684b0f8086037403b4b0d827604e41894b0b8026027a584c9fb0d7d2c1e0f88312960b087c18d4b038caa1b72580c1d106252bfe135831295fb0f942d34afb82d21d0a57cc54f09dd2bde20484ee95eb046c0504af38ab21bc2578c0ff01b60472359c5c50d652bbe2df86b29503182c4f147d795021f5a576c5c90d6d2bae22783d293c719fc48ec6bf102a1fc231fc31b0626037c48e46338c66278a31ec63d004a18fa3d1c80f0f4525664ac85b295d3008c010864095cf14e43698ae58a3a146c10080df127e009a4ddc10d022213c23edc9bb0fb52b8e42988cb11a221fc11b836b07392b862a18541004d2b7e1d583a505552b76011802506b52b6e21384f295b304441cb4ad785320a54074807295ab220c190889695a71fec3524ad182ba16a2567c10d09e12546335838f0dd924961ed892512a12b361c686ec95970e54564c5630ddd2b160a88ac514c52b1e08684f68e73) (ReplayFast.packedGroup 6 0xdc42bb47238e462fba3e2c4cd057e14043e2412f825e209c4d98b9710a52d262d6879d0be5126613a86a8887b1c5c39689010e22194421e8498825f305c46788531822153c0978c148bfb12d42fe867c825f153c61188bf0aa6154404588cd057e1ab4402880b025e23245a484ef09e210240438c29801e309e1398c258b061aa2611c08b0a72308628e8c1f8646139260ec2731271304660885788fab0c8c290475782161482399c7330ead1dfe0c382aa8647037402180708467097c1918233029a1dfc3bc87f50f0a1f5433f4c1b977a210a192c25f064930665de8832982f15e446788cd182e304637086dd06d6304260bc8b109fa304a60acbbd1071304e5ef88389823224c3818bc89637189436a4325864a2c6a607c4710e2d30363b581ba979f0f34251840e96ff051c1434a258c4a16b23fcc25f064a28922bcc57910d11fde19486bf03c20bf23e1c37306e2240239dc6170f2515e646888530e76214c3e1825f0af20c9c45f87f90fee1de43c0878512fa207c17f86e10a0a2a223fbc7f917de2dfc458825f064e0a143fb804f118e2f3c409897d0dbe2f2c3584b7f917e097c193852915122dfc40c4bef917e233453b832704be2a24356880510061d644be82ff0a0a1b823fcc36b112625b4391c8cd0e46233453b8327157a051c12f8285029a23345cc88bf06e20dcc17b8809151211c429787170e6a24043b787e90aa2280c3fc8bef1776186432889be93ff27fc2d447f98eb21fe2605c3f109cd302607380a0980f0b5c5d54c0585be2c425e8c285009e2f3e544852509c91f0e3e188d092e303e45f247f9807200ec1808777041e2fea3e1c7f90a0215e442987c3019a1cee15f82b7057a2f4446640cd84be0c9c4b8881910261df43c2897d050a0bfc36f86e1135e033401c866101f61cea4b8c25f064e2a2435f847112e214d406780d505fe1e26142877d0f111f0e1b588930f860afc15e8bcf11991f0e1b588930f8a25b446645358a6a1c7c3e147c594ee0c9c12f8a890d7e1f14601c0d518031c8c14247c588e214d43e2801f0e4605324b8c25f12e125ce2db8972970b2e141444bff81020ab4279827304ea13841e3800e97fb0b645884bfb8bb206ea5fcc3f10b5d2fde040809c97eb139445c4bf396922fc61f884e097df2af40a68147122d2fae1f584e097cb097c0a682850e3e00e43a980ae8ff323442bc87f910a6175c5f28bed04be0c9c5f586e1104e20943be8815050a135c5444beb84be0c9c07d82ff0f122dfe3be8b7e97cb175c429850117d62fb412f83270cc22f9436f4beb8bae214c2808beb17db0adc15e8bd097d7097c1938be9135e2f9641388250efa20543ac8bd5029a2a2417f853117ca1d343964be984be0c9c39987390ea62fa454486bf0a6214cc3968971829a07844b8877897d3097c40c88130efa1e145f282fe8baf214c12f8327119a0afc5cc88c7120e201440188150eb225f435f82fd0dbe17dc2eb81b30c8a27fc2f788c897cb097c5ea828500a602ba3fcc57906d61fe44b688928ff3214c1b883730a02233415f86ad0aef0afc12f8327100a200c40a89c10eb22a2435f8ba9157a2f541428471028e014c268872d0e621c643fc874d0ed215dc05781bb060115e62bc886897b7192c4374ae78da61b4431d89208fab078418046978ade15b438a45798af20bdc467869715ce22c234bc8d110a6097c28087d511260c7c15b86970f922dfe142805714232e2c41c49ff8af626c632a88c88f930c7c1b5825f0ef21e144be82ff05fa1b7c37080fb0422125c2aac7210f92155234bc85311a21f5444982b7119a208446888530faa224c1b586e10a9e1b7c322831f056e23345cc88c705ee2f6c57286d1124207e427c88a513621e6457185b90d2d1f5650888c702a22f945078b7f0bee23242b5858d0faa1e044ff4be59422231c0a8825f119a0afc5cc831d0d5a2014405880313821c9c4be828700ae20e45f286df14262dfc5f3c8cb0c9223225f2c36705ae0ec4116819502ee131e04082b0898b1314263871497c715ec2d44be18272074a5efc54f17790856105821503292f6e5ed863b12422b925edcae50a7e26f45ed4bdd8c9622625edc91311aa19244694bd98b7a1ac25ebc583038e17ba5eac25f064a016414241978022065a5e6c5dd08ca177a5dfc17703292e862bd86290b592e762b586030bb92e660a88723157916460a88590970b013c2724ae58da62b943674b7f96fe14f429f8b8496f312945614ae78a721b4c367820115ce269c0748027127e14840218b5c934f14e4272457990d2269c4678853179a233415f87231162214c45f8b79118e0afc468825f173215442a98579050a0c744b58bbe8af322fc2a985511162214c5bc88c7057e130c12f80531362209c35688050eee15e44648ba10c8a1b7c1b885730aea240a2bcc5530aa22eec2bc871517aa24025ccc8b1117e214c5bc88c7057e130c468825f173a22c442988d100ae20e45eb86e106ce0dac44982d701022e625ebc2bf10412f561b8865d0dbd2de615f84c304be2de43564bcd934e22c445f84c317aa231c5c58bcd10711d563aa882a97ab214c12f89ff17a71de42b487f893ff05444ff825f050e1f0402b8bd191262f3e5c08838979b13ec35885bd11492f2e2db8bc98c96232a5cec285063a25ac5ce4ba9857e))) (q (q (ReplayFast.packedGroup 6 0x146a631c5b1140f1f745034c6186820c4a62fc67d082e16c2068c3a101a20e7262ec18506fe0ac262dc153065a0a0a62cc1cf0bdd29060a88a410d59315e088810b062d15b62b6856f0e21315617986b498a7192c4f147ff8ffe0a12628c0a1013a040408f475788661d5c21b4c4f86fa1bec3774c4d87ba0f5c48b4c4b894a1482624c105023d28fe0a98a3e988f18a43138026988b01b414b4c438b8610da620c35706b2009a61fc34906962b8401384830d9d30f605b85209877206435f4c39862a07cc18d497b8cfa25ec356420d841a04a40dc4c3794fe0c641108b20986b05a42d44c1786620adc0a887a89537291448ac7cf0fe11f5e35f86bd066a0ccc23487788f531f443be858d0d431a841414461871a0c4a1efc46107bd1e7e3148627052a0a6407480268e57052c48a472182ee2a6a248c337087b185c35f44198ade09843bb43d98c1615a4325843d07b216c44fc872b0fb2294c23687cf102a1fcc4aa86bf0cfa035c0f4801f09221edc20c84b687b3192c21e86dd0ad2182c1ec84950e421fcc3f887d1102a162c35e83bd182e11b43cf84d507bd1dc616982aa8e43192c21e86dd092a0f6436f87d701fa15a4305867d0e721c843da87a90ee2162c3e9881b0d7a2cce23484b68ee312541de8406887b192c2b4860b104e209441487d114a620543fa89550b16273421e86bd0d7e19fc0f4812308da081c06b87170e6a1dc43af8239121205521ecc64b0ad2182c1ec86dd104e20a43e887f51666162a1ecc64b0c160f6420b867c87b3192c2b4860b0fe61fc43f787d1102a25f44aa858b0d7a1afc36f81e907b2035c3eb8c338e2e2fba618c52509c11f5e325860b042608244e687d70cfd3036171874297f71bec5c04bef892a03f44804be980a2098c14249738e0a25ca5f2c4e509ce03b44cf4bd596d60d3248dc57112352d8e3538b6297a315444ef4b99857e2e625e5c4f30952279a571c4ab13cd2a4e2a886dc8a1b130c28641dd824a07740dd47c38f86206a533c12702ad28c6296852f172127fe20f83c707ed265e0a88a9292e31ed425b480194521f264ee8a428f871fd433e47ab810e01c23cbc3710f13194c36f47858c72265a3c0c3db14511dfe32486de8ef312dc00f87b68e670afc5014579857e0adc44d4117822e21a227dc32b0d8112d6139877e89670ca421fc6130d7d10f64e6860b14622552200c57502f216ca108c3c9029b11d41fb412f977a0c8a08bc01111a103ce29c84e0819b013c274408d80d61392008c25f0af204bc4298211119e0c9c008870511260dac15b808d1162033437089af0dbe198421f80f31032204c40f877d0f0a1ca45ea82ff073e03ec399811681e70dac06686df056e0c9c54486bf0a5217dc3e487c112b6231c0a285b713fd033615b832704be209c412882b0efa20543ac872917aa2a2417f839f0a5214c40798be4811b0adc1b5832704be13340a6854f019a10045448819103e1df43948bbd050a0e7c0468838829b0adc1b5832704be2f4437040118af204bc10888cf10a61c2c4658011029a10f432586de887f0c9c12f82bd087e1de43c08785103e0bfc54480fb0a522fa221ec8b1064e097c41388250efa20543ac8a890d7e0bfc17e87f70a5214c429985f70bf6182c0d988bf0e3e1cd446488c70ea61dbc2bd89190be6112c61781450512014c26880af0d4a00a4096c12d17f505360a6854f087a0af460a443d829a13341938801019a231c2008a89102625f436f8bcb08370b6435b440184be149428284e505fe013c3c442338efa0a120a6c4cd064e097c3708827104a20543ac8a890d7e1fdc17f82fd0c22033c29a872d0156141c352812d0ae61c42008c579025e084438588cb119e214c16c8011116205342a78c15057a20044638b11032713ec452414d825e15e410888cf029a204c4be8a5c829b097c19388531162053421f883906e22a2435f85290a6214cc30985fb0c162e4446386510dba209441487590fea08cc5888019114a12cc340819301020a24027809c84671cd43b7832704be25c20a6c3270ef21e044be881f0dba2a2435f86510a6214cc3098b90802315e409782110e160b6446588cf10a610042a782331512206440d877d0f561fd460a86db064e097c15e8b1d10020a140a688c7009e2c44452801108362e4425a8c30883712542478a67083508ce2a78c150db60af421e85510a0a14bc29687c304661c5a21ec5250a9e22fc0458c20880304bc266857904221c2c16c88cb119e0c9c4298a5d104e2094414877d102a2a2435f85250c22184c2fd860b1192231c58888a5080220e42bd84e509c21aa40308273102d10061b88373064e097c15e8bef163a256c14287c30a6a1cc40a3805109661c64200843c8423214c12f82f70e021bfc44988cb06d60c7c15b8ae30f321e5c3ca877d0eb225f40a68abd05fe0bf437089af0dbe051c07d8211120219246064c2f8b5216b42de83f4887f0af421f497192b625c46174c318c2219f2617c301028e06ea5e8c827104a1df440a8bd0985b2ef44164c2b81c6047a611c2df0d6d305e3d28406982309cc0074bef857a1fe40a6871697370dac5cbc31f1735241e1b586e08f8b159c4b14757893a1302391cb5d0a41175e3ab851a825f04bc46645778c3a169a097c12f10a60afc39185010f8a22c448385d706e6) (ReplayFast.packedGroup 6 0x199433380349bbf16046eec583001d1cae18c831302121caa6edc15312aa07b41414a4f85b6293a6ecc61f0be1375e29d8537004d37560368dd381ce13926e8c25f057623ea674c56b19d1373e16d8baa97d30ae45f44dcd8afa15fc0074dcb98821b446e4c1ff0535371e3768d5d056530d60b48c350b56120c6624dc583fa03b41b04dc3840207fc14e4dc180d20b8c59f4dbf922617ba6dec0271242112428d4dbb894e25e629189790a3636e60708d7e965304445944db78a6e14820e9c5f30bda088c0e94db58bda17c42c18db38442074a6d8c53d0a7e310459247878f0e1b3a6d7c3f117e2169c2d58811090a36b60ff80268d670bbc3594dab89460f3422a4da9810e0aca6bfc1071afd369e0888da5821214726d1c0b70631368620584ee81f70c8463f40ad8a22142c07d80ac9b3f19a43754d9d84861a6a6cdc085001d3666086804c9b2f045c4304a1b830a286a6cac1b30bb927ee54a89fb19f1364e1ff8a349b230f6c4fc4d8f94f628826c6c1fd0625362e32a886c9b1311dc22b4d87910205444244d858a46146c07080c09b0700842a64d8180ae35126bfc0470181357e3778d5f0dd535f62b4858a9af722c429488be884b108421284869af335dc291851b01c211f42a64d77893611cc2604d7586be148c28d80e1090215326b9c07f09e135c60c282aa9adf047c09080e3002602726b6c0e906c935ae16e831b027206226b4c10f1ab9359e1c98d629acb158433686ea9ac719bc3764d61886610d423d83fa9abf04344a64d5d844e00d266bc08909e10cde1988336947f09ec668444583161112008c27b00210fa62c083e8901f181451f467384ea203a338c0dd004d152633880330ce515162a280230a910cde19c833699a3062c08b44458db2045a008c6d900210fa622283e894830afc52047fd87961ff24d6c6a7135933362b58cd0958b0adc5624b65895a2d9251ac571146931762c18ccc87bf0b5462e43bf877e0f7a230c27108c104b60f0812c97c3087c5f045998b32335a653c133194d356e219849d086d35661a086d29aaf0b341c182aa9aab021c6524d538012058c56b4d5180a20a1a6a7c271071a0aaa6a6c26901020b441574d4b81020b5c5be4d49801201c267ac26915ae33d40048ca492cf16dc4b34d478b6e2ada6a2c3270ffd350e17586b69a8301b417382989a7f0c9c35f4d3d85e61ada69dc27113e934e637d86b09a6f04cc0b74d35868e1b524b1c963085d34ce04089d69a6301b42744c3b83a217ba60bc331182e30ea1d1c183055508ee16e86b484130e7c1d18209047534be1be86ec9a5b002469649e18dee2782696c13115ad34ae1f184e08adf15bc091858c9a530e0c50d4d278cc21b7c1098d16887b0ca421e4d258f9e162a691c00b00e1348638289b69a3f29f436f4d1d8b8a1ada68dc9c1051507960f2823a9a330dbc3704d178ad216ca68ac2690ee1344e300856b1456163418e814505293446098816e9a1f0b143564d0d8c1e1cb2685c61f0d9d24be2fb892e9a13034c1cf4d0793ce13ca682c52f0a5a1c5a3fec3eb0ff9340e19a8d018a661b0267fc3d509b932ce1188cb296fb0ab45be82b099fb015c1454cfb86da198436f4cf986421afa24bc48f092e19f267bc4530a3533d614c804115ad33ce1e7840e99e31c0c4f04cef83ce0e72676c2b3033a0ab2675c0bf063133a6300858c8877182c21d4ce78a521af2672c31d0515338e02084f299c315942784cdf87960fea66ecaf90db9336e05f852099b30f2c1fb4cd7879632ba5bfc26116fd335603684e487d3189c1f485ed09560f4a669c37719a603744864cd3859a0a5a57fc34715fd33462fc85da829b23e40a64ca5994a0aba667c00b00e533360e885f2998b0a6414a80e91989332e135829519930d0c1a28026998f09b42bf8299052a16a42d580e90906331610080268f1308243c44cc38d7a1b04308832b0e5933062bf85ac978712140768026899313245e14cbf84d6311265ec3490da132ee36986cf069626f23c3c91306b21b4a350c7d10efa1a842c74337864e0cdc1ba87870e5932e613687eb84de003a105c6df135e03d41058900803f007c3f58618996f16243504a298d5a24cc5144c4b9896147265ac0e900e132ce11a872e996303b40708316995f120c1fb4cad81ba1392655c47508a932a606f80c094e703ac5398546994f07c40e949178c6e1b423c9c0e702391cae07080c2832b0a5c14d82e902dd053e1ee83d70e5505262b4814f029208540ca414992aa1e4c0a44195977224040ca81e70e2d08560bd82150b65053e0a781498292245a652cc8b0559328e04482ac865b0cb40a9828a958b0c7c12f8ac49943154c3704c738312089c6394c9f87660ebc3498706993b0dbc3974c9b8dea1bba64cc573192f15d438c4c958a3612b42f64c938cda157437840f581ea03dc3704c918de21a143774c8f85ae323604089a2991708940c44c8985b2261a643c2370662278a642c2630eed298637e8a609907084c103839c944b15ec5124c81868e0a6a63fc5290d8131f61c7831298f7198c3874c79839e0c6a63bc75d02ad31d624a85b098e7087c2f74c71839e0e3c18d4c6f86620e72636c7050b861ae232dc65b0e71164630a859118d711b435e40ad807202b221fc337087d31a62fb8a7898cf0efc2204c658abe)) (q (ReplayFast.packedGroup 6 0x20544be86df1116391e47188e91c8e21d2765c34d0535341e77d830f0b2a3b2c1cb80331586341c36a852101be12640604d079df63b2c1cb830f1a0e16dc2df82251d1225847644d079e063b2c4b2830f1dc6341c4674ee3883e0f947714d079df60e5c0198ac3043608942d183671a0e3c1404082af04ea14840608ecf01b6026a782c0170352045c4348877110e0aec7824d078546341a782cef7022e21a435688771366079a781c30f0b2a2a9a780ca5514693bfe44185fb11093bf647185fb11d13b2e2ac8eca9df700c45618eac949b097c5264ef990d2004443f4ef7822e222a766cbc5112d3b2e187859512ca1aa428e851b00963bd2187cecd12ca398405f830f1d953bd61e4800e9de709a414c4d879b0e2182778c37f1dd93bbe16687c69ddb155c01a4eeb8e0a25b2774c4f11dcf13bc01a8087081a003a772c41f07c63b8e2798ee1810e003a76fc65511c13b764418881110e28a44424edb85ce0a5a76cc42908f612fa766cecd1cc2042476bcecf09c93b560b882029da71484758c0bf001d3a3e7588ec50dc2209c4d986ad1d1d28261348a089da332a436a4ecd92ca3b32767c0431d413b361af852113aa13cc02382a71d97003c1e586a8944f23644708a2711cd2b4e56986be96c323bc44f8b611d8a23f467c4ec9822e21fa763c3d911c93b165ad88ee9d87008c012836093ab107c1e383f892cb27544b28da71d5d3b0644a833110d53afe0af82029d6b1abc5a049d592ca369c4ea80349d130dfc151870b0d6932b65698e8911b127564ea85831d6d275601789d5001232b473049d592ca00344ea8eb50afe168c75d8ebf006a02f4088851f1586112c0e883f50bde16e433c4ebf84ee089475ec1cb02853aee1c7839100693ad64ea896506be146c0888eaf871200d2744c8e10bf2239a563c8ef1d12217c687889e93ab003400489d50b2a0fec1af80230e46146a4eac9651d5e107c4ea85a31d6a2b0c75b803502223adc56380349d7313f44184eb7845208842f74eb58a36044401a89c9044209cc0a149d5801a0fec1af8ead00462752759c85f11de236c44588e3113e23a411b864706422a024eec9dd11d93ac63e687d312fa202c37086ad11d93abe00683f5004611d44ea8ead8222042428f49d580122752755c3951d530e4c01a4e8b8022222442488811d16220a753ce9f022e3a96445888107b22212751c2731d2e01bc0af80269d4303740604e9f822e2222656ccad018127be12f89ee80ef027404f80e300ed3a762b885b29d3715c445a4e1d8706387274cc98d0da93a5e1a68e95859a0a52749c41f09dd3a462c78b5910da054442b4e8f91be235c5ac88ea9d1b0b8c6224e8b8c0229024eec8df11ae23ac5e289dd16b13a264998b5a9d073a0c4774e8784a63a16384869a9d0723b442f88db16c2290443a4e8185d20a5273fc72511a52e562b48b94989715fc552496598962594251851909dd39f636a86cf06821c3273dc3d9118d39e614a829b05ce01ca73bc8e711de238440088d89ceb24244494e738696009a738c0b701d20c625b3c02708962d9a6d1ccc91b4539be0868107063539b629d84e49cd7008c0128362940f281c68b4e6982d20b8414e4e6789e613c42548cf29ccb05ec32cc6590b65398e1d883b505ae047248bc357122d32061358c809cc3312c56185209cbf14e457386cf0c4a1e1406f80e91cbb312c2908ac309d1384e013834d1c25396e01780310ce93966240834c9caf1a9c14c4e5591e201b4272848115c231040b2829c971301fc01a40a7814e2e22729c0df018918d637a86349ca301ec17a4e4f932e17e454d4e4d821609c418d8b2903e607521aac96f0da60d543c24e4b81020b5c1584e4987961382723c327163139160c282b29c87139c40880709c8302045de82db1c7f2dc471ec185056138ee12281a89c730b6c00c80989c6f0ddc18a4e3584361a6a4a1c4ad0222250a719c08709ed38c61c0837f006938be3ae87309c5b114c0e94d959b2a0c4a715c3210bf638a611b89e29c4f00d41c98d5d0de138960d781ad03ee095a711c269059e35c2710c3f309c12b5e56b8e1f80e600840b74e1d8e1e1baa662c16b198a16b270dc38d0de1386610c8254996312143808cb1076a0ec407382f1004e07d470bcaf1062d32c624281fb004e03846588315042e09dc12a861f03a9385617783b10766092c07380268cb7197432d4e1380d20a5a708c6930d16080a1a6c34f0699303e0bb8d4c8f33147428d80b70896009a0f3c3310f3220644138c6f073e242450f81e70416034c6074e0f85be0b7400a4e0d86922c8a705c5c91c130b7435b4e07859e09a46624e05907a0b1c44b4635943a18d47004e038b862ada700c6d10d9e15046204dff82ba16aa392c6550e4a28b26fec701170d37ee0ad82949a0b1b4c36786358c6a31025e9cbd30f8128c64028803102a25f43cb8d05146219445494a3186e612cc518873919853416401897d0f2e201440a84b30dc226bc2a987391202341466141cd839a00d247dc57111f537e618c8109018537de33a86f09beb0cfc19e80269be70d2c6f8c349004d37be36986cf06961e126f6c03116a537ae37a8deb143a0d245704deb8dea32ea6f4c56b145618044a24cef86ee0aaa0f6c1ed19dd379e061802702120d246f2c1c50625378e1888db29bc3) (ReplayFast.packedGroup 6 0x172a09dc24b027e056409d8203075606a266ec60b1a7d283604183d5141a3cfc292848111fa27fc5ca8be71e16209466e4f3f9d8a3cfa7aec16505293d5e1ec88989e7f0fec1af80230a363b2e2908a6516b9283679f8a0d13ab275479e4ec59eae39847b184e498cb129c5614b6381061732506cf571cc213942af8ece8107020c7ac8f851e9a171c23a83f90bd33de44d3408398ca05341ea8f5d010617a42408a1509be375c4ff8f4d049e24cc1a68b631d8a1a141da8a0d020a13d2762c9331f162f5c007826f010a01325b1c481069a28546eb824f18ca05345b186851d7f0ed41d882e30f252d8e24083f7142a375c26f8bd716c6144c7494b6396ea17c45b18ca71d9517a60418f5d18ca0f5476285d708960d7c7a68f810d0e17a449984e500de019c1a680271d7e003a7c0cc651d8a175c2258f4d06be3d741ea84e5126601bc0338f889267045c44388811092361c43082bf12653b167c78ec49efb0c9c1804ec598ca378463285d1083e3b142728f7908a202ec3f5c4f30487010400740bb8b0607342f740839eba31941ea8f910902285426f8dd707ee3d3421482430106191405d85e70fd63df205dcf49001e02ec291854f021e3e04137804c9e93160c0e385f28107090c3848f8b17ae1a6c00781ef0bde020c7a442438e12378434d81ef048617c422880349f233e147c7cf4d0b8e11d41fc8f8d9ef213927c5c0b101763e267b480269ca30acc1558e51001d3e1e6bf84f49f0b31942e8841f1f071ef47bd4f81822e221c4458f7f96ee26fa7bec117110e22046c38b7712671ab449989749ef713cc35480871bb93de628d8f630a413dd628e867100863da65eb800e9ebb3d542ac8f609d1f0aac0078187006931966328f591ed23a3c20f8f591eba3dc673089a71ec7042c7674f5d9eb23b12747cc651eb23da410883f707f214840118b5d1d17010c4d34db79b6e0ad414e8b769b6f3a3c3568f5d100625f45814c659ec631940a68db7083e171c5ca854f07aa3dbc7b88f771d16221c4ee82cd022d3a2e5ca8e8b1ee93dde2ab855b0ce600d425a800e9eeb0ad474786ad100625f436e8d8b059a3dce32a8f5c9ee30f5447687bd11fa3a0c563855709e614941668b6b158635fc2904f6f942a3b161fd835f0a42008c6bf84f29b6f08441fb83f9004636dc5ae8d7f0216012c2e885571c8a00d247ec8db11c623bc76288fd14413db67518f6b80ce003a7b4c51b1eae0d7a7b3c8811106361c2b5858e9ecb22041b588949ec73a4c7b0c21107ee120428d4f5f91120dac44e49dd910e226c1b589dc9ebb220c1b588969eb705444394f598a7228527abc51b19c600c45614c6598ca3d5620f8f3c98cb08441fb83f9004612046db8c6514ca0302788cf110d82288456a4f4b85ca0a5a181c30304d63d2a7a9c5b70b860fda7a8c2210436080a7a7c5fb11313d160e485f29d130f2c552414d9d123bec0a684811d1227fc1c48f449e9b16ec2e383f69e9709dc0b84f498d4e160c7894f47806a378422885f09e8b0e2c7a1ceed09dd3d062ac8f3d129a1baa79fc48113fe3cf62ac84ee861f09ac1874f3b9d6e07242f785f308a219e278acf1511d53ce6490834915cd3c5646f885b11ca226c4388f0d8bf6191c6434303861a0c0c1014e89829a3a242ca8f0d1d6e3c5478cc7bd0d513c56006896516ca044401a4f0f852a0a7413780728fd71aa45a887ea92cb002c22989649e1b3a242ca8f0d078e3c3a786cf151d12165478c83f10aae1aa42078f0c9e6f23d45a54eff9e6a3bfc35e4f19829a3a242ca8a17083e3c3a78ac14d1e323c5279aca891e6721bc546886c9e630a6c14a82d100e53cbe07580ed05353cb61678ef29e2b0534796853b1d120fc42ca8f1509de2f3c3548aa90a453cb60a68e93142d3a5e1348e969e57050c0074f2984d20a6a793c2d11de53c7e1348eee9e2f0c9c19088629e2701340074f1191021d9c44a4e899d12053478f81110a26155c778cd0700693a267788f1f0222053478b8f130a7212044ff855709e600d4744814d090227fc77884f30b8633647884ef19e3e153c78b814d1e2614e4292836707aa3bc46568e770d7a206440987d112fa1b847624f25853a3c8e0af800e9de33c5c0a68f130a723c7c08885571db23bc41cb87091c6b08a471a4f218e16271278fc14d09023c764ff84ee9e3735fc2914f178ab2053478b8f1980160f244b24f17829a120474983f69e1732b4785496592ca148a78ac03102122b0c2914f13829a12044ea8cdf1e1d3c4615386a89e1f1aa4786c2a709e53c2e3e788150d7a289a4b2c0e102120302187ccc9053505366d3830f1dda0e240a6430f829a0c3c4b28ed799ee3ab6493800e9b4b17c41888520829b0c3c0a685951d6e36940888eec9b4b0c3c0a685951d6e2ce66d28b39006905364b2830f1d5a369c671814d1b4e3bb2671ced70a3905364b2830f1d5a08a468388f9029a003c20f8ce309c93b1e46b88ed1d8e23aa756c35f1d5a341c01a851b16ca12b466f80251b69341e1148b751b690c3e1878efb1a0d295652a8bc49e13249c77a851a9e0b00d42528cda9df716545524a6b84de29aa5eac269059a2f5414a4e479116391c4774d079a0e3bec7788f049e0f221c476844510b53c1677d8d0712ca0dfc77443f588ea0f241fa4f038c962212771c8051006)))) (q (q (ReplayFast.packedGroup 6 0x20c0a689270a3614743cc8451039230fc0e480bd124e24f40fe8ddd1e5530fe18986a184ee003a214cf551faa3d64041814d08522de429085d71d061a842e383f90daa30fc18586850d263bb475ec18104551a86741808308523cfc7ac851f0daa153c1ea831d06822344742887111be216c35088d69d0b2ed440287cf172a3dfc7e78d8b0b1e054432a88569d07020c2148b790bae3f5413b814d1fb63d547418f4d004a3d6479f851f010610a45bc8521016e175c2a78fd5029a0f5418e830b06ca09445198fd90aae00d40c0822b0c8a1a144df82b5076e392c08e4a3391b6238c51988ee9d073cfc7ac851f010610a45bc85d71eaa3f5413b814d1d060c4c586879d02823af2741cb951d06153c1ea831d1d0a3f3c7ef88df146623aa742cb790a420c2c5ca8e830bae09dc2a780090d5204f42ab8035049208ac32288cd137e0ad474744299eaa3cfc0418fd504ee3d640a68f610a363f5c2148c65038a0c4c1a481f9067a3a127efcbb5100a1f3c5ca8fcf1d223d6c2c74fdd827a3e827aac083029a147c7ac8fd51e7e3d545bc85d71cfa153c13b83d51cee2d6c569831d1fb70c4c0e58eec96b7206440987d112fa2d6c7c4cbe70db93d5613b851b0a3a0d7c05b80090d52139409e8fa100e13cfe7ea8f59010605347c480bd1e7e3d542e38211121e00d433581cb0302091c1154f559eb23d542e84f3f9eb23cfa7ecc8df11d628cc46b4ebd8aae3af27ebc51b0a3a11d405b80269fab020c7848fd396f23b4a53dc6a9134309e40074649948619244d04a5b97ce29ea4a2c5fb128a2c62350c1510af219543508a5a9eb73d6c42e4b078fc21772506c331163117a60e8831a8a3f020c0a6826b0bd2147c24084df1bae3324583830e8a3f17a42728067010628347e9826b029a3f541088f610aae147a7eac06f1fa609ac1f68cc9004e0c4c35481c5039216127e9c26b16a716543544a1587e60c3a506c0830bd2053466a84e500de019c50683ed169528361358cc9004e0c4c0e2800e8bd3020c0a685e90902285450b8cc914fe02fc5a949d590161f7451a45e9810605342f48cdb1a6a0f547ac83fb07f2008c4ea85c30b92003c62e8a0d063a0cec5ca8cad118e162c3e987cf10361fc4569885d11ce238444e8fd18c8e2912506c26b062604cc7db49d59eb2020c69a83f9029a17a466d826b07aa28342e3800f18ba275428d85d70a9e155c01a81cb06260c7419d8ac71f9e23247df8a3394662d627dfc8eb10ba227432a8fbe9f9f235c42a889517263efa4eacf5913a928367ac8083029a17a466d826b0b9a146c2eb855714193f36693872e958f2b1c476451f933a0b4c28f8e8e9f87191c7144ebd9d7a00d27dfc2c5137d3ee63318b669eb33bec0414f2198ba003a33cc5ed16c619e25a9c5a304d60fbc6648a7f016e3cc22f4c26b08ea0d7c66485a3062629fc18780bf0ce2071477a4083829a020c7dc8f911e423d6436786d50d5e1bfc38085e915ba0fec7628f7716a517a67908f911eb21b5462084750bd23c847c88f5901061b541ac8c4108ea3ed436786af07f217243548f791f7e395a792c1171f2a3e5c440884910c221dc3248e4e9e43020c7908f911e4a170c7a9848104223e32792cf211f223f0c7c88fb9010617247538fcf1e420fb404185c91f220b941a687cb1f9a137c7928dd69f9f020c2e48fb91f223a9c7dc870b138a020a7e6cf2109ca3f1c79084e5083e2d443f5486b802221aa7e5c24319492b1642f8875158a227a790cf911f72020c1fc85c30b923a9c0418f9107f217242e183fb1f7205340128f211f930b9413487711a223e927e3cf791cc22b0c7e2c0311d9d3ef620784f29f733ee47de8f551f8708441fb84811f193f0613482d31de61aa47dfc1370f8d3ef6041814d0b7a3eba7dccfb913a93eee427888f10ca2b163058ac4930715a40a889830f813ee604185bd0b2a285c1fa85a3185e008c7da86a89f6f0a6c14a82eb00e53ed629085d715513ece3948b969b27364c2774fb1979e13ba7d7cf3d15e612ac2074fad8d823e0678b8f8110c12b5636086bd15aa17ec442876711313eae5cf8a949f531f744df8a350a9e0ffc27b4fa7920e2f7436e4bc790fe2f1c4494fa584d22eac67a4fa3806606227d0c2ab012a0aca7b9cf730dc13e7e2788f9d8952103a7cdc5fb0cfd3e666bf851c9f2f2214008886e9f2b220c008886c9f27011c007451f821e041c28f408381063e462ca8f18834b327c0d283b4992b114464a42418386090410141cd839a3caa7c7c269059e0a52795c5ef1aba3caa7c4c51d0a4215745614f8585fa03e405741bb86020bfc10781ba9f030cc443b4f758cde00d27b7c5590ddd2cb606f8b2c9dcb246c46441559c5e0552506c2cf1d1d020e5068f5901063b9401885d71586112c36a898d0d9e3e043864f498b06090a772ca0d1eb2020c2e5841f1ede0fb43678ce31d3215643864b638bda088c2f94a0d9eea156c0418a0d16c6172c7ba841f1ede0fb42158f8509ca375c2898f491dc93e162ab80351f1e3e240108f85047e070c2f782271ef6011427987eb00e202540ac81a89f0b019c0b28035001e09b40e18f85001d3e2601380651f113e3e2c187ea9f13003c1398f7a96eb19bc5ba4f858302050a7bac0831d26172a5a9c51b08a213946718b531ee93e060418f3f9eaa) (q (ReplayFast.packedGroup 6 0x323c7bf4ad591e22d2a1fec5b9154a15f42bf83fd158f38cc6e647379872375a0a3c14704c205e439b4a5f919a16e428f4a5b889a00d2507c0bf062927ae0128d828b472ddc5da8803136625f42d149dd8a4611dc664893b94fe0c6411081d48b473b3436f8d8b178a079c47043fd979e27ac007414d946a237a06dc035017a148a041c14d0106036c24085a31d260ff2499c89b066221c247ecc411e61168e77d8f910792053406d83c70a4603847c3451988a6003a184c6c10d7a3ccc14f83311e9d0a7e4368a1f112d075e7a285170611020e06d814d09023c742ca83eb154a020a0d2cdf503922c040b8824f1bea080a0cec1f30be505360ce80db0a2a144c240814d034a15642ab855b03ae14642de85c919be00d433c829f0b460914354826907f5168e2a6802101d603b475382d3167d0a7e2d1829f1241168e2a680ed14bd14660eb8559033a036c24083fd0b2a2d4c1388aa71929075e06d8515029a375c0eb83e30612020a0ebc0db0a7215640d28513090214941ea851913fe33645b08b6311a22e542a781d68a33036c6eb8515029a2d4c1f58083039a26821fdcf251ded09163808a0e83af3e247858824834b067406d85130a9e1204292814d07aa16dc2e185c51ea627fc66c83fd09be14e40d2855b1e862dcc3548b63154a3f0447e82a10d6a1c145ad41a58df22b1a0cec5190ab20fec0ce8c9f07aa06942a788d1118e232c40088c8834b0f9428f88cc833b14640eb814d01b614540ce892107f630fc14f8c9f0796153c24083d5048a0ff42e38a13034a23b45538b5a834b153c4688b9507aa3a147e78b57104e1f444d9858f0d5a05140d24245919a067450985bb0b4614640a680db0a2a248461f829f193e153c12281d711a10a7e1a4893a83af036c0ce89210aba157c37a8ed9006a19ac6ce419d993e14641fd80db0a9e1204292814d07aa153401080e701da0a7c2ac8c3f033a32b473b88fd14b61af20cec3cb001a0f9455281d711a215242e98f89033a209440a8ad5119d0a7e06d8481193e153407680e701d6008428c83fb001a14542a78525029a0f542ac829f07fa23f42e3816f14be24cc4ee429f8a3215641fd8c3f01b6120464f854d01da039c0758021079600342a7814d0b4616ec55281d7053d327e1fd83e3078e3cda5aec5151bae09c461c451987f60f2c06d851316c630fa1fdc0db029a020c240851907f62d4c391c2790d41146628a8dd7061307344d08c38839b09dc0e2831a81b7073400583c907960c2406d851a86131b5429085d70d520c2465440db8ab2146439181cd07920f2c1fc80db078e0034005814d187e3b1464f8b5d0b9213cc0408ea7138a1c2c13482d91f92008403987c696bb0ff40118fb516ba173a64fc5a30b7e32541698fa4992b16fc7644c3f8aae156c01a4b618ab63d0a33bc4ad0ced2d7616e8d708e4707341e4851901b6002c3914b5b96ae045c41387d11ecd2b1e2ae855f0dda19ac01a47238b8616dc7c683fd00461c8a06dc1cd0792036c28d47c99eca2d647af40db839a0f24005851901b614842eb8ed08a3f147c458424596ae209c4d98bb50d5a069615a8fa481b715640e683c90a4214641e583f90bae153c0a683d5048a2d846568e7701b6155c01a81a516b639d47118868834b2b1c3e4887f10a626e444940db80162d7406d8ca90b9a1c1c0d24b61829a073428c83c907960fe4122852100162d7406d80210bae32a47bc854f001a0f544998c3f0b8e2d840b789dd9b6e277261fc14d039a14641e483cb07f214840058b5d048a008c76283fc96c32d844454933993e30fc2e382cd126530fe2e884c784a20b541d742458792175c1f28c3f0a9e174c2ab803511a223345f389bf056a2d2c0c284c6833b09141d7819d045530fe2d1800d00160f242908b5d0042075c06d85d719523de42a785bb0aae00d414fc29f11a223345ab882713663ca45da4b579ee61b7214fc249076a0ebc342822b053e2d4a3e4c8df11ae23942fc87c894671b541f38df08f93237c46b88e50f922d5a49ec1850455147e27c88a48a333a240e64429893e12b434d43f98bae32545b18034839b020c28f814d0a320734493851b1e1224f477d835f09ca2a947ee8cb4839b14640e68429010605345bc8cdb0a420c241fc86cf0d5e1aa4007813d05550fe60418519039a2de42908309016e336c214851f029a3f4c1fc8b530d5204f451983fb004a0d94569c6fb12d928ce2728fa11969289e37c895087f3020c28c81cd16f21484184831d0a9e0f541fc8b53172a28cc5f386dd104e20943e8881515a6289a1fcc1cd0106147c214851916f2148405b8cdb0b6e170c7a983f9004a0d943828b8114f514660e68083029a14647848fd704ee379253dc07109c914665bc85d71fa609dc7ed41cd810630fc28c89270a3614743cc893d017a07f4228800f0b06073228cc14d01061464769814d010614645558a7a987f020c0a68b011d5a05340418b011e7e3b4a214c4290106053461f85191e563c147414f2b829a020c2148c3f0a323b4c214814d010630fc79f851998ba14642f44f059da62aae353851915552c0613b8b009d073cac23a8f2b0a3217a44d0831b0392073c01380e9001e3a0c7824f3f8a32268418a4f2b8a420c2c2f945e984ee17a2741c10f009937762af8279017e31c47824c3f8852) (ReplayFast.packedGroup 6 0x2e5432a829f077b1f644128a351be21b7214fc6550f9e20543f08117118e33a451586011b0e0c742ee827106ee3252066c037172a14042d18bb5100a202c3e787e10fba033446c88e11ebe227442e8fbf1dbe21cc5168a351eb60bdc1b6880f148212545f7858f0c061dac3c583bd041a11044a040cd806e2ed440289c1102a1f3c5bb8b95099e1f24469889710da215c14f8e910662054429283d5019a0a2a3e4cbb510161f7432a8a351be23dfa26dc7e1102a28846c18946899f00dc5da880312fa20144e088150f9e2ddc26d8655099e2a5478b889510962e6443144cf806e2ed4402881516ee1f3c4e084db0b46381c40a87cf04ba09c43fd8f110f92133c43d4e07806e2ddc5da88050f9e20544e084db10161f7451681770b460d9c15582b301020bd226dcb9511a6225c4368857116a0a7c748833102a2136c1454cc5810e2ebe204800e9313009466247c59c0e3b0c7c745a1858a0b1c416445f8caa220a223c06709d100de01b88d0829b16844c44037829a384c5d78037088e15ec31285ad08be239432587c502ba059c0e989210896369e3678e990e191f16443885b0f8a369c08b47c5910e239444d8e77152a0dac2d0882b1f6621c222fce13088e2ebc3e285c108bd1f16709814d088e18942bd85ad175e00dc3e28ec91b4f0d444c4c16b12422c6a3e2c57b1cee07f42d0816d04e61aa22d0c1fd0c4a15ec0b18c410896074a223c8cd006e05347098ec504d216843e282cf02d20a647c7835918821e1429e85ad0afa15fc7bc8243088e33b44c48da71391168613482cd06a20a542d0816b12421b523e2cec50f8a209c4d98e848f8b00dc5d78b571d8a2f9c742854f0f893b160a68e131d8a170477bc0f30a3d3b1601b8ec89cef1c345734e478b82147a546c857148a225a19bc7e51051053654685c11cee00dc5d7833711da053454685c11d892a3619b8037175e23b45468ed11ded2a3642f88ef111623a44718efd029a191c55a8269113e0b34723881516322a3418e85251df60a5a723c6470fb2391c74e4efb8ae21f842ed84391ef1391e3f888051f360644356414d91c615c4474864711de3bf443a8e47102a0532298c5330a621cb2714c673001d0cde19b88cc956b0c847144337866e2ad42e08e769dc715f42bf8ee0956b0cdc5d78ab51d093b6603d800e9da709a42d682990afa15fc7e54ab59da2200c4be8f890a9e2f9c3e2c80b0fba2a9c3e28ac68f3f16843cf4497892e12543f98a5314690cde01b8baf066e3b4c2e08e9f022e17047cb8e131092218432582bf137e153c4248861057e1ab440288150af62ad2769c337175e3b16709845f8af61aa41398275001e147c22f8811188d24be4e088151a7e24bc4ad4ab58d5209cc13a800f19ee117c2928ab4866f233c01b8baf066e384c2e0887f08d2153c7c4851f104a138440a85251e6911a65de8b4a866f3a7c08b8f951f2e17ec5f3884910c215c415f86ad12f626fc402880b1dc620543ee80fd16322a347328469066d2ebe7628baf1da315ec5534ecd9232003a762c0370b763b22757c32704be0bf2756c2bf059220ba744c4ff10612ebe7448bae9d0b1ab415a8e849d1316e473b4e8584d23a0e553857d0afe165c7e58e569cef2a9c71bc57d0afe003c0438e669c27167c0414baf806e16ec77b8f071b2e2ebc08b880b0fba212444182bf0caa28d44df8df187fe2be26f2cdf516f500de01b8593154936de5f386de99d71f842ed4b7b84e238da5a9cdd70a39283e2918bcf1e790ff62ae8d9e83af0c5428a8c90806f020c01b83fd0af616b42458a0f16a6117c0eb892116360d2c013844b19b63c820ebc57b03fa3cec0eb8b1a96a715ec2dd86850f3a17ba507cf390d9d0ff655283fd006e39f4490834915ce1c341bb86a7141e373258bc38b1d5d277613b831b045602f401a494584f233aa245cd3502d6248201bcd3b006d117e22983d30bda12ac33c4037806e23420a6c7d90fe220142d8867d0d5a105c15f88ad0b82217a01bcb530a022f9c4a28db70ace27742a78f89104e20944148a530fc21fd458b88e511d6237c6e6814d0e4a17ec01b85db0bba19f4245845f078611040948b7a962f153c2cb857f0afa09ac5f389bf056a0a641218b170b82399a58bc57d0afe090c15a8ca493bb09ac5f389dd162d27f64fe86de93bb165c2bf826b1bca0ad4665802513ba37326f2cbe70d5a200c4be8dcd0dbe0d9c65a4db7953225124eec26b017e27744934da988120f4a4a2c083128a1704552857d0afe233428f8e670486139a58bc8e511d6237c6e68cb5124e0d9c2928b170dbd367628e851b016e11240134d8d87fe29c26c5c8e114e2239a6c1c52516c310e428d494596a62f9c5b08aa50ace1a9c2bf8dcd017e32d418d8c39062a153c0d981d5063a087c6c188e511d6251446f4d83937e0ad41554cb5817e249c61c83150a46375c07684770a99327e2be800e992b06cc1894b6196c20ddc78a4c599bae1382537c37714dd2d861b383770b452d6e1718e1296a70ff42dd808316a609ac4fa4b538af619945a980350b5a02f43ce891916b605b41c585e896b707f40b089a106312d4e3338c5894bf36340b6466588a219942f643fd91a20ff42a785b90b76020c2ab855b16a62b5452f4b5396a6237c392817704e22a946e68eaf1b512d4e5a588c90caa))) (q (q (ReplayFast.packedGroup 6 0x1e62211c0370ba2153c3848dd7039217bc353801b03f2108c34d40f7999209ac270801b9bae07243b285f0800b03dc01b80030ba2001446388530c3e020c00d44cf891a16c200dc6030036133c3c547658a2e0c62267cd0f1372200c43d897d0dc20d9c267401b8ed6343c401897d0035180e30f844b097a14f4243401b8dc215a430f86bb0baa19ec00d876489f7112c25e8486899f09c439f8e0d1ce5092662086d4800b00dc46388531162133c00282b5057e0b244498869107230541348bab0aae38c2002c4cf0ad203dc01b80030ba21ab44df88050c8a197c3e78375112600141248023004a1174310844b097a2d9c24386a70a4a1454467880312fa1b841b388050f9e205439d86c1063a0c5443f832b17210926401897d0dc20d9c2b488050f9e0dd420884fb0aae156c01a824910e63a7c5318df5039e17dc4f642498ab6155c01a824906ce0d3416682690c362eac1d880150d2210ba002c0370ba2104407b84cf11261ab4401897d0dc20d9c2b488050f9e0dd44df86450006180c01180250c42112c25e8b67090e1a9c2c185810a4a148c0b78005001e32d40218eef1d3d00163568805137e197c40a80050d820c74434800f00860a6a301c0370ba2104407b84cf11261ab44df865f0006233c27dc80312fa1b841b388050f9e2054066873b000a21a42da887f172214cc27d44cf81ee00dc00185d111620e643848d0f058a19ec4df84cf0c8a0094310844b097a3a1c34d82170be116d61a6826b0b6a2432267c3990ad220143e7880312fa175437084cf0e76180a3c8ccc904d61cfe18a85b5862602dc2da44cf8732202c3ee817b0ad22014401897d0baa277c37084cf0c07180c00d8872899f2054066817881ef00dc00185d1099e03dc42987910e7e1ab23c8c2c50592284c1e2473f8e7e22c23c5ca13111d1d963b288688e7f187c33d873f0ed7284c449473f8ad21aec2ea801b10d21d94401897d135e1cfa3b2c36706d621fc1358d351c1a248239fc80b0fba05ec401897d0dbe19142a785010aaa03c430240f790a6153c07b86ad0592305207bc4cf006e000c2e880f70592304a1e2c54f183103de07b88cf1162202c3ee817b100625f42a784110a02224c1e289af0aaa001407888690e2713bc30dc2cd04d2102c2048e310ce63a3a30ac5810f65181627784f10816102404380bb001d03de1cc8709119e153c45880f70847108c27740f7900a1f3c39d80cd10161f740bd880d0e52200c4be88150a9e14046818717078a1b7c4d78645120203dc1d0839f045a0c8434d887f0bee188c35e85250f3105ee0bd86611a2d180e1b38f5f04d633241898b01062a07240b786710535177e238858a8b6b072401344d5901a1ca44028815066a342436040cd902a1f3c30a8c6b1af900162b488050f9e033439d880b0fba20540a884410b1e1c5c396873107ae1e940028a6d190a1c621e2c569100625f440587dd1a4e1b6c07e83c50b61133e2a78037116613f45de883a898b112c2434441867234021e2c4950aa9000e00188c886eb0f5452c8082831f07c469b41799a0632720a4c6db0c0500160028179080e16d2066c3dd0c2a162a001c0cd006e2e542e884110a0219540a48003031e1b744df8725104e05dc5298a35042a2174509884b058e353441642158dba20943f08815104e1f446c78ce916b228ac4a3846d03d2035c24987ad18cd063e2a7818f1426212c0dc82c7185906e632a86ad140e201440588030fba25f451a8bc5092a0db407e802d0e7a1d943d3817f078a04ac3bb418f8a9e195442e84db0fb2364a001cb950822000c16282c9031e284c4198bdf181e1c920c7c1b90caa1b743928827031e1f4467488ce83730b1432a8b95082214041ba87d9104a28d45e281b90f9a1f4c3ef821486eb153c16485010f9e205460d8b590e762884515846d09aa0bee06b8534842b125410a820f12822f341e1840708821e2c3d24215892a03f4016873d0f221e9c1ba83c5080e1cfc1e182fb0bbd06e62a782c9145a063c6748c1a803b1f3c40a8d128007195413d85010d5a281c4df88051016200c3ee897d146a2f1407e84950fc205e40bd865517de1cf400e876b0f4e2a541e280030eed007607e84950fc205ec016873d0f221e9c1ba83c5042a1dda001c003003a06e45ce43c5892a0f14203421584ca0bec5dc83c31281000e3c5876b0005052601b88c6819b00dc5ca867b019a1aec26788d310da215c5208151057e17dc3568083100a1f3c4e0858f0c0a11bc45a83d70036225c381814903b22ea4490888306821b5a0a4c2bf0c361f9c3f4873500b22dfc38982868037054415f86ad100a1f3c2c783d7148211bc40587dd0e4e08544068729100625f44e084c50cbe006c1b787c880370afc39c87e70c36006c6ed826302911f260f6861b0fce1fa439c873501ea0cbc1cf44c582a20afc35688050f9e163c1eb880b0fba1c9c10a82bf0d5a202c3ee84010b6216cc401897d100a26fc36f849501fa2fbc5dc84c51909181629c84e90daa013c67244cf819a284c3e4429f8d16099e04184e08007099c00184410bb6177c302820c819b00dc0668399053e2364470885d1dbe21cc15f86ad137e281c405880302f61f744be84cf14690a7e0668037053d180e4df85a39be216c21dec6550779133e5e2849501fa28fc3c7429f9192) (ReplayFast.packedGroup 6 0xc01b85cd0b961ebc137807b172a1c3436885f7031610440dc801316b321a44498b59150d06e65f3889910de237415d81b896c314f43674963904e20a43e88a530fea258a03dc7af16c201ec48980e5006e000c2e585cd0026293a03dc0030e1a01ec36787ae96cf07f40fc81a896c301ec3d780030e1a1b4a5acc64b100a202c3e787f50fba258e33e84b10ad2192c1ba896295eb244c36a407b8f5e00dc00185cb0b9a24843168af516b207cc0fc891905b6004c0d480130306003c03d809f0ce6040c6b74b5980061ebc386853f16492bd600187af0e1a248429f81fd164929663f08ccc84df1ebc01b80030b96173452c835115ea2d645b086d515d20b845b38743052a0a741378fb504da01cc77a84e096cf068c5b34b5986a22d6436a8ae900260b8466a8b67181a0a547da8cb91aee0d7c1e6842e96cf05940ad802708fe120c23c842f0a421024532800e95eb1ebc52c8037000617342e58af516c20b845bf8351052a0a741368b6696ff2d84170815b14122d9e1a886d50c56244c3168b2f00c614647bc4b2f816e2cbc36d4b6185c20d4429c89210a7e05947874af585c20d440098b590daa244c0348af496b314f449081651d2d2b965b08ccc94b31ebc001870d006e173452c8b5915ca1b3c3698ae9068e310449f8eca96b314f44908c410fcd06e60dc89be960b09a45de8d4d1756155c2ad89c894b336c43c34a1394b222da3d7ca1311a1006e3d7801a9283004c5de808114a204144a04af987be00d2560c8f115820f8c65c4ac191e2335472c8e8c94db060471d4a5989fa20fa0a1c1d10285284e0018037118e26e446749cf8b06050a4dcc3d9119526be07180e5052d251e57b8cb8925722dc1ec88ba921b0ffc4e74907838a057c70847ed82ee281a001c00311a11e9e13b83188443088418a476b83820c4a269c539143a342c36789bd1582037c72e429f9a362012104c7cf1382134c3bb40038412000c3b585390f4e0a7c7b884e08f5b292c13c86a8853f14e414f8cba849b37cc36b4003919a082412680028f230b5420ac3a31c510e7618f82bb0739093630f80830b8e3bda10ac87f04be21a2104c037118e233c28080030b8e1eb412682150d0e209c3e88a5311922d6420a8a3481a7034c1044215914e195436e82151e011a1e4d886dc849b093446643a384e60e8a126c037118e1dac00185c7049a1a1c41388250fa22054467856906ea24ac61887908d0f09343d686dd0dc20d9c322876b0006171c43f8b4b120e224c176890d08d22ffc35387ec849b000c2e3824d0d0e209c4d986ad16960ad443482bb191a224a343c76b0f5a1b74370864506ce168c343800f0b02114c2fa87af039e30fc00d424d8ed6000c2e38037049a375c2708083042230f4593494187be3bb2495c7d106ea2b52486cbab16951dae3b588cc8fcf05947c7424d8c4609323e9c34302ca09ac14a47cb9bae2d4c28d844b0ce213a2333c4910e5919962c186650ccd1f2600685811c591ece0078667806a199c05d47ad8a9e1e9e00187a58b8e11a23c8c87f151221a23c5c44b18b91dae00187658b8e147a39dc279196a366401a47218db6112c2f946db84d6368c013424d868609340e4816504051a6e3ec8825145a1c845e2460589e202246f086048d0f02fc13c8cb513360c6c31fc55b0b6b073c01a45a38b0609dc31f4487960a0622211c279196905e640c81e706da05e21bdcb51001d000e00188cc86f309a416682aa860735fc278426782ee0aaa07bc37906f600d2001c0370006231a00dcdd70f3100162c084531b51000e0018005003614e430f8266803700dc2e88003000a052407b801b0c462c9c21181170bee15a42d184870605168e4308a411091121e05b833f16f5108e6eb83c580de139200dc01b10a506966fa83770349006e01b85d1000600140a480f701060c0c1e2811700361ab415f8ead191e218200dc11702920c0c4028803138225f436e86e10c8a0d9c434887f02a20afc6fa873f0036097449584e8878b020c18183c50d5a0ad427387cb04d23a8c5a6800e878b233c401897d0dc2277c40287cf019a1cec1b385b510fe2e4406582cd17aa009c3e581f102be3b32181c85306062ed45bb8f7f100a200c32f866112fa224c370836f1202233c4e088150f9e033439d8717066a21a4360815101aa0a2a181c3031a1e224a181c80312fa1b841b38791112626e443f40f7806e1744001800501ee0526310844b097a0fb429b848681ef000c002854f01ee188c6eb8b530ce2139207bc853010600dc2e880050a9e03dc41389b31a1e1ab416483c506062ef475640f7810600dc2e88003000a153c0a48d0f0d5a0ad415f82c9078a03dc6cb8303856a1f2c2738ea3175e13ba07bc0831bea03dc32286850d0e1b7c1b383b08293020c2b480370ba2000c002880b0fba052418185a31d921b7c322854f0db6375c5eb84e715f2019c5d743039bea03dc32286df06ce0696138873e81ef37d42a780f700361e6412781c917ae3b5200dcdf51bae006c0d2824f06050526449880b0fba020c2b48003000a0b142118149058a26cc36f86450d36045c74f81e710c11a6e2a786db0a4a1a6a36dc51d19ee111c2748f8b1d411a6e40288cf102a1d9c43f442390161f742b484230b471b6c2d14423800600142a786df0c8a108c67b89271ed2)) (q (ReplayFast.packedGroup 6 0x4d42ef851d0a36179c2f086a90daa012c5458ca8941f13c450786e7810a00d22efc0030c06052409a80030dce248431680830a7e02d42e585df0d5209cc13a8a0f800a003a2efc6a70bce3c6c676446d88da177a0a4c135141e0522554c6cb0fcd21be44c831f10dd283e29c851d19c633dc28d80b10896244c7c549799d86115a483c66d166d04d609a81488277011c556852308ee147209acacf016a04d459c8675005e25e42e9813b1c26000c48381d692f304ec2e0851f159e02d409a8b390cea00bc09d80031c26075c29b853b0b8225e43548aa9141d25e62be8cf308ae25e259ccacf00062b962558dba826b04ec5728acf000619bc3368e130af6001427886a9006a041c042800f0a4604d42f085ac95cb04ec70980b50ba61f2e28f87cb15ab059c5d04acf816a1ecc0014aab88163cf2534c57116bd1ece70e86f08ccb1ecc377413b827619924b2c6ef0dd61ece11485eb129a36ec01a47a5811200d2234c103021a027a09dc8cf016a1ecc31e8083172a04ec23485cb0b9a25943228cad1af21e943f188190d7a149446588c715ca23223d2ca530b621e945e647b388d204ec00187b30cde29a2545c51d020e13c2534cbcd14932e242784a3d85c2056c14e49658e1e000c3788911870a0e1c01a413b816a04ec23485cb00061ecc33a802f19c6241e29d85370f9313c479e8d7f081228f23d9c0b50e1e000c3d9838715e51ece05a870f08d2000c01a838515e504ee23480b50b961734001813b0e1d1ebe12583ae827713c47498f3d000a109c3d78af30cde00d40428107001e148c5a985830bc204ec35447af870a17ac01a47a580262922234c0b51b42172a181c021060502d60018559016a16e423447998722108c007478b8cc618743b2c57b1d6e17bc65385ac8c6f248431b8cbc8e7f120c270401b88a2006a39bc343120d02d64668003016a1bf430040b5800602d4300c5590c0102d6001855901691a4628a87368d173ec428d40b58d0a02d470d8002816b02d4332c603000518161c986ec8c073cf42ac8d5f09e118066488f410bd7156456740b58006156405a44e390fe231c464860119f2224a05ac0b502932ef45e640b5800602d4345808315aa3cf42058b58816b000c37a80b509c6201440a88cf10fe231c0a485b58c022322271c7a5176913161c785a3001d052678b86be816b000c3318c0d029202d20ebc5eb0a3905260eb8002816b000c3318bef0006156423480030dea1814262835d016a020c2e385b50aba157c33281710c060fe401a8149001e1a44013806509c51a460e18e108c07157c2ae8dd70a262dd401a45b5816a052426280830006198c2da8cf70a3a3e2c2f5cecf09d116d60018c91016a375c00186f50c0a13141ae85c70cc62f5c0b88e110386259400785b5072a00d22dac08308a2148c27dc04309cd131605a800314d2375c3cc8ddd07f224442af87b287f3160422983f887fb23644ab88ba816b1d9405a424d817e17ac4a240b5800602d40ebc6fd0cc62fba05ac0030c0a17440eb824d07fa020c27d80270f9202d400786650abe0e5464840b5816a1a42126c0030cc609342c18a8b0bdd0936001860503ae0ff4331824d01c203ac57987c9001e198c6d985ef0d4e013408683931e8d093630283fd03ae1f2400186631f72009c353844b1b6a17c45f08e5083af18141fe85d10106000c0eb86f50c06248412641d78c0a0ff4001866303ae131405b8acd00062aac2af855d0cc61ba42da85ef0d4e0c6a0ebc0030cc62cf456680030cc61cfc011844b0f163ee42f886a70f5e075a39fc00315561ba4289873f0d4e2d3a555c003071a32421fec0030cc629a455586f507fa1bac376855f1de2144c51c4aab800629a43318bd702e20d7455583fd0dd61bb42af8f5100692aae00189eb14d20d743318bd702e238440e18aab0aba157c01a4aab96723242534c0030cc607242f785f1071a2aac648460594d21814593853b0789181653480830c0a171c56a4605800617442ac8604981b1a2c5f7c5590dd529a65348bcc8d23156428e44c58106198c013844b098a369434886ec96b33aac6484a698006022c2ac8c148f5f1ba46f185228007000c468414f80a6053a3cdcf7909d100de5ac882714a629a451a4003806e000c463441f8f362f12001c003119901ee2b4807a84df244c29f81b9923e1b4a03dc955029e162a001c7af04de01ec5f78003179a139427083231cc1000e01b80030b9610443d7826f00f630345f785f71226032c43481b9181e1ab415a8bcd09c20f8c20f8e931eee13cc1538f7a981f192c402880b0f9e1fd43ee89551afa19f44e9815308ce12343bc4c0d80f6020c60684e11799303603d87af17df14e45e6c8b1177313f441c4ba98a3a13c40238ca8894335dc26084a10bd92dfe0e48944957714f46f986d092c72484363824b076125062fc8f890e4a19244138177045a1f4455d81a880f700dc00185cd0b96250403d41b98006232a03dc0030372239403d88df0bf22f9c01b85cb0b9a004c4b18b5997be2c0a0dcc003006e17340c585cb082209bc03d8b950372004c5bf85f716b12dfe001870d16fe00dc2e6818b0b961044137807b172a06e400987af1752225c2fc8b589753062c0098be7082206e44348a87100625f454a86cf0a7a2d646f985f911052e765ef89be96ff) (ReplayFast.packedGroup 6 0x2dd60888b748d9b1b3457d4b61869e2d82504c2e71ca9165e33d8596868b0d145044ba19cbe2e8a597cb2f004d1cee05f873a956b0b3455a42458e020912063cde7018d2e2613a8d54920f0b34483493b84d624ea5bac02f1c991b363668cb096d300946e54b61804237025afc26b186d111613d844496b3137c7e34b4f8ae2399259cce3901352cde12f8d44960b14ec0464acf85a22c12262c66f0989051e2ba8146958b097c7be4a0984d2334a4fdc58316d103062bf80c093730b345044963879232aa48ac201178505f638b872d120205f4388486b8c4a2f8a3aac3a303060e4c712417d8c9e05f42d946658c9e320c2d943fb8c9a24021afc039037508ce0258acf0466177c27886b7029e35dc562835f12c50c0e2bd86250b4e27ec2d44233959e1994119804b122a1c0418186b709e213bc2ef82f305d6102420589b907f511e61b58a950eaa2932181c86b00960c0c28e84f1008e373435482a10d6d0c0e43583030a3a146c4c482d304d23f0477986a902b60f461e88584860721ac11989150e022b3c28e851b060611e436a80df06b511e623c8640966b13c466284ee90d708cc29e84f109de21ac2ef4acf84661bfc48a4aad8d3a2cd425f46658cca08ca4dccaad029d08ce2ef89b90466012c27884ef081610240a78aad158b15ec15086a8955b04ec56184571b9a2ab255ac1691f1e0eb40d84aad88f2169a545c1691f1d29960b18cc68d730bcc35c49fb87ea27465b18ca70be525e61698b108fbf15f42d3463d85e62c42119c04b046634e446789790fbe26e45de88c70c7a0ad443f88cb042a21a441c860b1b01258e70784368c7b22cc16e863c8fbf08cc0258ab6846708cc4dc896305a60b743ef496385ca0bbc753492b925622ca119c9631372233c458887f11a2224c1b5832105a621a410a811704660bcc41c42338572015c11981e69373012c35b496385b21c144b14989808603740394979809627a24a3c485128d258e02586b8928f11f434e491580961ac2332c6f30cca2ae2301ca650016180c29148bb85a633d226dce1309b50916490853f0a7a0b74122898d0496258c1dc83810239012e02584f1010e053c27783cd0946003c13986a90b06115c011853d1f311f2647185f9148a24544aa45938dfe245c4908d0489b716fc1698593154d012e02587c909b522ae4238ab510c5136e26d804b0bbe13c4043808909de102c2048d5f006a003c3578393096918f645b8fbb10f5136e31e84da8fbf22ac74f8ea50fbe2b1446d48ab9f2e23a2435c40b0812115c0a747df87b221aa3ecc8cf0ee326e4463471391ce192c4774643890a190a26dc4db0fbe3a9a31ecacf0095165e5f3864711c5136e26d804b05a609a431e8e130b7e164c4c48c588b27165c2c98ed28c7b012c26d87df128e1f6431e80831156382c27084e7138a14dc3858ea30e2609a4017838103121dc2455c7d90c7a020c2e784e1138a14dc6eb870b02ca2f523ecc26905a62d443e58b4d0b923d84007844700ce375c0b28ef289b7012c26d87c98b7a177a2f3c26d1aa5136e3ef804b128e136c47788e711b222ec32587c90b9222ac5568cad0bcd1f2626d88d90ad21f7c473894711de192c0258a8b195a13bc1ff89d10fb21f3c2c6814505a61f2226dc9470fbe3a9426d88d511b6192c0258acf0fbe251c46d85cf151613c465684ef13f6022430d8894928f012c567804b0fbe173c27884ef128e053c20584091abe1aa437d86af166e160c4bc8eb4966f090c3e34ae58caa27ea4dcc9b911a1136e02584db159f17242ef4aad80962d442e482690d5216040078e33010e2f3c20789610a4600c40cd8ecf1e59136e3ef8a8b0096173c27784f109b6022430d8eb295171f2c0254a5b83ee07e414d47c38f861af2507c6fb1415136e1ec84db11b9241e1348e311d1d1f7e02585c30bbf177c27847cb85a62d441348fc10d5232942c0824289b7195413484db0fb220945168bc502ee0d9c3b847c9977a33d22f3caa11b21177e2778bcf029d075e45a86551179058631c8b60829f146c6dc8522829b335c01a405980b2053a0a4c7df0fdd04d60a481348097012c46641359d521bc2060c63b02c216b205ac16b0b59012e05a804b029a04d406085df0ba504d605a80c10ba6000c09a804b0bce0532060c135016a012c0608e13029a396c0eb8e468c07129c22b45eb82d23cb20a6c1350182000c0a686030a3617ac27846038006053429f84f11afe148c2f5caf3034e021c1538a5b1272003a0ebc53903ad030605a804b0182172c2f585df8a3a146c25385de8bd702d402580c10b9604d400185e78a7a14fc57287c88bc30d5c3f345df89e235fc01184ef0812115a060c0b5009604d400180c10a3a13c40a68d7f17522ba436a40c1826a000c06086c70c05030609a853f0a7a02d402585cb0006030401987c8834f0e4c37840c18006030401a814d8bd62bca0a4c3950de1030609a853f029200c4005844d0182148a0a4c0b50096173409a80030dd61b2c01880830a7e24842e587bd0d52292c2c280c1028204dc29182031aee128c0d3842e809704d405a804b0b9a18942bd8e130b5a05343ce85f30896052458d851d03fa037c0134149826a02d402585cd000615ec31289071c2616b40a6879d0bde19bc2e9892102c2283a025c04b1c2617043e5404b8292))))) (q (q (q (ReplayFast.packedGroup 6 0x1bac4a68f42848b1f24122867517dd215e2cc80828f932fbc1148f6e8f331564507478195ae1f1a39dc9af023d1b36017800f04f21a72350ca7d0db91a7660a831a8d17008c59d4673838a0c6231bc2210e750cde2ed83370dbd18563808d588c032f9c46845938c5a1b522a6c2dd14a9152609b884289b72374257c5710bb9126611089450d41113646c88e7113a21cc54d885c87fb09e44f2423396121b820e0c927039607046ce800e835f2204445888507b222220b0c57b0392311c2f94137907e0f6441d40db805e00c406d404d809a156411981371e7a13c420584091abe1bcc37c8d7902c200d41c78af3084635740078277189635d40d74311995a30b446a41af835e382c6a780150d5e10da09bc04d0ab208cc62781370df2091630086b082c300c449683910f32396a09bc04d0ab208cc12281611c362a9432283fd026e233c2268311094e32b446388690a36224c59e8857066211840d98de8889b33cc79e43fd809a1564119838d05ba136c1d18a5505d3022477342458ab21bcc55c86ef0abe25342774161809a15641198c4b02c215641c68aa50846327a026c245009a0ba402683fd19121f621fec04d048a08cc2ad855705b209bc5c48ec9120e0f462be8aa685d31acc5588ec884df0bbc58a4245809a0ddc122826f04e20b645d58ae70ce62a946e6813d0312086410f831b15e20edc38287d884df1c043668d58848b013416c89a301120ddc33982711756126452a83a3006a003c226840d0a46146c05b82450a9a11f42408485095e18542a4870504a2171434e41af81020b7c62e8baa80f3091c0c281ae809b01e41378593009a08cc2a782d305d20f4431b8b95159e33d40a286b70b860ff45ab88d087fb209c41287d1102a138c1fe88a48c6f0b4c55743d180f20ba41baced10f950a962e28d3c84df01e41ba804d1d9108861108318809b1a2c03c85c30d6e18dc1388aa505a6383c137804d054a1eb42058409001e2c5c0a0831307a22cf4276851b1aea115c2398436809b09c42be857f009909be1388515169a013659a804d001d04de13586a904de0b4c5c48cf5026e003c2be8fc1031e26245bf468b84de14664588193832620e228ac2771849136e278849985ba295461f437585ba3472181c6330b4d0a9e21a843308f6130212dc8c7119622943c088c880f30a9c12d870b00f2271476442a784b61c2c11d425b80f2096c1ba82a71d9209a41698cf506061aa45c48fc1026e387a153c08105be1adc56d82a686eb096c03c8ec905a60c0c2e786b686070b4c26d86b6854f2b3c04082df171201da12dce0b05ba01e412d82330a9e2c545ca88d117ce3e244138a530b620ffc2798081002e234446388cb1282232212dc25b1c1601e41198557060615ec31286a9093219e4139851884b701e412d82a706071f2c76442a785ba01e412d82330a9e1adc46388d11196192c2b486dd104e1f4452983750b620ffc30a84f31ef60a9c5d1425b8466155c768857b0c4a0c0c35486791c2609cc28985ad124607f458d424d85ba2bba09dc5231b12147203cc0790e161f643588aa50b7a38da03cc24d00f21eb41378079049a15241388aa50a2a1a2c61f838907a213b409d889f11b623a442f88e30b2e393c3e48875028a22ea09dcc3f0aae153c00a8aa50276096c15286af13d611fc217848319bd215e43688dd1536215a1e8cb6d027a0aca152c4330796358212dc38915ce05dc39288c882772f9c61f83890aae153c5528271172a173c67986b10d6e13cc09d82a511921b7441287e113ba1b541a4825b045605041e849dd8bee1b246ca468b954a09c427783cf001e04f40a0868b08162c5c4ee831303f2096a345c4f104e2173c34586b10d6e1b2c15183128a2b2a9412682dd14aa30fc28a88d094ab09c41c48d708a2b13bc1ff83cf001e0e8c1b388c90917295451a413b9242145436581c1063101e6552857f0afa1a9c245824d001e02fc09d804d8aae156c01a80bf04de021c1c4804d062a03a403c4c8d85ba2c5209dc4ef09e204ec2518522990b0e2c01a4c6783fa05d2502c20106c918fe0408a04849b34ec12687d884df09c45de82df1756155c58b424d954a09bc3538ddf017e319c4cd83190c7e0932635c5c90d6109be13789ea98cf1b2c6f9844b19b531764e482ae98b338543664c3d88a2148261bc1691d0130b644a885511b23f0c4694c1b871a0e8a1e8c30b0a420f443544b7f85260c62174c2e91a39243e4878034965f0d1c5978b7f001d2cbe4908d350c562cba36dc6270db5122e60d834704d60b4c26d8a65052a122c3c280b716bd306e2bd8625091630662d680830b51305661c81d495cf09c4155455f8abe2aee1c886ee82c31bcc57381611be52a6e54d8a629497292c24c4231846219fa4f5cabb0d9d243e1c88798898b131413c80bf18e11e6605e85e9005e157c06d87988c87172469e40db88a6036a262c66f039e13142c084530be90c462ae8c9308a219b4487852313d6190c18885f08c6f1bfc31b8cba982709c41568d6b056524ae49588bc981f3d5c44a45778af615da606c2e916292f5e16d8e3c8d73171435c4bd5870a358a526c57b0c3a3ada4e3c6ff138d11fe23f84c086d30da452641538c1e054c4aa4bc38966330a5d4c0891c4d23f613488fc97473ddc27740c78012031a5c4c0091711) (q (ReplayFast.packedGroup 6 0x26ec0cf82b080e309dc33940558476172402a84e112822aa4570405584761abc02a826900e22b843658f5c80e308ec37987010b7e1724357894d010e022403884ef04d213940378083188205ce7ae80268107120c1f380831a6a003c2b283a300662b62038c9ff078e279c0078541090600cc1d18d35072d01562e4894d0b7e021c02a84ef13fe008c2a08a7a80ab16fc2e482110faa253404483d504761abc38086f31296153c5aa85650066122403884e50a822b8436383f719b2076435488f907762a9412e88d104ae015441d883f100220f202acbe7172a05cc5ab88271052294c3fa887f114a21a423c805100aa22fc46588c9015217f40be4257912e2254400889882e72d5c413877d10fe21a415c8bb680e3021c00b8071004600841fb8cd904ae00340b981a905521aa23eac9a70a721f524a6cbcb09e1252e2e289458dfe1ac24a0c4e71c86010400584f11f3a13ca49ec705170124d63068d0c8f5317dc6be440582d6009a201c1510c161ea20f1c403080a240a0c6c9550cfe15bc0f1818d02a924864658a5d11a1243e6bd88ce920b1ba471f4427884e0062197c9c10eee106414582630e220cbc39648fd922a38021a1cc4107da13aa136c08105da004c04e834300be0464136890511fa2ebc27a490584da02043bd426d84da004c4828b6f0b82171c2b087d8920b02041a1811915f123f60ad8a6d00690f8602f800e84db020400982ed013a017c036890506a209b4007840907c2009c0b288fc87c30f84219842f0b8e12e423f847d0da92416176806911e7046c5984003800a000a136c15b04da0d4473c41ad82b6060c0d6480f8582098c6a8456b8f9e33a40a5880f102a15ac5108a2b08da09fc19c87770e62132429a40a180de0bac6ea80a0917709ac14b8ccb00de36b2454cd5f09dd21b64438b3710e11f5e27784f30ac2158c024800f006a19bc4d647ad8cda103a377c57b188e16b40b5816303a611dc01346e7812613d20e0c1c111711a0e1c686ee8cd7212c16488328bff1f5c3414559896e08e43ba87b6829f19ac3024005800a01340a745319e5e3eda0a7c14f119904ee05e813a829f053c5558530829f15640a78035000a35cc5e64531800a147a259c4b30a622f0a2efc6f118f61bba2afc1c90be11316057830087fb05a42d743db83e207521bdc2350bfe19fa0e0c8a907b6235a0d3c8b1120a231a0a7c005009a23342ac814f0cde069a0a7c1c100661564002851f1e7a13c4204814e83830e3c0e0866b15e507060e0838f005e00cc2ac8af30dde3574111886d0e1d07061c78559098a00bc019837b1c3609c437786451aba088c0e08d4f07fa1b2c1a58349056a36f400788cb11921ab428d8c4b100a10e452c88c6876f253c0b3802686f719ac49a41c18382108c490436387620edc6fa834d040203941b1425b863e2e620e6c9971129053612d88b0800b07342ac800506f61bc4334814c86f707342ac85df072a2502123c7ad0a4509160ea8460839b00142ac866b034d071610f8312830f0e3c0e640858726061c13982b280970b6c00980788037091c49e40058ab200140e285df048a012c6d084f1010a006a025c559000a14e4745851c800b177c00283e31852071200dc55f0069001600d88f3003607142ef800506f5006e2ac84e11176177c00d8da10dce13c200dce430ab2138445d81c50a7214dc00d890f0982012a487c03108a2361200dc1c50036243a45dc1c50a7209142afc66f0abe1bc2025c04b0bbe139c21b809309e11ece2e08dfe89f70e4c7224045808a003a0e2c5df09f60fc40e28559048a22ec3d98a4b1cb631946c248bb89f6071428bcb59134d13ee27081c50ab2177c02584fb1aee145c21687ad89460f3409d44fb8ab2148c27d81c50ab2091427085391b0a396c45d44579cb60424378434385da2c2a188c163198107160e285590bbe0d0c1f183ed0f5a115c6eb84df06220c3c05f8f2288af177c1f683e3048a146c22b84a7157d1eb62ef834307da0f8c2ac85390a36368422b4343838a09ac2708dd70686108c3d685590bbe25066d0803488470e3c3b541c1838231f20e2c5590bbe07141f884e10a7209c41c686a908463732491c5ad028a262a3d6c391017a30e20e2c9230a72375c2ac85df048a1eb41f18271071a1aa43778585027a1c3c0e2886c8f5b25043d68e429283139c4a085df0ab2368412289230a72156433a8abe928315644918539048a0e3c3d98271044e3e82491c5590a36177c2708da11585241e1248c411b9123763e0885a91772bcc37583870e1d006e33684511296006a43ac6f7170d21b61388adf08c11f26036829c8f330e4c5eb46c591b221cc520885c8abf1bac1c2870e889b0464551414f829e115c09d80231afd0c46135830f068607c418c42458f32091437986f90ab22ef427880870112177c6d08b351c163aac5d48035183a309c5798d1504462e5465686450abe30847218461089a14941ea831d06221b1440c87d11d21177e2ac84ef0bbe0e3455283cf1f5d157615b882c86233b04188401b8aba19b4228801b0a46160475840e3823e038c6e946038af636ba2afc55f004a396c3018d8518ca390a2afcb531bae307a122c2450f9213142af886d192600d2436cbef0cda3aea3e4c55912c9166610885f1042216642fa4245848a00c4019855d0dde) (ReplayFast.packedGroup 6 0x11e138838d0d061bb42568e5b0cea371c111846106360d2c02380c288070adc48583310806206237fcc0f113915262a488448c27184c1998c528abb1bfc419855d105d1bfe37f82bd0572212a37fc8630586211a377c5611b3d19de3368f7489a7231c46485f91195067664681b50af61894269804d1da2067437986770c4a15ec5e7899715c617b233bc4ef09e6043c5aa8565094a17b2269c9f509a613844a0881100821bba269c3eb129a0124608444396e219da0dac6ff12da1bfc4e281b50dfe2e2c22184d3128a170c2e289c710ca1ad44aa8940906f045c42441b5888606d44584381806a01f41c08b7c88871bfc22186ff1715134e269896b0dfe20dc4e28866906f134c4b586ff171620dc4a285c31142271c46085c5130e1a8c34f82bd02a2228c4ab898114ad228e4b588b09143228c26188a09183230426188b2930f2144261884e906f20d4261883692d71bfc4b686ff138e25142e18b8b138a25040da86b512ab25341508a1d0d522b7466c4865916621ec427886512aa223a269c6ff09a601320dac6ff036a2872433c86709862192492c8c9117e229449288b092c31bec697493f82020472493c21f0311183e6b28d67159600d20cec60f033924860348c08902f224c4688a9510fd05b62bf816c8f63094c34c467380d20b4414b46438ce61b52031c063001d18ae202829484ab0ecc1dc821b04a906762bd862512d61b3c076802703fa0674617460f8c561b3c49f8481132d126624c8221027e2682295c59d09d1149e4b184a70bdd09e62bd851513ea2ec413c8816865f1adc35a85c30e150cb615b81510ad21f3c4e08a630b1e0cb4143846f07ae1a8c197419f84d20b7c5d58d4d13b6067a267c64d099e19f2286c26b0631142e2f784a70be5110e4db819287bb0cc467e427d85aa268a0edc38918f106d66f986ff0a8232ea0c6c2f10d6d00f62b483d707ba294c26189cd0c96274c35286dd025620943ad87e10a1a142c01e84930e321db43d884430bf219244a481b503b5055609585690a4e14ac0c68731189a1d8c2c7815504fe09f20c6c1530c1e0632132c26304ca21a4020887e84fb04ac0aa827d0cca05fa140c04d0a8a010443488b10502153c5de8960850322c402688bf0986151449386f30dfe14944c282f30c86229458a88c7034e15a449088270fa21eec3528957050213724c2c8b112c30b745768192924f249c458493b8cde2dc2493cc6b18aa064a483cdf50e023162032c065001d04764d7811c91d3062c471c26905a63a0a3d3c1d10f4d22ee33083710dbd06de2b981b68f670fc43d947df87c610b23e9c5a90b4e05ac4cf479b979a23320ffc1ff02dd05ce1708b6b069a05ca058c0b10a411cae45c85291189166e43b8d0f1091165e0f7825489b70b445d541a389ce1204076854a833713fc4194195859e1f4c5708d348243004c5de8081149e04146b740ef9bae1e6a064c5c113b101ce064812101dd017e17289868083068c2cb834700be01cc0a481a3032a010400489890b3609ac16989610f960a540cd89848347017c1a3826b186e005426d814900e600240d186a913ea166c059804700861e1414b8c811a6a1abc2ce854708fa10dc733459b84d60d1c18c893b004200940fa85471a6906560a48073001209ac1a38195004a00842a389068b2f01cc03380551f8114c6169829689b701cc1a3806714d605ac223cae109c90526039800b00120134520892719b6111c5978b7880e7068c37f805f04d60d1c2988d350e560524169829700e6262457483190bc62a920a4c59b0a6234d4312834704d630dc39585f703461bfc379870100be262418c8a7f03660d9c26d889f11d2238c42f8597095e05247e844db97ce1b7c41288290fc21fd42578a8d09b5166e13585311a6a32042cd86a88e5714c469a872b0f0a01bc64085a509d51cae3958531034634d437f87df0e7e19023efc3c512251cae2988d35068e009445d45318346017c13583470d8e2904395853115c207c450745318a6204cc0f8800f0fbe28e44f5c57d0d511f7e0078073004e0a5c0ca84810d5e1f7a0d1c3470da627ac0d18a418a7201324f5c3470da21b4c24289eb04d6002451c8b25004e2d7c0218b6894730084075819483470d1c36886d3090a27ac135872b03ea2b84013853101d604cc0ca405f84d60d1c1758cbf052a0a5c026806900be28840f8802703461b4424286d2944309ac1a38a2083471c04135834705d60a546a1873b0102068c21384f2944337e457f48bb85a622ea507c2d3052927fe5b782a693d709ac1a386d10da625ac3c2863b01c23cbc0b1893a93cb2f546b28035070e2b220cfcd430e763534040819f084e13d24ddc3570da126b64c88116932f18942bd8b489317052c26487768a23144423286bc83cf0aec0f349658dbe2e7c637495584be2f4a4a5c62f14711f5601081c91b7d1f1e35a86b70b8a1c2a3c0c26918691cee175826914ea2eac081873a8ce7120414d8f2f09be151a0cec91501da16042d6848107920674013447987d613a448a85ac8553156c27742578042152a11dc7c700821e020ecc89d0a52223a0bec1851a5103fe61c8d6d0629039607280ff023d021e66483ed11e1015602a8e08810737cc391831480ab08ec38086f30b921abc02a8081177a23d44a684a9102203cc624856514ea))) (q (q (ReplayFast.packedGroup 6 0x20bc5ec8b110e160b94177801502d920be2de818d0e15025e2de83f10d6e025c2734817803221945de8a7510223122409cf6b052d1b3627286cd09cd1816570891503f6040a175c60516e1028617580a0901325042708811028a28bc761854a8b2b136c2ca84e68fbf2d0c465465d84e202045d58ca51142074458b877b128612942fa422f856e08bc1b6865d12c9196e2d587390cb62a4a23cc32301fd0a7614e816b17ca139c14b83eb19710a7614c847905390d7e02d800106bd05b61f885bd086e10cc24e816c8ca319442a889be8a6309a429844798d4e11e465c43578fbe0306570835701811f7e3ef878500de0d6427485a507d6115a3efc7df09c1136e2bf84da8fbf0fcc12440c18a862b843c2816b01820a6c3538cb90c870fac2d640c195c205ac2a1878509be0302295c22304d614ac57085390d8e05ac321829b018316b406084da8a5709ac69a87850c7201bc187852b0d51037606e81068faf14bc39843fb8c9e0fea3e1c60b19f11eb62fd8fd0877b0ef43e788150b161af41ea8c308f3f2dc46d08a488f270b9c3c946db88121f7a366c48119b11abe1688c448d571be451386ef00e9027e5de82df0102006404f809d020a30aa351c2df05a6250234fc0610139012e0098bbd14a2012c5b78105006919ce3048b03178a30cc51a465f8a5e2c7a31fc4a90946146a2dac5b5118d18de71880b2814301b40508c50820f18dc08380088c6f3e4c083800a8c53057c14d462793be197c63a45ab8aa6346213fc5690f9e20543bb89ab04fe1afa2cfc33118fd15165a88f6a88ff3b844a6416d87e211fc26089d90b5e00940b645138f0217ac53284db8afa3daa267c82f11fa1e1a24cc2dd0f8d0a9615280768413052c104841888cf14e46d3445799720a6a1eec0cd1f990ece329836d0dbd048616d8120872b098c029828684131a7c3518208808f00140234363800a1f5a1aec7bd1ca10d2e2b484ce8633042c22b42a18696000a13ac2b907b909ce139863e846702e4366422984d219ca0edc9070c29030e13881da816709a426d400f8166003a05cc0b9001d017602e800e80c3018400740498092003a021c043001d002e00580c28013002406141a584d2136c040839302372dc427840ef802623da05fc72313e9015e646805680e71b747d38f0280af02fc30e8625188e01cc0d28056817f311c02b82d91022167c35b40578c4a01cc077857b00ae2a9474f405781de21a411480bf0c3a17dc2bd811b180a16f411982750022216441f88c30542015c15e852919ce20643dd877d1622137416c83d5113216ac0a283dc84eb02fc62380cb0bee15ec00882a10c96301400a827512120cc464388191026278c48e8851105a1eec4be852900ae13745e886df08ce0dbc65942a189862a9443e42758c9616f46028b1105b220cc44880570a52339c3e1881909621eec67f84368467046c114861d0bee22dc427864b190e2ff4447411b8c3a00643128073188e046c0458518823720e45c5870b023629d2114c07311a101d65b88abb006901ce3078ad30c4a02fc114854501de311c2bd8aa50d52309c1ae8275001e08cc5d885bd0d5e01dc03a8073005e0e540448b7c8467167c1e386b7054213ca116c853190e224a114c2290b7a180a114c0bf188e189c2bd86a9102225341f58049001e1f5c09f8dab0f5a17d20d2c70b0d62167c40840ef84d20b4c3cf86b6817f3b4400286250c3a02fc3148c470c4e03bc0d288cb0d561e6c46888cf0d561c1c2fb822d04660d9c11482ed1d9108ce32586df104a2054404422d8c963e0435f881312fa205a114c5f702360d8c1d9822d063a314a0d2cdd7160a2fca077c0bf0c52311c1148dd701de3e345f88bcf034908a602688cc834b39b461387ea81df114c1f580ee817f02fc18c804c817f23342f28005017e153c62385f70af60694114823311a108a605b831d0c6e04441148c3d006a26a424c422982220c7411482210e4108a6289830d0bea08a461f41a5988e02fc05b8367034a18de18e8317039e30fa0d2c6db0bca17dc35f8819136621a430e8627017e153c00285e50bee234435f881312fa1b7435682bb034a2f7218ccc47016e18a418c45e58c4a233a18ccdd70a42114c2f28723063239c45f240bf988e02dc05f87a701da147205fcc47016e263c39186290c4a3b5c05f800f122a03ac31b46db988e02dc31486db0bca148c62380b70c4e3324135822116521c864cd80348db715ec36d8720817f3b5c228852301c202fc01383e9001d019e0758ae10a72019c0f88a20876312141d983b101ce07ec01348a393c2121436848a18d4e0abc09e8ca48e7701b44f082e31c02370c570407781020b7c00c8b890e7601da433c06d1e4d2196040894c90c708443fe8caf0bd9021e13580871889109e379819e823f020416f827111ea047c21386b6908f20bc1a4891f174920be3698543164911a61ac8b3e823f0ab404f809d08d201ac08f46719bae13842728e6107da19c23c9c06d18a1145e4d888d08697001407987d885272c0c6f88a3482070ee41d881030f2503ce079804c829303a40fe829306b503ce0a4851701e5052629c8615029213844d38e61016e02f4191811f06960b7c55286b7013e10ac42b434b934e052429c84e11cc20c8c04980bd0c2a02dc08f8a74844737bc570863b1979) (ReplayFast.packedGroup 6 0x1ef44818f130912366c01a403b9382097c1938289102a1b0406a85251a7e013c55e80fb0eb2134401d812d03c21fdc18080f90a0e02bc3a88749011d04b601d84d101aa1494238804f0e3e1d2c047c05b05822fd2028c9c104be0c9c14488150d82035455e805109a200ec096808f00b504b640a83270d8234fc23880a70eb2097c3a2874b0e9a1c7c24881e10fee236c18083730a0e02ba028c9c104be0c9c14488150d82035469f8471157a03ec3bb812d0582014446b856d0ccd04b612f8777102a34fc2da85d513820c9c14486c101aa11c402980a70eb20d7c46d801f03c21fdc18080390aea15cc38d871d0ea61d2c3b7812d18fe016a1afc815064e1b0406a8d3f08e21d6412f849108321c7c39a87530e961dbc1af81bb0a52194a142c8cb00a71d644e08815064e097c69f86c1163210fc2388053099a0a1429784b3157a0a2438f87350e961dbc047835e89670a143ac8815064e029c58c843f0d8234fc238852f0e6a1dbc3ca85070ebe097c3bb8a3f120d0a16053827b19a20a1426288151a7e182c19386c1087e2c643ac8836850b0bdc40a80fb1a7e17dc30583270d82149402984cd1382097c46288d7000624745fa4053902a03ec14280a7117212cc3b4874d088223b436783270d8234fc3ac89c104be1114395828909a2014c3298777025a0bfa142c6cf102a029c69f860b087e0c9c58c86c10eb2131414288bd088a20de39580cf158a1e540928c770ed91cae40a8d3f0c160c9c3608471087e2c643ac825f0e3e1cd437187530ebe1dbc3bb81570f2a00fc3954285898a205469f860b064e1b04238843f16321d644e0825f088212cc39a874d0ed21d7c3ca8653050a0afc0ab80010e5704947c24653902a110419386c11a7e1d6412f84d100a61ddc05780f90ca5131640a83270d8234fc238843f16321d644e0825f157a0a2416080d50e3e1cd4398874b0ede0d7c268805319321dda096c37106e604b426246539d5e27bc329812c8d9f205419380fb014e1b0469f8471087e2c643ac89c104be140463f852f0e5622f438f87350e621d2c3b784450a0a2af414482c106bd141640a83270d8214bc69f84710eb2097c367850483bb07747574795864e097c17f8ac5041e0772282c6e30eed0ade2bd86630bdd049e2dd825105aa06c2053c005117e001407d8815064e1b0446682b7118e1aec48785250a0a0c9c40a86c10a5e133469f84710eb2270412f895b050a07ac39a87310ede1d2436787770ace049c49783f1114a029c27f835e814f1d645dd85d9014d1b3e28384c9024a2b12282c2b505760b0444985051071166600288be8a0b0e0c5ff42b7800a0adc45f40a7814e0c0215bc2b70b0e03ec40a83271a7e1b0424885b508e2233429786630e62141453088928a0b2704193825f057623fc65b898a856f205436740fb81f6141440a8d3f0b6a1d6415b83270d8214942cc88cb0e0b182c46346e383d638bc48345998df2380c33186ed06ce3abc0d9859909c103ee07d88d08a0b14142db88cb102a0c9c07d88d10d82149435d8005121e2fac3de8b190d6727d4464450581f623444e08815064e1adc55b82b5119634fc4ad8b190bee05145f188c881f703ec4e083270a0a224c38286e3118e1acc55e8bed150a214a359c1510d66214a371c50501f625cc4494505902a1414367ccdd1195194e01480ae8a0b205419386c10a4a34fc2fb82b71382097c46388cb1632004446485bf0af616a40a28b84856f013440a8d7b151103ee3ac881504be0dac50f89ef056e141407d804d0ad2247c45740fb856e27043e086d904f60bdc41b881504be287c29280fb13820c9c2e286b709ca0ad45894505902a0c9c2668c7f009a22fa15bc8151212097c3ac836b0fee287c23889ef019e270415b873512b63abc3af8125088a055a15bc0fb056a0adc2828aaf10a9141607d82b51a3903ee40a8a1f0eb20dac4f780cf121211c4757825f0fee270419386cf00721cd4398872d0ebe1dbc3a4874d1196242c2828abd0572016c07d84d1015e00a409687768a0b04940ab8a1f019e0dac13d82f703163e5c5068b9703ba1e54014865312fa02bc28286e28d9f0a1414482b7024a232c39a890b0d9d247e2838776923b013c1448145183216bc2bd8b58920f162453348fd8a5e2a0a056c0ad09b923de1348d4d19162eaa461c3e31a46139a14cc16504d20a64417cb4d1ed51f6e1348e9488fb23c427084e7102200547b58027081211f2380c0c11a611b3e3af8156837306e436740b181da03a405884531e2519ce03084e68cc300342c188648cb7181c339463f85aa0f7c1568c3f1c6218fc27b44b989621f620bdc17b0cc20db43ed44b197fa10ce219882e87cb16f402b857b0b52169c3ce83ef07ca2192219c8d112f201344618701180a2f6458885bd0a4e2f9c00a84111196232445f8853112622c449884c3046e10cc3f988271fa21a045e883b30cb611ac4b844338ae209c43dd8a530b620ffc4ff84f5086a10cc15382a3096212e41ea86811be613743f885250fc2277436a45278af621ac312879d0b4e149c2f947018e022f62461c9791d9103fe13884e7086e0c8c25d80ff0186321223ec47d085d08ee696823a91831394270806b122628ca448c06d053921f603084e490cb17bc2f984a708a9214658b8312905f1c2c5ec42ef97b2)) (q (ReplayFast.packedGroup 6 0x2b8429c8df3018e01c20e3c54115c214e40e386608b1328a446545758b8e12f421b457385da23ca2acc01305ce24843c940ef8e6a1dca03ec07d01dd14d676c869e8a27037c06144c584e22d347c18c2708162cd47708565005e0e2c262450789c213944a688630ffa3d2225bc3cd096d14161728b110b7e34f400b8ab4813f3014646809e89af15fc20b44d18f3a297a219cc8d036a025c21944c58216304a25bc40d0cf1076e57d8615090a0ddc0ed435981d60d6414b44b38e7a1d8c0bf42938fe61fbc529897d052512be18d821f0d39125e2448c8d092615f41f58aa71281124e3de8ee1194905b662b8564812f01540da816d012e0052244c48907d61a8a244c6a3183a11fa231c8a909e1115e3de82b283bb17045f881250f0a077220cc5611b41105e2be8ed91141101e01986690f61095e0128256880b33642a084e487f3056c796439b84d21aba046c6c7011a244a1afcf510ed5025e04b816c849f26f436b8ae1049e040a09dc3f302750a7603682d105390cde2dd82cf0a250aa62028e968473060c5b340b580de136c05a8026841f05242d642078b722fe20efc96f0da215044c64191801a05ba0abc5830be504a60c885710c96055c0ef8a4302521f8c3f08a530fe2317a0efc8271052294c3fa8c5e832315c432584970dba209c4128a530fc216c42498a6882af192c0ab8239148604a43f287e110361fc435e8b330cf904a6103820f01fa1cf43b189010c9629a425781df1032206c52989b30fea28b4356867f025206440bf41df8d7e1af406b81df08c61c5a11cc825105220543f087f50d7a29a433e8463096d055e10782070c961ed43db81570e721dd436e89bf0e4a19241b78825032220543f082390d7e077c257420f840e15c432586df13fa122c4bf8337104e209441484630926294c40a87e10fea28b435f84af0cfe19f40ef839b0322105c2ac41578ae21e8c39c80fd0916055c20342078ae2192c10388290efe1e24107835f1f35081e32587f50fba19fc1038a2c848f15f42bf83e0840300cc16a8e3113e1043e138810f006907860b482cf03c2332a09dc6310b5d036e61f824709dd00c601880bd005e30fc12382a8806300c406d84530b02175c6eb81c91e8a080462b410f87161a72058c5b50d7900c605e803116a61c8c1c58c38806300c43918111021e1a4405885d680631c8c018813b02221a4405e8e6109c108ce4758a2b11ad02c605e83151872112c2f480b1004d02fe62580bf04650f0e040879916e108c63278230877307444e743718c12181c396435f960e1fc21a7c2ef09610d362a08ae1131a2eca192c85507b22162180c5c708590bf608c807f01350af608384f284ab0d4412a82bd13750b2e10b8596857f0d4457a8b1b16c10af61dc81fb04a900ee65c806d00750a2637686eb1d6e2dc2142ca0b029e2dc2139c2db04e507ae0b48f8f05c216ec0b48251036229941a6834f0c62253c2d7857d1cae0fbc1f0801683c318c459540f991ea03e420487bc83bb2fe40b38ae082bb15fc2be867282af195424583c3066d04b60188850824f191c4bd412587e22042082c0c109d20fcc1f58c4108ad03ee1f18811118503e60408dcf09e62ef4071c4a91c61033e16785c10a2502be0b4805a811f34ac3de407984e233ba02dc26906a23a52029c2691aad0146044894c807f2ef453a810501c500ee1f184e68073000439940299ed61392001c2e10e85000605388d1102a00440c5800308820002001c029102a0c9c00186c10a4a1d644e0825f03160004067832505fe0ad416082bb06ce20cc5ff888e8003205469f83270d8211c401c81eb0eb2097c38f86e30ea60002014c81501f6000c69f83270d8211c401c81eb00a61d6412f889b06d63abc4f78125019e1cd43f4803b0eee141c2228028807707ac2c485d90c31000e001875913822054193825f0d82149401d8441019e0c9417f82b506ce2ffc458403b902a34fc19386c108e200e40f5875904be1c7c3a9801103161b8c000c777007600a4000812505fa0c041b980ae805300e440a8d3f03d60c9c36084710e6a1dbc398875d0e3e1d4c3ac825f02ae28ac0dd803f015e00a407c81dc8007014c07d800311ca20fc222803b09fa016a001c0110316000c01d88be800703ec0288011102a34fc2fb8039028a140400180791772023c5fc8017024d023e02d883480f3205407d8d3f0bee0c9c36085250b6a0fe4008800304a200e40a282d50f7a06ac0c18ee10c7d016e40a8d3f064e1b04238803903d6270412f82c1163a14d2028c0fb119900ee01c88151a7e07ac19386c108e214143eb403984be00ec0298815064e1b0469f847113820a24028858701aa00e43fd801e8073270412f83270512205436084d71382097c19382890eb2205469f81e1060200e405187f701f200ec02886c101aa17dc142804f157a1aec03c82bf05821ddc429805b0ace1d143a680af0a02243c2dd85a90b4e05741f587bd1e263b6441c40799382097c19382890eb2205469f81e1060200e43fb86c101aa2af405380fb11da22e41b5807900b61d1c3c18445059501e614288151a7e17dc02880fb0c12237c2bd8a9704be1d643fb80a711da0dac44d837113820c9c14481e1060200e405180f90076013c55e82b501160af400b885b024e16ec0ae85a700f20fac3bb85750ae6) (ReplayFast.packedGroup 6 0x1604249403d829a0a040aa804d007a382c0d3caa50a2a16047708f9f1f05055637981b90b41053646780dd116100f664681b50fbe076c02082dd031622fc46888cb1126231c43488c9116217e401e855315da05340d388a5124a1f344fc826504c225f41d981e2807b130c0da88cb16061c944008969104e20a4415803d04ca1f4452987f50e5205522d2c8cb1126231c43488c91c9e214a2d0c1b50de6011a2cfc4db020901965708064894b1294272459d8576316a082c4e9020a0fcc2d282488b2f160c61d426783160bd41338a2c807700ec66a854118821aba2b9c2d104d23104114862a848f136c2ce8a14848315fc1238ed905a209022b6c06d1db515662be864280eb1bd403a45358daa27b40e48ae0860b198c37a83050dd90d561318718869b1bdc1a686f706a9144657b8ed88a0f0cec135829b052e0b840b742858dfa0a1227ac52509c2243a1d7c269059a02cc4c8893f075d13762308e1b039e2dc2038c54300e1136606f80088973078c2d840659a560192193c5c1064d01860308f6b05e9129e6958028894b230403042b184e221440b6c16d063504765a785710c4e2f1458180fd0f1d040616682691c620ebc08e8101005e08b415844a1933200a2233c5690c4e0f7208cc55919a901f608c807c87a317040b483d10f0110be2e08602861b05b4189414f8dea053c5b88c9b126e3aaa0a1c277028504fe2bf87b280cb138427283ed00ca009a024c6a90de217bc18685ef0bda1d9409f8bcf07d6012427b43e58a5a0f92215c04f181510a61f98700872310a449b430587220e3c01a86690c3e24dc25285f1060a1b4203ac6ef12a201d220fc5a10cd50f963df88190a21065e164819687a3091c72b437180d2091c4a743638e06257204dc47909ca026c273432782ce2fe204dc4810a960384494405787e60fac1f8800500ae15ec354809b06c50bc60e88b010d161982152c11506de107a137c3311032209c50f86bf049614bc1b8424b8b562f4439c4235846a184a11dc3d10925064e1378116831b0b4c13486bb097227a474185ce81bb03740c68193099a08ec258863d0d76092c126423b831a382c11d8869031a03742de81931196214c13a88c91e1a34e44494275800a0f92125c24b0e1508ee0c6897901bb064c465818d099a1aec46382a50b92214c02687d904ea08ec44980dd046e2a043e58b4284770b4c13486fb13ae014c5c5823a84eb133402688c71af6064c35d82750fb10a960c988c7099a1aec02687d9099a35ec4f482758326232c305818d10d20a9440c890b0d86224c1938274854b21a43e88a631c16214a13ac40f10fd064e266804d031a170c55b86bb1a42126442986b705a621a416f89311072383c44986b1099a22fc6bd84c30b3e20643dd877d09ba09d41ea814502a2310c463868d0b5d06360c982a5127a064c15282f1031a2acc468418d831a232a207c9610df60b643418079134612b46b442a5899a146426682a50856232c20786f90d7201da207c4cd0d76126403b42a5899a013445f840f11960a940c9442b912621a421788c7121620643e8842a885f027c0c9442b914a288c463440f8a52133420788c7034e15a421d440f8326303442988e91a85063626685190d761b6433d818d013e1f620c6c193081e39ec0c685bf11c5103e36c867b0d761f640c986d9031a16fc202c1170793323c43f424b849623440c986fb17b1092e35d86d90496064a196c97509b20cb21dcc0b906290eb60c183b88753333c51b43a78ada163a0e2c13d038a06221a7ceb101861c82176cbbd11ea153c1ff8a9e857f12a4157811182222722125cd2104de0d3a120c5eb194908b6098818883a70e342d14051800a17dc656822d0cda19bc01a8b7100a213bc2708941179e33cc12b8b511532074a116ccad0bee0014283822d090211dc4a084e70bda2d442c08f6a845b208c66c886283e308b445541c38afa0f242d341ab885613aa0b6c0df020d037618e83210a6221fc1c689cb01ba267204ecdfd170e02740b686c71696282415f416d813a0d446fe86d515c205b40f88b4b05c61f220b6c09d06a21b545708875132a05b43538cb90bde17cc6f683c9094e00d4120828d09cd05b604e83511bfa3a345a5409d9bfa26540488b4a813736ac20784ab0bd902465c38875011a026c20281ab15c2150429c86cb013a0244764409d83923d144328dab089e05b4277409b970e023443a8dfd013a39f41a08ae10a8214e40e381c903861c8c0308ed906260ea41d3809a83870f8c204858105fa139c250816d0dce10ba04ec09d10fd06ae5c3808d0daa0e941d58bfe81230bb42028b871bfa024436a84e109ca0eb44c683e707e611d403085f313a204e42e581aa81230bb4202846710ea2e1c5708541038e1b2c12581c309be018417e8535006a159475b8b630f5e36ac04884f48a6b01fc2268111096e13d217ec40d15d5070e17684e705fa070c1e388f483873b6443281c3006a2d9427844058af616042c18061080a19ca04ec2f708ce165c17680130ae6244c2eb81c7013a160429a45d795ea26d44c6409d8a82071c25085d709ce02741f18ed88baf01842048a728b2f21d408b457380d615ca233c539160a3e3457a844b13190a7e43a8dfd0af6189443585a707e60fac4c6846710ca2c6c0f88ae0818f0a7c35640718a82)))) (q (q (q (ReplayFast.packedGroup 6 0x152034cad3007d015e17586ea80ab00c47644051851a20ba026c02100d211a201fc03110fe224c026886900a2214c02b88cb0142234401f8077119e100c02a8275118d01de028804d00ae232c4498853006221fc43480a111a200fc379860f17b20992026c2d30099015e0268051006221fc08f8e0301fd01360288853009a015c4688893006221fc03b88cb014221a447489e8809b00c443f889300ae23441b5804d00a2214c16188c702f601dc4658bc9046e2a5441388291056294c3fa872913a6291434083a101a224d424681150e7101de0da832f01fd015e449805110a61ad437c86f31196233c02b88c7080601543e5886880af1adc0288853162223a402b4055919600c443f88c90fbe38aa028c04d01160b74028805515da146202ac0550f8d01460268077000a0b7464688c7009a022c449803110fe233c06e832111621adc57685c500a2232c2b486bf10321f442c589ab07aa202203bc08b00aa2612026c0db00ee06d441c8893006221fc02a8c55191a013445886f3118e22fc468856909862f2454a88270d4a067c10a40db80ee036c3798a1081b7036c434885300ee06d44658893006221fc05088d081b700c403b8839084e2802050c0db173501de03b883905e61f1c62a82f3177a020448240779072233c06e88b105be308c03b88170b862c444658705029901de6118031014201b443380190a6237140d54057912603fc465803f803201dc01f81430de621a4018887f119e25041ea80ff02aa015c0794155806221fc3ef81f10bf623220a1c0ff0d6a1ac424485ce8267173c2ca8aa681ff03fc2db803110fe351c35b811f85a6045a07fc1b5119e037445881b501fe047c35a86f911a2233c3e5824c823f0b4c07fc869006221fc07f86b50df2045a07fc03110fe224c35183d501e7214c4c188c681b7192c7d5409f82660f6a04dc84b039a225a04bc1c906260c5c35387231e8a24641e682bc80f3121439f404189c2208c24284770bd900f622a896308ee13a2018c271007a01040188079169a309c1a74079808203cc138803d0d52025c04d807905b20b7c169809f08f21b3204fc07905a6010404d809705be09c401e86a90712036c19186cc8137025c03c84890079025e03c82df05b20b4c02080f304e200f435486710042230c04b857f18163ac423c838901b5025e02080f3119e001401e824d11a101e604b804101e609c401e86a9000a026c3388025065e0ddc03c8df50389026e04b8271008200f435486b70d6a215c27084e71022375c04d809f079e33cc254849305422ef439b8d48813f00f402080311e8613bc1c48b5c813715fc20b8496812f010416e86b70b7e1714150404184e201041c6809705ba153460d82ad01361a74083802101be091204dc09b00820e34138809705ba0ab401e8c1b169a3e4c12189cb0346139204dc041013600f204bc041007a025c04dc6f3108e168204bc097013601041c6840f04e2095c04f80ed01fe34544ce8107090d027e1c6827108c2272c0708107124e0aca04bc09b00821aac1c6840f007a09c40388257013e025c07f89cb0632038400440ff81da0d9204bc041071a09c468a80971339027e580858303a2254a04dc041071a103c1388155013e026c0e98b010bd2074433b80df1cde267450282f0813700f40208271013e2d340aa838d081e21f44fa87cb0135027e01e8271013e1aa407f8e491dc103fe020803d04e205541c6840f133a0ab416f809a813f0104355838d04e2027c1598085161a304c06f83190011027e0208155071a103c01e8271012e353c68a82df08f2139204bc13902da2c32020c0ff119e00f402a80ff119e050c04b809f036a173c61181a7007a09c435480410b0a0f2c4a0409f807a09c435481db008206d4705817100ca008404f8585023e230a04fc3490c5a0724101835f04b1025e07f88cf007a010404b80ff119e00f40a181db013e125a0a1c271127200f407f88cf00aa0a0401e827101fe233c03881db008206d4132814318ce164c0ba41438b06050a140c271027a1aa207fc0ff050234ec16c89a300f20ddc13882930d5215f47c984ae852704e4586831b1cde0cfc004428181fe3bac3b841e384e22d3428a8ee081ff078c35d87d903c6234401e80ff049b2e542da88c7077a232207fc03d04e22d345528583050203fc1f6847e81ff00f412686bb154a160c1388b4d01fe19cc4a04281807a1aec140882281ff00f419785c305be383c07f4281807a093435d828104e22d340f183f71ea60cbc7058c231c1e026c1c583891bc200d425d84350d3236ac2af82528503078c01e8271169a1aec31084c5195e208a126c1e30d760b4c1978aa5007a09c45a685450d9908be1838f1283c734ec35d81e30e16093446888cb1126232442982930f59078e35d88bf007a16dc61181e30a2e23242b888d11072229444986bb13d212642ae886910a60cc411782a504de1df45298be9080212e20f1c5b707e22c447078437097a208a0cec6bf10d20cc4449414d90d2231c4298c17112500f60a681db008200f402681e3013e0a0429385bd03390a062d081db03c6027c02084330a31078e0ed8041036a00f40f182658fbe16920f1c1e3009a2a9428a8581166a3b847c1840b04ca00bc1c580b91825099601a85650de6359a0f1c03d03b601de03b85188373) (ReplayFast.packedGroup 6 0xc6018826680c300c403041c5806221b20e0c0310381070e01885de836b00c449941ab80623b1a0d3c0311db9068e018835c833f00c42bc419d80620bd20c9c03110b50636018889a831300c4386417b8062237a0bac03111c905c6018870682db00c43844155806223aa0a6c0310e1d048601888b8821300c4438410780622102068c0310ba502fe01885ca814700c446b404980621732014c0310ba1006e1ef837f1359001601480f3003602fc0028048807b029c5014005807a00141cc804180621e6c090851e807b233c0538805150e21a2014c01b0cc6386c03b8b70800b2d4400282cf04d22d3477085451e260ab414b81091ca5006e018801b017e01241cc80410cc6001445f80d1006600bc05d81070de2153c01481cf13da17bc2f8831d0d4e160421c845518e2009434580a3008605bc01e8e57121e0ad428787bf0e8226cc40e86ad0d8223aa014c031020e012405f8041005205340598839119a233c43f82c7153905360188399029a21c4439886116ee2a720a6c031073205347d688190efa26cc5da88d711ba221a0a6c03111d6222446c825b10b900a605f802900622334467887f10a600e44344029817e0014487852501a200cc00d8663005e02ec1348b4d0051041e01880d10066006c331802f017600141c78eb71a0e16044b1845508ee11cc71a86e909e2138476c879a81a3198c5b886f101a23aac018801b00920e6402086630816128c24e85d10be21a640f7840681a32dc427740a790fe029c434401b81a22c9c31186210cc6006c08380f3000a02042798dab0bea2f840a1851f177a01ac2b08b3913ce039c2754143881610247558456823701ac5b94107817e01242fb80d1006223344678839020e0b1c53b401b8c1e160c2c0811b00361584099cee109e1046e6cd856309e1006e34785e30b02160c35385670c462c9c2fb80bf0082198c01a8133006223ac1c98ee1003608ac688811b0d8904ce01880350d1e178c2c085830d4e03443118b270bee01240208663020e20644d983931dc2006c5c7822b1a220ad435688d710b6305c438811b80c60a6c06f8f12820f33e443f40d1964e198c70d84dd0a262dc205fc663060a1bd430f8d0b147603441a980bf1319034637a8d0b01a2187c1828663000a03b41ad81f903e60e446df858114323762068c61f0dea0c1433189170da21e1c62080bf8dda11dc6da406980d23352024c28511250106079857b0cc618742f680bf000a0a2437a8049020e034401989630082147a068c6630c3a02fc2bd85ed01a200145b886f10236258c3c5411b8cc618742bd85ed094623d2068c92d0b2e073c01a8b7101a10126331811b0de20e34331811b0de2293430e857b0bda02fc65385a90b5a16e402483f482371874331857b0bda00142b08963022a16e42bb411580622d2a083c5b9000a0a1408384730936070c22a41078d32085c0f78253002610d421b840b12c5034622784a31db213da05fc61d056d02c61f183d2814302841c68271000a02fc01780b10566021410f8313063628dc06f800a816302fc01980a1071a0014158821f0396353c15a8ee1154a0f2c07984f50d5a201440a80b1119d02fe1388005071a02fc0688a470229034634e8107061902fe05f8b7104fa09c41c682ad059e0ad40508e1b01a216d40ce881913661ab407940d181a22362079c031119902fe0188271071a0ab415a82b302ee02840028189172a04e458680f306360c740858e1b0c8a02fc46f8959046502fe5ca86ad10161f742d940a1871a09c408f82b302362c34230821f0312047c138838d0566046c5868461043e2c840ea8025004207bc05f80a1139502fe138838d0566062467683b70afa02fc01a86691c36127c34c411b84e20e3408f82b3023604e410f830b0d39046e08d8271071a0c6c08f813309f6028613e8319014200d425684ab09ed04ce08d811f04e20e3418d82b3000a0c640798fa3006209c41c682ad1b8e0eac387411b84e20e3418d811f0236047c09980df0c6609c41c682ad05660014019802f010a089c10c800b028605342dc8fbc829b1a642d7847b097e10742794143851e1342099c27109f6046a08fcc4b1dc215f455241078d3a07540108106822b39bc07940ff80621e6a079c31309b20c6a06ec3d51a49036e39183b881a300c432288eb055a0acc15a87ec80bb017478940a180621c3c376408b858e211203bc1cf0712006a034c8f1090215b46a08a091992371202fcaa504e2017c7898eb10172338202fc271027a2c5c1594055809e01ac3c286d509be0574491403f863a05143ed403180ee00c402f8055082200fc0c5813300d100fe01f803105ca2acc429803f00620b9405086b500ee14143ec40779dd600fa02fc03f00622ac401f803100be022c068803f17f601da068c031007e028446780d10df614140c640d19716022a050cc89007d022e02a84110a3101a620d803e806300fc0188ad311a100c601f803110fe1b646448eeb03261f6202ac8a500d2015401f803110fe022c64684b112ce045a045c055007e0b646448c6d00ef233c06e892a80ab00fc4528d2100d2234402a805f05de022c03b88ca811709a4705803f158200544e18e31074a3684205849f1e962d1c5a28f6c80ef00fc02f88cf07b2382c68a899d02ee022430d84ef0a9e0dd473f40559c16)) (q (ReplayFast.packedGroup 6 0x31e354839b0fce00541348419098201243ab843109be18a42c240098da61b5413481ef08321aa43208eab09ca129c0fa81fb001204f4372822b16e103065a68545053502fe20c84231d762dc46fb409b818204142cf824d00de1e1412486d507e6083a04ac1ef02290136369803b937a0622017c2b5005e013420f803b0a8226d42a0801709c2128403c83f30306056c0d681a9017e1a4c700404d8076150466a403b805e09a415a8c4107360a5c14a806f004e059420f402f831a00bc197810705860a4c0c9402f831a00bc0268193058600ec083404d856a00bc2f08ae104d2013403781ef004d01361a18296805f01340c98a09005e01340c985e115c218d415a8017012a02fc0378755021901360c682b503160b0c00c810700da0134628402f831a09a415a802f0d52026c0c988a105860204083409b851e09a415a8a09002e031c1a38c41013613a41fc821107ce3b8415b82af030a0a0204dc26902920c0404d828d1ed5031e13486a9056a0a5c7248364805f063413482b5012a01bc0368107002e0b0c0c985e115c2031c1a3819516820a5457a836516be00bc00540c7831a025403681070586064c0378269056a031c14a87e702b604362508026818f063404a806d020e0b0c0c982b51882052406384e08137060c04d83a2818f09a41f384a1082a060c04dc2af0352043410d8396812b09a415a8ef3052e07f422340938b5a0514063407f9192162446340138c820e22004c1ef08321bd426084f109de10241218009002605646208f8e801303cc37a84f109de102412183ff172a07bc20c84c10dee00246208b41056a0a8c378864518c5002602484f109de10241218021009e166443481cd0f56026c03f80930f3e002421b818707aa069a009c021071e06fc27887ab0486004c3cf809502b2060411f81a8871f102446180131689026e12f8bb51802201418f886f0f9e026a0dfcb71047e0e3c0df8044871f2dc437486e51d7a01160228a368713009c57084e501d21b52071cbbd17fe038c47a438184ee0ada1bfc5bb07f90d9665c8dfb1ed50c2635385830b02204a0eec0b703ba27ec15541dd84ce16042f6413f885e010a07bc265056d010e0ee85c107e213842928daf0d4e302c26d813f0afa010c3f583ff0816090c278854f061203dc09f8c0b0b8236bc2be824309e21fac20586a711a224447228b7081ef2f9c36e8827104a294c40a8d8b0d423bfc18e80f706290c2609f8c0b0b8236bc2be824309e2153c0ee84db07e21384292836517ce1b7441288150612073e0aa81cf137d0d9609f8c0b0b8236bc2be824309e21a9c46884fb16e1080e2e0836509e63b8c57e8ee080c31ef40308fca833b0fc42cc834f183a2044101819d1186124a101c8f5081219ca09ac7bd1dc213ec5b884f681c30f0c5de40578dee2a3c1c180570406392a042c08106321dec04286750269017647883eb197223c466a848105be3cbc070816300b90dd647a8f9d17790a261688a6504a5043e1388aa518960a24110810f05022b1c0e8840b179d0d962bf8ad086bf15f41f585a686bb1b547108df286b72a940408e66848f16ec12343178a4a0c5a123c16913ee091c2d7429382d203047c78e211881027e149809e86a70aac789434f87e213841888811018211f401282de865f10a42b943198a2213c218bc0ff17e20452186ca9702290a264f582aa813f0a24013402f805e027c096430b868e2bfc4d28989052e0a6c167818e85030a0413a8034860b38c473140c58216031217ac4e506020bd42704301856e3d8c15d42f596f22b0c7e282b08373132439840bb954a13cc77083cb168a0c0400a40b18d4e1c8c20480b080a70bd42fb8869060a014c26980238726388c017803304d2166433780bb0d52160477084930566087c57f85f105a6008c23b80c50daa0a4478940538726388c01780330bee32b4337860f0176053402982cd037231ca182c2f510d22dc409983050cea12ac277430596e22ef45b88304860f0b3c13486d51f1e0a5c1ac815b02ca2b841d443058de20bf4755413396e209a461386a90b0204ca17ecda102290bd600285b5029e233a179c41903de145475d8df300ca18b429a42f18ae2320c32c42ef8ae2195c4bb42eb8b8216ba174cb7105d10b9e33f846b0d0108966a6822501650b96006825285330b3c14c41298bf604a20efc6f703bd09062be824084331bdc10c41618042058216fc5010a950b76280856485b714042a340098a020022005c50100150b66280845885a7140422a42bd8a02116a062c50101890aee29088be856f146c45f42b18a3a22fa155ceb1117d0a9629b88be854314ec45f42938a7e22fa05bc0b7117d02f605e88be851f14e445f428d889222fa144c53d117d0a062ad88be84ef114445f42758aae22fa133c453117d099622588be84b7160425b42598d8e181212bc2d707010416060810483c316e40f0425385a223da126c3470a55012e2e3804a848b0dfc50d42419972090211bc277075908ce2c082fc844f09c442841ad859e06b210cc3511145085e48a83b08407089c22141f38dee1cea0f8c2e707a107be2a089b480e309dc03841db942605d20e9ce0502f5073643482bb112504466e781110399074629188be839f21cc0aa82bb1139073604082db055d017676c805c83970aac16682d5022d) (ReplayFast.packedGroup 6 0x26004800680633ab4429400985c60952003c0370012011c548894b01da00c42cc800705b601d456e404781e600dc0048599000e011c312857b01fe147c020808109e610240a1840b18e604e40988157144a11d416940478062002443481cd0b32001c02388c910fe097c03f4047801200dc0188599000e09c41c680ff0a3e0204042804705662dc42b0821f044e2a94279831b0d9237cc365857d161e039415e8425013101fe45884c311f500de0798031000e00da035c1b7192e1dda004c0f3006200240038041022e21fc69d80378082224c5da88050f9e22c443488c700d6214a018c0f304d2001c07f804105a2020445086a8801300c4004800701fe147c46888c90082020403f81cd1126214c28b8d0f1f52202a004c009006323440bd8007006e03fa004c00911a100be04b822505010026003808f100625f43438007005e15442a98893119222c42618517011e201440588030ff61f744be825d1d3a2f140938cfb02ee04ac1b384b30566002401840979a9a02040bb890d09ed00be2a780071126232404b8367005e0dbc1b680090aaa073424a89d50d59025e550848a8127341448b809e811f224c35682c5010701044294031810200c203fc57304a618e41f7831080d705441964065874207941cf404f85ce013a004c26b001101560a88bbe809f1de4340401382d20342004c0b30615001e0798893001221a40e68007009e004c1f88055144a05143568805138223fc43f4055800e0194009805500862fc4570863b033901564a58a910c5e2b840fe82068027001c009857b0c4a013c0048869039a085443f831f0d5a20144e08283028a156478c4013809e002403288690b32073410a887f114a232418f86ad0ae22014405880d0eee27043ac81b70fba1ca426588ff00260bbc17889010e2a048c772814f1195013e00481cd000e013c02a83f1144a051443486ad100a27044fa825d08560a1a02ac00700ca013c1118009039a01ac57085430a821b2c6f588691816106405f8ebb04ba0154041406b97e2001a027c06500120734003806b1bd621a4027807f01a209e2027c57b0c4a1b5418e8df307e613a4027809280ff15ec312859915c215040e4816115aa142c1f582d280d7002400381cd00ca22946f588cb0d5a202c3ee87f5100a1f8417b8b4311923b941bd85fd0ae229c40bb83ff189601ac03f80d106be0e340d1407f98960d7457081670ab204d2035c5f70f0a1774065820d0ed21cb2032c89300fe019403588d10012001c0e6821510fe0c7c00886ad0b76201440189c112fa0a0c093814510d50236130835480ff00240e680070d5a202c40187dd12fa34ec46888c9160628d4038c54f07fe2b1c552406b8012073400388d103122e84111882102090196004886880770ae40c9802381c2041a009c0a906d1001e07988c7112600240e68013004621a42cc80070baa0014356880d0e52202c3ee88050eb2270410a887f1196167418f87c111fe15a40db86651ba2052c26584c90e2a1db43b081bb02fe02a41fd8a06800f13345ca88690b32085443f88c90d5a201440589c10fc206dc3bb87dd11fe132c0a5814f000e0434465807f09a61e8420883bf14d1004e0798023007607bc20c8df31d76004c42382f30a2a1b9433b84ef0812036a009c1ef1be610646f5859900260b6405880be807700240e680231bd61ab440587dd022a04344238515011a129457085430a821b2c0e4809700e23aec11986728047234407988930012008c01d813d039a031a01dc03b018a00240e6802310420a042a7828f09c20f8c27282f50dc20d9c7c1808f184e13b4722806080770a3c2728009025e0ac2011c8d101e6008c00481cd018a00ec410854f03de37cc37086dd06ce09c455283131652050416e80650816127c0e488f50176180201dc0c503de37cc0118009039a1ab440587dd0076211c0c4861f071207240358de10d0a1a2409686db0e4501ae0e481ef0faa37642c08da105a500ee6c988c880470314004828f021600ec270802309c900ee4da84e51be601ac01d410b851e211c0c4861f0daa026c6f940c591a203cc00480c502660734085813d839a085444988c710fe21a4017831f0d5a2014401880d0eb225f439482ff073a0e7c055850904161a5c5c14133818a0a3c27284e104220c02085c893018f2f0443f40c586b60452017c02f1125020e1918d230105026e13282bb012b077405e8de080e3084466c85f280cf1394191806701d20d246a4806480cf2bd43d3802100c9008e191804c80130024620854119aa008a017c8d106d621fa011c009012a3102004c009099e00bc3638023005e002426786c7038e150c147805f00e100be0628009805e026c31a807104d200245708541018d0026017809b0c6a0024038402f80e200bc033828f15c2139c1f18cb90536057c77084f309e23c4c205810b05b9019e01784e4809b0aec5bc82b0805f00bc079804d0d5a200c4be82690d52019c099404d80de03cc017804d0d5a200c4be813391a2049e5e388c880771b4c01d86d4809b013469a410d89a60432038c39b0229019e1348543051e01c40338f6b052a0f3c27784f316ea0a8c0058a7e821b01fc46488a5119629c42098126820b21fc3008a948047008c09940c5878a2bd202fc269169a15147c18ee10816017c78980c509e1))) (q (q (ReplayFast.packedGroup 6 0x176003805c816f001c16f40b1800e06ba050c007014102be00387128153001c2a440a5800e1bfa051c00703b1027e00381c2813b001c3ec409b800e1f1204bc0071ebd02560038e6a8127001c59e4091800e2382047c00702e10236003816c810b001c44e4083800e21ca03fc007029901ee003884280ef001c4734075800e23ba032c00706c1010e003885c80231ab44df8a79100a140c6754009918e001c467801110d200242668065119500460038011000a21a400484cd0d5a2014467856b1191004600387d9008623444348007119e19ec03a86ad100a270419c8893150600b40a8801080eb1ab440288150ad21f3c03a880312fa202c3ee89b308ce224c1b781e68087016c43488d10086002202ac2a50c42026a021c6ad10161f74401897d1a4e201406680010ad21f3c40a8075138213342b5887f11920154021877708ce1cd439680f10ede37840de805706ee01fc42982d500ee105403d803480ff05440a38975101e0f0438840558d5a2014000887f0ad21f3c40a8075100625f440587dd0e4e015419c865f150600cc29280c3008d0156000887f06ee097469380cd073219ec23387310e6a03c404687731bc20eec11e85a31dc209f4159805510a501f6140827703a101ee11983d50f5223e2032c5690d5a201440a84910f9e182c403827f13561afc236814b01ae06e417d402d8d5a200c4be880b0fba349c40280cd0ad21f3c40a8075101a1ca401680f506de13540778064805b15a43138d2708ce00b419a877301a62a0a03ac6170d7e07a42c6406b8d5a200c4be880b0fba201402c832b11f9016640a843d0ad2189c06683dd17223282027c6ad100625f4125872d066a23f2011c6110a5a29e2008c0d501ae0a2a004c0070012013c051810902ea06ac02c800702aa04842cc8529014615a4305843b0d7a070440c87d114c6064c008818d0572008a02cc175000e055409085990a5215a4305810908761af41eb88191036207c3e88a530fea26ac531814b00b2064c0e2806b031a06d411887ff04c60d2c03d89030226029406c406b85aa295407f8b711779013e458804f118d019e261806a809f0024434805b009e07345d6851f01f22f32027c007009e16643ec405b800e233a027c529100e232a015c02b0f12013a004c0f30012147a02bc3c91071002600481cd10d22eb4022c04b01fd002645888c710d2011400388cf0012020a022c869000e233c07f80090096214a021c33918062a0a019c0b7164e0252004c151171a20143e788151382082424884410b220e543968c4d074d001e0038009006609a41668043000e1c0c0498cf106c60d6424282da8087001c1a887031d1a2dac1274033800e00240198c8f132a03fa019c009029e00cc764403781fe2ef447a808105ae0afc6034033800e00244ca800701fe03e428f80f2802303e407f400981e600dc0038011006608644f086f70b32010c16d80e7001203fa021c033000e00444af89e115c207ec1a886f708c62dc42b183851d7d00de0038011006608644f0859905c200dc16d8007002200cc4f086f712be0b8410b8385070e00d41be835106b203ac3538e69147a2ba45b286770dd500de003895f13c207cc12c4033800e004437b89e500660d3402b80fe806700cc003801100ae03fc00386f707061bb472d8a8f00ae12b433a821d03be2ba4182898d122a120c2758d491a460112019c00700221bdc307401191a2001c0198011006e02bc4dc805b02c60b941f04037806e0044003804301022ef41ef8280806f00dc021c11700fe004201bc0370022001c45884f9114a01f413988f50632102c16e40379196004401b80430c0221a40428bad1041010e0338010806f0044019807517ce02144138a531192363447a4011919603fc0198357006e00cc46488390c0221a4160804300221ab44df887f1016153c55287dd1b1a2b1a021c043022900de019835700ea00c40198007053e21a4008887f006e034203ac57b0c4a001c064809c8067232c003807506a200cc1cd805b0a3e09b404c4033918e001c03a805b028a024404b801504d2063c0478b950092027c43f80330262072a04fc3671c6236dc41387d10b1e0f546ad81148067025c0248015000e01d4166805b04d20d440b78493194a07dc04481010066103408a89ff1dd1025e0488075000e016c0ad83510fce26e413483070d522ba4320858500f2333a048c0750122001c02d89b904d20d44114839b12262bd404b818f013e057c0ab847716b5027e0c783e102de160401285f305b6099a04cc225045a353204bc00706a20e6c136851e812301d407f800700b626e404e81ef1d460142047c00706ee3182042cbdf0db901d60428075118e1804176408580ea001c042808f022e03e428f408f80ea01fe03f887e810b019c03a407f991e001a03ac0ff118e01d441c887f10d20b0422286ad100a27043fc86ad100625f43cb880b0fba20143e781530ad225fc4e6862717220dcc259860d0add01d6003834106ee1e34138832315e2318403a807f056a00c410087af0746075203fc0070f1a0c8c03a86ad100a1f84003837704e231840d98be71292232203ac271000e1e341bb8341160238345708af509d202741f1800e808f0a0402340678122001a023c381056202f401a403780ce2b842a188c30e463834465836712fd) (ReplayFast.packedGroup 6 0x17544f980b5003e019c356836b100a203401788150e5233e401f876680cf01ac039887b0b3614a426180ac803f21dc44780a309862a0c53c86ad06520cac40288031366007c4be83e517a200c445d80ab05f2019c39e40b5801218742bd8587152e02d402880010c3a15ec54b8879053a3a2205ac00100e60024446829d033501ae4688009016201cc03586ad100625f45ab854f177a03fa028c36b00a101ae0008009053a01ac004407380e6016a058c57b00ed02be000816905d5004e00087d3002616b204ac0011b5e136c60540838002090403b407380e60004134803680e701cc041405980020fc45f88059181501ce0048073000209a41668b6b0552025405380d114ca08ea053c00117e212141a74095800217ac26d8aa680e70004004807303d60332041c00900e601ae035811480ef2a9c000407380020b8c448406b80020fc45f88c0b0016016606580b480a325fc3568a9d100a200c406802f102a25f43948cf9178a00fe0f68471003d00be1b584d4805b182c4d5803f0d7d002602d80090d5a231c468800110161f7443f806b005e03fa005c2a51369002602d802d001200ec43f800b022900b600486ad100a00b4449403b80020264433402d800209a41668059000209a46138b4d1ed63c7a004c18b0d5a201440a802d0732002467c801b0b6900b600086ad100a200c4be880b0fba0b3c134803b10fe00b418e8f8f052e014402cc059118d0146000815b00a100ee01d889300022054167826902e6091422e82a5050203dc2da8b9500b21afc46d88d306560ca431380c680b3000400e88c880770004167826910ee22040b98245003a0a9414080f7110500b63568a83100a202c401852f0fba25f44688059118d006e00082cf04d22d343548c270a8a0c2477082991e26037c032400b80020c843568a83100a149440a84e509c233e41f185450b690026058888b110219ec016400784f60006079805b000e21a4000800b039a002404a8a87014e2012000c0070036002c4348085039a1ab4402800110ee028403f860e800f03cc00380ff001607340048007007604540058bf1181603ac6918d4900c100ee00d800b039a001c03b8008800f01cc00581cd11a2001c02d800b039a006c01d8bdb173900ee429800b039a006c3568805101626cc40a87f51cea020c21f861111262f244588ba7137e123c0bc40078012002c00d8bbd0a9e00ec05e80af000d00ee5de88f5095202041ba8e6713ce003401d40bd8012006c0058bf10a4a26fc5418bdd06622f6a039c00b039a2344356880312fa006c0058bbd11ea153c254807304e2044201dc01b01a22ec201cc33d1645002e00580f280630dcc650402b8a5222c2005c05b0076002c434802b00620024429803910fe025669d80a08057002c1c1803b0f2203fc07d8114801721a40058083022e00ec018801b011e23441cc8bc91df2214c41c89bf0d5a04a44bf854f01fa20144058803119220543fa872712fa10fc05f831d1bea2a0c29280f70ca2197c3c787890426065c015400b8036234401d800b058204dc07f8077827e0452005c01b11a2020c00482d5011e1ab4094897f100a23241b380010f2221fc138807701920314596800a8107006c465407786ee02f43c88275081a13ba01dc01b0076035c0418bad0d5a202c3ee800900ee02541c182d709ae352c72584b502ee246c04885e518e5035e01d8869191e21fc01c8852812b00ec202403d92fe01da01dc03b0706390201dc05b0076006c46880f9007a232409488ca807b006c040851f11ea0dd408d8c4704b500ee04e801b807a006c4348095039a067c01d818c812b0a1400dc0f310d2006c04a404b8812102c7188790803721a401e81cd00362eb4025851e812b00f41608838803700f40e682b501022ef464780e311ea12a47188bab0f7a046c00d828104ae00d405b8251012a113200dc1cd07be006c5d68860807b03cc01e805a819b005403ec1150b72302c1f88bf101d610dc25e80b6807b01f400280a1007903161c58ca2818715c44028803102a1f844be86bd0bb6140c58140ad950629e4402880306660cd43dc875b12fa33ec5e885ab009e240423784650e9e02b205dc6ad14f22a0c405880306561f744be88bb0cb5024e42780cd116901f607988d1018a035c08b80bb116221a402d887f1126214c1988d0f1506201440588030a6614a440a87dd12fa39d467d865b119200cc061807d0125036608e882c81af03cc05d80c50081024e13880c3008e00d4049838b0629031606280bb00af22c417b84fd00ad032616a8377017a37941f48414818b21a4062805a818f2e445e240bb81e623440638117019221fc05d886900b6224c4298d0f100626cc4be8cfb04e2035413786b281ab09c45528c4b0afa3b8c030835281a70a8401340c991a2031c08b839910fe03244648853019b1ab440588030fba25f408e40c99a7602ea063c0bb018e023406685bb022a23d41ba83c7019103362dd83f117e20494319832717f2009c2ba81a1128d031e43480c700b5032e2928c68819305744088302818f02ec062827106ee0b542dd8c8f082a29541d189f506be2c84319833f1c2e131a062c6ad100a000443f409f9aca2b3475d893b013d02fe1bb8271191e2dec1898af105960ed205ec27104fa09143d240bb801203ca003c007039d)) (q (ReplayFast.packedGroup 6 0x1f740078a790a52028c45b88351166213c1a584ff0bfd003e000870503b5002e004800100b20144040837d131200e458080a4800f000c002800d0002003c20f86ad100a202c40a87f5000e006441d8855112a235427f800b1489006600480590d52159c013400f80120164028837d160200e40b780aa800b0014006c00f00190046000800905ee00bc04988bc801f003c5ca85b500060004008841f004e231a007c09d001a0044001808d0012006402c8c2703c62d340308f13001e02e4593805f1bc200a434a84f1093e0b7200cc05900aa00cc03a822100f6011c0e480d280230024001805114de063c04240038006003600080fe8007000c0068020800700640008011001a2e54001803d004e235446d812911a5000e004800306ee006c0cc809a8023006400f800d172a008c0088037003900465ca800111b6234c5c9804b00210076000800900b2009c01681d3003a1a6a013ca790d5a149440280dd09c1008e004800100b200dc0628a5505020bf401a401f8012094400dc05106ee025a00cc5b5001b002402c803700362a940f1858100a60ab4053822e8003000402d400b8c9a17fa000c03b003e00ac00c800b001a002402c802700622eac011800111a20d9c06880670cba0c745f38d1e8017002c006807f001200fc04f80a0807f003404e403b8016002402c803f0075000604c8000815f091c00040ad86fe000202fc05f000102ae060800080a70c240004007800e014a054c4a10001029e2a28000814b141c000409b86f2000204bc3af000102461548000811707840004089866e0002043c0cf0001000e0018000810b1f6c000408389b60002040c9930001018e031800080f7143400040798bd6000200ec01d000101de187800080eb33240004073868a0002037cccb000101b6102800080d70b34000406980de0002033c29500010196148800080bb0a5c000405984d60002028c33b0001013e0b580008093058c000404582d2000201bc2cf0001009e1688000801b0034002c00500430284004400d8106016c01b851f003200dc006800100da002427288f1090202dc18783f700420642006c0370a3e000400c8037001602340368001001209ac27284e705420a941fb830f004e00340ff8a5b00522ab201bc8d10032007c01b802b00020b44004826b175619741b385b5119219544fe403780020b440438008803f0004168800904d62eac00f8b168033006428f80010012002c135803e803700040ad82368033000400581190081005e401897d10161f7400482f7115a213408e88a68017323c004c019022a00240058019083e0ad400b800104d2106475583a31c460ba415640198062005a005c0190036002c08a401b803203fa005c0010012006c15a803704d22dac00582a8806f00dc00c8114806f000400d8019002e275c00a82850112186c20c8049054d006e000801704d2002415a8383074605f417489d68033000469980178032011401b80170a320004004801900362a2c2f580e900ca07e415a81690136170405781b10842080a00bc0010012006401b82b5003605a42f580cf1516026c2ac806f002e3dac11c80648037002400c8037003600f601680a5058e02a201bc0370032010201bc00104d2006401f402f909e0b2441a40198002006400482b5007a00dc2f3802f0087124c2be8076807b006c017800911a200f401bc0190a3e000431b840b11e9006601b8009005e006400082b504d22dac15481150017029c0054037805e002400c8037003600f6021813705920c9200cc001005e002415a803d003201b45fb402f805e013c08a4013800217ac26d83f300f2004a027c001005e013c06780fe809f006c04e402f800209b4017404380860b2403d404b90760b1c44a402d8116227a00dc02d003601160008009083e08940598ad91779006e0168009003602141638041000201ec134803e803700b40208001005a0cdc00082690012006c2da803f1126074c163884515ca20c201fc069000100f65608000806f217c1648844805b00bc0168009007a00dc41c403d8592214a01bc00104d200ec01b402f800204540408637177a12a4279402d800209a42e3804b008a05cc25e83ed0859007e13a8bbc8013016c00f8009007a224c43f83171539007e004801f14ee00ba004c03d022a00f407f802d003e00242cc813f014e0162016c01f0d5a20143e788150002232c01688c6807b00c4004402f90fe232c44987c3118d007e02d802f003e04542dc809501fd00be000802f003e00242cc805d0a3d00c60d28000805f000400f81f10b72008e1448000803f0024002801f0d5a201440a84e2803f0a14004c073003e01d404b803d003e01d40398097001200bc04280750082008a017c01f00ea01cc04b80850012000403a83370047010c687880312fa2f140588090803f234400f806b00e600242c3802f00a222144bf8023046a0db4027402f90ee226451886ac803f23440358073003e00c401f802f00020024039806b003e00c401f887b00ce05a42f585bb06e23ae201fc877112e028c05d40318002007c0358009066e00fc055802f8d5a0dac4028803101a00bc40a897d0e5233e43b38bd1006222ec0f684710e5d02ae035807308be220c2cd88491016030c3ee86090c0e2d3c027403f80e6224a00fc0010cf601ac03980090b0e) (ReplayFast.packedGroup 4 0x1e6002400080030141000602d8007000a003c00040038162000a000c0010082107a003c00b000a0ad400180010012001c20f8045010e01e403780690025001e00584cd000600241bb80068017001415a80030002002402c800d083e01cc028863300ba020c186400591a21ab400280030162200c4be8f890a9e000c004811f09e1001e0588001001201641cc805100da01ac039809b00ce004400b80911c320124054808f0205001600580070006001446884cd0006002400c86ad100a20544498d0309fa000400a883c803301645528c4b0afa3b8c1558f1300c618cc00c804300ca043a00cc08b015a285c02640158caa005200bc025009e01ba006c0450b7602bc09d863300d201da005c00d0d5a202c3ee80030012002c45e81d71d3626fc03885b08017001c0058002802b200c4be880b0fba33ec32d80c280170004044801500120354000807c800f1ab40018009073201b4005800d09fa001a007c0570011003600280028017000c356800900da0e640028011000e13fc00b85b90129001e401897d10161f74000800905ee211406c883c800b000407f857b0c3a0004186400380b6003400480a1000a00342cc80030002001c005841f0d5a201440588150fea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h48 h52 h58 h59 h61 h64 h91 h105 h107 h112 h115 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u51 := (R (R (R Z4141 u48 48) u112 112) u115 115)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1103 70),Z1747,Z2758⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z4083,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,Z1277,(R u70 Z1949 70),(R (R Z2884 u52 52) u64 64)⟩,⟨(R u71 Z717 71),(R Z1453 u61 61),Z2276,Z3303⟩,⟨Z925,(R u91 Z1566 91),(R u121 Z2531 121),Z3570⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3880,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),Z1829,Z2782⟩,⟨⟨(R Z579 u108 108),Z4102,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u91 Z1351 91),(R u71 Z1994 71),(R u57 Z2927 57)⟩,⟨(R (R Z790 u72 72) u112 112),Z1485,(R (R Z2327 u105 105) u125 125),Z3328⟩,⟨Z989,(R Z1612 u64 64),Z2580,Z3641⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4029,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1191,(R Z1874 u5 5),Z2802⟩,⟨⟨(R Z627 u69 69),Z4133,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,(R (R Z2061 u72 72) u112 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z837 65),Z1511,Z2372,Z3388⟩,⟨Z1032,(R u1 Z1649 1),Z2689,Z3739⟩⟩,⟨⟨⟨Z451,Z4049,Z451,Z451⟩,(R u57 Z1225 57),(R u6 Z1912 6),(R u51 Z2824 51)⟩,⟨⟨(R u70 Z668 70),Z4160,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1412,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z878,Z1531,(R u107 Z2425 107),Z3500⟩,⟨(R u6 Z1067 6),Z1720,Z2729,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1118 7),(R u107 Z1774 107),Z2762⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z4088,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R Z1294 u58 58),Z1958,Z2893⟩,⟨(R u71 Z726 71),Z1460,Z2289,(R Z3313 u112 112)⟩,⟨(R (R Z947 u67 67) u115 115),(R u91 Z1571 91),Z2548,Z3593⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3884,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1156 71),Z1837,Z2786⟩,⟨⟨Z596,Z4110,Z596,Z596⟩,(R u91 Z1362 91),(R u71 Z2002 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u1 Z804 1),Z1490,Z2335,Z3339⟩,⟨Z998,Z1623,(R Z2589 u122 122),Z3651⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4034,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1198,Z1883,Z2808⟩,⟨⟨(R Z632 u69 69),(R (R Z4142 u48 48) u112 112),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1395,(R u57 Z2081 57),Z3199⟩,⟨Z849,Z1516,(R Z2378 u112 112),Z3415⟩,⟨Z1039,(R u65 Z1673 65),Z2693,Z3757⟩⟩,⟨⟨⟨Z459,(R (R Z4055 u48 48) u112 112),Z459,Z459⟩,(R u121 (R u91 Z1246 91) 121),(R u6 Z1920 6),Z2840⟩,⟨⟨(R u70 Z676 70),Z4164,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,(R (R Z2168 u105 105) u122 122),Z3247⟩,⟨Z886,Z1537,(R u57 (R u51 Z2490 51) 57),Z3517⟩,⟨(R u6 Z1074 6),Z1725,Z2742,Z3816⟩⟩⟩,⟨⟨⟨⟨Z161,Z3868,Z161,Z161⟩,(R u7 Z1126 7),Z1799,Z2767⟩,⟨⟨Z554,Z4093,Z554,Z554⟩,Z1307,(R u7 Z1968 7),Z2902⟩,⟨(R u71 Z732 71),Z1468,(R Z2301 u61 61),Z3317⟩,⟨Z956,Z1576,(R (R Z2567 u52 52) u58 58),Z3611⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4018,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1172,Z1848,Z2791⟩,⟨⟨Z610,(R (R Z4115 u48 48) u112 112),Z610,Z610⟩,(R (R u91 Z1373 91) u123 123),Z2011,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u65 Z821 65),Z1494,Z2346,Z3375⟩,⟨Z1003,Z1635,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3665⟩⟩,⟨⟨⟨Z424,Z4039,Z424,Z424⟩,Z1207,Z1892,Z2814⟩,⟨⟨(R u6 Z647 6),(R (R Z4146 u48 48) u112 112),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1404 91),Z2124,(R (R Z3206 u122 122) u125 125)⟩,⟨Z860,Z1520,Z2396,Z3445⟩,⟨Z1048,(R u65 Z1685 65),(R Z2697 u115 115),Z3778⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4060,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 (R u91 Z1255 91) 121),(R u6 Z1925 6),(R Z2853 u115 115)⟩,⟨Z686,Z1420,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z895 u66 66),Z1549,(R u57 (R u51 Z2499 51) 57),Z3546⟩,⟨(R u70 Z1089 70),Z1733,(R Z2750 u125 125),Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3876,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1142 71),(R u44 Z1810 44),Z2776⟩,⟨⟨(R Z575 u108 108),Z4098,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1319 u122 122),Z1979,Z2908⟩,⟨Z771,(R Z1479 u125 125),Z2317,Z3321⟩,⟨Z978,Z1587,Z2573,Z3616⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4024 u48 48) u112 112),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1184 u8 8),Z1852,Z2796⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,Z1387,Z2038,(R (R Z3104 u108 108) u122 122)⟩,⟨(R u65 Z830 65),Z1500,Z2361,Z3382⟩,⟨(R Z1025 u5 5),Z1639,Z2685,Z3708⟩⟩,⟨⟨⟨Z440,Z4044,Z440,Z440⟩,(R Z1214 u72 72),(R Z1902 u69 69),(R u51 Z2819 51)⟩,⟨⟨Z656,Z4151,Z656,Z656⟩,(R u91 Z1408 91),(R u44 Z2132 44),Z3211⟩,⟨Z872,Z1526,(R u107 Z2420 107),Z3477⟩,⟨Z1057,Z1705,Z2707,Z3786⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4078,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1261 121),(R u70 Z1941 70),(R Z2857 u115 115)⟩,⟨(R u7 Z700 7),Z1434,(R u44 Z2237 44),Z3295⟩,⟨(R u51 Z902 51),Z1562,(R u57 Z2506 57),Z3563⟩,⟨(R u70 Z1097 70),(R Z1743 u66 66),Z2754,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1105,(R u51 Z1749 51),Z2759⟩,⟨⟨(R u91 Z512 91),Z4085,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1291 u58 58),(R u70 Z1950 70),(R (R Z2885 u52 52) u64 64)⟩,⟨(R u71 Z720 71),Z1455,Z2278,Z3305⟩,⟨(R u91 Z926 91),(R u91 Z1567 91),(R u121 Z2532 121),Z3582⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3881,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),Z1831,Z2783⟩,⟨⟨Z580,Z4104,Z580,Z580⟩,(R u91 Z1354 91),(R u71 Z1997 71),(R u57 Z2928 57)⟩,⟨(R u1 Z795 1),Z1486,(R (R Z2328 u105 105) u125 125),Z3331⟩,⟨Z993,(R Z1613 u64 64),Z2583,Z3642⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4030,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1193,(R Z1875 u5 5),Z2805⟩,⟨⟨(R Z628 u69 69),Z4136,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1392,(R u57 Z2070 57),(R (R Z3183 u58 58) u61 61)⟩,⟨Z840,Z1512,Z2374,Z3390⟩,⟨Z1034,(R u1 Z1653 1),Z2690,Z3746⟩⟩,⟨⟨⟨Z453,Z4050,Z453,Z453⟩,(R u57 Z1226 57),(R u6 Z1914 6),Z2834⟩,⟨⟨(R u70 Z670 70),Z4161,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1413,(R (R Z2165 u105 105) u108 108),(R (R Z3235 u61 61) u64 64)⟩,⟨Z880,Z1532,(R u107 Z2427 107),Z3501⟩,⟨(R u6 Z1069 6),Z1721,Z2733,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1120 7),(R u107 Z1777 107),Z2764⟩,⟨⟨Z527,Z4089,Z527,Z527⟩,(R Z1295 u58 58),(R u7 Z1962 7),Z2896⟩,⟨(R u71 Z727 71),Z1462,(R Z2297 u61 61),(R Z3314 u112 112)⟩,⟨Z951,(R u91 Z1572 91),(R (R Z2562 u52 52) u58 58),Z3596⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3886,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1158,Z1841,Z2787⟩,⟨⟨Z599,Z4111,Z599,Z599⟩,(R (R u91 Z1370 91) u123 123),(R u71 Z2003 71),Z3052⟩,⟨(R u1 Z806 1),Z1491,Z2336,Z3341⟩,⟨Z999,Z1626,(R Z2591 u122 122),Z3654⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4035,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1200,Z1886,(R u51 Z2811 51)⟩,⟨⟨Z633,(R (R Z4143 u48 48) u112 112),Z633,Z633⟩,(R Z1400 u27 27),(R u57 Z2083 57),Z3200⟩,⟨Z854,Z1517,(R Z2379 u112 112),Z3417⟩,⟨Z1041,(R u65 Z1676 65),(R Z2694 u115 115),Z3763⟩⟩,⟨⟨⟨Z460,Z4056,Z460,Z460⟩,(R u121 Z1249 121),(R u6 Z1921 6),Z2841⟩,⟨⟨(R u70 Z677 70),Z4165,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,(R (R Z2169 u108 108) u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨Z889,Z1538,(R u57 Z2493 57),Z3519⟩,⟨(R u6 Z1076 6),Z1727,Z2745,Z3817⟩⟩⟩,⟨⟨⟨⟨Z187,Z3873,Z187,Z187⟩,(R u7 Z1127 7),Z1800,Z2768⟩,⟨⟨Z555,(R (R Z4094 u48 48) u112 112),Z555,Z555⟩,Z1312,(R u7 Z1971 7),Z2903⟩,⟨Z742,(R Z1476 u125 125),Z2304,Z3318⟩,⟨Z962,(R u91 Z1578 91),Z2568,Z3613⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4019,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1176,(R Z1849 u108 108),Z2792⟩,⟨⟨Z612,Z4116,Z612,Z612⟩,(R (R u91 Z1374 91) u123 123),Z2017,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u65 Z824 65),Z1496,Z2348,Z3376⟩,⟨Z1004,Z1636,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3684⟩⟩,⟨⟨⟨Z431,(R (R Z4040 u48 48) u112 112),Z431,Z431⟩,(R Z1210 u72 72),Z1895,Z2815⟩,⟨⟨(R u6 Z648 6),Z4148,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1405 91),Z2126,(R (R Z3207 u122 122) u125 125)⟩,⟨Z863,Z1522,Z2398,Z3446⟩,⟨(R Z1051 u69 69),(R Z1687 u105 105),(R Z2698 u115 115),Z3780⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4061,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1935 70),(R Z2854 u115 115)⟩,⟨(R u7 Z688 7),Z1421,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3291⟩,⟨(R Z896 u66 66),Z1550,(R u57 (R u51 Z2502 51) 57),Z3550⟩,⟨(R u70 Z1091 70),Z1736,(R Z2751 u125 125),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3877,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),(R Z1822 u52 52),Z2777⟩,⟨⟨(R Z576 u108 108),Z4099,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1320 u122 122),(R u71 Z1988 71),Z2909⟩,⟨Z777,(R Z1480 u125 125),(R (R Z2323 u105 105) u125 125),Z3323⟩,⟨Z981,Z1598,Z2574,Z3619⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4025,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1186 u8 8),Z1860,Z2797⟩,⟨⟨Z619,Z4121,Z619,Z619⟩,Z1388,Z2043,Z3158⟩,⟨(R u65 Z832 65),Z1508,Z2362,Z3384⟩,⟨(R Z1027 u5 5),Z1640,Z2686,Z3710⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4045,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1215 u72 72),(R Z1904 u69 69),Z2820⟩,⟨⟨(R u70 Z661 70),Z4152,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1409 91),Z2135,Z3231⟩,⟨Z873,Z1528,(R u107 Z2421 107),Z3483⟩,⟨(R u6 Z1060 6),Z1707,(R Z2721 u61 61),Z3787⟩⟩,⟨⟨⟨(R u91 Z503 91),Z4079,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1269,(R u70 Z1944 70),Z2859⟩,⟨(R u7 Z701 7),Z1439,(R u44 Z2238 44),Z3297⟩,⟨(R u51 Z905 51),Z1563,(R u121 Z2519 121),Z3564⟩,⟨(R u70 Z1099 70),(R Z1744 u66 66),Z2755,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1113 7),(R u51 Z1752 51),Z2760⟩,⟨⟨(R u107 Z513 107),Z4086,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1292 u58 58),(R u70 Z1951 70),Z2890⟩,⟨(R u71 Z721 71),Z1456,Z2280,Z3308⟩,⟨(R u91 Z929 91),Z1569,(R Z2537 u115 115),Z3589⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3882,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),Z1832,Z2784⟩,⟨⟨Z584,(R (R Z4105 u48 48) u112 112),Z584,Z584⟩,(R u91 Z1356 91),(R u71 Z1999 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u1 Z798 1),Z1487,Z2329,Z3333⟩,⟨Z995,Z1617,Z2586,Z3644⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4031,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1194,Z1879,Z2806⟩,⟨⟨(R Z630 u69 69),Z4137,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1393,(R u57 Z2072 57),(R (R Z3184 u58 58) u64 64)⟩,⟨Z845,Z1513,(R Z2376 u112 112),Z3412⟩,⟨Z1035,(R u1 Z1655 1),Z2691,Z3749⟩⟩,⟨⟨⟨Z454,Z4052,Z454,Z454⟩,(R u57 Z1235 57),(R u6 Z1915 6),Z2835⟩,⟨⟨(R u70 Z673 70),Z4162,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1414,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3245⟩,⟨Z882,Z1533,(R Z2432 u112 112),Z3505⟩,⟨(R u6 Z1071 6),Z1722,Z2736,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1122 7),(R u107 Z1783 107),Z2765⟩,⟨⟨(R u44 Z540 44),Z4090,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1303,(R u7 Z1965 7),Z2899⟩,⟨(R u71 Z729 71),Z1465,(R Z2299 u61 61),(R Z3315 u112 112)⟩,⟨Z952,(R u91 Z1573 91),(R (R Z2563 u52 52) u58 58),Z3606⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4015,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1163,(R Z1846 u108 108),Z2788⟩,⟨⟨(R Z601 u5 5),Z4112,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1371 91) u123 123),(R u71 Z2004 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z811 1),Z1492,Z2337,Z3372⟩,⟨Z1001,Z1628,(R Z2592 u122 122),Z3661⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4036,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1202,Z1889,(R u51 Z2812 51)⟩,⟨⟨(R u6 Z638 6),(R (R Z4144 u48 48) u112 112),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1402 91),Z2117,Z3204⟩,⟨Z856,Z1518,(R Z2381 u112 112),Z3441⟩,⟨Z1043,(R u65 Z1679 65),(R Z2695 u115 115),Z3775⟩⟩,⟨⟨⟨Z463,Z4058,Z463,Z463⟩,(R u121 Z1251 121),(R u6 Z1923 6),Z2846⟩,⟨⟨(R u70 Z679 70),Z4166,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1418,(R u107 Z2214 107),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z892 u66 66),Z1543,(R u57 Z2496 57),Z3521⟩,⟨(R u6 Z1077 6),Z1730,(R Z2747 u125 125),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3874,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1129 7),(R u44 Z1801 44),Z2770⟩,⟨⟨Z556,Z4095,Z556,Z556⟩,(R Z1317 u122 122),(R u7 Z1976 7),Z2906⟩,⟨Z745,(R Z1477 u125 125),Z2306,Z3319⟩,⟨(R Z973 u52 52),(R u91 Z1579 91),Z2570,Z3614⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4021,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1178,(R Z1850 u108 108),Z2793⟩,⟨⟨Z613,Z4118,Z613,Z613⟩,Z1375,Z2023,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u65 Z826 65),Z1497,(R Z2351 u48 48),Z3378⟩,⟨Z1013,Z1637,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3689⟩⟩,⟨⟨⟨Z433,Z4041,Z433,Z433⟩,(R Z1212 u72 72),(R Z1900 u69 69),(R u51 Z2817 51)⟩,⟨⟨(R u6 Z651 6),Z4149,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1406 91),(R u44 Z2128 44),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z866 u2 2),Z1523,(R (R Z2404 u43 43) u48 48),Z3458⟩,⟨(R Z1053 u69 69),Z1693,Z2700,Z3783⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4062,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1938 70),(R Z2855 u115 115)⟩,⟨(R u7 Z694 7),Z1427,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3292⟩,⟨(R Z897 u66 66),(R Z1555 u27 27),(R u57 (R u51 Z2503 51) 57),Z3551⟩,⟨(R u70 Z1093 70),(R Z1741 u66 66),(R Z2752 u125 125),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3878,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1146 71),Z1826,Z2780⟩,⟨⟨(R Z577 u108 108),Z4100,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1321 u122 122),(R u71 Z1991 71),Z2911⟩,⟨(R (R Z787 u72 72) u112 112),Z1481,(R (R Z2325 u105 105) u125 125),Z3325⟩,⟨Z986,(R Z1609 u64 64),Z2577,Z3620⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4027,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1187 u8 8),Z1863,Z2800⟩,⟨⟨Z622,Z4122,Z622,Z622⟩,Z1389,Z2049,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z834 65),Z1509,Z2363,Z3385⟩,⟨(R Z1028 u5 5),(R u1 Z1644 1),Z2687,Z3735⟩⟩,⟨⟨⟨Z448,Z4046,Z448,Z448⟩,Z1216,Z1905,Z2821⟩,⟨⟨(R u70 Z664 70),Z4158,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1410 91),(R Z2142 u58 58),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z875,Z1529,Z2422,Z3491⟩,⟨(R u6 Z1063 6),Z1710,(R Z2722 u61 61),Z3789⟩⟩,⟨⟨⟨(R u91 Z506 91),Z4081,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1271,(R u70 Z1946 70),(R (R Z2880 u52 52) u64 64)⟩,⟨(R u7 Z706 7),(R Z1450 u61 61),(R u44 Z2239 44),Z3299⟩,⟨(R u51 Z911 51),Z1564,(R u121 Z2522 121),Z3566⟩,⟨(R u70 Z1100 70),(R Z1745 u66 66),Z2756,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3860,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1116 7),(R (R Z1768 u3 3) u43 43),Z2761⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z4087,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R Z1293 u58 58),Z1952,Z2892⟩,⟨(R u71 Z723 71),Z1457,Z2283,(R Z3311 u112 112)⟩,⟨(R u91 Z935 91),Z1570,Z2541,Z3591⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3883,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1155 71),Z1835,Z2785⟩,⟨⟨Z590,Z4108,Z590,Z590⟩,(R u91 Z1360 91),(R u71 Z2000 71),(R u121 Z2943 121)⟩,⟨(R u1 Z802 1),Z1488,Z2334,Z3335⟩,⟨Z996,Z1620,(R Z2588 u122 122),Z3645⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4032,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1196,Z1880,(R u51 Z2807 51)⟩,⟨⟨(R Z631 u69 69),(R (R Z4140 u48 48) u112 112),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1394,(R u57 Z2074 57),Z3198⟩,⟨Z847,Z1514,(R Z2377 u112 112),Z3413⟩,⟨Z1037,(R u65 Z1670 65),Z2692,Z3756⟩⟩,⟨⟨⟨Z457,Z4054,Z457,Z457⟩,(R Z1237 u27 27),(R u6 Z1918 6),Z2836⟩,⟨⟨(R u70 Z674 70),Z4163,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3246⟩,⟨Z884,Z1534,Z2488,Z3512⟩,⟨(R u6 Z1073 6),Z1724,Z2738,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3866,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1124 7),(R (R Z1795 u67 67) u115 115),Z2766⟩,⟨⟨(R u44 Z543 44),Z4091,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1306,(R u7 Z1967 7),Z2900⟩,⟨(R u71 Z730 71),Z1466,(R Z2300 u61 61),(R Z3316 u112 112)⟩,⟨Z953,Z1575,(R (R Z2565 u52 52) u58 58),Z3610⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4016,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1168,(R Z1847 u108 108),Z2790⟩,⟨⟨(R Z602 u5 5),Z4114,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1372 91) u123 123),Z2005,Z3096⟩,⟨Z814,Z1493,Z2339,Z3373⟩,⟨Z1002,Z1634,(R Z2593 u122 122),Z3663⟩⟩,⟨⟨⟨Z421,Z4037,Z421,Z421⟩,Z1204,Z1890,(R u51 Z2813 51)⟩,⟨⟨(R u6 Z642 6),(R (R Z4145 u48 48) u112 112),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1403 91),Z2122,(R (R Z3205 u122 122) u125 125)⟩,⟨Z858,Z1519,Z2382,Z3443⟩,⟨Z1045,(R u65 Z1682 65),(R Z2696 u115 115),Z3776⟩⟩,⟨⟨⟨Z466,Z4059,Z466,Z466⟩,(R u121 Z1252 121),(R u6 Z1924 6),Z2847⟩,⟨⟨Z682,Z4167,Z682,Z682⟩,Z1419,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z894 u66 66),Z1544,(R u57 Z2497 57),Z3524⟩,⟨(R u70 Z1086 70),Z1731,(R Z2748 u125 125),Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3875,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1139 71),(R u44 Z1804 44),Z2771⟩,⟨⟨Z567,Z4097,Z567,Z567⟩,(R Z1318 u122 122),(R u7 Z1978 7),Z2907⟩,⟨(R (R Z761 u8 8) u48 48),(R Z1478 u125 125),Z2311,Z3320⟩,⟨(R Z976 u52 52),Z1584,Z2571,Z3615⟩⟩,⟨⟨⟨Z368,Z4023,Z368,Z368⟩,Z1181,(R Z1851 u108 108),Z2794⟩,⟨⟨Z616,Z4119,Z616,Z616⟩,Z1386,(R (R Z2033 u8 8) u48 48),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u65 Z828 65),Z1499,Z2360,Z3380⟩,⟨Z1022,Z1638,Z2684,Z3696⟩⟩,⟨⟨⟨Z437,Z4043,Z437,Z437⟩,(R Z1213 u72 72),(R Z1901 u69 69),(R u51 Z2818 51)⟩,⟨⟨(R u6 Z653 6),Z4150,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1407 91),(R u44 Z2130 44),(R Z3210 u122 122)⟩,⟨(R Z868 u2 2),Z1525,(R u107 Z2419 107),Z3472⟩,⟨(R Z1055 u69 69),Z1701,Z2704,Z3784⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4077,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1260 121),(R u70 Z1940 70),Z2856⟩,⟨(R u7 Z695 7),Z1428,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3294⟩,⟨Z898,(R u91 Z1561 91),(R u57 Z2505 57),Z3555⟩,⟨(R u70 Z1095 70),(R Z1742 u66 66),Z2753,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3879,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1148 71),Z1828,Z2781⟩,⟨⟨(R Z578 u108 108),Z4101,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u91 Z1350 91),(R u71 Z1993 71),(R u57 Z2926 57)⟩,⟨(R (R Z789 u72 72) u112 112),Z1482,(R Z2326 u125 125),Z3327⟩,⟨Z987,(R Z1610 u64 64),Z2579,Z3633⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4028,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1190,Z1869,Z2801⟩,⟨⟨Z625,(R (R Z4132 u48 48) u112 112),Z625,Z625⟩,Z1390,(R (R Z2059 u72 72) u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z835 65),Z1510,Z2365,Z3386⟩,⟨Z1031,(R u1 Z1647 1),Z2688,Z3737⟩⟩,⟨⟨⟨Z450,Z4047,Z450,Z450⟩,(R u57 Z1223 57),(R u6 Z1909 6),(R u51 Z2823 51)⟩,⟨⟨(R u70 Z667 70),Z4159,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1411 91),Z2161,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z876,Z1530,Z2424,Z3495⟩,⟨(R u6 Z1065 6),(R Z1715 u2 2),(R Z2726 u61 61),Z3801⟩⟩,⟨⟨⟨(R u107 Z507 107),(R (R Z4082 u48 48) u112 112),(R u107 Z507 107),(R u107 Z507 107)⟩,Z1274,(R u70 Z1947 70),(R (R Z2881 u52 52) u64 64)⟩,⟨(R u71 Z714 71),(R Z1451 u61 61),(R u44 Z2243 44),Z3301⟩,⟨(R (R Z919 u3 3) u27 27),(R u91 Z1565 91),(R u121 Z2523 121),Z3568⟩,⟨(R u70 Z1102 70),Z1746,Z2757,Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
