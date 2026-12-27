import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178785) (lf 286739) (lf 286739)) (node (lf 129205167038635) (lf 2064508) (lf 129205167038635) (lf 129205167038635)) (lf 1614019) (lf 140202699579551)) (node (node (lf 47832446984211) (lf 3473749) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607913) (lf 12175256455500821782594) (lf 59930565173291)) (node (node (lf 10478020867438799962132) (lf 3383707) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 136902151184553) (lf 123709085573325) (lf 69826438324303)) (node (node (lf 6644097059) (lf 109964048269376) (lf 6644097059) (lf 6644097059)) (lf 34638576148511) (lf 190221820583962) (lf 139104060407996))) (node (node (node (lf 13423149193) (lf 3195179) (lf 13423149193) (lf 13423149193)) (lf 7315234853) (lf 117111478853827) (lf 123709890896033)) (node (node (lf 1253401) (lf 3440993) (lf 1253401) (lf 1253401)) (lf 12617810068) (lf 5436448837) (lf 129758144315562)) (node (node (lf 6375612447) (lf 1245208) (lf 6375612447) (lf 6375612447)) (lf 11584834533905444192282) (lf 1761475) (lf 1974385)) (node (node (lf 15369281699) (lf 125357748158536) (lf 15369281699) (lf 15369281699)) (lf 105015911309487) (lf 121510733455565) (lf 3187075))) (node (node (node (lf 1543675923) (lf 3277119) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 47834057990211) (lf 55531981545509)) (node (node (lf 119307280490633) (lf 3285391) (lf 119307280490633) (lf 119307280490633)) (lf 101167352037526) (lf 5436465223) (lf 68727060930605)) (node (node (lf 14966579351) (lf 128654135607336) (lf 14966579351) (lf 14966579351)) (lf 68723839311917) (lf 188022797295686) (lf 1085498367919587536)) (node (node (lf 95668787273890) (lf 119861129461846) (lf 95668787273890) (lf 95668787273890)) (lf 35738356260897) (lf 9298167940976408625308) (lf 3178765))) (node (node (node (lf 1243039678521843730) (lf 3342663) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 16040583343) (lf 128107668906183) (lf 132506789388457)) (node (node (lf 102814874558611) (lf 3408249) (lf 102814874558611) (lf 102814874558611)) (lf 12416639145) (lf 14966972615) (lf 139104396091597)) (node (node (lf 123705863954585) (lf 136351656640566) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472877) (lf 123709622493385) (lf 16712007864)) (node (node (lf 128105521225897) (lf 125359358771296) (lf 128105521225897) (lf 128105521225897)) (lf 106115288670369) (lf 69825364418639) (lf 3326229)))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 129205167022243) (lf 138554169589866) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 9371950412022486253726)) (node (node (lf 87421443301523) (lf 3408215) (lf 87421443301523) (lf 87421443301523)) (lf 1080969475564863656) (lf 120410282221763) (lf 58830516477995)) (node (node (lf 14832345243) (lf 3506559) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 123709085556937) (lf 140203907735787)) (node (node (lf 11476983971) (lf 123158187999296) (lf 11476983971) (lf 11476983971)) (lf 69823216672815) (lf 122610379350171) (lf 210015244632126))) (node (node (node (lf 1417373) (lf 3359031) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 117111747322053) (lf 1013431976714764448)) (node (node (lf 18143619751945) (lf 3539297) (lf 18143619751945) (lf 18143619751945)) (lf 30239992635415) (lf 13758980293) (lf 68727060930667)) (node (node (lf 4228112407) (lf 138548666662936) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 981902380739608722) (lf 1657386792662171696)) (node (node (lf 1026915284316102818) (lf 138551887888456) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200551866527) (lf 123709890928845) (lf 3260675))) (node (node (node (lf 3422740499) (lf 3440961) (lf 3422740499) (lf 3422740499)) (lf 4228243495) (lf 118210990497987) (lf 1603336999258325028)) (node (node (lf 7969822190145161576596) (lf 3408241) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558569) (lf 6375989323) (lf 132507057873125)) (node (node (lf 35736342749209) (lf 139649252048936) (lf 35736342749209) (lf 35736342749209)) (lf 12953559227) (lf 122610110881943) (lf 1085498367650955440)) (node (node (lf 1384489) (lf 128657222615126) (lf 1384489) (lf 1384489)) (lf 35738221944865) (lf 69825498701915) (lf 3293453))) (node (node (node (lf 14295408787) (lf 3195211) (lf 14295408787) (lf 14295408787)) (lf 62125695688745) (lf 128107668971721) (lf 136905372803273)) (node (node (lf 120409073901723) (lf 3506553) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 1712209) (lf 9298240007368016167116)) (node (node (lf 123708011454621) (lf 109963645616186) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401632412) (lf 119311307448473) (lf 2072701)) (node (node (lf 8560118009301034123400) (lf 136354475212896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 869299194305052832) (lf 140202833862875) (lf 3277079)))) (node (node (node (node (lf 1122313) (lf 3211559) (lf 1122313) (lf 1122313)) (node (lf 1053944578930204834) (lf 139654083887216) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042021443) (lf 193520556818464)) (node (node (lf 118208171548823) (lf 3359067) (lf 118208171548823) (lf 118208171548823)) (lf 3959840803) (lf 129207314800843) (lf 13355929156955920744490)) (node (node (lf 12684861589) (lf 102264782405656) (lf 12684861589) (lf 12684861589)) (lf 33539064422427) (lf 1008921229322191048) (lf 140203907735727)) (node (node (lf 55528357404707) (lf 131954281152576) (lf 55528357404707) (lf 55528357404707)) (lf 106115691405487) (lf 14967070923) (lf 1720444884026638398))) (node (node (node (lf 647199) (lf 3522871) (lf 647199) (lf 647199)) (lf 15906250925) (lf 954875284611965122) (lf 7181475939)) (node (node (lf 10330428900450345598984) (lf 3424613) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11437233557518980268054) (lf 14832771277) (lf 59930565189709)) (node (node (lf 10805829787) (lf 105564391079976) (lf 10805829787) (lf 10805829787)) (lf 103366643761306) (lf 186922681532436) (lf 132507192107217)) (node (node (lf 30239724216359) (lf 123159530176596) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751548590) (lf 139103322218653) (lf 3449251))) (node (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 117661570228418) (lf 128108474179749)) (node (node (lf 1269787) (lf 3506545) (lf 1269787) (lf 1269787)) (lf 66524279136297) (lf 7449862223) (lf 139104127639781)) (node (node (lf 53328528777241) (lf 116560447045686) (lf 53328528777241) (lf 53328528777241)) (lf 12685107373) (lf 123709622509781) (lf 2039929)) (node (node (lf 97318121824421) (lf 139652339056726) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238511067168) (lf 53332690001951) (lf 3244303))) (node (node (node (lf 14295474325) (lf 3342667) (lf 14295474325) (lf 14295474325)) (lf 62126769446957) (lf 8560226109437932765320) (lf 1117024664621449416)) (node (node (lf 981886983818403986) (lf 3375485) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297241) (lf 53331750395977) (lf 9298226494919463764140)) (node (node (lf 1008911880453079196) (lf 123157785346106) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738356244511) (lf 136904298930329) (lf 208915598770236)) (node (node (lf 58827831877675) (lf 128658162139236) (lf 58827831877675) (lf 58827831877675)) (lf 4765294659) (lf 123710025162911) (lf 3490073)))) (node (node (node (node (lf 145140367032329) (lf 3408169) (lf 145140367032329) (lf 145140367032329)) (lf 4094009387) (lf 11953868503918762827842) (lf 123710025179297)) (node (node (lf 819742003801809042) (lf 3318163) (lf 819742003801809042) (lf 819742003801809042)) (lf 12684927125) (lf 1679437) (lf 131407411765419)) (node (node (lf 1302559) (lf 117657945423896) (lf 1302559) (lf 1302559)) (lf 94902964506261946789871642) (lf 1794261) (lf 1144046262788374702)) (node (node (lf 11342749859) (lf 116561655005256) (lf 11342749859) (lf 11342749859)) (lf 106115691372703) (lf 999920078253801626) (lf 17114579134))) (node (node (node (lf 1695903) (lf 3440955) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 1026937276964864197) (lf 7181459491)) (node (node (lf 101715631349911) (lf 3359083) (lf 101715631349911) (lf 101715631349911)) (lf 101717107859607) (lf 15906611405) (lf 68727060930661)) (node (node (lf 10671579287) (lf 119858042454056) (lf 10671579287) (lf 10671579287)) (lf 35738222026781) (lf 121510330671253) (lf 132507057856721)) (node (node (lf 96218610196643) (lf 131955623329876) (lf 96218610196643) (lf 96218610196643)) (lf 9371806279240076607646) (lf 8265136760400524181660) (lf 3383707))) (node (node (node (lf 46730922074131) (lf 3342661) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 1477224663142154248) (lf 129757741613220)) (node (node (lf 10404224882845128286226) (lf 3473779) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023577) (lf 16040730831) (lf 139104127639725)) (node (node (lf 10625756950164884652056) (lf 125356540198966) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 139100906021021) (lf 123709622509721) (lf 25233924152)) (node (node (lf 128105521160359) (lf 131956025983066) (lf 128105521160359) (lf 128105521160359)) (lf 106115691323553) (lf 69825364451415) (lf 3178773))) (node (node (node (lf 47830433718291) (lf 3342673) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607919) (lf 1663051) (lf 1117024664621220008)) (node (node (lf 4093878299) (lf 3473789) (lf 4093878299) (lf 4093878299)) (lf 12416524441) (lf 12396644407632502292552) (lf 62129856929871)) (node (node (lf 2617548835) (lf 131953878499386) (lf 2617548835) (lf 2617548835)) (lf 69823350956087) (lf 9150593986187843240088) (lf 16980476124)) (node (node (lf 10994736874783114616866) (lf 139653278580836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644359235) (lf 140202699612375) (lf 3244315))))) (node (node (node (node (node (lf 548883) (lf 3211553) (lf 548883) (lf 548883)) (node (lf 102816082649251) (lf 2080894) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 8265145767599913156766)) (node (node (lf 47832447049751) (lf 3490133) (lf 47832447049751) (lf 47832447049751)) (lf 864788446912544936) (lf 12175328513094859710530) (lf 59930564976683)) (node (node (lf 10805813403) (lf 3408255) (lf 10805813403) (lf 10805813403)) (lf 136902151184537) (lf 123709085573321) (lf 69826438324271)) (node (node (lf 6644129827) (lf 116561118134336) (lf 6644129827) (lf 6644129827)) (lf 69823216705591) (lf 190221619118106) (lf 2089087))) (node (node (node (lf 368669) (lf 3260715) (lf 368669) (lf 368669)) (lf 7315365933) (lf 125907571876035) (lf 123709622460577)) (node (node (lf 18143619768341) (lf 3473761) (lf 18143619768341) (lf 18143619768341)) (lf 103366442385556) (lf 7315529805) (lf 130857655943338)) (node (node (lf 2080595991) (lf 128653061865496) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 1761427) (lf 62129856946257)) (node (node (lf 11611218085) (lf 1638472) (lf 11611218085) (lf 11611218085)) (lf 105015911309471) (lf 139103053766869) (lf 3195139))) (node (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 1468216364308684866) (lf 59930162274341)) (node (node (lf 119309428007061) (lf 3309935) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552431766) (lf 6376005711) (lf 68726792429645)) (node (node (lf 14966841503) (lf 131952670539816) (lf 14966841503) (lf 14966841503)) (lf 68723839311901) (lf 188022797295638) (lf 1085498367919587504)) (node (node (lf 100066833784994) (lf 123159664394326) (lf 100066833784994) (lf 100066833784994)) (lf 35738356228145) (lf 1826911) (lf 3195149))) (node (node (node (lf 10268876947) (lf 3424585) (lf 10268876947) (lf 10268876947)) (lf 8781505959783715651750) (lf 128107132035269) (lf 136904835899593)) (node (node (lf 120409073885339) (lf 3424633) (lf 120409073885339) (lf 120409073885339)) (lf 12416639129) (lf 16040714439) (lf 139104396091565)) (node (node (lf 123708011454623) (lf 138550679928886) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472861) (lf 136904298930389) (lf 16711876792)) (node (node (lf 6789194545579406164104) (lf 1835104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 69825364418591) (lf 3162391)))) (node (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 837765199746654370) (lf 139653681234026) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734143692867) (lf 1843297)) (node (node (lf 100615582834835) (lf 3424599) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 129206375243971) (lf 13355938164705535475786)) (node (node (lf 10805813397) (lf 3539327) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 132505178579145) (lf 132507192090831)) (node (node (lf 93469629776035) (lf 125357211287616) (lf 93469629776035) (lf 93469629776035)) (lf 69823216672799) (lf 14832853195) (lf 210015244501054))) (node (node (node (lf 1679517) (lf 3408183) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 125907840344261) (lf 1013431976714698912)) (node (node (lf 10330320810210796666888) (lf 3342691) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638307581975) (lf 14832738507) (lf 62129722712141)) (node (node (lf 6375596055) (lf 139648178307096) (lf 6375596055) (lf 6375596055)) (lf 104466222637226) (lf 1744981) (lf 1657386792661942320)) (node (node (lf 1368103) (lf 139651399532616) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 139103322218709) (lf 3326211))) (node (node (node (lf 10134659219) (lf 3473729) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 118211393167559) (lf 1603340847750348836)) (node (node (lf 7969822186296669536392) (lf 3441009) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 7449731147) (lf 139104396091627)) (node (node (lf 53328528793625) (lf 102266795671606) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187757) (lf 14967038151) (lf 1085497268139327664)) (node (node (lf 89462576903014139050622984) (lf 131955757547606) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11806208975238779568176) (lf 53332690034719) (lf 3326221))) (node (node (node (lf 10537345173) (lf 3244363) (lf 10537345173) (lf 10537345173)) (lf 62126769446959) (lf 128107132035209) (lf 136905372803241)) (node (node (lf 120409073868947) (lf 3539321) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184567) (lf 53331750412361) (lf 9298240007368016167084)) (node (node (lf 123708011454617) (lf 116560715481146) (lf 123708011454617) (lf 123708011454617)) (lf 1564735) (lf 136903762026649) (lf 25502392428)) (node (node (lf 8560118009301034107016) (lf 138553498501216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 869299194036617376) (lf 123710025195679) (lf 3326231)))) (node (node (node (node (lf 40134926082057) (lf 3227943) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 138555109113976) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 1585320401457250336)) (node (node (lf 118209782161559) (lf 3391835) (lf 118209782161559) (lf 118209782161559)) (lf 3959840787) (lf 129207314768067) (lf 131407546245323)) (node (node (lf 14832345237) (lf 105563317338136) (lf 14832345237) (lf 14832345237)) (lf 34638576115755) (lf 1080978823360118984) (lf 140203773485263)) (node (node (lf 55528357437477) (lf 136352327729216) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 14967070875) (lf 140203773386943))) (node (node (node (lf 647215) (lf 3211577) (lf 647215) (lf 647215)) (lf 12684992677) (lf 1026932878649893058) (lf 6778806339)) (node (node (lf 10330428900450345582600) (lf 3457381) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11437260579666835849238) (lf 15906513101) (lf 59930565189677)) (node (node (lf 10805829783) (lf 109962437656616) (lf 10805829783) (lf 10805829783)) (lf 104466155389082) (lf 186922681532436) (lf 132507192074449)) (node (node (lf 30239724199971) (lf 125358553464916) (lf 30239724199971) (lf 30239724199971)) (lf 9371810785588751548574) (lf 139103053717709) (lf 3482023))) (node (node (node (lf 1237139) (lf 3178821) (lf 1237139) (lf 1237139)) (lf 12819243183) (lf 1646665) (lf 129757943210180)) (node (node (lf 50031738724379) (lf 3359091) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 14027448523) (lf 130307900350669)) (node (node (lf 53330676293661) (lf 117659958689846) (lf 53330676293661) (lf 53330676293661)) (lf 12685107357) (lf 136903762043093) (lf 3080313)) (node (node (lf 101716168335525) (lf 123159932829786) (lf 101716168335525) (lf 101716168335525)) (lf 11806208974138999439392) (lf 69825498701903) (lf 3260687))) (node (node (node (lf 954848893111279762) (lf 3178833) (lf 954848893111279762) (lf 954848893111279762)) (lf 62126769446953) (lf 8560262138234951729288) (lf 1117024664621449384)) (node (node (lf 1286173) (lf 3391869) (lf 1286173) (lf 1286173)) (lf 12953526441) (lf 62127843418185) (lf 9298240007367613317292)) (node (node (lf 1008911880453079192) (lf 125356808634426) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 69823350956091) (lf 136903761928345) (lf 208915598770236)) (node (node (lf 58827831894059) (lf 131956697071716) (lf 58827831894059) (lf 58827831894059)) (lf 5033730115) (lf 140202833862863) (lf 3522841)))) (node (node (node (node (lf 110512261243017) (lf 3424553) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 11953940561512800755778) (lf 123710025113761)) (node (node (lf 963857191877664914) (lf 3342687) (lf 963857191877664914) (lf 963857191877664914)) (lf 12617973924) (lf 5436448843) (lf 130857723322570)) (node (node (lf 2214846491) (lf 119856968712216) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 1745091) (lf 1080995317913600174)) (node (node (lf 125905424130211) (lf 117661166649416) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117047) (lf 123709890977997) (lf 140203706269886))) (node (node (node (lf 1695919) (lf 3522875) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 1630279) (lf 13060772240729089523746)) (node (node (lf 88520954912905) (lf 3391851) (lf 88520954912905) (lf 88520954912905)) (lf 105015642742935) (lf 8707854109071898132676) (lf 62129722662989)) (node (node (lf 12819095707) (lf 123156577386536) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 990910679573102740) (lf 132507057856689)) (node (node (lf 100616656707747) (lf 136353669906516) (lf 100616656707747) (lf 100616656707747)) (lf 1581121) (lf 9298167940976811344028) (lf 3178761))) (node (node (node (lf 46731190509587) (lf 3162439) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 1477224663142137864) (lf 1062977070777794724)) (node (node (lf 10404368998033204142098) (lf 3506547) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279021593) (lf 13893198023) (lf 139104396091621)) (node (node (lf 10625756967207516225564) (lf 1490998) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12953559213) (lf 136903762043081) (lf 25233924152)) (node (node (lf 128104984289445) (lf 136354072559706) (lf 128104984289445) (lf 128104984289445)) (lf 106115557171377) (lf 52232909938719) (lf 3195157))) (node (node (node (lf 30238650343447) (lf 3375445) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766697) (lf 58829979623499) (lf 1925227)) (node (node (lf 2214830101) (lf 3506557) (lf 2214830101) (lf 2214830101)) (lf 16711622825) (lf 12396716465226540220488) (lf 62129856929839)) (node (node (lf 2885984291) (lf 136351925076026) (lf 2885984291) (lf 2885984291)) (lf 69823350956079) (lf 9150562459341049888920) (lf 16980476092)) (node (node (lf 102816082665643) (lf 1917034) (lf 102816082665643) (lf 102816082665643)) (lf 6644392003) (lf 140202699612367) (lf 3277083))))) (node (node (node (node (node (lf 548899) (lf 3277089) (lf 548899) (lf 548899)) (node (lf 129204361715875) (lf 131957099724906) (lf 129204361715875) (lf 129204361715875)) (lf 1630403) (lf 9371954918371161129118)) (node (node (lf 10256632915856673923090) (lf 3539285) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1080961229026328744) (lf 120410416455883) (lf 61030076801099)) (node (node (lf 10537361557) (lf 3441023) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 132505178595529) (lf 13503521126143666798638)) (node (node (lf 11208532131) (lf 117660629778496) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 1558297154224209946) (lf 69826438225983))) (node (node (node (lf 630813) (lf 3309867) (lf 630813) (lf 630813)) (lf 11879686315) (lf 125907840311491) (lf 1013431976714764496)) (node (node (lf 13745439023113) (lf 3490145) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 7315497029) (lf 1941613)) (node (node (lf 4228112411) (lf 131951596797976) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 1794243) (lf 62129722499121)) (node (node (lf 15369314469) (lf 128656283091016) (lf 15369314469) (lf 15369314469)) (lf 140200551866551) (lf 139103053766861) (lf 3219847))) (node (node (node (lf 3422724115) (lf 3375425) (lf 3422724115) (lf 3422724115)) (lf 4228243499) (lf 1468220762757849154) (lf 1603340847750594628)) (node (node (lf 101715631349897) (lf 3342703) (lf 101715631349897) (lf 101715631349897)) (lf 104465886920854) (lf 7449747535) (lf 68726792429613)) (node (node (lf 8191210140627843104918) (lf 136350717116456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658630518499585654812) (lf 188022327394326) (lf 8892402629997261095088)) (node (node (lf 100067236446375) (lf 125358687682646) (lf 100067236446375) (lf 100067236446375)) (lf 35738356228129) (lf 53332690034775) (lf 3244301))) (node (node (node (lf 117108257235091) (lf 3457353) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 128107668906181) (lf 136904835899561)) (node (node (lf 102815008776339) (lf 3449251) (lf 102815008776339) (lf 102815008776339)) (lf 16711622839) (lf 16040845519) (lf 139104127590605)) (node (node (lf 106113677893785) (lf 139650191573046) (lf 106113677893785) (lf 106113677893785)) (lf 16980091053) (lf 123709622493337) (lf 136904768684216)) (node (node (lf 8560118009301034123428) (lf 128657893703776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 869299194305118384) (lf 105784551419033653416149022) (lf 3211543)))) (node (node (node (node (lf 1597603) (lf 3227941) (lf 1597603) (lf 1597603)) (node (lf 1053937981860438178) (lf 136355548954736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 53332689952801)) (node (node (lf 118207768879251) (lf 3490135) (lf 118207768879251) (lf 118207768879251)) (lf 3691405347) (lf 129207314784459) (lf 13355938164705535475754)) (node (node (lf 12684894365) (lf 92369177608216) (lf 12684894365) (lf 12684894365)) (lf 33539064487979) (lf 132506252353741) (lf 132507192090799)) (node (node (lf 1351717) (lf 1572928) (lf 1351717) (lf 1351717)) (lf 96111964126363120197550110) (lf 14832853147) (lf 1720444884026638398))) (node (node (node (lf 1679533) (lf 3424567) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 125908377215173) (lf 1013431976446263456)) (node (node (lf 10330428900450345598996) (lf 3375461) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437260579666835947558) (lf 15906480331) (lf 62129722712109)) (node (node (lf 6375858207) (lf 100066832859176) (lf 6375858207) (lf 6375858207)) (lf 104466222637210) (lf 22817710148) (lf 1657386792527724592)) (node (node (lf 25841275035683) (lf 117661971955796) (lf 25841275035683) (lf 25841275035683)) (lf 140200551833759) (lf 123709890928797) (lf 3350935))) (node (node (node (lf 10403094675) (lf 3506497) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 113263121064130) (lf 130307766132933)) (node (node (lf 7969822190145161576584) (lf 3457393) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023607) (lf 6375989319) (lf 132507057873101)) (node (node (lf 53330676293663) (lf 105565330604086) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187741) (lf 14967038103) (lf 811059)) (node (node (lf 10920724719606218145800) (lf 136353804124246) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11806208975238779568160) (lf 53332690001999) (lf 3162383))) (node (node (node (lf 117108525703317) (lf 3260747) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605737) (lf 8560262142083443769540) (lf 132506789159081)) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 62127843434569) (lf 8855504637150434525356)) (node (node (lf 864779649745649816) (lf 117660227125306) (lf 864779649745649816) (lf 864779649745649816)) (lf 35738356244535) (lf 136904298930377) (lf 208915598770236)) (node (node (lf 1400875) (lf 139653010145376) (lf 1400875) (lf 1400875)) (lf 869298094524989600) (lf 123710025162959) (lf 3408153)))) (node (node (node (node (lf 145138219417609) (lf 3309863) (lf 145138219417609) (lf 145138219417609)) (node (lf 3288703019) (lf 139654620758136) (lf 3288703019) (lf 3288703019)) (lf 55531042054213) (lf 193520556703776)) (node (node (lf 118209782145171) (lf 3440987) (lf 118209782145171) (lf 118209782145171)) (lf 11289668611578869858322) (lf 981897982156300482) (lf 131407546245291)) (node (node (lf 14832607389) (lf 109961363914776) (lf 14832607389) (lf 14832607389)) (lf 34638576115739) (lf 1080987069898670284) (lf 140203773485231)) (node (node (lf 1315075283132653602) (lf 138551351017536) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 140200686117051) (lf 122610245001371) (lf 17114710238))) (node (node (node (lf 148439304618014) (lf 3309881) (lf 148439304618014) (lf 148439304618014)) (lf 15906218149) (lf 1026937276696404162) (lf 6778806307)) (node (node (lf 88520954929301) (lf 3506533) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091751) (lf 14832738501) (lf 68726792478797)) (node (node (lf 12819112095) (lf 116559507521576) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 186922681532436) (lf 132507192074417)) (node (node (lf 1324083581899038754) (lf 1736788) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 9371810785588751483038) (lf 139103053717661) (lf 3514795))) (node (node (node (lf 1269907) (lf 3195205) (lf 1269907) (lf 1269907)) (lf 16040468655) (lf 44535120453701) (lf 129757943210148)) (node (node (lf 50031738740763) (lf 3391859) (lf 50031738740763) (lf 50031738740763)) (lf 35737953443865) (lf 14027448519) (lf 130307900350637)) (node (node (lf 53330676293657) (lf 119858981978166) (lf 53330676293657) (lf 53330676293657)) (lf 16980091067) (lf 123709622509769) (lf 25233924152)) (node (node (lf 92919941079177) (lf 125358956118106) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421857) (lf 69825498701855) (lf 3293455))) (node (node (node (lf 1237015) (lf 3211601) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 8560262142083443769480) (lf 1080992018976014504)) (node (node (lf 2214830107) (lf 3416479) (lf 2214830107) (lf 2214830107)) (lf 12953526425) (lf 62128917192781) (lf 1957999)) (node (node (lf 1008911880453062808) (lf 1523770) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738356211759) (lf 9150593986187843240136) (lf 208915598770236)) (node (node (lf 58827831861283) (lf 136354743648356) (lf 58827831861283) (lf 58827831861283)) (lf 6644342851) (lf 140202833862815) (lf 3162395)))) (node (node (node (node (lf 11275534473) (lf 3457321) (lf 11275534473) (lf 11275534473)) (lf 7315267629) (lf 11953940565911115702338) (lf 123709890961617)) (node (node (lf 963870386017198226) (lf 3375457) (lf 963870386017198226) (lf 963870386017198226)) (lf 12617973908) (lf 5167996997) (lf 130857723322538)) (node (node (lf 2214846487) (lf 123155503644696) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 1745043) (lf 1144046262788145326)) (node (node (lf 11611185315) (lf 119860189937736) (lf 11611185315) (lf 11611185315)) (lf 140200686117039) (lf 139103322218715) (lf 140203706269886))) (node (node (node (lf 13825851550) (lf 3195197) (lf 13825851550) (lf 13825851550)) (lf 3288719403) (lf 47833655337027) (lf 1876069)) (node (node (lf 101715631349909) (lf 3457387) (lf 101715631349909) (lf 101715631349909)) (lf 104465954168998) (lf 1695823) (lf 62129722662957)) (node (node (lf 14966579355) (lf 125355600674856) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 1761367) (lf 132507057660081)) (node (node (lf 100617059377319) (lf 138552693194836) (lf 100617059377319) (lf 100617059377319)) (lf 35738356260921) (lf 9298167940976811278492) (lf 3211529))) (node (node (node (lf 46731190542357) (lf 3211591) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 128106595147973) (lf 136905372803301)) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (lf 11511056563710617518104) (lf 14966972619) (lf 132507057823949)) (node (node (lf 123705863954589) (lf 128655075131446) (lf 123705863954589) (lf 123705863954589)) (lf 12953559197) (lf 119311441666201) (lf 136904835801273)) (node (node (lf 128105521160357) (lf 138553095848026) (lf 128105521160357) (lf 128105521160357)) (lf 106115557171361) (lf 69825364451407) (lf 3227925))) (node (node (node (lf 47830836387863) (lf 3391829) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833321) (lf 58829979639883) (lf 61030211084363)) (node (node (lf 4093911069) (lf 3539325) (lf 4093911069) (lf 4093911069)) (lf 16711622809) (lf 12396716473473078771788) (lf 69826572574799)) (node (node (lf 3422855203) (lf 138550948364346) (lf 3422855203) (lf 3422855203)) (lf 69823350956063) (lf 1794139) (lf 16980345020)) (node (node (lf 102815948431523) (lf 1966192) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 140202699612319) (lf 3490077))))) (node (node (node (node (node (lf 141841429446674) (lf 3293473) (lf 141841429446674) (lf 141841429446674)) (node (lf 129205167055019) (lf 136355146301546) (lf 129205167055019) (lf 129205167055019)) (lf 1663171) (lf 9371954918370892693662)) (node (node (lf 10256777031044749778962) (lf 3359063) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1080969475564880044) (lf 129206509478091) (lf 61030076801067)) (node (node (lf 12684861595) (lf 3473791) (lf 12684861595) (lf 12684861595)) (lf 9150449853405433495704) (lf 132506252353743) (lf 13503584176538449985582)) (node (node (lf 11476967587) (lf 119859653066816) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 122610379350219) (lf 210015244632158))) (node (node (node (lf 147339658756124) (lf 3227955) (lf 147339658756124) (lf 147339658756124)) (lf 11611234469) (lf 125908377182403) (lf 8302034753247350751392)) (node (node (lf 18143619768329) (lf 3514795) (lf 18143619768329) (lf 18143619768329)) (lf 34638307680279) (lf 14027432139) (lf 62129722712165)) (node (node (lf 6375596059) (lf 136349643374616) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 1794195) (lf 1657386792662171728)) (node (node (lf 15369347237) (lf 131954818023496) (lf 15369347237) (lf 15369347237)) (lf 140200551866543) (lf 139103053766813) (lf 3227907))) (node (node (node (lf 1812127763) (lf 3408193) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 113812943986883) (lf 1603340847750594596)) (node (node (lf 6789122479188201341064) (lf 3375473) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 5302214727) (lf 110016382146554406048989228)) (node (node (lf 1318945) (lf 138549740404776) (lf 1318945) (lf 1318945)) (lf 11658900734477227884572) (lf 14564384919) (lf 1085498367919390896)) (node (node (lf 100067236438178) (lf 1753174) (lf 100067236438178) (lf 100067236438178)) (lf 35738222010401) (lf 53332690034767) (lf 3260685))) (node (node (node (lf 10537312403) (lf 3162443) (lf 10537312403) (lf 10537312403)) (lf 35737416622121) (lf 128106595131529) (lf 128108474212521)) (node (node (lf 120407194820755) (lf 3473785) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719529) (lf 8781650092566125297862) (lf 139104127590573)) (node (node (lf 123705863938201) (lf 105565599039546) (lf 123705863938201) (lf 123705863938201)) (lf 16980091037) (lf 136903762026697) (lf 136904768684216)) (node (node (lf 8560118005452542083208) (lf 131956428636256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 869299194305118368) (lf 123710025195727) (lf 3227927)))) (node (node (node (node (lf 13020446866) (lf 3309861) (lf 13020446866) (lf 13020446866)) (node (lf 1053944579064430763) (lf 138554572243056) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412128323) (lf 193520556818512)) (node (node (lf 100615985504407) (lf 3539287) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 129206509461699) (lf 13355938164705535279146)) (node (node (lf 14832378013) (lf 100065759117336) (lf 14832378013) (lf 14832378013)) (lf 33539064487963) (lf 132506252353737) (lf 140203907735759)) (node (node (lf 55528088969251) (lf 128655746220096) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405495) (lf 121510733373595) (lf 1720444884026638398))) (node (node (node (lf 13691617436) (lf 3506487) (lf 13691617436) (lf 13691617436)) (lf 12685025453) (lf 125908377247941) (lf 1013430876934635680)) (node (node (lf 10330428896601853558792) (lf 3391845) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11437260579666835947542) (lf 14027432133) (lf 68726792478821)) (node (node (lf 86441664369572614550798358) (lf 102265856147496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855787295844155546) (lf 22817710100) (lf 132507192107241)) (node (node (lf 30239321546787) (lf 119860995244116) (lf 30239321546787) (lf 30239321546787)) (lf 7084410014100092207262) (lf 139103322218701) (lf 3416479))) (node (node (node (lf 1220755) (lf 3522881) (lf 1220755) (lf 1220755)) (lf 11879702699) (lf 117661167575234) (lf 130307766132901)) (node (node (lf 7969822190145161560200) (lf 3482023) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772715033) (lf 7449731143) (lf 132507057873069)) (node (node (lf 35736342732825) (lf 109963377180726) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472891) (lf 999917878962077846) (lf 24831082546)) (node (node (lf 10920724719606218129416) (lf 138552827412566) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11806208975238779502624) (lf 69825498701911) (lf 3211535))) (node (node (node (lf 14295441557) (lf 3293515) (lf 14295441557) (lf 14295441557)) (lf 62125695672361) (lf 7969930299079227113608) (lf 136904835670185)) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 62128917192783) (lf 9298240007368015970476)) (node (node (lf 1008894837821505688) (lf 119859250413626) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738356244527) (lf 123709622395033) (lf 25502392380)) (node (node (lf 58827026571307) (lf 1867876) (lf 58827026571307) (lf 58827026571307)) (lf 1597507) (lf 140202833862871) (lf 3424537)))) (node (node (node (node (lf 145140366901257) (lf 3375401) (lf 145140366901257) (lf 145140366901257)) (node (lf 3020251173) (lf 139654889193596) (lf 3020251173) (lf 3020251173)) (lf 55531042086981) (lf 123710025212113)) (node (node (lf 118209782210711) (lf 3539291) (lf 118209782210711) (lf 118209782210711)) (lf 12685090981) (lf 1053955576194228418) (lf 130307900137643)) (node (node (lf 8117414157133615939732) (lf 116558433779736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 32439015923739) (lf 1761493) (lf 1144046262788374734)) (node (node (lf 1315106069726666786) (lf 139650862661696) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 106115691372719) (lf 14698504347) (lf 17114710206))) (node (node (node (lf 1433759) (lf 3391803) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 1026937276964839618) (lf 7181459523)) (node (node (lf 119307280507029) (lf 3539301) (lf 119307280507029) (lf 119307280507029)) (lf 105015777091735) (lf 15906480325) (lf 68726792478765)) (node (node (lf 14966595743) (lf 117659019165736) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 14832803989) (lf 132507191877809)) (node (node (lf 1324087980348203042) (lf 128657088397396) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 9371810785588483047582) (lf 9298167940976811344076) (lf 3547567))) (node (node (node (lf 1220629) (lf 3227973) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 1477224663142154308) (lf 127558718357668)) (node (node (lf 50031738707987) (lf 3424627) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023593) (lf 14966989007) (lf 139104127639757)) (node (node (lf 10625612834976808796184) (lf 123157516910646) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 139100906021037) (lf 136904298930391) (lf 25233924152)) (node (node (lf 128104447402149) (lf 1785946) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389089) (lf 52232909938767) (lf 3326223))) (node (node (node (lf 30238247673875) (lf 3244369) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849705) (lf 8560262142083443753096) (lf 1117020815994978472)) (node (node (lf 1946378261) (lf 3441021) (lf 1946378261) (lf 1946378261)) (lf 16711688377) (lf 62128917192777) (lf 69826572574827)) (node (node (lf 1335331) (lf 128655343566906) (lf 1335331) (lf 1335331)) (lf 35738356211743) (lf 8265118743802991411352) (lf 139104127525053)) (node (node (lf 10994520702001000833058) (lf 138553766936676) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033746499) (lf 122610245099727) (lf 3195163)))) (node (node (node (node (lf 13423018121) (lf 3162411) (lf 13423018121) (lf 13423018121)) (lf 4094009381) (lf 112713432342723) (lf 123709890961569)) (node (node (lf 963870386419851410) (lf 3408225) (lf 963870386419851410) (lf 963870386419851410)) (lf 12349374612) (lf 7315497035) (lf 1071986469458493610)) (node (node (lf 4228128799) (lf 125354526933016) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 1794263) (lf 1144045712696787118)) (node (node (lf 125905692565667) (lf 123158724870216) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117023) (lf 123709890977949) (lf 3162371))) (node (node (node (lf 1204243) (lf 3277117) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 47834058006599) (lf 59930162520133)) (node (node (lf 119307817394325) (lf 3342701) (lf 119307817394325) (lf 119307817394325)) (lf 104465954168982) (lf 5436465227) (lf 68727060930637)) (node (node (lf 12819095703) (lf 1376296) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 52232641372183) (lf 132506789224625)) (node (node (lf 100617059360931) (lf 139652204838996) (lf 100617059360931) (lf 100617059360931)) (lf 35738356260913) (lf 9298154428528259072156) (lf 3227913))) (node (node (node (lf 1243008891927830546) (lf 3227975) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 16040452263) (lf 128107132035271) (lf 132506789388489)) (node (node (lf 120407194837147) (lf 3375481) (lf 120407194837147) (lf 120407194837147)) (lf 12953526455) (lf 16040714443) (lf 132507057823917)) (node (node (lf 106113677910169) (lf 131953610063926) (lf 106113677910169) (lf 106113677910169)) (lf 16980123837) (lf 136903762043033) (lf 16712007896)) (node (node (lf 128104447385737) (lf 139652607492186) (lf 128104447385737) (lf 128104447385737)) (lf 106115557105825) (lf 69825364451359) (lf 3277077))) (node (node (node (lf 47832447000599) (lf 3424597) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607917) (lf 58829979607107) (lf 59930565173323)) (node (node (lf 4093878293) (lf 3359103) (lf 4093878293) (lf 4093878293)) (lf 106115288604825) (lf 114912858317001) (lf 69826572574767)) (node (node (lf 2886000675) (lf 139650460008506) (lf 2886000675) (lf 2886000675)) (lf 34638576148527) (lf 190221820584010) (lf 139104060407996)) (node (node (lf 129204227498147) (lf 2031736) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 140202699579599) (lf 3522847))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5543084bff85b61d625fecb3311bd2ace559852e97f701fc2a14bf98a861ed63da888c97ef09cc3944bf5882a14b25f9c4f717e317143074bef8dee1e1a5f6c52701d92fae21d847097d31bd43ca4be785de0b025b6cb6d15052f9617d876097c72db43234be18eb6297c3234bdf8b3a1df25eec155164d2f6e318864697b30dcc55d4bd785b21d623dbc7b7109d2f5647f87b9115a191a5e9c6f717a3173c3c34bcf8a5e2c343b94bcd94522eea590c41516412f2e03f8bc985160aba514ca2911612f1e172829a978b13dc3934bc389ee1cb25e0c07f177f0db41574bbd8c621ac420b864497771abc3b64bb985161d3a5dbc631176b1a9c3224bb3800e20443d1c8ef0f452ec60a987c38f8600d25d7c43b0a892eb603f85449757087c10d83d2975305341bb83d08f831f040134ba7866a2e96479876e97472b2c3ab4a2b9456238a555c4150c891e8655586448f3f1e843cf4ba186d60cd41f44b9f8d5e1daa5ceca2b10fd2e6e1cd83ea9733191451588b096c31dac479cb6111e5230e32288b30a591c1601a87050faa22644614b9783e207d42c0857f01a6035c5cac47f08f628fa3c6c3730f19219e476886697270ffc25484368573061415c829e95a32e4455886e115a12e463be877b0b6a2bda588c50d16212ac61b18ab0971f12cc2578652971b0b9c15e4b8b971616bc372877897172b543bc877b0b622ac25c4ca6709292e1e25c802f0b621bc25c2c4b508612e0e25a843696ff2dec37286e716fd2e065bd86e30dc22dfe524802f16fb0d8c3be4b7b8ef21dec1b08a498b4e29225bcc7b911a61d3a5bbc39b0f312dd617f816b01992dce2b7862c96e30d7c14e4b6f8bda18925b6ca5f0ea52dae12a87408f5f1ebc44f861096d306e40f34b6783760b025b2c53116c721f45b0c7af16bf23843a94b5d95e61d4a432c8cf10c92d6e2f68b598896153a5abc6a50ca52d562e2861096a710b429d4b5187062c1a5a7caa911c12d36119802e96970de43c44b4985fa1d8a5a3c2fd0ec12d163dc88870a812d0e3b58b41953e23c259fc55f0ec92cf63848794967723dc3b54b398b9e2cde1bc878a966b2a442a0488b91ca222a599c901110d210613981ce871b00d41c687d311822102598c1a50cc2195241ec8ef10792cae1b3836516552cbe3f188ed10012bf62618afc965b0bcc56f4ab785e62ada595c6e1005d2ca61a4829a91370bcc14083e28faf226c3d6c0350f5a1f5a593c4f70c252c962e28580964721f447a889e964313dc22d4b1f85ca1d9258ec6dd005d2c6e1af877c9037239440d4b19953e22b258bcaab15052c56352876c962710b43294b118dba1d2a57bc6e115ed2c3e1cd8ab8961b28a443f4b0b871e0afa584c3a506592c1e2e7878a960b1e2451cca3911fd2c0e54f889c956b1e5c55a87989603097401e47b18f622282527ca4f11fd2bfe17287628f6b1ed4474875695fb13143c34afb85ee1d8a57ccaaf0f0d22be47a88ae95ef1b8c01747f1914e1fc257ac6690ebd20a6414890110892bce3d888e28feb23b43fa4af190921ec44718754954f19bc5534aef8f1613443c44aed8bfe00f23fbc8ef0fed2bae1a7832c95d31d5c573caa10f152b962a084cf0f0d2b8e37e878695c30d7c16f83e695bf0a041f54add86aa0cb256dc42f005d2b6617282be95af0cec3b7481d8f66207256ac6e7005d2b4e180876095a316cc3bc4acf8eb22b363b78acb91c22b2647a88f2958f1ebc479876e958b155c3af4ac38aa61d8a534ca6911fd2b062ab85ef0c5a153c29084d50ebe117c2264abf8ab61d7a55ec39514692aee2e4878a95730b7c15f4a99953220a255bc28107d92ad6300871100792ace43e87af11c21d5a558c361005d2abe5508756955b1ed44414aab8a6222ce45988cf11012aa647a887c954f0bec3b24aa585e606940f24aa38eb61e24550c8df153f240447f4a9d91c62394465481391ba204a54dc2eb0ec12a663dc88df0eb12a5e368877a952b159c3af4a938f222a4644588e512092a3e17b8760951b1f4442fc8dd10bd2a2e2aa85ef0c592a2617282c0950f0d7c3bd48238ff623044114a85896a00ba541c4150c9116f608a85bd095612e43504a8186ba0d6c0174a678956299a53fc23d03ed29f643388ed10a529ee32b8655096e1b7c0174a798cae195425b843094ef138c5364a7584121a8a539c6310d4e1a32538c6310d5e1a2a537c8f11173240445c4a6d84c200f2535c4ad045600ba534c901102d299e256877894cb07ec1974a6387520e9c01e4a618e1e1e5252fc8af11ea238252ec0570a5d296e1d486010f3929663228a578f6622ca52ac07f055d294e2a1852f149e221a528c7af10fa14ba527c7b910f529362938a4b8a4a003a524c5a5005d291e1ac86d6948b1a743518237095a00ba521c18d03151f3e38a871300791f0e3e787a5804e1e943e1479f8f3e001a520c4930d4128fe00380270f3e23b43e04a3d920220a251bc03509f228dc3e64a3b910e28e63dc88df0ea528de47688728daf1b6436b802e946b0d241964a3387061e22518c415133d28be00380350f4623bc3e74a2d8f9e00d2515c76b14531ec447b4a278e9e1d54469890111bd28962908523001d288e1668756943b286c50e81a51443253450fc2d71259287650d82d1059a06944984a1b858e0a6a50cc105005d) (ReplayFast.packedGroup 6 0x27e268cca590d5e1912575c967166e252a480c6310c8922ae4558a050d5e27ca47ac3830f1523be4ba895b05160e0c18d48ed806e1c72472c4e50e3a237601b860691b7050404d48d78282027a460c8c1125a0b2c48648c185aa0b2448748ab8d521ae44f848a7812a0afa44cc2850462089434e48938d3621b43794891853e0a7411981a8911b0db416483ca90df198c3b2486d8d3608ac351486982aa0b541e94843871e2baa013c843004d001e42180068fd7210c3f547e190861f8201ac8990069214644c886e900f226440347c791821f1a3d5c8c10f551ea646087a890772304436429591ba0a523d3c8dd0f4d203646e880c8fcf23743f347dd91ba1f723dfc8dd0f7d20de4778868904323bc410480b91de202a3edc8ef0fb5207e476881e8fc723b43f147cb91ca1f2a413c8f511251ffe47a88368ffb2404448412f90a204ba3f9c85110751f5642887f28203229c08047d3914e22323a7c8db0e9d1f2e46b874e8c7722ac31d4295904e0a52097c7ff025d04063fe8100806b1f5401a47c78fa600d2013c7cb004d1f163e280268f571f1c01340078f56001a3d4c7a9000d1e9e3d38006998f0c146634ad38cca2b4a68bc2e918f934563318c129a270bdc5944cbf85e632fa53fc21514fd31ae2548c6a9a2319943b24d0f80360332686c4ff08dd342e0c281c69a1318ac312816b0af5341e47f87889a0b1b2c3bd4d038e8613643a548cf8922139a45ec8cf117930de61b87569a03006c06748bb91ea22ea67fc10307cd33f6369869b0952194a67dc13d065933e6386870b007933de36686cf005d33d636b877a99e7080419547cd8f9a00d2678c22b041933be2f7879899db12a432c4ceb849a092c1564ce98716339e2ea878a8f93009c44c87c899cb17642a04ce38d4a1962670c6a90ed9337e3a184b30e91233646688cf114533762ab876299b70d3c3bd877d07ca0f9c11884b9021e00ba66cc55f0ec51e8e3d1800690af237442b423f848208fc1564cd7840e0caa42ac87511de2152663c66f198d3356337876099a71a9c4db4cd18036031a667c1890655333603f891699972a445fd4cc996821db2663c5730ec93316113832a998708241954cc18b861e1a65fc1a5165132f6098810302dd32ee0b180e9028932e620484e908dd32de3358760996b19943b04cb38cde304a658c66f0ec932be394876d15922322656c42b0ca52c76199832b020e2912375c6df16391ba6374802d0dd5216e476885a99570a2c1c1831c995328cc3c48ca786e625321d9c02b00521bb21d8c3b3006e0ec2652c8f71142317c3b74ca3871632862f1878a986330c45194c9f84b6083264ec5b50b6600ba64dc5af0b6200ba64cc5cd0c26325e2608540992b0bc43b14c9382860ed2645c29f053604440394c7d8732023c15f4c7792ee0cec4c74c5389661442560c35f18a52ad614588d586da0ab2370cc87156a1b8412987110f2a17bc6438c8318fa31dc3a386cb0d4a322c52c89a315ee0d9c5c889b51187105446148d391ea23543a7473188aa183a370cc87190600f4300839f026a04fc3ca8ac10e621b844698c8b8cba27ba469cc911916234a370c6e1192319ac5f246e1990e00f409f8517026a2b041d6839f14c626d4641851f190e00f43008795167a32340e28a590e621b84397877b022a16e40168a25041e062c0c68c8f91662ee620a89a28dc31b84469c77b0e960d9414146e194b21a943bb86e10b72044c150818d1166191c20a88ad12d2253c48088d3177132363bc8b2b0ef9322e36d89ee910714b4441874f114e236a644c711074e1e5a643c5ff14c12bb63008aec990b25ac5fa89689907156c57a4c81882a22ca63fc39f007931d61d687988e631cc463a4c7d8e861d24370851098f70eac01e4c79882a236646c874e98ef1ce463ac51109621de2639c39d007931be01e8a6318dd31c601e83ad18df18043cc4c6d8b32101c24b4a598c6227ea43ecbb910fa2fea3e6c8ed0f99236652c88d898d70ffc24b47e9806a02143e988c10fd122ce29688b30c9131a6139872c98cf1ae4632c41518c71dac630cb0d0a5921fe472887e9163239445847ef91ca1fba431c8e510c5317e07e8610906321444184aa386f20b345514c5d8d721daa62dc2ff07c5316627b8c5782aa185262acaa10f0d314e1aa83ae98a33124425484f909e21444548610989f1ae45b04ba397462b5a626c6f50f11312e3958c49919e2332623c753169f2d3c2964c458cbe2c4a60bc5c9182d310e1b98788966b2cd43c34529801200342944c418cbe1d2a3e8c7d1006930fe36d877a987b1bd43a34c3b960618423d8c7b10eb5229645388a498731aa43b54a6f94de1a3261bcacb0ee930d6599889c98671d5435c8a2a98631c9c47fc8ff1202231a617c06f019d30b65a0876e98572d043c34c2994561d52613c611184b1dbc611cac9113d308617880cc982b305460847b3919a1ecc451860e983f0dac3cb4c1d8782184260dc06f060d30662af8b48982f28e43c34a8d951a00d260ac7b10ea5304e2ad8764982313dc3074c0f855a2414416c8e5105930364848aad0a59302e04982e90199302644688a7105d21f644488f511a91ebe3d7887c980f0b640aa875711c718443d8c7b111c5301619a876e980709cc0e6488780fe05542a187b9910e1ee444e86109803)) (q (ReplayFast.packedGroup 6 0x105c2088a3e9dab2de44784ed3828e1842768c17502da186409a8798826f04dc0b84ecf8daa1b4c0174ecd80de0a72765c02b00521bc2764c66908ed3b1e20284d508a13b161b28367005d2a163bd877906ca0d9c5424b4d8ef61de432a811516993b0e1fe84509d83143c3174ebf8dea1d0a75ec10906613aee196822906653ae63938eb7953a1d5275ac32d066209646784eb3834a1952758c6310dee19145fb8eaf915e2322741c78d11fe2fda1eec5ab0ef21df411b8e83005e12cc312862f07ba3ab609b816c9d0704340888e829d570e941954419893a1062754c6d50da60a6c14f8111005d3a9e362876c9d4b0b9415e4ea385ea2ca2750c4cd025a28b274fc2af04920ac221ec43d0a893a762d685a9005d2dbe2838b6e9d3709e401e4e998ac637fa74bcc9b0ef13a562ee87869d2717644e24e918a1a18ba747c47b0f853a3613f874683f305ec10b81f8966b1bf421f8b349ce339c447c4e8b894214b23eac0b10faa223a744c449001d3a1e47887fd0afd2d165a287548fe71fcc47e4e8584d60f2a741c5ab0a7618bc31484d7095e1d7c23185129cff145c4e347d79cfe28b22f2c7d70bc93a0631b8a2e9cff37bc5bc4e7d99ea16c43be4e7b8aae271a73cc6a713f539de5f789fa97172e2c2d88b7c9ceb158c3b1436186c616c41b04e738be217b401e4e7198921c9a1c2c3851cdf1bfc3c44ad58dca2b52736c415176d39ae5fa89ee9cd337bc4694c0b82d61564605436186c633d41b08c9a9ccf1bdc3c44e6589f2398e01388788c77001c31d4e61945a1e9472fc4130a59397616a8e109cb71afc3b54e59867e1dba72bc41d10ae1f1272ac6c11ca709bc3964e51867a1b043b64e4f920a2424726c87f111622942978d750a85392e19e876c9c931adc3b64e4785aa05541e84e4587fe12a42194e438f6e22a26ecc18d1bb1390631b87a69c7f054c30840878082021a71ec57310dd38ee32a86590cc610c271cc0750a8538d60098e349843024c2af8c209c6f13dc3954e359b82116420584449c671ff444e4e3186e61e2a717c4d50a2938b636486529c5713d43074e2989ee37026a8c6110c1e04740ab84f51aa113ce27986ab0e4d389e06985809c4b18446eb880582ae1f1c4024e238926003a710c1bf0579387e3ff88469c3b14644eb4e1b95621dfa70cc6d70efd385e368877e9c2b1b4432c4e139c1632aa6bcc6ff1af136061458d809c230dcc7064e0f8f160e141c3876f0ed6183c6eb833d09461f0a520ca41001d383619d8155079936566ca84829c17048c02380da9c1313ac21f84589c0f04a408f80b09c0b0e5c01e4dcd9b9a23ea68cc67b1a31380e02085429c03197454d4dff85d61d8a6fec5530ad624626fdc519136937e602385429bef1a1c0fc4ae58bc22b926fac4cf0a81375e2e98dd69be701740594df18efa1dec3738a489bdf18d431987a29bdb173c2a14deb93ce1bdc4f24de98f9a1f443d3840f0f81379e0c4820a9bcb15cc6e74de3932e0db44b24de18abe32526efca390f1536ae3a986311b55377620a85309bb70fd4469440f881e14b23f3c2af19d61f9c0434dd9881219626ebcafd0c1d375628f89c69ba71054325482381b6208c0fc4dd18c6227226e7c6630ebd33661818cd89b9b22943084dcb8ab611da6e4c65d0ec1371e0ff869c9b8b004c0e64dc3904228b26e0c01308b535ae1b185a50b4e35aa6dfc7030f1136f637b8a329b77024c17482be9b73228420a887f0a5936de0c386589b6b30444924ae986e60b5c5744db38ef61df42da86d69b631d5455088f49b5f154c3af4dad8c62289a6d5c8d311c136a62e489d69b4f18dc46944f189e2183a6d2c14707d1368e13983ca836f024c15f4179839e07340bc81b69b4309cc4344d9f93ae36762e489e297131b445c48d9b993a1de26ccc2730e55365e4c082eb129d2e26373877b046608a432c869d0d42109c26f8b889b2b219c3e04d938cba361c27b89fc96472c8c2964b45968a237a6c8c8a50c1d363e3bd8a671b1b04542dc4d8b95221e1a6c4c7b71215361e33189a29b0b0c0c3b34d838fba1fe26c0c383055d35fe5fd895e9afb1ab43d24d7b91a62d7a6bcc2690e5535de1c383850f8535d605186109aab0a2c6aa4d738ad632526b8c0d7147d1f963d187e50109358e2b58d629adf1f743e24d6d86c616d42d98d6b8dae2ac43bd4d69938a17144ea4d678836001c42c4d6580be216c3ec4d6386061d8a6b0c7fd11722e5c3464d5f823a011c07a80d89abb10442214d5b8c6a353a1b1c7790efa0d8c36b4d59898e106c429885b90b6110a3f3c7e70fa1355e47a8d5591a6240a597c11d01a6035c0ab8b2f0109354e0ab8d518f5620126a7c4c70886001c4304d4d882e14b26a5c9b1135e17144d64d498b8a278a6a3ca2d0fb6017a6a2cd451a8e274c2ec89c29a8f17242e789c09a8b27b44e885c513bd350e14582ac9a83135c27084749a7f0db469ec33b079534ee1048b1c9a7313d427787c29a6f01c41ae829c9a6b34d449682db121d34d616982d1121934ce4ae86af12b134c616d8013039d34be09b816e9a5b1bac0178d2b885e1962694c25b04be062a693c20919ee1a72692ccf70d35348e270845095d7329c5754d2186e60e0c4a64ca78f1623d46534d1b9a36347e50586af13f1347647a895f17de257268dca0b1202) (q (ReplayFast.packedGroup 6 0x423e177833303120702846c3ab210d422e2ff90898e261e52843c7150f2d4216130871aa1071144840c47308ea12bc21b507f8d4a1a6c455507d934640e44fe4fef803607aa7f3c01b03d13f1612f803c9d631a9c75847198a2e3fba38bc2cb1fcd16ee38b803b0e3116de2db802b0b75356e3188fc49a9f0fdc6a743fb87f6356a77bc2e71ded10661f984189bcf095c6f34f83830e3e0a26ac47309aa11da83dcc67129d3d960288f64a0f30bc471e5077869e1df283ac8df153e2f4a839c2df07360af2838c3831a8541be00481a1191541b62e48610a0d728e47184bb1829a2ec2581cb031edd41a62e4860e9e7f3cfc393506780260b540e75065968e15da203c4070929418e1d282bca0c3024c17182c0a0bf322c7f180091ed5393647b8e4d11f5417632e8a8ea0b70cec76e505980de415e17c829ea0ab17142bf5053834a0bcc14d50518ae619d2827c33b1fe23d0476e504d830e06a2825c3550efd20fe41f8346a093082434e5047866a3bd2822c1bb0579410e3a98bfd1e912f261b68bc8a0830be42b4806f1a0140fe1ca8796a07b00240c28c8aa077003421b5039882a2e62462c3410ed91c1e4628706a06f0e6c5c650358c621a9c5f14ea7867a3a9a819c18d17c540c66ff8cd9013140be61687888c87004c16a815504e613dc30988a11146206c4318c49039e37043218bc2a05b087411183d2a057128c30a50298baa409e1be878aa04b1e943de8016a0470bc404d50218d5e18c45dd8647066a063414d501f830a06a280ec2d70ea9406e35e87c09a0f1bdc6838bf6a033099c3e65017968640562e48b36a0271b2c3bc50118aca30ba807c00901d904a63c581290a8540361a1876ea0170bc43b24f9384d63e4a804c57f0ed6401e23c90058d4a1a6a801ceef083540061b58c4c9fff01d456c4ffd8dfe0e261c487889ff70d043608c369ff301f42f185429beb13446fa4ae596662a7c5724ff783420a82420c01305aa21027fac905120621fc7f9cac90a5a2d5e3b5840916ad3fc619d876c9fdf148c03982a09fdb0d041e54feb898613443934fe98dee310a7f3c37914a93f9613983d29fc70a7c0258c8a8297052c3084fe1858a076415f4fdf8ea6297c3244fdd81d60cc25b1cb630a5d3f6e35786469fb315fc33e87869cc7398c27d4b998d722e62631c6a918c53f5e564876a9d5f13dc20a87271d5e19127eac8d3105629520d6c269035a07327e9c0cf019a012c04f4ec388ea3b0c23b4fd1871e3f3c0828a349f9f0b7c14e4fcd8676252a7e5c66b1f930bbc3b04fc786aa0caa7e2c6a70d153dae7b582c09c3f002c039488d86da0a2c4468e1f06353f0e10486a09f770a7c14d81111f753f0614d8fbf86a20d4c0174fbd853e0a6c32a8657022212dc7ddc237005d23163d688c49f7309047374fb78ed61dbc35f833f0f813ed617d82fd00393ece2bb8fb1803a11c27d7c4b9022a00ba7d6c8270afe16043c584cb024a010c07b824d0f8e1f4451687fb0f4e37bc06c8fab8522234a7d4cfa50b62326c57b8fa786ae1dea7d2c77d0ef20d6457b4fa38dae0d9c3be44eb89e2183c30884eb01fa1f0a300c601073e1e627d0c027117e1b1a7cfc75514be2eda41dc48310761fea7cec05311b53e6e27a8f6e9f330af4160813f01353b1e23b8ec708e53e5e4e382af00fe24827cac29f009e322a7c9c2710f853e461f88540886712dc2194f8f8bb21e1a7c6c4a909293e2e117828697af0b645eb4f89820e03b27c3c5c91bbd3e161b28c9c9f07089c1054f81882a311a7bfc6f90fa13df61af810f0ef93dee2ec8c549ef3043c0b74f77821203ba7bac29d05420bec0d44f7382fe06d27b8c5e306fa1e3a7b7c5cf0c1d15160b6862a899b15142668542831f064c0c78a3e9edb01fc0564f618cd23d827b5cf45057d3da604b82be9ecf19ac3b34f658272026a7b1c5d917dd3d862b6875e9ebf17142a04f5d80fa3d72097c0d506e204ba7aec5db0a853d6e2ef878a9e533ca40e04f5984a20faa794c25f1e51103620686330c913d5e27484709eab17642a14f538dea1a727a8c36b057d3d3e1d287969e9b0df43e14f4b8bb21e2a7a4c5c50a85048608f81210f153d1e174809316153d1612e81c09e87097c0e04f419592211a79fcb5d11953cf61cd87969e770a3c4694f398c2a130c27d4f37881628fa79ac6a5186d3cce4158f31955214b2797c35505413cb6208852c9c6f09cc71b4bb3976606d2795c21b07953ca612b869c9e4f09841db4f25840e0e9c1994f238f162bbc2f24acb9596288a790c5c517f53c7e33487669e3b1c043e64f1b87160abc095878a9e33010c06c4f1780f60aba78acbfd0a893c4e2e4878b0b020dac068832c907f1eac41f4f1187e61202787c0830a850d163d5883f06893c362fa87989e170d3c1954f0986920caa783c2550509339e1c38ce69e0b1bf42f0878e9e070f4407e83ca9e033bfc1e680fb0a5d3bfe07f852e9dfb1bf42e987869df709ac6758728966b178459a4ef98bd21e6277bc1bd072e0b0a77ac8f30ed93bce1c48ceb0f113bc61bc82ac9ddf2b243b58eed9552234c31f852c9dd717cc5304ee980ea051c0634bd782aa0f344248af317ad3b9e2ab8afa9dcb18cc31a879e9dc70c143b14ee18c7a19d276fc1470c553b76139888c9db7033c065813302e13b661ca87989daf) (ReplayFast.packedGroup 6 0x46aa758c9fd13de263449f8eb113f546ae5078a17139e28244fb89eb0d4e191458c8bd2a19746a42e190caa35329644f750cb91560dac86591a90f1624148d3c8b10c8a27ba87fc51903b20dac20490ff0bee13742f38fc3234b1de483a50ff83b20dac20490ff0a3e4684232845d08c6468c24891998c4a41d68cc8a0f142e284c4e78a0913d641d43a95199a33246948d3875311c2237c5548a9f23522c1c4f151a98a5a26fa8d3ca0718c626ea8d2c9b9188e28328d1cfc30b76139a8d0c51f03b20034218919d09523f0c2dd519f8ea627fa8cac29b05420be403950cb90f6220454f8a570f16346a0ecc03b001a0e942fd81d92196198c3288665038a14640c58431065212a42cc50cb8a3200342fd90ff072a102421b8b93086a12bc7e1919b08ca147c8ca8a0111561bd48cc89fd136a26344f189fb219627ba8ccc9ad1396318c4e450ffa332121487f51998b320c943bf41d98a32466432885fb074a00ec0ec8667038a062c194859909be1e520ecc651001a10c433c84a90b320ca419281d8a33b003421884a9095e113c27351998bf6467419291990b3146762fd86730a3206645c985990652076614d81d90315466e28c8437086a12bc22e84e6a33314645c951978bd604d4313519594da18928c9c4a321e1464611187c2a31f12e434d518d805e1234692518b8d3a1b3467b90b39f7e42ca8c4c13f02720cca8c3c13900a2027a8c2c0cf1a2200825a7cb4f0ead460e1bf8381145946060d282f3054545fe25784b50c5d45f61cb83eaa2f71054798517986ca1b8c3bd51778e8e1d0412782250cc20a0a8bac02f150244ca8b9c03700721c6a5b9c50f16e545c633090dea2df0a4c5bc516d833629e28b5c2d704e63ada8b4c1a305453ade75b8bc29ae3034c6b8516785ae368a8b2cb9308e11fce3f9831ca2c71fd406c51618e221e5a8afc1bd058945761d6803ca2b717cc3ca515984ea078a8abc15513d945564528612a2a70e3c196515184a61d1a536c4e5028629b2795cf2b04da073a6f9c14f1be538161cc8e04a29f1d243a082310505203640687c4a29b09cc657514b821a05b28a4c3391a71451e1ae816e95e32bc488d4e0d867638345638846a2231c44888428783d2079c1168286a28b1c4c3ce509185c242428a1cc8b00e600a40d45141845a0a1289fc1a1053d44f61d582bca277069c7dd8658a2730e943ce513784a20a1278ec7031e393c5678a8752a26b32248888796a2631ddc898513380d60a72898c29d00d62bda60ec5cf22621dbc899875711be23a454f88a5183a2c1a899c5cf077a0f1c61d8b06a263173c47b88f111f62bcc54f88a50eae2c1c1e28610a25f15bc8308093036e345c5ad8b00a25b149c0075051968e41445a4512b86ae33ca894c2e11f75449e8938913059a243a893c2d905a62532892c92305b2263a756c62f1d5a18925c8cf990376003a595cb9116564482891c56715e944863bd8f850ef12c8e20a8b2317e1447e0c5829b0452083a88ec19b0cad446e1398e46a233066414d511783421962186c905120622ec3e5830d0d19445647088df15922a7c1c29115222e1bf474a5117870e444e7289112a22b237c54f838511c22b24728878b15de177c889c7cd1f6d4446387803ca21f00f4786c39f1e19443600e846ea217081401e51098f2a1e5c0a185f318e5441e0ce83650541440e0dd86789a57440c1b283671a55440e15091030a6e2b543bf51058bea00f2881c071054144061a6834b005d43fe3bf90fd86b20d5c01750fb8efa1de41ac8ad49a5700bc56a8d2a91db00e447650f994ea1a745238237095a1bca87bc5f30079306e14d8c1b054129be3188bbb0d5e29ba87ac38f057943ce3c48aef0e093cae10f8f2a9de30b2414681af1de143c611183449eef0cc4195813b1eed43be28d851d21db0a7c0cc800ea1d704347664fdb8c623f6a874cec50ef6439e11a82a0a1cb17f401e50e38b861e62870c7971f8a0b1286fc1a51d66195c25b8fbaa1bb28441bc8990a1b70b345d150998c5218b4258851288bf17bc677879504c20ebc84c81350a9e117c31650d98bde33bc3ca83a914ee153c86bc523013143565578f4aa1a708cc08a8368a1a338447a08ff0a19f01ac17a829ca19b183c71f8e62a197016c3b5814d0ba23732864c6d70d39431e0d2829ea18b0e9c195825b0f3933ee0a18cfa84171a8434d825b0415430e12c820aa18316942d390bf9d8a33d27d1cfa30ef13d9e1808f66a17b136c2018494a1770034247820ca173025416250b78016026a85ac10b02d942ce0718330a163080434e4fe78cda3f9a63dc3ad18f542be1a08271079542b60b5862c9e33160c2bf81271e3142ae336874aa1530e7c63950a78a261892852c76b16822cda851c743171b08941414a7f8c3605a4538ccf70e8d20860de8b8c8203310c5a08ff080b72e7c47c88bd14e629c447887fd189223dc45888fb0d5e18c45cc8bbd0c8e1c9c394841102f6085c277823d1a7228b441088370f4629fc24080d700b6389c19f860d020142862f3803ca13f3fc484ecb411c613b2654f87fd0f161e1c2bf824d09961c121fec6690a1e15b478f862506060c0400e8ec908ea0ff45c1509b85163b5676a876aa13304fc1d745c18052170284bc9790d7225ca84ac2cb06da3832849c4d3094e1452848c1bd0579)))) (q (q (ReplayFast.packedGroup 6 0x3b2910d22112ed48ce0d1829aa14317ac850523192ce0de44a5522fa2161a72073c13901ce0b140c4800ea45b310c501522b858a0af41718f9ca45327244f29219160d489e74d8c3ca44b0af400781bf0079488e1c18950a4430e0c4ae521f940234644fd521d8516234a699c95912ba34cc480521b92e60dcc4c5521992ee0dcc4c752179a4225d290ac5a31705484e13c8746a4230db44c5520fa3b21dbc5cf8c76a417482c906c9fd0dee27ea905c789120e312439589fca4130bdc14e52078bce139a902c3a324070e8401e520184b2094c11c51ff84021a826e8cdd11389233e2fd8713119d47f68de820123f71a7435084910e3947e67e1800ea3ef082400751f592ba1aa44af51f394920d5c6f851f183fa003a8f7c59f005d076629281d8a3db0a8414d82e300e547ae3aa88e11592301450051e38226478a8eac03923a947a6170829e83b314640ec51e192da01fc48851cf84c21e520ecd1cf0ca247840ec51e795020a6a8f2c3d70c59478e08a82a0a3c312d471d91df881227fc8eecc4713692bc616c8af0a3b70b8c14f51d992e62b5c4c551d795020a728a8c26122a1475601d83b8a39f14648e74bb583fe1dac5da88f7108e22c4322897312b2262c4f9905b1279473e8e781d8a3a726cc62389f4a3a30a2c46c51cf8a4a2e0a8e6cfbf0541472e212912ca39312a41ff8430a38f470416f84a9053e083c2cc51c59fc60b028e1ca0b0d5228428ddc96d17f624421d7c03b075d46c61ff800ea357012c007406980d2003a04ac095001d117622e8e309f3f014404d497b92ee25cc4bd8f9f12f1466617c829ca32f03ac0074fdf93060b344a84eb193ee282431891aa83b30764526420f809a083a5dac8af15922ed4455876a976b27dc5048bb5141d3976455876c9a7b28e48cd44639a36285a21cc463095e10e2635c5c31bbd2516015802d06d111766c48e5c83ff22ac4a289f683b314640ec800d03fe11743288a63148600f407481430b3231ac246820908621a7432f871c94870974101818a8d330ea401e445d83fe0764006836b08122e4c21a8fc308ba050c01e83a70d3219a482585c32352280c4f7878b120a22c432288ab128b28243538a0e8d33050c01e820316021a6245bd1270ea91a667e18a431fbd11767e1859901d20ca401e8b0107220e9c0c5818d1fbe19bc33483b19d62280a0ffc1d92376118c22e8465081222dc32886670856198c32f919918d646f401e9197028646f401e813b026a04fc1b5854f0d321c7434e81ff031200bc4a283b12362466c482887f15e62a0414d8117058e015c3ad85311375251609f836b07320b0416387792362466c482890b15e61edc3ad8a0d128a25ec4c98a1304e634f234cd1bd18f607140c586990f2946f613082590d3922de0ec91bb08c611940068409086e2e4c8d2802b233200f4130869b116e46f457d8aff0761192632488ad14ae2a7c47c8e77142e2e7c50551bd831a3f7a45bc00901da166401e825304c20dac63d839d0bd21d1c3bc81990ce641448d488b712fa27dc5078a090d4e46f245bd1a9115627f44f78645237a22dc4b3892f12e224443db911aa37b191446c88b705161edc4a68957125a446c48751bb801a10d42188651095246668cc91a5828604ec2cc5199807a2c0412c818a9c370674017420f820a03b20ecc51903b200ec01c800d06d610248d28651041e121424884df09a6137471d843108ca197c3ca83b50a3e386c8cc51b380ae41d64da8b6513fd083e8d2865103b200ec01c800d001210248dd83b9076a083c71d82eb005603b42cc85c306d644fc02b8a030f16241443f85f78a6226d2107c1d9234a00e401d91bb07720ed4328836b081246cc8de85f70bce139434d820f0856386c83a51c1950246fe16f829a841f00342189103041d46f63288039001246d42cc420f831600b410751b3807207648dd91a5001a00241b584090cbe10c401580ed236546ee8d2865103b200e400491b9a36e46d60768105020e0a828d2c1d9007600e40068009086e2e4c21a802b08ca03b48db83b9076a37fc0ec8039172600240068437005603b48db836b081246d42cc85f70bce139434d91a4a36f17ec2cc51b597260dac20491b5236716642e191b32361076628c81d8a35f0bd4766519d953e466e87f878a9fbf46a44f78fdf13fd07660ec800d233619a432e8434a3370764006919b0cbe19443308431005600b4257919d236e46ba8d8ca15188e26fa8d7c1d923364674006865f086212a401586510012166419291aea33b197c2fd870f0a3e46728cdc1d90076003421b8b93086a00ac01684af0cda46d48cd84e50b2646dc0c38331069246c28dbc4e5007600248d78323031607141c791b0a3672b9c8cf519b801a07645c991b5081210dc0158fc323520dac2cc919b064a1bd48db818d23661e2448288b115e619243a989f4a36f00248d751b58bf61c3c8cd51b3942a3f7c4fc51b185061d1a8d7c03b00720a6c15080731d460b8c1db41d98a32076288cc2fb2231468e17d829aa343280c87fc9e30b9e271a865ca111396173c4f341d9a1fe076486586632342179c8d151ad940626344f189c7127e27ec4908bd31b12446a8d1c5c306d627f4501878b121222944f18c111b0d432e0ec800d081210dc5c98435095e3f0c22e91a30bee179c8d490cb2096) (ReplayFast.packedGroup 6 0x4bec1b5832ca6234a3462189e30b9e2612987d30b0db64b5a986c51f21fd453619d914ca61747ec4ff53098116003a983c6a525a14c164fe92ab145547ee32691fb0ea53aa63278ea8a60701ac15151fb9402238456492d11ea71a943b541bf9e524c0c0df91fa90731a9441c890506361e240f68f52a6070624794464d8c9a03b2980cfbf0a4e14948fb8330a5ff166434b833095431d5455092faa5fb1d6c46f8a9f14064bee9068788a4f71a945b04a15a4f6285297ccb6114014bde531832aa5eb17ec53051f3a3e61de2979c35714914bc61c9839100794bbe7e182090316124434e825f0e394bb65a18788a5d7170c62a4469a3de11a2974c0ed0cb14b9e5648ce091bb23744fd44698c5611a431452e585ea45d2971d1bd19ad47be2cd91eea5c3156485652df89221c2c34d52a787224a9a96ec25705854b6e0d08a4ca5b33bfc87845c1805a170296bc0ed25a3149c96852d5a3c647b2969c32d0662096410652d18cb24b3e29292cd8342003a965c75511c22aa4964c52f13694b1e17b8890a58b310c4ba4de39a7a280a690cd211bc54b0e2c68ebaa58326c427b8998a57f2b2495ecc3913f54aee7df929ea573280c68c8f96a56f0b9414e52b5a2020cba625c4f704e6312c4514a6586ae2992076c52501d94ace5fb8946a56301cc44851a7a352469a957c34905ee4aa2956c72925571aa44fd52a98656093c1f252a784f20fa2950c2d112a14846908897298ab31543a95293953e4a4668c878aa4f725841bc8992a47f262c59b89589443288416682d11261487e4c78b3712b90a263a988e115920a2290ac9ef0d5e27ea62ad20d18a9484e9068786a3e31c4490951df8eaa237c54f8a03241a3ac28e9c95d06f2263a8e3c1fd031530ae9068c2aa363280c4fe8d19235946364da8c6313f92b9e68c8ae6a1bb43744af4fe5953e3ac63c48d19931a0de44ad4cc582aa2482459ca05131e3f944a0446584120cca21acfbf198a4732076c51901d907661a491ae81db03b40ec8435096a2e0c5c28fbf065a03ac23244638542030c14d443581da07642318527209610244598437086a00ac68c8669001e3f0c7588335235207fc4f7864514ae23e472e8a009d630cac0c3929e9a3322cc07681d908c63ac25e6cbcd1a313ac6293800f20963f0c20491d313fe1d4c47088af243d34ce07485eb0b3122ce07681d908c6477c32e904b081222cc5008bbb936a27f463189fa9433280c90689fb12b628643c48379131928664818ac91402237667089fc9167149c8fc46518e124632324c69b247a1c72232c65108563efc8e6832b065a47c450c446389522e4c7df865106560cb48e680eb143207f48d840eda542485407644399bda271a1d8c03b11b90a264f78bbb13f503b628c9291254210d4337866908ca10dc5c188b303b203b4204802d17260a241d882f7140610e414d818d0352061c28f86a112ea46a40ff89ef21fe2364324828b12bd10e619a843903fe2804906876d11ee23c44588a9f24f634ca21cc2f7247a1a842938f831692322a1d8c2f71726102456c8ea524ea407c8e392930536170c47283350d363ac44fe8e5d11ee23c44588a9f1cee118a144c02d0056251492481a9030e1a841d840eda5224a8421a866f0cd2119421c88b303b203b42328afa81db2e0c5c98437005a00ac4a28289249206a40c3818500121a8491f80ed0b76179c131803ca543146495092910cc62e143bc52a18a324a4432881d9254238ea952d26314054a86016802b0ca24a84332865d0ca20bdc14f852700e62d2405f83eb050a093c128818b14994a8e2b88afaa54300ac4a292498a4e4a7a459c8b3252214643bc877b096a2e0c52482331c7522ce28c88b2976b26341b6895a916707649488409249210dc21a8b9308ca19a43378afb005a149c950818d0352061c0c286a123523a945da89f7116626f2924d29103b2194432e86630f321e5c2fe85fb1a52492438d52a1805a00ac94f894505ee2bec3cb829f191602fc78383eaa53f0a8414d82fd00e5427684e8ad696832b5c5a08c42a53b11342a745f78ea6238455485f6a53723cc94cc76f0ed631dc354897915ae264294bc98d12ea43fc71852958a7a39fa949c1b720bd4a4628c91dea51f25a41b98980a51b498c3c5528b8d521ca2938c8df153e48c665492310f11347668e927112ed49e64f18787146649e2944c9751466256a943c9250d52248a942d20d25071d4c46f8a9f24c61e22940c52724b10146028800ea42f485c6f1cde312fd49fe3a988df24fb2a7c91c527b946625d293ac14124e949e62e78952a4ef0de44b3527582721662939c6a9185149c65f78978a4df186c1f4526d85ae2aba935c5eb0b3204c43155269a216062a933c37324cb25c42e7896c9a7b34f4931c98d24c30dcc4ba525f85c20a6a92ec9c717f6248292dc9c917f6248a92cc03d249e003a10ec72b043a1c9a92bc917126a36844c15255931a3f9449f52538e121e6a67fc10719fd49469178a4ca49f06fc162524d955214b44da4d299a522932925c75317fa150a924d1c9247a00f2406c80d0329491e4c8836d12bd49069208950a42b48543bc5245a352490e90e895aa37746ec4a5524186da260a91fc5eb01d948f634d825b0d4148ee501923992ea23d44ad52378372062a91ac6b913f903b62cc86270262)) (q (ReplayFast.packedGroup 6 0x45e452448cfa5ea233a6e3c3ab0f2d233e3ca87990e2245722e0c75311c22b2450081dd241d16562f4859f0b0f05a43154437874e34ec00741dd8a32029c0ee87091e9a1e5c0efd2f518e50776053936d26de1c240ee922f0ea6237c59988e115921b343678cf70e721a9421b866d0aea17042c38a010eda0cd40ef800d0332113c46787970f2a17f4580926883bf41349178dc70f2e1e5486185c30bfa150c03a81df02e6045c2ca86a283bf0be40ef80caa09b019c52545878d9e1c243cb879525ea17f42c386a32216430a0efc1df0545170607181591e4a170221bc0a726da4dbc38481dd245e1d4c4708ac90d9a1b3c67b87390d4a19dc526800d086e28043b68335209a00742bc846f1a461e52826c06b0542413435185910f2948be2fc879483bb029c38481dd1e9a48bc5264f4d873e17f43cd4dc79b8e273a711c8e115924cfa6e3c98515ae25b20eec1dd26da35763a98a4191c22b24328d33f14010776053870903ba00ac0148fed0d3608242938e2283bb029c3288f4d03ba03b405387090cee35740178fbf1b8e29020eed36d03b9170697a869883bb4dbc05385c10cee4dc408a81dca6eb023400745c18cda4dbc05385c10e124dc408981150d3a4134150537380c6003a9b8c5c10ca14dbe0538709261717a43ca40a7814e280a520c20126c22902053d30b014e27ba9b4c6d70b4e291c3be536184023f72996c2570312071a938c5a50ef1029e4ff93692616029c339927106be0bcc99691a926224dca996d36d26d14c46179835f24662922938d3692616029c339851f265a4db4906927113fa1d4c46f8a9f26de1df41aa93111ced49c617c92710efa0d543a988df153e4a34988d31124c949c62d28a491d8a068c3a9925f1f8249c2996c51926d2167428f930b014e19c4339932d0ea6237c54f9361241a4dc41aa923105c22e429b8d20d23521d4c46f8a9f0efe1a941d98be3031a497c9189195001203ac75a5361a6e24da2996c2f926e246a49ba8ec5265a3b14284801b0ade11bc9b085251a454dd62ce93738efe1a94819829aa6e316747d1536fa6da48342d28a491d8a068c3bd925f045622dc46f8a9f25f648c41b58fc6a6db43047d15159837245625c8c5250a4e2e429b5c20903154da6053930b26cf27fc9b2c9fd13de313c50053638216043414e53618b361424312516fa2de1e7a9afc6cd266d4d760d48187244d029e0538a02a6b70964196535981da12ea53fc2790e1a29fa5f6cbed0b3107ee0fd832aa21b18640b5910ca6af0024039533385e6068c0f14adf85fe05ac56f40a793fe029c98589ef0a324cca998ca01220327bc4fd875326622382133d10104cd4d5614082f326a72a041f240a98a1a02a27a6c6cf1e994d467f8898ca69f2aac4d1534d83464652917d2df245d077608991e303ba0a729a5c199232948be01e870d245d18860b18621269333e43a3534382d60fb299fc97526772b5c4c65337891a3f0a999c66d25ab1d4c4708aa913462fd44da52279fda123435050b382260a8a7f6d0b3005d3d361a8827d0402068c11c40a7814e27fa5d0c37b1e992ba627d860e814f146405341599f7e099a032c065001d029e999930b0cee029c49f89ef02b21d4c46f8a9f25aa1e2a0acc4530e4228040ac84990a1602a44f1875311c2237c4748af3194a2b2454f88a50ed61e1c3c58dd71741056650084530e422ba44c681590ea6278c47088df11d22bcc5648a9f114a32943b587870f16375c3618ba18d8a093499d41598ea6238446f81591fda2b2454f86a50e761cbc3c5876d14fe2e827f6c50f11be056454f85eb0bce489c3c34ae9a03a2ba447088df12ea2b2454f878b06d630141334d5d891a142c25d47359d8a1dfa234c87309f5099e196832b01c64d12053d333014e3fb498640a7a67e4c2c9998677127e28043a9930d0b8605644c682d7014d056646f8a9f11c22b2428780a908d21bd439a870b0e1a1e2401e836b02c630141f440a98d9a03b49a140a78c16114c28f88e1159223144da900d11d61edc46f8a9f11ce207455489c70bc2178c9a487a5266e200c42e826706f60f443c481590496073405480a716ca357478a5349936a105c8ee48c58d8a2312453c2df0896112470288a724494d1e2e985d5145a40343d244698a1e11a43678e8c88d300bc0b48468a68b080401753438d9a12342cd84baa6832384564900ca67f4c2c4f74fed8b3a404a136c26d1fd94cf6252876aa677009c3d28879145a13ec0908612a673089c8264f4da01a3d32999d33313f54cde2f18a2d0f4a4cd677f876ea6674c2c49f89ef26662d7c9988a0125aa2e043c5926d13194cce4f7875311c24cc4500930d0b3a323296acb8106d6346493183551f8e2b7407580e315ee412c52485a3044e4b52998cac9173d4cbe2648f10a04322bc5649020a65b12dc0764b7382d62dca995c1312653040c0b652e78a1e1554312430d92060c3497353279c0a0afa992c02d22754c8e286802ea64344a44a2925ea6270b5c16c890ca61f28e497d530b94061934985930f0da21964989931f9be208cc36881a11d8a1234105530fa61e27fa98dc1a714921dfa987d30b16fe2d744829313261e4c6a98ec8df153e4c6e93192faa6332abc68e531792f228cc4af5315807217ac6365313a6164b5c56a835901c64c3c36889ff1472) (q (ReplayFast.packedGroup 6 0xbdc32686a9264a41bc8f78f6b277a4ee403a8f9f0096166414e8335150233846578499094e23dc13782690c561fbc44581471ff202ac02e87c2879f208c46789fd1402049c4da89ef23520f3c337903913450f3e4118975119e27f45018a01024e27ec90681670d5219d449f914d275a26320b3ca010d52278c3b588f1153e2f4c6ea4127919e280450189b512ea27f441183cf12b60a2c1c18b03024e198c3328d870a3e24fc4e393c101e6059c59a8921059e2954415882f105a2aa456487d3120a397c7288ff9070a1f0a093cdd5136a27bc41188cf12ea28041e7895b16062e4433789a3082a27f435c828b1406236459a86330c6a413c4c681010fe6427c7f886ff024e23dc3e8887f0f4e010c298504f90460bec52692a31dbf00240cc8c8a972328044fe89ef0d7219d449f93ad209e2632581c97514060f3c4ad83831046278c5c88d930a3e271c581919a972325d450183cf12b60e0c4678a0126ee23c454f851f23350f3e4678823276a147c9e38b911402233c4fe8823276a27bc35c8a0312ea19d449f93ad131a498c19d810104e63fc437a88f911fa224c62487b718d20f3c2748edea78f28049bb88f711e2222c54f89e31406271c8cd8ded1fff0dac7ff53c58ae205ac181909900723f4a9e1c4b90de54f063268ecf25a14efe3cc8795075e42129dec2e51ed64ee404d53bba11a1c4c8ae53b9806e0e649dbc1c11d49461617b906e82cf0bf42b8806b02ce46129dac64d05ca3aa496853b3a35622429d8c41513554ebe2b68afe97230bec96f8b909ce339c43b553ad8ada2bea0dfc1bf15123a9409f9393a37a0ed2963c2e518f62b647529225030a023c82f51d7831a015c14f4f3385ca41448eb48cf8a32233a71cc905059e20b47cb48cf904619744f78669134626d420a88cf167a280c335893f12ea38e428f92c712b60e0c799927d8ae22d22586c52d161a4cfa799c975051624841678f331f2d38e650088cf0a3e26d4411866913462cf4501865d13de10544ba90ff213a14b44c6887b1c7249f296fc57119294b1e57f82e50ae2475e293852523ae417a938c16b0ae203347e9813f07cd2c5e20a829d0536015c0c68b16a3af3e6488fc185001d43465a889369c730bdc3348dff0aee149c2928d17089e38e4248870b25be1ce42734e399c0a4892467c8cf104619748d4911f23ae25d44f789e3140627ec50086af21a243fc71c8d5592b6355491c4e398d5e427c4c682f721a2271c810888912062c1c1b58e39057d43462a98763058e0bdc5a4898d21a224828ebc8230cba19a44f789fb136a268c5008a298d5e10545cf8a291201447e28c911f10461974334897513de27ec4da89a31402263420a833b1799447e411866b0cba19a48eb8519235227bc4fd89b51346280488f84150d5e0bac3d08057057e0af415c92c6a447488c4b551d7904619a432e851923ae381488f51fb92b20a2c4b951d7a3a2208c32e88cf23aa3a6417591a90cd227bc4fd89b51346280435784150f42015c8eb51d1807200ac2cd848517d9233e28c8823119e1974334911fa35225d44fd911f140142a638990a8a36b1b94938511f93de26d44d1895b0d5e444620a91d09e9b14345404d29a2e63d32411c82313fd224e2c5911111251fce145833b1fe20db43f9482383ba47ec411911f0c9a4e4c8b98a4d275a29248da81a11a521c6a9d6c6e7033e19629d5c4df092d4ea64e48a5512454e964f2815512454e560d291e89f1316743ca91730a4e2f7c3cc8f892752421288fc1dd0ce6208c8fd80a70a4e14649d2911f22e629340cc9394a753137c2cc511f8a4e1d4c47085252352447c9d3d24312e9447e9d0800f05c206640dd911ea74b29242d381a306ca46529d1c98f059a25725ebcbd712490ebe01c83aea7430eac3ce539f875a1e729cec6930ef1208e8fd939321821de436b86930b32041c3be423d87960f3411e811b10454e6e0d1925ea7330b8c04d51b58a4e137c5268599034246d29cbc36d13194e568da8d290b32137c38d537d9d9e1a4c2cf80df0b314c169828a00a3f747ec9be5305a60a1d4a436c49110d948be767922ea7271e54053539184c245729c7c71327154e360ff8b60a717124444948f393fa27bc4c689750d7223cc7f85389807a023c7f05387948a08a41b4538592e6262c86d8958a70704d409f80cca7032384564937fa3b21dac3b790970d720cec4c8537d940207749bdc75326f32384564937793fa4b5e62e89eea31f48744af5111891a463a639c27b07c51cbe01584b917d907760ee89fe83bf1c441ce879a83bb077405381df0e5e17ec2fe92d70dba1bac071803d074e3efc196472f83ba077c0538c7325ae1cbc531879a98e74bd405341df83ba197c05381df0bf617f42f48c730db61de43bd8a490b4a08bc8884c73814e077c2f481dd0cbe17f42fd8a010ea62384564926918e600f413c876f0ed60cd435283e907ca47c417a8511005605ba888c51122221d1a0efc1dd0c9a077c36d87790ef629249b8c2330cb1077e05387991402029c934839f03bd49a67118752a45f46f434e920f9f0619620eec1dd13fd170667b92de83bb27bc2e08b810ea6238456481dd24d227ea2e0c5c1241e1d4c4708ac9245e4dbe4f79269973e280289ac3a5226948be0ee89faa41f3e9452486e31f4d17062e0904d991a) (ReplayFast.packedGroup 6 0x2949de93bf229a27f44ba89b513c6271c93190ff134627bc5e084f72336105417e8905039e24225e0c77717da35ac9b893bd17824a3a8a6c6d10ca6453432a53bf814a4df43bb8bed277a4dc46b58bc112ea4a3e690928f23354ef69b88a02a7731b4498f8654a7573ef4526538fa352234a7abc43b1ead35fe4e58925219635fa947c905111643fc8d8d25d12b53ece0d386549e6326244c7938f13012fb63bb80a50e5e413c3bb8f310a621ddc052875f0ec21de43be82370a4a147c99483b30dda299c25b84b317da00e422882fd05f63eca798c777014a16942d38f3115aa2d32798c0a5168e1ddc2d2932926e202945bd8ec52346059c762877b0d4a46a44da91b10ebe156c4f789fd14064834798878919524a3c75789709e63240c5dc8f30a71f1a9c757537d8ae61d7a288c74b1a0614429b8c777014a1d84994936d05ee0b949df5329a09a1dda666cccd13591dde28f87769c232b5c7a08e10a64b3ef40d281eb03ce09d40e35311895a194a89dc6f5241a33f42929175086244ea968c2f719154b367fa8bd0a57330145c8525f834a497a7dec1a11f791dde0528a8f0eed3afe4c6904f24d6280c4608ebf105a256c14592b8a4d7069417d8fbc9d7f0dcc19d884911ee24141e58ff10f1209943528ebea01715c48054101940627ec4fe920d0d520402905c62b2652166284ac5710ebd1dde5008777014a482c4c6933f11ee20b44e389750eee42544ad88391bca2482905c5270a4a4b3453c51d1834229e28a6d1c9215348f47c186a0a12b0b9471e8c8a9f3f244c1b6890e98c331843b94df1905220e23bbca010a3e37c43bb4e398ae236123b3c56d05ee1d9a3bbc9ef12ea26d43bb8e391f3d413e17287609c731ddc71c80a50ada413c4fe898d20161ae47f888fd0f6e15b44ad905b18da24fa827ce390ada1ddc4fe898d138e248435c833b0eda23dc41688391ff32bfc4ad4bc185ca322a41cc28b05962f023bbc77705ee38e40528ac50eee0b944ba8777058e27bc4c6895b138e0db4145883914aa0bf44904839867620ac4168ac911a6296459e8a0310721db27ccc28103d207ac0c281c704be09743a4862307d538e66f88a011c723e6417282fd12ea278c4c693771242256c47e87b721293e664f789e3014a1d9471c8f990ae626d47cfc12713f93e660528e3912ea27f44c693771242055447d88fd114a1edc30a909509ee256c4d18c13191538e65008e39014a1d8459e82e5235225d44f789fb12b61abc84d4ee9882a2f32741c28b11a620ac38b4e398a3e37c45814c8b8a4e14947cc911f191537c60528a8e9a0f01340828072992b157c636c3050ec92e4652e829c960725d45008a0321fe208e84e898c815712e40554777814a1d82055c4b10e95029628c80ab10460294581865d0eee46d46f887990f2a1de429286d115aa4eac8428107236d1dde58180ab1be21934524877726e12cd63ae846e9607029405587990f2a41349b6908509be2c0c2d28b7b1d8a2e4459a925f277d2e460558823014a41349b687950f32421426f8b0316f641440b393bf05ca417a581c7990ef20ecc5814b7b8b4a292476282350ef5029605580a516f616745ef91b50ef21b4456a8107021a31b42cc84d30c552dee0558823014a116e5bf865d0cca193422d8b7b13fa280c68c893f13c626346c9827324152dee36892d08a6337c48da8ec488b7193417285270a4a003c0d0906f227e19640358ad4839f21fc431888b114a14c40e7845a831f15cc64a40a58156208c39780a516f6063c33782fb0a3e25d44da8a0313de278c4ad89a3138e43fc1c1841509ee2c1c482890910fe218c44588a50a62116c92e81cf9bda184c02b80111dd1063e5bd80a501561cbc826867508a625d44da8a0313de256c49f828b0706147c50189e3138e43fc8cd8905121221fc40d888b0f9622946a68ded17f629643198635010235ac3d1898d0f7a09cc1648e3f002e063c0e74b7b81560f3e82689fc814b208c055872f209a0b941e7898d12ea27f44da8a0313de278c1b98b7b0cde147c4d189c721fe466c20a84f7120a242443f886311162294298845b1bda184c02b801100ea02940a380c712412dee4f78a03104602ac82689fd12ea0f3c4c6872f127e147c9b690ff13f648343538e828e5f16745ef87791d8a12b4259926b0e5d2cd69888b1a960746945f6416796f60bdc0b348cf846a0a6a3f9c9c91bda27922cac6a71a0d0f3e1728b7b02cf2c6c25c8fbb046a2922055c5190156208c5008975119e27f40b3864d0cca24fc1e78ef90f2a1bd413087f313f6421435491d109b245344c682f70b2a44ec01747f38e2600f49be92d0879f208c0b38d87119e27f44f184f7140202ac32687950dea4c1c73841679046233c4fe89ef02ce19bc4d189b518ce28020b3c9b50156280446789fd13de1ae441189750ed623dc458887f0a5e015c0b389fb23523f6c0c683cf2136256a1e7c2e523b6417a0b3c9b5140227f44f786b912ea1dac47b887f0a5e015c47e87b7127e059c4ad905b131a09a63cc90a90f29059e1728b7711220a742938525258e25149c7412798ce268a055c8cf1402280c4ba89fd1046049c4fd920d0d52059c1e786651b0e24fc8a6898d1dce4a8c4e38921166a02ac4ad828b070638e451940ab9b0e199449f92a31242004c4da8ee7138e))))) (q (q (q (ReplayFast.packedGroup 6 0x26d435291a305f60cd414f805727812f463a8826d092e293432689e3041206640ce8f3326ba3fb435293c3095a29d437a88e50b3203a47938cc3066a28043b688f1153e2f44501464d841200241aa8fc722320cc407186d7253e47f49ae44978ea209b424b8d570c991dd636e8cac8c9b1d441368497211e14c42938a4d03424f3432686590d4a26d49f082c705fa326494f89e30eea280264cc02b278d1dd619a8fbf27821dd424c88f711f623f444588a50f6e26344908bc102aa017464c83d31f2627f29f0c1a1227e0a6c02b833527814f3632a8657096e4aec9e3c0290ddd4f065e78a00a39706849b544978ea209b49e093c70cba4f349ef91cb001a068453d802b23c60d4c0718fed065a080c1db8039092e46928e5d3df23964f6a9efc029034e29ea9edcfbf005e038c96953d99f7e3f0414e81a727a3341c96951cb8dba472c32953cd8cba0b949d553c7a78214c450089fd140648344f18bd1257e240a9e0d3c10cba1b2496d8654a7831d4413691f3a3e629329dcc2fd276949ae332926aa76b3efc7e0829d034e01ac01751f38342082497786d50da63fb2720c6d123e5060e2e685d10fa21eb44388f110d1e1a2c0c18e409fe712447f95307a13e00f2979cebb04194b461ba826b07a14b3627b8f930e55490e32e8e2ca3ef038c19951b58bfa0ea43cc513ba36a43f20a8c1510c2143961358728a19b1de4979877aa11f423c792ca63213e00f421bc43701d63c9284fc0e908ca2932636c66f18d910de38a8207086e124c351508f89221c4c7f9ca7514993d669ec88a09d7f0afc84782c49d671e2c3c3836b1c271bd469d4d5799124bd48728d569c03124c8fb4d5799121a6634c879894ff073c2f585e70c32059c17b85e90b8629fc01e89c7140627bc500895b13fa1ae491c89051206222c5648bfb0eda248419a816b1a8f0fb412983e694ff073c2f585e70c3217a417b85c3007a280c53f91a908b5186617b8dff1c0a0af430c8f59007929fe13c870d14fe0fb454080a919bd06fe54083ec820325d40e785e90bce170c6a38531131a280c5008373213e1e2c352890b0f6e355c4fe81010a4a19242468e3b034a24fc0df905b12b5355e29881cf0bd2280432e90951d7d35563328eb290df15b44374d47839e17a42e1898d1406351c500859d19263e8c4ad91a91619351e0e785e91406170c84e4c9385ca4b7c645426d84da27fa586c28b1aad2c0e5548ff28ff306942e0cfbd07610fe6368931f25d24ee21d8c1eb03ce09440e3430d82aa054c02f426d839e170c136830d0e9a4f0417b89e3136a271c50083b114060fe45548ac91dde14b43b589ef08124c1a1fcc889120637b491c8fff0f150ec69e08a010bf617f43b0803d27120e744fe87970dea1c544fd91a90d52364c738430d839e170c4f189b5138e25d40b38a010762280c22d85c1278e27f41fc93b513f6484c906830c8b83059c50089b505ee380454d8dff13de19a44d18577162e10548678d17066a2f3430385c113f5116e6aa8974876317ec2fe803d07624e241ce895b13fa1e5c145871525563b521fcc3f905ee4b4489d92cc87f3379496843b187363a945de803c84db073c2e1857d2486278c4da89c712ea263413689fd161a0ec45018b03192638c448289031212242c416888b0ffe22943db8ded0a823e6c71f807507f22b644ad80810ff227bc22d893f1de23b743d383370f891fe631a8ee50f4e1f043fc83371c252c362e185fb0bfa00f411d93d113c62634500933f11ee23ec43f888b114a14bc2a18e3f1782183c308804109de05546a3426d938e26d44f1898d12ea073c2e18721209a28045818ad70bf617f49e68b0d11ee23ec47e8c9112b621fc44588a50f6e24fc1b685410c1e0b2413687311d16130486653d1a6da14c48d45243839e170c4f189c712ea26349e883b11406324c71889051206222c6f6807515b2490a9e8d3db13fa26d44f1898d12ea073c2e185fb0bfa00f49e882e507564f767108a4ca7a3271c4ad828b27aa4f444908a0126da14c45a489fb13de15cc3538c7913454f6e4c68975138e26d44f181cf0b8641349e88a00a7b3222c6f6445b85f6073c1d8845b034a3ef40e381e51f160a6a9ebc3ab2121335617d8cd4a7ab2fec6048838a7a72aa456492b8a7a32b5c47b88fb10fe222c3e588a50a5a14bc7c88293052238fc308879f02aa1f6402f53cf82aa37329e6c03d22c30eac8b053cb834a3f8a5dec25f0f2d12066ad8bbd090132c61808cb0a79315b42878f67003a3b0a9e0cb7f1ad646a2629c74918a61d0a843c39d210d4efe1818f1f8ae63c7a9dec66915354e261ce9160a6fb0c1465a4fc98cde3f229b8c66926f94cce2598514a65f15bc0b08628861b1aa41864fb79ca23eda994d0912711322e28f8c8aa19f0d748674fd186a63f425c4c51917114abe8bc8c9b1919117e2aa845e87bb158c1ee510d8c364432954c3912551039e09d80e6a1f3082487c50e9805a43a2947c391255d10d60168434a5031494940512f85c644ba21bc715086d453613d93329a430c2469050bb893a4cba7d7c2df16e13e7601d90ba9e231274788454d8a9a3e727c6c3ff1f192eae11b8fae84430bfc7f7421b843608845d5860d0e592fb63688654978317443bbc14d0c211cbe5308c7b0f31073e3bb872f0a3e1ddc5f68d6b2652) (ReplayFast.packedGroup 6 0x59c0ae858d1126124424b92f104cd224e292852723f2294c2cc458d892e167c8f78ecf040247f48ff858f2569113e0d392ba82bb05740b39077143226d4227858d03fe280c68c92fb120a268c4f78415234d163650085250a4e003c104858d1e4e0edc35190f90b2e4d6a2c6c5270a4a119469d8cc30b2e1bd419a91f90d4a280c3b68fe511e1113e0b39077143228040ae8ced0b7607fc501920d0a4a149c007844f06d61e24172890319162b248058db71cb9113e29388930b2e163422748938666080c0c48ebf20460af2227c525089e149c906859901c6224c90384e90a0200bc0fe832b066a397447c8c490e4e27f2896cbf7127d33b60b39077143228042928527001e0824676836b240a12448fc86a30d4a1bd4501878912060b945648c8b0eda402c6dbc335223219d2676c527001e059c75282e50376322c33a900a9433059c50c819fa3de166c292858d149a07f40cf8331175638ea5a5d2c323dd28668f9815d143229345a583b70342290a5a5c1670a4e2934292844f0b7648145a580e30b2e0c949038501005e067c8f64b4b8a4e41dc2cc91c909a612145a58029033e4aea5a5c02f0dde19643158187021a0cc250cc525089e149c8f985bb02ba059c83b861f001e22ac071859714320cac0fe8203005e00f4280920694330cd450c48ab8b323aec19991c90406061c01e8659090a1bba30fc525089e149c0b3861f01c6165c5258893240e1404017843103fa067c19582370cb1224e912925905e23d9230fc52702ce16641998a4d0406062401e8ebf057a134c04d80b90c55122632b82350ca505760b39077219a05744ad8a01091222ac501876b11e22a7c289c98d241a2d2a244c15d007200dc38e816720ee427c449852501d2149c8d2912d1c0243e4198415d82ce41dc86680e9270605748f9848906d604d4501920d0f12240c5648a0119da469498a84a70c5512260748527013a051430f8d33262a472424484ad001e36dc199415d82ce41dc9c180e90a26280c906815d06d604d43c489031592280467693e7234933b62cf91ef0ede149c0398335034e0a820aed0cd01d2149c04e814502ba14941998ebb001e47bc01781871a6612b467650b181d234cc98a91c92621144e01c80370e3a125c289815d1d9e42c4017538382ce15c40b08513060a00849f482fd27054fa60b3857102c203a40a28ebb23de49d49f3c627094e4c52182c3051a21144e01c80370e3a125c28986270b3e47bc76790b0a19b03a41d183330a4e149400781891d4941de2ce8bdf219a41dc1ac90fd0966299c31586251a6615c40b653e594221ae44fc4a4f84f20e5c52753e3805600a43794c2b98561daa9f0ca0106560cd4774c9b513de27ec77489a2996f0c0465b427784ee4f1e0de81e8a7874a7c071935ba6b60cc29e0c74b0e8209541414cc5998a18429bbc09700794da601388590835145623a8473095e14529afc2fd167d49de1578d8124ed4d765649359a6ee2802977c983122e0b2c4a847f98cca0bec3fc52db93c2279c4cf8e6d13c94b1e5448b0115b1059e28f8166a5670bbc65a5293920e31244c689fb24bb27f449f918d8d4e2fda798c9911e62262a847c95912ba1a9c4af4f7f9822268a616cc2d2521303e94988f096cf024c5b34b07a6d243320b3c167138d293e1f583e5021a05ba15ccc0f0f11059e15c875104da2c1c0b38d130692293c1ca8c9117a34ce41954a4f85720bdc3a8826d06920a7402b89b513c6280c87f852f149e2aa41b5889f1da60f9a0b3c2b905ee1d441368349053a015c5838167177726d44f789fd14021ae45cecb9d0a5d2dee482888b23612c1e15c875104da4b6c6894a4f8b9e1e2c527852e892f125c5264a5381c63b3a326c3031c79125e36993368573271c4da82b90ea209b46ab8497057241343268b07057241341728a52960f26344f78a0313f6256c50090ff0d5e4292529c9e3140628049e98889120637b47ff8b06857326d45dd864d092e1d441368b7b03fe46a415c89fd149a05dc4f1898d13de27ec4ad893f140246345cf84111daa23e447d828f189222943d38bf717821bec7bf48b3931e4e9445942b99776193424b875104da2f445bd86e905ca0e948318ad914a600240068189030a0ae496383331f82417c2fd84850b1a02dc89c876509b24d62529c75104da2f441d28ad900ea0b948318bbb092e22440e0805704be44e42e18a5297772f443a8826d05f626d45268bbb074a41125ddc9e30ea209b4326849723522dec0ff89ef13fa26344fd895b14022eec5cf8415082223dc47d88fd1daa268c44588a50f6e0a3c1468aa70ae649745e087a7124217343e882cb02aa4b425eac28f0f4d2dee1aa877b0efa0ecc5248b7b04563f7494f4bd18c9a125c5ea89e317a2280c0ff920d0b9e1e1c4818907159231243b589952566283a5eaca4d0ea209b41aa908f17aa280a847c0090b4e29240ce929e97ab125c526875104da0d544f1864d13de00248d4904b0d4a0ecc94f818d030e3f1c1b58bd5211d2f468d48bd0a11f173c847518b8c8e27ba847d20d0f1d19363a8826d0c9a41f65268f33841232648c5870b007a03a4198935f1f7d32663868207231519363268751211e09b25e8c9b519aa280483e89ee8c9b125c3a8826d149a08243268bd125de062c64c8f33038a097412f8b1c9933)) (q (ReplayFast.packedGroup 6 0x4042b6875f0ec6198c3348a630a061c4c312862d0dd2167c076816d018a11ba080c16700e617a40e78d5702ce01cc2f481cf20ee04043ca86f51df20ea476c859114c61c4c26f84d9235207fc905898d1402166c2cf91ef13fa149c95d818d03460564458918a82b3232c47b8bf718722502080c07302ce17a40e78ef907520e9c76c879524fa00f426f84d9033e482a039c51f02ce01cc0ac810105ee21bc53f415982ce01cc0ac8619277e19a49e485e702ba0ff230cc16702b201cc2b68cb11a260d2417b928f228221bc1f6829d267205ac6838330892f093c195415d8ada373a0acc16700e615b457a86190de205641b5849702ba280c34bc9ef241a4a4c97d415d80e61bc40ac815d092f059c58384970dbe1a5c7df86f300524d8444c46978b3612346998f27076e09643514497892e1b7c36a91ef1fda081c34b8d33076d1b7e8de91fd244e0edc8f785271c0234ca0acc6f10c32056436f833506aa3efc4ad8a010e1a39744788a9f0a26280a386ca010a4e1c343528a031a321db44788525153e003c70987888e1b149c99b8a4a82b301cc0ac815d8cc6149c0b3815d149a06849e64159892e0562378c167275e01ca30cc16700e616362b68aa68a8b14247564211930a25345fd891282bb16742c6407382ce0574039810120ba29fa039c16702ba01cc689834905ee0a742a2838f20ba186400f8d0706624ce433582108c3338e4529866b004115161a48a3507ce05ac68343018a0e179c3a4827f07b247bc315426783da098a108c3011f323d9a039c15d02ce3ea4108807304ce1c3412d826127c1099e0b3815d0422099c039823b1f5215141b5825304b2186464c86f10a1a1ce47df8fed042648040c68a01140646a44f789a3136a2a0c45688b514ae2a7c55688f90f16271c4c68aef0bc6403473046f182ba059c7d480730422099c3788545193245443528ecb0e3a170c50189ef134626d420a91a7120a4a4238ec2590e3a3f749ad929f046a47bc312862b0ae24caa38ecfbf064a2eac25685988c33337c3a18fbf1fda3f7401488988a8b1b7c19a85450c311b7e196832b01c603ac99c929e8c333ba450045bb99921e2a2a2c2070d3a47dc67b40a99eca0cca039c267042205740b390a100e61bc42dd873301520edc29386190b36167c7df8bd1257502a639980390a8a1c7c09a8f33015214943158fbf001e4d848f745bb82ce057410882670de2428403985bb0a1a141c39c803d1f7e03a436f83310b3e4ce492445bb8e3a0edc29385bb0c321d1c2cd859f23de226611a92ba8e3b1c7409a862b0c5a166c2cf91ef0ae21d7429392bb033a4ac238ec0e90b760cb475d83330e8e0d4c8f78a6b1a651bc664981668dbf03a42938d33262a380434e46198e3a15c4312407384ce08440ae81671f52413c03983b7007203a430c907d0e3d18668a7850d1f7e0cc4851822b23de4bfc378407382ce057484a826704223ea429385bb0c32151401e85071a061c2c38e8ecb23de01cc21a461999be1d0c7df81590de23b2c11a929e8b770a0c112822f0655151601c909f0e3d113e30c833284cf32440ae421182ce057432e821104ce179c2f5844f007a1514793825304b22c443a186df1fd915162a280e31a0e1bac21a802f0a1a2dac5884545865a0ccc7df824f1621113e0b385bb02b9099e108815d02ce099c2a2803b0a0e0edc29385bb0e3a166c2cf844f23dd1c76315932b02da0434196454582ce057413385bb007a067c2938545259e4f0a30cc5270406292a2a2cfbf06a614342a245bb8cba4252133c65d02ce00e401b875f04ce42c438f859f0c3a1bac3a04267a486149484f91c9170a4692108c16725be22ac0b3815d25664b7c32e90cd042200ec283914f09be482c2cf91ef0dd61d2c1168a7a8423059c86692df2406149c04d928082bb059c0ae81cf0202179c2f5861914fe059c08082f7039e17ac2f385c316fe322c00f906f0ff2099c501920d2142280410885bb04ca0f941b58b7b0f2116ee501920d13fa39dc4838c4925590846501920d0b76070c19a835b04221c74132826306d61e444818ac911b91c76501920d13fa4aac657426784ce1c7444c8253237a0fb40b48ece91330f9c1f2816904aa093c767869c8e3b0ee438e889907c9099e540835b091a1b4c105415d82ce05742f385eb04ce4a3c01e4c8b9c720c0c0b585711fa619940104b4b82160fb2529c30324e128661008ecf0d4116462b88ee30cea1d7a133c16702ba17ac2e185911432099c5018b7b242528660b3815d0b2222ae2f585e70a9a48149404591a4fa059a2c6d13b0ef9099e29285270b2616440078a751e4e11920aec58d02ba099c33a8a8e84cf059c0ae858d1156099c1808d130692068c14e819927a122ae71c85711dc619d22c6c26702ce057456980210b1a166c455838f278a0bdc83793d89157059c5a5858d82ce057456980210b1a0e3c9e29185149916360b3815d15a6099c2dd90770b1a059c2938021278a027465d8a4d1156341c17b913e8c3f2a7c651458d8a4e0bac30f82bd1616149400781892311099e0ae816720ee099c2c68a010b3647bc5a58393072200f41b591fd27161a9437a92ed140516360b3815d0a4e1494007858d07260e4401e84910b3229d419284d90c5605ac1eb88939a0e0a722c6c5270a4a003c1a48cc284cf) (q (ReplayFast.packedGroup 6 0x237c51e82ad05660a3c03f85faa047263428c8721136a46a41aa9023059a286c847903312b1408e4f79035031a35f6797805715650dd67658375145a402c3558d7ca0171ca43938e8b1f253fbe38d803d1fdb0ea43ce4cb1811e32c27f2c6ad04de1ca27eec7cd0f3e02042664fa992ee0db44ae4f9fa422256221bc43712ed3e660aa89149ecf063479fc0571e5d3c3e20a8b64946326c451889e08307146403981829cc30b4449f4dd592e2255c1b68988886f25a47368972830737544ff85190236060c21b89b51cc202947874f3396062d7a787ca01160623848cf4e61823610dc0c18e611e1d3cc61458eee9e1f060c9b24ef9a6ba2382730c71103be4e845b5443782360e9c21b87110f392b2e7308acb131910de0c1843726093ba64fe92bd14013b2e2e88f0e943f0b3450f4183823632ec0c18ecb16fe2632765cecb023632ec0c18ee91ad62632774c53d0a3209b43a988e1023626344ba8b7724893b8e145938e9d97046c6d2c3a70f3132ee38887948307060c6d28cbb13f9369601b803b0e2a1b449284cbb8a3214f46d2826d13c6046c4ba89fb0a7a08ec01b803b0ea629944ad93a107563f1465d4a6591be28f44738c4911c20b341b6828b11aa0abc4698081010618dc31c87a3102228b40da84ef14c932ee29384f0830727f411d85190a7a37ec6d2811b014a09b40c187152742278c10dc75311be2ccc47587b7147a239c62488e1155225d44f7895b1a9a0b341b6828b1072235415789210356020c040821b0a8232ec277843f099e366439589a3127e099400d82f903d132ee65d8a2c830727f428c853d1b4a09b41dd811b0afa060a278c2bd27320b120c1c75311c222ec457823b13f6278c4ba89ef176e1a9c9c7828b0526256c9d084f10dea060a75dc4f3259936961d38da504b63f1a6d2c3a702361e726aed09322c932ee78085f8843717342e882cd0eae238446f88eb155228f43db8f01145a086c41c8cba86330cdc1e58215063132ee3e387df0bf7017c55945f99f261e9419b83ca84371d5c47587b711ce31244708aa912f225cc6a68def0f4a086c35e8be2889f0cdc3d2411b8bfa17ec01e851900e6046a1c0cc671301046e65d839d02360b7c9ee411b889e10dc2fc851904da32ec6b5839d0e2a08ec2e18da5138625b44e78953023635744e5411b85161d4c47088e915e62b243ff88a5194a1dac728860f0c221a9469c869d0702046c0f683209b4b37ec22784370bf214641368cbb1ad6170c4f183bb047628043a980a391c2237c4748af315522ccc4528ca50a5e15042a1860f0c2213040514d5d84f207743a187490d4a13a46d24cbb8a3217e4227843704da35742fd85fd19752b2e565895a9cbb1b449748bec9abb4db422745898a82271a227c51900e627fc2fc89c7089e0e742e1858917021c4413c81dd19be1d0c3a486a509d24d4c1638757140235744f14da58ea6357647088e9159222943b68613066a36922c4c589260934ce4fd875311c22b2461c8a0098a7463c4bc45898b861d4c46f8b330a862384227807518a616245bf91a9274d314e1ce85fd0bf64a022c4c39d069e16243be444f8a3201cc2fc851918a609b42278d5c814704740518804889f41342274c5393fe113c72e8c5303ba4cc42fe85fb0eea4f7c69993da9cef23845648e61a6de27ea629c44f03ba1c442fd8c5304a61e5a72ec3a70b123e926e7c7310a81113e28c8073089d322e48693d51259113e4ff85f9089e271a2e0c1a512b60b343ab88df166646c417c801b0b81113e4fd89fd0b86113c278c75311be2ccc2a1807507560afc17189e3131a301c490444f8bf237ec2e1875311be2ccc47488a511ce3124227823b09e2256c229875311d2229446f8b3311ce31244f1898d236238fc64584ef0df23664395893f04ca069433382f91fdd322e3a988df1666150c040808317f6150451687d10fb6217c02f84431f222d92278c5410a8626344f1895b010638fc4d184f1087e397435687c2889f17e44e389fb13fa27bc28c85f90ea6237c59985c30a8601d42a0843b11c2322c45791a9176e102422793a707560afc6e782e30ce615e400e84729cbb13dc21f8bc318b6184a133c26504cd299637c8d988b274b044dc444f874e113a2c4ca490b122992227c593089d38e696d89b09c2714bc4d84e018756493a13bc2ed003609da6f8cbab21cd37ae333911c9b9f0eac8af4db7a2e604ec3ce4d0f85fe343a0fdc3a703f5355e25d8fbe9a673efc5c24d038942183a504ca090c6227da676c6731f612dae4ba8b6b12b533267288f41215d32ee4ba803d16d642344ad4cb185c60afa13ec27d034607aa657c2d9124132664fd8b9f13dd324e01080c69917268c4f18c1513f9316e0a68f9297a301bc1514b85807a080c97b4b7b85f2437a5b5c98d21b62802588c9fd255630da583c6a71e7d2a560af8c5a94ff3e7c4884a6b82a60f3252bc155123d294e1b68df12235292e7b282c4915727f444ccc69127d0c162b5830490df256c82d893e8e3b1c4c531470d8ad63b8a379c567154d1bc63318a948dbf0e6c17582be8c33450c4484591a6c605c21fec9b124ae26e20e7d3390661067e979833282b305644dc415d83fa0cc20acc6f7136d04066f589ec81db260c4c5898f0c623cc2039c07302ce17a40e78ef907521e5453b8ed920ee) (ReplayFast.packedGroup 6 0xaee8d5841f150200bc13d82ba96072a04639802e959713fc2384a6794ce2b2c3a98a1295971dbc47b888b143e2a9462789db139a3d244f44aa593b2279c7a489ca943f27544f08f49138902de17f80b7143e0a722fdca13137a273c4f589dd0ea617142fd4a1f943e00cc2ae856f0ae601d419a835f233e299e47088df15922ccc3b789cf13d63d244ee4a6585fe0a7a520d3950cce4c9250fc55d0ade15cc03a88d5938e278c4ff875311be2ccc6f68a02857721b40f483e30576071a436c03b006e09d40f48b0107c520fe17f801b1a0211d42398165095e20f65409169005d1a4e0e3803b006e1a4a408c00f013e1e860cc81bb03cd1a4e22886818016027a2fec9f9137e060c3d045fb91c2237c4748aa9166622942968f5f0c1e10247ab45e98ef212cc31745cd89b2139431645c18342162e28d851d001d0c1618280210a6301c417e856b21d6033a293c77b0ef211062d78ec4836b06d440888150f4600d42e684410a8114962958072847b3b3c32c81a70342082c255802e823f047c08e82ae836727fc97580331405060e4df93b113f100ce28c80730065046e1658926806727fc0c180330bd242240c1811b006617a459e89fc8237060c2be80331e4a06cc08d823d210e443a08dd08d023506ce01985e903661e6401e80330b3a4c2c9ce91a486031c549d0423d8cf628044ad898d047a09b61458974847b0b343aa88eb0f6e237c51e88e10ffe25d419d836d199223545df934106360c740bf80470479060e4ff89fb0a4a00cc2f48183014a149c136870f06021e6a136c52704da149401985e916ee02944ba895b13fa0a2c9398dab058e4eac4f745278a4a060c13692f52535060e0c185270066443c4c6452784da14940c185270237046c01e452792b60eec7118a228a4b27ec0c1826d0a4a46d401e92f513f9149601985e90a4a3b644c64525806617a41ba853107f31d541a3c2cd12b50c9649882db12250c66340831a84db28041368183006617a418c8f891dd600f218cc0330b3a4c2c18c8fa50e350c6601985e90f32167498584df236e0c945ef426d806617a43cc859d0276469453393148437068432a41b3806617a498582610f31060e01985e90366060c4ff41b387561e620c1c0330bd206cc3b4818316d60e743cc41b38306280401985e919763e220c1c0330bd2369208dc5fd18e900ce28c8073006503ae8f1929e81cf314488d40df9b06017a019c51f0065036e4c689a31c6e24fa019c51901d609b4019811b2112146408d80eb01b6037c4da80a51e66280206fc11b0306037c8ae879881bf036c075818316d631fc01980db0236494c9b240db830600cc07580db09221c4c01c886d0d46149c5248f832371036e4e3803301b606cc08d8183007a149406f848d0d26162c39a40df81be43042cc40df81be039c36b86a08367046c0c1834681b700cc07583f9006635ac019811b167a03ac6fd80a50afa256c4c6875311c2278c4ba828b11be2ccc76588eb0f6e28f416688d5043606cc06d421b843627f206dc98d12ea256c5da89ef059a2aa478087ff1a9a3cb414582af01021ea41e787fb01b60c62075c033030603ac3898a63260d03ae08d81831fda3fcc01e403393fe03ac019811b16ed00ce4e3811b0bf6029401980eb03064c14500883d0b8227ea3edcd0b044117064f1895b12ea17043ed8e60907b46a43a988e111a620f44ae828b12ed20f656488d3173e47ea3edc28105e62a947de81c68bf703ac1ca811b0f3117464708ac9193117061458757144e238446f86370c722b2451e8b330ede1dac72c8ecb067a1ad41e7453191c22b2461c43cf8f8a1f043d38fdd01023a7a075c9ff0ea603ac0198a4081d703ac08d8375874a1e620eec1a50cb503ae01980eb13fa07746fd8acb06ea258c4a68b0311c21d5c45b8b7b143d0dd601980eb13fa07746fd898d15962804166875716062382075cd330067146408d803316fe2ddc76c826d01d62e048d48c5316bd03ae4e385190306046c0198b7f0e4234a476c826d0ea600f425e88df166623842be89b513c60f3c4ba403393fe00cc075837489e329848ae437582361cbc4fe40eb938e03ac1ba80328903015c8cc437582361c840c189e306ea12f428c89b512ea15f43a988e111be2ccc29883cf917622bc4fd89ef271e2edc7368293052210443d180070f4e217443884430902150437d85d10fa10dd638d8347a73e00f2075c519030600cc1d28721023644e48b983551f8e2b7407180eb09e247b40c48227844e0832019c03313fd0a3e0d282f9053500ce1e789fb0a32046c14780a5138e26d44f1875311c22aa447587b711be2ccc51e88e7189225d44c6895b14ca2ed414582cd1d96350c01986fb04d64b440d88f01271e1cac306893f1d7617044d1428f851e271a156c2710d5a1ca2147d023131a0d5450e85190eb6238447388df166626d44f188eb0f6e312455483090e421da40c1811b12b63fbc76584bd051e0ab4780900b0d561ab441f8f9307950ab61aa836b06ea2b7407981531dfe03ac92a81a523290a3e3ad88df16663b2c47587b7147a239c40e88e115520d54184876902361bd437d8a2d0fa21f6c41e87bf10261e741b58f01051e0ab48b38af1068e088c795916b002d0ab649f81b5034a0a3414d8a5505f22482147c75b11c22aa447587b71e02)))) (q (q (ReplayFast.packedGroup 6 0x1dbc3b5852d044603fc25287ab004e1f7c42c88bf0d8e017c001804520051b1e554852d094a209c20a86c700be011402188d30cfe160a4aac0030086160c2c088ff8992120a471c5cf0b8a2594019895491ab364448446939316247c4ea869312b1226e790891e90db07cc18d444f8672113a41fd3a5131d20f64c5891f279e4762408c18500951f6e8eb80b28c3326244ab891d107225c2025c891009618623dccccb16711ebe4318dc08d77240c484890b159222943db900d0ed6184430a83d1094640b42e485d30baa1f0480c89388d2705542e48c3b2029181e4d88a310a59073e7d283550ef62bdc8f18109039d17ee4a68fcd12c514fe1b5832b242d14d66a191e10565135e68f8a1688c725541bc8986880b24644e18c011309100e3c48905121221fc4528535130626bc48b815520d906f60de903687ab172460842ffa46600ba15dc6bb203509f60d3802e84f71dec3bc83571935088631c88d2838f2fdc47f8ca8811705043014089805e2b5465640638116022403182ff038e2dc20e8c48b0d35071e05f835f08c60d7c17f80b783b60fb2031c0890806022c2b4801b038e09ec01781d100c60aec00780b7083e101423841d185fe2dc20e3c08905fe2dc42018221034600bc0cc82ff003607a4044835f0116018c05f911f10da071c0e840b786be12c4259877e8113022c2b9855d0ade022417f801b04fa015c5208cd1028e0f5426b82811fce02dc14e44d780360bfc13e80571482022c2b9936687ab19b405385fb07aa1d4c47488a509ae13864e78b5513b9135e3088d6913ae171462789ca87ab17ec50689db142627d44e686b90b8a37343b541d1883e00f42238aca816f09f402b8a6503a2022417f8cd1080620f400d8a41011615cc1ea8ab9016e097c66f936684fb022c2b48573136a2d8c4ff41c783a209f40e3443b8cce2dea201c08905fe01ac0b28cd084fb0e6454a40b785fe006c3ed81e88117022417f801b01962dd40458d0f00ae01bc031814702be02dc26b843b0f7214fc20184e102ce029c13e44e189c209f676184730a2a12bc13e802e8807022400d82ff0196018c687815f08761ee420144e18cde138229fce890a9d10ee26b808916b2006c17f8089019601bc02b808b16ea10ec0b380a70a7e09ec01784ff11aa11da29fc08900362dd417f80cb00de059c05381e904420614526443b998e02dc0448d0f028e006c17f80cb00c601bc02b8b7509c214fc5bd843a8a7f0bfc00d82810a0a07a41108475030a111c00744e18cce19b421dc43b0bf613843a988e111be238c5548b330a5e26b44d7853f1ebd13864dd89db139a14bc2e287ae89af022400d82ff019601bc02b86071a82138426b866f11aa11ba303c01b05fe0224687815f0f722dd430386928f7306648ac803c8d27006c17f808926e6032a303c5210c07180c0198606816f02dc044801b05fe032c031806f01160aec201c405001d02de00d82ff0112032c031806f01160aec007835f16ea02dc9a6802e816f107c239846f0cda13fc99984b10efd023625c85b881170bfc03581651a0102260448091011a02dc17f801b01161484007819922b200f4225846f09fe479a045c0890122024c04682ff0036022c05a8165080600f441e841f001e06648ac4403807643b4006841f038e09d68a6802e8117022428b8275081219bc05b82ff23663402044c2750cde02dc17f801b0112023c04587b9107e015c03580b51022100c44d869311ab102483a489b8a06142401e839716051a4e00d80b704ea19bc03a869308dd20461af82bb23da46ac0d181db005e0f8c20f8e05088e3432201c83f016a01ac02b80890f72022c13a866f014e19b433380b700ea0bfc00d840310220e6c2749045001e4ca4581841f088e11ba41fc0890f7209d433780a70cda199c05b807505fe006c6808faf028e05ac21d47b985fe1ee2044c2ff01121ee603790ee811309d433780a70cda199c05b807505fe006c0448fd3028e05ac05a8b71087717ec21d89ad1376410c4d7443b8bf610ec4ed89cd0b8a1ee47a4443b8ea6238446f8ac91666287c552843b18ba273a21dc75311d222944708aa91e2a10ec2968cb90c29100e4ff89c71a8a492a053c033014d022613a866f016e01d417f801b0112057c680806b08061a4e21d89ff1e2a271a201c13f1606015c337866d0cce01d420191ab083e11bc2748509096212cc253927510220d7c3bf4403827e2c0c0a0866f0cce19b403a800d0576100c349846f09d2424c2589275102317ec408875311c2237c5548b330a5e26b47a489ae9023276c4e68f49186a2fc2349c2bb001a01d45c98b8324ea4d2c19a8a668bf727a44f389eb189e2782201c50908de2e0c31342bb83320d7c8ca4275816e0bfc00d827500720244047815f264a410415d800d21050aee05b82ff04ea057c680806b20820244047801b264a00e47618139027e46ac15d83b108e6068c14c8403005e226c28484b1096649d419690a90efe1d842fd938d13fd09d605b807505fe006c5b48d01107e05ac5538275007a112c6a0844709c62044004808b038e07a41ec879b11a909d605b883f05fe006c13a822103d206640de8693011a3a225b4c0b705fe006c037806300d602d45b491ab057611cc2238449007a027c13a93c696d300340cc8fbd16d200f4408844b2101) (q (ReplayFast.packedGroup 6 0x275a30ec2fb05391446649857687b7400c4e341679d262752055c7790ef604543af80ab005e08bc3a5861d0a22159c0b38d8c81571d8401680ab09620f6c64893c090a31b6c32e8b4c899313240fb882510a200d42ef90baa1174264015810f214d293e01b8a4e8eeb197c3ba4ae1857e2b840998f328e6f0e6c15e908b208a1e6c3878fc50382058c0c283eb2382417c39b85a90c55422e587854d03bd42268b08e5ca10f09e41ce83eaa107095c0e0507d801207027f4c27922f939765bb8f0d21ed36260b5856f0c5d34066808916943f250c4978fe912810dc61b78371066e452240bc6d11c2a397450f47bd86e62f646c48e4683970be4981401785920db4139889d102e21145f88bc109de13d42fc87bd145a005c0d881ca9fe7312c5f9408d8efa02343bd4fcd86ce3f321b1c35f06c63fcc67a50778bfa19d246ac8d51c613346845908d18e106be0d787a2981301fc1678bfb181236025acc07f16b1145666885150a9e00e486b4f99801a47427bbcf991301019e0338f76a0db194c212802e96970d9c56a473b86be2bdc39d8b4b053936363bc8d8d0ef53a5e836836506ce2b5474b4b75834e2dd283ac06b152f0b8c14e4a1f943e1dfa11eccb90da23e8c54b8a85022a08f2836c77b0efa1b9c64d506780ce003a826c6e71f6541162f99104a0871e643cb9173208313943015037a5be0b948278527275e417c3278674a06729dc2a750238cba413a80dc27d053540661f383ed04a60a127f9c1132411022633180888f5f1ebc4504fef98462fca030c0b1016601040304e83924a257c4e5807f1b21342e01c8d0a9bbb1c243658a0114061bd4352836b25d932b634e84df0d41314e629803b040e0cac1308c738a42147c256c69d0d4612b424a4c5398e6314c14d4c7398e60b946568209144932b619583311fba04ec845803c98e7344c1a482f718a74ce414e83310a2e341a549c56b05fa01bc065479184e631a43528c728bfb19ac33282fb0bfa1e44220cfa3088239f23c8c9ef0f22326c1b2899d919e314a3c8d1a90ac601cc2b880eb0f2226743bc8b1b0efa1a941d98ec5195a3b44259862b0b8626d420a8645115a2ccc5fd895a933b26d44ad91a9162e0d7c8d48a03131a25d474189208f2326747f7894e8bfb158c2b8866505f63fcc2fe8fe303ae2a4a2fec6650ac63fcc039866b05f62b64160836b03ae468c14f8ec500ae16bc7d191a90bfa48348018791120a21fc4f789b51bba268a2feca1113f2282c35385fc952701cc33582fb238a3a9454481a306d601d464d8fa31526280c801c5d913ad2a4e5018543241a2a4a7f9c66b05f639c42f985f527ae00f2738c5270ae22ddc3ca879927221c4c26c83b31da218ac5d58e709fdf24540758969051621f446985d9105626ac41c89810a4e2c6c699835f1ce316bc7384fed9966007a664c9fd134633244f74fe7934e2fd44f94f7f914a3dfa7eec331065604ec1db4fd99782183c06c883b897e20ea7e6c3b30ef53eb65758a029f4b21fc9644f89937e26c44d7859320d13dde1728fbd034a3d5c7b58b1f0a8e026a7abc2e51ed600dc09f93b69e6f44dc1f54f33a6c605ba72fc52f0a5a397c02e80591e6d3cae10483309d0f3a1c3b54deb92ae23d44b84b838a3a146c007842d1bd52b6e32a8653034e2b6a376cc9b0c4a3e8c3bc84b30dd9185e5c1861708dd3c9611a81a89e2f24ac48d8b5912313c5698b8a109dff1dac50b4eeb933e17244d54ec387260caa744c92b05a62592738c8cf0dd93986400815a9c470bcc69b8a8105fd27064e789d112da272c88a89c08af718ac314850f0af537ee4ba898d12b620e44904225844a0a126ecc96d0516254a6e6c2e3036d36e614587270e5213b411f91831e2e28b26d2c8df153e23844138fd889d7360c27549cd939a18926c8cf4b15223d526c5c9970066261a33fc67f0afd360e3c3824d0f1535a617a835f07cd350627b8e709a673c348438d2f807a17cc844435998fe2a3a13dc27b15aa16c41ac877c9a5325947c78952969b1de432984b51699347e7a589c69a1f0ebc3cb84e50f3114de64e8537220d34360b981169a1700ec1db4d01882a245266fc51900e5221e491888712b9100e50189e3241a100a5eec92113fa278c5ee89a281d70d543be8cdf01d6168c0394cdf86aa1dec3be84b9197200246698cf5005e3ad402690e899a700a40898f7481d70d543bd877d097232e47bb822b193a00bc0758113030e3dd2668cd410a29332e54f87fd1e2533266dc8c1099730d543bd877d152e2b54373810923c606849694cad923e245c4879111122131fe17b8a8706be2bec58d8cad18fe2e2c2b68674995b0d7c54382f720a232a656a864f260531fe63f83e70f32043c6974c7f873e0e747bc83ed04620a1263ad08721161806300803c98e7419c6ec8dc098a70d943bd4c3b93421a9c4d24c3599a626ca610c6b50ed52efe681852c96ff160c24f876a96f717642bf854107ee120a5bacc9b0f012da63f887d30162150c0a385c321312d667aa85d91b151ee62e787b8967317144434b038a1e11ba565c02904024322552cb1b150e0ecc0464a958d5a394a533c05d0a5d29967d6878694830bf461081b7026a1642518c01d08ed287e25a82a123c614e42dc49db8c4a18b44e6c10f02d922fe02b806f0a5e26fa363cac91552) (ReplayFast.packedGroup 6 0x4cc8a342e787360b9c1f245c18b8234aa8a1d1a9144d450602e8ab2a2771d5c4708ac9267a2d3a89bd00d18421f045d0911f9e3a1e22650c37d1941447637f911186f61e22887c5d5024218420a5c5d50295442e59d908d1699441e7678ada9d031a3c34886fb0df23a02882c6390d1943e60b1862a90db0a2c3d387a30fa2460c436445588aa14b281cc9ef1346280481c89b49b27364c4f14a5180ba294272ec53d236136de055904298ff02ac63f4cbb827a36da078ccdf014d03be0068cba81c300cc4eb400f81c2003a072c0e5001d015602a800e809f013c007404d809a003a029c053001d00fe01f800e8017002c077409d80160272004c00901e1337600480ee8133002404c409b8012026a04fc009013d29e649f8921134627f4420898c8a47145c2918a250a42397416082bf1c0206ec88f839b18f62bb47ca90f7004229e466e8a40a1ef112c2ae854e94f329e464391029cbb289428b809320dd066e0cd81e303ca199c00f4b538826311a180c03b006e180c18045ada11a3972036c06d0b5a2d4a876c9dd13d617144e74db59b6a24aa875cf7f11f5043608681031e5536d648a891d21d636d2874c8fb114a18444f150cd91fa1edc852c95b127e263476e89749d530e9469d4d2f93c63d244eb4b3f91fa1edc92a4b3ba11a0eb46974a0f86da3832460c8c1122624c4167894c90df283c4f38979124a26449238e0c860b25c44ab8989123a4f544e1406780ce21bc52186d10da63efc59f903f060a43a493590cd1d9e1a943cb879520620ea41d391cb02e600f42c584dd0b6e1a8c5008329022e015c7d28b3a967f1c543898695007a0ea41954a4391ae0ea41d38d2e91af1e643cb8715208914464de896b122e260c70689b0860b43a4033926b0daa3b3c36986d10d921a9493e806b13fa4b9417e8de51d524d8c3b28b3f060a14440298a01013e235c3b5813f11f21e7462486f501b6278a033cecf0da621bc7df93b914860b945e38ea900ce0a72521d0ed10de1b4c7df90cd0da21a945218a25214943be2ec895306f22612852ca031402256c4c683db2149290e10481a11986290c7ee50ed90de49ac3698fbf1d9e1b2417b8d1326c642e2874c2e521d11ef64fe897513ae24fc490898d13c609cc3de50eb923a172448d486f8da21b24352926b10de43a6754876090df0bdc1728a010ed623f44c687b713fa21bc4ba50b987da42e41f34e839d062762873c82d21bf37ec4e350db8da22802866ccdf014e1b2436a86d321ce433450682c721b6437c4a150db85ae0b6c4c892e51249433628f8cdf00661b448668ecf01e625d45008a03138e467c47088df15922a7c57290daa1cf147c4e386c90da23b3c0798033219a337c4fe89ff14061d5c47088df153e2b2457289751402436e1c28e5b1ca21f0c6bb8ca0a1af3ef4833829ca19b3b3c07186d326012d6e2aa8b5aa197172490950c9857a094472e4a938a7a182c2e28a932195430658d84b90ef542ee2a0852d0c22183c7c881570982216c40050b984a64502051c8df01462a7c6c14c2f99862892549c03313b114760108a9305fa15ac61781330a3a145c04f4d9b80de476a523d063074a1e643cb85f50be63f121abcdb306ae291c6cd50b186ce0a72853c39507cd428e2b58762a14326e44ec8a0f0d8f2aa4363852ea13f01bc76d50998ace1d8a84ac1530c25238e4ab88e312a526761b2875d13393de61f683e5026a3de2847ce672451422e2e18642a0fb02ac4fe503392123e9e4528bdc8dcf43ec64e86e71f4d40c612e81c49fdb19743af4f0d8bde1e52747c51f13ad39d62e48cc8997719948b649cd9976173426c89cc9b1b32ec09a909894a337cc52887ec99774264845816c992b283c4ca892913d631644d44c73944a442c6394c7d93c2279435389e691b7148c7868cef0aae17bc8849031206521468378a24850f14843fc828703762892143cad30cca1fe464a80ab05de32cc00f81e9050e094c71090b9001d1fe63328c950ff20bec7f6473b88fa3a3a1eec0ab07ba39d2136c517136902ae0558b2b1369073e2e18b3c815702ac0e782f704d91b8643f8e6a89e30afc15e907d11b50a0e63e803c84db1cec54341cf8a56214465d86e11b1a09b40e784f1255e0a0c4f784150a5a21ec4418a3d1bf63762278ccbb22c2423c2788798a11f32ec8b0826d0dc214ac0558669208a400e2bb8afe839f02ac3358851039d09b6055866b10a2073c1364d8f8f3229841d4874e8507337c42891a920261b2c3848d8f0d3509b66c68cbb0dc214ac428927d0506343c3a78a490e1246a44f78415110609b44ad4d8d815619a44d14283a2f2323417e927d0dc2337c055866b22c244c41418d8d09621d1c387874f272232c265dc0ab0cd2268c66f89d7197603ac4c692af1406278c5fa887b153e2f644ba4fad8bb2271a749d223137d36a65dc852c99a7292430184dd0d3506c60d8893e997721444f74c9384522912647c039006e1c7a055c0ab19192d36822879894931e5c0a187948e9f00f43018cba8d270e7c1f4460782861e5a055c75f0ec202ac3718c9d149221443658b8717562bdc54782e501d62d1c30386e11699181e5a6855b0c0e478c0c6869312fe0a2c4b24693a35226d4647869313c1181e8d4874f155a181c5018da923521f2c4828fac969b14a4669474ba02a))) (q (ReplayFast.packedGroup 6 0x5b60ad8afe818b232c46887ef16d202c40a385cc8173056c3b182fb0ebe2bfc93e8afb018a02e43f686750e221c3c3999045007a18b409a8b4d039e256a062c45f02b61d8c163858d035e1fb406290450e2a1c442f985f5017227bc93e8aff1f6a176c50083dd0a4e3f340b685e90efa326c30b8e1f1be117a67628bab0bd1117e0ad8763035e1fb4062904504b61e4c2f985f5017200cc22f927d1f6a0cac1998fbf06a6452c00585090c5e185e228861688bf1fb4062904504b6097c3c9815b0ec60cac14b8802835f056c57d40c58fda056c06282690ec63d843cc91e50a064212062c7ed0f3209840d7815b1ec21d8c3cc87ed13de117c5218a63075246a428185cd09c6276c06289fd08de10245cc8a0088bf056c3b182c70b1a3d843f68799017227bc22f910b140249f42ed445fa10a2bfc1d740b98fda056c2f787631056117c01c850316b6173405c88db13b5117e41585ef158a1e6446d8a6318f6117a415c15b0fda2b14415876305f619d2415c5ef0e221c3c399803d0c5a04d467747ed9e1a1fb40ad8ff88fdb1fb40ad876305f61d7c93e8afb087a073e4ba828b0cea271c4c68921107220ac9ea81cf271d1fb60ad8aff12b610f40ad8afb15fe1d7c3b182fb1ec249f43f689ef058e176c4ba828b138e37ec500882b08824e3a401c18b0b151fb621e845e8bb725d45da898d138e176c4fe86b91fe1176e19d88f711fa20b43db89fd079609cc4968bcb121913363cd83af1b1910f63cb8795074e4112158d15b1492371c01e40a9874a291c1ba879719de0bc42fa90450be6096c05441af81d6056c57d8aff1a1e149c05590450f2a1bb436c871a82b7155c4e381af02b60eac82282b1015610f495982ef1ce110f62b1815b056202ac81b42b1835e056c1d583ad007a4114885839b05620dac2b1856d0ae210f45308975140213345648ee8899b211c4c6833b13fa248449f82d51b4510f64ba92b323523f2c0ff8a01131a27bc4da8ff111ee22c49a7415b856206bc1b585570ae210f40ad882b12b613345698dfa899b24fc4ba828b1f2e0b3c490415b92b61ffc21e82b112ea06bc1b585630ada15c414589a3136a248446985db13f6369c31c815b24d624fa0adc07f0066275c145860b00260b3c52a882f0fe21f4c05880af1eba133407d805910da1e8c74b880314020cec0ad45db856225d421e81af0ae2019c69991bd1bf62634822882d167a21244fe926b127e08f482d8a00887b27bc15885630ada15c421e8975134626d44ad84150516220c92691a911122cf42e18e5c887b0ac44ba81af06d6158c2b68571134626d4490895b082a01fc145924d105622246fd82af1cba0b3c2e18a8f127e09a42fe91a903fe2362158c2b1063303ac50042b1835e0ea41d3803d208a1e5438789fd0aae158c4da89c70aae06bc1ca83a9074e00f482287950e1e290c4c680330ae20dac1d286f5056212f44fd86a91872275c490895b11ee23e447e85db059621fc62487b71e02402a158c9fd138e397495f8888835f155c2b888d71cf606bc3cb8b4d0f3245cc2e190450be6096c0548e5d11122b240758a0106560cd446e40a9815243820d7cc61063225d446b85630ada15c40d7888915522b244fd86a913460ac431c8faa835f235c4fd85630ae239ec74c895b0632318435481af15922aa42b189750ada15c414588d30c72268c158c9b51242392c72f41af8ae2248446b89fb105631e43f685630ae239ec74c8c6112ea26d44ad8e5d051601fc5d6843d145227bc935893f00260b3c0578a5505623a7c02c81af1d413a66752904f05ca2b6403a8fe30a86075c0c285c31e861e6a63cc56d134531864ba8e7b11ae15c450089210f2e1e642e1904504be3184752895a98c321f474b91a886330c644fe4811867a392218cc8d713f625d42b8856319220c64145895b209e0b947528ad91022417a18cc5630ae215b473d8975015626d44d18a0111ae31e44c6833b18c219748278dfb176a20ac56487ff11a60c643b94c6193de485420a8c6098f3158c4da856d134602ac500905d235227bc90a8c78902319744084b4d99122d32278c9ef12b63a646ff8553149e13c44fd4a4f8dbe2ddc79e84e5011513c64ad8a9b1bfe154c1758ecd1d32293c65b8a0305d6278c4e390ff20422224481878b06d63a9456c84f10382061403a8d131e9202944eb4ecd9ae6256a38fc4e30e3d36161718ecc8cd735cc6c2866b0a39317e2a98afa80cb0194065411d8b8a238446f88e915922ccc452876f0446209c2a18c5f0c22234c2c0811d00921f041879162a1570a0428790aa8c034e246438600a2bf32248228794a2bb1fec78c4221851a0882094c5e3025145667028dcca29b4854500514995020f9c1f2816904fe00ba8a3d0450f3536b614582d11b5904e61a48fd105be0e3c58582bd00a20cbc12b8189044e2ca2028c05102723372028c0510272002a349c1630d252ec6307861109462ec25bdc8df166623844138b7a824304840ad50278bbe409a809d0b905453e1617282bd151204fc85b4e7d827e026a571c5e115c52c4e3318b129b0b15ac6c24c23984631626d9cdb31f0a3e8a726c5c51c9a3172695c56b0ec9324e0b582e907d5215638490130b62326c6498e7c89f7106c42a84fa806316042bf895501b200c42414b2d85020e6c58782e7165a) (q (ReplayFast.packedGroup 6 0x3c6554887f113e23dc3b58c9480ab03c45a3920d13fa280c02a80f114021d7c37a879706d61e542e18761149202a44f18921151e263407582e505f6343c49f86032236156c7d3884c80ab03c4547898d13fa483450180a913c600cc4fd89d70d5204bc490805502aa271c2e28b390c22256c44f8ac9104e3fc43b8858112ea0cd40688b08825f27f44fd86a9241a280c01989d70152278c07882fd26be1d944e3876b0ae617148754055931a27f44908253127e007409782e5257a256c4fe920d140602a44f1892105aa09cc0aa80f10dea23ec47e88a50f6e316482d83d307a2268c4ba833506d6156c28a8a5b065a11242258b8500a9094e4fe89210d5227f490682fb1966185c4d1412f93fa24fc9068a030066275c37c86fb0152278c07887650ab60fc44d140f1a41a03c437a8a0301521e543cb8a49025e094c301845901d60eba22cc0f11406075e0548cdf18fe0bec9358aa516362a1c38681d684a7094c078828714061bd43cb879515da0e744c6836b0b8602a44fe89e31b2624fc60c892102aa1fb488d425394061bd43cb879515da0e744c68c19140603c437a87970f2a2bb41ce8255025e170c0548cdf04a619bc7e68517011a0cd44fe89e3124242940aa884e84a71bd450187970f2a2bb4129825d0b8602a400f86750a2e0bec0f1818d136a268c4f791a915063e9c45a41d7993a2eac1188f78825f1bd450187970f2a371c1cd8aed025e063c4fe8d730dea1e542e180a919be268c4f184f713f6275c4c689c703ae2fc44f7889f114619944138c490afe19f445541d789ee275c4e38b23136904be37a80f11492371c01e84bd0f2e0e944ba879515da0e6c2e180a919be1c8c7e4845922421a943c781d7225212644fe89a313c6275c4c689c7124205545ee889f114622a44138c491c4e2f0c7c9807d025d1e3e2a68be68e4703c437a87230f1e1f523f6d15510991f563ca8dc715da02a457f85770f5f170433a478f8cc627ba391c0f10dea1e546e38aed149218f477082e515fe159c4ce905f0352407c04d8a8888b302a4801444595c216d41cc8f3288273c844a743f1802613dc61c88f711f6218c45284591b822fcc60883f108261112298c56315f5104e2e58a8c83270bf42b58531213d03c69068a03006603c4332819313fa268c500920d140627ec49f89d701521be437d89e31b26104c3918c388827275c35489b50ed623dc47c88fb18c621fc62488a5082614bc54a8c110c2a172c07d87c281e3064c4fe80f1241a28044d181ff2352280c4eb80a913c640e43b5872391f622945f98e7e8c2f280c4c680a913c6308c3b54193832627f220cc5c510f9064e4fd866303fe28048d4920d0cde1be437d8a0313de24fc01980a913ae278c62e8b9911ee23e447e88b118921edc7ed818d032610644ad861715f6159c2ad8573136a271c72689208c2f24fc4c682c904e631a45d48d3902a60d0c92a44198cc627bc62e88fd0f6e23ec452866f127e2f1c19a8419138e156c57d898d04e621a40c7892088330b9414f8057178e0cd401989d708a617145e78e87136a10642b3885315f61f345e0898c89d7024c0db8f6b0412481487b8a6d09ba1a8a080c95713da040451941838ede4a6419a92088007275c4fe85530ab6157c2ab8617000613ac39181830aa6157c17288508e4713dc2e490691142227c43f8ac9104e1dbc3b58c5d04461afc19a85810afe03e41f98e570a5e001e02b92b680071da42db89a71dd626ac4cc89150006001c450889f10fe1c4656486998a5e052e3b780570bdd001e1528611000e05546cb40039332269c6318002800f18440aa89810c1e13bc27a84e90812052c43f852f00ae016495b829f066a2a040c6876f11e22a7c3fe857f08f212ec3528bef07e6052c45886990906191c4388635000d052e44a88f71872317434c400389d6269c77589ab13322454296887b155221fc54f87fd113e23dc65285810afe183c0a5876f0ed6396c25f872304461f043c787f510ce35dc241800301b113ae27589170b2624d43d78f8889d714b443d8881155221fc54f8865113e23dc6da876f0ed6088c27589491c522842275c14b0b9213aa34cc5c90afe41a46088d0307e612fc20d862f94fa120a30bc55713c517be19a92b68bd31bdc6ad45db87360ba40b58c9307ce08bc1428f071b8d16d61af90b90535163681387cd1e3a3a5229cc5c50b9e362a266c6fd0bba2be221ecc9d06ca32740d3843d0541117e2138658887b32740d385b515aa14e432c43d78b8a35d47a442558f2a1e5c1d38aec839f411434c41af9f7e314a0b6c5571691056e68c920d25564bb2062cf4120b502e635c89ee815349f405480c51a66056c05c87631fda1e543cc908507ae1732062c15b017202a46ff8d3317161d8c163875f0cca198c7f685c30bde41142f98a0113fa0e743cb8255018a051c4e389a3124224fc4ad801300fe1f545fd40c587d20cd44e389a313f6248449f895b0d52004c03f8b6911f61dca054c0b902b61d7c3318fed0152290c46b910b00ce0ebc8de90451b1902a605c815b0ebe198c7f680c50bde02a40b684cd22e62732054c15b01524362062c15b01721d8c163875f0cca198c7f689c7134627ec4fe8921131a24fc139801302da256c74b807f140206bc21e86f5018a4a2a0d7c95b131a25d46fd88291a7d) (ReplayFast.packedGroup 6 0x28444bf876f1cb62d3c7288c3305160cfc6ed9368839b2ccc51e8d811eaa25ba008c56f02d600445e78a8117be2dcc28c860b12b62e1403184530eaa237c54f8a3d055607345018ca31bb23c6a155c16b002215bc0318b850a322f3c54082f5276a099613280572595099615180c92672461c19841cd8eaa237c54f88e7189223845648aa9039a25f44bf896d125e25ac4bc8ffd15ca44ec3d68a2d10f213e499a8be6839b28f454f87ff0afa0bd41458a031b023bcc1c19071146601d457780c90f8e00d403587fb104a2de40178181042637dc0d9c31b064203e4705401192b62e1417a87510b86179c2f5803d17da00440d98361142e36c44be80a786920e4466b401185ea179c2f5803d17da15bc0b58fd30022170c4ad8b8500c61d44501875511c2237c5648a9f11ea1e1c3c586f5039a0cd454083490eda425c68e80a719f907361b5875511ce207460183e312da24bc1328bf905560732601c3910656093c1f14bed8ade05ac28788471d812f9e72a87a497770d7c03182f502d62eea5eacad526352f3e284859b0c4d1e3e35c8e870ed623c454f87fd17de1e3a436c16b10da2dca5e5c6c716bd2eee9578bba970b2e14168895a97771dec5d6c3ed046240625d4c841203129ee0b582f50c5229ec6c485ed0a1200f45408d469733143c85688471ce52e16031893e96d31b4c24590a88e6f077c01e45db8e6e176a5b3c7970f2a46f45764b4d86923b649548aec96830bb45b34a7b8be24cba534c2f314d219840d2835d14f52c8e3fc82fb0a452a160d28a850cb52c7e1468bd486171604185878a8faf2ccc2a18081153e2b943c58d83054e1f5a583c2e500963daa570c76f12f903761d4832d01ba33d2209c41313352afe4138580953b082410080e501ba122c0174a95806e00e430b8fdc87030e044c54a8d951a258a231c07308c52a3683d895895071ae44f04a7d8b523a420e7d15f19121c3c0e74a69834a0a6a52dc00f005d29567f18a4783322892522c1a511b5290e5769040939b12e461e902e9237416446ec1990b15236e1af91be8e6f0b7c39b8b77208a05ac7f448d98ad62bfc28e48d797da235c82686d10ca642a43f684a92392327439a48d79c824c7a468cf390c2122ae17a9342910722b447886470eda063419a91a290fb26e435c89b290db421c822484f8e12442236fc7090d39022e3cb86df0e26022a426c5631fd9211e13c816b26860fac5d59150908300b401485be87f70fd42bf8541093a0fec6ac482f9cb64094601482ba0c23d140db482992ca0b444a444ef89de171c30748039fee28923eac753153a1cb23bbc5cb0eed1ef631a87b985222de23b3c4ef0df22c1a35dc7ab0f8a1fec3d383f31e3102ce07e80ff016517be6218a691081126e006867c831f04e4501849b00e6063c2ad8c1915fe28044c689e31b3e256c49088c125220de40aa86ba831f126c0398139002e35143b3818f124226344f18bbb02aa015c87485ef14011d9e039849b1a8a04e400b8a03131a278c4e38a0112b62eec3dc8c2d00ae248419a82fd053919364c2864d0421118e3c384630f11195e0b3891f12b22fec4e2449b802e280c039849b13fa195c3c3890315924b5c5004657936a1bdc50089d713de1ae43de449b93fa005c4da8a0302722634039860b08a6280449f89d713de177c2ee86b918ba23dc47c88f110fe31243fe8bf718d21bfc3e68a2d10e613e420b849b0ece160a09cd3ad002e280c0398657136a367c09c867b140227f44f780730d72275c3dec76b1d0e23c43fe878f8b021ae43b588f1153e23dc43f87870f16360c37e8125145a20dc3b3849d0822120a3b3cb990a66010c6f741399406005c03986571b3e04e232bc35f06c611667e6808c83073a943ea8ad8827307fc6158a00802f280c33180170806195c22c82f71a2a3ef403987671a8a484c482890311162b243c78f5702723dac85b80752356150c0c189ce8f1f35145009213120a240c4458ac91afe30e492d895c8caf100c33182f71f7a019c32a8653034e10ac2118a810f1e00ba28ac9251322257c41c89ca8807280c2018663002e413c500815b13f9118e87784628807198c8278402889310ac23b440380ce198c32a8653034e0684224842b005e108c68584031f7e003c1964403802e019c3318655034e06845018975080628044c6869d0dea2d02224c0731f1a1922201c97503da379c8618ea5140226344fe833b127e09cc446895a860b198c55f401799be005a044c7bd1405005e331904d01120d9c00b8bc701d6195c14d82f7242e0a8402b84090fda379474b8402802f198c826808901e637940c681a1060a2a3c00b8b1f05ca3d5c7b5855b216d005e74b866301d61fb46f2801d08a61124501801712e911262ad84490a290c160758663209a1fb40d0808906ce03cc6f2845320ce482495b81a1031a280c07589751d2e289400bd2171d0635148478305120a242454f888b114a08446a28611080a0554645890f002e246a3f6cbed0da242a43298f8d0856108c01d8f830cf91f5681e804a8f1f419c90445ef8bde1dba3b8c13b19b91c8e2c58209148a3caa33ec69d0d42137c24a464d8bb2261a30bd205065511665018a0120f227f4326815a87e30bec688407d80fa01e4517416f85ee0d7c1f283ed026a3df40b7425385e234aa097cc59123d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b8c4704009830e00ac26b84e5073e02447618009028913962728ef90ea91396643873689af061c01584d719ba0cc425c44d78a7a02847618496817728940c3853d014202ec27284d702860f9a26bc17719ba0cc426b44e595da4e2485c40bb8a9628940bb85210aba14f4050875102be02ec66e90810662135c57693890ce5135e30284dd09ca1a8c26b460980220bd4512829b033a4b922e6d03b035116f6899802e89af1d5446f8a3d153e238456489750432135c77f44d1a6e64dd406444b98a7a028424bc75511c2237c54f8a3d140625d41458a3311ea0e0c10c8f1b09a2000600087e684331ffc1458a3311ea0e0c6c08ef31e3613443f38035008e20944698cab064208646fb43f58aba153c05ac0b505390e4628f801087172abc91c409f8022147c04f424f85ea16d204fc0110a2e0d7c25c401192b62e140088033013e093c1af8bbb0971093e5c2895b0022027c019806305ea02841dd845307ea1d5c127838b0b7a0e441b5839d073e00f44ba84bd0e421d5c47488a511be2ccc51e84530516350c15789e3138e3b2c04081b10f9a21cc24b802501fa234224bc7cd0fb21d5c47488a5100a017c3088ab30c3d0e461dd80a1006616f419a872111d2229447083e707ca051c0af8279007a1c3c3cd85c312ea125c3088390871700cc17a8349157a0e541c58cff02be002c66e84e1a6e60a72127c75711d22294470882700660eec85084e10b9a25d41a48abd072a0344195822507c6051c308858113a5089612782248b9b1d5c4708ac900660eec87685cd135a2acc3b7876b01fe396c87845cd8eae23845648aa900660eec30f876f0ed6396c96c44e191c22b24184828b0b7a1734876876b1ca20cfc35f860909c2187e4d785c51361173618485bd051623a445288df1666238456484970ed6394419f86bf0b9a18264d684e1804e216427045cd8a861afc0138d5110b213844d845bd91c22b24570876f21da125e47488a511be2ccc4708827155227744e789bd0b7a27aa1fac033013e018c17a845302d615bc436838b0eaa0fd447088df066a2a0456488271666142457090ad0516170c469876f13ba273c4de8581169e035c1fd43f58066406485c8bad07ce210490090450c510e2e1a490a6839b0d2414e409f80de0bd42b48b71235e2a04214858b227e14ec5d5829f03b212ac85483350eaa2384564809f0516073204fcac911a61dbc5044011813e1464008895b170a0bd4050845314060e2c3ab88e9114a237c4708ac915e60eec2e683350692125c3b783f5051625f22e6c75711d2229446f8af30776125c3ab88e115522e421fac75711be28f454f88e115922aa478d8ef307ea270c4f58ae522761dbc3b5933523210fd63ab88df153e28f47798f1b11d222944708dd70f9a214c1fa89cf18521386554852d1dde376c252841a87eb1d5c46f8a9f147a3bcc78d88e9114a375c3e6885311c22aa45138f6f0a5a173c1fa8e8b0fae106a24bca9f135a26c44de861f0b9e0aaa1c5c09f1ad62e1404f80110eaa237c5998a9f06be256c50182f5071627243f989e516a2020c2e789771d462dc40358bd50fae27c21c5cb850022027c5018b810eaa237c54f88e115520bd41c5805716e10e2e5598e1313722f4c4d6426590ea234204fc01112b62e146a2809f04ca280c3908d4501420eec24b838a8973433c046449785ea1d5c6d888df11d22a7c452878b06d6336c6b48ed312e10e2e6a2875711c2237c4748af3104e2a7c452878b1b060e2c24b89dd139e26f44f5858115ca2acc27080f71009125e155839193621b1c4e942ab9b063294712426592b62e1417a856900de07648d7829f16e20cd454084290a7612e4255877521522abc1328acf142d099647a897d242a30da04fc01112b62e14229809f06b646bc17a80a107760aac132822d1651027e0088d4512b62e1403180a10776114c04f82ab04ca0d241428391092d027e5c2856900de076404f92e5140610a429d84b9095648f498c42659a8a0bd405083bb0eaa238446f8aa91592209c54f826506be0aac5b88057117e384c5598f13135d0aae3aa88e9114a237c59988e1104e2aa46a282ab13da277c4df89d112fe16f67138ecb21750aae47488a511be2a7c6d8878b0f0e360c6f5897912de25b41c586fd0dee1eb47cd887116f509965018db10f160dac1f281cd866a0d24570409f970a0bd42b4806f03b246bc14f8b7125ca3e0c50184290a7616f498c401197760aac284802d002215bc0b5895b170a018c17a84531b1216a404f90190eaa0d240e6409f80222eec155850904ca362425584b90ade05ac8bf862d005a027c3a0846d0b9a18246478d230d030034105409f85ea2eec15585091b1216a40b5856f0c5a2e14031865f2596015c06481410d02027c9d9426585ea2fb45dd82ab0a1205ac2b7862d1b1212e42d48b8500c60d241f38393007a13943a0865f04c90aae2b78a81235e00440b5860b12b62e14031845305563b0442092e485570bd43aa88e1159207349da88790556272c4e78c5d138921e650b8a11186627e2155c75511be2a7c4738c4911c22b245548ca3136a2b94155893913ba27644ea913b266a3ff435c87cd10e61f0427c8e5285572ccc7aa807514ba03220e6c8df153e238455489c10556073403a80c900ae14bc7498f4b135d0aae5648a17137e) (ReplayFast.packedGroup 6 0x2142077c36d077614ac00f82cb1c1a280405583dd057203bc0f543dd85960db47068b7485730ae44d1431f80ee0cdc19c8de88573316437088a0835b03ac2bb89fd035a0bec3b141ad92ea0db40d68919133624dc62c81c79c86446a0d6cb39124105d602e805916720554165876b15ae40b425286bb0f8205dc00287f510ce28944c389cb187200c2085c10b02e9065e5008bed24fa2c5c18c8b7507ba268c0548a0312ea0dcc93e80ab0882015466f89d7032e2bfc1728557035a49ac8378f6b20be01d40c68d911e2e17bc49b41ad88822bfc2ab904f015202ac02a8a0306e648b448281ad136626dc4d685950bfa24d20d6caff0aae110445881ad138a39b44e441ada09e2bfc0559076832f02a422080ab00aa280c1dd927d032e1d8c2ab8463120a20b41dd90de832f02a422080ab00aa280c4ba8373077649f416382fb057225744a8890f125a09cc2ca801314a2310c0e3890712161ab43558c490f6e1f243d2872b07a2203c2f7881d09da05240cb81ad14590ae617d80a90882337c0558055140625d41b983bb24fa0a2c519890511620ae418f87170d06277a18fc923122e39b448f42b98152280c16389750156110402a8a33120a241c6248903104e1ffc1b9828b05720bec66f89d7077649f43e5818109e6248c4868da7038e3f9418f44f3888227ec0548a03058e25d4055844100aa28cc482882d179201dc66f89d712060a2c6d387cb0c721e8c4838c49104e1ffc1dd8db9055a0c7e279831e96eb41f45004b1794022fb44c68b17171627ba58bc5311dce2a3c57d835f05ee18f41b080ab20ee18f44cd8dd1162e26b2341c67515890c7e35289751ae20c7c3418582863f02a44ba831f06420cd490b8b75178d28fe45c8b790d161a34148847f08f607c451f4bed94024ebc34bc56d15f602a42b6875f0cde198c50180ab01d6110490b869694cb22244458aa9120a14b4297841114c92f9e072832c97bf240c413890510fe14bc07b858097bb409c6c18a2c97ab06ec9b542ef85de3e525e8cbf513792bf67c293b288d32bf43e68468831700cc512800d041234ec53a84ad0d3a40c424393e31c36062a5e7c185038108a60198bc7053e04444a2938706d23eec3898229080e1a825e1d2d10f992eee510875487ff0ffc3294ba988ce14ea4eac9d513cd2e660838050971f1e7c4044b85a3523b525a6c5cf0b8a297e0708a02930f46844f1803313ae13fe2e289c688432644166895e845b0bd45e841e9a17a1134271869a83cf1d5452f864a80cb006c17684ff005e135421081e703764c2403241e783ce08b40f444ff885213fc23b46ef868240b461b43b195522972118c0a9150e08c41d8801089cb08047ba448985ee02a455e8ed9169a139481f447385ca2e0493e905e820b0a7414d933906622a54683810519ba002c9b943f18dfa28b21d8c0ab05ee0d7c2da8fa3021e0232128c4890ca611dc1288b8f0ddd0946329847708e61b4c71740c181de06941f881eb003e030482b41eb834a199417d81e703d609447c58bc70761100e14380ab0a2e100a317c3a522c244d40a0813d1d7d022e63a80a90736022a301c03b006e180a24ec113216102be05780b10f9a03ec730445d83e607c439d444593fa278c4eb89fb0b8a1aa43d9441d9402278c490893f08ba26320edc3f3093a18bc20e416f81560b9446d816f03b6111238bc07f105a222c38b8f55130d2e062b18afe876b4eec1da4095812a3daa5bdc0691eae42da5b9c42d1d8d2d66104858a911b0cec4464b3b85fa28221dac8ed07692b862b389c31bfa26144cd8a4b17892a965ee88cd919a2f12549c6a713152a2e37980ab20a108c66b18230949302a46db80ab13ba42145244a7b82a6053475d45378a6e162a525c8cd18b108c60b78b1b0462327250bc3a514962c22504c06f227e162a4efc9c5130a24dc2ca89c893ab2a4c4e547b389ee1ecc5e2489b93aa226c4ac49dd8c0600f48e787988f032bdc3c08c9d04fe3de24ecc06f05f2431a420c42f1081274e49289cb13b22ce44af49c19242275c59c895a935f0dac55d427d84fa47024b7c6790cb524e688b858a918742a432c48bf919622845938c5b17851ec63d88c1090f315a429d486d85b20b5c48f891b1279107624e841c90831b7432d4825a522280a3f9c6b70d6a1f023f3c1a11d451f5e02b8fa48557228415544c7904e2b2461c876b0ede16042bf86c10d7e03e41fb84c71b29186630c89c28f1f319c4f7475193fa1e3c4f7473793fa00844e389d707b6263468c893f059209cc6c8929100ea242c06687b7028e0f42351c9c713ae2d644904539931214e44c24673982227f230fc3491d85126e7e184ab093518262b78fb089730b0425c82bc8c0b0b0473e82bc8abb1c248468b3b228d152e5448ea525be39f228fc7970666139609e904089af2a2475284b9875a026a24bc9591186253a05dc3551d7a023204fc6a309ba12b2008c03315490026008851f05ea00440048391013e0d2405d43f5a42a30a21c8c16b0aba2e64760409f8022002404f8a8101772eec0b5855d0a2e018c17a8ba914f5027e5c2895b002200240b58509151612e2004cb85013e47ac304802b0722027c00885170a7a256c5c2806305ea0284512829b053a06840c380bb0012057c1fa8cdd08960cc401e8497073a1e743aa89750e2a)) (q (ReplayFast.packedGroup 6 0x1d402b81470191016e64c88fb114a23dc4458211030610143bb805b110d003e04e84970006122404589870066275c4f1852b0cf614a400783ef02160394297852d00ae102414e8f7505423ed40168201046a1a7c84990bd166a3572072c4970116000c01989e310f621fc59988f7030631744fe400f8a56000c01985290cf602743b484890116261c2db89d713c63794331806719fa042c7d9869b005e0ffc203804f001e00e4686409d8006122404589870066275c4f1852b08ce19ec29487150e2600f41d4809d1bca198c033810b0ca60cb420080e4813b000c23387150e2600f41d4852b006614a433d84890116261c4eb89e307de042c67d832b013a1392085c309066a3efc3b7849911ee23c447d887f11161ff4452852f0a5a08442bf8581080a38fc70183f31fb102760858d07028a02748d543ef8a56000c01985290cf6125c2b989fd05fa31b4448805726e60fbc0018309130e00cc4eb89e30a5e21ec554887f16661ff444f88f7194a15fc2c089c70ed61dbc72d8df91fb243c2233c4970ed2000c244808b130e00cc4eb852b0b6e45cc23785731bca0bf43748c99242a1d942c888f71d0e3f4c43f847908ce11ac25d8fbf172111be37a8497000612244c3808b0066278c28f852f00ae11bc17d861d053e0cd40d28c27131a05540a693a513a6016c48f446f800600cc29584890a3e14bc02b852d0812125c3b485b7003a11ba2a4c60f080a13a45f5854089b338fc805446fa2e6410c4ee8a7709b2137c238846f0cc61d743748d570539147e24b89870116278c43d8aa910fe2ccc44f88f7042227f43088c392749125e0018c91092e4dc43348c83003a2a3c3178d8f1912152467d81431f7e0d443cb851f0a164f04384820d096e003469184708c5f125c6418669151e4dc404585898b1225d2303cd0f0c0e1d3a2c4d0e711ee4cea2a4cc891b1e19a43a790410a0a453a24bc52b092e15247f6865d20c915260018497130e00cc4eb89ef13462fd4514887b13f61ff4384857f08f240144f78c65134512e68678d24892f000c648808b13c60c0c60c8975092e31d438488c10f2e0dac25c8920892f000c1818975011615248d492152136125a2a4c003060625d460c8c910116278c82e88c112422ed425cce0d13190e064868a0f12610c0e6448c8718dd060e44d89c481e32454633891e816b0c0c1f583e7045e3c1a045c2e5000602d41d580f1011614ac57f85771f921d84331905f179e12e458340b581e2022c2958aff0aee3f243b086630305022e57f8573134603c44c389e3011602d41e0838113dd0f066128c10816b022c0788987000600cc4eb89e3016a27f460888a1113e222c2638588816b0cd4178872109da25d419d838113160e6c58780b507cd022e0788987000600cc4eb863d17ea21ec43f87fd11ee160462e89fd09da25d43b7833b061e2de48d4898d01162cf21c0c2f11b9227f2078c0f115fd052e1c0899081e3000c0788105a2c2321c63840f1820a000c66892152352156c6f089e30ed201540a580f11fce14bc64c805711ee23e4172829f116231240c68bc50c8e26820a5c55b15362ddc33a8aed0a923bda092cb411449041600182e50a45000e0018721020a280c4f181250a4a275c17285c902961e2c6c1902727a6227c3088dd707821f443b787dd039b23dc47888fb10fe1ff4452852f0b02300471f804300bd052e4818909114a1c5a092c52b09e6000c39089e314061724092814b153e1ff43c5878719ce15fc2c0831516f21a14764414b82960412092c9e31406172408282a5024a052e43d88f10d31049654f87fd0f161e1c6c1857f0b020494265838c80070414001898713c6280c3b4852b039a063c0a5862f13f9052e2958105120a240c7d28ac9029518be8cd836b15b2268c4e380751eb230420e6c10505ca32d4001898713c6271c6648cc71242393c4f189c70a5601cc4eb8987020a280c8cd836b15b201d46f68a6513dd000e08289e3140614ac172807313ae17240018cb325663322001c07300062bfa082c52b09e6278c50181cd12062b243b585c9104e15fc24f876f0446160407c8909114a041431e862f0ea20fcc01388590ce6106a3a8cc0d039918be0e6890510fe240c082852d0cba2b245ab41cd93c6280c2e4862f0a5e015c501929124720bdc0e64683808603dc06c462f9406172443d887f0ffa23dc3b5876f0a7f088c2c080f90afe127c3c587871b06049426587c2820b041429289d713c6280c2e4862f120a240c484887f1592209c452876b19321dbc2bf8581093e19ec07c82231b5214fa317c9e3140617243c386f50c5e21ec43f87fd11ee15fc3b59007193118be73589a28a7f26846088fa0820b278c501852b00e6275c2e4880f1046203c4f18a030a5601cc4eb85c912ea303c40787c919aa14ac039876f066a14fc17e81048a7f14ac03989d713c6280c3b783350f923264407868319aa18bc39085c90ea21e2c759836b0a7e0cb41008d071ee9203e4f18cd50c5e19a454747c993c633543178669151e1a0c4f18cd50c5e1c84501852b00e6275c2e48de525221d4648289031212222c45282110e2f18440aa86c68dc310744ba468393c633542ad8af50c5f280c295807313ae172400b87508bfb303c64c45ef9e523a92279c07313ad13b6317837487bb0cfc6bb42b985ee) (q (ReplayFast.packedGroup 6 0xc054852b00e649f402d8a0302be05840b3890507b6360a093c099037e000c0548aff0a5601cc93e8c9100b6280c0d8814b02be1a9409341bf800602a457f875f0a5601cc93e805b14061bd439981b108c6057c0b08904836306c401c85f10c5a04cc290929c836300f42f689da8133000c295807313ae49f40548a03006e026437a8cf9193223c454f87871f1e170c4e38557158a3b9c39989da813300dc01d852b000601cc93e8c9100b602a4501809905ee2bec773827903221d1c352815f08e64c9c04d8f248323188c28681be8133000c93e805b0152280c0c8855715fe289401b803b001a0264226854f18e6170c2fe4191806e00ec001927d192214ac0c782e5258e026c025418f80b6000c93e852b00e602a40c5ca030316057a0b3c0030152016c295807313ae49f4501816111ee24143b784630446059c36189a3082a14b443d8881166621943268457201a409c26787c28317000c054852b00e6275c93e8a0302c224140c1416782ce48fa0c1c9c702eb34647a5416180b614ac00180a9140621fc445852f0a5a195c680863f082a1b1402c805d0f96253c1468ed682bf1dac47b887f111614b45dc86568297268c4f78a2913f5049e34e8b8d0e8d023e0b0808f019903c601e85070bda4b82072c415120103661ed9290813b000c0548a03112a23dc482853f0ed5022e2ec8a9f0ffa2b945ee85810fee036202dc0030ada02a429587691ec22a9c0c7400f83860714818825f1a75000e24b89fd001e000c02d808b16461e3c09389a08117003c001809d18ea016c4f18497011614ac3b4815f029619d49af88c101e22a340aa8a0f12ea314c19a80e482bf31d403380b5144a00340d08e3b0056251438c82fd053502d6512820923961a7412f81c4813b27ec24b805500b6278c3548d411345016e007855b15f62634007855b15f62a9c4f1808b013a1dbc47e87b700b63794460892102aa495202dc9e3013a003c2ad8afb00b62a9c04589ef0ede23e462480b50c1a03940a2c95b059224fa072cb3f0edd02d635c8898813b016c4f180030066275c2e585c7066a0d0c1a0809d18ba23dc47c88fd10fe31243db86b90a5e353402b87c11f260a743e6872d0e520b1c306824d07a10276007855b066a125c3b4809d016a14bc296805708120a7417e8fb5123e198c12840b5813a0d041a18003001e156c57d8aa708a6278c01989d700b6172c2e3808b1102221443f881d0f6e23dc72d87c10f9a02d41e389ef1bca243c48681b1105d02d605a82fd01c902d648788c125a1027619d897506820d0c19a8003001e156c57d805b154e278c01989d70b96125c04580a102aa230404e8885155221fc3db889f11ee18543b58d390e4a4b441e891f506d630ba04ec00f0ab62a9c0018afb01160284460801d13c605541a083430676114c01989d700b6172c2e3852f0a5a0164204809d112e209c3db889f0c2a13a469c8dcb25a2198c4ac409d816a23e447d88bd114a185427a87ab013a457205ace5b18721eac3e086bb0ff6219c002c00509063c6202dc05b000612244c689e3016a000c24b808b0066275c60088a1113e22a443f8ac9104e1edc297852d02ea256a05ac92100b6278c00784970116000c3b4855f016a05140af8c5d0d7223e46248cc918da44b437a818b00a9057e4f78145801e4d7c17e855f00b6000c24489e301161fe46f293b90a4200840158edb26e6068414d83350782361a085c4791f8502d602d80030912263202dc97513c6003c24b80030066275c05a80a119b2016c608860f09de13d4085876b1d0e23dc47c88f1116221fc45e87fd0a5e14b42c08e2707e6035c06a805f013a1f643ef8ee50f3e1eac0c886468217278c30784f518220bf4001800f19b200cc4eb86b90d8203944c08ad7039a38fc6b740e59c7a27ba05ac9e3001e125c001852b016a31d457d80550ab6268c3d982b9242902d64ba89e3092e000c01989d700b6304430784ef09ea4cfc47b88f911e221fc45e87fd0a5a15fc2c08e2707e6035c06a809d0d72039402a867b090602d443840e591e21ff42c080d70afe23dc43f852d07e6389c0728ed70f8218d44338d610905039647887fd0afe23dc43f852d07e60cf405a887109062e5c53740b58fc207344c6409d87e6106c6b3885310b2219c3e6802709061bec0f786c12209016e450889f10fe2b24413852d0ed64a649bf857f08121a9423c88c2801f027402d808b001e162204ec0b500b6278c001803313ae125c4c3800f05fa15cc71e937f138e23dc47d887f1116229404e40b580b6278c24b8987001e27f44ba89a3131a0cec1e0405b93c6125c4c38afb00b615cc66489c700062bec02d8573151e00cc24b8665016a015422289a2816b09a40338cd320821e4c0af80b480b7000c57d8a8f13c600cc4eb849713fa14ac2bb8663138e248472689ee801f125c4fe8003091226340078003130e022c01989e30a56271c4d189c118220f0417e88a1066a1f5c14e400f892e000c2448309130e022c01989d713c6003c02d8de50cc6147c297852d00ae1024072810b1112222c56488a1194a1dbc3b589fd080a340c87886a9110d042e10889d30a92227c2638f5f138d039600e8fb5218d016e24b80550116261c001803313ae278c64c88f711f621fc44588a513fa016c2b982fd138e02767a4852f0c22) (ReplayFast.packedGroup 6 0x278c6b9892102aa18344e38611114222744458a9f1eaa3ffc8cd461d970217fa30bc19917a9183628b85ff81d617ea21cc43913c517f666489e28bf7001c50044dfa5c61a8434e8fdd09be185a2f7c6fb21c917b6160903d1ed5164669d8b1d0d9211ac34d839d06591626307854109822ec2159c611268e092e815876a810f021c3ec80c100be03fc53540c1808a0302043c7e30f9a021c12582b285ff3b1483a82fe8ae30b8c762907520350006577828b000208622b6cdcd18f6024c2ff90f68abf0b8c1d290751612014415f45579dae311a2a5c06f233115260aa8af11b420dc430a41e98e1207a43cb41b39ee606ca29fc34905420a7417981a88a4b1ad4614451f8d6e0cf461b44f586be3412279c2df0579139651282091959133e1458daa898f330c232813d092f041c66e44738402326a03dc14900f602b2237d13706823922235cfbf08cf10bc49c446385c628220d5c75511d61edc46f8a3d11c21ffc1b681aa84cf0b8c56e8d071e5d06ae145833b156a34fc18d81ab04cd118630b845797320cca226d3450cf911161b58e66880b143c32f8740873b081c1008a9d007a121c7ce8a5a83bf141c286803d1502077c1ce827924dd0ffe14082f307c90f8e6839152846b0d845438b1b046a2e1a099c2df1c0a0f8c7998133006e2f3c16143ef91ba0a6a1e8c16b0aca29f454091ae878f0e1488943c180ae19642048b6480cb15a43368064873f0a049a1438d81fe0d12192c4110c822c7c5bc430b91be2ccc4738c491bea3fac64b8eb8860b1d5c46f8ae522761f0a164c6a10d3a23b426f8fc4857323a4452809d1bae0e32155caf3013a0aaa143c8d3052628fa13ac6fb145909a6470882715921dac33f811c84a3343c5244247803a198c2b3851716e5084645088f7120a3294307876b0ede383c8c941ef9592209c80441e987520e9c01e870f0d96298426e869f06461dea0e6c7f70d0502ee646803319720d543bd808d226202ec8f182f9267107169898324838712947d041bf912a23dc5bf41b191d61edc46f8a3d06ee047c1e641af8a0e14349aa8a81156e04d40b48b0104e9064667b8cf90e823a34230802f090e139a0c7cdcd1359062e16d8dc482db275c9868e3082cf278c6f28b3b00e6268c4da89d70006172450080eb015625d44fe84f711a905860558a0082bf052c05489e3136a30644c38cc9198e41420adc71515d9052e4c689fd0152278c01989d7029626d40018a01047a01540ad892126fa379449f89a31fe630644e3415b800602a4500823d00aa278c4fe815b060a0a1c4d1893f189631620adc0a913c605540018a01047a27f44c390430c220dac45487b724d6446c49f414b931a27f405489e3167624840a586e717121bc402a89a318b22284451882d189238dc49f82872566437a0a5ca010152278c0aa8003136a052c3088517130d052e4fe8003136a228444f88a31036218c5648c49257a02a44f18067162635544d1893f09ee1e42093c003136a0bf485140d9873a0e7c01e870f221102d632f842d0ac2143c5c18a3080cb019413b803c813b23a445288df153e443a04cc2df0a1a141c702914880b7054c6134007936a000e00180a9140614ac02d82f725463b9c03989d7000e23dc478888b153e271c2ec8f551e96397403a8f50800f016c0018ee70ede271c19a852b0006016c03989d701524a8c50185d9013a21fc445852f000e397202dc0b5013223dc43f89ef00b636a204cc099000603640b680b50ede32649bf833518a6446451240d9816a026402d812705ca03644e589c513361ae420a876b11ee22c443f8dd323ae14ca06cc12705ca14ac0a5836b057e01d427980030152280c7aa80d91111052e09380030152280c29289d71e9603644814127816a063a060c041055d02d6093805b0a56026406080030152280c03980b50ae20bf40b6873712b5049e02d852b0132030400180a9140601cc4eb898d024e176484e897501b2240c7a592131d660dac03385ee824f000c093816d138d049e06c852b05ca016c04c80c120be063440c8a7881b32aa438840b5931a000c0548a03013214ac03989d701b227f400180a90a56016c04c80c11406056c05a897515ae0cec86640b580ce02d206cc9c70bb239745489290813314ac00180a9140601cc04c8fed20ba19742ab904f1fea036204cc52b000601cc4eb927d1922016c0548a030132049c54782f715f63b9c0a5815f0d4a48540b0889511ee24143b7833503160a740b381a91a2625d47d6830a831700b413f914903220dac626874682cf341c19a80a914063cac9ab897502d2044c18583ed0b861cfc315414ba4fa32440b38472824f0264001927d192214ac0938557029611cc1728167979e2a242a5804a8297000c05485570a5601cc93e805b0315049e04c805b0006324493e8aff024e13a42868507007a04640a58167116206c40df81af23524d3c4f741bf800602a4295807315fe049c28680990a0e00f408c875f09d2052c0b381b1105a17c439c8763058e016c4ba921712b60a2c5c2828b055e01d429081e90a9d06c6001927d19221da490a81af12ea06c44818ac90ede476479885fa8363000c054921714062bbc9188975192206c41218247127e2634446895a8363485433d87210e09059e001927d19221da447b876f19320cd462986508297)))) (q (q (ReplayFast.packedGroup 6 0xc4c1833b15ae23f43db80c51966304c33483fc818b0294001806712ea260c56b88fb114a0b5448b8155130e184205fc0bf0ace2bfc05f80c90de6007428b84ed1b66019c5009123018a23dc9bf40c580ce439a05fcdb3018a0324033841d07b6119405f82e520460c641788185045111961ed80a504a3261c16a898d127e268c4fe825112410f6e50082d5014a261c033926b19220f6a20ec0a5018a261c03380c914061074648898d20664a32062c0c90aa62b0c57f82fb015203144c6441d814a261c501806712ea032420e43dba6fe23ec452810d13f9032617e90a3019217ec055815e84a7054c62d40c985aa019c4ba8a0301922cec03989d70b920f6c03382d5140603246f28b3b00e602ac4fe89d70b924a347bf89088193280c16a80c919be331c4eb85c908ca02ac386825288cb0bf45008763000615ac4da42eb85aa280c66f89d70b92331c03389751ae60bac05583db88ca2802175c2d514061724129ccc91369032650182fd014a019c60c80c919be351412982eb07b614a436b8f291eae4e4c752425380ce25d4500825308cb000c84e89828193306403389751406029417e80c91402000c4c38aeb12062b248288f1f0a3a117656b89828193019c90b8c191406029417e82d501560bac4fe919b00e6241448489d71a8a21fc45289b5138e30446c8852f0c22268c03a8057028e15cc06443db80d642c21eaccdf18760f544eb43818d1a117434540c594020b54460895b014a019c4ba886f0702031456b43579402000c052806712ea4904288432f9402000c16a806712ea280c6d789831c22245a18cc89116f63daa178ca8909ae2bf2175c8d916762a2a16ac0a513c5094e129856b014a019c0c9806f1b36008495b90d3175109463908643029627ba0cbc2e515861d8c2a385ec824f09cc0338975223621a41b58373066a3a945018bc7177a2f3a06dc0a9004202944c689e313fa268c27b80db1482049c49088a118ad049e40d87ef01b6268c49f80a513c62634054802114820b944908a7905aa055400987da81b7268c05280a913fa24fc4f1898d00ce25d45da81271406052c33a89ef032e212c62480db26be1bd4490908b0f29065e1398e4726be2482093c93f131a256c0338975176a02a44fe8273014a278c0938e471242059c33a935e824f211428b8a9f00e61d2a054c0ab05e10296194806712ea02a450185630ebe1d8c1638b8105fa485c28b8127105a241465385c3014a0f6a093c06712ea256c1458f9681d7019c12840bf8152019c59e87090a2e181a033c127131a019c0cb80030a6226d2033c0eb05d632dc0558a010c1a019c2448d1306920bdc57d905d1406063490491a9242a4ce44f78647115a46741b583e7065e04c405f42eb824e2632075c127131a03ac50080670c1a261c18c8a032426240c56482eb0006019c1ab89b685d70c6450181d900ce015430682eb12b6337c3514227830e089a05bc0b7217102fe05f8f328633183403383952085049e2328127136907de6e181f6824f12b403389fb024e01544fe86a7098e49744648fd70631131e26384ad00ce27ec09389fd0d4e1bcc4f1860d130e27f40338055138e0bac4d18bc51196222c3868e5c898f12b403389fb024e27f43538a5907760bac4ad80a9032e280c2898379153e1654441893e824f18344e382eb12b6049c054856314060de45a4892100fe364470e412780ce27ec25680ab14021abc175895b13c6049c50190171c39049e0558a010c1a271c1758033024e2702256c3bb0c1a0bac2568a03006602a426389ef138e278c0a58fed0ad62702276c5670cc62dca263c4ad14060eec0b0c9b513de000c0b0814a895b0c64256800700ce48542768055098d13b6003851905d612b40038067242a21344f18b3b0c1a134e4e089c6895b0eec175895b06f22d0c25644c78a320bac4ad860d16761a8a256c00305d6183403392fb136a4a444f7884d130d126e05585fa88cb000c18c4357987226e2194c007032d0bc628b85fa82b726147908912826b2fec4e1410d8c1e184427b8f7682171a9c466406781d6280400180671369027e12a871d02b61e62033c357021a145c4c3851913ae019c2c584651986034419a84c7013e1bd43cc8a030f0e240c564882709da042c2c2410d80ce162c23285191986041c66e81310936131c2b18628813f019c69d858a80cf162c09a851b065214643b8802b0cfa0bc46b6809f1bba019a04fc51705e20e5428c8a03026a1dc49788109021a275c28d832901a229d404f847909a617fc6a28585104e240c75942f1826a0ca428c851b0ee200ac33e813b05d60bc4256809f1a162cf41ab806780ce4f8a253c5bb1405126e1048bab093504d628d813506924824795804e826b14644eb80eb06d60bac2c5851716b23cac19a8fbf06a61c8c37a8a6d05e204d41d48a030f12240c564882709da126c7e18479094e17fc4c3857e8bff158c31344ed962a2802178c7cf1e4d0bae2ff851905d60e9417886231d5208243e7918915b10bc62ff858b05d613b41d282f1058a38046678ebf020e32ec66e42f185d613b41d285ff0c5e418c178863f0a2e026a31fd173028244e2317c18908ae333a311c58b0bfd187673c89ee85d718741758b0b21ea0e3c2ff858b0312333c1999189069a337230ec61d13ae280c2ff8d9f131a) (ReplayFast.packedGroup 6 0x1962028c19f041a00a40284073874a00cc04d820300e5026e8c4806680e701cc1ba408f800627fa046c0331a5d01ce01983a50c5e418c0a08aed05c6026a033c32b092e0cca032c00d0752148465884010cb206947949063052e285a02ac69d073a1a6a00dcf49139d005e00d866d05da00cc287856f208a023c316862508ee043c25a80650b7d001e296852f00ba3b5a001c0031c3a005c00380030a62278c03989fd09ee019c4ba80ab13de02dc5008d6d1ac60234052805513f6280c4ad86a7186102de05589ef017e271c03989fd000e000c29889e3002e3fbc62e40ab817e271c00380030a62278c00b807313fa13dc05b852b0c7a2cec56980ab124224fc500801317e6228444f8863104e3f5c6e08e090afe1aa40ed40bf8a2e000a05bc003000e317c00380030a62261a055c003000e0d7c21e877c814b001c001853102de2a3a046c007151e01cc052800280e7337c003800318be0bdc0398a0313ae14c40558a01130e005c229866b1922417439083bb00ce25d4490893f13c6271c604895b09e2084418c867b111618147ae81851d922f1c4788c0480e7019c4ba80070006005c229866b18be14c46488a4f12b60a2c4c3905d2362248449f89c71112223c167807f271e20c41578709183d000e24d80030652001c00b845300e6337c66c808d136a35142fe408d800e17ec1af8a8f19be01cc001832905ee08c40468165016e072a039c0030bf6001c17b8a8f06be32a45434003800e0bdc4da800314022a3c1af80730536193c54340738652005c2298007136a000c5008afb0aee02ac0398c75002101ce4da80031402280c66f89d7002e114c0558e750652278a00bc9a3000e005c05f80730cde19a41ac85fa80e72a3c0034017817e001c039926b20ba005a039c0bf00e6001c7e493bd027101ce05f80c5000e17ec34b807306c646a2039c0731a8a280c033845a818b001c2ad8afa817f268c2b38afb000d02966b681d681131e546e38aec800f022417e80a501563c7c50080c5000d029604480a5198e0bf471e9050814b02245a380bf0cea03144c68089014a057c0b38a02817f199404489fd05aa032427b80bf018a01cc4eb8055014a019c4ba80ed01b6280c17585c90f1a256c4848c31114a0f5206dc0c502be0222064c2d5017e02244fe80c500e6275c06491a900aa019c4ba89991302269461d80db183229244cd84bd169a358444e88c710f62f0426c40db818a01cc05f91a913ae0224052806712ea280c1758eeb161a256a064c055140207fc0018d411331031604480a5032602a648d8020811302a428b80a5017e032406d80c505aa263402a80891332164c4db8917136626e40858c5681130b5404480bf01b6031466f89d7014a03244c680eb0b96171c2e182fb0152039c8d4805500ce25d40018a010f2a438c7e68be50ec611648b98261133a00bc560849905de063408689a7190227ca086c10d01de320448f8c591142228c43f8c490a5e0174966410d821a24544d289a10c8e22b445a88b9155a299c1c0410d9d5e2f14525891e81d70b5405f80c901b601540628cc901d503be61d89a681d726644db89b313721a9c3d940e78a2e043206dcc910111031604482fb0192007c3328fbd03d502a604482fb017e0b540528c91131a02a45008987196a07fc7eb889f198902a605f80891922015405280c9131a0bec16a87630aee448435280a9169a268c55289fc815301540528ae11395022616a80db0152039c019808909a62632044c0bf0112280406d80e72046485416a803313ae029405480c505ca0c641788185178e0cd43b988f10ffa2b1c44f8067053e01c41b4821302ee261c4ba8611107a183c41f8bcd094215fc2c083f31ae1039e04480db0152280c0528067130e1b8206dc0e71406032405f80a500ce036c4fe92632359039e06480a501b60942044c0c9017e039c04480db01d502260338cdf01560222073c0e7019202ac3d7904e81cf03240528aff032e15da064c0c90cc6335482788c112b6032433182d500ce25d44c68921127e039c4fe8a530296271c201832e81cf02ac5008003048e26d2064c0bf05aa019c4ba91a9131a27bc49080c912b62ed416580ef127e039c0558a0f1401039e4fd805513fa039c8c640ef80ce25d414582fb19663f544e340c9817e27ec49089ef131a46a416a80a500ce25d417280c90de632cc039898713ae08a460080ab113a01544fe86a71ac1032617289ef0192280400190991369032649f80bf13f6263416a80ab00aa27f492e8c51024d02fe05f89b5017e03bc06483db19aa01cc1ab80ab035a071c2e190e317d20dac16a80a5131a24fc0b0898713fa2484512911b02ee2124425887f189214bc2968bf700ba016435e8ed6838f0b540338975131a24fc4fe8921176a071c60043fd94ae262a0d6c0670113029404440ef931a029406480bf00e6275c1ed895b12420ff41ab80ab05aa06b44ad806712ea0b5407780da87fb02fc4da435794020d5c00192ee87b702fc24d83db05ca02fc06480a507fa04343b18cd10aed0ff605f823d0bf5043616a807313ae280c2e480a500ce25d41fe928d120a242443f88a5021a3f9a1fec98313724b0446a43db85ca02fc03980c904520f6c1fe8fc900e614a458343fd80ce198c3f643db81920b9465981968453029403389751402)) (q (ReplayFast.packedGroup 6 0x476c16080c703aa2f3a0ffc0e1140227ec4f18b2b0d621acc2e289b5017635ec3a98c4712ea0a4447084111ae22afa0cbd2150d4a1d4c46f8b33032e03845878a8700ea3d244f541979242278c07085c5180e2632097c61d13f9017608286a500ba0eac12e9091025e149c0cb8dc70dea097c12d84f3227a3f1c16389fd18fa103420181ff123e25cc49e875b15e2239c4758c490f6e36641b88da083ff1084353841d0eaa25044bb88e711d609cc62487b707a60dc43954197806e00ec38a8c7280bb041402e812f99a207fa044c92513220cec1da405d95da1a945bb8cd101121c6c25e843d0a4e145c1ed8403081a1d4c47088e911d622bc55488a50f6e04bc22989ef0842065c8168e79140a24944f386b10c2a2acc02e8e62825f0f6c0778e3917ea04bc7f3443d8806024c28b90f707b603bc7c089ee832f065c16c86a71249108641f86a7124a05544f3441d8d4e27944918af1128110364c88a93131d101e4e589c90d52273a201c11b021a1a9c06d43dd93921a9c4e243db986a26e21eac91d1e9224621dac2d9159d0216260844310c21fac0428df90b010e7627b9095117e1be45e242758d5a1aac0a98a7b0f4a09d218bc4f7073a3ada05ac8bb104e1d3434883170b0501b605a806d0dd631121d7c8e1050e237a1cec2530c2909a647082690d6a3f5a1cbc75311c22aa474543818e52128c395425da0c209746e64363801a07e21acc2df21910d5e95786ec8667065c45940a38b9e028a02ad04900a90cbe0148a18865315f42df43278afa16e2191c57d19b9002e2be800a863315f429443078afa125217fd19713ad0bf62d089d685f7169c4eb42f78b1e275a071c0e313ad03a607489d685e3165c4eb42ef8b46275a176c5a513ad0bae2f589d685d3179c4eb42e58b3e275a16ac59d13ad0b3e2cd89d6859712444eb42af890a275a14cc49313ad0a5e24689d6850729344eb40c58e9a031213bc4b1139909663b4938c84af0cf41ee425184c20ed2123c2e9050508de11b88ce84632dac0474229a70a036a019c0330abd080e25084fa80f70b2c03d41f985c620aa0f7cec3152907ae304846c83d34224596410b8ea6042a0edc3971041075e17182fe83a70b7c99341cb85c21e820e3c35f218101b62b4806c835b108408641ab8daa3eca0cfd3a30235065e892811a832716644eb40178cda09dc00b418585a62482001c00312dd05de001857a82e7000c676416f800628520b3c0031a110586001897a82bf000c60d414b8006440a0a0c0030ae904f600183068273000c4f441278006264a08ec0030af1046e0018a06822f000c4b0410d80062832085c0031425041e00189ba81db000c49340eb800619e2073c0030ce1036e00189f481b3000c33b40bf833248da052d0291b061f32039c721017e036406d80a500e6000c4ff803313ae28043a988e111d222944f189c7136a171438b4073814a036405f80db00e600cc07389d680b70d0c02d40e78006278c4ff8a0113de271c2e28c071242039c49f82d7203a30a45d288e111be1b143618343104e2ccc3e0811d0b0237e477240e7800627fc5d3854a814b029404786a501b24be206dc00301b203244ff40d98d961c243bd8fa31d8a12ac34d40c9817e278c4c686010066275c27f87090066275c3a988e103de280205fc7090aba213c42a80bf039e000c8a389ff1402256c4c68975059a06aa05fc1cf109e263400187091e1a213c2ae83af138e25d44ad828b13fe01cc4f78a0106760b3405f803d0232288c61b88e111be4d0436286c3147a2ccc46980c58c6618d41e740bf800615744ff895b059a25d4500833b000627fc5008f35237902de40f879f03f21032055c003224e258408d899280e71c2436480ab00e602dc92991470bea077c8f840b781560364039c0ab0e121b2403991770a0e1a6c019850d080d02ae05b80c5017e02840f480730e121b24824808f01561a6c23c803313ae1c8406483a5064628742c5875711c2209c2bf90ed0d8e352a064c003016e031405f80730e121b24824869b073a02ac0648e2d0cb2197c3308021065a0a5c1a982991db616442ba40c98e121b2434d80331f1a13748a2401b803627aa062c0730e121b24824869b073a2af205fc7090d9202dc824858b0e121b2434d80b703d201cc824839d040e00cc2db80bf0f3a0ea4191803d02e6123c243804f022e113205fc033011e1c24364869b08f2275c2e1857f16ba225205bc7090d921a6c0198073017e3e0c32c8f8d016e298205fc70900e602dc12c879c816f02ac38486c90d3601cc01984dd0c063e3490740ab8d9202963848b6680e71b2436f405180a200dc01d83a500663d3c870825b08c101460288f4f06ea05048228a4280cf2bcc3aa808e80a3000c1d282bf058e01444ff8e770ea901461d28051058a019c6678eab04ae070402883a505c20afa033c3a500a20b14033818904ae0c9c0cf406780ce0e9419a8051057e0b1c5008003162227fa033c3a506660144500807300ce02945768798814b01447008a2480cf073c1d282c500ce070412f86032271019e1d283330066019c09e879880e7041c37581cf01a20cd41d282bf058a3f840dd81d30cb61024512858b0066275c3b788f711e221fc3fe852d1a961602028c3a50066014422b832a80a300cc1d2807300a2096c7a7409b8802) (q (ReplayFast.packedGroup 6 0x16cc2e0814f03fe2cac2a5817f042a19ec94a875b11d61edc46f8a3d11c21ffc45780e109320f2c1e680c5133627144e18953139625b46ec81531a8608fc138831d06361f0406b80b6818b14c42be8335011e3b142d985c1029e152c0ff8b2b02fe1d6c47587b7079a0f2c1aa88df1666038424c80c502a605347af80d313fa459c135827103621f0c21f89a0836303843ad88df16663d2451e87bd12b6350c04081b481a703842e289790f6225a2062c75b11d61edc1e588df166628f447087ff13c225c44f3895704e20a2c0d88d7b063a034c06242158eb6237c59980e1042a37547cf8fa91cfe256c6d582a71e91085694a875b11d61edc24c83cb079a08544e489c51386272c3b38252842b152c3ad88eb0f6e0f3447488a511ce312457980e10932158c2e28577029a25e44bb897312d21d9c13a839c83ff26342be808f029e4a541aa8531096607fc171875711be2a7c5998e1d0b320dac10a8579057e01d47a489d11c6225b210ac9ed06e625c20ffc57d1d8a023c94a84b30b8212641aa83350a62485c70e875711c2237c47587ff153e28f459987b70ace0f2c4fc896512fe27444f6828b03620c6c2bc81ff1af6085406244b38afa3b142d9855b029d05fe2a38778829f15f40bf814f09662cac1aa808f0a621d6c47488eb114a1edc2c9854889673b142d983670a4e0ac425985171d5a3b4431585f30bea31ec7e2922a829f14540a7857d06aa023c298875711be2a7c28b85848a2b053c2be851706aa0cd40478531131a1d5c46f8515153e297c1b992652519145646f88eb153e1edc1e6929722ae24aa0a7c57d0a8a4abc28b8515029d14d6508837312f114562be835525490aa69308a02829f15f47628499066a023c298875b11be23ac54f87b71c3a07c41fe82a9029e265c7a58984829f0f2c0a783cc87fb24647a5892a829f05240a742a98eb6237c59984cd1356274421f85d70a8107c65088f4b139505fe2be8ec50b8212641aa8335011e14c42cd80e1165607c428b815b02fe375453f88b711be2ccc28a88e3180d056e4a689890eae2ff40ad417f82fe154445b88df11d628f459987b707960f341388155029a054c1fe890f12320f540628535055235ea2a8ca990c3105fe5eb89e6816f05fc05b451586da165a0fad24712f107c62cd8b2b01c215f476285b309320d9c1aa8335011e14c42938db30d4a12cc4ba8ead12b615443ad88e111be1ffc45d8a3d0a2a4e5c145831b063a4ea40fa81f103e603540698d710e761f0431b87cd0df21a2a2cdc57d1c3a0d5404785310a2e485c3ad88df153e28f468f8997125625944bf883913a1151676285b306ce15842a245998ace280a2cbc9111e4225b22cac0dd0f9e2b2a2a4c98d13fa278c4ba893f0a9224822c9c2e10a85164659289c68b1f2abc2b341fd9f1e1e1c2e489c283df07f40ae81ef06451616501928d0ace499c29c457d8a6e1df22bdc3a9001515e62e285c913a115de294895a8aeb171472e457391be2a7c6ce928c8ad73e3c4e3454780de15942a3853a8a2b14544bc456795763d2c4e1456393c227944b884cf12ad157e55d89e28a9701bc2144547880210ca298c2c70a62023c2a3854a8abb14e492589848a8f14c416385431656151a2a9c99705ae2522214c42910f1151e29885470b820b1c6cd802d203e4ce4047818d0056387473f82c1057a01d41b58d91140631ec2a986d71959154e8d4812f17c6154a2adc06f0aca14ec25b85268aa721b44c5454b8a8607122a3c08f0a620b1c7628d85053a0a6c038802f034607122a1c5170b16246c0dd86048a6302ac48d8145828a2884093414f829e3e4a294d1a90a3b0a2c6bd4315862a16020eec66103b90f660b483d914e10796167849b150209fc367862107d9078e0f181e50cda007a28cc2970d41015602a8a3485ff038c28c8d2705fd146614c869a8a270a5c3244511995a0bde10091ff25e20bdc95a4207840e1c5434e450b89da00ba27fcfc305050fc637f83f089f71a6c14b802e89e319143258635043e2032276c0e31e560a0a26ecc6b0c55136646f8a9f0b920aaa26bd20d1f1e3872269c75711be2a7c263d0ff242512f627c87a710ed12c60758652895b0b8c9da44a38f7245ba250c02d00520ca224dc2cf05ca00ba24bc27904be1d1a12dc27904b61d1a24ac00b0099124e28382e90c55124616a904a891b143c620448995021434970448588563b12236c77527be45d2232c57f1c661842230c29d0542069409e445f85c63ef40fc445ba1f61dec17690fc83db07b478441f7848a07da213c4270ca5108617d842088b30d5414e829b1a0e107222bc6ad0d561f02052ca9f15ca0292226c45f00d108462e4821088934d5c7fb443d8a161122206c7890e061032210c2ed005d1076198935b044d10368148aef1459100e01b822703dd0f6e1aa8fc715ba341c14e82a105c24ce21dac77b0ef20bb455843ab824e300409c41ff904e389a0cbc827075611fc2bf4115a42a46a435280e1022a27244e789c50d621acc595872f0ef626b42e183550ea6311c1ed896c822b485435280e1032e27dc4f08b2b0e5e2a1c3bc877b0b8a45844d9898b022a301c09b83b5123d065e90a91a903fe065a1edc8e108220eaa1dac3710ea50eae41388d30b020a446b8437185c6238446f8aa9166614bc2a1805700ea) (ReplayFast.packedGroup 6 0x7be04781e70aa6263416b8a39143d079e333939524be044456a8a84829b00640da808f0236043400c8123858e0d540b9829d05360714035841d0342100c270800b0299046e047811b1405047e7458e648237079c08f801902461b4407782d503de046c76241e78032048c0dac6d10739048e091931d0ead05ce1aa925e824709ec00c410d803203bc08680ab08760512086c10d011d046e284842b061504365018aaf021a485c00c91df24621bd468f86d10d3607bc14b8ec4821b280c4c691df0032043407784530236271c3ab85d911c2237c5a28827153e2b94650911d0369046e86e8aaf03e10066047898d0032046c16b82d9024605cc4904123868e00664c68a030032046c4fe89ef0eaa237c54f92c5011a1d5446f8a9f0dfa25d44da92631d1e409c0914173824a24fa091c0fb07e10066501812302363a3c077808d13fa19ec229860b003227bc3aa88df153e05cc17f878882e71d5447084cd11be2a7c88e9027145a20dc18488e71892209c55484530c161bd44da817307fa00942c0857f01ee120c208853282e7170c15f83a3074200f45ad85030896024c15b84e714aa2e4c0b9401993de02343aa88df153e4a4475889b50f0a1d5446f8a9f223a133481387cd11d61edc1aa8019127e09cc78182bb03cd0066266875511be2a7c88e90270fa21efc0e48019145a202c3aa88e90fe2239c62488e1115e0e5c6f98ab3090224821d6c4c109862d1208dca03011e046c94189ef131a046c09180ef138e1d4c46f8a9f011a26d43a988e71892238445784530c16328494685d90bc20b544fe86ff07e2202c1d682d705b20b341cb893f1242256c0798c4703ae1b5c20483b2875b0fc440585e10dfe1e143a988eb0f6e239c62488e1155222bc78083978f9a21cc15d83ad082e0e5c222864a87031b5c1c0802d0e69111632286350345046e08d808e87fb1bfc37e83f10f9a1fdc1fb84170b021a0c299411b823626321eec4a50a590ece284830b852e12ea08dc30b0246023451c811b0f120dac1bc912b1a52326c222430b93de27f42218123023603bc229860b0616412c64d912b138e0dac2ec8dde8617023435286d7147203cc1aa86ff0dfa409c3e681e7058e0b64166829d00d6243c1fe836b07b5079e3aa88e111ce2aa462483f7082e079c7b3853282370d5416a84910236386434a80e30661046e24886d90235048e0918a0283471f5463482710329048e0919285011d048e50181a306aa0c2c352849102462892185c1a313fa023c8d4830b13f50df6046836b057e474a185c9ef06aa0c2c733890511622bcc3238755031a286a185c08d06d60afc68c426b87ba272a05bd0351b5605f405b41a38346023a133c3550615068e135904b0922326c501808d241a26341d9835506fa27241ee89c51546254c13382c705ae0a6c0d189368767272c1becf7b0ea509ae1358a0286173cbc14d82f9043909ae077808d131a114c4fe89c7241a0ecc352860b04d60dac1be837b1f8e08ac01784990ea6239c62487270e520f0c1858a3684d7483430589b50ea6238447388df1552312454f87270e523dc47828e8b04d628da1fbc87307ed0e761aa904b08e6137a1b9ca250efe326c2d8819d0e3103be077808e830f0b3455a40ef94062634077839d030e0dcc4ba86d106d644ac64d904a888b0d541ed90751c31110e04689b4887f0bac01e418781de02341ce8b050da21bd434d869d239238540c38a250da21bd434e869b239238540c3875311be2a7c68f828281f71d5447587b711c22aa46a6844f0bf20f3407d8ab287ef0aec1d6c4f91f261cb21cec9ef011a4b52041c5e301062fe21c0c6d709f5046e08d829721fa142a1b7c1a501d50d9e1048be6823729d4141410d8da207bc27f829721f903be077810d0236282c90c930e855337bc6bd410d821a280a0f7c2d50efd043604780ef021a26343a988df153e0aa4733410d932214d4508930f0219048e3bf8c9b0b6207ba023c04702463a0218dc75504e6133457c88e711be177c6248a9f0702366488e8a3685ff0dac15fcdcd07b5099e31883550eaa2f8446f818d153e0a6c222826681df09ec077414d829a1242153c1a71e7d03be046808f0ea623844578aa9235226d44f780ef031a04b652e8f2e81df191c5b680ee816f2fbc73386f71fd604b405b4253929e257c4ae8e6d12a108fe4db89b91ec626b210ed3571a0e3ad210ac07313f907fe824858a83ef0dbc74241f59e9239fa0eac15316a906d63e881b110be110a0d8c3f70afd053e0a7898482ff084c3e1417193122cdc4ab40e985fe03a467c414f966e254a08fc75711be2a7c08f928d0f0a347a0a6c0e315a9047e7c78789130a0dcc4b640d381ae2eca062ccc30b1502de0fb8a72811b14c4047857d1d8a0d941b385b30b82053c037854b03fe05fc05b8d9b05c6031403a8e7f0eb6237c599808c818b0afc16083ad203e05c40ea80c6816f023c298857d1d8a16cc2e0814f0a9607fc595929502fe1d6c47488a511be2ccc51e88e71892238441380e1014212641aa80b712ce26144c08991131214e44a68f5f09ee389c593828b023e10fc4028d5319d6087205bc08f0a6215f476285b30b82053c2a581ff16564a540bf8355016e37540fa80c512a60db44b640c581c21714069836d0f62253a05bc531011e15f419a83551d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x3fac061895d1f520a2c5e480c11df604ac51740c38f7a18c481a84a3101221cc27c81a2817b28144af8631243902de29380e106aa1df464d822b1be23f1c19883a906461252024d2af1f9a02344db89b912a226cc81a8753031a239c6248049099e25d2024c01906aa01243be904503f6326a024c08d13064abc4dc85270d4a0d541338f2f053624d410e80c3017a31a4274862c8033012411e80b701b604ec04680b7020e280c00c81390b92049c024867b01be25d45ec88d5120a240c4848bdf10fe209c452852f0a5a35342c0857f0756104402184bf0906017c3f0887081bf04ec04680b7020e006409c8a030b92037c1aa8ccb10f6227429783ab00ae2a5c07640b7940604ec05b80490cf61c8400c81171312053608c8752822f045c06f813b009219ec05b8721003202340a681610b9241ac2e4816d120a240c484887f104e22945df852f0a5a15fc2c087770c1e0fcc41d868282db17248138abb1b061e1c1e287050996119208cc5c9023105360a68752822f04ec05b80490cf61c843ab88df153e409c08b8160829b237c54f88e1104e26c42e48abb17b20dac4b58add01a2301c592818f122d046608c88de822f172476440df827602dc024801901be023c6908a03022e0d1c7c38988822f19ec3908757029a17244c489570516045a0a6c75711be2a7c0b88119813a3b2208bc379029a237a06fc13b003202340b681270272280c083816f022e25d42e4901506aa2414481890910fe209c45285810756034456e935b076e046429780df00ae0b1c14e40df920a20b443f890317be14bc13580c101bd05b60b68a39104905b60e68a028277023c4c68a03016e012410c9261016e01241398219003225d40b682d705b224fc49081d718d60a5c17686cb056e064c67c813b196105b63ab88df153e05b215bc73500560e02156c29709fd09ce1398a02854f054c19c83cc84e7263400c80b70e42012410c921713c619ec139429f9e5a2c7a139c95b12ea1d4c166828b1b62237c2ea8123953e28f409142198d9603a41aa904b06620bec17693448093023c5018753003208642b980488433280c18480490886058410c89fa84d72aa41354219947217243c38d83131a1c048138273145a1d5c55987f711c21a0c55f417f9f0e278a0b9c9b1130640544a8404993f63a3c02480191bc501260b98a03054e0a7c0bf84430092485c29e86390e9a02dc36d8019166205143ab88e111be2aa43ff8a9f147a48c457787030d0e278c4ad898d11de25d48148219063e49da153c049016e1b6c1538442853f280c00c829e854f0d548258a1d05f60bb41538ab282ff05fc50142a7854e00ba0bfce8f02fd0906176877e82ff05fc0b980191a7905ce22180b700921b6c0b9904b05f60bb4256802f038a069c6be417f940626343a988df153e4a443a9801913c6012422180b70db61c844ad83790f12103438188e11e760b3447587b711d2229455485d50ba6088446987a3051625d482582fb05da2acc296840f005e102c120817e853f263487f9291120a2bcc1fc40498092023a13dd373053d09060a980ff11a20f4c1e6887304821f32024c049140509ce3c3878b204e38c438083c517ba18443fb88a1113e21fc135c8270a5e1a0c2c040a591d222944708aa917ea2ba2024c98d0ea627bc00c88df153e073404680b70e4246a44da80a5251a278c4fd88e9114a237c54f88e1054a1e2c1b582bf153e1e1c38090291b0638fc5998aa9115e271c0248438814b2b9c3a9404991a6353402480a50fd22aac0aa84690c25073600c8d9d1d1e006487f40b7811e263405b8a03011a05844da875311be23a454f88a51bae1d4c470882704a240a45ec85c916c616040e68bdc84a33e8c17d82ed217d02de05b808e83e338fc71587c0816f1d4c4c688df153e02dc501920d1886058486581e712e9058600c89e2816f1d4c4c688df153e238445d80191406483462189fd016e278c0f8816112ed07c600c8a03241a27f405b89e311be2a7c60b81f106fa4bea0f8c8df153e2384814911d1dfa28b441b89ef117622bc0f88bb6816f006450189fd11be2a7c4738c49241a02dc4fd878917a6134c13583c30e5102de46f8a9f1886239c62488e1117627944f08c7d055a02da0b0cefd0dee399c0b08c4324620dac16c8dcd12210586814911d145a20dc37b8bef1cce310c2e4921b02c207c678885e883df0d543bd41e7a1f6116c17d8ad4814b173c35980a50f8106d627e8e34829b2a7c51e902702473bcc879411b8dea10144d14019a55e0062086c5d91b6103be23f8a2e8033023c086801901de1da4091814d0236436c0f38a2506e6121488b411b829a046c0da8a0283cf15c40fc86e50856445a0dac98d24c624fc93692fa829b048c00c81e701dd048e0778019021a046c09192170a7a023446b8e8f0cce05143aa88e111be23ac5548a9f147a1edc50189fd2462133494690a50dfe26344da85df12b625d449f8339066e3bc40008d8100ee37a2091c11b0246485c50181451541048e07780190236485c21d80ab25f9046e00c81b50032046c091814d021a03bc74784530c16280c90689fd131a0c6c49f414d803205cc08dca03131a4834551895a821b023c0778019021a053408d81ef0da20b1c0f381c50ae200ac2d785090856445c25d8f2909164c241618251245d) (ReplayFast.packedGroup 6 0x14b4208852f1666209c7c08777009102364708aa90a5e23a445288df166625b42e28b5507ae051c1b889108093271c2e28f5f1e922fc41eb80848083011433d808d009201044c589b312b23e7c4b98753059a0a2c47088df1566234c5548a3d018214b46a18ddb030218ea020c0490046011404689b5131a256c00c80e100e602943a988e1155214b429788eb0f6e237c3ff89fd059a104451e8975030e2f241b682a70f7a034c02083371dad02f67908f5f1e9207540408d64816b25e44ea89cb0516380c1fd8a26814b279c4ab89711baa0b341458753188e2acc6bd88e111be23ac20b84110c6a1ffc51e87b7030e03040698ee506720cdc3e0404993de263400c804506aa03743e7825508860064022807301c20d5433d8783008e1d4c47088e711be23a44578aa91892229429780571e5e0a740c682c712b614b42088b33147a01247c089fd138e13bc35e85c51ebe216c0f840498eee191c3a689c713fa3bec0ea84ef0e0e402a023c02313c501160118019011a011c01980450e5e04148b085c3191a01244c589e11366271460380a5123d012602480b5131d012601180470066023400c8045191a0124082872f0b86458405a89e51392301c0528922817718c447088df1552209c4698b330f7a14b42bf82930a8210546a740b58046011c019808d00320114024898d00321cbc2e180e1016a1d4c31888e111be23ac554882711a61ef43db8d4d0a5a14bc2c0857f062a0a4c0cb841101ee0354187847d0f461ea435983af145a1f7c121805f05b20f2a05ac019020a323439785c322c225c44b68c07122202961718753093a04dc1b84049811a0064082872f0b860a9407089b71362260c4b589ad0ea6301c31888e111be23a441388d316661ef4452857f05263d245e0847f0fc90116070812f008a262c4f089f313e225cc3a988e111ce23a462488a5271e13bc14980b5052211fc0834045825e26d43a988e111d622bc3db804516c6015c024818d017901268ed91e905420cd41994045936a1d4c4c680e111c218c44698aa911d222944738c49117622bc46f812f054a01143de829300921ddc05a847f08fa1e8c51681f30d1a1bec4fe40498f7a04bc3188aab1a9a279c5db804908221be4061404592f225c45ed876716c603b40be8045052900ce00c808d06aa0e9401983da808f036c06f804712e6262c4ac828b014a288a023c0db01be011c4ae852912ed02969c788e0808f008c31880bb008e253428e8966808f00647c086310e42011c3a988e111be23a455488d3014a1ef44528d4d0a5a0a2c14986b30822255c2ab87a302a60992052c0e1155218c446982930a5a104414887a710ee02d423e828b12ae35347c088e9014a22942e188d10f2a054c37a83ae808f3e0431889711296288c16688e111d2011c55940df991a0d540f78af723c6042420e40bb8c6202344c18951059a1d5c47088df166602ec90e896a817702344d8801901c202ec18189171e4226b206dc0230032038404680db131627844f989b313e225643a982cd11c2239c46f88e911d62acc55487ff104e22ec1108c49147a22943db852d0eee13bc06f8f9f12e60a9c6a180c10516369c06987a30f3e0cdc5168457172a1bec0f9868e81bf03842778777059a2acc02b89f106aa3cbc20e80d10b06160423d847f0b8643141138fc706d603046b384f7062e09d430a40db811a008c00c80e101b61d4c47488a511be28f44738c4911c2110c06f83090f7a158c2778117131e25740cf8fa90eee0a2c07d8eed1df628b208bcc47082213bc3538dab05160a4c4a681078f4e03b206fc08d0032038401180db0ea6238455484431a9a23a445288df147a239c624882701be263c4f2895d033e25dc5b1877706aa015c62384ef1e5e104420e80d10b06120c438886b0f5a0a7c7768efa81bf023400c80e10046036c3a988e1088623a445288e7189222bc46f90350d4e2edc06f856312961d9c192896701db17bc3bb87d081bf008c04680db08861d4c4709035031a2aa409640db93ce26444dc8a0512be06b45118631156623844748f81008f2aa41108f3b11a622946a6852d053e104443b87a911a21f7c18640238882006429386a5255e182c0468fcd016e25d402382b113de1bd407089b50ea6238447388df115e2aa445d8c490f7a353401187270092263c6d58e6d176e356c149841108fa12f2024c72917ee09c40248941017a063452e91e8817b46a43234049a06a36ac5db8195052610445c7402381c22aa43de8a050c620a1c4698023052614bc0038be300ae24940c691da808f00649578fcd016e25d429386a501c2012405e898b13e627c44ac8f9f059a0a2c3ab88e111be23ac55487ff104e22ec1108da7147a1edc0c38bc901a60ce419b852f01822e542c18311008d034e14581f71dba034c18e40bd80324abc7e680b712ea02f44c784cf129902f600c80e100924abc7e680b712ea149c352860b01b602f40d6819f028a02ac81a8753031a23841d89056817b3e043ab8ab311c2239c46f8aa9104e02f462487bd0a5a35342c0841101ee035c06a8d710f3e09c41fb87d5098a1ca206dc01900924abc7e680b712ea149c352860b0b863e0406d81ad033e02ac1669035129e06342b78a1b06ca0d5a06dcf810eae2acc47088e711be2aa46248a3d0f7a14b46a68411017a)) (q (ReplayFast.packedGroup 6 0xbd41af80c10fce3a8c9da841d16e2100c0158494809701f400c800905ea0d7c050801500920eec33d85c1010202dc02580eb11ad02de3a988e9114a237c54f88e1104e02dc2e4809d1b0618442c080f5023213bc40240b791c22aa45c889b080971b4400c80d308420bb4025407d80fa005400c88db03420a0c03e8019016e3ebc6838843002a236c0d381a100ae0b7c5228049017a035460b8b6302b1035648e89b112760b6c55940bd80320d7c3688e170416127425583268137026c21840b79c3a02dc2e48db318a901f600a80471a6a1d5c46f8a9f00fa32e406d407d80320d7c02480151c2e01f421081a7102d01f600a80190da2011c69a875711be2a7c05b85c915761e1c1b586f500aa48e2025c2f705960cba023c081002b27f44f780150032236c023818d206a27ea023c04b008e27ba025c0150032236c7d7835f009241d46c286d71c32012c99c807d033a1a8425592e480fb4ce49b981a9005a1a84193829880ef09745e79060809700641af801520ea386436b88db1f5e01249cd81d703321d4c17684ab26e6237c0e88a9f04161bd47a381fc808f005400c82df11b63ebc024807700fa02dc05e875311c2237c47488af153e22941c28ce71dfa466c516836b008e0354025903d0c09012e99c8f2500960b2416140d580320d7c03882ef1c3102f600c82df0a2e1d4c2f688df00962a7c81e8e8f135e13ca03ec0770032005446d8199016e01f43a988e111be23a44578a9f114a0e146738efd145a011c141407d8032291c46d4077802a006446d8077267225d400c838f1e1501de00c88db033225d400c838f1ada03b2023ca9f070a3bf467387cd0b92248403e89c6802b27f44f780bd00ee0064004801501aa1d4c47088df115e2a7c1298047086e36f44fd40d5802a006403b835f017a0124116818d01aa28e468e85c91c3903564f28c7d014a2c645ed4015803201dc0048db30ea62384554801512a22fd44a74015816e006403b80091b661d4c46f8a9f1dfa239c43280d501420b446748ffd0f9a1eec00a89b51642268a06ac0b7003201dc00480bd0eaa23846d980d512a245ec4a740d58eaa237c54f8019001228f44708aa9014233a4642838316a200060008a328187238c91c40bd93fa27bc05e80770032002417a8ea303b22dc40c689b500ae40d478789a4817b27bc00c834f00ee012406180091ada1d4c4da88df19963e044cf40b78092278a03bc9fd13de01dc4ad407d966605447a482bb0f7a01e403e8f91016d01de05e8d3500921d5446f8b33147a2a7c47080f713c603ec06a92791b020a2c1c18b5119ce00041f880771cd103ee69a875511be278c51e8a9f11c214f407d85d50ba625d41c28d8105160e0c5198001145a01dc15440fb9a6a0e2a07bc9fd13de03dc00c80bd1a6a1d5447088df11762a7c4fd8e670dee0dac0f68a7281ef012407b8d9d04a103de6d9875311be2a7c759878b06d603b600c8a352256341c29f40dd92ae04d448e40bd93fa012405e80dd0ea6237c54f8d9d147a23843ff81c901da03ce0c2895a81db278c2e985d512ea0e143e887c710261fec4ad90711b020a2c1c181b281bb49fc05ec01905e6012405e845916e2341c51a836b02fe030a06dd20d2511035e4b9896b155625a206ad2652375030e06180d380320d3c2768e188187006417d82ed0dae00bc1008510817b387405e8a390a2e01240fe85670f0a48e2060cd1d0b92029205ec019069e02d205bcdef0c8902d617983ee814b04044b8408d849e0062042c2f502d616d2024ce970091020600c835f20a5013e124818a809300641b08a0313de27f43a988e111be2a7c45d88af13f61bdc81a8bb70bd2399c5f78a731b5605ec122821706261322023c9b71d26399a022c75711be2a7c1c28a3d1e360e0c5198d811e460fc404082a8808348343a988df153e15aa01fc4a9060d00ce9578fcd016d006600c808e80474e540d2809b009d00663a98023003223845548047088500663a9801901c200cc1528443008223a445288df166623844138aa9131a271c3bb852d0a5e17147af8f4917e20f5c7c88455010900ce011844300662d8c0228c46806700640708443004600cc3688e97007e1d4c470882713c6311c20488c308f241544e3403f80320384221802300661b4474b830906aa081c2ca80dd143a205c3e7803d0eae0684559869b091e121c470803f00ae11e4017882708c203cc050805f0fb21fd478c40338ea600cc221802311c22aa4023c52d0a5e01162048057144a3fdc5a591168067263402280410032038422180231d2e18f43a988e111be23a45548b33114a14b420480330e421b6c0ee8145138e17147af8bf10e623e441d682028067256c47488a511c223ac3db88df166628f41668032808b01042218023003203841aa8a1d15661d5c02b88e11e5e209c20e80d10b2101060118e9713c500ce554852f0a5a209c020836d05162ad415380c111a601146ed8181006618ea022c9d51396373c05a404192da25e42e284ef17e63e4405e40338516369c45d88270ffe088446980d3066e00cc06b80d51ae20c445ca86ab1d0100ce2c186890641008e4f780410032011466880470886006407080450082008c3a988e1155214bc47488a511be2ccc4138033054a0c0404680490a7226142ae86110b020f5c59740499552) (q (ReplayFast.packedGroup 6 0x145c3aa88e710ca2384564853d12ea011431e872114d2048c305818b000200744da8e590ede1dac19e81c30d4a07dc6238bcb094a3e843d28da510ba21d44d1893f0bba06d20fbc65f0aaa143c246840508ea09e438f41c38e4218f433d81c3188d0006390875511be2a7c027853d014200045e5895083170b7c0c5885082732384564813883e70b7c014835d26c6497c80c41f1805a3b3c14b820a83db472434084308003237c51e8a9f11c20e0c00041338e7a04ca0c8d11513f9048e57983bb021b08444f140ef94ba3f3a051c2f51411011603e81e700fa27bc501819101de04340f68191077603bc4ba895b138e26d4041828b07061d5c0518a27008a237c318812283db06440778e1d021b25d44ad810d138d05360a6895283cb1d5c0eec8df153e43fc91d419193de0b7c1dd80ef12ea280c4e381dd136a1d5c89d80a311c2237c4f18ac9153e2b947538e59034635dc01983c721aa1e2c3c4823b0e0627f42e189fb01320794312862b02ce161c0b181910079077670e89c705be1d5447088df222a408406d40ef80fa03bc4f7414d87060a2c54f8a3d03da23d2077ca0301de182c0a685170a7a25d44da875711c2237c5548ac903e23a9c0ee91150d8d07c64ba895b07060a2c54f8a3d247607b67798aef03d907be90a82f3050206bc0f290f903a907463b7838d0a5d03be4f78a030eae23a445288df147a2a7c4708ac9029a25d44f1895b1d4e396467480ef1bae0a2c0e841ed9e3617920a6c07d029a079e4ba8ba3131905364f78517029a25d450189b50eaa23845648ea703ce27f488a8e8e83cf1d544708aa911be0b7c0c5892103bb14bc3de8059000d075e04c82df010a075635293492429053603e8a030eaa2384564813513de1c843aa88e11592278c5cf814d1d1d074677987c2839b27e410889e0838f01dc6cd41bb9ffa44744a641b3869633ca059c6d30559013e1c38f5a80871d6c47487f111ce20744708ac90366004c02180b30edd010e46f8a9f15c6004c06f80430f4a237c54f88e7103a0fc451687891f72013a021c75711d21fc42f180428033272c492801912bd06ce360826f0eda087c698403191fe00c20d4c953014625420cecefd0339066e266819a8347178c1c3878a833f28944e3419d9cb61f0a0cdc0df0f85066646f8a9f21fe1e1a0cbc9b502da278a0cac0a30ea5063e07d897083170e4404641878376066a0c2c9e30302271a0a3c75711c22b240a341818b8a09a20bfc3a31ed105f625283411f4105ee0b1850f0be2155431640ed8cbe143c36480ed091a058c175827f093618aa0b7c2eb19f103b636480ec82db028c4e340fb92d603ec051896c82cb1a942dd4161871e0caa0accf1d07121f32008c0110941005e008801682a7004419441518022101a0a3c0110ca1032600880c880a30044028401b8022006a0a2c01117a104ee008914c827300447744137802208c209ac01126b104b6008932082170044085412b80222512093c01112c5047e0088994823300444944117802226f2089c01113d5043e00889a8821300444e7410780220da2082c01113ed0406008894681f700444be40f79e922d546af8b2481eb01cc1fa40ef8d8630a2076ccf90e821d0c2838e9a81d30d0c56740df8d7e30a206dcb33153e17647c78ae50252360c38240d591be17646d28ec881a7409c78e91110b1900560b4801481771d5c4738c4911c22aa446f8ae5023e35e401940b79aa61852046cc0b024a0082040c0e319ee03a203ec0111401010e7038dde80671d5c46f8b33153e04a41824015869a00ca008c08f002a4abc008401980fe3d5200ac08f002a00645688010802b023c00c835f002a01f4008808109ea034c0218a87011a30fc57b90cf1a6a02dc05d893d127625044978937121a18c420c40bb80fa00540088081003213d40698043011a0d7c61f8a8715ee433c69a80b701760354145914281ab1ed42cb40bb81aa278205bc95d12b225444a5895311c602ec3ac404380fa24fc5018019002a004406984f501020eec4ad82d113c617246d88043016d03564f28dad12e1034e00c84f501bd010e021896a817b174c3808af8808717243ab88df153e1e1c3808d83157623844138ab3057216042bf809d0442010c0774015811e005400c82df017a3ebc02b80c196c626d205ec01906be46bc69b8780816f25746d889768103020400c408d8c020062042c16307320faa040c3b50dc62bdc2108b7c80674bc41f44015811e004600c8015163601f40088b8b046a110401985ab193646a446d89750426021469a875911c22aa4469828b05260a444ac8951000e243a008c07d003200540e3835f1636038404083270052044c08790191f5e023416380b70032005458d81c701c20204193811306be31d44018010816f1d6446f8b3313c602962ba89c68103006429b8b1a80fb00640e38a8705e601f411b802e80fb006458d82f30939012e209891480930bd40b2806b019d011e70f8094802b280c0248019002a01f41af85c1008e29147d788db0ae2015c0d081a70dca4dcc1b1875311be2a7c02582410ea6237c54f8b63047d012e3728e1703a2108437a81fc808f005403e80490032002402580470ea6239c46f8c49153e27f4040801906be0294075920d13462f14352877f0caa069c21040a58102079c05240818032) (ReplayFast.packedGroup 6 0x2bcc501821112e244544f341479dbe0a0a09bd1151371033e74e854b005d030e0b182eb02ed02264b281a912ad0006000807c80cf0494075845e809f02244bc404b8d8e26e2000c1e70302019c02780010eb223845548ac9136a14bc3b7852d0ed6015c19a84090d4a460425840018186060431e80670096013c0008453010a07b43ab88e115522b240678e511cb639640fa40cf877607943608b60810b0b7c1cd9073161e07cc1ac85231fc609f45cd8085034a2f3c21590b70076097c228910d0f35030e025818100ce013c17a816b0eaa238456489b515661dbc02b83352302404a052c16b05ea0e6c1ac8b9a80cf02940338136814b013c06780c318522b3c35283350149033e06180670eaa25d421689390d4a238456493508187013c03393810ea902a60da8b0f03e6030c13e40678302012c027800101c2019c06780a90eaa238446f8ac9147a2ccc4fe89750a2e24844ad89c723620a2c7ae807f0bae3a7c88940cf8002012c0c08d33009e019c00480e10eaa238446f8ac9147a2ccc4fe80df12ea39444908517138e3d744ad89fb051633841108da7067e0f3a033c2df07362c3c23181f306b209f41f2842f066a030c03388f70eda1a9407640a98aca01bc17a816b0152033a061c5a90a1215842a68624809701f40258146814b497c2c580eb0435012e4f1804f014a1d5400080e1009623a4452818113fa064407589a31f322fcc0cf404b93c6030c052804f0eaa23a445288df166623845648181000203843b5876f0d4a0cd40fd81ed0a2e012c5f989c683f7497c8df8fcf01d606842138068814b06040278001014a1d5c47088df15922ccc3b589e315922aa4229863d07761dbc11181e51cb2068c4fe86bf03eb1f1442b8aa912b626d4145852d1bb6106a0d1c0e105be2c3c2918075034502964f1800103ea000407080c30a2e1d5c46f8b33014907de4ea89cb12be2fec49241f581c22c3c03a875711be2ccc0fa41ed809e27f209acac902690176587807513c603843b58f4900ba271a061c07d0186051a0dac42d00de15a429d858b12722eac7fb40c38142013c00080e1077606d43aa88e111d22aa456488a501861dac0f580df0d8207944f18e59134613dc60a86150b96354a0f5cbcb137107964bc896b0387396c0e840c3809e06d43aa88e11592030c07582f503023ef43b5876f0d4a0cd421384e0836b0bd40c0800101c2002458780a300ea1d5c47088df15522b245998a0913c6068e3b78f49066a03bc4d640c3809e1d544708aa9159206449bf81a513b21dac35286590812030c296845c832306043aa88e115921dbc19a90528303013c0a2414d9506279a0a2d3790ea9013e027807c821f051408740c38a5a25aa057cbcb1369028e1718522809f051c0278a690776000403980e112ea27ec49f80a31242030c305908912b60a2c0a689a317fe004c47088df11d228f459987f1030226d428b89c71f2e46c403f8f5d06fe175c057418195922aa411088111cbd0536844895b01462484534865f00da143c4da8601138e1d6403f8b4f11be10245998baf03d5030e000807313f603844f187550302030c4e340a381421c84070875511c21b1c05189b481eb2f2c48b40c38c020002027c0f5000301f400081e6808b2d6c580400180fa280c000804f12ea06443aa4039885e1b4c49c402b859e00ac01c400192ea000402780c30c1601143aa88e111be2b2454f814d02a3068c57283c713f9011602282df1c3a05441ae907502df41bc1414151808a25d4000804f018609f424c82cf0eaa238447388df15923124086803983e20a5c01c8ecf0c9100e601c82e9201e064a086ca9f13fa484c97d8e511cb235dc57281511fd503b656d836f0cb1030e000897507761d5c46f8af3153e466c1c180c3021a00043ab88df153e013c02282df03e609f42638ecf03e20a5c34d9117227e23b447284b5041e064a027c00112ea013c07640d580ae4b22027c75511be2a7c0278721185203544e3412381320b7c534865f024600740b7802b06ba435c8a484231c0a111c238416f94d2048c00e865f01321bac13e8405091a10ac13c84711c5a1c7a099c2df1a6e1bac233827c823708444ab40ed808a00044ba875511c2237c5648a9f026606d4305814d01da38744da8e5915ca046c0b786c9005600a40f69117050505be3758283001a445c8e48431095e12d434d816f02cd046e89d81a313f6070c28f8703060903b6000813312ea1d5446f81b50c16053454f88e115920114229806d01da26d472c913b15ca070c08d86a51851070e3c48a331aee147c4ae41b580020794099c75511be2a7c00080450266026470e81970dd609f40da82cf02ce170c17482eb0f0e381401e86f504f2125c12d8262832f0b7c015816905ca45242498e048267000470e87550776065a08ec65f0246047400e843d0246007432f82df150209f48e090d7084611dc26a81330ca506d616f865f1f7a0a0a091c2df0cbe11b204bc33d0f823e8412b911e800325d43aa88e111be2b2454f8a3d1d1e013c000809724721774091828b070628cc77992fb0f9a19ec7db8704824744544af4097808a25d43aa88df153e145c7478001012e0b7c428808da25e023204bc55f06d6025c1c192390b92255a04bc2df03e609f401684f31b762ae404b8fe31e66069479b40019d1e)))) (q (q (ReplayFast.packedGroup 6 0xaa014c27d00524b92077c12300c6007c1dd801100020b1c50181f304fa00b407780f30ea6237c54f80fb031e131c76791150a2503ee00f801100760a145018001058e1d4c47088df15922a7c8cd836b180a0f92079c9b913ce06544e540ef836e4184049915903f201dc22f836b02960a6c21590f7066a19642e1816481db249416d894280c7007c00081c7003e00041638063004203b40b5901081db01f400883bb0ea6060470e406380de00240da91af1b362a041ad901f08520b0415e82fd140601d41b58d911cfd007e000801f00fa03cc00f8063140602fe008875311c2237c54f8ac912ea27f44e3895b1f6e0e146518ae30f99018e00080fb003e018c16380bf1406039e008920d0ea6238447388df1592312454f923925f63c5472d92210d5233844ba8feb04ad02fe2ac81a502d6039c3698659095e12d4212862704f639cc10280be81cf2a04829406381ce007c0e48011000225d407989b500c6268c03e875311c22b2472c875311c22b2445789fd13de396c20a86b909e23bd2073c01f01cb000448d80f2803f01f407680e7003e497c54080fb00571264008875311c2239c46f80e5159231240158a03021a25d2076c0e700223a3c3a980e500f9039e00f925f15020d7419a8011170610bc07686a51dea01f200fc0fb002200041638975024e01ac08e81db026e03bc073801f03962892093c08d023b271c3a988e111be2b24501807d153e054208dcaf309b20b4c08d40fb800203ec07980fb0022280c1dd8001058e048c92f81f3150204742a1875320de066403e920d030207c208ec123034a03ec00082c70a2e3e5207dc0fb023a00443a983bb00fa0604747412380221d4c09a88e081f703ec92f83350ea62b3403e40fb824a280c4f180fb00f902260cf88290202237c0448a9f05a24342080c10105a2049a087c10f020903d608082db023103661a3898c819b047c1668126818724fc16b898c81330b5c49a4097923e0b644c54095823e0b5c080401180fa00449344091818e2d7a035c001058e150a00eccaf1319004603e87210002025c048801d002234d405083d1015d004600e80910e42000400881a9015d00460358091002200040ab875311be238400e8721058e04cc078902101b6271a035c097003a02841e88721015d00760488011012e0004163801d1a6a20a4004816b004201ac9a183eb066a2a041b582770a1a1372035c3d104f209fc04a849b00d63d340b3401d8122004404b8001058e02640cb80cd02ae03d43a988df153e3874061801d0dd609f43a382cf0dea33040b3401d813203640eb801c81eb000416380970022048c70e80c3028103c649e82db123d030e066819704f209fc04a849b005e05dc06183df007a0abc4498192819b02640b58fe9012a18ac167849b150209fc455409585d210fa048c001028e03cc0488011012e1c8405083d115be0dac5018ddf179617644d64091828e29a4140809700020b1c0488e89012a0334287866d003a1d4a066c09714d2024404a8001028e0a04163801f0ea606bc47088af15921db419a8ab707fe058c8ea83b9160209840f183d9031a46a48c5409585021a94855801f035e07bc17581d48123051c53482810022025c00082c700120f4456f839f06d60cd454082cf0a1a059c2e182eb03aa129a00ec8e111be2b2454f876d066a050a008c09700020b1c07a80111a6a20a4004855902d60084066809101e209e41f683eb066a2a041b582771d21004607a809700020b1c04c85171d1e062c00880d90ea628ac352813b03ae1d0413c870b026d0046046801d0a2e15540bd88a71606025400884b51502054c2e690b2812b15540bd88a7011a007458192e716de39cc7028e212292107c04a415792920b6c49541438e9240041f240f5812e1c8400082c7028e3a3c0a18517032203d20a1c55902d62b7c1cf815702860ee4540850d108e3a420abc489073d051e04b828114d205060eb8b6081df29545ad4097812e03bc08eca0303ba1d4a04bca0313c6025c1dd875315e6084204bca0300020b1c0ab8e1d02de03bc0a381571c3a04743a98141004218f41dd87210142012413e849912ea278c47088df153e2b2472c8ce7039a174c04b41cd91be2a7c1554157828e00040ab81c7924206a616d893e82af1d4c00082c70ba2055c14c82cb1c0a091c0e98e212611055e68b8cf90971051e4f18a0314d203bc00082c701f6150c0a340fb83920a941dd8001058e028416e8833106a1d4c40388e111be23a45648a9f114a150c07d8ce71cb2055c12587a51d4e27ba0cfc93b05a2255a04bc76b012e1dba077c0ef0e42000407980a11d1e2f2c94a8a031d26067a0c8c2d312b503be1dd8721000203bc747875311c2064405081c71b9a1b1c1b589bf033f3e1c4d841918ea62bcc09f892104220b6c4a4413f92760b6c48e40ef877629a4077875311c22bcc5548ac91d1e07344f18211027e26ac5fa89be827f388c0ed813714d2326493d870b090e1a6a077c1db026e29a4140866d220249ec0774137a6ee074a077c5050e161d12072c8e115922aa409b876f066a03ba00cc0191421035e35f86b51409031e90a88af15921db463b80c7067626044c580e51305031e4b9863101ad01ae17a88ab02d609e413f849307ce00f409f82eb018e059c0359322826f26fc09b896a8303) (q (ReplayFast.packedGroup 6 0xa400f800105c6148c0db845f00ee280c1b580eb053613ac19a920d205d018e46f8a9f11c22b24008801f129a255c4af809d1ff64474806819c80b700a4024cba7051d00a600085170052012404f91008093007c00880a11406278c4c685c90ea6377c02d81eb174a02745b0837b077a1b040cd40298a2e007c29e80110002038450189b513c626343a98259174a027447088df11d223ac19a8ac9153e28f445287b70ed6375c352802912b6418412e81250382062426f402981420b341bc8789010e2aca00fc07d003e00040e780630022000400f807300a200a451080490eae03840c289fa8093007c07085170091018e03e805d003d00ae5108c28803f01f45018063003e00a40088721005628843aa88df153e020401e4089801e472c2c5402b80c6007c0008721014212b436e802b015d018e000801f00520044747875311c2237c56480851442263400b895b138e020c031408580221d4c47088df16662a7c5648001095a02cc03ac98d138e04a4031ca9f138e27ec572846e805711ac6c2402985f245c200fc07d00c600ac0148721007a007a031c011005601d40148a210eaa237c54f88e1159222bc031800100de1594044853b010a162c2048e45080210cc7e18d1a81133a7464c83511be2080426f40859c3a15940378011000214ec73f858b0812391420084330bb23f0c91f921f242a2402014c07500c600ac3908029007a000403785651b36361499c8233066a3efc74e853b1c8a12dc350828880eb00a4024802b002201d40148a0314421d5446f8a9f010305d473f40758052018c390800100ea00f2022c2e320c206dc049817f008901d66cd8d8504660d4c067401f8022288400f875680d7030c1fa4063940600ac390802900c601ac0088a2101421d5446f8a9f179605ca035c06300222884050875511c2237c4748ac9153e2ccc45285170b1e07f4126878502e2053c3b5923f09b223142c440638e4200f4027cba71b0900ae03e802b12360126390803d814202ba015c07d00531d4c00fc8e11592326400dc001002f020414182091e563efc366851880230bd40008349053a015c0ec80c080132aa456481d0800702e44fe400180020b1c0018009038a02ac00881a5272a497c0968111020e08bc0c380228023004400080030012025c0358c4f009d004600480030002047c16c81188013000400b80030022018c00d82c7001202540468ba516c2007c19a86a9034e06842de84e116d231da008c0110e42000400180170036038404a808d01422f2a00dc0010006005c51084630011005e0048003000206944ec8017019a045c9ca812d0781005e00489d9034a006c00b801f80020b1c5d28753066a23841d882a28037000c00481a508762764014401780063f7c00040098012006c0008003002e025200dc00100060024008807302762d8404a40098002000c00480cd003606b462782288037002400880730006000488080cc8013002403e8017800623ca004c91b00120044039807d00060242004c07d00060044004801711e5002600180090036246c3a988e115522b249bf810e80370024001801100e6006c3a988e11552031c087401b802201cc6cd8d85252a063419a91a9022a3bd45f181048013000c004875311c22b249bf807c801301f4008856d00e604545b0400380220004163801f000634d483980090036422401580eb1f7a070412f8dc6805702a4042401b80020b1c008801f000634d400485231476000400f8003027e004469a8b0f00ea03847a483d505b624da004c001003e000c078801101ea017462780ec8007007c00880e10002006c0018101161e176c0518075022604247a487d311d2042a001c01b003e0004163803d01320024024802b02d602246238ba508120cd45d690b900050226000801f007a026402480110142026a015c001003e00f404c80490012022400880e112ea02841dd819f013600ac3a98c1509ee2d845d28b5311d2172c360833f114a02da04dc0e10e422f2a04cc01f0022176c00d803d0ea6238446f8aa915922ccc0d189e2807b006c00082c71411006e00f801101c2000401e8101161e176c03a8093003501ae008805d80e6440201ec01107761d4c4708ac9193203249bd401f80fa007c01e81a50ea6238456491dd08123d4c32c403d80fa4dec008807314d2440403e401f81ca004400082c7161e007c03593cb007a01f200dca3b003500f6008801f03d20e6c01e85ad06b204bc82382e6807b1d4c47088df15922ccc02e401f802200045878075054a07241dd80e10142024c16e8833003e029401e875311c2237c5648b3312ea006c0f5876b1ca21dbc35f833f0f4900f65878093014a01d407089d90ea6238446f8ac91666017400d401f837a345c01e839b0e1e1e5a008c001003e0044061408d8132260a031c99105ae250a008c001003e0074000801f00220362014d25f025a04ac04d8658802300444ba81250239007e01480630002007c04682c7024641bc00880ed01ea055c3a9911505050236000891105b624ba044c93305a2253a024d2a1126900ae4af82d1128500a600f8011005200240108001020220a409182c701ce03ac01580bf02d606ac7de855900921344767906c8057007c0148001020220a44ba80630776067c3a9808902363a3a014c07d024600a40778063011a) (ReplayFast.packedGroup 6 0x1c7474013866a015c23040078eaa237c54f88e115922aa4002863d0ede1dac1118045201a14b425280071f4100264da826d002e00244e38a030eaa237c54f92910bb23872004ca03054a0004002803304da009c00b875511be2a7c001803f00da2634490893f13f6271c4d180091942004c01a87010bc22be201ac75511d21fc4473881d006a1f1c3e688150fbe05e49a080610fe60f2461b403f8eaa23ac3db88df153e2bcc4c6802113f6278c87f80bd001214948148155194a1bbc3e1402d805a069c7e04033834a198459888410dd601c48e64027936a09b433d87210eaa009c46f400d9d1e2894272800d222e00fc7e1401794061d541dd8005000232fc0198017000623a43f88021009214ac39080450096013c305834911be2ccc54f88e115922aa449f89fb138e256c610933515ca020c03f8bfb02b2170c40087c10242084c7b680b10936015c0098177053a268c0b483e10dd61232027c9e302da280a025c0010692000c1f18fce80931c841dd8033008a3a3a00bc03300020eec3908017008b1d544708ac915520004184876f179630a42969141094a43c2019c755136a09b470e80331406237c59980031f5a46c2019c005026626d2018c001197e0224014c001014e0d2400191bf05be0e3c8a98bcf1eca0b0a010c003124100261bd8dbe800b001403e400781a61f02002c007000a000c00080210052001c0708005000619ec0188033038a30a4004887c806700040018349157a0e5468381b3198614fa018c005000600c40e280331851010e0af803d874a0312019c9ef005248d2018c001000e00ae1a48395018900a602e8006804301440144007800e0084002806a800f000401080050006001c014cd3507e9008633d802b005200ac00189210cf6001401081c5131a1d5447088df104e145c4e38a03004b2ccc7ae8a9f00020c247aa85d919ca2b9403c8bdd036215fc41b8483004a022a010c021000a000c00080071a6a0512015c0030042001474789c70ea6238446f88e911d62b2454f88a50f6e38744da8031038a2634015860b1406000c49080050ea623845548ac9266a27f449f8ffb008602ea018ca030ea600041a488df153e0a0c6618f2b06d60bc43c486f514e900ae4c680031242278c50181550dde0acc88e89fc804319ec010801b005300244da40218e4219ec0018005004207143aa88df0a2e009e00f8e1c8043000c0028001000e34d428d801119f230a435281fe80230d2430f839306cd001e1a48161267246fa002c003000200440028007004248540144021800a038433d802100130004184875300122e9462388e106860d045548ac9104e14bc3b584a5004e1eac43887fb1e320fcc0184021802226d2003c00100060d24179889315790016880803d0022000c0028007138e00744da875311c22b24554933511be2a7c00083090ed62e949f283dd21e2088c5728ba1006639bc4fe4007800a19ec0008721002e00843a940058cf600f4008800300020c240038921003a26d43aa88e111be2aa45648827153e00ac747852f00121dbc3b5852d228201641a093e5094a009c3d58d190d7621c43fd8aef000900ae0158000800f19ec01e801100061c8400d8045116e23845548ac9136a1dbc3b582230d8e0024297852d201a01642528fa1000e3bbc146895a808b0044170875311c22aa456492b9136900f600889b5077600263a988e115921dac00083090ea62e9462388e104461294004402b8c2e2892014c051015630a2010c01f11bd00465b080b9242a0854001802100220072010ce1d242a19ec3aa88df0a2e007e4e380db1405004600083490169000e03e8b61002200a4022800314422eec4708827003e00f435486bf0d822b3c02d80451369007e02280110052000c5dd8a2100561b0452f802111c22aa446f8a9f1592004494889b5138e4cd42f181bb0609000e0228029000600042568499003e00f435486c10022030c4da804b0ea9007e0008003095a008400f80e1016602148e140458052000c000846300561aa404489fa8057007c4fe402980061a944ec81a520ae196402b84090bed000e00f80028043000400f8029004201140278011009200aa027c0a10002004400f802900420114747851703d61afc354804914421d544708827159e088c02f404980920082022c04500cd00865b085171d1e008400f887d025e19ec00880a103d61ae435f86c11316256451182cd00972e94470882700b5008628b80290ab2007c00082e3024a011483081b7012609740bf80211602032c73980570a9e138c26d89b520fe2e72014c011003e0284027806f00c600a45108bbb18522384564882700961dbc35f86a90d82017e4da805b81422acc07f80270f8a21c43ee895500bd00a602480630052007c3a98b6111c2237c474814d1592209c59988a500b5018e070806280df00a40008063074a0dd47a78cb12081018e0088a030052278c4e38c1d1319013e008804f12362884031875711c22b24037876f066a3fdc2c540638022007c027891b1442051202dc0010612271c3b58b2501ee1dbc2e280f90ff6088c2bf849f0f5500a6008801f0002016c0148a2100c6280c04f81390ead018e02d80110052288428b8e8f00020c243ab8c29136a2b3c47088df00c6088c5548a9f0a5e14b42af80ff094a0de41a2402980b6))) (q (ReplayFast.packedGroup 5 0xc0008309123203dc48e400d801a00140008015002e003c1dd800306122d844da928701ae2b3c8a090f0801b001400a80170eaa23a43f888e115922aa400380e10776003c00680df0002012c1ca800306122d8435286c1159e43c402a81d101fa03fc3e7891712a202b40088521199900560028001197e001c1ca8f09001e089455e834901c2005434983e902060c8c2c540158a2e000c0028001197e001c01580511a6a2af406880e10eaa238441389c7164a278a007c001000e0e547848abd0692001400180730c02003c6838ff7054210d464f82270f3600ec13c92a70c06186c00a86eb23e1003e003807300020e547848abd01c20014001800f020604c465e86eb0646002c0ef825b041a01a421a400f86920fa4953827f044e0a840388d2c800f01f40078007000a000c00e80178006000465f804b1a69003e00382c7000a000c0008019000e005c007852b000a000c0008cbf02ae34d413680290081005e0028017058e001400180010033071405581a524be3f0419a842f19c63bd200bc001058e000c1a48cbf165234d41c78e8f22a605840148f6525ba089a007c007000a000c00080331a6a04cc0e2400d808a26e2003c75511be2a7c00280030002001c006800f14064bec909801706d634644e383490bb228d40718e1d08920a0a00bc00f001a001c3aa88df153e2384564800106124bec68c83bb0042145c4da876f0ed6450406b90f0801f280c006875511be2a7c00280010036003c0c18001000a003400d800f000e1d5446f8b330006006406f88e115922aa418483bb006226d43b7876b04460742007c2832396082400781b9002e32fc7df8fdc803719ec00680070eaa23ac3db88df153e2384002863d1d1e006c94885df0bba145c00f8ac9155226444dc900d0ede1dac0be852c803f037c4c680e9223a346485787c280373a3c3aa88e115922aa400083090776145c4da876f0ed6088c0e18044802f1b4c28c400d800e003400b8a030eaa238429588df1592012c54f89c7131a27f48068ae52276328488e8ffb0f85005e5018007001a005c4e389b50eaa237c54f84d6802f280c4da8005001a005c33d875511be23844138003131a24844e380251c39005e0008cbf00510036003826d140600142958017001200343aa4017800600041a48cbf05be3f447e7906f008d003646f8a9f25f648344c688e71892238456489fb13fa33841df928a8013000c0008517001a1b4c5128fbf20de472c15a8cc2800f0024003801714061d5447088df16662a7c5648074801319ec00387550e42237c00f801a800f00240038a028027000c0a4837700f6004c1e640078e42) (q (ReplayFast.packedGroup 4 0x3c008c0d508c1003e0068003001222dc4708ac918090026005800701c20014001800100120c6400786d31f7e497c50b90831d55003e1d280231e521e5c16287cf00ca014a005c00f0002001c0088051001a000c45b88e115920384002801708c2005403881a500260ea41d38a63216a4114005832302ba3a7401785010c55002e038844d00d2002c75a4013802200340098001000e014428b8005000622dc4708ac9002e005401080e10156239c4c680e9034a118403888df16663124579832b065a4cb406889c71cba3d744fe81bf0bae3fec3d28a2d047600648e3802f085e445c35285ef13f50066678844c802f0cd43b686a508d5003e0008007002201440068003002622dc47488a511be2ccc47088270a2e02ac00780e0802700040028033002600560008005000e0144001813d005a0384230815f00e2068400a841d0af6013200ac0e106560cb4106804d006e002a009c00500023efc21786dd127100460068007000a000c0008011007a11840388039220e3b3c01781a7040200b411c81e10085004601c8fbe801f07dc0ad8ffb01be03a43d587fb001e00446a48003180e0372008c00701c21d4c470882711be2ccc47488a5000602ac06f815b01d23fec3f887ab0ff6003c3e088eb0f6e00144a989c3002605542778bc2801f) (ReplayFast.packedGroup 1 0x11e01f400680030002001c00480510156002c002875911c22aa45d380108013002c00680050006002445b88e11552)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  intro h44 h46 h51 h52 h58 h59 h61 h64 h90 h105 h115 h122 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u26 := (R u90 Z1269 90)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1039,(R (R Z4156 u51 51) u115 115),Z1039,Z1039⟩,(R u105 (R u65 Z1675 65) 105),Z2427⟩,⟨⟨Z490,Z3712,Z490,Z490⟩,Z1207,(R Z1874 u5 5),Z2707⟩,⟨⟨(R Z656 u46 46),Z3881,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1419,Z2039,Z2820⟩,⟨⟨(R u1 Z808 1),Z4090,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1546,(R (R (R Z2299 u41 41) u46 46) u61 61),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3519,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1076 6),Z1721,Z2476⟩,⟨⟨Z527,Z3760,Z527,Z527⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u6 Z1918 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z695 7),(R (R Z4026 u51 51) u115 115),(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1454 u61 61),(R u121 (R u105 Z2104 105) 121),Z2859⟩,⟨⟨(R u90 Z880 90),Z4106,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1571,Z2360,Z3318⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3610,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1118 7),Z1757,Z2551⟩,⟨⟨Z568,Z3823,Z568,Z568⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1965 7),Z2768⟩,⟨⟨(R u71 Z730 71),Z4043,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1496,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z2906 u128 128)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4123,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1590,Z2381,Z3372⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z3651,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,(R u71 Z1156 71),Z1833,Z2686⟩,⟨⟨Z612,Z3859,Z612,Z612⟩,(R u90 Z1403 90),(R u71 Z2002 71),Z2793⟩,⟨⟨Z772,Z4074,Z772,Z772⟩,Z1522,Z2260,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z995,Z4140,Z995,Z995⟩,Z1630,Z2399,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1048,Z4160,Z1048,Z1048⟩,Z1693,Z2434⟩,⟨⟨Z501,Z3718,Z501,Z501⟩,(R Z1215 u72 72),Z1883,Z2719⟩,⟨⟨(R u70 Z668 70),Z3885,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,Z2048,Z2834⟩,⟨⟨(R u65 Z830 65),Z4094,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1552,Z2306,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3572,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),Z1730,(R Z2484 u128 128)⟩,⟨⟨Z538,Z3764,Z538,Z538⟩,Z1336,(R u70 Z1938 70),Z2755⟩,⟨⟨(R u7 Z703 7),Z4030,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,(R u105 Z2112 105),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z894 u66 66),Z4111,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1576,Z2366,Z3323⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3616,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1127 7),Z1774,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z576,Z3827,Z576,Z576⟩,Z1380,(R u7 Z1973 7),Z2780⟩,⟨⟨Z745,Z4047,Z745,Z745⟩,(R u90 Z1508 90),Z2203,(R Z2910 u128 128)⟩,⟨⟨Z951,Z4127,Z951,Z951⟩,Z1601,Z2385,Z3378⟩⟩,⟨⟨⟨(R u90 Z457 90),Z3663,(R u90 Z457 90),(R u90 Z457 90)⟩,Z1170,Z1842,Z2690⟩,⟨⟨Z622,Z3863,Z622,Z622⟩,Z1407,Z2011,Z2800⟩,⟨⟨Z781,Z4078,Z781,Z781⟩,Z1531,Z2264,Z3158⟩,⟨⟨Z1002,Z4144,Z1002,Z1002⟩,(R Z1637 u128 128),Z2411,Z3427⟩⟩⟩,⟨⟨⟨⟨Z141,Z3500,Z141,Z141⟩,⟨(R Z1055 u69 69),Z4164,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1701,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z507,Z3733,Z507,Z507⟩,(R u57 Z1234 57),Z1892,(R Z2725 u61 61)⟩,⟨⟨(R u70 Z676 70),Z4018,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1436,(R Z2059 u72 72),Z2841⟩,⟨⟨Z852,Z4098,Z852,Z852⟩,Z1562,(R u105 Z2313 105),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3579,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1099 70),(R Z1741 u66 66),(R u57 Z2493 57)⟩,⟨⟨(R Z552 u44 44),Z3778,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1346 u59 59),(R u70 Z1946 70),Z2759⟩,⟨⟨(R u71 Z714 71),Z4035,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2888⟩,⟨⟨Z903,Z4115,Z903,Z903⟩,Z1582,Z2371,Z3333⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3620,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),(R (R Z1798 u67 67) u115 115),Z2583⟩,⟨⟨Z580,Z3831,Z580,Z580⟩,Z1384,(R u7 Z1978 7),Z2784⟩,⟨⟨Z752,Z4066,Z752,Z752⟩,(R u90 Z1512 90),Z2250,Z3052⟩,⟨⟨Z978,Z4131,Z978,Z978⟩,(R Z1612 u64 64),Z2389,Z3385⟩⟩,⟨⟨⟨(R u90 Z466 90),Z3670,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1178,Z1848,(R Z2694 u115 115)⟩,⟨⟨(R Z631 u69 69),Z3873,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1411,Z2022,Z2804⟩,⟨⟨(R Z789 u72 72),Z4082,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1537,Z2268,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z1013,Z4148,Z1013,Z1013⟩,(R u1 Z1644 1),Z2415,Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3509,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1065 6),(R Z1715 u2 2),Z2468⟩,⟨⟨(R Z521 u67 67),Z3756,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u90 Z1312 90),Z1905,Z2742⟩,⟨⟨Z686,Z4022,Z686,Z686⟩,Z1449,(R u121 (R u105 Z2096 105) 121),(R Z2854 u115 115)⟩,⟨⟨(R u90 Z873 90),Z4102,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1566,(R Z2326 u125 125),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3593,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,(R Z1745 u66 66),(R u57 Z2506 57)⟩,⟨⟨Z559,Z3801,Z559,Z559⟩,Z1356,(R u70 Z1951 70),Z2764⟩,⟨⟨(R u71 Z723 71),Z4039,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1484,Z2161,Z2897⟩,⟨⟨Z925,Z4119,Z925,Z925⟩,Z1586,Z2377,Z3341⟩⟩,⟨⟨⟨Z425,Z3641,Z425,Z425⟩,(R u71 Z1150 71),(R (R Z1824 u44 44) u52 52),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3839,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1394,(R u71 Z1994 71),Z2788⟩,⟨⟨(R Z761 u8 8),Z4070,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1517,Z2256,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z986,Z4136,Z986,Z986⟩,Z1621,Z2394,Z3412⟩⟩,⟨⟨⟨Z478,Z3696,Z478,Z478⟩,Z1198,Z1852,(R Z2698 u115 115)⟩,⟨⟨(R u6 Z641 6),Z3877,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u90 Z1415 90),(R Z2033 u8 8),Z2809⟩,⟨⟨(R u1 Z795 1),Z4086,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1541,Z2272,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z1027 u5 5),Z4152,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1656 1),Z2420,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1041,(R (R Z4157 u51 51) u115 115),Z1041,Z1041⟩,(R u65 Z1679 65),Z2430⟩,⟨⟨Z493,Z3713,Z493,Z493⟩,(R Z1210 u72 72),(R Z1875 u5 5),Z2710⟩,⟨⟨(R u70 Z661 70),Z3882,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1420,Z2042,Z2821⟩,⟨⟨(R u1 Z811 1),Z4091,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1547,(R (R (R Z2301 u41 41) u46 46) u61 61),Z3211⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3522,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1077 6),Z1722,Z2479⟩,⟨⟨Z528,Z3761,Z528,Z528⟩,(R (R u90 Z1321 90) u122 122),(R u6 Z1921 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4027,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,(R u121 (R u105 Z2106 105) 121),Z2862⟩,⟨⟨(R u90 Z882 90),(R (R Z4107 u51 51) u115 115),(R u90 Z882 90),(R u90 Z882 90)⟩,Z1572,Z2361,Z3319⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3613,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1120 7),(R (R Z1769 u3 3) u51 51),Z2560⟩,⟨⟨Z569,Z3824,Z569,Z569⟩,(R Z1373 u123 123),(R u7 Z1967 7),Z2770⟩,⟨⟨(R u71 Z732 71),Z4044,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1497,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z2907 u128 128)⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4124,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1592,Z2382,Z3373⟩⟩,⟨⟨⟨(R u90 Z450 90),Z3654,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1158,Z1837,Z2687⟩,⟨⟨Z616,Z3860,Z616,Z616⟩,(R u90 Z1404 90),(R u71 Z2003 71),Z2794⟩,⟨⟨Z775,Z4075,Z775,Z775⟩,Z1523,Z2261,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z998,(R (R Z4141 u51 51) u115 115),Z998,Z998⟩,Z1634,Z2401,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1051 u69 69),Z4161,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1695,Z2435⟩,⟨⟨Z503,Z3719,Z503,Z503⟩,(R u57 Z1229 57),Z1884,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3886,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,Z2049,Z2835⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4095,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1553,(R u105 Z2307 105),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3574,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),Z1731,(R Z2485 u128 128)⟩,⟨⟨(R Z549 u44 44),Z3774,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1339,(R u70 Z1940 70),Z2756⟩,⟨⟨(R u7 Z704 7),Z4031,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1476 u89 89) u125 125),Z2117,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z898,Z4112,Z898,Z898⟩,Z1578,Z2367,Z3327⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3617,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),Z1777,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z577,Z3828,Z577,Z577⟩,Z1381,(R u7 Z1974 7),Z2781⟩,⟨⟨Z746,Z4063,Z746,Z746⟩,Z1509,(R u105 Z2207 105),(R Z2911 u128 128)⟩,⟨⟨Z972,Z4128,Z972,Z972⟩,(R Z1609 u64 64),Z2386,Z3380⟩⟩,⟨⟨⟨(R u90 Z459 90),Z3665,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1172,Z1844,Z2691⟩,⟨⟨Z625,Z3864,Z625,Z625⟩,Z1408,Z2016,Z2801⟩,⟨⟨Z784,Z4079,Z784,Z784⟩,Z1534,Z2265,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z1003,Z4145,Z1003,Z1003⟩,(R Z1638 u128 128),Z2412,Z3430⟩⟩⟩,⟨⟨⟨⟨Z161,Z3501,Z161,Z161⟩,⟨Z1057,Z4165,Z1057,Z1057⟩,Z1704,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z510,Z3735,Z510,Z510⟩,(R u57 Z1235 57),Z1895,Z2729⟩,⟨⟨(R u70 Z677 70),Z4019,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1439,(R Z2060 u72 72),Z2846⟩,⟨⟨Z858,Z4099,Z858,Z858⟩,Z1563,(R u105 Z2315 105),Z3257⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3582,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1100 70),(R Z1742 u66 66),(R u57 Z2496 57)⟩,⟨⟨(R Z553 u44 44),Z3780,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1347 u59 59),(R u70 Z1947 70),Z2760⟩,⟨⟨(R u71 Z717 71),Z4036,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2142 u41 41) u46 46) u58 58),Z2891⟩,⟨⟨Z909,Z4116,Z909,Z909⟩,Z1583,Z2372,Z3335⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3632,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u71 Z1144 71),Z1799,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z590,Z3833,Z590,Z590⟩,Z1385,(R u71 Z1988 71),Z2785⟩,⟨⟨Z755,Z4067,Z755,Z755⟩,(R u90 Z1513 90),Z2252,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z979,Z4132,Z979,Z979⟩,(R Z1613 u64 64),Z2390,Z3386⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3689,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1181,Z1849,(R Z2695 u115 115)⟩,⟨⟨Z633,Z3874,Z633,Z633⟩,(R u90 Z1412 90),Z2023,Z2805⟩,⟨⟨(R Z790 u72 72),Z4083,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1538,Z2269,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z1019,Z4149,Z1019,Z1019⟩,(R u1 Z1647 1),Z2416,Z3439⟩⟩⟩,⟨⟨⟨⟨Z187,Z3510,Z187,Z187⟩,(R u6 Z1069 6),(R Z1716 u2 2),Z2470⟩,⟨⟨(R Z522 u67 67),Z3757,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u6 Z1909 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4023,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),(R u121 (R u105 Z2098 105) 121),(R Z2855 u115 115)⟩,⟨⟨Z875,Z4103,Z875,Z875⟩,Z1567,Z2357,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3596,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,Z1746,(R Z2511 u51 51)⟩,⟨⟨Z564,Z3803,Z564,Z564⟩,Z1365,Z1952,Z2765⟩,⟨⟨(R u71 Z726 71),Z4040,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,(R Z2169 u122 122),Z2898⟩,⟨⟨Z926,Z4120,Z926,Z926⟩,Z1587,Z2378,Z3351⟩⟩,⟨⟨⟨Z428,Z3642,Z428,Z428⟩,(R u71 Z1152 71),(R (R Z1825 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3840,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1395,(R u71 Z1997 71),Z2790⟩,⟨⟨(R Z763 u8 8),(R (R Z4071 u51 51) u115 115),(R Z763 u8 8),(R Z763 u8 8)⟩,(R u90 Z1518 90),Z2257,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z990,Z4137,Z990,Z990⟩,Z1624,Z2395,Z3413⟩⟩,⟨⟨⟨Z480,Z3707,Z480,Z480⟩,Z1200,Z1860,Z2700⟩,⟨⟨(R u6 Z644 6),Z3878,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u90 Z1416 90),(R Z2034 u8 8),Z2810⟩,⟨⟨(R u1 Z798 1),Z4087,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1543,Z2273,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z1032,(R (R Z4153 u51 51) u115 115),Z1032,Z1032⟩,(R u1 Z1659 1),Z2422,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1043,Z4158,Z1043,Z1043⟩,(R u105 (R u65 Z1681 65) 105),Z2432⟩,⟨⟨(R Z495 u3 3),Z3715,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1212 u72 72),Z1880,Z2712⟩,⟨⟨(R u70 Z664 70),Z3883,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,Z2043,(R Z2829 u51 51)⟩,⟨⟨(R u65 Z821 65),Z4092,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,(R (R Z2302 u41 41) u61 61),Z3231⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3524,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1086 70),Z1725,(R Z2482 u128 128)⟩,⟨⟨Z529,Z3762,Z529,Z529⟩,Z1322,(R u6 Z1924 6),Z2753⟩,⟨⟨(R u7 Z700 7),Z4028,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R u121 (R u105 Z2107 105) 121),Z2875⟩,⟨⟨(R u90 Z886 90),Z4108,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1573,Z2363,Z3320⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3614,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1124 7),(R (R Z1772 u3 3) u51 51),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z570,Z3825,Z570,Z570⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1968 7),Z2771⟩,⟨⟨Z735,Z4045,Z735,Z735⟩,(R Z1502 u26 26),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2908⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4125,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1593,Z2383,Z3375⟩⟩,⟨⟨⟨Z451,Z3656,Z451,Z451⟩,Z1163,Z1839,Z2688⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,(R u90 Z1405 90),(R u71 Z2004 71),Z2796⟩,⟨⟨Z777,Z4076,Z777,Z777⟩,(R u90 Z1525 90),Z2262,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z999,Z4142,Z999,Z999⟩,(R Z1635 u128 128),Z2404,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3491,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1053 u69 69),Z4162,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,Z2444⟩,⟨⟨Z504,Z3722,Z504,Z504⟩,(R u57 Z1231 57),Z1886,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z673 70),Z4015,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1433,Z2051,Z2836⟩,⟨⟨Z845,(R (R Z4096 u51 51) u115 115),Z845,Z845⟩,Z1555,(R u105 Z2309 105),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3575,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),Z1733,(R Z2486 u128 128)⟩,⟨⟨(R Z550 u44 44),Z3775,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1344 u59 59),(R u70 Z1941 70),Z2757⟩,⟨⟨(R u7 Z706 7),Z4033,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z899,Z4113,Z899,Z899⟩,Z1579,Z2368,Z3328⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3618,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),(R (R Z1795 u67 67) u115 115),Z2579⟩,⟨⟨Z578,Z3829,Z578,Z578⟩,Z1382,(R u7 Z1976 7),Z2782⟩,⟨⟨Z749,Z4064,Z749,Z749⟩,Z1510,(R u105 Z2209 105),(R u57 Z2927 57)⟩,⟨⟨(R Z976 u52 52),Z4129,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1610 u64 64),Z2387,Z3382⟩⟩,⟨⟨⟨Z460,Z3666,Z460,Z460⟩,Z1174,Z1846,Z2692⟩,⟨⟨(R Z627 u69 69),Z3866,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,Z2017,Z2802⟩,⟨⟨(R Z786 u72 72),Z4080,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1535,Z2266,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z1004,Z4146,Z1004,Z1004⟩,(R Z1639 u128 128),Z2413,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3505,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1060 6),Z4166,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1707,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z516,Z3737,Z516,Z516⟩,(R Z1237 u26 26),(R Z1900 u69 69),Z2730⟩,⟨⟨(R u70 Z679 70),Z4020,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1440,(R Z2061 u72 72),Z2847⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z4100,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,Z1564,Z2317,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3586,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1102 70),(R Z1743 u66 66),(R u57 Z2497 57)⟩,⟨⟨Z554,Z3782,Z554,Z554⟩,Z1353,(R u70 Z1949 70),Z2761⟩,⟨⟨(R u71 Z720 71),Z4037,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2892⟩,⟨⟨(R (R Z921 u3 3) u51 51),(R (R Z4117 u51 51) u115 115),(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1584,Z2374,Z3337⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3633,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u71 Z1146 71),Z1800,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z596,Z3835,Z596,Z596⟩,Z1392,(R u71 Z1991 71),Z2786⟩,⟨⟨Z758,Z4068,Z758,Z758⟩,(R u90 Z1514 90),Z2254,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z980,Z4133,Z980,Z980⟩,Z1616,Z2392,Z3388⟩⟩,⟨⟨⟨Z474,Z3690,Z474,Z474⟩,Z1194,Z1850,(R Z2696 u115 115)⟩,⟨⟨(R u6 Z635 6),Z3875,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u90 Z1413 90),Z2025,Z2806⟩,⟨⟨(R Z791 u72 72),(R (R Z4084 u51 51) u115 115),(R Z791 u72 72),(R Z791 u72 72)⟩,Z1539,Z2270,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z1022,Z4150,Z1022,Z1022⟩,(R u1 Z1650 1),Z2418,Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3512,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1073 6),(R Z1718 u2 2),Z2472⟩,⟨⟨(R Z524 u67 67),Z3758,(R Z524 u67 67),(R Z524 u67 67)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u6 Z1912 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4024,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),(R u121 (R u105 Z2100 105) 121),(R Z2857 u115 115)⟩,⟨⟨(R u90 Z876 90),Z4104,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1569,Z2358,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3599,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1113 7),Z1748,Z2541⟩,⟨⟨Z565,Z3806,Z565,Z565⟩,(R (R Z1370 u89 89) u123 123),Z1958,Z2766⟩,⟨⟨(R u71 Z727 71),Z4041,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,Z2170,Z2901⟩,⟨⟨Z929,Z4121,Z929,Z929⟩,Z1588,Z2379,Z3352⟩⟩,⟨⟨⟨Z434,Z3644,Z434,Z434⟩,(R u71 Z1153 71),Z1828,Z2684⟩,⟨⟨Z609,Z3854,Z609,Z609⟩,(R Z1396 u26 26),(R u71 Z1999 71),Z2791⟩,⟨⟨Z769,Z4072,Z769,Z769⟩,(R u90 Z1519 90),Z2258,Z3098⟩,⟨⟨Z992,Z4138,Z992,Z992⟩,Z1625,Z2396,Z3415⟩⟩,⟨⟨⟨Z481,Z3708,Z481,Z481⟩,Z1202,Z1866,Z2703⟩,⟨⟨(R u6 Z647 6),Z3879,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1417 90),(R Z2035 u8 8),Z2814⟩,⟨⟨(R u1 Z800 1),Z4088,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1544,Z2276,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z1035,(R (R Z4154 u51 51) u115 115),Z1035,Z1035⟩,(R u65 Z1670 65),Z2424,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3473,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1045,Z4159,Z1045,Z1045⟩,(R u105 (R u65 Z1684 65) 105),Z2433⟩,⟨⟨(R Z496 u3 3),Z3716,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1213 u72 72),Z1881,Z2713⟩,⟨⟨(R u70 Z667 70),Z3884,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1426,Z2045,(R Z2832 u51 51)⟩,⟨⟨(R u65 Z824 65),Z4093,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,Z2304,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3557,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1089 70),Z1727,Z2483⟩,⟨⟨Z532,Z3763,Z532,Z532⟩,Z1334,(R u70 Z1935 70),Z2754⟩,⟨⟨(R u7 Z701 7),Z4029,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,(R u121 (R u105 Z2109 105) 121),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u90 Z889 90),Z4109,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1575,Z2365,Z3321⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3615,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),Z1773,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z574,Z3826,Z574,Z574⟩,Z1375,(R u7 Z1971 7),Z2776⟩,⟨⟨Z739,Z4046,Z739,Z739⟩,(R Z1506 u26 26),(R u105 Z2200 105),(R Z2909 u128 128)⟩,⟨⟨(R (R Z950 u67 67) u115 115),(R (R Z4126 u51 51) u115 115),(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1599,Z2384,Z3376⟩⟩,⟨⟨⟨(R u90 Z453 90),Z3661,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1168,Z1841,Z2689⟩,⟨⟨Z619,Z3862,Z619,Z619⟩,Z1406,Z2005,Z2797⟩,⟨⟨Z778,Z4077,Z778,Z778⟩,(R u90 Z1526 90),Z2263,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z1001,Z4143,Z1001,Z1001⟩,(R Z1636 u128 128),Z2410,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3495,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1054 u69 69),Z4163,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1698,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z506,Z3724,Z506,Z506⟩,(R u57 Z1232 57),Z1890,(R Z2724 u61 61)⟩,⟨⟨(R u70 Z674 70),Z4017,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1434,Z2054,Z2840⟩,⟨⟨Z849,Z4097,Z849,Z849⟩,Z1561,Z2311,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3578,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1097 70),Z1736,(R Z2487 u128 128)⟩,⟨⟨(R Z551 u44 44),Z3776,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1345 u59 59),(R u70 Z1944 70),Z2758⟩,⟨⟨Z709,Z4034,Z709,Z709⟩,(R Z1478 u125 125),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z2886⟩,⟨⟨Z900,Z4114,Z900,Z900⟩,Z1581,Z2369,Z3331⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3619,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u71 Z1139 71),(R (R Z1796 u67 67) u115 115),Z2580⟩,⟨⟨Z579,Z3830,Z579,Z579⟩,Z1383,(R u7 Z1977 7),Z2783⟩,⟨⟨Z751,Z4065,Z751,Z751⟩,Z1511,(R Z2221 u123 123),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z977 u52 52),Z4130,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1611 u64 64),Z2388,Z3384⟩⟩,⟨⟨⟨(R u90 Z463 90),Z3668,(R u90 Z463 90),(R u90 Z463 90)⟩,Z1176,Z1847,Z2693⟩,⟨⟨(R Z628 u69 69),Z3868,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1410,Z2019,Z2803⟩,⟨⟨(R Z787 u72 72),Z4081,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1536,Z2267,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z1008,(R (R Z4147 u51 51) u115 115),Z1008,Z1008⟩,Z1640,Z2414,Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3508,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1063 6),Z4167,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1710,Z2463⟩,⟨⟨Z519,Z3741,Z519,Z519⟩,(R u90 Z1306 90),(R Z1901 u69 69),Z2736⟩,⟨⟨Z682,Z4021,Z682,Z682⟩,Z1445,(R u121 (R u105 Z2093 105) 121),(R Z2853 u115 115)⟩,⟨⟨(R (R Z870 u2 2) u26 26),Z4101,(R (R Z870 u2 2) u26 26),(R (R Z870 u2 2) u26 26)⟩,Z1565,(R u105 Z2320 105),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3591,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),(R Z1744 u66 66),(R u57 Z2505 57)⟩,⟨⟨Z557,Z3783,Z557,Z557⟩,Z1354,(R u70 Z1950 70),Z2762⟩,⟨⟨(R u71 Z721 71),Z4038,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,(R u105 Z2150 105),Z2895⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z4118,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1585,Z2376,Z3339⟩⟩,⟨⟨⟨Z421,Z3635,Z421,Z421⟩,(R u71 Z1148 71),(R (R Z1820 u44 44) u52 52),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z599,Z3837,Z599,Z599⟩,Z1393,(R u71 Z1993 71),Z2787⟩,⟨⟨(R Z760 u8 8),Z4069,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1516,Z2255,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z981,(R (R Z4134 u51 51) u115 115),Z981,Z981⟩,Z1619,Z2393,Z3390⟩⟩,⟨⟨⟨Z477,Z3691,Z477,Z477⟩,Z1196,Z1851,(R Z2697 u115 115)⟩,⟨⟨(R u6 Z638 6),Z3876,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u90 Z1414 90),Z2028,Z2808⟩,⟨⟨Z792,Z4085,Z792,Z792⟩,Z1540,Z2271,Z3204⟩,⟨⟨(R Z1025 u5 5),Z4151,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1653 1),Z2419,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3517,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),Z1720,Z2474⟩,⟨⟨(R Z526 u67 67),Z3759,(R Z526 u67 67),(R Z526 u67 67)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u6 Z1915 6),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z694 7),Z4025,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u61 61),(R u121 (R u105 Z2102 105) 121),(R Z2858 u115 115)⟩,⟨⟨Z878,Z4105,Z878,Z878⟩,Z1570,Z2359,Z3317⟩⟩,⟨⟨⟨Z368,Z3602,Z368,Z368⟩,(R u7 Z1116 7),Z1751,Z2547⟩,⟨⟨Z566,Z3817,Z566,Z566⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1962 7),Z2767⟩,⟨⟨(R u71 Z729 71),(R (R Z4042 u51 51) u115 115),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,Z2188,Z2904⟩,⟨⟨Z935,Z4122,Z935,Z935⟩,Z1589,Z2380,Z3353⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3645,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u71 Z1155 71),Z1831,Z2685⟩,⟨⟨Z610,Z3858,Z610,Z610⟩,(R u90 Z1402 90),(R u71 Z2000 71),Z2792⟩,⟨⟨Z771,Z4073,Z771,Z771⟩,(R u90 Z1520 90),Z2259,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z993,Z4139,Z993,Z993⟩,Z1627,Z2398,Z3417⟩⟩,⟨⟨⟨Z484,Z3710,Z484,Z484⟩,Z1204,Z1869,Z2706⟩,⟨⟨(R u6 Z650 6),Z3880,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1418,Z2038,Z2815⟩,⟨⟨(R u1 Z804 1),Z4089,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1545,(R (R (R Z2297 u41 41) u46 46) u61 61),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z1037,(R (R Z4155 u51 51) u115 115),Z1037,Z1037⟩,(R u65 Z1673 65),Z2425,Z3467⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
