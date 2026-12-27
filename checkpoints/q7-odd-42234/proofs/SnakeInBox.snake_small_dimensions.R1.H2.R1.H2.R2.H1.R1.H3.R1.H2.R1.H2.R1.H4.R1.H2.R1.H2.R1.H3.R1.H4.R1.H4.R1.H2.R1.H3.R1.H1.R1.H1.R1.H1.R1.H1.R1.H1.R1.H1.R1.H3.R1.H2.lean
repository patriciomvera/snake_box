import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1851570) (lf 286739) (lf 286739)) (node (lf 10920724719606218145800) (lf 3539321) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11806208975238779502624) (lf 16980287693)) (node (node (lf 117110136283283) (lf 9482770504547611443392) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 1638472) (lf 12819243183) (lf 12819243183)) (lf 1026937276964864197) (lf 15369789635)) (node (node (lf 2214830101) (lf 3162411) (lf 2214830101) (lf 2214830101)) (node (lf 103916265447573) (lf 131956428636256) (lf 103916265447573) (lf 103916265447573)) (lf 7315529805) (lf 61030211084387)) (node (node (lf 3422904355) (lf 3375445) (lf 3422904355) (lf 3422904355)) (lf 35738221977645) (lf 186922681647124) (lf 1957999))) (node (node (node (lf 13423149193) (lf 208915598770236) (lf 13423149193) (lf 13423149193)) (node (lf 10994520702001000833058) (lf 3539327) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197695649) (lf 17114603743)) (node (node (lf 118208171532435) (lf 3383707) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446953) (lf 125356808634426) (lf 62126769446953) (lf 62126769446953)) (lf 118211393167559) (lf 1603340847750348836)) (node (node (lf 2214846487) (lf 3506485) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023593) (lf 136355146301546) (lf 66524816023593) (lf 66524816023593)) (lf 7449747535) (lf 1071986469458690250)) (node (node (lf 55528894275619) (lf 3440993) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 12617996332616565440534) (lf 69826438291503))) (node (node (node (lf 1204243) (lf 141304358887647) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 53332689952801)) (node (node (lf 88520954929289) (lf 3490067) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080961229026328744) (lf 138551351017536) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1477224663142154308) (lf 15504007367)) (node (node (lf 14966579355) (lf 3473729) (lf 14966579355) (lf 14966579355)) (lf 1116994424494424216) (lf 8781650092566125297862) (lf 62129722662989)) (node (node (lf 125906229469349) (lf 3506535) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 136903762043033) (lf 140203773452495))) (node (node (node (lf 1220629) (lf 141304358904033) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 1474612) (lf 15906218149) (lf 15906218149)) (lf 11953868503918762827842) (lf 17248821409)) (node (node (lf 32437673631771) (lf 3359007) (lf 32437673631771) (lf 32437673631771)) (node (lf 837768498751226002) (lf 128657088397396) (lf 837768498751226002) (lf 837768498751226002)) (lf 1486230763086635074) (lf 16175112393)) (node (node (lf 106113677910169) (lf 3408201) (lf 106113677910169) (lf 106113677910169)) (lf 102816351084699) (lf 132505178579145) (lf 130307900350637)) (node (node (lf 127005338427555) (lf 3441009) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 1827019) (lf 16175194349)))) (node (node (node (node (lf 1335443) (lf 25233924152) (lf 1335443) (lf 1335443)) (node (lf 11342766217) (lf 3391869) (lf 11342766217) (lf 11342766217)) (lf 106115691421857) (lf 53332690001999)) (node (node (lf 810733705035423890) (lf 3195139) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040452267) (lf 1867876) (lf 16040452267) (lf 16040452267)) (lf 47834058006599) (lf 15504007331)) (node (node (lf 10805813403) (lf 3309867) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163571348) (lf 126459138850916) (lf 846777897163571348) (lf 846777897163571348)) (lf 13758980293) (lf 13355938164705535475754)) (node (node (lf 11476967587) (lf 3490133) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 14564368581) (lf 62129856929839))) (node (node (node (lf 147339658756124) (lf 141304224653501) (lf 147339658756124) (lf 147339658756124)) (node (lf 129204361732267) (lf 102264782405656) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595480224) (lf 123710025162911)) (node (node (lf 117658348609682) (lf 3178765) (lf 117658348609682) (lf 117658348609682)) (node (lf 11216124835161333661736) (lf 136351925076026) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 127007486173379) (lf 15906676933)) (node (node (lf 4228112411) (lf 3440955) (lf 4228112411) (lf 4228112411)) (node (lf 106115288703129) (lf 138554572243056) (lf 106115288703129) (lf 106115288703129)) (lf 7449731143) (lf 1071985919098699946)) (node (node (lf 55528894341157) (lf 3539297) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138589) (lf 999917878962077846) (lf 132507192090831))) (node (node (node (lf 5570207763) (lf 140754603065566) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 105564391079976) (lf 7315267629) (lf 7315267629)) (lf 15235342531) (lf 1585320401457250336)) (node (node (lf 119307817394325) (lf 3227925) (lf 119307817394325) (lf 119307817394325)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (lf 13490512069) (lf 1071983720075411622)) (node (node (lf 8191210140627843104918) (lf 3391811) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576115755) (lf 53331750395977) (lf 68726792429645)) (node (node (lf 1026919682362613922) (lf 3441003) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 69823350956079) (lf 119311307448473) (lf 8855513644349823500462))) (node (node (node (lf 46731190509587) (lf 141304224751841) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719403) (lf 116560312827956) (lf 3288719403) (lf 3288719403)) (lf 125907571876035) (lf 6913040483)) (node (node (lf 10671595675) (lf 3359011) (lf 10671595675) (lf 10671595675)) (node (lf 29140480991253) (lf 139652204838996) (lf 29140480991253) (lf 29140480991253)) (lf 13758980291) (lf 15369576617)) (node (node (lf 123708011454621) (lf 3539273) (lf 123708011454621) (lf 123708011454621)) (lf 846779546229620890) (lf 1080978823360118984) (lf 132507057823949)) (node (node (lf 126455515504802) (lf 3359091) (lf 126455515504802) (lf 126455515504802)) (lf 9371810785588751483038) (lf 14899822746) (lf 17248952557)))) (node (node (node (node (lf 1122313) (lf 17249018041) (lf 1122313) (lf 1122313)) (node (lf 12416589993) (lf 3506557) (lf 12416589993) (lf 12416589993)) (lf 141300197744825) (lf 69825498701855)) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 2031736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687883331) (lf 1876069)) (node (node (lf 10805813397) (lf 3309873) (lf 10805813397) (lf 10805813397)) (node (lf 1515577) (lf 138553766936676) (lf 1515577) (lf 1515577)) (lf 1712333) (lf 13355938164155175485482)) (node (node (lf 12013854883) (lf 3473751) (lf 12013854883) (lf 12013854883)) (lf 95509714830349899919622172) (lf 118761551593620) (lf 69826572574799))) (node (node (node (lf 13691617436) (lf 2089087) (lf 13691617436) (lf 13691617436)) (node (lf 102816082649251) (lf 117657945423896) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 17114587351)) (node (node (lf 18143619751945) (lf 3293453) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783081) (lf 116561118134336) (lf 106114751783081) (lf 106114751783081)) (lf 1035941177416278210) (lf 1892455)) (node (node (lf 6375858207) (lf 3277117) (lf 6375858207) (lf 6375858207)) (node (lf 136901614280857) (lf 139654889193596) (lf 136901614280857) (lf 136901614280857)) (lf 14966989007) (lf 62129722712141)) (node (node (lf 95119098552483) (lf 3424613) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 119311441764553) (lf 132507192058031))) (node (node (node (lf 82814444134824463330082835) (lf 140203706269886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 123156577386536) (lf 11879686315) (lf 11879686315)) (lf 46734143692867) (lf 15101321377)) (node (node (lf 119307817394313) (lf 3277079) (lf 119307817394313) (lf 119307817394313)) (node (lf 3959840803) (lf 131954818023496) (lf 3959840803) (lf 3959840803)) (lf 14027399365) (lf 15504023721)) (node (node (lf 35736342732825) (lf 3227973) (lf 35736342732825) (lf 35736342732825)) (lf 11584825526706189451290) (lf 12396644407632502292552) (lf 110016824868412175078228012)) (node (node (lf 56627600613411) (lf 3244397) (lf 56627600613411) (lf 56627600613411)) (lf 11732417495893935505438) (lf 136904298930329) (lf 1974385))) (node (node (node (lf 46732801155093) (lf 141304224555201) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 126455917625396) (lf 3154468903) (lf 3154468903)) (lf 117111747322053) (lf 7181492323)) (node (node (lf 10671579283) (lf 3326245) (lf 10671579283) (lf 10671579283)) (node (lf 33538661720085) (lf 128657222615126) (lf 33538661720085) (lf 33538661720085)) (lf 15772278987) (lf 16711753897)) (node (node (lf 1008911880453079196) (lf 3293515) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738222026797) (lf 5704933443) (lf 139104127590605)) (node (node (lf 31339370061863) (lf 3506547) (lf 31339370061863) (lf 31339370061863)) (lf 35738356260921) (lf 1843357) (lf 17248952497)))) (node (node (node (node (lf 145140367032329) (lf 2072701) (lf 145140367032329) (lf 145140367032329)) (node (lf 32438613270563) (lf 3408255) (lf 32438613270563) (lf 32438613270563)) (lf 141300197728441) (lf 12913288357932668928030)) (node (node (lf 1252017190694215698) (lf 3449251) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 62126769446959) (lf 109963645616186) (lf 62126769446959) (lf 62126769446959)) (lf 12027736550504854511682) (lf 1603340847750594628)) (node (node (lf 1286293) (lf 3375413) (lf 1286293) (lf 1286293)) (node (lf 31339638497305) (lf 136354877866086) (lf 31339638497305) (lf 31339638497305)) (lf 1695823) (lf 131407411962059)) (node (node (lf 8338730055520019054755) (lf 3318163) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187741) (lf 1540282755446358086) (lf 61030076833839))) (node (node (node (lf 1433759) (lf 210015244501054) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 128653061865496) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 140202699579599)) (node (node (lf 10330428900450345582600) (lf 3244303) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030833321) (lf 126456722931776) (lf 132503030833321) (lf 132503030833321)) (lf 1646665) (lf 1612349146651181094)) (node (node (lf 12819112095) (lf 3309887) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 16040714443) (lf 59930565189677)) (node (node (lf 125905692565667) (lf 3359079) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697948) (lf 136904298930391) (lf 131407411994831))) (node (node (node (lf 10403111059) (lf 141304359002305) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 131952670539816) (lf 11879686309) (lf 11879686309)) (lf 46734412161093) (lf 17248821465)) (node (node (lf 7969822186296669536392) (lf 3195163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170915) (lf 117661971955796) (lf 12148170915) (lf 12148170915)) (lf 7969930299079227113608) (lf 16711999689)) (node (node (lf 10625612834976808796184) (lf 3211591) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 103916399648923) (lf 123709085573321) (lf 132507057873101)) (node (node (lf 1324114368627269666) (lf 3285391) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 140200686117051) (lf 9150593986187843240088) (lf 1657386792662171696))) (node (node (node (lf 86321931657363) (lf 141303419248833) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 138550545711156) (lf 7449468967) (lf 7449468967)) (lf 954875284611965122) (lf 7181459491)) (node (node (lf 1286173) (lf 3408169) (lf 1286173) (lf 1286173)) (node (lf 11363464594523139899412) (lf 139652339056726) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436448843) (lf 1117019166727536808)) (node (node (lf 2885984291) (lf 3211601) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 12470386349580669698066) (lf 8855504637150434525356)) (node (node (lf 89462576903014139050622984) (lf 3424633) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356162593) (lf 2072781) (lf 811059))))) (node (node (node (node (node (lf 548883) (lf 2039929) (lf 548883) (lf 548883)) (node (lf 10920724719606218129416) (lf 3187075) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11806208975238511067168) (lf 16980287645)) (node (node (lf 99516339658901) (lf 9482761497348356702400) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 1736788) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 15369789603)) (node (node (lf 4093911069) (lf 3195179) (lf 4093911069) (lf 4093911069)) (node (lf 101716973625493) (lf 136354475212896) (lf 101716973625493) (lf 101716973625493)) (lf 7315497029) (lf 61030211084331)) (node (node (lf 6644129827) (lf 3391829) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 1531270608053633044) (lf 62129856929895))) (node (node (node (lf 368669) (lf 208915598770236) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 92369177608216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 15101321375)) (node (node (lf 86871620378770) (lf 3178761) (lf 86871620378770) (lf 86871620378770)) (node (lf 11215908654132681343016) (lf 126456320278586) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 127007486189767) (lf 15369789637)) (node (node (lf 4228128799) (lf 3522869) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023577) (lf 138554169589866) (lf 66524816023577) (lf 66524816023577)) (lf 5302214727) (lf 1071986469458690218)) (node (node (lf 29140078370853) (lf 3473761) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 122610110881991) (lf 110620845065368920025317422))) (node (node (node (lf 1543675923) (lf 141304358887615) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 98967321215016) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 193520556818512)) (node (node (lf 101715631349911) (lf 3522835) (lf 101715631349911) (lf 101715631349911)) (node (lf 1080969475564880044) (lf 139650862661696) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1477220814650114056) (lf 16040911047)) (node (node (lf 12819095703) (lf 3506497) (lf 12819095703) (lf 12819095703)) (lf 1116998273120665752) (lf 1712209) (lf 62129722662957)) (node (node (lf 125906229502117) (lf 3539303) (lf 125906229502117) (lf 125906229502117)) (lf 35738356244527) (lf 136904298930389) (lf 140203773452463))) (node (node (node (lf 29138736029715) (lf 141304358904001) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 102266661453876) (lf 15906349229) (lf 15906349229)) (lf 11953940561512800755778) (lf 141302345441441)) (node (node (lf 1270031589472165906) (lf 3178785) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1482805) (lf 131955623329876) (lf 1482805) (lf 1482805)) (lf 1486246156383649867) (lf 16175112361)) (node (node (lf 123705863954585) (lf 3424585) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844221098) (lf 132506252353741) (lf 139104127639757)) (node (node (lf 95668787273890) (lf 3457393) (lf 95668787273890) (lf 95668787273890)) (lf 864796144299262110) (lf 1826971) (lf 17248952559)))) (node (node (node (node (lf 1597587) (lf 25233924152) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 3416479) (lf 11879653541) (lf 11879653541)) (lf 141300197744829) (lf 69825498701911)) (node (node (lf 954848893111279762) (lf 3219847) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819226791) (lf 1884262) (lf 12819226791) (lf 12819226791)) (lf 56630151028807) (lf 15772442819)) (node (node (lf 10537361557) (lf 3178801) (lf 10537361557) (lf 10537361557)) (node (lf 828761849185206420) (lf 128658162139236) (lf 828761849185206420) (lf 828761849185206420)) (lf 1679563) (lf 109411845445267746617638954)) (node (node (lf 12013838499) (lf 3359063) (lf 12013838499) (lf 12013838499)) (lf 68723570810925) (lf 14564368533) (lf 69826572574823))) (node (node (node (lf 1417373) (lf 17249050813) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 105563317338136) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 140202833862863)) (node (node (lf 1253401) (lf 3195149) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 138550948364346) (lf 97318524526761) (lf 97318524526761)) (lf 127008023044291) (lf 15906676901)) (node (node (lf 6375596059) (lf 3506491) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184565) (lf 139654083887216) (lf 136902151184565) (lf 136902151184565)) (lf 7449862223) (lf 1941613)) (node (node (lf 10773132750418941878306) (lf 3195235) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139101174472885) (lf 122060287959190) (lf 132507192090799))) (node (node (node (lf 1812127763) (lf 140754603065534) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 109962437656616) (lf 4094009381) (lf 4094009381)) (lf 15235375299) (lf 193520556703776)) (node (node (lf 101715094446217) (lf 3277077) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959857203) (lf 125357748158536) (lf 3959857203) (lf 3959857203)) (lf 14027399367) (lf 16175128805)) (node (node (lf 1318945) (lf 3490115) (lf 1318945) (lf 1318945)) (lf 11584834534455804051498) (lf 62127843418185) (lf 68726792429613)) (node (node (lf 1026919682631049378) (lf 3457387) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823350956063) (lf 136903762026649) (lf 9372026984762365821102))) (node (node (node (lf 46732801122323) (lf 141304224751809) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 117659824472116) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 7181475939)) (node (node (lf 10537361555) (lf 3178789) (lf 10537361555) (lf 10537361555)) (node (lf 33538930286629) (lf 123159664394326) (lf 33538930286629) (lf 33538930286629)) (lf 129206375243971) (lf 16712081609)) (node (node (lf 123708011454617) (lf 3162443) (lf 123708011454617) (lf 123708011454617)) (lf 855786745484361882) (lf 1080987069898670284) (lf 132507057823917)) (node (node (lf 1384489) (lf 3391859) (lf 1384489) (lf 1384489)) (lf 1144019871287591070) (lf 1843413) (lf 16175177937)))) (node (node (node (node (lf 40134926082057) (lf 141303956054201) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416524425) (lf 3539325) (lf 12416524425) (lf 12416524425)) (lf 106115691323553) (lf 69825364418639)) (node (node (lf 47830433718291) (lf 3326211) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 2064508) (lf 1450033) (lf 1450033)) (lf 56630687948871) (lf 59930162520133)) (node (node (lf 12684894365) (lf 3162419) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542185) (lf 139653278580836) (lf 35737953542185) (lf 35737953542185)) (lf 1679557) (lf 131407546245323)) (node (node (lf 15235080355) (lf 3490135) (lf 15235080355) (lf 15235080355)) (lf 95509714816837451367415836) (lf 1761367) (lf 69826572574767))) (node (node (node (lf 385055) (lf 69826438225983) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 123155503644696) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 14967038111)) (node (node (lf 10330428900450345598996) (lf 3326221) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030849705) (lf 117660629778496) (lf 132503030849705) (lf 132503030849705)) (lf 1035945575462789314) (lf 61029808365639)) (node (node (lf 86441664369572614550798358) (lf 3162431) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115288604825) (lf 16040730831) (lf 62129722712109)) (node (node (lf 99517145063587) (lf 3457381) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 136903762043093) (lf 140203907735759))) (node (node (node (lf 10134659219) (lf 141304359002361) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 125355600674856) (lf 11611234469) (lf 11611234469)) (lf 55530236715075) (lf 123710025113761)) (node (node (lf 6789122479188201341064) (lf 3424537) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 136352864600136) (lf 3959840787) (lf 3959840787)) (lf 14564270277) (lf 16712081639)) (node (node (lf 53328528777241) (lf 3293509) (lf 53328528777241) (lf 53328528777241)) (lf 11584834533905444192282) (lf 12396716465226540220488) (lf 110016824881924623227781164)) (node (node (lf 56628003282983) (lf 3309933) (lf 56628003282983) (lf 56628003282983)) (lf 11732696719070832476190) (lf 136903761928345) (lf 62129856946257))) (node (node (node (lf 46732801187861) (lf 141303956250849) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 128654940913716) (lf 4228243499) (lf 4228243499)) (lf 125907840344261) (lf 6913024067)) (node (node (lf 12550660251) (lf 3162407) (lf 12550660251) (lf 12550660251)) (node (lf 11363464596172608782372) (lf 131955757547606) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15772246211) (lf 1117024664420122824)) (node (node (lf 1008911880453062808) (lf 3342667) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738222026781) (lf 5704933395) (lf 139104127590573)) (node (node (lf 31339370061861) (lf 3252619) (lf 31339370061861) (lf 31339370061861)) (lf 35738356260897) (lf 1745101) (lf 16174948529)))) (node (node (node (node (lf 110512261243017) (lf 25502392428) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831877675) (lf 3441023) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728433) (lf 12913288357382309134366)) (node (node (lf 1252047977422446610) (lf 3482023) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 35737416605737) (lf 116560715481146) (lf 35737416605737) (lf 35737416605737)) (lf 113812943986883) (lf 1603340847750594596)) (node (node (lf 1548445) (lf 3391797) (lf 1548445) (lf 1548445)) (node (lf 66524279119913) (lf 138553901154406) (lf 66524279119913) (lf 66524279119913)) (lf 5436465227) (lf 131407411962027)) (node (node (lf 1351717) (lf 3342687) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 1540282755446358038) (lf 69826438324303))) (node (node (node (lf 1695903) (lf 1720444884026638398) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 131951596797976) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570617411) (lf 140202699579551)) (node (node (lf 88520954929301) (lf 3260687) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 128655746220096) (lf 132504104607917) (lf 132504104607917)) (lf 44535120453701) (lf 1612345298024710182)) (node (node (lf 14966595743) (lf 3350935) (lf 14966595743) (lf 14966595743)) (lf 864792845361676440) (lf 14966972615) (lf 68726792478797)) (node (node (lf 125906229436579) (lf 3408231) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401632412) (lf 123709622509721) (lf 131407411994799))) (node (node (node (lf 12013723795) (lf 141304358969585) (lf 12013723795) (lf 12013723795)) (node (lf 12685025453) (lf 136350717116456) (lf 12685025453) (lf 12685025453)) (lf 55530505183301) (lf 15101272225)) (node (node (lf 7969822190145161576584) (lf 3244315) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12148170899) (lf 123159530176596) (lf 12148170899) (lf 12148170899)) (lf 1663051) (lf 16711999657)) (node (node (lf 10625756950164884652056) (lf 3227975) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 105015911276715) (lf 132505178595529) (lf 132507057873069)) (node (node (lf 96218610196643) (lf 3309935) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117039) (lf 9150562459341049888920) (lf 13577312605488510795824))) (node (node (node (lf 99516071190675) (lf 9482770506747171700960) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 139650057355316) (lf 7449600047) (lf 7449600047)) (lf 1026932878649893058) (lf 106993846205060452603936802)) (node (node (lf 2214830107) (lf 3424553) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608667668) (lf 125359358771296) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5167996997) (lf 1117024664419893416)) (node (node (lf 3422855203) (lf 3342673) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 1744981) (lf 9298240007368015970476)) (node (node (lf 10920724719606218145828) (lf 3449251) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 35738222010401) (lf 2072733) (lf 679987))))) (node (node (node (node (node (lf 548899) (lf 3080313) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 3219847) (lf 11342766245) (lf 11342766245)) (lf 11806208974138999439392) (lf 1135030265628426396)) (node (node (lf 117110136316053) (lf 3162371) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 1753174) (lf 11745452199) (lf 11745452199)) (lf 47833655337027) (lf 15772475619)) (node (node (lf 4093878293) (lf 3244331) (lf 4093878293) (lf 4093878293)) (node (lf 103915996881045) (lf 138553498501216) (lf 103915996881045) (lf 103915996881045)) (lf 12249124497688531386436) (lf 61030076801067)) (node (node (lf 87650737709102135901454371) (lf 3424597) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311925) (lf 1531270608053633044) (lf 69826572574827))) (node (node (node (lf 630813) (lf 208915598770236) (lf 630813) (lf 630813)) (node (lf 10994736881380318609451) (lf 98966247473176) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933595545776) (lf 123710025162959)) (node (node (lf 117657945956498) (lf 3211529) (lf 117657945956498) (lf 117657945956498)) (node (lf 11216124826914795126824) (lf 128655343566906) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 127008023060679) (lf 15369789605)) (node (node (lf 6375612447) (lf 3359035) (lf 6375612447) (lf 6375612447)) (node (lf 66524279021593) (lf 139653681234026) (lf 66524279021593) (lf 66524279021593)) (lf 6375989323) (lf 1071986469458493610)) (node (node (lf 55528357437477) (lf 3490145) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 122609976533143) (lf 132507192090855))) (node (node (node (lf 1812111379) (lf 141304358756543) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 1376296) (lf 3288703013) (lf 3288703013)) (lf 15235326147) (lf 193520556818464)) (node (node (lf 119309428007063) (lf 3178773) (lf 119309428007063) (lf 119309428007063)) (node (lf 1080969475564880040) (lf 116561655005256) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1477224663142154248) (lf 15503777959)) (node (node (lf 14966579351) (lf 3522881) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 53331750412361) (lf 68727060930637)) (node (node (lf 810742502202319010) (lf 3359083) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738356244511) (lf 123709622493337) (lf 9372026984762366017742))) (node (node (node (lf 46730922074131) (lf 141304358772929) (lf 46730922074131) (lf 46730922074131)) (node (lf 8707709976289488486564) (lf 105565196386356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 112713432342723) (lf 9445746397715736690848)) (node (node (lf 1270046982769180699) (lf 3211553) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 33538930286643) (lf 136353669906516) (lf 33538930286643) (lf 33538930286643)) (lf 113813212455107) (lf 16711983305)) (node (node (lf 123708011454623) (lf 3457353) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844221082) (lf 132506252353737) (lf 139104127639725)) (node (node (lf 126455112851618) (lf 3482023) (lf 126455112851618) (lf 126455112851618)) (lf 1144019871287689390) (lf 1663131) (lf 16175194321)))) (node (node (node (node (lf 1597603) (lf 25233924152) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 3441021) (lf 12416524453) (lf 12416524453)) (lf 106115691389105) (lf 53332690001951)) (node (node (lf 954862087519248530) (lf 3227907) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040452263) (lf 1917034) (lf 16040452263) (lf 16040452263)) (lf 56630687899719) (lf 15772442787)) (node (node (lf 12684861595) (lf 3211569) (lf 12684861595) (lf 12684861595)) (node (lf 846776247694688404) (lf 131956697071716) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906480331) (lf 13355938164705535279146)) (node (node (lf 15235063971) (lf 3408215) (lf 15235063971) (lf 15235063971)) (lf 68723570810909) (lf 119311307415701) (lf 62129856897103))) (node (node (node (lf 1679517) (lf 16980484285) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 109961363914776) (lf 129204227498147) (lf 129204227498147)) (lf 9445602263833815416992) (lf 140202833862815)) (node (node (lf 18143619768341) (lf 3244301) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 139650460008506) (lf 106114751783085) (lf 106114751783085)) (lf 127008023109831) (lf 15369543845)) (node (node (lf 4228112407) (lf 3522875) (lf 4228112407) (lf 4228112407)) (node (lf 101716973658265) (lf 138555109113976) (lf 101716973658265) (lf 101716973658265)) (lf 14027448523) (lf 62129722712165)) (node (node (lf 10773348923201055662114) (lf 3375461) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139101174472877) (lf 118761685827734) (lf 140203907735783))) (node (node (node (lf 3422740499) (lf 140754602934462) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 116559507521576) (lf 7315234853) (lf 7315234853)) (lf 1017924579749298371) (lf 15101321425)) (node (node (lf 119307280490633) (lf 3211543) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187619) (lf 126457259802696) (lf 3557187619) (lf 3557187619)) (lf 14564270279) (lf 16711999717)) (node (node (lf 53328528793625) (lf 3178821) (lf 53328528793625) (lf 53328528793625)) (lf 11584834534455804051482) (lf 62128917192781) (lf 110016382146554406048989228)) (node (node (lf 1026919682631073957) (lf 3178861) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823216705583) (lf 136904298930377) (lf 9372026984762097385646))) (node (node (node (lf 29139004497941) (lf 141304224686305) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 123157382692916) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 12550643867) (lf 3195173) (lf 12550643867) (lf 12550643867)) (node (lf 33538930286613) (lf 125358687682646) (lf 33538930286613) (lf 33538930286613)) (lf 15772262603) (lf 16712081577)) (node (node (lf 864779649745649816) (lf 3195211) (lf 864779649745649816) (lf 864779649745649816)) (lf 1548349) (lf 1080987069898653896) (lf 139104396091597)) (node (node (lf 26940786663461) (lf 3424627) (lf 26940786663461) (lf 26940786663461)) (lf 1144019321196232862) (lf 1843405) (lf 16175177905)))) (node (node (node (node (lf 145138219417609) (lf 16711884985) (lf 145138219417609) (lf 145138219417609)) (node (lf 6789194545579406164104) (lf 3359103) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 69825364418591)) (node (node (lf 47830836387863) (lf 3350935) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416622121) (lf 2080894) (lf 35737416622121) (lf 35737416622121)) (lf 12027664488512367419458) (lf 55531981545509)) (node (node (lf 1319069) (lf 3195187) (lf 1319069) (lf 1319069)) (node (lf 35737953542169) (lf 128658296356966) (lf 35737953542169) (lf 35737953542169)) (lf 15906480325) (lf 130307900334283)) (node (node (lf 12013887651) (lf 3211615) (lf 12013887651) (lf 12013887651)) (lf 106115557187765) (lf 52232641470535) (lf 69826438324327))) (node (node (node (lf 647215) (lf 210015244632158) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 125354526933016) (lf 129205167055019) (lf 129205167055019)) (lf 5570601027) (lf 17114587343)) (node (node (lf 10330428896601853558792) (lf 3162383) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132504104607919) (lf 123158187999296) (lf 132504104607919) (lf 132504104607919)) (lf 1035945575865450695) (lf 61029808136231)) (node (node (lf 10805829787) (lf 3211583) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 13893198023) (lf 68726792478821)) (node (node (lf 125905424130211) (lf 3506533) (lf 125905424130211) (lf 125905424130211)) (lf 7084401006900703232156) (lf 119311441764505) (lf 140203907735727))) (node (node (node (lf 10403094675) (lf 141304359002353) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 126455112319016) (lf 12684992683) (lf 12684992683)) (lf 46734412128323) (lf 141302345490593)) (node (node (lf 7969714099905612644488) (lf 3490073) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11289668610479358230546) (lf 138551887888456) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 13490495625) (lf 16175128777)) (node (node (lf 53330676293661) (lf 3342661) (lf 53330676293661) (lf 53330676293661)) (lf 105016045559987) (lf 12396716473473078771788) (lf 132507057873125)) (node (node (lf 56628003266595) (lf 3342701) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405487) (lf 9150593986187843240136) (lf 62129856946225))) (node (node (node (lf 10182836931263069331474) (lf 141303956250817) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7449468971) (lf 131953475846196) (lf 7449468971) (lf 7449468971)) (lf 125908377215173) (lf 6913024035)) (node (node (lf 12550627475) (lf 3227943) (lf 12550627475) (lf 12550627475)) (node (lf 11363464596172608782356) (lf 136353804124246) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053955576194228418) (lf 1117024664420122792)) (node (node (lf 1335331) (lf 3391821) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 5839151171) (lf 9298240007368016167116)) (node (node (lf 26940786647049) (lf 3375481) (lf 26940786647049) (lf 26940786647049)) (lf 35738356228145) (lf 2072789) (lf 9445818464107209818288)))) (node (node (node (node (lf 11275534473) (lf 208915598770236) (lf 11275534473) (lf 11275534473)) (node (lf 58827831894059) (lf 3473791) (lf 58827831894059) (lf 58827831894059)) (lf 106115288670369) (lf 15101321431)) (node (node (lf 118207768879251) (lf 3514795) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 117660227125306) (lf 62125695672361) (lf 62125695672361)) (lf 118210990497987) (lf 1603336999258325028)) (node (node (lf 1302559) (lf 3424565) (lf 1302559) (lf 1302559)) (node (lf 66524279119897) (lf 139653412798566) (lf 66524279119897) (lf 66524279119897)) (lf 5436465223) (lf 131407411765419)) (node (node (lf 29139809902627) (lf 3375457) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 1540278906820018198) (lf 69826438324271))) (node (node (node (lf 1695919) (lf 1720444884026638398) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 136349643374616) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644359235) (lf 9371954918370892693662)) (node (node (lf 101715094462613) (lf 3293455) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607913) (lf 131954281152576) (lf 132504104607913) (lf 132504104607913)) (lf 44535120453641) (lf 1612349146650951718)) (node (node (lf 10671579287) (lf 3408193) (lf 10671579287) (lf 10671579287)) (lf 1116998273120764072) (lf 16040714439) (lf 68726792478765)) (node (node (lf 99517413531813) (lf 3424615) (lf 99517413531813) (lf 99517413531813)) (lf 9298010295745849426076) (lf 136903762043081) (lf 140203773485263))) (node (node (node (lf 12013756563) (lf 141304358969569) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 138549740404776) (lf 15906250925) (lf 15906250925)) (lf 55531042054213) (lf 17248821457)) (node (node (lf 7969822190145161560200) (lf 3277083) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824099) (lf 125358553464916) (lf 12550824099) (lf 12550824099)) (lf 43435877294147) (lf 15503794345)) (node (node (lf 10625756967207516225564) (lf 3342663) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 105015911276699) (lf 132506252353743) (lf 139104127639781)) (node (node (lf 127004935774371) (lf 3375473) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117023) (lf 9150593986187843141784) (lf 1657386792661942320))) (node (node (node (lf 117108257235091) (lf 9482770506747171569856) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 1523770) (lf 11879702699) (lf 11879702699)) (lf 1026937276696404162) (lf 15504023779)) (node (node (lf 1946378261) (lf 3457321) (lf 1946378261) (lf 1946378261)) (node (lf 101716973740181) (lf 126458870415456) (lf 101716973740181) (lf 101716973740181)) (lf 7315497035) (lf 1117024664285675688)) (node (node (lf 2886000675) (lf 3162451) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 46734814781461) (lf 9298226494919463764140)) (node (node (lf 10920688686960707141640) (lf 3473785) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 11806208975238779568176) (lf 16980385997) (lf 203416228479026))))) (node (node (node (node (node (lf 141841429446674) (lf 25233924152) (lf 141841429446674) (lf 141841429446674)) (node (lf 12416524455) (lf 3375485) (lf 12416524455) (lf 12416524455)) (lf 106115691421881) (lf 1826911)) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 1835104) (lf 12819226795) (lf 12819226795)) (lf 56629748359235) (lf 15504007363)) (node (node (lf 10478020867438799962132) (lf 3260715) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 846777897163571364) (lf 139653010145376) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027432139) (lf 13355938164705535475786)) (node (node (lf 11208532131) (lf 3473749) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 186922681532436) (lf 62129856929871))) (node (node (node (lf 630829) (lf 17249050861) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 1245208) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 140202833862871)) (node (node (lf 117658348617879) (lf 3227913) (lf 117658348617879) (lf 117658348617879)) (node (lf 11216124835161333678124) (lf 131953878499386) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 118211393151171) (lf 130307497681093)) (node (node (lf 2080595991) (lf 3391803) (lf 2080595991) (lf 2080595991)) (node (lf 106115288703145) (lf 136355548954736) (lf 106115288703145) (lf 106115288703145)) (lf 6375989319) (lf 1062978719843958954)) (node (node (lf 55528894308389) (lf 3514795) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138605) (lf 122060287959238) (lf 140203907735787))) (node (node (node (lf 3422724115) (lf 140203773386943) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 102265856147496) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 1585320401457250336)) (node (node (lf 88520954912905) (lf 3195157) (lf 88520954912905) (lf 88520954912905)) (node (lf 1080969475564863656) (lf 117661166649416) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1477224663142137864) (lf 131407143526599)) (node (node (lf 14966841503) (lf 3547567) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 62128917192783) (lf 68727060930605)) (node (node (lf 1026915284316102818) (lf 3391851) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 69823350956091) (lf 136903762026697) (lf 9372026984762366017710))) (node (node (node (lf 29139004465171) (lf 141304224751857) (lf 29139004465171) (lf 29139004465171)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (lf 117111478853827) (lf 1859683)) (node (node (lf 1270046982769172498) (lf 3277089) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 33538661834773) (lf 138552693194836) (lf 33538661834773) (lf 33538661834773)) (lf 13893214411) (lf 16711983273)) (node (node (lf 106113677893785) (lf 3490121) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 1008921229322191048) (lf 139104396091621)) (node (node (lf 126455515512999) (lf 3506545) (lf 126455515512999) (lf 126455515512999)) (lf 1144019871287689374) (lf 14966939803) (lf 16175194289)))) (node (node (node (node (lf 13020446866) (lf 17249018073) (lf 13020446866) (lf 13020446866)) (node (lf 11342749833) (lf 3473789) (lf 11342749833) (lf 11342749833)) (lf 106115691389089) (lf 69825498701903)) (node (node (lf 954862087519273109) (lf 3260675) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040583343) (lf 1966192) (lf 16040583343) (lf 16040583343)) (lf 47834057990211) (lf 8634112179769926238370)) (node (node (lf 1286299) (lf 3260721) (lf 1286299) (lf 1286299)) (node (lf 846777897163456660) (lf 136354743648356) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432133) (lf 13355929156955920744490)) (node (node (lf 11476983971) (lf 3424599) (lf 11476983971) (lf 11476983971)) (lf 95507501207548606221221916) (lf 14295802005) (lf 62129856897071))) (node (node (node (lf 1679533) (lf 140754468831420) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 116558433779736) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 14967038159)) (node (node (lf 13745439023113) (lf 3260685) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849709) (lf 109964048269376) (lf 132503030849709) (lf 132503030849709)) (lf 963883583378350274) (lf 1062975421309026468)) (node (node (lf 6375596055) (lf 3178813) (lf 6375596055) (lf 6375596055)) (node (lf 136901614280873) (lf 139654620758136) (lf 136901614280873) (lf 136901614280873)) (lf 14027448519) (lf 68727060930667)) (node (node (lf 10773348927599370608674) (lf 3391845) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 139101174472861) (lf 122060220711062) (lf 132507192058063))) (node (node (node (lf 5570224147) (lf 1153061708313116862) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 117659019165736) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 17248821471)) (node (node (lf 101715631349897) (lf 3227927) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187603) (lf 128656283091016) (lf 3557187603) (lf 3557187603)) (lf 13490512009) (lf 15504023753)) (node (node (lf 53330676293663) (lf 3195205) (lf 53330676293663) (lf 53330676293663)) (lf 11584834534455803985946) (lf 62128917192777) (lf 110016824881924623630434348)) (node (node (lf 1368103) (lf 3195245) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 123709622395033) (lf 9372022478413690945710))) (node (node (node (lf 46731190542357) (lf 141304224686273) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 125356405981236) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 6778806307)) (node (node (lf 102815008776339) (lf 3227941) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638464533) (lf 126458199326806) (lf 31339638464533) (lf 31339638464533)) (lf 13893198019) (lf 16174882985)) (node (node (lf 1008894837821505688) (lf 3244363) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738222026805) (lf 5839167571) (lf 139104396091565)) (node (node (lf 31338833174565) (lf 3473779) (lf 31338833174565) (lf 31338833174565)) (lf 1581121) (lf 2072801) (lf 17248952529)))) (node (node (node (node (lf 145140366901257) (lf 140754200232120) (lf 145140366901257) (lf 145140366901257)) (node (lf 1400875) (lf 3383707) (lf 1400875) (lf 1400875)) (lf 141300197744801) (lf 12913153249393488019486)) (node (node (lf 47830836371475) (lf 3416479) (lf 47830836371475) (lf 47830836371475)) (node (lf 62125695688745) (lf 105565599039546) (lf 62125695688745) (lf 62125695688745)) (lf 12027736546106405347394) (lf 59930162274341)) (node (node (lf 12684861589) (lf 3227955) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023605) (lf 131956831289446) (lf 66524816023605) (lf 66524816023605)) (lf 1941709) (lf 130307900137643)) (node (node (lf 15235113123) (lf 3277151) (lf 15235113123) (lf 15235113123)) (lf 106115557187757) (lf 52232641372183) (lf 61030076833871))) (node (node (node (lf 148439304618014) (lf 210015244632126) (lf 148439304618014) (lf 148439304618014)) (node (lf 129205167022243) (lf 126454038577176) (lf 129205167022243) (lf 129205167022243)) (lf 6644342851) (lf 17114587295)) (node (node (lf 10330428900450345598984) (lf 3211535) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751766697) (lf 125357211287616) (lf 106114751766697) (lf 106114751766697)) (lf 1035945575865442498) (lf 1612349146651181126)) (node (node (lf 10805829783) (lf 3277119) (lf 10805829783) (lf 10805829783)) (lf 136902151184537) (lf 14966972619) (lf 59930565189709)) (node (node (lf 99517413499043) (lf 3539301) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401697964) (lf 123709622509769) (lf 140203773485287))) (node (node (node (lf 12013707411) (lf 141304359002337) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 128654135607336) (lf 15906218155) (lf 15906218155)) (lf 55531042021443) (lf 15101272273)) (node (node (lf 7969822190145161576596) (lf 3162395) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550840499) (lf 139651399532616) (lf 12550840499) (lf 12550840499)) (lf 14564270217) (lf 16175128745)) (node (node (lf 53330676293657) (lf 3162439) (lf 53330676293657) (lf 53330676293657)) (lf 105016045559963) (lf 132505178595533) (lf 139104396091627)) (node (node (lf 1324083581899038754) (lf 3162479) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 106115691405471) (lf 8265118743802991411352) (lf 1657386792662171728))) (node (node (node (lf 10182981046451145187346) (lf 141303956119745) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4228243495) (lf 136351522422836) (lf 4228243495) (lf 4228243495)) (lf 125908377247941) (lf 7181459523)) (node (node (lf 837756402579759250) (lf 3309863) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363446580124630417428) (lf 138552827412566) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1679437) (lf 1080990369708572840)) (node (node (lf 2617548835) (lf 3178833) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 5839151123) (lf 9298240007368016167084)) (node (node (lf 31338833158153) (lf 3408249) (lf 31338833158153) (lf 31338833158153)) (lf 35738356228129) (lf 1745053) (lf 811091)))) (node (node (node (node (lf 13423018121) (lf 25502392380) (lf 13423018121) (lf 13423018121)) (node (lf 58827831861283) (lf 3506559) (lf 58827831861283) (lf 58827831861283)) (lf 141300197695665) (lf 15101321423)) (node (node (lf 118208171548823) (lf 3547567) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446957) (lf 123157785346106) (lf 62126769446957) (lf 62126769446957)) (lf 127007083520195) (lf 13134568224772871192612)) (node (node (lf 2214846491) (lf 3473717) (lf 2214846491) (lf 2214846491)) (node (lf 35737953443865) (lf 131957099724906) (lf 35737953443865) (lf 35737953443865)) (lf 6376005711) (lf 129207851638955)) (node (node (lf 55528088969251) (lf 3408225) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 1540282755446259734) (lf 69826438291535))) (node (node (node (lf 13825851550) (lf 1720444884026638398) (lf 13825851550) (lf 13825851550)) (node (lf 1053944579064422562) (lf 138548666662936) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97322144410151951708749891) (lf 1843297)) (node (node (lf 119307280507029) (lf 3326223) (lf 119307280507029) (lf 119307280507029)) (node (lf 864788446912544936) (lf 136352327729216) (lf 864788446912544936) (lf 864788446912544936)) (lf 44535120437257) (lf 16040911075)) (node (node (lf 12819095707) (lf 3440961) (lf 12819095707) (lf 12819095707)) (lf 1116998273120764056) (lf 16040845519) (lf 68727060930661)) (node (node (lf 125905692598437) (lf 3457383) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808193998979228) (lf 119311441666201) (lf 140203773485231))) (node (node (node (lf 801725406134829203) (lf 141304358969537) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (lf 55531042086981) (lf 15101206689)) (node (node (lf 1269787) (lf 3440925) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 126458065109076) (lf 12550824083) (lf 12550824083)) (lf 58829040083011) (lf 16712081637)) (node (node (lf 106113677910173) (lf 3375433) (lf 106113677910173) (lf 106113677910173)) (lf 105015911211163) (lf 123709085556937) (lf 130307900350669)) (node (node (lf 127005338443943) (lf 3408241) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 9150593986187708924056) (lf 1657386792527724592))) (node (node (node (lf 99516339626131) (lf 9482770506746634698944) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 1572928) (lf 11879702695) (lf 11879702695)) (lf 1026937276964839618) (lf 15772459235)) (node (node (lf 4093878299) (lf 3522857) (lf 4093878299) (lf 4093878299)) (node (lf 103915996995733) (lf 128657893703776) (lf 103915996995733) (lf 103915996995733)) (lf 5436448837) (lf 1925227)) (node (node (lf 3422871587) (lf 3277139) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 186922681647172) (lf 9298240007367613317292)) (node (node (lf 10920724715757726105608) (lf 3506553) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11806208975238779568160) (lf 16980385949) (lf 1859763))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x285c5ad4d478e221c2427e84e09a8b01b417a4c5780e2315a5b0cb611371350e0e786b89a830c5c165836f05e522a645480289a7f0e1418b8d3d9a52207a5a4cb4913f134ee2b78d3980e2160269bc45d0d3134d618e88089a670b3c442488798621a62442c887110934c624685989a5f2d244c24d2d900a01c4695c9ff186a1602694cc6f1419349e1c2881e9a4b01c417a4d238d3234865a489b09a3f1cbc68ec81b19df33bc5044d1b88ba1a644d9857e93b700dc3d188bd1332276a68ccc250d3520ee1e3883a92d7280c4b543b98886142423f43b7877200ac1db4d1790de345c30083ae9a2f20bc301876c9873016c05143af875e30e268ac5fd18a220bc2ff8c389a27212442683dd17ad344628984789a1f144c23f4d0d9a0e342e3b98cfe9a13341c3b78cfe9a0f20bc682c3ad19fd340e2f485af00b217ec07b4d01826e050c2144cff8bf62e3a67ec33302d6036a67dc5cf0cc933e61d5830899ef0af42124cf5862e2022679cbb3100933c62c1898319df225c676c9f7100933ae41c8ce99436339e63a880492cb27944b24c1f983e2012672c7811901338e61389f699c320bc66fc5fb0ec5337619888169807300c35b4cdb984e161a66cc9ad0f16228450a883e99af22844c5859899ab206c669cc1b140d33463d38bc6999f182c64c8ccd97f21662665c9fb131d332650b898a998f2fb44d64cc5806e0f44661c8bb13b224da660c671197f123435b4cbd8cfe2002642c51f190932ee2c7830c988b0c9c6224cb985ae0e5418348bf9336225601b8895117d224645d8891132e185a65bc37b069932d64dc8a1712bd32ce3ff8722996303d42f44c8d991a161a657c9831416267a656c0f506d51da63b4803091ff227c47f4cab8f3e20d247dc9fb11f532a660d89ac994f30c45f44c798c1e20f23b6c76d18f132965a3891c9807300c4e04ca3968e2612650c78b193f19a435b4c9d8cd21aea64dc6690f161ae264cc60b1071325e31c8c958f822122649c8351923306c4ce4c8f851600fa646c9850c96322e44c89a0913b262440f889d14212e4e5c98a149913120c35b4c87923624f2642c5211069320e19588169237282c48d4c81980e20d263fc61d0b5531f64b08c7b941626ba63cc76f006131de4ff88d5934e2352313c627109931d644c89f891af280c46b4c7393f227ec49f4c71927e31be44c89f9100d31b60a383ea98d720e4295883698d30b5c1b248d9940a2362633c73f17cd319662f891898c7202460e883898c31664294883498bf228450a883898bb0e841b24c5b8f6615743fa4c5988ee00c262bc56f0b0523f61ba881e9137226c47e4c558c5e314e27885e898a31dcc0184c4f8f5a212a626c9f71897282c5044c49912e26ea600cc0103fd311e31985ae988b0af42164c4386de0d2a620c4f30bd1248e44f8922987b30f44c14c3f9142285441b4c3d912e30ee4fb880898730eb40184c37901627dc505891b05ed30d644e8988986721ac40b4c318b0626ce4d989e5130d30be17b8c2d931230ae4d3892098532584613ca0b130530965d2891e98471e2c610c80d183f20dc60ec9f51837285c50a4c19901a305e35b8c1597da27d2609c7dd182327e44fd89e0981f1ffc1834c0d8c6216ba605c48b0d6d3026334869c980f301c50a48f593e623d2492c8a11249300660088fc980f22844fa880a97f700dc5fd88b6980b27fc601c4c312cf22744b34c01913627f44064bff8eba20ba5fec4930b3214ac35b4bfb911623640714bf9931e27ec50d4bf79172256e4f9895a97eb124c2cc4bf390162ec65d8891a97e32374483c9d9120d2fbe165837b05e52fb650b89b897d7144c0184be988ba1a725f3c6690d352f9642e85d1102d2f8e1868be187522f7e1d3803097bb16cc2d54bdb886613ec270846317b325ac501894c97af14f45e44bd5846e1ca25e9c66b0e5a1c225e8c7a50e512f3e33587350e0d2f36335873516aa1c1c5e5ca07138b285c4e24bc9851e00fa5e3c85b10912f1633587108a1b143412b803097831a045e04bc38f062bf25e0c683001d2efe079803e977b089c1b34bbb87c22ee61ef803e976f1a244004bb58f6621544244bb3935e2ec650589f6937f27944df4b4d969a001a5d7c0610b012eb60cd86ae97570f8431d8850975305cc0a44ba788ae1a625d2c89b13652e8e22e857e97432e4c4c54b9f8a2e1c825cec5fb00612e6e31b8b998c6a00fa5cbc68510012e564448006972722844c04b918d5e1b9c0e24b69800e06a45b44b8f8bf200c25c6c4f1007d2e2e1b48b8985ba2e1e16f800e970b1c8c39482630a1a00c25c1c85310992e06276803096ff03d40074b7d8f7a00fa5bdc8b716f300a45bbc88b11550a36146803e96eb1e0c35c4885910a001a5b9c68b09e61c9a5b8c68b0d1a003a5b7c06b16db01cc5b5c00716d300a44428b67940622a25b2c85310912d765ae88b496c7262c5b0c8a116bf27d44024b5d940625da5adc9b90d6d1d8e3b2876300612d6616b839506c92d5e39f8b55870a20725a9c4a50b4d2d4622e8ac88937126c5a7c4ef08992d3601b8889140a22da5a5c8b7006d2d2640d8b47913228325a2c9e9142e27d25a1c44508861c825a0c0850b212cf659e8b34967f0c5c53f4b3d966e070459dca7f16730c845224b3786220c1c59aca7f062e2982599c10b0061) (ReplayFast.packedGroup 6 0x3bde0d981bd04750b0e12882c29deb055c18a83fe9de7046c302802f077d3bc600d80da9ddf13c43934eed942a20da775c25d08593ba627886850f721c824f2c4f10a81272e4f289ca9dcf1cbc6f0cde110113b9600d80dc9dc7301c6b549c785e624764fd891c916f282c4e348ab9da61e6c01b88b7140a22ac40d873d0e7600a2770c22705213b7e0a083649dbb1d643ad80309db71d8c4174ed9845e0d8a45ac8b5006d3b5e12b823a9d1b12347464ed58a261aba769c38d103d3b4630888389d9f01b41c682f49123224401b48b1805226644584ecd8fee1a62765cce713c13b26397881c9b9f153c6e78d6a9d8f312c4c64ec58906169a761c5c1102d3a2674487d69d83334c6f34cc3998600da444c889000d254e4cc89529d7f0a8c5bbc02916ee2432659ccb306c525464f989509d7b04f42f4494f940a253a75dc39b105d263e4fd898f0b353ae63968ae09d6f0154085808c9d6b06240e54eb38322063c1b14eb1942a1f62504ca0b14122072757c25306c53ab63db88509d571e044284ea98f2a20d25aec55316ba00da753c23706c53a9616b83629d471cbc5704ea1838232e270ac2df1c293a7e24e85a69d3b18c44284e9b85263a660e782149d2f04d4084816e9d2b059407981489d1b3a3435b4e938fb2066c14982149d231cfc40e4e8f8e7e3a2a6e6c7d7137337344dc4e8d8fee1672745c7d91d132074743cc4b13bd3a161b58363021a2e123bbc037116a228a3b4c76b0ed11dd63ba802f0eed3a0e1518e81806e22d448549579406255a73fc8371cfb0f1c53f4e7b805a00ac3bc4e798a1600c21f3c143028e2f721f2c3e700720f926c5c48d100a362c2cf4e2b941a2684715881e9cef180c30080308bfb17f42ff80309ceb14742cc4e73805a00bc1da4e718a9e1e0c39787d69cdf201c60a86ba9cdb0c2c1838117011539ae55283751575346e3348d1a93d727ac3fe4e658976190a601c0131805398e732885b0c6221344248cd10f6a00fc09f81430bd216bc2fc8e629cd31ed4733c3df1095399631c8bb49cc7111c27a4e61859629f272fc31314fd397628887f4984b069c6128da89cb7050c2d74e598cd219ac58a4e578596312624687fd18921ada45aca031169309661282f29cab110c27a4e538d6e331c34c49838ffa260c2cc4e5190a221241ec888293af280c4eb4e4f806e026445d89d911a126be50589ae9c9b0b2c17949b38afe26cc34e4e4b88ba1304614857e9c930dec411ca0d1045391e39a881a9c8b0a843ef4e4390be0f8a720c73f08ba38fe40d8ca30afd26164fd89849c7b0d844004e3b8f6e212244cc899103526c64fd89b091a727ec4694e279c4e287271cc85f102d38de43a8c829c6b1c7c2f44e33831a1a3a718c73f194238be6e8881a92c727ec4b14e2d8b622d4a715c1030c8938a64028c178cd2305a713c9bf0d6d389600580591ae5388e38f836a9c43017407b4e1f8f061ada70ec00b0956028c2d74e1b8cd21cfc69b4e1988ba161a70bc333084538065058e009c2b01641b24e138782100a708c54f1c1f055c3254e0d90aa1eb44244e0b8b321adc4df89909c130b84400494193c62502703cca11b3e20e2702cd9f1069380e16b8cbc9c03282440d49e393ca278a6ffc48d1bfb153c2604ce3900a338c2bf4c2b85b620024c4c98918560bd26fdc3c7106d37e62468c9e9bef1cb46ba4df58f1612346668834917322e401b4df3982e20126f8c815085537be3c087f49bdb32443224deb9342192a6f4c64b134b269c4d24de78e5e206a6f2c00b01ea35ca6f1cbcb0e11378662688249bbf13cc5b983610bd1377639f86989bb7066c34d4dd986f6207a6ebc72b1a3937563c0872b0fe9374e403873f169137465f68a069b9f1f5c50aca151b9b285c4ee4dcb810a03726e4ccd3103d371e40d8dc599a620d26e1cb49100d37063c58dbf99d220d26dec645103e36ee625899e935f26bc5f34db98f0636de33886b69b6b1cac4174d85890636126d9c3c10fb21e044254db181020c326d7c3f30c8936b619e8085068536ae6cd88009b53069c5f3471b8e360daa6d3c72b0d3136965f6898097ef2fdc01b49f99b4227e44024da380e20bda6d0c54f0c85312662489ea9b3f286c4dec9fb137936760d382f3184a2fa2695cd2b1015262e3428720914312342a78599131622844ce86429b370024005868e9307263450589ea912f260c44b899f0c892e862b7848d08ba16645d0857e9b3320246718d7c9b2f0c8c6cac1571b272024645c64513f3322c4fc4d9186da207a6c7c1a71811363619880dc9b1733244fa4d8985421f626c3c56f0afd36163c086b69b071e1441a4d818f0221226bfccf317d135f62b785809af733cc34d4d79901a2ecc34d4d778ade2d163fe8b45101535d6335869a9ae713d42f44d7180a616ba6b7c855105d2516191880a913f227c4a24d6d8f2a1ada44cca0d113226c434d4d6b8c1620d26b4c56f0b02328c4114d67968e35426b2c823168f2d1c4d84d638a9e1f5a6b0c54f0fbd357e24686ba9abb1e5435c4d5b88b61a626acc453090a130a6abc575110935562b8857316d5354e335873708be1a626a8c7351039353e1b683069a9b19ac5cac72d0d31222650288889117222c22b8b949a9705545bdcb7b006d2d9e0148b6711e5352665a84c096b712342a787d713ba)) (q (ReplayFast.packedGroup 6 0x33fc3b1877315762adc33581a70d353fe648e8fe105960f1c1b783fd1c9a0bd41a6834b052a0a6c0ce8ff780d6038c7fac8db11ba241c1118ff3911a3fc62b8867711d13fbe4f189869fdb01c477a8c8705e93fae2e085ab0b4e027c04e80f70bd214d422384f5001e1d8c7f4c68d045a1c8a26eca21113e286448b8a1b123a0dbc1e38e4d1fca141426e4fe39a1229643c28fe29fcf15bc2cd4fe586de243e0a783fe8a0b0ddc16581a90486294c1a58d0d078e292226eca1b123a3f84510889f1432245c16583c706de3d141fe834d0696393417a8035008a05e407188db11ba23bc446890f112606b422b82a509ba1d042a685049fc73d9c52b4fe185960de47efc07305e93d16510889f1432245c50d891d05960f1c1b7834d06960bd41fe804501c609a47a24fdd85ea03f41a644fd8e1213f43884fdb91b2240c1118351008a038a7ecc67f0ec21aba7ebc013098d3f563a0854d0fad3f4e33587370e113dde335879d1eed3f460d386a09f9f3f345494f879442227c50c89171436247416583c706de3e1a7e6c5f515052fee13a8bfa9f0b01147c24f678bf217ec7b34fcb86363e961658fa49f930bdc3fb857d0d393f1e21b84629f8b06740d18d549f87120c6504c2f863201c46178d389f8315c42b988849f7f205c53f8fbd866e289a7ddcab70d9a2ae27dccda11495318e1e3832118c53ede3a7802913a93ed62a787850fad3ece15382029f6305643254faf83a607445a64fad86de0bd27d5c14d116a25327d4c5490c853e9e15083fc9f4b0ddc7d1c1a305e53e86101820102ee07627cfc2a112e13e7615087dc9f372c7c2a78ace9f331b3436f8f890a9e2c5a7b0c56f1436287c4c28ccb1ec223a266bccd713e93e5e4d2864299271e2c6498da09f2b15bc6fa4f93913e28827c8c54516f53e3e3388f8d891a382a7c5c2a106260ff27c4c6cd0dca2b327c3c2f5069a3bd41ff80fb008a047c7c2c0e300ee232446d4f838ce21e544938f81943220d27bfcad7054235827bec46f08993dee3998b789ef30a5c3ee4f778d362d2c39b8b789eeb0f3c1e68b7a9ee70c6c4034f7193262ec467a4f6f911a24141114f6d86220bd27b5c889119a02627adc5cb1eb52fde1e688350a522fdc24b4f698c0618047b3c763075e20ba7b2c5d3102d3d8e334866b15461edc5524f61934a16647ac86429ebf118c00389549eb310f428e85810afe01ac25d84ff1eb13d7616589269eb70cdc40b4f5988c625344ab88850cea125a7abc3cd1c9d3d564938a189ea705647a8c89311cd3d3e003895c9e9b0b2c613891b124e0bdc726866d0cde01cc0358377110a22a47a5c45f0afd3d26446896e9e8f238c0ac4c65878e31944c94f4591b22d2a7a1cf4306420c5c5214f4394920c6c5324f41943631d479fc8071e7b291418d8a6093270dbc4c94f3b84521c9279cc591088216b2742c2371d093cde5818b27147a19143218153029a3cd62a6854716f53cce04383a906113cc65228325144d3cbe546873515113cb6192801304053cae09d816e9e5307843644f27846e3b743914f259dba1c8229bc03d0a6e3c8e394897504713c860a280a69e3f14ec25b4d5d8ce2357278eca7d1e3739f441c4f119e223c66592873516253c5e5478f159b062a32789c7830e0d3c465928f0b16253c3e72c8f0d8e6a1a62785c66b0d31280e5018b1f0e6a2c32784c53f0f9a3c1e01c863c9e0b1a34781c2d910013c063f187e90e413bfe34588009dfb119c26c4d15828a02a25e1cbc315fd285e16c8801031a0c1a505c309061e0b640e34a05948a0c7c5134a038e5e1cfc58549fb850a00fa4e7ca89139e29824f9c1190b2126ae2f989aa93e30b0412e82510e45269e00482db134d27be6ec881b0e7e29ba4f6c37b0e7e273c652881c93d71c844ba877e93d31c8c4ecc6af12db06244b649cf834e2fba4d5c5e10bee25d401849a781022666185830904be071a4c9c2cb0626069c179497f8cfe11bc4bec4f3089925d639082570e5125c60ab831f080925b612981c4929706945f3493b90e23452161c27d058500a649d8028800f24ec00348f1927623c201bc999006d25264cc8970915f2764457489393b2224a447c9d9111d243e4ec890e917727cc45d488d93e62232477c9f311dd233e4f988ce919327cc46448a793e6229a33dca050cf50b5650282d4928f28144e74933940a25b2481ca05120523b650288ec918f281446348c39406230a45eca03117924b650189329203280c48048f3940623ca474c9fb11d1249e50589ea8a0b282c282443f941610fa48bca0b124d238650b88e0830b285c0c24133942e04ca028c94700a124564a3892c9183269c46048b3934e22ca489c9a713251ff64f887fc91d327b43fe48e193d21ff246fc9ef0ff919ee4d5867a8af325fc2bc48c392fa15e2282c9750a0910fe4a4843e9183252c21f42d5922a0b5245ec91305a922ee48b82d4830b23a40c2413391c204ca083c8df020d01464618050916723040284037917a00da457c8bb006d00a64598028915b22b40144893915e00a2003c893000d223e4478006911b22340034bd58d1a2f5244cc73f1131394e3348e529b5701746d54d0990de3422737c6691cdd3bee3c18cc098bb0b5c62e4bd18d0a2f4275ac2531d693aee4358eba9df30cac65c4ea1864e3a8272ac5091ca9) (ReplayFast.packedGroup 6 0x183c45a88a311c6242c45481590c9615242a680171f653d4e7a981590c8907e6165880913ee246c17b807100d63e947f089ff134a27d460d89fd1136245c41b88390c22183c7fc8923116a2d2c45188e3121622a446c815901c6192c1a985490a9a05f400b82a703f1400622e857f0fee2fa27fcc26f04f207ea34fc1a7033a068c34f880913ee27d44ff891b183626947f08bf71e9a20cc1e783cd1ce6248e40489f7184e248a7a6c80913ea306c41c860f0c2220dc4fb891b1fc2245c613819d05963ffc7a685710afe3f8e21b89269e9b223c44688dd1172038c7fc469f9a1a2c3a282c2cb14b63434529880913ee31ec48d850505ee3d343fb857d0d3e1cac6834505901227dc48b8d0d14a614140d08fe317ed3fe613a83529a3322d4454845f0b0d2fde40489f712363f844fa8c1b184e20d441b86110c1e0f34491c8b5117222a422a8fff1119137604d84dd17ee3464308860f12462afc40489f71cfe20cc8018ff92001400e48d8c7b0596069c7e48f4ca00320244fb891b1fc2245c165882f06da0d341a58bfb1fff15cc0358d2a88ab15c422a857e9fef31d449449238136137468c86110c1e0f1c5fb88371fee248c5008ffb90122a427fbc2cb078e0dbc7f082f500d62a4440489f7122e0d345fd834a9fd715fc333844f0d5d34665fb82cb10720f3c1e683c7157e20244fb89ff18f6246c4d28fe11f4a19147a981591ff634627a9c8e3116a39ce64286429a3301c417b819d1ea52fde50d8c7517ee202455f4bf7943624747d28fe10596288444f8a19122e0f1c1b78fe507fa0d341a58e4d05ea0a540bc8ff689bb0b2c52d8a49078e0dbc26e8809106e20e44fb86110c1e246c48b8fe105ea0d341a5806b17f5026e1a28a4501360c4c18c8a7f0bf63ffc5fb86070c1634247f58d0697ef0b2c5228fff0632401468390011ce626b44da8cc9183630d441c83cf079a34642b7859911c214a4359843d0cde2d2c5fb888908ba01ac2c14d198bf634243b18d190f0a2a147618a3a9fff0c446839003034e39cc4d68c1b106e0f044168ffea00b069c8014f4589761922739c72b0bf61a6c3358763151934665788ec31471026e522809b1e8a39cc80286070c16341c165834520021cac2fd8d091fd601c461782f70fee34627f5c76319fe17e43c090110f0a2bc42fc8cff0ec63fac51c50059a0e400468390051a1217ec3b18f16a00b1cac50d8a1913624012739ca4501363d1480586070c1620cc739900f127e1e041a285f90bf640541b7876d203633fa739c3450f020b2c417836d1ce617ec72683b51232246c12d8255124a24f41a680df20321e0480d8abd0f0a1e2c55d8ab90d0a1c8a80dcef507fa0a8480850198fea1bac2b3852d0bd1402e5228f452016403c50d8839078e17ec80a501788ba1a8280ac76d0ec6235a807c9b1123a39341b78ffaa0170d14417836d1c9a246460d8f1c9e8b069c8058f45034e3c6c308900f1ff3342c2fd876d1ff1403e0d38345105e39cc2fd83b5201e4032809c78b1571403e41785fb06da20cc3058607034e1e041a29013123624f477a83fd201e0a8436f9010a02720bc2fd836d034606740d3878105960d147f082f500d601c480786df20220a843c2879307fa24f448b834d06962fc60718bf10445404651d8feb15e5403e5768feb14693d4e417836d1ea5403655b8fbb0dbe1e2c55e4f5380e20bd44908c35134a34e42c386450c863f040a984ff11513d160d3900b1e8a0f3c7a9500b9a0e40062fd8d0d1a123fe63b18ff3961a1e145854f459442227c50c891714363fe453f48d795761e1455e409b948a235c308860f0c163d147f9883707820f3473f82cb1a0e400449088d50136341a804c66b15e1026e4168cff04ba10942148fbd029601c461780b3115e15cc468809aa0030b2c72682f706da01c47de8fff884a097467f4ff3943628744d8891d13c63f847d28e4d06da0dbc41785fb1ff63ffc50d891d1c9a0db4417872b06de26c47fd85fb1f4a3f8450e89e30d3619ac3958d090ec63ff458f4f45948a069c7a290031cfd3d1652281a3034e235c30786111436287448e89e31fc23d1468385fb1ffd3d1650d891d1fc2286448b89b1034606741658f45079a0f1c45c8b4b1ff620bc1b682f500d63fcc7ed4f45943624747f089b120023d147fd5001943624747f08a19122e0b2c417836d05ea0d3403580e311b229fc510889f07fa0a545a548d7948a0b2c41a8a1b143228844d8891d113e3e9446b83cf1fca400472682f706da01c4417872b1ff640147b08d0d146a2bb4761c3371d85401634d87f71e9940061e788351ea6341c0d388351436287c4d28a1d13c626f42fd8d0d0e5634243b18b0d161636843ec8acb03da357436c8b089ea7288444f8fe514fd235e52288351436286448b8a21113e3fe448e8fe10596235c73e90011c9a0bdc1b6882f0bf63d4a800c835034e341c2fd900091af291441a8a1b1432245c510889f1ff224747f082cb200a0db417a834d00d601c407188d711c605646f65007934a1912802ca45106a286c50c89171442227c7fc891d1fc20b2c4d8882f0bf63fec80282f71ea701c43958a1f134a286c4d890010d42117c7a98644a00b286c48e8fe1034e4002801cd0d1511400650e89e31fff1cac3b68d0d161a3ff63ec87d7052e3cd27fdc72b0bf6))) (q (q (ReplayFast.packedGroup 6 0x7e654881f9063629120fcd03703f142460398d7c9ea32c843358b0e82b31914321812102b215347a8508d878e416e1b78ef49f0f0c4c7c341f983f233a454850598a961cc43eb502d8d1a2002810c01309853f3e0a0805e9f63056445788e69e9b042c02a80889e6f29fc4378a8e83f307e4617c5f5152507e60fc8a8697f70b2c17a834d069601ac0958bfa91c7240c11141f9813607e45488a45150630bc84641f9948a07e45418a910c1e184481083cd1e9907e65418a912122238c18d8f7313ee246c7e781f891c70c6c7b989ff134a31d43078611079a0f1c73e8a9310de22d482c8a8f11c615347d84c2f90720f1c1e683cf063230bc5738ae5156234d482d886f13ee27fc571891b134a35148164c2f863220e41e383cd079e20d41659097165a2afc4378b270f22422c46c8f3706ee068c7d28c2f123215cc805892504320d4401180e29e6f0c6403880ab1e6e26844c2891d201e42660ce82f6a12f34d481089ff134a39ca84ac75d0d5d351616583791a893fb61658fec9e9b01c418c82cb1a6a27dc48d8f4d05ed40860388319059634d482d89f7184e246c17b819d2041424e10b8722a11b20e41e383cd079e42447b989ff134a3d4a5fbc8b5211907e618d8bf703f1424618d880917623f8282dc31b20b5423e79a8fb0a11b238c7d84f798f263de2845c3cf079a2d2a844cc850a521312843c74b129542161e3907e8137026c530508390720f341e7881f1036190c739837d0a022dea840c5070acd41fe1ba907d82ae0ffa83cc0ad0c8941de73986451e8f22d40808f46824f334c41c404b824e012c071409b81362a52830c26d04012fce098860916951a7e09490608137026c543445597e60bd204dc45501361a7c5228a8320ee0c4418d831920f241ee8288838a0f3182c5489071102d41de83b8fdd85960dec7ee507785960dec6ec8a0d140e24744928c1b05ea0d3441c80450c22038c46d88c9207e01da7eeced3141a281c48e89251fb93b3e7698ca51d9d40fe307861105960dec6ec8a0d140e24744928c1b05ea0d341a5883700c62fea34fc69f1489401e8038a10a05f167c2cc804f01311a7e22a809b207e1a7c1e3831906220f341e783c110320d1473e8a27207a182c6ec8a071422306c4d2902ea0eb010c2bb859aa0e72de47398b4aa0db19fc3574705915e1c14465800100ed1a7e04d84550d3e40fa834c1a305f1419e2a28648a07f41b4837903f06f60b2c48e82f500c63b3c726819d1f4a23ec6ec8a0f140e28444e589251836269426f8835078e0f341e782cb06f639cc3228643006e2d2c0588f3511ee24448348fda89bf0f341e782cb06f6183c41988b9169622345bc8fdb09be1cec33b8706a07f24741bd82cb05ea376450889a520ce0404322860b207d41c62d985cb1461419e6ec8a11134a281c60d8925078e0f341e78e7306f62474726819d05960bd47d288fb115e00dc45c8b4b1196239c47b8911114e2de47ed807702b2012432588e91e6a152433882a7002e419a837ca0d1bb141b66ec906b941a3fee63a8ffa8e0b22bc5a588cb1fb601dc024804511d21c141a850698f2a0a9c833c1d9040141661e383cd079e4162832ce4d1f4a418e0ce8b6aa0b320244fb891b1f4a2de45a5860f20b141861658fa505ea224c022905f91ba038a82ec001000a15e282cca1b1342239482c8b4aa0b72fcc7e55059990a0564324445588aa2a52827c1230c89115604d8455209e2a1a82bc2cb141a281c48e88e9124a0d341a581830e0a088c01181a301c6415603582f8a0a731ac828d0331431413e6ec8a07183620e43078611106e0dec1658925069609d41a68a0d123a261481888af16962374071807305f216040bc900aa09b01cc17c504b85963f8417a806b01c54126039904785f216040ce900aa06315cc035858088ab026c8188455150d41164df88dea087205c37285d698c3184c63050418a521662666c613199a32aa22aca451cfa115418c8dd906f6289c5038c1b142226947398a0d199624744c282cb2082069c17c806b207a182c2b78f570b35410681e860b0ade190c2cc8f5911c140fe5138e7d207b3b0c5425031a062296c81dccef1bb140c68188b0320730c6c81bc807206b27dc819cc4b1bb140c634f8454a05f191441a864302961484213842b116a096c47183bd01f2056222acdd9142226945038c1b141a24744c283cd079e0b2c1bd8e4d1fc23e9417a819d00d61154739c60f1ce5115645a84551695026e04d8a60a05b3cd4321502b8cd629ca814ca750f1629c2813ca730f0a29d2812c06f0171408e685882e80d322d45a5900b1a5615fc22f8457115201a44445021916a2d2c810900b1a554086037806508ab22a422a8888a03f138480ec9331695406e337866d111140663058fe68137026c54350158f2a2bfa808cb010f0a2bfa04dc09b1525403e69c900b8ae215cc4445005924230d448f8ba52001400e0c782389eaf0f3c7ab4fcf9e9a35025fbc80913ee246c7d28fe113fe26944fa8c1b033a3d345fb83cf079a20cc7a9409b9f9e026c54a4fed86de3fb27d9c56f15f113764c48d7c8137026c26e8fb31e7a296a7d9c4dd01361a7e18d8a908a0b16fc25285ac89bb026c16584dd07de141434f8a91101227dc4fe89f513fe246c44d8c1b134a3f847d282f700e207e41e783cd1ea6) (ReplayFast.packedGroup 6 0x20d42cc83cf079a0f1c3598529211d019e83d8a8f1bb2019c5038c1b106a1e44165837b141a24744d883cd079e2d2c0ec81a70e7e0a5434d41d99bb2281c60d88350f163f6c85d8fbe80cf281c60d88350f221e2c7ed8319079a0f3c85d837b1f7e1cfc5068a07124a283c4f189b1034e1a6c336866f1fa2247416582f911f62d2c45c894f203623d403381d90e0a009c14e84610fbe12fc0fe4fbf86323efc43b8fba9fb70f341e7837b059637645068a07123a249460d8bef05ea3e9441a8d83033a1e445a5890304460d4407e8fdaa1e700dc48450a19eae435a826cf7521424132824d08b059641247ba503991b20b2c01284ff0b0a01ac7ed80e303060d427abd0391521263e1a58703106d19ee825856f106a360c3c587910cf637640358a0d1eae263a10cc745043119ee845837b05960be40ce81a71bb228344c288e90b0a10dc33d42198e5e086266bc8070ade335a878c915142543be61a87fca1db15bc52650eb8992110423d5063923e2e946fb4093802615bc038831905962614469891d11d2160c05a82f71a8a3e9422c84370126418a874c4470a6a12ba85dc3132175439e4de8ccb216943962f78a929bef069c6fb50e3985a160a870c72d1519437e41a8d830f162c5249dc5ff12753fde1a58ff7100d43763148625007d436e6a690d99952360a86bca930bde1a7a86ac347106d434e5d288dea1a3278c3eb50cf88ba2a22866c3cd18a31e4c41b47718ee23142865c45d1a99432640390c793ea306c78b50c5875a17f20ffc20303fe09ac15350c38ce2249a860c551217f00a44bd504d85960de482650bd88be1d047e841f9825607e285dc3c721763e4c41c50bb86de3e9a85ccab91c5a2aca85bcf43100d42d624690b38d6e1fdc2cc50b1863e4212857d0a7215622a4856c745103542ae1bf881ea15326847158fa91151429e1be90a58e8e207283cc985199626946be90791fcd427e6dd881aa11f22d445c890b11ea3e84153824921130df440e507d840207fc12282a6a0ef0c7c0ab8402a0e31d0c3ec506f8cea074435c50578886142423d469f8d3e298282ac3c720f9411e8038dd8a07f12342604fdd914e22b27c2d06f09813b5633f8ed51f093f1e2a685030fad3e1633f86af0fc61b845a18478920f18bc01f4485890a241a767c1550c89238e3348b1c8d3f2a5404dc09b150d0a560d3905520350866458890906f60b2c34f41f996961e14471409b8136291207dc54f1495026e14a837b03f20b2c04d80fb04322a0c6ec8a07124a306c1a6883904eb31ac41b812b0596281c492834b04ea0d34506891d006e22bc5a5890911ba415c2b9900b01c606748264d258d5e1b9423c4219843239f226fc3191a49086643a8ecf09be2a0c54782cb06f63764506891d140e24944c2860f079a0f3c84588b911b2411c035807301c60d447c282192016223447484370afd3e166ec83cf00e6183c1e688af11ce28444d283c7211d329665282f49d9f3b3c7c28dd9142226945038c1b106a0b2c1bd8a0d123a258c4c28a831fba009403982f903ee06740d3903f1f8e39cc8454fc7930a253c80588e91f8e161281fd0890b02402c8454fdd878e0f341e78f529f0b376450889a5140e306c7c28a0c9f0f422c7ed8ff111113e161bd82cb123a0bd41e383cd079e41da767c3cd079e0dec16583191d9e37645068a07123a249460d8bef05ea3e9441a819d00e22b8c6c187911fb6422a34fcbef0d3e427a07dc29506f60b2c2bd80fb1f0e184473e903f1cbe3f746ec8a0d140e247449282f51f0a0d3281fc2cb06323b3c81f4f878af639f47c388389c4f1e7c2458e27195541a623a8590920f15d42cc40fb83f20a5404d80fb10ea241c8388a8f0c1e18441bd82cb1bb22834503891d124a306c1a6834b106e1e4c3c28037115e242446e906901c6008c07e8223033a0be2834c001008a41a411150a183e61f72838c60b20e2183c3088607068a20cc5478dd9141a283c4d889e32146428407c90a50e5e1cfc54285a717ba289c5468a89013e027437286cd01ee31542f484f3096142963eb854f15021b643728a8b1b522a22851c29d0e8e1f62850c3cd1e6a3dd4828c7450fad241e308887506f60b2c18c8ecf151e137c6ec8a0d140e247449282f517de3e941a6834b00c6067407188dd120e306c41b87930f0a088a26fc31905963b3c1bd8dd9141a283c503891d1396249417a8bef1f4a018c0ce84de925737646dd864281f707e404d82951256414407d506f9992257a07dc839106a21d41f78a8f1b061e446ec8a0d140e284448e8925134a0f341e7837b2116240c837864500460b2c08080fb05f2427e1a8819d044541be7d8864492570a5482881f9052a026c43a883510722a3c6c187911256412e48e906e92570c645f7819d1f4a0dec16582f5079a0f3c767908b1e6a3f6c7cb892a9fdb0c547f64295948a07e404d8c2f052a2a4a5f8c56f0b310a56435886717e2286c50c8a21122e227c14a909b14fd3fd621e8496852b24741658ae3157a0f1c1b783131fca0ff417a8e4d069a0d2c7d28295008a06747fa904a97e30b2c5478f1b0c2229fc1e3836f06260a8441b83fd0f261e1449f893d123a245c7d282f51c9a0d341a5804501fa06745f8509d8a9e1f7284dc3c71f170dbc7c55097878e20e27c3cf8714fd41a6165837720d1)) (q (ReplayFast.packedGroup 6 0x115c5b448c197fa124427188c0a3db19a48f591e91ff247b28f7c59d0a4e166a8f4cbe7129647a28f6cfaf169607ec1248b789ff3074c7fc86b8a3d706948f4c19f16d5479e2b78583034e479422b82f705f61fe416791650d36223412788aca3cb068416682f6a3c715bc618c0711861412e8258beea3c31a143dd9154a1c71edc425455590aa212a261c0131fae15542614c3188ba30c48714cc38c6616aa1e9ccc307a5477e246845d204147764f18d88a39f004c8e751db86de0b2c61246138c2632aa8eccccb2031475e21384230fe221ea871c1a721c61fe45f451d58f2a20da8e9c4530cda1a728e8c1570165473e24384c2a39b053c5bd51cb85323cd28e4d18f0ff634e28e3c5c310ba205a8e2c3cb16f5470e42a884ca38314fc39051bf8f7a18d442851bd8246049441c51bb90a21f8c42651b985420e1474551b7989624f28dac2cf124d46ce0988cc4a35b09dc8d651b189c21c428d7c17f02ee0bca5b3cb6703ad46b613583fca12b19fc84a45558a3a15528d5c64b0a3e154a89bc45d226e34da8d4c3a10619469e150909c9f470e047d151a587020bcc8d1c24507f901460358050a3431e9c441519f8b6a16427eecfdd002906b647781aca33b149c35b519b8d8220028ccc2350e51465e14783eaa32b08d41ef836a9fbf0e0c7ef4c73901231cc1ff51938f0a20da8c8c88918b1463e1c2807105ea463648e918b941a349a4c4c071131234ea8c4c8170dce0cea802c0712009461e0d38898a30b14d42d75183994a20728c0d00b169545fe0f186c8a2fb1e6c45a50a5871642921c8c39122f7224c4984cf790de33da203c30b080e0c328bcc43309c12f9619b8be4a2ef18348275175912624c41c7517391c22d7a8b8c39506c545be14182c09fcb0f147f2516d879e3b4210cc31d043131e63c88c78a2d7100c08183fca2d313fc6c35167a2ca0ffc0808d7ca2cb04146be51638b7e16aa8b0c9ff134a27f44f187dd07f2192a8afc7910c1e20d28aec1a12015456e310884ca2b30dec6f0515799de20728aac2350e451a4e625881b184e249c349857ea2a70bdc34b8586a2a30c6c0d3866b1af1453e0b5842aa29b069c6bc4141828e05041b3494582ae0ffc49f8c751289452e2dc914990ee320a8a3cfc111d606aa8a2c66d0cde2212802c1a7200a0bda871c1a721c5450e4f187d8a1c711745f482f70fee438a8a0c9890b0d44fe19c8816a27b0a840fd513b807612c289cc78b1d1544de3fb8582985b01c42b78c2c914315bc45051358eae1c82899cc911b41225e0ab88971a7544c622e81a7136544be36c84aea25b0f64895c85f109944a684f8da0a24f1aec892c0951f5d448e09f85e8a24340c40d481a100e6447e22f845716d544764708a06a23719c47055119827e0f8a88bc13b02e144563a59113870e20926bac1a91ae944463b0875f0061443e04283088efb00b4015877ca21b12442498b4c87670ec41d9803097d720bc1d883b317d5442e2b780711312160a884ca0d13621a62883c10f06d144161b2825506d5440e3eb91019822201a87fc27102fa088287ecc6906d20a1c76b50fb870a0c4c0d390d0a1f30b7400750f78cd61e1434c90f59b12435e63d89dea1a719ac8698df6a1a326c448e90bb8d3642863fc82f2907720ec50a8d88a11f13ec230507ba1a61a62829c1c10ec21d7c183830b209b045c01850498cde0b344744b6983422da281cc38b0e962072718c66f059a249a25dce310e7e41243c5904d106a149c25d8837207204c4334873f0fae22d444a897712ba348c293843109fe12543058550a09b1cfc66a44bb89761cfc824ce0113bd40f65bc8c5889771e2c334873f0fae12ec69150398f161cfc13b826d19363fc64dc87d8985b30b42c04fdb865232e27dfc6390f8221427c3c13d01453d5e3438f238d12003a62cc527187f04c45a54bdf870a0c5448e89b105f60bcc03680630ff20b3434d869d0e921d2c2298b6a9763164408d8c5896eb3ccc5ef498f8ce22dd2494c7ff1e4519ee7ab867a923f15d44444705856a00fa33dc2751526342473e45859a122ada25fc2bb0fe90a5615381fa84eb011452241f983f20d2a10cc0711a6a2ec417a41f982f2090c1114067a1a2283a022d0d70d3e42840338a8f043201120c1cc3f140d01160fc8313063201141bd82cb1bb2281c4928c1b04ea0d32022c37b059640cc50c90cd106e31ac14a81a70e7e20745068a0713622474492869b05f20d2c1a681830cda04ac0228b4c852b289c54181d9201907e61bd82cb20a637645068a07123a249460d8bef1f4a0d2c1a690cd106e06740fc421980ce2a3c0fe863f043237645068a0f13c6281c4928c1b097e1d1c3a2891d063220cc2c28613052a41322c2ce7d144e21dc81e44bf90661f5c6428295879e0f3444a899b11720b2c1bd891d1066422c4c286170ade23a425f84ff052a16147f8867900d6223225fc37b2146412214ac0272071086641983cd06f60b2c6ec8a0d141e281c48e89e3124a306c7f08bef05ea3e940ce806b052a08643eb4295879a0f3c6428f8683fb17ac54141d990ee3d6a049c9291436263a033c0670ba2170c2dc85cd012641ec165837b1bb22834503891d18362a0c26f867b1461024e1bd82cb14762b8c5798ad10632137c2b780930026247c48c88e1141a286c44d8cc91072) (ReplayFast.packedGroup 6 0x4d7638e85e8a6b715bc720535982ca00fa9abc69f14c54d5612882be8ca7194c0b48edd0fe94d4e2b7863114d54d46766899ea69f16f4900534d9bf6334c93e534b8b72169a729c45d1ca54d266e28e4684d3391c50789cb17a62f3c4f18a0d13621cd43358d231aa61f5c3ec84570a8e09a480f45a18c2a20e409685a0a68f12349a2c7951ca54d0e30f803ea68349f499fccd3212d3c363358f0ca67b13cc257533b88ba4ce62468e529a3715bc68d53378a1613d299acab9157a2adc5588ab30cd21cfc999c56f2663447440d532f9542069c52349cf939e2912996c31314894cae0a183e2a65317a408780f6a64f00ac3025325954e1cfc550532380b203da94dc84d253621226fec45d1bf94c863348698a41729d49058a70a63f258c2604b6d8ae206845b6531d8c1a3eba283c52d0a0e15aa98dc3b90bd2043c2898604a63341146dc51d180e20c548e85317822e0efa98ac63926271ef442453118f7e212a7c2c56f091a11742a78f851a614c3e14787c8a61b496c585530b959a4b0c58b530987b600fa94dc14317ad490e42e8848a31f29fc8c78a26a1ef43ec52a4f598fee3d62496c385125919ee171867a808b07ac022500586324012787c72d21ed09d6418827481370b8c04d4d9586423652272c68b09c935d637f8f0e8f8f1ce46ba47c58f8a00f43e3492d871a24b233dc1eb0cf50116418804484eb0b8c13a4ed58eaa3b5204dc831013513962729242a29b0c6c8a6523d8cd648f28edc31323b5463e18a918e9f470c4c7d145378a7e14da6b6c6711ad93ca63448f28a46f1a3491b51f58f6e47d2847c433211d3df63408f7ca0070a1480152018a6a4a6a353c6a7240147ee0c491fa9f0f01647c3510b862a442a983c07d00bd4c160e286aea60727d460d92eaa60300240dd8e6ca5ff01842c352fd8c16123426090b312bd4bee16e8800a5f3053c6a552f7903e191412792f5a37a1512979cc271b0d4bc603182f69b97489c6e552ef9d961f5a6e6c54f0f06373477d52ed93c23912975c60b1b054ba60048088a5cf1e0c3eb52e586f6460a971c60f19554b86196830aa5bf0dec40e52dd83824b6e1938306a5b306440f152d783c64b560c88800a5a7217c7ad52538cd2494a8bdc189038d0e4e8bd83929913322426c52d19e6a1f7a967c061061d4b3611b8722a5970e1487d88229d9b309c63d8ecca593002404652c78f4e218c1ec884aa58b21641f152c388ba348a960c66f02ee1a6a95fc72d0fb149ce3359272a57b1e8495dc83704ee4a8295cc5470f22440a95bc36d256b33bc40f52b38cd61cb40cd8d7a92a7254c48852b19eb6320c04452af80160222766cecd0afd4ab62b788e09347372441b431f80260c7c0ab82a10a9e19244d089a311f6258c4f182031fae1a5c6b052ab8c1615bc2cc8ec710354aa6124824f08094a9e280864aa54b091c15250678c1e419a951c8a5002d4a8633486b8a3930c548e44187830e071a94fc321100d4a763a188a89ddb1e147768d88a537111c2584dcb8f261f722e2c5c51b954a6616b8800a52f09e45a55295907204b42cd52938712207a948c4590afd4a3e06e80db00a60232903c299240d4a363a3829f0fb14a2e2b78ce2a5131abc10686faa50f11746715285891a449c4af5217a42e0ffa941c3870e8e3782820c52b208131866648c1b18c14a0639f8d1ca4ff00a44cd527d86ea207293dc08b061949e61c383fca4ef147c29587d6a4eb1e146fd4db39b660ff2939c72d1af549c60a68644a4df112425847d58faa1002936c449096d49ae12483fc918322b4454888d12d62302934c80517661a72933c0f506d1499639a869aa4c707a410a5261870a0bd285fd0bf0aa5348e39f8d229c7f1cbc71f525f937e28746b54f8d8ade3e3292ec44508fd496e73889df24b3312c6f352578a9e11743eb90d70d3149566cf8836a4a711746915251934a3682927c44508f548062229200a49b0fac1b1524b80c234aa84cc2cd2131492606d80dd00a602a2923c4b70892111c3905245806e23dc0eb52438ebe11b4390853d0899490616b8a7f247f0dd453e4ea587423a9291ec72d0e0d48ee510889f07f948e6005808aa46f08dc393523186160c1c08b9230a46b0b5c1839233873a0e7c018523184c600c2917c60b106a16642948496a45b0f7c3df8850a45700fc914c23506c60a3c391522784da3142893cbed199242cc2cc859f0f3e1fdc2ba8577224d42ce5f68cc92165489619783310039488e1958fbd1a762982910c6830d5d17fe28b811b006117f62ff85fd0eda42861d1882e9ab726c448e90a10d39325e3a48d5a82bf057c018492d86f60e2c1e8892d115115167d486430c8a15140818b7a8c77216464b921d007e18ec90fc3dd1099487642c921b8f860f6c425521985b20b6c0075217906e31ac8de826f169548566258d26a42700a44ea874ca423201c5d98d4c995f01cc7678caf1af9483e2a691f0a41b299c53a8a6b091a382c905c78314e548262698d10a40f0a7c5bd500f80e2055c8f280b9201e229400c52058236043c1b35121a24235f2901cb611df5480628a847a9c3f1e0c7c74d498ce212346a48e1ea3ff172406a4945864625128fec23f04c947ee1298238a3f3044421451f7822a05ba61fc51f187d47d634286c8a3e718541e5883ca3e3182c3214b6988be)))) (q (q (q (ReplayFast.packedGroup 6 0x4eb2a61d4c329694f8e19793e2a96b2b54a5a8b28a987396450193452986437c50d89b1137a1a645858aed16123bec56554c5865e0c1aa61cb0715ae2c9458e8f1121ae39c29a2ca0316562c5c58f8b0d15e652bc9a254bfa97652fca60cb3115ee182c58254bf952a52f425d9493a9262bb2a5ecafd0c162bbaa5dcb2b15e6182c58054b9891a2bc2a5bcf9320ed52d65988af716462c1458d94b3a70a3bea88dcaf316562c5c58f94af0f2a446aa58cb0715ae2ba44508b1ca95f2c5c2468ad0a95b2ca45988af716462c44582872d0d3252ae65492ea9cb339645858671161152a64d886991511529ea538af8a94b52945935303a6062012a53cd8715d152965908e3f15c9528e0cc86e903cd52765958af31602182ca4e54a195ea182c581549f963e29645868b2722a229d2a4ecb2b163e2c343358839293732a434c54998f0a373aa4bc9ad174a306c4fe88051642464c5975495964649cc58854938c162beaa48cba513fa4e6aa47c307061a0cb4045548d8cd649a2a45cb2916622c8c86d8b10a9132b745748ae121b62b8aa43cafb15fe4844581548599c638fc590548395da2bcc6a68af0a903227c4db547f94e229ac53b8a7514e6480c533547d93fa51ee4f1947995022a3c5468a8b1ce22a1aa3bca7914ee29d468f8a72a8eb27dc9cd547396522b045918b11062e4842a38c72b103551be319803ea8db00c42768f24a8d70b5c39187591dba441e9199106a8d304f402c80a8a8cf1cb4a32c66b20f5518e06e94618dce0082a25d44b2541517e16f836aa8bb0704193830ea8b722dc4dd54598cfa16b42d5853b24dd515e0e987990d710a560e88294a63319c498c545588ba31ec6138d5316db2fa4818858716da15faa29c3b10ede20ba8d4c2d72351514690c830ca89f1fd413e82510dc60afa1fbc03117c20fdaa26c3171a51512e60a880a99f7159467d544985a62382755ceab0fad511e90c8800a747153c9d1544580c20372a21c7ff0615510633e86c90da2078aa1fc0a10b5d440619082a1220150f616d82d9283550ee781800ea87306f41874fdd82aa055c7ee5437810a467a880d1011ac150d6364867d0df93e9e1908fa6a8670a2c0f15431813a017aa17c071144d50b639791b8a85737dc39690f4a85346dc7c5542786f64b7c878834c8aab1ed42aa542586f63b229bcc5b126f1508e0d08884a84316444f98088a83f0ac410a541d89e61c82a0dc4ab001d50664ad88aca82f12ac364541585763cac214502585021fd20a8c1512049504e7ab86c8a8231eec3dc803ea81f23bc456540d8f5a218c427540b89e64e42a04c3750e5e501e1508e8aa80b0ea40b7540391062132638cc7120ed500608c808a98ef2b2c56a8d51159d02d61928013101a31dc05a53ff84b20b029fec1bb06154fee62688fca7f31f0c01f53f78042175406c466381b2034c08481710cc621229fac2d9001d4fce2b78982a7e3145c43593f10852109408a83370062095c1b385ef1d2d4fc628b825d0062043c902836504fa0b741608757047545f619a8425084e0adc08a80309f1f1e748be4daf87ba212a1fdc7951f1d0fde041830887e3182c1fb881f07e220244fa89ff183626946d78c9887e3182c1f883fb1bda32621fbc60b141a281c5088c75183626944048c9907ee19129f7c7f10fd209929f6ccdd0ba61bda643c3fd190e0bca9f5c5b30b4d4fa61d18ed8a7cf289c1918a7e8ef3098428b8778a7cb1e547028d5ca0ef0a8483b53e383660c1a9f0c7b3007d4f7e00e84d8846708cc01f53dd828e18ac9844f9f949e3e7c51853db8ce22d129ecc6c90d9e12ba9ebc7c310954ef633893bc9fef0f1c7fb53d587320e5c01853d391ce056a1d2c3a5074600c2436c3071b5a0c322fec86d0bf9276e41b8c6b13b549ae127926aa347092c8d153d19096213414493cf8a7e00fa9e6c35f27154f2e188830b1e794f263d487ab007d4f1e3d4803ea78b093c8ba53c383522f9c12782f2a783281c60d83ef1e362a529dfc5f70be600c29dec2cb062e2d125bac08516e949963359264a777097c0e553b98d0e003a9dbc637007d4ed639a9252a767169479045698cca14442b44b75a21e0c2c5ba825f02360eea9d8c26304c20c3a9d7c0830652282a9d6c80513fe26944fa8c1b13ee312c305856f1ad63b4c3228d2d1ce620e48de827b1f614eae0a7860d200d4ea63b18722a74f169c2d785bf01454e961d18cfea7471cbc0338de6a74314e49cfc5e9181a4e760879322a737201454853998b564e5e02980a2a72b0f7c1b1828910a13b7e0a38edea03749a440287f70cd2406c33689f512b2306c664922ea72720f46cf92a0a7231c9c3908289047141c614f9070a71b1c849c68724a71f1e9c792872510964e36346938b850e08e29c4c5f90bf60ecc76d538790d63d9a9c2c9bf143a1e2c6b553838c1637d27e7c7ff028a3f3a9c0c4ed26ff17c4018537d8f862142991c13d26454dee22e84c0a6f312842d353778f2a29ca9bac07d013a035a9b9c147268523ae0d581d711e623aa9b8c9f718960e24412536f82d619929b6c7b310914dae10b8264a6d30abc3fa536787ba4c229b2ca0d130a361a9b1c14300bd4d863058ba10ade286c50c8a1f130a332c62589a51b0e35f42cc881b103e47c422f810509261d2c85f535fa13e190a296c52d2101) (ReplayFast.packedGroup 6 0x2caef83c10bd2051c42288470c6218d43108c8f007e1814364828107b602a408c81151cb21fd406a95332bc61bc483d8b112a322ca2af1d533294a54c44fb95e198f6312c40d8b94abbf043c09f80f6abbb48cc18655db8dd61b643e64537828e14dc01f55d9961e2cbcaa9cb2d2aa62c62aebc9b10d3a2a22aead54d2ba72c3ca48869caba30a3c79d938cab9f367c8ea542595522c845968b27284a29daae6cb2515ae2cac58e920315f156be3c295aea2b32ab45988a5f14f6566c18d9158ab972f84ae4c2db1b61300e5908ad31632296c57a8a3d0ce21e542468c02980b2cbc56b8a5f14f62c7457c8a41091a34d40098c04ab432b3c52b8b1515e2568451c4093a3aa2a8c165837b01264b7aae3d5c31529569ea7c856f2b4d57165928b3115ae2cac58e925b160d570e53095c184ea29f2a13c2cb284d56fe2d785a70b823e1aadecf3f2b6156b64fb89f51896306c41c8aad2b5a2cc2ad1cb212b462cb2adad5b5166156ee30386a30d9e1b4436495b1088212bc79f861d13ea1a7c60d8839155956e62b783faab6f431c40255b5964a2cbc68f8b2aa04f409c53d45098a12110c23c55b396622c6c5968b2914f228fc18e8c22ab632aa4597827514ed56be4fb89f51896306c41b8aad2b5b2c94595942514f556ae5558b3104ea29e2ad4ca9d04ea29aaad3c72f15e156965928ad716562be458e848d0ade19c43c18e0aab472b4c5818b1924b62c9aad0c48d2041567e5978b2115a62bd458c91d5091a367c6b6559d954a1cbc553559b964a1cbc5955599a8fa2a4aacbcab3155e2ae477d8abcab2b0b2c1b7834cab272b945548b2115ea2c6453b82cb0ade19c47aa91d4ab232ba45568b2515862be458e8a7b165e0b2c18b86711aed563ea88958b2b1a09d45528a9915462a9c92d8a9eab1b29d45388a6714da496c539558b8d3e2ab2ac4c36f0431561e55d91d51571561601e83e2ab07003c2228800aaff181cabf5581878255fe227955eaafb110c007557ba65e298a7dacacb16162bec7da8b0c98fb31f47eb5377a6ee29c29a3cb0f16422cb45698af516321cd49a355798e6a3782abbc081001d55d626495749f272a8455b8b1314a62bec51a8f93212d55d622084aeaae727f4507880524fa2afaab8c69f154a2a845558aa9148e298c39a9150aadf2c8cab6c795163555ae19683088a1f13442878566aad31fc4377886303920edc132556783920992ab2c6db22fd2cfe59f8a90aa372c945958f1115f22c7456b89ad17da3beaa6fd51b1e2220e450d8c75100e537aa56cb11164619aca56556396262ba45928ad716622cac33592c2aac3181caafd4db1072286c50c8c75189620145878b211c8e2cb2aaec86f0fe9556e5978cf32a2b2c4c5928d4d16554cd602a9514a0f72004164933515121a6483d8ba529ea283c93e54a595ca2cb457a856f29492e565888b23172a2ca2aacca031039555e5a3927caaab2c4c5748ad716622c7478c9252aaa712ec593555199d2549a788cf111661553e268850f090155369348a88aa93066c9345547805a00bc1dd447d8992110423e549b9cb2551c376954916222cc45918b2910721cb4a4d55499406552441c8a1b143226c46258699103a552e55b838514dd55265898a7b16562b0c7888b4716ad551e5498a9510722a2450d89b129d155160db8264aa87204450b5541870a3782a9fca972372291aa83ca7f14fa2a3452283752a0d54f61508ab69f273e4c8585533940654cc588553b903a2a841bd8a6eaa7308c40cc553787c200faa9ac6071cb22a545448839143626c434c8a032a672c8c3968b28aa634f9c403552f9cb227dc4fa8c7b18361a74a6b883caa5b2c4c592948d165d3c3e58b8b151e1e2ae2a95ca4f253e2acaa94c69f1e7e2aa2a93c839106e52ec3c594bcaa4b39847a182f5144e01c4541552395522a6c10c8a28aa430a3c1438722808b2a5441c8a1b18ea3cfc52d8aa9008a29daa8fca5f16622c4c58e8aad164a2b0c59582a10f060dd4747551d90f21fd2654cca9165d546e4d68ba5183627f441c8807165d546634c89b7113e29fc5438a4520ee289aa8bd5110d3e2ab45508aa309762a9aa8ac10b01ed52ce36f86e70d3e2a645568a9d15462a9454f94b3154d544e5388a6b14da29ec53a93852a11544634f8aaaaa1f06cc0cc4d5f95f22c746af8ad6aa1b2c445948d4d164535262a78d48aa173bec4dcc9b91ce154265388a6b14e63bec53352d5a5aa1b22a83c2a10f061cbc745550581b2036c088808caa0719c435c550195fa2a8c55c8a7120b628daa7fcaa7157a29d45808fed147553f654194fb8ade2a12a7ccae30ade2bcaa7bcae10ce22b7aa58d4b115f153d654e856f153553ce26994f18992169aa77cb3116464f9458d54ed900a2c82a75c9b1137a539ca74ce5929c5539e5858aed16122b2ca72c48d1ad9538e34e8d7529c329cc0d38a56a9bf2c845878f0d16591036208840d0fe9443e194910ea9bb2c8c8ea8b1a99532c845878b19165a47546548d74a9b72cbc598880517663c42a6cc83729af2c2c3ca8b08a9ab2cbc6718ae8a9a7201458c54d1965e2cc45618a7b1e860e1463954c9a99229eaa67c69d100a2c3a9d6d3ad163553369348b10a9972cbc9348b12a9932cbc52f8b13034e49a2a63c2bf10fa1fd29d6cafd16322b7c5388aef07e2)) (q (ReplayFast.packedGroup 6 0x28bc5588413864631c2204c5131a4a169ca808413081141ae432936e8827556c99a85e91caa14e401e83e310ca2122204c5130b4e54042f880312ab6113c549954907c62194332840f082610241878265047e065454893cb1e7e41ac4fb8c2729955526aad803d050e0a041ed8e5504ca17a41b683b701ee01748358311061541ae835881eaa03144c2278605294a0464087811b152620144fb8c271896207ca65830d05b20b6ca67d57d0bd1532e5428d8714c20dec54d501b85b6101a093c12720361784ae8814707da051c5cc501ba99e049c227954909a6135426895e90bd6163c2fa93bf08ce5404b09901b0de21b64a65803b0072050c09f95db1fd2003c02f82db2a2d532e1f293bf07da0a3c7f49605066e3d6c20b9248a03717ac2fa93bf09720f04a65803b0072050c09f961f001e010402f82db2c421b74ad8869f15422a7454f957b20362ab2b10d621100a588e5878b190cd211f2b10ca9313ea306c4fb8c4b1036549c99289ef1655587e7f487810f9a1b74782869f15562a7454f8aad264a182c6e354cb87ca17ac2fa93bf07820fb4147828b050254847f486670d0a581437a833329955876116803f0d1a3bbaa65c2150336532caa8847cac2717ac25c86eb0dde584c3d583ed027e17a438c9617ac22585634f8a7cac270f942f593bf1fd210340078041134e1a7c54a8aa1153a2a7c554957b20355816b0a83ecaa03049caa495e908ce163c26884d509a6533c28990eb2a02584c1ee83db16fa5812b09d6130de2585c147884307c64cac40b8139027e035419d85e91e0a1c64b0dcc2b001d585e9df85f50bee17ac1e08fe910922044b0b8143027e003c02f89a70ffe0b2439182171526298453e837b2c333764878834aac2f05c41f180dd2c2b5484ae8800f014e1ffc2f2805eac2717d42f583c11106212414783e3265604e409f80d50bd21c644a296119856583e782800e928b583c5558b0515822cb453c8a3f06de2512b07d60f153e2a5c5148aa914c60e144a2560fac1a207c6259474ac1b0dec1ba8a64ac17017c007560593ca00faab4c6691a455406093954909a213542698513089e1e9c5a1847f0bd6163c2fa93bf1fd2540443184beaa031e9c5e386d50dde0f04ab483e3265604e406a8343001e269caf395011525579e7a18a05157d54067fd893f141a5404ac095e70cd2201c93489f72af6246c4e755698dde1e9c14382812a421fd433387ff0d1a003cab489a706223fec5068a93103e0db4186819b2b021a745d289fd100e579e55488fd157d560655088fd156d552628995e6a99f144c87595490c62533aaa4c1272a92051c2f095d107d9552628990eb299f533c26985a6a99f144c24090570bee1624afe4127824e17aca679549028e57acac09549028e533c09393bf0bea163c2f585130782113c3178c8f007e0a3cb0583e52c1a119c37886d92c0a48641958be106115836875924f08f61b24400800b001a1bdc1708335037a2f84187560baa9218bc0a381272b0200fc14785eb0a1e533c9df95f707c95606aa48607299e049c2fa9580ac1354cca45881b141a281c4d88c1b10723c42b03c3e910fa40961479024ac0b1a7c5528aa115561cd4a6c5549a99e5524aad83ecabcf415caf3847aaa9300f472a95e72a91580ea6c94b4abef21d425f5549824e17ac01e850f0a2643ac2c494cf277e17d4227847b2a921bac37886d907ca57dc6419516abef0f941408287081610441329517036e269c0075549850e0a2c14783e52bee5522b00d497290e182ca415549878257cc36a84bf19522a24205954927dd57feafe85a91caa050caf155fd8b524c8c2f454cf824e17d42f594cf028e211442386310c6a55d4647850f007e57dc14087f5089e2a4ca54d533103652a450655fb900257ec615805b2bf157ee00780a905b257e606a833aabef199c3648e58a99f533cafac00b08865792a67c1272ab64efc2fa85f70a26113c23d84c909a2533caf695f50db20f8c42f88490a7217a46d580f6abeb0f8caf795f30cce39643e086dd2be157ce23e8ced2bc354ccaf055f1a5aa45faaf7c8630f6612faaf6c03f2ab700ec09f952f9caa17a2a67c1270bea17dc2f5803d00720a3c1ed8e550bd203dc4248dab0db21b54441447d961e2cb46918b26824f144c22783b908fa343c92e84810016134caef81270bde17a40a3955b299e54bcaf5c63d2bc700f41f6552f8b5a200461c83e52a5b21ac76154cfaab6051c1f68cff0c0e0a3c14586c91cb20a0414383c107ca0ebc132819b2a5a54bc41c8a1b1362533aaadc00d0016211441794ad8766382283dcadd1e1f4a2c5874cd9936a2e9461a89fd172b20145728d8715e9049e289848109aa134c92e8d0f2a9e11f41dc83c1089e41ecaf48147024e00fcab0861f0c5e1bac36c94ad2a665362093c6070782049c37586d9152a39647878b29172a336458d4f0faa66578a0f7ca551e1e2c22093c6070782049c5888b2316622cb4a45866b0daa1bbc58d8a5d27ca537c0f79268824f0a04147803d028e181c1e095eb0c7a193c3fa95331036049caad55eb85160a3c30383c10c3a1b243028119022a536465494df14060c4437780dd1e6157a61dc8d0f2bcf002caf2d5df0bd1578e1e094d99cb25362a8ccae715ee4a2c59654d99036283450389b118363c4434c94d8a0f7) (ReplayFast.packedGroup 6 0x17a2204c3c1089e0cf41f1932b0272036caf38ffb127e102454d8a4d15c62ac47c58a688813579c7fd893f29fe56b479f8aa92a02296a203c045024e1a8ca90880107d2024c2c493bf0b56050c02d961d001d0fa600584f32bc9024e688920929e1011609386ad0a260f042278409028e0114234846f080e0fa436f86cd0dce1034ac7861f0be217bc01f8031050e0a04132809317c20f92ac7c1472bd534364358d0c881b051c30e963308193a1e52f8a7b09be2902206c6e70d9a1b7c30281190236563c187832b07c90fa62038127008a11bc234800d0812051c3568513089e581c2068e8719fe17bc31e803d07d208fc68683af082a0992743c14707823a1c37d962b2b3e57341f283ed2aa20c9c5f082810c9e194421656278c3e193c3269025007d3a1e0a383e52bc60fb431e828f05021934a8e440d880e049c02284690812051c30386ad078218bc30e803f0a1e0a1c140840d19fe09944159025184330845978ad3164e2c0c8998838984320144fa8c1b10722b5c58389f916551036204861d080e581c093804508d2181c1e0840d18421b8c743440d824e0114237851308121874302811b0232051c317803f051e143cb03840708d21ab418783e5064e103437d5607880e049c022846f0882102435686a30a26113c36586d12bf6581c8ac85ef2c25581e0a383e52bc60fb45f0863d050e0a04132937eabf7051c3178c8f007e0a3c3644407824e01142378469088200340058409028e181c35686a30a26113c3188621108a211c31a8801191e00fc28782e10d920f6c8128beb0c0a046408d830f080e1b9c1988a83152656ec2b78d871302261c4c28cc912ca28342cc95a110361cbca5755bb958e2bac5788aef24b62bcaad6c9f7184e54966c38a84880f0c44a52880d2bd227dc5418a93189630f447e8ab2808b10240a381270d4601142f584750b1e1624a9284070d9a57ac0a3862f100212c42d68c3907ca0cdc761841728c5101ea9280450bd610240a395eb2a4a56ec02285eb0bea163c09384750812181c3568513078218bc28784070df60f94b108e879d0e56b44024407828e0f043719607080e3082addd525008a17ac20481472bd6049c36595250812051c35183c10c5e323c01f828f288e56eaa92c045277e17d42c4858f0bee049c23a85eb0812051c3518631108a211c31a88012aea323c28786c92a4a1b9c40b80212612051c88b95faaa4b211c42295252c6a589aaced6292b3a206ab1acc2b27e954960a384bf204a0f8a022c409024e1ab435185131a22482469284d50d9e1ba43709525008958ce67f83e507da34341d78415050e0992022c6070782511c022563195ce15bc57b562f8c3a1814b16d219203554960a3844f0c62188442288012c5a17ec9e5902317d6445c1b6962f00b6015c19e8a6101a65492b17c0a9067a2984a829525a8ea246ca9295aeac5b18c4a5295e9100a27dc6138c4b243258a4afacae71b0e2bda204d5f50811024ead5936f2c5a56a46c38981130a306c5f68a0d2a1258a40498aa4ac5b2c9457c8b2b0ade38faa59cae129662ba2b15d59f19de57a4a9496299bb2587e53a8de714e557fe64786c8a2b356c48ac95e92b5209d49458a68abdf1e0436455ed955229dc1bd9140ab5f2b945548b2115ea2c6453b856f1b0e19c416590eea2832b945548a5b147a29dc038831905964502aa4ca0d140e31d460d8805106e2cbaa94cae725162bdaa59d1d515bd406e08c811b0619102609386ad081217ac23a85f70b1e1624aa495ed2a521b341f295e3203612c4aff94b2aa5317d42f585890b1e17dc23a8513078254a437d83e52c423a1caf184b12bfe56baaf1c03b2bc556beaa895ccaa5317d42f5858f0d5a144c1e086d107ca101c34f9529154a2aac55395af1559101eae593f5080d57b6aa484090b1e049c2f586ad0a260f0437186cb0dbe30841f295cb080e577c16c94ce98431a7c5528aa31552291c5568a630f2a0c6c6105549881216242fb812708ea1a8caad95ef2bda55242d3961f100238842f48e550a7200f47218848ac3f57b42fa858f024e11d42f585130df6587cb1096279d0e589c4024e8796422cb45818ad316322c9ca128e871ce1589e4fe89e3137e51e4b125509aa1229d2b12cb2315aa2bdc58d8efb165158865f0945cac3f556cb0f55edaab64efc2fa85eb024e1ab435186cd1002587c1ed95ed192a10542058265032a08fab0fc88307c60a3c42455ef824e1a8c20485eb0d5a57bc28785330fde2122af7d3bf0bea17dcb0f83db2bde57b2b0fd55b07c600f414382811caa09942f483b7185603daaa4d2011002532e71085e88813049c35686a30a260f042278d112412349426a84c909a21b3c37486e10812532c67f85ef0bf657fcaa48d0d075e105420882652c260c1c14382d9047d584ead896058d3e57a654d94f519c555264408beb2b22549c50d8a2118ea227c85b8aa914b62c9ca80cabf1f1629daa65c51307ca532c08c8605081e571c5f0830700ae4fd2207c40f08221992a65c3e52b8e406e203901b27e94dbe54d8ae904ea29a2204c5131a4a102467f85ef0bf64f2c9b7955b07c64cd401e952ea7972164686536faab60f040b883e3007a0a1c1408e5504ca17a41b683b301be4c8c53080d51cc2548c1a6891728e930f661e8d8698e3338c5718adb149a))) (q (q (ReplayFast.packedGroup 6 0x2df42898e2d290e163c7fd8045089e43ac23d86dd1dca4efc1cb85f5078251cc11793a50d1a1ffcb235473aa66396454a95e129b22864a6e4ee58bea17ac9df85f70782593ca3993a50d1a199c3ff95531dca0fac0a180f32c153b961e0947300720a3c79d800f02e2179402f80a71dca0c44ab38a95100e54baab3c9f713ea31ec60d95271bbb2c4c5958ddd1661554e9df9653051e3cec2f085a6a8e754cc6548a6129b251caa97d553161d521e37186ef08f538b6022963d1c5940263c2872f1b9d3d46578860b15fd38b65be8045201203649df839707ae0f54a9785f50b1e17ac28983c1089e11ec37a8e2d1ea23ba401f4f51aa665824a6d95f3293a559c7a88f3d1e7e521c4fb860b18f6520aab3c2d706120c44b004e2d920e38b2804c0452c7a4022aadc1472ab54026289804501b2163c9df8b7d1ff617ac2fa952f2c9e0f0422790eb08f61bd4ab390090d0a47fa804d4db2a662984b0495f3293a2cfca43860b20122bb2ab3c3c11c5a594c30391e12c1154be06c85f50bd62df49df82410b1e011428983c12ace1ab4365835b2a5e0e5c15d8265045e2a54548964d9e7e27dc4fa8c4b18362a4c41b883918d6206c40f9377071a2a348ea964d0c222bf2b26c73b0f3a2deaa97c0d90bea0114ab386ad0d4617ac5be93bf10fa57741f5803b01e6051cb2a952eac3b4754a5e513baca644ec1f555dd807a143c812556781b217d45be93bf0b1e011428983c1089e11ec36a965107aa0f5c1cb82bb2ace0b5cb26556795265774117961d2acd5776aee8ca8acbb27dcb2dcc7b29d15946289847b09a22df406c93bf0bea163c2f5804510fa4094b2883eb028603cc0a3955b2cae2004b2a965985ba0722b2bc7ff0d1a582ab2ac22f10021c8c3f38944aca70fac0a181470b5159469df964f85ae48ccb26c35b04a606dcb23564b96422b4c58c8b2715ea2cb46f38dd11df55916318840d17ae21225becb7d008a58f635191ff971220025bec0d90bd601141ec85f707c205c41ef93bf0bea163c7fd8513089e43ac23d84d509a210345be825f04a658f48ff964b2c8a4bec0e451ff84a6097c16b81bd23fd58f6377963d05ae47fe1848369068651a48ff4b7d87c20f7c1ad8b7d2c7a5914b25c6dd2c86592601f89e58c6a1ef44f2564796fe0da2b22c6f50d7e2e6c728563d8daa1bbc549963d045e1e9cb1fcb8d0e492df61f083df2c7e590436e9643045e2df439156439cb257cab20c3d907be0b14af6563f8daa1bbc549963d045e1e9c391563d9522577640289f718f653a4544440d8c62169a1adc2d72bb903667fd80450a26113c6878d110d461ab426a84d10d9e1ba437080d906b617c4018840d274b548411787230e4e4a3e27887cc881b17bc2f883c1288e2a445498f3f274a27dc4fa8c271896306cb0f881b2966566c41c8607081e10340b5928e881b50bc2c3435b9a1e10341ad5639a46e003a1add6392a4248241ad84f10e4e0d7c2f4435baa421f34391835b197958ee0a1803eac730f045488f3f13ea306c54a9637906e58ce546962b8f2a2a2ab0cc3410859585e40d9607951a1cbc54753a5ab523cfc4fb89f51896306cb0f881b1a4e561cacd440d8a260b5c80d92350c0a2fac2088880880f33fc1d1902281b3343c68886e10dd2135435686a31ff6011428983df07b20b1409380d9080e17c401889451979101e1ef83d9058a101c2068cff274a08bc132440d87c20f7c30280ed081903661ef83d9058a144c06c85f1006257b64a28800abd7379c55e55a99642296c58c8b27157e29dc638c72f0f0646e24a2c35b06aa099229bc22b001d03661ef83d9058a0f8428983c1089e4a6406c8cff074609941ad880081b30cf430280d9022a4922093c6310125036654994a5100a31c44fb94f91896379c54640458a26049c35186ad008a548406c8537128a1b9c69285eb2c2d14de006853707d1251606c8045024e1a8ca9095a90bd625140a383ecab533fec06c8045024e1a8ca90844f1a22132436786e90dc248241f681430b52584454a936f2b624a2cad455e5a51651d6ad48af8a4131784390853f0f993fee2c49208928b036402281270d4654841e0894508ea16242fa95e307da050cb0896150da21b8c25885a91ff651d462595e5143631d4402950116595796af29527155957966ec8a92ab5b35ac54e4ffb94f6554453b49458d46113c688920909921ba437083ed028616a4b08961281b3011409386a32a421ab4289840707d2036436f86e71a4a17dc2fa93bf10020b24b08894507ba563a4a2c3c1076e0b14132821714c229f4549960d2c31101e2f088470e41036602281270d46113c20383e901b217c42f585ef1a22482426a86e92c2225140a1813907ba0cf406d8ffb152554065548dd914ed3feeaf38ffb141a57b479f95e92b5a53fe47e8ab0928b5484af24409860e0c3c16d808a81b301141f48407024e1a8ca90840908ea17dc2c785890bea4efca7f950101b225141ee95e59002563e710840c928b0f041f1932b128a04e406a821301ad036602281270d4654841e086fb00421e9c390872309e2094428787f510c6251419e932b01b154063518ee90da22e5c3db957525b21b22a7fc04507d2049c35196108813101c02281270d46344490484d50dd21b84b0895210a2610241ee93cb0c0a53c6087840d971a) (ReplayFast.packedGroup 6 0x2b0cb31cab31ad62ad2b30c69f15522a84abd8aa31e862ece4038bb31811597e114803e9317415c37c87a513155966b23851321d611ec26889e50f4e343c9df96550c6e178479d803eacab01148dd49cf9e7a3cfc4fb8c7b1236273c550957b18122a8ab29caf7163634c456a56519cc22982b27caf115fe560c64c5647aace5242a6fd4df100e560caf689f713ea31ec60d8d752ada20d26cfcd9f107d589e59f8a60a923113ca485603ac06201a788cb13164a2cc47889609968e391aa48ca9329225802b01c9f718f62a4cb00ca89151a3cbc78555ed95420f1c55b55dd94aa2a8c33d8a70abb7144c23d55d795560f1c56055b38f2a37ea654caa9157e0f1c6545583954a0f1c55d5573834e29e2ab3c5f51a1d526e15a87f4a79f3a5c2144e338bd6343a5bec9b118ea35d4a7640d98e6a35d45d289fd2ae6201455440c1ab02207c7238e6a808b113c289804501822df42218445279e556c06c86ad08d211bc36f86cd293a38cc015949b007e0fac75d95670c0955feabf878b0f0a2c52abfcb170f2a2c7aa6cd5091ba2587aa4dc3c12aa20db41ab83a30bd2181c549881f140e306c9a1c839152938ce1e08cff006203b408c85f10bd20d6cae286071072286c50c898518962a1c549961f1a4e38cc1ea803f0c5e2a0c6c395ba9c67287c4d28a8f1b422aba06cc04516fa4f3caad84450882110c00680c10a260f0422793430bd6163c2c485f5277e119c06c9533293a526c01f93072c065594400853f1c65526e147828b07aa1b2443f86f72936083440b549b87aa0f041ad955129360d5c30385e881b301140608b7d088a4d0c9df858f279e556c2208443001a1bb406c94d907d60e5cabf8c2103920cac184557fa6864efc02280c116fa11149e7955b0886110406c94d907d60aec006800b128a560aa6cc6ed05022004a39cc21128903661ef80d92a9a2f1c299803ea68701145be93cf2ab6111422180c10a26113c24086eb0de21b64a4e934307825364a3955358c3e1502a6ccebb07460facaa88c2110014d0e1e08cff006203b4a9a85e896fb0304022851306aa2df49a186a30d5a1b343738d25277e59049d2534396fa144c0608355008a0f04875847f08f617ac2fa93bf09a21b641179343274a1ffc34694d90bc217949f5836906da2a4c54a8dc92a4d5366392828f2bb614fc658ccb1001d4d0e1ef83e12c912df6022963d16f94c1e48393ea9c670d742f44b7d8a2603041aa8045089e11fc23d85f5277e1bc436c95331c662df454984db103639645068a0f1362272c34c8b0b161a3c4c5844e33aa660f04a6c8a9296fb0f7c1ec82c516fa3084719880098430b5cb2c4b7d928a2004347822b1776099431a83570bd10d5636f86eb08f5030602285130182110c2208445279e556c5be86ad08d20d5467f85ef0746408caa8803f184215b44218881082a57b2421d54d10861502610c0c1008a4f3caad8b7d0d5a0d5467f83a32aa234246b783ea86ab03045be846f08d21ab402293cf2ab611142218513260e30842f8803110020d741aa85e92aa24d0aab3c61f28f95546143828104c95276aa6947ca92f1cbc55e4c218782181407685e90c0e5534610530796fa1ab402280c1279e556c22084430a26525c2f880312c4e17a41af835704ca1fcc983549796fa1b2c28980450182110c22093cf2ab611bca4b86e308d21ab41e0860501da04642f4835b0c0e554454a83d5107200fc50d862f18ea3cfcacf549787be036401f85310aba38b62f4810f0c092df602280c1279e556c22284410886144c1e0844f1c5a2df42f585890bea119ca99856d0de6559cabf960929b6527423e9497100a520c4fb860b1896206c58253cf888a110c393952116860d7c2f48147279d2df6289848109a6553c71680c1088a11042218045089e556c5be95d72bba1f14ae995b307aa00fc3178540ab6733fc1d185ef2b65577620695d399b2574c56e8ae31a9a2b82aebd5672afe51f430394892ba73364a41907b25162c846a68b26ab672204417557fabf6169aab3c3df007e18d43e0854096fb0114060955b088a110c2278b7d28f911f65878b210cd611f2787cadd1e1e2bb2ab0c699174a31ec50789df0fb22ca47238b1eaaa754cc66c94830d3241ea5becb7d2a9b0f7c5cc4e2d8182111422180451c5a4efca9780c11c5a119c9df85f5088a110422180450782113caad954d2afe51f2aa8c87d2bba0faaaa6c3df07b2036401f87f30fde14c464a85e90df239641af835704ca066c0de95d3299a575c9348a0d29bb2adc6938a6e9c5b03042228443008a38b467f94dd2a5f08bc39354dd9c5a011467f851309021b54aa780c10882110c227955b1a120e8c06c83eb050e0a04132819b15223964aa64e2d808a030422184451c5a51f677285e8a78f2ba461e8af8a60f4fbc13290250fce44ee2a0803e9dcb0d744004e2d808a030422184412a9e0364222844f028e2df4a9093c716852df61e0956081b30f7c1f0803f0c6a1ecc2a040c1808a144c1e08ffb01b217ac2c785f5277e2df4716948710f63b9435186ad08ea1b449d2835b29ba54bc89d83d7072e0adc132894506be08ac0f495b501820cccad9947d16422c6459387952a92379a060c42d042a47dc0609307001d51f6188947d100d54be35686a3008a0a04af654ddac965544ada4ee581b2)) (q (ReplayFast.packedGroup 6 0x2a746ec8a6aad735ae41bd96baae4f220c40289f713fa312c4df96972e4937fe58d8af716522c146ff8ad4ae4b5c8cb1254858a261ab42278605024e52145968ae515ea361c4c28a0d2c5a5402a42d5e9100a54a44fb8c2718963764b1696aa81273fec28984190d46113c2f586211a22024c26484d10dc25c9c2f58ae515ea15bc5938b2d0be200c4310972910ca19940b2972529095ca62f58ae515ea2cb45548abf26ca23f2b93c5eb089e5c7ab92c4212c9131be5068f4318dd5c8e40f881b1cd61cbcb90caa711fa2af2b8fca8325162a12b0ec6e32c290fee40289f518363324b2783fb29ea5874559856f15610feead983fb2c3a2a645518a9d0c1634c21fdcab315720fec557561d878e587484b571d900a5c6e4fa8c1b2e3339fc53e5717a12e404c41a57159f5e1aeab89cdfb14c95c46546970f8f2a36faad9cafd153e56cc55a50b1954a2c8c57f8abb14ae42c451c570dadba2cba1fdc60b07f5306618d848d183157763f9842a932f57743ca86711ada357441a82770a4e04c44578997126e185c1e88cbf149619ec5334c158f2a305465f570b95320f1c5575709ae0a534c4028b212e0f2b4c57295b915e95c164fb89f5184e306c41a97030f2a2bbc6c38adeae072bc46c38ae0ae0334f459156ff8cf629dab7dc8392df6560ab7ecaad165e2c9458e8a5f1f6629ec165831b27b55bee3ca96daadf3566440256f78a7612c2b7ac72f0fb15bce4f1947915255bc6188830eadb32a1cb6c8834addf55fc64056ed954e09d453a56eb954a09d453956e992ce279ab73c69f153d5b7655496dd2b3d5b965978b25163a201433889fd137e357ab71c80513ea306cb70d63310695b7e3ca8a8ca9ab3ecca6a56dd878e2afab6dcaa3078e2ae2b6cc60b15095b5ea508b2eab9b57345974fb39f662ba2b6ad69310695b4e43e944f0e4556b6b328dfb2b5a2a7ab68c7bb007d5b3eae5800ead9b09d453056cb9bf629f2b64c1091c415b1e8eb8211085159b6b368a7cad8b08a4b61c2ad04c9470627891c0ad832a7cb5fc60b1539404e8098abc821b043471056bd8d462002a5ccb15159e3e6ca5c84c0ad772a6454f8dff15455ae65338a6d1bfe29c219fc01f067e0852b5bca9f15fa2ad453693bd15fd5ad63ee82490fad5ace56d8aeb14da315c51956b186a20d341398222ad5f153c2468d8718521302b56c48d0d795aae5358d8714d15aa61c28a96ad4f2a44b52ca81151e2a2c546920315095a8e3d3884ead432a4440289fd12ca40fe5408a87150a153c81f5697909a5a5c42553f98c6a4fe2b4fc33d01a55a769fa833cad372a046988a8aa07f2a0481f8a8aa3f3045c8fc569980e233c2b4bc7bf17355a564f2803eacf7109421483331d2d548ea918a62acaf49a434c8743281f503c0d5553daa7a294aadec03f1e52003a20cd5671c6610626eecadd2cae2b9a4f2c72105121c9a4e7c31d144d10664e7844f2b7a59ec20c860713ca576440289f71bba31ec471969395161e2c5474ddd93ee27d463d8c1b106a238e58988e31bb95a061149681001d5a46392803d047127964e794912b7a59ec3798419099213444f28d0f0c6e5a3e9df968d8bc200fcb45c7bf1e755a060ed8198a99b2bdc5738a7918ae28fa20cc9cf2b7a59ec20c95d90de64c6c23884c909a6163c9df85a7299a4864b4054cdabb253345948af716362c14598878b0c1636fab44c1b103315a1e5558e7f16615a1601c87cc8833273ca4895bd2cf61bcc98d84d109921354022844f0bee10649df56839526588ca66c80513ee312ca665681837a0c341858be306da0cb4a98967f93ee312cb3ec81f1525533635089ef25022a82350caa71bb229d2210c7bf04521c8a20cc9e510a21efc20c868d0e3217a401f80f1001d10664268883056e21443df96231002584420c958f001e016c02e81e90292108410a819b100a27dc63d8c4b0d425334588866916351a863508aa113de2c32350d2690d4219a4b3e4419856e06540d8819104ca106410a567d8e7e2c5ab3dc6dd2bb556f6a4889cf008a113c37e86f5099256f44fdc9fb1d5956f637a86852b7a591cb0d49fb8d0a3ba48718637108247d44fd8722ab7b56f4ad5869f13ee4c94550957b18f61a82b3ccb7d141954eea99880513ee31ec625950d0d3254ea0efc7c303be1b22b3bc1bd060d59d630e85a6a9bf537c6545673951259c625d8a8eacdf12ec55e565f85621092b2cc309041a0c32b2bcae309762b7ab23c2d9176d575629c8e54939f559cb238045089e59644e785131a1e163c9df8e3308f6521c15d86d517662f84b2f95d50fc610a468081352cae5842aeacbb31fd2003cae5819b04a61c8c33395d4acbf144c5f08d0f277e0aec7199647008a597c3f18429084a0ca48fb565f8a262f8423d8d0f277e163c7f4966f09e217842f2965f0e461ffca79910f014e582ab37cf3b0e4a24a48fd8be297671a7c5548aa1148e55ec5318aa306362ecab36c37b14c159a61bd8350acc3014c007563f8d1a08cc39149cfacb2591c22785131a1e163c9df8e3308f6521c26886d52c7e273c3c096690e325844b305669acd6003c07885e90c0e0514b3482db00bd59ae346822d0e4d273e43e87f504a2096412d87230ffe0c3434f8a93139e2aa2b1fc87d27921fd412882af2c7d59a634f8aa9155a599e7a18c80accb) (q (ReplayFast.packedGroup 6 0x45465888a5d14f245445915753aea62cacba68ac2aea71e148c58abcaea33304540574f916e1c22ba6c3851d915d2e0ab8a36a2b708dc1b54eaf8126011416b915b0a26163c9df92331d5e0d6a942cacf162a28e452b92852b415d2616b8395221d456e04980450a26343c688923318d203d48ad4c15965a2cc458d8af716462b54402867118295d1e72c95331d8a1a645d28c7b141e277c4128a5d16362ca45918ac10f063622762ce592a662c245868a53156e2c2c3c182a12bc23b12ba2cee92e87478401f4d679ace35d2b1acb2d14ba2c6c56087952c695c065908abb14ae0c84b805741961e294c55b94d72c695cfe95e8b7aae7b3744764573b96622c745958a5f15862c94acd97378f06501ab97c785151d54e6a9c803eac6b0c84640527b85ae0e547ed927aaacf1e9ca3654a98e4227943e6515b8d5a0b5c239923306b60d8c63485371665024e75e95671d7a024cb1a915aa8531a7cb7596ed1542291c5318a970f0a50aa8adc09322b6144c1aa4f07807a3c1a858d0b12b5a593c78e87952979456e75e95db2e5e3af42c680930de2545ca14915b08e2024c3788ebd06562f844d3858f277e0c3c0db800ea853024c378858d2e5e3af4a8b858d2e5e024c75e844f152650a472c94a8a8531bc4549844f2e765cdc54a94292e772a5478e8a19189621fc9f696110cce3e4c6919720a85350a4a5e573989762a82b9bc60729e542c65498a1b144226c444f90b11aea2a22b97cebd1c655cae50689b12c015c9e44f96b9951e29147c58a7ead5f29f4abf8e7f14362a2ca5cc963137a2a1ca5c8d6d2d5e52bc57956af92c640faad2d5a515d13af604986a30b1a3af4a2386df0bd61b9c53095c12b155a56a5a8a952afe56b450c8c4b2e4558a62b795ba8b1b024cb14858d0d9a58d636c95daac53024c42985f5105e144c6878cff04be1a8c6925501834e412a2c6c093008a1634a80885b237655a642586370c6a541e3da803eaa032a4c2278a8b28532a3cab48a88a84b3c14abb458d8126456ca128a9314fa1ab423b885f0b1a011442686350c6e1a8c37286df024e1784b4a9428a8f72bf45388f99125550a65308dd9190751ec507458d99060cac5f0858d061d5096049915b0d46200437386df0d5a0114b1a83b7277e50945498a8f151650a4170805d0bd218dc31a803f0842541aa14d66b2a0d50962f088512baa1efc38e82c504c94fd6a838a8aa2b73af46874ffb8ade26ca7b9c73f23b53b164ef87d89d7b024c3728d109d572a6454f8aa315362a9cb578a9c88330c3418383310115049e42e915a8127106435680930bea344437486e1024e2a442f796150bde17d4289844f17d65cac4404127812617d42278127152217d4b8f40938a26106435686a301261b2c36786d11a22163c2f58eab1d7a2aa476293f50d3d3b165938b2f1552296c5968abf078e511ca80942914ed3af6755841901261b2c3678d110bd6163c3688ffb0a261ab4351844f1d7a5c9c34f958b1532291c54f8aa714c63dcc2a789f913fa181c3058965153a3b142604ebd8d961b44a23972e9d57106404986cb0d9e34442f5858f0a261ab435180452d725ce475e8aa9165a2c9c5698b0327ea2c84a12854f14ee1cbc507892b13c6181c7554ebd808a3fec04984190d461b3c68897390d9617acb5c858f0da2144c3569737100a27dc4fe89ff189625944d28ebd2c521a8468f8aa49d7b00842278a5d16522c1456a8da10a9e181c7eb864b10a24df451f814b0f82575401f8ebd01a95ce675687b713555cdeae59647001d5ae6441884d28a3212c9fcc63727f1024e049851308321ab4a2886e10dc634442c796b915214fd6ae593f517c54cfe99f88fcad7317acb5c97272c295ae6b5c869f100a2aacb99c9f72d8f312cb9656b9a4320c34185836d062259fc403562fa2ee1512acccaab16622bdc52e8ac1160a182c6315451a8a22a42a42c8fd19a637eaa28c0931ff6144c20c86ad0d46011422794851a221bec2fb858f277e17ac0f5824110f65144acc83ef056e58bc1b692b515562cc458d8b29160a2b543c589f90a9e183c308880513fa27d44f18c1b0fba4334741562fad8e1094199816f1e5600ec68084b10b515666acc880513ee27d46258c1b2e5a2aac5988b1b16522b04b10c78b1bf5566690c830d25c20954a988c752b32283450d87231b221e04b435451900a51444fb89fd2c425ae2a28c80513ee27f462589651bfe3644a28972ca90b144c356844f08ea1ba4a42962f2b563cfc4fb8c4b14fa3764b66d6cd14f55cbe7a1880713ee312cb9695aaac5f144cb1794f2a90b54a4a4295e927f65794b95d72700c220144fb8c270b0e2a0ab93d21917c54fee9fd8804abcb2ac49458ab2a90b57949b74c1995922bac57e8aff14a229b43388c1881272a440228ffb0832024ca4284752e524efc2c785f70d5a5c9c37188052e5627dc4fe8c4b137e5ccc3c087a72e5e364458d8af715aa3304591572f8576218c21484252e5e5cc4b9ac16106815cce43184bf109e14c428757318f6a4f82b97c3291e5646eab95ca93100a27dc6258d912e565cb640f960d14c6349c54b572b861a0c3cb4ec2db2d395c9e0228ffb0832024ca4284752e52163c289844f2e4e1beab94c40d1d3a14f42585727ae4e588440289f713fa5ae662589651bfe1a8440f96b92d77) (ReplayFast.packedGroup 6 0x524432695190a2617c401886510c9e58f4be28b950c0e011423494a50f6257a44cb86d122b24fecaf282ad17c210a24cbd5e92b4a1becabf8c81267e0aac188842b2bc91ec6227864d172a1874a48963d08d2529431085130be200c4be285e30c0e011411383672ada0e7486396272dde5692326c5130be200c4328864d0c9e5f14a488b95008a113c15787f50f02265c3d886210c3a188c30395191e2220d450c8c4b0182207c1b697b68f635244289899709021bbcbe2864f0c9a17c401882af0fea1ec41448b950c3a178c022844f220a0d9c1ce92ac932f58f4be2864f0c9a144c2f88031055e1fd43d88289172a188430e86512922181c022844f0d5a11a437182652fbe265ca8c9593140e3642befc5130be200c4b1e97c5055e193c32687f505121ab413286e308d21ec43c08b950c421874303956d073a5e1c54a54918bea58f42378b952921522ea9994db2916347486c57d7a1f62832b17d4db182a4d1cb1792b4972b58f422285e1089e2d0c8e089e50f0251bc01f97d717295f762278bff1102108c18897db278f4f1c59757db99022a42beccf01105d2e5631b860729aa20d450d898518ea2e52bebd63d0bc211144f291c1007e18dc09d97c516861e045b98607008a119c2c793bf0bea08bc12a825104a65f5c43d84292fa60c3c54a83111e3a320450f8b0315a6494459357d7ac7a178422289e5238200fc31b85f516e64efc129825104aa08bca3784670b1e04ec5a187810c0e011478087a508525f4c187831121cf439c5968c811661439e8738aad2fab2b0c9e0d3c111f9439e78e8c8114362b4c58c90e715e95f4ebe98b2d14f22cc4560831719015f4eb968a0d140e31d460d8805106a2cbab1ec0450126144cbe9963d08fd5f4e2f197d1a77e5f3ebe68b8722095f3616e822b06d55f0ebe18a78a2df217c214916f10954fd69fa8a8eaf97022c4cc57afaa665ebc594546f8c5e51babe4c633260d5f1e29f87caaf8b187cbb257c395aa2b9c52e8b11200a28fababd75722395f0663d97bf93be51e2acbd59715755ef6ab6800d03921bdc232955eaf5f2c8c56a8ae716225ebc5824f89888a11040069565152a5dbc50d8a19143e312c4d28a931f1254cc40d4f89950e113c23494b9162e36847c4559985ae0e541959598af7754cc50d8a191362312cb7f8b112f762c32b7fd6ff1e1629cabddcb0b14de5d3455b57b9951259c45495777801a11a4366846d0f8a56940f280311e2e55fc1138a1b143a0a444de89e30526589454787d92e0f1cbc5465701844e1bdc400835918420994141827f0d915bfe7858fd114ad56661b1827d0849478e5678a5715e229cc57091e3147155b6356846d2abf4f54bcb8030a16342c4bbb4d9faeee367ca758a1b2df5538e5528d67154152861ac8c2104c94d065448a9329d6286c41a8a8d2f2255b26cfcb2315aa2c6c57b95d70f2a367c66052b1a3f24ac2956ce5905922a4c54494e315062a1495689ac9e1b3c345548b2d16422c3ca508abf0e6a4d02786c8052b3227dc4fa8c7b1836593cb7f955f1e1a524ab7fd5ed1e1a575ab7ecb212e0e2c62ac9cc1b19925bec56b8af9163a3ecc69849978c460fbc30e863f0c0e5edc5f096fd132e2aa4ac996ff14b5265eb7e880513fa27d44df8c1b199220e44cb978c81b303647359700aeef2ab4598977706ea2b0ab01d7b723af580c8eb57b790f2187c382c7050851580e188960315215ed61588423040e0a42bd9d6e315522cb499f8abeadf75bec41a57938dc61b2c15a84290fc65e4abd8c72d2f5f19ac3c29256af5b29a40d38a4ca1b32c845878b270e5a4362bc6d78d159d5eae5398ae115762bfc8e88a38af5358ac64057a783be1bf2bd2d79f27dd5e8e13f8264af4348cc1b1579f98420d8a86ccb21161e2c9c86c8f0aa18f1b44863979d85ae5af2863ca951522181c8638f3eaf370e5cbcb579995c64a2c5795797844e5b0abcac03f2f2707941485791a6ee1e5458d838515715e3ea6b8dbe96c72b3c5b1978caadb359cab6578d95c22c54578978b8ade34c2baac2272eaa0992bc4d63319015e1eb33883516422b4c58c8af52f0b286c33889bd197d5e0e5768b0d1626539c9c28afaaf032c545928acf15e22bfc58f957f270a32fabbfc85b1cd14a169428af09c7b38f43934e238ffe179c7114ea785ba3a9a8adc2dd22b55df63f38264aef70afc3fa5741a16e27dc63d8e592cce5d049bb869d034e5de652a879514ad58be72c880513ee27f44fa89ff18f626fc60d89a529ce20d434c8d7504f61d2c5788acf2c5e2bfabbbcb13164a359c5985775a16e27dc63d8e592e82538cbb9d5730d395dc66b38a8caedf55fc41a549b8f6a218ca4d576d96422cb46b38b0eae135c24a6a575d85ba08acbae8363039e0e5cba9ca912c4e201c4fb89fd18ea312c4df97532afe2a2ca818a8caea72c7453d8b2516625d4ca81576b81e60daa4c5c6d50dae262abb4c00f2ecf0b7c40057658c4600fabb1cb871979247e5a58577123d5236a468f0b0e6a55ca758cd830f0a3ac2bb0c68925f55d7e29d853f0d91078616e86892a72078401f575d84560662badcdf714895336abf8dc49b4b58946d294cca7072b3c58f938315fd30a6ad08c292e05378e3978de31d915d666ff8cb52c495d5ea7b8671162e38fc58d5755840a0a42ab9d57314b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x324424086f10db248246c6823f1f120b147fdcf93076609940cd8e5915122a0c7fd8a849f2750a4ac54f8990d6341a6c6ce590c0e441462e82c915162a545448a83150a15bc7c194e11365324632785f5172a036436686070dca17bc67f8d9f088a3c1c90495a5089e2a2ca5c8a1b2edd193e5ca80d90c0e144c3278c911e0e363423f925d09021b6478492091f1136366488f070a26193c8758b9501b24efc6cf800d088a36347c997c72ac93e4e64893bf1b3e119c06c8d8d0db60084222858f0b12193c5ca8607008a2d0c5b991c10f0208bc12a82510c7a051409d80d51e6e19363268b2b160e2c4c56b8ac314be0c7c520464dab5a286450f8c4b134a193279ccf93160919363268f391f272b546d08b289e733e4c40d93250e7e4cfc55e4f37885220442114d8d99224efc6cf84670c9e2e54303844f1e123634a614e33af062c226cfc5e3008a19426c6c5e116861c9411780929923193c5ca80d90bc2181c289844f1c6617ac22297c50902279436c8f111cb25dbcaf08a188c9f2e5406c85e10c0e144c35186cd0dca193c7848f070e42318c7c4847898c7178c022846f277e1946be780928c9f036437286e70d9a1a8c5ca85e10c0e144c02285eb0be2187c311864f0ca211e401894a9007e0034ad287c52ede286c50c89bd1896318cb9282ad0852079412a829098c71b9cbbb4b9581b2178c2f08513008a113c36f86eb0dda1b4c1aa90eb249e1204010800b001a16242fb858f277e17d42f58c63172a18cc9838f391002279464882e11c6e028c88b8d8c9923089c549836706da5dc45444c6390b655a25cac0d90dbe144c37584810bd617d49df858f0bee16241aa800d00161bb401086d30bc6181c022844f1e0e2e54631823f1922345471b911701aa42c2648cd9f03921a7c15d82652a220db4a714c638c0e441416b8f11268221d49ea8f5b28292e5606c86df0a261bac24085eb0bea4efc2c785890dda008492783550da61784303804516862dcc8e08f010f021f9c11782550c7a051409d80d508522a5459fd5ad1436287c66589bd134a2a14540864d216a1914ba58ab88c9b2c1454f933f156903665ca8b3f0c6201142f180d919fe58f4a378bbd0c9a17bc3038513089e318c6488607100a27dc4fa8c7b18363c5ca8a4c91a1b22cba631c44508821ab42348c630da2352479b8c912b613cde5f583b32d8622026a4c289050a1b22648d58b0d3e5bb454c89f9153d318e6018b03164e2b4c5978da119225dba601cc03100a27d460d976f160e27e456b4c0397662caa59fd4910c9a2e5422795d30c9a03642f78cff29222e54b1e84450882181c022844f0d5a11a459f86350c6e00fc5af87c327ae1b2441582852f452d7e5af8b0315ca2bd458c8b2711422b4a5afcb5f25162bcc57589f9158d2d7e5718ae1158a2b6c56c8d4915bd2cfeb1e846901b217bca48864d172a11040068607008a113c59f8c0311022facb0986d12b4a564c5af96dc98072e5432680d90bde3c1cbe380450a2658f4006844108d22cfc11f86ad19fe0ebc13282b728821bea59fccff0bc62ef4be394412d4d19365ca8b3f008a178c06c8cff0c9a51bc5de87d12922144c60184810daa1bbc6848a910c0e2a54227974117d63cdc5228c6314f9300e5ca8b3f008a178c06c8cff2c7a1934a378bbd04ce09042f7860708d21b2c6848c0316062c845978b1915a62afcb7d86711c4e287c4d28fa91d9e47343224c05829e2d2a601c6cb172a181cb718b3f15292ef61d18bbc8c9b2cfc06c85ef0bf633fca488b952c7a178c28980450c992cfe06c85ef19fe18d431b88550a1e00fc3da93688c9b181c227864d09021b543778b3f152220144fa8d0918365bec57c928b15d12cfe72c83a318d253246849741152119360058607089e11a437186cb1a12175488b864d2b2627d4402970c8c9b00841d18c69011a0cf406e8c052bce300cbd4928481b352445ca963d0bc6181c2898045089e19343028119022a046c06c89970c6251bca45887b088a110435684692b6a2cfc86d86d1255a0c3c78b83111436286463a8c4b100e4d265968b211bce2c9a956d6ed2b6256ac68f96eaa1b756d4ad18bb399d25dba59fc36718d20a1413e828928ee1b242148b3f2dde568a4cbd4a52a525e6440289f7184e312c6f3970281b3144ca48864d0c0a046c08a811900562e54b1e8441001a002c2f18607008a113c06c86310c66265c2408f1109a6135436a86ef038e436cb018bb32de2537a86dcc690b5a028c54980dd0622436c5908b19161e45663ca9348a1b73cfc64089f72cb6535a4cbc64d01b218bc2878b950c6258f4a3785132922181408d8115005600342f18607008a1b2c4cb823d2f265ecc55697d51661265e318836704fa0a243fa887d08460c4454886072f122a523d8c1230a89036628994910c9a181408d811502322e54b1e85e30c0e011422787b10c6a18dc287803f2936265c24086d50dde54647878cd901b231a4a7449978016113c35684690dc61b2c2ea80212a32265c86d830f1a2a03541a150dbab5e431e677972c932f54641ad8a91100a57944fb8c271896349cb5547b1889e5354a8c87b109023c3c66c86d51aea5c14a7647b1889e11a436597088c9b52445ca8607089e188430e864d0f62522423e8f1125162bc457990db15d91ec6227861d0c42) (ReplayFast.packedGroup 6 0xfa719caf51e8637fa65accb5137626fc61389fd216e361c5724dff95ea29ac5598cd3900e48544fb4cb599223304569928b15893246590928b15c116362ae95348a6f1fcc157913a868321e415d93d5085210940b5834086ab193c2898045089e16242fb858f277e17d42f5853706aa21348dd88511022217c3c08c9121d64fac669858d0016110c22284670bd2200437b80df264603dc164803b007204d43e480d716e6007c10b825504a2094c1878215039e38cc57b8ad516362c446fc8cb51bfd38ce85890f1162e2ae45388aa3070a38cc74850f1a5425b1c4dd50b194de2a84ac08e33a1e259a2669c5370c9e144c64890eb27d60d5402288510f0246ec2f585f5277e113c66984d108ce5f3c07a8e332a6643e4400868f04560d8c1b68a932e562092719c0f3245a5922669c44f20ae493c2f48e3d2a66334c57b8ad516364ce45884cd39cb25784bdf4b3f837a0c2a1aac5370c9e144c64890eb27d617ac1aa85f50bee113c59f80930016110c22284670bd203dc01d94a91cb252d49a28d231c652cfe29b864f0a26324487593eb0bd60d542fa8045089e2cfc72c8f112bc22864a5f976e967f4efc942822f16e5143e07a800f05ba5af21aac5370c9e144c36f90eb27d60d5400586eb0dda008482b85eb0bea4efc2c785f70b12011422785e9167e334c99180f7007600e409a850f0f9e0354afb90b099a7334ca4393411529521e1ad82d704a65e829a0ca89150a2a4ca759341141a182c7238afe99a721d415d93d50852109419b8e96967f14dc36f86eb20ae193c2f480df0a2643ac9f586ed0042493c1aa85eb0bea4efc2c785f70b1201145a18b7313ca54bc3c087a90fce085c12a8253007e4c8c09a8f3701aa334c1869487160a2bdc598860b167d521e1648cd324824da2a3bd5ad290e59929b4c81f140e306c49295ad06a22ab2669d5112b165cb466995ac8a6f17d43278513008a113c29b949128ee1bcc23380932c864efc9b49488a9bf2014a6ac9f71896030454954c98f4e2d0aa61c7b3109e1fbc2a054918a6e17ac2fa93bf0b12193c2898045089e1a8c23a846f2e52024ca3b94892eb25054b2580f5100a27dc625800f05ba08ac6c88362a91317ac2fa93bf045e54bc2f289fb280551de02285370c9e46ea9a3cf3f152114de2fa8045089e14dc9a386f308ce024c9429642a853076cb4453478a6e17d49df864f008a1a8c356846f01263abc8e6975d16fe50528e6d1cd2a5d14de2c4864f0a2614dc64890eb0b4d439e113913a8a6f17d464885eb277e163c289844f0a6e50a423386f921ce39647888c15268e20144fb89fd13ea312c4df8c1b0182206ca73873524d22bfc5788abb033635ac693835b26ed439e222844316862dcca97878104aa094ca3b830f06220cb487396d72a6227dc4fa8c4b18365a1cad69665103e521e1ba8aaca8ef5f4cb6b880513ee27d46258c1b2e5a56b459854298a6e17d464885eb277e193c2898045089e024c7579487250a3964788941501ea003c16e822b06c60db4bb69775216e524c4fb8c7b29d25dcaa0ac5e92f9a441416f957ca50b4efc117928526d31ffc3468b7f220914de2fa8c910bd64efc3278045089e14dc221844508ce17a437c93691e2230549a3880513ee27f44fa8c4b137e306c40d94e70e6a2bfc578860b2c5e32629b4c2bb16e63c0412a967a8a6f4efc289804501264f545c4836506c603d429b52ada7aa08bc75381c922114a169df8727239b1794be7510985764f541324c638d9a1b642404b958dbe1bac240465184aa1c9a327c0d90bc2181c289844f172a193c318862f0ca2318c37286d924ba52a454a8a8f1cb22a2478b8a1b1362438434c4c638ca2193c31786310c3a03645ca85e10c0e144c24086a30d9a52a46314ec595b636845624c63952a2a3c78b8a1f134a2a046d08a868ca3178c02293bf18c6119c3284c638bea03643278b950bc2144c2278c6321d6493cbe489e51d89436e2a78ad49d8b54cc549972b103527ee9ea83668c9f0364289864f13f633fc429882f07461634005800d088a52b26cfca4d15c22b74558942b14d136365678aff162a22845704c2995322a7c54d88a1154527ee32786370c6a011406c8127172a178c2f08513089e27ec302802b022a046c614925d09021bc436c803f22de27947628e592a661a644da8ba5186a283c6c697232be9363676295331cb21a645d28a0f06ca0b5cba38a932c3e0e147238aba9853144c02280d90c9e049c4fd86050236045408c802b0c6e18d45ca85e1089e1a8c35686cd0dce1b94b5e8d2522de002c006803f13ca3634bac82c905c20c3c1988a832b765c8c614856f2ead3636bac8021022a046490282891a2a212c40780d518522a0c54796291c7d27ee32786352aea011406c8127172a181c289844f0b1217dc2c78c911b1a1b6436d89fb08f60084a99800b28a2217c88b8d1501aa2a2486d8d9f2c01436e5828ad514ba2ca456090d9863e28fa6cfc9b5174a2694507881b1e7136365ca864f19224efc2c780d90c6e18d402285e30bc2113c6cf858d001600342228467007e200437b968b05c20cbc0de8d8d061d367e88287ff2a5e113c01f822706ce36361b695331cb22a4c544910910493246b5e846f1712024a327cb9501b2178c2898045089e193c67f85ef0bea367c783800d088a)) (q (ReplayFast.packedGroup 6 0x2d7c2f7835509923af4234864f08820fec2fd84430bd24c8c2d78513172a3e24373800b01ee00e4162800d007633fc35686a3089e52a411f826507665abcac54cb58c162b625afc3fb09923af422183550c9e144c0228b5f024e38b25afc5130c9e0d542648ebd0886110423483fb172a2d7c00586a3008a17a408780f70062181401d8135295232d443b8569102a109c12d842a996b2a5454997232afe283450389bd18365b2cacb4b5fa69638b2268c10f0bd10fee2648ebd08d21104221800b06aa193c022844f09a217ec2f785e9264603dc09a83fb273e4f2c5af96a118252d7e23485d50016113c37194c910aa35bc010884f17d60db43c0808d01aa4504542928b196a2b7a1fdc4c91d7a002c26885fb0886193c2f480f7007200ec2f78cff08d2003435686a306aa144c22791b1289a3b54a54888116be2facb6b83fb2b213b561aa84d109923af4356800d088633fc00585fb0c9e17a407b803928fe3b545b98255105d51fe35686a3047e144c70494ad27de2faaa26c4c91d7a110c26885fb0c9e17a499184410b5d46c668483af0df652a415b91fca16339f454a4ee780425a7a268c4c91d7a11a4220844300160d543278513008a17a408780f70062181409a84d1273e42c4b538b7304aa0944773886508513b9e2278ee6a163193cb2a84d09dcf2a446d2c7512a3113462648ebd0886193c2f4800b021e03dc01c803b0a2600c41aa84690882003435686a3008a113c26886fb295208fc6d295cd2c965464abf95e9290a579415b92b704c93696289810f0c0a03dc09a8031264616a42dd86591b4a0adc215842906220db45498a91151e3b9c5464da5ab6a55fc6d28debae462a4a6d2ca0d2a9231d473e9531155113462648ebd0886193c2f4800b021e03dc09a83550a2600c42348441001a1ab43518045089e369476a8b4316e61e043f3825508521344a8c8751165e2aa4a428abe9b4b17a408780f70072144c018844f047e13446d282bb04ca2f847044da5aa325c343a8d5e927f65792268c10f264616ba264c3550c9e144c02284d109921b94093884d0a12214c71644c9808a132467f864f282a17943a884690a1f193c28785e88ea3132467f83a3048213449e585ef103242c435686a30d220d543278513008a113c28484790df610bc2f480f30ea22002609d799164d1d4642882d706c21e041328293055600fc28c8345151e1d445668afd29a6153c609475195222014b1389f713fa280461388b713c626fc44f87d90fba14046488ce30b0e1fdc35c875100e60414080840514c91d4645880291212274c4b990ff23621d42648cadb0a9e2b12264c4d121621a8c1aa864f0a2601142278c9109a61324234840d132e369430280ed240a4d744284da58be247340184c9189a242c435686a306aa193c2898045089e142423c86fb001611042f4810f00621814a978627192248cc16b948e9923513443293d515060adc214842502d60c446d2964b100e30f44fb8af324b22bc245fcc9115e1189e31386590819134685886ad0d460d543278513008a113c26886e70dca34940108509001611042f4810f01e600c4a979341117e17bc7c483a302e2408c40788112b7e49245458a8f1bd62a5454394b90c16286c78b4deb95162be45758ac7156628c4a5c854f02ae37aa45fc10f001602343e28031004218149a59469117e4f54aaf803f0a82150c32b865f01aa3cdc54782931b4a51fc3ee87df2afe566aa3fc9e113be258c6258de72b414d0691982d7083122fe3e2800d03ca002c04688bf0a8200fc113829105262a4ca6c9285141a26f4acb83852e762a3cabf97071d1522fe01085430cae197c06a8a8f1b4a53649428a0d141e26f44f19597070a5cecabf97070fad134685886ad0d460d543278513008a22fc67f85fb0bde0e8c81188812abe522426484d108d247343e2947f08d237949a054898a1211e42b6952f08821f142f48541177d22fe3278513008a22fc01880ed02360d9416e82df299d31be279800e917f42c4351864f008a22fc26484d108d247343e28c6f28ff1504757c5e5282931be02286a3216222fc23491cd1d5e1ba401583550d5a193c289844f1bca53cca8c8c6f2abe4d0601f80f32f9a003a637d5a918de4a1245fc3550a2600ac30290b10d46193c022844f0a1211e437d952f0f8a5054bce80f3268222fca26d4a52a3251fcaf2944d250922fe022864f06aa144c01586050a1211e485886fb0d4654bc3e2941501e64d04220979d0c7e164c45f5341888200ac28993d52ada0adc01f85410cba197c21448bf8df62a4c45f957f152922fe3e29285141e281c4f18c1b152a3c5c54788bf007e089c1558291039e5d4a45fc837026214642a085430fba185c91388bea50b207c40d961f1dc20e14a4b50b18dbe1ab41aa864f0a261b842848479088217a408780f300625e7485883a320461fbc3f190e727dd42c61aa85130dc2142432784790bd2043c30286a3006254bc0798441001a1b8c3568045089e07941a085370f021f9c5499285103e0db413290b11572349c5385285941a31d485b8a90a16309042178217044e42c428c803ea1e326ec4df8c4b13fa42dc53b8d27157d42c65488f3f13ee309c62588b7103e3b8433884fd0e2213844b58a830b0e04144544ee194e6349c55d45378bd203cc29b858d1dc2) (ReplayFast.packedGroup 6 0x1204a7995d286ab0ee4327804503de21340498859105617d467f8ead10a257543e091bb26fa1ab436786d11a220b14006844523f9024e02281ef0c9e0ee475688512baa1afc3e086c3109a46ec9be851306aa1114049939f0016003401f823f0bd203a4018847f0bd6119c40088830dfa0adc17081bd17c2099223fc44f132d111601f80f30bd10ee60f784450bea144c26484810dba1b542f783b9012611042fd864f088617a4991800b01ee311c09a8cff008a113cae9961316862dcc5f583b30f020944440842306224f1c23f97da899311142fa85ef03de0ee404984410bf6193c22185e92646002c07b8c47026a00e401d800d19fe144c022844f0d961b44b0983b328821e043e58b7304a25f7423fd71f2dad0ee622285f519fe07bc3278513089e11fc87583b924ba1204a9784d30daa169cae9447f888a33fc1d185f50bde17ec0f7864f0a261ab436586cf0da2408c2b6850908f222042f4800b088255b493d80f3007e15043c096bd06c209941498a911e7e27f44f18a8f0fba2a1c23ec54f150111160f7864f0a2601141aa90eb088a024c00584430bd2043c99180f7006204d4623847d16862dcc4c5878104aa09445af85eb08ce21ec2148a952b5a286c50f8c75134a20145698b2716065b5c6d0447d8a2643ac22185e9021e4c8c00580f7188e04d4227847f0bd6536c23e86d72ae23c345f091d688ff113c24086d52ba51116327804508fe4efc757847f03de193c289835521d616242d385eb277e113c2f480f50992143c2228f228a1f54bc23ed5f30ff21fdc23e8f11291652eca49946725022c8a264c47f0c9e17a407981ef0a260d5487585eb008a4efc2c79487089e262c36a86d72bb600340e484c927aa0aecbcb803f0f5e15042a187ef0852052c2878a5b161e2cb45818b2114ee069c32592650a6f26c44d0450f900a27dc4ff8c7b134a192c57d948d15fd1326548880513ee31ec6258a89291a3b84591447f86aa144c87581ef0c9e113c1dc925d0902134c36a85a7263654642f880312a5e11f41fdd5331a390d56327804506aa4efc23780931d5e0d54237850f01250d560f786cb0da21b3c35686a30c9e144c022844f0a1211e400584410bd2043c3028355264603dc623853686ab00c42f4800b2a5e03cc1a89519294a0d5493d8f3f13ee312c45f8de718250d5640289f7184e312c942881b290e018460985871d450d462d385bb1c3907be327804503de0d445c181ef06a23e2432783550a260fec240847f29e61bc45ca83b90bd217bc2fd8cff001a002c92e844f099203dc01d803929520b1411f8ffa8993193c1aa851307f61204a7981ef077233fc92e844f2a5e396440082c915062a142b790ef1b0d0d461aa83fb0772144c23f864f03de17a406f8cff048217bc2fd800d0016120426a84d324ba43ac22784c9081a32a499180f7007204d431386f52ba62d0c5b9821704aa0944129882f10b22004164878103d6304c51e82e303d20854188832d15223c3c6098cd90f0257a4a9895e51b1e27dc33493212896245c34e874102ee595c1b98350947b3c3c04680d51b4a2b9455f8a7715ea28f4554836f22153696af495e5100a27dc4fe8a01184e246c4f189bf113e5acc7ea8d8f0cd21adc95081cf042a0c446d2928b14d228bc1b78d971dea35148d6903c9b4b2b6453595891461363e56f928b15dd189e240847f089e532442a86ef17d6189a654c3a32a5e35bcae944c986aa0fec1dc851308fe193c0f785e90bf6002c24084d324ba43ac22784c92bfa03dc01d8ca92952574a654c35507f60ee4289847f0c9e07bc2f4800b0bf6132407b80390bde43ac24084d32bfa33fc92e8ca916e60954bec4ca989021bbc23f800d089e396411f8cd919522fac1d993ef03361a747874ca9ac0a56ba264c35507f60ee4289864f03de17a467f954f24ba43ac02283a32a5e03cc26486f50f8a150401f82ab2ea913261aa83fb0772144c32781ef0bd203cc67f83a30902553c87580450dde132441746279cb233643138a8520f64a2cbd6869c8c4f2c6452d8b0f1b1e29da264c7e321ce5e920f7c35507f6193c02284c903de049c98d41ef83de0d5428983fb090213245ca847f0016134caa7925d0772193c227931b0bd217c407b803b026a52a4332887715265cac06041ef86aa144c1fd848109921bc45ca847f2a9e49741dc90eb0c9e0114227931b0bd217c407980312a5e1f142a0803f044e07bc43b95992f7907be3e295331cb23c44af0957f03de26ec4ef86b9039e0a4414995610fb22c32264c35507f6144c23f800b0902134caa783b921d6193c022844f263617a42f884c90c4e32a407b81350cca218443295190ea2588a654c0450a260d541fd864f263643ac26486270be200c41dc85e924ba113c079952f2ba6530c430803f0f6a213a264c51306aa0fec23f864f263617c41dc85e900161204269954f24ba43ac22784c901ee57f401d81350cca32a478094a899533964aa98f1110f2369465444c986aa13245afc44f0a6f5c7c54844c98a260d541fd925d077211fc327931b0be200c4a978e590bd203cc24084d32a9e43ac022844f0b521324aec86f50f8a57842a089f7007e201c1559755073a4f54b1344c98bd23e1c00686ef03ca2a4454485370fc633ec05d94871526597479f43fb8c9e01141fd8b5f1706))) (q (q (ReplayFast.packedGroup 6 0x269460c4da58c9e20144fb89f513fe312c60d89a5106a1e545918acf15fe306641c883504f64efc40f864504824bd2327c64f16322b9452d8ad3165a2c8453b8b030f2a4f9441a81d11436286450f8985137a312c4d290310772206c7698fa9090e1cf45b5464f900a27dc4fa89ff1896306c4d28835107209ec9bb847f0f2a2c6c57e904f115511fe41c883504f62c8c5678aff25ee206a1a0ca9508fe0d0437086e3008a193c6d28c1916322b4c5908af516061e54bc28d6a9833305440289f713ea27fc6258c1b134a306458a8a71297a2bbc57e8c5f106a1e748bb88aa9c6704b43fb85772e29306640289ff134a27d460d89f7189631d49df881b048238cc5678af115fe32643058c1922ee184c8548e3d8f4222d2719c80513ea306c4fe89bf13ee312c3ca8d6d1aba475439d8c19106a09dc5358ed32079193e1a080450c9e36966d28e2d85ae002407a8081182617cc0e1835a9b4b4efc0e18da48c9f2a441a086e3008a2a2c40289f518362a348ea864f07820b7c07a8dffa20a4efa153c8b512160a9a327c9f5183627f44df8d6d23aa120c1e08bc10d5e25b46db864f0b6a169a6dbc36704be4efa327cf870b5d11fe2f5834188fe01141a08a9515222a2c40289f51836193c1e091d51519193e4fe89bf16b203d407685e524f62f040dd800f089a120c2ed434186822a520c2c19d059a07440c2434195220d0437180450c9d3086277803e8c9f20144fb8c4b1526207c40d836d049e59341e0864f16c71ffc5e080f506c9193e597864f05ba4c12597c02f264d193e40289f718962a4c40d881f049e59341e0836d06ca043c30284f707823cfc4fb8c4b103e0db41b1896d06ca03cc2f280f50c9e3acca9c851915163cfc4fb89f5183627f44df8a87151a0f04625881f06da0d8c10b88b70f2a19c46b68d5d106a1c4413b861108723082327c00f089a120c5458f3f13fa26fc2edcd6d151911fe54a834108fe1b842ed8b1915ca2b4c5908af52dae56e22edc6e30dc20d0423f880513ee312c2ed82d7182a011440f836d081e0b5c00480f50bd22e0c285864e8bb730542ed87af165d176e2ed8c15275a2d8c59096d70f2a5e1a5b1d3ad1e8642dc4fa8c1b1bfe3064419879516c530666b58c189b4b2f043574ca9a1e6088223fc3410dc21b8c022847f05ae200434086830d4a406c302802f16fe304a23fc47f165e2cc43d7ca7b1a7e2b0a23fca911de63d0c85b89f713fa27d463a8c4b137e306c549847f2f123b8440d83c1151620cc098867115021ebc39d8d5d0906122c24382770b5e38545e08c2105ba2e2435781c5089a13a49934c21916e0d8c10b901f0e21304e2f4850b24662e0e6348369050e08ea5afc44d001d28f625f8030932f2a3467491d48bb7567c6778f43216e27dc4fe89f5140231d461389bf1836332444f847f29662c745928a5f2dca2b5c5988af914f63ecc56194d1252619c45fe81d316aa4a446988125116a49ac454450f98c22dea23fd587106e4ddc23f91d523162c6a23fd18b1645103e5e08800868317b42f880310dc21b8c23f850f06820b5c0e192351fb649ec2ed80f51bca44142ae840e868321e41a083c107aa0f5cacf8a951e7a201c4fa8c1b106e1e0425f898b8aba00fa287c5ed0be200c428782d703862f8c93d80f51bca014c8c285e88a1f17b42f880310dc21b8c28785a7240217a407a8bc110020d741a0450f8bda17c401882bb10f24f5432d85bb2c3111fe31f86e10dc611fc58d8b2314ba2cb45988ad5158219c4b1a8321100e27f44fa8c15137e306c2c98d6d28ae475424583cb112111fe02286e30dc217b42f8803108fe143c327d23305ae070c91a830d0d5e0c4403086810d06193c1e0959f100e27dc4fa8c27183652cc6be8af915de4754578464f96fe31a2287ce330a1e2834770881f152a43c4bc897511515143e63a864f216e2c642468ad288ff1b842f685f1006211fc91982d70386200418686810d0659842d79201196111fe02286e30dc217b42f880310a1e120c900864f141a286c40f8ee113160f0423f498b8d7e120c3278a0d103e0db477085e901ea0d8c3ff82dd0d5e003c0f290f104b2129c22282910f021ebc6db8b1c8f5f35b454546bf8bd203d41158227001e129c222464f937a31d485b83b9165d143e2f685f100621b8c02285a70b5e196432b85bb0a1e050c81283ea8a1f143c3ff86af1f0e25b4326c25f06cd143e7c3910488ff11fc53d8d27158511febc8883687732c646b68b2081270cac4cc40458a2607bc04986cd0c9e318c2fa86db0da60114227847f0a1e3ab4426885110be1e041dc4627add23f5a1dcd5330c4e2c8c52e8b2916222b0415083b88c4f5cacb91450f83de024c36c86db0042144c63185f70d9a415c32785e908fe4c8c2c7858908f6002c07b813501aa00e401d924f10020b2406f800d21d64fac2f585f5277e1b4c022850f16862dcc3c0821704aa094479b864d297653049b494771432312c40d873f2b01143e36984c98f96559223fc1ef0126144c63186cd0db2493c40090570c9e17a423d800d0bd617d49df858f21d61b6c3698045089e38f4b80948718420d641b095332aca111413287810f820a4c788835510362c8c58883b98cd655821aaca0d141e26c44f196ff1f69024e0f7864f0a26011422783b91d5a46ec04985f506aa) (ReplayFast.packedGroup 6 0x4bec0e2496d8dc625b412f81b91832193c42283df07c2003c4008f11807e14be1ae84ef0bd113e602286af25321b8c0a8896d09f214bc0e293bf05ba3c4408d8ef300620f64288836b2936178c07993e1109d3c4616e836906c603b41ef83d9177600c415f87b30aae1fd2297c6e312da054412c825f03722cbc3278c1907be0f84007803f0f6613bc3fa852f1ef930663268b638bc646ea27cc621182a09648dd83df07c205d662d803e82a301140a881750cfe1abc2ed840709f20ee467f867f274a473227cc67f0dc61f8c4b6872282eb2a5454884f902ea55fc0a88cff074620144fa8c1b18322d8a27cc151008a1abc27c8c5f837e33fa27cc151008a1abc0ba86fb18be1abc2ed87c5038a097c81185ef110225b40e2825f0c9e126c27c8ef587ae36961ea803e82eb2a5454881750d4a1ffc0a88d090dc636941d091a9060e1a0c3408ed5801e01ec1a14da582ea054468486e31b4a181c7a197889b4b1a0c34087ff1b4a17e46f28bc09b4b00ec01e800f01ea33fc1f5910482eb2a54548804502a21abc0ba8c5f837233fa609cc1b18be52f48ea8f50977f0b741b58291177d05d63718151008a1abc2ed8d091e8625b40e2825f0c9e05d430397888c9f0b7c93345db838633fa0bac04502a21abc2fe8d090dc6071412f90230fde1f8c00790b713fa26fc7a1817509f242dc4fa8c1b078258da27cc1c504b225b432680f32f2905d627785410906129c2ed8b15297a5ea20a8c1750cfe054427c91c10bc252a227cc04502a205d4836867f0772193cb1c84f909da13c411b81b90e4600c43e695212409193e16f80f5170e17a49d2952109da13c40188da5007d13e6022800f077313cc22687210a7a52a20bac1512b6a0544abf81751826199c76a86072ede286c50c8a1d137a22dc4f1864f16322c9c5968b2117820ee49f2872f00821c1c38487d70a3613e421c84e102fa3d2276ac2d72afe3b5477a4f0d99aa20da76ac6a50d060b5c76a8311246a00bc5d98bc09dab55fc40389f5183620dc1e08b871781304e94c817497670b5c07a8c12840b1274226417582a205d4374820517661ffcabf8ed51deb2c9c5968b2117822e1c1e08ec1106d3b563ff957f17822e1c1e08c1e840b05d437481512afe2ecc10283c1106e286c50c8c75189620149a44bb38c0e5dbc50d8a1d137a31d44f1880516322b4c5938b2d16423bec7388af50c3a2c0a327c607176508160ba86e902a2011440092890d5e06fc10582051daa3bd42f48c150a1621ec01892050236085c212864f15253bd616f82dd0f8a03b4079836100620a4400784e9007e113425396a69dab3054ad14ebd964636e4594464faafe589c40389f7116e2a3c5468a8b0ce21cbc384417582a255fc32781750cce1ffc5e080f5170e0dac1b28607042e0db4bb78a1b18ea3cfc5938b2d1bc62c825c3c0f5220a0d942f493bf182a046c285860482eb0544327804502ea03cc357896d0c9a0b741b5464faafe193c548417593b201140a886fb170e071416e817512da55fc1a2836306da3abc58c8a5b164e2cb45908ec90e5e19c45068a071d16378c4de8c1b053a0a5c11083b92ede20dc4818c589d5f0db4719d2b515252e1e4b6957f0f8a096412f81b91522193c1b182df03ca0a4401f849b8936003a4ecc0450d5d193e1e08f41106d05460a88a948c9b25b432681c482a3193c0a8867f0dc6011494c89d887ef0ca41fb49d98cfe36dc3d889d9170d3816b189652970f2dcc39385e7007e051c8ad8b8706d5193e3278a909b4b050c702464f82a219fc37080450c9e1abc0e1880513ee312c6d28a929c0b046402f464f8c9e05426dbc7ab22a9369660a82d70cfe1ec440f836d245200fc07985e918d20da427683d70e3a159cb694c158bda4dfa327c6e3008a20144fa8c1b0c9e19fc3d886af12da1c8c3c087ab182a30661e08836982b25b45df8db68c9f20144fa8c1b0dc60114327867f0d5e1ec44b687230e4e1e043d584ed106e0f0401f80f306ce27ec779464f900a27d460d864e926f48042d747b189e21ea4390464f8cfe1abc4b687230e4e1e0429c87ab106e0f0401f80f30c9a4e020a8c15115290d069df881f0c8a09043d841518682181c37086e30c9e3054702860702a238cc58d8acd100a27dc4fa8c1913fd05461718607068a369430f86231c662c6c52a8acd162a2b7c57794d3007e15bc4fb89fd13ea27fc1338c61184e312c44d8c1b19922354948883510723f9c0968f8f118a05440558d7d103e0414021807482a32bbc7f3812d115e24dc45c88f5146e0c9400983d11f42054414d8b7a982b193c1a086070dc21b8c60a8e0596322b4c5908af50f2a38146604c158c0e3abc60a88051c6627dc4fa89ff159a30666258c1b134a17ac60c4e33900a27f44fa89bf1836332441a883919561e545678af114ae12142468d8b1c6634c2757d6fd100a27dc4fa8c271896306c6648eaf106a20e4bc68b1b159a2b7c5388aef04f61e6c2b78fe7252204b46be881f00e60e2c5bd4eaf9836332441a87952f19306660c8afc8c9f1b8c37083410c0e187432782e3068a2a446d2c80513ee27d44ff8c751896306c4d28835107211fc13d879b0f2a2c6c5668afd1c56206c7d4881f0c8a1cf45bd814f2789193e548864f1b4a2c6c52a8acd14e22bf418d880b13ee27d44ff8c4b1836)) (q (ReplayFast.packedGroup 6 0x192a16ac52522f1000e16a80b50df242640018a4491ef1e54403944b13ee27f44fa89bf183635b48ea8527079204c401b88b911ee256c0eb859502fe249a7e9d3ad13ed000eb878ced05c6396425c880513fa27d44df8c1b1aba35b48ea81310a4e22dc0e881d30f2a316445c8fd31206256c6fd85950006249a7e9c1310a4e22dc0e98037117224e44ad83d10b2a4e0449340038006009c1108fd28b2b149c2ca843b09294e0616983491f5e10e45e240039266240c0015099816a2a2267dc16b19f50b5605a8e590fa24e0440c82d5161629cc52b914d034e0c6c40389f718f6246c34e85f50a062b8422b9099048233fa84cc31b0e9e27344e988b100e6426469982f6a7c3069c18d880713ee31ec34e8457229a140c4fe89bf11363fe4500889f13ea306c48d93c70f3e51341e593e0a89b0c6c45a89cd0e9e008c9e182cf23d94f86935874f139a274c45a88b1237a0e0c1ff53c7834e0c6c40389f718f61a7422b89fd137e226c7fc831b100e27f44df906f0d6e1ae44fa8c1b13ee320441b8527026231647d7900b23690b5605a93811cb20b5452a8a711612453439c87370bea2b7c6848a7114aa0c6c58481a71572201c4fa8c1b13ee246c63d944d0f364f1c41c83cb1eee01cc1c182faa78f1e6c3ce880713ee246c61393c70c224f82a26cab9100e27d460d89f71236309c640883702620f249e3860f27c317bc57e53c796f601a41668fde85ab4e0468482d48cf735b42938d5d100e27dc4fa8c7b1236306c3e38d5323aa04c413b903d006e3f8449c83d085ab4e0405a85f5216e27f44df8d5d13ea306c8ea82770f2a599c6b6852713ee22dc48d8c7b1e863964544867b148629945348c5920de0f1c6a989031266402c493800385aa000c27087070e221ce487f467b84ee04c429387c70cf6293445a80371aa622a447b807323ca075a33dc7c704ee149c33d914d034e4f1a9c0c0b527020fbc9f08b1b16222c8c52e956f14f20c6c4038c81289627f44fa81d3137e306ca268d6ca7c302d49f08a8ca8ef201c4fa8c1b13fa26fc64086b7106e31642189467929e1182a26d1d50a4e04c433d8cc4a7cb501c3c093e4a80f21e42b284bf18294f9640389f5183627f44df89f7184e320435b906f106e149c0988068a7c33cfc4fb93ad15114f1e62c869d0e6e240c499843121fe13845e253ad9896391a9c0c0b5216e4dfe4fb8c4b15122a349b6ce4715254da6190832314454c7655187951549107e2a78ad6816b02d454a415188a24c7205ad1b1016a107c3ae867f0d5e317c8d880b5083e1d7433f86af02a2176c2f79614a69313b49c85347953637ec5584d0b963e2bfc7cd87d6980731d44de950919ea565a4cbd71314c5107e5488c03132e054405a91b11a16107a993c31121463cc28c2ca8f148a3e9c53f441f8bf233fc2f783b30386408c35788810ffe1a043418be3060e003c188841f00aa099411f803d09ea17a430390c8980702d468580b5132e05448c286e92362300a681cc072e31300e2fc8cff0bde300c0df86070d5e5a9440286810d0627d460d906d264e0ebc15b8265047e00f401c926f09ea340a993ce7d14f94616abf8f3f14fa27d460d918482a302d46858150932f02d48d88767264e265c33f85db0d5d265e54880b50ece05446848a7d151639f44cb5327816a17bc3b381512c39339e67389c8816b02d454a530597024e4293dc67f09e60ee4879c5e9021e4442829c375280d02d605a8a9093d317245a04347838219fc82986ae816b27a487980b5236249ec3748a7d068e2012851c083061d0d1e1a38a932d2627d460d89fd137e278c4fb8c4b106e20d45228a8f15160f34851906f10362a2c547867f0e561d141dc86af038606ec9c8800f09da010401880f9115a40f444692f78ce61ada1a3ca9314fa0d1c40252f5a4ee149c4f089bd1ad90d1eabf89f713fa27d462588b713c6306cbb7906d151a2a3c54596070ce23b2493b8346a4f727a405a91b10df6497493d8a92a50b1e2c60f527b838219fc6eb86aea4cf581c549525d95262014927c9f71896585a5f7c5af099a16aa5d6c91b18964b7c5f7872b175927a64f4880513ee312c5498dd914c127a68798a7c816b2a548d889e9016a1d5433f86af038643cc0dd91fda72213ccb0d49e9952243cc05a87550dc646c44f451d786f60b2c1a5506183a641824f4cf3f13ea306c53e867f13d2461641b8a450cf629824f4c78113d102d654a918521e61b8437191b101690d1e1be837f068e13f47ba51cd9266422a05aca91100a27dc4fe89f5137e306c53e8a4515162a343ca8d6d1aba47545408cc10916121c1e78a851f5e0b4c86185730092013c54180b5286e289a8d8c6a903dd461687986e315264d1c8aac9f718964506b36881ea1e743cc0a8510b89e62e2a87cc64f21f143ce54890f18e56407a873c237001d41ee4fb8c4b1ff530764038c1d20db55fc41b477b8a2e1dea827c9e31ce1407e68e8a929ff7206c5494f498d061a043ff8f489f6b362c7f38ade9e93003c07a836506da3d227d0cd311ea315bc5414f499c662a427a0c6e31e820f645498a911e862d8c5304f41a37618d431b8f4110c630627a0c7ff178203d4882836502360efa60cce69007d2d8e40389f71896349c53f496d8c6a4db227ccb6306c907160a880450d5e13e494c86e312da) (ReplayFast.packedGroup 6 0x1e84613889b1836269403451b5995619a43e8956119cb191432191bd116a25dc2a9845f0a021a62034c839195619a440c86ff09721f441e593e12aa622d4451832119fe19146ca824107f2005c034819f04052cce05a8a89148a339445e80b50df212e43e88b3315ce2b6c40289f713fa27d44ff8c7518f6536c4df8c1b134a38ac84381d3195625ea6a7ccab1eea20e2599c805236a0c6c1888b3319ca22f405a800313ee27d44ff8c751896306c4d288350f02501c016802f09ee51b43ff868d038e2a4ca52881f1a9e29b2a03c8bd016a46d418d8b3319ca000c37c8a9313ea306c41c83c1195627f44df81d30cd227dc4ff89a51992312c63a84b929b6529455a8a6d2ada501c2b78fe70b322a7c493812d009a0b4488651b59666339433488bd016a000c37c84b90fa2201c64089f513fe1e043cf87a1183633244d288392972530cac99591005a00bc27b946d0ffe178c8da8b050c8a190c8de8b5ca36b27d460d8839078227dc63d89ff134a312c63a9087236a207ca52836d06ca2a7cad0c37f1ee9564625c9590ab2702d437c84b9117a33945998c810f02000cac9802d005e13dc276946d0ffe1a3434585e9038e2a4c334880713ea33244fb8c810f421e7c60d8839297227fc4d28c4b18ea46d440f94a506da29b4007959f80aa0c32ac9c0b50df212e445e8ce51666530c334880713ea332464087a10f3e306c41c94b900065646549956d93ea306c41c83c113ee31ec4ff89a5189631d4a6d9087236a529453694072a2b2a7ca63d0ab1ee9530e334880713ea33244fb8c810f421e7c60d8839297227fc4d28c4b18ea2b0455a94db236a5292599cce5117a02d400186f909721f4494f89f713fa27d44ff8c4b137e306c4d281d316662b9c56d911529b632ac41c83cb169622d44bb94c296670fbc43e929f06421f446408b330f0200bc3ac84ed0ac2531c3fa827d0e49339645e80b500061be467283212a2955a6216951985763052a8ac80513ea306c41a87812a2928f676e8a3ca80f2f8416b951916b12cce1f7866913ee31ec4fa8c1b0dfe20e4ab490871665339605a80030df222f4ab6959115623394a035591900e27f44df81d30cd227d46648c1b190232ac41c8781280e2b04ac894b9156556464fa8c1b10720f0465585ed0972164c8da8f1d14ca55d691982d72ae30d94a8cc36301da5462ab6ca8307de19a440389f718f617b437f87d12ada421c599948aaadb201c2f687d12ad30fbc4fe89bf03a619a44fb89f518361bfc655883912962cce59993e114f1252e62594db292d22f605a80030df2426445e8a8b12962912152c8370f422d2c45a8b7912160a948b5494baad2252c40355698642342453f494b92962a0aa48c9ff134a27dc63d8157254e192c27f9320a91b18444fe89bf03a619a43078b4b128e253c4fb8c7b1402227c3a78b7926422f9c0aa846108621adc35d883303da100a4a5c9fd137e074c4fb8c7b1136309c2f784b90fa252440118027129606941248c090406115ca4695610c1e18448f688b50ae6228c00b80650b0152364fb8c7b129619a44fe89bf1402227c44d8c2710321bfc9f0926b291a554eaa98a6ca92317bca4855619a122ad2aa9c3c1078e2a7c16b93e919fd22f645e8a8aa99322d4aa98b7a917b291440288bd213202d437c87d1152627f44df81d313ee31ec84389f729b627fc4d289f51836312c25c8a870c1e184445a94c920e5554e4bb81032a93154c32555298c1e18445a588b516f253264bb8553103e040c325549189725244543497d8d1625f2a48c9fd137e074c33489f7184e182c30786112912532445c53c78c1e18445a5929316f122f640280b50df2426400193c705c622f454941d383a61e849504b338782575c16b923306c63a9c1b2822f038e2ccc186548b9402227c4fb8c7b292122f654189f729b627d460d89fd137e4af463d90871896309c31f94d3106e31ac3c0948b29a246f4a0388bd064229fa45ec9f713fa26fc500889f117a5452a8cc22f00615456a038a7e917b31ec84386691896309c25c929307fe2de4454837512b251347e08927117a011c2c054ed96e6003aa71c9f729c3312c94954db98964f963a4881aa78f19a437f87d127ca29e457393c727c21e04a038ac0a7cb2a0c4fa8c1b0c7e27dc63d908729a620dc3c094071e864f928dac66913ee31ec9c0908713fa26fc62581a71da61a745bc88a9115a115c4ac944d1f8246d444653e593ea306c4fe89bf257a27dc63a866927ca29fc8c58a60a9a719a44fb8c7b270227d460d89fd137e4af46258c27106604c435b852729a3522c44854cf8eae33fc11783a316e6193c007868d05ba3a9c3d88db706d204fc01f5279853649e2a64c95b2899501ea038da78eb630524bdc02916f225ec5a58553237a19220f7c44f1b4e07baa61cb790aa60554323490f96f20e4c4878b4aa97f094c8bd54b99fce35dc2b7812d009a166401b910d12720b441e854a5903638ac84193c5103d525e94991c48007000c5465491a4d6252aa46c3210c22183c41983c920de522445c894b034a092412788a7040625c400b548b8c2a2d2ca3f8b78a7cb31ec8438c4b28e24f92a44c61100d151fe8b2881ea89b00140e884950d754e0622f87490d31000e0018a8a9263224c49888a9106a20e43cd8f8f1eea0f2c1c7452582aa)))) (q (q (q (ReplayFast.packedGroup 6 0x3644acf868b09e60fa422687b11e0217a47928483096a59ec3c0943729fe305ca9846578cae2cbaacfcd9129a3003c0d8c1b1045a099232bc241170e1bfc00186ef03d61f44a6889d119de195a4e8cb1b15aa2b9c53c866908ba35fc4028ce3034227dc4fe85730ae222347e08c271d9a25944e888a30b0e1d3c03895a89a03005426346578572181cb96881f10f20db440289f713fa27d44df8c1b0cae1a2c27983e90f6227949ac84288caf5cb415c95b1184e0ae4b968879103e0db4acf863f0c0e1bbc214842d0782083441b8c6b2d8a59441f695e30f02047468084b12a3a195c2d495b515de2b7c5388d3b146d56d633492bd124e53d44488dd90ade29a2ad8c1650cbe4f24a8e559f866605ac21654d199de5342a69c68b09e625d2a68c00303d61bbc5c382410c7e0b8cab681bd05723644a6982650d1608a43d894d0aadb2c6c56a8ae7155619a422e8d7f100a4a2c67189f713fa1fec48b89bf228e05dc0bc92a1106614ac3d0835302562242a69c1bd0c7e0ae412086071b2209941168229001e55b42f484f129a300fc08e94d329fe534440254ff954623f455c54d390f2059462254d1a9a253fc54d54d193fa26fc4fa8c1b257a27dc613881b0e925344a698c6aab232a6447e8aaeaadb0b6cacf4b87816a000c3778b870e561d6c9df880513ee31ec625947119632c445c5cb1b15aa2b9c22e9320970f181c05a80032b9a2e1c5888b8b277e5584537880513ee312cac84b8b816a2e1c58880030c0e573440289f7189655b453795b5103e0db46588b8b0c9e56c430255f589da48daac8c02f2b2156d64fb8c4b162217b460a95cd2b2308bc693881f2b222adaab6cb110c0e5734ab0956d2926207c1b695b5046e08d400780f50bd231549b195ad89da564e08c8030970f181cae680030dde564c2f593bf045e55845c38b1b14e220144fb8c4b005e349c40f8ab92b230db4ac89108970f4efcab0822f005e2e1c34681b105ba3fa4b4491092b592e1e30393bf2ac20ae4117802f2b9a003c07a82df170e193c2f4839704be13c443e8567204a4d8c03e81e9067d568e769973eab27564c30395cd2b4632c611b82352bea18142768cb0abeb046407685e909e2003c9b1c2df170e4d8c01f55a38c0e57345c595a30c092e2e076811b1715578688395d989da1c9aae6c68b09e61ec46db8444ab7700c491995b982320c3aadad1070c9e56c62769638ab5f03b42f455a389da1c943d487ab0889441e16b91070061564e54580030dde55b460a86690bda08bc15c8b732b26568aad6c781039e589ca2555a3845e2dccad15593a7aa564aad1d5a3048207ac56a8ae7158229e46bf845d2b260c5c40281a119c60db44fb89fd0ff63f0448d8ecd12ca3f7c10c88a3115256a600a8501098d568e95b959384ca564632781b1001d55b62f6956d0416084491a5561873a0ae4ab0556da4663054ab0c22f037a0992aa9cecf0c862de428e954592f2191aa94c22f19fd54461178fe916e6501a58ccb1922b22c82a0ec68b2839532607a82df170e31541b594c38c6608d401f4e858d1a0b7474254b9a46e3a9c27693d4a92f0b7c5c3548d8792525a001c0031521522e843874b1a41191e5a58553029e191aa39c68b280f193c00752ada46e2dfa8dac7491a424e024bdd087168e4452001c00321310816116954480d31a2c2798204800701a42fa8a8b016a1f4437c8069000617ac8da8a5d14a212e440289f713fa27d44ff8c751c56536c4df8c1b134a4af4655897b04824efa8dac0b50fa21be403480030bd612e440289fd137e074c5498a8713ee31ec84394db13ea306c65589ff134a31d4715897a92734efc40f822f06da32ca001c0690be62a2c001806912722cce3ad93be9273011405a86f9000601a42f591b5100a297452892ad0c16293c2d886110c1e27dc4fe89f51896536c4df8c1b257a2d2c01b89391666291c8558b7913e609040184b3398360fbc1a28b330f020f4441b52ad949220144fb89fd13ea312ca6d89bf1836445495e93c6a36b33a44028669016a1be403485eb0fa227dc4fe8c7b189626fc0e9940707de46d441986b71526421ca6d8527026200dc49c94c707a146d64fe89bf03a627dc4ff89a5277e09045498c6b189612e4a6d881f150e1844a644b33a36a4f549df8b33255a0aeca39540793fa26fc0e989f718f627fc4d28c4b016a1be403485eb09721f44a038ac1156a421ca6d9528a80f011405a86f9000601a42f587d1280e522c1e38a7ca9170c8463a948b291a1a7ca88918b14c552362bd86ff097227a419089fd137e074c4fb94b9160a28fca48948ca973312ca6d88fd278e2a7aa3bd23305ae0f04ab85407864227f44df81d30cd227dc63d8c4b13ea02d437c800300d217ac2bd84b9280e0f0441981310d6e149c45c895b0b2a2384164957124662a4c84394db28ee4f1c60481a714d9501e0018069106e1e049df822f0e461ffc599836d2cf946d691982d716674efc11791b50e4922f603e800e80d32a2c45e80b500061be4599806915114f8634f8aa080d312e43e885ef00d2293440289f713ea27fc63d8c1b134a2944334883519561e8467240698bde01a294fc51d0d6d01a60348a82a36b17941b44069897201a440289f5183620d43d0880513ee27fc63d89a5236901a6190929f190227dc4fe89f513fe) (ReplayFast.packedGroup 6 0x195c05a80030dde07ac3e88d8f0a42339454486ff0a4219a44e887a313ae2a6c81d8a6893af19a4713845d1afe20144fb89f518f6309c62594db183634dc41c874b28ee531c53147a39532299c40289f713ea312ca6d8c1b21123b4c6a74521959a2c2456f8b1b14e220144fb89fd13ea31ec6138c4b12ca306c81c8ed3106a20e413d93591152275c3d185290a424dea9accc970fee4a42672c6ef19ca2b2c5888add100a27dc4fa8c4b1836332441a88390f020f04742978b15da5324007868b09e651c43904ce58dfe1bbc0f587d10cd233944e8cad515ce29e46bf81a913a1339633486ef0fa24d6440289f713fa27d44ff8c7518f626fc60d89a5257a32ac6728a83183620e465594db1896309c63d866908ba35fc69b824d129651dca528a6c99cb339456253598dde17b440289f713fa27d44df8c1b257a32ac41a883915021e0454183c118f6536c6258c270cd211746bf8d37049a1cac4a5947714ca0af49ea88792a3a32cc214855d046a4d62a3bced3034222a47e088e105d2160a6c7c6ff0cae02d400186ef0fa2363ca3b8b1b16222b545738b8b155619a47138d7f100a09344fa89ff1836269441c83c12bae422caba8947160a3ea43a754779b1e195c05a80030dde56a4a3b8acd154620144fb89f513fe312c60d89a5211220d441c83c104f65b6c1e7957515fa151440f55a985c61bbc5658aa1100a27dc4fa89ff18ea312c60d89a51072425c1e095ed2aea2bec7d494a4aaeb17b4ad454779b1e0b8c32b86692aea389ca3b880513ee27f44fa89ff18ea312ca6d89bf1836269495e88392b6a2a6caf2d089298d56d641c94db189631ec3348d370e96252ca529514a8ef55d46c78657000617b4a3b803101f233a43348e27106a20e43d083c12b5256d454d9097156156d6334880513ee31eca6d8d370e963dd4ada547799d209043348e27106a20e43d083c128ee56d440289f71896536ca6355b5952e20144a589f6a8ef0ae4a3b55758cd2363c171865700061bbc54c95750bda33a484b8839155e0f04ad4c2bd064e21e45f08424aaeb2b144028ac913ee27d44ff8c75267e46d46258c1b134a5292a3bc327074e21e42124d8f816a000c3778d8f15aa2b9c40289ff134a27d460d8b1117162c6c3348d7f049a1bfc32b87d11c4e20d4a3b87a1160a3ea43a789cd116a4b6e8de86449b1f000ca688657016a1bbcad492db159a2b7c22e880513ea306c41a88390f020f047429575005a51b4345800f2992363aad4c2e3100a27dc4fa89ff18ea312c60d89a5106a20e43c083c11d0a55d401684f728da1a2c2f6800f15f65324a5283f115d94b6e32b80032b524b6c5415477900a27d460d88390bda51da96dc6691c4e0b5c1718d7f100a066c4fb89fd13ea27fc63a8c7b1896536c4df8c1b134a34dc95e88390e960f044a59575294a17b455a839525b556a600186570dde201456286690fa227dc4fe89f513fe31ec4df8c1b134a4af46558839078255d42f68ce599ca2b22a18c07d2861195e32b8a90a5771174334860f0c2246d492992bb0e9628345b6c9b1130a2db295dc66920723b4c45488b50f4255844dd8a192575558622e8c7b184e2db26aac5870afe01cc6aa54d18eb6558271ec60f0c2242aca6388a91c7a20da956c22f0c9e5342679d2ad0bd1195e05a80030dde07ac32b8e5919e62c24a6b8acb2b522c2a679c657016a396400186ef03d633cc58d8b2315aa55bcad4c8052b3f27dc4fe89f5116e26fc60d8d5d1ada475413b852718b2121c09888b9126623d46a3817d03ad33ce32b8cf3100955b61ce81bd05ae0c1a844c74b211133ce4fb93ad15192e2e6798b8aa0bf35746b691d504ee149c0988890970f31ec6138c4b1c8e207c5678ae114e62fa422e82f10b0d195e05a86570e562e1c68e8b10970f195c3ad872b00061bbc9df880513ee31ec625881b1715195e32b93bf170e02d482f8aa1162220144fb8c4b2b52417c5c386570c0e000c05a880513ee312c5889581064e207c1b6956d05b6584aab6d603001e06cc18781192b69417e32b8b870dfe000c37781eb0fa24efcacf8b1b15aa2b9c3348d7f100a27dc63d8b8b049a417c17189d0a0bf2b9c56a8b1b0cd235fc40289f718f62e2c12689fd137e245c22e8aab2ada2c14307861119c603fe3fd8573228e05dc0bc92a110661e841a9834b115e03fc82f556d95ce2b5458d86691afe093431f956cab3f20145c3865713ee27f44fa8c4b137e306caf28c15103e206c127959e9b0b1a343d88d84abcb000c5c3865713ee312cb0186072bca207c16d836d2c27584c27680312c0b0464b02901aac270b6c2f480552cb158161068308a59f066c9675603801a1a2ca0555e593ee312c40f800306da003c0d982d9203656d616c81b3291d50de47e95e52b2211745584d85807e1eacb1f4657808a2e1c05a80030dde0ae432b8b1115423614a49880513ee312c59795a9286e007c0de8d912b0206c4b62832724c53616550880513ee312c6c295a99bb229ba6c2c2b91b22560443c95b11889195e32b8a92982f1a2c279844d1b0a3c9232bc607170e195c2f582410006305c40289f713fa27d462589bf1836567e40f881b0e92568c30786112b3e37641bf973f14e1568e54f8dd914d9567e53195a31545305e0de880513ee312c6c895c90bd60ae401580450dde)) (q (ReplayFast.packedGroup 6 0x992acfc327075617d467f85fb081306f42045549a13202d400186f52aea22049c4957f2a920cb4acf55a9ad7e56caacfc5f919fe06f440292352e3555d62f79098aa934e24abf85f919fe0ecc41782572a6227d460d906d2e320f047525515aafe2c5c55e8a3b163e0c8c47bc8f7190153be47b8ea8a99f003ca63c0f52992529662a8ef4a8ef25d49df544d80d2003aa18c0f505be50c2a24d3b1277d426684c8a948d3b0ba434e541f89762c0284cd09928922a2a0edc1db283d5126a248a92a48b20dc493827702fe4912a24c0032ce14dee11b8198a6b3306cb6a4e9f9d3e48628e2ca291456588451d515d945228ac47e8a3ea2b32b8c25d8ae6a28f2bcc25d8af680ef012403b50818fea420439250b58ae601d281dcbd5001d40d64548fd39f8251244424fc98eb257d27dbc1c7031a0624af04d8f91522de445a8979029e5522680c2cf1119191e33488a916f247b44ab888512f2191c306944c8007000c54a4cdb846a193a60bc2dd06d12e2e13e87f4970f3bd41b24b7d850e0d9258cc2cb11c1194e15a87ab0ca5275611383628f47069c18d858518751d3e9ea83d50851161663d891b1f92249a1a0c00901150a9666d89f681ff0c9c0de82148163366cbb3400395220d0405a80030dde0a9472c81eb0bf233fc2f785f5048220144ea8a8913ea306c40c81eb0fa22a2c07f8ea9107232ac5678aff15c22a94058908a81ff27d460d89fd137e161458c89fd137e25944fb845d1afe338c3d187fb122e2bfc552874f0c1e184417180fe93ab20144fa8c1b13fa26fc4fb88b71cb20d144ea8b0929ae2b2c5858afb106e540c35b8ea90c1e09dc2438c59120624cc87f8d4693ab27fc4d289f5183627dc6138b8713aa3aa45678aff15c23ea422e8d7f2ac2161c0cd8b7d14e52e1e6138c7b159a2c5456f8d5308ba35fcab08587033629c45bec06106b527564fe89bf13ea306c2c289d516331e8c57049d593fa27dc4b28c2708ba35fc2c38ce3033601843fd91a90e9e1e8e3ca959e8e9f309c22e858715fe29ccab080710e9e15244528d008b0b2b3c5648ac523aa35b46ae860b0c1e184413b889512ba12542ca847f88ae338a152ca91054a0d0400180b508fe1e8c4ea8aa1100a27d460d858493ab1d5c498ccff0bc2178c49847a38dde1e8a4a3c68b001d1e8e3ab8cff0bea17842f1880513ea27fc60d89a5126220e468487a32db524c61d1822f2a5e1ffc1b4447f854a0d0400180b508fe20144fa8c1b299e2a842c2d0970b0911fe2fa86ef08fd232e1748cf0918f3a14007447f951620144ff89a513ea306c23f87a38bde33fc12086ff10321f4441a883919561e84684970b0f46425c8458ab5156202c6463894701611e8e54f8a971f523b3c8e242a5854a2a423a7cc7b124e457434e42a5816a0d0400182a5151113061b7831707f90a962fa86ef0eae011426082a50bde52f232bcac70c162b22152c5ef0eae011437782a51502182c56d845d251515e609a803e898317d42608a8a849b09347db44c18b2617bc152c8051502181c334847f13fa26fc4fa8c1b0bf6305c15288370d6e4a8409882770a4e2a0c22e8d7f19c605dc8c042a599fe0ae433487570dfe1e04419852b0f423fa432b861119fe0904334880513fa27dc63d896513ea20643e888af112a2d2c46589d501622a6c0078041054a29a416588e10af2114c2438699098215243a742a599fe09042fc8a01113e27d460d81eb0fa20ecc0de82db1a120c1c5588311065a0a94a488a2e816319a440289fd13ee31ec4ff89a512ca309c22e8d7f1a6e338c2c3874f0ae6402c0128549254e068426380b100e9195e40289f7122e2a7c56d889108ba35fc0958ce303361fec1a6835306da4daa2a2c89512ba165223fc7572b9a33fc1d182b925590d0605a8657068211fc5878b19165911fe1a08657016a5e3c32b83410a8a02d400186ef0cae0d0423f8e5916fa2b3458a8aa30e6a20144fb89f518f6312c60d8c970f46354496f837f12612df632b83412e2127467e98804929745645784939a2b22b3a23fc3410cae000c37780b508fe5e3c05a85eb0a8a0d1472c9711159a2c5457e87351af620144fb89f518ea31ec62588b7183638ac64b8d750f46354441a893108a642a43ce879b034224044b5822109c21c3a3d1c74b1af6092c40e447f88fe5e3a2a2d56f1b7d11fe0f5854508fe2b3458a8adf1c8e1174b3c45459cb22c8c56a8ae72ade2e2ca77845d1afe20d439c873702ee338c50c9561228d11fe6748e59106a20e465587950f420f045678ae108ba494c4028b7d0e9627dc4d08a0d12962e1c23f95751575138e24693bf0482138c50d8a19143e332c4de8c4b134a42d42cf881f0c8a1e84090854489c712343348e27106a20e48b687a109c622bc4c6899f11a23ea4322902f02a63dd2271cc7b1896325caf24341952202d45448ce913a224e432b87a309c620144fb89ff134a312c41a883904f6363c58d834115f9363e41a883904f632ac54993bf0482312ca6d83412a29353e81a8a7c99cb298c84b8a64927333a454984e30cae20d441c8781078220144fb8c4b277e1d6c49c49d79dfe003a4e8c5eb09c51e8e00186ef150114869ea957089c71484548443f88ba19a463d8c4b17d24e0481c8ed3034222a4456896b1f82138c49382cf111a121c21f45218dfe) (ReplayFast.packedGroup 6 0x2da448d8fde86f355fc0f5855106f215141388adb145e2b8454d831d0e5a0b2c90893db1846440c95c8435211613fca334545900a27dc4fe89f5137e306c650854519351546abf81eb074a154447b83ef150619ec138c80513ee27f44fa8c7b184e246c45b89bf1836328464d8b4514721cb46a68bd31d52475481892c108ae09c48c8467b94762c7c18e8d3513fa32044df867a91ef23dc40289f7123627f44fa89bf183632844a7831d168a2ac4a778ae0968b0c740388d2d23ca402c86f89590b29253e5158a39062e53ba2a8ca7514e62014939882f13ee066c44088b7056e154205cc5072a92426405a80030de612e437a81eb129e00665388a37063a201c4fb89ff184e246c46a8a37063a17d467f85ef15be090457e80711a5a47942c3900b1f82117c45288a90032054c05c45458a8a36fa1bcca7514762b8c5538d35063a01c416589f7168a161422a8c270ae60de45b48586929f19a42839549213202d400186f309721bd40f585f50bf233fc2f78241129e20144fb89fd13ea26fc60d8b8d075e0adc7fb878b193632845418f81106a246c61385270a8a42345758a31153a1844038831d219a3f8468c508d9a76182c5194f81845e2dcc9564b8d8cd217bc40289fd137e280444f89f5183627dc2fa88811d26485c8e2878b193632845c6854519c92e365c68adb1562423454d4b8d984e34ec5438ab3211a2a724a7d09919fe09042f785f90bea19a402285072a9202d400186f30dea164c0348f81075e0adc5c684d7100a27d460d8ff70f164ab441a880513fa26fc64d81cf0f16328433489f713ea306c61384b903d6149c2a2894f0336068410a8311150629f48669489150d253e40289fd137e3284293878b193619a44fb89f51836309c25c95e124d21d04218849512b225744a78461206222240ea8837026222522a2c52714da298c30890cd0a8a4912956c2b725594386a91800e9fef20144fb8c2714ea2b8c81890e0971b42642fc8f81075e02d400186f519fe0adc0d886f3008a01a42fa95490a0e17ec04785ef171a18bc2f185e10c6615aca5487ff001e017c01f85a52d8a083c26c4b8da13217e47c083af016a000c37a8cff056e06c4379804500d217bc2fd85f50cd2141caa4800f00824384a9188051fee133c10785a92bfa5b140508b8caa4708bc32750e194ea28ec571831d1a6a01c469689f70ff6309c48d85850b0e066c5b482651a8a08bc5534f818006552484c85f50bde220474992170f16141c41795312ca20db44fa9523183639fa749c5f9074a20ba682ccff104e0adc2124ce19eba3e02283ca910a0e2a2a644c5f919fe0ebc15b880524e627dc0cd88b70aa3099410b8bd28a0f141c67080b500061bd437985510666006c40289fd13c626fc64d81cf21c23a4a283cce1016a000c37a86f3213215442f7801b2a92141c2e485bf1a0a20144fa89fd137e326c0e789f713fe2694664866919113a4e3c58e932bc1322619983ef015633fc1208765056e06c410a8eb516e62a145418c271912182c80c8d7d0c8a04040ac4c89801e2bac536864f0ade3d7454f450799c202d400186f50de642642a885ef0666006caa485f919fe1d9415b880513ee27f463d89bf193632240e785070ad608542998eb50e493fde4fb89fd18f626fc6508c890906141c2b585310bd22dfcafe4ce180062a3a5b0c09d001d15465488a8b00061544aba80b50dea07ac37984b92a922d8472c88f72afe006c84c8ff715761cb46704ff783d6006cabf84b911ee3fdc67a89f5183637ec2fc8ce1074a1cb45524ff794e61cb4b174551800602d437a81eb0de612e4aa48b611cb223dcabf863f1fee2ae45388b15062e1cb42a84ff7816a000c37985cf2aea1bd40f584b92a922d8472c88f72afe006c84c8ff70e5a2aec5398cf513ee27f44fa8c7b137e306c6448dfb0abe0e9455255759516000c05a86f50de64264aa48b611cb255d4440882f0e5607ac25c88f72afe006c670c5f519fe0904b17962115622aec402927313ee588c6705621897233d418b89f513fe338460d89a50b7e5882b17ca6d14e620144fa8ce1183616fc9758a6aac531fec2c056239d9a309c2df912115655886a778aff15e2182c8f891f31d9e20f41e48f348aa348444039103190227dc27f851f116e1544383897712d645e247bd57f162e2af453a8b1f062e23da5b0cb611521586612f825b0429584e402878b2e3557863348d7aa42f2af453a921706de2a9a7fbc0b500061bcc2e786f500362014670c78b13ee27f463d89e3137e1f5c2a18c898cd21e2c0f78c8896c3552484c80b500061bcc37a85f519fe17ec2f795e119c20db41d1825b16c20c4440389f518363fdcb8c4b61a42e006c10a81cf16c2286c4de8c751936201caf2cab9062e29c25b0d2171fee2d8455c8dfb15452d860e78b6119353fde90b90130f161e4c3c890292bca0c5c57e8adf1546199c40382cb1fee45b44fb8585124e05e48c05217962e2af453a8ae3154e19a418b8805078e0b2c4fb89f5140216144938c1b113e068480592170981338600190990bde220467055e58f02404c3c5902927522a8c18b821706de0b2c7fb55e1800642642f7888119fe17ec12f8edaaa932a4484c80b500061bcc37a95492b6b567c00d95b3864e0eac67f81bd056e03fc18382d903d20a2c1428425104e))) (q (q (ReplayFast.packedGroup 6 0x316e01d803d0f660f8c4274a3d801600342258e08918f231c549491f92360b2c18b836f1fca249c8d7891e918f072c3f8c80513ee312c0604561979e2a322adc63123ca25b48dd87b5007e08ce3188143027e08cc2f444f98396000c42a94de84672fbc49b41cb80061e9c0e587e90fda3b74119800309f218d408a811b26ce10a227ccdaf109e0f6ca7842338006072c3f482331cd21e9c5cd8848897f0f7c46342b9ac1a2072119c1cb1dba1d5c39582330bee20144fb8c7b18960ae43778f4320f50ae6b968cb083970ae471182b90396000c43187f10f4e36bc2f585f7147a156c62d42b98006072c25f80031b0a000c42a8a9304660ae486344bf8c6e18d4b4742b9839612fc9df41cb80061e9c2b086ef09f2072c43182bd0fea1fc415c8c5b9b0a18d42b347f1805a00bc7db42b98f4e218c3108c5b26ce213a159ccff0bf20ae42b387f48397000c3d381cb09f2158437787f11b0a18d431b803f05661fd48408567045200b47db4d858f4e21223f8c0030f4e072c19fc6211091072e27c85610dde000c42a8861100a27dc4fa8c27189633248c881cb2376181c31b86311b0a34b47da80911a5a2cbc2f185e12c063c0400787ff00be01846be8add15ce50dc54d41cb84661584377800310c213e442a87f1108a20144fb8c4b0f4e2cbc84c83e9001e072c9c6938b09da13c42f2872300621ffc08c805f0286323c19f809d15122a4ca1b8a7c89f3000c96384f89c6b525c007491181ea38d43274561800624443d388631b5e15827c0c6432b45156e2ad8f809c474b1c0014911922233fc71150998d1a1c8c0ca88009c4708cc27c90b713ee312cb968a9289f3244467f8233122213e2644c7230ffe0daa27cc0030f4e305477984f9213124a65dd884a89f3000c3d38929005a13b4afa95670e4a1ffc5c684f89253000c01880ed125221142f095710ffe3c02494c0032376314c5dd491180061e9c25f891110aa25b4424884b0c6e1784ae8803e9223000c4888b2e897f000c3d3822f0e461c942788bbb1c4646ea119c233166608cc25f88051252253e01593be92531bbc00185f300620ae4a6887a7191224a41b6967e925306f47f48265045207a44a7830d05b631bc494494f810a020400f800f042a0bf477f44bf808a08cc00187a70df217cc2f589e9277e00ac4a788631b5e2f8415d84bf02de156c9848428929f000c11985f30f4e253c881884912da45ea881c0030f4e3fa40229103237e46ec8bdc6372d19440e37c89e9000621141f4800f0686269a2b0c84b073f25b498442338006158476e917b073e1d6c76e87e90f4e440c425884912da18dc2f0872904664e2a1cfc2d7073e58128bdc0030ac21d6c76e872b22f5485e3228ff6a2f7322408c811b22f6282a8f2c631109145ee188907ba0f6201a7dbcfb700613e06984884a9a5b2bdc55988fd1539253e91995108ac3253c0018c890f4e158459788631a5a45ec08d8115188a3e0439187210bc2213c9c583dd1b0945ee5978fb70c0934b61ec884f0bc62d62644c855271115864a780031a5a2b9c55885610df220144fb8c4b11fa322454d50999cd2212c4b695369a5b253c59780030ac21be46968c892c06426408d917b05b258128c8d59115a945ee08d800f05b65812881c11b0ffe581284ccb2f2c0620144fb8c4b184e1e9cab386050ffe1a34276938d23763a742f1800f14fa3c8402f80611afa2bb4a1b8af699130b5c644811b2c09322659787a72ace181434684ed0e4a08d464483e1171a42364b6803e9a5b2cbc1968d2d2c06423408c811b022a0c3c0d9820f01ba034c5b085d4a11b2cbcb01956707761ffc3468dbf2ad534b616b8d2d0232046cab54d2d85ae0cb459787a72ace1814346868b09da14443928d2d1b7e4b82696c20b041e1fd45c691bb1d3a18dc88b85d5249115864a78b2f00061e9c3778d2d0ac2423408c811b1f021c8c8bd8343061d423659780030c0a42347dbc4ed271d15863778b2f00063edc2b0908d005a0d0cadd508d8fde1bbc00e8b2f008a000c3d395670c0a1a3434584ed0e4a2e348dd8e9d1e3e3d3e2ec84d89a5b1bbc4a780031a5a3d3a7fbcab511fa2a7a7a7cb2f2c061e9c7a781190236282c7c0872322f65a741864f818ffe1a340e3901a9e9f2cbcb01956707761ffc34681c7061a36fe03d800e9a5b000c4a786ef165e3edc696856185ae406c59787a70c0a1584734977a9a5b1bbc4a78b2f1f6e0b5c00187a72036559c302868d09da1c9411a8b8d191346fc9db91ba971b21149e685e8968b18c4007809d17dd253e00189118f4e1884430884891ef26fc4f1878f254209ac3ec48f3845e548ca76427184e2253233dc06b16d102d63a08d5480072a5405a8003151115467a784948a8b45e4283c94912210de63fd8fde817319a45f38b690d31000e0018a90803315bc6704003816a000c37a86f309724264aa48507003202e2138c8f303ad006639581eb0bea33fc2f787651cb20064abf81eb0a8a0de41388a828a8b55fc53a8a6d14e629a440289f713fa27d463d88b71d9a278c4df8c1b1aa648f43ec8ca12ede47548af9179244e24cc62c4379aafe545457183ef0cf502e600180b92afe02d472c85072a92426437984b90dea17d42fc8cff0bde0de458b8a71146e2c5456f831d1a6a34b464492731ffe48444fb87fb1572) (ReplayFast.packedGroup 6 0x1976a99901e8473525459441cb82ea000c0e582390a2e1dfc32e8865165d197600187bd0cb300ecac28850847305d40e584f100061ef401e803b0de61c8439287ff0d1a1a2c8fd823904aa17a4007802b165e1974991933500822194a9a86590cc22fbc18684cf01aa20144fb8c7b184e312c8ae8c190d4227bc99294ff2b021dac5314c1995ce2bdc69d8a788ed72a6c54b93710171072e27880030f7a00f401d86f30dea17a42f585f7277e388499a80f71106002415b88510822102c0f483090396098410a84d709aa16420e5c0450e4a164475a84d7042907163da83db109d05d654881cb000605d462d876b0c6a18dc0e24bb99cce00fa0e2c1c51832000a0e2c00318b61fa44228f4903891dae0e5817500061dac5dc8f41038a1f845dd884e9e832ee400186810d0639a47e54bb980061fa40e286810d063d247c08bb88ed7000c0e58175224625b43b580030fd221840e286810d063d04956800ea24719fc3d38755245a57343918767046e3f2e01f8f8187c238d2702cbab007d1dae001876b18b72154203476b8ed6316c0e2476b8ed64efa62dc00318b61a043418f411c5a003a62dc67f0f4e1d5439187b1845e4efa3b3c67f0f6105d60e586e1000605d431a86370c42316c3b388551ade33fc2fc825b224536c6a8387f498b7000c0ba862103961b8431886370c6a181c8d88c5b1b6220144fa8cc91c0a20144fb8c4b1f963e04984803f056a207c40d836d0e5610a4212949b0652159c016816e9f0320144ff89a513ee312c7c04db19526188431b86351b62253c9df85f30ed20aec891c5672e621fd27c0c81b1f0200fc3958543293536c6318880513ee312c31a84b5218e253c3a885e10ed21abc40f8f7d0ffe1a0c1b68db1001d316e001817503961b84318860710c62a4c62d8fcb900a27dc4fa8c4b199246446968fa129fd316e0e5800323621b8c3f48863100a27dc62597330ea21abc40f87ff06da21b20bac1cb0dc246c400181750ece17bc42a8d85279635bc62d8cff0bf2096c12f85670d5e1fd434087b5237600fc27a912282eb000c0ba91ba8fc70db401f84292e6a10923a8c1c3277d05d6549800303961f8c3a88fcb07ba0f6c60a876b057605d27e5d1b12482156c370880513ee27f462589bf15023f2c54253cda7f629f27e5c81f29fe39ac6c08cc08ea33f2c00187e303960e7c3a8538f8a1617a23a8d1b12482156c370880513ee312c8c88d2d100a27d466489fd137e27dc625881b103e1d447fb94ff049e39ac2818cc10f321e5c53f8fa129c618345bd52418f4e1d549634fcb8fc617dc9df8a930006072c8d887691f9620144fb8c4b103e0db492081c30d5e55443418849047e5df2920d72d073f0f741cf4fcb8f4e4b1a3f1c7e3152535c61908d411f963f947f0819d12451f8e00181cb23621fa443088630fc64e3c37092c7279a490401e8267100a27dc625919113ea33244fe89bf184e3fdca7f881f1036093c735873b0ce235c2920d38f0006072c8d887e910c61f8c37092c7100a27dc625919127b634b440289fd137e27dc6258c2729fe207c40d824f1cd61ceca1b8cc09ae335c46968cbf1f421e5c30693ef150535c61b68d71248220026b8c7ff0d021a0c352926f001e35c418654378f321e5c1f18a83023a4fbe8b28b7aa7b7000c11983e2a71f2a4c0e593bf0fd24e3c9e681c3256e55429e6c00310c6431a9c7c003039646c43f487e3258e218c67787e9277e5cb440f81c306da1abc9f7936d8d0608fa963c67f2a42428639191fb0d5d1dbe67f876f21414ae616f8dfe89a313c42689092a48b13c4a3b4d8590aa3612849cedd0f610ace1ba8c4b122e49f41a5872b2125072e5488a890566342440289f71526312c72381ca8567072c92282b31962231a90ace4715ed32c6a298cfe918f231c40241cb83962a3237cd5530b310ace15981cb19621bbc85b89f725721be490a52b9a35e000a45fcacf08ba22fa658c003056632c48d7ccff0ede0e8c6b74cb1a35e20144fb81cb196146be2fa91aea207440c5654dff8bc637fa463c8c715114ab65978bb28f47128405893a68df342dc4fb8c4b0f461be2658ce59255a32c490acb2314e6485455d52ad96222adc90a8a6e9963312c63d8e4715ce2b546588a790e725152922c00310aa46be0e58fb5a6fe2012463c9f70f47312c9b646f9a9ba2c42323c58b273113e64fb8c4b151a2a4c72394dc8567231c2f7800309f2231c0e582b309721bbc37c86070c6220144fb891b0bea39643e88cff0482514c7a1864714c20b2c3d18add1aee2bb23d1cf4305961e8c6bb8fb48f470b2c56c87a3149d191e7a1880513fe26944fa8cc913fa26fc44d89f7184e31ec72c8aa115462a9454b8a9f153a57a454d94f5148e298c767845f08ae40c45fe94570c8d1be615986ef000613e446385f5100a27dc48d81cb1cb233fca298f430df259445428a7d1aee2b745348fb5949a264c55846f9a3ca2fbc4b691bb0f6a58ea159c00309f2231c37c8fb50c6a18dca8382b2a2f735dc541510396122b74bc58aeca0f72b145638a671f6f15bc58c42b399fe1dbc1594fb5800613e42ad86f9118e17d440289fd137e072c72c8cff04821dbca2996272ca2316c15987811f6a2c245658cbf15d93ed640289f713fa26fc7118d7715e229aca2a8ac69c472b7c56c8df91589)) (q (ReplayFast.packedGroup 6 0x3d3a1a6cabd156e2ac495f8aba823f29a46bb8a6a8093201c500889f07fe27f44df89f7122e246c4fa8e591a821154080950716322a3c1a5834d0afa012410f811f15be2b648868db89ae72fbc6b985bf1c4a028aa87c13d0006543c01f96272a2217d47a7551184663a72a87c13d0bea000c01d962707c63a747a752bfa57e2aca7a7d6511e9d541e585867b15c151365508aa715362a945318a9d257f448493947658076002c27780f70bd10b0e537920b257e29d20e5c7832479016609e817500b21bd400193cb0cfe1d748d886af0336176c85b8a7d14fe27dc48d950680b304f402c91b127f633fa02cc13d0bde04f40019247000601643df87bd02ea1bcc09e85f519fe1d9402281cb076206f478281e90142492c18893e7060e006c3ff821505862dccb0d524b9e9e0b243fd830d24962a0a050cbef289a028401f41cb827a17d4001805903961c74807d6512c4e3d3a0e5c13d19fe1d942fa800300b21efc3de878102ea1bcc41596512c4e3d3c40389ff11aa27f44f189f71236309c02284b903d62fbc01f809f014251340d88293201e2af455b8ab114ca28ac0e587d8a01f29845438a891506403c513536b9506298469c8a2680b304f40018059248f21647b34b4594de19a45384059800604f42fa81750de60164001813d02ea1bcc40289f7123631ec2fa96512c4e2d147a7ca8315162a2454286691aed2d16b288b4514f9084e1658d4106de13040cd834b05264daa02cc0592712000c67f85f9104e20ac0de80451fd2543c01d856b248e25f400782db061a0c1c03d82131e9d543e0de88510e2b55441f14059a71253cc0348bef1d3a3c14995800f05b6016440085e90e2a33fc41581bd2aa1541e6a08a60968b53cc0348bef1d3a08cc99583c1007a2a2c5438a891506298453f8fed1fbe0dbc5138455168a01acb1f872b0171493e55e836f14e904f6549880502ea04f492754f1a9e229f2a7fd54709e953c640289f7151e312c546872f24fa29faa77cc4b2b392d7e29e853916bd537601d80390f91526e131830ca91300ecac247e395462a9c54c8a9d24062a920afc865243d04f6549800329ba1efc0af813d0cfe5224a4d91b1007e30547ec825903863cfc4fb8c4b103e53bc43283dd0fc553beb998f3ea9bb057c09e91b129ba53b62f89110a9bb19fc357872304a63052a4dc7bd292b448c60a548982be04f48d89477a7f63052a33c67116314e8629e93a082bf057c0ba925ca8ab12749d3545380b24e3c712515399de454a352cc4b0a7200ec35285e9021e50de71088008d4b1ffc35285e9266a207c1b6830d2b3943ce340926f09ea4e7a2ecc5d927bd2eb659790f282bf2a4c09e91b102be1ba4a1b867f2c22201479e89f714fa2eb45305437a1e61d847ec825316e5490603485b117de20042c889f3243200fc04f805b0111057e09e9241152646c400187bd0f7e05d437d880513ee312c33f803f28e21abc0e0972d00060f748d881750df64fec33f881f10360db439592890d5e06d41059391084613b40af50f389e643ccb0153fb837e3f62920ca9319de49029f7c4a1081949060ba92412c2d4f6e50b880105b6126a9b6c7ff0d4a0c1a920c003027a20144fb93db248205d440289f7189604f400191b126d94f6e33f84f10e424dc63958e00a14319fc8504347864e0d1a9b6c883109e51c4963530991062122920d36710a13c4e3388f12a45b291454687831ff9454e8a993bea2eb17dc9df91111fb2094c391515390361cac35781c32b39448e27889749e1f3f64357936d04c91c76787884c827b2a4c0018175027a2134424828f224600fc1ee871ca2471ef429c85e91b56577a787c28f04662f5c9d0803e827b2a4c001813d10ca05d438ec71d10093a0e64f8a88970b2e1412a83ba98b749244a8c1390286036a38ec9f71896560410dc81b103e4c9439f8375157904f674181750dea07ac44183ef027a3964a99871d16522c6c5888aab16462b9c402878313ee27f463d88b713c623dca868d530e0e1c243eb87d90a3645e410d85078a0e0a8a38ec17507f604f609e8a92839701c48a9413d82ea1bcc0e58e830006316c40289f71896220c37a8fcb0f0212e44fb89fd189626fc40f813d1ec60dfc1be881b0d422c347878745115a2544231843708621ada350c73f151d04f64fb8c4b103e0db43df878117de53cc034803f014204f400785e90d1a13b438e860502323d8c6ec881b0d4229bc80fc32703660c3a350c9fd137e27dc625873f25421a840e782d92a1d316e0ba81cb18b53f2e58b8b090e7e206a7b1caa125022a9a7a0c10522e92e7e2768b9e98b7000c62d88509d0717ac0ba8e831cb21bcc7a08b2916362c8c3c18b0516462c4459495330af612e4af9880513ee27f445b89e30e0e1f5c7ea851b211e2f648bc4f498be617dc2d88d7397de1034991849d1ae53d060ba83fb1d0717ac549800302ea1bd40e5888318b63a0c58b928116113ad615b84229d0721443df803f100a27dc625947113ee312c40f836d18f64efc15b804503623a0c279871d0e32003c1328c2b03361a8463389ef15413a0e4fb8c4b103e0db44fe89bf0f0217a409a80f10846003c193868b0d4211344f7848315423d8c35b4e679d061f7a62dd367110530661ee803e8ed7312c45b881d1cd61c1c3c18aa724fa2af20e5c1750396) (q (ReplayFast.packedGroup 6 0x1bacaa485ed194e38f483d8a67140e376271ed651236a2a1433486ed150611742b78e3d11c23e844c08c57148546d643986eb0dda008419b816b0ba2036c332924902865772876c3191b393e8622e91df25e6258271eca2514460b2c0d388e1135a2fa2653c32b17c22a046538a84999f05ac2e880db2492050c2134ca79ea219a45418bdf88ba2f7c16488e1135a26045f492cf0b052f7e22e8309060e01840cd8ca697472abc32b933e9383123466743bb80921baca9a83bb1382282e54e8a9b153255d454f49c18dd62a0454389c11f421bb45438ba30dda19a454390ab211231ec5058c9717be303a4e0c669150e26ec4e089bf18f6312c4d28a1d192e38f27d0ca0d19963e845424ba394322e8a7d0c60b1f412e8e855908910361d245d14c0fa1da293a5efcba31436332c0e986111f422a125d1d16d148a074e33481d32b22122c5bd4a0b984e2e8c54143bb80921b7c6ba8cd10dda1bac8da92bb102a17041dd869f15322a5c531957b14525cb45ef8a0c87773c1450592010bd2043c5978edd0776071c6079390a577551c2d551b580921b7c6ba8cd10dda1bac1f795b50d3e291c54d8a9f14c655ec54c8123a91619a48da845d257655845f489b31c4e267c4dd8a1913621fec32281d3107238ac80281231f6156d61958f05141648042f4810f165e3b740e396032722003c02a944294173c1498d85af12fa492cb3084ed165e181408d8a0aab231adc3cf8b7a9c7b42ac8448e3d210554d602494678dbe2a226baca8b1526519c6ba8a94a19f32fc9d689ba9c5f2f74a9a93ea9aeb012437586df219e35d45448e2f127256445528af115fe138e30584e2ab23012437590cf0dbe35d45448e2f2b2224e632b8938ab23012436f8d75151238bc3ca93ad137637e45424e2fa7d6120c54687351c5e35b2ac2c45d168f391c5a38f0a9aeb2a4c02486df151201243758a8115062a3422e8d218e6a34846ba55758c162e82ab3ca0d103553a622e94e8aaa7002c05150cfa8ce012436f86eb2a9217ac5428a8b1cb22a54b6f8a81152632fc4dd8c7b2c02433c54155498b7231fcaa3c5a72a6b4804925551595f21e545785511a6ee29eaa87d4d71625541e570879515d1519e02486df0dd6216c426855b12da21243c087b5007e0f7409f85e909b6541ca338a84aa0f2a8c5848b1516362ae439a8bcf179649f2a33ce5915264f6c50680c0a7b726f49ed544d950a2a2c5418a9315122a04797933aa7b732fc540539d8f7a4d9a95fc849257e21326d7d4dd1b5d4afe9d0930ea4974e742f4517b837e0992879c6751ed5403e2c08f0f80e619ea478c8f103553b56a448e9c9d1f27144ee404980922a42704c2990f1e3a3a6dac77303721aba601ccff104e15160e186ae89af3624532413d95462a9c552878300b1035e58b94f9163e519c53a4059954e291c6c48a96809305d426b86fb000604f402c85ef009246c406b94dd0bea4f2c67f85f90bf61dcc2a28db503860ec435787ff180536d67a19651150a2a348bd8d738ce22a2a601c681061a146c99a85e88bb329cc6a08aba8afb295452b8671149a293c7db8a428a8b5374a8344d7800605d409e80590bde012437491b101ae33fc2fc8773037e1abc26b96a68a3714e427a44d7a74243ca108caff02ae28e206bc175027a016400185ef0092146c9e591b119fe1dcc10880d70762070c35787ff0d021a0c9b68ed50619035e0018175027a01642f780490a3608442fa85fb0bf24f2c19e86fb2362000c42894890ad6035caef85e909ea12de00686811c11035e00188510016514c27a84b70bd2176475b813f0cc605c426b80d6842333fc3b993cb23621ba40df86af1092214441583c12aa23c3c149821126da201460189fd0fc624fc4df95090982565a28dc0032a223a749e585f90bf6146c37d94891ae5146e424882b19fe4f2c0df857c809305d437986f500b204f40018049201e216438e88590bea0fbc0f58cff2ba60eb4ada8241100a27dc6138781289a36d440289fd13c627dc45b8c2718f627d472c851b249629ca28dd2bf0e0e1c243ec87d709f6146c10e85450545492e5858b1515c22bc48908be6a01f05d402c804929ba1bd4379813d000617d467f85f90bf6541cae9844f201e0ec40de924b06224f9c183801b0ffe4f6c3e4828d05060852a83d3a11ae5247e8d6891ea57f53e458c8a749e9f28d48e88ab69c4b2c045718abd14ea474451d484f957a49cc55b41cb954249cc5534049827a000c0e580488e2b2bbc3c18af2839721644244049809205d437a813d19fe0ec40de85f500b23964001857d100a27dc45b924b06220c1c16482db10a2577c2f484db151a2a3c49387150ade2bb40e58aee8e2b2b740e58ade8afb33fc4248e9d2a22209c38a411f9aee2aca024c0591cb205d437986f5027a000c2fa8cff0bf63894395882d104e098412e91e5109e2014ae983c113ee27d4b288c7b184e246c45b944d009236bc1ed811f06222a24541842d0d3647dc00d821503d2002407b85e909b615f45398a711e2629d22bec2ef069b35f4542411f9cb2047c58c8a831fc240c46bb857d15da2da417b4049900a280444f89f7184e574c72c9627023e0d34260804905322a3a024c36f0091389609e80031c4a21646834e25827a17ec2fc85f502ea016437980032a1e00f401c96271ae6) (ReplayFast.packedGroup 6 0x1a9419582fe8d4b5ee4a8f42ff815e01240e986f70b8e04f43ba80450b2202042f989e9003a17ac4a795331cb2205c43f8be1142e003c3b2856b09b2120c22385e91d2e577c79b8293151e05447f886b682a355fc3c18b24827b074c37b813d008a11c4233877f04c60984ae4960e827b074c02486f70b8e27a42c88081277e17ac782800f0d163bfc1f484f307720bf417f85e904ba205c74b842310fd02be549813d009202bc37291b103a60544352814d024e2174424930f291217b42f8832b22922f84018936d0386196c77586ae8d4b012495d880f257d053602486e70dca074c352885f10220532352c0490dca074c424884d261e1a94bdf421195c239ac5624151827a012405786e5236219fc0a8954910ba21243de84b512fa58420a8c0af0cfe2eb4b08414d8042054410887830e5e053454c8a4b20a62aba0a6c72f24b6053454f4e6b95b6542c56c4211959e2b845788abb1cd62bfc2b7848d103e3e6c5068a11130a332c4d28d7d0b3a192c03080910296034c1084151954e2bcc58f8ae329f2296456894af160219c4b918a0d130a332c4de88e91b0e34c45fe86bb05a6054209eca9321aa49ec02480af0dce1b940e98a952afe54d48a5934b09062a3c546872f1b7226fc4de8a1d13c239fc09e553595022a3ca9a8a8ca1ab2a4c93d8049015e1b940e98a95150229f4abf8a8f2c0e2a1486a8a8caa6b496c543551b879e224286ac6711df626ec4df8c4b116e287476490d50e1153febc08af10fee4e0a980c2d9260149ee05781d324f54f7e053805ea6cb195c6e3527b8cfe46c493d9610a68b19fc35783b90376586a057ca93015e2f247a8cf5115112f2602481d3268a1bc4119d2bb101e213495f884904664c545e453458092074c37b85bd17de169c74f924b0942127494d880110be204438c868d29fe550a38cd66113310b1eae284bb22b2494c56840a188ba2b5a049c6f7009216f42d3849d09423a7c5f794f31e0a200492580a103ca598438c871f01260f9414882c704b2096c18640af815e2a4a979c45d1bf24bcc4dd40af815e074c9b28775008a4f7c9a28a88a7bf0124093885d109253749878bd70bda14cc9ef832f102e52245f085f100620adc32d842ca7bf1bdc9f685cd27bd4d169b281d3009254d4378951b09764564568845d2689546e5748ad708ba546aa9ac1d326ca02bc02486f72a6a59c4a8f55358b9a45229b2ca89015e01240e993650de23d4442e88490f021efc3de948b151e1cfca9a9547153a555e99d8a98aa8f2a0439f8e1b08ba2e9499c8a0f24fa2acaa9ac73f15362ac47118dd124f9522e0af803ea73b2a3c7dec73f09762ba456b8fbd15854d9605781d300921bdc2e68f51024e21748a488490f021efc1f181390cca150c547873f00cf019c40d52cf949a414c5584f5183a63a6a6bacd7515593a6eb388a949c972c1457b856f16522b54070c48d0a9e392a057ca9303a602bca9980e1154e2a9454e8a9b29ea2a8454f878304d2206c3068a0d1422332c4d2859b1c7b048432240e1815e074c02480e10de238f45658b0d1616496c57d4e3d80920384378832f03a638f454a80af2a6639647a8918d23be3a6a7a8c85f10921e047a891dfa4a62a027a8cae1158a433c56c4bf39a362b42070ca8903a6012471e8a95015e54cc72c80e1018228345078a11142626c44d2889f14fe2a0c54788f706ea2fca0a6ca51156a2f0c829413395e635a457140e1aa66396442f884d27da21241e0878115062a1c5428a8f2666348c40d82d308ae117c5068a07151a291451389b104d202548f4860d029a038409940af9c7a074c0248f510de202bc54d8a991542117475540af865e2a548ef8acb161a2b7457d8aed091a15bc2a78ec12b022834508898512c6332c4d28581098a1674325806100220244057814b01a628d28efc32f1d82463474d8fa114fe1cfc93e8a0d1362386c540518d95e62b1c56c873f24a53ef6aab8e1a9f432b4422e936504353a6e56d8ae3158a2ac42a7873f091a49f45068a0f1362258c4de89e318ce131464e8d610336004474d4f5194fa2a240e98e3d009219a454a8ec115062a3c39f8a7f06ea49f47048a0d1422284c4d889a5113e2fce9c08a85080319a44d8869908ae15bc47482d305a2291454391e911120a84767815517e61002760c85f109a4e744244e3d83a659ca6bad739154d138e2718acb161a329e56e8afb2926228457644e39062451c8ac84bb15a252ec5d0443f961a2c2c57d8aed1d824baa0e9ca8b009235d46688a951526012436f8a8900921bac0e98e2f150229f40e985eb150a138c54341d38092074ca3343bb985a137a0e9c0490dd635d41dd95490dbe1bb4334843f03a6329c54d94f5153255ec22e89b2994f19a437686eb194e292c557907b14ce24644c94ca78dda329cb0686691b3a15bcb2888e9141a5cb26ceca4f156629ac18982cb1b39329e5268a69156216868c6899283a729f402486ed1aea0eec3759549087e2a04542887315063d446538a45091a39f43348a2723be25844af896914fe31ec6138c1b17da332444f8a0512f6325c8b385a103a5329e2e88cdc887f19a402486eb2a9217b437f86ed0042329c54e8a47153653d454c848d199a2f7c531843f12c226348ef859d145202447de816b0ba2036a5efc32b17c22f7a653c6690092))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x16822bad651141229f49b7857528e92826b668a62927321dc2e8816b066e15a401d92488d7719c462445a194c629ec814948514c915d61bd82751d0e30b45204421ab161a7c0c89475153e182c61440f7815e074c02480f70aea16cc5ee93eb0b4208cc94d96510de253cc9bc849d10be16447a4966114c24efc030868d1526490453e84210e564b9472f8a448b43012407b80af03a6168437885eb2a2d168602480f71c5e15d65498a8903a602bc02485750de203dc2f595170b8e19a4547873f2ca229f42d08a610572583450689b103de36a42c88a4900c24cb48c145a1aca2012471c831114c20dec6128a448aeb2a4c5448939009203dc2d081d30dee02bc5428a7d2ca21cfc33485eb14120ae45068a0f137a23a447b85750aee1aec6fc8a808d7728344d88c67140e24943c087831092214440883c10d76475c0d081a91edd28262f5885f25a60cd44268849003e0f743c091f7277e27bc15b8a0d085a26f46a196188d7728344d88c670336283c4f189bd12c61cfc3348a6d14ce153c6b0848d098a0a4c35d80111d3124e60e98a8e8b4303dc0e98f5116522c4456a8b3115ee123465093850bd62c1217fce9b151103de05781d3009203dc17f82330de22fbc2de85a72536217c5498a8914c229f42d0873f057228344d88938846708cc02442ff815e074c17f8a9315120124b288a8f15061cfc33486f1150a15bc47089ad14c224e66d48a4485ff03dc02481d305fe2c445738ad515ee392c42e8d8125e50bfe54480f7009202bc0e98939167e1cfc17f8a9d15362a6422e8eab14124ce217fc2ff15052cfe5798fa115c528263c09242927303dc02480af03a6217c424878112721cfc5048a9d2aae2a6a504c1d3015e03dc024885f10921e0449c873f2ca2282459f8a6b158e0dec6b28e1a967f19a42b78d1b11d239245334a0994d2388c1bd8a09137524e63348aa715e653e45688a751bf20b2c82245a1954e296453a85a115790bfe39f86690572283450389b11c3641ea163c45d15a10646b768b2a81ef02bc0e98049032254cc163965105fe1bc4aa480f712711dae5798ae317e62c3207bce59266253e407b8fb285ff02bc0e995c6858f02bc0e9804903d21bc4a8b41e9aa665714bd7881b058e283c5868acb15f6413c5854191815e074c02482ff0de21dacaa48b3f066a0bfc3b58c1503a602bc02486f12a922cfc15b887703221a3440b85d10cb6007c216842b2c320a2c0f44b3f967e2f245ec8d7596521e2c5984bd9a73a35d25e4cb0d0f162c4a59fcb3f1aea5cb45038c1b151239fc7de8b2a970b00ecb42419180921bc40e98c15056e21dc40088170ba2196c00f842d0856098cb0c9521032207a259fcb1115ce2b549798af6929f19a4544493790ee10923b5c0490de202bc0e98b2f0ed61dfc95d8815101e170449b894f167e48042d78091170a2aac5738b31160a28fc5608a792bae3fb25c2cd752e5a28344698e251f7a2a2259fc68d249616bc937853d2d21253e3bf96030d1a003c95d85c1129e13c4900850b287e00c48fb803f02360ac4216494fa576170492585e90b5e043c74b926f077a578c2134937a576170400f877f2c0620040c8800f2722016c49b4191832a062c84c81910e4e14e410a82830f9924e65948b1115ce2b545988af70f164bca3bfc5170efd1dae3b58b111c962b9a3b5c4e316562ba45898ad726b62be2352caf315c6262451d42ff83a602bc54a96ed027b2a4c07bc4bb151102be09e80f7236202bc02481d3277e070c7ec82ff10220cac41042ff815e4efc07b91b10092070c7ec86e51c5e10cc4a781d305fe020400786810eca1abc25a872b1efa136c5478a8d0ce23c4c3c189c908d74f6c542413d809202bc07b85eb129e1b940e98e2f027a11ac195969488d7012405780f70866074c8d8894f0dca38bc09e85eb151e054454985f3277e070c17f80810b16205c43f8be1001e4db43b286af096a1cac7be84db08d63c4c45b97be88d72c945678af11b9e2bfa219c6831e050bfe0e1944327621aba09ed1b122224d1207bc1d3015e04f435280490de20cbc23582ff2a6610cc4a791c7179217cc9df81bd127220844078b41003e2cfc0078765096a03dc3ff844d09b61dac5948b232c4a516c789476b9cb21dacbdf40f7967e2004b3b844b2c3217a40f4803901ed2cfe16c8a171002064cb0c49399c722f842c5830e85ff0124782832f17921bc44a7843305fe003a352c049027a1bc405781d30d4a17ac7178e592f065e04a5a8b3f2afe24e48679146967f2cac56b8af902a2433a352c049065e1bc40e986a508d7576c022846b0efe163c9d846a580921bc4717832f03a6253c17f8433001e1a3416c81b327c617cc9df8be124625a04b35928f170910ce16d8081167e4efa17fc97d0eca12d209ec0af0af601240e986f70972171c09e8bc905fe1dd4022894f0bd627a42c8801d0be60204238843306da1a940079543104321344249489261d1a963b2856b09b249b422388010bd2577c71094dd10a110cea998e59152620845068a0f137a278c4e58a87151a2a3c5448d231b723c4c3c18fd50866148c8478bd909c111c61958e3885ff3c1417f804508e2119c3bf826304c2572400742ff9e0a171c2c88081001e0fa44be885109061e048958a931512327c6e8821a827b02bc02481d3027a) (ReplayFast.packedGroup 6 0x213441083c10bf63b6c1b68a61151e594453f8a45190f0a8454481a7190d1a9652c8aa714ea2af4927831305961a9265bcaa1148e298c54b942b154932365768a6b1566293ca158af098cb29bc3968a7297e736ac28d44d789ae290a3b2c0d30dee024c057804910a621345b28f891a2617ec7b383dd261e14cc67f882d04ba2fcc40a8337003a13643b28d0e97e7205c21685d302dd034e5f780af0092024c5b28853109a0a3c3758e631b0a342401085f90bf60f8c9958139027e146c04680d3102a57e2069c81701a6175a28dc00b0a3617a25f7c093015e0124429814d27122fbc066882097df02bc024809310a605349c480f710412e4e2fc8cff076609844174093815e17bc057804901261b9c3728b3f2576203c2049614967f343436f86e70dca2cfc0c88ca72b161e2c34f8a9d148e2a6454f8a97091a182c2a782a1216627743ee4b3f8dca343436f91b1167e2a54545957f29fe19c42358a1b1e2e39fcad44b3f8eba4d124cbc409180620ac9b64409a046074e2fc83b2812702bc2f78093015e01240e984090de21bb495d8cff102a203c2e0801f167e2a3c4cb8a32967f33fc2fc8f89075e0adc1308d05042a10b4af18139191d10260499614877729ec56b8a5f200a29020e9c093015e01240e986f10dda2a2cb2884091512386c1dd4409962e2b8c586866917dd074e04980af009210243758b3f185a329c5f9938703a52cfe59f8b168813024c05786f7081234245518b1d1612295453894bd18ca2ae2519cab7154229bc5898add15f628d41e38fec932f28cc4cb8aa315be29c457e8a3715725b6c7f64a3394f62b5c5748ac3160e290422e854f00e2055c64649978f162a0c4cb8a9f159229b45198ab500e237ec5c98e18932f007c4cb8a9914ce5c2c5168fed155d265e3c586690fa2117492b872b105e58640e78c9b137626fc6138a1d0b0e265c03891c490771f447c4886b1ece1cac72c957f24ad1086334878b084232dc6c0883b1aca350c3a1874108ba153c97e8a9d1bf638beab08a18907729ac41d8a669c3719a43e88f8910d63d9c395951302a235945568af915ae3ecc72b4d659aca32da6c0cac925e62baa6b2c6691a86117492b933915d5350e54c8ac70cae006265bcad915b64e147114ca78d3e2a8a616c7d1154229bc614c27516252fce5f98aad14f6297c7d98b250596434a5f9c7d126ae1a7cb758a9d148e2a7ca558df697df2bcca5d94af27e52f964d993e097b343bc2bf49b38cd21a7c9ab8a9b148e2a64abd8a2908ba40143fd89b2967f024c057804908121bac5538b0d14ea2964a7c8669059623844d689191b52264c3958f891579102605785ef012610249f04a0b94f62b5c52f8fb322611026ac5869f1415024e05780490bde2cfc04986f108122a2c5b5c14d16d603345ec409381262a2a59fc049167e02ba5ecc3bb2f0503361978f8910d6567cad98cff19ba03349d84b6b967e4e249c3886907762b2c6538b1287772a543c58b6b153a2a641dd8a9e96d71e2c73f8a1b137a388c540896308ba40fa204c049065e1bc405792bb0bf217ec67f85c10766102259fc14d151d245656b8ae924ae2c1a41dc60b1f0910863c58aaf15662ad41ddd3851bf1024e02480af029a1bdc0498a8f01ee17bc0e98bef0b7a492c2d384470a6a17e427a40f7829a3e24435832b0bf60eac67f93ed04c24ec407b830681270124057814d01264e249c38869151e074e53e8a8714fe29140e98a95150a0d363c5860b1075074e5448a850e861d043348a9515061e2c73e8dfb0c1615bc9c98e0b1436287c0e88491199623a44d29019009a3b3c5b5414d90ce32c207bc0570115037e56f935b163502be5458a93015e594402480f7236205342f581d30dca108411986e7077626e454780df151a0d3439787832a7d037e024885f109a21241e0930f0a7217a406f8a7d06f632dc48a8a13103d26e653a8a6d14ce54244dc8a728777074c02480f7084202bc8d8814d0dce19fc4008a6107762f64407884d167e29f25ecc591277e015c7ec81b905c12cfe1e08dd913135c9c50943bb90be21341ed83dd0bee563a1a6c23300920d341bd83bb1312292c5278a572e7a3bea4c4c37b05960124119898907822134407859100c25cb4506891d137a0bd41899596931353bc49e89bb1f16565a1ddc37b05962bcc52c8ad1157a2c7c18983bb101e16440308ca52e590eee424878129de26ec660434d94ea482c1a6414d9526074c02480f70dca108411980af0dce0534b28885d10921e0459f8821151e1aec5f28a61150a0eec1bd8a7c877728245418989077628b259fc049236229f4373812710ba21243de8a610cfe0a3c372948b07c653b409c86af0ad2066c2e88a452096282618c8a268b43168452746bb981e292c52786bb14ad1686559942d15e10eee2b783bb091a4c6451c45759d464b3a1a6ca63148629cca048a64829b2a4c0e9804901ee1b942108233015e5944373814d151e298453e837b046601247608a87150637645068a111426261448e89a5113e2a042a7864b0296291426f8a27004215d4408880f01ba01841a64575909a0f04b5c44218842012407b86e52a9202bc02480f70dce5852210c04901ee1b9c05784210bd65852210c04901ee1b9c05781d32b5602bc02480f70dce1b9401081d3084215d449c8a952b82)) (q (ReplayFast.packedGroup 6 0x378c158884b01a21e0414682151c16066c2468acb163226b45f34e6b8ade0cdc42f88d926ce38e442585d30f02382c2468ad49c470f6c9884c258c6e18d43038c250bf63cac01f8de39f12217c1ed884b050617fc2144c258596217c74d8aeb15ee00fc518837b07b601c46ec9047109628340a58283123a3db421549af90be2a6c01f82cb07b6212c3c0828d05061efc6f18d0d1f1217ec56e872b184a05bc19b8e390ba6034471186f7042a26ec0cd89ae984b10ac2148311066a0db46128a4c9bc72b841658ad915c62b9c1bd8de304221cbc735881f043e283450789b111d2272c6ab8f13129a423c34c86e515b93e8653e8d0915062a1474dc8d91525359631a8637190f00fc1ed892590b61ed442548df94fa01244928a8311be181c1718c871aca1a7c3788e9b15e62be459f903e9d3715bc6a18b0716562b5c7c28b3f1625350e6a19716990f01244928a8311be181c31a8637190e2a12724c7831f41321e53f8c870ade2a4c42986e5151e2a042468e0b0f021e0c4258a8d0eba0f8c33f95209b632c345d08ad0990f2a4c4298a8f1b620b2c01f8a89148a321c8ed83c10e5a212c3df8a8c9b631bc45438d9d95123e145404315862a289a492c92514f935be3aa9520924b01245418607124a35ba6b2cac115ee35945984d6f85962a5478e8e491435249602486eb1249266e563836f1b39249630388df05962a0c31a8637124a216c2fc85fb19fe159c3b68d6f04b636c2492caf715aa15bc246898291bf237c53e4905a06202e246fca83150a23662b790d48fb7002c00682e08c33272c46f404b8cea19cc338856f120a1d1c14f90a7141a283c5038ccb13c62494946859d0b32186474d804a8c3314ac28f87da809704bc30c89951336236444a804b07865652946c6b3251924161b782cb0ade349c5068a07130a332c4929031111a236c48296b10096038c095859aa6731e2c67053319e964c645bc932780e6160298cc74303522f9a643c36f190d22ae3ce88aa908713bc42152fd9062549a776c72d1dd94bce31f809a905b20b475d50fd875243f28e2c4ab23890146167805082a31f440a852e58f6e479219fc7b710ba0cfa5fdc52b17f53dde3cd8f76990f0c4c6434663a66a198a96ac3a529594b3e1958a60a51f03d49b1484387c2210a4dcc6b1137149ee1f0949c999b124c6664d058bfe34121a8c4ab06a12e0e16b8b82a49f1a2496a52438dca518a416c82d27e143f601593ae8cab0b5c87e41d58cea0752329c6550ca545d633f917489a318d42684c0398061022920c3d52b3148c69938f3ca21300bc88451d7805e521a8e2c6872bf546de2bd95a6a35b0b74a9c51838ce2515a8bcc631273d456616592e480a315cc02844bf8f7e12fa0afc62d02bd03fe15b80fe82a31ac40a841858cea0612898c1472a993c9e2da93749cbf1a347934db58c3a397a0e2c863038913ee3418db485ab13ec16a512b85b24ff288ec4fb22f104361ac810c826b04d4b6445ff84c617fa877cb7911522d2c0ea8884a1ab0b2c67ad11d1bb131ce7e38462878b0f140a78c72923f33d4500889f13fa26fc4fb831706de2b7c57094f71b72263c249891e9a27053c3208d12a1a718340a7864483ab1e3c0ea86b891831e3c8d686b88cf701ac2b78f4b2786068433d88c0a19f0f243d0883ca133182c75447678eaa1d9a842d65111d1047e08f8abe9c1f1e2c2a788371c5e287c5328a25134a383a717c78b0cd2495c3a087431c5e20da7cad70b15922abc5338fed1459108681f842115ba524c7ca8aca9cff2a143c58e7ea0ff2c2456f904f95fa2c5c58a8fa11599412e72c8926a08b16ac9a785ae9cff39fc50f89a5150e182c3228a2702ae29fa81fcaef08422bb2070cae901c22caa814cab515763e8455740e196262be458e8b071f66038456b4c2d940a29fa057d36f1fe202bc6164ff1961a29d451d8ad1200a29621ddc3bb16253e8639692569edf4fd45494f6791fa46dc842498994fa262415c4f5d8a9e019a7a8caaf24b62aea7a4cc832e593bae2f68be09db7070c60a4d578aee355a760c06511093aae2a7892a9d475a4c6b5439f873e213274dc78b26993a665128a3b147250b451144dd86de0b2c038831509b93a5e03d83089d0f2794731d1fb0e4d12de2f4850b09ea146c25b4e5f8b7216ac9a5885d2535315ea7c84bb1f6530c65778a7114aa28dc56689198ade1a5e18c8c3085f301c41bd82cb0ade23844c08a071232315c96f869705f1395e58d85c10ba6392a724d4fb11d1386e53f907f144d38665828afb15fa507c5834daba5861fdc720401996622bdca6080189b03456456e4d6788ba359a6b2c56f212e350e7ae8a189a372abc9da8aba82170154085808a975f0b243fd8baf0611344e88685989367328c8e440d397422b52057c9b3194d024e54a8a81150a55d45444049815e17d402480d30dbe024c057885320464f2c8d88cff04be3f6441040d3815e17bc057804901262d943c080d30de21bb41198a8b1a262a245418d8129f62a140708a809a272bcc5688ae325e62c325f7c56f01c11dae5388a6914de29ac68d8a668ecb1dac58b40d397de02bc024809310a621341e080d30dee1d94b288821151e17ec76d836d1a2629842e98a7d14fe28146438a4d14a23fb45114d13809202bc0498853102e0c445f780d30eca) (ReplayFast.packedGroup 6 0x3c1c30386e508022a3c3c58df527064d948d8872b21411ff602580d101ee19a4a3342b38ce219a402486350c6e321c42f892b0c0e2a243728a8f11b2363210dd311007d03de545821b019a2a4c54280f700920acc30382ff150615bc3728401151e37d45404401a9622caa159c6df150603dc3758093150d03de06680490c0e18d431b82b30801033668680cd01ed100623887fd150a20ec372840090772a1c5498a8f15121cfc8ef881b0ba628345089079144d1ff642f8471065600fc5738ae307b6212c3df8283042210ac21285d328090ace6b28048843701243038a6314d629a42b7821b14ea0acc3fe8a7a86f7594449342b38092298c535821b14ea29a42b786070c6a18dc42f9367007e212c3df8a73241a594415985fb1bc605bc96785d31c710ace53c88e1140e379a10dcd6511bd03465458a7d043619a402580d106f60acc59f8a888567012478486690fee181c5418c25114242c41598ab515862b044e086e517450ace33887f90cce42c441d8b0715fe2c1484b82b314310dee02486070c6a18dc1bd898310a64e242048e58930701243038a85150629fc543883b952619d4339866906ea207c5068a11130a332c4d28d871afa5e2c7f38643008645a47af437b8ce2199c5358a6914da29945a28a73007e099c1bd8a7910a620ea1bdc6750fee0dd440f8a0d1422261466589a51afa3f9c2cc90d300864432068c0490c0e03441bd814d0cd21b7c450cb1116264cfc55b437b8dbe2d12068c0490c6a18dc338894f0cce00fc0688a8c84372a2c53e8a85150e012c54188a10ade42c410d8a9513820d363728a808437086c025804915060dec450898321623c1c5448a8f14fe29145b58baf06620d3439592090ffe1a343458bf99b7e26621a6c34d15292dae54a8eed1519086e0258a831142086c59f804b00922a0c1bd88a11306086c54786f116d52ebe73f8a94930715bc3038a7b2ca23d5467248a186f60124303821b10a62a145438a61271210244508a7f151e2a345448a450e5a1e0c2b78e0b1b1212444f089e7136223a44d28d530d360b4c76791ea91431bc46ce8db0843701241bd8607043515466138c4b124e36445d7421b9526086c2008aeb158e2bcc69684df9b763682200ca87151e2284540421b8de22a1454786e5151229fc39f821b06ea348c5068a111426382422f89a5113e10021bdc0490c0e0dec26f814d14f629ac672856f0aa1137e3038a93278229fa1bdc37b029a29821bdc0490c6e18d4a33885b0dd62a4c1bd87a710960f8c140828721021cac8ef437b951a4ed454042f9a47a354c270404b95220066024801905f229f431086230c0e012c54589af0ff219a45418a9513060dec26f86e704e9137e33487f717f22bb21bdcce10dbe2c445768acb146a0decbc5898d1236137c3768a5293071bac4c14c2982d61744924404b8bde012a5fccb0d1bea2b2a210cb130eba2c92025c6210c0e012c58e8ab9267e2c6a025c6070c7e188421086691852315c02582750dce2fe2025c42115f22cac5618b3115ae5e2c02594e11319315e62b86df17f357b45768acb10722fe4bc54c578dbe2c4a614c6210dd62a544c1c6f104e90be600c82f9130617bc58d498395be2bbc2b790d515450be602480190c42181c17c8aad15362a74171898315321234b2893f2930753d417186eb154e1ff63c588350aa3421450d42f9803217bc024801915260b8c31186210c0e2a0c17c855113061ff457686e728e9260e37886e518511ff6165856f13061234a57933915ad15461658c5719e90be62a88a830596338417c8a850ade1ff4489978b0dbe1bac5654ce182d60cdc2e886eb19c10be61bd82cb0dda1bac17c8a31149e43b456342f9859615bc4c182f9091a28b2670c6ed004249222a8c4210aa2309657c8ab3267e2bda2a8c56f05961ff4493891314325e2c2a886eb1a862a522a8caaf212e2b5a210cab115d24cfc57340198092006454587f90c0e19a42a88421135e309454e8a9b153e2ab45508f61106a1e2c36f8aa6984b154433482e30d3e181c37886e71622440c1bd8ec7103d108653e855105c6309434f86690de21b9c5898421161930962a882e311bf1bb434f45518ce2181c31a86370aa2217c6b288df125526be68693871cb124ae46c8af091bf217c46f8671007e0f6c42587bf1cb22c7c57f88a10dca2b3a46fd4f711b3388c01f45518c6e18d42a888530ce2199c01f894f151a20ee3ae87bf2a42212a2a8ca830c0e29f45428a930cd22a1c3fb82e32e5a24ac506898519963d642cc40d19ade249200cca8b0092181c17188df1f42034400c8a9d15f22b645758af30f1620d46708a1b143228742b98571136226f462589e32d762bdc6868f8915da1cac41d8c9b19421f5c960851d0aa1006653e8a8301a23e84303856f00324e1c547815119c22a5200cc8d91aea0062068c85f0c6e18d47d08607135e034454e8aa7153e00fc1ed884b05061efc61283370856052c7358d0d1c722a842e98f85153139ae5528a9f15561cbc803881a984b217c1ed884b0f7e28a46128de30bf605ba612caa515561cbc6978d3a81a33e8431a8637135e217c3038c25066e034401f83db10960a0c2158425029639ac2ff8f889cd72bac8238af681a30cdc2b78e6b1a1a38e42e986f7007e0cdc71c85d31f121cac686885f07b6))) (q (q (ReplayFast.packedGroup 6 0x53c45188d1002e026410091ef1f5d24fe4c28d3a91f32a0c2288ccb11e61bc454048f3af16182c54a445188a22982474c885129a3d7c639854d1bd2279a228c803009600040fd8a9300022a0c54389851b0e47242284437892210dc35b4451930a40c4372856f199626f4b4d8a810c1a32fc746845121e522966b58a949117000435ac6df151d190601f85258c6e0f8442644058fb2250420243f9996200fa0fdc853080d00065308a89000229fa06fc1530c8902e64d089e10fba02e4308860f0a4a481a05cca1b13c2268405c864880032a140008a8a817320f41fc87dc80032a1c4458a8301be02e4401804b11d20004305878b195e3e140fd88e28003258425c800083f7291418982a1140500061a28a5f06260a84501893f1342278400081fb0c12183435a878f169619043a087430fa614945bc464185420c4c334856f1b5239144d689b50c82238461a840505ce35f235ac2a1062609a43ee872b0c821014201836d07823a9c4798cfe83f70c4c1508a031342069c2b78caf114a1e3c3c681fb1b5242f498c87d316f2301432441fb935a26dc66488ff0b321ad40fd48a5995e0c4c1508a0313c2069c334856f04d23f543ee8e0b0e86151c2488b79115222945f788f9131a26ec7fc82031fce2d2c04a801697df249c7188d329407069c2b789b1130a23ec48e90bd23ce4cc41018071254523a6541888b01be1bc45f788e912c319a42b78ad71f0a280c304860d12c2257c63d8c2717da4cc46af92971bf12fbe4b18a81140712346fe48e98c161e2c474400182a2000430588e9995e238a000c9e102a23f544e486690ade2c9439680009117222c5474269a1ea36a206fca8914c202e4401804b10a63a4c66f872b111629fc5438a8515060d1406f893f134227244f08a8f1516214c13490d3265a23a41c08383245923a66d9829f05320a844748a5684d32fbc86986f104d22b3a474c7831a4a1f5a134c7830fb21f5c14f82991a49037e72c89b1130a15bc99386990d3640c45b440b99116200c02580b914e229ac5348a6d14ca29bc53c8a75097629ec67a8a7514e6587c90593ab04d102e6445880300960d1405c80df0e172c6cbdc8b308173222c401804b068a23a457b8b0516362b9c5608b11165215bc3348e4b19ea2c8ca998a030f0627244f08fd500031f643eb829f0532151c692860d195e382c4588029092224244b984e10e16088487f80010d72331c05c4d258a8e1e0c334856f16963cd4481893300e632bc993888705aa26043858bed21fe263a689c03f16d70f846584a0393622c445948b231bee1bc452e48e99116200c0258a8316d62bb455b8afb161a15bc1c28cf514062c2c5aa8e3f141a23a46b44cf5984a2eba474cb0d16165d345078a1113c6272c4d290d311d12ebe5dd8cb1174700fc25fc4bf05be03d48ca48e999962c2472c8ba311d200d430482cd175d2dae4458a8315162a3c39f8b6b2acd339601c863719323e025b5c73f136236a45b5918d0de2293a5b5c985136215bc993903116d532c601c863701e6525c8ad800f193313cc22244bf8f7e08d425f868b18af13cc3944c258c6a46fc27887bd0bd22cbc3bf8bdf86be1c925edd15b001d09c633486b904e2252a5d7c59920ea44324a5c669197e1adc7ea849108c1238e334856f1c16124c4d089e11436483c86791f3116a41c445440df9c32238c6ee80df16122adca498bc91b8a349a06fc94b15de2ae458b8d270e7e037c5068acd0de243da4a5c4bb1296451a471cb1d15d23ecc5618b1316560e1439f8825141a26c44c288e3201e319a5d1cb0d1616280c7388bdb1e252dae39f80b8968b2cbc3bf488b9006012c445876f90ce1dba4d7c4f10f523bfc81d494b92964d8464c9177025a47644d0498385be3b7c882931700bd252e2b78983199a4d8464c8d6b04f63312445ca6115262a14541894b152a222c55b94931a4e283466586eb2205222e2b787d1135e2bf455c8d27141a281c4c29049183631846c39031193211741e4888a935f26bc5434b3f907220d41e087811d0926be53f89838c1615bc6938a0d140e28444c28ccb2092306c4d29031219e190c68986449297200c0258653aefe216c4b693b70ca524ae27895af2125222e305856f1a4e28345088985134a3d2c6c3888b2a89237e01c80f30bd2142c7798b2f0c0a0da408c928f11be13d4006823a91bf13cc873465390b65dfca9b884c827b012431086531516033409e4869a28e2bb242acd8115d1194e5458a830092187c0668621065621dc311860710aa2be457b8aed007e252c15a86531dd610b242ac0490c3e1bac06686230c0e253c2b78a93151200fc54082b52f1611744c68bdf1f1a31ec01685630f02580476e951c8ffb29f453087fd10aa21a420448558dbe012430388552e2e286462588d994fe228647e8a9290ab01243108a948ffb2a2c2f78a85009218843fe813c907759bc55b413d951e04f454a47fd95060124310860721622a5441c8a1b19965e2c200c6eb15010e7e431839e85ff178467f88272d150ace3968783174a272c47b901d05f103de42a8cb080972a440258a8a81a31cbc7cc80668097034402580f7135e2a4c02580d101ee1ff415980491e123c1c33887f70cce181c17f840115f22bcc578878b1b8e1cac8e094a921422d0c39184ed23f63492200c0491e12) (ReplayFast.packedGroup 6 0x35f44c089851836283440d959b0423182cbb74181912e564a0acc6df15062a2c54380011a1a05640c0885f1006012c1ec884d0c0e212c3c08a930d222a34338856f14c22a3cb03925b1c7e4ccc0338e0b059a0b3c2a684911ebd060654180011a1a05645438a950d2255fc3058835143628644c28c4b1526207cb0f8d7d05ce3d820acc0011a1a200c02588d115062a2c54a8a87042200041f78803009605641e0818129721be48ad418180020fbc33f821102b20f04401804b112e4f54ab882c905be1acc3958181001d1ace305933325561acc6e341598c1615bc97e89c11436286450f89851996312c4d286e51afa406440d8a6715a201cc038874702b11be60769110856703b4302421180023434549418189e6377c784872081a7339401f4001950a2a0c15988030096194c37c821100020acc0a687d101a6200c02582d7068a2a2c549856f1cb22a1c0c0833115122274999881b141a281c4d889851836361c7a58d7d08ae011c45d8a5f148201bc8f448bba1322a3244ec73515191be637682b28303396444e81811526206c50689b1130a35f40308ddb0615154627082d517e9060644e818115fe1cd45824181913a15bc72c82e303023c6439a87490e96182c55d855117424d844c6899f219e1be20c0c56f15822cc4a608b232ade333441a8f830e721cdc50d8a19143e332c45b89a520321664767804d092222b445488bb12d606046a3489d8ade396457d8b131622543c4798d6a85672a0c54780d30422200c0258001113a26dca998a8b15122a1c549856f151a1e0c6f38e3f00ce283c50884570a8e0acc4d290d314fd2fbe5848ab714a62c44b9b8b0a826704cc5944b8d9ad22c424eccb0d16122bec588930d159526de16b83a110a620bc73d8cff1726095c3278418913b034c10889b7113a200c025800105ae0e8400485fb19fe06dc20c489d81a6084444e89b7aa663864549881b140e306c7518a94913b034c10888030096000416b83a1136e366c44e834d01da1064a5f81c71d4a09841e0882f12822a1c408899900c235f44c08c1b152a275e305883c92832ac456e8ae315d22b847768a4c913b200c02580e1000120f6abf883c869b0b5c5c18369005e00aca5f934081c30e8416b834d2989034e401804b00020384298865301a514c616b868d046e175ca3587a9007e03cc1b48fc92465034e000880300960b5c4db89d714063c1c07088030096000416b8211029a26dc4ec89d712824f24501860701ea0fac01f910506ca14c42ff82bf06da1fd454186eb1022034c4cc8061113a35f24a0ca0305ae3b7c4a08fce940703d4488893f0bd1276637680e081a72c6c0698b10928301841b68a831afa2614506967c8baf1eac11a946a81c3038400088030096084467a88532711038610888030096000416b89b70cce1a2c346899110fe003c42a80f501c24fb427185d7128224446348f071dbe0faa4a0c0f505ae48cc18084ed00be3c842f445d7a88648d403084ed1afa17a44c0860718365b5454a44e3a97e071c12f864e81c3215419786f1102e175c4a080e109c64c2c58449918742438467f485590aa2b7a4a0ce57162124fe276923291f713cc1dc89e524124c6a1a6c1bd19fd0846401804b069a194c10843058c6e3e02108c34d1006012c0008409127e26dc34183050dca08445e088fb05ae510c183806106da499c4a04305860a2a0a47dc33111f50c164db86831006012c000834d127e10245e081c31006012c16b80f517662e0c303836d060a017c0488fe70dca26344c88c4b137e207cb1249b79006012c94c8000935326a458d4941950e25046b489a996522b546e68b2284232b7c571821115cd25866e68aae928335a458d493f8812234247dcb2f05ae2ecc07a8f2117060c0402f48f985ae48cc91a83090386042c5c148f38aa22862474c2a11d61229650c8c4b2c2e2a4a1a6c6df0699225e33f875f09da2794a5492091117139467947d585ae48cc91a83090386020c018434d95062a2c5438a95151e15bc3058df50699102620485f90bb6204491a478f8cfe1d742ed89d8884333fc117952f274a08062f2836680032a145458a871006012c000820108421e3c3ea865311a22af43c18aba8fab1a448068ac28f1f200c0258001040210843c08a8311162a4c3c787d50c6a18dc01f977f151d1f565e38a8e8f1f29842b78897130a4724818889719961e343c787d50b3a12341a647d5870a393c0a790d3025a267c4d48c4b113e1f545aa48978f1a1e3c4d08a0d21a62d543e987470e8a352c325488b950608044458a950f3e1e84530860b1a4e225c5068a11130a332c4d290312032434c727488b9006012c0008201152610863c086df03f61084595957f0cfe1d74445442183f61e0434887830f160544210867f11171b9439087230a1208bc11b8b9084030004401804b0402283450d888b156a22945608d6b1586234455d86532bd5234633f83f9177618d43de912309e221245ea8b8d0e510fe625f91bf07f1229655a81fb1ad62b0a445c88b150d223e882823a91172984000820114362834401804b114a07ec44544518a9e1142445cd271525114690387dc840329fc5308a871506222c2288ccb000223e4479893f040110de24892f6840326f4522906f05420c4c2b78ccb130a23ec348857f206210dc4748885111e)) (q (ReplayFast.packedGroup 6 0x2e45338a6f08ba153c7d484c72d6a3f7432440b98f162a2405c8a8088431e2c54c8a63154202e633480b882a35b6c51b8a711fda2a8a070c001084203840a885c10b7a57140f48ccd19460b5c2198801178232949564ca3950e2a0c6518ab9157a3d445604ca3aafe2a4cac68ca313663a62679cab516022c1457f974d14d92296ae288a52da933360708001084205442de8a398dce07a23a4c23b06cd0546070887f0842000451c953303d2333454987490b4e16ac250849d02a2337e7c38cdba66e17a20a8ca8927da0542666c42101c228e437881e894731084070887f0dca571451c8ca58c0e5b84b798a1c9947349cac64a39800246c437285a70b56480459785e901da03d47c380311782337428b880105ba2e42204cb2314f22b04594942b14b907a642a8e592ac627640f4957f209d03862108001081202c407085bd17e9189e58f8acf1472295c7cd845d0c4e469a602ce5920fd234e4698ae897eb0aac5414bc98a8217e42b640e18842102400080e11742181c31980a30b5a120c5e48a89152a55fcb708a1b143a26f44f18c9f157227064e08b1497932f2457486f111a52f26abf96e1143626f472c86f10d6e41fa5d0c5ab11763e1c05185e900764cda5b6cd9f15c5275e57f8b1f159e28e418f8a56936f28548d3499f95be2ba4570883dab9e35b21a6cb09161649546b640e195061084204800101c22a24155899f152a275c41e83a1136e178c1a6483daafe20f454449d7aafe2a24198883c93832c5c52a872d1b11267e2d3849d001e267c0a889b78742285a4cfc33102a3267c53d8b1d15862cac52f8b2502a250aa4cfd57f107b29845468a7f151e50ac52242ab9cb2267c54640e181c2108420480010de244fc3e282ab0ffe20f422485a728de33fc2f1882b044e0da241ec7ff0d1e06340cb883d0c5e18cc01f8cff0bc620ac41395512209267e5448a8b150e2a3c7248a80931b2af48148ab6928b319453a493195122a343968a8e907b169c2d584b1013e20ac01e924c8557000489f8801107a18cca378827067217ec67f85e3011a05c45de82ab128a083c06e48d39cb22c745898b0716562b5c7248b24907b0b7400785a70b56111c253809f007e17e467f92d5104e17a4155835d2ea910264988a83107a1a0c34084090842000400780f5131a181c4cf86e511a651624cfc6810d06003c04e86e528b1234e0488a952dc2286c469899194c229fc54391d1144d26362d385ab28a623ce29a85e8907b200416f82dd11e620f2498c80f080d23ce2fc92d5101e408a474ca6114fe289c9968da2907b1b9441e48d1951a29fc54788e9148920f6000880105be0b7420488d128de181c21085f919fe4b542f1822706ce0f0454388f3107a2a52479ca1f134a2a3c6d08a8091a3003c2d385ab1176111c04f85e90bf217ec96a8eb702e2408c40892429177169c2d584470d673e1c2f444218002108416b8f05197a200477f8991001e532407a8a0318aa18cc01f9197046a193c919839d09da1dfc392442180021acc40c84210d161a340078a9511763bcc48848bb81ea3154303863311a200fc1b68cda884310843598819000222ec47988fba5f6003a45dc2df117523ce21086b310322d1447d4749952a181c3a448bba99203d462a88bb01ea315446f8ef3168a48aa468cdc92da90efe13183be917718cc01f82352a42193c44ec2630efd1d2640d9359140d1c2e28a84808d67000454986b30df21ffc5b880f5105631541b494c312211ace35986f999be3a4a359c6b3100102e622e854f24ae1d043a18b6d01711ace16e82df001e209c4988dde88432a0c2108001197a0b2437386b3197a0b7c16e867f0dca1704010800f236213cc22683b92222045407681190bd2169406a46b3a31e2982210c421000219fc65e82df05ba225c560800f16362cc459484f31aea181407685e918aa181ca5496d50dce1cac50e91dd14b9108644b867f0eba0e942104201840254ba1ccc42d07ae47da000c00115090606652881e82b352fc1b140939dee52fa000c0011006012c3298a8b15062a1c00081590dd6024a000c0011006012c0c08ef9072a0cac1cc885f07b24904212820b27fd0e660c080010656200c02582d7072a0c240308159019a0e6442a8b09162e2c6c39f8d2f1af90e660ac80010302033442a8e190656200c02582d7072a0c240308ef903360b8c1f78345073235f44c08987130a306c5d28a0d0d66319c40d87492976283440f881b1c564f12359cb13179235aa1ccc00103020334549418182b20004401804b0df2060442f83d9109a36bc42586350f920a0c3598a8310be0f64426860715160e645448a93151a488c6518e468733217c1ec884b0f02396471c842508560e640b78f8d0ba62a02359c3d910be0e6c2fc917d105906060ac86f91cb21c2ca998e1910aa060499986b31036283450389b11836084453d8b1305d21a6a385ca8715060004401804b1f1233fc12e86f9152a1c2c19a882d0782275c50d898524451c2e435839b084a10b41e0814b0c1637b44eb46f982b20004401804b270e33d40ac8001270e060454a96731515060638581598dbe00040ac832b1006012c16b839506123be40e18ea10302217c23883d922de032482141819506000468688030096056477c81c306560b5c1ca830903022a4c0308a870d67) (ReplayFast.packedGroup 6 0x2a4c22483c107ae028c2d78483133e2a2c5439555107a2c2c5398a5702462b3a224ca9306c60db45418ca516122c546b38acc821b21d4761800f0892200408683d707aa3c42086c00f10ea280c8fb80a3208a16bc2f484a7021a1c123b7c34d165e053405c81e9127e1dec1cc8681001e03d4a4b85e907aa142c11d93d50c9d0e6649f880105ae46c45c8414d800202e41a6814d073222ec3038a23001e51bc34584f3046a2794394872b0f022a4c6e38a94873316f42d385ab09421274511800f2cc253241ea928e829b0d3405c8001073205343b788bb11a7288c00748bb8c6618bc6d294c8829b0004a638a23029a1d64ae6800e87330d3445d80b9000221541cc86070c5e18cc5118914873322ec1a68a23073122ee000834d127e1b7c44b8cbd05be0534319862f01723694000834d127e1b7c44b8cbd05be0534319862f01724f5401f82350bc60d9a1a6c0e10172000443593871a1a20b476180b107ae0f541a685bd120e2e821a6c001017221ac76180e1105a0f5c68693870162028c1ea834d0906241c2d7434d8172038441683c1270e267c05c8d0901c220b41e08f890e5634349c388d32afe0d346028e53107a2b3a070c0010172038437888bb0dda28e400080b90dda18cc31786070de203845418a230dce245670c803f07aa08d4a64800f0d1613cc5b987290e561e0448a8b1d1b8e2c6a48acc6f1b8e2cac5898669122931be5888b2915aa19a492b48bb800202e437880e111761b9c37681e8940700ec01c80f3088a08ec28589fa9177000405c80e114461b9c376839980024c6c05c8b45299e11241dc414d8c0a03b463785e881c30cd44358f8907363b0c67f8d05056e0e6205cc0e10092181c05c80011406053445d86df0dd6008454a8a8119be17041988f1d143e269450c8c4b143626145498a832b02485c22e814b288a161a66fcf1d143e269450c8c4b14fe2a4c5438b7da2ba055c90b4a0381c202e4376961481c302e437580e0932f0b5c4008a23001e03d45018633276600fc02f830111f524fe34192fa91f72df41b448678b56169c04e849d178223ea3b7c68b09e651bc3d5919881c32a5405c876f127e219c07082d710022a4c66f8cf50c0e5b8450f89a5198e2ac44cb8ab899eb000405882d7100207bc224868f031a20547364449889611246664cdf97f2181cb708a1f134a29fc663ca870c8a055c5134bf98d064ab45e0493f8002038416b80b90ede1b7c5118eff198e18bc3198a9315062a045458a89001e00fc92993c9046a1cac327893f0e49219e45d80e101721dbc19886df10ce26ce5498a8315122a0422e8ca51a422c52433c2d714463bfc5fc40e1952a02e43b780e1152626cc54140e194fe2a0c05c876f10ce337c30396e11432312c0704cdf917602e43b780011526170401085a70b56480404f85e901da3adc0b880dd06221b7c67a4867917602e466f8a830dbe219c5438d2f14fe281468d4d2f95ce28fcbe18a791622297456a86978ff61a5a66fc0b910ce000436f8a2311762a4c66f862f0c662a1c69783111a362a0a697c5c11446205c01f87e9046a36dc5b9926f001e349604e85ac9a3733d455c8aaf14922adc5328123834e048a67aca891502291453080e108ba069c1c28d5b1419337e00085c10b4e16ac5979201013a027c9e4800f0bd21a2c076946c90cf219c37c4ccdab7e17a2663c2d71dfe3c144008a03001d32965448a811e5e494a468cee11c8e234455b49b3936629fa511c2dd205926ce5138a611366349a510ccc71ab9265e68d8ab691a3206c6938ee10e6a29ba45dc6ed01711086014895508c509362d385ab1176128466f41ef8b4e16ac90086b282a329fc070ca931a4e298205cca95017207bc54381510002038402486330c0e3c74b0a8a1f1442269444f8a8f049a29f473e8a890976381c54984831b422a042de85ad01464e5c61c8009100226646cd8811271107be54a8a8f0dca038405c81510092181c78e8a21113e07bc126cafd15725b6c52a9077146d07be0a880e1017201243038f1d143a278c5408a1f134a1e2c5438a7f0a9e19248d381571445054654a80010b8202e407080490c0e0544b0a8a8f1e3a286c4de89b115162a240f78a8d0e5a23420f7cf05151232843348ca482a300042e0815119ba0cc443f91b1132d0546070961501731bc4070824d0dce1084126800101c2012430380b90dce07a442a8e1910fe5b5450d8a1913622614625919115120544782832f102e168c0f78a339f962c6a0f7c45d0cd22fa40f7819b12fa003c16d92ff061502e643f81eb0b821b9c66e8e19017210865568b1d16562cc47de8b12849b2a1c070824d0092181c54a8a2714fe055c53e8ded1e3505465198a8f0842054455c4421999a2a5c2108aae999b29f47ca83c71c1d093607080490c0e00042e086e7049a2fd2651cafb16022b248658afe849b20640f58ca31e0a093458e8ae9160e2cac56b8b130cd236844d089b112c607bc6fe84830b5a25f45b0424d950e29fc5458a830dfe33345538b0d15a23c6c334845d1436287c4d889a517d21a647d48ecf0499333653e8f1b078e286c4d88a890cd2381c652c4830b5a027400781ef12f9328e54a8a87017302e454b8ab115722af45578ab70843299473e8e2e81732a0c5458a8f0f16108478d8a1b143a287c4b189e3134a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c4456a8a7914ba246451f476f95622ae45598aaf26762ada382caf715ce2c6c588933b15a91aee15f825104b60d8a355c03b02c61f3a330c6ed01150d362a1834c8b47098460a41919e3206421f6caf1156629ac5768bcd15ed0d365428a93150629fc5458a81151229848c5848d08ba4c7a0f4c6df0117000404580190ffa29840f4813c847b2a845518aad154e12ec55541e9800200643fe8a61065621dc02486230c3e181c68685a326021b9c54183ed2b4a55fcbe28a93047a0d341498937078207a441f434dab4a0d345798af10e5e3ac21a6d5a52afe15bc88d90df1436287466589e32dea0d3211eca832b4a55fc3e281e506da0e9c11e866105260a441e0883f143628646658c4b150a15bc1a68ec922351986ad2866115de2bcc578872f22711986ad2957f0ade446c86f8e8b14361cbc665834c87db19fc33083ed0d560a04a90842d02d24442355c67f084e10940b4828304fa444439143ed87da1f344f884248cc319fc5f083a709da1d7c9c8465b866a597a2d1c33702d61744a3092488b430cdc61441e790ee0cdc667408b800217bc05780010bde305404585f10bc2079c2b4c67f045e4444393441fa1962a02206c5d1227e1bda1a6cae1162a5e2c56741e99436332c542856f2d35022e000808b030717bc057408b869a000404585ef0dce00842f681e9078224e40c1832b260223e20c1ca93152a1034abf8183083d07a60008c150be217b404586e7004217bc1a6949703d224e4a7e840c883f53e440d8de7236e2b82206ca93081a2a54abf8a8f1502581c2a58066881b2a4c54a8a8515162a3c5408a8d2c0e29845138a45091a3bec70f8a09002620f44dd89c30c2a312c47f881d20c224b21a6c0010bde0d3405743a990d22bba1ccca37147612ec51a434d8002022c44b867f0be23054888822f274a54bc0fdc5e513f507a60e1934083cf2a4c5458a8f151a079c6f3408b800217bc04580ae83232c7457c8ad726762c4a05cc83b1571022e00085ed0172022c0f483eb007a37942f7819083d3000405c85ef292e064649f800f0d02200416482d70dce06420f3ca0d137a2a1477d8a80833315bc6244191952a55fc54994d915162a3c546810d0d761684397848d23722aba086ca8b151e2a340868de6817300042f7867f0be23054888952f274a24fc2798e34811700042f7808b015f2a54bdc8a8a811700042f7803b017202bc0c8819907822a5453f957f011506660799497014a196c0a44191800200ec01c87cd112e038423c947703ce5d8c33f82dd046e1c8c355819882c70384079949717b5038601c803b193102be00085ef017200ec0578a952afe03841e08a7f011720dc50d8a19137a312cb1285ed0be23054693881f1bca022ca84836d05ae070c18640e18bde03cca4b8bc1014a0524400866105ae462205cc03b000217440b180af0dce008405c895102860cc406a8119011a17b46f240b98002174401d81630ad217bca4b8bc10ba21b9c01088010be20b5c046881101b902be01d80390f9a03cc33f85f1182a444411793a51911000600080af0c62012489680b90b7a10342d584830942127494d885310b6034c01f83df097e3a74a4b8781001e0b7449f93952a660db437880cd01c22ae458b8a5516362c540a6cd89275a277a070cc9f1376312c4128a92819b54cc5f78b0c817300040578631009244b405c885b0ab502e605c8001015e18c402480cd01c230945fa40e1800202bc3188049019a034c05c803f07be12fc74e95331cb227643c08289180a4814302850b199a120c93786b7100226ec4de82d7189627846798d0b275a31bc57340d380762eac1f08cb129b90336318885316ca1be44268525261e2f5c29c8ccc817300040578631009207ec49f8b2f0172038406680d281c300040578631009207ec59780b90ef608ec1cc8bc117f23bcc32740cd997a46fc1ae8c54817307ec31883df097e525c3bd8bc1073102be07080490c0e053405786eb03221c1405c80af01c20334378961483231b94057c14d017202bc68489b30dbe02be0a6800101c2012405c819103d221ac7c480cd0bf63b0c795965119fe17fc12e842d066a02ba0c8c0e1029a012430380b91a1a22920a6c0e10092181c05c9387029a1bac3728a952daa286462597b91465053605c800101c20124319862f029a064443a86ed1d860d341958f051c6e168c01f83a90ffe0b6c00784f312fa279428a8b9487533bfc4cc87ab056a003c03f8edd1e564204143842a869b2f94653419181724e1c0a680e10092181c70c8a93032228cc40d97b903272cac39f8b128323281c5088c1b134a5b54321841f1655053636f80b901c2012430386e7029a0cac8d8934522221aac1d495b8829b562c0c8869f2dce5b548998a9881c3064c30380e1029a0d3437586e50e0b54cc5498a950893533440d4193800203842de814d017209342d385ab066e1bac04f84a1093a514c01f87c5001e0f5411882dd06c6205c400841b03262efa0cbd50715bd038600080b9069a05340708607114a21d47618633032e2a4ca3782b5089247dc3a785171cb911261ea8781051211241b693cf06cd1126aaa8dc91069065e1a6814d01c2181c36f88a4824717042d3410d9ba235b2070c0b90ede21d41a68001165e053407083ef1d861b7c058810d05ba20040c681971df2) (ReplayFast.packedGroup 6 0x17e41d28cff0bf61d8c117820085f71a147ab85f91bc90afe36d800084d32adc55d866b1319096e54781e7926205b65418a8715022a34544866b24ad04366fe8ace819f1d8c6ef40198d9a000600c80010c42012409383e110ba21245eb912d0bde04342e688170dca1bac5dd85590f7a19943ba85f1008a05b406784d8821b000400c86210092194c00080190c4201242f7810d10ba21243c08127225a36d420681e717761ef472c95330ede1c142f685f1182a1d945f99341033606f40f489b10d362a220f4c9e1141a36246f38a5683cf1884424878117761ef429c95330eea1dbc3828c150ed60e145aa8a0d1426247444f8315150617a41e0835f06ae0ff41498265033650bc17d410d800200643108049024e21744248bbb0a72030e2f480f506ba103a00cc00100321874024810d0c3a16e42d5934b10e61bac40b92010dbe1bb460a85e90d7e07bc06186650aba1fac3f9926f29422002086c0010032187402485ef015e18749a585b9127e0434433849d2ec60932086c61d0bde4d2c24192010be230542b48a93021a2a520acc399147d006600c86eb02b106663388708832343e447d418396362c445948ac114f209a452e41598002060c3728018827b0b7c656408b89e217c42b48c1480330004045815900321ff453086df02790566000808b02b2064416b8ef9072a0cac184819903ce042c1b486ed297d079e0f386ed0041066676d8ef88323056404580010bfa06441eb83d50dbe1bb40108a9303d200fc54181990f52369c15f4199952a096c2b18a8c8323022c00085fd02b2064401c8ce10dbe1bb43bd8a8303321e043d5825b9cb22a045448c3129d226b45f68cbf15090666045815903221b7c00086ed007a00e467085fd15061dec25a82b510e6096c0cc872b152a12cc212831103ca158c2868521039e085c1484563a9ae1e5461844b38e560db4259450d950214345448c31144253a2259ca950966208a286cb1515e24cec5854199856a54742b1865f0e9d064604580010bfa056443981990f021b7c3768021152607a4be286ab007e1ea43f087e70bda4f5479b842502d20c4401881e50a1a085c54181910a43396425989c91e5e1c22286d79f221112ce2e88a8083cb478c5854199811600042fe815910e61b7c376802103ca07a4be29497014a3a5401f82bf0e561fb43be84b30bda4f541b1842505920b74188800f184216342418a83152a3964540850d15da2c24a8781988a1b30c48f187951ca50afe2ae95f7182907a68da86230b4107962f685210ffe5f144958163007d05660008159057e0b5c0f28289051e0d8c2f6923283cb000404581e90cc20afc0ac82670bfa07941e082870a1a168c2b187eb2466441c120955103362a4c54a8e5915122a045418be9135a26d45d28c1b186a283c41c8a852b0e31ac2b7861525264a445bd45a3811600042fe8159057e07a4330887303ca0a1c28690250efa0a1c16b85ff0c9e168c20c450d8bae14c42f6868b2466501a0f2c001069a48cc2b181e4869b0b5c634836301da03d4a5f8418857f056404580010bfa07a415f87810f56513215fc1590cc2022c00085fd03d221cc28686070d760f04145828715262a5441c8a1b143226c462582bf069a409215fc03d096a1cac40e836d2a96193c15f8a8129d22a0a15fc5ed09020afa35dc50d0c0e056401e84b50cc2022c00085fd03d2096c5498a9515022a0cb7085d11435096e11a85ed0d762e5464480f504b51aee3ac8edd090203b4a2f825a8a1b0564330808b000217f40f488730d762a4c1a68a95078240943958da715022a0c2e8850d14fd1aee0ac803d096a198404580010bfa07a4a4b81e52a9e096c5498a9515022a0c2e88a0d11a117464d889bd29d2539a0f2c873182a089c15787f5052217fc0f2450d943628345aa9511106d0afe01c803d12fa1d6c00781cd0d1a46b20f2ceb303c9096e742897d001d056633081e9011600042fe97c504b60b5c15f850d07d6525c2f685f1246605649a0450d8fc2011401d84b50f9e14c42f6897d2466003ca918c14857f000404581e90cc2096cbe282bf0ac6157401f923305ae03cc1b485f1182a52fc1178de508310afe16b85fd10e60afc28683eb292e1aec3fa85ed0be2305413093408a1b0b5c439803b0a1a04e433285ed0be230542e888151bca4d040db97ca8a1b03cc16b83bfa20a305215fc5310bda369c91987f52b9a438415f425b8002022c2fe97c510e60efc12d87e507d600ec09c87cf0cca03842f885d1011e288c1f6d28f001d096e1df8001011617f40f486612f8a21cc54983eb01e604e4286866507da30542e8825d04b6094453f8369140a1ffc3918a8115062a248f193b5186114360f4808b000217f41a643ed800221cc33287f50ba21cac5408a831512494c61843bf8002022c2fe81e90cc25f141df86ab152600fc3d48a8115062a2422e94e9136a30d4a9243bf8002022c2fe81e90cc22a4c54a83ed077e0afc12e825b04a232cc1b38a8115061434544845d0e6a53ac5068ee0877f00044c5800110e61fd43958da715022a0c3be83bf09660d9c286c5e5007e16342418a8b151a1e547298a8889673b5c286800d007e12cc2c643ed83d2022c00097c5152a2a0454180010bfa058c0798c15220a17a416484db1cb22a2c546879503320fb23bdcaf715ce)) (q (ReplayFast.packedGroup 6 0x103a32fc6a10cbd18f631e8f070e0b078cbaf45cd801612a401f85cd283618f235fc0010db61b3494c81c90eea0784047861f007e5e6c60a465f9a9204f22e6c3d51a9211342f384e913f5078600086d303c10eee54294fd0b3107860009761000217340f0808f0c0e4a6432f80390c4618cc0a382010f96559436d86cd0db2120c2fc83a50282085c35f8ae907762c9235fcf171512286c50c8963199622dc35586bb0f0a2f4a35dc10d15c11aae57994f90b31197e000808f2ece003c01f85ef0c7a47142ebc5e3177a33fa28ac51518c51736000976100024a640f0808f0d9a175c2e68191007e03cc32f800f09e62d1439080450d8625f22ebc0010d9a078404785cd2eca06468f087bb046a1ca42f384f3113a06422e6c08f00021b6436686db2532181c5308a930bae5564aa5953316aa2ac456185cd1e2d1a8628684b28cc32a4c2eb881c8cbf05140a389828caf2e242fec88f06d5175e5068a071362306c78b8ae916562c942c6cb1321962b5a0f0c08f000200f4baf86db25ad023e00086d3011d033e0e6800e811f033c00081e10d0a19f434486870ffe175c36d85fd000200ec2c6800f01ea138c2f88ef90db2008449c808f27bd175e00081e10d0a175c2fec1cd1ead175e06785ef000207843448687007600f400783eb292d078600086d303c110262048b108ba3323457945cdaa662864bdd8c4b08ba2d54557440f881e2b8a2c6c4ad2695078600081e1019e16342f786cd0eea011425491fe8b730f2c01b458d8f7252520f0c0010da607822b0c03f099303cc66d4399982a0d86117875b0e450d6616e800d001200e41eb87cb073107862c681e0869b49941a641e1819e17bc0f080010d9a1dd436d9299039a07241b08359182a5e6c1cb803f01e613221b0d41b26950d6606785ef0002078436d86cd253207243ba95330db20d644008a9309920d8460a826505262a3c40d8a071836283c4f18a0d13621f642d196ff0b72250422e85cd15ad13260e6800f0db61b3494c81c90bde1dd42f48447182a1324113955106cd0d6606785ef00024a640f086cd2a661b6436d836d10020d642f484db1526207c5068a0f140e26c44f189cb1836174454787d90ac254f22e8c5a32dfe16e44a0845d15ae2b442e6c785159d16e654785b915d23ecc7208ad68b7320cc78b45a39fe62c4a2d0c6a11511123e39f8a8883c3163400086cd019e17bc2f68c1503c2123ca91803f0bfe4782247d6d1001e13cc4f541e181c25da2067c0010da6033a06ac48f1109033e00080cf007a078434386890d0a003c07a85e90a160354297cb2f0c0a08ec08d864e81ab033c0f080010d121a1c00780f50bd2142c342803d007603541d2864f1dae3aec1f5443f89e214ba18ad5332ac65ebc21f881b140e0d5460d8315106e20e422e8cb5081914be3dc8bd483c34bec0f043ed85ba17e467f83a504560da20f0c0d5019e5d9c400852f001d033e00080cf0d0a16840e6c0f5271e3792067c0d51dea033c00086cd0db60fb416e80012532168c0f08b2f0399168e94c88de87db0354772800101aa0fb428685e90a1613d422384b309910fb600086cd019e03541f680f506be003c5a28b7287db000436680cf01aa17a428584f3168a1814a90811907d90bee47d928e819f000417d80d500025d84067450d851e1f2a067d76710020d742f485fb019e003c22384c9051e12ce14586c8819f033c00740d580021b4c06a4163971a2bb2052c0a51751035600080d50ac6525c2868163007612b42d385af0b82028a0b1c0012ec2058a086caff163e04345854163800203542b1850d292e16843668163263612ca0b1c1630001143600080d50ac6525c2d0850d0d9a4bec2d145218a42558a2d1c5a10002003c98d84a989522d3a2d0cf570001163616e8bb7000114362c6800101aa158c366953325321b6c36c95632f5e10fc286881a8b1b000406a85630b1a058e5a281628b1b158c0b1911101da481438b85e88ac71b6c4164521af5e10fca99836d072a207c286ca0706aa306c18a845d15b22b6c57192eb15c10c565638ac915a24bac56740d58002006406a8315292e2d1498d8f570a423ba428645218002035418a94971eae006498d8b4502c6143697d84b3965e003ca0d844d0a1618149028d4904750c5600080d5003217e41d28315095a169c2d785bd1c2a3d5c28643158bf212cc3428314896733fc2fc82011002379416e8b890a42506ca0a84b28a43200416e941b2b7d035600080d50ffe1a1c344800f01ea525c8828cfe81ab000436c80d50032000428694970a4212a4007855d97122eda290c0190a1a00f401d91ff18424c6c226450d800200f401d85f90902200416e82df17122d7c2548c2117910d3680b8ace81ab000436c801901aa2d141a695332ac65ebc40d843f140e306c78b94bb0cae36ac541434d8002058e0b1974281ab000417d80d4862b37947ab40d580021b64100800119fe20045c482dd059217ec2fc8de500320afc1d2834d011a008424084b30d8a1b0c22384450bd200e4113946902e20a4412e882f101e03544988314896733fc100844d0bca2ef4264440f8f0a2b82206d011160d0eee589866b141505b60b68a8e87331b24ade818f2ed50c5618a81e507322b8c3c28ae883cb2aec50281e487330eec3c28ff0862b2db40b68ff08403) (ReplayFast.packedGroup 6 0x54cc3ba8183008a17cc2f1856b09b2120c78f800d05c20d9c1b680cd104a283448e89bd05ea327c53844e3896a1bdc8d885e11efa003c16e818b14c21abc2718a930e56456218ad26d17821dd437b8045277e1364017856a851b17d42c8851b0d7d007e144828f0f0217342fa83151002007c2e386e5102e1dd4022942105fa164200fc31500721e04147828d05060a242e6884d0c6212d400f88010bea213431881270a5e18f416b82dd001e1b9c3ba80452842113440a85e7042a4eec1b3463d8bea007c373865a8a5f1c1416b82dd0c7a14bc0074705952629f42028a8f151a1cbc238867120a6295218ac781051e0a242e685f5109a18c409383150de200e43c0828f051a0a0c14485cd0bea049c42686310ffe0c546ff86a19782007c32dd5330cb60cbc10a81bd277d196e53e8a93024e320c15c4315a4da00745e087750cb6171c022831509b1196e3ff86671bfe10122e6c84d0c62181c093813d0bea1734615865b0de219867a48a928cb717d419d88171526171c37b8a7d080a2a34338947a8b9b366c37385cc8caf26e453845cd9b361b9433381270bea213431884048a3746c42c8440594fa2a4c5478a8d0e5e11c41ba8a05080911c655c8ab512c22aca202ca8d0e5e11c451b8a5515fa2ae41508157080911c65468a8708d627847388a80824f217c09384710a2b18d464a447190be049c90d816f89ce00fa093c1270c6a44b4024412788e2049c2fa85eb0a2a139c969885f007e0f6c711884d10964f446cd86070c620a0c09e86e514fa2a4c350806123f202040b79651085610a4188836d28f606044dc447189ce217c2388635225a195a238c51b024e17d42f5851509ce4b4c42f803f07b6196c425828308e2003c34186f70b8e4ac43504471824e217c96984e70a2a00fc1ed884d0c6249b42f5865b08e2173228dcb71024f139c42f88010a36002416e8127007e18d432bc8490a724ca2093c85f09ce146c32b88010bea0b64004851525a60f6c093884b05061a848fc80888caf388c01f86352625146e40084e710be195c02e86610e0a18d442485f30a351c1642f84e70cae200402e86610bea015c005851525a600fc66d83db0c42212c14186a18d4246c435fc77500891a862c891f71be11986711803f0cbf18d4629465789ce195c31a800f09de44b4994465789ce4b4c32b8335238e00fc32dc33510be0f6c32d82b1109a10ac0898f2a8caf1454273885f007e0f6c007884d0c6211c425a85cc8c7b2a4c5478a892a6618f45288a5514ae292c6e68a4e8c7b18f44dc97c11b5118f65668b1515fa29c4311c54f1bee435c3eb45cd8dee14be2f08f7c88e34b4c23385c708e2508228ac4e710be25b464344e790be18dc90f44e3952e2a9c5238aa5155650b453143598002145402241238956048c70e4191953653d454c8aa1154a1174a3241638f761ca2054c001011e02a431b83e10a4a44b4756812710a65d84099c0f307c200e42fe82d71de62cbc3a440a9811e02a442d977f211902a6054808f0002217c1ec912d27ae2e62054c08f000206441ac86070c6218d436d86cd0db2158c05482df01ea00fc27188fb07be12fc9eb836d10a6204477995330616018403d81330a5e54cc0b185a309ce275c55d45a39582297456a90d91609158e006803f095e1f0c79440a9811e0d6431880a900021b6436d80210d9a18d43038191007e0f7c25f800f27ae1a1c429880f10224a64a828a8f0ef607941a6852f95b62ac45268ac515ba0c7c517434daa6614bcaa59609069914be7648a0d13622a241a6d0cb069a292c0d38a668a43435c72244e79aa228345098985113e29fc6be8f9f15d50d66000976100021b340c883591eae06441ac8001011e0d5401f808f00021f0400784a916ca4c6a1acc001011e0d5400480f5007e17a43e084f109ce2d94297435587be4df218ac5110ad5064604781270002188442e8c951775023e000808f03221a1c3448685062a03cc0a381e0862b000436985cd06b200040c8867d0d0a1a243ff8667011e181c36d86d9062a18bc7ab80f5007e138c1ea88fb1df2158c1b695332ac65ebc40f8a0706aa306c41a86a10b46103c58f92c3159d0c5600086d90db617341ac81910cfa1a1434486870ffe023c783800f01ea138c2fe8ef907820c547c4839b1dae193a1acc001032217347ab80f50d0a1a243ff835911f60db400086d9032219f4342808f0c0e14841d083a30c3f33fc77945cd811e187c00086d903221ffc7ab80f5007e23ec0478001032219f4342860706da17bc290d5330cc10d661f585fc83c300e432b419180021b4c0478191028e03cc1ac915b000207842b186230d9a1b6440082df001e13cc29086c3165e1dfc390452189e610fc22644818e7e44a221fc51309010d6604781910c660784000843f007600348978358887f00040f0808f0322051c2b1813b0c66188c01c86db0d9a1b6429081411e6e094411d419183c217349c3808f00021b340c8863d087e00fa31ec001011e07842e693870d9a064401f93870d9a064436d87048b9b078404780010b9a158c1ea85e3007e5f1c1f6853b2ac91736000976100024a643668775008a54cc36c86db03c2023c30386bf2ac65ebc2e68b89001e03d431e862f007e197c47d848306da207c5068a0706aa258c60d86bb0d4320d46c185a3058e))) (q (q (ReplayFast.packedGroup 6 0x740a686db0c0e02948e385f5019b54cc5478357018203345088ab524a22aba066c0c1150e283c50889e3134a03341508d6115010d5e2d18b108463055479a41c985c2003c3438800814b0074366814d014a072400e8b9b07be203c9eb41c9902e21146ff82df05ae5082052c01d014a029e3d68bc6814b05341188409003a471c1ab801d2ec2049c9df848110a6029c052414da38e007409385cb029a1b6c4f986370042445c92440a590a61dd401581c9014a4ee4b2040a586aa21443e080a5007d120600e835508e3145432044098db60072053c00b05be03d47c080a70b16017a052c0f3014908c60a691c7003a1b4c36d823106af4a64126c9a71ead08c62fa8127003a1ac4a1082df292e20041e08a8f04622b045828a5d16462c4451f8a7920ee52046fb42318cce086c7dd8a65230e29220a6d1c7003a1ac409385cb062a1b4c36d85f52a6600840c0895110a21e042048a8f029a3eec0f4cabb14ca29243359186829b07a44d8814d13be312c5aa961e830311c4924414d9a161f5c3ec84d72a7a37dc07d8a50819b3ee452840578b2226ac03e8946803f45645aa8aa12fae291a00ec01d10a62a4c00f801d10b6214c09380570b2618c42d993eb01a6120c1ab814d049a4de4433849d062a1bc4a18803f2a66003c06683df04620b7474e83630f020db44128a0d141e26f44f18c9f138242e20a6c01f00ae18c400e885310b6034c1ab93eb0b66217409381ef24020c54a18814d127e1b9c5e0800f100211bc93d82c9233e3a74030878103022af455a8aaf27462aea0c0ca61070a4cb40c04357897e288c240414daa66053455c8abd156a2abc55d854f0f06019a0a6ca8f15162a1c5408a61151a153c1c2835680af053437280568903114c01f414d824e29fc02b801f003a216c429830502990336aa580cc829b54cc3788a8f15162a245228a8d0f060532229c6350f7a13c492285e90d162dfa02bc01d10a6007c42e885b00ae0c165118453097e0c1401f868b0f7a4912238c11502e1114e01d8ce480af015c5454305897e0c14007803f01ea197a1abc7831d11015e5438a8100ae2a1210dca87150229845448a450a9e1cfc87d92ec803f012400e885b10a6217409386311082007c5498a7f062a2a1c10d86f114c21b945478a7d15162a247b98a44862b021419894490b9601145a0421b95162a3c5408a8500ae0c545408607030712045444057951e581c6e68a8c803f007442e885b024e214c3038841003e0c5453f8a930b4229f45438a2702ae401c93e401f824e007442e885310b618c400f86e70dca060a00fd5331ede1bc4549845314fa320c93e401d803a007c37c83f906ae007a00ec049003e18d431b821b003a11ac00f884700ae0c5633f89aa80af0074378801f108e049c31b83e3096a3c841438471062a015c2f189ab0b161ffc345960a80af17d440b85e106221c9439580570b220184549828d851a2a5c8ac8a64851b0a34b288a0d123a498453044718d1a26aa18ac01d003e0cbc40b80490c6a18dc18a821a803b007c00e86f907f20d5e1ab913110910d5e3de8bba803b007415cc6210091007600f9697024e007402482b90bea2984549801f0782211c1ab86e5151e2a2439f898886af1bdc8d89174803b12d400f969708e20d5c9128f65003912d6318871d109111c600f82b9024e52241ab85c7009218dc42383e3050e4efc2f985e1135615ac39287ff24da13642ff826119750d5e0939489003e3c1425a83570cfe25fcb0d435785721bda18ac1270c6e211c1f18287277e17844d5858b0e4a1ffc180c26129350ae6329801f19a2188437587a7109625b40938301050e0a045999080851b0ae45aa8a6280af415c3538728803f049c00f803b007a18d44b6884d109217d45eb87810a6614e498385e9277e17ac02b80c306ba0d5c1af953310020c54202828d08d7172c89f428d9e9a0a342e3845308d62c144d48af688d7195c6418b54880b0cbcab643158bea1dd41628265033606340e4868f27da007418a85c71df90c5618a840516350c56a998a931cb20c545424453957a11c455d44059cb22c5c44c8b08862b2a0465f831513762bec9d68afe862b2d6c58f8dcd151d015e00f8635024e25b4410401f803e015c3e493b71091015e2ad801f0c82015a181c3e3108e04fc2f48a3d19b5015e36f8127003e0c043c085f50dd63964549805701810c065e3884b0c6e0f8a00fc1270bd6007c3758e690f6a479449286df178e181c2fa8a9304ce17cc2b390250e5639640608a0d142226c466589bd134a2a14544805715162a0434c8453091a2a1c5468c9d1a621e5c96085770b3e191444681211171015e506846b1515007e01c8127003e212442591e507be323c2fa80570b96205c66e828d06225944530806115260604b0696a880af0a041ef812700ae200418085c7102e0a3437882fd06750c0609385f50c7a060e0c1870480af0f7c14080570bea049c5e08775062a171c40b828d0de20cec18083032aa24efa18acbc12a66199c09386070d422a242028a8f17862a343c18471146e295418f8acc80af17d40938315100230ac02b828d0b8e198218ac6671b361b94373840503072a3c54680cb8f062a2a00fc1270f020a3c144884d0c62007c2fa85cb051a01f440b80cb00c20c4466e913f062a200416484e30dca) (ReplayFast.packedGroup 6 0x220c1ee840b0822105401f84ad0b5e169c2da858b1872493c1848801047e199c2594541803a17d400f86312a663944060c7810589007e2f580c10f6e1a1400f85411d5a21241f485a109a212bc8fa828b0dae1fa439193bf045a078a2d0c7b710923ab4342801d277e17d489185611832220a2a0c18b0181058e3db868502c613cc25791f5191e0a1487187e90e45058e34281631e020a1c87144b384ca066c2598b27161e226459644b384720b86677959c82ab2c845878a5b157e50ac53b40c18182007c00e81550cfa1b2c36888010ace17dc2fa85eb0ada1f0417042c58966201416242e1a77e20042a0872b0d5e1d440dc84b700ba0b822a0c7810bd617d416287810bd617d42a0456d803a1584428856b25b200fc71088f32869159e354804482ab030400f801d02aa17d42b3456b807604fc66d85e9001a1a1c223917e8acf1eb4424886305fb537c5484155803a17d42f5953302aa1e0417e8541900a12ce4fb89fd1896278c40d8b29160a358c56a4155803a03042fa85eb0ac2007c25995330be615b49df82410dfa07ac424885111060f741f7803f0a32150426d8155100a2b4c57a8b2116062c9c59682fd0c1a1e2440d88b5141e242c4f182a31ac10556a9989f713fa055462589e310362ca45828af715aa2c8c306854f0f12399a2a0c5f7007e17a42a08e21233515863e1937d0a3721241ed888282ab27dc4fe88b713c6342c383866b161a2b2c6b18afa8183146c365851b0bea007431086370c6a181c00f803f277e0904133855b0ac220145698af516422c0c5878b2d157e19ac0608a0d142226c44d28c970c8a190c86981551f2115864fb89ff189626948c880c1160a2bdc56086450c86434c0aa85491f21156e431921a8a37007430386210bea007c259867d0da218d431b85631002146c00782db0a5f14bc5698b03164e2cb45548eab14ed14be79f89f713fe312c4d2959d1e71146e259846f0a362b4c5908b03164e2cb46d0872f213d146e2599153095112cea9984b315a62c0c5939129165912ce40289f71896206c254cb29160a27e456a407d8e5a4bba033c84b2f6a220a00fc07d003a007c3d686cb0dae019c1aa91bb1c1a21241f083d90fd201149df85f3055e12a434484b30bca003c28d852589f203ea28dc081014913e627c880489671b043f7913a8953007c3d6806723760f841aa86d7007e12a429a95f08953007c033947d23750abe34384a9007d019e00f86350c6e158c9df85e100ce2e6c148c3df2572003a033c7ad0d0e44c45cd8c4f044e0abc3f48291008a1b14226401f803a007c1aa80670cfa24fc368880105be4efc2f985f50bd639443e0800f0677200416b893f003a11bc01f852507c203cc441864d13f6095c357406780ce17ac00e86fd003e0d5419d85f51ca21f042b044099e46200219dc01f06aa0074005800d0d0e12a4222803f09d214941f080f30bfa4efc2fa82d711064f5415b833a876f4efc2f985f50bc6089c4fd888281f72c845878b2d14b607a43358e4701f6283219dc33b0bba508219dc1611c2d0bf6a9982c595a62c0c5938f5d165907a65908b0f0e6a2cb20cad57305ed007e00f83d9277e17cc2f189fb044e2e6a00fc01d0bea007a0a6cb2115fe27e45674127961e2b2c4fc8afa81f726c463a869b1e7e069c53b401f8c6a18dc31088830299007600f86d9003903368318992803f0074093801f1b6a18c45ee93eb095a12ac94d885310b603340678b9724321b6c3668a9301f62a3a067d24b09ea336c0169322819b007431893eb095612b4bb080cd019d007e00e8127003e03340ca81c98f6e1a14756848107d212bc8fa924f051655920cac01f003a062e3db86851355033600e807d972e288c25f82df08a6003c5cd8c98803f0074366801d0da6007c033c0450bea1dd200fc01d0da6019c00f801d024e07a42fa85910eea4efc0668315067201f41db81c9176e06540c58265058a00f401c8562819b07a42c88067003e007409380cd09020bf4a108f4d0016336a17ec2fd0102086e4008bb7277103362fa80670bd6007409386070db603320f4c815003d019e00e806710b625b43d6892880cf17ac00f81270bea019c18a83391526086c55e81e9156d086e10d8a8e80cf17ac20484b3277e09042c881270bea54cc00f8311003a0cec19794211e9a0b7ca4b85e910020f0426d8a93151e29fc5408a8d15122a1c2a780670f12199c1a28e47275a348c44c8a0f127a116c4e5870f042e05e4110864f12120db445884e382aa0ffa19dc33b253202047ab44b3803a0d5400f881308e1102600e840922625142204c811003d0d5e1ce88fb173505369fc8bb8814b0b5c1ad839d04a60da200fc01d0d9a007c00e86d30b12029207dc21b14fd029640b88530d7d007e00e86cd003a1b6c00e86d306ae05340528127081217d42c89533151e018453f8a93024e030450789e3003a049c24091c7140a2a1c00f8a61134e12cc07d84b58072214409f8cdb0bd2003434384472ac912ce2b1803f2652003c3e1937d0d0e111c2594409814a007436983570812049c8e385f52a662a3c53f880f109a212409f87810bd2136c25a8a5d16462c446c48e8f247912d60608a0f13c6272c6c48d0b179e294a07dc7810fae362407d4409824e007420484818f821962204c03f0f86203c4244357824e)) (q (ReplayFast.packedGroup 6 0x30603684cf018238b427f82d7277e0e741ab8577037200fa2e6c1bb2441030606085f51f6915de1ef89d48adb1f0401f44cf803a2a446179607099e007c61786e916923cfa0dcc03d003e11d45e0849b037208ac16e94a289ff1b3c00f44cf852203021abc3e101e64412148c5f50cb908e63838bcb2ab101b6060801f00da11d430393bf0be617d411c89e903860d5c2678bc12b9620144fb8c4b2e4645741488b04899f070c87886ae86af178c9df82d706ad08e611c85f5100a0e7e4fb8c4b2b3a2a4a148cd97158108e62f185f3277e007c036847504720f644fd8dff04a6095c3ff86ae84734efc00f806d08ea18dc31a8239007e0f7c113813d2842178400f83df052213347be423980da18dc31a803f003e11d42e485910bc218dc318801d07be0a447be86e9099e36b40c0406d818218dc31a803f0bea01b422784ff19d901b603682390f86099c00f85f52a661e0431886070af627a440289f713fa27fc62589e3137e26941cf881b09fe15b45948b0515ee2c4451f894b0c8a124c7d5406d84721f0c144801f0bea211c3c08631097215ec2bb846700da0a462f193bf2f9a0a422bbce590bea54cc25c857b00da17842f185f3277e04f46ff89fb2f9a0d9c3ff8b35001e0db4403844d13ee27f42418c4b137e209435b8b1a876f148c88e42398c6e18d401f85cd0bea178c2f98631003e0edc11c82db0102017c79089e916ea113c1888c3b09ff54cc27f42398bea1734a9993bf003e08e422784670b1e003c16c81b706160c4440389f709ff31ec625881b2a1908e62fa82670b9a54cc9df82410bc2181c00f89e90aee20144fb89fd13fe31ec62589e3137e269440d839f164608e45948b05147e54343c1898f0c8a13fc6cb87d902a607b475f45779eae15dca1d45cd8c6e18d401f85f50c62007c1db9533097215ec03686dd0a9101b6a99880513ee312c40d8aab14f20b2c03645779eae14922b6c9f713fa312c4df881b1d79152679e880913ee312c40d9150876f00741ef83b7109514e60cd8d7b151113fe27f864288c32c8c3358b1080db396440289f7124e2c8c5948b0515ee01b42bb854d08c1149624f844c88c32014a9d89f71896249c21a8461129a567411c8b11284629e2036cb2916362c443c1807c803f17ac00f801d02ea01b2274c1c31fb112a611f85f51a25114e74e884907ba220a170ca8f058b4a04544423f8f7a13c45ea845280db0b1400f804905c201b42fa823f0f7a344a11fc2c5047d0b86162806d0f7e0b841ed8850873f206c58d42e1803a01b43df82c50bea4c2216fc8b5215d0b1600f801d05be0b140ba8b26858b007416f8ad30c422c0c0368b9b058a0e7c5968607277e1784170912885bf007400f817505bd0e7e42c8f6885bf18dc31a82df007d0b86395968a85bf181c310806d0bea12a43df880513ee312c9df85e1103608a43958724858b0b7c00e8a910c42181c2fa82c5150212a440289f718963fdc4fc9720858b18dc31a8ba300db17ac03680c1803a2a42036c0c1003e01b402440d3aa6620144fb89fd1896278c40d8b1b160a2b545918b290a9e4b9a036c06d058a17d49df80c1003e14941ec84e92e92475c069864680db0b149df82410bea030400f806d0a724aec2da8549073e0b822a4cb1b160a2b545918a79155628fc69a831d13ee27f44ff891b13c626fc4d28d450a920e7c59445498a9e1e0c4fc9059213a36e44c7864b16f209ac2458125169514e6036801d0bea0b142f993bf0bee030400f83d9072e13a474e949701a61e0429c83fb127e003c340846f16be00fc37d8805037e27dc9b8955e8a732c1456a8b231652153c402807d13fa27fc58889e3134a24fc84e87d70c96003c149872b02961a042379289084501b62fa82c50b264efc12080c1003e20c429292bb0b6a431c5828ad5158229e45558a3f06de0b2c18b8d3502ae365c22a89ff140201b44d2889f0c963f9428f854924fe186a292c01d0bea0b14060801f02ea00744418e5101a621349878bd72c8a14e42d785b50d6513a61ec84b790c62132162c01d003e05d400e82c4888b2b3457e89f9162d030606082df803a007c0ba42c5803e5a9a060c01f003a18c4b53401f85be1b2c00f80c125ca0b7c431868509a221843188d851d5a0b141f483c10f6e00742fb93bf1dba3fa4a90800f007e30ac09c86d7067a3c9caf38415161e2cb452d8aa92a0229da20ac80513ee2804625889f22ba5cb45828aab1582416c53c42df8182007c31885eb0b410b163db86850c620d549228e0481830304365801f018210543e087c305be18c42fa801d0bd64efc3c0867d0ace1b0c8bc85e5096e070c357872b05890cee74787d685bf19f440085eb0c6224fc16f800f088a13a49df86d10bea0cea20ac0c10cfa200400f85eb0c6210542fb85f50da215b220ac5eb0829030600f863101821eb474e852500721b5c2b54525803e149406087ad23ca218c2e68631090117362f985cd0d0e1b0427a91788b9b3a7464785f70c621b24255943719b51496060801f0f5a4794431801d0bea18c41aa8bab007e12b42d785a70b6a3e1c9cb93bf0be6029436b85248b8f2c4453c914d14b9168e0788cda818317ac0604541952612ce68f8a8c882b18c411fc01d0bea3942060c01d0bea54cc2a080c10bea007400f86310ac21dd49df8e9d23ca) (q (ReplayFast.packedGroup 6 0x36243ec92c112aa0a7c47841a5900a27fc4d289f5199227f44df89e313ee31ec182959722061114bc6851b17e23b3c6a994af0e5a1e0c4c78d890fb24b0414f8b6681af2a445468a8f0c622a1453f80d501ae09c440289f51992181c3e18bf1090618dc31a80970cfa1b242b38c8f27ae300c4414097900a27d46648fe717e215bc4fb89ff134a27f44f18c7b150e3b3c04b81a515021b74544880513ee31ec33592731a9a354c493845705a647ac52241a58906099c25c854f09125e9c3248f57029e055c0208e4e812f099c55081cb0e5a432c6a68d531532115c36e8a4723d639140d280971e69086e02d8d1481af1f0c1ef82d71096220c62e80f5043503565488a8f003a181c31884a90972035406b85d90bc60f145778aeb15e22a745358ab3100a0c5c1b793bd13ee27d44ff85730ae2246c4d28ecf0c861ba42a690650af90f162ec80d5003a18c42f1856f2d6e181c40289f519922fc4530860719923f9c133843d15762c54552831706de124c16584dd078a11540358e4e887b181c6648fe70ade10f43388b1914f910f62b78ab92bca2a8c1b783c505962c6426e8455087a19e40358f6a8bc72b6c56c8ab114d2247c54d45d994c22a3453f880513ee312c1ef974d0587175c5494271803a2a0a06bc267100a27d42d0827101ae2a9a138c80513fe26944fe89bf13c627dc63d89f51cb209c45348a7314da482c6328a6514c629c45378a6b05861ae47ea84371d9e0a7c960903484e320144ff89f5199227f44df89f71236309c63d8e5904e22b845788abb16162c5455285d921220c5c1b782cb0cf61152138c80513ea27f44df89e313ee31ec72c82710bc62bb47db8aa08bc720144fb891b184e31ec9398d4d22422a745598f0f05960c5c7d645a184ce2a3c1dbc80513fe26944fa8cc913fa26fc4f189f718f639641db8a6914e629b49058c6514ca29c45378a6b05861ae47ea843721663b3c2498fe7053e481c96088a9012e22121dbc80513ea33244fb8c2718f60edc5708af116162c54848856f17e23f9c98c84931e9612444548b7b012e38c444243b7900a27f44df89e313ee31ec1388a89100a27fc4d289fd137e27dc63d8d4d0f8e354c22b837b15de2bac38a8ab31b7201f476785471152255c24a437ba4e6068440289f718f61cb46a987c71a9a0d144fa8cc9116e309c5f88fe71e1e42445b488a9012e24044b58d1904421e1c1db427195b62b645588add15be0c5c3968da924e648443c181a104e1035654885a10952007431886cf100a27d406a94f9163e29d45868aa7046319ac58c40d58c0e20144fb82310bc603545398a6f26a619ac1bd40d5900a280444f89f5199227dc48d8c2704ce18f45788abb16162a942ec856f21222fc418b836f059606840d48f4b11522de47f28455169601ac06a463d900a099c36e8a01113e27f44f189f712363d0c31e8aed15422adc5298caf1fca3e946b88f350f0e3e7231ec9f718f627d433592731bee4cbc6078b1884632014500889f13fe26944fb8c7b04ce2b6c5708ab114d22b7454d87c7062e3f9432282310c85178e4fb8c7b0dba14ba2d0c3df0f86168229bcb6924e514be57f8afb14da37dc52844a9803a18c430385e30a5e012c3f1880513ea332406b978d095227e4566867120f514be2f1801d0c62181c29b863d0da214ba31ec67d0c0e33fc2fd91170ee6200416485670da218f43578ad3164e2c0c53b8aa9157e296c0cd8da106de0c4c4e389a08c7b007431886370cfa200416487730baa181c2b386d1100a1abc01089f713fe066c48d89a5067a492435288e91d8914de29b8127900a574c4fb89f513fe31ec66489a5060a190c7cd861b0ca6049c323866b0c79194e5688e650d55191e39681268c7b20144fb8c7b0c8227e431e8a668c832b4469b8b0c8c7b20144fb8c27024e27e46bd9121158d186e6488ae28a6f2b4c5908b2716062c3c5728da10a6e432a2f1c6310bc61f0cb5343b78e1a0edc78545e387be168642585d71105146e56c8ae3158a3bec56f44a995fa2b6c564978b15d50c166518ada851b20144fa8cc9077509864fb8c4b22822a4a0c5c3570bd101b61ec884c80af0f84428401f87be214200ec01d003e015c033c6d502e9015e2f5806d00ce062c03686350c6e015c16d8081007e1efc9df85e106023cea02bc06d003e015c2338261001d062e2fa801d00ae113c00f847503160a3403683052d05062e02b844f003e11d403686350c6e00fc25f85f5003a062cb41428d8b4201b2130c6370c6a1a3401f87bf1355019e2d08067009103065888c9f1635019e2fa806d097e030202bc06d00ae1684024806d00ae019c254423f807613c499440c180da08fc689406780da17d400e87bf0a36214202bc06d0c6a18dc06085e100ce015c01f806d0bc2019c9df87bf2d1626ac2ff82610d0a1a2cae4861a80cf4efc2fb867f22ea44447ec87bf1cc5015e02b801d0bea17842f193bf018218dc318806d23ee2e6c3df82292d1626ac39585ff0ffe1a14345868d001e1bd4790805f00c2019c1ed8a932c4e0a3202bc06d003e17245cd87bf13561a3402b461b80da007437a8b9b001e08a434682d928510a464e78a60818318dc31a8ba300db17ac00e8a91018201b4148801f0d9e012227fcb2316523c4c58d44cf8cd61c1a1abc535088e336a0dcc3331de1) (ReplayFast.packedGroup 6 0x4874133814d151e29f45448b4b100a27dc5008c27113e3d2c0c08311166a4f9c16d807b172e0c2c9598a8c8303459c9038b7906e20ff20a6c03d0b261f0c14580ad0ade0f041338039001e158c36e880513ee2804613889f14fa2a248c28b4b1e96459409ec37116f1035e005868701ae1b2204bc2710b26017c9be828b1c1a1f0c1aa803d027a002c0568a91151e20144fa8cc917e2120c8fa8097151904f62b7937d05161f0c7ab86c90906166448989ff2735035e2239328815b19f49ec405f973604f400e860700be12fc056800101ae2494871885f04e2053453f8a8f003a000454388fd142226946d081638db22a020a6ca9f154e1b3455093250db22a6422e93511b4104f602f80ad003a000406b813d21c5035e00e80010d0a1efc31a863105160a1c8fa87290db24cf2056c631150a09c402f84bf0c62007406b804b015a491c3038a8707de099c5498805023f27dc4fa89ff18ea309c66489a51c5635f45f88fe70c86191428e811e81af2a443188a85100a09c402f8685015a491c3df860713ee27d46258cc917e2120c8fa82850e461cac7fd40ad803a18c402f84bf015a012c06b810994fe29f440289f71896228206bc271015a29fc06b8631150a0074303863104ce017c25f804b100a27d46648a7d1402227c4fb891b150e2a2c249810905fe4e22084cfe72ca22cd4530836f04320bd47f290751c9d035e00e86070c62017c25f828d009502b6056805f0c6e18d431880d58daa058a056c05f0d0a007431884bf0c0e02b444190e3051654848fa872b090603544028af5157e2b945548b2d0ade16641ba8ec7104903564fb810918962ac4573927d153502b6548880504e22a3c4fa8cc900be00743188607015a0a2c8fa8483077502b602f863121c62a1402f89f519921a143df84bf0c6e18d43038bf1090647d40ef81cf050a4ea4391872900561d7441484f3030e2004ade923105b629fc4fe889b13ee246c0568a8914c2264c52240ad948e55ec89e405f803a017c056800110be486a056ca9101aa05d400e8631015a2b645788aeb01aa2bbc02f83ef04ce2bcc38a880513ee27f463d8c4b116e278c4df80d7131e4f2c57694830e5a49cc03e84570fb206640f682430a8e141c17c40ad81aa05d406a805f07de099c303814d030202b45808b1f16522c5c338856f100a27dc4fe89f513fe31d461389bf199226947158d7d17fa3f9c08f8644815b0fbc04a8aff162a20144fb89f513fe309c66489a51afa3f9c5f88645015a124c0908f46812b20144fb8c4b0129060602f80d50c0e099c0a6880513ea33247f389ff134a2fc42b789f700be03540c093cb1cb2099c30381e9950e29f449382d305a22a2c71e910c83030f6c2eb414d87de007456d8ae115c62b7c0c093cb029906063c18add100a1cb493989f713fa31ec4f189bf1a9a1f644c7894b048a07b44a982a281ab18c402f855b243a035457a8af115e633bc06b40d595220354402805f0ab627dc625921d0d9e54cc7fd40d58302017c90e855b003a18c430380d51009060602f921d003a156c5728ae115c6053668f8ae681ab03540a68b1e81ab27fc4d289f5199227dc6258c2701aa2a4c6c38de70ca503565808d1f1609017e00e80d500be1b4c000411f824202b47d84113870e2dea02fc0d502ea035436580d500ce017a084c9f713ea312c6648bf11a59017e06a810901ee007436b805f02262c3c3f88b108227047ca6f8112823f2b945708ab115362b745268ae706420dd4abc411395a62cb40f4845d168e2c8202fca89003a18c454188bf01aa0f7c2aa86310dae017c57a952b189a485202fc01d0c62042431a80d507be15545418e690c6e158c3da87e9008a017c56981e908ba3364785405f8ade0b5c303880513ee27d46258cc91fce2fc40488483022603d402f8c6900c20db4678845d18ed044e7ab800f0d92113414285e706d5042606a8067003a18c406a86370dae042400e8113043618c4b28833d0302079408f8b0f14de2adcac48a34823f579c335811f058635dc54842c3933629aa0c0c0210c6200742ea86370301086e5548aa515422a64abd866b1afd044e5728ab115362b745348f71149904261ef8555067a04240f2877b15121cd42a480fa821300842ea924902e20424088811327ee086c1b240d581aa0f141618a8e878b007400c42c3951a035400e800104e21b6436d8a7f15121cb45408a87148a432c2a78520839737dc55b40cd951229840668a44827b214c54940d5952218c406a8a8481af379c57b40d5951a2a3c06b8d730c62035c138856f0c0e20144fa8cc90b3627fc4d28bf103961a4406a82e304ce5a9c25c8a87151629fc767807514fa0f7c09e40959bce2a4a03ac4910f0615bc40289f713fa278c49382d305a2221488688c5129a025403a8c7319e104f631b82d710022f0407a813d18ba220c9e841cb8c62035c00e86071cb220144fb89fd13fe31ec4f189bf134a072c5778ad915d62bc4579871515662bb4a418e491d9e36e403e8fd50e5a115c2a387d9092a0a7ca0c41cb951a2a3c54480d7003a20144fa8cc901aa0b8c0e589f70ade31ec72c8d530e5a353422b82c3116e29f449382d305a2001c54589730aa23c4a161c3df275a0b0a0e5c80513fa26fc4f189f718f62b6c5708ab115c62b7c56e872d24e635343c1898f1296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c45358a6d14ce290c8b3814d220105c659a90b71402227c4fe89e313ee309c010817100661e2414c87d90fba100c8b587310e66052c9248b7911ca07142a78157145907165758d3b02b505c659a90b71402227c0108a87148a0a842098fa7080645ac1c0814b029e49245a58a2d16f21cc4880407b82aa0f8400f856d00be383403d8a8e829b3e9c049c7310e660e4a03dca91151205c40aa80930dba2eec54684a307420b5c40289f718f649cc6a6819b089e46a4183834300f605320b8c01d15062a245468b35100a27dc613927324222a148908a60829b493c9dc849a8127007402f8e0d1506024c5868ad108ba574a049c01d00be383404981e6824f0b740e2800e812700742ea815507c2017c706801f0dfa049c16b83a1150605c41b48093235201840a68b2729f22c3456881e588ba33c20a6c1e5100a2bd45908b0f029a15bc335872d110d07964fb8c7b151a107c544417185ae03b407a8171291e083410783092492042a093c05f1c1a2a3c00e801f00be38340aa83c107c22a0c0f285e907da33fc2fc8c212ba6090427a800f00ba053428c8041166a201409389f71402309c44f828715da2c2c55b8acb22ce18343c4845916f50a1e22e8ac7159e2abc53391670a6d07961f080f506ba078620481c5803a10fc1574155838a1b3c0e2805f10a21f043c08e0d003a007c2b680f318ba336c67f842f04822a3c25c86dd2ba617445b681550ade2cd44028d2b13ee27f463d8c2713c614bc7e381e1206201cc01488a912aa2214718846283c3319426b41c580be21443e08781109a383400f81c5127e19f401f80f303c217a467f8443104e20ac357825306cd071600e95d303ce2b8c1638b0c829b2b4c22e8b0e81af2b945708c9100fa2b7202ecadb16a22bea00fc05f003a007c000937d0f862f1c5b2805d0d0a54843668b4480bb007c02f805d003a000401c87c301524df414580d7109200f406780ad901e16aa02ec05f0072007400f80010f8602a49be828b01ae00f402e912f23e9017601e801d003e00043e1805f26fa0a2c01c80a901ae033c66d86d900724cd401e87c326fa0a2c056884916ca2f1c1ed85630db6003c010881100ba198c4cc8a8f150634bc1a681e4826b002ca2a401f9522201400f813500be05340e2828393ee312c46c8a7c829b04d402f801f0ac2053209ac01f029a017c14181350f7e4df434282870bf64ea2155caaf1bfa2ada146ca671bfa29ba144ca9b153e2a846fe8a98850738340ba4135803e0534146801f007200f402f801d26fa1f0c90e828b01ae033c66d8c0d0b564cd424184a50bbe04d45478a83100a27f44b282830d7504d633e86d11002511c09a8ee68507201454089f718f6432c54441df966a20244fb8c7b122e014404b959514ce432c5374097955e432c55b40519532432c550401f803e0f7c02887b51d3a2a12028ca8f00a212fc2a04051812e09c402f805106aa05d40ef83df097e00e401e8b35101227f44df828d1d3a07341448283055624fc007945519fe0e8c3b98265037e1bea155c3df1d3a1e0401e805f097e07341aa80391cb21adc24193a705550a3600f8a84812f017c1aa8a8a803f2a4402f8097003e0122133d3cd14fd07a69408a8e803f017c1ef801f0f6a214200fc01f012e12fc13881e904ce12fc5464267900a27dc62580d5184e15bc1a280951652430c40f8d7d10364594173873b278907a600f805f07be0fbca0140d5962e2c6c6f38b14812f007c2c98039007a017c9be856106aa1f0c1ed828b01ae02b417e8039007a035200fc09702ea007c0f493cb14fd07a604b8175151e025c138828d02ea007c0f4924714fd07a65468e590ade164c00e804b100a27d466489f713fe26944fe89bf13c6099c5438a8b17fa1e0c9018db9131e10dc0bb836b03d2166a146c05f012e05d400f8a7f03bf0f7c0d2c859109905de40289fd13c627dc6138c7b24e61cb46a981770fb207b412282a31d7e243484888ed0355060640289f7184e31ec58a8b0914e2077c1bd40758ade20144fa8cc913fe26944fe89bf13c619c43c19203277a36e45fe843706d6166c7678074803f025c00f814d80be0122072c1811695007e00f8a9080a30b5c1d0814c803f06941ef805f003e0a24752878104e212fc1a2809704ce20144fb89fd1402309c4f189bf051a0bfc21b83bb16022c7c53a860d0c1219c4a818cc1212222bc35b8ad111ba165c37480e500a23ebc52c43bb897e2a3440289fd13c626fc21b856f13ea332434882670ce233045fe8a8706d7183444a895518e64a2a17fc267162a2bf458b8a710c1a182484882ff159a1ba452a8d891f3a1ccc79a42ffa0b21142146c4bf151a2a3c2c9880513fe269404b84bf13fa2a1c767805f034a007c3c089e304ce5a9c3748a451b123e7439990d31e69069613883df097e0fbc04b801d04ce0a341448ea5034a0b0e72c880513fa26fc4fb8c7b184e15bc4fa8cc903be2ff45438a8f0c1a15bc40289f7184e31ec5a58a89266229820efcb151612354c0ef428d87be086602f885083bf2c5457e8b0914e2183430487c721222dea0d2c59304ce069425c85a0829b15dc67f4097a43a29fc3e1805f26fa0a2c01c835501ae09c47068a87012e053454841878ade27dc5008c27113e3d2c0c0414d8c12183401e85930f860a2c056856f0782) (ReplayFast.packedGroup 6 0x1c02f803300f61edc024407b8066017c0248033000e007c03d875d0ace428203dc271000e017c6c2803304320f04923801f07c60fa45478a89100a280444f89f7184e29f45438a7f0ade047404c84af00f61b7459c409980be001c923801f00660f8c34283e9078247d404c8007006629f4342805f248e3614b5c961114c1026609c801d0dba081c0ee82090baa316cb0d936a80f720142b789f51992120c2578bf10b3a1b743048a45030e104c4668099008634aa019c033000e017c03d87bd09e2394426885e90ffe03d44d7407b977601ea0a8c01f007d02565cf860480f700cc1fc800680d71ef40358848806700cc003406b89e233fc413822f0e4900ce00f805f00661ef402bcbbb007e0384079915b0df2003c4158911040100ce02f801f00ae2144424803f09e217a44138bde800f2a445428033012a001c035925d04e22a4c54688050ade1f441f789f713ea309c62588b7150e33246c38d7d1036207c39d873d020a2de4014897912e62a2c33890c300ea01ec730911d16964f1410e87990e21025602f806b07b2025425b8a8e812b001c03584b307b2017c5918095096e2ca2019c05f00d605440198a8e82e319ac8b941518f5a218c424406b80d62a420a7c851109a1eb4441414d8d122662035c03300d604860ba8a8e821b2a344e88a8880d700cc003806b151e201436594d480d7001c546880513ee312c46381510cfa4a62019c541000f00cc003804b9a122a3a003ca85003a007c035805f00664f2c42c87d11b5e01b40258805007e14644fa8cc913ee0fbc0038a8d100a27f44df87d10f06263c5418931151223dc0bb400795be2bf40038aa280db2164036407b93ea3324306807b2f16154a003c8b718f62c542b78b092096353486582d305a2115c4448007111a25644b9849705f22fc43c4860d117103de129823a806700cc54840cb83820cb41834033951a2a14019806b04e2032c5458a8f0ce203dc59a96511aed032e01991af151d00ce0198a8c80eb124c0a6403380d600740198a85150615bc40289f713fa27d463d88b7137e33245438a8b0f0619c421b8bfd14fe29f449382d305a222344b782f91a8e087403a403380662a12049c29f0e661f62019c0cb00d6043453f83a105ae2cf400e880d13ee27f44df89f519922a0c543856f1402227c4f18c270d220b8c1a2881910622a2c3c18671198210dc5fe81ab22ce048401988c1012605c2090c80d13ee309c500889f22ce27f44f189ff134a0dac322814f03010436065806b14fe1f4472c83a105ae043459b89310a71043640289f713fa26fc4f18c7b0fa239641718a8b0f06263c4988a891af223dc6c487d925820a7c47540cb94fe01ac59a805f101227f44df89f5021a09c45438cc90d22278c1a2801f1062048428c80cb0356298440489f7184e280444f916713fa278c28c89bf151619c421b81ad02e21cc43998fff21dd06b640489ff134a434a0d5ca8b240610dc4c7827706d63f9c09683d283032d2c0b887311ef505c63ec87d722d2481a065c06b0195043600e806b150629fc00e8b35150e206400f805f02421464086817115122cd440489fd13c627dc63d87d10e5a432c3ec829905860eda0b8c27b0f060602086ca891012280444f89f7184e459c63d834524e6354c08691a3006618341bd890e82431f443e48057007d01ae00f805f00d621644268c95183101ee4ff89a513ea33243068fe702421922035c05f1c1a2a3c548806b00f61b4459d407b80f629fa0aac733053a1f6203dc06b0cfa01ec164880080f70554138801d1012280444f89fd13c627dc61389f500be007c706807b090201ac01f811d02e22a145438a8d29fa459c47086d1148a461415083710356469c3678a8083571e2438092d082e320244ff89a513fa278c08e869100be0f0454383c310a22a1454687811aee19dc3688a45234e36247ce87330a8e3cd41b58ece82ab01ec53e406b80be3834547806b152105363048bf080d7007403d805f1c1a2a0c5468a7f00d62ce44988a890cd620144fb8c7b1a6e1b74540406b803e017c240803f023a01ac171814d0f022a2440489fd13c627dc45b872d24e6484403e8a870fb236242a38245053222e444a88ef12e606ac88e81790e19053600f805f090200fc4288a89078204745438a85021b2024500889f24e6468c4fb8c7b1aa627d466489fd13c6309c2b7916702e22de43c49041169501ae00e805f0902007cb288b35150601ac3c0803f023a2984546880913ea04340a68ab2821b2024500889f13fa278c4fb891b18f63f7c08691a502a9053655b814d152d05564fa815513fa278c54481718e5a01f48e587d882ab2bac54f8afb029b15bc118410d950e2a24546872d00fa1f1c3ec826d1e6903960288aa480d7007400f805f10a20f041f1811d00d61b742b5406b95062cd44048a01113e27dc63d8305012e298403581eb1f16086a04bc097157501ae59a880913fa2594500889f13ee309c0358af1154a04345858acf0ade13042448f4b05320392035cb35101227dc48d96511fbe280444f91a5122e31ec02881df09820dbc6a0829906960bd479a821f00d6248c071878711b601f40d6407b80be383400f801d02aa0f041f0807b0cfa00fc36785190da24a645488a8f0baa0cf45418a7f151a42dc500889f13ee309c59a83451032)) (q (ReplayFast.packedGroup 6 0x13c4597877f271901a602f8007006601949d0884900d6218c02b953300d245e426d809d100a27dc45b83fb09fd0276019800700ca017c9d0884900d6218c034917909de169c6068e9d0816104402b803b013a16fc9cb8c3906120302058cae715c64a0456e409d8b4e303400e85df013a504c00781dd0df901a602b8033000e128425680d280cb015c019805f00d201943de87671ca101960588007006600ec02f805700ca0f64a4b93a71d3a1ecc7df96f880cb001c02f806900ae00cc0328e9d109a1ecc441406580be030c49f84ef00c902c602b8033000e017c29e84ad01f101a602b8033000e007403487bd09e231548df8c2517aa03b407a835f001e3b745b9406980ae00cc01d800700be0074084806907b23a74a4b8a830f021ecc9d380e880d3001c02f810901ae015c019803b003a02c49d381270f021ecc0748068824f001c02f81090b4e3034019803b01ae02c405180bf018a015c74e8e511092049c16e8801031a0c2c27c4127803a003c27788430bd2155c159410981ae015c019805f0a7a03e60ba8e5081af0074003805700be4c6c019803b003e3efc25687c1055e0f649278065803e017c00e800f165e08ec5d9861f0c9d015e02b93cb0066001c02f806500d74e8476a406580ae4f2c019800700be00ec00e893f01ae30342d3809100d604d42df96611f0e0192035c00700be00cc02b80d7181a007c49f806b01f202745e0800f0ace2d3a06bc53d0a6a030c74e406b895a1f04a2040578066001c02f801f00ae31548df806b248e446202bc0570066001c02f8bb50076007c06b93a1257e4b1474e40d780ae00cc01d800700be035c3d180f9803a177c0f740d78066001c06b85bf27dd035e02f8033176a015c00e8bf480d32b8456f8ae30f06035a02bc00700be00cc2568c0d0122145442c801d0076007c24080571f0e4e5c032d53113fe33fc2fc88d5014a053a02bc4ad0b4e303401d809d0b7e049c0f0403380be001c019801f007e015c5b5806900ca50fc8bc84f3001e10cc060c261100901ee227858680cb001c02f801f007e00cc02b8b6b00f601a406083dd03023a743c080f9035a09c425c867f0d22120c24e9447100a27dc4fe8c271896278c0848a8f026605dc6f987f70ce619d42bf85811f8e3d7c0329031144905dead18b0482672c6c6ec8a70821328a45518a631a721fdc6f940f996d6007404f8133181a2eb425840c1806601a433f807b00be007c003803f00ae2dac0c783c107d2050c60684b1288e04cc20a4069800e00cc00e805700be4c6c00f803f16d601ec07c83dd030205dc0d680691d3a1e0440289f713fa31ec62589e3137e28cc0d580c1090650fc8bc86f5001e13b4302811b0232407c0c38a8f13de2a4a060c80513ee312c51989fd137e309c35b80c102121fdc33486730cea2c3451a90af1d8216020d6c01d0bbe4aea0bbcb6b003a027c0998c0d09622cbc3bf960281f301ec019805f003e001c01f805716d6063c1f48143181a120c2588133151654c44fe89bf01f21e0474140f9803a015c003805f003e00fc019818f027e17a4276860501f22dac1f4807b02863034258813327ce54c454584b90906114c3e881ad02ee04220d6c00700be007c01f803300ae063c0a18b6b07d201ec60684b102664f9ca9889f71896280444f83c1150e228470d8ac082ef27fc4fb8c4b22ba269454f8a9715422aac5be94911cde445429582791b1d01ee019805f003e00fc02b8b6b1d5a1a141f483dd2c2205da02bc03300be007c02b807b0091053e4c88a828267027c8b14109954238a4551407b80be007c003803300ae361401f801d1d5a1edc34292e507820fa41ee8143181a33fc2fc882b104e120c25284792c224b1c59a880913ee27f4500891b122e259444f8a8300f604cc084814f042629d20a7c8091402227c4fb891b13fa259448b8213051904ce55a82ab157904261098a6c80f70a24553403380be01ec019804880f7017c003801f007e033c03d814f281a4972074d53301d22ca458f8b0d2b0a2b42074d533100a27dc4fe8c7b1896278c1828d0b0fae379c86d40cf828604fc0c58c0c80f7007c0038e9d00be470c3e4884d10b21e04019803f003a01ec0678cdb181a16ac2bc80f101d21294363941b0bbe3c0c0468ee70da2096a03dc01f000e3a7402f91c30f92213442c8781006600fc00e84ab22f2311c2d384db013e177ca9886cf13ee22dc036ca8d151248f45474033800e007c02f801d2a6e3a74426803300da1f24431803f01e604cc0068cda80db017c00f9537003a053c01f80f319b600345978a028067017c00f80071d3a470c3e4803f01e6213441381cd1eae17a4aea8cff10560d9c12986af042e0d5c623809f0122136c00e8c5d0f0201b4a98827113ee27fc45b88d5150e5eac712870d0e5a3d3c63240079522017c019804900be001c019807b09e21ef4756868522461ca49c58009047d01ee003803300f6017c00f804918323ab203dc03300be0124003807b0212017c3db88490d96220a0d5cadb15ce2a6c01f8add15c642ac08e92a11faa429c39f8c6725824b7c7fe940e831f21448d0884c821301ec019810926ce01ec02f8007006604240c082e100f62a4a0c3cf631555060643196a282ef2cd414188088133063c0f1407b80be001c019807b0f7a491c32c407b950a) (ReplayFast.packedGroup 6 0xca02cc1e70eba2ffc5f5811b00b101fe03f800e830318ac0c0420d82160c22105c427085a0a0416041eda34e28546fd41818c5a00fa09fc78d253e1f5a02ac2d706d100f616b803d172e04fa01ec2d711f63e1c02a8309007a16cc054403d807a0b5c40085ad0d16265a02ac2d711f6015477f88d2827f0b5c0c08307061252fc1b18369027e082c01f418183020b5c13694bf046e0c34400868b001e598402a8365041a00fc0a381ed0435083601d820d07d509b61b1836904d204fc7c3803f041b18e498a88130b55082e08585b30c5e4e620c0c2d71df20e5419594bf06120d8c105836907aa00fc0858f870b6616b41068180815b4c643a180ac84d30da41b1813f07d5098663d8c271209096e2fb8000848b4f541b2423f8c220b7a11dc237182d08ce3d083cd106d08764fe89e30439082e1eb8362818f0c9c1d5959f0416031c3b1816701060c3c41380fe84170eac437876d022a3112063c827000e031a07fc20b0859031eacf83ab064e1b4473d823305ae145c04e8031056e10b421280c702c2578c64780fe84671b4419383ab0ef20c1a118c5af0b5612942ef421d8fb22a3a10dc1471cb5035e1938f3317c2035a00ec01d294d08669ea83d70851084e43883af084d083662a84f1021e1ee43428ee912ea424c3b1877e841309441604207906a09ec41c42018da61b6c13a41ed8b5616f493741e785ae0e844178bff0ee21dcc087901b03762e0a0f0c3b1105d077e565872d159d073675c8adc83931cf41c5881c838b1cec40d41ad85ee0bcc082824f072106ae6138feb124d06562f0844c831f504462b4187902e1bb443f41818a7612840f74177832a2c42037c06f0b0105d622e854f18fa432a0b7c54f063e3f5c4b48963113e278483b8833234d05b62ff811b0d161abc28984430ca200c20a8c46f0bfe1aba0a7c60b003d04f67cb8a1e826b1e2c099860b0fee37d2099d25f197d049e0038ac282433bfcb0d410986e604f207ccaeb0ade2b6a078ca7f247e2a4a075d0b114f903a67978a9281a716b42d3814501a5035eb3b803081a7028c005860108f5014e2c8942100a6002c5ee96f70b59033e3a0929c819b069c39f90d08187121c2458b4c818310c424a40ad97ce1f64960824503da503a053c7ff0899028636e86f10007001c001409d97c250e4018406b87522be2032c31d059e4bc202fc5330a7e199202ec4f32c21016633f91110d5e070c0dd930480af19f440040519522181cadb801f800e2a5200ecae901422c4a003c051003e001c310885d003a000428a805d02dd0146003801f003a188400080a7151e0074003801f00020cfc31085ef014e2174424878100be014436d86cd00ae54cc36c8a7f24fa414c5068a5714a6292c4d890ca80af01ac5714051803e001c310885d10921e0400e8001014e02a419f8a9b154a2a9c3978aa70db61b3436c805921ae014200fca91003e001c31080652626007c03280070c4238ec0248057175d019600f8065000e219401e809d00760f8c8df409d89e21ef4003862117aa30542f494d316fd019600f8065000e215c5d782b880cb001c4308a8f003e001c430886510ae2ebc3108ead07822a4c53f8a7d06ea20144fb8a011896227c93e91850e7e1b44544401f95220274003862100ca007c28a8048803f02b4003801f14fe057c01f40ad80be4f3404eca8d003e017c0328d1f08e2048204aca49064a28aa036c297116901a693b8e750fad019602f8a8d000e218468f8a8e803f001c310801f00ca01740244065803e001c31083df1099017e02b8a9280bb1f0c42440578bde001a019c67d288d007e548800710ae2194430801f29e22a4a00fc00710ae18841ef949710ca21847da8bc125322cd440489f7189629845498a8d14fe5d345474007800e017c00e800100661edc424885f1d5a02a400f932b015a007400380010db20074003805f000200cc3db884910be02a40e44033803a001c00086cd000e007400086d9003a001c000805f00ae21243d6803300d1015e003885b00be0074019931b00ba019402b84e7007602a4000806d19b603c40078bb714fe0b643c086f1151e32dc0668a8c80db1e0442d849f0d0e113426d8deb141e272c036406b8aea2b9a034c7812a6605b2032c01d000e216c019953300ba1e040b6405d800e015c02f803b003a12d4000405780ae001c00e8001003e017c64a803e80af015c003801d0152007c7214057800e0074000801f00be15b44284033803a001c000805f10a62d9442687b700661b34067805f000e214c4268033027e139c00e800116ca1edc3c08c951c1a02a400f830319b617a467f85fb1726002c26d83b1083220bc164872b0db2015c134805d00d21b6c54480650c4e19ac30c870680d30cc418786db00c201a45868aed1596294c6be8fef234d01a603285811302261c4e289e3099e342a032c7f70ade53e492b8ac680bb2bac57f8afb00ba15bc3358bd880af2b845718add0c360cec91e4033803a001c000805f10a632540a840079522017c019800700ca4e8402b801d00d201ac62a867f047e03ac04a406b80be0194024800700be0274032805700d200cc9d0884900d6218c00f944108661b441cf8f3e813b019402f800700664e84424806b10c61284256823280d3017c003803300ca4e84424806b10c63a7402b801d00d2))) (q (q (ReplayFast.packedGroup 6 0x2d4766433b917a164218cc73b06750a7612f904c807b0db401e40638e7e069c18c89b51422279c49091d30d363f4414e8ed30ff219bc22d88ad05ee018c44643dd889e42521e9c08506150f3634b9004869b16cc369834d00a50e462d993eb0b5a05141c843c5934a38421e1c00714bd0eee003887e853b0a743a38d608773007cb978a8c876f170c8a4435985fa1a8c2c840a78d3e1a14400921909e612ac1ac80a680ff01fcb0543b18f0a48f21d4c0bb060d0c2e0a881c317621644184846f243105461858151061d049e305812682a31ffc0a89218874739dc1d883a285fb1a0c17e43a38c0639dc3b881c307460c34136c7ff04da48621d1ce770386180c3b8858f0d5e13ec17e439f8d820e4e255944687234e5caa9847b0b210e2e52280cd14c10e2612b8366851f0a3cb1d437b8a362b821b5ca0914c10d7e7978a8d0bd61b4c5458a871c02007c50c89bb03224264542435d95120d7453f8f2f0dda0c5452292cb14c10d7643a8f5a86af0f2c7684355871234f21a6c5b31c6d0cfe85f864886771cf475491d5207a35b219bc0f316b10c9630a9294862732ac3cf919c860b11743fb92691a6e069c0d481a11f82228c45485010b0e131c038801482bb46f40ae43038da2000a17fc805189a3b4a17ec6812aed013e66589bd0b32167c64e804f224909660d082591c610bee2a78d630fbe49dc13788b485f320244fb8c4b187a140c40d42f5a5260714454948d05e73e3c41b42c78f420b1a16ed4db2e7d0b6e3a18381035242ea16ac793058f0f2441b42c18c0e1694af788348573184496d42818c2249c212dc1050b0d09663fb87fb0b0908fe34386892cc102b67f08bfa804f009c05642398dfe08e209fc669027d03be00383b88147486438c408da70e023a007c0ef001d01e603c800e80b7016c00740418082003a005c00b0119002600480a284232e2465e40bb885a02ec213411fa222047c12d86cd023d06566e08b1a823f047c6eb8a90824720146e089f713ea03d63078c4b1836433411f40d18ec203449df80a881a353b4548811f01ea034400386070e562a5466a883881a31d54701875d000e21ec08f872b0782048c1b680d11b85063e11a946e81a30c440688b348247047c3959156823f1d7454940f5a22203b407a811b047503d688880ed18822e243b0875d01ea003c2ff811905f503d627885e9021e03d401884e5001d04562b78c6080a312942df80510b4d034628b8427084a045412e80308193001ca5d40bb85024ffa044c9f5023e306c10340818b820cdc04086cd18660324a18976123fe506c0919307032a3524022818f0ee902067ab86c11a490126000808f000e17ac37286df2b8a00040478007102e17ac36f887f0dca020454380010ace16444f98a8d0dbe55fc00093bf011e034415c8211137e097c12c8a1d2ede20dc30383c10092525c79b808901762f7407240d18dbe2c6c0688b168423001c36f957f0ace000404782b9137e26f450e89e104225dbc41b860707820124a4b8397127e022400786810d5e097479b80bb17ba52d45638e7129750ae6000808f152635b424182b9151e1cbc22442b98c0e182c9f58a84810300042b393bf0b22023c003881705661b7c43f801f01020e9c0e1957f26da0c1c65c86af05b20124547872b001e181c0ca8f170906286c50e89bd13c62a1c3eb8d0b1ada3e62159c5eb00010abe57e9015160d064675481911ad90aae00380ae83db1b6c05741918c0e120c9f540e5950e053c5424097812e17a4abe94208193170404f8cc2812f002c01d85a2811f17d467f80970192023c1d880e5037a0cbca62830f05b65002072c5f50192025c2f7828900021b6400382dd056503262fa8018811f0b5404785ef0555023e04b85f90bde33fc7c4886b075e0974064832b0bde025c14485f500021b6c6868007011e1b6415740c9885a109409c91f6812f17e42f78cff0bea0004003808f058e07b404b8d0d1f1221aca968c33075e1cac12e86db085a03249d88190812f07b467f85f5000203941d880970ffe3a5c7ab409799fe03941d885f5000207b450b82c7100230ac90c86cd087e025c2e0941b0b4e17840534097851217d400086cd10020b242f78007058e023c16a8a951506001c15c856f151a025c1608b0c85ab17d415f42b9958e2bb45758af12f622bca072c5ef058e0a242fa8001000e023c36d80e483db17bc16380070bea023c144833706720cc4072c0eb0d3e0b54ac5409781ca025c54140e581d626b463d8c1b13be2a24396919315862c1c7bf8a5e812f03ac072858d012e0c1415c8785219607b2160c0eb151e19ac7aa82c085bb2a345448a83151e2a1cbd88a8085ab2a9454f8aa7152e291c54c8785136e464a163c5f505871b6400042c1a326593a0f6c1ed14a50ae65578acb159e3bb452542b395d22c945958b0714822b5c589817514bd0abe34f8aa5153628a454f8aa71542291c0ba8a988323594434f819085570a242fa8007011e3e4a14cc85325c903361898b57070a033450640b981722b0214bc93d213505660ac8a40851b2bec57f872d1601034e2d385ad01a60514145d3970b210a2636982878bea0002141ca5714965394527427ba05629ba13cd42b14c10886110890912920b52138c16b10f210b2136c46f0d5d08de19690a2827b04f484b40338956) (ReplayFast.packedGroup 6 0x283450789bd18ea278c6ae88070fb205f40f881d680cf19c43c58067143a464c9138273043a5bd2033c78b13c626fc3ec826b1ab900ee3c589fd13ea278c60d92270fb100e634086831b7d000e01c80f30006003404b803b05ae17f40a385e90896200201dc5f5007203cc04b803b00ce17ac0688a930272281c60d80e5000e2a54b7086d31e2d019ea37818b27d500ee04b803b01a203cc01c806728de062c623809f15224dfca98409780060384279868b277e08bca9782630281019e00385eb01a200ec5489627023a019c20c94c080cf2a4c7978a912c4e301c0338a7b2a822b0a033d627106a2a34530880913ee312c455403b8006003406885eb01e6001c1eb8337051e03649df818b0bea17cc1cb89fb04a200ec0b08137012e16bc0628425101e21ec03385dc818b052c1888815018a04e45068a1118ea26944048b0304721912062cb2d2982364c582403b87ae0cdc06880f301b217cc4fd93bf04a20a3c2fa803b0bd239541cb8003001a052410c84230622031404b88130545031606280bd0b2103663198003001a0a3c09d83d701e600e42fe82c90ffe0cdc06885eb068a17d49df85f30bc20e5c4fd825704a2086421180d90b12204c22684cd06220fbc2ee833301f620244fb8c4b123604e45918a7908c22c442e395730e6e06b206cc13b08460c440038f3710f603641fd859101f6018440489f71896246c09c817714f10a8e5498f2f1b862a42147c3d701e617cc13fd3bf04fb08bc4fd41399e5e206a001cb8904fa04e44008685000509f607985f5277e001c5c4910507ae04e4117843d06da17ac1e08a9507ce2a4c40f8a071836039441c4139971200ec26481471bfd0346079827d02725f4413f80d10f622dca13fc46f0d02003413e813901e600e42fe82d7277e0c0c13f427da77e03cc13e846f17120844aad910484fb24fc079827d220a1ffc16b86e704ff19343578263071109f60038a950bd600ec1e0814707ae0f9c2fa86cd0dca1b7c5c29175099241b45498c130d02286c5039299137a544c69395968273000c07993bf04fe159c181859107ae09f40a181390bd60a3c3678ee70d9e1772147cc4700ae12ac5c4427f81e60f5c0a393bf04fa162c00186cf04fe0c0c010833d12a109fe079858b0bee4ba49578211012d09f62f980a5038648d41818dac84bb1cf439d88a88473001cb6b421dae9e277a105cf3d152108261168030839f26840e741f38706138a093cab5024e2aca0e3ccd71509036e0b0809f01b506360c68dbf0d02071a0f1c27d0411073e1038e2b1ea501462e48050814300349c8405fa2ca4f12028c449221d012e0258a9300a2200c0f98a8f1b861cfc1f08a88809702845228051015612e440180070bde342454a8a87151e012c3ff82c905ae48641518a7d15061154403849f13ea0f8460d8a8921fa45b4866915f11722d2c45383f9002e45cca7e900b0b7e3a7c2d6819f0582073c600404b8756012a028c0a107de014402f8a87041617242df8a8303c62a140728007152a20140448a9300970874025420b80be014405081e3041607cc003832910062a3c10e887b075108761948cf9060e020c0cd85db151252fc9398a8d0ec62dcc67f81b71b7d082e0a5805f150e200c40289ff134a191430380e516a6000a0f9c80300cd078e1d58eae82bf0e9c9df405f80be21e454780510bde2a4c19485ed17c2305494084451511017e2f78a93065205ac02f8a8f256e55a202fc7d100be0ca40b580a11dd6114405d820b084e55449b9405f80a2173c0b580a10652199467d855f17c20ea2028c2a31506486421782d714fa0b2425c805100be2a1c402842113ee27d44ff94fd1896306c4d285bf1d3e42ac003860721062a5202fc32900be159443c8cfb056a5f1202fc5cf02d6014422992190ffe0ca4547825d08aa1b3c544873f00be2a540af878103c607cc149842307823c320f9c21d1009078e39f836d17c220747458465141a07cc29289b109d64994546415f951e02843678a890e7e486424f82d90ffe0ca436481e3050a50cc13f872308462a341b68be10cd61e1411c846509b6149202fc86502be102490d805f007d09762ff8c15065202840b5845110ca173c40c921905b20b5c3ff825d0846578ca19845b08d2110405786c9051e135406d445b9032200c22d83e1015d116e24f86cf0a4a1b24389877480a30a8c0288a8288b317bc54342a3a432172415140519526028490c82c90ffe200c2bd84550d9e1b5454490fd07f245cca7e85bf1d3e0144279946f0ec627921fcc66b151a1d8c02283f888ab200c001445381422912210c80519c627dc62586932156206c40f8503049e1082228c42d04ba082a224d21905470214151444583860c1a185c1c306161aba221c5b120d110f601c826888531cfc57d441f8a2e37bc4d144199e5e370a151c4670b2101b691382a280d31f64034806c882b41bc0e88c9d0a521252209d1ab0c890da6117836888170adc018440990964f7442443fd886a3f8a15ac2b510f205ac138842b0bfe40921bac3751a790c2e2c7858906150a961d98307061a0c4403082a510110b9e173962887f71b5c00143f98d1613cc29280ee87db2d84b0543e998963b4a1f1c80518221f7a1f0c6cf00050f7e33782d111c101f62a3878700f905b65ff909502da1ba468840b5984e)) (q (ReplayFast.packedGroup 6 0x289c53f8157008a000c024826b1b7a00f4530404f802619a4246814f0266449c71387a1135a26744af90871ab2013c8548281116901260018a8b000e2a543728a8100922a140408a87026a1ad2024c003000e2a5400480011516011452280190b661b7c547878b00920d6494c805314fe30b4b8c80f101d60a8491d40538002014c08f85b300920d64195830b277d014e0248007152a000c54586df151e1e2c0048a93008a291400086e5151a581c09d8d8928f2452c53f404980122a4c36f8a8f0006000400c8045000e1b942d98a8b152a014cae1846f04222a3492c8190801317d4000c001000701145228019144e000c0048a7f0db22a043698a8f0d9a2a240248a8302e62a4c872809b150d01263668a890db22a040228a450da62a3c0048a7f0006018c00c8a270b660f9c2f58a87011e0f14160831f1526250c498860701a641dc3428ead095647fc07540098db21b4c0748003011a0024024408d80c62a040228a450032289c53083cd15060dac547813d13da028a001c081000e029c0018a93011a1b34066408d81ca023454380a914fe2a540228a450032038451340cd80062a4c54a80a70db20332070c0eb296e3c72066c7d1150e2a140228019150203844358f69151a24c4a4c4003952a029c0728a87150a018c3668a890e7e058c0b98a83023a373c3c8879309be22d400190af14f9029e3698a8e8147000c53e40638146018c024ca8302e60122031c6d900c617ac54340638da6028c54080cd027a0114522801906d6298454786cd151227b453e8a270026153c03189671fae1314227848302de2a14053868512fa47fa0b7c5b3051616b209eca61151e01145228a81152643944358f69150e2a341dc817701d31b3454440cd8146012436686d3151e028c00483b701ca060c54340a7951e2a34804801e80130cac02280190b661b34004824d0725028e04086d901462a0c3698a8f008a29143668a89150e29fc00c8a271502038418f85b30c0e0b042d5893118722e5a051c6cd15121b4c0478a93150e29fc5478045148a006451386d91502038404dc17502de2a3414c8a94811f1b345438a8f15121b6415540458db60112040d0e502e607f2022c04505662a1a024c08d1525011631f8a8b00921bb43788a8f150201140728c93003d011600085b3008901261438a930c7e000400c804901ca16cc0038285030e0cbc53040498032289c53f8157050e2a4c0008dbd01e20e145308405277d011637686e7066a38e461980ae803300642e5808f1022026c530804514fe30cc969887500921b9c0f64049813629840228a7f00324b4c54a804903de023c04d8a61008a29fc43a8a8f102200642e58c33152601243668a890e7e1b6454081d9150e4b4c54a808103e22a12024c019013629840228a7f011e21d49698a951022172c61980af04ea29f4024867f0145012604788110032026c530804514fe4b4c43a85cb18660124057409b862a0062022c3ef0032011437386ed0de21b6c5448a8f05662a1c1558c2e808b023c00c80450dbe1b3415985f507de0eea022ca4505c6023c00c85cb1512026c54992cb019a1cac0748a8f10b621cc022408f8032172c7ad846b19ba29fc5228a61011e2a0437586e5151e2a240668a93013717d400c408f803230bc00c85cb19ba29842358a451eb629fc0478a8b01361b7c5478c71151a19fc00f8263014629f204dc01f151200642e58cdd14c23d6c53f846b148a4b2c395808f09721bdc1ae809b1062011634f8a7d144601143d88b730675023e00c85cb19ba29842358a451eb6023c53f409b8032172c66e8a6108d629147ad8a7f21ca0acc047c6d3151e1b340668a8880332a0c0b98a9321ca0a245438a8f057e006454480a7102e174c2e08a8101ca2a147c28a8b0db62a0c0b98a9321ca023c04d938914c1029e0008a8302e61b645408a9310d629fc4298289151e4394054808f14fa029c54a8a870a9e039409e42bf950605cc19c90e50662298404dc00701522a5404d8a7c85571a4440c87d105562a0439f8a7f057e289c16086db14890b062a783c513ce391215fc17315061b6c18a838a857326845068a1b1c56190c40d881f210614049e24095a6d2025215ac03928850a8e4ff89a513ea306c15c4297a4d6468caf0428f94aa3aa452b428585660b8c00086f104d6181c07285a700a6110428986e708f509ae1598a7f1a4e28444d28cc6832326ec50c819084c740cc14b414d8d121a1c6df814c84af1c8c9aa87f48403002c5b041738af600640b9857b00022a243698a811b562a3a0b9c57b0585029e15f80a6822304440b9400f801e0d920f7c20114f904de09b834c828b32145ae40098b4e16b40a2800881df181c0f740a390022e2423786cd023e03ba04cc2850131002600495530145094659d8806843b0c6c10e4239919e22e210ec1a7186d08661c392a91bc107c62a7860b26bd06b63c88b4a82df11740b7418b888e129ca5441778e5a188a0a3c2d722e105061a3847701ad04ee4f089dd137a306c0c841378a2643ac1c840fb8e5a2ada070ca87151229fc5478a27148a039418f8a8081b355444ea40d1810a0cb40e08150818b021c17e85450061025e0a28c3880cf019c338878b25ea20d450d8a19137a22dc35b85231e25019e6748d8319ce019c9428131117223d43c581991036) (q (ReplayFast.packedGroup 6 0x27d460d89fd137e27dc6258a6101fe052c83386450c9618442a1812519ee03345494125849205dc148816704160af41e08417024a1db4aae8781106d049654988371baa206a07fca8902ee0a4418880630492082c15e8271150e20144fa8c1b13fa26fc4fb8c4b14c2108c21683c110de2a4c63582a3019b40e476982dd0dae2a2a031c1771512082c124836d00c62a3c36b80cd150e431471940cd849204941cd8a7d003e05dc0058a81100a27d460d8a8b0cd2298412480ff22da08cc45a88a3019a345c541406386da002c54081771512298418e820b03d609243e881890d62018c54388050a9e27dc4fe89f51896259460d81170736594453e81810b2618ec54a915f22da433445a88b91146256c00a84c7098a0ff424c418182ee002c5408a87100a27fc4d280e51b41018e12490c502ee0db40318a88824b2a4c1b692b502ed045e7488a9281771e143ec406395261cfc8ab401b8f1620146f991731b8227f42b8856f0ae6149c30889bf03a9002e130800704161b7403180af0bea05dc148800b150e006c10586dd1516098454780631512164c0928a82803705dc148800b01ca006c0a58a871916201200dc17704c22a3c148800b000e2a5408b8a8b03020984003811700c602bc05d81770522082c00d8249062216fc0dc80dd0bea4b24100418181ca370208bc6dd041502ee10580630dba001c13085fb015d018e374820a8017082c00d817704920c440b585cf04c202ec06e800b0abe018c0c08a9510ca0a2421382b7022e4f541de41819062082c36e820b049205dc05d831104c2002c2af8063036902ee14882610416173c0c080bb152906d637480ae817702ec36e8a8a83030a44124828b030241aa05dc5ef0dd25ee2005c5cf0622082c00d824902d6037467e81430dba2a2c0da800b04160924188855f0ab200fc9b382b1152a323c10a86e9053a5ee443880ba8017173c00d84d90232163c374800b1a1d06d6105801b0b9e0c44124816b19fa050c92486dd1516127425085a516c200fc9b381db152a06d426597b910e21992130c6ef041504963348291150a16fc105801b0972298440289f713fa27fc63d8c27137e269498c90310606049432585430a3e1534185807305de098401492690fa6257422b8495193d0c2e2c3844f000e13647e18a94824b20144ff89a513ea306c4fe89bf13ee309c14883110296049406e80610b0215c40038a951ce6075465043039b82007a17ec3c911210b7e34384ab08990b6e41884070dc607b216cc217028d0b0e1398ca8857f13dc15f84fc85830c2418380f7821603da15fc217074a0d8a0bacc1b18c205d2159c8370f3a041a0dbc10f036e2e3a07bc05511f603da083c35718d62d2a073c0e7020d08fe5a589330cd62f146a384391ad905a616b9647100217ec2fc868700622dfc05281691b7e08fca37823085570d5c17941d383a620ba154ca3b02ae2c0207dcabd01f62aea153caf10e5a2bb20eac49512b2257444481d511290a66338879718150a2e105886507b60ac4144c311229e0a42143cb3902ed053633e814c84f31f6428087dc80db182c13c402780da0aa2011c023004d062e255818a8113182c04440678e5e019a142c02b0ad10a06288841e84f31e2c4714005800a10520c5c68b031509ae3c2827884c70df4ad041cb862e0b6a058c0b1039509368c28176814b00bc05242398d0e505a04ec327013907661e485b8832b201424689f5199242cc817879f0f4208e203ccb29032a076201ecb6100f10006000803c84930004b13420b8002082a118c0010461089e000949e84270004436421180020d0a0f8c00114b507be0008abe83db000444041e380022c820efc00110f907660008b2c839f00042ef41cb80022b920c8c0010df5062600086f2830f0004587418380021bf20bbc001152105d61ab8207116905ce00093e71521003e5c4800e80f301e4b05416f864629020b4c39d044e01520b1c0011586404c60f8abe829f077c56840978b4e025c2d6414d8ffe053207fc60f1c4d03de0c480f6817703fc05d413f921243fa09eca4903962aea09dcb890e3647fa09bd22904d104d63aa867f02671c8c37087210a5a513a090c68d2599047e334831727860a5c0d482cf106649a44448431193d0416953881a82071fdc34a8cf081df0214ab540e993ee27d46258c1b115620d2070c427084621bc0f140d38d721af43398494819b19a44fb8c7b17d2069c4fe89651236309c22e80cd002a0c74b4c8d450609033633489f718f62fa40d081a91a6e27f44b28c2708ba131c2808d54816b117433488051afe27dc0d481a1016902a645487311ff9029e2a69050804b093c4978977139a0e3c012810502061d342c3845d0825010e021888881471cec6e1409b8e7a0df46f0408fa87a169a046c80713ee31ec98c89fd137e278c45b8df70e5a484438387d9027e23dc283911c8103460c338831323aa46cc754406390e20ebc109842502d2102a029c249054d013e86682de809319a418982dc808b20244fa8c6105f22dea01ecae715ca34fc558401993fe26941518e731989002663a82a3039d000e90c81208003007c000800915250006040804900062a2c40c97b908022a1c024800100062a2c40c97b906be2a240228a450032289c25c804f150a16cc09b8a7f185a3d9c53e80ef0032) (ReplayFast.packedGroup 6 0x20145478073152a27d460d8187012201cc2f781ed154a17e42fd80310ee21b440f0869e812333a42fa85ef00e6024454a80e700fa032467685ef152a17d4073807d04c2457c1ab82d51696240c0f6891b122e061cac18aa503f2074c5394091952a039c03e8b01163e2c341438aa701221cdc39c880513ee27d46138917183637ec15582b30e0622a4084834b069e03f4b14407d956a235c55d8abd156e2a5c03e880513ee27d445b8c1b17a645b486688370692087c5a5900b02e1032667485f50bde01cc3958091152a061c54640b7a23a0ec2048ca9501922c0458f8287154e20144fa8c1b06ae20e441b82ab0c0e242c3ce8b0d0cd62c044fb89ff140231ec46a889f057a12942d385af0b7e024451d82a90646415420181ef016e0dcc1b881f51eed039e20782cc81930324674829e819333a454a82612c9e032497581fa819303241008aa680e717bc0f68407068a17bc0f68a950bea05e41728249034204f414680fb128a20244fa8c7518363ffc13d8b0d16161ccc39882d506ae457c45792f916f623741c1807301cd09ee07d880913ea306c4fb81cb151d05e62f785f50e5639ec09e83a105ae145c01883012c8e200415886871b7d04f61a28a95027a0684124834510122a244fa8c1b13fa278c4fb88b704922a540bc827b15762af442781a9058509ee4fa8c1b13ee09ec54381cb98f6246c0e58c2705aa0d5c8af82591696248c8059326858727d460d89fd13c627dc45b82ea84f727dc63d8b1f0cd61b743204179952a09ec53a8a7314ca29b48138d7b0e12457c8c98357012605e416141a183422b8a172c3a1105d05d6305873902ea22a214fca9511ae598a13cc5ef152a17d45708adb15c64c0c56c426b845e04da0fcc2cb06de07e46a041f1832e09240f842278f8e22a20f8cc07268d07be20192a507fd078e13c82e482ff05fc0eb41878f0a5c6209ec227027a07bc0f1818704d607c209ed0b71e8606844fb89fd13ea31ec48d89e3183604f455d8b0b14e6295cb7f81cb229a069c85e84570ff219bc5b782f6827b22dc63d878509ae1f6409e829f2a7a0bae12c828883330e8416b83c11d4a085c5458199139226c463a8be7100e066c59b42a7854e2bca0bdd27302e205ec14441a183422b82021ccc90ade12147f381e507be010a172d0c10fb903363b180cc859b33a49a341a1839a2b74534866b0492201c6bc89f713fa27d40d481a1116e278c60d8288829f1a6c6bf814e8513360c8c9878524ee04c414442bd8c822b8a15dca81151e2a348658a8285630d040858654853b0b3468042918b4e16ac255855d16c106960d280f327910a2e3c08d0285130b0c5e9428796560f1c553426d87823a940754261953e10346fd4201a12e235c41a41fba4ea2a720edc287167607ba0eacab701f61a620dcc50d2bfd06d62f68c1517c20aec3ad95b1085905060e0826d028106b61ca8ee923c23bd401f80f318d10696076941d1cbe2dfa0c0c4ed2951052ea398eef025708bca978ef503f504a615b8397045e45ea045c16b01163bd460a83971d69049601a8616801f478434281210e4213c427984ed1dea00fc9ea800e822f1e4c0d640cd97021c82031c72106c22e02005c20b00c6002c3718a8e8017002c5408177022e2a1c4fc806304920fbc5308177063a002c54080cd022e2a1c0038a95024a2a4c40289f51836464c54689ff134a27dc613854f041617d454185fb0bf2192c0948031020201ec9fd41298c2231e42a7864b18a23ec2092c177100a27d460d8c7913fe26944fb8c4b0a9e052c76988370c221e4c5fb411782ee0a44124816b00c629841888117152a24ec549880510ca27dc625903314fa0f646c88426822f0334031820b022e20dc3c586d11515045e6748176819b018c12480cd127603340058a8102ee082c0f58249150e20142a789fd13ea278c60d89f9150e0f041f7860701fe069454a40cd80162a040bb820b03d609241f780cd150e20142a789fd13ea278c60d814b01fe007a066c177100a2a4c4fb8c4b02ee0a44124816b07820c440668d9108450336124820b056e3052031c00b150205dc530829104920c445448063019a2a3c0038a95024a05ac09583c1084e108c438829315261cfc0da8805022e27f44199142822f2a4c39f8177100a0f8c4fb89f513fe152c63d8c4b1836045c10382ed05d60b941c6892d0d3622a4094812d0fee22cc8a2412b824a17bc0bb8007152a33ac0bb8ce90c0e05dc0668a8f15122a4c39f8007015e049454a8063052229841249193151a060408e861502562a14a1385bb06a229f42d385ab16c212b477a8ea6830305dc0668a8f000e2a54530800b15022a2454981b5041607ac12483ef1d9606020dac17719de40e20c0c8370f2631ac45a890b16961cfc01387df0a962de41c69156824b05dc0668a8f000e2a540058a811512298410581eb04922a1c40289f713fa27d462589e3183604940c08a9310721cfc9f290391da6184417d88a8830305dc0058a81019a2a3c5308a87100a27d460d89fd12ca153c0038a9515120c7410581eb18f2052c30885f5150611742638837002a1e4c3bb414b93f205da092c80513ea306c4fe89e30a9e0fbc4fc80ff8c22183c41987dd2d6a489c7408026819b007c544817700162a04148831100c6092410582bd04e22a1c40289ff134a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc2fd85f90ec600c41d782b70362016c2f785f5016e20144fa8c1b2daa5944005880513ea306c543861114fa2a3c5448a8314c22a2c8668090818713cc0c5844c80b71a1440087db00b608c4a3785e113c903065448a61144e2a040389136816f005c1cd85fb0bf21d8c018822f056e06c40a5407d81ca3c5a02ccf212c15013600b83ab25b900fe15d8a88802f001c00b403b85ae084416040178bea00ec00b803f009a01642f7961c80b319fc02c86e11e0213b428484e9173900fe01f8176809b17e400b803b0eae06941d2823b009a01f4636823528e6548203ec3a506ce08bc5ce404d8eae06941d28cff0bd208bc885403f952a005c37f85ef007e013403e80eb14fe0924543880913ea306c4fb891712365c641ab8c6b15161e845a58a7d120607e4530407d80fa29fa048c669101227d460d89f725c609648c0917280fb005c01d804d0bea17bc01f8249101227d460d89f71236309c54383571506024454583c914c24b8c45c8b4b1512032433482592016248c49381a900fa0a72048c757106e1e0409085fb0bf200c403183a5045e51ca026c5ef007e09244048a01113e27d460d89f7122e00ec00b87570dfe1f4435887a50d0a1c8c10b804d01d629fcb28971901220d5c4ed826f14fa13045304091953e310c536404d802e00ec3ab87a50d0a17ec031403f94fe00ec00b804d100a27dc4fa8c1b1e3a17bc2fa803b0fa200fc00b804d150603ac5438a8b14fa5c644a787570c160b1c08380910f02507490c860f0c2222544ae88b51216249c2fc83b30bf600c45448805201627f450089bf113e001452281bd166e02da002c005033e35fa05bc24103d606f40f782a508be4be2048c7fb05a60b44544847f111101363ab81a5074254a402a403f8076005c3ab85ef0f4a1a147749135283a1c8c2769219076617ec2f085e5019a018c116825304520f94186803f1b7e59840888148802f05dc546804d002e19c454586cb0075005e54a8a7f0bde024454380b7049220244fa8c1b2dc218443078a01113e27f44df889b13ee246c613804d1f9a298454580c90f2a0b1cb8c88b905b6229c5228d6d20de248c1c08fa303460a6c167820312e2030c00b40b794fe024440289f518365b8440285ef01222a1c307804d00761a443e8881913ee22dc545879523aa5c641e081d904da0b5c15f89d3042e17ec2fc8709006209043a9409180761b2c026c04d02ed01b62b9857113fa26fc4fb8c7b115247ac4ab8fc117d20012026ca9500da0134b71407d88ae49a2026ca7f151201b422c8fcd100a2a342f789ff134a3b3c4fa8c1b13fa25944fb8c2718f6013401d85f50cd63c740b48a610daa2a041828d7f03ca0ba48b9404d80761f442fa8805151a27fc4d28ecf13ee309c4fa8cc9183631ec3358835040e0d5c542879b29fa40644938f4b009a05d47278d3702ae0514324406d8bea1164307861100da396403e8ab115762adc55c8795100a37cc4fb89fd13ea22dc4df8c1b2a06561c13b8c59198a08fc1a4821f2016249a03ec06d08b2184430785f500fa09240488a891012280444f89f5183627f44df89f7016e2a2c0608a60816f2024500889f13ee5444b1580b7162902461248ae115ba2b7c0cb81f114d2512c1a2880713ee27f460f8c7b116e26fc1e487c7006e04fc11f407d80da1164308860f2c66307c54683c9151609b45448805042e27dc4fe88b7137e08fa036ca7f151201b422c86110c1e01f40488fcd151a092440489f5183620dc1e488b5049220244fb891b184e31ec53080c91aa6089a048c5ef0bea05a4b8e407d88b218443078833151a00ec03e86d703b501f63ce8f8f0bea2a0c4048a01113e27fc4d289f7184e31ec335803b0fa225dc6a98091115201f497c855307fe117412d40918e72468c34d406d8bde039201dc177007617bc0f68a950bea024402c8bff023601b455a8a65080e2a5c1da92f304be05b2036c5ef03da00ec04880e70f020164124880713ea306c0368a9481cf1d745ff811b0cfe1c8c39082551cf102d605a880513fa26fc64d89f5183619a4308860f106e006c13b82cb198903261bc9326818319a46f9891b184e31ec12c8837058e3164805811f264e3d2c81e40b78f421e7c308883304b207cc14b8922812329fc6748a8f1f9a20144fb8a89152a1164048824903962982048c03b0bde07b49c4407da5f2192a039cff5174d01b66fd840714f900ee0bb880513ea306c01d85ef152a01ccabf81ed080e5c6201dc80500e639642f78a952afe17d44fb89fd13ea31ec45b89bf183601b45588abb157a2adc07d8ab903aa01f4bb78bd3247a213c01d86b9068a05f4121822080db27d460d8a9500e655fc6fd8a8f00da061c552406d8bde2a54039957f151e01b42c98a8713ea306c6fd8091151a27d460d89fd137e27dc41b8d8306ae0b548af8b4b112a24cc4ae91610a9e024c5848db90b2a03046714093916e31ec05b8d4c812301cc54a957f0bea2b8456e81cd296606640d0406d8bea17bc54a8073151e27fc4d289f5183627f44f18c752afe09e4048806d106e4bac04982a707ea1f62036caf116162c543058ecf00d9024eabf89f5183637ec4fe89bf13c627dc45b8c7b1cb2320404992eb292652f415386b925820a22048c9f5183637ec4fe89e313ee22dc57f8afb01f20a34049817a80e7) (ReplayFast.packedGroup 6 0x5400c880513ea306c78b8607150e182c5428191002e0ca41d580570066023c2d780bf0bb60c3a00cc01b002e00441d5800525ba0704a2e80d10ffe08dc03088050ee22a0c4fb86af184e01ea00ac01b002e00440258329075600142f7875d0cfe0e8c00c880513ee27fc61389a519fe13a40e18191089e1424688844116860c3c393941100c22a3c0b0858701c22b6c10d801480330e8c00b83ab0cfe1d7496e86d103823a8490c8237212a14245a194a9170a14fca654011951e002c603804d08b217bc021869f0022001400b83ef00162a34404919313fa26fc522801923061b3c545404d802e0fbc2f7804308b2002c40489fd13c627d460d801113fe26940268a8d2326016c34f847d13ea306c4fe89e31ef2006202dc023149501366c18da1159d010e00286e908b207ac008800b000a005c1f7880913fa27d44f18c1b0da23c5c540802320d9004654780050086002c00d85ef00225852021c75d002e33fc2fc80368023005c19986e9016e005c3ae8d070cfe202436889fd12ca2a04543854f0022010c67f81bf056e06c4b6292628023004410783dd098d010e00b83af075a106caec84ed20063a1c10a401b951e00142f7801b1e6217d440489f713fa27d461389e3137e306c0218073150e016c78b8a8322be184403e804d2afe29f483690cd148a422c45a8a2715162a348378155201601bc054405b802e0eac0f3805b05ae10441b2810b23ae33fa026c05700660132039c0430f1e0012021c5ef00363cc440489f51836010c78a80e508b217d400d8f31101227d460d80431e2a183c30880732afe2a0c5308f31101227f44df89f7184e40c49b58a8b151a29142b88faf2a0501ce2fa801b0bde1a7c002805714fa2e24255804d8d9e073c04b4043803617bc34f8017000a1d7467f85f914fa00de33f812b09e20a1200dc005002e006c1d5804d28ba48641d181192471006e2f7801b0016001440489f518361b44060401b803611640218037001620244fa8c1b13fa278c0f58005002e0fbc60e80ff0a9e1ba454040438016432201fc47d01fd00de3688004803700143688c5f000a17d433f875d0bde425437481cf0a1252a4390853f0a7a1acc2d4401595b22b143058da0800b2a3c5448017000a00dc025801b0156116401f85f5100a27dc4fe89f518f6309c4b28c1b22be29f45418a81219a45b422e854f116a131c451801503ee400201fc459002e001401b804b0036201c4fb89f513fe309c60d89a50bea457c53e8a83150243348b6845d0a9e22d476685870c96040406740378bde006c005880713ee27d460d891b150e17d453e8a6115063f84866916d22be096449183770352393200dca8f00362a22011c54f01fd006e00d8005002e008c01f804b06520b5c7ed974919f2066c0309273159e2b8401b8d7e807f3cfc4fb8c7b007d008e00d8005002e0ccc011804b05ae3f6cba4880519f2066c54189f700c249cc63d8acf029e00de3fb81e48047006c1a2800b100e17d45418a8d018e298200dca89016e00142f7801707de2a1c0118a610bea17ec00d8a8315161e2c05a8dc08047005c1cd90fd1fb61d8ca5f814700aa3bd40db94731ddd006e3b180170d0a3ba42fc812b006100165448a8f006e001400d8f310bde201c4fb89f518362a1c8af8a8d14fa464c8e68092800b2a3c54485ef003600dcb0a8f31100e27dc4fa89ff18f6306c66489a514fa2a1c51390cd22da457c45a88b91696256c2fa8a83000a03940e38a8529fa037c6e08043245e033c03940059e62201c4fa8c1b22be45b486688b912b62d2c5138a4513fa26fc4f189f7184e31ec2c9808d15161e2c3348c23193600147ea8023201601bc7ba408d8d0a200490c84f30956060c16f84d3012d00de547808d006e006c798801715122a3440389f719d222dc8c9878507820b645e9408d951e006c79f89f718f600dc544803f951a5d6c53040378bea00dc00d85f5100a27dc6138a89150629845138a4500e258a410e4037802e0e6c16b93890bf617e4018822f27d20154208820c80372a3c2f7803f006e02342fa880513ea306c4fe89bf097207ac36e8a870c1e18445418a7d219a22e447a8a8915161e2c33492a102fe006a046c091100900de00b8037064e17d405b805a806f00fc2f785f5001620244fa8c1b006e2a1c5448a6115062a3c36e8f170016005c1f7957f1cb202b40468a8a818f27dc63d872d0f8e0b0a056c01707de2c2c05a8b14806f17bc2fa800b016e00fc54386ff101227d460d89f71236309c06386110c1e2a0c36e80c9151e43345308037115e3f8446e903101c500de2f7800b2ca22a1c064860f0c2220244fa8c1b13ee005c1f790cd14c200dc48480ad151202d454540ad922e246c419878b015a0d4c584837704b2088a064c01707de2a845538a6315461e2c05a40c780162024048c9f5183600fc36e96d480b7005c1d582d7197203dc67c403f8bea20144fb8c7b007e17bc40289f51836016c0488a8f2db21e043c580c7297a5b52063c017064e0eac34280c7283a17ec90c96770199024602d85f50312005c34280c7087e2004061921880b717bc2fa880513fe26944fa8c1b13ee309c63d80b700b62a3c0488a7d2db24334543915f05461f4c45a91f10c962bb45188153019d0306b6c96d510664bf2048c0c11505016e2f780170bea)) (q (ReplayFast.packedGroup 6 0x12662590ab22da0122000c007000102063958dc280f3059443c85650c5216dc3324037900e370c69e89fd13ea0dfc4df8c1b04660c62000c0790d9605dc54a8a6100022d8c00a4001951601e40008081006e1b8c051c34507de028a01bc7550bda00dc60a40a3901227d460d89fd137e02da040c08102ed025e64088370466546a040ca6101ba005203bc0891565000600086cb00f1016e8aa8808800305dc04080010f5e025a000ca8700b6038404080010d3e005403b8a7c8103038402d80790d221f441f78081163a2ba404b8b0714f6297cac5880905fe27dc4fe89ff1b8634f4613889b137e2694127836d05ce039459280a32186460c12e8b791f823f14486829481032a1c00a805b01c21a7c541880913ea306c4fe89bf13ee312c63a83ef00f21a443e88dc3103e0db407380bf14e2290c15c80810c0e02b453940bf93ee312c40f836d049e27fc4d286911da603941f780be81cf20244fb8c4b103e370c12789f5183627fc4d28e730546309c4fe89bf11361a7c5238ca714c6020476992130a064a9c2bf85870fee01c41788ff91f6103963e886ff2426140406f864280ef20244ff89a513ea306c4fb8c4b184e01e434887d11b860a8c40f8e73049e01dc5388a6525260b1c17a88b52426231428192a70afe161c0ab90b480ef27dc625881f06da093c4fa8c1b13fe269473982a3184e22dc1a28d2707d20b9c55c80891566039477095870ce21e5403b40e593fe26944fb8c270fa21bfc90980430a02140c11d86430b0e181c03080710bd228ac2798b8907d900060008a6881bf181c05640bf93ee312c40f89f5183627fc4d28e730546309c45b82e715162a34338879523aa01de8618077198a15c44b582731a8d02b6021807b8bd213cc2788b89170d016e02d817680ef3b4c0e280de80b72a54070869f00b629f403c8807015e27d460d8077002a27d460d96e1151a2a2c4fb8c4b038a27d460d89fd137e19c43ca91d50d6e2984a818ed3039209dc81e4077826a1e0441a88370c0e0f040218c410275016e54a8077101227d460d83ef01c21a7c03c80bf00b6039c056405b81c21a7c03b80e5150e01e41f78809017e27d43e880e71826016c53593771dc5016e40489f513fa26fc02d89f718963b4c4ff89a513ea332460d89fd113652f45668aef162a29541038fa9039203a44548b7900f646f40968d57121a19242cf819d097a07fa02dcc1b01e202045678af1091a016c3059127032903c652b9099149d039e3aa85f3006e01ca072c6e100f102fe4fa8c1b2d822a8c54e8839040e32ac3708a9900b6331203bca9501c21a7c40383ef14fa01dc4fe89f5137e306c54580b7951a020452240ad815a02fc75480b681c7026c0518b7881c31b8c03c40df839222a206ecd4f101101e600d8176800b001403c40d5800a08f2000c0050001034e00281588173001405c40cf800a03c2035c00500d502c600280b0819b001406a40c9800a2152063c0051c3102fe00294c0816f001459140af800a077a056c0051635025e0028b3081270014302407780ee010ca5240778be6010c13f40738bee00c200dca89000e003c00d8065800a02ba00dc00f1516006c0398a95000a201c4fa8c1b13fa26fc4fb8c4b18f619a40328a7914da29940488357012d019600a804d100e31d4032918b1569019640389f7189619a463d809113ea306c4fe89bf00920d5c53f401b802a024c5308a95100e27dc819866918f6312c04889ff134a27d460d89fd137e246c039801b0af6536c18992bd150e3b4c02488ad1162224c4548611237a232447a895b121220e47548225025a02dc2c980bf00ca29f482e807703ae3cbc737932108763d1424a40778b26201c4fa8c1b10720f042bd905d008617cc0eb93d51cde0d9421d87ff015a230a032c7fb043a019403b40bf80e6201c00789f718f619a4625809129b627d460d89fd137e0c4c95e8a871da6012430891bd115a23d44ff89a50fa2249c14e80bf03d605fc7378487067d02fe164801b10720f04b2880bf008617cc12240bf9e5e453414740b793fe26943e88649217e362c5424065834e06146048065086a221205ac04306ca23ec77a946f18a502b66408b3f0f0201042798729031e17a2054c80713ea306c4fe89bf257a27dca6d866918f6312c0488a01113e025c8de83cb29c62ddc0f7409786aa0122049c00f151502463a5881d04961a6a007c0071512003c6e98014801f2a3c36b800e811b5b0478e400f800a003c530808d1652334c55e408d800a003c03981df002a370c03ec72b1e5e1a143d287230e421b542968b8b04ad003e5308015151e20244fb9033001d01ee6648c1b064a143a007c80913ee312c40d872b1e5e003c53e40738bd6006a037d09d01a500d601a922703c5006e0bb8a8300162a24530880913ee309c625891b002a40e40378073003501be40489f70ff21fec03740738fee19bc039400f8f4a003a039c66d1e962dbc08182f680df31ec6138c4b04b2249c81c8ed3059e447c34e858280b71854675812d1b1501361c68d3c808703b476e81a48037202c4fb8259100a27dc625903918f60bfc9c088a91f8245cc167911f119649a200cc80913ea332460d83250089005e27982de802b2a4c002c0171a1205dc003800480230ca40b3808301b9001654a8005003600442f780170096) (ReplayFast.packedGroup 6 0x475441b8781026a4c74016c375157500ae55183751571003600a8a9514fa0034015802d0bd6201c4fb89f51896306c5428a8300de04540278a8e80832a3c5458067151900b6015800d101227d460d80c080570004012800d14fa201c4fb89f51896306c0208a85009217ac54190ab0ade0454034867f00a61d54016802b014217348fe405380021da402d80010cfe014c40080310592070c0d540698ade0be40378a8d00d2026c3ce804480f3000423b846f0d5a5b3a034c8371eea026c54640418002003440389f518360094b6c878115161e5454680378cfe1d54013d41d288d004e1be88a92426098c179400d8002201c4fa8c1b13fa26fc4f189f7189629f4012800d00265b545458a8f04661e2c0338c23214e42b485790ab151a2de47ba867f187e146418992770fba19cc33a872b05262214a5484f309da01045f082051829004e40389f514fa164c006863f0026306c4fe89bf12ca009437186e1151629145408233004e289c0348a8d0be200da034c7950532025a01bc0010ed2164c03c803109d2113c23c8b4320421e049e4848b19020474448402780d200dc546400d8026201c53e8025004e024403d800d1b861cac041400d800200340dd962c8107000433f802b23f901ee888807b010502464fb8c4b150e03340918a8e80f70004888809308e617340294079a22201e2029c02f0cfe44449a4402795160124009802514fa1b8c3e8880713fe26944fa8c1b13fa226c1f78233150201ec51380270cfe02443aa807900560284357819b148a2a1c79682a31ce6014c6e140a18a12028423c40918ed2020e03c809280f700040248013004a29f419480270cfe1d5403c80930056020c1fb912b28164862013c80713ea306c11989f718962a1c855802680f30004017867f09da4e4402dc00d1a221732024c6e10049009e8b692e31696038c54640138bd62a2c01280270092201c53e83ef0d22016c03c8a271502004c0918a868027004c580407993fa278ca3c8001064e07040a880872222050202dc049004e0fbc34887d10dc6289c5408a870027201c4fa8c1b046627f444d916d25c62d2c45a88ed12162914009907d03a2016c1be8d3c80b7006c0d781fe8093000419485b507a500d63c58034804f000423a84430be602040624025802a2a2454a8a8b004a19a440389f713fa27d463d8c4b137e306c048831314fa2a1403790ab05b9009600a802514fa0dd453f402595122a545458025004e12ec53e8a83151e18fc40389f729b6370c79789f513fa259425d804900d2289c0388669150211746bf8a45033e473c02d84c280e3000443c8f2f064e06d2034c00110f20ca40da40498002187479788790b6e159403c866500d210740da402587de2a2454a8a8b101227d460d89fd137e27dc6258c7b004e19a40488049004901a63958f2f27921fd202dcfd312ed009600d880713fe26944fa8c1b13fa26fc4fb8c4b184e03545518a9b153e2a843e892bd10364b8c69e8e47004a0a8c45a40278bd6009c00a404d93ee27d460d89fd137e2a245458c4b21120122013ca7d152a009c544404980922a1a013c80713ee312c84489f5183627f44df8a8700922a2a011d3c70c89006e171800182ee000453f801514c20e1400082491a79003e16a8a7e80170e5c76c400182ee001c00a800b14c22a54007804d016e016c000880713ee312c85289f51992306c4fe89e3184e09d400d8023150a2a0453e8a450bd653f45419291064a02fc17f8019022e22a4913883700d201c41e0872b2e8a3054079802f04f9003e530800f009a008c40489f7184e2a1451385eb1a762a0a007ca61152a02dc00d800f004607ac1f78001206e20244fb89fd13ea312c4f18c1b14fa429405f807b121a009c038d60701762a32026c00b14c2008c05385eb016e164c54a80230c7e20244fb8c4b07de2a0c05f880913ea306c4fb8c4b1da623940ae8995206627fc46a8a2700e202cc02680dd025e31ac30b40a794c2008c00d880713ee038481980a71559038600080230036003c2dd9675095631fc5b086d104ea24fc53e40a78c3a16ec148404d91ca201c4ff88d513ea306c0ae8c8119d602cc096811680470054003800b14c220240118a9513ee27f44fa89ff1896278c60d89a500b602dc5438a451502153c7bc804d0c22368202dc01b0d9e003a011c00b14c22a54404801b001e008c05b404da14a3b4c014d15f169642b45bc402393ee312c85289ff134a27d460d89fd13c640cc00d8a8714fa3b4c8af86dd1502153c0f583ef1b96368430880231696464c5bc80291519006e00a800b003500d63a387d9048e207200dca611516001c54a80b7100e016c00d8c23068a18fc1f7804d13ea306c4fb8c4b214a27f44df89e3017e1e2c41a8131126a029c1e882772d5a00d206ec0a7017f42948568ed316f1029e0988935132a04941e8408b8632380203dc333011501be30a83cf107100a627b93d510361cac28081290c8600c430380ed00f5006e00a801b000e2a545438a61041602dc545878b1dc6082c403878b184627dc4fe89f513fe320462589e3137e306c4d286110c1e3b4c85280a720e600a4913827712ba01ba00dc00700362a1a01fca8301122a1200dc001152a0fbc005801b03d61ba45478a8b101227d460d89fd13c6308c01f8dc0816f2a3c000c00b0001))) (q (q (ReplayFast.packedGroup 6 0x84c0004077a4660002039cea1000101c6634800080df0214000406b96b20002034c3090001019e16b800080c70e74000405f872a000202ec1c30001013e0e08000809b06cc000403f865a0002016c007002a00b454a402f800202bc16b867f008636dc099813728de4d72016c02f0d9600fc001802f0dc6005c055804f009a18fc2f5880513ea306c53f8053151a00b48ea8a8a80a7380c000405195de01442b78324805b20144fb89fd137e312c4fa83cb00a20a0c190802c80a3306c5778adf162a15bc63082f50e7a444a016c3cb079220144fb8a01113e27f44df8c4b13ea0144949802d158e54545788c8105322242028cac515b2541ca7b8cbe809f000c01f802f0dc6005c59d880713ea306c026804f106e1e04b1b867f0731013e31f8b3b100e27d460d89fd137e164c00183c11516013c54696e114fe2a0414c813105f9013e00082d700860efa026c017005e1b8c59d88071402227c4fa8c1b13ee312c057804d18d620dc3c081352b0e0abcbbc835724f20bd4546404d9676201c4ff89a513ea306c4fb8c4b14fe0f241e59293150e370c7398d3d116a093c1f98105115100b608a802d0031012e00b8a7e807f1b8401740359676008420c403380ee2ad2017c015002e2a5408680218006006c00ec5310001006e000880513ea306c001804305ae4adc02a88fb18d20f0463683eb106e17a40a187810e3e13cc38b804900c5005e000801700060e5416b80cb06521f54184802f060e06344004017802a2a240f480150002000c003974900a620144fb8c4b184e04e40008003072a010c0088b59003a0f0406f8cea802300041ca82d70169000e003800280130db48ab4003800600240088b3a8027006c05c832301a5004600b8009152a004c54796131515002600180331e62000401f80350066004c0018311015629f454a80150096013c5478009150620144fb89f51896306c0088a85022a0132008c00102d6053401085bb0022036c2f6800117c200c40e18307011e0e7c31290dd1a920ab42118265222206e2004c015152a0fbc543880513ee27d407a8008809f000401980130096064201fc033000600fc798404d80de013a01fc001002600cc0258182800b2a54063806b0192182c0448004806b00cc0018f3100060c440198035004200fc000816b0b8900fe00a801300ce201201ac00102be0142019c01500262a3c01986d1058900ce0f583ef0026005454a8a8b100a27dc4fe89f51896278c60d96d514fa42ac1198a8f0f1600d4856883716f23afc61f87dc804f000427885f10bda009c2f440178da2004c17080148027000c00980170dae2cea00bc001000600fc798801702d621e454a8015062200ca024c07f0001005e00986cb0002000c01f8a87002a3cc40098311029a02ac54a83ef100a27dc0048c4b0c0e04e43d2805d002d00fe36b80138026099c00a401b82de2b0a009c0150002006c009887900060c447988a9502d600cea8c827108560db45f083c10501006e371801300e23472009c7d10066006c34880031e6220144fb8c4b150e27fc4d28a9501560fbc53e89f5183645b48558a8b04664b8c7d881050025006e00d8a7c802727dc4fa8c1b189642ac8b680090c1e206c009881e806729f4371801b900a013454a40178bd2043c792400993ea306c004400d8f3a20da001c015000e000c00686d1007e201c500889f002e03ac03d4017800e201c4fb8c4b103600fcb03803f000600340348a8f0e8a1d1c69e801706fe006c01f8a8f152a017c40389f51836433454180191509006e000861d00ae00cc00d92190b5e13cc35940198ade006200dc001006616ecb3a40178002201c4fb8c2700be0fbc001800d1536006c0248057089e005c90c4069800e00fc034405f807e000c6e19607000217cc02f843300f1017e00084e900e5006e00d8a9b00be2a7202dc3c12685012600d880713ee309c69e8f410b0d00fe00686cb000734a409c800300b5009e085809c80070204046880713ee0034625803f1b4e000c006808d00921e9434287210e4643a404c86c880070004006804900061e9434280270e16005ca2340278002009c006403f800e02bc03e881a80070204046800d000e000c2f5803e810302040008083001a021c04687a50d0a1c84391941d09da52fc90c8be1061a01845418d991509023636b800c810f1e9436b8b3300021a142f98723283a52fc90c8be3010e0824abb408380060032013c685004d000e00087a50d0a3c14001823909e61b5c04c8bd080f7033c12640699012019e4ff89a513ea306c4fb8c4b152a29f45438a8f054639cc0274049801a0124367805b951e123c6e1405380960002024c6d5001900fe40489f5183600fc4fb8c4b015e003402980491585014e40489f5183627dc625800d1e3a049c024c07d24f900fe0468aac806f202454a803f150d0036003800c8057000404285c920d100962148b00801b005454a8a8b004a0034075816318460dd45534025952a2a2c015800d004a0a2c01b8000805b22bc9e982188057201c4fa8c1b13fa26fc4fb88b71896309c015863f00920034029802d2df6184c3ca86711aba475430a9347086e09dc44a81c528fe25cc18c84e10e0d014e006880713fa27d44df8c1b2df6417c016c02d154901262f5802b952a003401580eb015e009440389f51836) (ReplayFast.packedGroup 5 0x2c745208b07158625ec3348d9502ae5244949806d0c964a1c28f90be8023001401a400f8006001400780670be6010c03b8055297e01e2007c00b0006019c77f805f0012010c00e80ad011e0162005c01100050016003800b1e5e001400c400b80ca000c002801d00362a52002c10d00060094004800f00260fbc033880513ea306c01480052f8a30540138ef5001500a6001805f008602b4035860700b5004e009810c804b0f5411a80888027000c0088064801f004c0078019801205cc6e14013802e000a007c00f0fa200ea007c0071e5e07ac0048003001e2c5c5868193002e004c0548abc802f019c2f98082801f000c03f93be8013005400b802b1676370c0198025005a005c015825113ee280444f8c4b1676000c00380290c7e02ac39587450e8e002456183c32b364a4c15085ed2e8a224c03b811d01e6239c038815b1c25002600b80250bd600ac59d825100662a0c3a389f7184e27d460d8c4b001251fc00780188057001c01c8033007a2a5400488050ade455c4fb89f5184e312c60d8cc9022a459485683250056012a004c009150900f60fe8024807300a4368848f006500a60508029007900ae16a8112805300ac00b802904a22cec00380330e8e2a5400489f7184e27d460d8c4b002e00b4b6a8a83150a51fc30a856f001e0112015c029013a00b40158190806700b45474029813a1cac004802d0006019c01f808d009e1ba4043809100fa1abc030844f08da1424402808513ee27f491b8c27137e0dec8db8582801300e400b80330072000c01480670012026201cc003002e0094014872b0b76019c003861d0bda305403b808700ba036403d8269017a00e411585a90d5e11040424029804a16ec001861d05220272012c0a5004a005c0038a950da200a2012c0251a3900f600b80339676370a012c02d000e2a54001806f014a019c3958931004a029c34280f3006618cc04f8505087e17a406184ed00ee024c11d803c806701bc01680b1100a005c01983f1150901be0378003010217cc2fb807b00ba00c2040c017005a025c59d8003100e27dc625806f014a020407980a71035020604093be812f000c03392b7012d029e3959745126100a659d8028814b028400b8b3b000e2a54014c80713ea306c4fb8c4b002e00b453f8a87151e0a8c94182d5252600a2050c09d0006019c95b8098813b00b401dc00700c9000601d8000813706b400040998196000204bc0ef0001024615a8000811f5094000408d81a2000201cc039000102260a38000810f1f5400040859b7e000202ac0550001020e06b800081030294000407fa9a2000203ed2e1000101ee1ad800080f3)) (q (ReplayFast.packedGroup 4 0x55c10c800e8023003454a8a8b0006000403980a2801b0004029800280170f240064005982a018c033804306d23052000c015000e0024008880513ee312c002800b2ab20db400c8003002e0002002c80513ee312c40d8019002600240058211012a001400180670e56029c8f080f31a7a0db41348edf045e01a4ad685e88027001440289f71896004a00cc80513ee312c09c880513ee312c40d8003000a006400b8009001600440b980670e56029c8f080f31a7a0db41348edf06ca08bc2f48143182a13b42798049012500663428067009a07749bd4017800a20144fb8c4b0272004e00194710135004600980090022004c00180170031004e00280031a3a1a14033872b013617cc2fb807704d600c2005c0130016006679780188027002c010801e8017043440289f5183600a2002c0070016001400480119e621062005c00b00c9003e08280228017000c0218013003600140048095100e27dc63d89ff134a27d466489fd137e226c6258c27001e002c0088ae914be2c4c58e8a41160e2b0c57c94a71b324a4c334807521a652446bb8457008e47b200dc0030012003c005800507de017c01280ad2f8a3cc401b400b8006010c0058013982a018c11780548017002c0028009012a201c4fb89ff134a312c2c9800f0fa200445748a5f1626) (q (ReplayFast.packedGroup 3 0x4002800300ce015a002c0050016010400580052b36370a005ca95000a201c4fa8c1b0002000cb6a8607151e003400583c118462a2a006c67f09da1d7c4458180801701dc0339570800b00440078005001a2a5440389f70af627d46648c1b189629fc0288a8d100e27d460d800b13ee312c94989fd137e19c48ea83130796005a002c011000200140098a94802f22d412e8dc28027201c4fa8c1b13ee312c53f9293151a002c54589f5183627f44df808b13ed001600187550cfe36dc0218005005e51bc2f4850b00ed003e54180110bd62a5453f8a871516002440389ff1402227c4d289f5183627dc6258a27058e) (ReplayFast.packedGroup 0 0x177000e00540028001000600240b94003800600240398f30800b))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h91 h105 h110 h116 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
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
  have u109 := (R (R (R Z4068 u27 27) u45 45) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z976 u52 52),Z3864,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1611 u64 64),(R u110 Z2372 110)⟩,⟨⟨Z457,Z3315,Z457,Z457⟩,⟨(R u71 Z1144 71),(R (R Z4065 u27 27) u91 91),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1745 u66 66),(R u121 Z2522 121)⟩,⟨⟨(R u6 Z644 6),Z3517,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1307,Z4143,Z1307,Z1307⟩,(R u6 Z1921 6),Z2701⟩,⟨⟨(R u1 Z809 1),Z3707,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1492,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2806⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1025 u5 5),Z3886,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1632,(R u109 Z2411 109)⟩,⟨⟨Z513,Z3341,Z513,Z513⟩,⟨Z1181,Z4083,Z1181,Z1181⟩,Z1777,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z691 7),Z3569,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1393,Z4159,Z1393,Z1393⟩,(R u7 Z1968 7),(R Z2747 u125 125)⟩,⟨⟨Z854,Z3760,Z854,Z854⟩,Z1514,(R Z2196 u59 59),Z2824⟩⟩,⟨⟨⟨Z368,Z3245,Z368,Z368⟩,⟨Z1057,Z4031,Z1057,Z1057⟩,(R u65 Z1670 65),Z2444⟩,⟨⟨Z558,Z3408,Z558,Z558⟩,⟨(R Z1212 u72 72),Z4100,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R (R Z1820 u44 44) u52 52),(R u116 Z2623 116)⟩,⟨⟨(R u71 Z727 71),Z3617,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1425 u91 91),Z2005,Z2765⟩,⟨⟨Z886,Z3791,Z886,Z886⟩,Z1534,Z2259,Z2849⟩⟩,⟨⟨⟨Z421,Z3298,Z421,Z421⟩,⟨(R u70 Z1102 70),(R (R Z4048 u27 27) u91 91),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1715 u2 2),(R u110 Z2477 110)⟩,⟨⟨Z583,Z3460,Z583,Z583⟩,⟨(R Z1263 u91 91),Z4118,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R (R Z1874 u5 5) u45 45),(R u116 Z2685 116)⟩,⟨⟨Z771,Z3653,Z771,Z771⟩,Z1471,Z2049,Z2786⟩,⟨⟨Z937,Z3828,Z937,Z937⟩,Z1576,(R u110 (R u109 Z2304 109) 110),(R u116 Z2886 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z987 116),Z3874,(R u116 Z987 116),(R u116 Z987 116)⟩,Z1616,Z2387⟩,⟨⟨(R Z468 u66 66),Z3319,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1152 71),(R (R Z4070 u27 27) u91 91),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1751,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z661 70),Z3524,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1318 u122 122),Z4147,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1938 70),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3713,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,(R u110 Z2154 110),Z2810⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3199,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1034,Z4018,Z1034,Z1034⟩,Z1637,Z2415⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3372,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R Z1189 u8 8),Z4087,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1784,(R u116 Z2579 116)⟩,⟨⟨(R u7 Z700 7),Z3593,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1413,Z4163,Z1413,Z1413⟩,(R u7 Z1977 7),(R Z2752 u125 125)⟩,⟨⟨Z863,Z3764,Z863,Z863⟩,Z1519,(R Z2218 u105 105),Z2835⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z3258 u123 123) u125 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z4035,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1682 65),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z566,Z3415,Z566,Z566⟩,⟨Z1216,Z4105,Z1216,Z1216⟩,(R u116 Z1828 116),(R Z2646 u123 123)⟩,⟨⟨Z735,Z3623,Z735,Z735⟩,Z1439,Z2022,Z2770⟩,⟨⟨(R Z895 u66 66),Z3805,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1543,Z2264,Z2855⟩⟩,⟨⟨⟨Z428,Z3302,Z428,Z428⟩,⟨(R u7 Z1113 7),Z4052,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1722,(R u57 Z2490 57)⟩,⟨⟨(R u109 Z610 109),Z3477,(R u109 Z610 109),(R u109 Z610 109)⟩,⟨Z1277,Z4122,Z1277,Z1277⟩,(R u109 Z1883 109),(R u116 Z2689 116)⟩,⟨⟨Z781,Z3660,Z781,Z781⟩,(R Z1479 u125 125),(R Z2060 u72 72),Z2791⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3833,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1584,(R (R u109 (R Z2328 u105 105) 109) u125 125),(R u116 Z2896 116)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u116 Z3096 116),Z141,Z141⟩,⟨(R u116 Z995 116),Z3878,(R u116 Z995 116),(R u116 Z995 116)⟩,Z1620,Z2392⟩,⟨⟨Z474,Z3324,Z474,Z474⟩,⟨Z1158,(R (R Z4074 u27 27) u91 91),Z1158,Z1158⟩,Z1760,Z2541⟩,⟨⟨(R u70 Z670 70),Z3550,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1375,Z4151,Z1375,Z1375⟩,(R u110 (R u70 Z1946 70) 110),(R Z2726 u61 61)⟩,⟨⟨(R u65 Z832 65),Z3721,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1505,(R (R Z2167 u105 105) u122 122),Z2814⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3211,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1041,Z4022,Z1041,Z1041⟩,(R u1 Z1644 1),(R u109 Z2420 109)⟩,⟨⟨Z538,Z3378,Z538,Z538⟩,⟨Z1194,Z4091,Z1194,Z1194⟩,(R Z1795 u67 67),Z2594⟩,⟨⟨(R u7 Z706 7),Z3602,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1417,Z4167,Z1417,Z1417⟩,(R u71 Z1993 71),Z2756⟩,⟨⟨Z872,Z3778,Z872,Z872⟩,Z1525,Z2251,Z2839⟩⟩,⟨⟨⟨Z391,(R (R Z3263 u123 123) u125 125),Z391,Z391⟩,⟨(R u70 Z1086 70),Z4040,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1695,(R u110 Z2465 110)⟩,⟨⟨Z571,Z3427,Z571,Z571⟩,⟨(R u57 Z1234 57),Z4109,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u116 Z1837 116),(R u116 Z2677 116)⟩,⟨⟨Z751,Z3635,Z751,Z751⟩,(R Z1453 u61 61),(R Z2033 u8 8),Z2778⟩,⟨⟨Z902,Z3813,Z902,Z902⟩,(R Z1555 u27 27),Z2268,Z2859⟩⟩,⟨⟨⟨Z437,Z3306,Z437,Z437⟩,⟨(R u7 Z1122 7),Z4057,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1730,(R u57 Z2499 57)⟩,⟨⟨(R u109 Z619 109),Z3496,(R u109 Z619 109),(R u109 Z619 109)⟩,⟨Z1286,Z4127,Z1286,Z1286⟩,(R u109 Z1892 109),(R u116 Z2693 116)⟩,⟨⟨(R Z789 u72 72),Z3668,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1483,(R u57 Z2072 57),Z2796⟩,⟨⟨Z956,Z3840,Z956,Z956⟩,Z1588,(R u110 (R u109 Z2359 109) 110),(R u116 Z2903 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3158,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1009,Z3882,Z1009,Z1009⟩,Z1626,(R Z2406 u45 45)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3333,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1172,Z4078,Z1172,Z1172⟩,(R Z1772 u3 3),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3563,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1389,Z4155,Z1389,Z1389⟩,Z1958,Z2738⟩,⟨⟨Z840,Z3756,Z840,Z840⟩,Z1510,(R (R Z2191 u44 44) u59 59),Z2819⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4027,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),Z2425⟩,⟨⟨(R Z553 u44 44),Z3385,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1202,Z4096,Z1202,Z1202⟩,Z1799,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z720 71),Z3611,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,(R u71 Z2000 71),Z2760⟩,⟨⟨Z878,Z3784,Z878,Z878⟩,Z1530,Z2255,Z2844⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3294,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4044,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1704,(R u110 Z2473 110)⟩,⟨⟨Z577,Z3443,Z577,Z577⟩,⟨(R u121 Z1251 121),Z4113,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1847,(R u116 Z2681 116)⟩,⟨⟨(R Z760 u8 8),Z3644,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1460,Z2042,Z2782⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3823,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1564,Z2272,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z448,Z3310,Z448,Z448⟩,⟨(R u7 Z1129 7),Z4061,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1741 u66 66),(R u57 Z2506 57)⟩,⟨⟨Z633,Z3509,Z633,Z633⟩,⟨(R Z1294 u58 58),Z4131,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1909 6),(R u116 Z2697 116)⟩,⟨⟨(R u1 Z798 1),Z3690,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,(R Z2086 u45 45),Z2802⟩,⟨⟨Z972,Z3860,Z972,Z972⟩,Z1595,(R u110 (R u109 Z2363 109) 110),(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3052,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z977 u52 52),Z3866,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1612 u64 64),(R u110 Z2374 110)⟩,⟨⟨Z459,Z3316,Z459,Z459⟩,⟨(R u71 Z1146 71),(R (R Z4066 u27 27) u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z647 6),Z3519,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1309,Z4144,Z1309,Z1309⟩,(R u6 Z1924 6),Z2704⟩,⟨⟨(R u1 Z811 1),Z3708,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,(R (R Z2141 u44 44) u58 58),Z2807⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),Z4015,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,(R u109 Z2412 109)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3351,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R Z1184 u8 8),Z4084,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1778,(R u116 Z2570 116)⟩,⟨⟨(R u7 Z694 7),Z3570,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1394,Z4160,Z1394,Z1394⟩,(R u7 Z1971 7),(R Z2748 u125 125)⟩,⟨⟨Z856,Z3761,Z856,Z856⟩,Z1516,Z2201,Z2829⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3246,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4032,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z559,Z3410,Z559,Z559⟩,⟨(R Z1213 u72 72),Z4101,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R (R Z1823 u44 44) u52 52),(R u116 Z2626 116)⟩,⟨⟨(R u71 Z729 71),Z3618,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1426 u91 91),Z2011,Z2766⟩,⟨⟨Z889,Z3792,Z889,Z889⟩,Z1536,Z2261,Z2850⟩⟩,⟨⟨⟨Z424,Z3299,Z424,Z424⟩,⟨(R u70 Z1103 70),Z4049,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1716 u2 2),Z2480⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3469,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1269,Z4119,Z1269,Z1269⟩,(R (R Z1876 u5 5) u45 45),(R u116 Z2686 116)⟩,⟨⟨Z772,Z3654,Z772,Z772⟩,(R Z1476 u125 125),Z2051,Z2787⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3829,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1581 u91 91),(R u110 (R u109 Z2306 109) 110),(R u116 Z2890 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z990 116),Z3875,(R u116 Z990 116),(R u116 Z990 116)⟩,Z1617,Z2388⟩,⟨⟨(R Z469 u66 66),Z3320,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1153 71),(R (R Z4071 u27 27) u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1752,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z664 70),Z3545,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1319 u122 122),Z4148,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u110 (R u70 Z1940 70) 110),Z2723⟩,⟨⟨(R u65 Z826 65),Z3716,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1499,(R u110 Z2156 110),Z2811⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u110 Z3200 110),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z4019,Z1035,Z1035⟩,Z1638,Z2416⟩,⟨⟨Z527,Z3373,Z527,Z527⟩,⟨Z1190,Z4088,Z1190,Z1190⟩,Z1786,(R u116 Z2580 116)⟩,⟨⟨(R u7 Z701 7),Z3595,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1414,Z4164,Z1414,Z1414⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨(R Z866 u2 2),Z3767,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1520,(R (R Z2219 u105 105) u123 123),Z2836⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3259 u123 123) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4036,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1685 65),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z567,Z3417,Z567,Z567⟩,⟨(R u57 Z1223 57),Z4106,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u116 Z1831 116),(R u116 Z2674 116)⟩,⟨⟨Z739,Z3629,Z739,Z739⟩,(R Z1450 u61 61),Z2023,Z2771⟩,⟨⟨(R Z896 u66 66),Z3806,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1544,Z2265,Z2856⟩⟩,⟨⟨⟨Z431,Z3303,Z431,Z431⟩,⟨(R u7 Z1116 7),Z4053,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,(R u57 Z2493 57)⟩,⟨⟨(R u109 Z613 109),Z3488,(R u109 Z613 109),(R u109 Z613 109)⟩,⟨Z1280,Z4124,Z1280,Z1280⟩,Z1884,(R u116 Z2690 116)⟩,⟨⟨Z784,Z3661,Z784,Z784⟩,(R Z1480 u125 125),(R Z2061 u72 72),Z2792⟩,⟨⟨Z951,Z3835,Z951,Z951⟩,(R Z1585 u91 91),(R u110 (R u109 Z2356 109) 110),(R u116 Z2897 116)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3097,Z161,Z161⟩,⟨(R u116 Z997 116),Z3879,(R u116 Z997 116),(R u116 Z997 116)⟩,Z1621,Z2399⟩,⟨⟨Z478,Z3327,Z478,Z478⟩,⟨Z1163,(R (R Z4075 u27 27) u91 91),Z1163,Z1163⟩,Z1763,Z2547⟩,⟨⟨(R u70 Z673 70),Z3553,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1386,Z4152,Z1386,Z1386⟩,(R u110 (R u70 Z1949 70) 110),Z2729⟩,⟨⟨(R u65 Z834 65),Z3722,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1506,Z2170,Z2815⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3231,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z4024,Z1043,Z1043⟩,(R u1 Z1647 1),(R u109 Z2421 109)⟩,⟨⟨(R Z550 u44 44),Z3380,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1196,Z4092,Z1196,Z1196⟩,(R Z1796 u67 67),Z2606⟩,⟨⟨Z709,Z3606,Z709,Z709⟩,Z1418,(R u71 Z1994 71),Z2757⟩,⟨⟨Z873,Z3780,Z873,Z873⟩,Z1526,Z2252,Z2840⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3291,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4041,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1696,Z2470⟩,⟨⟨Z574,Z3434,Z574,Z574⟩,⟨(R u57 Z1235 57),Z4110,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u116 Z1839 116),(R u116 Z2678 116)⟩,⟨⟨Z752,Z3639,Z752,Z752⟩,(R Z1454 u61 61),(R Z2034 u8 8),Z2779⟩,⟨⟨Z905,Z3816,Z905,Z905⟩,(R Z1560 u27 27),Z2269,Z2862⟩⟩,⟨⟨⟨Z440,Z3307,Z440,Z440⟩,⟨(R u7 Z1124 7),Z4058,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1731,(R u57 Z2502 57)⟩,⟨⟨(R u109 Z622 109),Z3498,(R u109 Z622 109),(R u109 Z622 109)⟩,⟨(R Z1291 u58 58),Z4128,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u109 Z1895 109),(R u116 Z2694 116)⟩,⟨⟨(R Z791 u72 72),Z3670,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1484,(R u57 Z2074 57),Z2797⟩,⟨⟨Z962,Z3854,Z962,Z962⟩,Z1590,(R u110 (R u109 Z2360 109) 110),(R u116 Z2904 116)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z187,Z187⟩,⟨Z1013,Z3883,Z1013,Z1013⟩,Z1628,(R Z2408 u45 45)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3335,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1174,Z4079,Z1174,Z1174⟩,Z1773,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3564,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1390,Z4156,Z1390,Z1390⟩,(R u7 Z1962 7),Z2739⟩,⟨⟨Z845,Z3757,Z845,Z845⟩,Z1511,(R (R Z2193 u44 44) u59 59),Z2820⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3235 u61 61) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z4028,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1655 1),Z2427⟩,⟨⟨Z554,Z3386,Z554,Z554⟩,⟨Z1204,Z4097,Z1204,Z1204⟩,Z1800,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3613,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1422 u91 91),(R u71 Z2002 71),Z2761⟩,⟨⟨Z880,Z3786,Z880,Z880⟩,Z1531,Z2256,Z2845⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3295,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1097 70),Z4045,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1705,(R u110 Z2474 110)⟩,⟨⟨Z578,Z3445,Z578,Z578⟩,⟨(R u121 Z1252 121),Z4115,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1852,(R u116 Z2682 116)⟩,⟨⟨(R Z761 u8 8),Z3645,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1465,Z2043,Z2783⟩,⟨⟨Z925,Z3824,Z925,Z925⟩,Z1569,Z2273,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z450,Z3311,Z450,Z450⟩,⟨(R u7 Z1130 7),Z4062,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1742 u66 66),Z2511⟩,⟨⟨(R u6 Z635 6),Z3510,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1295 u58 58),Z4140,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1912 6),(R u116 Z2698 116)⟩,⟨⟨(R u1 Z800 1),Z3696,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,Z2117,Z2803⟩,⟨⟨(R Z973 u52 52),Z3861,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1599,(R u110 (R u109 Z2365 109) 110),(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 Z981 116),Z3868,(R u116 Z981 116),(R u116 Z981 116)⟩,(R Z1613 u64 64),(R u110 Z2381 110)⟩,⟨⟨Z463,Z3317,Z463,Z463⟩,⟨(R u71 Z1148 71),(R (R Z4067 u27 27) u91 91),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1748,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z650 6),Z3521,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1312,Z4145,Z1312,Z1312⟩,(R Z1926 u46 46),Z2713⟩,⟨⟨Z814,Z3710,Z814,Z814⟩,Z1494,(R (R Z2142 u46 46) u58 58),Z2808⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1028 u5 5),Z4016,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1635,Z2413⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3352,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R Z1186 u8 8),Z4085,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1780,(R u116 Z2571 116)⟩,⟨⟨(R u7 Z695 7),Z3589,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1395,Z4161,Z1395,Z1395⟩,(R u7 Z1973 7),(R Z2750 u125 125)⟩,⟨⟨Z858,Z3762,Z858,Z858⟩,Z1517,Z2214,Z2833⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3247,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),(R (R Z4033 u27 27) u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1676 65),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z563,Z3412,Z563,Z563⟩,⟨(R Z1214 u72 72),Z4102,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R (R Z1824 u44 44) u52 52),(R u116 Z2630 116)⟩,⟨⟨(R u71 Z730 71),Z3619,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,Z2016,Z2767⟩,⟨⟨(R Z892 u66 66),Z3801,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1537,Z2262,Z2853⟩⟩,⟨⟨⟨Z425,Z3300,Z425,Z425⟩,⟨Z1105,Z4050,Z1105,Z1105⟩,Z1720,Z2486⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3470,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨Z1270,Z4120,Z1270,Z1270⟩,Z1879,(R u116 Z2687 116)⟩,⟨⟨Z775,Z3656,Z775,Z775⟩,(R Z1477 u125 125),Z2054,Z2788⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3830,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1582 u91 91),(R u110 (R u109 Z2311 109) 110),(R u116 Z2891 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z992 116),Z3876,(R u116 Z992 116),(R u116 Z992 116)⟩,Z1618,Z2389⟩,⟨⟨(R Z472 u66 66),Z3321,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1155 71),(R (R Z4072 u27 27) u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1754,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z667 70),Z3546,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1320 u122 122),Z4149,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1941 70),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z828 65),Z3718,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1500,Z2158,Z2812⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u110 Z3204 110),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z4020,Z1037,Z1037⟩,Z1639,Z2418⟩,⟨⟨Z528,Z3375,Z528,Z528⟩,⟨Z1191,Z4089,Z1191,Z1191⟩,Z1789,(R u116 Z2583 116)⟩,⟨⟨(R u7 Z703 7),Z3596,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1415,Z4165,Z1415,Z1415⟩,(R u71 Z1988 71),Z2754⟩,⟨⟨(R Z868 u2 2),Z3775,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1522,(R (R Z2220 u105 105) u123 123),Z2837⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z3260 u123 123) u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1076 6),Z4037,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1687 u105 105),(R u110 Z2463 110)⟩,⟨⟨Z568,Z3424,Z568,Z568⟩,⟨(R u57 Z1225 57),Z4107,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u116 Z1833 116),(R u116 Z2675 116)⟩,⟨⟨Z746,Z3632,Z746,Z746⟩,(R Z1451 u61 61),Z2025,Z2776⟩,⟨⟨(R Z897 u66 66),Z3810,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1549,Z2266,Z2857⟩⟩,⟨⟨⟨Z433,Z3304,Z433,Z433⟩,⟨(R u7 Z1118 7),Z4055,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨(R u109 Z616 109),Z3489,(R u109 Z616 109),(R u109 Z616 109)⟩,⟨Z1281,Z4125,Z1281,Z1281⟩,(R u109 Z1886 109),(R u116 Z2691 116)⟩,⟨⟨(R Z786 u72 72),Z3663,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1481,(R Z2063 u72 72),Z2793⟩,⟨⟨Z952,Z3837,Z952,Z952⟩,(R Z1586 u91 91),(R u110 (R u109 Z2357 109) 110),(R u116 Z2898 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u116 Z3098 116),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z998,Z3880,Z998,Z998⟩,Z1622,Z2401⟩,⟨⟨Z481,Z3328,Z481,Z481⟩,⟨Z1168,(R (R Z4076 u27 27) u91 91),Z1168,Z1168⟩,(R Z1768 u3 3),Z2551⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3555,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨Z1387,Z4153,Z1387,Z1387⟩,(R u70 Z1950 70),Z2732⟩,⟨⟨(R u65 Z835 65),Z3752,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1508,Z2181,Z2817⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1045,Z4025,Z1045,Z1045⟩,(R u1 Z1649 1),(R u109 Z2422 109)⟩,⟨⟨(R Z551 u44 44),Z3382,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1198,Z4094,Z1198,Z1198⟩,(R Z1797 u67 67),Z2613⟩,⟨⟨(R u71 Z714 71),Z3608,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,(R u71 Z1997 71),Z2758⟩,⟨⟨Z875,Z3782,Z875,Z875⟩,Z1528,Z2253,Z2841⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3292,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4042,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1698,Z2471⟩,⟨⟨Z575,Z3437,Z575,Z575⟩,⟨(R Z1237 u27 27),Z4111,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u116 Z1841 116),(R u116 Z2679 116)⟩,⟨⟨Z755,Z3641,Z755,Z755⟩,Z1455,(R Z2035 u8 8),Z2780⟩,⟨⟨Z911,Z3817,Z911,Z911⟩,Z1562,Z2270,Z2863⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3308,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1126 7),Z4059,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1733,(R u57 Z2503 57)⟩,⟨⟨(R u109 Z625 109),Z3501,(R u109 Z625 109),(R u109 Z625 109)⟩,⟨(R Z1292 u58 58),Z4129,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1901 u69 69),(R u116 Z2695 116)⟩,⟨⟨Z792,Z3672,Z792,Z792⟩,Z1485,(R u57 Z2078 57),Z2800⟩,⟨⟨Z963,Z3858,Z963,Z963⟩,Z1592,(R u110 (R u109 Z2361 109) 110),Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1019,Z3884,Z1019,Z1019⟩,Z1630,(R u109 Z2409 109)⟩,⟨⟨Z504,Z3337,Z504,Z504⟩,⟨Z1176,Z4080,Z1176,Z1176⟩,Z1774,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z686,Z3566,Z686,Z686⟩,⟨Z1391,Z4157,Z1391,Z1391⟩,(R u7 Z1965 7),Z2742⟩,⟨⟨Z847,Z3758,Z847,Z847⟩,Z1512,(R (R Z2194 u44 44) u59 59),Z2821⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3236 u59 59) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z4029,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1656 1),Z2433⟩,⟨⟨Z556,Z3388,Z556,Z556⟩,⟨Z1207,Z4098,Z1207,Z1207⟩,Z1806,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z723 71),Z3615,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1423 u91 91),(R u71 Z2003 71),Z2762⟩,⟨⟨Z882,Z3787,Z882,Z882⟩,Z1532,Z2257,Z2846⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3296,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z4046,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1707,(R u110 Z2475 110)⟩,⟨⟨Z579,Z3446,Z579,Z579⟩,⟨(R u121 Z1260 121),Z4116,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1853,(R u116 Z2683 116)⟩,⟨⟨(R Z763 u8 8),Z3651,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1466,Z2045,Z2784⟩,⟨⟨Z928,Z3826,Z928,Z928⟩,Z1570,Z2274,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z451,Z3313,Z451,Z451⟩,⟨(R u71 Z1139 71),(R (R Z4063 u27 27) u91 91),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1743 u66 66),(R u121 Z2516 121)⟩,⟨⟨(R u6 Z638 6),Z3512,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1298,Z4141,Z1298,Z1298⟩,(R u6 Z1915 6),(R u116 Z2699 116)⟩,⟨⟨(R u1 Z804 1),Z3697,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,Z2126,Z2804⟩,⟨⟨(R Z974 u52 52),Z3862,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1609 u64 64),(R u110 Z2369 110),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u116 Z986 116),Z3873,(R u116 Z986 116),(R u116 Z986 116)⟩,Z1614,Z2382⟩,⟨⟨Z466,Z3318,Z466,Z466⟩,⟨(R u71 Z1150 71),(R (R Z4069 u27 27) u91 91),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1749,(R u121 Z2528 121)⟩,⟨⟨(R Z656 u46 46),Z3522,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R Z1317 u122 122),Z4146,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1935 70),(R Z2721 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3712,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2809⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u110 Z3198 110),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,(R (R Z4017 u27 27) u91 91),Z1032,Z1032⟩,Z1636,Z2414⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3353,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R Z1187 u8 8),Z4086,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1783,Z2573⟩,⟨⟨(R u7 Z697 7),Z3591,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1412,Z4162,Z1412,Z1412⟩,(R u7 Z1976 7),(R Z2751 u125 125)⟩,⟨⟨Z860,Z3763,Z860,Z860⟩,Z1518,(R (R Z2217 u105 105) u123 123),Z2834⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3257,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z4034,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z564,Z3413,Z564,Z564⟩,⟨(R Z1215 u72 72),Z4103,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R (R Z1825 u44 44) u52 52),Z2632⟩,⟨⟨(R u71 Z732 71),Z3620,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,Z2019,Z2768⟩,⟨⟨(R Z894 u66 66),Z3803,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1538,Z2263,Z2854⟩⟩,⟨⟨⟨Z427,Z3301,Z427,Z427⟩,⟨Z1110,Z4051,Z1110,Z1110⟩,Z1721,Z2488⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3472,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨Z1275,Z4121,Z1275,Z1275⟩,(R u109 Z1880 109),(R u116 Z2688 116)⟩,⟨⟨Z777,Z3658,Z777,Z777⟩,(R Z1478 u125 125),(R Z2059 u72 72),Z2790⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3831,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1583 u91 91),(R u109 Z2317 109),(R u116 Z2892 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u116 Z3095 116),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u116 Z993 116),Z3877,(R u116 Z993 116),(R u116 Z993 116)⟩,Z1619,Z2390⟩,⟨⟨(R Z473 u66 66),Z3323,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1156 71),(R (R Z4073 u27 27) u91 91),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1757,Z2537⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3548,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨(R Z1321 u122 122),Z4150,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1944 70),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z830 65),Z3719,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1502,(R u110 Z2161 110),Z2813⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3206 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,Z4021,Z1039,Z1039⟩,Z1640,(R u109 Z2419 109)⟩,⟨⟨Z529,Z3376,Z529,Z529⟩,⟨Z1193,Z4090,Z1193,Z1193⟩,(R Z1794 u67 67),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3598,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1416,Z4166,Z1416,Z1416⟩,(R u71 Z1991 71),Z2755⟩,⟨⟨(R Z870 u2 2),Z3776,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1523,(R (R Z2222 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨(R u1 Z383 1),(R Z3261 u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z4038,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,(R u110 Z2464 110)⟩,⟨⟨Z570,Z3425,Z570,Z570⟩,⟨(R u57 Z1226 57),Z4108,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u116 Z1835 116),(R u116 Z2676 116)⟩,⟨⟨Z749,Z3633,Z749,Z749⟩,(R Z1452 u61 61),Z2028,Z2777⟩,⟨⟨Z898,Z3811,Z898,Z898⟩,Z1550,Z2267,Z2858⟩⟩,⟨⟨⟨Z434,Z3305,Z434,Z434⟩,⟨(R u7 Z1120 7),Z4056,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨Z618,Z3491,Z618,Z618⟩,⟨Z1283,Z4126,Z1283,Z1283⟩,(R u109 Z1889 109),(R u116 Z2692 116)⟩,⟨⟨(R Z787 u72 72),Z3665,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1482,(R u57 Z2067 57),Z2794⟩,⟨⟨Z953,Z3839,Z953,Z953⟩,Z1587,(R u110 (R u109 Z2358 109) 110),(R u116 Z2902 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z3101 u122 122) u123 123),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1004,Z3881,Z1004,Z1004⟩,Z1623,(R Z2404 u45 45)⟩,⟨⟨Z487,Z3331,Z487,Z487⟩,⟨Z1170,Z4077,Z1170,Z1170⟩,(R Z1769 u3 3),Z2560⟩,⟨⟨(R u70 Z676 70),Z3557,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1388,Z4154,Z1388,Z1388⟩,(R u110 (R u70 Z1951 70) 110),Z2736⟩,⟨⟨(R u65 Z837 65),Z3754,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1509,Z2188,Z2818⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1048,Z4026,Z1048,Z1048⟩,(R u1 Z1650 1),(R u109 Z2424 109)⟩,⟨⟨(R Z552 u44 44),Z3384,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1200,Z4095,Z1200,Z1200⟩,(R Z1798 u67 67),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z717 71),Z3610,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1420,(R u71 Z1999 71),Z2759⟩,⟨⟨Z876,Z3783,Z876,Z876⟩,Z1529,Z2254,Z2843⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3293,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4043,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1701,(R u110 Z2472 110)⟩,⟨⟨Z576,Z3441,Z576,Z576⟩,⟨(R u121 Z1249 121),Z4112,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u116 Z1845 116),(R u116 Z2680 116)⟩,⟨⟨Z758,Z3642,Z758,Z758⟩,Z1457,Z2040,Z2781⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3818,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1563,Z2271,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3309,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1127 7),Z4060,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1736,(R u57 Z2505 57)⟩,⟨⟨(R Z627 u69 69),Z3505,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1293 u58 58),Z4130,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1905,(R u116 Z2696 116)⟩,⟨⟨(R u1 Z795 1),Z3689,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R u57 Z2080 57),Z2801⟩,⟨⟨Z965,Z3859,Z965,Z965⟩,Z1593,(R u110 (R u109 Z2362 109) 110),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1022,Z3885,Z1022,Z1022⟩,Z1631,(R u109 Z2410 109)⟩,⟨⟨Z507,Z3339,Z507,Z507⟩,⟨Z1178,Z4082,Z1178,Z1178⟩,Z1775,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3568,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1392,Z4158,Z1392,Z1392⟩,(R u7 Z1967 7),Z2745⟩,⟨⟨Z849,Z3759,Z849,Z849⟩,Z1513,(R (R Z2195 u44 44) u59 59),Z2823⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z3237 u59 59) u61 61),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1056 u69 69),Z4030,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1661,Z2435⟩,⟨⟨Z557,Z3390,Z557,Z557⟩,⟨(R Z1210 u72 72),Z4099,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1812,(R u116 Z2621 116)⟩,⟨⟨(R u71 Z726 71),Z3616,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1424 u91 91),(R u71 Z2004 71),Z2764⟩,⟨⟨Z884,Z3789,Z884,Z884⟩,Z1533,Z2258,Z2847⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3297,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1100 70),Z4047,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1710,(R u110 Z2476 110)⟩,⟨⟨Z580,Z3454,Z580,Z580⟩,⟨(R u121 Z1261 121),Z4117,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1858,(R u116 Z2684 116)⟩,⟨⟨Z768,Z3652,Z768,Z768⟩,Z1468,Z2048,Z2785⟩,⟨⟨Z931,Z3827,Z931,Z931⟩,Z1575,Z2275,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z453,Z3314,Z453,Z453⟩,⟨(R u71 Z1142 71),(R (R Z4064 u27 27) u91 91),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1744 u66 66),(R u121 Z2519 121)⟩,⟨⟨(R u6 Z641 6),Z3515,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1301,Z4142,Z1301,Z1301⟩,(R u6 Z1918 6),Z2700⟩,⟨⟨(R u1 Z806 1),Z3703,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2805⟩,⟨⟨(R Z975 u52 52),Z3863,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1610 u64 64),(R u110 Z2371 110),(R u121 Z2943 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
