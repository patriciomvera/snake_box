import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s1834853 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 3178841) (lf 1335443) (lf 1335443)) (lf 3959857203) (lf 1053962173398221003) (lf 1071983720075411622)) (node (node (lf 1261056277933662230) (lf 1785946) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 12416639129) (lf 14698569923) (lf 9298240007368016167084)) (node (node (lf 123705863954589) (lf 128655746220096) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244535) (lf 122610245001371) (lf 7852433461)) (node (lf 1044936280432214152) (lf 125907840311491) (lf 12986944727638820388896) (lf 3162395))) (node (node (node (lf 10403094675) (lf 3457381) (lf 10403094675) (lf 10403094675)) (lf 1387172460663054386) (lf 6376005711) (lf 16175145189)) (node (node (lf 155037179559963) (lf 125354526933016) (lf 155037179559963) (lf 155037179559963)) (lf 33539064487979) (lf 120960574849172) (lf 132507192090855)) (node (node (lf 12013854883) (lf 126458065109076) (lf 12013854883) (lf 12013854883)) (lf 105015911309487) (lf 123709890977949) (lf 14020088509751603462204)) (node (lf 1053937981860438178) (lf 113812943986883) (lf 6913040483) (lf 3424565))) (node (node (node (lf 117110136316053) (lf 3359091) (lf 117110136316053) (lf 117110136316053)) (lf 34638307680279) (lf 16040714439) (lf 130307900334283)) (node (node (lf 14832345243) (lf 131953475846196) (lf 14832345243) (lf 14832345243)) (lf 855787295844155546) (lf 122060220711062) (lf 13577312605488510992432)) (node (node (lf 1368103) (lf 138553095848026) (lf 1368103) (lf 1368103)) (lf 11806208975238779502624) (lf 9298167940976811278492) (lf 17249050865)) (node (lf 4228259887) (lf 12101532535098593321030) (lf 1603340847951945826) (lf 3277119))) (node (node (node (lf 118208171548823) (lf 3539325) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552530070) (lf 1008921229322191048) (lf 132507057873125)) (node (node (lf 14966595743) (lf 116560715481146) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 51133398212635) (lf 958563)) (node (lf 15637733541) (lf 9445602264933595480224) (lf 123710025162959) (lf 3547567)) (node (lf 16040583343) (lf 1044949476249747592) (lf 1892455) (lf 3293515)))) (node (node (node (node (lf 13490135177) (lf 3178845) (lf 13490135177) (lf 13490135177)) (lf 12148170915) (lf 14832738507) (lf 62129454243913)) (node (node (lf 84122774184073) (lf 1917034) (lf 84122774184073) (lf 84122774184073)) (lf 106115288703129) (lf 12544308438262711230546) (lf 9298240007367613317292)) (node (node (lf 123708011454621) (lf 117661166649416) (lf 123708011454621) (lf 123708011454621)) (lf 4362592303) (lf 999920078253801626) (lf 2097336)) (node (lf 163834346553387) (lf 125908377215173) (lf 123710025113761) (lf 3178785))) (node (node (node (lf 12013723795) (lf 3457383) (lf 12013723795) (lf 12013723795)) (lf 103916265447589) (lf 6375989319) (lf 15638241481)) (node (node (lf 120407060603027) (lf 138548666662936) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559987) (lf 52232641470487) (lf 132507192058031)) (node (node (lf 8338730055520019054755) (lf 119861129461846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 864796144299262110) (lf 139103053766861) (lf 139104127525053)) (node (lf 12684992683) (lf 127007486189767) (lf 15772459235) (lf 3359031))) (node (node (node (lf 954862087250813074) (lf 3506547) (lf 954862087250813074) (lf 954862087250813074)) (lf 11437260579666835947542) (lf 62128917192783) (lf 131407411765419)) (node (node (lf 12684861589) (lf 109963377180726) (lf 12684861589) (lf 12684861589)) (lf 35738222026805) (lf 48934106603545) (lf 141303419363561)) (node (node (lf 15503515811) (lf 131956428636256) (lf 15503515811) (lf 15503515811)) (lf 141300197744829) (lf 6510338139) (lf 17248952545)) (node (lf 7449468967) (lf 12101532535098593321030) (lf 128108474425541) (lf 3440961))) (node (node (node (lf 118209782145171) (lf 3441023) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 1080987069898653896) (lf 139104127639781)) (node (node (lf 12819095703) (lf 125356808634426) (lf 12819095703) (lf 12819095703)) (lf 139101174472885) (lf 12765570287955625000986) (lf 811059)) (node (lf 15637733513) (lf 13624713411) (lf 1008928926708973774) (lf 3244303)) (node (lf 11879702701) (lf 181426532761675) (lf 13208364209916567371814) (lf 3375445)))) (node (node (node (node (lf 1679533) (lf 3440993) (lf 1679533) (lf 1679533)) (lf 12282388627) (lf 15906513101) (lf 128108608659657)) (node (node (lf 101715094446217) (lf 100065759117336) (lf 101715094446217) (lf 101715094446217)) (lf 12416622745) (lf 1531287651155091538) (lf 7584211047)) (node (node (lf 1008911880453079196) (lf 126457259802696) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4228309039) (lf 53332555817045) (lf 2072701)) (node (lf 102815948431523) (lf 1026937276696404162) (lf 141302345375905) (lf 3260711))) (node (node (node (lf 7748434236364146507923) (lf 3441003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846777897163571364) (lf 14027448523) (lf 1925227)) (node (node (lf 120409073901723) (lf 109963242962996) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648923) (lf 12617996333166656798742) (lf 1080995317913796782)) (node (node (lf 99517413499043) (lf 128657222615126) (lf 99517413499043) (lf 99517413499043)) (lf 35738356260913) (lf 123709890928797) (lf 139104060407996)) (node (lf 15906250925) (lf 127008023044291) (lf 15504007363) (lf 3506487))) (node (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957911) (lf 123709085573325) (lf 1071986469458493610)) (node (node (lf 2214846491) (lf 123157516910646) (lf 2214846491) (lf 2214846491)) (lf 1423205656064114740) (lf 53332287332425) (lf 132507057856689)) (node (node (lf 100617059360931) (lf 131956697071716) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744801) (lf 52232909938767) (lf 3187075)) (node (lf 11879702695) (lf 110514274869385) (lf 130307766132901) (lf 3227975))) (node (node (node (lf 963870386017198226) (lf 1245208) (lf 963870386017198226) (lf 963870386017198226)) (lf 35737953542169) (lf 6107619411) (lf 139104127639725)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 122610379350227) (lf 1859763)) (node (lf 15637717129) (lf 14161600707) (lf 1843297) (lf 3227927)) (node (lf 132504104607919) (lf 129206375243971) (lf 131407277777095) (lf 3490133)))) (node (node (node (node (lf 1695903) (lf 3539297) (lf 1695903) (lf 1695903)) (lf 1482805) (lf 8707854109071898132676) (lf 16175145191)) (node (node (lf 828750302635262088) (lf 116558433779736) (lf 828750302635262088) (lf 828750302635262088)) (lf 1531963) (lf 120960574963908) (lf 7449960551)) (node (node (lf 11476967587) (lf 117661971955796) (lf 11476967587) (lf 11476967587)) (lf 106115691405487) (lf 1567305453124927572) (lf 1711436585663037500)) (node (lf 129204361715875) (lf 56630687899719) (lf 9445746397716005126304) (lf 3326251))) (node (node (node (lf 117108525670547) (lf 3408241) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163456660) (lf 13893198023) (lf 13355938164705535475754)) (node (node (lf 981886983818403986) (lf 123157382692916) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015911211163) (lf 122609976533143) (lf 62129856946257)) (node (node (lf 15369347237) (lf 125358956118106) (lf 15369347237) (lf 15369347237)) (lf 35738222010417) (lf 139103053717661) (lf 25636356158)) (node (lf 8707709976289488486564) (lf 1035945575462789314) (lf 8634112179769926238370) (lf 3391803))) (node (node (node (lf 1252047979033116695) (lf 3416479) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 105015642841239) (lf 132506252353743) (lf 62129722712165)) (node (node (lf 6375858207) (lf 131953610063926) (lf 6375858207) (lf 6375858207)) (lf 139101174472891) (lf 12691792317210438565912) (lf 8892402629997261095088)) (node (node (lf 1035927981531652258) (lf 138553901154406) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 141300197728417) (lf 6376054815) (lf 3416479)) (node (lf 12819226795) (lf 128106595131529) (lf 1062977070778040484) (lf 3424585))) (node (node (node (lf 31338296188951) (lf 1572928) (lf 31338296188951) (lf 31338296188951)) (lf 101717107974297) (lf 14295916691) (lf 139104396091565)) (node (node (lf 1297089471455674392) (lf 119859653066816) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 9298023808194401632412) (lf 121510733439131) (lf 8389566549)) (node (lf 1044936280432230564) (lf 8338874188302428700867) (lf 12986944728738600517712) (lf 3424537)) (node (lf 16174817457) (lf 129207314800843) (lf 1071984270166999238) (lf 3424599))))) (node (node (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (lf 3959873587) (lf 1053962173263995074) (lf 1908841)) (node (node (lf 10330573028833030774806) (lf 1835104) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1515703) (lf 14698569875) (lf 8855504637150434525356)) (node (node (lf 106113677910169) (lf 131954281152576) (lf 106113677910169) (lf 106113677910169)) (lf 4362592315) (lf 120410684874907) (lf 17248886969)) (node (lf 1400875) (lf 125908377182403) (lf 141302345490653) (lf 3195163))) (node (node (node (lf 12013707411) (lf 3359079) (lf 12013707411) (lf 12013707411)) (lf 1387172460931489842) (lf 7449747535) (lf 132506789388489)) (node (node (lf 102815008792731) (lf 126454038577176) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455804051498) (lf 1761367) (lf 132507192090831)) (node (node (lf 15235080355) (lf 128657088397396) (lf 15235080355) (lf 15235080355)) (lf 105015911309471) (lf 121510733455565) (lf 141304224653533)) (node (lf 1053944579064422562) (lf 118210990497987) (lf 7181475939) (lf 3473717))) (node (node (node (lf 117110136348821) (lf 3391859) (lf 117110136348821) (lf 117110136348821)) (lf 30239992635415) (lf 16040845519) (lf 130307900334251)) (node (node (lf 10805813397) (lf 138550545711156) (lf 10805813397) (lf 10805813397)) (lf 846779546229620890) (lf 999917328870719638) (lf 13577312605488242360368)) (node (node (lf 161631833538599) (lf 125359358771296) (lf 161631833538599) (lf 161631833538599)) (lf 11806208975238511067168) (lf 9298167940976408625308) (lf 17249050849)) (node (lf 7449485359) (lf 1477229061658452038) (lf 1603345245998456930) (lf 3350935))) (node (node (node (lf 118209782161559) (lf 3359103) (lf 118209782161559) (lf 118209782161559)) (lf 828762948696850582) (lf 1080978823360118984) (lf 139104396091627)) (node (node (lf 10671579287) (lf 117660227125306) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 52232909905947) (lf 958547)) (node (lf 12416589991) (lf 9445602264933327044768) (lf 123710025162911) (lf 3383707)) (node (lf 8781505959783715651750) (lf 1044949476249731208) (lf 61029808365639) (lf 3342667)))) (node (node (node (node (lf 13423018121) (lf 3318163) (lf 13423018121) (lf 13423018121)) (lf 12148170899) (lf 15906480331) (lf 62129454227529)) (node (node (lf 101715094462613) (lf 1966192) (lf 101715094462613) (lf 101715094462613)) (lf 12953526453) (lf 1531274456747122770) (lf 1957999)) (node (node (lf 123708011454617) (lf 119860189937736) (lf 123708011454617) (lf 123708011454617)) (lf 4362592287) (lf 990912328639266970) (lf 1900728)) (node (lf 96218878664867) (lf 125908377247941) (lf 141302345490593) (lf 3277089))) (node (node (node (lf 14161207443) (lf 3506535) (lf 14161207443) (lf 14161207443)) (lf 103916265447573) (lf 7449731143) (lf 16175145161)) (node (node (lf 120409073885339) (lf 100067638165556) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559979) (lf 12617996333166656897094) (lf 131407411994831)) (node (node (lf 11611185315) (lf 123159664394326) (lf 11611185315) (lf 11611185315)) (lf 864796144030826654) (lf 139103053766813) (lf 140754468831452)) (node (lf 15906218155) (lf 127008023060679) (lf 15369789635) (lf 3408183))) (node (node (node (lf 954862087519248530) (lf 3539315) (lf 954862087519248530) (lf 954862087519248530)) (lf 11437233557518980268054) (lf 62128917192777) (lf 129207851638955)) (node (node (lf 14832345237) (lf 116560447045686) (lf 14832345237) (lf 14832345237)) (lf 68723839311931) (lf 53332287348809) (lf 141303419363537)) (node (node (lf 12282355879) (lf 138553498501216) (lf 12282355879) (lf 12282355879)) (lf 106115691389105) (lf 6510338135) (lf 17248952513)) (node (lf 7449600047) (lf 1477237858288402505) (lf 130307497681093) (lf 3506497))) (node (node (node (lf 118209782210711) (lf 3473791) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558581) (lf 1728595) (lf 130307900350669)) (node (node (lf 14966579351) (lf 126456320278586) (lf 14966579351) (lf 14966579351)) (lf 139101174472877) (lf 12765570287955624935450) (lf 679987)) (node (lf 15637815461) (lf 14161584323) (lf 1008928926708973726) (lf 3260687)) (node (lf 106114751783085) (lf 113813212455107) (lf 13208337187768711561254) (lf 3391829)))) (node (node (node (node (lf 13691617436) (lf 3473761) (lf 13691617436) (lf 13691617436)) (lf 12550824099) (lf 14832738501) (lf 15638257893)) (node (node (lf 828750302635278484) (lf 102264782405656) (lf 828750302635278484) (lf 828750302635278484)) (lf 1581241) (lf 1531287651155116117) (lf 62129856897071)) (node (node (lf 1008911880453079192) (lf 128656283091016) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 4228309023) (lf 68725987057755) (lf 68727329366109)) (node (lf 129204227498147) (lf 1026937276964839618) (lf 1153045214564942032) (lf 3195179))) (node (node (node (lf 99516071190675) (lf 3457387) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163571348) (lf 14027448519) (lf 61030211084363)) (node (node (lf 120409073868947) (lf 116560312827956) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 12617996332616565440534) (lf 1080995317913600174)) (node (node (lf 125905692565667) (lf 131955757547606) (lf 125905692565667) (lf 125905692565667)) (lf 35738356260897) (lf 139103322218701) (lf 1153060608667254972)) (node (lf 12684992677) (lf 127008023109831) (lf 15504007331) (lf 3522871))) (node (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (lf 105015777091751) (lf 132505178595533) (lf 1062978719843958954)) (node (node (lf 2080595991) (lf 125356540198966) (lf 2080595991) (lf 2080595991)) (lf 106115557187765) (lf 53332287332377) (lf 141303419347153)) (node (node (lf 127005338427555) (lf 138553766936676) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171361) (lf 6376087639) (lf 3219847)) (node (lf 12819243183) (lf 114912455614601) (lf 128108474179749) (lf 3260743))) (node (node (node (lf 963870386419859607) (lf 1474612) (lf 963870386419859607) (lf 963870386419859607)) (lf 1405154423445291032) (lf 14430150867) (lf 132507057823949)) (node (node (lf 53330676293663) (lf 109964048269376) (lf 53330676293663) (lf 53330676293663)) (lf 7084401006900703232156) (lf 122610379350219) (lf 1728691)) (node (lf 12416589961) (lf 15235342531) (lf 53332690051161) (lf 3277079)) (node (lf 12953460909) (lf 129207314784459) (lf 128108608413863) (lf 3539285)))) (node (node (node (node (lf 1695919) (lf 3375461) (lf 1695919) (lf 1695919)) (lf 1387141674337476658) (lf 1695823) (lf 15638257865)) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (lf 34638710399027) (lf 120960574963860) (lf 7449960495)) (node (node (lf 12013838499) (lf 119860995244116) (lf 12013838499) (lf 12013838499)) (lf 106115691405471) (lf 123709890978005) (lf 1711436585662906428)) (node (lf 129205167055019) (lf 56630687948871) (lf 1153045214564843680) (lf 3457327))) (node (node (node (lf 117110136283283) (lf 3441009) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 14966972619) (lf 131407546245347)) (node (node (lf 10805813403) (lf 125356405981236) (lf 10805813403) (lf 10805813403)) (lf 102816351084699) (lf 122060220809414) (lf 62129856946225)) (node (node (lf 15369412773) (lf 126458467762266) (lf 15369412773) (lf 15369412773)) (lf 35737953509409) (lf 9298167940976811344076) (lf 210014103650366)) (node (lf 1433647) (lf 1035945575865450695) (lf 1876069) (lf 3440955))) (node (node (node (lf 100615582834835) (lf 3441021) (lf 100615582834835) (lf 100615582834835)) (lf 100617327796375) (lf 123709085556937) (lf 68727060930667)) (node (node (lf 10805829787) (lf 138550679928886) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 12691760790363645214744) (lf 9445818464107209818288)) (node (node (lf 11879637157) (lf 131957099724906) (lf 11879637157) (lf 11879637157)) (lf 7121298999747529801888) (lf 123710025195735) (lf 3449251)) (node (lf 16040452267) (lf 1044949476249747652) (lf 1044961022799544484) (lf 3457353))) (node (node (node (lf 48930482233367) (lf 1638472) (lf 48930482233367) (lf 48930482233367)) (lf 12416639157) (lf 14698602707) (lf 139104127590605)) (node (node (lf 1297089473536073758) (lf 123158187999296) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 9298010295745849426076) (lf 121510733373595) (lf 8389566517)) (node (lf 1044931881714614408) (lf 117111478853827) (lf 12986944728738600517664) (lf 3473689)) (node (lf 1080969475564880044) (lf 129207314768067) (lf 1071984270166999206) (lf 3473751))))) (node (node (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (lf 12282405043) (lf 14027432139) (lf 62129454243941)) (node (node (lf 1261056277933719577) (lf 1867876) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 12416639129) (lf 8043744303020015894674) (lf 9298240007368015970476)) (node (node (lf 106113677893785) (lf 138551351017536) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211743) (lf 999920078253867210) (lf 2097384)) (node (lf 163831125229611) (lf 117111747322053) (lf 123710025212065) (lf 3244315))) (node (node (node (lf 14161191059) (lf 3408231) (lf 14161191059) (lf 14161191059)) (lf 1387172460931514421) (lf 5302214727) (lf 15638241481)) (node (node (lf 120407194837147) (lf 128653061865496) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455804051482) (lf 52232775720983) (lf 132507192090799)) (node (node (lf 12013887651) (lf 131955623329876) (lf 12013887651) (lf 12013887651)) (lf 864796144299327662) (lf 139103053766869) (lf 141304224653501)) (node (lf 11879686315) (lf 127007083520195) (lf 7181492323) (lf 3506485))) (node (node (node (lf 810733705035423890) (lf 3424627) (lf 810733705035423890) (lf 810733705035423890)) (lf 34638307581975) (lf 8781650092566125297862) (lf 130307900137643)) (node (node (lf 12684894365) (lf 102266795671606) (lf 12684894365) (lf 12684894365)) (lf 855786745484361882) (lf 53332287348821) (lf 132507192107241)) (node (node (lf 11745419427) (lf 126458870415456) (lf 11745419427) (lf 11745419427)) (lf 106115691421881) (lf 1826911) (lf 17249050817)) (node (lf 3154468903) (lf 1477237857751474246) (lf 1603345246266892386) (lf 3375425))) (node (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552431766) (lf 1080987069898670284) (lf 132507057873101)) (node (node (lf 12819095707) (lf 119859250413626) (lf 12819095707) (lf 12819095707)) (lf 106115557138605) (lf 50033349713947) (lf 958515)) (node (lf 15637815463) (lf 9445602263833815416992) (lf 122610245099727) (lf 3162383)) (node (lf 1450033) (lf 1663051) (lf 56631493189671) (lf 3457359)))) (node (node (node (node (lf 1417373) (lf 3375457) (lf 1417373) (lf 1417373)) (lf 12550856883) (lf 14027432133) (lf 132506789404901)) (node (node (lf 101715094462601) (lf 2064508) (lf 101715094462601) (lf 101715094462601)) (lf 12416622745) (lf 12544308438262711230546) (lf 62129856929895)) (node (node (lf 864779649745649816) (lf 123158724870216) (lf 864779649745649816) (lf 864779649745649816)) (lf 4228341815) (lf 999919527894007962) (lf 17181769912)) (node (lf 102816082665643) (lf 954875284611965122) (lf 141302345474257) (lf 3211559))) (node (node (node (lf 12013756563) (lf 3359083) (lf 12013756563) (lf 12013756563)) (lf 101716973625493) (lf 7449862223) (lf 1974505)) (node (node (lf 102815008776339) (lf 102266661453876) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 12617996333166656897046) (lf 131407411994799)) (node (node (lf 12148056227) (lf 125358687682646) (lf 12148056227) (lf 12148056227)) (lf 860289795624386718) (lf 123709890928845) (lf 140754468831420)) (node (lf 11879686309) (lf 118211393151171) (lf 15369789603) (lf 3424567))) (node (node (node (lf 954862087519273109) (lf 3252619) (lf 954862087519273109) (lf 954862087519273109)) (lf 11437260579666835849238) (lf 1513262256791076936) (lf 1071986469458690250)) (node (node (lf 14832607389) (lf 117659958689846) (lf 14832607389) (lf 14832607389)) (lf 68723570860085) (lf 53332287348761) (lf 141303419363505)) (node (node (lf 15503581351) (lf 126459138850916) (lf 15503581351) (lf 15503581351)) (lf 106115691389089) (lf 53332690001951) (lf 17248821441)) (node (lf 91277957943850287122169894) (lf 114912455614661) (lf 125909316706469) (lf 3522881))) (node (node (node (lf 819742003801809042) (lf 3506559) (lf 819742003801809042) (lf 819742003801809042)) (lf 31339772813337) (lf 5839167571) (lf 130307900350637)) (node (node (lf 14966841503) (lf 128655343566906) (lf 14966841503) (lf 14966841503)) (lf 139101174472861) (lf 12765561280206010400794) (lf 1666395640378834994)) (node (lf 12416491657) (lf 15235326147) (lf 1008928926708908190) (lf 3162391)) (node (lf 12953460911) (lf 120410416455883) (lf 13208364209366475784230) (lf 3424597)))) (node (node (node (node (lf 148439304618014) (lf 3490145) (lf 148439304618014) (lf 148439304618014)) (lf 12550824083) (lf 15906480325) (lf 16175145191)) (node (node (lf 828746454143238280) (lf 105563317338136) (lf 828746454143238280) (lf 828746454143238280)) (lf 12953526425) (lf 121510330785941) (lf 7584211023)) (node (node (lf 1008911880453062808) (lf 131954818023496) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 96111964126363120197550110) (lf 68725718605909) (lf 68726792364093)) (node (lf 129205167038635) (lf 1026937276964864197) (lf 1013431976714698912) (lf 3260715))) (node (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (lf 828761849185206420) (lf 14966989007) (lf 59930565173323)) (node (node (lf 837756402579759250) (lf 117659824472116) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276715) (lf 122609976631495) (lf 1080995317645164718)) (node (node (lf 125906229436579) (lf 138552827412566) (lf 125906229436579) (lf 125906229436579)) (lf 35738356228145) (lf 139103322218653) (lf 25636487262)) (node (lf 15906218149) (lf 963883583378350274) (lf 15772442819) (lf 3178809))) (node (node (node (lf 1252030385236410391) (lf 3375485) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 105015777091735) (lf 123709085573321) (lf 1071985919098699946)) (node (node (lf 4228112411) (lf 126456051843126) (lf 4228112411) (lf 4228112411)) (lf 106115557187757) (lf 48933972287513) (lf 9445818464107210014928)) (node (node (lf 127005875298467) (lf 128658296356966) (lf 127005875298467) (lf 127005875298467)) (lf 141300197728441) (lf 6376087631) (lf 3252619)) (node (lf 16040468655) (lf 128107132035269) (lf 130307497435301) (lf 3375433))) (node (node (node (lf 963870386419851410) (lf 1490998) (lf 963870386419851410) (lf 963870386419851410)) (lf 106115288719541) (lf 14698586323) (lf 132507057823917)) (node (node (lf 53330676293657) (lf 116561118134336) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401697964) (lf 122610379350171) (lf 15168323762)) (node (lf 15637815433) (lf 14161633475) (lf 53332690051153) (lf 3375385)) (node (lf 16174686381) (lf 120410416439491) (lf 127008828350631) (lf 3359063)))) (node (node (node (node (lf 13825851550) (lf 3391845) (lf 13825851550) (lf 13825851550)) (lf 11363716799950966136882) (lf 5436465227) (lf 1908967)) (node (node (lf 50031738740763) (lf 119856968712216) (lf 50031738740763) (lf 50031738740763)) (lf 34638710399019) (lf 117112082825364) (lf 7449927759)) (node (node (lf 15235063971) (lf 123159530176596) (lf 15235063971) (lf 15235063971)) (lf 106115691372719) (lf 123709890977997) (lf 1711436585126035516)) (node (lf 129205167022243) (lf 1468220762757857351) (lf 1153045214430625952) (lf 3375413))) (node (node (node (lf 99516339658901) (lf 3457393) (lf 99516339658901) (lf 99516339658901)) (lf 34638441930775) (lf 16040714443) (lf 131407546245323)) (node (node (lf 10537361557) (lf 126455917625396) (lf 10537361557) (lf 10537361557)) (lf 855787295844221098) (lf 122060220809366) (lf 62129454063665)) (node (node (lf 125906229502117) (lf 128657491050586) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238779568176) (lf 8265136760400524181660) (lf 210014103650366)) (node (lf 3288719403) (lf 1035945575865442498) (lf 13134604257418583777378) (lf 3522875))) (node (node (node (lf 118207768879251) (lf 3473789) (lf 118207768879251) (lf 118207768879251)) (lf 105015642742935) (lf 132506252353741) (lf 68726792478821)) (node (node (lf 10805829783) (lf 105565599039546) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 1794139) (lf 9445818464106941382832)) (node (node (lf 12416508069) (lf 138554169589866) (lf 12416508069) (lf 12416508069)) (lf 9445602264933595545776) (lf 123710025195727) (lf 3482023)) (node (lf 12819226791) (lf 8560226109437932765320) (lf 1062975421309026468) (lf 3490121))) (node (node (node (lf 48932092846103) (lf 1736788) (lf 48932092846103) (lf 48932092846103)) (lf 12953526455) (lf 14430134467) (lf 139104127590573)) (node (node (lf 88521357631641) (lf 125357211287616) (lf 88521357631641) (lf 88521357631641)) (lf 9298023808193998979228) (lf 122610245066955) (lf 7852564565)) (node (lf 1044936279761125512) (lf 125907571876035) (lf 12986944728738600452128) (lf 3490073)) (node (lf 1466419) (lf 981897982156300482) (lf 1044962122311188646) (lf 3490135))))) (node (node (node (node (node (lf 13020446866) (lf 3490139) (lf 13020446866) (lf 13020446866)) (lf 12550840499) (lf 13758980293) (lf 57731273498697)) (node (node (lf 88520954929301) (lf 1884262) (lf 88520954929301) (lf 88520954929301)) (lf 12953526453) (lf 1744981) (lf 9298226494919463764140)) (node (node (lf 123705863938201) (lf 116561655005256) (lf 123705863938201) (lf 123705863938201)) (lf 4362592311) (lf 999920078253867162) (lf 17181769912)) (node (lf 163834346455083) (lf 125907840344261) (lf 141302345490641) (lf 3277083))) (node (node (node (lf 10403111059) (lf 3424615) (lf 10403111059) (lf 10403111059)) (lf 99517816152213) (lf 7449731147) (lf 1908965)) (node (node (lf 102814874558611) (lf 131951596797976) (lf 102814874558611) (lf 102814874558611)) (lf 11584825526706189451290) (lf 48934106488855) (lf 132507192058063)) (node (node (lf 15235113123) (lf 138552693194836) (lf 15235113123) (lf 15235113123)) (lf 864796144299327646) (lf 121510733455517) (lf 141304224522429)) (node (lf 11611234469) (lf 118211393167559) (lf 15504023779) (lf 3522869))) (node (node (node (lf 954848893111279762) (lf 3473779) (lf 954848893111279762) (lf 954848893111279762)) (lf 11437260579666835947558) (lf 1712209) (lf 131407411962027)) (node (node (lf 14832378013) (lf 105565330604086) (lf 14832378013) (lf 14832378013)) (lf 1548349) (lf 48934106603593) (lf 141303419363565)) (node (node (lf 12282290339) (lf 128657893703776) (lf 12282290339) (lf 12282290339)) (lf 106115691421857) (lf 53332690034775) (lf 141304224686273)) (node (lf 4228243495) (lf 1477237858288345158) (lf 1603345246266916965) (lf 3408193))) (node (node (node (lf 118208171532435) (lf 3408255) (lf 118208171532435) (lf 118208171532435)) (lf 855784546461073558) (lf 1080987069898670280) (lf 132507057873069)) (node (node (lf 14966579355) (lf 123157785346106) (lf 14966579355) (lf 14966579355)) (lf 106115557138589) (lf 12765570287955625001034) (lf 811091)) (node (lf 12416508041) (lf 13356277955) (lf 122610245099679) (lf 3211535)) (node (lf 62126769446959) (lf 181425459019851) (lf 13208364209916567371846) (lf 3178833)))) (node (node (node (node (lf 1679517) (lf 3408225) (lf 1679517) (lf 1679517)) (lf 12282388643) (lf 14832771277) (lf 15638257893)) (node (node (lf 101715631349909) (lf 98966247473176) (lf 101715631349909) (lf 101715631349909)) (lf 1515701) (lf 1531287650886656082) (lf 7584211051)) (node (node (lf 1008894837821505688) (lf 125357748158536) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 4228341807) (lf 1810525) (lf 17181769912)) (node (lf 129204361732267) (lf 1026932878649893058) (lf 141302345474209) (lf 3227943))) (node (node (node (lf 14161240211) (lf 3391851) (lf 14161240211) (lf 14161240211)) (lf 103915996881045) (lf 100949364644900102929465414) (lf 1908937)) (node (node (lf 120407194820755) (lf 105565196386356) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648939) (lf 12617969311018801217558) (lf 1080995317913796814)) (node (node (lf 15369281699) (lf 126458199326806) (lf 15369281699) (lf 15369281699)) (lf 1581121) (lf 139103322218709) (lf 140754468700348)) (node (lf 12685025453) (lf 127007486173379) (lf 15772475619) (lf 3473719))) (node (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 11437260579116744491030) (lf 1513271052884099144) (lf 1071986469458690218)) (node (node (lf 8117414157133615939732) (lf 119858981978166) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311925) (lf 48934106505241) (lf 132507057856721)) (node (node (lf 15503646887) (lf 128658162139236) (lf 15503646887) (lf 15503646887)) (lf 141300197744817) (lf 6510338127) (lf 1157563658807279808)) (node (lf 11879702699) (lf 128106595147973) (lf 130307766132933) (lf 3547567))) (node (node (node (lf 963857191877664914) (lf 3539327) (lf 963857191877664914) (lf 963857191877664914)) (lf 35737953558553) (lf 6107603027) (lf 139104127639757)) (node (node (lf 8191210140627843104918) (lf 131953878499386) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 12765570287405265141786) (lf 1859795)) (node (lf 15637880997) (lf 13624729795) (lf 1008928926440472734) (lf 3211543)) (node (lf 16174686383) (lf 120410282221763) (lf 128108608643271) (lf 3473749)))) (node (node (node (node (lf 1433759) (lf 3514795) (lf 1433759) (lf 1433759)) (lf 6863008549520194945170) (lf 15906611405) (lf 132506789404873)) (node (node (lf 828750302635278472) (lf 109961363914776) (lf 828750302635278472) (lf 828750302635278472)) (lf 1515673) (lf 121510330671253) (lf 7584210991)) (node (node (lf 11208532131) (lf 138551887888456) (lf 11208532131) (lf 11208532131)) (lf 106115691405495) (lf 68725987057749) (lf 1711436585663037532)) (node (lf 102816082649251) (lf 1630279) (lf 1153045214564941984) (lf 3309867))) (node (node (node (lf 99516339626131) (lf 3375473) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 16040730831) (lf 13355938164705535475786)) (node (node (lf 981871590655615122) (lf 119858847760436) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276699) (lf 122609976631447) (lf 1974385)) (node (node (lf 12148121765) (lf 123159932829786) (lf 12148121765) (lf 12148121765)) (lf 35738356162593) (lf 139103053717709) (lf 25636487230)) (node (lf 15906349229) (lf 1035941177416278210) (lf 15772442787) (lf 3359035))) (node (node (node (lf 1252047979033067543) (lf 3391869) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 105015642841255) (lf 132505178595529) (lf 1941613)) (node (node (lf 4228112407) (lf 128655075131446) (lf 4228112407) (lf 4228112407)) (lf 106115557187741) (lf 53332287234073) (lf 9445818464107210014896)) (node (node (lf 127005875364007) (lf 131956831289446) (lf 127005875364007) (lf 127005875364007)) (lf 141300197728433) (lf 6376054863) (lf 3285391)) (node (lf 11745452199) (lf 114912455598217) (lf 1062977070778040516) (lf 3408201))) (node (node (node (lf 1253401) (lf 1523770) (lf 1253401) (lf 1253401)) (lf 12416639157) (lf 14295916739) (lf 139104396091597)) (node (node (lf 1297071879269629976) (lf 117660629778496) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 9298023808194401697948) (lf 121510733439179) (lf 8389566565)) (node (lf 828759099600830600) (lf 15235375299) (lf 53332690051105) (lf 3408153)) (node (lf 132504104607917) (lf 129206509461699) (lf 131407143297191) (lf 3408215)))) (node (node (node (node (lf 10134659219) (lf 3424613) (lf 10134659219) (lf 10134659219)) (lf 11363716799950966136882) (lf 5436465223) (lf 15638257865)) (node (node (lf 155035032076315) (lf 123155503644696) (lf 155035032076315) (lf 155035032076315)) (lf 34638710399003) (lf 990909030104334484) (lf 7449927727)) (node (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (lf 106115691372703) (lf 139103322218715) (lf 14020088509751603462204)) (node (lf 837765199746654370) (lf 1468229558850879559) (lf 1859683) (lf 3391797))) (node (node (node (lf 117108525703317) (lf 3482023) (lf 117108525703317) (lf 117108525703317)) (lf 31339772698647) (lf 14966972615) (lf 131407546245291)) (node (node (lf 12684861595) (lf 128654940913716) (lf 12684861595) (lf 12684861595)) (lf 855787295844221082) (lf 118211594469526) (lf 13577312605488510992464)) (node (node (lf 1026919682631049378) (lf 131956025983066) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 11806208975238779568160) (lf 9298167940976811344028) (lf 210014103650366)) (node (lf 3288719399) (lf 1646665) (lf 13134604257418583777378) (lf 3178813))) (node (node (node (lf 100615985504407) (lf 3506557) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552530086) (lf 132506252353737) (lf 68727060930661)) (node (node (lf 12819112095) (lf 109963645616186) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 52233044189211) (lf 9445818463007429755056)) (node (node (lf 11208532105) (lf 138554572243056) (lf 11208532105) (lf 11208532105)) (lf 9445602264933595545760) (lf 123710025195679) (lf 3514795)) (node (lf 16040452263) (lf 1044945627757707400) (lf 1062977070777794724) (lf 3195211))) (node (node (node (lf 10330573028833030774806) (lf 1753174) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 12953526455) (lf 14430134419) (lf 9298240007368016167116)) (node (node (lf 106113677910173) (lf 126456722931776) (lf 106113677910173) (lf 106113677910173)) (lf 1564735) (lf 122610245066907) (lf 7852564533)) (node (lf 1044936280432230536) (lf 117111747289283) (lf 12986944728738332016672) (lf 3522841)) (node (lf 3691421747) (lf 1053955576194228418) (lf 1071984270166769830) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p1834853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206c3ea8a7d0bd2293c43c82930e1618bc313862d10f6221444583cb0d721702527ca7d01ea293c441862f0c4e21ec538888494df21fc0a1807b00f2034c0278a6f10ea01643b6876f0ee21d443a987550f121e0c3b4809f152e028254cc28315312a5e1418a97110e2a660a7861d04c628fc1d88984952f2a5c43c80fb0a922a64439820104421e743b188630e7e1e9e34e87a6953328342a8814b028e0c7c4b8801d0836005434f873f10c61d8c3f48a1710fa27d421f84be952f0a0c14c832f01ea220c5488873152e08041104a978f3a1d8c4318709152b1d2439b8a938d22222a548c283040a2834130814b028e0ca44b88a8f8ac612f2546c6030e152a2e307870a9513151439c4a878e96222a537ca8310e629bc4438a858c3a2952541c1ff0442091c540c98d0f3929be53786e903fe21cc52a8a7d0c4e18b4442888b14ff170c348881d0bd21d644124a6f848e1ea43b1879d044221cc52a8a7d0c5e189c43d88850b4229ba3c7c54509791546102827504c1138e2b384c28287013c2718051028621d40a082ff050609920a1c04f01a601e403d84e300a21e3c301887502820a0c506826310e607f4378820d10ee154410d81430f3a221c3b185fb10c61a2c39b478f90ea05041418a0d04c6099443981fd041a0bfc43b855104361e7c3ac87d70f1e050c4434a4187f614323c7ca3f0c3a26141cb83a50f1b0f1c43d4551859a0b244468a7310f1050e10d879d0ec61edc3fa82a3038a050c3c6878f0ea61d543c187690142154400a47a78d3e00523c8c7610f4d138e0a0807901a6013c271860314fe21d402c876f0ee628343a9875710e61e0c3c8809f028608040e381c5145a1e743b187b714820a8c164887894ff138c43f8079009e0914301814100ee29f44438a07001621ec53f88850c16222c504888301ea21e414981f902fd29fe5298a6494fb180c5278a6494af0bac00944e390fe050403d807901a6013c52b887500b21db43b787730ea21d4c3ab87890f061e4404f80a10286071c0e28a0d10e60804516879d0f4a1d8c3af87b710c61fc415182c909c529de42c879f0441295e43f814100f601e40278243048a295c31786270c5a187443d88851116221c2d08a7714e2220a53dc48f14f31d7c3f84a7781ea112c43c83cb05261f5c3ac881d0b861bdc53ac88d14e71d143844a7194de1bfc37b8873111a0a3c3a1870894df170c40d881d0ec61d6442087d70dda0f1c2358397097d29b62e18a6b891e29a6410883f0fdd299e40b87a494af295c532c87914c70a4c3854a618fae297e42c87ea94bb03bc00e4a5b8d220f2c52cc737149a1f5252bca4f110e281c43d8a53110a295443986ff04421e7c3d187590eba1f5c41083c70b860e5c2cf85fc94ab0a3c3854a5381ea220c2d3870b0e0a17ec14787430d1621cc44687370df60b3c4f94a51937e1e8a527c0f511061c2c382828f0e861d24439888d11161bec167869113e61cda526c86510c5292e09d82310de2082c10485db14930df40034a478a261c6a522c885148716842e14a41941a21cc100827f04ca0bfc38382a30e8a0b344464a3f8422083c0034a3d8e8a28ee13f870694731d2c3824a378e02088210dc21b0dca089251ac7630f6d28ce13f826514630c7c18e801c945f0c8c190801c945b0804110821b0df60b24446887914571d14514c27f0e11289e1d58576944b183c38247dd878e1d7c3ee4a238cd21cb2510c76310c61cda50fc7f9109e21a250ec28b0e961c1a426c3ab0bf91f4642687d0943721ec1cc83c68aa311c42a8839b0955286637f8884942f11bc247457788e612fa271c0fb0e7215142bb84e313ea122c43e4a158796284e3ea8a118ec6218c39c4a0f88de21f2506c20504f6098a505c61514131d243824a078756186c2fe86ef097d281610082cd0439280e432882294031bf42e149ff8b4216fa4fec04105221c9c29c853713f708e409b801293f303342a08409082e194a4fbc2e50025275e20489d693eb11cc25e49f383fe26be4318763135d06f60de818493e3176c2ec84150cea004a4f7c5db0bb210541c649ed8882277a4f5c19d0ca927a62d186590c71279e0a489e58c3a17f24f1c6a7003927862d1865d0c6d20b62d1865d12fe18dc42a88651059277e0f0801c92ff1bec4bf49dd87f6067400349db8816142a4ecc28500dd275e205872a93ab1bcc158850693a702c400e49d1831a0b024e7c5ad0de927363d789cb907e20a24e4c11501dd271e06682be938b0afc0768506938702cc28349c1887600724dfc75d104126f60288248937726d43fa49b9873224324dbc5af0de926d63b187e89367189c2eb49b18c061c124d7c79d043d26b628589ab890626a62408006934f14a400949a585c626224d1c2e313430b84009499f8426267610a80069337193c32a81b71333102c009499787e6004a4cac68d0bd1264e2da83fb0ca526462da898f8b6e001a4c6c8650f51262e41185e6931319c43378012930f081c16982be930b1bc44b54983861a1cda4c0c65f12ff0b3c38c497d875612ea4bdc3a112f30fd41bc49778ece00524bac75b10b525ce1b683690c990f7e1f083df081a11924b8c47d08fe001a4b7c1490bf925b603184be92d7053c2fe4969870612724b3c6f308ee11e4020800712cb04b411a4963808212724b0c0bd0025) (q (ReplayFast.packedGroup 6 0x2b5e1478872950721d443f809b15ca21d4137887f15ae2234571887715b61be426a8a8310f62b9e249887295b721fc197887510fa27d42a2873910c621a43b1875b0f8a1eb419f8247058e07f456d4ae584de026c572888d15c621dc573887d09a61be426a8883150621ec439820715da218c3b18ae895db2a5439c88870a8a2bae1d584c095d31f1419f82c7057d2b9e1378ae5111a2b8c43b89f50a8a1ce443188690ec61d6c3e287ad067e091c16381fd057d2b963a187411106222c26b84d310f621f42bb89f5072e0eac2a288870e721a44434875b0f5a209c12386e90bd92b8e10182cb048e0cfc569c7a9159f21943e24ac790fe059443a80fb009e090c1228ac715a62b3a55ccae313ea1c24382854514222ae2571c87d09aa2b8643d8adf8c5e1c12569c87f01362b5c4468ad310fe026c56b888d10ea09bc197833f058e0b3c165887310ee081c56d84d515bb124c43d4adb90fe21f44fa80ed15b30cac0ec82c295af21d4137832f0e86220c26b84d310f621f42bb89f5074615140768739064e0cac431899f03b21d8c16187c5058e0cfa563cac7159d2b5637c8490959f050413787050e122ae43b188630c5a222c39c87370a8a1a444fa888710fa281c26a887a95731e7455c4ac784de026c567888d158e2b4e3e287c70ec61d6443187eb0e7215144fa84bd10fa11ac23d86f909222b4628a8880959f09bc3a1888309ae134c43d887d0aee27d41d185450e72218c317876314aa1f14439833f05920b1c43b8ac9933e0afa249c62f14a9059643a826f01f6013c04287750eee1d8c3ac87a910c61fac56482ff15960bfc3bc875b0f921dd43b1886301a6090c0b2888d05fe0cfc1a182cb037e027c3c187530ece0054216c739085a1cda245c48b0dc6124a566c50f0a0d2b263bb87590fd61dd43b188630f52013c564830715971ce412385450dca1bac24789f510f92b260698243048a059444687790eb61f24563c09b067e0b1c16782cb10e621dc560c207057d05963bc875b0f921dd43b1886302ca2b02562c01501422b0e3b388530f052b063bb87590f3e1c243828ab9851e189c43988850dfe08820b2c343037e1ce439b842d002a1d9c3a98783014215240a1c743110503ee027807901f601440a1887910ea03c455c888302ca0bfc2a5827f1456223439c88630ec61e7440d870904fe0c5c43b874b0692222c56086fb0dee21cc4428205027608c2560ca0510e608145068231029e04ec44388850cbe2aee30289fe82cb220c43c8875013609fc550826104ca21cc0fe86f3041a28fc43b8abb111a1bec16682210f421d6c42d8165157f1d2c38c871b1116143c289865b1102222455ec3fb0a152aee3a2816586c605943834ab990f221d455bc27f0e9a1c22215c4ab08561cd20a1c0fb00a221d40278ab102852ace16f82be95630bfc18188770e670a0c28cc20d04c1050e07a8883065e03ec0288875028603c4027851915662ac4399888d0df62aa44394733955221cc37f8701110a21f429787050b2e16743128621086a118c517800f002219ec179873295631d0c44686fb15612ace07a888301f6014443a814300f2013c553888d15662a9255ac2cf04352ace441874911161aec558cab110e51aee167821b0f3a1e7c35d87a095632834557c27b0e162ab6301814f0c4e18bc443888510f62a541cc85a110d6272c2f54aab8fd21fac3f686bb8ec61d643ad88630f8e216c39b833d0d761c62554c27b0e11146607a888301f6014443a80f1009e146455088730dfe1bec3808885111a21f43a1852f0e0a165c2ce86250c4210d4231867b0e5520261c580128a3303ec027807900f6014443a80f51106034c5508873154e2234167821b0f3a1e7c3d087a50ec61d643ad875f10c61f1c42d87f10e6e1ce419e871b0952155c2a981c3091e005428c876510a22022553c743154b0a0c3844aa388da123a550c20504f6098254fc2cb0e352a1e37d887294eb0c6c18c847b003a0e762b283f90a1903ee04d804f073a0bfc07d8a6f10f22a1c43b830d10ea09fc2a888730df629d2543c98710e61bfc37d8701110a223443e874505b21e36397872d0a6e14e43c4c67d002503ee1ce82ff10fe01ec03c804f14de21e407d887504fe1544130887303fa1bcc51f82210f3e1d643eb870b097e180c1cb83a30f1903ee43c82ff00f2034c04d8241150e221c186831110ee027c4c387810f0621cc3a8875304421e243b3879d01f600543b1854f10c62a6c54ec74b0e6a1a544454a9b8c3a2a5e1498706950f21e417f809b061a0c4443b809f0f021e0c3a887530f121d9c07d80150d3a153c4c38873044229f63ce876310c61cd2537c0d306060c1c04f80590f06214c3b747d390b2215a1ceca6f073a1f4c4434a718b4e183c2fc4a658e9a1c123e9c61d0fa6220c07a8a649053223437c887c8fa7295438288730e861bec446439d94de1b94370887f028601ec03c80d3009e20a443a80590eda1dbc3b887730ea21d4c3aa87570f121e0c3b487d3013e0e740504a4f949a1e721cec29910fe1b841418a4f10f203ec2a4839d08361a74519873f0296218c00e8763063e1e742a88a2d10e50e7600a869f0e7e21a43ad88270bd217b4301839d0e0e18245434a4f85060cbc07a888315221c2c50cc8730c4e2862414c2470f5e1d7441487a90ec6) (ReplayFast.packedGroup 6 0x1f603e887915de1ae220dc62f0e1501f620d887500fa2a9214fca4d103501f620d887500fa013c558829e8be7079c25e429f853e21cc141870b0c5e18b4313887b1116221426b86ff11061aec2f6c7431119171e44385f302aa25c425f441b90fe106c183807d009e171c1218ab88b8f2b6c571887b09aa21f220dc87f00fa016402783070835089611285c10e35106e14f887303fe106c44187430e92223444586fb0d75106e26b84d310f621f423989f50a8a1ce443188670ec61d643ce880504421b8c37d86ff111a22141c484990a1e1494168c4e911010a7e52a84930c0618b4313861d10f6222c442888709ae1a442d088830e6e1d0c431888d0ec61bdc40d85c283cf11ec44040fb8712175a050c6771589016607d80590386014443a809b009e028417f8aa110e6079c43c827f0d360984132887703fa1bcc51f85c7053e1c1c18882d10ec6208c20d45c78e9a1d14441888d0df60b341118abf0b8325d43d041e785fe026c1388311058e0a7c43b820d057d061e20d83990fba20aa069c9750fd9028602780d301f60164028887503860284134818703ce21e4168876310461c1c54d86030c5e18b4313888710f6222c4428399089f1a44224c5a10bcd106e3018141029e18bc313888710f622141cc85a10bd50b4613487d505a21c1a1a0c5c10dc2171a168c603153618bc50d888683cf09a41388873141a053c38388870c0618bc316887b11160e643488a59078d061e0508269030e21e43a687450e96220c446888b0a961ce44318763101a206c2bf844b10f61c2c3018625110a062637b865f0b8d061e050827110e62834550814f110e061c39c8a950a96220a0c3c14f110e05044398205065e09a4431886710d21d8c3ac875b0f8a20343dc882703120b441a0841b111a1d0c3a088831116152c0f386910afe112435e80150bd21d9c37485a50ea60a8c3c981868837050455787110e9e0ce63168a5485a30b1c1658231111a04ec3a08885111607362d086910c0a17a20c4c8690eb6209c3fc88630ec620343e28873040a21dc04f8a2f0f021e0c3c3841b0ea21d4c3ab87bf0fce1d9c3ca80150d3e06241a081e711161d24441854b0afe113c1cc84ab0dce17b20c4c86b0eba1e6c4318763103621cc13482c706720b4411881cd0276062444285a50cba1bdc2e240a1810a1dd43b1886301411a6e18b851881431ce439b85570aa61a2c05087830ea61d9c00a869f0d2e1a6c443888b111218542d78769829e17ea252c54b0e71070e0288875009e133426784a500fa220c43d8aa50e9a070c5588878847b0a0c13041c38e9a1d0c43c888d0e72218c3b187c5067e0b3c5734165875617e202cc0d302ca08ec02c876f0ea61e0c050809f10fe03ec02781c305fe0a7c5508873047a0c44134827110f22a6444387090e9a1d143a58883111a222c2a485130d2215ec3aac7350d2b29344064311810a086c2178776847b05940e1823d0e1209fc188423d81a6059411d80590ede1d4c3c181c3009e028426e887f047a0c4653788788387034c0b2823b00b21dbc3a987830142027c3b887550ed221fc07d804f03860c4413486950e112a0e0ee801c936b1fb42c087a78eb6204234ac3110f4e1d343a2874b1106223444585490a2615ec406876310c61cec34a869700291e9e14c887904e221cc5488ae9110621f42a485110e72122c2aac9b510c50c4604287770ef21d643ad879f0f9220445168873141a2a840ee8aa906221d343a28883111a1524289857a86230a6443c833f059622343a18329110603b42a489f50af6144443e41c381a6059411d80590ede1d4c3c180a109ba027c3b887550ed221fc07d804f00fa070c13f8709047b09fc3a68a830f4e21ec43e8577074627d421f8a3f0ada0c7c13041c3838621fa0e4c6150e09070e43c81c90f3a1e7c3b1875910c61f1c39b8739068615540e1801483930a645168873141a2a840ee832901da12f40a3897082cb21fc07d80d3009e21d40b28879039208f418887e48847108c39a47e58d7221e22a7c28b0e1110be42c879e8623026c3a687450e96220c446888b06220c3404f87830ea61d9c00a854f0d2a112454e886310d61d8c3ae8775101a1f94042857d0f4e143c289887d110211cc2bb83970a160f942174aff8c0618b41e58afd8896222a57dc48f142e11ac4408af98ab612f257bc22110e52bd63178a968393072435c4af384d21c22578c85910392b1633c80128d730a4c38441c981f6034c35c823f15de02143ba876310c61d3444187390e6e153c2a481c915892bbe5418ac790f62b0e3178a628d7303ec0278ac30d711df640b877c8d732b1c13688730e9a1d143a58883111a222c574887d0a2e1be424587e90fd61fb43b187590eb6218c407885b0e6e160435c871695d311cc4fa8a55097e1514301862f072e2b2e39c887b0fba21b2563c0850eea1ddc3b187590f52218c3f58aca9587034c027807d0f4e21f42398a83158621ea3d3c4d30f4d2b0e25e84bf0a8a0e5c1d58739110e21a43ad87ad104e091c37482030bda2b0c04f4a8389ae1e9e3a688828bdb1e9c2f6416590fe03ec0278165158e29bc43a887f150609bc574887d09aa21ec56dc7090e0a18ac30d8adb1116221c348873695d309bc5714ae58c561c12571c9f50e12151439c8adb90d21d6c3d6824703fe))) (q (ReplayFast.packedGroup 6 0x296e1e187c110f21d3444184cb15b91f063e0805914de21c252cc6030c4e18742498885110e21ec5218af103851f061e18a5b065e013c2e38a590e861f0252cc883094a218c3b1881b152a2962548caa30aaa1292537c2910e11296e02c887114270a4438543c380b221c4148804f10fe1c243858a5b078629bc44687410e861d14544888b110621e443e86fd110a1894307878190f6221c3bb85c785fe0c1c55088748787296c43f805910e20a44384870b009e171c43c874d0e8a1d2c441888d11161e041e1887d0f2a1fac3178759038621ea2e3ca5b10fe016443882910e121c2c0278a9110ea2a8450682ff0c5e21ec50987410e86222c44187770b8d2a4650d874114ff09144454a5b90fe016443882910e161c240278a5b10f229fc43a8aa1141a0d440b4809694ff016443882910e121d2c4458a910e16091630186270c3a294c4428887048a168453f4a999406206a52dc87f1522016443882910e161c240278a5b10ea2a8417f862f10f6284c14887090e862a2444184d110f92a5630186150c422916522888694b72a4402c887105221c2c52d87089523016443882910e161c24537888d0e86220c544887d09a21bf443d862511092a261488709008211cc4fe849a94df016443882910e161bdc313888494b70c1c50d874114b3222c529c6030c4e1874442888714861a44519c8210e6e1d744354a1b860e284e19787c18c06189c30e862d110a221c3a78a43053e2a5218ac015062a1dac41a87c0854f0bc417782a6936f0e642f344238b521bd2210c42108450a9e33b801280f707b41ad4079840e0b4c1184059809e01e4028887500b209a403d82a70e1126d6225857e9057155455147dd8ec6218c25242a784d21c2c30182a710e609c443c874d0e8a1d2c30e8627110622344458887110a1bec2a587b78d22290c188c29f0e690a9e134870b141a061e30184930c3a21ec0c3888680b301ec027807900a2016415383108f4f1bfc5214311954a21d2153c875054e220c3a687430e9221e4446888b0f4e0c4443947a78df62ac435d43119542283413d870b05fe050455642a790ea0c4407a88790e8a1d2c13f888d11161a6c2a58877054e21cc3d3870a854f1bec10082cd140a1e743d087630eb61edc431885b054a0a9c39a871905fe060c345868f0cae098444487bf8de2193a3d3c27f0aa2283410283490f4d0c4604287790eb6204443a831110f21d2c13f888b0e16152c2bf844b0f7d0c4604287790eb61f243ba876310c621d43ee887306220b2443b820d0a961ce43f2c2ff04791f765508a0d040a09ec17f870b067e0b1c3d3c161046117ce440807d88f62be203cc87f00f6013c03e80790be62bca3c1c9b509151dee3f58859101d1dde225860914b517ce3bb88790e9a1d143a58883111a222c3bd887d0a2e122c3f58759101e15ec2a285490be51dee134847313ea12fc2a2870b072e180c317887b08960f1c2bf87a70fb11dde137827110ea21cc5508a0d0296051c4b884bf097a10fc076801c85a30884375848e83871f5c57f407d80fa1f94027805900f621fc03e81c305fe1e0a0e1c1c310fa2b7c43d877b11061c24382860305a22bec3808ad685a31fa43f587630eb2200c3bb87d7010a0f1c1e580f1072e111c26084bf0b3a15142ad846b0a1e0b423bdc0f5010a1ddc3bc87590eb61fac3e4848b067e143c28b82c70e5e223228cc88d0fe20b3c3af87a50435070e23989f5097e151438487dd0eba1dec3d180850a320ccc183821b03851f76382860308e612fc1cb87db078e1efe317887a8a330e5c28c478786ce0eda28cc7050c062b7c56541c3838621d2120c2ff06060c1c43b851910e901f603e887f00f6013c3c388790e9a1d143a58883111a222c1e1887d0df2145c24587ed0fe21d6c3af885b0f4a1c5c32f888504821e6e313870a848309fc145887510e6090411043c38e96222c3a2888d0e9a220c23989f5097e15141cb843f158621ec22583c30faa1f643b1875b10c620442bc850f0a26126444083670ace0edc00e879b10ea055c519479b861a1cd443b868f133e26dc44447958a2e122a3c3c07d05fe013c3c1c303060e21dc39988748beb17d437a407d90fe01ec027807d10f21d343a2874b110622344458781958621ec225878110fa145c24587eb0eb21f5c40783c30af20e5c2a284c08f03112c23989f5097e15141cb8a1307851dbe0ff822089db21ec22583ca80fb21fc03d8059009e01f443e876f10f61e0444187430e92223444586f915f61fa43b1886310061be455587390e6e0b2c2a2868b0d1e21dc25e888908d61bbc23d8971110227ac28a83e509d91e0607a80850eee1de43ac875b0fd6204424585170a222234440874108f6222c25e844b0a8a15fa3b7c76f11061d0c44686f915f61fa43b1886315d91dc613d870a8edf03d404287750eee1d8c3ac88630fd6122c288888108f62a2425e407d90fe01ec027847313ea12fc2a28397087e01f443d876f010a03d444187490b06158c4458499003a0d9c1db8771153221d23b8c73910c61d8c3ea83c70c06182c442814d14a51dbe5088774838709ec439407d8a8a11cc1d588870e72218c3b187751036021407a88830e861d242c1888d111612641c488850b421bdc32f85c480f701ec0e1807c8ecf02cc16247578ce6004a3a9c2e90e5d) (q (ReplayFast.packedGroup 6 0xabc3294b73859a1c6a5b8c64d0de20afa5b7ca5b10192db6348873496d7280c42a4b698e362d9e430879104392d9635f886390c62d8e432883696c31ad43264b5f830e1c6a5aec1870e692d6e2bd871b16b31f4c4074b57850a025a5aac68d0b4a179a5a9c1ff04392d4604d84e8963f0e5c58f4b4f807608da5a6c0630aed2d2e59786f49693191c1624b478d161cd25a2c6570b792d0e2698b4181ea15ea59fc4d1167b112c2bc4b3b860e296459cc247166f21a43d6c84f0f592cd64348b33909e209a562cac510d92cc63fe88170f612cbe00080030b712cb63fb885910852cae407857a965311b41cc8aab95562b72593c6fd09112c963808adc964700bc05b4b2180a212b23b1c7e900a21d8c3fa84ac963b2c7410f4b1f8d16179a58eca5b0f392c6e34787349633120c05a4b178b4619643478311862216fa58ac29f0b7d2c4e141826296230a3c3834b0f8a3e1cba4dac0f513692c361ff850c8f9b21bc19f87618ec21f32585c3ff0a152c2634c85e6960f152c39a471f88da145c24680d30e3d2c16101824892eb25d440f4b0384f608141184b0188961afa57fc6990bd12bf618082488f53197438c477581061ea4432877495f7080c3764af98e4a0af2579c0510495262e1cc844b0d7e20dc432898a95df07fc1244aed85920cfa574c1410bd12b8e2a2859895bb11b42464adb94d616f256bc39909552b2e42f8ac594f2123255fc5bd14d212221cec47b07392ae6181873a85ef0da4203839285eb0bdc00682f4955f11d42834aad8e3621543b1886313052a56014806c94ff053c0bf4a5785da295a53bc411081a175a529c6a902a617ea3afc3b30ebd2916209838c945b01ac00e4a1b88260e4a50cc6a90db9278e4968605125d259e40e867b0cfa259a4d3c5a70bb519de40e86790cee259e400801310430bb4397481d8e561cb417588018a56269a3f5c2e904651f761d485f88fb71aa44f147d78dbe075436a47b7836a004a3dac1f303011e7e0a382628edb20fc3ed475f8d4e17e23aec15504c51d662c580968ea30c3425246bb9112197444245c78366004a28cc3070e6d13b61488706838716bc2fc40578386015c57943358ec6218c39f40578386015c19a823e894f1d1443c43c58e4a176219aca19009e259c43e86f90dfa223444287410e861d14312860f1116220c43c887b110e171c122c4d10eed015e0e1805704d2013c11f8603066a21e43a687450e96220c446888b048a21d434d887704020b34111879f0f421e8c3ac875b0eba1f5c42d88210e36146428b851310f621f4440844b078a0f2c1cb8475094e12fc43f43358c06189c30e862f0c5a2214443887b1116290c40e881f0eb21d6c41c885b130222343a188830d22112c361833514a509ce0c38716847f09a43854187949a215202bc8730386015c134870b009e08fc43a8aa1141a0bfc0a08493155a061c43d84cb110508fe301823f0c4e18742498885110e21ec2d0839914862a642f54057838609a4385805909da015c3b687510f6a09ca2f9c44b09a20f2a28cc6030c4a186c52244ed8c5a29fa0e1c1c315721c221e1c65f1115070e1e1887300b221c40e186ff110a136614b879a8483175c3918498844b038408841c3878621cc02782251572070c441874d0e861d2443c888d1116090435d41c395720f0c439804f09b221e43a2874b111a222c2a585190e16180c276887b0386112c43a83cb0d361f5c43b87590f3e281228cc54b099621ec38584ed8c06189430d88850f6e221a26cc4d910ea2ae41e188730e1613b43a0888b0a3207f4106822110ee1e7418187dc8a33013c13082ff14a513b62b88abe89b728fc37a44d9878621cc0ff82210f3a0f1e3b1886305a3152c52c4225878621cc027887f157213641e3887d044a220c3a6874315f6146443c4225878e21f4168888d0f2a145c2f987f1044a21e43af82cd0f4a21dc110869b09b50b461e3887d05a21d643eb87410e16222c301862f09d90b463cf87eb05a117ce16785170449070e0ff8a7703850f1e23989f5097e1c2c1cb843f0c0618bc43d83c70fae1d643cf8221145a136e0ff887489b321fc55c83c310e6013c38584d90c5e21ec26888830e9a1d0c43c888d059e089428a85f289b3016455c870b09b6220c26c874d0e86200443c875114361db402b44db90fe013c43e89f515720f0c439870b09b62abc43c874b14fd136e43f804f10fa27d402c8473097e10fc1cb860310ea015c3b687511002136c516879f0f461d643ae87d710420f1454a8afc945b088451681fd10ee28bc1304abf865e22343a782cf152a294410d4aaf83fe08843ce876310c62aba55cc059052e21c2558c51111012abe2a28a59860e1ce21e1c05910e20f0c53747f98a9612943e0ca1f09551e0642787f887871f0402c887105220f0c4418743111a1be443e89670e150f0e1e187c114b20164438804f1426259c43e86f90dfa223444287410e8a1894307888b0f0221e24b3c05910e20a44020862712ce2214557849a94b301644388291009e296443e8041012a024c558887b0996259c441858f09352ac6148870b008218941ec888509422abe37b89fd1119296626286f90bda220a3e0c7c110f229642a74aab937612aa52dc8650fe929663e0887900b221c4148874d1106296c52c870a953b2a8c2aac5550e69) (ReplayFast.packedGroup 6 0x332622186b5198f005c2b74cc58b6e15ae10486f48ad315ac00c8568998711dc2da86f4998303ac0374cbf9662092a65ec5b10bf132ee10486f5023a08c265cc65b0cbe253a65bc9430a2624e2652c89d00a2233a422c845194a1c5a65accb30a821262659c49d01961262658c20b08f21bd2657c06904c1329638c82cd1172144c45b4bbd86d20dfc4324b798cbe22ea55fc00f0169219632688490d11216644782851155214e23a83fb07e613cc1c78498908b211438b484f8c361c2a425c3fb06f1212632681ab0ca92116473851311c9210e37e8abe8e3f131438f48358df22de2405c47d17791d1e2638746889f181422747c3839e32923ccc7c30f311f8640587e0802b20d400a47df90a61f7a3c9c8530f2521064278844902f2164421480590b220123dcc8590f71200e43288408f9f219440147bd8f9e1ef23bfc7cf0efd201e40b88068ffb205c3fe46ed90961bb2423c8490dd9211642286ec90832104376476b908e1bb200ac76b00292e0620b801293d716dc4f549f384da27ca5bec5b116f9170e37e85c29533168454c4abf8c0e2afa5bdc5b116f51c7e37c871e805f00b40174b0d89062c325bcc60916f12ca62418b808e8f1bf459446778e8e19da4c0c6f7130132062d48c808f531bdc3d44cad852e30e254bc627152d30561078c14989f0a5c6274b738df62dca559c2071565294e2d98a52940b1bec50249e78b66279a655c6250e15315e0d38c5698bb1d1462e4ca9851601e2617c287185d2f762038bdc994f04b409b81a0994b06940fd4ca3841a306a650c0f504e20cfa64fc0cd0a86327600882fc99370fe42824c9987f2194a64bc3b30c01325622184350db9324e36b84370dbd32461fc85af0d561932647c3670bf920fe34a857e906720fc4194c8d87560f6a645c00901313226322850a8f43213c3d04c8788e21f02417c859105d321605d835e99070e1c2ef4c818cd6193420385d698ff039c15f4c7d8cca199c0094c7b832a0af23b2c765002931e60d581a098ef046415e4c758aa611c425540ad815a001a639c65b0e3131c6289891a96cb1b5c20886dc907b112c5b28b06902720f441f881298df03841b143c98eda0f22636c7d30fed31ae063801298d31afc40f883a98cf061c5c14c6590b6318e42787a1044531862d0891e8f7f1efc15e4c5f8dd62c8262ec2d90e59316e32c892298b3008405e804a98af046409f4c558242047c15e4c5383420af2628c8630d81313e0048096989b144c38b4c4b80a22262624cb670e31311e0a08178988b287c5904c438d222482620c1870e3130fe0d382bc987b1bbc4b7897098770b0410981a0987318bc3864c378d321cd261ac19d057930ce221801c98630e8c25f4c2f827601e25dcc215177130b623d86f4984330842f34c2b80160602614c6270e0d2d8e209839490472d8c4114c2786c60d74062810e984b0fdc1bc4c2388e2246a610c6e7095d307e3608719183b1f4c41c4b4b870e175a3abc2c5057a02fc4cd46818cea1d5a33fc67f00221a02017c02f1695306e0a7825e9833260c39b8c178606231a60ac15504cd304e007800d0d05304623a85250e5e2abc5cac505036e02fc4eb8012959f1b943718051172a3032193c0e901da27d2192c327002e0c923fac26f01ea2c8419f8acf0fe9303e5b28982981b014426784ae97872f0c39b4827904e213c43487369647083437a82bd05860c8c5914c0b876a10cc22086d8981314e429b8012980f14cc29a8012980b05bc0b683e298070d541a4825e9803003c00882f297ff03b41944bfd88961a34304865b0d7d2fee2628adc97f308d411880c9008d2fde47682cb12012fd62088460957f168455f4bf384060c041234bf18c5a2c42421c8430dd92fbe09785d897db1344237848897d702fc0094be98fe212225f3c20103fe23125f2c7010dfe247a5f1c47309352f8607484c297bf000c0028bb0965b141c284837507fd2bee2d085a312a9214657d8b2d16411d96428876497bb0da41ff4a998bce2a642de47738dda2cb42554055802a01543b588350ee5170e2448a690b852f6e0ff89bc97b3197438b4bd78c0a16f25eac85f14f22b7240fc84f103e16f25e9c6f90cbe2f4656587168fdb213c3f64bcf899a2d025e6c20d0de925d638b89750b7d2f2e427881e8ef3213c3bc4bc3978621aa5e3c307178d07263a581c89793192c2864bc783fe2e9c1358bc48fb3213c3ec4bc590b61eb412447b38f9e1eca5e1c9cb0bcd2c36001802716192f0632582c4977f00b405a4bbd80060ec403684c29777081437a4b798b422de242bc85910ad2ee601382be976f12ac2f38bb593961fea5d9c3731763085c37a4baf8c0a113c59a8738967b132c59e4bad966a1cd25d5c68b0c992ea630785fa90af215c38b4ba7859e1bec38d4ba590d61b0c5d1c83f10792e8622583c0973f082c37a4b9d88e612ea533c5a70276184c2ed47f18fe2299c10f4b9b86061cda5ccc69107321f0439a4b9780a209bc5908307172b2cc41244485800200142424b93931a1fa25c8c201043d2e3e2d185be971b18342eb4b8b8d2a15ea5c4c739170f2cdc1244815902e20525c2c47312f92e0e32d87169703000c0598b0c8eb71d6c3d0821e96ff1bcc1fd8993057614325bec38316f7175c2f8837896f3197c2de4b7781ea2c845b7857a96eb)))) (q (q (ReplayFast.packedGroup 6 0x4c20885930b3a0d4c3f3c0e102191d9606280c91c71113613d8a0d04be007c191806e885304ec198c66d0cd608c411a80c900250c462d78d7481b3197c37b86050d222a64302865f0dee208c06c41c184f6097a06cc69106621cd421483110e6e070406c86050b42197c37b86bf0eca1f9c2de89bf10ba1c5c2ba844c8663181432f86f7038f071c43443118d2218142d0865f0dee0c442a286910c0a197c37b8e5f0d7e1b04223844b1486220c40d89bf149a217439b87170e320cc42878e4310f1397e302865f0dee208e41d81c7979627fa0e0c6910c0a197c0e381c1039a208c3604e5d8e020b3428a8be89cb7038c0364e598b62395e2d980069cab053c141817c81031d2c0404e53893612740668808932b16944ca4ce18de23382728c4bf087e1e1a5c6c38b1719393e2a9892c9c9b11bc2744e4b803e0112724c1f70db5288651088549c8f216c722cbcb0681390e3a685929c831d346844dc380ae08846e188709c7f21543e784e68f7b1ef44304e3d94f2211a71dc271043d38e63a1852f094216742cb8435081a1c141ea84629c6f06dc1794e3597c6127429683cf879e38ce1b3838e9c6311d428d849a9c5f260c43a4e2d9a0a1cda715c5970b3a10d42314e258e9a3892714c73516361a444aa4e259a1614d47124e278ac6158400e469797461afa187c30f0d2e1cda3c4c67b0f1138966858d7b05d6301a711c6590b79376e2d38dda9c430fcc2314d299a521f2270fc51b08ea370270ec4cb0732386e2f386e70955386630a870a9bc7083c6f14e1790d238563f68adc87971f641e54e1386d2381e203838e9ba30c0c6e848198ec2206207cce070781005600a80f89c231f4c3d54e0f8bb21774312838c98c70b346314dc79b8e246a706c47308ea340a632c2cd18c9382e1c4849c98c7318c4344e0996e62d642bc4e0794b61f526cdc2711b35381623684aa9c07186c0b24b5780c62d5a3adc75b067938062178b909bff1a2c34785fb0b5e24026fec3030e7137ee6ef8be29bf32f8c6ef8aae8f171e2c2824df78cc2175a6fac48304221bd26f9c3031be30b246504def841e37b62db86f49bd720142774de981ce00c26f3cddf0a151e2e073850a802b00543c54de587f6001a6f1c15104bd378649881c3125d377e05e80210089377605e849e9bb718440b24dd98cd21cc26cdc2011b35375e0c1864e9a63080c6984dd58606374e1658dd181ea0cfa638c51718e1373e289854916e637360c387389b972dcc42d87a11409372642f88150af502063108a3a80b301640404dc7919622646dd89189b8b0e242ef4dc38f4a1df40404dc1871212626dfc383093136f6217821e9b7711ec6ae455793961daa215c557085536e616682229b6f216c6dac7ed0f2936ce2d188be9b6302843964daf91821a4445e4dad917e1a3c4604dab8e5e1cb433e88009b530e5c1e046178c2e05926d3c54b1b0136964a28699128d368e4a4868f128d36862d485d89b3f169c53883b113dd367608f819e8f1f1eac43382490e72013c3c74d9b859236126ccc8031b2f206c2df4d958aca00726c9c3b300393646152809b0a0d363e2628aa29b1b1a4447f4d8b92a21a3c4a74d8992021a3c48148218a5620826c3c6210e0d36163ad8ca09b0716dc0c9864e9b0311b42564d7f88da21026bec5a70c1a17623adc75b0f912e56397872b172a141a689cd0b0a5214ac6894d7b93121cb26bcc43b17b933466b882a498231494397872b036e11d46088d770192004c4eb850b004233426bbc4750a4a126a6bac6a10bf135ce53d87a49ae31ef44374d6f928a1a444a44d6d8a9222026b5cb3f114d35a622584d70af1359e269848c9acb151402789f49ac71cb439785391311347e3d08d1e9ac31964225868f0d7d020e07a80829abf11cc6aec0630979356e164821e9ab329dc2304d5780c609826aacc090e55354e43487a1044135464ad844b1225353e40a85789a9b1a443aa8b3e9a9721a43f6848e9a932dbc59e4d479a8e2474263890c9a8f131426589069a8b11b45cc4d43943e1cd26a0cb99121934fe59f8d3d90221fb42464d3b894a328469cc76110dd34de5cc89169a6b0e645db4d338c4a1c12387c2950e1d34c618682489a5f169434c88171a5b219c39a4d2b90d234a63d08b909a4f11041da4d2596422362691c47707060de2690c5a70bad347e1648b909a3b18543834d1b8406341268cc2850e11345e30d87049a2b342c29c85371a27262452b872c9a23200c3f4848c9a1f080440b4d0d90d2285e3f68a169a171cac39782ed85da2622684c2950e11341e6668d05902e219a210c91d1236151c48c40f78af215ec21080150f1603da681cd01126e154c4954d018a92152c4944cff8406091a0c7c18f0ca133f624e8367097d33ee21a843f07c133e60038373097d33de18082cb067933d60ce875699e7010c173823299e301442584cef81ce02da676c0e1021d33ae1c585dc99d3076c0ef812899cf054c3004ce598fa1932671c01b0876338632a8849033d337e21f843b06f13376075807299b7224c666889099b310d42334cd7899e2c8257fc5a515fd333e60b8cce99ab0c0c18688c6982f1ce46668c1699a7333446c8b1b11ad334607380b4999f237452c88c4997332e44ad865d12a133361868738999715a4221856d002e03ac35a85f1097d) (q (ReplayFast.packedGroup 6 0x33f623b8cfc9ea7168c7a94ebb84e23aea390c6fb0e412e363398b8c9acf1c046b34ce38886338a584c5a5161133e63778cf896fb11dc5be4bd98dee2f62747c6091d1d3de62d18f789f4f1a6439b4f358d523cd2767c6f91d9d339e2d98ce69ea316dc7a84ea184fa3a82691c5ab1a4536760eb8d9c9edb10e47d345cb8b963db2784c1191e11396e0138e5a9fef1fb45fd47dd8fba007277bc0271ded3fd64938da712693fce1428caa9fe30b643974fef861a33fa7f6c5171fd711b47c94fe98df63f9e1678e1b84d62d4a19dc33b0afd1f562a583990782386c3ea4fe584261bd2762c6fb1d892b8e34a8ae29fc7152428985789fc3152c58d4fdf943e12927eec20500c609e41314fdb800201127eccf93160d3f5e3108a1c9fab0b346244fd384da087a7e8c9f314b13f3e020828d046925be1da896e9f9b1bec16687189f972f8c00f89f49f930c1c7904f718b423dc27e3c2df0e613f160ce864e9f87051c12f4b0586022c127e0c62f07c53efe0ff824a9f7b1bdc28b89749f77000c0224fb9966a1cf27dbcb5f0e6d3ed628b87169f67152c2368517095631b438b4fb18b4217a2775c2711dd53ebe10281c09f5b11ec5e64da7898a369a7d5c51304e63ea62a48a589f4f0dbc1db4fa588fe1bd27d1c6630e553e863c0886905a13e7e37d82cf16a53e76238855315ad2ef61c18bbc98430e6461040d78e72035c2564f9b850a1c2a7ccc04f15413e5e24086f49f2b09bc37c82cf03fe3aa47c7442b94b6293421549c38906270a7c9c6f915893e4616587189f1f0c1c4de4f8d87f614124b5c61312d53e2e30485a51a693e2611a801f17f13e1e1b983b69f0b05040bd4f8381660b0a7c0c2cf043d25d632f89749eff272c4358b069efb0b1c10d4f7b86da0e4a7bcc6fd0c16388a7bbc60916013dd6059850a9ee71be45fe851710721f4c5c14c69889631a27b8c5170dee25d27b7c36d071d3db61b68f149ed7205c3d589bc9ed311c46828ee69ecf00ac01486f49ecb05042fe4f638132025c00f80749ec30bfc39c4f5f8082126a730c3e11cc20f8a7aec66b0702193422083789eb70c5c7ad80bd130d3d6e13a82329eb318b47abc2830e0d3d5616f820705793d4e32c86369c0f25cc7034f51833a194a7a3c235046203247a34f4f840e08c47a6c2db05ba004a7a5c2090b5a3d2611a82310bb2176c06484151e8f06dc0094e1b9406296c70d4f458156033a592c4c91649201e403886c9e87078419680190d6534d62678d349e8311cc24c4f3f8b5a177279ec417019a004a79dc2071ce13ce6397872b05c6028279bc98905e21cba79ac6191e6705342fd41f78e9607dc1af80ff002507de3a581f706b93cc62d585ad000d3cbe5c28a2701d601b2796c2091e57082c0034f29841616bc1048007040e3384205836906de17e453386190d113c9e2fd85f9074a05540034e7988ea39e45574f258ef62b72791c47908ee001a660c02b19813c860ff826b048d3c7e379825f04c603a40374f1d804a012278dc0c900893c6634688be9e2f033406082c09e2b10541c74f138aa61cd2788c40b07fd34563a28d149e1f101c1fe4f0d835e07ea785c0bf01693c260d3819e9e0f0ba4063872e8b87168c2e14f0581860d82781c0c7021d3c0606080b69dff0a3c1194efd88da2e5a571c54b0af11c86167872080ff12b4571807e9df718b43864ef98b5e1ab474f4ef781c601ba77ac55316353bce3a187049de3159c25e4eef88e2154c2564eed8d16193a775c5171d761bac6b34ee9809e0bfc1304ee78aa61ce2772c4710a8e12b2771c51715b93b863a287069cab187472a4edf8a0a3b76221864c9db7074c0fd4ed9802e01ba76bc7d30f8d2b8e0788ae29dab01441264ed389922c82768c6f90a2a1c6a767c46f0a2a1232766c44b0d853b2e28b8b729d93066c1624ec783c20caa762c2cf03fe09ac4d74ec38a2a154c6e68ba6860b0b3c19e405383fe09ac182805304912bb6135830115d93b0634787369d7f18743854ebd8b4a211a75dc2cf0df6145c10f87a110b62e9a75cc1db05891fc638087f09d6f189c3824eb589aa122a3b1c46f0e02132456e85530ec53ace3a5862b0e19312637d8c489d631a3c4f44eaf88ea127a756c5490e7213a417f8eab81360afa754ca81043d3a9e3d58ea5885e281272ec46f1cb93a8e2a38b3c9d43052c18e82649d3f066c3274e9d860e091a30bc6a10c2d3a6e52f84889d3303b407382c09d2f1d342a74e9580c20442749c17d030207440fd4e91852e1c22747c39916a92c76380846d09922c745904e8d89922e5a745c46d15ae2dbc59f4e89898a03d456e8e878ef615ea742c5fb0c023a0e30d83b490af2cf442b880e9d03200c42a49bb898a11b459089bb1acd39fe379811101b608942834e7d8b4a2eda73dc6ab19c139e621d850a9cef206419f4b81836a2e0273ac66d0cd6004a739c2911ce301041194687801e00343434e6f895e17ae5da85ea9cdb0bbc17880129cd70b841718c09002610543954e6998221494397872b05c20b8c733c4150025399623684c9091d398e055850a8fe311b426487f1091d39861b383bc9cbf117c2ce4e43857e06a41624e3995820b0c0ec8c789aeb04ec2ec4bc58426001a429c30703fe2f144bf482388ea38c428d8ddf0a0e214c28547658a5e1cac39781b70eca) (ReplayFast.packedGroup 6 0x45568aa91571132133448e5157898a132444f515592562464269889aa2a725fc38b88f50a2e23ea8a8c2e30025453e20b864ca29b004c1f98ce4a0ab3d3482a514b81d2038c162514983ba0caa8a3c0e3004e01d28a2c52717c5450e4ac85151275450610a82c49f1b12047c6513f82760a1c11c513d8dde169c89dc4bf097a10fc7c35139881a104c2ce500b8b4a402a33cc2ef0cf21cb256dc6fd15b544de23a8e79226b2f7428551339e5a08da898cadd091211bc494512f9e5a1bd2896c6f1046944ae2d38613225304bc4f75127826e08e2857c041215d44962d38ba8a1df0eac87751238b4e18445c0512181ce08341628c7f035206820abc211003a055c830511f859a3f3488ec7bd0549446e2888d66a2330db424c5117893a32cc0225115829609924c2c61f074a2612889c583093144466cd88a2a21f017c1324ddb91ba376c482510d8762001a19fc2cf067d25ae2d3896aa21720542bf5109862e0afa883c4630b3944160348e58a2073a1c24649df888603b44ef510187f641da81dd03b057943fe1028277183543f6062810ca1f7081413b89f6948f0b2c6e987c70fa6291a87cc0cb008d43de0bf817d035a07ea87ac20504ee401a879c01307161262878c0c5019a118c2ca50ef8c3e17fa876c433076943ae840849aa1d30e9c26050658abe4192873c7550af94396090811b02f5438e236877298d70a4c1ae835f03e631aa4fbc14f04c50b9e17389f69ccf2f8c7a080c91ccd437e86f8506a1c311d455790df8a0a02ac4cb4d9d8dde19544248d9ca1bb120c0034c7b85c231ea86dc62f21b30a0c38547e78b3a1f9c2c950d79e3e051c00350d58f12173c06484a0a1a704bc2ed4aff8d322eb457f50d188e621fa867c12d04610a9e39782a70e55349e2fd8d270bf90a864348867105e210415086388333066400e4ceb8c0217ec30883b4892b125417782f119d512563798237219212543c48730a19b0b0c865c0e5016d43263798043046d431e16b82d5002543164d1873099d71bbc009878919d5430e37789eb0c9e26940db840b0d11430605b801301ca0b8485fc191057942f637b86fb117542ee35186a5003942e616182bd1e03039478050b7857a0afc0ca90b58156004a859c5270a46004a858c4710a8e2b5a857c473093942b60968006a157010406280c71ce21bcc24d50a9836604fa853ce6d0e5a06d411b50a58dde428e20a8417093d3d2609d8f48a1430c1c481509f8dca4276183824897871b84348860917852d562cb859b081e118a4e6cb55139a092284dc47f00d942663a48ae4a12f033417c5095836e06d411c50938a2e2f62848c61b07b5423e4c4864ea11b1204009880107de1412845c2e305c20ab4009880107e614227dac6f91f693fe613185fd1ff217ea844c13b0469307660e86bea10f030480e5085a10612f4239847f008d420e00f806c98ff03b463f50818a5a14c4009507f89962b5a7dcc6911f72073283ec5230a1541ee183873ca0f3152c5cb50778ca619340ed819ea0eb01c407750738c9a19442db81d9033d41c6294852b1cda35ea79bcf370e5541be0658232a0db1d146894fed898a3fb25c0c3891b82175c2ed8cb3170141361498ebf117a2ed446087090f361d14826506b939621ac3488b069df7152c5cc4bb585261d2c77d44b18732133c7478bb5096141a637886ef01d637a2833c43906de0ff2832c3f3002614840528506a0c718742fd484d8c3e2132830c06904cd417e0978ce8a03b038c80e505d8186043282dc65b117d416630685faa0af145438b505581560b0a829c3a70975414634c88bea09f00247b1504d91760364461504b80ce001a824c0e90061322e14b8c8aa08f0c34101824ea08b11b42638bd2a0872d7438b50418e2e061c52c503f917a40f606c88c08db716240848c7d0db540ee0c18638a0732e6c0c38f90a06f205c433873ea06b2d745ec50338aba0072818cf910fbf061c6fe43e992ee1f7c1f4502f85263aca816c3992057181c54c5029915a080c455502788120ffa812c4c50a8e15e257ec26b15f9408e2368e810e2d4086006854296f32de4460501f91de197c474501d804e02d280dc8af1156223c456901984de0c046e94ba18c1613445d050178c0e181448a4835918222cc45e883511613c664608f19117931c6638891d0a2a24da80ac3d107a61062809c431080a1192808c2f70a1a1414807c0c10826150a806c0f1189d402e2ab8b54a013134c07a8e871acd401e0a5825e810709c404150058222044c06180090129400e06482fc81f3131423686050732112c07c8ad68eeb09ac26281ff00a203d43ba89bc80ff07fc2368051099209b44de87ab0f62297c3be87fd091a143c03f4ea99d5226f2800c6570c9a32e27ffc9111eba255a7fecba71ff7216c3d08e1a9ff303a44f64fbd801205fa7c7c1df00393e2e03584bc9ee33aec44d4c698dfa31a2775c6071ee10fae2da83ea9b3f09bc7c74caf8e023baa58ec1ff16392f6e3078d9e8d6309b45ed46af842232ba29fc6af00361ac229dc53b001e14fa634c60b18d13a6e37e8e9a8feb13343fa49758dee25d27aec60b1f793a263808e889c2b132470a4e5d8d1a3e2a1f5c3eb1eb9376e1008e5c90a709ac429444d841a11324ddc70113752c761368b1c9b371c046cd4d9f9bb6367a5dec36d1779))) (q (q (ReplayFast.packedGroup 6 0x486c8598525092e146c23a8413079e159425f801d07aa46ac192862f245548b61738232a4573dbc1c786f50006001410b8293245304dc173823887ab326c2b280ed0726104c1e7921b08ea12fc00e81e10a360f54859862b1c923dbc8f782590649326e3178c9a826304c40034c9b8726104c90d84751c260e3c0018c9a9c931d2c72452278e9e2a92912c01b0659381e8b28e069937326c2865223803203945ee850ca43f1d146844bb19cda2ec290dc393082648663178394a3af166c1a68708a363458438b885b10aa2f2c52685bd22f61cda703caf10fa61c5c55f4c9b8182039405a43938726475c64d8e070b92469c90c83832362489491052199c0e189490f8c9b23ae480c90d51b99e9a08da703d1b92362326c90f8e072416475c1c99219244548969058006a447384c90d4e079936475c0f08e070c5e384a910c9c3000d487e1c991d7193648764e18f8d000d486e4ef8e06a3a718ac30d86b49c0f193432886ef0572142a64dd1d32362475c70385c9234e0e4c1c19215234e326c00351d3a3ae381c2e491a70726474c076921599c600728e9d1d71c0e17241c98f8d0c4a474a64dc48319360072909c0e5000e120c28351d3a406484c1c64e079c0e0e4c8eb9215236211d400e91d31cf148661bd8006a42f11d48e985069c0f475c0f092110c5e381a90ac2f7234a484400e89ab0a0a338c2218f7b002241ca909c01120ed48460f0818f20e5483e59a8fa6a41b270c8f58504a417007421d8f7589063dd28c4c74d23112d3e1058b4ea3fb464c23691fca4131c6c28b892318e62492903d207124e1c0446152078df61be4459511f8402447a902c4690889480e203836907194806475869111dd475e31391d6a3ff131c5cc51fd8cb624c28fdcd9b11513e261028f8904c547e602c8870a3ef00b400344b1924624644658907124222642588924a3eb23dc47988ff1d1e240a8f9c20105920a928f8c9011f4e23fa8f6c13722fd475e8dc91d7072644dc05982b723d947be23a86f4a3db11d48e051eb86d2001a8f4c2050469478685e91e0a3ab11d48ea5051a0a222f28f3c95d11b6230c49a895911521a643588b370e7d47961cc8a98a3c7007c00351e192a61bfc46151df8e9628a28eec4bd173a007403483ad000d475e8dc91b108ea475c24d51db8076001a8ecc069000d475e8d09136a3ab14248e9d1a1093547461b383b4a39f009c03751cd92ba1a644ac51cb921e234c4a7894d125a12c445051c9851a08ca1eac3d5081a11828e3c4d1125547164d5850b238702cc00351b9a3720bdc1c989ab0a1602cc15b91c1800e0db437a51b987260bdc8d291b905ee26b28dfc9ab0a090a7e4a9895d0b460a7a8dec39921c5468601091a0a377142c00b91b98c5e188a8c4c709069a16728b5d16122ae1ce4434886717961f4c55f8cb923112afe55f89529c4732e438c4abf92ba388c4af462387220e540018abe8c23003c00882f887270e4c30891b1003a45ac8dd8623237146ee2d685d3235d46e68b583930c2246c400e9137055a1cc423a8bdd0a0a1514109831905fe45b486791b7a2c2180c31691b712a625744af88c30e72196437f8b14a36f32e485e873910d2219c5e587d30b7a1c648dac8fd059e22ea8b5c3930c2246c48b5801ca367245c4ae8959126a257c45488db0963014425851b181da0394557516b8c46005c8b58610a3570c7412a91a38e9e1c228b5c4750002468c89b5165997246ac4a946238b6e469a308c393000a45ac8b285ad0ba646bc00e80b101da14245ee83f3033a0e3432786110c461ad28d7c21303ba46b60cb8128a357257432c895ea3531ce439b916f0d2245c28d3c1e103b2193a8b5c3930c5e45aa8abd15712a61bf4493516b800a0e441c685ad0ba6003c203916b234b03b40728508a2d7000400e8a83016a076428586f302510e4e8b58393003211d40008e792347126c8d0c0bd016946762d6919ca33f22f445a88b9118241ac8cd519d841e1bd28cdc8bd116a22fc74788b0a333025404b80c30095465e4a288eb11fe22f46f888a2a32b23bc48188c11292366c4535193924a11b4499519192461694490518f88f612ea1c9c6270725463613a8230a317238c23688e0872745ac00d8019000a000417f860307260bdc1c8800f002202d419683290c56186c28485450aca15742219073145245843a2829f1972455c39c886910ce2f2c3e991898b7a1c5c8acd159123d45ae316916aa30f21a439c5185929e24b44a6890f07322c228bdc94f0d3225328b5c21322d611d44e7821322d611d48b68e79055a1cc48bd85450aca10ec2ae8f510c5e180c8b49183219f0a3c8675169922e45a44af5183a2c232e48be8e2910d22f2c59990bd0b7a253c8c0c92d129a3a3c487517f851e08c28beccb912ae256c4a8893322ce1a6437b8a98a2f745ac23a80050a0a0fb48bcc62f071d45de8b7917322eb24d42a5894aa2e745c406c915ba2b624b28b8c9450a9624ba8b7c9330a9625228b6c5b30de945ae3139164a2d324d44ae894b12b241ac7474e7d92ae256c8b386991cf9459e4ab83991229459600291638c5e0e4257fc94f15fe253214fc95f126a25744a989271296196437e85bd053e3f828b0cafb129e16944a6515f917a036445d515d9116219c714515b8a96250a8acc5171285455e37b86f9123d) (ReplayFast.packedGroup 6 0x458a77dc91312b63bec4a3531d82c2078a850d0a111b14c6e47f830711a94c5e9798924a60b0b3c6394c3f8de61bbc98b4c1f833a0b1203cd30b04ae081c98280790826125c8598f4d187e46e203cd30508ea126c01d800726163f1c60f862d00f1468e10386f480f30a3c09680792345472e8e58950983f4c2c9828475040e38c401d8c1f25cb45b40034c1fa60a38c401d804304ae11d47af930b26364c74709838f24da1e2c972840d0a8a15749658aa1000e002c7e382070c063d4400e8197057a0b1c169822f04561f9c3a486f523664594091817722fa07948e586f722f2307a98ec207070a3d3400990bf000d4c6e10392f8a633081c2d9812d029246b298bc01d028a46b298ac8830a2e248a989c4ff05894c46058855f0a1146b68d6801ca61f3d44003530d8c9a4a8c35a52cba59601ba663c01b198d4c2e98286270c5e4c2a8c1c08706b545ce8b4917d22e6460a985ce13071e104c97d530981b223a2983ce1324f94c163139162a607459c499530189962e6297fc47524fa44dc5ee801923414bf60458708a5f711d493e849a96c34a8c76f8b60a5f3172437a52f7998a476a97ac8ff060223521e0d1c711be23c447388eb11c223bc1e088e2a38f351c48491c712314a9e9538920a5634ac449a52f392be145c4a452a7a54e2562978c23704620a440234bbf8de6142c3c58bbe8fbf1f7c54f52ef953e061c5cd52ed8d222e6a975c71b245622b45d388dca5d348ac95c88aca5cf1c6c38b8bf70cb623bc54f8902a5cb11ec2ad8504a5c737f46c68734a5c32e6c45752df91be0c0c47952dd8e7249a434c92cea5b712f496cc43f076d4b5e7e688bca507334c94188eca5ab120c0a852d3804e001a82dd05b1181138e23d84e2a5a323c4473851711c14b3e475830311fd4b2e07592caa59b0c1c46e52cb81c61422963c55f258e1422964d29f0e694a0e58d88eea48b4a0c5cd924511cd4b1e06d85989dbf0fe476f52c583d606e2196c19906593b761fc8edc9b1b363448152c3817e2efa960c3f90aba1412196c64f1f1e0cb295fc945136e243295ec92f1642228a0a8c01d02a2001a530c915114e23648b38c0c8783112c1cc8ee314c20f0295dc8e325622dca95cc2cf11b9321605f8c84a56f232456b88d482a31bcc0a88266a56b248448c891d20fe241a956d2ad11c14ace3798ce913553c160648f04a56324ac28b8918a55f4a8c00e52ad859a22ca954d2a911954aae00e8ce7000d4aa618088f4a54f145c4a252a5850e08d2951c64d03b6194a950c8e91306234a94fd29d0d22236466688eea53b23ac66688d4833f006c0cf529b926a2a8c4935299825604a294bc0170d694a560578006a39f00740a5825f04ce0a048e75293826e08c2948c8d301b22362947c0d9120549d67e688b8a42f485c89b927509354a3621e8bdca067157c819528b91ba0c1c4625289a3c612fa943c5b70332193a942c5b70326194a6c1c0a5015e360c009528391ee2c1c47d5281802649fe01c8006931f12fc37a8069131d49f628292750a15360e6c18006a0532f9c814527b9262251c93484a4a4f3097c0038151003949de18688caa4eb039c8d052738aca159c357801d1bc6001a938c8f1061a236a937c8e9060623f2936ce13071e104c282526b91e20c0c482526991da0c0c48052678a36286a90bc505242e00645ee521b860223f25ecce490e362f645fb51b791e2252c48288c31be222a28d8d01b1171095e3138256a2f345e4348868f12a945e64ab869912b50e4e59f88f284af095c8bc8c330902488c1b6836706d2001400183930826143c17f86032436146c24b852521660dec3169165236e365430e91692362470410390bca36f07840ee83190c021d3c8db816f0e1146de18c82ff2372497c8db82ad0a8a1432932c28b0465498e2ae8444a2f30e4c209825722f217242e98e0f08ea49526cacd95173945e61c9841322f14986310862b071d497e0ec81d30371497632d890298670db41b484810ca6469c4b982b90a1a03b4619525b832a194a92cc9310a96251a92bc32b244703b49115255933e1bd2929c6f10b6e46aa928c9351186236c35888a8a373081c8dc524fa34e0654327865307f21ad2926c0e90039492e46b865b11b1492615a82a9037148e646088bd116248e445a524789e6193422186b4a48b2c1c47147bda4561ef45b95243846208e410580469e571bd46628f2a92cf1d144b352418a42004a91fc0ed0aca2a0c00e81e10c0148f6493846d126948ee48389251232248491cc399178548ce9198922a46f23045c188bea46b08dc1188279008d48ce7d38920a44b032c066823684af189c12b521580324892908c27723d144fe47180511125326e8cd88c09933257448b893512b23a3c4af43d585ce44fa196c129000d095e1c98257193603b42799211065a30cc4b9432d84ae0e4c64d84f3242203b490a90b31932125c28d84f509e20f54209838f07b215bc1968007088628fc32880311e12069412a825d02ed48562098a1b1ef6001490a52318a96410a64cc193003a16dc64c522f9962001a3dec7bd054548ae16682cb115d46ae01880069c9323a454f88fc84af0e4c20983cf0c06486c23a851b0a4a42cc64d854501da0f542b7801b086a110c194832d1c9218bc7b786f5040a095c300918322d10f5664d80ed0726)) (q (ReplayFast.packedGroup 6 0x48dc14d82cf24b90a6e45f8ba71201095e14e807908260a6c1e78b9d0a3618b4292852708ea143c30182572616000c1b4836d06f6143405a8019261a45848b4917d12ea4d2212bc29d00f2104c14d83cf173a146c31685252166125c28782570c064b148f0923522c2381c4339177264d48d68599235032a264a14dc079216611d414e825707064c2c14d80b3000e084c97c52c5a372081c0d392c4a4cf16844db5235a16647d437885b72386390a8fad25b09f647d214dc50d0536390c10a91eaa42f183c30d8394835306a4329429d8c5e0a7403c84130c4e0e5214ec07909ea095c859829d06f6485a14ec0790a4a42cc24b92670ace156c31684f309e2104c2879235079e0e3c7b79345097e000c951861d05394d1e4af86f712a14c7686382c0a45347849a3429d8c060a74381874f263a48a48f0531da2c2151498e4f259e4a2cfa933c0790826499c29292198c4e486299ecbe511661bf445d481d8e8a2072933c0790826189c90c861d24cd4ce61b0870306b5499e933807921664cf41bd86270c5a1514287860319924ce48b09169244245e481a9349a676253299ec07909ea095c90b533980f213cc4b98651032a4c2a933c6270c5a01e427985450826143c30192670a360db4819839522ae4a8c30d9161263b4c9c7038866a46b01e427a8257070642cc90bd30b23eb0a6c4ce8e42a3db076c0eb860093a30b844e851bb840a48d28d0c69920690a6e1098191058901e603c800309020da41b685d3053614128b9d1a11e163bfa8b5d1c711e2245c4ac89351296236c49383990a96080c8714abf9bbe126a2e9c7310a161e2c37a82b11e150a6e2e9862d00f20da41b6833d05350f068b2931d12bd0a6e8b9829b06d2120431391ba853f45849a7429d8e123a44141806c85371514301903322e64704313829f22ae18bc30e91c722c245e4993917d157e0f04910916b10ce0a6c14e882f13d24cf28e0c5650ace00728b9c481242d314e22186b29657157c00e481fa3ea24022e9c5d326a201e41b484810a1602ac316854506da0cf412b881f2672189c2a2836d0902180c8ab9348903f12041b4878b003a159428580ab103e189c1b686032695207e301838306f60dfc009861d22e6081c7a691ec8ba74d4403c83690902142c055878b0c5a15141b6833d04ae180c8e08c530ba645948ab862f0c3a0a4c0f69161157e0b1c1ad80f1165638a498e8869103e4d529abc8d10a2e232a98ec95d122e249c4a9931d12954d564a791590d1e410a595d15712b624544929317129225442d184d11c0e2caa629c0050c0600742b2862f0c4e18741ca91730022081c1698c52a3834d4403c83690902142c055878b0c5a15141b6833d000a000c12b860307060dec99c801d0aca18748b9820723814d4e492893311b22c744535163840e0b4c1459162a6a301e424083690f16157400e836d067a095c2ad850b015618b42a28603267218bc313861d22ca455c8b0932710d24d3e5e58b33269b16f48c2534ba2ae15149a4cbcd0dea081c9a3d2af22ca21a44338bcb0fa60d044a98951129e22ec98288fca673180c1c1837f002618740f4853f1b320b1c7a69338a2c70af40e7835c8ba7174c1c090c722c6004a9a2c5671b294d0e9a0890909aa226a9a0c4c70992225a99fc90f123e1354450533d921e247c49691bd1299285639a869914292bce4658af31131486e90d88e8a5bb4b7439a531f8cb24c762d1868f18d14c0e18388aa93431cc41bf89a0a58b3d3415e52af8e72285458d90a0a2c7063496250bf91fa296446950b588da2b5a76fc517208536660c6931d037128564808a5911ad0cf6240878b1dbe4aba196c8c1129224cc492931711b226ec45342b383fe366203cd31f00f2189c317926c80f342d4163832d263e4c2c03c82570c0615146bc8f750a161e2c05582b1056642fc62e872b0e061d043a186f525f2167c003916d024614fc12f8a150aca00740f181e50c5e0cf25d2c8d71aa2256c48091790d86218c83d433d974a45e439a886b10de2e8c3b0833d18a21b0c32c890f0896250a19ec8c111b24284481826b06792e964a38d5112b645e45d28734942b0b84009860322c60e148cf9221142a4cec37f9302a67724b44a8918520d6250a50ac957128a24bc488931b0896132c50a5303a2f21cd44348bcb166646145848b8f0cb24c0a910c955122624c44a3895b22f241ac4db50bfa6164c7c85a832d1af2142c1588079058e48848b685450c0642fc97c9339a3c22afe8b091790e6a21a44338bcb0fa6388c55f526191ae24c458e88a4a17f0cb49858079263e42d46bc850b01563dd4310862b24c20e4400890bf05f94cde32e8888a17f1d2c6848045093542d6196931f2616095c99b920d216a084c85f5337a442084c15e932d824e1bd2910cd7923890cb698f930b24424cb44e185050a0e437c4ea80b103660fe400385b706594cb612b930b265a471412b930b265a4c7c5e09335933a1bd2997c99d084548869858257186a4cbc91053338576194a997c257261630d499791c4a663194c15d86f4a65f14044ce82bea65b3d442808c1e97831bc42808bc0986b084c61a532b8566194a60fc213183d4ca60a281e2a64f45e439a50b58a0a141c20390b4a64b235c1838900a64702c41624c5196361a3c6285321832204a298fc62708ea) (ReplayFast.packedGroup 6 0x4dcc9e387dea90f521c181887f0ff30e643fc548791ea23dc28b947ea90b238c47088df11ce4b44a3f547788f651dc25e548390aa2934922d27b0d3249128f2d1e5125552064348bcb140151fe2a58746a8fb455c49388f511c2248c48f94710cba40e2a3dc00300d939be73784af02821fdc12f81fd102d49de93b88e0a8f311ec03e947789763db484354758d3224c2a39c699122551c634c8922a8df19ec294872aa8db11d428d8504a10f1414843850ca8d7200427b8671250951a61808d9aa8cf1bbc27b914f10c9408e28b9022a23b080c1658f9106024472a32c67d02661772a31c8f5146e22baa30c43d07fd517e4a380f51149484609d9210a8bb006400183f5016a14325f5c1b317d5516e18089bca8b3234446588ab1ace2242a2bc8bb0b4222f2a2ac8010e4e514e09b8b02a6eb110421e9374a89f39d431e8521289d514692090650a09513e0528508961b009c586850d0812141aa26cf8d20424e22a25c1a713254e261fd8f8d27124402a18c5a92862193a214c2870851512609a8006a88f0fe442454458b42200aa21c3f910c9407e06f80e9012d392680f8e48a883141c2ca901d020e396a80fc7170e36407c32f82cb120550fe143812d047148b6143922ca87b255c4a692a72877197c38b542ba32650ac46c514f87e6453aa1cc00f082e2c62a1bc927126a2c9446153a989064ea2a1ac5a9269d50ce204850ca8633c242ee542f98fa4d3aa16c2cb0fa61ee47c882a30cae375aa15c203102d50a67098504a84b5094487534b89ea4d2aa13d31512b950964a6891f216a24b2a11c8eb11c6237c8c58ad6a843248448c9267120d2f665ec92d122b24c5432e8f9111ea424c47d541f99ea001aa0ed22b0e31506e0ca93b6867b16d41fd833ca83328148d84bc98dde02cc5e48f82a76f193c37882c4a6cb00349b2537b922e4dec9db5417851a02640b88238909712044254fb1926a4ac447b8a9f11c51a4e02e8006837f272c5d186931f6206fc360527da4fa3aba3e6c7cd1f4d15d610094051a1e200c41c87e90d7e15d46b35415931214aca09c9a50e5d50462369404a81f126c9e7940d9bbe44daa05c1951f055026400872303e60d72a03c659038e4c9aa02cd0f1a59500e59a844ea80306cc0d78176a7ff0fcc4d153fd807e38c29fdc6710f8607a48478653087a1ad29fcc47b21ad32260558c8920a9490e14382e90a4a2004295813724854fde1f683ef07794fd639891c9007a2622838d0711e6d4fce84a90b2a7e34efc85953ef81b2252286bc4810906435a9f6c19d02514fae2db8128a5db257c48292ed11e14fa606180c504654f9e449889525da229a9f2c92501b2249a9f1c93301b224d2990c21326414d7628680cb26b94f8610982c2a7bf076415f53dd8402200a36dc1f10d4a1b6a58cc505163214229edc18d05794f6623688caa7af31f4352818ea7ab431c18c8360a7a72cbc9e8c2150de94f3e23a8498a79b200427984f527970b840ca925b0de20b0a9e4c8e7040222e29e3c9090a9624327e1c20f1f854f164568dfd115d4f0e10683172783431c85b466588ba19929dfc2db026e081c1185101800a16d488053bd8256064c0dc53bb8b6a0fec42453b991d62a7c47f53b791be2a7c479535f87e63d42824c21526be412400e53b58156143282ac20720aa004a9d9c6ef09ee496a9d8c47b016608549af839d058a4ebe2b393ad8336007267ac5b7042633d29d5cf51186a0fcc86353a9842a4d7a870d0b321c14d8e2da83fb26c54e9e1038f4d216d454685b8c7b22a14e9673687308ccb199491a93a4909716d442553a58cca0fcc28e8418a747200486f53a187e6106203cc603168a01e29cfc0db017604329adc04f04c50a8643382a126b54e7603483a3000d4e6e01d8eaea7334e6409e88011bb14e660d986690b5204d473683f320ed4e5e4008730a72b256c4a38d510d7d4b8697088aca72745dc35f539191de260c46c538f8032157c596538d906621aa9c5c54b11ed4e2628680c11ce910a609d85a9085217722e8c05b000d0cc62e8833092c711d44b1536588ea010c9b24eed8f7621a4151873703063bb29c3c5cf00f14e161668aaca707431c884469788961a5a9c0d0df0a121bcc32282c2a6ff1ce439a90a10d224c6a5fecba317f944261069108a6fb42cc557537ba6e6245a9bcc3ff1ee94dde05582fca6eb0de40035373920e145c4865371922e0e6449a536f856e0fd428651f58b5206cc92791f51bb1496617088009423293450891711f4e49624e9c213058a078c4e94f83842a3e0a9b6cfc7027a20029b5c48126d30fec1bc864d08824c329b3cf51033a04a41fc864f03be1ad2139c2730e6d4d96859849ea68b081c059934513854d8e1d18378a6c31204283850501560fbc009535f8166270c72182bf0a1a42cc92080cd26bb10242a1497b92f6001a9adc7d318e54d662c983590b294d5637982c4a6a33c5c2a14e9f8d4a3a7a920c51d24814d3e1fc86a30c9946e609e91b8a697390c859534987ea0072810c01120414d1628684091e9a4c2e56082c303b2068297cc1b305f9497623d850d016606440c68007075a486291ac61d00f14866240801d0162143212bc2710fe101e612b8079082648625aac01901ba2d528bec6f309f2390a8bbc91d0896241a703cf4d040e4bc214ec71b0e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x4364a62c87722aa455ca6294d4a99f0a5ca44c1c10e153dc6a4382011ee2533aa43c8b5118652dc4575373a6e6521ca4454d784d2455ca6594d711e2237497582cf10b61fb43d08caf112636ec814821ca9af532c134915728330a5c1419418a997455c470829729955356a5c88e0a9a7034c65751fb920a49ac8fd4db79b6e4baaa68c8f31d6a2252a67c93522ea241474488a89ee34bac42d884108da3dc447b54cd91d625644a288ff259e228c9dc8ed71ba5506666a9419115224146cd88c2a8334bac42d88610f421d84a0c54cb924e226447a88b325d63b5c6f954c990b6531e5e58a42a98b531446d893522ea22a44828efd84063bf2a62ccd510ea21e43ef8a9f0a96218444d876104de374aa61c5a11a2152e6493891911ea52de2a587dea93723ac4ac91710fbe23faa42d48511d151fe46488cd28fe234aa4cd4992936150aa4cc4172931526e06680c706c9526620786dea8731c140e0d499038211d4292849b155e126405e923513124bfa963c8e3123224ac47b8d9b1135465645d8659117d2f0e8ca89248383189c0e049d78dc62e641cc854b17860c0c47d46799b5651bc73641c1a932070433c87430a3e2c3c39581b713ae0bcc062859693af2c3c28f882114ae275c20892c7163119e6a5b8678a843238445988f511323064910c2c913e5479649290a1232919e633c81c12932180c317862d110e40a454891c723ca23a4487891f128624b4469830d298547968f294b89523255c49289510b421bf45484679a93218bc14192210c5e51dc33c533b91fa23a445d891f128622841818d9a9c8b112c07a87829a2734e46f9431f900214ac2948283103a295c0f9940906ca0c7c08746798c5e391435b94990c06471c33c894d121e247c99d8943125a41b4236926f0ff119e631791c71c8a1adc0e094990cf250844758921128a24bc8b8891108da344c6a592e29a271adc40e87451a26195c8b0917918d1508630187d58b4219e48e386912486220ca1c942108961f5443f5439916a03e445851e58cf21adc40e87451a26195c8cf917924861684a108c6923c9508646f8909278e5042921c919123a41aca104e4583825264317862d050624944a888c11c8a48863a1851f28f24882722c9570b421bf4477820128ee2a4648a894909a224cc8b7916721c519e637f86fd11650706a4c86032872070433c862f296e471c3a988eb124225344a288d5125e1bf41868a908ea70a9ca4d8753248519e60e09499054e180c4778957124a254437e85a10c5e52dc722891483835264a1c82a70cf2070447f88eb1242253418186fd0c5e52dc49791c7105646a2a1cc7430a3e2c3c3958e6d081610449639438a48752e499d47538e8a1d4c5379242a937526c838906d0e86471ca5c890f22b6247c6a2892ca9731a44a6088e311be52e447354c18d2230644348bcb16665084a5dc6fd1485526e15388ef124a254448a86fd0b42391615388d904062494a15919312661fdc2638557216a45e48b7874320e10706147862f29320a9c3018679296e526c0e08e450e86147c910cd1921ae2e52722d17922c24cec91094bb298219645cd8e4510d10706a4d94b7293219e431790710e8651548e38f8d07220704487926f123e250c49694c388da1fe20e0d49920e21d0c31786030382530647188e111be239c07cc54b01f152fe37e8a6c8383168483894550e8619e410282a70d2252ec5cd886917962ccca1085e90dfa050450681c101d20ca400d8467297a195c4ff54bda7424e92a5dc69111e623dc47d94b9a0d6499aa4dd4b70c5e5264153949b12a152de3179476a9371684a4c82a7124a1bf448a86032326526c49954b5903a1d14145882105d21d4c4008a6f036a4254a5a82308cf3081413d881d0e8a1d4c20b8f47036a2002153c7410cf2200415354b58046011aa4cd499110d52ce4ac89210df250f442d88550f0229344a2892f2352369c7ccc2ff1f31526631394988aaf155c4db54b187721112a57d3e301b224548b3902a97fb2ff498b83c101b24562a48c4d12922216aa56c47b0a0a3db425d4eeb874e0e8c1ff908697fb45941e087171dd621744a8890f12862ff44a754ab83ba0562a54c69112bd529e34889508127024c2c78708a52f006494b54a591e2249c4a588a9120a230c9358d9a906b20d445d5437a86e22a2a51c4170d1115ae2d6856aa943082465d86f502465002a4fc35b0e9d513623a851b09313caea268f2a9cfb120c2409448983b232c8bb8c0e932b471c8bc8e7d293e196c4ca804f183a24344838909160e30860c38fb4983b196c8bc8c1d0df2247441e8918932b2834550814105fe483c4ca4c1d8cb645e48e394a11706307442d844b0f022ccc610892aa943196c8bc92b1107a220aa4fd22112621b9c77d4e7da38e24cc8c9916f1cf948ee37c9277247552765998781123a24642a58e1c866316a49c3827b040a2eec1988483090251242ee4eeb81b24f9448a8eeb129139be550804f1cdd526e2638a6c983b307438b5499911a18b4a4b5309a61223ba979d1c725e6243c4a8891f128645648ad8e8b12594bce9f193e501b24bcc48a916f0e8d319e4a8894f128645644968c671fc1525e442949581b2222aa49cadd01a64ee2a48c7ed0915523e3fe8846a91b131c2678898a917045c003548991fa456c3ef537391e6) (q (ReplayFast.packedGroup 6 0x343e478892712962414461926b1a1d36de23d84bd0b52198437a85d90052046c0034699a912095c90393b9052e481c43e8db71106145c26986991125491609d8b0306ae060234cc895114a1a649774db7a40e36da8fec40b0bad095e0e0825723fa3d2e145870a9c2b0d2409d8b028f2b04d47a545e5898a1e52127c46d22aa093c47588e711de2314449854b0d22311439a424fa2aa11b4127894511aa45c495e8a1f0ea1093e8aa95030d224914434824f040622449ab8e14849f21a43c087ad08da21047c9949326ae227c1868051095e17941275503a9262522a4ec6910c1252728fec257038247f4a80c27f0e1553fe2368f93160e220aa7ecb7301a62c9254fc89f153e22928fec25710b24e148fe54fb924222cc465892524ee226434886b1166e1cda9c2c74d152d1bb6376879104453aa61368ea8a3fb22348fe9385299f2384473949311c54e168fe9207299e24bc9588933119a22d43489384a99f47f443e88832927131423685170a963e4c94f8b06a48b2c1c91dc98311a147f65da82569e57247445988cb24ee22643a88b370d6134ae47388e3231623b454fc54b1a5d1ef63a58a9684af070452a825712b2241447881c1240e230c10082c91e561ef47cd88a91c761e7452692ec8f7b241447888c30592481c4ac88db04d634ac97642578382095c3b8887710f2070442c87bd04ae533c91d91fd051e124c54f523b892648ea8fed245292653ec8c991fd0d2240e2a7dd179173640e443486572496080c420859f1ae953e609d828f1e9606040be81ef02b13fae264938884af070486c887710f221fc439887d245640a40e08257299621c278cc8c11e323fac45f549392aa255c8bc8feaa48b2484492892328e23fae32d90389e57533c3de4eeda98a09bc4474ee3918a3e544494dd794be2b7254fc5a91fd51ef644687bd12424a9c4a2892f0df21314a4947bd83821ef477687bd153e471c42c81c119a2375c47388e30a96491450f94229baf070442c8a9f0f7a334443e88830df2145c6eb88f728ea4bba6ebc46d0a2e471c7954cd18b5219842eb85d9240604f409a90768f7b07043de874f1eae481c54f8dd7238e33446dbc8830a2e36da3deca9f1bae1ef442c4dd7a40e471c47392d111c64bac2a5885b0f02508a3ded1c710fa220c903851725d6215452687bd0b5249123dec51725d621545268ee311ee22d4100830325de49143de868b0cc2375a771c5171dc64baaa7bc5a90cc252e62eb85d9240604e4097907699a3471c48e8919120e4aa43fc846b19a13b8e42d87ed1dc54e263f68aa2a0df04d44f74feb82763d246ba89ef0de619b49c44fb1a5463c243294beb852e1c1a54fc877038252e45098a9e959b13145664a9fa9722a7c13d820529ba2fac83785069e573e4c9224acd8a2e23dc463846d1f261d4254fc1c110b252e45668a9f1ddb1d3c5884bf79fd646a254fc6f929ea2a7c49588fb11a211b4165830129c6516c101859f0b4a1eb44a386611dd92a7e54f85a90cc2175c2ec837d026a43747954a9f8a2e1be4a7a915529063ec438d8a9f08da2fdc46385a50a962142566ca131232247447088f50606129443688150a9645546e9889904f60814a6e80f517d62b342bd54b990b252e490388e111ce4b4447188dd115a4bac2a588551d1229344498ff3199d52e60e094cb1ee1334648e89192972143c6684f71a40e4554a7988830a2e3dc43738acaa9eb227c44a889b296f145ca5b54f3923a246447a88b329e3226418194ef9be634e425254ed852232aa5ddc5a917752b2e37c8acb25d553aea2d889ea9d30a5c6554dd3a552232c47a889904de374a795c5a91e55374e48e891911ea232c44c8dd329cf2b4ca2d485990b22232387c74d0e1d21664438859292d539613d8706a8b7080c137945aa9af03648c940dd81ba043242cc859299f1d24a1c54cd91ee34462368d10a98b09ac1368894a0df14348108409212e41bc2a1549b8c0e2802a4acebb112537562d0888493c3247c4f0892290b3455c42c9489052637549dc949a9bab0a4c9f78dd505260a3c141829723ca036499d4d7f9afe21a29f7c94b12864fbc4a24f5d9eba1b9c5e95411926a45d4a085419a92a145ca53892d1c2e2c1a9f2d3e5123d216642c8882a77311ec1348959254e4b3c9dc94cd0fa636ec14890290f1e235242cd489299e21646eac8f1124e2414935828f1186343e6cd8297115121666879489299e5064a62887d22ae145c97588610ec2216c3d6847b04d212f402794d7115e22b46ea8d3110b1531623d827b0522141c6c8ce5b0979343ea4494cf2832455ca4d888322ae3644478892712a624d48ba89050b4211b46fe886910ce21046878203118609ec46d4d91851e364428b8283052e531257ec7ad15f9538e10188170f56367aa4dd2a7293553862368dfd29bf343c4334d91a2ae238448f891911ea22cc10082cb06061684252886910ce21043dc846b1b212fae05e8233046a18445f54cd18a0e026c66854dd840a120c2408f1f29162fe2668c51726ae23d4954820305a20b2c66854cf838228e205ec021017a011aa0cd4191105532e14b870aa833533ca1c874b0a1e07043859419051e535c456541983821c2c13494390e96143c8ab94db2832532aa6dc1c114a953660658efea9ab1bac24654cfa8721d2c28781c1299e) (ReplayFast.packedGroup 6 0x70452a81c104ae312c05a8ef315220234a3b42f7a5be243447988b11b36225a0b9c90d11e622c46f98896811b11ec77984bd09761c2c38290870746404c1f98a9f05ee0f8c141808d1cb605cc602850710021c9c39193bd0372001c325802918592a7e2d486691c1e30b401482510236085a548c257016a41b462581c115fa471c78f8a91124224bc967894d08da46a437e8d4a9523312c12b80b520da2bf454f81c11e3e2a4407c8a131a8937464879017298135166258257016a41b457e8a9f03823c7c5488dd11dd503e647088e711c6237c07c88e8953f471c54f895695232a4444387d5a5de471c3ea891f22b6351448747d5a02e1f52548ca9111813c7e2d4866929712bf60e08afd1426095c05a8afd20da312c8aa888b1ba23bac47588e711c6462c46e8893118a1a442a58c4520f53bae8aa8cd51b6e46a4490892f22e22354434846d0f024af26e8c257016a41c413d820529ba51542838505017a0fcc73682329b6f1a4460c88690f5a435c43f869128812bf612b80b51896070457e94cb154741b46888aa31b6e53cc6c68daf0d220c0c88889449547455447088e711c6462c46e8893115a152c1388701154640243f9850f0f223df46ec4db78cd216a42eb85d906fa41b46db8df5291628fc37a82831e3d36dea799155183233544348ad30fda1e046928d7f8e022a8a57ec1c129964cf412b80b520da312c99d8afd110e344499d933d050621dc34885a129e63bac45c88af116a4b842a583031b6e21a47dc81fd0f0205049ad8da695fb40a457e8cd529e646a4569886910de11b442087610b42465a688cd1111dd35c62d486692732176205ac1c1299602d2641c94d1242311e4a2895712aa3a344884a9f929223bc8c989331206245418187f8948b0c0c5cd8d7123e5275e377848113dd02d652281c1016a275c23d8507188e12f40138f31185a094438549d7a58e095ca1c874318961fd405a8a4504ae50e43a18745189633548d4886f0ec2275c5698dd1058e04ec14791e893af312c12b94390e861d1466a91a910d21e042ba87ad21ae455405a8a45038211b46bf8c83040652244eb88a30dc22a7a641c74311a2152c64192b693af11b43c087ad0e861d1410188412912228c4eb942aa913516c0288da711f550ae44b8c8382760a3c8f48725190639b28f4c23104721bcc05e85069aff33548d488690f5a435c236886f0ec21e048bc9029232e34943808d7f153e169480ec6b111ad349645c888f115601446d34575a2aa464c49988a722de349205aca45016a15d423d85070a0a02f4623827b040a47a4616812d1b230ddc2dc4c4788f636422bac0b5148a15d413d820529ba141c28286f5017a0ddc2dc811d046915d612b94390e86455405a9161148a1d1462581c122f21fd460c857510d2219c00887ad274a435c0da81b11fc2311c47e88d31142516c4964c47983221a4599901d125e07341478c46a03b1e0423694889fc3254437e942a8feb455447388e3231623bc44988c511da152c6228fe08aeb312c12b94390e8a45e43a1915519aa3064434886f0f5a1e043b08575058e407486b8dd108da1fd4a44d48922e2531e95e88d48feb23f44a188d31142456c3fa4dd191ee24ac466889b04de3742a44c6050dfa531a86bc91911ea2264a2d88caa03b25248c989331206229c8b787f511b115d66258257016a29143988c130d062efc28480bd1dfd02d6522825728721d1462580b508f6141c2829489001a407425e40b584ae50e43a1874526764cf48b08a45189645e46bf828321ae141c282802f2912003480e80b501ca09840fe8d2b29e634442ba8db70cb22402695cd2b11d515d6a798d111b6e23fc47d8895115e23dc302846d0ae952263418731017e0bca6bfd02915fa53cc66a8d7f18311a0e2058682a8f31bf456e4a45a9b62912a20cc1910d21e043d6944111f653ac468544180ae369a9cec4bd273a12ea977c92f13c61f544964a9191de08045484a45948a4b1e0e090d8a0f323ec4808e8d11e53bae10088791b6f0c0c5cd8d7f9afe2b4a688c90306062f0a522c1c1299650e412b87231002143c3a1874503823bac688813908f617642ef85ab148a12f425d83a71b6d3446814915515fa3354a798ad308da04e42ec859f1a221c0445c888f115e41e44554eeb84ae14a428794390e861d148b0933d1a2211ec25e84bb1dd651da921c86923e31de48fc4f19924251c448f901724853a3632c8c689a2340a48aa8afd29e633546888ad299271d043824c4b84ae1d04a1c44618a5214ac40080a10e5a06bc36f8c9308c12bf647088e711c6462c46e8893118a152c7464ad3a58e22d242ccdf115a61ac234ccc4b1231095e0e0870b051e095c42c81c10e1611ec25e869904a201a479886f48d33095c23d8699097a013c42c81c10e0a1d243858a6509762bf42d494790dea00a410b811b0bb617641e6866d2482510257ec269052e481c57e88f112b2241446188a911b648849764afda0522bf446e88ad11de2314476865b10a52bf68bc91f118323c6481c886915fa492a34cd489052652241478698a3e3335446391f1166e34c26dbd2ef210d1a6634c874f28711a666db948910b20704a7b8698a77303d43e64db783821c146db874ea5df2c345ee83ff1e6247f26dbc25708f612ec1d18859038252246db86998d32))) (q (q (ReplayFast.packedGroup 6 0x2a4e30489b68faf322c331cf5721ad0a7e3a1851f0e5e086439581b705e6031432b82012732198c5f2887d1cbe1f5c47b8909125a51d418186070e7e0a7c43447d788da211c40b87fd10ce42c4479947315711dce2368847102e1ff443390b115250f0e04680f9111a08642af855d0a8a1f5c43e874d240e2d1c1e18a6518da32b43b9862712591dce2368773098e4b1448a4c6d8786189c317892d26821dce100846d0ee64b148b343c38402535c401885507863f325a3cbb50fad2b2e316870e8faf0864903887d10fe11b410082192796211c40188170ffa215443390b1283a007432b8a932812117e3a4862b08be1f5a549cdfd11e51bb647e8e3b114119de0f792e081f3023407c88870dda26e443b86e10b421bb433b8545152624cc49a869116ba4aea549c6e70dda1b842d085a50cee2b2c6648cc70b3e15145a39411238e2fd45498d4112912fd63738d3712bd2a4e8e38517152653fa5a3c293168e252c4a3824f1bea4fe437a820f1bca33825a3c88d22aa145ca7e94ff0d22229a565c5451232247449286910e6a21a443387810fa63ba495a46778cee18ac54846778cee1514565862115212b2e8e3895322b250941668c6d0e352a463a5829303f232542b780ed18dd1bb643b8cc70b4a1684370859f0a8a2b2c66486ed25de24b449889350c4e19a42a687d59e12193a376c2190dc22b2c3738a910b4a16842a286ed168e50448e387d50c4e3c7c77d47d58faa25425a3d15510564b8a376c2190dce1bb45484acb8b4a168437386e119260864548862d159650445a394f7290625747658946968f471c4a9915926e6250a565c2191ee247ea548c8e111ea246448e94f3060650443fc89069373259c83691608ddb223444186e70432131428b8aca8daf1b745fa86d681f303e44434575995a244207cc08d25fe21fc37685451e161c042ba80f90fea41b43a28d1917ce34aa3fac8ef11ce1a44262846d11e24b447ec40f991de224c4dc896720da1d1407c8f570fe926e6473846d0e024b445a345759e1611b438086ed0a8a08042ba89b920da21044348545264d26e638085452822471c4dc4575840211b43808a9120da1d1440b87f7154a15d48439404952311b43808f2b15224b144a44f2ba9524912785c6ed0a8a2384492891d0d221cd44348867293a1f4c4838f2b1dd33c2c2b794111dd13cae49286910e6a21a45e58967103a2f9448f865717ad3c2e10c920727ca249c1668fcd2412195c2d48edc9dd3151449286910e6a219c3e980ed01d60384785896720da20743a2891f1246195c3028ee903ca3142785c91d11c208649038927059a53ec38d8fcd05064824130850f0cae0cf451f402f8a1600bc7854ee985260d8a376c2190cee481c2a286ed11c6462c47088e725a213145a388931d66508ca4287f701022f9c40b4b47898a359c4dd87e9118a293452d880304fe12946c081fd1dd11bb65a386ec937308044dc91bd122d3ace14a8eb2968f0a543a581f90c5a32542b780ed258d1bb610c86770e9615148aa8f2b0dda24ac49a92b12576382442a844703f218b45268b470db91bb61008219240e11b4860894b059a1bb2860c46d22aa080410c92071522200c3f490c0952311b45484f2b8e9624647ac8f2aa5ff21dc04692ff10fa151443f870108da5022a08c0090c5e33ec2b780eb01c2313aa04d4df25c51a363468e8ca7af26fc52153bd84e222429b1c29718513d5e3178f56a5ff21dc046887d25fe15149de936327971c0448294e112694ef68fd8c938c5a324a8fdd1fb12954e663a086210e094d8e3a0935b8c5a2faa985c003000a085a97fc8770df61514100887d25de11b44208a9110d237f447d52ef8e224ac43ef88f69373080437d846d152226e43b952e18c5a1b5a7e9c7011fa54b562908e74a58f040c1b152c58d2250125c8c70117210a8632d82a080ff1c0403f4d858e02361218fc51f063d49ce939918e8173000405c4fb38df23eca3b2c7430ec93aa60ff8ea8a58711eca6e512181da448295ec6712795499e3039266a3d30ec48f4512b8b6a44aa732c7011cc9421e35b90869ccf2a7c733506184224182776c2dd1dd9491638094109fd71c047f54bb193462ec2811c6f9204532266448012a09302cc8244d8584e2361213ac27524894a6e37294d4863f1d1418f47f989961fe2860d207253502e686080b8a2a71bec8a94e8b89a23a2a230c51f08c13aa63808ea8837f18140df52b3953e5022929c2072615477623991dca18706748615121802e4482815c6fd2055429e00890a69c73081c71c4e3b8e0238ea816c6fd20591b6e2c586daa47f157ca2751638632458a4bdc9ab12f5484e00892c4a417125c97f51e98b6248fa8d6c0ed242544ae3779252a223120496a50d5842646b2394c72921a9433e002912a8107134c04150578df2415a812c51120493f561008fd4a16b00349eb50b1898e42d2843c5e122f141f62409362a0bf482c4e150538412433a733c1b71ccd3df6237911a9eb711cc8294f3d8b5a417a787c4cb21613c1e23a907c9ddb08147ad435186a23c1a740c32f1dd936862d694649a8b14949e74cc18dde4aca5c6c5a71719312e15892c2896f12dc6604afd86d23c3a54fc1b71e792a4610087010a2e3a045b9454d8cd23682079c54d01e615ea12bc54b186d02d63309434811b) (ReplayFast.packedGroup 6 0xf742d086e7011a15147eb892d11a6250c18684c5094a1fe4434890f0f023acc59088a087bb1684145859f011a464448f81f78cc202d431085d70ade33441c380ed05ce07da1e1cdd70fed0a8604089b90dce023445a88b311720f0c46184c50a2e3e4c6d78b06810302342a283dd124224bc47588bd08da52d44ac86f90ea60204a5989571e960cc44aa932722f20a82040d4b512b2251449086f9125e11b4262874b010228ec4a6860314d91d4e47588d51a364a721eec3dd296a1d4c4ca88e30fea23824cad4b50ea602342a289e30faa252c4af94a90e6a21a43c08ff5009e2a8450682ff02823ee44a98e1515451f56102808d199252d4663828b0a8a21f437c8995125624cc95893e30d2224b439a88670fa63ed438d8b830cae0b1c49882310b521f524cad4b5143a2a447a5860313292a463128f4a943b21f4a5a93ef098a1be4a0c49e3a96a223443f808d0ea6151443e846d0df2540c348873510d2524c420820311a11d4e43b874b145202344f1856f088610d443e874b296a15143a9892b126a2334666862d10ce1b543e986571f691d4ea5a808d1fae455c43e854508da1d4c7eb887d0df211b450e862b1106145ca3f8203108e29e42f249e38e960a2c04680ed01c207e41b147539296236c8b584c510a23acc45446e997aa1c5a1eec08d0a8a22d445988b908da13141e188c10d222e6439a88b110d2219c1ee89670e8a4cf440b8f5720510f763f688b30bca230a1e1c62d1521057e443887702be16942d086e7011a151407c83dd198e2ffc1e186e90ea6189c6b891911262251c96e88690f02369c0278aa11b6d1d4e6638bff0a8a247c496895124de23f44a18dfd0ff221a448787811b4e013c5508d368dd3023466485a10dc215143a7887d13c61d4c55186e911f6524c4824aa3a9ca180c3128995866226548b446e98dc21694374859f19aa2a8c4a3894b1bfa50b44334aa399c222321e1c08d11660f0ca2b88bf0c4e3c7ca088aa299c31b84a5b477390b61fb42f243dd8b421b842cf808d0a8a0f74153887d0ea618844f18773159b09ec546c2051e91278e97789348ee71dcc47d8acd12091dce37085a10ea618842d2859f1aea1b8432b8661206225723a9c95311fa250c28b87de87bb22cc1e1939928ad057e4438877011a151407c887d151a331c5ff875302be22d447b893304f63ebc55083031bfa1a440a088691f722ccc49685e90c061824a72879512121d3c4d583dc82bf2a340468cc717fe1dcc2a2828302be3ebc550814113c623ec1818fb90f36250a4f1c04f08da151426284ad0f0221a497143dd81d6331c00e843b18725044a2a8ef70a15057e6638bff05063f0c2368545117222bc18193c50ff21314434886d11621e0440a94110c5e369c255888f009e0e5c07a826504c215fc0a086f10422111c7dc800726760df41ee815f0bb51dce460890312922a8418184a5009e21a43c08da68ea703e443e8a8d011a1dcc67088b5126636dc4f18eeb28221d4a6a0c033000d338607c808d10fa2a346708d411b6f0a3c0468cc70c4e04ec3ca815902f23c340fd823103621bc46ba4d4181f2023443e8a8d19c21dcc2a28d2b1a6e1d4c3048dd09a6f50446db4d2ba6fe3f844334ce188da33542a288b9115e40a445587f9098a2e5c4589411111d1dce3b9808c98730a3c61c4c9596422cc4a2d4c8b94be4a6c40b4c6d96b22cfa5f2c0f51b912a360468545151a0a9c9cc8741116a4cf49e2846d10d23d648148840951b331c5ff854507861dcc550804f151a24d44a5926b1fbe3fd2546caa1009e09ec37c92ef08da2b2c8e384ad0fee1f4c9bd8399151a39ba565c62b0e151dce2a28be5282233543b989351296245c23687f88ee71be4977877304062b2a5f2d15517ca24d448288db1dfa22a25f2d1550df253d4977846d10a22b2e46393570fbd0f0e45c88c3240e145ca43429f8502445207cc08d01f20a7c43b86e10b3e15742af8545078626e45f28921125e00744ac82cd157224442638acb12ae31b438c8c730cae197c4aa930d129a31be90189b298db216c42a8781149a360494e804f1d412b2e00e892f12421d342a28acb03e2228c58e88d504fe020418e91610db60d8a5f2c87d15722ed49c28b478b421b9c496895123fe243a55cc74d15e90f0e374855d0a8a08641e1851f0e862c3c39582c7036e300417980c517ca2ae449088ff25c621a43d08e3b114632b48834ab98e861ba42d08b471572441a5f2d3991f46458255cc7431cbe34cca5388fd157221a43d08cad0dd92d1e8c88669123d0f0e443854510fa1ba437085a10b4a0f0c5a392e310d21e045f2893518c742c448b4be598c64b8a5a3cbe50c4253dc9348931168e244a5f2d26f125a243c5a3c7390faf287c85843c38a8a21f437486e10aba157c1e192e310d21e843eb858b1baa36e448282c91c7622a47f98297209d1f5e656887f1fd621c21e1c5a50dc237541e186570cc2257481889008787117c00e429f910e21dc04680f90aba15141e1851f0e861cac397829f14ae10442ce83530e110a7e3a1851f0e561cbc0db82c70432300417980c501920a7c88387430fae08045a3846d232623dc3488ab910d2322c3d08e3b11352d1e3eb87010402205c4338c8b1eae33549a986910e7d1f5e47a8919124a0c0c348873f10d21eb459987d7120e)) (q (ReplayFast.packedGroup 6 0x322616f8c892816001a644c8011f8e19bc644471f816a020434e82071b6e3acc76693671dba195c040820722fe0b1c38f4edda7ca248238fd3ef0e3e2232766c69d025a36da759c2df20a536de0408db70d3939be1f98f4c93b71a24a5189da99bf337c2b74df789020fec5b093692546491c8084db7840e1bd44ca90dc9b6319cc5a54c33801e30ca66ec5d90bb610547038c33801a1a1205ac0810d3a19e410380b5186618846d88df71cde36dc37785ab0b5a3cc40598cdd1c8619d409e902105b646b492f905e99bb081c9a280b319ba494c11580309b6f081c7598db7000a04d44f8800f244a0b7405590551582065c195801907fe46926dbceb31b6e3a22759c00d027a27c2744cf4d002602ac9294e6f986618843854e5f840e3d347a78233027a385605e92529b6f19cc6db4df798661a743108a129baf219c645c6f9191536de2eb84071b6d36c631087709867020434e86790e9e0cc61478708816b020434e8679040e16a41988db10c4202d40af86611d3e176409a813d1bae4e9c7a6801318660cac63f8007090600dc8244dd787e636de1c08413238936c634e8081040e36c46db4dd5852236e21f5c5a90cd60fcc951930d16c2491c1f5850d01664c3a6e8c627051e3d226dcc2071e9a3d3c119813d007a004a6dbc9ab084536c62d48207026a06749b3866d0cd64152198c5a904f62eec6fa899525860cc43108795000d0cc63a7833109d919e6103867905be36c46db8db90e4614a4295880126da4bc47a7848301663e0c3818ab3031a495c2ef4db985be3f1c3c4867b0cfa02ac82a8ab31c72065c19580ed00322cb26dbcdb105be081c13d86270f2a08c49b68789015638e26d8c5a90cd24db4668c5dd246a176234ec69d10fd3206400819524b6493c637c4fb05811dce3048ecc8d3f471c7f991548d3b221c441887910fa1314040877319a231bc345869d0d3e32048288daf0b5219840af864d0c9e25cc4ee899f0906108a640c54b0a2e13145d38e8910b6215442f8781149a20546d38a5901e60152637c0810ee63344637868b10fa11b446194a922ea18848e68c810b52057c33080b51d3e25cc326864f003a0e344ee8483042a2f343ea88db282207fc5cb88a898df1a2c9cc91790b5219a46d88c6f0c9936c633485a90c4a15342eb837d070e47d44d1939699a333444414d8f9c860682042c7f30efe02126bfc5ab000d35c62308f3899a333444348b069a6f083412f4d2b8a9641ea68dc4c51afd3346668887282bf18840af4cd190fa220c3808cd09a0f07fc4204ce3a8de268a670cdf5000d1dce3b988848d8721a441d88110afe1cf419b86c28fdf083458947738ee6220c43f887d267a222c44386051b1e4f5c3f74cd1898a4e22656c72b24b21cb25eac62f29952a8e1fd921895230fec32a4a6d983e001a514d02129451dce0408773143b1d0479c85290a56268c6d8477390e622343b9887e93c7085463f8e43200600c23b9c87d0ee6220a4dcc7390e6a0bfc3458cf4932b16d47cb47f587f24ed4a17477390f2145c3b98ba68fab005c05885070a1a102464f90210a860b0c065904913ba0ffc00281a08ea7246448e88f5124e232c1688187174d19de312870c8ccb02342af855d156e52d4145874d0a8a455c332801d0cee2484497894d12b223544ab846d0cbe4a7443488670f021f4c769871911460b1c085836503a60d7a33bd4b50cee1b6e9f1892c8cef1a949f2915708da19da352d29111b519de6ea82a08ccb52d48ab808d0abe157455b828b0e9a151433b8921125e0074236866522c21d4a33bcab710fa19dc43f466583e21a9436d836505ce19945b24677811a18aca5a91570a8a19dc2d0890f11a642c450f8ccc8cef11b415088d31192181c26394be80b7016c43b462b8c560f7202dc87308be016a2f2c62514a9117e3138a5487bb1d24588405b910e21cc02d82a70a3e1d0c395872f1e6e304c736841114de1f9a02dc08d0aba157c2a2915700b623dc49a892d003a40c49f186570cba1d2449886a50ced016e6ea83dd08da455c046855d0abe151422f85e5111a4b8c43387d310d21e0402d8663a51e23f202dc01d05961f7c8188e230a1e195c87a833d03ba07845069287009e001c6c0805b09264d022f2d1571a560a8446d80d911a5117e1ee808d0aba157c2a287491552455c66a846d0e720a8443488c7003a236c3c090312162195c22f88c887bb02342a288f51232247c18183dd054e1d0c49290711c522ebc43483990f5a241c656866287bb02342af855d003a23d42a29157124e51f49f290310e921a9432b86768543080c683424f82761e540fbc18102fa07440ac415f8b5237da040c0f9011a15140af808113720a840fb8945124224bc4ac824f14be1792127c7f710ce369c94e8f990e7107de0af80f905420a2c04089b90dce167c04685450b4216941278935124e252c4a9895d098a07dca548bf50e6a189443487950f02338c7fa856f009e03b455088db1642504445441f7851607da127c0f902be020415083dd0faa533c0468cc91372331c2d286e10b3e1514a4b824f12664ac449886912086195c76e930d286225cc32783f31e12383a127c87d011a1514a4988d1199a21a43c090b1121a53b412743dd81f2057c04082a10b421d2c3fa8a2907b91fd67eb88e887bb03e40af80810542) (ReplayFast.packedGroup 6 0x195c9ca8e7f060e1a327abc80109ea1c9c0c682c29b331cc420c89a283d31bc48b091791942180c29f847b0b72047409381e90a8a15942b38f71003a3e1c434886b097e1eb45d1804f1b323d5c40084f50e4e1c8c92f8e429eaf458465086030a1631640558111013205d499482ff055a1cc432b93951cfe1a3657788bd11722304458868d117539fe46988d511a2236434688c89b3315147b888690f5a45841f285010cf20b145278bb105fe2bba650c90320f223f25d8d19511812bbe1358aee949f234c46b865911b107a623d84bb097a52b41db80610e4e006c19582bc822745e404082970e1618bc5fb86031d22458423d86f50426001c08985450ace47047b8886710d620bc5d181e90cae304c3918679272a012c73f83e50c720264285818302ea05a415b81e283d30a5c2e9852b100213d4025811113a207a49248171013119e68bc8f7110ce21ac4178ba30c6e4e52089c47b0426001c25d84bd295a0dbc1d68061003a14a44008bb10e4614340f482b71b3102464c880810cf2044c37885ab0b5a001c0488a4f0166248448e88f528e23d5c2a2873510de1d840598f570aca159c00e88b31132189c7cb870511963e4c1838f7519420ffc163867b0e613e6609c85de9f2f02cc23d828300d21abc018832106460134295905e87c707fc44740918b5611ec2d6800701663d5c2b28567003a1bc402e913d006232ac3128d3301223e4c7ba8bdd20260f8a788c0c90099293e0408991022616ac23d85ad000e02cc7ab85650ace00742a286f10cf2189c3cd870504d20a0c14b8f931eea3c445274f9390021c9c0c68f82949f02cc39882c705c60134018804f1ee221a43bc8a4f1ee607fc45e88b9115e22fc447830727713dce45588c711a2020c4484a4f9ee6293a7b8cefb1ee24c6a7b9c7a10f5a4274a314f719df630dc9924a4f9156235c46a8c37149e28da7abc47b097612f458684390a19174e2e9873107de268a089c0810cf2044a7a4c5d70e620e044d14f458a562004795c7891d6f04e42ec41138c4e11ec37a821504262f343cd8705000e0a5c0248db70ace044c03684bf06ce175c3c487250e463d126dbc47b097612f41b78b259cb614324c8c08108f626441038cc508461bd44ca8c89000e4ec40598e6f073a159c517801d1d8e066c7c18f4d05b60fcc4ed865093232c944c88eb71db92646592933d0102264438893ef0a2e36dc2da85b7000e4ec4059839d145e3cac5e48c9f13853cae059839d1e553ce67f280069e5715142b3801d03363e0c1638f0b96be4dfa6dbc991164a020423d8db71fca3c2a78cc1d502fd3c2e23d93349b6f1c449f7847b07f637dc32b8a291f1a142c2a291c10156066c32a81e11e060af41068db69e0706dc17e4e3d836e276a6dbcfb51b6e21523cfc0630f3d375e20a8394932302044c8888c9b7708346dd82851aae159451749919bae3bf43788991016638f41ce82c3275e2f226ebcdd71df93ade75b8efda82a32b275bc08119be375c37885b50b6e001c0598e3d1f062f2415f819b0ace0caa71ec72713460fcc7ba4dd788f631bc37a4cdf841a3eb414189950b6e001c35780b300d20c8c1ce8c819506098a637c47b0426085400383fb18de26243918e6298df0cf49e68b7e97ef11ec6dd80631f5a15947c384be964b2c945b0c74f1d6d2ce62d48b611992142a592c3eb0b5219a44d18c810e612a76637925a935b0d9418d8f028103020443f496796721cda05ace3d1acd020605a8bb501011ef632f8add01a63ed22f1d4a7160d02062f1896701024fbc76e87bd11190206441887d016a02043a28ff1103a20040d88967052613143a28ff10a1e0b641ae836505fe03c42a58b8b19bd259e2f180b520da2234a4b88868bc702d42f18c2f01011ef637c84c50a2e2b743f48a4d0e3f152c993469d87f226b22f1c5e30f7a02d22f1c87d016a259c2f1869d11051ba63f68b248d3b131490391790a962a722f1c87d110e178c44143eb8e3e0faa2f1c6e9016a02045fb82ff0bc64eac6648c1e8bc702d44b392070b521ba45fb82ff01020fac86390b703fa08542f186570d3a001a2f1c54b0a2e13148118fb30bc6410a5fbc517098a2fda664c0ab1ce90fae4d583ea90370a54655471f8cd64d7a374c0b512ce223234ec3fb16fe332432642a7827645fa05ac87f10fa1a7440d82a70e3e02d48ab8883098a375c44685170dd1375e2628dd7266e22326ebc46d22c2250c4a9917b0a2e375c5834c3998722542759d361000d30e64a6894312a6243c7b9894e90371c7c05a869d1872206c34e8eb30101206e38f80b50d3a206c61cc74f22c230e266fc54b1df5329e8bc873690371c7c05a8cdf0b72020434e82df22c2081c147917f046604dc40092531f8e4d8405e86570a8a331ca088ca7238e3d548bc82ff0e7a2844434881b0f02509477e8f1912493bf623686fd095616fc8b386051dd3182c4884cdf81021a741038ee90d3a1c7c66f4efba2f21cf266fc08105be081c8bf813710023a249298fc7082a102c05889ab0a0a337c0034e6f81661bbc5e48e6f0a191c7e34e83390e3d3bae316870a80cb0c8c0328aa09dd3120c37a4aab88da2aaa766c0b30656007482f82bf153e4d3a38fc0b501021a7438f859f0dde16d42db8c890e9e30e26dbca4d26fd30e676e93ef187222349798fff1299)))) (q (q (ReplayFast.packedGroup 6 0x3aea1a1c8db1196224465788aa84b3216c12c854500b24e64040847b295a143c8108c9f06860bfc9d48c3909790d0e39b8fa70536473219dc8db174e22aa12ccc37111108fe23d820d05063eb434685ab0b5a001c05980690d5e00c41918a2f20be15949ae409189a603d42bf86bd0685016612c8091011a1514040847b00b218bc249902917aa47940f4886910de1de43d087ad16661d843bb85f3267608fc19d45f38122096402c849317aa02342a28cab04d217ca19dd0290c820cec2278397097e013c7b98799849234c496645f3a05207a443487a10be61dde473891d11f6227c45c82c91c7517ce0f4886f0ec221a432087a1205247c42698893112a223c3808d5a83d34a7c60b928b0e79016602c8091011a151412c85f300161e6476e915727de1d3c9bf886910ce2f2c3e9937b09a21ddc0f4828f0e0e1f8c413d43d12b11f8e30194ba83d313443bb91e50676182c0f447998e9e01e4614920704d2343c9bf886910ce21bc3d087d30ec24bac8d88a0525a117ce3a7829726c629bc38693ef0c0617ca3bbc94d294e254441388a0837b23d444c826f119501e6313828f049d016603c82590102024404685670a8a11ec0de80590fc60e5c25f806d152a2cbc61640598f3609a4147805911ce247447d88d1113e22e4669870124410166941886f0ec20164320c8f51132232c45988e101ea2bb202cd28310d21de443884d300b10bde17b88de879727fc48041bd910602440de8079011a336412c80810ace15143bb8a55079623d44928899119645dc48388e101ea333426b883e87970f2c47f929d12ae244445180f510da1344225910a8797222c30186910f32134c41385a107962374a408c1687971a4426988270c0611ec07a83cb182e0c0c5d7886d072e205425f857b1cb62a54287850b185a1904641482791fa243c95080f5089620fa3ccd3e7104e22823bbd1e5267a1ddc49088cb0d2250823bbd33b0676405c61d433b988e23fa0f4c1e911ba23cc66a877683d30f2c17b83030eed06f63138f1e80f3024404682590a8a020423d82970e161e6c30180791ee206f48bc886917ee2f2c5998799072e12fc027833b03d228064a18949121a3de44a3433b923e249449188e10cb230720f4d1791ee221a48b08bcb194207a4500895083d345e47b8886910da20544358ba30f5a2f2c1e58d31174a07a448784d108960cec3b941e98cb207a25d2c9131aa22e94268833a99f323d457788b280f3180c23d8c3b198a01e2641d235297901e6301807911ce251448e8c83128501e6301807911ba23d447f88fd1907305c413c5a1290101e63018079104e248203cc60308f601e493b891f124a232c8bb88e10d22303c32b8baf246a0e5c25f884b0d2501e6445860308f60f2c60b830310d22f2c44285a1175e0e5c25f805d000e1bf403c884a87971a4446f84d108960f2c3614c3b910617ce2f988dd11ea23fc48188f319aa09122f9d33d0be621f2413d29d12ae244443484d108960f2a2f9c88b10ee305c43487a10fb2209c2f988b0904f0b2470d887484b30964913429f853e283212cd0db04b10a7e5418aa084b30a0c0488259010202342b3854508f647043cd870b0e12052c8b0860322f22fdc99388691666179c1cb84bf00d2018c14f9455040a3e2437a812d0b7245cc1bb850a853f45e45fb932710da20548b0933d26763444413940713fe248c4a384d11225096686d82830102024461d808d0aca151423d91c10e16052c14f8259198a0814506899523b1096699e933b1a2233e412c8c831105096612c892099f3096447f4c8384b2311e96788a3117a366c47542598c0611ec34885a10e6a21a45e58b3300f2179c1cb884b097e263c12c9272853f018c14f84bf03b207847b68f870ca930ee2d486691e3e4e1c4d94c399cb63cc403686f5002e03a461d4113a2ae044a5fec28318512d8672d89918a1a409c2834091932202445b0915702261d3c56f4b6181222d82089cedd22c230e45fe9179188d02464c8808108f602449e9811297ef458464149ff928e517c6a8857e904f23d483c89028f070c1c33c41bd837a232a1b6d179129a23f44a888d3121e0c1c304836c883b1414222852908d1044e4c88091010211ec089841d0f0615142b3806d097e0e5c3f1cf7110d22ccc4428887089e222a3ccd1610c0618bc2f38c828f0711ec25e8db71cb601b428685070032409a360c6570e4a40ea20ec08108f62f34089809113220a0c38586030c5e1a348e0918f072e0dcc0038fc305fe10744908679124510768b09179083a3282346c20d0642401a20ed17922c2463ca56839706e6143c0038fc305fe0db420e8c470cf3483c584441d928e244ca2f8d5109a21e0a1b6c94d129e209c5844113812226440408113124223d448f8925124651c432c86051b76232c183829724661c2c435862f17464e4a0ded1611cfe235a089c9910122458414c808108f6137414b870b0c0618bc5fb91790226081c16f8cbb239245fc003803d026e20048468fc70a8a195c7b8867910d2219c4358bcb105e2e8c9ca8639037a25444ab81e98dfa27fa0dec6c10d7e10741f387e30f3206f2089c9910122458404082970e1618bc8bc8ca117ee180c748853f08f6044c37881e9000a0ddc1b6837319f212ec0278545238233647b8886910d61eb45d18f571b32) (q (ReplayFast.packedGroup 6 0x118c2ca8521248239d40ca924f276d044e058820d06461ccc1628e4327520afc02f924126c24b2c00389dd023e4e3c7d7800f05f902063a1851f161e32b44d184110b2500be02c8ac300b22ed4122808104b202342b3805908f619040898745103a20846848ced005e200454f81b105260d92017c72f05d61a0c017424580b22b0c02c8bb500b241b43209157063a020412c808d0ace159423d8edd003a0a4c1228cc50be6334c6134cdf9b6a21a2669c6f10416334c0034c2783da33149f78545132a001c66f8517184e1c6c38b82c70cae08cc1188037026e33b4009835b07e607848394cdf922e4b244348bcb014117ce122864100b241b40408259011a15942f986f119a63cb2122c64100b241b418e8259011a15141228827917a230c81e88ba848b4fbc76e9157048a145c613882716e64c22122c95912be245c93882448be711ec4ca86f5076e16dc2f94c2790aa29349644ba584da259a18ec05920da020412c808d0ace159413f8ba519be1d2c684801d03e20c746134cdf803a0c743578de3000e26542da8cd387f637dc5148bbf1903003c0068688974b016413f808104b202342b3856508f616a437a8df5041e32049c3801d000e0c741fd884b09722e92640d50100b12e9613281d703be19521aac35518612daea388920935b2dac5844461882e1a1218fc47b097612f41d383a317ee11ec00391e327620c64824425980b20a4c18f825905a630bc829841b176a455c08989ad08c12b9685482bc94eb0c6c18c801c84b3016418f92070526106c12c8bb5135a1e6c0894a159186236c0ff88c311b622a41368a36935b020402c8bb50ace15942a2829308360c7c43e847b17ee19049f7801d0632066c9d880070b6a0fec4c986550cae1a2c4d68959254e410a4d6cedf12a6257c48b86df8b4231a2320c3f500b1096604080590526106c18f94ad04b20fd4089874b03f218b4a4c43f585261e6a1a1c019002e02c400392190342102498e42598102016418f82590526106ca56902108f62fdc1a183f5001611843168ba488c3020423d901100b252b45148461000e4ec40598a7488c327fc9b543f5810211ec5fb8059063e0a4c54b842319561d2c10a94ad07d6150c0558de50a190d0e040847b17ee016418f829319b21e6c25e8a152022017400394ad13fe28a49b5431f85261d1440e82d91fe2342440092b303e626b212cc08100b209fc34d806b062e1abc1068d5708f609643468fc3003a001c1fa83ad0a1a1414055831f0a86103c2098417088a212c29f874b03f218b436f415f80c60a146408d56814325644a985a129350166050833900b10286040815f011a15942a28059068619043a08cd315ca02843168460814311ec397872b1802028405f850b07fe000c0028377042e30b2320c64119b318b4a654641a40e52944418ccf10ce21bc3e9876125d6145c3204cd38102057c04685670aca01643a08fa3100213cc85a801c99070a0c3cd423f8a2e08fa61dc5ad1fc930c69ef82c2983b12f425d805d07462c967988f3895db23d476288b2942b11ec80884bd20fa1a4a4ffc373231d1f3628b8b2e8be7001c02e84be82bf27fc0af808100b218b43e68a55267a11eca658ae521b61c2c3a087e304d2220c2a28b250be6248447a88cb15da28522f9c5170be623fc47e91a1120117ce28b85f316c23074820865d117d2c9649389591152241450a84d3164927fe0af808100b218b43e68a55267a11eca658cdf17ee2b943a08883111a27fc2a285650ace2fe49d882150166007417f81d905861ce416388670fa61c6c28b935715da23d25fcc00700da30c25b0c51711562cbc44849ff9b6e001c4e18c9f08f612f46db800700ce4ec410a8bc91d9a07647c147cd80b218b44ff815f010211ec1a18b61040e0a3ca6586f518764f4c5fc8137025a3a242dc800f06e6011c11982c70f9a463c2a28c4710aa293435e4c47a2ae1c6c38c94270cba45623e6c959129622a448288db12ba03d413787cc9877002c23d82070dea33144ca8007276202cc737839d0ace2a0c00e81ef02fd2d865b0805898731f4c3c74c1d83fe0b3c183826b1b7a1e3a3e6c3070f9908fe14d9093047e23f25b0c87d0c5a532c4ff8883111a145c5b0887897ef084c6f64ba5827e07da5b0c87110e62cbea698ba68be7234c45085f3117527fe3a08d70868701641418eea84b30a0c34691c0847f1c5c5d3829b0cba22ea0afc08100b218b4a659399047e11ec12c84931956057c3f1854506861af650a931b0e710d0e134888324860d0c47a84d311290d0e437876110ce1f4c43487ed06860c1c57689ff09a61af4447833f11512c96436881510ce1f4c43487ed06862bb44ff86bd0af52bb69038899124e22cc16789f293ff1e8428b89ff11851f8e23d84bb097a36dc1d38b6082bf057c211837d133d0966443808100b218b4a659399047e002ca7c8883140a0964434886710da205441f85450fc52816502890709a6225a502c4d109ae22623f1c7d30fc6220a4ffc1ff146d20fe23d89fe84b30164040883f04b2220a4ffc4bb097a3db4592483f88f616a40af866124063a7c99891c10a191f8e3f1883f11ea145c482483f8fda0d0c3bc8e8123f11f8e2bd88790d7b03d44478ba71151096602c939904b21fb443c8343060e48cc39b8fa720a2473445285f383fe) (ReplayFast.packedGroup 6 0x39040408edd111a099c3a682930e0e180c61386410566081c65482d3026e08cc0968e1485671b6c236916122ca455c64c894d056622f264cd17922ca455ca578884984f4fe434d8ef70a0d2f26149862703e604e43878c2a933309144cc85d68e6700bc9c281128d4b4f64466434d881626ca133c113005e0204352834d111a143c28e9241218e502c399831b063200745e486ef0b6e099a5e4c2ff22ae493ca2186570d1609ca399d241281630d48be8266869b00bc04086a51dba2234089874d13863e3400382130e6619045e482ff06360c6400e83f9261e14244f58657055a1a2c21b859902160d3405e882104661b6c03f88b1117640b445e46db8db624ba5e4c9c31f1a001c109802f27824eac61a841126b127660ff8fd29043228c45380d911411cce18b827f1f851a9601781130e661e0c1fc83eb0d4a1bcc53a93c08f073e344e1930f19921422399c3eb0b5214849208e75032a493c92d84fb26391a0e925871510d2334c3d08b331c36326a2c6cd0f103d0eee1c692071932329c98d90a1264a32e45c1438d926a25644af8917120a25743c188da82a3490486f411d87f63e349208a9f24b5044e089802f01020e348ab888d02a219041dd91651042388c38b82c70a1e11446a8811d20a626aa08ec2071386141c28280ab25e21bd408e8d90877719048ab888d07761bbc37984810906001c0ce858d1d8e0cac32a90c30a0630c22c6c4830902307c67a8c350a061a2c163930f0cae1c6442a8a4d0e6e114698d90a1060e33b21ddc88d17ee099c10a89c30dea143c5e48e6f0d05099e00385b507f63e3428e839510ca212c9ba83ba82a300bc040838d22ae22340898c270a7e45948bc82670902120c003815105fe354439b88670fa635fc71141518906114428184f902a1114610682c5023e1ccc4ec8d3682a312041dc84830dde083428480ab02a2498c228801303220af40d981472641099e613802f01020e348bc916522ae22340898bcd04ce0bfc1908d510e6e09ec43387d31c461c5c163850f197614149a485b884cf2f34613838d27a614fc10681130b1a001c0938123058a099c6568d368b1b00bc1b983770a1a141414191cf04c2498c77b858d1a31309e106802f01020e348ab888d132a155c3778483000e067461382ff145e0fe498786550cae1a2c39b8d7110ce1f4c38c8d7f858e414a6b8c73710d2219c5e587d3106a25fc331c66311fd33b606c88fc984f120c0038c1f186a02ac281930f1e06051c7d74557841a26545fb800701664ea428683f9145d0e36089802f184e49042ab8ced06560e3437789ab026646ba1c6c02f184e14741c681130aae33b4195801b1652490461d80070b561bd415b850d0c4e480c1224ced805e309c920851d041a33b4377848109f226ac0c8813305862a7c7074ced8aae0bfc0178c270a3a143c040838d187633b46538c9990d2219c59987d3103e32645d38c9a99db09ec6ea8e5e8aaf00bc61392410a1e0e3404093a922fa30ec55180070b561bd40fe82070c4e04e42ec8657240e45e46a8931b21424c942d285570e2e32e642d88211666233474788c88aaf24d4493891708da18242ab49ad935a2e0a613c38d0226309c3778cb9135633b4195812f235d33b6017808113860bfc4d5848107721bcc377853f145e33b40558503055a498c2288013026646ec70786571aa345e439b886910ce2ccc3e9881f1932343e4bf8c9a99db270c0408509240610c41f68ced001a064409982c31c1e381c7814ced80261a142ee8595023203141614cb9984e12041dc86f313860e3429f8113005e02040038cb90156140c67682bd0322065c009801d08a2498a676c4810dde33b417e92f91e0600447074ced8de61bbc6e84cd391ea240c46389010df220846394cb98a12390c1629203032e046400e8f3f07da1a120a8c6f324f20544656c2851ded309e61d920d1386001c2d59361164b189c1224783873218243c14aa3987635fc5e6438d805e02042d4838d0a42490473a93b324b6493c61d83fb2752001a1c6c9c31f1a1a941c680ab0a0639d4987438d805e1a9437983eb1f1a0e344e185a9022614241fc846314da2a8c19591a7186239d40628594954716a41628645136529b65178a6c8d4b3e344e18b24848b176c0da85d6822700bc0408113016209148ab8641111a1a9465c916122f220847118717058e143c4e193110a0e4e3c1f7846b0de6003c00382bf0586046417f92f10e6e21a45e5884103fe20d2410c85b10aa2ccc526881f0a3345e428c42598162096498846a5848a006400b86b5005e0204175831d0d4a2084a33851d0a4249045fb8195000e3e0c8248f4d0099208617580b11386469428391ad13ba1bcc86182c28d4b00bc040831d05d6091444681130c82006400b86b50d4a143ca33924117ee06540038f83209200cc341c2c70d051a9606f8019234a38842ca46839dba1a0c47b88f31206411447e4683a2ae1c6c42d8bcb1ffa20d2320c6a511a917ce4658feb11210c7617580b1275229b2175c01700322a8a122c02f0102044c26c824501620064313870505d6163c28e9241165204e403889d701de143491183ff0b56176a175c0b12622141c9c792030dde47f2122c019002e1ad405883eb048a040406f8e752836004a12cc595080a4e3a122c019002e1ad405885a907d6))) (q (q (ReplayFast.packedGroup 6 0x3c4401842598abe037c12c429d994e219c3e9829c87d700bc08e82ff0e66223490385a907d607840ec91a70caa195c3368e7507f64904055858f0a0e15142f982c7106917ce6188f831789163e00b801b135604bc61f43eb87d616a4017811d05fe116c399810b07422234903832b0032157c05882eb0d6a163c32b866d2482514498891ad27021bcc322812f058e04a40a0871910b621543d68a4d0e6e36bc6c68f210be623322c7c55f249e490438a43a180120a5c80f832b00360e82133d28f11fd047622d8267005e042c2c7837d0c823b7499e86db08da04748b0879710421144264882b194d1e5e48288c30a321e0e0ff8d04823b099c22d858f005e042c1be8edd0c82164416386db08da18bc08e819b0f06151461a8f8326fe001c434886713261e043e986571da6309c4544783805e042c2c7837d275204740cd845b04ce190499e86db0b220b1c61a82bd000e07f47c68b7f0e16143c32b826914d2241445494371726367a2c8c6db0c823b741dd882108a23aa48af88c08b1f047400b801b08b6042c01783a18c5e00245f582971cc216447b1411d821618bc017810b0f060df422d8267023a14fc2c7801d0aba11549d483a1000e084c3cb82bf057a4e7c0c892410b291e5e16390fd0b2a143c320933d22f20eec2288fb68777241418383ba874311541d0934924c5163e1be80190abe02c49d4807101de1c142c785910a124e3c5ee8b46823b00bc085878306fa29b400e855d07f24ea408e8007186a307c3cb8f50823b0fe4017855d02160df422d8267267a16d47c6811d0a1e147492090b724b607f432b870b04d22924534c6410db6208422887171c2226f2524d33d12b2254c4af94370b4229a45eb478397aa042a22dd0db02150df63a1851f0e5e0b8c4d1845b0fcd099e3c1802f0e66042c31290db04ce005c0398a4904aa120c10a80b300623c4461842559e62005c00d8255000e051409790d484ab0df42eb82450cae49049b0854526fe095443488670f021f4c43e8c27984e25fc45588b51672223a613c8f7118e225459cc46d1da529260cd8a4913562ce45f7c767000d2ce62d483fb06fa4da496a8b389493084c79e8cf484cf042c01790db0f061ccc3128267184e00742ae93a91e6229245f7812f1866318c2ed8c55070e4c840094bef97de2922631cc331e052926524897a984f1ccc312855f01624ea403880ef0e0a163c2c8938f26220e1c5a3d3f707b5099e536801d0aba099a536c55f06391e0e536810a8ecf08543b347338a3e1cca133c3f90f061484133924094db3fcc312802f00122fac14b874314da005c7b1858b275201d48cc4a6da1ee05640978c551e1a06024eecf4d055a2a7c2058508906b310439c47e1a482164a3cbc0ab1e051c5605889c326224e3c28389dd0dde193a341c69910a517160da813e8b1b49049b0458580a22252278c93111ee22d4496882d126912c60f593550a0d0f9e00b801b03b63e3c16282bd02f602ac97c410b805e0e3408543bb926a249c4618ea911510e363a483198c5a1c12159c1d30db9095648288db060e479a0f5c9c3032e063475941758c422822085c02f021603e402d8873156e05d433294b5037723a447588ef01b223c20bac02f01f2016c43982b30227002c03c410b805e044c2ae855f03761d3408585850a3a490400e81eb27a9042e01781130aba157c0dd8ab70e9a15147f88255003a3b74320831922c6223436d846d0216208476987f715e2297c732883482171d34387829502163d8c0ba83628567189c3874255805e4e140ddc02f0226157c2ae85450376143c27a851f2482095400e9157111a0acc785858d058e081c61842b3841a28bc7214255805e06ec28f92410226160c290851d09e613d4278855f0aba151412a8267071a081c7a68c310039099e2d481951cea194a12ac20d1a322aa43848e43009a09540188aa2837700bc089855d0abe151414c84dd0566099c341916122f212c400e915722ca1b6c0dd8f7110d2219c5e58781105e0eec31b8639030a1e5c3f0916107ce10942e2836c8963044c2a2868304ce0acc01787430e5e0b1c16f8e91239612c44348f70896312c45e58b33193649849a98f791212232458e88968d07044c2a282b304ce00bc34191571dba22342c686db08da19049bf88690f023b4c4108291040e157c4ca839114de161c2c5870b1ec605c48bf8f4f058e4e8432b87148b1b190476e915726fe1b6c434886708da2f2c3e9883503fe21045a388ff129a26044ab4267856600bc089855f0aba15141338a6d003a28bc8b2888d21ea1632536c113005e1d0c397872b1a32268c205820d005e157c2ae8a6d0a160ab48e74267841a00bc089855d132a28bc1338bc10b6e4712341c7431df90eee49189552162244a1c6d207071a4dfc1dd86830b191c569bf886910ce1e043e98719126a249c6318958856700bc39981130abe151426c800b19060acc03c932710ce1f4c8d984b10df20eec2c6905b0e2a4d4c63992608b1b4c9c434886716661f4c2c64a6d896e28bc88847338e86338c39742b38566108c5fb8b39042a3792159c481090613fc27e800713d63b1c60f4267805e044c2ae820d179a37d44ca84ff14d9044e017808102261d34133873322ae459444682b30a1e1474863871710aa293465382ff18d50ace01781130e66) (ReplayFast.packedGroup 6 0x146414e852b100204448be8a690dea14348a381fd040e313c8aa933d0b2222142d188750eea533447a47759d021f022c8c923128e24c4480932511ae22fc3ba88a489f31d3c382441da38e04c414e805b1932143c656841d2752455c8b283c10e2e319c42e8855106629342c883af000e267c8b6846b09f20afc1628c9f0306047c7d792af22de2f4c75889228b230a7420e805b2752006c00c859109024d248088378883b016c00d80190a5220041ca917d0dea084c10a899f26ea0ebc9a4841c995b324433b8a28993304c464c8ca18036006424093490a09326602d81311386001c634c61d1789307645d81ff11a52f160a483ea83d7270c3558f8d283d04c602d81312752396409893a9053a016c0f58a29178a186c11481df074a267c0038beb8dea1c5427c8eb90d652f1614e813103d628a42879157238e2f148b283c10e2e319c42a8a4d17d60ed42408bcd0dea4abc103916f278e182c3a98bd30dce25d25f5c05b0c3a077a3a9c75311652f1602d8229863a3be400e41eb82624ea43a7805b178a2fac30d870703be0e944cf80070dea1c543598cc1096207ac05582bd04524be20efc5fd0bf2077c3594beb97d60ed41b784810a092fae2338131053a2f1433f93a900b6171c2408507016200745ebc61d029a17f22e3c05b133e001c1c886f50b861acc25881eb198202ac28182bd0832171a5e2d3a900b60c747c68007172f33d45c9c6ad00392bd62d78a6d0a522a765948e5894db016c4e18e5893ab249434789228f830c1c4b347158bf6054c08f9323003913ee30d8f2702aa13ea2e1c6012556047c99144fb982a097c35982851db104c602d87150b86016c30e8131100245f437a8677133e0e9427d85fd029a486233bc529134620042958989032a2a72098c05b14d2170c30e829d1386275433b846b0de6120400389e702920e5c2fd868b0d66005c0f581d526320af409882c722aa2b8c5bf8a6d22aa2bd443a81ff0f8222d2571c8f511ee23ec45788c7112a152c58e4a6da2aa4cf45368ae316ff246448e87c111952b8e8aa8ae315e92d1e8b7935311812bd649588b911a2227c1838ea895c72b8c3e088b511360c1c6c247c18a961f02571c8cd11ae152c2d190e294db24b48ad88d3172e228233bc6f50a0a141c33b899e93ab275437991510cde0fcc398932b0a11275637a93a313aa19c43984a698506328a2e1c05b0b861c562d78e59165214a44e145c380b6187414e87150a1e14ac2948801072a45f45e686f503fa084c10a8207000e1ccc2e184fb90020dbc27d85f913a21aca2e1c05b0c3a48641bc814d072e17ec34585c3149323d44ffc8fd1202168c65045c3a38e170c4999193129245bc3e088d88b8727fc99e91c7149222142e18919123a45dc5718d2a8b87471c534892b121a251c236860b0b8529a644491c70b463a3448493c721c5292646588d11192235c46985a318d127fe8e38a4f13fe24cc8c9894922de1f063e08d2a93ff2ec4135933d15ee471c3d1879d0eda296c3cb86591246251c4e9cba112251e5e48f892d22b63812399c98916fd1c5630e89c30c56120428285070cef0dbc05886658bfa3e3c2fc462b876a16464f380068aaf183c2d3944919b90a7614e874f0aad163e1b780068aaf289402d43a18b4e0ed41d089ee853b016c30785a7053a0fac28c85a71e8a05248df4519887a10e42fc445b93861414240948b13ad0fae2fd84410bf90a7602d860f053a169c7a283eb063e02c4055801d0f12163c2eb8c3b24190fae3348dd90bae0e1c4d143a1a91617f218fc509165a101c8fe429d80b6183c2d390cf1e8a270c00393610cfa3d22124ce81277904c631782971f79049e085801c8247099c8da410b85061a3207cc0110a3a437a046c009052e466202dc02f00b6156c046808101f21d346848ab7107e0c7c3f140f9805e016c2ad808d08f612ec1c680f9040e1bd41b98493005e156c046820708f612eca568f6d0a3a1484920850d1e9a02cc09892f081f300bc02d855b011a020423d84bd097603e476e882702160e9c1d182490a7e4f4c00382130dea049c091914b003a0a741908bd500d90a7610989d3057a0b140d793768493013c23d8bf70aae001c8f1864127620854059805d209253140ff82ff1862092416387ab085e04764ec837c821700bc02d855b011a020490380f91dba11ec25d8397295a143c08e916507420bfc14e810a8743016c017855b011a020423d84bb072e03e4a56850f023a0fac7b6850d01660e821f5d1651dba481c320810b08a20a72085d1cd02150e867d682831f8606ee1b98006823b00bc02d855b011a11ec25d8f6d0a1a02cca56924124ba020407c8edd072e2fdc2ab80070c8227fc4c986550cae1a2c08584511ae1042e48b89592056254a07cc47b0ab612ec61d80f9183a0e8c9ce932f0fc503e623d8c3b0ab612eca568f6d2482143405980071e620d9c592405b805e042c08e80f900b621cc3a6828b296a18ac33b866503750476017811d0e9a2bd4085437d904222a208ec02f0216426408e42b39d8e0acc19542598a32099a12ac5a50c71047608e849302150476085802f023a116c1d0825508b6042c017837d111a16448da8267059e40fa12ac02f0e66481c085862508b6047417f83a1111a0fac14e850f04b20cac03981d90b1e095410a80b31f06)) (q (ReplayFast.packedGroup 6 0x20402d89ab01f205441a18637275208a4003866d07f600743568864868726ac0aac2eb2669023602d8343143a023437785b30b5e396405989c302621434810801b07da150a098c0b30f82270a046c05b06861854098808d000a294c27880190d4e1d7c1f587dd0bf20554876832b0e961b741a5870c89e313c402d83430c2a02341098005143a04c417f8637063602c4399847b14da2a741da828f15952a7610986150bf217f43458117023e0b0c16382dd13e21cdc43387d3188e2232536c08d026228bc1a18a1d0426016c30a863706361ccc23d846b016213c400282ff240e29b41618119023e17f42fd8397076a1a2c54e88830e6e219c3e9833b15ea138c11f8aec89c7138c4934af5a40e171c11f8b7f11e92a7600286151b62383c363870494db327c5968a3b801e3272278c08d0686016c30a86a1029217ea271c94b098a24d2233c8fb11a23c8445c408d80b60d0c30a89ab011a1a9c28c85f90a1a0ebc8e1408d86862874098805b0c2a18dc18d80e9064602c423382ff23461ccc911850d0a0e08541f2850f000e0dbc2fc85fd09c61a2c3a9852b09e228ec6a3808d22a928ee39b84f1110a1fd6433846d1d3514ae30a89a70bae0574363870688cf287402d861508ce26ac3fa446780b618dc18d852a8687016c1a1801b08ce1bbc2d885b30b5e001c05989c30a1a102451d90210a87150c0d080cd1f0528ee1a184670dde016c2d985b1000e02cc2868439087a270c20485af0036006409889a31f0631e462e832b13a71874129c5ff04a61c2a233c34300b6119c30e8bc500b5272614a884e8fab0fe43ea4979842645b402d481b8b461a3c2c847d58d5627aa0c8c1910585119e0988343135613ec37a936f000d0d0e02d83430dde16bc2338a6d01661f06a198b288687016c30e81310686016c31b831b09f10cee46388db26ae0cea399d1a30fa914ae05882eb000e120c29546378cca2a0c4f685fa8a57468c283850d193e10241fd8543000e032c10a8c3120910d0e02d8af500b61874098805b0686084c8b6852b0dae18dc2fd46d783c21aca31bc05b026205241a145918c6e4e3439b452b8426422ca35819d0e620b0c0558988868713ec30e834289f7120c9e84343800e120437a858f056e14ac286873306de077a098c05b0262185450e93a909f611ec72c875f195a0d0c2c844fb826228749d4805b0c2a396427d86a707d617e41d78149000d171e8ba894b126a241446d8fa1095513ee50e93a900b618542e3874b0686084c529801d01620afc51d8707052a0d4c83a43438e9628749d4805b0c2a13ec00384810b1e40841a18665003a0e940f886a90dad171e50e93a900b618542c880050426294c38a801d0d4202c472182bf058a047c2fe83b50b8e003c0668b2c8b8f0bf47d78acb052201c44e44591943a4ea402d861509f6001c240858f07220dbc90c850d0d5202ac2fd854303a2105c20786d88b1f141428380b10b1e199227dd3a9045231f400380ab135629021c8ca1d2042016c30a85fd0bf2001c3548f8f0902068405891a3193e0b020f5c94712b6274c4a7413180b604c418f81eb2752119c23d859083d7016c098831f2752119c0f5839109f631a4233805b1356001c8088557875e25e227dc01b2042183c1f584fb08c217642eb8117082606849a844fb8d5633d453883af000d119e72c805a872307ac02d839108ce18741098beb00b5119e1c8805b02620c7c9d481eb2042118422d80070686120400e91a30c3a04fc149814d03da05e222dc60f0bb2175c0ef83670826267c00390c718ed0e460f5805b02620c7c1c88a2904510e4618f82290cd639d49e080ab1e2e1bcc322850c863f1d1454d41eb8262016c4e18a6d063e07ac650800708b6119c1c883a913cd12c64a3893112ba509c9184391853a19fc1c8861d07d631548638419086e10cc2fc44678c3a146222dcca11386016c30783eb0a32522c62a845b0bb60e1c863431f82620a744e1805b0f821bcc2408a9d000e0c7c33f84670c36077c38a85f70d6607540ed84b1057a140c8639015052605fa233c131053a2a7418f867f0f8212044e18467076a171a18fc05b0f8212044e18a9d000e04c414e86f308d6183c1d08557063e077c38a881b09f602ac1cb868b0d6633040ed8133057a004c1638387168e175c32b9155240e20cc58e8919123a249c583818718e52c769038b1d18e6216c42a87ed0f421e045268b1b193232e449592b11136359c45a4cb98a9634944ec889e99334d5ca2c4b1da2ea24d446d88a9163a230a419c83312452a763e08131053a270c02d831d172e26a23e0c9c300b6141428380b1003a1f044cf92e49067251c4988fb312b91f061b78bd6853b1d147f8413180b60a74098847b0f8220cc9d48a292022396464c8c91153932b6109916c9933016c098847b10664ea472c829d20221f045148229153b3f948108007221a0de420485431e2e47b40d0483380b604c43e0847b106625ee1d984ba906714a441985af153920ce294847b0cee2ca42c847c188f6270c72c85918dea084c20ed10d097504c602d81310de216c42d9800701664ea44e18e43100104c6098801b00320a7402d841d0c360ea43ee8437193216449d487c1000a286c84847c1935640444bd45919932143c02d81310036006420e861b0fba1aac34583eb0282) (ReplayFast.packedGroup 6 0x643598005042603e474187148623016c30e804b03d6159c02d801701da02c41a5899f042a024c18f8019130e481c2af854503be0e5c1d2836f238e1e2c43e850f2042118422d9165078220cc633903517a21a3c8c941eb80b61874025805b02aa007431b839503d61bcc98941eb80b632b402d804b02aa18dc00e83950ece024c53284f68127012c2a2805b0126185450e815503d600141098a53003a157c2b380b101da03ac63f82c5183e1c5460a82c70232047c34585fd072e0ed4188846b07223d346d8915706750e46903833b8e6a219c3e9833b188e1c6432b8d7c8677138c2e34311a346327c51d8b0a83d7016c02580930c2a055450e85451356468c0f586a1062206342fd8397229a050405583910abe159c278800707f60e943c5864d238e143c64f865718fe083419d875287db241418388da8677481c19d886910ce1eb43c087d307da1c5c27d433ba40e13fc3e9833b0e2e296448244ff8f561fdc1f68a5909f623ec7d988f687db233435284aa872318dc1f6801c83d7016c04989ab2346287402581eb002e157c05884f1000e0e441b7878b2042327c0d08e988723016c025809303d602c40769121143a18544d591a309e2157c90381550a8a17e42fe83910d16050428583e51af214ac39a886910ce1eb43e9882f067613ec4f08c47047e46d447d88b9105a251a27dc8c31f9224120f5c61502aa18dc0f58007003a0e543b341eb8c2a05540018a0909ed055621f84430bf1024e025805b012613ec0aa8005042645b461684ff0a42005c0768c1f0d661c5474185c282ab13ec4d4805b02aa13ec049804b0a0202c407680070a8618740f545438cee2af20f5c155179a012c04985010ace157c02d84fb000e15140ef8397074a0dbc3c58f450a52268c74c8183238e4abc442886910ce1f643c0882f0a3a3ac40f589228a3b24cc8c984aa8a03016c02584fb0dea1474003801d0b1e15bc88691e923da14044e882c11002150c4d1450180b613ec27a85010ba60de420a92168b1f1d0c28f8b0f1346312c2a1c3ef0a15147600384f70cca1d0c28f836f161e312c28541558126012c02d81550de6120423d84ff0a3a148400b80ed058a307c08f86b31d09148600e8197058a18dc0f0861b076a339a28ec9ab02ab016c656805b2346024c02581550c1e150c28e8521003a02c4278800707f61e2c514864d246a17c4425454380b6055430780930096147459585219df21ab40cd86550a020fec71e85f28a3b012c02d81550c1e180c8d18545179a48a227bc56f221a19920aac15509f113c607580ed13c5116638b871b0cbe46d220ec99f0697363c162415580b6468c049804b0ab6157c332863716560fb41ca81550ece2a8c00386f506ce07f42eb8657111a15143cd84d904d20d2a1f6c6ad033619543b38de482ab012c2af8093003a042c0aa43e783aa07442fd43bb8b0e1c121cac1d703b617ea0aac04b22ca016c2af8093003a18dc33291a3029a418c0ed8767000e0e940aa81fd0ab615143858269052e22341a5d2af10d2219c3d087810fa6518c613897f11650d0e2c1870482ab076c57281548127012c02d843f0886023630e85f8810306847c1404b811a016c0a8805b009616bc377808102623962040c08d0102016c02585b30b621bbc00c801b000e02cc9d4850d065610f421c89d28097023402d804b012618543a486a708b21b7436a81b10fc1087649688d30d622282049c05b0c3a024c02d8bc50095024e02d808d0096024c30e89ab00b61464282850d0a3a49040598007075e0de455c8bc90729024e02d804b1356023410e80810126183c33f92350aae4952049c08d0102016c02589ab234600641f585190a0a143428e924101663164003841d075e0de42fc84370bf21a2c2878141240e053c03a86f5012607f4446831d00160e5409c85d90cae06c438b818110b609a43f687ad06860d2c466877511ed0d2e9a08adc86872bcc48c431d87c2059c385421d8faa0fe4355944713564904282404b80b6012c30a8a09011906360ca86670c9d012e046805b009605463a68a9a81f3084c0028001002e0c6c35985c28097016c30e805b011a012c07c870b01020a3c109814920c61acc0ea8ce90dae05b41f3404b80b6187407c808d00b626ac0ef91a302624434003858f06ce0dbc1d2851d0a42490490c850d0096005c31b814d048a05443a690c718d50546046808122ca016c2fd81d50d1649040c6850f1356468c9038151057a07f410691470126002c0bf8269043a22348da871710b62f2c3d09463059e230445988bf1ef222c210ed207063a1c6c7db885b0f4208749819462863b0eec46d4093852e024a0a8c01702a105560ea83e702f20a5c005415198961bd207cc05b0c3a016c046808101f205540ce821302a218dc19180b105860b1c18e868b06860d2c4ee935f1e990d2e17f870b04d20d2a1d0c65f0e310d2e8ab888d0e6e21a443387a10fa61c645bc821d183a07fc32f88d88687016c04081550c6e037c23d800500020e8491f8f510bb2175c27b81170b2a0f342fe431d833a084c04081550c6e02c416180df08f600144f585f90bf6430c27b83b5022e269c114c3cd0b29055618e8b9682a325e407cc9ab00b608a4307808d010203e40a881550686270ca05801d153e3be21a1cb93000e0fec4324229811a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d47914c9f80860a4485580988a6714cc73647b7840e08cc7a780430f6d2bb62d3860f07d62bb264ecccf030e4baa64cc6f31b7d31de4628fcd115531ce09086f30de20fac2fd86ad0c7a1e2c00e4c698a4a14bc472854911cd3166a259100988f173c7a0805a984f169c37a4c1d8aca0eac0ef4bf3a98a091a5f7c13d0bb103463098d74802b034400a4beb912627644564bd1827227c25e4d22b11592f16473949511592e8647081bd1b9622ca5cbc61d16212c2e47a88fb1202237447e85a316152dfe1b783b496f309b41dd499181622642306c5a70c1a17e25b4ccf911952d9681094a322012d7e9548b2c968f4bd48cb4af591f62bd44814b2d923a23d44598df111312cae48b804b12a5017e102805e84f3053c892405f80be09e2476c8ed0602235a594caf312012c7607a8896961f16cc5e24b0b920a231c101902311ed2c1e2d3905895eb23cc5d088fc95e723cc7bc88fc95db169c6754ae5a08a23ca1b1c5af0c3a0d5217dc35d06c6431c17381b7018a0bea56ec8dd27ba22ba565c8e11ba6249a55fc6fd11091f563ea88e68e43187c3904abda2ee24924b7c72f12de1caa555c945123a2434858892a9403280448e4a5394a61432551c2711fa9087610e88ba8893254c2248958953b18a48694a6d8046001a529c43906de26424bcc97911d528e64ae85a312a528a61d28378843b234c90d821c943b0e149e74a19917e230463988c293c73e34282850707e6029463e8d8293c316a412249dd88ea141c6ef8eae93b724ac933894284f309e413049d193a225524e9c1f5026e06024e8c9311226499c4a741338b5a04cc2ec49c98f12004c39881b30bb126a6020823892f322f4166895892df304c71b49639cd61cba42cc0af132120b672c896f000d173e2e792348fc305342fd86d58daa17fa3eac8d117e623ea3e0d27511cd1e5e2d8855700391d9e2d38753870630ec99a473388ea149424f45018a022412390c14d0bfd174e46885d311711c561b78cbc8dbb0ed42fc46d58b620ed2358c5b10de9174e0ff82cf0ba51a96107916c8cef16d40034667859e3ff22f8c2cf1ff61c822e9cb670e41172e08880c3018e126a2e3c5a91701170e23a937d21662afa10bc003000a085c661458f803a3e3c78c4589806a12722a1c4751ebe010414893f30522258c91a870a8a57384c28545218dee24b2232c46507b5140647888db0602140228ed4e72031140647889051296236c45488c310b224d227fd02910b621843d087611f0246c227dce130ca213de70985cb0ca913c614793be89c7172c91a44619cd235121ddc6fb16d10d563568f32865b0ed4332431d829e0a0c7fc8c1a86230fac1d4845506390ace45688e11dc62372129c51906de1992115c61d21b107ae48088fd1b12168c2c841db8df240c20e7c8e311c2462c4628ed31125055e356865482a3143428280c128b903e6148884e81034fa4088404b8b463a32018c05b009603e42d885b30b5e00c405880ed03e100c60a880310102016c30a80f90096073c2b28e59003a0c840ab41cf8ade10fc221814f0bfd0546018805b0102185455b83108063016c0408615147205440408a1d00b6185407c85af0b6616c437886ef00963964059839100361aa46638c31039e00c42ff8a83065900c625c803104561c2a0e7ca3b193e4de20a8c05b01021854025874902a207ac819415180b6012c040861507761d242ae82b302a200743b381cf1431054602d8e5901f1020602d861d04a6016c07c85af0b6616c4378804b010215940ed80071b2602cc38283550e1502060a8825300b603e42d785b30b621bc40258cc7000e02cc82f834b05262a6c7708349204202020a8c25302a2016a22dc61d00b510763d68aee87230cac1a5425380b6187402d80f90b6616c437886ef00960c44129843f000e00742b780b3097230c4018870b0456032414b804c84a7016c07c85af0b6616c4378804b03b6006c221800701660d2c129832a83b7076c54186d70bfd076e0ed801d0bfe001c196c1d70ecd076e62981db17dd0c4602d804b01f20d0c2ae85af0b6616c437887050e161d0c003801d01663dd461883ff051e28ea07cc05b0126072407c41f1802e10720f5c6a903e228645b2858927a903e602581eb016203b407c8c1f1356012c0f580ed016203e460f805b01260c7c2af83110c1e186c37a8215000e0fec1c8878b0be24084a51864c8623024c1fa804b03d6159c04980f900b603b418f80b1130e157c00c85450622116c1cb83b506de1e2c287902129461934345832c88b7012c0f5855f0ace0c448e3809301da02c407c8c1f00b60c7c4c392070a8a17e4345887d0722001c10a876718fe1924163878b0a1e0cec4af8935122e3c944a5439187f60de45b1878a8623012c0f58567012603b405880f9183e016c18f8987240e157c2a28311000e085463f93c11c860b1c1f989db0f1619342878a1b081e1a2c84883970676249c49a84e315550cee5af8734865b471c903832d124e2aac49a432d8e6a21a443387810fa61474a1d8796862303e41fd804b03d6157c02d809301da0c7c3c5902129461934345850f0162261c2b38545074a0de42099383139221f419691550e6a481c43488670fda1f4c56e9437287624b207cc04b03d603b40588567002e024c02d80f906961bcc18840f9802e) (q (ReplayFast.packedGroup 6 0x17642a680070de2019c2c48c31072116268bc87d910d221bc2b9c7ad0ec208921b6c06b1bda3d0460487231f3106ee035870b05062954a658ded0e861d14649847303763d0424e8d45222e14dc6048ddf0002000c00f8023251227d437a839720ce15142dc92bd0b1106ee03594cb14aa1c2c14181bb1bda1d0c3a28c9306f60e141b6857713ea0e5c1d385450ae615b419380e70b12268c56445738a8a06ec1c287430e8a11cc6bb8de70ace377c6bc85730b1307a4434886f16661d8441d8cd5168e162445d8baf118120ee47788e9089e23aa2c4ce1503d221bc3b088690f4240a466a8b471c0a23f45d78902842f085c4684225a05208922b9cc6f13462b6485b436d80d61c2c1418a5529960db46bb85251bf203ac841436d80d6532c52a870b050606ec1bd82691bda1d14649847306da2e741e88573001a14e45f18fcb1e36478c841801703f643942c447d998324a2c39b45898a721cc437a85b7182515ce0dd838506da2e7483383971eb6396c1bd8745002615cc7e58067005200743ec872718620c922b9ce5b009e1d142398007008a126c3938723250a06448b091790ae61eb443485891ee11f665ce83971eb6013c3a2847300023f2c0338029003a1c8c72186f50b3e16e40c7868b0ae61eb4434937f0b1330646344573a0522e3c3cc88d511a6231c3028bb286db013c3a1874508e61514075908300da15b424d801b0e4e0cac5dc902903d221a443787ad0ec208965ff8799042f22ac44888c71be623120ddcdb71baa3792035cded0e861d1464984730c4e18bc381861d00d62a240dd80631abe25b46f2843f19663514112856d16ae0c9c0b482648377180c3a1874508e606ec6048f4117c6379401f8035009e004c20a837f246a001c10b8bf7066f30043984217a2c20cdc10b8b8e866f45e43d787ad139621a47b88545173a0e5c2f3931b0e6d085e8bc8a4f17fe0db4225883b106e1f645268f71066e15142b98da9173906ee30187430e8a11cc0dd84bf0976013c02e80610a8a085c8bc8f7110d221ac3d68ba3149e2e3c5ff836d86da23f445d858911a52ffe45c88fb0b1223425c7d0a11206230457788d886db0db45804a4f916223cc4648589860e2bba1b6cbb10cb2293c9928aef1201085e0068989042e48d46a24217801a2624677856d08764af410b425b8d7e20ec5e58b8e8377004430187430e8a0e5c7b683cf0b123d046a2850f0e46096c1b692850376496a1b6d16122f20db45ff83378e6a1cdc19b88fb0a9223e25ffc86910d62ccc5d185e712ae251448889550896196435f4337860e428499288cf1192293c46885490896314419b90e68323084c0c8425b80220f3c7a087231eda0e5c301874508e6085c8bc825b000a0edc21f89f5009e2ffc8b08bb297ff23744808e0711fd2ece5d988690f5a2ccc2f3931b117a2bbc46a4bb38e6a2e6c634425b9766001a10bc217250a001a035c61d1bda1c0c31786270c061d0c3a28c9308e601ac7a08db71a8a143c60487270e4613c409b929316061bc45ff89f5097e151466583971eda19348b08e1522f2096a70ac8a31142229c4498cd5175d2ffe0358f41181218743178db71bda1c0c39392930de204dc5818473001652842788d451966189c30187430e8a324c54a801701d605645ce8177072e4fec8b08bff1146224c4528e0799aa19e25ffc50f22f2096c6348c1910d22ccc2f3893b0a92251212dcccf10d221b459988150bce255c4a28d69122101ae30e8ded0e0618bc3138de51baa096c102806b18121c9c949406b88e637b43a286270c5e1c0c30e8de500d201ac70384bb040a1d0c5f1804317fe39b4708d29300252ffe20a837f246a3f1c003856d1f86006c5ff4e07879e0d9c3c380070a6e105400d8fc31f8e0ca212dc62f0c3a37943138dd500d2096c5ce83cf001e14dc0228be284b711cc313862f1c26379c30e8de51baa01ac6f687030c061d0c3a28c930a8a332c2b6801b04b6126c28785370e460e3c7b786f512e62f340fe8e111c0e223c45088a71c1e2292708c90111fa240c4578e0f8dfe2c5a703d2dd10d221b443787a1102a1d846fb81731c0a23046b488b89c0b09c46f982c912861bfc10f4df791ce237c6b488ee84b701a40058045001e00341c78f6f03f6001409f817704b61bd269ccd391be1379e6bb85251bcd37962398de49bdb11cc56f87050e123a44313861d051e0a0c6db8dd51bcb39444fa4dd588e636ec6e9c01901d636f63c38b9c9b77420c036849b000614dc1c74db788e6127488b801f000636d64fa92d9097d36c602884cd1dc92c7e7978a27170a007c0338d770ada33ec221816721dd062630581889097212c58f93ba8b1311e42c446718e5e19c46034d99923e24e428889429b231bcc23e948b0461363e6388941129614444934d85940a243426a889e9b0322ec49c894308de14448044d7f8ac243a26bec7431ae31cb439582e1180d354630e87069a8f1fdc687ca5f1d9d300e10282851ce634640208fcf0e1605840b8825f1806343c04c4d2b8b5e349630e831c9a1f407c0404d058c061dc267cc8cd11c6447447b4ced9b164a82675c51907fd339e075856e80ab01546c04b4b80261e245a54ce38de21bcc1bc4cdd88de11b44944cd3829a07b40bf4cc98fda44c24fdc2e713f53306001807499731cac208859c9943) (ReplayFast.packedGroup 6 0xf479d80310a1e36647e3898901f2246c49e8f7917aa242a07cc29105be3cec68280f88b7f2f5448340f9840e0b7c1488233007a08c43a087450e8603e428785111f8e195c4c489d50b7e316c789886b17461afc5ea8abc8b7f1d0c0188d990a22081c16f8291046600f42878fc71312248c2d1874113aa00cc2538fa910ce20bc82986c1219638e207cc549040e0b7c1488233006600f41188031094e1d143a185bf14b219dc07c8ee705fe3ab45598805016e203c5ea805f167a232207cc54918b6355c0408cfd16da03e48e38d3f12113ae63bd8b3e96db2db44974d578a9238f485f80f90dfa232465dceb9167d316e48c88cb0103284c0b880808cef11bc611873911960bfc6ab45bf840e0b7c1488233006621a45e58b270dc611ac373846f123e16fc65d86f50cee316a593c86d102a219c40288690fda081c16f8291046600f411887410e8a1d0c274809b058630c45608119034e06849fa80130826103c771857908963b6455e8b27121d3b8e1488ed9238e284c0b081711fba3b7e80f832a9db300247e04ed3a19a3d52766c20705be0a3c829929304661edc01d80430cde38e405b801701ca06847aa4cfb99f60f7a762c90316361cd448085af1b193aee37e85111ad23ae63bd8bec9d6f1bdc32f8c4c8b0303d426b85809d67284c04081691fb93ac62a48dfc9d5f243c32c891298b7316c48f46138c26169c2fe4e9f836207ea74ac1a502f53a3e4c487308ce335f44d286708ffb1ff42564d439dde154c6a14e8d88e2154c5cc4e8980a23e846d34c5f8a96317a598cb311f7d3a162a98b3a9cff39fc3844e19851e3862741c94b1b1e2e2a227c39920d6113a73fc70b0c5a1d3a739c49d08262f8a737c4b901d6199270ac8b111e6121c2b8889705ee00c44858c9f88de14442a4900896af152459f40958522327c0208e15012a02643a28e9481030a441028b571aae037c0404e6b923624dc4a08d8f1eb928b630e820521f6441418e459b92d60ec40a786130b4e0fac13c9061000e083c60a8f3d1459164e471824d0f5a21a4252410d8b26166c063810c83532a7c06685b508260da40d480129cd311dc1c1849f153e1772730c47317c612741c585409cbf11ec7a0849b1bca2e3c84185671739353e6a7886c9ca3144c28888db0052232a71ec8d50d22152439a4e378d2218242658e1b0a961b9c5cc4e218b9e513270dcf7f136d38562398c9f0a8642bc7af8e078826150262fc4cd18bd381600685409bef330c9174ded823e081c1958c55058a0b7405b4de99b6222826f3c5490fbd31be63788549bab15244a04dd185fe2b026ddc6951f511b7638a8e570a321b726d4c92b126a144c4944d758dde120424180070292349a62fcc5f05a135965268fa898bf21a43d6878118be367a67fc54922052e2e454890511b6249c4a080f509a615245c58fa899fb24b437e891899f30b0c15e80e51d8d337617f82bd19dd308e6118cdd123133be66a928a99971eb443487d8849b33fc89f824c991f32944944c198a2a09ca5d9c8cf060e23e2306c60d0412169c6e8460d983218341b38a668c1b169c30a8bb30c1931be5268cce984733746114c699966004a5a0c89b12562d0447b4c51920a145447a4c27926a246437c8cf89833169c003820b1ba12fc6165871c97731f6443487ad049a411c9664bb397e21b1c6ba406788fe019c6f484bc975f22c47ea88de971f37943c3801921052c7e7ea92b9189115ce7219003057d1076297896282672964183841d10d101ae81481330a8a27d4027857325d6143c6fc806b0f8a293e4688549119d01ae1128a8100d515ce42d857310c117d623985f50f97126c24e8413071e000c1b38cfd00da03ac25d45f588e617d42a28b9d13ea007c88b804506ce003c1c745f58bea1e74526870b052621e452c88748beb1c2c149887900521c2c13491e110e6086c167876f11b506ee3d08af6826740a409987c90f8a1e8445588c71ab62312099cccf10d21e84035926b236d01ae81491b1043e0b3c16688dc805311cc6498ded0e8a1d0c035870b29962954134828302662c7c0dd85f50a1e14dc292872700521bc42d785b10b663dbc24e91e3251227d41d985450ada31fc81487cb255e21a443687a1102a293c44788a1112a224c544c6ff1ab5293e6fb8173111635a445c8e0511f500a623986f5005205542b680eb097e0ec41c7849d0046445a014c473173a27d41d88029071e445a3e5c7cb102a1f1446788c91122236446885491ad11f163e28a4d0f921eb46678d650f3117d60dd806b299637b438582830e8604cc58f800b14aa1d1464984731e822f8c7098de7149e2a241b383b3071e003c00880451f96008c2b6801703f617d40bd4ac9a0524abc434886f0f5a1d8410b8e9d048e0c3446e4a8988e612fc25d80eb1b75293e0ae836d071e3dbc647436d801e00440228001027d06ee03594cb1bda1c2c141874302662c7c0058a550e8a324c239836d0b4e0e2c1c18a4f17c606ec4fa84bf087e2a2409c812f25012a261c185a708e615342ec8d790f1219f46f38039184e15b400390e5002e07ea527cc090e463ada0ddd1e3210604bc5878149002e15343599124826701ac385828304d22954a658ded0e861d1464981bb06da0e241c18de502662f8c41dcdd3210504ce72d804f18121c9c39181390266))) (q (ReplayFast.packedGroup 6 0x144c6e48ba68a6b05044b344a9949a263466684a91a6112ae0019116894f3b9c50f8eee85f3104c034c0cd0a8100f601e82f880cf0eac2d789010b4e23f42d985b1000e1bc4377861b1a2e25f42a2870b251212fc1348067009e01a401388c70e6a21a443387ad0fa634c446e8391003630c416387a9120a3bcc393856d17c600c213cc2790b36053c4b589ed01d2098c1d88a3e889b144c37386e10fa6201438b863509cd107e2a98c8686e342cc93e40458c4e1e6c14788af04d2320c46384d903fa1bcc7798045120a107c47b837111ba33bc1cfcea50f1d0dc67798905115e07f4378821504260dc400388f9073e0d9c47a85d70cae415c2e08a36883f1e6c14786271de62414641804509b2225413488c71206014420f8215042611340038d8d1bfe0d9c0ae89a6883f22bc0fe88dd1d4e1e62022c79b051e22bc3138ef3120a231c26c889504d207f4022841f1b1a23dc028844d19961e62226c895042a084c1b8800711f20e7c6a184c911e9107e37984bb097e158c54a439f8de60e0c88b43718426085400380310a363262022c8c70e2208640fe86f30de23afc30e89e7052e1c142fe85f9112a1d3c0a0868b06e23efc4b38bb90f5a085443480070e6a151425d88f71e262ecc018858d1c6200340224371809e12fc02888f685bf14bc39741cb8e6a072c39c42a79ae21e2429a82e30e5d0a7e78988cc84bb2f9c4d787d884870a0c46b40f3813e38943a18081058e19c45f381c70f4a29e43ce87a3137e1bfc0798ef2838f38ec4ec88c681e7121c30181c70c3a016c07941c79d6a1354287848f0e561b9c5a240f3921624442379444813f1d0c56f40818e5e14d46bd406584324cf46ad405f851629ca01bc4150931007e16f82070102071c00f403380360caa00fc2a701e60bfc02f84a7013e03e404080010e821d143a18033040e0b7c1cf80bd004a00dc00f82c31862097420f801313123f1c2878409081e1bd4323806504860cac63f84bc84870b7c040839f003e081c13d8a0d0462058452a4065840e1784681856922aa308c1b8824300ca0a7c222839709561fdc3c08a5f100a21a44418ead0ced097610382df0586494c006841e813f03e4040805f0e821d143a18033040e0b7c04f847f0dea113412e85a7084623fc4518921128a24ec8bc80f509a614442a4857b101e20344028a4d1c9a1cf404d8dd0889b027c103808108fe1bd407c800100be1d0c01982df094e00a41cf80bd006e0b0c20f9253131216bc7e388a3124225144a6893b0a1e03d4269846f0dfa33fa20fc011035614f47e3439f840e0b7c77f409f81f2020402f87450e8600cc10382df013e0a9c0e38371925224ac68191551846246467e85111a7a2d0212ec08105be11e401d8b4f027a302424d409f80be1d0c07c80810e8200cc16f84a701e60bfc04f40f98102000c000803108ea03e44e18f75273632246bc40f38102081c16f8ab300423bfa04fcd03040e0a6412e809f04f608cc079844c813f308c8aa809f126e227c4688c451dcd027e611809f113a246c74488ce84bb081c0e3c03b1dfd03ce8aa8c2301e624dc44f89451dce21a43c084ad1642013c87d88d081e7308c14c809f113a246c49d8e89119e097487d409f9dce21a4433886d0f02201440a84ab095a013c04f8699124243ec465409f8a22409407984e90af6107c04f80f50f0a229c3e88ea3073d020602f87410e8a1d0c019820705be02047e386570d3e00c415384a7051e08c41198047017a304c1618c31158218c4321863f033a191417f8007038e0c8c0938bcd08fa0dc42268569088a05040b0814f088e1b0449d89211bc22c9c4a246c19a061b0462d893f12922494593cb271dcd316e3488fb90e7a247c4a18939164f21b440a90248d8324cc7dc892c838f0bfc018832b18fe03a475f8b270d82090c4958933125223344968cfd0c0a071c7d442438d82340c8aa888304861fd648d892511961a643488d428487090c46788d30a221fd477342439d12228444e88a70dfa3ee42d08f690d22090c6a14b2788fa12f2360c8a3125e248446a8e8912891a7e27880811f8e081c16f869f0026010c77f469f882a351476641a79146255c4a289b51221042e24c849b082a2582040c033040e0b7c04084f118110206a6c80471dfd017e16f872f0102017c07cc5250061020616f872d0e5e105c103800129b235ec0098e390042429a02fc2df0e5a1cbc20b8207217206aca6c80128067081c16f82911e7608c41198031007a00cc04081a70026017c39684170e5d017e10382df052208cc01e8f3b006200cc04082310232069c3a2805f01f2005c0d08989000e16d400980190e820fc43268ebf0d6903e610380b718620cac5604081840e0b7c769405f840e0b7c1488233007a08c479d803100661a7c0d380130232001c3a187450102340c07c810b034216d44c493f507e21934345805f15820bfc39e405f9e02017c05b469f840e0b7c7aa82c3064602da153c20705be0a9a07cc29105be3cec01887430e8a081c1188233006602046118d03007a21a43f6878101f236e4a7681350f121a7c0038fc70b560e0428785d70c1e122c95a40f98e86220c3a0888b10d21fb414882df1e7600c43a18745040e08c40408c231a0603e45938677923624e449484c528f103e64348bcb0e86081c16f82910466) (q (ReplayFast.packedGroup 6 0x1e44393874103f2007c2878d031846095c8aa8be1105623d448e891b123222645bb80f51772232a415cd031566220c41588f72012226a415c70110563c4c77382ff185608ec18389ba985730ac4638a691b1930ae8048b6f114e0a0c651869111452f868aa8c231166223c45c88b7115e22d474480f511562ee62bd820d101e20344028a4d1d59095e0188c230a761e44681874103f2007c287829704ae22cc46088b9116e22bc45a84c517723ea47898ee7115636bc17f8ca2977321a44368781102a12b459e857b009e40344584a9592522ee4511ca2312110e4e16182bd01ca0caa12bc393006214ec3c88d030e82143c5ea8c45238e095c4928a951241095e6818c2b17c224fc4a4891512ae095c50f8f9c985718c4681892b12124c9c511c69514452f864418be11276244475186951de92f86745887a872700c4611853b0f22340c39387410a1e0e4c1068bd5185631145f080310a761e443a0888a988b0a5c75f4be19a0631145f0892b1212288c34a8b6c97c32f8449b8e8b12152f864418be118af1a447894c45928a24ec49789111d462f8440788051d5930ae4928923152a34ac4904393806214ec3c88d030e8207e4287839311ea247448d8925119624647d4886d102a2cf42df4393806214ec3c887230e82143c441839311b2233c46688d717c238f414f861d0b5e1a2c32685f90812419a5f0c701168b3fdc434439380622204018850f03f21e4429d87411846220c6818b450fee203c4338bb9098a12b42bd804f01e2313c7d4839312052ee67d488f6968b21fc52f8d1b1105021607a8084937723dc45788c7137622523c8c3190dbe07e4018853b003e143c43e87911d22220c5a28283118e2dbe46788ab112211bc8044b45910600c429d8e9110fa15d456f86df03f2007c2878c29267a28de5a28a371c292d164508d8111f928de5a28a3711f23aec4814b45914e32ec44e4a3781ea3a1c24547919d221e42511cb3f12651e46593887d0dbe07e4018853b003e143c56f857511062d14439823b03fe1e4423788f91216391449f47918e02359c3f98a790f22071c163872d0cae2d3c48a8957146e210c5118950969f359c52f880f20120e4a5a2c89f111e229c44e88970e0232ea593c61d0e092ace45b88f9126e402444e4a95920e246c48e89191846471c7518b6f15ad29064098578946f23644ab895b03fe3af23b9c8c1111e22e445788b10e77112c2c046df806222042a488828aeb2b7c7488d848a7b07fc1838a4d131a200c39b8f210b3e1a2c348814120c625120fcc0310a76007c287887d05260b6462e87450cae105c6358a9b0a7a0bfc063836503ca07e42ba873b126e24fc34887730836242c61486df0c311dce49f86910e7221ac5d187730836242a39dc8830a9221f439d80310a76007c3a28c5d082e0b6463582ff230e1fb47be904c8e7721f423780310a1e14ec00f87451536317420b82d918d60bfc18b82930a7a031c1b281f90aea28dc453888f11221a440ff87010a921cec6978869114a210451185a1114128de018921f0a7515d64a2893b117a255c2a4873910d221b43f688151efa2cfc2ba88a29453152482149d38a4e016a4e1c799137f126c6df927e82470b3c09149af8d5e001c2da847d0de9259e48e891b157a3f8a46ed0571093034c7674809890229023f5c19d27c1163e87b80170b1d11e623c8477000e1bbc1c48a9c825704ac74a92988fa30e941bd83da8f6f16cc0a98ce90bf51ed62d883b10f5312ec2b087a3897e39bc25d4799a10243ca3c2c5d90bae04f4404473d808614c424d43798d1e2292176c835115103fe0aa8664807718741b185af06f200ec01889ab173e1bd400380ff07f61e2c20b90f905d91a262a4891c8c33250c2a48938850f0a1c75f43418682221227bcabd0af10f561b1801c844f44343008179150507b611383d506ba07b40ad84158bf60fac35943d581be485431b422786ca0d7c0ad8f430bf505e60768be081ff16bc00e82531cf500ee1bc80ff03e6105420b803b14ce0a1c1138149025a16cc09481790cfe18fc83141798c3207e40bc403b807611e424f4227800e03fc0f98415082e11dc24c41f3850e33cc1738e1081ff0a1c104820b0c3a001c07f837903e60e0c20a868713f6010411383d483e70de430e80ff0416082437880070de60a1c533867f03f207cc20584171452127c0208227185507ce1bc861d01fe299c33f81f90d0e082c10486f1000e1bcc14382e713f6004c02089d300160e9451485f904a61b1c0f943798c3a0bee1438ee083e70d9406f82fa81ff03fc11382090de6010c4c48041007616bc143800707aa0de400981f30302002c1d28a290c7a17e21eac41506f6004c00587b486f316bc1aa86f30022102c7948379145217dc005817c81ff16bc30e83d506aa03fc85182ec87ab1bcc23c873c85db0a1c84a83d5245a1a243508f2881ff187414390950b5e19a44c482ed0cde30243f58239287e1edc379820b000e3c2424f837b06ce13dc2fe86ab02b63e3c07f80cf01ca0d6a39ec477215a4a92360c12d1e451a7e052850a8d33315c0bd46778dfa530a31ac553128112a645588ad205212a440145c1873a0fe42b2847b0a0a030435585af19222124a1789892945166e47588ff11aa516c451458d927e24cc46088a71292257c266854701ea) (ReplayFast.packedGroup 6 0x532c6bd834d0efe1624041821500523bcc23f816d070d162674094c5115d0e1e6c2877d15ed05b61a6877f042a00a4649805b1af6189ca658ef3083602442d486690a9a175c0b68fb1070e419c67d4091992600a46778bc300b6106c134902902a216241c08ca7009e21a4436886f097a12fc59988150ec215141cb91971a5e2c24708846f012223e23bfc6271b91085631394cb005235ec0de8ef31a51020e014834d1af6189ca658ef3042a16a420c808310f910663138ef31105020e014805b003e0e044398083110214445b740838052016c3f48a4d010622744518549186d020e3f9877f0fd2293400f802900b6100c47c893b01063e9c02787ef1765100e649846f0a22152480489af12050e064808947114a24f464f88be842b007c0148c93069a016c6bd862729963bcc10a80071876084c0978129264211ac2a685db13de17640c187c3032e2b7c5a583870cae1c940bd840307a20f5c29f9179070200742228545264e21a443387ed105e10643d28255128e229449e8f7d117d1e96451893b128a446c45e4419924209544914381814631fc15f80e909810d3601485a70f4a08541a68007219e0524426434d8f4a00a43138ef3010a169ca658c9308fa0ec465e8b77179a2f5c40585a71ae219a41c08a77069a1062405cc530d66006440547a58b4e35ec313802919261e945388bd713ce25c45bb8f1f18a612ea3d2c6271de6220c64980290c4e532c1d585a7076227bc09d8e3f07662ea4005858f04d20a0c57b83ab140a1df63be87a49a53054447a88b311c20b246948b5e9c7f0eac01485a70c4e0ec44f7815d0f351d9664987650e1138f644984d711cd38e637f8201108d17ae1cc85eb15ad1a26344891a9c4b24e4237891e9c232264237889c9a7333bc471892b113622d447b88cd1a722962701c6ff10e5378645b846f1165374618188769b6741a472c4beb80b2142c283843b07fe16c45ef4af782a240a457b48c5918a2fac4704d819b6622ea3bec77d23f1356e49785531275353e7278938849b1eb43b0824d042d2fbe44788af116e22b445a88ab0aa632525bbc61b075625f422187a2957f22c47bc88b294cf03d41378d5a9053151c5bb47719a9e37f20a8c151157d179618388ae89db152c45a415190fa1c04276887281a3169c147813b01a206040d88dd080770a2c01885a71426002c6c08971027603445338cd3007627bc5ed920318a6054435944ed9052189c3b882fb0bca284c00584ed0d6e0a3c6e485a717de374609d8e929b93284c2f2811299f733ec1ef84bb0982006484d4db9876244ba6c0c0050b5a41ba65fc5491a99201e40384e6963b2c744794b118c4e2c42276c88b09da2afe55f887c89db4e642764b8b80a232fc6d844ed90fa1be4903860d00b6188427687490e96252c6c7877110fa1be49038a13171513b643e86f9240e183402d86211b0213b45048fd71d0519f6396872f0cfa301a5f7c67d17dd3666221856e9b03481c8ab862129c9218e4318b1a9af71d1454b4d718c1e3c7c33489a31adb02143984d5b9cee1cea4cec6e1136e2cd478949998c1e26622f9c6e10b2104962f98c31024a26726abc49917ba14226a8c281221d352600285b31a4d34fe5ac8ea29a3706742d485d718d62bf47a84d05817e307a67fc7430e5533f671f871699e7187c86c4cbb914e236449980510992129a1d0c7371f6e219c28a87d3127e0e8449c4033803200ca652c8b7115e22ac45a88b30aa614548204ca3994a23e442988ce992f25c425e4c91840e0b0a362c6c70d8a1c12644c8670fa625fa643c737030e507219ac33510a931ae377864f087a194a62dc6ab192d30be377847d08f630ae327865508160ff2614c41309390c861908ec894d300fc066849a942f0ecc0aa8b9c90572ef49dd90b31e810ca600c801b06511f966a48f0e8f2300243179199189e000c8028019077a0f7a2bac9511a9a243a299c94d0dfa2f8227bc4f71239122e79b85330101095e0278a0c842b08547d241f983f20a4c20d8257185e21ca12bc085053a0a4c01882571d7e1d0212bc48b22ae134412b85750ef32cfc445457589a2285c408448b8a92186449f890b09a239aa0fcc031091607e42a488b7127e007c147874f083630a42ba890b1cd61862245c8af003e0a3c482874f1852354433141f9806207e400f828f0e9e106c7488c290aea35442458741922a245c48780d91221122e8ab825717c235344538bb901ea3a1a12bc93f1cd624e20fcc8c104ae20345268a5911561cd439c8daf05fe29a2042c0310a1e14ec00f81f90f221d0439380851166230445c88b7115e11bc2a48257101e20344028a4d14b222ac1068eac84af2cfc4588bd51686223a042c88310fa00c429d87910e8207e400f850f10560214245846f04ae240c80488a6891723e444e84d301ea15ec408880d0ef22934041848b0e72013c10687e484af00c4287853b003e07e43c8874104ae21f44158085135e2dbe2378d6710e126be3f48a5f149a203c59f8e1521b6122c39a937f1d8a1a2c701448b94b22dba042c54911f222742698271010a122a415c87d04ae00c429d87910e8207e4287829717aa3afc6b68031110220ac39c932726fe0bfc4dc820d135d2f864ab8cbb122120ae38088690fda20ac5dccbed122920ae4368815167e21ea12bc0310a76)))) (q (q (ReplayFast.packedGroup 6 0x460437f8659162e2aec77440899aee03e42928475093244dc6ef8089011612343a180b1053a02ac08884f7179a1c2c31784e289ef00a47b14075992600a403a919e896f149423a8499226e02c40598cad241a001c2d883670c3a03fa03acc4f21b601d225ac38b0f124312246c46100610a9e1cb8a9884b70b0c61881a083171d0c153409191f2024447f4143814211cc23e8971031617840a18d09243e1d343a5825d27dd050e050814319b2222a0f3c0a112e21bcc142879e8287062c2f080a10d6e050c239847d12e21bcc748825d052e1e7c46887430c81050e05081e702863a420f3c18b12e211f423986b70bc2054412e882703fe1adc2f084330d2209ac0ddc3070e6e06ec434418b814206266228886828b0a4c75f40a18142220c4b8847b08e60624502818b0142051449281e70d162754348892104b6143c6c787451a15096e48d868908d61bbc27b880f100a139c1f289eb1b3a418a0f3c689157a241c50281e70eaa13da0f3c92502a2143c6c787451a161cbc395892314ae195c33d891f0c16096a0a2c1e70312062c2a4851108e628140a8847d12e211ac377829304ba05143f48a4d0f9e139c1f28ebf0a9214445f085750e6a12343488914891b15242888be110861cd4993865717550976313853c831721cc0c480a108e6054423d897103162814246825d11ea226455e891b0d1203d42bf880d149a3ea446582831ec23f0a12ec25d11011236235847b08e602840c4818b070e020c6c78a05091a12d42a48dd511f22cbc44e44b58efa12d444a8b4f120512d68048ba718da229a246cd8f11ea1a2449384f716b22e9a12ec5110a9228da0c5c0a11105062605084731e3a25c423d86f308d61bbc6498d8f176a21cc0c488fb123a24dc4a58ba71b0a21220c4cc9310e6363c502818911ea2264344892717ca2e9a0c4cc9310e6363c0c4890511523754804418990e606242a488f90f9a22720c4cc93140a21cc6c78ab3028a324c29d8d8f02a21fa452f87ed0f9e203c42d84e709d215ec97591530e360f9404d80f10cae0b1c7a880cf058608fc08c862113e105be1868dce828b28140a8848881430284095c74d0d7104364028d2c81431bbc05084b50ac604345048ef301fe1c2c239847d12e214f41418188821b02842b08563003a12dc4b886f30dde1874313862d028a2c4c0c487430e1205bc0948c3f0332062c603896e8143097409580a108fe11f4313862d03121d0c08684c116aa01b20c4c6410b120df42398edd08f60544235818884bb0284095847302a211ec23e897108d62824779870b04d214f476e837d0c82062612e8433060e06241e244338cc624121e2c9710de61bbc6538737033a1a2c61780330ead097676e837d104e19040a88433031209740918ad11ff90976976895883131d0426a8d4a82570284239847b08fe25c4379846b0dde0f1430e8a091de61c2c13490cf0292418c345812b0dae1acc1ca87b704ba0af40c4412b92e2028430e870b02921bbc831868b08e61bcc005812b219e09a47798a0908fe0f1423d846b06c607ec0bd811904ba0e4c0c4c43302a2062445488c311e2236c910898284bb28ec87892f88313054412e88810a2a4bac0c48855149a4e4212ec15111660b3c12e418982a24bac5d0885b10aa1f545e587ed0f42293424692a1031222c21e2c01907890286050821b8de61bbc69240a188e605442358aa50e921d0c6418edd06fa086c48b84d514d6028210dc8271dba0df40a886630e82048c13884d51ae6086a53bc85b09231fb4248448d859e38ec246820109aa237a3eac89d111e224c28a8dca886723d444a88f309aa1f52086c3b70866006408649af9d020924455493d91ea23ec6b388948fe7241445488db1186252c493946911e11f5647a88af1bb623e23bec95f1152230c4a58b4f124d1dee4b88199185d10660a88d2913fe10644af895d1656252a20cc4ff25cd100e0a49062878b0ecc03684c0874f230455f88ba870f385448340918a2232fa041c6272996020c048816d88fa0014001841b07460a0c25d84bf01d62fe2048c02910fa00a41a6805b012211bc4404091812200a43138ef3299636140a8848e8123189c779888300520d3402d888114be203c31394cb1926144404888a716ae225a048cd7b19260d3404185ab0c4e532c005809114be203c77985110ee600a402d84028123189c56680788107320c041834d1af6189c1c38adf08360574048832503ba52ac10985ad023e0f141c940918106106c0ae8adf19061064313816d0b5a047c090809115f217620b6c0830836059c3138ef31906532c6498cfb074e1064014834d00b625c40ac800702da005c0eb91410ada396c64b43878c4e00a41c3853d8b5a44a21c3c627069a320c041802900b63bcc4b881590036005c1db856d0975085646888b903fe16243bb8a810fa9020e0148c93069a016c6bd862729963bcc0a8808307021dfc10a9029129223ec3bb88b9123a24dc468879d08de14f21c0d4cb19260a0c20d800b02fe43dc0e98de320c2001a10ac0830052324c1a6805b1af6189ca65877f042a02444b8800702da0e1c46c88c7119e224445588c91ca23df43bd873a81230d343bf8215205200a4649805b1af6189ca658ef302a216b4097854d13de0e0404891790fb211ac43487ed108216943d243878c4e) (q (ReplayFast.packedGroup 6 0x22a44af923d126a245c264860b15b501f60d1802d090601d402d81b90ab601f44bd8b0c8373009c8b2805b006205443a78d112676529468b8bd910b621745e58ba314020e1c225860b0d7e27546d683790f9a36220d1c29302233afc02d40678c3a084418e404b8906000c00c8858805b00c402d81cf03d63964831814100ea40a4013802d12ba22a44af88db24e2230c3478ba4805b00c4025805b022200b40e7861d004e459403a806714ca02ce0a88cef190e02ca033c075004e459433f805b0c3a012c0338111005a00140e78e5903d6418c0188cbd074a053481981a30372002c0a88dad03da06040f28a6519de36244bf82491dae0c120f6cdad20521874854820b1b121d340f6420b92fe0b3c1248b66837300c40a88027052605740b182f519de06e492085090136309c1598c87223e36b20f5c05b0096044401681cf006201d48148e59004e459430e81510d1607ac5eb814d07ce0e94005817f04d20a4c67787d910d2219c3d087ad0fa6518c9288e2312fe2f220f5c05b0c3a019c2408e59006240cc35980190aae0c445b186230a11073e115805a8223001472c861d221a03e45eb85fd029e202a016c0270096016c72c916500ea18740189155039e0e5c1d283c1106608ac8aa9029022200b20e7d15522ca05442fe8cbd029e1a2c814802d0962044451c892711e249144614111a2ca054463385a3255a044416688b9204622d2088c1511126239c45692d1231602d2025c05b1cb2009c8b280750c3a00c40038b0f0292279c2fd86b303aa1b5c00b811100960eac8aa806f182a00b4531902916162b2ca52922b1789012e013805b0c3a2c3c0a485fb0d66075434580750062002c1e090e502fe0c741348293205234a420c8d112676012c98a411180b6001c0a48e590c3a0444426807d001601b4141817e8223016c30e8e59000e05242fd868b161e00c40a8862b00de2ae460a8cef0e6e21a443387ad0fa64944a0e80b38566238a03aca8500b5019e1f780b2805b4594033802d22dd019e0a8928310d2219c3c087d3039e388c51c88a911b648f44288934805b05448ba871910aa2934016854b1b4648ec473402d82a2233449888e325621a3c556402780ea009c40081eb00ce00b41778137051e45fc11c820b21f1019e013807500b6183c10a402d8222009c28f807500b600c430e802d03fa40a418e8283029e086c2d88e59183627dc1c0832919ce2c32016c075006221dc0338111004e147c0f58c9300ea00c499d8d110a52143c02d8337005a0d341e5804b120e2af444c891d165a20642c0404b8d1e0bdc0258f7914a21dda1e5c947114a248c6cd88be805b4cec0a894f315a611b4016886710de10bc40b87610eee168c6c08df111490d3602d861d08f605b44be83ab143615942324067992601d402d861d0222009c28f81eb00624cec2878151120223d444a88fb115e36242d18a49069a11ec0338c1d12f90d3647b846d01690cde17f8cef24d20c0c1418c1b0d1e28fc4c28a4884a72424496892b12624c7c49942158b4e3d12013c02703d701d4023cc4500b500b6760927a804f01d402d8a8508060d343a18111008e120c03a805b03d6142c282802d004e1bd4115859f0a8a324c03a805b006208542b282530c36213c1d58a0702ce0f7a129ccef17864cec957886910d621b45e58ba3102a280450283870796182c6b0421599de40a40a88ad3255e21a4437878110821d840e7846d16bd07ae088834d0e8601d401884032676011c24180031926016c1f2833728c20ffc21d84390a0e009c261861d0bfe05040a78cef08162f0c10a82c70e62195c0f5881b04a6248a205cc9300ea016c0188cef15c62b4c30e85ff028208542a589af15910cde205833688070d343a18111008e120c03a805b0062169c6fa8b9f0dea00b4285850717d635e40078998869b011c001807500b61cac201860f0b4e51bc3c48ceb0699100e649807500b604440188b9712dd044603a831f00b5011e03a805b063e01d402d8e59022200c4023860f08061e245df89c90e62176437a8e7d1801100e03a805b008e3964088834d992601d402d860f069a100c4d5850b0f16141405f81551b561d0c2b744038c1e001429e812f161e05244f38a9d20c60f4435983e702f5011e649807500b639640888031008e25bc3a184b518261cc405f85090a1611ec2408cc7000e314c20144b580ea00c4649804712de1d0c02d8e590222324c03a805b0c3a00c45df8c2d0dea12d44d58b0f02921acc83140478222324c03a805b0062138c0238bbf089e12da271c00f18264e9225bc00709021ac225ac017198e2c6222dc7250e09094e49888a51d12235a088cc9300ea016c01881110e62207412980b3001e0fbc6008047000e3cb4227c28f12c9094e03a845a8223324c03a805b08161874059c0b30e2a395c67540f9876232f2059c43d0d66518400b8e5904a5022606481b3045e0bca03ac0751a8a482c6bb4075805203e403a88bf0a4a11d404484991aee00fc25a894f0dfe12343a189471926256c498854b096e4584993895510d218142278bcb0b7a244c32b8a1d2189022607c808880eb324c03a888a8113149423a940e80eb12343a18525053a03e423a8c93093235dc89b80ab016602c46ef8111096a12dc03a80890052313c70985050a8a4c9c4348bcb1666) (ReplayFast.packedGroup 6 0x11d4859850b07f60c164cf84228327007435587dc8233128c2b8916e807b1bbc379847d12e200f41db84c100c200743bd812d19d100f64b88291060a1bcc19a81930232067411a803d04610cd637986ef025a04a2182c01b003211fc4b8847d0de6016c0a8948b023e37b46c8825d0c220b1c1d08f4718d645e217bc5530fae3b9a159c03f0a4e126a153c0631bc90936709824c850b144c514424d977a3c5432642499ac60b844d28d54844f009c2928d77007e3a3a02ec05d1cb1024e0498a1724aa0ec43d142118c360eac0b285fd0d1614d20afc28500c6057c379875d12e1057e1428d5d12da0ecc11380ed04221bc40af42278d5e0922108c96d07663574076815f13da083c10882268493443425c8c1482ff136402d817f02ce17041ea421d8ae2086414b82930506229c48188d9043a085c4928d110062327c49f421d8ae245bc49980510265085e01481ea842b11d48598499093644dc1c2896083ab0e340b341cf8a4224d20b3c0af008e009c8b2867f02ce180c3179235289a4fbc0e7934723c20a3c8bc8741160220dc526871f1c521b6c2a28f4127e207020e7c027289a4fbc8b281d503f61b6c7a0850f0e2e216c42e885516662e8c526916522f21d049ca8b0112ae30dc0e78b0883f745948b091790e82386c41e895682cf011c3858297051e059c01381ea83ab009c8b281d512a507b671b860b1299048e2288123106907ae382870b03c70a4c3a741d5804e078c0ea917483c7257c4ac8605162e25720eac02712be256430291cd0a8a0a9c5ce41cf8a8a0e5c5ce41b983f6006c0ea86d507cd01f630e828300f9058e2c48891115609c4463413191a2152c46640af808e311430e8027150a3afc38291e1052602bc09881630e9e059e718944d0a3650320b1c6a90d4e078a098c0af0d16011c30e87051d7e0a0c1498a85188a11d40138131111a1d3c35387db02ce07ac0b185fd03da349a0b1c475037215140738b5d039e143c0b141cfa3c21c6c14d9035236906e60a481b9009711d4025850d23d6445a0dcc0b10371059e057861d0e0a009c75f829302621d3c36581cf02ce17dc1f041cf8c3a011c0578705004e3afc14981310e9e1b2c3e886cd0fb6311454285fd039e11d437a804b000e445c1e890e4839f187402380af0e0a009c75f82930e9e1b2c3e887db050622343458a8523c211d42a280ed01ce073c2878215195a07c210accef066a4baa0e7c47502c744dc24c4131815e011c5428c4508ea38c4a26851b1bbe4a3428540af808e3afc141829304d2009c54291e10c3a1c146228475039e04c410a801d03c6019c2fd85f9028205240b183a5000e02bc10b851b0abe355a10bc0070e0a009c8f0888d0e9e085c1e686d90cae1a1c7818c791f0633bc10e87c1283a164c63b421d99de216c1268860842f001c23a849d00461bd210ac3a90bfe059c1f0845508ae1d3a0f1c215003904c60e780470c3a1c1475f8283052609a45428c4508ea009c00d814d0e4243bc83186f11cb20874446874f198e07bc0988325042e078c1e88698843b11d4718944d0a36377c89a41cf8c3a011c0f581cf00361f820f5cebf05062a14622861d0be9073e023861d0e0a3afc141829304d2009c54291e1188a11d40e7888d0e9e07ac37885b11cb2085419582171c260e3c2918f7525f5085e8f08499093a143c6ef857325d640a442d885510c21eb45268761043a49ec8d8865d163d085672c85b30de2009c75f8293050622345428475015e012c2a280ed1b660d2c90584990a1e32720f5c26908ea17ec2fc814902c607ac00c83b503db474425541eba3c200748a481550a320ebc0038c0b2752195c81491d50a1e4bac58f88551b0212a445a41cf9c62513428d8ddf1c2640cc28441b99aea00640258e5917be20b20bfc47b00c23bc2023c0470059019e5bb8164805b00b45da802d00b6019c23d81cf02fe25f487785670fb505fe018805b00ea019c23d81a319de40a4016861d02a2009c005817f03ca06e41348a09294a2f6442d88610fda1e843b0877723620c1447a851729a105fe00581cf006201d402d806708f6068c814802d0c3a0544013817f04d22824a528bd910b613fc3d09462839f00c402d807500ce11ec0d18cef205200b430e8151004e073a0dcc03100b601d4033847b034633bc814802d0c3a054401381b902fa073e0a08a09294a2f6442d88610f5a1d8410b8bf3236106e601681f500b601d409f815b0b66418c3668d1c8347187414180b388361a94005807d9caa29fc0d6813e80cf009c03a802d00b600c45058151267652945ec885b10aa293493d85a30cba019c03e94f311c101f603e892b11ee1f3445a407d949a1fb4236884115ba4f24657854b2789019e44c8893113e223c44d8201204500b603a805b0062009c0d1807d005a33cc0a8916500ce02cc0a88a3911e248f449a890529c6236a059d02902a2073c0598d8904e22c7a033c8a703d622a2016c07d034600b4013916500ea016c01881510372073c0f6821500ce07ac453406780ce240c55188ee842b054447a88e113aa0c0c64341ed91fa362c81c88e883d70de444990391129019e0f584d50c16019a0f5c8f304e22eba0e7c8af1b5a40e4456406780ce23dc55188e280cf11b47328adb0fd2167c2d1898d00ce2404476901c837345944a98a39124e))) (q (q (ReplayFast.packedGroup 6 0x1a0c47a407f9906308c0a880a500fe1d344458ca5066a11fc47b86911136233418382cf13e61cda052c9211232226448384cf0fe901fe9a1807f014a237449440a585fe308c0a8847f052604241af82c7218e1c6442d87a10f0223141c3830d0aa6233a03fc0a5087201fc44d889711460bdc44e407f91ba24ec49488cf121601fc0ff826d137a18241cc844707921eba048cd8f02a2340c446871710aa2934094809110f904a65b689328123220c42d87ed1b1e05445fd40458cd22234641866900460404022845f0cc2195c6c786272996054438b885b10ba217c3f68ba3102a02441498cab07a2259c1e88ecf127e24ec49b890b0d223dda048c1511b1e1c5c42f88150e9e058c4458adf07a2259c1e68e1501221cec15940458c4e532c080815108be008c73a86690cc2195c2d48a65190601143798971025e04a40ab820b033a0f841ff8c890789082e0ab8151041504a6461895911b652a448288a907da07fc3ba8737028227cc09482c9033a23c2105d02919de082c1ff40458c4e0404334866114ca1c2c1348c830046532c0a8845f0cae0d5c0ab804508450d5e46188db124e0fb450a81ff085e1e3a022cc8303fa082c022415787ce10e2080c62708be39d433084550202532c6db8c831bca085c2988be3171e420c2b18b9c82031364241845508be008c3368e750cd619a4330865702ae102c29883810936042c64180c90fd6058c2329029163e0f0408084711169055e6418156869f3a34495415788aa002c241862708be008c73a86690cc2195c65985d502ae0a4c826870d03ee06046818357069e119461a86fb2592219c3e9884482af220c33086690046117c1e584831cea32cc1c184550cae0c1428092e902ae23346d48909113623dc471830114cd055e25884ab02ae21d2255c8af11e612ac47c41578a3a055a258c88f112e2274255c6fb0a26151c42b415791ca055c449851308e220a2254c6091c39120e3cd829319061364239846b08aa117c01186690cc2195c232810188fe22d4466893311ee0c1c080447f88fe154c65188b688ff4dfc43488670f021f4c1c3847f099e22c44bf88f288ff223c4bf889488cb257c4ac8941122e22a449a8457899e3a3222ac62708f2171a062c73525c6480205dc0c501761faa159c897113e0acc6b544519846250446d892724a222a449a87b100a213242a987fc8873054445b8daf183222ca20cc2950e15102e3a68531021238aa080c6fb12fe214c1678855009e20d452685450e6e27d408044038d22221a1ffc1511b1a23e4628827287cf179445543e185fe341466e43df81be033a1eac8f908de23d21e8ca051b0a24721e6c5d311f5034e069893c8797163448143c1916e3f5447243b3a5d21c721d4cf6700e10e1ea6392b7095a2b5c0288896870314c44e1437991ce234447d889f192a24aa1aac151124e246c470889911ea291c48e434d8aa6233418388f6866b05444ac88d511fe24848a18d5b20810cb63a78b10864b189c7a542f58a9224ea159c89f0a922272114d143124104063488d5a814b249465d893e804719b419a802300720404052802e820300e4080828b1515040630786690cc2008c27c40a58b5211d40528cb1020106667e68fb5116500e633480230cc200e475f81e31449064e0a888e71172252c9e48c651f99054e1aa8192822f0fac2c740398cc2222c73a803900b602a623a82b2807319a43308023066a19b473a865700b611d485980a501524bec24d85c31b823db401c854502a6001c8ce92c910d2219c3d687d302ae045c9389250822f045c96b41579c7a237a054c6690cc2008c19a866d1cea195c2d490b3014a02a40ab91c11bf1055e0ab88eb12b222f44bc91710df620d417f92cf061a0a4c46a8fc319c1055e23a8dc102ae1a444a59175033102a63368335014a42cc23a86690cc2008c73a801b1b820edc0a98cc70152252c8ba89592952066649a891717ea41ac54940a988ea19b419a80a51cea42cc55780a9000e467404d8657033223ac45e88d5061a447a0ccc4750cda0cd40528e7521663704011865702af045c46f88e71c6e238a0a9c475228a397c6f79288822f1a4423a8dc1022e219c43587d317463f343e08f771161045e23a8735130615145578df9015204c48ce8006820315ac00340a588ea0fec1c18370804719b492083351cea19a42d480a50002000c24180a90a0e4b044e1855b0abe016c3078b9f065a1bd468b80230e9a162c17a80ce814b19b492085a9014a001c2408f8d07f640cc4e1805b0c1e0e540ab40a5866a39d433580a5022e082409a8f4705220a2c13d83250202016c0218e30820304d410485a90dea183c3db8c2d08ea0de44eb80710326040407740a58cda490419a8e750cd616a44b080a51c62016c3078c730dea140c0cc86ab1b3a0faa08bc66d248239d42d4834d08ea11ec02d860f06f214241fc863d0dba2ea45388153022e00744d3810104510de62af855d09fa066600e819902ad0d3633692411cea142c28392c120ca18f42a2855b003a46740a9805b27fa0d347184153800a054c576434d9cea030c336924125820cd433586690cc2195c0248dc1289a118c8e8859d14e21d34677834d2472230c457903111590d369648be719de058c4348b1f0f5a494219ac33500610cde60f89df13d50cd673a80ab0cda) (ReplayFast.packedGroup 6 0x3cb461641a384f2068a296c52d1862141c4e0850a8a5b02c44e244ff8d1e3d4a258c6f309310bbe6ef857284b718244d64239918e22bc0ff85ad0b561bbc24c849d196600d401081630472096c31385de84b71bc432b8a9f082e1e24009890503560b0c58f42398b5616b4377849d006a058c01084990a1e32cc45785a90de204e4604890505fa372c12d8876827b08d409e8e53093a08cc1c18f2c846b08d41778238889f47bc018436d8732133c678433180a20e5c7b2904685df1bc47348f2c84533024177822884a316b425842298a7230243c4813d045208dc3788f2d07061772114cc09027a14e43c484970bba36842584177806221da0a5c13902f504fe239803d01ba08a409f85830a5a14c44fa8b9d1c9638cc24e413f81ba08a43a191e10e9a11cc01e800b1e822f8c6ef813f06ce0e3c007801106da28ec7ed91e313ea379454785451b2618741158363029a058c8b2817b1db61f0c160887720524abc43488670f421f4ca0e895311862a24482413f807a03745f18f4104521d0c3a68473097612fc1d085610ac6003c006801d21060e3c7b78005027e052c38582510de9052e8f0800b0e061874346814b02ee209c1be887703ca080421982c9060609c43ad422988e600f419884bb097e158c5528229210613fa1d0cfbb1fb60a7a198c7090e0a0e841418330874311cc71a43318e0a0374239803d07420d9c1e78b8f001e17bc19843a18e0a0374239803d1b6e32cc2f783b106633f6c53686f481bb037419843218bde36e2114c473097612fc2b18127a10651ec1c7849c81bb11cc39e803d0016037425d84bf0ac2158c2c19113003a2f8c841827b029643d40e98177026e04b4009837f23b1037652a8473007a002c38180dd2226127424c9081024e14f410292932802052c0a391dc824f5134296906708e61cf44fa804f21021d0c3818e970016421400c8017089e049c1be83b709e204dc002887702b205dc11486b51d3e1f0c32842298c8245e4219826f199634c2093c4731b710376239803d079e0d9c296840d1e5a03742b0844f0de90376239873d1d2e27d406e8594807b049c5378291142600f42398f5f215e160c296879b079e2e7201ec4d9024e284c30e83a1024e29bc3a182911c823b741908641086617b444283070062054450986031116036432f822904e641044ba91790a8a167c01e91a288ff14544ba43a190ee15740938a6f0e863b7402d81511c82222c21983030bda0b2c20183a086430c8423f455d824e18745094127824e09963a18e90824f1364a658e410c3a209c2b8814304ca049c32081ff086609ac183878f1c821364a65861d0ae2050c1328127104e4784219864104d610bc3b741278a7a35742b0812684cb223443b84d92996390430e8827052e3a442b8814311161624320853d00c625b46ae85751eda15142b081690f0e113c00e826522260bfc4f681d9200219542ae88671df51626445843304d6162432f88848b1721e42c4c1ff060e30e44bf45818b5e49522bac759097915ae0f0924c8acf1bdc32f8f90811f268c250808f197115962d08a7b1c7115763e98af102a23e4459488f48ab7298449945598c3a1da22abd1df10e9151e18b8d368a7b158c7c5453b88263dba22ec00f08ba104c3f345358c5a0ce466c85f48a53470c8d545219aca2152281c0b1130d140659b875089ff14b45f140ff987a12fa02ecc3d097e12ec030805d01fd035e2ac80d681c713fc071800089ff4b4c07180a489fb0b3c76841a3945a068a13cc28304f1045e0a781170ed1029e30e831d014e3e6c1078205001601f227cc4d11eb913de2d784da89c71d0c3b2406f81d201ba0aac4db1f1a0fec0aa878b0add130e30d847b00cd029e0538d2a89830eac23d855b097512e669e873a896f47646f244b5951a48443ca84b18b56476a255cde5093912561418e7e80d7324c66c8339176a18b40b18a0900d5120e288846f158a315a113c1ff016902267d88cd0801302a414b8027044e14946a28d7725f6262404482f3246a06bc2a681810012384a240c54300b511fe4b88fdd1aba052c713446599421252228c5b10b66478a227c5ef1f0d111e32d868f0a92218c58044399e461bd2205c5a10bd507e62b881f887ff08ec3e2422582c608921f0cb4711d502d638080b4870f128c1c343cd8c12262a1e5ca3f131d0f2679189c286e311d41b843c5a7921dda1e0c6fb0ccd0e06791838084bb001412e435f84e22ad21abc6fd17d90cd623d8d748643083c3cf41f1815a07c214fc9712511082e4d5920c84130824227415788fa1ed2094c4810f2d042637d9304820f083419040b788ee36fa053c985147d01268368026800f029c0034035806a001a012c025000d00860108006805700ac003400380060122052c003016d01c600180708003000405b406d800201b2037c00100dd024662888f880ff39d46354045804639d433586690cc2195c22f8101008a024403f88c312b2250449389352952154c78988690f0242c448b8ab9190624141f688db026611440278107189d01fe0a8862700fe222c3878f9b194a054419a8691014a23e447b8c510aa6410a052c97f10b621543d08a4d1fce0a7c467407f82a201fc55c8c831116329405283350d220424463889511f223dc6288762821325fc42a8a4d0e6e0c1c43a40a59196)) (q (ReplayFast.packedGroup 6 0x4c72075c0b101d62abc292824526fa267c721831b03e206541ae82db23c20b1c346832305fe143c193888d0e362154526873902621f5c43f83c105a222e2075c1f1133e11d407680eb26960fbc3c541f1933e02c400c8475132203b4162932d03e10fbe05882bf1c860fcc60f868f00250916058801708ea30ec12290b326fa1e2c076882d093e20cc1f783fb002606840648e98906730ec18281f0905b11d41c18305226d09160588475048a0e0c4cf83052446390a122c0b1048a390c3788b24848b11d40768627003209144f085ab132120a60ce93ea8a5b11d4296458d80a223ec48683070b191d5647e8c5f12850c4e34887551ad103de2388f69102e0c4c3fb880f10ce36c407b481d80ae350a3c8cd0326fe21a43d6878118461fb43c8881b80ae12b45ff84c511ea0c1c5b447919a0624ac494891911ee22d47be8511060e2bbc44d8a95009e0a5c3c8459b8b3624ba3c2c7851211206645a8471116d202e649871112ae16843fa480198c224823fed04512991fd64a88c9312a51f9e18380511f2a129c45b42f7860e4d045f78ea9113a0bdc44b43dd8c5a0f722aec55d10d118d6488892f1276228c02884cf1a85112636d85530ce624fa1e2c9590c6a0f149b88bad08911f869f784330db6317c1be47dd98be223a3edc05702651f5e9c588fa8fab4e544aa860912251f4659a92668f8b0db4434478591e6317c44b436d96661e041b6926711411a064368815167a222a241c4c50905188631086810f091f0e35d87168f833d44204868680df098c037825e8f6f42045f143418fee2bc41a047b58b420a8230fc655087630aa0a9c61f0b5e054a2d9cc5b172516c62d885b320951ec607184be81ef072c07b47af8756187c61e897c80bb187c1d5805c8f470b1c39e479f9b8a1e5e09c8c0886cb1d0c1b2427792321444495414f840a053c87f827721f63fe4228823289db13b445c435d802e00641ae83928f0f0c1c1f68ae511f91df683388648ef7088c43346358c6a24d22fcc5af0bf2510c5bf88648ebb1d7446d41778eee219c3e9822302ee024622c809113021aca3bbc67b00621f623bac5db06ce27ba3afceb7121d1d765e988d28eb708346954759904e124c3a047578452127c1c583831cda44ca3a8c47922451cf63148a4a8e7709442ed4137826e1b063608fce826f01047e7813721d50ba610282e923191c861838fa68e3f0dec24c47158762056a386c513174d157e64280e28a0f157c28347039e5a07ca30bc5af0c2d1c062da83fb067a496c92043818bae17641c5812f02720e0400943c9825e04e41e446fd852e01047388f5f0a8612745348e068dbb092460844b58c4e12d236bc5452852277236ace190e9e2e5a366c3fb133d1b2e1b786c706ce2dea35fc5a919a11ace48f85151271136e2d484da8447080421782cd0df6088a053c5af014d1ac6599884a8d5f42cc9a58e431cb627d2354ccc323b51a9e8e182c28d4342cc2938bd0827b125c09e420b9356082c6bc850a80db2e1451380eb00d914163c5856f0a091a7e24d849d03520e3a34cd4130e551a3e4d580cd01921a7c1fd91aa8d1b146c058855f155d1a1e00285b70ba5046e2d48cd118b211d437a811b14da35dc24e874f246a1c12341c9ab2386142c9ff852c8cff31bc724467b8e6a0d3439b46738db6353c6ad855301b22502338c0d90cbe450c38b466d910a03644434667a7de186433085491baa036449d4661927e15244a4462b830e415a311c8a712062364a2d8932869b0d345d9461191062ac443e45ff8a723024170820d032a330c1ae8b23058631ac2db8021093917f630d847300cd17d623b849b093200fc4c489a0877721dc16683ba824f11cc5ce84bf01d6049a2f7c035093517b607280008bd7081c6fb819d13361faa2e9c64f0ca610f41fe45c999d21ad22e1c2bd19f20e4c0ee85fa86cb118402d435d945e0af2084c307144204220f1cd3303c632aa1a8c74505160ba41ae836501be0d4408745c1926a24645e9892c8b5b24b437f88b48ab324ac4688937128622e42d6889e835b39542ac814f050629fc378825f035a3b6a29dc47317c614ec24e416582ca289c5c284510b062f8a20ecd131d61023e3a187090a5e107416f808f0ec916f62888bb88b5b1bfc2c9c47104da07fc7b54509922a255c49f85091265163e26a8ada8b131624444458d899e129a2c4c68f111515d62388cd68abb2f2c1a0450988e217aa23ec2510b9212720ccc20d132a06621e2d4a912b1066623a8bcd1bde48748e181070a1639e400e91ad1781064e3a1867082b711f425d84bf0ac651ea07cc2cd13b100ee3078d20805b31c4018887708f600bc388850f0c3a068c9ab830d005a00ec5da8193015e169c12e875f1ab203e4345898310d221bc3d08761078a145c59640f9832602bc2d38f350c3a1d7c00e91c1160e03e45ed929502b6142436c867319d5064e30e847b0b5e0d8c350875f2382278c00e403b8e22143c638802d006221dc017847b03464d5c186800b262e00ec638803110ee1c4498a865b1d82064c0c38198807731c4018887726ae0c34017861d08f6143c0a885af06c630b48e085070a0a4c2c1fc83f323ee00748678c73023605246c1915902fa1a2c32f8293190d00b6017861d00160a3c70c8b970e9e334c01d91c1005a3e3429ec5af04f3) (ReplayFast.packedGroup 6 0xb7c0a8802902e50bce4a686ff11790b7e64981510a5e1d0c04782df19fe1d940db8c1314de39041794173804e340c22d84931926048499388690f0203ec2d68bd501f6089401390db02e5116e0138d031926162407d812101c24c9c4348b33230a222c22d854d8cb2274222dc0e11a06157499340fb9926048407083e502a21a3435f867d1a0603ec2f8845b0b124c9c434886b16662e8c2a686570e46156c347888b160221ea2adc4791b81153607d8c930d7e0f9434681510cfa116c398850f0bbe0484681932710da20544348b330b120384347888b10f62cf443f445b8cd2189c2a640fb8c4e116c1f281510e0a1c9c2a680fb1906156a347c6e1257e24aa07dcdc10dde03ea2adc7050e8a324c35f83e50d1a054433e8d0302424dfc385826909b2156a2a6c5a92546194c2a6868f1e11156e371812110d21e042ad8b330b12207c394863511a91ca639488cd1192233c22b88908e5321a43d68057213d116e0a8872908b519f629787431de619f43948cfe8e0f3a642b646dd8ada36f235fc02902a117c63c681508bbf18a429c87890f3d176e791849e8b8b0044702450380461afa23bc5a90113008c0444465921e1bfc458440f8dfe22ba146c28d224d0d068ed849a85a3054429292fa8243187454281208373252c37d88b8835f250437d88b6830f1aac32a412182420b420acc95f0df62302090c0e102a23bcc090815914aa089462280290b5a0e4c3838d17001606bc32b818700920d040b9c2eb043a05cc6d886ff111d06ce7018884830f05447798225005216b41c987071a2e002c0d78269043a324c10585c503661cbc0db81b90282061c36e8166837306e40bd41b3843a05442928c09030e06c47c241af84d208740a8872b0e5a14946048187036606bc7c243938b5a089410e8745025e1bfc3aa88a086531e0402b84b285d722dc37f89388453112c5208b00835b226c47b89b5121105666498f9b147a056400f849321fe43ec00583290ad606b20acc1590d4a3e6c090807d21b6002a0acc21b02b108964a186ff1171087646986ff1155061e37281870dfe22dc5c5888e830f22ec450817300a22cc20acc12102b105ce49c8de911a50566382874502a211cc7918ef3188a082c52a85ad08ca1bfc45c812f8baa22ba090c151025e0e240908473064504860a885a7024214e47958c088243054401481510b4e04bc1c483830716272437a8d27024205ca097c5a702a2175c2ed8789196604bc79140eb830e2fc2070c40f05d605440ac822901c203aa0acc40f05d6180c0a881591a6611e46e087230f3d045e2d3811682e749fc24d415982b221dc0a882eb0c063bcc2078d7b0a0613640148c9307ca1a346818dfd10d2219c436886f0f5a1ee440a876102e6320c69c8379099608920acc40f19060bac64983e50c06103c347858902a23bcc014868d1a0615a44d88d7b0a06136400586e10be21c2c434886710d61eb44178ba306f2175410e81590dde1bcc7918477064604bc1dc853f0bb617641c586570e4a11a43ea84450c7230fc0c1835c82b3054461d81590f121c8c4df4159987605443a9815909321e5c2ef41598b4e1bc41c585cd13461cc4604875702b23a541c94757a4be4f6a3a9c1510ea6175a347c1510b5219a42eb8f5107063c8c92a468d82a211d429280270f16142c2118c4b1bb117c66bd81510052324c9bf92af0b4e0c8c33487670bad175645584e18fba22d21bcc89f125623440288bfe844b340c371887719de34e45f78379044a222c0b991f3191e138475145039af6054426c80290c063bcc649889511f6240c47b87d711e6135c30488ff120622bc26c88950dc6320c0b188c700a22c843ff87810f6621a47df8735028237fa207c2eb06b6103c44244659de6436c5ea8adf11a622843a28754881f05443018ef319261bfc46088b90c1622c486d8bd500524134455888f0b5a317c457435b8c062952175c60305d629548f0423580820a3409d82348647082c79142f187322b3a175c15109b20b44542828f092612d408942d1950e223213ecfa9166e3a72122c389082e103c6028dc4829706c40a5420b829235220f8c151071207c424e8251170107c60a886ef1e4604d42ed40e182a208a43c482f101c104c62d4864c81c31e240a8846500860382081c03f019d03ae0a893a50716054423282290931038607085d5093d038686480430ead01ee00d827d146201ea058c20d01c20072025c475002e02c407580050206012c103834b01da14341bb86f48097040c0138103009603ac00282450d1a02c400b8475034a04c42a280ed22420d2c0fe82eb10ce1f4c10591e10a1e1f0c0f84131802e02c408181a500961a3412280eb000a11d4557850d0a1e0ddc5e6843903fa07c48f087c310aa293435d82eb02621f5c43f82d10be222e2175c0af0d7907c68f0917511860fb448288db0e7209ac6a941a588ea47045298b9c820703ac23a82eb07f616d43c590b3032a496c0db8e9881c30c8c1a5404b81d60014058831b0a0607c407081a50206012a0d2c31b0a0602c40708aaf0a464c749be81a503e2006423a850d17ba0b54075800501de0d6c02583ef81161272070c1f101d60014058847501c2082e105849881c30c6c05890b30a460b5498e81a501c20a4c1ad41f1863603ac058847507f61e2c78390b3032a))))) (q (q (q (ReplayFast.packedGroup 6 0x804181842f0f1e0a0c079889083270374446418b87d20cbc446809f04ca1d0c649801f032635f4246818b011e162416f8657110210a41e78163060e11840ff81ba88c322fc51983a688532a9c44642d9891a0b640fb43cf91b2235c46988911192232c30585a3079d109625d84bf0a8a013c5c3873e87d322341f4887887db183c53243e98e861ae21e7c46f0b1d027e04f888c878b05143a78d1683871a2c0e185888767051c41443ad80b6029c02341f398fa06548e18651020e0fe400e410f8a0234c203dc47502ce085c24a8def03e612dc91a846106fe0f3c7338c81021e01ec6ca41f39e8236dc291820503e50e1e6ae896d0a8a0e5ca01873486a300cc615431d8b4e0c743b4896b04361b2c51f434b9c422992033c4c100b50166312847b00b2169c033434387fa1942185c2230fed0c2601785af00620c244048f8d0046183c80785d686132d947c642f58f2625da178c711061206e2175c09d0be50ba6007914f07e62c646ce878a8237008c08d428d91060a262a5887e85030a244d44275921a276c4a242639ade098c33040ab88ea149474780ab1cc61b3429642638d220bd20c8c3ad184902e629b8c090a4a268c05c8190849f0a042e8826283ef09fc34d83170abe442203ec6a500f905367a0814d17c502ce30e8283043602ca0e8c4731e8232cc2a0418186de0a320bec28b1956189ca65800b04ea0a1c12740d18276189c147817d030207440688f0d160607da152cb330f0212a2146c3ad2619095e671899e84531a44304899c841f10a41c581f2835f232444b8909121a14744794119823214220b5c2e902d60d420acc2a5070e132c44b414d90763792090c257115103ae4a586f71285038650b8149029a389c00e904b13e90376649888a813b0274446809d041e47840ac8229040a04840e681af01d603841f281510dc61b8437b88a1121e0bac146894301ba529c0e7899d1a6a24e42a2946c851b4d1c2b886f7121e07348f0815107d238dc23a81cf0dea14ec1e28cc50d5108e63a48aa88453234c37b88da841f03ac0d7800b02b202740908c8311b61bec03c88aa80df083c03741d7858a075c1a541f18626222a0d7c159013a06bc86d88da835f056404e81af092647820d7c6fb03e2320c455415981d60274090815104760a3417891e10c4e056423c8cab0b8e0e245c083f51b821624659849d0de208e428782450026377c72581e30272387c1a18dc5035e27d432b8c6303560c1c43f8f130aa60b0c43391e70fa60eca0acc09d051a0bc40ac91e101d6048407083e50dc61b8421286fb117a223c4588229116a0e6460687fb13960c2c8cd422985e2109437d88b101d6223c04e91e10c4e0a340ac823b024203841f2815108e636dc38583f507063794230826907da013c841858920b62f8c2878465072e2e742a283430372135c11444658df622fc45e86e50bca2732230cdd31bc90fb62d48045060a3ec42ec430b936e16a40228baa85e30bc418581f18c4a07c2185c2f1047603ac090811285e30a3404e830b01d604840a881cd051e124c1f686f71142243c178813f1cfd0bc647e826f039e0c1c17843ed82a20274249828f02420734185828d047603ac4548905122e09bc23080dd07da0bc40e74461813a39fa207c413079e049a185c28d047603ac04e812101c20c2c249840f084b0274446440f839a4d1c74b86f71286243c2078e37039d103e37b890f1d2e250c45094a707d220fc2a28735062621ac389869687d31bdc4a18619196e0c4a1e2c90f129e059c223893886170a2c11d80eb024232ac08943098df61384457428d813a0a34175c33923c10a3604e8121111a2a1c11d877e84af1bdc450421d8dde126a0e6c94d0dee25620d9c207033a10e2075c121013a038426c80ea81f700d42d589b281d705448f0829100821c2c1048f230936127420980eb05ce03ec4fd40eba3c20544020820917aa3c8c24d849d08263dbc21c820710ee081428782910e1618b49a385430366420406e828d0ce60f149bf84330d3e1aec07541b38b8a150484b80fb818e505a04ec09d01f606cc0e2c15102e729bc020820913fa3c8c7af409d9926222c0a884e302e603ec090809d038a073407d815102e6345416882ff0c62324c09080e10dc2095c1858309060e08741068c7b18120664175854907d22534a53873510d22ccc2f481410506097a1f4c0e10dc21bfc45e8daf0e6a21a459985e7084a0fa2168c40f11f9095e43b926f0606103a0e6c2ff02a2345400f887719aa4b3c93783030d223ebc0a081cd139621ac39a80290fad07160a88d15044a23ec00f8dd0813b054427181731a2a048407083e5013a0714348873710d22ccc12b802909261a3a12bc09d07ca095c00f82d084af21c40a884e302e6027409083e51a2a0714348873710d203843708b330d7e340c2f4814110da20543c086e3092611843fc84cd054a242c12b8d4288c32424179c4d703590a962668386838b007c43b815109c623fc4a281c51d620b4449d41c591462514649886d102a00a4249892f22e213340d3409d82a2138c07d812105e61a440a881730c6203ec23284610492358c1758877058e1cdc07086e50dc221a44338b330f7217a42f382a3054a10940e2809d07d1119607d822502a21b8c01485ad07261fe486d846488b7204c580417381f6) (q (ReplayFast.packedGroup 6 0x1fb43c0842b1efa035c02a42798a2e1be438d8ecb174e0b1c43b8d8d041a09fc34d82bf17aa3bda137c1310346220c38885170df20bfc8d4826f168a1b6a137c7110262068c17f91a900b2099418b874f17f9099643387d3029e220c28b86f907ea4baa0d1c22b00b1053e02c871103462e5c36a90ff0c3a0d240a741a380b2320c09888830a2e1be438886db098a385c44187110db6131402c85170df246a417f8aa1009e0f0c6d3415f8a2e1c443a082650a661d1c2f1413180b2220c38884870a2e04c413d815f00b622042a4841b08be1d042998d4d111505fe4b88bba82bf0164516813180b2220c38884870a2e0a0c20d81e70262057c0d1805b110215240bf8911122a22c444b86910aaa3df20bfc883090e016c440854908de145c4458b3f10221fb46a687a482bf016438884871106145c37c815f111605fc33884d9121e1864105cd4d129904c6243885f102a04c40af888b02fe13643a08667167d04c642f881510b61fb40f384870346016c07cc88111160acc2a48f7d167e22c202cc487110604c4440803110ee016c28b86f900b238645da92eb25d2216c4308cd90f421d840b18b9120350166441848700b203e409888810076162401888770416337c717403b80b6169c018803a841713645024131826221a43f6846f00b2220c28b86f90912134443d4131910603e4098846f0a2e2b52098c54908de145c37c87e90fda1f3c42d87170cae139c1f287350d1618cc098888881f3016407c888110ea220c28b826f10d21fb4105888484df220c2a4846f0a2e1be439c8735199a0bfc345887704de1fa43f687cf10b6139c27487170f861c6c1f2809b0cae0b1c5b8426f9106145c23786f90416243c268848884cb145c37c886910ce21b43f687d3102a16f459f875e844f16245ae87c281f3089c24380f9050e016a07cc227090e016c018887704ca09bc02c88830a2e2ed430e80f9119213e446c40f991063b2c42d87a10a2e03e4445841909f2225a137c0591106145c45884f9176a2302132c487006221dc02d805911061c4428b86f9121e0994433886d0fa6088c40a87c3117616bc70c8951167e1514146830904f109964698487006221dc02d88830e223334146826511763b2c30e885b0f42532c07c88a084cb00c443b88d3199a151402d8e1919da0c2429e422780b2220c2438517044e09bc440803104ca33bc3e984a505be00c4677887700b61c4446488f31212080c23d878f04d61b5445842df9106145c02c826f11025244132426f844e145c37c8549217e09bc268835714be1fb4407885b0af61c6c39c833310f109be4648fa911e5089e28b88670fa60994113888084cb1be4243871b00b600c49748e191c91089e442851710d21fb4105c35710f5034e664886881131be4686405984ca01645618bd501110166441848704de00c4440846f04ca016428b86f901a6082c43488670fda1f4c7be8ba7044e2ed447f88c711fa1684683422797aa2082105c0d31106121c13780311102152413280590c5e082c531937e8417152439c8bb5217e4c6c2d08cd908de145c1058895044e231a11fd327176a1af2069c48704de00c4440846f04ca086402c88830a2e1be4388805d078a185c1058bb501a608fa137c26500b2220c388848710ee088c433826f05be1524440805b015e16bc26142df85be2ed466742df878a4b22137c88304ca3b2c42d87ed0446219c28b86f9051a33345fd88cc84cb0164243888317aa099402d8031015e16bc43b84c3051a45541378bb51c3204ba137c51705be11b41378cdb11423a6c43342df926623344968ccd0cbe3082137c5170df209bc46c87bd11a509be6668a1f167109963178a6311022f544418517092606ee2a4888f115622bc6dd8b4280b3220c24385170df253a40dd8bb504ca09bc02c88810a920b7c44888ab09a603d414787a316b5016602c805b0c1a04ba16fd4e90a2e15247d4886710da1f4c40a8ed116860b1c447828f0e7909be5da88af1c321dfa132c883090e022402c888110f2082e10c8517174e14845b040898432220c28b828d011106ee38881e2811326ec5d387cd16c221541e3889a8077008c04492030075064e3a58d868317251448691c7069d03ce13f8a8a814f029c137848702a20c045238192814f121c1e8887b090e0544288846f097101f610d807c813f05446e1408187a222644508e11113e144433b4065911a0fa40c5806510e61d0c55487430e1221d413487430916324c2c48877130621a43d680571609019644680650c4e3bca032c3e90316223404f82650e86064c3b2887705920804181832f04ca1d0c0a880651142247c99f86ed04e21e745268a3523e6029c440808106c9029e2378aa517d2137c85f406590ee324c0328589004e2204040916102a208045cd8a4510d2219c420882f08de139427f892281031874779406590ee01940538aa710ee0b2410c832f04ca03cc0b18891113611b4040836505ee228a040cc930e8602041008219065e0994005861d06c6082c78690a902f6050459d8e850a8a220428f83351729029e032815105920cbc1328899120e2464138948d0376029c86b8e010f5506ee1b289211d1a2202032c2650e863bcc3848065050622640a882c9119627cc30e8c43173501963a1870904d2080403287430e1209a410c82650142) (ReplayFast.packedGroup 6 0x197c0888131875a2202088c62b1dcd034e03e8039090e04c40698291022200ee43f88810a2a00e4148870b00ba005438886f90aa619fc0a7886700763b9c82287871191053e10385150fa620147688e4d058e026c1188c31158205c476f40d3826201f400a8711090e1be49a1814f1102308c28a85c10eba154c3c380d30e71053e015807d03aa21d443c8487006221dc1018cef00b604c403e805d002a1c4437c814f0d1650b443387390a8a187483182e90bf1053e10184870df21ddc81c88690cbe1eb44508d9f125904c602e888a812318dc1ca82c080fb117c01c40678dde12fc25e85611f0d017601583dd007100ee6a790be807300ac01d80390e923d6201cc01500ba002c01d803900561be42438711075a01f444088210e82209c237851509aa123c3f6885b16e62e9c768887708660b1c3a681f680bb00ec01c80150e22121c0158d190e92222c01e83ad045622043a086db0a2a131c74687fc807700ac095803a808f09bc42d403b80560e3401c8487111600ec01881a3110100ee00a802b007200ec4398047007a1c44243887704460a5c4338ebf199e016c2244047890e222c0b1805d00b600c42d78877205233bc11187ab10ce019c12380471305019e469865f163d017600a8711090e00ac2b886f911020244237851500ba216c3e981430fda53440af88c9112213543ae40478d160504831403b807200ac01d806707ce011c00a84870b121182033c03b00720054388848700561be4033803d111616240bb4067805600ec023c74926b500ee01c848700760174023403b807200ac243838d00761454023c047110100ee243888b002a1be422c885b179600ec1d388be807700ac243888b0df2116442a8a4d10b62f2c3e985890ae200540a186bb04e61f64992803115e622040af83ce8073005401585710df200e44408515190604c40a18175007a4e14445803b029e057442a8a4d047e329c2a2931b264a0f9c25d8067072e096c44b414f8076320c00a8131005605d401e938502c615c40a180391102145437c814f10ee4bac8148cef1b961f4c3c788aa807700ac09881751906121c9c2888b0f36005412e8627007a15c40a180391102169c0ab87a900761a2c2fb81810b66412c54741818a2a1be4243815d030222ac033889083032154526885b0f42058c39b830707ce07fca31415d97060a6a0a7c1750b52011492a818102b504c66418039110200ac9c284d900b90476263887a80cf145423786f900ce29dc27e406791e6240c480865b09aa237201cc02b090e016c3078a09007100ee2d3860f224a29c40ae87748073121c018802b270a4ba443b80150076162401c886719061f6201cc6f90e221f4c1118a18802b121c0158015195605d41fa90db17aa124c08e888100b600c4033887700721ddc43488670f5a088c45788b5111e516c45540398b4e1a2c2c4912500720574668411d805600541fa81750926436c4458bd50c4a1be426e851500ba05b408e92eb0e2e2e0c32b829b02620c1208ec6f90056121c00a862502ea0fd486d849309ba14545ea805d02da04744458cab04d2216c3d0814f038e07fc1839462838f00ac00a817517aa0fd486d849300ba05b437c862509ba145408e885b0f42231c1af8890829f2154526885b0f421ce439b85450d221ebc47f88d511460b3c4ec411d87ce047442a8a4d0e721cdc2a287af1b5d04769758717246e0c1432b813080bb137402e88af116a223c45584c90fcd017602e889b112a22441838ec280bb145402e84fd0782216c37488cc80bb23dc3b188c6802b00ac84c802b1572053c573802b090e005403388810e22124c9748ed110aa293442d87a1023a21dc10087af00ba08ac2a281c719b5005638884870926053c43b86f90396005441388bb118222bc45a861b0cbe159c385903903b6216c134868b0b12154c3d685af110217ec1d681411fde22aa00ac493029e072c974887717aa222c11188670f8e00ac2b886f904ca208445088950456197c181816311220c3c88e842d002a0cfa132c88b04020994388843311fa08ac32f81631891099610082710fe221fa0e5cab90055053e01584870e2200c40a790990926072c3a68265050e2adc13c42879a2e209a13cc8810a2a1be4445826f10b61c5c32f892d11a61d8c450426f8a2a11bc37c849084cb00ac0e590990e1e222c30d866c839700ac2439099092600c4440888b03471be428a846f14ee11620a7c02b21321c44243802b092600c444085151572053c4138433174e0b3c42d87a10239057e0ff830704d61e3a08ed0db17aa0474320414f8c5e2ae42498d170756017407f87af0456055c61e8e5b0b0e15842b1899f0dea323400e8f7b147630c2098cd1b12e1035e1f28f5081ab0a3c8444059974e21e2015c02b00b2477c02c87110929015652687cf0e721cd40e584e709d2035421383148057016444184870a2e1be4098828d029e068c02d8881184609bc02a802b10ce09943e98805041a1c6c27482c71d5500ae441805902620a340a781a304de0154243805b1846145c37c93270e6a01142d48daf01ae1c6c7658ba7058e21dc6c6820d084630d413f869b00560dac4d940d7890e016c42d885f0fda20544458b3f0d2224447f987a480ab121c02d8c23110208ec38888270db6057c2628fed0e6a072c13c885b10aa))) (q (q (ReplayFast.packedGroup 6 0x1e04a128aab0a22222c7dc8532847f007c0f38bcd17ee16d48ec92db079508c601c888c81f3320c3888065110621f4440854919261c442c48065045a007c11885110e6a21a443687ed102a222c59f90db047e03e448781e7070d08fe00a888d1926162403284871102471c40e825284630054032894511fe22f42a48c83045f0054032894508de144480488a3111a324c5ea8532845b1d1416c41ab910a18143d340b1804e1c440328d03192606ac9938867105e20143a285690a7e1624106850f0e4e14e429b80b9087216e41b98377045a30c4058844521b611a2116c88101360294274835d08e2060c499893113d224b20d5c027041a0b641168c090a7202e417084390e5a16e40d582c306ba0292116c0270e2201946818c93264e26c468c820d003e1cac4b18657182608c411782ff045908ce287871100ca13743ad82331a060374201887b0e6a21a45998275110e1cd443482a510fd08ce1068cc308e63d045fb84b6807b324c44584dd19261c44032801f047e1cc41718243007a08ca121cc930b121c44032801f10d221ac5998ba300524e546818247048508fe64985890e22019426e801f047e340c119886910d62ccc5d19395049e090e0598242849f1c44032823f1a06324c00f8247988a090e8c28e0f233d08ce26e8d03264e3114119423f88e63d045e68f6f06fe3c52119cd0301664c9a116c0b3050608b47e185da8463345c11684a0845f21ac5d1858910d22ccc5e5939505d602cc8b0934c845b3f6c7dd85b90871087e2db8fc483ef092439187bf032a30220fac2d3040e49920f9c0db06c102e629c80b881cf30d460f80e7017e00020f7c443252e15b20eecf4d0716177409a822f0bb50576791871f02b904e6314813883b70c5c2a88eed01c6261a0e5c21327d9071e0b18355002a1fca0d1c015111905de0bb82c0830314642004177872a06820b0c6530c9e4a5c21e8f8e82bb3c8c24c849b070a4a020abcf2306810446025833d133e470c1628e79275902ae12485250156267c34141098e1611cc6db849d045a1cea055c52501561c9419e4047808e019205ec07d0e2221e416786fb0432005424a80bd0dde1bcc0a7843908e611d47068881021221dc088886910ce1eb43e9870d06f104464dc86bc817b01f43888879059e1bec10c80151cfe1254134814f0222055c2a2828d173a12f46db814d06ce013c209850f178e0e3c5278627017a07aa0abc0150df601f443c82cf029e08640ab886910ce1e843d687810fa62e9c287814d06f23e7c10f88d511922334375907e82af01f40848877002a1bec43c82cf029e086452c88d11192224407a84d716b6143c289849b093222046ef882d0a55053e02d889911961a247e841118e2201f424a8e7f04d221e410c8111051a042443b814f0a1e2e9c42d885510be1eb4526881506f229644488bcf1199053e16782190e22126c24c837b133e0bbc17f873910d21e843d68f9f06f2224469d88cc82231c4403e862f0e0a1d3c24a8879059e1bec10c806b023a1c4424a862f0e0a1d3c035816d133e044417f8033064e04c410a87e30a8a20d432b86bb027304e46e24131803a15b425e90831cb6126c24e82f9186104760b6899f0c5e1c143a7849508aa2fdc08894ab00660c9c00e90bb03de066c08e862f2152399c0bd86d907a60f5c14f849c823b1a9c618870725a612f2088c47305de126c24e86af0826150406089c682131c4414c8223092a219c66740d3841a012c23a8bf72176066466189d303e642ca05ec38308ea18b4a65800b00d605346f2899f060a1a848598e5b0d5e17340fa81a503ba05ea05bc19d186a28ec343408992d20c1203ec879008f221c1c68047292d01d60ea8ca7264e0c1c224864100cf436c09f40478072011c02ec627020216a41c04047990613640ba82cf0df6017445388d92142011a02ec6fb059e05d426c8c830f3601742c4810910e901761219325114a011e4f98ca6807b2f8c6af8e4b13e900ee28d944d08ea20b405b8c3b238500e600a887c805714645bf4015802a00ac243803900ba01d437880471d2e0a44445803d0e1601f403385b70b6a16bc6a0805b225a00ec0b0824e80cf00ac03381d5008e00e4148870b0c06017444580750b3e11fc44040678d7600ac02e858900720054023803d1d2e121c37c88fd207221dc01886b31a9e089a023c02b00ea019c02388810b5e01f40ea404780fa01d403385af0d76011c82b406780720d6c02e807d002a1c443a0882109aa121c02d888100ce145423786f914ee121c02d88811a1e209401c827b0a2a11bc02e80750de2167c37c8ed10f860b1c2db85b5046652fc8f1894d141a529c57440678072022414780668113121c02d80471101019e015805d00fa0054388874110421354243805b110211bc01c851500ea167c64588670c821bc437c8ed10f860b1c2db85b5046602f48f1848f0fd2200c101887715820bfc77380670db501d603a80391d2e00aa03ac039090e022403a88808113011c28a803900ba022403e86f91da2392416391a320a625c2044c07d00ba00540448933125a24240a7865f0c162204723905681130174445803901a609ec102807d090e022417f8261009e04c400a811d1a8e3bba044c07d002a044448784c7029e22040448ee6829f034c03e848707590446069807d090e) (ReplayFast.packedGroup 6 0x7f47478dd90206058c1c98379044204ba083c0df0b9503b602c8cc3056a16d404c8f23016e02ac44082ff007a223408386550ca61a2c76386570d8a006406f80ed0cf6219c3e98805013a143c24c8c9906f60dfc8f084630b2a019a04ec2730dc6027437d84e70aa622d2083c88d00b2330c2da80991e4602dc05582ff007a21d41f88369096232d4659850f020b0f9444080b3116a20642a988071dcd02ce1f286fb00fa0f04505899911fa240c47b865f08e2154c67e405981323c8c05b80ab05fe267c92a80b30c960b0c0828059058e3c8c92a85af0b3e0c1401e88751926023c1248727016246a40b18559072621a409787a116a504164cf8f2324aa02cc32582c300b209244d18727080e3d02074c3c110f102ce0828f2324aa267c04c803d0066016495e8c0901660074074912b24fe262474782ab0ca102ce0ec8c31134a194202cc099007a00cc79192550b5e167c182899f016e02ac17f888d01f202cc02c832702610166440828d0ab237342898059025d02ce4cf8f23007a00d405891ab0b8a03a40598ad881f303e444641059e4649542d7859f060a267c04c80b701560bfc01e868b0c8e3b1c161832701d244ac94b82c7006a324c446838d23c222042ac85131f6d0266082809906920d1438441059a2a223453a80b70156220466185b507ee0ad432a8653030e1a2c4ef86a3086e195c02290bd050a4fbc3a691d6813300f443a80ab1a2a0c6c53a8f23016e0bfc4cf830524aa0b0c2cf85af032a192c32381072356013c08e8013013201cc29d87b7205e209c1be866703fe09b45c44099852a39043858105196a02641ec838e823b3c8c7398073185202c2083c88105fe49fc8f180350026041c21a843f023a420408fc29f0ad1047614f91890ad1041e44690bd13ea03ac413837d0b261b6a075d02f08a652c205bc207198602dc16992650fd6009497b40b78156220400f888d040e330c17f803d016e1bbc2358f2308e606cc3f582c71e9a0b742f5868b13be0784763801901be1cdc434886716661f4c40280d30f823d440ee83e5080e10142ca828d09ce144c65b80eb0e32197c4a48e19077a09d48e983da81a7223432b866b082e104438c871d0dee165465b40b7840e330c01e8bf723464bdc8d580e9016e3b1c06982ab1dfd034e6488651214a3d3205bc64b19223d342048407093d02ae01e847500962fdc05b832b015607646488f4d07e63c1a05bc47514ea1a741fc852321661434863819513be0b0c3789446815711d45fb80ab111a012c17f803d00660cac76380b7155e142c1fd830524aa02c42d780d301f301f41c6882681a711d45fb80ab009600f42b7811d029902de23a8bf701562234287851b21664eec1829255024a42f42d782c7153e1c6c0c7885509e6293439c828d13ea12ec349811d1ed900f610680f9007a11d402580b71986066427b8def0846149428d85232166034c8e1888d278606543a7866327de390c08382c31a320bfc00e82c71e9a0df41ce88271a761b6a05cca111b2d02de01e82830e16189c31681668167033417e40479e0602da01ec047111a007c6418055007902c679185ee80ab3114059403d9906011c44680f9041a00f421c8f23005201542dc80b12231015607c82830e12011c4468065007a320c86d820d08723c8c4408cc3046602e424d803500a902e629b87231ede17fa02ac0f9041a330c141870b0c0600a486d84390b3e3c8c116801f1926126c24c927f23c63a3c11e87ef058e0bfc1558141235213ec434886d0d162ccc40a82750bd21dcc47f892f1a76228a01ec0f9041a051c01e89cf08e60a0c26c806e807b00f410d8cac807b051c07c820d008e223405c8c9300ca220401490db0506340c2b4825f00de01545178f9b111621a443386031666201401e8def033a08cc2358b51031500f64468c9301f2162401e854d230904062db81ca80ab26e49934047848e09fc023822b0326151c02a827f0d36151c18b80f9041a040421c85ab25a6075a080c11f18aa0b148a582d70001015607c820d020216a421c819d02c1011e123823b0aae091c0ed90bd04fe151c0a0869b0456011c388888101f2199c9f7851300aa1c2c301822722c2222c4ba8afe844f11cc1068cc317ee476202ac27f0d360c5c197871101f2083411d82990db6089c2388cc300aa215438d82c7186a4b4c88442478e22011c24a42398fa620142898c4d0dc60274273412d8996135c44d40d990d221b43c088151dca2d02033cc4d0e3222e416788fa808f08ac64180f9156e01f402387111102083445d823912a2253486d8759026e04fc45084570db5011e023838d1115011e03382470dee16ec07c8ab70e221adc06c865f21b608ac48880471ab6182c41384f1210204b48b08b151c5104b61068cc302ae04b41d940678b7603e42398bcd00ce2adc11c8a0b0e92426468c8db708ba3dba123cab7154a1d241158266848724cc495892d123209dc4848eb906ad08fe20f8ee6831731ac4d282c2823316d43218007058503e6118871100ca08ac43e803101f2324c1418881041a1e6c38590db0c0608fc68191c70486013c08c818b129104663888065192622042888533048e0bfc12f8141049e202c08c8932849f14446a686911a862422123c5112352129c5114243a38e22041418b1304c2050417f91a910d2)) (q (ReplayFast.packedGroup 6 0x1bc44cf8045016200dc0098cb306f60e0c1b38127007e2f8c6048cd9049900de20b8036808b02cc01a899f0de2016467a81951e460114058c64d12e60fc46344045816600d415d82af133e1bc402c8cf501da066c791803d008a0074058836701fa023c0fb89890ad2127c2fa80c3075203ba07ec035133e02c41b3805919ea3c8c24c8035133e02c41b380b30de2016467a80ed032a3c8c840811e816302cc0cd8045003a191432b80b1006a0aec157899f0de2016467a80ed032a3c8c01e8d2319c60dec1bf801302020454446824d01fa143c840828d026221d207ec12501fa040a092c3a9071a126c061856901dd045601a899f016619140ca8ce306fe004c0cd8045003a0aec15786f100b233d40768f23007a023c0fb85690bea0ea407780c3093504060598035055e267c1038059007a4784047824903ee17d41c940458166191401a899f040e016467a80ed032a3c8c0808125008a348c67190bd06f60dfc08a404586ce0ebc24f804518124782092c1010cae02c401a899f0166065402c8cf51e4600f443a812506ce127c2878c09210222341468131a08221e2092c1010166191401a899f0de2016467a80ed032a3c8c6918ce306f60dfc08a8711049a43ac2b484450da61b3c3824115911a01946498569240904060598645006a0abc4cf805919ea03b479181011926023c0fb866f0ad20454671844506f611a2080c0b30c8a195c0588035133e081c02c8cf501da3c8c01e8875111a04045de8257075e011422491e10247048c41341018de23394065811506320e343698100822b0d9c24c40b1816600d4157899f040e1bc402c8cf501da065479180b11a2a047c1bf8bbd12e60454009874b0936031c38286d12671047e24c8cb5082e102432641159a2a0dfc5de897300261d2c78286d10e0902c668a908114ca1d34720849909363eec5de89730da23c1201ac05919ea02cc076819b032a3c8c01e8cc30872108c2d7864b024a0afc01a80b102ae126424d815d1ede10348f1814d0772045451d811f026215a43a69138822b016467a84390b5e00f401a8cc3016202cc0ca815d029a0ee4791849b23c649fc21184991ede1034092864b01da066c0478d150ad20454098c44514b900d602c8125057e33d479180b3032a03340098413006a1272075c471291e12b201ac0b3033603ac00e805919ea03b40ca8c09111a049415f80cd0026104c840850f058e10e42d78f230846330c01e887525ee478c01a8573023e03bc2b48db7205e051a08fc35306b21c22075c05919ea02cc07681951812223409282bf019a004c840850f058e10e432585af1e46108c661803d10ea006409892f723c600d42b9811f13ea03ac0a3c82706fa07fc5bc411f887e047a098cf23023a46aa092c0b300b233d47918cc3032a001c01080131852016467a843919860416010821c820315a422240ed8336065402590e12166007421d8e79238a0aec4ca40b380b233d405980bb0de22a444cf40bb9986470c16240b380b233d405d80b301cb330c01082c4816702cc02c8cf51e461bc44cf865501c70da424c40b38176220402c803d10ea143c78b849701ca004c07681b7131231f473a82bd058222342a086f1040e038c6ef86550efa39042bb80b30bca0412076ccf50f7e193c7a689a3218e1bc42da80210ae502ee07680bb01cb105c2048650817701640768f1719ea3c8c05d8d15218e0af43df899f18fa0392076c05919ea3c8c24d40bb80b233d4791801301764954847818d01cb2ef424e40bb80b2004c90986f10b5e16a463d821d015703e42a04059807a016415b82b901ca330c05591c3004210e400380bb1d8e087407689890a6e00cc1a140ed807a02ec01980bb007a016415c82b7198602ac79191c30042001c0728ec70202223421c85af08460ab443a80ed0ca2195c8528013036a08dc07c91e1104e199c091410198fa194401980ed87fa2bf4204849e8177016415b80ab087216bc2cf8cc3238622047918423000e4b4c01082ad05fe00f443a8d1514ea499405d8bb523c2209c05b86da81772f8c29d8e731afe150205bc1ff1ed102ae02c82b719860ae45fb85b708ea17b400785d30156345453a80b70d8a1aac0228c80816f2fdc23980ab08ea01642f682b714ea030405d888108d616dc66182b9013627ac30f83e50862165468184ef100a219c4dc40ab80b20ae45fb8475056e330c2db80e5007a01fe763835080b302ac05b805917ee16dc0ce87eb00fe1a1c7a8821f234e31ac203840514ea28ec64986b517ee11cc00289e7029218741da870b180a040203fc0ab00b21fac04c819d0b6e2fdc05b88810cae269444680ed14ea0b5c1a490c7068e01fc4cd8c7d0822478434589df0d561664083c28527dd03b602c87eb134a195c1638bf708e602dc055888105fe03b4446828d137220d44338239037103b602c87eb134a02dc78180bb147602ac04c819d0b6e001401e803307fa30ac19b8ec70d8a165494b8c810ea2118a04cc19d153e1f0202cc0b7015600f4791809900b2330c2da82b501da0c9c763865506d20dbc1fb8f41196612745ce84bf074215b42c192fc81db016466182b5055216d404c8f23016e02ac44082ff01da023c1248d030e72219c4028107024a143c391865307ca139c238887e824b023c01e873910d21eb43d082491986) (ReplayFast.packedGroup 6 0x1aac25d803e800f1d144d2803d000e18fc67c4007801e26944c480350dea25c43a28669003e324c0008031007a00940198045000e0afa01ac6f10231009639189890cd226940078001006a066c00e80a300b2267c92a82bf004a0f7a02cc745003e324c018803d008a25c437a81fd008e0ec40464047910221d40a880470a92098c344861911f6251423783070b4238b2023d37f10d221f44458bcb11020544237884128ae06ac44340459102340c01f8875011a0e5c1d291c7048608fc63a83070ff623d43b68af4807f1e4443a4035800200c4440803d10ea1d144d2801f192630ac383865507ca0dd41b780350582026c25d8c231a0613bc402886714b221e201ac031007a21d401a8179011a1e4201ac8751506180425d8790801f0004018803d000a16dc0ce800f134a262461a87eb0182028c14e807e801f00040188bf7090a06742db8213003e324c440803d10ea1a1c7a8821f18d6317457e8405001e152445c88fb028607fc183826b04221724602841a801f00040188881033a3d441f28bf718d6087c242846b0b6e007c64989b910ce2014277809b183e469c4ef856b0d6a311457580a0800300f402c80350d160184007846b08ea22047918c35183e02fc04d803f000234544c48e0d1ea219ec1f28deb10cd000601f8059001e3c8c60f8475186a02fc04d82c7110211ac0308035111a0a340008047008a3d42023c6571cea42f462089b8808b0a3434583e5021a13ba000c03f00c20a340078475110201647918c1f186a02fc00080db01360b1c073846b006a1a2c7a6873510ce1f4c40280d301ae13ba01fc059001e3c8c60f8475186a02fc00080db0132039c04785950b2e1d3401f8f4d082210147a8403f983e30d405f8046801f018401a868b00b22fdc007803f133e0c1492a80070042470c05685af0c8e42ec15e804500e2023c84082d5242603e2038c50f058e340c03880870a6e22348f0833a810f268c2a04071807a21d400f81f50fc21d3c537404597ee003c01f810524a900fe0078059198616d415d803f0ca60da40228f171bb901160078cc3057616d401f865306d20f945fb80b30136011424c888100c200d4345850f1a0604342754045801e330c15d85b5007e194c1b48207093a021c7dd403f801e330c15882bb040e018401a868b00b200f432b803f1e2e105c4c48e75002647840d8807101520114718874d03e60292054c88d0a1e01147189043069a09ca038c059001e330c15d803f1e2e39d4103898923c2195c03080350d163eec24b8045289a01c2022c88d0a1e0a34821403f8932195c0078cc30562081c5fb8061006a01641bf8383008a262463e80130362126c7dd80ab007e1064720933901b602a4052403f840e47844468bf700c200d4345803d10ea1d3c43f803f00964874960801d0a8a1ab409140ab9986081c7488fba8153366490e4045801e0aec02c8044801f00d402c80bb001e18fc16081b7153e12641bf80130192126a007c059006a02ec661800f015212741bf80ab002502a65fb8059006a02ec0598881001e330c10380611f76021c058828d0152030c0ca864900260dfc12b83970d1611c439a832910d1030e2da82c10ca627e407140b381da264a058c2490bea1c9c6048195058102a6030887e810f330c03080350d161c04038c87f007f22042a98a7d011e081c01e8875007e021c1358070810f00fc0478065040e00f443a8f9f00e331141c684d9104d00fe7208065040e22bc622807c801f016401a80bb1986081c0fe85b517ee0184345803d10ea003c03880c9019600fc06182c102221cc41d4819b0c9232cc1bd838306ce021c044801d01de15141c6930d08c616743a6873502c621a43d6808b02822792045ce9d0496161447b4089888610dc2ca4087851a1a2c43a856901de42ec00e86ab0e6a18d436d87c50e8101c602c8035017601c41b486491e2e127a038cbf700b200d405d85b50ca603b4951800d00c21a2c659849b01120dec2878c092102031c14680710ad203bc85d801d0d561cd436d93ef0d021d02038ccc3040e22042da8061006a00f40278cc100e20064146868b010e1c2438586c90c3a4c32043c2950e6a21ec43f88691a861eb42658bfe80c300d402c803d08e62fdc0438061000e02ea030c47319660034007837b07060d9c09384bf097602a401f90eb00c2110c2b64087810e11cc5fb803500b2022c0098e73016202cc05dc99f16924952059c47317ee021c04580131ce602c401a8cc30b6a0dfc1f882071e82095c0c892a31e0e3eec84083b1003a01844fa8cd903dd02c60108cc30b6a0fc4999408b810e11cc5fb8059032a022c24c8be301ca02ae378899f06d2496a045c05908e6021c04582e1032a004401e80ab1c861bc44cf925b132606a41b78541097e12ec0ad83ef0b061c22055c05908e6021c04582d505c20b6c0ca801117ee0ac4661842301761604055408b832a0af416086f1133e496c4c9836f0f61021e2398bf7006a016401e88750c7600dc31f863d1cce10e48d1925505820114009898918fa39d40d8888d010e143c0458257093a0e8c1d88ddf027e171441384f513ea03a41f79182811711cc1bd8367027e12ec27a85c4810f11cc24c8be306f60d9c6ef813f097e022c043949f0e1101160068f17021500d602c803d19ea3c8c0598195006a)))) (q (q (ReplayFast.packedGroup 6 0x11c003800d000601140008029111a1aec2399161007a21d45da8cd90672058c8f088bf20a2179400d82730b22220428783e51bf6142a023c003005222340038047176a336405e4047800600a444686fb000e003402280010d7616240b3810711010116014888d071a04fc1df8ab900fa1d62001c87d006222040a88007000200348b0803d10ea11bc00a888d00ca324c00f85890006253c45f894712b607fc28880b5102e211c452883914f22f543ea83571d5d000e00a888d00ca021414e801f0062220400680070006251447f88bd0a9208ba001c00d007a21d400a888d00ca021414e80011926162400f8031110211bc0a8800722c20114317800303fe34bc40b854910ce1c8447d4003802a22340328085053a007c45c8003115d01160a8916113fe0c1c2308783194d003600680830461003626c800c807f127401b80fa801b00342398383093a32cc2d591a31f7500362398c3b001900862398db48037001c01e8473000221d42c59051002e22e2006c02108e6001c000803d007e478c8258e0b093a126c022800d0a4e033429886dd0036068416083f506550116239803f23c639cc00991b9007e478c02284730936143c0038001007a21d4014862707ea2234730807d141222fc82885e520b60bac1394045807e1a4c23991e31c16002c24d849d0042267c0038001007a4e1c35781a5087252ac0e985cd02f500fe010899f08e6001c00089f5097e46ac21f927f076e34cc65583890c4a00a4889803f042a078c33a8138807f37041228540804311cc003803f00424b4c70584aa807f11cc61d40359102353c49685751141005e2a482391a59001e54281450c3a001c6228001007a00d400b8705007e17f40368751170a289c0b686f10b6202bc22892d3023a0e445f18c310b0601a201fc00708e618746228001007a002c01f8a0b027e1c542d380e1070200dc0a58684807f001c30e870508e600f43a785350b4e2e3404987671969007623987ca803315e42bd844b1639005e30e8705006a001c622803d02c618740008875007e282c2c480450cf621a43d680170b4e1d441c0800b064630cc3cc814b0282022c0ff88b5111e179476a4017807a00fc000800714161624022867b10ce20bc3e98881006a22346228875217a1aec3e187190a1e0b1c00b859f0de208746ef857310fe0b0c17f8183016e18e445f4017807a00fc000800714161624022867b10ce1f4c01a888d0d7642f438c82c70c3a005c3798f230b8605240cb8414802f00f401f8001000e282c2c480450cf6219c3e98035111a1aec85e8719058e1f0c28788690f021eb44408c4502c6187443a849b0932377c43f84710aa6005c82e801d06ce32f40448664802f006400b81df082a0e5c0a084b3011601441f1401d8c3a007400d8090803b282c30e8001007a105400e832b02920c440bb8011071d01160038001007602ba01fc035000e000401f8475009602bc3a787670b4e3cd42278129133d00fe622803d10ea00d444682f10002220401f86bb00ce216c3c08045117222d46d8888e808b0004622803d10ea00d444682f111021aec033885b0f42058c3b7403f9102001c622803d10ea00d444682f1051a187400085a70ea200fc5c68181008a0504023892b0b1a227a023c1630f0a04bc0ff827d120223dc265827d11ee144c04587ab089a03da022c7510b4e2c1c69386c716f900fe3a78035800e311401e81630c3a000443a8c93004e023c0148589164e19ec43487ad06f204bc0ff808b028200942d387510c260fac19191d10481009601e887502c600046498589004e19ec43487ad06f204bc3d083930edd003e4988933125a24240d686590c16116a003c03d000221f400a888d1926162400f806500620c7c00380830eee340c01a8024800f21f400a888d063e00f443a80011926162400f8065006222042378007115e240447d803313fe23f40ff8bd50b4602d444a40078c3a21f400a888d063e00f443a80011926162400f8065060e1cdc4348bcb0f5a000c500846717fe2f540a0804f140e0de2001c031002a2234649801f0002162401e8875060e1cdc4368815110214442a48b430fb6532c44740018006019400a800110f9000e00082310002000c6b680450002001c01e803f001e25c40018c5d003e324c16382e3008e49542d78059009a4dfa02cc9710d260162026c867100a21a40188881007a0544026809b1c9a22cc0a788f480b32f5489d404d8f5a1fb44cf803d12e200c402691ab009e2ffc02c83d5127a22ba02cc03d10ea0c1c09981f916d1011e4d185b507e22dd437a404580021b7a01fc0010062184201ac88104ee21d4611803314b221a43c087ad103500ce47a851111f500960188881007a21d44368815111600943ed88b3117206ec59f8bd51161009647a88fb13762cfc5ea88f2800f0094003803d10ea1f6c0018c5d10f1009600f8872800f00040188d028007000c34c80010109000e00789a5131200d43348001000e267c02c8007133e07f40008031007a1d1433489a5003e324c31e863f004a1c1c00180470de60ec44be8dd719c5000e01e80010062324c00f8745000e267c012863f0c7a1a2c4408723134a26243348d03007e1ddc3568869003a1e0405182c101be033c0018033072e0e948e38c75048500ce6718bd51bad009637984430882) (q (ReplayFast.packedGroup 6 0x31406e886d102a011c44b92df1212243c2668fb900320504287806f02ad01362a28d011c1a49b497b8732808f1a44062886910da0a9440a80468097000443b800b150a0034001887500f233bc3c291a910d221b43d688150c46166c348804506da011e179889a808b0a24006403b80060a3c73f403988be000443b8a85001a12045ea88810a9200e443a8ccf10da205401d8c93038a222c0b9803d141e0a8201ec8010a222cfc29985a1121d00ee14880031cfd00e60068a85090222042a48bd50006000443b8eb318060544611803b192622346c78015007100ee0018151001a1524000888b018a090c4348781256a1444241853280731f7c47a4025911a0054001800110ee4aa41aa401f8afe15ec28891768037015c087400d8006220a003c003005239fa001c065002a21f41c6800110ee0194003800d25d2000c641862709b221d4677902902c621fc86883ff0f1e1f4c11188af19ee079400d800b003e169c38a838101c2052c0bd90810791007e003800d00ca000443b8003190640a4677887521a213640b1887f0f1e088c97487d3003622c446086270e2236bc45e810900ba10943048de514320e5c027846480371c443a884551b5e286482d82eb117d000e003800d0002000c02a8ebf0c3a21d4677902904d21c14868887f027e0eac0b2868b084900360328711150a124c22f813f0db5001e000800d0926117c003800110ee0194388800d08be2a1421982cb0606124c3a084a31102112477388670fa6006c267888b06fa159c09b8041129a1bcc10282290936143c785401b86063b9c43387d310d21e043888741047e3e748b3856712990036032800110ee003400180551d7e311443a8cef205209a400d8c4508ea38c428d81d51bbe208c2838152801b019400088771906136443a8cef2052058c006801b91023b9c43488670f5a088c4de888e801b0004718851b289a0f24281920a800f11d4718851b260e5132001c0650e2201f44134001801a21e400f8001010a21f414e81a28003007c01e8875003607fc10c800d000e000c0008025111a324c0138881006223dc3eb890111fe23ec48184710b4a00e414b8895099a014472e80eb11e600ec16840398002009c440800d000600c447b8471000e23fc480801f0fae00f443a801b03fe08643cd82d11a5d00c61498a72804b007c0068003000e0004388887905260fd45da870b08364fbc36d860303f5007e00d800700ca04ac03e401b80360194006801f115e1c4400383dd08be10ca00fc01b1d2e413200dc01b176a003443c401b801a21e40008589000600f443a801b004e007c44088b511723c4c90f8869111e1e046d8401b8002006c654813b008d006e00180070002209c0f1919e801b0cbc003803d000621d400680310036005444680651926007c3c8401b90fa003600d8003004a00e4649888d000200342dd86bb0dee01140038afb007a21d430383070171006e0128cd90006324c4468039051a000400685bb0d761bdc197803d10ea0c1c00d883509260b3c2ea88b880730e34012c045001a16ec1978007000600042c4802500ca023c03e80750db61f443ac4025800621fc00680450b7600040b3888b0c0a00e44408589000e2bec01e800308e2009444686f7051a012c10384931b2e280c52d827502b21b0437e404b8dee181419794c900cd009600685bb0002059c4408471008a222c30280390b12001c57d803d10ea0a6400f8025128e22e411281ff1082205c3b5900b10621eac0df839b04aa014c17a8184804b00342dd8001111600e42c48045000e2bec19783cd009600945ea887a804b007c001802515be225a025c001000e2bec2c483cd003e16ec0018077004a2b8201cc00d0b7600048b286571afa00e2022c007009625140019171001a00044aa804512ae19642c4892f007a21d49938c5f10d6228c5d18bd5299624443018b0080970034000800712aa01144ab865915f616ec197803d10ea0194047807d0dee09644138a4d06b6365a022c38d0002001c4aa800d1926223432e85bb039a000c497803d10ea45c44a283071f5620d462f8881059e228c2a188bc801b0cbc003803d0006000443a800d111a01946498027003e1e440018007001a019401e8875060e223464991a910d21eb4022805715dd011600f80011926000c003919f117600ee2ef855a8073007c0008c930006001c32b80391762467c2ad86250f3d00e60008027000600f443a8d030fb5003601e8875060e0cbc02288690f42003401c8fe900021aec01e832f0006416c0ba804c8073124c01e800d0072000435d8235000e044a00dc7851219003600a887d00020cbc01e8875060e011443387d312fe006c4348b330006001c00688bb09264612006c32f007a21d4183804510ce00043e9897f009620144348b33000e000c006803b02ea220422f8c9b013a143c2ad400d865e00f443a8307008a219c3e9897f0e220164006832c80b300f41978003009b22e426c812e801b081c00680d4809700540018007000200f42c48b6b22f641440ba800d040e08d41468da50472220423a804b0dea30ec03985ab0a510116003803d0006000465387370d7a45ec0ba828c8037219c3e9897f06b621ca006c04304a21882001c00d000e00040018029008a006c023c167110200042c4888d0d76001c00b93ee8037) (ReplayFast.packedGroup 6 0x443b8549004a09fc51591df0e1622342898005117a255c111844b101e35a42be88a301e2018c5a68d5f012e10fc0b48a311aa215b2002c01b0006009451591df000a0fd4440801b111a144c2a4800703e20df2002c003145622348ef84730ae2220400383bf00c62d346af82a7111600847b681ef03a21a440028373002e00fc800402580362204001800110ee21d4013921f111a05bc826401b801e006c012891d0053000c01480271456477c1fa93ee8053000c90f84191a121d2c31393ee804f001c1df80031b6e053424b83f50039009609580028037220400c8003000221dc3a2874d0e96223445c894512562524111886718ad006635c8002801f001c00a8065111a003c4a280011172000c3a2848702a2220423783bf10ee34241e88565152e250a007c8810a22000c00a888d0e8a152400c8a97001d00662a480070a2200544468c9306ae297c4078778801f0054003820b0fe900361fa80028017000c1fa86da801300c40014007958e000e43c800710ea00e4000887705920c04004800f205200bc006800300161eec3e48869054637cc8d484a51736060c44d861d0d1616240e182970b5e213c0158654801700e4005800710ea09ac37f80011a3e21da005c88500160024022400b800e003c000800b0012000c26c8d388017001c43a800d007209ac000801b10ed0026004800b004e178402d80070c4e020ca6580248013000400580270bc2016c440800702a200240079029005e003400c85491116333c434886d29962f2c40a8603007a21045218e24804f221c0078873000200340078007205200240058c4502c6281404f400b801621e200fc0291119002e01c800710ea09ac0008877060211cc007902900520e7c4464009801200bc001862f042d0026003800119de000c0078bd50016016c00481c701064cea005c007001e00bc001800110ea05445ea81630c5e33bc8148211075630f42cf85af01fe12ec3c78817009e151400580270789002e1ea81331bc1002601780010006003c6888151000e21dc6779029001a016c440854903d221bc3b083e1165a1a442d0846f206d001e86d8009001e079c003800d090e002c02d88810a220054446802f0106007c4458d5d0a8a14cc3488d4d070e243a00fc0090506002c017801e800f012c1418009001e00ec1df81e70bc200bc006800110ee001c49288b311ea016c3488881083a22646418387123d00ee86d887a801300bc00180090456016c611803b1116011c48c84210b7e2484980800c808f21fc004822b00b62204006802f000221dc0a8854b0a222d14971403b8012000c8aa800110ee08ac02d8881007200bc0068d0300764b8c288805701b100ee47a94f1123100e60078872801300bc007800d0006436c005804b001222bc45a88c109da22c42658609089636bc15286c2801300bc445800110ee012c005802f001e003400180391d2213643a780091a024b8c4348bcb035500e6025800b21b600bc007800d0006000401c803b1102009c29284750236013436b8046809b000443b800d112e23cc48492df29dd00ee0008877005e00342a48047112e1074479400ba1b63114005803a8097436c0c4800b110e00ee141802f001e187408b8054806700cc026889a8067132c019402f8006324c4468015000221dc007800d005e22cc47a822306061f1c4338dcf1be637f425288810a8a0a3423d815f1b8d00be0178615001e00ec02a831d1eb100ee0178c450002324c446800f001a21d48148163007601ac1ff86fb203500be0008c93111a003c006802f19b200e443a902902c600ec1ff80bd203500ee007800d0006000443b828d025e1dec60b403980061252017cc93111a00540068003000221dc0a8805b1b1e23d46f38880801f00e45428493051e003c19c801f800e0062007c339003e2a14000804525ba21b440a886916661e0401d8493001a000c2c4881f005e2204028800f1222225c4878909202e1334025400f825a003c7ce81a680a30a3c249800b0c4e1e54068402f851e00bc25a8166809b135c484404ba2c2152c2388bb7073221ea01dc49300762234649804a80772a14249800b00f2007c001800110ee1c4414686bb007623dc0e790308077000443b800d150a21d401d801f0926002c03c86bb000606bc1468399009a240447e860719de19e2026c71106020b2c28e812105d900ee47f88a30a3a24ba019c4cd112d007e24980330072002c542801f00f100ce542803b00b62204019846f001a144401c8a05003e000443b88750406013447f867711f901360018a85007200ec02d800110ee220400f887504060144026803280a3220404088a2809b21d40008877001a000c0534033807621f2012c88d004a00540de401f800221dc542803b00b622040a88039001a000c0268a05003e324c4468d8f002a23d444c82cb01ea15245ad401f809a2a1401d80390033016c440800d0006000443b80190a92281428880331132249418180f5003e1a5439c4019801a016c440854900062814000887702a20144062886910da1fb440a80190b79014647a892522ee1dc2026c27b083500ee249803b0052000401d8c9300722a140068003051e012c10284b519860134062886d102a014447f8911125e132c0d34051801a2a1401d80391926012c0008003051e12d41028cc3009a))) (q (q (ReplayFast.packedGroup 5 0xefc0be93ef004201ec440851303e1008603b85e10036003c00383bf000221dc43a814d0a1e0c4c4a893470f69002e00d800a802f000c002828b14e6151400d8003000a3a5c14580010e16070422f8666802b000c0028e970516001c00088770946133c1cc801505fe0c3443a82051f5e09840a0804f095e1e04434828d0036000c0028e97000e2e644a480170c0e102a00fc003000a3a5c0b582fa802f178400d8003000a003c2f1820f264d005600384cf0946006c00180051d2e00544a4828d173100563fc8006801f000c002887d002a017c4464005801e000c3a68a9b0009003e001800f063e0012007c017001e001400383bf000221dc44680151166249455e891d0446203c433801f238e0a344b3861d163633347048335124621d428785af02a9007e0008877111a003c00a88b30402001c1df8005188a08ac016889910ea09b41dd401b976a000a00bc0050392000a007c01b001e0014001800110ee311430e8055176a0c7c5328875205222348f0830d002e0a346e687390b3e16bc7118867102e02bc16688188037007c0078711000e0efc0018005039204fc00181c90c3a07aa007c0050006183c1f6800f0e96085c00280030c1e169c1f68419001e1d14446801701e621d200bc28d000a001c0008877199a21a443387ad0f02088c45a88b9111e132c1988cf0801f2894002c003176a001402d80010036008c0108029002e0704007847709e6311a007c01b00460084002800100b600a400b81c12382003c0018049111a001c1df8877104e088c43392c900f6018c7504023800a016c00383bf00060d2c72088228043001400d8007051a008401188b5117a38dc460402380060124446805b000e000443b822310ce4b2401186db111638dc443402388ea0004281802318b2136a010c00500060124446800110ee35bc45c877b0e69006e002805b003600940148020804b016c001834b02cd0086002801b00060124446800110ee22e4146822322b9006e00180050092223400383bf000221dc2b8800f00364c9c3bd919e8037001402d8007077e000c00b81670f36173c14a8db6802f00142b8821700b5003e002857100b600042a2828d0382085a002c00f10fa001400d8881000e000443b801710ea0c34010888d02de22d445e88190ff100860008877002e21d400288810036152400383bf0006324c68a921f11161624019844b0e6a18d44348e8d0c121e044988c0f1af6196401a40179102006c2a48005000e000c00088771456477c4468513002e002c3f28f0f0616230200bc8810036144c003800110ee22f449789570446203c7514005803615c444080070006) (ReplayFast.packedGroup 4 0x228c01b8d69101e20343e98a4d1d6e4a744a6847d0bba04d40bf4017802a000c002800f00be11cc74b8007077e0b942e28f5f28a60532009c0150012000c002800f00be223400d89571d2e2514003828b0e16180c223895508e60efc0008013027a125c709853b0412528c83b401380060014007805f111a3a5c0048015128a144c00d895708e6002c0038f5f17c6228c0218d690026203c1c587d31d6e253200aca850009002e0078003000a0a2c0008545002a002c239870b173a152444083210381005600280031d2e220a005c003000a3a5c14640098bc2000c002800f1d2e0a2c00480150a9e017c385800b21a2005c02080951ce605c41738280802f006c0028003064a0df200ac0090036222c0018005001e3a5c00380151102150c71b889e802b178400480170036222c0018005001e3a5c003847100321d145cc84cb113e08d49f74009802a1b9c23580770bc2006c00180051d2e001c192801700460024010888d27de009444085130626006c445402580060014145800f0e16180c00d8e97064a178400383bf0002059c03d801d029a4b2497b840f21661ac443440238bc20014001832500363a5c0038471110201249f78e371115008600d80090db5005600180050516003c2f0801500ee0024005870900363a5c4468017000e)) (q (ReplayFast.packedGroup 3 0x21d432c8c0e80170024006894d001624bc00d89570006001474b8945000e144c69f8eb68023000c00283250012006c0018049111a003c00383bf001624bc4ab80051d2e2514000894d03da197c0fd883d0d16331400890b30026384c27d819f0a0900460078003000a00449dd87028027003c00293650002265c1b8400b8012006c0018005001e3a5c1458007077e000443b84730e16017c301888d002a25144ab844b0016150c22f8167129a197c03d8cc510ea00748ed8c0f0d1620aa005c009003600544ab8003000a003c74b894500be2234145870b0c0611cc005800700022204289844712aa005c00990af03a2) (ReplayFast.packedGroup 1 0x2a003c000888108ea0042000c007000600140078e970012251400d89570896000443b800d129a182c005888d1a2a487c00f858912aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1834853 : (runProg 6 (evenMask 217) (s1834853,get4 s1834853 0) p1834853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h59 h60 h61 h63 h64 h84 h108 h122 h123 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have good : Claims4 f s1834853 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z3725,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1223 57),(R Z1902 u69 69),(R Z2646 u123 123)⟩,⟨⟨(R (R Z551 u4 4) u10 10),(R u2 Z3921 2),(R (R Z551 u4 4) u10 10),(R (R Z551 u4 4) u10 10)⟩,(R u84 Z1409 84),(R u121 Z2107 121),Z2801⟩,⟨⟨Z769,Z4097,Z769,Z769⟩,Z1535,Z2317,(R u57 Z2956 57)⟩,⟨(R u84 Z1003 84),Z1725,(R Z2461 u64 64),Z3441⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3780,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1293 u10 10) u18 18),(R u7 Z1967 7),(R u124 Z2684 124)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u14 14),Z4025,(R (R (R Z602 u5 5) u9 9) u14 14),(R (R (R Z602 u5 5) u9 9) u14 14)⟩,Z1433,(R (R Z2169 u108 108) u122 122),Z2833⟩,⟨⟨(R u65 Z832 65),Z4117,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1571,Z2359,(R Z3184 u64 64)⟩,⟨(R Z1053 u69 69),Z1773,(R u57 Z2490 57),Z3566⟩⟩,⟨⟨⟨Z463,Z3833,Z463,Z463⟩,Z1334,(R u71 Z2003 71),Z2732⟩,⟨⟨(R u70 Z668 70),Z4059,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1478 u125 125),(R (R Z2221 u108 108) u123 123),(R Z2881 u64 64)⟩,⟨⟨Z898,Z4138,Z898,Z898⟩,(R Z1611 u64 64),Z2379,(R u124 Z3301 124)⟩,⟨(R u7 Z1118 7),(R Z1820 u34 34),(R (R Z2564 u18 18) u34 34),Z3610⟩⟩,⟨⟨⟨Z507,Z3879,Z507,Z507⟩,(R Z1371 u123 123),(R Z2059 u72 72),Z2780⟩,⟨⟨(R u71 Z721 71),Z4079,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1516,Z2285,(R u57 Z2916 57)⟩,⟨(R u84 Z981 84),Z1637,Z2413,Z3339⟩,⟨(R u71 Z1156 71),(R Z1850 u108 108),Z2594,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u84 Z187 84),Z3742,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u121 Z1251 121),(R u70 Z1940 70),Z2653⟩,⟨⟨Z555,(R u2 Z3929 2),Z555,Z555⟩,Z1413,(R Z2138 u34 34),Z2805⟩,⟨⟨Z781,Z4103,Z781,Z781⟩,(R u63 Z1543 63),(R Z2326 u125 125),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124)⟩,⟨(R (R (R Z1029 u5 5) u17 17) u22 22),Z1733,Z2470,Z3469⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3789,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1306,(R u7 Z1976 7),(R u84 Z2689 84)⟩,⟨⟨Z613,Z4030,Z613,Z613⟩,Z1455,Z2183,Z2839⟩,⟨⟨Z840,Z4123,Z840,Z840⟩,(R Z1584 u127 127),Z2363,Z3204⟩,⟨(R u70 Z1091 70),Z1778,(R u121 Z2519 121),Z3572⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3840,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1345 u59 59),Z2019,Z2742⟩,⟨⟨(R u70 Z676 70),Z4065,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1482,Z2227,Z2890⟩,⟨⟨(R u84 Z928 84),Z4143,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1617,(R u63 Z2385 63),(R u124 Z3307 124)⟩,⟨(R u7 Z1129 7),(R Z1824 u4 4),Z2570,Z3616⟩⟩,⟨⟨⟨Z516,Z3883,Z516,Z516⟩,Z1375,(R Z2063 u72 72),Z2784⟩,⟨⟨(R u71 Z729 71),Z4083,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1520,(R Z2299 u61 61),(R u57 Z2927 57)⟩,⟨(R u84 Z987 84),(R u65 Z1673 65),(R Z2429 u127 127),Z3385⟩,⟨(R u84 Z1190 84),(R (R (R Z1875 u5 5) u33 33) u38 38),(R Z2616 u59 59),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3760,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1258 121),(R u70 Z1947 70),Z2676⟩,⟨⟨Z567,Z4017,Z567,Z567⟩,(R u124 Z1417 124),(R (R Z2142 u10 10) u34 34),(R u63 Z2811 63)⟩,⟨⟨(R Z789 u72 72),Z4107,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u63 Z1552 63),Z2330,Z3158⟩,⟨Z1035,(R Z1743 u66 66),Z2481,Z3503⟩⟩,⟨⟨⟨Z417,Z3805,Z417,Z417⟩,(R Z1317 u122 122),(R u71 Z1988 71),Z2700⟩,⟨⟨Z622,Z4051,Z622,Z622⟩,Z1460,(R Z2195 u59 59),(R Z2854 u127 127)⟩,⟨⟨Z876,Z4127,Z876,Z876⟩,Z1589,Z2368,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u70 Z1099 70),Z1786,(R u121 Z2528 121),Z3578⟩⟩,⟨⟨⟨Z484,Z3866,Z484,Z484⟩,Z1351,Z2039,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z688 7),Z4069,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1506 u14 14) u22 22),Z2234,Z2898⟩,⟨⟨Z935,Z4149,Z935,Z935⟩,Z1623,Z2393,Z3318⟩,⟨(R u71 Z1142 71),Z1829,Z2580,Z3645⟩⟩,⟨⟨⟨(R Z524 u67 67),(R u2 Z3903 2),(R Z524 u67 67),(R Z524 u67 67)⟩,Z1387,(R u57 Z2076 57),Z2788⟩,⟨⟨Z739,Z4088,Z739,Z739⟩,Z1526,Z2303,(R u121 Z2943 121)⟩,⟨(R u84 Z993 84),(R u65 Z1681 65),Z2435,Z3425⟩,⟨Z1198,Z1884,Z2626,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z3764,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1269,Z1952,(R u84 Z2680 84)⟩,⟨⟨(R Z579 u108 108),Z4021,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1428,(R (R Z2164 u108 108) u122 122),(R u63 Z2817 63)⟩,⟨⟨(R u65 Z824 65),Z4113,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1562,(R (R Z2351 u14 14) u38 38),(R (R Z3180 u61 61) u64 64)⟩,⟨Z1043,Z1754,Z2485,Z3525⟩⟩,⟨⟨⟨Z454,Z3827,Z454,Z454⟩,(R Z1321 u122 122),(R u71 Z1997 71),(R Z2722 u61 61)⟩,⟨⟨(R Z631 u69 69),Z4055,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1468,Z2214,Z2862⟩,⟨⟨(R u84 Z884 84),Z4133,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1598,Z2374,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z1105,(R Z1796 u67 67),Z2537,Z3591⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u9 9),Z3875,(R (R Z500 u3 3) u9 9),(R (R Z500 u3 3) u9 9)⟩,Z1360,Z2045,Z2754⟩,⟨⟨(R u7 Z706 7),Z4073,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1511,(R Z2246 u60 60),Z2908⟩,⟨⟨(R Z950 u67 67),Z4156,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1629,(R u63 Z2401 63),Z3331⟩,⟨(R u71 Z1150 71),Z1841,(R Z2589 u122 122),Z3654⟩⟩,⟨⟨⟨Z533,(R u2 Z3913 2),Z533,Z533⟩,Z1404,(R u121 Z2100 121),Z2794⟩,⟨⟨(R (R Z761 u8 8) u14 14),Z4093,(R (R Z761 u8 8) u14 14),(R (R Z761 u8 8) u14 14)⟩,Z1531,Z2309,(R u57 Z2952 57)⟩,⟨(R u84 Z999 84),Z1687,(R Z2456 u64 64),Z3434⟩,⟨(R u84 Z1207 84),Z1892,(R Z2641 u123 123),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1229 57),(R Z1903 u69 69),Z2647⟩,⟨⟨(R Z552 u4 4),(R u2 Z3923 2),(R Z552 u4 4),(R Z552 u4 4)⟩,(R u124 (R u84 Z1410 84) 124),(R u121 Z2109 121),Z2802⟩,⟨⟨Z771,Z4098,Z771,Z771⟩,(R u63 Z1538 63),Z2320,(R u124 Z3096 124)⟩,⟨Z1004,Z1727,Z2464,Z3443⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3784,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1294 u10 10) u18 18),(R u7 Z1968 7),Z2685⟩,⟨⟨Z609,Z4026,Z609,Z609⟩,(R Z1450 u61 61),Z2170,Z2835⟩,⟨⟨(R u65 Z834 65),Z4118,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1572,Z2360,Z3198⟩,⟨(R Z1056 u69 69),Z1774,(R u57 Z2493 57),Z3568⟩⟩,⟨⟨⟨Z466,Z3835,Z466,Z466⟩,Z1336,(R u71 Z2004 71),Z2733⟩,⟨⟨(R u70 Z670 70),Z4061,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1479 u125 125),(R Z2222 u123 123),(R Z2884 u64 64)⟩,⟨⟨(R (R (R Z919 u3 3) u17 17) u20 20),Z4140,(R (R (R Z919 u3 3) u17 17) u20 20),(R (R (R Z919 u3 3) u17 17) u20 20)⟩,(R Z1612 u64 64),Z2381,(R u124 Z3302 124)⟩,⟨(R u7 Z1120 7),(R (R Z1821 u4 4) u34 34),(R (R Z2565 u18 18) u34 34),Z3613⟩⟩,⟨⟨⟨Z510,Z3880,Z510,Z510⟩,(R Z1372 u123 123),(R Z2060 u72 72),Z2781⟩,⟨⟨(R u71 Z723 71),Z4080,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1517,Z2289,(R u57 Z2917 57)⟩,⟨(R u84 Z982 84),Z1638,Z2415,Z3341⟩,⟨Z1158,(R Z1851 u108 108),Z2606,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3756,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u121 Z1252 121),(R u70 Z1941 70),Z2659⟩,⟨⟨Z556,(R u2 Z3931 2),Z556,Z556⟩,(R u124 Z1414 124),(R (R Z2139 u10 10) u34 34),Z2806⟩,⟨⟨Z784,Z4104,Z784,Z784⟩,(R u63 Z1544 63),(R Z2327 u125 125),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124)⟩,⟨Z1031,Z1736,Z2471,Z3472⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3791,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1307,(R u7 Z1977 7),(R u124 Z2690 124)⟩,⟨⟨Z616,Z4048,Z616,Z616⟩,Z1456,(R Z2191 u59 59),Z2844⟩,⟨⟨(R u84 Z872 84),Z4124,(R u84 Z872 84),(R u84 Z872 84)⟩,(R Z1585 u127 127),Z2365,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u70 Z1093 70),Z1780,(R u121 Z2522 121),Z3574⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3841,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1346 u59 59),Z2028,Z2745⟩,⟨⟨(R u70 Z677 70),Z4066,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1485,Z2228,Z2893⟩,⟨⟨(R u84 Z929 84),Z4145,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1618,(R u63 Z2388 63),(R u124 Z3308 124)⟩,⟨(R u7 Z1130 7),(R (R Z1825 u4 4) u34 34),Z2573,Z3618⟩⟩,⟨⟨⟨Z519,Z3884,Z519,Z519⟩,Z1376,Z2064,Z2785⟩,⟨⟨(R u71 Z730 71),Z4084,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1522,(R Z2300 u61 61),(R u57 Z2928 57)⟩,⟨(R u84 Z990 84),(R u65 Z1675 65),(R Z2431 u127 127),Z3386⟩,⟨Z1191,Z1879,(R Z2618 u59 59),Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3761,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1260 121),(R u70 Z1949 70),(R u84 Z2677 84)⟩,⟨⟨(R Z576 u108 108),Z4018,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u124 (R u84 Z1419 84) 124),(R (R Z2143 u10 10) u34 34),Z2813⟩,⟨⟨(R Z790 u72 72),Z4108,(R Z790 u72 72),(R Z790 u72 72)⟩,(R u63 Z1553 63),Z2332,Z3175⟩,⟨Z1037,(R Z1744 u66 66),(R Z2482 u108 108),Z3519⟩⟩,⟨⟨⟨Z450,Z3806,Z450,Z450⟩,(R Z1318 u122 122),(R u71 Z1991 71),Z2703⟩,⟨⟨Z625,Z4052,Z625,Z625⟩,Z1462,(R Z2196 u59 59),(R Z2856 u127 127)⟩,⟨⟨Z878,Z4128,Z878,Z878⟩,Z1590,Z2369,(R Z3210 u122 122)⟩,⟨(R u70 Z1100 70),Z1789,(R u121 Z2529 121),Z3579⟩⟩,⟨⟨⟨Z493,Z3868,Z493,Z493⟩,Z1353,Z2040,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z697 7),Z4070,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1508,Z2236,Z2899⟩,⟨⟨Z937,Z4151,Z937,Z937⟩,Z1625,(R u63 Z2394 63),Z3320⟩,⟨(R u71 Z1144 71),Z1832,Z2583,Z3647⟩⟩,⟨⟨⟨(R Z525 u67 67),(R u2 Z3907 2),(R Z525 u67 67),(R Z525 u67 67)⟩,(R (R Z1399 u20 20) u60 60),(R u121 Z2093 121),Z2791⟩,⟨⟨Z749,Z4090,Z749,Z749⟩,Z1528,Z2304,(R u121 Z2944 121)⟩,⟨(R u84 Z994 84),(R u65 Z1682 65),Z2436,Z3427⟩,⟨(R u84 Z1200 84),Z1886,Z2630,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u71 Z313 71),Z3775,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1290 u10 10) u18 18),Z1958,(R u124 Z2681 124)⟩,⟨⟨Z580,Z4022,Z580,Z580⟩,Z1429,(R (R Z2166 u108 108) u122 122),(R u63 Z2821 63)⟩,⟨⟨(R u65 Z826 65),Z4114,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1563,Z2356,(R (R Z3181 u61 61) u64 64)⟩,⟨Z1045,Z1763,(R Z2486 u108 108),Z3540⟩⟩,⟨⟨⟨Z457,Z3828,Z457,Z457⟩,Z1322,(R u71 Z1999 71),Z2727⟩,⟨⟨(R u70 Z661 70),Z4056,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1471,(R (R Z2217 u108 108) u123 123),Z2863⟩,⟨⟨(R u84 Z886 84),Z4134,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1604,Z2376,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨Z1110,(R Z1797 u67 67),Z2541,Z3593⟩⟩,⟨⟨⟨Z503,Z3876,Z503,Z503⟩,Z1362,Z2048,Z2755⟩,⟨⟨(R u71 Z714 71),Z4075,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,(R Z2247 u60 60),Z2909⟩,⟨⟨(R u84 Z978 84),Z4158,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1634,Z2409,Z3333⟩,⟨(R u71 Z1152 71),(R Z1846 u108 108),(R Z2591 u122 122),Z3656⟩⟩,⟨⟨⟨Z534,(R u2 Z3915 2),Z534,Z534⟩,(R u124 Z1405 124),(R u121 Z2102 121),Z2796⟩,⟨⟨(R (R Z763 u8 8) u14 14),Z4094,(R (R Z763 u8 8) u14 14),(R (R Z763 u8 8) u14 14)⟩,Z1532,Z2311,(R u57 Z2953 57)⟩,⟨(R u84 Z1000 84),Z1721,(R Z2458 u64 64),Z3436⟩,⟨(R Z1213 u72 72),Z1895,(R Z2642 u123 123),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1246 121),(R u70 Z1935 70),Z2648⟩,⟨⟨(R (R Z553 u4 4) u10 10),(R u2 Z3925 2),(R (R Z553 u4 4) u10 10),(R (R Z553 u4 4) u10 10)⟩,(R u124 Z1411 124),Z2112,Z2803⟩,⟨⟨Z777,Z4100,Z777,Z777⟩,Z1540,(R Z2323 u125 125),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124)⟩,⟨(R (R (R Z1025 u5 5) u17 17) u22 22),Z1730,Z2465,Z3445⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3786,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1295 u10 10) u18 18),(R u7 Z1971 7),(R u124 Z2687 124)⟩,⟨⟨Z610,Z4027,Z610,Z610⟩,(R Z1451 u61 61),Z2177,Z2836⟩,⟨⟨(R u65 Z835 65),Z4119,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1582 u127 127),Z2361,Z3199⟩,⟨(R u70 Z1086 70),Z1775,(R u57 Z2499 57),Z3569⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3837,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1339,Z2005,Z2736⟩,⟨⟨(R u70 Z673 70),Z4063,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1480 u125 125),Z2224,Z2886⟩,⟨⟨(R u84 Z925 84),Z4141,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1614,Z2382,(R u124 Z3303 124)⟩,⟨(R u7 Z1122 7),(R (R Z1822 u4 4) u34 34),(R (R Z2566 u18 18) u34 34),Z3614⟩⟩,⟨⟨⟨Z512,Z3881,Z512,Z512⟩,(R Z1373 u123 123),(R Z2061 u72 72),Z2782⟩,⟨⟨(R u71 Z726 71),Z4081,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1518,Z2294,(R u57 Z2918 57)⟩,⟨(R u84 Z984 84),Z1639,Z2419,Z3382⟩,⟨Z1163,Z1852,Z2610,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3758,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1255 121),(R u70 Z1944 70),Z2674⟩,⟨⟨Z561,(R u2 Z3935 2),Z561,Z561⟩,(R u84 Z1415 84),(R Z2140 u10 10),Z2807⟩,⟨⟨(R Z786 u72 72),Z4105,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u63 Z1547 63),(R Z2328 u125 125),(R u124 (R (R Z3103 u108 108) u123 123) 124)⟩,⟨Z1032,(R Z1741 u66 66),Z2475,Z3500⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3801,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1309,(R u7 Z1978 7),(R u124 (R u84 Z2691 84) 124)⟩,⟨⟨Z618,Z4049,Z618,Z618⟩,Z1457,(R Z2193 u59 59),Z2845⟩,⟨⟨(R u84 Z873 84),Z4125,(R u84 Z873 84),(R u84 Z873 84)⟩,(R Z1586 u127 127),Z2366,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u70 Z1095 70),Z1783,(R u121 Z2523 121),Z3575⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3854,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1347 u59 59),(R (R Z2033 u8 8) u38 38),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z679 70),Z4067,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1488,Z2230,Z2894⟩,⟨⟨(R u84 Z931 84),Z4147,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1619,Z2389,(R u124 Z3309 124)⟩,⟨Z1132,Z1826,Z2577,Z3619⟩⟩,⟨⟨⟨(R Z521 u67 67),Z3885,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1378,(R u57 Z2067 57),Z2786⟩,⟨⟨(R u71 Z732 71),Z4085,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1523,(R Z2301 u61 61),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩,⟨(R u84 Z991 84),(R u65 Z1676 65),(R Z2432 u127 127),Z3422⟩,⟨(R u84 Z1194 84),Z1880,(R Z2620 u59 59),Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3762,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 Z1261 121),(R u70 Z1950 70),(R u124 Z2678 124)⟩,⟨⟨(R Z577 u108 108),Z4019,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u124 Z1420 124),Z2150,(R u63 Z2814 63)⟩,⟨⟨(R Z791 u72 72),Z4109,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1555,Z2335,Z3178⟩,⟨Z1039,(R Z1745 u66 66),(R Z2483 u108 108),Z3522⟩⟩,⟨⟨⟨Z451,Z3823,Z451,Z451⟩,(R Z1319 u122 122),(R u71 Z1993 71),Z2706⟩,⟨⟨(R Z627 u69 69),Z4053,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1465,Z2207,(R Z2857 u127 127)⟩,⟨⟨Z880,Z4130,Z880,Z880⟩,Z1592,Z2371,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R u70 Z1102 70),(R Z1794 u67 67),(R u121 Z2531 121),Z3581⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u9 9),Z3873,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1354,Z2042,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z700 7),Z4071,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1509,Z2238,Z2906⟩,⟨⟨Z939,Z4153,Z939,Z939⟩,Z1626,(R u63 Z2396 63),Z3322⟩,⟨(R u71 Z1146 71),Z1837,Z2586,Z3652⟩⟩,⟨⟨⟨(R Z526 u67 67),(R u2 Z3909 2),(R Z526 u67 67),(R Z526 u67 67)⟩,Z1402,(R u121 Z2096 121),Z2792⟩,⟨⟨Z758,Z4091,Z758,Z758⟩,Z1529,Z2306,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u84 Z996 84),(R u65 Z1684 65),Z2437,Z3432⟩,⟨(R u84 Z1202 84),Z1889,Z2636,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3776,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1291 u18 18),(R u7 Z1962 7),(R u124 (R u84 Z2682 84) 124)⟩,⟨⟨Z596,Z4023,Z596,Z596⟩,Z1430,(R (R Z2167 u108 108) u122 122),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z828 65),Z4115,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1565,Z2357,(R (R Z3182 u61 61) u64 64)⟩,⟨Z1048,(R (R Z1768 u3 3) u33 33),(R Z2487 u108 108),Z3563⟩⟩,⟨⟨⟨Z459,Z3829,Z459,Z459⟩,Z1328,(R u71 Z2000 71),Z2729⟩,⟨⟨(R u70 Z664 70),Z4057,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1476 u125 125),(R (R Z2219 u108 108) u123 123),Z2878⟩,⟨⟨Z889,Z4135,Z889,Z889⟩,(R Z1609 u64 64),Z2377,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u7 Z1113 7),(R Z1798 u67 67),(R Z2562 u34 34),Z3596⟩⟩,⟨⟨⟨Z504,Z3877,Z504,Z504⟩,Z1365,Z2051,Z2758⟩,⟨⟨(R u71 Z717 71),Z4077,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,Z2276,Z2910⟩,⟨⟨(R u84 Z979 84),Z4160,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1635,Z2410,Z3335⟩,⟨(R u71 Z1153 71),Z1848,(R Z2592 u122 122),Z3658⟩⟩,⟨⟨⟨Z537,(R u2 Z3917 2),Z537,Z537⟩,(R u84 Z1406 84),(R u121 Z2104 121),Z2797⟩,⟨⟨Z766,Z4095,Z766,Z766⟩,Z1533,Z2313,(R u57 Z2954 57)⟩,⟨(R u84 Z1001 84),Z1722,(R Z2459 u64 64),Z3437⟩,⟨Z1216,(R Z1900 u69 69),(R Z2644 u123 123),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3739,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u121 Z1249 121),(R u70 Z1938 70),Z2650⟩,⟨⟨Z554,(R u2 Z3927 2),Z554,Z554⟩,(R u84 Z1412 84),Z2117,Z2804⟩,⟨⟨Z778,Z4102,Z778,Z778⟩,(R u63 Z1541 63),(R Z2325 u125 125),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨(R (R (R Z1027 u5 5) u17 17) u22 22),Z1731,Z2469,Z3446⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3787,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1303,(R u7 Z1974 7),(R u124 (R u84 Z2688 84) 124)⟩,⟨⟨Z612,Z4028,Z612,Z612⟩,(R Z1453 u61 61),Z2179,Z2838⟩,⟨⟨(R u65 Z837 65),Z4121,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1583 u127 127),Z2362,Z3200⟩,⟨(R u70 Z1089 70),Z1777,(R u121 Z2516 121),Z3570⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3839,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1344 u59 59),Z2011,Z2739⟩,⟨⟨(R u70 Z674 70),Z4064,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1481,Z2225,Z2887⟩,⟨⟨(R u84 Z926 84),Z4142,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1616,Z2383,Z3305⟩,⟨(R u7 Z1127 7),(R (R Z1823 u4 4) u34 34),(R (R Z2567 u18 18) u34 34),Z3615⟩⟩,⟨⟨⟨Z513,Z3882,Z513,Z513⟩,(R Z1374 u123 123),(R Z2062 u72 72),Z2783⟩,⟨⟨(R u71 Z727 71),Z4082,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1519,(R Z2297 u61 61),(R u57 Z2926 57)⟩,⟨(R u84 Z985 84),(R u65 Z1670 65),Z2421,Z3384⟩,⟨Z1172,(R (R (R Z1874 u5 5) u33 33) u38 38),(R Z2615 u59 59),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3759,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1257 121),(R u70 Z1946 70),(R u124 Z2675 124)⟩,⟨⟨Z565,Z4016,Z565,Z565⟩,(R u124 (R u84 Z1416 84) 124),(R (R Z2141 u10 10) u34 34),(R u63 Z2808 63)⟩,⟨⟨(R Z787 u72 72),Z4106,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u63 Z1549 63),Z2329,(R u124 (R (R Z3104 u108 108) u122 122) 124)⟩,⟨Z1034,(R Z1742 u66 66),Z2477,Z3501⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3803,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1312,Z1979,(R u124 (R u84 Z2693 84) 124)⟩,⟨⟨Z619,Z4050,Z619,Z619⟩,Z1459,(R Z2194 u59 59),(R Z2853 u127 127)⟩,⟨⟨(R u84 Z875 84),Z4126,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1587,Z2367,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u70 Z1097 70),Z1784,(R u121 Z2525 121),Z3577⟩⟩,⟨⟨⟨Z474,Z3861,Z474,Z474⟩,(R Z1348 u59 59),(R (R Z2034 u8 8) u38 38),(R Z2748 u125 125)⟩,⟨⟨Z682,Z4068,Z682,Z682⟩,Z1494,Z2232,Z2897⟩,⟨⟨(R u84 Z933 84),Z4148,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1622,(R u63 Z2390 63),(R Z3314 u127 127)⟩,⟨(R u71 Z1139 71),Z1828,Z2579,Z3620⟩⟩,⟨⟨⟨(R Z522 u67 67),Z3886,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1381,(R u57 Z2070 57),Z2787⟩,⟨⟨Z735,Z4086,Z735,Z735⟩,Z1525,(R Z2302 u61 61),(R u121 Z2942 121)⟩,⟨(R u84 Z992 84),(R u65 Z1679 65),(R Z2433 u127 127),Z3424⟩,⟨(R u84 Z1196 84),Z1883,Z2623,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z3763,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1263,(R u70 Z1951 70),Z2679⟩,⟨⟨(R Z578 u108 108),Z4020,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u124 (R u84 Z1421 84) 124),Z2161,(R u63 Z2815 63)⟩,⟨⟨(R u65 Z821 65),Z4111,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1561,Z2341,(R (R Z3179 u61 61) u64 64)⟩,⟨Z1041,Z1746,(R Z2484 u108 108),Z3524⟩⟩,⟨⟨⟨Z453,Z3826,Z453,Z453⟩,(R Z1320 u122 122),(R u71 Z1994 71),(R Z2721 u61 61)⟩,⟨⟨(R Z628 u69 69),Z4054,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1466,Z2209,Z2859⟩,⟨⟨(R u84 Z882 84),Z4132,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1595,Z2372,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u70 Z1103 70),(R Z1795 u67 67),(R u121 Z2532 121),Z3589⟩⟩,⟨⟨⟨(R (R Z498 u3 3) u9 9),Z3874,(R (R Z498 u3 3) u9 9),(R (R Z498 u3 3) u9 9)⟩,Z1359,Z2043,Z2753⟩,⟨⟨(R u7 Z703 7),Z4072,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1510,Z2241,Z2907⟩,⟨⟨Z942,Z4154,Z942,Z942⟩,Z1628,(R u63 Z2399 63),Z3324⟩,⟨(R u71 Z1148 71),Z1838,(R Z2588 u122 122),Z3653⟩⟩,⟨⟨⟨Z527,(R u2 Z3911 2),Z527,Z527⟩,(R u84 Z1403 84),(R u121 Z2098 121),Z2793⟩,⟨⟨(R (R Z760 u8 8) u14 14),Z4092,(R (R Z760 u8 8) u14 14),(R (R Z760 u8 8) u14 14)⟩,Z1530,Z2307,(R u57 Z2951 57)⟩,⟨(R u84 Z998 84),(R u65 Z1685 65),Z2439,Z3433⟩,⟨Z1204,Z1890,Z2639,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z396 65),Z3778,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1292 u10 10),(R u7 Z1965 7),(R u84 Z2683 84)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u14 14),Z4024,(R (R (R Z601 u5 5) u9 9) u14 14),(R (R (R Z601 u5 5) u9 9) u14 14)⟩,Z1431,(R Z2168 u122 122),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z830 65),Z4116,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1566,Z2358,(R Z3183 u61 61)⟩,⟨(R Z1051 u69 69),(R (R Z1769 u3 3) u33 33),Z2488,Z3564⟩⟩,⟨⟨⟨Z460,Z3830,Z460,Z460⟩,Z1330,(R u71 Z2002 71),Z2730⟩,⟨⟨(R u70 Z667 70),Z4058,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1477 u125 125),(R (R Z2220 u108 108) u123 123),(R Z2880 u64 64)⟩,⟨⟨(R Z896 u66 66),Z4136,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1610 u64 64),Z2378,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u7 Z1116 7),Z1799,(R Z2563 u18 18),Z3598⟩⟩,⟨⟨⟨Z506,Z3878,Z506,Z506⟩,(R Z1370 u123 123),Z2054,Z2764⟩,⟨⟨(R u71 Z720 71),Z4078,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,Z2280,Z2911⟩,⟨⟨(R u84 Z980 84),Z4163,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1636,Z2412,Z3337⟩,⟨(R u71 Z1155 71),(R Z1849 u108 108),(R Z2593 u122 122),Z3663⟩⟩,⟨⟨⟨(R Z550 u10 10),(R u2 Z3919 2),(R Z550 u10 10),(R Z550 u10 10)⟩,(R u124 Z1408 124),(R u121 Z2106 121),Z2800⟩,⟨⟨Z768,Z4096,Z768,Z768⟩,Z1534,Z2315,(R u57 Z2955 57)⟩,⟨(R u84 Z1002 84),Z1724,(R Z2460 u64 64),Z3439⟩,⟨(R u57 Z1220 57),(R Z1901 u69 69),(R Z2645 u123 123),Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1834853 ok1834853)
