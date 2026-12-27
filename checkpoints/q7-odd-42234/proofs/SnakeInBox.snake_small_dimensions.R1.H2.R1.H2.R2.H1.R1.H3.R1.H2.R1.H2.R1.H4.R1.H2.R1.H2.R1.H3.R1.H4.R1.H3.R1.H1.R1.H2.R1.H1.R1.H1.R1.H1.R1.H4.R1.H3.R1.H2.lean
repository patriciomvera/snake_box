import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13651140118578578866226) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 3424627) (lf 1351717) (lf 1351717)) (lf 34638576115739) (lf 103367511432038939215052822)) (node (node (lf 1433735) (lf 3178761) (lf 1433735) (lf 1433735)) (node (lf 89464347790445215167578120) (lf 12214919222) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691405495) (lf 1135028616360984732)) (node (node (lf 84023517546404981246148614) (lf 3260715) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228259887) (lf 16644243480) (lf 4228259887) (lf 4228259887)) (lf 6778626117) (lf 1062977070777794724)) (node (node (lf 6241361941) (lf 3375437) (lf 6241361941) (lf 6241361941)) (node (lf 103366442524820) (lf 16913170516) (lf 103366442524820) (lf 103366442524820)) (lf 7315628109) (lf 59930565189709))) (node (node (node (lf 73733) (lf 8523833451) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 3506559) (lf 125905692565667) (lf 125905692565667)) (lf 1548349) (lf 729173)) (node (node (lf 1812111379) (lf 3522835) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 15704580202) (lf 1400875) (lf 1400875)) (lf 9371810785588751548574) (lf 140202699612375)) (node (node (lf 18143619768329) (lf 3506485) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452263) (lf 100067638165556) (lf 16040452263) (lf 16040452263)) (lf 6912860231) (lf 130857454854310)) (node (node (lf 2214846487) (lf 3539287) (lf 2214846487) (lf 2214846487)) (node (lf 93696104730989123407757334) (lf 128658162139236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7449731143) (lf 1135037413527748780))) (node (node (node (lf 1630343) (lf 14093884496544902529118) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 12482723845) (lf 56628540153895) (lf 56628540153895)) (lf 103916399665309) (lf 12765570287955624935450)) (node (node (lf 46731190509587) (lf 3162395) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816082649251) (lf 12483436602) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779502624) (lf 1585318752055656480)) (node (node (lf 7969822186296669536392) (lf 3195197) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 797232803100295312) (lf 119858981978166) (lf 797232803100295312) (lf 797232803100295312)) (lf 5973270537) (lf 128108608659625)) (node (node (lf 14966579355) (lf 3195235) (lf 14966579355) (lf 14966579355)) (lf 31339772715033) (lf 1794261) (lf 110621361574202983892762670))) (node (node (node (lf 1417349) (lf 16913465536) (lf 1417349) (lf 1417349)) (node (lf 127005875298467) (lf 2031621) (lf 127005875298467) (lf 127005875298467)) (lf 1564735) (lf 51133398294605)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315365933) (lf 2031761) (lf 7315365933) (lf 7315365933)) (lf 5033746499) (lf 59930162520101)) (node (node (lf 120409073885339) (lf 3195205) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834789) (lf 139650460008506) (lf 33538661834789) (lf 33538661834789)) (lf 120410282221763) (lf 109411845445267746617638954)) (node (node (lf 864779649745649808) (lf 3441003) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115288703145) (lf 12544308436063486509076) (lf 202317522370664)))) (node (node (node (node (lf 9518817198302440767492) (lf 1675403389523623988) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357404707) (lf 3342709) (lf 55528357404707) (lf 55528357404707)) (lf 94905178124558541550665754) (lf 122610110881991)) (node (node (lf 1695919) (lf 3195149) (lf 1695919) (lf 1695919)) (node (lf 101716168335525) (lf 12886007872) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372703) (lf 8523604059)) (node (node (lf 100615985504407) (lf 3457325) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243495) (lf 100066832859176) (lf 4228243495) (lf 4228243495)) (lf 117111747289283) (lf 61029808365607)) (node (node (lf 10537361557) (lf 3490127) (lf 10537361557) (lf 10537361557)) (node (lf 1499191) (lf 126458199326806) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 13429720636300764741676))) (node (node (node (lf 1122437) (lf 8255266875) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 1089543) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504365) (lf 136903762043093)) (node (node (lf 3422773267) (lf 3277077) (lf 3422773267) (lf 3422773267)) (node (lf 58826892337187) (lf 2064519) (lf 58826892337187) (lf 58826892337187)) (lf 1581121) (lf 140202699579599)) (node (node (lf 84628054252200188107210760) (lf 3424567) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 26941189365801) (lf 117659824472116) (lf 26941189365801) (lf 26941189365801)) (lf 56630687883331) (lf 1908841)) (node (node (lf 4228112411) (lf 3473755) (lf 4228112411) (lf 4228112411)) (node (lf 105015642742935) (lf 128658296356966) (lf 105015642742935) (lf 105015642742935)) (lf 14966989007) (lf 7449960527))) (node (node (node (lf 684626317392527492) (lf 14093884494345342271550) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540203047) (lf 14227767301) (lf 56628540203047) (lf 56628540203047)) (lf 106115557138605) (lf 122610379350219)) (node (node (lf 46732801155093) (lf 3391773) (lf 46732801155093) (lf 46732801155093)) (node (lf 837765199746654370) (lf 14228267092) (lf 837765199746654370) (lf 837765199746654370)) (lf 12953575609) (lf 6913040483)) (node (node (lf 50029859676187) (lf 3350935) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691421747) (lf 16644489270) (lf 3691421747) (lf 3691421747)) (lf 12101532535097922191368) (lf 128108541542568)) (node (node (lf 8191210140627843104918) (lf 3424613) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35737953443865) (lf 1761475) (lf 140203773485263))) (node (node (node (lf 1679533) (lf 3219847) (lf 1679533) (lf 1679533)) (node (lf 8486322021408760414342) (lf 17046683653) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823350956091) (lf 12839352759550854397980)) (node (node (lf 1237015) (lf 3227943) (lf 1237015) (lf 1237015)) (node (lf 12684992683) (lf 17046839422) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 107598678076773038304280612)) (node (node (lf 120409073868947) (lf 3342663) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339638464533) (lf 125357211287616) (lf 31339638464533) (lf 31339638464533)) (lf 129207314800843) (lf 131407546245323)) (node (node (lf 2617548835) (lf 3309933) (lf 2617548835) (lf 2617548835)) (lf 136901614280873) (lf 14832804037) (lf 202317522337840)))) (node (node (node (node (lf 1204359) (lf 7986798679) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 3219847) (lf 55528894308389) (lf 55528894308389)) (lf 105016045559963) (lf 999917878962077846)) (node (node (lf 270353) (lf 3326221) (lf 270353) (lf 270353)) (node (lf 128105521160357) (lf 14362402902) (lf 128105521160357) (lf 128105521160357)) (lf 105015911309471) (lf 6376054815)) (node (node (lf 118209782145171) (lf 3178801) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702699) (lf 117659019165736) (lf 11879702699) (lf 11879702699)) (lf 954875284410613892) (lf 108203214782563847118798886)) (node (node (lf 12684894365) (lf 3473749) (lf 12684894365) (lf 12684894365)) (node (lf 65424767508503) (lf 139652339056726) (lf 65424767508503) (lf 65424767508503)) (lf 15906480325) (lf 139104127639757))) (node (node (node (lf 1105927) (lf 16980484285) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 10200743941) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11658630518499585654812) (lf 119311374647448)) (node (node (lf 1220755) (lf 3277079) (lf 1220755) (lf 1220755)) (node (lf 58827831861283) (lf 10201735192) (lf 58827831861283) (lf 58827831861283)) (lf 35738356228129) (lf 1144036915530088606)) (node (node (lf 119307817394327) (lf 3178809) (lf 119307817394327) (lf 119307817394327)) (node (lf 4362477615) (lf 128654940913716) (lf 4362477615) (lf 4362477615)) (lf 127008023044291) (lf 860263)) (node (node (lf 6375858207) (lf 3318163) (lf 6375858207) (lf 6375858207)) (node (lf 855785096552431766) (lf 16644915306) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040714443) (lf 7449927727))) (node (node (node (lf 630801) (lf 17114587327) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 14630469637) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472861) (lf 14967070923)) (node (node (lf 86321931657363) (lf 3178785) (lf 86321931657363) (lf 86321931657363)) (node (lf 1417261) (lf 14630920282) (lf 1417261) (lf 1417261)) (lf 12953559217) (lf 7181492323)) (node (node (lf 32437673615379) (lf 3473729) (lf 32437673615379) (lf 32437673615379)) (node (lf 3959873587) (lf 116560715481146) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 61030211084387)) (node (node (lf 35736342732825) (lf 3359079) (lf 35736342732825) (lf 35736342732825)) (lf 101717107974297) (lf 981902380739608722) (lf 1144045712696983758))) (node (node (node (lf 647185) (lf 3326211) (lf 647185) (lf 647185)) (node (lf 26940786663461) (lf 1187975) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956079) (lf 139103053766861)) (node (node (lf 47830836387863) (lf 3408169) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906250925) (lf 102264782405656) (lf 15906250925) (lf 15906250925)) (lf 1630403) (lf 130307766132933)) (node (node (lf 1286173) (lf 3457353) (lf 1286173) (lf 1286173)) (node (lf 93091568025198314593337380) (lf 16913006656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1053962173263995074) (lf 130857723322538)) (node (node (lf 3422871587) (lf 3408241) (lf 3422871587) (lf 3422871587)) (lf 136901614182553) (lf 121510330671253) (lf 958563)))) (node (node (node (node (lf 1597587) (lf 16712016057) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 3383707) (lf 95119098552483) (lf 95119098552483)) (lf 104466222637210) (lf 48934106603545)) (node (node (lf 1450129) (lf 3260687) (lf 1450129) (lf 1450129)) (node (lf 8560081976655523119240) (lf 15301927012) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551833775) (lf 69825364451359)) (node (node (lf 7896026205551422750854) (lf 3375413) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11745452199) (lf 128654135607336) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 108203214782563297027211302)) (node (node (lf 14832607389) (lf 3408215) (lf 14832607389) (lf 14832607389)) (node (lf 93694038668630720082395158) (lf 16644784218) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 5302214727) (lf 1135037413930598604))) (node (node (node (lf 581639) (lf 2089087) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 12080021509) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187757) (lf 52233044189211)) (node (node (lf 1220629) (lf 3424537) (lf 1220629) (lf 1220629)) (node (lf 129204361732267) (lf 12080783412) (lf 129204361732267) (lf 129204361732267)) (lf 35737953509409) (lf 6376103969)) (node (node (lf 119309428007061) (lf 3440955) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362477609) (lf 102266795671606) (lf 4362477609) (lf 4362477609)) (lf 1035945575395639430) (lf 7047258153)) (node (node (lf 12819112095) (lf 3473761) (lf 12819112095) (lf 12819112095)) (node (lf 31339772813353) (lf 17047683198) (lf 31339772813353) (lf 31339772813353)) (lf 8781650092566125297862) (lf 61030076833871))) (node (node (node (lf 1286289) (lf 17114800321) (lf 1286289) (lf 1286289)) (node (lf 127005338443943) (lf 15435874309) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401697964) (lf 1810525)) (node (node (lf 117110136283283) (lf 3391779) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703013) (lf 15436226662) (lf 3288703013) (lf 3288703013)) (lf 1597507) (lf 7181459491)) (node (node (lf 10404368998033204142098) (lf 3391811) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 126456320278586) (lf 3959840787) (lf 3959840787)) (lf 12175328513094859710530) (lf 59930564976683)) (node (node (lf 87045020344130017658339344) (lf 3506535) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136902151184567) (lf 64327672045589) (lf 1144045712428351662))) (node (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (node (lf 31339370061861) (lf 11275395112) (lf 31339370061861) (lf 31339370061861)) (lf 69823216705567) (lf 1135028616763703500)) (node (node (lf 47832446984211) (lf 3522857) (lf 47832446984211) (lf 47832446984211)) (node (lf 8707709976289488486564) (lf 119856968712216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734412128323) (lf 129757943210180)) (node (node (lf 2214830101) (lf 3195211) (lf 2214830101) (lf 2214830101)) (node (lf 93091568025198314593222676) (lf 125358553464916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6241755211) (lf 1941613)) (node (node (lf 11208532131) (lf 3506545) (lf 11208532131) (lf 11208532131)) (lf 9150449853405299277976) (lf 12618104422856315822150) (lf 974899))))) (node (node (node (node (node (lf 286739) (lf 7852564565) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3473779) (lf 29139809902627) (lf 29139809902627)) (lf 34638576050203) (lf 12618104422856248573974)) (node (node (lf 1695879) (lf 3211529) (lf 1695879) (lf 1695879)) (node (lf 89464347826474012186542088) (lf 12482723847) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405487) (lf 1826911)) (node (node (lf 84023517546408279781031942) (lf 3309867) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449485359) (lf 16912678936) (lf 7449485359) (lf 7449485359)) (lf 6778691653) (lf 1892455)) (node (node (lf 6241624093) (lf 3391821) (lf 6241624093) (lf 6241624093)) (node (lf 101167217803412) (lf 139652204838996) (lf 101167217803412) (lf 101167217803412)) (lf 12249124504285601153092) (lf 59930565189677))) (node (node (node (lf 172037) (lf 8523833435) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 3539327) (lf 125906229436579) (lf 125906229436579)) (lf 35738222026805) (lf 5973385241)) (node (node (lf 3422724115) (lf 3178773) (lf 3422724115) (lf 3422724115)) (node (lf 32438747504683) (lf 2031623) (lf 32438747504683) (lf 32438747504683)) (lf 9371810785588751483038) (lf 122610245099679)) (node (node (lf 84628054144109948558278664) (lf 3522869) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16040583343) (lf 102266661453876) (lf 16040583343) (lf 16040583343)) (lf 6912925767) (lf 127558852591782)) (node (node (lf 4228128799) (lf 3359067) (lf 4228128799) (lf 4228128799)) (node (lf 93696104730988573316399126) (lf 16644866148) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7449862223) (lf 1957999))) (node (node (node (lf 1122313) (lf 14093884496544902529086) (lf 1122313) (lf 1122313)) (node (lf 30239724199971) (lf 12483338298) (lf 30239724199971) (lf 30239724199971)) (lf 139100906021045) (lf 12765696389844770185242)) (node (node (lf 46732801122323) (lf 3195163) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204361715875) (lf 12885426193) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238511067168) (lf 193520355475488)) (node (node (lf 7969822190145161576584) (lf 3277117) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 864788446912544912) (lf 125356540198966) (lf 864788446912544912) (lf 864788446912544912)) (lf 7047012361) (lf 136904835915945)) (node (node (lf 12819095703) (lf 3228003) (lf 12819095703) (lf 12819095703)) (lf 35737953542185) (lf 1745091) (lf 140203773485287))) (node (node (node (lf 1679493) (lf 3162371) (lf 1679493) (lf 1679493)) (node (lf 127005875364007) (lf 2031749) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244535) (lf 51133398294557)) (node (node (lf 7822122132367603810436) (lf 3309861) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 90673421238059478307651620) (lf 2064401) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6644359235) (lf 55531981545509)) (node (node (lf 102815008776339) (lf 3342661) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834773) (lf 116561118134336) (lf 33538661834773) (lf 33538661834773)) (lf 129206375243971) (lf 109412288176133265261412394)) (node (node (lf 864779649745617040) (lf 3457387) (lf 864779649745617040) (lf 864779649745617040)) (lf 106115288703129) (lf 12544308438262509764628) (lf 1657385143260479536)))) (node (node (node (node (lf 1204357) (lf 8523800679) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 3252619) (lf 55528894275619) (lf 55528894275619)) (lf 94905178115550791936065562) (lf 14967038103)) (node (node (lf 927837191354318982) (lf 3244301) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104447402149) (lf 14227767303) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117047) (lf 6376087583)) (node (node (lf 118208171548823) (lf 3522861) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468967) (lf 102265856147496) (lf 7449468967) (lf 7449468967)) (lf 125907840311491) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3375445) (lf 12684861595) (lf 12684861595)) (node (lf 31339772796951) (lf 128657222615126) (lf 31339772796951) (lf 31339772796951)) (lf 14027432133) (lf 139104127639781))) (node (node (node (lf 1220741) (lf 8255135803) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 1187845) (lf 125906229502117) (lf 125906229502117)) (lf 33539064504349) (lf 136903762043033)) (node (node (lf 10109040946669330530323) (lf 3162391) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 58827831877675) (lf 17046683655) (lf 58827831877675) (lf 58827831877675)) (lf 35738356260913) (lf 140202699579551)) (node (node (lf 84628054252200188107194376) (lf 3473719) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3288719405) (lf 119858847760436) (lf 3288719405) (lf 3288719405)) (lf 56630687948871) (lf 7047274597)) (node (node (lf 6375596059) (lf 3490139) (lf 6375596059) (lf 6375596059)) (node (lf 104465954168998) (lf 16644882534) (lf 104465954168998) (lf 104465954168998)) (lf 16040730831) (lf 7449960495))) (node (node (node (lf 756683911430455428) (lf 115457101795695841518534718) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88858040197222780681601030) (lf 14228168788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557138589) (lf 14832853195)) (node (node (lf 46732801187861) (lf 3440925) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053937981860438178) (lf 14362001425) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12953575601) (lf 7181475939)) (node (node (lf 32437539397651) (lf 3375425) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959857203) (lf 16912924726) (lf 3959857203) (lf 3959857203)) (lf 1477237858288320520) (lf 136355080093864)) (node (node (lf 1318945) (lf 3457381) (lf 1318945) (lf 1318945)) (lf 11511025036863824265240) (lf 1761427) (lf 140203773485231))) (node (node (node (lf 918828892453732484) (lf 3227907) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486322024707362447494) (lf 17046741118) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356211759) (lf 121510733455565)) (node (node (lf 30238247673875) (lf 3260711) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218155) (lf 92369177608216) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 107598382910851810972958756)) (node (node (lf 837756402579759250) (lf 3375433) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661720085) (lf 126456722931776) (lf 33538661720085) (lf 33538661720085)) (lf 129207314768067) (lf 131407546245291)) (node (node (lf 2885984291) (lf 3285391) (lf 2885984291) (lf 2885984291)) (lf 136901614280857) (lf 14832803989) (lf 202317388120112)))) (node (node (node (node (lf 1335431) (lf 7986798647) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 3342715) (lf 55528894341157) (lf 55528894341157)) (lf 103916399583387) (lf 1777753)) (node (node (lf 401425) (lf 3162383) (lf 401425) (lf 401425)) (node (lf 128104447385737) (lf 14630469639) (lf 128104447385737) (lf 128104447385737)) (lf 140200551866551) (lf 8523604047)) (node (node (lf 118209782210711) (lf 3211569) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702695) (lf 119858042454056) (lf 11879702695) (lf 11879702695)) (lf 1026932878448541828) (lf 108202919607636519910162470)) (node (node (lf 14832378013) (lf 3490133) (lf 14832378013) (lf 14832378013)) (node (lf 30239992635415) (lf 125358956118106) (lf 30239992635415) (lf 30239992635415)) (lf 15906611405) (lf 139104127639725))) (node (node (node (lf 73735) (lf 16980353213) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 10201636888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11658617006051033448476) (lf 136354006220952)) (node (node (lf 10403111059) (lf 3326231) (lf 10403111059) (lf 10403111059)) (node (lf 10994520702001000833058) (lf 11274616849) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356162593) (lf 1144036915530023070)) (node (node (lf 119307280507017) (lf 3211577) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737416605737) (lf 16644472884) (lf 35737416605737) (lf 35737416605737)) (lf 127008023109831) (lf 7047274537)) (node (node (lf 86441664369572614550798358) (lf 3375457) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 104465886920854) (lf 16913350762) (lf 104465886920854) (lf 104465886920854)) (lf 14966972615) (lf 8523735119))) (node (node (node (lf 630789) (lf 140203706269886) (lf 630789) (lf 630789)) (node (lf 100616656707747) (lf 14630821978) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971885) (lf 14967070875)) (node (node (lf 99516071190675) (lf 3211553) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703019) (lf 15301640209) (lf 3288703019) (lf 3288703019)) (lf 12953559201) (lf 6913024067)) (node (node (lf 50031738740763) (lf 3506497) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 117660227125306) (lf 3691405347) (lf 3691405347)) (lf 58829979639883) (lf 61030211084363)) (node (node (lf 2214830105) (lf 3408231) (lf 2214830105) (lf 2214830105)) (lf 136901614297269) (lf 1744981) (lf 1144045712696983726))) (node (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 57727112241189) (lf 10200743943) (lf 57727112241189) (lf 57727112241189)) (lf 69823350956063) (lf 139103053766813)) (node (node (lf 47832447000599) (lf 3424553) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992677) (lf 105563317338136) (lf 12684992677) (lf 12684992677)) (lf 1663171) (lf 130307766132901)) (node (node (lf 2214830107) (lf 3490121) (lf 2214830107) (lf 2214830107)) (node (lf 93091568025198314593337364) (lf 139650862661696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1053962173398212802) (lf 1071986469458493610)) (node (node (lf 6644097059) (lf 3441009) (lf 6644097059) (lf 6644097059)) (lf 7084382990303170461848) (lf 990910679573102740) (lf 958515)))) (node (node (node (node (lf 1597603) (lf 16711884985) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 3408255) (lf 99517145063587) (lf 99517145063587)) (lf 855787295844155546) (lf 729175)) (node (node (lf 1712273) (lf 3293455) (lf 1712273) (lf 1712273)) (node (lf 8560118005452542083208) (lf 15435874311) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833759) (lf 69825364418639)) (node (node (lf 1253401) (lf 3391797) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 16644374568) (lf 12819226795) (lf 12819226795)) (lf 5839052867) (lf 131407277777063)) (node (node (lf 8117414157133615939732) (lf 3424599) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 93696104730989123407855654) (lf 16913219674) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6375989323) (lf 1135037413930598572))) (node (node (node (lf 1122439) (lf 69827243532351) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 12080685108) (lf 56627600613411) (lf 56627600613411)) (lf 106115557187741) (lf 51133398212635)) (node (node (lf 29138736029715) (lf 3473689) (lf 29138736029715) (lf 29138736029715)) (node (lf 102815948431523) (lf 12214255633) (lf 102815948431523) (lf 102815948431523)) (lf 96716463925156082222497824) (lf 6376071201)) (node (node (lf 6789122479188201341064) (lf 3506491) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91880723694654925561987088) (lf 105565330604086) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5973270597) (lf 7047258153)) (node (node (lf 14966595743) (lf 3490145) (lf 14966595743) (lf 14966595743)) (node (lf 31339772813337) (lf 17047715966) (lf 31339772813337) (lf 31339772813337)) (lf 14027440272) (lf 61030076833839))) (node (node (node (lf 1417361) (lf 16980582593) (lf 1417361) (lf 1417361)) (node (lf 127005875314855) (lf 15436128358) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808194401697948) (lf 6241869909)) (node (node (lf 99516339658901) (lf 3424547) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094042157) (lf 15704342545) (lf 4094042157) (lf 4094042157)) (lf 4765294659) (lf 106993846205060452603936802)) (node (node (lf 102815008792731) (lf 3424579) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 128655343566906) (lf 1482805) (lf 1482805)) (lf 12175328519692063703115) (lf 61030076801067)) (node (node (lf 106113677910169) (lf 3539303) (lf 106113677910169) (lf 106113677910169)) (lf 101717107875993) (lf 12544308438262711230532) (lf 7449976937))) (node (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 57727649128485) (lf 12080021511) (lf 57727649128485) (lf 57727649128485)) (lf 69823216672815) (lf 995415378645057692)) (node (node (lf 47832447049751) (lf 3162411) (lf 47832447049751) (lf 47832447049751)) (node (lf 1433647) (lf 125354526933016) (lf 1433647) (lf 1433647)) (lf 55530505150531) (lf 129757943210148)) (node (node (lf 4093911069) (lf 3244363) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447589) (lf 126458065109076) (lf 103916265447589) (lf 103916265447589)) (lf 7315497035) (lf 7315742821)) (node (node (lf 11476967587) (lf 3539313) (lf 11476967587) (lf 11476967587)) (lf 1531963) (lf 12617996333166656798742) (lf 1007715))))) (node (node (node (node (node (lf 548883) (lf 7852564533) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 3506547) (lf 55528088969251) (lf 55528088969251)) (lf 94902964506261946789871642) (lf 14564384967)) (node (node (lf 1433759) (lf 3227913) (lf 1433759) (lf 1433759)) (node (lf 89464347826477860678582280) (lf 12483354682) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691405471) (lf 6376087639)) (node (node (lf 100615582834835) (lf 3391789) (lf 100615582834835) (lf 100615582834835)) (node (lf 3154468903) (lf 139648178307096) (lf 3154468903) (lf 3154468903)) (lf 55531042086981) (lf 57731273252903)) (node (node (lf 85837127663781805736280084) (lf 3440973) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103366241058964) (lf 119861129461846) (lf 103366241058964) (lf 103366241058964)) (lf 13758980293) (lf 7315693645))) (node (node (node (lf 303109) (lf 8523833403) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 57349) (lf 99517413531813) (lf 99517413531813)) (lf 35738222026797) (lf 5973385241)) (node (node (lf 1812127763) (lf 3195157) (lf 1812127763) (lf 1812127763)) (node (lf 58827026571307) (lf 2031751) (lf 58827026571307) (lf 58827026571307)) (lf 9371810785588483047582) (lf 140202699612367)) (node (node (lf 84628054252200188107210772) (lf 3359031) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8781505959783715651750) (lf 105565196386356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47834057990211) (lf 1071984270166769830)) (node (node (lf 6375612447) (lf 3391835) (lf 6375612447) (lf 6375612447)) (node (lf 105015777091751) (lf 16913301604) (lf 105015777091751) (lf 105015777091751)) (lf 12322920488879339946054) (lf 7449960551))) (node (node (node (lf 2751668233) (lf 14093884496544902398014) (lf 2751668233) (lf 2751668233)) (node (lf 56628003266595) (lf 12885426181) (lf 56628003266595) (lf 56628003266595)) (lf 139100906021037) (lf 12765696388745191309338)) (node (node (lf 29139004497941) (lf 3244315) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167055019) (lf 12886089792) (lf 129205167055019) (lf 129205167055019)) (lf 11806208974138999439392) (lf 193520355442720)) (node (node (lf 7969822190145161560200) (lf 3309885) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 864788446912512144) (lf 126456051843126) (lf 864788446912512144) (lf 864788446912512144)) (lf 1477237858288320580) (lf 136904835899561)) (node (node (lf 14966579351) (lf 3375461) (lf 14966579351) (lf 14966579351)) (lf 35737953542169) (lf 1745043) (lf 131407411994831))) (node (node (node (lf 1417373) (lf 3187075) (lf 1417373) (lf 1417373)) (node (lf 6715398561535624495238) (lf 2064389) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356244527) (lf 6241820749)) (node (node (lf 7822230218758660702340) (lf 3162407) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686315) (lf 2064529) (lf 11879686315) (lf 11879686315)) (lf 6644392003) (lf 59930162274341)) (node (node (lf 120407194820755) (lf 3162439) (lf 120407194820755) (lf 120407194820755)) (node (lf 29140480991253) (lf 117660629778496) (lf 29140480991253) (lf 29140480991253)) (lf 129207314784459) (lf 109412288167125515646877738)) (node (node (lf 864779649611399312) (lf 3506539) (lf 864779649611399312) (lf 864779649611399312)) (lf 136902151184565) (lf 14564368581) (lf 1657385143260479536)))) (node (node (node (node (lf 1335429) (lf 8523800663) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 3449251) (lf 29140078370853) (lf 29140078370853)) (lf 94905178124557991190806554) (lf 14430036119)) (node (node (lf 1187857) (lf 3260685) (lf 1187857) (lf 1187857)) (node (lf 128105521160359) (lf 14228185172) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117023) (lf 6376054863)) (node (node (lf 118209782161559) (lf 3440943) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449600047) (lf 105564391079976) (lf 7449600047) (lf 7449600047)) (lf 125908377182403) (lf 65427854647335)) (node (node (lf 14832345243) (lf 3391829) (lf 14832345243) (lf 14832345243)) (node (lf 34638441930775) (lf 16644751446) (lf 34638441930775) (lf 34638441930775)) (lf 15906513101) (lf 130307900350669))) (node (node (node (lf 1351813) (lf 13946306040904549089338) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 1089553) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738221977645) (lf 136903762026649)) (node (node (lf 10134659219) (lf 3211543) (lf 10134659219) (lf 10134659219)) (node (lf 58827026554915) (lf 17046757502) (lf 58827026554915) (lf 58827026554915)) (lf 35738356260897) (lf 1144036915530088654)) (node (node (lf 84122774184073) (lf 3506487) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416622121) (lf 125356405981236) (lf 35737416622121) (lf 35737416622121)) (lf 98531217821735768159698950) (lf 7047274597)) (node (node (lf 4228112407) (lf 3539291) (lf 4228112407) (lf 4228112407)) (node (lf 104465954168982) (lf 16913317990) (lf 104465954168982) (lf 104465954168982)) (lf 13893198023) (lf 8523735143))) (node (node (node (lf 237585) (lf 17114718431) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 14362001413) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139101174472885) (lf 14832853147)) (node (node (lf 83417800140907063963435012) (lf 3522845) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1053944579064430763) (lf 14362484822) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12953575585) (lf 6778806339)) (node (node (lf 50029725442067) (lf 3408193) (lf 50029725442067) (lf 50029725442067)) (node (lf 3557187619) (lf 139650191573046) (lf 3557187619) (lf 3557187619)) (lf 1477237858288304136) (lf 136355080077480)) (node (node (lf 2214846489) (lf 3506533) (lf 2214846489) (lf 2214846489)) (lf 106115288719541) (lf 1794243) (lf 140203773452495))) (node (node (node (lf 253969) (lf 3260675) (lf 253969) (lf 253969)) (node (lf 8486322024707295297670) (lf 1187847) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356211743) (lf 139103053766869)) (node (node (lf 47830433718291) (lf 3309863) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686309) (lf 98966247473176) (lf 11879686309) (lf 11879686309)) (lf 1614019) (lf 107598678058756990325784612)) (node (node (lf 981871590655615122) (lf 3408201) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 64324987297813) (lf 128655746220096) (lf 64324987297813) (lf 64324987297813)) (lf 981897982156300482) (lf 130307900137643)) (node (node (lf 6644080675) (lf 3342703) (lf 6644080675) (lf 6644080675)) (lf 136902151184553) (lf 14295802005) (lf 974965)))) (node (node (node (node (lf 1597575) (lf 7986667575) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 3416479) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015911211163) (lf 5973401685)) (node (node (lf 1187977) (lf 3211535) (lf 1187977) (lf 1187977)) (node (lf 6789194545579406164104) (lf 14630838362) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866543) (lf 8523603999)) (node (node (lf 7895918115861830975622) (lf 3244337) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819243183) (lf 125355600674856) (lf 12819243183) (lf 12819243183)) (lf 1026937276495052932) (lf 108203214755541699262988326)) (node (node (lf 12684861589) (lf 3539285) (lf 12684861589) (lf 12684861589)) (node (lf 34638307581975) (lf 126458467762266) (lf 34638307581975) (lf 34638307581975)) (lf 8707854109071898132676) (lf 139104127590605))) (node (node (node (lf 188423) (lf 139104127525053) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 11274616837) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11658630518499183001628) (lf 1794139)) (node (node (lf 1237139) (lf 3375385) (lf 1237139) (lf 1237139)) (node (lf 10994736874783114616866) (lf 11275477032) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738222010401) (lf 1144036915261587614)) (node (node (lf 119309428007063) (lf 3359035) (lf 119309428007063) (lf 119309428007063)) (node (lf 3288703017) (lf 16912908340) (lf 3288703017) (lf 3288703017)) (lf 963883583311200390) (lf 7047274537)) (node (node (lf 10805829787) (lf 3408225) (lf 10805829787) (lf 10805829787)) (node (lf 1515577) (lf 139653681234026) (lf 1515577) (lf 1515577)) (lf 16040714439) (lf 8523735087))) (node (node (node (lf 630829) (lf 17114833145) (lf 630829) (lf 630829)) (node (lf 127004935774371) (lf 15301640197) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971869) (lf 14698504347)) (node (node (lf 117108257235091) (lf 3244321) (lf 117108257235091) (lf 117108257235091)) (node (lf 3020251173) (lf 15302008932) (lf 3020251173) (lf 3020251173)) (lf 12953460897) (lf 6913024035)) (node (node (lf 50031738707987) (lf 3522881) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405331) (lf 119859250413626) (lf 3691405331) (lf 3691405331)) (lf 58829979607107) (lf 61030211084331)) (node (node (lf 4362346525) (lf 3424615) (lf 4362346525) (lf 4362346525)) (lf 106115288719529) (lf 48933972254741) (lf 1076488969238724782))) (node (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 26940786663433) (lf 10201653272) (lf 26940786663433) (lf 26940786663433)) (lf 69823216705591) (lf 139103053717709)) (node (node (lf 30238650327059) (lf 3457321) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906218149) (lf 116558433779736) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 128108474179749)) (node (node (lf 1946378261) (lf 3539273) (lf 1946378261) (lf 1946378261)) (node (lf 93091568007182266614972436) (lf 117661971955796) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1679437) (lf 129758144315562)) (node (node (lf 6644129827) (lf 3457393) (lf 6644129827) (lf 6644129827)) (lf 9150449853405433594024) (lf 1761367) (lf 1007735)))) (node (node (node (node (lf 873787397950718084) (lf 136904835801273) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 3441023) (lf 125905424130211) (lf 125905424130211)) (lf 103366643761306) (lf 5973401625)) (node (node (lf 1204243) (lf 3326223) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123400) (lf 15436144742) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7084410014100092207262) (lf 69825364418591)) (node (node (lf 18143619768341) (lf 3424565) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 16912810024) (lf 16040452267) (lf 16040452267)) (lf 6912794691) (lf 128108608413863)) (node (node (lf 1302559) (lf 3473751) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407855638) (lf 139652607492186) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449731147) (lf 1067481769849749676))) (node (node (node (lf 1237127) (lf 69826975227999) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 12214255621) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472891) (lf 52232909840411)) (node (node (lf 46730922074131) (lf 3490073) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204227498147) (lf 12215001142) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779568176) (lf 6241853473)) (node (node (lf 7969714099905612644488) (lf 3522875) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751783081) (lf 116560447045686) (lf 106114751783081) (lf 106114751783081)) (lf 7047012421) (lf 860201)) (node (node (lf 10671579287) (lf 3514795) (lf 10671579287) (lf 10671579287)) (lf 35737953558569) (lf 14027423888) (lf 69826438291535))) (node (node (node (lf 1679505) (lf 17047716032) (lf 1679505) (lf 1679505)) (node (lf 100617059360931) (lf 15704342533) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401632412) (lf 6241869901)) (node (node (lf 117108525703317) (lf 3522851) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315267629) (lf 15704662122) (lf 7315267629) (lf 7315267629)) (lf 5033730115) (lf 1876069)) (node (node (lf 120407194837147) (lf 3490115) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638579237) (lf 16644522042) (lf 31339638579237) (lf 31339638579237)) (lf 120410416455883) (lf 109412288176133265261609034)) (node (node (lf 106113677893785) (lf 3359083) (lf 106113677893785) (lf 106113677893785)) (lf 136901614297257) (lf 12544200349672429617172) (lf 7449976881))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 31339370061833) (lf 12080701492) (lf 31339370061833) (lf 31339370061833)) (lf 69823216672799) (lf 1135028616763703452)) (node (node (lf 84022336846697872777953286) (lf 3195179) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288719403) (lf 126454038577176) (lf 3288719403) (lf 3288719403)) (lf 55531042021443) (lf 127558718357668)) (node (node (lf 6241394717) (lf 3260747) (lf 6241394717) (lf 6241394717)) (node (lf 103915996881045) (lf 128657088397396) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 7315742797)) (node (node (lf 11476983971) (lf 3359091) (lf 11476983971) (lf 11476983971)) (lf 34638710399027) (lf 12618104422856315822102) (lf 1007667))))) (node (node (node (node (node (lf 548899) (lf 7852433461) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 3539315) (lf 29140078338083) (lf 29140078338083)) (lf 94905178124558541550665770) (lf 14564384919)) (node (node (lf 1695903) (lf 3178765) (lf 1695903) (lf 1695903)) (node (lf 89464347826477860678565896) (lf 12885426183) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691372719) (lf 6376087631)) (node (node (lf 118207768879251) (lf 3440941) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468971) (lf 98967321215016) (lf 7449468971) (lf 7449468971)) (lf 97926681115943859833552900) (lf 61029808365639)) (node (node (lf 10805813403) (lf 3457357) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163456660) (lf 125358687682646) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 7315693613))) (node (node (node (lf 565253) (lf 8255266907) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 1105925) (lf 125905692598437) (lf 125905692598437)) (lf 35738222026781) (lf 729113)) (node (node (lf 3422740499) (lf 3227925) (lf 3422740499) (lf 3422740499)) (node (lf 32438613270563) (lf 2064391) (lf 32438613270563) (lf 32438613270563)) (lf 9371806279240076607646) (lf 140202699612319)) (node (node (lf 84628054252196339615170568) (lf 3408183) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (lf 56630151012419) (lf 130857387475110)) (node (node (lf 2080595991) (lf 3440987) (lf 2080595991) (lf 2080595991)) (node (lf 101717107859607) (lf 139653278580836) (lf 101717107859607) (lf 101717107859607)) (lf 14027448519) (lf 8523735147))) (node (node (node (lf 79790579942186610048679940) (lf 14093884496544365527102) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540137507) (lf 12885991488) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021021) (lf 12765696389844702937114)) (node (node (lf 46731190542357) (lf 3277083) (lf 46731190542357) (lf 46731190542357)) (node (lf 129205167022243) (lf 14227767313) (lf 129205167022243) (lf 129205167022243)) (lf 12953575613) (lf 193520221224992)) (node (node (lf 1269787) (lf 3309887) (lf 1269787) (lf 1269787)) (node (lf 864788446778294416) (lf 128655075131446) (lf 864788446778294416) (lf 864788446778294416)) (lf 1477229060987322376) (lf 136355080093924)) (node (node (lf 14966841503) (lf 3391845) (lf 14966841503) (lf 14966841503)) (lf 31339638497305) (lf 1794263) (lf 131407411994799))) (node (node (node (lf 1679517) (lf 3195139) (lf 1679517) (lf 1679517)) (node (lf 8486285992611741450374) (lf 2064517) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356244511) (lf 6241820701)) (node (node (lf 7822230220957683957892) (lf 3211559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11611234469) (lf 17046683665) (lf 11611234469) (lf 11611234469)) (lf 11880144576919061954627) (lf 107598678076773038304280644)) (node (node (lf 120409073901723) (lf 3211591) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286613) (lf 119859653066816) (lf 33538930286613) (lf 33538930286613)) (lf 129206509461699) (lf 109412288176132714901618730)) (node (node (lf 1335331) (lf 3539307) (lf 1335331) (lf 1335331)) (lf 101716973658265) (lf 14564368533) (lf 202317522370608)))) (node (node (node (node (lf 1597573) (lf 8523800631) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 3187075) (lf 55528357437477) (lf 55528357437477)) (lf 105016045559979) (lf 122609976533143)) (node (node (lf 139273) (lf 3293453) (lf 139273) (lf 139273)) (node (lf 128104447402121) (lf 14362001415) (lf 128104447402121) (lf 128104447402121)) (lf 105015911309487) (lf 8523604055)) (node (node (lf 100615985488019) (lf 3522863) (lf 100615985488019) (lf 100615985488019)) (node (lf 91277957943850287122169894) (lf 116559507521576) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125908377247941) (lf 108203214782563847118798918)) (node (node (lf 10805813397) (lf 3424597) (lf 10805813397) (lf 10805813397)) (node (lf 31339772698647) (lf 16913186902) (lf 31339772698647) (lf 31339772698647)) (lf 14832738501) (lf 130307900350637))) (node (node (node (lf 1613957) (lf 16980484317) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 1187973) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738221977629) (lf 136354006221012)) (node (node (lf 10403094675) (lf 3227927) (lf 10403094675) (lf 10403094675)) (node (lf 58827831894059) (lf 10200743953) (lf 58827831894059) (lf 58827831894059)) (lf 35738356228145) (lf 1004422578034032798)) (node (node (lf 119307280507029) (lf 3522871) (lf 119307280507029) (lf 119307280507029)) (node (lf 3288719401) (lf 126455917625396) (lf 3288719401) (lf 3288719401)) (lf 127007486173379) (lf 57731273498665)) (node (node (lf 6375596055) (lf 3277149) (lf 6375596055) (lf 6375596055)) (node (lf 101167352037526) (lf 139653412798566) (lf 101167352037526) (lf 101167352037526)) (lf 14966972619) (lf 7449927759))) (node (node (node (lf 368657) (lf 17114718399) (lf 368657) (lf 368657)) (node (lf 88859811120685952352403462) (lf 14362386518) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139101174472877) (lf 121510733373595)) (node (node (lf 83418980732527781374738436) (lf 3522847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1053944578930204834) (lf 14630469649) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12953559225) (lf 6778806307)) (node (node (lf 50031738724379) (lf 3440961) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187603) (lf 105565599039546) (lf 3557187603) (lf 3557187603)) (lf 1663051) (lf 1925227)) (node (node (lf 4362346527) (lf 3539301) (lf 4362346527) (lf 4362346527)) (lf 101717107974313) (lf 1794195) (lf 140203773452463))) (node (node (node (lf 385041) (lf 3293443) (lf 385041) (lf 385041)) (node (lf 1384489) (lf 1105937) (lf 1384489) (lf 1384489)) (lf 69823350956087) (lf 121510733455517)) (node (node (lf 30238650343447) (lf 3375401) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685025453) (lf 100065759117336) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 107598678076773038304034852)) (node (node (lf 981886983818403986) (lf 3424585) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93089501971846011145191444) (lf 16644571200) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1053955576194228418) (lf 130857723322570)) (node (node (lf 2886000675) (lf 3375473) (lf 2886000675) (lf 2886000675)) (lf 136902151184537) (lf 119311307415701) (lf 1007733)))) (node (node (node (node (lf 1335443) (lf 16712016089) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 3359103) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 104466222637226) (lf 5973401685)) (node (node (lf 1319057) (lf 3244303) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123428) (lf 15301640199) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866527) (lf 69825364451415)) (node (node (lf 7896026202252887867526) (lf 3309873) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040468655) (lf 126455112319016) (lf 16040468655) (lf 16040468655)) (lf 8412670172895966150788) (lf 108203214782563847118569510)) (node (node (lf 14832345237) (lf 3359063) (lf 14832345237) (lf 14832345237)) (node (lf 65425170161703) (lf 128657491050586) (lf 65425170161703) (lf 65425170161703)) (lf 1695823) (lf 139104127590573))) (node (node (node (lf 319495) (lf 139104060407996) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 11275378728) (lf 1368103) (lf 1368103)) (lf 106115557187765) (lf 52233044189259)) (node (node (lf 1269907) (lf 3408153) (lf 1269907) (lf 1269907)) (node (lf 10994736881380318609451) (lf 12080021521) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 35738221944865) (lf 6376104025)) (node (node (lf 119307280490633) (lf 3391803) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362477613) (lf 139650057355316) (lf 4362477613) (lf 4362477613)) (lf 1035941177349128326) (lf 860261)) (node (node (lf 10805829783) (lf 3440993) (lf 10805829783) (lf 10805829783)) (node (lf 35737953558581) (lf 2064632) (lf 35737953558581) (lf 35737953558581)) (lf 16040845519) (lf 69826438324327))) (node (node (node (lf 9887797121271134814212) (lf 17114833089) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059377319) (lf 15301910628) (lf 100617059377319) (lf 100617059377319)) (lf 7084401006900703232156) (lf 999920078253801626)) (node (node (lf 99516339626131) (lf 3277089) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234859) (lf 15435874321) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 7181459523)) (node (node (lf 10404224882845128286226) (lf 3547567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 125356808634426) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 59930565173323)) (node (node (lf 4362346521) (lf 3457383) (lf 4362346521) (lf 4362346521)) (lf 106115288719513) (lf 51132995510293) (lf 1144045712696787118))) (node (node (node (lf 9961593105864873607174) (lf 3449251) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 31338833174537) (lf 11274616839) (lf 31338833174537) (lf 31338833174537)) (lf 69823216705583) (lf 139103053717661)) (node (node (lf 47830836371475) (lf 3506473) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906349229) (lf 117657945423896) (lf 15906349229) (lf 15906349229)) (lf 5704818755) (lf 130307497435301)) (node (node (lf 4093878299) (lf 3162443) (lf 4093878299) (lf 4093878299)) (node (lf 93091568025196665124454420) (lf 119860995244116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 5167996997) (lf 130857655943338)) (node (node (lf 87650737709102135901454371) (lf 3482023) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9150449853405433495704) (lf 52232641372183) (lf 974947)))) (node (node (node (node (lf 1089541) (lf 136904768684216) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 3473791) (lf 99517413499043) (lf 99517413499043)) (lf 104466155389082) (lf 5973401625)) (node (node (lf 1543675923) (lf 3424531) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 15704342535) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751548590) (lf 122610245099727)) (node (node (lf 13745439023113) (lf 3473717) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226791) (lf 139649252048936) (lf 12819226791) (lf 12819226791)) (lf 5839118407) (lf 130857454854342)) (node (node (lf 2214846491) (lf 3490135) (lf 2214846491) (lf 2214846491)) (node (lf 93696104703966975552176150) (lf 126459138850916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6375989319) (lf 1135037413930401964))) (node (node (node (lf 1368199) (lf 69826438225983) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 12214902838) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665325) (lf 12765696389844770185290)) (node (node (lf 29139004465171) (lf 3522841) (lf 29139004465171) (lf 29139004465171)) (node (lf 129205167038635) (lf 12482723857) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568160) (lf 193520355475544)) (node (node (lf 7969822190145161576596) (lf 3178813) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751766697) (lf 117659958689846) (lf 106114751766697) (lf 106114751766697)) (lf 4765294601) (lf 136904835916005)) (node (node (lf 12819095707) (lf 3539297) (lf 12819095707) (lf 12819095707)) (lf 35737953558553) (lf 1761493) (lf 69826438291503))) (node (node (node (lf 1286277) (lf 17047683264) (lf 1286277) (lf 1286277)) (node (lf 127005338427555) (lf 15704563818) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808193998979228) (lf 6241869853)) (node (node (lf 117110136316053) (lf 3178789) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315234853) (lf 2031633) (lf 7315234853) (lf 7315234853)) (lf 6644342851) (lf 57731139264581)) (node (node (lf 102814874558611) (lf 3178821) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638579221) (lf 16912957498) (lf 31339638579221) (lf 31339638579221)) (lf 129206509478091) (lf 109412288176133265261609002)) (node (node (lf 725166411895472272) (lf 3391851) (lf 725166411895472272) (lf 725166411895472272)) (lf 136901614297241) (lf 12544308438262711230484) (lf 7449944113))) (node (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 89464347826477860678582308) (lf 12214255623) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96114251522628260181950494) (lf 1135028616763637916)) (node (node (lf 84023517438318590189256710) (lf 3244331) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288719399) (lf 128653061865496) (lf 3288719399) (lf 3288719399)) (lf 5704884293) (lf 129757741613220)) (node (node (lf 4093878293) (lf 3342667) (lf 4093878293) (lf 4093878293)) (node (lf 103366442524836) (lf 16644735060) (lf 103366442524836) (lf 103366442524836)) (lf 7315497029) (lf 7315742765)) (node (node (lf 93469629776035) (lf 3391859) (lf 93469629776035) (lf 93469629776035)) (lf 34638710399019) (lf 12618104419557713690646) (lf 811059))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x33bc3f987ed113a03a401380211a0a33dc40b8a6510aa216c5348a450d1e335c4228c53142e287452c887f10ee25ac494854d0a8e1cf428c8a350e4608dc12d839b147933de44e8cef1a0a2f2451880e919f62f0c524880314ca295442a885b0e7e29a467b8a4497872f2451883eb01d228ac513801f178534165e48a3107d603a45158a27003e184c30a8a491787037c0a08bc30095340e5fb85f899fb28644cb4cef988633f444e8d01102e1ca45e48a3107d603a45158a27004a008400f8cab146a0ce414388f110ea26346488cef149132ae39487450e86295452c88e9194a32aa680ccb5179228c41f580e919ae207c67fc62d149232445fa8cc099fb186c44e4cfb87d6207a67cc02500421ccc63c489d979228c41f580e9149a18ac40f8cf3113a299442a885b0b7e29a45228a491006295439f8cf794b2314c66bc46108de322c51e489d9886227465a4c7986720a1a44eccf3149a2f2451883eb0c56207c0748a27003e227451e8c8b186e11846298cd6913b1ca4012802108de203c63c8a3506720a1c477887f142e22744224cef81be33ba63cc7290e8a1d0c66f8a5514b20e5436487ad18f223a267acc33138933ce5268cf18b7e18845244cef8096050266fc7290e8a1d0c52a8a5911d21eb44e5884310f2287a667c1cb02852f265e48a60928328444a04cbf8a461c3a634c43706fd22763448cce90e701dc439889c9793189c0748bc901e628f463487fd0fde009401180211882291465f8a39078a0dd448d8875116e337a65fca27003e30dc1e98a6510aa29a4412882314822944221837f03f22fc2634cbc901e628f431380e918d232fc6458c3718860f2451a825b14b21184532885518a629a265fccbf147130fe394802700421d0c52c8811187d33b64e88a1912d531a63138c691791338640288e892e72034013802111de23dc43f887b142e25cc42285f70a9131a66348021004604ac45c8877136e299442a8a690d1e1b125e4ca4d01d22f246704ceb996e1772674c98d142a26d2629c80b004e00843988c529793310c513801f077e0f141e48a3d147228d461b8253179132ae4b68caa99cf13a429b4ce590161ef44204ce1988629343138ce11492009c011802103ae04ac45b8875131a177432d8cce99c70f4c40f4ce18b7e293266fc1d7025533760b4841e91f321f447c48f3941a23ca66dcc4b138933660e3831f0945335e52c82611791335639e828699a7318c6184cd18d262122667c5c714a123a6013802511d133262458c72987f33242918c3f13b133363d68ccb8d921c3a664c729046e096c3a28a5914aa148c36487148ddf324452446eb8dd61fc43774cc789020eb2662c25b0e41330e249841899831a3c4068844997f0f146214cbd908232ee62589b299730c7c0454cb7931e1b1c43b89b6996b29a4659c85514c92fd65fa8a16996332b44a64caf846e30da49fc93f086132b650a891a9957009c0108ca98e521532653c96d194b28544e34ca397b623ba45ec9bd117932864928c9f9432252a460ca0f1181326e64d8a64993b21142d18842912b01dc0ac8895118728444614c9b90aa298264cc43d0831325e3d98840992b110c20c4c9387ba0eb2648c02700461782647c52304b62962646c5e11491322e1e983ac91eb21e447a4c898f2e01aa643c73f0e3d32166258918990718a440f4c15982a285a640c25b075d31fe39f881e98fb0094011834906ea0e6c63dcbdb123131e64e3871118ef21d44e94c758d122112639c3cd075931c63d18720924721f44914c6f889e01aa636c3cf075d31ae43d899298d3075c6214c67804e00943768c65938a27f643f89fd1001318e2f08c619396317e4fb899098bb0dd462dc99318b326f44904c5792da315650a898c98a71eb42a68843189625aa628c3e9103d313e600891e989b08a414b4c4b9432285a624ca0d13e5311e290870e91d31b243764379941623a21b7c36f0fe60de249ac87f1269311661e88f698872914620c85b14c930fe2a48c3d90f625ca61dc52b0bf2168c3874c399336283450e4c3787a60eba61ac8c7120327ac4804c3394322742618c8030a061bb2617c6c90dd130b6224806a98570d2450b8a1d10fe21dc48c894b12520dcc25f811d073930a617e82b2984f1bf437d85910a2130762da8c1c984b1f3c2da808a98470b1c3bb4c218d961dec3af4c1f84aa1d0c39149dd9432277260ec3230115306e11b81fe983309fc60bc9d1182b28644774c1387660eac1ef8114982303ec07c8c0a981f0e6c3888c0d9256275e4fb89d69817091c1248bcf979e0022604c9f30fc1301e05c85de980b080437f4c0381720dd2600c87913952ffe079839c97fb1fbc2818bfb8c2e176a5fcc24107352fde4cb8bf590fe262a5f9c6ff0df21d141164bdf8012084c5ef4bf18b9e173400e4bef8ce201aa5f6c44717ad2fae3b8877705ee16240354be9912a222602b886990d222225f3c7a50e212f9643280c310c7218c0044be38ad61dd25f0c00917bf015c4318a0f110d2f76507886297b728644924bd993a21c3a5ebc7930f2201aa5eac43708312f4e407847510852f46408870e979f01dc4338a1111292f3644a8076979713ac3b74bc98b92172c00e4bc784aa1c8a5e2c25b0e452f0e2e185c501be00745e0c21b07052efe5d1872b17552ef65bf86151719) (ReplayFast.packedGroup 6 0x350e40a8d429a9b1ca439f8ad90482352e19c82849a93201c67c4d4780f201646a2c0b702d9350e07985fc9a83016451780b101cd34e669c83729a7f0ce43f14d3d8a06176a69dc099012a0f746554d3999fa246269bc7a7108134d62e7816a9a67336c3744d3190aa2b92697c3dd075d34b621088369a5709843934d2984c21c8a4aaca23097e21f643e89549a4f1edc3874d258d1e2102691c351073934861e9837e9a3f148c38a4d1d8f6e1c4268dc463073934663bc88368f031b2c3c085050dcd24964928a191169345e5368a2b011a02f40638be09a2b20a41a888009893312445c4d138f461c7a433ca1110cd2fa65f480769a2333b42a24bd98a461f844f78a1910222f62687c349073934363b3875f0af6155a684c1cf08da130a062c0c506e5341e06485e09a0b075c3624d01884612fa443c88700ad33fe1088c3099f303242ef4cf58a061b9a432cc630dcd218e432886299e7148c2fc4cf181920dca66fc50319af1b9c63085da996b0aac15886430c7e053c0aa85550aa22f824bbc469108d145e507897688b713ac2c2851688b3116c0328458874f07e41d383829957096c14e4c6f88a231ba64dc25f0e45323e1ea83aa991b1cdc5d14c7d8b1e1442633c73d0e6e2c5262fcb870e562e22629c729005a00bc39d86fd14ad310e1e38045025531065c88629170530fe3448b9897df19cc5f74bc3889a0e0248dccb5123528964118cf69397094c1d7497192e2317c2f049c793ee25c24c6c7790df125ce11b8726926309841d7487f8a321c9a43cc46310ef08dc1cd487588ea3302377c3030985040611b8720800329840008c41148a21dc3fd87ef004e0094010810114720f0c51a86ef0e521d1452a86ed138e21d44b6854d0c3633ca377c0e914c2000443b83b5188229140808a39076e28f41e18a350fea1fbc5e48a311262293440f861319361bbc534898b0d1e21fc4cb85f9191e0eba080ca61000231045228877076a1fbc5e48a3101d228ac513801f144a205c43c8a4d0202186c51e8c8b186e30fc680487980021fbc43b83b5144a1ca40138023004216fc5248cf112e6178243bca610002310452287fd0ff61fbc0138025004621dc394898d14720dd448d8879123d263653080010fde1fec6208a4510ee263440c8817179228c40748a2b144e009c011801f1396293430d85e11492037c0a08cab0095272e53080010fde1fec6208a4510ee34144c6c729004e00944c6899110f321d443c88f113961bb452a873f0e8a296467c8a3490ef00043fe87ef14c22f245188027004a008c43b8a2514720dd4490887b1326207c309862d191928965308001188229143fa87ef179228c407480270046207c309862d0c56292452685e1131621fc4cb8a17193629a466b868f0bf2212428c85230f461c7c52c487794c200046208a450ffa1fbc5e48a31004a008c01083eb07e228e451a8375123621d4478833919a912c638a84af846e0eba000c87714c2000425784b11472201452a8a650e8a216c51a83c3148912c640b80e9178629244018a6514aa215442d873f14d2291452c8cd70c42314a257c3b5179228c407480270042207c309862d0c5629245268807100628e45328a5510aa216c5348a4519ae314c3478cc114b2285c43f896b136627bc2a685470d8a1cf428c84b9146a1c7c11487a319661bea000c87714c200042588c430e520f0c51a87450e86295452c88e9138e21d44f88a6510aa29a43d6880b0fd212bc66f44b198860ed45e48a311262293440f86130dde263443a89b514ca21545348cff0d1e12c43624931979228c41c8c62b103d000651c887714c2000462183b518fa205c3948bc9146203a45158a27004a008400f8101147a30dc11b8391146a0ce414088f110ea2634025814101be292430b8c908723186c61f41018e520e441c783bd146a1d143a18a5514b21b2429188e919ea1c52000ca611886298443b83b5147231f45e480e9000228942548c67147a040464588ab10ca24c41e5826f102e2f2451880e91456289c00f8d018096050c0a0818f03720782633c72907220e2c1de8a350e8a1d0c52a8a590d92319a63ecbc91462207c309862b149a34046214973931a21d44b6854c8ddf184c31686ee90ef298443b8a39179228c44b987ed100e20145248a5514ca18b442a885b14d229142df8a4d0d1e31f440f87450e7e28d452c861b0a4633e42fc8cfd11dd31f6012802107be0fc451e8a3518fa342a659c7790fcd31f619c8a1710fe23bc66a497394c2341c621887714722f2451880250046186c4b9862d14923244684899310ea299443d89b510aa2484534836f19fe1a3c25686c492e732cc51e861b18fa207c532885514d2203439480e9004a00841d683af08c208dc66f8a3512e60a0a65aca1511e132ce43b8a39004a008c1a48375123221fc50b8d0b196931f643b8a39179228c4012802307be0fbc1f88819147a291451a8349102a0dd448c887f142e32cc534846f18fa210c11b82410f461c8452c4d0b8d1e33da683ca61179228c4526862b1a0e33cc2df8a491a1221d44b68027004232a440f4d09804e008c4c685e09a0f2f2451888771472009401183df147a0d241ba892110f6264c682c027004616fc52485c70bc6196c5284cf7901e11bc4224cef8d1e33044cdcc390bf12276506899a90ef)) (q (ReplayFast.packedGroup 6 0x16ea29ac0410a6914e602085388a6f010429b4515805e1452025c03b009516f604d85bc81cb00ac07240e38056038a073c02b01cd0d0604c8340868b02641a2434781320d1a0f1c09703c5079604b81e4809300ec0244c2985a630a20efc09703bd30760208c1c822b00f408a4117807a045a135c03f04d5099601f8264823300f408c4511805e14421a1c099068508d6016823483c3025c0f04269807e09a2136c03f04d9099e01f82668a2700bc2894233805a08ca117c02d045d08c60168230845b00b41164e41812e390272cc02b1cb137e62c28df888b700bc22d4e9f8e8a207a74ec21b044a0b2a74dc7ff06a6085437442e585ca0d0a74cc1d7078a12fa74bc1990d023a56034845e9d2714cc3934e919b1a210a747c5690edd3a362b487c50edd3a2e2b485b89d1332ec36249e393ee278a743c2370a321c8a742c227053d2476506891c93bf28544ef4e838f1a1dbc2c286f89d03070420c4e7f857e105a449c89300ed39f62af876e9cf70bac1654d818a463602283c54b0a9a136c2834e79861a0c2c1cd4e7788fa39d634a88449ce706041b94e7183f6105a447c0571362223a737c6970bf139b627a85449cd7010c193829e93eb27d44fb89b89cd30d2440a80f307760e7c6aa86009ccf271c2a54e6581d20e7a731c6c916f13986441886790ce0022434c33b00ae21a44894e5f86020bfc1cd4e5d858a105a4b0ca1112c1396e3bd8b7c9cb302bc0c480e69caf07ec1194e5583fa105a729c7a30a321c7a728cd8d0fc5393e0798af49c9b08dc14b4e4b9872350a724c813048e1b543884e478f6e2102722c2c7082d390e1148c689c8306d40c381de9c7f072c3624e3d9c6a2dfa6c5c7e113a3362c4e84beb883e105c0c58bea9c7710dc26b4e3980ee224c440479b8f161dc23ccc79900d21e6a4b2ca0f12c938de364880b0f5a1c4271ac85b170138ce12d83aa9c6334cc69b4e2f8e7234fa716c35108ea1022715cbd3108638a62348b3a9c4f389c40788151721389e59f880d1699389659c881516a5388e5d7880d1711327e13083b28943019c032879c893f1284042849e932f0efc0eb8d43097e327c4cb4e2188fa1a744224e1f9b1e2f4a70ec0f30c3e17fa70dcde3108538660eb81249a8b105c20e84911a89385e33b867500d5385634686c49c27133c26383aa9c23019c034845699b318441d683af10a23362707c1c7094538361c1837f032a038a613cc27005e1bf266fc6c919bd382e1de8e0986a2381e231839a99af188466b49ff93fe2002702c21d0df5303e1208c0e997300fc65c4e038c4234f2700c34b06922ce26ffc807100a2de26fecaa5011537ee32b84f30add354e36486cb1751345640a8d151aa6350a449ca0f112537e6275856e9bef20046a985f89beb20d45704def80ee03f444c89eb116137a61a583709bb7176c63086ec9aeb124c1d94c579022376a50bcdd90bf120d65728855106926ee39585030a8a315c2ed48358cb237a441a8ae5137619b45648a1700f601f457487d90d1e20cc4178deb106a2b643d689bb1bd21a3c4088d750c9e1dba50bcad910222b743d2885515d220843478841142e28644d98dee9be70d245ff4df18ef237b619c87ea98271cc456c4bf18e561b9a41acae510aa37b44dd8ae5145e29c45f8864b0c9a20d456085cf1bd217d403c865915d2203434788251bd621d44228abd08c209846094835858e1dd441a841c931f28344c74def95d21a3c6b44ded95ba2b946f4865910aa2ba43d38821101a1a3c4208deb942e28644d98d72939328344e44de99376379e2e38acc9173283445c4de39bc6287a6f2c3f3103d25be506896e925f255c4974de393ae1c3a6f0c8211085377e3d187709bbb118426149bb80b2017433d89bb15c1376e2fc870f1bb3275c4ce4dd79b8a25424ddc9bb0b7e2b324ddcae515a22154574868910b62b144198659137635ce30d86be93771a2441189b5137628544de89a51442190c66081471ae537566af88409ba7367c55c4dd18f461dba6e7c4610755373639f87209ae711842348d729b971e9c6c78d369b93287c6e3c7e91b8b27dc4fa4dc38e62370630d8dbf8a4615126dec8550fad36ee6cd85f89b7308a462cc7410df9264e4c98c5906e536de23488429b6b1dec6d44db38f5a148c6d8c99b108136be07983bf1a8611bc6aa839c9b5b005c00d85d09b572f6c4c54da98d961ba26d3c7410df136961ce8c110735225e44b80769b4732ec3604da1937a26ea698cd3115c1367e04b809507d618b46c44d9d83ae350c3608d9b99fa26ca6ccc7fd07352f760048bdd11a1365e3d688409b2b357c38b4d938f5a36464208d8f8fc2363650b8d8b943227ba6c4c0df0289361e04b8095021a36161ef81429b071e946c0c6d10e1d35fe1a483709afb051c321487b90f626ea6bdc8f3136d35e61fa80df07ed35de4028211185d35d64208849104a11846b9c419158134de4108d369ae3188c6b7c1d70d8135b606483749ad709043884d698c421afa6b3c3df156131de12088010e2231dc4ff4d6588de33dc6b1c39b1ac32874494ca0d1251357e50e89d5941a27526aec80304220dc46278c309ab7288463585da9ab304340a14d5782f21b0243dc7eb10f627e26aac99f137a24b26a9c999142a27fa6a8c5f917ee176a681cd030bbd353e022821118f1) (ReplayFast.packedGroup 6 0x3c8627a82010df93c7e43688b09e3b366c6b94f1b9872210278cc65b0bbd3c5e6608e991e2b21f45114f13999a11d41dc82411ac2390a788c6d11e1f148c62b4f0d86720f0c25e4f0b88ea0e72784c6d10f6e3c1e4c08f0594362102781c5b50a693bc643188a31ae6197c32e8ef1041a221a780c0dd0be53bfe3bf88889dfb0cbc3f44efb88f211dc5f44ef9819e21b44544ef786a23b4a76ec20f084a0ccc1558edc9deb05545f04ef390ce22b407e4ef18696197c32e888708520ddc6f4809f078e033a777c0910d893bb65c3868517252b4656880150022004c4c34eeb9b421afa506c33914193ba62eb83769dcf0d2c4c04ee592ae277465a875e9dc721ac4624ee1970620345ba4edf974e20345c34edd8f06233276dc82510562e7276cc4771bdd3b5e45788969dab3334769c98114353b460ec887111ad3b3e00489689d9b199428285da9d972cac3428b289d932ddc3428b749d8f196c35f4ec5931e269a642c469144e32144224ec391862f32760c9790ab13afe75e8e28944f108c5134ebd904a208c5aa4ebb904a38a275bceb71d731a243478b849d6f2e443428b9c9c870d441cd4e299c52390a3b9c2b90ee53ad61638bea9d6703842258380838307040b64eb18a1e1bfa757c31d064207fa756c25f0e4d3aae5a48b5d199a2ee2754caf1199a2bba753c5a901353476368880b1a393a967218e29199a202c5a24ea388d211d459d4e29908a33347144ea1999a34dc5a34e9b8f4a1d72721cb4f19ee2ce266fc6cb0dcd3336407847510893266022854a955b2d645a2835108ea101a554c5b70fb22a9604286b48d6300b401583828d5b1ac404386ac9543020c03f86b4953b071408a4a998c4e2c0254ac7391745012e04a804a9523012c0a24a8d951a2c241df8aea951b0f241de8aee95132be40798b40950b04441d6450989d6142453c4a53802e294a540cb8d0c3a2c0253ec041007e1c9a53cc76f14261e8253acb49138629c60fe83aa941f07ec5074a6f95da0f7c5904a678e562c5a529c0d9145f0e0c1c082f3045d289e1a58a19878608441b84a1588c60ef425e4a138ede0bac3bb4a0d90262832508c1d707921312507c2e7045928361a88463077a09041cd8a0b994212f2504c87b0d85281e1a48e9a940b200c66f4a038e56333200eca4f003928065258a0093ff291c4ff49f7947e27da4f5ca6713d5270e53189c2938329ac4e049bd94be26f24d8ca3b136126ae51989aa934b296c4d249a394ae268a4cfca37133d26265218988930f294c4c34985890232624c1ca2f130925265168982807700a401d4031945200c2188c01f12910b960168e4281170c44172404b8052012a024c0290091011e0478033008d005600a808a8027004c04540118022022a00eca9100392806546801c93ff2a2400e49f7950200724f5caa90039270e552801c93832ab400e49bd954200724d8ca7d003926ae53a801c934b2a7400e49a3953200724cfca7900392626542801c930f2a5400e498594e200724c1ca6f00390206040801c80ff01fc00e40418082007201fc03f003900ee01d801c806300c400e4949944e0072041c083003900f601e801c80af252402b400992920022459c949116501de4d8807690df26c4437488d93d62232438c9eb10e121b64f5886c92fb27ac4be48eb93d623aa484ca0b121121ae505886a91c3282c47048af941622ba453ca0b114d221650588848db7284436d4979942225e247eca1111f9229650888a491f7283c47d48e5941e2392455ca0f11552436506890c91b7283446d48a1941a2282055ca0d0155260650a89fe920b285448244e7942a139a465ca15119507de50a81f6830b28540c2495d942a269249bca15126d255e50c89a2861f255c18742e392ae0b8a44fc957113d06ce4ab81b29137255c44d489192ae224249ec957127922fe4ab88be8b4b26f42d248d9937a23624adc9bd135525664de899e920f27dc48348cd93ee2332416ca131059202650488089003281c400490f940a2002486ca011001242e50188008db7270436d490993861b6a2d2c9890b49160e4c08582920f261c2c149059306160a46ec9850b05139e4ac84e691b7256c27348d992ba139a187c90f061d233e486830e85c7242c17148cd92120b8a465c90505c5232648382e283ef23640fb48a191b607da44fc8dd03ed06ce46781b2830b23240c2489b919a061244cc8cb030902ae44f80aa912322840554077913601da446c89900ed015e44880569117222c02b4871911a015a004c871001121be437800890db21b4004486b90d600226d2c8131b493a6e3f98e9a996b20a465a49bb900626ea615c3bb185539de40885fe9b5f20546d74d5d8e7635726b2c80f1ac9376e4018dda99bf1cb466f4d4d877a353261dc8111875304601a8c10981700dc6054e57901e39da710c80f1c41387640a8e1c999b202c6664977904a25da43ac82510e938de3958e369aef1cbc6bb478190061e02612c041184903fe01a80fe83b302440ec40cf8046033a5e9c82517a50cee049833a842b009410a4217804a085a081c035020503f601a80fc849b00dc126424b806e092a127c037049d14b601c852c808f008402340cd80460332721c2e71cad0b9604c82e49b0f0f847214d3b8c56361a673c04119cd31f60178c7c8b771d0c69d409b8136))) (q (q (ReplayFast.packedGroup 6 0x174c412903110821e8c58d8bb714c2298c5708aa315be34dc5d881210b822e642df8b8d135b26b430d88a5904a211423c847710821ecc44688d708d207648098979114a34dc666834b19aa3aac02a8429041a0ddc067800502aa3ffc2ac89991ff7257432349ad869605c432f842b029e2f5c3218771135a0a8449e840a99ab11e423b888d11ae404c23488251ff622244db89b50cba22744ae86430bfa055476c4121963617045cc85bf078e046c5c68a81207e40f410683351f16247c48c8eab11ea33f42fe812119a940fe0e98eab018940f608d8a81104a21145518adf10821ecc8098a611112197435f89b7136a25bc4ae863f0aee1cf47b9503b846e21fa81cc0450a9140de0ec888d11ad40d61318726a06709741d550319ff205ca817c34b08463a64204902d926e2532815c5c117313d36022854b1e9a1532814c0390066152a739c34b1ce5409e2df8b648db73ebc00186daa03b1b3c366858117c122561a583730812101c06181ab112905ce0b98c3f16fe4074810c65b17314076412884510820d2c5cc8aa315be1b7e69b87b3202625e43108ec7136e26d44c7890d12ba176c31f84df0aee15620b9c1731fba2c6c80e86df16fd3f9e3c588368dbf0f1c412884508ee11e44208ccd0c6a0d2c311866701922edc5308aa315be34dc3d987ad17622f3444b88c31ece0de4214820d066a3e2c48f8919124223d449a8c6b0dbe102c46681590fb6000c7f346df8f460a843b8878b0dbe2e8a80ed01d16fd39ce2158e72a03b209442087a3108a11a423b8479199a18d41a58667176e29845518adf0c4234dc3d98bb1179a22344618f6711ae171c214820d03b22e3475583770186056476c85fd133224dc4c0840b1f9a0a848104eab924236843624c5d9ece2f320b9c82507f605cc7ee8eaa82e705cc7ee8b1b16fe0f1c412884510820d2c31180c9203a2a8c3d99013204e083462e502794c20f1c31180c9203a1afc4db898f1f9140961018374a0471e2c37f40c5869610ac0624fb986963ee2810c7710f162e8a80fc8fd11860d2c1088203056a3f24206898b02b227f400286daa03b024404786c7025622e44db501b84ea1c5a7ecc34b18aa32b47f08f8b06ea080c7ec5019808e152a0b9cfdd16fe188456f882510821e8c422846908ee11e41c48bb714c62b845518d370f662ec444988d102e6263c44e8fe11db2405e2e385fd171905ce1a58939136e1b040ec8171085605cc5eb840b05421dc280ac7b51df9404e23c847717993c2e1a88f0aa023075c25f4ab99572004400a80131361403e0d081d8a01b064c0a2500b834e02940ac500983621a345e650078d921cbc376491b841a3e2c16e891b050d4016009899ea007271c2a250018026270a7ffc09f0bf93ff64698ffb83b21b127fcc68f1fef16fc5c64ff58c5218b457b4ff3804600845e481269fe3171c5ba4fef821a05027f6cde91f163fae1018be09fd302942fe4fe7849e09fa7f2c0cb06ed3f8e1a58f8106e6030c0ac4fe18186177a7efc9d712153f763478fdb8b8e2e327eccfd10d261afa7e8c8931fa22f327ebc7ad165d3f563d38b309fa7031c0954fd1910e3e8c4334fcf92f22f327e6c6cf0d9a219a7e5c68f0bf93f267b38f529f8f247c4e38623008a140c2a64fc5990e14c46134fc391262f3444b886b110e3d9c7d14fc183fa0b227dfc86b034e23140ac4ed988f23b627dec5c7171d3eee28886fe9f73108c7c34fb78e7e28345d74fb596e6118c5a649939326177a7d9c9fd138a1ba27d8c8c5118e21ac43886651f453e861a5888910ce10a47d04faf912e22bc07e80c31f5b140c2f04fab811e024c14346df8bc227f436786c90dbe093c19a827e9f530c0c185827e9f4f137c4c04fa591262f344438f670a0a17727d1c4f90bb53e8605284089f3f0e7473c8ed701fd3e7627a86fe9f3711a45b74901943a24747c58f8106963ccc511887d143624dc23484231f0a12f420484071bd20dcc19681eb0186056455188c5118e21ac4808f8905693e6655e8ab11a762b327cbc5030dd53e565238bd71f193e4e3d68b6a986b056461a82b49f231eb47ab4f8f8f4e2e827c6c7a716d93e2e214820d1bd109ee3f0827b0fcd3e2636b890c9f0f032474c8cb106e53e1621181cf097d3e0e0798aea9f030d2c2158f7f81960dca7bec015002200fa7bdc75f0af61d9a7bcc97305053dde46188fd056a102c05081589eeb1e3c37f4f73808a15327b8c7850fc13dbe10886ea912b0c1c44a4f6d8f4e2f4a7b5c93d14453da632d86231ea631544da86be9ecf199c33288889ecb1eb45e94f63938e22ea7b0c98f0bb531761e38757819231747a9432989ca286c4ae8a23196a1b642a885530eae219c4318887179a10a4106832905c532162728c850d9e219c4698f5f83b21b0a7aec4f51eb71cfc37e4f598cca1afa7abcb690e7e2daa7aac6270d7d3d4e3118cf89ea30bfc4494f4f8ef21faa7a6c4db0a59372e3bd8dca9e971e9c3f04f4995ae2a6c5f44f479422285458283df16993d1636b89809e8708fc11d8bce9e83197435f4f3f8dfa1be417a822c9e7b0ce425e4f3b821a0eb279cc6bf0cba141a79bc33914213cd61208d1c9e67008c01283749e631854775ceeb14413cbe67485da9e5b1e9c5d84f2b9272269c794ccb5080d3c9e3d68f25997a35a2791c5e106ea) (ReplayFast.packedGroup 6 0x188439e8d690fd2199c19a8f5e9f8b2a1c56187b3111a235c2e38b651f5f18544b04f5f9ece3ff261acbcd111a3d9c46b8f5e921318d4412834b12121a543478f1308d2108c1e18339108612f43da87a7129e253448e89371f160dcc6f48409080e02840ba820318693c4e2e38b64921320941a58ccd108a210469b847908ee11a43d987ad16c62b0c5438893112e18842e388d1115e2d944b089b7131e227448685fd0bf203f427180031f5e24224b0c6c51ce60762062c82506960f1c0628a1d143e288c4c7891d1b8a21f47c58f33207a2d8c5618a871f92258434a8693179a1ed419789ad8e7a1fa24b0c0c9078e24744c7862306ea178427a821116d208041b984211ea6196437e8fe71eae3c245b640c5878e18d4412834b135a21146608843193a1a543d187b50f4e1eb4789891d12de3e2c0628f3312c2108c7dc8a271bd22dd45bd8b7904023de639f8fc492c32d8c5618a870c46224c443873d12c13c4e4128939129e40f45b18a4515862a1c3118873179a011439e89691e26247c4e38f459ee6152c27b852c9e2703241e3834b1f023e2c80f8374935b11e423b846916c629145618a870c461cf447d8693107e404c4d6873d0c4603241e389b713e61fa419a8f670d8e074c7ec888912da258247dc73d008a188c1e3882510821ecc80988fb135b24744b789ad12c313fc7b948fb8e7a26dc4f98d691ece0cd448d87ea914b20941a585d30b8223ec5538a6517361a244528b7108d2108c1e18845143a286c511891d126e21f46f483731f16101c204903d097a080c0a78155065a228a452c5c111f62e6c344812112c22c0c31683ef114a2874510889d1b42012c4558ef18c3617f43628ccf81d2333a452c1210b8223ec5cd89610d1229945718aa70ba620942df8b8f0c3622940b98e7312ae26ca4b0c68914ca2b8c55385d312c22874510891d12de22746d08627008a1cf47b9854b0b7e17142e184db171e27ac2fe81e701da3bc24b0c3c70d1229945718aa70ba62094422884108f211dc3d187b30f5a1cf44399013175a258c313804512c226b448f88f5138e152c7bc8506935b0f1c0628f8b1111258602286271e8226dc4b78f730a96140428c8c87174923ee0908961135a288c43e88fb1ab311a466cc4231e1923ee2e9885b143a24745108da1143e3714494882506960fec5b38a4515862bcc344862d11f63a8c59d83b9073a0e6c7898f8b046e2dac025873d19b208441388f5718e21fa266cc0e906960dd46f480b9013e10ac09e80cf039622a4361865d10e123ee316868913aa247442d83df103e1ca47a2804b0fd21f8447d8779017233646ac837699b31ca41ef821104e23d5c38b85230a322d940868cd89f231b244864f458c5a0f7c40f8ac51f22084402588fb017203741bb8f951ab3108441b86591ae61b0c6ac8b6491f705140a081cb021a1b1430d8b649147033c45188fb10c63d1415a49ad904a26b423488450b7e3ada4d6c12110b625842e9882516ce29145238ac515862a1c34488411a6e1e8c5b685bf135a2d927dec46910892586090885b06960f1c4b08a1d1442288c48e8da110fa3ccc0628f8b207a2d9c7de8a2310fa40f45b38689150e2b0c1e38a1d123a3e2c062834b1e6628846d08a1f1b8a25bc31380450e7a1b147a0854b0fd216fc0e68889065e2d9428f8bcc9f7b1a2442d8a8715861ecc3da86271e731b147a081cd17d125861e3885b12c220941a5884510863274344869515262b3c5b38423207a40bc3da894f111a247446380c506e602ec0ac4961878e216c2e9882508d22d9c5228ac3150e1a2442087a30f661eb48098b6b12c2189c022873d1f7a247c49088f5138e36842a58f391ef314641088f789f7b1cf402286270f5a2dac3d18689158629141e380c51f1622247a089b712de3dcc2a585010a323e4438f4d598396356261fc68f1f7924060258144915716fc5c7432990b62d2a090c12111562c6c19483b5078e24043478fdb187d403e37f8ff9941e1dd2480cb7f144236844808b991f43196c6b449018b8e2ef44804f698cce321606585de92032c045108da1143a22745c685fd01d2012c3178ccf0d890ca6455812116fe2b7c5518a61176e2c6c5108da11436257450e891d131e20941a58f81120230fc5cc865b1ed2260431f86430a9e05540a98329190a2ec45d1878b0eea283c37f84f50c42176a480c12111562edc7ee8b1b16fe0d2c7d0862116fe209458d86351202287448e8f811f162b7c5308a211b4222746b48f670d8a234c0ec81a1202d3e8650f8dc5143a24744c780c90c460dd410082111746178427a86fd0dfe1ca43bc878b1e962ec2455cff9024217048128b1b10be3fdc2548b990c3622aa0b9c65f02e5355e5d886cb174522ae4128a1b0696260456f8aa314c228846d08937143a22742fe85f909c6355c1dc8f411ce6147c36281a103b2234446988ab112603f423b80031f41355e50e889d0bfa28846d0891d1f16355c35f865d1112234c80786c4a04b2c6c5cc88250b7e287448e83c71f16031408d889d14360d2c5c68a810bfa26042fc80ed09c60f1c56f8aa314c228846d08a1d123a1afc32e86c5110e04748128862a07b11a4818c4231d313aae30d8e739ae605f43624d579442368450e891d069610ac7398d5706e533563be87e082e7053c321412182e6)) (q (ReplayFast.packedGroup 6 0x2eec7bb885b16e6108c1e1833912021aec5d38211144e1ce448f8cad1b8a23d44a6828704fe285450884c51e8e12f40218309169a2c140e581d51f8a1fac5c887850f0e222480446bb92022c7c42d8b7306720f0c2118ae7155629a451a891f123224846568dc519fa31ac4a68a15142213147a384bd169a2c140e581d5034a1ae435d846500963f1439e87eb17221a348048897115e23ec5c18fe117f603f427f85ff111214fc48d4a35920228d447d8a918c422e0a51acb1f10b62dcc1e184231bd2080c100834b06e602e47c5890115ce2aac53488fb17063e0451a80c3160a2a444a7894d1296263c4b789371de23ba45da878b0df620647db8b4d0096043431581409dd3263c1a5837301863e047c588291f123ba47f684ff0bb53bc65348ae715563ec475b8b910c6a1a4434681591de22ed43c586fb0dfe1ca439f84f51b7e2eba778c8291dd210242328fd095232c7c19c8ae7155629a426284bd1522069435c84650c562e4439e868d20123f444448867132213fc28d900292032c7c42d8b7306720f0c2118901174e08445138739123e32b447a894d04fe28547a384bd046e373c5a64de3910a222a480cb1f10b62dcc19c83c3084624045c18de3123e24646568dc519fa253450a8a11098a3d1c5a68b050396012c310873d0fd21e8c7e28b910bf214642918c87175d378e4808b830c422c7c42d8b730786108c6f4820106960dcc05c8901170628d458283391bc62ed43c586fb102e2064548804b12a605146d08e3e9bc72c7c1e18f8108460d2c1b98de9040608040618f8b067220a46f18ef11ebb26cc6b44ef195ce2aac5348ef113fa26dc368898f175e3d742ed4de390522c7c1e184231bd2080c1a58373018602e451a8b051f023e2c5738aab14d2199477488871fda252c36b8a91130218ac4cc8de3172124067dc890095232c7c5748a11098a3d1c58281cb15213ee62df861b1721240658f885b16e60ce41e18423120224646568cfd129a285450884c51e8e2d3458281cb0c5a207c025873f02862ebc074810d1722148c3004901963e216c5b983c3084637a410089011f713f662628fc990fa26fa7dcc5bf17221bec37f87290e7e13d45d78faf8a4617e47cec1070a89240642d8b7308460d2c58f83c306e602e42e9833915d229ac3bc87950f161e5c2df8bb500d62e440b88f9d129628442628f47160a072c31689009f3b108c1a583c306e633f47ff88291bd2080c19c8aab14d227f42fc86d70da214644368baf1152321c06787a31422375c3f34f77818a2ee27afc6bf034a1b1a7a2c57f0fc13c4e1008f9c9dd33ba436c89fc9de31afc774c665111627f476cc6d710d5378e4318ce58a3617e261fc09f01fd28d61e38cf092c33fc45bb48fb8b7e170475b48d78f7a14846f18ce491471ca440f427d913a180a090c601020f33f44b540c58242031458e8107161e09f4344868f11462c4a452c3c51f7109f642d8b0d08d220944228a211b4209f47d08b1284fb2c344128469108a288c43e903d0696108c50d8937080e102450e8a77146a18d413e88a38b8e2c4236dc1410286063c0f0427d913a2474211834b0c2a17e47f485fd121a138c0d381f510ce21ac45688c501fa0edc7f14107818a041c34485c11625041e2e980c502422c7442d8b0d08d229dc51a8825108a287450d8a211446247444e8da110fa40f4575862d0b822c4c0838b0907be012c77882798b7e2c42083c34b104a108c2348937081205540a78407076e35946f48373060a07bc16a88a2818b048445280c5170221740838b9b0d12196c61a865b0d122b8c5538278820f1b6c61f8a211b42287c6e28a1b126e287444e892909522994571834b11ae2c0c1f781070096188439e8d691eb21fa43628667066a072c4448ffd08f206842fe8b8f0c56050c086827d1695041e5818a6515c62a9c412834b0f461ecc3da87a7176623ec02586211ad23d643628667039640dc0d0819f0bfa10242068b8f08520a84315888f0eee050c481856b020e0ad40f389ea91f71ed43d98ae3154e11e444988d10b8e3ebc5c748d7943e371450e891d131e0d2c1e380c90c460dd410082110bc22e9427a86ff0dfa1de4394873f175a1eb43f046db987e1b6a36fc0451e891b6e2548a6515c62a9c412834b108a33344208d3708f211dc3d987ad179a223446b862111f6171c5c78961136e263c44e890d0bfa17e476c84e30db50316412834b10b6031436f846908460f0c19c84bd129e25344a5891d126e312c1b98de91f1610244228843193a05d410181ab0d121ed43d38a93159e3ddc5e646df96c62d9c344865b0dbe30d651089099b4235a236fc65b0d122a1c5618279904a0d2c42286df108103160628909144621f46ac8b6304f21a3c789427d87720e7213cca211b42287c6e28a1d113a25bc48e834b1ebe30d41da83b916763f24310873d1ad21fa43f0865904fa09e43bc88370a9a10847744fc995e62a1c56187b30f6a012c3108d690d8a199c0e59037034217f45b28fc5821a18ac0a14c35958629145108da1143e371450d8937143a2274494891d104a0d2c7c58f81186a188439e8d690d8a1f8432c8f670ef23ff441b819f0842102261acaf3150e2b0c52287b30f6a30d402586210d8a072c0d085fd073a2d9459d8d85821a18ac6c24f5f88f211dc7e28ac3148a) (ReplayFast.packedGroup 6 0x3b8c0ab5125a28229ac007800d001644b44119124a25b33e48a3800b001a003c8888a47147e4504535846f101e017c0f08cf914660d241db802b005204f4074839d125228748968844a28f28cc007800d0016450a8a2c2c5083d378e6f18046a283450489051438c56270a8a0c85514c544fe18c8770a27b0c8c252513b858a125420f51398596107289bc00f001a002c4e15135902a0d241db846d01f60e727f5c20d1fd53dfe403842f1efd44ce34d851f0bf144c60e5813c9a030edc2318d00a25f1e9c6f0512b8832262280eca2d1452007c2ed86eb203a1bb2894c02b0052002c0a08145224706dc08c50b18e86207a67cc00f001a002c4e1800f001a002c4f58a3f10aa29ac4079111148e28fc1db800b001e003467c801d0b7e292c40390b106923e1c217842d10aa29ac31180c903ae448c07780eb225244ac360912d8d124492895c807147e0d248888a47076e28b4514801f136e26cc4df898f123a24a4625887d06ea0e6c66884c303d20cc47e85129801e003400591278cb644962e38986a163444452390b1147d448e005800f001a33e400e85bf1496188c0649111148e075c51f8349076e049445a8bdb073a42c623790b099f344445238a3f0692003c006800b0c3a33e450085c1130e1a146d790b099f328fc079861d102a444452381d706920edc516801f100e032409288b7116a31546568bdb19fa33e41b9839d20e617f42ff86650cce10b40d85121801e003400589ea9f8f03244038fc680c7017c03190690b8219fa88fc39f223b2f6c4d950d38422434a88dc2650e4d44662eb8544a22f02840ab5115901e11f4077839ca2271a2441188450c8611840a38418928721c44a15111801e0034005910d1385443e28d8bcea21b002c006800f2217216c4f551098d9237da883c39d18f731ec1b9510589ba155a881c92f073d440607d85fca1ff2f6c1cf4c658e72319287ec43d082d43ee2268384a1f3216453150f7886e105a87ac7a50da231da879c4610d06214a7c2c4671f0911e641284791ce933463d98cd09cbf397c3f4417b898605ec25e50f1a1de12fc0be81790bbd43be0c1817f0bbd34b63bc8d2ca1db1e8c42450eb866239e43f14db18d3636c2874c6851ae5439e18582df17d143961628770a1c711bc1cd4db7904a36da870c5d706e9437e07481cb0275437661e8952a1b708445168a29003e407c8678c30a1b31b3436788629f8f08447e38374a1af0184014802d21ab0a6c14f83130685434e2818807209e0dd2868c33904fd3fbe01580291fdd433e36686cf17c1433619c8a14a197148c5e8c6d117a134e64038619019234e46a150c98c3236ba863c8231ac9431640a8bfea18705140a090c1836e078285fccf31b3635a285ec61503ae33e485dcce90d8142e628182111bb542de005800d001e42d642a89eaa16714d439350b190aa29aa857c50509fa2f82856c6151a862fdc7a950ab9f9212fa0ddc1bb03c142a63478eba99e720446794bd18f4a2f426d4c2131b51429e3c7878d00d542961f590a381be0e02850c8110bfe37666ec8714a13f20442918735008a1c5484ecced0a95426e12080f31022148c39a80451c3a26744d088f5117e24bc142812909660e8284cc5290a562f3a84bc45308aa01aa84ac92f1001424e30c8d06a1231064174841ea11f106420e831b1cf5423611486faa11738bc6dacca513e1319640286cb18ca36d2844c9c9123a1ba4843c7ff06e142164bb8d8d1c5d420e2498416a1033194373507f84521e3c3c6837f07060654035507d8d9e0d344864bdf84162f7a83dc80b1c6e210c11b8dcea0f30f4c1d541b1807222240d8507787c631a283ac6a90f9a214a0d8c59f03622f32839c39d06120e7a838c25b07ba0a6a837c0bb069e0dca616ceb318592f9e3688be6a0db1bcc37a8594a0d7004c00a803ca0d300ac01785f2a0cf187c5c64ce78b6a339a832c08f0a9907ae0f582d5056936c63d9851f1b61418e0949061917e268282fc155029e033a82ecc6b121d416e19884bca0b31b2c4864cf1878a33c282bc4691e79415639c8db4a0a71dbc828c4ef0b5a14d27f1c3c31fc536d61088db4a09f316c2f0504d913a350a825cdc50fc1412604987e888ef209423b90478f6a210a644c795191141167d5821115a5410e4e486e8a08313fc2a2503f8f1600b401786fea05f27c43f05025807200d42ff4fe58da22602215c34b08563f925f2cbe5110d407e28287851edd405e365877b0dcd3fb633085da9fc720942348f3d1e2a21127e2c3c316dd3cf62118f3c9f73186c6794f4d8c4e3d327dbc3350fd5047644e898f0bfa04742ef4fb18d762cdc59a8f4710b63ec4344868f1656171c5944fb1960e2c9419c8469104a2adc53d8845143a286c50f8a211446227449b8dc51b4221f47bb8aed1f620ed41de8b210e7a012c3f587e90ef21e8c3da87a70f662cc43b882a11f6e072c0e784b51f8a225c2038b29115e0d6430d80fd0bf93ede36184c10cb234b27d8c469104a2114511887d143e37145838339156e29ec51c84bd0986109c21281cf0e7a1fac3f487790f461ed43d387ad0f662cc45978bcd0ee222245078785165a1cfc37d4f778792075c2614f478d762cca778c2411c853ba63c387e2946b1b5411d8710923713ac2c28512920311a480846bb818a2c7c5738aab14d2)))) (q (q (q (ReplayFast.packedGroup 6 0x227462585fd20f603a423083aca0f7208c34b8844a0e31a142fe4131836a017c09881e103720eb2016c00f001a002c0168a0113860ed4007800d00161ac44d88fef13560f1488689fe80c7216c0314fef80be00ac014862d028a05040db806310b60782030cfef036900b61da802f14ae06d4007800d0016298c35889b120e2274c50d806114d600b44d583c7078a28dc4ff901d134a38dc3d6823720f60eac4128481131100b60308a6b20e2286c4cc8a63076a06d4007800d001643e4230802d0902290c4128cc1003a3fbe3158fee805b0034005800f076a1ac44d881b500be00ac0148a47078628dc887802ca1f30ed40da83ad01d204347e58a4e80c30034005800f076a298c35889b121f2291c1e183c5146e28cc80e89a5222206d402f802b0052126c01683a903c204ea016c061005200b418a8294a22300bc52b872d0d9206d41d683ab01d2043411b8a4f0a464282887c3a9027606e40f05071801a002c00783b514c61ac44d89071133e0f0c88589fea0e3298c1da800f001a002c838910b21ad3f2e4068fcaa0e300bc52b800f0016003480e89a50d9231546528803076a1ca42818c310d6226c481fc3690bc140760da8029005a3d6e3a190709e7b16dc3b74a5f8f921a944294315862a0d0a380c3d7021a331a017c00f001600345318f5b134a448481f8a5f005e00b43d2901d0e021de4887885b148e435c79e899ea21f00b4017901d0e021de4890903f14be003c005800d14c63d6c4d287a5036a0f741ec899f148e3cf639983391e7a1f8a80ec00d14c63d6c3a2800f0016267c3949121207e297c4d287a510b6291c19c87e91e7b0034005800f14c6443c4d883c31eb644442309121207e297c4d287a5036a27bc4fd8c4b10fa3cf44c4849314d640744058842a2530c7c1334f5b805e00b47ad5111805e00b437e9121207e297c007800b001a26948888a630e8a267c5238729036a44a440c83aaa2530ce411b87a510aa29ac68e912593a21fa2887c1b5005600b41e98382a16b099c1d9501d801e00340058821137a40fc4f54cf9861233e2808c1f103d20dc267cc2ff097928fe1aa8980922b0de448a41b5836a28fc531800b001e00344078269a16a29aa0dac1b5147628fc007800d001609a41a8898913d600ac01686ef88860e12134c1b5147644445238a3f0056003c006800b005a09a42318989070a110c4f542698dde09a2629c6191a851bbe0da8a3b076a1ac2134c1b514764444523802b001e0034005802d0dde24a44a782688ddf003c006800b13861bbc51f839d036a28ec8888a470056003c006800b005a0e0c1f483eb133e26ac079801d0b7e314c52580450c4a254c6d0894f12de22e40eb812b1ee6175c36346ef836a28ec8888a470056003c006800b005a09a65318383070a0fac2109011135506d68888a47147e4504535846f036a09a43778a2310fa450a377c1b519f228cc014802b147e0d248928a4f102a444452383b7228229ac2378269073a03a409e81cb226a44a43478a2d1452003c006801f0016342c42487ef104639e48a18987129e254c2e0891d1b42292c30a8a631c2a1b041f88bcd133e45347b34269836a454c8928a4f228229ac3479111148e28fc237881519f228cc02f802b0052003c006800b125a24a44ac894f143a342c41189870b82292c30a85fd01d2407409e41b5a24a293c8a08a6b0d1e44445238a3f08de205467c8a3306920edc5168a29005600a400f861304d2298c3168a4b100e06d4493892d1252315465689591b42253c50e90f10bfa44cc7ac9149109203a407d888902762f340e586ee836b28fc1a49125149e33e45199111148e09a48a08a6b22a611bc40a83b700be00ac014839d01d204ec0e581e1036a443c511887d2255443e888805f04d200ac67c8a33005228fc1a49125149e205452383b7228229ac237839d01d204ec0f081b5039603e41cd913514c618b452588070c26454c3478a2d1452003c006801f001621d442489891cf210648958421129e247444e8371226617e40f4910ea03b072c89681e084d3003c006800b138609a43099125149e4504535868f2222291c51f846f102a33e45198349076e00bc007800d001600b431683f1103a292c4cf880718a645541ce839b01f2090452d86fd14ae140c10887210f46212450e8a231392263c48e887d21e2453480e5155925a24a44ac8a1d19e617e44248a5b0a321e8c39242698c264494527914114d61a3c8888a47147e11bc40a8cf914660d241db800d046e0e6c496892912b2287442487a314c617e41f8881d0a321c7c1345153a2aa06e467c8a33005200ac0e19152a2ab44448928cf91466017c01580290016078408c9153827a04ec40d9136a2a30ce43f4514f903604ea8a1ca3f224a293c40a8cf914660d248888a47076e017c0158029073a03a48a1813ca29b10b41068370a297125420b5149885a0dc416c84bca28f227c21682b6a287072c0f081b9225b06d4895512599f228cc007800d0016450c892914114d544ae8888a47147e0edc007800d001612fc6808421225544968888cf91466449408585bf1496002c007800d005200ac09e85c7130e196c0e58807033a28fc1a48a47076e28a400f880f08de208c3448cf7143a286c511891d125224344ae887d1efe0e741cd81f30c7e190c68084e5014a) (ReplayFast.packedGroup 6 0x256c510513f8c3e3c3a67ac77b19e927de2e785cd13ed44de2c9819900d544b63f887ef0efa15443ae50879392247484386eca2570abc3b3512784b21c82772c8271dc9448655e8013002200544fb511196e22d7c7038b4aa21f009c01286ea8dc31b84843497388ea2f4c1cd87a312e5443606c80e102d9442630a8807019642d487ccce90bbd25f62ac897d118d2a7605a8a9c93572ac40098015002226aa877c349102a201488450e586920edc1cd50b78cca167a85ac1d50cce1b02853c3ab075e070c08a40e581620392843c7f1210d425e5a98cd916c941fe778881507360e7412080f315f93bc65c48b5310263bc2835c38301623832834c33717d130b626d85f88017002c61650398016425a80ec00b20d532260058c88a00f002c8534f7d801641fa794c00b1ef93ad60058eb48103002c0404aa180162a8203fc00b00fd00f6005803c8107002c041403f801600fa020c00b008129f60058a7c9c2f002c70b4beb80162faa706c00b1c1931be0058c6e97df002c5f74bf380162fca035c00b00d52f5e0058bd697db002c5f64f118332063420d4d778b22144a6a7c7a51e2131d641186971081318e2c2856c85df0bbc1a14be1831605aa5efc93712ba3ca2535c2e70591296e0058a5a94c706340b64a439486270a52dc7a30f5a29f44d24a4390aa290a52bc381070a0fa41174a43801600f401f8c3713ee260c5eb84550f261e2c3bc807f010200ec4e08a43094a27fc1a1846f14ae0e041bf8189045e325414e89890e521d0c41289a50f5a387a52bc9a307d60fa44d5899f06721ce47bb8a4f92a2292e6e287ea9487216c4e14a33899232524d8c69d08e621222cfc68f0d7d09a628284fd17bd06d62ff859f0bf9018e11f8fa90e210186107820517c100a62f08211005213f41ba836f0ffe0d3c87786e910d60b84445402f87aa1204719402984160d341ba401f87aa0ec2007c0f3024900360648a3a8017003c006800b138600a400f81b5001e003400586230c2a28cc00e83df00c100a600f800f001a002c50085bf149e00bc0148a62805f184c0318a628053184c0da861d14660f7c886401f836a003c006800b0052007c1348a32805b1f1c872401f836a00a4007800d001642d4005800f001a007c52d802d148626c447989c30016003c006802f14ae40744cf87391a9d28b60de8114936326dc005800f001a28b45008a430b82261c01491370b7e293c34281d71361291e34b8d369487002c007800d036a00a487c89fe945b03240178a57005a003c006800b145a267c51dc8050e76140c63190b6945b003c006800b036a28b4014401f805206d4007800d0016007c516c3dd1385017e34285f8803f002c007800d00be28042e08987003e293c3428cf30016003c006805f140217044c3801f149e1a140da8029226e0f7c4d5910f148e075c44e89b713631b0432c881b20d1017e007800b001a06d402f80288367054c23381b280bf09a4007800d001600a40da912700bd0cce199820f04fd017e007800b001a26ac00f8a4f133e443c523802d005e295c4d880c900be25b4514c72f0a46140c81c401f8b8e007a134c3df1385017e0178a57042220146528cad1aee401c1b7837505c210bc888401f803e003c006800b101609a4531401f801e0034005899f130e007c521802f14ae443c52386c9145200bc52b880500bd28a68958a3a80bf20ac0178a57144e0d2c4fe8918803f002c007800d130e00bc52b899f0e5e06d402f8461092629ac4058823225626c44028211003e30bc4e28c4b18e9007e006800b001e26c4411880b133e443c5238029005a06d489b83df0b7e26ac52580c9003e286c63a401f805e295c10888050d9228b400f8ca518aa32b44c090070bbe0dbc2bf84fd0cc610b451450b5a24e28ea02fc00b00be1c0c85a816d001e00344c3802f14ae00a40da912b13622014890892118d6298c1ef85bf1356292c0648f18a257002c007800d005206d4893c3d313854486007800d0016267c014802d005e295c0da8211226e0f7c2df89ab149603241b78421083144460178a57145a007c2bf84fd145328a4443510f805206d4007800d001643e61ec89c2a16b06d40068085022642d286dc1130765435e1338321227d434e2448114a16f084486987ff186100a6531800b001a003c8858028945328a400f834f069a218a014c00f001a002c01489c29fdf0c9c25e4a3781d212ba358c237053504c634b85fc805300a485b8a6a8057073c5f440298016003400786b1136200bc52b8fef1496200c0158029146e293c87c8a33221a04c440b813b21ae140c39b80e9133e3f2c4cc8ca518aa3dbc2f087870186436c0c085daa21b017c0158029218543e651b8a4f0d1e291c0eb86c51fde292c51b8a4f0d1e0034005800f0d6226c40178a571006291c85e866703ae032440681b5005a28b4514801f136e26cc4df898f1172312c43e812501d203c41d684611d32130c668842d06623e9251bc00f001a002c35889b1036a3fbc5258a47005a00bc52b8061135603240eb90f9136e26fc45c89d510fa049407483ad075e118411b84c31c6e0ce452d901d146d43e6523800f0016003403089ab03ae1b1c005800d001e3fbc8938a4a9fdf003c006800b148e44dc8a08a6b1fde26ac2df8a4f03ae1a3c2e089870d8a20340da89b71366)) (q (ReplayFast.packedGroup 6 0x16ec8e7402b95ca20e4254883500521e8c570880d1ba6474c56c85bb23a20f7c3d38add235a2ad419c87b50e721a3c1c486dd00f601e48ea802b0bfa03a464584a308863512015c0290f462b8441a91d11ba6474c56c8839101a16ec3d38add235a2b2455a83390f6a1ecc39c868f14da0234515899d113a37144db87eb0d8a42d485b878700554756564850314da025c04a807b00f228ac03e8ab91a820f0c108813b147603a406185fd1332267465288f50dda09fc3678fcd11ce093a8d6cd9f1f6246b456051d38f5a00a28e8c61b0712189c7cc51cf8f5a2b628e6c2dd05c213128e3c5810d8d46e634986c480532b8441a8029237200a43958ad8a37316ec39d8ab49bcf2b84396873b15b216ec55a4029906a0e2403d807900fa00a43f6880d15c22b347cc86270b7e2b248e485c7136e2b444c7865b1a7900a60148ae09a8f1b2438840299bce11a4560883508c20e2436e8a6d011a01ec03c8a2b00fa351c56488032372287451089c9131e247444e8da123921a3c30a8fcb01d2322c1d68ab9076a0f7c1ee8ab1156a42f40648665005146e603d807900fa473456691b90b8e471a8e6c83900f601e402d807d0d1e2104572882310422b4456e91a5058e107c8b4865518461f642dd8261239708d40ff51c9959a3e640eb91c89a8f16fc6a351c795a245fe34488409a8f20d403c85c10b8a170c6a38983083e07f41d583b307be04526f3cde715b2471c566868f22fe21228e3cae1106a0e242fa8f9903ae471c5108da1239301ec03c807d0b8e16fc5688ac90d12188c32d86c0a37301ec03c807d2371471e03d807900fa46e44214de7906a379c55a85bb15c1379e6f38ae49a8b016c02c837f045e07e416383af1a8a03a42e085c715922b347e5c6151f9537d60fc822e9bcf379c5708a2310fa287c6e28df500f601e403e91c71582472421084431e1a2ae28e4c8370ef238ba8e3c83500f201ec41c84a907f6128c13791c71bce2874511887d113a0e2464580e906723ddc7cc868f0c3617f28e3c07b00f201f455c91c5900a3ec26f3c07b00f201f4421884910461a3c6f38ad0906b20d457051bb8f0e221a8d3c3bd101e11bc364872f04821c444ed89d7125e287c87187fd108520d68dd8abd106a2ad41de880f08de1cec8d387ef1ba6210c5588a2303ae21f419c84c2a34f46ec41a8ab50672469c8e1cdc712a1469e41a8ab5067246ec5728df5157a0ef4407846f14da02340bd84c3097a073c21088370ef21f8c8d389f313de1fec3fe8825139224a462586e921c633441078211047a10cc4a08bcca37720d455a87392375374e40188051ba62b228ddcae5157a20d455a83bd2376288c43e8a1f1b8a37d42378339237b46043f551bb957a01ec03c807d144a2b448de87fb237546f603c807b00fa2af45128ad115ca1e8c41c84a9094a1e9c56e91c3237a209456091c522d1470e55e8835156a203c03d883900f201f455c88051f62084456091c30ee2471616391a4a3872ad439c83390ef21ba48e0cca5237f27c43f551bd80f201ec03e8a2515a246ee6858de6a36f1e9c8d3ce911c5d46962e785cd130545d614f829d03f208ca512c689144914de2778536906b2b8425488390132025c04a807b00b601f441a91751592200c8d291b715620fc43158145234e314442e87290e862b643ec87ad0d9245ec3bc877b15ba1dc441b837d08863f0414a51b7a34a45d45648abd00f601e403e91bb0d1246da8ddc1d70c463a2403d807900fa33dc8dcc823236f171c56851a5a2ea2b2455e8acd0d1e18548d2918b156146d644e8a1d1a1546968ba8ac9159a1854347880304de2af4407846f011a28ac08d87370a0646d44c589b313de25ac8d285db0d8a15348c480470f0e3d9c44151b58d1e312c67e884919e617e43d18ad90a321d0c38f51a58c2a1a3c536808d131626cc4f7894b12d643c436290b70a9a15140e780470a3e22048d288930f6a1fa28bacabd0b7e2b3430d91b5156218b41f89174a36b1a3c8c5c80f08de075c1df918b236726cc36251b186162f328d7c69719e546b603e805d0b8217142e1856d1846260a284c50d0a1146ae2918e76a35321140d685fca34f025c04a8059028a050c05680e6a34b29b40468a2b23470cc483451a1894a07f420f519f81e21a742fe519d87aa38ca8cdc2230709466639e8c79808a0f2463c519789ea1be24c6c4f5131946561008c2e97ff11bc5ff519385921dda5e2c7411789464619c84c4a31f0dec37e84ed184d463639886d1227d462e6258bdb108a1ff45ff518989721faa8c3c383015a38328c2c65b15a1460e16e84bca3031de43ee8837084212f2146c3b3051a0eb28bfca1d113a3ee28bec1d71b4533d6401873719e945ee28187e11b6a1b9a8bcced320f545de72a8264a2eb025c04a807922e145ce67e9132a2e305140a180ad02310a6612a8298a2df1bb43ff83749c77026404b8e3aa2db12048b6818917a945b61e68380a2d711445eb51698886105a8b3c77b0eb9459659c8b611e6a2d6a894c3af22520eb28b1c80b1bc1458600c80e2a2bf118c1a88a15205b40b4203515d858e1dd28abc38306fe06548ab515b86fe10fe21f844100d545661c1837f0df61bf40ca859122af0bdc03549ed90e627b2180c301208d45563a18c50a2a733f42fc4d498c3235228a1c6432283) (ReplayFast.packedGroup 6 0x35fe1e1914c9acf201483e4d4d8e72407a698c8051b51349e4038f5282e720ac0b94cfb8c423d6267ac6d11a4d333639890ca99731b2c67a4c138f6e458a574c80d20f504c6406813095cb201c7f04ae1900e3e0256ec8251999289e4028a2695b320947164ad58f861c9a566c3191f8114de2d6853694d707ec5354ac98052004c0088015134927fe0148013002200544ff4a2d816628b2562c029002200540098a7c957b2c6c12d8baa956b0f7c1ed8b1a956300a465c4a3780263ca24c1cb8117763f2c5c7481d845a1bfa35dc8bf132916ee3fd884084770f3424583aa813311d47214097802e088c7064095917223cc0948a37050501761db8d7e80b702e42ee405988de0904872402b89da16fc288402980522b5402e8d3100b600ac42f80590e7e1bec2df809680b301746988ae900b213d456c87310b7e2b3403ec61b00f7202c3478fae80bb016402e809480b72b8402e8059012a2b9403d807d00b601743cf88550fae2b743bc805900522b5428685bf159a14d411d8c8718250256276851080f332ec2cf402b80562b8202ccae100522b5402c86f900b60174572879f15ba1de437e8095159a16fc03c8ad90e62026455a885515d23d2c8ea89f304461aea04ccacd00522b5410e91d480f3025456685bf1592016c02e802915aa016437c8ae50f3e1bf4100807b00f201f45628ab919f616ec04c881d157a14c44c1885515d21f5c3908289103e2b744078349100e01ec03c807d0c562ac406483bb06ea24646258d370d12173c5684cfb80b601740148ad50df22b943cf86fd00f601f479f81f91b7a1c82562c05b00ba00a456a80590df22b943cf87790dfa080404a8acd1b72216c55a8ac50e7a0ce43f589f311e628ac5588a6d8c5633ea515c04507920a1a04ac0590bea025456c802915aa2b8402d805d0df22b943cf807d103a13c429a481d80522b5403d807d1b7a321a11dcae9101a1e9c6c78d44812f01f42e285c30a6a260c0fc8722812b01640148ad50df21de45728add011b1cc43d28d8b219501660148ad50e5208ec566861b15c21d1439f8ab515b220442918059011a1bfc11180950bf20254291861b00f601e403e899d113a271c4db854b1ae601145588d9f234a461204ac07b00f201f434291a515a1023602d805d0ef22b9456e879f2196216c4ea8ac513e637b202ccae10e5208ec566802915aa1d1455a873f15b23534574805b00ba016437f8ae510aa1e7a02cc72900522b543a28ab50e7e2b6429188110c3629b4046805b14561bcc507822d03f201646198cfd219617e42ff8add0d1a1a4407487710f461c3c38b86d304823d0c55e80ed1ace0eba02cc61b00522b5439f8ad90a461ca43a28ab500fa01ec03c86f300b608b400b8a0f1022025c04a805912d6152c0228ab11c7627644ac85f90bfe1a140748ad10b82039c09d881d027938ee30d852312d6152c4f7881121962b743b887a320361fa26a6c5231022186c0468a2b0d1e1eb48a989b313de25ac73986c50fd21f842a5854506720cd42bf804504ea222438b8ffd13ae068c50f88489a8b1a3c69b4ae580522b543c58ae49a83124c1d54d3b8c02345e61c8cc0906b04341e883ae84771ca40148ad500b62b843a2873f156a2b6411d89f3106a00ac56283391bda1fa43bc87a30f4a2fcc37f8add03f61dc241ac83515692b063d88c5c906b00a456a802b158a37b43bc86ff0446475211dcae100522b543a28ab504762b041de883495832ad42fa8f99079220d211dc72915c200a456a87450e7e17d42df86bb13aa25bc49488f31172263c564862115b22ad45608abd1f320f4c69d80451ee613fc27b8cc70402088c143828322520cd411d80e91a2e049a663ce0d230e005c8944ac18b7e2b240148ad50e8a2ad45608ab1008a353441a4ac180522b543a28ab50e7e2b6412088130c421ca404b809507d618ac0a28143017203a41cf83a10fe61ffc1a884610e2a1784560853f1c76353456246bb925222e45648ad9156a17d404b809500f601e403e8ab91a8a1aec1a488130482473c1cf8ab101d218ac6a0813c8d772ad403e807b00f22ae46a288070c422af47cc80c9188601140eb8127158a03a442c83d9198e2ba4560880b0d7535161dc8d449e971cf47a551f39caa0eaa8f8c0c907760dca8f7c0df05330f9c1c1409980522b543a08099012a087414c51ed845247ae1f0837ea3d314d460f51e788de4392638c23718e1479688189daa39f204c12083490c4e0114479892912de0a14141839f1ee6152c197820309b614848e74029805234c457451e383f608ba4a1c443106d10ce4a18432a3c338e402351df858e1dc28eec0df0709476e62a85daa3b3094c1d54d2388c6348a730c047018639828ebc01703f238328eac5cb0b92260a8e9c349073d47464ae863ea30b461456451cf94da023451580ef01d62f3a4f6c6cf03d21ba23e0c9ed0f8100a60148ae0a393199c44351ad8f661fa2289c5f30b86144a6f3cd5f109135161e38f98805300a441acac50057216c5724029906a00a45708d4500562b3455a85bf159220d41c48ae100563e646f391d10a063dcc41a838915c200ac4e389b9239100ae41a8ae123a21a3c0158ab1235a374c55a51ad95c200a46a288349ba71cec02283c903ae0ce436289b7137223cc4b78dc5050e3dcc37287ea9a8b))) (q (q (ReplayFast.packedGroup 6 0x18bc0a0527f8926214a46fc1e9060a0b5446f527d997a1b0a93dc80d1bed49e61898340a4ef036c1c044498896112403548df849a237c10b5275925224343698da4a4e71ddc5098acc934b17342e789a4a4e312f465883709cff111473f526f879e455a936c829104e2d52935d0a704a600fa933c65b0a06497e7979162a4bb07fc1bf82e985d20b326eac7b71baa34727fac5bf1fea11a492e8b649feb16fc7fa8b8ea0af1e3439f8c870e4247e40fe87769feb16fc92f8b65107217045c2882b171a415c3098ff51d6e425e0eb8e891089415e82b85bf24be2d9441c85c1170a20ac1fd8b8d103e3adc4228a1d1446272443e926716520d2c84b8b110e8a1d0c5c38b89100a3e42933c5bf171a207c39485c50b8600742e08b8524ce2bdc85280df207220cc41883830be608040fd822309ea16145c387750dd61dec5c552678236499c59f90a704a6498c5885267877e499c4808b11084249a610d837ea0af16fc92f8b65171a17045c2905716520fac1e983e915ee2cfc5889267944a4996511887d24c70ce47bb526192023c5451250578b7e497c5b285c1171a108c1da8839170a20ac75b8845144621f482b890116220fc457b4f038e423c0c391525f8b7e49765c6925b90b62e3a92cc7790fc1495e11186fea4ab0b0c0095253843e114c1c2525183fa0b340448eaf2165493e13082530e953ac6927845308aa3ac2927c385249217ac6448836a49b1074925c1bf02d949260708384a48f10ec21c806aa48b1bfc28785e9248720dc920c447088a01aa91fc55117d13ac60358c891d6148f6611877117da0bdc2c487a09af30dfc6bc8384a4771f3442985b30e4d48e624083aaa3070b848c15237877a0d4c11c8df2a46b05b403581bf088a0aec20b52338a0615128b5c415240500a6014916aa26f00a489b51578052455a8adc02922b545660149158a07300a481c4c8980523222803c029200d3df60148f7c9f2b00a47ca4eb580523ad2009c029002500460148010802b00a400a4e178052385a5f5c02917d531be0148c6e97df00a45f74c2580523092024c029009130760148c1c80d700a40354bd780522f5a5f6c02917d948c620e841714c706fc531522f97362ba45dd522d805228dc008801500260104392522b8d0a33ca914c1912145002e1e880df0015489e03380e294331fe43f68a18a44b062c0b6522387b63cea910c3c520dd487e17a8384a00300a400a90009bfb00a435286a71bf948760148229211a1bf42c89156a4371fcc3f6846f0739386e3f887ed0fde1eb43988e1a887f00a421f400b8052428c1c1800b05e648660cc845ca42f036c1f18380a13300a45eb8770a00b00a42238445082201ac5f785650cad3a060148015200924fe01483af0e46426439044ab892a105c18e8852835b071c740406387720904409872f0d92201410886ed138a273c6198bdb11f2248c6a3871507360e7c031827f06e20dd42d081ad05b612ac0bf8893127d485619082649f3b3e742ff5213901621246af8d469bcf202c3d68de71c6d48462378848a41f4824906c5cf0b9a27aa905c7fd0d1e36ba904cbbb10462e6a903c7750ede0c741644ee9866e3ba2902c615217d480e18d82c8a40327644ac91ff8c361a3c67951fd8d1e36ca8fdc2410e6a1c528fcc5ad09de15b22b3c01b0ace0b2a448c7430e41052e44488670182052c44851f782220eca8fac21d1d5d475600c8114a39f1f3c42950f5837a43d28d2c6951799467e0b0841c91bf239446f45018a021512503c8871116224c4708a0721d5445e322863f0356445a8c6c2a10ebd46161318720a2f711d44c08a1b109545be3db91a6a2cf2c8c1a88b20a2c7185434286be9a370edc68d515396ae0844585514d876e0f0c584514783861272899c0650d0143d6059816aa1df1cdc28186210a89407601480112039438e364872b0e1d360e7ef8d82a177188c0eb90bb1a4d432e12b83aa9c3303241e28e18a17b0edc1a486150e561b24877880112162604856852b0a52248c4eb899908c611ac23685fd112e01dc07c8c1110d6240c6a3820b0f4a451c1b850ad8c2a37dc400852b0a5224bc6d250a98c2a1cac29185031f3a33ca84fc3b70c2a0d2407980c903ae4314492812498f731ec862509b8052004c00a801113d542660e18c1ca1130c8451bc029146d25ce1a88972a0fb200c84c50558e66422281bc26f20f93f1e1e38fc69ffb187c81b4f0989523ff2062c35b018936f64058f0897ff0efc5ff4d39869234e2698c3bb1b791e0e3c18d3099eb201482a47d3901633d23e8c029031201aa33ec7d101121f4a33cc67900ce19f24b9c80f12e51b7e31286dea1331cdc8bd5089902643d283ec8391f61265e30e8996a0f720148b74fc78e763f1a030c02500c109a601282689f7320447dc5037877a426a80fc8072179406e01c90989ffb2034854411d8c3204723abc8070ead031641c80c49fc3200c69e4f0990423c227a1c0371e853a864128ea09f831e948c64fbd9022454a7d7c80323b52ffe4068bfe945318645144f99900a42227c0c61f213d3d4e40390ac9a730eec69c48a5900e22927a4c091206d3ca652c8f489d770fec75d4e2b904a38aa6a2c80d1a8939ce36591669c7720348cf4d6d900e35b2716c8251f7937ce40790e29b7b20546f94da98c3638526cfc80d2265) (ReplayFast.packedGroup 6 0x4e7c99c93baa7ab11849d753d397662d2c5d68f3516394f465c08807166945965ac916516154f3e9b78bb8a79b1cfc9e5c5c726494f262de85b8a78f1f5c5624f479e8e2d729e2c5cf13854f069e08b5ea7872d7c5dd93c1818a2cd27eacfd5166d4efe2c284eb0a214ef63d68b58a77706ec9064ef1967e3bc458853b988920e129cfd3a903764e7c9bb84a2a76f2d74599834b08114ed65af8b8117762cd440380c4a7672ed45c88d4f175d4ec68c383aea75f2ee45d88b8d1756304c29193ad9abe1f4a7f9cff314614e7e2e08851273d4eae5b28ccd16d54ea60438df926ad4e9e1a5842308114e964038fb0a7472eec4058baca73f06ec9cf85cd0b9e4ddc03f849ca743022424e539f8376126c2e685cf2736195c0b580670a214e262e09388a73b0894996539b9bf213ac0415153a2a62c8a9cccbbb101a2e3a653cca71ee54e5e5d2880516694e562748534a727273461e8b8d1b7e2eaa9c8c3e70701446e3a1911aa71f00f4894538d84822f9a9c5cb49076e2dba9c4c5cd0a294e1e2e685cf01054e164018ba2a7074e0c412882116b54e0e5b0882917694dfe9bf8bb8a7032eac4058bb8a69f02bc9a7537f901a2e329becb5f10522eca9bdc35120a94de60598115269e05129bbc5cd0b9e020222ec06700d211729bad35d169a204c5d741bb8b8206ea304c6090a694dce19c8b68a6e320143765367a6ce2e929b7c80f16914db618f936b858207fa9b4c495092e004a9b3c77b17654d9658a8b9f17422d0c6098d5f1e694d565be8b3d16c62de45bd916f161d06ee0dd9354a6c720945af5361908a210c3d692f8a6bf0c8c18d8770a6634cc45dd535d9016203c5a2535b974a200c5c053599612498c57753558036145428886f50b0a4d549abc1c7037e195a9aac01315620c6c0ff535389361264009535196be47165d291c516694d3e0c4816aa6972cbc5948b3724024d2a9a6c61b1719347e98b8b911a3e2eba0ddc5c103754d2e5978b29199a2cc20ddc01b037615742885349962e2d645b58cd9165d4d060a08143031e039a99ec6d10e214cee5ac8b6b165e40c457e5309a6762e32981cb7d0da22dea34fc48b10c106ee98186f503760224043801b002e4cf425384a326824c247dd806702d6195c34f85b70ede216c992533f96fa37545bd530983764c0c0438089267a129c37a93090b6e1dbc99f534798de20da9a2c44926870f341bf533f80361444927933ea613021c00b865702d6062c98453418dea022400d8e8d04c2144499fc1ff00d20b3299ed3030dea06ec043801b002e4cdc0b580671f754cee4088baaa673131c41b53378d4a195a99acba1170e2e7c999c5230fa54c5e98b931f17214cc64108bb2a65f0f8c85141bb8b8206ea934c3e924d14cb61f4837ea64f2e945538ae3175a2c745a58b3500c70d24031530d97761a3c5c752fd8d1e2e1a97cc68f171106ee98692fd0036005c230872926061bd439f87450a224be402580670b0a1a0c34f915d264e216c4a188370376039c2078817103205140ff823726524c8498f87ad109228744ea8d1d0e2e4cae2918b8aa6434c845c85329975e2dac5c48b1717522bf49328d44a64f1cfc992cbbb171e2ecc5d69323a4023332990cbb5175e3f04582531f9016388a98eccdb1a894c6e6a98ba10da22e7a98ccb830c2a2e4298bc8111c454c568ae867d0b714be62e386f525fa006c28892f90b0a457432b867d082a1c6c0ff53138d1e2e32988c33f05f14c3e66d86e6a61b4bf45db930b906e10f442f5309906e2eda983c37f070a0f9c071530592862eda97ec0890036124c35292fd176e4c1437a873f0e8a09ac2e081ff0a2210542c28656a60b1704981c01b0a294c0698086150c3a2bd2980cb750c462bda97fd2ff102a204c5c452ff967e20445a252fda5f6157492152fb8cae104441b52f98dea006c28885850b16195c2dc84150a721c740ff52f7969220545c652f58b821452979c44700d54bc6605839aa5df0044800519f887e467a976c1c3037a107a975c1bd01660462974c77b0d964202973c1451d3e012a972c22907c20e1a971c9df13a53f4e0098fd29b071b446c151db8a06476a432c80310c94b86035844924ed4b7e2c3915ca5bb1f0c42952db84aa4aca96cc71f0e4e1d0413252d78e824b5610e8c26a5a713d46dc498d9b8a271c3f0898d0a894b4611283869bc707540eb8de2a59f251c23f52cd8e821c8277ac14f1de94b2e18f82649a7b1fb469e52c78fee1fb496352c981ba20c40cd52c784221ba2845ccf50ef6422a962cb1d25873264581460f84c60ecc958860f1d594b0648e88c8a57f196c69352bd821a0f5c1d8425784ae0ec295dc3db093604241d852b98a62010295bc11325094ac686d83b323ee4a14958803ca1b7126c86d52b5a1121c8a959c7410e454ac62988726a55f0f5464052ad890210627e9c011002a27020e8c1d11fa54aae2448ab1079a121c80e83aea553172c2e489c0a54f1f1c3e2901ca54b238444552a38226126c64f85c90b9601fa950c56b240d4a7e8c68416a53b0f3c719529b802a0044009801ca5330f3c64052978cb2346294ac29d05360bb41a152938f92214a948c3cf21954a3e70680e3251b0194117434185da0d02945c5a70a694a261118382a50f098c24c83aaa50b1f343e7901ca507012c0a152818096)) (q (ReplayFast.packedGroup 6 0x194c20f4eaf97122c445b28b8b22de2cfa22dc1650376116c2e789430e521bd4982873f0e8a3eec03393db1d5e51f49e54eaf928613d42e39481241a297c0ff94831d5d297e20982c114be4cdca3f4eaf84d607f4757841f0ca6214aa41d485191603a4a415485975a20445c75483a8e22eb45c785231f3952062e7915d13d54dae9b58012a8ff1a9c009547da2ba020c9cd547b93aa4f8a9cdc76f28721f62982d30502c9116e2c2845b087e1bd420b841927ae05a43e882bf05764e6a0b2c5c102c950f67d8946316ae2c2c5918b4f0f4e422a9e6d33902292a960448aa4a2cb1eb48d350f584c60eaa683d43d225105960b2851488bb11741bf41658b8205920b5cb0919b22cea0b2d3cd02ca1d1439f86f51a0e06ec27a87291f7631f49df806700d2216c0b588371032108422b85c7070651c498b80b921ea4cfca3d8b5922ca48045a9547ba80a38ac50e8a2310fa101458b8b6b219a2d12202c96f13aa10143e98d1d12de5134120852316214cfe5b08baf163e2dcc5068b4ca1eb4c5c9c18c8b20f203a487a82370cae1a0c9d99405267e210450e898f113a27542f085fd0fe21c445c453cd8b824f32a3ccb071ad62c82a3bcb07164a382c59053cd82ca1cfc6838c7d02d64f3297ac5cf27b5341e0b294771a0e1cfc97a547790aa0592a3acb9f162e2dac5138b2e9a0f1704683547396d6118c5a24d078a2a059442c8d06a8e3186c3108b74a7bb26444e38dbe9a0f171c5c78b5f1a0e20445d64d0782ca1bd47dd85c7171e186c3a285cf28e24f740b286f51f7606ec2e794710b8e1ca45d684f527a22e3c6df852312da3e7462a80e91a0e0f7c1d6547180ce4f6c42c845ca7b70e141bf83eb01c505969ed8164a7d3114c9f4546f97724d345c69429198230e4679546b8f5a36da705c2411c1536fe5d68dbf171d43fe87f898aa00301fc80053e98b9e4fa20b2d2f502ca2edc41b946b0e82217c9a3844d0a1e2d745bf8b33100e3ec42e3937ea8db3c546db546b82ca17045dc84f516fe18845d5872900f63f6a7cdc5c71f3551a64128e2d1f262102a07cdb716494f4e9e98d5f281d519642294652811519e51b901d076151963db945e9d433a8469b8b5aa8c72d6c0628b30816702cc01e5461987a27e27dacfb516c13e6e5ae8f9b275d517e5ac846916d54ce60e29338a8bb11bc5a75339837a195a692cd251b6e2d7a79ec5691e794cae3478b52a54b0f3c1bf416ba77e144499c876f0eea50e4033801702d6021c3ec440597524cac2a24165976e20dc0dd87290b82171c2e78bbd02ca10145f08a5f0d061a94426939528822ec45d58d4f171949465c48d4315f937e682a8aea94bf214c6fc8656880b17040dd8a5f2549059697a8bb70b8e17045de88370842215c0dd84f50e521a9c92892dd277e1dd432b82a1028e05945ae8bab171a2dbc5a483510a46118c2a28405126a25aaa2dc7e905ba1f82a2ccaf5161e3cdc5b15457971a2dfc30c8b00a8ab2dac8c88b16a8a74d345d58b8d0a4634466888716a4a31a9c04280870dea17042e385cf10a601fc3ea871b0a2207fc0349250a89b513459f545187ea04ea778cb53167e2d942318ef0a89f33cc5a2544d9b7e2d12a25c25d076551265bd8fb916e9511e7579376a54b4efc99c9439002508569528214a87750ec59e54458fc64dce9b98b14a8870d445a45441958a3ab453e543f849203e480d543d815a00f2a1dc46316c505ae0b592550b6e195aa1cc76f063a1dd2a1bcb5717a62d0a3b9c7cb0ee5341e5c08b351a0e2c0aa1ac0850fb10ae63e582b90ee150ce112837ea8634e2c5994df98b6237e2a17c937080950b65d18805166550ae5a7846f167150a69898bb8a84f3dac2035425a4aa1dc2a11c2bd0ee905960de8165076607f403f4d2596e62d949b18d24a8434d3c1c25167971e33cc5d64e019c02459aa0fc3b307560f4454e541d97165024660541b875a0eac01e825d2039506623a8b3ca82f14a42fc54159abe212aa09cb010c462dfaa08cb5f08ea2d2a891c14514a6448c0a0540f96be2eb45d98b4b0f6e2f4aa06cb5708d22da2a05cb5f08d22dc2a04cb5b08d22db2a03c2111669500ea0194058f5a1e9c5d454039b92210a89cc48f2271405e5bf938525f62e8c80b8bb0a8030afc3ba53ff971e2cd45a58d3116053a2e35287c91d154ff69af82bf27f71dc43ba85690fb14fe615d89c2a7d72cdc59793eb16514fde324876f0b6e1f629edd3db18f94fd69b18bbaa7e73d5457a53a596c22e0c9d28b36a7e32e0c59b8b7321762c120ddc5cd03754fbe5a88b83018a2c9a9f6cb7517062dec9f5c5231c354fa61c2837f07a2038a0ccc19703320e120ddc5c103754f9e1e78382a7cb2d4c0798af0a7c72ecc5c78ccd175906ee63e81baa7c30f441c153df96be4f765b88b3508464ea29edc66d176d4eee21093a996be2d2c5b88bad141a2c7297dc9cd18d6176c5bf41bba5f64ea40dd93bb27b33f9c2228447081e01ac2c28774a7af10fc1c241bb8b824ea497d81bb08b64d5c2e793d727b21dbc2db801513d61dd42078836a7b30c8c5e58080a7af195c20a8774a753170497d81bb0b9a4ce29c4c5cf00fd4ce69df851100d2481a97dc1bb27124ea499c9377277620dc2228447087a01ac2c2850b0b9e4bec01f803d10a212941d7881927894e7e6af8c12a673) (q (ReplayFast.packedGroup 6 0x2e1aaa5cb5919e62d4aaa4cb7b29722dd2aa3c1d7001d551624a8eb50101550e5ed83a0aa83275c6e287b11a8e0bfc3f14f5f8f623d7c5e64269818609a27cdcf9b0e8d25564aa8c12aa7f391c50e953d931e349aa9dc6c9185e09a43734f05904a3c14a9cc8251dcd54de2b29240aa6b171c935553393be39caa97d52f106d54c622189432a5f4e44a96c0db17ad49ae2e685cf24d554ae16381fea8d72dc4a358b5eaa53063c0c88380aa4f08bc0fd9510aa4b0c6c20c5523869627f2a90c54f0cad337e36489c9113a27544868cdf187638ec68e835909fa3d0a8c6c9dd231934d669a8656aa3f27744e2551d802e038a723c8211c8d546e5918e2d164954660478acb0a46152aa8bc3e716014a8600d92a08433086415e82f8aa2b011c2a655138aca4572a88d19f2a1f15943ba519fa33e01aaa86c7bd0a561c3aa85c0910126130a740c0111d014bcea818e7f25e5542681c8836aa07106420b81612a05541e11f87bf1a8d54162c086e6a2db1124240916d082e540e15f806aaa0300e401b8714a9ff15942ca51e385ce478aa7ecf67220b0754363459b8b364412a7dc0e9075d533e95583ac9f373e6c5dc53af8aca4d1a989d3af299d3e6e5db94e527024c4c7cd878b0b9a1bfca7d821d278953ee5ae878b10be53ec7d88b33141e201c3ba8b7f0aca19b49a354fb889a533e1158bef1fcd4ebe179878b044640e42b292069f374c4c3948635270650149d7838917562d745d886d11f3612a43a5826f29f6287450d8a1f13aa277c6e294cf1a3a33543f4945b0a3a148417f833b1222239428b824b0aae0ac43b354fba7064e0467685c728513e6e9898f9aa81f2fbc41b53d5a81e2c8a9d7d3130e522d745a484750b8e4eba989cbb72626322422381610f161ca42e393d4a9f3278c50f54f7a8ca36dc3478b649f371ca47cd54f581da406aa79c2291efa1bfaa78c105007953be379878d22ad53b606d8386a7f71b4c387425da1ae53a412e93fa980b1de46025019910a40620d2c1af034953ae461900aa9d307f486b41a5834a04a2a73c5c116fd53963788164a55b491c95654e3908a21043d69452a9c310e41758416a7ab4f5420c53cba7962ee2a5bc523171d4c4e0b28bb726261bfc2e694b717de3f9c223806b0aca173ca3e54b785e64ff4a5b8fe6a9bf283c3b854dd8b9a4f129b5c491091e004a989cbb927021ca45d58bb10f6e20842e39313171a4dac4204f3584823cd41a48c0d1be5536e4a1822b17dd53668ae82c703fe15a43b883210fb1534650794d104594b861f192e0a9af17349c446819e221a02a6ad35f1cb944ce0349132a9a7106420e831b05955346179841aa99f2eac3e98bb0a99b375c6f654c3a9862fbaa65c9c9136d53263468c10a98f3a8c7da54518096514209cd039027153165888b8917162cfc120933ca987193484854c181021f52a5fcbab10262d22a5ec43f27b505962e081650b1e173428854bb961e090459e4d118cfa14e42dc8fd300262b2494d9405137a1b4468854b98d9232faa5bd4010c9e4242a5ac041007a1842a59d375175e2c7c5da8b73169a2d849c68c0d1c1552c6923841aa95f2c3c5be8b7916c6422c59354ada74a50f46ffcdff164e200c596539997762c745af9399206d52ae9c28b7ea9530aec20f41658b9a0592a53c3df279952961f2837ea94716dc3eb54a197022c745d28fc716054eae9d58b6ca92f4d9ca4b549fa6ce2eeca4bcbb31702525c5d2549da62e33b2a10cb1917162cc45be8aff0c2e00325f0cbe128415196a328840a937148c30b8c56a9331deca4bc6cb0f4e41f2a4acd3727654f2e9e58b48a9232da467b8b42a7672db467b8b46a6d72874368933993aa32fa994d31927654c566e488409f772e1c5d39201266939465d48bb517165014688d201197d104e209877499db50144204a5f968e11bc5b649f782ce107a2c5cd370f4e394222dc5b30b6e1c9a202c2bb03fd05962e081650a2906ee9948bae82cb170452f948d0b9e171c0b281bb09ea1ca43a293bf080a45743b78a01007e00f44d2801d133e1e8c30b83b30a4620444fb82411a21101652f85c10dea3eec2c580670b8e523429c93bf0e8a173c0b2845b037613d43948ced10b6215440b881928e252442028ba9171601ec5da4405a69651c498b80e700964c540b393390cae4d041d6868329264ca469b840514394c56a38931703c24b9c08a83ad2926501441093290da2101450e8c1310821a0c98a936b046e2f9c4ec89d7187a51341a4846f1216201c5b15329a8a64ca2a49cbaf163e2e445a68b731ffa2c12a48c5c70b8251c42e789a5003a01ec4e04ced94be1704a468ceca91f2c7c5a6834920a933b62e085c709ea1ca4a388dbf19da4f8aa46c73f0a29297e2e08a5f0a29501ea038b1ca9170d2463254898102020c03f93c69db33b6444b54878f4e2eeaa29cb6b08de2d1252fd453176e173c4e18165106e17049df86f5037645749858a5f083e07fc329871b10a5514e5db85cf13861bd4a295485a89e2cfaa29c5c1277e05948ae85c7106e4c240dd84f50e524c2c52f841f03fe194c11b88530f46514aa41cb6d23222c62a40c2c7083d116e2e0845aa6cb2d0c5b4846f26c951fe21b932ea79711bc5b7445b98fa116a09cc38502720dfa128c01304a24daa22dc45b0a294c160fe8726a2df) (ReplayFast.packedGroup 6 0x50345c388252b71465612e87472aea4c5c1f4872924de4654af6cb5316a257ae34790a8a4df1b24a388b911706140c29188031f3a334c074903908aa322c2b295e2a32b1b24aba931710b61eb4af38db7143a27244ea95490e22200c11b8c3720f2070c2518089013657a43bc8791232a49baaf4d4ff2a11579e3d68b652bcb4804a5c55e3a6ae34d2af0c2f506fd337e5be8fcb1715331e98b95dd198e080466f55dd96a62d845ab8b0b16b62d3c34783390ef6162a66fd31719be577458f8b0f162a2c646db88030ef6577e50e89c9185d5776aee8ba7281a2bec9328db6abbb57745c18bb510061dec7178db5185d57762348db7143e288c6e2887d1a7e498c3bd8afe99bf4c0498b938316e62da45b28b63161a29145618b6d15e653dc401877b19be2872aedcb4d1c1624ac6e28deca10b1eb434790849def2c7c58a8b09104a1eb46db86c91ded575e5d392fd168620941a8824124270ef46b24ea396e62da45b28b3b161a3e4c751868f0482484aae1c85b0b9e1734ae18a430f222f5c4189157070207e406d90a684bb09745d655bf8186433a9dac21b1c1909762e0825c9d1727cc3f4425d84ba1d1cadf93b50e8a3a2caeb4a0b94164392745c25d27a2171c3948b5f171e2cd41a5852310223a2c9bed37d1b062eca745c7290e8e56fc9da85c728e221643a28b1d16e22e3c291825d166a2d7c2118e8b2bb30ce458192c321ba2842745c747102e0f7c74587cb109e1f24a33c3ad0212519a745c74707be1d1402588531d16126424d901d00224d029dac5c727694f0e9d193c2a76b170498b87472b7e1d1412e93b4a8c351842a54fdf9fbe32faadfc5c12b7d575e42c93deabab263c2ee55d38f5a2eeaae8c7ad174d50d60439434aac7164c3d0425d8b82097299cc9d526725312a1bd437174d1176a0287a5176909763a395bf29ca1d1412e8b5f170257442e38bb3171e4f8c36888110c2e148c4ec89590bfe03a422e88592ac511761e988592252088c37f845d22ad57463a28b1d29ca1ca442c8b710672573c5a588130482382c1de892b1b8a23d413f82011e9e1bfaae7c74507a65394a7786ff0b9e1734ae6c223271d09762e3825ca13b4274387425d84ba4c929cfcc37191608dc230939f17cd572e98b91fd171509763a395bf0e8a1ca412e93750b8e2e3c58e8bbb16961eb4291824124021c5aaaec6ff0456088c903856926ee1f64aae55c9913a47fc5ba425d8e8a53941e994ef0b9e173437f825d0446571e01e8c36ab7f171cadf55c5a03a30daae1c25d186e41e40e195c1a6be128aadfd35b0e522e945c08ac1971e185440886c915c62a9c53285030a4642a46df89bb0d1a1a444b6896b194a30cc61886e729720b7c56055538022554aadec20101720e0a891c0df07d618b48914cd38a060e041bf80b90402334aaddc1f9007d56e6405852319dd4eb69d68523170d4eb65d093ad174250346095419a8322d42adbcb910f6e2e2aadacb7d0f6e2e0aad8c55d1a69558e5af8b1d16e2558c5a553c596be0d445a5414b86a21b2448588012102275c28284fd0e1e1c44724852b049230440a58bcc98db0ee45994747976e4f143a394e50e521d2cad88c6cab67089c17c4c5d8c422eac3d286d115be2a8c5309309171a360429189d913aa315c61e8da113e61a44346854b0fd23354a2d8de30662317436355b197562ec43d285c724ba4c245c6821d1b021bfc4ea8779181131b63a3874b1f364f145ae8bb1105253945d587290b8e17046369309171a2dfc59985230696201c6c14f8b971a4c245b78bab0f4a20a43688adf154629841a58fc5100e56b46c1959513fa119c29589f31232224c69f8ae11f1656be3be8886ab5b0d2c4038cd910fa2002ad5cbab1692555c606938ca78b1d1ca728bb7278a1d2aab9c10907654f163c586ff2ae6087495093c4ab53215c5db55a78ef620a4364834b2b3e548c6c1846508ce27144c5852b20362f343c195a59ece2b92ad1cbef0c961e4ca1155a188c62292acfc82906962004485893d13c64e9c74d81472a4156760658268ab371184429559993ba27ba883c0f90186441aacbc93908114bee97d953aab2b4c24486558b8f2e088437f4c6dab26214c2e785cd10ae31b411493a10dfe1e54418958b1bf5564e5f7882f04561bfaac8c5b10add562e41b8c890de6562aac7cba916da2d1c7058b18ab1b322441b86ff05e6115aac5c189070956265c590c515fd561e0eb8afea98308a49f3525d8b9e17349c394c098db561492e803d007e31b292ec3cf0436094c92e53a1810e4e82ac2c49910a5560e2b28d34ab03118c862557f967a2c846938aeeaafb5424abdc5650edd54162be9504aaf32cb43648b2eaaef2fbc3258a12aaeb2fbc419822525493a3e3e48e8eaae7089c7ba50098da61b54433901b201217e2745c0890ad255c43bb876f05921e3400d85bd1d16171c29c4e9b8da23a6aab8c56914251a7e34f8852aadf15a453c556d8a523042ab5c1b90386050aab4c33f09ad559e5af8b4b06a227f2ab2c0670b2634d2aabcbab297e555aab1c5231c1630348fd556196a252ec7218b3caabf4d7caaec7712ab729ac37f55598d22302aaabce0b1691548e4149522aaab546456b5553802600544d155518f4649faaa3cb69170e2d0caa38afaaa9f2dc45a58b8f2a8e2c0aaa6cb9f19e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44645c74c7b81920eec63d5363a5fe06bc5d68b81171e185442c911997764c349b18db2a17f2d6c3478dbca0d34efc7fc4ed7a7520efc576470987d248720d7d5fd2c2206bc5b88bad0e123b5c5a547098e622e3c4088b5f0e120fac2e6921d184e2c7410083bd0672382c7dfc24112563bce47a827e9daf0f4c7794709971e2c0c3188ffd18a22c720d7cb81171e2eb44088b71154e29945af863527a22cd41a581af17764c349b1940b1c5a287450d8f31113a243449b866713061b4c36a93a7014a3efa0d7cb7116be2cd4211834b27a22e045c78bad102218545718aa714ca5844afe91910e120e24291873126fa06bc2e68c2704023b5c4a785cf13d656ec10e83ab163a118466c4ed7923a25bc88c8376835f1cc4ab386152bfa42fc3468691035e1fec76b89b713e61b1c0ea93dd09ea13fc37c87790fc21fac3d89068a7bb18549ee4ed78e62148c408898f113a275457285ff197e03f43d88ed6835f185485f86910d1a1cc4ab38423069606bc49c894f136e27cc363962b08c212cc42987a30fd158ae0ea84230696185431a93a7080e0a8476184b923121fa43bc8dde9d87264c25e80c31d8506be30a898f035e3c845fd556788460d2c30a81d701920f144528cf11326119c2328921195a36844a68e15098a2f3419b8f668e135844afe93d117022cd45d68b7116be2e3c5718aa714ca2d2c6d28b8f17024f445af8b3506961cc42e68b4b08c60edc211861515c62a9c53287090ff6309c100805d24e2247c48c83370662275c5ed8cfd1ece30ec89a8bcc9b4b1cc423183b708460d2c30a8993217e032c34686911b4a253c25e833706622f3444484ff27bb4f745fd4da5931e24a45fd84f71b491c265c7881117024f445af8b350a461cc45a58463084618542e68c270402017448f8919131a2f6cab3870921c93b0e0ac83311d8558a62e68c26ab9b1be437d93bf044e08749034ef3a43a173c2e695cd184d06be2918811123a2274486837719e617fc36986d5018606bc77956239bda588ab13c8f913f558963d88bccac470cdc6f1562192522434368958eac3f088c613561da77e586ea1c8a6b0ee958665ba8b6317062c9c57a84692c2f40f478a8cc0a7434e8442956158372078ab09caf308c62bba650cca12b030d441df9580801b0f1c00646b184021ac29d4c3b707762bca8c8cb7116be108c8c88b0307e20f7c9d4519188460d2c1da81d7114a03242318373169632b41ee894d23222c72b08cba517024d6c2e38bad15831cac560560f86ca177ab06ce2d2c1754e450d560985e601aab03c5cf0b9a429cadd8e0cac0b02bc0c480e2980f301c1c05603832e172c071501f95e21a3c80f56018d92140c8ca54a1966a3804a5055ffa61a459aafec5c1023d1d1e5a98b7516ca229457b425d8a46011484e411f8e8e097442a811e9377148c4dd55fb842249c2afccb8716522d94588908b171557de596877b166157d65968b071c5e2c9208fc25d0e8e047c2e39338abe70444894533990b61d143949317267257c45bd8b2f100e5132af8d3a528e21eb4aae8b5316162d3c291868f0672572e7de89ef0fd15576a388fb128062ca44038b74a80720948fe5339a8e24c5c42d874529ca1ca49c7955d270652cc9959453162e2dac19c9402a65750149c193172b961b4499c8a1d292a38ac995555d8f1655729c7c74529ca0f4c2e785cd271e088c04b9289140f1bfc06d8c88823f171c08f44af966e2c7c7e38b04823f12bc9ba811f1c0209743a387290e9209bca38838f16b2296454d8ad716f62ebc5cf8b45165e2e244128475100621d442d8db1143a287c5118b6b1392263c48e8929121a371443e8423076e3b348789149226a1b8450344af8b8e12baaf7cb6916ae2cb45d38b7915f611a445255ed96f62cbc57e8b6b28be2292af2cb3717062dcc58285031dcf03240eb8cea9ca33c5481e44af8e8e0974a3884af173e2d5c5d38b87104a216ca0695b8895f1d1c3a49471262e0f7408f825d0e5239442578b5916f62ebc5978b8925f2140c42d8b6b28be51a44528a1d14422bf4711c98f12de22746d085e11c461532257d471262e1d1c12e87290d92216c03d8b911706148c28192331f3a25ac0748c33095e347a03dc6c91ca251c43d695e72a925794281807b16a620946db8ee714355796af58b28aa932dd49009548a89b3ec45ac531da63a33d28cad05d0bb5437e2818dda9ca320144018b26823f09743a38729023e1d241f485c728e20e3c5ac8b7b175e2e7c5a28b89104a200c97c84750a06330450e8a21131e25bc44e8da10bc215349288e239f961b1405c804321bd047e3a3825d0e520f4c42d8e5116d62d645bd8baf173e209423488030b8e388c5c4947125f24d842818a1d1442263c4b7889d1b4217842a68fcb0d8a02e402180e9023e072c09d8afc871f4dd442d9471071e2d5c5d392fd170e20946d9438fa8e24dd4364919517222e0c5b98b4d1f6a140c2918803246626ec7ce896d12d625d432c8ca5186621f43738d1f0e1e0e3c8c051958f5a4654af28b52a32b1eb43649471104a38ac50e89d52a92200c4b78503289a3eee1a8890c9ca31d1c12e872910b6171c8ca845d26364c5c7dd8e510ef649bcaf395ed1b6e28744e489d519725522937d07d170546563a485c70e8e097442d94710b9a14548ca8b57174e) (ReplayFast.packedGroup 6 0x38ac50d8a1d1c024e0cae4893d17162ca43688807130124f60d7885b2c5a4c5c31a85d90e8f4e0c8fe45d99c024c5c9c18b9117062ebc5b08a6915562b9c5da8b7326323ed45a68b370da20edc4038423215a548c400868d0d22262c4a5893d21e2340420486b91d85052e2e3962d270657f498b9301029617644b0874716b247f45a9496187a6265a3a3c5d9035e216c4b08b6508d21d1a4b0c1af10b61764b1693832c32052c98b95fd12c21fc47d883dd132f18c440f4961a62e50144b093831f764d84511887d132d3eee23494f7164a286c4039538932f265c1ee8fb1100e2c949318b06932f265c4038b2524c649ac5834997a4d63ec24b0cafd15da2bfc34788070da23c122ecc14b2c5a06bc42d94791e69052eb16814b132e2d820a5d62d262e052c0d7885b2706531c2ec9361144621f44b08b6515ee1d1caf6926308422c44726c22926592586b1681af27064c5c42d94c70bb24d8450e889d1252577498089610d1e513a4b0c89d11d2500c57e48e981e63f2a2ecd301262e2e445c18baf160a2ed45b98b4d03ae1b441a89581077e249c4968981117a368400785d90d8d052e2e38fbb28f206bc980962d262e3eec98d814b10b64e0cafe953f280a265c7158961143a01a449495092bba0bd417888e916d22d0c57d9581170d23a67158a1d13aa287c4748b891d5e38dc1f48e4c91d322744744997a6022d4c5788b3916b61a3c7258d4492c358b49c181af10b64c6c98b953f280a4c04a638e2b143a287c5118929113a21f44b084212bba57b44cb88e991d24be49288b44932f2da45a18afb25fa265a474cdc50e56412447455ed96ca2cfc57b83bf120123a64ea8a0300721cac40189c911d222742958529121a0d441ab835915de2d1c4338e3b0ef655045e655dd96ea2d8c57a958116792586b1681af10b63eec0a5883712c2195cb028a5724d255840dd553f974e2e445c18b61160a2dcc5a6880306a24254ac04fbb8b8e58b40d7885b1bfe4c6c9c19317295a3cd4a028fbb07ba49aa85fcb59217e2d4a7ddcf351c0258bc86449618b121e720a5c1af10b658b4afe865917de20cc417896102960faca3b8391273a4dd41f58fbb16b250ccaee547787d620cc5f79575103e0dfc1c0821f025e44a27ddd477280a4c5c98d93831c562874a9f9561173e2d144018fbaabcb184c40f556d9006177aab0c731071d54fe98b95b4a8ef4c6480f414b92c206bc4178bef2bfa052c9cec22b0df5052e4b081af2c5a171c0a54cc7a6362e9c5d78bb508ba1dec937414b90662fbc32c885b262e052ca3c8cc716b24e74aee4cc7a80a4c04a3b8cc6a8f30f4cb035477a62e4e0ca638e2b143a286c49489d513be45f45c48a4d15962a3c62f8b8b16ca2cfc57b8b871a8e280c7398351077e091c1ce80ef01d609247d7859909ba2f3a8bec0791c55345657e8aef15f61cacab68d46998f4c045ba8b6315ea2df4347917d1a89052e980931726362fbc168885b27062e9c5c88b83175e2d845348aab15ce2c145da845d0e561dec0a58b4d2aea0f4c663414b9006052c3488d1492c306bc4178bef10b658b4afe89610b8e563c98b934b274a46545ac87312be1465698b8fb12aba201c5bd4f3597062d8459b88072179258679a8659035e216cb1693832bfa4c6c6ff89610b8e0f7c98b881f0c264d2c80f94052b6a46545ac8b5728c71cac03d51db9712317c03d8b86a32b0d2c78291950a064bf280fd637170525860d7885b2c5a2584a5685c7262d2586b1681af10b657bc98d8f350cb257f431a83dd103e184c80f85f52bca50144b0963316a12586a028961101657b24b0cdff263625848ed93d5ac622db28edcdb723b6286a80fd3d516a22d4c5a78b61203e2c8a9ead3171bfe4e0cb0c90bd280a518c5948aed164a4f54347917ca8c737fc98d834b26922bcc5b68b650d1e54fc5b553499da636da85ecb9114d22aac5738b05166e559c5b94f35835e2fbc168882f10b658b4afe937528f242f4ac793a5280a4d24a318fb1289a2d3c5918b39161645343998f34a6934d245a8880716454d269ba94c71c562874511892910fa4d24ab0880728ed55865b18b27229a5582ac7c2270df542f69ba94ad07e20e446ff93752706563cb1c8a41157e2d645a88a8316ae2d4c5a78b2316721a3c85e5639a80a4dd46ff931b1c024e0cb17ced31c55563e6ff931b1c024dd49c18ba717222e0c5d78b6114d22aac5738bb5166e2dcc7da8b4d08ba1cac3bd83b7215a1a440a55479ac5a4dd40d7882f17de216cafe962f0df6089c9d2947916b22d3c5918b3916162d6c3988a8d1e6951e69ba93a5280a531c7d88e2b0fe22874511892913aa21f4ac7933b0e622f9ca3c8807297558be0d7865910b658b49c1931b1bfe171cb175637974e2e444dd8baeab6b2dec5c195b516f21cacaa455d796d2575c58a55dd96ae1cacaee5635974e1caca595355a6aa2e0a257c4af174d58ce5ad96318ef641f2b17ce0126ea4c048649619298e26044fe8a1b13164d842ef8b0501922cda864cb5116a62d3c5b08af116721a3c864562d90aa06ba3a3c747165158ae5d08d5d1631584646081589c9f393c5ba5191a7a22e048c88b34835f171c0d7540b84524a949eec4d1053d4df62c486f8a6c7131c11492a4a233088c8ac41af835e57f49b183d9103e21643099317175a)) (q (ReplayFast.packedGroup 6 0x410630b9040a46b48d40b75179901a45e26d8c80d1b61235e40588d69c3f209470f4c3b8c2a30ea7b5c8251ed531ee4038c7aa4671cacaa0522b837a4de26f1c0211bc5183e3e7860ea4170b1c91e4dd590163752884c6672211421e4029086a16f185485b503786b640da46dc6d511b51eee40587ba99e3201c67851fb901a54326c0c8111b01478640894b89ad7204c6b5472f8e5e541a766c8031d99476e409938c801b189400651a580364b5a65fc811197d140639b8500a32b204c8fd4e198c4638628b1c65b22c545f64079210a26f18749054d1b8692346a4d8c80d13613c261fd8f088857201c2154e479016391a873c61719e543263e5954488bb1c0c22e4e0b9026382a85fc61b24553c2e4078f0aa03f0feca634ed789523b5a2cdc5770b35318e1e68bc28c1316cc30445678112159a54ec839263d182e3058a9c89d713ac6314fbb85ee44da7d2c889110e2f3446d88629f23215c5dc42099f4a225c104886a9cc3024404984c49c471e2c37d4c3b900e032c333899298371a44474c1cf0d81236e3d882450e2109a6211880704d2247c48c8921195a30044eb8cfd18d62534a9d8c3b1d9a3e143c388871126156e3d88cf90e2109a6211834b100e0dcc6f48213041609a42ad87850cca4bea2adc423110e222428b88630a52236c4a78f850ab6276438a870f19f223663d78bcc8ab7256446c85f90d1a156a46dc529113a275446d8c3b0ab5089e03d8b7f1666201c5c68b6f17562ef49848bb10da2548c4c582271ed223a2113c63500f617645998c1b27163f1458d83b516fe201c5d88bab0da22dbc98482270ef23224339959f08c2566c8ec925c844f388c10e822717de20dc708845703164e1c6fd48e9900e2eac36895231316271456f8aa314c22efc5d188e900062b9432c95a6983701ec5bf8b8d16660d2c9848bb11052201c5d586d11216275ca918919138a56544f0894f0f4a2dbc21186350bb22b7c5308f8506e62b846f480c3040223a4711877919121d7c33982a1055e0ac4acf901b2b361c6460d925c9c4757f437d48e9900e2eac56f8aa3177e2e8c3bd953a8f7711c43df88488bb32ef49848a6115462eac5bf8b8d16662dbc5dc9429100e0d2c211882508d238b450e8a1b1442227448689371b423f2c36986d5276e42d48058fe91dc506be3dd8249267901ee2e3807a82973d9c8d2407bac5a4c5c0d7807b10b657f40a594711a2a17647308b5916f62e24a2f92f9173e209447493610e6e200c28183eb143a388c5104e61835e01ec42d962d029657f468a85d91cc223a41f5956128ee570c2e6952f0a2a20c481c84552bd2159469a8087013523a60d7807b10b658b40a595fd1a2a1764a3c88e89cc32d445a995eb16ad1766a3893171bfe176408d91db1e6a2d6452c8a9b16f62cbca2f92f9173e209481b93610a061cdc50e898f12de22746b385e10a9a33947304f35a3b637fca3887ad28c64bf45968db316ae1fec7824d158f161be4b0e86fa8bb318c498b8dff2bde176440f83dd18ce57c4a2648e9a6024c5c41294c711d24d8497c8b45143a227492848e98f5a209498093171c56531c50e89292bba23a459f8b8706a2200c7c848e98f5a38ac511887d1442368450e889d143e45f468a8af311d22cea68ac89d204a275449487ad104a1a3c7e590b70cce3bbc2fc80010a5614a468a81d72b0238ec0768b4310061b24395890d06ae406c43583312a82222c17084c08e8f20941a5934916ca1a3c78245d9a62e38048648825298e4d8450e8a23121a21f4364933a829758b498b807b035e57f45c88b83175e29a45558ae72632052c2588ba710061b24395901f0cce199429190a90a0648cc346869112da25ac6528c3318621b9c68f90e7297112c63c593130df5052eb1681af00f64c5cafe93a502961e2cae6414bac5a06bc42d9317274a3cd45c88baf0a461cc41f8931917062e9c1c786c90a0648cc7ce896b01d230cc258407b8b8e052c08d81af10b658b4afe85d907be207c309893d280a01ec7dd931b0e8e2e7c5bd963117513eee88c9629045244a40828e6b8b9a00f23a3d405262e4c6cada8747171658c45c34747a62e1d1a03dd62d035e216c0a5811b0bb20f7cafe881f0c2624f4a02931727064d2c03d8b5916f62dac1a591951b6e286c4cb8e6a80f7052c2ec83df035e57f440f962d10b6046c309893d262e01ec7dd8b5326462d6a7ddc9972ab93dae2348db71ed64e9a4cbc5cf0b9a58a4add821d007a0eba03dd3170e6201ec9d6493da62e2e445d78aab15ce2ed45b987a50da21cc42918ccd265242744ea868d0d2227cc3f48339066247822ecd62d262e052c0d7885b270657f42ec83eb127a50144cb8b5916f62d147158351143639ac88c89a49d87222c794852510d539ae98d8b9f100626024cbc9972bfa06bcb16885b0296176449e94712c5208a4398932a932f06bcb169560927b0fac98b8b91175e2ed498c87a50da224f44cb89f3155a08a439885230fd239ac84e4aad975e52cc3998b1e932f2754666493d975e2e9c395838e8bb306bc42d962d0c6a38042ec893d16a22c8c40390be927b18d4b1681af10b61764a029317270658e4a638e2b0dba287450d891d125224dc4cb94711279265e5bd8b6b165e2d144038423206e439402e88df155924f631a962d035e216c2ec9405262e) (ReplayFast.packedGroup 6 0x1ca425893828bb32d4c5a8861510222d3c03d8683167224f45b087ad08de212450e889d2a950e3e03d8683044e176471c8aa5262e383c1c78aad16522e445b290791c5a1eb411b8a1d13aa1cc43884aad9c7201ec5528e0f155a41e4645823701d24c5c34186150bfa267444e89d7143a51a43988d1e955b2cdc592882523212aa650e889d1f950e3e11385d91c724c5c03d86831e7a2aa45948b9116ca2cfc41294e3143a24a47058b11284a317c1c74aa9a75e089c2ec8e3927363cf480f8aa9267212c49c1926b15593a8e58691db16752aa69d7822700f6176471c939b1e7a407c5549317154a575c401872b1d463bdc8d390850ef24fda842c72b210a576a9fbd3f72af9469eb1a845d236e469c5a353af844e176471c939b1e7a4ebca12c3e900f62a9499c8229223209b414b82ef06fd4ebe11385d91c72558479e539ba03e1d1c59b4f3d9e7a38e642a8e38a5432bec5a190ad9a863554ac04e3980f61a9c35286831c722cd484d83d3093240ce81993769c732e3c5718aa716e2426c5a5861505f6400c8b3899d134222742918731138e24bc4db8c570a961b14ac087af008e073c71c50039c1624b44ac8fb89f17465c5d34f3da03e2e3c5dd8747904a49aa2ecc07b0d062d8c5ba8811298a2e0ca638e2c8aaf1cac71789d11ad50ae64ce84f52005095e73987810aad089e3a38bab044e095c36486d117462ec415c95a9154a2edc3c58f3d27364fdc9d742b98e8e2eac12b86d117621b245d18b5d044e0d6c31a85d90d4a1a9c6fe87cb05722eda12bc74716ba2dfc4038bab261250f43a38b5d044e0d6c31a85d90d4a1a9c6fe8bb72a46095c4148bb10f960ae63c594250571095e3a38b7f171a2d749849523044e2eac31a835b0bb22edc6fe86a70d4a2ef41a588070d06243c4ac85fd01d242b412b8bb10f16518c15cc5cf05724a844e142578d062dfc5c68bab16ba42b49848bbd0696201c48789590bfa03a456f8a6116de2a8ca018b0105f6214412b8b1b0e663e2a12bc3db04ad42b65b7834b100e2a8c56f8a6116924e2c23190acaa471d1c5bf8b8d044e2eac34190a917453cd65d3878b17693b8e3648ba49b4b1cc465f4747844e1a0c31a87470ff61fdc3ff8da515362dec52c8b8916b2185479a885b16d6108c42a8baf28be38b48848a1d1436227449b8fcb0bf2102420384e31fd2402c0fa8ee29e6b2eb46d2cf3510b62e3c6d2868328e252e63fd8db317753cd66d287fb0d0652e479a8b5316c2541e30a8db29e6b369455286d10d921fdc3f8835b15523ec479a8b8717162e3c3a291fd8f16388c53587709e6b36941ad87f10fee3ec43fd86d10d922174a388f350e8a34548fe8bb49e6b3cd45d354b996a22d8c5ba8b83232311a49354da590b22154a6286a70d4a1a0c5af8b8f06b62dc48c895231b491d1e1138747297253de42d8baca9732dec4038b590d062dac93d8baf262e583293dc85517591d1e113874724b649eca35c85b16bd49eea35885910b6201c341947124f551ae42c93170d062d445c188250f5a531c420527b86962eec412852324f542f6008801529711d1e3a39317102255023a3c2270d060d6c3a38b5316be2d4430a893d16c242f499c8d15270636ca85ecf3516c124f642a8b5e8e8f089ca7b88070d06541ca358747217a2e423a3c7470236201c85e9319127a42a45d3950da672345285ed60b28d11d1e403835b217a1eb43a35507844e53dc34186a50d4e541ca86954190aa2e3aa9fc7a52c615436a86953b90aa2dc2a86d50d07be2154a91d09b093240cc906550d90aa36962118807069629945718aa7169618541db91670e6236944cc899d195a271c1b985d71b7d541e11394f710aa2dc45328ae3171e2a9ca018b02a9ef1a0ca628b8328d2531eae48a1ca98b21545c054b98026280277cc3b700ba0dcc1058ef8a93b1cac3d2877b0fc23ef44f754798f4a2df2a3bccb1144d51ae4038b712c1a2eeaa31c01326a6512a8f8c80723e1513e4f1890a91c3201c443888b10c62384061837306ee0f0c10b544d88ce4e9a113c07b1756089c3688bb10d92047ca05422780f62dfc5ae944d044d3da64038f68a89b201c5d59309287b2edc42b8bb928521eb47824369900e3b3413488891ece3212134c787042630ba113c07b17562e345ae835b0a4618d45b78bbd16fe201c551930915be298408f8bb7044e1cc43a7940b0a0643bc4dd896d194a315461885e1018606041b48268a8172edc68a8ba2912b201c44a5403900e559a9f4c83928794cee405933aa20f201c883531f90724c7a933c61524cd46de3bd91b69f0f201c7c353d98f164f6291ac017246945ce4069172a2f3208c8bc4dd38c4e374a63dc34918f54eb62e39606a73f005caf94de38122378a307c4990c1d37564108dd4a42f112c90b51e18e5a4782397c80b0e5d476e39991daa127201c84952f190220e7407d80f925e122562d18894a71b185435f50ad902a42b2804c7f7201149d640a9274a6f30084b114f2b904e3caa9b0c8070bb54d264028980a67b01949f4533b8e56579a7efc8111fbd441e40a9106a657202c9cf531fa62e4d82692c8391a4936ce4068db2a36f20848db4f87878a3e1a97dc3cd2815301e3f98c06937718844dd4a0b876e282a4c9c80713254b5e405946aa4d7186cadc52519072527291ed2ff2989))) (q (q (ReplayFast.packedGroup 6 0x27cc50e90b70d8a073c7d287b50f663ca419b87870fd53e9642484b30fd13e0628189c9131e25bc44e90930bc2153467280c3008e220486c8863041630c26e3c3df075d347e882888886d33ba476195eb0d921cac30a8dc714d22b9c8548f810d1a1a444b6896b194a315461983691a3e46c48f04f818a4643ba79ecca518aa0da277bc6151c3241842fe4ee99d864c5c5bd8b7917061cac3d695489dab45f44248b3d08c20f742e683ad23b2173c01e4ec390aa2b0271cc0f30c2a20444e488b9113a2754373800f18a606d46a384fd017a55626e3c039006a00dc8504ac19bfe2eb45c08ac11749341e4dd89c321362f8e24b8aac9387270c0b4913a955b059c514d48129ad270e3e582c5219215ac3bb49bb8ad21f24611938693071b2430a872b18ae14ac4db89f3143a42dc3dd89b111263ba44434971a266558a3a3c3b71252227489a90e5073a50fc2fc4649908a210423087a31d690e3eace837084db0ef46f9411f8e8a423203dc07b023e2ee45c68bab16ba20945de94291b65097641283511da9047e08f807b2b51047e03d8b5d023e2dbc5dc8bab104a11a4a3742278452446412b411f80f6089c5998bab023e1b243688ba317622edc3c5931309620826a7286fe823f01ec5b78bbd044e2ccc5ae8bab15464c2456f8a61171a2dfc31a8bb7041209b41c78b1b023e1a0c6fe8851109a0bec81983d1160209745d8878b0c9255f212ec73310521e943a38c5701e203b42958529179a406c4bc82b1146a4b8c686411f80f6089c5998b7f177a2edc5d5820916de09b41c78b1b0e664c245c6811f09622ec43d2897107a209745804971a23244a49d68105124b17344e147478f4a0ce439985fd1b8e26721c7c229071e37f44289290871f047cb14426d971a2d745d58b4904da1ca4afe94e50d06400c753959318ba2ec43c595e884db2d7498484b117620e3c1368b1a871f2eac39995aa84db2eac137873118b9095e14f829b062609b2104c07b044e2ccc5bf8b5d177a2edc5d58aa326122b7c5308b8d174652ac5df820910522ec471c86830d1a1a441c782570e8e2c6c1e8850313762c047c09393047e30c45e6820f1ecd0e3e5b78b5d17562a8c56f8a6116920e3c58d9557141a249c4958427084a31544eb8ecd1ad62224b12438f96de2d745a4846317562a8c56f8a61071e0ed41f38b0103ae56040798773124e24ac4968929017a031c62a89d712b2253c76685ff098614a419b8fa4871f2eac1c780b90a46140c4b890ee8ee7075c1df9581124a003a12bc3cf04ad19263248bef105e1dca104c07b044e2ccc5bf8bbd176e2efca558ba316de2eac9848b8d1c721a0c7618209076a0f441e78b011636260c32c85230a0628a4022939312ea4274373887d0f46566c8c0498380f62e8c5d58b8d13762dfa104c07b16fe2e34984822716662ef45d194ab0d063b0c5ae82090e8f095c3a38be313062ab441b952d27592f8e5f7882f10660dfc8f1821f17c6341a3a3c3830702478c81c88312a1d095eaba874684132e34348868d177e52ac5d18b7f17562a8c9848adf14c218d45d887a50ef6082480b8ef709fa2c6c12b8e2f121627cc1ac89d51e862f9a104c77b17561e945c686910d1a2a8c9848adf14c2199c3f089f313e227244c789d52b2a277c5f886e917ce0d6461084fd0bae0c141044ef797622efca558ba316fe2eac551930915be18d480b84fd04ae26442ef80b9071d095e3bd87a51802278c9198fcf04ad3b0e5ae8b4906a2243c4008c6b125e555cac08b1b16020f9c1c780b91f5938e603d8b7f17462eac8548b8c955b1154ac190389307126c1d6810927591d1e2e6838f0e8e4d3c32b85cf0ad2270c9a9941a8e8f537424d91d8871f0e0c10d94dc80f70e3c42d8bad071e089c3a3885b00f61a0c42c8e388e8f53dc556885b16be216c42c931700f61a0c3a38bbb2ba620944208a1d113a27544c180e9191630dc23082371bce1c445d2873326c62c723a3c85b10b22e3c5dd94110e8d2ab603d868316462ca4593861510b22cdc4128db2871f01ec34182270c6a0e3c3fb8aad15362dec52c8ad717122d645b58b2f0c2a49ec5528baf175a383c7168a1d143628845118929113a24dc6d0887d1f9617e485b90b501d2138c6458b4501f234945cf9425162e48dc866886b084a222a692c6cf21b221ac44388c5084a402c56c4aad871e1fec03d8683155a2d4c5a88615127a36cc5b04aad871e1b4436487ff0fee1fc43fd807b0d06089c5568aa51c1e34947618ef7267212c49818b8b176a519450e889d1f9603a464594252c413bde5c38ba7281a49aa761c07b0d0638e65c08b8f0c2a52e2692cb352af254345984aad8bb2215403d86a70d4a1a0c5c78ee3170234945568b709a4b0f4c2e785cd28362ac424c95c4955b1b4430a8b4b176642b458183eb22ce26744d085230e62271c49785451c1613d4a798b1c8bb3215459a438f80f61a0c113838f15362dec52c8ad717122d645b58b2f0c2a49ec5529317175e383c41284691c5a2eb450e8a1b1442288c494889d1b4221f47e585f9216e42d40748c8b168a0d4407d80f91302200c5cf9425162e0ef491b90cd1c86109411e8ec2871f01ec3418227071e2d4c5918b511022176449e8aa516c2383c3d69079191608dc0748fcb133a22744eb8a1d1c6e1c444208d2516ae) (ReplayFast.packedGroup 6 0x44d4872839d0bf242dc8a480f911163524121833110d632cc26d8bfa9a932b5c52c888b0bf22a6c79485251c2a1afc4358cb3096e4042383c68f2212185456b8a9b14b22d143838ba91a8a287450f8a21144622746e28da110fa3f2c2fc90b701d2147c80191a31a9211c46b98cb31aea2692659c659097a108465988369aeb0ed41e183af04a62c5a6a4d10915ae2a6c52c8f29234627ae3bf87e68e0f1e2c3b882c713490e5603d8369072a1eec5b8807b06d20e543dd89b10e0e3522416ca37203a35d48904707954e2b8c5328b35107218549e887a310220fec31a87a50f621ebc5d989eb16960d241db8da91252227489a8873105a49d44868707201203e42ff4da9966a2ecc4f58b4b13862a9c5718a65107218549e883fb0c6a26dc4f98ddd1836225c4398885105a36a47c08b1d240a1a0c4298497213637c47474da9902236a41db83490c2a09bc73b80470a461cc4341854b10a625b44b5846113022f6c36992f09bbb253c4088b351b520edc1a48aa715c629949e886650cce377473b8f81163a0ce41208d09179a3d9c6bf820d1de6247a73bc9b704de1cc473b4ddd8d061a4435c88532346377273bc5230c2a439c362899d039e36fe4e39019112d36a6079909f21e63bda4f5c4930b9e173475a89ea9a9301ec1b483952ba61eee42a87a30dba1e943d6845d1e6a1dbc3b893bf057e0b1c5f9439593621eec50e839516e21854408885516e61a3c42087fb0e623c3a649d241281d265e3a283dd132d304684882ca872b304442a83950f7627cc3989151163930461ca89b10f7628744f9873120661fa419c8b1e872b26c43dd8a1d072a176459b87312065260e235833109850e5639883690e8a26c430a87bb143a27cc4db894f00f63044318898310aa3a7c1da83dd1926262c4ca8c33117e3fcc1ca4c9390aa201c3a286151922324c1cac3951695260e81987451b7e35244c58c332276260a6a4c1d71b5218547b48d490cca3ba48c84c118a461d1430a881100f60fc484288552082262c4c88c3319fa3ef44e390c90e2e418473b868d2a32000460850418a46201c30a881119223da48d383b7072a27644ed8c3d12b224bca8c9041204a439c89a868d1b8d0e5629186151022432438b910521ce39dc34683952a1630428d3c6151ed2201c6488523102241844ec8c3d12b25464820902521ce1a343488dc6a0c3148c40890610e2d42168198745210a469c5a6898b186644ea8d3c6151ed240cc2918745210a2d3489d89d913b630f44ac892f2082439c89a868d23232b9c5558a691b8d44ee5738a690a46185440890c90e2e441487394c91ced441630a898d133942161f88745132d40ce30a88110d1e16ec7874ed58d1e48426e3d1a30fd136fe4088b050d1e484476a4c9393b222f464947bb913a1eeca9d91ff16e51eee44e8dbf0f7647fc59b47bb8e62275486489b1100e36fc44e896f131e204430a8c91206642143dd852321ce46aca8c87170d1a1a3c07482371822371c5a650c9902214a49fd5085913a185445c80c903ae439c621868f163d1eee4c78811113a1854812880719222c145578aeb0d1e1eea819c9b1131e201c30a8c911b7e275444e896f1022148c8738cbf2356546438b868d0d1e1b4c0748237182234bc5a6498393062d3276ac98315dd36fe6df85d89933148c64c4dbf80f621544d887310c2a2b8c5328929102236fc58e83c3206642145a58ed5048203e48e95085913a124c1ef83ad01d246aa819c61511722c0c06481d7188536fe30a8ae314ca275444e896f1172204464983f122ce36fc29191ab0d1a40cc38b8c1120c308dc6a08b4a99272c0c06483c51c32553c0748493192540ce408852909be1c3a7c0c73516393b564ea8811146a24a412091350e2e4394235901a95832274aff49b196f626c44f98a1d1daa2b02774c6910d892b065b18ac1161e3b0e3999150958320445608ec29dab1eb4761d4c517052b063478ed493632deca6295c91705260e1ee953486d33b0c98b8369156e29ec51c8b2f16522c9c5928b2d2af22cdc39586151fae1a3c62b89b1136e42d44c149b18a5214ac30a872b14722adc44e89d51f9638dc074823718222c8469783af160e29bc3978a351c7653d21b4cec3262e2b046ff807b1dd20da45d38b9f14aa2a5c5698b8716d24bf4ae88f81162a1ccc19c87bb13e628743f18d4510921de45d0846125e61734a8990328f770ce43998615131e247444e89d50bf228d46e4852b0c2a26c43dd884120362f343fe8ae51afe3d9a7c0cf81143a45f44248b4308c20f748ec85cd2067173c4d14f81970e185444e954c99ff468c43e84c286d30da45b58ec326762dca1b4cee91d864c5c5608dff06d229345658a8f17122e44364872b0f5a188483e87790f0a1e1c7e789c919fe3e027e7c9b713e61fa41988fa50d2a1a4c5e694fd23453e9650e89f3136e3e943624f818c42140c39586c91392263c48e896f186243bc2a6820b0a3a4d8432c86671ece20dc44388830842218c9108046803b4bcca8985cf00390da67748ec315820da45d786150d1e44247c08b1707860ce439c9061136e27cc7e790b70fd61ed43d99032a0c3140c10889c9131e421c7f08f9708424a5a819c7871e52400e0e786c49f9f27cc39c91509f032ebc34791090c2a2a6c52c93171bfe09bc39b8f81136e)) (q (ReplayFast.packedGroup 6 0x2c0c59a8ba5001a2c72921c113203948ce064812aa42318843138af4a41f075c581520da8322de4a5d8de6a3ff2da45a18e0b162946c61ce8f0b28b946ae74c8af4a34f0fc41c8519f8e8a0fa41135091a1222db28c8cb631a1e2c9a89dc4230c42253c4db8f85097a33ec85a91a2a1e743cc61b5105a2a22c2a879cab11915438e51b9294a1971cc439e8b16a123561c3625009a0122ea2842cb6b1baa2db2830cb9f1baa2e8282ec77910624a7a820caff1ba62c62819cc6717422c5469b8d8d22a1406624790caa0132c5c3bd8e2e9f030edc1de8b069def2c845a38b3b21162c22779c8370b2a4902774d3d516d1343e1db8d0e9a233444a298d111c8e297a649cb471676324c5844ec38df220dc28592409d3b19cc5f78c892b1d00762e3801c9d1f0bcc11a4e6b85ea08d26eec317053936a617b845e939704344e54d63807a00fc1d7441b963a371469f412f8836500200ec12f24b60072699cd631085317e82e8d2693633a748f1412f803a216400e885b025e2e045d68ba5261a42a23ddcbf50bbd04be00e8859003a216c5d6801d10b604bc98b93311776501434788410b37287421dc89d1f7104be00e8859003a216c5c0801d10b62eb400e885b17764c3430a8db3003a216c30a95d3261a10ec0978b1c88771fec30a87331e1d04be00e885b261a2eec98b807b0e8a04bc803878d0876540c23087bb109104be37d821d241d00760979541025e2e3c0978b8913622e2c36895b717224c5c5b28b7500f60074221859b170e317c3bd88031b522cfc757846f265a304c1008d329b531dec22188210da20f4c995837f01d2080437489c513ba39ac6108461054245a24d8c12f003a01ec5c7839513620e546d44d0796da561ca41464b89264762097cd070c9604bc42a93671bb926963d28bb2844b0d54435412f90ba08943258d07263601ec00e844324d204bc68e8e8f128626943bc8baf16e62d3458f845d0aad3a3e00b867317de087c9ed49a58c96089400e807b088649a40978d0726aa347400b93172636250c3bc84a127b608040fd916908c23a3c50e89c9134904be112801d00f6110c9348d070cfa4c5c32583d306fe0e049d6821f03f607e45f7919f22d2107461b89430b1211849b5865301d204bc2c68e77103e16e430a87290a3217fc4ce889d13ae28747618baf17a22ed2761d4051a224bf487192f8844b089442e4e8f8d1e344273bcb6316f22e0c5be91b7161d39ae67e8c4b280a378466f49a590061cdc37442258b9e01ec00e84431a0e192c11289a502c24f6c11782f51be319344a14d1d973e2e9c58a873326c93446a028848934b534c20e806900ca478ca5e422580f6110c996822517de34b4a6989430b12163403d8167262e17349bb89a50ca6268c3958d109a0f01ec68e88551a0d3476325807b003a347442e8da9858e005c221916924d210740b08bd727b64ff4a934d1d80f6007490689b19a3a110c6d486ef06fe0fac4d84da99a3a36a411782f527fa39fa6d4c44307d208941c08bef2a6226c6b028c950b9a4ddc4d84d1d8b9e173401f95c695831e94560464b80f600743258d1d0b36173c90682231b52539437f87791bb935d60338d749bbb2eb40468bb29b531bec37e8591297a35d6032879e9a3b166c4e187091a3a09ac9068d49844654aa68ec3d32b9e3472696c43f00d60584a694d1da2320f4c38485cf1cd644a2325c64b00f600742cd932499270ce42c54ac18e66476c4e88d3e93634e24252464b803a01ec2cd864b2419265e1f587d28e131d1438447d3887e456c1c0822b01b601aa3ddcac11439192e11182c729b21e3c3c6919e8b37110c42a83950b36192c417867329b64bd2325c443128632243ca879702c2467c64a908f058212940e380871bf5166e1ca844307a64e3c88c837f29b632240b0908e872b1e2ca6d83698dfe059437d401d872a55041ca8b8f072a2e441b4931716ea2ca44038b6517122a3c5658a4d00f60fec3dd859b08de0d241db801d17161b444108c13143a286c511891d12523e244ef8a3f10fa3dfc87291490492091c43588ff11160acc7bd441b8c9e106a2cdc39506d201ec5c487bb17222ca45b294710b3600745c5864b066211c46098a1f1b8a1c1e39887e88c972dd45b28b3f0c961a4c34a8a8f159629345e68897115e1c1c4c788b913aa2b940818e1915ee0f7c3988d1d0fa608dc28e83ab075e219c2478491203a079c9c3470796ca27cc4cb8ec31621192e61a8e46803b1e2c2e6864b003a4ff45f7459ba8e22e4498b8b8916ea2a3c5658a4d00f6196433286670c962e2c410870713621a5434986b92346166c5e684711826287c5118dc510fa1f9c69684c08b371ae44c786d1100e2b2c526863512f23d9c216877f0fce27c44fd89df10fa3a6c262890d0b360d7c2f049b1949a2b2c5478b750cce1994a388e471362324c50f8dc50e62371a649c1cf13d73a2472349b190421b4439888d68e0f199c33289f3143a391c60986950d2611c45e691a313d63d9a325c78b0b9a3f9c2e7953728f90e561b489b1072a2cbc93d8b6b00f64c5c5d7864b175a1e8ca02878b0ede1dc42b282bf1925192e5d68baf1a921c1c33e878b0b9a173ca3e864b0aca490a6a4c68f2212201c30a8ad71536296476a846f06920edc50e8a1f1442288c4c7891d125222746e28da110fa) (ReplayFast.packedGroup 6 0x20dc100881710321de417a83af214e1e7411a80e9028a163405c8e6b0f4616e428c9005020e2ed45d385030d962192802cee11ced041e3d38395020e337a735d005176a39ac5d35005a8e240143f687f71dc2334c76f5005a8e239dc7749033100640144218a1d1392227437486cb19bd401640187fb19a539c673886569f8f16c42d68d2a9ce319c45f79241095f0aec20e4413a70e00fe01f801d08261cfca4f801d08261cfc3a184af0036005c01f812f058e171ca108167083a482c38d81ff05e608d4a1e9510882704bc257801b007e00742e38e71003a34e40b3848526d61184163841d08264d5c7dd87748827108400e85c71c4e006c2b2843f0a6a1c8c60f823716962c745b88413166912be01f801d1f8e1cfca4f803f0b9a173c2e3807f095d3f1e00e8ef78b9a173c3404d39a9b22ac460e8720807f04bc230801d0b9e00fc00d936b0b8e389c4b892f5200a1d0c39f804b0a6a5104393848502ce070c0dc823703fa107473b8421088e110c0738817027a3f1c69c8a8d1dee4e6a97ac3230fad401600e812f007e171c00d89711ce13b56410875d29f237824b8d0052b460b1c41b841d02c22f5a01fc5cf12e217349bb803d007e01fc42d84a510320eba72ad35b28e23eb45d24117822e07940e449718b9a1a0601f80410e4504be2e3812e872b43bc5d0412f803a0e5442d85cf1caa25c4340812f293d1a0604491330e7e52f476a92f50df61be40fc858f05961a0276ac7c51d6a321c2978a7c9ce314d4a44497192e200741ca885b0b9e395489992f5293e1cfc37d86f9291213a42c78041248e39c272ac395003a3954a6d8ed526a94a2e5d28b4b163a522c59a4ed5803a1cfca644e55872a216c4b88e550f3217342e7809b0a6a511a72ac01d192717342e78aad8e7e531a4b8c39510b6173c55684af8b9a508400e43958b8e0e52209c33914150e562098395003a12bc09794c3293d04be746812f12e112be2e684af072a007420994db293d12be00e841329b6173c1ca80830a2a3b5494585ad1de6195c257844324d25092257c087094207843bc8e591caa1ca43a1871d0096205c40c814507563f1c2578e270ffe4f54a53834919262d32a53cb271faa58c2649cb3f0d1e324a9eacb2d06922d0a72ad4bd1062395276ac5cf0826020c1ca801d183e3b5422194249dab104c04385cf003a536c04194a702324f5460f804b072a1454a8187a30b6216ac32b8ef302c239643bc81e1102e04f47e384af0ffa1ffc82e89df13e257d41a48ed4aa07104c04385cf003a536c04194a70232389c9ea8c1f00960e5439382371caa108422381e101ce205c09e8fc71a722a3477b94fd97062cdc58f8b05001a2e9a77bc7a720661dec77b54a784c234ac64f83ab0b62529a9eac01d0b9e104c04183950a2a52f4a6b871f1caa16ac4188ef29def52bc77490331dee11bc9ea8d3310860d2450f8b07166237147a553d58ff64f52819d2fd2065536e2e787c50b9a3ad404152b5802a004c02092b4a9131c8c38f83210fad104e209885ca88f0074a4485151b5e1f5ca0793fb288e058432a84170b2a582295ad2b52881508629a94410f8e426a209d4c3082549be3d38b7ca0b311bc6994e6b8d9649ba4fbc72104be07f44fb922c8827007420985cf29b60e5404d85cd0a6a1454a448daf0fae503c9fd94470caa3bcc8b48e6a9b5f1c9ca2081fd13ed12be6d78fc7095e1e9c5c14fc796da2a34a1044af8f4e12ba6d7d4af1f8e2a34a108dff1c4e51c425788212bf23b546858daf20b22872097c67124822fbc3398bd7057e04ba979ce27170e2e9c4cd8b429a732d8c5b28b73164a2cec579868f1a71266e347899a9b5f2e1c5d392fd168636bc57d4413a5e61e442b288370826195aa7bc793106d53d61ee8e32a9b7536c00e54f396c63ba65b48b6d0d963ba276acb3d168e2d0c365907c9337266c76a54db8b9e1734a4754d98e46422438f548f8e8614d460f948e872b171c1ca885ca98f14d4a638c26872b007439f839529935324a5e54d78b6216b438f54c98b9e1734add9628a97b1c842da87229d8746949c34395803a1cfca5e94c31d860e548344ec38b9e4df40b08c890df61be47619395298f56ec391537d8cae37ec2c2937ca0d31e2c71190690df152f600e873f234a173c2e6948f8a6a00fc39153afa90640749d7548387ba4062a3ec6d10ebd51be3998d3e80b32eb45dd8b7116962cd402c8b1d2ba63e041a4892b0e6609044eb87110ff634caa31c3491da52fc63648c6117e151765b28b3b18a62bcaa29cd751b5150fe12087ad1a655086a108ba0a87b10fc2088fbb0b12195aa12c419082e05840b491e327b5506e0798af2a81f4fec20f539b97222d349cd8b36a7fb006c79f53fb8b9e0b042e68080a7ef0afc8038774a7ab1ff44108b7d2c562cc29d7c3dd1a5e2ac41d6539b98f62c129c4d3890df216240355393976a523c59b51f1869247c29c7d40510854e2637e82f50df14d965c78bad16062c747fe8b4aa6c70fc474f535590b6527a9a7c06700ca1e8299dc3210eed4ce64ea8d6aa663297454f8adb17d14cae52a8a9715a62fa297ac5930f3d4b8e59a8b4b06922cd45a58b03253f0eec6b6529196be2dc458e8e0b169549d6a92841c80b32eb459a8b71163a01645a54fc796762bcc5868b69164a0d247e3525b9702)))) (q (q (q (ReplayFast.packedGroup 6 0x44065bf8bb11d2e2e8a85ecb7f1bfb140c5d14cdda17a0054009916f2aa511fe2e3847f0b820074042808919b9360628c90ee88ff11fc7ed4d4fa1de2da24e1ccb916d1251e65c8b568ec71a44880447f976e11fc42b8b6e88ff17d46fe85c100f6539c6fe85c10bea2ef43298bab2ade0c7439887631756270c5d88adf154617d417d8d4f0d221a3403b89472aea2ccc2548b1b1f8a0ce43d283fb107244945a4847f2106108425e894f13aa3602892c3390f4a44948ed5575976209bc62e4d4f9386353a3b1c4430ec5335666a8dc6aadf12544295567905227f44e28cb8aac7542c8d18889084a12f2aaec425111137f632985f5239e0c7c3e780890d4f557439346a58ef21dec3b88b7c8ca71a9435386531bfa426aab0c85913fd37f642a8dfca9b31cfca6c4dfd8ca637f26f7c0351bdd4a0e40b9282a24f1d0c89342098f16082471150d19616454c868555d8b9a14d2aaccaeb215a2c2281dc815125222741cd903b0bf1553e30a8b52aa9333d45b455458846282aa65c85526b5353e6a78bb0a81f3f24261537797622e8c3bd8b7f171a2dbc56f8aa314c22ef465c940f138a273465286650cce33f46d089f10bf21a8628f87eb2a321b12329c5c10d42194c9bb807aa81f2ec45c68ba316fe35cca658cb8a6ef1a9435086a719bb33749bb4653892a194ca075541810a022469c92dca8971264a255045956e411455953fb95f62c549b98a1116d13b8e5d68ee30e1d452e3b98b008ec74fec8a5400f83ae0efc00747618ec21d8a90fd5092072487aa9dcbb30d962e92a9bce11106d2f8e5f192eeaa6b2d5c8f08b529f7b148c7de896aaa630f441d6552daa5a2ea2a8bcb492aae5604a8b8b1a9d0b0cfc742552d971647845d05527809604eaa92c2210df5548e644806b106e0bcc37d5519839e468a160c01305824da420b551387ce4872a88cbb117461dec5c68bb1011a2eaa3b0c7fb0ec112362468ac4aa1f2c7469f8b70989f289c6278cf4aa1b075425f550389de1c7a650c4631942498a9d0c7cd2741536e12d9294a9930844211834b24e1530e51683b2a94f0f0c575549f8c5a4d8a6eed0e321123772a3acd9b0d89517630d85232b95511e48d8776a87b27448a851e5a8ea2d62817cca5205d326630e873319314656291881104820f0407991e52329449e3e39126a84b1f14ab754218a6a5362947cc271e7e08b40348510a50f096c1ee893f1c65482e39e8b0aa30b535c27794d89cab1d0c77b4a29a51e28ba4fbd45d16c516363bc86f926cd106e3e38776825f007401f812f010e1a9c24b816710b2214c96e88550f46173c4fb801b0832107c2e3858d03f607f42209079022e0faca47853507061c8c05c87290e7e2e049b38ee91caa106c4c849f782ce125c0e3412f807e00744fb812f230a173c51451858926327c13092851a8220643904a29807e27dc0978389003a28a490586a5105a20649434a2993ee04bc1c4803f003a28a4352882d0f9e46124fbc859007d04be01f801d025e1a843528cdd0b9e27da9ead04116d93ab65b88b1d1ba62c0a66ec01b002614d43e78eac93ef00fc097801d13ee1d0c39f87290d4a4ddc66e539b96c62c3c5bc914f9ba62bd266ec015146e42f44ff95531d02010456a89bd0ef632e46da8dec93ef00fc09786a50d4200744fb914f003200443e7849519ba0c6429a872493ef004c9b487cf13ed453e01f812f0d4a00749bb80150d0104be01f801d1bca173c09787290e861cfc025920b00261f3442a8853102e20642e3811928e24e6c74a93c70286453a9e3d52903c1453e70681f903f61c9c20e85190842453a74ac04b1d294e6e0258161082207840a196050702496a905c01d0e7e482a9aac8552135482e2e7801d007e37949c38015158a42f4aa987a30f8645be4de8e978d9658c26f2c495239d04be00e8a29002652f40fc96291452004c00e803f0f9a1c7c29994710a32214ca5e81fd03f2095442a812f1bca3a5c20e842122de0fac1c180b9174a2e0472a89911802271c65c9354a2df319c8a7cb712bb22c7274bc16108224f6a6f2ca290026007401f87cd0e3e14cc08c94bd04aa012c0fe885529ae379474b81611cb245bc0f0914e9d2f195c74b841ca2df058472c81e1027937963188de49d2b4d0492d4a29807e007434089711a72473c00a49718f9a14bc38f46a39252343a0e3c085182100fe01f897102ce071c51486a2954333a46b946a3807e25c40e381670d4602146d7801d1822021c00d85351d2925c601f801d12e217342e785c7154204bc35a49719b5e216c00e8971007e00742db93c71a7240cc8b7500596e211bc5a545b78b6616dc38f4daf807e007480285cf2736006c2e38653241602140e394810fae14d46d7539b8b9e00fc2e685c715414d561ca8b7ca5e71cdc5d3520b80260b0420f83230a6a3ab2608cc11083d468618b83130e41429e65c8ba6a0670c6418e8720a00b00fc00e845b0112021c9c3865304c2468274ac01b002e021424287d71b5d39ae7c78ba69bf714d438f458d9d2e37ec209c0671d29041e9798b68807f00fc00e8413020e04bc2c689718e7e527a2c6c01d025e52f40fc9629293d04be2b487c51845041e42d812f082600744b885c7002e00fc044808708c2129413094bd0e521d0c39f804b28e23f1c7388161082a104432681e103fe) (ReplayFast.packedGroup 6 0x124c0ae85ab0b622e345d59309177a544492e8e7102c219346448ef309ea539437d81f90766148c0748f9c801f0b9c165400780c2170403d8b4916de11fc329815d000e0ed49c583bd16662c6c221827306fd001e329847f00c2170403d815d171a2d245d8800713a62ec46668baa800f165c2e0807b17562dbc5c69309177a329462a89df02ce2ccc2218355133a268444e89d7117e26dc8ed8b1b000e2efc11486ef06fe02e41f3800f1601001e5b780070d22400a1aacb33088617045d58b6f0ec6001c3998bbf163608a4377837f01720f9c580960501e6003c64a85ff116a11843829542800f001c49589d71999001e59984430f4a1b445b785c116fe001c3f787f3270a0d54862839b1602090458d85b584520f9c1bf435595be2a8c31a846108d645a464a905d10e60a840b4894312fe34345f784d927f1001e59983fb16de17045bf8adf154629843ea8ba3124a118400381710cce32242ef894301722fbc11586ee800f1e94003835506a616d44ed89d510fa27cc44a87e11f861df419884330979001e3d292f10736001400390c904923f0c4ea89f31129249664a8161191237c23eac4430f4a1b4456f8a610ef6155c3748b1b04020dfc1f38b0103ae38e4604416797561cc462a859717561e945b78b8d0b822dfc56f8aa314c24c245de8167133a26846e289d7125e22545e881af1c9244d480d95a51799059e5c685c116fe31545de859717562dbc551930918ba09048ed8c0d1ed2201c3d28be721ca27544f9816682bb1f540ae92ee912b0cdc3bf87e2896f12dc36345b5a192302c5f34167a09232443b1846b179a1f843be8efe82bb125c42940f78492351a030c85702ba059c32985c1177a11fc5c68bb116de2d74414806113622ccc2da834b08462c6c07b92ef0f9a566c66c894d12a21cf449b8dc5080e37b43aa915081ef2ccc58d85cf16de126c42987a30e7a03da096c423069620a423282af205a336207bc3390846470c19c8a111602042464f892480c317045bf8b5d16de2b7c5518a610ca611fca558ba30d962254599812d152a2c6c07b92ef0b2e1f34acd80ab00c20ed45038455207220ccad84a078b82334c5bf40ab8ef620a43d582af1a7e566461040618ef60ce403080ab179a05444a783ff939232e20a8c17b2ac503de19c877b1052126c42987a31a7e27c44fd89df10fa30841fa8b0124c60ffc50840ab9d9a31843c040618d961a440e784c3129e254c4e48da10f021b9c3748c1b216a13f42eb806106b2054407b80aa825b4a7424d812c912b2d745b785c116fe1c0c23f86530c6a313c58d8abd112a0ed41e28b0125764bbc3e685cd197232044e68105007a30f46c08d2a912b2dbc211834b18762b7c5518a6104b6225497792bb28062c0244acb6f084620a456f8aa314c2165c3e6959b1d2e32e44e289cf139224d449188952275270e3d58efc8b6b2f1435385b5138630924d8c15d0b9e059c23f85cd13624e1c80049b18b82098411181ff267a0b323adcbc504b61a9c95d8c248d4f096c966412da53204b480e43f5821254c214ac039006a17fc547412d8b8204b4139c21b270d04b694c825b27ce4a941e79187025a0bbc14a415d8ca611fc0b393a107ea4bbc5b78b4902ba4e2c1de8b3313622c6a0aecbb102ce2d744148b6f1692118c1a88b8d0b822dfc56f8aa314c2194c23f93a107ea4bbc97b827313620d1458d83390eb6281c4f989f113f624a449b887d1c0e0e7425e84c3046e03a421081cb0d4e213c0e4814702ba103464482a1106e2fbc11582f8940f2c6c4d6c33913591d6e19c846308fe4bbc0ce92f70f461eac3d486a7179a08dc721892b125237144a7817b2ac61df439e87ea84e72ec45ae882916de118c1a88adf1546298459989c3100e108c58d8c3b220e0ce466c95ad1416457c93889510dae1b64155875b04e6371443195af0fc106d6449886301f206d24d8c7411d3a42344d8937c93871d0474e937d02ba3224a9b95229363057464443f58b8252ac0b392f716fe2ec45a48ba316ba0d443659566838f251c5ad418f93862db20b3c6530b8211fc0c7838924fe124c3d187cd105a059c661841f1822490441881fb1ce2161437f9100831f11fc2e081c708c2125c4d8884f158a3b0c50383f5031e427c5bf418f809618bc8b881e1031e173c08c9280940f170422185cd270e088c61386ef06fe539450383f69363071c24b847f0b8226c466ec7a30f9a004466e4cff9bc615324d8c5c11cb22dfc221847f038e125c4d8922d0b2e52ac23092f7177a32345308aa315be2e345d88b6f174637f436593771972405c6698691139e199c33286b9076a33fa892d1a3098539664d885c108fe071c230849716fe48b42cb92f7177a32345308aa315be2e345d88b6f17462ccc6fe937719724e2c80b8691139e199c33286b919fd29f612a94bc9363170431781c7092e11fc394874d14fa110c5bf8e59083a26c437780b9177a2ec45d18dfd0d961dec4324e5982c205a40f0930705220a4c1c091712c0929f6329874d0b8218bc0e3849708c211fc5bf85cd0b9e2b1408c8a7d04aa1c9c2d68e7102c2396420a81e103fe0a4409f909f971a2dbc5a48b33213e2c0254aca951635071e2e785cd0ca6214c3e6847f0b824494a6394e525de059c0e3841f083207ec41886fea24b194c42987a30b82)) (q (ReplayFast.packedGroup 6 0x30365b980db01be2c7c42e8c5d191213d46064e5997062e7432d8eb726322e4472c8d7309ea57544db4e598e7a2e0c5ce8eb70cb631ec9944e3981be4c645c180b90dba1b2c3bd8739137a21924e0c5c30b8a2702718cd9b0bf938361f28eb29be303841f5862d2452051260cc3bd048230646b54cdd844612a46498baf0de633745c18c3b255234365c88eb72409337619c86f30e5208ac1118c93173a2ebc1378e17128616fc5b08b911d6e42fc30d85232b9626843d1845d125e557c86b8e0b20f22d32649c5c1003931ee19c873d0e7e1bf437c82010ef21fac4f989f911e636845158d69160a29b475b4c5d803a1cfc03086fc98772e0c32d8b9d18ba217a606c26f00962a445c18bb9181a1fb43f98c3b18bb007439f80610df530ee5dc873d187626dc4dc898f12de37142ee8f730a8a454405c8b050a321e8c1f58c8725122ebc29192a9172130ee6b486c71d6e072c0eb8b0507d636143158b4d028a050c63f83bd017203a45d785dd048243fa606cb8317722c7c39e8a91181a35a46058dc5138e45442a287a30a32321c5d7801d08ba3adc3b793bf24ae4aa2606cf2f170530264c88c55138e26d42a68de30d8d2f865c189bd152230245f08b9c98132c7c5c18ba710064bcc4de8a91003a3a3404d8c09181619642e685152bd1302e4c885db170530266e291510f4655dcabe4be1963e4bcc5d388030cb6176c933899117722e446e289c722a243bc7b987a30a322c14536874925524c143b848bd8422376c51d80c30196433a348c68d21620072346c3dd07da1a3401f8fb516e60fa459b8b4d17060fc45828b61084631ec2e38b908d1b0fa41f883ed173a2cdc5b98b051706075c32d92bf0c4632da2a1cb4d16e62c141df81d701e617d47138ae7155629a45f08bdd16c256043b990ad124e24b449480b90d1a1a4465288bd12b236844a781290bfe260c93184bf179a2c7c210817f07d2558c1c391c70a8614fc10082290dd62e9a5f1c38122b6038417a806a97c33ed45eec5c1007d24560f482ff05b2093448a833a8a4b093447388ed10ce01dc34685250bf12f460038b54958b213442781c89417401c37f822b0446481c2c3806a8e4b2f5caf4419f92e2282c5db85c116fe18840cf8007279e2d243948b7f000e2ee43418bb11a6e28846d08a1d09521cc439e8d6917562c6c36286670b8e1c945628b328e4b201c5dc8bb110420d247c4889d12522a8c5308683154a2e34a5185fd0e4a314c48680f903b21b645ee419f96fe18840038bb9279e1a0c5d88d371442368450f8dc5143624dc50e891d0f4e2d245dc8adf14c212a46b486c50fc2516c32c86670ef23d9c41b930b11a610842268b5d16662b648f8819f03b11c960ce847d01f61ad41d185b3046e1c92562c3e124392a563b18b9094172e8c5d8800717724f3c3418c8d1b9526f65c18503174d26ee365877b261e34da4b8c00710bd1f563658e311771194e1df8b0089cf1f2cac2449da5ba12643ea447f8e8242320dac0150022004c4de410182020e6a003c5c10ca611fc003801d036a12744b887d50b8e001c24e85c1003a06d43e18c870ca617344dd8534893b171c2e08007025e11fc329801d036a139c24e92dd0faa126c2b48e8d2aca509224ec4e70b82001c329801d036a1f0c42c812f25ba173423f89bb228e127429a81b915aa1c7c3a188171032446c0258143002e07e470694a0836b171c0da4a07923a01720dac1b5000e281c4b8c5c1003a1cfc4b894bd184e173cadd4a078b82001c00e8c93036926ee2e0812f003a249642c93a0836b171c0da439582d62c820dac4e70b820e543d181b5170121fe0cc93da89df13bc29a470588c60edc1cc41b5836a2eca1cac007072a021c27385c1003a194c42981c30b9a173ca47853500961c9c38f95bb102e2064ab58e0d1d290e562e385c1000e04bc23f870510b2127442784e7003a194c2e685cf158a020c1308fc71a5652f44488519102e206402583af10fe44cc166921903fe08d41c080b90cb251c49ad8b810bbe264460089c7072a32e45d2487f8cae578c0c3922a8e0b001c2e0801d08fe194c66e885289cf2154003c5c7000d1236a1e8d6a86ab2dac8a88b1684e7464459e415189ea177203dc1511799001e23f86530b82001c139807b25ba1f0c24685691d1a55c43bb8acd0e4e14645db85690eee0a842308b5d0b822dfc42b8355124a20bc5b790ef16664cdc4b6834b0846051ca17448d800e09cc32985c100f62ef423f8bb7091a2dbc3ea8b4925ba4bbc0df81b90b9a11843e18b5d171a17045bf87050a9e15941aa887f1006139c599487fa07255dcabe8bd7033602e406d914a89cf2d241a88b6f25ee2e349c58423187626ec88384e686ab0d545d144e7884632b41b8837318aa2b7c5518a611d9a289c58d82130416567444394dd10c6436412a887f09cd26ee1a889271c0e08dc859438f98aa32b41c785da891b4b743e1848c81ef1ec407b49b183fa0992492c5690f92021cab887770b9e2fbc5358be1266d22565b18b2720622bd23ead2dd0f86126c5624705aaee4d5a1aac78b2abe53948fe4273800e11fc4dd8be2836b3a5c5d241679116221c43581b501f241ca0aec86310d6221c46282ab085205642054007800e2eda030c2231ded001e42b806117561cc42e0847f000e018403d865324fe) (ReplayFast.packedGroup 6 0xb8494d880d14b600c442088230b82261a018c013002200544d1873705c24a6c8c58949062200c450e8a1f144222746e28da122a2516c7b88eab0d7e06844388131135e19a2740c0130022005402094d913461cdc170929b2316252418880310ba6200c2819267130e001c01f8fd313121a3c4068a5b104a36c44208a1d143e28844c7896f113a37146d08ecd1ee63f2c8a881a085c34f1440b82e122424f1431589ab0026005400885bf1402462c95a8ac9003a2b4432d90e31d020f04385909b13fd438e00980150022567c01d909b21c5567e40d93c4ab3b26dc4c792bea56b004495a42e1802600540088d63278a18ac4d58013002a00442df8a01203a28dc61b8ab90192462c4a4831107b20f744ff8e8103ae0ce4022873d188622ec45c8dc5138e253c4db87eb22a2152c50892630d8a471c170830d085e06c29e2d3550022004c00a8041203a18442e386b2a36b03cc89b91b51f95356e6ad8a24a317462c2df861b253531964138c64a137216c84d518b8026005400886211401431e34b90c6a22311848724d4d80ca0afc84c414ba37211bc25f84c305b6260c362814b0d8d2f9629192011405259e5c78b030c3a462a459d38b0bb505369e2911082930f0c19c8211101e11bc67b83491aca2874938823913922474486842d085e35341ba86cd17c9048e41380450cb63d5431f8643136e26e42a88553117225bc6e286df12ce25a445995991112074c0a680c7029204ac09183c1020556663bf8fb69453098451455838d1235a2653c5030e76188c6538cb8a4870fac6c28f3b03724f1a880c7391ba63dcc4ba896f10fa27cc931883f22a111e65678a9314a20fa43a18391103e2be4309862900922ddc8168b412b322e5c893959b173a203c5cd885b16ce4a540eb92430cce1994ac1847916aa110c2e59100ab3721545cd55999d2e1e9cacacb9b10aa2e72ac1c737159e2a4c5288a1d143e28844b78dc51b4243bc8dc86c50a321a546898dc688f311a439b8cd108f211dc8d18893110e10943c38a4f0981490e28186c7242b3ebc4da51f7990e47d690a87228d032f14298825b0e8252f435391f70d02327c8fa9242aafb163c1c281990be219eaabccb5315e24e8489b8929143a330230ccb4d17222e0c5828b7316c218648565575973a2e44ab8ceb728ea42faab7c3dd1d3d1ee62a987b90eb9559e567800715cd55963478685169a001c5a0555f969a554c3448eeaaabb2bbc3138b09151a1c2c32d85bf1679554e5a28b4d26ea1eb434488231081550e8b78c988e170ce4398804503ae1b1c4db89b911e625bc6e28d4b0a961c2c3834289990e14c439f8f7903f20a24947553180ca19faa88d22d15f5109e213955ca9cf2eeca6ec6891735531e8fc876e9a77203469d54a1ab7a04aaa1ecb71151a418a8c5cb0316e2462c5a54dfbaa06535c6fd54378b9a3bdca17c2611e0528a651780ad145150ae2d78ec2a84b17342e7868104aa3c0a8c5cbbb261a462a831cb03163a2dc45a58b9b171e075c916804501e6418a7a6ca1d12523c2a767c04503ae22e4494896f025248dc2a58f731e9a03ac26d8ecea4c32d8c59e8af517062d449308b769b4743fc5818b7116962e045dd8b9b03ae188c3448da31449500e5c3880316e94fe632d8d9ca7cf107420b81bf22794f9623084171f6b3ed480f942aa743390c9f283a095132a245c2538b8a062e92432c50310c94e165a0846f16cd35be57b8d6f16c94df680f8e42a6ef0fac9e39526a67b18c463f533b8d7604aa99bc58f00d5257e9048bbb2ba621022d0c95f12c6224c02b85a128b51a8e67b846f0d462872987c689168146c68d8880f260946c670091b0a60f38aca158842a36346c4982cb2115de2cec81e8b38a57720844118b96a50350cc035525d900a0dca818cf15206148b607988150c3a41c2915c62d028a05042f990c183264302548ca91177148a686c91bb8f0a46ea548ca91137a2e9c97989c9170620144b7898f15ce2aac53492290a9a2ebc9158f9718621e143c38f692b7e1782915c043100a263c4e48ae7155629a4100821104262c7c7ad8b4d24561b9c7b485e11d9a56fa915c91d131e2b9c534877917764d8432c8f67106e220c21091f1008d48a65c1898f0e0600745ce865b26c147f62108805131e27242f085db06d6196468c8f96a38742fc5ce5191821a4d028c3cd85099a3cea8b7c96b19fa42fa8a5c22b00d5451e8568b4ca27707e478151338a32321a3f1c51d0a422f3a0d0ceab0d8a06847a481d911a622243c3832b0fd50b6661787e313da0b641388214a04340845bf510796f2196c5c951018b9256ec1bf50ff9736196c5c050cf965a2e4c32d90baa13f1b644c0500187be429406f862d23de207c14582930756384c8008144a05b1d0c943501ba162096c640874302664a5280bc0e91901334e4018cd2a00355ac9e34f9b8a06200c6528c551f2e3cbeade85e09dff2e0ca0c8e769dfb39aca1b456fa9ae15ba779cacd26753b0e0e286ae9d2b163c33d4e718bc22e0a72cc29d05360cfc1194e39998a2f142448c1c8d6b2dfc81085de8d5f1abc00386b497cf2eac5f38bb098bb001c7cd4c3b96fe2e645c690711b36458a19ec21b089a4c1a12cc259067a0a72196c32d08ca3dda606cb7301be036c05c8b1f176a2ee471c8ba71cb230345dd8c891875))) (q (q (ReplayFast.packedGroup 6 0x4f9c568801b037e019c25084a50eee02242b641bb83761acc4a187970f16110c04582932c0a534c00d80970446206461341bb8526110c72686b312861e2c045812f10aa216c1c086ef07a620641118c0d0b9213c475b8e2723ee432c0dd9321280a344450e889d13aa3ee491e408b8d66250c221808b19121e540708be30dde206c37b85f28117212435989431456022c14e89430ef2215442d82931cf616fc2e08ac91d6e170c529881918ce338c78193211a3a4c6c0dd940517b23aba73dcbd70f220384289429d88860c640fe8e7b14ae03845eb408b90b6022c14984431036205c1bf8be3009207ec8f1879105960c6414e4a2b8d66250c2219169083a06fc51583810b8244326b1cd0515f933763958710945710740df881b0b8617048868d770be52126359894300ca0bac2e08ad08d6721541498443105e212491886b31c2e0b9c2f583848d6721fc0fd82e7181a28ac0cb86b307022064627c4ed0df128ae071806b0702295c2c788190df12126336803e8d6701940cb8a568527110c1f5838101a60dfc851812f01b62b440fd8c0d05ce01ac42d8855052621243598eb71c4e313c04282cb17ae158c3b787a3145621043fa8823270928ae50e898f08860fac1c080db214604bc0698ad106fe07ec173885b10aa0a4c627808505962f5c606806b1286163c04385630ede1f6463d88170df219643598eb7109202e45154c7ba16231fc8f14c4f82da49d42528418981b020c040807f00211ace1f5838101a6428c097862b0b92020c03f86b32969212642a844307d60dfc851812f0702036c0698ad103f64aa44244ad188862b42424c85507d6110c851812f173a2e0c5c88c4f10b621545b9844307d60e0406980db214604bc1bf8c0d163e2f5c4a192310cf6163c8f186f90e7e3372149c85510b6110c1f5838101a6036c851812f06fe0a4c78981fb05ce358c035884917222e0c5ce8b730cb6313c8f18b1f1912142c37c8c7b19b9313e7268ba7146f200c933484988860fac1c080db06fe428c09780d31e260b9c03581fb1ac6215442d82931d6e28dc62791e329060b2c5eb952f0ac61dbc3d18f1b083211843fac8490fea211a78dca6307ea05b2789c44322d21074248816c989f110c1f5838101a6036c851812f06fe1f4c7268223045632246b189430a16161c37c873f153a44a4084816d083244e423090ed0edd28de1f58443214604bc42d837f0702034c14988551d6e036c50e8a21113a368451b87d3044632246b189430a16196437c873f1ad2512251bca1d131e0fac22190a3025e216c1bf83810526215475b80b9146e28ae62788231455313e5bb8b93170a1854ab64a37943a272422183eb0702036c851812f0cb2441c4a18bd7146e2ddc65c8b96946f0fac22190a3025e441c39b844307d60e0406d837f10b6313c32c865b12861de45eb926f1e2628dc4068d8f18e93c4e09791070cb6110c1f5838101b619644a18bd716fa1b2c937882301a6285c42a885b101e28942378a1b1cee277c934905d2496423a627c8230d12110c1f5838101720dfc50b885b145633dc627880d22262574740c9b51ae5313e3448a37189e0a4ca0194710bbe396e6748d6898cb2a746cb8b88989f208c344949114b7200c4ffc9ff1ad128de5ba8b3d052729b49218293009528ae5108da11436257422183eb06fe215442d8643028e107493a841923c61afc1f5861328e229b41458293106a55ac2524a1790aa216c2218b7314560fac851812f16c62d9c32d8689142e35a2515c85b10aa2dcc5798a2b14b62d9c3448823146e19644a18ac914a60f4c59d8c4f101e019c03284a101c24f5c11785bf0c922d9450e861d2099313e42d885516e6203c41186891f2a210450e889d245a409a529c44306fe0e0452991e301c22b4692691689593110c1f4926928660e045f180d901c21e44847816d010a06fc55cc2cb22d1296e42d885516e62bcc2e08a2a946f110c42d885516e62bcc3448f55142f208c34489b5136625746258a1694572da40978b6316ce1a245004a17a226190c407880b028e2cec5b5841d07a640b48f1837e9403200c32d8f5513ff33a470149af9e0613c439149ab99121bcca7649a394563c4c7b9499f83ae189c363498994da490c41a828f0095261e3448e2c9293396c5bc47bf8ffe0d341a7886b1e86225c3df8710905b1e94a374669904e3f92188c78b201d0b861788342836b1e44abd41a1813653fa03acbd7106d010600892ee807709044218d33143a1ffc99c40319022285c38b4015901a04c434b8f1a8027208c34b8db280230b8494d918b00222b2439893551fa61a3c3d69201197e1fec6d940118026004400a82e10062523c4cf40318026004400a804129b2268c170929b006200ec7e9800715a21a146e99560807700c40098011002a0104a6c89a305c24a6c3478dd3221627fa018c013002a00447408a01008253644d1873705c24a6c8c58949062226ac01d8fd30d1e296c018807522e6147c4d989ef12d6140475591b922a2516c768403b80260054008804129b209bc01d8ab9134628dc56a8859034206d44ff882d189e2622018c2e125361a3c01841a186920b8494d8815002a004c008804129b2268c51b800715aa2b4463281b480770b8400a8013002200ec80e90f3224500c6009801500223a04500804129b2) (ReplayFast.packedGroup 6 0x196433c885518aa201c5fd84f50c2a3da45728c9112ba389c75b8833105e022c26f882315ce2ed41c7842d0a2e19040a38f7d12fa055c46388710aea3b3433d8ba700ca2fca4beca951b36306a28bc6150aee137444385170ab216646dd9162871f2b9c55583b718aa201c2ef8cad06920e3c02e8ba704021d1471144df98aa18547b48ae5100e2fec4ae83491302190c31f84df0aee1afc4db8929113a44d42fc81570a3e25f2978cf3114493d4e5b28b2516763d4c57952ef943a2892972cb2121762bba95ac9ff219f2bec8678b68a557396c69352a9936a35a2950c9271332505c978529f96562d9c85d8af8a537125c24a8040a5032ddc5ba947121d2366c679526793ea1afa926c6d10692209c62f524b933e2dca913c12f10b619e290ed0e71651464e1a4929ea2232a1435a495f92be2eb2885cbaf16e62d3458f8e0b16c1181e1e99119045243cc8948ce30c0e0452879c3d3225202140e1826720f1077ea9481de9efb0b1c20e4ea983fe105c11b91109bbb4a540428ddc9cab06dc0cd4d178082097c92a87c70649295e58287a715fd0bd617a822e8f431d0490e47998f86307456a444b81121f148c9433d867a02b43cc83e10896295c6c38c6907020bd405892270f411da62c491f90ed1295e22592691caa0f843a1881f0c26216405687991a2e1e3403492690e86295c94380b917024d6c87f8b9b0bbe262c6258bbb16be2d2c3448adc9a2f112c05683e106fe3df417a87a088f327d43f3444b8e860cf4056879907c21de4225900708f2173c9da8ef688f34d6c3a184c7253a10dc1f0881f0c26216487f8d170bea012488582011d52462c23c90f30d1231028c5cba70d122e4a879c5030bb6264460087371f2d3aa69048ea9160a2e745c18a01174d3aa687f90f31d522e945cd8a01170143ce9ad90f29a2f482475b8b0317022eec5c78b4b2822345c629433d815a1e6419e900723161d0c8d3923126b62e045c78ba524ce2e6a918c7432849462e0568bb6890b121420b5139890a0102879cb81143a1f564c788b2867b019c032844b01b64b943d040ad815a0cf43c8879325c10cf61f0844d0702215c1f080ad10b611343cc877901b6034c644833d295601fc87993cf22721724a12837f1d6e08045d18bb1191a1f5289cc799015a036c069833d00fe17243cc844d10b602b41f0885701b63224069833d0e5201fc87993cf29561de42e6837f1d6e08045d887d5174543ce12d9299005e43cc08680e9270614bca3893870e4e1e8c869cbb9171a00545cc4a438e4252f43eb40ad815a172c22683e106fe086c35ac5c900fd02b635a9299253a318c05690d28d6b216c3cc8a430e8211341f09139070202e435a5139889a0f841bf821b2243173c5fbc5cd00fd1ad6a55945716022d245c686b517322fdc91650e38cb62d02521c79921c6290c1f085cb243a2f0c25080e2948711341f08bd72242035c1bf821b0b92290a891cebd1081448622683e10701438e22683e10702438c5eb80d703121e6442d885728ae11341f0837f04363bdc52184f10e3e1c8c3b5825b083a4132871d0e3089a0f8490e95e10f39438e3cc806707c22f0c05880e28f330f842e28799089a438c1bf4799810616442e28db90102095410d81ff0f321dac4488bb6a2170f843a193dca1e74aac94e50ed87c20e041bf80d921c7086c040c5c300ff01fc040509b943a21d2041c3e11d661124940408181060204020504d97722c045cc8b4916ba2e3434b8e4b15b91da63b4871ea04f17cc2df8632a03b216c5dd500f900658027f9c69717353f96412882b1722001c5c24fd396b22dac5a2958115f93e5657b8b1116ea00345c34f4395f61ce45754f3b97261ce45894f1b803601a42c892069e272d4c1a88b3e9d5f0f4479d4e8783f20992726cae9187204c268ec825105634465b9800716cd307656687768d571a9c340825b178a30740e183ae8d531aac3548040981b204402f4ac98e8a4a1a529c743018928ae34b949a942f2d3459f8e2718e91eee39e88f5138e352c74385488edb126c0204293970e2da49508b568117022c2e28292853b022425242938526022c058876c85270a4c045801708860a7450b87bb1fce1e2c00c80b10702206463e86f8942f02dc04547bb88861074a69806500d20bac33d89428edb0a4c04580170886295c03480650cf6487a359c3d307010a762e2808a852721545ee41bb8c3a3672045c8550526110c35989430ef2022c09781bb142e0a741bf83810172038cb0280670942107420c876b058e1db48f18c0d0f7612449d785c909e21ab49e447bb88c208040978a2b102e1724278871f0f7528ae1008c7b0b921eee37b87bb170a2cfc5c88b8728061cacaef8a248f771bdc75b93010f762d345c18b9d27f22c123ddc7bb16ee2cf472788230f5a00523ddca2b16822d0c32d8ae910061eea515d1b515f62be44018de70d92208c8bc87ad0726005237bcafd14562eba14ec1bb142e022c09786b312861de442a885b0526110c1ad83b507d20f4c40c829d070a4f6c05c960502e2128420e927508321dac163826508c21c8460685c92926319c37b8afd14572e245bd91b516891bde75b86f710931eb43fa46f7a602287450f89c9131e22e44b7889d1b8a551c7f995552892200c6f38ecd0f5a0b6214ec44305ea478c1179169083a)) (q (ReplayFast.packedGroup 6 0x4f7610e8e2317754f16a5e87231e064e549fe53b58036005cadd871b0df54ebe5c1801d173a196c5d7898917224e1e85f9361913a26dc87453558e561ebc3f0429d810e0a7227dc86709f6222284ac351212a390a99cc7710b621dd2749c7c51d254c862e485c725cb1dc43bb85890ad94a7ea318cf68d6b172c35a5145891e4512913c3390e7209fa8d0c62d07d6037c0a04da983fe09ac39f8c7f0df60fac6448da8a32f2ebc39a87a523b62eec4ea89f310b644468a88b72a15f196c5ce85d3166e2c1431185c720371864686c3d32759302e0438089094518665c8808b0c312f8659b85d316e618846868a6d0e521d0c39f8b1f174e26f44018c0b1802371465c8ded176a1de45f04d0d8c42174c5b98049160a267c4db89b5137223cc4b78dc51a1a2e9c4de8fae9a1b2cdc5b9873f18522c7c23f83e904521e5c14f91a1068530a619c873d1bda1de44d146198c32150c75b497b8e7a2dcc19c8b910d0a196c8b189b5137225746e287e91bda2eec3bc87a30c6a022c5b08edb0c7e153c3a9876f17690d865d78361170623fe00e855b9a1a13f632d8b9c86c32e445d785230e62186c5738aab14d218b49b18ba70d9220142e08b9d1d6e55d485f81cf03aa315c4cc899d0f621ebc65289c7179a09a4280888886bb3c7485f41f18d9213f4282802713aa208c4058e370f5a280c4869501108207c450d8a1f12ba277c6e286430c7e4124054859910d623fc4bd85590ef6162c6108cb518510b660f8872b0d92200c330866305b2222c85783790dda08541b0835c85b31cac134878705b10d760f8821506920d742ad824a9f172e7c4018bf298371fb460d497d803a19645458ac714922ddc5bc8b7b0d922e04045885b10aa3d4c5a88b6317061eb446b880b28d2287c93e8dc5039e07544be4f5390aa1a245c14f1f81d230da740c803131e196c70140f7902603da320c6410bb22cda3eac855166d1906320885b0faa361c59a47d590b604bca6e935b1ad218843ea89b68c8304bc72d86410d122cac0458b9a9cb72c940458b708c8320e409786410116217260dc80b17e5190659588231ad226dc4d9898f189633dc59083dd0c42190442088451fae1184a7a4641901634f459786ab16590e3e09786590cf2022c913885510660e3c5938b2b164a2cdc41186891ad226d44d9895d189633dc5909113101640b4597438f825e196433c808b244e20bc320838f10aa3a0460d88071cb6484495a85db0e8a465a740cb73173a2c1495f8dbb98aa26d44cf4c1b8d122be43448b67133e54f44db438f8c820e3c097867910aa489c32c826f07e218ac1c88e9f21621ca460d918b1b761a245b38b950f5a188428186c920fa1e1c3c28c0926c136ee4038b73175e26f470186210d92376c502821319231e146044c1b825e306c54889b71ad1306e3948c1b16ce2e545c987ad0c42202c2818fa5131e4d8260dc807104630d45f9880b109233b4a7184610c9244425f9c9ff173d19061c7812f0cf22154913865915162b1c5248b6316ee2e0c41186890c820fc431583911d3e42c43948b7916f61b2440587ad11ae49f442081cf03aa287c6e2897d9ee2371a320c12f16ee19e442a8b83244e20cc32c86410d124fca320c12f16ee2d8c4da89b312ba312c5128b3d07ba520c889880b00922dec3a194da871f04bc33c883310aa489c04586591d6e0e3c98093f112fa2fcc5b18b771dc22bd40eb864097e73adc94f8bf316ca42ec57b4bf397e628846d0916297e7203463a8ae908c22fcc1c4846f1ea52fce5f98b3b29ea3e4a5f9d0bb25ca0f7471987ad15f925f69808aed16562c9459481d7101a190636089b5136625746259112871f04bc33c88551d6e489c045865907e20e3c5958b2516522cdc4068deb144a31d45748b211fae1184719438f825e19e442a8eb70cb20e3c4be8bf30c822dd45c18deb1a8919063a1812f0cf221547138eb7105e489c32c86411836137e5c28c3509bd306e4038d73136e26cc4e4898f189632e45fd8d371f1519067138b41167e2d343208d7297e725f41c7812f0cf22154913865917e63adc60d8c65240a2e545a292f1175d129620e8417037e12925f9ceb7192125f61c7812f0cf2215475b92270cb2520c5f9897d19234a045bd497da62e3adc4be8c65a62e1d3c75b8b851722209c61a8cec92fb48145ca8baf21d2190665d8a46871f04bc33c88551d6e20cc9138659071e520c3208bf312f9306e5b2920516d52fce1f8901a92fb3adc4be9205170a2e444118d691976319254ac7ad18e925f698b8eb7172a2e245d790e91e6226d44ae91128c834a048168b7a871f04bc33c88551d6e489c32c838f16c62ddc59e8b75170637ac512438f825e19e442a8eb7105e19641c78b41167e2d1c7989553142e1d0c3d1876f0e3e145e2c391f8871f04bc32c92270cf221544038eb7105e0e3c5b38b85173a3a0462a8bfb09ea37ac2378e8118aa342c4248b950e861be45fe8b92871f04bc32c867910aa046c75b838f2551137e5b28a2517210e3e1a48807025e19e442a8e271d6e489c32c895d071e29345478b6517220edc41186a31302190c31f8d65014a069c07f84e503e63c7a1c7c95d18aa04bc32c92270cf221544038eb7106620bc0458bfb09ea0e3c5b98b6d1046190c31f81470a9e50047be8bf30a062da21c7c3fb025e) (q (ReplayFast.packedGroup 6 0x215458f885b12f650dc5ce4619a96a1cfc03e885b10aa4c6430c83eb223252ec58f897b1dee2e72a5dc22908fe322441894eca96b007403e88550ab62eba994ceb726514bbe22a8c88a0271ad45c6494592524bba21ac8892026223c4a287f30fde10d420481532925526e3f887ef0efe0aac3af54938fe61fbc443888f1df6224c4a282af086a101aa3cc0db28f15246069947987a20e02a2cd57d106d515e003867aa8771bf42748c26a867035c1c2539d8f2e4e72a13c51925654fb642a93d0a7b708dc9e253b18d6a1724b0f4809ac0a0e0203ec07d170653145bf40f587a64ec203ece3d16c603d45bf807d16fa1e9c9ed8a1f1b8a202439f874316f225247178b0e90134f6c50f8dc516fe01f45be87a710122de44a487370fc1202607a880927da50668d286b4a7db2dfc9ed8a1f1b8a38f45b1807d16fa1e9c524c9ad161d20265ba868f01ea20246ff8b2727b628846d08a1f1b8a287444e89291c7a2d8c5bf807d16fa1e9c5248ac715161fb43f794711b623aac2fc86c50a32073c3918cd5046e1cf45878bc523ce2cf2404cb7517024f6c5108da1143e371450d89df1c7a2d8c5bf807d16fa1e9c07a8a49158e2a2c3f887ef06b6022c5a8868f28e236c475586c5039e335439b873d16f22024587887308fe0abc3bc875ea7b738f45b18b7f00fa2df43d387ed1b6e34dc5a8812f24d31a245bb52619a8a42ae6c68f4a9c6b216c9ad411181d2005207acb8116fe21545c18b8116f60444587801d01ea2dda136cb0f167a52ec1364111822238d2834c99f03ae18dc3624f539b1a34da71acb7b16f21cac03e894928f24d6c6ff808b16a21fb442a885b170642ac5b141119c6a2d8c03e81112ade184c00e8b7716fa1fb45c088551ea62e0c69b8a1d113a51243a2801d16ee2dec8d38af503ae27aa088d06927a201f45be92612422216c5b18b7b15ea00745bb81d7022227ae34489eaa4c341a49e88b3d0e8a2dec1f8839116ea148c3a283f107222dd403e87ed1d3e216c309885516c651e44cd8b82a0d31d141f4822704523a7c0249069026e0e1a834cb811fe340e43ca811e9c37452c1bf407d80fa2e020d9c09501ae057c1c0841903360f94b0a409587d649da03ec85b16c621545c1807d0fda06cc70d8b791bfe1cdc0458b51012a2ddc7f8950920d255dc90894710f461f1c6578b0e9fe302545bb88551706216c5b1807d0366386c6ff808b16a211a481c8b790e6e1fbc3bc9261161e37b44f78c4b19823fc2930c74324d23bda855cd8f1b6d41a60458b5110b62d8c42a8b832a121964abb87a31b6e32bc5108b0f1b421d0c4cf859f18a22bd43158b74995f45446c68db6812b01f40d98e1b195e025270dc73f1a2a388c3c5808b24821be441b93bf071e3fe204acf5310b62d8c42a8b830fda2de46ff8737011640e45a88e2d143e28846e28da10d7e196441b87790fd61f843d98094995f3d4c03e81b310b62d8c42a8b8314922b1c54587f30fda1fbc90894710f8e2c3c025833912fa1cfc5bc8dff0116490c5a894191c522cf450d8a1f14460ef46b2895d1b8a21f411e81731a12319c3f487eb0f661e14ab18bcc92fb29b48348dfe8f8f1d0c8d341b390b62d8c42a8b830fe21fb43f7801d16f62ddc3d687311ea603d442088d7161e287c5108dc51b421c1c3f08779012a184c90893631bfe25f4a84409594922b1c54586bf0d8a3d0432f951880fb2e043e3801d16ee2dec04a8dff00fa2c3c42a8b8301eb1cd43f687ef10b63d4c5b183390f5a4c5203ec7910e8a1be437d84f50a16087442a807f1706172c398807d16e902565c087c7003a2ddc5bd857514922b1c54587f10fde022c42d8b5116c6025459e943b10aa2e0c3448ea5143a286c50f8a2313aa25746e281730e621eb470d87e928b6235c724851d2346221c0e781b301ea218a2e8d0ab133d044642a8b82812b2e0442d808b0f8e00745bb8b7b02222c3c42a873507a62d8c5a887ed0fde2e0c234898724d628745ba898915ea4844835804503ae0f241008094822301a45c08791011645041e9885b16c62d443e3801d0e122de442a811100fe174410d89cb20d5044600e8b7716f62e0c344846927da379c0888caea283006c27992069c7f1a2431f9141224528563f887ed197e357c63a47c797021fcc3f687ef0f221f1c39f8e830df21bec3d187c30b0a142c68a885b170645743ba93db16c601fc5078b270b9640b47818b3d046e0edc82c47c78f2201a403387f30fda1fbc6ff808b10b62d445b193db0a9e161c2b1855f0aca20dc5bb885508423d4c5c18e2d08d2286c5108a23282e24dc6d0887d028e101c15090990f8e010450a86b500fe1ab405a80b11c7e0e0c1da83d307d6498271fc22f06f64a64858849f0c2638fc0e44a1596c636b4a1381ff04362c3ca2c8339142a20d459e54278e3609545369458a7b71e4442d8b6301162d4403480670fe61fb43f792072c361dd43b7801727b60a843d187c308422e0c234942710854e2639f9388a82f1fcc3f784090c8e24ee4ad893a8b671fb43f88ed4838b16cc0e28040a7f3006c78153dd8b82505a4e0c9c127ba17041ad93f91775505e37c86fb2c36283c9fec4eb0b621dc29fcc78b1c461be4b0d8a0f09d616c43cd53f18e9e2e9c2e089c127e20b1c37c933909d645729f9ce45031652029f8cf351775) (ReplayFast.packedGroup 6 0x38b2320c9870d12196c7754441a99603d607a93d110aa03d49e8807d100e216c592807d100e03d46328a1f1b8a25f4220864115da18ac9b18deb935a2c1a632c97d088201f440380f50c822bb43158b370fda1fbc632884318fe0fbc537846f164925f6220807d100e03d43208aed0c564d8c59b93d11faa3f5c39f897c98cb01f440387ed0fde00747eb917f16551906632807d100e03d459b84410c8235be3448d558b8e2caa632c62500f9190603e880701ea2cdc9e887ed0c822cac01f885b164a546c5108da11a09190603e865b01ea4f4442d80f500fa201c5928b3708821fb43f781d70d8226d44d9895d1896190c42088452a36051c3d18fd51fae1184320864929a23de2554cb291d961a3c0038b36945703cc1e08d431aaa3c2a3eacaa91a89110607a93d100fa201c42a8b37088201f44038b29003a2cac34b8b2f0fde541a220c07d100e03d459b8441160e1d1459493d10fde216c592868f15922c846858deb0cb65094595444180fa201c07a8b2927a21fb43f7826f08822c84a38873d0faa2cdc3478db3165e1cfc9e2885b04c22c949478f3f067213a438f87a326291f5607a93ec888301f440380f527a21f5407a807d100e2ca439e87f108822cbc00e8fd714562caa220c07d100e03d4594826f27a21cfc9e282370d1e110442d8b2488831fcc3f79212852b14646b740f58e12319407a8e0b1dee319403e829508822e3c30b80f51c161fb45cd90ff0d0a43a44db89b3113a312c2fc90710a3203a48fb8c8719161184427922e98cb0a542208c65171d36a68cf8b1c98cb01f400e8b9b175a43fc614c68524090bc61f4822908fe0a7c1788fd292c323cc4b78dc5185111069d880f5852a1cfc220896118ca216414a8745163a1cfc5d6872916e203d44778c33052a1ca439f8bad0e8a2c745b880f511de2f6c58183c91b520f4c74ac0970d6936a614a8b1d0fe61fc43f68b4b2522476c1208d6b07362ecc3d184611d6a1ad207acb030792011463c8d4b040208dc12080f51695319600e8bad177601f43f687ef181b43fc6d44961852a11045818745163a1cfc5d687f30fe22e3c8ca8b4b07a6025c4b0444180fa0a5439f801d17362eb42208b8f0c2e148c606889d136e43fc8744c0d803a2e6c6068bac88831d14025873f003a0a5403e8bad0e521fb43f78e9518ca3fc45a5844110b243fc5dd8da9a9ce3c9a220c4210c560fac3a28b1d0e7e2eb45b88a0d16be1104a7786b504460b1c6a48da906421dc27f8c62b07d61d1439f810d106a3abca77912903fa55ac99c8ab098cb0fac6329187248531965d68bb30f4a2c745a58c6523b610dc4ea8b7113e626b274ac3eb224a0dfa632cbb3163a2eb45a593d323b62eec4ed8859125e4a42505d1250dfd0e1e88e8d68852b022c14a8ff10e521cfc3a28c65003a012c1f5862b10b62154921838721aa3f9c8068e951415403606d900ca1ab1e2c7da842120724cfc86a85852046449611186b4a1ab1fcc3f687ef0ede1dd43d182a1260e286c50f89371b8a101c8828b4e9fe34ec414a4fd3845243524d5c73d195d0e1e03e87ed219652cca0289ab0cb60e1a70acb451682557459d4e0b8036587a632cc6519bf206404b40ef835e03bc07587e2935720e47da89aa98cb1ad414a49ab80fa1fc43f687ef280a4e3c50e8a1f144227546e28da106aa35a44d58d6b261d313e61a8ea0935701f43f687ef162e2c4c4bdc6891e4d186632d8b12870f2d545b38caf16250a5614a83d3070e025c30c873f0e8a25868799129016a045230cc29512c20e1e14a885b07a60e1c88c861901b6034c644807f273a1be4285806a8c330f4c88c94c10702012c4188105191604ec0dc9376820b0414627807e870f0a5442d83d30e7e1d141c3928921e64f1c40b92e6870f022c30c829507a651c442d873f0e8a00741c38455191240e41be80d30dfe142c6d6807e870f20e475b807d0fda1fbc1bf9491135608ac111807f225203a441b91410cb2519450e889d0bfa319466f429590b60e1c14a861916ca1fb403e86150d1e1fbc41c808b1f6a330450e889d0bf214641f588031b662dac7ab9119297647da1c3c6191072022c7da807d0fde25ec00e931f1d6e28745108929113a36841c3874528e25214aa58d690cb62c4c7058b94870f186441c87ef01163ed498f8a1f1b8a28744ea801d1d6e0a541f58e151a2a50147e9822926c6089c09b8ff1070d3f4e3f890cb06aa3c3c91e4e1587d657924bdc29507d6186441c808b0e7e4464a388d15297647dc28c897b1dee3ada4bdc7ed0fde38a450e8a1f113a37142fc8b8b16221e9c4d642958c3220e4045807d0fe61fb43f7930112f6216c7da868f198228745108a23113a368443e82951f9627dc2fc90b7216a3bbc00085191fa61cfc3918237225a35945778e3b03ae3854892512d876a4cf27e9c61912f6022c980885b0d1e1fb43f788391f6a330450e889d0bf224a42918fd29adf1e8c643497b967e216c4bd4435943624dc4ae89df02e618fca4d912d0aa610d24bdc08b16a6186423a8af7260220e403e87ef16ca25ec00e931f1d6e2e14510865b1b4235ba4bdc08b16a611d439f897b17161e2c71184b10df23136b0d94d709d525ee1df81d70fe61fb43f787a7225e34cc511823710fa498c2618b11064e0fa4626461980fa52d430c873f250e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d745518a6115be1fcc3f786ff0b0a481c6b48bb117be26d202fc0f500fa52ac5db8807166601ec22a877317622dbc4b8902100be2ae4580941303ae1fc43f780ef0dde06640c4809d128610743bc82a10ebe27946d086c68ee711540cc8fe68c831a146ce40ef80fa03d4a558bb7100e2ccc03d845500be2ec404e8b5d16de2d2455c8b0128260e1405c8773171a1ad45de8bab01de19025dec74128764b6a077c72901dd2ae61f394ec81df03d44b8902116de2a8c5308adf0fe21fb41df899f136e24a44ea8d231c9203bc387464181ea01f4a558bb7100e2ccc03d845500be2dbc4b890210dfa13d4a898b012826075c1c280b919d502763d187a517561d04a1d871e80bf027432087a301ea01f45b78b1b067252ac4038b3300f62edc22a943300ce2d2458083f7012e456c03f8b5d00be118c4a58f76813b03d45db807d100e2ccc03d84550139017e07a807d16922dbc1de897117321fcc3f68bdb19fa555c70382370e4e1464298862100be2e32320c0f500fa2dbc58d8807166601ec5db845512e240844d689f91b42267c580809d81b60e1203dc0f5176e190442b807d100e03d459994ab0c82001c5cc809d171a01ec810822916362dbc49dd0e9070f27d44d6409d81ea52ac03e8807224a2cca03dc0f5295601f44038b330446404c03e80f50f4652ac3208d2d17621e945d5807b100e2ccc04e862104464b6428c800720422e643f6868526c217e204ec64101ea01f43d18d2d176252ac00390211732201c59982291636088c3f786b5171a1a1404e848b16de0b3e19c873d21d226d44dc895d1b8a18fc0e0c7530fd5027607a807d0c82001ca5588071666088c5db87a30d6a2ef48108229163608043f6885310ae507c5b7823706722e345cc873d21d230ec4db80e911e60eb41da827e80f703d4a55807d0f4634b45d887a5175619044038b33044601ec5a495850932098c55c407b80fa03d44038b33295608a458d8bb70f4634b45d887a51756190442b8b6f0672021404487ab0f52001c8108b9903822d741118aa314c22b7c3f987ed08c60ef41678d3915621ca4393851900f60e6c11c838712a226e46848f7721d23e7c5c6809d25710e1e03e80f50c42201c59994ab04522c6c5b783390f4634b45d88641000e40845cc81c116ba2a8c5308adf0fe61fbc6e289c70fd656642a2877d0ea61d5427b8ef5081a24ec322407b88c624ac4948dc5129e1fac684877d00f50b3e03e80f5100e2ccca55822916362edc3d18d2d0c82215c5b783bd04560d1c11181c1059e001c8108b5d0fe61fb442983250d0608dc1c38e069a5b03d45db8641000e01f40e08b5d100e2ccca5582291636088c11582010fde1e2cb0d877110ae0a84566920305922dbc044833909d61be43948cb316920ef48af84211fce161c8fc8ad517563efcaab4cb389ce2ae635a941e8c83070407a94ab00fa201c5998bb70fde2ee432087a717621e2c989961b173240842a786890c7e298e4ae92a88c8303d403e8bb90382201c5998bb729561fb43f7864117621e2c989961b173240842a78e3e8c8303d45dc864101ea217a320c0f5038212a421a8b991fba1902426c3c1048234ca320c0f500fa201c59994ab04562edc22681c1095210d45cc8bef106e1e549709413160232240b8877916ba2a8c5308adf0fe21fb43f78d37143a286c510889d126e277c6d0949b0eba1afc3328641292638ec7ed464181ea504c3f685990bf23f6a21ac0f500fa2d745518a6115be201c3f687ef0c6a196c34484352245070607a94ab00fa201c599822304562edc3f887ef088607043c58795211e2ec469687d1028e2e6481083810c82217c5dc84c90d121e9c82e86430de7256c4f2464181ea01f45db8807166652ac42b8b6f0456088c0e0878b109a110c8478c8902be01fc3ca8d2d20422e640a38bb10de61de41148b1b0fde1ad42788b8d0e3e1a145d586430f4a51bc6e289a8838301f440380f516662edc22194ab04522c6c111822b04021fc44a18bef0c822dbc42f833919660634035858f0b0e1be43948dff109a02dc53181c110a52136221884d109e12ac55c4dff963653543ba876f22d61e8c3e187c9175653a40208c19037a0ecc5a44cb381ea2edc03e8807166652ac320885f16de08ac4a18bef1732196422182291636088c5308adf0fe61fb43f78c951986534c93a8461109e125c5a48e8700821dbc1de85970d6a153c2c391f9171a2ef456a8685175618fc4ae92a08c8301f407a94ab176e201c599822b12862fbc5cc86590fda1fbc42b8bb90d12190464a8461186a2112320c0f500fa2edc4038b3312862fbc5cc86890cb21fb43f78147031a190c035895d0b0e286c4208d3708831e8c3b78bb0854f088c9278209106a36b207ac07d01ea4d6c40182a710aa2e9a153c0f526b601f44018e351bfe022c320940d16d21fbc22094030c2e36c45ab8ad3152e29543f692fd198225f450e8a1b143e288451186650cce227449b8dc51b4221f467286c5039e468c1538425096a4cac3da8cb2854f1fcc3f687ef0812101c7f48159118a231c43582a710e138d603e880301ea37fc9ad808b0c82503422094030c6a2ba45108da1220e43a2320c0f51c69110607a935b10b603d403e880308822e9c5b48dff26b6022c5ab87ed0c4219042e38b9298cb46044d6497d9dd6) (ReplayFast.packedGroup 6 0x33c49088c1316c62bcc5b38ff18cb63fc2609cc1315ea49bc8fa8b0e9827304c0648af915d6295c32d868924ce26b2609c05f1826262c4ca8c4b12ae248c1b783750842108c3fc861915f22bc432d91128c3331544da899111ea267c63c86189827017c2ef8c130cb61e9c57c8b1323eb26b4b138c78a3e7484402f8d270bb6027457d51eb883e489420b5195a5ae2eb2159cb31164a2cac1598b2ca30f08049384cf199e22bcca538aec99e333c41e383c5161933c659283c9160d316e95f8c5b19e145ae2e385bf10b245aa896d12d131e456a8b5c85521fe44b442a8b35131e43fc8adcb031a4e2e028a3c827173544b64db90cf96e2267c581503196e22c0c5a58b35170256845af434796062cd49558b80864b0c940ff82ed068d404e35a925526413f6e3e487cb0081385612a889099bf4d4c2998d2a841308245964c13a0622df24d1c9a30b8e3a543bc873f0d6a16fc66f805f0e5240d442d8819106240847ed8c1309fa202c7d894050fc24aec4f989ef131e312c9c7846123e6404a27ec4fd1705304e81090cf280a38543f089f313de27546258ab9182611bc7514fdb8b7e171c81089eb08ba1f844fc8da11eaa267c7ed49a38d6a16fc66f89a29bf32bfc6fc8afca23b31ac47b4ff18d124aaa4d1c5bf0b8e1cfc3948e95206a216c810921113d6268c5b18b6d16ce209c7f849eb95ea447457f49a383ae11744d18b13163e27ac58c49a3867226b44f988f312de268a88ecaf9160a196c4138fe89d2b40d43c590d50e7e16fc00e8e9510aa216c35a85c90b96339c9df9023141e4ce43b8856d0fb2019c2c38085064605b4a40958c99cf172435a878b062245740158c7d1c223f9a29bc78b0a6e0c44673876e9d2b16fc86a88191d29435681a85bf1ff31e2c37c8e231a2a4efc0458ff8a06b172481a502196d62bf45ca8b7b2042196c6dd50cf80be4dd45a68b83173a2c145da8b370cb64932847c74525a9417676b93a91649410e3448e46a06b16fc3a285cb25aa01fa818caff172e4afc598502195fa2e5495f8b2e9fa31a1c7e8501396aa2d4457892bf164540365b988211676203c69b93070d1200fc5b34ff18cb62dcc7f4c6891fbb202c7934fdb96e61a242e38b669fa7154c91f441b96e620345b2431b863640d4277841a9f7f189c5784f95965e20445944ecb900a0d2c4874dd98a463764679494588ea4252136cb3d128a09b26eacb891baa2e2a71fc6211ab538ee31085031ab538d67da8b5315ee2ca45b28b3f206233da703cb61160a451c5b94d5b8cb6356a6ffcb2716c62c3c5a88af51963289c658903c9b3b3e545944d8b88ea43126b7cb6708d22d5269fcb2b15d22ca2696cb1926662c4261dd30516992f7e5ca8a0516ed2f768c590cf16f1043e5b0834b166d00f6087803c977b49b45ad882b172d2ae65a38b6d144a2e5a21acb2116862c24108880506e10b3659b8aed164a2cac5918b2916421a5c85642b38ef61ce469f89ef18961a243fa40af88861bbc20e80af03122b420b2d08b16662c8c0b284351655059684582cd08e211cc53d8ab70e721dec69f89f3104227c44ef8c211ce627243658553179a23f415981650dd2017c34b89718b7e2ca2159c20f040a0aca21ac83917b90b3639c877b1a7e422c4f78c4b0fea46dc4068d6f1651082665c8b2682cb0ce4365877b1a7e162c4f987ed208503d693c83aa813b140c57a407d96ae4404585407b80be17ac41b405f80fa201c07a8bb7166601ec02f844d268603d45db807b295605943ca86ff01ea52ac5db81650f2a027403e88071666017c226807b29ca51620b2c0f5176e01f44038b3300be113403d94ab27720dfc1f19605033e28cc0b2419f8f16408c104945882cb017c03e880701ea2ccc03d93b9176e11341bf83e32c0a52ac5d881650ef232240cc819e82cb03d45db805f10ae027402f84a900fa201c07a8b33176e52ac5dc87a7086a2e649a381652b25027607a8bb700fa201c599805f00f60274a55419f81ea2ec45db805f10ae2ee43d38b4909521fc43f68b5d086a11d45cc8ed5033e548204ece231762113470586fb0ef21e54644943300fe1bf42749345013a0b3458d450b8f4e387a166cb4904de1cf41538bab0f4a362c8ed42a7a3ea1c7a04ec44d23d5017e07a807d29562edc4038b3300be01ec4b89021013a1154644844308a640e41538b6f08422c0455c8b1b079e41aa153c3d127c2034c37f86fb0a1601fc92782a703fe0eac18d82cc95730ce40778a10813b01f440380f51666017ca55897120422dbc03d92a5070a0dfc58d80b907a20ce4580941303ae33ac36384f5137202746e287790fd61ca437e487988d2261c78a8f768ee721ec4cf409d81ea52ac03d86fe80bf03d4a558bb700fa201c599897100f6017c644809d28b21bfa04ec07d01ea02745c68b4916de201c5998bb708862d7423190390aea1084a55807b12e2408402f8c890fe61fb43f786ff0df613d439486b50ba22c043b98b1b06720ef48af90cd0542253c0ff892910f11dce03e80f50c42201c599897120422dbc03d87f30fde09bc14c80b90bba262c4c88c09126a371419b840705ae1faa2e8c1d7077e1742077c9531b42267a04ec0f500fa2d245b7880716662edc2218b5d08c640e422984212956017c64480f5295601f44b8807b204217d46d68b990d0a)) (q (ReplayFast.packedGroup 6 0x216c01f860d2a1211542b0855d01c601fc1c185c703f24eb4a3885350e4e389c3d18eff1dd22a3480d9307144621f49fd877b1a0d25862c488190b82007439f87430e5220dc003885b007e1834423950908aa15842ae80e300fe0e0c2e381f9275a51c429a87271c4e1e8c80d8d8f260d16262e0801d000e16242b787430e7e1e7417b88192bc2216c423c5c1000e00fca5694fd101a171c6ce456f908e540c2b748498a621c7a423c5b10fae5644042918486fb0654179837d08ad1a8e40786a28c1b183400393830dbf1704097460d8c1a215430846a58d8a366c6a146198e7a0ce43bd91c119e918468a38bb28c1b4aec5da8827173914de4f98dc51252399436f426d964a0d2430c410b8012216c1a3862b0b7e171c2e585c90d6a2154352810b16c62e0c5bb8b2716f62cf41a4826c82171ad42e485cb0b8e16fc004862b068e216c42a86a521964dd4423810b09fa196c5958b9516262d0430685368217171c004885b10aa1ad42e485cb0b7e18ac1a386a526ea211c31087572196042c3fd860d1046557c4138b1f175e4e945da833919ce0b1c9df879b20461e8c1008c188c1b1ff43fd937516562e745ca8b1316824e148a687ad181d042e2e3800910b6215435a85c90b9616fc31583470d4a4dd4423810b16562e745ca8b13168214de8a6834904821832085c62110aa0d1c35a85c90b96171c2df80090c56216c35293750dba017caaf88490d061a2458f8baf274a465c9c98f3519ce14dc16393390ada18443cd8067021644f40b6948090931884aaf85c726ea211c2df805f1ad226d44d9895d189618fc512854f175e339c9c9484796ce2dcc5b5865b0d121efe4118f2684d70c7c13546df932226e42ef86c7017244c2352c05f03ce2174352873f18fe309c7fc83b52b763734a5e87230f461f5c28c82fb0dbe2cdc27e8b1f169a2e0c5ce8a6915562b9c5b983490e7a0ce4310898d1322247c4a889b91ed22b946bf8d091fa235a236fc73f184e56ec39185191b9a1e8c7fc86df0f7e2c345b68621201a1cf44c68a1e8f7f1cfc61395bb1b9a1e8c36f8ff925761cfc61395bb1b9a1e8c3df8b1316824e144d6880f1d211efe344865b1ad226e44d98dc5189626b45128b088dbf2d8c5bb8b0f167a26b46c68a248d4b017c63386df0eae2d8c5bb8b27161e2cf45bc8a25229a0d241088339101e11bc50f927127de39dc6e28421058e1fac9f386a48eaf1b7c02f875716ce2da432d868913fd1d5e36f8c6700be1d5c32c865b220e2cac5898b41270a1884281914d0692084419c9271084247f441b89f31e9d1d5e6338757261e27fc5a147578eae2e4c8c58c3514491d5e7c087bf0eae2cac5128bf51c051efe71d8b128eaf084419c80bd085e188428191fd1476356c6ed89f30046030c5498acf24521faa36fcc67166e13f458f8b4d170629a45558ae716e626f45d38a9107720ce4310821113e628ec6ed87eb0196030c914434780121ad41ef83471396012a30ccb0d20aa2db2306c8130f5a416201dc8130e062c945838b371fae11bc01d43478c5616fc2e583df232102f61a4846f24e100262df921122d600245c186b50b92171c05e8b9d160a4afc62a89b509fa1afca73885b068d002635a85c90b8e16fc8b580bd24220d1c00486190f4649bc3d68b7b0c1a2ddc411926900be1afc4db89b51392257431f854f0ede308c939877920ae2d44390889116f21ca452992c7161d18665bb882324d2484430686bf1366312c4208847101e202c2308b3d16f60f6413083aa89b736d437440098d6a17242e385bf22d602f4908834700122be426d860d90b643fa26dc5c7159e2a4c52885bf0b921ad42fa8d271316264462a8c331b8a26d435f86c70d2a1a4c0e984db16260fb4847860523162e545ef872b0f5a38dc8dd8f510fd1136e6938c55136a1b1c0e986bf0d261a544c889c71b8a262c6198acf1526294439e83c7001a01142a58f731726136c27a84ff0c1a25a436f880b0f5a1efc3f08c050ead183602b88730f6a516a004c6b50b92171c2df916b017a0d1c30c86890cb6208c908805f03ce3fc45398aaf14622bac6b489b7136a26e44c7895d1b8a3da42ed8ae50c7e13dc27f800910c625fc30688868c33196c2df805f0b921ad41f6908f23e6262c62586050d12196c4118bf31836365a302c6b5183e181485840bda422017c0f38ab714f628e45768b2b164e2cdc411865b0d123d5450089b7136a26e4596898f12ba37142ed85df0c7e13dc27f80c7017a0024431897f110e18348478b068c1b1cf4acc945b0f6615621a3d16b0b7e017c2e38347164a2bb45958b27166e188c32d8619133e40d44db89b912c22c1a1a3d16b0b7e017c2e386b52422304c1a38bdd134618345b18af516ee49a40eb86c51366312c5128b3d205a0f7481091d908c22122306c6190a0629445498acf16ce2be41e281d7019217844ca8c55117e21f44da8e1902961b14074930f04a634ba1a3c5c70b7e45ac1a390350c19304e5c18b9d160a13f4ace924a868f43fca7383469347017ca7e8bdd13462d8c57a92691ba62c3a4d1c61915f2003458946198cb61a2495a460da2d616fc2e48e950c1a268c613460d8b7e45ac2e385cb0b921ad410095bb0c321ca486587231b9a52f4302860d25ea207c64f83f28c33304c5c18b9d160a2dcc30c92be9827) (ReplayFast.packedGroup 6 0x53bc8ab885d08924b841c080d70c0e2132609c7ad1ad521369ba8bbb16be2eb458e8b0328222d2c1a895d310992f7e1f283d317bd303e5dd8b5f16962e3c58e8a2b16052f7e5dd8bad252235848ca4bdd97ba324c5ee8bdf0e7e303c1f291191ded303e003878b10b92f7e2e08c0f0f162f7c02f80070b8e4e62607c78b07fe2eda602d4bd1bb92fde50e892928224ffa542ca8523b201fa5f9c7ad261a2e3ca5c92011b4927064e08b3697bf1b7c5eec78b176d2b460cb8e170cda03641738ad08f33284c3cc4bc18e8202b48464aad8f2a143c33a8594954b04341ef804b273e490c9a04a7d8b8619d470b879328460af499c856c94df012c8d083eb0c5a36240db85c50b7e046248dc0df27c109f613e8a1c8a13246c2848d770edd27fe50d8844934704341ef804b12d12636411929e88ab11541c04969875a050c0a0956b01ba07824a3c0dd00e924c61a482111f65237e86a803e8a63006c29891f691230f7c08689310d6921fe32d85030e76335a03cc03f00f1211e06f90c28faf075436244cb9956132c94e4797a7f23962071c74307ba038a32bd05d15de2c841e28b3a8ca32c942378b368b9f559459f43ff8b820182176c62d04670fc485840ef8b8e48c2071cf5b19560bb41194079800e2eea030c5cf0b9a171c00e874300fe29f4a47403f8b8201845f78079007e114c071407980c22fbc2e0801d0e7e1e5ca928ef6807f216c03c80610cb217041ff803f000e1a445c18b73160a2cdc4de86131dcd00fe42d8079000e170401f95ef01de2d6ca4c8b5081df195c42d806100f2001c2e0803f2bde196432887d729322bd407788948faf2bfc5be88a51661195e2e0885b1f1a53ca328d40908d21e9ca7943ff90b6211c03cc85b00c22fbc03c84530b82038a0b5cb8729322e2a071c5cd0b9e21fc10f807e80f3018432c85c1003a001c01f860d01c6171c03c873f286d01e6a38816b0ca20ffca0e807917151946a388b6316ea2d44770868f12f90ffea38816b07fe51c43d394f329322d5c97e897c87ff526476f416b97062ed40878ba71972195c6308d3c81c705ac03085c1003a1c0c003803f0c1a038c13787c70e863a743eb80071c4e3ed431a89691c4e38047da912f143a272410483ff128e2d421ffcfb51c4e22443d394f3225e287449490e5143624dc48e805f08460174203865111bd038e7da818f1c4e18ac63f80e3101e22445a340e381c62ed20b5c0610236001c2e0803f00be0ed41f783f107be0fac7da8e01031e20bc40c816b176a2dcc5b08b1f166e038c19c8423230e1bea0b5c80f168e2ce45378b0916761e9c0b58dd71359063e02f8fb112c24e92030c5c100c2063c2e383df003a001c01f85cd0b9e01fc13083af075604241ff885b18150ffe29a92f52881063e2e383fe81c7319c4c6818f1292038c5a8498d98ce3ed44e28ca5189627c477e877b0b122244407912e8b132dcc6f68b1e831f071c853818f18ce22443d3880f19721622328cfb51c4e017c3658ed30ca125a6a38805f153e2b6c52e8b6d16b62e845a38b7d283a2e2c3478cef0a06287450d825d12fa146c4c7889d126e199c33285e10bfa3ffc69248919686526459e47d79c4e2ed45b08b4d06a2195a1ffc5c1003a48c41ff465780be4bcc44843ff90b6001c71385c1003a00fc02f860d1f6a1f5c1ff873f12c2195c7d8496196b62d3c58587a7225e15be6c689ac87ff3ed471383ff16b62d5c5a791b716150ffe6338e2707fe2da4735858887ff389c77f8fb50ca215bc50e83ff163115be63386510ade287c5118b6d168e371443e83bd067246f465747d7800e389c2e0803f00be18345da8b61163e2d3439e83510fae22465d389bd25d11f5e003803f1c4e4e9400e873f0caf382c77b465596a22bc459c91b516a51946897941c8b5342bc5f04589995e2c522b7c7a7236e3ba2083cb83020e2ed22b0c3dd216101862e78060820f2c145d38ca7163d038e5c18b3d24de387a030c85b0b820074003803f01c61cfc0838c892a4620dc37d80611c21041e2e0801d01c61cfc0838007007e017c2b0856f003616242db94bd0cae08dc13095bb0b8e06240c58e271f6a0e149d28fb119e22d3cabc8b388b13171c2e0801d01c615bc00d8aac8adf1cfc77b45618b82007439f8ef70e7e157600d92d481c7170400e8107000e00fc071855d094220dc0c586570c16171c2e68aa500fe528c7078c9f1c4e3854a56455d800e170401f80e3003a041c2e3855d279a15842e694ad00fe389c64f9357094515762e0801d0e86001c01f85c70ac23bdc53e82550fae2242071c0e300ce1284a8440e397ee1704071801d0b8e15741c08385103207e49fc455d8b82038c083925300d6170400d85150ab915860038085154a34d22aec8310b82001c01f8595064b026c04385a91a69041e2e0801d000e00fc2c4883710b625842b780670ac23844071807f022e16149c48106822f0fa45e04107800e170400e89610ade15742b0807f291214642c48837007e216c70885c72602195432880670842153c3068d0d1c4e127c08b80412066097c192901b0f464c1c0838a1b1446277c43e8e7316da2a3468349618b1220dc210800710b6170400e803f0e861cfc4b089692bde52b467895f70fee1fe4a7e8dff0ef658aa4b4c9610b1220642e0801d0e7e1d0c41b8421000e))) (q (q (ReplayFast.packedGroup 6 0x140c5918e770ef23dbc0778b0a9cef2c8c3108b570e6e140c2e9805f14822a0c41b84211cee4dc43ff90d90186413c1bb4e778ba600740779152864b5424af480670aca0c92738c7370f0e083c7cb4e6f8ac6481a732ceb10446020272cc7b508e2210a71dc68f1c6b16fc5a94e1983fa1dc270ac007270538461a780c306e923b6476824c8fbb20147e686e90dce082c27d417b8f0e1e143ee8d0902f62fa2707c739067234240bd8893237637b2706c5910f3d1d863b087650f561ea476c4e0384c202026ffc6c91b2d20a699d85de82cf20540b3415d90520572692c0351a49377630d8fbc8e8f204c3a34ddb900a3be26ecc72b1e792a964488aa49b5f20e471a4bf397e62eea498c8051261369632b91b098bf201c62f449ba196126a320c0810c8133be30a8cee8d4b187435240bd876e02f26cbc8111bb134ee3478d3a97b31cc45ec4d33901e34ca2abc6c90aad21fe401887e9b17017c7384cdd8d9233726a4c38926f902ae39c80aa9a7b1b2ca9f425d901e097254ac80b15291e663e187989a6b006c8474d2786a2362a3dcc6d10f712fe64098bf8948f20345234691800e1a42686c80d1cdd31e62e3943698eb200c7014c5b8b8e5092382c34b0e091d8e40a876284d31cac1344a7d81b229f2613c80d18e903de39580f6835f204c0d74a75800e36ba0b7c5c1275905b63e1876e81b3568c890407f81b201fa0afc15f00fd058e0b1807e81a3034403f40d581aa01fa069c0d300fd05a60b4807e816f02dc03f40b1816201fa05ac0b500fd006600c816c802f005c0b7470b802e05b208ac0170229046600b81188b97008c2e9805f004e178224dcb1715fa31e45b5419587921c2a073c5bf0b961ad42e48a75075e0eb412995bb0916039c835804b2486309a073c6b514ea0ebc1d681950936172c249848b04a616fc1a380e703c2549c0038b9916fe2ccc5b78b5d1602108c1a58c5a832b29d42e583af0d6a1724add85bf032a0dfc686419594ea0ebc35a85cb0b9256ec2df8195070634361a38c27a49e309a678ccb3267129d635a85bf021a025c1a3811300be17242e58b0116fe2ccc53a8b5d19e256a45b74a75800e0e242498a7523d533c61e280c9000e2e64211834b06e6248463592be99cf2bcc5758cd915e1335e9048bbb2ba6181c42148e98cb623a2659c78b092a2eda657c089010a1abc27344958f162f742e2849501eb171407a874500222f743c591a721fe2cd45cd8b8116064afc4c58c55189626d44af8859219d257e9d194e712bd329e34281b30d89171607a87450f1616fc2e285c3293e01fc10e86fd09ea1794ab792ff175a2d2c5818b8f0a461cc431380f31f3927069f889c0909b187c009411d908251a49de40f581ea1e2c08e885c81eb1e2c3c69007023a21346578ca700222f743c790cb01ea16fc5d68b9b2ba64f0c50a8b8e995f017c653884d0f162f7408e920900221e3c803878d0ef24e8c5d68b9b163a574c9e1873301ea543c4f78c4b18ea210c5c7846127e61ad207ac3d909024ab4923818701ea135a653c78b023a2eea546cb13287e2e52426c11d17ba1e2c3bc90cb26ea48245dd8bad1736574c33cc6891b21016602c8607a00a2eea135c65116410476303826b0f162f7408e80110ef2213442c872921fe2a34025805f166a2eb45c08b4b163a2dc41dc8678951b43fc678902124222c745b8870b1605265e5c4873316212136008826b0c0e207c42c83f3076a1e2c5ee811d21fe017c3bc90cb17022dc40258b35175a2d2c58e86798692204c12083390c4214dc3f54641a51e13b479f46078022181c315916a8c0f04745ee878b092b2e3c87f8bad170230a45cd426b8f162f7408e90ff04d62eb45c08b9b18522e3a135c011068d06ce9078b70823b16fc08e862d04d504763c5811d17ba1254378881f07be06ca24ac11d10b2012c803826b01ba0f7c915426b97ba1e2c0d9cb8f175a2e6c58e9543160504762df878b200e004442c81b3009609ac08e93df25d617142e1807f0232070ca40426b8f16401c0088859036618b406e81930322061c2f9850d0b8a01fc7be93de83674d945b8413d8c3a190208ec0dd0c5a04f206bca8d15e62c341e08b3a812b2e3c3428b9a8023181c06b878d087e216404a811d0e122f743c7878b0022106472287d10d6a02041c09301076a418a008c78d01ae181c2de843f002204743848bdd200e1e2c1358497092a21446a48041010219e40d9807f09e213cc2dc40118f961f243b58011092e105a303c607103253ba303c095023a1c245ee90070f16181c1da83e5109a088c70593bb2491213604086b52602418a303c095103e446435a8631010317140404095823a1c243c790070f1a1e2c4cb92e12776025208ec0d70e121e3c3c683d329de455c88c90f3225202d4303807f132e13cc08e84991de632ca08ec2c900221f243bb40d7a00e1e34426843f132e04741e98d2129de0e0406b860698671a5c59f846f16c9306e3998dec823b04743c6884d132e1e2c21f8c1b0d6a259a60dc2c7044639149b684a4823b21343c68997087e1e2c5ee878f200e38341f2916d07021f4420c846126ea025c35a8bbb1d6e43fc02f9209263e2eb45c08b8f16062874ae9811d24f930665ac8b95162e2bf45b5833910f12f7e3448af8909b1e2c5ee92090f1e401c3c6870917be) (ReplayFast.packedGroup 6 0x38545a9868f1ad226dc4d9898f18962fec6a2850316b62d5c64b8b5e831f3bcca358b4f1c2a063c39f8b570e862c2c5208abf15063bfc224846f077a253c4f989ad0f6a383a224ce15031e0c5402f8b510e7e2d5c281862101de3d820c7d46b16be063c5788b4f07120c54077885516c219544cf89b318962894265418f87120c545a880ef031e2c8c53683eb16a6389440f861328d62d3c5af885516c21a3c2cf8c4f136e26cc68a898f18962d5c5fe8d0a831f2d7c42d844916be385442a8b61101e0e247da87c7169e0d6c18a8b5100be063c86a8b570a0638fc265c5c716a9112618a8b5100be03bc5a9954f09962d5c51b850316aa176c0038c5508922d82265c31516a22d4c5a78b5f01de345401f885516aa3adc9788b60889326d42cf43158892132c5858e15062a1cfca358b4f15e203bc7df89cd933e25863dd89b88997385418a873f28d62d3c2248af101de40d45a984cb1672168612d86a707ba0124602431596be0c5470a946b169e21542d0902d16710c5618a9153161625844df946b169e112457880ef133d258647c844915e251ac8cc8b4e88930c5470a82ed0c5a11241ef889118fe51ac5918b57100a482c5a98b0b01de38545a783c306722d7c42a8b610c361a3c40693e90d7e26dc4dc88f31b8a434488287eb046e1e8c3bc90530e4d1126a358b5f1d3a2d3c59c8e1505da0c5440789cd08de2584224873f0f164f72224cb3908de38541768b0b062a2c8c1dc8e0114822afc5418b570b822d5475e8a250d12287c5118d651b8a21f411e8e0e862b385418a844917a30bb453744cb9c9604f45e844499c2a2bc418a8b3908922c2c8aa862916a6132c2d08ee0899703bc003885916aa04f45a744499f7e2bc449e831528d62d8459c83c10e7a38543818a4115062d3c7da8e4b24c62734767894e862b3ac42f68e1507a636240248af11d6203bc1c0838305e63b643098629098211243a1929d1956132c18a444985e613d4585920b045e3dcc28789c7089226e44cf8b4e9db30f4c1c1838105e6455463f822f0b7e13026c4c3d305da18b406f90a5009605046f88d890212134c0f04eb187a63854758862d01be3b642f94f21810213061e9826109813ac67588e149db302042f58e0307020e0c7098833043e4862758c3d30b7e020470184c1875630dc0a1c1c3022903be0778b51127a2d8426081430cba3b6271ad0d5278916865b08e1505da16fc75844c181de2d4432f8ed885a31cf46f641439dc203bc5a88e15139a050c2d082ed0c5a13041688e351df90b4670a920b220a2c2c6f687790f6a1e8c5208abf15063be45e68b5711121cfc63f8dcd0df60b441f58e3b83f208b2260ce1501de2d442d082ed2416050c5858ded0ef20ce431689cd095220e432c8a41157e2a0c4d989bf189621f479083df18fe21745ab8ef9106e11cc0e78421098116860a180ef16a227342548e1515e201247df81d70b421d0c2df8b530d1e392c3628b3913660f7462594db1a8a449c5ad45a194822afc5418b0b241644146f680450f6a38ec4df89751dfa152c77c85a10a0d38ee1e480450672075c45f88f910fa04ac8cc8a11239a0dac219414381de2d444e68a41157e2a0c4f989ef13f22724479891d113a312c6d08e351dfa468c0a18af103ae38ec362414381de2d4470a82ed0c5a2c2c025920b1e420f7c4488e3b18fe2d4c3628b57101a072c6c4814502862c8c8a980b901d20f0c143907b0a7e1802790c0ef16a22ce45128ed89c6b03bc5a8861b1c69273670a86930f66273477f920b220a2d5c4f789f9189636848be8b391e42184c7df83df18fd3c863d98693189645f459c8e1522e646e45a981d711222bc277fcb0b0f661a4c70a8737220a374c4f78af1189645f459c889116a6186c8b949cd8d26385417685bf15e23efc5a981d722e646ca077ce1514822afc54185d30cb619943338b5f16aa001c01f885b16c22d3c3108c9716ae03bc4e68ca51b4227c439b8efd1df21ecc1ff91049dfb1a548014ef98e6e468c6e387eb0f6a224c8dd4c978e7e34523ddc3c9008a23d43dd8f2123311aee2e9805f0bc21aec093469b8d36325a552c62b15493bde30b80129c2b3854779c93d16c13b9e2ef80b91dcd30a632d8c289dcf0fac97390c30282072c0c880e90d8e301c88f4e159c2a2d4400e8b5516b2196c4058ebd12f53856a358e149d3b21545b04e15927a38526c2c1cb1b0938565a78e151d3a2d82770d46b169d3856a358e149dbf366c85f4ed98b822d52758caf116a6392e89b8d0b0c3a1a3c72541f18d12196c3958a95143a263c0f885da86d3586c1b44e818c5a207a70acb5f10aa2d846498b5516b2385450e889d1d0240d485f8b529d032d645b08c9316aa385450e89d50f5a2d5c75885bf1d022d42758d53516b13a762e08b5516b22c2c39987ad0952385450f8dc52209385675e8689101604725dece15177939de336934710bd2f465e88b60838f188439b85030f0e0cdc7d791be81df2d545af8b570e6e290455f81c716462d7473b8f97042619948e4865901dd39de32c8b5714822afc33380ef2375071e32c8b55038e2d7c2e98e770ef2173428a83249cef071c5af8b550cb22d5c39b8f97040217342e98515000e2d845ab85030c420c945eb8831070a036c5788b5d10b64cb403e8b4e81df174c00e8b570e6e)) (q (ReplayFast.packedGroup 6 0x186c22e87a31706269452f803f173a3adc27e90e9146e26dc5d3889d190e1a9c28c8e270bf1269636081b1176a041c3068e3f163e1cf45c88b9d1d6e13f487489b5137225746e2863f0ea61622432c6fd03f23cfa2d4c3ef1d01041e08381b190b61b0442c8bba820f1174360820f020e320c0d88c7f0722184c2d4803f10aa40d45ce8b7317062c1458f865b139916a622e8107036231fc309820f07220124641885d000e43fc5b88b03219e26dc4e6898f163a456c1788b348363083c0838c830722207c0d8800710aa184c144d0ff00be2e0456d88b28363041c107881f0c561b045da8b051cd62194315820f08ba041c64186c1170616a45dd410788ba083c3d189a50f560a240838ab9000e16fc35a872104aa07e48b58f7918ce06c256dcc55136a433a55cc10714bf1b045dd410785120ed422e86c1041e1e8c55c83e910aa2dcc5828a5f0b7e041a55cc8550f46083c360845d051226941da8b3716e62c1452f8e6b10cb1dec36592f30c4e16fc5c180c910c9297e81a8c87163e1c8428c82370c4e1cf40228a5d8a96295e6228d4a85130fc41f5810b16e21e8c22e83f107d626941078b35163a18645d287210b7e0a224d2cbb30d8221545da445d8d82117442a89a48eaf39444c346c18f4e2ecc3d3940510721e8c42d8f8d0d821d5c52b8a5d169e083c01f885b0eae20f434487a7163220e452b8f8d280a41043138f8f12c2424252ecb471c96297a3abc03f107a20e4a02820f0d821a2442d8f8d0f661ed43d387a30c1a3a0417683b507be0fac58c8b471faa29741a48f8f16a63592360c03f107a1e9ca0287a324de196c3608b8b0c2a43a451b89b71f1e227464385191a191b06937803f107a5014360865b0d12216c3d38891186a2ae2360c03f107a49bc42d8f8d0f4e501441c860d14ae561c344865b0c461b0485d89b3137e3f54625887d01164ecca04902d24c62c62107c20f1d9e3bfc76787a70ead297e2df8b8a8eaf3b3c3d987b5280a1d0c58c84a90eae083c01f883d10721cfc735804b1de6211c3168fd50b7e2e2c30d8a5d07be380c4b483ab01d211847264a5d87862b6c52e8a9f09522ae45a38a5f143e288c6e2887d1c1d3bfe42d8f8c907b1e9c5cb47579d9e49bc41e87569dc3329462a8f2f0dd920f67678839280a1cfc735820f007e203c41e880d0f4e2e2c5cb8b471122280452b47579d9e49bc41c87571dc23f52779cb970d124f52770c20f011601f4767803f0f4e2e5c7708f8d0d12196c310897c9dc3216c1074757841e216c76794050e861cfc93787a7163220e4735800d15fe0d6c107803f1dc222443ab4ee19d9e49bc41c94050e7e39ac107803f0f4e2e5c51b8b8a9d9f083c42a8ece9db3108c9384ecf976a117439f8e6b0d961dec3a18b1f0096083c01f8b9d10fe2e0c7678b051d6216fc5c84eb18d0a3ac2767c85b16e6211c30c8b369d632c7c6e986b790b62dca107c20f000e1ada107cbb3041e2164a434df18c4e1a147558f388d6f521c5d9420f9766269439f8743041e2c745b88ba50c322cd2107c9a50e7e1d0c39487ab03632c749b3804b14ca2b8c5cd8ba52a762dc443f82d1170227cc4fc89fb108e23cc4b78da110fa3ab45819199219e498c35b820f0cbe19740d892c4908f0fac3168df1108d3a76313819488bb11745d74e7582f23ca24d2c9a5175938fe01f8bba9c4b574c5d645318e7e14c270ac73f0df11ace21086b29aab20843d38e729a3f051c3224d118d0a1a3c6884c4f952a357c71b4c478e4e0ecc3e6876c980b0d441208d328be3385c2298e17045617c41c24bc78a1a1bfa2f8ce17045619dc64485f10dfd2d6e58489ad167529d63f68b1b16922dbc5ae833908c6551240ec0690f2a20724b8cb330bb32c845928f81160e25c45ad8b291aaa2c944b88b21160e3e045ad85d9166e29d45768b290f6616fc3818a3914f62c9c312873d144a3b3c50e4b5b96422c945768b5b164e2f1c0038b2b0d0a2ff60eb86a4978f2bb4590861f01e62cdc1358e4d0b822caa5adcb21164a187c0798815008a174c5ad8b3704d63934595812f00fa2094691892b125a24a447a8959143a17fc42185190f461c9c38f82370e52352a5adc00716b62caa4b8caed164a2c1c5978971164e189400e8b2b0cb606525adcb250d0a196c0dd497196422c1c5928b2f15da3ff44b84a7595da20e41358b25160e2c844078a7524ca210a53ac823104a2cac03e85c114e900ee5978b0710721ccc5928b2f16423e0401d48d98f6223625abca2f20d602c4946916096a708dc6e64b51a72e20e49cc4b4f8e863312591c839164a106c0624b0b805a02048ae82c71f8e4dac02092ed193d2bc66c68c26922723f44894a6388e639d238ac71506161c3a520c3d1214524fe6b08874927b25743a9863e8f7b0d4c84f46eb978e1ad2244c69d2351121e2438489008106f637581bd0e151bae05981bd00311a663d78d1f1ebd195644391bb04261baa224c93f07550c5603e8b5c831f1ef462341238d3211cc42240ef8dc6438203ece15031e2ce4816831516a203bc5ab8503127a2d840c78e15167211244488af10c4a01f477040ef927a2d8418a8b511c2a063c59c844911222bc431285f501de1c0c5208abf09962c2c9058b5f192e2d6c01f8b550d12298c09144cb87ba1aaa224c93d16c20c545a8805f01de) (ReplayFast.packedGroup 6 0x23e443e812b23320dac79b4205819a2c140d28b910c362c7c39e8c991ee611745d7417b963e03345828ba71776216c5b9810f91f6374a066c10f169a03345378b37163e0ee40d28b910c3601e439e901d02f62ebc10282410b122eec5d3874f1e6a491458f8b7306721cf41008a0f04fe1dc447987a313e644422c4c2410d9223ec6cb417ba03a2dcc03c810f019a29bc59b8b1f0c5a06947138b9113821b74402821117763ec403e85c1173a05ec04082c70b12511c78090988b132dcc39e8b4d0f464f9c8888421140e27ca0bdc6591c2e24ec3d18d4c819b2e0c02f81a5021e389c5a6811b1722186c58f8ae714d240745b983bd00f21cf40e88bbb117a2e9c4de8a37173a04bc03e8fb5274a0d6c2d186590cca199c0bd8ca518aa39c46c5888b114e033404f8d23125624a46e2894f18ca16220bdcb1f0e7a2dcc1de8ae714d22aac493894d12da27c46a490ef0b1226b411e851f02f5168e5fd898b132231545ed89c7136a348c87785f71ad107460e88b82821f40740874309975e00748e1410f86122e0c0d2810f03a323fc5d7410f86122dcc03c81a507be2e4430d8b1f177622f45d385a30cb213f409781d10ef2173428a810e83a32e9c39e8b831bda27cc4f88a911f362cda087cb83163e20dc1928421166e4e9408783c303a122f639f8ff88b470c245b98b1f034a2e441ef8b8300be2e9c4de8a3717f62e744c88995025e37144e3892300fa26b48778a270f46146459b8d2b145e17340694309809640744238b731ca21ca40d28b910c362c7c03c885d06720c245d787491966148c2e08b9d1d6e42fcae5899d0f46271c3b88545141e13d48114309a03a01e4025862d07be069404085c31c0625a41d58109254e34ac29a8fc71846302a0d2c1a50b7e2e0a102cb7300fa108c99f41a59776174c0d285c709f907463fb8d5c834b069442d8b73163e174c5528b4d077a01e402f86210c56012c0e890d50e7e2ebc9ba82410216022c7738dab221507462e9805f0c4226f42ed81a510b62dcc5d381c70ba626f458f8aa5169a0ef439e862115ce29a4555899118aa37144da91110b121e1434c8baf117a2f820d2d01d0b7e2c7c5828b730792075c5c1805f008a189c5738a69155601e439e8bbb1d2a2e9c4de8dd31ee625b44ba896f194a315445f88f910fa27cc73881d1025204ac0d28d4b2332498c888809f061208142d18fc28253075c1e4812893832e9c39f89c0932f0f4c2608b5692c306fc385487f8ee21dd42d8856c8fb73fcc5c746c18f461b04a63871e8d6f2bc43f4455b882e4f9c252831f0e410c5e20b8491091e0102167c997247903c61f48e9e80f301e45dd8b83176a041c01f80f1175e1b442df8b911d6e1cc429181b18c36315a078cb8310b606c2076c0f101da2f3a0d8c1b10e7e2e9c3a1804b163e1ca401f8b9d15ce29a45558bb5020e18345b991110c3227c44fc8b3713be36840458847184239cc03e8b0505560abc2a985bf1be22e420d8c03f176a041c42d8b73036216fc176804917223adc58281d70d4a2d341ee82b9969e32ac18b94da836306c4101c5bf0b8650bc04041b18b7e2d3458f8b73173a2e4475b8e2703622cdc8458ba7166e0d245c88b73163e0ef419c8ae714d22aac9e2873d2222186c49d823713e6197c32e88f31252227413f913519ca080c10681668363022c53781b080f30b3c03c8bbb176a1adc5d786d10ba6041c663855b0e6240d458f885b16e60ae42468b4c8d6f174c27e8bb5020e183474b8ba70c4221fc81a87db163e2c144e686b690ff18842e984fd173a017c5738a6915562e4475b885b21d22dcc4db89b51372263c44e895d1b8a176c2ef863f0c8613d427f855302ea38543bc87e10fce14f48d181a70bf51f6e3e38a6d0215117627a8e14859f38fc5da82cf174e1b2c3bd8b9d08ba174c1678743198d117643f8b1e859f1ca42e9805f0c1a1cfc3a28baf1776007499482cf2726216c15cc4fd163e2dcc55282b8859f1cfc00e84fd0e8a2c7c5dd8baf00be2ed4306808b00fa4dec5a6885b16e64ebc15cce9d13d5083e04480850d5e37920d8cb050c3a381a083c107057221545c781b10f46083c22e81070572258442a80070c1a39ac5b88bb316962e6c04a861b102a0b3c7678c870a3217e44ce8eb1138e1f6c736858c9d9f2d2c40a8ba5251628dc1768b809d632e6c4ce889d1b8a26dc16890e9163a0bb487f42cf97360fac7408b81059e28dca898ba49cd706c408382b912c221540038ca79696025458181b30d49297e30d8ca694bb184c57c8d0516cd26965c388051651258615c88550f46117408381b112c22d3c15c8007059f2dc43068bb321fe2c745c78b9b012a0b3a4b0c20f0572215472889a512c22c0a4d2c1b116e125863d1845d169e258442a8b1c92c3189c22e820f0f4601141e4873d0e3e297439042b98362041c22e86c1041e2dcc5c8861b134a297c58f82b91ca22c140eb885d007e2e7475b8eb10d8a25845d34a5d8a3208dc52e4e5187be3a0215cc6c114be2c7c39e804b134a041c5c8861b03622dcc5da845d041e1e8c5a68e271ca22c144238fd510ba186401f8ba71d6e321c9e2851910ca0ae42fc4e51820e1b040eb8e3f1571297e4d286c1020e06c45b9845d0f460bb458281d7169e2d3455c803f14bd2ae65c88eb70d49269636081071722)))) (q (q (q (ReplayFast.packedGroup 6 0x3ca439985bf159645bcaaa468d8f5a1ada2c5c3d322b1112e6eb84c2864b2b7c42d8ae280572b7c192804f00a201b40378071009a112c995802b0402162c39c804f00e20144037804d00da4cc40498fab11e627cc083877b0fc9162e027807100a201bc026806d064a4cc4225932b0d9600ac10080930d1a1ca4083877b0fca27cc4e486e915c61fb401f8acf0126215457386890b151a361da8325103e184c34688f71b423bbc571803f10aa2b3c3448ae68d1b013c028806d00de01c4026844b26561ce401582010126023c1408237076a207c309808f0e461c8428c87a30d19112e0158201064a024c0478adf0e7e041c39e844b1f560a041da8237103e1c8c30985190d1b5184824444b812623cc745402b95be2b8c192803f159e112c55b804f00e20144037804d00da4cc434889f313de27246258cf515a61cfc37e86fb00562b2c523851790aa2b9a015c7950055112e56f851707060fac22545178d1a112e5578ae315be0c9404586e5157e2b0c34883c913f621f4a85844b0a2d1b9622694a48d23013c038805100de01340369331020e024c3f390490ef21dec39486fb15a51a361928adf009e01c4028806f009a01b4998809307d6037c56381070e7a1fa44f989c919722b4c39f9158889710842268e6115850c96571844b15a60c9413784b115bd12ee711939d0f161be4b0d8585277e385ca8444b189761e2c37c8e23011612c462644bb9c46069471a81f92241112e192826f15be216c561844b07860ef455b8abb009631e4548444b95be216c561873901260244225808b157e1a342618e6108d2108425d95668d1b0c94049808f129e25444798dc5050a31c482444bb81162afc049809109761de43f589f313f623cc43e8fab0986080428bc4630d1912ee0458abf012220dc32c885500f21a2423486c31f92542a225c32515be216c56187390dba09bc0498ab7208a23c447a88f3195a25444f98a271cc21fac8248abf08421de43d18d4d106e1c7c3b78bef0a2d0c9656f8ae309760ed4027805100da01bc038804d08964cac137804b0dca2adc045869115762a442e6816f0b820364a46832517ae20c4a3c4a91959e216c56183c9155e211c4488ac7146e2b2a348c3bd0d211b9657184bb07861a4642d8ac28d1b348455d44bb8976188430d8ac70b1316fc56544bb95be112c394826f0126024425d904511ee23d44798da112a227cc2c48ae289772b7c3948093011e12ec11b828511ee23d44798da112a227cc57180930122162642d8ac310aa130c8248eef107e01e225dc729011e12ec47b88f3187a27cc2a585190e4e1e8c82444bb95be013c028806d00de01c4026844b26561ca41378fab0e52080425d8819070512ee10084bb0126023c04880b90b1241942a585030dca1464563872714de1e8c55787e5189204aa2c4c0b9011e02444b6897518aa22fc0958aaf01be017c7d68ac68977024c04780911a4241e41e98c37084211840e183610a32152c4ba887d0976384c561444b8e7e2b7a1b0c727254e0eba184c6b509e214d42d68a13089505ee180833a819b2e6c6868b8e80f30334184817b00f20bb42b090b1160a16fc5a683ed16e6075c2c4407982f601e40668361174e1d1427ec5c50df6117610e808086c30d845d7817b019a09bc364872b1776216c2e08b910a46186c5b98aab15ce2e7475b845d217e315c0e781d7133a1ec43d78dbe86c316fc0bdc309019a09bc5c1869109fa05ec1b08baf26c62e9c3958bbb10b626f45b9862118ea28140e38c9086c303340bd83f1061242c20bdcb05019a1a343a1817b06c11a3618480cd0d1a207a1b0c361019a1d1454889b7203a492a1b0cb830c46017c18480cd166e4554078801d137a13f45dd85db10b631544da924a8613206c1b080cd00f2449c184862d160a40745b981d70e86012431494db169a16262e08ab886c34074184862d160a2dcc0eb8baf0ba63104314861306c21176ab88b9c86c31704184d01d0c260d8461989b7131e0c243188bbb1706033481a89bd215e2e0c02f85da86130d8461989b7113a263c0668b3707d22e0c02f86130c562e446558309177613f42ed94bb13790d8664c862b08ba26dc5c88b73170603341b0874322c6316c5ce445d97222e0c02f8613131e227454883091776162403c812f0f1613f422e85da993332643184c33986618ac5c88cab173a13f48744cab80c20332619c0cd160a01846194c9986b60022619c4fd2495301627a85f297c31b245c34bcf954629845e74bb585621d925abc81116d52d5615081fd1b9e101a58fc3ed1d3d2bc61dd8f4d15b929a60038a92940f1a1c35f49eba3361ad2474c68b11d11376438888b118e21ac26e91169383327c35a48ffa1ea519a414cb13165640dc5aa45f7803621fa2a1c8410a86210a2d1d209025e4fd22a1cc33270907465868b3b16d63e4c60241a59c461e2c50786f927fa1dd20bdc01d09f9033680e8bbb16e605ec59b80cd160a06945c8861b163e168c5d38dd31d6e17dc0e889970a8517de58f8b73021e2e9a2d1c17b166e022c0d28e650b1301e464b81d082f72c7c0668b05008a06945c8861b06b60f1c0bd805f170653f4064901d16e6075c41484fd17760816097801d192e00fa0bdc079163e033458283c7008a06945c8861b02f62eec42d878b16e608140eb8975117e) (ReplayFast.packedGroup 6 0x1de400388550eb601b22c5c03512d6271c67e89b91f96458c5348aaa8a9300dc019833907861522140c27d1536049c53983a1151e2a2c30b803700660d4c5438129050229dc19c85498e7a0a146229028850309f454d812714e61cfc1d08a8f1516185c01b8033025229dc19c83bd0e7a29fc814858b12ea080447c828082531cfca894127874209f454d811b024e0ed499e8127076a046c02483a104fa2a6c54b812914f60f141e383bb150e29dc53f874304b61e5a094ca8b0a06049c1da83a1151e185c02f803300721522093c3a1151e2a2c30b805f006600d401c8129150e049c54b85030d76032453d83e50a931cdc2a4896d12d633f481287f71dc1049e08d8a8b07422a3c13e8a9b0e7e049c53d83e5267904a608d804907422a3c545861704fa2a6c019803509521b9454b873f024e29ec178812914ed049e01980350192049c35d88b7116a13d46568cfd0dfa409410087f91ad91b9608d83a1151e2a2c30b827d153600cc01a85030d76032453d86e514ee1d0c3188c508dcb2a2c28183a1151e185c01b803300721cec52b854887431c64553885b150e215455583a1152e09f454d803700661cdc3728a7311221f1c53f8a77077a289460a8d4a8dcb2a9c42a8aab0d120e8454b8a010b7e2a2a1d0c6e507420f64543827d1536224453984cb14ee1cfc01980350c4e04a609487bb11750e8655388df152629fc01a885510b62aac543882307421a243518a7a87431b941f48a7707ca2a1c1da8037006600d4407846f074224ac47a873d1a95237e13e8a9b0e7e237c55346e58dca1c662e38a928dcb09f454d8c7f0e7e0e445398c831516017c3098033006a1b9438c8991132a271c45f88a314f6032409383bb078e29fc2658a76914709f454d803300721cf453b92d30a8d1c6632d827d15364afc2ed8a7b09ea36e439e8a768dcb09f454d873f19062a2c63f865b072229cc02f8613006e00cc3728a7f0e3225b44ba8c5511f24afc2ed8a7b09ea36e437e8a7704020f04141471984fa2a6c63f861320511b9613e8a9b18fe184c814827d1536132c53b873f19062a2c63f865b072229cc02f8613006600d44b6897518aa22fc95f85df025229ec05c8a8717862a9a346c3db139509f6551827d151e00dc01c868d152e16ec5558e3713b230f42df90ef15151a3634685bb15551a36553880b0dca29ec3468a77006e00cc01c885b150e1eb439983c30e2e305c6a546e58d1a29dc01b8039154e215442d808b15562a1c54187ad0e66202c6ca8db68d1b09f481a8a8e8b772154553427d954e2a8c2dd8a93102217d401a803910aa2aac75b827d152916ee0038aab10221a3c346899d113a275c50e803700721eb42dd87188d1b001c555868f102200d401c860286a7216c553422586a6089224bc65b16e90c6e60584a306460c6a0d6c4970832105c722815b17ae06b442a82bf25ba001c5cc88371756385c5bf86b518522e32192c7290df22efa095c2c7057e058c0ad856300d5024e0428087062e1292048d1f914f1023e03e8bf700e32f4c2e7884080df25fc2ac40518a8604bc983404f809e1d0c3e18859169e1c8412a86b505da2154003871f0a3251c40288e8323f205b43bc806d971e2dc404a8b4b102a3ac42fc4051800e1f0c38f851928e243fc02f8b8f012a2d2c5c0881527163542027c7430f86215442c8b4f0e42095435a8007009e2e3c5cd8b71169604f404090fe809f2154581404d80d22b32010c02b004200cc5f4402b95c604ac3728091159601b4037804f00e20134028808f1e5200ac557861d1dbe2c12015c12b15be00ac55983f10c5a0c9457388a301250c9642a8ade81270244565806d00de013c038804d00a2023c79480930d1904ae56f8091159601b4037804f00e20134028808f1e522b1c00e8c29159d02462df83251586023c56f802b15662b1c00e8acf012240d456940918a0601b4037804f00e20134028808f1e521cb4015865b0c42302463a408f95c62dcc0158ab315be024c038806f00da0144048804d009e2e0c42d90b11586184c0958ac7011e2adc0458abf08d220945488acb206a40b43e3932b15762abc2818737077e419486e84c29523024455c8e891981023e56f8b8300562acc42d812b158e42c43098ac316e6024404783c5076e2abc55d862b04b62b2c4068ab90d8a26dc4dc889d152217e439b8ad715a504ae5618b7300562acc56f874305da16fc5578acb0092392c15c8aba811f00ac5598adf170642c4309885b15862dcc048808f15962ae436289b7137e227443e8fcb2a1603a42378c811575023e0158ab315be42c4309808f00e201bc03680510122013402790350f8e4cac55785030e6e03248328f6302552e0e5b9802b15662b7c049808f01220ed41f483f107da0f7455b8aaf15862aec23783490986253c45c892917fe2b2c2df8ac7242248ca5b9cadf15ce21545714ad780562acc28c852325662b5a0afc15f00d52c163428eee95731a143479566952337144e390490f4600ac559808f0f5a2b5c12d87270a32152a47bd1ef0b13086c040402b80562b7a28bc44d268500ae57185170056162400e8acf00da01bc0278071009a0144794873310161eb4411904913de1f96625917e8b131624372c5c1159d1a46025885b108d1626348861b0b111a46036806f009e01c402680510056)) (q (ReplayFast.packedGroup 6 0x368450d8937143a24a42df803f1d6e0124166873107ba0ae46b146bb84a201f402f8be901c609e442d8c8300f22e9ca4f85bf0fda1fbc5738eb71c5a287450d8a21144624a449b8da110fa1aec6d7861b05991aee02f949f2ade184c3988d630bca3852128c05f17d21ca4071827910b6527c024825129060f7494a8253010109465f4854f0e52038c54481071906017c13c85bf15ce3adc356885b00f21fc43f786bb1436287c4ef8dc50102170c619821d0a7219f437e86fb0a1e1de441885bd0c0216e43af82510542024a544c05f0f16457404046bb90b6017c2df87ed0fde30cca71463b96421aec59442cd9d6e01e43f7807d1f6a36bc1668da5274e2a2431d90e8990721545f4447988f21b125d3c85b00be527c2df872915e62d9435586270e622dac5d38c1590aa01e25d3cb2500be527c57987ed0fde2b2432b8b3b01e6350c4d0889d125e28748e98c71108109e65f4885b00be1ca4071827921962e9c6418c15103d32d603e8469207a339a5d3c05f04060fca13cc05f17d21ca407187f30fda1fbc7288e8110aa0ed403c82790bea432c258868f278a041ca4a8237143e37145ad8d65174d32ae2f98e172b1602025d3c73d161909e602f873d04f1038e5f48ba7285a319c02f87290e6e16fc4d28731173e0bb460b8afb0092038c5a1885b19332da456581d700f21a940038eec98a3037c9c84ba797d22e9c6464427884e223a5d3c05f0b7e2e9a533c73914cd2e9e39b872910b62e1c64c8855103e31446718ba707d63d0c5658b429933216c5b4805f011601f43f686130c5a2bec0eb8855174e1a3c7448e2c992325e44474c6d8fe61fb41cd839d047208f4626c0f901f600aa622d49f009217bc97d919e987b28946b08df297d32fa43988bac97d32fa439b8ba497d31ca45f4856180be2edc61e8b1f0ac22d2ca4f8b03188a2eec3038bef171e03cc30f8e4d189317045cd4c45976e158402f8007115631062fa8ca6987b017c3148c338102305e12a93f8982b4f142f2886497ff020402f4bf79e0607e40404bef8b7e017a5f4c73d163917be114915507d236e42f7838297c3452c9a2476d89321db25e7d61b0dfd0a0631a87ed0fde1a241408840966f546c59b4bcd81ba066a5cec05f0f463e3c61180809723073c5344b839cca017a5b9c7a30ee22c160838f2c844b202c1d783ad046e0892573c5c100bd2b8e5c694290d0a001c5cc4adf971a29845808a8101da434a56bcb1b18da2d22569c22320ed2b3e0ea81cf2c221c62565ce4b16d12b1e3d68cbd1ea901be3168afc80af015c03744df80f23adca718a1d113a137c5108da128e251248b18ac399e62e52139c5fd0c2a2d8c237827289bf3adc5c28b750cb6137a436c86d118d2afe217950c9577398c5bd4ab997c22e22112c46104492ace43187188dcf1cd455942df9702022c59342158a0630c437382df04290b6616c8e36956f222c38c4ab38a460904079861f0782387485089a10ffe440a557cb89172a2bf4079861f00290896a0a8d46806700cc112402b80562f3a555c02b1da11376019802b09b903b6019802b01d91a6601580330d3119560158654954f00cc0158df091b300cc01588d88ec300ac0198760954700ac0198fd2953f00cc0158ef88fbb00ac01987dc953700ac0198e0e884f00ac21342d9806600ac16c4a97805646ea27dc02b006613ea549c02b00663faa3f1c03300561f8a3e0c02b00661f020a5c0330056052a292c033005614920a4c02b006605220aec02b0066057210ac02b04292a460158dd882cf00cc0158166951f00ccab14a8b806600ac7e146a1805600cc3504a87806600ac66a4a8380564de253fc02b1bdd1d1e015874691c300cc01588e094f700cc0158dc694f300cc6ed4a7780563492434c02b10d129ce01580331f9d29a6019802b2345295e019802b1de9272e01990d880c700ac0198062886700ac219497f806600ac77248df80563d9a45dc0331f9922d601580331df5228e0198f48912f00cc0158f9e90df00cc437486d806621b2433c03310cd224e01580331e5521ae019886a90c700cc431488f806600ac5e6488d806600ac44b488b805600cc4494873806600ac4394889806600ac4464077806600ac03b4871805621c2443c02b111d015e0158056907b00ac44547978056222238cc02b110d1b96019802b19691aee7258aec8d5734445b246018fc21cc45d441f18c2a07c22ddc5230c2e340a2c5c437090915268ae85870bed050e1d7814307550e86a218b5c871b4d4c1d543538eee16bc97242819d421a2441e427d847a092458b412781a60e02090c44d242e01d201cc407081a05dc805403782620e34574403380662a8a01ac3d50d5500ce1d08a8f0c360e8454785bb15562034019827d153600d401c803714e60bb453b873d0d1e048481440378b762aac1d08a8f0d1e0e8454785bb1556203401a80390c0226744e3803714f640a439b88a3152d00de01c83a1151e00dc7348a7f00720e8454785bb1556203401a8601133a271c13e8a9b20521cf48168a7680672a2c0198a9707422a3c01c858b21dd00ce0198353150d00ce13e8a9b074212a41408a7b151e2a2c30b8033006a00e42a48a770b16151c27a8e15024e2aac42e87d50f162a7a093c27d153600e41d08a8f1516185c019812714e6162c2a384f51c2a) (ReplayFast.packedGroup 6 0x42b223cc85720990db62fa836d253a4a640e1805f022a0202199c08f16020bdc03d80e901e62d2494c833286db023c17b807b06672e0c3a642f7811e2eda0e6c0df25120202047c07b00be1cfc3a180ab011e0734135cd8914dd073602f85bf00be3c840e9805f1e4221640e686df086e31a41c091e3083a162c88641cd971e2c0c986861f181d023e03d874300be1cfc02587f30fda1fbc045885b10aa01f4423807917de3c8406b8fb5072a2b9c75b808f1c5215ec50e8a1f144224a444e8dc51b420e740008ff501e603ec57d8af31d56186c6cf8a9e811f01e475b804b00be216c423808b00fa153c3f687ef01ae023c7148a1f1b8a07343d18a130ede385c73d41cd81c61f82055c81900f5023e1ca810701c6023c57d8a3115e6584c57c8aeb15ee2bfc30d87e10d0a24ec19c85510aa602ac4fd84790cbe21f40e78a8f111d023e07187ed011e07345c28b651622374c31b86fc839b187c07981cd16ce1f8435d9070839b5604825892a811f2d0c64c8b8680f701ec135808f039a207c67183e507d6074e02f85bf171e170465341cd811e09ac03d805f0c52073404089af0bce07e41c141cd80be18b4314861307ca0f4c1f48967000e50f20a6c05f0c522e3c3168c40811f09ac02f8c4904d64e5c0e98bef278a2fbc2a7807b04d607340e989290c6a4e5c02f88650a1e143413d83331d0e09940a686fb03fa021c2db8283020e1e7c6ba82f70e161074492805f0fda1fbc03c885d0b52023a141c7c50eed05369cb805f10ca143429a8c870f46143c11b87ed0fde47dc0fe93b50bca207c1da814d0f8601e442e85a9099e132420b808e829b4e5c64387ed29121e7c42c884f05ee105c0a6427b81120214a1041d384d615820e6c9f3149607342a7807b04d64e5c02f80e3010207e437d87790fc21e8c6118106839b09ac9cb807b1496253c2b0886509ea2c7403e89f300be2cd40e68b031ca216a45a58b7108c633620e6c26b14ca08dc071854f078e01143138f7312ea22fc47c8283050a08041b6820d065e1bec6218779039a074c5518bb30f1e2b343bb87a304f5292e135939700be2fbc6198a4a8ac315849cb4a4b97de4f124a3cb15100a2c1a496c5bf10372694166885510b601e421a880515962bea3cec83705f2385a3b9cb2b100a2e4a37ec3390ee518ee93387e08bb32bdc6828b648b232cb45928aed160e2cac3448dd287e7216c9b98b1500be39444d28afb16d2038c2a787ed10aa170403c8b9310f201f45ce86b684d7017c101807b10b609aa166cb43100a2c82135c05f0b7e01ec13589af046e30cc31685c1059a1fcc3f780d707e6176440288551dda2d0c5b48d6500f10fce02f85bf00f609ac04089af03f2179c40d8382872b2d0c59d8aef1612173c6e9426b80be16fc2e082cd00f6038c3f68855103e01e447d885b076a16441ca826b01160fac03e8fb51d7e3fd450e8a23125221f41f9935916750fce69393a115e62be4575823706721c843d186b685732e4ca888b4284d7164440f83b510b6017c42a88fb00f216fc2e085c30fe60fcc1358b9316862da415c8c3c84d701e402f80810fda1fbc4028b2504d62c1c42291b70672288c598887d14fa12f42f98421128d164602f84a58b7e30ca21ac63b16490e5602f85e900f6207c1da885b10aa23ec03c85bf01020b342a787ed0fde0e5441b8421135e08dc0fe8775020e525450e8a1f123a24a46e2843501160fac7da93a116b510d63f987ef086a34cc6f9826b100a2da21cac05f0b8635da175c55b058e0bac3ce42cd80f6017c3f987ed0fde2e0c5738591040602042df85e5135e30cc12f81fd10aa207c11b81f9034a01e442d83b50df6041c2a1883114464f94252887d1a660e5403e407b80f650b4166859180be164437e46bb9b8a2672166c05f040601eca16805f0a1e2edc1668b6f1666038c3f68b49010216fc4d78c33046e07f40fc8b1b0df61de419c8a7524823aa4525892a859b017c2df82cc8667080c02f42cd80f62edca16805f01020b3437e821d03f24f12166cb8d00be143c2f48c3318de3f9c41b8b1b17621de49308f90857308dc781407b976e017c04085c10b7e1aec1669039070a492403d806b05d607fc12a82611af2215c15c42cd8d760b3402f85bf171a17045cc8081176e2e0c5d187f30fda15d433a8ba7046e09540fe8261163602bc5a48b5d066617cc06f8b0101e60f041cf892d12b248b2199cb491636017c2df8b8d0b822e6404081e714c2038c3f987ed0fde184c2f390fb070a0e0c5b78421076a38242318927125624b4571893711ea2564204833319ca295a5d3c05f0b7e170c78146bb80be16462df85c317ed0b3602f85bf0b86020489d805f0bda17045cc808103ce16fc2a78bb717062e8c53087f30fda1fbc87d83850dde0e0c5b7842120722d741da85750b22080c9fc8c33169208dc0fe8b1b08c638243ba892712562ec449b8edd0aaa295c20442b997322d245c68bb900be1fbc9978b01150203cc8268e4d21a6118473f8b0481c7038c02f873d16362ffc3988bab0e5209e62df8c1684a3490428786f881c7038c5f48b8317d2038c13c885b00be527c2df87ef190601e412886bb0f1600fc75b82b90c2655bc30d8dae8573017c5f48729190601e4128807d01c609e442d949f0fda2e9c35d878b020e36dc511887d1442))) (q (q (ReplayFast.packedGroup 6 0x2102029c7ed03821aec42a807900f6216c42687ad01c61fc43f78843143a27543888237113a2fbc573805316ce2d94579861d245a005478f8b3a80a701ec0e082510c3e1aec42a80790fda1fbc42d884d0f5a210c50e80e30fe227543878bef09c2166450f8dc514362574045807d0e9e3adc4968af915f628c402981731ee2109402b492d83821aec42a807b00f21fb43f7885b109a1eb44218bef1d6e28846d0926b124b189c2ec484d811601f402f87ed16d621344c38ae71729213657e8a211b4216fc5c492f90c3a358a35dc25100f6213435d405381c61fcc3f887ed0fde287450d89d5126e1c44387840708121664270830503de05540a9888f12f2219c0298558909b09440e0805f0fde215403c85bf24d626923e8d43509451e2644389e90f11187e0e088550c3d1e7e4fa87e08dfb25fc4f7461f97de187a35dcb9f100a2cba30fc1c1007e3adc03c810704a201ec07187ef24a228744ea93350c3e18a63bd952c8c3f038c3f78eb71b1e4942128c1c100f6038c2a787ef15ce187c03c8bef1d6e0944314810724a2287c6e292590382187c1288bef0a9e2b9c314885b106e19643f781c100f201ec75b92511442368450f8dc5143a275408380e327561fc43f687ef1ae649f45c48b8b149a063c2b0463386aa4544696462980be1e2c7f387751c2e0af4040425197de187c2a781c115ce094440b885b0c521e2c31b462980be070431686131d6e01e403d87ef24a22874510889d13aa36849d58a5d1ac646bc2ec425188422fbc30f854f03822b9c02f8eb700f22e0c3f987ed0fde20c412887450c52216c188876f0eea206428787a3054221049208081143601f449b8b551f6a101a314c1c104a22fbc30f8ae71d6e2e0c03d80e32696041c3a2842100f21fc43f687ef10b620649288a1d143e288c4ea8dc510fa4eac1aa87111a5a08dc12083c306722d6c6e784bc84a30704418842117de187c2a78ae700be3adc03c8b8300f61fbc42d863724a24d2c3148a1d144655bc72889d510fa4eac1288cb48c53070442d87ef0c3e01e45f78ae71d6e01ec3f694e3143e371450e89d5103e0ed45c180e30c5218ca31bd4390eea388c5448a6a8c6701ec50e89d503821fbc08393ab0c662abc5a246338c662cfc5a0884d15dd18ce3f680e30fe228744ea870f0b32287c6e289290fe611bc90d958912aa00042b0462990b61fc49b181a5020e48f465f83548c3f21540e045b781c61fcc3f887ef197e274c49b84070eb22f620e0c07b175607045738b9913b2256485f85b68bcf1194551456183aa073c54341c180f62eac0e085e7176107060e0942d176e1e2c2b045e7999a16de5f78b8c8ac301ec5d580e30a9e017c3f8876f0f4632fc7fb450188ce2a8a220cd8f2085070602f81c10a022e8c03d8bab01c6153c2df8b8d15c64d3429180ab293a110217bc0df1c2e20cc17b45018ac22edc42b877903822e8c5738b9900f62eac071805f16de16fc5c68ae3269a148c85f899d113a37746e289b70a9614043f58a830d8916464ea8be68ac32b9c5cc807b1756038c02f8bb90f5a28547fb436997ca2e32199c0692a6107065c18bb681571fc4787408f97ba0da203dc05f015640ac02f80810156017c2df8b8d03ce0ccc5d885530aaa01ec047942d0e822c6c5db80e30fde07049a6856116923e4458286b7002a0cbc6264561815601ec047942d176e070402f85bf269a2e340f3863506662ec42a985550e822c6c07187ef1c06215c5dc8b050d6e005419780e915be0f5c1d741c180f602ac047942d00be16fc5c6833317621d0458d80e30fda2dbc2b08e030b224d3457181c113e6227483885f901d21464a258c468b2302ac03d808f285a1d0458d8b6f06720ccc0718bb9160a1ada2b0c0ab16de079c1998bb10aa6155403d808f285a1d0458d8b3301c615844f981c1867207044d6456196923f145b78b8d0fda24a444e913518da11ac01580f9269a41c2199c0ab00f6023ca16874116362ccc5db854f00be1fb43c5831102da1dbc2878bb90f460ccc2f48fe6866731bc9208b6f16ba11a4a368cd8815701ec40b808f00f61cfc3a189470e060ccc23c8339272e038c2a7805f0156215403c85610b2222444d28ae70ee61adc3d181070ede20bc3c88bd70a2703742894591928e017c3f685c10b221dcc402868915f6189c3ab81d700fa1b145ce83868b1737144d64561a72e251c19c804b00be0b347c0892d272e215403c805f0ac228942e087728ac311bc50e8a23125221f490d8ccf098511e67ab836d900a2c92199c08f00f61cfc42d9396811f01ec047881700be16fc1998633011d0cce047805f0c5a0ccc5db40ad889a02b441b433380f6023c02f862d17060db217bc3e725a1023e03d808f05ee2e0c199836d80be23dc3a64333811e017c7fb808f0bea2a0419985f505ee023c02f87ef06da110c23c8e0315ce2e642b08bb921a6393458284611c8a02022b0c4932986330a23cc2f706da110c2fa808f1602017c3f78b4908f219643368e1717322b8c916899912ba190c0a384af010111e60478b4905ee0db42fa8b0117061fcc4a1847910ae02b45dc8ae31636350c1e089a1113a24bc50e90c51a8a11845d8916917aa53843c891e30fa24ee223ccb4916022dbc2fa8ae317f90db62fa808f16020bdc5ae8ae706da2d2423c8b6f15c6) (ReplayFast.packedGroup 6 0x2e5226ac29b1726392c5a08be5205a2e52269c79711b113465cd84d115f20a6c5c9880304de1884281885510b601e45b384d3172a1f1c5c285db1d6e2a82269c29b1726071c39b85030c42200c36487ad20fa1e1460485da89a32e6c312829b1726216c5b383e58a0648544cf429b85362d9c19ec85b17350a7e23d9046844f0f9442d87450452469c02492fb053e089c19f8db9211a0cf47064477a02a363423b44cd8a3234ea238c3d32232020214cc3eb00221e3c3c687690f8637343e98c1c826f34d411480f104ae012409b829885370a6caca445f9fb21b1a202c745009e13f2178c62b2ade16fc552429b880a2e6a12bc2290e8a0fa414d829f06260bc41778d2104ad1016254840501163af46b78471170a330450e89d508be1d141148e23172e03c41f48b85199a2e54a5d85ef0c61117e2548405011635bc75e8471170a3304511887d101a01f4589926315f21a4422f89aa88e312a4202808b1ade01f481a8b1308e2041c22f83f31d2911c64d689ab13de27ec405880f189621f45ca8b4112ee498c4488bde88bf041c3d688bd172910162029035021510162028b950e7e117c3d181071d061e2c360445f880a2e5441c8eb7170a2cac22f847126c6184c564880d09522d049c28349076e45f44cd8a1d0a3224a443b92b288e31cfc2548af91c9616845a0445f880a2e5439f8b85101a20e475b8b13096218342b78840880b20e475b8b850f5a1014589845986721ccca2e4405970a20e475b84a9080a2d04ab78459087626dc52e4459880a2d04ab786130f5a2e1440688391d6e527c5bb873121ce22747d244058f5a1c0c41c8eb7170a392c8be8af9143a4d8c44e861315850cce1a8847515190be639e877b205e33d211dd4751f71088604480850d5d076e3d58aa283a7065c22a418783b6074c42d8bb917321a240c341db8f1619b474681d3268e026c28794fe83a71e2c42f873f1c2a18dca6b85c109d5070604487cf2165064689d86fa830f18d441c805f010206445db8a7d030d06465db805f0b7e39940c88c330349064602f808114fa3f9c7328b330f1620e45ae85bf0fda1fbc3a08b1b1fc62dbc2288c6f09a6131c268934d0d5a005c28786ff062207ec2af879b1a2e1e8c0e480e921a5061e3c5930a81c731bc98840d5855e0aac551407b8fda251c4d5836c80a7014c06a8b030c4e07049cb8187169601ec5d680e303a6001c5cd8bef171e064485f8237113a08ec4db8a5e83a7189c5d6805f0b7e2fca0e0c18700a62d2c06a8053038201ec2a7805f17fe16fc0e9849522ba508c3b794390eea586c0fe86ff0a1e17b42f4806b03b6050c1ec845904420ecc5168e55022908863e887c90ed9076e1e9928883a7017c0e085bf0b820354029807b01c6041c3f88b03175a2e3c04a913e83231fc45d68b8f012a365a03fc07f21e647520c3c05f0b7e014c03d8bad01aa2c0c0c393970382038c2a787f1171e52dc70e899d13ae4f8c65f84951ba1061e0c3805301aa0e240e9418781aa014c03d84a903222eb4581862703b62fcc2e3807b00a638940e08079174a03545818a65175a061c07187ed0fde2e6ca73895f158e287450f85790cbe27546e280f70e0e516c43441db90b207020c8c1c1030e0e2406a805300f601246d4418781aa014c03d87ed16062eb45f786e7171d035602f81c101aa0f7c029862d01c601ec1289363163a017c2df85c10fe202545d68b8f1696186c08cc2411b2d035602f81c10c5a01ec029825126c6012c0ed80d50bd64b9c860814081ab017c071807b0382014c128862d0b86046406a80dd03b64d8c02583f30a9e217400385bf0bda064422f806b08e2041c0c387790b2a026c75385ab010e214c0f0870b08c245c4661807d166a2dc45d98bad171e108c2db419184421bfc3bc8f75030f041c3f0947b13e50466071807b0382014c128805f0c5a170c0ed8e8126c6012c1f98b1d0a9e4b9c0a085bf0be606dc29c80810b82143c37886f50232064417c806b030e21742de8cc306660eac56685f7020e2dc45d694b7171e0ce430d80952b950cce3b6884f10a216e217cc065218506460db84590322117c3858405075252a20edc05f038218b403d805304a20ccc17c92e709a6076a17cc07b0382014c128805f0a9e170c42c80dd01aa0be4035850f0b7e4c94238c4950eea4574a1c955a85f301ec0e0805304a2017c2e180d510b2088402f85bf0bda3dd499241db80be18b49b1804b1d024b9c0a085bf0be6076c0ee84cd09aa020428786f10dea04640358a7105f10cce02f862d26c6012c1f980810b8216fc2f585e906664b9c0a0819303b6133423881190b260eac71d86fe88e3324c33f43f387d60732128c05f272e037c02b805f272e0fac3a48e8080a701ec0e0825100a6045c02f87ef0b7e269442a807907e64fac9358805173d045e02f80df0d22015e08b808080a70704128807b00a6015c60a83f384a2070402f861f10b60db4230874f00f6038c3f887ed0fde20e4239847108de0b342e087730d1213845cf95d1108228744ea8711046e0eac40c83dd0b7e0fca270c0e30fe21fb43f78805165e3f5c4208a1d143e27546e2870f1ee216642708c910ab10db61b68b688d7701f4a06846906d9015e230805f10b61fb43f7808b00fa215403c901f28be50343d69079046e38dc4eb8a1f11f6)) (q (ReplayFast.packedGroup 6 0x18844e68b0307d629b440f8b8f12761e8c0838c870b560a643048bcb1c2904de42c82790b1a04dc59a458d8e8a16348d38b0310b2001c0a48279170243fc56d92be8b1b001c13c8b810c4243fc04a8b8f0b1a3c748b3458d971e001c0a48279170243fc02f88590e8a013c2c9810721d226dc4dc898f1b8a2fec27a858d0b661f8213cc74504f2001c2df8b8f012a1d142708b030c4e21648b3889d136e001c52f81488b6716340038b350e521cf43988b1d175a216413c805f21fe2e042d987c7225916ce00386210e7a2c7442c8731175a02545c78d73255626dc581898f0eb62fec29e806c84f3020413c91a48a5f006c29792d88b571cfc3e192dd2a82321c6e68e8323f21dbc509877720ae480c93f82648b43062c0de459988c2101a2c9c5ef026d15be06180cb156515660578b888a3b02bc588451380a616ca268c86f11d902be347868500f2001c0a4408390ae216c2e080832616385c15f8e7f015e13245688bc281071e2c5eb87911d66038404184c90dde478c8b444af90ae216c5dc436990ae216c5dc85bf095e0da4268885b171a2e8c009833d18ba2e62268c85b17550da642d8bab10b60da2257c85b0b7e4d321a2cedb1d7a2d8219ec85710b61e2c71186f90a1e14346378e7710fe3f9c1738e16853702e460242318cea385c3369241246a12ba0f4c6751c2e19b415e85f682970f6ca7883ae8293566c087c07902962c4c14d8b93001a2ddc0a4920910b62d9c0f48b9522ca2d0408787491ca107a675e808b0c1a216c3f7814b053613f42688e17105e20cc15f802d0a920d14118879c829305245cd41938f66223a0a4c85b0536052c0068b7716262e4c5b38149168207a40c9808b16560cf408744fd81162c2c040879304c2133616391ca867b2d9c03c800d16ee052c589829b172618b472883df13462e1402587490c32186c4b48e03172e03a408483ab06c2118426641e982962c4c1e483c315f21a44595419380f201f40a48b4102962c4c5b3833905363cec0c98b9510161eb46e48db6832701e46b7807d02962c4c5b3833905362e4c0c981e929922caa0f4c00d16ee052c589829b17263624087c10f15f1064e03c800d16ee0a6c3f687731b122be447d81e882932d9c0068b7702962c4c14d838902921dcc0458a6f00fa2be465084fc8293052c03c838916262d9c1de880f05362e4c23791b7172e0ce40068b770292385c0c99263097a2be42108a6f1052353415f93e68327252c6258d0b09f905260a5807916262d9c1de880f08de00345bb81491296312c47d884482932d9c0a58b1300f20a6c5c991b7172e0ce40068b7724c612f457c84210c5a20dc03a87910a25003603c814b16260a6c5c98a51100600345a08b9b1e76064c32c866709a20524045807d08ea0cf442d8b670a3a498c8668af908420fac93b80748a3b0ef419c84c308ea203c4a8894b1b8a312c72c8cd109ab222c54b8dec8987203c5318f151a11052614d8b9310061964268814b1e762d045898a51165608441dc885b16ce4e1419c80bd084220dc3bc81490d72533426144d18536052c79d8b41101e2c4c5c98a510ff61ff475e808b10b62cac5b3938504220ee419c80bd084220dc3bc86e9138a273c6528c4b17b621f44f88cd121d62a6a0c9c07917360a6c0a58f3b17262c4c0c987fb1d7a022c595844b8c4242e219ec29b17262e5c199c1071d2d064e5cd800d1682052c5898193077a0cf20c9c00d168201e45cd8193011601f4407814b05362e4c19988030a0618842ed898b1322312c5ed89c7042b36044b9419380f22e6c14d814b001a2d045c9880316262944595885b16ce05240858eb6801b2e6c0c98079001a085442d8988842b085419ec85b16cd085657c814b16260a6c5c981e18c46140c880400d83262cac2e9814b16260a6c5c9800d15f2216c552419385362e4c40185d300f2052c5898a51170a3adc30a880d0096140c39d8b9b13762e5c10a8b2b10520844006885b15f236b45b383c3221228ec05c80c303721de454b819313961e8c37689c91f4906e66f68db51edd064e1ef87710ede13cca78813b075a06e420781e1032620da10ac29b17262e145f28b95101a052c589808b07a6265c42d8dad00fa2d9c51789ab01b602c43d18bd709e61dba0f4cb6702962c4c03e8d6f24ca38b20a5cb9b10aa07a4816833d16ce07a43a1814b234e2be40eb807909aa2ddc26886650cce0a6c5c98a5116824e141df82150d261a54534844b153d085603c833d270a2d9c0f487430296469c57c81d709aa2ddc310829b17261b144db89b312de312c8778e530fe9052e03c84d516ee18845cd829b17261cdc281833d16ce1344332866703d21d0c02f826f14a22e1475b851d270a052c10a8b2b136627bc0458efd153e3af46d8451da05a07a20a5c62116ce29445a0938506920edc10a89b3129624644b5814b229233fa10ac80d189633f43fa8e530bf107a65cd829b17262e5439586c9067a2d9c26a8b7700be134432c826f14a2140c33386650c42215403c880b0f5a41f43bc8787152e20dc539883d0842272448e896f13aa221461890ef0a9a38dc0f4851d008e0854910886289fb16fc5c244eb8c36148c3628ddd0a96073c0238885111913861f88e8089a313445bb84d585362e4c5cd85bf10aa216c5c2807916ce135457c82ed17ca) (q (ReplayFast.packedGroup 6 0x3ad404041b1801a2e9439c8059160601b45dd8a650b8218740879209184e1adc6d88a21066a0cbc6d08aa680b3016417680bd975a01b42df822680b306c402c83df001a01b45dd80bd112209ac5a88e03247102f602c8e510e520f7c0068ba500da2eec9d18bad1c4a02f49fa93510b82037c85194e7145e384c1d38224817b2eb41ef800d174a01b45dd92390e0208dc5c78c4f189101660368bbb1696203c58e800d174a29bc59a9397280e170404085c324124a2c5d9805916e20ce49e080bd058e10849f38e4504a30a74972405980b229bc006806d17762d2c40785c124124a2c5d985bf0fb62e3c04093970e522c7408d84a91f622d7c30d8db10c92287450f8a21113a37146d08763202a3aac080c8a30d8901664558e8107d60ed42d485f516962cd41a4800d174a501c9cb806d0c0e2dc45dd880f163a299419c8059017a10bc2e0810f0fb6482491790c722f21a8c50e8a1f04721b3407c89290202371443187a3152e38ba006c00d036301b442e400d801a01b40d88227175906c60068b8f0c3609e458e825116961cfc03681b12412043c5dd873d04b206542d48b03245a03cc4ce8015138e1e8c89992c284f309445a5873f00da06c4904810f177600345c7880d163e184c12c81950b5231145818b35245a0eec07989a1002a24bc3d18b5323a509664db89b3113a312c6868295184d094639f806d03624824087800d171e2eec1ec881f0c26094471c8cc504b61e8c08883b084a301b4904873f103e184c0068b8f021e2eec6d88389101a2c7439e8251023618b402f8b8121fe06544db89b91366263c44e8dc51896177c8388489202a027c53f42518e7e207c00682030c6106c62e081b0844f2e3c30d8bf28363007439f81b1166a382c89041b1801a0074036812f00fa1cfc02f8bbb171e203462d80c4801b16fc0d9873f0362132c8d3800d025e089c2c99030844f16fc0d981b1099601b45dd800d025e504403e8b4b101e1cfc8d38049234a168c5c0822707da3a1412c82c904a228744218b0517ba2dca128cb0316962cd41dd891d12524b8c3588e42801b16fc0d9873f0362469c58184cb00da2e0400681951b4626dc113898f257e2cd20d9c06d0b462e045dd93a3175a007460641b180da1cfc0d8839107de21720d8cb1d0e7a16fc5c08621160601140d88dc5138e4b0c2a6851909ea321c70a87a324b106c62df806d1372171c0cacb8121fe539c6b440f5a98244a204ac319136102460fc826680db2164048806d1606189c00381b3012a001c03681950b7e2c0c3138288812b025411d8b8e8123001c07a861110b2024207ac06d032a2e9439b8b030c4e001c0a4885916e202445d9810726ce1f844f889f913be36848348e7281232eb4048806d032a2e94003804f1d5a16fc04a409180da06545d287371606189c003805f21fe2e04459938b132230044e38cb91ee62ecc0278b1c80db0a640038a6500da2eb4048805f21fe2e04310825101ea2e944598a05026f071c62a8785136a1a6207ac2510f4606c40368bad000e05240488b8118522e3c315862121fe017c39884a9026e0bc407a8b1d00962d2c3b8876f06720ef44098241277e1bfc1008a0f04fe4474773425180da2eb4003814901222e046148b8f0c56188487f805f095209e409b82f104a22c740258b4b0fee1ffc4d683bd048214da13cc6210e622e94459938b140a071c4c887851b8a26b460442518e6212a412841b180da2eb4003814901222e046148b8f0e6212a45d981070da234f41288ba4812301b45d68731000e02445d981070da216fc04a8b8f296e06c2128c13705e22c742468b4a812316fc0368bad0e6212a40038149012a2e3ca5b861b102208ec85f81d5039e26644ce889d194a37144e389d7136e37042a58f4109ea010c4238b35012204dc65986ff163a283c6ef89ac81232eb45328ba504a23b8c13484d280db12a4003827905da01b43168b1d00962e946338847166a501c9cb861917661f0c28483331bda1de40b68771012216fc1e340918f86001c2c380910e4e07f404043c78be602042e180dd03fa0af403587270abe14d2199c3c313e627e4479891d113a368491382370e4e14642df8095171e186c35f85f90cb21fe460185f284f32e0413c8b1d026e013c5d28333176509e65c08621000e43fc02f814904de1cf41e390e90d7e2e3c341889104f22e94459938b132230046e289c7197237b44d6854517661de43d1851915aa4b7470c92ca84f32d2c00390ff1702188402f83c70d7e1a0c36381d5029243a45c788e9140e1cf41378a650e7e09e42d58531166a2ecc083928f06922a1c0f389f3131e24742ef85db1afe13fc27b856e878f1cf44db89b9131e37142ed88b31bda13d43bc8e14832b04dc58e80071606189c42c8b71032a1cfc03690ff13990656313800702922eb40ca9543115643fa036c137163a1cf413c8b350e7e16fc5c793c50c3608dc43284f500da2c0c02283c71ee625d447c8d4b053321645b8406d8e7e16fc09b8279278a2194286827b046e2e3c30d80070292025458e873d166a299442c8e811ca22dc41da8b4b1d0e0ce440a86fb0ef21fac0368eb113e627e428d907111e6368407c827f1d563d0454942798e7e04dc003885904f20fcc581862708e216fca1e42798e7e21645b88137163a001c0a490ff1702) (ReplayFast.packedGroup 6 0xa1a14dcb3b16422ce47da8e011db109f61f78b3b16960fc4584833907d62c841da805f000e0de20f4cb4b0b8211641f58b2107de2cec1f88b0910aa2d345a182eb261e09f40f487a30f5a2d1439080950ee107a631683eb16420fbc59d83f1161221545a68b4305d64c3c13e8b410e7208441da81e9084220cc2df8a17143a2474843829b06dd07a642a8b4d07d62c841f78b3b07e22c245a182eb106e07a404042eb968e2c14845427d90620fac166862d10aa0fbc1f887910b7e020413e8e2705d63ec459c445990aa2d341f88b0908b21de43c58b470b7e498459f44598c5a21545a6930f07e20fac08580810b86064413e4287969a2cec58483391642174c403828721c60de6097803f011e2ce47da8e011686108cafd42878ba635a44db89b9131e37145ad81070f5a2d1445e82d884fb2cfc5a2881f10aa216c1f88b4d16762c243d6845883732ccc1a5882b14c22e8ca168ecb121a256c44981730bce18fa0c0c05f0cd105f60068bb682f312f40d184c481df12a41f9806f003a2dec5ca86210cb61a245d6808b12fa2d62037ca9d05e24d72010c339173e09bc533821107861964254802100de247c6e288f50fd237b47d487790b021e1c5d58bad106e460442a8421175e51543d9847302fa3ca2037c02104fa0ce45cf826f14ce08441e188050cb229640bc87eb037227cc27a857d13923e643748183085a1ffc36786cd01de2eac41e837510d62dec05c80bb00de17ca0bcc211078609bc402865909521de42c08787175a06044f988f3244e20dc2108cf902f1060619c8211078609bc32c87e91bda16043c38181175505e652c945506de40440bc824f06f220f20c0c779095220dc8c0885508420c345d7945506de1ecc2398e7480430ce45cf826f14ce08441e188050cb2253c4a8894b11e624746e28c4b244e0a1c3f48ded06162eac3bc85810f0e2eb441b885508422ebc1b88a1906de1ecc3fe818114c6008213ecb9f04de299c10888050cb209f44a78951123a371402e85931bd909f65d58b9f04de299c19c83c30cb2342413e891f1b8a1fa46f68bad230221542378bae84fb2eac5cf826f14ce0d241c483390422201432c8d7f00ba10840c18bad106e1de442a87eb03722ebc9ba89ef0afa11bc13e8c4b19a23ca22c9c4211a322eb213ec3c3042209f42359227194643922c6c7f100a61d722c1c34920e5151603b89168a6f322406e8caa8a631544330863e8a131a3435a44ef98aa017c98185db0bbe3e9c27f856f0db21b545d444d398723432265d4d709dd0c6e18d912104c241e204fc09f073912265b28ef716d5106e406841b165235645884027804e008c2f1447192c21072225c3b916190fb615c8b8687b3183c35443c78f9a4adc3b689c087631f0c96e83a799be1ad219acb5716c90cce39d844a811f0074097808e865f02840ba815685b331d45a1415982b2230c44742c99896255c889429983fa4b92047cbdd011e4efc70a42959b8a041c4d6426b88c6196c25485d3009209ac09e88a51a6a40d412b8b288513204c807426b8ba648442e9805f001a196c4cf89b71366263c62585db144a21544de40f1811601f41a8882b0cb618d4908863104d603c48aa92ff10aa01e437b8eb7158e06c2135c07d08c6196c06b826b15ee2c444cf8fc924c509ae03e846306a2196c0579559027a35a4614893b136e2bf43d1903a846749a47448a248413196c6dd8c748363484457a8afb0cb6403a0cacb310412336c6f041638cc213fc2a88582821f15542a882ab156501b64c589191e4501860b1841880b314147f6400d80da01640068ba500c2065205ec2532a55018602c801d00da003405e8061021e04bc03e8bbb24b622445c7880d2389043e05e83d300b2007403685a3170200345dd9497205a171c8908b8f132e098440683ab186e11840848cef0a320d8205ec00d00b22e049c5806d0b462e945dd8b4b017a184c0878b1d036218ac5c78289025e09ac03e41b180b202f431885c7001a2e9402c8b81021e2c74581873b017a184c9c590ff18ea26444e38f72821f01640068ba500da065402c8060817b02f408781b104662c72144c06d00b200345d28195832a2e020d8cb4b03622e6c02c812f00fa01b45dd800d17024e2c2d18ba50b8e2e3c30b826b9b622e3c30b873b1776203c986887508ee287451089c9131e25bc44e8da11ce23b342a687631d5600820d8c06d00b22e040068ba50c6a065687f819519d231d2087c059170218841358b1d0362043a135c059170201b40068ba5175a1b2405e8bbb1696203c9c585a300be09bc120826b166a4c9c1dc894484d700341f58749103d043e02c8b8100da0074087800d174a2eb43648b7117762d2c40785a300be29947128cd7143a286c50f8a231392263c4ea890d147e371443e82d9116506ce3da823d1a6502f60368b4b1606217405e81b187da016485881b2817b00345d2873700b22e04312938b00da2eec58e80450a9a25ac4e38c4b1372065409785c700fa21d45c740598b7e02f402c8b1d0e8630ca02cc5c100b1033649f8f0a80b302f40368bbb171e06c458287b30f6a1e8c02c8b030c3a00345d28a65021e09ac5a58279019a1464695808084f31ce44ce889d1b8a26dc55387871f6d09ae5c7806d021e09bc02c8b030c3a4c345dd838901e6303c7268461044f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216c045948307ba18c409983ad0c2232cc9ec86f8826704cc94a8253075239fc1a191751966041230bc00d205a2154304812f00f20f7474f860f262e3adc0a4865b1f16196c3df4611a8e2052441183dd1a5e0eb411b8461263e287444e954d0cb6379c7c5460f81160d1a304d02d16f600340458b2710b62d8c1c783dd025e052403c882324d2202c3d68841143a287c51189d51b8a21f43048e9f103e2de43948cdd044a1f848f082370ef22dd41d58837021a118421091aa8c1349a45bd87ad0292208c40588411442368430988170c12469c6828af48c1349a45bd87ad0292208c4058841143a2274a244605829201e44118605206a3adc9288a1d113a51242f681488c0b041c0a480790c0a2de45be8b7b12921cac220460580f2022c1a386048c0f174c00685eb0116181444880088c0b041c0a48eb702d6309c2f6c65b186917ae045873f250e0d1c6d686408bcf041c4118b6b165e1a2432d90bb15fa178c0378f248bc7196c7c54473921a565a238ca550e563382055c61b0e6202aa012c023004a0dba207d31b10b600fc42a8eb7262e18342d88ced1436277c50f8dc5049602041478421144621f408382a103fa103c1d583b507ba0f7c9fd8c211a0d0a3e083860d007e20dc3bc825905421d7c300425988e2105a125c2310101048e32c85e30ef220dc210858110aa16c4411885b0c6a022c27e85bf1d6e4c5c12587ad0f661ed47c98fd7173e2e24010865f0f0e186c12c8b171e52146c091828f1439092e2c0865f1046210450e8a1f1b8a22741c485d30fd2092c5cf8b6b165e2e241aa83310c3636c4672828e8497210450f8dc50fd2516c511887d143a275448e843b134a2d945948a4d170e2ae44d683310e3221c466e88d711ca222c454824b08e6000c1a6820b1d32033c1bb45e390aa16c4411885b0c6a022c2e784fd0b7e4c5c75b85e31b262e222f1c8230bc6179c3d687b30f6a3e4c7eb8a59173e008432f865d0c36146c58b828f136e27cc350428f87ba296444e8d670bfa03a40768d2f15fa3944316828f12d1179e4118d908bc7208c6c882598f5a1ecc7c98a59173e197c32e861b1a1a267444e8dc5136e096227ed02d09f9173e083885b011616fc6c78635020e16c44118c27020e16c475b9251205a57e22dbc5b70b621a240a485cf11f604ba2e7c5c715c516de42b885516dd16ce53483b7098a260c2168ab68b6301e45dc45a98aaa154455945a38402408a2d0c42f06e5164e35f87d72a0a1c622bec5210acf158436340a3875e475c894409f8146027a241c3d1207251e470d40b38b9202ca22cc3d1092651e466181bd07590fbe3c2878703aa2b3c54b840d03de218a1cac6b5041d0e4641b8379882e0afc70b4329869e21aa190c25b1d26121c8ce431d886e0e141c083e1045d077e1e68eaf18e6135c08981de860f0f341d542eb8d6a0b1c99c42318cee08c20a4c149173106260c486ee85b3011c4338882859b1b3453b42878102170c12a872708b614d20afc3d1192a5814377412b858a0afc09580410abe159c0af41b7890644e20d5c3cd090e135c0ef81b7299d05d6236888e82b30c741909145082e16841d940a188460d2c4a7894d123a24dc1b98407274e0c1c0d580a102ea056213ecbaf000e2e52102d033059507a63ba8771286a16c4844407780ee4b3a0f0cb49009f2d2c027827d0b7e0812027cb4b04fa07845a281e9009e2c245778287000e2d04aa185bf167d0a1e14381e915de189c0278b09008a07845a28b4d0f5a4dd439987fb0c1a427474a8523167d0a1e0f48aef0c4e2d3413e81e1168a16fc59f85cf1b6509f659e8b4b03c200748718b45009e2c240f48aef1d3a0b32102c04f03d2216c1ca41e18652078459e804f040a07a42df839483c308145a18b4b1676013c58481e915de078442a8b4c840b2d2c59d81e9009e2c24577873f096200fc1028b3d0c46438c4e642058e7e2cec0f48aef03ae013c58486270f7626e436285bf0b9d013e0f48aef040a2d2c42d8b3b03ae013c59f861d0b9e1b144db89bf131e21f41438b3d0c62455442a957f04fa30ea143c2050e8630cc027c205050e2d340278107168e16fc81a8b3d1d2e2d0a143cb4b050e0b3642d8b3a850f20e4102828716420a6e1f48604850f07a457781d7095216fc59e90351686188c064850319d6438c0978b391f6a229213ec12f21c5081619481e915de081459f861d0b9e2cec0eb823b168908162df8b4b10aa0a1a0f4c205164207a41948b3a840b0814537820500af037c02b41e983d22064102862d04fa1d148588b43168a2d2c42a85bf169a2f9459f427d895207a440c82050c5a09f463f8b45169621545a687ad16b627bc62595530b82052213ec27d169507a6102862d03d2207a13ecb09168609f41ad82cd229a12a419c885504220a6c39c8b4d040a17042df8b41167e1adc3d185c301020b1c1288eb484fb2d1c083908a840b2cf45a58855169a0814310827d21c64c3c35f8ce905b109f65a5885b167621541028b43025e2ce42e38b4d104a2cf43108a3d0b9e2cfc7138f091b6225f450f8a210cca199c6e28da104b33bf454f420584fa2cf45a58855169a0a1c39f8391167e08143108b4121c609648744287969a2cf45a2801d26ea2d04871930f0f7d09f65a58855167a09f41f78b4b07e20fac1da8b4d261e) (ReplayFast.packedGroup 6 0x185462a8bfb09ea38547f08b6883e7208c1a483b719ee1a8c4c68d65143a286c00081f3123a2574321863f014a069c272886b118a0cbc2d08156856709440c5812f10b6022c010804f164e2ca430a885500f219447758d3e853b062c097885b004221541134251831604bc42a8eb6844f1c0c11341e990b621545f6802103d21dac9f341e980121ad442d88550f16062c097802103d2022412841e98f1600240c581e9058a216c42a812f00421ad4128c07902923adc113804f01621464a38838f05de3434237899d16c6271c6a74227829201e4411804f101e137a0f4c18b025e4b9427987768163446c38f4009831604bc010801b058e00245f68bd71c8a3df40ad885b10aa02c41284009831604bc0a4885500f21a240c5812f02920b1c42a807910460084027880f22ba153c99c91df1b5a022c3248a1b12ba191c0a3948126be1f6400487c70215062e01081e9044e1e8c2df85c10292020472294810316051c006885b10aa2f5c03c8e2711f6457441185430a9e3fec50d428f9be60e7ca0d8b64844f089c0f4c081046a07a420a85c10b862584033887f037e008405892e506a60a7442a82b283d31184010804f0b8205241128081058e3df42df828f05c217dc8ae91df26be4ce42c287a3036e4da420980791c4e208c75b87d91096385450e8a1f1252371418b81e9046e0d0c1a491e708960e6a1a1cdeb16490c5e2df801b23d10b860408f7d17da0032159d34f092a10142d5428f858e3eec2a4423590b60032112c08b001902c67ed913c804302c42e08020837b00fc00640218042059642a800c804302c4010808082231a247758c2681cb26b45884021801a216c0a48079104602c4010811111f616fc09181bd02ca0b1c67880e50f3505960838164837b0f74a4f814282cb01e49288a1d13aa4eac50f8dc5219618ca091c73f0405044601080b1001a216c0458149024613f408385bf205a57e403c8823040620641d7861b0221048e01080b1001a052403c882302ca16fc1ee93171d6e0eac0a1828f26d6394450e8a1b0e5227544ae81bd058e048c6be82e0837b003403c80b1020e173c314933482cb0084058800d0462216c045807902920fec0f48689037a2dac5cf8165162d07a6a958e8f29ee08d20b2c10702ca2ea20dec021001a216c045814900f2208c405828f143607a46528e8f2a5606f45b48b0d164a33d45b641bd8042003404580790292208c405828f03d23a3ca9581bd0686089458a87ad16321dec22041e9943e371450d89df016208c4045883703d21e4c26641bd888e10440de83b2851f192467642258042003404582251efa3a3ca954225801a216c045814900f2208c0838ced1436287c51189df1b8a21f40f48421088e089420f84611e1a0aca112c0b10b7e103a0f4d31b016208c441b84a1051d0086006885b0116052403c8823016208dc13081fd04a623ec2df9317062e0d0c1ef864903d2286c50f877917da25746e28e451efa0ea41d281470c86191c2a787770f460084112944480432dac5978021162d0f7e1a180791046041c928908520c2375450f8c4f1b8a40221a1ca67173e1ccc58a4317816200342df86ad03fa07e4130801b0686491433e853910621e5418b85bd0ae216e21a1c0b10b8a020416381e8834b014c31f41598c36189c57b4133887e2f8a072c0e50fb102c6006860f0162041c306885b011604cc0ac94af10aa2dd40978ec900f217ac98b88410b362dea0acc60f0162183442d808b025e052432d815910aa01e475b93171e4e179a0acc0b1025e21543038078816304bc30781a5016236b41a1885b011604cc097814928e21064230849302b201e475b838f1c9a03a41ef91288833216c045812f10aa01e475b93170832134c1d583df87be123a269c13304ce0b145f5448f8f5a408220cc149071e208ca388015108203a450e83ad076622741ef82372a9a313c8104343825e183c6d680b1034a04cc3d180e504ce05641d983ab07be215405a943523a90566a38813318ce04bc42d814900be118424980791d6e1fd41c78a1d143e22746e2954d289207c41aa40e5891e0562058c0e5034a183c058885500f251c40978dad10b6022c099814910723adc356838f08321afc883834307be196c5b1914f161d0d0e1a183ac8833203441189b7136622746258d0d1ca621021c7cb8716ea125c52d40b1825e183c6d680e5034a216c099814908c212442498d3900f23adc3e294d718ce51c438f876f0eee1464278877917ae2fb441784150162066c0e582ef16ca125c588833914110bbe2698ae881cb069430780e505dd078e278871d016a0eca072c133009604bc6d6885b0116052442a8819102e01e475b86ad10460d0c1d783ad0e361c7423084911562353436d8d9d01ca078c5748a1b12ba0e3c5eb8e7d00d50e3e03384470b7a16e42a784f30c7e02dc32c819a868751c405a84f109e60d0c0848361254e0ea43b788ff0f224f221a1c0e91046367451691d5002a070c3d1841917da1dba177c1a502661d22170d33917da10720d2c60f011604cc0978dad034a1e2c40c873f21ae0ebc05a84f309da0c42099c12f07ba520c006808b10b60e3c81688550c0a185c40b8133206a469c02482ef00ea20dc03282e122e90bbe22282ef22e904ce006838f205a21540978eb70c0a185c40b860900f2)) (q (ReplayFast.packedGroup 6 0x89c5b54195821601440138009001a216c5b286ab16da2dac0ca83f1044f3f0457941958012042c013885b00a22dac5b686ab0042013c045834906b63a7c42a836d1b7a01e2045c10b1cb60024013805110b20034045934a801f07ec007410b8216089c12c812f0292065436e802700a215642f1410b844e003412c81950dba042a113c259004e2dd412c812f0292065436e8a37044d096613281950012041c12c872b0fc227bc0108027001a002412f83ff020e014425492ff0c1a312c2a18c1484cb065436e800926ce022cafb88050042013c1a4810704b201446a980270c1a1dec3958fdf1715097e004810704b201440ca8d530dba008401392ff0c1a013c533825f26ce022cafb8349100a31dc14e425f8012041c0048051032a354c12c80270042013c2ab8bd9162109660f98051004e15640ca800917521dec0838b8900424bfc306804f08de494472591b7143e2bf458b8dc509c21ca43f04195832a07ce0b285b0832b12a40288021004e4bfc004860d009e20e4006803f09be009c02880090c1a0084027846f001a4c7c511887d143a2754494803f10723adc0a4810725fe07cc8728d0f00020edc0ca8b89170e2e2c16782470da22afca4f8af71d32075c0758421085a16a476a929724f90656010804f095200340f983b7004e0144004860d08de4c7c50f8dc5143a24a469881950012041c0288b9f15fa527c8658354832b008402780090c1a003401f814900a2009c97f846f263e286c0f98349143e371408381950c02144c33441f38116002441c802700a24d2a0cac08b001220e4013805126961de4004803f0292009c028860d0042013c237931f144621f450d895d143a24a441c8eb725fe0fec1a490e51a1e07cc12380010cb21d1c41b84210d7a12fa013c5bf032a009c113c2df0042013c1a48b7900a22dec39688130012017c98d860d020e25240584195825e052402f80510012009c98d860d0042013c006808b032a2ea45d08b3110260d2432d890f18d631d20cac009020e009c02881951d2e2e7a0cac00d004e042e42a8021009e204c006885b0012041c04580510c1a01e402f931b1dd211bc0ca9463271d009e11a9035021616fc097814900a200243068021009e041c006808b2042204c4b883492196017c1128df904da196c62f80270da22c62085c62b26c60034045810a804f1ccc112865b135a0904399881306720ef402f89f313e2263c479891d13aa009c1428d6b23b61c5c3ff8b310a8235fc277422596f64c0c587848d16c50146139822504b21de411380510e7e008470a850d0b7e06449e2827b04c9089e11382590ef2089413980090c1a008402783fb001a00fc42d8837020e57dc0a4865910aa01e4344880f1082287450d89c912ba07cc147422780a216fc13982c70096002412c825f001a206440b87290042013c42a8079101e1834083803f0292089442d86891082287c6e28a1d123a2724afb8349088e108411390c3051e02e43f48f8124ba4dca163c00904b2097c00680510042013c42a8079101e1834083803f029209cc112885b0d122104511887d143a2724afb84210b7e089c740828f076a11bc25e937306720a763bd8b1884bf09643bc822504e6014439f8e150df61434179822d0b7e064212cc29d0e7e01441128273004202042df89af04be219428785e5103e096492384c922ed096614e873f00a2089413985bf135e21942878021012a170c0408191058e002417088551aea514c12c42e18ab6490442e42c78b8201420f9c63f00a607ca14ec29d0dbe052214ec1650042013c03c880f0012041c139860d18ce19e2147cb0d2a922db2128c89d04a109ce02887430949089e010804f0cae215403c8009020e00fc713860d0a862874494843506920a3c511887d1436277c44e891d0292206c1f6822704a348b448686cb15fd089e1a48f3317162d9457b8c211aaa11bc8a48abf222a0c1455141e997162e1c2ec877b0e6e1e7a0c5c1070c1a2bec57f86cb0ef61cdc058d04b121501460068855001a216c010804f00f2203c058812f02920024306805105661a2461a949480a302c400680510042013c03c880f0012041c045812f0292017c30683fb08de210c50f8dc50cb61a240f9834280a300840278079101e0024058800d020e022c09781490c1a216c0c5903500a23adc32d829c831702c4006885b0012041c77480b1001a216c097800d0116002430681070042013c407846f1086052432d8689053902c6097814900be0024010804f16fa38f45b1800d0116041c5938349076e059403c880f24d2289461e8a1f046e3714058818b16f21b2c4c6418b901e40d49598b750a3251c44cd40b1820e29245b14009801a002435a81e910b6022c0c5812f0292008402782510162196441b842110aa01e441182b308de33dc511887d03da3e0425e83390cb62c3a0f6c26f0292125c027881500f2208c1598cf7143a2274494827301f203ec0008a2310fa247402f865b164e01741db898d23ce089c0f68cf928e21492159c65b16c50a76097814900be008402783fb1442368414e81f31ad22c9a14ecd6916c502c642a82b304a2062c097814900be008402783fb00f2389c0f9818b025e052403c88230042389c14e81e910b6002402f8b6316ca2dac30a802d058e266450d8d0d00a214643d180b0858f) (ReplayFast.packedGroup 6 0x42640d0c0db08a90656004807d009e0d4415091e3080e10841bf4183801a215400680d901ca05bc3d181071d2a16fc3a188171032171c0a4921100be002403e8079104a1a249cd865b0d7e26dc4da898f12ba177c31f80b90a9e0e0c63d877682df1e8c08380091a26212439085330b8e0a6418440e581b20034072873f1cca4ec2094c1490d124844004807d224628846d08ec702d5039606c800d001201f407281290f8e224442a804f00f2203c5e98a211b42171c0a4813902d72d8c4d58b0e82cf00fc4a481490273196cac1412981b20a6c06c800d01ca4844004807d0b8e052442a80790d124e6c32d86bf1366312c4bb8af314022da2072c5bf01b3003406c8c1481ab1d7c06a875c81b303640948b1116ca002403e883908d2059c1e980e515ee13040b7926302923adc4a98da101022dd424b8d7081cb059c41c812901b200345b2800900fa065407289ef189604e439f8d15007e041c75b8976827303640068b650252059c07289f312de27c4004819528e22dd402f8b110e7a0f4c03e8b8702d6140c877851902723b8469587f70f4626aa072cb110e7a00240ca833901ca1fac3d181070ef2325c3b891e3027234846d681b52071059e004807d01b22d942348839001a04a458883391fca29340278f131c4e0ef426181b302ce2bdc0ca805f16ea51c44d581070f66325c4478b870306253c4f98a9a8307140c4e4898f1ce2237c2ed416796ca002403e8fe5009e0ef42348f1303660ce426188391c4e498c43c894f129a252c4798929126e312c785912f193a223c46188fd007207ac8cc414d877e075c4c18427120105060eb8e8919ed04a606c8141001a45543a18631025205341c78182829b1d0c42a807918b63ae20a0c00d10aa01e48aa861301b206540a083ff1d7105065b2800900fa17644d98c4b15ba25dc02787a3169d036600685f5029a050406c873f0c62207c42a816681b317d40a68141260203640a4805f015e18c48aa939b0cb61afc4db89bf131e227443e85df0bb602e428182b90d664fea0a0c141101a30520a0c14d0bea51c41f580d90292017c057800900fa215403c8141009e3ed475d825d05de393450e8a1b1442138c28c80e9000203e407d8929126e368436281cb03921c8c689823701320684a4485971b5a0a9ca8994f3096a07d432e859e83eb0d444158ad9080e07d44358a57054622320d0c3eb01b2052442a8079029a17d4a38800902823ed472680e9015e01f475d8a211b421b140e581c91436257449b8a1d12520bbc28c804f093e1ab40d041c98e864a0a0d0c1cb001201f441589af0e3e08dc3e29089013207240a3864315b212d4159414190aa01e40a685f528e20fac004807d01b205244158dad205a012c09c8107184e005450e80e9113a30dc6458d0d04c6302c25185192ad6205ca444139a05a0fac00488bd145e036c0698bd709e64504b0d84531a4103660a685f50012001c0b3825101b2003401f902d18f20c6c02588172ad60fd206cc00d015e001c03c880d001201f475d8a1f1b8a287444e814d0bea0944a388167007e325c89080d90b9a17e42fe85150a3203a460f804b18ce04e440b86db0282021c06d809b0e4904e68908c1f007e036440f89af1936344c38f8e870fc21f1409c8779034109460a6800702ce01e440680af001201f40b78ebb1442368450d8937143a2274494898f0bea0534980800700f2203431a805f015e002403e804f2bba27dc2e585fd18a642dc85a800d04ba03e4166803f15f61cfc25d416780f2203402f80af0bea002403e83b507d20fac1e99301009e3ed475d8351019a28745108a230002393c07980fb131e24a444e8da110fa17e45798aeb21e2097485b9237219a138c2128166829b17040a682510bde1cfc258800c84a3094402781490012065405785f500fa003442a807910ea287450d8a1f144222744ae8dc51b420fb4916817315e628c430d8f411b3e1d8c54f4251832a17d4790414d832a17d40a688151e42013a0cacd8917a1053630d814c83171464a44414d8bea3c8412c8149015e17d4004804f01e62bcc57f800d1cca0a4c0a68aeb001201f41a8882b0ef6041c71789f313e20654128414d95fe002403e804f06a205248aa81070e6e062c3bd8d8f029a0a0460a4259829241c444e8a1d020e309c0f9422787b20f1c1d3885280ff28bc03f9128832b014ca99418398b60522097c079101e3ec2085c80b001201f468e8b63003a0524344865b1e4d022e40587ad1355009e025800900fa2dac58b8339004e042c0978b2f2486022c57e89b713e60f2493181d70c4e267c508832d05a2119c23491cd238e358c0c1827d0d0e3ca2097cb1716d6002403e842307863cdca2a8d8515f9042e01390cb0012253c4a8891d1b8a0d54083808b23ca0bc474a800c811723cc45c8027162e2dac025924307a62bf424d83c903ae189c02294a0804f07cc58b8b6b009e002403e94730672009c6ac8f77165e2bf407780518e9229b2013c94b0b7e312c00e8a2502910086004807d009e0d4483f8f0b1f063bc2004c00d10b6022c010810b004e01440048b6516da2dac0068ea313ae287c42a8d4500f1022e010804f01160d240858051004e4bfc004819500be04bc0a4823516da2dac33489d32755065600681950c5a042c01380510012216c5b286ab16da))) (q (q (ReplayFast.packedGroup 6 0x17c04e80d782ca0286010804f00220024097807c813b16fc02f801100120084027807d0e86059403c8fb5206a1f1c90886572bde028404e8b2515e6140c06480d71316178206bc021009e01e4407800900fa312c5ed8e2b18e2352204ec00900fa0044010804f0b7e059403c8fb50f8e195c05090352bde4844412809d14722bb41f281410cce19943498695153e375c0a6409d801201f40088021009e16fc0b280791f6a1f1c32b80a1206a57bc908805f114a02746ad83ff02910286908880f104a017c5938b63112a2bd4211895303ae05043ab8c2b1b4246e403dc0a11b6d01260a480070b6100860108011068d00860108049003a01ec5ba8ec916f6002403e801d029220ac1ae861b21fe36cc60a407b8092003403d8855262d01ee0108049003a052432d800900fa01ec5b58559171249ec30a897d00f101ee0068021009200740a4865b001201f4415885500f23adc79340498042017c0068165205a01e4008800900fa3ec4591880d08362c4402489510e7e12c414a402180220084816807b01ae2c947ca8b291552186c398816500f23f5c21d8fa481cb148c6fb40d9904a11a478b40d7801201f403d8021205a035c270949f0e52059403c93170b82052475c9469143a287c4e4889d13aa371423890bf0f5a2d9455c8b871ed6063c7b88153029e2a7a06bc16500f6008481680d6814717040a4407b804240b40088b2f0042015c81681f3001201f44128b6b17122bf4a2f961680af002403e82ed293e2dac52c855917122e7c30d816500f24c5c234946912fa170450f8a21029237146d082ef0cba197c77e851f153d00860b2802100f60044004807d00f24c5c7d8882508d24c7c511887d27d6336458b8b110a3a015a045ca570c8d01ee008800900fa2dac5b283350d56003442a80791f62015e3d680aa8043048c004807d02ca01e441287030022319c0108e51009202bc4068fb1128e1aec03d84791fc60ce442287b30c3628e45968a1f144237146d087eb1d563bf43c28a9e80932ca45b28b11170e51dc6ac40218012004403c807d00422ca457b8b65162232c45c34021801201f403c8825002202bc4068fb1128e1aec1b68fe3108a499457640118022041c01080d9001201f4024801d0292015c32d90ff16f62df49818731011629b442a807913124d740b584410e8a2522045d47116ea3b24787405781b2012400e81490042002403e808b14da015ca38800d10aa01e475b931712fa1222045c00d01b2028c3a48729009200740a48011020e008430680e501de022c5528855009e4dd403c897b044903be01080d924f603bc03c408b8092036400e805701ca028c0a4800900fa30a4588808b1829039606c8b6b02163052051c7290e8a0084008804901b200740a4800d020e002403e94f310aa01e4072868912ee013c5108e1f1b42059a024c021108e23dc025402181b2008402481650b7e028a010c01101b2059498b80090c1a01e4010809728ca28846d08a1d13aa227408393ab07fe0524024815903d246bc6b1404980420fa402487452232095a04bc1bd1d7101fe00381488043003442a807f002200fc0a480d9020e183403c93750d1204a42df802080ff004401f80d90012215403c807f004e4c5c60c407f802200fc0a48855012e03648658e6500fd025e0088107007e036442a80790252202c0138a9c80ff004408383d301b24c6c306800900f21a24405811d143a27543888237186e41e40e185bf022a01fa008c0f10022012408b80d9003a025c006800900fa05244158e95233e215475b802081e3036408b801d0292065432d80112422025c004807d009e0d4441580f116d60a245b440f181b2004408b801d001201f40a4882b012e013c1a881b1032a003402f81b501e106c60a48afd102606c20dac04f001201f432d8351105609ac0138813036a26dc4cf41b59252243436491fe832b045c008921101b2007404b800d009e05245b18af503ae08cc60a411f8d1201e204bc0d9022e004404b8165014700740a4800900fa01e40ca811e812f0f4c06c81170022025c38480a321e6003474a91d50169065634492111056196c1598b7b15ea11a44059096830732ec422411f803a052403c86892422002403e882b023e3e2c4058eeb0239047e5bd8b63101625f208bc5bf001201f4006885500f2209400880d9262e23ec08e8a211b42045c5b58b890c36358a08bc0d9001a004442a80d7801201f403c8825262e23ec08e8a1d144210ec6d0892515ed008603c80091f6a035c0108d611d4901be5628fda80230594008405796f63b24940405183aa2e42008c05101b2004408f807900de0fcc004807d00ae2dec3d6816a80af002403e80d900f201441f9808f104a01bc0a486890bda0472028c00900fa01e441280d900a2324c0a4868901ca013c7528a211b42003408b805704ba05be7d08aba81cb0364649814913124004a38805f262e01e4344800900fa209408e838f143a2274a24954d0cb607c47c5405187d60364004805101ca324c0068691034236b45eb90d721e6570483c40e5801a00247da80d900a201f403c88250d224c7c00e8a2102923adc6d08fa101c9014606c805081cb48345bd40d98012003406c80e50f46041c0b7874303061cfc1f5889110aa171c0278fb500f205241a2880f0d123afc50d8937032a) (ReplayFast.packedGroup 6 0xec2145c80d0d350a1e044852e81c701a40714285804615ba049c485012503b65e480ec8503014ca0b427d87ce52ea00ac823002909ee2df8286830f061c02f4273900e3842138c5851e3509b641387b884d7196c63a42698e8238e2132c80504d106963f781a484bf29f40404259956a05320f7c70700f106e603c81170e6607ba000c0010371095e000943084a3000456b4235800250b2119c00115c50896000902683eb00041d0402b800200aa0f9c001064907c60008d5683df00045f341ed800242f20f5c0011bf907a60008c8c83a30004a8b41c98002502a0e1c0010d3d06f600094be836b0004a2841b180024f2a0cac00126dd063e00093ce82df00049c0416b80024dfa0b3c001276d05960008f46829b000497b414180024c2209fc001261504ee000924e825f000455e412b80023f12094c0011531048e000862e823f00041fb411d80020fe208bc001163504560008a60821700045b741078002217a078c001176103be000886081b300045c640d780022dfa057c001166502860008b00813b00043a5409980022e8a04bc0010e99023e0008bbe80fb00049a6407b8d52214472e407980022eaa02bc0011692194c5b7404f82124a12024c0010b21010e27686fe807f330cb02919a80770a2c1488d40804f1dc4095876e804b208c3234021800229845ae8bb102aa053c2d4401d80022e348338d4280231cb46ff400d84e22452004c4db0fc1000611a8001004e2d940068af30042013c07980110d562c94004807d15e207ca006c02700022d9401d816500f2186c0068b630b82015c0098148801b0084027802700022d94004807d02ca01e443a8a211b4200445928a1b0d56186c3628eab126e287444e8fb5023629147008049216e1d8c6d88aab114610a41518406800307cc010804f001a002403e842308c6009c0088e010092203c0008805003a24e450e8407263e36dc1508a530f46041c68984cb0eed00760068001100a0084027880f076e002403e842308c6009c024801d004a1a24349803f15ee3a64615807a807f009c01288391d6e1a543498689003a0084027800900fa118c494800d076e203c0088e010002108c48e925d013e3c2c08d85c1112e30fc5ba8f6b115a3dfca754025804e0074010804f001a0edc00880091c0224a46f9823700fa3c2c0748001100a108c48e8de90416084c1008463101e497404f80b9004a25bc01d804915ba36bc5118c2b07e221f47c28abf1a0212f461f81cb064e22b409f813b052e13ec30980431951007600680010042013c1db8805001201f4211891d1bd2082c2318929101e0044700925d013e37cc012803b04de009c05780d910ea286c511887d157e007404c85d314f21b34a9c401d8042013c00683b7001201f4231842310ea288c43e84bd064e34040e5891d000220146f48929002238046f980af046e3c2c074820124ba02e440788390076009c1f8813f052e184c316874312fa00740f6400180020084027880f001a0edc004807d0846118c01d826f004e00447008049170e4bf452a8875019a359450e8a1b144603ec07c889d126e21f42038cf903de186c21d852480030084027800900fa00fc56e8001143900fe01388391d6e025c2e0808e80030084027800d076e00440048e01125237cc11b891d000201f421184630076009c0248add1b5e288c01f887d1fdd0006010804f101e00341db800900fa108c231803b04de00447008049015e21d40668a1d1436288c00080fb01f2359449b887d19f2101c0f7861b113a035a04cc875144621f41db842319f2287444e80cd01f203ec40784632602035a01fc745001201f41f8949f052e017c1008de8801b00ec0138021009e0044004807d16522aa440a80991dae02745968745293e186c593800d10aa345403c803f12fa196c0a440998042013c0088027165220545548009007638040248099165a059403c8b37086a359450e949f046e2274593861b243a17e4a138b2e8093002403e882b104a012204ec021009e00440138b29102a2aa401d826f00123b5c39b861b02ca01e459b8be5143a287c5108b2f12de37146d082ed0d8a2c9c8c4850319f61e1c67f409983e600840278011004e2ca440a8aa91472002403e84630076380421a951b1aca033450e8a1b143e288407c889d126e37146d08be51ae61cdc30d8ce51d561b1459782ed164e196c6778cfb07de1a8201dc027002200240108e01009e01f40b280791f6a389c0508825007626944a3836d015e21d41de833903663f8c50f8a2314722cb46e2887d0e7246b454d403b801201f40b28079104a00840138e271f6a013c008803b164a2d945868875077228740e889290e7e4f6c04c403b801201f40b28079104a009c00880211c02013c7c0809d155200ec6b2873f27b5027604e85c10292002403e8423002200840278f8102ca02840298079104a009c7138fb51c021a244c38c3d0d463f8ca0b8a1d1436288c00080a51622054c44e893712ba21f4203863f1a0233e40f786bd01af1d1c292409d80be035a013c021009e0044004807d0b7e017c0138813013a05947d8409da06a0594004807d0b7e009c381801d029220ac010804f1026017c0088e0100f21a247528a1d144236840b7890c804f16fc008809d003a2dec01390210292196c315936324f6047c7c5409d8b7e)) (q (ReplayFast.packedGroup 6 0x7841a480af1cca05f2019c621006503f632d82b2806700cc07ac00b020d02a61509241082d00ce03f865b0066174c3fc87f30ffa041404c80f10ef205f405480af06960d241a6834f062a0784249810d2446070c1d9811700f208dc3bf877d0e6606e402489d3134e31547b485df0046176a054c0a903ea0f4407340a980fe250c2e480a901b6034c19a858f24ad02a622189ea8067002c08587f90fe6041404c877901b208cc0be80fd015e05242d8807f0cb600cc4c788f3113a177c2ed85f90bfa02e427a80e924ae02a40f081f507160e4c22185b50a7a14fc6a5811681530f4402280f4806701fc32d80af02361ff40788115129e269c4db86430c7e42d447480a90ea61d642aa855300660c540fa802106a20d5c200804505ba460c015886700f2233c499823f079500ce054811507f6110c0ab8007118a00cc0f041498016049e41c810681fb08cc06c800b021603c408a910901fa04463bf877d0e3103f6119800b02160364884834f069a03c408a88630efe0d2c18a834f069a05f411980d90ff204543bc80fd00fe006207ec7f90fe61ff432d85a90c7e269c4c7889d185a176a00cc2330b620a9c09f400b820a0264088800b003205f4049c1f5062a0d2c05783d706ae0d441ac80d7023604542268c630a2e02e4111812709b2219c1a988ad01b208cca3882b90ff21fcc3fe865b0bbe262c67e89570bfa190c0d380fc8033044408280990ef205240f08349015e41dc21b83e315a61f4c093806702fa215c41b809300320eaa0a4c00b01ae044407887790e0208cc0a4817d00fe16c43fc843d106e0a9e32c8c351a6d052600580d70cb605f44c28857028e16c458283b880171de40058149039b20dc0be4149820a02640888149087a05f20a4c31503ea0d2c1eb81cd015d002e088810501321de415382e1062e002ca3f80af02920d240f0400b862a07d4005834b015d0a9e0828099054e0c541a58309015d0a9e088947f015e0d240f082a7022251fc057834903c21c0411980d90cb21ff407881470c86257450d817d10ae291c2d84111820a026415d81e1069202bc08882e7061317c40be42e7857607d40f08349015e1de41734111857607841a480af03ea1de408882e7928605f2088d21105760784082809903ea0d2405784370cb205f442b85b1160a0b9c08880d92c0627aa176c1972a390b9e18282b92a3a466a15dc2ed02f9052624083170612491c956806b082e0b9c15d8bc702910bb608280990ef20bb418a834b015e215c2d883cd089a1fe43fe8837160a19642f881d301ae48445f08c0705be1f944c542ed887a261441b81470cb2215c2d88b05077210f441b82ed13090ee63fc87fd0d12450c42041058dba04121dbc2b301b10ec616f806a8757107493a800e8127021400780928033006416f43a984661a2415943a78cb643e46b843a588c211a494e8eaf02160f346398a29060d0e86284811686f70acc119431b92ba24dc20587590c8d0b0e4ae81a4857b07540e78ab684cf110c8ee41fd8b7e03620f2c5bf02d505160a9888e824725740b94021862a0d5c01040ef81de0414089c08501121f2c80940ef808a02bc0be8779020a005e2df885700fe03bc3e48fdb109e436c1fa8113075a0f3c048826702be006c0fe87750636019c0f2801700dd03be354885324fe1db499c86b50ede29ac15e855f00d60664a84404581de02bc0be804509262ef4078848b02161db43e6877900fe1dec04c847f1cca045c1d380d701b208cc32d8d69127624f44da404581de0114082c0f10ef60262022c0af03864a740be877900fe39941928857008a120c1e883f5075a4f1c94294f1020a214c27980431d4e012c091906d028a19640f1c0b928e2017c06c80d721f243a2022c17d015e1de442b81c31cca01fc192929d05861ca41bd81e310a61c9c341860b046e0eb41da810b022e028406b80450cb63d546bd8d4a86f702bc3bc817d038601fc73283250586215c94e87a30f9e1f34020871b07560ecc01e804306f620dc32c810b022e24ec06c42c39cca1be42768c7d016a20dc8c783ac84c7050c05a83ae83870f6483a91cf25460102077c779015e1f0c3b880ef04c6139c24c82c325620882077c77902da1f0c0268493004e3254077404d8f861dc40b6807f01de0a3c27981c30eda127418d804d283d070e3e1877102da16bc949855f1f8e480ca84808100ca515a077c0ef03863324354942a873f19741cf42eb8d6a0bac94d8e44873f197c534438f8d8a3d04028438383c20ef408b436d829a078418a81f121290d761308448863f20d418f8eae86ab280c6af8a9486a7006c35a4071904a01c21a3c069243d009e8ef8026868b209c29842878f9a0a1a1a1c06527ed0cd631a867a802f18d400b432d8c6a1c2a00cc63500310c9631a8dac863718d42b641698c6a15ca0a4c16902910c5e3358148861319bc0a443058ce60522178c64f029105860b0814885db19340a442e18cda052216fc67102910b3e2b48148859b15ac0a442c78aca052215cd12102910ace2e38148854f26140be402380461372036c80700d905761a5815c81ab209c06a429d8f4a11020d9c47b03650a6e31390688323006c0c8423b8c3608ea038c14d00e10a6639d90b8852f443c3ee42958e6a1232149c8110b75001e003845882c71df40b1428f87b2) (q (ReplayFast.packedGroup 6 0x1be4102885704ae022c27687790e821be442b84a50a2231f4a9b408b8e821be437d820101ea381403f808b106e385c63e858f050e01ac94d8f1081171084920850f00be035c1b8865b00662424490408580b6094408b81e1002a16c40be80af020a0264078807f104e002c3bc808b10ae042c0428315049620dc92084450a1e1bfc40e8e3b003603143e687270b5a169c2ca40c5813605a4556408b822e02bc03f805f01ae04f442b865b0efa1dfc413811502160ce4042808b08da11ac06287a9070e281a062c77d0efe0af4445845f085e0442045c3390cb61cf404589ad13861ea415e940f0d8d022e19c865b104e27cc4f889f913f6263c4ae8da110fa3da457285db0bbe23a450384bd0e32008c1b5888b0db208e415688a0810b0ce4231842319b2457c4a887550b15016e00a85b106b601140f08105013201fc005877902fa215c0858e6500b611842318315128632548b4818d066a01a42c79257072a0b2a02dce6501ae196c3bc813d08fe0e0c0f0811700b600cc35a80d912761e8c81d89b70d7d016e06b805f0ef211fc08b801b24ae13d42ed8991132a31f46e2887d18c90056082809901e21de441c801501ae021408b808b015e04f406383150316031492b822309ea2c140be805b0a2e041a02dc839031e07844d58f6d0216287487d898f00b5031600580f1002a035c04580af0316017c01986b50189062e41c87790cb205f441b844d020d05fe11182b8827b188406b40c7811602bc3bc8105013220e400a800b01e205f42218943020e1964063813d0d6a27ac56982ec827b1a2406b805f018b20e40b580c51eb9031e4a180d705660b7c18280d917c201ac3ea81e1045603cc83b80a08117021400a80d701e220e408280990ef2022c18a8b0502fa1dfc09f80c7056605ac00c40c78cb20d6c08b80d71042045434480c70e5218846b489b7136a26e44d9898f12ba37146258f690c8618fc4e187f503522a8a063c6fb0df2283c2c78833066a063420e40c59042312c4fe87511081022e042801501ae017c41c80c502d603f400a805f010a20e4062816b056603c400a877f01ae1a24045834512ba26d467d408b8d12005406b80f11042045458286211ad226dc4da89b3131e25746258f690c7e1fd42a988b4810b20e4083808b1072041404c808502d600d601a818e810b041404c808b0e821de4702817d1072005406b80f1010a0c5435a8018810b03c43bc8105002a022c0be80c7225e287448e898f01321d0437d82010df213d4702877d0efe11fc05780d7001604542158111107a2594442813d011202140bf9093232603640f08d390d0105fe0448115107a221450e896f10721d0413780470c42062c2a3413d81e220e48978a1d123a080406b80990e8209bc09381e12326011c06b80f1225e287441c80990e82017c4108f8912de13d438186210a8e1464a4485971442368450e896f0c42151c29691630571049e12d8a42818f026407a87410df61be441c8461018e02240078127062a11d40f0825b2979049e09f8f11266d031e23080990e821be441c80c709d24e5463e8681027e0784081c4750629031e41c80990e825222045c0f10016005402f80790da220e40b78821121a2874821837b1c8d005600a817c80e30a8487b4015824e1de400a843d049620da00ac12701e2208400581050ef20c54063808b00f22c143be80a3013220e42e98115106e11342278c6f0a1e1be437f87290e82045c71d85bf1c2603640b5807d00e2078412880151b621adc07d8477143a11d4699887304ea25bc4b185068117028c344808b01e2002c6de408b81e20c5408a80a30116286c821408b8d12014c3db86d1101620844ae89df034a00940b987670b02054c15782d70562100c3cb808b1096223c51085270b49031e18a8105013203c400582e10d12385c2f880af0cb220e43bc80c700f203d408b81e51a6e40dc1618a1a81eb1d04ac740c785c21a2432c882110161b4469b8a1b12ba06944c040a98aea02a47bd40a788420732019c6b50465008618283b0801703d4019810501321de401081e103ea0d24057800b045205f4732894308861bbc0cc94572c0a547403494d28017041401081e1069202bc0fa800b0066026408f817d00933994221838106fe58141d54021827a16fc0fd807f00421a1c345813d00660284005810b020a035c908821d008a01e403f865b022e0f241c485f503ae1fcc07881150efe1df4024823f1116222408888b1018e177c4ca88bf024a029c081404980f2045c39987f90fe604540dc804913a6253c62a92631e6e177c1fe817f0865087604c835b023a039a0fdc13d00fe002c08580330142075c08285bf01ae484432d81c3196e4afa0e1c099015e069e1e780e6804304f42df807f0016042c01980a103ae1fcc3fe81050132035c90883a70cb635c405c80c9136a26fc057895d10fa5304321863f022e051c1e491cd004205f42498c94827b01fc01980a10016042c3fc87f3020a02643bc80d9046605640d380d7074e196c6b880c9027a26dc0f0889d008a17e42918078834f05f40d38e65015e0d240f081498102491400d81f9043a04741314033820a02643bc803301ae052407a817d034e042603f84930102491411881f903f620dc1d9841f088e042419641a7862a0d2c73280ae829300cc06b81050132) (ReplayFast.packedGroup 6 0x3c40c980f7136e28746b480ab0d12210c18282df0ff601ac15f806101c6026410090de81ef1eb4398819328b61c1c0cc8621131e25bc4ea818b15ca392406580f71e8a3e8c16c854c832718843d6873113e627e44c789d50316368457280cb1ad21b1c34a8192833318843d687310fc218ec4f989f90d2a263c4ea818b1b422b9406586c7032705a446a81d882931eb439881150e9e2084368800b1fba1f8434a89f313e2275451f8148831b01e4398800d04ae0da441b80f100160a74170418b931e18842ef417780f21eb439881e1015e0d2408a825104de095c2548475104a3d9470f8a1d1436287c005898f13aa24dc6e2874f06d23924383945b0316035c20684070c4205dc1b380f70cca3d142ee40f790d203dc3c4418b9c3e1fa4a2d800b05fa0cec3a78913056905ee16287cb0ee105a672481490da621aa0a4ce490e221c3c12487e280c30cfc21c82bf2b6500b601691df0ede0b3c16682c7036e01049238060818f1ed40c94039853e395c0c9884080531f14063400d801a00560f08015015d0036014800d0c4216fc06b402982fa095c12881e1007202142d8818f001a07a408d877904de00a40a4816912da27c450d87e11cae1ecc44585bf110207b4a8a4169801a00e40f480af013208d43bc85bf01ae07b46528c55207e3e5a09dc0fb01f200aa006c257010a16c4254825104de078401c8235013202bc0c780d902fa00a40f48349022a1de40a48169027611f434e8e2101f6287450f89c9123a24a444e8dc5074627b40bd87ad049a239c47289110fd60cec00682db0dd20ddc45d807d1ffd05ee01c81e924b105a63d98d8f0515052601487790f6a363c14f413b84ae02142d884a904a209bc0f08039046a0264057818f02fa00a40f483490ef2222c488812d121624346008dc5143a1ba43f5821302f504b608d888f01b2045425481f111762f5c07c81711146034606c823300fa38c436240bf822a222c01580bf0e31022636487ad1e0d00a64108825104603c418a8bd70052021e0b08f7d057100e60be878b010a021c04492f508c216c4078882104ae078405783bb014232240ee8b0508a2063c3bc82511086287450d8a1f1442227449b8dc51b421f843f387290e6201e44178039109234e496681bf04aa03440cd403984ae06dc18a81e1015e0eec0508349022a0364119807d0b3e1b1401c8ab1135d00e6230825703ba05c4254819d037e07645e688d111a6035c46088df1f96458c1698038811302142d8878b01e2095c0f080af0776028464481dd160a11440c783b509ae0c9c044410590423db442085b70629022641087790fce04147484085810a095a043c257010a021c3c5817c810f078405783bb0692063c2d8825104ae12a41da80f1160a04b40be8821014204540c785970112021c3bc84a919121e54228817103ba04ec0828843143a287c510889d1b8a36843f087e70e521cc4193807909ae129c2db81490db205a406c807d0202167c3b186c50bfa0cac55582fd01f215e43b041698a661baa080c0d900fa1d8c080414990422432082c7950ef212a423a8105062a0c9c3f385b71ea504ee4f189df143e27c489787e7064e0412096c8210ef21fc4029817d0a261d7423a89e3062a287c2db8d368213157415c410588c211d426b92470629031e167876e81571a54349883b107e1fa4a2d83010a8a05ea045cbc50e824e5437c403d8d6a036200fc25b003d00561dd80a08017022c01e80150b62002c03f80f1104e01e436887a5018e16fc06c82330156016a072c6c50c721022063c5bf0281022e078803d00f21e943be877f020a05f436880150b6201fc413800b0132045402f80d70cb6022c398862101ca215c0858109021a044408e8c550bb6177c27a80c7137237144d683a0818f1e9432d87310c4204744ef895d0efa1dfc36888270ef2281c4748d690d8e07542b082bd00a21c644f989fb118225bc4ea80c70c8a1d64096854b0e2608fc6f1412d8e1a0c3c37c8461051a027208ec9b513e2281c2b3411181ae1884398865b00be1e9441381150302360c4da89f10af9042606b862100f21cc432d805f104e04540f081bd0302360c4da89d30a421b1c0d782bc81cb01fc03c86d1104e215c050807f01ae196c02f80790216267c74e89b7022e263c48692bf038606f2063c8270c7a44ac197408b80be01e40a0805a810b215c0be405b8466036403e80e4807b016c0828099002a16c400580f10ef205f43bf877d010a022c3bc86ff007a01fc11380c7064a2074116806505e60cd441b40c7844e08cc3bc86f90e521bfc01e811707121c0c03f88570102079cac58e17106e031c0848148818f10840858339015e04ac2e982010efa1dfc4138115062a115c1be812d02e2089438c883d02362394453824f04fe23c4656831b20be0dba045c03d022e01fc078808b0e521bd40638111027607fc1138325038217a492282e9106d044627a807f0d6a020406c947100be035c32d925e818f13d403f8bc700be035c09e865b0bb6264462a8dc5136a01fc08a88571386281c36382bd0215022e01e86fb10ae01fc04581f91a520d743908c25023a213cab9408b845a02040348065066a548a01ec7411c0a1a9c12d8bc50df21f342748c250eda00f41d94085802a16c40be805b015e041404c800b0ef202143a08e0501ea))))) (q (q (q (ReplayFast.packedGroup 6 0x454085809901b208cc00580f103e2209c30c811704aa015c0508177033a26dc4f98f410d8a1fac3f087a900a1067603f889d121a41c42fc834901d2146462381e082ef053412c864a80af16fc06c807f03ae1a9402b81e10f46124c13d885282870af436386c50cbe1e5c0c14133815e0ed400683c3025e3502094d0bf0a461b249c3823b1332315c32e8ca50f621ebc13282bc824721142308390823315542a9802a817b004405e85b10b7e01f40b588fb0146208c08a810b015e036404c831508d2261c1778a1b143e288428f8937024637146d093a71e82054c54f40bd8b6216fc0b58011023202f400641198b7e036400880af0102079c03e816b11f6028c11a80bd0216045441181b103c2330472682ef069203e450e8a211446146c48e8da110fa21ac8a48f41157e20f2089c5630edd02f605180d9046a026405e811300f2148c1aa4113813207a405180810226287444e86970406098404b83db1c66320424880e90262180c28c853b06c226ec07841138d2e208c6138649160902f6040801b01b2028c34b882302b2004c03c820304c2025c1318291017a07fc00580f103e22c14150875f29f234da032c58524810136378853680973f1c141401d8ffa1912008c04b0216007403281190842110c732883101320454089807f03d204a406c8233195e01f402680790d924e1c29190bf002208ec32f8c57133a227418581d7039e1ebc6e289b709aa13aa094c28f002d044e18a85b108d220942df80d9046605ac03e8cc1143a288c44e887d1202028448d83d1010217f40fc94fa802f044c00b4119803a01945208e650b86097c41b80751aee03841124065801603c400e806507a239942df80d9011a01e40a180970405039636289f51bd90196050801d0216041c732809903d205dc11382331ba6045c1e78142803b0074732810b020e03940328659105e0bdc08b807f012e16fc06c9387127601e43d18dfb02d901960f085bf00ca10842218831062a23dc08b8097141a01e406fc16d0f8637ea032c83700ea01942df823303c207a403e80df062a1de42df80d918a247748518117012e37d416889f3125226bc0e840df8b7e036404c80df18a201e408b86c90231039600e825f003a041c732810b009604cc03f83151056078423181f50142075c094819d084212fc2e8894d12a624dc6d080e4833b01d441b80e1044a13b46bb41338886250c03a87910266038408f858927ad007600e85b11cca07c400580f10216012c0ce807f0b7e0364119814d104e02640f0811503d201f4046807903421eac3d481a50842110c81c81f5062a15d423181af050211ca0d7c153029e223c5348a4f151d06962df808111ee477400d81f9012e3c0a06fc5bf01be099c62883471bea025c9fc822e8343209c08a87e10c7627cc4f8865f139222744ef87631ce6035402983150dd20804133419d83c2042c05081d70b7e036411986a480af209c3f089f113f2277c6d0829b1ce500760788e6501320784085819508de44bc8db8a1d022e227447b81e1014216fc06c801d0d2e028a025c0571cca0ed402580e9033a246c52082f3034237d41d741a180ae0ed40a1419d876a015c08580a1079206720bbc0f102ee01fa025c057076a012c0cec143022d05de4138176828716fc04088f704a6050a025c1e90132042c02b83b504de0f2402580970142246c06f8a4103420bcc11785bf1c2e0d7406c814100f2148c364819d0be6184c85085ff04ee399c4ce419d8bca430a02bc05711ee06661c1810a8327094c64740f59b4e03d42878e17268d033e04f80ce83071a2c447417588d605d20bbc10b01e2002c03c80a10f4a1f844f889f913be368414d8e9a821f209c3a7800b022a1d74087875e8297078441c818f062a07d48bd409b8e620a72033c18d00ce215c0f28177030e060c0784067831a08d4051818d0cea019c0c180f100ea2f5c42b84c7099e10f42d881e502ca0c540a5809b03c1052e137870300d204bc8ec8e6f02950636226932e830716fc3a7800b01b208cc0848183046a215c3ca850f1b4e16c40c5d261022d060e0bb8085013105de33a88570f2a143c6d3813f02c9021639b80848213215c0f240859b9612ba030c65905c21a2441181831ea900de21b838507020f848f1841c805b1e8c58287ad005a01e200ad3390291003603080d7014602142d8817d001a018406b8037027e0c540f0801504ae026e3448add1442368450d8937143a22744128475015e0d2408a811b095216fc41b80d900fa108475587631b3e1b147a0840702020a8c555403782fa018406b80850b62078432c82e10b7e036403e859f136e26cc44e8c4b006d018604285b100c2063c0be80af001a078412888070156026c18282df00d604240788b051d2e03d404c4149857e50040db82f1296104260f080af100e02ac128825705be31bc182806b001a038e19f8219057102ae31088230d12196c6b489b7136a26cc4c7895d1896176c31f8d37108200e427f84f70b3a3b0204dc061010a05f4006825104ae026c2e980850b62018412880f1160a3a5c04c87410211026e2e9813f0052026c41b8c6f089e0b1c2ca920704e2469428a4061810a063c2d8817d001a095c03c8177062a10f40c6805f01ae04fc31087ad0e6202bc08a800d002a046c0f0825104de095c25486590292) (ReplayFast.packedGroup 6 0xf9c04c810700fe000406b865b00be110c9c8837f011e02e410085df18c230ba007c099020e01fc00080d7146e0362003c1070002110c24980072106330c01f804902be003c2558319044202cc1d940db879e1e82062c7c302da11fc3b8809515aa4efc5059050816f000402f85db0bbe13d405c86b523364bbc92b407b8886083c377919b0756003c05b807b22d1004608380010886004435a89eb105e065c92b858f28ad01ee143929a80230004221894300223222020c443035a01ec2558041018a2f5c17540c588863a4c35a81f903123df205fc54f23a101464ae88270c7e029c2aa80511189029e62a895d0bbe0cbc32140578f02015a046c78b0ee21dbc50793bf2045020685a8f590e31015e3c18718809f198c642404d8aaa00aa00dc7410d4e1a04191812680231ad48d2919b0446036c08f837e800316fc00081070022006c03c878b0099006e3c5801a809b03641198fb9133a271c6e184f50df21bfc22e809c803716fc06f4011820e01fc00880af0216002c078882700ae0c54211801b00f21cc436887a50fc227c449b89df025209b474d947d01aa15542a882af05560ac40ea865f029e02fc0c2401b8022042c02b81070016000402685bf015e0c54211823300fa020400d8191021e1ca408b8ded01ca27ec0eb887d01423364866846103c2098464f923b009e42ca026c0110216015c0058001020e16fc0578315084608cc03e8081021e045c39e82d101ca27ec0eb887d01423364866846103c2080c1308c9f009a48ec09a838c80af03c4005805700f202340fe40578002041c085801100ae092c00580dd022e0b444fd887d06721c0c099807f106e029c92084bd0a1e207423086ff003607e491d80c481bb1d0425240578002041c005810b0022322441788310b7e020406c823300fa043c08b873d05a203944f981cb03ae227405080dd179a056c1608057029a124c130923a80af01fc83885f901d2146402b81b481bf1f0c3b8816d01be41443a08ad51c060252092cda729bd043e3a08c16817b02ec075812480a30d3419440018132000403c86c9002202f4057810b00a20c54211834b00fe20ac08a8235011e16fc06c823302822604487890d1216274c4f8895b127230040b9812904ca043c23287150f62236c0b385291ee2295a087c6c91302274c08740d5822a002c07887a501a904a641581532899043e0878785152e1e5c44588d90a56332a087c6c9121e256c4c089f121024d543f5839f14d215dc31f4001802202f4057810b00a20c54211807f046a1c0c00083b5001a0f0c2df8117025e036411981e900fa027c0d08ad51272146444e90170bf5027e04c800b03e2027c4da89f123121b1204fc0f100160454652893712ba277c374878302e60514105810e800302f402883150132042c00880af025223c4493894d133200043fb81f10d9e1b3404f85bf195e05dc1088cd9244e118411b92dd15aa07141d9417784660364381812f15aa146403e85f8813f0c540578423019e1c0c08a81e1219a348c70484d101f207f2000c011017a02bc0858051062a04a44a68f8513e226d44788423013208d400085bf019e027c48f8919126a255c0bb81a50342045c66c922708c208dc96e845b1d860eca0d0c7c30b7e02bc1a5825b03422b5417290510eed06963818315069608041088117025e06820bbc9e31802042c2118099001603c40bb8213066e0aac466417781e2002c03f823302e620ac08a817715462ed204fc10b062a108c06785bf04663e14381834b0132045403f8a2706e2045c09782010426027c3e181a115aa331449c8729139213c403e85350b26165c44540cf88ca416a04fc10b08463e140f480f1001608cc0858115013e1fac3f084b30f520e7c361409f81e2002c119810b022a12f43f0807d0f520e3a000c011017a02bc0858051062a04a44a68f851332249c211834b00fe20ac11a81e108c643346808e99097a2afc0e580a1066200043e1809f123224d40b38407028e0a843b89099105e4b2204fc703069602642e9837306e2082c2df81e11056053484a80cf049a23ac454400186620cdc18a81e108c6108c4158099022a002c0788001123e246460089e3126a03540b387a90fbe055414b888e80031c0c18a84230696026411a837306e2082c2df80f1062a0784231882b022a08d406c8233029a0db4000809f0d7a1492094c703002202f4057810b00a20c54211834b013208d46528cad126e25744ef8a2706e2045c1008213041604a42df812f034207c40bb41a180fe20ac3e1808104f607fc96e819d854216620bbc07f046605cc04c810b022a002c078814503d2043a0a2c0730f560352087c0f102e620ac08a810f02aa4e9c2808646821f03c4005882b022a043c2d482970f5205143234129802202f40578099046a014418a834b0216108c65683710416084c49b807f105604540f0846302ce101c150812903e21b3437086e30f86295c3bb865d0a9e2412094c011017a02bc028831500fe20ac1a58235130216fc0a64057a89609846234051810216fc05e8011015e01fc0f4807d00a20454085809901b208cc09480790f86015c8288c2280af2b543e18255012e1c7a028c5bf00fa02f40f48011015e01fc02881150216026406c8233025201e2028c5bf00fa02f40f48081002202bc03f8235041e)) (q (ReplayFast.packedGroup 6 0x136000805f020e01fc00380af0022042c06b81e1001a0fec00b814d0cb610b403d89b513e223a4085807f0cb6281c21681e107f6005c0a687f7009a0252001c00306921e5c2d988ad02ea223c0eb80ff04860e6204ac0f100160d2432d8045022a0254052c5a9013e029427c8fa30167263c46e40a5904e1e5c438888f118e1eac0ab875d0de6191204ac0f100160d2432d8045022a2b944c880950aa213fc48340958f2e29a404a888e813f03c4005802b066202563d587e680f70fec0788107000e02bc03f800101ae07841a4810b001a011408a805f004601360f386b4804731542ef85db15ca2574413809f1f46008a00bc0f1104e0d2432d8045022a1b7400b89930192030c02686d10dae1b6403c886700f6249c4da88e9140e01642fa805a80f70d2408a8c55195a027c032c5db00ba35fc27a820118b2045a02dc65b022a0364119807a809b0d2432d80f1002e264c061882700160454485890d100201944f1894f136e248c4748a0700ba452416a820708d601343b04017904e0d2432d8045022a10b403286d70db202542fa809f116e249c4a689b511d2281c00b805b15ca262c4ca8957124609cc05985510d8e191425680a5073902ce3cb888702ea223c471839b047a085a04fc82718aa257457285df10d616a44629116812b045406c8233012a23a46cd8762812b196c03dc07b136a458a03dcc55014e2b944364065904e0d2432d8045022a2434487880118be269c4db8c6b125e23a45038ae50bbe015c2fa805911861e5c2a8911680b7219c02c40438022388c811878b020e124c021805b1c8a01948ae405b816a0ecc14690d680b322b444780ff0b0501260088007020e1e2c3e18125204500fe0088007020e00043c587c302da4efc6d3808c802f075c05e898310ce016c36240118002035c3108099002201e4364810700fe000406b865b0216001c057805f011e00fc00b896d136a01243634017820e000403f8099002e035a01fc7850a0a2fc402c4011820e01fc00080d70216001c057805f0e060044099800d02560c54113823303d202cc04f4011820e000400380af00fe035c01f8927129a25b44da89f10022089c02bc65b21d20362008c07f01ae196c08581e1069201140f48010808b032c21789928023078403f80d70cb6281c4748703013220e402f80110fee01143a780570f0a3dc43f583030f81015e08a85b30093140c14c81c719fd011602480f080230d243818099022a01fc41c80450e9e00447b88a7a808b0d2404c8115001603c40f890eb104e222c4fe89c500ad00fe03f8099002f315413540119cf21f02003c007001f000409e4007820e003c01f8011044e001c3c58016800f0004083800f007e00440d38117044e01e403f80d70cb6042c08a805f001603c400388270da21e94416831513e627c4022898f13be1a1c34585df0ebe1d7406a82b1055e1554060802a8023041c03f800101ae00fc32d810b00be0784008831503ea118c03d8079012a12ec39480b70332045c5fc82410672249c4958c5511ea176c13f80c589ea168a05bc107012a00fc008878b00f601e40f0810b062a118c03f882b03ea000406b865b00be08a481193bf09ea1dd43b785db05421e8c4c5899118aa24d46e289b5080e12dc383409580f601e40de810700fe00440fa800102160444078407b807e041c000807b0f16031203dc107007e01fc00080d70cb6003c08580b7132201ec6e2811700160b4203dc00101ae041c01f810b00fe31544da865b04fa02840eb86c68023078401f8107001e110c008807900f61e2c175407b8216002c07886d10f4a01ec560811680f7041c03f88270886000406b803f0cb6017c11485b50dde02e4b0285df083a46344c5403f801e041c00080d706b6026401f822701de01fc32d8a0500f101064c78898807f041c03f800101ae196c04c81e1008201e401f831503ea20ac144403f8082041c04c807903c201fc00080d70216045401f81170d92196c1358a05026e0a5201fc10700f6010404c807f0002035c085803f0412028203dc099008201e4083807f0002035c32d800b14090106083800101ae003c085807b00821f0c06d80970e3e1c8429980952641036e13780b380fe196c04c81eb03d209ac0e3899118aa263c4e389b521de153436385191bc61e643c2854f11b901ee078810700fe000406b80490131016e3438182809309ac6308cb8801f000406b810700fe0364007805a808b1b443d286fd1059003e083835b00920114000805f01ae0364119807f0cb6003c059811702160ce439e807a8167530406d80b9052601e2024c0d9020e01fc00080d7001e01243c580c500b730a403c4049820e01fc0a6800f00920c5441581f50002017c07880b300f21b4402d40b3820e01fc06c800f0002035c32d81e1021608cc0dd80a104fa045c19c873d0016196c03dc87b21d10126083807f0002035c32d81e101b2042c11981bb0142053422185b50332045c19c80490f1606b40cf80c51fb6080403c876f004e0904398854f192a09fc23088f111de25745ed8d990c7d0126083807f0002035c32d81e101b2042c11981bb0142110c2da8117001603c40248ac100f10126083807f0002035c32d81e300f500fe1f3810700fe0004221803f035a54bc9c8837f0ef23f6c0e983350436044c069403f80f2) (ReplayFast.packedGroup 6 0x488c1d981170e6208dc106827e803b017c03f80af0216035c18a803308460d2c415874f0cb6045400e87890afe15ec8e391630d7e176c0e581d701b21a0c4c580a1021a24d44ab8645028e01bc3b8819d10a5007608580d7062a01e432d801d0d8e12e43f587290391007632d8a0702160074211834b022a264c06780c91116050c60d8881008e13fc398854c8067108c32d81d5009e032c0a780408047041c00380af0216000c0028017062a108c03f882b00221e2c00080d70cb6017c62a8cad12ba176c27a8bcf2046153c100863f1bd208cc1da80e6802f00fc03c80110f16041c00080d700fe005c37c93bf22ba30a401e4017820e00fc021803b01390016083807f0002035c001865b021604540088007015e017c00580f1000a0c541a58423003a005c19b82ab006625344da89f1004613145038993019e12f40eb888f01861184050804510ce081c9608370808b01fc078882700161b5c2aa876513c224744868d7f009a1d6c08b403385560cdc211834b104e045462a893713be232c5728407040e119408c8760803b23a409489351365005e0838007015e042c0028315084603c4005807f0002035c001865b022a004402f8017129a26d450380510046033c00e86d90562050c02489dd02c5008e03f865b02160454057812b078a045c050875b00f21e94398811c803b196c5038423069604544c980cf01862a8c545802b008a050a00bc34b00fe209c32d811518aa25744ef804f15ca005c2328aa31d3618fc03c822704650016083807f01e2209c005800101ae000c32d83890216004400380af1072017c1fd8493003a008c4a68999136a27c44748a070066001419b84c5097a075c03b830d01420a9402d806500ba1b6402c406580fe03c4413800b0fee01343af875b13c2045c48e8d7e80b30fec03f80f1104e002c02e86d10dae016202ed44f0ebd016e3ff875f13c2279c4c7960f05c500ce249810b015e01fc1da813302560f1408b83ad0e06028491180e9009a41c406c4005800a079c0008107000e02bc08580030022008c4da8032809b03c40058079028220b491181168067041c03f800101ae196c0198d68800b000402f810700fe001c057810b01ae000c1fd8011004627c44da88e90cb6281c36e801d00a2016c24980f1104e0454026800501862b944c9898b132a04cc4ee89230da21e9405488e0809b03c404f86d70099016e3ff834f069a0132028c07f01e2209c005865b03aa013c06590b51316265411989dd1136089c31e8e9b00f10136078800b0cb60454052404589f202ca011c05f01ae0074078807f0cb6315495f85df0142008c19b804d06be01140bc8fc911d101161a683fb01e201fc32d811500a21a1c022404d995a124c03f805f1afe045c3ad922300f205040c0404580fe31542ef8ae513be0fec0788827001604543ff836500a2232c34182a524fe00ac3d185550eb9008e03f865b18aa013c4ef895d003a124c1fd80f1104e002c08a802303ce011434581cf11d2190c4dc89bf028e06a46e2887d05a2304425f8117076a4062022c6d900fe209c02482a1055a107c5518d1e803b01fc07888270016196c08a8421085e10b46619083028e0a8402289b511d2007402687f7009227844f289e7131e256c57285df00ae191402d836b044e2a8c44f824500f10126413804880b7209c2d486450de61d82026c3fb00fe03c4413800b022a013436886d70db2016603c822700b50136413890b13c601263af81db0ec900761a7834d06c616a42ef8ec5003901161fd807f104e25744ef80230c861b6434195510ebd000e083807f0002035c0858115000e02bc0f0800d0692196c0018073008a0c542118463132601747c38927129a26d46918f85019e12f4503888d11160cdc45780810d0a30fa022c00300e600443c58107000e02bc03f800101ae07841a4810b001a196c0bd804913260324061805d124e25344da89f1008a0cdc25e8461009a00fc35488530f4607ba026c05700fd0116085810700fe000406b865b140e23a400380af0692011408a80570bea01643cb85752482013202ec00101ae042c0088007015e017c62a8cad0bb6031402e4049800601244da806480e700fc0de406588420136083807f0002035c008878b05d6015a024c011020e001c057810b00061e2c21683fb0e9e01fc00080d703c20d24006865b008a045436e805f18aa2b942ed85df09ea0dac02481f300f206f427f84f70f2e221c3c4883d050a240c36a824703ee0adc03988d90fc227440b44003820e001c057807f0002035c0f083490216003432d8045022a004402f80f100060c54211846313263e1c0618017124e25344b689b51f0a433406784bd140e045c446888b066e29a444288af0102011c34280ff1a361c140de82372566146427f8546802f108c413865b18aa24dc4ae8129080e0aac15882af0dca1a1c545400381e2002c0838007015e01fc00080d703c20d24085800d0cb6011408a801100be0fec00b87f7037a053440a804d1326030c0328927129a26d44f888e9140e000c19b84bd08d60e5c0ba888d118601ec2aa886b040e0aa445088c880f7209c88b89a7135224744f1805d05aa1d92001c0f100160d2432d8045022a0254001855109fe02cc2ed4065800e02bc0f083490002035c085801100be3154656806500f5))) (q (q (ReplayFast.packedGroup 6 0x2603c80d900020da406b82332151000e004804d0b62000400380d900fa000c02280a308c24abc0748e4c8007001c004800100fa07a402685b1005e0c5441282330132045402f80d703da00d462a85e10172318c057834b000500d64b68a1b008d006e003947101ae017c11980d91332227450e8875062a00ec0074009800e08cc04c800100120214078400983c2000402685b10036046c0048067007e31bc00680a30236002401f80af069208d4003807d03d208cc06c80010952208c6d88039006a26044cc89b51d56040201ac00701b207a408d8009007e02bc1a4803900fa208c6d8800101321b3c3668035062a04ec72680d108c2068c09683908073208c23d87b50d6e0bfc699403590ea033450e8a1f027624a46e287b51cbd0026003807d03d208cc04c80d9022a09bc02f80d703da002405580f9001e0c5443a825d143a272c4b788812a29006e02685b103c2001c06c80a101e6002401a8235003500d600080ad0106040c030401b800207842d8800701b20284079800900fa07a41198099015e00340518af120e2393418a899908c210f41bc80388013001c06c805f01ae02ac7e5800f113a426c18a4007800e0024026816e80130024003800110ae00d2004c00701321fdc3f68001009a006c0b7818f0b62145c1908b050402002c0f48008800f018c00385bf00d101de04c81e91b9501a603481f10002215c2d88b050016026483e80d680d3018c045806301ae01a403b40898f5a208c34480890cb621045fa8c0680ef026403c86c90002113404783e10c42334a034c0010642078406b805f10ae01962d880ab0565018e0008857003701542d8806500c6065400d816e80c701942d88055160a03c400580af000201a400d807900ee017c031870101260232031c0f1003601e42d88b050016018c18a834b011b1b444108731016101de0328055003601e42d880f10016026c051406980ca16c402a81e10b7e506403c8b0501e2002c00084a90e621f844f78c4b020901962d88055160a03c404c85bf1d2e035a031c00107aa10f424089852032476487e8e412ad20b2a02ac00100aa018c36e806500e616fc02f816502de01a404681c90f8a1c6c24392bc80d316fc06b85b101420acc7f880ae80cb018c02a85b1031e07842df805f01ae0594055806a80c70154057823500c616fc06b80650fee035c08b809901fa0cca032c5b1015e00040b2843d0e02010c01980a113164afa031c0af00aa045c04c8211046a16c40c7800d03c23ec41a485bf01ae019403c82410d92018c71b89d313b2276c65693491b4224bc1ba8bf90baa175c41d86be80cb16c402a8235031e05942df80d703c202ac03240558b6200042df80d700aa0c8403c806900ee01cc32c8315104a3fa404040698b62000402a832100f205bc2df80d700be02bc04c82b30d921eb400086890cb6022478283b9062a051c4c240558b7e035c02f826f0e9e16c4057818f001a078402a807901221b74055806b062a3d9450e8a1f131e24746e28ae100d2046c39887ad022a000425480f70fc2516c332878880d3035c050921100d102462d88079069202643648089001e0c544128ed31ec9022641186890111015600685bf015e01543c587411c0a1ad203ac05f015501560f08349031e035c02f85b1022a02640f581e9015618840078315104a000c493896d14360852001cca518aa26047668f69000500e62d8868910460d2408a8cad12ba260402a831515e205cc07589cb11762a5c01c4055869216c408a800109520fec21e813f00ea1de40b88039128222ec048906f00aa10c201cc039143a287c4948dc5222a031c3f0409191761e5c05d821306e9013642b800080970f34025804c8117000422690ec810f000421e8c89105e07740b0819a810300043c58081004220cc071408180021e2c0358fe718de113c26382c70326481a035c78b0002004401082df00d501fe170800100ba3f9c637850f058e0c4203dc001089a1e2c7f3920703a6161c19a407780e600041ea878b1fce31bc22784c7150a47647374073800210f42408e450d6901c635383210f8a022a037c0012046143c637825f1fcd01a606491f123261084034406b82920b3c1a140699fce080432c8151204501960088305005101763c5800101ea0da202dc313068101668f180d3045e01a43ba83350599015e18f80911069012e025848711fd0146000844d01c20b8403a404f86d20002026c3cd0096121c0d590f50681012e8f1933900960bd2024c001090243f2023c25b104a21043d18d810e4d01168ce80008087000421e84811c8a0ae2020c18d000100fe000836905ee02b2014cbd7000204fc01482df029201aa01ec001087a021a01dc8230cb6395c01c88c3014d00ce32d82c88047208489787a708c201c46104017800210f47228016803b000421e8011060a0b7c03582bf1cfe10742648808802f00045ea8e7f2c0a0c7200ac2e10021003e0078011800210f40438074801f000418282df17ae01ac15f8014800f000422691ec800b2f0400040038bc2195406189ca8003003c0858001020e001c00886dd000600143c5803f002e008c4a6896d136a27c400e807f01ae23c4057831500f200cc1da80e7020e000403f80d7004626d402b4033866e196c211834b132612f4064846101420cdc8b180d9021a) (ReplayFast.packedGroup 5 0x3e0578003022e02642d880f1160a0be2003c0d70c42000442b800f01ae017c00281e10b62004c0558006802703c400585b10006045c009926101b1004e00281e100be019406b400f8002215c04c80d700be02bc0018117000a078408a80010b62003c02a8c6701b208cc0b280ab007a2f5c014802d00f209046f38e37006211ec23e89d30a562a44447400f815e00140f080030b6203c4410811729160262002c001000a003c28b82230d6a003c02685b1002603c400580190d1234dc58288211436277c2c68a1d131e00140008c630172399406b94711e3100660078005000205fc28b4013801e01342d880050002145c115822318c602e41e6844d1fce399432c802100be035c03d803300e6262ca3885de801f000442b8003022e16c4007800b01e2004c06c82b30d1242ac69b40138b62003c078800b0006062a007c5b1000a000c08b80010f16015406c8233000e003c0b283150fe2017c0298187067a01bc03c8729141e1eb454a87712672287450d87d913aa257417d8a35219247ec012815502a600aa007c5b1104608cc06c80050f16000421e8481130a39fc41b80270cb2385c3d180d71e6245fa003c00300d601fc02f8164800b000442b80990006319c00085b1000a113428b8201000e2c1400580f103e200246a28de101b211840ef805b060d002650e8a1b1392277c37480531aa9001e2d880050006000428b91e300920c544128201079a318c226809918ce012c03c87ad000e0364027805700be035c90880890565001e36480b90002113400181170bea1a3c4208a1d1392263c44e89d50e5e28d486491fb000e4cbc0288159014203b409840078bea017ca3880d7185e4a5c2ef40058b6202640018117046a02bc0b280490542001406c8055160a03c44108cf52a3e3082002c0af0b6202640018117000a4c7407840058bea08d400181650132010c04b8009146e080c06b4003800e000c026816a800700042578003000e00bc02f800f01e22c1400981e1003601e40028741015e00341a4882101b2035c02f8839022a08cca388d450faa287450d8c4b1e6203ec07c80f31f1224dc3de806d0cb6199433380a10172057418a80870031006e00380010da207844108233029636f46c38349015d004e00780f1005e035c001800701b20004009807904d2007c07487d48027003c58280f10016001c06c86d117b1003e01780d700be000c36e80010f16004c03c874100e207840e480ab001d004e0038233005e035c06c801303c2006c87340138006001c017947101b2004c040402f8006001c06c805d01e24c8c06e8078800700042578099000601e40038be501b1)) (q (ReplayFast.packedGroup 4 0x26463388570b62003c18a8011056608cca388005000e035c006800110ae003c18a805f022a0784001809918ce16c40088add1442368400a81210cb24e341db4015822e078405082b314560362008c8250cb61a2412e8add1436287c4ae8dc502e6190c0aa81531176272c0638a970fc1003e0068007000600040078011003a20bc010830507c641dc10f80591785003e0038001001a113442b85b101ae017c001865b0066262c00780b90bbe4844090921720ee2f5c19a92df00b1003e00088570b621a2441180d70cb600dc5e1814707c6190c00b895d08c227fa006c04d03e203c40058099000600140f080070b62319c006850b062900360018c6700be0004226800d040241dc1bf83852c0a28ca006c0090dd2547c01140078002215c0038003022e00140f080010b620034007878b067a01fc3948689003e0c540b28add0fe2061c50e807913aa304a007c5b10006045c00281e1000212a400580f1160a42ac082400d8b62001c057800503c20d240018117001a000425482350132003c633805502ca08cc00a88230366006403e86cd0d9e006a00fc0151046000421e88370246196470b8a1b017e500200dc0d9104608cc08a8db1027604c472680d1113a09e423e88a3136e3aaa00cc0151046000421e8349126224343bc8a1d0245) (q (ReplayFast.packedGroup 3 0x14026816b0b7e0014003804d031e000c000851723c6012418a816b0b6205bc1d2844d001a012c0018c67000a02640038001009a063c28b82010b621fdc00580f1160a00243fa400d809a0ea42d84007800a0004084800501ae000c08b804d02d616c402a800b01e23d2c4fc8da102720aca002c007001a013402080a111f6001c006804d0002003c2d88083062a00140f08add143a24a40018475022e07d41e090c51fe9003e003800d1cca003402680a301e216c43448076801b0004003844d001a003c7f38011004208ac0cf4011809a16c406b800500ea0782007c04d0025003606b8003000a078408a805f0002) (ReplayFast.packedGroup 0 0x2fa00040028007009a063c0b58517224a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h48 h56 h60 h62 h100 h105 h122 h123 h125 h128
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 (R Z2929 u41 41) 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3837,Z845,Z845⟩,Z1440,Z2195⟩,⟨⟨(R u71 Z309 71),Z3351,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z974,Z3950,Z974,Z974⟩,Z1561,(R Z2381 u112 112)⟩,⟨⟨Z498,Z3522,Z498,Z498⟩,⟨(R u7 Z1118 7),(R Z4029 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u36 Z1705 36),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3671,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4121 u62 62),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3116 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3885,Z878,Z878⟩,Z1481,(R u48 (R u36 Z2234 36) 48)⟩,⟨⟨(R u1 Z373 1),Z3410,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1004,Z3970,Z1004,Z1004⟩,Z1583,Z2420⟩,⟨⟨Z532,Z3569,Z532,Z532⟩,⟨(R u71 Z1155 71),Z4048,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u36 Z1752 36),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3724,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1347,Z4148,Z1347,Z1347⟩,(R u7 Z1977 7),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3232 u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z3911,Z907,Z907⟩,Z1513,(R Z2298 u41 41)⟩,⟨⟨Z428,Z3441,Z428,Z428⟩,⟨Z1041,Z3988,Z1041,Z1041⟩,(R Z1611 u64 64),(R (R u48 Z2458 48) u64 64)⟩,⟨⟨Z577,Z3599,Z577,Z577⟩,⟨(R Z1212 u120 120),Z4068,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u36 Z1808 36),Z2677⟩,⟨⟨(R u71 Z727 71),Z3767,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1383,(R u121 (R u105 Z2096 105) 121),Z2832⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 (R (R Z3316 u112 112) u120 120) 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z939,(R Z3933 u60 60),Z939,Z939⟩,Z1534,Z2334⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,⟨(R u6 Z1077 6),(R Z4010 u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1653 1),Z2548⟩,⟨⟨Z616,Z3633,Z616,Z616⟩,⟨Z1274,Z4089,Z1274,Z1274⟩,Z1883,Z2723⟩,⟨⟨(R Z789 u112 112),Z3805,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1412,(R Z2141 u41 41),(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2972 u60 60) u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z852,Z3849,Z852,Z852⟩,Z1451,Z2201⟩,⟨⟨(R u71 Z313 71),Z3373,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z979,Z3954,Z979,Z979⟩,Z1566,(R u48 Z2385 48)⟩,⟨⟨Z506,Z3531,Z506,Z506⟩,⟨(R u7 Z1127 7),Z4033,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1724,Z2607⟩,⟨⟨(R u70 Z664 70),Z3686,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1322,Z4126,Z1322,Z1322⟩,(R u70 Z1941 70),(R Z2778 u62 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3123 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z3897,Z886,Z886⟩,Z1486,Z2252⟩,⟨⟨(R u1 Z385 1),Z3417,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1011,(R Z3976 u62 62),Z1011,Z1011⟩,Z1587,Z2425⟩,⟨⟨Z552,Z3575,Z552,Z552⟩,⟨Z1164,Z4053,Z1164,Z1164⟩,Z1760,Z2647⟩,⟨⟨(R u7 Z700 7),Z3738,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1365,Z4153,Z1365,Z1365⟩,(R u71 Z1993 71),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3236 u64 64),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z916,Z3917,Z916,Z916⟩,Z1518,Z2304⟩,⟨⟨Z437,Z3452,Z437,Z437⟩,⟨(R Z1051 u69 69),Z3994,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u128 Z1620 128),(R u57 Z2490 57)⟩,⟨⟨Z584,Z3613,Z584,Z584⟩,⟨(R u57 Z1220 57),(R Z4074 u60 60),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u36 Z1823 36),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z735,Z3778,Z735,Z735⟩,Z1392,(R u121 (R u105 Z2104 105) 121),Z2846⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3320,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z948,Z3937,Z948,Z948⟩,Z1538,(R Z2354 u62 62)⟩,⟨⟨Z474,Z3501,Z474,Z474⟩,⟨(R u70 Z1091 70),Z4014,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),Z2563⟩,⟨⟨Z625,Z3651,Z625,Z625⟩,⟨Z1283,Z4095,Z1283,Z1283⟩,Z1892,Z2729⟩,⟨⟨(R u1 Z795 1),Z3816,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1416,(R u105 Z2148 105),(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3013 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3868,Z860,Z860⟩,Z1457,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3380,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z992,Z3960,Z992,Z992⟩,Z1572,(R u48 Z2389 48)⟩,⟨⟨Z516,Z3545,Z516,Z516⟩,⟨(R u71 Z1139 71),Z4038,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1741 u100 100),Z2616⟩,⟨⟨(R u70 Z673 70),Z3712,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1332,Z4131,Z1332,Z1332⟩,(R u70 Z1950 70),Z2787⟩⟩,⟨⟨⟨Z88,(R u128 Z3199 128),Z88,Z88⟩,⟨Z895,Z3903,Z895,Z895⟩,(R Z1505 u62 62),(R (R Z2271 u100 100) u112 112)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3427,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1022,Z3980,Z1022,Z1022⟩,Z1593,(R Z2431 u112 112)⟩,⟨⟨Z560,Z3581,Z560,Z560⟩,⟨(R u56 Z1172 56),Z4058,(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1786,(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨(R u7 Z706 7),Z3756,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1373 u123 123),(R Z4159 u60 60),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2000 71),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 Z3247 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z3921,Z925,Z925⟩,Z1523,(R u105 Z2313 105)⟩,⟨⟨Z448,Z3469,Z448,Z448⟩,⟨Z1057,Z3998,Z1057,Z1057⟩,(R u128 Z1628 128),(R u57 Z2499 57)⟩,⟨⟨Z592,Z3617,Z592,Z592⟩,⟨(R u57 Z1229 57),Z4079,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,Z2701⟩,⟨⟨Z751,Z3784,Z751,Z751⟩,Z1404,(R u105 Z2112 105),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3327,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z952,Z3942,Z952,Z952⟩,Z1543,Z2363⟩,⟨⟨Z481,Z3509,Z481,Z481⟩,⟨(R u70 Z1099 70),Z4018,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u105 (R u65 Z1681 65) 105),Z2579⟩,⟨⟨Z633,Z3656,Z633,Z633⟩,⟨Z1291,(R Z4100 u62 62),Z1291,Z1291⟩,(R Z1903 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3827,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1421,Z2161,(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z3096 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3881,Z872,Z872⟩,(R (R Z1477 u89 89) u125 125),Z2227⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3386,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1000,Z3966,Z1000,Z1000⟩,Z1578,Z2398⟩,⟨⟨Z526,Z3563,Z526,Z526⟩,⟨(R u71 Z1148 71),Z4043,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,Z2620⟩,⟨⟨(R u70 Z679 70),Z3718,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1343,(R Z4137 u60 60),Z1343,Z1343⟩,(R u7 Z1971 7),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z3907,Z900,Z900⟩,Z1509,Z2280⟩,⟨⟨Z421,Z3434,Z421,Z421⟩,⟨Z1034,Z3984,Z1034,Z1034⟩,Z1604,(R u48 Z2439 48)⟩,⟨⟨Z569,Z3593,Z569,Z569⟩,⟨(R u56 Z1181 56),Z4063,(R u56 Z1181 56),(R u56 Z1181 56)⟩,(R Z1796 u100 100),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z720 71),Z3761,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1377,(R Z4166 u60 60),Z1377,Z1377⟩,Z2005,Z2818⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z3297 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z931,Z3927,Z931,Z931⟩,Z1529,Z2329⟩,⟨⟨Z457,Z3479,Z457,Z457⟩,⟨(R u6 Z1069 6),Z4004,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1640,(R u57 Z2506 57)⟩,⟨⟨(R Z602 u5 5),Z3623,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z4084,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1875 u5 5),Z2710⟩,⟨⟨Z760,Z3791,Z760,Z760⟩,Z1408,Z2136,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3335,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z962,Z3946,Z962,Z962⟩,Z1550,(R Z2376 u112 112)⟩,⟨⟨Z490,Z3515,Z490,Z490⟩,⟨Z1105,Z4023,Z1105,Z1105⟩,Z1698,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3663,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1295,Z4116,Z1295,Z1295⟩,(R u6 Z1914 6),Z2753⟩,⟨⟨(R u65 Z821 65),Z3831,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1427,(R Z2191 u41 41),(R u57 Z2922 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2954 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3839,Z847,Z847⟩,Z1442,(R Z2196 u41 41)⟩,⟨⟨(R u71 Z310 71),Z3352,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z975,Z3951,Z975,Z975⟩,Z1562,Z2382⟩,⟨⟨Z500,Z3524,Z500,Z500⟩,⟨(R u7 Z1120 7),(R Z4030 u62 62),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u36 Z1707 36),Z2594⟩,⟨⟨(R u6 Z653 6),Z3672,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4122,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1926 u40 40),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3117 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z3886,Z880,Z880⟩,Z1482,(R u48 Z2236 48)⟩,⟨⟨(R u1 Z376 1),Z3412,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1006,(R Z3973 u60 60),Z1006,Z1006⟩,Z1584,Z2421⟩,⟨⟨Z549,Z3570,Z549,Z549⟩,⟨(R u71 Z1156 71),Z4049,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u36 Z1754 36),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3733,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1348,(R Z4150 u60 60),Z1348,Z1348⟩,(R u7 Z1978 7),Z2806⟩⟩,⟨⟨⟨Z141,(R Z3233 u64 64),Z141,Z141⟩,⟨Z909,Z3912,Z909,Z909⟩,Z1514,(R Z2299 u41 41)⟩,⟨⟨Z431,Z3443,Z431,Z431⟩,⟨Z1043,Z3989,Z1043,Z1043⟩,(R Z1612 u64 64),(R (R u48 (R Z2459 u40 40) 48) u64 64)⟩,⟨⟨Z578,Z3602,Z578,Z578⟩,⟨(R Z1213 u120 120),Z4070,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u36 Z1809 36),Z2682⟩,⟨⟨(R u71 Z729 71),Z3769,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1386,(R u121 (R u105 Z2098 105) 121),Z2843⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3317,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z942,(R Z3934 u60 60),Z942,Z942⟩,Z1535,Z2336⟩,⟨⟨Z469,Z3495,Z469,Z469⟩,⟨Z1079,(R Z4011 u62 62),Z1079,Z1079⟩,(R u1 Z1656 1),Z2551⟩,⟨⟨Z618,Z3641,Z618,Z618⟩,⟨Z1275,Z4091,Z1275,Z1275⟩,Z1884,Z2724⟩,⟨⟨(R Z790 u112 112),Z3806,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1413,(R Z2142 u41 41),(R (R u56 Z2881 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3010 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3854,Z854,Z854⟩,Z1453,(R u105 Z2209 105)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3375,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z981,Z3957,Z981,Z981⟩,Z1567,(R u48 Z2386 48)⟩,⟨⟨Z507,Z3534,Z507,Z507⟩,⟨(R u7 Z1129 7),Z4034,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1725,Z2613⟩,⟨⟨(R u70 Z667 70),Z3707,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1325,Z4127,Z1325,Z1325⟩,(R u70 Z1944 70),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3124 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z3900,Z889,Z889⟩,Z1487,Z2259⟩,⟨⟨(R Z391 u41 41),Z3422,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1013,Z3977,Z1013,Z1013⟩,Z1589,Z2427⟩,⟨⟨Z553,Z3577,Z553,Z553⟩,⟨(R u56 Z1167 56),Z4054,(R u56 Z1167 56),(R u56 Z1167 56)⟩,Z1763,(R u56 Z2648 56)⟩,⟨⟨(R u7 Z701 7),Z3739,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4155 u60 60),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1994 71),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3237,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z919,Z3918,Z919,Z919⟩,Z1519,(R u105 Z2307 105)⟩,⟨⟨Z440,Z3454,Z440,Z440⟩,⟨(R Z1053 u69 69),Z3995,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u128 Z1622 128),(R u57 Z2493 57)⟩,⟨⟨Z586,Z3614,Z586,Z586⟩,⟨(R u57 Z1223 57),(R Z4075 u62 62),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R u36 Z1824 36) u40 40),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z739,Z3780,Z739,Z739⟩,(R Z1399 u60 60),(R u121 (R u105 Z2106 105) 121),Z2847⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3321,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z949,Z3938,Z949,Z949⟩,Z1539,Z2360⟩,⟨⟨Z477,Z3503,Z477,Z477⟩,⟨(R u70 Z1093 70),Z4015,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),Z2564⟩,⟨⟨(R Z627 u69 69),Z3652,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1286,Z4096,Z1286,Z1286⟩,Z1895,Z2730⟩,⟨⟨(R u1 Z798 1),Z3823,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1417,(R u105 Z2150 105),(R (R u56 (R Z2885 u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3014 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3872,Z863,Z863⟩,Z1462,Z2223⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3382,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z993,Z3961,Z993,Z993⟩,Z1573,(R u48 Z2390 48)⟩,⟨⟨Z519,Z3546,Z519,Z519⟩,⟨(R u71 Z1142 71),Z4039,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1742 u100 100),Z2617⟩,⟨⟨(R u70 Z674 70),Z3713,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1336,Z4133,Z1336,Z1336⟩,(R u70 Z1951 70),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3200 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3904,Z896,Z896⟩,(R Z1506 u62 62),(R (R Z2274 u100 100) u112 112)⟩,⟨⟨(R u65 Z405 65),Z3430,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1025 u5 5),Z3981,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1595,(R Z2432 u112 112)⟩,⟨⟨Z562,Z3582,Z562,Z562⟩,⟨Z1174,(R Z4060 u60 60),Z1174,Z1174⟩,Z1789,(R u56 Z2654 56)⟩,⟨⟨Z709,Z3758,Z709,Z709⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4160 u62 62),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z2002 71),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3263 u123 123) u125 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z926,Z3922,Z926,Z926⟩,Z1525,(R u105 Z2315 105)⟩,⟨⟨Z450,Z3470,Z450,Z450⟩,⟨(R u6 Z1060 6),Z4001,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u128 Z1629 128),(R u57 Z2502 57)⟩,⟨⟨Z596,Z3618,Z596,Z596⟩,⟨(R u57 Z1231 57),Z4080,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1866,Z2703⟩,⟨⟨(R u48 Z752 48),Z3786,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1405,Z2117,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3328,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z955,Z3943,Z955,Z955⟩,Z1544,Z2365⟩,⟨⟨Z484,Z3510,Z484,Z484⟩,⟨(R u70 Z1100 70),Z4019,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u105 (R u65 Z1684 65) 105),Z2580⟩,⟨⟨(R u6 Z635 6),Z3658,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1292,Z4101,Z1292,Z1292⟩,(R Z1904 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z808 1),Z3828,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1422,(R Z2169 u122 122),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 Z3097 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3882,Z873,Z873⟩,(R Z1478 u125 125),(R u48 (R u36 Z2228 36) 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3388,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1001,Z3967,Z1001,Z1001⟩,Z1579,Z2399⟩,⟨⟨Z527,Z3564,Z527,Z527⟩,⟨(R u71 Z1150 71),(R Z4045 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u36 Z1748 36),Z2627⟩,⟨⟨Z682,Z3719,Z682,Z682⟩,⟨Z1344,(R Z4138 u62 62),Z1344,Z1344⟩,(R u7 Z1973 7),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3227,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3908,Z902,Z902⟩,Z1510,Z2285⟩,⟨⟨Z424,Z3436,Z424,Z424⟩,⟨Z1035,Z3985,Z1035,Z1035⟩,Z1608,(R u48 Z2442 48)⟩,⟨⟨Z574,Z3595,Z574,Z574⟩,⟨Z1184,Z4064,Z1184,Z1184⟩,(R u36 Z1801 36),(R u36 Z2663 36)⟩,⟨⟨(R u71 Z721 71),Z3762,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1378,(R Z4167 u62 62),Z1378,Z1378⟩,(R (R (R Z2062 u100 100) u112 112) u120 120),Z2819⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 Z3303 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z933,Z3928,Z933,Z933⟩,Z1530,(R u48 Z2330 48)⟩,⟨⟨Z459,Z3481,Z459,Z459⟩,⟨(R u6 Z1071 6),Z4005,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1644 1),Z2511⟩,⟨⟨Z609,Z3625,Z609,Z609⟩,⟨Z1269,Z4085,Z1269,Z1269⟩,(R Z1876 u5 5),Z2713⟩,⟨⟨Z771,Z3792,Z771,Z771⟩,Z1409,(R Z2138 u41 41),(R u56 Z2860 56)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3337,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z964,Z3947,Z964,Z964⟩,Z1552,(R Z2377 u112 112)⟩,⟨⟨Z493,Z3517,Z493,Z493⟩,⟨Z1110,Z4025,Z1110,Z1110⟩,Z1699,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3665,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1306,Z4117,Z1306,Z1306⟩,(R u6 Z1915 6),(R u56 Z2754 56)⟩,⟨⟨(R u65 Z824 65),Z3832,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1428,(R Z2192 u41 41),(R u57 Z2923 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2955 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3840,Z849,Z849⟩,Z1449,(R u105 Z2198 105)⟩,⟨⟨(R u71 Z311 71),Z3353,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z976,Z3952,Z976,Z976⟩,Z1563,(R u48 Z2383 48)⟩,⟨⟨Z503,Z3528,Z503,Z503⟩,⟨(R u7 Z1122 7),Z4031,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1710,Z2604⟩,⟨⟨Z656,Z3674,Z656,Z656⟩,⟨(R (R Z1320 u89 89) u122 122),Z4123,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1938 70),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3118 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3895,Z882,Z882⟩,Z1483,(R u36 Z2238 36)⟩,⟨⟨(R u1 Z379 1),Z3413,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1008,(R Z3974 u60 60),Z1008,Z1008⟩,Z1585,Z2422⟩,⟨⟨Z550,Z3572,Z550,Z550⟩,⟨Z1158,Z4050,Z1158,Z1158⟩,Z1757,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3735,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1353,(R Z4151 u62 62),Z1353,Z1353⟩,(R Z1979 u40 40),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3234 u64 64),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z911,Z3913,Z911,Z911⟩,Z1516,(R Z2301 u41 41)⟩,⟨⟨Z433,Z3445,Z433,Z433⟩,⟨Z1045,Z3990,Z1045,Z1045⟩,(R Z1613 u64 64),(R (R u48 (R Z2460 u40 40) 48) u64 64)⟩,⟨⟨Z579,Z3603,Z579,Z579⟩,⟨(R Z1214 u120 120),Z4071,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R (R u36 Z1820 36) u40 40),Z2688⟩,⟨⟨(R u71 Z730 71),Z3775,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1387,(R u121 (R u105 Z2100 105) 121),Z2844⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3318,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z945,(R Z3935 u62 62),Z945,Z945⟩,Z1536,(R u48 Z2340 48)⟩,⟨⟨Z471,Z3498,Z471,Z471⟩,⟨(R u70 Z1086 70),(R Z4012 u62 62),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1659 1),Z2560⟩,⟨⟨Z619,Z3642,Z619,Z619⟩,⟨Z1277,Z4092,Z1277,Z1277⟩,Z1886,Z2725⟩,⟨⟨(R Z791 u112 112),Z3808,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1414,(R u105 Z2145 105),(R u56 (R Z2882 u40 40) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3011 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3861,Z856,Z856⟩,Z1454,(R u105 Z2211 105)⟩,⟨⟨Z315,Z3376,Z315,Z315⟩,⟨Z986,Z3958,Z986,Z986⟩,Z1570,(R u48 Z2387 48)⟩,⟨⟨Z510,Z3539,Z510,Z510⟩,⟨(R u7 Z1130 7),Z4035,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1727,Z2614⟩,⟨⟨(R u70 Z668 70),Z3708,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1328,(R Z4129 u60 60),Z1328,Z1328⟩,(R u70 Z1947 70),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3129 u62 62),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,Z3901,Z892,Z892⟩,Z1492,Z2265⟩,⟨⟨(R u65 Z396 65),Z3424,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1017,Z3978,Z1017,Z1017⟩,Z1590,(R Z2429 u112 112)⟩,⟨⟨Z555,Z3578,Z555,Z555⟩,⟨Z1168,Z4056,Z1168,Z1168⟩,Z1772,(R u36 Z2650 36)⟩,⟨⟨(R u7 Z703 7),Z3741,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4156 u62 62),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1997 71),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 Z3245 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z3919,Z921,Z921⟩,Z1520,(R u105 Z2309 105)⟩,⟨⟨Z442,Z3458,Z442,Z442⟩,⟨(R Z1054 u69 69),Z3996,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u128 Z1623 128),(R u57 Z2496 57)⟩,⟨⟨Z587,Z3615,Z587,Z587⟩,⟨(R u57 Z1225 57),Z4076,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R u36 Z1825 36) u40 40),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨(R u48 Z746 48),Z3782,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1402,(R u121 (R u105 Z2107 105) 121),Z2849⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3323,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z950,Z3940,Z950,Z950⟩,Z1540,Z2361⟩,⟨⟨Z478,Z3505,Z478,Z478⟩,⟨(R u70 Z1095 70),Z4016,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u105 (R u65 Z1675 65) 105),Z2565⟩,⟨⟨(R Z628 u69 69),Z3653,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1289,Z4097,Z1289,Z1289⟩,(R Z1900 u69 69),Z2736⟩,⟨⟨(R u1 Z802 1),Z3825,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1419,(R u105 Z2152 105),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3015 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3875,Z866,Z866⟩,Z1468,(R u48 Z2224 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3384,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z998,Z3962,Z998,Z998⟩,Z1575,(R u48 Z2392 48)⟩,⟨⟨Z522,Z3547,Z522,Z522⟩,⟨(R u71 Z1144 71),Z4041,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1743 u100 100),Z2618⟩,⟨⟨(R u70 Z676 70),Z3715,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1339,Z4134,Z1339,Z1339⟩,Z1952,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3204,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z3905,Z897,Z897⟩,(R Z1507 u62 62),Z2276⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3432,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R Z1027 u5 5),Z3982,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1599,(R Z2433 u112 112)⟩,⟨⟨Z563,Z3589,Z563,Z563⟩,⟨(R u56 Z1176 56),(R Z4061 u62 62),(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R Z1794 u100 100),(R u36 Z2657 36)⟩,⟨⟨(R u71 Z714 71),Z3759,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1375,Z4161,Z1375,Z1375⟩,(R u71 Z2003 71),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z3291 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z928,Z3925,Z928,Z928⟩,Z1526,(R u105 Z2320 105)⟩,⟨⟨Z451,Z3471,Z451,Z451⟩,⟨(R u6 Z1063 6),Z4002,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u128 Z1633 128),(R u57 Z2503 57)⟩,⟨⟨Z599,Z3619,Z599,Z599⟩,⟨(R u57 Z1232 57),Z4081,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1869,Z2704⟩,⟨⟨(R u48 Z755 48),Z3787,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1406,Z2132,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3331,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z957,Z3944,Z957,Z957⟩,Z1547,Z2372⟩,⟨⟨Z486,Z3512,Z486,Z486⟩,⟨(R u70 Z1102 70),Z4021,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,Z2583⟩,⟨⟨(R u6 Z638 6),Z3660,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1293,Z4113,Z1293,Z1293⟩,Z1905,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3829,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1423,Z2170,(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3098,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3883,Z875,Z875⟩,(R (R Z1479 u89 89) u125 125),(R u48 Z2230 48)⟩,⟨⟨Z368,Z3390,Z368,Z368⟩,⟨Z1002,Z3968,Z1002,Z1002⟩,Z1581,Z2401⟩,⟨⟨Z528,Z3566,Z528,Z528⟩,⟨(R u71 Z1152 71),(R Z4046 u62 62),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u36 Z1749 36),Z2630⟩,⟨⟨Z686,Z3721,Z686,Z686⟩,⟨Z1345,Z4139,Z1345,Z1345⟩,(R u7 Z1974 7),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3228,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z3909,Z903,Z903⟩,Z1511,Z2291⟩,⟨⟨Z425,Z3437,Z425,Z425⟩,⟨Z1037,Z3986,Z1037,Z1037⟩,(R Z1609 u64 64),(R u48 Z2448 48)⟩,⟨⟨Z575,Z3596,Z575,Z575⟩,⟨Z1194,Z4066,Z1194,Z1194⟩,(R u36 Z1802 36),(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨(R u71 Z723 71),Z3763,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1380,(R (R (R Z2063 u100 100) u112 112) u120 120),Z2823⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 (R (R Z3314 u112 112) u120 120) 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z935,Z3929,Z935,Z935⟩,Z1531,(R u48 Z2331 48)⟩,⟨⟨Z460,Z3486,Z460,Z460⟩,⟨(R u6 Z1073 6),Z4006,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1647 1),Z2541⟩,⟨⟨Z610,Z3629,Z610,Z610⟩,⟨Z1271,(R Z4087 u60 60),Z1271,Z1271⟩,Z1880,Z2721⟩,⟨⟨Z777,Z3801,Z777,Z777⟩,Z1410,(R Z2139 u41 41),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3339,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z968,Z3948,Z968,Z968⟩,Z1553,(R Z2378 u112 112)⟩,⟨⟨Z495,Z3519,Z495,Z495⟩,⟨(R u7 Z1113 7),Z4026,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1701,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3666,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1312,Z4118,Z1312,Z1312⟩,(R u6 Z1923 6),(R u56 Z2756 56)⟩,⟨⟨(R u65 Z830 65),Z3833,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1429,(R Z2193 u41 41),(R u57 Z2925 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2956 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z850,Z3841,Z850,Z850⟩,Z1450,(R u105 Z2200 105)⟩,⟨⟨(R u71 Z312 71),Z3372,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z977,Z3953,Z977,Z977⟩,Z1565,(R u48 Z2384 48)⟩,⟨⟨Z504,Z3530,Z504,Z504⟩,⟨(R u7 Z1126 7),Z4032,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1718,Z2606⟩,⟨⟨(R u70 Z661 70),Z3675,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1321 u122 122),Z4125,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),(R u56 Z2766 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3122 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z3896,Z884,Z884⟩,Z1484,(R u48 (R u36 Z2241 36) 48)⟩,⟨⟨(R u1 Z382 1),Z3415,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1009,(R Z3975 u62 62),Z1009,Z1009⟩,Z1586,Z2424⟩,⟨⟨Z551,Z3574,Z551,Z551⟩,⟨Z1163,Z4052,Z1163,Z1163⟩,Z1758,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3737,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1356,Z4152,Z1356,Z1356⟩,(R u71 Z1991 71),(R u56 Z2808 56)⟩⟩,⟨⟨⟨Z162,(R Z3235 u64 64),Z162,Z162⟩,⟨Z913,Z3914,Z913,Z913⟩,Z1517,(R Z2302 u41 41)⟩,⟨⟨Z434,Z3446,Z434,Z434⟩,⟨Z1048,Z3993,Z1048,Z1048⟩,(R u128 Z1617 128),(R (R u48 (R Z2461 u40 40) 48) u64 64)⟩,⟨⟨Z580,Z3611,Z580,Z580⟩,⟨(R Z1215 u120 120),Z4072,(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R (R u36 Z1821 36) u40 40),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R u71 Z732 71),Z3776,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1389,(R u121 (R u105 Z2102 105) 121),Z2845⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3319,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z947,(R Z3936 u62 62),Z947,Z947⟩,Z1537,(R u48 Z2342 48)⟩,⟨⟨Z472,Z3500,Z472,Z472⟩,⟨(R u70 Z1089 70),Z4013,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1661 u41 41),Z2562⟩,⟨⟨Z622,Z3644,Z622,Z622⟩,⟨Z1281,Z4093,Z1281,Z1281⟩,Z1890,Z2726⟩,⟨⟨Z792,Z3809,Z792,Z792⟩,Z1415,(R u105 Z2147 105),(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3012 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3866,Z858,Z858⟩,Z1456,Z2214⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3378,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z987,Z3959,Z987,Z987⟩,Z1571,(R u48 Z2388 48)⟩,⟨⟨Z512,Z3543,Z512,Z512⟩,⟨Z1132,Z4037,Z1132,Z1132⟩,Z1736,Z2615⟩,⟨⟨(R u70 Z670 70),Z3710,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1330,(R Z4130 u62 62),Z1330,Z1330⟩,(R u70 Z1949 70),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3198 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z3902,Z894,Z894⟩,Z1493,(R (R Z2270 u100 100) u112 112)⟩,⟨⟨(R u65 Z399 65),Z3425,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1019,Z3979,Z1019,Z1019⟩,Z1592,(R Z2430 u112 112)⟩,⟨⟨Z557,Z3579,Z557,Z557⟩,⟨(R u56 Z1170 56),Z4057,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1784,Z2651⟩,⟨⟨(R u7 Z704 7),Z3746,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4157,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1999 71),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u128 Z3246 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z924,Z3920,Z924,Z924⟩,Z1522,Z2311⟩,⟨⟨Z443,Z3467,Z443,Z443⟩,⟨(R Z1055 u69 69),Z3997,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u128 Z1626 128),(R u57 Z2497 57)⟩,⟨⟨Z590,Z3616,Z590,Z590⟩,⟨(R u57 Z1226 57),Z4077,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1852,Z2700⟩,⟨⟨(R u48 Z749 48),Z3783,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1403,(R u121 (R u105 Z2109 105) 121),Z2850⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3325,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z951,Z3941,Z951,Z951⟩,Z1541,Z2362⟩,⟨⟨Z480,Z3508,Z480,Z480⟩,⟨(R u70 Z1097 70),Z4017,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),Z2567⟩,⟨⟨(R Z631 u69 69),Z3654,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1290,(R Z4099 u60 60),Z1290,Z1290⟩,(R Z1901 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3826,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1420,Z2158,(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z3095 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3880,Z868,Z868⟩,(R (R Z1476 u89 89) u125 125),(R u36 Z2225 36)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3385,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z999,Z3965,Z999,Z999⟩,Z1576,Z2394⟩,⟨⟨Z524,Z3550,Z524,Z524⟩,⟨(R u71 Z1146 71),Z4042,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1744,Z2619⟩,⟨⟨(R u70 Z677 70),Z3716,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1340,Z4135,Z1340,Z1340⟩,Z1958,Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3906,Z898,Z898⟩,Z1508,Z2278⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3433,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R Z1028 u5 5),Z3983,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1601,(R u48 Z2436 48)⟩,⟨⟨Z568,Z3591,Z568,Z568⟩,⟨(R u56 Z1178 56),Z4062,(R u56 Z1178 56),(R u56 Z1178 56)⟩,(R Z1795 u100 100),(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨(R u71 Z717 71),Z3760,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1376,(R (R Z4165 u60 60) u62 62),Z1376,Z1376⟩,(R u71 Z2004 71),Z2817⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 Z3294 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z929,Z3926,Z929,Z929⟩,Z1528,(R Z2326 u125 125)⟩,⟨⟨Z453,Z3472,Z453,Z453⟩,⟨(R u6 Z1067 6),Z4003,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,(R u57 Z2505 57)⟩,⟨⟨(R Z601 u5 5),Z3620,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z4083,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),Z2706⟩,⟨⟨(R u48 Z758 48),Z3789,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1407,Z2135,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3333,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z959,Z3945,Z959,Z959⟩,Z1549,Z2374⟩,⟨⟨Z487,Z3514,Z487,Z487⟩,⟨(R u70 Z1103 70),Z4022,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u36 Z1695 36),Z2586⟩,⟨⟨(R u6 Z641 6),Z3661,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1294,Z4114,Z1294,Z1294⟩,(R u6 Z1912 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z814,Z3830,Z814,Z814⟩,Z1426,Z2188,(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3102 u122 122) u123 123),Z35,Z35⟩,⟨Z876,Z3884,Z876,Z876⟩,(R (R Z1480 u89 89) u125 125),(R u36 Z2232 36)⟩,⟨⟨(R u1 Z370 1),Z3405,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1003,Z3969,Z1003,Z1003⟩,Z1582,Z2419⟩,⟨⟨Z529,Z3568,Z529,Z529⟩,⟨(R u71 Z1153 71),Z4047,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u36 Z1751 36),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3722,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1346,Z4147,Z1346,Z1346⟩,(R u7 Z1976 7),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3231,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3910,Z905,Z905⟩,Z1512,(R Z2297 u41 41)⟩,⟨⟨Z427,Z3439,Z427,Z427⟩,⟨Z1039,Z3987,Z1039,Z1039⟩,(R Z1610 u64 64),(R (R u48 (R Z2456 u40 40) 48) u64 64)⟩,⟨⟨Z576,Z3598,Z576,Z576⟩,⟨Z1200,Z4067,Z1200,Z1200⟩,(R u36 Z1803 36),Z2675⟩,⟨⟨(R u71 Z726 71),Z3764,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1381,(R u121 (R u105 Z2093 105) 121),Z2824⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u128 (R (R Z3315 u112 112) u120 120) 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z937,Z3930,Z937,Z937⟩,Z1533,(R u48 Z2333 48)⟩,⟨⟨Z463,Z3488,Z463,Z463⟩,⟨(R u6 Z1076 6),(R Z4009 u60 60),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1650 1),Z2544⟩,⟨⟨Z612,Z3632,Z612,Z612⟩,⟨Z1272,(R Z4088 u62 62),Z1272,Z1272⟩,Z1881,Z2722⟩,⟨⟨(R Z787 u112 112),Z3803,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1411,(R Z2140 u41 41),(R u56 Z2866 56)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3341,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z973,Z3949,Z973,Z973⟩,Z1560,(R Z2379 u112 112)⟩,⟨⟨Z496,Z3521,Z496,Z496⟩,⟨(R u7 Z1116 7),Z4027,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u36 Z1704 36),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3670,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4120 u60 60),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1924 6),(R u56 Z2757 56)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3835,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1430,(R Z2194 u41 41),(R u57 Z2927 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
