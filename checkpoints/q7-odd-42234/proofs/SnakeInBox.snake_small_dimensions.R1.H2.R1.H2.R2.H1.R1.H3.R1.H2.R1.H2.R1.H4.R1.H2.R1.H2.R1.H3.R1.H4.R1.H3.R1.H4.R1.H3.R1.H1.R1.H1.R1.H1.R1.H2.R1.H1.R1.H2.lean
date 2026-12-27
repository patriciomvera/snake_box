import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507192107241) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 3391859) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723839311901) (lf 136354475212896) (lf 68723839311901) (lf 68723839311901)) (lf 121510330671253)) (node (node (lf 1695889) (lf 17114718399) (lf 1695889) (lf 1695889)) (node (lf 10994736881380318609451) (lf 12080021511) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 35738356260913) (lf 68725718605901)) (node (node (lf 7896026205551489900678) (lf 3522847) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91880723694654925561987088) (lf 98966247473176) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 47833655337027) (lf 123709622460577)) (node (node (lf 14832345243) (lf 3211591) (lf 14832345243) (lf 14832345243)) (node (lf 35737953542169) (lf 117660227125306) (lf 35737953542169) (lf 35737953542169)) (lf 7315529805) (lf 62129722712109))) (node (node (node (lf 873787397950718084) (lf 9445818464106941382832) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113757855876) (lf 3359103) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7084401006900703232156) (lf 138554169589866) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1777753)) (node (node (lf 1204243) (lf 141303956119745) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 15033491552) (lf 3020251173) (lf 3020251173)) (lf 141300197744825) (lf 123709890928797)) (node (node (lf 88520954929289) (lf 3408169) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691421747) (lf 98967321215016) (lf 3691421747) (lf 3691421747)) (lf 44535120453701) (lf 1603340847750594596)) (node (node (lf 10805829787) (lf 3227987) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184567) (lf 12885737536) (lf 136902151184567) (lf 136902151184567)) (lf 5436465227) (lf 132507057873069))) (node (node (node (lf 1368199) (lf 1135043460841767092) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 12214902838) (lf 819750800901554310) (lf 819750800901554310)) (lf 34638576148511) (lf 119311441764505)) (node (node (lf 10182728842672787832836) (lf 3482023) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12684992677) (lf 10201735192) (lf 12684992677) (lf 12684992677)) (lf 1597507) (lf 15101255839)) (node (node (lf 50031738724379) (lf 3424565) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 100067638165556) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 128107668906181) (lf 132506789388489)) (node (node (lf 53328528777241) (lf 3408225) (lf 53328528777241) (lf 53328528777241)) (node (lf 9150418326558640242840) (lf 139651399532616) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1712209) (lf 69826572574823))) (node (node (node (lf 1286289) (lf 208915598770236) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 15704342533) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117039) (lf 8265118743802991411352)) (node (node (lf 47832447000599) (lf 3326223) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243183) (lf 14630469649) (lf 12819243183) (lf 12819243183)) (lf 11953832472922519257092) (lf 1843297)) (node (node (lf 981871590655615122) (lf 3522875) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954168982) (lf 105565330604086) (lf 104465954168982) (lf 104465954168982)) (lf 120410282221763) (lf 59930565173291)) (node (node (lf 8265006124671624741008) (lf 3457383) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 104466222637210) (lf 131955757547606) (lf 104466222637210) (lf 104466222637210)) (lf 123709085556937) (lf 140203907735759)))) (node (node (node (node (lf 548883) (lf 141303419363537) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 3539315) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187765) (lf 128658162139236) (lf 106115557187765) (lf 106115557187765)) (lf 1761367)) (node (node (lf 1433759) (lf 141304358969585) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 12482723847) (lf 102815948431523) (lf 102815948431523)) (lf 35737953509409) (lf 12839366271999406604316)) (node (node (lf 13745439023113) (lf 3359011) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524526761) (lf 109961363914776) (lf 97318524526761) (lf 97318524526761)) (lf 56630687899719) (lf 6778806339)) (node (node (lf 12684861589) (lf 3424585) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119897) (lf 12483084346) (lf 66524279119897) (lf 66524279119897)) (lf 14027432139) (lf 68726792478797))) (node (node (node (lf 565253) (lf 679987) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 3473791) (lf 56628540153895) (lf 56628540153895)) (node (lf 9298010295745849426076) (lf 139654083887216) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526426882121)) (node (node (lf 5570207763) (lf 9482761497348356702400) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 1106022) (lf 4094042157) (lf 4094042157)) (lf 141300197728441) (lf 139103053717661)) (node (node (lf 119307280507017) (lf 3162411) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959873587) (lf 109962437656616) (lf 3959873587) (lf 3959873587)) (lf 44535120437257) (lf 15906709733)) (node (node (lf 10671579287) (lf 3424599) (lf 10671579287) (lf 10671579287)) (node (lf 106115288703145) (lf 138551351017536) (lf 106115288703145) (lf 106115288703145)) (lf 7449731147) (lf 132507057823949))) (node (node (node (lf 79790579942186610048679940) (lf 8120893496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 13422362629) (lf 31339370061863) (lf 31339370061863)) (lf 69823216672815) (lf 136903762043081)) (node (node (lf 117108525670547) (lf 3227913) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 12080783412) (lf 1433647) (lf 1433647)) (lf 6644342851) (lf 17114554583)) (node (node (lf 10404368998033204142098) (lf 3359031) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163456660) (lf 14228553780) (lf 846777897163456660) (lf 846777897163456660)) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 87046200935750735069642768) (lf 3514795) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 33539064487963) (lf 15302557796) (lf 33539064487963) (lf 33539064487963)) (lf 53331750395977) (lf 69826572574767))) (node (node (node (lf 1679533) (lf 17249050845) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 16643981317) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866551) (lf 1558296054712647754)) (node (node (lf 84023517438318590189256710) (lf 3277077) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 15302008932) (lf 16040452267) (lf 16040452267)) (lf 125907571876035) (lf 1585320401323032608)) (node (node (lf 1946378261) (lf 3350935) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 119858981978166) (lf 1515577) (lf 1515577)) (lf 129207314800843) (lf 13355929156955920744490)) (node (node (lf 6644080675) (lf 3391851) (lf 6644080675) (lf 6644080675)) (node (lf 1548349) (lf 123159932829786) (lf 1548349) (lf 1548349)) (lf 8265082710607389065360) (lf 1144046262788374734)))) (node (node (node (node (lf 1335429) (lf 141303419347153) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 3219847) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665325) (lf 139653278580836) (lf 103916399665325) (lf 103916399665325)) (lf 1540279456911474758)) (node (node (lf 139273) (lf 141304358904001) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 13422362631) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238511067168) (lf 123709890977949)) (node (node (lf 31338296188949) (lf 3178789) (lf 31338296188949) (lf 31338296188949)) (node (lf 132503030849705) (lf 123155503644696) (lf 132503030849705) (lf 132503030849705)) (lf 98531217785703672605851654) (lf 6913024035)) (node (node (lf 1302559) (lf 3244363) (lf 1302559) (lf 1302559)) (node (lf 66524279021593) (lf 138550948364346) (lf 66524279021593) (lf 66524279021593)) (lf 14027432133) (lf 68727060930637))) (node (node (node (lf 1613957) (lf 2040021) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 1089553) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356244527) (lf 53332287234073)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 16107233392) (lf 7315365933) (lf 7315365933)) (lf 106115288670369) (lf 9298154428528259072156)) (node (node (lf 6789122479188201341064) (lf 3326251) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286643) (lf 123156577386536) (lf 33538930286643) (lf 33538930286643)) (lf 12101460473106039078920) (lf 1062977070777794724)) (node (node (lf 1302679) (lf 3211609) (lf 1302679) (lf 1302679)) (node (lf 136901614280857) (lf 119860189937736) (lf 136901614280857) (lf 136901614280857)) (lf 1712335) (lf 9298240007368016167116))) (node (node (node (lf 7379454313395251101828) (lf 16712016089) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145800) (lf 14362001413) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 96114251522628260181950494) (lf 136904298930389)) (node (node (lf 6641530511650192507012) (lf 3260685) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 12885426193) (lf 7449485359) (lf 7449485359)) (lf 13624713411) (lf 17114521807)) (node (node (lf 102814874558611) (lf 3506487) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772698647) (lf 125356405981236) (lf 31339772698647) (lf 31339772698647)) (lf 8560262142083443753096) (lf 136904835670185)) (node (node (lf 123708011454623) (lf 3375461) (lf 123708011454623) (lf 123708011454623)) (node (lf 11584834534455804051482) (lf 16644735096) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 101553310987325458780586000) (lf 69826438324303))) (node (node (node (lf 647185) (lf 2089087) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 17046683653) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833759) (lf 14832853195)) (node (node (lf 118208171548823) (lf 3277079) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 16107315312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117111747322053) (lf 15101305041)) (node (node (lf 4093911069) (lf 3522881) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136309) (lf 128655075131446) (lf 66524279136309) (lf 66524279136309)) (lf 1053962173398221003) (lf 130857723322538)) (node (node (lf 6644129827) (lf 3285391) (lf 6644129827) (lf 6644129827)) (node (lf 33539064504349) (lf 131956025983066) (lf 33539064504349) (lf 33539064504349)) (lf 5839151123) (lf 1144046262788145326)))) (node (node (node (node (lf 1597575) (lf 9445818464107210014928) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 3441021) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557138605) (lf 16912449638) (lf 106115557138605) (lf 106115557138605)) (lf 1540278906820018198)) (node (node (lf 1187977) (lf 141304224686273) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 14362001415) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421857) (lf 139103053766861)) (node (node (lf 84628054252200188107210760) (lf 3227943) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607917) (lf 131951596797976) (lf 132504104607917) (lf 132504104607917)) (lf 118211393151171) (lf 1876069)) (node (node (lf 2080595991) (lf 3211601) (lf 2080595991) (lf 2080595991)) (node (lf 101717107974297) (lf 117660629778496) (lf 101717107974297) (lf 101717107974297)) (lf 15906480325) (lf 110016382146554406048989228))) (node (node (node (lf 319495) (lf 2072757) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 11275378728) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211743) (lf 12691900407449987383320)) (node (node (lf 1220629) (lf 3326211) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 16912539772) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595545760) (lf 17114603739)) (node (node (lf 7969822190145161576584) (lf 3309873) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286629) (lf 131952670539816) (lf 33538930286629) (lf 33538930286629)) (lf 128107132035271) (lf 1612349146651181094)) (node (node (lf 35736342749209) (lf 3490139) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614182553) (lf 128656283091016) (lf 136901614182553) (lf 136901614182553)) (lf 16040714443) (lf 9298240007367613317292))) (node (node (node (lf 368669) (lf 1153058409375531192) (lf 368669) (lf 368669)) (node (lf 101716705222823) (lf 15301640197) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117051) (lf 136904298930377)) (node (node (lf 7822230220957885309060) (lf 3211535) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468967) (lf 1736721) (lf 7449468967) (lf 7449468967)) (lf 42336097181763) (lf 1144037465285902494)) (node (node (lf 120407194820755) (lf 3277113) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579116744491030) (lf 136351522422836) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 58829979607107) (lf 1117020815994978472)) (node (node (lf 123708011454617) (lf 3539301) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399583387) (lf 123159664394326) (lf 103916399583387) (lf 103916399583387)) (lf 132505178595533) (lf 110620845065368920025317422))) (node (node (node (lf 647215) (lf 210015244632126) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 10200743943) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588751483038) (lf 1810525)) (node (node (lf 118209782210711) (lf 3195163) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416605737) (lf 16912621692) (lf 35737416605737) (lf 35737416605737)) (lf 8412670170696942895236) (lf 17248821465)) (node (node (lf 85837127663781805736280084) (lf 3227973) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772715033) (lf 139650191573046) (lf 31339772715033) (lf 31339772715033)) (lf 6241755211) (lf 130857655943338)) (node (node (lf 11476983971) (lf 3441009) (lf 11476983971) (lf 11476983971)) (node (lf 35738221977645) (lf 125359358771296) (lf 35738221977645) (lf 35738221977645)) (lf 14832836821) (lf 1657386792662171728))))) (node (node (node (node (node (lf 155655) (lf 132507192107217) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 3424627) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570810925) (lf 138553498501216) (lf 68723570810925) (lf 68723570810925)) (lf 14832803989)) (node (node (lf 1302663) (lf 140754603065534) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 12080701492) (lf 96218878664867) (lf 96218878664867)) (lf 35738356228145) (lf 68725718605853)) (node (node (lf 7896026205551422750854) (lf 3178785) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91882494582086001678942224) (lf 100065759117336) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 56629748359235) (lf 9445746396616225063072)) (node (node (lf 10805813397) (lf 3227975) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023605) (lf 119859250413626) (lf 66524816023605) (lf 66524816023605)) (lf 6241755205) (lf 68726792478821))) (node (node (node (lf 73733) (lf 9445818463007429755056) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 3383707) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401697964) (lf 139653681234026) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 53332287348809)) (node (node (lf 1543675923) (lf 141303419248833) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 15301640199) (lf 4094009387) (lf 4094009387)) (lf 106115691323553) (lf 139103322218701)) (node (node (lf 101715631349911) (lf 3424553) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959857203) (lf 100066832859176) (lf 3959857203) (lf 3959857203)) (lf 48933166964805) (lf 1603336999258325028)) (node (node (lf 10805829783) (lf 3277139) (lf 10805829783) (lf 10805829783)) (node (lf 101717107875993) (lf 128655746220096) (lf 101717107875993) (lf 101717107875993)) (lf 5436465223) (lf 139104127639757))) (node (node (node (lf 1630343) (lf 2039929) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 12483338298) (lf 1384489) (lf 1384489)) (lf 69823216705591) (lf 123709622509769)) (node (node (lf 86321931657363) (lf 3547567) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 11274616849) (lf 15906218149) (lf 15906218149)) (lf 4765294659) (lf 17114603727)) (node (node (lf 50031738740763) (lf 3473717) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608667668) (lf 102266661453876) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 128106595131529) (lf 132506789388457)) (node (node (lf 53330676293661) (lf 3440993) (lf 53330676293661) (lf 53330676293661)) (node (lf 9150449853405299277976) (lf 14363033686) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 53331750412361) (lf 62129856897103))) (node (node (node (lf 1679505) (lf 208915598639164) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 15704563818) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117023) (lf 9150593986187843141784)) (node (node (lf 47832446984211) (lf 3178773) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 15033171985) (lf 16040468655) (lf 16040468655)) (lf 11953940561512599404548) (lf 53332555800657)) (node (node (lf 981886983952621714) (lf 3178813) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101167352037526) (lf 109963377180726) (lf 101167352037526) (lf 101167352037526)) (lf 129206375243971) (lf 61030076801067)) (node (node (lf 1335331) (lf 3506535) (lf 1335331) (lf 1335331)) (node (lf 855787295844155546) (lf 136353804124246) (lf 855787295844155546) (lf 855787295844155546)) (lf 132505178579145) (lf 140203907735727)))) (node (node (node (node (lf 548899) (lf 141303419347177) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 3252619) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187757) (lf 131956697071716) (lf 106115557187757) (lf 106115557187757)) (lf 48934106587207)) (node (node (lf 1695903) (lf 141304358969569) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 12483354682) (lf 129204227498147) (lf 129204227498147)) (lf 96716463925156082222497824) (lf 123709890978005)) (node (node (lf 31337759301653) (lf 3391779) (lf 31337759301653) (lf 31337759301653)) (node (lf 106114751783085) (lf 14228324376) (lf 106114751783085) (lf 106114751783085)) (lf 56630687883331) (lf 6778806307)) (node (node (lf 14832345237) (lf 3457353) (lf 14832345237) (lf 14832345237)) (node (lf 35737953443865) (lf 128655343566906) (lf 35737953443865) (lf 35737953443865)) (lf 13758980293) (lf 68726792478765))) (node (node (node (lf 1122437) (lf 203416228479026) (lf 1122437) (lf 1122437)) (node (lf 30239724199971) (lf 3506559) (lf 30239724199971) (lf 30239724199971)) (node (lf 9298023808193998979228) (lf 138555109113976) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 48934106505241)) (node (node (lf 1812127763) (lf 3162371) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 15704342535) (lf 7315267629) (lf 7315267629)) (lf 106115557105825) (lf 9298167940976811344076)) (node (node (lf 119309428007063) (lf 3195179) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959840803) (lf 14228455464) (lf 3959840803) (lf 3959840803)) (lf 12101460473106039095364) (lf 15638241477)) (node (node (lf 12819095707) (lf 3473751) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703129) (lf 139650862661696) (lf 106115288703129) (lf 106115288703129)) (lf 7449731143) (lf 132507057823917))) (node (node (node (lf 110512261243017) (lf 8120893496) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724719606218145828) (lf 13422862408) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 69823216672799) (lf 119311441666201)) (node (node (lf 99516339658901) (lf 3178765) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 12214255633) (lf 3288719403) (lf 3288719403)) (lf 5570617411) (lf 14698602655)) (node (node (lf 87421711769747) (lf 3408183) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499191) (lf 117659824472116) (lf 1499191) (lf 1499191)) (lf 8560226109437932765320) (lf 136905372803273)) (node (node (lf 88521357631641) (lf 3195235) (lf 88521357631641) (lf 88521357631641)) (node (lf 34638576115739) (lf 1736806) (lf 34638576115739) (lf 34638576115739)) (lf 62127843418185) (lf 69826438324327))) (node (node (node (lf 918828892453732484) (lf 16980484317) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 16644087928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866543) (lf 1558296054712647706)) (node (node (lf 100615582834835) (lf 3162391) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 835601) (lf 12819226791) (lf 12819226791)) (lf 117111747289283) (lf 1585320401054597152)) (node (node (lf 4093878299) (lf 3375425) (lf 4093878299) (lf 4093878299)) (node (lf 35737953558581) (lf 123157516910646) (lf 35737953558581) (lf 35737953558581)) (lf 129207314768067) (lf 130307900137643)) (node (node (lf 2886000675) (lf 3457387) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026805) (lf 125358956118106) (lf 35738222026805) (lf 35738222026805)) (lf 8855446076609906966672) (lf 1144046262788374702)))) (node (node (node (node (lf 1597573) (lf 141303419347121) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 3375485) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399665309) (lf 15704342630) (lf 103916399665309) (lf 103916399665309)) (lf 1540279456911474710)) (node (node (lf 270353) (lf 141304358772929) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 13422878792) (lf 129205167055019) (lf 129205167055019)) (lf 11806208974138999439392) (lf 121510733455565)) (node (node (lf 48929945329673) (lf 3227941) (lf 48929945329673) (lf 48929945329673)) (node (lf 132504104607919) (lf 125354526933016) (lf 132504104607919) (lf 132504104607919)) (lf 113812943986883) (lf 7181459523)) (node (node (lf 2214846491) (lf 3260747) (lf 2214846491) (lf 2214846491)) (node (lf 94300641436780481776779288) (lf 139650460008506) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 14832771277) (lf 68727060930605))) (node (node (node (lf 1105927) (lf 2039989) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 10200743941) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356244511) (lf 66526963769369)) (node (node (lf 10403094675) (lf 3227907) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 16643981319) (lf 11879686315) (lf 11879686315)) (lf 141300197630113) (lf 9298167940976408625308)) (node (node (lf 7969714099905612644488) (lf 3178801) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638579237) (lf 125355600674856) (lf 31339638579237) (lf 31339638579237)) (lf 128106595147973) (lf 61029808365639)) (node (node (lf 1564831) (lf 3227993) (lf 1564831) (lf 1564831)) (node (lf 106115288604825) (lf 123158724870216) (lf 106115288604825) (lf 106115288604825)) (lf 16040730831) (lf 9298240007368016167084))) (node (node (node (lf 237585) (lf 16712016057) (lf 237585) (lf 237585)) (node (lf 10920724719606218129416) (lf 14362386518) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691405495) (lf 123709622493337)) (node (node (lf 7822122132367603810436) (lf 3293453) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 12886089792) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 17114521759)) (node (node (lf 120407060603027) (lf 3522871) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579666835947558) (lf 12080431156) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1663051) (lf 1117024664621449416)) (node (node (lf 106113677893785) (lf 3391845) (lf 106113677893785) (lf 106113677893785)) (node (lf 11584825526706189451290) (lf 16913170556) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 101553901283135817486237712) (lf 69826438324271))) (node (node (node (lf 253959) (lf 25636626542) (lf 253959) (lf 253959)) (node (lf 8560118009301034107016) (lf 17046741118) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7084410014100092207262) (lf 14832853147)) (node (node (lf 118209782161559) (lf 3424537) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 16643981329) (lf 1450033) (lf 1450033)) (lf 125907840344261) (lf 17248821469)) (node (node (lf 4093878293) (lf 3547567) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558569) (lf 131953610063926) (lf 35737953558569) (lf 35737953558569)) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 87650737709102135901454371) (lf 3309935) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570860085) (lf 136354072559706) (lf 68723570860085) (lf 68723570860085)) (lf 6107586627) (lf 1144045712696787118)))) (node (node (node (node (lf 1335443) (lf 9445818464107210014896) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 3473789) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557138589) (lf 17046683750) (lf 106115557138589) (lf 106115557138589)) (lf 14564384919)) (node (node (lf 1319057) (lf 141304224555201) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 14362402902) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197744829) (lf 139103053766813)) (node (node (lf 88520954929301) (lf 3309863) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607913) (lf 136349643374616) (lf 132504104607913) (lf 132504104607913)) (lf 927851487757353094) (lf 59930162520101)) (node (node (lf 4228112411) (lf 3244369) (lf 4228112411) (lf 4228112411)) (node (lf 136901614297269) (lf 119859653066816) (lf 136901614297269) (lf 136901614297269)) (lf 15906611405) (lf 132507057873125))) (node (node (node (lf 581639) (lf 1876181) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 12080021509) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956087) (lf 123709622509781)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 17046683655) (lf 11879686309) (lf 11879686309)) (lf 9445602264933595480224) (lf 15101288607)) (node (node (lf 7969822190145161560200) (lf 3326257) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608782372) (lf 136350717116456) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 114912455614601) (lf 1612345298024710182)) (node (node (lf 53328528793625) (lf 3277149) (lf 53328528793625) (lf 53328528793625)) (node (lf 7084382990303170461848) (lf 131954818023496) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1695943) (lf 1957999))) (node (node (node (lf 630813) (lf 2072701) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 15301910628) (lf 128104984289447) (lf 128104984289447)) (lf 106115691372719) (lf 123709622395033)) (node (node (lf 1237015) (lf 3244303) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 1736849) (lf 7449600047) (lf 7449600047)) (lf 55530236715075) (lf 1144037465285836958)) (node (node (lf 120409073901723) (lf 3359035) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091735) (lf 138550545711156) (lf 105015777091735) (lf 105015777091735)) (lf 12175256455500821782594) (lf 1117024664621220008)) (node (node (lf 7084274890716363292816) (lf 3359079) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911211163) (lf 125358687682646) (lf 105015911211163) (lf 105015911211163)) (lf 123709085573321) (lf 140203907735787))) (node (node (node (lf 9961593105864873607174) (lf 210015244632126) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 10201653272) (lf 58827831861283) (lf 58827831861283)) (lf 9371810785588483047582) (lf 53332555817037)) (node (node (lf 6715326495144419672198) (lf 3244315) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672361) (lf 17046683665) (lf 62125695672361) (lf 62125695672361)) (lf 8412670172895966150788) (lf 15101206689)) (node (node (lf 10805813403) (lf 3293509) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136297) (lf 105565599039546) (lf 66524279136297) (lf 66524279136297)) (lf 7315497035) (lf 1941613)) (node (node (lf 93469629776035) (lf 3457393) (lf 93469629776035) (lf 93469629776035)) (node (lf 35738221977629) (lf 15033221216) (lf 35738221977629) (lf 35738221977629)) (lf 14564368581) (lf 1657386792662171696))))) (node (node (node (node (node (lf 286727) (lf 141303419363561) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 3473779) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570810909) (lf 139653010145376) (lf 68723570810909) (lf 68723570810909)) (lf 14295802005)) (node (node (lf 1433735) (lf 141304359002353) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 12214255623) (lf 102816082665643) (lf 102816082665643)) (lf 35738356162593) (lf 68725987057741)) (node (node (lf 1253401) (lf 3211553) (lf 1253401) (lf 1253401)) (node (lf 91882494649641645491191824) (lf 102264782405656) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 47834058006599) (lf 6913040483)) (node (node (lf 12684894365) (lf 3375433) (lf 12684894365) (lf 12684894365)) (node (lf 31339638497305) (lf 123157785346106) (lf 31339638497305) (lf 31339638497305)) (lf 7315497029) (lf 59930565189709))) (node (node (node (lf 172037) (lf 811091) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 3408255) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298023808194401697948) (lf 136355548954736) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66526963769431)) (node (node (lf 1812111379) (lf 9482770506747171700960) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 15301927012) (lf 7315234859) (lf 7315234859)) (lf 141300197744801) (lf 139103322218653)) (node (node (lf 119307817394327) (lf 3457321) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187619) (lf 102265856147496) (lf 3557187619) (lf 3557187619)) (lf 48933703852103) (lf 13134568224772871192612)) (node (node (lf 12819112095) (lf 3359063) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297257) (lf 131954281152576) (lf 136901614297257) (lf 136901614297257)) (lf 7449747535) (lf 139104127639725))) (node (node (node (lf 1122313) (lf 991320) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 12885426181) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705583) (lf 136904298930391)) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 11275477032) (lf 15906349229) (lf 15906349229)) (lf 5033730115) (lf 17114603679)) (node (node (lf 50031738707987) (lf 3506485) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685090997) (lf 105565196386356) (lf 12685090997) (lf 12685090997)) (lf 128107132035209) (lf 136904835899593)) (node (node (lf 53330676293657) (lf 3473761) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531963) (lf 14631469146) (lf 1531963) (lf 1531963)) (lf 62127843434569) (lf 62129856897071))) (node (node (node (lf 1417373) (lf 1711436585126035516) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 16107044869) (lf 128104447385737) (lf 128104447385737)) (lf 105015911309487) (lf 1794139)) (node (node (lf 47832447049751) (lf 3195157) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 15033573472) (lf 11745452199) (lf 11745452199)) (lf 112713432342723) (lf 1585320401323098192)) (node (node (lf 1286173) (lf 3277117) (lf 1286173) (lf 1286173)) (node (lf 855785096552431766) (lf 14228570166) (lf 855785096552431766) (lf 855785096552431766)) (lf 129207314784459) (lf 13355938164705535475786)) (node (node (lf 2617548835) (lf 3539303) (lf 2617548835) (lf 2617548835)) (node (lf 103366643761306) (lf 138552827412566) (lf 103366643761306) (lf 103366643761306)) (lf 132506252353741) (lf 140203773485263)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057856721) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 3449251) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187741) (lf 136354743648356) (lf 106115557187741) (lf 106115557187741)) (lf 48934106488855)) (node (node (lf 1695919) (lf 141304358969537) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 12885426183) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568176) (lf 123709890977997)) (node (node (lf 18143619768329) (lf 3424547) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849709) (lf 117657945423896) (lf 132503030849709) (lf 132503030849709)) (lf 56630687948871) (lf 7181492323)) (node (node (lf 14832607389) (lf 3162443) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023593) (lf 131953878499386) (lf 66524816023593) (lf 66524816023593)) (lf 14832738507) (lf 68727060930661))) (node (node (node (lf 1220741) (lf 2072825) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 3539327) (lf 56628540137507) (lf 56628540137507)) (node (lf 1564735) (lf 139654620758136) (lf 1564735) (lf 1564735)) (lf 66526426882073)) (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 15704580202) (lf 4094009381) (lf 4094009381)) (lf 141300197728433) (lf 9298167940976811344028)) (node (node (lf 101715094446217) (lf 3244331) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840787) (lf 117659019165736) (lf 3959840787) (lf 3959840787)) (lf 12101460469257547055112) (lf 128108474179749)) (node (node (lf 1302683) (lf 3490135) (lf 1302683) (lf 1302683)) (node (lf 136902151184565) (lf 14228717640) (lf 136902151184565) (lf 136902151184565)) (lf 14027448523) (lf 139104396091597))) (node (node (node (lf 6198790635083801870468) (lf 8120893496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920688686960707141640) (lf 1736709) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 96111964126363120197550110) (lf 136903762043033)) (node (node (lf 117108525703317) (lf 3195149) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 12215001142) (lf 3288719399) (lf 3288719399)) (lf 6644392003) (lf 17114554575)) (node (node (lf 102815008792731) (lf 3424567) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638441930791) (lf 119858847760436) (lf 34638441930791) (lf 34638441930791)) (lf 8560262138234951729288) (lf 136905372803241)) (node (node (lf 106113677910169) (lf 3309923) (lf 106113677910169) (lf 106113677910169)) (node (lf 32439015923739) (lf 15705210986) (lf 32439015923739) (lf 32439015923739)) (lf 62128917192781) (lf 61030076833871))) (node (node (node (lf 253969) (lf 16980484285) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 16912449541) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866527) (lf 1558296054712582170)) (node (node (lf 118207768879251) (lf 3211543) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 1187942) (lf 16040452263) (lf 16040452263)) (lf 125907840311491) (lf 12986944727638820388896)) (node (node (lf 6241361947) (lf 3408193) (lf 6241361947) (lf 6241361947)) (node (lf 31339772813353) (lf 125356540198966) (lf 31339772813353) (lf 31339772813353)) (lf 981897982156300482) (lf 131407411765419)) (node (node (lf 3422871587) (lf 3309933) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311931) (lf 14630568026) (lf 68723839311931) (lf 68723839311931)) (lf 6107619411) (lf 1080995317913600174)))) (node (node (node (node (lf 1204359) (lf 141303419314385) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 3391869) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021037) (lf 16107044966) (lf 139100906021037) (lf 139100906021037)) (lf 12617969311018801217558)) (node (node (lf 401425) (lf 141304224751809) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 1736711) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421881) (lf 139103053766869)) (node (node (lf 48932092846101) (lf 3309861) (lf 48932092846101) (lf 48932092846101)) (node (lf 106114751766697) (lf 10201382936) (lf 106114751766697) (lf 106114751766697)) (lf 118210990497987) (lf 7181459491)) (node (node (lf 2214846487) (lf 3342667) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719541) (lf 109964048269376) (lf 106115288719541) (lf 106115288719541)) (lf 15906513101) (lf 68726792429645))) (node (node (node (lf 73735) (lf 2072805) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 10201636888) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956091) (lf 66526426767385)) (node (node (lf 10403111059) (lf 3260675) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 16644104312) (lf 11611234469) (lf 11611234469)) (lf 7121298999747529801888) (lf 15101288663)) (node (node (lf 7969822190145161576596) (lf 3211569) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834789) (lf 11275124776) (lf 33538661834789) (lf 33538661834789)) (lf 110514274869385) (lf 61029808365607)) (node (node (lf 1318945) (lf 3359067) (lf 1318945) (lf 1318945)) (node (lf 136902151184553) (lf 125357748158536) (lf 136902151184553) (lf 136902151184553)) (lf 13893198023) (lf 8855504637150434525356))) (node (node (node (lf 368657) (lf 16711884985) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 15033171973) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405487) (lf 136903762026697)) (node (node (lf 7822230218758660702340) (lf 3326221) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243499) (lf 13422362641) (lf 4228243499) (lf 4228243499)) (lf 111063963566275) (lf 1144037465285902542)) (node (node (lf 120409073885339) (lf 3178809) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437260579666835947542) (lf 128654940913716) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 58829979623499) (lf 1117024664621449384)) (node (node (lf 123705863938201) (lf 3424613) (lf 123705863938201) (lf 123705863938201)) (node (lf 105016045559979) (lf 17047388286) (lf 105016045559979) (lf 105016045559979)) (lf 101553901350691461298487312) (lf 69826438291535))) (node (node (node (lf 385055) (lf 210015244632126) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 1105937) (lf 1400875) (lf 1400875)) (lf 9371810785588751548590) (lf 14698504347)) (node (node (lf 100615985488019) (lf 3490073) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695688745) (lf 16644186232) (lf 62125695688745) (lf 62125695688745)) (lf 125908377215173) (lf 15101304993)) (node (node (lf 6241361941) (lf 3178821) (lf 6241361941) (lf 6241361941)) (node (lf 35737953558553) (lf 136351656640566) (lf 35737953558553) (lf 35737953558553)) (lf 5436448843) (lf 1071986469458493610)) (node (node (lf 11208532131) (lf 3375473) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860077) (lf 138553095848026) (lf 68723570860077) (lf 68723570860077)) (lf 6107586579) (lf 1974385)))) (node (node (node (node (lf 1597587) (lf 8892402629997261095088) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 3506557) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472877) (lf 131957099724906) (lf 139101174472877) (lf 139101174472877)) (lf 14430036119)) (node (node (lf 1450129) (lf 141303956250849) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 14630469639) (lf 1417261) (lf 1417261)) (lf 106115691389105) (lf 123709890928845)) (node (node (lf 84122774184073) (lf 3326247) (lf 84122774184073) (lf 84122774184073)) (node (lf 7084346957107568115856) (lf 138548666662936) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 963883583311200390) (lf 59930162274341)) (node (node (lf 4228112407) (lf 3342673) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719529) (lf 123158187999296) (lf 106115288719529) (lf 106115288719529)) (lf 8707854109071898132676) (lf 139104396091627))) (node (node (node (lf 1122439) (lf 1876149) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 12080685108) (lf 783718705347707014) (lf 783718705347707014)) (lf 69823350956079) (lf 119311441764553)) (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685025453) (lf 17046757502) (lf 12685025453) (lf 12685025453)) (lf 9445602264933327044768) (lf 15101255887)) (node (node (lf 1269787) (lf 3375413) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782356) (lf 138549740404776) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128107132035269) (lf 13208364209366475784230)) (node (node (lf 53330676293663) (lf 3318163) (lf 53330676293663) (lf 53330676293663)) (node (lf 9150449853405433594024) (lf 136352864600136) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 16040714439) (lf 62129856929895))) (node (node (node (lf 630829) (lf 68726792364093) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 835589) (lf 128105521160359) (lf 128105521160359)) (lf 106115691372703) (lf 136904298930329)) (node (node (lf 30238650343447) (lf 3260687) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702699) (lf 14362001425) (lf 11879702699) (lf 11879702699)) (lf 55530505150531) (lf 1144037465017401502)) (node (node (lf 120409073868947) (lf 3391803) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 139650057355316) (lf 105015642742935) (lf 105015642742935)) (lf 12175328513094859710530) (lf 1925227)) (node (node (lf 8264866511433774596240) (lf 3408231) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 855787295844155546) (lf 14362132566) (lf 855787295844155546) (lf 855787295844155546)) (lf 132505178595529) (lf 132507192090831))) (node (node (node (lf 1302673) (lf 17249067247) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 11274616839) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371806279240076607646) (lf 68725987057755)) (node (node (lf 7895918115861830975622) (lf 3277083) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446957) (lf 17046839422) (lf 62126769446957) (lf 62126769446957)) (lf 8412670172896167501956) (lf 17248821409)) (node (node (lf 10537361557) (lf 3342661) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136281) (lf 109963645616186) (lf 66524279136281) (lf 66524279136281)) (lf 5436448837) (lf 62129722712165)) (node (node (lf 1351717) (lf 3482023) (lf 1351717) (lf 1351717)) (node (lf 68723839311925) (lf 128657893703776) (lf 68723839311925) (lf 68723839311925)) (lf 14564368533) (lf 1657386792661942320))))) (node (node (node (node (node (lf 286739) (lf 132507192074449) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 3506547) (lf 55528894308389) (lf 55528894308389)) (node (lf 95509714830349899919622172) (lf 15301656676) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 990910679573102740)) (node (node (lf 1695879) (lf 141304359002305) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 12214919222) (lf 129204361732267) (lf 129204361732267)) (lf 35738222010417) (lf 68725987057693)) (node (node (lf 18143619768341) (lf 3277089) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494649641645356941328) (lf 105563317338136) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 56630151028807) (lf 7181475939)) (node (node (lf 14832378013) (lf 3408201) (lf 14832378013) (lf 14832378013)) (node (lf 66524279119913) (lf 125356808634426) (lf 66524279119913) (lf 66524279119913)) (lf 7315628109) (lf 59930565189677))) (node (node (node (lf 303109) (lf 811059) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 3441023) (lf 56628003282983) (lf 56628003282983)) (node (lf 9298023808194401632412) (lf 138554572243056) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332287348761)) (node (node (lf 3422724115) (lf 9482770506747171569856) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 835591) (lf 3288703013) (lf 3288703013)) (lf 106115557171361) (lf 139103053717709)) (node (node (lf 101715094462601) (lf 3522857) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187603) (lf 105564391079976) (lf 3557187603) (lf 3557187603)) (lf 48933703852101) (lf 1603340847750348836)) (node (node (lf 1319071) (lf 3408215) (lf 1319071) (lf 1319071)) (node (lf 136901614297241) (lf 136352327729216) (lf 136901614297241) (lf 136901614297241)) (lf 5302214727) (lf 139104396091621))) (node (node (node (lf 40134926082057) (lf 991288) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 12885991488) (lf 31338833174565) (lf 31338833174565)) (lf 69823216705567) (lf 123709622509721)) (node (node (lf 117108257235091) (lf 3211529) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 12080021521) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570601027) (lf 14698602703)) (node (node (lf 10404224882845128286226) (lf 3522869) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148056213) (lf 109963242962996) (lf 12148056213) (lf 12148056213)) (lf 8560262142083443769540) (lf 136904835899561)) (node (node (lf 87045020344130017658339344) (lf 3490145) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638710399019) (lf 15034122336) (lf 34638710399019) (lf 34638710399019)) (lf 62128917192783) (lf 69826572574799))) (node (node (node (lf 1679517) (lf 1711436585126035516) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 16107217008) (lf 101716705222793) (lf 101716705222793)) (lf 105015911309471) (lf 51133398278171)) (node (node (lf 84022336846697872777953286) (lf 3227925) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 15301640209) (lf 12819226795) (lf 12819226795)) (lf 117111478853827) (lf 1585320401323098144)) (node (node (lf 2214830107) (lf 3277119) (lf 2214830107) (lf 2214830107)) (node (lf 104465886920854) (lf 117659958689846) (lf 104465886920854) (lf 104465886920854)) (lf 129206509461699) (lf 13355938164705535475754)) (node (node (lf 2885984291) (lf 3359083) (lf 2885984291) (lf 2885984291)) (node (lf 104466155389082) (lf 139652339056726) (lf 104466155389082) (lf 104466155389082)) (lf 132506252353737) (lf 140203773485231)))) (node (node (node (node (lf 1204357) (lf 132507057856689) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 3187075) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472891) (lf 138553766936676) (lf 139101174472891) (lf 139101174472891)) (lf 47834326425623)) (node (node (lf 927837191354318982) (lf 141304358904033) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 12886007872) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779568160) (lf 139103322218715)) (node (node (lf 48932092846103) (lf 3522851) (lf 48932092846103) (lf 48932092846103)) (node (lf 106114751783081) (lf 119856968712216) (lf 106114751783081) (lf 106114751783081)) (lf 98530627489893313900199942) (lf 6913024067)) (node (node (lf 8117414157133615939732) (lf 3195211) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023577) (lf 136351925076026) (lf 66524816023577) (lf 66524816023577)) (lf 15906480331) (lf 62129722662989))) (node (node (node (lf 1351813) (lf 2040037) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 1089543) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356244535) (lf 139654889193596) (lf 35738356244535) (lf 35738356244535)) (lf 66526963769417)) (node (node (lf 5570256915) (lf 3195139) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 16107044871) (lf 7315234853) (lf 7315234853)) (lf 141300197728417) (lf 9298167940976811278492)) (node (node (lf 101715631349897) (lf 3309867) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 119858042454056) (lf 1482805) (lf 1482805)) (lf 12101460473106039095304) (lf 15906676933)) (node (node (lf 12819095703) (lf 3178841) (lf 12819095703) (lf 12819095703)) (node (lf 101716973658265) (lf 117661166649416) (lf 101716973658265) (lf 101716973658265)) (lf 14027448519) (lf 139104396091565))) (node (node (node (lf 7379382255801213173892) (lf 17249018089) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724715757726105608) (lf 1736837) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 96114251527134608856825886) (lf 123709622493385)) (node (node (lf 117110136316053) (lf 3244301) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 12482723857) (lf 4228259887) (lf 4228259887)) (lf 13356277955) (lf 17114554527)) (node (node (lf 120407194837147) (lf 3473719) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638441930775) (lf 123157382692916) (lf 34638441930775) (lf 34638441930775)) (lf 8560262142083443769480) (lf 132506789159081)) (node (node (lf 123705863954585) (lf 3342691) (lf 123705863954585) (lf 123705863954585)) (node (lf 11584834534455804051498) (lf 16107864176) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 62128917192777) (lf 61030076833839))) (node (node (node (lf 385041) (lf 1153060608667254972) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 16912523388) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833775) (lf 1558295504352788506)) (node (node (lf 100615985504407) (lf 3227927) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 16107044881) (lf 16040583343) (lf 16040583343)) (lf 125908377182403) (lf 15101305049)) (node (node (lf 2214830101) (lf 3440961) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813337) (lf 12214648886) (lf 31339772813337) (lf 31339772813337)) (lf 1053955576194228418) (lf 130857723322570)) (node (node (lf 6644097059) (lf 3342701) (lf 6644097059) (lf 6644097059)) (node (lf 33539064504365) (lf 128657491050586) (lf 33539064504365) (lf 33539064504365)) (lf 5839151171) (lf 9372026984762365821102)))) (node (node (node (node (lf 1335431) (lf 141303419314353) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 3416479) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021021) (lf 16643981414) (lf 139100906021021) (lf 139100906021021)) (lf 1540279456911376406)) (node (node (lf 663569) (lf 141304224686305) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 1736839) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421873) (lf 121510733455517)) (node (node (lf 84628054252196339615170568) (lf 3211559) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030833321) (lf 128653061865496) (lf 132503030833321) (lf 132503030833321)) (lf 118211393167559) (lf 106993846205060452603936802)) (node (node (lf 4228128799) (lf 3178833) (lf 4228128799) (lf 4228128799)) (node (lf 101717107974313) (lf 14228652096) (lf 101717107974313) (lf 101717107974313)) (lf 14832738501) (lf 68726792429613))) (node (node (node (lf 188423) (lf 2072789) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 11274616837) (lf 100616656707747) (lf 100616656707747)) (lf 35738356211759) (lf 12691900403601495359512)) (node (node (lf 84672462880915) (lf 3293443) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992683) (lf 16912449543) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595545776) (lf 15101288655)) (node (node (lf 7969822186296669536392) (lf 3244337) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834773) (lf 128654135607336) (lf 33538661834773) (lf 33538661834773)) (lf 119311039013063) (lf 1612349146651181126)) (node (node (lf 53328528793629) (lf 3391835) (lf 53328528793629) (lf 53328528793629)) (node (lf 136902151184537) (lf 13422608456) (lf 136902151184537) (lf 136902151184537)) (lf 1695947) (lf 9298226494919463764140))) (node (node (node (lf 630801) (lf 141303956185273) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 15033475168) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405471) (lf 119311307448473)) (node (node (lf 7822230220957683957892) (lf 3162383) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243495) (lf 13422960712) (lf 4228243495) (lf 4228243495)) (lf 1613893) (lf 1008926177661403294)) (node (node (lf 102815008776339) (lf 3211577) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437233557518980268054) (lf 131953475846196) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 58829979639883) (lf 1080992018976014504)) (node (node (lf 123708011454621) (lf 3457381) (lf 123708011454621) (lf 123708011454621)) (node (lf 105016045559963) (lf 119861129461846) (lf 105016045559963) (lf 105016045559963)) (lf 114912858317001) (lf 69826438291503))) (node (node (node (lf 647199) (lf 25636626494) (lf 647199) (lf 647199)) (node (lf 58827026554915) (lf 1187975) (lf 58827026554915) (lf 58827026554915)) (lf 9371810785588751548574) (lf 120960977551514)) (node (node (lf 118209782145171) (lf 3162395) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446959) (lf 16912449553) (lf 62126769446959) (lf 62126769446959)) (lf 8412634141899923931268) (lf 15101272273)) (node (node (lf 6241624093) (lf 3195205) (lf 6241624093) (lf 6241624093)) (node (lf 66524816023607) (lf 138550679928886) (lf 66524816023607) (lf 66524816023607)) (lf 5167996997) (lf 129758144315562)) (node (node (lf 11476967587) (lf 3408241) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860061) (lf 139652607492186) (lf 68723570860061) (lf 68723570860061)) (lf 12470404365078690807826) (lf 62129856716849)))) (node (node (node (node (lf 1597603) (lf 9445818464107209818288) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 3539325) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139101174472861) (lf 136355146301546) (lf 139101174472861) (lf 139101174472861)) (lf 118761685827734)) (node (node (lf 1712273) (lf 141303956250817) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 15033171975) (lf 3288703019) (lf 3288703019)) (lf 106115691389089) (lf 139103322218709)) (node (node (lf 101715094462613) (lf 3375401) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855234388183685070992) (lf 139648178307096) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1646665) (lf 1603340847750594628)) (node (node (lf 10551816850933027127318) (lf 3162451) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 106115288719513) (lf 125357211287616) (lf 106115288719513) (lf 106115288719513)) (lf 1695823) (lf 132507057873101))) (node (node (node (lf 1237127) (lf 1745077) (lf 1237127) (lf 1237127)) (node (lf 819750800968704134) (lf 12214255621) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823350956063) (lf 136903762043093)) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 10200743953) (lf 15906250925) (lf 15906250925)) (lf 9445602263833815416992) (lf 17114603735)) (node (node (lf 50029859676187) (lf 3391797) (lf 50029859676187) (lf 50029859676187)) (node (lf 11363446580124630417428) (lf 139649252048936) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 114912455598217) (lf 136905372803301)) (node (node (lf 35736342732825) (lf 3375457) (lf 35736342732825) (lf 35736342732825)) (node (lf 9150449853405433594008) (lf 138551887888456) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1958095) (lf 69826572574827))) (node (node (node (lf 9887797121271134814212) (lf 208915598770268) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402121) (lf 1089638) (lf 128104447402121) (lf 128104447402121)) (lf 140200686117047) (lf 136903761928345)) (node (node (lf 47830836387863) (lf 3293455) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 14362484822) (lf 11879702695) (lf 11879702695)) (lf 55530505183301) (lf 1144034166482518174)) (node (node (lf 837756402579759250) (lf 3440955) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104465954168998) (lf 102266795671606) (lf 104465954168998) (lf 104465954168998)) (lf 129206509478091) (lf 59930565173323)) (node (node (lf 8265006124671624773776) (lf 3424615) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 104466222637226) (lf 128657222615126) (lf 104466222637226) (lf 104466222637226)) (lf 132506252353743) (lf 132507192090799))) (node (node (node (lf 1433745) (lf 17249067199) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 11275395112) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1581121) (lf 53332555816989)) (node (node (lf 7896026202252887867526) (lf 3522845) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62126769446953) (lf 92369177608216) (lf 62126769446953) (lf 62126769446953)) (lf 1630279) (lf 123709890896033)) (node (node (lf 12684861595) (lf 3162439) (lf 12684861595) (lf 12684861595)) (node (lf 35737953542185) (lf 14228602938) (lf 35737953542185) (lf 35737953542185)) (lf 6241787981) (lf 68727060930667)) (node (node (lf 29139809902627) (lf 3359091) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311917) (lf 131956428636256) (lf 68723839311917) (lf 68723839311917)) (lf 14832804037) (lf 1657386792527724592))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c6fcc83115e937de4318207143e37d64a3833a9be7288c4fa469f8d3e2b3456d8de1908e374e04d809906d20dc41be8ac9158219046e0c0cf02751a7e6f08afd0d3e2be456d867918ce2bd46e983691bc62b4c6f98dc1108937ce04e809b097a12fc21683e910ee37c669788629ba7319c6e94def90be37b669788729b8318846338af51bc21a7c37988a715ca37043198ac09bd71b9c4318de999a6270234fcadb010201f434a869f0db5379e3de870d0e6d3796190833a9b4b13fc6d24de3813602641b48377071e2b3456080f30c8204e26f0c06100c61afc3648d6d0d5d377e0798d4e9b6318cc6d84ddd840e327a6edc7bb10e522fe4ef88bf1bb3289c4394dd78fe21dba6eac77b0e3d374e4238af49ba308a439c4dcf8b9e1b926e6c22910561ce4666cccd1401372e1a98dc9944e371e506894c9b8b289c6e1ca0d13bd370604d80991b7f03cc1cf81389b7b026c04c836907122b046ddc0f3027136e61f583d09b6f36041a98a01142e252a4ffc321118b23144ff882a9b6b269c50b8a009b67026c04c8369071e04e45604db1871e21226d7c3e910c536b610383429b57081c65b49a5934a23144df86e694ef026c04c807d14ee03f40818399027536a607086129b4f0bfc3fd4da58f761cda6d1c7070e41368621a887692e328b424788c3918625c26cfc9d10e4136763e587369b371efc4394d99943222fc4ea87209b2f312c6c14245848a1fea625cc4b13a936562e787fe9b271f2c39c4d91872a12fa6c7c4df0e3d36362f788ac9b171e0c4324d8981c2361e21783549b0b08a439d4d838f0621826c0c329105535fe3838d7d8efa1c7a6bdc00d122e22be50888ae98df31bc03d4d79855a0a9c2494d7781c20d5a6bac32106a9358604e809b07060dc46b08ad29ae702fc19e4d7187d6123a6b7c38306460fac19d4d6d906e2b6a465c8cb00bd35ae56d88311ad1314662888cc9ad32bd46b3c6211089319e4188ada915b22b46334d658a1218426b1c78310bd35865668d5f88be12f2626c3fd10c527ce38f8c4d13a91f6603d87d911be26f44f9498d941e2632212c4d10b1613ea211c42500ca108a6aec705182d356e4318a13118a288462d47af8bca1eba661c41f198535661ce835e9aaf165c27d4c798d3631e26aac7e10bba20826a9c3b31aa3076409c4d4f8c82187a6a6c6291089352e31788449a930c6c25b4d47870621226a2c6251089350e312884a9a830dc44254d3f86d2211a69ec82305c6206269dc23504dd34e628b861e9a6f08dc1b1498b93fa262a69ac44310ed34ce4e887c1118a288443d4d3190be34be65e8a129a5b10ec43b4d2b995a1842694ca0d1351349e51189a49a4b32844e8444d80f61134691c8dd13e2259a690c70d1a3f142439b4cc987122122087ccd514d2043c42248e18752332245dc07b1176238268ec3f307a1346e68688729a33276c51189849a2f17b43354d15899e146a689c15d07cd1ea63d4806a9a230ba41ef410f99aa29a40878846924f230c4934d0f8faa21ca491ca0d1245343665e89d09a17341443149499292231448f824e9a1300a40138cb68f5f1ea441147ad8f5a1eba683c45f1995341662589409a071f04680c7050e6d33fe382873a99fb1c143e0873899f71e0c3924cf988a60d8267bc46907c133d665e89be99e70bac0474cf18b4a21ca4b1c963080d24fe50b893e99df285c4e947af8f5e01aa676c9c911e933ae655887492d72524511896a91ef283c47b48f9942223e2674c78d193d339e670893c99cb103c1f04ce38f8e21ca670c8c5144221da66fc31b097933761d2836099b733545344cd9944223144fa87fa924b0fb443148c19182249266bc82b127a288c4ff4cd590622932669ca17142922f633e88bd142a218a668cc611279333e22c8c5c999b22f44ee4ccb872a0d82664c31b097d331e1d28362928f230c4a34cc5876a0c6c1384cc3883a01aa660ccbd130932fe4eb8942997b288c5104cbb8cfa218a65cc5070e6d32de38287229233282c48c4cb5879e256e462895a9967009c012833e99631d04657c4f50aa132b64d48cab941a289a4c1ca0b130532a6386882a994f13fc39b4ca58c7a187a651c32307e60cea650ca2313b5327e3828720993b1e443c9805e99370c845108a27118a22fc49e896b129a0cf4247810706a93266165827c992f26345078974992b0a543bc4c938e0e1df43b34c918e0e1e0c3b24c8f8e0e1e0c62b8765191b284c4f3ca2313cd322e11181fa991311b4235808e990f03940718c54990b253c641c9fd13c1275e46089d6990303841aa4c7f84520d4a63ec88107c131ee36786cd011d31e634c806a98ef1dc43bc82c50b1e01aa63ac64b0c3d31ce0fe81fa98e31f9c3f2808e98df2364636c05f116322c44664c6b8f7a2fea634c7bd0e71319e455800c98cb15ac3bb4c63801a017c4558a0f11953186511894898bf1e943d1806a98bb10241f04c5b888621d262cc78d18af0ff44304c55845a08bc629c00d00f622bc50888d898a322c4627c8d900f5313642f8c4b917e2862624c377108d311e268876e988b0e8c09c4c4381e6187a620c38316c130fe5b08c3d871a2c8a61dcc3b17b218bc5d74c3b8c4a18a45d94c3996c618a45b34c37986a2d841c18b40986b0dc41bb8b4498672f6c3128bf898632f445e18625178d) (q (ReplayFast.packedGroup 6 0x192c02580ed1cc62f3c18d874f04e609c40fe822303ea0084120851505ca0bb42a6854f09ae109440887230ee627445e68a230f96276c39c4e6397923a3c71a8b651d122f447318e9b97a63a6641c8e969cc72f545e1864b0f1a398a74bcb491d2b0dc44234e8f9c6a2d947448bd117863a3c749cb0b1d230df44234e8f9c6a2d9407880ed108e0dc45a48c5d1d171b2474581d302c13a36179822304d13a2e71a8b65152e2b6c368808f061e1ece3d988469d132f0c28f8a4d152a1d4432488591d0f227c4468895179e2f545e9897f8f821e3443987c10e0a289c5148e85141a27f44ba89d513be27ec507871f1a061fe44bf84c30b46143a731c7c1009621cc3e08705144e28a450689fd13aa277c4fd871f1a061fe426b84ff1cc53a163e08705144e28a450689fd13aa277c4fd871f1a061fe42be84c309c13a0e0d0817b03b939ee02581d90cb604e2739cbd117861884618862d1616012c6a949d38e0a1f045e88bc30c4230c4314862d11362eb45858bd300961e344e98d0309fe21cc5138a29141a27f44ea89fb0e3e1fe4736c4d71cc717042a449d393ba276c50b8a2313a627d439087fb03fa0bcc1344e359d0a39b45e1839d19f239ec5e88adb152e0d7c11c8e7317aa38d45e582370446036c5278e631d0620bc7438bcf0e9a0c6c42c84b7024a20cc0c2840b03ba087c32c804f04e53a1e741839d19f2036c1af8223179639ec5e88adb152e08e47398bd51c6a39b45e18e631d0a2f2467e89dd142e28547438859024a20b407e8bd3016a1e341f083e910c13a1e5e4839d06be096c25b83e9081e2f4c3c688609d0b0e7467c81a31d0739b45e1839d19f239ec5e88adb152e0d7c11c8e7317aa38d45e5822301b6398c25e84b905e60c6c1f48bcf081e1f045e9882f17923a063c68e6a9cc7227c7318bcf144e1f0450689a913be184c41287389cdb2a5c56d839d19f20d7c1118bcb1cf62f4411c8e7317aa186c7364e7f8ff237ce6f989da9cdb39fc42c889f105e39b273fc7470e9a39b65e48bcf1cbb1f0445f8cfc9c6b0e741af8bcb046e08e411186211c6a2f0c73c8b0b1cba2eb43118bc71142076442c825b097939761ce8e35178639e45858621152e2b6c52787511cda21645e4889f0e0a398c5e78a270f82397273cc6210c4e18ac5e38bad114239de3a888589ce722347394e358c420e7454b8adb149e03cc07c80f71cf22c2c047802117aa146435e85b1178e18c45d687511cee21642a3889f112a20bc26b8bcf17a62f243e0878d1c6939ee1ce835f046e08e467c8a9715b6293c42188450c4239ec5e18c310c5218b45d68b0b01d6012c72781d9004204ec04785130bb6153c12d84b51cfb102420680d69cf72a5c56d80f301f22c2c04786330d7a2f1a73cc0f90da2023a73bc7050e1a2f245e684e91ceb159c26a4e73910616fc0d8808e9ce317b45e24e6f9146179c4104e6d873a03ac0258e4f0042023c28984e90a9939ae3fd8e6990c2344666989f699130f9c1ef817f18ed1ece1b483711692102425a47ab8fda322468847a98f561ea23d8c7b100d21eca733c38306e22e5c2298b649ccb1c84393870909c1398e44f888d179e2f54730c8731cbf1f045e54e5d941a277c39c4e5b8652110c1e84477886a2d8223ac477011211d272cca1913861a1c43181710dcd395e225887699d7209c4f088748d5333ac4ef46a78d521a9c03546a58d461a940354e558dd6168c308449b8952126c1af442180ce01a42104e53836611e2728c5cf0f7a1dfc3fc4e4f88ba03bc1b04e4d97160fb45d14e4b8b2a17a26b5c7e31ad6023a724c373065210bc1a94e47940220aa722c5230a421b92679c04119e5390e3f1846b1105390618887e3104138fe191832116bd38d671a87389c7b1b4c0474cbf840e32fc6ee4e3b956a023a6dac7050e0e304a6c0cd811b6a36a2666c5091056333439b48d7941e235a65fccbf067538e6268856e9c6f1cdc71acd250e3d38ce4158db50c2138c603d80e711ba27c44784e2f86460cea716c46906cd1d1609c813b0162040a32ac6550e8938ae50689d491e7283447949e193c228a2711c43b064231341b58e229c5328644c4ca0d1311389e41d8ae89c4b1c343e58dd09c472864710cdc706a9254e4b989529c3f289c43a4e1d907e2b6a70dc0b507c126ae64189aa9c331c143e08cab905621cc6558a029b9f188c6e74e17917e340a53bc8a3113a2b4c57a83831bc629da6e9c7bb0edd36f66e98dbd159932be31a884c8e8b1d1404f8099195d385651487fd1c2727f44fd4e118a12173c2954a7794ee2b22707c5091a0138361aa8c8706a5236e46d807a9c171424704c611135627864fe89e10e6d381e3dd881e9bf7110c19488771b920d524e3c9c9138d36ce3bf885e991b32343b346ef89ce1d4a34fc78d0e3d018656d8df90d3e2b7c56d806115a61bbc422809b013218843168ac1019e0eac09d46ef8dde2b226b0c3f310c51bbe34f8adf1bf6211c1b48d610de63514572406180c22b24031c383108d018634f8adf1bf62b6c03086b915ca18946a58db110922b5c560865714ed01866b6869f15b6018c03086af0dde211c53bc377071e36cc5668ac101d6033c53b4e059b5e0f82701c849071e2b02700cd27137d37fe316884a9bfb07e414c4dfb8d3e2b6c040807d0dba1a2c36f469f95b6) (ReplayFast.packedGroup 6 0x2884423887506e20d345a4883d13a62f2275fcbd311361eaa469c05f137a234a75ec5ed0c211ece5b28ebd095e1eca75ec6fd0969276e2938bd101fe2eb444987ab9a962f1a3a2c77f10c1198633e8bc48a4f03fc56d8a4f076a1eac762882d17a6276c2938bd50e8a2f3c18d84b7097a0fa4206840b00d60c6c6b583b5152e2b6c417885917923af45128a17142a21846c1877b179a208c3ef87dd0e02023c0e686609d7b376c6b54eb98e02208a6b5c81b0b2a20824a6c83d16911d165278adb076a3b144168bd30a4e2f544ed8e3516ca1eac5e180ff175a2a5c4178859179220cc3c68b49064235ac75c8bc70cba2c2c02780e106de25341f48e6b05e61d124a6c4b707be0bcc18a87fb1d3227e44a6826e9d73173c75e4d6b9d72149e4ed8ec50f562f0c1da80ff175a2a5c441882f10b216fc5e48527179e0c6c6b58ea3834e12f2293c5271795276e1da8ec5105a2f4c3d58bc301fe2eb43a3874d17922f2c5e785090a4e2f5468189dd13b6285c5118a1513ea3a8a293c5090e0a20b45e9878d11061eec71b873713b6288c4fa87f90a12173c2938bc71c121ae47384eb38f1a3b02638ccd3134d1eae1da80ff152e2b6c5278ec5105e1eac5e7874d0636216425b84bd0c8a1934419840b1d06013c1f38e9904e51eae54b8adb01fe2eb47598ec50f562f541da882d17a620bc5e4878d17961c146388bc71d863afc1f4886114323b1e50689d513be1c7c2908d029d7f12dc25c830f03a21af40474c718b9e3afa3d5c7f51d8a3acc07f8bad152e2b6c44186bf0da61b445e38c71105a173c5e687ab17a61dfc1f48e699cd21fe2762ceb301fe223444f889511422f545e78bd3178e2eb42e78ec39d7e3b064178bc89d7f1e3475ec7f91d7727d45118a2110e53ace1da8adb149e1eec7598ebb179e1d3418d881b096e2084206840b0b2a01aa75dc7bb11063ae672f8bd49d67223444f8bd51cbe2f3a748c705179139f64238bd092f7130c4bd4e798c662112457c8af001925ee3fd87f9060215f449c84e1137a25ea739c633109503fe07f83b518f734fc5e849518cfa36ca458c30100be22c449a4773941625e2259c29307bd03fe71a8b6501fe20f45a484b316160dbc3b9882f12a126a61f483de92ef1f0443948f5942225da07fcbc90ee612cc58588f501fe2c2c5e8862d1d4103fe18d8bcf061e0bcc71a8b650ee6038407f8a9715b639e44168bd30f1a39cc5ea88830f7631ec3fd8bc513f217b450689a90c2539ce18d8bcf05e6397c73948f59c6a2d943b984b3161603fc25b840916920dbc47a89519bfe2f4247ace3516ca2c2c25b840916920dbc19084bd036a102c1f480e115b6293c3a88eb310b21d1432c80451d0604641f388f51d32272413589511d2112ce07f87730c123ad473e84b29d6f1df45e64ea1908a2f4273ec0ff1d6a012c3b98a4f1d42196c0ec813b1cfa12e275ac7511d63197c42c4ea78ea23a967498bd09d3b02cc0be80d69d3307dc10f4e8983f20f7a739ccd910e5386e025865f0271334633e885e8e8b0c84139827103fa088c19d8cd106ad03fe3a280ff0ee6182441784b28e8b03fc3b986090e8a12ca4e9ccfd17951d165e48e3516ca147c121888d113e2f545e78eb1179512ce5e88e73108903fe71a8b651d4a03fa1eecd2f10c103fe74e830f095a2a5c3b986091c6a386c08181a901fe0c6c5e784b317921d1474c8bd5179638d454b89d3048207e41ee47458096197c74487449d3b3a745ea8ea7179539f60588e7c929b2834111894d06ad3ace5278e7910662c2c025827304e207d410f82c11d5b0ad41ef4ea78ee63a9c5e7889f11463a82753cbc91c6a2d943b9851f04863ac45e88ea11d4e3ab2758c7c108fe2b64526889517a61e344398a27144a28a47428a0d142e27f44bc89d513be28544fd8a0b193e33f443087fb126e08bc15683009d3b1dcc4468e9d17a1274e5e8860913a62112757c78d17a53a6674c8bd09d5b2c2c755c62d10893a9e71a8b6503b21eca750cbd10c123a4a74ec6091d33224c749cc3110891dce3b98bca9d23088c1ab47739c6a2d9475287729d1720d45e94d23845a1c4439c497f907a3a5a227c7c30f8a01ec691844e8ee738d45b28bc30ee62c2c4bf8e871d222f42743c7510c9221624bfc773179238d45b2897f1d262f4273dc7cb10e538f614a83de92ff147c5268a951d0d1dce5e487731786147c527864b009604e40e68e7b1d3a2f4c73b8bd11d4238d45b28bc3152e2b6c4bf8bd50da2211c71e8371061e2d2420484b69cf7192c02581391c6a2a5c25984af1cf61d3c138827303ea090417283de9cf7293c325804b026e04e40c184af1d4e2f4473d8e3516ca3a2c74c88a49d5320e45a44e8b8272073409b8e3516ca211c1b88b4918ba03147454ea79066035c05983e08ee738d45b287731d4b20f45a4882f1d2a2f42744c1a907c11dce71a8b6517923a245e887731d253a8e3e0878d0ff621841798e8f87d212da3b9c77317923a3c5ea8bc30a3e293c078804b1d3a2f4c4bf8ea1979e0c6c3a784b704e609c4204840b1d3f07d410f4e9d8096192c54b8adb149e103c25b84b9061e0c540e9808f00d6145c2eb854909ca355c2cc886e92ff293454a897e8ee738d45b28bc91d122f443b98e929cc738d47498b648ee72f247478bd51c6a1c145e18a97149e))) (q (ReplayFast.packedGroup 6 0x104010403d807a0082019c0330041021e0438020807f00fc010405f92d2017a006c969001924ee4b4893a926325a4498491d92d2247203dc9bd00f522de4de88b691a327c446848b993e222e245ac9f11169264e4f8899291ff282c47f48b3941622ca4d9ca0b1365244e505891291df282c47748e79416239a464ca0b11911c5e5088716931f28444c7492b942224aa472ca1111c9240650789009253283c49448eb941e23aa487ca0d121d237e50688de936b285c72341f3942e07ca4d6ca17136d257650b895c91ab288c46a4973944626d246ec97311b9067e4b9819e82f325cc0bc496192e625824d1c9c9137126864e489ac90572824415499f940e20aa487ca0310552436502882a8e2f272c38b490b939e1c5a484c9cd0e2d17de4d185f69203267c2fb48ff934217da0f9c90b03e5237e48681f291bb243c0f948d5921207ca0cfc901033d05e647f817880f7237c03d48d191ba01ea02fc8d500bd233e467805e9173234402f400d9172003245bc8b7001922d645a800c916722cc0064c9b86de326a227c7c1089d38de3828e36990f00dc6434c5580723152455c027115538863de8d209c370ee475a4d578772386a68ac39f1c9d32a63128d4681d300dc0744305812a0c12181c09506050c1e04a8306838f024c0e341c981260722060c02501810c0604a83008417009c105420d804e0832073c03701cd08c601c8230846700e4119450f8076143a288c03b0a21138601484e089c700a427145d1812e1742024c0230091175604b85d48ba7025c2e94c99856a3a62628c09f1c9528560218d148bd700c46ab451d8086147228dc0430a3513e601884f880a300f402845e9813e17a218fc09f0bd5034601680d081ab00b406a40d3805a034a06bc02d01ad027604e831e863b027418e41db8136076a0f0c09b03c1013601e804c809f00f40274a01853e32620eec09b03b903ee01f80fa81fb00fc07e4101807e040211fc041047d040e01f810281b300b406c4221805e08820efc09b03bd09060208240847b010411e44fb806213ea27bc03109ed13f601884fc843f00bc10f421b805e086a10ec02f04390866017821893fb026c74149fb805a3a72488c58b1c711096018842491571c143878711001a08344558a0f1221277e0e28381091d27560c686b312f701a4215494d809604e2470c5d70a91225650b8a01195103fe4a6889501fe2a5c56d845508ae023c527897b178e27545e8884701fe114c5b28e6706fa2d24585840903b223824eac31b076a20bc3a688590b6620cc32e8659009e09cc13882c31d3d25fe2b4876e92f7253407f8a9715b6115422b808f12f625fa4e9c1d3097d25fe5e886e11d0925ee07f894d0636225454b8adb08aa115c047874d12f316fc2d888208b67206c2d98822929b2f2c5e7889512f22f444bd8bc71a7e2f2c07f8bcf129a2f4c4238e671d51253607f845917aa1f042298b6513a6211c733837d129a2d245858bc9081207643c684bf05e61fea4bdcbcb179e25e45e880ff08a62d9474d80ff08b22f543e0845316ca10b423f824315b2293443a89d3144e28945068a1713aa277c50a884712f625345e44979912a03fc2298b6508b22f542168ad9149a2a541da897f175a3a1c75a875117862c2c42c80e1105a20cc32c8bd316922f1c190897906de38824bfc82f179225fc38280ff08b22f543e0842d10ea289c5148a0d13fa27544ef89fb0e3e340c29087f892ff20b475749799432289c6288874912b03fc2298b65112a2f444bf80ff112a2f4454b8adb08aa115c047897911462f1c742cecb178e2f443a785dd108a188461886330a2e2c2c4cdc04b0a9d25e65e58705112a2f4407f845316ca11645ea842d179e1f044bc8bad1a962f1c44d8bd30f1a21d44e98a271d8e1fe24bccbcb01fe22545e8845316ca147c74d80ff08b22f545e787c10e0a2f442298b65152e2b6c22a8457011e167c2168ad9149a216c3c688a510ea274c3fc8e850dc2289c5128979141a285c50589d5142a266c38f885f0b06174244acbcb01fe114c5b2845917aa10b423f824315b2293444f889511422f3c5e98bc70f8221d45138a251452283450b89fd13aa277c50a89fb12f63b0274bc36f190125ee3e08cfd0e0a1e3464f8d03045e1fe438f8861055a173c4bd4cf599ea1baa4f5c9fd13d5398e025813a929b0dc44a649e986762506506894091b3285c4f448cd82f612e23e8cec50fa201ec46c8a11119a3afc3c5878900bd27d63e58bca8f5706b41f045278bda2f0a07fc52717a203fc5d689f50f5538d63cf87a100d5327614683de98a31f1c3e48c9d1cae314475f47ab8a4e2f4471a8b651d2e3b345e3852717a21eac20484b903b2398a766c52717a203fc765cd4b1759235e46b807a993b395c7628c9c9d93157c3b747b385720a623d5c52717a21ecc5e780ff175a228c3d54ec58d0e3b0e20288629d7f218442f840508061a1402f4e5f85b60b641a94c9d98a23272510c0bf080a0cf23d9c52717a203fc5d687b313eb0ecc5858635075233245a449db82ea0cf23d9c52717a203fc5d687b31d7d274e4fc89f5141a288c4ef8a21108e21d41b8834d169233f441e8bc88f67149c5e88e3516ca1ecc3c6897f92fe2f223d9c9db17aa1fd4293885b114a397c5e88e3516ca1ecc17987fb13f227d45068a2313be) (q (ReplayFast.packedGroup 6 0x3e1a484c07b12123ec639a824a83df23ec47e891911a2343c12581ef04653ebe63688d31172245c49a8c4f13da23f468787c702920c143cc8007040e3e1a7d6c3231e7a0cf445c80a511fa05227d5cbd11f5320ec6064fa5944e257c6b0868507e621847628445088e0c8c43987d11f4a0f4c15288d3117224bc13f8fa7800e002c2fb4fa5888a110c22380af029223ec47e891911fe234445c800b1a1e080c79e82ab0466250c460824a9f43289c4e189051f42313a7d1ca27138623f447b88d112063e8667881c70dd532d679e82a5196a24f27cfcc8312193e763a588589a5734ac6874f9b84fe0f4a2d2c6e710e61b940da85a5097212f446b82bd120610a40b281c69f332d6c7cbc83716913e563858709115d3e4e0fc82969dff111c77f4f91944a21da7c7c3b71a2a03cc1b083630d8e116c00b823c9f1b2eac2178b789b3f23146cf4f8b8ad21de27c4cd0f182d3e1e119824a9f0b0b4416c824a9f0733c43724f818a421baa7bfcba50f822e827bec5cd0dd13dee7848ef90dcd3de632485509eef0a2c3b84f7587d606f42474f739ebe3d9e7b38f1c9ee33c5c6154f6f834e12ea7b6c019002a01027b5c33d02d20f4247cc8f9125609fc1e980a5029114c602385309ed320dc5ea4f67906e2cac7b2cf1717a13d8e3c785cd0ff13d4e10387051bba1f5c7a94f61840e1c9a7afc82d1eb720c45e94f2b945a230c512895d144e2504191843507d63caa7acc5b712213c867908b491e423d6c7ac4f5d870e3cf61918f3c9eb73c5c5954f5997a620b45e84f578bea22ca7aac38d108d3d4e3918c4f0b0a31b27a8c83718313d3e77388469e9b2bac5538c6e9e971c4c7a4c5f313693d1e113822518a517262e486e49e8b305c79a8b349e870bfc2464f41873e3cfe07983609e7b0fbc101833a9e7717d42f9814318a53ce660e85cf17713cde4c688ca9e6b0e1c4244f33978e3cc63118bac9e5f32b44394f2d918628b2795c33d07a2277c2478167014a064c0a480c111ce23ea655c70d0f9632aa794ca2510e53c9e3868c169e4b30243868c069e4730243e58c069e4320c441b8f1f96b63c766158f1716793c6e223844518dd3c663e58c169e2f0e1c4234f15818222d44744f138e0a306a788c0db06c13c3e3e58b529e1b05146314f0b91ce233a784c09701261baa507c2ff141d3c1e3828b529e0b0c8c4da4eef9dde211a778cef1028d3c0e4168bd29e031c442884eff888a38c277ecd351df726d45124ef9838e22e44834ef78e0a2f2a4c8c8b313213bb63848eec9deb240c0e34ef3886a339c5084ef191f2313a777c38716913bb63858c529dd717b43094ee990923b9e773838d07062c82773cb27070e2d12772c8471dc73b8c1bd838716813b8e5908371164528461f58a109dc30ca41a94edf850e1dd276ecc010cfa2fca76dc6d10da6006276cc5b10b76153a76bc42f07da123276ac29519113b4e5988ed18c4a2cb2767c5cd0b8e31ba766cb8b174610bc1e84ecb81c2185a763cec716460e445814ec786fa0dec57f4ebf96e21e0c5b64eb5980a19f45fb4eaf834e0772754c2e905da07ea67dcc0d183e36d467d4e9f852a38d43b84e9d9c6a1dba74dc08d0b6e1de415c82969d3316ec2db84d49d0b010c01f861e820306c40804e83838a1ba2733c5bb0a39364e3868d92957311dc55c4e4f886a110c5b0447790ee34d423b4c6b98d6392e61187831821391e69a8b731b362dc271ccc231852306c672c7bd0ec932660d6815e98d7308c5588c10957b36d43c1871e95732dec6968b5e956b27344db8ab18e0e1c7a541ca83183a1e0c6054aad8b7e1fc436cc0890db91b5636c808b0da92aa604380830db92a96402880b0edd2a860d880fc95372a6c550862f0c6a2c42550cbb30c662c2254dcc01163618c45de4a9789e21522549c4e70a91297e5338a5e951f06c40814a8b98d62ff2543c099009d0e2e1c58b2306ea2bfa1c5c38b06e62c0a541c77f0f1a302253fca6b15ea01aa53dcb3b171e2d6452b8c0c94eb2fe43198b1294e72fe433e8bea94cf299c5ec862d1621288e0308693144529be07b836094cf18943198b0c94c7280c3128a0c94bf30045f18627163500c601680310c0d296e5a78b4b0c4a2d6252bc3f30f1a28bc525cd0510c1291e033815e8c1f183c1ab4a438ede0ae43dc4a3196ea27c40fc835e843307dc10c4a2f840e328a511c6710d2e0ae40354a17832a235a508c32306fe081c19d42b98ede0ae43bc4219856a0862507c329085e0dcc114835312d61232102c205193d00865338020941b294c5084a0b949e283a504ca471419281e5208a0a940b29bc5044a0394ae281a4f8ca6b1409273e5398a02939b298c4f849cb9496273a4e4ca3d139926f651a89ca9373297c4e449b794b626f24b4ca391371024652189b6811f114c6724051946225a201ec02b007900ce5178032805f00bc64c404f80560142026c02b00990126015804e806b024401a8048803300640474017802e023a00ac015011d0086558802094232a6c0104a0f952e0082506ca8f0041282e543802094132ae40104a0795420082502cab50041280e55e802093e32ab401049cf952600824e6ca830041272e53d802093932aa401049bd954a00824dcca7f004126de545802092d329d40104085810a0082041c0830041010e02180208083) (ReplayFast.packedGroup 6 0x3ede4188bd49f6b2f544238fa3906230b265ac83b182107c60f88b31178e3e3c1c38cb49f1f2f1c4238cb590623002475c689117226ea0f8c6651e4223ac0f88b2b196a3e84562c369158a3b9c771838915fe21143128b2d1e7e1b2c363845b003200547b5c01712d132d651b8ac306460fcc4798877144e28944a08cd312ba38bc19e8d6107a20f3c15081e7014a1a1446788d31172244c49788fd041a05246c1807504fd07c619183f303e232d41c3838510ee289c512894112ba0f441e78cd306460fcc6b08ec510c21a14152883114d22bcc46788e71076303410383411e6302940604ce1802e27c265ac1f111e620c403b48f386460fcc7b541938c66332203bc0770233338450940778cca0c8c1f98d6110c21a1465a811710ee289c5128a2b11e625044ae89c7196638bc19e8a2f07a20f3c63688cb117207fc0528fad133224a4474807500ee06640c980c104fe1dfc08c86331f5504663758119008e174a0f8c66506460fcc56d8a4d15b22a547b28fa306d20db41bf838516ca2e5c5858f8f178621dc5138a25128234a4669895d1ac23b1443083d10d0a33ec46588b9119e23dc47481f10c423cc476088590f1a1d2c5e741f183e203040a48341033207fc30b8613099622ca7b5cec51432284c4a0895b1ed53e8e43b8a271e1725045178ec0996b0c8c65a4e559e160302475c8eb165639547d0c83116753e6e50e89c70dcd172634285c8957b1d7455e4e5588862c8c2168e551f170da41c48aff1ccb242c4224e5588862c8c21a842d19db39cc5938aff073e2124485c62512133cfc59648eb9e42242c4188909070a0da421a844307e62b6c5b28b9716163e3c5e188eb0c423cc442c8ec10e96081c5e78bcb0f1a327c482cc4b10c123ae21a8b9715b2293422181ef088a111c216832307e6216c1e289051432284c50e89411a5232f44e388730b4a1a143438a4504060d0467680c111c623ac46b80e70b56185a676c0a30be2184a522cc6d19da313a482c43508862b6452681ef088a111c1f98d611d8a21843428cfb18da23b44828fa1189e071c6948a451456271c3758e550b4617c4073861699f71e5c760490b9e4224241c2838706d210d42228443088e10b419183f317a229a45598af316ea2e9c58d8fa31f3628645098a1d1c5625044ad8cbd138e21cc3dd8a310cf23cfc4858be300b6188c7c488bb12fa26747d58207068205bc37485d30f1a3992485c38717a211142238fb5121528c63108b7515ea3cfc5f18623177a20ec6068207068202e430384d709ce34541b0835f01d628c44f8823b19f63e2c00b490b95e62acc57a8a6b14d21a4c34b806b053a242a7dac05d070e0e14439894115e62acc22284470cca0c8c7c487630682081c6a1476391a21d8c474800701813ece78c8c1e9f372f445798ab314d21114223832307e6358476288610d0a20ec60682071b061e5c63688b91196313c47489291f12289c512894112ba0d040608007014a3e6a7d1cf21078a24241c38bd108862dd41c28435174e2bcc5598369088a111c216832307e6216c4a28e2b128234a466a8a13143a32f44e385a50d0a1a1c7a2cfa31a8637747a24cd586d20e1c1c28bd1128a34a44a0844316ea10d42228447085a0c8c1f98d611d8a21843428fa3137e32f466a88729f63080c1a04faf8b861baa7d1c387070a2c6c5798ab314d20da479f8be31a86081c3cb834118da22e44828c4f11d2071c06085f11ca9350e1c38faa99ab0fcc4308d610d0a3b145e889451a5225042218b7516362bcc5598a69088a111c21683231e7e2f8c7d582070f2e0d0463688b9189e23a42d580c10146185a4a2caf3156629a421a8445088e0fcc50c8e591f42358443086851a8631b2484c10f1f4a043c7d1866512be28645138909128624f44608cd503de25127d2c83115b13e8e4a08a2f1f0f20c47604ced9f0633c43428ef90dd525164398665128a20c45224945888a111c4688c4f11fa2512522cd0f179525166b0868507e621847628445088e0c8c63687d104060a943cb82ab07a605240578007001223147d88716921328641918cb3121207be4188a94821f043c0f78a18923b13d439848f981e604da3b1c8d1189e23a447c80c101520294487876307a5043e08b810f03df250451788471f55045e4238af2821f0c8c0f7891d004a008c534810f196618cc4a28ced022d24760f7891d1ce62aca48ec1ef144e0fcc6b08ec5088a111c522868510c218cc48e8bd0948b0fcc4308d610d0a3b144248bd1148a350e3cb8fa8948b289c222844718da313c6878f449213289c4af8d610d0a3b14222844706460fcc7178f3d1f5a07fc46983d3125e09fc3e8887283df24240f788471635242652289091a8629a2522cd431565242651386091ac21a141f988611d8a11142238665121230c4312891d907630343cb890b98da3e24627490992be10d4222844706463e8c7d08c6d1e7a0a9449e83d31a4e05240f8c5f10156184a0f7c1ef108e2f8a0f7c435088610b40f881ef151a3d0454241f1948a3d0451f41ef944e257c6b0868507e621847628445088e19941918fa510e61f440f783d3054a31b44698c4f125e27b43e3827f0f3207c466b8a2e83df21cc21a84450886111c19183f31f5a250c49e88c1118a3ebc1018797055607bc0a4800700122424687890b123a)))) (q (q (ReplayFast.packedGroup 6 0x35fc805cd0d1b3540264eb890ca00f384c3fc5005840e093a66ac09719a9400e22287c98f9221d2800cb0b013f07641cf84b880c3026c04f80610e053ffe0ec86471b7d3ff641b8bc89ff71efc43a4ff984a6093c16683049ee33dc478b8ff49fef20dc5e54ff5906e2f427f9cc271fdf20dc5e74f439fda3fbc7a18ff1908e2e9a7a1c4351e863cb443b4fef984a3d545d24fed870e0dfc5d34f4387d63d0a7f5cf1718493fa60f5827e9fcf20ec5e94fe58c4614247f1c737104a184270ac7c905ea38527e1cfb507ee232c342879110bd0fde34383f710c53d1641d8b4883e33d147e181f09f6b0fd4776c79310c1091667e878d048a327a0f8cfb510b63d140f88eed114d3f1e6a58b469ddb2d645908847108a0da477183911dda2d227dec2af10c10aae18282ab07ea218270ace1510e93ed67a28f989f6311747da4f8984523b827b3c4d10b1613da776cb0114b63bb4079845d08b63f1c6a74f4580ee3d127a6cde90dd13d1659f8f171e573edc6164f219f36358278cc5090a55232646488ce9d9f07140604eb38b9a16143fc45018a023b3a0b3c941067901de03b8167178d01de03b816716553986669894a928b284c65e8f2080ef251403b81f102ce3984759889f1f762e5c1bf8f2b10ed3ace1f98877144a334c7594d059a0a3582730c435172e227c7304ef59a0a0cf2730ce6107e63ace4308eb3179d39865098cbd1cc127863ea850713c2343a767c5ef0c21399601280270681335604a87fc958b35846f486e494ff025c7674a3194ba3d324c0c79509c1251603b81671e0523ce4c0850e87df173c3fe4203870a35cc79e8c6c838f16bc18f416f86460fbc7d84167906201de4798bd111e62cec7b3807706da2dd41c28b1b06d22bcc5598a691802059c5f98edd1f7635842168447088a284c79f8cbd17c621cc2f68eb51f51059e4798f67167601dc1c28167144a334c6b08c010d0a0fcc4308ec5144e25045798a69064620ec60682071aba1e5c1a089b5119e02a447380c082cf19944798b3b1ece07c442d88a700ee0db4600838516ea2c6c1b48af3156622943fa847f07e60c8c43b8873085a111c22287bb128a358450c8a13143a38ac4a0895b138e059c51886930d2e3cfc53f8be3053a188c7d5820706823e2446b8763132e016c0b785d30dd1059e43b8445088e21cc5798ab306463bd47c186e706823e8c46b81ff040624ac48181c702ce0f4c78c827e928b23cc59d8f6703e2216c453807706da30041c288730f7621dc2168b1b06d20fcc19186790d0a1a1c4a28ac5143238ac4a08a30958b20ec6068af3156629a4430879718da3e247d1494591e607c47b3885b114e2cec03b836d16ea0e1460086870d0a21dc2228447085a11fc1f9832319aa251450e8e2b128234a44e38f4480ef2f446008b3b00ee3b746b08a19128228bc7d448f391e62cc41c38fbc91e7211c1c4838715fe3b8c1b48f6711e62cbc7dd842d1cc923ce1c38ac4821f35145964077821e23cc08780769fb719fc7ed4fe1983e1c1c6064fdf886a3f761f589de9fb7050433545118a2218627ecc55d0cdd3f5e0d68676920f071c46889069fab154c3b74fd384760d7a7e8c17d016603427e7c83b181d3f365f887c117d9276e19189da9cc339845e74f219e4221ca4edc3f113b53f2e79a8bd09f93134c2da851a9ae70c8c1f88d729e431f0459a4f0187a639ce13a877083e33c840f88b5d169239cc4188b4f169a19f45a48b2116b23c045128cd3124a2d14422884714b618cc31783691dc62c045a38eed01e6329422d845d1f8f16ec2d24f0190ee10d42168d3516822d647808391108d3c065a28b591e022c027e2c3f510c20a941e74fc390622d227d1c447088a313a739c1f1169220c473942058f2e0812739c1f1169e2c845ac8fa31ce62c027d1cb5916423d544228847168a296c1b48fa31dc53ed622d85a49f473bb422d845d0d8e1692739c3911ce53e86064818e9e173b8c4244f01873e2114776cf3f14b53ad650c8a1312e619ac3348145079616a4776890e99db16242f4490b87da071424745a59592005400c8017139107c679081f10b4a2cfc5ea8fa3167e2f5475a8d61143225045178cb48e6718945f345a583e20f14790885b19da1ccc5988b2f0cfa3eec6b0842d088e110c2228435142628745918cbd138e2cac7d08b27166229f4561836907122bfc48585a48e6733b40f88f21070e1ccc77f8fbb17e620c43308fb48e6733b41c387331dff3efc600473399da0e141b6836903e23c84399883119da0da41bf836d070e0e1479081f1088a111c2168323078a216c5f98edd14d22acc5798b75174e2c6c6b08a19142628746948973197a271c43985a51e7e2f8c2f68623121e19a433585a9099a051462788db1dfe22bc4c18f010c311cce21683230cc2358450c8a131a5232f45e2887316ca2c2c1b080db01e62f0c2f68619121e1ccc5e54ced83e23c847858b31165e3eec2168443086a2c8c6768fc196763e3e4188b2a99db33b45984f0b9e163e3a7dfc831178d3ef64238c009e1707c47908f0b10623ef277acf091f061b9c46b816f1de93ef67858fbd0cfa358450c8941145e211c7d44fbd908e2fca7ddc67d1f6b04646b04f0b9cfa2f1433e8d611e1628620f8c1f1167e2f547da8fa3870e3e8a7dcc199015605227dac1f11f69) (q (ReplayFast.packedGroup 6 0xa4c3b8502d88760d4a815c1d9097940a6384870b115929ee17f822914f61ce2813d0270041292e525833ca04f082c4dc5025827604dc0d181de9bd31e743b741c78a9a071c2a84867911a2822376c3fd0dda37a443350238e76037c7a35021918a284a80fc5b70ced40760d381de9b4708246d1501b80ce01943db49ab93561cea80cc74b0aa1404e285850d18a540464ee873aa01310bc7b983548c2b1854803c9b5134d40060aa86769fe3243c7f5ca1910c13fa62f3854e9fb3133c28e4fcf8bce1c0a7e5ce2b0e3d3eb62f6890e9ee726d44a54f7187ce0adc2154f6587c20adc1f3444f86421c146ee8cbf045227441fe8ca118c21ce41ab8353033a113a7a8c3ed141d0b4e16981eb04f93d0e1fe837f040e3ad279accef13ed3ad671589410e423996413833a83b7069c0ed4e2988d20f7a70ac57709c13356804871e94072b9400b8015140532c63858325121d32be2018c698f2e2182105c7c1041621ca1cdc1ef156509161cd835e84171f04382878d144e28945148e2b1b86334c7098c9f0e3e342467e824510be218466a87fb055a07942c182cd02ee31b44698935122a0c0462b820a94f737cc3fd49b3835203ea460c0bb064e0cf23c8c3fd070225047158343067602fc05d8827064a1c8439187950f2e136c631472f8e921366025854c84a71c34634403194f608cc0f88031118226cc12984d9195d094e3fa8252813f005c00c803e809f196c3278b0a806308cc0f883c514f6216c04f84231146110c21680611e2e2dd40278a7b1e2e1cbc1e2885b013e108c11981f100622f42027c04f195d1cbe397823303e20f1453d885b013e108c4518443085a1e44543883b1961350e0ec813a9963108c5b28b0b073e076425e813b057a06242144791846607c41e2885b0846228c2f3883b16ca2c2c1cf81d9097a1c0c15e818d08511cbe1e28a7b10b6027c211872f107632c2397c23303e2228c0308105009a1e4452782330e5e07c204fca7b04661fd40f8809f1182094c65786531ec932be78b8b1a84a7188421a8445070a39f43278253145e3cd460648c18c4220ec7e5409f886a027c7f68ff0855720ec5cf409f94f6216c221842d046607c4451809f10820aac018c8a300c210d422287f5020a0e14026803104a628bc6068caf176900c608288a300c20fcc2f38e651432289c6b088610cf21dec381803103ae074443987bb103e0c4c18c806b09e22a5c30385bb002a034204fc8a300c2110c216883b149e2d946a1809f009a32c4397c8a300c2179c3a085510e5e13cc40c88230f760c6403581d70e0619e46f68d60855738544238e2884a70e141f98323128624f44a388c112b6287c6b088610b0e211c5348af3177a303402382071b061e5c1278253055624cc49a892918da05b47f483d29ccb0e144a08a2f108e3032714cb75013e2c6a70ac369070e12e40ec8b1a9a8740045b24cc18c6a18ac5f14cb1870a2f446578bac94f73d7c7b849b38c423cd2027c1d9073e12f415e8429031a0624381813b0bce013a4c7c5e50e0525160ec839f0275248e4da870d17411f1e18c881e8f23179c6584763956e20dc54a47179ea22f2a31dc8371f9d08ce7b980790465172e0f382a104fd17168038a1a8a5307a410642339672251459c83f310c21e34599883b165501e67b9823300f10bee0b688ea849b0e14585423387e614c41198877144a334c2e542338a6218ec5098cbd10e61f1c3e08d9b1436384c2e28385088a110c22383f31f0e1e340f78233012e02543ff4233943238ac10387210e1220947b0894106460d047328a1312e6256c50d8e13189e08cc472898f1d6a40442c18fd8846738ac10387210e121c2c7b0894106460d047328923189e236c47a8f95123202f4119876300ba0bec27087ff0a52093231dc3f30b9721843c68f868b8b295c7c3453190622f3a101c4b905be0af404e416f9076302a03ccf7307e60c8c0f886e11e8605bc31087171e2e080c43b8a27144a248c4a08cd312ba35844308fb5079e0f443c8877f0a6201e2101cf17040614c61c28b1b09b3194c5e842039e2e18841f983232026328c19e81ff17a2193c31d8653177a2f8c58d804704061f1c2e2850510e633042974203888a111c5798ab31f46236c5798ab314d218841f9864f0ca62ef458d80bb040622cc3c885cb09b2218471485308e2f3cd4612416f9ee60fcc0f88feb02de21dc5128cd310c21e346a1871682df1c5c1b48387070a2c6c0ec8bd11636110c5ba842d06c203cc5f18af315662bd453483f306461b8441d8c0d040e1e344308a19142638ac4a08cbd1ec205bc1a084d717e602e434586068e2f0f144238a7b0c7320ec5e842f590762b62128c83b179d01e60b6832307e63994651833d108e07fc5798c6d119622e44cc892911d209fc03a807905ea38541698fad0ba20944023901082df17b4222844710e6366c3e087c711b626cc0b780b9027604d402780db0a3e18e430989a719a635847da901882df3e8c1f9832302de0d040ff82072032358450c8a13121e25cc38b84cd0cd1406634086831e35405e50989730cd140564b08a1ea0270fcc191893d128e256c65e8a1f10ee21cc6cd8d6110c23ed442387bb0f8e307c3bd879114d22acc5798f1b1e0305b47805011828a0504060500f90e6366c3e08c12a01b1b0435e8f6c9aff) (ReplayFast.packedGroup 6 0x2d485450f3818e02da679c06119e53db600b8f6ca1ab2c2c41b8b1c9dc3110c7704e9787fa37961b58de49cff0fdc78d4e1d8cfa1b92701c33b06860c9c0604df98b9e1ef473f8e209bc711a41af4de18c2e32b443b4dc181e60e641b14dbd803a057a6bdc3f31495326e64d8d2c9adb0fcc4304d698c1e36a2653c1f7043531a6653854898cf0a543b84afd87fa3d0c7f54af9846e0d7a57ac01b01ad2bc61d78657019e398a227c78d089d2bb633a83e0859f123c24982cf06052ba63ed889115cb11644414adf86420d5a56dc3ff10c10b5e38581e50e4102066bd823080ff117c6ac407d8fae21d416b8a7680c3020403f807d1c3a16946338af500c22b9442288470c42189456d8dbd15bd0fd61fa8c68929325241ab4ad786423a5a569cdf110e92b2607e802a958310fc43b4a778e0a1ce232ac22103f5194621d870504521aa439c409b8cfa34c4696409984e609c40fa821e80c335b457c8adb00c2026c56b809915ea222c44e865515e22bf204ccadb01362b5c327806100fa020404c8afd21e61b7c41d8ae9108e378c56990d515d90266030889315a60264423409b8ca22bf487e80611116353457a409995b6026c04c8369071e0e0c5608ac90ca63702328cadb1bf2194456d8a7715be378c4234acd86420cf253bc65115b629dc31486531c0519460308adb01322b4c4508af50ca218d43148ac115be3ffc6f08acc8ca3018456988a1108a2bd2030cadb00c219446b4500d85ee403287ec6bf15bd43ee0fc83e681bf037c30950f98fae21d287bc3ed10c143d61ff848ca1e71ad453b8adea1e30d9c12e8360a1df05741f250ed8f061c82875c79510bd43a64cc85d293e71e344f94e0b8c52382a873c9d714363162872d07d091d438e0ae867695e32bc4574820b15d943861b68cbea1bf0c8c1c28cbe990326d44a58c80a1bb17b477dcefb10ed389e09d81390162040a53bcaed15b629dc71350db8e46209c19f50d98a9e3f642a850d78a3a134c3b750d59136228c57c820b15e1246e48d823094ef026c04c807f00fa0204423884506d21894572806114ee2bc4105862d15f22b0444d813b15a6033c1c185a484ab114c12a817d18b9095641e806508a60e541a4835f07be0f840fc817b0436095425a50d38636206a868c41f18bd433e3be87648c1f20a430750cd96be2e4c7128b8a805700ac1b150cb852a1dda864c411082601aa3e4c2cf0f91408e6508d271fc6184430b87d5104a17bc2f890229fc732846938fe2a18f18ac70550c58fce2dbc1058b78a187166c0c6806a9eaf17cc7ab50c182f60582778c66f0cd2066c0b68ef0a17f38ac4a08e650e4542f63ca8d8e82e3172437286e70b8605c463750bb88c2220a85ccacd002e005400c8a06a16f179c4518702a16b00a4013872693df017c4f78798a1671c6c73249938aba264c47e50b19582005c00c80151379412e190904aa15f0c841b58352a15b062406850918f7a2d52840caa106cd403617e8c6e801f003c806409f801e027a7b6c00f1ed93a7e0078e9e9dab003c76a4085801e0212554c00f15513a760078e9c9447003c5114083801e020a01fc00f007d021e00780868083003c0204e85801e3a12021c00f00851a9e00786a68f53003c3d446a5801e1a92644c00f191138d60078e348f5b003c3d64cc3801e330a63cc00f18f101ae007806a98ef003c63b4c5f801e317a227c36d089d41562cc84f69f0b195c0994a6b8b1615b2529c17f02bd290615a8296947b060c25d4a39844e3e1439c4a35801e010401f83210646281c716809091f30804192833e805b0e741b2402ba1020d82009c3a500231d3442c400f947a424482a8a6b06d21884520802d0056004c008800f07060e1c1c48a09147228d447c8a529a0b341465150ab910a220a854c1a901f9429e2848ebca14b0fac1918cbea1471f6c44150a1880a02fc1a1509f84160082832d065047942760e884bca0cb0bb48325041897212d440b88a494d74104535509b8f9621d284cc4db0e121c8a84bc23d06bd42562348882a12710fc6375091802600440078a0b106221144f8508f8ad21f743b7508d81e6191c30f508b8b7e1dba844c19710ed421e1cf908581e633e2841c77b18ad4206175823ca0ff0bfc1fe8e6aa0fb334c4b6507b873e076425a5079847a0d9a6a1c89108be220a529c621002600440078a5314c618b46a18a34a0ef245c118507385ae41ca83ac1ed03ca0cea839c2cd091941c60518c62a0df0fe419d82a7091941b680e8132a0d70a4c1f350698c3a1522464c8c90069419e489820ca0ab004c008800f20824152832c2e50ee1418e1498778a0c3371c70f505f85de11ea82ec29308d60f9a82dc3fd0919416614c83e4a0af0c841b5843901ca0d526b8c36b085e35c282ac84713e13e7644f8f9ca0a71e547b090518b06217a827c62110913bb62018eeca09b112c06e83549a870ecc6a1496590ee19ac216813d07c1101e20388b912c9352644c8d48a0971c1471950499062282a6a1c02d0056350a823c65d1a8541162d49043898a156a527c0e50c2529065208a3d947a20fc5274a419482004c008800f20823a544f850419062293a81fcd3f04d140f61bd8846a077103c1ef50398ff221142928736a06f0b8c04e4f7588663dd281ac44710ed40ce18782f0a06308e422d8364a05f))) (q (ReplayFast.packedGroup 6 0x46761cb9116a337334c6685199857602728cbc46f06bd46565438138a3271f7c188881ca3230b7c04e518f873e33e28c6c7cb0e1a382a8c5ce4311061f848905189902e202c163506f88361064035473588761cd4387906ea30f289c43b5075874e0e940264c9d882a3272838d071160e0ddc5815071871e0df45b041db83b61c0a837c3fd06d60c8443a8a27144a28b44a08dc719a6230c1a98355189a315c837833d20ea05d42c39070a30b1f2c45f8d9299af28443828cd6a10342041af42918522005a8c1c40d081601aa20bc417082a01aa8c0c7071b061e0c6465081873e42028bfc45306bd45f63ee87df002943463b7877705d21f743d5406180c24342861c0612185003e030800e813f018404f4e9f80c23a7a76ac0611da93a760308e9c802f018400b401580c2005200cc06100313b6e0308eda8d4f018435347a980c21ea2352c0610d4932260308c889c6b018471a47ad80c21eb2661c061198531e60308c78809b0184026404980c20122035c06100d5317e0308c5ea2f701841ef83e1051a05540354dbb874636ea8bcc0610d2e1a4c035412386be048c1b350ed8e0e43b28bbc2c1043d45d61d18f3ea2e30e044604ce180c200646704e3b80c21b343678e3aa2df01848b786d30da200528b7c0610da61b4400b8edb13e143264418da306cd3dae614843b174928e66508c611b0a209c1ab496380c243223d5c06100323daa2d5c1b30f5512061b682290e0a081c39189d113b232846308927128e29dc39d835306ae28e4125833b067e16ac0ce82a9090205cc46b8962a28f007400d84fb00d2087a350c0610d3a1a8403551278c46359243cc8791b8a29da82ac6930ced0a5e3bb876f05d20a5a048c061002e005400c809091db23944764977990628a44bb4011876a227c00845b58b6a134c2b64fb1803e159c14c4d5b8352449a63bc77f16a912360aa83e4879344e45ac916d108e44e45ac8c771ab6018463b808b011a12341e4847b22722d647738fb116020da43108b5d1a72012c52d85db169220ec41b8b5116b62d4c1058b570e9e154430284f1027604dc0ea835d00d60c5c13843c9a2722d6463b8fb11602022c1b48621091a2d741e48ee322e641545a3804b1db21d3c3a4917116ad415689c8b590c5e1af45a743c9a2722d6463b83c91ab72d1c31786291ab50f262298b4322722d6463b8fb11602188469c8b4b14b607645a4883b106e2d445ad848d16ba10b435b8877169a28942f68b5319a626b4382820b21ba2d5c85b867910c60f243354d3981e634e27d8c6330c5a356e5a786bd169531de89c8b591f6206cc1b4848d16ba44e45ac85a519e60b8463b845b06c63b9c0798b4b0c522d1c5a48f6d107620dc5ab8b51228e2d6a63bc2e105ce0bbc1b4862122722d642468b5d085a2d047718c3508aa2d0c8b78b531eda2d1c3178b4f1692228c0ec8837107612fc5ad8b5107d245d482a826b18ee1c0c40688770ee228945aa8cd31b0531de03083e90cf21a846ad8c770f962d5282ac06104ca0b04869821f218610a400f80cd20aa181a8bac26902760b0406684289edb1d3c7b651738c422d645a58a5b0c5207645a3804b1c4d45be8b78b56a2e32d445a9820b1f3145be5a98b49107620dc5a8820b16b545b689c884516b13ec6580838f06fa2d147d88b40a2d70df45a0448da2722d6424686c30da2296c422448d891a2d0489c8b5922be45924c8c27b13211236238846f0b490ffe1ff82fd091945a68b28b40a2cf30d44245165986a211a8b1c74f10454586186881ea2bf118c23085a4a2bb0c6425f515b80c221ac3e386a4a2b30184133804ca2af16b46765155944a316a1acc44306520d628a9c3a1229945463f387df16a62d748a7c20b16ad45360d881b306c1452e03086fb03ae38d440f5149847235628a3c20b16a5451613a8766a28737b46b151418b7633ca819c1f520660882787cf0f16b944fe43b819d0c3144f6284913b8f9638da787cf0f16a944e64188833169144de87b91359a5e36823ecc7cb0ca116a665e897310ee21cc33482db0b521f62899c3a106bd44c62848e36a25f1d2c32c8546a25b2d0c1948b409b0f0dac6c3512ba042217a544cb8d170e2c945c48acf16be2a242275129970e081c59250fd906243f2893c0b502bd44965a28b4116022d0c891c375085e242a890c061002a027a88fc7050e3d44765e58bcf0e0a27ca87ed0fd172d42465ab909116a519863308bc68a7714d429d859ca2370a3c1ef51198b5a162418f4f9f9f3e379a88bc23906bd060e0ef81e10306012c09b511580c20a4c6445113851a44460c4842aa21f0e941f381f9047944360d88da2a21711bc884c7e71105441e03080170032005450251058a3a440e2a6854f0b2213ea880c04b04e53db602582709b470bb43f5c0611ed900c6197803080f3090c03c423390e208ca03bc32f00ed1e1e3c38da28fd301840be806a8d5b1fa404687ea8d571aac03386ac8063090c018407990e201e2809c03b202508ce197823280ef21c403b4f4780723d1a483c093120d433e38390cea14b0dfc8524e9b8b7e3a6a6cec70d1b3940c61ce90309c2b131470a4f9385ca3e4a520c1f7148126ce05a89b28b5f15342d78550a1ff018400b8015003226e287ec8311f0e2cac5bf8bcf06fe295a504c061002e005400c8a08a153) (q (ReplayFast.packedGroup 6 0x4a260eb806aa50f022400f801b09ee019c0af91dca4933c9494388772492289a943cbc124ff35345f3525d950649fc607524d981e30846bf8c268e4f2a0c3938861170e0fcc5a8463ba4e63ba48d482e105ce0bac17780890caa007c00d842d09ae477409e815f24ca05ec43f86b90d92019c08184f70a82150c29e8133103e20fc41883c914be3c940fd8e3f240207f4677895d0e46497431d46559dd2493432a872d250a06cc00b528585d64a0e14781fa98e711ac23680168cab4934774801f085a135c27d842509f201a486581b3002e33cc147846b08ca31cc3a8874b250220e432a52819e4a49e493d8877144e38ac38f8a8324ff30843be8c2698e706cc00b846b08aa0a3c6798c72a4fb41c4423526b87ae19da639d0cb18e61d3c9034c73885a432c639926aa4f72ccc6038c0916da426c6e28e24a4f32cfc6178c1b184630a45bc8c6b045227446508252a4ef2cfc7aa8baaa49b1cac926527583e23b945c7527385de49c61738770a49b007c27d842500ce493217fcb3f185e304460d8b9318462eac61482ff0f7a0fb4740526f9146207a936c72313a232f443b8bd4a47748ec616526b9e4a2f2439189d1197a21dc92fcb3f17563d54616524f93a232f443b8847185949360d9801b249946a6238846f002d3ba626b8ee9249e1b3492f854109ea49ac2b491a90edd49ae045808d08fa11e400d842d203e057c932817b106e20fc41883c90d8e1adc91c923b24d208dc1ce8e6301fa0d8a934c0771e2e2c92931d26324cf07c45c98b871712082c5c6526582fa057a92fc72b24bd487e39f874703e22df45c98b8117122e2c90f8b8ca4c707c45c8526198762ef45f186231801497e0458ee9003e006c27b806702be407a92eca831a3a1c7c5c3525b864634726f9ce211be6394292ccb5316962d547108b46a49f1cac92752578e1a1ce292acbcd0e1a2f2a81ecc2b167a40f45bb5253979a46145e552518e3e2f22927cee90116109400d801f09f6019c926c15f0ced492e2128676a4571b1c35b9239186248c2774c72b245620c477452499c56370c391921894732f0459f8c23185e30445f38c1b16f22c7c2848abd045203841bc8a3913a1491e8c392459c56370c90c923f9e4a482a90ccc0917b6301c5da85091b39482e3918abd16aa081c59b4ee9a45620dc905842d09ae1b3436385b70d6e432c91c8ee90e9e48ec61d88449dd348ac80f88370b6e432c90586cd0d8e1adc91c85b10b7e05541ed808d085a3ba4229921903fa48fc921c83f1dc9490660f8c0d157a30aa24ec4a1093a207a774c837011a007c26b922500d213dc2a1883f0c0a3ba291fcc1f181a30ac8768d0d10ed48f69098f4f24753ba691c808d011610b423d88a703be207c15d81fb06ba3e1452f8ee92477307c6068c171856426c6868abca47330b43998844a46f3c8c43a52359e4a48d44228fb2a457482c00f922b0e961cfc27c522b8e56482c00f84d709f6109427c80690e9e48aa91ac875144e38ac3919233908a3032915d0cb085a19dc1ed86c70d6e1b34618922b03f6088441c92292463489c917c845185548ae2168223245248ac9179185181148be43c87cb245b211460f522b908a305a914c8451859489e43b8a271c56211460f8abd1819489618e88a7103d484e6168b3f1e2e2d72905d2131062482a910c22923093cd679a8bbf2442309a79acf2515062adc79a900f144e38ac6e1871f181244ee5ed8c071c422ed279acc051782308c60d8c6b1e6a394255bca831852305460e8c0b17c2486c89d4481981e2adc57b8c19167a2ddc5ad83210901482e909882f2415488e2848bdea44330bc5f28c211832487e4bb8e20a43b30a460a91851839486e60a85091775486611f81faa017309c6178c21181e1df4805871e9e4b36d47925217985e30848c28c18a42b403c5ea52138e56482c80f83d702aa0f6c3a984f100d61d5410782c704b607ea908cc3318191cce60287331859483e43b920d9a1a1c7a905c6cd09ae10948659206a413309c6178c211afe303a903cbc917aa2f346bf8bce8c4f2f0c5858627178d48166a68b46a40747ec61551ff950647fa900c94b108a2dd458d8ad717c547fe66991fd98ae2e5a8b4d16916b147ee0318ba8a3f320dc8fbc72b09f547d61b4837106c642e2154c2a911d547ce42f87f90afe23aa8f8cc5506a5427e84f89b6a3df01ac2b28e9ca3db06bc0d483e6a3d70bac23d51e9835202d408151e780ce01a421451e58efe1ef438687370ece23644ee51ab802e46aa4c7c8a3131d478e2c885970e053e7e3868f9ea3c30c3c8efc45b097935a64d3894b1ad1477680f89110ced476e3ee87df224147662c484d4a3af022404587eca3ab08541a448c98386071446451d3907e2d92786c1411e19474636986d10fd5473e4488882a39b03ac1e151cb8efe41fa15bc1ad07ce16ac15b8298a3930fcc6b691c7a02a0f428e2c0f3073e0d928e1c7e3215547061f98744a37f08e41b351bd88de11c400c51bb84720d928dcc30f04d146de2b5876ea36b0ff424751b387462a1c09951b181f211741b351af88a60f828d6c2e1103d46ae00a8019139d46a62df81b305de005a8d3c45d19e60e5422d912106c546964108819057e0c728d1c913119d46862b58296a28b45141ef519f8032005400b8a0c917b0fb448588bd12d9) (ReplayFast.packedGroup 6 0x64907523d906210b426b923d246348c455484e724c148f621686c719e644849578362835711d441b84750c7606ac91e929910624aac0d984d708b64a9c35b929ca54f06cc953842d09ae4ab2894d12916854a9e22d92a7250d4ab641892aca563289c7158dc30e3e4862956cf25247648e443b8a271c5635f44228a830e3e30ca6bfcb8b170e35fc5c6529988ea20c40d981ab255a11f4177929905c248f4451881f0a7a164427b801d0df64ac295acc0d183e30ac5de8be3182e44f63c1913ca5672de41b88b5ca56306cc23e82e1085a135c8ee815f02fe12fc957c36909294ab694c923d035606cc31d842d09ae116c35b91ab00320054907d107136e27343838783241d44c66088c2f17ce2f04725913118354a6691e81ab08ea06cc94c847d011a0bbc1708655103e227c955c42d09ae48ec24a842d107e0f248ee8e3f06e204f45b68b5f16e22ddc954c78323914a6691e81ab08ea06cc31d842d09ae116c2fd9298a46348c491c52a78c42116c363863f0c8200548d385a5216233246705299a50e20c491c923b108a30ec3a7883f24d2296a943c6c700320054742524f908a2e3a91ec1ab08ea10b491e84d724123c9441f9286a48f14cc2738ca501ee021291ec475106211d40d981ab08f20bbc170808d248e1ad426b923c8def1bdc927523d885a48ec24a883f079248f41c1874f173249ae6a68b94a49f1be440f52478caa207c41888a6a40702d407e4d1d9436211487b8ba6946b2af460f41ab88ea18ec21684d723ba04f40d586cd110221fc35c86552406006400a8091220e27344db87830e0e1c7c4e8895b107e0f2451a8d1ca40710b4170846f08c2207c418813d107e45a471f8c41204e480c54191c8a04f211c5c746558a7a16442f4449d902e1d3c448821d08460b1a23ac42508ea1274813884f08ea109424e902710fe135c9038475084a1274813887f0caa06cc31d8897248e00643638ea4a48f109427c85410cee05747428aa8a04f49ac437449d8caa18ec21684d7249e127494b4a398cee0574429803f0055128e50289cf204e26da24ec63b08ea195494c924f078a10940d99165085a135c3a5874d09f213f4543801900d219dc36385bf109e207c18e84a308a620cc24e91e913f61204098924714714a6692781b3085a135c94c92a709ae48ac00c801519c242e427c84950e9e0dec3d55299a49e06cc21684d708a64a64953d22b253b46ac00c8015139a26dc6bf8020a533135c9158019002a282467084f90e9e12541c687aaa49f06cc366924b8032490600a8a0a9b7b08a4129465588ea10b4177845508d60b842328655107220b41e48e7d188331045ba836b174d310661a8c40948f371c4238d7516e919568b284d7240e207c42784952476125e5cb837716c912569278847248111d60d9916509ae11d432a8a4708f2492c24a85bf240e2264950849710dd291e21281b3094119560d9842d09ae1954925924d092a1adc915874b0ea2482441992668cab1094250c6cd093319dc24ac019002a291c27d4475a2ca1954212863b011a022417782eb05c219dc92685410a864a746de847508b64a8424c86dd105a125224cc89b10de126438144958eaa128441c886f22ee125413444a18942129494c52a19132207a23ac089084a18ec33b929d1b7a11d4926854105c20bbc04691650caa135c9039265085a207c3a788971e4a1b7430f835b1ab601940bf821b06920f240f88b87225249b26dec08908c221fc210c86f107210840bf8dbd09f54a762128677253a4a84952c4d7240d4a3e616928f16b9127e250849ea4cb02cc93252a181124934216846f0d721b24752875125414a8e68e896110554a865e9813d150644e45448e3f23914a7e38f89d716fe286c87b529d811249342a1854105c20bac177808d22ca195426b881f10fe1d2c94e845b24de127425286dd2533187c4d9c0b5253226ca94ec42d10fe48ec23a88a70d6a1bf4423836906c64a6e05a80fd2533499409d449f893e1c0a94bcf2517aa21dc5138e2b1afa2a0c9284d7d981e30846be8c26a52b2a0c4305293985e2eac725928d189643da948c20b18494a366358c2ea50b2e445ad8ba914222cf2926c4f909fa007452351658a7a164427e4ee98b22207a213c06700d2109a32ac533099e13e231dcee90366005c31d916524e619528b2c72d2509195632a883122c94836792924d0e9a4a1c6078c2f1842309c43b877d24194a1e54190e710ee289c5128e2b19a61c7c4308b9f07fa2d42873cc1116ba30a45d590e718d54936240922710ee49ec5138e2b247d489e6088b5d16f22cfc60d8bab1c960c841b683fd197d459631d865523ba0f5c41b8ee902aa06cc00b846508d6115417082e705de007c21684d7107e4594940875309e201ac10782c6a2cb135c91d922722ca2ea46248b76a44f135c3a7923ca2cb135c91d84f70b22207c45386b5249a489c8b28c38a49b2f045f38b790c52459a31dcee90366005c1738cf30c761cb40fd463ba4e61954418863a8e4f0bfc22d92788c77195404482eb05ce4a1c2a081fb03fa006c31d842d09ae47740af926502f6019441b883f079208843a782631cc648ec94686b501fa0d8c9478877249a289c5128e2b19a61c9a947ce9516f14a3691d8f25251a21dc91a8a2714ea38ac391528d980a48a4945c633163d))))) (q (q (q (ReplayFast.packedGroup 6 0x3b365e98e9b98622f345e48783157a28d64eb8d1d249d125601984d71ece13dc27c875900ce01a42c890550d9a1b3c09e926502be356c35c86c900360054930829b0fc60c44178881f04ba097c11c8885112220fc80e81ab82623a6c72681ab1c56211451a8faa8357257c4b78a19035638fc6209027257e12547668b709d3749f46154e4d908a2e3c7d58c1f16b20c8c954449f8716127c4a08f0b171e3eac59d8a2f16b1127e4af896f143206ac71f849f16e23934766449fa49e125695f8d6d1b063afc2178b9e86b749b44318d631c9906ae8928b4e80671cac019405180a21f043df8c1280a330543e58c1c806700cc2ff81ab25ae3a6c0d9801f06b600cc2cb867909ae13f43a5875124f61254032882d0d66127c216846500a1127e35b801880a349e492e8f25093e01444ee92aa892b10b463c806b02aa063424a9280a5bb4b7430f52db8b2e17fc27d52cd8e7e1d2c27b435b8e560d6a82cc2e705c20b1a24ac46520b10d6e96b8e9b06b61bbc24a4e9ba4e6311c0d98e9a892b00cc1ad84d7092a1a3c90386c91d4912560d592d7036600cc2cb84fd0a8615048b284d7092a49ee23592e286b70d6c2ff8032a45738ac391884715932db4434c37116a10d6e96b84d1035600cc9158c7906b61a6e146877686b748ac0d5803318f21a6c347859709fa1d3c2a1854122ca4b5c26b81b306b6115474d886886b71054972927b25b611ec00f801d08ce077c41c80d706b60f0c564527b885a0b9c1708465058e07f47928bd524f61c8c96689d09a4b3494712522b83564b5c8b292e50066165c27e85430a82135c0d9849524e6311c3ee8018892b06cc216922b092a0062972c46b08da4b8e3668018a5af00cc2ff92d6a5c343cc01e469f982230a434f8c2ea5bf1d0c3a784f6a5bb1b1c89052dba5b606cc23d52db88ce1b1c96cc017250d4b5e01992d58e5617aa969d2d318554ae66168c1f1676305c61292b916e94b4e60f8b3b182e30945d38b590efe1ef483f41ab8e5606aa968cb8f1ac22d62967c69100d54b3665e92cb97aa2f3484d8bcaa1fb022c87e4d119a223942963cc21177e2f9460c8e21184d4b160f88b7ea57b2dfc5ea823316913a6e2df8018835706ac0198671257a06cc2ff85eb003e3a6c00c52c1980635145f252bf87e60fb45a2438b9dce0e2c5d352bb908e30aa936cb87124a2e7a7c4cdc7108e2e3c59d8c171f122dd20d5c0330bfe06aa8d6c2ef235948de52d81f1249d43f6046847c9aa338ec699c0190e4f005c961463b980618945f24051a4ba01420d5c03309ae45942f581ab0c7606cc63c8727003211e42df920710d30c64950472785de0b849038869103d18ee34786c9105a3a920d5c0330b2e13f42a185410bd6459433c842d09ae06ac0d9863b003248ac3a58d51241118ee33c842d092a1d2c3a887271e4a18ec6138d7d1a66306224ac42d21fa303c6108c2f24121c1c3a78c19167a461424a824724d943f617082ef011a06cc87e86dd0de6207c90350fd85c20bbc33c842d0d6a1acc0c58187093e48ec24a8a8306d21d3c40f813b114e116c7634d51a4ba127a31dd25d085a127e792885f1432284c7158cbd251a1c7c91b41ab803a06cc43f88810d921b3435c8019237a1acc17084610206062c0c3881f026606ac3a88bd307b743f489c41aba4fa2f42028ccef19a6217c6be40338e56354441b80331aa206cc24f92c1255e06ac31d80510a82150c27389b7010e273c50283db141a1b744de874b0042082c87f49bd807e021c6708845108e18b41b489bd107e04e42d281d9070628221edd2af1d0901467b3867707b61dda019cd510366127c96092af078a06ac31d846911021b2436686b92172311c3b78f6721fe20dc4db803300a2441c96289f10e961d440108969089e4a9a6a8c49f035618ec21281b321c635443b785bf0032282a6a8c2ef188e021224fc72b093d2aa600a92ba893f4b0431d81ab0366127c74d8014893f4b0431d81ab257e06cc9638479259215042a1853d09ce4a1c043803f1552467c24f883119c221143168d5113794b267b3867702be019414b52c7a58218ec0d592bf03661b3400c80150d9220c467086b925394b1600c92c3802a4a72960d27303554a466068c2d18564a4460b52bf884a06cc95e8e9b0933109424c52bd85de1dba0d5c72b03554aee04389f1108a18a4317919f0d6a280a95ccdbd256f371484d52af802a16dc87151c1971e307c6158c2523822d62955cc2116ee30647128b3ca5332f343a28bcea3930c8c8e450cd97124334592524998621adc925523d975a18a45e1523197fe2fec5fe8b6b1b7a2cc2907cb8f16b20c8c1e8520d9b8a36726dccc230efe30a223ac3231b710d6e099835b02750f5e0f88b92835718ec21684d708ea06cc0d591dd02ba055441b83d708aa1164906920f2532135c36e8aa90b7e16c427384eb00d6213c3e38f34a41f135c94c84d724614836363920e87af11d40d5863b23ba05741eb883702aa0f6c1e281b3085a135c91e92ab08f6417c04682e1010a139c275806b058e4abc92492b70eae085490652b78e9a20fc10e524983fa492491d52af8d6a195441892ad914e207c3a952ab88d61b3400c9107141227344db87070f061c7c4eb8a1b18ae4a9e41f85a4a53b298c422523d885a135c2328469247a4a6635b920fa356) (q (ReplayFast.packedGroup 6 0x393430285fb107e477436786b90d9248cc3a9854322d247a48e68a5f1f0a04dc0bd83b3203947364228c0d185647049168a18a2d308e41af83670746480a896c847247544a65b6820b16e543361058ba4a157343493c5055988245a2757c3691d5e41c418784bc9f1335b45a74f0b979e082c5e54e4d8d92392e35c8ea4884f02443aa40b38e9e109a048c091093a02cc41b84fb084a019c33b8fd70ede45f464c4a3596f610ec5af46518fb642aa091cf89144d024696d8651024602cc0488fd70aca10947b392df0a8226f441f8498937b074485b449983e2392a048c123016628d43ef917d0fba476c00b8091008600f424c92c90bf620fc3a78ca503e226f48cf4a358ca2048c059876f0aca10947b392df0bf620fc29e8e4b146a07c2725cb8f1c7f2c9478b8b429a370fcc1e94a35914642dc3e3928892df0a443b84651a5b619423d5c28b0eed1946059865125be019c034858b052f19dc64c801b052d194609180b300661d6429e86511fae109441f86bb164505667eb8565011205640d886bb016e28d49124159829e056451a806a8ca325bc3dd87df22fa1f746d191db2356005c3d590ff141226dc1b38651217125be3b787710ad215942128291107e1814211896f010a0b74143881f00d6229c0a986fd031d30d61b3835f239a00fa591c1f11e9e2e3a523cc350ced048e96d812292df00543d58ce11e2e1692091c0b30fb600cc8e7812301662c8c2a086c90d721d3c2a187db0ede10943678675107e181421183bd12de389c0c7810123de02dc7bb8d1b139125be1de81b503c204dc06d8ee5171e2cec5ba8ba716b210bc1b98d71148e25ba51acf770105048e01980b316461ae43a786cd0fb6350c44186cf154a1dc42128675107e1814211812323de3ddc14390651469048e032818f1f26048c0f04d1b92d23c5c4f84b2381661f6c7b3876e957310bc5bb44a79c7e44b224ac4a110ed10861b0835f007e08ec89040b3892a00cc26b80b3093a2ae42a0853d0e9e20dc27d842500ce19dc6ad813d035a346c44b870310de1084255883907d2129c95083610f762f547cb8bd11dc62c8c4ee8a25219a21ec692c44316c92c8e677893f12ba44a47178e5b16da081c5914d1b8166127455c8541106e13ec212867700ce12543a785330066346c6928c3110723c2c5e84d259ab6187a68dc49d106e109433b84fb00ce326400d81ad1ab6187c36e808d20f130d60d69264957302cc213c83709f102ce24a803309ae02cc35d86b5186a15042a1853d0e9e109c68d8ab9181a307c59d8c2b16ea305c6928abc9573346c921884725d60da471381d9157240f45138e2b25de2f2268dcf2518222e4c6168be7185e4a347258c1b167e2de419489d104520dec66a860f99423184307873a884f135c35d86b720aa109c6068c1f1856305c55e87cb1a35109e72686bb0d6e109c2789213114642dc0eb806b0f8e368c423836906ca356c8ee5213908e20fc77344279c9a1aec35b891109f619dc03480671932356c9328e9b0036086c21388a30626207c6d18d3f06c9109e2139173908e0da41a48ee6a0ab46ac94689d7143630bc6118c2d1822484c93b8d83072a228c1898e8e986b125405986b50d76393401984d709ee13e403390550eb249d424f8847108a0da461c837106fa4b5c41f917318694b5e5868629161149d65e08c2d17ce18a49145243a48648de5c78c0d183e30ac5ba87831a6a343455850558d6e244435d87590cee356c8df8e9a8167125401990550a82150c299853d0e9e48dc059883f24e902ce26b928b0bd613ec21292ed00ce19dc24f8c991ab6211c0598369026d48de26b923725e64b5c69f8b8f24760e540f852d7a5e64b5c97ac6c70d96187c53791211fa63a12979c83f24254bc66ad8676a46f17ac27d84250cee019c0348c991ab606b400d861f0dba02342df823d244a0d941ca92372471415626b8f6709ee13e493d806720aa356c0d68759256a1b1c74d851b237e127c4228d4f15354bbe9368abd06f62cda976d213258320fc5ea528ba5d630b4602928b25814bae24f8ec7108d4ba661a8c4116814ad6930884525694b9e5be862f17094b965c8844316ed49e6936844324f14b8e6088c23185e4a346258d62a5af20fc91b52c1985a2de458f837d10954aa65c88c1918422ddc940c7cb18b549ee5e08c2d180a18bc9145279a4f22e1a936d26d16d949e655e8b8aa4db2dc475f8ab0a46f48dc0f89269171d44a65c38b8b22521c1c391524f970e10d45cf523b971e2e9c21a923a89432e2c21a8ba2893f2e3c5ba8443247512560198495093a20dc8e184250d9e128224ec6950bd5125624a85410a7a1ae424e86c90e9e150c24f889124661f8c91fc313103d48ce36686cf1aa13a6e00a815e9c9b1a2c2f5449f8d9e40f474d85ff23ba04f493291e9107e0ef409b8a5f093e393274dc4d71d3548b67158abd2459127601986cf0d9a12746a187e31b4628d224ec0330d9e1b3424e91c3224b1fac51ad12106cd127635c86c9093a4b04615449d8d9a1ae436786c91aa200cc24a874f0d92449442084d70d7217fc8ee84f10fc6220c51a8085016a054c1b3806b05ca127251acfd306d228d452d9211247e48cc4ec8b8b166e251c5175233a47e1e0c4eb8a1b108e35b45c74a35a46648b491f87831469449626b883f0d72) (ReplayFast.packedGroup 6 0x3f5c3638017051e0f7c1f484091c9a2f347898d979b2e2af2789cc2b167a3d545d44e4d981a2ccc7aa8b9e98b7005c5448ea905be207a5c5c01704762a22258c0d30e56024441c82ff21c61d540fb82111c9a3a947eb86c7171507de4f88085010e020c25186c90e4d034e39584fb00d2024441c84f900660bfc87184d718b61d3c35c8f1301a63c940fe821b03ee0f7c1f484091792497c39189d113ae32f450d887309621f2c6c18c188963307c5d18f55166d034e048803305fe438c39584fb18b613e43a791650d723c4c0338f19216e10240ec83df01a61adc1a484b124de0ba43f94f198d721aec871925f0d6e282c544822324a51f665e58b2b172e2f343ec8b649e27432c5054c5b81220bfc35d872b1072438c3aa86b90946084435b8b8b951208d47894a89a506005a507cbb70c522f7242bc7db23dd1fc63b78aad0fe10bfe39584248123024441682fe8db3023436c45eb84162e1a17fc09110621cac980809109f21d2c3a88f1924c63c64048872b09f21d443a5854109f6019c21291650bd64c0401982ff11421c0c0ec885717aa129c62d8b8b1511215e1d08f3885ff3c64048872b09f21d443a5854109f6019c21291650bd64c040198dd710ae0bfc50792a890af215c79cd2f106c13c6641980909c8f42ac7234b299312370c9188f391b3a364c594921b17c12ca66e189891e322ca411485091659316e2538b911832309c59e8b5b16ee4b9411487c118b60db46e54b8b84662d5c5a98b2116022d0411487c106f2110c6e58c5a941f3d445c58233257e2d5c5a98b21168a283c5a051cb948e4774488808b24c92e2e5928b8917262e345a18b7b17161f048e54dd7955a422c6eb4f519726306c6148b3f17563d445bc485790ae0e9c0ed5301a60220b40485301812220c49804a8995122d0a730cc07166a2e845088b529b7b39844924b29977236f459453018066024435c872b09f613e403380690e961d44980888d1066220c8f386cf206e12dc25d83b703b944765e4911d17a54c065bf883317922f4c5e58bcf25ff2cac5cb8b490f1a4292799cf33178502463958090a26b44d449252fd908e4b5e1c68b2a9c9308a47244e1198322f946138c031c222efa955c86322a34afc8a88b42a5534aac6e292a8823f0d7c08f8366975f4b5c660862d175d4bee5be843517294bb69308ea093eb32f443989f51799128643b92ed09414be63f5912106c94bb63e592eca5ef1dfc3fd52eb86d20d22723ce4725d62e2a97ac84707062e5a2bfcb8d04662d5a154c77f0e8a36cc3df87fb0ff205dc2bf82a8a5df02d401f4c7798ee2d5a7c6cf8d17254bb65c4843517414bae6cd8b8ca5932aa44e5430b86160b1a952c29103f54a3601f80410059422e2b4908aa5132d741c18baaa4470af42144f3998262ee479c92230a5549e633b86cd122149de1e7927583360522923cbd1178618b4585523987a60f4416a827ea39b00540a988a4a2a30ff45bd4f1996c62dac5b385cf1e3123360bf88cc84b7096c25a4f1996c63c645b7514784760d9a862cbcb17862f1c8938bac947b062451e503f83a604ca757cb8f1676305c6128ba71ea22dd224eceaf16c9109e1948b748123109c24e809101163f5c488856523f111de65e829796fe11dc5ea40918122109c41b8296816302c401f4eaf885e2e5a74dc837240d0246213849d012200cc26b87530eaa150c41b84fb084a019c33b920702be20dc36686c91d3620e46bf91471072127c443830f11060bb463d8268893f415473e4427884e1aec048849f084e1ae401986b70ea61d542a18eae9e173c2c5e94eaf9e264a445568425107e3abc3b882ed108e0da41af915106e22db45bb90c516e53abe17282dd005e40fa556c76f05d21dda4bfc37107122c0a452c9b300d5109e24f80910ea6150c91c8297084e1b2c0d881a7252218147c2853394be2112213c091093e48e42138aad12fe1b72213c091093e109c3a985410a6648e414b84f12522229401986c71e26187c93a806b050e1dc417691cd108e021492380ed1d5d49d604884270ea614cc2a09239114a4a4430f86c71e2600cc93a80f701da211c93e8369061e12dc0c284bca4eb024424f84270ea614cc2a092392522187c14b883f0c0a1b1c7898033010a25bc754826325ea03ec73181d324874ba4423509f841e09a2789c015213d1a7e6088f130d3d427e88390ff002e427c8d5522d850e48b4042515196b645445a842978bd613ec212806700d20a5a91cc091093e109c3a9854300661b3436486cf25b648e4302883f24861c9c71d52439366490a936c0172539490e36787e712de1dbc3b88883010a087c33a8f9305ba22a405b82691ab20ecc080523989f6109403386770ede1f9c74d522d846a07ea901cb7316ae0dc419e51db92de02128e7cb6b0c4a2d9a8e6c20f03f544967c281370766077a426d071109926ce3f382870ee121a63c68d6c893f024492e803309ae4b6c21391cf241226cc35d86b70d6a244433b92a5107e3c946bf928f093e01444238873144e38ac936871f10d135fe8b491249367135c8e7920925b6497495285fb107e47743a985430a663c948e689b3247235fc9088a5b0e3e356e6258d6c936706b465286c72242356c05a817b007e08d48ed928f093e34fc4d951dba4124bd46ac8369225a439a8e7d2db09ae))) (q (ReplayFast.packedGroup 6 0x1d644dc80190622128c1ef83e9139e258a090c02109a219dc7eb81590e56055401984d7024213943a7806b0252007c10e89cd00320a1418682c6939b162c433c2b307bd0486090802109a219dc7eb81590e56055400f803309ae1d6443383e922ee4b1c4dc80190caa1b74188881f1b46211c1b48269009227344e7c4eb17a62f346cb8bc8939b0fa426b91831e7e13e24dcd2650b1613ac18b806a90cf1cac3ac81550066219c4dbc06b120b13ac4204867862e162c00c8807850a0f7a2c5c5b10b7e207a090c02109a219dc7eb81590e56055400f84d70d6e1ad400c812109ca1d3c035821d050a0c34163812987d2460c7264121804213440ac867702aa007c00e803309ae1d6418884a307be0fa48bb92c702424bc427c4121862208e41788807108e0da41b2826915420484094870289f3490c96344a3850a0ba4774806a82b33f5c8458aad003102ce1878e9a804302cc416802081a7304c6118bb917be307402889771a3d008604884a302b23d647eb83e90166034c01980210b161b3400b87ed0e56213c7548831058213e43a882208fdb2224721458b894605641f484d70b161cac29ecf25246601444398a27144a38ac66992951af907de5ae8b53230a2d52010cf5921c6135c4e689c9010e28140fb86c9141a14f401087ed252a1dfc6258ab483ef3d6448281f689470564059809101a600cc4168f5921c63f5c25186cd2092446c00b47ed939a00843bf80850e8e26e43f689690f7a220c83f88668a7b1cfc3a58889136e272c4dc88830f0614243dd8e3689473d6433b81551fae135c29e81f707be0a24147806b002e1b1c35b872b1e6a3c943a884f120162f245e7920b13a232f490a41f79eb2438c4e684a321c6273c3a381f6920b1d3487189cd139e07de4dc8969147248845034159816620b401980910eda162c0ac83e909ae07dc63589b90042281439589b70e0a1e34482871e83ef00cc048876d0e5607dc39580b3106210922c5c0b30a7b1cfc3a5883109f10566059882d0066024471e80b302b231ac824415982b200cc0488e3d0e562bb40fbd0e30945056601980911c7a02cc39f80910e963d9c87189b70e9a25a44dc84d701a627241038cb713a232f404380851fae4b3403480671bb502ce059809101a600cc0ac90930b1638420acc72b02b200cc04880b30eda422c29e90e30fe21dbc35c887d10de07da29ec03315da02420acc033012202cc3b680d323de42ac019809101661db439580d30eb214f40ac476da19619d46d34159a126162c20b81590fb631ac3b88c5b051a10340354159a12619d41f3828d05261db4035840d0312316c0ac92aea15702cc04880d3006638f485591efa5be162c9414ddb90ae47bc6ed91aaa15702cc04880d3006642ac2c5917a9c23424c33a8da707ce0a34149806b0312497c70892aea1a32bb43f850aba1c63f5c86889f11e2e2722849c67707b21dda708c1b1016d31ae367815d20ba4aba62dcf4f13e102ce635872b18b602cc7084e9b846a0bc2708cc5b01223d6433b81551fae31ac70892a90e56034c01984d70eb242ac8fc883710de0f7c744857317aa226444b821915123d3c2cf86c714d22acc5798b59183e2cec5d38c0d182e3a6c6189185040e089c1fd83f9212648d2855c4d707d21054207806b09e22f547a790aa9d373d3c90d4c5b81223d647eb8c6b1c224aa4395803309ae3a6c3a78c5b07be0a3c00b922b8d8e1adc95a927a98b731ac74d92df0b2201a4395874f1c22034c0488f590cee05547eb92a91e4a00cc26b83e907b210ac18d9233258e4c0c35a86c7002e08d417887bb100a21cc4238a2706d212f40ee91c5245607f462d5303a5e24c069308844a5e3228c4238369097a21140ec8baea46730446118d97185d3a6e39580d301223d6433b81551fae4aa401987591d360f7c744821905122a24919806a9d37135c1f48e9b1c9b39347a78c1f25cb365c6154e9b9eb219dc0aa840b00d613c44204c6b8e561d4c7088091255200cc26b8f590cee3f5c0aa8e9b09ae4824635929507d20f7c144828f00d6005c919c4f124631b1c35b8ea498d728645098e2b197a31ac7d5c05110e538469548091006649e40ad8e111f561b3400b87e3051e08d418882f09f573844048927902b64aa439580d300661d6429e86c90d9a3eac8e180169f571ae493c8155078a135c91987e3051e0f7c1f4923f08560c34178823b090248c46cb8ee51f554b566308adea47f1f8c448923e9c230244954872b0eaa1d4c3648e10893f35fc24f4e11a4f2056c3668017046a055472584f100d6083c70852c7983e30ac6cb8c0ca553024406980331eb24a0e871925f93e2272492f8846a4cb1b1c35b92eca4bf00fc020836906e20d945035231983e2d5474a8b70a4530db402380e1129133666cd87bf19b1384614481fa991b1dfc64687449a33384468c92c69d53220c3668ea90fd9486e618922921572cec6068b59182e307c1038fed0f9642fc6ec4f6b84ae0bc27a8cf6b16e53ce65d0843b16dd3c6646c87669e270ff43a24da7852a0f9a069c83f01a530865cf87831745034e96a80d30a821cac27c44b1846a2a22069c83301a50bfe792925d17921c7c4eb8cef143627dc94a8b3d1832309c6108ba90f7a369a069c72b012220e427c803305fe438c26b80d309621d3c50590cb1d4a) (q (ReplayFast.packedGroup 6 0x3f5c0948159024200cc26b86ad09d61cac07d82ff10a30e9488b42ff97aa4a5c7a88f3917a6082c5e440fb811a1b7480e84cf003a135c07d828589ca01ac17f8285135103ee27e8a8700d2214442988330c3e035c215813b07be03ec172835e8d5b13447eb84d700321b1c39586ad0ea23cd2356c4d11fae006436386ad003e2ca442990968d5b135c27784e71e6913b601084d10cee05547eb8129024200cc61f86cd111a0064356883101fe13b400f8a06987f0c2c01084d10cee05547eb812902b2048401984d7187e316c276925d17aa3c945e7900f144e3f2c5e44c5b89ae00643638c5b0ea21d1c79a4c5b803e2ca41d0909696532f5426b8fab144e38ac594925d1e4a4942594c4d709d23ccc5948bca987f0c2c01084d10cee05547eb812902b200cc26b84ef09ce13ac00c86c71e69281e10e8a0709ca1d5a356c409075a2c8a185c02109a23f5c35b801902b200cc09086b90d6a19dc0aa812909ae0c2c27586ad0ea21d1c92e8a399e4a2f549588faa8d5b1ae426b872b10661ab47d590e7185d1ab692e8a27144a38ac6698a39181e1ab46054a39987e2ac45aa46ad98122d447898b9e89d7135c27784e709d601ac3ab83090d5a28e41f4853c8617135c45084ed06160ed41878e8f0a790c2e276801f10660c2a61fcab11ec22cda591c3df05ba12da185c21d09da135c3ab853d09ca0fa418544ed8e5a13b4503d18306170c2c03546fb850a01aa251c313097504a601084d1025204843a5873f003a30fc27e8067193219da094c121105a048439f874b187e13f4034802109a23f5c591867702aa1bec0198a0709461b1c00c884f106604a462d44a38e9a1b74046884f0945281e37d81210e961cfc01084d102b230fc7eb8b2317aa1d3400f91651e4a0f1401984d7113e20cc50386c700320c4c429881f0f76368c1af848110e6289c715920b1791281e5ea83c50dba023411e8a0722661202503d245144e21cc5038f22987f20c40904b238d9a1fb400c46fb824220b401081210df6134435d874b0e7e20c49268676940f281c5e646fb80421aec35b801902422274268867702aa04a401986b9155a1cfc35a874d0e96135c59186fb106213f40348c3f1066316e21583de987f22741898833103e1eec8988873144e49145e94b23913a1cfc418916510a21c0a12dc39d04b6356244bc31b073a12d224fc3c306c106ae97e8b9682430084268801d006604840d586771fae0564529886f106e1cac41c924d112e2c8c36686c9110e127c3aa4b2389ae3f5c33b924d240e225e4428899112e1d3c5914aed86f62d9255ac8450ddf2eb43178bc6882b32f420a8bd484bb228c93286bb00320c4c63d84bc8357008455a86c90d7206ac37784e909de4bb212bcb651aee2c2a0d5cab50d721b3432a802109a23f5c00c86c9003e0564090801d0cee3264032829b02f6294c523803309ae48fc39581ab09ce3b320d5c7e3027a135c930875906220bc412b825d04be08e41a491e903552ad601084d102b2135c3958ab50ea6139c9034ab58066008409084d102b21cac33b801d193205ec0328fd714a6291c00f84d709422bb43a78ab5043645cc91d4aed89ae00cc010812109a23f5c0ac8677003a294c64c817b0e561284033801f09fa135c3ac8ab5247644b41b488450c4220fc974836106be097c11c928725352ad69498b928943241482084a10e9e12641ca83ab2515241645186b709760c4c00c44a18eb20c6c25d84b511460da41ce927b108e48da20ac4a110e5048601084d10cee0554090872b1fae00cc48286cd0032470c3a9875509ca01ac20a830910de21f451c4a05969226de1038b2a920b00842688121106e1cac0ac84d7240e008426881210e5620e47eb8033120a13942758759136e103c918801917a2490c11c89ce936f008448284eb00d213440ac81211072007c019886f07be0a641728bd1136e273e69f835e936f22649748e7c920b0084268867702aa0484395883902b2135c035841510de20dc44c84fd0e9e2f547a78c1f182e303459d8b590f96081c4398d0d196d048601081210d921cac48286ef8dde392a482c02109a219dc0aa815902421b2435c8fd70d9a00640198ea50e561f8c26b84e709d649843ac806b061228e41f48845258d13e616f82c686170a1418541218242008426881590cee05547eb803309ae1cac3a984e509ce14f403583e9139e0f7a090c02109a205647eb867709f20482402cb7508762e9a27cc817100a055401984d7136e0fa41ec872b09f2258c27284eb24ca00645e682f11792088c6cb921689f3135c1f48817100a00cc27c8905230513e696388a71e9e13e435b8019139b08e417849b7806626dc96083df04ea273479284d7140a30ac60f8c17181a2af43c187cb13a2279c3b34a0587be273426b8a0509ca13ac3ac80ff114e1ad45e68bc9140f2f4c5e18bad227a2f2a502c01f00d60a1400c86c7140a139c9248844940b20fc27e49b7939a205c4028033140a1d3c5038019136e28e61428f6b058d281e26b922a940b273400f8759043a1394273806b2312273e14292310031273639684e909de13b4932806b00320a148c449b9987e0ddc1bd8b268947006418e858a82530b7425141218042134433b8fd702b21cac0aa8033024204a4272806b12c60f7c14282b30b160062094c03309ae) (ReplayFast.packedGroup 6 0x414488f4e4d8aca167217cc2f921e9375634290ea994f135c6ea80208d230ad46534247848e1a4441f8bcc848f1a441238a37907e2f2a123c6910cca1f2c7268247146e2b0c4398a271b8636746488839167932464398a2511b2334c5138e2b228643b455e8d831922160c15681770b4e3cdc8214247908e20e43e58873230a289c1238e2b21da143e41f8bd28997132c2874e4d80a21a44723c83f17913426207886e8d23342441b86909a131ca402887591a122d5478b8b369a1b25f42704d099a1a3c9428f86650f96391c7948cef19a6236490590ed1a12358c6c18c910b060ab40bb8e1512ea25f44c6805f00e2410a725c7cb1e51391e5998f1716a138e63ea8f529c23081c8764e0980a221026edc515008536e658586351759361e1c6838f15fd02ae19484751b0e06640558c549b6727ac514405180a218e2210ca6f084134c6075803e80a320f402846ad8e1e1cda028c0510d5a34c43a4883b1b5736ac6d7d23d108936ae42286b50ddd35f65a3837116c535de5a4837116c934c641d92bc9a330fcc19183ce9a1b2cd478b8b5298e30e1c1c88b008bab20ec5bf452d8a5a14bc2be85d498b720fc5e84c3f97ca18a49174b29964a0dec5af4729967a3c5c5ad40518e52014255cd183235d1dae8c186770ed60f92402c80518592ade0aa842a94a731c46264a3989aa0212503c7e1103d014641a8050920b119c232801690a70f9c178815b002d01463568051120a422c3f885650cea272c429896307c1272e93989a983661d5a482c83d00a21ab484587f10ce215ac429927303664abc00b875b0e924b22429d08b0fe215ac33885651c224342165c56b09aa1dbc2de87f080a31ab41e28051185a30bc165883d16b90b2e6118c1b18521ef43868db914e22bec4298cd311b236cc3a28f131dda38e43b381770af2234c497893905a6094c6e189f9108e1fec1c382cb0601214e4ee89f70e6e1fe442388450a4a0e1c5e08749167d2146698887480a320f4028484f8a2a1352028c0510e921ab47d58a271452370c70988511076213a428cc17177a30946158c1f1c4239445f186b51801213e7d58a271b862ad45e786b524b203fc97a41f7941e2112028c6ad1f56289446c8cd3109e01440fb8c17184a30ac60f870d0e8a1dfc1f4914483ef3eac5138dc3108e3b941b4835f044648740fb8387166a094c59b484f909e4b4c21684532571213e7a784531dc91fbe00c875b802e00542d28f1712d11d5e00a8ce08e8f005c00c8015233e18a44e5473f802e492a396c68d259d1cae93986b38fbe4452356c83d0d59128e22a84a28d5b1d0c41d8bd10d233bbc59546558806218a182c8d712660c122a0c7cb1c1107fe0ff8325044a235229ec6211d4113e63e3806a89df2ea40318b5a89d70b0421544a1982e367460f4499982e2cec6068dab16b1105696383c7974e0ff45ac425d84ba08f2144ce4f1f1909164318bd284372cac1148b6482532ae45c84121977218bc5fe40918632460c163403396562f2c5b2822924a50086019882d0122008433c84d702421cac88e4091806600842cb873f0e960912019c28902521b24010821b012200cc347812109ae481c2748ab517a104a6010821b0d1e04a212ec2e509f100ce1e3802104361a3c63c81210ce6165c019825c878f008410d868f18f2024436686cf110a195400c87e322c1097639584fd0e9e3d9441c92c48437048414484d704ba086c75286c90e56481a10dc0210b2e048412e86b3031a061c0c580650512024400f86730cf200cc26b83c70d921b2c39584fd25c61d3c10d83e109421264975912c878f0484752825d82420a2426b86b904ba481c01086790d72048412e8bd30b2e1a4403586f50de60244142803309d22f441e38b7f17aa1d6c423913506120da425e8b9684bb00842cb869100d61bd437886f301220a1409082890cf200cc26b830d103e1eec12e83c70d721aec5e992e310e62894669835b10c60fa4482425d81220a1401086f30de2165c348806b061a207c17482890d721bd4090867900661cb427482c7078e09745e98415142636ba1e3c0210b2e1a44035867300663d92185d14316a90a2604880210ce22ab414284ed02533a94090c5ff0041024601080330122165c8fb80fb8ce63d948bc40d385120f9a010c121105a04a401084d102b2048400e803309ae03ec06992790d9e3264529806502f61cac18584e70ea20f1c4198f2524ba2f2438f89d9128e2dfc7308b2b169242945cb43c7911a12ec81b8882861749e464c8067048b20c427e40d381f604a401084d102b2048401980d310620914395830b0ea220cc931430b89ae1d5c4288bd517a6391c94b42459062134400e86b50e56459412285410cee32640bd884f0e05091692e84d71471034e26b8285061613b42759209048a1d445ea8f2500a23eac55b853d16fe034c94b8a25078e23646498bc8848b135c2759209003e2ca411e824524cd13b636386cb003113ae00f8747047a13a45948245243d0c2e14284cf09ae13bc2738f350d9618fc96e42ff8b7e1fba142c6b70d76006207dc30b0042134433b81551fae04a40ac81210066135c27680fb0d9a1b2400c88310e560a143a891391e6634648ff89dd1e4a49745e791fd143238ac38f913b17990a1639584d7050a1d5a07dc4ed06160084268867702aa)))) (q (q (ReplayFast.packedGroup 6 0xb1c280861701b6321c5ba85d321e10b1e3108cc10c0e2c6c06380cd1d3e020c0428ce084c72d64284868b0dc230ac38289e115e62acc12187f510e621dc3dd87d7085a322431086530e022c6c5d383c7070210fc46888bb00f626ec4ce893904c625b44c389a70a5a359430b810d021220a416787971495098e3708c2b0cca33bc66990bd189a315c344877b02ca1bdc035409180a2013c3a78091176a098c5da86b51a9a2f6a048c9c9009e1d3c3328747012236ac5138a251c56370c66988450c4218a43178a0d25ce498454d8c0317f6295457183f51c9e1c14653883f058e2d3c365867911d635b430381650ef6031c20d868d1d09283642286210d161ad45078baf17ca2e04382883f194e2d2c3038d6d0d76291c063877b0d1a15ac5064e0999fe036c111802c9b5736ac0488877085a1d1c027874f108a18bc9738a9b1b4234d45ce8b6b076638226d5c0910e8e013c6d588448def0c5c37b4dab90ee10b443987bb0e9e18a435a8b811b4234d45cc8da5187102463a3804f0e9e02446d58845108e18bc9308a9b06d22d3c1c18371173a42145b548019b4e20040ad868c95130a5464a87710ad21dec64f86cb03fa33cc5444ea18ad6106c0aa86970ced36ae41f89c881231d1c4e48051009e1d3c3458adb107e2d8c35a8dab144e370c42288470c4218a45078baf0c0e2d2c38280c7019a0e0c71a806b08362e6435d80909b571d3c3458b6315b621cc43b87bb085a359c6444b6380423d9c8008e348e8f2724027874f177e36ac5be883f168e1d1c5b18a2519a621144238d6d0c42498454d83831afa1b2c3bd80f3172a1a3473fd031250d2d8e5be88771a6a10b497d8b63108a0e749308a9b0d8e1b2c97c823923891d1e3a7883f168e2df45db870515aa292433286e10d161adc73f8a27144a38ac6e18cd31c9e329c42288471ada35841fa862107121dec47586b50d76181c58481650e8e1a34063841b010939fe3a78b7d10e621dc69a87bb085a4bec6d28b629b57013c3a789c9107e36ac5a38845108e498454d8369070635f40798cf9172938269308f3f153536ae3a78adb108e2d1c1c18d7d172a114c14247018636228c8c184bb0e02075c7744c898c0e45ec6449183222527264e48bd09b4b0e7418d874f15b6228c25e84b703ae07440ec806b1dd2012416085df04d208e43f54d91840248e2673c3f51cfd2b6e2f28ea09393013c3a78daa901f1e1c6258cae8edb0a34877828b13e11dae65788ca8d1b423c34680168eb7007c8d0468d8fbe25ba24ccbbf1a96300a20dc56b09aa369474e42c7970a35845a7428b841e0a2c16344118766076425f42639a962fe2091c5652195024635b841b0246272418b828d00421044451840b0122098c25f84b703b2114c4bf884688371cac00b44118bca1a32091c411062e0a3410a82c6809f2b6c0278051181a199461584a1009e1d6c5c78c2b00a21264407880b0ef630343ac87a11c6a048c62d81f082472e3c89b8ba71676305c39681d7216e196c58d812316b20fcc86f4123971e106c6c884bf09762dd41b4842d024634d23adc04f18560144606876d009e30ac24c877b167601446068c170f4238d43cf8bd122f220fc5ac876b1bba1d6c5d34999832e1ba2123c999048d126624c8adb906e2b6a24cc04f00a230343328c2b093212823b6c6650943305c60f87cb15e629a464888731b8a12823adcc4b18ad12660278c2b00a2008459d8c0d0eb23ce45ac82071c121db424c8b8f03e20fcc191864f0d163c4c3038a27017225041a044998eda01443ac804f1e722cec6068b591c123cdc6158c170e0a2bcc534851f2016460c600875b144e28947158cd309320814762905300be25f427084c7121e0c848bd845316e91db60288759009e3ce459d8c0d16b2081c6158ba7078e3bcc6738b8f20163d8436c90370dba06cc0d8876d20f140de45385690fba17742c5877505664892807ced5236e27c27b0c6cb0d8e3d82805c6b70d763d8639587569eab057436383e70d960a4c00a4f53a1121ba2704cf391c113c4e43b8f1300622e3a789c5e71d42460c78988769ea3432c71e85652305339e5d38b75100a339c6f24f39907e2b6a71fc7d50a1a1cda56dc04f17a1203622a84570ead174e23384650ead091e62785d3037a1ba208ec20518962b6a027c0510eb2091c0278f37023a1e84405880d1c6a45e479c883f03e245e471f92130ed705543b54f398c9e1c0c0eb9212823b01443ac8247009e3cdc08e92131e7220fc0f88b2523063b94229917a8eb721dc216875a9e73091c027811d242620fc0f88845108e3b941c38c7114b6421c5a1475b9e6e0a168c1917a823b008402887590bce193c34586b70c0e1ad435d883f023a1f7c142875a823b435c4b7876f0a9215ac33a804d023a4b8279bc79f0aca178c27886930b393cd641f8b449e2710b48bd4eef8b461cda027cb2b1eaa013c5cb884706d20dec1c3839116ca2d24585884518623cfc36391a68967265c2e9438da30612ca027c051048e1d642f38ea1108e0da41c6838707222e5c5a48b0b009e228c83781d9216e12fc18c872c9dd338d427c4ecd8fbe0c4c22a914b09753aa664e8c789d431e7c010868c95b71e5c56d4421872a145c28a91a70841089e11387d714ed3a3e2c3871e8d1b1e7c2b2868d0b39393e6698cef0f2a) (q (ReplayFast.packedGroup 6 0xfa420288eb08a646bc2b983df096a0acc3f4469f96ba1b846148c11185e1e3460d8a7115f61994677869f19d20824669886110be10142c188ea89df4b0404fc04f00a24a4404f8a0d09de30cc42244ef813e014450684ef009e4a443a9875514922114423862114ea2b240258dbf01e6073430f90310d8e006400a8a36949301447238a0d813e013c0289291141a29244228aa504161d1c3128c02954b2fec3128bdc951320fc6184a4997fe35145f04a0d809e027c277805125221d4c3aa8a0d14922a244228aa50416300c3198b1c954b2fec3198b149513014402787550ea64a44277809f141a29245448b5b108e0dc45bb80f30d8e1b2c81891069513082c5a9884706e22dbc07986c70d9640c487f4a4997fe2d5c524819316312926325804b108e0dc45b980f31b7e069c363861f2062005428a8a37802e010a506c83f1e150aa61058bfe813f13bc027805125221d4c3aa86650dc2027c52c8ae71816301c60787c10d6a2f6c4398847144a28a41b48cd31c262114310862d17920aa45898c09107e076402586b7159204ec09c80cd01de4484187845b047212d413483e922ee0b0443084290ef63d424e4c389108d027e37084ef009e014494887530eaa199404f8aeb14ba305460c878d0d6a2f745068b53108a211c310862d06d20dc458a8b6f03b2012c09c80ef139221cc5128a2919a6384c42f8861195e05dc8f949c98f761adc4e490fe941b28dc04fc4ef009e014494887530eaa1c1404f8c270f822114423862106d21ad43a38bd30c5a2c7441f81d900962d6c09c837116ee03bc4398a271c56370c6538d0319fa13fc11185491ab2176c22d9120935308d48dc409f8e0a13bc027805125221d4c3aa820b13521a2c3278845108e0da45068873144e38ac6e18ca714ee181c111883f16ae1adc1c4837116322dcc0638d1506c6356422d809e941b0da432787bb0d6e1ad435d87470c5a2c6441f81d9009604e471391211393116c11c830f05e200bc13444ef809e014494889c9107e28342778b9f00c62d42277c4ef04162e940318b568edb1db45e44a0d96a6018c5d04a0387062c024e4cbcb00a22f244d4c04f0edb2f3c1058bd28e8f2f841058be4809f013c61687470e9e2f043b68d4b180922ee1ce845306c9203605480c09003207c67687748edb013c61687470e9e2f0435a927e8e8f013c979804f17a91bde61685d397aa211c41f92888943055433b85b7094114b60d98f6e894320341f04499891a055420dc2e707c10fd619188c487530c4c3ef914a84ff006450142639c6a1f7c76f41f787520854134404f809e20dc4e44199873a2be4537928c82432e041918b4a81232e141918b4e809f01443328091009e30342508c2a809f0244028804f0e9e19940cc8121176a211431786b517f104863328051009e1d3c048819902421ad424c41218cca0144027874f012206640908bb7108a18bc35a8bfa82432114332804f0e9e02441318051033207dc5138e2b1b86048455e85231b3907de43987cb02431ad4090419984fe066479188bf243106660cc81f684ff30fc5df419984c635345ef8a5115ba0662131ca4915aa2ee40ccc7cb10e63244906409180a2013c3a789c9012229a45598af3182e30345de8c2b0e0a27841318c010a5a2e3c13f8be324c2142420d8a27144a38ac6948dc319a6257437b90bd1fca185c1fa83f7107e1f5c6368b59189e066492d441b8a121c144f08af3156629a443b8da11a6a10b437b8ba716ea269c4ee8e090c2d09fe048852d171e098c600804f0e9e2ef46158c1700a2303438289e115e62acc53489c90eba199430485d30836289c5128e2b19a6257437b90bd07ea0fdc46988b9125e09fc380c83f16b109fe47e832324b6346448780af029217dc03a800b04fd106e600874f177a305c38289e115e62acc53488771b4234d42168ba716ea0e745378f3f15361bdc4e089dd0b92339c50c8e2b15f227c42b58aa50cee2334653841a8def33bc66990bd19cd174e5c7867922f21a5c89a8ba70ba62894669883f25a1174e3d0887310ee34d43dd842d16ea3ddc1ce8a6f13e215ac74e452d8122098c600804f0e9e2ef46158c1700a2303438289e115e62acc53489c90a5a289c5128e2b1a52370c6698ca7217a3a842e986f717c6498441f8fe5224e14045ac87d70be23b1465788cf119622cc46b81e3032227c436c92ae8def27240488c1700a23034382852d144e370c7158ca71d421bdc7aa89f110020b1a37bc0910dee1f743ef89a88def013c02889c9012230ac2968a2519a6305c6068705144e370c7158ca71d42174c131874f177a2a244f886cb21c61b1c55485650bd22034188883f174e4ab48418b588ba719e48bc88630f420c5c1f4876c8a5b098c04889c9009e1d3c028887310ee1eec21682c702ba3d547b286d922f24abc5b190e3036220fc2b290f30cc63222163ced5201e27c43d08e350ad645e48004263809e1d3c0488bbd1856305c0288c0d0e0a1ad45f18263171e0b1c5138a251c56370c669895d217a347c3dd8b8f0dc22bcc534866518b62d641f9832325a232bc6b688eb0ef63c02163c87310ee368469a87bb085a2e9c6d28b7484c7013c3a78091177a305c02889c90d6a2f8c284868b0d6e2b6c606870513c22bcc5348b63107e098c5138d291b8633fc68f8ea10f76) (ReplayFast.packedGroup 6 0x3fde1b68a568aff15fc6144fef85d609027f2cc270f8230ba7bbc76d17a937ce5e38df317853a366e18d29178e3f945e145c58b8a217a4c4c5eb172501165e38bcf175a2e5c2e7878d0a1243dc50c8a1b1c5626246e18e1319d214bc67f8d9503fa011474645eb8bd62e327b7cb2b16ca086c5a48a0524522c2a7b5ca4d15b22a545958b49140a2c2c1f983851c5e408c49e4f618c562c2a24ace7b09293d466258ab09e732dfc5e68b6517922cac5a487831a6534966928b7e9e470c8c89c4f139e4a347c6418a2925953c2e5e687cb17a93c1e8de924098d72e5c5d68b6518d62caa782c36d16b13c0662d8b589de7118423187569dd30ca41f690f7085e471a740c2f70f8a3a0276fc4e10b9a1ffa76bcbc91dae2f2a706cbcb152a2b645e18e0d16c93b5e3de90ce9d1f160c7474ea19e0e2d4274fcb7d1a9a2e02749c83b156939fe4b791cd010933963868ce49c9b2e5c723cc4916c9382697c80ef21e106960d281af0271375e1b891ce9b570c5425a41a383460d82092c83f16a5027e04f812517a13696114870d112a404240ac815182d31ae2848e49190a36124e5c7e325f10b5e5e5821b04ad049641d804f013e049416b8e3b08d6470a405c6731ec90b5e092809f009e38ec16b88911c850b5e04f804f024a38ec40582c90d921ae462d8ba71856303460f8783182e2d641e38c57258e28647158d291b863d0c16b8b3a90171cac71a815520b90b1e71d87e308d60b1c07d8c6a805333bc66988d90051049604f8ff5013e013c09288911396013c092809f08c611844054d3386520fcc8704b639c6a423a092c04f0d72027c0928bd0939738ec40bc7e3110520567248b7490171b343ab4125824a027c6158c0d171e2e9c1f68d83143238ac6e18d291282365c3c18c17009e1b2471d82c9102a0b5e5f18af3156629a4121874f177a49842848d2109b6359467f86170f9a17c416b875b990e0202092c09f171e013c60f87db024a1d6c441480187da334c4ae90f7079e1dec739475b813e013c71d86cd0d922f8c3ed8c01174e30ac6068c1715e62acc534846f05c20b9c5ba875b129625b44d389c113ba392459d874f177a200493085091aca14043bd8e350b9233fc30b85f11a3a0594116835113ae22b476b8c9f054e232a3adc09f009e1b346158cd321ee1dec4e54125809e027c60f87db182e30344058d3313ba1b3c364887f1c761a340928759107e202c367868d00421f6c211821d144605645b1412597c6205c405874f177a142467f822305e20a1c8bc875b024934ce40587db171e30ac5d38cd3127e249433c81590d921b3c43f8e3b0d1a049440acb3b14221c02092c81510160084726874f107e108c092409f809e1ae404f8a67009d33869088844813f013c35c8ce1009e027c364883f1dca350c36686cf0fc634ca6b3c7e32175338602786c90e9e4c0255ec387145d05de234918b219100a66b18abd1b061e0c87680290b060fa40bb82ad07be232c13a898d0ece41143b44cc1907e490a648ca11165532265e58bc31c1e2eb263cc7e318d311bc4414c3f97a629d65bf8bc9179a1e0c53a4b6d96662e7c7248b6c98670ecc25e4adb88d63b54042409f809e1b2404f86b915b64c02575d2bf10c1198e44890ba824b0214575806b02a60324303818f0cc6049405b4aeb902e2bac1438f6a96c73cdc0428aeb00d6054c0648607031e195c0f04aeb850e462256dc74f1e9d05662b58158813f20fc04f4aa991061b348d44a75a1ee2e5a04fc04f013e299e3648e92946f1b3c00a4a0d81da00fa04fc6b9009d01466418e130f8a29dc16687fa809f013c7b4809e809f014404f804f1ff925c64b8909a809f027c0278ff48fe320dc2e9c84509df2c2c3198bc6809f013c277809f106e2d242e988468f4b0e3c423469994ce21122e9c389161512965a78633160110965a1838916090b2e17281f90481013e0278a7482fb3c14794404f813e013c7fb4061906e30c2027cd67009e01443aa8753013e28dc030804b106e1f045e6877d0ba639ea030cd6700a2013c3a9809f141a0184028804f0eaa1d4c04f8a0d15520ecc025869905961e8c62f81d3108a04ec09c80cd02fa30c4363831f0cee109483442cb8d32014402787550ea6027c5068aa9009613bc010883710de0b2c6eb908b2232152428e88471aee36fc07984a521e11a66028804f0eaa1d4c04f8a0d15521a5463c87a5062a0a2c7498051009e1d543a98a0d009613bc4238d771b7e03cc0e68e7e80c3330c03086990aca00842ce85d70fe12aa61d9804b1136076432d8d530d6a1adc35d8e2723c24482506ca0d14e9174e5138a291c56370c70985d294eb3fd404f4a4985820af41344a37813e013c7f74a0d813e20dc277869fa5ea2d222e9c7f90b821c143e08ca718d115ce5d0838316a513be41c809f80a2013c948809f0ae630149608b5d09de064c58f44ef813e014402792910ae61d5427792c1108a4a3c39980f30d8e1b2c81891aa89df027c027805125222eac277806316b915ce04f8c2f009e30a40288c1118364a443aa82430ea619943708845108e18841b485d309de2d74947838906e22c7c0ec804b0d6a04ec5f3869f13ba0da43c68705157629c42b98a191c5633a41008333121e182c2f885ef19fe1cdc45787c520ed15ce5388afb1ada32bc430885f1726))) (q (ReplayFast.packedGroup 6 0xf9c7b286770856019c0c480b71f393c4e5e18bcb172e2d947858bad08763c4a7e7cbab16f20dac19083fd1822306c59f9227197e1dec3954f9d9f3a15bc00f82989f3b15ac14a80829f37210c74687ed8fda1b34367873e8e8f1d1c5ed4f6ba2522dda79cc65d1c4d3c1e8668b9e9dfb0ca477e4e8d9d1a2f42781c27304de0b7c1204e8d9d1a44e275cc925038a3e6a40bc46f102d3a360228bd09cef228c189879b0fbe206a6f9c3a3237534961da8e768e6b1cd48164045808a2f2a1dcc74d077101165bf882d00890bee32c8fce808b011435c86b70d760cbc69282fa9b9328f43a586590bce00446abc04d21b128f6450904103b20edc32e8a7f0e9a2a1c713813b027203ac89080d70626116c51e4d258e7e2f4c5ea8d25105e1db2692cec10626228438c8d251aae41040ec83b70cba1d3425e8a8708b6389a6abc7190092355c3a68d3c9aaf2eb45e18f611ed534f61da8eb90021349618988a10e961964737885900221f7c1d08f3885f71b8433282fa99bb22743a585e71a79242e188890a85f70c8c5cb8ad9149a2f545e983eb226a10d489b8da10b0e2894669895d05f5011602289cb93962f2a635c89f076a0c6c4bc86dd03663a8a628c82118a2206a4e5c7051d8101160228bca8fa728946d04045808a2f0c63587d3065e2dfc5e78bd50f8221cc5138a251d1a334c5d6882d1a4a4af436e89cb19b934965e983f31ada4a643bd908a99bb06cc0d8832f257a33746924c6b8d9e1b343e98c6a9a2311848844c6b911a2dfc39f846111061eec3f3882d179a0c8c54a8a4d17862f3c5e983f3191a1dfc6f9929904f6286450d8e2b121e27ac6c68ce512ea385438f8f868fa72dfc19787d318d529fe1db865f1f391f4e1db889f14fe07c418d874d12f21b740d987d298d70cbc53f889f178637240f8831b0e9a25e48a986dc94ff1b34367873f08c2205e44488169397197c02587511db21b740d881a71aad21f61b58de5067a080478a44958f7a2f32040c79b24e501167818b7f092a1b34040832f179e29fc4e5882f179e2e5c8088bc91ffa1e34022929f2002197c70d804b09ae21f42a6855121ae2aa62ca831e93972e5c19792bf1f0e2c2c1c08c590f1a3a0450c8a1d143e3ad44a089c7118608244e54a7f952a29345e38bc3179e0cbc95f9043253234445e68a1914361dfc3de8e2b13d63394646827b1b1a25d470a871f1d81272e54a8a4d178e189c5858381038a35cc7ba8a7f0dd502065bf8081092b0c8c3328b9717aa2b645e18bc7149a44d46d09137086a19e42c38687144e28944878cd312ba17c492d8fc5027a232c33b88f70b6e05240c886dc8103020436686cf065e1252485c74d1035125644487db11061254485847305c220bc5e489cb0e9a1d2c63549cb903620843bd8c511c36402a24ac7db22162aa47834081810212544178a7481031b34367882f010102ae2f7850b1c6502061918a751432284c50f8e2b1282371c6e1890f1186256c444832f257e2e5c56c8bc3178e293454a8bcd179228442f785f11656272c70d8bad0a12383c67f90ed0f9a0b6405581e50101272e5cb888920c22c2c1d289df085a272c4414217862a085c85d499b93d6243223ac65b0bce266a219c43308e91f4e0e684bc8fa31f4c3e8508188be4202875c04b21d538268ce8e08a1cf44848735033a066087a011c0930045104e3708076856f06cc15b425588260952784c35501ca038c8f841719e1205c2706ca4d1c19128620684a09d73228c75c50eb8cae449239ac0390e6938261d78e08a1cf1fac8fa5033805e40ca870c8391f2d00c643880309a5714346954305812a0c12591c4551645232604491688047008c46442b781120ada37ec8a322b501e6197807887531bf41d450df8c02472a868d1b3026935ee1918d7a84c701941314adb8fce2b6a0fbc31503ed07fe38881fe9a370c8c68d50cf873a4782860c623214d34e63258d389f63179c8974289878a0a22620c32f18812ebe4218bae94d702347d841a183424302268c4d114d5430e16290c2a1770ecc88050ab837a1b9a84bc7c3189d424e21e90f8a10b1f3c1179256a107029491c507fa0424aaa83ccf25136941865e18b97161636245b24fdd904616cc2f44ad79fba25ac56b5053867a0fd449e4d11979e2f346889298a0a3368c1384d8d8be23632746c7c11d1934965e58bd516922d945e78d2516161f048308ad69b932f545a48b651a4a2c2c69a8dc915ad412632e83b8876319741d8885887730ee442c50458e1a408224aca13197a12545ea504396922e5c1f6925525320fd45094b03960e10bc581490b893a2d945cb8b0b06ea2f1c5e18b9716ca2c2c485896b1b114106450865d076e21626c4c32906ea36227b5cbad17862f542848f6a9d730c6c138827303ea45dc10f84bf05863ae281bc7051296253c6e389b51906289c2f785f11c7e33fc72b8c5485f73f1417d83d094af2f245a48bcf14ae2caa808cb7f17922f1c5cb8b49179e3ff462c83a50772287c24e901116153dce8108c589c930ca47b98e489eef3ddc5e542a998062fe45fd82a91809059e0b3918698d72dfc5e48bc30e0a31aa808c8c31fb93f7e5a8877d16a93cb67968fdea01f38ac64f40ab885e02aa805cb7f16922cac6998b64a0032f243a88ffd979e4bfc5bf404597923ccc5e1804516fd) (q (ReplayFast.packedGroup 6 0x227435b86bb09da0b5c32c874b0bce216486c847b04ce0eec09782fb10161cb2133c74b08f63ff413342d789da00cc35d86b7208620bc4199139105a12347838bd305ae3c4c359872b085a1dec71a83dd07d21262246c4ed00661aec35b9043113a20bc416874d1b96012439f8311091a13ac23d91eb20be1794136890b05861eda275c3110e9a20bc419882d09d63a1480d890a891b1acc3958293085a1dec71a8bd317aa3d5424644ed80661adc821889d09da19643a585e710b241d486c44ed8066410c3328f0721de1194416882f1e4a2f4c5e58ad91f0e2f3478584ed19113a1618884eb103635ac74287b69b9722743a69048956f0e946c2485390a60f7c1f382bd156d208645086591a4a41046ab42678e96099c39f882110460ba480d894e88f7417c6e5847a9ffb1d2c133873f0fbe20827e7c70d0ecd3dbe5b28b4906422f0c5e58bad1ede2f2269ec89d0e9a34f482480489eab0fa41eec3dd10ed3ce685483e69e0f1adc35d873e9deb0b0c10f4807900e01aa742c905100d13ae044808d05d2368c1f383df04da05542754dcb85c2208261fcb8717122e4c5c6820b1721308e1db81d91e712b9e65e8e568e8f1d1c5ee4a75962a2c641058b1293eb3c1c5d0412396f23dac5b740d986420dac102403382461b2409180d9006620cc4fa86492086004496249f59066048c01986cb0d8e036482192c5113e0ed4008831b0e9a1934628804920a111e65a98b5d16b6453c5a841dd8626116c0ee447780ce01943dc429785da1de2019c47908ee0a5c01948559e162f2a019c03317a91f6652c8aa315ce31ba276c02913b911e606c812320861b1c36584ed08f2282c00b84550d6511e636586c71eaa115400a447781fe036214bc0d908a620b409183a119f203e41af8f3f105e1b1c97c82df05ca0f9c4fe84bd113e3dda06cc12301b220cc4168479105e44e43659043052e30fc23b8a12852f2f4c3ec8a25052d1f66669895d23fa4aac3bd867916fe1a340ac82891a32282c13a917d0ee111e641980d9258a20b441791390246036436586c7074a11e411c835f0fb22f545e989f514e91f66216847917aa2f4c77a927288f311e497c46d98622186e11c827081b3410c091861b105a44e4419882f01b21f6216bc855185d0366416882f106644e482182d70e96048c324861b0db201347e78dcb08ca036474285150a9a135c7fe8bab185e308c60883fd1b2d3ff65e989f5202247f41fe885d1746358c5cf49f593ea284a742d1031d0a18748a34fcfa1de372a20dc41b07c913b62b584ed0fbe418a16bc61b2086048c4169139106620bc16b87d99f9e2f543ec8f869f9f2f4c36386cb1ffa21567e791aa85af186c82181230db20b5c5cb882f105a2f4c89c83fd175a404450c88332272293456c8a951f0e2c2c502879085af048c36386cb21de372c2768017002a215416b50ef88ca1aca86bc82310320b8c18e50cd8f062d5281bc0f92241186e30d8bd4a0232184805cbcd0f062f2230dc61b105e410c416900b22722e5c5e48bcd16ca2f4c1fe8d8308760462805c82d024644e436386cb1ffb2e5c5b28bd30e7e10ec3958ef58ef63ff230dc123074a36146e583a51b0a186a746cbad0c622c2a743c54f0a9a164418f4e0d972e2c2c1ba8b649a6f2e5c69b8b48998f0e94743461b8d8e1b2c30d87eb198d372e36386cb25b1361623291169aeb4adc6ce4d3786d635d206cc15d0db203dc23280b707c2062406c4c6b858208824a7c3df120b0b1421547ed81e634da36cc0f3074e3cfc363890500550b5e01f804106c5048e0918bc283bb12f425b818503b90a166e58874840b3bd44314123a016210c74687ed1796048c36c88431d1a081407f9010840b048c36c88431d1a114c1d0835f04462f348c28bd4824720bc36c900b105a048c5e5913918d6293456c8a95178e2f245e98b2b17aa2d94382836d06420a1453f862705ae252c4a78dc719de320c5138e59040a374472b8e38850b2d941908bc706da1c1454a8ad9149a3ccc5d680ab0a12278481b8d851c1a27746418dc3089633bc5148e59040a38e443941238db2210c746845307420d7c142879f02464194635c74d18d5402e419882f0db2210c7469043111a116436788830d9a368c805882d078a2f2c56c8a9501fe2d245e48bcf17a62cac2278b64a11f20b47bb5011979a40445ea5043905a40b64178f76a023086c8c2500b8742378a36cc8330db1400656d86cf002d38b63f591211c5a42e2248cf6505310bde21b82f709211ab628586ac8993142c26487368e6b0c841b5873513a91b6641786d89df72cac1bf8b6504360c8481646d9905a1b645a44adb95b6057482e4adb8fce0a4c56d856b0ef11b665e986d91eee1b644218e8d17862f2c5e48efb179d3e6e23587e722293bee3c68b9707fa1c1454a8ad9149a3a0462c8a191c563d0c6748b2b04023bec5b28469074a378c1b082390d9a1b3c8904efb9b86371c1909057121e17bc2f8901311661cdc3e188da9dab0d8488783669a5f250443e4b6390ee21cc21687bb1da92756190843b1df51b6641691391f361b645ea85b710863a346978b63211e05543bd867713aa0f842168bd31ffb04648fe4d2f97a62f2c5e48b971e162f341fe88731a5e360a7cec32122551b667cd882d10863a3436e86d90b5606b40d881b313aa) (ReplayFast.packedGroup 6 0x1b24011851f005219e434a8c2b1ac6286450d8a131c56370c70984c909322e3a264c831202238ea014c83101a22d6460f8c010d92008c28f8029171e20dc61591c11432286c5098e2b1b86384c24cc3f3181a30943be870717c62acc5348c171b2e1c843de8eb3099213842be8974805320c40688b59183e303461287070d922f8c6008e3b15e6008c28f8665078a11ac41b8c2b09321eec1748c17101e00a41ef89dd13ee0fa43568a771ec6365c8c084e105a61286498897c893320c46128e3b08d630ac2808831182e1ef4606877d1c7611ac24c870715e61b3c3668665094227c4014828f18e602cc4ee8c6b191629da280c8310a01128660b87bd0efa1c1c5798665094200a44ee89f714ee1cdc3fd822309fe0bcc26a82f10ac21bea24cc7071a26438c0ae82750aa60f843b483e913d6286c6c140d1907e20c406886cf0d9a368c44086c9139e1262403c8471e9e35fc61b40d1907e034433986c91062201c4228a5f018e126407580b6900f1b3c36686c9100e3c1c936480781a21a543648831093211bc44188a9108a296c8408f1704723b4a24cc84514b6375c42340d18d9e1b3436480d1093115f63838db307e9034641f80d08a73134c73345378b0615f437240d181a21b3c3648023106214e429b90df23ba054c05a875b21d614ca3adc84706d23b9c771846106c114de29c86c9004620c429b4727804620c41b3807f215214bc88c86768a7320dc06886cf0d9a1b2401188310a7217ec0af8f13108a297c52d804b1e2e3b447b7453990621b2429980d10d9a1b2401188310cae181c52391190cae1c9c2b784d30a711c9e88c86570ac214ee73385398a8e152402587548a5f1d54026854a81a31b3c36686c901a21266783872681a320fc297846b01a2460c24c880681a311ac41886c9004613c406886770ac20f9c14780850a6f0f6429944e396aa2d5c3a28b5a87b3031c32b860681a311ac29780692066008c2788883106220dc27186cf0d9a1b2433a815d01a2135451c808507b22e2c0598ee481a313c42ce85c100ce497427f85390a7614dc30380d1108a296c5528f17118e0f7c1f484a90eb636147ec87291be22cda463c27505ca0b741368fd90e52479459b475b895212bc713452f906220dc23585019152220a271c8370f610ffe5088b3a81c336344da402380461ae4366883120a238ec0708c25013e3142070c83120a22ef435c8c010b9e305c3ad8e3b15b62e3c3648be30a120b24011883718562bcc5598a6908fe49841ff80e10e010ffe4c389851316334c6938fe3138a3f0c30b87c3142e1baa070c3230156173c56286870d0a1424295852f07fe28645098a1d1a523f8c4e386170f8603821ffcfb51ada233c3c6877309c502ae38780aa821b49d41e940e18dd606540868906804720c43ad86cd0d72008c3ed90511c760b1c41b8c2b0d9220fc04f8c17171e03845ac427f85ba1dc2070c323177a2f8c2848af3156629a4930883b181a1c1471980e10ef609fc68e89d7217909fe3bd8e351a3a05944eb872104123722070caad0ee233b416e881c806b09fc8cf8a0919521692011c8310d921ae4930875b20a229a45598af3177a38ec6008c1717c62e9c61282c915b614242e78b8f0a0214bc41b88a91856442c7578243107e2dd41948ba7085e30ac5798a6916b22b1462086850d0e0ffc6368023118e25ac070803487ff3ed483e83fe8a03173c2848985131632846938fe3138a359428086170f861bac41285f1032a071439d8c871c61417e1cc83609e8730dc4234df9972a0e0c5a3475b9bf220dc35c86cf0d9a1b24418809f20a21d5c1648c51107630045f18bbd24c220fc3ad4c518fc622441898c508eb72e9c60b8c0d1ffa142460f870d18562bcc5598a6916b20f1c62b92c71432284c26d8e2b1a52370c7a18fe321da449c30b873b0f9a07942f8875aa0a320c436486b9260128e636686cf18e611ac20d815d07c20f7c33a8a39053131ce00b828f18e60f7a6fcc83b1bf1412e5a983f31831412625c9223097937ce2378df29bf320c436486b924c220dc92e8845177a2f8c60f8c01184a37e460b5043a3060f82774cba71dd22dd21adc93f19a60d6c9428c0e82bf00848ee901b02bd3fde6068c2b16762e3c5ba8ff716b13e267c48b84a02311ac07d4ffd983e30343c18c2a9fb330945ab8f1716713dbe6008b4f1e2e2cc2581cb0316093d560e1848e9e273f647434f0ba1520d9a783c6cd0d9e006206cc3fd01b13a167158ce89cc3005400c803c9be31ef47344dc9919636ce1008d8c9ad3129c5c08b5f160a2d0c07081c512d50c26143830905e134be1b583ed1ada292c7748a1902d234ba644ca1919a634a46b48eca980703840e28ad7885e25aa51ecb911752300c5bb8b1d16b62b5c5f2497b9ece1de24b5c35512d646d2485ce611711202e2c9831e8e5b37c443944fd8b2e13f2359c2b30531124624883e689db410445086590a9e3494026425784ae2f0a246c28d0f421dc216bc06712f5099e3b28db310e9011601986b9006644e413386b50089099e01986b5105e20cc416803304ce0b5c35b86bb091a37247bb44eb8a12412a246c82f106620b47bb8d3d147a3dba16bc0331142114c1d08cf906be0b5c35b86bb25f10eee8c184b885af0b9416f83e7097a07648544267905e20cc41680332086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8436780150082008c1ec80290fc6007400d86c9106202cc237821d215219dc2b780690bc6027c733829b0a96097c026421d88de0872059c6cd00421b3c00a804100460f6436488371062129c05980d398022d645c78c2b17c62e9c5ba8b1b1882300a059c6cd00421b3c00a831f00830074014883700460574871846b07c215bc2f1858f247e0b5a010c83f0d9e1b3436488311aa2008c02084e709ea20c401488370d921f8c04280210cf21a5c8bc86730c020c34141815f01a608ec44884610166027c40d877b1dca2d645c78c0d18562dd459d8d33182d08ee80e826514be0efc11d835b129621345c78be3174e09745ba423b861a1d3c11a820f04d5034e23580d282bf11bc11d82f0804300a43f186630082477409e802309ce021427a8831106e1b240108aa114be057c1c583bd909a2e3c6158ffd1dd10e2e237914682bf20c43648a5f00521f8c01184f509ae1b3c3668837078a11ac639828f07d2214c111823b046a0e2c24085fd183e30345f18b75163632246c140218082477401184e7010a00a427a84d7106220dc36786c90042437c0af8c9902f6099429c8f4f0613105461542658cae2a3c09a8f8500960ef2010c0230cae00a43f186cf0d9a1b2441b883108d631cc0aa828f120a10ac80e885300420c3411d8235103a0ef429f8e2680831b3c36686c90052008c41880411c763c1c00b8a63002e398402185a51e2e25a43a7854d0cae0c22020c83b00521f8c3318023005201047928831013e1b2434b8679106e1b3c132849f14d22acc60f8c0116b22e3c6068c2b17c63ff45d38c171ac60c8c83f85ef0be2429450c8b3b1b8e15845ba853914be126458d456186463624697449f9e9e127c29c8aa10af9127e24f85fc8a730e8c02586d8893f195c80e8a8f0c0643ac1de813484cb4044020c0290fc6198c01488310046027c364883704ca010418f8b59171e30ac5f18ffd174e2dd46208d7b1ada02e450c86071b8e195c12ecd8916350106014883708461f8c3648023106211bc4418041154208762be849e8083195c3038a47019a047c29c823b008208e42a3821d0ac2204412e806a863f00a4418809f0d92008c18f85fd94be213220dc26b005e0bc218fc6570c0e291c29c831e84cb0b2441888370d92008c13286070c42195c550841b14d22bcc60f8b59181a30ac5f18ffd174e0f1c60b8b1b1b06286471589411b8e34a46ee9171167615f45ba8de520ae3b2c10090128837008c13286070d92195c550862108d6106c1f382e506ce213220dc6c9004609943038657154211ac36786cd1062106c6bf849e8837008c13286070cae1884426426584ca3f44856841a84cb11ac41b80cd04ca3dc420d431f8a9a012c7a74265906220dc364846b0172099460f8b59181a30ac7fe83c7182e360c50c8e2b1bba2cec4648b7518820c8452542658d9211ac36786cd100d097e18889cc80531ae401440c996da2e1a014c83f04be008c06484f109ea00a441886c90d9a1b3c18f801515b61f9c41b85fb0c0a290c33a80b704ca03ac37d87551aad099626b84f5106e09942fd84f1063e040467084d704ca211452d8aa50e0a1c9c86c804b0bf91c9e0108ca70ef6275c50d884706e22ddc6b68b5e8a03012c86c4265984a3034615878d0ef9097e01180c909ce13d401488310d921b3436788370bfe17ec39387b914be14043f3826504be1d540268f128f7320c401480c909ae008c27a84e7106e1c9c30285fb0d9e1b3436484f1118e3c4c01e804b002e0a443f387710ef61ee4161877d254a08ec77248c789e2139c27a80210eaa1ee41618065245a4484875452f8d9e1b3429780168efb2d645c78c0d1856305c6ad911e8e4f1b343648adb20024a7471d45fd9dca17f234ac6cd146d17f67fb8c248a7714742a340c9907620fc36680c90d260c7c3648029004620c42fe865714461f9c783853a8bfb20c406486c90052297c280852f8fce288a280c6cf0d9a38ec2d28309999242c2064c83f0a021b3c36686c90052008c418883b0d2a297c0648e3b0b4a439c42440c99062008c01486c90a0220ec34a88370d9e1b343f380c90612006c00e8e670bfa11bc88586fb115214bc3938aa920c91bee11c910b00fe22a22fec0290fce20c43648a5f020202dc09e8675155a1de43bd8275108a2d645c78c2b1ada405468d430984ca326412f86770eaa013488c85390a950996033806514861ee42b591da84bf326433b856b0aca0214035820f046a4a92064c0290fce20c436480230a0220ec34a8a5f106e1b3c36680b90bfa291c2b58565223214e42a485470a5e099412f92a5016202142be80c900d626cc184877b085a0f242308a3d240231046698d7b1f1235a45bd46958cae181c523856b223214ea2bec46f237d156e4bf916b1601140636786cd0d9200a44188adb200238ec78392c280531ae401444c987662532014c83b005112660e28f20882f309c5ab83f3171903468258b88805320fc41880d1183e303461287070052135c20b86790d2a27cc615441780523d6401184f109ce135c41880d1181a2d6460f8c250efa1c1c3648be318022acc5348665082e2e3c1918c170e3e33543de8e3713a233bc2f885ef0a1a279c4fb8ce51f9e3d8c4c8855a882f303436786cd21c627c463983e9082e4b92014c83101a230345ac8c1f1802) (q (ReplayFast.packedGroup 6 0xf82281c2070f1a3ad224fc5030a0e314a084c32113a227646308927128e2b7c1278109067d0d761b183610d820d1e35e8cf282cf0ff40b342979f260a5a132c1b10235085627280190a26152a0fbc3b30096099413840ed8a7a20e4076804b076604dc0678d5303ee3b643a4874f0ea23ddc3688ea4842319845e941f781da13240e6804b076604dc0628d53023608446ed804b01da13240e68d5303ed084610889a9002d07de30f811b8dae008436e40ed9072046c10a835d01e203b41a38751009e14f42b8816101e60ecc025849f0a7e0c3c175826903ee0844035803f09ca158c427453fa24211f428b840907ca0a3414a806b007e1394470449f88c21b44890421582360d1c1ae8749107e03c4076874f0766012c3d882150a7e00fa10ac53d0ae20d74079883f068e1d4402787490096007c28a849f0a921394837806b042a07dc82c82408ae30ecc065854d83a6398a24fd16509aa16242d6857082370d7407880ed0a7a0ecc025849f0a9a14542a491d9023514be6128c1704a6307a08dc53d0766046c73181d30a5d046e1d980cb023616422a6c03f042226a489085170b62152224fc35d01e203b441f83470e9e1d241d9804b0a9a046c0e9849f224214bc272803f042226a22a6c35d107e0d1c3a480f10e9e14f41d9804b1cc6032c2c884e5016214fe10889a92242127e3688f7686bb0d1c1ae883f1072127c3a787491eee117c3618e08893f20fc75383468903144c2a4435d907e0d1c3a8853d0766012c0d88e2703b23a92027c021009d0d1e29e804b06ba022c07881cd107a2bc41a3801f22090d1e29e83b306ba073473180ef00960d1c781435d8a7a012c1ae84811db24482240c53d0a7e0ecc025830f217609c410882390c3a12021aec53d0766012c06780c50196046c24f80b106ba153428985152242040c2fcc30f0c35127e00f8211107a34ec00b849f0a2e440a1aec0b109ca41bc035831506b916468378dab00d5152e2eb854a8a7b195c32f853c8ac31984431435d8a8609c425a835d0481150e0468089061e09c467984b48a7f0ecc0258e630a9e15340e985910a5f41bc8ea806a890309040468089090113663a38be6893f00fc0818499842208dc13744818a3a0074081441b99de43b4100878719a61c1c6b18d831d1e0cd420289b5119e3d5c47544159b8e461a1eccb8f1af62d621dfc83100890ef641d8e8a832b065c0ca835486eb0dd458d435b829248e2010c6b900410c7e3c4878b119d0c465938391160d0c362e883011276267217ecd3f1bc50bc65cc8c4916cd0b1e0e68c328537295c5bf4291844601fa141cd3716c909fe0a481e707a5054e3e2815284cb42ec0fa824084bb2d9c1b88b4a843b2dcc1b88b5682bf0bf43c087fa82a708bc53b413581de417a080cb8516d610bc5ce40d386ee30f201ac4b7097a460c83782c5030a10a2014cd81163500860108045005200845e840298042299a011c70707e9008635c883100421b2436686cf004600d471d8f07002a005c5318029006a1f6c95380291a86350485c4035805222446884023907e00840148035004645e43388262806b20c436786cd0d9200d2011c029106e04d421180231062027c0108f370fb6054c88584a702be034c0668883085a0b9c1e48779188219d40c781b5108e2e3c6158ba7100225b48da40d3805200843ed80231e6e20c404f815302be442c41b81350846034c27384f50d9e1b2452f81e1077e0994042868d0ef604047208311046a14fc1384101909a04020afce3500d60c3440d4153805220dc09a84230046034c27386cf0d9a008479b87db0c0a08740a981e104ca063c042867505221de20a9c0290042008c79b821d01a618142fd8837026a108c27384f510621b3c36686c9013e1f6c0a98b59171e30346158ba70646057c3468e7f010a063c87981b501b603ac6208ad716e9057e3bd881121ee28644a08a110a022cea0a9c0290042008c79b821d0fb608ec069860510fe057c0a980b701d63d0a0afc02309ce00a436786cd0fb602141488e9b02be3b92069c6cf0d9a20c4014809f00421f6c09a80d30d2e45e429786711c6a098c3ba8e3b0fd6398452082b304da1fba069c8310d9e1b3436480d3006b00d471d40d38052008c0108f3701a6087671a88a481a71b3c010825d03c220dc09a84230d9220c413280fd043a129c29980d284cb054c7d0425d8052008c32b8607019a38d44d988568477204c13f41358d9e1b343648831005200841638adb20021a547838e2d14c6459a059ccd50c1e2742020c65709b1008641f80210bfe02ca010c0290d9a1b3c01080150fc6198c01486cd0d9e008400a8023016647740a98837008202d409e8f59148e20c427a87e30d9240742fd813514be08741de413589e201ac18684f51f0a04d487585430a7e0da440e877b108e04065ac8b8f181a2e9c60b90a5167502ce41d883f00521b343678021002a1f8c33180290d9a1b3c0108015016645e4186801d202219cc33c8831106e1f8c36480230bf2180c05b823b14be0404237809f1cce15342a3804d0b8208e420d8369109230045ac8b8f158a30aa11dc021016619cc30180b70bf21b343678015003a404401488370cf220c4364802301d6027c733854d00960d6c7a7894b171e2e9c40a8b3a816700a436686cf004200543f186630d9a) (ReplayFast.packedGroup 6 0x30c04140c7818e020a062c0c5010503560ae808281430284041401d803a035206bc01d01ad058600e816082c700740b1401b8036058207ec01b01f9040e00d810288e311c46794c61811a022408d4c51912631168858a10987b012c6224c37830a05ec1f24c33829a369a537cbd3178a2dfc5858b97117a2f1a429c4bf186612e23d1cfe5183106865378af9010502d6229903b011e103c59184b70972233442982b300d633e457c80b501060a640d087a31d52056216fc35f05be284215fc59b097212dc0c382bf00d530ce1709198984f14c46a28c249807313489c435d81e60d725d7c5090bda3692275c5ed09d50c1633e8dee849708a449089dd144a092c72b82271a1e0c125c5c22906da40125c3c14318dd2c8649b82ce86e70dcc5904415882a42ba59ac37306422cd25b6cde308d2222c44186c50d86368a59bc66b0cd205a42628c62834b0d8409c8137034a03340ef4b35840e27a2599c321040e367a590c3fd064237da57fcd0b067527a68c383fd13d128064ba897d125222b402f8a010bea3f6a578c0cf2049087e77a821f00d23f7211fc2eb047d140e1bf8c5907fa140c50c4ae588863eea4fac9f517512b6e3bf85c495af1f943f386c885ff474417f4ac58646267a4d5c50913563592552c22323091a8e3518cc295432d746088b9317562cfc34a8c1a94cf2f245bf8b2b17962d2434a8b969487022c04487f292171b0c4858c790f0102de05b80829217470c50849098366220a07acb9306462d7201fc0f5007d032625389410192242a36ac88d15c919d60ec88a3097d077604481dc87c731e4508410f88c212f2075c0eb16420e2457f8ee71dc60da408783e3164a07c422f890908be182452143e394ce2cbc0758b3116420e2457f8ee71dc60da42298f3f165a18942f6867520762cf433e83e3134e3c4477543e399a626b4431866b07d204f41f1467586d23b8c590838915fe3b9c22980eb16623cfc596862514ce2cbc59a8aa10daa0a540fc86748dab3b9c771845314ce03ac590838915fe0da436a4aa185ca0a4c33ac3651bc62cdc06d8b3f0f9619d236acf3f047a378c36a4a6781d62cc40108ee31dce2c840f88b2508a63e2a256c81d095a2062119cb370f062cca087c0eb06d23b8c7738b2107122bfc5908a671e7e043c5984131942e220a075cb211dce0da477183890262226c59e88a31672224c59f8233164a299c57f81d910ce0fa42068d15231e0d7c0758223154205845528b370e8a28646e1825316692a9635b835f0d92368c88a4aa187ce07e4172823c90cf12d44338a8fa3220d7a098caff03b22c840988a67097a12e415e919106be299e22f8453167e08cc592413195fe0764523813116561a8418c84bf097a430c22e8a638b161b2252bca570d4904c60ec8a4714c61b2422e80ef09720d94533865b0ca62a1c098818901ae006c11e4a6783b242dc8ca4a6383b2177c38186531655295e20e915c948f0c4c8ef4a439a861f841328360947b076432d87029473226c4374a378da2442c36986c8946b06cc08d4a118d862842511c88323ae285e2df811a94231b143644a0b8b7606c43644a098fba1f7c36449fba02e217a3e1c7c31dde1fe24f8c8af09ba31b22a3c6210a8d1dde1948db68b731dc42dc877693cf1dc43bc858f0ad9273e0d986c8939b0e7467c49c588ca41aa4d9cbbb177e2ed41058bb69017202c86c4993a1561b940a385a1132511b6236846b0d9126465d68bc71786152c7998dcf1c0235924c5c9fb0a0d0f9614a83e4930b1f5c222887492d719f480b8cd092d31c3c7a4494d88c61184364493189ce151a315cbaf17c62c6c3158bbc89df13bc5e849059b722f4247cc1b11c4d098622b86c8810f30b45f1867517e5021613084be8107020c04380850d9123865d78844829f053c33b48c7a306115c25d48bf83b2196c26448a59136330c25c43d7a4d20f5a42bcc2b0e5a30b2429c2b30139213e1cc8f3e9023196c02586cc8e4f3894642872682e7080400388f9067605cc72a480792e6284a0c1c04b01e636ec0d38182900319f44128cd3135a217c3af86688fdf1b4c36886c885b721cc16d88768fd70ecc66f45c58b9e19f42e247b98bda33323c4c8a110b11e0623886c88efb0cbc1f5833b140a2f22064cdc7121e1c140644495892a2f3a01ec88d1a221b44369803c8eaf1e34668473f9d6e2f22203c33f067605cc15884068e4f0dec1148ee08df7209c192832711663d1c46d87d70e711b7666581f08daf08047ab89b4837f06fc16746cf9f06241c37346cd8bce1d3c2a746c9807a1d5c00a88448d730c6c3a78e6e8d2b0c8c66b46759e5e3baa339c5c51cda27ca2d2c74d1989006632c8018808710ec1b5832102cd005600a803d90621cfa00cc74b1fd1005e2f08a96802b1d5c4238621002e006400a803d22420da40218a0907060e3c2d290b1026e033c50540438c42005c00c80150086448433989690c3e188400c8017002a00f4890919f14c618b46a990b08ce70da4310801700320054021803d22420e4485881390c3e076453146718bce1522331c18d0d61186e76c90d88c1f228432c8d248c0b2b840108afa8bff22fc68f45fd9d6a3faa2fdc0650d5d16465ec8be50cfa2f5a2b8cbd50042152e7388bc285133e341448a348a7f3afc5bb453d847201fa283cf652222))) (q (ReplayFast.packedGroup 6 0x352c31086330e662f045ea8b1f107e2d74947838701e6377c59f8517009636ec8188d1c85f73f5c08d42bd8e160cac462414f831a06240a7856b016d0a5e160818900d50a268188cd6844f089c3eb843d0d5108862f084f30aa1076e3ab8e85143106060e888c6825f41041db81d9097a12e48f382bd00d606340c48703208e1514543412d87be119c23286c8819319642a8854f099e34ea00cc74b113a179c096801900d2166486b4019825a20c40ed86590e96227442c80c905f604bc0e781d51db2006436484cf19ba1ea427d40c9825a20c432c874b113a21640ed83a70762179c4168419105e4b6c26780450032198c093861f019202342df91a4825b1d2c44e85e70cb221640ed9019025e1c0c144882f1f6216ec093812d10620e9c1d8882d083201142da86630d6201940c090d70442406c06485150d8202dc364847b1b4e0a5c95240c98a961b7c04485ab234a2a843dd80c8851301a42cd90d681930a240648e1e9a83023404486de83b7179c44e874b0cb2013400c8551099e076c69dc82f106213ea69ccf2d1b41037e5608cad01bd041e08391b49a6f10fc0dc91b49a672e6c33e8ba8892b34bc41884949a5f20c45e54c97819a181a31fcc970ab900ce31f8645006619823efc7df0ee112c604684b09a3f100c7de8e64999b377c2dd8ca91e7d322e5b68be0984332a43648dab047229225b6c0f30d8240c4562c6bd0d912a3e22f839f03b2194425c82bd151d22c67e8850685a31fe43ff82a705a222c2155c78d0555222e06080072105195633e865488d7220c23587ee91031a0c4674419905e10623e2c7c5212d1066445883122723d7c50888810fce0ba47928bb5158a3fac43886bf0ae2243c191832107ae10645b24ac587d20fcc1ef83d6911720cc4454a678f1a43da445c88b18423e1c5b68c8b106244e435f8f5f110628442308ac51dee11841eb88710ae226d44a58a671116386c8304ac590e215c47c38bcb0e0a243c50c8bad17860f5c3828ac5134235947b08a67172e372c62c8bce9917222c5784b6d911630845b684a69843220c2358a1096db106479183d695e331a45084419911611a45b688830d7e0e9c3628a110d860ba479c90c8813b074425c84bd083202720a5c14b1ac1208e50c8a271cae1f4230dc74b0bce1964411885922b2186a24cc5ed01bd11d624982f3103d0ebe1d78af0818b012c24c85e70cb611d42a884cf018a2ee66988136926314544984bb590b62ed47fe853fa01614fc4234b3d8e760b6439b453f90b62ed47fe853f18420e0c41f8c8a8b2f439443141db80ce17942cb81da8a7f216c5dc8ccd0a1e14fc6a58b3c9a27031c09b4c858a2a139c0204bdf8c96012c68f4a839db21b2229fcd1317be216c666850f1506211c42282330c4218cc805874f190a20fc0258c8b06e214fc68fcdbf0a723b6468ec1a70d91344e6668d450a1d342e0da86e899c3228c18d8d0a999b216c6668a8311461dec18d8d0b19c22cf2685c5e722c533866708c850c6a2112676c6831d85338642d8ce119991f1e3e386a099c3216c3bd8a831146076418d87eb0b16104465481b30a7e1b248d685e5108e41bc1b88c8a940f177c5034cdf911e390c5084a538c4617b433e8a530c21281e4488a0699af1b2c36386c88fe7206c2d987f2999b08cc4234ccb86321a82287cbf90f062ff2119c50f046620fc8054cc58cb642da5efcbdf0f062f6a119c50f0466322c1c38bb99ffa2ed6418900a967b2ee43c18bb48a1f2cf42878b5b070e3d6c7fe4ca988b611743644c8ba19a2d42642cb170f062c4a62ec8a320de12e425b81d7063201aa12ac255072a114c67c8c5d16532ca40d4801a96534bbc0d481609213224c6af486d81523b3a301c2010e4517563ea8cb8802b2dfc1eb8b8f002a2df441f8b431a9a211c5c08369084a0dc448442ef90da0bba00acc8b17220f5c5c7801500c62dea00ac01507ae0cbc42d85d510822e245c78b29190a179c45188470c9e0cbc1eb8b8f06d210941c381d9147a2c943018e62990b17544c44b29802a0f5c5c78c8516862ca45af8f17164a018c5bd8ca78a7a284264cc70519de334c4da8ce9066a2182645cc85168532266248b7a990f076445187ea990b20fc5bf435d873e0d72594cb2907ae409a00ac3d7171e00544238b2987ae2e3c1bb8b7b06960f5c5c7837106fa2ca45a180ed160906760ce88768f130e843c44a358b6e28d24d2c67d134931ce70090c0934b2694860490996be0d7400a465183b20e7c25e447392161f6c3ce865124e62424239400f9b8208e40074c6f88be0e7425b42ef8636179c3a786b910461eb40eb85bf0a5a12ec17786c8802b00543adcb8f07af20c45bf409f90620e9c32680f31e7e011430f85bb03661b6a00acb7f17222d7c6378b05108a1d6c41d883f002a34fc8a64015a5ce2e143128b811712262469c8b4310861b6c00a809f0a720f5a3adc83f170a211431292e7170203cc69c86d3002a15f43ad4c6f96fe20fc5a181931709060e1d1864b03052e465c88c63906e2dfa4f8cf950e421c7c10089f0966f35b40a5d0151a3100fe01f814b016d29ee38289aa86f3009459b410986f204223e1c7050f851506386854085c71c1453d423b908600c20aec3bf009d0546171823a81070544041414b8296020a0abc157010503de07b80828187) (q (ReplayFast.packedGroup 6 0xbc4ae8323195e1b12128c93f06460fcc1a080251c5e14a4019802f12ba334c6128d6d10c60e242c3817504a22ed4331875d0d8909461288529806600bc4ae893f19a60fcc1918d6d10c61d1477685870f1a1aa437b86830a5238bc1a080251172234c474892f11160e247d445298dee257466983f305561fd43a28eed10c635b42c3802f0d06009c469892f0dbe199c48a86a90f1a0c8c4da852900f232d237bccd307e60aac4318d6d0b0e3bb4017893f065e225437b80270f52090c1c381f113b6248e37088ea8f53225437b8cd31ada1e341f988631dda1d144ae87a8912b334c0198d6d0f1a3ea4354c03317a21aa466982ab0fea35b43c68eed07e61d14431895d0dee2f5403c87a98f5205b468d86df03ce419c49647a9804e334c6b6878d07e6218c2c38eed0e8a00bc4ae83231172234c09788fd122a24bc4da820d0dbe02bc0f392768def334c1f988631ada161c7768745005e257449f83231c5e0d041c4802502ea1b1645c88d311d224bc44546a999a60fcc01982ab0fea218c6b685871dda1d14017895d127e0c8c3418bd117aa293454a88b911a6233c474892f00f21a2471783410712222a344ccd307e6218c3418d6d0b0e00bc4ae83230d521b12302c5cb1a310aae66986f70c0a1a2415588468dbf0fcc19183d11a360b542e542ab9ada0e0c5d282ab172d1b1609789b48d13334c37b803317a235b4612878d1f511816302802100660c8c3628585183e1afc344458591261612362c605112a1b7c44987a90d8a1f9436446df87e6334c37b86df124522561f98cd30dee1b7c44a8923a52a20ec5e648958c0a224c68846df8c0a224c37b8cd307e61d1436f838706e20e2459c8b7316321e4e0ec8713a19e284236fc0210dee0fcc669874517e22abc532893f19460c7e0178cd307e635b443186830dbe0c7a37bc605004200bc49f8cd307e60c8c6b688630ef61bdc3c9875d176a1c4c44a8cb31946276c18f8923152a1b7c5e249238dee1c543c94895911e0cbc1b4838701d60c6c3a18a0710361f8c364846321391c566698d6d0eba1c5236fc587005e25741f983230dbe1aa44da471399a635b437b87930eba2ed401986388def334c019871317a235b437b871590762ed237bc7130e2a334c6b6877b0c0a223c3ed86f68e271c545708cd307e6218c6b685870fea00bc4ae893f06460e0c6b789b519660cf44ed8d1f216607a446789ef112a1c4c3b083d3014a2a9c459471586462574302888f19a635b45708923136a284457888828dbf1c543c586de95e31dec2168d1924e61d845d149238fb6248c5d14ae18c0a00845708b9b0bda1afc5cc4ae18c0a1afc30286e1004200cc5708cd307e6218c6b68587005e257449f8323070635bc65989db055e23ac46785ed15321aa2570cbf30bda2f8a555c4b723ce00d2550c70517b529865598a6918a51ea6441846114211a263448bf28def2bc4019895d16ea10bc37b47938c0a0084019802f12ba24fc66983f306461e4c5508bb517de2aac5308c090f52219465186810d06082446786a920f12a863028a73911e16123d4c88f183e1ea41c481d9162d26de3ed87708f530cbc60f838706e20e240758b71162e117c3f547938c0a223c41d858517991c2e3a190d284f300cc5348ab3005e257468c925b04f205045c3468997c61a2460b46df92ba3d2c3b086de8d53199c7ab81e71a351816669802110b60fcc43182110c0a20ec5394605804200cc66983f310b618143548bf317d2218c385889100c634ca385c0210c0a1c646698d6d176a1f6c3bd895d110610b437bce731a311b7e78683d28d5300843028719006600bc66983f31ada218c6578cbb176a161c76e8683153e29543ed88cf0d521b7c5ce46a9927e0fcc19183830d5235ba36fcd430daf3a545b546a9a1661b5a302ccd307e635b43c686048d1317b444a4663995e1e4c605412f855e468c2944033906200cc5ea83bf19a6216c20c812e8c0b2ffc65d8bf0806720c401945e986de37ea019c04500650936585824d070a2caa126c9b7194504be1088d6080673e1c5e585e90646082c38289b5172e2f146698bcf1ac2227c2a5895d127e0fcc42d8323065e0f14108866700660f44008842d140a2cac097824d1c5d17a64ae8cd3064610d4626925b1f0e20c45e580450e0a198c5e242f599a631344ae843524b605b462b8587064601dc4da86e10cce1a22070c20d0a521e3455780e117c100be56c802f10622bca049c92d247100be017806315a100be02b805300de01c402a806d05ea1f6466983231ada1e3457783f310c619e429f877b127e2af4561895d0d522b8c33e8ae10c0a422c01786c9141249cc3b8827505ca0f3c6ac8443159500be421804f21162b8c18d832f1fae159436f8add0c4a024c3dd8771103a00bc2f48cc921762afa36fc08919ad024e04980970c4a33d443946a9908601c4037806d00ae014c02a8ce111462b5435487bb141228c438286df0d762b8236fc7b90d822b72354c07100de01b402b805300aa25748698771009e09d45708a3107a61c14331c667136916166888a108a531c6c29445838b0a160c43241ff84f607fa319c3131146076433a84bd218646b22a2c42d0b2d13ee9598f2a89e73edc59f8387185911ee5bc837b167d0fc62e386e487630fc491c432b8dee30b46028845108e) (ReplayFast.packedGroup 6 0x5b44ed8c0107a20da445181d9085a4122001c08708fe00940fe803312ba24fc66983f306460cbc431807900061a1c341816d13b6042c1e8836901d610b418d82a50cc62fa40278f3f21762f646a68bb28007334c6b683f310c6161c01282af004e00bc4ae83231172233c46988fd122624bc0508077048604bc4da80030dee001400381e7079e0f4c2238148800b00946698d6d055e0fcc4318587005e009c469892f119e244c45c88fd12ba0c8c1068d83247202bc0a4807503361812001c00300e6001454f820d1976360c1ad40a18dc2042c11d4079810e14a455780790dee02842948bff155e0f14155832f0afe334c6b683f310c6161c01282af004e00bc4ae893f06462f3c475817502da480c68d8c8b03ce05bc070c2af004e25746698d830e3648e44da892f0be217bc45b40a18a5201e455786f717e20f14155832f0afe334c6b683f310c6161c01282af010e0414013802f12ba24fc1918ec51172233c46988cb025e23a4489892f136a02841008d8301c2222c90180f30511028648982af041a001c0058c2711fd021e2948033010e30945578b1900f21bdc128408799a60fcc043811500ee090c050815919762a7c37b4159961e064c5f440a1822a1994050883b04a22c2a050ccd31ada2ed43ae8665022a0fcc4318587004a0abc013802f12ba24fc19180a112fe0cf44ed88b911a623a44978251111502866698033010e35b43bd83f310c619e45da8159022a01dc02786650636161c01282af004e07f40178323073a09ac11b80a104a229e45888b131d8a080438d88cf116626d42f78b0d01ee0a22128ccd31ada0fcc4318587004a0abc013802f127e0c8c1c48a21032623aa08accd30066216c0438d6d07e6218c2c38679004a0abc3bd802703fa0aac017895d06462c6c76e8c010cca013c7628bd111a624bc08a8b3b025e0c6c4da825116ea0e74139826b009208dc48e8c0d1ffa08046c18159247202843624251804a009c6698d6d07e6218c2c382af005e22e447e895d1cb63ee42f44115865e090c0f84087804a00cc2cf82790066167c58d8251022a216c19783c51676021c5ba836f04d9021e451839d010d09b62cf8033163624fc1f9832317a223045108ab304a204543708025004e00bc4ae8cd316ea396c2218d1903ce0a8413688650e1e233c47589131166199c106870913691c3e66983f3064600bc0198025022a09442cf893f163628844608bd112ba2dd472d84431a32079c150826d10ca1a045f9870f11f624b40a48075209a172c6e38a272502305a387cab3004e244c459820d0e1226d42f786b517c509b659d831b1566228c0fe877b21a63384024826d1b46064438787951f511c3e01388b9119e04bc47e88b3136a17cc0a4459f84a20454370893f19a60fcc42d83c510c6042c2cf86df93b608ea2cfc8a3065e0da44bf808701d508ee191802f004a009c66983f310c635b42c3812f136a0abc469892f0dc2257447586f70cce001454a87152471042e0128cd31ada0abc1f988630b0e009c294802f12ba24fc55e823b070e496c4ed89ef02161b7a128c2510b3d1bde0128cd31ada0abc1f988630b0e009c01786891101167e0128027006600bc4ae8cd319de0fcc1918ab3009e2fcc2cf8b3b0e861d3c6068bbd182e082410089690e0a26d485e8f571e1a24b446792390d06362a2cfc033004a09e65e882071f51045645185df022a09440198ab30b3e022c01280270a5200bc66983f31ada218c3bd8587055e013c5f986831e3609e460f89ef1412081c40f831b1675094601280270a5200cc0178cd307e635b44318587055e013c4e48a79161e0c7c34189ef119e081c34441158bbe228c6698d6d0ef616fc40c410b8cce23aa043c31b195212f455581d119c21b2402486d8804b24fc19183f3068200947178529005e25746698d6d10c6161c0ba80870e32042c12888b913de23a408a8389136a1d8479883d28dbf334c6b6803312ba0c8c4da80310ec23462152c32f070e03ac1b886f684a324fc19183f3068225746698d6d054a0f4c0528fc5033610b4043886302ea0944717885b065e04541c38d6f06e20e2407580c111c623dc0a4866519761b7c37bcb6b16c2321c4bf46df90762c2c5cb82110d530c6c331c8a30ca104560198bd11076021a085c087127e0c8c1f9834119a6218c0ba8d6d1c5e00cc017895d015204541528fc507a6066c333814911f6239c0854115815205d42c38025117223a4085c0c1071218e2043c93f06460fcc1a08cd310c605d46b685870ef609440128e2f055600cc017895d176a1d7433180a90d5203041c4836f022a0e040858385156630b46068b75174e2cec65788d3182e24bc36283d11a3648e478d8275001607ac3ea86df0cca3b7404386c114121dc236fc7d5119620944808d0f0a1a289c6e1873c8d8b22e447e8679027a199c475814917e61b840c88159203e1a3408d86c901ee40c2354ccd307e6218c6b68587055600bc4ae832311c623a447b88b9195e0a947e28c1107a6111c33381488cc724fc19183f30682334c43181751ada161c0128e2f006600bc4da8663071202ec5598c0d20521daa331c323136a334c6b68bb50eba24fc1f9834110c605d42c380250a5200bc4ae8663154627bc15283d3180e0294388870f1e29198e66983f310c605d46b68587004a)))) (q (q (ReplayFast.packedGroup 6 0x1f1238dc03700a6208a38ac03700a62802387c053006e27c2125c0370495113601b805308990de601b805306f105ce0298172893f00dc029849e8df7014c01b86fa8837014c01b841a880f014c203470980a63c2237fc0371b191bde01b887c8dbf014c39a46cf806e014c80646c580a600dc6734247806e014c12346a9806e014c78645a9806e014c2d44689806e014c7784667806e3d5a331c053006e408a0b8c03702e118d601b80530f2118160299012889f00dc029844e8bd3014c01b8e388b4b00dc0298fa28b3f014c01b8f1a8b37014c4754587806e014c522457f806e241a2bdc037116d003601b800c8a5300dc45a44f3806e22ba24dc03700a63cea240c0371165109e01b88ac882700dc0298c4e87ef00dc02988da87a7014c01b88d6876b00dc02988d080f700dc029807a8737014c45c437b80a6234a02fc05300bd0d6e02988ce863f014c63642f580a6232a177c03711550b4602980370fa10ac60298c54855f371470742ab9b9629fc00c40d381a6211a150c2a1182d0a9e0d68a1685432e3c5d38b3b1c922dd2144c427171d09fe3bc85b713cd09e65b28d3516fd09b601b82db1cb21b3a128c84704a20dec8e940738d7a01ca12dceeb069e21da128c83f01da2caa11dc1d91989087e44983e3151d08564e086e4806f00dc55341ef910649cc3f7416b873e117c79f406d88122c8c3f7403b87461fb201bc037042a2a0201bc1ef156600dc54c8847108a0da41c1838906e218845468a79150a3cfc0368c428073014c33e8cd110c619a433582b10af605ac4f74037843e2a742f6803700762a5411d8039007633fc12d421f877e2acc10f8d45153d087e10f83bf15663534548864f1529087e3b183bf156635345488a950d6e087c55783bf1566094430485e721b221143168a79107e012c5408f1714f9087e0108abb0416087c551425b90762a8a128c39b007200dc01d8843009e2a742f6821f154633fc11dc9e31342186210fc83b1529085641f8a94841b0a541468157029a158c0354193905a3fd20bac74f21a5009669e802482b3188c4d2405380a63e94579412f85da07da08bc69d131d04563a785e71c822842041c31b0105043602583b303b223e445f409785de338204ac7bb0d71020e1d98f6c80e3020c035406f83b20e7432d8749117e012c731821701de088403581890a862a0a036c5bb1951014e423805315c60da408b8ac3021a2b1c1c48371157e2b2c42286210c4a18bc56e8ad515b203cc3f68c430096145468940578cf2166c7038ad280ab1d0c3d74053908a014c56883830229014e08b8ac300a62b7402a8ad50c6a2afc56c8b6d15960dc441f8ac680ab045c561805515960dc41be8ac701da2afa02ac05315ba045c5618055157e012c7ff405587120452029c62106d2045c56186090c5a18a455f8ad915aa03b402581d9117e2b1c09d8371019a2b2c077815902ea014c3508c210bb61202029c1171586012c45f81d9027603bc0768ac7012a01c4037806d00ae014c04b805501422bbc097883b0fb220dc57b878d0ffe27dc2948acf08a60f846c2825b1b5608543f44175816208dc0b7806b1cce005a0b7c315213d056627884e700d602c40a4c315046e427a097c1d901422bbc08b8ac3009604ec06680ed158e04bc08b8ac300e201bc036805700a60154661918300d60a5c57b8acf062a292429482731212088c4ee874915f628c467e87d8825f22fc02585e1002e28f450582390935045e7d28af3025e3e9408b412f870e0456563810d907e2b62085c8cd1651021e3e4830080f3074437f8a0924dd00ce18a806a805f0a9c16883011266263446b855d027e19b2012c3b5113e0c6c3a685a5106609cc0fa821e800f16b4268400580660aac0018c2d000a24fc1f9832309e60cf40128b3f1eba2af455d80270a5200bc6698d6d10c6161c0ba8114800b090c03c823b00f2090c1558003004a009c017895d19a60fcc1918c05197635b443182af0b0e22e409788fd136a021c002800703ce0432070c4d70c0d028632790b680f30aac2948003185200cc616895d127e334c1f98323065e218c1fb816d13b630141e8838925124acc21686a9163d000e050807919a60fcc0018863127e0cbc2098ee700ee042c36f40a180f2334c1f980330006218c6b6802512ba24fc19183c5048602840b689db07a2346c1b4838918820e0c21681e7160e2e5c5468f3f1732038441d924e8143334c0018d6d07e6218c2c38025055e009c017895d064622e409788fd136a021c2238435151a1bdc002800704fd021e66983f310c600944ae8d1924b6079c333800480f3334c01980031ada0fcc4318587004a0abc0138529005e25741918ba7086a346492d81e702da234c45c89ed137601e44da8667000a090c17a4079855e1c6c3b0879880e71b043644003806614a40018ab3010e0094013802f12ba334c1f98d6d10c60abc2c3807300f234640f380a10486081c08ac9ef004a009c6698d6d07e6218c2c382af005e0aac197831f124607c2050ccd31ada0fcc4318587004a0abc013802f119e00cc5598323025e1a2400289b480f300940138cd31ada0fcc4318587055e00bc043800300e622e44ac88e90066041423f893f0646110c018812f07260cf440689b480e700cc2948c2512ba24fc1f9885b06460cbc1e281650d0e) (q (ReplayFast.packedGroup 6 0x83c034884314be30ec0258c310c4205242da8041000e153a0a4c0cf0c4a083c5f485ed00d2188461d8843186220ec5fc8a5f009603ec52d814909ce071c15c87a10fb62fec3dd869b0e661c140be80148293188461d884314be012c61880cf0c4a01841458263018e0522131c06500d21eac71a8f13038d05263108c3b108630c452f80cf0c4a0484030828b041e2fa42f6806510762fe402580fb14b6052430382b916d6297c025862117f63c4c382831704c61f6c0fb82b517390a2e41d82b90fba1f94154420f9086297c61d804b0c42013c76c86211876210c6188a5f024201a402782bb00c2008441d80fb14b6033c31282fb0ad60aa418b87a1075e031c107828b0d1a42ec2568422875f019402581490dad0aee15d82fb0ade244426980408577012c76c40619086018215ac9d50e65048669f86791086297c61d804b01f6296c06786251862188409082b522f21a9c0358be90c7613c42c985ed0aa21d243a78bf917fe2fec38288470f1a217c8958a190666403a15ac2bb0c4230ec4218c3114be048407d8a5b019e189418a82b517f60ebc3a4804f17f211bc36b841d019e18945f485ed0e0a2ffc18a884314be30ec02580fb14b6143c39987c11cba05f41118b8504d2114c756450f910e31ba1d7c04b101602340b381f6856b033c31282bb1876210c52f874f042e2fe402583af05860ad40fe808303ea088c23f86211862048407d8a5b17f61c1441b863b08de143c26b84e70c021c8c0a4813713a22dac7f782a501b64b52287cbfb17f2012c02085af09fe147467f89dd19de327c632850e875f1d3c18b8272875b20dc31d42bb908603ec52d80cf0c4a05ee0318b9c824303340c38e6281f7210c54440cf908630c406780fb1d2a2d9a067c843186203ec0678f17165903ee41f8a5a819f30ec4218a5f186218841d1804b02420ebc61d817b0e921d3c15d80fb1086297c02583a3186218840678137204a181c41b84d90d5e117c29e859315f21b2454b85131a61033e61d817b0e922f6c5ec874f17c21e445ee80fb17ae090c4218c3114a2147c52f80cf14b60eb423f883717ca16443c6875703b6211c4f98a19143608241008333121e384c02886670be617d449b8427060225d476f45f9840238542a2c00d12f910d63de8ce51f9e3d8c3fd87151c290ebe61d82bb1086297c02583a31862188427884e700d6052406780c714b608dc0b783ad80c62e620a4c3a3026e40940a48d3082f70aec4218c3114be30ec310817b03bd0aee07d884314be30ec02583a31862188406682a7026e06d441f818703a6296c3038b990706139c41b8d3117ca164457c83fd0a89077e02583a302ce1b2411c8271061e0b8408f902482f7210c52f8c3b00960e8c6188621024303bc09c8137039a033c5cc806314b503ee4218a5f1876012c1d18c310c4205ec027812102ce03ec36481cb81de30f20b3c04b0746059c03585af09ce072c11b8d311a25072e13782bb04e1059e27885d70aa1048611c827105c20d7a07dc8431876013c3108c3114be05ec02583a301f61b242fc81de81f7188461d884314be0e8c025802117ce30c40bd80fb01de07345c0813717320ebc41b84350172296c0908be50706059a0d3ced904ca046c0d3813882f71a5c06682a702f6072c80f811a854f0e8c73140c58e9e0312036c3ad111a1064667806d054e1b523e4c17f13890cee103832106da0cec65f893f0f2e092a0c0d26f0bbe17940c086c882170e8467c8453021646ba3c0c83117891b8e0e28dea82ef11a444185bf102e05dc0d881ad1da919fe4418a350edd17ee1fb89190461169e6618a388b43291c36445418a1215022bcc1b3228114966398dce805703dc01544878d0e1b9a237c0690bf50c362348f0b19ed091e0e28e830dce15d42d08631063e091a151c46f0f01099e066818e8493099c38687c10492366c5138a291b86384c81c42678e1a1f044398a27144a370c46c87370b4e3392124c7c10492366c5128a2919a62364709884510be33943fc85790dc61742124c2670cfe1f044cb899d07a624ec4398847230a336421f8a250492334c46c830110c20a8c7e742678cfe1c343e0887510a235d44238267144e289451485790b4e370c66988d91c26364c42288611f9e1fec3fc86e30546121c1248525061919fe38687c1104628a47fd87c905aa19fc97b48238f82384c64187fb059a364a3eccb150c5a2f720a7cc1f16aa0dc45b840fb895a007c0ad80890362053c22b80fb0921053e41b81b1107e12b400f81b3029d14ee5da885e829f056c0448f6507c212440a7842a895b12b40d981b101f703ec3ec8fd6895b20c404581b301f63f5c2b7858902b647742d586cb10761aec256862124c2013c29d44ad907e022c2b7883705ae00842c4858f009e290c256884525211fb66158d8318191f660ad83e11eca15946d3814f00d51f460798df322dd1f1614488c48cff3c644fb466f8cde19b4333867f06b50a167718b3b1e0a2dd20b8c63106de0c845138a251456371c66989c7209a195443181710892397c117828484db270c13647af899a14a447e43fb87f63d523d4cb4b0bda2d323ccce9117951e465508bdc8dbf461c6e386de8ed7109c17a476387a60bd2029c70521b900de8c184b6805f00dc029802e8ec3014c530474580a63be239ac03700a6) (ReplayFast.packedGroup 6 0x3f322d0c31b0ce9167607186048b33284445445918e0a20ec5f542ef8d5a0bbc39c873703ca1814279905720ed15be08183de8ac720dc5e244cd88d21f8450b8265035a13322a6c83f178914765f58021182114661e381368a1f0a4c36444fd89a621345ba44ed8e0a33fc59e85fa89a720c45b24343864a0c9c4a090bf12e60de41a1443599ca156421a44c3875a130a266c2b721f60d9a261c79d0fb619fa259c1910d910c466c38310886f29343334353845e10dc1a9440983b20e6420484530972228c43344ad9a5e305a238c0191ebd11be3f387ee82cf059c29c86c888c70ecc4e9441d8636104220ac4b5102612e202ec24307fa20c47c38045178e2f2c585820b0cc207141c08c4d0e5a165c6f58a13143a287c3eb87d5087e18c465e89c7118601ec741849312720ad402e830286ab20c45cb42ab995a3af20dcc1b9087e25c200cc831105e0062083c43b0829006620c8fb7179601145cb83fd10b62f247bb80191b962c2c0838b650876326a083cdcb1616090c44e870508323edc1a580130c4219643228bad1786152c06f8d2b0a1229ec8638e3305b207b42fd401990b610647bb8bc9008a2f1408386810d063edc5e58b9707fa29341978b2b140a00641bf8227023a2eb41cd82f511d20aac51389410c6a380a155cac103f7343c1e9410788323edc5e58045178a2e5c1fe8a4d065e216c6268a191426334c7158d291b8632f45608d0f06aa1dec76087191eee22740fd8bad083a041c0098b2b140a0dfc57f90990df5041e20c8fb7189a287c4618a191b8e2d9477d8e2301b210ec1b58dcb020e2c2a0fdc89d172e10647db82ab0c3611bc0fd4355989a0d54760441d8c4219148538bc286ab28647158cd308323edc5e58a4d10b61c641058ddd1eee2cac44e8dcb0e9a2c2c0df8bad0cb221641d281fb88c62d920dfc3fd143225048b883811c5637743828a1f11861c7c31a90bd09b608241008427126606fc17a418b8cba2a1c1db904703b204e40d8818b03f62b12051c0a306a908fe0e780ef0271062e32e81d9076e04e40c581b1076e076444e85a11845062e32e81d9076e04e4823889d0116177c61187030b6e16ec27e818b09aa2bd469841fb83b203cc1898675097a31ac0c4823f05ce07ec06bc0d7141903263a585e70556183c238804d0d7a1b040648f788217042c20e44718e96179c27685bb1041032606486c90b323372237c6590e96227442c8cc707420062231c43b1f21042e1d0845302160d841af840d1652369c4e2823c883b0e84229810b06c20d7c205840d16520f9c1728dfc875f22241d6ce430fdd0e9e8a6813086af0e9c0798f3f06c61b442384177911205da18bccbd12e621dc16d8d0f0cd6066c226430192e644e4191882f1f6e40d446280451e4a1e043ae86690cd616a416d84cd028a343c382871107ee296424042fb827a46ba0a3c0a502d2051a15dc6d5074245fc67c85bf22190ae656082db08250ad667883d309650a2e2e8805f1339098e62184ff1c2d09062dd8363041f06cc67941c7814a19aa0d2c9dd13ee340469187c302f713cc479415f8e0a26d44868f9f133e33544ee89f713d6130c4d18d2302be10d209bcc2b183e309460b870d0f7a3232099c9b9108d04864958412820705fc59440fb90622f0a067c61513ba02ce1a88cfe8123118c16340698a3239d2030c0c7141a04da027c0cd012100364138325064e1c8c0068d0c8083001c42180fb1e2e296a003c84301f6296c067862514be30c461d86211662001c02084f100d60334048817a8083033c31286211876210c6188b31024220ec5fc8a5f0096001c30380cd00d602cc5ff804f17fa03ec52d8a5500c218ec29f841b101e2774034804109fe379c5fd40b38e9e178c2a8404f908630c402783ac81230ecc2a6404f800e033c31286211876210c6188b310242297c07d8a5b0166181c066806b02062fec41d8bf90096210c38281330b5e175c2af804f0b3a2a5c5f4877b0b7a17b464a809082671c1400f804b108614740208a970e9e013c88c8aa917fe2fa4865878d0bda024604890211f11040e30380cd00d620ec5fc804b018e158c26a84ff0a262fec17d870517d217b469f8103044633fc4ee89b506422dac11c86c91a2a03bc0d241039a7e09941b186d68167001c06786250c4230ec4218c311662048407d8a5b14be13c4273806b019a02cc0e3804b020604dc099903f074606d461b8b9d16d62e14002896d1ae1040e42d810303a605ea081c2a71cc647a408183b3031e06bc6198422838f1b5c1d18d3106c502ce4218a5f1862001c61d84f100d603340b284e709ae033c3128621166220ec5fc804b01f6296c05981c707462ee20e3cc610481052612082cb0fbd02ce111862514aa078c11b8bfb16d61c14190837101661e5c3ca82f50dfe20ac486895319060d5c3068cfe80d3013c0348be88167088c11b8bfb16d6447c19083710165001e06786251662018431d829d0c4230ec4218c3110762fe452f804b01f6296c1078be9000e14fc034804b108e0da40d3406997fa1c1c5988a550e9e2ffc5fd8a8b083627744fb8de724ae4bdc03184ff059a0c0433989350d021a0c18f4007819e18940308c3b108630c441d80fb14b6297c003874f0552018c4238b9d06d20dc45b58c6108be345457c90f10d9234c42738e98800f))) (q (ReplayFast.packedGroup 6 0x1f4a009c831105a3d6c419806d00320f5c4218b49008a08445cb8925064628644a091351e5622240e3815f16160e0410d882f00261df210dc82d1eb62e5c0a3806d10662d24022821100320f5c4928a191282210c89a8f2b038e2c2c0e291510c4237aa0e3c01907ae20b47ad8005134e01140e3864d0cbe152c86241c7911200641eb882f077232445e441a58042059a0afce0d02bd05c6337867b0cd9057e036801907ae1274537414780da3efa090c7052042299a084c0051ebd01b64188470803301b407d815f1f1e006469740a5944e017638d8872803344e402e84d306da0064090832100da02941148831008a152c5e28bcd24aa26d45d7894b175a29fc12b4019803220b47ad80a50242051c7db8fab144a334c4188108824304841aa415f82420d5441880fe803344e47af801908320174269832100da0294418804501fe152c92a8855179637345954109814a01145e68109178902160428852828f01b4052888d0c750486090885b1ebd04860528f870e323d6c5da883117962934022806d0a9636d402e84d302423edc21d86df227104867ad806d008a152c02e84d3083220cc1088f9d1691026e090827c80db20c4052882f00da20b47ad8bb500ba0ebc7db809b1e4a134c0228855178a29345e68bcb16562f241828dd113ba20cc20d8b4880db20c403680a5092a026c417805d09a62f3c5e58b2b17922e5c39f82e280db20b404d882f00ba134c1e28f5b10622f3c7bb8bcb16562f24036844f1691026e41880ff08e203fc5cb882f17922f2c0528bcd149a01140b3860900ba134c5e3809b092a2f3c39f81470a3e20cc5a4832102be17cc2fa81a519de236488f8c9f0bf23b5a0a3c0a5179e1cfc24a8bc7008a059c5d685c51ebd026e41780a500ba134c41683af1eb63edc5da809a82132f3c4a88bc681bb24dc7fc40a5905e02947af883101ba03fc15540dd90622f2c0528f5f10620aac0528f5f105a10647db88310eda22745e4820b1656017410d8a4d09a611fc41980c91692062c5028bad06420db419d8b0b080a100c02381091716252448f80dd194217a453b40a5906201140b3875d00ba134c1e2882d1eb608445268bc7014a11fc07f8b2b1a5e086c4178bc910661c145a48a0506420db42278bcf15d23edc19d84050806092c6778cd3127e25a44da8cb71baa17d417a805f1252109c4be81f302e61384140817105b502964198831105a3d6c30980a5075e2f3c3048b97178e2934022816704220174269884316920c8462683fd06d6036450c8a1b1426287450f8dc71b86384c4b989c711862f2c1a9814703d20a0c2fa81c685070dac1f782831d0607142e685c705ed0a0e14180c087df070c0b486e9092619ac2e387f7104a17cc15887388507238c47283d313621cd41f885c70c6e1ba424283ee83d32e5c5a4836b05060fec05189df018223b40744147832a10e42cb40a5905a3d6c4188b97149a01140b3821100ba134c1e2854b178620cc5a48321189a0ff41b580d91432284c57f8dc7121e25cc82b81e90cd619a405287af028d184e4168f5b10622e5c022821100ba134c7db8d2d144a334c6014547898a15dc4c9442b8bda401c309405d9062017215dc1f902063a2215ccb631f55042e6688861169e0ff45ce405d906601744168f5b1f0e2814595804502ce44e40858b9700320ff41088c4d15fa286450987950f2e25044b9837f15fe42fc6d68829064e0c941bc410b905a20bc02e804505763ddc44f810a855720cc00c8b4884cb0aac43b41859d9201aa02ec82d00b905de68782b880bb01147ad80ff04ca11c40bb8fb704222e5c0b383a5106644e41fe8c4d00ba1cb450c8a13013e1eec42a8d29197a25cc2a590c5091a21dc4b2865f085a10ac0c2898b1cc511c6419847116910996417826508323dda132cf5b105e2f245e7878d008a084442f8a191c5634a46e18f771eb60114108882f17921e345e58705223e135c1d2846906c2036c5e58de304462adc02281670e7613fc3f7826513222f0c2d887510a8e3baa247c1bd087e123a1fcc0c106810bde367836b09260bdc1fc87628aab15642aa876a814f0c7c87440a3814e028a34dca0d1a9d1a3642786d1054519ce28b86c88a6f14dc270466184021202261c8850985197619384808c6b226420784590c6918ee22c8a228c6b220c50b81ad18f918c64438d110fdd186e02088488c2b112487c46019122359c3f745d7907e08420eec1dd0fdd16a671482930fdd158e02088448abf05fc00d412d825a040e08183e680ab0c6c02a420d8ede01c6149828d041a1b242af8a6b00e1059e2b1816717e900ce44d8cc3114a12dc0eb803284c3115413041678f022fcc0b388468a9b1e5418f41678a9a059a2c8c9fd112d059e3c08bf3169a0e0c1c3837107122cbc5878bc50b221e045b48b9b17e616a432b804f0396059c5f881df0e922fb45f5820b17ee16f6422804101e640c43f741df8cae013c0e581de82cf195c3a78166839707340e545a997d21e045f98d4b176116463c08bf307122c3c1b88b69070e2cbc1c18b9b16da2f5c2c88d4d176116463c08bf307062e6c1b88b69070e2cbc1c48b0f178a16a40028b8308a62fb46438bf119a633bc037859117d61e342d7c721067221822d4cb6d03b228942d48d411126433a2d4ca1117ee21cc43b842d190e) (q (ReplayFast.packedGroup 6 0xc0c240893680ff223c62240778022008466980050eb6337c76e886280cb004403b84690042027c03282bb1bc60da495d807f004211a403b809f021501fe008811f004211a403b809f00ca042413a82bb01ba03640b38c1f1fc23094096807f1422051a096c011184a011c1e387bb1919047e008802108d201dc04f80650576378c1b4883f1cf9027e03b84690042023409682e51bc6027c08f8399068a0c3208fc01103d2008403b8469011a04b404f8c6111261be437982e51bc60364420811f0c0e135c09b83a303c605fc39441378022008403b8469011a04b404f82e51bc60da413a80dd061a0fa409b411f823e22c20bfc01103d2008403b8469011a04b404f8c6111260b946f1836904ea03744238518813f0044010807708d2023409682e51bc60da40f480dd0d7e22a403f8847013d0376008807708d2008406e883f02fe023409682e518f6378a0bfc4690042019415d8de307320d143f7830c81bb004403b8cdf01b211a4010884102fe06fc032820d0fc21b2407780f914be0372106c011004211a403b80d9108205fc0df80650576378c1b48bb519be059c6a181b10fde040c07e861b14320e8c6068c1716762d647158ddc837f00445da8f2519be1fd4234802102ce02340f4812d112209d4172828f020631846f18a1b01ee03cc30e836913d6211c5348c1f181a305c5ac8ba716361da40df8553177a139c26a417f802230ac5ad817f03d222448fd417f802230ac03b84690042042e03282bb05f9040e5da810a813f004461280d90042059c0a38255115101de2348367004201dc0fc83e7035a027a03bc01102fe0364234836106d20d9c111823d139a040c1cb8077041a286494a8847078d08360088dc3108e14ba0bfc01101b211a41b0836906ce0084046808903d20e2c2be82e507be0f9c254834502fe0f0c16b884102c2031c1068c610de61be430384d7108e078a106c0211bbe190435f851b20da1abc29a860683d3022404684690042425486482e90259078e0088308831700446158c1f23023032032c49100ca15ba081c46901b20d841cb89cd06ce08dc0c5825921e2337c15b87ef099a040c08d418ba0361ecc4a74147802230ac60f8c0d167630045ac895118963842081c5b11039036623480d9028e0d8206cc4690042036408183de826f211c09b40d981b20084234806505ca378c0a3c369107604ae423812780222f42032c4910532019459440d988d20084084828f01b104268f6809e81b3284406c8fe681f70044277884881bb008423482bb1bc60da40f180db10920044010816714d2307c5f18edd180217b477589a71a5226b48cd866b0cd21e2c3af89b51cb202b42aa40d98022008423482bb1bc60da406d816703621fbc3648a1701fa0e7c1cc81270256011c30d8be31dba2e9c5ac8c4d143234a477592610e823b6204fc3df0abe0f9a03bc01108d230ac69f836080db08343b840478022166444140458526119412f403d8fc61b22012c011174e2c1c8388dfe803300446008ba716362d6461583811179004e1949008802320cc1df80110dc220c45a4804717960114009801907ae20bc4168f5b000a27dc012803d179a39443008bce804b00641eb883116923d6c0028a2500221b8402380450a3e004c7db8f7700ee09e4012809f0091011e00c83d706462f2c022851f0a962f0c7998d65134e272c4da401180da3efc697864500262284022851f106203645e7882f0022062c02340d99ebe216c20c87f52059011e585801907ae3d7c5a4800512420fcc191801302ce011423f8bcf105e00443cc8bc9165609345028047070a24f41278cbf118a089467d843701b901b67df882d227234bc0b384191f6e03ec2f6801907ae3d7c00289a7008a147c0098509214e188430c80db10623d840ec83b7027220bc5438d3d0ed901164188bad0026011420c888d00da134c1d080c988be0e9c10d835f05da1fba036c831008a20bc036874b0ea220cc416913901920db459540c980320a6c7ad406d8026223400c8833019201b432488591a4a0da47af86010535032600983b71d6101b64388571106610647af862700320f5c5e18b0b169201b46d44045905e20c4009801907ae032406c80450a960424307882d042244e47ad8f77000a0fcc3fa8a2510c60c045094109906600641eb8147021207c20a3c74b211d042600986590f11036641884d3019201142a58fb700320f5c3cc8efc8193004c00c83d70c92423c0088833019207c2036c005134d004e1aa806d01f6042442180d91e5600840b385ed002620cc00c84a7105e243c41887988213210c06c8f2b0032051c89c83d707d600840b38a1919763d7a06cc01309a644e400c83d71a6a0424512406d905a00641eb8831008a004c26986091066051c0368f5b042245442b0849d16922e5c50c8a1f06d603646e388c31eea07a210dcc690fdd004e69780130a6220cc4188b49172e051c10d82570a3e098c1ab8b0b038a3a342e78021105e2f24416814700da3d6c108878d0dd9098e10d88330026051c00c83d71f6e20c45e78b49172e1f0469c8b0b105e19341318bc884af086c0098019106220b44178bad1eb63ddc1ed83a5198e21fc88b87ee8437004c00c83d7106244e419180450a9614c45cb882f0f322f244878a19105a31647ad41c78a1217b4719415f800a) (ReplayFast.packedGroup 6 0x9401080dd01b204b4299801114be30ac5c78edd1d722c6a06cc0110042059c00e801300fe00943bd80d301ba058c1a581050ac629a46008c2b181a2e3c60b8edd17c6054406c83ed0e0a17b48cd8deb1432284c48782bd134e06f41968ebd1dd6039c285852911e1058e2b180111856303460b8edd17c60a2438281018bda44aa06ec01101a638d40b287a10f3e1dec03f8013004a00743ed802102ce1fd4080817f180230ac6068c171dba05443828a191426287c4a088c301ba1f1462d814681bb00440698b8f003a30343bd802508fe004c0b180d916b203748528183167505fe01088450c4205fc079861f0b6a1de47c981bf0dde033436890d1142a061c30341bf8a2e0a8c1b3417f9c8e004423f8cc082c728dc43f884e82030044009807f004a1dec0698101146e058c094c129171d058e0088845108e13bc1c1883f094904b60088c010f4a2c42094cc5b00310406008847f0042059c0968101160604a48cd8db112da2e3c8918b74825b11fc0968847002230046158b8f117a2c6a0a8d0f719a22e12069c0d30da21f6c369846d027b445436440d38026158c0088e350ef601fc0098025003a00840b387f5180230ac6068cd11dba286450f8941118604f46ae80d2827b00440b2802102ce17b45e88be3027a20fc0a3c01116ea17cc2fa882914d211fc1e38b5920aa0dcc74b86f7040208240e286671641034e008807f185600843bd80131dba38d489580d3027a2dd41908f00827b16a43e487ee81a7004403f8c2b003a1dec009802500423b7489581671802334450e89c7142625cc50c8d291c5630341e28e3502ca1e7c3ae8be3021619ac09e80ad01a633dc4b18b59182e449c6ee8bbd1676051c37286110aea142c4c941478022188404f8a5e81a7004403f8c2b003a1dec009802500423b7489581671802334450989730cd602b40858a1d138e28647158c0d078a38d40b2875d16ea0c845ac80111802004438f8a890a8d0096008801d00fe004c3ed802102ce00945d38c2b181a350c3008be3182e17b438280d30ef62ba40088edd051244aa069c0d3002200945748ba681a7004400e807f004a30345d38c170e0a00840b3860117c617b43ed8d4300260a244cf89a31faa042a03fc79d110a004c3ed81ef0cfd009601280130c02158a012c013004a2e5c4238b9d00fe352c5ca407f86d22d8403f8b0707123cd203fc56301e6377c0c185150fde0e2c0154025972e211c008834b107e4152009c7db111e00940098882804b29cc4478cdf08e5004e0098a7317422844008801300fe305c5b7837700220b9c010816700261f6c35f8bdd0bda305c60c92730ef21dec2a9884913f61f64507867901a5004e008842d14e6223c35f807f003a00840b386c308da11cc00985e7004a2dd41448be3174e2e3c60685ed0e0a26d4150894b1b12033c58d402580fe29cc361846d004a32245af402580fe29cc35f82f1003a01fc4478a73085a1b0c236847300261afc01081670bda0092069c5e7111e196c38181d5142238d48d640258bce034c1948c49173e1c144da894b004a196c08489b918fe2c9a084c74f0a01034e2f38b61108e034c09680cf8e9e012c32d90d880271afc3ae80110042059c08481050dc2033c0a3884714d20a245f18bbd174e2e3c6158c0d0bda0fb43828777002626d4462890f045e08b407280e312da27444af90bd079e0f440a0815112060bd40e4829f0915054649484270b9642620a3c01116ea30e442540cf802241548e9802102ce051c1bb8b7b173e2e545cc83290e0a14242f68629136a033a0a3c01118b64152084c109025b00448388b7506ea2e9a084c011025a18ac08484fc825b004431585ed109a2f8a084c0110c5604244258c0c821300443158705109a0a245f18c81163500a60088b7517c600a45c7408180222f8c5de8b5909d6303200ec01d021202045084109803a223c851401d8fb61e6c08484c3003a1dbc2a9802102ce21c441d8571042216dc08d85ab0cd20fa44d18a1d0489042600e811f0fb61e6c3b78109004216dc63084d114821cc43a08e92803b047c3ed879b0ede042400e812d1d2500763cd87db03de2214300811f0ede042401086d30fde1b440f0829302a20a1c09b8741107620743558589107a15b40358423003a058c0c7413780222a6c422412d8e820084300864b025a16242d685b509a21cbc398883d043104b6325881d05ba0acc18e804b0a9e154428b84d0823f004431c410b802200840b38be30bda30ac76e866882131e6c4db40dd802200845de8c01146e22146158edd002228dc4428c2b069618045d3887114d21fbc43f87d10592213c59d8b59078e218c6f5837f00ee28640e181bd12da27044a085c90dca170c1e983b505ea259c79e845105f1036600887db1a862e9c03f862101b2498451b80f30c3e1fbc43f87d1182e3f244278b3b155a2d643bd879b214a303206cc6210fb6008406c80f30c3e145c28a82a306ce1fbc172827e81b30044310807f1862004403f809f167620ec606802102ce2f8c2f687db1a862e9c60b86950e01027e1d1874f0096069a00cc01116b20c8c44287db1a8630ac1e3802100fe3b744318a1312e628644a08077138225b45d38c0114d21fd40b38b1b00320e040e291711ae610c457f84931af22f4412386690be620ec6068a2f0402))))) (q (q (q (ReplayFast.packedGroup 6 0xc1a1f1c60b10890f6e5d08b9709ea2e7c38284d7168a0f6c88f89d113ae286c41b8ba9118a0cc443043db974a1e3441b82dc860f2eac41b89f4804f009c3ff4087810e0c1a16fc39505bd0006192800087b320a433440dd8d0e0372036cc6700d90d16300834487af199436d43d18cca1ac200dc665003505863328160879f19942b641678cee059a06ac0d502cd0f363498166878f1a5c0b3415582aa059a0adc15b02cd0f0e365816687831aec0b343bf8d6e059a1dcc6b502cd0ede3478166875f1a2c0b343a78ad2059a1d2c6c702cd0e8e2b58166874315940b3402f8efe1b843de85cf0ff22b6c0d28ebb051d009e013802e80af164c02b438b853e1c5219dc20b067505ce21d86de800300040b9410d8cae043204ec08901390dfe85a870e86ef3754362437581ca1672098c45f02610dce2f6854086db0e0469b436b873a30821b1ce4d024d01de03b8124854b0e0c152435f91262a3a062c39901890d5e3a78bde86ab226c52b435388b645221a2ccdf0c69013e32b804e865b224408a42ff811212c215fc63d126100ee86182be801f00ec00742ed85da0bfa04bc89b012d0a5644883e2842f1d2410b40178c9e005a038c29500e10cae3ec84ac86532214485425d84ba04a218ec57309590c36212875a8613129406c43019afa04b217ecac900c50be66bb812685ef283c25642f19872069a075c0eb1f810b86274872e82bb0adc773823906d2465a029c2b71dce2d141c48b07030609245cc8239009615cc1b4919725123dfc1af842d05c233ac138815d0e92059c0298b9e85af15ec48d420fa2ea083c16b42e398f21fba0cbc1970899060e0cf838303062e546a58b9c8307067c1c18389160e0adc77381830ac50b36233836080432d141c78b011dce0adc0cf8021049301cc11c82d6833f2d141c78b011dce0adc5a78d4b168e060c172402180422d2c5a2838f16023b9c15b819f1e1e4244166920480432d5416e857300420b8c1249288833f2d2c5a282dd071e2c042b98ee7056e1ea41788b5d00ca2d0c8a8819f13ba334c5758f450a7d067e1c78b0105e22d740328b4316aa090c1a58d21168e067c166c74f0a7228420cfcb550e1a2d5c2718c771cd21cdc92b8e6b191a286450f85a3059a120c244827b121e17ec42283cd0c1a067a178cb550e1a21cc5138e0b1b862d1c025865b1b3a13fc366824996ae31dc12442e3968a0e3c5808ee7056e0b8c5a582e5240a057402585e70cb61adc86c42e583de2112171c6b503063f1c5a742dd96b605441c18ba885af03cc1d18362857b283463a40039a6a000c512401180223eca15dc0111e4d053e008814e856f004482a428580220a12159c0110fd90aae00887c4854300443e8429b80221d82147c01106550a260088fe0850f004442b4283802218aa13fc011120909f600884ee84f30044297426380220f6212fc0111ff909660088ef284af0044402425580220f1a127c01125210936008920e848f00448e042458022491a11bc01125a10866008873284230044930420d80223fb2018c011006107be0088a5a83d3004454d41e38022297a0f0c0111ab907560088ba68393004460f41bf80220f020d3c01116e9061e0088c2482ff00444534163802221020a8c0111855051e00888a8825b00445de412980222f8a092c011186103660088b5881a7004458d407f80221d4a031c011181900960088754803f00443ac401da062116c36e401995820b6c1e940138026006400e80111d49007600c80d300fe004c01287db003a158c008876f0ace154c00f80211856042c06c8edd134601b42368a1d1c090076008801901a601fc009802508fe00743ed8021107e018c2b18c2b181a2cec5ac8edd06e6058c5ba8c6718c211a411e8c3480c7004441f8021002601fc012801900c6297c422801114be11fc6008c2b078e2c6c76e86e280c70044121883f0042059c00e801300fe009400c806308fe1fd40928c01185630345f183c71dba218c50c8a1f1a52230c860812d177a0e8c3a7804b0cae069a092c0130032158a073cb5b0cfa2d3a06ec401038637aa031c011182e01046a381248033004400c80dd0026009423f80632486004c01280dd0032018c41f8e4680c7018c41f847f108a01de00884ef03061bba031c07700c62d3a03bcdb108fe352c0318b0103062d1a00cc01101ba090c03f8013004a11fc00e802102ce1fd46008c2b181a3b7407383c716b201dc4b6812d02520062096c01108fe0f1c4318a1912822d6460b870514d22dd482a83211bca243c1008209028e199c0e18b20825303743ed80450fdd0066008807f004a11fc61580e7078e00745ac807712da00840098edd181a300406e81670fea2e3c0948a370fa20062094c011171e11fc1e38863143225045098b59182e1c143e28b7520aa051c21783fa81cf004462d40dd8fb61fbc07391150022039c01087db003a004c03f8025025a05440b1884f110603740944163802211fc0b18f4f16b1058e008847f02c64aac50c89411e9e30341ff8b8e82c7004478e4151802200840b3801300fe05440b1867d1e3d058e0088f6e82a3004c03f80210bad04b6008847f207a04b40998edc825b11fc0998011171e2cec6de881481cf1fbc069927281bb361c42340d9802200846158b8f1dba042c403892481a70044069807f0026) (q (ReplayFast.packedGroup 6 0x78446243e580961dec25686d1223e2aa426b9068852f012c0ec865b0d7e0a5a0c7c1d9031e1ec2178c18905c30884152c193049d09c66778cd3136a32bc4308dd51d8a17bc02f833912fa1384392425d99de334c2d7418f913608743da859504e1030e0aa83e5031e030c1d1816683130fbc03083710442008423c40d78c96012c12e826702761b2406b81890a85099e078825d8c96132210ec315058a1042109c04b0e92196c76c4123883e118a042c42d088612d48c1875a80ff21dc1ee8a2507d20fcc669875b10be049c0aa867904cd00f6448831b21a616cc01e4061810a069c2ad82b7042601fc03082850246226c208830f043a2112091c2a504ba048a109c1a700c2084c180425d834e018412e8300854b018418081a70ab60da403f82b7050a0c6c33a82139a962daa03fc061034e2d0415b807f16e60bc45b582a5042613ec1378b771682069c216884510ee0874512845505c109be4518cc3083e103c3d685e521fa46b44e7407f84de01843fa807e84df018418081a707d609bc091825d9a9a352c12e86bf16d50fae1f583ef906e0be21f5c285056e0c6c0d38b4116ee0bc45b582a5114625e4216894d04c213ec5af80051f210bc603083011a96069a14bc8f90271087603982f080c3018410e822104de048a06bcaf501ad021641d8b6480c30adc14281a70ab60da4042874f0106012c18d827303ea018414b412f81061d3c18d812e80c3012c0d3862100822d94642806085c300145af408d8e9e0c6c04681f6843b069c2ad828500960adc1b4821d06361d3c0418891012235541398da31ad633cc0fa90d3006a1e9c77a421d834a069c2ad808516d60a14025851f168228fc15b8369043a09bc5bb867d052e01043128b6516de20ec3f782fd061e1e343ab81db0e0a286450d81fd04020ccc6e18e1304d244ac3e182230be617d40bdc17b19fd0a5e42281a684df20dc5b241af8cae0be2042c2850096069c15b836903b2196c21181af027602142f0803304de2de444983eb09720c540c49183085109be4388285056e069c0d78369084602142f080330246088641d82f8835f156c2118085050a012c15b865b1aa607641b4821309f606bc1108089061e08d471384bd16de283444d8f6b0a2a0b82110c04b0cb6354c0ec81b100e6389a0d7c1af16dd084e1f782b6835f196c02581d9027606bc18a82711ed61d24110854f04de15440358213099e030a138c89b0d4a1c0a0d7c271097a1d2444d8f6a810b196c1b4828500960adc0ec813b1aa606bc7138b6f084a0a5c35f854f0a9213ec3a486bd00e63dac679830f1136478c0424297850a0adc1b485e10bb61b244a6830f09f633cc042c27104d21d2414b8f6b11360212212c2850096196c1b482b703b2354c0d7861d1c4d108e2ad8285056e0ff4408857901050cbe197838701d510660948389161906a60d4836688030f7c3ad43ff99c2012436c87f286df228c43786a50dea1bc437e83190b7e32a425d405591460152174c31305d2207a176c0d91146069c142836f0e860c6c06985b304c2321a16ac36f01a5086e443845f04360bb48e241c7825a04a410881c681370b5404d43fb823e018a1f8c3210eb601940d3425f824e097c1f6c83b00c50e5641d827c8717114c1ef917f164612dc74486b284ef2264684422b8e0e09dc100822b11bd0c261e183a50d910b96383827b040208b446e42e3870a034a160c0d9034e0adc56642af839212b400882af1cf50af6333835a837b070c0de876284bf1c640eec19304bd067e0b5839511220a540ee402181b2039c01083f106d20adc0cf8ee7188a284443f911680430fc406c80e71f2e00820f7c88505c5079e38687cd197105be623806881cf2d2441d83ed22da07bc06c8b4f05822d5c6a58b4706121fbc1728ee5061e012c5a9884706d218840d28b511d4205bc3188b5b01ce1d5c0ed89f3143207f426b8dc3135209a41118cff09fe152415e911909a905be06c82e505820fb45a78b571a962d1c8b6830903de2d247508b511dca013c0258b53108e0da43f78621147606945aa90911fbe079c27f838b15262a5c34d806b046a05ba1c5c2c107da2d3c5ab8b49034a17043fc883713ee466c5ad41e79bce38dc4ee8dc319de26b446c89f90e421d946498f630ff6156470a81e707150b0606c88471e8a0fec44882e501b20da42ad82850636012c3a78d55217602648af82c1096d0fee1f68b4f1f8e0362172c2e507db0fec1ff86bf16960fb48b643ff852a0fea1fec55b190e0a121fdc3f101b20fbe1f78a1087e3211c06c43ef850a224c230830f07d50fb644980d90c5a2c040ec871306bd0b9622f80d907da0b9406c43ed908a211c18483691e7d0fae1b4902b0ab50f8e1978389061a001458e43db8646414a175c7fb0b021ff20aecdc105d6213a029cb4503060adc7738389160e05740c18ee7168a0e2458380530c1235345ca874f0096204432d85e707b64362029cb4507122c1c77382b70306014c0aec2491731014e9358b4507122c1c77382b703060da40ae805307c601cc5cc43e38cb6012c11f86c907c60fac27a8b9687d72e845d28b9f14222eac1f3c9771a050f8e30485db0a920f6e2898e66860f284c6b6415d856e060c5a28389160e196c1b48ee7009608fc27f908d17322e5c1f183db0a921cbc2ed86c902ba) (ReplayFast.packedGroup 6 0x4360e6826681c7001c0c48f2b02320a5c14282b706d220ec07181d9112604343f7830f021d038e00381891e5606941f781511dfe19f414b82850232012c28f818700c203641908cdb056e0da417e878d0eae286450d8e2b1b86384c07186090fde12b418781db0e0a447c3e181fd040244ac26382690bea088c0bd40e3834a054477f867d03c2038a0fac2711449062600383ef10e20be441d824e8187226c06186a3147a1784661415b874e098208cc3ef0231054e35f84ad1c4204a208cc215023206940038151025a061c03080d9064201742568153029e00bc38687bd1dfe1ee435f812882a712b40d28151025a061c0a9812902b63bfc33e852482b7284414987e70ee1054e3f7846f205d050669187390e6e08bc24f4119800e0fec003815101b21d6c00289f713ba08540d2812d030e336c030878d1ada28645098e2b095a054c3e18705193e447c155820109b617d424d829b08824722080cec50d0e3d32061c89b082221bc18a86a48113495c1a68874810b1dbc24683a100d501b60ad8a0900d9001e0c482f900c20dc442282b7000e0f241fe4007850a0adc18d806106e20a5c1218b4f000e18bc180874f0106013c64290bb03ee07d40448a0d018e43aa03fc12f02e9017614b8061050a0adc1b4822102820c6c161812300ba0dc403f8b4f07fa228c080407f80ba0a1415b8297028208841b4831b0586352c180405d856e0a1414b81410246088417e877b02a201fc08c8eff00ba0694009814f1ea2334202ec2f9056e0a1414b81410246046427d8eff02a203641b4831b0ef6018402e879f1c6a074c04283dd10ee0fa41f98a250eb6466c1e380c280bb0adc14282970282048c08c84fb1dfe01fc0a8822101b2336c17e877b00c2053c55889d11c5632f402e421d8892112c2c34119856e0a1414b814102460da4110831b0586228c64381018cea087417c90c303b2228c32981170e0601ac3db91830366200c0668a7308fa181c173897a80ff0da4142829702820adc18d84d7024e01fc45181d90cea194c10e81172186325c035407f84420a1414b8141056e048c0a8806101b20c843bd8eff00fe0694009867d0512039630080e3820204a203fc369056e0a1414b82210282018406c831b0586049c08c8eff025a0bf426f84d70246054466d877b020a11fc27d807f0c82038c0728e35029e0a24407825d053e28942908e451cae1bac343874481cb019c0e980cd010a181c43b83c723362892071c285052e050415b812700fe190427d806101b23bfc26b812302a2336c3bd89c1137e334c65e885f1cae19e430380cd1c6a053c168887280ff13ec1b482b7050a0a5c110814100c2036418d82c302323bfc09682fd09be048c0a88cdb025201fc4e189c1137e34a46698cbd15ce32bc762887705b60c7c1a784130a0a185a03fc12909f60da415b8285052e08840a0806101b20c8418d82c302323bfc09682fd09b6137c091815119b61dec03f81b503a6121c71a814f05120294407890f1c560d6c2f886610e4101fe15b829704420bf40a08285024603641b4831b058604b40a88eff0232018419084fb058a0b5409484db09be336c3bd810508fe105421683dd10ee09946f08403080a289c03f80e501c60d6c17a8e350e8a12040a78faf04560f4a16ac77b06d2148470e86eb036a1054216887700fe289471a828904b90b1609482c509f60da415b8285052e08840a0806101b20c6c16181191dfe04b417e84df0246054466d877b020a11fc1f484af10c20f740428a19142628741a7844908961e7c7158d29197a271c30b814f1c8a1e1c3438586858b13ec1b482b7050a0a5c110814100c20c6c16181191dfe048c0a8812d0ef60b541f488611432284c50e8d29197a271c162812910ee10b41a787eb0c2e06d47c042c586d20adc14282970442050403080d906420c6c16181270ef6048c0a883e910c228744e38a1912820b1486181191dfe135c09686410c0e02e406683411c6a01ac21481fd0b1e0a7c27f85211a9e135470e830905fe283216ac369056e0a1414b82210282036418d812302a20bf43bd84b708c610b471a814f051212b484d825d1449048e18d87ad1132048a08cc2970282135c1108369050a0adc18d82c3024e20dc0a886210ef6018416a80130f3e38d427d81d3019a021430386790232217a161c04b0e9e0264161827285ab0a5c0a082b7025a049c10885230c020a7e41b815104420a240a780d905fa1dec27d825d13ba3674256429780c2156c16a80d8842b08840c4824e828306240a082e0835f336c1e9829b017a0bd20a0c189035e08843bd82b7034a05041f787b10b0a054409681871dfe08442e7867d233608520a0c221035e062409682fd056e0da417c88370f6205042c28efe828320dc0a881a5030e03643bd85cf0eae19f42e28a19143628747158e13138e3654179829705e210b422c875b23922cdc0a084ad028a050c14f837f0e690bc668584b4852f1ec423b82c508523e6c3f741af87de06241b482b7050a088417882971dfe069403080d90642061c17e877b02a21d5c50c8a131c560fac0d783e487d703641908151034a3bfc33e8757143a271c50c8e2b1426147c66d8105036a0fac30484ad0e0a076c88f86e72256080426386370bea109c4d743eb87d606921f2c1a509920f941f5c1290bda))) (q (ReplayFast.packedGroup 6 0x74e41c81c7800e211a00dc01b1b4d070e8ba846500e506d60ea8381041a034c1248fc083232c941248b0480a7014c1248ee682830bac0a0418983da08c20a7c38f1615052e19285fa829320e441b869f024d026e04d909a828b2714364414387821b220a0c28b0ff904be59582491615045e048884681d30c9432e40e3828610ca06bc3230cce1aa449683b106b503560e1886c80472e340118c1c81671e3c6c740a5874201b40b340a396aa2d1c5a58b530bda4632029c053071e280a04cc8471a9a37e2048c38300a5023655284ac8113004470784ac81070764329811680eb114c0ec86510ca6251408b83190fd22ae2033c23b19961942030ce2b121e1c84199884680bb028c060404990520f2c335403984d209ac3a78048800f0adc1428061052e01740038cdb01b20c84071831b00ea04a401c81a509f6022477f809100ce188c092821110761d3c04181f700fe0bf42568235113205440a4814f04be07d473d4067800e022477f8039034a13ec14282b701c60c6c06c805d052e01841b4806700961d3c097808303ee01fc40e8235113217042f18151011a0524008408d90e6043c515875b138e460c37581b50a85019e00384ad0072069427d800700ce1eec096809100ea04a4046806080cf001c096809100ea00e40d284fb0252018403384ad002202362848dd91a52370c046861680cf001c25680890072069400382b701c6064c0a8812d012201d477f84fb0252036466d805d052e0414030847f050a1424033874305fa073404c89c31432289c72c8caf043a21da04ccd291b8602cc30b4091800e00e40d284fb01c6018406c832100ba0a5c14282b7012220940978083095a0b2c6558771039102460718285012202943a18098814b022401c81a5000e04b441280751dfe13ec09487bb10e6289c69491270959026600380e3056e01741428089063620748ab876f0576053a048c00703c20bf2044c03901120ebc17c4089800e0adc0718369050a0a5c2d08039034a321c137815101b202248c1875b000a27744d390fd00ba338409688a309f601d4094806101221c2c25682fd0a1233fc70783510022046427b86170c42049c1e0860712de031a048c007056e038c1b48285052e168401c81a5190e09bc0a880d90112460c3ad8005144a10b427d87bb10f502361a8873c8113479c1df82608073001c01c80858326054201cc075050a0adc071831b0fea018400380d90642017414b810508fe00f427d80850eb6022404880390e9e020c0fb84ad046a1c340a481c880733bfc33e81290bda336c108808d1a52293c12d8a251456334c4d688012336271c762865500721e547bd409181c6001c02e8297050a0adc1b485a1190e0bb41ea82610b720a22044c007011212b2046ca271dfe084433e8e5704d90226003811f000e0364030832100ea04a42f6890f144e2864042875b056e0a1414b805d01c600f427d831b19b60da417e808900961d3c67081f704e6026477f82c903fa0a740528ec51baa343c0c4408981b20c840e3808103b216843108127022e460a042c00700ea0adc142829700ba018406c832101c600f400184fa807b0c6c0098891012200f43a1874f051212b40e38a0704b2321a03ac2b701c618040468285056e038c18d8061000e017414b836909f602240c98151095a02142d08c8707d2035417e80d724de17942ef9183077204b438280d90eb600144ee85d5129610b4304832119b604140a2814b12be243c07480750fae0502074c5f30c120414074819124e21b22074c2b107ee0d6447780e8829703643ad800513ba17544a58cdb049a34640a1827502821dd43eb83cf07ee130447782b101d20d620a2c5f5028a4a8a06bc6c1141103563a18e7700e502160038369056e0a1414b805d01c6023404484ad032605443ae84fb025a0c6c06c8cdb00c23bfc06b80670e860bf438289e1039a016404280bd01aa395c209831f195e1e5c1048d9881ab017408c80070326054406c8297144a00143ad8c67141a035405b80c705f104661d1876e817b11243eb822f10f102167628a13197a18547628a13197a395c19087051432243c4a08e2b0d0e10140b289e10c12104c1da808521320d0405e85f6810b24ac3ae85cb010a1d6c221814a80b31c144f081510642336c33e8ae5023201642028ced050e286450987d7121e32f42fa85f31cae0a6c20982b104022354495828082331c140e689e10232286451386551cae0b6c3b141198e0a073471581190f2e0824390411986421c144878ae506f60d6c08c892f0cce1f5c1408201045a237a0e6cdd5189642f20c4c37b06b60c7c49784130502395c5138a25121e199c0bdc22d03e5046618288730232289a033c31b00ce207208ccdc30e0a1e544878d230579035e0c981510f7628243ee810f039a1d6c13084b507d23bfc0a883c30cfa0a1a033c19302a20c6c06c915701ae019c2ec81190eb6043c3dd8e9c82330c6c1308e9d1412202416340d7a2ae3f74404876e8113001c04483ef02a1022627d8007002212b412f814f01b201841fd870d04ba27745128088811b0a1415b80e30636001c06c805d052e01841b4874f025e020c0ba81f72176207416582351fde224444c808d0bc613ec0a880d722ee1dc40088401021f00148aa40d78e9e085c41d806b03a6035a071c0e305f1) (q (ReplayFast.packedGroup 6 0x17cc06b4181a4de06042f2838c837f1e5c43082ad0e4106a671a840d02c5068e451841d0106460a0c9c0730752433a0c7c72b00e505564518a091032206c2ef815480f317bc2f884f30b4a21da019c0330d421a743d08319031e01e44638a08831f179c3e3803282eb08ec03386a119521e8418c858a80472e34011830682c7228c766807282ab0c4c364414d851203ec46241498806082475a413184020a6a092d08701a5048e2c891ae8227228c0ec8a4700e503ee00a832307e1028e229875a812f100c10485fc80ff00540b1406d82aa38d403640338c86179c38183a900e500a600a81a71e56054412b8b3503a9005641a8839106e00cc0c9802900fe052400a80fb0f3a29cc44d80970d461a9418c8079097649cc051852d08f9028e0a486a30f3a028a04bc193209e025a07dc1490f3a0532051c36f0291025e3ce8149113621bc2d3898f03a20ea42558a62811f01e425d407f832601fc047802980520cbc870408f802a212c1db81490772091411d923c80ff00a45e48b2b00fe023c04b8bcd064200a419781490e0e2f545268235068a15c45e18c63179607d4415822905ca37344a589dd15be1cec3e78374812f00540a48bd5052a2d92047c02116b901fe0148b2b179201fc1a580070292005444d809703b2023c1e2840f09462d240398527179a0c84103814908fe216c3838a4d166623143c2893d080d023e03f808f1799025e1a580070292005444d8029037e2f34047840f1646080c425408f96fe1c9c5e5407f802a052403f81d90052023c1b48007065e0d5411d8a871ffe028a047c0150292076444d884b16ca0e7c5238355047601cc91e407f80522cac5e68b0b002a023c5e4802901d601343fa8015029211fc03f884b0c4229345a48b7f140a2f2c19180970bea17cc07d89d113b207fc4938947086e3d7419f893702263fe207dc3230a3e1c1c391872109ae1e1433884e109fe25d46ce842713ca09ec11288dc812f2dfc1918bcb0e0e07d446289dd13a2367439184ff09ae19c2047cb65031e0524207802901d6226c03f85e71096080c25182e903ae1eb203fc02901d609fc42540159072005201ec27d04a21bba00ac837024e071c41c81490052064c01e8015210e20dc13e80eb1095005607d803d03de00a400a40718c4209f462180f3073e09047a0403d829203ec44c803d00e2103c229808f031e08bc1cf90a913fa0d9c25184bb03f20c6414c407183260104014807f00e2008203fc041005207c45a18071865e212a01ec14901f600a441b80130f3a00f42078453011e063c71e80711bd2282483281a8807b00a4962401583e20052014c835107200f407d81490052025c03f8007106e0784093403d81f60524014809702ea0ca41158f251782093c41c807f17ce3cac3148230805301fc41c8029106e2f0a014c07f0052010409881fc805303ec0ba8131034609642f6807f02923cac14480d9034e0d1441b8321024a00a4091803c826305d40a480fb063601fc1ce813117ce05d403f80fb02920c6c1ce81310346086412c8f25107208c607d82310bda306c79581490636226407a8b5d085638cc06d8509109640c45e083890e9e2c7c09187f28263052444c845f1d4604c212cc83700262f520d1c175034a3da20bac0fb02ea068c0a48097032601fc41c8837000e078691e884a829b053413b85df0fba1bf20d1c19300fe05d441c80070c3505d60c9814901f601fc41b81750346025c0f0824f8292226418d839d04360d4c124c3bf0d91068e0c9807f0ac505d607d8149073a0c6c44c8175141211740d184bc82eb08ac3ce81490636226440f817522ae37a2118c149073a103c2298d48806700cc093407f907220dc0a480fb11320924091807f04622ad4093407f821a01fa124c1930ba608c607d8249106e08c2124c14903b2048c1d9864706aa263c2d342358c020522118c14901f6025c0c9827f016a212a117c149081e0e2a061c0c316a908ae0a4879d063622641ce83530436282436485df2541086e0e8845d097903ee0c98033907200cc0a4802104560cbc0e380fb0d7e0d7c41b8245109503ee11781490066221c0e3845f1106475c1158021142e086c41b832f01f508be11581490066071c4438021065e314451b861a8457052401981c7194e0524443839d019108862e784e083a73e0c37286e7056a016c2bf4033907200ca0c7c14908a640ea019c18f03a600cc0a48837044207c442281250dde0436079822b021a40c43394221906e00cc0e9818f04422dfa115c64b188508860a4821da10e158a0c7c0330fe1030e1c48b16816b2c2c1c48b48806720d40e98845031e20e441b8033016a1af40a692bc8067052441b862106a6080c0ec835d247a030c4358032840701cc122418f83a6052444d8837031e02d410e81d9073e1af465486510406471210ec83703a6063c41c821781d6211a05ac8450292226c122839f107202d495e418f908a063c0a4821586a601ca075cc7101d500ce0a4839d11361c0c2f085b1195200ca0a6c1491136098464e903b0d4a05320c7c621029248f40c78244829b0534287418f831e030a0fec007109505360a4840f08ae21bc1f0814d18bd07de4cd876683e708b414081f283eb1e644da41ed822e008208dc6c314220a8c8ce403f807e046a0f0d23d179a2f2c5e183731759) (ReplayFast.packedGroup 6 0x11bc2354027908e018c06c805d030e006425680850f1a3bfc0d28757143205245098973143627ac7098e2b19b633a488f8201004e07240178434804f021477f81a50eae28647158ce90402370c50d8e130f1a1f0c6ee911f00a21c1423f8a1312e619f466d875d004e0294094810b0bda345c70a84c5121e02b42a240a5834a021433e878d0eae28647158a1b1c26284c382805119d237746e187c31f8208040a48a1d138e256c6e38cdb0da2029420283f3066a1d6c89580a70bea17cc33381a705360d6c0ca8f7c814b1d740d2808519b6024c052875a804f173c05984db004d02960d280850da2029c0d38321225617d42f98f9b09660a6a049c3232256199c24d809280bb211c77f80850032069433e806300260a2429d8a19143e230c77f84ad1c56004c12f80d91bba0694042867d01f644ac2f985f50fea336c0a48c9f0402199c213893711c601740ea825514960354167405d8026097c04280d9034a19f407d80e480b317b430081288033211c00c82a4807f0294036822f1eca0f84035818d02ce0e8c1d3803e803301640b88847010a09540ea8f2b1dfe03640318cdb00ba04a425687050032289c5128a2d1b86334c4618e3f00be123c209843d0fae41cc43c40198e0a1fd46878ac11a5a0b6c080801907ee2bf462b85fd1266286450f820904020c0c6e188c309da124c2858605037a03a42f886852255017602c8171108e3bfc423808503aa3cac06c8063095a02ec02e825f0392315c5098cbd1cf50176042825503aa036466d810f144e289451689411b8e334c4618caf1baa3b14626839b0cfa23a4184806d138a069c12b82c113be0172087c7f503aa3cac0428d0f1582043c57e8c570bfa3f0450c8a1f0412370c461807d07a624cc18182cf20b60714216825722ea034a087c1d51e56021466d81018f2a1e5c3bd8ac11a1e424c4398019037a104c3dd82f500be040450f85c1118611d202fccaf1baa3b1418f4059908e0a94423805902523cac77f806300fe03640428cdb095a1c1405d83c500be03dc0e48011021d03de1e2847f01ee284c65e8877085a07d433e85ed22560c8418b40f790be334433c815a80bf0f14382847f010a336c12f80f7142632f443b842d00be07d434385ed13fe0c5a07bc0850f2a1e5c3c1825f078a1c1466d8ec505ea24a407b81a7064202f41408181144e289448786ff040205ea0c0cd0f1cae0f4a07bcec503521e543cb87f508a6017c5138d2903fe19f4860818110c5017e3ca879705ea1e0c1e287f508fe343c16d83d3211207d40ac805e81770364042875b01761e0c3e580f680b3211c02c82a484c7029c0cc85dd057d000e0428005144a21dc001842d0332069a053c9cd06a640da02fc1a90cfa1e543cb8d0f05b6029c02f8413137e3d4a101c9c3144e343c16d820280b3211c031807f00b212b2130ce2b217a1c8438f835b0402136c33380e9121d005600a83d084b700541f14259802a0b72127c015187d042e00a810a80cb0054032418b802a062a023c015008d091e00a88b0848300541594233802a08ca11ec0150f4508d600a8286846300544d9422f802a141a115c01509b1034600a80d08453005420b4035802a00d2112c0150e8d086600a847883f300547bb41b7802a0aa20cdc01524b905fe00a824682f300545364171802a05fa0a3c015028d05be00a8bd282d300546174151802a2efa09fc01517c9049600a8c0e80b300547958eff01b2054466d805904be072400880f7021f37b440787051baa3b141bd892f1cf6461451282d31e3103de191800507e6043c65f89dd144a17f46878d9300fa40d410085fa80b3005479587050fea182423f8eff01b205443ae80bb078a05a407b919b19a20c144e08a251432284c50f87d50fae21dc71581490e421c7c100813f00b2049209fc01502a23344509897319b615dc26e896b02e217d40cd829a824b00540a88cdb06b60c7c33384131cae07ba07bc0151dfe3cac1e2875d0fea182423f815119b61e5407b8a191426287450f8dc3197a271c687807d10ee017c02cc12507a611344d78059002a054433e82b51c3a1ba40e08636824b00540a884050cfa06dc09f8e5702f2069c05f812480bf32f443b89730f2a1e5c33e805f035226542098e57033607e418b40f7802a05443ca87970ef63bfc33e875d1e561fd466d8ec510c606a41f4818100b2069c2299087235e38f41ef89fd0526225c11e8367236203dc504816f0d9106061ad8181138227745128d0f00fa080e43b80a71332104a0c0c7730e0a33bc0c08969136a13843018666830326b449f8cef07b20cdc19a8e1521b505a60fa83a504c102ee00a870501b2054466d875b064600141f989dd144a343c03e903507ee01ec20988e7125e02ec0c0886104c617f450c8a130b96243c4ad8d1b02d220320c0c3f306461e5c0d48ec50d0e284c1028aff12b605a46c840bb802a054406c875b07e6336c0c081a910c2098c2fe8a1901760824715837e83531e5c2a6418187e60c8c34380bf040900ce3608a090065011645181808067228c01981a90d8201cc0aa8045003d056e03681f502b6059a0ffc0a500da2ae20f9c3210e0a0d6c1bd8667125e08040f941fda10e2c7a0fcc5f30cfa157433641f580da410c052c3cd0f3e02920f7c67d062d078623488c920b90746504804481af)))) (q (q (ReplayFast.packedGroup 6 0x75479580d900c6021466d84ad0e0a00a40948033034e095c1908173230e17bc6e38dc31c7e1c22019c8471e56000466d808500c603640ea825502be00cc0148129095a1c143ad801900fe010c2f6808b01023f041038afd044e04743ca808f0d0606a41ad817711ce289c51689411b86243c4618dad1c7e0c9c060836d08250206423812900fe0064042806301b207540af875b0066010c2f6834b095a1c1412180830101022e3ad8f2b010a19e43508863046a1e841468a1914261eec3ea87d70eea243c65e89730aa60c9c34488768103090c423812900fe0064042806301b2075412a815f0eb600cc02185ed069612b4382809301a6025c045812d050614244f090c71c6626ac06f8080812f315c1ee8a19085a38ac12380e10e3d022e021877b012e022c23381b1048e181c27384f1079e432c0ab80b6812f1d3c2f3877b2326282436485b70edd024e00c884719b6021403180d903aa057c3ad8033008612b4382806d025a01e43bd8e3518ae025c0b28261143101e603f807914120744364876f01263d9c64b4093891a0612047c86315fe28641a18a1281071884329864f1a56034c09680df0a12431c4d58e3301031f5c0a5407988ce03bc0e790d1035a08ba036c5e7102216ec0844043878201b41df81448053211c256808500c60364795800103aa09543fa815f0eb6006401480431f822bf43bd818f04bd010e66d808500c6057c3ad83b9095a1b840e180d30086097c0e48011012e17f420d81b9191e062c1008a250aae026a021c6c103a201ca014c1d51e56021466d81a704ae00a419080bd020e010c0b989e9045a02a410483b90be6199c21389370606416c4b68cd310c233b43ca82f48073114c0ec8083073e0eea018c07f03460f0418d83b908a60e7425b8079117600c401c4079878208e4124407586360e74654865100720d9425b821b006303f48bb4001908e3cac019884700023cac01882a480bb32f46938ce30a2100c600c884702520364031808500fe12b4382803100ea1d6c03c85ed00ba1a0442f89fb143215dc7e5405d908e04a403f801900c60364256803100ea1d6c03c85ed010a025c382847f19b601747e082071bba2ccc2fe89d1080a32f46508d27118a0d6c43b8d0f00fa03a4226850b227d0176423812900fe006403180d90eba228c256803100ea1d6c03c8085012e336c0d1831b0102034c71a816503ae103402e84bf073a069a03cc3af02b501d6042870519b60c8c00283f31ada277451285fd143238fc1008079121d00c64238063095a1c143fa875d025211fc00c80d9010a01fc3bd87970f2a00c42f68093014202047e0820700ea267c4da824b15fe268c0d383e905f619aa03acfc1040e04a42f6808519b60c841928327034e114c047807501d20d6c2028ced1432284c4a090bf12e60de46d6408f91461a8418c840b011d020642381290bda018c382801900fe068c18d8ce101a60a0c09690c701021eec0d384530089028609485ed010a1e543cb877b095a1c143ae847f19b619e442e868303520d6c48b80a51f82081c19d81a700ea03a46fa882a80eb3f0425688a30252336c260850b014204b4543909900ea274406982830cc50286451864f0bce02844de823b1cce075c504804d002e13e2052c3c5025217b43828cdb0486068c67080d3050604b402e89ab0a12431c16c81891c65024e2f6870501b2021466d875b015a0c8c0be868321ba1f542cf4031908e021400c80d900fe0ebc0ad875b000a28940498fc1006221da049c84700c6021406c807f00320ebc0ad875b000a2774512807d0e0a38fc4c383f306461e543cb877b0dc20c6c670812d1c1e14243dd873b023249bc2e085e509ee024c68282050e3a02e429586210c0d024e04280d90eb60fcc1918cdb0b36276c0b6893d12b6231468d824d0bde17c40f58447053500064238f2b000200ce423801900c6009e06c8cdb0dc202140e4841b144a39ec2564001908e3cac152800100fe006442380d90772018c013875b010a025c25680330e0a069c19080bd0126217c8958a19142617d42f98e2b197a1c8472b8d0f0261024e3ad875d010a336c34086830126017406940278eba021466d80270959024e041918302c5009e3828323000a0fcc6b689dd144a17f450c8a131a1e01f410482011c56243c4ad80931d1e035a000c07f0032211c04280630f1a061c1dc87950f2e1d7406c8cdb095a1c1401380ad0066069c19080bd014a28645098941121e32f468785f50be6395c1e9829b05ea08048508000814b021443183e902c5017617a80bd06421c1405281f312960172056c0d9010a336c3ad82370646341450c8a130402243c4ad80d6804f018c2568705010a1e340c387950f2e1d7423f8cdb10ba1a0c0d482f5004e1d6c01981a7064202f419d8fc10346034c05281f312962894687904d0825029641589b512a60176512904d03f5009e0028a251a1e167c43b4019908e3bfc0318019034a021402e81870eae28744e38a191c56284c3c6867d01b2336c0a4802703aa095475a8201014a072407d814d1562292c2fa85f3084e238c4ba80d50dd2173411040a5828e061c256875d03aa3bfc0d280850eae28744e38a1312e6256c50d8e131432370c715878d0cfa336c3828e81223e1f0c049875b005e04a40858dcf0aee131431f8e14805f) (q (ReplayFast.packedGroup 6 0x1e7c02240298a12228c0008007134e27748538cff04460efc03a401f81b20004069838103aa228c1c28fc106361ae43a7897900020da445180070636086c0144011807e047c01f80d9000200441068fc1000604a47958cdb010a009c370807f00c601a4096801f0392022420d89dc803f00fc256800302520004003802701b200441068fc100fe01a4096850900c61c14329808504aa0754795834b02be1d6c02185ed0116278403c877b18ae09741ee8a1913ba10f421f8cb10bf633fa008c011007e047a008c02703b200b44518003007e04a479580d9010a0004003836900fe018c32980390eb600144ee8a25002204b4543801f011208fc09d8155019a38d2008c8a300ce014c216801110f500fe02f8003007e2d2c7558b0080bf00fc0018b4b004e000402f8ee700da020c902406d8002017c773803f00062d2c013807f013201a6329806c80bf00fc7a2803f16a201fc000802716ba3e640018b4b000e35345a3823b00a619e4787830a80a7228c0ba403f804e000c0008389065e02440168b15163e00041c4832f012200b458688a30636001c1b4803f0102015406187cb006e096c4ee8a251a42426c584842d006a338201bc453006d00fe0008389065e0244016800716261c1401f8389146643541b488a3065e0c6c10d86e104b6106c12e8453162e1dec5048044807f2894470809510e500b6451831b0002001c643841d03b232a44bc85df0e8601fc32985bf0e06430c93740278006014c7958eff0252009c06981e3023e0364000838103aa0e147e084ad19b60214003807f00c61c1401f8509055e17fc4f087d7005a334c002805f0eb6104c0ff81bb02b100b64d389dd144a185c67f887701b6088c216802c807f018c382838103aa336c042803f0eb601a40e4825f1cf6289466982710662090201fc705064600141f980ab1382289443b8d0f0b4a0ddc47a8a190a6e38ac4a0890f0be213cc1008725068202fc0d44027804e014c08f4027820a000c02981291dfe12b479580d919b6021403f80630e0a009c09682110a12073415789e10bfe1f5c046809f03aa0954529815f01ba1d6c01f8a27144a38ac4a08d291b86334c0df8d6519fe0e6c17a88290be21bfc0f288e907f100fe000800710ee2d8c216803e813f142477f8f2b010a0004003834b08fe0e4c12181f10eb607fc0ac819704c902364aa895707a6017c50c8a131a5232f40ce8616804f01fc09480d90002001c32b8027041a027c7e040278a3e018c382807f1dfe3cac06c8cdb010a0004003802703e21d6c034823303920974725406988fe1c141a587f503fe03dc33e85ed03de1e543cb8a131d8a017c43182030662243a029c0030ac5009e3a781de80070004003800300a6036479581b5023e018c000800706d2044c06c80d3070a3f04013800100d2001a029c0010006014c00383690226085407540699146064a029c053000d00ce003832f16da024200ec83b01fd000e0018069023d000e0348eff095a3cac06c80850002001c1b4807f00c61c1400e80d3070a0e047e081d5014a000c051812d03d227840e680a9014e45fc049808d00660722054c0850cfa034c06c8cdb061a08dc7dd832307e63c8450c8445088e0704088894107a60bd4104834081471d3c05482bf194a177405b40038332000c05140a581b20004069838103aa0e147e0800706a60c2200ec3691bbe16ec00e914d07ad00766ef85bb06120074106820f1f8100760799087003a1d6a034c001014a01a441d80b48153145428b8ca9033102960548b490002001c0c1908701e602940548105065e0d5c1848bc702de1bbc000818308fe1fd45e5867d015a00145128d4b178226140028a2513823c8484481d2815b352c5be406980fe02a405980ad000201fc05480eb0306001c1b48389163e2c54034809308a6029c8bf81990446461458b80339412159c74e840d006501a61c490d516222c7c0758183000e0c3412d8fbb144a10b44228e7b033207a458b851509ce01a465280b781f20f5a056c07f015202b4059cb4f1cf22c02056c07f015200040c1838916262c7c5888b15026e00040758609000e147c3a780ad08a6098a056c705071228cc86a8c71000e0d2c186825b06462774512807d1a1e40d41fb8413076a260c02f8a19121e3e9c26584ec815300040c1800706d23332052c183000e40c400e832f168502861f98ff080b301645a4409b94121dba04bcd4d1781020e1098082812703e4166408f938a050a041c5e7019d020645187430636086c3cd815480030004095405982de00145bf403388a6421c09140019076211c00080190066337c3ad4033908e021406c800513ba018c0008019111e004c14481dd095a01647e0803304aa07540e480fb034a020409681e70d7e04a42f68509029a33541ed882b1b3e2cf4509858309b62584104820101c606ba040c88f022900ce42384ad108e000400981dd0512036400c888f00c601640198fc080b3004c07d81a5010a081c65f8d9f07e617b43ad83ad025100ce4238001002607740e48019111e069403180d919b60214370832d063604b4407841b134e27740f38295034e42140198a1919da218442f8d6d07d21a043ad841105ea0eb4069828307a612640944033908e000400980d9051203ec0d28059121d00a66d180748003211c15288470002) (ReplayFast.packedGroup 6 0xa4412940138012021406c800d000e002c00082a5006e1d6c1f98187095a31440e487bd1126117c031878d0ca20bcc735400b8012049c41d80091dfe021400581a5095a0004006818701b2018c382875703b6284c1998013025217b44624013801203640318001030e069404284ad03b6081c7e0800d000e117c1b4802703410046000811f05490036004812710760024256800b034a00040c380d9010a01fc00c80630e0a1e34006875b006e1afc0d38129064217b44da8d9f121a33544ee820913d600440e4827902a61ef40fb8ce505a6128470a40118b0a002a006c0850f1a1c140d28cdb064600141f989a713ba1afc09485ed1b3e243c66a882b0412286426b8583128e219419e867913b602e418f86070c9e194c096800d0e6a383a006c12901a60a0c24c400b8012049c004800110760a92004c0091f3200b40048f99002600241de80091f3200444238033027e007c00480011fe600447cc8847006604fc0058007006e08f40b4801d024a1c5c0bc8f290a3e1c1467789b506661c843c7800d0a160f9a005c0091722002c00b813f0022071c037801f9a9a0542005c009002e04fc00881d9108e001c0058717024a3e6419180011fe608f40b48e19003b049438b88450c16385a00bc01116da071a004c011108e001c00b8b53065e0e2458a81d90012306c005c8930e25002600b8011108e001c5a9832f07122c545b68009003e2112004c0170022211c0038b53065e0e2458a8b6d17ba0da4005807f180e1e340048039003a35345db401d88a6194c5b68bdd03b22d4c52e86e1000222fc02582a7009e072c01a8cd30836218460983e91c7a46bc0b080c68013002c00b8c070f1a00444238b5307122c5403f8653000e0cbc5b68bdd03b20e1c370847f17120344191800510d227dc5128a19142621146a68ce3200640d4715894112b60bdc1e9807b07ee104c45f82a71266265c497898301b602e41a082090402021c3ff87fb0ba21efc02d923906fe02bc004805c802f005c01080011e8a086200bc00b108e001c008832f0712008c0188017003a00dc5f385ed007e010c608403f8e0a1e340308a1910c20cc419c8d9e806f3144032401d8d7e07f200bc84700620cbc00e800b108e0cbc1c48023006200dc10587c1000e114c00886e1000201fc53a822514b221cc2f68d4d144e289451482311a52334c70988bf00963bb467680db0c3213fc28680170282460c179907a806f211c0038215002100c64238389065e001c0088031006e00fc6538043963e2f9c0378096807f00440058847000e00c401b8023065e000401f85ed194e2e4c07a8c110e0a1e34050403f865e08ac20c88930f2500de1978b6d07121afc58f4031908e0e241c3800b000e00443e0803700623ca4197800504b601bc74f40318f8200c40c8403790e2000401b4023908e001c011832f06d2004401ccd850035008e0d28847070e002c003834b0022008c5c980f514e200144ee884507722f9c5ea883b0a3a1c143c68d6d1432286c715890f00a233a430585ef0be2080416b8cfe804706940058001006e1f044398023144900de3e089890063001479440239076016200fc2f700de0caa00dc3c10491002e422800116ae004c0008b570022211c00383891632007c605803317c2002c0d28c510bda066c0328022801700040088847000e2d5c1c48b19003e01fc0198be10c522eec02781d90c420a9c0e588bf00963054605870514ca30a400585ed006217ac2298035136a0ccc198801a806b17b406d89a7144a186415c84ff0162005c0b08ab8803700046778cd31c9e4a5400684c1003634c2018c5ed0e0a0c8c0be90dd121e1f542d28a191ada33b40d4400b800230a40088b57108e0e2458c81d9000e188400f807f00662f843148bbb054e02e402781cb00960dc40058847000e114c310800116ae0e2458c8011003e00cc5f086291776072c60580350062289201acfab10e60efc3dd813c806300045328b570dc2106c60e83bf1afe023a005c00118522eec60a8c0b0e0a01fc5ab8011049e08a4191800513ba289471f807d206a0fdc3b98031001608041a0894313ae1c844c087228063090c60a84ed09fe005c1df836b00d5007e0378bbb16da18a45f04011803e3e64008802d9392435200fc011003e156c423401f8022085c00f80110d3200a622f8199004f14f476d401f802202cc000828f0022211c1c48a75072a2112009c32f108d00460088ee50022004c073832f02d6186a009c01103e2211c197821d168500460e385bd0ac600440868e928023000414781b7108a0104317810d0461000e63882e301b10006000800700060694009802100ca004400f825901220c740ea81c904be1d6c38686bf025217b41fa8a1318ad007e008800300020a5400340118002007c0088183023d007e00180210026069400080071e4a00440c18259041a075408180fb1f820e0450c80d305423eb409440118002001c001889106d20322001c001000e0da4013803f01b20044069838507023f040ea831b1146000c04080550e860ffc451803512f232a2001c027007e0364000801101a60e040ea88a3070a3f040018129095a3cac042800700c6007c096828300520724044837313ba00c4002830c8053018c00083691146001c18d821b025203640428a09005200143ad8453006e))) (q (ReplayFast.packedGroup 5 0x1455a8011108900360068003004600a4002400d8002001468380f3001a158a00cc0030031007e5958391161500765768b2a800b000441e8005002f000c0fc4005800a005c4238003092d005e0028017000606aa00cd2d7172d005e0028003003a000400c8003002e03146d74019800a005c0018018803b211c00dc14f172d00664238243172e0e3c0974017800a005c2b18001108e0c440ae8e53109d005e0028003002b01dc4224005800a00044238019003e00740138001003220fc6d780010036006400b883f003e2f54000883f047619e400381d91146211c1b48527002a217c4fd8b7f1432284c2a98cbd12e621dc2168049097200ec487802b1e49005633c88a306d207643bd8233002a163401584b908ba026a015c3e91ba61cb200ac001107e41bc62e80151952032c2dc86910691006e000801f0032211c00d801d803a3b1a00dc84706d2005c00d80278032009a00dc8a303b2291c00d401d84a2007200fc019003e009e0018023848a211200fc001003203b400ec83f1b5d006600080171146211c1b4801d00323b1c23d82510c8e0764543813901e22b1418984bf097a0fa4837842d00ae263a00cc01d002e211c1b4800306ba006400086430d8210841ae804d0ce21af40398ca91fa63174272802a803b005c4238369003a007c010c00316ca0df4585401f8002191c0ec8c870b4206cc23e906f0bca18cc4c7401d802e211c1b4831b1146086c1a98ac4803309fc42240178ac6211400b8001000600f200bc001107e01c2008c6bf2479003600081d90756117c16f890880171a340004009833e0002003c83d000100160b78003907e00060038127000a00840048007034e0c842568001030e000c0ea8085034a002c09485ed07da1c147b9400b907600140048003056e1afc00c4009800a00840038009002200341b48003041a3f040ea838101a6005c0058126802f000c000846903c20d8402380ef15ad00360088007001a049a009d115008d004600281a5000e002409485ed095a008400081c901f60194822817e801b00140d28007001204a42f684ad0002061c042800304aa075466d8021001611a441d80630e0a1e342818c591d0232647e08a19129627740f0890f1d6a052402383270f760bba005c007010a000c0ea8001030e12b40048005034a04a42f6875b00420c8c09083ec8013001c0938003000e07540028021001208341c08fc10542034a004c0050d7e20ec00c4007800a000c0f6400580220014001869e800b0004002883b0431001608b80038012047c006800700120004152801300063f0404280d9001600dc3ad800513ba31440e48187095a) (q (ReplayFast.packedGroup 4 0x7c42340058002000c0118009000249f40018845000a00646c2809300022b1413e4001800e0044005800d000a005c007806508d2000456b80128023002c00183630022003400580050042019423481e100022b5c0234011802a0074002801100363cfc0498346803b00742b14021800e005e0068016803b001c005800d028e0014001801d005e0194726401d801a07e2000c1350001006e6e0800080330e5c000401187320002006c003001a002c0d5400f801604ca006c00d003200040088001107e003c6d74019801a00040628010801b003400ac0010023002c41f8e4c801b0004005883f0029002e00080050012211c41f800b156a102400e400b800200140048251210e10242b140098002001441f80fe800b211c00480050006006a002c847001200640008005107e002472640058016001408d80008017001400585628013000441e8001000a00240068845107e0042006c009004204da004c001000a003442380211d8e117c02683690012224c14a809d05be009425b906f108a000c2f08621048a10842a740098002211c0068021000a3b1c683804d00122114310804101f2108436880251d0d002600485628043003400288470006008410f801c8043000c0068847003a00040028d0701e6158a006c847001a008400080ed0006) (ReplayFast.packedGroup 0 0x8003024d000600280030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  intro h42 h52 h58 h59 h61 h64 h111 h115 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2886,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z854,Z3835,Z854,Z854⟩,⟨Z1497,Z4144,Z1497,Z1497⟩,Z2161⟩,⟨⟨(R u71 Z303 71),(R u111 Z3257 111),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1028 u5 5),Z3947,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1589,Z2337⟩,⟨⟨Z525,Z3467,Z525,Z525⟩,⟨Z1184,Z4016,Z1184,Z1184⟩,Z1748,Z2479⟩,⟨⟨(R u70 Z668 70),Z3644,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1387,Z4080,Z1387,Z1387⟩,(R u6 Z1921 6),Z2757⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2910,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z3880,Z897,Z897⟩,⟨Z1528,Z4160,Z1528,Z1528⟩,Z2223⟩,⟨⟨Z368,Z3309,Z368,Z368⟩,⟨(R u6 Z1063 6),Z3964,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1620,Z2368⟩,⟨⟨Z558,Z3509,Z558,Z558⟩,⟨(R u57 Z1220 57),Z4032,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1800,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z714 71),Z3701,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1408,(R Z4096 u115 115),Z1408,Z1408⟩,(R u7 Z1962 7),Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u122 Z2998 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u115 115),Z3910,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1546,Z2253⟩,⟨⟨(R Z443 u42 42),Z3335,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u70 Z1100 70),Z3980,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1640,(R u111 Z2415 111)⟩,⟨⟨Z590,Z3566,Z590,Z590⟩,⟨(R Z1294 u58 58),Z4048,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1839,Z2685⟩,⟨⟨Z752,Z3759,Z752,Z752⟩,⟨Z1425,Z4112,Z1425,Z1425⟩,Z2011,Z2811⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z3929,Z990,Z990⟩,Z1569,Z2271⟩,⟨⟨Z484,Z3390,Z484,Z484⟩,⟨(R u71 Z1144 71),Z3997,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1715 u42 42),Z2435⟩,⟨⟨(R Z628 u69 69),Z3596,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4064,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1883,Z2707⟩,⟨⟨Z790,Z3789,Z790,Z790⟩,⟨(R (R Z1477 u89 89) u125 125),Z4128,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2048,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2893,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3841,Z863,Z863⟩,⟨Z1508,Z4148,Z1508,Z1508⟩,Z2170⟩,⟨⟨(R u71 Z311 71),Z3295,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3951,Z1035,Z1035⟩,Z1604,(R Z2351 u42 42)⟩,⟨⟨Z529,Z3477,Z529,Z529⟩,⟨Z1190,Z4020,Z1190,Z1190⟩,Z1754,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z676 70),Z3654,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1391,(R Z4084 u115 115),Z1391,Z1391⟩,(R u70 Z1935 70),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z3884,Z907,Z907⟩,⟨Z1532,Z4164,Z1532,Z1532⟩,Z2231⟩,⟨⟨(R u1 Z377 1),Z3316,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),(R Z3968 u115 115),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1626,Z2374⟩,⟨⟨Z562,Z3517,Z562,Z562⟩,⟨(R u57 Z1229 57),Z4036,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1812,(R u122 Z2578 122)⟩,⟨⟨(R u71 Z723 71),Z3719,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1412,Z4100,Z1412,Z1412⟩,(R u7 Z1974 7),Z2791⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),Z162,Z162⟩,⟨Z956,Z3915,Z956,Z956⟩,Z1552,Z2257⟩,⟨⟨Z454,Z3353,Z454,Z454⟩,⟨Z1110,Z3984,Z1110,Z1110⟩,(R u1 Z1650 1),(R u111 Z2420 111)⟩,⟨⟨(R Z602 u5 5),Z3572,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1316 u89 89),(R Z4052 u42 42),(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1847,Z2689⟩,⟨⟨Z761,Z3763,Z761,Z761⟩,⟨Z1434,(R Z4116 u42 42),Z1434,Z1434⟩,Z2022,Z2815⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 Z3196 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3933,Z998,Z998⟩,Z1573,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨Z496,Z3417,Z496,Z496⟩,⟨(R u71 Z1152 71),Z4002,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1722,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3613,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1375,Z4068,Z1375,Z1375⟩,Z1892,(R Z2725 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3803,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1481,Z4132,Z1481,Z1481⟩,Z2059,(R Z2853 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2899,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3868,Z873,Z873⟩,⟨Z1512,Z4152,Z1512,Z1512⟩,(R (R Z2191 u47 47) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3299,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z3955,Z1043,Z1043⟩,(R Z1612 u64 64),Z2359⟩,⟨⟨Z539,Z3488,Z539,Z539⟩,⟨Z1196,Z4024,Z1196,Z1196⟩,Z1769,(R u57 Z2503 57)⟩,⟨⟨Z686,Z3665,Z686,Z686⟩,⟨Z1395,Z4088,Z1395,Z1395⟩,(R u70 Z1944 70),Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 (R u121 Z2975 121) 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z3901,Z919,Z919⟩,Z1536,Z2241⟩,⟨⟨(R u65 Z396 65),Z3320,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z3972,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1630,Z2380⟩,⟨⟨Z574,Z3525,Z574,Z574⟩,⟨Z1270,Z4040,Z1270,Z1270⟩,(R Z1825 u52 52),(R Z2590 u113 113)⟩,⟨⟨(R u111 (R u71 Z730 71) 111),Z3726,(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,⟨Z1417,Z4104,Z1417,Z1417⟩,(R u111 (R u71 Z1993 71) 111),Z2800⟩⟩,⟨⟨⟨Z190,(R u122 Z3092 122),Z190,Z190⟩,⟨(R Z976 u52 52),Z3919,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1560,Z2261⟩,⟨⟨Z468,Z3376,Z468,Z468⟩,⟨(R u7 Z1120 7),Z3989,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1673 65),(R u111 Z2425 111)⟩,⟨⟨Z612,Z3578,Z612,Z612⟩,⟨Z1330,Z4056,Z1330,Z1330⟩,Z1851,Z2693⟩,⟨⟨Z775,Z3775,Z775,Z775⟩,⟨(R Z1451 u61 61),(R Z4120 u42 42),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2033,Z2820⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3211,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3937,Z1002,Z1002⟩,Z1579,(R u111 Z2304 111)⟩,⟨⟨Z507,Z3427,Z507,Z507⟩,⟨Z1158,Z4008,Z1158,Z1158⟩,Z1730,(R u111 Z2463 111)⟩,⟨⟨(R u6 Z647 6),Z3619,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1379,Z4072,Z1379,Z1379⟩,(R Z1902 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3823,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1487,Z4136,Z1487,Z1487⟩,(R u57 Z2080 57),(R Z2857 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2906,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z892,Z3876,Z892,Z892⟩,⟨Z1518,(R Z4156 u115 115),Z1518,Z1518⟩,(R (R Z2196 u47 47) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3305,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z3959,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1616,Z2363⟩,⟨⟨Z552,Z3501,Z552,Z552⟩,⟨Z1204,Z4028,Z1204,Z1204⟩,Z1783,Z2541⟩,⟨⟨(R u7 Z697 7),Z3690,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1404,Z4092,Z1404,Z1404⟩,(R u70 Z1950 70),Z2776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 (R u121 Z2979 121) 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3906,Z929,Z929⟩,Z1540,(R Z2249 u42 42)⟩,⟨⟨Z421,Z3327,Z421,Z421⟩,⟨(R u70 Z1093 70),Z3976,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1636,(R u111 Z2411 111)⟩,⟨⟨Z578,Z3550,Z578,Z578⟩,⟨Z1280,Z4044,Z1280,Z1280⟩,Z1831,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z745,Z3739,Z745,Z745⟩,⟨Z1421,Z4108,Z1421,Z1421⟩,(R u71 Z2000 71),Z2805⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3103 u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z982,Z3925,Z982,Z982⟩,Z1564,Z2266⟩,⟨⟨Z473,Z3384,Z473,Z473⟩,⟨(R u7 Z1129 7),(R Z3993 u42 42),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1694,(R u111 Z2431 111)⟩,⟨⟨Z619,Z3585,Z619,Z619⟩,⟨(R Z1348 u59 59),Z4060,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1869,(R Z2697 u115 115)⟩,⟨⟨Z784,Z3783,Z784,Z784⟩,⟨Z1462,Z4124,Z1462,Z1462⟩,Z2040,Z2829⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3236 u47 47) u59 59) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,Z3943,Z1019,Z1019⟩,Z1584,Z2329⟩,⟨⟨Z519,Z3443,Z519,Z519⟩,⟨Z1174,Z4012,Z1174,Z1174⟩,Z1743,(R u111 Z2467 111)⟩,⟨⟨Z656,Z3635,Z656,Z656⟩,⟨Z1383,Z4076,Z1383,Z1383⟩,(R u6 Z1914 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3828,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1492,Z4140,Z1492,Z1492⟩,(R u122 Z2155 122),(R (R Z2880 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2888,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z856,Z3837,Z856,Z856⟩,⟨Z1499,Z4145,Z1499,Z1499⟩,(R u122 Z2162 122)⟩,⟨⟨(R u71 Z308 71),(R (R Z3259 u123 123) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1031,Z3948,Z1031,Z1031⟩,Z1592,Z2339⟩,⟨⟨Z526,Z3469,Z526,Z526⟩,⟨Z1186,Z4017,Z1186,Z1186⟩,Z1749,Z2487⟩,⟨⟨(R u70 Z670 70),Z3645,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1388,Z4081,Z1388,Z1388⟩,(R u6 Z1923 6),Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2911,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3881,Z898,Z898⟩,⟨Z1529,Z4161,Z1529,Z1529⟩,Z2228⟩,⟨⟨(R u1 Z370 1),Z3310,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z3965,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1621,Z2369⟩,⟨⟨Z559,Z3510,Z559,Z559⟩,⟨(R u57 Z1223 57),Z4033,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1801,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z717 71),Z3703,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1409,Z4097,Z1409,Z1409⟩,(R u7 Z1965 7),Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3052,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z3912,Z951,Z951⟩,Z1547,Z2254⟩,⟨⟨Z448,Z3339,Z448,Z448⟩,⟨(R u70 Z1102 70),Z3981,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1644 1),(R u111 Z2416 111)⟩,⟨⟨Z596,Z3568,Z596,Z596⟩,⟨(R Z1295 u58 58),Z4049,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1841,Z2686⟩,⟨⟨Z755,Z3760,Z755,Z755⟩,⟨Z1427,(R Z4113 u42 42),Z1427,Z1427⟩,Z2016,Z2812⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,Z3930,Z992,Z992⟩,Z1570,Z2274⟩,⟨⟨Z490,Z3412,Z490,Z490⟩,⟨(R u71 Z1146 71),Z3999,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1718 u42 42),Z2446⟩,⟨⟨(R Z632 u69 69),Z3598,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4065,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1884,Z2713⟩,⟨⟨Z792,Z3791,Z792,Z792⟩,⟨(R Z1478 u125 125),Z4129,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2049,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2896,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3854,Z866,Z866⟩,⟨Z1509,Z4149,Z1509,Z1509⟩,Z2172⟩,⟨⟨(R u71 Z312 71),Z3296,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3952,Z1037,Z1037⟩,Z1608,Z2356⟩,⟨⟨Z530,Z3479,Z530,Z530⟩,⟨Z1191,(R Z4021 u42 42),Z1191,Z1191⟩,Z1760,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z677 70),Z3656,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1392,Z4085,Z1392,Z1392⟩,(R u70 Z1938 70),Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z909,Z3885,Z909,Z909⟩,⟨Z1533,Z4165,Z1533,Z1533⟩,Z2232⟩,⟨⟨(R u1 Z379 1),Z3317,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z3969,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1627,Z2376⟩,⟨⟨Z563,Z3519,Z563,Z563⟩,⟨(R u57 Z1234 57),(R Z4037 u42 42),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1820 u52 52),(R u122 Z2581 122)⟩,⟨⟨(R u71 Z726 71),Z3721,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1413,Z4101,Z1413,Z1413⟩,(R u7 Z1977 7),Z2792⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3076 u52 52) u58 58) u59 59) u188 188),Z187,Z187⟩,⟨(R Z973 u52 52),Z3916,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1553,Z2258⟩,⟨⟨Z459,Z3372,Z459,Z459⟩,⟨(R u7 Z1113 7),Z3985,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1655 1),(R u111 Z2421 111)⟩,⟨⟨Z607,Z3574,Z607,Z607⟩,⟨Z1322,Z4053,Z1322,Z1322⟩,Z1848,Z2690⟩,⟨⟨Z766,Z3767,Z766,Z766⟩,⟨Z1440,(R (R Z4117 u42 42) u115 115),Z1440,Z1440⟩,Z2023,Z2817⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 Z3201 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3934,Z999,Z999⟩,Z1575,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨Z503,Z3422,Z503,Z503⟩,⟨(R u71 Z1153 71),(R Z4003 u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1724,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3614,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1376,Z4069,Z1376,Z1376⟩,Z1895,Z2736⟩,⟨⟨(R u1 Z804 1),Z3806,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1482,Z4133,Z1482,Z1482⟩,Z2061,(R Z2854 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2900,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3873,Z875,Z875⟩,⟨Z1513,(R Z4153 u115 115),Z1513,Z1513⟩,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3300,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z3956,Z1045,Z1045⟩,(R Z1613 u64 64),Z2360⟩,⟨⟨Z542,Z3491,Z542,Z542⟩,⟨Z1198,Z4025,Z1198,Z1198⟩,Z1773,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z688 7),Z3666,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1400,Z4089,Z1400,Z1400⟩,(R u70 Z1946 70),Z2768⟩⟩,⟨⟨⟨Z88,(R u122 (R u121 Z2976 121) 122),Z88,Z88⟩,⟨Z924,Z3903,Z924,Z924⟩,Z1537,Z2242⟩,⟨⟨(R u65 Z399 65),Z3321,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z3973,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1633,Z2381⟩,⟨⟨Z575,Z3545,Z575,Z575⟩,⟨Z1271,Z4041,Z1271,Z1271⟩,Z1828,Z2606⟩,⟨⟨(R u111 (R u71 Z732 71) 111),Z3727,(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,⟨Z1418,Z4105,Z1418,Z1418⟩,(R u71 Z1994 71),Z2801⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 Z3093 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u52 52),Z3920,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1561,Z2262⟩,⟨⟨Z469,Z3378,Z469,Z469⟩,⟨(R u7 Z1122 7),Z3990,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),(R u111 Z2427 111)⟩,⟨⟨Z613,Z3579,Z613,Z613⟩,⟨(R Z1344 u59 59),(R Z4057 u115 115),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1852,(R Z2694 u115 115)⟩,⟨⟨Z777,Z3776,Z777,Z777⟩,⟨(R Z1453 u61 61),(R Z4121 u42 42),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2034,Z2821⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1003,Z3938,Z1003,Z1003⟩,Z1581,(R u111 Z2306 111)⟩,⟨⟨Z510,Z3434,Z510,Z510⟩,⟨Z1163,Z4009,Z1163,Z1163⟩,Z1731,(R u111 Z2464 111)⟩,⟨⟨(R u6 Z650 6),Z3620,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1380,Z4073,Z1380,Z1380⟩,Z1905,(R Z2749 u113 113)⟩,⟨⟨Z814,Z3824,Z814,Z814⟩,⟨Z1488,Z4137,Z1488,Z1488⟩,(R u57 Z2081 57),(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2907,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z3877,Z894,Z894⟩,⟨Z1519,(R Z4157 u115 115),Z1519,Z1519⟩,(R u111 Z2203 111)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3306,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z3960,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1617,Z2365⟩,⟨⟨Z554,Z3505,Z554,Z554⟩,⟨Z1207,Z4029,Z1207,Z1207⟩,(R Z1795 u115 115),Z2548⟩,⟨⟨(R u7 Z700 7),Z3691,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1405,Z4093,Z1405,Z1405⟩,(R u70 Z1951 70),Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 (R u121 Z2980 121) 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z3907,Z935,Z935⟩,Z1541,Z2250⟩,⟨⟨Z424,Z3328,Z424,Z424⟩,⟨(R u70 Z1095 70),Z3977,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1637,(R u111 Z2412 111)⟩,⟨⟨Z579,Z3551,Z579,Z579⟩,⟨(R Z1291 u58 58),Z4045,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1832,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z746,Z3746,Z746,Z746⟩,⟨Z1422,Z4109,Z1422,Z1422⟩,(R u111 (R u71 Z2002 71) 111),Z2806⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3158,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,Z3926,Z984,Z984⟩,Z1565,Z2267⟩,⟨⟨Z474,Z3385,Z474,Z474⟩,⟨(R u7 Z1130 7),(R Z3994 u42 42),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1696,(R u111 Z2432 111)⟩,⟨⟨Z622,Z3589,Z622,Z622⟩,⟨Z1354,Z4061,Z1354,Z1354⟩,(R Z1874 u5 5),(R Z2698 u115 115)⟩,⟨⟨Z786,Z3784,Z786,Z786⟩,⟨Z1468,Z4125,Z1468,Z1468⟩,Z2042,Z2834⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3237 u47 47) u59 59) u61 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z3944,Z1022,Z1022⟩,Z1585,Z2331⟩,⟨⟨Z521,Z3445,Z521,Z521⟩,⟨Z1176,Z4013,Z1176,Z1176⟩,Z1744,(R u111 Z2470 111)⟩,⟨⟨(R u70 Z661 70),Z3639,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1384,Z4077,Z1384,Z1384⟩,(R u6 Z1915 6),Z2753⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3829,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1493,(R Z4141 u115 115),Z1493,Z1493⟩,(R u122 Z2157 122),(R (R Z2881 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2890,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z3839,Z858,Z858⟩,⟨Z1500,Z4146,Z1500,Z1500⟩,(R u122 Z2163 122)⟩,⟨⟨(R u71 Z309 71),Z3292,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3949,Z1032,Z1032⟩,Z1595,Z2343⟩,⟨⟨Z527,Z3470,Z527,Z527⟩,⟨Z1187,Z4018,Z1187,Z1187⟩,Z1751,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z673 70),Z3652,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1389,Z4082,Z1389,Z1389⟩,(R u6 Z1924 6),Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3882,Z902,Z902⟩,⟨Z1530,Z4162,Z1530,Z1530⟩,Z2229⟩,⟨⟨(R u1 Z373 1),Z3311,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z3966,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1623,Z2371⟩,⟨⟨Z560,Z3512,Z560,Z560⟩,⟨(R u57 Z1225 57),Z4034,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1804,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3716,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1410,Z4098,Z1410,Z1410⟩,(R u7 Z1968 7),Z2788⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64) u188 188),Z141,Z141⟩,⟨Z952,Z3913,Z952,Z952⟩,Z1549,Z2255⟩,⟨⟨Z450,Z3341,Z450,Z450⟩,⟨(R u70 Z1103 70),Z3982,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1647 1),(R u111 Z2418 111)⟩,⟨⟨Z599,Z3569,Z599,Z599⟩,⟨(R u122 Z1308 122),Z4050,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1844,Z2687⟩,⟨⟨Z758,Z3761,Z758,Z758⟩,⟨Z1428,(R Z4114 u42 42),Z1428,Z1428⟩,Z2017,Z2813⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3183 u58 58) u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z3931,Z993,Z993⟩,Z1571,Z2276⟩,⟨⟨Z493,Z3413,Z493,Z493⟩,⟨(R u71 Z1148 71),Z4000,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1720,(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z633,Z3602,Z633,Z633⟩,⟨(R Z1373 u123 123),(R Z4066 u42 42),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1886,(R Z2721 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3792,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4130,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2051,Z2846⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2897,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3861,Z868,Z868⟩,⟨Z1510,Z4150,Z1510,Z1510⟩,Z2179⟩,⟨⟨(R u71 Z313 71),Z3297,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3953,Z1039,Z1039⟩,(R Z1609 u64 64),Z2357⟩,⟨⟨Z532,Z3481,Z532,Z532⟩,⟨Z1193,Z4022,Z1193,Z1193⟩,Z1763,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z679 70),Z3661,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1393,Z4086,Z1393,Z1393⟩,(R u70 Z1940 70),Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 (R u121 Z2973 121) 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z3886,Z913,Z913⟩,⟨Z1534,Z4166,Z1534,Z1534⟩,Z2233⟩,⟨⟨(R u1 Z385 1),Z3318,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z3970,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1628,Z2378⟩,⟨⟨Z567,Z3521,Z567,Z567⟩,⟨(R u57 Z1235 57),Z4038,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1823 u52 52),Z2583⟩,⟨⟨(R u111 (R u71 Z727 71) 111),Z3722,(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,⟨Z1414,(R Z4102 u42 42),Z1414,Z1414⟩,(R u71 Z1988 71),Z2793⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3078 u52 52) u58 58) u64 64) u188 188),Z188,Z188⟩,⟨(R Z974 u52 52),(R Z3917 u42 42),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1555,Z2259⟩,⟨⟨Z460,Z3373,Z460,Z460⟩,⟨(R u7 Z1116 7),Z3986,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1659 1),(R u111 Z2422 111)⟩,⟨⟨Z609,Z3575,Z609,Z609⟩,⟨Z1327,Z4054,Z1327,Z1327⟩,Z1849,Z2691⟩,⟨⟨Z771,Z3773,Z771,Z771⟩,⟨Z1445,(R Z4118 u42 42),Z1445,Z1445⟩,Z2025,Z2818⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u122 Z3202 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3935,Z1000,Z1000⟩,Z1576,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z504,Z3424,Z504,Z504⟩,⟨(R u71 Z1155 71),(R Z4004 u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1725,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z642 6),Z3615,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1377,Z4070,Z1377,Z1377⟩,(R Z1900 u69 69),Z2742⟩,⟨⟨(R u1 Z806 1),Z3816,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1485,(R Z4134 u115 115),Z1485,Z1485⟩,(R u57 Z2076 57),(R Z2855 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2902,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3874,Z882,Z882⟩,⟨Z1516,(R Z4154 u115 115),Z1516,Z1516⟩,(R Z2194 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3303,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,(R Z3957 u42 42),Z1048,Z1048⟩,Z1614,Z2361⟩,⟨⟨Z543,Z3495,Z543,Z543⟩,⟨Z1200,(R Z4026 u115 115),Z1200,Z1200⟩,Z1774,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z691 7),Z3670,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1402,Z4090,Z1402,Z1402⟩,(R u70 Z1947 70),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 (R u121 Z2977 121) 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3904,Z925,Z925⟩,Z1538,Z2243⟩,⟨⟨(R u65 Z405 65),Z3323,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z3974,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1634,(R u111 Z2409 111)⟩,⟨⟨Z576,Z3546,Z576,Z576⟩,⟨Z1274,(R Z4042 u115 115),Z1274,Z1274⟩,Z1829,Z2607⟩,⟨⟨Z739,Z3733,Z739,Z739⟩,⟨Z1419,Z4106,Z1419,Z1419⟩,(R u71 Z1997 71),Z2802⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 Z3094 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z3923,Z978,Z978⟩,Z1562,Z2263⟩,⟨⟨Z471,Z3380,Z471,Z471⟩,⟨(R u7 Z1124 7),Z3991,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1687 u105 105) u113 113),(R u111 Z2429 111)⟩,⟨⟨Z616,Z3581,Z616,Z616⟩,⟨(R Z1345 u59 59),Z4058,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1860,(R Z2695 u115 115)⟩,⟨⟨Z778,Z3778,Z778,Z778⟩,⟨Z1456,(R Z4122 u42 42),Z1456,Z1456⟩,Z2035,Z2823⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3941,Z1004,Z1004⟩,Z1582,(R u111 Z2317 111)⟩,⟨⟨Z512,Z3437,Z512,Z512⟩,⟨Z1170,Z4010,Z1170,Z1170⟩,Z1733,(R u111 Z2465 111)⟩,⟨⟨(R u6 Z651 6),Z3632,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1381,Z4074,Z1381,Z1381⟩,(R u6 Z1909 6),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3826,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1490,Z4138,Z1490,Z1490⟩,(R u57 Z2083 57),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2908,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z3878,Z895,Z895⟩,⟨Z1522,Z4158,Z1522,Z1522⟩,(R u111 Z2214 111)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3307,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3961,Z1057,Z1057⟩,Z1618,Z2366⟩,⟨⟨Z555,Z3506,Z555,Z555⟩,⟨Z1210,Z4030,Z1210,Z1210⟩,(R Z1798 u115 115),Z2560⟩,⟨⟨(R u7 Z703 7),Z3696,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1406,Z4094,Z1406,Z1406⟩,Z1952,Z2781⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 (R u121 Z2981 121) 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z947 u115 115),Z3908,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1543,Z2251⟩,⟨⟨Z427,Z3331,Z427,Z427⟩,⟨(R u70 Z1097 70),Z3978,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1638,(R u111 Z2413 111)⟩,⟨⟨Z580,Z3563,Z580,Z580⟩,⟨(R Z1292 u58 58),Z4046,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1837,(R Z2620 u59 59)⟩,⟨⟨Z749,Z3756,Z749,Z749⟩,⟨Z1423,Z4110,Z1423,Z1423⟩,(R u71 Z2003 71),Z2807⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3178,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,(R Z3927 u115 115),Z986,Z986⟩,Z1566,Z2268⟩,⟨⟨Z480,Z3386,Z480,Z480⟩,⟨(R u71 Z1139 71),Z3995,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1699,(R u111 Z2433 111)⟩,⟨⟨Z625,Z3591,Z625,Z625⟩,⟨Z1365,Z4062,Z1365,Z1365⟩,(R Z1875 u5 5),Z2700⟩,⟨⟨Z787,Z3786,Z787,Z787⟩,⟨(R Z1475 u89 89),(R Z4126 u115 115),(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2043,Z2835⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u111 Z3245 111),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z3945,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1586,Z2332⟩,⟨⟨Z522,Z3446,Z522,Z522⟩,⟨Z1178,Z4014,Z1178,Z1178⟩,Z1745,(R u111 Z2471 111)⟩,⟨⟨(R u70 Z664 70),Z3641,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1385,Z4078,Z1385,Z1385⟩,(R u6 Z1918 6),Z2754⟩,⟨⟨Z845,Z3830,Z845,Z845⟩,⟨Z1494,Z4142,Z1494,Z1494⟩,(R u122 Z2159 122),(R (R Z2884 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2891,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3840,Z860,Z860⟩,⟨Z1505,(R Z4147 u115 115),Z1505,Z1505⟩,(R Z2165 u105 105)⟩,⟨⟨(R u71 Z310 71),Z3294,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3950,Z1034,Z1034⟩,Z1598,Z2345⟩,⟨⟨Z528,Z3472,Z528,Z528⟩,⟨Z1189,Z4019,Z1189,Z1189⟩,Z1752,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z674 70),Z3653,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1390,Z4083,Z1390,Z1390⟩,(R u6 Z1925 6),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3883,Z905,Z905⟩,⟨Z1531,Z4163,Z1531,Z1531⟩,Z2230⟩,⟨⟨(R u1 Z376 1),Z3313,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),(R Z3967 u115 115),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1625,Z2372⟩,⟨⟨Z561,Z3515,Z561,Z561⟩,⟨(R u57 Z1226 57),Z4035,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1810,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u111 (R u71 Z721 71) 111),Z3718,(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,⟨Z1411,Z4099,Z1411,Z1411⟩,(R u7 Z1971 7),Z2790⟩⟩,⟨⟨⟨Z161,(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188),Z161,Z161⟩,⟨Z953,Z3914,Z953,Z953⟩,Z1550,Z2256⟩,⟨⟨Z451,Z3352,Z451,Z451⟩,⟨Z1105,Z3983,Z1105,Z1105⟩,(R u1 Z1649 1),(R u111 Z2419 111)⟩,⟨⟨(R Z601 u5 5),Z3570,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u122 Z1315 122),Z4051,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1846,Z2688⟩,⟨⟨Z760,Z3762,Z760,Z760⟩,⟨Z1430,(R Z4115 u42 42),Z1430,Z1430⟩,Z2019,Z2814⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3184 u58 58) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z3932,Z994,Z994⟩,Z1572,Z2283⟩,⟨⟨Z495,Z3415,Z495,Z495⟩,⟨(R u71 Z1150 71),Z4001,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1721,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3610,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4067,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1890,(R Z2722 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3801,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4131,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2054,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2898,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3866,Z872,Z872⟩,⟨Z1511,Z4151,Z1511,Z1511⟩,Z2185⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3298,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3954,Z1041,Z1041⟩,(R Z1610 u64 64),Z2358⟩,⟨⟨Z537,Z3486,Z537,Z537⟩,⟨Z1194,Z4023,Z1194,Z1194⟩,Z1768,(R u57 Z2502 57)⟩,⟨⟨Z682,Z3663,Z682,Z682⟩,⟨Z1394,Z4087,Z1394,Z1394⟩,(R u70 Z1941 70),Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 (R u121 Z2974 121) 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z3897,Z916,Z916⟩,⟨Z1535,Z4167,Z1535,Z1535⟩,Z2240⟩,⟨⟨(R u1 Z386 1),Z3319,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z3971,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1629,Z2379⟩,⟨⟨Z570,Z3524,Z570,Z570⟩,⟨Z1269,Z4039,Z1269,Z1269⟩,(R Z1824 u52 52),(R u122 Z2584 122)⟩,⟨⟨(R u71 Z729 71),Z3725,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1415,Z4103,Z1415,Z1415⟩,(R u71 Z1991 71),Z2794⟩⟩,⟨⟨⟨Z189,(R u122 Z3089 122),Z189,Z189⟩,⟨(R Z975 u52 52),(R Z3918 u42 42),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1558,Z2260⟩,⟨⟨Z463,Z3375,Z463,Z463⟩,⟨(R u7 Z1118 7),Z3987,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1670 65),(R u111 Z2424 111)⟩,⟨⟨Z610,Z3577,Z610,Z610⟩,⟨Z1328,Z4055,Z1328,Z1328⟩,Z1850,Z2692⟩,⟨⟨Z772,Z3774,Z772,Z772⟩,⟨(R Z1450 u61 61),(R Z4119 u42 42),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2028,Z2819⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3208 u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3936,Z1001,Z1001⟩,Z1578,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨Z506,Z3425,Z506,Z506⟩,⟨(R u71 Z1156 71),Z4007,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1727,(R u111 Z2462 111)⟩,⟨⟨(R u6 Z644 6),Z3616,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1378,(R Z4071 u115 115),Z1378,Z1378⟩,(R Z1901 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z808 1),Z3817,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1486,Z4135,Z1486,Z1486⟩,(R u57 Z2078 57),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2903,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z3875,Z884,Z884⟩,⟨Z1517,(R Z4155 u115 115),Z1517,Z1517⟩,(R (R Z2195 u47 47) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3304,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),(R Z3958 u42 42),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1615,Z2362⟩,⟨⟨Z551,Z3500,Z551,Z551⟩,⟨Z1202,Z4027,Z1202,Z1202⟩,Z1777,Z2511⟩,⟨⟨(R u7 Z694 7),Z3689,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1403,(R Z4091 u42 42),Z1403,Z1403⟩,(R u70 Z1949 70),Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 (R u121 Z2978 121) 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3905,Z926,Z926⟩,Z1539,(R Z2247 u42 42)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3325,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1091 70),Z3975,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1635,(R u111 Z2410 111)⟩,⟨⟨Z577,Z3547,Z577,Z577⟩,⟨Z1275,Z4043,Z1275,Z1275⟩,Z1830,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z743,Z3735,Z743,Z743⟩,⟨Z1420,(R Z4107 u115 115),Z1420,Z1420⟩,(R u111 (R u71 Z1999 71) 111),Z2804⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3096,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3924,Z981,Z981⟩,Z1563,Z2264⟩,⟨⟨Z472,Z3382,Z472,Z472⟩,⟨(R u7 Z1127 7),Z3992,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1693,(R u111 Z2430 111)⟩,⟨⟨Z618,Z3582,Z618,Z618⟩,⟨(R Z1346 u59 59),Z4059,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1866,(R Z2696 u115 115)⟩,⟨⟨Z781,Z3780,Z781,Z781⟩,⟨Z1457,Z4123,Z1457,Z1457⟩,Z2038,Z2824⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1017,Z3942,Z1017,Z1017⟩,Z1583,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z516,Z3441,Z516,Z516⟩,⟨Z1172,Z4011,Z1172,Z1172⟩,Z1742,(R u111 Z2466 111)⟩,⟨⟨(R u6 Z653 6),Z3633,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1382,Z4075,Z1382,Z1382⟩,(R u6 Z1912 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3827,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1491,Z4139,Z1491,Z1491⟩,(R Z2086 u42 42),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2909,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z3879,Z896,Z896⟩,⟨Z1523,Z4159,Z1523,Z1523⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3308,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z3963,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1619,Z2367⟩,⟨⟨Z556,Z3508,Z556,Z556⟩,⟨Z1212,Z4031,Z1212,Z1212⟩,Z1799,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z709 u47 47),Z3697,(R Z709 u47 47),(R Z709 u47 47)⟩,⟨Z1407,Z4095,Z1407,Z1407⟩,Z1958,Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 (R u121 Z2982 121) 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z949 u115 115),Z3909,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1544,Z2252⟩,⟨⟨Z433,Z3333,Z433,Z433⟩,⟨(R u70 Z1099 70),Z3979,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1639,(R u111 Z2414 111)⟩,⟨⟨Z584,Z3564,Z584,Z584⟩,⟨(R Z1293 u58 58),Z4047,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1838,Z2684⟩,⟨⟨Z751,Z3758,Z751,Z751⟩,⟨Z1424,Z4111,Z1424,Z1424⟩,(R u111 (R u71 Z2004 71) 111),Z2808⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z987,(R Z3928 u115 115),Z987,Z987⟩,Z1567,Z2269⟩,⟨⟨Z481,Z3388,Z481,Z481⟩,⟨(R u71 Z1142 71),Z3996,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1705,(R u111 Z2434 111)⟩,⟨⟨(R Z627 u69 69),Z3593,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4063,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1881,Z2706⟩,⟨⟨Z789,Z3787,Z789,Z789⟩,⟨(R (R Z1476 u89 89) u125 125),Z4127,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2045,Z2836⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u111 Z3247 111),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z3946,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1587,Z2333⟩,⟨⟨Z524,Z3458,Z524,Z524⟩,⟨Z1181,Z4015,Z1181,Z1181⟩,Z1746,Z2476⟩,⟨⟨(R u70 Z667 70),Z3642,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1386,(R Z4079 u42 42),Z1386,Z1386⟩,(R u6 Z1920 6),Z2755⟩,⟨⟨Z847,Z3833,Z847,Z847⟩,⟨Z1496,Z4143,Z1496,Z1496⟩,(R u122 Z2160 122),(R (R Z2885 u52 52) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
